// ==UserScript==
// @name         noon CIR Pickup Tracker (bulk)
// @namespace    https://express-control.noon.team/
// @version      2.0.2
// @description  Paste many CIRs and get the state of each one with high-throughput pipelined retrieval (cir_pickup_tracker)
// @author       husseinmahgoub5-netizen
// @homepageURL  https://github.com/husseinmahgoub5-netizen/noon-cir-tracker
// @updateURL    https://raw.githubusercontent.com/husseinmahgoub5-netizen/noon-cir-tracker/main/noon-cir-tracker.user.js
// @downloadURL  https://raw.githubusercontent.com/husseinmahgoub5-netizen/noon-cir-tracker/main/noon-cir-tracker.user.js
// @match        https://express-control.noon.team/*
// @run-at       document-idle
// @grant        none
// ==/UserScript==
(function () {
  'use strict';
  if (window.__nctLoaded) return;
  window.__nctLoaded = true;

  var TAG = '[noon-cir-tracker]';
  var PAGE_CODE = 'cir_pickup_tracker';
  var CARD_ID = 'nct-card';
  var STYLE_ID = 'nct-style';
  var LS_KEY = 'noonCirTracker.v1';
  var LS_TEXT_KEY = 'noonCirTracker.text.v1';
  var OPEN_KEY = 'noonCirTracker.open';

  var BATCH_SIZE = 30;
  var QUIET_NET_MS = 140;
  var QUIET_DOM_MS = 900;
  var BATCH_MAX_MS = 15000;
  var SINGLE_MAX_MS = 10000;
  var NO_ACTIVITY_MS = 3000;
  var FALLBACK_MAX = 40;
  var GAP_MS = 25;
  var MAX_EVENTS = 60;
  var MAX_REFS = 5000;
  var LOOKUP_MAX = 5000;

  var LEG_URL = '/_svc/express-api-v1/control/search/creq-leg';
  var LEG_START = 8, LEG_MIN = 1, LEG_MAX = 20;
  var REPORT_START = 3, REPORT_MIN = 1, REPORT_MAX = 5;
  var TPL_TTL_MS = 5 * 60 * 1000;
  var FRESH_TTL_MS = 60 * 1000;
  var TERMINAL_TTL_MS = 30 * 60 * 1000;
  var VIRT_THRESHOLD = 150;
  var VIRT_OVERSCAN_PX = 480;

  var STATES = ['picked', 'assigned', 'attempted', 'preassigned', 'notassigned', 'held', 'canceled', 'tpl', 'nodata'];
  var STATE_ORDER = Object.create(null);
  STATES.forEach(function (s, i) { STATE_ORDER[s] = i; });
  STATE_ORDER.pending = 1.5;

  var LABEL = { picked: 'Picked', assigned: 'Assigned (no attempt)', attempted: 'Attempted', preassigned: 'Pre-assigned', notassigned: 'Not assigned', held: 'Held', canceled: 'Canceled', tpl: 'TPL', nodata: '-', pending: 'Checking...' };
  var COLOR = { picked: '#d6f5d6', assigned: '#fff4bf', attempted: '#ffd9b0', preassigned: '#d3f4f1', notassigned: '#cdeafd', held: '#e7ddf8', canceled: '#ffdbe5', tpl: '#e7ddf8', nodata: '#eceef2', pending: '#f5f6fa' };
  var LATE_STATES = { assigned: 1, attempted: 1, preassigned: 1, notassigned: 1 };
  var FORBIDDEN_HEADERS = { 'content-length': 1, host: 1, cookie: 1, origin: 1, referer: 1, connection: 1, 'accept-encoding': 1, 'user-agent': 1 };

  function log() { try { console.log.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function err() { try { console.error.apply(console, [TAG].concat([].slice.call(arguments))); } catch (e) {} }
  function now() { return performance.now(); }
  function sleep(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }

  /* ---------------- helpers ---------------- */
  var RE_CANCEL = /cancel|cancelled|rejected/;
  var RE_PICKED = /picked|pick_up_done|shipment_picked/;
  var RE_PREASS = /pre_?assigned/;
  var RE_NOTASS = /not_?assigned|unassigned/;
  var RE_ASSIGN = /assigned/;
  var RE_WITH_DA = /with\s*da/i;
  var RE_WITH_DA_PREFIX = /^With DA/;
  var RE_PICK_EV = /picked up|picked_up|collected/i;
  var RE_AT_HUB = /at hub|received/i;
  var RE_TASK_ASS = /^pickup task (created|re-?assigned|assigned)/i;
  var RE_SUSPEND = /suspend/i;
  var RE_TK_SUFFIX = /\s*-\s*TK\S*$/i;
  var RE_PPD_DATE = /^(\d{4})-(\d{2})-(\d{2})/;
  var RE_TZ_TABLE = /^(.*\S)\s+(UTC|GMT|[A-Za-z]+\/[A-Za-z_]+)$/;
  var RE_ISO_TZ = /(z|[+-]\d{2}:?\d{2})$/i;

  function normState(raw) {
    if (raw == null) return null;
    if (raw === 'picked' || raw === 'assigned' || raw === 'preassigned' || raw === 'notassigned' || raw === 'canceled') return raw;
    var s = String(raw).toLowerCase().replace(/[^a-z0-9]+/g, '_');
    if (RE_CANCEL.test(s)) return 'canceled';
    if (RE_PICKED.test(s)) return 'picked';
    if (RE_PREASS.test(s)) return 'preassigned';
    if (RE_NOTASS.test(s)) return 'notassigned';
    if (RE_ASSIGN.test(s)) return 'assigned';
    return null;
  }
  function str(v) { return v == null ? '' : String(v).trim(); }
  function refLast(s) {
    var v = String(s), idx = v.lastIndexOf('::');
    return (idx >= 0 ? v.slice(idx + 2) : v).trim();
  }
  function refKey(s) { return refLast(s).toLowerCase(); }
  function pad2(n) { return (n < 10 ? '0' : '') + n; }
  function fmtLocal(ts) {
    var d = new Date(ts), hr = d.getHours();
    return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()) + ' ' +
      pad2(hr % 12 || 12) + ':' + pad2(d.getMinutes()) + ' ' + (hr >= 12 ? 'PM' : 'AM');
  }
  function dayStart(ts) {
    var d = new Date(ts);
    return new Date(d.getFullYear(), d.getMonth(), d.getDate()).getTime();
  }
  function parseTs(v) {
    if (v == null || v === '') return 0;
    if (typeof v === 'number') return v < 1e12 ? v * 1000 : v;
    var s = String(v).trim();
    if (!s) return 0;
    var c0 = s.charCodeAt(0);
    if (c0 >= 48 && c0 <= 57) {
      if (s.length >= 19 && s.charCodeAt(4) === 45 && s.charCodeAt(7) === 45) {
        var sep = s.charCodeAt(10);
        if (sep === 32) s = s.slice(0, 10) + 'T' + s.slice(11);
        if (sep === 32 || sep === 84) {
          if (!RE_ISO_TZ.test(s)) s += 'Z';
          var ti = Date.parse(s);
          return isNaN(ti) ? 0 : ti;
        }
      }
      if (/^\d+$/.test(s)) { var n = +s; return n < 1e12 ? n * 1000 : n; }
    }
    var m = RE_TZ_TABLE.exec(s);
    if (m) {
      var t0 = Date.parse(m[1] + (/^(UTC|GMT)$/.test(m[2]) ? ' UTC' : ''));
      return isNaN(t0) ? 0 : t0;
    }
    if (/^\d{4}-\d{2}-\d{2} /.test(s)) s = s.replace(' ', 'T');
    if (/^\d{4}-\d{2}-\d{2}T/.test(s) && !RE_ISO_TZ.test(s)) s += 'Z';
    var t = Date.parse(s);
    return isNaN(t) ? 0 : t;
  }
  function parseUtc(v) {
    if (!v) return 0;
    var s = String(v).trim();
    if (!s) return 0;
    if (!RE_ISO_TZ.test(s)) s += 'Z';
    var t = Date.parse(s);
    return isNaN(t) ? 0 : t;
  }
  function parseRetryAfter(hdr) {
    if (!hdr) return 0;
    var s = String(hdr).trim();
    if (/^\d+(\.\d+)?$/.test(s)) return Math.ceil(parseFloat(s) * 1000);
    var dt = Date.parse(s);
    return isNaN(dt) ? 0 : Math.max(0, dt - Date.now());
  }
  function ago(ts, nowMs) {
    if (!ts) return '';
    var diff = Math.max(0, (nowMs || Date.now()) - ts);
    var mins = Math.floor(diff / 60000);
    if (mins < 1) return '<1m';
    if (mins < 60) return mins + 'm';
    var hrs = Math.floor(mins / 60), m = mins % 60;
    if (hrs < 24) return hrs + 'h ' + m + 'm';
    return Math.floor(hrs / 24) + 'd ' + (hrs % 24) + 'h';
  }
  function parseRefs(text) {
    var seen = Object.create(null), out = [];
    var parts = String(text || '').split(/[\s,;|]+/);
    for (var i = 0; i < parts.length; i++) {
      var tok = parts[i].replace(/^["']+|["']+$/g, '');
      if (!tok) continue;
      var ref = refLast(tok);
      if (!ref) continue;
      var k = ref.toLowerCase();
      if (seen[k]) continue;
      seen[k] = 1;
      out.push({ key: k, ref: ref });
    }
    return out;
  }

  /* ---------------- data store ---------------- */
  var db = { refs: Object.create(null) };
  var currentList = [];
  var refMap = Object.create(null); // O(1) key -> display ref
  var dataVersion = 1;
  var cachedRows = null, cachedRowsVer = 0, cachedRowsDay = 0, cachedSummary = null;

  var runNote = '';
  var activeFilter = null;
  var activeRunFilter = null;
  var taValue = '';
  var batch = null;
  var running = false;
  var listAccepted = false;
  var pendingKeys = Object.create(null);
  var ppdPending = Object.create(null);
  var reportRunning = false;
  var card = null, ui = null;
  var origFetch = null;
  var reportTemplate = null; // learned from first real form submit for direct replay
  var learned = Object.create(null);

  function bumpData() { dataVersion++; }
  function rebuildRefMap(list) {
    refMap = Object.create(null);
    for (var i = 0; i < list.length; i++) {
      var it = list[i];
      refMap[it.key] = it.ref;
      if (db.refs[it.key]) db.refs[it.key].ref = it.ref;
    }
    bumpData();
  }
  function displayOf(key) {
    return refMap[key] || (db.refs[key] ? db.refs[key].ref : key);
  }
  function learnHeader(k, v) {
    var l = String(k).toLowerCase();
    if (l === 'n-hub' || l === 'x-locale' || l === 'x-platform') learned[l] = String(v);
  }
  function currentHub() {
    var c = document.querySelectorAll('[role="combobox"]');
    for (var i = 0; i < c.length; i++) {
      var t = (c[i].textContent || '').trim();
      if (/^[A-Z]{2,4}-[A-Z0-9]+$/.test(t)) return t;
    }
    return '';
  }
  function readOpen() { try { return localStorage.getItem(OPEN_KEY) === '1'; } catch (e) { return false; } }
  function applyOpen(o) {
    if (!card || !ui) return;
    card.classList.toggle('nct-open', o);
    ui.chev.textContent = o ? '\u25be' : '\u25b8';
    ui.head.setAttribute('aria-expanded', o ? 'true' : 'false');
    if (o) renderVisibleRows(true);
  }
  function toggleOpen() {
    var o = !(card && card.classList.contains('nct-open'));
    applyOpen(o);
    try { localStorage.setItem(OPEN_KEY, o ? '1' : '0'); } catch (e) {}
  }

  function getEntry(key, disp) {
    var e = db.refs[key];
    if (!e) {
      e = db.refs[key] = {
        ref: disp || key, events: [], evSet: null, eventsDirty: false,
        state: null, stateSrc: null, checkedAt: 0, ppd: '', zone: '', ppdAt: 0,
        legMetaOk: false, leg: null, extra: null, snap: null,
        ver: 1, _view: null, _vVer: 0, _vDay: 0
      };
    } else if (disp && !e.ref) {
      e.ref = disp;
    }
    return e;
  }
  function evKey(ev) { return ev.updated_at + '|' + ev.event_code + '|' + ev.username + '|' + ev.location_code + '|' + ev.location_name; }
  function sortEntryEvents(e) {
    if (!e.eventsDirty) return;
    e.events.sort(function (a, b) { return b.ts - a.ts; });
    if (e.events.length > MAX_EVENTS) {
      e.events.length = MAX_EVENTS;
      if (e.evSet) {
        e.evSet.clear();
        for (var i = 0; i < e.events.length; i++) e.evSet.add(evKey(e.events[i]));
      }
    }
    e.eventsDirty = false;
  }
  function addRecord(rec, state, src, seenMap) {
    var key = refKey(rec.job_ref);
    if (!key) return;
    var e = getEntry(key, refLast(rec.job_ref));
    if (e.snap) { e.snap = null; e.ver++; }
    var ev = {
      updated_at: str(rec.updated_at), event_code: str(rec.event_code), username: str(rec.username),
      held_reason: str(rec.held_reason), location_name: str(rec.location_name), location_code: str(rec.location_code),
      loc_type: str(rec.loc_type), loc_key: str(rec.loc_key), ts: parseTs(rec.updated_at)
    };
    if (!e.evSet) {
      e.evSet = new Set();
      for (var i = 0; i < e.events.length; i++) e.evSet.add(evKey(e.events[i]));
    }
    var k = evKey(ev);
    if (!e.evSet.has(k)) {
      e.evSet.add(k);
      e.events.push(ev);
      e.eventsDirty = true;
      e.ver++;
      bumpData();
    }
    var ns = normState(state);
    if (ns && (src === 'net' || !e.state || e.stateSrc === 'dom')) {
      if (e.state !== ns || e.stateSrc !== src) {
        e.state = ns; e.stateSrc = src; e.ver++; bumpData();
      }
    }
    if (seenMap) seenMap[key] = 1;
    else if (batch && batch.keys[key] && (src === 'net' || batch.mutated)) batch.seen[key] = 1;
  }
  function walk(node, st, src, depth, seenMap) {
    if (!node || typeof node !== 'object' || depth > 14) return;
    if (Array.isArray(node)) {
      for (var i = 0, len = node.length; i < len; i++) {
        var el = node[i];
        if (el && typeof el === 'object') {
          if (!Array.isArray(el) && typeof el.job_ref === 'string' && ('event_code' in el || 'updated_at' in el)) {
            addRecord(el, st || el.state, src, seenMap);
          } else {
            walk(el, st, src, depth + 1, seenMap);
          }
        }
      }
      return;
    }
    if (typeof node.job_ref === 'string' && ('event_code' in node || 'updated_at' in node)) {
      addRecord(node, st || node.state, src, seenMap);
      return;
    }
    var ns = typeof node.state === 'string' ? (normState(node.state) || node.state) : st;
    var keys = Object.keys(node);
    for (var j = 0; j < keys.length; j++) {
      var v = node[keys[j]];
      if (v && typeof v === 'object') walk(v, ns, src, depth + 1, seenMap);
    }
  }
  function firstNonWsChar(s) {
    for (var i = 0, n = Math.min(s.length, 64); i < n; i++) {
      var c = s.charCodeAt(i);
      if (c > 32) return c;
    }
    return 0;
  }
  function ingestText(t, seenMap) {
    if (typeof t !== 'string' || t.length < 12 || t.length > 30e6) return false;
    var c = firstNonWsChar(t);
    if (c !== 123 && c !== 91) return false; // '{' or '['
    if (t.indexOf('job_ref') < 0) return false;
    var parsed = JSON.parse(t);
    walk(parsed, null, 'net', 0, seenMap);
    return true;
  }

  /* ---------------- report request template capture & replay ---------------- */
  function cleanHeaders(raw) {
    var out = {};
    if (!raw) return out;
    if (typeof raw.forEach === 'function' && !Array.isArray(raw)) {
      raw.forEach(function (v, k) {
        var l = String(k).toLowerCase();
        if (!FORBIDDEN_HEADERS[l] && l.slice(0, 4) !== 'sec-' && l.slice(0, 6) !== 'proxy-') out[k] = String(v);
      });
    } else if (Array.isArray(raw)) {
      for (var i = 0; i < raw.length; i++) {
        var k = String(raw[i][0]), l = k.toLowerCase();
        if (!FORBIDDEN_HEADERS[l] && l.slice(0, 4) !== 'sec-' && l.slice(0, 6) !== 'proxy-') out[k] = String(raw[i][1]);
      }
    } else {
      var ks = Object.keys(raw);
      for (var j = 0; j < ks.length; j++) {
        var hk = ks[j], hl = hk.toLowerCase();
        if (!FORBIDDEN_HEADERS[hl] && hl.slice(0, 4) !== 'sec-' && hl.slice(0, 6) !== 'proxy-') out[hk] = String(raw[hk]);
      }
    }
    return out;
  }
  function matchRefList(tokens, keySet, expectedLen) {
    if (!tokens || tokens.length !== expectedLen) return false;
    for (var i = 0; i < tokens.length; i++) {
      if (!keySet[refKey(tokens[i])]) return false;
    }
    return true;
  }
  function findRefPathInJson(node, keySet, expectedLen, path, depth) {
    if (!node || typeof node !== 'object' || depth > 8) return null;
    if (Array.isArray(node)) {
      if (node.length === expectedLen && typeof node[0] === 'string' && matchRefList(node, keySet, expectedLen)) {
        if (expectedLen >= 2 || (path.length && /job_?ref/i.test(String(path[path.length - 1])))) {
          return { kind: 'json-array', path: path.slice() };
        }
      }
      for (var i = 0; i < node.length; i++) {
        if (node[i] && typeof node[i] === 'object') {
          path.push(i);
          var f = findRefPathInJson(node[i], keySet, expectedLen, path, depth + 1);
          path.pop();
          if (f) return f;
        }
      }
      return null;
    }
    var ks = Object.keys(node);
    for (var j = 0; j < ks.length; j++) {
      var k = ks[j], v = node[k];
      if (typeof v === 'string' && v.length >= 3) {
        var toks = v.split(',').map(function (x) { return x.trim(); }).filter(Boolean);
        if (matchRefList(toks, keySet, expectedLen) && (expectedLen >= 2 || /job_?ref/i.test(k))) {
          return { kind: 'json-string', path: path.concat([k]), sep: /,\s+/.test(v) ? ', ' : ',' };
        }
      } else if (v && typeof v === 'object') {
        path.push(k);
        var f2 = findRefPathInJson(v, keySet, expectedLen, path, depth + 1);
        path.pop();
        if (f2) return f2;
      }
    }
    return null;
  }
  function inspectReportCandidate(method, url, headers, body, b) {
    if (!b || !b.capturing) return null;
    var keySet = b.keys, expectedLen = b.refCount;
    if (!expectedLen) return null;
    var uStr = String(url || '');
    if (uStr.indexOf(LEG_URL) >= 0) return null;

    if (typeof body === 'string' && body.length >= 3) {
      var c = firstNonWsChar(body);
      if (c === 123 || c === 91) {
        try {
          var obj = JSON.parse(body);
          var hit = findRefPathInJson(obj, keySet, expectedLen, [], 0);
          if (hit) {
            return {
              kind: hit.kind, path: hit.path, sep: hit.sep || ',',
              method: String(method || 'POST').toUpperCase(), url: uStr,
              headers: cleanHeaders(headers), bodyStr: body, verified: false
            };
          }
        } catch (e) {}
      } else if (body.indexOf('=') >= 0) {
        try {
          var sp = new URLSearchParams(body);
          var foundKey = null, foundSep = ',';
          sp.forEach(function (v, k) {
            if (foundKey) return;
            var toks = v.split(',').map(function (x) { return x.trim(); }).filter(Boolean);
            if (matchRefList(toks, keySet, expectedLen) && (expectedLen >= 2 || /job_?ref/i.test(k))) {
              foundKey = k; foundSep = /,\s+/.test(v) ? ', ' : ',';
            }
          });
          if (foundKey) {
            return {
              kind: 'form-param', paramKey: foundKey, sep: foundSep,
              method: String(method || 'POST').toUpperCase(), url: uStr,
              headers: cleanHeaders(headers), bodyStr: body, verified: false
            };
          }
        } catch (e) {}
      }
    }
    if (uStr.indexOf('?') >= 0) {
      try {
        var u = new URL(uStr, location.origin);
        var qKey = null, qSep = ',';
        u.searchParams.forEach(function (v, k) {
          if (qKey) return;
          var toks = v.split(',').map(function (x) { return x.trim(); }).filter(Boolean);
          if (matchRefList(toks, keySet, expectedLen) && (expectedLen >= 2 || /job_?ref/i.test(k))) {
            qKey = k; qSep = /,\s+/.test(v) ? ', ' : ',';
          }
        });
        if (qKey) {
          return {
            kind: 'url-param', paramKey: qKey, sep: qSep,
            method: String(method || 'GET').toUpperCase(), url: uStr,
            headers: cleanHeaders(headers), bodyStr: typeof body === 'string' ? body : null, verified: false
          };
        }
      } catch (e) {}
    }
    return null;
  }
  function promoteCandidate(cand, hadRecords) {
    if (!cand) return;
    if (reportTemplate && reportTemplate.verified && !hadRecords) return;
    cand.verified = !!hadRecords;
    cand.capturedAt = Date.now();
    cand.hub = currentHub();
    reportTemplate = cand;
  }
  function buildReplayInit(tpl, refs) {
    var headers = {};
    var ks = Object.keys(tpl.headers || {});
    for (var i = 0; i < ks.length; i++) headers[ks[i]] = tpl.headers[ks[i]];
    var hub = learned['n-hub'] || currentHub();
    if (hub) {
      var hasHubKey = ks.filter(function (x) { return x.toLowerCase() === 'n-hub'; })[0];
      headers[hasHubKey || 'n-hub'] = hub;
    }
    var url = tpl.url, body = tpl.bodyStr;
    if (tpl.kind === 'json-string' || tpl.kind === 'json-array') {
      var obj = JSON.parse(tpl.bodyStr);
      var cur = obj;
      for (var p = 0; p < tpl.path.length - 1; p++) cur = cur[tpl.path[p]];
      cur[tpl.path[tpl.path.length - 1]] = tpl.kind === 'json-array' ? refs : refs.join(tpl.sep || ',');
      body = JSON.stringify(obj);
    } else if (tpl.kind === 'form-param') {
      var sp = new URLSearchParams(tpl.bodyStr);
      sp.set(tpl.paramKey, refs.join(tpl.sep || ','));
      body = sp.toString();
    } else if (tpl.kind === 'url-param') {
      var u = new URL(tpl.url, location.origin);
      u.searchParams.set(tpl.paramKey, refs.join(tpl.sep || ','));
      url = u.pathname + u.search;
    }
    var init = { method: tpl.method, headers: headers, credentials: 'same-origin', priority: 'high' };
    if (tpl.method !== 'GET' && tpl.method !== 'HEAD' && body != null) init.body = body;
    return { url: url, init: init };
  }
  async function replayReportBatch(keys) {
    if (!reportTemplate || typeof origFetch !== 'function') return { fallback: true };
    var refs = new Array(keys.length);
    for (var i = 0; i < keys.length; i++) refs[i] = displayOf(keys[i]);
    var req;
    try { req = buildReplayInit(reportTemplate, refs); } catch (e) { return { fallback: true }; }
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, BATCH_MAX_MS);
    if (ctl) req.init.signal = ctl.signal;
    var t0 = now();
    try {
      var res = await origFetch.call(window, req.url, req.init);
      if (res.status === 429) {
        return { rate: true, retryAfterMs: parseRetryAfter(res.headers && res.headers.get('retry-after')) };
      }
      if (res.status === 400 || res.status === 401 || res.status === 403 || res.status === 404 || res.status === 422) {
        return { fallback: true, error: 'HTTP ' + res.status };
      }
      if (!res.ok) return { retry: true, error: 'HTTP ' + res.status };
      var ct = (res.headers && res.headers.get('content-type')) || '';
      if (ct && !/json|text/i.test(ct)) return { fallback: true, error: 'non-json' };
      var data;
      try { data = await res.json(); } catch (e) { return { fallback: true, error: 'json-parse' }; }
      var seen = Object.create(null);
      walk(data, null, 'net', 0, seen);
      return { ok: true, seen: seen, nSeen: Object.keys(seen).length, ms: now() - t0 };
    } catch (e) {
      return { retry: true, error: e && e.name === 'AbortError' ? 'timeout' : String(e && e.message || e) };
    } finally {
      clearTimeout(to);
    }
  }

  /* ---------------- DOM fallback reader ---------------- */
  function normHeader(s) { return String(s).toLowerCase().trim().replace(/[^a-z0-9]+/g, '_').replace(/^_|_$/g, ''); }
  function findHeading(t) {
    var cap = t.querySelector('caption');
    if (cap && normState(cap.textContent)) return cap.textContent;
    var el = t;
    for (var up = 0; up < 6 && el && el !== document.body; up++) {
      var s = el.previousElementSibling, hops = 0;
      while (s && hops < 6) {
        var tx = (s.textContent || '').trim();
        if (tx && tx.length < 80 && !s.querySelector('table') && normState(tx)) return tx;
        s = s.previousElementSibling; hops++;
      }
      el = el.parentElement;
    }
    return null;
  }
  function readTables() {
    var tables = document.querySelectorAll('table');
    for (var ti = 0; ti < tables.length; ti++) {
      var t = tables[ti];
      if (card && card.contains(t)) continue;
      var hc = t.querySelectorAll('thead th');
      if (!hc.length) hc = t.querySelectorAll('tr:first-child th');
      var heads = new Array(hc.length);
      var idxRef = -1, idxEv = -1, idxUpd = -1;
      for (var hi = 0; hi < hc.length; hi++) {
        var hName = normHeader(hc[hi].textContent);
        heads[hi] = hName;
        if (hName === 'job_ref') idxRef = hi;
        else if (hName === 'event_code') idxEv = hi;
        else if (hName === 'updated_at') idxUpd = hi;
      }
      if (idxRef < 0 || (idxEv < 0 && idxUpd < 0)) continue;
      var heading = findHeading(t);
      var rows = t.querySelectorAll('tbody tr');
      for (var ri = 0; ri < rows.length; ri++) {
        var cells = rows[ri].children;
        var refTxt = cells[idxRef] ? cells[idxRef].textContent.trim() : '';
        if (!refTxt) continue;
        var rec = {};
        for (var i = 0; i < heads.length; i++) rec[heads[i]] = cells[i] ? cells[i].textContent.trim() : '';
        addRecord(rec, heading, 'dom', null);
      }
    }
  }

  /* ---------------- network hooks (gated + low overhead) ---------------- */
  function netStart() {
    var b = batch;
    if (b) { b.pending++; b.reqs++; b.lastNet = now(); }
    return b;
  }
  function netEnd(b) {
    if (b) { b.pending--; b.lastNet = now(); }
  }
  try {
    origFetch = window.fetch;
    var origOpen = XMLHttpRequest.prototype.open;
    var origSRH = XMLHttpRequest.prototype.setRequestHeader;
    var origSend = XMLHttpRequest.prototype.send;

    XMLHttpRequest.prototype.open = function (method, url) {
      try { this._nct = { method: String(method || 'GET').toUpperCase(), url: String(url || ''), headers: {} }; } catch (e) {}
      return origOpen.apply(this, arguments);
    };
    XMLHttpRequest.prototype.setRequestHeader = function (k, v) {
      try {
        learnHeader(k, v);
        if (this._nct) this._nct.headers[k] = v;
      } catch (e) {}
      return origSRH.apply(this, arguments);
    };
    XMLHttpRequest.prototype.send = function (body) {
      var self = this;
      var b = batch;
      var activeOnPage = !!b || !!(card && card.isConnected);
      var cand = null;
      if (b) {
        b = netStart();
        try {
          if (self._nct) cand = inspectReportCandidate(self._nct.method, self._nct.url, self._nct.headers, body, b);
        } catch (e) {}
      }
      if (activeOnPage || cand) {
        try {
          this.addEventListener('loadend', function () {
            var hadRec = false;
            try {
              if (self.status >= 200 && self.status < 300) {
                if (self.responseType === '' || self.responseType === 'text') {
                  hadRec = ingestText(self.responseText, null);
                } else if (self.responseType === 'json' && self.response) {
                  var beforeVer = dataVersion;
                  walk(self.response, null, 'net', 0, null);
                  hadRec = dataVersion !== beforeVer;
                }
                if (cand) promoteCandidate(cand, hadRec);
              }
            } catch (e) {}
            if (b) {
              if (hadRec) b.netHits++;
              netEnd(b);
            }
          });
        } catch (e) { err(e); }
      }
      return origSend.apply(this, arguments);
    };

    if (typeof origFetch === 'function') {
      window.fetch = function (input, init) {
        var url = '', method = 'GET', reqHeaders = null, reqBody = null;
        try {
          if (typeof input === 'string') url = input;
          else if (input && typeof input.url === 'string') { url = input.url; method = input.method || 'GET'; reqHeaders = input.headers; }
          if (init) {
            if (init.method) method = init.method;
            if (init.headers) reqHeaders = init.headers;
            if (init.body !== undefined) reqBody = init.body;
          }
          if (reqHeaders) {
            if (typeof reqHeaders.forEach === 'function' && !Array.isArray(reqHeaders)) reqHeaders.forEach(function (v, k) { learnHeader(k, v); });
            else if (Array.isArray(reqHeaders)) { for (var hi = 0; hi < reqHeaders.length; hi++) learnHeader(reqHeaders[hi][0], reqHeaders[hi][1]); }
            else { var hks = Object.keys(reqHeaders); for (var hj = 0; hj < hks.length; hj++) learnHeader(hks[hj], reqHeaders[hks[hj]]); }
          }
        } catch (e) {}

        var b = batch;
        var activeOnPage = !!b || !!(card && card.isConnected);
        var cand = null;
        if (b) {
          b = netStart();
          try { cand = inspectReportCandidate(method, url, reqHeaders, reqBody, b); } catch (e) {}
        }
        var p;
        try { p = origFetch.apply(this, arguments); } catch (e) { if (b) netEnd(b); throw e; }

        if (!activeOnPage && !cand) return p;

        p.then(function (res) {
          if (!res || !res.ok) { if (b) netEnd(b); return; }
          var ct = '';
          try { ct = (res.headers && res.headers.get('content-type')) || ''; } catch (e) {}
          if (ct && !/json|text/i.test(ct)) { if (b) netEnd(b); return; }
          var c;
          try { c = res.clone(); } catch (e) { if (b) netEnd(b); return; }
          c.text().then(function (t) {
            var hadRec = false;
            try {
              hadRec = ingestText(t, null);
              if (cand) promoteCandidate(cand, hadRec);
            } catch (e) {}
            if (b && hadRec) b.netHits++;
          }, function () {}).then(function () { if (b) netEnd(b); });
        }, function () { if (b) netEnd(b); });
        return p;
      };
    }
  } catch (e) { err('hook failed', e); }

  /* ---------------- derived view (O(1) memoized) ---------------- */
  function computePpdDays(ppd, st, todayMs) {
    if (!ppd || !LATE_STATES[st]) return 0;
    var m = RE_PPD_DATE.exec(ppd);
    if (!m) return 0;
    var d0 = new Date(+m[1], +m[2] - 1, +m[3]).getTime();
    return Math.round((todayMs - d0) / 86400000);
  }
  function computeWithDaDays(st, pickTs, loc, todayMs) {
    if (st !== 'picked' || !pickTs || !RE_WITH_DA_PREFIX.test(loc || '')) return 0;
    var n = Math.round((todayMs - dayStart(pickTs)) / 86400000);
    return n > 0 ? n : 0;
  }
  function finalizeViewMetrics(r, todayMs) {
    var d = computePpdDays(r.ppd, r.st, todayMs);
    r.late = d > 0 ? d : 0;
    r.future = d < 0 ? -d : 0;
    r.withDa = computeWithDaDays(r.st, r.pickTs, r.loc, todayMs);
    return r;
  }
  function computeSettledView(key, e, ref, todayMs) {
    if (e && e._view && e._vVer === e.ver && e._vDay === todayMs && e._view.ref === ref) return e._view;
    var r = { key: key, ref: ref, st: 'nodata', assigned: '', loc: '', code: '', time: '', ts: 0, note: '', ppd: e && e.ppd ? e.ppd : '', zone: e && e.zone ? e.zone : '', pickTs: 0, late: 0, future: 0, withDa: 0 };

    if (e && e.snap && !e.events.length) {
      var sn = e.snap;
      r.st = sn.s; r.assigned = sn.a || ''; r.loc = sn.l || ''; r.ppd = sn.p || ''; r.zone = sn.z || '';
      r.ts = sn.t || 0; r.time = r.ts ? fmtLocal(r.ts) : ''; r.note = sn.n || ''; r.pickTs = sn.w || 0;
      if (r.st === 'preassigned' || r.st === 'notassigned' || r.st === 'held') r.assigned = '';
      finalizeViewMetrics(r, todayMs);
      e._view = r; e._vVer = e.ver; e._vDay = todayMs;
      return r;
    }
    if (!e || !e.events.length) {
      if (e && e.extra) {
        var x = e.extra;
        r.st = x.st === 'jobpending' ? 'notassigned' : x.st;
        r.assigned = x.assigned || ''; r.loc = x.loc || ''; r.code = x.code || '';
        r.time = x.time || ''; r.ts = x.ts || 0;
        r.note = ((x.st === 'canceled' || x.st === 'held') && x.reason) ? x.reason : (x.note || '');
        if (r.st === 'preassigned' || r.st === 'notassigned' || r.st === 'held') r.assigned = '';
        finalizeViewMetrics(r, todayMs);
        e._view = r; e._vVer = e.ver; e._vDay = todayMs;
        return r;
      }
      r.note = e && e.checkedAt ? 'no events found' : 'not checked';
      if (e) { e._view = r; e._vVer = e.ver; e._vDay = todayMs; }
      return r;
    }

    sortEntryEvents(e);
    var evs = e.events;
    var st = e.state;
    if (!st) {
      var hasCancel = false, hasPicked = false, hasAssigned = false;
      for (var c = 0; c < evs.length; c++) {
        var ec = evs[c].event_code.toLowerCase();
        if (!hasCancel && /cancel|reject|refus/.test(ec)) { hasCancel = true; break; }
        if (!hasPicked && /picked up|picked_up|shipment received|at hub|collected/.test(ec)) hasPicked = true;
        if (!hasAssigned && evs[c].username && evs[c].username !== '-' && /task|assign/.test(ec)) hasAssigned = true;
      }
      st = hasCancel ? 'canceled' : hasPicked ? 'picked' : hasAssigned ? 'assigned' : 'preassigned';
    }

    var attemptTs = 0;
    if (st === 'assigned') {
      var ti = -1;
      for (var q = 0; q < evs.length; q++) {
        if (RE_TASK_ASS.test(evs[q].event_code)) { ti = q; break; }
      }
      var limitIdx = ti >= 0 ? ti : evs.length;
      var firstSuspend = null, firstHeld = null;
      for (var a = 0; a < limitIdx; a++) {
        var evA = evs[a];
        if (!firstSuspend && RE_SUSPEND.test(evA.event_code)) firstSuspend = evA;
        if (!firstHeld && evA.held_reason) firstHeld = evA;
        if (firstSuspend && firstHeld) break;
      }
      if (firstSuspend || firstHeld) {
        st = 'attempted';
        attemptTs = Math.max(firstSuspend ? firstSuspend.ts : 0, firstHeld ? firstHeld.ts : 0);
        r.note = firstHeld ? firstHeld.held_reason : firstSuspend.event_code.replace(RE_TK_SUFFIX, '');
      }
    }

    var lg = e.leg;
    if (lg && lg.legPicked && st !== 'picked') {
      st = 'picked'; r.note = 'dropoff opened';
    } else if (lg && st !== 'picked') {
      var cs = lg.st === 'jobpending' ? 'notassigned' : lg.st;
      if (cs === 'canceled' || cs === 'held' || cs === 'tpl' || ((cs === 'notassigned' || cs === 'preassigned') && lg.hasJob)) {
        st = cs; r.note = 'per creq-leg';
      }
    }
    if (st === 'canceled' || st === 'held') {
      var rhReason = '';
      for (var hIdx = 0; hIdx < evs.length; hIdx++) {
        if (evs[hIdx].held_reason) { rhReason = evs[hIdx].held_reason; break; }
      }
      r.note = (lg && lg.reason) || rhReason || r.note || '';
    }
    r.st = st;

    for (var i = 0; i < evs.length; i++) {
      if (evs[i].username && evs[i].username !== '-') { r.assigned = evs[i].username; break; }
    }
    if (st === 'preassigned' || st === 'notassigned' || st === 'held') r.assigned = '';
    if (st === 'attempted' && attemptTs && dayStart(attemptTs) < todayMs) r.assigned = '';

    for (var j = 0; j < evs.length; j++) {
      var xEv = evs[j];
      if (xEv.location_code || xEv.location_name) {
        var withDa = RE_WITH_DA.test(xEv.location_name);
        if (st === 'picked') {
          r.loc = withDa ? 'With DA' + (xEv.location_code ? ' (' + xEv.location_code + ')' : '') : (xEv.location_code || xEv.location_name);
          break;
        }
        r.loc = xEv.location_code || (withDa ? '' : xEv.location_name);
        if (r.loc) break;
      }
    }
    if (!r.loc && lg && lg.hub) r.loc = lg.hub;
    if (st === 'picked' && RE_WITH_DA_PREFIX.test(r.loc)) {
      var pickEv = null;
      for (var p = 0; p < evs.length; p++) {
        if (RE_PICK_EV.test(evs[p].event_code) && !RE_AT_HUB.test(evs[p].event_code)) { pickEv = evs[p]; break; }
      }
      r.pickTs = pickEv ? pickEv.ts : evs[0].ts;
    }
    r.code = evs[0].event_code;
    r.ts = evs[0].ts;
    r.time = evs[0].ts ? fmtLocal(evs[0].ts) : evs[0].updated_at;

    finalizeViewMetrics(r, todayMs);
    e._view = r; e._vVer = e.ver; e._vDay = todayMs;
    return r;
  }
  function view(key, todayMs) {
    var e = db.refs[key];
    var ref = refMap[key] || (e ? e.ref : key);
    if (running && (pendingKeys[key] || ppdPending[key])) {
      return { key: key, ref: ref, st: 'pending', assigned: '', loc: '', code: '', time: '', ts: 0, note: '', ppd: e && e.ppd ? e.ppd : '', zone: e && e.zone ? e.zone : '', pickTs: 0, late: 0, future: 0, withDa: 0 };
    }
    return computeSettledView(key, e, ref, todayMs || dayStart(Date.now()));
  }
  function isTerminalAtHub(key, todayMs) {
    var e = db.refs[key];
    if (!e || !e.checkedAt || !e.legMetaOk) return false;
    var r = computeSettledView(key, e, refMap[key] || e.ref || key, todayMs);
    return r.st === 'picked' && !!r.loc && !RE_WITH_DA_PREFIX.test(r.loc);
  }
  function isPastPpdRow(r) {
    return r.late > 0 && r.st !== 'attempted';
  }
  function getRowsAndSummary() {
    var todayMs = dayStart(Date.now());
    if (cachedRows && cachedRowsVer === dataVersion && cachedRowsDay === todayMs) {
      return { rows: cachedRows, summary: cachedSummary };
    }
    var n = currentList.length;
    var rows = new Array(n);
    var counts = Object.create(null);
    for (var si = 0; si < STATES.length; si++) counts[STATES[si]] = 0;
    var pastN = 0, futN = 0, daN = 0;
    for (var i = 0; i < n; i++) {
      var v = view(currentList[i].key, todayMs);
      v.i = i;
      rows[i] = v;
      if (counts[v.st] != null) counts[v.st]++;
      if (isPastPpdRow(v)) pastN++;
      if (v.future > 0) futN++;
      if (v.withDa > 0) daN++;
    }
    rows.sort(function (a, b) { return (STATE_ORDER[a.st] - STATE_ORDER[b.st]) || (a.i - b.i); });
    cachedRows = rows;
    cachedSummary = { counts: counts, pastN: pastN, futN: futN, daN: daN };
    cachedRowsVer = dataVersion;
    cachedRowsDay = todayMs;
    return { rows: rows, summary: cachedSummary };
  }

  /* ---------------- persistence (compact v3 tuples + separate draft key) ---------------- */
  var saveSnapTimer = null, saveTextTimer = null;
  var snapCache = [];
  function persistText() {
    clearTimeout(saveTextTimer);
    saveTextTimer = setTimeout(function () {
      try { localStorage.setItem(LS_TEXT_KEY, taValue); } catch (e) {}
    }, 200);
  }
  function takeSnap() {
    try {
      var rows = getRowsAndSummary().rows;
      var out = [];
      for (var i = 0; i < rows.length; i++) {
        var r = rows[i];
        if (r.st === 'pending') continue;
        var e = db.refs[r.key];
        var chkSec = e && e.checkedAt ? Math.floor(e.checkedAt / 1000) : 0;
        var meta = e && e.legMetaOk ? 1 : 0;
        out.push([r.key, r.ref, r.st, r.assigned, r.loc, r.ppd, r.zone, r.ts, r.note, r.pickTs || 0, chkSec, meta]);
      }
      snapCache = out;
    } catch (e) { err('snap', e); }
  }
  function persistSnap() {
    clearTimeout(saveSnapTimer);
    saveSnapTimer = setTimeout(function () {
      try {
        localStorage.setItem(LS_KEY, JSON.stringify({ v: 3, snap: snapCache, savedAt: Date.now() }));
        localStorage.setItem(LS_TEXT_KEY, taValue);
      } catch (e) {
        err('save failed', e);
        if (ui && ui.prog && !/storage is full/.test(ui.prog.textContent)) {
          ui.prog.textContent += ' (results could not be saved: browser storage is full)';
        }
      }
    }, 300);
  }
  function restore() {
    try {
      var savedText = null;
      try { savedText = localStorage.getItem(LS_TEXT_KEY); } catch (e) {}
      var raw = localStorage.getItem(LS_KEY);
      if (!raw) {
        if (savedText) { taValue = savedText; currentList = parseRefs(taValue); rebuildRefMap(currentList); }
        return;
      }
      var o = JSON.parse(raw);
      if (o && o.v === 3) {
        taValue = savedText != null ? savedText : (o.text || '');
        currentList = parseRefs(taValue);
        snapCache = o.snap || [];
        for (var i = 0; i < snapCache.length; i++) {
          var t = snapCache[i];
          var en = getEntry(t[0], t[1]);
          en.snap = { k: t[0], r: t[1], s: t[2], a: t[3], l: t[4], p: t[5], z: t[6], t: t[7], n: t[8], w: t[9] || 0 };
          en.ppd = t[5] || '';
          en.zone = t[6] || '';
          en.checkedAt = t[10] ? t[10] * 1000 : 1;
          en.legMetaOk = !!t[11];
          en.ver++;
        }
        rebuildRefMap(currentList);
      } else if (o && o.v === 2) {
        taValue = savedText != null ? savedText : (o.text || '');
        currentList = parseRefs(taValue);
        var oldSnap = o.snap || [];
        for (var j = 0; j < oldSnap.length; j++) {
          var x = oldSnap[j];
          var en2 = getEntry(x.k, x.r);
          en2.snap = x; en2.ppd = x.p || ''; en2.zone = x.z || ''; en2.checkedAt = 1;
          en2.legMetaOk = !!(x.p || x.z);
          en2.ver++;
        }
        rebuildRefMap(currentList);
      } else if (o && o.v === 1) {
        taValue = savedText != null ? savedText : (o.text || '');
        if (o.db && o.db.refs) {
          var ks = Object.keys(o.db.refs);
          for (var m = 0; m < ks.length; m++) {
            var old = o.db.refs[ks[m]];
            var en1 = getEntry(ks[m], old.ref);
            en1.events = old.events || [];
            en1.state = old.state || null;
            en1.stateSrc = old.stateSrc || null;
            en1.checkedAt = old.checkedAt || 0;
            en1.ppd = old.ppd || '';
            en1.zone = old.zone || '';
            for (var q = 0; q < en1.events.length; q++) en1.events[q].ts = parseTs(en1.events[q].updated_at);
            en1.eventsDirty = true;
            en1.ver++;
          }
        }
        currentList = parseRefs(taValue);
        rebuildRefMap(currentList);
        takeSnap();
      }
    } catch (e) { err('restore failed', e); }
  }

  /* ---------------- UI + Virtualized Table ---------------- */
  function h(tag, props) {
    var el = document.createElement(tag);
    if (props) {
      var ks = Object.keys(props);
      for (var k = 0; k < ks.length; k++) {
        var key = ks[k], v = props[key];
        if (key === 'class') el.className = v;
        else if (key === 'style') el.style.cssText = v;
        else if (key.slice(0, 2) === 'on') el.addEventListener(key.slice(2), v);
        else if (v !== false && v != null) el.setAttribute(key, v);
      }
    }
    for (var i = 2; i < arguments.length; i++) {
      var c = arguments[i];
      if (c == null || c === false) continue;
      el.appendChild(c.nodeType ? c : document.createTextNode(String(c)));
    }
    return el;
  }

  var CSS = [
    '#nct-card{background:#fff;border:1px solid #e2e5f1;border-radius:10px;padding:12px 14px;margin:12px 0;font-family:"Segoe UI",Arial,sans-serif;font-size:13px;color:#404553;box-sizing:border-box;max-width:100%}',
    '#nct-card *{box-sizing:border-box}',
    '#nct-card .nct-head{display:flex;align-items:center;gap:8px;cursor:pointer;user-select:none;outline:none}',
    '#nct-card.nct-open .nct-head{margin-bottom:8px}',
    '#nct-card .nct-title{font-weight:600;font-size:14px}',
    '#nct-card .nct-chev{display:inline-block;width:14px;color:#7e859b;font-size:12px}',
    '#nct-card .nct-sum{margin-left:auto;font-size:12px;color:#7e859b}',
    '#nct-card:not(.nct-open) .nct-body{display:none}',
    '#nct-card:not(.nct-open){padding-top:9px;padding-bottom:9px}',
    '#nct-card textarea{width:100%;min-height:84px;max-height:240px;resize:vertical;border:1px solid #e2e5f1;border-radius:6px;padding:8px 10px;font:12.5px/1.4 Consolas,"Segoe UI",monospace;color:#404553}',
    '#nct-card .nct-btns{display:flex;flex-wrap:wrap;gap:8px;margin:8px 0}',
    '#nct-card button.nct-b{border:1px solid #cfd4e6;background:#fff;color:#404553;border-radius:6px;padding:6px 12px;font:600 12.5px "Segoe UI",Arial,sans-serif;cursor:pointer}',
    '#nct-card button.nct-b:hover{background:#f3f5fb}',
    '#nct-card button.nct-b:disabled{opacity:.5;cursor:default}',
    '#nct-card button.nct-p{background:#3866df;border-color:#3866df;color:#fff}',
    '#nct-card button.nct-p:hover{background:#2f57c0}',
    '#nct-card .nct-prog{min-height:18px;color:#5b6477;font-size:12.5px;margin:2px 0 8px}',
    '#nct-card .nct-counts{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}',
    '#nct-card .nct-cnt{border-radius:12px;padding:3px 10px;font-size:12px;font-weight:600;color:#2b3440}',
    '#nct-card .nct-cnt.z{opacity:.45}',
    '#nct-card .nct-cnt.nct-click{cursor:pointer;user-select:none;outline:none}',
    '#nct-card .nct-cnt.nct-click:hover{filter:brightness(.95)}',
    '#nct-card .nct-cnt.z.nct-click{cursor:default}',
    '#nct-card .nct-cnt.act{box-shadow:0 0 0 2px #3866df;opacity:1}',
    '#nct-card .nct-empty td{text-align:center;color:#7e859b;padding:14px}',
    '#nct-card .nct-wrap{overflow-x:auto}',
    '#nct-card .nct-wrap.nct-virt{max-height:560px;overflow-y:auto;border:1px solid #eef0f7;border-radius:6px}',
    '#nct-card .nct-wrap.nct-virt .nct-t thead th{position:sticky;top:0;background:#fff;z-index:2;box-shadow:0 1px 0 #e2e5f1}',
    '#nct-card table.nct-t{width:100%;border-collapse:collapse}',
    '#nct-card .nct-t th{text-align:left;font-size:11.5px;color:#7e859b;font-weight:600;padding:6px 8px;border-bottom:1px solid #e2e5f1;white-space:nowrap}',
    '#nct-card .nct-t td{padding:6px 8px;border-bottom:1px solid rgba(0,0,0,.06);vertical-align:top;color:#2b3440}',
    '#nct-card .nct-sp td{padding:0!important;border:0!important;background:transparent!important}',
    '#nct-card .nct-ref{cursor:pointer;font-family:Consolas,monospace;font-weight:600;white-space:nowrap}',
    '#nct-card .nct-ref:hover{text-decoration:underline}',
    '#nct-card .nct-ago{display:inline-block;margin-left:8px;padding:1px 9px;border-radius:999px;background:rgba(255,255,255,.85);color:#17406b;font-size:11px;font-weight:700;white-space:nowrap;vertical-align:1px;box-shadow:0 0 0 1px rgba(0,0,0,.07)}',
    '#nct-card .nct-ago::before{content:"";display:inline-block;width:5px;height:5px;border-radius:50%;background:#3b82c4;margin-right:5px;vertical-align:1px}',
    '#nct-card .nct-late{display:inline-block;margin-left:8px;padding:1px 8px;border-radius:999px;background:#ffd0cb;color:#a4160c;font-size:11px;font-weight:700;vertical-align:1px}',
    '#nct-card .nct-flag{display:inline-block;margin-left:8px;padding:1px 8px;border-radius:999px;background:#d93025;color:#fff;font-size:11px;font-weight:700;vertical-align:1px}',
    '#nct-card .nct-soon{display:inline-block;margin-left:8px;padding:1px 8px;border-radius:999px;background:#d6e8ff;color:#0b4f7a;font-size:11px;font-weight:700;vertical-align:1px}',
    '#nct-card .nct-sub{font-size:11px;color:#5b6477}',
    '#nct-card .nct-re{border:0;background:transparent;cursor:pointer;font-size:15px;color:#3866df;padding:0 4px}',
    '#nct-card .nct-re:disabled{opacity:.4;cursor:default}',
    '@media (max-width:640px){#nct-card{padding:10px}#nct-card .nct-c-last{display:none}#nct-card .nct-t td,#nct-card .nct-t th{padding:5px 5px;font-size:12px}}'
  ].join('\n');

  function copyText(text) {
    function fallback() {
      var ta = h('textarea', { style: 'position:fixed;left:-9999px;top:0' });
      ta.value = text; document.body.appendChild(ta); ta.select();
      try { document.execCommand('copy'); } catch (e) {}
      ta.remove();
    }
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(text).catch(fallback);
      else fallback();
    } catch (e) { fallback(); }
  }
  function setProg(t) { if (ui) ui.prog.textContent = t; }

  function rowVisible(r) {
    if (!activeFilter) return true;
    if (running && r.st === 'pending' && activeRunFilter === activeFilter) return true;
    if (activeFilter === 'past') return isPastPpdRow(r);
    if (activeFilter === 'future') return r.future > 0;
    if (activeFilter === 'withda') return r.withDa > 0;
    return r.st === activeFilter;
  }
  function getActiveFilterKeys() {
    if (!activeFilter) return [];
    bumpData();
    var rows = getRowsAndSummary().rows;
    var seen = Object.create(null);
    var keys = [];
    for (var i = 0; i < rows.length; i++) {
      var r = rows[i];
      if (!rowVisible(r)) continue;
      if (seen[r.key]) continue;
      seen[r.key] = 1;
      keys.push(r.key);
    }
    return keys;
  }
  function filterName() {
    if (!activeFilter) return '';
    return activeFilter === 'past' ? 'Past PPD' : activeFilter === 'future' ? 'Future PPD' : activeFilter === 'withda' ? 'With DA 1d+' : (LABEL[activeFilter] || activeFilter);
  }
  function setFilter(key) {
    activeFilter = (key === activeFilter) ? null : key;
    if (ui && ui.wrap) ui.wrap.scrollTop = 0;
    render();
  }
  function chip(label, key, n, style, title) {
    var on = key !== null && activeFilter === key;
    return h('span', {
      class: 'nct-cnt nct-click' + (n || key === null ? '' : ' z') + (on ? ' act' : ''),
      style: style,
      title: title || (key === null ? 'Show all' : 'Click to filter / click again to clear'),
      role: 'button', tabindex: '0', 'aria-pressed': on ? 'true' : 'false',
      onclick: function () { if (n || on || key === null) setFilter(key); },
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); if (n || on || key === null) setFilter(key); } }
    }, label + ' ' + n);
  }

  /* Virtual scroll state */
  var vShown = [];
  var vTops = new Int32Array(1);
  var vTotalH = 0;
  var vTotalRows = 0;
  var lastStart = -1, lastEnd = -1;
  var scrollRaf = 0;
  var perfRenderCount = 0, perfRenderMs = 0;

  function buildRowElement(r, nowMs) {
    var bg = COLOR[r.st] || '#fff';
    var tr = document.createElement('tr');
    tr.style.background = bg;
    tr.setAttribute('data-key', r.key);
    tr.setAttribute('data-ref', r.ref);

    var tdRef = document.createElement('td');
    tdRef.className = 'nct-ref';
    tdRef.title = 'Click to copy';
    tdRef.textContent = r.ref;
    tr.appendChild(tdRef);

    var tdSt = document.createElement('td');
    tdSt.style.cssText = 'font-weight:600;white-space:nowrap';
    tdSt.appendChild(document.createTextNode(LABEL[r.st] || r.st));
    if (r.withDa) {
      var fl = document.createElement('span');
      fl.className = 'nct-flag';
      fl.title = 'Picked on ' + fmtLocal(r.pickTs).slice(0, 10) + ' and still with the DA';
      fl.textContent = 'With DA ' + r.withDa + 'd';
      tdSt.appendChild(fl);
    }
    if (r.note) {
      var sub = document.createElement('div');
      sub.className = 'nct-sub';
      sub.textContent = r.note;
      tdSt.appendChild(sub);
    }
    tr.appendChild(tdSt);

    var tdAss = document.createElement('td');
    tdAss.textContent = r.assigned || '-';
    tr.appendChild(tdAss);

    var tdLoc = document.createElement('td');
    tdLoc.textContent = r.loc || '-';
    tr.appendChild(tdLoc);

    var tdZone = document.createElement('td');
    tdZone.style.whiteSpace = 'nowrap';
    tdZone.textContent = r.zone || '-';
    tr.appendChild(tdZone);

    var tdPpd = document.createElement('td');
    tdPpd.style.whiteSpace = 'nowrap';
    tdPpd.appendChild(document.createTextNode(ppdPending[r.key] ? '...' : (r.ppd || '-')));
    if (r.late) {
      var lt = document.createElement('span');
      lt.className = 'nct-late';
      lt.title = 'Past PPD and not picked yet';
      lt.textContent = r.late + 'd late';
      tdPpd.appendChild(lt);
    } else if (r.future) {
      var ft = document.createElement('span');
      ft.className = 'nct-soon';
      ft.title = 'PPD still ahead';
      ft.textContent = 'in ' + r.future + 'd';
      tdPpd.appendChild(ft);
    }
    tr.appendChild(tdPpd);

    var tdLast = document.createElement('td');
    tdLast.className = 'nct-c-last';
    if (r.time) {
      var dv = document.createElement('div');
      dv.appendChild(document.createTextNode(r.time));
      if (r.ts) {
        var ag = document.createElement('span');
        ag.className = 'nct-ago';
        ag.title = 'Time since this action';
        ag.textContent = ago(r.ts, nowMs) + ' ago';
        dv.appendChild(ag);
      }
      tdLast.appendChild(dv);
    } else {
      tdLast.textContent = '-';
    }
    tr.appendChild(tdLast);

    var tdRe = document.createElement('td');
    var btn = document.createElement('button');
    btn.className = 'nct-re';
    btn.type = 'button';
    btn.title = 'Re-check';
    btn.disabled = running;
    btn.textContent = '\u21bb';
    tdRe.appendChild(btn);
    tr.appendChild(tdRe);

    return tr;
  }

  function lowerBound(arr, target, len) {
    var lo = 0, hi = len;
    while (lo < hi) {
      var mid = (lo + hi) >>> 1;
      if (arr[mid] < target) lo = mid + 1;
      else hi = mid;
    }
    return lo;
  }
  function makeSpacer(px) {
    var tr = document.createElement('tr');
    tr.className = 'nct-sp';
    var td = document.createElement('td');
    td.colSpan = 8;
    td.style.height = px + 'px';
    tr.appendChild(td);
    return tr;
  }
  function renderVisibleRows(force) {
    if (!ui) return;
    var n = vShown.length;
    if (!n) {
      if (force || lastStart !== 0 || lastEnd !== 0) {
        ui.tbody.textContent = '';
        if (vTotalRows > 0) {
          ui.tbody.appendChild(h('tr', { class: 'nct-empty' }, h('td', { colspan: '8' }, 'No rows match this filter')));
        }
        lastStart = 0; lastEnd = 0;
      }
      return;
    }
    var nowMs = Date.now();
    if (n <= VIRT_THRESHOLD) {
      if (!force && lastStart === 0 && lastEnd === n) return;
      var frag = document.createDocumentFragment();
      for (var i = 0; i < n; i++) frag.appendChild(buildRowElement(vShown[i], nowMs));
      ui.tbody.textContent = '';
      ui.tbody.appendChild(frag);
      lastStart = 0; lastEnd = n;
      return;
    }
    var scrollTop = ui.wrap ? ui.wrap.scrollTop : 0;
    var viewH = (ui.wrap && ui.wrap.clientHeight) ? ui.wrap.clientHeight : 560;
    var topTarget = Math.max(0, scrollTop - VIRT_OVERSCAN_PX);
    var botTarget = scrollTop + viewH + VIRT_OVERSCAN_PX;
    var startIdx = Math.max(0, lowerBound(vTops, topTarget, n) - 1);
    var endIdx = Math.min(n, lowerBound(vTops, botTarget, n) + 1);
    if (!force && startIdx === lastStart && endIdx === lastEnd) return;

    var fragV = document.createDocumentFragment();
    var topPad = vTops[startIdx];
    var botPad = Math.max(0, vTotalH - vTops[endIdx]);
    if (topPad > 0) fragV.appendChild(makeSpacer(topPad));
    for (var j = startIdx; j < endIdx; j++) fragV.appendChild(buildRowElement(vShown[j], nowMs));
    if (botPad > 0) fragV.appendChild(makeSpacer(botPad));
    ui.tbody.textContent = '';
    ui.tbody.appendChild(fragV);
    lastStart = startIdx; lastEnd = endIdx;
  }

  var renderTimer = 0, renderRaf = 0;
  function scheduleRender() {
    if (renderTimer || renderRaf) return;
    var delay = currentList.length > 500 ? 220 : 80;
    renderTimer = setTimeout(function () {
      renderTimer = 0;
      renderRaf = requestAnimationFrame(function () {
        renderRaf = 0;
        render();
      });
    }, delay);
  }
  function render() {
    if (!ui) return;
    var rt0 = now();
    try {
      var res = getRowsAndSummary();
      var rows = res.rows, s = res.summary, counts = s.counts;
      var shown = activeFilter ? rows.filter(rowVisible) : rows;
      vShown = shown;
      vTotalRows = rows.length;

      ui.sum.textContent = rows.length
        ? (activeFilter ? shown.length + ' of ' + rows.length + ' refs \u00b7 ' + filterName() : rows.length + ' refs') + (running ? ' \u00b7 running...' : '')
        : '';

      ui.counts.textContent = '';
      ui.counts.appendChild(chip('Total', null, rows.length, 'background:#eef0f7', 'Show all'));
      for (var si = 0; si < STATES.length; si++) {
        var stKey = STATES[si];
        if (stKey === 'nodata' || (stKey === 'tpl' && !counts.tpl)) continue;
        ui.counts.appendChild(chip(LABEL[stKey], stKey, counts[stKey], 'background:' + COLOR[stKey]));
      }
      ui.counts.appendChild(chip('Past PPD', 'past', s.pastN, 'background:#ffd0cb;color:#a4160c', 'Past PPD (excluding Attempted) and not picked yet - click to filter'));
      ui.counts.appendChild(chip('Future PPD', 'future', s.futN, 'background:#d6e8ff;color:#0b4f7a', 'PPD still ahead and not picked yet - click to filter'));
      ui.counts.appendChild(chip('With DA 1d+', 'withda', s.daN, 'background:#d93025;color:#fff', 'Picked on an earlier day and still with the DA - click to filter'));

      var useVirt = shown.length > VIRT_THRESHOLD;
      ui.wrap.classList.toggle('nct-virt', useVirt);
      if (useVirt) {
        if (vTops.length < shown.length + 1) vTops = new Int32Array(shown.length + 1);
        var y = 0;
        for (var i = 0; i < shown.length; i++) {
          vTops[i] = y;
          y += shown[i].note ? 46 : 31;
        }
        vTops[shown.length] = y;
        vTotalH = y;
      }

      if (card && card.classList.contains('nct-open')) renderVisibleRows(true);
      ui.btnTrack.disabled = running;
      ui.btnForce.disabled = running;
      ui.btnForce.title = activeFilter
        ? ('Bypass cache and re-fetch only shipments in "' + filterName() + '"')
        : 'Bypass cache and re-fetch every pasted CIR';
      ui.btnClear.disabled = running;

      perfRenderCount++;
      perfRenderMs += (now() - rt0);
    } catch (e) { err('render', e); }
  }

  function toTSV() {
    var rows = getRowsAndSummary().rows;
    var nowMs = Date.now();
    var lines = [['Job ref', 'State', 'Assigned to', 'Location', 'Country zone', 'PPD', 'Days past PPD', 'Days to PPD', 'Days with DA', 'Last event', 'Last event time', 'Ago', 'Note'].join('\t')];
    for (var i = 0; i < rows.length; i++) {
      var r = rows[i];
      if (!rowVisible(r)) continue;
      var cols = [r.ref, LABEL[r.st] || r.st, r.assigned, r.loc, r.zone, r.ppd, r.late || '', r.future || '', r.withDa || '', r.code, r.time, ago(r.ts, nowMs), r.note];
      for (var c = 0; c < cols.length; c++) cols[c] = String(cols[c] || '').replace(/[\t\r\n]+/g, ' ');
      lines.push(cols.join('\t'));
    }
    return lines.join('\n');
  }

  function build() {
    var ta = h('textarea', { placeholder: 'Paste CIRs here: one per line or separated by comma / space / ; / |  (noon::RPK-... is fine)', spellcheck: 'false' });
    ta.value = taValue;
    ta.addEventListener('input', function () { taValue = ta.value; persistText(); });
    var btnTrack = h('button', { class: 'nct-b nct-p', type: 'button', onclick: function () { trackAll(false); } }, 'Track all');
    var btnForce = h('button', { class: 'nct-b', type: 'button', title: 'Bypass cache and re-fetch every pasted CIR', onclick: function () { trackAll(true); } }, 'Force refresh');
    var btnCopy = h('button', { class: 'nct-b', type: 'button', onclick: function () { copyText(toTSV()); setProg('Table copied (TSV)' + (activeFilter ? ' - filtered: ' + filterName() : '')); } }, 'Copy table');
    var btnClear = h('button', { class: 'nct-b', type: 'button', onclick: clearAll }, 'Clear');
    var prog = h('div', { class: 'nct-prog' });
    var counts = h('div', { class: 'nct-counts' });
    var tbody = h('tbody');
    tbody.addEventListener('click', function (ev) {
      var target = ev.target;
      if (!target) return;
      var reBtn = target.closest ? target.closest('button.nct-re') : null;
      if (reBtn) {
        if (running) return;
        var tr1 = reBtn.closest('tr');
        var key = tr1 && tr1.getAttribute('data-key');
        if (key) runRefs([key], false, true);
        return;
      }
      var refTd = target.closest ? target.closest('td.nct-ref') : null;
      if (refTd) {
        var tr2 = refTd.closest('tr');
        var ref = tr2 && tr2.getAttribute('data-ref');
        if (ref) { copyText(ref); setProg('Copied ' + ref); }
      }
    });
    var table = h('table', { class: 'nct-t' },
      h('thead', null, h('tr', null, h('th', null, 'Job ref'), h('th', null, 'State'), h('th', null, 'Assigned to'), h('th', null, 'Location'), h('th', null, 'Country zone'), h('th', null, 'PPD'), h('th', { class: 'nct-c-last' }, 'Last event'), h('th', null, ''))),
      tbody);
    var wrap = h('div', { class: 'nct-wrap' }, table);
    wrap.addEventListener('scroll', function () {
      if (vShown.length <= VIRT_THRESHOLD || scrollRaf) return;
      scrollRaf = requestAnimationFrame(function () {
        scrollRaf = 0;
        renderVisibleRows(false);
      });
    }, { passive: true });
    var chev = h('span', { class: 'nct-chev' }, '\u25b8');
    var sum = h('span', { class: 'nct-sum' });
    var head = h('div', {
      class: 'nct-head', role: 'button', tabindex: '0', title: 'Show / hide the tracker', onclick: toggleOpen,
      onkeydown: function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); toggleOpen(); } }
    }, chev, h('span', { class: 'nct-title' }, 'CIR bulk tracker'), sum);
    var body = h('div', { class: 'nct-body' }, ta,
      h('div', { class: 'nct-btns' }, btnTrack, btnForce, btnCopy, btnClear), prog, counts, wrap);
    var el = h('div', { id: CARD_ID }, head, body);
    ui = { head: head, chev: chev, sum: sum, ta: ta, btnTrack: btnTrack, btnForce: btnForce, btnCopy: btnCopy, btnClear: btnClear, prog: prog, counts: counts, tbody: tbody, wrap: wrap };
    return el;
  }

  /* ---------------- form querying (Batch 1 + fallback) ---------------- */
  function findForm() {
    var i = document.querySelector('input[name="job_refs"]');
    return i ? (i.form || i.closest('form')) : null;
  }
  function setInput(input, v) {
    var setter = Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, 'value').set;
    setter.call(input, v);
    input.dispatchEvent(new Event('input', { bubbles: true }));
    input.dispatchEvent(new Event('change', { bubbles: true }));
  }
  function submitForm(form) {
    var btn = form.querySelector('button[type="submit"]');
    if (btn && !btn.disabled) btn.click();
    else if (typeof form.requestSubmit === 'function') form.requestSubmit();
    else form.dispatchEvent(new Event('submit', { bubbles: true, cancelable: true }));
  }
  function settle(b) {
    return new Promise(function (resolve) {
      var iv = setInterval(function () {
        var t = now();
        var quietNet = t - b.lastNet;
        var quietDom = t - b.lastDom;
        var how = null;
        if (b.reqs > 0 && b.pending <= 0 && quietNet >= QUIET_NET_MS) how = 'settled';
        else if (b.reqs === 0 && b.mutated && quietDom >= QUIET_DOM_MS) how = 'settled-dom';
        else if (b.reqs === 0 && !b.mutated && t - b.t0 > NO_ACTIVITY_MS) how = 'no-activity';
        else if (t - b.t0 >= b.max) how = 'timeout';
        if (how) { clearInterval(iv); resolve(how); }
      }, 30);
    });
  }
  var batchMo = null;
  function startBatchObserver() {
    if (batchMo) return;
    batchMo = new MutationObserver(function (muts) {
      var b = batch;
      if (!b) return;
      for (var i = 0; i < muts.length; i++) {
        if (!(card && card.contains(muts[i].target))) { b.lastDom = now(); b.mutated = true; break; }
      }
    });
    batchMo.observe(document.body, { childList: true, subtree: true });
  }
  function stopBatchObserver() {
    if (batchMo) { batchMo.disconnect(); batchMo = null; }
  }
  async function queryBatch(keys, max, capture) {
    var form = findForm();
    if (!form) throw new Error('job_refs form not found');
    var input = form.querySelector('input[name="job_refs"]');
    var keyMap = Object.create(null);
    var dispList = new Array(keys.length);
    for (var i = 0; i < keys.length; i++) {
      keyMap[keys[i]] = 1;
      dispList[i] = displayOf(keys[i]);
    }
    var ts0 = now();
    batch = {
      keys: keyMap, refCount: keys.length, seen: Object.create(null),
      pending: 0, reqs: 0, netHits: 0, mutated: false, capturing: !!capture,
      t0: ts0, lastNet: ts0, lastDom: ts0, max: max
    };
    startBatchObserver();
    try {
      setInput(input, dispList.join(','));
      await sleep(0);
      batch.t0 = batch.lastNet = batch.lastDom = now();
      batch.mutated = false;
      submitForm(form);
      var how = await settle(batch);
      var nSeen = Object.keys(batch.seen).length;
      if (!nSeen) {
        try { readTables(); } catch (e) { err('readTables', e); }
        nSeen = Object.keys(batch.seen).length;
      }
      var b = batch; batch = null;
      return { seen: b.seen, nSeen: nSeen, how: how, reqs: b.reqs };
    } finally {
      batch = null;
      stopBatchObserver();
    }
  }
  function chunk(arr, n) {
    var o = [];
    for (var i = 0; i < arr.length; i += n) o.push(arr.slice(i, i + n));
    return o;
  }

  /* ---------------- creq-leg lookup (AIMD + latency-aware dynamic pool) ---------------- */
  async function fetchLeg(ref, priority) {
    if (typeof origFetch !== 'function') return { error: 'fetch unavailable' };
    var hd = {
      'content-type': 'application/json',
      'accept': 'application/json, text/plain, */*',
      'x-platform': learned['x-platform'] || 'web',
      'x-locale': learned['x-locale'] || 'uae-en'
    };
    var hub = learned['n-hub'] || currentHub();
    if (hub) hd['n-hub'] = hub;
    var ctl = typeof AbortController === 'function' ? new AbortController() : null;
    var to = setTimeout(function () { if (ctl) ctl.abort(); }, SINGLE_MAX_MS);
    var t0 = now();
    try {
      var res = await origFetch.call(window, LEG_URL, {
        method: 'POST', headers: hd, body: JSON.stringify({ client_ref: ref }),
        credentials: 'same-origin', priority: priority || 'auto', signal: ctl ? ctl.signal : undefined
      });
      if (res.status === 429) {
        return { rate: true, retryAfterMs: parseRetryAfter(res.headers && res.headers.get('retry-after')) };
      }
      if (!res.ok) return { error: 'HTTP ' + res.status };
      return { json: await res.json(), ms: now() - t0 };
    } catch (e) {
      return { error: e && e.name === 'AbortError' ? 'timeout' : String(e && e.message || e) };
    } finally {
      clearTimeout(to);
    }
  }
  function mapJobStatus(v) {
    var x = String(v || '').toLowerCase().replace(/[^a-z0-9]+/g, '_');
    if (!x) return null;
    if (/cancel/.test(x)) return 'canceled';
    if (/pre_?assigned/.test(x)) return 'preassigned';
    if (/not_?assigned|unassigned|pending/.test(x)) return 'notassigned';
    if (/assigned|locked/.test(x)) return 'assigned';
    if (/picked|complet|success|done/.test(x)) return 'picked';
    return null;
  }
  function legToExtra(j) {
    var rows = (j && j.rows) || [];
    if (!rows.length) return { st: 'nodata', ppd: '', zone: '', note: 'not found in creq-leg', checkedAt: Date.now() };
    var r = rows[0];
    if (rows.length > 1) {
      var bestIdx = 0, bestPick = ((rows[0].creq_leg || {}).creq_leg_type === 'pickup') ? 1 : 0, bestTs = parseUtc((rows[0].creq_leg || {}).created_at);
      for (var ri = 1; ri < rows.length; ri++) {
        var rl = rows[ri].creq_leg || {};
        var rp = rl.creq_leg_type === 'pickup' ? 1 : 0;
        var rt = parseUtc(rl.created_at);
        if (rp > bestPick || (rp === bestPick && rt > bestTs)) {
          bestIdx = ri; bestPick = rp; bestTs = rt;
        }
      }
      r = rows[bestIdx];
    }
    var leg = r.creq_leg || {}, creq = r.creq || {};
    var jobs = r.creq_leg_jobs || [];
    var job = null;
    if (jobs.length === 1) {
      job = jobs[0];
    } else if (jobs.length > 1) {
      job = jobs[0];
      var jAct = job.is_active ? 1 : 0, jId = job.id_creq_leg_job || 0, jTs = parseUtc(job.created_at);
      for (var ji = 1; ji < jobs.length; ji++) {
        var cand = jobs[ji];
        var cAct = cand.is_active ? 1 : 0, cId = cand.id_creq_leg_job || 0, cTs = parseUtc(cand.created_at);
        if (cAct > jAct || (cAct === jAct && (cId > jId || (cId === jId && cTs > jTs)))) {
          job = cand; jAct = cAct; jId = cId; jTs = cTs;
        }
      }
    }
    var ppd = str(leg.scheduled_date);
    var zone = str(leg.country_zone_code || (job && job.country_zone));
    var jobSt = job ? str(job.job_status) : '', legSt = str(leg.creq_leg_status), creqSt = str(creq.creq_status);
    var assigned = job ? str(job.assigned_username || job.assigned_user) : '';

    var lastTs = 0, dropLeg = null;
    for (var k = 0; k < rows.length; k++) {
      var xRow = rows[k], xl = xRow.creq_leg || {};
      var lUpd = parseUtc(xl.updated_at);
      if (lUpd > lastTs) lastTs = lUpd;
      var xJobs = xRow.creq_leg_jobs || [];
      for (var m = 0; m < xJobs.length; m++) {
        var jUpd = parseUtc(xJobs[m].updated_at);
        if (jUpd > lastTs) lastTs = jUpd;
      }
      if (!dropLeg && xRow !== r && /drop/i.test(xl.creq_leg_type || '') && /open/i.test(xl.creq_leg_status || '')) {
        dropLeg = xl;
      }
    }

    var st = mapJobStatus(job ? jobSt : legSt);
    var unknown = st ? '' : (job ? jobSt : legSt);
    if (!st) st = 'nodata';
    if (dropLeg) {
      return {
        st: 'picked', legPicked: true, hasJob: !!job, ppd: ppd, zone: zone, assigned: assigned,
        loc: str(dropLeg.hub_code || dropLeg.hub_sector_code || leg.hub_code), hub: str(dropLeg.hub_code),
        code: 'Pickup ' + legSt + ', dropoff ' + str(dropLeg.creq_leg_status),
        time: lastTs ? fmtLocal(lastTs) : '', ts: lastTs,
        note: 'dropoff opened', checkedAt: Date.now()
      };
    }
    var reason = job ? str(job.reason_code || job.cleg_held_reason) : '';
    if (!reason) reason = str(leg.held_reason_code);
    if (/held/i.test(legSt) && (st === 'canceled' || st === 'nodata')) {
      st = 'held'; unknown = ''; reason = str(leg.held_reason_code) || reason;
    }
    var ts = lastTs || parseUtc((job && job.updated_at) || leg.updated_at);
    var note = [
      unknown ? 'unknown status: ' + unknown : '',
      'leg ' + legSt,
      job ? 'job ' + jobSt + (jobs.length > 1 ? ' (latest of ' + jobs.length + ')' : '') : 'no job',
      reason ? 'reason ' + reason : '',
      creqSt ? 'creq ' + creqSt : ''
    ].filter(Boolean).join(' \u00b7 ');
    return {
      st: st, reason: reason, hasJob: !!job, ppd: ppd, zone: zone, assigned: assigned,
      loc: str(leg.hub_code || leg.hub_sector_code), hub: str(leg.hub_code),
      code: job ? 'Job: ' + jobSt : 'Leg: ' + legSt, time: ts ? fmtLocal(ts) : '', ts: ts,
      note: 'creq-leg: ' + note, checkedAt: Date.now()
    };
  }

  function createLegPool(maxCount) {
    var q = [], qHead = 0, enqueued = 0;
    var inflight = 0, retrying = 0, sealed = false;
    var limit = LEG_START, ceiling = LEG_MAX;
    var okStreak = 0, wave = 0, backoffUntil = 0, spacingMs = 0, nextLaunchAt = 0;
    var emaMs = 0, baseMs = 0, okSamples = 0, totalMs = 0;
    var attempts = Object.create(null), rateHitsPerKey = Object.create(null);
    var out = { n: 0, errs: 0, rateEvents: 0, dropped: 0, total: 0, avgMs: 0, finalLimit: LEG_START };
    var pumpTimer = 0;
    var resolveDone;
    var done = new Promise(function (r) { resolveDone = r; });

    function checkFinish() {
      if (sealed && qHead >= q.length && inflight === 0 && retrying === 0) {
        out.avgMs = okSamples ? Math.round(totalMs / okSamples) : 0;
        out.finalLimit = limit;
        resolveDone(out);
        return true;
      }
      return false;
    }
    function schedulePump(waitMs) {
      if (pumpTimer) return;
      pumpTimer = setTimeout(function () { pumpTimer = 0; pump(); }, Math.max(10, waitMs));
    }
    function pump() {
      if (checkFinish()) return;
      if (qHead >= q.length) return;
      var t = now();
      var wait = Math.max(backoffUntil - t, nextLaunchAt - t);
      if (wait > 0) { schedulePump(wait + 5); return; }
      while (inflight < limit && qHead < q.length) {
        var k = q[qHead++];
        if (qHead > 256 && qHead * 2 >= q.length) { q = q.slice(qHead); qHead = 0; }
        launch(k);
        if (spacingMs > 0 && qHead < q.length) {
          nextLaunchAt = now() + spacingMs;
          schedulePump(spacingMs + 5);
          break;
        }
      }
    }
    async function launch(k) {
      inflight++;
      var r = await fetchLeg(displayOf(k), reportRunning ? 'auto' : 'high');
      inflight--;

      if (r.rate) {
        out.rateEvents++;
        var kr = (rateHitsPerKey[k] = (rateHitsPerKey[k] || 0) + 1);
        if (kr <= 12) {
          q.push(k); // re-queue tail to avoid hot-spotting same ref
          if (now() >= backoffUntil) {
            wave++;
            okStreak = 0;
            var prevLimit = limit;
            limit = Math.max(LEG_MIN, Math.floor(limit / 2));
            ceiling = Math.max(LEG_MIN, Math.min(ceiling, Math.max(2, prevLimit - 1)));
            if (prevLimit <= 2) spacingMs = Math.min(spacingMs ? spacingMs * 2 : 120, 1000);
            var baseBackoff = Math.min(900 * Math.pow(1.75, Math.min(wave - 1, 5)), 8000);
            var jitter = 0.85 + Math.random() * 0.3;
            backoffUntil = now() + Math.max(r.retryAfterMs || 0, Math.round(baseBackoff * jitter));
          }
        } else {
          out.dropped++;
          var enDrop = getEntry(k, displayOf(k));
          if (!enDrop.extra) enDrop.extra = { st: 'nodata', note: 'creq-leg rate limited after retries', checkedAt: Date.now() };
          enDrop.ver++;
          delete ppdPending[k];
          bumpData();
        }
        pump();
        return;
      }

      if (!r.json && !/^HTTP 4/.test(r.error || '') && (attempts[k] = (attempts[k] || 0) + 1) < 3) {
        retrying++;
        await sleep(220 * attempts[k] + Math.floor(Math.random() * 120));
        retrying--;
        q.push(k);
        pump();
        return;
      }

      var en = getEntry(k, displayOf(k));
      if (r.json) {
        okSamples++;
        totalMs += r.ms || 0;
        emaMs = emaMs ? (emaMs * 0.85 + (r.ms || 0) * 0.15) : (r.ms || 0);
        if (okSamples >= 8 && (!baseMs || emaMs < baseMs)) baseMs = emaMs;
        if (now() >= backoffUntil && wave > 0) wave = Math.max(0, wave - 1);
        try {
          var x = legToExtra(r.json);
          en.ppd = x.ppd || '';
          if (x.zone) en.zone = x.zone;
          en.ppdAt = Date.now();
          en.legMetaOk = true;
          en.leg = x;
          en.extra = x;
          en.snap = null;
          en.checkedAt = Date.now();
          en.ver++;
        } catch (e) {
          out.errs++; err(e);
          en.extra = { st: 'nodata', note: 'creq-leg parse error', checkedAt: Date.now() };
          en.ver++;
        }
      } else {
        out.errs++;
        en.extra = { st: 'nodata', note: 'creq-leg lookup failed: ' + r.error, checkedAt: Date.now() };
        en.ver++;
      }

      out.n++;
      delete ppdPending[k];
      bumpData();

      // AIMD + latency-aware ramp-up
      okStreak++;
      var latencyHealthy = !baseMs || emaMs < Math.max(baseMs * 1.85, 380);
      if (spacingMs > 0 && okStreak >= 10) {
        spacingMs = spacingMs <= 120 ? 0 : Math.floor(spacingMs / 2);
        okStreak = 0;
      } else if (okStreak >= 6 && limit < ceiling && latencyHealthy) {
        limit++;
        okStreak = 0;
      }

      if (!reportRunning) {
        setProg('creq-leg ' + out.n + '/' + out.total + ' (x' + limit + '): ' + displayOf(k));
      }
      scheduleRender();
      pump();
    }

    return {
      enqueue: function (k) {
        if (enqueued >= maxCount) return false;
        enqueued++;
        out.total = enqueued;
        ppdPending[k] = 1;
        q.push(k);
        pump();
        return true;
      },
      seal: function () {
        sealed = true;
        checkFinish();
      },
      done: done
    };
  }

  /* ---------------- coordinated runner ---------------- */
  async function runDirectReportChunks(chunks, onChunkDone, stats) {
    var q = chunks.slice(), idx = 0, inflight = 0;
    var limit = REPORT_START, ceiling = REPORT_MAX, okStreak = 0, backoffUntil = 0, wave = 0;
    var aborted = false, fallbackList = [];
    var doneChunks = 0, totalChunks = chunks.length, t0 = now();

    await new Promise(function (resolve) {
      function pump() {
        if ((aborted || idx >= q.length) && inflight === 0) { resolve(); return; }
        if (aborted || idx >= q.length) return;
        var wait = backoffUntil - now();
        if (wait > 0) { setTimeout(pump, wait + 5); return; }
        while (!aborted && inflight < limit && idx < q.length) launch(q[idx++]);
      }
      async function launch(item) {
        inflight++;
        var res = await replayReportBatch(item.keys);
        inflight--;

        if (res.rate) {
          item.rateTries = (item.rateTries || 0) + 1;
          if (item.rateTries <= 6) {
            q.push(item);
            if (now() >= backoffUntil) {
              wave++; okStreak = 0;
              var prev = limit;
              limit = Math.max(REPORT_MIN, Math.floor(limit / 2));
              ceiling = Math.max(REPORT_MIN, Math.min(ceiling, Math.max(1, prev - 1)));
              backoffUntil = now() + Math.max(res.retryAfterMs || 0, Math.min(1000 * Math.pow(1.8, wave - 1), 8000));
            }
            pump(); return;
          }
          res = { fallback: true, error: 'rate-limit' };
        }

        if (res.retry) {
          item.tries = (item.tries || 0) + 1;
          if (item.tries < 3) {
            await sleep(250 * item.tries);
            q.push(item);
            pump(); return;
          }
          res = { fallback: true, error: res.error };
        }

        if (res.fallback) {
          reportTemplate = null;
          aborted = true;
          fallbackList.push(item);
          while (idx < q.length) fallbackList.push(q[idx++]);
          pump(); return;
        }

        stats.directQueries++;
        stats.reportMs += res.ms || 0;
        doneChunks++;
        okStreak++;
        if (okStreak >= 4 && limit < ceiling) { limit++; okStreak = 0; }
        if (now() >= backoffUntil && wave > 0) wave = 0;

        onChunkDone(item.keys, res.nSeen);
        var eta = '';
        if (doneChunks > 1 && doneChunks < totalChunks) {
          var left = Math.round(((now() - t0) / doneChunks) * (totalChunks - doneChunks) / 1000);
          eta = ' \u00b7 ~' + (left >= 90 ? Math.round(left / 60) + 'm' : left + 's') + ' left';
        }
        setProg('Report (direct x' + limit + ') ' + doneChunks + '/' + totalChunks + ' batches...' + eta);
        if (doneChunks % 15 === 0) { takeSnap(); persistSnap(); }
        scheduleRender();
        pump();
      }
      pump();
    });

    stats.reportFinalLimit = limit;
    return fallbackList;
  }

  async function runRefs(keys, allowFallback, force, filterLabel) {
    if (running || !keys || !keys.length) return;
    running = true;
    activeRunFilter = activeFilter;
    perfRenderCount = 0; perfRenderMs = 0;

    var t0 = now(), nowMs = Date.now(), todayMs = dayStart(nowMs);
    var stats = {
      total: keys.length, skippedFresh: 0, skippedTerminal: 0, legSkippedPicked: 0,
      formQueries: 0, directQueries: 0, reportMs: 0, reportFinalLimit: 1
    };
    var notes = [];

    // 1. Smart cache filtering (bypassed when force === true or single-row re-check)
    var workKeys = keys;
    if (!force && keys.length > 1) {
      var activeWork = [], nonTermFallback = [];
      for (var fi = 0; fi < keys.length; fi++) {
        var fk = keys[fi], fe = db.refs[fk];
        if (fe && fe.checkedAt) {
          var age = nowMs - fe.checkedAt;
          if (isTerminalAtHub(fk, todayMs) && age < TERMINAL_TTL_MS) {
            stats.skippedTerminal++;
            continue;
          }
          nonTermFallback.push(fk);
          if (age < FRESH_TTL_MS) {
            stats.skippedFresh++;
            continue;
          }
        } else {
          nonTermFallback.push(fk);
        }
        activeWork.push(fk);
      }
      if (activeWork.length > 0) {
        workKeys = activeWork;
      } else if (nonTermFallback.length > 0) {
        // User clicked "Track all" again on an already-fresh list -> refresh active refs
        stats.skippedFresh = 0;
        workKeys = nonTermFallback;
      } else {
        // Every pasted ref is terminal at hub -> force refresh them
        stats.skippedTerminal = 0;
        workKeys = keys;
      }
    }

    // 2. Partition workKeys into Cold (need creq-leg immediately) vs Warm (cached PPD/zone; check report first)
    pendingKeys = Object.create(null);
    ppdPending = Object.create(null);
    var warmLegSet = Object.create(null);
    var legPool = createLegPool(LOOKUP_MAX);

    for (var wi = 0; wi < workKeys.length; wi++) {
      var wk = workKeys[wi];
      pendingKeys[wk] = 1;
      var we = db.refs[wk];
      if (!force && we && we.legMetaOk) {
        warmLegSet[wk] = 1;
      } else {
        legPool.enqueue(wk);
      }
    }
    bumpData();
    render();

    function finishReportKeys(ck) {
      var tsDone = Date.now(), dayNow = dayStart(tsDone);
      for (var i = 0; i < ck.length; i++) {
        var k = ck[i];
        var en = getEntry(k, displayOf(k));
        en.checkedAt = tsDone;
        en.ver++;
        if (warmLegSet[k]) {
          delete warmLegSet[k];
          // If report confirms Picked with a location and PPD/zone are already cached, creq-leg cannot alter any field
          var v = computeSettledView(k, en, displayOf(k), dayNow);
          if (en.events.length > 0 && v.st === 'picked' && v.loc) {
            stats.legSkippedPicked++;
          } else {
            legPool.enqueue(k);
          }
        }
        delete pendingKeys[k];
      }
      bumpData();
    }

    reportRunning = true;
    var reportT0 = now();
    try {
      var chunks = chunk(workKeys, BATCH_SIZE);
      var fb = 0;
      var curHub = currentHub();
      var tplFresh = !!(reportTemplate &&
        (Date.now() - reportTemplate.capturedAt < TPL_TTL_MS) &&
        (!reportTemplate.hub || !curHub || reportTemplate.hub === curHub));

      var formChunks = [];
      var directChunks = [];

      if (chunks.length === 1 || !tplFresh || !listAccepted) {
        // Run Batch 1 through the form to verify list acceptance & capture exact API request template
        var first = chunks[0];
        setProg('Batch 1/' + chunks.length + ': querying ' + first.length + ' refs...');
        var r0 = await queryBatch(first, BATCH_MAX_MS, true);
        stats.formQueries++;
        if (r0.nSeen === 0 && (r0.how === 'timeout' || r0.how === 'no-activity')) {
          setProg('Batch 1/' + chunks.length + ': no response, retrying once...');
          r0 = await queryBatch(first, BATCH_MAX_MS, true);
          stats.formQueries++;
          notes.push('batch 1 retried');
        }
        if (r0.how === 'timeout') notes.push('batch 1 timed out');
        if (r0.nSeen > 0 && first.length > 1) listAccepted = true;

        var skipped0 = Object.create(null);
        if (r0.nSeen === 0 && first.length > 1 && allowFallback && !listAccepted) {
          notes.push('list not accepted, fallback');
          for (var i0 = 0; i0 < first.length; i0++) {
            if (fb >= FALLBACK_MAX) { skipped0[first[i0]] = 1; continue; }
            fb++;
            setProg('Fallback ' + fb + '/' + Math.min(first.length, FALLBACK_MAX) + ': ' + displayOf(first[i0]));
            await queryBatch([first[i0]], SINGLE_MAX_MS, false);
            stats.formQueries++;
            finishReportKeys([first[i0]]);
            scheduleRender();
          }
          var skipCnt = Object.keys(skipped0).length;
          if (skipCnt) notes.push(skipCnt + ' refs not checked (fallback limit ' + FALLBACK_MAX + ')');
        }
        finishReportKeys(first.filter(function (k) { return !skipped0[k]; }));
        scheduleRender();

        for (var ci = 1; ci < chunks.length; ci++) {
          var item = { idx: ci, keys: chunks[ci] };
          if (reportTemplate && listAccepted) directChunks.push(item);
          else formChunks.push(item);
        }
      } else {
        for (var cj = 0; cj < chunks.length; cj++) directChunks.push({ idx: cj, keys: chunks[cj] });
      }

      if (directChunks.length) {
        var fellBack = await runDirectReportChunks(directChunks, function (ck) {
          finishReportKeys(ck);
        }, stats);
        if (fellBack.length) {
          notes.push('direct replay fell back to form for ' + fellBack.length + ' batches');
          for (var fbi = 0; fbi < fellBack.length; fbi++) formChunks.push(fellBack[fbi]);
        }
      }

      if (formChunks.length) {
        for (var fi2 = 0; fi2 < formChunks.length; fi2++) {
          var ck = formChunks[fi2].keys;
          var batchNum = formChunks[fi2].idx + 1;
          var eta = '';
          if (fi2 > 0) {
            var left = Math.round(((now() - t0) / (fi2 + 1)) * (formChunks.length - fi2) / 1000);
            eta = ' \u00b7 ~' + (left >= 90 ? Math.round(left / 60) + 'm' : left + 's') + ' left';
          }
          setProg('Batch ' + batchNum + '/' + chunks.length + ': querying ' + ck.length + ' refs...' + eta);
          var r = await queryBatch(ck, BATCH_MAX_MS, !reportTemplate);
          stats.formQueries++;
          if (r.nSeen === 0 && (r.how === 'timeout' || r.how === 'no-activity')) {
            setProg('Batch ' + batchNum + '/' + chunks.length + ': no response, retrying once...');
            r = await queryBatch(ck, BATCH_MAX_MS, !reportTemplate);
            stats.formQueries++;
            notes.push('batch ' + batchNum + ' retried');
          }
          if (r.how === 'timeout') notes.push('batch ' + batchNum + ' timed out');
          if (r.nSeen > 0 && ck.length > 1) listAccepted = true;
          finishReportKeys(ck);
          scheduleRender();
          if ((fi2 + 1) % 10 === 0) { takeSnap(); persistSnap(); }
          if (fi2 < formChunks.length - 1) await sleep(GAP_MS);
        }
      }

      // Enqueue any straggler warm keys (e.g. from skipped fallback) and seal leg pool
      var remWarm = Object.keys(warmLegSet);
      for (var rw = 0; rw < remWarm.length; rw++) legPool.enqueue(remWarm[rw]);
      reportRunning = false;
      var reportWallMs = now() - reportT0;
      legPool.seal();

      var lk = await legPool.done;
      var totalSec = (now() - t0) / 1000;
      var totalQueries = stats.formQueries + stats.directQueries;
      var cachedSkip = stats.skippedFresh + stats.skippedTerminal;

      if (runNote) { notes.push(runNote); runNote = ''; }
      if (stats.directQueries) notes.push(stats.directQueries + ' direct' + (stats.formQueries ? ' + ' + stats.formQueries + ' form' : ''));
      if (lk.n) notes.push(lk.n + ' creq-leg');
      if (cachedSkip || stats.legSkippedPicked) {
        notes.push((cachedSkip + stats.legSkippedPicked) + ' saved by cache');
      }
      if (lk.errs) notes.push(lk.errs + ' lookup errors');
      if (lk.rateEvents) notes.push(lk.rateEvents + ' rate-limit retries');
      if (lk.dropped) notes.push(lk.dropped + ' rate-limited');

      setProg(
        'Done' + (filterLabel ? ' (' + filterLabel + ')' : '') + ': ' + keys.length + ' refs in ' + totalSec.toFixed(1) + 's (' +
        Math.round(keys.length / Math.max(totalSec, 0.05)) + ' refs/s), ' +
        totalQueries + ' report quer' + (totalQueries === 1 ? 'y' : 'ies') +
        (notes.length ? ' (' + notes.join('; ') + ')' : '')
      );

      log('benchmark', {
        refs: keys.length,
        wallSec: +totalSec.toFixed(2),
        refsPerSec: +(keys.length / Math.max(totalSec, 0.05)).toFixed(1),
        reportWallSec: +(reportWallMs / 1000).toFixed(2),
        reportDirect: stats.directQueries,
        reportForm: stats.formQueries,
        reportFinalConcurrency: stats.reportFinalLimit,
        legExecuted: lk.n,
        legAvgRttMs: lk.avgMs,
        legFinalConcurrency: lk.finalLimit,
        legRateEvents: lk.rateEvents,
        skippedFresh: stats.skippedFresh,
        skippedTerminal: stats.skippedTerminal,
        legSkippedPicked: stats.legSkippedPicked,
        renders: perfRenderCount,
        avgRenderMs: perfRenderCount ? +(perfRenderMs / perfRenderCount).toFixed(2) : 0
      });
    } catch (e) {
      err('run failed', e);
      legPool.seal();
      setProg('Error: ' + (e && e.message ? e.message : e));
    } finally {
      running = false; reportRunning = false;
      activeRunFilter = null;
      pendingKeys = Object.create(null);
      ppdPending = Object.create(null);
      batch = null;
      stopBatchObserver();
      bumpData();
      render();
      takeSnap();
      persistSnap();
    }
  }

  function trackAll(force) {
    try {
      if (running) return;
      if (force && activeFilter) {
        var filteredKeys = getActiveFilterKeys();
        if (!filteredKeys.length) {
          setProg('No shipments found in this filter');
          return;
        }
        runRefs(filteredKeys, true, true, filterName());
        return;
      }
      taValue = ui.ta.value;
      var list = parseRefs(taValue);
      if (!list.length) { setProg('Paste at least one CIR first'); return; }
      if (list.length > MAX_REFS) {
        runNote = (list.length - MAX_REFS) + ' refs beyond the ' + MAX_REFS + ' limit were not processed - paste them in a second run';
        list = list.slice(0, MAX_REFS);
      }
      currentList = list;
      activeFilter = null;
      if (ui && ui.wrap) ui.wrap.scrollTop = 0;
      rebuildRefMap(list);
      persistText();
      var keys = new Array(list.length);
      for (var i = 0; i < list.length; i++) keys[i] = list[i].key;
      runRefs(keys, true, !!force);
    } catch (e) { err(e); }
  }
  function clearAll() {
    if (running) return;
    db = { refs: Object.create(null) };
    currentList = [];
    refMap = Object.create(null);
    taValue = '';
    activeFilter = null;
    snapCache = [];
    bumpData();
    if (ui) ui.ta.value = '';
    try { localStorage.removeItem(LS_KEY); localStorage.removeItem(LS_TEXT_KEY); } catch (e) {}
    setProg('Cleared');
    render();
  }

  /* ---------------- mount / SPA handling ---------------- */
  function urlMatch() {
    var p = location.pathname.replace(/\/+$/, '').split('/');
    return p[p.length - 1] === PAGE_CODE && p.indexOf('reports') >= 0;
  }
  function titleMatch() {
    var hs = document.querySelectorAll('h1,h2,h3,h4,h5,h6');
    for (var i = 0; i < hs.length; i++) {
      if (hs[i].textContent.trim().toLowerCase() === PAGE_CODE) return true;
    }
    return false;
  }
  function placeholderMatch() {
    var i = document.querySelector('input[name="job_refs"]');
    return !!i && /client_code::client_ref/i.test(i.getAttribute('placeholder') || '');
  }
  function onCirPage() { return titleMatch() || placeholderMatch() || urlMatch(); }
  function removeCard() {
    var olds = document.querySelectorAll('#' + CARD_ID);
    for (var i = 0; i < olds.length; i++) olds[i].remove();
    card = null; ui = null;
  }
  function mount(form) {
    removeCard();
    if (!document.getElementById(STYLE_ID)) {
      var st = h('style', { id: STYLE_ID }); st.textContent = CSS; document.head.appendChild(st);
    }
    var anchor = form.closest('.MuiPaper-root') || form;
    if (!anchor.parentElement) return;
    card = build();
    anchor.parentElement.insertBefore(card, anchor);
    applyOpen(readOpen());
    render();
  }
  function ensure() {
    try {
      if (!onCirPage()) { if (card) removeCard(); return; }
      var form = findForm();
      if (!form) return;
      if (card && card.isConnected && ui) return;
      mount(form);
    } catch (e) { err('ensure', e); }
  }
  var ensureTimer = null;
  function schedEnsure() { clearTimeout(ensureTimer); ensureTimer = setTimeout(ensure, 200); }

  try {
    restore();
    ['pushState', 'replaceState'].forEach(function (m) {
      var o = history[m];
      history[m] = function () { var r = o.apply(this, arguments); schedEnsure(); return r; };
    });
    window.addEventListener('popstate', schedEnsure);
    setInterval(ensure, 1500);
    ensure();
    log('ready v2.0.2');
  } catch (e) { err('init failed', e); }
})();

"""
reconcile_3commas.py
====================

Compare the bot's believed positions (state.json) against the actual
open positions on 3Commas v2 (queried via REST API). Surfaces silent
failures where the bot thinks it has a position but 3Commas doesn't,
or vice versa.

v2 auth (per https://trade.3commas.io/docs/rest-api/auth):
  payload = METHOD + "\n" + PATH + "\n" + TIMESTAMP + "\n" + RECV_WINDOW + "\n" + BODY
  signature = Base64(HMAC_SHA256(secret, payload))
  headers: X-API-Key, X-Signature, X-Timestamp, X-Recv-Window

Live strategies endpoint: GET /open_api/strategies/live

Required env vars:
  THREECOMMAS_API_KEY     - from 3Commas account API settings
  THREECOMMAS_API_SECRET  - keep secret

Exit codes
----------
  0 - all strategy/symbol pairs in sync with 3Commas
  1 - silent failure(s) detected (mismatch or stuck-streak)
  2 - state.json missing
  3 - 3Commas API error (auth, network, rate limit)
  99 - unhandled exception
"""

import base64
import hashlib
import hmac
import json
import os
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone, timedelta

IST = timezone(timedelta(hours=5, minutes=30))
LOG_FILE = "trades.log"
STATE_FILE = "state.json"

API_BASE = "https://trade.3commas.io"
API_TIMEOUT = 30
MAX_RETRIES = 3
RECV_WINDOW_MS = 60000

# Strategy key -> bot identification
# FIXED 23 Sep 2026: the previous substrings (DB160/DB-TEMA/DB-STAGE1)
# were leftover from an OLD 3Commas bot-naming convention, before a
# rename that this project's own record confirms happened. The REAL
# current bot names (confirmed against a live 3Commas dashboard
# screenshot, not assumed) are:
#   A-SOL - Breakout   / A-XRP - Breakout
#   B-SOL - TwoTF Base / B-XRP - TwoTF Base
#   C-SOL - TwoTF Vol  / C-XRP - TwoTF Vol
#   D-SOL - SingleTF   / D-XRP - SingleTF
# Only "SingleTF" (Strategy D) happened to still match the old
# substring by coincidence - A, B, and C were NEVER actually being
# matched against real 3Commas data. Any "healthy" reading for A/B/C
# from a prior run was either a false positive (both sides showing
# nothing, at a moment when the strategy was genuinely still flat) or
# should be re-examined - it was not a real confirmation.
# Each substring below includes the strategy+symbol prefix (e.g.
# "A-SOL") rather than a bare strategy word, so the match is precise on
# its own and does not rely solely on the separate pair-field check
# below as a second line of defense.
BOT_CONFIG = {
    "A:SOLUSDT": {"name_substr": "A-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "A:XRPUSDT": {"name_substr": "A-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "B:SOLUSDT": {"name_substr": "B-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "B:XRPUSDT": {"name_substr": "B-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "C:SOLUSDT": {"name_substr": "C-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "C:XRPUSDT": {"name_substr": "C-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "D:SOLUSDT": {"name_substr": "D-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "D:XRPUSDT": {"name_substr": "D-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "E:SOLUSDT": {"name_substr": "E-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "E:XRPUSDT": {"name_substr": "E-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "F:SOLUSDT": {"name_substr": "F-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "F:XRPUSDT": {"name_substr": "F-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "G:SOLUSDT": {"name_substr": "G-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "G:XRPUSDT": {"name_substr": "G-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    # 2026-12-16: H and I added with the bot.py commit that registered them
    # (bot._BOT_NAME_PREFIX holds the identical substrings, on purpose).
    # Their demo Signal Bots do not exist yet, so until they do every run
    # reports 0 live deals for these four keys - which is CORRECT (the bot is
    # flat and 3Commas has nothing), not a mismatch.
    "H:SOLUSDT": {"name_substr": "H-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "H:XRPUSDT": {"name_substr": "H-XRP",     "bot_id": None, "pair": "USDT_XRP"},
    "I:SOLUSDT": {"name_substr": "I-SOL",     "bot_id": None, "pair": "USDT_SOL"},
    "I:XRPUSDT": {"name_substr": "I-XRP",     "bot_id": None, "pair": "USDT_XRP"},
}

# Strategies that are ALWAYS in a position (swing mode: a flip IS the exit)
# and therefore carry a confirmation streak. A streak that reached the
# confirmation count while still flat and never fired is a silent failure -
# the signal existed but the order never became a deal.
# MUST equal bot.D_CONFIRM_N / bot.H_CONFIRM_N (the same deliberate
# duplication convention as BOT_CONFIG above: this tool stays standalone so
# it can run even when bot.py cannot be imported).
CONFIRM_N_BY_STRATEGY = {"D": 8, "H": 8}
D_CONFIRM_N = CONFIRM_N_BY_STRATEGY["D"]

# --------------------------------------------------------------------------
# Engine 2: XS 10-coin momentum (2026-12-16)
# ONE Signal Bot "XS-Top10" trades all 10 pairs; its state lives in
# state_xs.json (separate from state.json), so it is checked separately and
# the A..I loop above stays untouched. MUST equal bot.XS_SYMBOLS /
# bot.XS_STATE_FILE (same deliberate duplication as BOT_CONFIG).
# Missing state_xs.json (XS still in DRY_RUN) is NOT a failure.
# --------------------------------------------------------------------------
XS_STATE_FILE = "state_xs.json"
XS_BOT_SUBSTR = "xs-"          # 3Commas Signal Bot name must start with "XS-"
XS_SYMBOLS = (
    "BTCUSDT", "ETHUSDT", "SOLUSDT", "XRPUSDT", "ADAUSDT",
    "DOGEUSDT", "LINKUSDT", "AVAXUSDT", "CRVUSDT", "SUSHIUSDT",
)
XS_STALE_EVAL_HOURS = 3
# The XS hourly check runs on the first bot tick after :00 UTC and pushes
# state_xs.json ~3-5 min later; reconcile.yml waits until :12 UTC so it
# compares against the already-pushed state. This small window is only a
# guard for an unusually early manual dispatch (:00-:04 UTC): XS mismatches
# there are logged WARN, not failed (the next scheduled run compares for real).
XS_SETTLE_MINUTES = 5


def log(level, msg):
    line = (f"{datetime.now(IST).strftime('%Y-%m-%d %H:%M:%S')} IST  "
            f"reconcile: [{level}] {msg}")
    print(line, flush=True)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


def sign_v2(method, path, body, secret):
    """v2 HMAC: Base64(HMAC_SHA256(secret, payload))"""
    ts = str(int(time.time() * 1000))
    recv = str(RECV_WINDOW_MS)
    payload = f"{method}\n{path}\n{ts}\n{recv}\n{body}"
    sig = base64.b64encode(
        hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest()
    ).decode()
    return sig, ts


def api_get(path):
    api_key = os.environ.get("THREECOMMAS_API_KEY", "")
    secret = os.environ.get("THREECOMMAS_API_SECRET", "")
    if not api_key:
        raise RuntimeError("THREECOMMAS_API_KEY not set in env")
    if not secret:
        raise RuntimeError("THREECOMMAS_API_SECRET not set in env")

    body = ""
    sig, ts = sign_v2("GET", path, body, secret)
    url = f"{API_BASE}{path}"
    headers = {
        "X-API-Key": api_key,
        "X-Signature": sig,
        "X-Timestamp": ts,
        "X-Recv-Window": str(RECV_WINDOW_MS),
        "User-Agent": "renko-reconcile/2.0",
    }

    last_err = None
    for attempt in range(MAX_RETRIES):
        try:
            req = urllib.request.Request(url, headers=headers, method="GET")
            with urllib.request.urlopen(req, timeout=API_TIMEOUT) as r:
                raw = r.read()
                body_text = raw.decode("utf-8", errors="replace")
                if not body_text.strip():
                    raise RuntimeError(
                        f"empty response body from {url} (HTTP {r.status})")
                try:
                    return json.loads(body_text)
                except json.JSONDecodeError as je:
                    preview = body_text[:300].replace("\n", " ")
                    raise RuntimeError(
                        f"non-JSON response from {url} (HTTP {r.status}): "
                        f"{preview!r} (parse error: {je.msg})")
        except urllib.error.HTTPError as e:
            if e.code in (401, 403):
                body = ""
                try:
                    body = e.read().decode("utf-8", errors="replace")[:200]
                except Exception:
                    pass
                raise RuntimeError(
                    f"3Commas auth failed: HTTP {e.code}. Response: {body}")
            last_err = f"HTTP {e.code}"
            log("WARN", f"  retry {attempt + 1}/{MAX_RETRIES} after HTTP {e.code}")
        except urllib.error.URLError as e:
            last_err = f"URLError: {e.reason}"
            log("WARN", f"  retry {attempt + 1}/{MAX_RETRIES} after {last_err}")
        except Exception as e:
            last_err = f"{type(e).__name__}: {e}"
            log("WARN", f"  retry {attempt + 1}/{MAX_RETRIES} after {last_err}")
        time.sleep(2 * (attempt + 1))

    raise RuntimeError(f"3Commas API failed after {MAX_RETRIES} retries: {last_err}")


def fetch_active_strategies():
    """GET /open_api/strategies/live - currently-active strategies."""
    return api_get("/open_api/strategies/live")


def normalize_pair(p):
    """Normalize pair to BASEQUOTE form. Accepts SOLUSDT, USDT_SOL, SOL/USDT, etc."""
    p = str(p or "").upper().replace("_", "").replace("/", "").replace("-", "")
    if not p:
        return ""
    for quote in ("USDT", "USDC", "BUSD", "USD"):
        if p.startswith(quote) and len(p) > len(quote):
            base = p[len(quote):]
            if base and base != quote:
                return f"{base}{quote}"
    return p


def get_bot_name(deal):
    """Extract bot name from various possible v2 fields."""
    for f in ("name", "bot_name", "strategy_name", "title"):
        if deal.get(f):
            return str(deal[f])
    sig = deal.get("signalBot") or {}
    if isinstance(sig, dict):
        for f in ("name", "title", "botName"):
            if sig.get(f):
                return str(sig[f])
    prof = deal.get("profileStrategies") or {}
    if isinstance(prof, dict):
        for f in ("name", "title"):
            if prof.get(f):
                return str(prof[f])
    return ""


def deal_matches_strategy(deal, cfg):
    if cfg.get("bot_id"):
        return deal.get("strategyId") == cfg["bot_id"] or deal.get("id") == cfg["bot_id"]
    substr = cfg.get("name_substr", "").lower()
    cfg_pair_norm = normalize_pair(cfg.get("pair", ""))
    if not substr or not cfg_pair_norm:
        return False
    bot_name = get_bot_name(deal).lower()
    deal_pair_norm = normalize_pair(deal.get("pair", "") or deal.get("market", ""))
    return substr in bot_name and deal_pair_norm == cfg_pair_norm


# ---------------------------------------------------------------------------
# Direction detection - the `type` boolean (established 2026-12-30)
#
# The v2 deal payload has no "side" / "direction" / "position_side" field, but
# it DOES carry a boolean `type` that encodes the side of the position:
#
#     type = False  ->  LONG
#     type = True   ->  SHORT
#
# This is exactly the comparison the 23 Sep 2026 revision of deal_side() said
# it needed and could not get ("ideally by comparing a real SHORT deal's raw
# JSON against a real LONG deal's, side by side"). That comparison now exists
# and is NOT a guess:
#
#   * 4 deals confirmed LONG against the 3Commas Positions page UI (23 Sep
#     2026) all carried type = False.
#   * 10 live A..I deals read on 2026-12-30 (7 the bot believes SHORT, 3 it
#     believes LONG) carry type = True / False exactly in agreement with the
#     bot's belief, and one deal re-read the next day flips type in lock-step
#     with the bot's belief (G:XRP: type False -> True, LONG -> SHORT on a
#     fresh entry).
#   * the arithmetic closes on every one of those 11 observations:
#     currentPosition is the unrealised P&L in PERCENT of the entry notional,
#     and equals side_sign * (lastPrice - price) / price * 100 to the cent.
#
# currentPosition must NEVER be used as the direction signal - the 23 Sep
# revision already established that it tracks P&L, not direction (a losing
# LONG is negative, a winning LONG is positive). That finding stands and is
# kept; this block only adds the `type` field as the side source.
# ---------------------------------------------------------------------------


def deal_side(deal):
    """Direction of a v2 deal: +1 = LONG, -1 = SHORT, 0 = UNKNOWN.

    History - three earlier revisions, each verified against real API
    responses rather than assumed:

    Version 1 bug: built one combined string via `a or b or c or d or e`
    and lowercased it - Python's `or` short-circuits on the first truthy
    value, so a non-zero currentPosition always won and the real
    side/status fields were never reached. Every real position silently
    returned 0.

    Version 2 bug: checked side/direction/position_side fields first (a
    reasonable design), then fell back to the SIGN of currentPosition
    for direction. On real data this was also wrong: comparing 4 known-
    LONG deals (2 profitable, 2 at a loss, confirmed against the
    3Commas Positions page UI, not assumed), currentPosition was
    POSITIVE for the 2 in profit and NEGATIVE for the 2 at a loss -
    its sign tracks unrealized P&L, not LONG vs SHORT. Using it as a
    direction signal produced a false "SHORT" read for both losing
    LONG positions.

    Version 3 (23 Sep 2026): stopped guessing - trusted an explicit
    side/direction/position_side field if one appeared, otherwise returned 0
    (unknown). Honest, but it meant the reconcile could prove position
    PRESENCE and never position SIDE, so a genuinely flipped side stayed
    invisible (12 WARN lines every run, and no check at all).

    Version 4 (2026-12-30): the missing piece is finally available - the
    boolean `type` field, verified against 11 real observations (see the
    block comment above). type=False -> LONG, type=True -> SHORT. The
    explicit side fields are still checked FIRST, so a future API shape that
    carries a real side field keeps working unchanged.
    """
    for f in ("side", "direction", "position_side"):
        v = deal.get(f)
        if v not in (None, "", 0):
            s = str(v).lower()
            if s in ("bought", "buy", "long", "active_long", "1"):
                return 1
            if s in ("sold", "sell", "short", "active_short", "-1"):
                return -1
    t = deal.get("type")
    if isinstance(t, bool):
        return -1 if t else 1
    if isinstance(t, str) and t.strip().lower() in ("true", "false"):
        return -1 if t.strip().lower() == "true" else 1
    return 0


def extract_items(response):
    if isinstance(response, list):
        return response
    if isinstance(response, dict):
        for key in ("items", "data", "result", "strategies", "results"):
            if key in response and isinstance(response[key], list):
                return response[key]
        return []
    return []


def is_xs_deal(deal):
    """True when the live deal belongs to the Engine 2 XS Signal Bot."""
    return XS_BOT_SUBSTR in get_bot_name(deal).lower()


def reconcile_xs(state_xs, xs_deals, now_ms):
    """Compare state_xs.json targets against live XS deals.

    Returns (healthy, mismatches, starved, skipped_reason):
      healthy          - number of XS symbols that match
      mismatches       - list of (key, why) strings; key is "XS:<SYMBOL>"
      starved          - list of (key, lag_h) when last_ts_ms is stale
      skipped_reason   - str when the whole check was skipped, else None

    Direction policy is the same as A..I: an UNKNOWN side (deal_side()==0)
    is a WARN, never a FAIL. A missing / dry-run state file skips the check.
    """
    if not isinstance(state_xs, dict):
        return (0, [], [], "state_xs.json unreadable")
    if state_xs.get("dry_run") is not False:
        # no real orders are being sent yet -> nothing to reconcile
        return (0, [], [], "XS not live yet (dry_run)")

    targets = state_xs.get("targets") or {}
    deals_by_sym = {}
    for d in xs_deals:
        sym = normalize_pair(d.get("pair", "") or d.get("market", ""))
        deals_by_sym.setdefault(sym, []).append(d)

    mismatches = []
    starved = []
    healthy = 0

    last_ts = state_xs.get("last_ts_ms")
    if isinstance(last_ts, (int, float)):
        lag_h = (now_ms - int(last_ts)) / 3_600_000.0
        if lag_h > XS_STALE_EVAL_HOURS:
            starved.append(("XS", lag_h))

    for sym in XS_SYMBOLS:
        try:
            w = float(targets.get(sym, 0.0) or 0.0)
        except (TypeError, ValueError):
            w = 0.0
        found = deals_by_sym.get(sym, [])
        if w == 0.0:
            if found:
                mismatches.append(
                    (f"XS:{sym}", f"bot flat but 3Commas has {len(found)} deal(s)"))
            else:
                healthy += 1
            continue
        if not found:
            side = "LONG" if w > 0 else "SHORT"
            mismatches.append(
                (f"XS:{sym}", f"bot believes {side} but 3Commas has no position"))
            continue
        sides = [deal_side(d) for d in found]
        known = [s for s in sides if s != 0]
        want = 1 if w > 0 else -1
        if known and max(set(known), key=known.count) != want:
            bot_side = "LONG" if w > 0 else "SHORT"
            thc_side = "LONG" if known[0] == 1 else "SHORT"
            # 2026-12-30: dump the raw deal (masked) - the XS path never
            # printed the payload, so an XS direction mismatch used to be
            # undiagnosable from the log alone.
            for d in found:
                log("INFO", f"  XS:{sym} raw deal JSON (for direction "
                    f"debugging): {json.dumps(mask_secrets(d), default=str)}")
            mismatches.append(
                (f"XS:{sym}", f"direction mismatch: bot={bot_side}, 3Commas={thc_side}"))
        else:
            if not known:
                log("WARN", f"  XS:{sym}: bot believes {'LONG' if w > 0 else 'SHORT'}, "
                    f"3Commas has {len(found)} deal(s) but direction could not be "
                    f"determined - not counted as a mismatch")
            healthy += 1

    return (healthy, mismatches, starved, None)


def mask_secrets(obj):
    """Replace every credential-looking value with a masked placeholder.

    2026-12-20: the diagnostic lines below used to print the raw
    /open_api/strategies/live item, which contains the Signal Bot's
    ORDER CODE ("code") - a credential that can place a trade on the
    account. The repository and its Actions logs are PUBLIC, so those
    lines leaked a live credential. Every secret-looking field is now
    replaced by "<masked len=N>" before it is printed.
    """
    hints = ("code", "secret", "token", "key", "webhook", "password",
             "passphrase", "signature")

    def _mask(v):
        s = str(v)
        return f"<masked len={len(s)}>"

    def _walk(o):
        if isinstance(o, dict):
            out = {}
            for k, v in o.items():
                if any(h in str(k).lower() for h in hints):
                    out[k] = _mask(v)
                else:
                    out[k] = _walk(v)
            return out
        if isinstance(o, list):
            return [_walk(v) for v in o]
        return o

    return _walk(obj)


# ---------------------------------------------------------------------------
# Direction fixtures - REAL 3Commas v2 deals, read from the live API.
#
# (label, type, entry price, last price, currentPosition %, believed side)
#
# 10 live A..I deals read 2026-12-30 19:14Z (7 the bot believes SHORT,
# 3 it believes LONG) + 1 re-read of the G:XRP entry that was replaced
# later that same day (2026-12-29 02:14Z). These are the observations the
# `type` mapping was derived from; they are kept here so a future change
# cannot silently alter the direction semantics.
# ---------------------------------------------------------------------------
DIRECTION_FIXTURES = (
    ("D:SOLUSDT",        True,  59.95,   59.03,   1.53, -1),
    ("D:XRPUSDT",        True,   0.7671,  0.7474,  2.56, -1),
    ("E:SOLUSDT",        True,  59.12,   59.03,   0.15, -1),
    ("E:XRPUSDT",        True,   0.7673,  0.7474,  2.59, -1),
    ("F:SOLUSDT",        True,  59.69,   59.03,   1.10, -1),
    ("F:XRPUSDT",        True,   0.7672,  0.7474,  2.58, -1),
    ("G:SOLUSDT",       False,  59.33,   59.03,  -0.51,  1),
    ("G:XRPUSDT",        True,   0.7449,  0.7474, -0.34, -1),
    ("H:XRPUSDT",       False,   0.7933,  0.7474, -5.79,  1),
    ("I:XRPUSDT",       False,   0.8226,  0.7474, -9.15,  1),
    ("G:XRPUSDT@29Dec", False,   0.7670,  0.7657, -0.17,  1),
)


def selftest():
    """Self-test for the direction detection.

    Exit 0 = pass, 1 = fail. It touches no network and writes no log
    (trades.log is a TRACKED file - the selftest must not dirty the tree).
    """
    global LOG_FILE
    saved_log = LOG_FILE
    LOG_FILE = os.devnull
    fails = []

    def check(cond, msg):
        if not cond:
            fails.append(msg)

    # 1) every real deal reads the side the bot believes
    for label, typ, entry, last, curpos, want in DIRECTION_FIXTURES:
        d = {"type": typ, "price": entry, "lastPrice": last,
             "currentPosition": curpos}
        got = deal_side(d)
        check(got == want,
              f"{label}: deal_side() returned {got}, expected {want} "
              f"(type={typ})")

    # 2) the P&L model behind the mapping closes on every fixture:
    #    currentPosition == side_sign * (lastPrice - price) / price * 100
    for label, typ, entry, last, curpos, want in DIRECTION_FIXTURES:
        implied = want * (last - entry) / entry * 100.0
        check(abs(implied - curpos) <= 0.02,
              f"{label}: currentPosition {curpos} does not match the P&L "
              f"model ({implied:.4f}%) - the direction mapping is not "
              f"coherent with the numbers")

    # 3) the OPPOSITE side mapping must NOT reproduce the same numbers
    #    (currentPosition is +P&L%, established 23 Sep) - i.e. the mapping
    #    is not a free choice.
    for label, typ, entry, last, curpos, want in DIRECTION_FIXTURES:
        flipped = -want * (last - entry) / entry * 100.0
        check(abs(flipped - curpos) > 0.02,
              f"{label}: the opposite mapping also fits - the type mapping "
              f"is ambiguous, do not enforce it")

    # 4) unknown / defensive behaviour
    check(deal_side({}) == 0, "a deal with no fields must be UNKNOWN (0)")
    check(deal_side({"type": None}) == 0, "type=None must be UNKNOWN (0)")
    check(deal_side({"type": "weird"}) == 0,
          "a non-boolean type must be UNKNOWN (0)")
    check(deal_side({"type": "true"}) == -1,
          "the string 'true' must read as SHORT")
    check(deal_side({"type": "false"}) == 1,
          "the string 'false' must read as LONG")

    # 5) an explicit side field still wins over `type`
    check(deal_side({"side": "long", "type": True}) == 1,
          "an explicit side field must take precedence over `type`")
    check(deal_side({"direction": "short", "type": False}) == -1,
          "an explicit direction field must take precedence over `type`")

    # 6) the XS end-to-end direction check: a SHORT belief against a LONG
    #    deal must be reported as a mismatch; a matching side must not be.
    now = int(time.time() * 1000)
    st = {"dry_run": False, "targets": {"BTCUSDT": -1.0}, "last_ts_ms": now}
    healthy, mm, _starved, skip = reconcile_xs(
        st, [{"pair": "BTCUSDT", "type": True}], now)
    check(skip is None and not mm and healthy == len(XS_SYMBOLS),
          f"XS: a SHORT deal against a SHORT belief must be healthy "
          f"(got healthy={healthy}, mismatches={mm})")
    healthy, mm, _starved, skip = reconcile_xs(
        st, [{"pair": "BTCUSDT", "type": False}], now)
    check(len(mm) == 1 and "direction mismatch" in mm[0][1],
          f"XS: a LONG deal against a SHORT belief must be a mismatch "
          f"(got {mm})")

    LOG_FILE = saved_log
    for f in fails:
        print(f"selftest FAIL: {f}", flush=True)
    print(f"selftest: {len(DIRECTION_FIXTURES)} real-deal fixtures, "
          f"{len(fails)} failure(s)", flush=True)
    return 1 if fails else 0


def main():
    log("INFO", "starting reconciliation against 3Commas v2")
    log("INFO", f"using base URL: {API_BASE}")

    if not os.path.exists(STATE_FILE):
        log("ERROR", f"{STATE_FILE} not found in CWD ({os.getcwd()})")
        return 2
    with open(STATE_FILE, encoding="utf-8") as f:
        state = json.load(f)
    # state.json also carries bookkeeping keys that are NOT strategy/symbol
    # pairs (e.g. "_sent", the webhook dedup map). Counting them made this
    # log claim "loaded 19 pairs" for 18 real pairs and reported the dedup
    # map as a skipped pair. Count real pairs only, and say explicitly
    # which non-pair keys were ignored.
    pair_keys = [k for k in state if k in BOT_CONFIG]
    bookkeeping = sorted(k for k in state if k not in BOT_CONFIG)
    missing = sorted(k for k in BOT_CONFIG if k not in state)
    log("INFO", f"loaded {len(pair_keys)} strategy/symbol pairs"
                + (f" (bookkeeping keys ignored: {', '.join(bookkeeping)})"
                   if bookkeeping else ""))
    if missing:
        log("WARN", f"{len(missing)} configured pair(s) missing from "
                    f"{STATE_FILE}: {', '.join(missing)}")

    try:
        actual = fetch_active_strategies()
    except Exception as e:
        log("ERROR", f"could not query 3Commas: {e}")
        return 3

    actual = extract_items(actual)
    if not isinstance(actual, list):
        log("ERROR", f"unexpected response shape: {type(actual).__name__}: "
            f"{str(actual)[:200]}")
        return 3
    log("INFO", f"3Commas reports {len(actual)} live strategies")

    if actual:
        names = sorted({(d.get('name', d.get('bot_name', '?')),
                        d.get('pair', d.get('market', '?')))
                       for d in actual[:50]})
        log("INFO", f"distinct (name, pair) seen: {names}")
        log("INFO", f"first item keys: {sorted(actual[0].keys())}")
        log("INFO", f"first item sample: {json.dumps(mask_secrets(actual[0]), default=str)[:300]}")
        # Show nested structures - top-level name is missing in v2, bot
        # info is inside signalBot or profileStrategies dicts.
        first = actual[0]
        for nested_field in ("signalBot", "profileStrategies"):
            nested = first.get(nested_field)
            if isinstance(nested, dict):
                log("INFO", f"first.{nested_field} keys: {sorted(nested.keys())}")
                log("INFO", f"first.{nested_field} content: {json.dumps(mask_secrets(nested), default=str)[:400]}")
            elif nested is not None:
                log("INFO", f"first.{nested_field} value: {mask_secrets(nested)!r}")

    actual_by_key = {key: [] for key in BOT_CONFIG}
    unmatched = []
    xs_deals = []
    for d in actual:
        if is_xs_deal(d):
            xs_deals.append(d)      # checked separately by reconcile_xs()
            continue
        matched = False
        for key, cfg in BOT_CONFIG.items():
            if deal_matches_strategy(d, cfg):
                actual_by_key[key].append(d)
                matched = True
        if not matched:
            unmatched.append(d)

    if unmatched:
        log("WARN", f"{len(unmatched)} strategy(ies) did not match any in BOT_CONFIG:")
        for d in unmatched[:5]:
            # 2026-12-16 (anomaly audit): use get_bot_name(), not
            # d.get("name") - the real v2 deal shape carries the bot name
            # under signalBot.name, so the old lookup printed name='?'
            # for EVERY deal and made these warnings useless.
            log("WARN", f"  keys={sorted(d.keys())}  "
                f"name={get_bot_name(d)!r}  "
                f"pair={d.get('pair', d.get('market', '?'))!r}  "
                f"strategyId={d.get('strategyId', '?')!r}")

    mismatches = []
    silent_stucks = []
    starved = []          # M3 3 Oct 2026 - strategies not being evaluated
    healthy = 0
    # A configured pair that is absent from state.json cannot be
    # checked at all, so it counts as "skipped" (and is warned about
    # above) instead of being silently ignored.
    skipped = len(missing)
    now_ms = int(time.time() * 1000)

    for key in pair_keys:
        cfg = BOT_CONFIG[key]
        st = state[key]
        strategy, symbol = key.split(":")
        believed_pos = st.get("position", 0)
        trades_count = st.get("trades", 0)

        # ---- PER-STRATEGY EVALUATION HEARTBEAT (M3, 3 Oct 2026) --------
        # bot.py now writes last_eval_ms every time a strategy is run
        # against a closed hourly bucket. Without it, a strategy that has
        # stopped being evaluated is indistinguishable from one that is
        # correctly sitting flat - which is the exact blind spot that hid
        # Strategy C for six days (CRYPTO_MASTER_RECORD.txt PART 32.5),
        # and the same caveat already noted for Strategy A. This turns
        # that "cannot be verified" into a real check.
        STALE_EVAL_HOURS = 3
        last_eval = st.get("last_eval_ms")
        if isinstance(last_eval, (int, float)):
            eval_lag_h = (now_ms - int(last_eval)) / 3_600_000.0
            if eval_lag_h > STALE_EVAL_HOURS:
                starved.append((key, eval_lag_h))
        # absent field = first run after the heartbeat was deployed, or a
        # strategy that has not hit a closed hour yet. NOT an error.
        actual_for_key = actual_by_key[key]

        actual_dirs = [deal_side(d) for d in actual_for_key]
        actual_count = len(actual_for_key)
        if actual_dirs:
            actual_pos = max(set(actual_dirs), key=actual_dirs.count)
            if actual_dirs.count(0) == len(actual_dirs):
                actual_pos = 0
        else:
            actual_pos = 0

        # DIAGNOSTIC (added 23 Sep 2026, after deal_side() was found to
        # misread LONG as SHORT on real D-strategy deals - the real v2
        # API response for these deals has NO side/direction/
        # position_side field at all, so the fallback chain reaches
        # currentPosition, whose sign convention turned out not to match
        # what was assumed). Rather than guess again, dump the FULL raw
        # deal JSON whenever the direction read is going to matter for
        # this key, so the next mismatch is diagnosable from ONE run
        # instead of a back-and-forth.
        #
        # 2026-12-30: the direction IS now readable (the `type` boolean -
        # see deal_side()), so this dump is no longer the primary source
        # of truth; it stays as the evidence trail. It is now MASKED before
        # printing: the payload carries the Signal Bot's and the profile's
        # "code" fields and these logs are PUBLIC - the same leak class the
        # 20 Dec masking fixed in diag_3commas.py.
        if believed_pos != 0 and actual_for_key:
            for d in actual_for_key:
                log("INFO", f"  {key} raw deal JSON (for direction "
                    f"debugging): {json.dumps(mask_secrets(d), default=str)}")

        if believed_pos == 0 and actual_count > 0:
            side_str = {1: "LONG", -1: "SHORT"}.get(actual_pos, "?")
            mismatches.append((key, f"bot flat but 3Commas has {side_str} "
                                    f"({actual_count} deal(s))", actual_for_key))
        elif believed_pos != 0 and actual_count == 0:
            side_str = "LONG" if believed_pos == 1 else "SHORT"
            mismatches.append((key, f"bot believes {side_str} but 3Commas "
                                    f"has no position", []))
        elif believed_pos != 0 and actual_count > 0:
            if actual_pos == 0:
                # FIXED 23 Sep 2026: a genuinely UNKNOWN direction (none of
                # the deal's fields could be read, distinct from a real
                # opposite-direction conflict) was previously treated as a
                # FAIL-level mismatch, contradicting this project's own
                # stated design ("don't call 0-direction a mismatch, would
                # create noise every reconcile - treat as WARN not FAIL")
                # which was documented but never actually implemented here.
                bot_side = "LONG" if believed_pos == 1 else "SHORT"
                log("WARN", f"  {key}: bot believes {bot_side}, 3Commas has "
                    f"{actual_count} deal(s) but direction could not be "
                    f"determined from any known field - not counted as a "
                    f"mismatch, but worth a human glance")
                healthy += 1
            elif actual_pos != believed_pos:
                bot_side = "LONG" if believed_pos == 1 else "SHORT"
                thc_side = "LONG" if actual_pos == 1 else "SHORT"
                mismatches.append((key, f"direction mismatch: bot={bot_side}, "
                                        f"3Commas={thc_side}", actual_for_key))
            else:
                healthy += 1
        else:
            healthy += 1

        confirm_n = CONFIRM_N_BY_STRATEGY.get(strategy)
        if (confirm_n
                and believed_pos == 0
                and trades_count == 0
                and st.get("streak_len") is not None
                and st["streak_len"] >= confirm_n
                and not st.get("streak_fired", False)):
            silent_stucks.append((key, st["streak_len"], confirm_n))

    # ---- Engine 2 (XS) reconciliation: state_xs.json vs live deals --------
    xs_healthy = 0
    if not os.path.exists(XS_STATE_FILE):
        log("INFO", "XS: state_xs.json not found - XS reconciliation skipped")
    else:
        state_xs = None
        try:
            with open(XS_STATE_FILE, encoding="utf-8") as f:
                state_xs = json.load(f)
        except Exception as e:
            log("WARN", f"XS: state_xs.json unreadable ({type(e).__name__}: {e}) "
                        "- XS reconciliation skipped")
        if isinstance(state_xs, dict):
            xs_healthy, xs_mismatches, xs_starved, xs_skip = reconcile_xs(
                state_xs, xs_deals, now_ms)
            if xs_skip:
                log("INFO", f"XS: {xs_skip} - XS reconciliation skipped")
            else:
                in_settle = ((now_ms // 60_000) % 60) < XS_SETTLE_MINUTES
                log("INFO", f"XS summary: healthy={xs_healthy}, "
                    f"mismatches={len(xs_mismatches)}, "
                    f"not-being-evaluated={len(xs_starved)}"
                    + (" (hourly action window: XS mismatches are WARN only)"
                       if in_settle and xs_mismatches else ""))
                # D5: a DEGRADED leg (3Commas would not open it) is a
                # WARN, NEVER a failure. The belief agrees with reality
                # (the leg is flat), so the reconcile stays green - this
                # is the slow report channel: it runs every 30 minutes and
                # never flaps. The immediate signal is 3Commas' own
                # "Signal Bot Issues" notification; the daily summary is
                # the owner's xs-monitor.ps1.
                degraded = state_xs.get("degraded") or {}
                if isinstance(degraded, dict):
                    for sym in sorted(degraded.keys()):
                        ep = degraded.get(sym) or {}
                        if not isinstance(ep, dict):
                            continue
                        since = ep.get("since_ms")
                        age_min = 0.0
                        if isinstance(since, (int, float)) and since > 0:
                            age_min = (now_ms - int(since)) / 60000.0
                        state_txt = (
                            "BLOCKED" if ep.get("blocked") else "DEGRADED"
                        )
                        log(
                            "WARN",
                            f"  XS:{sym}: {state_txt} - 3Commas would not "
                            f"open the leg ({ep.get('reason') or 'no deal'}, "
                            f"{age_min:.0f} min, "
                            f"attempts={ep.get('attempts', 0)})"
                        )
                if xs_mismatches and in_settle:
                    for key, why in xs_mismatches:
                        log("WARN", f"  {key}: {why} - deferred: hourly XS "
                                    f"action may still be in flight")
                else:
                    for key, why in xs_mismatches:
                        mismatches.append((key, why, []))
                starved.extend(xs_starved)

    log("INFO", f"summary: healthy={healthy + xs_healthy}, mismatches={len(mismatches)}, "
        f"silent-stuck={len(silent_stucks)}, "
        f"not-being-evaluated={len(starved)}, skipped={skipped}")

    if starved:
        log("FAIL", f"{len(starved)} strategy(ies) NOT BEING EVALUATED "
                    f"(data is current but the strategy itself is not "
                    f"being run against closed hours):")
        for key, lag_h in starved:
            log("FAIL", f"  {key}: last evaluated {lag_h:.1f}h ago "
                        f"(threshold {STALE_EVAL_HOURS}h). This is the "
                        f"failure that hid Strategy C for six days - a "
                        f"strategy that is not being evaluated looks "
                        f"identical to one correctly sitting flat.")

    if silent_stucks:
        log("WARN", f"{len(silent_stucks)} swing strategy instance(s) stuck:")
        for key, sl, cn in silent_stucks:
            log("WARN", f"  {key}: streak={sl}/{cn}, pos=0, never fired")

    if mismatches:
        log("FAIL", f"{len(mismatches)} mismatch(es):")
        for key, why, trades in mismatches:
            log("FAIL", f"  {key}: {why}")
            for t in trades[:3]:
                # 2026-12-16 (anomaly audit): same fix as the unmatched
                # dump above - name='?' was printed for every real deal
                # because the bot name lives in signalBot.name. The
                # created/entered timestamps are what makes a mismatch
                # diagnosable in ONE run (the stated goal of this tool):
                # they show whether the deal is OLDER than the state the
                # bot compared (stale checkout) or NEWER (real drift).
                log("FAIL", f"      name={get_bot_name(t)!r}  "
                    f"pair={t.get('pair', t.get('market', '?'))!r}  "
                    f"status={t.get('status', '?')!r}  "
                    f"created={t.get('createdAt') or t.get('created_at') or '?'}  "
                    f"entered={t.get('enteredAt') or t.get('entered_at') or '?'}  "
                    f"strategyId={t.get('strategyId', '?')!r}")
        return 1

    # Not-being-evaluated is a FAIL too, but reported only AFTER
    # mismatches so a direction mismatch is never masked by a noisier,
    # more recent problem. (M3, 3 Oct 2026.)
    if silent_stucks or starved:
        return 1

    log("OK", f"all {healthy + xs_healthy} pair(s) in sync with 3Commas")
    return 0


if __name__ == "__main__":
    try:
        if "--selftest" in sys.argv:
            sys.exit(selftest())
        sys.exit(main())
    except Exception as e:
        log("ERROR", f"unhandled exception: {type(e).__name__}: {e}")
        sys.exit(99)

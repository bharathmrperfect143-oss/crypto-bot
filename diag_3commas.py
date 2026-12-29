"""Diagnostic: test 3Commas v2 REST API endpoints.

v2 base URL: https://trade.3commas.io (paths under /open_api/...)
v2 auth: HMAC-SHA256 of METHOD\\nPATH\\nTS\\nRECV\\nBODY, Base64 encoded
        headers: X-API-Key, X-Signature, X-Timestamp, X-Recv-Window

CONFIRMED WORKING: /open_api/api_profiles  (returned real JSON)
STILL SEARCHING:  the Strategy endpoint path (404 on /open_api/strategies)
"""

import os
import sys
import hmac
import hashlib
import base64
import json
import re
import time
import urllib.request
import urllib.error


API_BASE = "https://trade.3commas.io"
RECV_WINDOW = 60000

# ---------------------------------------------------------------------------
# SECRET HYGIENE (2026-12-20)
#
# The repository is PUBLIC and the GitHub Actions logs are public. The
# Signal Bot payload carries the per-pair wtalerts ORDER CODES - those are
# credentials: anybody holding one can place a trade on the 3Commas
# account. This diagnostic therefore NEVER prints a code, not even in a
# body preview. Everything that looks like a code is replaced by
# "<masked len=N>" before it reaches a log.
#
# The masked dump exists for one reason: on 2026-12-19 the CRVUSDT leg was
# accepted by the webhook but never created a deal on 3Commas, and the
# most likely cause is that the pair or its code is missing on the XS
# Signal Bot. Reading WHICH pairs that bot has is what decides the fix.
# ---------------------------------------------------------------------------
SENSITIVE_KEY_HINTS = (
    "code", "secret", "token", "key", "webhook", "alert",
    "password", "passphrase", "signature",
)
_CODEISH = re.compile(r"^[A-Za-z0-9]{8,}$")


def _mask_value(value):
    s = str(value)
    return f"<masked len={len(s)}>"


def _is_sensitive_key(key):
    k = str(key).lower()
    return any(h in k for h in SENSITIVE_KEY_HINTS)


def _looks_like_code(value):
    """True when a string value looks like a credential rather than a label.

    wtalerts order codes and GitHub PATs are long, mixed or punctuated
    tokens. Plain lowercase words ("application", "completed") are not
    credentials and stay readable.
    """
    s = str(value)
    if len(s) < 8 or not isinstance(value, str):
        return False
    if s.upper().endswith(("USDT", "USDC", "BUSD")):
        return False
    has_digit = any(c.isdigit() for c in s)
    has_under = "_" in s or "-" in s
    mixed_case = any(c.isupper() for c in s) and any(c.islower() for c in s)
    return has_digit or has_under or mixed_case


def _mask_text(text):
    """Blank out anything that looks like an order code inside free text."""
    def repl(m):
        tok = m.group(0)
        if tok.upper().endswith(("USDT", "USDC", "BUSD")):
            return tok
        if tok.isdigit():
            return tok
        if not _looks_like_code(tok):
            return tok
        return _mask_value(tok)
    return re.sub(r"[A-Za-z0-9_\-]{8,}", repl, str(text))


def _walk(obj, path="", out=None, depth=0):
    """Flatten a JSON object into (path, value) pairs, masking secrets."""
    if out is None:
        out = []
    if depth > 5:
        return out
    if isinstance(obj, dict):
        for k, v in obj.items():
            p = f"{path}.{k}" if path else str(k)
            if _is_sensitive_key(k):
                out.append((p, _mask_value(v)))
            elif isinstance(v, (dict, list)):
                _walk(v, p, out, depth + 1)
            elif _looks_like_code(v):
                out.append((p, _mask_value(v)))
            else:
                out.append((p, v))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            p = f"{path}[{i}]"
            if isinstance(v, (dict, list)):
                _walk(v, p, out, depth + 1)
            else:
                out.append((p, v))
    return out


def call(method, path):
    api_key = os.environ.get("THREECOMMAS_API_KEY", "")
    secret = os.environ.get("THREECOMMAS_API_SECRET", "")
    if not api_key or not secret:
        return None, "MISSING_KEYS"

    body = ""
    ts = str(int(time.time() * 1000))
    payload = f"{method}\n{path}\n{ts}\n{RECV_WINDOW}\n{body}"
    sig = base64.b64encode(
        hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest()
    ).decode()
    url = f"{API_BASE}{path}"
    headers = {
        "X-API-Key": api_key,
        "X-Signature": sig,
        "X-Timestamp": ts,
        "X-Recv-Window": str(RECV_WINDOW),
        "User-Agent": "diag/2.0",
    }

    req = urllib.request.Request(url, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            body_text = r.read().decode("utf-8", errors="replace")
            preview = _mask_text(body_text[:200].replace("\n", " "))
            ct = r.headers.get("Content-Type", "?")
            return True, f"HTTP {r.status}  ct={ct}  body[:200]={preview!r}"
    except urllib.error.HTTPError as e:
        body = ""
        try:
            body = _mask_text(e.read().decode("utf-8", errors="replace")[:200])
        except Exception:
            pass
        if e.code == 404:
            return None, f"404 (not found)"
        return False, f"HTTP {e.code}  body={body!r}"
    except urllib.error.URLError as e:
        return False, f"URLError: {e.reason}"
    except Exception as e:
        return False, f"ERROR: {type(e).__name__}: {e}"


def call_json(method, path, safe=False):
    """Same v2 auth as call(), but returns the PARSED body.

    Returns (True, data) on success, (False, error_text) otherwise.

    safe=True suppresses the raw exception text: urllib embeds the full
    URL in its error messages, and the signal-bot paths carry the bot's
    own CODE - a credential. Only the exception TYPE is kept then.
    """
    api_key = os.environ.get("THREECOMMAS_API_KEY", "")
    secret = os.environ.get("THREECOMMAS_API_SECRET", "")
    if not api_key or not secret:
        return False, "MISSING_KEYS"
    body = ""
    ts = str(int(time.time() * 1000))
    payload = f"{method}\n{path}\n{ts}\n{RECV_WINDOW}\n{body}"
    sig = base64.b64encode(
        hmac.new(secret.encode(), payload.encode(), hashlib.sha256).digest()
    ).decode()
    url = f"{API_BASE}{path}"
    headers = {
        "X-API-Key": api_key,
        "X-Signature": sig,
        "X-Timestamp": ts,
        "X-Recv-Window": str(RECV_WINDOW),
        "User-Agent": "diag/2.0",
    }
    req = urllib.request.Request(url, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return True, json.loads(r.read().decode("utf-8", errors="replace"))
    except urllib.error.HTTPError as e:
        try:
            e.close()
        except Exception:
            pass
        return False, f"HTTP {e.code}"
    except urllib.error.URLError as e:
        return False, ("URLError" if safe else f"URLError: {e.reason}")
    except Exception as e:
        if safe:
            return False, f"ERROR: {type(e).__name__}"
        return False, f"ERROR: {type(e).__name__}: {e}"


def _items_of(data):
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for k in ("items", "data", "result", "signalBots", "results"):
            if isinstance(data.get(k), list):
                return data[k]
    return []


def _bot_name_of(item):
    if not isinstance(item, dict):
        return ""
    for f in ("name", "title", "botName"):
        if item.get(f):
            return str(item[f])
    return ""


def dump_xs_signal_bot():
    """Print the XS Signal Bot's configuration with every code masked.

    Answers the one question the 2026-12-19 CRVUSDT incident needs: is
    CRVUSDT configured on the XS Signal Bot at all, and does the bot have
    an order code for it? Pair names are printed plainly (they are not
    secret); every order code is masked.
    """
    print("\n" + "=" * 70)
    print("XS Signal Bot configuration (ALL order codes masked)")
    print("=" * 70)
    ok, data = call_json("GET", "/open_api/signal_bots")
    if not ok:
        print(f"[FAIL] GET /open_api/signal_bots -> {data}")
        return False
    items = _items_of(data)
    print(f"signal bots returned: {len(items)}")
    if not items:
        print("  (empty list - the API does not expose the signal bots here)")
        return False
    xs_items = [it for it in items if "xs-" in _bot_name_of(it).lower()]
    if not xs_items:
        print("  no bot whose name contains 'xs-' was found - names:")
        for it in items[:40]:
            print(f"    {_bot_name_of(it) or '(no name)'}")
        return False
    for it in xs_items:
        print(f"\n-- bot: {_bot_name_of(it)}")
        flat = _walk(it)
        pair_lines = []
        for p, v in flat:
            low = str(v).upper()
            if low.endswith(("USDT", "USDC", "BUSD")):
                pair_lines.append(f"    {p} = {v}")
        if pair_lines:
            print("  configured pairs:")
            for line in pair_lines:
                print(line)
        else:
            print("  (no pair-shaped value found - raw field list below)")
        print("  fields (codes masked):")
        for p, v in flat[:120]:
            print(f"    {p} = {v}")
    return True


def _code_fingerprint(code):
    """sha256 fingerprint of a code - the code itself is never printed."""
    return hashlib.sha256(str(code).encode("utf-8")).hexdigest()[:12]


def _xs_bot_code():
    """The XS Signal Bot's own code. NEVER printed, never logged.

    It is a credential: anybody holding it can place a trade on the
    3Commas account. It is only ever used as a URL path segment.
    """
    ok, data = call_json("GET", "/open_api/signal_bots")
    if not ok:
        return None
    for it in _items_of(data):
        if not isinstance(it, dict):
            continue
        if "xs-" in _bot_name_of(it).lower():
            code = it.get("code")
            if isinstance(code, str) and code.strip():
                return code.strip()
    return None


def dump_xs_signal_bot_alerts():
    """Print the XS Signal Bot's per-pair order codes - FINGERPRINTS ONLY.

    This is the decisive evidence for the 2026-12-19 CRVUSDT incident: the
    per-pair order code the bot actually holds vs the one in the GitHub
    secret. The codes themselves are never printed - only their length
    and a 12-char sha256 fingerprint.
    """
    print("\n" + "=" * 70)
    print("XS Signal Bot per-pair order codes (fingerprints only)")
    print("=" * 70)
    code = _xs_bot_code()
    if not code:
        print("[FAIL] the XS signal bot code could not be read")
        return False
    ok, alerts = call_json(
        "GET", f"/open_api/signal_bots/{code}/alerts", safe=True
    )
    if not ok:
        print(f"[FAIL] GET the signal bot alert templates -> {alerts}")
        return False
    cand = alerts.get("alerts") if isinstance(alerts, dict) else None
    if not isinstance(cand, dict):
        cand = alerts if isinstance(alerts, dict) else {}
    pairs = {}
    for pair, val in cand.items():
        if not isinstance(val, dict):
            continue
        codes = val.get("codes") if isinstance(val.get("codes"), dict) else val
        if not isinstance(codes, dict):
            continue
        clean = {
            str(k): v for k, v in codes.items()
            if isinstance(v, str) and v.strip()
        }
        if clean:
            pairs[str(pair)] = clean
    if not pairs:
        print("[FAIL] the alert payload has no pair/code structure - the "
              "masked raw shape follows")
        for p, v in _walk(alerts)[:60]:
            print(f"    {p} = {v}")
        return False
    for pair in sorted(pairs):
        print(f"\n-- pair: {pair}")
        for action in sorted(pairs[pair]):
            val = pairs[pair][action]
            print(
                f"    {action}: len={len(val)} "
                f"fp={_code_fingerprint(val)}"
            )
    return True


def dump_xs_signal_logs():
    """Print the XS Signal Bot's action log (the 3Commas 'Actions' column).

    The 3Commas notification "Signal Bot Issues" points at exactly this
    log: it holds the real reason a rejected order failed. Every message
    is masked before it is printed.
    """
    print("\n" + "=" * 70)
    print("XS Signal Bot action log (last entries, masked)")
    print("=" * 70)
    code = _xs_bot_code()
    if not code:
        print("[FAIL] the XS signal bot code could not be read")
        return False
    ok, logs = call_json("GET", f"/open_api/signal_bots/{code}/logs", safe=True)
    if not ok:
        print(f"[FAIL] GET the signal bot logs -> {logs}")
        return False
    items = _items_of(logs)
    if not items:
        print("(no log entries returned)")
        return True
    # 2026-12-30 FIX: the API returns the log entries NEWEST FIRST, so
    # items[-15:] printed the OLDEST 15 entries - which is why the dump
    # kept showing the 19-20 Dec "Bot on pause" window and NEVER the
    # recent entries (26-29 Dec were invisible). That misread the evidence
    # in every investigation so far. Print the NEWEST 15 and state the
    # total, so the window can never be misread again.
    print(f"    (total entries returned: {len(items)} - showing the NEWEST 15)")
    for entry in items[:15]:
        if not isinstance(entry, dict):
            continue
        created = entry.get("createdAt") or entry.get("updatedAt") or ""
        status = entry.get("status") or ""
        # every scalar field is printed, masked: the "message" field holds
        # the wtalerts order code (a credential), the "comment" field is
        # where 3Commas puts the REASON an alert was declined
        parts = []
        for key, val in entry.items():
            if key in ("createdAt", "updatedAt", "status"):
                continue
            if isinstance(val, (dict, list)):
                continue
            txt = _mask_text(str(val))
            if txt:
                parts.append(f"{key}={txt}")
        print(f"    {created} [{status}] " + " | ".join(parts))
    return True


def dump_signal_bots_pause():
    """Print the pause state of EVERY signal bot (names only, no codes).

    The XS bot was paused since 2026-12-19 and every alert it received
    was declined ("Bot on pause") - a paused signal bot cannot open ANY
    order, and nothing in the repo noticed. This dump makes the same
    fault visible for every bot, not just the XS one.
    """
    print("\n" + "=" * 70)
    print("ALL signal bots: pause state (names only, no codes)")
    print("=" * 70)
    ok, data = call_json("GET", "/open_api/signal_bots")
    if not ok:
        print(f"[FAIL] GET /open_api/signal_bots -> {data}")
        return False
    items = _items_of(data)
    paused = []
    for it in sorted(items, key=lambda x: _bot_name_of(x)):
        if not isinstance(it, dict):
            continue
        name = _bot_name_of(it) or "(no name)"
        is_paused = bool(it.get("pause"))
        if is_paused:
            paused.append(name)
        print(
            f"    {name:42s} pause={'YES' if is_paused else 'no ':3s} "
            f"enabled={it.get('enabled')}  time={it.get('time')}"
        )
    print(f"  signal bots: {len(items)}   PAUSED: {len(paused)}")
    if paused:
        print("  ** a paused signal bot DECLINES every alert it receives **")
        for name in paused:
            print(f"     - {name}")
    return True


def main():
    print("=" * 70)
    print("3Commas v2 REST API endpoint discovery")
    print(f"base: {API_BASE}")
    print("=" * 70)

    endpoints = [
        ("/open_api/api_profiles?exchanges=BINANCE",
         "API Profiles (CONFIRMED WORKING - sanity check)"),
        ("/open_api/strategies", "tried, returned 404"),
        ("/open_api/strategy", "singular variant"),
        ("/open_api/strategies/list", "list subpath"),
        ("/open_api/strategies?limit=20", "limit param only"),
        ("/open_api/bots", "DCA bots endpoint"),
        ("/open_api/bots?limit=20", "DCA bots with limit"),
        ("/open_api/signal_bots", "Signal bots"),
        ("/open_api/smart_trades", "Smart trades"),
        ("/open_api/positions", "positions"),
        ("/open_api/positions?state=active", "active positions"),
        ("/open_api/accounts/positions", "account positions"),
        ("/open_api/deals", "deals"),
        ("/open_api/deals?scope=active", "active deals"),
    ]

    for path, desc in endpoints:
        ok, result = call("GET", path)
        if ok is True:
            status = "OK"
        elif ok is None:
            status = "404"
        else:
            status = "FAIL"
        print(f"\n[{status}] {path}")
        print(f"        {desc}")
        print(f"        {result}")

    print("\n" + "=" * 70)
    print("Goal: find an [OK] that returns a list/array of strategies or deals.")
    print("If all 404, click 'Strategy' in docs sidebar and tell me the endpoint path.")

    dump_xs_signal_bot()
    dump_xs_signal_bot_alerts()
    dump_xs_signal_logs()
    dump_signal_bots_pause()


if __name__ == "__main__":
    main()

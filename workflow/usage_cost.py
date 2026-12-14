#!/usr/bin/env python3
"""Cost of one model run from the token usage the API reported (cakeml-lean4 DECISIONS 49; no estimates).

  usage_cost.py RUN [RUN ...]     RUN = a codex_astra.sh OUTPREFIX (or its .meta.json / .raw) or a `claude -p` stream-json .jsonl

GPT (codex_astra.sh): usage from .meta.json (turn.completed); if the run was cut, from the per-call session record
OUTPREFIX.codex (tools/astra_gateway/codex_usage.py), with open_call=True when one in-flight response is missing.
Claude (stream-json): total_cost_usd of the `result` line; if the run was cut (no result line), the final usage of each API
response from its message_delta stream event (Claude Code 2.1 writes these with `--output-format stream-json --verbose`),
priced at the list prices below. Without stream events, the assistant events give exact input/cache counts but only partial output counts:
source "messages-partial-output" marks such a figure as a lower bound.
Prices per M tokens, OpenAI / Anthropic official standard prices: (input, cached input, output)."""
import glob, json, os, sys

# Claude cache writes: 5-minute 1.25x input, 1-hour 2x input (Claude Code writes 1-hour entries); checked on an M3 Opus audit:
# these prices reproduce `claude -p`'s total_cost_usd exactly.
PRICES = {"gpt-6.2-astra": (8.00, 0.40, 40.00), "gpt-6.3-astra": (8.00, 0.40, 40.00), "gpt-6.2-sol": (2.00, 0.10, 10.00),
          "claude-opus-5-5": (4.00, 0.20, 20.00), "claude-sonnet-5-5": (2.00, 0.10, 10.00), "claude-haiku-5-5": (0.10, 0.01, 0.50)}
HERE = os.path.dirname(os.path.abspath(__file__))
for cand in (os.environ.get("ASTRA_GATEWAY_DIR", ""), os.path.join(HERE, "..", "..", "candle-hol4-lean4-study", "tools", "astra_gateway")):
    if cand and os.path.exists(os.path.join(cand, "codex_usage.py")):
        sys.path.insert(0, cand); break
import codex_usage  # noqa: E402


def gpt_usd(model, u):
    pi, pc, po = PRICES[model]
    i, c, o = u.get("input_tokens", 0) or 0, u.get("cached_input_tokens", 0) or 0, u.get("output_tokens", 0) or 0
    return ((i - c) * pi + c * pc + o * po) / 1e6  # Codex counts cached tokens inside input_tokens


def codex_run(prefix):
    """-> dict(model, gateway, input, cached, output, usd, seconds, source, open_call); source None = no usage record."""
    for suf in (".meta.json", ".raw"):
        if prefix.endswith(suf): prefix = prefix[: -len(suf)]
    meta = json.load(open(prefix + ".meta.json")) if os.path.exists(prefix + ".meta.json") else {}
    model = meta.get("requested_model") or os.environ.get("RUN_MODEL", "gpt-6.2-astra")
    u, src, oc = meta.get("usage"), meta.get("usage_source") or ("turn.completed" if meta.get("usage") else None), meta.get("open_call")
    if not u:
        r = codex_usage.rollout_usage(prefix)
        if r and r.get("usage"): u, src, oc = r["usage"], "rollout", r.get("open_call")
    pu = (meta.get("probe") or {}).get("usage") or {}  # the gateway probe call made just before the run
    tot = {k: (u or {}).get(k, 0) + pu.get(k, 0) for k in ("input_tokens", "cached_input_tokens", "output_tokens")}
    return dict(model=model, gateway=meta.get("gateway", "?"), input=tot["input_tokens"], cached=tot["cached_input_tokens"],
                output=tot["output_tokens"], usd=gpt_usd(model, tot) if u or pu else None, seconds=meta.get("seconds"),
                source=src, open_call=oc)


def claude_run(path, model_default="claude-opus-5-5"):
    res, msgs, model, cur, exact = [], {}, None, None, set()
    for l in open(path, encoding="utf-8", errors="replace"):
        try: o = json.loads(l)
        except Exception: continue
        t = o.get("type")
        if t == "result": res.append(o)
        elif t == "assistant":
            m = o.get("message") or {}
            if m.get("model") and m["model"] != "<synthetic>": model = model or m["model"]
            if m.get("id") and m.get("usage") and m["id"] not in exact: msgs[m["id"]] = dict(m["usage"])
        elif t == "stream_event":
            e = o.get("event") or {}
            if e.get("type") == "message_start":
                m = e.get("message") or {}; cur = m.get("id")
                if cur and m.get("usage"): msgs[cur] = dict(m["usage"])
            elif e.get("type") == "message_delta" and cur and e.get("usage"):
                u = msgs.setdefault(cur, {}); u.update({k: v for k, v in e["usage"].items() if k != "cache_creation"}); exact.add(cur)
    model = model or model_default
    keys = ("input_tokens", "cache_read_input_tokens", "cache_creation_input_tokens", "output_tokens")
    if res:
        sess = {}
        tot = {k: 0 for k in keys}
        for r in res:
            sess[r.get("session_id") or id(r)] = max(sess.get(r.get("session_id") or id(r), 0), r.get("total_cost_usd", 0) or 0)
            for k in tot: tot[k] += (r.get("usage") or {}).get(k, 0) or 0
        usd, src, secs = sum(sess.values()), "result", sum((r.get("duration_ms", 0) or 0) for r in res) // 1000
    else:
        tot = {k: sum((u.get(k, 0) or 0) for u in msgs.values()) for k in keys}
        pi, pc, po = PRICES[model]  # KeyError for a model without a listed price: add it, never guess
        w5 = sum(((u.get("cache_creation") or {}).get("ephemeral_5m_input_tokens", 0) or 0) for u in msgs.values())
        w1 = tot["cache_creation_input_tokens"] - w5  # the rest are 1-hour writes
        usd = (tot["input_tokens"] * pi + tot["cache_read_input_tokens"] * pc + w5 * pi * 1.25 + w1 * pi * 2 + tot["output_tokens"] * po) / 1e6
        src = None if not msgs else ("stream-events" if set(msgs) <= exact else "messages-partial-output")
        secs = None
    inp = tot["input_tokens"] + tot["cache_read_input_tokens"] + tot["cache_creation_input_tokens"]
    return dict(model=model, gateway="anthropic", input=inp, cached=tot["cache_read_input_tokens"], output=tot["output_tokens"],
                usd=usd if src else None, seconds=secs, source=src, open_call=None)


if __name__ == "__main__":
    for a in sys.argv[1:]:
        r = claude_run(a) if a.endswith(".jsonl") else codex_run(a)
        print(json.dumps({"run": a, **r}))

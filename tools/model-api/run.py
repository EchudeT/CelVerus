"""Use the active Codex provider for reproducible research calls."""
import argparse
import json
import os
from pathlib import Path
import sys
import time
import tomllib

sys.dont_write_bytecode = True
import requests


def settings(config_dir=None):
    return os.environ["CEL_API_BASE"], os.environ["CEL_API_KEY"], {}


def models():
    base, key, _ = settings()
    response = requests.get(base + "/models", headers={"Authorization": "Bearer " + key}, timeout=30)
    if not response.ok:
        raise RuntimeError(f"Model listing HTTP {response.status_code}")
    return response.json()


def call(model, messages, max_output_tokens=8192, effort="high", timeout=300, tools=None, temperature=None):
    base, key, _ = settings()
    payload = dict(model=model, input=messages,
                   reasoning={"effort": effort}, store=False, stream=True)
    if max_output_tokens is not None:
        payload["max_output_tokens"] = max_output_tokens
    if temperature is not None:
        payload["temperature"] = temperature
    if tools is not None:
        payload.update(tools=tools, include=["reasoning.encrypted_content"])
    start = time.perf_counter()
    # Explicit retries belong to the experiment runner and its recorded budget.
    with requests.post(base + "/responses", headers={"Authorization": "Bearer " + key},
                       json=payload, stream=True, timeout=(30, timeout)) as response:
        if not response.ok:
            detail = response.text[:1200].replace(key, "[REDACTED]")
            raise RuntimeError(f"Responses HTTP {response.status_code}: {detail}")
        text_parts, final = [], None
        for line in response.iter_lines():
            if time.perf_counter() - start >= timeout:
                raise TimeoutError('Model response timed out at its wall-clock budget')
            if not line or not line.startswith(b"data:"):
                continue
            data = line[5:].strip()
            if data == b"[DONE]":
                continue
            event = json.loads(data)
            kind = event.get("type")
            if kind == "response.output_text.delta":
                text_parts.append(event["delta"])
            elif kind in ("response.completed", "response.incomplete", "response.failed"):
                final = event.get("response", {})
                break
            elif kind == "error":
                raise RuntimeError("Provider stream error: " + str(event.get("message", "unknown"))[:500])
        if final is None:
            raise RuntimeError("Response stream ended without terminal response")
        full = "\n".join(c.get("text", "") for item in final.get("output", [])
                         if item.get("type") == "message" for c in item.get("content", [])
                         if c.get("type") == "output_text")
        result = dict(requested_model=model, returned_model=final.get("model"),
                    response_id=final.get("id"), status=final.get("status"),
                    incomplete_details=final.get("incomplete_details"), error=final.get("error"),
                    text=full or "".join(text_parts), usage=final.get("usage", {}),
                    seconds=round(time.perf_counter() - start, 3),
                    parameters={"reasoning_effort": effort, "max_output_tokens": max_output_tokens,
                                "store": False, "stream": True})
        if tools is not None:
            result["output"] = final.get("output", [])
        return result


def main():
    p = argparse.ArgumentParser()
    p.add_argument("action", choices=["models", "call"])
    p.add_argument("--model")
    p.add_argument("--prompt", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--max-output-tokens", type=int, default=8192)
    p.add_argument("--effort", default="high")
    a = p.parse_args()
    result = models() if a.action == "models" else call(a.model, [{"role": "user", "content": a.prompt.read_text(encoding="utf-8")}], a.max_output_tokens, a.effort)
    data = json.dumps(result, ensure_ascii=False, indent=2)
    if a.output:
        a.output.parent.mkdir(parents=True, exist_ok=True)
        a.output.write_text(data, encoding="utf-8")
    else:
        print(data)


if __name__ == "__main__":
    main()

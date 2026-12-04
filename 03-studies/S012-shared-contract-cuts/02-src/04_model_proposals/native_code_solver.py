"""Run the established proof-edit dialogue on the frontier of a native crate search."""
from time import monotonic
from types import SimpleNamespace

import prefetched_contract_dialogue as dialogue
from checked_sketch import usable_sketches
from study_runtime import model_api


def final_candidate_prompt(prompt):
    return prompt + ("\nThis is the final request. Use the contracts already shown and submit "
                     "one complete candidate in a body fence now for Verus to check.")


def complete(repository, target, sketches, check_body, *, model, deadline, max_calls=8,
             output_limit=8000, request_timeout=150, temperature=None, transport_attempts=1,
             prefer_checked=False, api_client=None, record_seed=None):
    catalog = repository.catalog
    view = SimpleNamespace(cat=catalog, target=target, raw=catalog.modules[target.file])
    task = dialogue.Task(view)
    body = task.initial
    diagnostics = "The masked proof does not establish the target contract."
    if sketches:
        ranked = usable_sketches(sketches) if prefer_checked else []
        draft, verdict = ranked[0] if ranked else min(sketches, key=lambda pair: (
            any("recursive" in msg for msg in pair[1]["errors"]), pair[0].get("residuals", 99),
            len(pair[0]["body"])))
        body = draft["body"].strip()[1:-1].strip()
        diagnostics = "\n".join(verdict["errors"][:4]) or diagnostics
    if record_seed is not None:
        record_seed(draft["body"] if sketches else "{"+body+"}")
    api = model_api() if api_client is None else api_client
    rounds, reads, history = [], "", ""
    requested_local_edit = False
    for query in range(max_calls):
        remaining = int(deadline - monotonic())
        if remaining <= 1:
            break
        task.last_submission = query+1==max_calls
        prompt = task.prompt(body, "", diagnostics, reads, history).replace("Verus 2025.11", "Verus")
        prompt += "\nEdit only the target body. Preserve the declared signature, measure and executable statements."
        if query + 1 == max_calls and not any(r["candidates"] for r in rounds):
            prompt = final_candidate_prompt(prompt)
        elif query + 1 == max_calls and task.residual_policy in ("submit","group","slice") and requested_local_edit:
            prompt = task.finalize(prompt)
        requested_local_edit = requested_local_edit or task.edit_next
        reply = None
        for attempt in range(transport_attempts):
            remaining = int(deadline - monotonic())
            if remaining <= 1:
                break
            try:
                kwargs = {"temperature": temperature} if temperature is not None else {}
                response = api.call(model, [{"role":"user","content":prompt}], output_limit, "low",
                                    min(request_timeout, remaining), **kwargs)
                if response["status"] == "failed" and not response.get("returned_model") and not response.get("text"):
                    rounds.append(dict(prompt=prompt, model=model, effort="low", status="transport_error",
                                       error="provider_failed", usage=response.get("usage"), candidates=[]))
                    continue
                reply = response
                break
            except (OSError, RuntimeError, TimeoutError) as error:
                rounds.append(dict(prompt=prompt, model=model, effort="low", status="transport_error",
                                   error=type(error).__name__, usage=None, candidates=[]))
        if reply is None:
            if transport_attempts > 1:
                break
            if sum(r["status"]=="transport_error" for r in rounds) >= 2:
                break
            continue
        row = dict(prompt=prompt, answer=reply["text"], model=reply["returned_model"], effort="low",
                   status=reply["status"], usage=reply.get("usage"), seconds=reply["seconds"], candidates=[])
        rounds.append(row)
        if task.group:
            row["group"]=task.group
        if task.residual:
            row["obligation"] = task.residual
        if row["model"] != model or row["status"] not in ("completed","incomplete"):
            raise RuntimeError(f"Unexpected response model or status: {row['model']}, {row['status']}")
        queries, choices = task.parse(row["answer"], body, "")
        reports = []
        for fragment, measure in choices:
            if measure or monotonic() >= deadline:
                continue
            candidate = "{\n"+fragment+"\n}"
            verdict = check_body(candidate)
            row["candidates"].append(dict(body=candidate, **verdict))
            if verdict["passed"]:
                return candidate, rounds
            reports.append((fragment, verdict["errors"]))
        if reports:
            body, errors = min(reports, key=lambda pair: len(pair[1]) or 100)
            diagnostics = "\n".join(errors[:5]) or "Candidate did not verify."
        previous_reads = reads
        reads = task.resolve(queries, diagnostics)
        following = task.edit_next or bool(task.residual)
        task.observe_reads(queries, reports, previous_reads, reads)
        if reports and following:
            task.after_candidate(body,diagnostics)
        elif task.residual:
            task.residual=None
        history = ("Requested interfaces: "+", ".join(queries)) if queries else (
            "Revise the remaining native diagnostic." if reports else
            "Supply proof statements in a body fence or local replacements in an edits fence.")
    return None, rounds


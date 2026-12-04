"""Run the established proof-edit dialogue on the frontier of a native crate search."""
from time import monotonic
from types import SimpleNamespace
import re

import prefetched_contract_dialogue as dialogue
from checked_sketch import obligations, usable_sketches
from study_runtime import model_api


def final_candidate_prompt(prompt):
    return prompt + ("\nThis is the final request. Use the contracts already shown and submit "
                     "one complete candidate in a body fence now for Verus to check.")


def candidate_fence(answer):
    fence = re.fullmatch(r"\s*```(rust|verus|text|json)[ \t]*\r?\n(.*?)\r?\n[ \t]*```\s*",answer,re.S)
    if not fence or "```" in fence[2]:
        return answer
    content = fence[2].strip()
    if fence[1]=="json":
        return "```edits\n"+content+"\n```"
    if content.startswith("<body>") and content.endswith("</body>"):
        content=content[len("<body>"):-len("</body>")].strip()
    block=re.fullmatch(r"(?:by\s*)?\{(.*)\}",content,re.S)
    if block:
        content=block[1].strip()
    elif fence[1]=="text":
        return answer
    return "```body\n"+content+"\n```"


def complete(repository, target, sketches, check_body, *, model, deadline, max_calls=8,
             output_limit=8000, request_timeout=150, temperature=None, transport_attempts=1,
             prefer_checked=False, api_client=None, record_seed=None):
    catalog = repository.catalog
    view = SimpleNamespace(cat=catalog, target=target, raw=catalog.modules[target.file])
    task = dialogue.Task(view)
    body = task.initial
    diagnostics = "The masked proof does not establish the target contract."
    if prefer_checked:
        sketches = usable_sketches(sketches)
    if sketches:
        draft, verdict = sketches[0] if prefer_checked else min(sketches, key=lambda pair: (
            any("recursive" in msg for msg in pair[1]["errors"]), pair[0].get("residuals", 99),
            len(pair[0]["body"])))
        body = draft["body"].strip()[1:-1].strip()
        diagnostics = "\n".join(verdict["errors"][:4]) or diagnostics
    if record_seed is not None:
        record_seed(draft["body"] if sketches else "{"+body+"}")
    api = model_api() if api_client is None else api_client
    rounds, reads, history = [], "", ""
    checked = {}
    seen_diagnostics = set()
    checked_draft = (body,diagnostics) if sketches and obligations(verdict) else None
    best_open_count = len(set(verdict["errors"])) if checked_draft else None
    stalled = 0
    for query in range(max_calls):
        remaining = int(deadline - monotonic())
        if remaining <= 1:
            break
        final = query+1==max_calls or stalled>=2
        task.last_submission = final
        if final and stalled>=2:
            prompt=task.edit_prompt(body,"",diagnostics,reads,history)
        else:
            prompt=task.prompt(body,"",diagnostics,reads,history)
        prompt=prompt.replace("Verus 2025.11", "Verus")
        prompt += "\nEdit only the target body. Preserve the declared signature, measure and executable statements."
        if not body.strip():
            prompt += "\nThe target body is empty. Put proof statements directly in a body fence."
        if final:
            if stalled>=2:
                prompt += "\nThe same verifier obligations remain. Try a different derivation using the available contracts."
            prompt = final_candidate_prompt(prompt)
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
        queries, choices = task.parse(candidate_fence(row["answer"]), body, "")
        reports = []
        advanced = False
        for fragment, measure in choices:
            if measure or monotonic() >= deadline:
                continue
            candidate = "{\n"+fragment+"\n}"
            if candidate not in checked:
                checked[candidate] = check_body(candidate)
            verdict = checked[candidate]
            row["candidates"].append(dict(body=candidate, **verdict))
            if verdict["passed"]:
                return candidate, rounds
            errors = verdict["errors"]
            is_proof = bool(obligations(verdict))
            # Keep the failing statement for proof obligations. For ill-typed
            # drafts, changing a literal in the same compiler error is not progress.
            signature = tuple(sorted(set(" ".join(e.split()) if is_proof else e.partition(" | ")[0]
                                         for e in errors)))
            fresh = signature not in seen_diagnostics
            seen_diagnostics.add(signature)
            reports.append((fragment, errors, is_proof, fresh))
        if reports:
            body, errors, is_proof, fresh = min(reports,key=lambda r:(not r[2],len(r[1]) or 100,not r[3]))
            diagnostics = "\n".join(errors[:5]) or "Candidate did not verify."
            open_count=len(set(errors))
            # A new spelling of a failing assertion, or another retrieved
            # declaration, does not establish a proof obligation.
            advanced = is_proof and (best_open_count is None or open_count<best_open_count)
            if best_open_count is None and not is_proof:
                advanced = fresh and len(seen_diagnostics)==1
            if is_proof:
                if best_open_count is None or open_count<=best_open_count:
                    best_open_count=open_count
                    checked_draft = body, diagnostics
                else:
                    body,open_goals = checked_draft
                    diagnostics = open_goals+"\nLast rejected edit: "+diagnostics
            elif checked_draft is not None:
                body,open_goals = checked_draft
                diagnostics = open_goals+"\nLast rejected edit: "+diagnostics
        if final and (query+1==max_calls or not advanced or not is_proof):
            if stalled>=2:
                row["stop"]="repeated_native_diagnostics"
            break
        previous_reads = reads
        reads = task.resolve(queries, diagnostics)
        if advanced:
            stalled = 0
        else:
            stalled += 1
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


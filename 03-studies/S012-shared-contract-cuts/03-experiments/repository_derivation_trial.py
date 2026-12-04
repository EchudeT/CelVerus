"""Run repository contract search on masked MathSpec, then replay winners together."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

STUDY = Path(__file__).resolve().parents[1]
sys.path.extend(str(d) for d in sorted((STUDY / "02-src").iterdir()) if d.is_dir())

from blind_system import masked_project
from repository_derivation import Limits, Repository, Search, join
from study_runtime import model_api
from witness_index import Catalog
from witness_native import inventory, mathspec_joint, mathspec_passed, p, trial


def menus(repo, decl, depth):
    searches = []
    for scope, _, _ in join.partial.scopes(decl):
        search = Search(repo, decl, scope, Limits(depth=depth))
        plans = search.plans()
        if plans:
            searches.append((search, plans))
    if not searches:
        return [], None
    # Include one candidate combining all root obligations as well as alternatives at each root.
    combinations = [tuple((search, plans[0]) for search, plans in searches)]
    combinations.extend(((search, plan),) for search, plans in searches for plan in plans)
    options = []
    card = None
    for branches in combinations:
        body = "{\n" + "\n".join(s.scope.wrap(b.render()) for s, b in branches) + "\n}"
        paths = [step.file for _, b in branches for step in b.steps if step.file]
        if not any(o["body"] == body for o in options):
            options.append(dict(body=body, calls=len(paths), files=sorted(set(paths)),
                                residuals=sum(len(b.leaves) for _, b in branches)))
        if card is None:
            for s, b in branches:
                q = s.question(b)
                if q:
                    card = (s, b, q)
                    break
    return options, card


def model_options(card):
    search, plan, question = card
    prompt = ('Help prove the local Verus goal. Propose up to three useful intermediate relations. '
              'Choose an operator from operators and zero-based indices into terms. '
              'For .method the left term is the receiver. For call:name both terms are arguments. '
              'Return only JSON {"relations":[[left_index,"==",right_index]]}.\n' + json.dumps(question))
    api = model_api()
    reply = api.call("gpt-6.1-sol", [{"role":"user", "content":prompt}], 600, "low", 150)
    record = dict(model=reply["returned_model"], status=reply["status"], usage=reply.get("usage"),
                  question=question, reply=reply["text"])
    if record["model"] != "gpt-6.1-sol" or record["status"] != "completed":
        return [], record
    try:
        obj = json.loads(reply["text"])
    except ValueError:
        obj = None
    proposals = obj.get("relations") if isinstance(obj, dict) else None
    options = []
    for proof in search.refine(plan, question, proposals):
        files = [s.file for s in proof.steps if s.file]
        options.append(dict(body="{\n"+search.scope.wrap(proof.render())+"\n}", files=sorted(set(files)),
                            calls=len(files), residuals=len(proof.leaves)))
    return options, record


def run(out, workers, use_sol, program_results=None):
    p.rep.environment()
    tasks = inventory("mathspec")
    meta = {t["id"]:t for t in tasks}
    original, _ = trial("mathspec", {}, meta)
    if not mathspec_passed(original):
        raise RuntimeError("Original crate preflight: "+str(original))
    with masked_project("mathspec") as masking:
        root = p.rep.SOURCE
        sources = {f.relative_to(root).as_posix(): f.read_bytes() for f in sorted((root/"src").rglob("*.rs"))}
        cat = Catalog.from_sources(sources)
        repo = Repository(cat)
        spaces = {}
        for t in tasks:
            decl = cat.target_by_pos[t["file"], t["line"], t["name"]]
            if p.arg(decl.node, "body").text.strip(b"{} \r\n\t"):
                raise ValueError("Expected masked body")
            shallow, _ = menus(repo, decl, 1)
            deep, card = menus(repo, decl, 4)
            spaces[t["id"]] = shallow, deep, card

    def verify(task):
        name = task["id"]
        shallow, deep, card = spaces[name]
        record = dict(id=name, file=task["file"], generated=[len(shallow),len(deep)],
                      question=card[2] if card else None, checks=[], winners=[])
        if program_results:
            previous = json.loads((program_results/"tasks"/(name+".json")).read_text(encoding="utf8"))
            if previous["id"] != name or previous["file"] != task["file"] or "model" in previous:
                raise ValueError("Expected a matching program-only task")
            record.update(checks=previous["checks"], winners=previous["winners"])
        seen = {c["body"] for c in record["checks"]}

        def attempt(stage, candidates, limit):
            checks = 0
            for candidate in candidates:
                body = candidate["body"]
                if body in seen:
                    continue
                if checks >= limit:
                    break
                checks += 1
                seen.add(body)
                result, _ = trial("mathspec", {name:body}, meta)
                passed = mathspec_passed(result)
                record["checks"].append(dict(stage=stage, **candidate, passed=passed, seconds=result["seconds"],
                                             exit=result["exit"], errors=[e["message"] for e in result["errors"][:2]]))
                if passed:
                    record["winners"].append(dict(body=body, origin=stage, files=candidate["files"]))
                    return True
            return False

        if not program_results and not attempt("empty", [dict(body="{}",files=[])], 1):
            if not attempt("one", shallow, 3):
                attempt("multi", deep, 3)
        if not record["winners"] and use_sol and card:
            options, record["model"] = model_options(card)
            attempt("sol", options, 3)
        p.rep.dump(out/"tasks"/(name+".json"),record)
        return record

    completed = {}
    if use_sol and program_results:
        # Establish service access on a real open obligation before issuing concurrent requests.
        for task in tasks:
            name = task["id"]
            prior = json.loads((program_results/"tasks"/(name+".json")).read_text(encoding="utf8"))
            if not prior["winners"] and spaces[name][2]:
                try:
                    completed[name] = verify(task)
                except (OSError, RuntimeError) as error:
                    p.rep.dump(out/"service.json", dict(task=name, model="gpt-6.1-sol", effort="low",
                               exception=type(error).__name__, question=spaces[name][2][2], completed=0))
                    raise
                break
    with ThreadPoolExecutor(max_workers=workers) as pool:
        remaining = (t for t in tasks if t["id"] not in completed)
        completed.update((r["id"], r) for r in pool.map(verify, remaining))
    rows = [completed[t["id"]] for t in tasks]
    joint = mathspec_joint(meta, rows)
    stages = {s:sum(item["origin"] == s for item in joint["selected"].values()) for s in ("empty","one","multi","sol")}
    cross = [k for k, choice in joint["selected"].items() if any(f != meta[k]["file"] for f in choice["files"])]
    summary = dict(original=original, masking=dict(masking), targets=len(rows), stages=stages,
                   candidates=sum(bool(a or b) for a,b,_ in spaces.values()),
                   local_questions=sum(bool(c) for _,_,c in spaces.values()), cross_file=cross,
                   individual=sum(bool(r["winners"]) for r in rows), joint=joint)
    p.rep.dump(out/"results.json",summary)
    print(stages, "joint", len(joint["selected"]), "cross-file", len(cross), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("--workers", type=int, default=4)
    cli.add_argument("--sol", action="store_true")
    cli.add_argument("--program-results", type=Path, help="Reuse completed program stages on this inventory")
    args = cli.parse_args()
    run(args.out, args.workers, args.sol, args.program_results)


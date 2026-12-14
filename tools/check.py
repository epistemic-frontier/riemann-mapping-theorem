"""Assemble, verify and audit the pinned set.mm extension.

Use Python 3.11+ and the ProofScaffold checkout in sources.json.
Nothing in the extension may declare a new constant, variable, axiom,
definition or floating hypothesis. Only normal RPN proofs are accepted.
"""
from __future__ import annotations

import argparse
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

import skfd.proof.session as session
import skfd.proof.slice as ps_slice
from skfd.proof import TheoremSlice
from skfd.proof.session import ProofSession
from skfd.verifier import axiom_audit, mmverify
from skfd.verifier.axiom_audit import iter_mm_tokens

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
BUILD = ROOT / "build"
EVIDENCE = ROOT / "evidence"
PIN = json.loads((ROOT / "sources.json").read_bytes())
TARGET = (ROOT / "docs/target.txt").read_text().strip()
CONTRACTS = json.loads((EVIDENCE / "contracts.json").read_bytes())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def assemble(base):
    require(sha(base) == PIN["set.mm"]["sha256"], "wrong upstream database")
    order = (PROOFS / "order").read_text().split()
    require(len(set(order)) == len(order), "duplicate module")
    require(set(order) == {p.stem for p in PROOFS.glob("*.mm")}, "module list mismatch")
    modules, blocks = {}, [base]
    for name in order:
        require(re.fullmatch(r"[a-z0-9_-]+", name), "invalid module name")
        data = (PROOFS / (name + ".mm")).read_bytes()
        tokens = list(iter_mm_tokens(data.decode()))
        require("?" not in tokens, f"hole in {name}")
        depth = 0
        for i, token in enumerate(tokens):
            if token.startswith("$"):
                require(token in {"${", "$}", "$d", "$e", "$p", "$.", "$="},
                        f"forbidden directive {token} in {name}")
            if token == "${":
                depth += 1
            if token == "$}":
                depth -= 1
                require(depth >= 0, name)
            if token in {"$d", "$e"}:
                require(depth > 0, f"unscoped hypothesis or restriction in {name}")
            if token == "$=":
                require(tokens[i+1] != "(", f"non-normal proof in {name}")
            if token == "$p":
                label = tokens[i-1]
                require(label.startswith("rm") and label not in modules, label)
                modules[label] = name
        require(depth == 0, f"unbalanced block in {name}")
        blocks.append(data)
    return b"\n".join(blocks), modules


def host_proofs():
    folder = EVIDENCE / "handoff"
    receipts = json.loads((folder / "receipts.json").read_bytes())
    targets = {"rmmob", "rmrate", "rmext", "rmscan", "rmblas", "rmhol"}
    require(len(receipts) == len(targets) == len({x["worker"] for x in receipts}),
            "one host author per assignment")
    require({x["target"] for x in receipts} == targets, "changed assignments")
    replies = {}
    for item in receipts:
        tag = item["target"]
        entry = folder / tag
        require((entry / "worker.id").read_text().strip() == item["worker"], tag)
        for key in ("request", "response"):
            data = (entry / f"{key}.json").read_bytes()
            require(sha(data) == item[key], f"{tag}: changed {key}")
            obj = json.loads(data)
            require(obj["target"] == tag and obj["base"] == PIN["set.mm"]["sha256"], tag)
            if key == "response":
                replies[tag] = obj
    return replies


def verify_artifact(artifact, exe, labels):
    for mod in (ps_slice, session, mmverify, axiom_audit):
        f = Path(mod.__file__)
        require(sha(f.read_bytes()) == PIN["proof-scaffold"]["files"][f.name],
                f"unexpected ProofScaffold file {f.name}")
    verified = subprocess.run([sys.executable, mmverify.__file__, artifact.name],
                              cwd=BUILD, capture_output=True, text=True)
    (BUILD / "mmverify.log").write_text(verified.stdout + verified.stderr)
    require(verified.returncode == 0, verified.stderr[-1800:])
    checked = [line[10:] for line in verified.stderr.splitlines() if line.startswith("verifying ")]
    require(checked[-len(labels):] == list(labels), "mmverify did not reach all new labels")
    require(len(checked) == PIN["set.mm"]["proofs"] + len(labels), "unexpected proof count")
    reference_check(artifact, exe, PIN["set.mm"], len(labels), "metamath.log")
    return len(checked)


def reference_check(artifact, exe, pin, added, log):
    cmd = [str(exe.resolve()), "set scroll continuous", "read " + artifact.name,
           "verify proof *", "exit"]
    ref = subprocess.run(cmd, cwd=BUILD, text=True, capture_output=True)
    report = ref.stdout + ref.stderr
    (BUILD / log).write_text(report)
    require(ref.returncode == 0 and "All proofs in the database were verified" in report
            and "No errors were found" in report and "?" not in report, report[-1800:])
    require(f'{pin["axioms"]} are $a and {pin["proofs"] + added} are $p.' in report,
            f"{log}: unexpected proof or axiom count")


def attempt(env, steps):
    empty = replace(env, proof=())
    job = ProofSession(empty).start_attempt(expected_contract_digest=env.anchors.contract_digest)
    job.replace_steps(0, 0, tuple(steps), revision=0)
    return job.check()


def inspect(data, labels, replies):
    # The pinned implementation of TheoremSlice.from_verified scans one target
    # at a time. Batch the very same scan once for a 52 MB compressed prefix.
    # Only new targets have normal RPN. The independent full checks run first.
    digest = sha(data)
    entries, rejected, reviewed = {}, {}, {}
    for env in TheoremSlice._scan(data, set(labels), digest, None, {}, None):
        label = env.target
        result = attempt(env, env.proof)
        require(result.status == "accepted_locally", f"{label}: {result.diagnostic}")
        if label in replies:
            item = replies[label]
            require(item["statement"] == list(env.conclusion) and item["proof"] == list(env.proof),
                    f"{label}: submitted proof differs from assembled proof")
            bad = attempt(env, env.proof[:-1])
            require(bad.status == "rejected", f"{label}: accepted truncated proof")
            rejected[label] = bad.diagnostic.code
        essentials = [h.label for h in env.hypotheses.values() if h.kind == "$e"]
        entries[label] = {
            "module": labels[label], "contract_sha256": env.anchors.contract_digest,
            "essential": essentials, "steps": result.checked_steps,
            "needs": sorted(set(env.imports).intersection(labels)),
        }
        if label in CONTRACTS:
            frame = ps_slice.Contract.from_active(tuple(env.hypotheses.values()), env.conclusion,
                                                  env.variables, env.disjoint)
            check = {
                "statement": " ".join(env.conclusion),
                "assumptions": [" ".join(h.formula) for h in frame.hypotheses if h.kind == "$e"],
                "disjoint": [" ".join(pair) for pair in sorted(frame.disjoint)],
            }
            require(check == CONTRACTS[label], f"{label}: changed reviewed interface")
            reviewed[label] = check
        if label == "rmgoalform":
            require(not essentials and env.conclusion[0] == "wff", "formation judgement only")
            require(("|-", *env.conclusion[1:]) == tuple(TARGET.split()), "target differs")
        if label == "rmfinal":
            require(not essentials and env.conclusion == tuple(TARGET.split()),
                    "the final assertion must have the exact target and no essential hypotheses")
            require(set(reviewed[label]["disjoint"]) == {"A f", "A z", "f z"},
                    "changed endpoint variable conditions")
            bad = attempt(env, env.proof[:-1])
            require(bad.status == "rejected", "accepted a truncated final proof")
            rejected[label] = bad.diagnostic.code
    require("rmfinal" in reviewed and "rmorigin8" in reviewed, "missing endpoint")
    require(not reviewed["rmorigin8"]["assumptions"] and
            [reviewed["rmorigin8"]["statement"]] == reviewed["rmfromdisk"]["assumptions"],
            "origin estimate failed to discharge the analytic premise")
    require(list(entries) == list(labels) and rejected.keys() == (replies.keys() | {"rmfinal"}), "incomplete replay")
    require(reviewed.keys() == CONTRACTS.keys() and "rmgoalform" in entries, "missing checkpoint")
    return entries, rejected


def reachable(root, edges):
    used = {root}
    for label in reversed(edges):
        if label in used:
            used.update(edges[label])
    return used


def audit(base, data, entries):
    """Read compressed upstream calls too. Canonical frames include $e, $f and $d."""
    edges = {}
    upstream = axiom_audit._frames(base.decode(), policy=False)
    joined = axiom_audit._frames(data.decode(), policy=False, export_labels=CONTRACTS, edges=edges)
    require(upstream.axioms == joined.axioms, "axiom or definition changed")
    require(len(joined.axioms) == PIN["set.mm"]["axioms"], "wrong axiom count")
    for label, entry in entries.items():
        require(edges[label] & entries.keys() == set(entry["needs"]), f"{label}: calls differ")
    reports = {}
    for label, check in CONTRACTS.items():
        frame = joined.exports[label]
        require(sum(kind == "$e" for kind, _ in frame.hypotheses) == len(check["assumptions"]),
                f"{label}: essential hypothesis count")
        used = reachable(label, edges)
        reports[label] = {
            "essential_count": len(check["assumptions"]),
            "project_proofs_including_self": len(used & entries.keys()),
            "axiom_and_definition_count": len(used & joined.axioms.keys()),
            "ax_labels": sorted(k for k in used & joined.axioms.keys() if k.startswith("ax-")),
        }
    closure = reachable("rmfinal", edges)
    require({"rmorigin8", "rmdiskbound", "rmgoursat", "rmembed", "rmblfactor",
             "rmradind", "rmexsqcov", "rmvanish"}.issubset(closure), "unexpected proof route")
    require(not closure.intersection({"rmgoalform", "rmscstop"}), "unexpected auxiliary dependency")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--metamath", type=Path, required=True)
    parser.add_argument("--record", action="store_true",
                        help="write a new review candidate instead of comparing to the lock")
    args = parser.parse_args()
    BUILD.mkdir(exist_ok=True)
    base = args.base.read_bytes()
    data, labels = assemble(base)
    path = BUILD / "riemann.mm"
    path.write_bytes(data)
    replies = host_proofs()
    print(f"Checking the full database with {len(labels)} new proofs", flush=True)
    total = verify_artifact(path, args.metamath, labels)
    require(path.read_bytes() == data == assemble(args.base.read_bytes())[0],
            "cold rebuild differs")
    print("Replaying the added proofs with ProofSession", flush=True)
    entries, controls = inspect(data, labels, replies)
    print("Comparing all axiom frames and tracing checkpoint dependencies", flush=True)
    reports = audit(base, data, entries)
    stats = {"artifact_sha256": sha(data), "bytes": len(data), "proofs": total,
             "added": len(entries), "added_axioms": 0,
             "rpn_steps": sum(e["steps"] for e in entries.values()),
             "mmverify": "pass", "metamath_exe": "pass", "proof_session": "pass",
             "rejected_truncations": controls,
             "goal": TARGET, "goal_status": "proved", "endpoint": "rmfinal", "formation_only": "rmgoalform",
             "unchanged_axiom_frames": PIN["set.mm"]["axioms"],
             "checkpoints": reports, "theorems": entries}
    result = json.dumps(stats, indent=2, sort_keys=True) + "\n"
    (BUILD / "report.json").write_text(result)
    expected = EVIDENCE / "report.json"
    if args.record:
        expected.write_text(result)
    else:
        require(result == expected.read_text(), "report differs from the reviewed record")
    print(json.dumps({k: v for k, v in stats.items() if k not in {"checkpoints", "theorems"}}, indent=2))


if __name__ == "__main__":
    main()

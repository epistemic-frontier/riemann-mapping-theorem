"""Re-verify exactly the local proof statements reachable from rmfinal.

This path computes dependencies directly from uncompressed RPN. It checks
them against the independent frame audit, splits shared hypothesis blocks,
renames local hypotheses, and topologically sorts the resulting proof.
"""
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import json
from textwrap import wrap

from check import (BUILD, EVIDENCE, PIN, PROOFS, TARGET, assemble,
                   iter_mm_tokens, reference_check, require, sha)


def unpack():
    by_label, proof, body = {}, {}, {}
    for name in (PROOFS / "order").read_text().split():
        tokens = list(iter_mm_tokens((PROOFS / (name + ".mm")).read_text()))
        context, stack = [], []
        for i, word in enumerate(tokens):
            if word == "${":
                stack.append(len(context))
            elif word == "$}":
                del context[stack.pop():]
            elif word in ("$d", "$e"):
                end = tokens.index("$.", i)
                context.append(tokens[i - (word == "$e"):end+1])
            elif word == "$p":
                label = tokens[i-1]
                require(label not in by_label, "duplicate " + label)
                by_label[label] = name
                start = tokens.index("$=", i)
                end = tokens.index("$.", start)
                proof[label] = tokens[start+1:end]
                if label == "rmfinal":
                    require(tokens[i+1:start] == TARGET.split(), "changed final theorem")
                    require(not any("$e" in h for h in context), "open premise")
                fresh = {h[0]: label + ".hyp" + str(n)
                         for n, h in enumerate(context) if "$e" in h}
                lines = ["${"]
                for group in [*context, tokens[i-1:end+1]]:
                    line = " ".join(fresh.get(v, v) for v in group)
                    lines.extend(wrap(line, 78, initial_indent="  ", subsequent_indent="    ",
                                      break_long_words=False, break_on_hyphens=False))
                lines.append("$}")
                body[label] = "\n".join(lines)
        require(not stack and not context, "unbalanced proof file")
    deps = {k: set(v).intersection(by_label) for k, v in proof.items()}
    return by_label, deps, body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--metamath", type=Path, required=True)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    BUILD.mkdir(exist_ok=True)
    base = args.base.read_bytes()
    data, labels = assemble(base)
    report = json.loads((EVIDENCE / "report.json").read_text())
    require(sha(data) == report["artifact_sha256"], "run the main replay first")
    modules, deps, body = unpack()
    require(labels == modules, "inconsistent label inventory")
    for name, edges in deps.items():
        require(sorted(edges) == report["theorems"][name]["needs"], "edge mismatch " + name)
    need, todo = set(), ["rmfinal"]
    while todo:
        item = todo.pop()
        if item not in need:
            need.add(item)
            todo.extend(deps[item] - need)
    size = report["checkpoints"]["rmfinal"]["project_proofs_including_self"]
    require(len(need) == size, "different dependency count")
    order = list(TopologicalSorter({k: sorted(deps[k]) for k in sorted(need)}).static_order())
    header = "$(\n  Mathbox for the Riemann mapping project\n  Extracted proof of rmfinal.\n$)\n"
    extension = (header + "\n".join(body[k] for k in order) + "\n").encode()
    (BUILD / "required.mm").write_bytes(extension)
    combined = BUILD / "core.mm"
    combined.write_bytes(base + b"\n" + extension)
    reference_check(combined, args.metamath, PIN["set.mm"], size, "core.log")
    stats = {
        "target": "rmfinal", "project_statements_including_endpoint": size,
        "source_modules": len(set(modules[k] for k in need)),
        "omitted": len(modules) - size, "extension_sha256": sha(extension),
        "combined_sha256": sha(combined.read_bytes()),
        "proofs_including_upstream": size + PIN["set.mm"]["proofs"],
        "metamath_exe": "pass", "order": order,
    }
    output = json.dumps(stats, sort_keys=True, indent=2) + "\n"
    path = EVIDENCE / "core.json"
    if args.record:
        path.write_text(output)
    else:
        require(path.read_text() == output, "core record differs")
    print(f"Verified {size} reachable project statements from {stats['source_modules']} modules.")


if __name__ == "__main__":
    main()

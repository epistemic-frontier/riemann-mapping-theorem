"""Compare a straight concatenation and the linked package using two skfd indexes."""

from __future__ import annotations

import argparse
import json
import sqlite3
from collections import deque
from itertools import zip_longest
from pathlib import Path


def compare(before: Path, after: Path) -> None:
    def connect(path: Path) -> sqlite3.Connection:
        return sqlite3.connect(
            path.resolve().as_uri() + "?mode=ro&immutable=1", uri=True
        )

    old, new = connect(before), connect(after)
    frames = "SELECT sid,label,kind,statement,hypotheses,dv FROM node ORDER BY sid"
    count = 0
    for a, b in zip_longest(old.execute(frames), new.execute(frames)):
        if a != b:
            raise ValueError(f"Frame changed at {a and a[:2]} -> {b and b[:2]}")
        count += 1
    counts = dict(new.execute("SELECT kind,count(*) FROM node GROUP BY kind"))
    # These are the pinned units in link order. Check every frame above
    # before using the source boundaries to classify the endpoint's imports.
    upstream_axioms, upstream_proofs = 3090, 48618
    geometry_proofs, mapping_proofs = 400, 1311
    foundation_end = upstream_axioms + upstream_proofs
    geometry_end = foundation_end + geometry_proofs
    if counts != {
        "axiom": upstream_axioms,
        "theorem": upstream_proofs + geometry_proofs + mapping_proofs,
    }:
        raise ValueError(counts)
    ids = dict(new.execute("SELECT label,sid FROM node"))
    labels = {v: k for k, v in ids.items()}
    if any(
        not label.startswith("pp" if sid <= geometry_end else "rm")
        for sid, label in labels.items()
        if sid > foundation_end
    ):
        raise ValueError("Unexpected project order")
    changed = {"rmrtnormal", "rmmbembed", "rmmbembbh", "rmext"}

    def edges(db: sqlite3.Connection) -> set[tuple[str, str]]:
        return {
            (labels[s], labels[d])
            for s, d in db.execute(
                "SELECT src,dst FROM dependency WHERE src>?", (foundation_end,)
            )
        }

    prev, curr = edges(old), edges(new)
    added, removed = curr - prev, prev - curr
    if added != {(x, "ppf1fd") for x in changed} or any(
        s not in changed or t not in {"wf1", "wf", "f1f", "syl"} for s, t in removed
    ):
        raise ValueError(
            f"Unexpected dependency differences: {sorted(added)[:8]} {sorted(removed)[:8]}"
        )
    for a, b in zip_longest(
        *[
            db.execute(
                "SELECT src,dst FROM dependency WHERE src<=? ORDER BY src,dst",
                (foundation_end,),
            )
            for db in (old, new)
        ]
    ):
        if a != b:
            raise ValueError(f"Changed upstream dependency {a} -> {b}")
    adj: dict[str, list[str]] = {}
    for node, dep in sorted(curr):
        adj.setdefault(node, []).append(dep)
    todo = deque([["rmfinal"]])
    routes: dict[str, list[str]] = {}
    while todo:
        path = todo.popleft()
        node = path[-1]
        if node in routes:
            continue
        routes[node] = path
        for child in adj.get(node, []):
            todo.append([*path, child])
    if not (changed | {"ppf1fd"}) <= routes.keys() or "ppindep" in routes:
        raise ValueError("Unexpected dependencies of rmfinal")
    if {n for n in routes if foundation_end < ids[n] <= geometry_end} != {"ppf1fd"}:
        raise ValueError("Unexpected geometry import")
    print(
        json.dumps(
            {
                "frames_compared": count,
                **counts,
                "added_edges": sorted(added),
                "removed_edges": sorted(removed),
                "rmfinal_to_ppf1fd": routes["ppf1fd"],
                "parallel_imports_in_rmfinal": ["ppf1fd"],
                "upstream_edges": "unchanged",
            },
            indent=2,
        )
    )
    old.close()
    new.close()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original", type=Path)
    cli.add_argument("linked", type=Path)
    args = cli.parse_args()
    compare(args.original, args.linked)

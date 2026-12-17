"""Check or regenerate the package entry without modifying the audited proofs."""

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"


def files() -> dict[Path, str]:
    order = (PROOFS / "order").read_text().split()
    if len(set(order)) != len(order) or set(order) != {
        p.stem for p in PROOFS.glob("*.mm")
    }:
        raise ValueError("proofs/order must list every source exactly once")
    header = "$( Generated from proofs/order by tools/package.py. $)\n"
    # Each old block takes 15 RPN steps. Each new block takes six.
    # Only replace the exact derivation, including its hypothesis label.
    rewrites = {
        "normalize": ("cA cc cH", "rmrtnormal.2", 1),
        "rmmbembed": ("cA cc cH", "rmmbemb.2", 2),
        "extremal": ("cA cB cF", "rmext.inj", 1),
    }
    result = {}
    for name, (terms, hyp, count) in rewrites.items():
        data = (PROOFS / f"{name}.mm").read_text()
        before = f"wph {terms} wf1 {terms} wf {hyp} {terms} f1f syl"
        after = f"wph {terms} {hyp} ppf1fd"
        pattern = r"(?<!\S)" + r"\s+".join(map(re.escape, before.split())) + r"(?!\S)"
        new, hits = re.subn(pattern, after, data)
        if hits != count or re.sub(r"\s+", " ", new.replace(after, before)) != re.sub(
            r"\s+", " ", data
        ):
            raise ValueError(f"Review the injection deduction in {name}")
        result[ROOT / "linked" / f"{name}.mm"] = (
            "$( Package variant. Uses ~ ppf1fd from parallel-postulate. $)\n" + new
        )
    parts = [
        f"$[ {'linked' if name in rewrites else 'proofs'}/{name}.mm $]\n"
        for name in order
    ]
    result[ROOT / "package.mm"] = header + "".join(parts)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, text in files().items():
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(text.encode())
        elif not path.is_file() or path.read_bytes() != text.encode():
            raise SystemExit(
                f"Stale {path.name}. Review changes and run tools/package.py --write"
            )

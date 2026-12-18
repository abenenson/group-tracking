"""Check the verification index, library coverage and one-way dependency boundary."""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)


def check():
    families = sorted((ROOT / "Verify").glob("*.lean"))
    index = IMPORT.findall((ROOT / "Verify.lean").read_text())
    if Counter(index) != Counter("Verify." + p.stem for p in families):
        sys.exit("Verify.lean must import every verification file exactly once")

    libraries = {"GroupTracking"}
    reached = set()
    todo = ["GroupTracking"]
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        reached.add(name)
        path = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        for module in IMPORT.findall(path.read_text()):
            root = module.split(".")[0]
            if (name.startswith("GroupTracking.Contraction.") and root == "GroupTracking"
                    and not module.startswith("GroupTracking.Contraction.")):
                sys.exit(f"Reverse import in {path}: {module}")
            if root in libraries:
                todo.append(module)
            elif root not in {"Mathlib", "Std", "Init"}:
                sys.exit(f"Unexpected library import {module} in {name}")

    # Every bundled source must be needed by the library or its verification index.
    expected = reached | {"Verify"} | set(index)
    sources = list(ROOT.glob("*.lean"))
    for directory in ROOT.iterdir():
        if directory.is_dir() and not directory.name.startswith("."):
            sources.extend(directory.rglob("*.lean"))
    for path in sources:
        rel = path.relative_to(ROOT)
        if ".".join(rel.with_suffix("").parts) not in expected:
            sys.exit(f"Unreachable Lean source: {rel}")
    print(f"Index OK: {len(reached)} modules and {len(families)} verification files.")


if __name__ == "__main__":
    check()

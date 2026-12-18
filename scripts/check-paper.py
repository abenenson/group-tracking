#!/usr/bin/env python3
"""After lake build, resolve the paper's declaration index in Lean.

Each \\scope{Namespace} starts a group of \\decl{name} citations. Require
fully qualified matches, including for declarations in imported libraries.
"""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
names = set()
for path in sorted((root / "paper").rglob("*.tex")):
    scope = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = re.split(r"(?<!\\)%", line)[0]
        if line.startswith(r"\newcommand"):
            continue
        for match in re.finditer(r"\\(scope|decl)\b", line):
            arg = re.match(r"\{([A-Za-z]\w*(?:\.[A-Za-z]\w*)*)\}", line[match.end():])
            if not arg:
                sys.exit(f"{path.name}:{number} malformed citation")
            if match[1] == "scope":
                scope = arg[1]
            elif scope:
                names.add(f"{scope}.{arg[1]}")
            else:
                sys.exit(f"{path.name}:{number} missing namespace")
if not names:
    sys.exit("Empty declaration index")

source = "import GroupTracking\n" + "".join(
    f"#print axioms {name}\n" for name in sorted(names)
)
run = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
    cwd=root, input=source, text=True, stdout=subprocess.PIPE,
)
reports = re.findall(r"^'([\w.]+)' (?:depends on axioms|does not depend on any axioms)",
                     run.stdout, re.M)
if run.returncode or set(reports) != names:
    print(run.stdout, file=sys.stderr)
    sys.exit(f"Unconfirmed declarations: {sorted(names - set(reports))}")
print(f"Lean confirmed {len(names)} distinct declarations cited in the paper.")

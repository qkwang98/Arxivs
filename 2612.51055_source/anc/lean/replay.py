"""Rebuild in a temporary directory with Lean 4.19.0 and audit every report."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parent
exe = os.environ.get("LEAN", "lean")
modules = [
    ("GapChecks_v13", 9), ("HitchinChecks_v13", 42), ("CountChecks_v13", 9),
    ("CountDepth", 22), ("PaperFormulas", 5), ("WordCounts", 16)
]
allowed = {"propext", "Classical.choice", "Quot.sound"}

def call(*args):
    p = subprocess.run([exe, *args], cwd=base, env=env, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout

with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    version = call("--version").strip()
    print(version)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    total = 0
    for mod, expected in modules:
        file = base / (mod + ".lean")
        print("\n" + file.name, sha256(file.read_bytes()).hexdigest())
        names = re.findall(r"^theorem (\w+)", file.read_text(encoding="utf-8"), re.M)
        output = call("-DwarningAsError=true", "-o", str(Path(tmp)/(mod + ".olean")), file.name)
        print(output, end="")
        matches = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", output, re.M)
        if sorted(x.split('.')[-1] for x,_ in matches) != sorted(names) or len(matches) != expected:
            raise SystemExit("Missing or unexpected declaration report")
        for title, deps in matches:
            if deps and not set(deps.split(", ")) <= allowed:
                raise SystemExit("Unexpected dependencies for " + title)
        total += len(names)
        print("PASS", len(names), "declarations")
    print("\nPASS", total, "declarations including auxiliary results (60 from v14, 27 from the review response, 16 on finite words).")

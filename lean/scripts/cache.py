#!/usr/bin/env python3
"""Download the Mathlib imports of this project and its pinned PFR dependency."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:(?:private|public) )?import (?:all )?([\w.]+)", re.M)


def mathlib_imports():
    pending = list(ROOT.glob("EffectiveBGT/*.lean"))
    seen, modules = set(), set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for name in IMPORT.findall(path.read_text()):
            dep = name.partition(".")[0]
            if dep == "Mathlib":
                modules.add(name)
            if dep in ("PFR", "AddCombi"):
                pending.append(ROOT / ".lake/packages" / dep / (name.replace(".", "/") + ".lean"))
    return sorted(modules)


if __name__ == "__main__":
    # Materialize the manifest packages before traversing their source trees.
    subprocess.run(["lake", "env", "true"], cwd=ROOT, check=True)
    subprocess.run(["lake", "exe", "cache", "get", *mathlib_imports()], cwd=ROOT, check=True)

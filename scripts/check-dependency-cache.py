#!/usr/bin/env python3
"""Restore imported Mathlib/Tau Ceti artifacts, failing instead of compiling them."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
imports = set()
for source in (ROOT / "ExoticS4").rglob("*.lean"):
    for match in re.finditer(r"^(?:(?:public|private|meta) )*import (.*)$",
                             source.read_text(), re.MULTILINE):
        for name in match[1].split("--", 1)[0].split():
            if name.split(".", 1)[0] in {"Mathlib", "TauCeti"}:
                imports.add(name)
if imports:
    raise SystemExit(subprocess.call(
        ["lake", "--no-build", "build", *("+" + name for name in sorted(imports))],
        cwd=ROOT,
    ))

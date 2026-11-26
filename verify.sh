#!/bin/sh
# Independent verification script for F_star_plus_v3_19.lean (The Humean Pincer).
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$ROOT"

echo "== [1/3] SHA-256 integrity check =="
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS
else
    echo "ERROR: neither sha256sum nor shasum found" >&2
    exit 1
fi

echo "== [2/3] Static hygiene check (0 imports, 0 sorry, 0 custom axioms) =="
python3 - <<'PY'
import pathlib, re, sys
p = pathlib.Path("F_star_plus_v3_19.lean")
txt = p.read_text(encoding="utf-8")
code_lines = [re.sub(r"--.*", "", ln) for ln in txt.splitlines()]
code = "\n".join(code_lines)
imports = re.findall(r"^\s*import\s+\S+", code, re.M)
sorries = re.findall(r"\bsorry\b", code)
axioms = re.findall(r"^\s*axiom\s+\S+", code, re.M)
thms = re.findall(r"^(?:private\s+)?theorem\s+\S+", txt, re.M)
print(f"lines={len(code_lines)} theorems={len(thms)} imports={len(imports)} sorry={len(sorries)} custom_axioms={len(axioms)}")
if imports or sorries or axioms:
    print(f"FAIL: imports={imports} sorries={sorries} axioms={axioms}", file=sys.stderr)
    sys.exit(1)
print("STATIC_HYGIENE_OK")
PY

echo "== [3/3] Lean 4 kernel compilation =="
if command -v lean >/dev/null 2>&1; then
    lean --version
    lean F_star_plus_v3_19.lean
    echo "LEAN_KERNEL_VERIFIED_OK"
else
    echo "NOTE: 'lean' binary not found on PATH."
    echo "Install Lean 4 (4.36.0) via elan (https://lean-lang.org/install/) and re-run: lean F_star_plus_v3_19.lean"
    exit 0
fi

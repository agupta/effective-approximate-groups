#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test -f Proof.lean || { echo "Blocked. Proof.lean proving BGT.theorem210 is missing." >&2; exit 1; }
lake build
audit=$(mktemp --suffix=.lean)
trap 'unlink "$audit"' EXIT
cat Proof.lean > "$audit"
cat >> "$audit" <<'LEAN'

theorem releaseCertificate : BGT.Theorem210 := BGT.theorem210
#print axioms releaseCertificate
open Lean in
run_cmd do
  for ax in ← collectAxioms `releaseCertificate do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Forbidden proof dependency {ax}"
LEAN
lake env lean -DwarningAsError=true "$audit"

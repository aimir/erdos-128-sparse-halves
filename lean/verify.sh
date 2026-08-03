#!/bin/zsh
# Build the package and print the axiom audit.
set -euo pipefail
cd "${0:A:h}"
lake exe cache get
lake build
echo "--- axiom audit (each line must be [propext, Classical.choice, Quot.sound])"
lake env lean AxiomAudit.lean

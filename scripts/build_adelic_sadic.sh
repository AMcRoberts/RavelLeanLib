#!/usr/bin/env bash
# Ravel Project, various models
set -euo pipefail
cd "$(dirname "$0")/.."
lake build +Foundations.Substitutions.AdelicSadic
lake env lean -DautoImplicit=false scripts/AdelicSadicAxioms.lean

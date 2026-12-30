#!/usr/bin/env bash
# Ravel Project, various models
# Build the checked face engine, typed root data and CLI. The theorem-level
# Wilson connection is verified by the separate FaceOracleAudit target.
set -euo pipefail
cd "$(dirname "$0")/.."
out=.lake/build/face-oracle
ir=.lake/build/ir
mkdir -p "$out" .lake/build/bin
lake build Foundations.Substitutions.Evolution.FaceOracle \
  Foundations.Substitutions.Evolution.FaceOracleProof \
  Foundations.Substitutions.Evolution.FaceTate \
  Foundations.Substitutions.Evolution.FaceTrace \
  Foundations.Substitutions.Evolution.FacePulse \
  Implementation.Substitutions.LinearOracle \
  Implementation.Substitutions.ReceiverOracle \
  Implementation.Substitutions.FaceOracleMain
lake env leanc -O3 -o "$out/face-oracle" \
  "$ir/Foundations/Substitutions/Evolution/FaceOracle.c" \
  "$ir/Foundations/Substitutions/Evolution/FaceTate.c" \
  "$ir/Foundations/Substitutions/Evolution/FaceTrace.c" \
  "$ir/Foundations/Substitutions/Evolution/FacePulse.c" \
  "$ir/Foundations/Substitutions/Evolution/FaceOracleProof.c" \
  "$ir/Implementation/Substitutions/LinearOracle.c" \
  "$ir/Implementation/Substitutions/ReceiverOracle.c" \
  "$ir/Implementation/Substitutions/FaceOracleMain.c"
mv "$out/face-oracle" .lake/build/bin/face-oracle
echo .lake/build/bin/face-oracle

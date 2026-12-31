#!/usr/bin/env bash
# Ravel Project, various models
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLnModularity \
  Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceUnconditionalModularity \
  Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceReadingAudit
lake env lean -DautoImplicit=false scripts/LanglandsAxioms.lean

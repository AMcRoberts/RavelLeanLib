# Legacy Adelic / PARI Backend Removed

The legacy `adelic` JSON mode and its PARI/GP C extension (`places.c`, `places.gp`, `scalar.gp`, `embed.awk`, `scripts/face_places.sh`, `AdelicSadic` / `nfinit` / `nfeltsign` Perron root isolation) have been removed cleanly.

All Face Oracle functionality is now implemented directly in pure Lean 4 via the `"linear"` JSON schema grounded in **Finite Survival**, **Wilson Equivalence**, and exact `ℤ`/`ℚ` linear algebra:

- Executable overview and build instructions: [Face Oracle](FaceOracle.md)
- Linear request/response specification: [Linear Face Oracle Schema](ScalarFaceOracle.md)
- Lean kernel theorems and dependency audit: [OracleRealization](../Implementation/Substitutions/OracleRealization.lean), [FiniteSurvivalSlots](../Foundations/Substitutions/Evolution/FiniteSurvivalSlots.lean), [WilsonEquivalence](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/WilsonEquivalence.lean), [FaceOracleAudit](../Foundations/Substitutions/Evolution/FaceOracleAudit.lean)

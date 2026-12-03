import Mathlib

/-!
# A whole arithmetic copy in original memory forces the doubled dimension

The integer history lattice is used BEFORE reducing modulo a prime. No
injectivity of that lattice's reduction inside the ambient residue space
is presumed. Arithmetic coordinates are the actual letter-image lattice,
with a checked integral section, not an arbitrary power-basis gauge.

These are finite certificate consequences. No NC-to-certificate extraction
or conjecture is included among the theorem premises.
-/
namespace Foundations.Substitutions.Dynamics.OriginalModularCopy

open scoped Matrix

variable {n d r : ℕ}

/-- Whole ORIGINAL tile partitions strengthen the spectral first copy to
an integral split injection. This survives reduction at every prime. The
positive tile partitions themselves are retained source certificates; an
arbitrary spectral factor is not assumed to supply them. -/
theorem first_copy_split {k : ℕ}
    (D : Matrix (Fin k) (Fin d) ℤ) (tiles : Matrix (Fin k) (Fin n) ℤ)
    (W : Matrix (Fin d) (Fin n) ℤ) (sectionMap : Matrix (Fin n) (Fin d) ℤ)
    (tile_checked : D.transpose * tiles = W) (section_checked : W * sectionMap = 1) :
    (tiles * sectionMap).transpose * D = 1 := by
  have h : D.transpose * (tiles * sectionMap) = 1 := by
    rw [← Matrix.mul_assoc,tile_checked,section_checked]
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using ht

theorem copy_dimension_le {F : Type*} [Field F]
    (J : Matrix (Fin r) (Fin d) F) (left : Matrix (Fin d) (Fin r) F)
    (inverse : left * J = 1) : d ≤ r := by
  have hinj : Function.Injective J.mulVecLin := by
    have hleft : Function.LeftInverse left.mulVec J.mulVec := by
      intro v
      rw [Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec]
    exact hleft.injective
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Clearing a stationary section's denominator gives a modular
intertwiner in the ORIGINAL history coordinates. No search for matching
spectral factors is needed for this implication. -/
theorem denominator_residue_intertwines {F : Type*} [Field F]
    (C : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin d) (Fin d) ℤ)
    (E P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (stationary : C*P+q • E=P*B) (vanishes : (q : F)=0) :
    C.map (Int.castRingHom F)*P.map (Int.castRingHom F) =
      P.map (Int.castRingHom F)*B.map (Int.castRingHom F) := by
  ext a b
  have h := congrArg (fun X : Matrix (Fin r) (Fin d) ℤ => (X a b : F)) stationary
  simpa [Matrix.mul_apply,vanishes] using h

/-- The numerator is a genuine stationary ORIGINAL-source section.
Arithmetic normalization and history are kept separately throughout. -/
theorem stationary_section_numerator
    (M : Matrix (Fin n) (Fin n) ℤ)
    (Rmap : Matrix (Fin n) (Fin d) ℤ) (H : Matrix (Fin n) (Fin r) ℤ)
    (C : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin d) (Fin d) ℤ)
    (E P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (history : M*H=H*C) (coupling : M*Rmap=Rmap*B+H*E)
    (stationary : C*P+q • E=P*B) :
    M*(q • Rmap+H*P)=(q • Rmap+H*P)*B := by
  calc
    M*(q • Rmap+H*P) = q • (M*Rmap)+H*(C*P) := by
      rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,history,Matrix.mul_assoc]
    _ = q • (Rmap*B)+H*(C*P+q • E) := by
      rw [coupling,smul_add,Matrix.mul_add,Matrix.mul_smul]
      abel
    _ = (q • Rmap+H*P)*B := by
      rw [stationary,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]

theorem stationary_section_arithmetic
    (W : Matrix (Fin d) (Fin n) ℤ) (Rmap : Matrix (Fin n) (Fin d) ℤ)
    (H : Matrix (Fin n) (Fin r) ℤ) (P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (section_checked : W*Rmap=1) (zero : W*H=0) :
    W*(q • Rmap+H*P)=q • (1 : Matrix (Fin d) (Fin d) ℤ) := by
  rw [Matrix.mul_add,Matrix.mul_smul,section_checked,← Matrix.mul_assoc,zero,
    Matrix.zero_mul,add_zero]

/-- Changing the arithmetic section by actual INTEGER history memory
cannot change the stationary numerator. This is a history-preserving
change of coordinates, not a rational saturation. -/
theorem stationary_numerator_gauge_invariant
    (Rmap : Matrix (Fin n) (Fin d) ℤ) (H : Matrix (Fin n) (Fin r) ℤ)
    (P Z : Matrix (Fin r) (Fin d) ℤ) (q : ℤ) :
    q • (Rmap+H*Z)+H*(P-q • Z)=q • Rmap+H*P := by
  rw [smul_add,Matrix.mul_sub,Matrix.mul_smul]
  abel

theorem denominator_residue_gauge_invariant {F : Type*} [Field F]
    (P Z : Matrix (Fin r) (Fin d) ℤ) (q : ℤ) (vanishes : (q : F)=0) :
    (P-q • Z).map (Int.castRingHom F) = P.map (Int.castRingHom F) := by
  ext a b
  simp [vanishes]

/-- A whole-source reconstruction which differs by ACTUAL integer
history gives the SAME stationary numerator. Both charts retain the
history correction; it is not discarded by a rational projection. -/
theorem reconstructed_stationary_numerator {k : ℕ}
    (originalLift : Matrix (Fin n) (Fin k) ℤ)
    (tiles : Matrix (Fin k) (Fin n) ℤ)
    (Rmap : Matrix (Fin n) (Fin d) ℤ) (H : Matrix (Fin n) (Fin r) ℤ)
    (U : Matrix (Fin r) (Fin n) ℤ) (P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (chart : originalLift*tiles=1+H*U) :
    q • (originalLift*tiles*Rmap)+H*(P-q • (U*Rmap))=q • Rmap+H*P := by
  rw [chart,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]
  exact stationary_numerator_gauge_invariant Rmap H P (U*Rmap) q

/-- A rational arithmetic section and an independent original history
lattice give two DISJOINT original subspaces. Their dimensions add. -/
theorem arithmetic_plus_history_dimension
    (W : Matrix (Fin d) (Fin n) ℚ) (sectionMap : Matrix (Fin n) (Fin d) ℚ)
    (H : Matrix (Fin n) (Fin r) ℚ) (historyLeft : Matrix (Fin r) (Fin n) ℚ)
    (section_checked : W * sectionMap = 1) (zero : W * H = 0)
    (history_checked : historyLeft * H = 1) : d+r ≤ n := by
  let joint : ((Fin d → ℚ) × (Fin r → ℚ)) →ₗ[ℚ] (Fin n → ℚ) :=
    sectionMap.mulVecLin.comp (LinearMap.fst ℚ _ _) +
      H.mulVecLin.comp (LinearMap.snd ℚ _ _)
  have hinj : Function.Injective joint := by
    have hleft : Function.LeftInverse
        (fun x => (W.mulVec x,historyLeft.mulVec (x-sectionMap.mulVec (W.mulVec x)))) joint := by
      rintro ⟨u,v⟩
      change (W.mulVec (sectionMap.mulVec u+H.mulVec v),
        historyLeft.mulVec ((sectionMap.mulVec u+H.mulVec v)-
          sectionMap.mulVec (W.mulVec (sectionMap.mulVec u+H.mulVec v)))) = (u,v)
      simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,section_checked,zero,
        Matrix.one_mulVec,Matrix.zero_mulVec,add_zero,add_sub_cancel_left,history_checked]
    exact hleft.injective
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Whole-copy dimension is measured in the intrinsic history lattice,
so reduction at a bad prime never silently saturates that lattice. -/
theorem doubled_original_dimension {F : Type*} [Field F]
    (W : Matrix (Fin d) (Fin n) ℚ) (sectionMap : Matrix (Fin n) (Fin d) ℚ)
    (H : Matrix (Fin n) (Fin r) ℚ) (historyLeft : Matrix (Fin r) (Fin n) ℚ)
    (section_checked : W * sectionMap = 1) (zero : W * H = 0)
    (history_checked : historyLeft * H = 1)
    (J : Matrix (Fin r) (Fin d) F) (copyLeft : Matrix (Fin d) (Fin r) F)
    (copy_checked : copyLeft * J = 1) : 2*d ≤ n := by
  have hcopy := copy_dimension_le J copyLeft copy_checked
  have htotal := arithmetic_plus_history_dimension W sectionMap H historyLeft
    section_checked zero history_checked
  omega

end Foundations.Substitutions.Dynamics.OriginalModularCopy

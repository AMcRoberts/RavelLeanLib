import Foundations.Substitutions.Dynamics.RootArithmetic
import Foundations.Substitutions.Dynamics.SplitActive
import Foundations.Substitutions.Model.PisotMassGap

/-! # Split conclusions: the Layer 0 → Layer 4 DAG

Every statement is at its minimal generality with zero unit assumptions on `q(0)` (the `q(0)² = 1`
case is strictly a corner). `IsPisotPoly` enters only through the contraction lemmas
(`contracted_data`, `only_length`, `realized_finite_of_pisot`) and the no-trap theorems that use
them; `k = 1` enters only at its leaves (`split_outer_of_k_eq_one`, `loop_sums_of_k_eq_one`).
Elsewhere the Pisot hypothesis is replaced by its two consequences: `0 < β` (or `1 < β`) and
`GhostsDie σ ℓ` (length-free vectors die under `Mⁿ`).

* **Layer 0** (`RootArithmetic`): pure polynomial and matrix arithmetic, e.g.
  `nonunit_root_product_exclusion`, `perron_zpow_irrational`, `plucker_exponent_pin`,
  `general_root_gap` (`root_gap_pisot`, `root_gap_salem`), `full_matrix_algebra_two_by_two`,
  `full_matrix_algebra_of_rank_one`, `full_matrix_algebra_of_irreducible`, `isPisotPoly_pow_of_pisot`.
* **Layer 1**: `splitData_of_equations` (the three equations `P² = P`, `P M = M P`, `P Mⁿ = Mⁿ`
  plus `ker Mⁿ ⊆ ker P`; `three_equations_insufficient` shows the kernel condition is needed),
  `splitData_ker_eq`, `ghostsDie_of_irreducible` (every irreducible Perron factor, no Pisot),
  `SplitData.ell_inj_of_irreducible`, `SplitData.lap_gap_proj`,
  `SplitData.dual_no_gp_peaks_of_irreducible`; `adjugate_charmatrix_ne_zero_at`, `adj_row_eigen`,
  `norm_gap_on_factor` (an irreducible factor `q ∣ χ_M` carrying the simple root `β`; `q(0)` for
  `det M`, `ℓ E ≠ 0` for `E ≠ 0`; no Pisot, no `det ≠ 0`), `norm_gap_pisot` (trailing coefficient of
  `χ_M`).
* **Layer 2**: (2A) `ghost_cycle_pow`, `ghost_cycle_split` (every `k`); (2B)
  `carrying_capacity_lower_bound` (no split data), `SplitData.carrying_capacity_chain`,
  `coset_identity` (with the unified three-term linearization and confinement in `SplitMahler`);
  (2C) `stochastic_col_Pt`, `stochastic_contraction_Pt` (every `t`).
* **Layer 3**: `TrapFree`, `no_real_trap_of_det_ne_zero`, `no_real_trap_of_deg_one`,
  `no_real_trap_split_chain_lifted` (completely unit-free).
* **Layer 4**: `realized_finite_of_pisot`, `reaches_coincidence_of_trapFree`,
  `PisotMassGap.packetOfPisot`, `PisotMassGap.pisot_mass_gap_of_no_trap`, with
  `pisot_mass_gap_of_det_ne_zero` and `pisot_mass_gap_of_deg_one`.
-/


namespace PisotSpec.SplitSlow

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap Polynomial

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-! ## Layer 1 -/

section Layer1

theorem commute_aeval_int {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : A * B = B * A) (p : R[X]) : A * aeval B p = aeval B p * A := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, mul_add, add_mul, hp, hr]
  | monomial i c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ((Commute.pow_right (show Commute A B from h) i)).eq]

/-- **The kernel of `P` is the kernel of `Mⁿ`** for an idempotent commuting with `M`, fixing the
image of `Mⁿ` and vanishing on `ker Mⁿ`. -/
theorem splitData_ker_eq (P : Matrix (Fin n) (Fin n) ℤ) (comm : P * sigma.mat = sigma.mat * P)
    (fix : P * sigma.mat^n = sigma.mat^n) (ker : ∀ x, (sigma.mat^n) *ᵥ x = 0 → P *ᵥ x = 0)
    (x : Fin n → ℤ) : P *ᵥ x = 0 ↔ (sigma.mat^n) *ᵥ x = 0 := by
  refine ⟨fun h => ?_, ker x⟩
  have cn : P * sigma.mat^n = sigma.mat^n * P := (Commute.pow_right (show Commute P sigma.mat from comm) n).eq
  rw [← fix, cn, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- **Split data from its equations.** An integer idempotent `P` with `P M = M P`, `P Mⁿ = Mⁿ` and
`ker Mⁿ ⊆ ker P` is split data: for `χ = Xᵏ q`, `q(0) ≠ 0`, the gluing is killed, `q(M) P = 0`,
so `q(0)ⁿ P = Mⁿ W` with `W = (-q.divX(M))ⁿ P`. -/
theorem splitData_of_equations (P : Matrix (Fin n) (Fin n) ℤ) (idem : P * P = P)
    (comm : P * sigma.mat = sigma.mat * P) (fix : P * sigma.mat^n = sigma.mat^n)
    (ker : ∀ x, (sigma.mat^n) *ᵥ x = 0 → P *ᵥ x = 0) : ∃ D : SplitData sigma, D.P = P := by
  classical
  set M := sigma.mat with hM
  have cn : P * M^n = M^n * P := (Commute.pow_right (show Commute P M from comm) n).eq
  have ghost : M^n * (1 - P) = 0 := by rw [mul_sub, mul_one, ← cn, fix, sub_self]
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly
    M.charpoly_monic.ne_zero 0
  simp only [map_zero, sub_zero] at hpq hnd
  set k := M.charpoly.rootMultiplicity 0
  have hq0 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  have ch : aeval M (X^k * q) = 0 := by rw [← hpq]; exact Matrix.aeval_self_charpoly _
  have big : M^n * aeval M q = 0 := by
    have e : (X : ℤ[X])^n * q = X^(n-k) * (X^k * q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel kn]
    rw [← aeval_X_pow (R := ℤ), ← map_mul, e, map_mul, ch, mul_zero]
  have Pq : P * aeval M q = aeval M q * P := commute_aeval_int comm q
  have Y0 : aeval M q * P = 0 := by
    have PY : P * (aeval M q * P) = 0 := by
      refine mat_ext_mulVec fun x => ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
      apply ker
      rw [Matrix.mulVec_mulVec, ← mul_assoc, big, zero_mul, Matrix.zero_mulVec]
    rwa [← mul_assoc, Pq, mul_assoc, idem] at PY
  set c := q.coeff 0
  set R := q.divX
  have hq : q = C c + X * R := by rw [add_comm]; exact (X_mul_divX_add q).symm
  set T := M * aeval M (-R) with hT
  have cP : c • P = T * P := by
    have h : aeval M q * P = c • P + M * aeval M R * P := by
      rw [hq, map_add, map_mul, aeval_C, aeval_X, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
    rw [Y0] at h
    rw [hT, map_neg, mul_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left h.symm
  have pw (j : ℕ) : c^j • P = T^j * P := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_comm, mul_smul, ih, ← Matrix.mul_smul, cP, ← mul_assoc, ← pow_succ]
  have MR : Commute M (aeval M (-R)) := (aeval_mat_comm (-R)).symm
  refine ⟨⟨P, idem, ghost, c^n, aeval M (-R)^n * P, pow_ne_zero _ hq0, ?_, comm⟩, rfl⟩
  rw [pw n, hT, MR.mul_pow, mul_assoc]

/-- **The three equations alone do not give split data**: for a singular `M`, `P = 1` satisfies
`P² = P`, `P M = M P`, `P Mⁿ = Mⁿ`, but no split data has `P = 1` (it would make `Mⁿ` invertible
over `ℚ`). The kernel condition `ker Mⁿ ⊆ ker P` of `splitData_of_equations` is needed. -/
theorem three_equations_insufficient (det : sigma.mat.det = 0) :
    ((1 : Matrix (Fin n) (Fin n) ℤ) * 1 = 1 ∧ 1 * sigma.mat = sigma.mat * 1 ∧
      1 * sigma.mat^n = sigma.mat^n) ∧ ¬ ∃ D : SplitData sigma, D.P = 1 := by
  refine ⟨⟨mul_one 1, by rw [one_mul, mul_one], one_mul _⟩, ?_⟩
  rintro ⟨D, hD⟩
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [Matrix.det_isEmpty] at det
    exact one_ne_zero det
  have h := congrArg Matrix.det D.perron
  rw [hD, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Matrix.det_mul, Matrix.det_pow, det,
    zero_pow n0, zero_mul] at h
  exact D.N0 (pow_eq_zero_iff n0 |>.mp h)

/-- **Ghosts die for an irreducible Perron factor.** For `χ = Xᵏ q` with `q(0) ≠ 0` and `q`
irreducible over `ℚ` (no Pisot hypothesis) and any positive length vector, every length-free
integer vector is killed by `Mⁿ`: otherwise `y = Mⁿ D ≠ 0` is a cyclic vector of `ker q(M)`
(`krylov_spans`), so every `Mⁿ e_a = g(M) y` would have length `0`, while it has length
`βⁿ ℓ_a > 0`. -/
theorem ghostsDie_of_irreducible {k : ℕ} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X ^ k * q)
    (hq0 : q.coeff 0 ≠ 0) (hqirr : Irreducible (q.map (Int.castRingHom ℚ))) (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell) : GhostsDie sigma ell := by
  classical
  intro D hD
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  set MQ := sigma.mat.map (Int.castRingHom ℚ) with hMQ
  set Q := q.map (Int.castRingHom ℚ) with hQ
  let cast : (Fin n → ℤ) → (Fin n → ℚ) := fun E a => (E a : ℚ)
  have castMul (A : Matrix (Fin n) (Fin n) ℤ) (E : Fin n → ℤ) :
      cast (A *ᵥ E) = (A.map (Int.castRingHom ℚ)) *ᵥ cast E := by
    funext a
    simp [cast, Matrix.mulVec, dotProduct]
  have castPow (i : ℕ) : (sigma.mat^i).map (Int.castRingHom ℚ) = MQ^i := by
    rw [hMQ]
    exact (Int.castRingHom ℚ).mapMatrix.map_pow sigma.mat i
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have hCH : aeval MQ (X ^ k * Q) = 0 := by
    have : MQ.charpoly = X ^ k * Q := by
      rw [hMQ, Matrix.charpoly_map, hpq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    rw [← this]; exact Matrix.aeval_self_charpoly MQ
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  have hQn : aeval MQ Q * MQ ^ n = 0 := by
    have hpoly : Q * X ^ n = X ^ (n - k) * (X ^ k * Q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel kn, mul_comm]
    have hmat : aeval MQ Q * MQ ^ n =
        aeval MQ ((X : ℚ[X]) ^ (n - k)) * aeval MQ ((X : ℚ[X]) ^ k * Q) := by
      rw [← map_mul, ← hpoly, map_mul, map_pow, aeval_X]
    rw [hmat, hCH, mul_zero]
  let Φ : (Fin n → ℚ) → ℝ := fun x => ∑ a, ell a * (x a : ℝ)
  have Φcast (E : Fin n → ℤ) : Φ (cast E) = observedLength ell E := by
    simp [Φ, cast, observedLength]
  have Φadd (x y : Fin n → ℚ) : Φ (x + y) = Φ x + Φ y := by
    simp only [Φ, Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]
  have Φsmul (c : ℚ) (x : Fin n → ℚ) : Φ (c • x) = (c : ℝ) * Φ x := by
    simp only [Φ, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  set y := MQ^n *ᵥ cast D with hy
  have hy' : y = cast ((sigma.mat^n) *ᵥ D) := by rw [hy, castMul, castPow]
  have hy0 : y ≠ 0 := by
    intro h
    apply ha
    have := congrFun (hy'.symm.trans h) a
    simpa [cast] using this
  have hyQ : aeval MQ Q *ᵥ y = 0 := by rw [hy, Matrix.mulVec_mulVec, hQn, Matrix.zero_mulVec]
  set u := MQ^n *ᵥ cast (Pi.single a 1) with hu
  have hu' : u = cast ((sigma.mat^n) *ᵥ Pi.single a 1) := by rw [hu, castMul, castPow]
  have huQ : aeval MQ Q *ᵥ u = 0 := by rw [hu, Matrix.mulVec_mulVec, hQn, Matrix.zero_mulVec]
  obtain ⟨g, hg⟩ := krylov_spans sigma.mat hpq hq0 hqirr y hy0 hyQ u huQ
  have zero : Φ u = 0 := by
    rw [hg]
    clear hg
    induction g using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, Matrix.add_mulVec, Φadd, hp, hr, add_zero]
    | monomial i c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
        Φsmul, hy, Matrix.mulVec_mulVec, ← pow_add, ← castPow, ← castMul, Φcast, length_pow lengths, hD,
        mul_zero, mul_zero]
  rw [hu', Φcast, length_pow lengths, length_single] at zero
  exact (mul_pos (pow_pos hb n) (lengths.1 a)).ne' zero

/-- **`ℓ` is injective on `P`-fixed vectors for every irreducible Perron factor** (any degree, unit
or not, no Pisot hypothesis). -/
theorem SplitData.ell_inj_of_irreducible {k : ℕ} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X ^ k * q)
    (hq0 : q.coeff 0 ≠ 0) (hqirr : Irreducible (q.map (Int.castRingHom ℚ))) (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {v w : Fin n → ℤ}
    (hv : Dsp.P *ᵥ v = v) (hw : Dsp.P *ᵥ w = w)
    (e : observedLength ell v = observedLength ell w) : v = w :=
  Dsp.ell_inj_on_proj hb (ghostsDie_of_irreducible hpq hq0 hqirr hb lengths) lengths hv hw e

/-- **The projected lap gap.** Two cuts with gap words `U G`, `U G'` have
`Mᵏ P(E' - E) - P(E' - E) = P(ab G' - ab G)`, and equal Perron parts exactly when the gap counts
have equal Perron parts: no faithfulness, only dying ghosts. -/
theorem SplitData.lap_gap_proj (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {k : ℕ} (big : 1 < beta^k)
    {U G G' : List (Fin n)} {E E' : Fin n → ℤ}
    (h : (sigma.mat^k) *ᵥ E - E = ab U + ab G) (h' : (sigma.mat^k) *ᵥ E' - E' = ab U + ab G') :
    (sigma.mat^k) *ᵥ (Dsp.P *ᵥ (E' - E)) - Dsp.P *ᵥ (E' - E) = Dsp.P *ᵥ (ab G' - ab G) ∧
      (Dsp.P *ᵥ E' = Dsp.P *ᵥ E ↔ Dsp.P *ᵥ ab G' = Dsp.P *ᵥ ab G) := by
  have e : (sigma.mat^k) *ᵥ (E' - E) - (E' - E) = ab G' - ab G := by
    rw [Matrix.mulVec_sub]
    have : (sigma.mat^k) *ᵥ E' - (sigma.mat^k) *ᵥ E - (E' - E) =
        ((sigma.mat^k) *ᵥ E' - E') - ((sigma.mat^k) *ᵥ E - E) := by abel
    rw [this, h, h']; abel
  have ck : Dsp.P * sigma.mat^k = sigma.mat^k * Dsp.P := (Commute.pow_right Dsp.comm k).eq
  have eP : (sigma.mat^k) *ᵥ (Dsp.P *ᵥ (E' - E)) - Dsp.P *ᵥ (E' - E) = Dsp.P *ᵥ (ab G' - ab G) := by
    rw [← e]
    conv_rhs => rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ck, ← Matrix.mulVec_mulVec]
  refine ⟨eP, fun q => ?_, fun q => ?_⟩
  · rw [Matrix.mulVec_sub, q, sub_self, Matrix.mulVec_zero, sub_zero] at eP
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← eP]
  · rw [show Dsp.P *ᵥ (ab G' - ab G) = 0 by rw [Matrix.mulVec_sub, q, sub_self]] at eP
    set z := Dsp.P *ᵥ (E' - E) with hz
    have fz : Dsp.P *ᵥ z = z := by rw [hz, Matrix.mulVec_mulVec, Dsp.idem]
    have l := congrArg (observedLength ell) eP
    rw [length_sub, length_pow lengths, obs_zero] at l
    have lz : observedLength ell z = observedLength ell 0 := by
      rw [obs_zero]
      have : (beta^k - 1) * observedLength ell z = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have z0 := Dsp.ell_inj_on_proj hb nil lengths fz (by simp) lz
    rw [hz, Matrix.mulVec_sub] at z0
    exact (sub_eq_zero.mp z0)

/-- **The dual split has no ghost peaks, for every irreducible Perron factor** (no unit and no
`k = 1` hypothesis). -/
theorem SplitData.dual_no_gp_peaks_of_irreducible {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0)
    (hqirr : Irreducible (q.map (Int.castRingHom ℚ))) (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) (κ : Fin n → ℝ)
    (peak : ∀ x, observedLength κ (D.P *ᵥ x) = observedLength κ x) :
    (∀ G, (sigma.mat^n) *ᵥ G = 0 → observedLength κ G = 0) ∧
      ∀ z : Fin n → ℤ, (∀ x, observedLength κ ((sigma.mat^n) *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
        (D.N : ℝ) • κ = fun a => (((z ᵥ* D.W) a : ℤ) : ℝ) :=
  (D.dual_no_gp_peaks hb (ghostsDie_of_irreducible hpq hq0 hqirr hb lengths) lengths).2.2.2.2 κ peak

/-! ### Norm and phase gaps on the Perron factor -/

/-- **The adjugate of the characteristic matrix does not vanish at a simple root.** -/
theorem adjugate_charmatrix_ne_zero_at (M : Matrix (Fin n) (Fin n) ℤ) {β : ℂ}
    (simple : rootMultiplicity β (M.charpoly.map (Int.castRingHom ℂ)) = 1) :
    ∃ a b, aeval β (adjugate (charmatrix M) a b) ≠ 0 := by
  classical
  by_contra! h
  set φ := Int.castRingHom ℂ
  set A := adjugate (charmatrix M)
  set χ := M.charpoly.map φ
  have χ0 : χ ≠ 0 := (M.charpoly_monic.map φ).ne_zero
  obtain ⟨s, hs, hns⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ χ0 β
  rw [simple, pow_one] at hs
  have sβ : s.eval β ≠ 0 := fun e => hns (dvd_iff_isRoot.mpr e)
  have root (a b : Fin n) : ((A a b).map φ).IsRoot β := by
    have := h a b
    rwa [aeval_def, algebraMap_int_eq, ← eval_map] at this
  let r (a b : Fin n) : ℂ[X] := (A a b).map φ /ₘ (X - C β)
  have hr (a b : Fin n) : (X - C β) * r a b = (A a b).map φ :=
    mul_divByMonic_eq_iff_isRoot.mpr (root a b)
  let cm : Matrix (Fin n) (Fin n) ℂ[X] := (charmatrix M).map (Polynomial.map φ)
  have key (a c : Fin n) : ∑ b, (A a b).map φ * cm b c = χ * (1 : Matrix (Fin n) (Fin n) ℂ[X]) a c := by
    have e := congrArg (fun N : Matrix (Fin n) (Fin n) ℤ[X] => (N a c).map φ) (adjugate_mul (charmatrix M))
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.map_sum,
      Polynomial.map_mul] at e
    refine e.trans ?_
    by_cases hac : a = c <;> simp [hac, χ, Matrix.charpoly, Matrix.one_apply]
  have red (a c : Fin n) : ∑ b, r a b * cm b c = s * (1 : Matrix (Fin n) (Fin n) ℂ[X]) a c := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero β)
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hr]
    rw [key, hs, mul_assoc]
  have hR : Matrix.of r * cm = s • (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; exact red a c
  have d := congrArg Matrix.det hR
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at d
  have dc : cm.det = χ := by
    rw [show cm = (Polynomial.mapRingHom φ).mapMatrix (charmatrix M) from rfl, ← RingHom.map_det]
    rfl
  rw [dc, hs] at d
  have := congrArg (eval β) d
  rw [eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero, eval_pow] at this
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp at this
  · exact sβ ((pow_eq_zero_iff h0.ne').mp this.symm)

/-- **Rows of `adj(z - M)` are left eigenvectors** at every root `z` of the characteristic
polynomial. -/
theorem adj_row_eigen (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n) {z : ℂ}
    (hz : aeval z M.charpoly = 0) (c : Fin n) :
    ∑ b, aeval z (adjugate (charmatrix M) a b) * (M b c : ℂ) =
      z * aeval z (adjugate (charmatrix M) a c) := by
  classical
  have e := congrArg (fun N : Matrix (Fin n) (Fin n) ℤ[X] => aeval z (N a c))
    (adjugate_mul (charmatrix M))
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at e
  rw [show (charmatrix M).det = M.charpoly from rfl, hz, zero_mul] at e
  have h : ∑ b, aeval z (adjugate (charmatrix M) a b) * ((if b = c then z else 0) - (M b c : ℂ)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) e
    congr 1
    rw [charmatrix_apply, map_sub, Matrix.diagonal_apply]
    split_ifs <;> simp
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  linear_combination -h

/-- **Norm gap on an irreducible Perron factor.** `q ∣ χ_M` monic, irreducible over `ℚ`, with the
simple root `β` of `χ_M` among its roots and its other roots in the open unit disk; `ℓ` any left
`β`-eigenvector. No Pisot hypothesis on `χ_M`, no `det ≠ 0`, no irreducibility of `χ_M`, no
positivity of `β` or `ℓ`. The determinant is replaced by `q(0)`, and `E ≠ 0` by `ℓ E ≠ 0`. -/
theorem norm_gap_on_factor {q : ℤ[X]} (monic : q.Monic) (dvd : q ∣ sigma.mat.charpoly)
    (irr : Irreducible (q.map (Int.castRingHom ℚ))) (root : aeval (beta : ℂ) q = 0)
    (simple : rootMultiplicity (beta : ℂ) (sigma.mat.charpoly.map (Int.castRingHom ℂ)) = 1)
    (small : ∀ z : ℂ, aeval z q = 0 → z ≠ (beta : ℂ) → ‖z‖ < 1)
    (eig : ∀ b, ell b * beta = ∑ a, ell a * (sigma.mat a b : ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ g : ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 < g ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ k E, observedLength ell E ≠ 0 → Cong sigma k E →
        g * |(q.coeff 0 : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖ := by
  classical
  set M := sigma.mat with hM
  obtain ⟨a, b₀, hab⟩ := adjugate_charmatrix_ne_zero_at M simple
  set A := adjugate (charmatrix M) with hA
  let η (z : ℂ) (u : Fin n → ℤ) : ℂ := ∑ b, aeval z (A a b) * (u b : ℂ)
  have χz (z : ℂ) (hz : aeval z q = 0) : aeval z M.charpoly = 0 := by
    obtain ⟨r, hr⟩ := dvd; rw [hr, map_mul, hz, zero_mul]
  have step (z : ℂ) (hz : aeval z q = 0) (u : Fin n → ℤ) : η z (M *ᵥ u) = z * η z u := by
    calc η z (M *ᵥ u) = ∑ c, (∑ b, aeval z (A a b) * (M b c : ℂ)) * (u c : ℂ) := by
          simp only [η, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = z * η z u := by
          have eigA (c : Fin n) : ∑ b, aeval z (A a b) * (M b c : ℂ) = z * aeval z (A a c) :=
            adj_row_eigen M a (χz z hz) c
          simp only [eigA, η, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
  have steps (z : ℂ) (hz : aeval z q = 0) (u : Fin n → ℤ) (j : ℕ) :
      η z ((M^j) *ᵥ u) = z^j * η z u := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, step z hz, ih, pow_succ']; ring
  let f (u : Fin n → ℤ) : ℤ[X] := ∑ b, A a b * Polynomial.C (u b)
  have hf (z : ℂ) (u : Fin n → ℤ) : aeval z (f u) = η z u := by
    simp [f, η, map_sum, map_mul]
  -- the Perron line
  let C := M.map (Int.castRingHom ℂ)
  let lv : Fin n → ℂ := fun i => (ell i : ℂ)
  let ηβ : Fin n → ℂ := fun b => aeval (beta : ℂ) (A a b)
  have ηβne : ηβ ≠ 0 := fun h => hab (congrFun h b₀)
  have ηβeig : ηβ ᵥ* C = (beta : ℂ) • ηβ := by
    ext c
    have := adj_row_eigen M a (χz _ root) c
    simp only [Matrix.vecMul, dotProduct, ηβ, C, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Int.coe_castRingHom]
    exact this
  have lveig : lv ᵥ* C = (beta : ℂ) • lv := by
    ext b
    have h := congrArg (fun x : ℝ => (x : ℂ)) (eig b)
    push_cast at h
    simp only [Matrix.vecMul, dotProduct, lv, C, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Int.coe_castRingHom]
    rw [mul_comm, h]
  let φl : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' C.transpose
  have mem (v : Fin n → ℂ) (h : v ᵥ* C = (beta : ℂ) • v) : v ∈ φl.eigenspace (beta : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    simp only [φl, Matrix.toLin'_apply, Matrix.mulVec_transpose, h]
  have fr : Module.finrank ℂ (φl.eigenspace (beta : ℂ)) = 1 := by
    have le := LinearMap.finrank_eigenspace_le φl (beta : ℂ)
    rw [show φl.charpoly = C.charpoly by rw [Matrix.charpoly_toLin', Matrix.charpoly_transpose],
      Matrix.charpoly_map, simple] at le
    have pos : 0 < Module.finrank ℂ (φl.eigenspace (beta : ℂ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨ηβ, mem ηβ ηβeig⟩, fun h => ηβne (congrArg Subtype.val h)⟩
    omega
  obtain ⟨c', hc'⟩ := (finrank_eq_one_iff_of_nonzero' (⟨ηβ, mem ηβ ηβeig⟩ : φl.eigenspace (beta : ℂ))
    (fun h => ηβne (congrArg Subtype.val h))).mp fr ⟨lv, mem lv lveig⟩
  have lvc : lv = c' • ηβ := (congrArg Subtype.val hc').symm
  have hl (u : Fin n → ℤ) : ((observedLength ell u : ℝ) : ℂ) = c' * η beta u := by
    have e : ((observedLength ell u : ℝ) : ℂ) = ∑ b, lv b * (u b : ℂ) := by
      simp [observedLength, lv]
    rw [e, lvc]
    simp only [Pi.smul_apply, smul_eq_mul, η, ηβ, Finset.mul_sum, mul_assoc]
  -- the roots of the factor
  let Z := (q.map (Int.castRingHom ℂ)).roots.toFinset
  have q0 : q.map (Int.castRingHom ℂ) ≠ 0 := (monic.map _).ne_zero
  have memZ (z : ℂ) : z ∈ Z ↔ aeval z q = 0 := by
    rw [Multiset.mem_toFinset, mem_roots q0, RootArithmetic.isRoot_map_iff]
  have βZ : (beta : ℂ) ∈ Z := (memZ _).mpr root
  have sep : (q.map (Int.castRingHom ℂ)).Separable := by
    have := irr.separable.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℂ)] at this
  -- the resultant
  have res (u : Fin n → ℤ) : ((resultant q (f u) : ℤ) : ℂ) = ∏ z ∈ Z, η z u := by
    have e1 := resultant_map_map q (f u) q.natDegree (f u).natDegree (Int.castRingHom ℂ)
    have e2 := resultant_eq_prod_eval (q.map (Int.castRingHom ℂ)) ((f u).map (Int.castRingHom ℂ))
      (f u).natDegree natDegree_map_le (IsAlgClosed.splits _)
    rw [monic.natDegree_map, e1, (monic.map _).leadingCoeff, one_pow, one_mul] at e2
    rw [eq_intCast] at e2
    rw [e2, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots sep)]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [← hf, aeval_def, algebraMap_int_eq, eval_map]
  have nz (u : Fin n → ℤ) (hu : η beta u ≠ 0) (z : ℂ) (hz : z ∈ Z) : η z u ≠ 0 := by
    intro h0
    apply hu
    have hzq := (memZ z).mp hz
    have mp : q.map (Int.castRingHom ℚ) = minpoly ℚ z :=
      minpoly.eq_of_irreducible_of_monic irr (by rw [RootArithmetic.aeval_map_rat]; exact hzq)
        (monic.map _)
    have dv : minpoly ℚ z ∣ (f u).map (Int.castRingHom ℚ) :=
      minpoly.dvd ℚ z (by rw [RootArithmetic.aeval_map_rat, hf]; exact h0)
    rw [← mp] at dv
    obtain ⟨t, ht⟩ := dv
    have := congrArg (aeval (beta : ℂ)) ht
    rw [RootArithmetic.aeval_map_rat, hf, map_mul, RootArithmetic.aeval_map_rat, root, zero_mul]
      at this
    exact this
  -- the norm
  let I := {z // z ∈ Z.erase (beta : ℂ)}
  let H : (Fin n → ℤ) →+ (I → ℂ) :=
    { toFun := fun D z => η z.1 D
      map_zero' := by funext z; simp [η]
      map_add' := fun D E => by funext z; simp [η, mul_add, Finset.sum_add_distrib] }
  have hI (z : I) : aeval z.1 q = 0 := (memZ _).mp (Finset.mem_of_mem_erase z.2)
  have smallI (z : I) : ‖z.1‖₊ < 1 := small _ (hI z) (Finset.ne_of_mem_erase z.2)
  let θ : NNReal := Finset.univ.sup fun z : I => ‖z.1‖₊
  have θ1 : θ < 1 := (Finset.sup_lt_iff (by simp)).mpr fun z _ => smallI z
  let g : ℝ := if c' = 0 then 1 else ‖c'‖
  refine ⟨I, inferInstance, H, θ, g, θ.2, by exact_mod_cast θ1,
    by simp only [g]; split_ifs with h; exacts [one_pos, norm_pos_iff.mpr h], fun D => ?_,
    fun k E hE hk => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg θ.2 (norm_nonneg _))).mpr
    intro z
    change ‖η z.1 (M *ᵥ D)‖ ≤ _
    rw [step z.1 (hI z), norm_mul]
    have h : ‖z.1‖₊ ≤ θ := Finset.le_sup (f := fun z : I => ‖z.1‖₊) (Finset.mem_univ z)
    exact mul_le_mul (by exact_mod_cast h) (norm_le_pi_norm (H D) z) (norm_nonneg _) θ.2
  · obtain ⟨u, rfl⟩ := hk
    have lE := hl ((M^k) *ᵥ u)
    have c0 : c' ≠ 0 := by
      rintro rfl
      rw [zero_mul, Complex.ofReal_eq_zero] at lE
      exact hE lE
    have Eβ : η beta ((M^k) *ᵥ u) ≠ 0 := by
      intro h; rw [h, mul_zero, Complex.ofReal_eq_zero] at lE; exact hE lE
    have uβ : η beta u ≠ 0 := by
      intro h; rw [steps _ root, h, mul_zero] at Eβ; exact Eβ rfl
    have R0 : resultant q (f u) ≠ 0 := by
      intro h
      have := res u
      rw [h, Int.cast_zero, eq_comm, Finset.prod_eq_zero_iff] at this
      obtain ⟨z, hz, h0⟩ := this
      exact nz u uβ z hz h0
    have R1 : (1 : ℝ) ≤ |((resultant q (f u) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs R0
    have normRes : ∏ z ∈ Z, ‖η z u‖ = |((resultant q (f u) : ℤ) : ℝ)| := by
      rw [← norm_prod, ← res, Complex.norm_intCast]
    have normq : ∏ z ∈ Z, ‖z‖ = |(q.coeff 0 : ℝ)| :=
      (RootArithmetic.abs_coeff_zero_eq_prod monic sep).symm
    have prodE : ∏ z ∈ Z, ‖η z ((M^k) *ᵥ u)‖ = |(q.coeff 0 : ℝ)|^k * |((resultant q (f u) : ℤ) : ℝ)| := by
      rw [← normRes, ← normq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [steps z ((memZ z).mp hz), norm_mul, norm_pow]
    have split : ∏ z ∈ Z, ‖η z ((M^k) *ᵥ u)‖ =
        ‖η beta ((M^k) *ᵥ u)‖ * ∏ z : I, ‖H ((M^k) *ᵥ u) z‖ := by
      rw [← Finset.mul_prod_erase Z _ βZ]
      congr 1
      exact (Finset.prod_coe_sort (Z.erase (beta : ℂ)) fun z => ‖η z ((M^k) *ᵥ u)‖).symm
    have absE : |observedLength ell ((M^k) *ᵥ u)| = ‖c'‖ * ‖η beta ((M^k) *ᵥ u)‖ := by
      rw [← norm_mul, ← lE, Complex.norm_real, Real.norm_eq_abs]
    have gc : g = ‖c'‖ := by simp only [g, if_neg c0]
    rw [gc, absE, mul_assoc, ← split, prodE]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) k) R1)
      (norm_nonneg _)


/-- **Norm gap for every Pisot matrix** (no irreducibility, no `det ≠ 0`): the determinant is
replaced by the trailing coefficient of `χ_M` (the product of the nonzero eigenvalues, up to sign),
and `E ≠ 0` by `ℓ E ≠ 0`. -/
theorem norm_gap_pisot (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ g : ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 < g ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ k E, observedLength ell E ≠ 0 → Cong sigma k E →
        g * |(sigma.mat.charpoly.trailingCoeff : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖ := by
  obtain ⟨k, q, hpq, hq0, hqP⟩ := pisot_split pisot
  have tc : sigma.mat.charpoly.trailingCoeff = q.coeff 0 := by
    have tX : (X ^ k : ℤ[X]).trailingCoeff = 1 := by
      rw [X_pow_eq_monomial, trailingCoeff, natTrailingDegree_monomial one_ne_zero]
      simp
    rw [hpq, trailingCoeff_mul, tX, one_mul, trailingCoeff_eq_coeff_zero hq0]
  have root : aeval (beta : ℂ) q = 0 := by
    have h := hqP.2.2.1
    by_contra hr
    rw [rootMultiplicity_eq_zero (p := q.map (Int.castRingHom ℂ))
      (by rwa [RootArithmetic.isRoot_map_iff])] at h
    exact zero_ne_one h
  have small (z : ℂ) (hz : aeval z q = 0) (hzb : z ≠ (beta : ℂ)) : ‖z‖ < 1 := by
    refine pisot.2.2.2 z ?_ hzb
    rw [mem_roots (pisot.1.map _).ne_zero, RootArithmetic.isRoot_map_iff, hpq, map_mul, hz,
      mul_zero]
  rw [tc]
  exact norm_gap_on_factor hqP.1 ⟨X ^ k, by rw [hpq, mul_comm]⟩
    (RootArithmetic.irreducible_map_rat hqP.1 (irreducible_of_pisot hqP hq0)) root pisot.2.2.1
    small lengths.2

end Layer1
/-! ## Layer 2 -/

section Layer2A

/-- **The ghost cycle at any nilpotency level `K`.** A ghost `G` (`Mᴷ G = 0`) with `ψ(G) ≠ 0` for a
slow-moment annihilator `ψ` is `ab u⁺ - ab u⁻`; the chain `C₀ = chain u⁺ 0 - chain u⁻ 0` has closed
`K`-fold inflation, and neither `C₀` nor `inflᴷ C₀` is slow (`ghost_killed` at level `K`). -/
theorem ghost_cycle_pow (letter : Fin n) (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {K : ℕ} {G : Fin n → ℤ} (MG : (sigma.mat^K) *ᵥ G = 0) (ψ : Fin n → ℝ)
    (ne : observedLength ψ G ≠ 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ up um : List (Fin n), ab up - ab um = G ∧
      bd (infl sigma K (chain up 0 - chain um 0)) = 0 ∧
      ¬ Slow sigma ell (chain up 0 - chain um 0) ∧
      ¬ Slow sigma ell (infl sigma K (chain up 0 - chain um 0)) := by
  obtain ⟨up, hup⟩ := exists_word (fun a => (G a).toNat)
  obtain ⟨um, hum⟩ := exists_word (fun a => (-G a).toNat)
  have diff : ab up - ab um = G := funext fun a => by
    rw [Pi.sub_apply, hup, hum]
    exact Int.toNat_sub_toNat_neg (G a)
  have bdC : bd (chain up 0 - chain um 0) = mon (ab up) - mon (ab um) := by
    rw [bd_sub, bd_chain, bd_chain, zero_add, zero_add]
    abel
  have notSlow : ¬ Slow sigma ell (chain up 0 - chain um 0) := by
    intro slow
    have path : bd (mon (-ab um) • (chain up 0 - chain um 0)) = mon G - 1 := by
      rw [bd_smul, bdC, mul_sub, mon_mul, mon_mul, neg_add_cancel, mon_zero, neg_add_eq_sub, diff]
    exact ne (ghost_killed hb lengths letter (K := K) MG path (slow.smul lengths hb.le _) ψ kill)
  have eq : (sigma.mat^K) *ᵥ ab up = (sigma.mat^K) *ᵥ ab um := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, diff, MG]
  refine ⟨up, um, diff, ?_, notSlow, fun s => notSlow (Slow.of_infl lengths hb K s)⟩
  rw [bd_infl, bdC, map_sub, mu_mon, mu_mon, eq, sub_self]

/-- **The ghost cycle for every `k ≥ 1`.** For a split substitution (any `χ = Xᵏ q`) a nonzero
slow-moment annihilator vanishing on the Perron part is nonzero on a ghost `G` with `Mⁿ G = 0`
(`split_ghost_charge_ne`), which gives the cycle at level `n`. -/
theorem ghost_cycle_split (letter : Fin n) (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) (ψ : Fin n → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (G : Fin n → ℤ) (up um : List (Fin n)), (sigma.mat^n) *ᵥ G = 0 ∧ observedLength ψ G ≠ 0 ∧
      ab up - ab um = G ∧ bd (infl sigma n (chain up 0 - chain um 0)) = 0 ∧
      ¬ Slow sigma ell (chain up 0 - chain um 0) ∧
      ¬ Slow sigma ell (infl sigma n (chain up 0 - chain um 0)) := by
  obtain ⟨G, hG, hψ⟩ := split_ghost_charge_ne split ψ ne perron
  obtain ⟨up, um, h⟩ := ghost_cycle_pow letter hb lengths hG ψ hψ kill
  exact ⟨G, up, um, hG, hψ, h⟩

end Layer2A

section Layer2B

/-- **Carrying capacity, lower bound.** No split data, no extreme values and no Pisot hypothesis:
if `C₀` is not slow, `μᴷ B ≠ 0` for a level `K` at which length-free vectors die, and
`μ₁ B • infl¹ C₀ - (B r₀) • C₀` is slow, then `B • C₀` is not slow (`Slow.of_smul`), and the
`k`-step relations `μₖ B • inflᵏ C₀ - (B Rₖ) • C₀` force `capConst C₀ k₀ W₀ · βᵏ ≤ |B Rₖ|₁` at every
persistent tile `W₀` of `B • C₀` (`capacity_wt`); hence `β ≤ |r₀|₁`. -/
theorem carrying_capacity_lower_bound (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat^K) *ᵥ D = 0) {C₀ : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell C₀) {B r₀ : Lau n} (ne : mu sigma K B ≠ 0)
    (slow : Slow sigma ell (mu sigma 1 B • infl sigma 1 C₀ - (B * r₀) • C₀)) :
    (∀ (k₀ : ℕ) (W₀ : Tile n), Persistent sigma ell (B • C₀) k₀ W₀ → ∀ k,
      capConst beta ell C₀ k₀ W₀ * beta^k ≤ wt (fun _ => 1) (B * muProd sigma r₀ k)) ∧
      beta ≤ wt (fun _ => 1) r₀ := by
  have notBC : ¬ Slow sigma ell (B • C₀) := fun s => notSlow (Slow.of_smul lengths hb nil ne s)
  have hc : ∀ (k₀ : ℕ) (W₀ : Tile n), Persistent sigma ell (B • C₀) k₀ W₀ → ∀ k,
      capConst beta ell C₀ k₀ W₀ * beta^k ≤ wt (fun _ => 1) (B * muProd sigma r₀ k) :=
    fun _ _ p₀ k => capacity_wt lengths hb p₀ k _ (slow_steps lengths hb slow k)
  refine ⟨hc, ?_⟩
  obtain ⟨k₀, W₀, p₀⟩ := not_slow_iff.mp notBC
  refine le_of_capacity (capConst_pos lengths hb C₀ k₀ W₀) hb (wt_nonneg one_pos' r₀)
    (W := wt (fun _ => 1) B) fun k _ => ?_
  exact (hc k₀ W₀ p₀ k).trans ((wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _).trans
    (mul_le_mul_of_nonneg_left (wt_muProd_le sigma r₀ k) (wt_nonneg one_pos' B)))

/-- **Carrying capacity of a split chain**: for split data and a `P`-fixed `B ≠ 0` the lower bound
holds with `K = n` (dying ghosts); the extreme coefficients agree, `|lc h| = |lc g|` for
`g = μ₁ B`, `h = B r₀`. -/
theorem SplitData.carrying_capacity_chain (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {up um : List (Fin n)}
    (notSlow : ¬ Slow sigma ell (chain up 0 - chain um 0))
    {B r₀ : Lau n} (fB : Dsp.projLau B = B) (fr : Dsp.projLau r₀ = r₀) (hB : B ≠ 0)
    (slow : Slow sigma ell (mu sigma 1 B • infl sigma 1 (chain up 0 - chain um 0) -
      (B * r₀) • (chain up 0 - chain um 0))) :
    (∀ (k₀ : ℕ) (W₀ : Tile n), Persistent sigma ell (B • (chain up 0 - chain um 0)) k₀ W₀ → ∀ k,
      capConst beta ell (chain up 0 - chain um 0) k₀ W₀ * beta^k ≤
        wt (fun _ => 1) (B * muProd sigma r₀ k)) ∧
      beta ≤ wt (fun _ => 1) r₀ ∧
      ∀ (hg : mu sigma 1 B ≠ 0) (hh : B * r₀ ≠ 0), |lcLen ell (B * r₀) hh| = |lcLen ell (mu sigma 1 B) hg| := by
  have b0 : 0 < beta := zero_lt_one.trans expands
  obtain ⟨cap, le⟩ := carrying_capacity_lower_bound b0 lengths (K := n) nil notSlow
    (Dsp.mu_ne_zero_of_projLau b0 nil lengths fB hB) slow
  refine ⟨cap, le, fun hg hh => ?_⟩
  have fh : Dsp.projLau (B * r₀) = B * r₀ := by rw [Dsp.projLau_mul, fB, fr]
  have A : ActiveSetup sigma beta ell Dsp up um (mu sigma 1 B) (B * r₀) :=
    ⟨expands, nil, lengths, notSlow, Dsp.projLau_fix_mu fB 1, fh, slow⟩
  exact (A.top_max hg hh).2

/-- **The finite-place coset identity (all `q(0) ≠ 0`).** For any ring map `Φ` out of the Laurent
ring (a character), an eigen relation `A μ₁(S) = s S` (e.g. `A = A_σ`), augmentation `ev₁(S_b) = 0`
and `Φ(mon(M v)) = 1` on the supports of `S` give `Φ(s) Φ(S_a) = 0`: each `Φ(μ₁ S_b)` is the
augmentation of `S_b`. -/
theorem coset_identity {R : Type*} [CommRing R] (Φ : Lau n →+* R) (A : Matrix (Fin n) (Fin n) (Lau n))
    {S : Fin n → Lau n} {s : Lau n} (eigen : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a)
    (unitOn : ∀ b, ∀ v ∈ (S b).coeff.support, Φ (mon ((sigma.mat^1) *ᵥ v)) = 1)
    (aug : ∀ b, ∑ v ∈ (S b).coeff.support, ((S b).coeff v : R) = 0) (a : Fin n) :
    Φ s * Φ (S a) = 0 := by
  have van (b : Fin n) : Φ (mu sigma 1 (S b)) = 0 := by
    conv_lhs => rw [expand (S b)]
    rw [map_sum, map_sum, ← aug b]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mu_single, show AddMonoidAlgebra.single ((sigma.mat^1) *ᵥ v) ((S b).coeff v) =
        ((S b).coeff v) • mon ((sigma.mat^1) *ᵥ v) by
      rw [mon, AddMonoidAlgebra.smul_single', mul_one], map_zsmul, unitOn b v hv, zsmul_one]
  have h := congrArg Φ (eigen a)
  rw [map_sum, map_mul] at h
  rw [← h]
  exact Finset.sum_eq_zero fun b _ => by rw [map_mul, van b, mul_zero]

end Layer2B

section Layer2C

theorem dT_zero (ell : Fin n → ℝ) (a : Fin n) : dT ell 0 a = 0 := by simp [dT]

/-- **Division-free column identity of `A_σ(t)`**, for every `t`:
`Σ_a d_t(a) A_σ(t) a b = d_{βt}(b)` with `d_t(a) = |exp(t ℓ_a) - 1|`. -/
theorem stochastic_col_Pt (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (t : ℝ) (b : Fin n) :
    ∑ a, dT ell t a * subMatT sigma ell t a b = dT ell (beta * t) b := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [dT_zero]
  obtain ⟨s, hs, hsx⟩ := dT_sign ht
  have e1 : ∑ a, dT ell t a * subMatT sigma ell t a b =
      s * ∑ a, (Real.exp (t * ell a) - 1) * subMatT sigma ell t a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by unfold dT; rw [hsx _ (lengths.1 a)]; ring
  rw [e1, subMatT_col lengths t b]
  unfold dT
  rw [show beta * t * ell b = t * (beta * ell b) by ring, hsx _ (mul_pos hb (lengths.1 b))]

/-- **Division-free `ℓ¹` contraction**: `Σ_a d_t(a) |(A_σ(t) w)_a| ≤ Σ_b d_{βt}(b) |w_b|` for all `t`. -/
theorem stochastic_contraction_Pt (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (t : ℝ)
    (w : Fin n → ℝ) :
    ∑ a, dT ell t a * |(subMatT sigma ell t *ᵥ w) a| ≤ ∑ b, dT ell (beta * t) b * |w b| := by
  calc ∑ a, dT ell t a * |(subMatT sigma ell t *ᵥ w) a|
      ≤ ∑ a, dT ell t a * ∑ b, subMatT sigma ell t a b * |w b| := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        unfold Matrix.mulVec dotProduct
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (subMatT_nonneg sigma ell t a b)]
    _ = ∑ b, (∑ a, dT ell t a * subMatT sigma ell t a b) * |w b| := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b, dT ell (beta * t) b * |w b| :=
        Finset.sum_congr rfl fun b _ => by rw [stochastic_col_Pt lengths hb t b]

end Layer2C

/-! ## Layer 3 -/

section Layer3

/-- **The Pisot conjecture in trap form, under the single unified proof structure**
(`RootArithmetic.krylov_spans_of_coprime` → `only_length` → `no_real_trap_of_moments` →
`no_real_trap_all`). -/
theorem pisot_conjecture_unified : PisotConjectureTrap := by
  rintro n σ ⟨det, _⟩ ⟨β, ℓ, pisot, lengths, T, ⟨o, ho, real⟩, noncoin, closed⟩
  exact no_real_trap_of_det_ne_zero pisot lengths det T
    ⟨fun o ho => (noncoin o ho).1, fun o ho => (noncoin o ho).2, closed⟩ o ho real

theorem rootMultiplicity_zero_X_pow_mul {k : ℕ} {q : ℤ[X]} (hq0 : q.coeff 0 ≠ 0) :
    (X^k * q).rootMultiplicity 0 = k := by
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) qne),
    rootMultiplicity_eq_zero (p := q) (by rwa [IsRoot, ← coeff_zero_eq_eval_zero]), add_zero]
  simpa using rootMultiplicity_X_sub_C_pow (0 : ℤ) k

/-- **No real trap in the split degree-one case, for every `k`**: `det M = 0` allowed, a split
Perron lattice, and a single nonzero root (`deg χ = mult₀ χ + 1`). -/
theorem no_real_trap_of_deg_one {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma)
    (hdeg : sigma.mat.charpoly.natDegree = sigma.mat.charpoly.rootMultiplicity 0 + 1) :
    TrapFree sigma beta ell := by
  intro T trap o ho real
  obtain ⟨k, q, hpq, hq0, hqP⟩ := pisot_split pisot
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have d1 : q.natDegree = 1 := by
    rw [hpq, rootMultiplicity_zero_X_pow_mul hq0, natDegree_mul (pow_ne_zero _ X_ne_zero) qne,
      natDegree_X_pow] at hdeg
    omega
  exact no_real_trap_split_degree_one pisot lengths split hpq hqP d1 trap o ho real

/-- **The split no-trap chain, completely unit-free, with the `k`-free reductions lifted out of the
`k = 1` guard.** The dual peaks, the `q(0)`-scaled peak integrality, the injectivity of `ℓ` on
`P`-fixed vectors, the ghost Mahler reduction for every non-slow chain, and the ghost cycle at
level `n` hold unconditionally for every `k` and every `q(0) ≠ 0`; only `k = 1` guards the loop
sums and the outer-product data. -/
theorem no_real_trap_split_chain_lifted {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ}
    {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : sigma.mat.det = 0 → SplitData sigma)
    (higher : sigma.mat.det = 0 → ∀ Dsp : SplitData sigma,
      (∀ κ : Fin (p+1) → ℝ, (∀ x, observedLength κ (Dsp.P *ᵥ x) = observedLength κ x) →
        (∀ G, (sigma.mat^(p+1)) *ᵥ G = 0 → observedLength κ G = 0) ∧
        ∀ z : Fin (p+1) → ℤ, (∀ x, observedLength κ ((sigma.mat^(p+1)) *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
          (Dsp.N : ℝ) • κ = fun a => (((z ᵥ* Dsp.W) a : ℤ) : ℝ)) →
      (∀ v w : Fin (p+1) → ℤ, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w →
        observedLength ell v = observedLength ell w → v = w) →
      (∀ C₀ : Fin (p+1) → Lau (p+1), ¬ Slow sigma ell C₀ → ∀ g h : Lau (p+1), Dsp.projLau g = g →
        Dsp.projLau h = h → g ≠ 0 → Slow sigma ell (g • infl sigma 1 C₀ - h • C₀) →
        ∀ (d : ℕ) (f : Fin (d+1) → Lau (p+1)), (∀ j, Dsp.projLau (f j) = f j) →
          ∑ j : Fin (d+1), f j • Dsp.projChain (infl sigma j.1 C₀) = 0 →
          h ≠ 0 ∧ ∑ j : Fin (d+1), f j * muTail sigma g j.1 d * muProd sigma h j.1 = 0) →
      ∀ {k : ℕ} {q : ℤ[X]}, sigma.mat.charpoly = X^k * q → q.coeff 0 ≠ 0 → 2 ≤ q.natDegree →
      (∀ κ : Fin (p+1) → ℝ, (∀ x, observedLength κ (Dsp.P *ᵥ x) = observedLength κ x) →
        ∀ z : Fin (p+1) → ℤ, (∀ x, observedLength κ (sigma.mat *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
          (q.coeff 0 : ℝ) • κ = fun a => (((z ᵥ* (aeval sigma.mat (-q.divX) * Dsp.P)) a : ℤ) : ℝ)) →
      ∀ ψ : Fin (p+1) → ℝ, ψ ≠ 0 → (∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) →
        (∀ D, observedLength ψ ((sigma.mat^(p+1)) *ᵥ D) = 0) →
        (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) →
        (∃ (G : Fin (p+1) → ℤ) (up um : List (Fin (p+1))), (sigma.mat^(p+1)) *ᵥ G = 0 ∧
          observedLength ψ G ≠ 0 ∧ ab up - ab um = G ∧
          bd (infl sigma (p+1) (chain up 0 - chain um 0)) = 0 ∧
          ¬ Slow sigma ell (chain up 0 - chain um 0) ∧
          ¬ Slow sigma ell (infl sigma (p+1) (chain up 0 - chain um 0))) →
        ∀ L : LoopData sigma beta ell, L.Charges ψ → 2 ≤ L.S.card →
        (k = 1 → L.Sums ∧ ∃ (G₀ ψZ : Fin (p+1) → ℤ) (c : ℝ), 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ ∧
          ψZ ⬝ᵥ G₀ = 1 ∧ ψZ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G₀ = 0 ∧ ψ = c • (fun a => (ψZ a : ℝ)) ∧ c ≠ 0 ∧
          (∀ X : Fin (p+1) → Lau (p+1), bd X = 0 → Slow sigma ell X → psiMoment ψZ X = 0) ∧
          (∀ M : ℕ, L.SlowAt M → ∀ a₀ a₁ : ℝ, beta^M*L.lo + L.roof < a₀ → a₀ + observedLength ell L.v ≤ a₁ →
            a₁ + observedLength ell L.v < beta^M*L.hi → Agree sigma ell L.S M L.v a₀ →
            Agree sigma ell L.S M L.v a₁ → L.chargeVec M ψZ a₁ = L.chargeVec M ψZ a₀) ∧
          ∃ up um : List (Fin (p+1)), ab up - ab um = G₀ ∧
            bd (infl sigma 1 (chain up 0 - chain um 0)) = 0 ∧
            ¬ Slow sigma ell (chain up 0 - chain um 0) ∧
            ¬ Slow sigma ell (infl sigma 1 (chain up 0 - chain um 0))) →
        ∀ Z : Fin (p+1) → Lau (p+1), bd Z = 0 → ¬ Slow sigma ell Z →
        (∀ φ : Fin (p+1) → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
          ∑ a, φ a * moment ell (infl sigma (p+1) Z) a = 0) →
        False) :
    TrapFree sigma beta ell := by
  intro T trap o ho real
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  by_cases det : sigma.mat.det = 0
  · have Dsp := split det
    obtain ⟨k, q, hpq, hq0, hqP⟩ := pisot_split pisot
    by_cases hdeg : q.natDegree = 1
    · exact no_real_trap_split_degree_one pisot lengths Dsp.perronSplit hpq hqP hdeg trap o ho real
    · have pos : q.natDegree ≠ 0 := by
        intro h0
        have q1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqP.1 h0
        have m := hqP.2.2.1
        rw [q1, Polynomial.map_one, Polynomial.rootMultiplicity_eq_zero (by simp)] at m
        exact zero_ne_one m
      obtain ⟨ψ, ne, neutral, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
      obtain ⟨L, hL⟩ := charge_along_loops 0 pisot lengths ψ neutral kill
      obtain ⟨d, root, y, D₀, closed, notSlow⟩ := trap_chain lengths pisot.2.1 trap o ho real
      refine higher det Dsp (fun κ peak => (Dsp.dual_no_gp_peaks hb nil lengths).2.2.2.2 κ peak)
        (fun v w hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw e)
        (fun C₀ nS g h fg fh g0 sl d f ff rel => Dsp.ghost_mahler_zero hb nil lengths fg fh g0 nS sl f ff rel)
        hpq hq0 (by omega) (Dsp.q0_peaks hpq hq0).2.2.2 ψ ne neutral perron kill
        (ghost_cycle_split 0 hb lengths Dsp.perronSplit ψ ne perron kill) L hL
        (trap_two_sheets lengths hb trap o ho real L.lo L.hi L.S L.F L.largest)
        (fun hk => ?_) _ closed notSlow (fun φ kφ => infl_moment_killed pisot lengths φ kφ closed)
      subst hk
      have hpq1 : sigma.mat.charpoly = X * q := by rw [hpq, pow_one]
      obtain ⟨G₀, ψZ, c, hQ, one, ψM, MG, hψ⟩ := split_outer_of_k_eq_one Dsp hpq1 hq0 det ψ perron
      have c0 : c ≠ 0 := by
        rintro rfl
        exact ne (by rw [hψ, zero_smul])
      exact ⟨loop_sums_of_k_eq_one pisot.2.1 nil lengths Dsp hQ hψ c0 L hL, G₀, ψZ, c, hQ, one, ψM, MG,
        hψ, c0, fun X hX sX => psiMoment_zero_of_slow hb nil lengths Dsp hQ MG hψ c0 kill hX sX,
        fun M slowAt a₀ a₁ low gap high A₀ A₁ =>
          (charge_vec_eq pisot.2.1 nil lengths L Dsp hQ MG hψ c0 hL.1 kill slowAt low gap high A₀ A₁).2,
        ghost_cycle 0 hb lengths MG one hψ c0 kill⟩
  · exact no_real_trap_of_det_ne_zero pisot lengths det T trap o ho real

end Layer3

end PisotSpec.SplitSlow

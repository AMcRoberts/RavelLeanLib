import Foundations.Substitutions.Dynamics.SplitSlow

/-! # The ghost Mahler reduction and the split no-trap chain

Sections `SplitMahler`, `SplitThree`, `TrapChain` and `SplitChainProof` of the split slow-span
development (`SplitSlow`). The final statement is `no_real_trap_split_chain`. -/

namespace PisotSpec.SplitSlow

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

section SplitMahler

/-! ## The Perron image is invisible to nothing, and the ghost Mahler reduction

`μⁿ` is injective on the support of a `P`-fixed Laurent polynomial (`perron_ghost_zero`), so a
nonzero `P`-fixed factor can be cancelled from a slow chain (`Slow.of_smul`). For the `k = 1`
ghost cycle `C₀` (not slow) and `P`-fixed `g ≠ 0`, `h` with `g • infl¹ C₀ - h • C₀` slow:
`h ≠ 0`, and telescoping the inflations, `μ-products` of `g` and `h` give slow chains
`Π_{r<j} μ_r g • P infl_j C₀ - Π_{r<j} μ_r h • P C₀`. Hence every `P`-fixed relation
`Σ_j f_j • P infl_j C₀ = 0` forces `Σ_j f_j Π_{j≤r<d} μ_r g Π_{r<j} μ_r h = 0`. -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem mu_coeff (k : ℕ) (A : Lau n) :
    (mu sigma k A).coeff = Finsupp.mapDomain (fun v => (sigma.mat^k) *ᵥ v) A.coeff := rfl

theorem SplitData.projLau_coeff (D : SplitData sigma) (A : Lau n) :
    (D.projLau A).coeff = Finsupp.mapDomain (fun v => D.P *ᵥ v) A.coeff := rfl

/-- **The support of a projection is `P`-fixed** (`P² = P`). -/
theorem SplitData.projLau_support (D : SplitData sigma) {A : Lau n} {v : Fin n → ℤ}
    (h : (D.projLau A).coeff v ≠ 0) : D.P *ᵥ v = v := by
  classical
  rw [D.projLau_coeff] at h
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  have hw' : D.P *ᵥ w = v := hw
  rw [← hw', Matrix.mulVec_mulVec, D.idem]

/-- **`μⁿ` does not kill a nonzero `P`-fixed Laurent polynomial**: `Mⁿ` is injective on
`P`-fixed vectors, since a `P`-fixed ghost vanishes (`perron_ghost_zero`). -/
theorem SplitData.mu_ne_zero_of_projLau (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) {A : Lau n}
    (fix : D.projLau A = A) (ne : A ≠ 0) : mu sigma n A ≠ 0 := by
  classical
  have supp (w : Fin n → ℤ) (hw : A.coeff w ≠ 0) : D.P *ᵥ w = w :=
    D.projLau_support (by rw [fix]; exact hw)
  obtain ⟨v, hv⟩ : ∃ v, A.coeff v ≠ 0 := by
    by_contra! h
    apply ne
    rw [expand A, Finsupp.support_eq_empty.mpr (Finsupp.ext fun v => by simpa using h v), Finset.sum_empty]
  have inj : Set.InjOn (fun w => (sigma.mat^n) *ᵥ w) {w | D.P *ᵥ w = w} := by
    intro w hw u hu e
    have hw' : D.P *ᵥ w = w := hw
    have hu' : D.P *ᵥ u = u := hu
    have e' : (sigma.mat^n) *ᵥ w = (sigma.mat^n) *ᵥ u := e
    have hx : (sigma.mat^n) *ᵥ (w - u) = 0 := by rw [Matrix.mulVec_sub, e', sub_self]
    have hP : D.N • (w - u) = (sigma.mat^n) *ᵥ (D.W *ᵥ (w - u)) := by
      rw [Matrix.mulVec_mulVec, ← D.perron, Matrix.smul_mulVec, Matrix.mulVec_sub, hw', hu']
    exact sub_eq_zero.mp (perron_ghost_zero hb nil lengths D.N0 hP hx)
  intro h0
  have c := Finsupp.mapDomain_apply' {w | D.P *ᵥ w = w} A.coeff
    (fun w hw => supp w (Finsupp.mem_support_iff.mp hw)) inj (supp v hv)
  have c' : (mu sigma n A).coeff ((sigma.mat^n) *ᵥ v) = A.coeff v := by rw [mu_coeff]; exact c
  rw [h0] at c'
  exact hv (by simpa using c'.symm)

/-- **A nonzero `P`-fixed factor cancels from a slow chain.** -/
theorem SplitData.slow_of_smul_projLau (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) {A : Lau n}
    (fix : D.projLau A = A) (ne : A ≠ 0) {X : Fin n → Lau n} (h : Slow sigma ell (A • X)) :
    Slow sigma ell X :=
  Slow.of_smul lengths hb (K := n) nil (D.mu_ne_zero_of_projLau hb nil lengths fix ne) h

theorem SplitData.projLau_mul (D : SplitData sigma) (A B : Lau n) :
    D.projLau (A * B) = D.projLau A * D.projLau B := map_mul _ _ _

/-- **The projection commutes with `μ_r`** (`P M = M P`). -/
theorem SplitData.projLau_mu (D : SplitData sigma) (r : ℕ) (A : Lau n) :
    D.projLau (mu sigma r A) = mu sigma r (D.projLau A) := by
  have cr : D.P * sigma.mat^r = sigma.mat^r * D.P := (Commute.pow_right D.comm r).eq
  conv_lhs => rw [expand A]
  conv_rhs => rw [expand A]
  simp only [map_sum, mu_single, SplitData.projLau_single]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cr]

theorem SplitData.projLau_fix_mu (D : SplitData sigma) {A : Lau n} (fix : D.projLau A = A) (r : ℕ) :
    D.projLau (mu sigma r A) = mu sigma r A := by
  rw [D.projLau_mu, fix]

theorem SplitData.projChain_add (D : SplitData sigma) (X Y : Fin n → Lau n) :
    D.projChain (X + Y) = D.projChain X + D.projChain Y := funext fun _ => map_add _ _ _

theorem SplitData.projChain_sub (D : SplitData sigma) (X Y : Fin n → Lau n) :
    D.projChain (X - Y) = D.projChain X - D.projChain Y := funext fun _ => map_sub _ _ _

theorem SplitData.projChain_smul (D : SplitData sigma) (f : Lau n) (X : Fin n → Lau n) :
    D.projChain (f • X) = D.projLau f • D.projChain X := funext fun _ => map_mul _ _ _

/-- **No `P`-fixed multiple of `infl¹ C₀` is slow** when `C₀` is not. -/
theorem SplitData.not_slow_smul_infl_one_ghost (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) {g : Lau n} (fg : D.projLau g = g)
    (g0 : g ≠ 0) {C₀ : Fin n → Lau n} (notSlow : ¬ Slow sigma ell C₀) :
    ¬ Slow sigma ell (g • infl sigma 1 C₀) := fun s =>
  notSlow (Slow.of_infl lengths hb 1 (D.slow_of_smul_projLau hb nil lengths fg g0 s))

/-- A chain that is not slow has nonzero inflation. -/
theorem infl_one_ne_zero_of_not_slow (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell C₀) : infl sigma 1 C₀ ≠ 0 := fun h0 =>
  notSlow (Slow.of_infl lengths hb 1 (by rw [h0]; exact slow_zero))

/-- **The `h = 0` edge case**: a slow `g • infl¹ C₀ - h • C₀` with `P`-fixed `g ≠ 0` has `h ≠ 0`. -/
theorem SplitData.mahler_h_ne_zero (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) {g h : Lau n} (fg : D.projLau g = g)
    (g0 : g ≠ 0) {C₀ : Fin n → Lau n} (notSlow : ¬ Slow sigma ell C₀)
    (slow : Slow sigma ell (g • infl sigma 1 C₀ - h • C₀)) : h ≠ 0 := by
  rintro rfl
  rw [zero_smul, sub_zero] at slow
  exact D.not_slow_smul_infl_one_ghost hb nil lengths fg g0 notSlow slow

/-- `Π_{r<j} μ_r a`. -/
noncomputable def muProd (sigma : Subst n) (a : Lau n) (j : ℕ) : Lau n := ∏ r ∈ Finset.range j, mu sigma r a

/-- `Π_{j≤r<d} μ_r a`. -/
noncomputable def muTail (sigma : Subst n) (a : Lau n) (j d : ℕ) : Lau n := ∏ r ∈ Finset.Ico j d, mu sigma r a

theorem muProd_mul_muTail {j d : ℕ} (h : j ≤ d) (a : Lau n) :
    muProd sigma a j * muTail sigma a j d = muProd sigma a d :=
  Finset.prod_range_mul_prod_Ico _ h

theorem muProd_succ (a : Lau n) (j : ℕ) : muProd sigma a (j+1) = muProd sigma a j * mu sigma j a :=
  Finset.prod_range_succ _ _

theorem SplitData.projLau_muProd (D : SplitData sigma) {a : Lau n} (fix : D.projLau a = a) (j : ℕ) :
    D.projLau (muProd sigma a j) = muProd sigma a j := by
  unfold muProd
  rw [map_prod]
  exact Finset.prod_congr rfl fun r _ => D.projLau_fix_mu fix r

theorem SplitData.projLau_muTail (D : SplitData sigma) {a : Lau n} (fix : D.projLau a = a) (j d : ℕ) :
    D.projLau (muTail sigma a j d) = muTail sigma a j d := by
  unfold muTail
  rw [map_prod]
  exact Finset.prod_congr rfl fun r _ => D.projLau_fix_mu fix r

theorem mu_zero_level (f : Lau n) : mu sigma 0 f = f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [map_sum, mu_single, pow_zero, Matrix.one_mulVec]

theorem infl_zero_level (X : Fin n → Lau n) : infl sigma 0 X = X := by
  unfold infl
  simp only [mu_zero_level]
  have e (a : Fin n) : X a • chain (sigma.iter 0 a) 0 = Pi.single a (X a) := by
    show X a • chain [a] 0 = _
    simp only [chain, add_zero, mon_zero]
    rw [smul_single_lau, mul_one]
  simp only [e]
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · rw [Pi.single_eq_same]
  · intro a _ hab
    rw [Pi.single_eq_of_ne (Ne.symm hab)]
  · simp

/-- **The Mahler telescope**: from a slow `g • infl¹ C₀ - h • C₀` (with `P`-fixed `g`, `h`), the
chains `muProd g j • P infl_j C₀ - muProd h j • P C₀` are slow for all `j`. -/
theorem SplitData.slow_mahler_iter (D : SplitData sigma) (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {g h : Lau n}
    (fg : D.projLau g = g) (fh : D.projLau h = h) {C₀ : Fin n → Lau n}
    (slow : Slow sigma ell (g • infl sigma 1 C₀ - h • C₀)) (j : ℕ) :
    Slow sigma ell (muProd sigma g j • D.projChain (infl sigma j C₀) - muProd sigma h j • D.projChain C₀) := by
  induction j with
  | zero =>
    rw [infl_zero_level, muProd, muProd, Finset.range_zero, Finset.prod_empty, Finset.prod_empty, sub_self]
    exact slow_zero
  | succ j ih =>
    have e : muProd sigma g (j+1) • D.projChain (infl sigma (j+1) C₀) - muProd sigma h (j+1) • D.projChain C₀ =
        muProd sigma g j • D.projChain (infl sigma j (g • infl sigma 1 C₀ - h • C₀)) +
          mu sigma j h • (muProd sigma g j • D.projChain (infl sigma j C₀) - muProd sigma h j • D.projChain C₀) := by
      rw [infl_sub, infl_smul, infl_smul, infl_comp, show 1 + j = j + 1 from Nat.add_comm 1 j,
        D.projChain_sub, D.projChain_smul, D.projChain_smul, D.projLau_fix_mu fg, D.projLau_fix_mu fh,
        muProd_succ, muProd_succ]
      simp only [smul_sub, smul_smul]
      rw [mul_comm (mu sigma j h) (muProd sigma g j), mul_comm (mu sigma j h) (muProd sigma h j)]
      abel
    rw [e]
    exact Slow.add lengths hb.le (((D.slow_projChain_iff lengths hb _).mpr (slow.inflate j)).smul lengths hb.le _)
      (ih.smul lengths hb.le _)

/-- **The ghost Mahler reduction.** For the ghost cycle `C₀` (not slow), `P`-fixed `g ≠ 0` and `h`
with `g • infl¹ C₀ - h • C₀` slow, and a `P`-fixed relation `Σ_j f_j • P infl_j C₀ = 0`:
`h ≠ 0`, and `Σ_j f_j Π_{j≤r<d} μ_r g Π_{r<j} μ_r h = 0`. Otherwise this nonzero `P`-fixed
polynomial times `P C₀` would be slow, so `C₀` would be. -/
theorem SplitData.ghost_mahler_zero (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) {g h : Lau n}
    (fg : D.projLau g = g) (fh : D.projLau h = h) (g0 : g ≠ 0) {C₀ : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell C₀) (slow : Slow sigma ell (g • infl sigma 1 C₀ - h • C₀))
    {d : ℕ} (f : Fin (d+1) → Lau n) (ff : ∀ j, D.projLau (f j) = f j)
    (rel : ∑ j : Fin (d+1), f j • D.projChain (infl sigma j.1 C₀) = 0) :
    h ≠ 0 ∧ ∑ j : Fin (d+1), f j * muTail sigma g j.1 d * muProd sigma h j.1 = 0 := by
  refine ⟨D.mahler_h_ne_zero hb nil lengths fg g0 notSlow slow, ?_⟩
  have tot : Slow sigma ell (∑ j : Fin (d+1), (f j * muTail sigma g j.1 d) •
      (muProd sigma g j.1 • D.projChain (infl sigma j.1 C₀) - muProd sigma h j.1 • D.projChain C₀)) :=
    Slow.sum lengths hb.le _ _ fun j _ => (D.slow_mahler_iter lengths hb fg fh slow j.1).smul lengths hb.le _
  have t (j : Fin (d+1)) : (f j * muTail sigma g j.1 d) •
      (muProd sigma g j.1 • D.projChain (infl sigma j.1 C₀) - muProd sigma h j.1 • D.projChain C₀) =
      muProd sigma g d • (f j • D.projChain (infl sigma j.1 C₀)) -
        (f j * muTail sigma g j.1 d * muProd sigma h j.1) • D.projChain C₀ := by
    simp only [smul_sub, smul_smul]
    rw [← muProd_mul_muTail (Nat.lt_succ_iff.mp j.2) g,
      show f j * muTail sigma g j.1 d * muProd sigma g j.1 = muProd sigma g j.1 * muTail sigma g j.1 d * f j by ring]
  rw [Finset.sum_congr rfl fun j _ => t j, Finset.sum_sub_distrib, ← Finset.smul_sum, rel, smul_zero, zero_sub,
    ← Finset.sum_smul] at tot
  have tot' := tot.smul lengths hb.le (-1)
  rw [neg_one_smul, neg_neg] at tot'
  by_contra hF
  have fixF : D.projLau (∑ j : Fin (d+1), f j * muTail sigma g j.1 d * muProd sigma h j.1) =
      ∑ j : Fin (d+1), f j * muTail sigma g j.1 d * muProd sigma h j.1 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, ff, D.projLau_muTail fg, D.projLau_muProd fh]
  exact notSlow ((D.slow_projChain_iff lengths hb C₀).mp (D.slow_of_smul_projLau hb nil lengths fixF hF tot'))

end SplitMahler

section SplitThree

/-! ## Unified three-term linearization and extreme-exponent confinement (all `q(0) ≠ 0`)

For any split (`charpoly = X^k q`, `q(0) ≠ 0`, no unit assumption) the Perron image carries the
scaled inverse `q0Minv q = (-q.divX)(M) P` satisfying `M * q0Minv q = q(0) • P`. A degree-two
Mahler relation `f₀ Q μQ + f₁ P μQ + f₂ P μP = 0` with `P = D A`, `μQ = D B`, `f₀ = A f₀'`,
`f₂ = B f₂'` linearizes directly—without `μ⁻¹` and without `IsUnit (q(0))`—to
`f₀' Q + f₁ D + f₂' μA μD = 0`. On `P`-fixed supports `ℓ` is injective, so the `ℓ`-extreme
exponents of a product are sums, `μ₁` scales them by `β`, and `μ₁ Q = D B` gives
`maxLen Q = β⁻¹(maxLen D + maxLen B)`. In a three-term relation `a₋ Q + a₀ D + a₁ μ₁D = 0` the
top of `a₁ μ₁D` must be met by another term, confining `maxLen D` and `minLen D` uniformly for
all `q(0) ≠ 0` (the unit case is simply the `B = 1` corner). -/

open Matrix Subst Polynomial

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- **The scaled constructive inverse of `M` on the Perron image** (all `q(0) ≠ 0`, no unit assumption). -/
noncomputable def SplitData.q0Minv (Dsp : SplitData sigma) (q : ℤ[X]) :
    Matrix (Fin n) (Fin n) ℤ :=
  aeval sigma.mat (-q.divX) * Dsp.P

theorem aeval_mat_comm (p : ℤ[X]) : aeval sigma.mat p * sigma.mat = sigma.mat * aeval sigma.mat p := by
  have h := congrArg (aeval sigma.mat) (mul_comm p X)
  rwa [map_mul, map_mul, aeval_X] at h

theorem SplitData.mat_mul_q0Minv (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hq0 : q.coeff 0 ≠ 0) :
    sigma.mat * Dsp.q0Minv q = q.coeff 0 • Dsp.P :=
  (Dsp.q0_peaks hpq hq0).2.1.symm

theorem SplitData.q0Minv_mul_mat (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hq0 : q.coeff 0 ≠ 0) :
    Dsp.q0Minv q * sigma.mat = q.coeff 0 • Dsp.P := by
  have e : aeval sigma.mat (-q.divX) * Dsp.P * sigma.mat =
      sigma.mat * (aeval sigma.mat (-q.divX) * Dsp.P) := by
    rw [mul_assoc (aeval sigma.mat (-q.divX)) Dsp.P sigma.mat, Dsp.comm,
      ← mul_assoc (aeval sigma.mat (-q.divX)) sigma.mat Dsp.P, aeval_mat_comm,
      mul_assoc sigma.mat (aeval sigma.mat (-q.divX)) Dsp.P]
  rw [SplitData.q0Minv, e]
  exact Dsp.mat_mul_q0Minv hpq hq0

theorem SplitData.q0Minv_mul_P (Dsp : SplitData sigma) (q : ℤ[X]) :
    Dsp.q0Minv q * Dsp.P = Dsp.q0Minv q := by
  rw [SplitData.q0Minv, mul_assoc, Dsp.idem]

theorem SplitData.P_mul_q0Minv (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hq0 : q.coeff 0 ≠ 0) :
    Dsp.P * Dsp.q0Minv q = Dsp.q0Minv q := by
  have h : q.coeff 0 • (Dsp.P * Dsp.q0Minv q) = q.coeff 0 • Dsp.q0Minv q := by
    calc q.coeff 0 • (Dsp.P * Dsp.q0Minv q)
        = (q.coeff 0 • Dsp.P) * Dsp.q0Minv q := by rw [Matrix.smul_mul]
      _ = Dsp.q0Minv q * sigma.mat * Dsp.q0Minv q := by rw [Dsp.q0Minv_mul_mat hpq hq0]
      _ = Dsp.q0Minv q * (sigma.mat * Dsp.q0Minv q) := mul_assoc _ _ _
      _ = Dsp.q0Minv q * (q.coeff 0 • Dsp.P) := by rw [Dsp.mat_mul_q0Minv hpq hq0]
      _ = q.coeff 0 • (Dsp.q0Minv q * Dsp.P) := by rw [Matrix.mul_smul]
      _ = q.coeff 0 • Dsp.q0Minv q := by rw [Dsp.q0Minv_mul_P]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hq0 hij

theorem SplitData.length_q0Minv (lengths : sigma.LengthVec beta ell) (hb : beta ≠ 0)
    (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hq0 : q.coeff 0 ≠ 0) (v : Fin n → ℤ) :
    observedLength ell (Dsp.q0Minv q *ᵥ v) = (q.coeff 0 : ℝ) * beta⁻¹ * observedLength ell (Dsp.P *ᵥ v) := by
  have h := length_pow lengths 1 (Dsp.q0Minv q *ᵥ v)
  simp only [pow_one, Matrix.mulVec_mulVec, Dsp.mat_mul_q0Minv hpq hq0, Matrix.smul_mulVec, obs_zsmul] at h
  have h1 := congrArg (fun t : ℝ => beta⁻¹ * t) h
  rw [← mul_assoc beta⁻¹ beta, inv_mul_cancel₀ hb, one_mul] at h1
  linarith

/-- **Unified three-term linearization** of a degree-two Mahler relation (no `IsUnit`, no `μ⁻¹`,
works for all `q(0) ≠ 0`). -/
theorem SplitData.mahler_linear_three_term
    {P Q D A B f₀ f₁ f₂ f₀' f₂' : Lau n}
    (rel : f₀ * Q * mu sigma 1 Q + f₁ * P * mu sigma 1 Q + f₂ * P * mu sigma 1 P = 0)
    (hP : P = D * A) (hQ : mu sigma 1 Q = D * B) (h₀ : f₀ = A * f₀') (h₂ : f₂ = B * f₂')
    (ne : D * A * B ≠ 0) :
    f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D = 0 := by
  rw [hQ, hP, h₀, h₂, map_mul] at rel
  have e : D * A * B * (f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D) = 0 := by
    linear_combination rel
  exact (mul_eq_zero.mp e).resolve_left ne

/-- **Powers of a Pisot number of degree `≥ 2` are irrational.** (`q(0) ≠ 0` is needed:
`q = X (X - 2)` is Pisot for `β = 2`.) -/
theorem pisot_pow_irrational {q : ℤ[X]} (hP : IsPisotPoly q beta) (h0 : q.coeff 0 ≠ 0)
    (hdeg : 2 ≤ q.natDegree) : ∀ m : ℕ, 1 ≤ m → ∀ r : ℚ, beta ^ m ≠ (r : ℝ) := by
  intro m hm r hr
  have hirr : Irreducible (q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
      (irreducible_of_pisot hP h0)
  have qne : q.map (Int.castRingHom ℂ) ≠ 0 := (hP.1.map _).ne_zero
  have evC (z : ℂ) : (q.map (Int.castRingHom ℂ)).eval z = aeval z q := by
    rw [← algebraMap_int_eq, eval_map_algebraMap]
  have evQ (z : ℂ) : aeval z (q.map (Int.castRingHom ℚ)) = aeval z q := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have rootβ : aeval (beta : ℂ) q = 0 := by
    rw [← evC]
    exact (rootMultiplicity_pos qne).mp (by rw [hP.2.2.1]; norm_num)
  have hmin : q.map (Int.castRingHom ℚ) = minpoly ℚ (beta : ℂ) :=
    minpoly.eq_of_irreducible_of_monic hirr (by rw [evQ]; exact rootβ) (hP.1.map _)
  have hdvd : q.map (Int.castRingHom ℚ) ∣ X^m - C r := by
    rw [hmin]
    apply minpoly.dvd
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
    rw [sub_eq_zero]
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hr
  obtain ⟨z, hz, hzβ⟩ : ∃ z ∈ (q.map (Int.castRingHom ℂ)).roots, z ≠ (beta : ℂ) := by
    by_contra! h
    have hc : (q.map (Int.castRingHom ℂ)).roots.count (beta : ℂ) = (q.map (Int.castRingHom ℂ)).roots.card :=
      Multiset.count_eq_card.mpr fun x hx => (h x hx).symm
    rw [count_roots, hP.2.2.1, splits_iff_card_roots.1 (IsAlgClosed.splits _), hP.1.natDegree_map] at hc
    omega
  have hzq : aeval z q = 0 := by rw [← evC]; exact (mem_roots qne).mp hz
  have hzm : z ^ m = (r : ℂ) := by
    obtain ⟨s, hs⟩ := hdvd
    have h := congrArg (aeval z) hs
    rw [map_mul, evQ, hzq, zero_mul] at h
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast] at h
    exact sub_eq_zero.mp h
  have hzn : ‖z‖ < 1 := hP.2.2.2 z hz hzβ
  have hb0 : 0 < beta := zero_lt_one.trans hP.2.1
  have e : ‖z‖ ^ m = beta ^ m := by
    rw [← norm_pow, hzm, Complex.norm_ratCast, ← hr, abs_of_pos (pow_pos hb0 m)]
  have l1 : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hzn (by omega)
  have l2 : 1 < beta ^ m := one_lt_pow₀ hP.2.1 (by omega)
  linarith

theorem obsLen_add (ell : Fin n → ℝ) (v w : Fin n → ℤ) :
    observedLength ell (v + w) = observedLength ell v + observedLength ell w := by
  simp only [observedLength, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem obsLen_sub (ell : Fin n → ℝ) (v w : Fin n → ℤ) :
    observedLength ell (v - w) = observedLength ell v - observedLength ell w := by
  simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- **`ℓ` is injective on the Perron image.** -/
theorem SplitData.ell_inj_on_proj (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {v w : Fin n → ℤ}
    (hv : Dsp.P *ᵥ v = v) (hw : Dsp.P *ᵥ w = w)
    (e : observedLength ell v = observedLength ell w) : v = w := by
  have hx : (sigma.mat^n) *ᵥ (v - w) = 0 :=
    nil (v - w) (by rw [obsLen_sub, e, sub_self])
  have hP : Dsp.N • (v - w) = (sigma.mat^n) *ᵥ (Dsp.W *ᵥ (v - w)) := by
    rw [Matrix.mulVec_mulVec, ← Dsp.perron, Matrix.smul_mulVec, Matrix.mulVec_sub, hv, hw]
  exact sub_eq_zero.mp (perron_ghost_zero hb nil lengths Dsp.N0 hP hx)

theorem lau_support_nonempty {A : Lau n} (hA : A ≠ 0) : A.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h => hA (AddMonoidAlgebra.coeff_eq_zero.mp h)

/-- The top value of `φ` on the support. -/
noncomputable def topVal (phi : (Fin n → ℤ) → ℝ) (A : Lau n) (hA : A ≠ 0) : ℝ :=
  A.coeff.support.sup' (lau_support_nonempty hA) phi

/-- The largest exponent length. -/
noncomputable def maxLen (ell : Fin n → ℝ) (A : Lau n) (hA : A ≠ 0) : ℝ :=
  A.coeff.support.sup' (lau_support_nonempty hA) (observedLength ell)

/-- The smallest exponent length. -/
noncomputable def minLen (ell : Fin n → ℝ) (A : Lau n) (hA : A ≠ 0) : ℝ :=
  A.coeff.support.inf' (lau_support_nonempty hA) (observedLength ell)

theorem maxLen_eq (ell : Fin n → ℝ) (A : Lau n) (hA : A ≠ 0) :
    maxLen ell A hA = topVal (observedLength ell) A hA := rfl

theorem le_topVal (phi : (Fin n → ℤ) → ℝ) {A : Lau n} (hA : A ≠ 0) {u : Fin n → ℤ}
    (hu : u ∈ A.coeff.support) : phi u ≤ topVal phi A hA :=
  Finset.le_sup' phi hu

theorem exists_topVal (phi : (Fin n → ℤ) → ℝ) {A : Lau n} (hA : A ≠ 0) :
    ∃ v ∈ A.coeff.support, phi v = topVal phi A hA := by
  obtain ⟨v, hv, e⟩ := Finset.exists_mem_eq_sup' (lau_support_nonempty hA) phi
  exact ⟨v, hv, e.symm⟩

theorem topVal_eq_of (phi : (Fin n → ℤ) → ℝ) {A : Lau n} (hA : A ≠ 0) {c : ℝ}
    (le : ∀ u ∈ A.coeff.support, phi u ≤ c) {u : Fin n → ℤ} (hu : u ∈ A.coeff.support)
    (hc : phi u = c) : topVal phi A hA = c :=
  le_antisymm (Finset.sup'_le _ _ le) (by rw [← hc]; exact le_topVal phi hA hu)

theorem minLen_eq (ell : Fin n → ℝ) (A : Lau n) (hA : A ≠ 0) :
    minLen ell A hA = - topVal (fun v => - observedLength ell v) A hA := by
  apply le_antisymm
  · obtain ⟨v, hv, e⟩ := exists_topVal (fun v => - observedLength ell v) hA
    rw [← e, neg_neg]
    exact Finset.inf'_le (observedLength ell) hv
  · exact Finset.le_inf' _ _ fun u hu => by
      have := le_topVal (fun v => - observedLength ell v) hA hu
      beta_reduce at this
      linarith

/-- **Extremes add under products of `P`-fixed factors** (the extremizers are unique). -/
theorem SplitData.topVal_mul (Dsp : SplitData sigma) {phi : (Fin n → ℤ) → ℝ}
    (hadd : ∀ v w, phi (v + w) = phi v + phi w)
    (hinj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → phi v = phi w → v = w)
    {A B : Lau n} (fixA : Dsp.projLau A = A) (fixB : Dsp.projLau B = B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A * B ≠ 0) :
    topVal phi (A * B) hAB = topVal phi A hA + topVal phi B hB := by
  classical
  have suppA (w : Fin n → ℤ) (hw : w ∈ A.coeff.support) : Dsp.P *ᵥ w = w :=
    Dsp.projLau_support (by rw [fixA]; exact Finsupp.mem_support_iff.mp hw)
  have suppB (w : Fin n → ℤ) (hw : w ∈ B.coeff.support) : Dsp.P *ᵥ w = w :=
    Dsp.projLau_support (by rw [fixB]; exact Finsupp.mem_support_iff.mp hw)
  obtain ⟨a, ha, ea⟩ := exists_topVal phi hA
  obtain ⟨b, hb, eb⟩ := exists_topVal phi hB
  have uniq : UniqueAdd A.coeff.support B.coeff.support a b := by
    intro a' b' ha' hb' e
    have la := le_topVal phi hA ha'
    have lb := le_topVal phi hB hb'
    have s := congrArg phi e
    rw [hadd, hadd] at s
    have e1 : phi a' = phi a := by linarith
    have e2 : phi b' = phi b := by linarith
    exact ⟨hinj _ _ (suppA _ ha') (suppA _ ha) e1, hinj _ _ (suppB _ hb') (suppB _ hb) e2⟩
  have c := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd uniq
  refine topVal_eq_of phi hAB (u := a + b) ?_ ?_ ?_
  · intro u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset A B hu)
    rw [hadd]
    exact add_le_add (le_topVal phi hA hx) (le_topVal phi hB hy)
  · rw [Finsupp.mem_support_iff, c]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  · rw [hadd, ea, eb]

/-- A matrix injective on the Perron image moves coefficients of `P`-fixed polynomials. -/
theorem SplitData.mapMat_coeff (Dsp : SplitData sigma) (T : Matrix (Fin n) (Fin n) ℤ)
    (inj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → T *ᵥ v = T *ᵥ w → v = w)
    {A : Lau n} (fixA : Dsp.projLau A = A) {a : Fin n → ℤ} (ha : Dsp.P *ᵥ a = a) :
    (AddMonoidAlgebra.mapDomainRingHom ℤ T.mulVecLin.toAddMonoidHom A).coeff (T *ᵥ a) = A.coeff a := by
  have supp (w : Fin n → ℤ) (hw : A.coeff w ≠ 0) : Dsp.P *ᵥ w = w :=
    Dsp.projLau_support (by rw [fixA]; exact hw)
  exact Finsupp.mapDomain_apply' (f := fun v => T *ᵥ v) {w | Dsp.P *ᵥ w = w} A.coeff
    (fun w hw => supp w (Finsupp.mem_support_iff.mp hw)) (fun v hv w hw e => inj v w hv hw e) ha

theorem SplitData.mapMat_ne_zero (Dsp : SplitData sigma) (T : Matrix (Fin n) (Fin n) ℤ)
    (inj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → T *ᵥ v = T *ᵥ w → v = w)
    {A : Lau n} (fixA : Dsp.projLau A = A) (hA : A ≠ 0) :
    AddMonoidAlgebra.mapDomainRingHom ℤ T.mulVecLin.toAddMonoidHom A ≠ 0 := by
  obtain ⟨a, ha⟩ := lau_support_nonempty hA
  have fa : Dsp.P *ᵥ a = a := Dsp.projLau_support (by rw [fixA]; exact Finsupp.mem_support_iff.mp ha)
  intro h0
  have c := Dsp.mapMat_coeff T inj fixA fa
  rw [h0] at c
  exact Finsupp.mem_support_iff.mp ha (by simpa using c.symm)

theorem SplitData.mapMat_inj (Dsp : SplitData sigma) {phi : (Fin n → ℤ) → ℝ}
    (T : Matrix (Fin n) (Fin n) ℤ) {c : ℝ} (hc : 0 < c)
    (hT : ∀ v, Dsp.P *ᵥ v = v → phi (T *ᵥ v) = c * phi v)
    (hinj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → phi v = phi w → v = w) :
    ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → T *ᵥ v = T *ᵥ w → v = w := by
  intro v w hv hw e
  have e' := congrArg phi e
  rw [hT v hv, hT w hw] at e'
  exact hinj v w hv hw (mul_left_cancel₀ hc.ne' e')

/-- **A matrix scaling `φ` by `c > 0` on the Perron image scales the top value by `c`.** -/
theorem SplitData.topVal_mapMat (Dsp : SplitData sigma) {phi : (Fin n → ℤ) → ℝ}
    (T : Matrix (Fin n) (Fin n) ℤ) {c : ℝ} (hc : 0 < c)
    (hT : ∀ v, Dsp.P *ᵥ v = v → phi (T *ᵥ v) = c * phi v)
    (hinj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → phi v = phi w → v = w)
    {A : Lau n} (fixA : Dsp.projLau A = A) (hA : A ≠ 0)
    (hTA : AddMonoidAlgebra.mapDomainRingHom ℤ T.mulVecLin.toAddMonoidHom A ≠ 0) :
    topVal phi (AddMonoidAlgebra.mapDomainRingHom ℤ T.mulVecLin.toAddMonoidHom A) hTA =
      c * topVal phi A hA := by
  classical
  have supp (w : Fin n → ℤ) (hw : w ∈ A.coeff.support) : Dsp.P *ᵥ w = w :=
    Dsp.projLau_support (by rw [fixA]; exact Finsupp.mem_support_iff.mp hw)
  have co : (AddMonoidAlgebra.mapDomainRingHom ℤ T.mulVecLin.toAddMonoidHom A).coeff =
      Finsupp.mapDomain (fun v => T *ᵥ v) A.coeff := rfl
  obtain ⟨a, ha, ea⟩ := exists_topVal phi hA
  refine topVal_eq_of phi hTA (u := T *ᵥ a) ?_ ?_ ?_
  · intro u hu
    rw [co] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    rw [hT w (supp w hw)]
    exact mul_le_mul_of_nonneg_left (le_topVal phi hA hw) hc.le
  · rw [Finsupp.mem_support_iff, Dsp.mapMat_coeff T (Dsp.mapMat_inj T hc hT hinj) fixA (supp a ha)]
    exact Finsupp.mem_support_iff.mp ha
  · rw [hT a (supp a ha), ea]

theorem SplitData.mu_one_ne_zero (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {A : Lau n}
    (fixA : Dsp.projLau A = A) (hA : A ≠ 0) : mu sigma 1 A ≠ 0 :=
  Dsp.mapMat_ne_zero (sigma.mat^1)
    (Dsp.mapMat_inj (phi := observedLength ell) (sigma.mat^1) hb
      (fun v _ => length_pow lengths 1 v |>.trans (by rw [pow_one]))
      (fun v w hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw e)) fixA hA

theorem SplitData.maxLen_mul (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {A B : Lau n}
    (fixA : Dsp.projLau A = A) (fixB : Dsp.projLau B = B) (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A * B ≠ 0) :
    maxLen ell (A * B) hAB = maxLen ell A hA + maxLen ell B hB :=
  Dsp.topVal_mul (phi := observedLength ell) (obsLen_add ell) (fun _ _ hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw e)
    fixA fixB hA hB hAB

theorem SplitData.minLen_mul (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {A B : Lau n}
    (fixA : Dsp.projLau A = A) (fixB : Dsp.projLau B = B) (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A * B ≠ 0) :
    minLen ell (A * B) hAB = minLen ell A hA + minLen ell B hB := by
  rw [minLen_eq, minLen_eq, minLen_eq,
    Dsp.topVal_mul (phi := fun v => - observedLength ell v) (fun v w => by rw [obsLen_add]; ring)
      (fun v w hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw (neg_inj.mp e)) fixA fixB hA hB hAB]
  ring

theorem SplitData.maxLen_mu (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {A : Lau n}
    (fixA : Dsp.projLau A = A) (hA : A ≠ 0) (h1 : mu sigma 1 A ≠ 0) :
    maxLen ell (mu sigma 1 A) h1 = beta * maxLen ell A hA :=
  Dsp.topVal_mapMat (phi := observedLength ell) (sigma.mat^1) hb
    (fun v _ => length_pow lengths 1 v |>.trans (by rw [pow_one]))
    (fun v w hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw e) fixA hA h1

theorem SplitData.minLen_mu (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {A : Lau n}
    (fixA : Dsp.projLau A = A) (hA : A ≠ 0) (h1 : mu sigma 1 A ≠ 0) :
    minLen ell (mu sigma 1 A) h1 = beta * minLen ell A hA := by
  have t : topVal (fun v => - observedLength ell v) (mu sigma 1 A) h1 =
      beta * topVal (fun v => - observedLength ell v) A hA :=
    Dsp.topVal_mapMat (phi := fun v => - observedLength ell v) (sigma.mat^1) hb
      (fun v _ => by rw [length_pow lengths 1 v, pow_one]; ring)
      (fun v w hv hw e => Dsp.ell_inj_on_proj hb nil lengths hv hw (neg_inj.mp e)) fixA hA h1
  rw [minLen_eq, minLen_eq, t]
  ring

theorem maxLen_congr {A A' : Lau n} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    maxLen ell A hA = maxLen ell A' hA' := by subst h; rfl

theorem minLen_congr {A A' : Lau n} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    minLen ell A hA = minLen ell A' hA' := by subst h; rfl

theorem topVal_congr {phi : (Fin n → ℤ) → ℝ} {A A' : Lau n} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    topVal phi A hA = topVal phi A' hA' := by subst h; rfl

/-- **The extremes of `Q` from `μ₁Q = D B`**: `maxLen Q = β⁻¹(maxLen D + maxLen B)` and
`minLen Q = β⁻¹(minLen D + minLen B)`, on `P`-fixed factors (no `IsUnit`, no `μ⁻¹`). -/
theorem SplitData.extremes_of_mu_eq_mul (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {Q D B : Lau n}
    (fQ : Dsp.projLau Q = Q) (fD : Dsp.projLau D = D) (fB : Dsp.projLau B = B)
    (hQ0 : Q ≠ 0) (hD : D ≠ 0) (hB : B ≠ 0) (hQ : mu sigma 1 Q = D * B) :
    maxLen ell Q hQ0 = beta⁻¹ * (maxLen ell D hD + maxLen ell B hB) ∧
      minLen ell Q hQ0 = beta⁻¹ * (minLen ell D hD + minLen ell B hB) := by
  have h1 : mu sigma 1 Q ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fQ hQ0
  have hDB : D * B ≠ 0 := mul_ne_zero hD hB
  have mx := Dsp.maxLen_mu hb nil lengths fQ hQ0 h1
  have mn := Dsp.minLen_mu hb nil lengths fQ hQ0 h1
  rw [maxLen_congr hQ h1 hDB, Dsp.maxLen_mul hb nil lengths fD fB hD hB hDB] at mx
  rw [minLen_congr hQ h1 hDB, Dsp.minLen_mul hb nil lengths fD fB hD hB hDB] at mn
  constructor
  · rw [mx, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  · rw [mn, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- **The top of `a₁ μ₁D` is met by another term** of a unified three-term relation
`a₋ Q + a₀ D + a₁ μ₁D = 0` with `μ₁Q = D B` (works for all `q(0) ≠ 0`, no `IsUnit`). -/
theorem SplitData.three_term_top (Dsp : SplitData sigma) {phi : (Fin n → ℤ) → ℝ}
    (hb : 1 < beta) (hadd : ∀ v w, phi (v + w) = phi v + phi w)
    (hinj : ∀ v w, Dsp.P *ᵥ v = v → Dsp.P *ᵥ w = w → phi v = phi w → v = w)
    (hM : ∀ v, Dsp.P *ᵥ v = v → phi ((sigma.mat^1) *ᵥ v) = beta * phi v)
    {am a₀ a₁ D Q B : Lau n} (fm : Dsp.projLau am = am) (f₀ : Dsp.projLau a₀ = a₀)
    (f₁ : Dsp.projLau a₁ = a₁) (fD : Dsp.projLau D = D) (fQ : Dsp.projLau Q = Q)
    (fB : Dsp.projLau B = B) (hm : am ≠ 0) (h₀ : a₀ ≠ 0) (h₁ : a₁ ≠ 0)
    (hD : D ≠ 0) (hQ0 : Q ≠ 0) (hB : B ≠ 0) (hQ : mu sigma 1 Q = D * B)
    (rel : am * Q + a₀ * D + a₁ * mu sigma 1 D = 0) :
    topVal phi D hD * (beta - 1) ≤ topVal phi a₀ h₀ - topVal phi a₁ h₁ ∨
      topVal phi D hD * (beta - beta⁻¹) ≤
        topVal phi am hm + beta⁻¹ * topVal phi B hB - topVal phi a₁ h₁ := by
  have b0 : 0 < beta := zero_lt_one.trans hb
  have injM := Dsp.mapMat_inj (sigma.mat^1) b0 hM hinj
  have μD : mu sigma 1 D ≠ 0 := Dsp.mapMat_ne_zero (sigma.mat^1) injM fD hD
  have μQ : mu sigma 1 Q ≠ 0 := Dsp.mapMat_ne_zero (sigma.mat^1) injM fQ hQ0
  have tμ : topVal phi (mu sigma 1 D) μD = beta * topVal phi D hD :=
    Dsp.topVal_mapMat (sigma.mat^1) b0 hM hinj fD hD μD
  have hDB : D * B ≠ 0 := mul_ne_zero hD hB
  have tQ : topVal phi Q hQ0 = beta⁻¹ * (topVal phi D hD + topVal phi B hB) := by
    have t : topVal phi (mu sigma 1 Q) μQ = beta * topVal phi Q hQ0 :=
      Dsp.topVal_mapMat (sigma.mat^1) b0 hM hinj fQ hQ0 μQ
    have t' : topVal phi (mu sigma 1 Q) μQ = topVal phi D hD + topVal phi B hB := by
      rw [topVal_congr hQ μQ hDB, Dsp.topVal_mul hadd hinj fD fB hD hB hDB]
    rw [← t', t, ← mul_assoc, inv_mul_cancel₀ b0.ne', one_mul]
  have hX : a₁ * mu sigma 1 D ≠ 0 := mul_ne_zero h₁ μD
  have tX : topVal phi (a₁ * mu sigma 1 D) hX = topVal phi a₁ h₁ + beta * topVal phi D hD := by
    rw [Dsp.topVal_mul hadd hinj f₁ (Dsp.projLau_fix_mu fD 1) h₁ μD hX, tμ]
  obtain ⟨u, hu, eu⟩ := exists_topVal phi hX
  have sum : (am * Q).coeff u + (a₀ * D).coeff u + (a₁ * mu sigma 1 D).coeff u = 0 := by
    have h := congrArg (fun F : Lau n => F.coeff u) rel
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using h
  have xu := Finsupp.mem_support_iff.mp hu
  by_cases hZ : (a₀ * D).coeff u = 0
  · right
    have hYu : (am * Q).coeff u ≠ 0 := fun h => xu (by rw [h, hZ] at sum; simpa using sum)
    have hY : am * Q ≠ 0 := fun h => hYu (by rw [h]; simp)
    have l := le_topVal phi hY (Finsupp.mem_support_iff.mpr hYu)
    rw [Dsp.topVal_mul hadd hinj fm fQ hm hQ0 hY, tQ, eu, tX] at l
    have e : beta⁻¹ * (topVal phi D hD + topVal phi B hB) =
        beta⁻¹ * topVal phi D hD + beta⁻¹ * topVal phi B hB := mul_add _ _ _
    linear_combination l
  · left
    have hZ' : a₀ * D ≠ 0 := fun h => hZ (by rw [h]; simp)
    have l := le_topVal phi hZ' (Finsupp.mem_support_iff.mpr hZ)
    rw [Dsp.topVal_mul hadd hinj f₀ fD h₀ hD hZ', eu, tX] at l
    linarith

/-- **Unified `ℓ`-extreme-exponent confinement**: no `IsUnit`, no `μ⁻¹`; works for all `q(0) ≠ 0`
via `μ₁Q = D B`, so `maxLen Q = β⁻¹(maxLen D + maxLen B)`. -/
theorem SplitData.three_term_bounds (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {am a₀ a₁ D Q B : Lau n} (fm : Dsp.projLau am = am) (f₀ : Dsp.projLau a₀ = a₀)
    (f₁ : Dsp.projLau a₁ = a₁) (fD : Dsp.projLau D = D) (fQ : Dsp.projLau Q = Q)
    (fB : Dsp.projLau B = B) (hm : am ≠ 0) (h₀ : a₀ ≠ 0) (h₁ : a₁ ≠ 0)
    (hD : D ≠ 0) (hB : B ≠ 0) (hQ : mu sigma 1 Q = D * B)
    (rel : am * Q + a₀ * D + a₁ * mu sigma 1 D = 0) :
    maxLen ell D hD ≤ max ((maxLen ell a₀ h₀ - maxLen ell a₁ h₁) / (beta - 1))
        ((maxLen ell am hm + beta⁻¹ * maxLen ell B hB - maxLen ell a₁ h₁) / (beta - beta⁻¹)) ∧
      min ((minLen ell a₀ h₀ - minLen ell a₁ h₁) / (beta - 1))
        ((minLen ell am hm + beta⁻¹ * minLen ell B hB - minLen ell a₁ h₁) / (beta - beta⁻¹)) ≤
        minLen ell D hD := by
  have hb := expands
  have b0 : 0 < beta := zero_lt_one.trans hb
  have p1 : 0 < beta - 1 := sub_pos.mpr hb
  have p2 : 0 < beta - beta⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hb).trans hb)
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hQ
    exact mul_ne_zero hD hB hQ.symm
  have inj (v w : Fin n → ℤ) (hv : Dsp.P *ᵥ v = v) (hw : Dsp.P *ᵥ w = w)
      (e : observedLength ell v = observedLength ell w) : v = w :=
    Dsp.ell_inj_on_proj b0 nil lengths hv hw e
  have hM (v : Fin n → ℤ) (_ : Dsp.P *ᵥ v = v) :
      observedLength ell ((sigma.mat^1) *ᵥ v) = beta * observedLength ell v := by
    rw [length_pow lengths 1 v, pow_one]
  constructor
  · rcases Dsp.three_term_top hb (obsLen_add ell) inj hM fm f₀ f₁ fD fQ fB hm h₀ h₁ hD hQ0 hB
      hQ rel with h | h
    · exact le_max_of_le_left ((le_div_iff₀ p1).mpr h)
    · exact le_max_of_le_right ((le_div_iff₀ p2).mpr h)
  · rcases Dsp.three_term_top (phi := fun v => - observedLength ell v) hb
      (fun v w => by rw [obsLen_add]; ring) (fun v w hv hw e => inj v w hv hw (neg_inj.mp e))
      (fun v hv => by rw [hM v hv]; ring) fm f₀ f₁ fD fQ fB hm h₀ h₁ hD hQ0 hB hQ rel with h | h
    · refine min_le_of_left_le ((div_le_iff₀ p1).mpr ?_)
      rw [minLen_eq, minLen_eq, minLen_eq]
      linarith
    · refine min_le_of_right_le ((div_le_iff₀ p2).mpr ?_)
      rw [minLen_eq, minLen_eq, minLen_eq, minLen_eq]
      linarith

/-- **A dominated three-term relation has no nonzero `P`-fixed solution** (all `q(0) ≠ 0`). -/
theorem SplitData.three_term_zero_of_dom (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {am a₀ a₁ D Q B : Lau n} (fm : Dsp.projLau am = am) (f₀ : Dsp.projLau a₀ = a₀)
    (f₁ : Dsp.projLau a₁ = a₁) (fD : Dsp.projLau D = D) (fQ : Dsp.projLau Q = Q)
    (fB : Dsp.projLau B = B) (hm : am ≠ 0) (h₀ : a₀ ≠ 0) (h₁ : a₁ ≠ 0) (hB : B ≠ 0)
    (hQ : mu sigma 1 Q = D * B) (rel : am * Q + a₀ * D + a₁ * mu sigma 1 D = 0)
    (dom : max ((maxLen ell a₀ h₀ - maxLen ell a₁ h₁) / (beta - 1))
        ((maxLen ell am hm + beta⁻¹ * maxLen ell B hB - maxLen ell a₁ h₁) / (beta - beta⁻¹)) <
      min ((minLen ell a₀ h₀ - minLen ell a₁ h₁) / (beta - 1))
        ((minLen ell am hm + beta⁻¹ * minLen ell B hB - minLen ell a₁ h₁) / (beta - beta⁻¹))) :
    D = 0 := by
  by_contra hD
  obtain ⟨up, lo⟩ := Dsp.three_term_bounds expands nil lengths fm f₀ f₁ fD fQ fB hm h₀ h₁ hD hB
    hQ rel
  obtain ⟨v, hv⟩ := lau_support_nonempty hD
  have mm : minLen ell D hD ≤ maxLen ell D hD := (Finset.inf'_le _ hv).trans (Finset.le_sup' _ hv)
  linarith

end SplitThree

section TrapChain

/-! ## The trap chain

`trap_chain`: a real trap gives an explicit closed chain `Z = chain (W ++ y) D₀ - chain (y ++ W) D₀`,
`W = σᵈ(root)`, `y` the return subword, which is not slow (`not_slow` on the two-sheet family of
`return_family`). `infl_moment_killed`: every functional killing the slow closed moments kills
the moment of `inflⁿ Z` for every closed `Z`, since it is `c ℓ` on the Perron part
(`only_length`) and `ℓ` kills closed moments. So `m(inflⁿ Z_trap)` lies
in the slow closed span while `Z_trap` is not slow. -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- **The trap chain**: an explicit closed chain that is not slow. -/
theorem trap_chain (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (y : List (Fin n)) (D₀ : Fin n → ℤ),
      bd (chain (sigma.iter d root ++ y) D₀ - chain (y ++ sigma.iter d root) D₀) = 0 ∧
      ¬ Slow sigma ell (chain (sigma.iter d root ++ y) D₀ - chain (y ++ sigma.iter d root) D₀) := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,_,hP,hQ,ne,F⟩ := return_family (R := fun a b : Fin n => a = b) lengths hb
    (fun _ => rfl) (fun _ _ h => h.symm) trap (fun a ha z l => trap.noncoin a ha ⟨l,z⟩) o ho real
  refine ⟨d, root, ?_⟩
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter d root = W := ⟨_,rfl⟩
  revert i j r s
  rw [hW]
  intro i j r s _ hP hQ
  simp only [List.get_eq_getElem] at hP hQ
  have word (a b : ℕ) (h : a ≤ b) : cut W b - cut W a = ab ((W.take b).drop a) := by
    have e : W.take b = W.take a ++ (W.take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a (W.take b)]
      rw [List.take_take, min_eq_left h]
    unfold cut
    conv_lhs => rw [e]
    rw [ab_append]; abel
  rcases le_total r.1 s.1 with rs | rs
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take s).drop r := ⟨_,rfl⟩
    have δ : cut W s - cut W r = ab y := by rw [hy]; exact word _ _ rs
    refine ⟨y, 0, ?_, fun slow => ?_⟩
    · rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    refine not_slow lengths expands ne F (u₁ := W++y) (u₂ := y++W) (D₀ := 0)
      ⟨i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨y.length+j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      slow
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append_of_le_length i.2.le]
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+j.1) (by omega), show y.length+j.1-y.length = j.1 by omega, ab_append, add_comm]
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take r).drop s := ⟨_,rfl⟩
    have δ : cut W s - cut W r = -ab y := by rw [hy, ← word _ _ rs]; abel
    refine ⟨y, -ab y, ?_, fun slow => ?_⟩
    · rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    have slow' := slow.smul lengths hb.le (-1)
    rw [neg_one_smul, neg_sub] at slow'
    refine not_slow lengths expands ne F (u₁ := y++W) (u₂ := W++y) (D₀ := -ab y)
      ⟨y.length+i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      slow'
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+i.1) (by omega), show y.length+i.1-y.length = i.1 by omega, ab_append]
        abel
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append_of_le_length j.2.le, add_comm]

/-- **Killing functionals kill the moment of `inflⁿ Z`** for every closed `Z`. -/
theorem infl_moment_killed (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0)
    {Z : Fin n → Lau n} (closed : bd Z = 0) : ∑ a, φ a * moment ell (infl sigma n Z) a = 0 := by
  obtain ⟨c, perron⟩ := only_length pisot lengths φ kill
  have e (a : Fin n) : observedLength φ ((sigma.mat^n) *ᵥ Pi.single a 1) = c * beta^n * ell a := by
    have h := perron (Pi.single a 1)
    have split : ∀ E : Fin n → ℤ, observedLength (φ - c • ell) E = observedLength φ E - c * observedLength ell E := by
      intro E
      simp only [observedLength, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [split, length_pow lengths, length_single, sub_eq_zero] at h
    rw [h]; ring
  rw [moment_infl lengths n closed φ]
  simp only [e]
  have s : ∑ a, c * beta^n * ell a * moment ell Z a = c * beta^n * ∑ a, ell a * moment ell Z a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [s, moment_len ell closed, mul_zero, mul_zero]

end TrapChain

section SplitChainProof

open Matrix Subst Polynomial

/-- **The split no-trap chain.** -/
theorem no_real_trap_split_chain {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : sigma.mat.det = 0 → SplitData sigma)
    (higher : sigma.mat.det = 0 → ∀ Dsp : SplitData sigma,
      (∀ κ : Fin (p+1) → ℝ, (∀ x, observedLength κ (Dsp.P *ᵥ x) = observedLength κ x) →
        (∀ G, (sigma.mat^(p+1)) *ᵥ G = 0 → observedLength κ G = 0) ∧
        ∀ z : Fin (p+1) → ℤ, (∀ x, observedLength κ ((sigma.mat^(p+1)) *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
          (Dsp.N : ℝ) • κ = fun a => (((z ᵥ* Dsp.W) a : ℤ) : ℝ)) →
      ∀ {k : ℕ} {q : ℤ[X]}, sigma.mat.charpoly = X^k * q → q.coeff 0 ≠ 0 → 2 ≤ q.natDegree →
      (∀ κ : Fin (p+1) → ℝ, (∀ x, observedLength κ (Dsp.P *ᵥ x) = observedLength κ x) →
        ∀ z : Fin (p+1) → ℤ, (∀ x, observedLength κ (sigma.mat *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
          (q.coeff 0 : ℝ) • κ = fun a => (((z ᵥ* (aeval sigma.mat (-q.divX) * Dsp.P)) a : ℤ) : ℝ)) →
      ∀ ψ : Fin (p+1) → ℝ, ψ ≠ 0 → (∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) →
        (∀ D, observedLength ψ ((sigma.mat^(p+1)) *ᵥ D) = 0) →
        (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) →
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
            ¬ Slow sigma ell (infl sigma 1 (chain up 0 - chain um 0)) ∧
            ∀ g h : Lau (p+1), Dsp.projLau g = g → Dsp.projLau h = h → g ≠ 0 →
              Slow sigma ell (g • infl sigma 1 (chain up 0 - chain um 0) - h • (chain up 0 - chain um 0)) →
              ∀ (d : ℕ) (f : Fin (d+1) → Lau (p+1)), (∀ j, Dsp.projLau (f j) = f j) →
                ∑ j : Fin (d+1), f j • Dsp.projChain (infl sigma j.1 (chain up 0 - chain um 0)) = 0 →
                h ≠ 0 ∧ ∑ j : Fin (d+1), f j * muTail sigma g j.1 d * muProd sigma h j.1 = 0) →
        ∀ Z : Fin (p+1) → Lau (p+1), bd Z = 0 → ¬ Slow sigma ell Z →
        (∀ φ : Fin (p+1) → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
          ∑ a, φ a * moment ell (infl sigma (p+1) Z) a = 0) →
        False)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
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
      refine higher det Dsp (fun κ peak => (Dsp.dual_no_gp_peaks (zero_lt_one.trans pisot.2.1) (ghosts_die pisot lengths) lengths).2.2.2.2 κ peak) hpq hq0
        (by omega) (Dsp.q0_peaks hpq hq0).2.2.2 ψ ne neutral perron kill L hL
        (trap_two_sheets lengths (zero_lt_one.trans pisot.2.1) trap o ho real L.lo L.hi L.S L.F L.largest)
        (fun hk => ?_) _ closed notSlow (fun φ kφ => infl_moment_killed pisot lengths φ kφ closed)
      subst hk
      have hpq1 : sigma.mat.charpoly = X * q := by rw [hpq, pow_one]
      obtain ⟨G₀, ψZ, c, hQ, one, ψM, MG, hψ⟩ := split_outer_of_k_eq_one Dsp hpq1 hq0 det ψ perron
      have c0 : c ≠ 0 := by
        rintro rfl
        exact ne (by rw [hψ, zero_smul])
      exact ⟨loop_sums_of_k_eq_one pisot.2.1 (ghosts_die pisot lengths) lengths Dsp hQ hψ c0 L hL, G₀, ψZ, c, hQ, one, ψM, MG, hψ, c0,
        fun X hX sX => psiMoment_zero_of_slow (zero_lt_one.trans pisot.2.1) (ghosts_die pisot lengths) lengths Dsp hQ MG hψ c0 kill hX sX,
        fun M slowAt a₀ a₁ low gap high A₀ A₁ =>
          (charge_vec_eq pisot.2.1 (ghosts_die pisot lengths) lengths L Dsp hQ MG hψ c0 hL.1 kill slowAt low gap high A₀ A₁).2,
        by
          obtain ⟨up, um, diff, bdI, nS, nSI⟩ := ghost_cycle 0 (zero_lt_one.trans pisot.2.1) lengths MG one hψ c0 kill
          exact ⟨up, um, diff, bdI, nS, nSI, fun g h fg fh g0 sl d f ff rel =>
            Dsp.ghost_mahler_zero (zero_lt_one.trans pisot.2.1) (ghosts_die pisot lengths) lengths fg fh g0 nS sl f ff rel⟩⟩
  · exact no_real_trap_all pisot lengths (fun h => absurd h det) trap o ho real

end SplitChainProof

end PisotSpec.SplitSlow

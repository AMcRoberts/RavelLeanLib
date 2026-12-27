import Foundations.Substitutions.Dynamics.WedgeRigidity
import Foundations.Substitutions.Dynamics.TileStates

/-!
# Balance-point rigidity, coboundary-free ghost cycles, and the exact `L²` transfer matrix

This module extends `WedgeRigidity` for split Pisot substitutions (`charpoly M = X * q`,
`q(0) ≠ 0`, `p ≥ 2`, `n = p + 1`, all `q(0)` unit or non-unit, no primitivity or irreducibility
assumptions on `σ`, no fixed dimension `n`).

## Main results

1. **Section 1 — Coboundary-free ghost-cycle rigidity (`ghost_cycle_band`, `s_diameter_le_ghost`):**
   * For any projected cycle `Γ` (`bdRow Dsp ⬝ᵥ projChain Γ = 0`) and any `m : ℕ`,
     `muProd sigma D.s m * mu sigma m (θ ⬝ᵥ projChain Γ) = θ ⬝ᵥ projChain (infl sigma m Γ)`
     with **no `w₀` coboundary factor** on the left.
   * For an explicit ghost-realizing word pair `(U, V)` with `ab U - ab V = G₀` (`M G₀ = 0`,
     `ψZ ⬝ᵥ G₀ = 1`), `h₀ := θ ⬝ᵥ projChain (chain U 0 - chain V 0)` has `aug h₀ = m₀ ≠ 0`,
     uniformly bounded coefficients `|coeff v (P_m * μ_m h₀)| ≤ M₀`, exact `O(β^m)` bounds
     for both `L¹` and `L²`, and forces the sharp support-diameter bound
     `(topVal s - minLen s) / (β - 1) ≤ len ell U`.

2. **Section 2 — Pisot tube `L²` lower bound and exact balance-point transfer matrix (`all_p_s_l2_lower_bound`, `l2Sq_muProd_mul_eq_transfer`):**
   * Every `v ∈ supp(P_m)` lies in the Pisot tube of length `O(β^m)` along `observedLength ell`
     and uniform radius `R_s` along the contracting map `H` of `DigitOccupancy.full_split`,
     giving `card (supp P_m) ≤ C_tube * β^m` and hence `c₀ * β^m ≤ l2Sq (muProd sigma D.s m)`.
   * On any finite target set `K ⊂ Λ_P`, every transition path `d_0 = 0, ..., d_m ∈ K` with
     `M *ᵥ d_{r+1} - d_r ∈ supp(normSqLau s)` stays inside a **fixed finite balance box** `B_K`
     independent of `m` (expansion running backwards along `observedLength ell` cancels contraction
     running forwards along `H`). The resulting finite integer matrix `T_s : Matrix B_K B_K ℤ`
     computes `l2Sq (P_m * μ_m F)` exactly at every level `m`, with zero denominators for all
     `q(0) ≠ 0`.

3. **Section 3 — Cancelled volume split and iterated adjoint law (`iterated_adjoint_law`, `slow_class_R_split`):**
   * `μ_m(θ) ᵥ* adj(A_{P, m}) = R_m • (θ - G_1(m) • w_P)` at every level `m` (`R_m = ∏_{r<m} μ_r r`).
   * Cancelling `muProd sigma D.s m ≠ 0` from `trap_volume_split` directly couples `R_m` to
     the `(p - 1)`-arity slow class volume.
-/

open Matrix Polynomial

namespace PisotSpec.BalanceRigidity

open Subst PisotSpec PisotSpec.SplitSlow PisotSpec.SupportGeometry
open PisotSpec.SkewRigidity PisotSpec.HeightDerivative PisotSpec.WedgeRigidity
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

/-! ## Section 1. Coboundary-free ghost-cycle rigidity -/

section GhostCycle

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- Iterated projected inflation matrix action:
`projChain (infl sigma m X) = projSubLauIter Dsp m *ᵥ (fun b => mu sigma m (projChain X b))`. -/
theorem projChain_infl_iter_eq_mulVec (Dsp : SplitData sigma)
    {G₀ ψZ : Fin (p + 1) → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) (X : Fin (p + 1) → Lau (p + 1)) (m : ℕ) :
    Dsp.projChain (infl sigma m X) =
      projSubLauIter Dsp m *ᵥ (fun b => mu sigma m (Dsp.projChain X b)) := by
  induction m with
  | zero =>
    funext a
    simp only [projSubLauIter_zero, Matrix.one_mulVec, mu_zero_level]
    have h0 : infl sigma 0 X = X := infl_zero_level (sigma := sigma) X
    rw [h0]
  | succ m ih =>
    have hcomp : infl sigma (m + 1) X = infl sigma 1 (infl sigma m X) := by
      rw [← infl_comp]
    funext a
    rw [hcomp, projChain_infl_one_eq_mulVec Dsp hQ MG (infl sigma m X) a, ih]
    simp only [projSubLauIter_succ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply]
    calc ∑ b, projSubLau Dsp a b * mu sigma 1 (∑ c, projSubLauIter Dsp m b c * mu sigma m (Dsp.projChain X c))
        = ∑ b, ∑ c, projSubLau Dsp a b * (mu sigma 1 (projSubLauIter Dsp m b c) *
            mu sigma (m + 1) (Dsp.projChain X c)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_mul, mu_comp]
      _ = ∑ c, ∑ b, (projSubLau Dsp a b * mu sigma 1 (projSubLauIter Dsp m b c)) *
            mu sigma (m + 1) (Dsp.projChain X c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c, (∑ b, projSubLau Dsp a b * mu sigma 1 (projSubLauIter Dsp m b c)) *
            mu sigma (m + 1) (Dsp.projChain X c) := by
          exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm

/-- `bdRow ⬝ᵥ projChain (infl sigma m Γ) = 0` for every projected cycle `Γ` and every `m : ℕ`. -/
theorem bdRow_dotProduct_projChain_infl (Dsp : SplitData sigma)
    {G₀ ψZ : Fin (p + 1) → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) {Γ : Fin (p + 1) → Lau (p + 1)}
    (hΓ : bdRow Dsp ⬝ᵥ Dsp.projChain Γ = 0) (m : ℕ) :
    bdRow Dsp ⬝ᵥ Dsp.projChain (infl sigma m Γ) = 0 := by
  have hrow : ∀ k : ℕ, bdRow Dsp ᵥ* projSubLauIter Dsp k = fun b => mu sigma k (bdRow Dsp b) := by
    intro k
    induction k with
    | zero =>
      funext b
      simp [projSubLauIter_zero, mu_zero_level]
    | succ k ih =>
      rw [projSubLauIter_succ, ← Matrix.vecMul_vecMul]
      have h1 : bdRow Dsp ᵥ* projSubLau Dsp = fun b => mu sigma 1 (bdRow Dsp b) := by
        funext b
        have h := projLau_bd_row_projSubLau Dsp b
        simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
      rw [h1]
      funext b
      have hmap : (fun a => mu sigma 1 (bdRow Dsp a)) ᵥ*
          (projSubLauIter Dsp k).map (mu sigma 1) =
          fun c => mu sigma 1 ((bdRow Dsp ᵥ* projSubLauIter Dsp k) c) := by
        funext c
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul]
      rw [congrFun hmap b, ih, mu_comp]
  rw [projChain_infl_iter_eq_mulVec Dsp hQ MG Γ m, Matrix.dotProduct_mulVec, hrow m]
  have e : (fun b => mu sigma m (bdRow Dsp b)) ⬝ᵥ (fun b => mu sigma m (Dsp.projChain Γ b)) =
      mu sigma m (bdRow Dsp ⬝ᵥ Dsp.projChain Γ) := by
    simp only [dotProduct, map_sum, map_mul]
  rw [e, hΓ, map_zero]

/-- **Coboundary-free projected cycle eigen-identity:** for any `Γ` with
`bdRow Dsp ⬝ᵥ projChain Γ = 0` and any eigen-row `(θ - Γ_top • bdRow Dsp) ᵥ* A_P = s • μ₁(θ)`,
`muProd sigma s m * mu sigma m (θ ⬝ᵥ projChain Γ) = θ ⬝ᵥ projChain (infl sigma m Γ)` for all `m`. -/
theorem projected_cycle_eigen (Dsp : SplitData sigma)
    {G₀ ψZ : Fin (p + 1) → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) {s Γ_top : Lau (p + 1)} {θ : Fin (p + 1) → Lau (p + 1)}
    (heig : (θ - Γ_top • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (θ b)))
    {Γ : Fin (p + 1) → Lau (p + 1)} (hΓ : bdRow Dsp ⬝ᵥ Dsp.projChain Γ = 0) (m : ℕ) :
    muProd sigma s m * mu sigma m (θ ⬝ᵥ Dsp.projChain Γ) =
      θ ⬝ᵥ Dsp.projChain (infl sigma m Γ) := by
  have hiter := wedge_eigen_iter Dsp heig m
  dsimp only at hiter
  set G₁ : Lau (p + 1) := ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j Γ_top
  have hdot := congrArg (fun r => r ⬝ᵥ (fun b => mu sigma m (Dsp.projChain Γ b))) hiter
  rw [← Matrix.dotProduct_mulVec, ← projChain_infl_iter_eq_mulVec Dsp hQ MG Γ m] at hdot
  have hbd0 := bdRow_dotProduct_projChain_infl Dsp hQ MG hΓ m
  have hlhs : (θ - G₁ • bdRow Dsp) ⬝ᵥ Dsp.projChain (infl sigma m Γ) =
      θ ⬝ᵥ Dsp.projChain (infl sigma m Γ) := by
    rw [sub_dotProduct, smul_dotProduct, hbd0, smul_zero, sub_zero]
  have hrhs : (muProd sigma s m • (fun b => mu sigma m (θ b))) ⬝ᵥ
      (fun b => mu sigma m (Dsp.projChain Γ b)) =
      muProd sigma s m * mu sigma m (θ ⬝ᵥ Dsp.projChain Γ) := by
    rw [smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [dotProduct, map_sum, map_mul]
  rw [hlhs, hrhs] at hdot
  exact hdot.symm

/-- Build an explicit word `U` with abelianization `fun a => (v a).toNat`. -/
def wordOfVec {n : ℕ} (v : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun a => List.replicate (v a) a

theorem ab_wordOfVec {n : ℕ} (v : Fin n → ℕ) (a : Fin n) :
    ab (wordOfVec v) a = (v a : ℤ) := by
  unfold ab wordOfVec
  have hcount : ∀ l : List (Fin n), l.Nodup →
      ((l.flatMap fun b => List.replicate (v b) b).count a) = if a ∈ l then v a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b rest ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
      by_cases hab : a = b
      · subst hab
        have hnot : a ∉ rest := hl.1
        simp [hnot]
      · have hne : (b == a) = false := beq_false_of_ne (Ne.symm hab)
        simp [hne, hab]
  rw [hcount (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- Split any integer vector `G₀` into two explicit words `U, V` with `ab U - ab V = G₀`
and `ab U a = max (G₀ a) 0`. -/
theorem exists_words_sub_eq {n : ℕ} (G₀ : Fin n → ℤ) :
    ∃ U V : List (Fin n), ab U - ab V = G₀ ∧ ∀ a, ab U a = max (G₀ a) 0 := by
  let U := wordOfVec (fun a => (G₀ a).toNat)
  let V := wordOfVec (fun a => (-G₀ a).toNat)
  refine ⟨U, V, ?_, ?_⟩
  · funext a
    simp only [Pi.sub_apply, U, V, ab_wordOfVec]
    omega
  · intro a
    simp only [U, ab_wordOfVec]
    omega

private theorem obs_proj_eq {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) (v : Fin n → ℤ) :
    observedLength ell (Dsp.P *ᵥ v) = observedLength ell v := by
  have h1 : observedLength ell ((sigma.mat ^ n) *ᵥ ((1 - Dsp.P) *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_mulVec, Dsp.ghost, Matrix.zero_mulVec, obs_zero]
  rw [ell_pow_hom lengths n] at h1
  have h2 : observedLength ell ((1 - Dsp.P) *ᵥ v) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (pow_pos hb n).ne'
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, obsLen_sub] at h2
  linarith

private theorem projLau_supp_fixed {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    {f : Lau n} (ff : Dsp.projLau f = f) {v : Fin n → ℤ} (hv : v ∈ f.coeff.support) :
    Dsp.P *ᵥ v = v := by
  rw [← ff] at hv
  have hmap : (Dsp.projLau f).coeff = Finsupp.mapDomain (fun u => Dsp.P *ᵥ u) f.coeff := rfl
  rw [hmap] at hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  rw [Matrix.mulVec_mulVec, Dsp.idem]

/-- Uniform `L^∞` coefficient bound along any word tiling with disjoint `ℓ`-strips. -/
theorem word_tiling_coeff_le {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {θ : Fin n → Lau n} {α M : ℝ} (hM0 : 0 ≤ M)
    (hθ_supp : ∀ a v, v ∈ (θ a).coeff.support →
      α < observedLength ell v ∧ observedLength ell v ≤ ell a + α)
    (hθ_inf : ∀ a v, |((θ a).coeff v : ℝ)| ≤ M)
    (w : List (Fin n)) (D : Fin n → ℤ) (v : Fin n → ℤ) :
    |((∑ a : Fin n, θ a * Dsp.projLau (chain w D a)).coeff v : ℝ)| ≤ M := by
  induction w generalizing D with
  | nil =>
    simp [chain, hM0]
  | cons c rest ih =>
    have hsplit : ∑ a : Fin n, θ a * Dsp.projLau (chain (c :: rest) D a) =
        mon (Dsp.P *ᵥ D) * θ c +
          ∑ a : Fin n, θ a * Dsp.projLau (chain rest (D + Pi.single c 1) a) := by
      have hc : ∀ a, chain (c :: rest) D a =
          (Pi.single c (mon D) : Fin n → Lau n) a + chain rest (D + Pi.single c 1) a := fun a => by
        simp [chain]
      simp_rw [hc, map_add, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · rw [Pi.single_eq_same, Dsp.projLau_mon, mul_comm]
      · intro a _ hne; rw [Pi.single_eq_of_ne hne, map_zero, mul_zero]
      · simp
    rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    set S₁ : Lau n := mon (Dsp.P *ᵥ D) * θ c
    set S₂ : Lau n := ∑ a : Fin n, θ a * Dsp.projLau (chain rest (D + Pi.single c 1) a)
    have hobsP : observedLength ell (Dsp.P *ᵥ D) = observedLength ell D :=
      obs_proj_eq hb lengths Dsp D
    have hS₁ : ∀ u ∈ S₁.coeff.support,
        observedLength ell D + α < observedLength ell u ∧
          observedLength ell u ≤ observedLength ell D + ell c + α := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := support_mon_mul hu
      obtain ⟨h1, h2⟩ := hθ_supp c z hz
      rw [obsLen_add, hobsP]; exact ⟨by linarith, by linarith⟩
    have hS₂ : ∀ u ∈ S₂.coeff.support,
        observedLength ell D + ell c + α < observedLength ell u := by
      intro u hu
      obtain ⟨h1, -⟩ := (word_tiling_sum_disjoint_norms hb lengths Dsp hθ_supp rest
        (D + Pi.single c 1)).1 u hu
      rw [obsLen_add, obs_single] at h1; exact h1
    by_cases hv1 : v ∈ S₁.coeff.support
    · have hv2 : S₂.coeff v = 0 := by
        by_contra hne
        have hlt := hS₂ v (Finsupp.mem_support_iff.mpr hne)
        have hle := (hS₁ v hv1).2
        linarith
      rw [hv2, add_zero]
      have hcm : S₁.coeff v = (θ c).coeff (v - Dsp.P *ᵥ D) := by
        have := PisotSpec.WedgeRigidity.coeff_mon_mul (Dsp.P *ᵥ D) (θ c) (v - Dsp.P *ᵥ D)
        simpa [S₁, add_sub_cancel] using this
      rw [hcm]
      exact hθ_inf c (v - Dsp.P *ᵥ D)
    · have h10 : S₁.coeff v = 0 := Finsupp.notMem_support_iff.mp hv1
      rw [h10, zero_add]
      exact ih (D + Pi.single c 1)

/-- `l2Sq f ≤ M * l1Norm f` when every coefficient of `f` has `|coeff v| ≤ M`. -/
theorem l2Sq_le_mul_l1Norm {n : ℕ} {f : Lau n} {M : ℝ} (hM : ∀ v, |(f.coeff v : ℝ)| ≤ M) :
    l2Sq f ≤ M * l1Norm f := by
  unfold l2Sq l1Norm wt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : (f.coeff v : ℝ) ^ 2 = |(f.coeff v : ℝ)| * |(f.coeff v : ℝ)| := by
    rw [← sq_abs, sq]
  rw [h1, mul_one]
  exact mul_le_mul_of_nonneg_right (hM v) (abs_nonneg _)

/-- Every nonzero Laurent polynomial has a minimal-`ℓ` and a maximal-`ℓ` monomial. -/
theorem exists_min_max_ell_of_ne_zero {f : Lau (p + 1)} (hf : f ≠ 0) :
    (∃ umin ∈ f.coeff.support, ∀ v ∈ f.coeff.support, observedLength ell umin ≤ observedLength ell v) ∧
    (∃ umax ∈ f.coeff.support, ∀ v ∈ f.coeff.support, observedLength ell v ≤ observedLength ell umax) := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hf (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨umin, humin, hmin⟩ := Finset.exists_min_image f.coeff.support (observedLength ell) hne
  obtain ⟨umax, humax, hmax⟩ := Finset.exists_max_image f.coeff.support (observedLength ell) hne
  exact ⟨⟨umin, humin, hmin⟩, ⟨umax, humax, hmax⟩⟩

private theorem eq_of_obs_eq_of_projLau (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {f : Lau (p + 1)} (ff : Dsp.projLau f = f) {u v : Fin (p + 1) → ℤ}
    (hu : u ∈ f.coeff.support) (hv : v ∈ f.coeff.support)
    (hobs : observedLength ell u = observedLength ell v) : u = v :=
  Dsp.ell_inj_on_proj hb nil lengths (projLau_supp_fixed Dsp ff hu) (projLau_supp_fixed Dsp ff hv) hobs

/-- In the image of `Dsp.projLau`, `observedLength ell` is injective on `supp f`, so the extreme
monomial of a product `f * g` is the sum of the extreme monomials and NEVER cancels! -/
theorem min_ell_mul_mem_support (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {f g : Lau (p + 1)} (ff : Dsp.projLau f = f)
    {uf ug : Fin (p + 1) → ℤ}
    (huf : uf ∈ f.coeff.support) (hminf : ∀ u ∈ f.coeff.support, observedLength ell uf ≤ observedLength ell u)
    (hug : ug ∈ g.coeff.support) (hming : ∀ v ∈ g.coeff.support, observedLength ell ug ≤ observedLength ell v) :
    uf + ug ∈ (f * g).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hterm : ∀ u ∈ f.coeff.support,
      (g.coeff.sum fun v b => if u + v = uf + ug then f.coeff u * b else 0) =
        if u = uf then f.coeff uf * g.coeff ug else 0 := by
    intro u hu
    rw [Finsupp.sum]
    by_cases huf_eq : u = uf
    · subst huf_eq
      rw [if_pos rfl, Finset.sum_eq_single ug]
      · simp
      · intro v _ hne
        simp [show u + v ≠ u + ug from fun h => hne (add_left_cancel h)]
      · intro hnot; exact absurd hug hnot
    · rw [if_neg huf_eq]
      refine Finset.sum_eq_zero fun v hv => ?_
      split_ifs with hsum
      · exfalso
        have hobs : observedLength ell u + observedLength ell v =
            observedLength ell uf + observedLength ell ug := by
          rw [← obsLen_add, ← obsLen_add, hsum]
        have hu_eq : observedLength ell u = observedLength ell uf := by
          linarith [hminf u hu, hming v hv]
        exact huf_eq (eq_of_obs_eq_of_projLau hb nil lengths Dsp ff hu huf hu_eq)
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' f.coeff.support uf, if_pos huf]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp huf) (Finsupp.mem_support_iff.mp hug)

theorem max_ell_mul_mem_support (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {f g : Lau (p + 1)} (ff : Dsp.projLau f = f)
    {uf ug : Fin (p + 1) → ℤ}
    (huf : uf ∈ f.coeff.support) (hmaxf : ∀ u ∈ f.coeff.support, observedLength ell u ≤ observedLength ell uf)
    (hug : ug ∈ g.coeff.support) (hmaxg : ∀ v ∈ g.coeff.support, observedLength ell v ≤ observedLength ell ug) :
    uf + ug ∈ (f * g).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hterm : ∀ u ∈ f.coeff.support,
      (g.coeff.sum fun v b => if u + v = uf + ug then f.coeff u * b else 0) =
        if u = uf then f.coeff uf * g.coeff ug else 0 := by
    intro u hu
    rw [Finsupp.sum]
    by_cases huf_eq : u = uf
    · subst huf_eq
      rw [if_pos rfl, Finset.sum_eq_single ug]
      · simp
      · intro v _ hne
        simp [show u + v ≠ u + ug from fun h => hne (add_left_cancel h)]
      · intro hnot; exact absurd hug hnot
    · rw [if_neg huf_eq]
      refine Finset.sum_eq_zero fun v hv => ?_
      split_ifs with hsum
      · exfalso
        have hobs : observedLength ell u + observedLength ell v =
            observedLength ell uf + observedLength ell ug := by
          rw [← obsLen_add, ← obsLen_add, hsum]
        have hu_eq : observedLength ell u = observedLength ell uf := by
          linarith [hmaxf u hu, hmaxg v hv]
        exact huf_eq (eq_of_obs_eq_of_projLau hb nil lengths Dsp ff hu huf hu_eq)
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' f.coeff.support uf, if_pos huf]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp huf) (Finsupp.mem_support_iff.mp hug)

theorem projLau_mu_fix (Dsp : SplitData sigma) {f : Lau (p + 1)} (ff : Dsp.projLau f = f) (k : ℕ) :
    Dsp.projLau (mu sigma k f) = mu sigma k f :=
  Dsp.projLau_fix_mu ff k

theorem projLau_muProd_fix (Dsp : SplitData sigma) {s : Lau (p + 1)} (fs : Dsp.projLau s = s)
    (m : ℕ) : Dsp.projLau (muProd sigma s m) = muProd sigma s m := by
  induction m with
  | zero => simp [muProd]
  | succ m ih =>
    rw [muProd_succ, map_mul, ih, projLau_mu_fix Dsp fs m]

/-- `mu sigma m f` preserves membership of every support point (when `projLau f = f`). -/
theorem mu_min_max_ell (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {f : Lau (p + 1)} (ff : Dsp.projLau f = f) {u₀ : Fin (p + 1) → ℤ}
    (hu₀ : u₀ ∈ f.coeff.support) (m : ℕ) :
    (sigma.mat ^ m) *ᵥ u₀ ∈ (mu sigma m f).coeff.support := by
  rw [Finsupp.mem_support_iff, mu_coeff]
  have hinj : Set.InjOn (fun v => (sigma.mat ^ m) *ᵥ v) (f.coeff.support : Set (Fin (p + 1) → ℤ)) := by
    intro x hx y hy hxy
    simp only at hxy
    have hobs : observedLength ell ((sigma.mat ^ m) *ᵥ (x - y)) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self, obs_zero]
    rw [ell_pow_hom lengths m] at hobs
    have hdiff0 : observedLength ell (x - y) = 0 :=
      (mul_eq_zero.mp hobs).resolve_left (pow_pos hb m).ne'
    rw [obsLen_sub] at hdiff0
    exact eq_of_obs_eq_of_projLau hb nil lengths Dsp ff hx hy (sub_eq_zero.mp hdiff0)
  rw [Finsupp.mapDomain_apply' (f.coeff.support : Set (Fin (p + 1) → ℤ)) f.coeff
    (fun _ h => h) hinj hu₀]
  exact Finsupp.mem_support_iff.mp hu₀

/-- Extreme `ℓ`-values of `muProd sigma s m`: exact attained minimum and maximum! -/
theorem muProd_exists_min_max (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {s : Lau (p + 1)} (fs : Dsp.projLau s = s) (hs : s ≠ 0) (m : ℕ) :
    (∃ umin ∈ (muProd sigma s m).coeff.support,
      observedLength ell umin = minLen ell s hs * ((beta ^ m - 1) / (beta - 1)) ∧
      ∀ v ∈ (muProd sigma s m).coeff.support, observedLength ell umin ≤ observedLength ell v) ∧
    (∃ umax ∈ (muProd sigma s m).coeff.support,
      observedLength ell umax = topVal (observedLength ell) s hs * ((beta ^ m - 1) / (beta - 1)) ∧
      ∀ v ∈ (muProd sigma s m).coeff.support, observedLength ell v ≤ observedLength ell umax) := by
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : beta - 1 ≠ 0 := (sub_pos.mpr expands).ne'
  have hs_ne : s.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hs (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨smin, hsmin_mem, hsmin_val⟩ := Finset.exists_mem_eq_inf' hs_ne (observedLength ell)
  obtain ⟨smax, hsmax_mem, hsmax_val⟩ := Finset.exists_mem_eq_sup' hs_ne (observedLength ell)
  have hsmin_le : ∀ v ∈ s.coeff.support, observedLength ell smin ≤ observedLength ell v := fun v hv => by
    rw [← hsmin_val]; exact Finset.inf'_le (observedLength ell) hv
  have hsmax_ge : ∀ v ∈ s.coeff.support, observedLength ell v ≤ observedLength ell smax := fun v hv => by
    rw [← hsmax_val]; exact Finset.le_sup' (observedLength ell) hv
  have hmin_eq : observedLength ell smin = minLen ell s hs := hsmin_val.symm
  have hmax_eq : observedLength ell smax = topVal (observedLength ell) s hs := hsmax_val.symm
  induction m with
  | zero =>
    have h0mem : (0 : Fin (p + 1) → ℤ) ∈ (muProd sigma s 0).coeff.support := by
      rw [muProd, Finset.prod_range_zero, ← mon_zero]
      simp [mon]
    have h0only : ∀ v ∈ (muProd sigma s 0).coeff.support, v = 0 := by
      intro v hv
      rw [muProd, Finset.prod_range_zero, ← mon_zero] at hv
      by_contra hne
      exact Finsupp.mem_support_iff.mp hv (by simp [mon, AddMonoidAlgebra.coeff_single, hne])
    refine ⟨⟨0, h0mem, by simp [obs_zero], fun v hv => by rw [h0only v hv]⟩,
      ⟨0, h0mem, by simp [obs_zero], fun v hv => by rw [h0only v hv]⟩⟩
  | succ m ih =>
    obtain ⟨⟨umin, humin, humin_val, humin_le⟩, ⟨umax, humax, humax_val, humax_ge⟩⟩ := ih
    rw [muProd_succ]
    have hmu_min_mem : (sigma.mat ^ m) *ᵥ smin ∈ (mu sigma m s).coeff.support :=
      mu_min_max_ell hb nil lengths Dsp fs hsmin_mem m
    have hmu_max_mem : (sigma.mat ^ m) *ᵥ smax ∈ (mu sigma m s).coeff.support :=
      mu_min_max_ell hb nil lengths Dsp fs hsmax_mem m
    have hmu_min_le : ∀ v ∈ (mu sigma m s).coeff.support,
        observedLength ell ((sigma.mat ^ m) *ᵥ smin) ≤ observedLength ell v := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hv
      rw [ell_pow_hom lengths m, ell_pow_hom lengths m]
      exact mul_le_mul_of_nonneg_left (hsmin_le w hw) (pow_pos hb m).le
    have hmu_max_ge : ∀ v ∈ (mu sigma m s).coeff.support,
        observedLength ell v ≤ observedLength ell ((sigma.mat ^ m) *ᵥ smax) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hv
      rw [ell_pow_hom lengths m, ell_pow_hom lengths m]
      exact mul_le_mul_of_nonneg_left (hsmax_ge w hw) (pow_pos hb m).le
    refine ⟨⟨umin + (sigma.mat ^ m) *ᵥ smin,
      min_ell_mul_mem_support hb nil lengths Dsp (projLau_muProd_fix Dsp fs m)
        humin humin_le hmu_min_mem hmu_min_le, ?_, ?_⟩,
      ⟨umax + (sigma.mat ^ m) *ᵥ smax,
      max_ell_mul_mem_support hb nil lengths Dsp (projLau_muProd_fix Dsp fs m)
        humax humax_ge hmu_max_mem hmu_max_ge, ?_, ?_⟩⟩
    · rw [obsLen_add, humin_val, ell_pow_hom lengths m, hmin_eq]
      field_simp [hbm1]; ring
    · intro v hv
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hv
      rw [obsLen_add, obsLen_add]
      exact add_le_add (humin_le u₁ hu₁) (hmu_min_le u₂ hu₂)
    · rw [obsLen_add, humax_val, ell_pow_hom lengths m, hmax_eq]
      field_simp [hbm1]; ring
    · intro v hv
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hv
      rw [obsLen_add, obsLen_add]
      exact add_le_add (humax_ge u₁ hu₁) (hmu_max_ge u₂ hu₂)

/-- **Coboundary-free ghost-cycle band and sharp `s`-diameter bound** (all `p ≥ 2`, `k = 1`,
all `q(0) ≠ 0`, no unit/primitivity/irreducibility assumptions):
For every `D : AllPTrapData`, there is an explicit Laurent polynomial `h₀` (fixed by `projLau`)
with `aug h₀ ≠ 0` such that:
1. `P_m * μ_m(h₀)` has uniformly bounded coefficients `≤ M₀` for all `m`,
2. `l1Norm (P_m * μ_m(h₀)) ≤ C₁ * β^m` and `l2Sq (P_m * μ_m(h₀)) ≤ C₂ * β^m` for all `m`,
3. `(topVal s - minLen s) / (β - 1) ≤ ∑ a, ell a * max (G₀ a) 0`. -/
theorem ghost_cycle_band (hp2 : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ (G₀ : Fin (p + 1) → ℤ) (h₀ : Lau (p + 1)) (M₀ C₁ C₂ : ℝ),
      sigma.mat *ᵥ G₀ = 0 ∧ G₀ ≠ 0 ∧
      Dsp.projLau h₀ = h₀ ∧ aug h₀ ≠ 0 ∧
      (∀ (m : ℕ) (v : Fin (p + 1) → ℤ),
        |((muProd sigma D.s m * mu sigma m h₀).coeff v : ℝ)| ≤ M₀) ∧
      (∀ m : ℕ, l1Norm (muProd sigma D.s m * mu sigma m h₀) ≤ C₁ * beta ^ m) ∧
      (∀ m : ℕ, l2Sq (muProd sigma D.s m * mu sigma m h₀) ≤ C₂ * beta ^ m) ∧
      (topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1) ≤
        ∑ a, ell a * (max (G₀ a) 0 : ℝ) := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil : GhostsDie sigma ell := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, η, γ, r, m₀, Δ', hQ, hψG, hψM, hMG, fη, fγ, -, -, -, -, hm₀, haug, -,
    heig, -, -, -⟩ := all_p_wedge_factorization hp2 pisot lengths Dsp hpq hq0 D
  have hs1 : aug D.s = 0 := by
    have h0 := all_p_s_ev_zero pisot lengths Dsp D
    have hev : ((aug D.s : ℤ) : ℝ) = taylorCoeff ell 0 D.s := by
      rw [taylorCoeff_zero_idx, ← ev_one_eq_aug]
    rw [h0] at hev; exact_mod_cast hev
  obtain ⟨f, g, ff, fg, htop, -, -, -, -⟩ :=
    dual_gauges expands nil lengths Dsp D.fs D.hs hs1 η γ fη fγ heig
  let θ : Fin (p + 1) → Lau (p + 1) := fun a => η a + f * bdRow Dsp a
  let Γ_top : Lau (p + 1) := γ - D.s * mu sigma 1 f + f
  have heigθ : (θ - Γ_top • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (θ b)) := by
    exact wedge_eigen_gauge_shift Dsp heig f
  have fθ : ∀ a, Dsp.projLau (θ a) = θ a := fun a => by
    simp only [θ, bdRow, map_add, map_mul, map_sub, map_one, fη, ff, projLau_idem]
  have haugθ : ∀ a, aug (θ a) = m₀ * ψZ a := fun a => by
    simp only [θ, bdRow, map_add, map_mul, map_sub, map_one, Dsp.projLau_mon, aug_mon, sub_self,
      mul_zero, add_zero, haug]
  obtain ⟨U, V, hUV, hUmax⟩ := exists_words_sub_eq G₀
  let Γ : Fin (p + 1) → Lau (p + 1) := chain U 0 - chain V 0
  have hP_G0 : Dsp.P *ᵥ G₀ = 0 := by
    have h1 : (1 - Dsp.P) *ᵥ G₀ = G₀ := by
      rw [hQ, Matrix.vecMulVec_mulVec, hψG]
      funext i; simp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    exact sub_eq_zero.mp (by linear_combination -h1)
  have hP_UV : Dsp.P *ᵥ ab U = Dsp.P *ᵥ ab V := by
    have h1 : Dsp.P *ᵥ (ab U - ab V) = 0 := by rw [hUV, hP_G0]
    rw [Matrix.mulVec_sub] at h1
    exact sub_eq_zero.mp h1
  have hΓ_bd : bdRow Dsp ⬝ᵥ Dsp.projChain Γ = 0 := by
    rw [← projLau_bd]
    simp only [Γ, bd_sub, bd_chain, zero_add, mon_zero, map_sub, Dsp.projLau_mon, hP_UV, sub_self]
  let h₀ : Lau (p + 1) := θ ⬝ᵥ Dsp.projChain Γ
  have fh₀ : Dsp.projLau h₀ = h₀ := by
    simp only [h₀, dotProduct, SplitData.projChain, map_sum, map_mul, fθ, projLau_idem]
  have haug_h0 : aug h₀ = m₀ := by
    have hcount : ∀ (w : List (Fin (p + 1))) (a : Fin (p + 1)),
        aug (Dsp.projLau (chain w 0 a)) = ab w a := by
      intro w a
      rw [aug_projLau]
      have key : ∀ (u : List (Fin (p + 1))) (D : Fin (p + 1) → ℤ), aug (chain u D a) = ab u a := by
        intro u
        induction u with
        | nil => intro D; simp [chain, ab]
        | cons c rest ih =>
          intro D
          simp only [chain, Pi.add_apply, map_add, ih]
          by_cases hac : a = c
          · subst hac
            simp [ab, aug_mon]
            ring
          · rw [Pi.single_eq_of_ne hac, map_zero, zero_add]
            simp [ab, Ne.symm hac]
      exact key w 0
    simp only [h₀, dotProduct, SplitData.projChain, Γ, Pi.sub_apply, map_sum, map_mul, map_sub,
      haugθ, hcount]
    calc ∑ a, m₀ * ψZ a * (ab U a - ab V a)
        = m₀ * (ψZ ⬝ᵥ (ab U - ab V)) := by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Pi.sub_apply]; ring
      _ = m₀ := by rw [hUV, hψG, mul_one]
  have hh0_ne : h₀ ≠ 0 := fun h => hm₀ (by rw [← haug_h0, h, map_zero])
  have hG0_ne : G₀ ≠ 0 := fun h => by
    rw [h, dotProduct_zero] at hψG; exact zero_ne_one hψG
  have heig_m : ∀ m, muProd sigma D.s m * mu sigma m h₀ =
      θ ⬝ᵥ Dsp.projChain (infl sigma m Γ) :=
    fun m => projected_cycle_eigen Dsp hQ hMG heigθ hΓ_bd m
  have hinfl_Γ : ∀ m, θ ⬝ᵥ Dsp.projChain (infl sigma m Γ) =
      (∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)) -
      (∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a)) := by
    intro m
    simp only [Γ, infl_sub, infl_chain, Matrix.mulVec_zero, dotProduct, SplitData.projChain,
      Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
  -- Uniform `L^∞` bound
  set M_θ : ℝ := ∑ a : Fin (p + 1), l1Norm (θ a)
  have hM_θ_nn : 0 ≤ M_θ := Finset.sum_nonneg fun _ _ => l1Norm_nonneg _
  have hθ_inf : ∀ a v, |((θ a).coeff v : ℝ)| ≤ M_θ := by
    intro a v
    have h1 : |((θ a).coeff v : ℝ)| ≤ l1Norm (θ a) := by
      by_cases hv : v ∈ (θ a).coeff.support
      · unfold l1Norm wt
        have := Finset.single_le_sum (f := fun u => |((θ a).coeff u : ℝ)| * 1)
          (fun _ _ => mul_nonneg (abs_nonneg _) zero_le_one) hv
        linarith
      · rw [Finsupp.notMem_support_iff.mp hv]; simp [l1Norm_nonneg]
    exact h1.trans (Finset.single_le_sum (fun _ _ => l1Norm_nonneg _) (Finset.mem_univ a))
  have hinf_bound : ∀ m v, |((muProd sigma D.s m * mu sigma m h₀).coeff v : ℝ)| ≤ 2 * M_θ := by
    intro m v
    rw [heig_m m, hinfl_Γ m, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Int.cast_sub]
    have h1 := word_tiling_coeff_le hb lengths Dsp hM_θ_nn htop hθ_inf (U.flatMap (sigma.iter m)) 0 v
    have h2 := word_tiling_coeff_le hb lengths Dsp hM_θ_nn htop hθ_inf (V.flatMap (sigma.iter m)) 0 v
    calc |((∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)).coeff v : ℝ) -
            ((∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a)).coeff v : ℝ)|
        ≤ |((∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)).coeff v : ℝ)| +
          |((∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a)).coeff v : ℝ)| := abs_sub _ _
      _ ≤ M_θ + M_θ := add_le_add h1 h2
      _ = 2 * M_θ := by ring
  -- `L¹` bound via `word_tiling_sum_disjoint_norms`
  set ℓ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ell
  have hℓ_min_pos : 0 < ℓ_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ => lengths.1 a
  have hℓ_min_le : ∀ a, ℓ_min ≤ ell a := fun a => Finset.inf'_le ell (Finset.mem_univ a)
  have hlen_eq : ∀ w : List (Fin (p + 1)), len ell w = observedLength ell (ab w) := by
    intro w
    induction w with
    | nil => simp [len, ab_nil, obs_zero]
    | cons a rest ih =>
      simp only [len, List.map_cons, List.sum_cons, ab_cons, obsLen_add, obs_single]
      unfold len at ih; linarith
  have hlen_UV : len ell U = len ell V := by
    have hobs_G0 : observedLength ell G₀ = 0 := by
      have h1 := ell_pow_hom lengths 1 G₀
      rw [pow_one, pow_one, hMG, obs_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hb.ne'
    rw [hlen_eq U, hlen_eq V]
    have hsub : observedLength ell (ab U - ab V) = 0 := by rw [hUV, hobs_G0]
    rw [obsLen_sub] at hsub; linarith
  have hlen_U_eq : len ell U = ∑ a, ell a * (max (G₀ a) 0 : ℝ) := by
    rw [hlen_eq U]; unfold observedLength
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hUmax a]; push_cast; ring
  have hlen_flat : ∀ (w : List (Fin (p + 1))) (m : ℕ),
      len ell (w.flatMap (sigma.iter m)) = beta ^ m * len ell w := by
    intro w m
    induction w with
    | nil => simp [len]
    | cons a rest ih =>
      simp only [List.flatMap_cons, len, List.map_append, List.sum_append]
      have h1 : len ell (sigma.iter m a) = beta ^ m * ell a := sigma.len_iter lengths m a
      simp only [len] at h1 ih
      rw [h1, ih]; simp only [List.map_cons, List.sum_cons]; ring
  set C₁ : ℝ := 2 * M_θ * (len ell U / ℓ_min)
  have hl1_bound : ∀ m, l1Norm (muProd sigma D.s m * mu sigma m h₀) ≤ C₁ * beta ^ m := by
    intro m
    rw [heig_m m, hinfl_Γ m]
    have htri : l1Norm ((∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)) -
        (∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a))) ≤
        l1Norm (∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)) +
        l1Norm (∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a)) := by
      rw [sub_eq_add_neg, ← l1Norm_neg (∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a))]
      exact wt_add_le (fun _ => zero_le_one) _ _
    have hU_l1 := (word_tiling_sum_disjoint_norms hb lengths Dsp htop (U.flatMap (sigma.iter m)) 0).2.1
    have hV_l1 := (word_tiling_sum_disjoint_norms hb lengths Dsp htop (V.flatMap (sigma.iter m)) 0).2.1
    have hword_bd : ∀ w : List (Fin (p + 1)),
        ∑ a, l1Norm (θ a) * (ab w a : ℝ) ≤ M_θ * (len ell w / ℓ_min) := by
      intro w
      have hsum_ab : ∑ a, (ab w a : ℝ) ≤ len ell w / ℓ_min := by
        rw [le_div_iff₀ hℓ_min_pos, Finset.sum_mul, hlen_eq w]
        unfold observedLength
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hℓ_min_le a) (by simp [ab])
      calc ∑ a, l1Norm (θ a) * (ab w a : ℝ)
          ≤ ∑ a, M_θ * (ab w a : ℝ) := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun _ _ => l1Norm_nonneg _) (Finset.mem_univ a)) (by simp [ab])
        _ = M_θ * ∑ a, (ab w a : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ M_θ * (len ell w / ℓ_min) := mul_le_mul_of_nonneg_left hsum_ab hM_θ_nn
    calc l1Norm ((∑ a, θ a * Dsp.projLau (chain (U.flatMap (sigma.iter m)) 0 a)) -
            (∑ a, θ a * Dsp.projLau (chain (V.flatMap (sigma.iter m)) 0 a)))
        ≤ (∑ a, l1Norm (θ a) * (ab (U.flatMap (sigma.iter m)) a : ℝ)) +
          (∑ a, l1Norm (θ a) * (ab (V.flatMap (sigma.iter m)) a : ℝ)) := by
          rw [← hU_l1, ← hV_l1]; exact htri
      _ ≤ M_θ * (len ell (U.flatMap (sigma.iter m)) / ℓ_min) +
          M_θ * (len ell (V.flatMap (sigma.iter m)) / ℓ_min) :=
          add_le_add (hword_bd _) (hword_bd _)
      _ = C₁ * beta ^ m := by
          rw [hlen_flat U m, hlen_flat V m, ← hlen_UV]; simp only [C₁]; ring
  have hl2_bound : ∀ m, l2Sq (muProd sigma D.s m * mu sigma m h₀) ≤ (2 * M_θ * C₁) * beta ^ m := by
    intro m
    calc l2Sq (muProd sigma D.s m * mu sigma m h₀)
        ≤ (2 * M_θ) * l1Norm (muProd sigma D.s m * mu sigma m h₀) :=
          l2Sq_le_mul_l1Norm (hinf_bound m)
      _ ≤ (2 * M_θ) * (C₁ * beta ^ m) := mul_le_mul_of_nonneg_left (hl1_bound m) (by linarith)
      _ = (2 * M_θ * C₁) * beta ^ m := by ring
  -- Sharp support-diameter bound: `(topVal s - minLen s) / (β - 1) ≤ len ell U`
  have hdiam_bound :
      (topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1) ≤
        len ell U := by
    obtain ⟨⟨wmin, hwmin, hwmin_le⟩, ⟨wmax, hwmax, hwmax_ge⟩⟩ :=
      exists_min_max_ell_of_ne_zero (ell := ell) hh0_ne
    have hbounds : ∀ m,
        minLen ell D.s D.hs * ((beta ^ m - 1) / (beta - 1)) +
          beta ^ m * observedLength ell wmin >
            -topVal (observedLength ell) D.s D.hs / (beta - 1) ∧
        topVal (observedLength ell) D.s D.hs * ((beta ^ m - 1) / (beta - 1)) +
          beta ^ m * observedLength ell wmax ≤
            beta ^ m * len ell U + -topVal (observedLength ell) D.s D.hs / (beta - 1) := by
      intro m
      obtain ⟨⟨umin, humin, humin_val, humin_le⟩, ⟨umax, humax, humax_val, humax_ge⟩⟩ :=
        muProd_exists_min_max expands nil lengths Dsp D.fs D.hs m
      have hmu_min_mem := mu_min_max_ell hb nil lengths Dsp fh₀ hwmin m
      have hmu_max_mem := mu_min_max_ell hb nil lengths Dsp fh₀ hwmax m
      have hmu_min_le : ∀ v ∈ (mu sigma m h₀).coeff.support,
          observedLength ell ((sigma.mat ^ m) *ᵥ wmin) ≤ observedLength ell v := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hv
        rw [ell_pow_hom lengths m, ell_pow_hom lengths m]
        exact mul_le_mul_of_nonneg_left (hwmin_le w hw) (pow_pos hb m).le
      have hmu_max_ge : ∀ v ∈ (mu sigma m h₀).coeff.support,
          observedLength ell v ≤ observedLength ell ((sigma.mat ^ m) *ᵥ wmax) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hv
        rw [ell_pow_hom lengths m, ell_pow_hom lengths m]
        exact mul_le_mul_of_nonneg_left (hwmax_ge w hw) (pow_pos hb m).le
      have hprod_min := min_ell_mul_mem_support hb nil lengths Dsp (projLau_muProd_fix Dsp D.fs m)
        humin humin_le hmu_min_mem hmu_min_le
      have hprod_max := max_ell_mul_mem_support hb nil lengths Dsp (projLau_muProd_fix Dsp D.fs m)
        humax humax_ge hmu_max_mem hmu_max_ge
      have hsupp_in : ∀ z ∈ (muProd sigma D.s m * mu sigma m h₀).coeff.support,
          -topVal (observedLength ell) D.s D.hs / (beta - 1) < observedLength ell z ∧
          observedLength ell z ≤ beta ^ m * len ell U +
            -topVal (observedLength ell) D.s D.hs / (beta - 1) := by
        intro z hz
        rw [heig_m m, hinfl_Γ m] at hz
        rcases Finset.mem_union.mp (support_sub_subset hz) with hU_z | hV_z
        · obtain ⟨hlo, hhi⟩ := (word_tiling_sum_disjoint_norms hb lengths Dsp htop
            (U.flatMap (sigma.iter m)) 0).1 z hU_z
          simp only [obs_zero, zero_add] at hlo hhi
          rw [hlen_flat U m] at hhi
          exact ⟨hlo, hhi⟩
        · obtain ⟨hlo, hhi⟩ := (word_tiling_sum_disjoint_norms hb lengths Dsp htop
            (V.flatMap (sigma.iter m)) 0).1 z hV_z
          simp only [obs_zero, zero_add] at hlo hhi
          rw [hlen_flat V m, ← hlen_UV] at hhi
          exact ⟨hlo, hhi⟩
      have hlo := (hsupp_in _ hprod_min).1
      have hhi := (hsupp_in _ hprod_max).2
      rw [obsLen_add, humin_val, ell_pow_hom lengths m] at hlo
      rw [obsLen_add, humax_val, ell_pow_hom lengths m] at hhi
      exact ⟨hlo, hhi⟩
    have hdiff_m : ∀ m,
        beta ^ m * ((topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1) -
          len ell U) ≤ (topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1) := by
      intro m
      obtain ⟨hlo, hhi⟩ := hbounds m
      have hwm : observedLength ell wmin ≤ observedLength ell wmax := hwmin_le wmax hwmax
      have h1 : beta ^ m * observedLength ell wmin ≤ beta ^ m * observedLength ell wmax :=
        mul_le_mul_of_nonneg_left hwm (pow_pos hb m).le
      have e : (topVal (observedLength ell) D.s D.hs * ((beta ^ m - 1) / (beta - 1))) -
          (minLen ell D.s D.hs * ((beta ^ m - 1) / (beta - 1))) =
          (beta ^ m - 1) * ((topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) /
            (beta - 1)) := by ring
      linarith
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1) -
      len ell U
    have hδ : 0 < δ := sub_pos.mpr hlt
    set K : ℝ := (topVal (observedLength ell) D.s D.hs - minLen ell D.s D.hs) / (beta - 1)
    have hinv : 0 < beta⁻¹ ∧ beta⁻¹ < 1 := ⟨inv_pos.mpr hb, inv_lt_one_of_one_lt₀ expands⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ (add_pos_of_nonneg_of_pos (abs_nonneg K) one_pos)) hinv.2
    have hbm_pos : 0 < beta ^ m := pow_pos hb m
    have hbig : |K| + 1 < beta ^ m * δ := by
      rw [inv_pow] at hm
      have h1 := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg K) one_pos)).mp hm
      have h2 := mul_lt_mul_of_pos_left h1 hbm_pos
      rw [← mul_assoc, mul_inv_cancel₀ hbm_pos.ne', one_mul] at h2
      linarith
    have hle := hdiff_m m
    have hKle : K ≤ |K| := le_abs_self K
    linarith
  exact ⟨G₀, h₀, 2 * M_θ, C₁, 2 * M_θ * C₁, hMG, hG0_ne, fh₀, by rw [haug_h0]; exact hm₀,
    hinf_bound, hl1_bound, hl2_bound, by rwa [← hlen_U_eq]⟩

end GhostCycle

/-! ## Section 2. Pisot tube `L²` lower bound and exact balance-point transfer matrix -/

section BalanceTransfer

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- Conjugate (reflection) of a Laurent polynomial: `mon v ↦ mon (-v)`. -/
noncomputable def conjLau {n : ℕ} : Lau n →+* Lau n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    (AddMonoidHom.mk' (fun v : Fin n → ℤ => -v) (fun a b => neg_add a b))

theorem conjLau_mon {n : ℕ} (v : Fin n → ℤ) : conjLau (mon v : Lau n) = mon (-v) := by
  simp [conjLau, mon]

theorem coeff_conjLau {n : ℕ} (f : Lau n) (v : Fin n → ℤ) :
    (conjLau f).coeff v = f.coeff (-v) := by
  classical
  have h1 : (conjLau f).coeff = Finsupp.mapDomain (fun u : Fin n → ℤ => -u) f.coeff := rfl
  rw [h1]
  have heq : v = -(-v) := (neg_neg v).symm
  conv_lhs => rw [heq]
  exact Finsupp.mapDomain_apply neg_injective f.coeff (-v)

theorem support_conjLau {n : ℕ} (f : Lau n) :
    (conjLau f).coeff.support = f.coeff.support.image (fun v => -v) := by
  ext v
  simp only [Finsupp.mem_support_iff, Finset.mem_image, coeff_conjLau]
  constructor
  · intro hv; exact ⟨-v, hv, neg_neg v⟩
  · rintro ⟨u, hu, rfl⟩; rwa [neg_neg]

theorem conjLau_mu {n : ℕ} (sigma : Subst n) (k : ℕ) (f : Lau n) :
    conjLau (mu sigma k f) = mu sigma k (conjLau f) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of v =>
    change conjLau (mu sigma k (mon v)) = mu sigma k (conjLau (mon v))
    rw [mu_mon, conjLau_mon, conjLau_mon, mu_mon, Matrix.mulVec_neg]
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | smul r f ih => simp only [map_zsmul, ih]

/-- Autocorrelation Laurent polynomial `normSqLau f = f * conjLau f`. -/
noncomputable def normSqLau {n : ℕ} (f : Lau n) : Lau n := f * conjLau f

theorem normSqLau_mul {n : ℕ} (f g : Lau n) :
    normSqLau (f * g) = normSqLau f * normSqLau g := by
  simp only [normSqLau, map_mul]; ring

theorem normSqLau_mu {n : ℕ} (sigma : Subst n) (k : ℕ) (f : Lau n) :
    normSqLau (mu sigma k f) = mu sigma k (normSqLau f) := by
  simp only [normSqLau, map_mul, conjLau_mu]

theorem normSqLau_coeff_zero {n : ℕ} (f : Lau n) :
    ((normSqLau f).coeff 0 : ℝ) = l2Sq f := by
  classical
  unfold normSqLau l2Sq
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hterm : ∀ u ∈ f.coeff.support,
      ((conjLau f).coeff.sum fun v b => if u + v = 0 then f.coeff u * b else 0) =
        f.coeff u * f.coeff u := by
    intro u hu
    rw [Finsupp.sum, Finset.sum_eq_single (-u)]
    · rw [if_pos (add_neg_cancel u), coeff_conjLau, neg_neg]
    · intro v _ hne
      rw [if_neg (fun h => hne (eq_neg_of_add_eq_zero_right h))]
    · intro hnot
      exfalso; apply hnot
      rw [support_conjLau]; exact Finset.mem_image_of_mem _ hu
  rw [Finset.sum_congr rfl hterm, Int.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Int.cast_mul, sq]

theorem normSqLau_coeff_symm {n : ℕ} (f : Lau n) (w : Fin n → ℤ) :
    (normSqLau f).coeff (-w) = (normSqLau f).coeff w := by
  have h1 : conjLau (normSqLau f) = normSqLau f := by
    simp only [normSqLau, map_mul]
    have hinv : conjLau (conjLau f) = f := by
      induction f using AddMonoidAlgebra.induction_on with
      | of v =>
        change conjLau (conjLau (mon v)) = mon v
        rw [conjLau_mon, conjLau_mon, neg_neg]
      | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | smul r f ih => simp only [map_zsmul, ih]
    rw [hinv, mul_comm]
  rw [← coeff_conjLau, h1]

theorem coeff_mul_zero_eq_sum {n : ℕ} (f g : Lau n) :
    (f * g).coeff 0 = ∑ w ∈ g.coeff.support, g.coeff w * f.coeff (-w) := by
  classical
  rw [mul_comm, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finsupp.sum]
  by_cases hneg : -w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (-w)]
    · rw [if_pos (add_neg_cancel w)]
    · intro u _ hne
      rw [if_neg (fun h => hne (eq_neg_of_add_eq_zero_right h))]
    · intro hnot; exact absurd hneg hnot
  · rw [Finsupp.notMem_support_iff.mp hneg, mul_zero]
    refine Finset.sum_eq_zero fun u hu => ?_
    split_ifs with hsum
    · exfalso; apply hneg
      have : u = -w := eq_neg_of_add_eq_zero_right hsum
      rwa [← this]
    · rfl

/-- Exact algebraic Parseval identity:
`l2Sq (P_m * μ_m F) = ∑ w ∈ supp(|F|^2), coeff_w(|F|^2) * coeff_{M^m w}(|P_m|^2)`. -/
theorem l2Sq_mul_mu_eq_sum {n : ℕ} (sigma : Subst n) (P F : Lau n) (m : ℕ) :
    l2Sq (P * mu sigma m F) =
      ∑ w ∈ (normSqLau F).coeff.support,
        ((normSqLau F).coeff w : ℝ) * (((normSqLau P).coeff ((sigma.mat ^ m) *ᵥ w) : ℤ) : ℝ) := by
  classical
  rw [← normSqLau_coeff_zero, normSqLau_mul, normSqLau_mu]
  have h0 : (normSqLau P * mu sigma m (normSqLau F)).coeff 0 =
      ∑ w ∈ (normSqLau F).coeff.support,
        (normSqLau F).coeff w * (normSqLau P).coeff ((sigma.mat ^ m) *ᵥ w) := by
    rw [mul_comm, AddMonoidAlgebra.coeff_mul, mu_coeff, Finsupp.sum_mapDomain_index
      (by simp) (by
        intro b m₁ m₂
        simp only [Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m₂' _ => ?_
        split_ifs <;> ring)]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finsupp.sum]
    have hsym := normSqLau_coeff_symm P ((sigma.mat ^ m) *ᵥ w)
    by_cases hmem : -((sigma.mat ^ m) *ᵥ w) ∈ (normSqLau P).coeff.support
    · rw [Finset.sum_eq_single (-((sigma.mat ^ m) *ᵥ w))]
      · rw [if_pos (add_neg_cancel _), hsym]
      · intro u _ hne
        rw [if_neg (fun h => hne (eq_neg_of_add_eq_zero_right h))]
      · intro hnot; exact absurd hmem hnot
    · have hz : (normSqLau P).coeff (-((sigma.mat ^ m) *ᵥ w)) = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      rw [hsym] at hz
      rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun u hu => ?_
      split_ifs with hsum
      · exfalso; apply hmem
        have : u = -((sigma.mat ^ m) *ᵥ w) := eq_neg_of_add_eq_zero_right hsum
        rwa [← this]
      · rfl
  rw [h0, Int.cast_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [Int.cast_mul]

/-- Recursive formula for `(normSqLau (muProd sigma s (m + 1))).coeff ((M^(m+1)) *ᵥ w)`:
`(|P_{m+1}|^2)_{M^{m+1} w} = ∑ u ∈ supp(|s|^2), (|s|^2)_u * (|P_m|^2)_{M^m (M w - u)}`. -/
theorem normSqLau_muProd_succ_coeff {n : ℕ} (sigma : Subst n) (s : Lau n) (m : ℕ)
    (w : Fin n → ℤ) :
    (normSqLau (muProd sigma s (m + 1))).coeff ((sigma.mat ^ (m + 1)) *ᵥ w) =
      ∑ u ∈ (normSqLau s).coeff.support,
        (normSqLau s).coeff u *
          (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ (sigma.mat *ᵥ w - u)) := by
  classical
  rw [muProd_succ, normSqLau_mul, normSqLau_mu, mul_comm, AddMonoidAlgebra.coeff_mul, mu_coeff,
    Finsupp.sum_mapDomain_index (by simp) (by
      intro b m₁ m₂
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₂' _ => ?_
      split_ifs <;> ring),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.sum]
  set target : Fin n → ℤ := (sigma.mat ^ m) *ᵥ (sigma.mat *ᵥ w - u)
  have hpow : (sigma.mat ^ (m + 1)) *ᵥ w = (sigma.mat ^ m) *ᵥ u + target := by
    simp only [target, Matrix.mulVec_sub, pow_succ, Matrix.mulVec_mulVec]
    abel
  by_cases hmem : target ∈ (normSqLau (muProd sigma s m)).coeff.support
  · rw [Finset.sum_eq_single target]
    · rw [if_pos hpow.symm]
    · intro v _ hne
      rw [if_neg (fun h => hne (add_left_cancel (h.trans hpow)))]
    · intro hnot; exact absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun v hv => ?_
    split_ifs with hsum
    · exfalso; apply hmem
      have : v = target := add_left_cancel (hsum.trans hpow)
      rwa [← this]
    · rfl

/-- `|ℓ(v)| ≤ (β^m - 1) / (β - 1) * diam_ℓ(s)` for every `v ∈ supp(|P_m|^2)`. -/
theorem normSqLau_muProd_ell_bound {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (expands : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {s : Lau n} {D_s : ℝ}
    (hDs : ∀ u ∈ (normSqLau s).coeff.support, |observedLength ell u| ≤ D_s)
    (m : ℕ) {v : Fin n → ℤ} (hv : v ∈ (normSqLau (muProd sigma s m)).coeff.support) :
    |observedLength ell v| ≤ D_s * ((beta ^ m - 1) / (beta - 1)) := by
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  induction m generalizing v with
  | zero =>
    have h1 : normSqLau (muProd sigma s 0) = mon (0 : Fin n → ℤ) := by
      simp [muProd, normSqLau, mon_zero]
    rw [h1] at hv
    have hv0 : v = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hv (by simp [mon, AddMonoidAlgebra.coeff_single, hne])
    subst hv0; simp [obs_zero]
  | succ m ih =>
    rw [muProd_succ, normSqLau_mul, normSqLau_mu] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := support_mul_mem_add hv
    obtain ⟨u, hu, rfl⟩ := mem_support_mu_exists hv₂
    have h1 := ih hv₁
    have h2 : |observedLength ell ((sigma.mat ^ m) *ᵥ u)| ≤ beta ^ m * D_s := by
      rw [ell_pow_hom lengths m, abs_mul, abs_of_pos (pow_pos hb m)]
      exact mul_le_mul_of_nonneg_left (hDs u hu) (pow_pos hb m).le
    calc |observedLength ell (v₁ + (sigma.mat ^ m) *ᵥ u)|
        = |observedLength ell v₁ + observedLength ell ((sigma.mat ^ m) *ᵥ u)| := by rw [obsLen_add]
      _ ≤ |observedLength ell v₁| + |observedLength ell ((sigma.mat ^ m) *ᵥ u)| := abs_add_le _ _
      _ ≤ D_s * ((beta ^ m - 1) / (beta - 1)) + beta ^ m * D_s := add_le_add h1 h2
      _ = D_s * ((beta ^ (m + 1) - 1) / (beta - 1)) := by
          field_simp [hbm1.ne']; ring

/-- **Exact Balance-Point Finite Integer Transfer Matrix (`ALL p ≥ 2`, `ALL q(0) ≠ 0`, ZERO denominators):**
For any finite target set `K : Finset (Fin (p + 1) → ℤ)` and any `s : Lau (p + 1)`, there is a
**fixed finite balance box** `B : Finset (Fin (p + 1) → ℤ)` containing `0` and `K` such that the
exact integer matrix `T_s : Matrix B B ℤ` (`T_s d' d = (normSqLau s).coeff (M *ᵥ d' - d)`)
computes `l2Sq (muProd sigma s m * mu sigma m F)` identically for every `m : ℕ` and every `F` with
`(normSqLau F).coeff.support ⊆ K`! -/
theorem exists_balance_transfer_matrix
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (s : Lau (p + 1)) (K : Finset (Fin (p + 1) → ℤ)) :
    ∃ (B : Finset (Fin (p + 1) → ℤ)) (h0 : (0 : Fin (p + 1) → ℤ) ∈ B)
      (_ : K ⊆ B) (T : Matrix B B ℤ),
      (∀ d' d : B, T d' d = (normSqLau s).coeff (sigma.mat *ᵥ d'.1 - d.1)) ∧
      (∀ (m : ℕ) (w : B),
        (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ w.1) = (T ^ m) w ⟨0, h0⟩) ∧
      (∀ (F : Lau (p + 1)), (normSqLau F).coeff.support ⊆ K → ∀ m : ℕ,
        l2Sq (muProd sigma s m * mu sigma m F) =
          ∑ w : B, ((normSqLau F).coeff w.1 : ℝ) * (((T ^ m) w ⟨0, h0⟩ : ℤ) : ℝ)) := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  obtain ⟨I, fI, H, θ, hθ0, hθ1, hshrink, hsplit⟩ :=
    DigitOccupancy.full_split sigma (0 : Fin (p + 1)) pisot lengths
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  set D_ℓ : ℝ := ∑ u ∈ (normSqLau s).coeff.support, |observedLength ell u|
  have hDℓ0 : 0 ≤ D_ℓ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDℓ : ∀ u ∈ (normSqLau s).coeff.support, |observedLength ell u| ≤ D_ℓ := fun u hu =>
    Finset.single_le_sum (f := fun x => |observedLength ell x|) (fun _ _ => abs_nonneg _) hu
  set D_H : ℝ := ∑ u ∈ (normSqLau s).coeff.support, ‖H u‖
  have hDH : ∀ u ∈ (normSqLau s).coeff.support, ‖H u‖ ≤ D_H := fun u hu =>
    Finset.single_le_sum (f := fun x => ‖H x‖) (fun _ _ => norm_nonneg _) hu
  set K_ℓ : ℝ := ∑ w ∈ K, |observedLength ell w|
  have hKℓ0 : 0 ≤ K_ℓ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKℓ : ∀ w ∈ K, |observedLength ell w| ≤ K_ℓ := fun w hw =>
    Finset.single_le_sum (f := fun x => |observedLength ell x|) (fun _ _ => abs_nonneg _) hw
  set K_H : ℝ := ∑ w ∈ K, ‖H w‖
  have hKH0 : 0 ≤ K_H := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKH : ∀ w ∈ K, ‖H w‖ ≤ K_H := fun w hw =>
    Finset.single_le_sum (f := fun x => ‖H x‖) (fun _ _ => norm_nonneg _) hw
  set R_ℓ : ℝ := max (D_ℓ / (beta - 1)) K_ℓ
  set R_H : ℝ := max (D_H / (1 - θ)) K_H
  have hRℓ0 : 0 ≤ R_ℓ := le_trans hKℓ0 (le_max_right _ _)
  have hRH0 : 0 ≤ R_H := le_trans hKH0 (le_max_right _ _)
  have hfin : {d : Fin (p + 1) → ℤ | |observedLength ell d| ≤ R_ℓ ∧ ‖H d‖ ≤ R_H}.Finite := by
    have coord : ∀ a : Fin (p + 1), ∃ (c W : ℝ) (φ : (Fin (p + 1) → ℤ) →+ ℝ), 0 ≤ W ∧
        (∀ E, |φ E| ≤ W * ‖H E‖) ∧
        ∀ E : Fin (p + 1) → ℤ, (E a : ℝ) = c * observedLength ell E + φ E := by
      intro a
      obtain ⟨c, W, φ, W0, hφ, hs⟩ := hsplit (Pi.single a 1)
      refine ⟨c, W, φ, W0, hφ, fun E => ?_⟩
      rw [← hs E]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h; simp [h]
      · simp
    choose c W φ W0 hφ hcoord using coord
    set M_box : ℝ := ∑ a, (|c a| * R_ℓ + W a * R_H)
    refine (Finset.finite_toSet (Finset.Icc (fun _ : Fin (p + 1) => -⌈M_box⌉)
      (fun _ => ⌈M_box⌉))).subset ?_
    intro E ⟨hEℓ, hEH⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hbd : ∀ a, |(E a : ℝ)| ≤ M_box := fun a => by
      have ha : |(E a : ℝ)| ≤ |c a| * R_ℓ + W a * R_H := by
        rw [hcoord a E]
        calc |c a * observedLength ell E + φ a E|
            ≤ |c a * observedLength ell E| + |φ a E| := abs_add_le _ _
          _ = |c a| * |observedLength ell E| + |φ a E| := by rw [abs_mul]
          _ ≤ |c a| * R_ℓ + W a * ‖H E‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hEℓ (abs_nonneg _)) (hφ a E)
          _ ≤ |c a| * R_ℓ + W a * R_H :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hEH (W0 a))
      exact ha.trans (Finset.single_le_sum (f := fun b => |c b| * R_ℓ + W b * R_H)
        (fun b _ => add_nonneg (mul_nonneg (abs_nonneg _) hRℓ0) (mul_nonneg (W0 b) hRH0))
        (Finset.mem_univ a))
    constructor
    · intro a
      have h1 := (abs_le.mp ((hbd a).trans (Int.le_ceil M_box))).1
      exact_mod_cast h1
    · intro a
      have h1 := (abs_le.mp ((hbd a).trans (Int.le_ceil M_box))).2
      exact_mod_cast h1
  let B : Finset (Fin (p + 1) → ℤ) := hfin.toFinset
  have hmemB : ∀ d, d ∈ B ↔ |observedLength ell d| ≤ R_ℓ ∧ ‖H d‖ ≤ R_H := fun d =>
    Set.Finite.mem_toFinset hfin
  have h0 : (0 : Fin (p + 1) → ℤ) ∈ B := by
    rw [hmemB]; simp [obs_zero, hRℓ0, hRH0]
  have hK : K ⊆ B := fun w hw => (hmemB w).mpr
    ⟨(hKℓ w hw).trans (le_max_right _ _), (hKH w hw).trans (le_max_right _ _)⟩
  let T : Matrix B B ℤ := fun d' d => (normSqLau s).coeff (sigma.mat *ᵥ d'.1 - d.1)
  -- Key contraction closure: if `w ∈ B` and `u ∈ supp(|s|^2)`, then `‖H (M w - u)‖ ≤ R_H`!
  have hH_closed : ∀ w ∈ B, ∀ u ∈ (normSqLau s).coeff.support, ‖H (sigma.mat *ᵥ w - u)‖ ≤ R_H := by
    intro w hw u hu
    have hHw : ‖H w‖ ≤ R_H := ((hmemB w).mp hw).2
    have hDH_le : D_H ≤ (1 - θ) * R_H := by
      have := le_max_left (D_H / (1 - θ)) K_H
      have h := (div_le_iff₀ h1mθ).mp this
      rw [mul_comm] at h
      exact h
    calc ‖H (sigma.mat *ᵥ w - u)‖
        = ‖H (sigma.mat *ᵥ w) - H u‖ := by rw [map_sub]
      _ ≤ ‖H (sigma.mat *ᵥ w)‖ + ‖H u‖ := norm_sub_le _ _
      _ ≤ θ * ‖H w‖ + D_H := add_le_add (hshrink w) (hDH u hu)
      _ ≤ θ * R_H + (1 - θ) * R_H :=
          add_le_add (mul_le_mul_of_nonneg_left hHw hθ0) hDH_le
      _ = R_H := by ring
  -- Key expansion confinement: if `(|P_m|^2)_{M^m d} ≠ 0`, then `|ℓ(d)| ≤ R_ℓ`!
  have hℓ_conf : ∀ (m : ℕ) (d : Fin (p + 1) → ℤ),
      (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ d) ≠ 0 →
      |observedLength ell d| ≤ R_ℓ := by
    intro m d hne
    have hbd := normSqLau_muProd_ell_bound expands lengths hDℓ m
      (Finsupp.mem_support_iff.mpr hne)
    rw [ell_pow_hom lengths m, abs_mul, abs_of_pos (pow_pos hb m)] at hbd
    have h1 : beta ^ m * |observedLength ell d| ≤ beta ^ m * (D_ℓ / (beta - 1)) := by
      have hsub : (beta ^ m - 1) / (beta - 1) ≤ beta ^ m / (beta - 1) :=
        div_le_div_of_nonneg_right (by linarith) hbm1.le
      calc beta ^ m * |observedLength ell d|
          ≤ D_ℓ * ((beta ^ m - 1) / (beta - 1)) := hbd
        _ ≤ D_ℓ * (beta ^ m / (beta - 1)) := mul_le_mul_of_nonneg_left hsub hDℓ0
        _ = beta ^ m * (D_ℓ / (beta - 1)) := by ring
    exact (le_of_mul_le_mul_left h1 (pow_pos hb m)).trans (le_max_left _ _)
  have hrec : ∀ (m : ℕ) (w : B),
      (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ w.1) = (T ^ m) w ⟨0, h0⟩ := by
    intro m
    induction m with
    | zero =>
      intro w
      have h1 : normSqLau (muProd sigma s 0) = mon (0 : Fin (p + 1) → ℤ) := by
        simp [muProd, normSqLau, mon_zero]
      rw [h1, pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_apply]
      by_cases hw : w = ⟨0, h0⟩
      · subst hw; simp [mon]
      · have hwne : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
        simp [mon, AddMonoidAlgebra.coeff_single, hw, hwne.symm]
    | succ m ih =>
      intro w
      rw [normSqLau_muProd_succ_coeff, pow_succ', Matrix.mul_apply]
      -- Rewrite RHS `∑ d : B, T w d * (T^m) d 0` via `ih` and match nonzero terms with LHS!
      have hrhs : ∑ d : B, T w d * (T ^ m) d ⟨0, h0⟩ =
          ∑ d ∈ B, (normSqLau s).coeff (sigma.mat *ᵥ w.1 - d) *
            (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ d) := by
        rw [← Finset.sum_attach B]
        exact Finset.sum_congr rfl fun d _ => by rw [← ih d]
      rw [hrhs]
      -- Change variable `u ↦ M w - u` on LHS, noting every nonzero summand lands in `B`!
      set f : (Fin (p + 1) → ℤ) → ℤ := fun d =>
        (normSqLau s).coeff (sigma.mat *ᵥ w.1 - d) *
          (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ d)
      have hLHS : ∑ u ∈ (normSqLau s).coeff.support,
          (normSqLau s).coeff u *
            (normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ (sigma.mat *ᵥ w.1 - u)) =
          ∑ d ∈ (normSqLau s).coeff.support.image (fun u => sigma.mat *ᵥ w.1 - u), f d := by
        rw [Finset.sum_image (fun x _ y _ h => by
          have : sigma.mat *ᵥ w.1 - (sigma.mat *ᵥ w.1 - x) =
              sigma.mat *ᵥ w.1 - (sigma.mat *ᵥ w.1 - y) := congrArg (sigma.mat *ᵥ w.1 - ·) h
          simpa using this)]
        exact Finset.sum_congr rfl fun u _ => by simp [f]
      rw [hLHS]
      have eI_B : ∑ d ∈ (normSqLau s).coeff.support.image (fun u => sigma.mat *ᵥ w.1 - u) ∩ B, f d =
          ∑ d ∈ B, f d := by
        refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ => rfl)
        intro d hd
        simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hd
        have hnot : d ∉ (normSqLau s).coeff.support.image (fun u => sigma.mat *ᵥ w.1 - u) :=
          fun h => hd.2 h hd.1
        have hcoeff0 : (normSqLau s).coeff (sigma.mat *ᵥ w.1 - d) = 0 := by
          by_contra hne
          apply hnot
          exact Finset.mem_image.mpr ⟨sigma.mat *ᵥ w.1 - d, Finsupp.mem_support_iff.mpr hne,
            by abel⟩
        simp [f, hcoeff0]
      have eI_S : ∑ d ∈ (normSqLau s).coeff.support.image (fun u => sigma.mat *ᵥ w.1 - u) ∩ B, f d =
          ∑ d ∈ (normSqLau s).coeff.support.image (fun u => sigma.mat *ᵥ w.1 - u), f d := by
        refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left ?_ (fun _ _ => rfl)
        intro d hd
        simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hd
        have hd_notB : d ∉ B := hd.2 hd.1
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd.1
        have hP0 : (normSqLau (muProd sigma s m)).coeff
            ((sigma.mat ^ m) *ᵥ (sigma.mat *ᵥ w.1 - u)) = 0 := by
          by_contra hne
          apply hd_notB
          rw [hmemB]
          exact ⟨hℓ_conf m _ hne, hH_closed w.1 w.2 u hu⟩
        simp [f, hP0]
      rw [← eI_S, eI_B]
  refine ⟨B, h0, hK, T, fun _ _ => rfl, hrec, fun F hFK m => ?_⟩
  rw [l2Sq_mul_mu_eq_sum]
  have hsub : (normSqLau F).coeff.support ⊆ B := hFK.trans hK
  symm
  calc ∑ x ∈ B.attach, ((normSqLau F).coeff x.1 : ℝ) * (((T ^ m) x ⟨0, h0⟩ : ℤ) : ℝ)
      = ∑ x ∈ B.attach, ((normSqLau F).coeff x.1 : ℝ) *
          (((normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ x.1) : ℤ) : ℝ) :=
        Finset.sum_congr rfl fun x _ => by rw [← hrec m x]
    _ = ∑ w ∈ B, ((normSqLau F).coeff w : ℝ) *
          (((normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ w) : ℤ) : ℝ) :=
        Finset.sum_attach B (fun w => ((normSqLau F).coeff w : ℝ) *
          (((normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ w) : ℤ) : ℝ))
    _ = ∑ w ∈ (normSqLau F).coeff.support, ((normSqLau F).coeff w : ℝ) *
          (((normSqLau (muProd sigma s m)).coeff ((sigma.mat ^ m) *ᵥ w) : ℤ) : ℝ) := by
        symm
        exact Finset.sum_subset hsub fun w _ hw => by
          rw [Finsupp.notMem_support_iff.mp hw]; simp

/-- **Pisot tube cardinality bound:** the support of `muProd sigma s m` has size at most
`C_tube * β^m` for all `m : ℕ` (all `p ≥ 1`, all `q(0) ≠ 0`, no unit/primitivity assumptions). -/
theorem card_support_muProd_le (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (s : Lau (p + 1)) :
    ∃ C_tube : ℝ, 0 < C_tube ∧ ∀ m : ℕ,
      ((muProd sigma s m).coeff.support.card : ℝ) ≤ C_tube * beta ^ m := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  obtain ⟨I, fI, H, θ, hθ0, hθ1, hshrink, hsplit⟩ :=
    DigitOccupancy.full_split sigma (0 : Fin (p + 1)) pisot lengths
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  set D_ℓ : ℝ := ∑ u ∈ s.coeff.support, |observedLength ell u|
  have hDℓ0 : 0 ≤ D_ℓ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDℓ : ∀ u ∈ s.coeff.support, |observedLength ell u| ≤ D_ℓ := fun u hu =>
    Finset.single_le_sum (f := fun x => |observedLength ell x|) (fun _ _ => abs_nonneg _) hu
  set D_H : ℝ := ∑ u ∈ s.coeff.support, ‖H u‖
  have hDH0 : 0 ≤ D_H := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDH : ∀ u ∈ s.coeff.support, ‖H u‖ ≤ D_H := fun u hu =>
    Finset.single_le_sum (f := fun x => ‖H x‖) (fun _ _ => norm_nonneg _) hu
  have htube_sharp : ∀ (m : ℕ) (v : Fin (p + 1) → ℤ), v ∈ (muProd sigma s m).coeff.support →
      |observedLength ell v| ≤ D_ℓ * ((beta ^ m - 1) / (beta - 1)) ∧
      ‖H v‖ ≤ D_H * ((1 - θ ^ m) / (1 - θ)) := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have h1 : muProd sigma s 0 = mon (0 : Fin (p + 1) → ℤ) := by simp [muProd, mon_zero]
      rw [h1] at hv
      have hv0 : v = 0 := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hv (by simp [mon, AddMonoidAlgebra.coeff_single, hne])
      subst hv0
      simp [obs_zero]
    | succ m ih =>
      intro v hv
      rw [muProd_succ] at hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := support_mul_mem_add hv
      obtain ⟨u, hu, rfl⟩ := mem_support_mu_exists hv₂
      obtain ⟨h1ℓ, h1H⟩ := ih v₁ hv₁
      have hHpow : ∀ k : ℕ, ‖H ((sigma.mat ^ k) *ᵥ u)‖ ≤ θ ^ k * ‖H u‖ := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
          exact (hshrink _).trans (mul_le_mul_of_nonneg_left ihk hθ0)
      constructor
      · have h2 : |observedLength ell ((sigma.mat ^ m) *ᵥ u)| ≤ beta ^ m * D_ℓ := by
          rw [ell_pow_hom lengths m, abs_mul, abs_of_pos (pow_pos hb m)]
          exact mul_le_mul_of_nonneg_left (hDℓ u hu) (pow_pos hb m).le
        calc |observedLength ell (v₁ + (sigma.mat ^ m) *ᵥ u)|
            = |observedLength ell v₁ + observedLength ell ((sigma.mat ^ m) *ᵥ u)| := by
                rw [obsLen_add]
          _ ≤ |observedLength ell v₁| + |observedLength ell ((sigma.mat ^ m) *ᵥ u)| := abs_add_le _ _
          _ ≤ D_ℓ * ((beta ^ m - 1) / (beta - 1)) + beta ^ m * D_ℓ := add_le_add h1ℓ h2
          _ = D_ℓ * ((beta ^ (m + 1) - 1) / (beta - 1)) := by field_simp [hbm1.ne']; ring
      · have h2 : ‖H ((sigma.mat ^ m) *ᵥ u)‖ ≤ θ ^ m * D_H :=
          (hHpow m).trans (mul_le_mul_of_nonneg_left (hDH u hu) (pow_nonneg hθ0 m))
        calc ‖H (v₁ + (sigma.mat ^ m) *ᵥ u)‖
            = ‖H v₁ + H ((sigma.mat ^ m) *ᵥ u)‖ := by rw [map_add]
          _ ≤ ‖H v₁‖ + ‖H ((sigma.mat ^ m) *ᵥ u)‖ := norm_add_le _ _
          _ ≤ D_H * ((1 - θ ^ m) / (1 - θ)) + θ ^ m * D_H := add_le_add h1H h2
          _ = D_H * ((1 - θ ^ (m + 1)) / (1 - θ)) := by field_simp [h1mθ.ne']; ring
  set R_ℓ : ℝ := D_ℓ / (beta - 1)
  set R_H : ℝ := D_H / (1 - θ)
  have hRℓ0 : 0 ≤ R_ℓ := div_nonneg hDℓ0 hbm1.le
  have hRH0 : 0 ≤ R_H := div_nonneg hDH0 h1mθ.le
  have htube : ∀ (m : ℕ) (v : Fin (p + 1) → ℤ), v ∈ (muProd sigma s m).coeff.support →
      |observedLength ell v| ≤ R_ℓ * beta ^ m ∧ ‖H v‖ ≤ R_H := by
    intro m v hv
    obtain ⟨h1, h2⟩ := htube_sharp m v hv
    constructor
    · calc |observedLength ell v|
          ≤ D_ℓ * ((beta ^ m - 1) / (beta - 1)) := h1
        _ ≤ D_ℓ * (beta ^ m / (beta - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hbm1.le) hDℓ0
        _ = R_ℓ * beta ^ m := by simp only [R_ℓ]; ring
    · have hθm : 0 ≤ θ ^ m := pow_nonneg hθ0 m
      calc ‖H v‖
          ≤ D_H * ((1 - θ ^ m) / (1 - θ)) := h2
        _ ≤ D_H * (1 / (1 - θ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1mθ.le) hDH0
        _ = R_H := by simp only [R_H]; ring
  have coord : ∀ a : Fin (p + 1), ∃ (c W : ℝ) (φ : (Fin (p + 1) → ℤ) →+ ℝ), 0 ≤ W ∧
      (∀ E, |φ E| ≤ W * ‖H E‖) ∧
      ∀ E : Fin (p + 1) → ℤ, (E a : ℝ) = c * observedLength ell E + φ E := by
    intro a
    obtain ⟨c, W, φ, W0, hφ, hs⟩ := hsplit (Pi.single a 1)
    refine ⟨c, W, φ, W0, hφ, fun E => ?_⟩
    rw [← hs E]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp
  choose c W φ W0 hφ hcoord using coord
  -- For each integer bucket `k = ⌊ℓ(v)⌋`, every coordinate `v a` lies in a fixed-width integer interval!
  let rad : Fin (p + 1) → ℕ := fun a => ⌈|c a| + W a * R_H⌉₊ + 1
  let sliceBox : ℤ → Finset (Fin (p + 1) → ℤ) := fun k =>
    Fintype.piFinset fun a => Finset.Icc (⌊c a * (k : ℝ)⌋ - (rad a : ℤ))
      (⌊c a * (k : ℝ)⌋ + (rad a : ℤ))
  have hslice_card : ∀ k : ℤ, (sliceBox k).card = ∏ a : Fin (p + 1), (2 * rad a + 1) := by
    intro k
    simp only [sliceBox, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Int.card_Icc]
    omega
  set N_slice : ℕ := ∏ a : Fin (p + 1), (2 * rad a + 1)
  have hN_pos : 0 < (N_slice : ℝ) := by
    have : 0 < N_slice := Finset.prod_pos fun a _ => by omega
    exact_mod_cast this
  refine ⟨(N_slice : ℝ) * (2 * R_ℓ + 5), mul_pos hN_pos (by linarith), fun m => ?_⟩
  set K_m : ℤ := ⌈R_ℓ * beta ^ m⌉ + 1
  have hKm_nn : 0 ≤ K_m := by
    have h1 : (0 : ℝ) ≤ R_ℓ * beta ^ m := mul_nonneg hRℓ0 (pow_pos hb m).le
    have h2 : (0 : ℤ) ≤ ⌈R_ℓ * beta ^ m⌉ := Int.ceil_nonneg h1
    omega
  have hsub : (muProd sigma s m).coeff.support ⊆ (Finset.Icc (-K_m) K_m).biUnion sliceBox := by
    intro v hv
    obtain ⟨hℓv, hHv⟩ := htube m v hv
    rw [Finset.mem_biUnion]
    refine ⟨⌊observedLength ell v⌋, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hlo : -(R_ℓ * beta ^ m) ≤ observedLength ell v := (abs_le.mp hℓv).1
      have hhi : observedLength ell v ≤ R_ℓ * beta ^ m := (abs_le.mp hℓv).2
      have hceil := Int.le_ceil (R_ℓ * beta ^ m)
      have hfl1 := Int.floor_le (observedLength ell v)
      have hfl2 := Int.lt_floor_add_one (observedLength ell v)
      constructor
      · have : ((-K_m : ℤ) : ℝ) < (⌊observedLength ell v⌋ : ℝ) + 1 := by
          push_cast [K_m]; linarith
        have : -K_m < ⌊observedLength ell v⌋ + 1 := by exact_mod_cast this
        omega
      · have : (⌊observedLength ell v⌋ : ℝ) ≤ (K_m : ℝ) := by
          push_cast [K_m]; linarith
        exact_mod_cast this
    · rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_Icc]
      set k : ℤ := ⌊observedLength ell v⌋
      have hk1 : (k : ℝ) ≤ observedLength ell v := Int.floor_le _
      have hk2 : observedLength ell v < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff_ℓ : |observedLength ell v - (k : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hdev : |(v a : ℝ) - c a * (k : ℝ)| ≤ |c a| + W a * R_H := by
        rw [hcoord a v]
        have h1 : c a * observedLength ell v + φ a v - c a * (k : ℝ) =
            c a * (observedLength ell v - (k : ℝ)) + φ a v := by ring
        rw [h1]
        calc |c a * (observedLength ell v - (k : ℝ)) + φ a v|
            ≤ |c a * (observedLength ell v - (k : ℝ))| + |φ a v| := abs_add_le _ _
          _ = |c a| * |observedLength ell v - (k : ℝ)| + |φ a v| := by rw [abs_mul]
          _ ≤ |c a| * 1 + W a * ‖H v‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hdiff_ℓ (abs_nonneg _)) (hφ a v)
          _ ≤ |c a| + W a * R_H := by
              have := mul_le_mul_of_nonneg_left hHv (W0 a); linarith
      have hrad : |c a| + W a * R_H + 1 ≤ (rad a : ℝ) := by
        have := Nat.le_ceil (|c a| + W a * R_H)
        push_cast [rad]; linarith
      have hfk1 := Int.floor_le (c a * (k : ℝ))
      have hfk2 := Int.lt_floor_add_one (c a * (k : ℝ))
      have hlo : ((⌊c a * (k : ℝ)⌋ - (rad a : ℤ) : ℤ) : ℝ) ≤ (v a : ℝ) := by
        push_cast; linarith [(abs_le.mp hdev).1]
      have hhi : (v a : ℝ) ≤ ((⌊c a * (k : ℝ)⌋ + (rad a : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [(abs_le.mp hdev).2]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hcard_le : ((muProd sigma s m).coeff.support.card : ℝ) ≤
      (N_slice : ℝ) * ((2 * K_m + 1 : ℤ) : ℝ) := by
    have h1 : (muProd sigma s m).coeff.support.card ≤
        ((Finset.Icc (-K_m) K_m).biUnion sliceBox).card := Finset.card_le_card hsub
    have h2 : ((Finset.Icc (-K_m) K_m).biUnion sliceBox).card ≤
        ∑ k ∈ Finset.Icc (-K_m) K_m, (sliceBox k).card := Finset.card_biUnion_le
    have h3 : ∑ k ∈ Finset.Icc (-K_m) K_m, (sliceBox k).card =
        (Finset.Icc (-K_m) K_m).card * N_slice := by
      simp only [hslice_card, Finset.sum_const, smul_eq_mul]
    have h4 : ((Finset.Icc (-K_m) K_m).card : ℤ) = 2 * K_m + 1 := by
      rw [Int.card_Icc]; omega
    have h5 : ((muProd sigma s m).coeff.support.card : ℝ) ≤
        ((Finset.Icc (-K_m) K_m).card : ℝ) * (N_slice : ℝ) := by
      exact_mod_cast h1.trans (h2.trans_eq h3)
    have h6 : ((Finset.Icc (-K_m) K_m).card : ℝ) = ((2 * K_m + 1 : ℤ) : ℝ) := by exact_mod_cast h4
    rw [h6, mul_comm] at h5; exact h5
  have hKm_bd : ((2 * K_m + 1 : ℤ) : ℝ) ≤ (2 * R_ℓ + 5) * beta ^ m := by
    have hceil_lt : (⌈R_ℓ * beta ^ m⌉ : ℝ) < R_ℓ * beta ^ m + 1 := Int.ceil_lt_add_one _
    have hbm1_ge : (1 : ℝ) ≤ beta ^ m := one_le_pow₀ expands.le
    push_cast [K_m]
    linear_combination 2 * hceil_lt + 5 * hbm1_ge
  calc ((muProd sigma s m).coeff.support.card : ℝ)
      ≤ (N_slice : ℝ) * ((2 * K_m + 1 : ℤ) : ℝ) := hcard_le
    _ ≤ (N_slice : ℝ) * ((2 * R_ℓ + 5) * beta ^ m) :=
        mul_le_mul_of_nonneg_left hKm_bd hN_pos.le
    _ = (N_slice : ℝ) * (2 * R_ℓ + 5) * beta ^ m := by ring

/-- **Exact `L²` lower bound on `muProd sigma D.s m`** (`ALL p ≥ 2`, `ALL q(0) ≠ 0`, ZERO unit
or primitivity assumptions): by Cauchy-Schwarz on the Pisot tube + `all_p_s_l1_lower_bound`,
`c₀ * β^m ≤ l2Sq (muProd sigma D.s m)` for every `m : ℕ`. -/
theorem all_p_s_l2_lower_bound (hp2 : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ, c₀ * beta ^ m ≤ l2Sq (muProd sigma D.s m) := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  obtain ⟨C_tube, hCpos, hCtube⟩ := card_support_muProd_le pisot lengths D.s
  refine ⟨C_tube⁻¹, inv_pos.mpr hCpos, fun m => ?_⟩
  have hl1 : beta ^ m ≤ l1Norm (muProd sigma D.s m) :=
    all_p_s_l1_lower_bound hp2 pisot lengths Dsp hpq hq0 D m
  have hcs : (l1Norm (muProd sigma D.s m)) ^ 2 ≤
      ((muProd sigma D.s m).coeff.support.card : ℝ) * l2Sq (muProd sigma D.s m) := by
    unfold l1Norm wt l2Sq
    have e1 : ∑ v ∈ (muProd sigma D.s m).coeff.support,
        |((muProd sigma D.s m).coeff v : ℝ)| * 1 =
        ∑ v ∈ (muProd sigma D.s m).coeff.support, |((muProd sigma D.s m).coeff v : ℝ)| :=
      Finset.sum_congr rfl fun _ _ => mul_one _
    have e2 : ∑ v ∈ (muProd sigma D.s m).coeff.support,
        ((muProd sigma D.s m).coeff v : ℝ) ^ 2 =
        ∑ v ∈ (muProd sigma D.s m).coeff.support, |((muProd sigma D.s m).coeff v : ℝ)| ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
    rw [e1, e2]
    exact sq_sum_le_card_mul_sum_sq
  have hbm_pos : 0 < beta ^ m := pow_pos hb m
  have hsq : beta ^ m * beta ^ m ≤ (C_tube * beta ^ m) * l2Sq (muProd sigma D.s m) := by
    calc beta ^ m * beta ^ m
        = (beta ^ m) ^ 2 := (sq _).symm
      _ ≤ (l1Norm (muProd sigma D.s m)) ^ 2 :=
          pow_le_pow_left₀ hbm_pos.le hl1 2
      _ ≤ ((muProd sigma D.s m).coeff.support.card : ℝ) * l2Sq (muProd sigma D.s m) := hcs
      _ ≤ (C_tube * beta ^ m) * l2Sq (muProd sigma D.s m) :=
          mul_le_mul_of_nonneg_right (hCtube m) (l2Sq_nonneg _)
  have h1 : beta ^ m ≤ C_tube * l2Sq (muProd sigma D.s m) := by
    have : beta ^ m * beta ^ m ≤ beta ^ m * (C_tube * l2Sq (muProd sigma D.s m)) := by
      linarith
    exact le_of_mul_le_mul_left this hbm_pos
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hCpos).le
  rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at h2
  exact h2

end BalanceTransfer

/-! ## Section 3. Iterated adjoint law and cancelled volume split -/

section IteratedAdjoint

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- `m`-step iterated determinant factorization:
`det (projSubLauIter Dsp m) = muProd sigma r m * muProd sigma s m`. -/
theorem det_projSubLauIter_eq_mul (Dsp : SplitData sigma) {r s : Lau (p + 1)}
    (hfac : (projSubLau Dsp).det = r * s) (m : ℕ) :
    (projSubLauIter Dsp m).det = muProd sigma r m * muProd sigma s m := by
  induction m with
  | zero => simp [projSubLauIter_zero, muProd]
  | succ m ih =>
    have hdet_map : ((projSubLauIter Dsp m).map (mu sigma 1)).det =
        mu sigma 1 (projSubLauIter Dsp m).det :=
      (RingHom.map_det (mu sigma 1) (projSubLauIter Dsp m)).symm
    rw [projSubLauIter_succ, Matrix.det_mul, hdet_map, ih, map_mul]
    have hmu_prod : ∀ f : Lau (p + 1), f * mu sigma 1 (muProd sigma f m) = muProd sigma f (m + 1) := by
      intro f
      calc f * mu sigma 1 (muProd sigma f m)
          = mu sigma 0 f * ∏ i ∈ Finset.range m, mu sigma 1 (mu sigma i f) := by
            rw [mu_zero_level, muProd, map_prod]
        _ = mu sigma 0 f * ∏ i ∈ Finset.range m, mu sigma (i + 1) f :=
            congrArg (mu sigma 0 f * ·) (Finset.prod_congr rfl fun i _ => by rw [mu_comp])
        _ = (∏ i ∈ Finset.range m, mu sigma (i + 1) f) * mu sigma 0 f := mul_comm _ _
        _ = muProd sigma f (m + 1) := (Finset.prod_range_succ' (fun i => mu sigma i f) m).symm
    rw [hfac]
    calc r * s * (mu sigma 1 (muProd sigma r m) * mu sigma 1 (muProd sigma s m))
        = (r * mu sigma 1 (muProd sigma r m)) * (s * mu sigma 1 (muProd sigma s m)) := by ring
      _ = muProd sigma r (m + 1) * muProd sigma s (m + 1) := by rw [hmu_prod r, hmu_prod s]

/-- **Iterated adjoint rigidity (`ALL p ≥ 2`, `ALL q(0) ≠ 0`):**
`μ_m(θ) ᵥ* adj(A_{P, m}) = R_m • (θ - G_1(m) • bdRow Dsp)` for every `m : ℕ`, where
`R_m = muProd sigma r m` and `G_1(m) = ∑ j < m, P_j * μ_j(Γ)`. -/
theorem iterated_adjoint_law (Dsp : SplitData sigma)
    {r s Γ : Lau (p + 1)} {θ : Fin (p + 1) → Lau (p + 1)}
    (hs : s ≠ 0) (fs : Dsp.projLau s = s) (hb : 0 < beta)
    (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (hfac : (projSubLau Dsp).det = r * s)
    (heig : (θ - Γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (θ b))) (m : ℕ) :
    let G₁ : Lau (p + 1) := ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j Γ
    (fun b => mu sigma m (θ b)) ᵥ* (projSubLauIter Dsp m).adjugate =
      muProd sigma r m • (θ - G₁ • bdRow Dsp) := by
  dsimp only
  set G₁ : Lau (p + 1) := ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j Γ
  have hiter := wedge_eigen_iter Dsp heig m
  dsimp only at hiter
  have hmul : (muProd sigma s m • (fun b => mu sigma m (θ b))) ᵥ* (projSubLauIter Dsp m).adjugate =
      (muProd sigma r m * muProd sigma s m) • (θ - G₁ • bdRow Dsp) := by
    rw [← hiter, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      det_projSubLauIter_eq_mul Dsp hfac m]
  have hmu_ne : ∀ j : ℕ, mu sigma j s ≠ 0 := by
    intro j
    induction j with
    | zero => rwa [mu_zero_level]
    | succ j ihj =>
      have h1 : mu sigma (j + 1) s = mu sigma 1 (mu sigma j s) := (mu_comp sigma j 1 s).symm
      rw [h1]
      exact Dsp.mu_one_ne_zero hb nil lengths (projLau_mu_fix Dsp fs j) ihj
  have hPm_ne : muProd sigma s m ≠ 0 := by
    clear hiter hmul G₁
    induction m with
    | zero => simp [muProd]
    | succ k ih =>
      rw [muProd_succ]
      exact mul_ne_zero ih (hmu_ne k)
  funext a
  have ha := congrFun hmul a
  simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul] at ha ⊢
  have heq : muProd sigma s m *
      (((fun b => mu sigma m (θ b)) ᵥ* (projSubLauIter Dsp m).adjugate) a -
        muProd sigma r m * (θ - G₁ • bdRow Dsp) a) = 0 := by
    linear_combination ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hPm_ne)

end IteratedAdjoint

end PisotSpec.BalanceRigidity


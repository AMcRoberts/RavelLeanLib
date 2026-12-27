import Foundations.Substitutions.Dynamics.SupportGeometry
import Foundations.Substitutions.Dynamics.SplitConclusions

/-!
# Dimension-Free Skew Rigidity (`SkewRigidity.lean` — Pillar 15)

All-`p` (`n = p + 1`, arbitrary `p ≥ 1`), all-places, unit-free (`q(0) ≠ 0`) consequences of
`AllPTrapData` from `SupportGeometry.lean`:
1. `all_p_quot_coeff_uniform_bound`: uniform `L^∞` coefficient bound on
   `wt a₀ * muProd sigma s m * mu sigma m κ₀` across all inflation levels `m` and lattice points `u`.
2. `all_p_s_unit_extremes`: exact unit extreme coefficients `|lcLen ell s| = |tcLen ell s| = 1`.
3. `projSubLauIter` and `all_p_m_step_congruence`:
   `(projSubLauIter Dsp m)ᵀ * Φhat * projSubLauIter Dsp m = muProd sigma s m • Φhat.map (mu sigma m)`.
4. `all_p_s_ell_diameter_box`: exact `ell`-support interval and diameter bounding box for `(s, Φhat)`.
5. `all_p_stochastic_osc_contraction`: column-stochastic `dT`-normalized contraction
   `|evExp (t • ell) s| * osc(beta * t) ≤ osc(t)` for every real `t ≠ 0`.
6. `all_p_s_periodic_bound`: periodic-orbit spectral bound `‖∏_{j<d} evj j s‖ ≤ beta ^ d`
   simultaneously across ALL `M`-periodic unitary characters (all moduli, no single-prime restriction).
7. `all_p_s_l2_sqrt_beta_bound`: Parseval `L^2` bound `∑_u |coeff F_m u|^2 ≤ C * beta ^ m`
   (giving `L^2` growth rate `≤ √beta` across the entire `p`-torus `𝕋^p`).
8. `jacobi_adjugate_two_by_two_dvd` and `all_p_det_eq_r_mul_s`: dimension-free Jacobi complementary
   minor divisibility upgrading `s ∣ det(A_P)^2` to the exact UFD factorization
   `(projSubLau Dsp).det = r * s` in `Dsp.projLau.range` for every `p ≥ 1` and every `q(0) ≠ 0`.
-/

namespace PisotSpec.SkewRigidity

open Matrix Subst Polynomial PisotSpec PisotSpec.SplitSlow PisotSpec.RootArithmetic
open PisotSpec.ChainSpeed PisotSpec.ChainArity PisotSpec.SupportGeometry
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

/-! ### Elementary support, projection, and growth helpers -/

private theorem observedLength_proj_eq {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    (v : Fin n → ℤ) :
    observedLength ell (Dsp.P *ᵥ v) = observedLength ell v := by
  have h := taylorCoeff_projLau lengths hb Dsp 1 (mon v)
  rw [Dsp.projLau_mon, taylorCoeff_one_idx, taylorCoeff_one_idx, ev_mon, ev_mon] at h
  exact h

private theorem mem_support_mu_exists {sigma : Subst n} {k : ℕ} {f : Lau n} {w : Fin n → ℤ}
    (hw : w ∈ (mu sigma k f).coeff.support) :
    ∃ v ∈ f.coeff.support, (sigma.mat ^ k) *ᵥ v = w := by
  by_contra hnone
  push Not at hnone
  apply Finsupp.mem_support_iff.mp hw
  conv_lhs => rw [expand f, map_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [mu_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hnone v hv)]

private theorem mem_support_mul_exists {A B : Lau n} {w : Fin n → ℤ}
    (hw : w ∈ (A * B).coeff.support) :
    ∃ u ∈ A.coeff.support, ∃ v ∈ B.coeff.support, u + v = w := by
  by_contra hnone
  push Not at hnone
  apply Finsupp.mem_support_iff.mp hw
  conv_lhs => rw [expand A, expand B, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_neg (hnone u hu v hv)]

theorem coeff_mul_abs_le_wt_mul {f g : Lau n} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ w : Fin n → ℤ, |(g.coeff w : ℝ)| ≤ M) (u : Fin n → ℤ) :
    |((f * g).coeff u : ℝ)| ≤ wt (fun _ => 1) f * M := by
  have hexp : f * g = ∑ v ∈ f.coeff.support, (f.coeff v : ℤ) • (mon v * g) := by
    conv_lhs => rw [expand f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : AddMonoidAlgebra.single v (f.coeff v) = (f.coeff v : ℤ) • mon v := by
      rw [mon, AddMonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_mul_assoc]
  have hcoeff : ((f * g).coeff u : ℝ) =
      ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * ((mon v * g).coeff u : ℝ) := by
    rw [hexp]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rw [hcoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold wt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [abs_mul, mul_one, coeff_mon_mul]
  exact mul_le_mul_of_nonneg_left (hg (-v + u)) (abs_nonneg _)

theorem coeff_sub_one_mul_abs_le {v : Fin n → ℤ} {g : Lau n} {M : ℝ}
    (hg : ∀ w : Fin n → ℤ, |(g.coeff w : ℝ)| ≤ M) (u : Fin n → ℤ) :
    |(((mon v - 1) * g).coeff u : ℝ)| ≤ 2 * M := by
  have hsub : (mon v - 1) * g = mon v * g - g := by rw [sub_mul, one_mul]
  rw [hsub]
  have hc : ((mon v * g - g).coeff u : ℝ) = (g.coeff (-v + u) : ℝ) - (g.coeff u : ℝ) := by
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mon_mul, Int.cast_sub]
  rw [hc]
  calc |(g.coeff (-v + u) : ℝ) - (g.coeff u : ℝ)|
      ≤ |(g.coeff (-v + u) : ℝ)| + |(g.coeff u : ℝ)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hg (-v + u)) (hg u)
    _ = 2 * M := by ring

theorem nrm_infl_le_C_mul_pow {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Z : Fin n → Lau n) :
    ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ m : ℕ, nrm (infl sigma m Z) ≤ C_Z * beta ^ m := by
  have hinv_nn : 0 ≤ ∑ a : Fin n, (ell a)⁻¹ :=
    Finset.sum_nonneg fun a _ => (inv_pos.mpr (lengths.1 a)).le
  have hell_nn : 0 ≤ ∑ b : Fin n, ell b := Finset.sum_nonneg fun b _ => (lengths.1 b).le
  have hZ_nn : 0 ≤ nrm Z := TileChains.nrm_nonneg Z
  let C_Z : ℝ := ((∑ a : Fin n, (ell a)⁻¹) * (∑ b : Fin n, ell b)) * nrm Z + 1
  have hC_Z0 : 0 < C_Z := by dsimp only [C_Z]; positivity
  refine ⟨C_Z, hC_Z0, fun m => ?_⟩
  have hexp : infl sigma m Z =
      ∑ b : Fin n, ∑ v ∈ (Z b).coeff.support,
        ((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v) := by
    unfold infl
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [expand (Z b)]
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mu_single]
    have h1 : AddMonoidAlgebra.single ((sigma.mat ^ m) *ᵥ v) ((Z b).coeff v) =
        ((Z b).coeff v) • mon ((sigma.mat ^ m) *ᵥ v) := by
      rw [mon, AddMonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_assoc, mon_chain, add_zero]
  rw [hexp]
  refine (nrm_finsum_le _ _).trans ?_
  have hterm : ∀ b : Fin n,
      nrm (∑ v ∈ (Z b).coeff.support,
        ((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v)) ≤
      ((∑ a : Fin n, (ell a)⁻¹) * ell b) * beta ^ m * wt (fun _ => 1) (Z b) := by
    intro b
    refine (nrm_finsum_le _ _).trans ?_
    have h1 : ∀ v ∈ (Z b).coeff.support,
        nrm (((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v)) ≤
        ((∑ a : Fin n, (ell a)⁻¹) * ell b) * beta ^ m * |((Z b).coeff v : ℝ)| := by
      intro v _
      have hsm : nrm (((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v)) ≤
          |((Z b).coeff v : ℝ)| * nrm (chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v)) := by
        have h := nrm_smul_le (((Z b).coeff v : ℤ) • (1 : Lau n))
          (chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v))
        have hwt1 : wt (fun _ => 1) (((Z b).coeff v : ℤ) • (1 : Lau n)) ≤ |((Z b).coeff v : ℝ)| := by
          unfold wt
          have hsub : (((Z b).coeff v : ℤ) • (1 : Lau n)).coeff.support ⊆ {0} := by
            intro w hw; rw [Finset.mem_singleton]; by_contra hw0
            apply Finsupp.mem_support_iff.mp hw
            change ((Z b).coeff v : ℤ) * (mon (0 : Fin n → ℤ)).coeff w = 0
            simp [mon, AddMonoidAlgebra.coeff_single, Ne.symm hw0]
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
          simp only [Finset.sum_singleton, mul_one]
          have hc0 : (((Z b).coeff v : ℤ) • (1 : Lau n)).coeff 0 = (Z b).coeff v := by
            change ((Z b).coeff v : ℤ) * (mon (0 : Fin n → ℤ)).coeff 0 = (Z b).coeff v
            simp [mon]
          rw [hc0]
        have hseq : (((Z b).coeff v : ℤ) • (1 : Lau n)) •
            chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v) =
            ((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v) := by
          funext a; simp [Pi.smul_apply, smul_eq_mul]
        rw [hseq] at h
        exact h.trans (mul_le_mul_of_nonneg_right hwt1 (TileChains.nrm_nonneg _))
      have hch := (SplitSlow.nrm_chain_le (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v)).trans
        (length_le_len lengths (sigma.iter m b))
      rw [sigma.len_iter lengths m b] at hch
      calc nrm (((Z b).coeff v : ℤ) • chain (sigma.iter m b) ((sigma.mat ^ m) *ᵥ v))
          ≤ |((Z b).coeff v : ℝ)| * ((∑ a, (ell a)⁻¹) * (beta ^ m * ell b)) :=
            hsm.trans (mul_le_mul_of_nonneg_left hch (abs_nonneg _))
        _ = ((∑ a, (ell a)⁻¹) * ell b) * beta ^ m * |((Z b).coeff v : ℝ)| := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hinv_nn (lengths.1 b).le) (pow_pos hb m).le)
    unfold wt; exact le_of_eq (Finset.sum_congr rfl fun v _ => (mul_one _).symm)
  refine (Finset.sum_le_sum fun b _ => hterm b).trans ?_
  have hle_sum : ∀ b : Fin n, ell b ≤ ∑ c : Fin n, ell c := fun b =>
    Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ b)
  have hbound : ∑ b : Fin n, ((∑ a, (ell a)⁻¹) * ell b) * beta ^ m * wt (fun _ => 1) (Z b) ≤
      ((∑ a, (ell a)⁻¹) * (∑ c, ell c)) * nrm Z * beta ^ m := by
    calc ∑ b : Fin n, ((∑ a, (ell a)⁻¹) * ell b) * beta ^ m * wt (fun _ => 1) (Z b)
        ≤ ∑ b : Fin n, ((∑ a, (ell a)⁻¹) * (∑ c, ell c)) * beta ^ m * wt (fun _ => 1) (Z b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle_sum b) hinv_nn)
              (pow_pos hb m).le) (wt_nonneg one_pos' _)
      _ = ((∑ a, (ell a)⁻¹) * (∑ c, ell c)) * nrm Z * beta ^ m := by
          rw [← Finset.mul_sum]; unfold nrm; ring
  dsimp only [C_Z]
  linear_combination hbound + pow_pos hb m

/-! ### 1. Uniform `L^∞` coefficient bound on `AllPTrapData` (ALL `p ≥ 1`, ALL `q(0) ≠ 0`) -/

/-- **All-`p` uniform `L^∞` coefficient bound**: for EVERY `p ≥ 1`, EVERY `q(0) ≠ 0`, EVERY `m : ℕ`,
and EVERY lattice vector `u`, every coefficient of `wt a₀ * muProd sigma D.s m * mu sigma m κ₀` is
bounded by a constant independent of `m` and `u`. -/
theorem all_p_quot_coeff_uniform_bound {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q) :
    let wt0 : Lau (p + 1) := Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)
    let κ₀ : Lau (p + 1) := (D.Φhat *ᵥ Dsp.projChain D.Z_trap) D.a₀
    ∀ (m : ℕ) (u : Fin (p + 1) → ℤ),
      |((wt0 * muProd sigma D.s m * mu sigma m κ₀).coeff u : ℝ)| ≤
        2 * ((∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j)) * nrm D.Z_trap) := by
  intro wt0 κ₀ m u
  have hq := (D.quot_pow D.Z_trap D.Z_trap_bd m).symm
  change wt0 * muProd sigma D.s m * mu sigma m κ₀ =
    mu sigma m wt0 * (D.Φhat *ᵥ Dsp.projChain (infl sigma m D.Z_trap)) D.a₀ at hq
  rw [hq]
  have hmu_wt0 : mu sigma m wt0 = mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single D.a₀ 1)) - 1 := by
    dsimp only [wt0]
    rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon]
  rw [hmu_wt0]
  refine coeff_sub_one_mul_abs_le (fun w => ?_) u
  have hmv : (((D.Φhat *ᵥ Dsp.projChain (infl sigma m D.Z_trap)) D.a₀).coeff w : ℝ) =
      ∑ j : Fin (p + 1), ((D.Φhat D.a₀ j * Dsp.projChain (infl sigma m D.Z_trap) j).coeff w : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Int.cast_sum]
  rw [hmv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact coeff_mul_abs_le_wt_mul (TileChains.nrm_nonneg D.Z_trap)
    (fun v => projChain_infl_coeff_abs_le hb lengths Dsp D.Z_trap m j v) w

/-! ### 2. Exact unit extreme coefficients of `D.s` (ALL `p ≥ 1`, ALL `q(0) ≠ 0`) -/

/-- **All-`p` unit extreme coefficients of `D.s`**: for EVERY `p ≥ 1` and EVERY `q(0) ≠ 0`,
both the leading and trailing `ell`-coefficients of `D.s` are `±1`. -/
theorem all_p_s_unit_extremes {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) :
    |lcLen ell D.s D.hs| = 1 ∧ |tcLen ell D.s D.hs| = 1 := by
  let wt0 : Lau (p + 1) := Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)
  let κ₀ : Lau (p + 1) := (D.Φhat *ᵥ Dsp.projChain D.Z_trap) D.a₀
  have fwt0 : Dsp.projLau wt0 = wt0 := projLau_idem Dsp _
  have fκ₀ : Dsp.projLau κ₀ = κ₀ := by
    simp only [κ₀, Matrix.mulVec, dotProduct, map_sum, SplitData.projChain]
    refine Finset.sum_congr rfl fun j _ => by rw [Dsp.projLau_mul, D.fΦ, projLau_idem]
  have hwt0_ne : wt0 ≠ 0 := by
    intro h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
      ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
    exact (lengths.1 D.a₀).ne' hev
  have hκ₀_ne : κ₀ ≠ 0 := D.detects_trap
  have hmu_s_ne : ∀ j : ℕ, mu sigma j D.s ≠ 0 := fun j => by
    induction j with
    | zero => rw [mu_zero_level]; exact D.hs
    | succ j ih =>
      have hstep : mu sigma (j + 1) D.s = mu sigma 1 (mu sigma j D.s) := by
        rw [mu_comp, Nat.add_comm j 1]
      rw [hstep]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu D.fs j) ih
  have hprod_ne : ∀ m : ℕ, muProd sigma D.s m ≠ 0 := fun m => by
    induction m with
    | zero => simp [muProd]
    | succ m ih => rw [muProd_succ]; exact mul_ne_zero ih (hmu_s_ne m)
  have hmu_κ_ne : ∀ m : ℕ, mu sigma m κ₀ ≠ 0 := fun m => by
    induction m with
    | zero => rw [mu_zero_level]; exact hκ₀_ne
    | succ m ih =>
      have hstep : mu sigma (m + 1) κ₀ = mu sigma 1 (mu sigma m κ₀) := by
        rw [mu_comp, Nat.add_comm m 1]
      rw [hstep]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fκ₀ m) ih
  have hunif := all_p_quot_coeff_uniform_bound hb lengths Dsp D
  let C : ℝ := 2 * ((∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j)) * nrm D.Z_trap)
  have hgen : ∀ (phi : (Fin (p + 1) → ℤ) → ℝ)
      (_hadd : ∀ u v, phi (u + v) = phi u + phi v)
      (_hinj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → phi u = phi v → u = v)
      (_hM : ∀ v, Dsp.P *ᵥ v = v → phi ((sigma.mat ^ 1) *ᵥ v) = beta * phi v),
      |SplitSlow.topCoeff phi D.s D.hs| = 1 := by
    intro phi hadd hinj hM
    have htop_mu_s : ∀ j : ℕ,
        SplitSlow.topCoeff phi (mu sigma j D.s) (hmu_s_ne j) = SplitSlow.topCoeff phi D.s D.hs := by
      intro j
      induction j with
      | zero => congr 1; exact mu_zero_level D.s
      | succ j ih =>
        have hstep : mu sigma (j + 1) D.s = mu sigma 1 (mu sigma j D.s) := by
          rw [mu_comp, Nat.add_comm j 1]
        have h1 : SplitSlow.topCoeff phi (mu sigma (j + 1) D.s) (hmu_s_ne (j + 1)) =
            SplitSlow.topCoeff phi (mu sigma 1 (mu sigma j D.s))
              (Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu D.fs j) (hmu_s_ne j)) := by
          congr 1
        rw [h1, Dsp.topCoeff_mu_one hb hM hinj (Dsp.projLau_fix_mu D.fs j) (hmu_s_ne j) _, ih]
    have htop_prod : ∀ m : ℕ,
        SplitSlow.topCoeff phi (muProd sigma D.s m) (hprod_ne m) =
          (SplitSlow.topCoeff phi D.s D.hs) ^ m := by
      intro m
      induction m with
      | zero =>
        have h1 : muProd sigma D.s 0 = 1 := by simp [muProd]
        have hsupp1 : (muProd sigma D.s 0).coeff.support = {0} := by
          rw [h1]; change (mon (0 : Fin (p + 1) → ℤ)).coeff.support = {0}; simp [mon]
        have hpt : topPt phi (muProd sigma D.s 0) (hprod_ne 0) = 0 := by
          refine topPt_eq_of_inj (hprod_ne 0)
            (fun u v hu hv e => hinj u v (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs 0]; exact hu))
              (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs 0]; exact hv)) e) ?_ ?_
          · rw [h1]; change (mon (0 : Fin (p + 1) → ℤ)).coeff 0 ≠ 0; simp [mon]
          · unfold topVal
            refine le_antisymm (Finset.le_sup' _ (by rw [hsupp1]; simp))
              (Finset.sup'_le _ _ fun v hv => by rw [hsupp1, Finset.mem_singleton] at hv; rw [hv])
        unfold SplitSlow.topCoeff
        rw [hpt, h1, pow_zero]
        change (mon (0 : Fin (p + 1) → ℤ)).coeff 0 = 1
        simp [mon]
      | succ m ih =>
        have heq : SplitSlow.topCoeff phi (muProd sigma D.s (m + 1)) (hprod_ne (m + 1)) =
            SplitSlow.topCoeff phi (muProd sigma D.s m * mu sigma m D.s)
              (mul_ne_zero (hprod_ne m) (hmu_s_ne m)) := by
          congr 1; exact muProd_succ D.s m
        rw [heq, Dsp.topCoeff_mul hadd hinj (Dsp.projLau_muProd D.fs m) (Dsp.projLau_fix_mu D.fs m)
          (hprod_ne m) (hmu_s_ne m) _, ih, htop_mu_s m, pow_succ]
    have htop_mu_κ : ∀ m : ℕ,
        SplitSlow.topCoeff phi (mu sigma m κ₀) (hmu_κ_ne m) = SplitSlow.topCoeff phi κ₀ hκ₀_ne := by
      intro m
      induction m with
      | zero => congr 1; exact mu_zero_level κ₀
      | succ m ih =>
        have hstep : mu sigma (m + 1) κ₀ = mu sigma 1 (mu sigma m κ₀) := by
          rw [mu_comp, Nat.add_comm m 1]
        have h1 : SplitSlow.topCoeff phi (mu sigma (m + 1) κ₀) (hmu_κ_ne (m + 1)) =
            SplitSlow.topCoeff phi (mu sigma 1 (mu sigma m κ₀))
              (Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fκ₀ m) (hmu_κ_ne m)) := by
          congr 1
        rw [h1, Dsp.topCoeff_mu_one hb hM hinj (Dsp.projLau_fix_mu fκ₀ m) (hmu_κ_ne m) _, ih]
    have hwt0_ge : (1 : ℝ) ≤ |(SplitSlow.topCoeff phi wt0 hwt0_ne : ℝ)| := by
      have hspec := topPt_spec_of_inj hwt0_ne (fun u v hu hv e => hinj u v
        (Dsp.projLau_support (by rw [fwt0]; exact hu))
        (Dsp.projLau_support (by rw [fwt0]; exact hv)) e)
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hspec.1)
    have hκ0_ge : (1 : ℝ) ≤ |(SplitSlow.topCoeff phi κ₀ hκ₀_ne : ℝ)| := by
      have hspec := topPt_spec_of_inj hκ₀_ne (fun u v hu hv e => hinj u v
        (Dsp.projLau_support (by rw [fκ₀]; exact hu))
        (Dsp.projLau_support (by rw [fκ₀]; exact hv)) e)
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hspec.1)
    have hbound : ∀ m : ℕ, |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m ≤ C := by
      intro m
      have h1_ne : wt0 * muProd sigma D.s m ≠ 0 := mul_ne_zero hwt0_ne (hprod_ne m)
      have h2_ne : wt0 * muProd sigma D.s m * mu sigma m κ₀ ≠ 0 := mul_ne_zero h1_ne (hmu_κ_ne m)
      have f1 : Dsp.projLau (wt0 * muProd sigma D.s m) = wt0 * muProd sigma D.s m := by
        rw [Dsp.projLau_mul, fwt0, Dsp.projLau_muProd D.fs m]
      have htc2 := Dsp.topCoeff_mul hadd hinj f1 (Dsp.projLau_fix_mu fκ₀ m) h1_ne (hmu_κ_ne m) h2_ne
      have htc1 := Dsp.topCoeff_mul hadd hinj fwt0 (Dsp.projLau_muProd D.fs m) hwt0_ne (hprod_ne m) h1_ne
      rw [htc1, htop_prod m, htop_mu_κ m] at htc2
      have hle := hunif m (topPt phi (wt0 * muProd sigma D.s m * mu sigma m κ₀) h2_ne)
      change |(SplitSlow.topCoeff phi (wt0 * muProd sigma D.s m * mu sigma m κ₀) h2_ne : ℝ)| ≤ C at hle
      rw [htc2, Int.cast_mul, Int.cast_mul, Int.cast_pow, abs_mul, abs_mul, abs_pow] at hle
      have hprod_ge : (1 : ℝ) ≤ |(SplitSlow.topCoeff phi wt0 hwt0_ne : ℝ)| *
          |(SplitSlow.topCoeff phi κ₀ hκ₀_ne : ℝ)| :=
        (one_mul (1:ℝ)).symm.le.trans (mul_le_mul hwt0_ge hκ0_ge zero_le_one (zero_le_one.trans hwt0_ge))
      have hrearr : |(SplitSlow.topCoeff phi wt0 hwt0_ne : ℝ)| *
          |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m * |(SplitSlow.topCoeff phi κ₀ hκ₀_ne : ℝ)| =
          |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m *
            (|(SplitSlow.topCoeff phi wt0 hwt0_ne : ℝ)| * |(SplitSlow.topCoeff phi κ₀ hκ₀_ne : ℝ)|) := by
        ring
      rw [hrearr] at hle
      calc |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m
          = |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m * 1 := (mul_one _).symm
        _ ≤ |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m *
              (|(SplitSlow.topCoeff phi wt0 hwt0_ne : ℝ)| * |(SplitSlow.topCoeff phi κ₀ hκ₀_ne : ℝ)|) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ ≤ C := hle
    have hs_ge1 : (1 : ℤ) ≤ |SplitSlow.topCoeff phi D.s D.hs| := by
      have hspec := topPt_spec_of_inj D.hs (fun u v hu hv e => hinj u v
        (Dsp.projLau_support (by rw [D.fs]; exact hu))
        (Dsp.projLau_support (by rw [D.fs]; exact hv)) e)
      exact Int.one_le_abs (Finsupp.mem_support_iff.mp hspec.1)
    by_contra hne1
    have hge2 : (2 : ℝ) ≤ |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| := by
      have : (2 : ℤ) ≤ |SplitSlow.topCoeff phi D.s D.hs| := by omega
      exact_mod_cast this
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hpow : (2 : ℝ) ^ m ≤ |(SplitSlow.topCoeff phi D.s D.hs : ℝ)| ^ m :=
      pow_le_pow_left₀ (by norm_num) hge2 m
    linarith [hbound m]
  have hinj_ell : ∀ u v : Fin (p + 1) → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  refine ⟨?_, ?_⟩
  · exact hgen (observedLength ell) (ell_add_hom ell) hinj_ell
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one])
  · exact hgen (fun v => -observedLength ell v) (negell_add_hom ell)
      (fun u v hu hv e => hinj_ell u v hu hv (neg_inj.mp e))
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]; ring)

/-! ### 3. `m`-step iterated projected substitution matrix & skew congruence (ALL `p ≥ 1`) -/

/-- The `m`-step `P`-projected substitution matrix: entry `(i, j)` collects the `P`-projected
positions of letter `i` inside `sigma.iter m j`. -/
noncomputable def projSubLauIter {sigma : Subst n} (Dsp : SplitData sigma) (m : ℕ) :
    Matrix (Fin n) (Fin n) (Lau n) :=
  Matrix.of fun i j => Dsp.projLau (chain (sigma.iter m j) 0 i)

theorem projSubLauIter_zero {sigma : Subst n} (Dsp : SplitData sigma) :
    projSubLauIter Dsp 0 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [projSubLauIter, Matrix.of_apply, Subst.iter, Matrix.one_apply, chain, Pi.add_apply,
    Pi.single_apply, Pi.zero_apply, add_zero]
  by_cases hij : i = j
  · subst hij; simp [mon_zero]
  · simp [hij]

theorem projSubLauIter_succ {sigma : Subst n} (Dsp : SplitData sigma) (m : ℕ) :
    projSubLauIter Dsp (m + 1) = projSubLau Dsp * (projSubLauIter Dsp m).map (mu sigma 1) := by
  refine Matrix.ext fun i j => ?_
  have hinfl : infl sigma 1 (chain (sigma.iter m j) 0) = chain (sigma.iter (m + 1) j) 0 := by
    rw [infl_chain, Matrix.mulVec_zero]
    have hflat : (sigma.iter m j).flatMap (sigma.iter 1) = sigma.iter (m + 1) j := by
      rw [Subst.iter_succ]
      exact List.flatMap_congr fun a _ => by simp [Subst.iter]
    rw [hflat]
  have h1 := congrFun (projChain_infl_one_eq_mulVec_general Dsp (chain (sigma.iter m j) 0)) i
  rw [hinfl] at h1
  simpa only [projSubLauIter, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.mulVec, dotProduct, SplitData.projChain] using h1

/-- **All-`p` `m`-step skew congruence**: for EVERY `p ≥ 1`, EVERY `q(0) ≠ 0`, and EVERY `m : ℕ`,
`(projSubLauIter Dsp m)ᵀ * D.Φhat * projSubLauIter Dsp m = muProd sigma D.s m • D.Φhat.map (mu sigma m)`. -/
theorem all_p_m_step_congruence {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) (m : ℕ) :
    (projSubLauIter Dsp m)ᵀ * D.Φhat * projSubLauIter Dsp m =
      muProd sigma D.s m • (D.Φhat.map (mu sigma m)) := by
  induction m with
  | zero =>
    rw [projSubLauIter_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      muProd, Finset.range_zero, Finset.prod_empty, one_smul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, mu_zero_level]
  | succ m ih =>
    rw [projSubLauIter_succ, Matrix.transpose_mul]
    have hstep1 :
        (((projSubLauIter Dsp m).map (mu sigma 1))ᵀ * (projSubLau Dsp)ᵀ) * D.Φhat *
          (projSubLau Dsp * (projSubLauIter Dsp m).map (mu sigma 1)) =
        ((projSubLauIter Dsp m).map (mu sigma 1))ᵀ *
          ((projSubLau Dsp)ᵀ * D.Φhat * projSubLau Dsp) *
          ((projSubLauIter Dsp m).map (mu sigma 1)) := by
      simp only [Matrix.mul_assoc]
    rw [hstep1, D.congruence, Matrix.mul_smul, Matrix.smul_mul]
    have hmap_ih :
        ((projSubLauIter Dsp m).map (mu sigma 1))ᵀ * (D.Φhat.map (mu sigma 1)) *
          ((projSubLauIter Dsp m).map (mu sigma 1)) =
        ((projSubLauIter Dsp m)ᵀ * D.Φhat * projSubLauIter Dsp m).map (mu sigma 1) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul]
    rw [hmap_ih, ih]
    have hsmul_map :
        (muProd sigma D.s m • D.Φhat.map (mu sigma m)).map (mu sigma 1) =
          mu sigma 1 (muProd sigma D.s m) • D.Φhat.map (mu sigma (m + 1)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mu_comp]
    rw [hsmul_map, smul_smul]
    have hprod_succ : D.s * mu sigma 1 (muProd sigma D.s m) = muProd sigma D.s (m + 1) := by
      calc D.s * mu sigma 1 (muProd sigma D.s m)
          = mu sigma 0 D.s * ∏ j ∈ Finset.range m, mu sigma 1 (mu sigma j D.s) := by
            rw [mu_zero_level, muProd, map_prod]
        _ = mu sigma 0 D.s * ∏ j ∈ Finset.range m, mu sigma (j + 1) D.s :=
            congrArg (mu sigma 0 D.s * ·)
              (Finset.prod_congr rfl fun j _ => by rw [mu_comp])
        _ = (∏ j ∈ Finset.range m, mu sigma (j + 1) D.s) * mu sigma 0 D.s := mul_comm _ _
        _ = muProd sigma D.s (m + 1) := (Finset.prod_range_succ' (fun j => mu sigma j D.s) m).symm
    rw [hprod_succ]

/-! ### 4. All-`p` `ell`-support interval & diameter bounding box for `(D.s, D.Φhat)` -/

/-- Support `ell`-bounds for `projSubLauIter Dsp m i j`: every tile of letter `i` in `sigma^m(j)`
lies at `ell`-position inside `[0, beta^m * ell j - ell i]`. -/
theorem projSubLauIter_support_ell_bounds {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    (m : ℕ) (i j : Fin n) (u : Fin n → ℤ)
    (hu : u ∈ (projSubLauIter Dsp m i j).coeff.support) :
    0 ≤ observedLength ell u ∧ observedLength ell u ≤ beta ^ m * ell j - ell i := by
  have h1 : ∀ (w : List (Fin n)) (D : Fin n → ℤ) (v : Fin n → ℤ),
      v ∈ (chain w D i).coeff.support →
      observedLength ell D ≤ observedLength ell v ∧
        observedLength ell v ≤ observedLength ell D + len ell w - ell i := by
    intro w
    induction w with
    | nil =>
      intro D v hv
      simp [chain] at hv
    | cons a rest ih =>
      intro D v hv
      have hne : (chain (a :: rest) D i).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hsplit : (chain (a :: rest) D i).coeff v =
          ((Pi.single a (mon D) : Fin n → Lau n) i).coeff v +
            (chain rest (D + Pi.single a 1) i).coeff v := by
        simp [chain]
      rw [hsplit] at hne
      by_cases hhead : ((Pi.single a (mon D) : Fin n → Lau n) i).coeff v ≠ 0
      · have hia : i = a := by
          by_contra hne'
          exact hhead (by simp [Pi.single_eq_of_ne hne'])
        subst hia
        rw [Pi.single_eq_same] at hhead
        have hvD : v = D := by
          by_contra hne'
          exact hhead (by simp [mon, AddMonoidAlgebra.coeff_single, hne'])
        subst hvD
        refine ⟨le_rfl, ?_⟩
        have hrest_nn : 0 ≤ len ell rest := len_nonneg' lengths rest
        have hlen_cons : len ell (i :: rest) = ell i + len ell rest := by simp [len]
        linarith
      · push Not at hhead
        rw [hhead, zero_add] at hne
        obtain ⟨hlo, hhi⟩ := ih (D + Pi.single a 1) v (Finsupp.mem_support_iff.mpr hne)
        have hobs_step : observedLength ell (D + Pi.single a 1) = observedLength ell D + ell a := by
          rw [obsLen_add, obs_single]
        have hlen_cons : len ell (a :: rest) = ell a + len ell rest := by simp [len]
        rw [hobs_step] at hlo hhi
        exact ⟨by linarith [lengths.1 a], by linarith⟩
  have hmem_proj : (Dsp.projLau (chain (sigma.iter m j) 0 i)).coeff u ≠ 0 :=
    Finsupp.mem_support_iff.mp hu
  have hex : ∃ v ∈ (chain (sigma.iter m j) 0 i).coeff.support, Dsp.P *ᵥ v = u := by
    by_contra hnone
    push Not at hnone
    apply hmem_proj
    have hexp : Dsp.projLau (chain (sigma.iter m j) 0 i) =
        ∑ v ∈ (chain (sigma.iter m j) 0 i).coeff.support,
          ((chain (sigma.iter m j) 0 i).coeff v : ℤ) • mon (Dsp.P *ᵥ v) := by
      conv_lhs => rw [expand (chain (sigma.iter m j) 0 i), map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : AddMonoidAlgebra.single v ((chain (sigma.iter m j) 0 i).coeff v) =
          ((chain (sigma.iter m j) 0 i).coeff v : ℤ) • mon v := by
        rw [mon, AddMonoidAlgebra.smul_single', mul_one]
      rw [h1, map_zsmul, Dsp.projLau_mon]
    rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mon,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hnone v hv), mul_zero]
  obtain ⟨v, hv, rfl⟩ := hex
  rw [observedLength_proj_eq hb lengths Dsp v]
  obtain ⟨hlo, hhi⟩ := h1 (sigma.iter m j) 0 v hv
  rw [obs_zero] at hlo
  rw [obs_zero, zero_add] at hhi
  have hlen : len ell (sigma.iter m j) = beta ^ m * ell j := sigma.len_iter lengths m j
  rw [hlen] at hhi
  exact ⟨hlo, hhi⟩

/-- **All-`p` `ell`-support interval & diameter bounding box**: for EVERY `p ≥ 1`, EVERY `q(0) ≠ 0`,
and EVERY `(j₁, j₂)` with `D.Φhat j₁ j₂ ≠ 0`,
1. `0 ≤ min_ell(D.s) / (beta - 1) + min_ell(D.Φhat j₁ j₂)`,
2. `max_ell(D.s) / (beta - 1) + max_ell(D.Φhat j₁ j₂) ≤ ell j₁ + ell j₂`,
3. `diam_ell(D.s) / (beta - 1) + diam_ell(D.Φhat j₁ j₂) ≤ ell j₁ + ell j₂`. -/
theorem all_p_s_ell_diameter_box {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q)
    {j₁ j₂ : Fin (p + 1)} (hΦne : D.Φhat j₁ j₂ ≠ 0) :
    let maxS : ℝ := topVal (observedLength ell) D.s D.hs
    let minS : ℝ := -topVal (observedLength (-ell)) D.s D.hs
    let maxΦ : ℝ := topVal (observedLength ell) (D.Φhat j₁ j₂) hΦne
    let minΦ : ℝ := -topVal (observedLength (-ell)) (D.Φhat j₁ j₂) hΦne
    0 ≤ minS / (beta - 1) + minΦ ∧
    maxS / (beta - 1) + maxΦ ≤ ell j₁ + ell j₂ ∧
    (maxS - minS) / (beta - 1) + (maxΦ - minΦ) ≤ ell j₁ + ell j₂ := by
  intro maxS minS maxΦ minΦ
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  have hinj_ell : ∀ u v : Fin (p + 1) → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hneg_obs : ∀ v : Fin (p + 1) → ℤ, observedLength (-ell) v = -observedLength ell v := fun v => by
    unfold observedLength; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hmu_ne : ∀ (f : Lau (p + 1)), Dsp.projLau f = f → f ≠ 0 → ∀ k : ℕ, mu sigma k f ≠ 0 := by
    intro f ff hf k
    induction k with
    | zero => rw [mu_zero_level]; exact hf
    | succ k ih =>
      have hstep : mu sigma (k + 1) f = mu sigma 1 (mu sigma k f) := by
        rw [mu_comp]
      rw [hstep]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu ff k) ih
  have hprod_ne : ∀ m : ℕ, muProd sigma D.s m ≠ 0 := fun m => by
    induction m with
    | zero => simp [muProd]
    | succ m ih => rw [muProd_succ]; exact mul_ne_zero ih (hmu_ne D.s D.fs D.hs m)
  have htop_mu_gen : ∀ (φ : Fin (p + 1) → ℝ)
      (hφ_eig : ∀ v, observedLength φ (sigma.mat *ᵥ v) = beta * observedLength φ v)
      (hφ_inj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength φ u = observedLength φ v → u = v)
      (f : Lau (p + 1)) (ff : Dsp.projLau f = f) (hf : f ≠ 0) (k : ℕ),
      topVal (observedLength φ) (mu sigma k f) (hmu_ne f ff hf k) =
        beta ^ k * topVal (observedLength φ) f hf := by
    intro φ hφ_eig hφ_inj f ff hf k
    have hpow_eig : ∀ (r : ℕ) (v : Fin (p + 1) → ℤ),
        observedLength φ ((sigma.mat ^ r) *ᵥ v) = beta ^ r * observedLength φ v := by
      intro r
      induction r with
      | zero => intro v; simp
      | succ r ih =>
        intro v
        rw [pow_succ', ← Matrix.mulVec_mulVec, hφ_eig, ih, pow_succ', mul_assoc]
    have hne_supp : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; intro h; exact hf (by ext v; rw [h]; rfl)
    obtain ⟨v_max, hv_max, hv_eq⟩ := Finset.exists_mem_eq_sup' hne_supp (observedLength φ)
    have hle1 : topVal (observedLength φ) (mu sigma k f) (hmu_ne f ff hf k) ≤
        beta ^ k * topVal (observedLength φ) f hf := by
      unfold topVal
      rw [Finset.sup'_le_iff]
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_support_mu_exists hw
      rw [hpow_eig]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (observedLength φ) hv) (pow_pos hb k).le
    have hge1 : beta ^ k * topVal (observedLength φ) f hf ≤
        topVal (observedLength φ) (mu sigma k f) (hmu_ne f ff hf k) := by
      have hmem_mu : (sigma.mat ^ k) *ᵥ v_max ∈ (mu sigma k f).coeff.support := by
        rw [Finsupp.mem_support_iff]
        have hcoeff : (mu sigma k f).coeff ((sigma.mat ^ k) *ᵥ v_max) = f.coeff v_max := by
          conv_lhs => rw [expand f, map_sum]
          rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v_max]
          · rw [mu_single]; simp [AddMonoidAlgebra.coeff_single]
          · intro v hv hne
            rw [mu_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
            intro heq; apply hne
            have h1 := congrArg (observedLength φ) heq
            rw [hpow_eig, hpow_eig] at h1
            exact hφ_inj v v_max (Dsp.projLau_support (by rw [ff]; exact Finsupp.mem_support_iff.mp hv))
              (Dsp.projLau_support (by rw [ff]; exact Finsupp.mem_support_iff.mp hv_max))
              (mul_left_cancel₀ (pow_pos hb k).ne' h1)
          · intro h; exact absurd hv_max h
        rw [hcoeff]; exact Finsupp.mem_support_iff.mp hv_max
      have h1 : observedLength φ ((sigma.mat ^ k) *ᵥ v_max) ≤
          topVal (observedLength φ) (mu sigma k f) (hmu_ne f ff hf k) :=
        Finset.le_sup' (observedLength φ) hmem_mu
      rw [hpow_eig, ← hv_eq] at h1
      exact h1
    linarith
  have htop_prod_gen : ∀ (φ : Fin (p + 1) → ℝ)
      (hφ_eig : ∀ v, observedLength φ (sigma.mat *ᵥ v) = beta * observedLength φ v)
      (hφ_inj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength φ u = observedLength φ v → u = v) (m : ℕ),
      topVal (observedLength φ) (muProd sigma D.s m) (hprod_ne m) =
        ((beta ^ m - 1) / (beta - 1)) * topVal (observedLength φ) D.s D.hs := by
    intro φ hφ_eig hφ_inj m
    induction m with
    | zero =>
      have h1 : muProd sigma D.s 0 = 1 := by simp [muProd]
      have hsupp1 : (muProd sigma D.s 0).coeff.support = {0} := by
        rw [h1]; change (mon (0 : Fin (p + 1) → ℤ)).coeff.support = {0}; simp [mon]
      have htv0 : topVal (observedLength φ) (muProd sigma D.s 0) (hprod_ne 0) = 0 := by
        unfold topVal
        refine le_antisymm
          (Finset.sup'_le _ _ fun v hv => by rw [hsupp1, Finset.mem_singleton] at hv; rw [hv, obs_zero])
          (by
            have h0 : (0 : Fin (p + 1) → ℤ) ∈ (muProd sigma D.s 0).coeff.support := by
              rw [hsupp1]; exact Finset.mem_singleton_self 0
            simpa only [obs_zero] using Finset.le_sup' (observedLength φ) h0)
      rw [htv0]; simp
    | succ m ih =>
      have heq : topVal (observedLength φ) (muProd sigma D.s (m + 1)) (hprod_ne (m + 1)) =
          topVal (observedLength φ) (muProd sigma D.s m * mu sigma m D.s)
            (mul_ne_zero (hprod_ne m) (hmu_ne D.s D.fs D.hs m)) := by
        congr 1; exact muProd_succ D.s m
      have fprod : Dsp.projLau (muProd sigma D.s m * mu sigma m D.s) =
          muProd sigma D.s m * mu sigma m D.s := by
        rw [Dsp.projLau_mul, Dsp.projLau_muProd D.fs m, Dsp.projLau_fix_mu D.fs m]
      obtain ⟨_, htv, _, _⟩ := topVal_mul_and_coeff (obsLen_add φ) (hprod_ne m)
        (hmu_ne D.s D.fs D.hs m)
        (fun u hu v hv e => hφ_inj u v
          (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs m]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs m]; exact Finsupp.mem_support_iff.mp hv)) e)
        (fun u hu v hv e => hφ_inj u v
          (Dsp.projLau_support (by rw [Dsp.projLau_fix_mu D.fs m]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [Dsp.projLau_fix_mu D.fs m]; exact Finsupp.mem_support_iff.mp hv)) e)
        (fun u hu v hv e => hφ_inj u v
          (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hv)) e)
      rw [heq, htv, ih, htop_mu_gen φ hφ_eig hφ_inj D.s D.fs D.hs m]
      have hgeo : (beta ^ m - 1) / (beta - 1) + beta ^ m = (beta ^ (m + 1) - 1) / (beta - 1) := by
        field_simp [hbm1.ne']; ring
      rw [← add_mul, hgeo]
  let Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun pq : Fin (p + 1) × Fin (p + 1) =>
    if h : D.Φhat pq.1 pq.2 ≠ 0 then
      topVal (observedLength ell) (D.Φhat pq.1 pq.2) h - ell pq.1 - ell pq.2
    else 0
  let Bmin : ℝ := Finset.univ.sup' Finset.univ_nonempty fun pq : Fin (p + 1) × Fin (p + 1) =>
    if h : D.Φhat pq.1 pq.2 ≠ 0 then
      topVal (observedLength (-ell)) (D.Φhat pq.1 pq.2) h
    else 0
  have hRHS_supp_bounds : ∀ (m : ℕ) (w : Fin (p + 1) → ℤ),
      w ∈ (muProd sigma D.s m * mu sigma m (D.Φhat j₁ j₂)).coeff.support →
      -Bmin ≤ observedLength ell w ∧ observedLength ell w ≤ beta ^ m * (ell j₁ + ell j₂) + Bmax := by
    intro m w hw
    have hcong := congrFun (congrFun (all_p_m_step_congruence Dsp D m) j₁) j₂
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hcong
    rw [← hcong] at hw
    have hne : (((projSubLauIter Dsp m)ᵀ * D.Φhat * projSubLauIter Dsp m) j₁ j₂).coeff w ≠ 0 :=
      Finsupp.mem_support_iff.mp hw
    simp only [Matrix.mul_apply, Matrix.transpose_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at hne
    obtain ⟨i₂, -, hi₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hi₂
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₂
    obtain ⟨u12, hu12, u3, hu3, rfl⟩ :=
      mem_support_mul_exists (Finsupp.mem_support_iff.mpr hi₁)
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_exists hu12
    have h1 := projSubLauIter_support_ell_bounds hb lengths Dsp m i₁ j₁ u1 hu1
    have h3 := projSubLauIter_support_ell_bounds hb lengths Dsp m i₂ j₂ u3 hu3
    have hΦne12 : D.Φhat i₁ i₂ ≠ 0 := by
      intro h0; simp [h0] at hu2
    have h2_hi : observedLength ell u2 ≤ topVal (observedLength ell) (D.Φhat i₁ i₂) hΦne12 :=
      Finset.le_sup' (observedLength ell) hu2
    have h2_lo : -observedLength ell u2 ≤ topVal (observedLength (-ell)) (D.Φhat i₁ i₂) hΦne12 := by
      rw [← hneg_obs]; exact Finset.le_sup' (observedLength (-ell)) hu2
    have hBmax_ge : topVal (observedLength ell) (D.Φhat i₁ i₂) hΦne12 - ell i₁ - ell i₂ ≤ Bmax := by
      have h := Finset.le_sup' (f := fun pq : Fin (p + 1) × Fin (p + 1) =>
        if h : D.Φhat pq.1 pq.2 ≠ 0 then
          topVal (observedLength ell) (D.Φhat pq.1 pq.2) h - ell pq.1 - ell pq.2
        else 0) (Finset.mem_univ (i₁, i₂))
      simpa only [dif_pos hΦne12] using h
    have hBmin_ge : topVal (observedLength (-ell)) (D.Φhat i₁ i₂) hΦne12 ≤ Bmin := by
      have h := Finset.le_sup' (f := fun pq : Fin (p + 1) × Fin (p + 1) =>
        if h : D.Φhat pq.1 pq.2 ≠ 0 then
          topVal (observedLength (-ell)) (D.Φhat pq.1 pq.2) h
        else 0) (Finset.mem_univ (i₁, i₂))
      simpa only [dif_pos hΦne12] using h
    rw [obsLen_add, obsLen_add]
    exact ⟨by linarith, by linarith⟩
  have hRHS_top : ∀ (φ : Fin (p + 1) → ℝ)
      (hφ_eig : ∀ v, observedLength φ (sigma.mat *ᵥ v) = beta * observedLength φ v)
      (hφ_inj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength φ u = observedLength φ v → u = v) (m : ℕ),
      topVal (observedLength φ) (muProd sigma D.s m * mu sigma m (D.Φhat j₁ j₂))
        (mul_ne_zero (hprod_ne m) (hmu_ne _ (D.fΦ j₁ j₂) hΦne m)) =
      ((beta ^ m - 1) / (beta - 1)) * topVal (observedLength φ) D.s D.hs +
        beta ^ m * topVal (observedLength φ) (D.Φhat j₁ j₂) hΦne := by
    intro φ hφ_eig hφ_inj m
    have fprod : Dsp.projLau (muProd sigma D.s m * mu sigma m (D.Φhat j₁ j₂)) =
        muProd sigma D.s m * mu sigma m (D.Φhat j₁ j₂) := by
      rw [Dsp.projLau_mul, Dsp.projLau_muProd D.fs m, Dsp.projLau_fix_mu (D.fΦ j₁ j₂) m]
    obtain ⟨_, htv, _, _⟩ := topVal_mul_and_coeff (obsLen_add φ) (hprod_ne m)
      (hmu_ne _ (D.fΦ j₁ j₂) hΦne m)
      (fun u hu v hv e => hφ_inj u v
        (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs m]; exact Finsupp.mem_support_iff.mp hu))
        (Dsp.projLau_support (by rw [Dsp.projLau_muProd D.fs m]; exact Finsupp.mem_support_iff.mp hv)) e)
      (fun u hu v hv e => hφ_inj u v
        (Dsp.projLau_support (by rw [Dsp.projLau_fix_mu (D.fΦ j₁ j₂) m]; exact Finsupp.mem_support_iff.mp hu))
        (Dsp.projLau_support (by rw [Dsp.projLau_fix_mu (D.fΦ j₁ j₂) m]; exact Finsupp.mem_support_iff.mp hv)) e)
      (fun u hu v hv e => hφ_inj u v
        (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hu))
        (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hv)) e)
    rw [htv, htop_prod_gen φ hφ_eig hφ_inj m, htop_mu_gen φ hφ_eig hφ_inj _ (D.fΦ j₁ j₂) hΦne m]
  have hmax_le : maxS / (beta - 1) + maxΦ ≤ ell j₁ + ell j₂ := by
    by_contra hlt; push Not at hlt
    set δ : ℝ := (maxS / (beta - 1) + maxΦ) - (ell j₁ + ell j₂)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hlim : Filter.Tendsto (fun m : ℕ => beta ^ m * δ) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt expands).atTop_mul_const hδ
    obtain ⟨m, hm⟩ := (hlim.eventually (Filter.eventually_gt_atTop (Bmax + maxS / (beta - 1)))).exists
    have hm_le : ((beta ^ m - 1) / (beta - 1)) * maxS + beta ^ m * maxΦ ≤
        beta ^ m * (ell j₁ + ell j₂) + Bmax := by
      have htop := hRHS_top ell (fun v => by rw [← pow_one sigma.mat, ell_pow_hom lengths 1 v, pow_one])
        hinj_ell m
      rw [← htop]
      unfold topVal
      exact Finset.sup'_le _ _ fun w hw => (hRHS_supp_bounds m w hw).2
    have hdiff : beta ^ m * δ =
        ((beta ^ m - 1) / (beta - 1)) * maxS + beta ^ m * maxΦ -
          beta ^ m * (ell j₁ + ell j₂) + maxS / (beta - 1) := by
      dsimp only [δ]; field_simp [hbm1.ne']; ring
    linarith
  have hmin_ge : 0 ≤ minS / (beta - 1) + minΦ := by
    by_contra hlt; push Not at hlt
    set δ : ℝ := -(minS / (beta - 1) + minΦ)
    have hδ : 0 < δ := neg_pos.mpr hlt
    have hlim : Filter.Tendsto (fun m : ℕ => beta ^ m * δ) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt expands).atTop_mul_const hδ
    obtain ⟨m, hm⟩ := (hlim.eventually (Filter.eventually_gt_atTop (Bmin - minS / (beta - 1)))).exists
    have hm_le : ((beta ^ m - 1) / (beta - 1)) * (-minS) + beta ^ m * (-minΦ) ≤ Bmin := by
      have htop := hRHS_top (-ell)
        (fun v => by
          have h := ell_pow_hom lengths 1 v; rw [pow_one, pow_one] at h
          rw [hneg_obs, hneg_obs, h]; ring)
        (fun u v hu hv e => hinj_ell u v hu hv (by rw [hneg_obs, hneg_obs] at e; linarith)) m
      have hneg_s : topVal (observedLength (-ell)) D.s D.hs = -minS := by dsimp only [minS]; ring
      have hneg_Φ : topVal (observedLength (-ell)) (D.Φhat j₁ j₂) hΦne = -minΦ := by dsimp only [minΦ]; ring
      rw [hneg_s, hneg_Φ] at htop
      rw [← htop]
      unfold topVal
      exact Finset.sup'_le _ _ fun w hw => by rw [hneg_obs]; linarith [(hRHS_supp_bounds m w hw).1]
    have hdiff : beta ^ m * δ =
        ((beta ^ m - 1) / (beta - 1)) * (-minS) + beta ^ m * (-minΦ) - minS / (beta - 1) := by
      dsimp only [δ]; field_simp [hbm1.ne']; ring
    linarith
  refine ⟨hmin_ge, hmax_le, ?_⟩
  have hsub : (maxS - minS) / (beta - 1) + (maxΦ - minΦ) =
      (maxS / (beta - 1) + maxΦ) - (minS / (beta - 1) + minΦ) := by ring
  linarith

/-! ### 5. Column-stochastic `dT`-normalized oscillation contraction (ALL `p ≥ 1`, ALL `t ≠ 0`) -/

/-- **All-`p` stochastic oscillation contraction**: normalizing `evExp (t • ell) D.Φhat` by
`dT ell t i * dT ell t j`, the column-stochastic matrix `contrT sigma ell beta t` contracts
the sup-norm of `Ψ(t)`, yielding `|evExp (t • ell) D.s| * osc(beta * t) ≤ osc(t)` for every `t ≠ 0`. -/
theorem all_p_stochastic_osc_contraction {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q)
    {t : ℝ} (ht : t ≠ 0) :
    let Ψ : ℝ → Fin (p + 1) → Fin (p + 1) → ℝ := fun r i j =>
      evExp (r • ell) (D.Φhat i j) / (dT ell r i * dT ell r j)
    let osc : ℝ → ℝ := fun r =>
      Finset.univ.sup' Finset.univ_nonempty fun pq : Fin (p + 1) × Fin (p + 1) => |Ψ r pq.1 pq.2|
    |evExp (t • ell) D.s| * osc (beta * t) ≤ osc t := by
  intro Ψ osc
  have hbt : beta * t ≠ 0 := mul_ne_zero hb.ne' ht
  have hdT_pos : ∀ (r : ℝ), r ≠ 0 → ∀ i : Fin (p + 1), 0 < dT ell r i := fun r hr i =>
    dT_pos lengths hr i
  have hev_A : ∀ i j : Fin (p + 1), evExp (t • ell) (projSubLau Dsp i j) = subMatT sigma ell t i j := by
    intro i j
    have hP : ∀ v : Fin (p + 1) → ℤ, observedLength (t • ell) (Dsp.P *ᵥ v) = t * observedLength ell v := by
      intro v
      have h1 : observedLength (t • ell) (Dsp.P *ᵥ v) = t * observedLength ell (Dsp.P *ᵥ v) := by
        unfold observedLength; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp [Pi.smul_apply]; ring
      rw [h1, observedLength_proj_eq hb lengths Dsp v]
    have hsub : projSubLau Dsp i j = Dsp.projLau (subLau sigma i j) := rfl
    rw [hsub]
    have hexp : Dsp.projLau (subLau sigma i j) =
        ∑ v ∈ (subLau sigma i j).coeff.support,
          ((subLau sigma i j).coeff v : ℤ) • mon (Dsp.P *ᵥ v) := by
      conv_lhs => rw [expand (subLau sigma i j), map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : AddMonoidAlgebra.single v ((subLau sigma i j).coeff v) =
          ((subLau sigma i j).coeff v : ℤ) • mon v := by
        rw [mon, AddMonoidAlgebra.smul_single', mul_one]
      rw [h1, map_zsmul, Dsp.projLau_mon]
    rw [hexp, map_sum, subMatT]
    unfold SlowSpan.ev
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    congr 1
    rw [evExp_apply]
    change (Finsupp.single (Dsp.P *ᵥ v) (1 : ℤ)).sum
      (fun w c => (c : ℝ) * Real.exp (observedLength (t • ell) w)) = _
    rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul, hP]
  have hev_mu : ∀ f : Lau (p + 1), evExp (t • ell) (mu sigma 1 f) = evExp ((beta * t) • ell) f := by
    intro f
    have h1 := evExp_mu_one (t • ell) beta (fun b => by
      have h : ∑ a : Fin (p + 1), ell a * (sigma.mat a b : ℝ) = beta * ell b := by
        have hlen := ell_pow_hom lengths 1 (Pi.single b 1)
        rw [pow_one, pow_one, obs_single] at hlen
        simpa only [observedLength, Matrix.mulVec_single_one, Matrix.col_apply] using hlen
      calc ∑ a : Fin (p + 1), (t • ell) a * (sigma.mat a b : ℝ)
          = t * ∑ a : Fin (p + 1), ell a * (sigma.mat a b : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
              simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = t * (beta * ell b) := by rw [h]
        _ = beta * (t • ell) b := by simp only [Pi.smul_apply, smul_eq_mul]; ring) f
    rw [h1, smul_smul, mul_comm beta t]
  have hcell : ∀ a b : Fin (p + 1), |evExp (t • ell) D.s| * |Ψ (beta * t) a b| ≤ osc t := by
    intro a b
    have hcong := congrArg (evExp (t • ell)) (congrFun (congrFun D.congruence a) b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, map_sum, map_mul, hev_A, hev_mu] at hcong
    have hident : evExp (t • ell) D.s * Ψ (beta * t) a b =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          contrT sigma ell beta t i a * Ψ t i j * contrT sigma ell beta t j b := by
      dsimp only [Ψ, contrT]
      rw [← mul_div_assoc, ← hcong]
      have hsum_eq :
          ∑ x : Fin (p + 1), (∑ y : Fin (p + 1),
            subMatT sigma ell t y a * evExp (t • ell) (D.Φhat y x)) * subMatT sigma ell t x b =
          ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            subMatT sigma ell t i a * evExp (t • ell) (D.Φhat i j) * subMatT sigma ell t j b := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : dT ell t i ≠ 0 := (hdT_pos t ht i).ne'
      have hj : dT ell t j ≠ 0 := (hdT_pos t ht j).ne'
      have ha : dT ell (beta * t) a ≠ 0 := (hdT_pos (beta * t) hbt a).ne'
      have hb' : dT ell (beta * t) b ≠ 0 := (hdT_pos (beta * t) hbt b).ne'
      field_simp [hi, hj, ha, hb']
    rw [← abs_mul, hident]
    have hcol_sum : ∀ c : Fin (p + 1), ∑ i : Fin (p + 1), contrT sigma ell beta t i c = 1 := fun c =>
      contrT_col lengths hb ht c
    have hcontr_nn : ∀ i c : Fin (p + 1), 0 ≤ contrT sigma ell beta t i c := fun i c =>
      contrT_nonneg lengths hb ht i c
    calc |∑ i, ∑ j, contrT sigma ell beta t i a * Ψ t i j * contrT sigma ell beta t j b|
        ≤ ∑ i, |∑ j, contrT sigma ell beta t i a * Ψ t i j * contrT sigma ell beta t j b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |contrT sigma ell beta t i a * Ψ t i j * contrT sigma ell beta t j b| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, contrT sigma ell beta t i a * |Ψ t i j| * contrT sigma ell beta t j b := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hcontr_nn i a), abs_of_nonneg (hcontr_nn j b)]
      _ ≤ ∑ i, ∑ j, contrT sigma ell beta t i a * osc t * contrT sigma ell beta t j b := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hle : |Ψ t i j| ≤ osc t :=
            Finset.le_sup' (f := fun pq : Fin (p + 1) × Fin (p + 1) => |Ψ t pq.1 pq.2|)
              (Finset.mem_univ (i, j))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (hcontr_nn i a)) (hcontr_nn j b)
      _ = (∑ i, contrT sigma ell beta t i a) * osc t * (∑ j, contrT sigma ell beta t j b) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = osc t := by rw [hcol_sum a, hcol_sum b, one_mul, mul_one]
  obtain ⟨pq, -, hpq_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun pq : Fin (p + 1) × Fin (p + 1) => |Ψ (beta * t) pq.1 pq.2|)
  change |evExp (t • ell) D.s| * (Finset.univ.sup' Finset.univ_nonempty
    fun pq : Fin (p + 1) × Fin (p + 1) => |Ψ (beta * t) pq.1 pq.2|) ≤ osc t
  rw [hpq_eq]
  exact hcell pq.1 pq.2

/-! ### 6. All-`p`, all-places periodic-orbit spectral bound on `D.s` -/

/-- **All-`p`, all-places periodic-orbit spectral bound on `D.s`**: for EVERY `p ≥ 1`, EVERY `q(0) ≠ 0`,
and EVERY unitary `M`-periodic character `χ` of period `d > 0` (simultaneously across ALL orders `N`,
with ZERO single-prime restriction) where `χ(wt a₀) ≠ 0` and `χ(κ₀) ≠ 0`,
`‖∏_{j<d} evalChar (χ ∘ M^j) D.s‖ ≤ beta ^ d`. -/
theorem all_p_s_periodic_bound {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q)
    (χ : (Fin (p + 1) → ℤ) → ℂ) (hχ0 : χ 0 = 1) (hχadd : ∀ u v, χ (u + v) = χ u * χ v)
    (hunit : ∀ v, ‖χ v‖ = 1) (d : ℕ) (_hd : 0 < d)
    (hper : ∀ v, χ ((sigma.mat ^ d) *ᵥ v) = χ v)
    (hwt_ne : evalChar χ hχ0 hχadd (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)) ≠ 0)
    (hκ_ne : evalChar χ hχ0 hχadd ((D.Φhat *ᵥ Dsp.projChain D.Z_trap) D.a₀) ≠ 0) :
    let χj : ℕ → (Fin (p + 1) → ℤ) → ℂ := fun j v => χ ((sigma.mat ^ j) *ᵥ v)
    let evj : ℕ → Lau (p + 1) →+* ℂ := fun j =>
      evalChar (χj j) (by simp [χj, hχ0]) (fun u v => by simp [χj, Matrix.mulVec_add, hχadd])
    ‖∏ j ∈ Finset.range d, evj j D.s‖ ≤ beta ^ d := by
  intro χj evj
  let wt0 : Lau (p + 1) := Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)
  let κ₀ : Lau (p + 1) := (D.Φhat *ᵥ Dsp.projChain D.Z_trap) D.a₀
  let lam : ℂ := ∏ j ∈ Finset.range d, evj j D.s
  have hχj_per : ∀ qk j v, χj (qk * d + j) v = χj j v := by
    intro qk j v
    induction qk with
    | zero => simp [χj]
    | succ qk ih =>
      have h1 : (qk + 1) * d + j = d + (qk * d + j) := by ring
      rw [h1]
      change χ ((sigma.mat ^ (d + (qk * d + j))) *ᵥ v) = _
      rw [pow_add, ← Matrix.mulVec_mulVec, hper]
      exact ih
  have hprod_eval : ∀ k : ℕ, evalChar χ hχ0 hχadd (muProd sigma D.s (k * d)) = lam ^ k := by
    intro k
    induction k with
    | zero => simp [muProd]
    | succ k ih =>
      have hsplit : (k + 1) * d = k * d + d := by ring
      rw [hsplit]
      unfold muProd
      rw [Finset.prod_range_add, map_mul,
        show evalChar χ hχ0 hχadd (∏ x ∈ Finset.range (k * d), mu sigma x D.s) = lam ^ k from ih,
        pow_succ, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [evalChar_mu, show evj j D.s = _ from evalChar_apply _ _ _ D.s]
      refine Finsupp.sum_congr fun v _ => by
        rw [show χ ((sigma.mat ^ (k * d + j)) *ᵥ v) = χj j v from hχj_per k j v]
  have hmu_kd : ∀ (k : ℕ) (f : Lau (p + 1)),
      evalChar χ hχ0 hχadd (mu sigma (k * d) f) = evalChar χ hχ0 hχadd f := by
    intro k f
    rw [evalChar_mu, evalChar_apply]
    refine Finsupp.sum_congr fun v _ => by
      have h := hχj_per k 0 v
      simp only [add_zero, χj, pow_zero, Matrix.one_mulVec] at h
      rw [h]
  obtain ⟨C_Z, _, hZ_le⟩ := nrm_infl_le_C_mul_pow hb lengths D.Z_trap
  let C_Φ : ℝ := ∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j)
  let C_tot : ℝ := 2 * C_Φ * C_Z
  have hlow : ∀ k : ℕ, ‖lam‖ ^ k * (‖evalChar χ hχ0 hχadd wt0‖ * ‖evalChar χ hχ0 hχadd κ₀‖) ≤
      C_tot * (beta ^ d) ^ k := by
    intro k
    have hq := congrArg (evalChar χ hχ0 hχadd) (D.quot_pow D.Z_trap D.Z_trap_bd (k * d))
    change evalChar χ hχ0 hχadd (mu sigma (k * d) wt0 *
        (D.Φhat *ᵥ Dsp.projChain (infl sigma (k * d) D.Z_trap)) D.a₀) =
      evalChar χ hχ0 hχadd (wt0 * muProd sigma D.s (k * d) * mu sigma (k * d) κ₀) at hq
    rw [map_mul, map_mul, map_mul, hprod_eval k, hmu_kd k wt0, hmu_kd k κ₀] at hq
    have hnorm := congrArg norm hq.symm
    rw [norm_mul, norm_mul, norm_pow, norm_mul] at hnorm
    have hrearr : ‖evalChar χ hχ0 hχadd wt0‖ * ‖lam‖ ^ k * ‖evalChar χ hχ0 hχadd κ₀‖ =
        ‖lam‖ ^ k * (‖evalChar χ hχ0 hχadd wt0‖ * ‖evalChar χ hχ0 hχadd κ₀‖) := by ring
    rw [hrearr] at hnorm
    rw [hnorm]
    have hwt0_le : ‖evalChar χ hχ0 hχadd wt0‖ ≤ 2 := by
      have h1 := evalChar_norm_le_wt χ hχ0 hχadd hunit wt0
      have h2 : wt (fun _ => 1) wt0 ≤ 2 := by
        dsimp only [wt0]
        rw [map_sub, map_one, Dsp.projLau_mon, sub_eq_add_neg]
        refine (wt_add_le one_pos' _ _).trans ?_
        rw [wt_neg]
        have hm1 : wt (fun _ => 1) (mon (Dsp.P *ᵥ Pi.single D.a₀ 1)) = 1 := by
          unfold wt; simp [mon]
        have hm2 : wt (fun _ => 1) (1 : Lau (p + 1)) = 1 := by
          change wt (fun _ => 1) (mon (0 : Fin (p + 1) → ℤ)) = 1
          unfold wt; simp [mon]
        rw [hm1, hm2]; norm_num
      exact h1.trans h2
    have hκ_le : ‖evalChar χ hχ0 hχadd ((D.Φhat *ᵥ Dsp.projChain (infl sigma (k * d) D.Z_trap)) D.a₀)‖ ≤
        C_Φ * (C_Z * beta ^ (k * d)) := by
      refine (evalChar_norm_le_wt χ hχ0 hχadd hunit _).trans ?_
      have hwt_mv : wt (fun _ => 1) ((D.Φhat *ᵥ Dsp.projChain (infl sigma (k * d) D.Z_trap)) D.a₀) ≤
          ∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j) *
            wt (fun _ => 1) (Dsp.projChain (infl sigma (k * d) D.Z_trap) j) := by
        simp only [Matrix.mulVec, dotProduct]
        refine (wt_sum_le one_pos' _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _
      refine hwt_mv.trans ?_
      have hterm : ∀ j : Fin (p + 1),
          wt (fun _ => 1) (Dsp.projChain (infl sigma (k * d) D.Z_trap) j) ≤ C_Z * beta ^ (k * d) := fun j =>
        (Finset.single_le_sum (fun b _ => wt_nonneg one_pos' _) (Finset.mem_univ j)).trans
          ((nrm_projChain_le Dsp _).trans (hZ_le (k * d)))
      calc ∑ j, wt (fun _ => 1) (D.Φhat D.a₀ j) *
              wt (fun _ => 1) (Dsp.projChain (infl sigma (k * d) D.Z_trap) j)
          ≤ ∑ j, wt (fun _ => 1) (D.Φhat D.a₀ j) * (C_Z * beta ^ (k * d)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (wt_nonneg one_pos' _)
        _ = C_Φ * (C_Z * beta ^ (k * d)) := by rw [← Finset.sum_mul]
    calc ‖evalChar χ hχ0 hχadd wt0‖ *
            ‖evalChar χ hχ0 hχadd ((D.Φhat *ᵥ Dsp.projChain (infl sigma (k * d) D.Z_trap)) D.a₀)‖
        ≤ 2 * (C_Φ * (C_Z * beta ^ (k * d))) :=
          mul_le_mul hwt0_le hκ_le (norm_nonneg _) (by norm_num)
      _ = C_tot * (beta ^ d) ^ k := by dsimp only [C_tot]; rw [mul_comm k d, pow_mul]; ring
  by_contra hgt
  push Not at hgt
  have hbd : 0 < beta ^ d := pow_pos hb d
  have hratio : 1 < ‖lam‖ / beta ^ d := (one_lt_div hbd).mpr hgt
  have hprod_pos : 0 < ‖evalChar χ hχ0 hχadd wt0‖ * ‖evalChar χ hχ0 hχadd κ₀‖ :=
    mul_pos (norm_pos_iff.mpr hwt_ne) (norm_pos_iff.mpr hκ_ne)
  have hlim : Filter.Tendsto (fun k : ℕ => (‖lam‖ / beta ^ d) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨k, hk⟩ := (hlim.eventually (Filter.eventually_gt_atTop
    (C_tot / (‖evalChar χ hχ0 hχadd wt0‖ * ‖evalChar χ hχ0 hχadd κ₀‖)))).exists
  have hbound : (‖lam‖ / beta ^ d) ^ k ≤
      C_tot / (‖evalChar χ hχ0 hχadd wt0‖ * ‖evalChar χ hχ0 hχadd κ₀‖) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hbd k) hprod_pos]
    linarith [hlow k]
  exact not_lt.mpr hbound hk

/-! ### 7. All-`p` Parseval `L^2` bound (`≤ C · beta^m`, rate `≤ √beta` on `𝕋^p`) -/

/-- **All-`p` Parseval `L^2` bound**: for EVERY `p ≥ 1` and EVERY `q(0) ≠ 0`, the squared `L^2`
norm of `F_m := wt a₀ * muProd sigma D.s m * mu sigma m κ₀` grows at most like `C * beta ^ m`
(so `‖F_m‖_{L^2(𝕋^p)} ≤ C' * beta ^ (m / 2)`). -/
theorem all_p_s_l2_sqrt_beta_bound {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q) :
    let wt0 : Lau (p + 1) := Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)
    let κ₀ : Lau (p + 1) := (D.Φhat *ᵥ Dsp.projChain D.Z_trap) D.a₀
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      let Fm : Lau (p + 1) := wt0 * muProd sigma D.s m * mu sigma m κ₀
      ∑ u ∈ Fm.coeff.support, ((Fm.coeff u : ℝ) ^ 2) ≤ C * beta ^ m := by
  intro wt0 κ₀
  have hunif := all_p_quot_coeff_uniform_bound hb lengths Dsp D
  let C_inf : ℝ := 2 * ((∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j)) * nrm D.Z_trap)
  have hC_inf0 : 0 ≤ C_inf := by
    dsimp only [C_inf]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (Finset.sum_nonneg fun j _ => wt_nonneg one_pos' _) (TileChains.nrm_nonneg _))
  let C_Φ : ℝ := ∑ j : Fin (p + 1), wt (fun _ => 1) (D.Φhat D.a₀ j)
  have hC_Φ0 : 0 ≤ C_Φ := Finset.sum_nonneg fun j _ => wt_nonneg one_pos' _
  obtain ⟨C_Z, hC_Z0, hZ_le⟩ := nrm_infl_le_C_mul_pow hb lengths D.Z_trap
  refine ⟨C_inf * (2 * C_Φ * C_Z) + 1, by positivity, fun m => ?_⟩
  dsimp only
  set Fm : Lau (p + 1) := wt0 * muProd sigma D.s m * mu sigma m κ₀ with hFm_def
  have hl2_le : ∑ u ∈ Fm.coeff.support, ((Fm.coeff u : ℝ) ^ 2) ≤ C_inf * wt (fun _ => 1) Fm := by
    unfold wt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_one, sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (hunif m u) (abs_nonneg _)
  have hwt_Fm : wt (fun _ => 1) Fm ≤ 2 * C_Φ * C_Z * beta ^ m := by
    have hq := (D.quot_pow D.Z_trap D.Z_trap_bd m).symm
    change Fm = mu sigma m wt0 * (D.Φhat *ᵥ Dsp.projChain (infl sigma m D.Z_trap)) D.a₀ at hq
    rw [hq]
    refine (wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _).trans ?_
    have hwt_mu : wt (fun _ => 1) (mu sigma m wt0) ≤ 2 := by
      have h1 : mu sigma m wt0 = mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single D.a₀ 1)) - 1 := by
        dsimp only [wt0]; rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon]
      rw [h1, sub_eq_add_neg]
      refine (wt_add_le one_pos' _ _).trans ?_
      rw [wt_neg]
      have hm1 : wt (fun _ => 1) (mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single D.a₀ 1))) = 1 := by
        unfold wt; simp [mon]
      have hm2 : wt (fun _ => 1) (1 : Lau (p + 1)) = 1 := by
        change wt (fun _ => 1) (mon (0 : Fin (p + 1) → ℤ)) = 1; unfold wt; simp [mon]
      rw [hm1, hm2]; norm_num
    have hwt_κ : wt (fun _ => 1) ((D.Φhat *ᵥ Dsp.projChain (infl sigma m D.Z_trap)) D.a₀) ≤
        C_Φ * (C_Z * beta ^ m) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (wt_sum_le one_pos' _ _).trans ?_
      calc ∑ j, wt (fun _ => 1) (D.Φhat D.a₀ j * Dsp.projChain (infl sigma m D.Z_trap) j)
          ≤ ∑ j, wt (fun _ => 1) (D.Φhat D.a₀ j) *
              wt (fun _ => 1) (Dsp.projChain (infl sigma m D.Z_trap) j) :=
            Finset.sum_le_sum fun j _ => wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _
        _ ≤ ∑ j, wt (fun _ => 1) (D.Φhat D.a₀ j) * (C_Z * beta ^ m) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              ((Finset.single_le_sum (fun b _ => wt_nonneg one_pos' _) (Finset.mem_univ j)).trans
                ((nrm_projChain_le Dsp _).trans (hZ_le m))) (wt_nonneg one_pos' _)
        _ = C_Φ * (C_Z * beta ^ m) := by rw [← Finset.sum_mul]
    calc wt (fun _ => 1) (mu sigma m wt0) *
            wt (fun _ => 1) ((D.Φhat *ᵥ Dsp.projChain (infl sigma m D.Z_trap)) D.a₀)
        ≤ 2 * (C_Φ * (C_Z * beta ^ m)) :=
          mul_le_mul hwt_mu hwt_κ (wt_nonneg one_pos' _) (by norm_num)
      _ = 2 * C_Φ * C_Z * beta ^ m := by ring
  calc ∑ u ∈ Fm.coeff.support, ((Fm.coeff u : ℝ) ^ 2)
      ≤ C_inf * (2 * C_Φ * C_Z * beta ^ m) := hl2_le.trans (mul_le_mul_of_nonneg_left hwt_Fm hC_inf0)
    _ ≤ (C_inf * (2 * C_Φ * C_Z) + 1) * beta ^ m := by linear_combination pow_pos hb m

/-! ### 8. Jacobi `2 × 2` adjugate minor identity & exact all-`p` factorization `det(A_P) = r * s` -/

/-- Canonical bijection `Fin 2 ⊕ Fin (m - 2) ≃ Fin m` placing two distinct indices `i ≠ j` in the
first two slots (independent of any base ring or matrix). -/
noncomputable def jacobiPairEquiv {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    Fin 2 ⊕ Fin (m - 2) ≃ Fin m := by
  classical
  have h2le : 2 ≤ m := by
    have hcard : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
    have hle : ({i, j} : Finset (Fin m)).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    simpa only [hcard, Fintype.card_fin] using hle
  let rem : Finset (Fin m) := Finset.univ \ {i, j}
  have hcard : rem.card = m - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  let e_rem : Fin (m - 2) ≃ rem := (rem.equivFinOfCardEq hcard).symm
  let f : Fin 2 ⊕ Fin (m - 2) → Fin m
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inr r => (e_rem r).1
  have hf_inj : Function.Injective f := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y
      · rfl
      · exact absurd h hij
      · exact absurd h.symm hij
      · rfl
    · have hmem := (e_rem y).2
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
      fin_cases x <;> [exact absurd h.symm (not_or.mp hmem.2).1; exact absurd h.symm (not_or.mp hmem.2).2]
    · have hmem := (e_rem x).2
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
      fin_cases y <;> [exact absurd h (not_or.mp hmem.2).1; exact absurd h (not_or.mp hmem.2).2]
    · exact congrArg Sum.inr (e_rem.injective (Subtype.ext h))
  have hcard_sum : Fintype.card (Fin 2 ⊕ Fin (m - 2)) = Fintype.card (Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_sum⟩)

theorem jacobiPairEquiv_inl_zero {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    jacobiPairEquiv i j hij (Sum.inl 0) = i := rfl

theorem jacobiPairEquiv_inl_one {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    jacobiPairEquiv i j hij (Sum.inl 1) = j := rfl

/-- Explicit signed `(m - 2) × (m - 2)` complementary minor of `A` corresponding to the `2 × 2`
adjugate minor `(i, j; k, l)` (a polynomial in the entries of `A`). -/
noncomputable def jacobiComp {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j k l : Fin m) : R :=
  if hij : i = j then 0
  else if hkl : k = l then 0
  else
    let eR := jacobiPairEquiv i j hij
    let eC := jacobiPairEquiv k l hkl
    ((Equiv.Perm.sign (eR.symm.trans eC) : ℤ) : R) *
      (Matrix.of fun (a b : Fin (m - 2)) => A (eC (Sum.inr a)) (eR (Sum.inr b))).det

theorem map_jacobiComp {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) (i j k l : Fin m) :
    f (jacobiComp A i j k l) = jacobiComp (A.map f) i j k l := by
  unfold jacobiComp
  split_ifs
  · exact map_zero f
  · exact map_zero f
  · rw [map_mul, map_intCast, RingHom.map_det]
    rfl

theorem jacobiComp_neg {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j k l : Fin m) :
    jacobiComp (-A) i j k l = (-1 : R) ^ (m - 2) * jacobiComp A i j k l := by
  unfold jacobiComp
  split_ifs with hij hkl
  · ring
  · ring
  · have hmat : (Matrix.of fun (a b : Fin (m - 2)) =>
        (-A) (jacobiPairEquiv k l hkl (Sum.inr a)) (jacobiPairEquiv i j hij (Sum.inr b))) =
        -(Matrix.of fun (a b : Fin (m - 2)) =>
          A (jacobiPairEquiv k l hkl (Sum.inr a)) (jacobiPairEquiv i j hij (Sum.inr b))) := by
      refine Matrix.ext fun a b => rfl
    dsimp only
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
    ring

/-- **Dimension-free Jacobi `2 × 2` adjugate minor identity**: for ANY integral domain `R`,
ANY `m : ℕ`, ANY `A : Matrix (Fin m) (Fin m) R` with `A.det ≠ 0`, and ANY `i j k l : Fin m`,
`A.adjugate i k * A.adjugate j l - A.adjugate i l * A.adjugate j k = A.det * jacobiComp A i j k l`. -/
theorem jacobi_adjugate_two_by_two_eq {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hdet : A.det ≠ 0) (i j k l : Fin m) :
    A.adjugate i k * A.adjugate j l - A.adjugate i l * A.adjugate j k =
      A.det * jacobiComp A i j k l := by
  classical
  by_cases hij : i = j
  · subst hij; unfold jacobiComp; rw [dif_pos rfl, mul_zero, mul_comm (A.adjugate i k), sub_self]
  by_cases hkl : k = l
  · subst hkl; unfold jacobiComp; rw [dif_neg hij, dif_pos rfl, mul_zero, sub_self]
  unfold jacobiComp
  rw [dif_neg hij, dif_neg hkl]
  let eR : Fin 2 ⊕ Fin (m - 2) ≃ Fin m := jacobiPairEquiv i j hij
  let eC : Fin 2 ⊕ Fin (m - 2) ≃ Fin m := jacobiPairEquiv k l hkl
  let A' : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) R := A.submatrix eC eR
  let B' : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) R := A.adjugate.submatrix eR eC
  have hAB' : A' * B' = A.det • (1 : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) R) := by
    refine Matrix.ext fun x y => ?_
    simp only [A', B', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Equiv.sum_comp eR (fun z => A (eC x) z * A.adjugate z (eC y))]
    have hmul := congrFun (congrFun (Matrix.mul_adjugate A) (eC x)) (eC y)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
    rw [hmul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, eC.injective.ne hxy]
  let B11 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun a b => B' (Sum.inl a) (Sum.inl b)
  let B21 : Matrix (Fin (m - 2)) (Fin 2) R := Matrix.of fun a b => B' (Sum.inr a) (Sum.inl b)
  let M : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) R := Matrix.fromBlocks B11 0 B21 1
  let A12 : Matrix (Fin 2) (Fin (m - 2)) R := Matrix.of fun a b => A' (Sum.inl a) (Sum.inr b)
  let A22 : Matrix (Fin (m - 2)) (Fin (m - 2)) R := Matrix.of fun a b => A' (Sum.inr a) (Sum.inr b)
  have hAM : A' * M = Matrix.fromBlocks (A.det • (1 : Matrix (Fin 2) (Fin 2) R)) A12 0 A22 := by
    refine Matrix.ext fun x y => ?_
    rcases y with b | b
    · have hcol : ∀ z, M z (Sum.inl b) = B' z (Sum.inl b) := fun z => by
        rcases z with a | a <;> simp [M, B11, B21]
      have h1 : (A' * M) x (Sum.inl b) = (A' * B') x (Sum.inl b) := by
        simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun z _ => by rw [hcol z]
      rw [h1, hAB']
      rcases x with a | a <;> simp [Matrix.one_apply]
    · have hcol : ∀ z, M z (Sum.inr b) = if z = Sum.inr b then 1 else 0 := fun z => by
        rcases z with a | a <;> simp [M, Matrix.one_apply]
      have h1 : (A' * M) x (Sum.inr b) = A' x (Sum.inr b) := by
        simp only [Matrix.mul_apply, hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [h1]
      rcases x with a | a <;> simp [A12, A22]
  have hdet_AM := congrArg Matrix.det hAM
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_AM
  let σ : Equiv.Perm (Fin m) := eR.symm.trans eC
  have hA'_eq : A' = (A.submatrix σ id).submatrix eR eR := by
    refine Matrix.ext fun x y => ?_; simp [A', σ]
  have hdetA' : A'.det = ((Equiv.Perm.sign σ : ℤ) : R) * A.det := by
    rw [hA'_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  rw [hdetA', mul_assoc] at hdet_AM
  have hcancel : A.det * (((Equiv.Perm.sign σ : ℤ) : R) * B11.det) = A.det * (A.det * A22.det) := by
    linear_combination hdet_AM
  have hstep : ((Equiv.Perm.sign σ : ℤ) : R) * B11.det = A.det * A22.det :=
    mul_left_cancel₀ hdet hcancel
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    norm_cast
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hB11_eq : B11.det = A.det * (((Equiv.Perm.sign σ : ℤ) : R) * A22.det) := by
    calc B11.det = 1 * B11.det := (one_mul _).symm
      _ = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) * B11.det := by rw [hsign_sq]
      _ = ((Equiv.Perm.sign σ : ℤ) : R) * (((Equiv.Perm.sign σ : ℤ) : R) * B11.det) := mul_assoc _ _ _
      _ = ((Equiv.Perm.sign σ : ℤ) : R) * (A.det * A22.det) := by rw [hstep]
      _ = A.det * (((Equiv.Perm.sign σ : ℤ) : R) * A22.det) := by ring
  have hB11_val : B11.det = A.adjugate i k * A.adjugate j l - A.adjugate i l * A.adjugate j k := by
    rw [Matrix.det_fin_two]
    simp [B11, B', eR, eC, jacobiPairEquiv_inl_zero, jacobiPairEquiv_inl_one]
  rw [← hB11_val, hB11_eq]
  rfl

/-- **Dimension-free Jacobi `2 × 2` adjugate minor divisibility**: immediate corollary of
`jacobi_adjugate_two_by_two_eq`. -/
theorem jacobi_adjugate_two_by_two_dvd {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hdet : A.det ≠ 0) (i j k l : Fin m) :
    A.det ∣ (A.adjugate i k * A.adjugate j l - A.adjugate i l * A.adjugate j k) :=
  ⟨jacobiComp A i j k l, jacobi_adjugate_two_by_two_eq A hdet i j k l⟩

/-- **Exact all-`p` UFD factorization with complementary-minor action**: produces `r ∈ Dsp.projLau.range`
with `(projSubLau Dsp).det = r * D.s` AND the exact `(p - 1)`-th exterior action
`r * D.Φhat k l = ∑_{a < b} jacobiComp (projSubLau Dsp) a b k l * mu sigma 1 (D.Φhat a b)`. -/
theorem all_p_det_eq_r_mul_s_comp {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ r : Lau (p + 1), Dsp.projLau r = r ∧ r ≠ 0 ∧ (projSubLau Dsp).det = r * D.s ∧
      ∀ k l : Fin (p + 1), r * D.Φhat k l =
        ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp (projSubLau Dsp) a b k l * mu sigma 1 (D.Φhat a b) := by
  classical
  let R := Dsp.projLau.range
  let _ : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let toR : (x : Lau (p + 1)) → Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
  have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  let muR : R →+* R := (mu sigma 1).restrict R R fun x hx => by
    obtain ⟨y, hy⟩ := hx; exact ⟨mu sigma 1 y, by rw [← hy, projLau_mu_one_comm Dsp y]⟩
  let AR : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun i j => toR (projSubLau Dsp i j) (projLau_idem Dsp _)
  let ΦR : Matrix (Fin (p + 1)) (Fin (p + 1)) R := Matrix.of fun i j => toR (D.Φhat i j) (D.fΦ i j)
  let sR : R := toR D.s D.fs
  have hdetAR : AR.det.val = (projSubLau Dsp).det := by
    have h := (RingHom.map_det R.subtype AR).symm
    have hsub : R.subtype.mapMatrix AR = projSubLau Dsp := by refine Matrix.ext fun i j => rfl
    rw [hsub] at h; exact h.symm
  have hdetAR_ne : AR.det ≠ 0 := fun h => D.det_projSubLau_ne (by rw [← hdetAR, h]; rfl)
  have hsR_ne : sR ≠ 0 := fun h => D.hs (congrArg Subtype.val h)
  have hcongR : ARᵀ * ΦR * AR = sR • (ΦR.map muR) := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h := congrFun (congrFun D.congruence i) j
    have hmuR_val : ∀ x : R, (muR x).val = mu sigma 1 x.val := fun _ => rfl
    simpa [AR, ΦR, sR, toR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, AddSubmonoidClass.coe_finsetSum, hmuR_val] using h
  have hΦR_skew : ΦRᵀ = -ΦR := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h := congrFun (congrFun D.skew i) j
    simpa [ΦR, toR, Matrix.transpose_apply, Matrix.neg_apply] using h
  have hmuΦ_skew : ∀ a b : Fin (p + 1), muR (ΦR b a) = -muR (ΦR a b) := fun a b => by
    have h := congrFun (congrFun hΦR_skew a) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [h, map_neg]
  have hmuΦ_diag : ∀ a : Fin (p + 1), muR (ΦR a a) = 0 := fun a => by
    have h := hmuΦ_skew a a
    have h2 : muR (ΦR a a) + muR (ΦR a a) = 0 := by linear_combination h
    have hval : (muR (ΦR a a)).val + (muR (ΦR a a)).val = 0 := by
      have h' := congrArg Subtype.val h2
      simpa only [Subring.coe_add, ZeroMemClass.coe_zero] using h'
    have hval2 : (2 : Lau (p + 1)) * (muR (ΦR a a)).val = 0 := by
      have : (2 : Lau (p + 1)) * (muR (ΦR a a)).val = (muR (ΦR a a)).val + (muR (ΦR a a)).val := by ring
      rw [this, hval]
    have h2ne : (2 : Lau (p + 1)) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Lau (p + 1) => f.coeff 0) h0
      have h2c : ((2 : Lau (p + 1)).coeff 0 : ℤ) = 2 := by
        rw [show (2 : Lau (p + 1)) = 1 + 1 by ring, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        change (mon (0 : Fin (p + 1) → ℤ)).coeff 0 + (mon (0 : Fin (p + 1) → ℤ)).coeff 0 = 2
        simp [mon]
      rw [h2c] at hc
      change (2 : ℤ) = 0 at hc
      omega
    exact Subtype.ext ((mul_eq_zero.mp hval2).resolve_left h2ne)
  have hadj_sqR : (AR.det ^ 2) • ΦR = sR • (ARᵀ.adjugate * (ΦR.map muR) * AR.adjugate) := by
    have h1 := congrArg (fun M => ARᵀ.adjugate * M * AR.adjugate) hcongR
    have hL : ARᵀ.adjugate * (ARᵀ * ΦR * AR) * AR.adjugate = (AR.det ^ 2) • ΦR := by
      calc ARᵀ.adjugate * (ARᵀ * ΦR * AR) * AR.adjugate
          = (ARᵀ.adjugate * ARᵀ) * ΦR * (AR * AR.adjugate) := by simp only [Matrix.mul_assoc]
        _ = (ARᵀ.det • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R)) * ΦR * (AR.det • 1) := by
            rw [Matrix.adjugate_mul, Matrix.mul_adjugate]
        _ = (AR.det ^ 2) • ΦR := by
            rw [Matrix.det_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
              Matrix.mul_one, smul_smul, pow_two]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
    exact h1
  let MR : Fin (p + 1) → Fin (p + 1) → R := fun k l =>
    ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
      jacobiComp AR a b k l * muR (ΦR a b)
  have hMR : ∀ k l : Fin (p + 1),
      (ARᵀ.adjugate * (ΦR.map muR) * AR.adjugate) k l = AR.det * MR k l := by
    intro k l
    have hexp : (ARᵀ.adjugate * (ΦR.map muR) * AR.adjugate) k l =
        ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          (AR.adjugate a k * AR.adjugate b l - AR.adjugate b k * AR.adjugate a l) *
            muR (ΦR a b) := by
      have hraw : (ARᵀ.adjugate * (ΦR.map muR) * AR.adjugate) k l =
          ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
            AR.adjugate a k * muR (ΦR a b) * AR.adjugate b l := by
        rw [← Matrix.adjugate_transpose]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hraw]
      let P : Fin (p + 1) × Fin (p + 1) → R := fun ab =>
        AR.adjugate ab.1 k * muR (ΦR ab.1 ab.2) * AR.adjugate ab.2 l
      have hpair : ∑ a : Fin (p + 1), ∑ b : Fin (p + 1), P (a, b) =
          ∑ ab : Fin (p + 1) × Fin (p + 1), P ab := (Fintype.sum_prod_type P).symm
      rw [hpair]
      let S_lt : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.1 < ab.2
      let S_gt : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.2 < ab.1
      let S_eq : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.1 = ab.2
      have hpart : (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))) = S_lt ∪ (S_gt ∪ S_eq) := by
        ext ⟨a, b⟩; simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy a b with h | h | h
        · left; exact h
        · right; right; exact h
        · right; left; exact h
      have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
          true_and] at h1 h2
        rcases h2 with h2 | h2 <;> [exact lt_asymm h1 h2; exact h1.ne h2]
      have hdisj2 : Disjoint S_gt S_eq := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.ne h2.symm
      rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hsum_eq : ∑ ab ∈ S_eq, P ab = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ hab => by
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hab; subst hab
        simp [P, hmuΦ_diag]
      have hsum_gt : ∑ ab ∈ S_gt, P ab =
          ∑ ab ∈ S_lt, -(AR.adjugate ab.2 k * muR (ΦR ab.1 ab.2) * AR.adjugate ab.1 l) := by
        refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hab; simpa [S_lt, S_gt] using hab
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
        · intro ⟨a, b⟩ hab; exact ⟨(b, a), by simpa [S_lt, S_gt] using hab, rfl⟩
        · intro ⟨a, b⟩ _; simp only [P, hmuΦ_skew b a]; ring
      rw [hsum_eq, add_zero, hsum_gt, ← Finset.sum_add_distrib]
      let emb : Fin (p + 1) → Fin (p + 1) ↪ Fin (p + 1) × Fin (p + 1) :=
        fun a => ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩
      have hS_lt_eq : S_lt = Finset.univ.biUnion fun a : Fin (p + 1) =>
          (Finset.univ.filter (fun b : Fin (p + 1) => a < b)).map (emb a) := by
        ext ⟨a, b⟩; simp [S_lt, emb]
      rw [hS_lt_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [emb, Function.Embedding.coeFn_mk, P]; ring
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
          Function.Embedding.coeFn_mk] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hexp]
    dsimp only [MR]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hjac := jacobi_adjugate_two_by_two_eq AR hdetAR_ne a b k l
    have hswap : AR.adjugate a k * AR.adjugate b l - AR.adjugate b k * AR.adjugate a l =
        AR.adjugate a k * AR.adjugate b l - AR.adjugate a l * AR.adjugate b k := by ring
    rw [hswap, hjac, mul_assoc]
  have hcancel_det : ∀ k l : Fin (p + 1), AR.det * ΦR k l = sR * MR k l := by
    intro k l
    have hkl := congrFun (congrFun hadj_sqR k) l
    simp only [Matrix.smul_apply, smul_eq_mul, hMR k l] at hkl
    have hmul : AR.det * (AR.det * ΦR k l) = AR.det * (sR * MR k l) := by
      calc AR.det * (AR.det * ΦR k l) = (AR.det ^ 2) * ΦR k l := by ring
        _ = sR * (AR.det * MR k l) := hkl
        _ = AR.det * (sR * MR k l) := by ring
    exact mul_left_cancel₀ hdetAR_ne hmul
  let d : R := gcd sR AR.det
  have hd_ne : d ≠ 0 := by
    intro h0
    have := gcd_dvd_left sR AR.det
    rw [show gcd sR AR.det = d from rfl, h0, zero_dvd_iff] at this
    exact hsR_ne this
  obtain ⟨s', hs'⟩ := gcd_dvd_left sR AR.det
  obtain ⟨r', hr'⟩ := gcd_dvd_right sR AR.det
  have hrel_sr : IsRelPrime s' r' := by
    intro z hzs hzr
    have hdvd : d * z ∣ d * 1 := by
      rw [mul_one]; refine dvd_gcd ?_ ?_
      · rw [hs']; exact mul_dvd_mul_left d hzs
      · rw [hr']; exact mul_dvd_mul_left d hzr
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd_ne).mp hdvd)
  have hs'_dvd_Φ : ∀ k l : Fin (p + 1), s' ∣ ΦR k l := by
    intro k l
    have hmul : d * (r' * ΦR k l) = d * (s' * MR k l) := by
      calc d * (r' * ΦR k l) = AR.det * ΦR k l := by rw [← mul_assoc, ← hr']
        _ = sR * MR k l := hcancel_det k l
        _ = d * (s' * MR k l) := by rw [← mul_assoc, ← hs']
    have hcan : r' * ΦR k l = s' * MR k l := mul_left_cancel₀ hd_ne hmul
    exact hrel_sr.dvd_of_dvd_mul_left ⟨MR k l, hcan⟩
  have hs'_unit : IsUnit s' := by
    obtain ⟨u_val, fu, hu⟩ := D.Φ_prim s'.val (hfixR s') fun k l => by
      obtain ⟨qR, hqR⟩ := hs'_dvd_Φ k l
      exact ⟨qR.val, hfixR qR, congrArg Subtype.val hqR⟩
    exact isUnit_iff_exists_inv.mpr ⟨toR u_val fu, Subtype.ext hu⟩
  obtain ⟨u, hu⟩ := hs'_unit
  let rR : R := (u⁻¹ : Rˣ).val * r'
  have hfac : AR.det = rR * sR := by
    calc AR.det = d * r' := hr'
      _ = d * ((u : R) * (u⁻¹ : Rˣ).val * r') := by simp
      _ = rR * (d * s') := by rw [hu]; dsimp only [rR]; ring
      _ = rR * sR := by rw [← hs']
  have hrR_ne : rR.val ≠ 0 := by
    intro h0
    have h1 := congrArg Subtype.val hfac
    rw [hdetAR, Subring.coe_mul, h0, zero_mul] at h1
    exact D.det_projSubLau_ne h1
  have hr_comp : ∀ k l : Fin (p + 1), rR * ΦR k l = MR k l := by
    intro k l
    have h1 : sR * (rR * ΦR k l) = sR * MR k l := by
      rw [← mul_assoc, mul_comm sR rR, ← hfac]
      exact hcancel_det k l
    exact mul_left_cancel₀ hsR_ne h1
  refine ⟨rR.val, hfixR rR, hrR_ne, ?_, fun k l => ?_⟩
  · have h1 := congrArg Subtype.val hfac
    simpa [hdetAR, sR, toR] using h1
  · have h1 := congrArg Subtype.val (hr_comp k l)
    have hsub : AR.map R.subtype = projSubLau Dsp := by refine Matrix.ext fun i j => rfl
    have hjac_val : ∀ a b : Fin (p + 1), (jacobiComp AR a b k l).val = jacobiComp (projSubLau Dsp) a b k l :=
      fun a b => by
        change R.subtype (jacobiComp AR a b k l) = _
        rw [map_jacobiComp, hsub]
    have hmuR_val : ∀ x : R, (muR x).val = mu sigma 1 x.val := fun _ => rfl
    simpa only [MR, ΦR, toR, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, hjac_val,
      hmuR_val, Matrix.of_apply] using h1

/-- **Dimension-free exact UFD factorization `(projSubLau Dsp).det = r * D.s` (`ALL p ≥ 1`,
`k = 1`, `ALL q(0) ≠ 0`, ZERO fixed `n`, ZERO unit/irreducibility/single-prime assumptions)**:
immediate projection of `all_p_det_eq_r_mul_s_comp`. -/
theorem all_p_det_eq_r_mul_s {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ r : Lau (p + 1), Dsp.projLau r = r ∧ r ≠ 0 ∧ (projSubLau Dsp).det = r * D.s := by
  obtain ⟨r, fr, hr, hfac, _⟩ := all_p_det_eq_r_mul_s_comp Dsp D
  exact ⟨r, fr, hr, hfac⟩

/-! ### 9. All-`p` vanishing `ev₁(D.s) = 0`, non-monomiality of `D.s`, and strict `Φhat` diameter -/

/-- **All-`p` vanishing `taylorCoeff ell 0 D.s = 0`** (EVERY `p ≥ 1`, EVERY `q(0) ≠ 0`, ZERO
fixed `n`, ZERO unit/irreducibility/single-prime assumptions):
at the minimal nonvanishing `ell`-Taylor order `r₀` of `D.Φhat`, `D.kills_slow` +
`ChainSpeed.slow_only_length` forces `Φ₀ * M^{p+1}` to have rank `≤ 1`
(`c ⊗ ell`), so `(M^{p+1})ᵀ * Φ₀ * M^{p+1}` is both skew-symmetric and rank `≤ 1`, hence `0`!
Comparing with `all_p_m_step_congruence` at `m = p + 1` forces `(taylorCoeff ell 0 D.s)^{p+1} = 0`. -/
theorem all_p_s_ev_zero {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) :
    taylorCoeff ell 0 D.s = 0 := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  have hex : ∃ k : ℕ, ∃ i j : Fin (p + 1), taylorCoeff ell k (D.Φhat i j) ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_taylorCoeff_ne_zero hb nil lengths Dsp (D.fΦ D.a₀ D.a₁) D.Φ_a0a1_ne
    exact ⟨k, D.a₀, D.a₁, hk⟩
  let r₀ : ℕ := Nat.find hex
  have hr₀_ne : ∃ i j : Fin (p + 1), taylorCoeff ell r₀ (D.Φhat i j) ≠ 0 := Nat.find_spec hex
  have hr₀_min : ∀ k < r₀, ∀ i j : Fin (p + 1), taylorCoeff ell k (D.Φhat i j) = 0 := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot
  let Φ₀ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j => taylorCoeff ell r₀ (D.Φhat i j)
  have hΦ₀_skew : Φ₀ᵀ = -Φ₀ := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun D.skew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Φ₀, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, h, taylorCoeff_neg]
  have htaylor_mu : ∀ (m k : ℕ) (f : Lau (p + 1)),
      taylorCoeff ell k (mu sigma m f) = (beta ^ m) ^ k * taylorCoeff ell k f := by
    intro m
    induction m with
    | zero => intro k f; rw [mu_zero_level, pow_zero, one_pow, one_mul]
    | succ m ih =>
      intro k f
      have hstep : mu sigma (m + 1) f = mu sigma 1 (mu sigma m f) := by rw [mu_comp]
      rw [hstep, taylorCoeff_mu_one lengths, ih]
      rw [pow_succ', mul_pow, mul_assoc]
  have htaylor_muProd0 : ∀ (m : ℕ) (f : Lau (p + 1)),
      taylorCoeff ell 0 (muProd sigma f m) = (taylorCoeff ell 0 f) ^ m := by
    intro m f
    induction m with
    | zero =>
      rw [muProd, Finset.range_zero, Finset.prod_empty, pow_zero]
      change taylorCoeff ell 0 (mon (0 : Fin (p + 1) → ℤ)) = 1
      rw [mon, taylorCoeff_single]; simp
    | succ m ih =>
      rw [muProd_succ, taylorCoeff_mul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        ih, htaylor_mu m 0 f, pow_zero, one_mul, pow_succ]
  have htaylor_A_m : ∀ (m : ℕ) (i j : Fin (p + 1)),
      taylorCoeff ell 0 (projSubLauIter Dsp m i j) = ((sigma.mat ^ m) i j : ℝ) := by
    intro m i j
    simp only [projSubLauIter, Matrix.of_apply]
    rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_chain]
    have hab : ab (sigma.iter m j) = (sigma.mat ^ m) *ᵥ Pi.single j 1 := by
      have h := OrderedResidueSupport.ab_flatMap_iter sigma m [j]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] using h
    rw [hab, Matrix.mulVec_single_one, Matrix.col_apply]
  let Mp1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := (sigma.mat ^ (p + 1)).map (Int.castRingHom ℝ)
  -- Take `taylorCoeff ell r₀` of `all_p_m_step_congruence` at `m = p + 1`
  have hcong_r0 : Mp1ᵀ * Φ₀ * Mp1 =
      (taylorCoeff ell 0 D.s ^ (p + 1) * (beta ^ (p + 1)) ^ r₀) • Φ₀ := by
    refine Matrix.ext fun a b => ?_
    have hc := congrArg (taylorCoeff ell r₀)
      (congrFun (congrFun (all_p_m_step_congruence Dsp D (p + 1)) a) b)
    -- RHS
    have hRHS : taylorCoeff ell r₀ ((muProd sigma D.s (p + 1) • D.Φhat.map (mu sigma (p + 1))) a b) =
        taylorCoeff ell 0 D.s ^ (p + 1) * (beta ^ (p + 1)) ^ r₀ * Φ₀ a b := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      rw [taylorCoeff_mul, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, htaylor_muProd0, htaylor_mu]; simp only [Φ₀, Matrix.of_apply]; ring
      · intro k hk hk0
        have hklt : k < r₀ + 1 := Finset.mem_range.mp hk
        rw [htaylor_mu, hr₀_min (r₀ - k) (by omega), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r₀)) h
    -- LHS
    have hLHS : taylorCoeff ell r₀ (((projSubLauIter Dsp (p + 1))ᵀ * D.Φhat *
          projSubLauIter Dsp (p + 1)) a b) = (Mp1ᵀ * Φ₀ * Mp1) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, taylorCoeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, taylorCoeff_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [taylorCoeff_mul, Finset.sum_eq_single r₀]
      · rw [Nat.sub_self, htaylor_A_m (p + 1) j b]
        rw [taylorCoeff_mul, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, htaylor_A_m (p + 1) i a]
          simp only [Mp1, Φ₀, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
        · intro k hk hk0
          have hklt : k < r₀ + 1 := Finset.mem_range.mp hk
          rw [hr₀_min (r₀ - k) (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r₀)) h
      · intro k hk hkr
        have hklt : k < r₀ + 1 := Finset.mem_range.mp hk
        have hkltr : k < r₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp hklt) hkr
        have hzero : taylorCoeff ell k (projSubLauIter Dsp (p + 1) i a * D.Φhat i j) = 0 := by
          rw [taylorCoeff_mul]
          refine Finset.sum_eq_zero fun t ht => ?_
          have htlt : t < k + 1 := Finset.mem_range.mp ht
          rw [hr₀_min (k - t) (by omega), mul_zero]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r₀)) h
    rw [hLHS, hRHS] at hc
    simpa only [Matrix.smul_apply, smul_eq_mul] using hc
  -- Every row of `Φ₀` kills `moment ell Y` for all slow closed chains `Y`!
  have hall : ∀ φ : Fin (p + 1) → ℝ,
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat ^ (p + 1)) *ᵥ D) = 0 :=
    fun φ kill => ⟨_, slow_only_length_sub pisot lengths φ kill 0⟩
  have hrow_rank1 : ∀ i : Fin (p + 1), ∃ c : ℝ, ∀ j : Fin (p + 1),
      (Φ₀ * Mp1) i j = c * (beta ^ (p + 1) * ell j) := by
    intro i
    have hkill : ∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 → Slow sigma ell Y →
        ∑ j : Fin (p + 1), Φ₀ i j * moment ell Y j = 0 := by
      intro Y hY hslow
      have h0 := congrArg (taylorCoeff ell (r₀ + 1)) (congrFun (D.kills_slow Y hY hslow) i)
      rw [Pi.zero_apply, taylorCoeff_zero_fun] at h0
      simp only [Matrix.mulVec, dotProduct, taylorCoeff_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [taylorCoeff_mul, Finset.sum_eq_single r₀]
      · rw [Nat.add_sub_cancel_left]
        have h1 : taylorCoeff ell 1 (Dsp.projChain Y j) = moment ell Y j := by
          simp only [SplitData.projChain]
          rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx]; rfl
        rw [h1]; rfl
      · intro k hk hkr
        have hklt : k < r₀ + 2 := Finset.mem_range.mp hk
        by_cases hk_lt : k < r₀
        · rw [hr₀_min k hk_lt, zero_mul]
        · have hk_eq : k = r₀ + 1 := by omega
          subst hk_eq
          rw [Nat.sub_self]
          have haug : taylorCoeff ell 0 (Dsp.projChain Y j) = 0 := by
            simp only [SplitData.projChain]
            rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_idx]
            exact aug_zero hY j
          rw [haug, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    obtain ⟨c, hc⟩ := hall (fun j => Φ₀ i j) hkill
    refine ⟨c, fun j => ?_⟩
    have hj := hc (Pi.single j 1)
    have hobs_sub : observedLength (fun a => Φ₀ i a - c * ell a) ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) =
        (Φ₀ * Mp1) i j - c * observedLength ell ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) := by
      unfold observedLength
      simp only [Matrix.mul_apply, Mp1, Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec_single_one,
        Matrix.col_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    have hlen : observedLength ell ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) = beta ^ (p + 1) * ell j := by
      rw [ell_pow_hom lengths (p + 1) (Pi.single j 1), obs_single]
    have hsub0 : observedLength (fun a => Φ₀ i a - c * ell a) ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) = 0 :=
      hj
    rw [hobs_sub, hlen] at hsub0
    linarith
  choose c hc using hrow_rank1
  -- Therefore `Mp1ᵀ * Φ₀ * Mp1 = u ⊗ ell` is both rank `≤ 1` and skew-symmetric, hence `0`!
  let u : Fin (p + 1) → ℝ := fun a => ∑ k : Fin (p + 1), Mp1 k a * (c k * beta ^ (p + 1))
  have hprod_rank1 : ∀ a b : Fin (p + 1), (Mp1ᵀ * Φ₀ * Mp1) a b = u a * ell b := by
    intro a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hc, u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hprod_skew : (Mp1ᵀ * Φ₀ * Mp1)ᵀ = -(Mp1ᵀ * Φ₀ * Mp1) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΦ₀_skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hu0 : ∀ a : Fin (p + 1), u a = 0 := by
    intro a
    have hdiag := congrFun (congrFun hprod_skew a) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hprod_rank1 a a] at hdiag
    have h2 : 2 * (u a * ell a) = 0 := by linarith
    have hprod0 : u a * ell a = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_right (lengths.1 a).ne'
  obtain ⟨a₀, b₀, hΦab⟩ := hr₀_ne
  have hzero := congrFun (congrFun hcong_r0 a₀) b₀
  rw [hprod_rank1 a₀ b₀, hu0 a₀, zero_mul] at hzero
  simp only [Matrix.smul_apply, smul_eq_mul, Φ₀, Matrix.of_apply] at hzero
  have hpow0 : taylorCoeff ell 0 D.s ^ (p + 1) = 0 := by
    have h1 := (mul_eq_zero.mp hzero.symm).resolve_right hΦab
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero r₀ (pow_pos hb (p + 1)).ne')
  by_contra h
  exact pow_ne_zero (p + 1) h hpow0

/-- **All-`p` non-monomiality of `D.s` and strict `Φhat` diameter**:
from `taylorCoeff ell 0 D.s = 0` and `D.s ≠ 0`, `D.s` has at least 2 support points, strictly
positive `ell`-diameter `0 < max_ell(D.s) - min_ell(D.s)`, and every nonzero entry of `D.Φhat`
satisfies the strict diameter bound `diam_ell(D.Φhat j₁ j₂) < ell j₁ + ell j₂`. -/
theorem all_p_s_nonmonomial_and_strict_Φhat_diam {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) :
    2 ≤ D.s.coeff.support.card ∧
    0 < topVal (observedLength ell) D.s D.hs + topVal (observedLength (-ell)) D.s D.hs ∧
    ∀ {j₁ j₂ : Fin (p + 1)} (hΦne : D.Φhat j₁ j₂ ≠ 0),
      topVal (observedLength ell) (D.Φhat j₁ j₂) hΦne +
        topVal (observedLength (-ell)) (D.Φhat j₁ j₂) hΦne < ell j₁ + ell j₂ := by
  have expands := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  have hev0 : taylorCoeff ell 0 D.s = 0 := all_p_s_ev_zero pisot lengths Dsp D
  have hne_supp : D.s.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h; exact D.hs (by ext v; rw [h]; rfl)
  have hcard2 : 2 ≤ D.s.coeff.support.card := by
    by_contra hlt
    have hcard1 : D.s.coeff.support.card = 1 := by
      have hpos : 0 < D.s.coeff.support.card := Finset.card_pos.mpr hne_supp
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1
    have hsum : taylorCoeff ell 0 D.s = (D.s.coeff v₀ : ℝ) := by
      rw [taylorCoeff_zero_idx]; unfold ev
      rw [hv₀, Finset.sum_singleton, mul_one]
    rw [hsum] at hev0
    have hc0 : D.s.coeff v₀ = 0 := Int.cast_eq_zero.mp hev0
    have hmem : v₀ ∈ D.s.coeff.support := by rw [hv₀]; exact Finset.mem_singleton_self v₀
    exact (Finsupp.mem_support_iff.mp hmem) hc0
  have hneg_obs : ∀ v : Fin (p + 1) → ℤ, observedLength (-ell) v = -observedLength ell v := fun v => by
    unfold observedLength; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hdiam_pos : 0 < topVal (observedLength ell) D.s D.hs + topVal (observedLength (-ell)) D.s D.hs := by
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.s.coeff.support.card)
    have hneq_ell : observedLength ell v₁ ≠ observedLength ell v₂ := fun heq =>
      hvne (Dsp.ell_inj_supp hb nil lengths D.fs v₁ v₂
        (Finsupp.mem_support_iff.mp hv₁) (Finsupp.mem_support_iff.mp hv₂) heq)
    have h1_hi : observedLength ell v₁ ≤ topVal (observedLength ell) D.s D.hs :=
      Finset.le_sup' (observedLength ell) hv₁
    have h2_hi : observedLength ell v₂ ≤ topVal (observedLength ell) D.s D.hs :=
      Finset.le_sup' (observedLength ell) hv₂
    have h1_lo : -observedLength ell v₁ ≤ topVal (observedLength (-ell)) D.s D.hs := by
      rw [← hneg_obs]; exact Finset.le_sup' (observedLength (-ell)) hv₁
    have h2_lo : -observedLength ell v₂ ≤ topVal (observedLength (-ell)) D.s D.hs := by
      rw [← hneg_obs]; exact Finset.le_sup' (observedLength (-ell)) hv₂
    rcases lt_or_gt_of_ne hneq_ell with hlt | hgt <;> linarith
  refine ⟨hcard2, hdiam_pos, fun {j₁ j₂} hΦne => ?_⟩
  have hbox := (all_p_s_ell_diameter_box expands nil lengths Dsp D hΦne).2.2
  have hpos_div : 0 < (topVal (observedLength ell) D.s D.hs - (-topVal (observedLength (-ell)) D.s D.hs)) /
      (beta - 1) := div_pos (by linarith) (sub_pos.mpr expands)
  linarith

/-! ### 10. All-`p` exact pinning `ev₁(r) = (-1)^p q(0)` and `ev₁(D.Φhat) = 0` (`∀ p ≥ 2`, `∀ q(0) ≠ 0`) -/

/-- **All-`p` exact Plücker/Taylor pinning** (`EVERY p ≥ 2`, `k = 1`, `EVERY q(0) ≠ 0`, ZERO fixed `n`,
ZERO unit/irreducibility/single-prime assumptions):
evaluates the polynomial Jacobi complementary-minor identity on `X • 1 - M_ℝ` at `(G₀, v_beta)` and
`X = 0` to prove `beta * r(1) = beta ^ r₀ * ((-1)^p * q(0))`, which by `pisot_pow_irrational`
pins the minimal `ell`-vanishing order of `D.Φhat` to **`r₀ = 1`** (`∀ i j, taylorCoeff ell 0 (D.Φhat i j) = 0`,
`∃ i j, taylorCoeff ell 1 (D.Φhat i j) ≠ 0`) AND pins **`taylorCoeff ell 0 r = (-1)^p * q(0)`**! -/
theorem all_p_r_ev_eq_q0_and_Φhat_ev_zero {p : ℕ} (hp2 : 2 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ r : Lau (p + 1), Dsp.projLau r = r ∧ r ≠ 0 ∧ (projSubLau Dsp).det = r * D.s ∧
      taylorCoeff ell 0 r = (-1 : ℝ) ^ p * (q.coeff 0 : ℝ) ∧
      (∀ i j : Fin (p + 1), taylorCoeff ell 0 (D.Φhat i j) = 0) ∧
      (∃ i j : Fin (p + 1), taylorCoeff ell 1 (D.Φhat i j) ≠ 0) := by
  classical
  have expands := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  have hqne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have hdetM : sigma.mat.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hpq, Polynomial.coeff_X_mul_zero, mul_zero]
  have hdeg_q : q.natDegree = p := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_mul X_ne_zero hqne, natDegree_X] at h
    omega
  have hqP : IsPisotPoly q beta := by
    have hmon : q.Monic := by
      have hm := Matrix.charpoly_monic sigma.mat
      rw [hpq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hm
      exact hm
    have hX_ne_b : (beta : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hCeq : sigma.mat.charpoly.map (Int.castRingHom ℂ) = X * q.map (Int.castRingHom ℂ) := by
      rw [hpq, Polynomial.map_mul, Polynomial.map_X]
    refine ⟨hmon, expands, ?_, ?_⟩
    · have h1 := pisot.2.2.1
      have hrmX : (X : ℂ[X]).rootMultiplicity (beta : ℂ) = 0 := by
        rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.rootMultiplicity_X_sub_C, if_neg hX_ne_b]
      rw [hCeq, Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        hrmX, zero_add] at h1
      exact h1
    · intro z hz hzb
      refine pisot.2.2.2 z ?_ hzb
      rw [hCeq, Polynomial.mem_roots (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        Polynomial.IsRoot, Polynomial.eval_mul,
        (Polynomial.mem_roots (hmon.map _).ne_zero).mp hz, mul_zero]
  -- Extract `r` and its complementary-minor action on `D.Φhat`
  obtain ⟨r, fr, hr, hfac, hr_comp⟩ := all_p_det_eq_r_mul_s_comp Dsp D
  -- Extract `G₀, ψZ` from `split_outer_of_k_eq_one` via a nonzero left kernel vector of `M`
  let Mℝ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := sigma.mat.map (Int.castRingHom ℝ)
  have hdetMℝ : Mℝᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    have h := (RingHom.map_det (Int.castRingHom ℝ) sigma.mat).symm
    change Mℝ.det = (sigma.mat.det : ℝ) at h
    rw [h, hdetM, Int.cast_zero]
  obtain ⟨ψ, hψ_ne, hMψ⟩ := exists_mulVec_eq_zero_of_det_eq_zero Mℝᵀ hdetMℝ
  have hperron : ∀ v : Fin (p + 1) → ℤ, observedLength ψ ((sigma.mat ^ (p + 1)) *ᵥ v) = 0 := by
    intro v
    have h1 : ∀ w : Fin (p + 1) → ℤ, observedLength ψ (sigma.mat *ᵥ w) = 0 := fun w => by
      have hdot : ψ ⬝ᵥ (Mℝ *ᵥ fun i => (w i : ℝ)) = 0 := by
        have h : (Mℝᵀ *ᵥ ψ) ⬝ᵥ (fun i => (w i : ℝ)) = 0 := by rw [hMψ, zero_dotProduct]
        rw [← h]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simpa only [observedLength, Matrix.mulVec, dotProduct, Mℝ, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul] using hdot
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact h1 _
  obtain ⟨G₀, ψZ, -, hQ, hψG, hψM, hMG, -⟩ := split_outer_of_k_eq_one Dsp hpq hq0 hdetM ψ hperron
  -- Constructive right `beta`-eigenvector `v_beta` with `ell ⬝ᵥ v_beta ≠ 0`
  let qℝ : ℝ[X] := q.map (Int.castRingHom ℝ)
  have hqℝ_ne : qℝ ≠ 0 := (hqP.1.map (Int.castRingHom ℝ)).ne_zero
  have hbeta_root : qℝ.IsRoot beta := by
    have hC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
      (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp (by
        rw [hqP.2.2.1]; norm_num)
    have hmap : q.map (Int.castRingHom ℂ) = qℝ.map (algebraMap ℝ ℂ) := by
      dsimp only [qℝ]; rw [Polynomial.map_map]; congr 1
    rw [hmap, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
      show (beta : ℂ) = algebraMap ℝ ℂ beta from rfl, Polynomial.aeval_algebraMap_apply] at hC
    exact Complex.ofReal_eq_zero.mp hC
  obtain ⟨hpoly, hhpoly⟩ := Polynomial.dvd_iff_isRoot.mpr hbeta_root
  have hh_eval_ne : hpoly.eval beta ≠ 0 := by
    intro h0
    obtain ⟨h2, hh2⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd2 : (X - C (beta : ℂ)) ^ 2 ∣ q.map (Int.castRingHom ℂ) := by
      refine ⟨h2.map (algebraMap ℝ ℂ), ?_⟩
      have hmap : q.map (Int.castRingHom ℂ) = qℝ.map (algebraMap ℝ ℂ) := by
        dsimp only [qℝ]; rw [Polynomial.map_map]; congr 1
      rw [hmap, hhpoly, hh2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      change (X - C (beta : ℂ)) * ((X - C (beta : ℂ)) * Polynomial.map (algebraMap ℝ ℂ) h2) =
        (X - C (beta : ℂ)) ^ 2 * Polynomial.map (algebraMap ℝ ℂ) h2
      ring
    have hle2 : 2 ≤ (q.map (Int.castRingHom ℂ)).rootMultiplicity (beta : ℂ) :=
      (Polynomial.le_rootMultiplicity_iff (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mpr hdvd2
    rw [hqP.2.2.1] at hle2; omega
  let Bmat : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Polynomial.aeval Mℝ (X * hpoly)
  let v_beta : Fin (p + 1) → ℝ := Bmat *ᵥ Pi.single 0 1
  have hv_eig : Mℝ *ᵥ v_beta = beta • v_beta := by
    have hchar : Polynomial.aeval Mℝ (X * qℝ) = 0 := by
      have h1 : Mℝ.charpoly = X * qℝ := by
        have hm := Matrix.charpoly_map sigma.mat (Int.castRingHom ℝ)
        rw [hpq, Polynomial.map_mul, Polynomial.map_X] at hm
        exact hm
      rw [← h1]
      exact Matrix.aeval_self_charpoly Mℝ
    have hprod0 : (Mℝ - beta • 1) * Bmat = 0 := by
      have h1 : (Mℝ - beta • 1) * Bmat = Polynomial.aeval Mℝ ((X - C beta) * (X * hpoly)) := by
        simp only [Bmat, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one]
      rw [h1, show (X - C beta) * (X * hpoly) = X * ((X - C beta) * hpoly) by ring, ← hhpoly]
      exact hchar
    have hv0 : (Mℝ - beta • 1) *ᵥ v_beta = 0 := by
      dsimp only [v_beta]; rw [Matrix.mulVec_mulVec, hprod0, Matrix.zero_mulVec]
    funext i
    have hi := congrFun hv0 i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  have hell_Mℝ : ell ᵥ* Mℝ = beta • ell := by
    funext b
    have hlen := ell_pow_hom lengths 1 (Pi.single b 1)
    rw [pow_one, pow_one, obs_single] at hlen
    simpa only [Matrix.vecMul, dotProduct, Mℝ, Matrix.map_apply, Int.coe_castRingHom,
      Pi.smul_apply, smul_eq_mul, observedLength, Matrix.mulVec_single_one, Matrix.col_apply] using hlen
  have hell_aeval : ∀ P : ℝ[X], ell ᵥ* Polynomial.aeval Mℝ P = (P.eval beta) • ell := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.eval_add, add_smul, Matrix.vecMul_add, ih₁, ih₂]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
      have hpow : ell ᵥ* (Mℝ ^ k) = (beta ^ k) • ell := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, ← Matrix.vecMul_vecMul, ihk, Matrix.smul_vecMul, hell_Mℝ, smul_smul, pow_succ]
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.vecMul_smul, hpow, smul_smul]
  have hell_v_beta_ne : ell ⬝ᵥ v_beta ≠ 0 := by
    have hdot : ell ⬝ᵥ v_beta = (beta * hpoly.eval beta) * ell 0 := by
      dsimp only [v_beta, Bmat]
      rw [Matrix.dotProduct_mulVec, hell_aeval (X * hpoly)]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, dotProduct_single, mul_one,
        Pi.smul_apply, smul_eq_mul]
    rw [hdot]
    exact mul_ne_zero (mul_ne_zero hb.ne' hh_eval_ne) (lengths.1 0).ne'
  -- Minimal nonvanishing `ell`-Taylor order `r₀` of `D.Φhat`
  have hex : ∃ k : ℕ, ∃ i j : Fin (p + 1), taylorCoeff ell k (D.Φhat i j) ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_taylorCoeff_ne_zero hb nil lengths Dsp (D.fΦ D.a₀ D.a₁) D.Φ_a0a1_ne
    exact ⟨k, D.a₀, D.a₁, hk⟩
  let r₀ : ℕ := Nat.find hex
  have hr₀_ne : ∃ i j : Fin (p + 1), taylorCoeff ell r₀ (D.Φhat i j) ≠ 0 := Nat.find_spec hex
  have hr₀_min : ∀ k < r₀, ∀ i j : Fin (p + 1), taylorCoeff ell k (D.Φhat i j) = 0 := by
    intro k hk; have hnot := Nat.find_min hex hk; push Not at hnot; exact hnot
  let Φ₀ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j => taylorCoeff ell r₀ (D.Φhat i j)
  have hΦ₀_skew : Φ₀ᵀ = -Φ₀ := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun D.skew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Φ₀, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, h, taylorCoeff_neg]
  -- Prove `G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta) ≠ 0` via the decomposition `ℝ^{p+1} = (im(P) ∩ ker ell) ⊕ ℝ v_beta ⊕ ℝ G₀`
  let G₀ℝ : Fin (p + 1) → ℝ := fun a => (G₀ a : ℝ)
  let ψZℝ : Fin (p + 1) → ℝ := fun a => (ψZ a : ℝ)
  let Pℝ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Dsp.P.map (Int.castRingHom ℝ)
  have hMGℝ : Mℝ *ᵥ G₀ℝ = 0 := by
    funext i
    have hi := congrArg (Int.cast (R := ℝ)) (congrFun hMG i)
    simpa only [Mℝ, G₀ℝ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Int.cast_sum, Int.cast_mul, Int.cast_zero, Pi.zero_apply] using hi
  have hψMℝ : ψZℝ ᵥ* Mℝ = 0 := by
    funext j
    have hj := congrArg (Int.cast (R := ℝ)) (congrFun hψM j)
    simpa only [Mℝ, ψZℝ, Matrix.vecMul, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Int.cast_sum, Int.cast_mul, Int.cast_zero, Pi.zero_apply] using hj
  have hψGℝ : ψZℝ ⬝ᵥ G₀ℝ = 1 := by
    have h := congrArg (Int.cast (R := ℝ)) hψG
    simpa only [ψZℝ, G₀ℝ, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_one] using h
  have hQℝ : ∀ x : Fin (p + 1) → ℝ, x = Pℝ *ᵥ x + (ψZℝ ⬝ᵥ x) • G₀ℝ := by
    intro x; funext i
    have hi : ∀ j, (1 - Pℝ) i j = G₀ℝ i * ψZℝ j := fun j => by
      have h := congrArg (Int.cast (R := ℝ)) (congrFun (congrFun hQ i) j)
      simpa only [Pℝ, G₀ℝ, ψZℝ, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.vecMulVec_apply, Int.cast_sub, Int.cast_mul,
        Int.cast_ite, Int.cast_one, Int.cast_zero] using h
    have hsub : ((1 - Pℝ) *ᵥ x) i = G₀ℝ i * (ψZℝ ⬝ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, hi, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hsub
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hPv_beta : Pℝ *ᵥ v_beta = v_beta := by
    have hψv : ψZℝ ⬝ᵥ v_beta = 0 := by
      have h1 : beta * (ψZℝ ⬝ᵥ v_beta) = 0 := by
        calc beta * (ψZℝ ⬝ᵥ v_beta) = ψZℝ ⬝ᵥ (beta • v_beta) := by rw [dotProduct_smul, smul_eq_mul]
          _ = ψZℝ ⬝ᵥ (Mℝ *ᵥ v_beta) := by rw [hv_eig]
          _ = (ψZℝ ᵥ* Mℝ) ⬝ᵥ v_beta := Matrix.dotProduct_mulVec ψZℝ Mℝ v_beta
          _ = 0 := by rw [hψMℝ, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left hb.ne'
    have h := hQℝ v_beta
    rw [hψv, zero_smul, add_zero] at h
    exact h.symm
  have hell_P : ∀ x : Fin (p + 1) → ℝ, ell ⬝ᵥ (Pℝ *ᵥ x) = ell ⬝ᵥ x := by
    intro x
    have hellG : ell ⬝ᵥ G₀ℝ = 0 := by
      have h1 : beta * (ell ⬝ᵥ G₀ℝ) = 0 := by
        calc beta * (ell ⬝ᵥ G₀ℝ) = (beta • ell) ⬝ᵥ G₀ℝ := by rw [smul_dotProduct, smul_eq_mul]
          _ = (ell ᵥ* Mℝ) ⬝ᵥ G₀ℝ := by rw [hell_Mℝ]
          _ = ell ⬝ᵥ (Mℝ *ᵥ G₀ℝ) := (Matrix.dotProduct_mulVec ell Mℝ G₀ℝ).symm
          _ = 0 := by rw [hMGℝ, dotProduct_zero]
      exact (mul_eq_zero.mp h1).resolve_left hb.ne'
    conv_rhs => rw [hQℝ x]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hellG, mul_zero, add_zero]
  -- `Φ₀ *ᵥ (Pℝ *ᵥ x) = (ell ⬝ᵥ x) • c'` via `slow_only_length` + `Dsp.right`
  have hall : ∀ φ : Fin (p + 1) → ℝ,
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat ^ (p + 1)) *ᵥ D) = 0 :=
    fun φ kill => ⟨_, slow_only_length_sub pisot lengths φ kill 0⟩
  let Mp1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := (sigma.mat ^ (p + 1)).map (Int.castRingHom ℝ)
  have hΦ₀_Mp1 : ∀ i : Fin (p + 1), ∃ c : ℝ, ∀ j : Fin (p + 1),
      (Φ₀ * Mp1) i j = c * (beta ^ (p + 1) * ell j) := by
    intro i
    have hkill : ∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 → Slow sigma ell Y →
        ∑ j : Fin (p + 1), Φ₀ i j * moment ell Y j = 0 := by
      intro Y hY hsl
      have h0 := congrArg (taylorCoeff ell (r₀ + 1))
        (congrFun (D.kills_slow Y hY hsl) i)
      rw [Pi.zero_apply, taylorCoeff_zero_fun] at h0
      simp only [Matrix.mulVec, dotProduct, taylorCoeff_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [taylorCoeff_mul, Finset.sum_eq_single r₀]
      · rw [Nat.add_sub_cancel_left]
        have h1 : taylorCoeff ell 1 (Dsp.projChain Y j) = moment ell Y j := by
          simp only [SplitData.projChain]
          rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx]; rfl
        rw [h1]; rfl
      · intro k hk hkr
        have hklt : k < r₀ + 2 := Finset.mem_range.mp hk
        by_cases hk_lt : k < r₀
        · rw [hr₀_min k hk_lt, zero_mul]
        · have hk_eq : k = r₀ + 1 := by omega
          subst hk_eq; rw [Nat.sub_self]
          have haug : taylorCoeff ell 0 (Dsp.projChain Y j) = 0 := by
            simp only [SplitData.projChain]
            rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_idx]
            exact aug_zero hY j
          rw [haug, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    obtain ⟨c, hc⟩ := hall (fun j => Φ₀ i j) hkill
    refine ⟨c, fun j => ?_⟩
    have hj := hc (Pi.single j 1)
    have hobs_sub : observedLength (fun a => Φ₀ i a - c * ell a) ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) =
        (Φ₀ * Mp1) i j - c * observedLength ell ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) := by
      unfold observedLength
      simp only [Matrix.mul_apply, Mp1, Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec_single_one,
        Matrix.col_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    have hlen : observedLength ell ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) = beta ^ (p + 1) * ell j := by
      rw [ell_pow_hom lengths (p + 1) (Pi.single j 1), obs_single]
    change observedLength (fun a => Φ₀ i a - c * ell a) ((sigma.mat ^ (p + 1)) *ᵥ Pi.single j 1) = 0 at hj
    rw [hobs_sub, hlen] at hj; linarith
  choose c_row hc_row using hΦ₀_Mp1
  have hΦ₀_kills_ker : ∀ w : Fin (p + 1) → ℝ, Pℝ *ᵥ w = w → ell ⬝ᵥ w = 0 → Φ₀ *ᵥ w = 0 := by
    intro w hPw hellw
    let Wℝ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Dsp.W.map (Int.castRingHom ℝ)
    have hMW : Mp1 * Wℝ = (Dsp.N : ℝ) • Pℝ := by
      have h := Dsp.perron.symm
      refine Matrix.ext fun i j => ?_
      have hij := congrArg (Int.cast (R := ℝ)) (congrFun (congrFun h i) j)
      simpa only [Mp1, Wℝ, Pℝ, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, zsmul_eq_mul, smul_eq_mul] using hij
    have hN_ne : (Dsp.N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr Dsp.N0
    have hell_W : ell ⬝ᵥ (Wℝ *ᵥ w) = 0 := by
      have h1 : beta ^ (p + 1) * (ell ⬝ᵥ (Wℝ *ᵥ w)) = 0 := by
        have hell_Mp1 : ell ᵥ* Mp1 = (beta ^ (p + 1)) • ell := by
          have hpow : Mp1 = Mℝ ^ (p + 1) := by
            simp only [Mp1, Mℝ]; rw [Matrix.map_pow]
          rw [hpow]
          have h := hell_aeval (X ^ (p + 1))
          simpa only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] using h
        calc beta ^ (p + 1) * (ell ⬝ᵥ (Wℝ *ᵥ w))
            = (beta ^ (p + 1) • ell) ⬝ᵥ (Wℝ *ᵥ w) := by rw [smul_dotProduct, smul_eq_mul]
          _ = (ell ᵥ* Mp1) ⬝ᵥ (Wℝ *ᵥ w) := by rw [hell_Mp1]
          _ = ell ⬝ᵥ (Mp1 *ᵥ (Wℝ *ᵥ w)) := (Matrix.dotProduct_mulVec ell Mp1 _).symm
          _ = ell ⬝ᵥ (((Dsp.N : ℝ) • Pℝ) *ᵥ w) := by rw [Matrix.mulVec_mulVec, hMW]
          _ = (Dsp.N : ℝ) * (ell ⬝ᵥ w) := by rw [Matrix.smul_mulVec, hPw, dotProduct_smul, smul_eq_mul]
          _ = 0 := by rw [hellw, mul_zero]
      exact (mul_eq_zero.mp h1).resolve_left (pow_pos hb (p + 1)).ne'
    funext i
    have hmulN : (Dsp.N : ℝ) * (Φ₀ *ᵥ w) i = 0 := by
      calc (Dsp.N : ℝ) * (Φ₀ *ᵥ w) i
          = (Φ₀ *ᵥ ((Dsp.N : ℝ) • (Pℝ *ᵥ w))) i := by
            rw [hPw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        _ = ((Φ₀ * Mp1) *ᵥ (Wℝ *ᵥ w)) i := by
            rw [← Matrix.smul_mulVec, ← hMW, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = c_row i * beta ^ (p + 1) * (ell ⬝ᵥ (Wℝ *ᵥ w)) := by
            let vW : Fin (p + 1) → ℝ := Wℝ *ᵥ w
            change ((Φ₀ * Mp1) *ᵥ vW) i = c_row i * beta ^ (p + 1) * (ell ⬝ᵥ vW)
            simp only [Matrix.mulVec, dotProduct, hc_row, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hell_W, mul_zero]
    exact (mul_eq_zero.mp hmulN).resolve_left hN_ne
  have hGv_ne : G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta) ≠ 0 := by
    intro h0
    have hdecomp : ∀ x : Fin (p + 1) → ℝ,
        ∃ w : Fin (p + 1) → ℝ, Pℝ *ᵥ w = w ∧ ell ⬝ᵥ w = 0 ∧
          x = w + ((ell ⬝ᵥ x) / (ell ⬝ᵥ v_beta)) • v_beta + (ψZℝ ⬝ᵥ x) • G₀ℝ := by
      intro x
      let α : ℝ := (ell ⬝ᵥ x) / (ell ⬝ᵥ v_beta)
      refine ⟨Pℝ *ᵥ x - α • v_beta, ?_, ?_, ?_⟩
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPv_beta]
        have hP2 : Pℝ * Pℝ = Pℝ := by
          refine Matrix.ext fun i j => ?_
          have h := congrArg (Int.cast (R := ℝ)) (congrFun (congrFun Dsp.idem i) j)
          simpa only [Pℝ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
            Int.cast_sum, Int.cast_mul] using h
        rw [Matrix.mulVec_mulVec, hP2]
      · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hell_P]
        dsimp only [α]; field_simp [hell_v_beta_ne]; ring
      · dsimp only [α]
        have h := hQℝ x
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
    have hskew_dot : ∀ x y : Fin (p + 1) → ℝ, x ⬝ᵥ (Φ₀ *ᵥ y) = -(y ⬝ᵥ (Φ₀ *ᵥ x)) := by
      intro x y
      have h : (Φ₀ *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (Φ₀ *ᵥ y)) := by
        calc (Φ₀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Φ₀ᵀ *ᵥ y) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = x ⬝ᵥ ((-Φ₀) *ᵥ y) := by rw [hΦ₀_skew]
          _ = -(x ⬝ᵥ (Φ₀ *ᵥ y)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
      rw [dotProduct_comm] at h; linarith
    have hself0 : ∀ x : Fin (p + 1) → ℝ, x ⬝ᵥ (Φ₀ *ᵥ x) = 0 := fun x => by
      have h := hskew_dot x x; linarith
    have hall0 : ∀ x y : Fin (p + 1) → ℝ, x ⬝ᵥ (Φ₀ *ᵥ y) = 0 := by
      intro x y
      obtain ⟨wx, hPwx, hlw, hx⟩ := hdecomp x
      obtain ⟨wy, hPwy, hlwy, hy⟩ := hdecomp y
      have hΦwx : Φ₀ *ᵥ wx = 0 := hΦ₀_kills_ker wx hPwx hlw
      have hΦwy : Φ₀ *ᵥ wy = 0 := hΦ₀_kills_ker wy hPwy hlwy
      have hvG0 : v_beta ⬝ᵥ (Φ₀ *ᵥ G₀ℝ) = 0 := by rw [hskew_dot, h0, neg_zero]
      have hwx_y : ∀ z, wx ⬝ᵥ (Φ₀ *ᵥ z) = 0 := fun z => by rw [hskew_dot, hΦwx, dotProduct_zero, neg_zero]
      rw [hx, hy]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hΦwy, zero_add, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hwx_y,
        hself0 v_beta, hself0 G₀ℝ, h0, hvG0, mul_zero, add_zero]
    obtain ⟨i₀, j₀, hΦij⟩ := hr₀_ne
    have h := hall0 (Pi.single i₀ 1) (Pi.single j₀ 1)
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul] at h
    exact hΦij h
  -- Evaluate `r * D.Φhat k l = ∑_{a < b} jacobiComp (projSubLau Dsp) a b k l * mu 1 (D.Φhat a b)` at order `r₀`!
  have hcomp_r0 : ∀ k l : Fin (p + 1),
      taylorCoeff ell 0 r * Φ₀ k l =
        beta ^ r₀ * ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp Mℝ a b k l * Φ₀ a b := by
    intro k l
    have hc := congrArg (taylorCoeff ell r₀) (hr_comp k l)
    have hLHS : taylorCoeff ell r₀ (r * D.Φhat k l) = taylorCoeff ell 0 r * Φ₀ k l := by
      rw [taylorCoeff_mul, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero]; rfl
      · intro s hs hs0
        have hslt : s < r₀ + 1 := Finset.mem_range.mp hs
        rw [hr₀_min (r₀ - s) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r₀)) h
    have hev0_hom : ∀ f : Lau (p + 1), taylorCoeff ell 0 f = evExp (0 : Fin (p + 1) → ℝ) f := fun f => by
      have h := evExp_zero_eq_taylorCoeff ell f; rw [zero_smul] at h; exact h.symm
    have hA0 : (projSubLau Dsp).map (evExp (0 : Fin (p + 1) → ℝ)) = Mℝ := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, ← hev0_hom, Mℝ, Int.coe_castRingHom]
      exact taylorCoeff_zero_projSubLau lengths hb Dsp i j
    have hRHS : taylorCoeff ell r₀ (∑ a : Fin (p + 1),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
            jacobiComp (projSubLau Dsp) a b k l * mu sigma 1 (D.Φhat a b)) =
        beta ^ r₀ * ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp Mℝ a b k l * Φ₀ a b := by
      rw [taylorCoeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [taylorCoeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [taylorCoeff_mul, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, taylorCoeff_mu_one lengths, hev0_hom, map_jacobiComp, hA0]
        simp only [Φ₀, Matrix.of_apply]; ring
      · intro s hs hs0
        have hslt : s < r₀ + 1 := Finset.mem_range.mp hs
        rw [taylorCoeff_mu_one lengths, hr₀_min (r₀ - s) (by omega), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r₀)) h
    rw [hLHS, hRHS] at hc
    exact hc
  -- Polynomial Jacobi trick on `M_X := X • 1 - Mℝ.map C` over `ℝ[X]`!
  let M_X : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ[X] :=
    (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ[X]) - Mℝ.map Polynomial.C
  have hdet_MX : M_X.det = X * qℝ := by
    have h1 : M_X = Mℝ.charmatrix := by
      refine Matrix.ext fun i j => ?_
      simp [M_X, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [h1]
    have hm := Matrix.charpoly_map sigma.mat (Int.castRingHom ℝ)
    rw [hpq, Polynomial.map_mul, Polynomial.map_X] at hm
    exact hm
  have hdet_MX_ne : M_X.det ≠ 0 := by rw [hdet_MX]; exact mul_ne_zero X_ne_zero hqℝ_ne
  let G₀X : Fin (p + 1) → ℝ[X] := fun a => C (G₀ℝ a)
  let vX : Fin (p + 1) → ℝ[X] := fun a => C (v_beta a)
  let Φ₀X : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ[X] := Φ₀.map C
  have hMX_G : M_X *ᵥ G₀X = (X : ℝ[X]) • G₀X := by
    dsimp only [M_X]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi := congrArg C (congrFun hMGℝ i)
    simp only [G₀X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_sum, map_mul, map_zero, Pi.zero_apply] at hi ⊢
    rw [hi, sub_zero]
  have hadj_G : M_X.adjugate *ᵥ G₀X = qℝ • G₀X := by
    have h1 : (X : ℝ[X]) • (M_X.adjugate *ᵥ G₀X) = ((X : ℝ[X]) * qℝ) • G₀X := by
      calc (X : ℝ[X]) • (M_X.adjugate *ᵥ G₀X) = M_X.adjugate *ᵥ ((X : ℝ[X]) • G₀X) := (Matrix.mulVec_smul _ _ _).symm
        _ = (M_X.adjugate * M_X) *ᵥ G₀X := by rw [← hMX_G, Matrix.mulVec_mulVec]
        _ = ((X : ℝ[X]) * qℝ) • G₀X := by rw [Matrix.adjugate_mul, hdet_MX, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at hi
    exact mul_left_cancel₀ X_ne_zero hi
  have hMX_v : M_X *ᵥ vX = ((X : ℝ[X]) - C beta) • vX := by
    dsimp only [M_X]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi := congrArg C (congrFun hv_eig i)
    simp only [vX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_sum, map_mul] at hi ⊢
    rw [hi]; ring
  have hadj_v : ((X : ℝ[X]) - C beta) • (M_X.adjugate *ᵥ vX) = ((X : ℝ[X]) * qℝ) • vX := by
    calc ((X : ℝ[X]) - C beta) • (M_X.adjugate *ᵥ vX)
        = M_X.adjugate *ᵥ (((X : ℝ[X]) - C beta) • vX) := (Matrix.mulVec_smul _ _ _).symm
      _ = (M_X.adjugate * M_X) *ᵥ vX := by rw [← hMX_v, Matrix.mulVec_mulVec]
      _ = ((X : ℝ[X]) * qℝ) • vX := by rw [Matrix.adjugate_mul, hdet_MX, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- Expand `(M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) k l = (X * qℝ) * ∑_{a < b} jacobiComp M_X a b k l * C (Φ₀ a b)`
  have hΦ₀X_skew : ∀ a b : Fin (p + 1), Φ₀X b a = -Φ₀X a b := fun a b => by
    have h := congrFun (congrFun hΦ₀_skew a) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Φ₀X, Matrix.map_apply, h, map_neg]
  have hΦ₀X_diag : ∀ a : Fin (p + 1), Φ₀X a a = 0 := fun a => by
    have h := hΦ₀X_skew a a
    have h2 : C (2 : ℝ) * Φ₀X a a = 0 := by
      have : C (2 : ℝ) * Φ₀X a a = Φ₀X a a + Φ₀X a a := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
      rw [this]; linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr (by norm_num))
  have hMX_jac_entry : ∀ k l : Fin (p + 1),
      (M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) k l =
        (X * qℝ) * ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp M_X a b k l * Φ₀X a b := by
    intro k l
    have hraw : (M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) k l =
        ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
          M_X.adjugate a k * Φ₀X a b * M_X.adjugate b l := by
      rw [← Matrix.adjugate_transpose]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hraw]
    let P : Fin (p + 1) × Fin (p + 1) → ℝ[X] := fun ab =>
      M_X.adjugate ab.1 k * Φ₀X ab.1 ab.2 * M_X.adjugate ab.2 l
    rw [(Fintype.sum_prod_type P).symm]
    let S_lt : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.1 < ab.2
    let S_gt : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.2 < ab.1
    let S_eq : Finset (Fin (p + 1) × Fin (p + 1)) := Finset.univ.filter fun ab => ab.1 = ab.2
    have hpart : (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))) = S_lt ∪ (S_gt ∪ S_eq) := by
      ext ⟨a, b⟩; simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · left; exact h
      · right; right; exact h
      · right; left; exact h
    have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and] at h1 h2
      rcases h2 with h2 | h2 <;> [exact lt_asymm h1 h2; exact h1.ne h2]
    have hdisj2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.ne h2.symm
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hsum_eq : ∑ ab ∈ S_eq, P ab = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ hab => by
      simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hab; subst hab
      simp [P, hΦ₀X_diag]
    have hsum_gt : ∑ ab ∈ S_gt, P ab =
        ∑ ab ∈ S_lt, -(M_X.adjugate ab.2 k * Φ₀X ab.1 ab.2 * M_X.adjugate ab.1 l) := by
      refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab; simpa [S_lt, S_gt] using hab
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ hab; exact ⟨(b, a), by simpa [S_lt, S_gt] using hab, rfl⟩
      · intro ⟨a, b⟩ _; simp only [P, hΦ₀X_skew b a]; ring
    rw [hsum_eq, add_zero, hsum_gt, ← Finset.sum_add_distrib]
    let emb : Fin (p + 1) → Fin (p + 1) ↪ Fin (p + 1) × Fin (p + 1) :=
      fun a => ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩
    have hS_lt_eq : S_lt = Finset.univ.biUnion fun a : Fin (p + 1) =>
        (Finset.univ.filter (fun b : Fin (p + 1) => a < b)).map (emb a) := by
      ext ⟨a, b⟩; simp [S_lt, emb]
    rw [hS_lt_eq, Finset.sum_biUnion, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hjac := jacobi_adjugate_two_by_two_eq M_X hdet_MX_ne a b k l
      rw [hdet_MX] at hjac
      simp only [emb, Function.Embedding.coeFn_mk, P]
      linear_combination Φ₀X a b * hjac
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  -- Contract with `(G₀X, vX)`, cancel `X * qℝ ≠ 0`, and evaluate at `X = 0`!
  have hpoly_bilin : ((X : ℝ[X]) - C beta) * (G₀X ⬝ᵥ ((M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) *ᵥ vX)) =
      ((X : ℝ[X]) * qℝ) * (qℝ * C (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta))) := by
    have h1 : ((X : ℝ[X]) - C beta) * (G₀X ⬝ᵥ ((M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) *ᵥ vX)) =
        (M_X.adjugate *ᵥ G₀X) ⬝ᵥ (Φ₀X *ᵥ (((X : ℝ[X]) - C beta) • (M_X.adjugate *ᵥ vX))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.adjugate_transpose, Matrix.vecMul_transpose]
    rw [h1, hadj_G, hadj_v, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have hCdot : G₀X ⬝ᵥ (Φ₀X *ᵥ vX) = C (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) := by
      simp only [G₀X, Φ₀X, vX, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rw [hCdot]; ring
  let S_X : ℝ[X] := ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
    G₀X k * (∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
      jacobiComp M_X a b k l * Φ₀X a b) * vX l
  have hdot_SX : G₀X ⬝ᵥ ((M_Xᵀ.adjugate * Φ₀X * M_X.adjugate) *ᵥ vX) = (X * qℝ) * S_X := by
    simp only [Matrix.mulVec, dotProduct, hMX_jac_entry, S_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hdot_SX] at hpoly_bilin
  have hpoly_cancel : ((X : ℝ[X]) - C beta) * S_X = qℝ * C (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) := by
    have h1 : ((X : ℝ[X]) * qℝ) * (((X : ℝ[X]) - C beta) * S_X) = ((X : ℝ[X]) * qℝ) * (qℝ * C (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta))) := by
      linear_combination hpoly_bilin
    exact mul_left_cancel₀ (mul_ne_zero X_ne_zero hqℝ_ne) h1
  -- Evaluate `hpoly_cancel` at `X = 0` via `Polynomial.evalRingHom 0`!
  have heval0 := congrArg (Polynomial.evalRingHom (0 : ℝ)) hpoly_cancel
  have hMX_eval0 : M_X.map (Polynomial.evalRingHom (0 : ℝ)) = -Mℝ := by
    refine Matrix.ext fun i j => ?_
    simp only [M_X, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.neg_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hSX_eval0 : Polynomial.evalRingHom (0 : ℝ) S_X =
      (-1 : ℝ) ^ (p - 1) * ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
        G₀ℝ k * (∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp Mℝ a b k l * Φ₀ a b) * v_beta l := by
    dsimp only [S_X]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, map_sum]
    have hinner : ∑ a : Fin (p + 1),
        (Polynomial.evalRingHom (0 : ℝ))
          (∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
            jacobiComp M_X a b k l * Φ₀X a b) =
        (-1 : ℝ) ^ (p - 1) * ∑ a : Fin (p + 1),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
            jacobiComp Mℝ a b k l * Φ₀ a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_jacobiComp, hMX_eval0, jacobiComp_neg, show p + 1 - 2 = p - 1 by omega]
      have hΦ0 : Polynomial.evalRingHom (0 : ℝ) (Φ₀X a b) = Φ₀ a b := by
        change Polynomial.eval (0 : ℝ) (C (Φ₀ a b)) = Φ₀ a b
        exact Polynomial.eval_C
      rw [hΦ0]; ring
    have hG0 : Polynomial.evalRingHom (0 : ℝ) (G₀X k) = G₀ℝ k := Polynomial.eval_C
    have hv0 : Polynomial.evalRingHom (0 : ℝ) (vX l) = v_beta l := Polynomial.eval_C
    rw [hinner, hG0, hv0]; ring
  have hcomp_dot : ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
      G₀ℝ k * (∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
        jacobiComp Mℝ a b k l * Φ₀ a b) * v_beta l =
      (taylorCoeff ell 0 r / beta ^ r₀) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) := by
    have hbr : beta ^ r₀ ≠ 0 := (pow_pos hb r₀).ne'
    have h1 : ∀ k l : Fin (p + 1),
        ∑ a : Fin (p + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 1) => a < b),
          jacobiComp Mℝ a b k l * Φ₀ a b = (taylorCoeff ell 0 r / beta ^ r₀) * Φ₀ k l := fun k l => by
      have hc := hcomp_r0 k l
      field_simp [hbr]; linarith
    simp_rw [h1]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hq0_eval : Polynomial.evalRingHom (0 : ℝ) qℝ = (q.coeff 0 : ℝ) := by
    simp [qℝ, ← Polynomial.coeff_zero_eq_eval_zero]
  simp only [map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at heval0
  change (-beta) * Polynomial.evalRingHom (0 : ℝ) S_X =
    Polynomial.evalRingHom (0 : ℝ) qℝ * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) at heval0
  rw [hSX_eval0, hcomp_dot, hq0_eval] at heval0
  have hsign_p : (-beta) * (-1 : ℝ) ^ (p - 1) = beta * (-1 : ℝ) ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hp1, pow_succ]
    ring
  have hpin_real : beta * (-1 : ℝ) ^ p * (taylorCoeff ell 0 r / beta ^ r₀) = (q.coeff 0 : ℝ) := by
    have hmul : (beta * (-1 : ℝ) ^ p * (taylorCoeff ell 0 r / beta ^ r₀)) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) =
        (q.coeff 0 : ℝ) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) := by
      calc (beta * (-1 : ℝ) ^ p * (taylorCoeff ell 0 r / beta ^ r₀)) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta))
          = (-beta) * ((-1 : ℝ) ^ (p - 1) * ((taylorCoeff ell 0 r / beta ^ r₀) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)))) := by
            rw [← hsign_p]; ring
        _ = (q.coeff 0 : ℝ) * (G₀ℝ ⬝ᵥ (Φ₀ *ᵥ v_beta)) := heval0
    exact mul_right_cancel₀ hGv_ne hmul
  -- Convert `taylorCoeff ell 0 r` to an integer `rZ` and apply `pisot_pow_irrational`!
  let rZ : ℤ := ∑ v ∈ r.coeff.support, r.coeff v
  have hr_int : taylorCoeff ell 0 r = (rZ : ℝ) := by
    rw [taylorCoeff_zero_idx]; unfold ev; simp [rZ]
  have hsign_sq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← mul_pow]; norm_num
  have hrel_int : beta * (rZ : ℝ) = beta ^ r₀ * ((-1 : ℝ) ^ p * (q.coeff 0 : ℝ)) := by
    have hbr : beta ^ r₀ ≠ 0 := (pow_pos hb r₀).ne'
    have h1 := congrArg (fun x => (-1 : ℝ) ^ p * beta ^ r₀ * x) hpin_real
    rw [hr_int] at h1
    have hL : (-1 : ℝ) ^ p * beta ^ r₀ * (beta * (-1 : ℝ) ^ p * ((rZ : ℝ) / beta ^ r₀)) =
        beta * (rZ : ℝ) := by
      field_simp [hbr]
      rw [sq, hsign_sq, one_mul]
    rw [hL] at h1
    linarith
  have hrZ_ne : rZ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hrel_int
    exact mul_ne_zero (pow_pos hb r₀).ne'
      (mul_ne_zero (pow_ne_zero p (by norm_num)) (Int.cast_ne_zero.mpr hq0)) hrel_int.symm
  have hirr := pisot_pow_irrational hqP hq0 (by omega : 2 ≤ q.natDegree)
  have hr0_eq1 : r₀ = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hr0_0 : r₀ = 0 := by omega
      rw [hr0_0, pow_zero, one_mul] at hrel_int
      have hrat : beta ^ 1 = ((((-1 : ℤ) ^ p * q.coeff 0 : ℤ) : ℚ) / (rZ : ℚ) : ℚ) := by
        rw [pow_one]
        have hrZ_R : (rZ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hrZ_ne
        push_cast
        rw [eq_div_iff hrZ_R]
        linarith
      exact hirr 1 le_rfl ((((-1 : ℤ) ^ p * q.coeff 0 : ℤ) : ℚ) / (rZ : ℚ)) hrat
    · have hm1 : 1 ≤ r₀ - 1 := by omega
      have hsplit : beta ^ r₀ = beta * beta ^ (r₀ - 1) := by
        conv_lhs => rw [show r₀ = (r₀ - 1) + 1 by omega, pow_succ']
      rw [hsplit, mul_assoc] at hrel_int
      have hcan : (rZ : ℝ) = beta ^ (r₀ - 1) * ((-1 : ℝ) ^ p * (q.coeff 0 : ℝ)) :=
        mul_left_cancel₀ hb.ne' hrel_int
      have hden_ne : ((-1 : ℝ) ^ p * (q.coeff 0 : ℝ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero p (by norm_num)) (Int.cast_ne_zero.mpr hq0)
      have hrat : beta ^ (r₀ - 1) = (((rZ : ℚ) / (((-1 : ℤ) ^ p * q.coeff 0 : ℤ) : ℚ) : ℚ) : ℝ) := by
        push_cast
        rw [eq_div_iff hden_ne]
        exact hcan.symm
      exact hirr (r₀ - 1) hm1 ((rZ : ℚ) / (((-1 : ℤ) ^ p * q.coeff 0 : ℤ) : ℚ)) hrat
  have hr_pin : taylorCoeff ell 0 r = (-1 : ℝ) ^ p * (q.coeff 0 : ℝ) := by
    rw [hr0_eq1, pow_one] at hrel_int
    rw [hr_int]
    exact mul_left_cancel₀ hb.ne' hrel_int
  refine ⟨r, fr, hr, hfac, hr_pin, fun i j => hr₀_min 0 (by omega) i j, ?_⟩
  simpa only [hr0_eq1] using hr₀_ne

end PisotSpec.SkewRigidity

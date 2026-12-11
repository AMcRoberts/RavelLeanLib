import Foundations.Substitutions.Dynamics.SadicCommonMatrixBlackBox
import Foundations.Substitutions.Geometry.OverlapCoincidence
import Foundations.Substitutions.Geometry.DegreeFormula

/-!
# Theorems A and B for S-adic Compatible Families

Formalization of Sections `sec:volume`, `sec:proofA`, and `sec:dynamics` from
`sadic_common_matrix_Rust_Claude.tex`:
- `sec:volume`: Multiplicity functions `hatN` and `tildeN`, `lem:mean`, `lem:Ageq1`,
  `lem:A1tiles`, `lem:monotone`.
- `sec:proofA`: `prop:growth` and `thm:A` (volume `A(σ) = 1`, height-`h` tiling of `H`,
  measure-disjoint set equation).
- `sec:dynamics`: `lem:prelimB`, representation map `φ`, `lem:phi`, `lem:injective`,
  `thm:B` (unique ergodicity, pure discrete spectrum, natural coding, bounded remainder sets).
-/

namespace PisotSpec.SadicCommonMatrix

open Matrix PisotSpec PisotSpec.Subst PisotSpec.OrderedResidueSupport
open MeasureTheory ENNReal
open scoped BigOperators ENNReal

noncomputable section

/-- Geometric and dynamical data for a compatible substitution family `F`,
collecting the Perron eigenvectors `u`, `v`, the contracting norm `normH` on `H`,
and the primitivity index `n₀`. All fields are standard properties of any
`CompatibleSubstFamily`. -/
structure SadicGeomContext (d : ℕ) [NeZero d] (F : CompatibleSubstFamily d) where
  u : Fin d → ℝ
  v : Fin d → ℝ
  hv_pos : ∀ i : Fin d, 0 < v i
  hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j
  hu_right : ∀ i : Fin d, (∑ j : Fin d, (F.mat i j : ℝ) * u j) = F.beta * u i
  hβ : 1 < F.beta
  huv : psiR v u ≠ 0
  normH : (Fin d → ℝ) → ℝ
  hnorm_cont : Continuous normH
  hnorm_zero : normH 0 = 0
  hnorm_nonneg : ∀ x, 0 ≤ normH x
  hnorm_neg : ∀ x, normH (-x) = normH x
  hnorm_eq_zero : ∀ x, normH x = 0 → x = 0
  hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x
  hnorm_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH x ≤ C₂ * ‖x‖
  hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y
  nu : ℝ
  c₁ : ℝ
  hnu0 : 0 ≤ nu
  hnu1 : nu < 1
  hc₁ : 0 ≤ c₁
  hcomm : ∀ x : Fin d → ℤ,
    proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j
  hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
    normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z
  hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
    t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
    normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁
  n₀ : ℕ
  hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k

namespace SadicGeomContext

variable {d : ℕ} [NeZero d] {F : CompatibleSubstFamily d} (ctx : SadicGeomContext d F)

lemma hβ_pos (ctx : SadicGeomContext d F) : 0 < F.beta :=
  lt_trans zero_lt_one ctx.hβ

lemma proj_mulVec (y : Fin d → ℝ) :
    proj ctx.u ctx.v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj ctx.u ctx.v y j := by
  have hpsi : psiR ctx.v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) =
      F.beta * psiR ctx.v y := by
    simp only [psiR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : Fin d, ctx.v i * ((F.mat i j : ℝ) * y j)
        = (∑ i : Fin d, ctx.v i * (F.mat i j : ℝ)) * y j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = F.beta * ctx.v j * y j := by rw [ctx.hv_left j]
      _ = F.beta * (ctx.v j * y j) := by ring
  ext i
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpsi]
  have hsum : ∑ j : Fin d, (F.mat i j : ℝ) * (y j - psiR ctx.v y / psiR ctx.v ctx.u * ctx.u j) =
      (∑ j : Fin d, (F.mat i j : ℝ) * y j) -
        (psiR ctx.v y / psiR ctx.v ctx.u) * (∑ j : Fin d, (F.mat i j : ℝ) * ctx.u j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, ctx.hu_right i]
  have hβ0 : F.beta ≠ 0 := ctx.hβ_pos.ne'
  field_simp

/-- Multiplicity `N̂_σ(y)` of `C_{ψ(y)}(σ)` at `π y` (`sec:volume`). -/
def hatN (σ : ℕ → F.ι) (y : Fin d → ℝ) : ℕ :=
  Set.ncard { p : (Fin d → ℤ) × Fin d |
    Gamma ctx.v (psiR ctx.v y) p.1 p.2 ∧
    proj ctx.u ctx.v y - proj ctx.u ctx.v (fun r => (p.1 r : ℝ)) ∈
      rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 }

/-- Window multiplicity `ñ_σ(y)`: number of window tiles at phase `π y` covering `ψ(y)` (`sec:volume`). -/
def tildeN (σ : ℕ → F.ι) (y : Fin d → ℝ) : ℕ :=
  Set.ncard { p : (Fin d → ℤ) × Fin d |
    windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) p.1 p.2 ∧
    psi ctx.v p.1 ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v p.1 + ctx.v p.2 }

/-- Normalized `(d-1)`-dimensional volume `Leb_H(S) / ‖v‖` of a subset `S ⊆ H`,
defined as the `ℝ^d`-Lebesgue measure of the unit-height prism
`{ w : 0 ≤ ψ(w) < 1 ∧ π(w) ∈ S }`. -/
def prismVol (S : Set (Fin d → ℝ)) : ℝ :=
  (volume { w : Fin d → ℝ | 0 ≤ psiR ctx.v w ∧ psiR ctx.v w < 1 ∧
    proj ctx.u ctx.v w ∈ S }).toReal

/-- Volume `A(σ) = ‖v‖⁻¹ ∑_i v_i Leb_H(R_σ(i))` (`sec:volume`). -/
def volumeA (σ : ℕ → F.ι) : ℝ :=
  ∑ i : Fin d, ctx.v i * ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i)

lemma subtile_bound (σ : ℕ → F.ι) (i : Fin d) {z : Fin d → ℝ}
    (hz : z ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i) :
    ctx.normH z ≤ ctx.c₁ / (1 - ctx.nu) :=
  rauzSubtile_subset_ball F σ ctx.u ctx.v ctx.normH ctx.hnorm_zero ctx.hnorm_add
    ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper i z hz

lemma hatN_set_finite (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    { p : (Fin d → ℤ) × Fin d |
      Gamma ctx.v (psiR ctx.v y) p.1 p.2 ∧
      proj ctx.u ctx.v y - proj ctx.u ctx.v (fun r => (p.1 r : ℝ)) ∈
        rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 }.Finite := by
  have hfin := gamma_local_finite ctx.u ctx.v ctx.huv ctx.normH ctx.hnorm_coercive
    (psiR ctx.v y) (proj ctx.u ctx.v y) (ctx.c₁ / (1 - ctx.nu))
  refine hfin.subset ?_
  rintro ⟨x, i⟩ ⟨hgam, hmem⟩
  refine ⟨hgam, ?_⟩
  have hneg : proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y =
      -(proj ctx.u ctx.v y - proj ctx.u ctx.v (fun r => (x r : ℝ))) := by abel
  rw [hneg, ctx.hnorm_neg]
  exact ctx.subtile_bound σ i hmem

lemma tildeN_set_finite (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    { p : (Fin d → ℤ) × Fin d |
      windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) p.1 p.2 ∧
      psi ctx.v p.1 ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v p.1 + ctx.v p.2 }.Finite := by
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  let vmax : ℝ := ∑ i : Fin d, ctx.v i
  let B := ctx.c₁ / (1 - ctx.nu)
  let Bz : ℝ := ‖proj ctx.u ctx.v y‖ + C * max 0 B +
    ((|psiR ctx.v y| + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖
  have hsub : { p : (Fin d → ℤ) × Fin d |
      windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) p.1 p.2 ∧
      psi ctx.v p.1 ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v p.1 + ctx.v p.2 } ⊆
      ({ x : Fin d → ℤ | ∀ k : Fin d, |(x k : ℝ)| ≤ Bz } ×ˢ (Set.univ : Set (Fin d))) := by
    rintro ⟨l, i⟩ ⟨hwin, hlo, hhi⟩
    refine ⟨fun k => ?_, Set.mem_univ i⟩
    have hsplit : (fun r => (l r : ℝ)) =
        (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y) +
          proj ctx.u ctx.v y + (psi ctx.v l / psiR ctx.v ctx.u) • ctx.u := by
      ext r
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hnorm_win : ctx.normH (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y) ≤ B :=
      ctx.subtile_bound σ i hwin
    have hnorm_proj : ‖proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y‖ ≤ C * max 0 B :=
      (hC _).trans (mul_le_mul_of_nonneg_left (hnorm_win.trans (le_max_right 0 B)) hC0)
    have hvi_le : ctx.v i ≤ vmax :=
      Finset.single_le_sum (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i)
    have hpsi_abs : |psi ctx.v l| ≤ |psiR ctx.v y| + vmax := by
      rw [abs_le]
      constructor
      · have := le_abs_self (psiR ctx.v y)
        have := neg_abs_le (psiR ctx.v y)
        linarith
      · have := le_abs_self (psiR ctx.v y)
        have : 0 ≤ vmax := Finset.sum_nonneg fun j _ => (ctx.hv_pos j).le
        linarith
    have hcoord : |(l k : ℝ)| ≤ ‖(fun r => (l r : ℝ))‖ := norm_le_pi_norm (fun r => (l r : ℝ)) k
    have htri : ‖(fun r => (l r : ℝ))‖ ≤ Bz := by
      rw [hsplit]
      have h1 := norm_add_le ((proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y) +
        proj ctx.u ctx.v y) ((psi ctx.v l / psiR ctx.v ctx.u) • ctx.u)
      have h2 := norm_add_le (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y)
        (proj ctx.u ctx.v y)
      rw [norm_smul, Real.norm_eq_abs, abs_div] at h1
      have hdiv : |psi ctx.v l| / |psiR ctx.v ctx.u| ≤ (|psiR ctx.v y| + vmax) / |psiR ctx.v ctx.u| :=
        div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)
      have hmul : (|psi ctx.v l| / |psiR ctx.v ctx.u|) * ‖ctx.u‖ ≤
          ((|psiR ctx.v y| + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      linarith
    exact hcoord.trans htri
  refine (Set.Finite.prod ?_ Set.finite_univ).subset hsub
  have hfin_coord : ∀ k : Fin d, { z : ℤ | |(z : ℝ)| ≤ Bz }.Finite := by
    intro k
    have : { z : ℤ | |(z : ℝ)| ≤ Bz } ⊆ (Finset.Icc (Int.floor (-Bz)) (Int.ceil Bz) : Set ℤ) := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_Icc]
      rw [Set.mem_ofPred_eq, abs_le] at hz
      exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
    exact (Finset.finite_toSet _).subset this
  exact Set.Finite.pi' fun k => hfin_coord k

/-- **Lemma `lem:Ageq1` (part 1)**: `N̂_σ(y) ≥ 1` everywhere. -/
theorem hatN_ge_one (σ : ℕ → F.ι) (y : Fin d → ℝ) : 1 ≤ ctx.hatN σ y := by
  have hz : psiR ctx.v (proj ctx.u ctx.v y) = 0 := psiR_proj ctx.u ctx.v y ctx.huv
  obtain ⟨x, i, hgam, hmem⟩ := rauzSubtile_covering F σ ctx.u ctx.v ctx.hv_pos ctx.hv_left
    ctx.hβ_pos ctx.huv ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_neg
    ctx.hnorm_coercive ctx.hnorm_upper ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁
    ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim (psiR ctx.v y) (proj ctx.u ctx.v y) hz
  exact Nat.succ_le_of_lt ((Set.ncard_pos (ctx.hatN_set_finite σ y)).mpr ⟨(x, i), hgam, hmem⟩)

lemma hatN_periodic (σ : ℕ → F.ι) (y : Fin d → ℝ) (m : Fin d → ℤ) :
    ctx.hatN σ (y + fun r => (m r : ℝ)) = ctx.hatN σ y := by
  unfold hatN
  have hpsi_y : psiR ctx.v (y + fun r => (m r : ℝ)) = psiR ctx.v y + psi ctx.v m := by
    simp only [psiR, psi, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hproj_y : proj ctx.u ctx.v (y + fun r => (m r : ℝ)) =
      proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ)) := proj_add ctx.u ctx.v y _
  refine Set.ncard_congr (fun p _ => (p.1 - m, p.2)) ?_ ?_ ?_
  · rintro ⟨x, i⟩ ⟨hgam, hmem⟩
    have hpsi_xm : psi ctx.v (x - m) = psi ctx.v x - psi ctx.v m := psi_sub ctx.v x m
    have hproj_xm : proj ctx.u ctx.v (fun r => ((x - m) r : ℝ)) =
        proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v (fun r => (m r : ℝ)) := by
      have : (fun r => ((x - m) r : ℝ)) = (fun r => (x r : ℝ)) - (fun r => (m r : ℝ)) := by
        ext r; simp
      have h := proj_add ctx.u ctx.v (fun r => ((x - m) r : ℝ)) (fun r => (m r : ℝ))
      have h2 : (fun r => ((x - m) r : ℝ)) + (fun r => (m r : ℝ)) = (fun r => (x r : ℝ)) := by
        ext r; simp
      rw [h2] at h; exact eq_sub_of_add_eq h.symm
    dsimp only [Gamma] at hgam ⊢
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hproj_y] at hmem
    rw [hproj_xm]
    have : proj ctx.u ctx.v y -
        (proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v (fun r => (m r : ℝ))) =
        proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ)) -
        proj ctx.u ctx.v (fun r => (x r : ℝ)) := by abel
    rw [this]; exact hmem
  · rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ _ _ h
    simp only [Prod.mk.injEq, sub_left_inj] at h
    ext <;> simp [h.1, h.2]
  · rintro ⟨x', i⟩ ⟨hgam, hmem⟩
    refine ⟨(x' + m, i), ⟨⟨?_, ?_⟩, ?_⟩, by ext <;> simp⟩
    · have hpsi_xm : psi ctx.v (x' + m) = psi ctx.v x' + psi ctx.v m := psi_add ctx.v x' m
      dsimp only [Gamma] at hgam ⊢; linarith [hgam.1]
    · have hpsi_xm : psi ctx.v (x' + m) = psi ctx.v x' + psi ctx.v m := psi_add ctx.v x' m
      dsimp only [Gamma] at hgam ⊢; linarith [hgam.2]
    · have hproj_xm : proj ctx.u ctx.v (fun r => ((x' + m) r : ℝ)) =
          proj ctx.u ctx.v (fun r => (x' r : ℝ)) + proj ctx.u ctx.v (fun r => (m r : ℝ)) := by
        have : (fun r => ((x' + m) r : ℝ)) = (fun r => (x' r : ℝ)) + (fun r => (m r : ℝ)) := by
          ext r; simp
        rw [this, proj_add]
      rw [hproj_y, hproj_xm]
      have : proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ)) -
          (proj ctx.u ctx.v (fun r => (x' r : ℝ)) + proj ctx.u ctx.v (fun r => (m r : ℝ))) =
          proj ctx.u ctx.v y - proj ctx.u ctx.v (fun r => (x' r : ℝ)) := by abel
      rw [this]; exact hmem

lemma tildeN_periodic (σ : ℕ → F.ι) (y : Fin d → ℝ) (m : Fin d → ℤ) :
    ctx.tildeN σ (y + fun r => (m r : ℝ)) = ctx.tildeN σ y := by
  unfold tildeN
  have hpsi_y : psiR ctx.v (y + fun r => (m r : ℝ)) = psiR ctx.v y + psi ctx.v m := by
    simp only [psiR, psi, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hproj_y : proj ctx.u ctx.v (y + fun r => (m r : ℝ)) =
      proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ)) := proj_add ctx.u ctx.v y _
  refine Set.ncard_congr (fun p _ => (p.1 - m, p.2)) ?_ ?_ ?_
  · rintro ⟨l, i⟩ ⟨hwin, hlo, hhi⟩
    have hpsi_lm : psi ctx.v (l - m) = psi ctx.v l - psi ctx.v m := psi_sub ctx.v l m
    have hproj_lm : proj ctx.u ctx.v (fun r => ((l - m) r : ℝ)) =
        proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v (fun r => (m r : ℝ)) := by
      have : (fun r => ((l - m) r : ℝ)) = (fun r => (l r : ℝ)) - (fun r => (m r : ℝ)) := by
        ext r; simp
      have h := proj_add ctx.u ctx.v (fun r => ((l - m) r : ℝ)) (fun r => (m r : ℝ))
      have h2 : (fun r => ((l - m) r : ℝ)) + (fun r => (m r : ℝ)) = (fun r => (l r : ℝ)) := by
        ext r; simp
      rw [h2] at h; exact eq_sub_of_add_eq h.symm
    dsimp only [windowSet] at hwin ⊢
    refine ⟨?_, by linarith, by linarith⟩
    rw [hproj_y] at hwin
    rw [hproj_lm]
    have : proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v (fun r => (m r : ℝ)) -
        proj ctx.u ctx.v y =
        proj ctx.u ctx.v (fun r => (l r : ℝ)) -
        (proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ))) := by abel
    rw [this]; exact hwin
  · rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ _ _ h
    simp only [Prod.mk.injEq, sub_left_inj] at h
    ext <;> simp [h.1, h.2]
  · rintro ⟨l', i⟩ ⟨hwin, hlo, hhi⟩
    refine ⟨(l' + m, i), ⟨?_, ?_, ?_⟩, by ext <;> simp⟩
    · dsimp only [windowSet] at hwin ⊢
      have hproj_lm : proj ctx.u ctx.v (fun r => ((l' + m) r : ℝ)) =
          proj ctx.u ctx.v (fun r => (l' r : ℝ)) + proj ctx.u ctx.v (fun r => (m r : ℝ)) := by
        have : (fun r => ((l' + m) r : ℝ)) = (fun r => (l' r : ℝ)) + (fun r => (m r : ℝ)) := by
          ext r; simp
        rw [this, proj_add]
      rw [hproj_y, hproj_lm]
      have : proj ctx.u ctx.v (fun r => (l' r : ℝ)) + proj ctx.u ctx.v (fun r => (m r : ℝ)) -
          (proj ctx.u ctx.v y + proj ctx.u ctx.v (fun r => (m r : ℝ))) =
          proj ctx.u ctx.v (fun r => (l' r : ℝ)) - proj ctx.u ctx.v y := by abel
      rw [this]; exact hwin
    · have hpsi_lm : psi ctx.v (l' + m) = psi ctx.v l' + psi ctx.v m := psi_add ctx.v l' m
      dsimp only at hlo ⊢; linarith
    · have hpsi_lm : psi ctx.v (l' + m) = psi ctx.v l' + psi ctx.v m := psi_add ctx.v l' m
      dsimp only at hhi ⊢; linarith

lemma psiR_continuous : Continuous (psiR ctx.v) := by
  unfold psiR
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_apply i)

lemma proj_continuous : Continuous (proj ctx.u ctx.v) := by
  unfold proj
  exact continuous_id.sub
    (((ctx.psiR_continuous).div_const (psiR ctx.v ctx.u)).smul continuous_const)

omit [NeZero d] in
private lemma ncard_prod_eq_tsum_ennreal {P : (Fin d → ℤ) → Fin d → Prop}
    (hfin : { p : (Fin d → ℤ) × Fin d | P p.1 p.2 }.Finite) :
    ({ p : (Fin d → ℤ) × Fin d | P p.1 p.2 }.ncard : ℝ≥0∞) =
      ∑' (x : Fin d → ℤ), ∑ i : Fin d, Set.indicator { p | P p.1 p.2 } (fun _ => (1 : ℝ≥0∞)) (x, i) := by
  classical
  let S₀ : Finset (Fin d → ℤ) := hfin.toFinset.image Prod.fst
  have hsupp : ∀ x : Fin d → ℤ, x ∉ S₀ →
      (∑ i : Fin d, Set.indicator { p | P p.1 p.2 } (fun _ => (1 : ℝ≥0∞)) (x, i)) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Set.indicator_of_notMem]
    intro hP
    apply hx
    rw [Finset.mem_image]
    exact ⟨(x, i), hfin.mem_toFinset.mpr hP, rfl⟩
  rw [tsum_eq_sum hsupp]
  have hsum_eq : (∑ x ∈ S₀, ∑ i : Fin d,
      Set.indicator { p | P p.1 p.2 } (fun _ => (1 : ℝ≥0∞)) (x, i)) =
      ((∑ x ∈ S₀, ∑ i : Fin d, if P x i then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hP : P x i <;> simp [Set.indicator, hP]
  rw [hsum_eq]
  congr 1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hbij : hfin.toFinset = (S₀ ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => P p.1 p.2) := by
    ext ⟨x, i⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, S₀, Finset.mem_image, Prod.exists]
    constructor
    · intro hP
      exact ⟨⟨x, i, hP, rfl⟩, hP⟩
    · rintro ⟨_, hP⟩; exact hP
  rw [hbij, Finset.card_filter, Finset.sum_product]

lemma hatN_ennreal_eq_tsum (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    (ctx.hatN σ y : ℝ≥0∞) =
      ∑' (x : Fin d → ℤ), ∑ i : Fin d,
        Set.indicator
          { y' : Fin d → ℝ | Gamma ctx.v (psiR ctx.v y') x i ∧
            proj ctx.u ctx.v y' - proj ctx.u ctx.v (fun r => (x r : ℝ)) ∈
              rauzSubtile F σ ctx.u ctx.v ctx.normH i }
          (fun _ => (1 : ℝ≥0∞)) y := by
  have h := ncard_prod_eq_tsum_ennreal
    (P := fun x i => Gamma ctx.v (psiR ctx.v y) x i ∧
      proj ctx.u ctx.v y - proj ctx.u ctx.v (fun r => (x r : ℝ)) ∈
        rauzSubtile F σ ctx.u ctx.v ctx.normH i)
    (ctx.hatN_set_finite σ y)
  simpa [hatN, Set.indicator] using h

lemma tildeN_ennreal_eq_tsum (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    (ctx.tildeN σ y : ℝ≥0∞) =
      ∑' (l : Fin d → ℤ), ∑ i : Fin d,
        Set.indicator
          { y' : Fin d → ℝ | windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y') l i ∧
            psi ctx.v l ≤ psiR ctx.v y' ∧ psiR ctx.v y' < psi ctx.v l + ctx.v i }
          (fun _ => (1 : ℝ≥0∞)) y := by
  have h := ncard_prod_eq_tsum_ennreal
    (P := fun l i => windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) l i ∧
      psi ctx.v l ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v l + ctx.v i)
    (ctx.tildeN_set_finite σ y)
  simpa [tildeN, Set.indicator] using h

lemma hatN_measurable (σ : ℕ → F.ι) : Measurable (ctx.hatN σ) := by
  have hm : Measurable (fun y => (ctx.hatN σ y : ℝ≥0∞)) := by
    have hfun : (fun y => (ctx.hatN σ y : ℝ≥0∞)) = fun y =>
        ∑' (x : Fin d → ℤ), ∑ i : Fin d,
          Set.indicator
            { y' : Fin d → ℝ | Gamma ctx.v (psiR ctx.v y') x i ∧
              proj ctx.u ctx.v y' - proj ctx.u ctx.v (fun r => (x r : ℝ)) ∈
                rauzSubtile F σ ctx.u ctx.v ctx.normH i }
            (fun _ => (1 : ℝ≥0∞)) y := by
      ext y; exact ctx.hatN_ennreal_eq_tsum σ y
    rw [hfun]
    refine Measurable.tsum fun x => ?_
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hclosed : IsClosed (rauzSubtile F σ ctx.u ctx.v ctx.normH i) :=
      rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
        ctx.hnorm_add i
    have hset : MeasurableSet { y' : Fin d → ℝ |
        Gamma ctx.v (psiR ctx.v y') x i ∧
        proj ctx.u ctx.v y' - proj ctx.u ctx.v (fun r => (x r : ℝ)) ∈
          rauzSubtile F σ ctx.u ctx.v ctx.normH i } := by
      refine MeasurableSet.inter ?_ ?_
      · exact MeasurableSet.inter
          (measurableSet_le ctx.psiR_continuous.measurable measurable_const)
          (measurableSet_lt measurable_const (ctx.psiR_continuous.measurable.add measurable_const))
      · exact hclosed.measurableSet.preimage (ctx.proj_continuous.measurable.sub measurable_const)
    exact measurable_const.indicator hset
  intro s _
  have hpre : ctx.hatN σ ⁻¹' s = (fun y => (ctx.hatN σ y : ℝ≥0∞)) ⁻¹' ((Nat.cast '' s)) := by
    ext y; simp [Set.mem_preimage, Set.mem_image, Nat.cast_inj]
  rw [hpre]
  exact hm ((Set.to_countable s).image Nat.cast).measurableSet

/-- Uniform upper bound `K` for `hatN` and `tildeN` (`lem:mean`). -/
def multiplicityBound : ℕ :=
  let C := ctx.hnorm_coercive.choose
  let vmax : ℝ := ∑ i : Fin d, ctx.v i
  let B := ctx.c₁ / (1 - ctx.nu)
  let B₀ : ℝ := (1 + (vmax / |psiR ctx.v ctx.u|) * ‖ctx.u‖) + C * max 0 B +
    ((vmax + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖
  (Finset.Icc (Int.floor (-B₀)) (Int.ceil B₀)).card ^ d * Fintype.card (Fin d)

private lemma unitCube_mem_bounds {y₀ : Fin d → ℝ} (hy₀ : ∀ r, 0 ≤ y₀ r ∧ y₀ r < 1) :
    ‖y₀‖ ≤ 1 ∧ |psiR ctx.v y₀| ≤ ∑ i : Fin d, ctx.v i ∧
      ‖proj ctx.u ctx.v y₀‖ ≤ 1 + ((∑ i : Fin d, ctx.v i) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ := by
  have hnorm_y₀ : ‖y₀‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (hy₀ r).1]
    exact (hy₀ r).2.le
  have hpsi_y₀ : |psiR ctx.v y₀| ≤ ∑ i : Fin d, ctx.v i := by
    unfold psiR
    calc |∑ i : Fin d, ctx.v i * y₀ i|
        ≤ ∑ i : Fin d, |ctx.v i * y₀ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, ctx.v i * |y₀ i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_pos (ctx.hv_pos i)]
      _ ≤ ∑ i : Fin d, ctx.v i * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (hy₀ i).1]; exact (hy₀ i).2.le) (ctx.hv_pos i).le
      _ = ∑ i : Fin d, ctx.v i := by simp
  have hproj_y₀ : ‖proj ctx.u ctx.v y₀‖ ≤
      1 + ((∑ i : Fin d, ctx.v i) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ := by
    unfold proj
    have h1 := norm_sub_le y₀ ((psiR ctx.v y₀ / psiR ctx.v ctx.u) • ctx.u)
    rw [norm_smul, Real.norm_eq_abs, abs_div] at h1
    have hdiv : |psiR ctx.v y₀| / |psiR ctx.v ctx.u| ≤ (∑ i : Fin d, ctx.v i) / |psiR ctx.v ctx.u| :=
      div_le_div_of_nonneg_right hpsi_y₀ (abs_nonneg _)
    have hmul : (|psiR ctx.v y₀| / |psiR ctx.v ctx.u|) * ‖ctx.u‖ ≤
        ((∑ i : Fin d, ctx.v i) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ :=
      mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    linarith
  exact ⟨hnorm_y₀, hpsi_y₀, hproj_y₀⟩

lemma hatN_le_bound (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    ctx.hatN σ y ≤ ctx.multiplicityBound := by
  let m : Fin d → ℤ := fun r => ⌊y r⌋
  let y₀ : Fin d → ℝ := y - fun r => (m r : ℝ)
  have hy_eq : y = y₀ + fun r => (m r : ℝ) := by ext r; simp [y₀]
  rw [hy_eq, ctx.hatN_periodic σ y₀ m]
  have hy₀ : ∀ r, 0 ≤ y₀ r ∧ y₀ r < 1 := fun r =>
    ⟨Int.fract_nonneg (y r), Int.fract_lt_one (y r)⟩
  obtain ⟨_, hpsi_y₀, hproj_y₀⟩ := ctx.unitCube_mem_bounds hy₀
  let C := ctx.hnorm_coercive.choose
  have hC0 : 0 ≤ C := ctx.hnorm_coercive.choose_spec.1
  have hC : ∀ x : Fin d → ℝ, ‖x‖ ≤ C * ctx.normH x := ctx.hnorm_coercive.choose_spec.2
  let vmax : ℝ := ∑ i : Fin d, ctx.v i
  let B := ctx.c₁ / (1 - ctx.nu)
  let B₀ : ℝ := (1 + (vmax / |psiR ctx.v ctx.u|) * ‖ctx.u‖) + C * max 0 B +
    ((vmax + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖
  let I : Finset ℤ := Finset.Icc (Int.floor (-B₀)) (Int.ceil B₀)
  have hsub : { p : (Fin d → ℤ) × Fin d |
      Gamma ctx.v (psiR ctx.v y₀) p.1 p.2 ∧
      proj ctx.u ctx.v y₀ - proj ctx.u ctx.v (fun r => (p.1 r : ℝ)) ∈
        rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 } ⊆
      ((Fintype.piFinset (fun _ : Fin d => I) ×ˢ (Finset.univ : Finset (Fin d))) :
        Finset ((Fin d → ℤ) × Fin d)) := by
    rintro ⟨x, i⟩ ⟨hgam, hmem⟩
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, Finset.mem_univ i⟩
    rw [Finset.mem_Icc]
    have hsplit : (fun r => (x r : ℝ)) =
        (proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀) +
          proj ctx.u ctx.v y₀ + (psi ctx.v x / psiR ctx.v ctx.u) • ctx.u := by
      ext r
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hneg : proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀ =
        -(proj ctx.u ctx.v y₀ - proj ctx.u ctx.v (fun r => (x r : ℝ))) := by abel
    have hnorm_mem : ctx.normH (proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀) ≤ B := by
      rw [hneg, ctx.hnorm_neg]
      exact ctx.subtile_bound σ i hmem
    have hnorm_proj : ‖proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀‖ ≤ C * max 0 B :=
      (hC _).trans (mul_le_mul_of_nonneg_left (hnorm_mem.trans (le_max_right 0 B)) hC0)
    have hvi_le : ctx.v i ≤ vmax :=
      Finset.single_le_sum (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i)
    have hpsi_abs : |psi ctx.v x| ≤ vmax + vmax := by
      rw [abs_le]
      have h1 := hgam.1
      have h2 := hgam.2
      have h3 := neg_abs_le (psiR ctx.v y₀)
      have h4 := le_abs_self (psiR ctx.v y₀)
      constructor <;> linarith
    have hcoord : |(x k : ℝ)| ≤ ‖(fun r => (x r : ℝ))‖ := norm_le_pi_norm (fun r => (x r : ℝ)) k
    have htri : ‖(fun r => (x r : ℝ))‖ ≤ B₀ := by
      rw [hsplit]
      have h1 := norm_add_le ((proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀) +
        proj ctx.u ctx.v y₀) ((psi ctx.v x / psiR ctx.v ctx.u) • ctx.u)
      have h2 := norm_add_le (proj ctx.u ctx.v (fun r => (x r : ℝ)) - proj ctx.u ctx.v y₀)
        (proj ctx.u ctx.v y₀)
      rw [norm_smul, Real.norm_eq_abs, abs_div] at h1
      have hdiv : |psi ctx.v x| / |psiR ctx.v ctx.u| ≤ (vmax + vmax) / |psiR ctx.v ctx.u| :=
        div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)
      have hmul : (|psi ctx.v x| / |psiR ctx.v ctx.u|) * ‖ctx.u‖ ≤
          ((vmax + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      linarith
    have habs : |(x k : ℝ)| ≤ B₀ := hcoord.trans htri
    rw [abs_le] at habs
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  calc ctx.hatN σ y₀
      ≤ (Fintype.piFinset (fun _ : Fin d => I) ×ˢ (Finset.univ : Finset (Fin d))).card :=
        (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ = ctx.multiplicityBound := by
        simp [multiplicityBound, Finset.card_product, Fintype.card_piFinset, I, B₀, vmax, B, C]

lemma tildeN_le_bound (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    ctx.tildeN σ y ≤ ctx.multiplicityBound := by
  let m : Fin d → ℤ := fun r => ⌊y r⌋
  let y₀ : Fin d → ℝ := y - fun r => (m r : ℝ)
  have hy_eq : y = y₀ + fun r => (m r : ℝ) := by ext r; simp [y₀]
  rw [hy_eq, ctx.tildeN_periodic σ y₀ m]
  have hy₀ : ∀ r, 0 ≤ y₀ r ∧ y₀ r < 1 := fun r =>
    ⟨Int.fract_nonneg (y r), Int.fract_lt_one (y r)⟩
  obtain ⟨_, hpsi_y₀, hproj_y₀⟩ := ctx.unitCube_mem_bounds hy₀
  let C := ctx.hnorm_coercive.choose
  have hC0 : 0 ≤ C := ctx.hnorm_coercive.choose_spec.1
  have hC : ∀ x : Fin d → ℝ, ‖x‖ ≤ C * ctx.normH x := ctx.hnorm_coercive.choose_spec.2
  let vmax : ℝ := ∑ i : Fin d, ctx.v i
  let B := ctx.c₁ / (1 - ctx.nu)
  let B₀ : ℝ := (1 + (vmax / |psiR ctx.v ctx.u|) * ‖ctx.u‖) + C * max 0 B +
    ((vmax + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖
  let I : Finset ℤ := Finset.Icc (Int.floor (-B₀)) (Int.ceil B₀)
  have hsub : { p : (Fin d → ℤ) × Fin d |
      windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y₀) p.1 p.2 ∧
      psi ctx.v p.1 ≤ psiR ctx.v y₀ ∧ psiR ctx.v y₀ < psi ctx.v p.1 + ctx.v p.2 } ⊆
      ((Fintype.piFinset (fun _ : Fin d => I) ×ˢ (Finset.univ : Finset (Fin d))) :
        Finset ((Fin d → ℤ) × Fin d)) := by
    rintro ⟨l, i⟩ ⟨hwin, hlo, hhi⟩
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, Finset.mem_univ i⟩
    rw [Finset.mem_Icc]
    have hsplit : (fun r => (l r : ℝ)) =
        (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y₀) +
          proj ctx.u ctx.v y₀ + (psi ctx.v l / psiR ctx.v ctx.u) • ctx.u := by
      ext r
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hnorm_mem : ctx.normH (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y₀) ≤ B :=
      ctx.subtile_bound σ i hwin
    have hnorm_proj : ‖proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y₀‖ ≤ C * max 0 B :=
      (hC _).trans (mul_le_mul_of_nonneg_left (hnorm_mem.trans (le_max_right 0 B)) hC0)
    have hvi_le : ctx.v i ≤ vmax :=
      Finset.single_le_sum (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i)
    have hpsi_abs : |psi ctx.v l| ≤ vmax + vmax := by
      rw [abs_le]
      have h3 := neg_abs_le (psiR ctx.v y₀)
      have h4 := le_abs_self (psiR ctx.v y₀)
      constructor <;> linarith
    have hcoord : |(l k : ℝ)| ≤ ‖(fun r => (l r : ℝ))‖ := norm_le_pi_norm (fun r => (l r : ℝ)) k
    have htri : ‖(fun r => (l r : ℝ))‖ ≤ B₀ := by
      rw [hsplit]
      have h1 := norm_add_le ((proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y₀) +
        proj ctx.u ctx.v y₀) ((psi ctx.v l / psiR ctx.v ctx.u) • ctx.u)
      have h2 := norm_add_le (proj ctx.u ctx.v (fun r => (l r : ℝ)) - proj ctx.u ctx.v y₀)
        (proj ctx.u ctx.v y₀)
      rw [norm_smul, Real.norm_eq_abs, abs_div] at h1
      have hdiv : |psi ctx.v l| / |psiR ctx.v ctx.u| ≤ (vmax + vmax) / |psiR ctx.v ctx.u| :=
        div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)
      have hmul : (|psi ctx.v l| / |psiR ctx.v ctx.u|) * ‖ctx.u‖ ≤
          ((vmax + vmax) / |psiR ctx.v ctx.u|) * ‖ctx.u‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      linarith
    have habs : |(l k : ℝ)| ≤ B₀ := hcoord.trans htri
    rw [abs_le] at habs
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  calc ctx.tildeN σ y₀
      ≤ (Fintype.piFinset (fun _ : Fin d => I) ×ˢ (Finset.univ : Finset (Fin d))).card :=
        (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ = ctx.multiplicityBound := by
        simp [multiplicityBound, Finset.card_product, Fintype.card_piFinset, I, B₀, vmax, B, C]

lemma tildeN_measurable (σ : ℕ → F.ι) : Measurable (ctx.tildeN σ) := by
  have hm : Measurable (fun y => (ctx.tildeN σ y : ℝ≥0∞)) := by
    have hfun : (fun y => (ctx.tildeN σ y : ℝ≥0∞)) = fun y =>
        ∑' (l : Fin d → ℤ), ∑ i : Fin d,
          Set.indicator
            { y' : Fin d → ℝ | windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y') l i ∧
              psi ctx.v l ≤ psiR ctx.v y' ∧ psiR ctx.v y' < psi ctx.v l + ctx.v i }
            (fun _ => (1 : ℝ≥0∞)) y := by
      ext y; exact ctx.tildeN_ennreal_eq_tsum σ y
    rw [hfun]
    refine Measurable.tsum fun l => ?_
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hclosed : IsClosed (rauzSubtile F σ ctx.u ctx.v ctx.normH i) :=
      rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
        ctx.hnorm_add i
    have hset : MeasurableSet { y' : Fin d → ℝ |
        windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y') l i ∧
        psi ctx.v l ≤ psiR ctx.v y' ∧ psiR ctx.v y' < psi ctx.v l + ctx.v i } := by
      refine MeasurableSet.inter ?_ ?_
      · exact hclosed.measurableSet.preimage
          (measurable_const.sub ctx.proj_continuous.measurable)
      · exact MeasurableSet.inter
          (measurableSet_le measurable_const ctx.psiR_continuous.measurable)
          (measurableSet_lt ctx.psiR_continuous.measurable measurable_const)
    exact measurable_const.indicator hset
  intro s _
  have hpre : ctx.tildeN σ ⁻¹' s = (fun y => (ctx.tildeN σ y : ℝ≥0∞)) ⁻¹' ((Nat.cast '' s)) := by
    ext y; simp [Set.mem_preimage, Set.mem_image, Nat.cast_inj]
  rw [hpre]
  exact hm ((Set.to_countable s).image Nat.cast).measurableSet

omit [NeZero d] in
private lemma det_one_add_mul (a b : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of (fun i j => a i * b j)).det =
      1 + ∑ i : Fin d, a i * b i := by
  let x : Fin d → (Fin d → ℝ) := fun i => Pi.single i 1
  let y : Fin d → (Fin d → ℝ) := fun i => a i • b
  have hmat : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of (fun i j => a i * b j) =
      Matrix.of (y + x) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [x, y, add_comm]
    · simp [x, y, hij, Ne.symm hij]
  rw [hmat]
  change (Matrix.detRowAlternating : AlternatingMap ℝ (Fin d → ℝ) ℝ (Fin d)).toMultilinearMap (y + x) = _
  rw [(Matrix.detRowAlternating : AlternatingMap ℝ (Fin d → ℝ) ℝ (Fin d)).toMultilinearMap.map_add_univ y x]
  have hx1 : Matrix.of x = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext r c; simp [x, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hx_det : Matrix.detRowAlternating x = 1 := by
    change (Matrix.of x).det = 1
    rw [hx1, Matrix.det_one]
  have h0 : ∀ s : Finset (Fin d), s ≠ ∅ → (∀ k : Fin d, s ≠ {k}) →
      Matrix.detRowAlternating (s.piecewise y x) = 0 := by
    intro s hs0 hs1
    have hcard : 1 < s.card := by
      have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      by_contra hle
      have h1 : s.card = 1 := by omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      exact hs1 k hk
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hcard
    let f : Fin d → (Fin d → ℝ) := Function.update (Function.update (s.piecewise y x) k₁ b) k₂ b
    have hf : Matrix.detRowAlternating f = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq f (by simp [f, hne]) hne
    have hp1 : s.piecewise y x k₁ = a k₁ • b := by simp [Finset.piecewise, hk₁, y]
    have hp2 : s.piecewise y x k₂ = a k₂ • b := by simp [Finset.piecewise, hk₂, y]
    have hupd : s.piecewise y x = Function.update (Function.update f k₁ (a k₁ • b)) k₂ (a k₂ • b) := by
      ext i j
      by_cases hi2 : i = k₂
      · subst hi2; simp [hp2]
      · by_cases hi1 : i = k₁
        · subst hi1; simp [Function.update_of_ne hi2, hp1]
        · simp [f, Function.update_of_ne hi2, Function.update_of_ne hi1]
    have hf' : Function.update (Function.update f k₂ b) k₁ b = f := by
      ext i j
      by_cases hi1 : i = k₁
      · subst hi1; simp [f, hne]
      · by_cases hi2 : i = k₂
        · subst hi2; simp [f, hne.symm]
        · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
    calc Matrix.detRowAlternating (s.piecewise y x)
        = Matrix.detRowAlternating (Function.update (Function.update f k₁ (a k₁ • b)) k₂ (a k₂ • b)) := by
          rw [hupd]
      _ = a k₂ • Matrix.detRowAlternating (Function.update (Function.update f k₁ (a k₁ • b)) k₂ b) :=
          Matrix.detRowAlternating.map_update_smul _ _ _ _
      _ = a k₂ • Matrix.detRowAlternating (Function.update (Function.update f k₂ b) k₁ (a k₁ • b)) := by
          rw [Function.update_comm hne]
      _ = a k₂ • (a k₁ • Matrix.detRowAlternating (Function.update (Function.update f k₂ b) k₁ b)) := by
          rw [Matrix.detRowAlternating.map_update_smul]
      _ = 0 := by rw [hf', hf, smul_zero, smul_zero]
  have hsing : ∀ k : Fin d,
      Matrix.detRowAlternating (({k} : Finset (Fin d)).piecewise y x) = a k * b k := by
    intro k
    have hupd : ({k} : Finset (Fin d)).piecewise y x = Function.update x k (a k • b) := by
      ext i j
      by_cases hi : i = k
      · subst hi; simp [y]
      · simp [Finset.piecewise, hi]
    rw [hupd, Matrix.detRowAlternating.map_update_smul]
    have hxk : Function.update x k b =
        Function.update x k (∑ j : Fin d, b j • x j) := by
      congr 1; ext j
      simp [x, Finset.sum_apply, Pi.single_apply]
    rw [hxk, Matrix.detRowAlternating.map_update_sum]
    have hterm : ∀ j : Fin d, b j • Matrix.detRowAlternating (Function.update x k (x j)) =
        if j = k then b k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_eq_self, hx_det, smul_eq_mul, mul_one, if_pos rfl]
      · have h0' : Matrix.detRowAlternating (Function.update x k (x j)) = 0 :=
          Matrix.detRowAlternating.map_eq_zero_of_eq _
            (by rw [Function.update_self, Function.update_of_ne hjk]) (Ne.symm hjk)
        rw [h0', smul_zero, if_neg hjk]
    simp_rw [Matrix.detRowAlternating.map_update_smul]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq', if_pos (Finset.mem_univ k),
      smul_eq_mul]
  have hempty : Matrix.detRowAlternating ((∅ : Finset (Fin d)).piecewise y x) = 1 := by
    have hp : (∅ : Finset (Fin d)).piecewise y x = x := by ext i j; simp
    rw [hp, hx_det]
  let S₀ : Finset (Finset (Fin d)) := {∅} ∪ Finset.univ.image (fun k : Fin d => ({k} : Finset (Fin d)))
  rw [← Finset.sum_subset (Finset.subset_univ S₀)]
  · rw [Finset.sum_union, Finset.sum_singleton]
    · change Matrix.detRowAlternating ((∅ : Finset (Fin d)).piecewise y x) +
          ∑ s ∈ Finset.univ.image (fun k : Fin d => ({k} : Finset (Fin d))),
            Matrix.detRowAlternating (s.piecewise y x) = 1 + ∑ i : Fin d, a i * b i
      rw [hempty, Finset.sum_image]
      · simp_rw [hsing]
      · intro a _ b _ hab; exact Finset.singleton_injective hab
    · simp only [Finset.disjoint_singleton_left, Finset.mem_image, Finset.mem_univ, true_and,
        not_exists]
      intro k hk; exact Finset.singleton_ne_empty k hk
  · intro s _ hs
    apply h0 s
    · intro h; apply hs; simp [S₀, h]
    · intro k hk; apply hs; simp [S₀, hk]

/-! ### Prisms over subsets of `H` (`lem:Xi`(d)) -/

/-- `ū = u / ψ(u)`, so that `π ū = 0` and `ψ(ū) = 1`. -/
def ubar : Fin d → ℝ := (psiR ctx.v ctx.u)⁻¹ • ctx.u

omit [NeZero d] in
lemma psiR_add' (w x y : Fin d → ℝ) : psiR w (x + y) = psiR w x + psiR w y := by
  simp only [psiR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma psiR_ubar : psiR ctx.v ctx.ubar = 1 := by
  simp only [ubar, psiR_smul]; exact inv_mul_cancel₀ ctx.huv

lemma proj_smul_ubar (t : ℝ) : proj ctx.u ctx.v (t • ctx.ubar) = 0 := by
  have hu := ctx.huv
  ext r
  simp only [proj, ubar, psiR_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

lemma proj_add_smul_ubar (y : Fin d → ℝ) (t : ℝ) :
    proj ctx.u ctx.v (y + t • ctx.ubar) = proj ctx.u ctx.v y := by
  rw [proj_add, ctx.proj_smul_ubar, add_zero]

lemma psiR_add_smul_ubar (y : Fin d → ℝ) (t : ℝ) :
    psiR ctx.v (y + t • ctx.ubar) = psiR ctx.v y + t := by
  rw [psiR_add', psiR_smul, ctx.psiR_ubar, mul_one]

/-- The prism `{w : a ≤ ψ(w) < b, π w ∈ E}`. -/
def slab (E : Set (Fin d → ℝ)) (a b : ℝ) : Set (Fin d → ℝ) :=
  { w | a ≤ psiR ctx.v w ∧ psiR ctx.v w < b ∧ proj ctx.u ctx.v w ∈ E }

lemma prismVol_eq (S : Set (Fin d → ℝ)) : ctx.prismVol S = (volume (ctx.slab S 0 1)).toReal := rfl

lemma slab_measurable {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (a b : ℝ) :
    MeasurableSet (ctx.slab E a b) := by
  show MeasurableSet ({w | a ≤ psiR ctx.v w} ∩ ({w | psiR ctx.v w < b} ∩ proj ctx.u ctx.v ⁻¹' E))
  exact (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
    ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
      (hE.preimage ctx.proj_continuous.measurable))

/-- Moving along `ū` shifts the position and keeps the phase. -/
lemma slab_translate (E : Set (Fin d → ℝ)) (a b t : ℝ) :
    volume (ctx.slab E (a + t) (b + t)) = volume (ctx.slab E a b) := by
  have h : ctx.slab E a b = (fun y => y + t • ctx.ubar) ⁻¹' ctx.slab E (a + t) (b + t) := by
    ext y
    simp only [slab, Set.mem_ofPred_eq, Set.mem_preimage, ctx.psiR_add_smul_ubar,
      ctx.proj_add_smul_ubar]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  rw [h, measure_preimage_add_right]

/-- The shear `y ↦ y + (c - 1) ψ(y) ū`, scaling the position by `c` and keeping the phase. -/
def scaleMat (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.of (fun i j => ((c - 1) * ctx.ubar i) * ctx.v j)

lemma scaleMat_det (c : ℝ) : (ctx.scaleMat c).det = c := by
  rw [scaleMat, det_one_add_mul]
  have h : ∑ i : Fin d, (c - 1) * ctx.ubar i * ctx.v i = (c - 1) * psiR ctx.v ctx.ubar := by
    simp only [psiR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, ctx.psiR_ubar]; ring

lemma scaleMat_mulVec (c : ℝ) (y : Fin d → ℝ) :
    ctx.scaleMat c *ᵥ y = y + ((c - 1) * psiR ctx.v y) • ctx.ubar := by
  rw [scaleMat, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, psiR,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma slab_scale (E : Set (Fin d → ℝ)) {c : ℝ} (hc : 0 < c) :
    volume (ctx.slab E 0 c) = ENNReal.ofReal c * volume (ctx.slab E 0 1) := by
  have himg : ctx.slab E 0 c = (Matrix.toLin' (ctx.scaleMat c)) '' ctx.slab E 0 1 := by
    ext z
    simp only [slab, Set.mem_ofPred_eq, Set.mem_image, Matrix.toLin'_apply, ctx.scaleMat_mulVec]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨z + ((1 / c - 1) * psiR ctx.v z) • ctx.ubar, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [ctx.psiR_add_smul_ubar]
        have : psiR ctx.v z + (1 / c - 1) * psiR ctx.v z = psiR ctx.v z / c := by field_simp; ring
        rw [this]; positivity
      · rw [ctx.psiR_add_smul_ubar]
        have : psiR ctx.v z + (1 / c - 1) * psiR ctx.v z = psiR ctx.v z / c := by field_simp; ring
        rw [this, div_lt_one hc]; exact h2
      · rw [ctx.proj_add_smul_ubar]; exact h3
      · rw [ctx.psiR_add_smul_ubar, add_assoc, ← add_smul]
        have : (1 / c - 1) * psiR ctx.v z +
            (c - 1) * (psiR ctx.v z + (1 / c - 1) * psiR ctx.v z) = 0 := by field_simp; ring
        rw [this, zero_smul, add_zero]
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      rw [ctx.psiR_add_smul_ubar, ctx.proj_add_smul_ubar]
      refine ⟨by nlinarith, by nlinarith, h3⟩
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin', ctx.scaleMat_det,
    abs_of_pos hc]

/-- **Prism formula** (`eq:prism`, normalized): `vol{a ≤ ψ < b, π ∈ E} = (b - a)₊ · vol{0 ≤ ψ < 1, π ∈ E}`. -/
lemma slab_volume (E : Set (Fin d → ℝ)) (a b : ℝ) :
    volume (ctx.slab E a b) = ENNReal.ofReal (b - a) * volume (ctx.slab E 0 1) := by
  rcases lt_or_ge a b with hab | hab
  · have h := ctx.slab_translate E 0 (b - a) a
    rw [zero_add, sub_add_cancel] at h
    rw [h, ctx.slab_scale E (sub_pos.mpr hab)]
  · have hempty : ctx.slab E a b = ∅ := by
      ext w; simp only [slab, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hempty, measure_empty, ENNReal.ofReal_of_nonpos (by linarith), zero_mul]

/-- The level sets `{ψ = c, π ∈ E}` are null when the unit prism has finite volume. -/
lemma level_null {E : Set (Fin d → ℝ)} (hfin : volume (ctx.slab E 0 1) ≠ ⊤) (c : ℝ) :
    volume { w : Fin d → ℝ | psiR ctx.v w = c ∧ proj ctx.u ctx.v w ∈ E } = 0 := by
  set V := volume (ctx.slab E 0 1)
  set X := volume { w : Fin d → ℝ | psiR ctx.v w = c ∧ proj ctx.u ctx.v w ∈ E }
  have hle : ∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal ε * V := fun ε hε => by
    rw [show ENNReal.ofReal ε = ENNReal.ofReal ((c + ε) - c) by ring_nf, ← ctx.slab_volume E c (c + ε)]
    refine measure_mono fun w hw => ?_
    obtain ⟨h1, h2⟩ := hw
    exact ⟨h1.ge, by rw [h1]; linarith, h2⟩
  have hXfin : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hle 1 one_pos)
  have hreal : ∀ ε : ℝ, 0 < ε → X.toReal ≤ ε * V.toReal := fun ε hε => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hle ε hε)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at this
  have hX0 : X.toReal ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    have h := hreal (X.toReal / (2 * (V.toReal + 1))) (by positivity)
    have : X.toReal / (2 * (V.toReal + 1)) * V.toReal < X.toReal := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := (ENNReal.toReal_eq_zero_iff X).mp (le_antisymm hX0 ENNReal.toReal_nonneg)
  exact this.resolve_right hXfin

/-- The half-open prism `{-a < ψ ≤ 0, π ∈ E}` used by the face indicators (`lem:mean`). -/
def negSlab (E : Set (Fin d → ℝ)) (a : ℝ) : Set (Fin d → ℝ) :=
  { w | -a < psiR ctx.v w ∧ psiR ctx.v w ≤ 0 ∧ proj ctx.u ctx.v w ∈ E }

lemma negSlab_measurable {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (a : ℝ) :
    MeasurableSet (ctx.negSlab E a) := by
  show MeasurableSet ({w | -a < psiR ctx.v w} ∩ ({w | psiR ctx.v w ≤ 0} ∩ proj ctx.u ctx.v ⁻¹' E))
  exact (measurableSet_lt measurable_const ctx.psiR_continuous.measurable).inter
    ((measurableSet_le ctx.psiR_continuous.measurable measurable_const).inter
      (hE.preimage ctx.proj_continuous.measurable))

lemma negSlab_volume {E : Set (Fin d → ℝ)} (hfin : volume (ctx.slab E 0 1) ≠ ⊤) (a : ℝ) :
    volume (ctx.negSlab E a) = ENNReal.ofReal a * volume (ctx.slab E 0 1) := by
  have hae : ctx.negSlab E a =ᵐ[volume] ctx.slab E (-a) 0 := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hfin 0)
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm h2 ?_, h3⟩
      by_contra hlt; push_neg at hlt
      exact h4 ⟨h1.le, hlt, h3⟩
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hfin (-a))
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm ?_ h1, h3⟩
      by_contra hlt; push_neg at hlt
      exact h4 ⟨hlt, h2.le, h3⟩
  rw [measure_congr hae, ctx.slab_volume, sub_neg_eq_add, zero_add]

/-- The unit prism over a subtile is bounded, hence of finite volume. -/
lemma slab_subtile_finite (σ : ℕ → F.ι) (i : Fin d) :
    volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1) ≠ ⊤ := by
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  refine (Bornology.IsBounded.measure_lt_top ?_).ne
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C * (ctx.c₁ / (1 - ctx.nu)) + ‖ctx.ubar‖, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdec : w = proj ctx.u ctx.v w + psiR ctx.v w • ctx.ubar := by
    ext r
    simp only [proj, ubar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := ctx.huv
    field_simp
    ring
  have hp : ‖proj ctx.u ctx.v w‖ ≤ C * (ctx.c₁ / (1 - ctx.nu)) :=
    (hC _).trans (mul_le_mul_of_nonneg_left (ctx.subtile_bound σ i h3) hC0)
  have hs : ‖psiR ctx.v w • ctx.ubar‖ ≤ ‖ctx.ubar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
    exact mul_le_of_le_one_left (norm_nonneg _) h2.le
  rw [hdec]
  exact (norm_add_le _ _).trans (add_le_add hp hs)

/-! ### The integral identities of `lem:mean` -/

/-- The fundamental domain `[0,1)^d` of `ℤ^d`. -/
def unitCube : Set (Fin d → ℝ) := { y | ∀ r, 0 ≤ y r ∧ y r < 1 }

omit [NeZero d] in
lemma unitCube_measurable : MeasurableSet (unitCube (d := d)) := by
  have : unitCube (d := d) = Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) := by
    ext y; simp [unitCube, Set.mem_pi]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Integer vectors as real vectors. -/
def zR (x : Fin d → ℤ) : Fin d → ℝ := fun r => (x r : ℝ)

omit [NeZero d] in
/-- **The integer translates of `[0,1)^d` tile `ℝ^d`**: `Σ_x vol([0,1)^d ∩ (x + G)) = vol G`. -/
lemma cube_tiling {G : Set (Fin d → ℝ)} (hG : MeasurableSet G) :
    ∑' x : Fin d → ℤ, volume (unitCube ∩ {y | y - zR x ∈ G}) = volume G := by
  have h1 : ∀ x : Fin d → ℤ, volume (unitCube ∩ {y | y - zR x ∈ G}) =
      volume ({w | w + zR x ∈ unitCube} ∩ G) := fun x => by
    have : unitCube ∩ {y | y - zR x ∈ G} =
        (fun y => y + (-zR x)) ⁻¹' ({w | w + zR x ∈ unitCube} ∩ G) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, neg_add_cancel_right,
        sub_eq_add_neg]
    rw [this, measure_preimage_add_right]
  simp_rw [h1]
  have hmeas : ∀ x : Fin d → ℤ, MeasurableSet ({w | w + zR x ∈ unitCube} ∩ G) := fun x =>
    (unitCube_measurable.preimage (measurable_id.add measurable_const)).inter hG
  have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d → ℤ => {w | w + zR x ∈ unitCube} ∩ G) := by
    intro x x' hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨hw1, -⟩ ⟨hw2, -⟩
    apply hxx'
    funext r
    have key : ∀ z : Fin d → ℤ, w + zR z ∈ unitCube → z r = -⌊w r⌋ := fun z hz => by
      have hr := hz r
      simp only [Pi.add_apply, zR] at hr
      have hf : ⌊w r + (z r : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hr.1, by simpa using hr.2⟩
      rw [Int.floor_add_intCast] at hf
      omega
    rw [key x hw1, key x' hw2]
  rw [← measure_iUnion hdisj hmeas]
  congr 1
  ext w
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, hw⟩; exact hw
  · intro hw
    refine ⟨fun r => -⌊w r⌋, fun r => ?_, hw⟩
    simp only [Pi.add_apply, zR, Int.cast_neg]
    rw [← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg (w r), Int.fract_lt_one (w r)⟩

lemma proj_sub' (y z : Fin d → ℝ) :
    proj ctx.u ctx.v (y - z) = proj ctx.u ctx.v y - proj ctx.u ctx.v z := by
  have h := proj_add ctx.u ctx.v (y - z) z
  rw [sub_add_cancel] at h
  rw [h]; abel

omit [NeZero d] in
lemma psi_eq_psiR (w : Fin d → ℝ) (x : Fin d → ℤ) : psi w x = psiR w (zR x) := rfl

/-- The face `[x, i]` covers `y` exactly when `y - x` lies in the prism `{-v_i < ψ ≤ 0, π ∈ R(i)}`. -/
lemma hatN_term_set (σ : ℕ → F.ι) (x : Fin d → ℤ) (i : Fin d) :
    { y' : Fin d → ℝ | Gamma ctx.v (psiR ctx.v y') x i ∧
      proj ctx.u ctx.v y' - proj ctx.u ctx.v (fun r => (x r : ℝ)) ∈
        rauzSubtile F σ ctx.u ctx.v ctx.normH i } =
      { y | y - zR x ∈ ctx.negSlab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) (ctx.v i) } := by
  ext y
  simp only [Set.mem_ofPred_eq, Gamma, negSlab, psiR_sub, ctx.proj_sub', psi_eq_psiR]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- The window tile `(l, i)` covers `y` exactly when `l - y` lies in the same prism. -/
lemma tildeN_term_set (σ : ℕ → F.ι) (l : Fin d → ℤ) (i : Fin d) :
    { y' : Fin d → ℝ | windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y') l i ∧
      psi ctx.v l ≤ psiR ctx.v y' ∧ psiR ctx.v y' < psi ctx.v l + ctx.v i } =
      { y | y - zR l ∈ -ctx.negSlab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) (ctx.v i) } := by
  ext y
  simp only [Set.mem_ofPred_eq, windowSet, negSlab, Set.mem_neg, neg_sub, psiR_sub,
    ctx.proj_sub', psi_eq_psiR]
  constructor
  · rintro ⟨h3, h1, h2⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, by linarith, by linarith⟩

omit [NeZero d] in
lemma volume_neg_set (S : Set (Fin d → ℝ)) : volume (-S) = volume S := by
  have himg : -S = (-LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) '' S := by
    ext w
    simp only [Set.mem_neg, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply]
    constructor
    · intro h; exact ⟨-w, h, neg_neg w⟩
    · rintro ⟨z, hz, rfl⟩; rwa [neg_neg]
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap]
  have hdet : |LinearMap.det (-LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1 := by
    rw [show (-LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = (-1 : ℝ) • LinearMap.id by
      ext; simp, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
  rw [hdet, ENNReal.ofReal_one, one_mul]

/-- Generic form: a `ℤ^d`-periodic sum of translated prism indicators integrates over `[0,1)^d`
to the total prism volume. -/
lemma lintegral_cube_sum (G : Fin d → Set (Fin d → ℝ)) (hG : ∀ i, MeasurableSet (G i)) :
    ∫⁻ y in unitCube, ∑' x : Fin d → ℤ, ∑ i : Fin d,
        Set.indicator { y' | y' - zR x ∈ G i } (fun _ => (1 : ℝ≥0∞)) y =
      ∑ i : Fin d, volume (G i) := by
  have hm : ∀ (x : Fin d → ℤ) (i : Fin d), MeasurableSet { y' : Fin d → ℝ | y' - zR x ∈ G i } :=
    fun x i => (hG i).preimage (measurable_id.sub measurable_const)
  rw [lintegral_tsum fun x => (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.indicator (hm x i)).aemeasurable]
  have hterm : ∀ x : Fin d → ℤ, ∫⁻ y in unitCube, ∑ i : Fin d,
      Set.indicator { y' | y' - zR x ∈ G i } (fun _ => (1 : ℝ≥0∞)) y =
      ∑ i : Fin d, volume (unitCube ∩ { y' | y' - zR x ∈ G i }) := fun x => by
    rw [lintegral_finset_sum _ fun i _ => measurable_const.indicator (hm x i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_const (hm x i), one_mul, Measure.restrict_apply (hm x i), Set.inter_comm]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  exact Finset.sum_congr rfl fun i _ => cube_tiling (hG i)

lemma subtile_measurable (σ : ℕ → F.ι) (i : Fin d) :
    MeasurableSet (rauzSubtile F σ ctx.u ctx.v ctx.normH i) :=
  (rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_add i).measurableSet

/-- **Lemma `lem:mean`, integral of `N̂_σ`** (extended-real form). -/
theorem hatN_lintegral (σ : ℕ → F.ι) :
    ∫⁻ y in unitCube, (ctx.hatN σ y : ℝ≥0∞) =
      ∑ i : Fin d, ENNReal.ofReal (ctx.v i) *
        volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1) := by
  simp_rw [ctx.hatN_ennreal_eq_tsum σ, ctx.hatN_term_set σ]
  rw [lintegral_cube_sum _ fun i => ctx.negSlab_measurable (ctx.subtile_measurable σ i) _]
  exact Finset.sum_congr rfl fun i _ => ctx.negSlab_volume (ctx.slab_subtile_finite σ i) _

/-- **Lemma `lem:mean`, integral of `ñ_σ`** (extended-real form). -/
theorem tildeN_lintegral (σ : ℕ → F.ι) :
    ∫⁻ y in unitCube, (ctx.tildeN σ y : ℝ≥0∞) =
      ∑ i : Fin d, ENNReal.ofReal (ctx.v i) *
        volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1) := by
  simp_rw [ctx.tildeN_ennreal_eq_tsum σ, ctx.tildeN_term_set σ]
  rw [lintegral_cube_sum _ fun i => (ctx.negSlab_measurable (ctx.subtile_measurable σ i) _).neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [volume_neg_set, ctx.negSlab_volume (ctx.slab_subtile_finite σ i)]

lemma volumeA_ofReal (σ : ℕ → F.ι) :
    ENNReal.ofReal (ctx.volumeA σ) =
      ∑ i : Fin d, ENNReal.ofReal (ctx.v i) *
        volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1) := by
  unfold volumeA
  simp only [prismVol_eq]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (ctx.hv_pos i).le ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (ctx.hv_pos i).le, ENNReal.ofReal_toReal (ctx.slab_subtile_finite σ i)]

lemma volumeA_nonneg (σ : ℕ → F.ι) : 0 ≤ ctx.volumeA σ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ctx.hv_pos i).le ENNReal.toReal_nonneg

/-- **Lemma `lem:mean`** for `N̂_σ`: `∫_{[0,1)^d} N̂_σ = A(σ)`. -/
theorem hatN_integral (σ : ℕ → F.ι) :
    ∫ y in unitCube, (ctx.hatN σ y : ℝ) = ctx.volumeA σ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => Nat.cast_nonneg _)
    (measurable_from_nat.comp (ctx.hatN_measurable σ)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [ctx.hatN_lintegral σ, ← ctx.volumeA_ofReal σ, ENNReal.toReal_ofReal (ctx.volumeA_nonneg σ)]

/-- **Lemma `lem:mean`** for `ñ_σ`: `∫_{[0,1)^d} ñ_σ = A(σ)`. -/
theorem tildeN_integral (σ : ℕ → F.ι) :
    ∫ y in unitCube, (ctx.tildeN σ y : ℝ) = ctx.volumeA σ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => Nat.cast_nonneg _)
    (measurable_from_nat.comp (ctx.tildeN_measurable σ)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [ctx.tildeN_lintegral σ, ← ctx.volumeA_ofReal σ, ENNReal.toReal_ofReal (ctx.volumeA_nonneg σ)]

omit [NeZero d] in
lemma volume_unitCube : volume (unitCube (d := d)) = 1 := by
  have : unitCube (d := d) = Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) := by
    ext y; simp [unitCube, Set.mem_pi]
  rw [this, Real.volume_pi_Ico]
  simp

/-- **Lemma `lem:Ageq1`**: `A(σ) ≥ 1` for every directive sequence. -/
theorem volumeA_ge_one (σ : ℕ → F.ι) : 1 ≤ ctx.volumeA σ := by
  have h := ctx.hatN_lintegral σ
  rw [← ctx.volumeA_ofReal σ] at h
  have hge : ∫⁻ _y in unitCube (d := d), (1 : ℝ≥0∞) ≤
      ∫⁻ y in unitCube, (ctx.hatN σ y : ℝ≥0∞) :=
    lintegral_mono fun y => by
      show (1 : ℝ≥0∞) ≤ (ctx.hatN σ y : ℝ≥0∞)
      exact_mod_cast ctx.hatN_ge_one σ y
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_unitCube,
    one_mul, h] at hge
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hge
  rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (ctx.volumeA_nonneg σ)] at this

/-! ### Lemma `lem:A1tiles` -/

/-- Multiplicity of `C_h(σ)` at a point `z` of `H`. -/
def multH (σ : ℕ → F.ι) (h : ℝ) (z : Fin d → ℝ) : ℕ :=
  Set.ncard { p : (Fin d → ℤ) × Fin d | Gamma ctx.v h p.1 p.2 ∧
    z - proj ctx.u ctx.v (zR p.1) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 }

lemma multH_set_finite (σ : ℕ → F.ι) (h : ℝ) (z : Fin d → ℝ) :
    { p : (Fin d → ℤ) × Fin d | Gamma ctx.v h p.1 p.2 ∧
      z - proj ctx.u ctx.v (zR p.1) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 }.Finite := by
  refine (gamma_local_finite ctx.u ctx.v ctx.huv ctx.normH ctx.hnorm_coercive h z
    (ctx.c₁ / (1 - ctx.nu))).subset ?_
  rintro ⟨x, i⟩ ⟨hgam, hmem⟩
  refine ⟨hgam, ?_⟩
  have hneg : proj ctx.u ctx.v (fun r => (x r : ℝ)) - z = -(z - proj ctx.u ctx.v (zR x)) := by
    change proj ctx.u ctx.v (zR x) - z = -(z - proj ctx.u ctx.v (zR x)); abel
  rw [hneg, ctx.hnorm_neg]
  exact ctx.subtile_bound σ i hmem

lemma hatN_eq_multH (σ : ℕ → F.ι) (y : Fin d → ℝ) :
    ctx.hatN σ y = ctx.multH σ (psiR ctx.v y) (proj ctx.u ctx.v y) := rfl

lemma proj_proj (y : Fin d → ℝ) : proj ctx.u ctx.v (proj ctx.u ctx.v y) = proj ctx.u ctx.v y := by
  have h0 := psiR_proj ctx.u ctx.v y ctx.huv
  conv_rhs => rw [show proj ctx.u ctx.v y = proj ctx.u ctx.v y - (0 / psiR ctx.v ctx.u) • ctx.u by simp]
  rw [← h0]; rfl

/-- Translating the phase by a point of `H` does not change prism volumes. -/
lemma slab_translate_H (E : Set (Fin d → ℝ)) (c : Fin d → ℝ) (hc : psiR ctx.v c = 0)
    (hpc : proj ctx.u ctx.v c = c) (a b : ℝ) :
    volume (ctx.slab { z | z - c ∈ E } a b) = volume (ctx.slab E a b) := by
  have h : ctx.slab { z | z - c ∈ E } a b = (fun y => y + (-c)) ⁻¹' ctx.slab E a b := by
    ext y
    simp only [slab, Set.mem_ofPred_eq, Set.mem_preimage, ← sub_eq_add_neg, psiR_sub, hc, sub_zero,
      ctx.proj_sub', hpc]
  rw [h, measure_preimage_add_right]

/-- A prism over `E` of positive height is null iff the unit prism is. -/
lemma slab_zero_of_pos {E : Set (Fin d → ℝ)} {a b : ℝ} (hab : a < b)
    (h0 : volume (ctx.slab E a b) = 0) : volume (ctx.slab E 0 1) = 0 := by
  rw [ctx.slab_volume] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · exact h

/-- The full cylinder over a set whose unit prism is null is null. -/
lemma cylinder_null {E : Set (Fin d → ℝ)} (h0 : volume (ctx.slab E 0 1) = 0) :
    volume { y : Fin d → ℝ | proj ctx.u ctx.v y ∈ E } = 0 := by
  have hcov : { y : Fin d → ℝ | proj ctx.u ctx.v y ∈ E } ⊆
      ⋃ k : ℤ, ctx.slab E (k : ℝ) ((k : ℝ) + 1) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⌊psiR ctx.v y⌋, Int.floor_le _, Int.lt_floor_add_one _, hy⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  rw [ctx.slab_volume, h0, mul_zero]

/-- If `A(σ) = 1`, double covers of `N̂_σ` are null. -/
lemma hatN_double_null (σ : ℕ → F.ι) (hA : ctx.volumeA σ = 1) :
    volume { y : Fin d → ℝ | 2 ≤ ctx.hatN σ y } = 0 := by
  set S := { y : Fin d → ℝ | 2 ≤ ctx.hatN σ y }
  have hS : MeasurableSet S :=
    ctx.hatN_measurable σ (Set.to_countable { k : ℕ | 2 ≤ k }).measurableSet
  have hQS : volume (unitCube ∩ S) = 0 := by
    have h := ctx.hatN_lintegral σ
    rw [← ctx.volumeA_ofReal σ, hA, ENNReal.ofReal_one] at h
    have hge : ∫⁻ y in unitCube (d := d), (1 + S.indicator (fun _ => (1 : ℝ≥0∞)) y) ≤
        ∫⁻ y in unitCube, (ctx.hatN σ y : ℝ≥0∞) := by
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        have : (2 : ℕ) ≤ ctx.hatN σ y := hy
        show (1 : ℝ≥0∞) + 1 ≤ (ctx.hatN σ y : ℝ≥0∞)
        rw [one_add_one_eq_two]; exact_mod_cast this
      · rw [Set.indicator_of_notMem hy, add_zero]
        show (1 : ℝ≥0∞) ≤ (ctx.hatN σ y : ℝ≥0∞)
        exact_mod_cast ctx.hatN_ge_one σ y
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hS, one_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_unitCube, one_mul,
      Measure.restrict_apply hS, h, Set.inter_comm] at hge
    have h2 : (1 : ℝ≥0∞) + volume (unitCube ∩ S) ≤ 1 + 0 := by rwa [add_zero]
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h2) bot_le
  have hcov : S ⊆ ⋃ m : Fin d → ℤ, (fun y => y + (-zR m)) ⁻¹' (unitCube ∩ S) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨fun r => ⌊y r⌋, ?_, ?_⟩
    · intro r
      simp only [Pi.add_apply, Pi.neg_apply, zR, ← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg (y r), Int.fract_lt_one (y r)⟩
    · show 2 ≤ ctx.hatN σ (y + -zR fun r => ⌊y r⌋)
      have hp := ctx.hatN_periodic σ (y + -zR fun r => ⌊y r⌋) (fun r => ⌊y r⌋)
      have heq : (y + -zR fun r => ⌊y r⌋) + (fun r => ((⌊y r⌋ : ℤ) : ℝ)) = y := by
        ext r; simp [zR]
      rw [heq] at hp
      rw [← hp]; exact hy
  refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
  rw [measure_preimage_add_right]; exact hQS

/-- **Pairwise measure-disjointness** (`lem:A1tiles`): if `A(σ) = 1`, distinct members of
`C_h(σ)` meet in a set of zero (normalized) `H`-measure, for every height `h`. -/
theorem members_measure_disjoint (σ : ℕ → F.ι) (hA : ctx.volumeA σ = 1) (h : ℝ)
    {x x' : Fin d → ℤ} {i i' : Fin d} (hx : Gamma ctx.v h x i) (hx' : Gamma ctx.v h x' i')
    (hne : (x, i) ≠ (x', i')) :
    ctx.prismVol { z | z - proj ctx.u ctx.v (zR x) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i ∧
      z - proj ctx.u ctx.v (zR x') ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i' } = 0 := by
  set E := { z | z - proj ctx.u ctx.v (zR x) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i ∧
      z - proj ctx.u ctx.v (zR x') ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i' }
  -- finiteness of the unit prism over `E`
  have hfin : volume (ctx.slab E 0 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (s := ctx.slab E 0 1)
      (t := ctx.slab { z | z - proj ctx.u ctx.v (zR x) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i } 0 1)
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩)
    rw [ctx.slab_translate_H _ _ (psiR_proj ctx.u ctx.v _ ctx.huv) (ctx.proj_proj _)]
    exact ctx.slab_subtile_finite σ i
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hx1', hx2'⟩ := hx'
  set a := max (psi ctx.v x - ctx.v i) (psi ctx.v x' - ctx.v i')
  have hah : a < h := max_lt (by linarith) (by linarith)
  -- the half-open prism `{a < ψ ≤ h, π ∈ E}` lies in the double cover
  have hT : volume { y : Fin d → ℝ | a < psiR ctx.v y ∧ psiR ctx.v y ≤ h ∧
      proj ctx.u ctx.v y ∈ E } = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ctx.hatN_double_null σ hA)
    obtain ⟨hy1, hy2, hyE⟩ := hy
    have ha1 : psi ctx.v x - ctx.v i ≤ a := le_max_left _ _
    have ha2 : psi ctx.v x' - ctx.v i' ≤ a := le_max_right _ _
    show 2 ≤ ctx.hatN σ y
    have hlt := (Set.one_lt_ncard (ctx.hatN_set_finite σ y)).mpr
      ⟨(x, i), ⟨⟨by linarith, by linarith⟩, hyE.1⟩, (x', i'), ⟨⟨by linarith, by linarith⟩, hyE.2⟩, hne⟩
    exact hlt
  have hae : { y : Fin d → ℝ | a < psiR ctx.v y ∧ psiR ctx.v y ≤ h ∧ proj ctx.u ctx.v y ∈ E }
      =ᵐ[volume] ctx.slab E a h := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hfin h)
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm h2 ?_, h3⟩
      by_contra hlt; push_neg at hlt
      exact h4 ⟨h1.le, hlt, h3⟩
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hfin a)
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm ?_ h1, h3⟩
      by_contra hlt; push_neg at hlt
      exact h4 ⟨hlt, h2.le, h3⟩
  rw [measure_congr hae] at hT
  rw [prismVol_eq, ctx.slab_zero_of_pos hah hT, ENNReal.toReal_zero]

/-- **Lemma `lem:A1tiles`**: if `A(σ) = 1`, then for every height `h` the collection `C_h(σ)`
covers `H`, is locally finite, and almost every point of `H` lies in exactly one member
(`H`-almost everywhere is expressed through the cylinder `{y : π y ∈ ·}` in `ℝ^d`). -/
theorem tiling_of_volumeA_one (σ : ℕ → F.ι) (hA : ctx.volumeA σ = 1) (h : ℝ) :
    (∀ z : Fin d → ℝ, psiR ctx.v z = 0 → 1 ≤ ctx.multH σ h z) ∧
    (∀ (z : Fin d → ℝ) (R : ℝ), { p : (Fin d → ℤ) × Fin d | Gamma ctx.v h p.1 p.2 ∧
      ctx.normH (proj ctx.u ctx.v (zR p.1) - z) ≤ R }.Finite) ∧
    volume { y : Fin d → ℝ | ctx.multH σ h (proj ctx.u ctx.v y) ≠ 1 } = 0 := by
  have hcover : ∀ z : Fin d → ℝ, psiR ctx.v z = 0 → 1 ≤ ctx.multH σ h z := fun z hz => by
    obtain ⟨x, i, hgam, hmem⟩ := rauzSubtile_covering F σ ctx.u ctx.v ctx.hv_pos ctx.hv_left
      ctx.hβ_pos ctx.huv ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_neg
      ctx.hnorm_coercive ctx.hnorm_upper ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁
      ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim h z hz
    exact Nat.succ_le_of_lt ((Set.ncard_pos (ctx.multH_set_finite σ h z)).mpr ⟨(x, i), hgam, hmem⟩)
  refine ⟨hcover, fun z R => gamma_local_finite ctx.u ctx.v ctx.huv ctx.normH ctx.hnorm_coercive h z R,
    ?_⟩
  -- a point of multiplicity `≠ 1` lies in two distinct members
  let Pair := ((Fin d → ℤ) × Fin d) × ((Fin d → ℤ) × Fin d)
  let Epp : Pair → Set (Fin d → ℝ) := fun q =>
    { z | z - proj ctx.u ctx.v (zR q.1.1) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH q.1.2 ∧
      z - proj ctx.u ctx.v (zR q.2.1) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH q.2.2 }
  let good : Pair → Prop := fun q => Gamma ctx.v h q.1.1 q.1.2 ∧ Gamma ctx.v h q.2.1 q.2.2 ∧ q.1 ≠ q.2
  have hcov : { y : Fin d → ℝ | ctx.multH σ h (proj ctx.u ctx.v y) ≠ 1 } ⊆
      ⋃ q : { q : Pair // good q }, { y : Fin d → ℝ | proj ctx.u ctx.v y ∈ Epp q.1 } := by
    intro y hy
    have h1 := hcover (proj ctx.u ctx.v y) (psiR_proj ctx.u ctx.v y ctx.huv)
    have h2 : 1 < ctx.multH σ h (proj ctx.u ctx.v y) := lt_of_le_of_ne h1 (Ne.symm hy)
    obtain ⟨p, hp, p', hp', hpp⟩ := (Set.one_lt_ncard (ctx.multH_set_finite σ h _)).mp h2
    exact Set.mem_iUnion.mpr ⟨⟨(p, p'), hp.1, hp'.1, hpp⟩, hp.2, hp'.2⟩
  haveI : Countable { q : Pair // good q } := inferInstance
  refine measure_mono_null hcov (measure_iUnion_null fun q => ctx.cylinder_null ?_)
  obtain ⟨⟨⟨x, i⟩, ⟨x', i'⟩⟩, hgx, hgx', hne⟩ := q
  have hfin : volume (ctx.slab (Epp ((x, i), (x', i'))) 0 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (s := ctx.slab (Epp ((x, i), (x', i'))) 0 1)
      (t := ctx.slab { z | z - proj ctx.u ctx.v (zR x) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i } 0 1)
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩)
    rw [ctx.slab_translate_H _ _ (psiR_proj ctx.u ctx.v _ ctx.huv) (ctx.proj_proj _)]
    exact ctx.slab_subtile_finite σ i
  have h0 := ctx.members_measure_disjoint σ hA h hgx hgx' hne
  rw [prismVol_eq, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right hfin

/-! ### Lemma `lem:monotone`: linear algebra of `M^{-n}` -/

/-- The incidence matrix over `ℝ`. -/
def MR (F : CompatibleSubstFamily d) : Matrix (Fin d) (Fin d) ℝ := F.mat.map (Int.castRingHom ℝ)

/-- Its integer inverse `M^{-1} = det(M) · adj(M)` over `ℝ` (as in `windowSet_iff_child`). -/
def MinvR (F : CompatibleSubstFamily d) : Matrix (Fin d) (Fin d) ℝ :=
  (F.mat.det • F.mat.adjugate).map (Int.castRingHom ℝ)

omit [NeZero d] in
lemma mat_mul_inv (F : CompatibleSubstFamily d) : F.mat * (F.mat.det • F.mat.adjugate) = 1 := by
  have hd : F.mat.det * F.mat.det = 1 := by
    rcases (abs_eq (zero_le_one' ℤ)).mp F.unimodular with h | h <;> rw [h] <;> norm_num
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd, one_smul]

omit [NeZero d] in
lemma MR_mul_MinvR (F : CompatibleSubstFamily d) : MR F * MinvR F = 1 := by
  unfold MR MinvR
  rw [← Matrix.map_mul, mat_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

omit [NeZero d] in
lemma MR_pow_mul_MinvR_pow (F : CompatibleSubstFamily d) (n : ℕ) : MR F ^ n * MinvR F ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', show MR F ^ n * MR F * (MinvR F * MinvR F ^ n) =
      MR F ^ n * (MR F * MinvR F) * MinvR F ^ n by simp only [mul_assoc], MR_mul_MinvR, mul_one, ih]

omit [NeZero d] in
lemma MinvR_pow_mul_MR_pow (F : CompatibleSubstFamily d) (n : ℕ) : MinvR F ^ n * MR F ^ n = 1 :=
  mul_eq_one_comm.mp (MR_pow_mul_MinvR_pow F n)

lemma psiR_MR (z : Fin d → ℝ) : psiR ctx.v (MR F *ᵥ z) = F.beta * psiR ctx.v z := by
  simp only [psiR, MR, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i : Fin d, ctx.v i * ((F.mat i j : ℝ) * z j)
      = (∑ i : Fin d, ctx.v i * (F.mat i j : ℝ)) * z j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = F.beta * (ctx.v j * z j) := by rw [ctx.hv_left j]; ring

lemma psiR_MR_pow (n : ℕ) (z : Fin d → ℝ) :
    psiR ctx.v (MR F ^ n *ᵥ z) = F.beta ^ n * psiR ctx.v z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ctx.psiR_MR, ih, pow_succ']; ring

lemma proj_MR (z : Fin d → ℝ) : proj ctx.u ctx.v (MR F *ᵥ z) = MR F *ᵥ proj ctx.u ctx.v z := by
  have h := ctx.proj_mulVec z
  have e : ∀ y : Fin d → ℝ, MR F *ᵥ y = fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j := fun y => by
    ext i; simp [MR, Matrix.mulVec, dotProduct]
  rw [e, e]; exact h

lemma proj_MR_pow (n : ℕ) (z : Fin d → ℝ) :
    proj ctx.u ctx.v (MR F ^ n *ᵥ z) = MR F ^ n *ᵥ proj ctx.u ctx.v z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ctx.proj_MR, ih, Matrix.mulVec_mulVec]

/-- Position of `M^{-n} y`: `β^n ψ(M^{-n} y) = ψ(y)`. -/
lemma psiR_MinvR_pow (n : ℕ) (y : Fin d → ℝ) :
    F.beta ^ n * psiR ctx.v (MinvR F ^ n *ᵥ y) = psiR ctx.v y := by
  rw [← ctx.psiR_MR_pow, Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow, Matrix.one_mulVec]

/-- Phase of `M^{-n} y`: `π(M^{-n} y) = M^{-n} π(y)`. -/
lemma proj_MinvR_pow (n : ℕ) (y : Fin d → ℝ) :
    proj ctx.u ctx.v (MinvR F ^ n *ᵥ y) = MinvR F ^ n *ᵥ proj ctx.u ctx.v y := by
  have h : MR F ^ n *ᵥ proj ctx.u ctx.v (MinvR F ^ n *ᵥ y) = proj ctx.u ctx.v y := by
    rw [← ctx.proj_MR_pow, Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow, Matrix.one_mulVec]
  rw [← h, Matrix.mulVec_mulVec, MinvR_pow_mul_MR_pow, Matrix.one_mulVec]

lemma psi_mat_pow (n : ℕ) (l : Fin d → ℤ) :
    psi ctx.v ((F.mat ^ n) *ᵥ l) = F.beta ^ n * psi ctx.v l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, psi_mulVec F ctx.v ctx.hv_left, ih, pow_succ']; ring

/-- Total length of `σ_{[0,n)}(j)`: `Σ v = β^n v_j`. -/
lemma segWord_weight (σ : ℕ → F.ι) (n : ℕ) (j : Fin d) :
    ((segWord F σ 0 n j).map ctx.v).sum = F.beta ^ n * ctx.v j := by
  rw [← psi_ab_eq_sum, segWord_ab, ctx.psi_mat_pow]
  congr 1
  simp only [psi]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

/-! ### Children partition the scaled interval -/

omit [NeZero d] in
lemma sum_prefix_le (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) {p q : List (Fin d)} (h : p <+: q) :
    (p.map w).sum ≤ (q.map w).sum := by
  obtain ⟨r, rfl⟩ := h
  rw [List.map_append, List.sum_append]
  have : 0 ≤ (r.map w).sum := List.sum_nonneg fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact hw a
  linarith

omit [NeZero d] in
/-- Some child interval covers every point of the scaled interval. -/
lemma prefix_cover_exists (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ (L : List (Fin d)) (s0 t : ℝ), s0 ≤ t → t < s0 + (L.map w).sum →
      ∃ (p : List (Fin d)) (i : Fin d), p ++ [i] <+: L ∧
        s0 + (p.map w).sum ≤ t ∧ t < s0 + (p.map w).sum + w i := by
  intro L
  induction L with
  | nil => intro s0 t h1 h2; simp at h2; linarith
  | cons a L ih =>
    intro s0 t h1 h2
    by_cases ha : t < s0 + w a
    · exact ⟨[], a, by simp, by simpa using h1, by simpa using ha⟩
    · push_neg at ha
      simp only [List.map_cons, List.sum_cons] at h2
      obtain ⟨p, i, hp, hp1, hp2⟩ := ih (s0 + w a) t ha (by linarith)
      refine ⟨a :: p, i, ?_, ?_, ?_⟩
      · show a :: (p ++ [i]) <+: a :: L
        exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      · simp only [List.map_cons, List.sum_cons]; linarith
      · simp only [List.map_cons, List.sum_cons]; linarith

omit [NeZero d] in
/-- At most one child interval covers a point. -/
lemma prefix_cover_unique (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) {L p₁ p₂ : List (Fin d)}
    {i₁ i₂ : Fin d} {s0 t : ℝ} (h₁ : p₁ ++ [i₁] <+: L) (h₂ : p₂ ++ [i₂] <+: L)
    (c₁ : s0 + (p₁.map w).sum ≤ t ∧ t < s0 + (p₁.map w).sum + w i₁)
    (c₂ : s0 + (p₂.map w).sum ≤ t ∧ t < s0 + (p₂.map w).sum + w i₂) :
    p₁ = p₂ ∧ i₁ = i₂ := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have key : ∀ {pa pb : List (Fin d)} {ia ib : Fin d}, pa ++ [ia] <+: L → pb ++ [ib] <+: L →
      pa.length < pb.length →
      s0 + (pa.map w).sum ≤ t ∧ t < s0 + (pa.map w).sum + w ia →
      s0 + (pb.map w).sum ≤ t ∧ t < s0 + (pb.map w).sum + w ib → False := by
    intro pa pb ia ib ha hb hlt ca cb
    have hpre : pa ++ [ia] <+: pb := by
      have hb' : pb <+: L := (List.prefix_append pb [ib]).trans hb
      exact List.prefix_of_prefix_length_le ha hb' (by simp; omega)
    have := sum_prefix_le w hw0 hpre
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero] at this
    linarith [ca.2, cb.1]
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · exact (key h₁ h₂ hlt c₁ c₂).elim
  · have hl : (p₁ ++ [i₁]).length = (p₂ ++ [i₂]).length := by simp [heq]
    have he := List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h₁ h₂ hl.le) hl
    exact ⟨List.append_inj_left' he (by simp), by simpa using List.append_inj_right' he (by simp)⟩
  · exact (key h₂ h₁ hgt c₂ c₁).elim

/-! ### Lemma `lem:monotone`: the counting identity -/

/-- The members of `W_σ(π y)` whose interval contains `ψ(y)`; `ñ_σ(y)` is their number. -/
def coverSet (σ : ℕ → F.ι) (y : Fin d → ℝ) : Set ((Fin d → ℤ) × Fin d) :=
  { p | windowSet F σ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) p.1 p.2 ∧
    psi ctx.v p.1 ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v p.1 + ctx.v p.2 }

lemma tildeN_eq_ncard (σ : ℕ → F.ι) (y : Fin d → ℝ) : ctx.tildeN σ y = (ctx.coverSet σ y).ncard :=
  rfl

lemma coverSet_finite (σ : ℕ → F.ι) (y : Fin d → ℝ) : (ctx.coverSet σ y).Finite :=
  ctx.tildeN_set_finite σ y

omit [NeZero d] in
/-- `e` is a child of `q` under `σ_{[0,n)}`. -/
def IsChild (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) (n : ℕ) (q e : (Fin d → ℤ) × Fin d) : Prop :=
  ∃ p' : List (Fin d), p' ++ [e.2] <+: segWord F σ 0 n q.2 ∧ e.1 = (F.mat ^ n) *ᵥ q.1 + ab p'

lemma psi_child (σ : ℕ → F.ι) (n : ℕ) (l' : Fin d → ℤ) (p' : List (Fin d)) :
    psi ctx.v ((F.mat ^ n) *ᵥ l' + ab p') = F.beta ^ n * psi ctx.v l' + (p'.map ctx.v).sum := by
  rw [psi_add, ctx.psi_mat_pow, psi_ab_eq_sum]

/-- Every level-`n` member covering `ψ(M^{-n} y)` has a child in `W_σ(π y)` covering `ψ(y)`. -/
lemma child_exists (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) {q : (Fin d → ℤ) × Fin d}
    (hq : q ∈ ctx.coverSet (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)) :
    ∃ e ∈ ctx.coverSet σ y, IsChild F σ n q e := by
  obtain ⟨l', j⟩ := q
  obtain ⟨hwin, h1, h2⟩ := hq
  have hβn : 0 < F.beta ^ n := pow_pos ctx.hβ_pos n
  have hs := ctx.psiR_MinvR_pow n y
  set s := psiR ctx.v (MinvR F ^ n *ᵥ y)
  have ht1 : F.beta ^ n * psi ctx.v l' ≤ psiR ctx.v y := by
    rw [← hs]; exact mul_le_mul_of_nonneg_left h1 hβn.le
  have ht2 : psiR ctx.v y < F.beta ^ n * psi ctx.v l' +
      ((segWord F σ 0 n j).map ctx.v).sum := by
    rw [ctx.segWord_weight, ← hs, ← mul_add]
    exact mul_lt_mul_of_pos_left h2 hβn
  obtain ⟨p', i, hpre, hc1, hc2⟩ := prefix_cover_exists ctx.v ctx.hv_pos _ _ _ ht1 ht2
  refine ⟨((F.mat ^ n) *ᵥ l' + ab p', i), ⟨?_, ?_, ?_⟩, p', hpre, rfl⟩
  · rw [ctx.proj_MinvR_pow] at hwin
    exact (windowSet_iff_child F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
      ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁
      ctx.hcomm ctx.hcontr ctx.hproper n (proj ctx.u ctx.v y) _ i).mpr ⟨j, p', l', hpre, rfl, hwin⟩
  · rw [ctx.psi_child σ n]; exact hc1
  · rw [ctx.psi_child σ n]; exact hc2

/-- Every member of `W_σ(π y)` covering `ψ(y)` has a parent covering `ψ(M^{-n} y)`. -/
lemma parent_exists (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) {e : (Fin d → ℤ) × Fin d}
    (he : e ∈ ctx.coverSet σ y) :
    ∃ q ∈ ctx.coverSet (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y), IsChild F σ n q e := by
  obtain ⟨l, i⟩ := e
  obtain ⟨hwin, h1, h2⟩ := he
  obtain ⟨j, p', l', hpre, hl, hwin'⟩ := (windowSet_iff_child F σ ctx.u ctx.v ctx.normH
    ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add
    ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper n (proj ctx.u ctx.v y) l i).mp hwin
  have hβn : 0 < F.beta ^ n := pow_pos ctx.hβ_pos n
  have hs := ctx.psiR_MinvR_pow n y
  have hpsi := ctx.psi_child σ n l' p'
  rw [← hl] at hpsi
  have hp0 : 0 ≤ (p'.map ctx.v).sum := List.sum_nonneg fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact (ctx.hv_pos a).le
  have hpmax : (p'.map ctx.v).sum + ctx.v i ≤ F.beta ^ n * ctx.v j := by
    have := sum_prefix_le ctx.v (fun a => (ctx.hv_pos a).le) hpre
    rw [ctx.segWord_weight] at this
    simpa [List.map_append, List.sum_append] using this
  refine ⟨(l', j), ⟨?_, ?_, ?_⟩, p', hpre, hl⟩
  · rw [ctx.proj_MinvR_pow]; exact hwin'
  · have : F.beta ^ n * psi ctx.v l' ≤ F.beta ^ n * psiR ctx.v (MinvR F ^ n *ᵥ y) := by
      rw [hs]; linarith
    exact le_of_mul_le_mul_left this hβn
  · have : F.beta ^ n * psiR ctx.v (MinvR F ^ n *ᵥ y) < F.beta ^ n * (psi ctx.v l' + ctx.v j) := by
      rw [hs, mul_add]; linarith
    exact lt_of_mul_lt_mul_left this hβn.le

/-- A level-`n` tile has at most one child covering a given position. -/
lemma child_unique (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) {q e₁ e₂ : (Fin d → ℤ) × Fin d}
    (he₁ : e₁ ∈ ctx.coverSet σ y) (he₂ : e₂ ∈ ctx.coverSet σ y)
    (hc₁ : IsChild F σ n q e₁) (hc₂ : IsChild F σ n q e₂) : e₁ = e₂ := by
  obtain ⟨p₁, hp₁, hl₁⟩ := hc₁
  obtain ⟨p₂, hp₂, hl₂⟩ := hc₂
  have c₁ : F.beta ^ n * psi ctx.v q.1 + (p₁.map ctx.v).sum ≤ psiR ctx.v y ∧
      psiR ctx.v y < F.beta ^ n * psi ctx.v q.1 + (p₁.map ctx.v).sum + ctx.v e₁.2 := by
    rw [← ctx.psi_child σ n, ← hl₁]; exact ⟨he₁.2.1, he₁.2.2⟩
  have c₂ : F.beta ^ n * psi ctx.v q.1 + (p₂.map ctx.v).sum ≤ psiR ctx.v y ∧
      psiR ctx.v y < F.beta ^ n * psi ctx.v q.1 + (p₂.map ctx.v).sum + ctx.v e₂.2 := by
    rw [← ctx.psi_child σ n, ← hl₂]; exact ⟨he₂.2.1, he₂.2.2⟩
  obtain ⟨hp, hi⟩ := prefix_cover_unique ctx.v ctx.hv_pos hp₁ hp₂ c₁ c₂
  exact Prod.ext (by rw [hl₁, hl₂, hp]) hi

open Classical in
/-- `κ_{n,σ}(y) = Σ_e (#pre(e) - 1)` over members `e` of `W_σ(π y)` covering `ψ(y)`, where
`pre(e)` is the set of parents of `e` in `W_{Σ^n σ}(M^{-n} π y)` (all of which cover `ψ(M^{-n} y)`). -/
def kappa (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) : ℕ :=
  ∑ e ∈ (ctx.coverSet_finite σ y).toFinset,
    (((ctx.coverSet_finite (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)).toFinset.filter
      (fun q => IsChild F σ n q e)).card - 1)

/-- **Lemma `lem:monotone`** (pointwise): `ñ_{Σ^n σ}(M^{-n} y) = ñ_σ(y) + κ_{n,σ}(y)`. -/
theorem tildeN_shift_eq (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) :
    ctx.tildeN (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y) = ctx.tildeN σ y + ctx.kappa σ n y := by
  classical
  set Pf := (ctx.coverSet_finite (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)).toFinset
  set Cf := (ctx.coverSet_finite σ y).toFinset
  -- the unique covering child
  let f : (Fin d → ℤ) × Fin d → (Fin d → ℤ) × Fin d := fun q =>
    if h : ∃ e ∈ ctx.coverSet σ y, IsChild F σ n q e then h.choose else q
  have hf : ∀ q ∈ Pf, f q ∈ Cf ∧ IsChild F σ n q (f q) := fun q hq => by
    have hex := ctx.child_exists σ n y ((Set.Finite.mem_toFinset _).mp hq)
    simp only [f, dif_pos hex]
    exact ⟨(Set.Finite.mem_toFinset _).mpr hex.choose_spec.1, hex.choose_spec.2⟩
  have hfib : ∀ e ∈ Cf, Pf.filter (fun q => f q = e) = Pf.filter (fun q => IsChild F σ n q e) :=
    fun e he => by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, rfl⟩; exact ⟨hq, (hf q hq).2⟩
      · rintro ⟨hq, hc⟩
        refine ⟨hq, ctx.child_unique σ n y ((Set.Finite.mem_toFinset _).mp (hf q hq).1)
          ((Set.Finite.mem_toFinset _).mp he) (hf q hq).2 hc⟩
  have hpos : ∀ e ∈ Cf, 1 ≤ (Pf.filter (fun q => IsChild F σ n q e)).card := fun e he => by
    obtain ⟨q, hq, hc⟩ := ctx.parent_exists σ n y ((Set.Finite.mem_toFinset _).mp he)
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq, hc⟩⟩
  have hcard : Pf.card = ∑ e ∈ Cf, (Pf.filter (fun q => IsChild F σ n q e)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Cf) fun q hq => (hf q hq).1]
    exact Finset.sum_congr rfl fun e he => by rw [hfib e he]
  rw [ctx.tildeN_eq_ncard, ctx.tildeN_eq_ncard, Set.ncard_eq_toFinset_card _
    (ctx.coverSet_finite _ _), Set.ncard_eq_toFinset_card _ (ctx.coverSet_finite _ _)]
  change Pf.card = Cf.card + ctx.kappa σ n y
  rw [hcard, kappa, Finset.card_eq_sum_ones Cf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have := hpos e he
  change (Pf.filter fun q => IsChild F σ n q e).card =
    1 + ((Pf.filter fun q => IsChild F σ n q e).card - 1)
  omega

/-- A collision covering `ψ(y)` forces `κ_{n,σ}(y) ≥ 1`. -/
lemma kappa_pos_of_collision (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) {e q₁ q₂ : (Fin d → ℤ) × Fin d}
    (he : e ∈ ctx.coverSet σ y)
    (hq₁ : q₁ ∈ ctx.coverSet (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y))
    (hq₂ : q₂ ∈ ctx.coverSet (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)) (hne : q₁ ≠ q₂)
    (hc₁ : IsChild F σ n q₁ e) (hc₂ : IsChild F σ n q₂ e) : 1 ≤ ctx.kappa σ n y := by
  classical
  unfold kappa
  have hmem : e ∈ (ctx.coverSet_finite σ y).toFinset := (Set.Finite.mem_toFinset _).mpr he
  have h2 : 2 ≤ ((ctx.coverSet_finite (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)).toFinset.filter
      (fun q => IsChild F σ n q e)).card := by
    have hsub : ({q₁, q₂} : Finset _) ⊆ (ctx.coverSet_finite (fun k => σ (n + k))
        (MinvR F ^ n *ᵥ y)).toFinset.filter (fun q => IsChild F σ n q e) := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq₁, hc₁⟩
      · rw [Finset.mem_singleton.mp hq]
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hq₂, hc₂⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  calc 1 ≤ ((ctx.coverSet_finite (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y)).toFinset.filter
        (fun q => IsChild F σ n q e)).card - 1 := by omega
    _ ≤ _ := Finset.single_le_sum (f := fun e => ((ctx.coverSet_finite (fun k => σ (n + k))
          (MinvR F ^ n *ᵥ y)).toFinset.filter (fun q => IsChild F σ n q e)).card - 1)
          (fun _ _ => Nat.zero_le _) hmem

/-! ### Torus change of variables under `M^{-n}` -/

omit [NeZero d] in
lemma map_mulVec_zR (A : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) :
    A.map (Int.castRingHom ℝ) *ᵥ zR x = zR (A *ᵥ x) := by
  ext r; simp [zR, Matrix.mulVec, dotProduct]

omit [NeZero d] in
lemma MR_pow_eq (F : CompatibleSubstFamily d) (n : ℕ) : MR F ^ n = (F.mat ^ n).map (Int.castRingHom ℝ) := by
  unfold MR; rw [Matrix.map_pow]

omit [NeZero d] in
lemma MinvR_pow_eq (F : CompatibleSubstFamily d) (n : ℕ) :
    MinvR F ^ n = ((F.mat.det • F.mat.adjugate) ^ n).map (Int.castRingHom ℝ) := by
  unfold MinvR; rw [Matrix.map_pow]

omit [NeZero d] in
lemma int_inv_pow_mul (F : CompatibleSubstFamily d) (n : ℕ) :
    (F.mat.det • F.mat.adjugate) ^ n * F.mat ^ n = 1 := by
  have h1 : (F.mat.det • F.mat.adjugate) * F.mat = 1 := mul_eq_one_comm.mp (mat_mul_inv F)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', show (F.mat.det • F.mat.adjugate) ^ n * (F.mat.det • F.mat.adjugate) *
      (F.mat * F.mat ^ n) = (F.mat.det • F.mat.adjugate) ^ n * ((F.mat.det • F.mat.adjugate) *
      F.mat) * F.mat ^ n by simp only [mul_assoc], h1, mul_one, ih]

omit [NeZero d] in
lemma int_pow_mul_inv (F : CompatibleSubstFamily d) (n : ℕ) :
    F.mat ^ n * (F.mat.det • F.mat.adjugate) ^ n = 1 :=
  mul_eq_one_comm.mp (int_inv_pow_mul F n)

omit [NeZero d] in
/-- `M^{-n}` preserves Lebesgue measure on `ℝ^d`. -/
lemma MinvR_pow_measurePreserving (F : CompatibleSubstFamily d) (n : ℕ) :
    MeasurePreserving (fun y : Fin d → ℝ => MinvR F ^ n *ᵥ y) volume volume := by
  have hdet : |(MinvR F ^ n).det| = 1 := by
    have h := congrArg Matrix.det (MR_pow_mul_MinvR_pow F n)
    rw [Matrix.det_mul, Matrix.det_one] at h
    have hM : |(MR F ^ n).det| = 1 := by
      rw [Matrix.det_pow, abs_pow]
      have : (MR F).det = (F.mat.det : ℝ) := by
        unfold MR; exact ((Int.castRingHom ℝ).map_det F.mat).symm
      rw [this, ← Int.cast_abs, F.unimodular, Int.cast_one, one_pow]
    have := congrArg abs h
    rwa [abs_mul, hM, one_mul, abs_one] at this
  have hfun : (fun y : Fin d → ℝ => MinvR F ^ n *ᵥ y) = Matrix.toLin' (MinvR F ^ n) := by
    funext y; rw [Matrix.toLin'_apply]
  have hne : LinearMap.det (Matrix.toLin' (MinvR F ^ n)) ≠ 0 := by
    rw [LinearMap.det_toLin']; intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (Matrix.toLin' (MinvR F ^ n)).continuous_of_finiteDimensional.measurable
  · rw [hfun, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne,
      LinearMap.det_toLin', abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul]

omit [NeZero d] in
lemma zR_neg (x : Fin d → ℤ) : zR (-x) = -zR x := by ext r; simp [zR]

omit [NeZero d] in
/-- Floor uniqueness: `w + x ∈ [0,1)^d` for at most one integer vector `x`. -/
lemma cube_shift_unique {w : Fin d → ℝ} {x x' : Fin d → ℤ} (hx : w + zR x ∈ unitCube)
    (hx' : w + zR x' ∈ unitCube) : x = x' := by
  funext r
  have key : ∀ z : Fin d → ℤ, w + zR z ∈ unitCube → z r = -⌊w r⌋ := fun z hz => by
    have hr := hz r
    simp only [Pi.add_apply, zR] at hr
    have hf : ⌊w r + (z r : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hr.1, by simpa using hr.2⟩
    rw [Int.floor_add_intCast] at hf
    omega
  rw [key x hx, key x' hx']

omit [NeZero d] in
lemma cube_shift_exists (w : Fin d → ℝ) : w + zR (fun r => -⌊w r⌋) ∈ unitCube := fun r => by
  simp only [Pi.add_apply, zR, Int.cast_neg, ← sub_eq_add_neg]
  exact ⟨Int.fract_nonneg (w r), Int.fract_lt_one (w r)⟩

omit [NeZero d] in
/-- **Torus change of variables**: for `ℤ^d`-periodic `f ≥ 0`,
`∫_{[0,1)^d} f(M^{-n} y) dy = ∫_{[0,1)^d} f`. -/
lemma lintegral_cube_MinvR (F : CompatibleSubstFamily d) (n : ℕ) {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hper : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ), f (y + zR m) = f y) :
    ∫⁻ y in unitCube, f (MinvR F ^ n *ᵥ y) = ∫⁻ y in unitCube, f y := by
  set Mi := F.mat ^ n
  set Ni := (F.mat.det • F.mat.adjugate) ^ n
  have hg := MinvR_pow_measurePreserving F n
  set D : Set (Fin d → ℝ) := { z | MR F ^ n *ᵥ z ∈ unitCube }
  have hDm : MeasurableSet D :=
    unitCube_measurable.preimage (Matrix.toLin' (MR F ^ n)).continuous_of_finiteDimensional.measurable
  have hpre : (fun y : Fin d → ℝ => MinvR F ^ n *ᵥ y) ⁻¹' D = unitCube := by
    ext y
    simp only [D, Set.mem_preimage, Set.mem_ofPred_eq, Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow,
      Matrix.one_mulVec]
  -- step 1: change of variables
  have h1 : ∫⁻ y in unitCube, f (MinvR F ^ n *ᵥ y) = ∫⁻ z in D, f z := by
    rw [← hpre]; exact hg.setLIntegral_comp_preimage hDm hf
  rw [h1]
  -- step 2: `D` is another fundamental domain of `ℤ^d`
  have hMz : ∀ (w : Fin d → ℝ) (x : Fin d → ℤ), MR F ^ n *ᵥ (w + zR x) =
      MR F ^ n *ᵥ w + zR (Mi *ᵥ x) := fun w x => by
    rw [Matrix.mulVec_add, MR_pow_eq, map_mulVec_zR]
  let S : (Fin d → ℤ) → Set (Fin d → ℝ) := fun x => unitCube ∩ { w | w + zR x ∈ D }
  have hSm : ∀ x, MeasurableSet (S x) := fun x =>
    unitCube_measurable.inter (hDm.preimage (measurable_id.add measurable_const))
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro x x' hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨-, hw1⟩ ⟨-, hw2⟩
    apply hxx'
    have h1 : MR F ^ n *ᵥ w + zR (Mi *ᵥ x) ∈ unitCube := by rw [← hMz]; exact hw1
    have h2 : MR F ^ n *ᵥ w + zR (Mi *ᵥ x') ∈ unitCube := by rw [← hMz]; exact hw2
    have he := cube_shift_unique h1 h2
    have hNM : Ni * Mi = 1 := int_inv_pow_mul F n
    have := congrArg (fun z => Ni *ᵥ z) he
    simp only [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at this
    exact this
  have hSu : (⋃ x, S x) = unitCube := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, S, D]
    constructor
    · rintro ⟨_, hw, _⟩; exact hw
    · intro hw
      refine ⟨Ni *ᵥ (fun r => -⌊(MR F ^ n *ᵥ w) r⌋), hw, ?_⟩
      rw [hMz, Matrix.mulVec_mulVec, int_pow_mul_inv, Matrix.one_mulVec]
      exact cube_shift_exists _
  -- pieces of `D`
  let P : (Fin d → ℤ) → Set (Fin d → ℝ) := fun x => D ∩ { z | z - zR x ∈ unitCube }
  have hPm : ∀ x, MeasurableSet (P x) := fun x =>
    hDm.inter (unitCube_measurable.preimage (measurable_id.sub measurable_const))
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    intro x x' hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
    apply hxx'
    have e1 : z + zR (-x) ∈ unitCube := by rw [zR_neg, ← sub_eq_add_neg]; exact hz1
    have e2 : z + zR (-x') ∈ unitCube := by rw [zR_neg, ← sub_eq_add_neg]; exact hz2
    have := cube_shift_unique e1 e2
    exact neg_injective this
  have hPu : (⋃ x, P x) = D := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      refine ⟨fun r => ⌊z r⌋, hz, fun r => ?_⟩
      simp only [Pi.sub_apply, zR]
      exact ⟨Int.fract_nonneg (z r), Int.fract_lt_one (z r)⟩
  have hpiece : ∀ x, ∫⁻ z in P x, f z = ∫⁻ w in S x, f w := fun x => by
    have hτ : MeasurePreserving (fun z : Fin d → ℝ => z + (-zR x)) volume volume :=
      measurePreserving_add_right volume (-zR x)
    have hPS : P x = (fun z : Fin d → ℝ => z + (-zR x)) ⁻¹' S x := by
      ext z
      simp only [P, S, D, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, ← sub_eq_add_neg]
      rw [sub_add_cancel]
      exact and_comm
    have hfx : ∀ z, f z = f (z + (-zR x)) := fun z => by
      have := hper (z + -zR x) x
      rw [neg_add_cancel_right] at this
      exact this
    rw [hPS, ← hτ.setLIntegral_comp_preimage (hSm x) hf]
    exact setLIntegral_congr_fun (hτ.measurable (hSm x)) fun z _ => hfx z
  rw [← hPu, lintegral_iUnion hPm hPd]
  simp_rw [hpiece]
  rw [← lintegral_iUnion hSm hSd, hSu]

/-- **Lemma `lem:monotone`** (integral form): `A(Σ^n σ) = A(σ) + ∫_{[0,1)^d} κ_{n,σ}`. -/
theorem volumeA_shift_eq (σ : ℕ → F.ι) (n : ℕ) :
    ENNReal.ofReal (ctx.volumeA (fun k => σ (n + k))) =
      ENNReal.ofReal (ctx.volumeA σ) + ∫⁻ y in unitCube, (ctx.kappa σ n y : ℝ≥0∞) := by
  have hT : Measurable fun y => (ctx.tildeN (fun k => σ (n + k)) y : ℝ≥0∞) :=
    measurable_from_nat.comp (ctx.tildeN_measurable _)
  have hper : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ),
      (ctx.tildeN (fun k => σ (n + k)) (y + zR m) : ℝ≥0∞) = ctx.tildeN (fun k => σ (n + k)) y :=
    fun y m => by rw [show y + zR m = y + fun r => (m r : ℝ) from rfl, ctx.tildeN_periodic]
  have h1 := lintegral_cube_MinvR F n hT hper
  rw [ctx.tildeN_lintegral, ← ctx.volumeA_ofReal] at h1
  rw [← h1]
  simp_rw [ctx.tildeN_shift_eq σ n, Nat.cast_add]
  rw [lintegral_add_left (f := fun y => (ctx.tildeN σ y : ℝ≥0∞))
    (measurable_from_nat.comp (ctx.tildeN_measurable σ)), ctx.tildeN_lintegral,
    ← ctx.volumeA_ofReal]

/-- **Monotonicity**: `A(σ) ≤ A(Σ^n σ)`. -/
theorem volumeA_le_shift (σ : ℕ → F.ι) (n : ℕ) :
    ctx.volumeA σ ≤ ctx.volumeA (fun k => σ (n + k)) := by
  have h := ctx.volumeA_shift_eq σ n
  have hle : ENNReal.ofReal (ctx.volumeA σ) ≤ ENNReal.ofReal (ctx.volumeA (fun k => σ (n + k))) := by
    rw [h]; exact le_self_add
  exact (ENNReal.ofReal_le_ofReal_iff (ctx.volumeA_nonneg _)).mp hle

/-! ### Theorem `thm:noTrap`: meeting intervals of overlaps and their children

An overlap type `o = (i, i', z)` consists of the tiles `[0, v_i)` labelled `i` and
`[ψ z, ψ z + v_{i'})` labelled `i'`; its meeting interval is their intersection. Under a
substitution `s ∈ S` both tiles are inflated by `β` and cut into children; the meeting intervals of
the children partition `β · I(o)` (`lem:overlap`(a)). -/

/-- Left end of the meeting interval `I(o)`. -/
def meetLo (o : OverlapType d) : ℝ := max 0 (psi ctx.v o.2.2)

/-- Right end of the meeting interval `I(o)`. -/
def meetHi (o : OverlapType d) : ℝ := min (ctx.v o.1) (psi ctx.v o.2.2 + ctx.v o.2.1)

lemma meet_nonempty_iff (o : OverlapType d) : ctx.meetLo o < ctx.meetHi o ↔ IsOverlapType ctx.v o := by
  unfold meetLo meetHi IsOverlapType
  have h1 := ctx.hv_pos o.1
  have h2 := ctx.hv_pos o.2.1
  constructor
  · intro h
    have ha := (lt_min_iff.mp (max_lt_iff.mp h).1)
    have hb := (lt_min_iff.mp (max_lt_iff.mp h).2)
    exact ⟨by linarith [hb.2], hb.1⟩
  · rintro ⟨hl, hr⟩
    exact max_lt (lt_min h1 (by linarith)) (lt_min hr (by linarith))

omit [NeZero d] in
/-- The child pair of `o` under `s` determined by prefixes `p ++ [a]` and `p' ++ [b]`. -/
def childType (F : CompatibleSubstFamily d) (o : OverlapType d) (p p' : List (Fin d)) (a b : Fin d) : OverlapType d :=
  (a, b, F.mat *ᵥ o.2.2 + ab p' - ab p)

lemma psi_childType (o : OverlapType d) (p p' : List (Fin d)) (a b : Fin d) :
    psi ctx.v (childType F o p p' a b).2.2 =
      F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum - (p.map ctx.v).sum := by
  simp only [childType, psi_sub, psi_add, psi_mulVec F ctx.v ctx.hv_left, psi_ab_eq_sum]

/-- **Children cover the inflated meeting interval**: every `t ∈ β · I(o)` lies in the meeting
interval of exactly the child pair whose two child tiles contain `t`; that pair is an overlap. -/
lemma child_cover_exists (s : F.ι) (o : OverlapType d) {t : ℝ}
    (hlo : F.beta * ctx.meetLo o ≤ t) (hhi : t < F.beta * ctx.meetHi o) :
    ∃ (p p' : List (Fin d)) (a b : Fin d),
      p ++ [a] <+: (F.subst s).iter 1 o.1 ∧ p' ++ [b] <+: (F.subst s).iter 1 o.2.1 ∧
      (p.map ctx.v).sum ≤ t ∧ t < (p.map ctx.v).sum + ctx.v a ∧
      F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum ≤ t ∧
      t < F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum + ctx.v b := by
  have hβ := ctx.hβ_pos
  unfold meetLo at hlo
  unfold meetHi at hhi
  rw [mul_max_of_nonneg _ _ hβ.le, mul_zero, max_le_iff] at hlo
  rw [mul_min_of_nonneg _ _ hβ.le, lt_min_iff] at hhi
  have hw1 : (((F.subst s).iter 1 o.1).map ctx.v).sum = F.beta * ctx.v o.1 := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F ctx.v ctx.hv_left]
  have hw2 : (((F.subst s).iter 1 o.2.1).map ctx.v).sum = F.beta * ctx.v o.2.1 := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F ctx.v ctx.hv_left]
  obtain ⟨p, a, hp, hp1, hp2⟩ := prefix_cover_exists ctx.v ctx.hv_pos ((F.subst s).iter 1 o.1) 0 t
    hlo.1 (by rw [hw1, zero_add]; exact hhi.1)
  obtain ⟨p', b, hp', hq1, hq2⟩ := prefix_cover_exists ctx.v ctx.hv_pos ((F.subst s).iter 1 o.2.1)
    (F.beta * psi ctx.v o.2.2) t hlo.2 (by rw [hw2, ← mul_add]; exact hhi.2)
  exact ⟨p, p', a, b, hp, hp', by linarith, by linarith, hq1, hq2⟩

/-- The child pair covering `t` is unique. -/
lemma child_cover_unique (s : F.ι) (o : OverlapType d) {t : ℝ}
    {p₁ p₁' p₂ p₂' : List (Fin d)} {a₁ b₁ a₂ b₂ : Fin d}
    (h₁ : p₁ ++ [a₁] <+: (F.subst s).iter 1 o.1) (h₁' : p₁' ++ [b₁] <+: (F.subst s).iter 1 o.2.1)
    (h₂ : p₂ ++ [a₂] <+: (F.subst s).iter 1 o.1) (h₂' : p₂' ++ [b₂] <+: (F.subst s).iter 1 o.2.1)
    (c₁ : (p₁.map ctx.v).sum ≤ t ∧ t < (p₁.map ctx.v).sum + ctx.v a₁)
    (c₁' : F.beta * psi ctx.v o.2.2 + (p₁'.map ctx.v).sum ≤ t ∧
      t < F.beta * psi ctx.v o.2.2 + (p₁'.map ctx.v).sum + ctx.v b₁)
    (c₂ : (p₂.map ctx.v).sum ≤ t ∧ t < (p₂.map ctx.v).sum + ctx.v a₂)
    (c₂' : F.beta * psi ctx.v o.2.2 + (p₂'.map ctx.v).sum ≤ t ∧
      t < F.beta * psi ctx.v o.2.2 + (p₂'.map ctx.v).sum + ctx.v b₂) :
    p₁ = p₂ ∧ a₁ = a₂ ∧ p₁' = p₂' ∧ b₁ = b₂ := by
  obtain ⟨e1, e2⟩ := prefix_cover_unique ctx.v ctx.hv_pos (s0 := 0) (t := t) h₁ h₂
    ⟨by linarith [c₁.1], by linarith [c₁.2]⟩ ⟨by linarith [c₂.1], by linarith [c₂.2]⟩
  obtain ⟨e3, e4⟩ := prefix_cover_unique ctx.v ctx.hv_pos h₁' h₂' c₁' c₂'
  exact ⟨e1, e2, e3, e4⟩

/-- The covering child pair is an overlap type, and `t` (shifted by the first prefix) lies in its
meeting interval. -/
lemma child_cover_overlap (o : OverlapType d) {t : ℝ} {p p' : List (Fin d)} {a b : Fin d}
    (c : (p.map ctx.v).sum ≤ t ∧ t < (p.map ctx.v).sum + ctx.v a)
    (c' : F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum ≤ t ∧
      t < F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum + ctx.v b) :
    ctx.meetLo (childType F o p p' a b) ≤ t - (p.map ctx.v).sum ∧
      t - (p.map ctx.v).sum < ctx.meetHi (childType F o p p' a b) ∧
      IsOverlapType ctx.v (childType F o p p' a b) := by
  have hz := ctx.psi_childType o p p' a b
  have hlo : ctx.meetLo (childType F o p p' a b) ≤ t - (p.map ctx.v).sum := by
    unfold meetLo; rw [hz]
    exact max_le (by linarith [c.1]) (by linarith [c'.1])
  have hhi : t - (p.map ctx.v).sum < ctx.meetHi (childType F o p p' a b) := by
    unfold meetHi; rw [hz]
    exact lt_min (by simp only [childType]; linarith [c.2]) (by simp only [childType]; linarith [c'.2])
  exact ⟨hlo, hhi, (ctx.meet_nonempty_iff _).mp (lt_of_le_of_lt hlo hhi)⟩

/-- `c` is a child of `o` under `s` (an overlapping pair of child tiles). -/
def IsChildOv (s : F.ι) (o c : OverlapType d) : Prop :=
  ∃ (p p' : List (Fin d)) (a b : Fin d), p ++ [a] <+: (F.subst s).iter 1 o.1 ∧
    p' ++ [b] <+: (F.subst s).iter 1 o.2.1 ∧ c = childType F o p p' a b ∧ IsOverlapType ctx.v c

/-- **Descent of a marked point** (`thm:noTrap`, Steps 1–3): a point `x ∈ I(o)` determines the child
whose meeting interval contains `β x`, and the point moves to `β x - ψ(prefix) ∈ I(child)`. -/
lemma descend (s : F.ι) (o : OverlapType d) {x : ℝ} (hx : ctx.meetLo o ≤ x ∧ x < ctx.meetHi o) :
    ∃ (c : OverlapType d) (x' : ℝ), ctx.IsChildOv s o c ∧ ctx.meetLo c ≤ x' ∧ x' < ctx.meetHi c ∧
      ∃ (p : List (Fin d)), x' = F.beta * x - (p.map ctx.v).sum ∧ 0 ≤ (p.map ctx.v).sum := by
  have hβ := ctx.hβ_pos
  obtain ⟨p, p', a, b, hp, hp', c1, c2, c3, c4⟩ := ctx.child_cover_exists s o (t := F.beta * x)
    (mul_le_mul_of_nonneg_left hx.1 hβ.le) (mul_lt_mul_of_pos_left hx.2 hβ)
  obtain ⟨hlo, hhi, hov⟩ := ctx.child_cover_overlap o ⟨c1, c2⟩ ⟨c3, c4⟩
  have hp0 : 0 ≤ (p.map ctx.v).sum := List.sum_nonneg fun y hy => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact (ctx.hv_pos q).le
  exact ⟨_, _, ⟨p, p', a, b, hp, hp', rfl, hov⟩, hlo, hhi, p, rfl, hp0⟩

/-- Every overlap has at least one child under every `s ∈ S` (`overlap_has_child`, re-derived). -/
lemma exists_childOv (s : F.ι) (o : OverlapType d) (ho : IsOverlapType ctx.v o) :
    ∃ c, ctx.IsChildOv s o c := by
  have h := (ctx.meet_nonempty_iff o).mpr ho
  obtain ⟨c, _, hc, _⟩ := ctx.descend s o (x := ctx.meetLo o) ⟨le_rfl, h⟩
  exact ⟨c, hc⟩

/-- Descendants along a word `w = s₁ ⋯ s_k` of substitutions (children of children). -/
def IsDescOv : List F.ι → OverlapType d → OverlapType d → Prop
  | [], o, c => c = o
  | s :: w, o, c => ∃ m, ctx.IsChildOv s o m ∧ IsDescOv w m c

/-- Iterated descent of a marked point along a word: the point is multiplied by `β^{|w|}` and
shifted by a nonnegative amount, and stays in the meeting interval of the descendant. -/
lemma descend_word (w : List F.ι) (o : OverlapType d) {x : ℝ}
    (hx : ctx.meetLo o ≤ x ∧ x < ctx.meetHi o) :
    ∃ (c : OverlapType d) (x' : ℝ), ctx.IsDescOv w o c ∧ ctx.meetLo c ≤ x' ∧ x' < ctx.meetHi c ∧
      x' ≤ F.beta ^ w.length * x := by
  induction w generalizing o x with
  | nil => exact ⟨o, x, rfl, hx.1, hx.2, by simp⟩
  | cons s w ih =>
    obtain ⟨m, y, hm, hy1, hy2, p, rfl, hp0⟩ := ctx.descend s o hx
    obtain ⟨c, x', hc, hc1, hc2, hle⟩ := ih m ⟨hy1, hy2⟩
    refine ⟨c, x', ⟨m, hm, hc⟩, hc1, hc2, ?_⟩
    have hβ := ctx.hβ_pos
    have : F.beta ^ w.length * (F.beta * x - (p.map ctx.v).sum) ≤
        F.beta ^ (w.length + 1) * x := by
      rw [pow_succ]
      nlinarith [pow_pos hβ w.length]
    simpa [List.length_cons] using hle.trans this

/-! ### Theorem `thm:noTrap`, Steps 1–2: exact descent, central children, cycles -/

omit [NeZero d] in
lemma prefix_weight_le (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) {p L : List (Fin d)} {a : Fin d}
    (h : p ++ [a] <+: L) : 0 ≤ (p.map w).sum ∧ (p.map w).sum + w a ≤ (L.map w).sum := by
  refine ⟨List.sum_nonneg fun y hy => ?_, ?_⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact (hw q).le
  · have := sum_prefix_le w (fun i => (hw i).le) h
    simpa [List.map_append, List.sum_append] using this

/-- **Exact descent**: the child's meeting interval, shifted back by `S`, lies in `β · I(o)`. -/
lemma descend_exact (s : F.ι) (o : OverlapType d) {x : ℝ} (hx : ctx.meetLo o ≤ x ∧ x < ctx.meetHi o) :
    ∃ (c : OverlapType d) (S : ℝ), ctx.IsChildOv s o c ∧ 0 ≤ S ∧
      ctx.meetLo c ≤ F.beta * x - S ∧ F.beta * x - S < ctx.meetHi c ∧
      F.beta * ctx.meetLo o ≤ ctx.meetLo c + S ∧ ctx.meetHi c + S ≤ F.beta * ctx.meetHi o := by
  have hβ := ctx.hβ_pos
  obtain ⟨p, p', a, b, hp, hp', c1, c2, c3, c4⟩ := ctx.child_cover_exists s o (t := F.beta * x)
    (mul_le_mul_of_nonneg_left hx.1 hβ.le) (mul_lt_mul_of_pos_left hx.2 hβ)
  obtain ⟨hlo, hhi, hov⟩ := ctx.child_cover_overlap o ⟨c1, c2⟩ ⟨c3, c4⟩
  have hw1 : (((F.subst s).iter 1 o.1).map ctx.v).sum = F.beta * ctx.v o.1 := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F ctx.v ctx.hv_left]
  have hw2 : (((F.subst s).iter 1 o.2.1).map ctx.v).sum = F.beta * ctx.v o.2.1 := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F ctx.v ctx.hv_left]
  obtain ⟨hp0, hp1⟩ := prefix_weight_le ctx.v ctx.hv_pos hp
  obtain ⟨hq0, hq1⟩ := prefix_weight_le ctx.v ctx.hv_pos hp'
  rw [hw1] at hp1; rw [hw2] at hq1
  have hz := ctx.psi_childType o p p' a b
  refine ⟨_, (p.map ctx.v).sum, ⟨p, p', a, b, hp, hp', rfl, hov⟩, hp0, hlo, hhi, ?_, ?_⟩
  · unfold meetLo; rw [hz, mul_max_of_nonneg _ _ hβ.le, mul_zero]
    apply max_le
    · have := le_max_left 0 (F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum - (p.map ctx.v).sum)
      linarith
    · have := le_max_right 0 (F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum - (p.map ctx.v).sum)
      linarith
  · unfold meetHi; rw [hz, mul_min_of_nonneg _ _ hβ.le]
    simp only [childType]
    refine le_min ?_ ?_
    · have := min_le_left (ctx.v a) (F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum -
        (p.map ctx.v).sum + ctx.v b)
      linarith
    · have := min_le_right (ctx.v a) (F.beta * psi ctx.v o.2.2 + (p'.map ctx.v).sum -
        (p.map ctx.v).sum + ctx.v b)
      nlinarith

/-- Exact descent along a word. -/
lemma descend_word_exact (w : List F.ι) (o : OverlapType d) {x : ℝ}
    (hx : ctx.meetLo o ≤ x ∧ x < ctx.meetHi o) :
    ∃ (c : OverlapType d) (S : ℝ), ctx.IsDescOv w o c ∧
      ctx.meetLo c ≤ F.beta ^ w.length * x - S ∧ F.beta ^ w.length * x - S < ctx.meetHi c ∧
      F.beta ^ w.length * ctx.meetLo o ≤ ctx.meetLo c + S ∧
      ctx.meetHi c + S ≤ F.beta ^ w.length * ctx.meetHi o := by
  induction w generalizing o x with
  | nil => exact ⟨o, 0, rfl, by simpa using hx.1, by simpa using hx.2, by simp, by simp⟩
  | cons s w ih =>
    have hβ := ctx.hβ_pos
    obtain ⟨m, S₁, hm, -, hy1, hy2, hlo1, hhi1⟩ := ctx.descend_exact s o hx
    obtain ⟨c, S₂, hc, h1, h2, h3, h4⟩ := ih m ⟨hy1, hy2⟩
    have hβn := pow_pos hβ w.length
    refine ⟨c, S₂ + F.beta ^ w.length * S₁, ⟨m, hm, hc⟩, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]; nlinarith
    · simp only [List.length_cons, pow_succ]; nlinarith
    · simp only [List.length_cons, pow_succ]
      have := mul_le_mul_of_nonneg_left hlo1 hβn.le
      nlinarith
    · simp only [List.length_cons, pow_succ]
      have := mul_le_mul_of_nonneg_left hhi1 hβn.le
      nlinarith

/-- Meeting intervals have length at most `v_max`. -/
lemma meet_length_le (o : OverlapType d) : ctx.meetHi o - ctx.meetLo o ≤ ∑ i, ctx.v i := by
  unfold meetHi meetLo
  have h1 : min (ctx.v o.1) (psi ctx.v o.2.2 + ctx.v o.2.1) ≤ ctx.v o.1 := min_le_left _ _
  have h2 : 0 ≤ max 0 (psi ctx.v o.2.2) := le_max_left _ _
  have h3 : ctx.v o.1 ≤ ∑ i, ctx.v i :=
    Finset.single_le_sum (fun i _ => (ctx.hv_pos i).le) (Finset.mem_univ _)
  linarith

/-- **Step 1 (central child)**: descending the midpoint of `I(o)` along a word with
`β^{|w|} (|I(o)|) > 3 v_max`, the scaled-back meeting interval of the descendant lies strictly
inside `I(o)`, at distance more than `|I(o)|/6` from both ends. -/
lemma central_child (w : List F.ι) (o : OverlapType d) (ho : IsOverlapType ctx.v o)
    (hbig : 3 * ∑ i, ctx.v i < F.beta ^ w.length * (ctx.meetHi o - ctx.meetLo o)) :
    ∃ (c : OverlapType d) (S : ℝ), ctx.IsDescOv w o c ∧ IsOverlapType ctx.v c ∧
      ctx.meetLo o + (ctx.meetHi o - ctx.meetLo o) / 6 <
        (ctx.meetLo c + S) / F.beta ^ w.length ∧
      (ctx.meetHi c + S) / F.beta ^ w.length <
        ctx.meetHi o - (ctx.meetHi o - ctx.meetLo o) / 6 := by
  have hne := (ctx.meet_nonempty_iff o).mpr ho
  set lo := ctx.meetLo o
  set hi := ctx.meetHi o
  set x := (lo + hi) / 2
  have hx : lo ≤ x ∧ x < hi := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  obtain ⟨c, S, hc, h1, h2, -, -⟩ := ctx.descend_word_exact w o hx
  have hL : 0 < F.beta ^ w.length := pow_pos ctx.hβ_pos _
  have hlen := ctx.meet_length_le c
  have hcne : ctx.meetLo c < ctx.meetHi c := lt_of_le_of_lt h1 h2
  have hx' : F.beta ^ w.length * x = (F.beta ^ w.length * lo + F.beta ^ w.length * hi) / 2 := by
    simp only [x]; ring
  have hb' : 3 * ∑ i, ctx.v i < F.beta ^ w.length * hi - F.beta ^ w.length * lo := by
    rw [← mul_sub]; exact hbig
  refine ⟨c, S, hc, (ctx.meet_nonempty_iff c).mp hcne, ?_, ?_⟩
  · rw [lt_div_iff₀ hL, show (lo + (hi - lo) / 6) * F.beta ^ w.length =
      (5 * (F.beta ^ w.length * lo) + F.beta ^ w.length * hi) / 6 by ring]
    linarith
  · rw [div_lt_iff₀ hL, show (hi - (hi - lo) / 6) * F.beta ^ w.length =
      (5 * (F.beta ^ w.length * hi) + F.beta ^ w.length * lo) / 6 by ring]
    linarith

omit [NeZero d] in
/-- **Step 2 (cycle)**: a self-map of a finite nonempty set has a periodic point. -/
lemma exists_periodic_of_mapsTo {α : Type*} [DecidableEq α] (A : Finset α) (hA : A.Nonempty)
    (f : α → α) (hf : ∀ a ∈ A, f a ∈ A) : ∃ a ∈ A, ∃ p, 0 < p ∧ f^[p] a = a := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hall : ∀ k, f^[k] a₀ ∈ A := fun k => by
    induction k with
    | zero => simpa using ha₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hf _ ih
  have hmaps : ∀ k ∈ Finset.range (A.card + 1), f^[k] a₀ ∈ A := fun k _ => hall k
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨f^[k₁] a₀, hall k₁, k₂ - k₁, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show k₂ - k₁ + k₁ = k₂ by omega, ← heq]
  · refine ⟨f^[k₂] a₀, hall k₂, k₁ - k₂, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show k₁ - k₂ + k₂ = k₁ by omega, heq]

/-! ### Theorem `thm:noTrap`, Step 3: nested descents and the fixed point `c*` -/

lemma isDescOv_append (w₁ w₂ : List F.ι) (o c : OverlapType d) :
    ctx.IsDescOv (w₁ ++ w₂) o c ↔ ∃ m, ctx.IsDescOv w₁ o m ∧ ctx.IsDescOv w₂ m c := by
  induction w₁ generalizing o with
  | nil => simp [IsDescOv]
  | cons s w₁ ih =>
    simp only [List.cons_append, IsDescOv]
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨m', h1, h2⟩ := (ih m).mp h
      exact ⟨m', ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨m', ⟨m, hm, h1⟩, h2⟩
      exact ⟨m, hm, (ih m).mpr ⟨m', h1, h2⟩⟩

/-- A descent `o → c` along `w` with shift `S` whose scaled-back meeting interval is nested in `I(o)`. -/
def NestDesc (w : List F.ι) (o c : OverlapType d) (S : ℝ) : Prop :=
  ctx.IsDescOv w o c ∧ F.beta ^ w.length * ctx.meetLo o ≤ ctx.meetLo c + S ∧
    ctx.meetHi c + S ≤ F.beta ^ w.length * ctx.meetHi o

/-- Nested descents compose: `(I(c) + S₂ + Λ₂ S₁)/(Λ₁Λ₂) ⊆ (I(m) + S₁)/Λ₁ ⊆ I(o)`. -/
lemma NestDesc.comp {w₁ w₂ : List F.ι} {o m c : OverlapType d} {S₁ S₂ : ℝ}
    (h₁ : ctx.NestDesc w₁ o m S₁) (h₂ : ctx.NestDesc w₂ m c S₂) :
    ctx.NestDesc (w₁ ++ w₂) o c (S₂ + F.beta ^ w₂.length * S₁) := by
  obtain ⟨d₁, a₁, b₁⟩ := h₁
  obtain ⟨d₂, a₂, b₂⟩ := h₂
  have hβ2 := pow_pos ctx.hβ_pos w₂.length
  refine ⟨(ctx.isDescOv_append w₁ w₂ o c).mpr ⟨m, d₁, d₂⟩, ?_, ?_⟩
  · rw [List.length_append, pow_add]
    have := mul_le_mul_of_nonneg_left a₁ hβ2.le
    nlinarith
  · rw [List.length_append, pow_add]
    have := mul_le_mul_of_nonneg_left b₁ hβ2.le
    nlinarith

/-- **The fixed point `c*`** (Step 3): if a nested self-descent `o → o` with `Λ = β^{|w|} > 1` has its
scaled-back interval at distance more than `η` from both ends of `I(o)`, then `c* = S/(Λ - 1)`
is fixed by `x ↦ (x + S)/Λ` and lies at distance more than `η` from both ends of `I(o)`. -/
lemma fixed_point_interior {w : List F.ι} {o : OverlapType d} {S η : ℝ}
    (hΛ : 1 < F.beta ^ w.length) (hη : 0 ≤ η)
    (hlo : ctx.meetLo o + η < (ctx.meetLo o + S) / F.beta ^ w.length)
    (hhi : (ctx.meetHi o + S) / F.beta ^ w.length < ctx.meetHi o - η) :
    (S / (F.beta ^ w.length - 1) + S) / F.beta ^ w.length = S / (F.beta ^ w.length - 1) ∧
      ctx.meetLo o + η < S / (F.beta ^ w.length - 1) ∧
      S / (F.beta ^ w.length - 1) < ctx.meetHi o - η := by
  set Λ := F.beta ^ w.length
  set lo := ctx.meetLo o
  set hi := ctx.meetHi o
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 0 < Λ - 1 := by linarith
  rw [lt_div_iff₀ hΛ0] at hlo
  rw [div_lt_iff₀ hΛ0] at hhi
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [lt_div_iff₀ hΛ1]; nlinarith
  · rw [div_lt_iff₀ hΛ1]; nlinarith

/-! ### Lemma `lem:prelimB`(c): uniform balancedness of the languages -/

lemma MR_mulVec_u : MR F *ᵥ ctx.u = F.beta • ctx.u := by
  ext i
  simp only [MR, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
  exact ctx.hu_right i

lemma MR_pow_mulVec_u (n : ℕ) : MR F ^ n *ᵥ ctx.u = F.beta ^ n • ctx.u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ctx.MR_mulVec_u, smul_smul, pow_succ']
    congr 1; ring

lemma v_vecMul_MR : ctx.v ᵥ* MR F = F.beta • ctx.v := by
  ext j
  simp only [MR, Matrix.vecMul, dotProduct, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
  exact ctx.hv_left j

lemma v_vecMul_MR_pow (n : ℕ) : ctx.v ᵥ* MR F ^ n = F.beta ^ n • ctx.v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, ctx.v_vecMul_MR, smul_smul, pow_succ]

/-- Every entry of `M^{n₀}` is positive (primitivity, from `hprim`). -/
lemma MR_pow_pos (j k : Fin d) : 0 < (MR F ^ ctx.n₀) j k := by
  obtain ⟨s⟩ := (inferInstance : Nonempty F.ι)
  have hmem := ctx.hprim (fun _ => s) ctx.n₀ le_rfl j k
  have hab := congrFun (segWord_ab F (fun _ => s) 0 ctx.n₀ k) j
  have hcount : 0 < (segWord F (fun _ => s) 0 ctx.n₀ k).count j := List.count_pos_iff.mpr hmem
  rw [MR_pow_eq, Matrix.map_apply]
  have : (F.mat ^ ctx.n₀) j k = (segWord F (fun _ => s) 0 ctx.n₀ k).count j := by
    rw [show ((F.mat ^ ctx.n₀) *ᵥ Pi.single k 1) j = (F.mat ^ ctx.n₀) j k by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]] at hab
    rw [← hab]; rfl
  rw [this]; simp only [eq_intCast, Int.cast_natCast]; exact_mod_cast hcount

/-- **The Perron vector is one-signed**, hence `⟨u, 𝟏⟩ ≠ 0` and `π` is injective on `𝟏^⊥`. -/
lemma u_sum_ne_zero : ∑ i : Fin d, ctx.u i ≠ 0 := by
  set P := MR F ^ ctx.n₀
  set lam := F.beta ^ ctx.n₀
  have hlam : 0 < lam := pow_pos ctx.hβ_pos _
  have hPu : ∀ i, ∑ j, P i j * ctx.u j = lam * ctx.u i := fun i => by
    have := congrFun (ctx.MR_pow_mulVec_u ctx.n₀) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hvP : ∀ j, ∑ i, ctx.v i * P i j = lam * ctx.v j := fun j => by
    have := congrFun (ctx.v_vecMul_MR_pow ctx.n₀) j
    simpa [Matrix.vecMul, dotProduct] using this
  -- `P|u| ≥ λ|u|` row by row
  have hrow : ∀ i, lam * |ctx.u i| ≤ ∑ j, P i j * |ctx.u j| := fun i => by
    have h := Finset.abs_sum_le_sum_abs (fun j => P i j * ctx.u j) Finset.univ
    rw [hPu i, abs_mul, abs_of_pos hlam] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_of_pos (ctx.MR_pow_pos i j : 0 < P i j)]
  -- pairing with `v` forces equality in every row
  have htot : ∑ i, ctx.v i * (∑ j, P i j * |ctx.u j| - lam * |ctx.u i|) = 0 := by
    have e1 : ∑ i, ctx.v i * ∑ j, P i j * |ctx.u j| = ∑ j, lam * ctx.v j * |ctx.u j| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hvP j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, e1]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  have heq : ∀ i, ∑ j, P i j * |ctx.u j| = lam * |ctx.u i| := fun i => by
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ ctx.v k * (∑ j, P k j * |ctx.u j| - lam * |ctx.u k|) :=
      fun k _ => mul_nonneg (ctx.hv_pos k).le (sub_nonneg.mpr (hrow k))
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot i (Finset.mem_univ i)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ctx.hv_pos i).ne'
    · linarith
  -- row `0`: equality in the triangle inequality
  have i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hsum : |∑ j, P i0 j * ctx.u j| = ∑ j, P i0 j * |ctx.u j| := by
    rw [hPu, heq, abs_mul, abs_of_pos hlam]
  have hu0 : ctx.u ≠ 0 := fun h => ctx.huv (by simp [h, psiR])
  intro hzero
  rcases abs_eq_abs.mp (hsum.trans (abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (ctx.MR_pow_pos i0 j).le (abs_nonneg _))).symm) with h | h
  · -- `u ≥ 0`
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ P i0 j * (|ctx.u j| - ctx.u j) := fun j _ =>
      mul_nonneg (ctx.MR_pow_pos i0 j).le (sub_nonneg.mpr (le_abs_self _))
    have h0 : ∑ j, P i0 j * (|ctx.u j| - ctx.u j) = 0 := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, h, sub_self]
    have hpos : ∀ j, 0 ≤ ctx.u j := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (ctx.MR_pow_pos i0 j).ne'
      · rw [sub_eq_zero] at h'; rw [← h']; exact abs_nonneg _
    apply hu0
    funext j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos k).mp hzero j (Finset.mem_univ j)
  · -- `u ≤ 0`
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ P i0 j * (|ctx.u j| + ctx.u j) := fun j _ =>
      mul_nonneg (ctx.MR_pow_pos i0 j).le (by linarith [neg_abs_le (ctx.u j)])
    have h0 : ∑ j, P i0 j * (|ctx.u j| + ctx.u j) = 0 := by
      simp_rw [mul_add]; rw [Finset.sum_add_distrib, h]; ring
    have hneg : ∀ j, ctx.u j ≤ 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (ctx.MR_pow_pos i0 j).ne'
      · linarith [abs_nonneg (ctx.u j)]
    apply hu0
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => neg_nonneg.mpr (hneg k))).mp
      (by rw [Finset.sum_neg_distrib, hzero, neg_zero]) j (Finset.mem_univ j)
    simpa using this

omit [NeZero d] in
lemma ab_app (p q : List (Fin d)) : ab (p ++ q) = ab p + ab q := by
  ext a; simp [ab, List.count_append]

omit [NeZero d] in
lemma ab_cast_add (p q : List (Fin d)) :
    (fun i => (ab (p ++ q) i : ℝ)) = (fun i => (ab p i : ℝ)) + (fun i => (ab q i : ℝ)) := by
  ext i; simp [ab_app]

/-- The constant `max_b ‖π e_b‖` (as a sum of nonnegative terms). -/
def letterBound : ℝ := ∑ b : Fin d, ctx.normH (proj ctx.u ctx.v (fun i => (ab [b] i : ℝ)))

/-- Every prefix (proper or not) of `σ_{[0,n)}(a)` has `‖π l(q)‖ ≤ B + c_e`. -/
lemma prefix_bound_all (σ : ℕ → F.ι) (n : ℕ) (a : Fin d) (q : List (Fin d))
    (hq : q <+: segWord F σ 0 n a) :
    ctx.normH (proj ctx.u ctx.v (fun i => (ab q i : ℝ))) ≤ ctx.c₁ / (1 - ctx.nu) + ctx.letterBound := by
  have hB := prefix_bound F ctx.u ctx.v ctx.normH ctx.hnorm_zero ctx.hnorm_add ctx.hnu0 ctx.hnu1
    ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper
  have hL0 : 0 ≤ ctx.letterBound := Finset.sum_nonneg fun b _ => ctx.hnorm_nonneg _
  rw [segWord_eq_directiveWord] at hq
  set W := directiveWord F (List.ofFn fun k : Fin n => σ (0 + k.val)).reverse a
  by_cases hne : q = W
  · -- the full word: a proper prefix followed by one letter
    have hWne : W ≠ [] := by
      intro h
      set w := (List.ofFn fun k : Fin n => σ (0 + k.val)).reverse
      have hab := directive_word_ab F w a
      rw [show directiveWord F w a = W from rfl, h] at hab
      have h0 : (F.mat ^ w.length) *ᵥ (Pi.single a 1 : Fin d → ℤ) = 0 := by
        rw [← hab]; ext; simp [ab]
      have h1 := congrArg (fun z => ((F.mat.det • F.mat.adjugate) ^ w.length) *ᵥ z) h0
      simp only [Matrix.mulVec_mulVec, int_inv_pow_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have := congrFun h1 a
      simp at this
    obtain ⟨p, c, hpc⟩ : ∃ p c, W = p ++ [c] := ⟨W.dropLast, W.getLast hWne,
      (List.dropLast_append_getLast hWne).symm⟩
    have hp : ctx.normH (proj ctx.u ctx.v (fun i => (ab p i : ℝ))) ≤ ctx.c₁ / (1 - ctx.nu) :=
      hB _ a p (by change p <+: W; rw [hpc]; exact List.prefix_append _ _) (by change p ≠ W; rw [hpc]; simp)
    have hc : ctx.normH (proj ctx.u ctx.v (fun i => (ab [c] i : ℝ))) ≤ ctx.letterBound :=
      Finset.single_le_sum (f := fun b => ctx.normH (proj ctx.u ctx.v (fun i => (ab [b] i : ℝ))))
        (fun b _ => ctx.hnorm_nonneg _) (Finset.mem_univ c)
    rw [hne, hpc, ab_cast_add, proj_add]
    exact (ctx.hnorm_add _ _).trans (add_le_add hp hc)
  · exact (hB _ a q hq hne).trans (le_add_of_nonneg_right hL0)

omit [NeZero d] in
/-- The language `𝓛_σ`: factors of the words `σ_{[0,n)}(a)`. -/
def InLang (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) (x : List (Fin d)) : Prop :=
  ∃ (n : ℕ) (a : Fin d), x <:+: segWord F σ 0 n a

omit [NeZero d] in
lemma sum_count_eq_length (x : List (Fin d)) : ∑ i : Fin d, (x.count i : ℝ) = x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.count_cons, List.length_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, beq_iff_eq, Finset.sum_add_distrib, ih]
    rw [Finset.sum_ite_eq Finset.univ a, if_pos (Finset.mem_univ a)]

/-- A factor of the language has `‖π l(x)‖ ≤ 2 (B + c_e)`. -/
lemma factor_bound (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ctx.normH (proj ctx.u ctx.v (fun i => (ab x i : ℝ))) ≤
      2 * (ctx.c₁ / (1 - ctx.nu) + ctx.letterBound) := by
  obtain ⟨n, a, s, t, hst⟩ := hx
  have h1 : s <+: segWord F σ 0 n a := ⟨x ++ t, by rw [← hst, List.append_assoc]⟩
  have h2 : s ++ x <+: segWord F σ 0 n a := ⟨t, hst⟩
  have b1 := ctx.prefix_bound_all σ n a s h1
  have b2 := ctx.prefix_bound_all σ n a (s ++ x) h2
  have e : proj ctx.u ctx.v (fun i => (ab x i : ℝ)) =
      proj ctx.u ctx.v (fun i => (ab (s ++ x) i : ℝ)) + -proj ctx.u ctx.v (fun i => (ab s i : ℝ)) := by
    rw [ab_cast_add, proj_add]; abel
  rw [e]
  refine (ctx.hnorm_add _ _).trans ?_
  rw [ctx.hnorm_neg]
  linarith

include ctx in
/-- **Lemma `lem:prelimB`(c)**: the languages of all directive sequences `σ ∈ S^ℕ` (in particular of
all shifts `Σ^n σ`) are `C`-balanced with one constant `C`: equal-length factors have letter counts
differing by at most `C`. -/
theorem lang_balanced : ∃ C : ℝ, ∀ (σ : ℕ → F.ι) (x y : List (Fin d)), InLang F σ x → InLang F σ y →
    x.length = y.length → ∀ i : Fin d, |(x.count i : ℝ) - (y.count i : ℝ)| ≤ C := by
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  set K := ctx.c₁ / (1 - ctx.nu) + ctx.letterBound
  have hsu := ctx.u_sum_ne_zero
  have hsu' : 0 < |∑ i : Fin d, ctx.u i| := abs_pos.mpr hsu
  refine ⟨(1 + d * ‖ctx.u‖ / |∑ i : Fin d, ctx.u i|) * (Cc * (4 * K)), ?_⟩
  intro σ x y hx hy hlen k
  set Δ : Fin d → ℝ := (fun i => (ab x i : ℝ)) - (fun i => (ab y i : ℝ))
  have hΔk : Δ k = (x.count k : ℝ) - (y.count k : ℝ) := by simp [Δ, ab]
  rw [← hΔk]
  -- `‖π Δ‖`
  have hpΔ : ctx.normH (proj ctx.u ctx.v Δ) ≤ 4 * K := by
    have bx := ctx.factor_bound σ hx
    have by' := ctx.factor_bound σ hy
    rw [show proj ctx.u ctx.v Δ = proj ctx.u ctx.v (fun i => (ab x i : ℝ)) +
      -proj ctx.u ctx.v (fun i => (ab y i : ℝ)) by rw [ctx.proj_sub']; abel]
    refine (ctx.hnorm_add _ _).trans ?_
    rw [ctx.hnorm_neg]; linarith
  have hpΔn : ‖proj ctx.u ctx.v Δ‖ ≤ Cc * (4 * K) :=
    (hCc _).trans (mul_le_mul_of_nonneg_left hpΔ hCc0)
  -- `Δ ∈ 𝟏^⊥`
  have hsum : ∑ i : Fin d, Δ i = 0 := by
    simp only [Δ, Pi.sub_apply, Finset.sum_sub_distrib]
    have ex := sum_count_eq_length x
    have ey := sum_count_eq_length y
    simp only [ab, Int.cast_natCast]
    rw [ex, ey, hlen, sub_self]
  -- decomposition `Δ = π Δ + t u`
  set t := psiR ctx.v Δ / psiR ctx.v ctx.u
  have hdec : ∀ i, Δ i = proj ctx.u ctx.v Δ i + t * ctx.u i := fun i => by
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]; ring
  have ht : t * ∑ i : Fin d, ctx.u i = -∑ i : Fin d, proj ctx.u ctx.v Δ i := by
    have : ∑ i : Fin d, Δ i = ∑ i : Fin d, proj ctx.u ctx.v Δ i + t * ∑ i : Fin d, ctx.u i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hdec i
    linarith
  have hsumP : |∑ i : Fin d, proj ctx.u ctx.v Δ i| ≤ d * ‖proj ctx.u ctx.v Δ‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |proj ctx.u ctx.v Δ i| ≤ ∑ _i : Fin d, ‖proj ctx.u ctx.v Δ‖ :=
          Finset.sum_le_sum fun i _ => norm_le_pi_norm (proj ctx.u ctx.v Δ) i
      _ = d * ‖proj ctx.u ctx.v Δ‖ := by simp
  have htabs : |t| ≤ d * ‖proj ctx.u ctx.v Δ‖ / |∑ i : Fin d, ctx.u i| := by
    rw [le_div_iff₀ hsu', ← abs_mul, ht, abs_neg]; exact hsumP
  have hk : |Δ k| ≤ ‖proj ctx.u ctx.v Δ‖ + |t| * ‖ctx.u‖ := by
    rw [hdec k]
    refine (abs_add_le _ _).trans (add_le_add (norm_le_pi_norm (proj ctx.u ctx.v Δ) k) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ctx.u k) (abs_nonneg _)
  have hN0 : 0 ≤ ‖proj ctx.u ctx.v Δ‖ := norm_nonneg _
  calc |Δ k| ≤ ‖proj ctx.u ctx.v Δ‖ + |t| * ‖ctx.u‖ := hk
    _ ≤ ‖proj ctx.u ctx.v Δ‖ + d * ‖proj ctx.u ctx.v Δ‖ / |∑ i : Fin d, ctx.u i| * ‖ctx.u‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right htabs (norm_nonneg _)) _
    _ = (1 + d * ‖ctx.u‖ / |∑ i : Fin d, ctx.u i|) * ‖proj ctx.u ctx.v Δ‖ := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpΔn (by positivity)

/-! ### Degree one: the hyperplane `H` and the contraction `Φ = M|_H` -/

/-- `ψ` as a linear functional. -/
def psiLin : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun := psiR ctx.v
  map_add' x y := psiR_add' ctx.v x y
  map_smul' c x := by simp [psiR_smul]

/-- The contracting hyperplane `H = ker ψ`. -/
def Hsub : Submodule ℝ (Fin d → ℝ) := LinearMap.ker ctx.psiLin

lemma mem_Hsub (z : Fin d → ℝ) : z ∈ ctx.Hsub ↔ psiR ctx.v z = 0 := LinearMap.mem_ker

lemma MR_mem_H {z : Fin d → ℝ} (hz : z ∈ ctx.Hsub) : MR F *ᵥ z ∈ ctx.Hsub := by
  rw [mem_Hsub] at hz ⊢; rw [ctx.psiR_MR, hz, mul_zero]

lemma MinvR_mem_H {z : Fin d → ℝ} (hz : z ∈ ctx.Hsub) : MinvR F *ᵥ z ∈ ctx.Hsub := by
  rw [mem_Hsub] at hz ⊢
  have h := ctx.psiR_MinvR_pow 1 z
  rw [pow_one, pow_one, hz] at h
  exact (mul_eq_zero.mp h).resolve_left ctx.hβ_pos.ne'

lemma proj_mem_H (y : Fin d → ℝ) : proj ctx.u ctx.v y ∈ ctx.Hsub :=
  (ctx.mem_Hsub _).mpr (psiR_proj ctx.u ctx.v y ctx.huv)

/-- `Φ = M|_H` as an additive equivalence of `H`. -/
def PhiH : ctx.Hsub ≃+ ctx.Hsub where
  toFun z := ⟨MR F *ᵥ (z : Fin d → ℝ), ctx.MR_mem_H z.2⟩
  invFun z := ⟨MinvR F *ᵥ (z : Fin d → ℝ), ctx.MinvR_mem_H z.2⟩
  left_inv z := Subtype.ext (by
    have h := MinvR_pow_mul_MR_pow F 1
    rw [pow_one, pow_one] at h
    simp only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec])
  right_inv z := Subtype.ext (by
    simp only [Matrix.mulVec_mulVec, MR_mul_MinvR, Matrix.one_mulVec])
  map_add' x y := Subtype.ext (by simp [Matrix.mulVec_add])

lemma PhiH_coe (z : ctx.Hsub) : ((ctx.PhiH z : ctx.Hsub) : Fin d → ℝ) = MR F *ᵥ (z : Fin d → ℝ) := rfl

lemma PhiH_iter_coe (k : ℕ) (z : ctx.Hsub) :
    (((ctx.PhiH : ctx.Hsub → ctx.Hsub)^[k] z : ctx.Hsub) : Fin d → ℝ) = MR F ^ k *ᵥ (z : Fin d → ℝ) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ctx.PhiH_coe, pow_succ, Matrix.mulVec_mulVec]

lemma PhiH_cont : Continuous (ctx.PhiH : ctx.Hsub → ctx.Hsub) :=
  Continuous.subtype_mk ((Matrix.toLin' (MR F)).continuous_of_finiteDimensional.comp
    continuous_subtype_val) _

lemma PhiH_symm_cont : Continuous (ctx.PhiH.symm : ctx.Hsub → ctx.Hsub) :=
  Continuous.subtype_mk ((Matrix.toLin' (MinvR F)).continuous_of_finiteDimensional.comp
    continuous_subtype_val) _

lemma normH_MR_pow (k : ℕ) (z : Fin d → ℝ) (hz : proj ctx.u ctx.v z = z) :
    ctx.normH (MR F ^ k *ᵥ z) ≤ ctx.nu ^ k * ctx.normH z := by
  have e : MR F ^ k *ᵥ z = fun r => ∑ c : Fin d, ((F.mat ^ k) r c : ℝ) * z c := by
    rw [MR_pow_eq]; ext r; simp [Matrix.mulVec, dotProduct]
  rw [e]; exact (contr_pow_fixed F ctx.u ctx.v ctx.normH ctx.hnu0 ctx.hcomm ctx.hcontr k z hz).2

/-- **`Φ` contracts uniformly on balls.** -/
lemma PhiH_contract (r δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ z : ctx.Hsub, ‖z‖ ≤ r → ‖(ctx.PhiH : ctx.Hsub → ctx.Hsub)^[k] z‖ < δ := by
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  obtain ⟨C₂, hC₂0, hC₂⟩ := ctx.hnorm_upper
  set K := C * C₂ * max r 0 + 1
  have hK : 0 < K := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK) ctx.hnu1
  refine ⟨k, fun z hz => ?_⟩
  have h1 : ‖(ctx.PhiH : ctx.Hsub → ctx.Hsub)^[k] z‖ = ‖MR F ^ k *ᵥ (z : Fin d → ℝ)‖ := by
    rw [← ctx.PhiH_iter_coe]; rfl
  rw [h1]
  have hz' : ‖(z : Fin d → ℝ)‖ ≤ max r 0 := (le_of_eq rfl).trans (hz.trans (le_max_left _ _))
  have hnz : ctx.normH (z : Fin d → ℝ) ≤ C₂ * max r 0 :=
    (hC₂ _).trans (mul_le_mul_of_nonneg_left hz' hC₂0)
  have hνk : 0 ≤ ctx.nu ^ k := pow_nonneg ctx.hnu0 k
  calc ‖MR F ^ k *ᵥ (z : Fin d → ℝ)‖ ≤ C * ctx.normH (MR F ^ k *ᵥ (z : Fin d → ℝ)) := hC _
    _ ≤ C * (ctx.nu ^ k * (C₂ * max r 0)) :=
        mul_le_mul_of_nonneg_left ((ctx.normH_MR_pow k _ (by ext r; simp [proj, (ctx.mem_Hsub _).mp z.2])).trans
          (mul_le_mul_of_nonneg_left hnz hνk)) hC0
    _ = ctx.nu ^ k * (C * C₂ * max r 0) := by ring
    _ < δ / K * K := by
        have : C * C₂ * max r 0 < K := by simp only [K]; linarith
        calc ctx.nu ^ k * (C * C₂ * max r 0) ≤ ctx.nu ^ k * K :=
              mul_le_mul_of_nonneg_left this.le hνk
          _ < δ / K * K := mul_lt_mul_of_pos_right hk hK
    _ = δ := div_mul_cancel₀ δ hK.ne'

/-- Subtiles lie in `H`. -/
lemma rauzSubtile_mem_H (σ : ℕ → F.ι) (i : Fin d) {z : Fin d → ℝ}
    (hz : z ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i) : z ∈ ctx.Hsub := by
  rw [mem_Hsub]
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  set V := ∑ r : Fin d, |ctx.v r|
  have hbound : ∀ x : Fin d → ℝ, |psiR ctx.v x| ≤ V * ‖x‖ := fun x => by
    unfold psiR
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x r) (abs_nonneg _)
  by_contra hne
  have hpos : 0 < |psiR ctx.v z| := abs_pos.mpr hne
  obtain ⟨N, -, w, ⟨k, p, -, rfl⟩, hw⟩ := hz (|psiR ctx.v z| / ((V + 1) * (C + 1))) (by positivity) 0
  have hw0 : psiR ctx.v (proj ctx.u ctx.v fun r => (ab p r : ℝ)) = 0 := psiR_proj ctx.u ctx.v _ ctx.huv
  have h1 : |psiR ctx.v z| = |psiR ctx.v (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))| := by
    rw [psiR_sub, hw0, sub_zero]
  have h2 := hbound (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))
  have h3 := hC (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))
  have hV : 0 ≤ V := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hnn := ctx.hnorm_nonneg (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))
  have h4 : |psiR ctx.v z| ≤ V * (C * ctx.normH (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))) := by
    rw [h1]; exact h2.trans (mul_le_mul_of_nonneg_left h3 hV)
  have h5 : V * (C * ctx.normH (z - proj ctx.u ctx.v fun r => (ab p r : ℝ))) <
      |psiR ctx.v z| := by
    have hlt : ctx.normH (z - proj ctx.u ctx.v fun r => (ab p r : ℝ)) <
        |psiR ctx.v z| / ((V + 1) * (C + 1)) := hw
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [mul_nonneg hV hC0, mul_nonneg hV hnn, mul_nonneg hC0 hnn]
  linarith

/-- `γ : ℤ^d → H`, `q ↦ π q`. -/
def gamH : (Fin d → ℤ) →+ ctx.Hsub where
  toFun q := ⟨proj ctx.u ctx.v (zR q), ctx.proj_mem_H _⟩
  map_zero' := Subtype.ext (by
    show proj ctx.u ctx.v (zR 0) = 0
    rw [show zR (0 : Fin d → ℤ) = 0 by ext; simp [zR]]
    simp [proj, psiR])
  map_add' x y := Subtype.ext (by
    show proj ctx.u ctx.v (zR (x + y)) = proj ctx.u ctx.v (zR x) + proj ctx.u ctx.v (zR y)
    rw [show zR (x + y) = zR x + zR y by ext; simp [zR], proj_add])

/-- The height `v : ℤ^d → ℝ`, `q ↦ ψ(q)`. -/
def heightQ : (Fin d → ℤ) →+ ℝ where
  toFun q := psi ctx.v q
  map_zero' := by simp [psi]
  map_add' x y := psi_add ctx.v x y

omit [NeZero d] in
/-- `A = M^L` on `ℤ^d`. -/
def AQ (F : CompatibleSubstFamily d) (L : ℕ) : (Fin d → ℤ) ≃+ (Fin d → ℤ) where
  toFun q := (F.mat ^ L) *ᵥ q
  invFun q := ((F.mat.det • F.mat.adjugate) ^ L) *ᵥ q
  left_inv q := by simp only [Matrix.mulVec_mulVec, int_inv_pow_mul, Matrix.one_mulVec]
  right_inv q := by simp only [Matrix.mulVec_mulVec, int_pow_mul_inv, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add _ _ _

lemma gamH_AQ (L : ℕ) (q : Fin d → ℤ) :
    ((ctx.gamH (AQ F L q) : ctx.Hsub) : Fin d → ℝ) = MR F ^ L *ᵥ ((ctx.gamH q : ctx.Hsub) : Fin d → ℝ) := by
  show proj ctx.u ctx.v (zR ((F.mat ^ L) *ᵥ q)) = MR F ^ L *ᵥ proj ctx.u ctx.v (zR q)
  rw [← ctx.proj_MR_pow, MR_pow_eq, map_mulVec_zR]

lemma heightQ_AQ (L : ℕ) (q : Fin d → ℤ) : ctx.heightQ (AQ F L q) = F.beta ^ L * ctx.heightQ q :=
  ctx.psi_mat_pow L q

/-- Slabs of the lattice are finite. -/
lemma slab_finite (K : ℝ) :
    {q : Fin d → ℤ | ‖ctx.gamH q‖ ≤ K ∧ |ctx.heightQ q| ≤ K}.Finite := by
  set Bz := K + K / |psiR ctx.v ctx.u| * ‖ctx.u‖
  have hsub : {q : Fin d → ℤ | ‖ctx.gamH q‖ ≤ K ∧ |ctx.heightQ q| ≤ K} ⊆
      {x : Fin d → ℤ | ∀ k : Fin d, |(x k : ℝ)| ≤ Bz} := by
    rintro q ⟨h1, h2⟩ k
    have hdec : zR q = proj ctx.u ctx.v (zR q) + (psiR ctx.v (zR q) / psiR ctx.v ctx.u) • ctx.u := by
      ext r; simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hn1 : ‖proj ctx.u ctx.v (zR q)‖ ≤ K := h1
    have hn2 : |psiR ctx.v (zR q)| ≤ K := h2
    have htot : ‖zR q‖ ≤ Bz := by
      rw [hdec]
      refine (norm_add_le _ _).trans (add_le_add hn1 ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hn2 (abs_nonneg _)) (norm_nonneg _)
    exact (norm_le_pi_norm (zR q) k).trans htot
  refine Set.Finite.subset ?_ hsub
  have hfin : ∀ k : Fin d, {z : ℤ | |(z : ℝ)| ≤ Bz}.Finite := fun k => by
    refine (Finset.finite_toSet (Finset.Icc (Int.floor (-Bz)) (Int.ceil Bz))).subset fun z hz => ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    rw [Set.mem_ofPred_eq, abs_le] at hz
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  exact (Set.Finite.pi' fun k => hfin k).subset fun x hx => hx

lemma inj0 (q : Fin d → ℤ) (h1 : ctx.gamH q = 0) (h2 : ctx.heightQ q = 0) : q = 0 := by
  have hq : zR q = 0 := xi_injective ctx.u ctx.v (zR q) (congrArg Subtype.val h1) h2
  funext k; have := congrFun hq k; simpa [zR] using this

lemma height_pos : ∃ q0 : Fin d → ℤ, 0 < ctx.heightQ q0 := by
  refine ⟨fun _ => 1, ?_⟩
  show 0 < psi ctx.v _
  simp only [psi, Int.cast_one, mul_one]
  exact Finset.sum_pos (fun i _ => ctx.hv_pos i) Finset.univ_nonempty

/-! ### The self-replicating tiling of a periodic directive sequence -/

lemma MR_pow_mem_H (L : ℕ) {z : Fin d → ℝ} (hz : z ∈ ctx.Hsub) : MR F ^ L *ᵥ z ∈ ctx.Hsub := by
  induction L with
  | zero => simpa using hz
  | succ L ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact ctx.MR_mem_H ih

lemma MinvR_pow_mem_H (L : ℕ) {z : Fin d → ℝ} (hz : z ∈ ctx.Hsub) : MinvR F ^ L *ᵥ z ∈ ctx.Hsub := by
  induction L with
  | zero => simpa using hz
  | succ L ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact ctx.MinvR_mem_H ih

/-- `Φ_L = M^L|_H`. -/
def PhiHL (L : ℕ) : ctx.Hsub ≃+ ctx.Hsub where
  toFun z := ⟨MR F ^ L *ᵥ (z : Fin d → ℝ), ctx.MR_pow_mem_H L z.2⟩
  invFun z := ⟨MinvR F ^ L *ᵥ (z : Fin d → ℝ), ctx.MinvR_pow_mem_H L z.2⟩
  left_inv z := Subtype.ext (by simp only [Matrix.mulVec_mulVec, MinvR_pow_mul_MR_pow, Matrix.one_mulVec])
  right_inv z := Subtype.ext (by simp only [Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow, Matrix.one_mulVec])
  map_add' x y := Subtype.ext (by simp [Matrix.mulVec_add])

lemma PhiHL_iter_coe (L k : ℕ) (z : ctx.Hsub) :
    (((ctx.PhiHL L : ctx.Hsub → ctx.Hsub)^[k] z : ctx.Hsub) : Fin d → ℝ) =
      MR F ^ (L * k) *ᵥ (z : Fin d → ℝ) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    show MR F ^ (L * k) *ᵥ (MR F ^ L *ᵥ (z : Fin d → ℝ)) = _
    rw [Matrix.mulVec_mulVec, ← pow_add, show L * k + L = L * (k + 1) by ring]

lemma PhiHL_cont (L : ℕ) : Continuous (ctx.PhiHL L : ctx.Hsub → ctx.Hsub) :=
  Continuous.subtype_mk ((Matrix.toLin' (MR F ^ L)).continuous_of_finiteDimensional.comp
    continuous_subtype_val) _

lemma PhiHL_symm_cont (L : ℕ) : Continuous ((ctx.PhiHL L).symm : ctx.Hsub → ctx.Hsub) :=
  Continuous.subtype_mk ((Matrix.toLin' (MinvR F ^ L)).continuous_of_finiteDimensional.comp
    continuous_subtype_val) _

lemma PhiHL_contract (L : ℕ) (hL : 1 ≤ L) (r δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ z : ctx.Hsub, ‖z‖ ≤ r → ‖(ctx.PhiHL L : ctx.Hsub → ctx.Hsub)^[k] z‖ < δ := by
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  obtain ⟨C₂, hC₂0, hC₂⟩ := ctx.hnorm_upper
  set K := C * C₂ * max r 0 + 1
  have hK : 0 < K := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK) ctx.hnu1
  refine ⟨k, fun z hz => ?_⟩
  have h1 : ‖(ctx.PhiHL L : ctx.Hsub → ctx.Hsub)^[k] z‖ = ‖MR F ^ (L * k) *ᵥ (z : Fin d → ℝ)‖ := by
    rw [← ctx.PhiHL_iter_coe]; rfl
  rw [h1]
  have hz' : ‖(z : Fin d → ℝ)‖ ≤ max r 0 := hz.trans (le_max_left _ _)
  have hnz : ctx.normH (z : Fin d → ℝ) ≤ C₂ * max r 0 :=
    (hC₂ _).trans (mul_le_mul_of_nonneg_left hz' hC₂0)
  have hνk : ctx.nu ^ (L * k) ≤ ctx.nu ^ k :=
    pow_le_pow_of_le_one ctx.hnu0 ctx.hnu1.le (by nlinarith)
  have hνk0 : 0 ≤ ctx.nu ^ (L * k) := pow_nonneg ctx.hnu0 _
  calc ‖MR F ^ (L * k) *ᵥ (z : Fin d → ℝ)‖ ≤ C * ctx.normH (MR F ^ (L * k) *ᵥ (z : Fin d → ℝ)) := hC _
    _ ≤ C * (ctx.nu ^ (L * k) * (C₂ * max r 0)) :=
        mul_le_mul_of_nonneg_left ((ctx.normH_MR_pow _ _ (by ext r; simp [proj, (ctx.mem_Hsub _).mp z.2])).trans
          (mul_le_mul_of_nonneg_left hnz hνk0)) hC0
    _ ≤ ctx.nu ^ k * (C * C₂ * max r 0) := by
        have : 0 ≤ C * C₂ * max r 0 := by positivity
        nlinarith
    _ < δ / K * K := by
        have : C * C₂ * max r 0 < K := by simp only [K]; linarith
        calc ctx.nu ^ k * (C * C₂ * max r 0) ≤ ctx.nu ^ k * K :=
              mul_le_mul_of_nonneg_left this.le (pow_nonneg ctx.hnu0 k)
          _ < δ / K * K := mul_lt_mul_of_pos_right hk hK
    _ = δ := div_mul_cancel₀ δ hK.ne'

omit [NeZero d] in
/-- The periodic directive sequence `w^∞`. -/
def perSeq (w : List F.ι) (hw : 0 < w.length) : ℕ → F.ι := fun k => w[k % w.length]'(Nat.mod_lt _ hw)

omit [NeZero d] in
lemma perSeq_shift (w : List F.ι) (hw : 0 < w.length) :
    (fun k => perSeq w hw (w.length + k)) = perSeq w hw := by
  funext k; simp [perSeq, Nat.add_mod_left]

/-- The tiles in `H`. -/
def tileH (σ : ℕ → F.ι) (b : Fin d) : Set ctx.Hsub :=
  Subtype.val ⁻¹' rauzSubtile F σ ctx.u ctx.v ctx.normH b

lemma subtile_compact (σ : ℕ → F.ι) (b : Fin d) :
    IsCompact (rauzSubtile F σ ctx.u ctx.v ctx.normH b) := by
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  refine Metric.isCompact_of_isClosed_isBounded (ctx.subtile_measurable σ b |> fun _ =>
    rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_add b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨C * (ctx.c₁ / (1 - ctx.nu)), fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC z).trans (mul_le_mul_of_nonneg_left (ctx.subtile_bound σ b hz) hC0)⟩

lemma tileH_compact (σ : ℕ → F.ι) (b : Fin d) : IsCompact (ctx.tileH σ b) := by
  have hcl : IsClosed (ctx.Hsub : Set (Fin d → ℝ)) := Submodule.closed_of_finiteDimensional _
  refine Topology.IsInducing.isCompact_preimage' Topology.IsInducing.subtypeVal (ctx.subtile_compact σ b) ?_
  intro z hz
  exact ⟨⟨z, ctx.rauzSubtile_mem_H σ b hz⟩, rfl⟩

omit [NeZero d] in
lemma sum_fin_getElem {α : Type*} (f : α → ℝ) (L : List α) :
    ∑ t : Fin L.length, f L[t] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    show ∑ t : Fin (L.length + 1), f (a :: L)[t] = _
    rw [Fin.sum_univ_succ]; simp [ih]

/-- Edges of the graph-directed set equation of `τ = σ_{[0,L)}`: a parent letter and a position. -/
abbrev EdgeT (σ : ℕ → F.ι) (L : ℕ) := Σ c : Fin d, Fin (segWord F σ 0 L c).length

/-- **The self-replicating tiling of `w^∞`** (data of `Geometry.SelfReplicatingTiling`). -/
def perSRT (w : List F.ι) (hw : 0 < w.length) :
    Foundations.Substitutions.Geometry.SelfReplicatingTiling ctx.Hsub (Fin d)
      (EdgeT (perSeq w hw) w.length) (Fin d → ℤ) where
  letter e := (segWord F (perSeq w hw) 0 w.length e.1)[e.2]
  parent e := e.1
  tile := ctx.tileH (perSeq w hw)
  tile_compact := ctx.tileH_compact (perSeq w hw)
  Φ := ctx.PhiHL w.length
  Φ_cont := ctx.PhiHL_cont w.length
  Φ_cont' := ctx.PhiHL_symm_cont w.length
  Φ_contract := fun r δ hδ => ctx.PhiHL_contract w.length hw r δ hδ
  lam := F.beta ^ w.length
  lam_gt := one_lt_pow₀ ctx.hβ hw.ne'
  γ := ctx.gamH
  v := ctx.heightQ
  dq e := ab ((segWord F (perSeq w hw) 0 w.length e.1).take e.2)
  w := ctx.v
  w_pos := ctx.hv_pos
  pf := fun c => by
    classical
    rw [Finset.sum_filter, Fintype.sum_sigma]
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    rw [sum_fin_getElem ctx.v, ctx.segWord_weight]
  branch_sub := fun e => by
    rintro _ ⟨x, hx, rfl⟩
    show ((ctx.gamH _ + ctx.PhiHL w.length x : ctx.Hsub) : Fin d → ℝ) ∈ rauzSubtile F _ _ _ _ _
    apply (rauzSubtile_set_eq F (perSeq w hw) ctx.u ctx.v ctx.normH ctx.hnorm_cont
      ctx.hnorm_zero ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add
      ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper w.length _ _).mpr
    refine ⟨e.1, (segWord F (perSeq w hw) 0 w.length e.1).take e.2, x, ?_, ?_, ?_⟩
    · have h := List.take_prefix (e.2.val + 1) (segWord F (perSeq w hw) 0 w.length e.1)
      rw [List.take_succ_eq_append_getElem e.2.isLt] at h
      exact h
    · rw [perSeq_shift]; exact hx
    · ext r
      simp only [Pi.add_apply, Submodule.coe_add]
      show (proj ctx.u ctx.v (zR (ab _)) r + (MR F ^ w.length *ᵥ (x : Fin d → ℝ)) r) = _
      rw [MR_pow_eq, add_comm]
      simp [Matrix.mulVec, dotProduct]
      rfl
  tile_sub := fun b => by
    refine ⟨0, fun z hz => Or.inr ?_⟩
    obtain ⟨j, p', x, hp, hx, hz'⟩ := (rauzSubtile_set_eq F (perSeq w hw) ctx.u ctx.v ctx.normH
      ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add
      ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper w.length b z).mp hz
    rw [perSeq_shift] at hx
    have hlt : p'.length < (segWord F (perSeq w hw) 0 w.length j).length := by
      have := hp.length_le; simp at this; omega
    have htake : (segWord F (perSeq w hw) 0 w.length j).take p'.length = p' := by
      obtain ⟨s, hs⟩ := hp
      rw [← hs]; simp
    have hget : (segWord F (perSeq w hw) 0 w.length j)[p'.length] = b := by
      obtain ⟨s, hs⟩ := hp
      simp [← hs]
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨j, ⟨p'.length, hlt⟩⟩, hget, ⟨x, ctx.rauzSubtile_mem_H _ j hx⟩, hx, ?_⟩
    apply Subtype.ext
    show proj ctx.u ctx.v (zR (ab (List.take p'.length _))) + MR F ^ w.length *ᵥ x = z
    rw [htake, hz', MR_pow_eq, add_comm]
    ext r; simp [Matrix.mulVec, dotProduct]
    rfl
  A := AQ F w.length
  A_γ := fun q => Subtype.ext (ctx.gamH_AQ w.length q)
  A_v := fun q => ctx.heightQ_AQ w.length q
  slab := ctx.slab_finite
  inj0 := ctx.inj0
  cover := fun x => by
    obtain ⟨q, b, ⟨h1, h2⟩, hmem⟩ := rauzSubtile_covering F (perSeq w hw) ctx.u ctx.v ctx.hv_pos
      ctx.hv_left ctx.hβ_pos ctx.huv ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_neg
      ctx.hnorm_coercive ctx.hnorm_upper ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr
      ctx.hproper ctx.hprim 0 (x : Fin d → ℝ) ((ctx.mem_Hsub _).mp x.2)
    exact ⟨q, b, h1, by rw [zero_add] at h2; exact h2, hmem⟩
  parent_exists := fun q c h0 h1 => by
    obtain ⟨t, ⟨hΓ, -⟩, -⟩ := dual_partition_iter F ctx.v ctx.hv_pos ctx.hv_left ctx.hβ_pos
      (List.ofFn fun k : Fin w.length => perSeq w hw (0 + k.val)).reverse 0 q c
      (by rw [zero_div]; exact ⟨h0, by rw [zero_add]; exact h1⟩)
    have hW := segWord_eq_directiveWord F (perSeq w hw) 0 w.length c
    have hlen : (List.ofFn fun k : Fin w.length => perSeq w hw (0 + k.val)).reverse.length = w.length := by
      simp
    refine ⟨⟨c, Fin.cast (by rw [hW]) t⟩, rfl, ?_, ?_⟩
    · have := hΓ.1
      show 0 ≤ psi ctx.v ((F.mat ^ w.length) *ᵥ q - ab _)
      simp only [hlen] at this
      convert this using 3
      simp [hW]
    · have := hΓ.2
      show psi ctx.v ((F.mat ^ w.length) *ᵥ q - ab _) < ctx.v _
      simp only [hlen, zero_add] at this
      convert this using 3 <;> simp [hW]
  v_pos := ctx.height_pos

/-! ### Lemma `lem:prelimB`(a): uniform recurrence of the language -/

omit [NeZero d] in
lemma infix_flatMap_of_mem {α β : Type*} (f : α → List β) {L : List α} {a : α} (ha : a ∈ L) :
    f a <:+: L.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  exact ⟨s.flatMap f, t.flatMap f, by simp [List.flatMap_append, List.append_assoc]⟩

include ctx in
/-- **Uniform recurrence**: every factor of `𝓛_σ` occurs in every block `σ_{[0,N)}(b)` for some `N`
independent of `b`. -/
theorem lang_occurs (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ∃ N, ∀ b : Fin d, x <:+: segWord F σ 0 N b := by
  obtain ⟨n, a, hxa⟩ := hx
  refine ⟨n + ctx.n₀, fun b => ?_⟩
  have hmem : a ∈ segWord F σ n ctx.n₀ b := by
    rw [segWord_shift]; exact ctx.hprim (fun k => σ (n + k)) ctx.n₀ le_rfl a b
  rw [segWord_add, zero_add]
  exact hxa.trans (infix_flatMap_of_mem (segWord F σ 0 n) hmem)

include ctx in
/-- Uniform recurrence along every block from a common depth onward. -/
theorem lang_occurs_ge (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ∃ N, ∀ m, N ≤ m → ∀ b : Fin d, x <:+: segWord F σ 0 m b := by
  obtain ⟨n, a, hxa⟩ := hx
  refine ⟨n + ctx.n₀, fun m hm b => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmem : a ∈ segWord F σ n (ctx.n₀ + k) b := by
    rw [segWord_shift]; exact ctx.hprim (fun j => σ (n + j)) (ctx.n₀ + k) (by omega) a b
  rw [show n + ctx.n₀ + k = n + (ctx.n₀ + k) by omega, segWord_add, zero_add]
  exact hxa.trans (infix_flatMap_of_mem (segWord F σ 0 n) hmem)

/-! ## Theorem `thm:noTrap` from degree one

The premise `DegreeOneProducts` (covering degree one of the self-replicating tiling of every
periodic sequence `w^∞`, the Barge–Kwapisz / Ito–Rao input) is carried as an explicit hypothesis. -/

/-! ### Absolute descendants -/

omit [NeZero d] in
lemma prefix_flatMap_decomp {α β : Type*} (f : α → List β) :
    ∀ (L : List α) (P : List β) (c : β), P ++ [c] <+: L.flatMap f →
      ∃ (p : List α) (a : α) (Q : List β), p ++ [a] <+: L ∧ P = p.flatMap f ++ Q ∧ Q ++ [c] <+: f a := by
  intro L
  induction L with
  | nil => intro P c h; simpa using h.length_le
  | cons a L ih =>
    intro P c h
    rw [List.flatMap_cons] at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (f a) (L.flatMap f)) with h1 | h1
    · exact ⟨[], a, P, by simp, by simp, h1⟩
    · rcases (List.prefix_concat_iff.mp h1) with h2 | h2
      · exact ⟨[], a, P, by simp, by simp, by rw [h2]⟩
      · obtain ⟨P'', rfl⟩ := h2
        rw [List.append_assoc, List.prefix_append_right_inj] at h
        obtain ⟨p, a', Q, hp, rfl, hQ⟩ := ih P'' c h
        exact ⟨a :: p, a', Q, by simpa using hp, by simp, hQ⟩

omit [NeZero d] in
lemma prefix_flatMap_assemble {α β : Type*} (f : α → List β) {L p : List α} {a : α} {Q : List β} {c : β}
    (hp : p ++ [a] <+: L) (hQ : Q ++ [c] <+: f a) : p.flatMap f ++ Q ++ [c] <+: L.flatMap f := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨s, hs⟩ := hQ
  refine ⟨s ++ r.flatMap f, ?_⟩
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs]
  simp [List.append_assoc]

omit [NeZero d] in
lemma directiveWord_app (w₁ w₂ : List F.ι) (a : Fin d) :
    directiveWord F (w₁ ++ w₂) a = (directiveWord F w₁ a).flatMap (directiveWord F w₂) := by
  induction w₁ generalizing a with
  | nil => simp [directiveWord]
  | cons s w₁ ih =>
    simp only [List.cons_append, directiveWord, ih, List.flatMap_assoc]

omit [NeZero d] in
lemma ab_singleton (a : Fin d) : ab [a] = Pi.single a 1 := by
  funext r
  by_cases h : r = a
  · subst h; simp [ab]
  · simp [ab, Pi.single_apply, h, List.count_cons, Ne.symm h]

omit [NeZero d] in
lemma ab_flatMap_dw (w : List F.ι) (p : List (Fin d)) :
    ab (p.flatMap (directiveWord F w)) = (F.mat ^ w.length) *ᵥ ab p := by
  induction p with
  | nil =>
    have h0 : ab ([] : List (Fin d)) = 0 := by funext r; simp [ab]
    rw [List.flatMap_nil, h0, Matrix.mulVec_zero]
  | cons a p ih =>
    rw [List.flatMap_cons, ab_app, ih, directive_word_ab, show a :: p = [a] ++ p from rfl, ab_app,
      ab_singleton, Matrix.mulVec_add]

lemma dw_weight (w : List F.ι) (a : Fin d) :
    ((directiveWord F w a).map ctx.v).sum = F.beta ^ w.length * ctx.v a := by
  rw [← psi_ab_eq_sum, directive_word_ab, ctx.psi_mat_pow]
  congr 1
  simp only [psi]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

/-- **Ancestors of overlapping tiles overlap**: two overlapping descendant tiles of the pair `o`
along `w` form a descendant overlap type of `o`. -/
lemma isDescOv_of_abs (w : List F.ι) : ∀ (o : OverlapType d) (P P' : List (Fin d)) (a b : Fin d),
    P ++ [a] <+: directiveWord F w o.1 → P' ++ [b] <+: directiveWord F w o.2.1 →
    IsOverlapType ctx.v (a, b, (F.mat ^ w.length) *ᵥ o.2.2 + ab P' - ab P) →
    ctx.IsDescOv w o (a, b, (F.mat ^ w.length) *ᵥ o.2.2 + ab P' - ab P) := by
  induction w with
  | nil =>
    rintro ⟨x, y, z⟩ P P' a b hP hP' -
    have h1 : P = [] ∧ a = x := by
      have hl := hP.length_le; simp [directiveWord] at hl
      subst hl; simpa [directiveWord] using hP
    have h2 : P' = [] ∧ b = y := by
      have hl := hP'.length_le; simp [directiveWord] at hl
      subst hl; simpa [directiveWord] using hP'
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    show _ = _
    simp [ab]
  | cons s w ih =>
    rintro ⟨x, y, z⟩ P P' a b hP hP' hov
    obtain ⟨p, a1, Q, hp, rfl, hQ⟩ := prefix_flatMap_decomp (directiveWord F w) _ P a hP
    obtain ⟨p', b1, Q', hp', rfl, hQ'⟩ := prefix_flatMap_decomp (directiveWord F w) _ P' b hP'
    set m : OverlapType d := (a1, b1, F.mat *ᵥ z + ab p' - ab p) with hm
    have E : (F.mat ^ (s :: w).length) *ᵥ z + ab (p'.flatMap (directiveWord F w) ++ Q') -
        ab (p.flatMap (directiveWord F w) ++ Q) = (F.mat ^ w.length) *ᵥ m.2.2 + ab Q' - ab Q := by
      rw [ab_app, ab_app, ab_flatMap_dw, ab_flatMap_dw, List.length_cons, pow_succ,
        ← Matrix.mulVec_mulVec]
      simp only [hm, Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
    show ctx.IsDescOv (s :: w) (x, y, z) (a, b, _)
    rw [E] at hov ⊢
    have hβ := pow_pos ctx.hβ_pos w.length
    have wQ := prefix_weight_le ctx.v ctx.hv_pos hQ
    have wQ' := prefix_weight_le ctx.v ctx.hv_pos hQ'
    rw [ctx.dw_weight] at wQ wQ'
    have hψ : psi ctx.v ((F.mat ^ w.length) *ᵥ m.2.2 + ab Q' - ab Q) =
        F.beta ^ w.length * psi ctx.v m.2.2 + (Q'.map ctx.v).sum - (Q.map ctx.v).sum := by
      rw [psi_sub, psi_add, ctx.psi_mat_pow, psi_ab_eq_sum, psi_ab_eq_sum]
    obtain ⟨hov1, hov2⟩ := hov
    rw [hψ] at hov1 hov2
    have hmo : IsOverlapType ctx.v m := by
      constructor
      · have : F.beta ^ w.length * (-ctx.v b1) < F.beta ^ w.length * psi ctx.v m.2.2 := by
          simp only at hov1; nlinarith [wQ.1, wQ'.2]
        exact lt_of_mul_lt_mul_left this hβ.le
      · have : F.beta ^ w.length * psi ctx.v m.2.2 < F.beta ^ w.length * ctx.v a1 := by
          nlinarith [wQ.2, wQ'.1]
        exact lt_of_mul_lt_mul_left this hβ.le
    refine ⟨m, ⟨p, p', a1, b1, hp, hp', rfl, hmo⟩, ?_⟩
    exact ih m Q Q' a b hQ hQ' ⟨by rw [hψ]; exact hov1, by rw [hψ]; exact hov2⟩

/-- Absolute prefixes of a descendant. -/
lemma abs_of_isDescOv (w : List F.ι) : ∀ (o c : OverlapType d), ctx.IsDescOv w o c →
    ∃ P P' : List (Fin d), P ++ [c.1] <+: directiveWord F w o.1 ∧
      P' ++ [c.2.1] <+: directiveWord F w o.2.1 ∧
      c.2.2 = (F.mat ^ w.length) *ᵥ o.2.2 + ab P' - ab P := by
  induction w with
  | nil =>
    rintro o c (rfl : c = o)
    exact ⟨[], [], by simp [directiveWord], by simp [directiveWord], by funext r; simp [ab]⟩
  | cons s w ih =>
    rintro o c ⟨m, ⟨p, p', a, b, hp, hp', rfl, -⟩, hmc⟩
    obtain ⟨Q, Q', hQ, hQ', hc⟩ := ih _ c hmc
    refine ⟨p.flatMap (directiveWord F w) ++ Q, p'.flatMap (directiveWord F w) ++ Q',
      prefix_flatMap_assemble _ hp hQ, prefix_flatMap_assemble _ hp' hQ', ?_⟩
    rw [hc, ab_app, ab_app, ab_flatMap_dw, ab_flatMap_dw, List.length_cons, pow_succ,
      ← Matrix.mulVec_mulVec]
    simp only [childType, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel

omit [NeZero d] in
/-- Powers `w^n` of a word (application order). -/
def wpow (w : List F.ι) : ℕ → List F.ι
  | 0 => []
  | n + 1 => wpow w n ++ w

omit [NeZero d] in
lemma wpow_comm (w : List F.ι) (n : ℕ) : wpow w n ++ w = w ++ wpow w n := by
  induction n with
  | zero => simp [wpow]
  | succ n ih =>
    show (wpow w n ++ w) ++ w = w ++ (wpow w n ++ w)
    conv_lhs => rw [ih]
    rw [List.append_assoc]

omit [NeZero d] in
lemma wpow_length (w : List F.ι) (n : ℕ) : (wpow w n).length = n * w.length := by
  induction n with
  | zero => simp [wpow]
  | succ n ih => rw [wpow, List.length_append, ih]; ring

lemma closed_wpow (w : List F.ι) (A : Set (OverlapType d))
    (hcl : ∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A) :
    ∀ n, ∀ o ∈ A, ∀ c, ctx.IsDescOv (wpow w n) o c → c ∈ A := by
  intro n
  induction n with
  | zero => rintro o ho c (rfl : c = o); exact ho
  | succ n ih =>
    intro o ho c h
    obtain ⟨m, h1, h2⟩ := (ctx.isDescOv_append (wpow w n) w o c).mp h
    exact hcl m (ih o ho m h1) c h2

omit [NeZero d] in
lemma perSeq_shift_mul (w : List F.ι) (hw : 0 < w.length) (n : ℕ) :
    (fun k => perSeq w hw (n * w.length + k)) = perSeq w hw := by
  funext k; simp only [perSeq]; congr 1; rw [Nat.add_comm, Nat.add_mul_mod_self_right]

omit [NeZero d] in
lemma segWord_perSeq_rev (w : List F.ι) (hw : 0 < w.reverse.length) (n : ℕ) (a : Fin d) :
    segWord F (perSeq w.reverse hw) 0 (n * w.length) a = directiveWord F (wpow w n) a := by
  have base : ∀ b, segWord F (perSeq w.reverse hw) 0 w.length b = directiveWord F w b := by
    intro b
    rw [segWord_eq_directiveWord]
    congr 1
    have : List.ofFn (fun k : Fin w.length => perSeq w.reverse hw (0 + k.val)) = w.reverse := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_ofFn, zero_add, perSeq]
      congr 1
      exact Nat.mod_eq_of_lt (by simpa using h1)
    rw [this, List.reverse_reverse]
  induction n generalizing a with
  | zero => simp [segWord, wpow, directiveWord]
  | succ n ih =>
    rw [show (n + 1) * w.length = n * w.length + w.length by ring, segWord_add, zero_add,
      segWord_shift]
    have hsh := perSeq_shift_mul w.reverse hw n
    rw [List.length_reverse] at hsh
    rw [hsh, base, wpow, wpow_comm, directiveWord_app]
    congr 1; funext b; exact ih b

/-! ### Step 4: a common phase for a trap (compactness) -/

lemma projZ_add (a b : Fin d → ℤ) :
    proj ctx.u ctx.v (zR (a + b)) = proj ctx.u ctx.v (zR a) + proj ctx.u ctx.v (zR b) :=
  congrArg Subtype.val (ctx.gamH.map_add a b)

lemma projZ_sub (a b : Fin d → ℤ) :
    proj ctx.u ctx.v (zR (a - b)) = proj ctx.u ctx.v (zR a) - proj ctx.u ctx.v (zR b) :=
  congrArg Subtype.val (ctx.gamH.map_sub a b)

lemma projZ_matpow (N : ℕ) (q : Fin d → ℤ) :
    proj ctx.u ctx.v (zR ((F.mat ^ N) *ᵥ q)) = MR F ^ N *ᵥ proj ctx.u ctx.v (zR q) :=
  ctx.gamH_AQ N q

/-- **Step 4** (a common phase): a nonempty finite closed set of overlap types contains a type
`o = (x, y, z)` and a point `ξ` with `ξ ∈ R_x` and `ξ + π z ∈ R_y`, for the subtiles of `w^∞`. -/
lemma trap_phase (w : List F.ι) (hw : 0 < w.reverse.length) (A : Finset (OverlapType d))
    (hA : A.Nonempty) (hov : ∀ o ∈ A, IsOverlapType ctx.v o)
    (hcl : ∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A) :
    ∃ o ∈ A, ∃ ξ : Fin d → ℝ, ξ ∈ rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH o.1 ∧
      ξ + proj ctx.u ctx.v (zR o.2.2) ∈
        rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH o.2.1 := by
  classical
  set σ := perSeq w.reverse hw
  set L := w.length
  have hL : 1 ≤ L := by have := hw; rw [List.length_reverse] at this; exact this
  obtain ⟨o0, ho0⟩ := hA
  have hcl' := ctx.closed_wpow w (A : Set (OverlapType d)) hcl
  have hdesc : ∀ n : ℕ, ∃ c ∈ A, ∃ P P' : List (Fin d),
      P ++ [c.1] <+: segWord F σ 0 (n * L) o0.1 ∧ P' ++ [c.2.1] <+: segWord F σ 0 (n * L) o0.2.1 ∧
      c.2.2 = (F.mat ^ (n * L)) *ᵥ o0.2.2 + ab P' - ab P := by
    intro n
    have hne := (ctx.meet_nonempty_iff o0).mpr (hov o0 ho0)
    obtain ⟨c, -, hc, -⟩ := ctx.descend_word (wpow w n) o0 (x := ctx.meetLo o0) ⟨le_rfl, hne⟩
    obtain ⟨P, P', h1, h2, h3⟩ := ctx.abs_of_isDescOv _ o0 c hc
    refine ⟨c, hcl' n o0 ho0 c hc, P, P', ?_, ?_, ?_⟩
    · rw [segWord_perSeq_rev]; exact h1
    · rw [segWord_perSeq_rev]; exact h2
    · rw [h3, wpow_length]
  choose c hcA P P' hP hP' hc using hdesc
  set ζ : ℕ → Fin d → ℝ := fun n => proj ctx.u ctx.v (zR (ab (P n))) with hζdef
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  have hζmem : ∀ n, ζ n ∈ approxSubtile F σ ctx.u ctx.v (n * L) (c n).1 :=
    fun n => ⟨o0.1, P n, hP n, rfl⟩
  have hζ'mem : ∀ n, proj ctx.u ctx.v (zR (ab (P' n))) ∈
      approxSubtile F σ ctx.u ctx.v (n * L) (c n).2.1 := fun n => ⟨o0.2.1, P' n, hP' n, rfl⟩
  have hζb : ∀ n, ζ n ∈ Metric.closedBall (0 : Fin d → ℝ) (C * (ctx.c₁ / (1 - ctx.nu))) := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC _).trans (mul_le_mul_of_nonneg_left (approxSubtile_subset_ball F σ ctx.u ctx.v
      ctx.normH ctx.hnorm_zero ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr
      ctx.hproper _ _ _ (hζmem n)) hC0)
  have hK : IsCompact ((A : Set (OverlapType d)) ×ˢ
      Metric.closedBall (0 : Fin d → ℝ) (C * (ctx.c₁ / (1 - ctx.nu)))) :=
    A.finite_toSet.isCompact.prod (isCompact_closedBall _ _)
  obtain ⟨⟨o, ξ⟩, ⟨hoA, -⟩, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (c n, ζ n)) (fun n => ⟨hcA n, hζb n⟩)
  have h1 : Filter.Tendsto (fun k => c (φ k)) Filter.atTop (nhds o) :=
    (continuous_fst.tendsto _).comp hlim
  have hc_ev : ∀ᶠ k in Filter.atTop, c (φ k) = o :=
    h1 ((isOpen_discrete {o}).mem_nhds (Set.mem_singleton o))
  have hζlim : Filter.Tendsto (fun k => ζ (φ k)) Filter.atTop (nhds ξ) :=
    (continuous_snd.tendsto _).comp hlim
  have hnormlim : Filter.Tendsto (fun k => ctx.normH (ξ - ζ (φ k))) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun k => ξ - ζ (φ k)) Filter.atTop (nhds (ξ - ξ)) :=
      tendsto_const_nhds.sub hζlim
    rw [sub_self] at h2
    have := (ctx.hnorm_cont.tendsto 0).comp h2
    rwa [ctx.hnorm_zero] at this
  have hNk : ∀ k, k ≤ φ k * L := fun k => (hφ.id_le k).trans (Nat.le_mul_of_pos_right _ hL)
  have hνlim : Filter.Tendsto (fun k => ctx.nu ^ (φ k * L) * ctx.normH (proj ctx.u ctx.v (zR o0.2.2)))
      Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun k => φ k * L) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hNk Filter.tendsto_id
    have h4 := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).comp h3).mul_const
      (ctx.normH (proj ctx.u ctx.v (zR o0.2.2)))
    rwa [zero_mul] at h4
  refine ⟨o, hoA, ξ, ?_, ?_⟩
  · intro ε hε N₀
    obtain ⟨k, hk1, hk2, hk3⟩ := (hc_ev.and ((hnormlim.eventually (gt_mem_nhds hε)).and
      (Filter.eventually_ge_atTop N₀))).exists
    refine ⟨φ k * L, (hk3.trans (hNk k)), ζ (φ k), ?_, hk2⟩
    have := hζmem (φ k); rwa [hk1] at this
  · intro ε hε N₀
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hc_ev.and ((hnormlim.eventually (gt_mem_nhds hε2)).and
      ((hνlim.eventually (gt_mem_nhds hε2)).and (Filter.eventually_ge_atTop N₀)))).exists
    refine ⟨φ k * L, (hk4.trans (hNk k)), proj ctx.u ctx.v (zR (ab (P' (φ k)))), ?_, ?_⟩
    · have := hζ'mem (φ k); rwa [hk1] at this
    · have hz : o.2.2 = (F.mat ^ (φ k * L)) *ᵥ o0.2.2 + ab (P' (φ k)) - ab (P (φ k)) := by
        rw [← hk1]; exact hc (φ k)
      have hab : ab (P' (φ k)) = o.2.2 - (F.mat ^ (φ k * L)) *ᵥ o0.2.2 + ab (P (φ k)) := by
        rw [hz]; abel
      have hid : ξ + proj ctx.u ctx.v (zR o.2.2) - proj ctx.u ctx.v (zR (ab (P' (φ k)))) =
          (ξ - ζ (φ k)) + MR F ^ (φ k * L) *ᵥ proj ctx.u ctx.v (zR o0.2.2) := by
        rw [hab, ctx.projZ_add, ctx.projZ_sub, ctx.projZ_matpow, hζdef]
        abel
      rw [hid]
      calc ctx.normH ((ξ - ζ (φ k)) + MR F ^ (φ k * L) *ᵥ proj ctx.u ctx.v (zR o0.2.2))
          ≤ ctx.normH (ξ - ζ (φ k)) + ctx.normH (MR F ^ (φ k * L) *ᵥ proj ctx.u ctx.v (zR o0.2.2)) :=
            ctx.hnorm_add _ _
        _ ≤ ctx.normH (ξ - ζ (φ k)) + ctx.nu ^ (φ k * L) * ctx.normH (proj ctx.u ctx.v (zR o0.2.2)) :=
            add_le_add_right (ctx.normH_MR_pow _ _ (proj_idem _ _ _)) _
        _ < ε / 2 + ε / 2 := add_lt_add hk2 hk3
        _ = ε := by ring

/-! ### Density of `π ℤ^d` in `H` (from the contraction of `M` on `H`) -/

lemma proj_of_psi_zero {h : Fin d → ℝ} (hh : psiR ctx.v h = 0) : proj ctx.u ctx.v h = h := by
  ext r; simp [proj, hh]

/-- **Quantitative density**: lattice points approximate any phase with height in a window of a
fixed size `R(ε)`. -/
lemma lattice_dense (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧ ∀ h : Fin d → ℝ, psiR ctx.v h = 0 →
    ∀ a : ℝ, ∃ q : Fin d → ℤ, ctx.normH (proj ctx.u ctx.v (zR q) - h) < ε ∧
      |psi ctx.v q - a| ≤ R := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := ctx.hnorm_upper
  set V := ∑ r : Fin d, |ctx.v r| with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg fun r _ => abs_nonneg _
  set K := C₂ * (1 + V / |psiR ctx.v ctx.u| * ‖ctx.u‖) + 1 with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hK) ctx.hnu1
  refine ⟨F.beta ^ m * V, mul_nonneg (pow_pos ctx.hβ_pos m).le hV, fun h hh a => ?_⟩
  set y := h + a • ctx.ubar with hy
  set c := MinvR F ^ m *ᵥ y with hc
  set k' : Fin d → ℤ := fun i => ⌊c i⌋ with hk'
  set r : Fin d → ℝ := c - zR k' with hr
  have hr01 : ∀ i, 0 ≤ r i ∧ r i < 1 := fun i => by
    simp only [hr, Pi.sub_apply, zR, hk']
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (c i)]⟩
  have hrn : ‖r‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hr01 i).1], (hr01 i).2.le⟩
  have hψr : |psiR ctx.v r| ≤ V := by
    unfold psiR
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have : |r i| ≤ 1 := abs_le.mpr ⟨by linarith [(hr01 i).1], (hr01 i).2.le⟩
    nlinarith [abs_nonneg (ctx.v i), abs_nonneg (r i)]
  have hzq : zR ((F.mat ^ m) *ᵥ k') = y - MR F ^ m *ᵥ r := by
    rw [← map_mulVec_zR, ← MR_pow_eq]
    have : zR k' = c - r := by simp [hr]
    rw [this, Matrix.mulVec_sub, hc, Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow, Matrix.one_mulVec]
  have hpy : proj ctx.u ctx.v y = h := by
    rw [hy, ctx.proj_add_smul_ubar, ctx.proj_of_psi_zero hh]
  have hψy : psiR ctx.v y = a := by rw [hy, ctx.psiR_add_smul_ubar, hh, zero_add]
  refine ⟨(F.mat ^ m) *ᵥ k', ?_, ?_⟩
  · rw [hzq, ctx.proj_sub', hpy, ctx.proj_MR_pow, sub_sub_cancel_left, ctx.hnorm_neg]
    have hpr : ‖proj ctx.u ctx.v r‖ ≤ 1 + V / |psiR ctx.v ctx.u| * ‖ctx.u‖ := by
      unfold proj
      refine (norm_sub_le _ _).trans (add_le_add hrn ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hψr (abs_nonneg _)) (norm_nonneg _)
    calc ctx.normH (MR F ^ m *ᵥ proj ctx.u ctx.v r)
        ≤ ctx.nu ^ m * ctx.normH (proj ctx.u ctx.v r) := ctx.normH_MR_pow _ _ (proj_idem _ _ _)
      _ ≤ ctx.nu ^ m * K := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ctx.hnu0 m)
          calc ctx.normH (proj ctx.u ctx.v r) ≤ C₂ * ‖proj ctx.u ctx.v r‖ := hC₂ _
            _ ≤ C₂ * (1 + V / |psiR ctx.v ctx.u| * ‖ctx.u‖) := mul_le_mul_of_nonneg_left hpr hC₂0
            _ ≤ K := by simp only [hKdef]; linarith
      _ < ε / K * K := mul_lt_mul_of_pos_right hm hK
      _ = ε := div_mul_cancel₀ ε hK.ne'
  · show |psiR ctx.v (zR ((F.mat ^ m) *ᵥ k')) - a| ≤ _
    rw [hzq, psiR_sub, ctx.psiR_MR_pow, hψy, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_pos (pow_pos ctx.hβ_pos m)]
    exact mul_le_mul_of_nonneg_left hψr (pow_pos ctx.hβ_pos m).le

lemma gamH_dense : Dense (Set.range ctx.gamH) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  obtain ⟨R, -, hR⟩ := ctx.lattice_dense (ε / (C + 1)) (by positivity)
  obtain ⟨q, hq, -⟩ := hR (z : Fin d → ℝ) ((ctx.mem_Hsub _).mp z.2) 0
  refine ⟨ctx.gamH q, ?_, q, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  show ‖((ctx.gamH q : ctx.Hsub) : Fin d → ℝ) - z‖ < ε
  have h1 := hC (proj ctx.u ctx.v (zR q) - z)
  calc ‖((ctx.gamH q : ctx.Hsub) : Fin d → ℝ) - z‖ ≤ C * ctx.normH (proj ctx.u ctx.v (zR q) - z) := h1
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hq.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- The presentation (edge words) of the self-replicating tiling `perSRT`. -/
def perPres (w : List F.ι) (hw : 0 < w.length) : (ctx.perSRT w hw).Presentation where
  word c := List.ofFn (fun t : Fin (segWord F (perSeq w hw) 0 w.length c).length =>
    (⟨c, t⟩ : EdgeT (perSeq w hw) w.length))
  mem_word c e := by
    constructor
    · intro he
      obtain ⟨t, rfl⟩ := (List.mem_ofFn).mp he
      rfl
    · intro he
      obtain ⟨c', t⟩ := e
      have hc : c' = c := he
      subst hc
      exact (List.mem_ofFn).mpr ⟨t, rfl⟩
  nodup c := List.nodup_ofFn_ofInjective fun t t' h => by
    simpa using h
  digit c i hi := by
    simp only [List.getElem_ofFn]
    show psi ctx.v (ab ((segWord F (perSeq w hw) 0 w.length c).take i)) = _
    rw [psi_ab_eq_sum]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
      rfl

/-! ### Step 5: the trap double-covers a dense set, against degree one -/

/-- **The degree-one premise** (Barge–Kwapisz / Ito–Rao for the products `w̄`): the self-replicating
tiling of every periodic sequence `w^∞` has covering degree one. -/
def DegreeOneProducts : Prop :=
  ∀ (w : List F.ι) (hw : 0 < w.length), (ctx.perSRT w hw).genericDegree = 1

lemma subtile_child_mem (w : List F.ι) (hw : 0 < w.reverse.length) (n : ℕ) {P : List (Fin d)}
    {a j : Fin d} (hP : P ++ [a] <+: segWord F (perSeq w.reverse hw) 0 (n * w.length) j)
    {ξ : Fin d → ℝ} (hξ : ξ ∈ rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH j) :
    MR F ^ (n * w.length) *ᵥ ξ + proj ctx.u ctx.v (zR (ab P)) ∈
      rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH a := by
  have hsh := perSeq_shift_mul w.reverse hw n
  rw [List.length_reverse] at hsh
  apply (rauzSubtile_set_eq F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH ctx.hnorm_cont
    ctx.hnorm_zero ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add
    ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper (n * w.length) _ _).mpr
  refine ⟨j, P, ξ, hP, by rw [hsh]; exact hξ, ?_⟩
  ext r
  simp only [Pi.add_apply, MR_pow_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
  rfl

/-- **Double cover**: at phase `-M^{nL} ξ` every position of `Λⁿ I(o)` is covered by two distinct
window tiles, so the closed ambient count is at least two. -/
lemma trap_double (w : List F.ι) (hw : 0 < w.reverse.length) (A : Set (OverlapType d))
    (hnc : ∀ o ∈ A, ¬ IsCoincidence o) (hcl : ∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A)
    {o : OverlapType d} (hoA : o ∈ A) {ξ : Fin d → ℝ} (n : ℕ)
    (hξ1 : ξ ∈ rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH o.1)
    (hξ2 : ξ + proj ctx.u ctx.v (zR o.2.2) ∈ rauzSubtile F (perSeq w.reverse hw) ctx.u ctx.v ctx.normH o.2.1)
    (hξH : MR F ^ (n * w.length) *ᵥ ξ ∈ ctx.Hsub) (t : ℝ)
    (ht1 : F.beta ^ (n * w.length) * ctx.meetLo o ≤ t) (ht2 : t < F.beta ^ (n * w.length) * ctx.meetHi o) :
    2 ≤ (ctx.perSRT w.reverse hw).cC (⟨MR F ^ (n * w.length) *ᵥ ξ, hξH⟩, -t) := by
  classical
  set σ := perSeq w.reverse hw
  set N := n * w.length
  set Λ := F.beta ^ N
  have hΛ : 0 < Λ := pow_pos ctx.hβ_pos N
  obtain ⟨x, y, z⟩ := o
  have hlo0 : 0 ≤ ctx.meetLo (x, y, z) := le_max_left _ _
  have hlo1 : psi ctx.v z ≤ ctx.meetLo (x, y, z) := le_max_right _ _
  have hhi0 : ctx.meetHi (x, y, z) ≤ ctx.v x := min_le_left _ _
  have hhi1 : ctx.meetHi (x, y, z) ≤ psi ctx.v z + ctx.v y := min_le_right _ _
  -- the first tile
  obtain ⟨P, a, hP, hPa, hPb⟩ := prefix_cover_exists ctx.v ctx.hv_pos (segWord F σ 0 N x) 0 t
    (by nlinarith) (by rw [ctx.segWord_weight, zero_add]; nlinarith)
  -- the second tile
  obtain ⟨P', b, hP', hP'a, hP'b⟩ := prefix_cover_exists ctx.v ctx.hv_pos (segWord F σ 0 N y)
    (Λ * psi ctx.v z) t (by nlinarith) (by rw [ctx.segWord_weight]; nlinarith)
  set l₁ : Fin d → ℤ := ab P
  set l₂ : Fin d → ℤ := (F.mat ^ N) *ᵥ z + ab P'
  have hψ1 : psi ctx.v l₁ = (P.map ctx.v).sum := psi_ab_eq_sum _ _
  have hψ2 : psi ctx.v l₂ = Λ * psi ctx.v z + (P'.map ctx.v).sum := by
    simp only [l₂]; rw [psi_add, ctx.psi_mat_pow, psi_ab_eq_sum]
  have hmem : ∀ (l : Fin d → ℤ) (i : Fin d),
      MR F ^ N *ᵥ ξ + proj ctx.u ctx.v (zR l) ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i →
      psi ctx.v l ≤ t → t ≤ psi ctx.v l + ctx.v i →
      (-l, i) ∈ (ctx.perSRT w.reverse hw).prismC (⟨MR F ^ N *ᵥ ξ, hξH⟩, -t) := by
    intro l i h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · change (((⟨MR F ^ N *ᵥ ξ, hξH⟩ : ctx.Hsub) - ctx.gamH (-l) : ctx.Hsub) : Fin d → ℝ) ∈
        rauzSubtile F σ ctx.u ctx.v ctx.normH i
      rw [map_neg, sub_neg_eq_add]
      exact h1
    · show -t ≤ ctx.heightQ (-l)
      rw [map_neg]; show -t ≤ -psi ctx.v l; linarith
    · show ctx.heightQ (-l) ≤ -t + ctx.v i
      rw [map_neg]; show -psi ctx.v l ≤ -t + ctx.v i; linarith
  have m1 : (-l₁, a) ∈ (ctx.perSRT w.reverse hw).prismC (⟨MR F ^ N *ᵥ ξ, hξH⟩, -t) :=
    hmem l₁ a (ctx.subtile_child_mem w hw n hP hξ1) (by rw [hψ1]; linarith)
      (by rw [hψ1]; linarith)
  have m2 : (-l₂, b) ∈ (ctx.perSRT w.reverse hw).prismC (⟨MR F ^ N *ᵥ ξ, hξH⟩, -t) := by
    refine hmem l₂ b ?_ (by rw [hψ2]; linarith) (by rw [hψ2]; linarith)
    have := ctx.subtile_child_mem w hw n hP' hξ2
    convert this using 1
    simp only [l₂]
    rw [ctx.projZ_add, ctx.projZ_matpow, Matrix.mulVec_add]
    abel
  have hne : (-l₁, a) ≠ (-l₂, b) := by
    intro heq
    have hl : l₁ = l₂ := neg_injective (congrArg Prod.fst heq)
    have hab : a = b := congrArg Prod.snd heq
    set c : OverlapType d := (a, b, (F.mat ^ (wpow w n).length) *ᵥ z + ab P' - ab P)
    have hc0 : c.2.2 = 0 := by
      show (F.mat ^ (wpow w n).length) *ᵥ z + ab P' - ab P = 0
      rw [wpow_length]
      have h0 : l₂ - l₁ = 0 := by rw [hl, sub_self]
      exact h0
    have hov : IsOverlapType ctx.v c := by
      have hψc : psi ctx.v c.2.2 = psi ctx.v l₂ - psi ctx.v l₁ := by
        show psi ctx.v ((F.mat ^ (wpow w n).length) *ᵥ z + ab P' - ab P) = _
        rw [wpow_length, psi_sub]
      constructor <;> rw [hψc, hψ1, hψ2] <;> linarith
    have hdesc : ctx.IsDescOv (wpow w n) (x, y, z) c := by
      apply ctx.isDescOv_of_abs (wpow w n) (x, y, z) P P' a b
      · rw [← segWord_perSeq_rev w hw]; exact hP
      · rw [← segWord_perSeq_rev w hw]; exact hP'
      · exact hov
    exact hnc c (ctx.closed_wpow w A hcl n _ hoA c hdesc) ⟨hab, hc0⟩
  have h := (Set.one_lt_ncard_iff ((ctx.perSRT w.reverse hw).prismC_finite _)).mpr
    ⟨_, _, m1, m2, hne⟩
  exact h

/-- **Theorem `thm:noTrap`** (from the degree-one premise): along any nonempty word `w`, there is no
nonempty finite set of non-coincident overlap types closed under descent along `w̄`. -/
theorem no_trap (hdeg : ctx.DegreeOneProducts) (w : List F.ι) (hw : w ≠ [])
    (A : Finset (OverlapType d)) (hA : A.Nonempty) (hov : ∀ o ∈ A, IsOverlapType ctx.v o)
    (hnc : ∀ o ∈ A, ¬ IsCoincidence o) (hcl : ∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A) :
    False := by
  classical
  have hw' : 0 < w.reverse.length := by
    rw [List.length_reverse]; exact List.length_pos_of_ne_nil hw
  set σ := perSeq w.reverse hw'
  set S := ctx.perSRT w.reverse hw'
  set L := w.length
  have hL : 1 ≤ L := by have := hw'; rw [List.length_reverse] at this; exact this
  obtain ⟨o, hoA, ξ, hξ1, hξ2⟩ := ctx.trap_phase w hw' A hA hov hcl
  have hξH : ξ ∈ ctx.Hsub := ctx.rauzSubtile_mem_H σ o.1 hξ1
  have hlohi : ctx.meetLo o < ctx.meetHi o := (ctx.meet_nonempty_iff o).mpr (hov o hoA)
  have hall : ∀ X : ctx.Hsub × ℝ, 2 ≤ S.cC X := by
    intro X
    have hcl2 : IsClosed {X : ctx.Hsub × ℝ | 2 ≤ S.cC X} := S.isClosed_cC_ge 2
    show X ∈ {X : ctx.Hsub × ℝ | 2 ≤ S.cC X}
    rw [← hcl2.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
    obtain ⟨R, hR0, hR⟩ := ctx.lattice_dense (ε / (C + 1)) (by positivity)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 * R + 1) / (ctx.meetHi o - ctx.meetLo o)) ctx.hβ
    set Λ := F.beta ^ (n * L)
    have hΛn : F.beta ^ n ≤ Λ := pow_le_pow_right₀ ctx.hβ.le (Nat.le_mul_of_pos_right _ hL)
    have hgap : 2 * R + 1 < Λ * (ctx.meetHi o - ctx.meetLo o) := by
      rw [div_lt_iff₀ (by linarith)] at hn
      nlinarith
    have hMH : MR F ^ (n * L) *ᵥ ξ ∈ ctx.Hsub := ctx.MR_pow_mem_H _ hξH
    set h : Fin d → ℝ := (X.1 : Fin d → ℝ) - MR F ^ (n * L) *ᵥ ξ
    have hψh : psiR ctx.v h = 0 := by
      rw [psiR_sub, (ctx.mem_Hsub _).mp X.1.2, (ctx.mem_Hsub _).mp hMH, sub_zero]
    set cen := Λ * (ctx.meetLo o + ctx.meetHi o) / 2
    obtain ⟨q, hq1, hq2⟩ := hR h hψh (X.2 + cen)
    set t := psi ctx.v q - X.2
    have ht : |t - cen| ≤ R := by
      have : t - cen = psi ctx.v q - (X.2 + cen) := by simp only [t]; ring
      rw [this]; exact hq2
    rw [abs_le] at ht
    have ht1 : Λ * ctx.meetLo o ≤ t := by simp only [cen] at ht; nlinarith
    have ht2 : t < Λ * ctx.meetHi o := by simp only [cen] at ht; nlinarith
    have h2 := ctx.trap_double w hw' (A : Set (OverlapType d)) hnc hcl hoA n hξ1 hξ2 hMH t ht1 ht2
    refine ⟨((⟨MR F ^ (n * L) *ᵥ ξ, hMH⟩ : ctx.Hsub), -t) + S.g q, ?_, ?_⟩
    · show 2 ≤ S.cC _
      rw [S.cC_add_lattice]; exact h2
    · rw [Prod.dist_eq]
      have e2 : X.2 = -t + ctx.heightQ q := by
        show X.2 = -(psi ctx.v q - X.2) + psi ctx.v q; ring
      have hd2 : dist X.2 (((⟨MR F ^ (n * L) *ᵥ ξ, hMH⟩ : ctx.Hsub), -t) + S.g q).2 = 0 := by
        show dist X.2 (-t + ctx.heightQ q) = 0
        rw [← e2, dist_self]
      rw [hd2]
      refine max_lt ?_ hε
      rw [dist_eq_norm]
      change ‖(X.1 : Fin d → ℝ) - (MR F ^ (n * L) *ᵥ ξ + proj ctx.u ctx.v (zR q))‖ < ε
      have e1 : (X.1 : Fin d → ℝ) - (MR F ^ (n * L) *ᵥ ξ + proj ctx.u ctx.v (zR q)) =
          -(proj ctx.u ctx.v (zR q) - h) := by simp only [h]; abel
      rw [e1, norm_neg]
      calc ‖proj ctx.u ctx.v (zR q) - h‖ ≤ C * ctx.normH (proj ctx.u ctx.v (zR q) - h) := hC _
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hq1.le hC0
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hae := S.cC_ae_eq_generic (ctx.perPres w.reverse hw') ctx.gamH_dense
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure ctx.Hsub)
  rw [hdeg w.reverse hw'] at hae
  have hfalse : ∀ᵐ X ∂((MeasureTheory.Measure.addHaar : MeasureTheory.Measure ctx.Hsub).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)), False :=
    hae.mono fun X hX => by have := hall X; omega
  rw [MeasureTheory.ae_iff] at hfalse
  simp only [not_false_eq_true, Set.setOf_true] at hfalse
  rw [← Set.univ_prod_univ, MeasureTheory.Measure.prod_prod] at hfalse
  exact mul_ne_zero (MeasureTheory.Measure.measure_univ_ne_zero.mpr
    (NeZero.ne _))
    (by simp) hfalse

/-! ### Proposition `prop:UC`: uniform coincidence -/

/-- The pool `𝒪` of overlap types `(i, i', z)` with `‖π z‖ ≤ 2 B`. -/
def poolSet : Set (OverlapType d) :=
  { o | IsOverlapType ctx.v o ∧ ctx.normH (proj ctx.u ctx.v (zR o.2.2)) ≤ 2 * (ctx.c₁ / (1 - ctx.nu)) }

lemma poolSet_finite : ctx.poolSet.Finite := by
  classical
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  let vmax : ℝ := ∑ i : Fin d, ctx.v i
  let B := ctx.c₁ / (1 - ctx.nu)
  let Bz : ℝ := C * max 0 (2 * B) + (vmax / |psiR ctx.v ctx.u|) * ‖ctx.u‖
  have hsub : ctx.poolSet ⊆
      (Set.univ : Set (Fin d)) ×ˢ (Set.univ : Set (Fin d)) ×ˢ
        { z : Fin d → ℤ | ∀ k : Fin d, |(z k : ℝ)| ≤ Bz } := by
    rintro ⟨i, i', z⟩ ⟨hov, hnorm⟩
    refine ⟨Set.mem_univ i, Set.mem_univ i', fun k => ?_⟩
    have hsplit : zR z = proj ctx.u ctx.v (zR z) + (psi ctx.v z / psiR ctx.v ctx.u) • ctx.u := by
      ext r
      simp only [proj, zR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hnorm_proj : ‖proj ctx.u ctx.v (zR z)‖ ≤ C * max 0 (2 * B) :=
      (hC _).trans (mul_le_mul_of_nonneg_left (hnorm.trans (le_max_right 0 (2 * B))) hC0)
    have hpsi_abs : |psi ctx.v z| ≤ vmax := by
      have hi1 : ctx.v i' ≤ vmax :=
        Finset.single_le_sum (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i')
      have hi2 : ctx.v i ≤ vmax :=
        Finset.single_le_sum (fun j _ => (ctx.hv_pos j).le) (Finset.mem_univ i)
      rw [abs_le]
      exact ⟨by linarith [hov.1], by linarith [hov.2]⟩
    have hnorm_z : ‖zR z‖ ≤ Bz := by
      rw [hsplit]
      calc ‖proj ctx.u ctx.v (zR z) + (psi ctx.v z / psiR ctx.v ctx.u) • ctx.u‖
          ≤ ‖proj ctx.u ctx.v (zR z)‖ + ‖(psi ctx.v z / psiR ctx.v ctx.u) • ctx.u‖ := norm_add_le _ _
        _ = ‖proj ctx.u ctx.v (zR z)‖ + (|psi ctx.v z| / |psiR ctx.v ctx.u|) * ‖ctx.u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_div]
        _ ≤ C * max 0 (2 * B) + (vmax / |psiR ctx.v ctx.u|) * ‖ctx.u‖ :=
            add_le_add hnorm_proj (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)) (norm_nonneg _))
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zR z) k).trans hnorm_z
  refine Set.Finite.subset (Set.Finite.prod Set.finite_univ (Set.Finite.prod Set.finite_univ ?_)) hsub
  have hfin_coord : ∀ k : Fin d, { m : ℤ | |(m : ℝ)| ≤ Bz }.Finite := by
    intro k
    refine Set.Finite.subset (Set.finite_Icc (-⌈Bz⌉) ⌈Bz⌉) fun m hm => ?_
    rw [Set.mem_Icc]
    have h1 : (m : ℝ) ≤ Bz := (abs_le.mp hm).2
    have h2 : -Bz ≤ (m : ℝ) := (abs_le.mp hm).1
    have hc : Bz ≤ (⌈Bz⌉ : ℝ) := Int.le_ceil Bz
    exact ⟨by exact_mod_cast (by linarith : (-⌈Bz⌉ : ℝ) ≤ m),
           by exact_mod_cast (by linarith : (m : ℝ) ≤ ⌈Bz⌉)⟩
  exact Set.Finite.pi' fun k => hfin_coord k

noncomputable def poolFinset : Finset (OverlapType d) := ctx.poolSet_finite.toFinset

noncomputable def ncPoolFinset : Finset (OverlapType d) := by
  classical
  exact ctx.poolFinset.filter (fun o => ¬ IsCoincidence o)

noncomputable def childFinset (s : F.ι) (o : OverlapType d) : Finset (OverlapType d) := by
  classical
  exact ctx.poolFinset.filter (fun c => ctx.IsChildOv s o c)

lemma isChildOv_mem_pool {s : F.ι} {o c : OverlapType d}
    (ho : o ∈ ctx.poolFinset) (hc : ctx.IsChildOv s o c) : c ∈ ctx.poolFinset := by
  classical
  dsimp only [poolFinset] at ho ⊢
  rw [Set.Finite.mem_toFinset] at ho ⊢
  obtain ⟨p, p', a, b, hp, hp', rfl, hov⟩ := hc
  refine ⟨hov, ?_⟩
  exact overlap_child_pool_closed F ctx.u ctx.v ctx.normH ctx.hnorm_add ctx.hnorm_neg
    ctx.hnu0 ctx.hnu1 ctx.hcomm ctx.hcontr ctx.hproper s o.1 o.2.1 o.2.2 ho.2 p p' a b hp hp'

lemma mem_wordChildren_iff (w : List F.ι) (o c : OverlapType d) (ho : o ∈ ctx.poolFinset) :
    c ∈ wordChildren ctx.childFinset w o ↔ ctx.IsDescOv w o c ∧ c ∈ ctx.poolFinset := by
  classical
  induction w generalizing o with
  | nil =>
    simp only [wordChildren, Finset.mem_singleton, IsDescOv]
    constructor
    · rintro rfl; exact ⟨rfl, ho⟩
    · rintro ⟨rfl, _⟩; rfl
  | cons s w ih =>
    simp only [wordChildren, Finset.mem_biUnion, IsDescOv]
    constructor
    · rintro ⟨m, hm, hmc⟩
      have hm_mem : m ∈ ctx.poolFinset ∧ ctx.IsChildOv s o m := by
        simpa [childFinset] using hm
      obtain ⟨hw, hc⟩ := (ih m hm_mem.1).mp hmc
      exact ⟨⟨m, hm_mem.2, hw⟩, hc⟩
    · rintro ⟨⟨m, hm_child, hm_desc⟩, hc⟩
      have hm_pool : m ∈ ctx.poolFinset := ctx.isChildOv_mem_pool ho hm_child
      refine ⟨m, ?_, (ih m hm_pool).mpr ⟨hm_desc, hc⟩⟩
      simpa [childFinset] using ⟨hm_pool, hm_child⟩

/-- **No trap along the products** (the statement of `thm:noTrap` for every product `w̄`).
It follows from `DegreeOneProducts` (`no_trap`) and, with no premise, from the PC closure
(`SadicNoTrapPC.no_trap_pc`). -/
def NoTrapProducts : Prop :=
  ∀ (w : List F.ι), w ≠ [] → ∀ A : Finset (OverlapType d), A.Nonempty →
    (∀ o ∈ A, IsOverlapType ctx.v o) → (∀ o ∈ A, ¬ IsCoincidence o) →
    (∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A) → False

lemma noTrapProducts_of_degreeOne (hdeg : ctx.DegreeOneProducts) : ctx.NoTrapProducts :=
  ctx.no_trap hdeg

/-- **Proposition `prop:UC`**: Under `NoTrapProducts`, every word `w` of length at least
`2 ^ ctx.ncPoolFinset.card` sends every non-coincident pool overlap to a coincidence. -/
theorem uniform_coincidence (hnt : ctx.NoTrapProducts) (w : List F.ι)
    (hlen : 2 ^ ctx.ncPoolFinset.card ≤ w.length)
    (o : OverlapType d) (ho : o ∈ ctx.ncPoolFinset) :
    ∃ c, ctx.IsDescOv w o c ∧ IsCoincidence c := by
  classical
  have hnonempty : ∀ s, ∀ x ∈ ctx.ncPoolFinset, (ctx.childFinset s x).Nonempty := by
    intro s x hx
    have hx_pool : x ∈ ctx.poolFinset := (Finset.mem_filter.mp hx).1
    have hx_ov : IsOverlapType ctx.v x := ((Set.Finite.mem_toFinset _).mp hx_pool).1
    obtain ⟨c, hc⟩ := ctx.exists_childOv s x hx_ov
    exact ⟨c, Finset.mem_filter.mpr ⟨ctx.isChildOv_mem_pool hx_pool hc, hc⟩⟩
  have hnoTrap : ∀ v : List F.ι, v ≠ [] → ∀ A₀ : Finset (OverlapType d), A₀.Nonempty →
      A₀ ⊆ ctx.ncPoolFinset → ¬ (∀ x ∈ A₀, wordChildren ctx.childFinset v x ⊆ A₀) := by
    intro v hv A₀ hA₀ hsub hcl
    refine hnt v hv A₀ hA₀ ?_ ?_ ?_
    · intro x hx
      have hx_pool : x ∈ ctx.poolFinset := (Finset.mem_filter.mp (hsub hx)).1
      exact ((Set.Finite.mem_toFinset _).mp hx_pool).1
    · intro x hx
      exact (Finset.mem_filter.mp (hsub hx)).2
    · intro x hx c hdesc
      have hx_pool : x ∈ ctx.poolFinset := (Finset.mem_filter.mp (hsub hx)).1
      have hc_pool : c ∈ ctx.poolFinset := by
        have hgo : ∀ (u : List F.ι) (x c : OverlapType d),
            x ∈ ctx.poolFinset → ctx.IsDescOv u x c → c ∈ ctx.poolFinset := by
          intro u
          induction u with
          | nil => intro x c hx h; rcases h with rfl; exact hx
          | cons s u ih =>
            intro x c hx h
            obtain ⟨m, hm1, hm2⟩ := h
            exact ih m c (ctx.isChildOv_mem_pool hx hm1) hm2
        exact hgo v x c hx_pool hdesc
      exact hcl x hx ((ctx.mem_wordChildren_iff v x c hx_pool).mpr ⟨hdesc, hc_pool⟩)
  have hemp := uniform_coincidence_of_no_trap ctx.childFinset ctx.ncPoolFinset hnonempty hnoTrap w hlen
  have hnot : o ∉ survivorSet ctx.childFinset ctx.ncPoolFinset w := by
    rw [hemp]; exact Finset.notMem_empty o
  have hnot' : ∃ c ∈ wordChildren ctx.childFinset w o, c ∉ ctx.ncPoolFinset := by
    by_contra! hall
    have hmem_surv : ∀ (u : List F.ι) (x : OverlapType d),
        x ∈ ctx.ncPoolFinset →
        (∀ c ∈ wordChildren ctx.childFinset u x, c ∈ ctx.ncPoolFinset) →
        x ∈ survivorSet ctx.childFinset ctx.ncPoolFinset u := by
      intro u
      induction u with
      | nil => intro x hx _; exact hx
      | cons s u ih =>
        intro x hx hall_u
        refine Finset.mem_filter.mpr ⟨hx, fun m hm => ?_⟩
        have hm_pool : m ∈ ctx.poolFinset := (Finset.mem_filter.mp hm).1
        have hdesc_ex : ∃ c, ctx.IsDescOv u m c := by
          have hm_ov : IsOverlapType ctx.v m := ((Set.Finite.mem_toFinset _).mp hm_pool).1
          clear ih hall_u hm hx hnot
          induction u generalizing m with
          | nil => exact ⟨m, rfl⟩
          | cons t u ihu =>
            obtain ⟨m', hm'⟩ := ctx.exists_childOv t m hm_ov
            have hm'_pool := ctx.isChildOv_mem_pool hm_pool hm'
            have hm'_ov : IsOverlapType ctx.v m' := ((Set.Finite.mem_toFinset _).mp hm'_pool).1
            obtain ⟨c, hc⟩ := ihu m' hm'_pool hm'_ov
            exact ⟨c, ⟨m', hm', hc⟩⟩
        obtain ⟨c₀, hc₀⟩ := hdesc_ex
        have hc₀_pool : c₀ ∈ ctx.poolFinset := by
          have hgo : ∀ (v' : List F.ι) (y z : OverlapType d),
              y ∈ ctx.poolFinset → ctx.IsDescOv v' y z → z ∈ ctx.poolFinset := by
            intro v'
            induction v' with
            | nil => intro y z hy h; rcases h with rfl; exact hy
            | cons t v' ihv =>
              intro y z hy h
              obtain ⟨m', hm'1, hm'2⟩ := h
              exact ihv m' z (ctx.isChildOv_mem_pool hy hm'1) hm'2
          exact hgo u m c₀ hm_pool hc₀
        have hc₀_wc : c₀ ∈ wordChildren ctx.childFinset (s :: u) x := by
          simp only [wordChildren, Finset.mem_biUnion]
          exact ⟨m, hm, (ctx.mem_wordChildren_iff u m c₀ hm_pool).mpr ⟨hc₀, hc₀_pool⟩⟩
        have hc₀_nc : ¬ IsCoincidence c₀ := (Finset.mem_filter.mp (hall_u c₀ hc₀_wc)).2
        have hm_nc : ¬ IsCoincidence m := by
          intro hm_c
          have hcoinc : ∀ (v' : List F.ι) (y z : OverlapType d),
              IsCoincidence y → ctx.IsDescOv v' y z → IsCoincidence z := by
            intro v'
            induction v' with
            | nil => intro y z hy h; rcases h with rfl; exact hy
            | cons t v' ihv =>
              intro y z hy h
              obtain ⟨m', ⟨p, p', a, b, hp, hp', rfl, hov_m'⟩, hm'2⟩ := h
              rcases hy with ⟨hy12, hyz⟩
              have hp'2 : p' ++ [b] <+: (F.subst t).iter 1 y.1 := by rw [hy12]; exact hp'
              have hlt1 : p.length < ((F.subst t).iter 1 y.1).length := by
                have := hp.length_le; rw [List.length_append, List.length_singleton] at this; omega
              have hlt2 : p'.length < ((F.subst t).iter 1 y.1).length := by
                have := hp'2.length_le; rw [List.length_append, List.length_singleton] at this; omega
              have hp_take : p = ((F.subst t).iter 1 y.1).take p.length := by
                obtain ⟨tail, htail⟩ := hp
                have h1 := congrArg (List.take p.length) htail
                rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length] at h1
                exact h1
              have hp'_take : p' = ((F.subst t).iter 1 y.1).take p'.length := by
                obtain ⟨tail, htail⟩ := hp'2
                have h1 := congrArg (List.take p'.length) htail
                rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length] at h1
                exact h1
              have ha_get : ((F.subst t).iter 1 y.1)[p.length]'hlt1 = a := by
                obtain ⟨tail, htail⟩ := hp
                have h1 := congrArg (fun l => l[p.length]?) htail
                rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at h1
                simpa [List.getElem?_eq_getElem hlt1] using h1.symm
              have hb_get : ((F.subst t).iter 1 y.1)[p'.length]'hlt2 = b := by
                obtain ⟨tail, htail⟩ := hp'2
                have h1 := congrArg (fun l => l[p'.length]?) htail
                rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at h1
                simpa [List.getElem?_eq_getElem hlt2] using h1.symm
              refine ihv _ z ?_ hm'2
              have hov' : IsOverlapType ctx.v
                  (((F.subst t).iter 1 y.1)[p.length]'hlt1,
                   ((F.subst t).iter 1 y.1)[p'.length]'hlt2,
                   F.mat *ᵥ (0 : Fin d → ℤ) +
                     ab (((F.subst t).iter 1 y.1).take p'.length) -
                     ab (((F.subst t).iter 1 y.1).take p.length)) := by
                simpa [childType, hyz, ← hp_take, ← hp'_take, ha_get, hb_get] using hov_m'
              have hc' := overlap_coincidence_child F ctx.v ctx.hv_pos t y.1
                ⟨p.length, hlt1⟩ ⟨p'.length, hlt2⟩ hov'
              simpa [childType, hyz, ← hp_take, ← hp'_take, ha_get, hb_get] using hc'
          exact hc₀_nc (hcoinc u m c₀ hm_c hc₀)
        refine ih m (Finset.mem_filter.mpr ⟨hm_pool, hm_nc⟩) fun c hc => hall_u c ?_
        simp only [wordChildren, Finset.mem_biUnion]
        exact ⟨m, hm, hc⟩
    exact hnot (hmem_surv w o ho hall)
  obtain ⟨c, hc_mem, hc_not_nc⟩ := hnot'
  have ho_pool : o ∈ ctx.poolFinset := (Finset.mem_filter.mp ho).1
  obtain ⟨hdesc, hc_pool⟩ := (ctx.mem_wordChildren_iff w o c ho_pool).mp hc_mem
  have hc_coinc : IsCoincidence c := by
    by_contra hnc
    exact hc_not_nc (Finset.mem_filter.mpr ⟨hc_pool, hnc⟩)
  exact ⟨c, hdesc, hc_coinc⟩

/-! ### Proposition `prop:growth` and Theorem `thm:A`(1): `A(σ) = 1` and tilings -/

lemma lintegral_cube_add (a : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hper : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ), f (y + zR m) = f y) :
    ∫⁻ y in unitCube, f (y + a) = ∫⁻ y in unitCube, f y := by
  have hg := MeasureTheory.measurePreserving_add_right (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) a
  set D : Set (Fin d → ℝ) := { z | z - a ∈ unitCube }
  have hDm : MeasurableSet D :=
    unitCube_measurable.preimage (measurable_id.sub measurable_const)
  have hpre : (fun y : Fin d → ℝ => y + a) ⁻¹' D = unitCube := by
    ext y; simp [D]
  have h1 : ∫⁻ y in unitCube, f (y + a) = ∫⁻ z in D, f z := by
    rw [← hpre]; exact hg.setLIntegral_comp_preimage hDm hf
  rw [h1]
  let S : (Fin d → ℤ) → Set (Fin d → ℝ) := fun x => unitCube ∩ { w | w + zR x ∈ D }
  have hSm : ∀ x, MeasurableSet (S x) := fun x =>
    unitCube_measurable.inter (hDm.preimage (measurable_id.add measurable_const))
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro x x' hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨-, hw1⟩ ⟨-, hw2⟩
    apply hxx'
    have h1' : (w - a) + zR x ∈ unitCube := by simpa [D, sub_add_eq_add_sub] using hw1
    have h2' : (w - a) + zR x' ∈ unitCube := by simpa [D, sub_add_eq_add_sub] using hw2
    exact cube_shift_unique h1' h2'
  have hSu : (⋃ x : Fin d → ℤ, S x) = unitCube := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left)
    intro w hw
    let x : Fin d → ℤ := fun r => -⌊(w - a) r⌋
    refine Set.mem_iUnion.mpr ⟨x, hw, ?_⟩
    have hcs := cube_shift_exists (w - a)
    have heq : (w + zR x) - a = (w - a) + zR x := by abel
    change (w + zR x) - a ∈ unitCube
    rw [heq]
    exact hcs
  let T : (Fin d → ℤ) → Set (Fin d → ℝ) := fun x => D ∩ { z | z - zR x ∈ unitCube }
  have hTm : ∀ x, MeasurableSet (T x) := fun x =>
    hDm.inter (unitCube_measurable.preimage (measurable_id.sub measurable_const))
  have hTd : Pairwise (Function.onFun Disjoint T) := by
    intro x x' hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
    apply hxx'
    have h1' : z + zR (-x) ∈ unitCube := by simpa [zR_neg, sub_eq_add_neg] using hz1
    have h2' : z + zR (-x') ∈ unitCube := by simpa [zR_neg, sub_eq_add_neg] using hz2
    have he := cube_shift_unique h1' h2'
    exact neg_inj.mp he
  have hTu : (⋃ x : Fin d → ℤ, T x) = D := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left)
    intro z hz
    let y : Fin d → ℤ := fun r => -⌊z r⌋
    refine Set.mem_iUnion.mpr ⟨-y, hz, ?_⟩
    simpa [zR_neg, sub_neg_eq_add] using cube_shift_exists z
  have hpiece : ∀ x : Fin d → ℤ, ∫⁻ z in T x, f z = ∫⁻ w in S x, f w := fun x => by
    have hmp := MeasureTheory.measurePreserving_add_right
      (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) (zR x)
    have hpreTx : (fun w : Fin d → ℝ => w + zR x) ⁻¹' T x = S x := by
      ext w
      simp only [T, S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        add_sub_cancel_right]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [← hmp.setLIntegral_comp_preimage (hTm x) hf, hpreTx]
    exact MeasureTheory.setLIntegral_congr_fun (hSm x) (fun w _ => hper w x)
  rw [← hTu, MeasureTheory.lintegral_iUnion hTm hTd]
  simp_rw [hpiece]
  rw [← MeasureTheory.lintegral_iUnion hSm hSd, hSu]

lemma lintegral_cube_MR (F : CompatibleSubstFamily d) (n : ℕ) {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hper : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ), f (y + zR m) = f y) :
    ∫⁻ y in unitCube, f (MR F ^ n *ᵥ y) = ∫⁻ y in unitCube, f y := by
  let g : (Fin d → ℝ) → ℝ≥0∞ := fun z => f (MR F ^ n *ᵥ z)
  have hg_m : Measurable g :=
    hf.comp (Matrix.toLin' (MR F ^ n)).continuous_of_finiteDimensional.measurable
  have hg_per : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ), g (y + zR m) = g y := by
    intro y m
    have hmz : MR F ^ n *ᵥ (y + zR m) = MR F ^ n *ᵥ y + zR ((F.mat ^ n) *ᵥ m) := by
      rw [Matrix.mulVec_add, MR_pow_eq, map_mulVec_zR]
    simp only [g, hmz]
    exact hper (MR F ^ n *ᵥ y) ((F.mat ^ n) *ᵥ m)
  have h1 := lintegral_cube_MinvR F n hg_m hg_per
  have h2 : (fun y : Fin d → ℝ => g (MinvR F ^ n *ᵥ y)) = f := by
    ext y
    simp only [g, Matrix.mulVec_mulVec, MR_pow_mul_MinvR_pow, Matrix.one_mulVec]
  rw [h2] at h1
  exact h1.symm

lemma kappa_periodic (σ : ℕ → F.ι) (n : ℕ) (y : Fin d → ℝ) (m : Fin d → ℤ) :
    ctx.kappa σ n (y + zR m) = ctx.kappa σ n y := by
  have h1 := ctx.tildeN_shift_eq σ n (y + zR m)
  have h2 := ctx.tildeN_shift_eq σ n y
  have hp1 : ctx.tildeN σ (y + zR m) = ctx.tildeN σ y :=
    ctx.tildeN_periodic σ y m
  have hp2 : ctx.tildeN (fun k => σ (n + k)) (MinvR F ^ n *ᵥ (y + zR m)) =
      ctx.tildeN (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y) := by
    rw [Matrix.mulVec_add, MinvR_pow_eq, map_mulVec_zR]
    exact ctx.tildeN_periodic _ _ _
  omega

lemma kappa_measurable (σ : ℕ → F.ι) (n : ℕ) :
    Measurable (ctx.kappa σ n) := by
  have heq : ctx.kappa σ n = fun y =>
      ctx.tildeN (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y) - ctx.tildeN σ y := by
    ext y
    have h := ctx.tildeN_shift_eq σ n y
    omega
  rw [heq]
  have hm1 : Measurable fun y : Fin d → ℝ =>
      ctx.tildeN (fun k => σ (n + k)) (MinvR F ^ n *ᵥ y) :=
    (ctx.tildeN_measurable _).comp
      (Matrix.toLin' (MinvR F ^ n)).continuous_of_finiteDimensional.measurable
  exact hm1.sub (ctx.tildeN_measurable σ)

lemma descOv_of_isDescOv (w : List F.ι) : ∀ (o c : OverlapType d),
    ctx.IsDescOv w o c →
    ∃ (P P' : List (Fin d)),
      P ++ [c.1] <+: directiveWord F w o.1 ∧
      P' ++ [c.2.1] <+: directiveWord F w o.2.1 ∧
      c.2.2 = (F.mat ^ w.length) *ᵥ o.2.2 + ab P' - ab P := by
  induction w with
  | nil =>
    intro o c hc
    rcases hc with rfl
    refine ⟨[], [], ?_, ?_, ?_⟩
    · simp [directiveWord]
    · simp [directiveWord]
    · have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
      simp [h0]
  | cons s w ih =>
    intro o c hc
    obtain ⟨m, ⟨p, p', a, b, hp, hp', rfl, _⟩, hm⟩ := hc
    obtain ⟨Q, Q', hQ, hQ', hvec⟩ := ih _ c hm
    refine ⟨p.flatMap (directiveWord F w) ++ Q, p'.flatMap (directiveWord F w) ++ Q', ?_, ?_, ?_⟩
    · obtain ⟨tail_p, htail_p⟩ := hp
      obtain ⟨tail_Q, htail_Q⟩ := hQ
      refine ⟨tail_Q ++ tail_p.flatMap (directiveWord F w), ?_⟩
      have hd : directiveWord F (s :: w) o.1 =
          ((F.subst s).iter 1 o.1).flatMap (directiveWord F w) := by
        simp [directiveWord]
      simp only [childType] at htail_Q
      rw [hd, ← htail_p, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        ← htail_Q]
      simp only [List.append_assoc]
    · obtain ⟨tail_p', htail_p'⟩ := hp'
      obtain ⟨tail_Q', htail_Q'⟩ := hQ'
      refine ⟨tail_Q' ++ tail_p'.flatMap (directiveWord F w), ?_⟩
      have hd : directiveWord F (s :: w) o.2.1 =
          ((F.subst s).iter 1 o.2.1).flatMap (directiveWord F w) := by
        simp [directiveWord]
      simp only [childType] at htail_Q'
      rw [hd, ← htail_p', List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        ← htail_Q']
      simp only [List.append_assoc]
    · rw [hvec, ab_app, ab_app, ab_flatMap_dw, ab_flatMap_dw, List.length_cons, pow_succ']
      simp only [childType, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub]
      rw [← pow_succ', pow_succ]
      abel

/-- **Proposition `prop:growth`** (`sadic_common_matrix_Rust_Claude.tex`):
If `A(ρ) ≥ 1 + η` with `η > 0`, then `A(Σ^L ρ) - A(ρ) ≥ c(η) > 0` where
`L = max 1 (2 ^ |𝒪_nc|)`. -/
theorem volumeA_growth (hnt : ctx.NoTrapProducts) (ρ : ℕ → F.ι) {η : ℝ} (hη : 0 < η)
    (hA : 1 + η ≤ ctx.volumeA ρ) :
    let L := max 1 (2 ^ ctx.ncPoolFinset.card)
    let K := ctx.multiplicityBound
    let vmin := Finset.univ.inf' Finset.univ_nonempty ctx.v
    let vmax := Finset.univ.sup' Finset.univ_nonempty ctx.v
    let R := F.beta ^ L * vmax
    2 ≤ K ∧ (vmin * η) / (2 * R * ((K : ℝ) - 1)) ≤
      ctx.volumeA (fun k => ρ (L + k)) - ctx.volumeA ρ := by
  classical
  intro L K vmin vmax R
  have hvmin_pos : 0 < vmin := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact ctx.hv_pos i
  have hvmax_pos : 0 < vmax := by
    have i0 : Fin d := 0
    exact (ctx.hv_pos i0).trans_le (Finset.le_sup' ctx.v (Finset.mem_univ i0))
  have hR_pos : 0 < R := mul_pos (pow_pos ctx.hβ_pos L) hvmax_pos
  let ρ' : ℕ → F.ι := fun k => ρ (L + k)
  have hA' : 1 + η ≤ ctx.volumeA ρ' := hA.trans (ctx.volumeA_le_shift ρ L)
  -- `K ≥ 2` since `1 + η ≤ volumeA ρ' ≤ K`
  have hunit_vol : MeasureTheory.volume (unitCube (d := d)) = 1 := by
    rw [show unitCube (d := d) = Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) from by
      ext y; simp [unitCube, Set.mem_pi], MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  have hA'_le_K : ctx.volumeA ρ' ≤ (K : ℝ) := by
    rw [← ctx.tildeN_integral ρ']
    have hle : ∀ y ∈ unitCube, (ctx.tildeN ρ' y : ℝ) ≤ (K : ℝ) := fun y _ => by
      exact_mod_cast ctx.tildeN_le_bound ρ' y
    calc ∫ y in unitCube, (ctx.tildeN ρ' y : ℝ)
        ≤ ∫ _y in unitCube, (K : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ unitCube_measurable hle
          · exact MeasureTheory.IntegrableOn.of_bound (by rw [hunit_vol]; exact ENNReal.one_lt_top)
              (measurable_from_nat.comp (ctx.tildeN_measurable ρ')).aestronglyMeasurable
              (K : ℝ) (Filter.Eventually.of_forall fun y => by
                rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast ctx.tildeN_le_bound ρ' y)
          · exact MeasureTheory.integrableOn_const (by rw [hunit_vol]; exact ENNReal.one_lt_top.ne)
      _ = (K : ℝ) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            hunit_vol, ENNReal.toReal_one, one_mul]
  have hK2 : 2 ≤ K := by
    by_contra! hK1
    have hK_le : (K : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hK1
    linarith
  refine ⟨hK2, ?_⟩
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  -- Double cover set `D = { y' | 2 ≤ tildeN ρ' y' }`
  let D : Set (Fin d → ℝ) := { y' | 2 ≤ ctx.tildeN ρ' y' }
  have hDm : MeasurableSet D := (ctx.tildeN_measurable ρ') measurableSet_Ici
  have hD_meas : η / ((K : ℝ) - 1) ≤ (MeasureTheory.volume (D ∩ unitCube)).toReal := by
    have hpt : ∀ y' ∈ unitCube,
        (ctx.tildeN ρ' y' : ℝ) ≤ 1 + ((K : ℝ) - 1) * D.indicator (fun _ => (1 : ℝ)) y' := by
      intro y' _
      by_cases hy' : y' ∈ D
      · have hle : (ctx.tildeN ρ' y' : ℝ) ≤ K := by exact_mod_cast ctx.tildeN_le_bound ρ' y'
        simp only [Set.indicator_of_mem hy', mul_one]
        linarith
      · have hlt : ctx.tildeN ρ' y' < 2 := by simpa [D] using hy'
        have hle1 : (ctx.tildeN ρ' y' : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
        simp only [Set.indicator_of_notMem hy', mul_zero, add_zero]
        exact hle1
    have hint_t : MeasureTheory.IntegrableOn (fun y' => (ctx.tildeN ρ' y' : ℝ)) unitCube :=
      MeasureTheory.IntegrableOn.of_bound (by rw [hunit_vol]; exact ENNReal.one_lt_top)
        (measurable_from_nat.comp (ctx.tildeN_measurable ρ')).aestronglyMeasurable
        (K : ℝ) (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast ctx.tildeN_le_bound ρ' y)
    have hint_ind : MeasureTheory.IntegrableOn (D.indicator (fun _ => (1 : ℝ))) unitCube :=
      (MeasureTheory.integrableOn_const (by rw [hunit_vol]; exact ENNReal.one_lt_top.ne)).indicator hDm
    have hint_rhs : MeasureTheory.IntegrableOn
        (fun y' => 1 + ((K : ℝ) - 1) * D.indicator (fun _ => (1 : ℝ)) y') unitCube :=
      (MeasureTheory.integrableOn_const (by rw [hunit_vol]; exact ENNReal.one_lt_top.ne)).add
        (hint_ind.const_mul _)
    have hm := MeasureTheory.setIntegral_mono_on hint_t hint_rhs unitCube_measurable hpt
    rw [ctx.tildeN_integral ρ', MeasureTheory.integral_add
      (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (hs := by rw [hunit_vol]; exact ENNReal.one_lt_top.ne))
      (hint_ind.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const,
      MeasureTheory.measureReal_def, hunit_vol, ENNReal.toReal_one, smul_eq_mul,
      one_mul] at hm
    have hind_eq : ∫ y' in unitCube, D.indicator (fun _ => (1 : ℝ)) y' =
        (MeasureTheory.volume (D ∩ unitCube)).toReal := by
      rw [MeasureTheory.setIntegral_indicator hDm, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Set.inter_comm]
    rw [hind_eq] at hm
    rw [div_le_iff₀ hK1_pos]
    linarith
  -- Collisions + location: for every `y' ∈ D`, `∫_{-R}^R kappa ρ L (MR^L y' + s • ubar) ds ≥ vmin`
  have hloc : ∀ y' ∈ D, ENNReal.ofReal vmin ≤
      ∫⁻ s in Set.Ioo (-R) R, (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) := by
    intro y' hy'
    have h2 : 2 ≤ (ctx.coverSet_finite ρ' y').toFinset.card := by
      simpa [D, ctx.tildeN_eq_ncard, Set.ncard_eq_toFinset_card _ (ctx.coverSet_finite ρ' y')] using hy'
    obtain ⟨q₁, hq₁_mem, q₂, hq₂_mem, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (ctx.coverSet_finite ρ' y').toFinset.card)
    have hq₁ : q₁ ∈ ctx.coverSet ρ' y' := (Set.Finite.mem_toFinset _).mp hq₁_mem
    have hq₂ : q₂ ∈ ctx.coverSet ρ' y' := (Set.Finite.mem_toFinset _).mp hq₂_mem
    rcases q₁ with ⟨l₁, i₁⟩
    rcases q₂ with ⟨l₂, i₂⟩
    let o : OverlapType d := (i₁, i₂, l₂ - l₁)
    have ho_ov : IsOverlapType ctx.v o := by
      have hsub : psi ctx.v (l₂ - l₁) = psi ctx.v l₂ - psi ctx.v l₁ := by
        simp only [psi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      refine ⟨?_, ?_⟩
      · change -ctx.v i₂ < psi ctx.v (l₂ - l₁)
        rw [hsub]; linarith [hq₁.2.1, hq₂.2.2]
      · change psi ctx.v (l₂ - l₁) < ctx.v i₁
        rw [hsub]; linarith [hq₁.2.2, hq₂.2.1]
    have ho_nc : ¬ IsCoincidence o := by
      rintro ⟨hi, hl⟩
      apply hne
      have hl' : l₁ = l₂ := (sub_eq_zero.mp hl).symm
      exact Prod.ext hl' hi
    have ho_norm : ctx.normH (proj ctx.u ctx.v (zR o.2.2)) ≤ 2 * (ctx.c₁ / (1 - ctx.nu)) := by
      have hsub1 : proj ctx.u ctx.v (zR l₁) - proj ctx.u ctx.v y' ∈ rauzSubtile F ρ' ctx.u ctx.v ctx.normH i₁ := hq₁.1
      have hsub2 : proj ctx.u ctx.v (zR l₂) - proj ctx.u ctx.v y' ∈ rauzSubtile F ρ' ctx.u ctx.v ctx.normH i₂ := hq₂.1
      have hb1 := ctx.subtile_bound ρ' i₁ hsub1
      have hb2 := ctx.subtile_bound ρ' i₂ hsub2
      have hdiff : proj ctx.u ctx.v (zR (l₂ - l₁)) =
          (proj ctx.u ctx.v (zR l₂) - proj ctx.u ctx.v y') +
            (-(proj ctx.u ctx.v (zR l₁) - proj ctx.u ctx.v y')) := by
        ext r
        simp only [proj, zR, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          psiR, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [show o.2.2 = l₂ - l₁ from rfl, hdiff]
      have htri := ctx.hnorm_add (proj ctx.u ctx.v (zR l₂) - proj ctx.u ctx.v y')
        (-(proj ctx.u ctx.v (zR l₁) - proj ctx.u ctx.v y'))
      rw [ctx.hnorm_neg] at htri
      linarith
    have ho_pool : o ∈ ctx.ncPoolFinset :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨ho_ov, ho_norm⟩, ho_nc⟩
    let w : List F.ι := (List.ofFn (fun k : Fin L => ρ k.val)).reverse
    have hw_len : 2 ^ ctx.ncPoolFinset.card ≤ w.length := by
      simp only [w, List.length_reverse, List.length_ofFn]
      exact le_max_right 1 (2 ^ ctx.ncPoolFinset.card)
    obtain ⟨c, hdesc, hc_coinc⟩ := ctx.uniform_coincidence hnt w hw_len o ho_pool
    obtain ⟨P₁, P₂, hP₁, hP₂, hvec⟩ := ctx.descOv_of_isDescOv w o c hdesc
    rcases hc_coinc with ⟨hc12, hcz⟩
    have hw_len' : w.length = L := by simp [w]
    have hP₁_seg : P₁ ++ [c.1] <+: segWord F ρ 0 L i₁ := by
      rw [segWord_eq_directiveWord]
      simpa [w] using hP₁
    have hP₂_seg : P₂ ++ [c.2.1] <+: segWord F ρ 0 L i₂ := by
      rw [segWord_eq_directiveWord]
      simpa [w] using hP₂
    let l_e : Fin d → ℤ := (F.mat ^ L) *ᵥ l₁ + ab P₁
    have hl_e2 : l_e = (F.mat ^ L) *ᵥ l₂ + ab P₂ := by
      have h1 : (F.mat ^ L) *ᵥ (l₂ - l₁) + ab P₂ - ab P₁ = 0 := by
        simpa [o, hw_len', hcz] using hvec.symm
      rw [Matrix.mulVec_sub] at h1
      have h2 := sub_eq_zero.mp h1
      ext r
      have hr := congrFun h2 r
      simp only [l_e, Pi.add_apply, Pi.sub_apply] at hr ⊢
      linarith
    let e : (Fin d → ℤ) × Fin d := (l_e, c.1)
    have hchild1 : IsChild F ρ L (l₁, i₁) e :=
      ⟨P₁, hP₁_seg, rfl⟩
    have hchild2 : IsChild F ρ L (l₂, i₂) e :=
      ⟨P₂, by rw [show e.2 = c.1 from rfl, hc12]; exact hP₂_seg, hl_e2⟩
    let s₀ : ℝ := psi ctx.v l_e - F.beta ^ L * psiR ctx.v y'
    let I_e : Set ℝ := Set.Ico s₀ (s₀ + ctx.v c.1)
    have hI_sub : I_e ⊆ Set.Ioo (-R) R := by
      intro s hs
      have hwt1 := ctx.segWord_weight ρ L i₁
      have hpre1 := prefix_weight_le ctx.v ctx.hv_pos hP₁_seg
      have hpsi_e1 : psi ctx.v l_e = F.beta ^ L * psi ctx.v l₁ + (P₁.map ctx.v).sum := by
        simp only [l_e, psi_add, ctx.psi_mat_pow L l₁, psi_ab_eq_sum]
      have hlo_e : F.beta ^ L * psi ctx.v l₁ ≤ psi ctx.v l_e := by linarith [hpre1.1]
      have hhi_e : psi ctx.v l_e + ctx.v c.1 ≤ F.beta ^ L * (psi ctx.v l₁ + ctx.v i₁) := by
        linarith [hpre1.2, hwt1]
      have hvi1 : ctx.v i₁ ≤ vmax := Finset.le_sup' ctx.v (Finset.mem_univ i₁)
      have hβL : 0 < F.beta ^ L := pow_pos ctx.hβ_pos L
      have hs1 : -R < s := by
        have h1 : -R ≤ -(F.beta ^ L * ctx.v i₁) := by
          have : F.beta ^ L * ctx.v i₁ ≤ R := mul_le_mul_of_nonneg_left hvi1 hβL.le
          linarith
        have h2 : -(F.beta ^ L * ctx.v i₁) < s₀ := by
          have : F.beta ^ L * psiR ctx.v y' < F.beta ^ L * (psi ctx.v l₁ + ctx.v i₁) :=
            mul_lt_mul_of_pos_left hq₁.2.2 hβL
          dsimp only [s₀]; linarith
        linarith [hs.1]
      have hs2 : s < R := by
        have h1 : F.beta ^ L * psi ctx.v l₁ ≤ F.beta ^ L * psiR ctx.v y' :=
          mul_le_mul_of_nonneg_left hq₁.2.1 hβL.le
        have h2 : s₀ + ctx.v c.1 ≤ F.beta ^ L * ctx.v i₁ := by
          dsimp only [s₀]; linarith
        have h3 : F.beta ^ L * ctx.v i₁ ≤ R := mul_le_mul_of_nonneg_left hvi1 hβL.le
        linarith [hs.2]
      exact ⟨hs1, hs2⟩
    have hkappa_ge : ∀ s ∈ I_e, (1 : ℝ≥0∞) ≤ ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) := by
      intro s hs
      let y := MR F ^ L *ᵥ y' + s • ctx.ubar
      have hpsi_y : psiR ctx.v y = F.beta ^ L * psiR ctx.v y' + s := by
        simp only [y, psiR_add_smul_ubar, ctx.psiR_MR_pow]
      have he_psi : psi ctx.v e.1 ≤ psiR ctx.v y ∧ psiR ctx.v y < psi ctx.v e.1 + ctx.v e.2 := by
        simp only [e, I_e, Set.mem_Ico, s₀] at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hminv_y : MinvR F ^ L *ᵥ y = y' + (s / F.beta ^ L) • ctx.ubar := by
        simp only [y, Matrix.mulVec_add, Matrix.mulVec_mulVec, MinvR_pow_mul_MR_pow,
          Matrix.one_mulVec]
        congr 1
        have hMRu : ∀ m : ℕ, MinvR F ^ m *ᵥ ctx.ubar = (F.beta ^ m)⁻¹ • ctx.ubar := by
          have h1 : MinvR F *ᵥ ctx.ubar = F.beta⁻¹ • ctx.ubar := by
            have hMRu1 : MR F *ᵥ ctx.ubar = F.beta • ctx.ubar := by
              simp only [ubar, Matrix.mulVec_smul, ctx.MR_mulVec_u, smul_smul, mul_comm]
            have hinv := congrArg (fun x => MinvR F *ᵥ x) hMRu1
            have hminv_mr : MinvR F * MR F = 1 := by
              have h1 := int_inv_pow_mul F 1
              simp only [pow_one] at h1
              have h2 : MinvR F * MR F = ((F.mat.det • F.mat.adjugate) * F.mat).map (Int.castRingHom ℝ) := by
                rw [Matrix.map_mul]; rfl
              rw [h2, h1]; simp
            rw [Matrix.mulVec_mulVec, hminv_mr, Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
            have hβ0 : F.beta ≠ 0 := ctx.hβ_pos.ne'
            calc MinvR F *ᵥ ctx.ubar
                = F.beta⁻¹ • (F.beta • (MinvR F *ᵥ ctx.ubar)) := by
                    rw [smul_smul, inv_mul_cancel₀ hβ0, one_smul]
              _ = F.beta⁻¹ • ctx.ubar := by rw [← hinv]
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, h1,
              smul_smul, pow_succ', mul_inv]
            ring_nf
        rw [Matrix.mulVec_smul, hMRu L, smul_smul, div_eq_mul_inv]
      have hproj_minv : proj ctx.u ctx.v (MinvR F ^ L *ᵥ y) = proj ctx.u ctx.v y' := by
        rw [hminv_y, ctx.proj_add_smul_ubar]
      have hwt1 := ctx.segWord_weight ρ L i₁
      have hpre1 := prefix_weight_le ctx.v ctx.hv_pos hP₁_seg
      have hwt2 := ctx.segWord_weight ρ L i₂
      have hpre2 := prefix_weight_le ctx.v ctx.hv_pos hP₂_seg
      have hpsi_e1 : psi ctx.v l_e = F.beta ^ L * psi ctx.v l₁ + (P₁.map ctx.v).sum := by
        simp only [l_e, psi_add, ctx.psi_mat_pow L l₁, psi_ab_eq_sum]
      have hpsi_e2 : psi ctx.v l_e = F.beta ^ L * psi ctx.v l₂ + (P₂.map ctx.v).sum := by
        simp only [hl_e2, psi_add, ctx.psi_mat_pow L l₂, psi_ab_eq_sum]
      have hβL : 0 < F.beta ^ L := pow_pos ctx.hβ_pos L
      have hminv_psi : psiR ctx.v (MinvR F ^ L *ᵥ y) = psiR ctx.v y / F.beta ^ L := by
        rw [← ctx.psiR_MinvR_pow L y, mul_div_cancel_left₀ _ hβL.ne']
      have hq₁' : (l₁, i₁) ∈ ctx.coverSet ρ' (MinvR F ^ L *ᵥ y) := by
        refine ⟨by rw [hproj_minv]; exact hq₁.1, ?_, ?_⟩
        · rw [hminv_psi, le_div_iff₀ hβL]
          linarith [he_psi.1, hpsi_e1, hpre1.1]
        · rw [hminv_psi, div_lt_iff₀ hβL]
          have hle_wt : (P₁.map ctx.v).sum + ctx.v c.1 ≤ F.beta ^ L * ctx.v i₁ := by
            rw [← hwt1]; exact hpre1.2
          have hlt_y : psiR ctx.v y < psi ctx.v l_e + ctx.v c.1 := he_psi.2
          linarith [hlt_y, hpsi_e1, hle_wt]
      have hq₂' : (l₂, i₂) ∈ ctx.coverSet ρ' (MinvR F ^ L *ᵥ y) := by
        refine ⟨by rw [hproj_minv]; exact hq₂.1, ?_, ?_⟩
        · rw [hminv_psi, le_div_iff₀ hβL]
          linarith [he_psi.1, hpsi_e2, hpre2.1]
        · rw [hminv_psi, div_lt_iff₀ hβL]
          have hle_wt : (P₂.map ctx.v).sum + ctx.v c.1 ≤ F.beta ^ L * ctx.v i₂ := by
            rw [← hwt2, hc12]; exact hpre2.2
          have hlt_y : psiR ctx.v y < psi ctx.v l_e + ctx.v c.1 := he_psi.2
          linarith [hlt_y, hpsi_e2, hle_wt]
      have he_mem : e ∈ ctx.coverSet ρ y := by
        have hw_win : windowSet F ρ ctx.u ctx.v ctx.normH (proj ctx.u ctx.v y) e.1 e.2 := by
          refine (windowSet_iff_child F ρ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
            ctx.hnorm_nonneg ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1
            ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper L (proj ctx.u ctx.v y) e.1 e.2).mpr ?_
          refine ⟨i₁, P₁, l₁, hP₁_seg, rfl, ?_⟩
          have hcomm_p : MinvR F ^ L *ᵥ proj ctx.u ctx.v y = proj ctx.u ctx.v (MinvR F ^ L *ᵥ y) := by
            rw [← ctx.proj_MinvR_pow]
          change windowSet F (fun k => ρ (L + k)) ctx.u ctx.v ctx.normH
            (MinvR F ^ L *ᵥ proj ctx.u ctx.v y) l₁ i₁
          rw [hcomm_p, hproj_minv]
          exact hq₁.1
        exact ⟨hw_win, he_psi.1, he_psi.2⟩
      exact_mod_cast ctx.kappa_pos_of_collision ρ L y he_mem hq₁' hq₂' hne hchild1 hchild2
    have hm_Ie : ENNReal.ofReal vmin ≤ MeasureTheory.volume I_e := by
      rw [Real.volume_Ico, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal (Finset.inf'_le ctx.v (Finset.mem_univ c.1))
    calc ENNReal.ofReal vmin ≤ MeasureTheory.volume I_e := hm_Ie
      _ = ∫⁻ _s in I_e, (1 : ℝ≥0∞) := by rw [MeasureTheory.setLIntegral_one]
      _ ≤ ∫⁻ s in I_e, (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_ae
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ico fun s hs => hkappa_ge s hs)
      _ ≤ ∫⁻ s in Set.Ioo (-R) R, (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_set hI_sub
  -- Tonelli averaging
  have hkap_m : Measurable fun p : (Fin d → ℝ) × ℝ => (ctx.kappa ρ L (p.1 + p.2 • ctx.ubar) : ℝ≥0∞) :=
    (measurable_from_nat.comp (ctx.kappa_measurable ρ L)).comp
      (measurable_fst.add (measurable_snd.smul measurable_const))
  have hkap_MR_m : Measurable fun p : (Fin d → ℝ) × ℝ =>
      (ctx.kappa ρ L (MR F ^ L *ᵥ p.1 + p.2 • ctx.ubar) : ℝ≥0∞) :=
    (measurable_from_nat.comp (ctx.kappa_measurable ρ L)).comp
      (((Matrix.toLin' (MR F ^ L)).continuous_of_finiteDimensional.measurable.comp measurable_fst).add
        (measurable_snd.smul measurable_const))
  have hton1 : ENNReal.ofReal vmin * MeasureTheory.volume (D ∩ unitCube) ≤
      ∫⁻ y' in unitCube, ∫⁻ s in Set.Ioo (-R) R,
        (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) := by
    calc ENNReal.ofReal vmin * MeasureTheory.volume (D ∩ unitCube)
        = ∫⁻ _y' in D ∩ unitCube, ENNReal.ofReal vmin := by
          rw [MeasureTheory.setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y' in D ∩ unitCube, ∫⁻ s in Set.Ioo (-R) R,
            (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_ae
            (MeasureTheory.ae_restrict_of_forall_mem (hDm.inter unitCube_measurable)
              fun y' hy' => hloc y' hy'.1)
      _ ≤ ∫⁻ y' in unitCube, ∫⁻ s in Set.Ioo (-R) R,
            (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_set Set.inter_subset_right
  have hton2 : (∫⁻ y' in unitCube, ∫⁻ s in Set.Ioo (-R) R,
        (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞)) =
      ENNReal.ofReal (2 * R) * ∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞) := by
    rw [MeasureTheory.lintegral_lintegral_swap hkap_MR_m.aemeasurable]
    have hinner : ∀ s : ℝ, ∫⁻ y' in unitCube,
        (ctx.kappa ρ L (MR F ^ L *ᵥ y' + s • ctx.ubar) : ℝ≥0∞) =
        ∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞) := by
      intro s
      have hg_m : Measurable fun y : Fin d → ℝ => (ctx.kappa ρ L (y + s • ctx.ubar) : ℝ≥0∞) :=
        (measurable_from_nat.comp (ctx.kappa_measurable ρ L)).comp (measurable_id.add measurable_const)
      have hg_per : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ),
          (ctx.kappa ρ L ((y + zR m) + s • ctx.ubar) : ℝ≥0∞) =
            (ctx.kappa ρ L (y + s • ctx.ubar) : ℝ≥0∞) := fun y m => by
        rw [add_right_comm, ctx.kappa_periodic ρ L (y + s • ctx.ubar) m]
      rw [lintegral_cube_MR F L hg_m hg_per]
      exact lintegral_cube_add (s • ctx.ubar) (measurable_from_nat.comp (ctx.kappa_measurable ρ L))
        (fun y m => by simp only [Function.comp_apply, ctx.kappa_periodic ρ L y m])
    simp_rw [hinner]
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo,
      show R - -R = 2 * R by ring, mul_comm]
  have hineq := hton1.trans_eq hton2
  have hfin_kap : (∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞)) ≠ ⊤ := by
    have h1 := ctx.volumeA_shift_eq ρ L
    have h2 : ENNReal.ofReal (ctx.volumeA ρ') ≠ ⊤ := ENNReal.ofReal_ne_top
    intro htop
    rw [htop, add_top] at h1
    exact h2 h1
  have hreal : vmin * (MeasureTheory.volume (D ∩ unitCube)).toReal ≤
      (2 * R) * (∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_kap) hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hvmin_pos.le,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R)] at hto
    exact hto
  have hvol_eq : (∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞)).toReal =
      ctx.volumeA ρ' - ctx.volumeA ρ := by
    have h1 := ctx.volumeA_shift_eq ρ L
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_kap,
      ENNReal.toReal_ofReal (ctx.volumeA_nonneg ρ'),
      ENNReal.toReal_ofReal (ctx.volumeA_nonneg ρ)] at hto
    linarith
  rw [← hvol_eq]
  have hdiv : vmin * (η / ((K : ℝ) - 1)) ≤ vmin * (MeasureTheory.volume (D ∩ unitCube)).toReal :=
    mul_le_mul_of_nonneg_left hD_meas hvmin_pos.le
  have h2R_pos : 0 < 2 * R := by linarith
  calc (vmin * η) / (2 * R * ((K : ℝ) - 1))
      = (vmin * (η / ((K : ℝ) - 1))) / (2 * R) := by field_simp
    _ ≤ (vmin * (MeasureTheory.volume (D ∩ unitCube)).toReal) / (2 * R) :=
        div_le_div_of_nonneg_right hdiv h2R_pos.le
    _ ≤ ((2 * R) * (∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞)).toReal) / (2 * R) :=
        div_le_div_of_nonneg_right hreal h2R_pos.le
    _ = (∫⁻ y in unitCube, (ctx.kappa ρ L y : ℝ≥0∞)).toReal := by
        rw [mul_div_cancel_left₀ _ h2R_pos.ne']

/-- **Theorem `thm:A`(1)** (`sadic_common_matrix_Rust_Claude.tex`):
Under `NoTrapProducts`, `A(σ) = 1` for every directive sequence `σ : ℕ → F.ι`,
and consequently `C_h(σ)` is a tiling of `H` at every height `h ∈ ℝ`. -/
theorem volumeA_eq_one (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) :
    ctx.volumeA σ = 1 := by
  have hge := ctx.volumeA_ge_one σ
  by_contra hne
  have hgt : 1 < ctx.volumeA σ := lt_of_le_of_ne hge (Ne.symm hne)
  let η : ℝ := ctx.volumeA σ - 1
  have hη : 0 < η := sub_pos.mpr hgt
  let L := max 1 (2 ^ ctx.ncPoolFinset.card)
  let K := ctx.multiplicityBound
  let vmin := Finset.univ.inf' Finset.univ_nonempty ctx.v
  let vmax := Finset.univ.sup' Finset.univ_nonempty ctx.v
  let R := F.beta ^ L * vmax
  have hA0 : 1 + η ≤ ctx.volumeA σ := by simp [η]
  obtain ⟨hK2, _⟩ := ctx.volumeA_growth hnt σ hη hA0
  let c := (vmin * η) / (2 * R * ((K : ℝ) - 1))
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => ctx.hv_pos i
  have hvmax_pos : 0 < vmax := (ctx.hv_pos 0).trans_le (Finset.le_sup' ctx.v (Finset.mem_univ 0))
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hc_pos : 0 < c := div_pos (mul_pos hvmin_pos hη)
    (mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos ctx.hβ_pos L) hvmax_pos)) hK1_pos)
  have hstep : ∀ k : ℕ, 1 + η + (k : ℝ) * c ≤ ctx.volumeA (fun i => σ (k * L + i)) := by
    intro k
    induction k with
    | zero => simpa using hA0
    | succ k ih =>
      have hηk : 0 < η + (k : ℝ) * c := by positivity
      have hAk : 1 + (η + (k : ℝ) * c) ≤ ctx.volumeA (fun i => σ (k * L + i)) := by
        linarith
      have hg := (ctx.volumeA_growth hnt (fun i => σ (k * L + i)) hηk hAk).2
      have hshift : (fun i => σ (k * L + (L + i))) = (fun i => σ ((k + 1) * L + i)) := by
        ext i; congr 1; ring
      rw [hshift] at hg
      have hc_le : c ≤ (vmin * (η + (k : ℝ) * c)) / (2 * R * ((K : ℝ) - 1)) := by
        apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos ctx.hβ_pos L) hvmax_pos)) hK1_pos).le
        exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (Nat.cast_nonneg k) hc_pos.le]) hvmin_pos.le
      have hcast : ((k + 1 : ℕ) : ℝ) * c = (k : ℝ) * c + c := by push_cast; ring
      dsimp only [L, K, vmin, vmax, R] at *
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((K : ℝ) / c)
  have hunit_vol : MeasureTheory.volume (unitCube (d := d)) = 1 := by
    rw [show unitCube (d := d) = Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) from by
      ext y; simp [unitCube, Set.mem_pi], MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  have hAk_le : ctx.volumeA (fun i => σ (k * L + i)) ≤ (K : ℝ) := by
    rw [← ctx.tildeN_integral]
    calc ∫ y in unitCube, (ctx.tildeN (fun i => σ (k * L + i)) y : ℝ)
        ≤ ∫ _y in unitCube, (K : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ unitCube_measurable (fun y _ => ?_)
          · exact MeasureTheory.IntegrableOn.of_bound (by rw [hunit_vol]; exact ENNReal.one_lt_top)
              (measurable_from_nat.comp (ctx.tildeN_measurable _)).aestronglyMeasurable
              (K : ℝ) (Filter.Eventually.of_forall fun y => by
                rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast ctx.tildeN_le_bound _ y)
          · exact MeasureTheory.integrableOn_const (by rw [hunit_vol]; exact ENNReal.one_lt_top.ne)
          · exact_mod_cast ctx.tildeN_le_bound _ y
      _ = (K : ℝ) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            hunit_vol, ENNReal.toReal_one, one_mul]
  have hkc : (K : ℝ) < (k : ℝ) * c := (div_lt_iff₀ hc_pos).mp hk
  linarith [hstep k]

theorem tiling_of_no_trap (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) (h : ℝ) :
    (∀ z : Fin d → ℝ, psiR ctx.v z = 0 → 1 ≤ ctx.multH σ h z) ∧
    (∀ (z : Fin d → ℝ) (R : ℝ), { p : (Fin d → ℤ) × Fin d | Gamma ctx.v h p.1 p.2 ∧
      ctx.normH (proj ctx.u ctx.v (zR p.1) - z) ≤ R }.Finite) ∧
    volume { y : Fin d → ℝ | ctx.multH σ h (proj ctx.u ctx.v y) ≠ 1 } = 0 := by
  exact ctx.tiling_of_volumeA_one σ (ctx.volumeA_eq_one hnt σ) h

/-! ### Theorem `thm:A`(2) and `thm:A`(3): subtile volumes, measure-disjointness, domain exchange -/

lemma prismVol_nonneg (S : Set (Fin d → ℝ)) : 0 ≤ ctx.prismVol S :=
  ENNReal.toReal_nonneg

lemma prismVol_mono {S T : Set (Fin d → ℝ)} (hST : S ⊆ T) (hT : volume (ctx.slab T 0 1) ≠ ⊤) :
    ctx.prismVol S ≤ ctx.prismVol T := by
  apply ENNReal.toReal_mono hT
  exact MeasureTheory.measure_mono fun w hw => ⟨hw.1, hw.2.1, hST hw.2.2⟩

lemma slab_subtile_translate_eq (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) (ha : psiR ctx.v a = 0) :
    volume (ctx.slab ((fun z => z + a) '' S) 0 1) = volume (ctx.slab S 0 1) := by
  have hpre : ctx.slab ((fun z => z + a) '' S) 0 1 =
      (fun w : Fin d → ℝ => w + (-a)) ⁻¹' ctx.slab S 0 1 := by
    ext w
    simp only [slab, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    have hpsi : psiR ctx.v (w + (-a)) = psiR ctx.v w := by
      rw [psiR_add', show psiR ctx.v (-a) = -psiR ctx.v a by simp [psiR], ha, neg_zero, add_zero]
    have hproj : proj ctx.u ctx.v (w + (-a)) = proj ctx.u ctx.v w - a := by
      have ha_proj : proj ctx.u ctx.v a = a := by
        ext r; simp [proj, ha]
      rw [proj_add, show proj ctx.u ctx.v (-a) = -proj ctx.u ctx.v a by
        ext r; simp [proj, psiR]; ring, ha_proj, sub_eq_add_neg]
    rw [hpsi, hproj]
    constructor
    · rintro ⟨h1, h2, z, hz, hzeq⟩
      refine ⟨h1, h2, ?_⟩
      have : proj ctx.u ctx.v w - a = z := by rw [← hzeq]; abel
      rwa [this]
    · rintro ⟨h1, h2, hz⟩
      exact ⟨h1, h2, proj ctx.u ctx.v w - a, hz, by abel⟩
  rw [hpre, MeasureTheory.measure_preimage_add_right]

lemma prismVol_translate (S : Set (Fin d → ℝ)) (a : Fin d → ℝ) (ha : psiR ctx.v a = 0) :
    ctx.prismVol ((fun z => z + a) '' S) = ctx.prismVol S := by
  simp only [prismVol]
  exact congrArg ENNReal.toReal (ctx.slab_subtile_translate_eq S a ha)

lemma slab_MR_image (S : Set (Fin d → ℝ)) :
    volume (ctx.slab ((fun z => MR F *ᵥ z) '' S) 0 1) =
      ENNReal.ofReal F.beta⁻¹ * volume (ctx.slab S 0 1) := by
  have himg : ctx.slab ((fun z => MR F *ᵥ z) '' S) 0 1 =
      (Matrix.toLin' (MR F)) '' ctx.slab S 0 F.beta⁻¹ := by
    ext w
    simp only [slab, Set.mem_ofPred_eq, Set.mem_image, Matrix.toLin'_apply]
    constructor
    · rintro ⟨h1, h2, s, hs, hseq⟩
      refine ⟨MinvR F *ᵥ w, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hps := ctx.psiR_MinvR_pow 1 w
        simp only [pow_one] at hps
        have hβ0 : 0 < F.beta := ctx.hβ_pos
        exact nonneg_of_mul_nonneg_right (by linarith) hβ0
      · have hps := ctx.psiR_MinvR_pow 1 w
        simp only [pow_one] at hps
        have hβ0 : 0 < F.beta := ctx.hβ_pos
        calc psiR ctx.v (MinvR F *ᵥ w)
            = F.beta⁻¹ * (F.beta * psiR ctx.v (MinvR F *ᵥ w)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hβ0.ne', one_mul]
          _ < F.beta⁻¹ * 1 := mul_lt_mul_of_pos_left (by rwa [hps]) (inv_pos.mpr hβ0)
          _ = F.beta⁻¹ := mul_one _
      · have hpr := ctx.proj_MinvR_pow 1 w
        simp only [pow_one] at hpr
        have hmr : MinvR F * MR F = 1 := by
          have h1' : (F.mat.det • F.mat.adjugate) * F.mat = 1 := mul_eq_one_comm.mp (mat_mul_inv F)
          have h2' : MinvR F * MR F = ((F.mat.det • F.mat.adjugate) * F.mat).map (Int.castRingHom ℝ) := by
            rw [Matrix.map_mul]; rfl
          rw [h2', h1']; simp
        rw [hpr, ← hseq, Matrix.mulVec_mulVec, hmr, Matrix.one_mulVec]
        exact hs
      · have hmr : MR F * MinvR F = 1 := by
          have h1' : F.mat * (F.mat.det • F.mat.adjugate) = 1 := mat_mul_inv F
          have h2' : MR F * MinvR F = (F.mat * (F.mat.det • F.mat.adjugate)).map (Int.castRingHom ℝ) := by
            rw [Matrix.map_mul]; rfl
          rw [h2', h1']; simp
        rw [Matrix.mulVec_mulVec, hmr, Matrix.one_mulVec]
    · rintro ⟨y, ⟨h1, h2, hy⟩, rfl⟩
      have hps := ctx.psiR_MR_pow 1 y
      simp only [pow_one] at hps
      have hβ0 : 0 < F.beta := ctx.hβ_pos
      refine ⟨by rw [hps]; exact mul_nonneg hβ0.le h1, ?_, ?_⟩
      · rw [hps]
        calc F.beta * psiR ctx.v y < F.beta * F.beta⁻¹ := mul_lt_mul_of_pos_left h2 hβ0
          _ = 1 := mul_inv_cancel₀ hβ0.ne'
      · refine ⟨proj ctx.u ctx.v y, hy, ?_⟩
        have hpr := ctx.proj_MR_pow 1 y
        simp only [pow_one] at hpr
        exact hpr.symm
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  have hdet : |(MR F).det| = 1 := by
    have : (MR F).det = (F.mat.det : ℝ) := by
      unfold MR; exact ((Int.castRingHom ℝ).map_det F.mat).symm
    rw [this, ← Int.cast_abs, F.unimodular, Int.cast_one]
  rw [hdet, ENNReal.ofReal_one, one_mul, ctx.slab_scale S (inv_pos.mpr ctx.hβ_pos)]

lemma prismVol_MR (S : Set (Fin d → ℝ)) :
    ctx.prismVol ((fun z => MR F *ᵥ z) '' S) = F.beta⁻¹ * ctx.prismVol S := by
  change (volume (ctx.slab ((fun z => MR F *ᵥ z) '' S) 0 1)).toReal =
    F.beta⁻¹ * (volume (ctx.slab S 0 1)).toReal
  rw [ctx.slab_MR_image, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ctx.hβ_pos.le)]

private lemma slab_rauzSubtile_measurable (σ : ℕ → F.ι) (i : Fin d) :
    MeasurableSet (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1) :=
  (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
    ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
      ((rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_add
        i).measurableSet.preimage ctx.proj_continuous.measurable))

private lemma rauzSubtile_isCompact (σ : ℕ → F.ι) (i : Fin d) :
    IsCompact (rauzSubtile F σ ctx.u ctx.v ctx.normH i) := by
  have hc0 := rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
    ctx.hnorm_add i
  obtain ⟨C, hC0, hC⟩ := ctx.hnorm_coercive
  refine (isCompact_closedBall (0 : Fin d → ℝ) (C * (ctx.c₁ / (1 - ctx.nu)))).of_isClosed_subset hc0 ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC z).trans (mul_le_mul_of_nonneg_left (ctx.subtile_bound σ i hz) hC0)

private lemma volume_inter_eq_zero_of_union_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {S : α → Set (Fin d → ℝ)} (hmeas : ∀ a, MeasurableSet (S a))
    (hfin : ∀ a, volume (S a) ≠ ⊤)
    (heq : volume (⋃ a, S a) = ∑ a, volume (S a))
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    volume (S a₁ ∩ S a₂) = 0 := by
  have hunion_le : volume (⋃ a, S a) ≤ volume (S a₁ ∪ S a₂) +
      ∑ a ∈ (Finset.univ.erase a₁).erase a₂, volume (S a) := by
    have hcov : (⋃ a, S a) ⊆ (S a₁ ∪ S a₂) ∪ ⋃ a ∈ (Finset.univ.erase a₁).erase a₂, S a := by
      intro w hw
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      obtain ⟨a, ha⟩ := hw
      by_cases h1 : a = a₁
      · left; left; rwa [← h1]
      · by_cases h2 : a = a₂
        · left; right; rwa [← h2]
        · right; exact ⟨a, ⟨h2, h1⟩, ha⟩
    exact (MeasureTheory.measure_mono hcov).trans
      ((MeasureTheory.measure_union_le _ _).trans
        (add_le_add_right (MeasureTheory.measure_biUnion_finset_le ((Finset.univ.erase a₁).erase a₂) S)
          (volume (S a₁ ∪ S a₂))))
  have hsplit_sum : ∑ a : α, volume (S a) =
      (volume (S a₁) + volume (S a₂)) +
        ∑ a ∈ (Finset.univ.erase a₁).erase a₂, volume (S a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩)]
    ring
  rw [heq, hsplit_sum] at hunion_le
  have hsum_fin : (∑ a ∈ (Finset.univ.erase a₁).erase a₂, volume (S a)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ => hfin a
  have h12 : volume (S a₁) + volume (S a₂) ≤ volume (S a₁ ∪ S a₂) :=
    ENNReal.le_of_add_le_add_right hsum_fin hunion_le
  have hui := MeasureTheory.measure_union_add_inter (μ := volume) (S a₁) (hmeas a₂)
  have hfin12 : volume (S a₁ ∪ S a₂) ≠ ⊤ :=
    (lt_of_le_of_lt (MeasureTheory.measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨(hfin a₁).lt_top, (hfin a₂).lt_top⟩)).ne
  have : volume (S a₁ ∩ S a₂) ≤ 0 :=
    (ENNReal.add_le_add_iff_left hfin12).mp (by rw [hui, add_zero]; exact h12)
  exact le_antisymm this bot_le

lemma iter_one_count_eq_mat (s : F.ι) (i j : Fin d) :
    (((F.subst s).iter 1 j).count i : ℝ) = (F.mat i j : ℝ) := by
  have hab := congrFun (segWord_ab F (fun _ => s) 0 1 j) i
  have hseg : segWord F (fun _ => s) 0 1 j = (F.subst s).iter 1 j := by
    simp [segWord]
  rw [hseg] at hab
  have hlhs : ((F.mat ^ 1) *ᵥ Pi.single j 1) i = F.mat i j := by
    simp [pow_one, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hab
  have hrhs : (ab ((F.subst s).iter 1 j)) i = (((F.subst s).iter 1 j).count i : ℤ) := rfl
  have hint : (((F.subst s).iter 1 j).count i : ℤ) = F.mat i j := by
    rw [← hrhs, hab]
  exact_mod_cast hint

lemma sum_fin_count_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (∑ k : Fin l.length, if l[k] = a then (1 : ℝ) else 0) = (l.count a : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.count_cons]
    have hsum : (∑ i : Fin xs.length, if (x :: xs)[i.succ] = a then (1 : ℝ) else 0) =
        (xs.count a : ℝ) :=
      (Finset.sum_congr rfl (fun _ _ => rfl)).trans ih
    rw [hsum]
    change (if x = a then (1 : ℝ) else 0) + (xs.count a : ℝ) =
      ((xs.count a + if x == a then 1 else 0 : ℕ) : ℝ)
    by_cases hxa : x = a
    · simp [hxa]; ring
    · simp [hxa]

/-- **Theorem `thm:A`(2) (measure-disjoint set equation)** (`sadic_common_matrix_Rust_Claude.tex`):
Every set equation `R_σ(i) = ⋃_{p' i <+: σ₀(j)} (M R_{Σσ}(j) + π l(p'))` is measure-disjoint,
and `prismVol (R_σ(i)) = β⁻¹ ∑_j M_{i j} prismVol (R_{Σσ}(j))`. -/
theorem subtile_setEq_measure_disjoint (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) :
    (∀ i : Fin d, ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      F.beta⁻¹ * ∑ j : Fin d, (F.mat i j : ℝ) *
        ctx.prismVol (rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j)) ∧
    (∀ (i : Fin d) (j₁ j₂ : Fin d) (p₁ p₂ : List (Fin d)),
      p₁ ++ [i] <+: (F.subst (σ 0)).iter 1 j₁ →
      p₂ ++ [i] <+: (F.subst (σ 0)).iter 1 j₂ →
      (j₁, p₁) ≠ (j₂, p₂) →
      ctx.prismVol
        (((fun w => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p₁))) ''
            rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j₁) ∩
         ((fun w => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p₂))) ''
            rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j₂)) = 0) := by
  let σ' := fun k => σ (1 + k)
  let piece (j : Fin d) (p : List (Fin d)) : Set (Fin d → ℝ) :=
    (fun w => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p))) ''
      rauzSubtile F σ' ctx.u ctx.v ctx.normH j
  have hpiece_vol : ∀ j p,
      volume (ctx.slab (piece j p) 0 1) =
        ENNReal.ofReal F.beta⁻¹ * volume (ctx.slab (rauzSubtile F σ' ctx.u ctx.v ctx.normH j) 0 1) := by
    intro j p
    have himg : piece j p =
        (fun z => z + proj ctx.u ctx.v (zR (ab p))) ''
          ((fun w => MR F *ᵥ w) '' rauzSubtile F σ' ctx.u ctx.v ctx.normH j) := by
      ext z; simp only [piece, Set.mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨MR F *ᵥ w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [himg, ctx.slab_subtile_translate_eq _ _ (psiR_proj ctx.u ctx.v _ ctx.huv), ctx.slab_MR_image]
  have hpiece_meas : ∀ j p,
      MeasurableSet (ctx.slab (piece j p) 0 1) := by
    intro j p
    have hclosed : IsClosed (piece j p) := by
      have hc1 : IsCompact (rauzSubtile F σ' ctx.u ctx.v ctx.normH j) :=
        ctx.rauzSubtile_isCompact σ' j
      have hcont : Continuous fun w : Fin d → ℝ => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p)) :=
        (Matrix.toLin' (MR F)).continuous_of_finiteDimensional.add continuous_const
      exact (hc1.image hcont).isClosed
    exact (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
      ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
        (hclosed.measurableSet.preimage ctx.proj_continuous.measurable))
  -- Index set of pieces for each `i`
  let idx (i : Fin d) := Σ j : Fin d, { k : Fin ((F.subst (σ 0)).iter 1 j).length //
    ((F.subst (σ 0)).iter 1 j)[k] = i }
  let pieceIdx (i : Fin d) (α : idx i) : Set (Fin d → ℝ) :=
    piece α.1 (((F.subst (σ 0)).iter 1 α.1).take α.2.1)
  have hdecomp : ∀ i : Fin d,
      rauzSubtile F σ ctx.u ctx.v ctx.normH i = ⋃ α : idx i, pieceIdx i α := by
    intro i; ext z
    rw [rauzSubtile_set_eq F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_nonneg
      ctx.hnorm_eq_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm
      ctx.hcontr ctx.hproper 1 i z]
    simp only [Set.mem_iUnion, segWord, List.flatMap_singleton, pieceIdx, piece, Set.mem_image]
    constructor
    · rintro ⟨j, p', w, hp, hw, rfl⟩
      have hlen : p'.length < ((F.subst (σ 0)).iter 1 j).length := by
        have := hp.length_le; simp at this; omega
      have hget : ((F.subst (σ 0)).iter 1 j)[p'.length] = i := by
        obtain ⟨s, hs⟩ := hp; simp [← hs]
      have htake : ((F.subst (σ 0)).iter 1 j).take p'.length = p' := by
        obtain ⟨s, hs⟩ := hp; rw [← hs]; simp
      refine ⟨⟨j, ⟨⟨p'.length, hlen⟩, hget⟩⟩, w, hw, ?_⟩
      rw [htake]; ext r; simp [MR, Matrix.mulVec, dotProduct, eq_intCast, pow_one]; rfl
    · rintro ⟨⟨j, ⟨k, hk⟩⟩, w, hw, rfl⟩
      refine ⟨j, ((F.subst (σ 0)).iter 1 j).take k, w, ?_, hw, ?_⟩
      · have h := List.take_prefix (k.val + 1) ((F.subst (σ 0)).iter 1 j)
        rw [List.take_succ_eq_append_getElem k.isLt] at h
        change List.take (k : ℕ) ((F.subst (σ 0)).iter 1 j) ++ [i] <+: (F.subst (σ 0)).iter 1 j
        rw [← hk]; exact h
      · ext r; simp [MR, Matrix.mulVec, dotProduct, eq_intCast, pow_one]; rfl
  have hslab_union : ∀ i : Fin d,
      ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1 =
        ⋃ α : idx i, ctx.slab (pieceIdx i α) 0 1 := by
    intro i; ext w
    simp only [slab, Set.mem_ofPred_eq, Set.mem_iUnion, hdecomp i]
    constructor
    · rintro ⟨h1, h2, α, hα⟩; exact ⟨α, h1, h2, hα⟩
    · rintro ⟨α, h1, h2, hα⟩; exact ⟨h1, h2, α, hα⟩
  have hle_i : ∀ i : Fin d,
      ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) ≤
        ∑ α : idx i, ctx.prismVol (pieceIdx i α) := by
    intro i
    have hfin : ∀ α : idx i, volume (ctx.slab (pieceIdx i α) 0 1) ≠ ⊤ := fun α => by
      rw [hpiece_vol]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ctx.slab_subtile_finite σ' α.1)
    have hm := MeasureTheory.measure_iUnion_le (μ := volume) (fun α : idx i => ctx.slab (pieceIdx i α) 0 1)
    rw [← hslab_union i, tsum_fintype] at hm
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun α _ => hfin α) hm
    rwa [ENNReal.toReal_sum (fun α _ => hfin α)] at hto
  have hsum_idx : ∀ i : Fin d,
      (∑ α : idx i, ctx.prismVol (pieceIdx i α)) =
        F.beta⁻¹ * ∑ j : Fin d, (F.mat i j : ℝ) *
          ctx.prismVol (rauzSubtile F σ' ctx.u ctx.v ctx.normH j) := by
    intro i
    have hterm : ∀ α : idx i, ctx.prismVol (pieceIdx i α) =
        F.beta⁻¹ * ctx.prismVol (rauzSubtile F σ' ctx.u ctx.v ctx.normH α.1) := fun α => by
      change (volume (ctx.slab (pieceIdx i α) 0 1)).toReal =
        F.beta⁻¹ * (volume (ctx.slab (rauzSubtile F σ' ctx.u ctx.v ctx.normH α.1) 0 1)).toReal
      simp only [pieceIdx, hpiece_vol, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr ctx.hβ_pos.le)]
    simp only [hterm]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← iter_one_count_eq_mat (σ 0) i j, ← sum_fin_count_eq_count]
    classical
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul,
      Finset.sum_boole]
    ring
  have hsum_total :
      (∑ i : Fin d, ctx.v i * ∑ α : idx i, ctx.prismVol (pieceIdx i α)) = 1 := by
    simp_rw [hsum_idx]
    calc ∑ i : Fin d, ctx.v i * (F.beta⁻¹ * ∑ j : Fin d, (F.mat i j : ℝ) *
            ctx.prismVol (rauzSubtile F σ' ctx.u ctx.v ctx.normH j))
        = F.beta⁻¹ * ∑ j : Fin d, (∑ i : Fin d, ctx.v i * (F.mat i j : ℝ)) *
            ctx.prismVol (rauzSubtile F σ' ctx.u ctx.v ctx.normH j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = F.beta⁻¹ * ∑ j : Fin d, (F.beta * ctx.v j) *
            ctx.prismVol (rauzSubtile F σ' ctx.u ctx.v ctx.normH j) := by
          refine congrArg (F.beta⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
          rw [ctx.hv_left j]
      _ = ctx.volumeA σ' := by
          simp only [volumeA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hβ0 : F.beta ≠ 0 := ctx.hβ_pos.ne'
          field_simp
      _ = 1 := ctx.volumeA_eq_one hnt σ'
  have hvolA_eq : ∑ i : Fin d, ctx.v i * ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) = 1 :=
    ctx.volumeA_eq_one hnt σ
  have heq_i : ∀ i : Fin d,
      ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
        ∑ α : idx i, ctx.prismVol (pieceIdx i α) := by
    intro i
    by_contra hne
    have hlt : ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) <
        ∑ α : idx i, ctx.prismVol (pieceIdx i α) := lt_of_le_of_ne (hle_i i) hne
    have hsum_lt : (∑ r : Fin d, ctx.v r * ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH r)) <
        ∑ r : Fin d, ctx.v r * ∑ α : idx r, ctx.prismVol (pieceIdx r α) := by
      refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hle_i r) (ctx.hv_pos r).le) ?_
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (ctx.hv_pos i)⟩
    linarith
  refine ⟨fun i => (heq_i i).trans (hsum_idx i), ?_⟩
  intro i j₁ j₂ p₁ p₂ hp₁ hp₂ hne
  have hlen1 : p₁.length < ((F.subst (σ 0)).iter 1 j₁).length := by
    have := hp₁.length_le; simp at this; omega
  have hget1 : ((F.subst (σ 0)).iter 1 j₁)[p₁.length] = i := by
    obtain ⟨s, hs⟩ := hp₁; simp [← hs]
  have htake1 : ((F.subst (σ 0)).iter 1 j₁).take p₁.length = p₁ := by
    obtain ⟨s, hs⟩ := hp₁; rw [← hs]; simp
  have hlen2 : p₂.length < ((F.subst (σ 0)).iter 1 j₂).length := by
    have := hp₂.length_le; simp at this; omega
  have hget2 : ((F.subst (σ 0)).iter 1 j₂)[p₂.length] = i := by
    obtain ⟨s, hs⟩ := hp₂; simp [← hs]
  have htake2 : ((F.subst (σ 0)).iter 1 j₂).take p₂.length = p₂ := by
    obtain ⟨s, hs⟩ := hp₂; rw [← hs]; simp
  let α₁ : idx i := ⟨j₁, ⟨⟨p₁.length, hlen1⟩, hget1⟩⟩
  let α₂ : idx i := ⟨j₂, ⟨⟨p₂.length, hlen2⟩, hget2⟩⟩
  have hne_α : α₁ ≠ α₂ := by
    intro heq
    apply hne
    have h1 := congrArg Sigma.fst heq
    dsimp only [α₁, α₂] at h1
    subst h1
    have h2 := congrArg (fun x : idx i => x.2.1.val) heq
    dsimp only [α₁, α₂] at h2
    congr 1
    rw [← htake1, ← htake2, h2]
  have hsub1 : piece j₁ p₁ = pieceIdx i α₁ := by simp [pieceIdx, α₁, htake1]
  have hsub2 : piece j₂ p₂ = pieceIdx i α₂ := by simp [pieceIdx, α₂, htake2]
  change ctx.prismVol (piece j₁ p₁ ∩ piece j₂ p₂) = 0
  rw [hsub1, hsub2]
  have hfin : ∀ α : idx i, volume (ctx.slab (pieceIdx i α) 0 1) ≠ ⊤ := fun α => by
    rw [hpiece_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ctx.slab_subtile_finite σ' α.1)
  have hmeas : ∀ α : idx i, MeasurableSet (ctx.slab (pieceIdx i α) 0 1) := fun α => hpiece_meas α.1 _
  have hslab_eq : volume (⋃ α : idx i, ctx.slab (pieceIdx i α) 0 1) =
      ∑ α : idx i, volume (ctx.slab (pieceIdx i α) 0 1) := by
    have h1 := congrArg ENNReal.ofReal (heq_i i)
    change ENNReal.ofReal (volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i) 0 1)).toReal =
      ENNReal.ofReal (∑ α : idx i, (volume (ctx.slab (pieceIdx i α) 0 1)).toReal) at h1
    have hmle := MeasureTheory.measure_iUnion_le (μ := volume) (fun α : idx i => ctx.slab (pieceIdx i α) 0 1)
    rw [tsum_fintype] at hmle
    rw [hslab_union i, ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun α _ => hfin α)
      hmle), ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)] at h1
    refine h1.trans (Finset.sum_congr rfl fun α _ => ENNReal.ofReal_toReal (hfin α))
  have hinter_eq : ctx.slab (pieceIdx i α₁ ∩ pieceIdx i α₂) 0 1 =
      ctx.slab (pieceIdx i α₁) 0 1 ∩ ctx.slab (pieceIdx i α₂) 0 1 := by
    ext w; simp [slab]; tauto
  change (volume (ctx.slab (pieceIdx i α₁ ∩ pieceIdx i α₂) 0 1)).toReal = 0
  rw [hinter_eq]
  have hnull : volume (ctx.slab (pieceIdx i α₁) 0 1 ∩ ctx.slab (pieceIdx i α₂) 0 1) = 0 :=
    volume_inter_eq_zero_of_union_eq_sum hmeas hfin hslab_eq hne_α
  rw [hnull, ENNReal.toReal_zero]

/-- **Theorem `thm:A`(2)** (`sadic_common_matrix_Rust_Claude.tex`):
The normalized subtile volumes satisfy `prismVol (R_σ(i)) = u_i / ⟨v, u⟩` for every `i`. -/
theorem subtile_prismVol_eq (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) (i : Fin d) :
    ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ctx.u i / (∑ j : Fin d, ctx.v j * ctx.u j) := by
  let a (ρ : ℕ → F.ι) : Fin d → ℝ := fun j =>
    ctx.prismVol (rauzSubtile F ρ ctx.u ctx.v ctx.normH j)
  have hrec : ∀ ρ : ℕ → F.ι, a ρ = F.beta⁻¹ • (MR F *ᵥ a (fun k => ρ (1 + k))) := by
    intro ρ; ext j
    simp only [a, Pi.smul_apply, smul_eq_mul, MR, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
    exact (ctx.subtile_setEq_measure_disjoint hnt ρ).1 j
  have hrec_pow : ∀ n : ℕ, a σ = (F.beta⁻¹ ^ n) • (MR F ^ n *ᵥ a (fun k => σ (n + k))) := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_smul, Matrix.one_mulVec, zero_add]
    | succ n ih =>
      rw [ih, hrec (fun k => σ (n + k))]
      have hsh : (fun k => σ (n + (1 + k))) = fun k => σ (n + 1 + k) := by
        ext k; congr 1; ring
      rw [hsh, Matrix.mulVec_smul, smul_smul, pow_succ, pow_succ, ← Matrix.mulVec_mulVec]
  have hvu_ne : (∑ j : Fin d, ctx.v j * ctx.u j) ≠ 0 := by
    intro h0
    have hpsi : psiR ctx.v ctx.u = 0 := h0
    have h1 := ctx.psiR_ubar
    simp only [ubar, psiR, Pi.smul_apply, smul_eq_mul] at h1
    have : ∑ i, ctx.v i * ((∑ j, ctx.v j * ctx.u j)⁻¹ * ctx.u i) = 0 := by
      simp [h0]
    linarith
  let c₀ : ℝ := (∑ j : Fin d, ctx.v j * ctx.u j)⁻¹
  have hproj_a : ∀ ρ : ℕ → F.ι,
      a ρ = proj ctx.u ctx.v (a ρ) + c₀ • ctx.u := by
    intro ρ; ext j
    have hva : ∑ r : Fin d, ctx.v r * a ρ r = 1 := ctx.volumeA_eq_one hnt ρ
    simp only [proj, ubar, psiR, hva, one_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, c₀]
    ring
  have hF : ∀ n : ℕ, F.beta ^ n • (a σ - c₀ • ctx.u) =
      MR F ^ n *ᵥ proj ctx.u ctx.v (a (fun k => σ (n + k))) := by
    intro n
    have h1 := hrec_pow n
    rw [hproj_a (fun k => σ (n + k)), Matrix.mulVec_add, Matrix.mulVec_smul,
      ctx.MR_pow_mulVec_u n] at h1
    have hβn : F.beta ^ n ≠ 0 := (pow_pos ctx.hβ_pos n).ne'
    have h2 : F.beta ^ n • a σ =
        MR F ^ n *ᵥ proj ctx.u ctx.v (a (fun k => σ (n + k))) + (F.beta ^ n * c₀) • ctx.u := by
      rw [h1]
      simp only [smul_add, smul_smul, inv_pow]
      congr 1
      · rw [mul_inv_cancel₀ hβn, one_smul]
      · congr 1; field_simp
    rw [smul_sub, h2, smul_smul]
    abel
  -- Uniform bound on `normH (proj u v (a ρ))`
  let vmax : ℝ := Finset.univ.inf' Finset.univ_nonempty ctx.v
  have hvmin_pos : 0 < vmax := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => ctx.hv_pos j
  let Bbox : Set (Fin d → ℝ) := { z | ∀ j, 0 ≤ z j ∧ z j ≤ vmax⁻¹ }
  have hB_cpt : IsCompact Bbox := by
    rw [show Bbox = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) vmax⁻¹) from by
      ext z; simp only [Bbox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]; rfl]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hB_ne : Bbox.Nonempty := ⟨0, fun _ => ⟨le_rfl, (inv_pos.mpr hvmin_pos).le⟩⟩
  have hcont_n : Continuous fun z : Fin d → ℝ => ctx.normH (proj ctx.u ctx.v z) :=
    ctx.hnorm_cont.comp ctx.proj_continuous
  obtain ⟨zmax, _, hzmax⟩ := hB_cpt.exists_isMaxOn hB_ne hcont_n.continuousOn
  set M₀ := ctx.normH (proj ctx.u ctx.v zmax)
  have ha_mem : ∀ ρ : ℕ → F.ι, a ρ ∈ Bbox := fun ρ j => by
    refine ⟨ctx.prismVol_nonneg _, ?_⟩
    have hle : ctx.v j * a ρ j ≤ 1 := by
      rw [← ctx.volumeA_eq_one hnt ρ]
      exact Finset.single_le_sum (fun r _ => mul_nonneg (ctx.hv_pos r).le (ctx.prismVol_nonneg _))
        (Finset.mem_univ j)
    have h1 : a ρ j ≤ (ctx.v j)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (ctx.hv_pos j)]; linarith
    exact h1.trans (inv_anti₀ hvmin_pos (Finset.inf'_le ctx.v (Finset.mem_univ j)))
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  have hcontr_pow : ∀ (m : ℕ) (z : Fin d → ℝ), proj ctx.u ctx.v z = z →
      ctx.normH (MR F ^ m *ᵥ z) ≤ ctx.nu ^ m * ctx.normH z :=
    fun m z hz => ctx.normH_MR_pow m z hz
  have hbound : ∀ n : ℕ, ‖a σ - c₀ • ctx.u‖ ≤ Cc * M₀ * (ctx.nu / F.beta) ^ n := by
    intro n
    have h1 := congrArg norm (hF n)
    rw [norm_smul, Real.norm_of_nonneg (pow_pos ctx.hβ_pos n).le] at h1
    have h2 : ‖MR F ^ n *ᵥ proj ctx.u ctx.v (a (fun k => σ (n + k)))‖ ≤
        Cc * (ctx.nu ^ n * M₀) := by
      calc ‖MR F ^ n *ᵥ proj ctx.u ctx.v (a (fun k => σ (n + k)))‖
          ≤ Cc * ctx.normH (MR F ^ n *ᵥ proj ctx.u ctx.v (a (fun k => σ (n + k)))) := hCc _
        _ ≤ Cc * (ctx.nu ^ n * ctx.normH (proj ctx.u ctx.v (a (fun k => σ (n + k))))) :=
            mul_le_mul_of_nonneg_left (hcontr_pow n _ (proj_idem _ _ _)) hCc0
        _ ≤ Cc * (ctx.nu ^ n * M₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hzmax (ha_mem _)) (pow_nonneg ctx.hnu0 n)) hCc0
    rw [← h1] at h2
    have hβn : 0 < F.beta ^ n := pow_pos ctx.hβ_pos n
    rw [← le_div_iff₀' hβn] at h2
    calc ‖a σ - c₀ • ctx.u‖
        ≤ Cc * (ctx.nu ^ n * M₀) / F.beta ^ n := h2
      _ = Cc * M₀ * (ctx.nu / F.beta) ^ n := by rw [div_pow]; ring
  have hlim : Filter.Tendsto (fun n : ℕ => Cc * M₀ * (ctx.nu / F.beta) ^ n) Filter.atTop (nhds 0) := by
    have h0 : 0 ≤ ctx.nu / F.beta := div_nonneg ctx.hnu0 ctx.hβ_pos.le
    have h1 : ctx.nu / F.beta < 1 := (div_lt_one ctx.hβ_pos).mpr (ctx.hnu1.trans ctx.hβ)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (Cc * M₀)
  have hnorm0 : ‖a σ - c₀ • ctx.u‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hbound n) (norm_nonneg _)
  have heq : a σ = c₀ • ctx.u := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hi := congrFun heq i
  simpa only [a, Pi.smul_apply, smul_eq_mul, c₀, div_eq_inv_mul] using hi

/-- **Theorem `thm:A`(3) (positivity and measure-disjointness of subtiles)** (`sadic_common_matrix_Rust_Claude.tex`):
Each `R_σ(i)` has positive volume, and distinct subtiles `R_σ(i)` and `R_σ(j)` are measure-disjoint. -/
theorem subtile_prismVol_pos (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) (i : Fin d) :
    0 < ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) := by
  let a : Fin d → ℝ := fun j => ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH j)
  have heq : ∀ j, a j = ctx.u j / (∑ r : Fin d, ctx.v r * ctx.u r) :=
    ctx.subtile_prismVol_eq hnt σ
  have hsum : ∑ j : Fin d, ctx.v j * a j = 1 := ctx.volumeA_eq_one hnt σ
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, 0 < a j₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∀ j, a j = 0 := fun j => le_antisymm (hall j) (ctx.prismVol_nonneg _)
    simp [h0] at hsum
  have hMRa : MR F ^ ctx.n₀ *ᵥ a = F.beta ^ ctx.n₀ • a := by
    have ha_eq : a = (∑ r : Fin d, ctx.v r * ctx.u r)⁻¹ • ctx.u := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, heq j, div_eq_inv_mul]
    rw [ha_eq, Matrix.mulVec_smul, ctx.MR_pow_mulVec_u ctx.n₀, smul_smul, smul_smul, mul_comm]
  have hpos_mul : 0 < (MR F ^ ctx.n₀ *ᵥ a) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos' (fun r _ => mul_nonneg (ctx.MR_pow_pos i r).le (ctx.prismVol_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (ctx.MR_pow_pos i j₀) hj₀⟩
  rw [hMRa, Pi.smul_apply, smul_eq_mul] at hpos_mul
  exact (mul_pos_iff_of_pos_left (pow_pos ctx.hβ_pos ctx.n₀)).mp hpos_mul

theorem subtile_pair_measure_disjoint (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι)
    {i j : Fin d} (hij : i ≠ j) :
    ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i ∩
      rauzSubtile F σ ctx.u ctx.v ctx.normH j) = 0 := by
  have hnull := (ctx.tiling_of_no_trap hnt σ 0).2.2
  have hsub : ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i ∩
      rauzSubtile F σ ctx.u ctx.v ctx.normH j) 0 1 ⊆
      { y : Fin d → ℝ | ctx.multH σ 0 (proj ctx.u ctx.v y) ≠ 1 } := by
    intro w hw
    simp only [slab, Set.mem_ofPred_eq, Set.mem_inter_iff] at hw
    have hpsi0 : psi ctx.v 0 = 0 := by simp [psi]
    have hgi : Gamma ctx.v 0 0 i := ⟨hpsi0.ge, by rw [hpsi0, zero_add]; exact ctx.hv_pos i⟩
    have hgj : Gamma ctx.v 0 0 j := ⟨hpsi0.ge, by rw [hpsi0, zero_add]; exact ctx.hv_pos j⟩
    have hmem_i : ((0 : Fin d → ℤ), i) ∈
        { p : (Fin d → ℤ) × Fin d | Gamma ctx.v 0 p.1 p.2 ∧
          proj ctx.u ctx.v w - proj ctx.u ctx.v (zR p.1) ∈
            rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 } := by
      refine ⟨hgi, ?_⟩
      have hz0 : proj ctx.u ctx.v (zR (0 : Fin d → ℤ)) = 0 := by
        ext r; simp [proj, zR, psiR]
      simpa [hz0] using hw.2.2.1
    have hmem_j : ((0 : Fin d → ℤ), j) ∈
        { p : (Fin d → ℤ) × Fin d | Gamma ctx.v 0 p.1 p.2 ∧
          proj ctx.u ctx.v w - proj ctx.u ctx.v (zR p.1) ∈
            rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 } := by
      refine ⟨hgj, ?_⟩
      have hz0 : proj ctx.u ctx.v (zR (0 : Fin d → ℤ)) = 0 := by
        ext r; simp [proj, zR, psiR]
      simpa [hz0] using hw.2.2.2
    have hfin := (ctx.tiling_of_no_trap hnt σ 0).2.1 (proj ctx.u ctx.v w) (ctx.c₁ / (1 - ctx.nu))
    have hfin' : { p : (Fin d → ℤ) × Fin d | Gamma ctx.v 0 p.1 p.2 ∧
        proj ctx.u ctx.v w - proj ctx.u ctx.v (zR p.1) ∈
          rauzSubtile F σ ctx.u ctx.v ctx.normH p.2 }.Finite := by
      refine hfin.subset ?_
      rintro ⟨x, r⟩ ⟨hgam, hmem⟩
      refine ⟨hgam, ?_⟩
      have hneg : proj ctx.u ctx.v (zR x) - proj ctx.u ctx.v w =
          -(proj ctx.u ctx.v w - proj ctx.u ctx.v (zR x)) := by abel
      rw [hneg, ctx.hnorm_neg]
      exact ctx.subtile_bound σ r hmem
    have h2 : 2 ≤ ctx.multH σ 0 (proj ctx.u ctx.v w) := by
      unfold multH
      exact (Set.one_lt_ncard hfin').mpr ⟨(0, i), hmem_i, (0, j), hmem_j, by simp [hij]⟩
    change ctx.multH σ 0 (proj ctx.u ctx.v w) ≠ 1
    omega
  have hv0 : volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i ∩
      rauzSubtile F σ ctx.u ctx.v ctx.normH j) 0 1) = 0 :=
    MeasureTheory.measure_mono_null hsub hnull
  change (volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH i ∩
      rauzSubtile F σ ctx.u ctx.v ctx.normH j) 0 1)).toReal = 0
  rw [hv0, ENNReal.toReal_zero]





/-- **Theorem `thm:A`(3) (Rauzy domain exchange)** (`sadic_common_matrix_Rust_Claude.tex`):
`⋃_i (R_σ(i) + π e_i) = ⋃_i R_σ(i)`, and the translated pieces are measure-disjoint. -/
theorem rauz_domain_exchange (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) :
    ((⋃ i : Fin d, (fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (∀ {i j : Fin d}, i ≠ j →
      ctx.prismVol
        (((fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
          rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∩
         ((fun z => z + proj ctx.u ctx.v (zR (Pi.single j 1))) ''
          rauzSubtile F σ ctx.u ctx.v ctx.normH j)) = 0) := by
  let Rset : Set (Fin d → ℝ) := ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i
  have hR_closed : IsClosed Rset :=
    isClosed_iUnion_of_finite fun i =>
      rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_add i
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  have hMR_pow_comm : ∀ (m : ℕ) (a : Fin d → ℤ),
      proj ctx.u ctx.v (zR ((F.mat ^ m) *ᵥ a)) = MR F ^ m *ᵥ proj ctx.u ctx.v (zR a) := by
    intro m a
    induction m generalizing a with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h1 := ctx.hcomm ((F.mat ^ m) *ᵥ a)
      change (proj ctx.u ctx.v fun i => ↑((F.mat *ᵥ F.mat ^ m *ᵥ a) i)) = _
      rw [h1]
      have h2 : (fun r => ∑ j : Fin d, (F.mat r j : ℝ) * proj ctx.u ctx.v (fun k => (((F.mat ^ m) *ᵥ a) k : ℝ)) j) =
          MR F *ᵥ proj ctx.u ctx.v (fun k => (((F.mat ^ m) *ᵥ a) k : ℝ)) := rfl
      change (MR F *ᵥ proj ctx.u ctx.v (zR (F.mat ^ m *ᵥ a))) = _
      rw [ihm, pow_succ', Matrix.mulVec_mulVec]
  have hzR_add : ∀ a b : Fin d → ℤ, zR (a + b) = zR a + zR b := fun a b => by
    ext r; simp [zR]
  have hcontr_pow : ∀ (m : ℕ) (x : Fin d → ℝ), proj ctx.u ctx.v x = x →
      ctx.normH (MR F ^ m *ᵥ x) ≤ ctx.nu ^ m * ctx.normH x :=
    fun m x hx => ctx.normH_MR_pow m x hx
  have h1s : ∀ i : Fin d, ab [i] = Pi.single i 1 := fun i => by
    ext r; simp only [ab, Pi.single_apply, List.count_cons, List.count_nil, zero_add]
    by_cases h : r = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hcov_set : (⋃ i : Fin d, (fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH i) = Rset := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Rset]
    constructor
    · rintro ⟨i, w, hw, rfl⟩
      -- Show `w + π e_i ∈ closure Rset = Rset`
      rw [← Set.mem_iUnion]
      change w + proj ctx.u ctx.v (zR (Pi.single i 1)) ∈ Rset
      rw [← hR_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have h0 : 0 ≤ ctx.nu := ctx.hnu0
      have h1 : ctx.nu < 1 := ctx.hnu1
      -- Pick N large enough so `(Cc * (2 * B + max_k normH (π e_k))) * nu^N < ε`
      let B := ctx.c₁ / (1 - ctx.nu)
      let M_e := Finset.univ.sup' Finset.univ_nonempty fun k : Fin d =>
        ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1)))
      have hlim : Filter.Tendsto (fun N : ℕ => Cc * (2 * B + M_e) * ctx.nu ^ N) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (Cc * (2 * B + M_e))
      obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
      have hN' : Cc * (2 * B + M_e) * ctx.nu ^ N < ε := hN
      obtain ⟨q, hq_mem, hqw⟩ := rauzSubtile_dist_approx F σ ctx.u ctx.v ctx.normH ctx.hnorm_zero
        ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N i w hw
      obtain ⟨k, p, hp_pref, hq_eq⟩ := hq_mem
      -- Check if `p ++ [i]` is a proper prefix of `segWord F σ 0 N k`
      by_cases hfull : p ++ [i] = segWord F σ 0 N k
      · -- `q + π e_i = MR^N (π e_k)` has `normH ≤ M_e * nu^N`
        have hzero_mem : ∃ j : Fin d, ∃ y ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH j,
            ctx.normH y ≤ B * ctx.nu ^ N := by
          have hseg_ne : segWord F σ 0 N k ≠ [] := by
            intro he; rw [he] at hfull; simp at hfull
          obtain ⟨j, t, ht⟩ := List.exists_cons_of_ne_nil hseg_ne
          have h0_app : (0 : Fin d → ℝ) ∈ approxSubtile F σ ctx.u ctx.v N j := by
            refine ⟨k, [], ⟨t, by simp [ht]⟩, ?_⟩
            ext r; simp [ab, proj, zR, psiR]
          obtain ⟨y, hy_mem, hy_dist⟩ := approx_dist_rauzSubtile F σ ctx.u ctx.v ctx.normH
            ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1
            ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N j 0 h0_app
          exact ⟨j, y, hy_mem, by simpa using hy_dist⟩
        obtain ⟨j, y, hy_mem, hy_norm⟩ := hzero_mem
        refine ⟨y, Set.mem_iUnion.mpr ⟨j, hy_mem⟩, ?_⟩
        have hqp : q + proj ctx.u ctx.v (zR (Pi.single i 1)) =
            MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1)) := by
          rw [hq_eq]
          change proj ctx.u ctx.v (zR (ab p)) + proj ctx.u ctx.v (zR (Pi.single i 1)) = _
          rw [← proj_add ctx.u ctx.v, ← hzR_add]
          have hab_p : ab p + Pi.single i 1 = ab (p ++ [i]) := by rw [← h1s i, ab_app]
          rw [hab_p, hfull, ← hMR_pow_comm N (Pi.single k 1)]
          congr 1; ext r
          have hab := congrFun (segWord_ab F σ 0 N k) r
          simpa [zR] using hab
        have hMR_norm : ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1))) ≤
            M_e * ctx.nu ^ N := by
          calc ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1)))
              ≤ ctx.nu ^ N * ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1))) := hcontr_pow N _ (proj_idem _ _ _)
            _ ≤ ctx.nu ^ N * M_e :=
                mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin d =>
                  ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1)))) (Finset.mem_univ k))
                  (pow_nonneg h0 N)
            _ = M_e * ctx.nu ^ N := mul_comm _ _
        have htri : ctx.normH ((w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) ≤
            (2 * B + M_e) * ctx.nu ^ N := by
          have heq : (w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y =
              (w - q) + ((q + proj ctx.u ctx.v (zR (Pi.single i 1))) + (-y)) := by abel
          rw [heq, hqp]
          calc ctx.normH ((w - q) + (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1)) + -y))
              ≤ ctx.normH (w - q) + ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1)) + -y) :=
                ctx.hnorm_add _ _
            _ ≤ ctx.normH (w - q) + (ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single k 1))) +
                  ctx.normH (-y)) := add_le_add_right (ctx.hnorm_add _ _) _
            _ ≤ B * ctx.nu ^ N + (M_e * ctx.nu ^ N + B * ctx.nu ^ N) := by
                rw [ctx.hnorm_neg]; linarith [hqw, hMR_norm, hy_norm]
            _ = (2 * B + M_e) * ctx.nu ^ N := by ring
        rw [dist_eq_norm]
        calc ‖(w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y‖
            ≤ Cc * ctx.normH ((w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) := hCc _
          _ ≤ Cc * ((2 * B + M_e) * ctx.nu ^ N) := mul_le_mul_of_nonneg_left htri hCc0
          _ < ε := by simpa [mul_assoc] using hN'
      · -- Proper prefix: `p ++ [i] ++ [j] <+: segWord F σ 0 N k`
        have hlt : (p ++ [i]).length < (segWord F σ 0 N k).length := by
          obtain ⟨t, ht⟩ := hp_pref
          rcases t with _ | ⟨a, as⟩
          · exfalso; apply hfull; simpa using ht
          · rw [← ht]; simp
        let j := (segWord F σ 0 N k)[(p ++ [i]).length]
        have hpij : (p ++ [i]) ++ [j] <+: segWord F σ 0 N k := by
          obtain ⟨t, ht⟩ := hp_pref
          rcases t with _ | ⟨a, as⟩
          · exfalso; apply hfull; simpa using ht
          · refine ⟨as, ?_⟩
            have ha : j = a := by
              simp [j, ← ht]
            rw [ha, ← ht]
            simp [List.append_assoc]
        have hqp_app : q + proj ctx.u ctx.v (zR (Pi.single i 1)) ∈
            approxSubtile F σ ctx.u ctx.v N j := by
          refine ⟨k, p ++ [i], hpij, ?_⟩
          rw [hq_eq]
          change proj ctx.u ctx.v (zR (ab p)) + proj ctx.u ctx.v (zR (Pi.single i 1)) = _
          rw [← proj_add ctx.u ctx.v, ← hzR_add, ← h1s i, ← ab_app]; rfl
        obtain ⟨y, hy_mem, hy_dist⟩ := approx_dist_rauzSubtile F σ ctx.u ctx.v ctx.normH
          ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1
          ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N j _ hqp_app
        refine ⟨y, Set.mem_iUnion.mpr ⟨j, hy_mem⟩, ?_⟩
        have htri : ctx.normH ((w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) ≤
            (2 * B + M_e) * ctx.nu ^ N := by
          have heq : (w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y =
              (w - q) + ((q + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) := by abel
          rw [heq]
          have hM0 : 0 ≤ M_e := by
            have := ctx.hnorm_nonneg (proj ctx.u ctx.v (zR (Pi.single (0 : Fin d) 1)))
            exact this.trans (Finset.le_sup' (fun k : Fin d =>
              ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1)))) (Finset.mem_univ 0))
          calc ctx.normH ((w - q) + ((q + proj ctx.u ctx.v (zR (Pi.single i 1))) - y))
              ≤ ctx.normH (w - q) + ctx.normH ((q + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) :=
                ctx.hnorm_add _ _
            _ ≤ B * ctx.nu ^ N + B * ctx.nu ^ N := by
                rw [← ctx.hnorm_neg (y - (q + proj ctx.u ctx.v (zR (Pi.single i 1)))), neg_sub] at hy_dist
                exact add_le_add hqw hy_dist
            _ ≤ (2 * B + M_e) * ctx.nu ^ N := by
                have : 0 ≤ M_e * ctx.nu ^ N := mul_nonneg hM0 (pow_nonneg h0 N)
                linarith
        rw [dist_eq_norm]
        calc ‖(w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y‖
            ≤ Cc * ctx.normH ((w + proj ctx.u ctx.v (zR (Pi.single i 1))) - y) := hCc _
          _ ≤ Cc * ((2 * B + M_e) * ctx.nu ^ N) := mul_le_mul_of_nonneg_left htri hCc0
          _ < ε := by simpa [mul_assoc] using hN'
    · rintro ⟨j, hz⟩
      -- For every `N ≥ ctx.n₀`, find `i_N` and `y_N ∈ R_σ(i_N)` with `dist (z - π e_{i_N}) y_N ≤ C' * nu^N`
      let B := ctx.c₁ / (1 - ctx.nu)
      let M_e := Finset.univ.sup' Finset.univ_nonempty fun k : Fin d =>
        ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1)))
      have happrox_step : ∀ N ≥ ctx.n₀, ∃ i : Fin d, ∃ y ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i,
          ctx.normH ((z - proj ctx.u ctx.v (zR (Pi.single i 1))) - y) ≤ (2 * B + M_e) * ctx.nu ^ N := by
        intro N hN
        obtain ⟨q, hq_mem, hzq⟩ := rauzSubtile_dist_approx F σ ctx.u ctx.v ctx.normH ctx.hnorm_zero
          ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N j z hz
        obtain ⟨k, p, hp_pref, hq_eq⟩ := hq_mem
        have hM0 : 0 ≤ M_e := (ctx.hnorm_nonneg _).trans
          (Finset.le_sup' (fun k : Fin d => ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1))))
            (Finset.mem_univ 0))
        by_cases hp_nil : p = []
        · have hseg_ne : segWord F σ 0 N 0 ≠ [] := by
            intro he
            have hm := ctx.hprim σ N hN 0 0
            rw [he] at hm; simp at hm
          obtain ⟨i, prev, hrev⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hseg_ne)
          let p' := prev.reverse
          have hp' : segWord F σ 0 N 0 = p' ++ [i] := by
            have := congrArg List.reverse hrev
            simpa [p'] using this
          have hp'_pref : p' ++ [i] <+: segWord F σ 0 N 0 := ⟨[], by simp [hp']⟩
          let q' := proj ctx.u ctx.v (zR (ab p'))
          have hq'_mem : q' ∈ approxSubtile F σ ctx.u ctx.v N i := ⟨0, p', hp'_pref, rfl⟩
          obtain ⟨y, hy_mem, hy_dist⟩ := approx_dist_rauzSubtile F σ ctx.u ctx.v ctx.normH
            ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1
            ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N i q' hq'_mem
          have hq0 : q = 0 := by rw [hq_eq, hp_nil]; ext r; simp [ab, proj, zR, psiR]
          have hq'_eq : q' + proj ctx.u ctx.v (zR (Pi.single i 1)) =
              MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single 0 1)) := by
            simp only [q']
            rw [← proj_add ctx.u ctx.v, ← hzR_add]
            rw [← h1s i, ← ab_app, ← hp', ← hMR_pow_comm N (Pi.single 0 1)]
            congr 1; ext r
            have hab := congrFun (segWord_ab F σ 0 N 0) r
            simpa [zR] using hab
          have hMR_norm : ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single 0 1))) ≤
              M_e * ctx.nu ^ N := by
            calc ctx.normH (MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single 0 1)))
                ≤ ctx.nu ^ N * ctx.normH (proj ctx.u ctx.v (zR (Pi.single 0 1))) := hcontr_pow N _ (proj_idem _ _ _)
              _ ≤ ctx.nu ^ N * M_e :=
                  mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin d =>
                    ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1)))) (Finset.mem_univ 0))
                    (pow_nonneg ctx.hnu0 N)
              _ = M_e * ctx.nu ^ N := mul_comm _ _
          refine ⟨i, y, hy_mem, ?_⟩
          have heq : (z - proj ctx.u ctx.v (zR (Pi.single i 1))) - y =
              (z - q) + (-(q' + proj ctx.u ctx.v (zR (Pi.single i 1))) + (q' - y)) := by
            rw [hq0]; abel
          rw [heq, hq'_eq]
          calc ctx.normH ((z - q) + (-(MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single 0 1))) + (q' - y)))
              ≤ ctx.normH (z - q) + (ctx.normH (-(MR F ^ N *ᵥ proj ctx.u ctx.v (zR (Pi.single 0 1)))) +
                  ctx.normH (q' - y)) :=
                (ctx.hnorm_add _ _).trans (add_le_add_right (ctx.hnorm_add _ _) _)
            _ ≤ B * ctx.nu ^ N + (M_e * ctx.nu ^ N + B * ctx.nu ^ N) := by
                rw [← ctx.hnorm_neg (y - q'), neg_sub] at hy_dist
                rw [ctx.hnorm_neg]; linarith [hzq, hMR_norm, hy_dist]
            _ = (2 * B + M_e) * ctx.nu ^ N := by ring
        · obtain ⟨i, prev, hrev⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hp_nil)
          let p' := prev.reverse
          have hp' : p = p' ++ [i] := by
            have := congrArg List.reverse hrev
            simpa [p'] using this
          have hp'_pref : p' ++ [i] <+: segWord F σ 0 N k := by
            obtain ⟨t, ht⟩ := hp_pref
            refine ⟨j :: t, ?_⟩
            rw [← ht, hp']; simp [List.append_assoc]
          let q' := proj ctx.u ctx.v (zR (ab p'))
          have hq'_mem : q' ∈ approxSubtile F σ ctx.u ctx.v N i := ⟨k, p', hp'_pref, rfl⟩
          obtain ⟨y, hy_mem, hy_dist⟩ := approx_dist_rauzSubtile F σ ctx.u ctx.v ctx.normH
            ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_coercive ctx.hnorm_add ctx.hnu0 ctx.hnu1
            ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper ctx.hprim N i q' hq'_mem
          have hq_sub : q - proj ctx.u ctx.v (zR (Pi.single i 1)) = q' := by
            rw [hq_eq, hp']
            rw [ab_app, h1s i]
            change proj ctx.u ctx.v (zR (ab p' + Pi.single i 1)) - proj ctx.u ctx.v (zR (Pi.single i 1)) = q'
            rw [hzR_add, proj_add ctx.u ctx.v]
            simp only [q']; abel
          refine ⟨i, y, hy_mem, ?_⟩
          have heq : (z - proj ctx.u ctx.v (zR (Pi.single i 1))) - y = (z - q) + (q' - y) := by
            rw [← hq_sub]; abel
          rw [heq]
          calc ctx.normH ((z - q) + (q' - y))
              ≤ ctx.normH (z - q) + ctx.normH (q' - y) := ctx.hnorm_add _ _
            _ ≤ B * ctx.nu ^ N + B * ctx.nu ^ N := by
                rw [← ctx.hnorm_neg (y - q'), neg_sub] at hy_dist
                exact add_le_add hzq hy_dist
            _ ≤ (2 * B + M_e) * ctx.nu ^ N := by
                have : 0 ≤ M_e * ctx.nu ^ N := mul_nonneg hM0 (pow_nonneg ctx.hnu0 N)
                linarith
      -- Pigeonhole over `i : Fin d`: some `i` occurs for arbitrarily large `N`
      choose f_i f_y f_hy f_dist using fun N : ℕ => happrox_step (N + ctx.n₀) (Nat.le_add_left _ _)
      have hinf : ∃ i : Fin d, ∀ m : ℕ, ∃ N ≥ m, f_i N = i := by
        by_contra hall
        push Not at hall
        choose bound hbound using hall
        let M := Finset.univ.sup' Finset.univ_nonempty bound
        have hM := hbound (f_i M) M (Finset.le_sup' bound (Finset.mem_univ (f_i M)))
        exact hM rfl
      obtain ⟨i, hi⟩ := hinf
      refine ⟨i, z - proj ctx.u ctx.v (zR (Pi.single i 1)), ?_, by abel⟩
      have hclosed_i := rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero
        ctx.hnorm_add i
      rw [← hclosed_i.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hlim : Filter.Tendsto (fun N : ℕ => Cc * (2 * B + M_e) * ctx.nu ^ (N + ctx.n₀))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).comp
          (Filter.tendsto_add_atTop_nat ctx.n₀)
        simpa using h.const_mul (Cc * (2 * B + M_e))
      obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
      obtain ⟨N, hNm, hNi⟩ := hi m
      have hNε : Cc * (2 * B + M_e) * ctx.nu ^ (N + ctx.n₀) < ε := by
        -- monotonic in N since `0 ≤ nu < 1`
        have hm' : Cc * (2 * B + M_e) * ctx.nu ^ (m + ctx.n₀) < ε := hm
        have hpow : ctx.nu ^ (N + ctx.n₀) ≤ ctx.nu ^ (m + ctx.n₀) :=
          pow_le_pow_of_le_one ctx.hnu0 ctx.hnu1.le (by omega)
        have hcoef : 0 ≤ Cc * (2 * B + M_e) := by
          have hB0 : 0 ≤ B := div_nonneg ctx.hc₁ (sub_pos.mpr ctx.hnu1).le
          have hM0 : 0 ≤ M_e := (ctx.hnorm_nonneg _).trans
            (Finset.le_sup' (fun k : Fin d => ctx.normH (proj ctx.u ctx.v (zR (Pi.single k 1))))
              (Finset.mem_univ 0))
          positivity
        exact (mul_le_mul_of_nonneg_left hpow hcoef).trans_lt hm'
      refine ⟨f_y N, hNi ▸ f_hy N, ?_⟩
      rw [dist_eq_norm]
      have hd' : ctx.normH ((z - proj ctx.u ctx.v (zR (Pi.single i 1))) - f_y N) ≤
          (2 * B + M_e) * ctx.nu ^ (N + ctx.n₀) := by
        simpa [hNi] using f_dist N
      calc ‖(z - proj ctx.u ctx.v (zR (Pi.single i 1))) - f_y N‖
          ≤ Cc * ctx.normH ((z - proj ctx.u ctx.v (zR (Pi.single i 1))) - f_y N) := hCc _
        _ ≤ Cc * ((2 * B + M_e) * ctx.nu ^ (N + ctx.n₀)) := mul_le_mul_of_nonneg_left hd' hCc0
        _ < ε := by simpa [mul_assoc] using hNε
  refine ⟨hcov_set, ?_⟩
  intro i j hij
  let T : Fin d → Set (Fin d → ℝ) := fun r =>
    (fun z => z + proj ctx.u ctx.v (zR (Pi.single r 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH r
  have hT_meas : ∀ r, MeasurableSet (ctx.slab (T r) 0 1) := fun r => by
    have hcpt : IsCompact (T r) := (ctx.rauzSubtile_isCompact σ r).image
      (continuous_id.add continuous_const)
    exact (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
      ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
        (hcpt.isClosed.measurableSet.preimage ctx.proj_continuous.measurable))
  have hT_fin : ∀ r, volume (ctx.slab (T r) 0 1) ≠ ⊤ := fun r => by
    have hvol : volume (ctx.slab (T r) 0 1) =
        volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1) :=
      ctx.slab_subtile_translate_eq _ _ (psiR_proj ctx.u ctx.v _ ctx.huv)
    rw [hvol]
    exact ctx.slab_subtile_finite σ r
  have hR_sum : volume (ctx.slab Rset 0 1) =
      ∑ r : Fin d, volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1) := by
    have hdisj : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ →
        volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁) 0 1 ∩
          ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1) = 0 := fun r₁ r₂ hr => by
      have hinter : ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁) 0 1 ∩
          ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1 =
          ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
            rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1 := by
        ext w; simp [slab]; tauto
      rw [hinter]
      have hp0 := ctx.subtile_pair_measure_disjoint hnt σ hr
      simp only [prismVol] at hp0
      have hfin_int : volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
          rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (ctx.slab_subtile_finite σ r₁)
          (MeasureTheory.measure_mono fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩)
      have hvol0 := congrArg ENNReal.ofReal hp0
      change ENNReal.ofReal (volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
          rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1)).toReal = ENNReal.ofReal 0 at hvol0
      rwa [ENNReal.ofReal_toReal hfin_int, ENNReal.ofReal_zero] at hvol0
    have hslab_R : ctx.slab Rset 0 1 =
        ⋃ r : Fin d, ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1 := by
      ext w; simp [slab, Rset]
    rw [hslab_R]
    exact (MeasureTheory.measure_iUnion₀ (fun r₁ r₂ hr => hdisj r₁ r₂ hr)
      (fun r => (ctx.slab_rauzSubtile_measurable σ r).nullMeasurableSet)).trans (tsum_fintype _)
  have hT_union : (⋃ r : Fin d, ctx.slab (T r) 0 1) = ctx.slab Rset 0 1 := by
    rw [← hcov_set]
    ext w; simp [slab, T]
  have hT_eq : volume (⋃ r : Fin d, ctx.slab (T r) 0 1) =
      ∑ r : Fin d, volume (ctx.slab (T r) 0 1) := by
    rw [hT_union, hR_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (ctx.slab_subtile_translate_eq _ _ (psiR_proj ctx.u ctx.v _ ctx.huv)).symm
  have hinter_eq : ctx.slab (T i ∩ T j) 0 1 = ctx.slab (T i) 0 1 ∩ ctx.slab (T j) 0 1 := by
    ext w; simp [slab]; tauto
  change (volume (ctx.slab (T i ∩ T j) 0 1)).toReal = 0
  rw [hinter_eq, volume_inter_eq_zero_of_union_eq_sum hT_meas hT_fin hT_eq hij,
    ENNReal.toReal_zero]





end SadicGeomContext

end

end PisotSpec.SadicCommonMatrix

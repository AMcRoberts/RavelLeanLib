import PublicTheory
import Mathlib

/-!
# Canonical Euclidean Semigroup from OAI's Energy–Momentum Spectral Measure

Given any `theory : YangMills.WightmanTheory H Labels` satisfying OAI's axiom `W0`
(`theory.W0`), we construct the canonical Euclidean time-translation semigroup
`oaiEuclideanSemigroup theory : ℝ → H.Operator` for `t ≥ 0` as the operator-norm limit
of finite dyadic spectral sums over `(0, 1]`, and prove:
- `oai_exp_integrable`: `exp (-2 * t * time p)` is integrable against `diagonal state`
  (eliminating `hspec_int`);
- `oai_euclideanSemigroup_norm_sq`:
  `‖oaiEuclideanSemigroup theory t state‖ ^ 2 = ∫ p, Real.exp (-2 * t * time p) ∂(diagonal state)`
  (eliminating `T_E` and `hspec`).
-/

noncomputable section

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

section

private lemma time_continuous : Continuous YangMills.time :=
  (continuous_apply YangMills.timeAxis).comp (PiLp.continuous_ofLp 2 _)

private lemma spatial_continuous : Continuous YangMills.spatial := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact continuous_pi fun i => (continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)

lemma forwardCone_measurable : MeasurableSet YangMills.forwardCone :=
  (isClosed_le spatial_continuous.norm time_continuous).measurableSet

lemma oai_diagonal_forwardCone_compl_zero
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (state : H.carrier) :
    theory.energyMomentum.diagonal state YangMills.forwardConeᶜ = 0 := by
  have hdiag := theory.energyMomentum.diagonalIdentity forwardCone_measurable.compl state
  rw [hW0.positiveEnergy, zero_apply, inner_zero_right] at hdiag
  have hreal : (theory.energyMomentum.diagonal state).real YangMills.forwardConeᶜ = 0 := by
    exact_mod_cast hdiag
  rw [MeasureTheory.measureReal_def] at hreal
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right
    (MeasureTheory.measure_ne_top _ _)

lemma oai_exp_integrable
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (state : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun p => Real.exp (-2 * t * YangMills.time p))
      (theory.energyMomentum.diagonal state) := by
  have hcompl := oai_diagonal_forwardCone_compl_zero theory hW0 state
  have hcompl' : (theory.energyMomentum.diagonal state) {a | a ∉ YangMills.forwardCone} = 0 := hcompl
  have hae : ∀ᵐ p ∂(theory.energyMomentum.diagonal state),
      ‖Real.exp (-2 * t * YangMills.time p)‖ ≤ (1 : ℝ) := by
    filter_upwards [MeasureTheory.ae_iff.mpr hcompl'] with p hp
    have htp : 0 ≤ YangMills.time p := le_trans (norm_nonneg (YangMills.spatial p)) hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ)) ?_ hae
  exact (Real.continuous_exp.comp ((continuous_const.mul time_continuous))).aestronglyMeasurable

lemma projection_finite_sum
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    {N : ℕ} (A : Fin N → Set YangMills.Spacetime)
    (hmeas : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (state : H.carrier) :
    ∑ i : Fin N, theory.energyMomentum.projection (A i) state =
      theory.energyMomentum.projection (⋃ i : Fin N, A i) state := by
  let A' : ℕ → Set YangMills.Spacetime := fun k => if h : k < N then A ⟨k, h⟩ else ∅
  have hmeas' : ∀ k, MeasurableSet (A' k) := fun k => by
    by_cases h : k < N
    · simp [A', h, hmeas]
    · simp [A', h]
  have hdisj' : Pairwise (fun i j => Disjoint (A' i) (A' j)) := by
    intro i j hij
    by_cases hi : i < N <;> by_cases hj : j < N
    · simp only [A', dif_pos hi, dif_pos hj]
      exact hdisj (fun h => hij (Fin.ext_iff.mp h))
    · simp [A', hj]
    · simp [A', hi]
    · simp [A', hi]
  have hsum := theory.energyMomentum.countablyAdditive A' hmeas' hdisj' state
  have hzero : ∀ k ∉ Finset.range N, theory.energyMomentum.projection (A' k) state = 0 := by
    intro k hk
    have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [A', hnot, theory.energyMomentum.empty]
  have hfin : ∑ k ∈ Finset.range N, theory.energyMomentum.projection (A' k) state =
      theory.energyMomentum.projection (⋃ k, A' k) state :=
    (hsum.unique (hasSum_sum_of_ne_finset_zero hzero)).symm
  have hU : (⋃ k, A' k) = ⋃ i : Fin N, A i := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h : k < N
      · exact ⟨⟨k, h⟩, by simpa [A', h] using hk⟩
      · simp [A', h] at hk
    · rintro ⟨i, hi⟩
      exact ⟨i.val, by simpa [A', i.isLt] using hi⟩
  rw [← hU, ← hfin, ← Fin.sum_univ_eq_sum_range (fun k => theory.energyMomentum.projection (A' k) state)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [A', i.isLt]

private lemma projection_disjoint_inner
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    {A B : Set YangMills.Spacetime} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (state : H.carrier) :
    inner ℂ (theory.energyMomentum.projection A state)
      (theory.energyMomentum.projection B state) = 0 := by
  let P := theory.energyMomentum.projection
  have hid := ContinuousLinearMap.adjoint_inner_right (P A) state (P B state)
  rw [theory.energyMomentum.selfAdjoint hA] at hid
  rw [← hid]
  have hinter := theory.energyMomentum.intersection hA hB
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, theory.energyMomentum.empty] at hinter
  have h0 : P A (P B state) = 0 := by
    have := congrFun (congrArg DFunLike.coe hinter) state
    simpa using this
  rw [h0, inner_zero_right]

lemma projection_norm_sq_eq_diagonal
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    {A : Set YangMills.Spacetime} (hA : MeasurableSet A) (state : H.carrier) :
    ‖theory.energyMomentum.projection A state‖ ^ 2 =
      (theory.energyMomentum.diagonal state).real A := by
  let P := theory.energyMomentum.projection
  have h1 : ((‖P A state‖ ^ 2 : ℝ) : ℂ) = inner ℂ (P A state) (P A state) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : inner ℂ (P A state) (P A state) = inner ℂ state (P A (P A state)) := by
    have hid := ContinuousLinearMap.adjoint_inner_right (P A) state (P A state)
    rw [theory.energyMomentum.selfAdjoint hA] at hid
    exact hid.symm
  have h3 : P A (P A state) = P A state := by
    have hinter := theory.energyMomentum.intersection hA hA
    rw [Set.inter_self] at hinter
    exact congrFun (congrArg DFunLike.coe hinter) state
  have hdiag := theory.energyMomentum.diagonalIdentity hA state
  have h4 : ((‖P A state‖ ^ 2 : ℝ) : ℂ) = (((theory.energyMomentum.diagonal state).real A : ℝ) : ℂ) :=
    h1.trans (h2.trans (by rw [h3, ← hdiag]))
  exact_mod_cast h4

private lemma orthogonal_sum_norm_sq
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Set YangMills.Spacetime)
    (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (c : ι → ℝ) (state : H.carrier) :
    ‖∑ i : ι, (c i : ℂ) • theory.energyMomentum.projection (S i) state‖ ^ 2 =
      ∑ i : ι, (c i) ^ 2 * (theory.energyMomentum.diagonal state).real (S i) := by
  let v : ι → H.carrier := fun i => (c i : ℂ) • theory.energyMomentum.projection (S i) state
  have horth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0 := fun i j hij => by
    simp only [v, inner_smul_left, inner_smul_right,
      projection_disjoint_inner theory (hmeas i) (hmeas j) (hdisj hij) state,
      mul_zero]
  have hinner : ∀ x : H.carrier, ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hnorm : ((‖∑ i, v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm) (by simp), ← hinner]
  have hnormR : ‖∑ i, v i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by exact_mod_cast hnorm
  rw [hnormR]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    projection_norm_sq_eq_diagonal theory (hmeas i) state]

private def dyadicInterval (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioc ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)

private lemma dyadicInterval_measurable (n : ℕ) (j : Fin (2 ^ n)) :
    MeasurableSet (dyadicInterval n j) := measurableSet_Ioc

private lemma dyadicInterval_pairwise_disjoint (n : ℕ) :
    Pairwise (fun i j => Disjoint (dyadicInterval n i) (dyadicInterval n j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
    have h2 : ((i : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith [hxi.2, hxj.1]
  · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
    have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ (i : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith [hxi.1, hxj.2]

private lemma dyadicInterval_iUnion (n : ℕ) :
    (⋃ j : Fin (2 ^ n), dyadicInterval n j) = Set.Ioc (0 : ℝ) 1 := by
  ext y
  simp only [Set.mem_iUnion, dyadicInterval, Set.mem_Ioc]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    have h0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
    have h1 : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hj : (j : ℕ) + 1 ≤ 2 ^ n := j.isLt
      exact_mod_cast hj
    exact ⟨lt_of_le_of_lt h0 hj1, le_trans hj2 h1⟩
  · rintro ⟨hy0, hy1⟩
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let k := Nat.ceil (y * (2 : ℝ) ^ n)
    have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (mul_pos hy0 h2n_pos)
    have hk_le : k ≤ 2 ^ n := Nat.ceil_le.mpr (by push_cast; nlinarith)
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · have hk_lt : ((k - 1 : ℕ) : ℝ) < y * (2 : ℝ) ^ n := by
        have hlt := Nat.ceil_lt_add_one (mul_nonneg hy0.le h2n_pos.le)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos]; simp
        rw [hcast]
        linarith
      exact (div_lt_iff₀ h2n_pos).mpr hk_lt
    · have hk_ge : y * (2 : ℝ) ^ n ≤ (((k - 1 : ℕ) : ℝ) + 1) := by
        have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
          rw [Nat.cast_sub hk_pos]; ring
        rw [hcast]
        exact Nat.le_ceil _
      exact (le_div_iff₀ h2n_pos).mpr hk_ge

private def spectralCell
    (t : ℝ) (n : ℕ) (j : Fin (2 ^ n)) : Set YangMills.Spacetime :=
  YangMills.forwardCone ∩
    ((fun p => Real.exp (-t * YangMills.time p)) ⁻¹' dyadicInterval n j)

private lemma spectralCell_measurable (t : ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    MeasurableSet (spectralCell t n j) := by
  refine forwardCone_measurable.inter ?_
  have hcont : Continuous (fun p => Real.exp (-t * YangMills.time p)) :=
    Real.continuous_exp.comp (continuous_const.mul time_continuous)
  exact (dyadicInterval_measurable n j).preimage hcont.measurable

private lemma spectralCell_pairwise_disjoint (t : ℝ) (n : ℕ) :
    Pairwise (fun i j => Disjoint (spectralCell t n i) (spectralCell t n j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  exact (Set.disjoint_left.mp (dyadicInterval_pairwise_disjoint n hij)) hpi.2 hpj.2

private lemma spectralCell_iUnion {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (⋃ j : Fin (2 ^ n), spectralCell t n j) = YangMills.forwardCone := by
  ext p
  simp only [Set.mem_iUnion, spectralCell, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨j, hp, _⟩; exact hp
  · intro hp
    have htp : 0 ≤ YangMills.time p := le_trans (norm_nonneg (YangMills.spatial p)) hp
    have hmem : Real.exp (-t * YangMills.time p) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    rw [← dyadicInterval_iUnion n, Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hp, hj⟩

private def spectralApprox
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (t : ℝ) (n : ℕ) : H.Operator :=
  ∑ j : Fin (2 ^ n), (((j : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) •
    theory.energyMomentum.projection (spectralCell t n j)

private lemma spectralApprox_apply
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (t : ℝ) (n : ℕ) (state : H.carrier) :
    spectralApprox theory t n state =
      ∑ j : Fin (2 ^ n), (((j : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) •
        theory.energyMomentum.projection (spectralCell t n j) state := by
  simp [spectralApprox]

private lemma spectralApprox_sub_norm_le
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (_hW0 : theory.W0) {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hmn : n ≤ m) :
    ‖spectralApprox theory t m - spectralApprox theory t n‖ ≤ (1 / 2 : ℝ) ^ n := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun state => ?_
  let P := theory.energyMomentum.projection
  let S : Fin (2 ^ m) × Fin (2 ^ n) → Set YangMills.Spacetime :=
    fun jk => spectralCell t m jk.1 ∩ spectralCell t n jk.2
  have hS_meas : ∀ jk, MeasurableSet (S jk) := fun jk =>
    (spectralCell_measurable t m jk.1).inter (spectralCell_measurable t n jk.2)
  have hS_disj : Pairwise (fun jk1 jk2 => Disjoint (S jk1) (S jk2)) := by
    intro ⟨j1, k1⟩ ⟨j2, k2⟩ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    by_cases hj : j1 = j2
    · have hk : k1 ≠ k2 := fun h => hne (Prod.ext hj h)
      exact (Set.disjoint_left.mp (spectralCell_pairwise_disjoint t n hk)) hp1.2 hp2.2
    · exact (Set.disjoint_left.mp (spectralCell_pairwise_disjoint t m hj)) hp1.1 hp2.1
  have hTm : spectralApprox theory t m state =
      ∑ jk : Fin (2 ^ m) × Fin (2 ^ n),
        (((jk.1 : ℝ) / (2 : ℝ) ^ m : ℝ) : ℂ) • P (S jk) state := by
    rw [spectralApprox_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Finset.smul_sum]
    congr 1
    have hU : (⋃ k : Fin (2 ^ n), S (j, k)) = spectralCell t m j := by
      dsimp only [S]
      rw [← Set.inter_iUnion, spectralCell_iUnion ht n]
      exact Set.inter_eq_left.mpr (Set.inter_subset_left)
    have hsum := projection_finite_sum theory (fun k => S (j, k))
      (fun k => hS_meas (j, k)) (fun k1 k2 hk => hS_disj (by simp [hk])) state
    rw [hU] at hsum
    exact hsum.symm
  have hTn : spectralApprox theory t n state =
      ∑ jk : Fin (2 ^ m) × Fin (2 ^ n),
        (((jk.2 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) • P (S jk) state := by
    rw [spectralApprox_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Finset.smul_sum]
    congr 1
    have hU : (⋃ j : Fin (2 ^ m), S (j, k)) = spectralCell t n k := by
      dsimp only [S]
      rw [← Set.iUnion_inter, spectralCell_iUnion ht m]
      exact Set.inter_eq_right.mpr (Set.inter_subset_left)
    have hsum := projection_finite_sum theory (fun j => S (j, k))
      (fun j => hS_meas (j, k)) (fun j1 j2 hj => hS_disj (by simp [hj])) state
    rw [hU] at hsum
    exact hsum.symm
  let c : Fin (2 ^ m) × Fin (2 ^ n) → ℝ := fun jk =>
    if (S jk).Nonempty then (jk.1 : ℝ) / (2 : ℝ) ^ m - (jk.2 : ℝ) / (2 : ℝ) ^ n else 0
  have hdiff : (spectralApprox theory t m - spectralApprox theory t n) state =
      ∑ jk : Fin (2 ^ m) × Fin (2 ^ n), (c jk : ℂ) • P (S jk) state := by
    rw [sub_apply, hTm, hTn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jk _ => ?_
    by_cases hne : (S jk).Nonempty
    · dsimp only [c]; rw [if_pos hne, Complex.ofReal_sub, sub_smul]
    · have hS0 : S jk = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      dsimp only [c, P]; rw [if_neg hne, hS0, theory.energyMomentum.empty]; simp
  have hc_bd : ∀ jk, |c jk| ≤ (1 / 2 : ℝ) ^ n := fun jk => by
    by_cases hne : (S jk).Nonempty
    · dsimp only [c]; rw [if_pos hne]
      obtain ⟨p, hp⟩ := hne
      have hy1 := hp.1.2
      have hy2 := hp.2.2
      simp only [dyadicInterval, Set.mem_preimage, Set.mem_Ioc] at hy1 hy2
      have hm_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
      have hm_add : ((jk.1 : ℝ) + 1) / (2 : ℝ) ^ m = (jk.1 : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow]; ring
      have hn_add : ((jk.2 : ℝ) + 1) / (2 : ℝ) ^ n = (jk.2 : ℝ) / (2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow]; ring
      rw [abs_le]
      constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hm_le, hm_add, hn_add]
    · dsimp only [c]; rw [if_neg hne, abs_zero]
      exact pow_nonneg (by norm_num) _
  have hsq : ‖(spectralApprox theory t m - spectralApprox theory t n) state‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ n * ‖state‖) ^ 2 := by
    rw [hdiff, orthogonal_sum_norm_sq theory S hS_meas hS_disj c state]
    calc ∑ jk : Fin (2 ^ m) × Fin (2 ^ n), (c jk) ^ 2 * (theory.energyMomentum.diagonal state).real (S jk)
        ≤ ∑ jk : Fin (2 ^ m) × Fin (2 ^ n), ((1 / 2 : ℝ) ^ n) ^ 2 *
            (theory.energyMomentum.diagonal state).real (S jk) := by
          refine Finset.sum_le_sum fun jk _ => mul_le_mul_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg
          rw [← sq_abs (c jk)]
          exact sq_le_sq' (by linarith [abs_nonneg (c jk), hc_bd jk]) (hc_bd jk)
      _ = ((1 / 2 : ℝ) ^ n) ^ 2 *
            ∑ jk : Fin (2 ^ m) × Fin (2 ^ n), (theory.energyMomentum.diagonal state).real (S jk) := by
          rw [Finset.mul_sum]
      _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 * ‖state‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsum_eq : ∑ jk : Fin (2 ^ m) × Fin (2 ^ n),
              (theory.energyMomentum.diagonal state).real (S jk) =
              (theory.energyMomentum.diagonal state).real YangMills.forwardCone := by
            rw [← MeasureTheory.measureReal_biUnion_finset (fun jk _ jk' _ h => hS_disj h)
              (fun jk _ => hS_meas jk)]
            congr 1
            ext p
            simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
            constructor
            · rintro ⟨jk, hp⟩; exact hp.1.1
            · intro hp
              have h1 := hp
              rw [← spectralCell_iUnion ht m, Set.mem_iUnion] at h1
              obtain ⟨j, hj⟩ := h1
              have h2 := hp
              rw [← spectralCell_iUnion ht n, Set.mem_iUnion] at h2
              obtain ⟨k, hk⟩ := h2
              exact ⟨(j, k), hj, hk⟩
          rw [hsum_eq]
          have hle : (theory.energyMomentum.diagonal state).real YangMills.forwardCone ≤
              (theory.energyMomentum.diagonal state).real Set.univ :=
            MeasureTheory.measureReal_mono (Set.subset_univ _)
          have huniv : (theory.energyMomentum.diagonal state).real Set.univ = ‖state‖ ^ 2 := by
            have h := theory.energyMomentum.diagonalIdentity MeasurableSet.univ state
            rw [theory.energyMomentum.univ, ContinuousLinearMap.id_apply,
              inner_self_eq_norm_sq_to_K] at h
            have h' : ((theory.energyMomentum.diagonal state).real Set.univ : ℂ) =
                ((‖state‖ ^ 2 : ℝ) : ℂ) := by simpa using h
            exact_mod_cast h'
          linarith
      _ = ((1 / 2 : ℝ) ^ n * ‖state‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma spectralApprox_cauchy
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun n => spectralApprox theory t n) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_
  rw [dist_eq_norm, norm_sub_rev, one_mul]
  exact spectralApprox_sub_norm_le theory hW0 ht (Nat.le_succ n)

/-- Canonical Euclidean time-translation semigroup `T_E t` on `H.carrier` constructed
from OAI's projection-valued energy–momentum measure `theory.energyMomentum` via
operator-norm convergence of finite dyadic spectral sums. -/
def oaiEuclideanSemigroup
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (t : ℝ) : H.Operator :=
  limUnder atTop (fun n => spectralApprox theory t n)

theorem oai_euclideanSemigroup_tendsto
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => spectralApprox theory t n) atTop
      (𝓝 (oaiEuclideanSemigroup theory t)) :=
  (spectralApprox_cauchy theory hW0 ht).tendsto_limUnder

theorem oai_euclideanSemigroup_norm_sq
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (state : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    ‖oaiEuclideanSemigroup theory t state‖ ^ 2 =
      ∫ p, Real.exp (-2 * t * YangMills.time p) ∂(theory.energyMomentum.diagonal state) := by
  let μ := theory.energyMomentum.diagonal state
  have hnorm_lim : Tendsto (fun n => ‖spectralApprox theory t n state‖ ^ 2) atTop
      (𝓝 (‖oaiEuclideanSemigroup theory t state‖ ^ 2)) := by
    have heval : Tendsto (fun n => spectralApprox theory t n state) atTop
        (𝓝 (oaiEuclideanSemigroup theory t state)) :=
      (ContinuousLinearMap.apply ℂ H.carrier state).continuous.continuousAt.tendsto.comp
        (oai_euclideanSemigroup_tendsto theory hW0 ht)
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp heval
  let g : ℕ → YangMills.Spacetime → ℝ := fun n p =>
    ∑ j : Fin (2 ^ n), ((j : ℝ) / (2 : ℝ) ^ n) ^ 2 *
      (spectralCell t n j).indicator (fun _ => (1 : ℝ)) p
  have hnorm_eq : ∀ n, ‖spectralApprox theory t n state‖ ^ 2 = ∫ p, g n p ∂μ := fun n => by
    rw [spectralApprox_apply,
      orthogonal_sum_norm_sq theory (spectralCell t n) (spectralCell_measurable t n)
        (spectralCell_pairwise_disjoint t n) (fun j => (j : ℝ) / (2 : ℝ) ^ n) state]
    simp only [g]
    rw [MeasureTheory.integral_finsetSum _ fun j _ =>
      ((MeasureTheory.integrable_indicator_iff (spectralCell_measurable t n j)).mpr
        (MeasureTheory.integrableOn_const (MeasureTheory.measure_ne_top μ _))).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator (spectralCell_measurable t n j),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) μ := fun n => by
    refine Measurable.aestronglyMeasurable ?_
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator (spectralCell_measurable t n j)).const_mul _
  have hg_bd : ∀ n, ∀ᵐ p ∂μ, ‖g n p‖ ≤ (1 : ℝ) := fun n =>
    Filter.Eventually.of_forall fun p => by
      have hnonneg : 0 ≤ g n p := Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      by_cases hp : ∃ j : Fin (2 ^ n), p ∈ spectralCell t n j
      · obtain ⟨j, hj⟩ := hp
        dsimp only [g]
        rw [Finset.sum_eq_single j (fun k _ hk => by
          have hnot : p ∉ spectralCell t n k := fun h =>
            (Set.disjoint_left.mp (spectralCell_pairwise_disjoint t n hk)) h hj
          simp [hnot]) (by simp)]
        simp only [Set.indicator_of_mem hj, mul_one]
        have hjle : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast j.isLt.le
        nlinarith [show 0 ≤ (j : ℝ) / (2 : ℝ) ^ n by positivity]
      · push Not at hp
        have hzero : g n p = 0 := Finset.sum_eq_zero fun j _ => by
          simp [Set.indicator_of_notMem (hp j)]
        linarith
  have hg_lim : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop
      (𝓝 (Real.exp (-2 * t * YangMills.time p))) := by
    have hcompl := oai_diagonal_forwardCone_compl_zero theory hW0 state
    have hcompl' : μ {a | a ∉ YangMills.forwardCone} = 0 := hcompl
    filter_upwards [MeasureTheory.ae_iff.mpr hcompl'] with p hp
    have htp : 0 ≤ YangMills.time p := le_trans (norm_nonneg (YangMills.spatial p)) hp
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub_bd : ∀ n, |g n p - Real.exp (-2 * t * YangMills.time p)| ≤ 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      have hp_cell := hp
      rw [← spectralCell_iUnion ht n, Set.mem_iUnion] at hp_cell
      obtain ⟨j, hj⟩ := hp_cell
      have hgn : g n p = ((j : ℝ) / (2 : ℝ) ^ n) ^ 2 := by
        simp only [g]
        rw [Finset.sum_eq_single j (fun k _ hk => by
          have hnot : p ∉ spectralCell t n k := fun h =>
            (Set.disjoint_left.mp (spectralCell_pairwise_disjoint t n hk)) h hj
          simp [hnot]) (by simp)]
        simp [hj]
      have hexp2 : Real.exp (-2 * t * YangMills.time p) = (Real.exp (-t * YangMills.time p)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hgn, hexp2]
      set a := (j : ℝ) / (2 : ℝ) ^ n
      set y := Real.exp (-t * YangMills.time p)
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast j.isLt.le
      have hy0 : 0 ≤ y := (Real.exp_pos _).le
      have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hay : |a - y| ≤ (1 / 2 : ℝ) ^ n := by
        have hdy := hj.2
        simp only [Set.mem_preimage, dyadicInterval, Set.mem_Ioc] at hdy
        rw [abs_le]
        have hdiv : ((j : ℝ) + 1) / (2 : ℝ) ^ n = a + (1 / 2 : ℝ) ^ n := by
          simp only [a]; rw [one_div, inv_pow]; ring
        constructor <;> linarith [hdiv, hdy.1, hdy.2]
      calc |a ^ 2 - y ^ 2| = |a - y| * |a + y| := by rw [sq_sub_sq, abs_mul, mul_comm]
        _ ≤ (1 / 2 : ℝ) ^ n * 2 := by
          refine mul_le_mul hay ?_ (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg (by linarith)]; linarith
        _ = 2 * (1 / 2 : ℝ) ^ n := by ring
    have h2pow : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using hpow.const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using hsub_bd n) h2pow
  have hint_lim : Tendsto (fun n => ∫ p, g n p ∂μ) atTop
      (𝓝 (∫ p, Real.exp (-2 * t * YangMills.time p) ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      hg_meas (MeasureTheory.integrable_const (1 : ℝ)) hg_bd hg_lim
  simp_rw [← hnorm_eq] at hint_lim
  exact tendsto_nhds_unique hnorm_lim hint_lim

private lemma spectralApprox_isSelfAdjoint
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (t : ℝ) (n : ℕ) :
    IsSelfAdjoint (spectralApprox theory t n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (spectralApprox theory t n x) y = inner ℂ x (spectralApprox theory t n y)
  simp only [spectralApprox_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (theory.energyMomentum.selfAdjoint (spectralCell_measurable t n j)) x y

theorem oaiEuclideanSemigroup_isSelfAdjoint
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) {t : ℝ} (ht : 0 ≤ t) :
    IsSelfAdjoint (oaiEuclideanSemigroup theory t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hlim := oai_euclideanSemigroup_tendsto theory hW0 ht
  have hx : Tendsto (fun n => inner ℂ ((spectralApprox theory t n) x) y) atTop
      (𝓝 (inner ℂ (oaiEuclideanSemigroup theory t x) y)) :=
    ((ContinuousLinearMap.apply ℂ H.carrier x).continuous.inner continuous_const).continuousAt.tendsto.comp hlim
  have hy : Tendsto (fun n => inner ℂ x ((spectralApprox theory t n) y)) atTop
      (𝓝 (inner ℂ x (oaiEuclideanSemigroup theory t y))) :=
    (continuous_const.inner (ContinuousLinearMap.apply ℂ H.carrier y).continuous).continuousAt.tendsto.comp hlim
  have heq : (fun n => inner ℂ ((spectralApprox theory t n) x) y) =
      fun n => inner ℂ x ((spectralApprox theory t n) y) := by
    ext n
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (spectralApprox_isSelfAdjoint theory t n) x y
  rw [heq] at hx
  exact tendsto_nhds_unique hx hy

private lemma abs_pow_sub_pow_le {a y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (k : ℕ) :
    |a ^ k - y ^ k| ≤ (k : ℝ) * |a - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : a ^ (k + 1) - y ^ (k + 1) = a * (a ^ k - y ^ k) + (a - y) * y ^ k := by ring
    rw [heq]
    have ha_abs : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
    have hyk_abs : |y ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy0 k)]
      exact pow_le_one₀ hy0 hy1
    calc |a * (a ^ k - y ^ k) + (a - y) * y ^ k|
        ≤ |a * (a ^ k - y ^ k)| + |(a - y) * y ^ k| := abs_add_le _ _
      _ = |a| * |a ^ k - y ^ k| + |a - y| * |y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |a - y|) + |a - y| * 1 :=
          add_le_add (mul_le_mul ha_abs ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hyk_abs (abs_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * |a - y| := by push_cast; ring

private lemma spectralApprox_pow_eq
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (t : ℝ) (n k : ℕ) (hk : 0 < k) :
    (spectralApprox theory t n) ^ k =
      ∑ j : Fin (2 ^ n), ((((j : ℝ) / (2 : ℝ) ^ n) ^ k : ℝ) : ℂ) •
        theory.energyMomentum.projection (spectralCell t n j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => simp [spectralApprox]
  | succ m ih =>
    rw [pow_succ, ih (Nat.succ_pos m)]
    unfold spectralApprox
    rw [Finset.sum_mul]
    have hmul_sum : ∀ j : Fin (2 ^ n),
        (((((j : ℝ) / (2 : ℝ) ^ n) ^ (m + 1) : ℝ) : ℂ) •
          theory.energyMomentum.projection (spectralCell t n j)) *
          (∑ r : Fin (2 ^ n), (((r : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) •
            theory.energyMomentum.projection (spectralCell t n r)) =
        ((((j : ℝ) / (2 : ℝ) ^ n) ^ (m + 1 + 1) : ℝ) : ℂ) •
          theory.energyMomentum.projection (spectralCell t n j) := by
      intro j
      rw [Finset.mul_sum, Finset.sum_eq_single j (fun r _ hr => ?_) (by simp)]
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          theory.energyMomentum.intersection (spectralCell_measurable t n j) (spectralCell_measurable t n j),
          Set.inter_self, smul_smul, ← Complex.ofReal_mul, ← pow_succ]
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          theory.energyMomentum.intersection (spectralCell_measurable t n j) (spectralCell_measurable t n r),
          Set.disjoint_iff_inter_eq_empty.mp (spectralCell_pairwise_disjoint t n hr.symm),
          theory.energyMomentum.empty, smul_zero, smul_zero]
    exact Finset.sum_congr rfl fun j _ => hmul_sum j

private lemma oaiEuclideanSemigroup_zero
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (hW0 : theory.W0) :
    oaiEuclideanSemigroup theory 0 = ContinuousLinearMap.id ℂ H.carrier := by
  have hPfc : theory.energyMomentum.projection YangMills.forwardCone = ContinuousLinearMap.id ℂ H.carrier := by
    ext state
    have hsum := projection_finite_sum theory ![YangMills.forwardCone, YangMills.forwardConeᶜ]
      (fun i => by fin_cases i; exact forwardCone_measurable; exact forwardCone_measurable.compl)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact disjoint_compl_right
        · exact disjoint_compl_left) state
    have hU : (⋃ i : Fin 2, ![YangMills.forwardCone, YangMills.forwardConeᶜ] i) = Set.univ := by
      ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hp : p ∈ YangMills.forwardCone
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩
    rw [hU, theory.energyMomentum.univ, ContinuousLinearMap.id_apply, Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      hW0.positiveEnergy, zero_apply, add_zero] at hsum
    exact hsum
  have hcell : ∀ n (j : Fin (2 ^ n)),
      spectralCell 0 n j = if j.val + 1 = 2 ^ n then YangMills.forwardCone else ∅ := by
    intro n j
    ext p
    simp only [spectralCell, Set.mem_inter_iff, Set.mem_preimage, dyadicInterval, Set.mem_Ioc,
      neg_zero, zero_mul, Real.exp_zero]
    by_cases hj : j.val + 1 = 2 ^ n
    · simp only [hj, ↓reduceIte]
      constructor
      · rintro ⟨hp, _⟩; exact hp
      · intro hp
        refine ⟨hp, ?_, ?_⟩
        · rw [div_lt_one (by positivity)]
          exact_mod_cast j.isLt
        · rw [le_div_iff₀ (by positivity), one_mul]
          have : ((j.val : ℝ) + 1) = (2 : ℝ) ^ n := by exact_mod_cast hj
          linarith
    · simp only [hj, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hle
      have hlt : j.val + 1 < 2 ^ n := Nat.lt_of_le_of_ne j.isLt hj
      have hltR : ((j : ℝ) + 1) < (2 : ℝ) ^ n := by exact_mod_cast hlt
      have : ((j : ℝ) + 1) / (2 : ℝ) ^ n < 1 := (div_lt_one (by positivity)).mpr hltR
      linarith
  have hspec0 : ∀ n : ℕ, spectralApprox theory 0 n =
      ((((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H.carrier := by
    intro n
    have h2n : 0 < 2 ^ n := pow_pos (by decide) n
    let j0 : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt h2n zero_lt_one⟩
    unfold spectralApprox
    rw [Finset.sum_eq_single j0 (fun j _ hj => by
      have hne : j.val + 1 ≠ 2 ^ n := fun h => hj (Fin.ext (by dsimp [j0]; omega))
      simp [hcell n j, hne, theory.energyMomentum.empty]) (by simp)]
    have hj0 : j0.val + 1 = 2 ^ n := Nat.sub_add_cancel h2n
    simp only [hcell n j0, hj0, ↓reduceIte, hPfc, j0]
  have hlim_id : Tendsto (fun n => spectralApprox theory 0 n) atTop
      (𝓝 (ContinuousLinearMap.id ℂ H.carrier)) := by
    simp_rw [hspec0]
    have hcoeff : Tendsto (fun n : ℕ => ((((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ))
        atTop (𝓝 1) := by
      have hR : Tendsto (fun n : ℕ => ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 1) := by
        have heq : (fun n : ℕ => ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
            fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n := by
          ext n
          have h2n : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
          rw [Nat.cast_sub h2n, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
            one_div, inv_pow]
          field_simp
        rw [heq]
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      exact Continuous.continuousAt Complex.continuous_ofReal |>.tendsto.comp hR
    simpa using hcoeff.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℂ H.carrier))
  exact tendsto_nhds_unique (oai_euclideanSemigroup_tendsto theory hW0 le_rfl) hlim_id

theorem oaiEuclideanSemigroup_pow
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (oaiEuclideanSemigroup theory t) ^ k = oaiEuclideanSemigroup theory ((k : ℝ) * t) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, ContinuousLinearMap.one_def, Nat.cast_zero, zero_mul]
    exact (oaiEuclideanSemigroup_zero theory hW0).symm
  have hpow_lim : Tendsto (fun n => (spectralApprox theory t n) ^ k) atTop
      (𝓝 ((oaiEuclideanSemigroup theory t) ^ k)) :=
    (continuous_pow k).continuousAt.tendsto.comp (oai_euclideanSemigroup_tendsto theory hW0 ht)
  have hkt_lim : Tendsto (fun n => spectralApprox theory ((k : ℝ) * t) n) atTop
      (𝓝 (oaiEuclideanSemigroup theory ((k : ℝ) * t))) :=
    oai_euclideanSemigroup_tendsto theory hW0 (mul_nonneg (Nat.cast_nonneg k) ht)
  have hdiff_lim : Tendsto (fun n => (spectralApprox theory t n) ^ k -
      spectralApprox theory ((k : ℝ) * t) n) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, ‖(spectralApprox theory t n) ^ k -
        spectralApprox theory ((k : ℝ) * t) n‖ ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
      intro n
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun state => ?_
      let P := theory.energyMomentum.projection
      let S : Fin (2 ^ n) × Fin (2 ^ n) → Set YangMills.Spacetime :=
        fun jr => spectralCell t n jr.1 ∩ spectralCell ((k : ℝ) * t) n jr.2
      have hS_meas : ∀ jr, MeasurableSet (S jr) := fun jr =>
        (spectralCell_measurable t n jr.1).inter (spectralCell_measurable ((k : ℝ) * t) n jr.2)
      have hS_disj : Pairwise (fun jr1 jr2 => Disjoint (S jr1) (S jr2)) := by
        intro ⟨j1, r1⟩ ⟨j2, r2⟩ hne
        rw [Set.disjoint_left]
        intro p hp1 hp2
        by_cases hj : j1 = j2
        · have hr : r1 ≠ r2 := fun h => hne (Prod.ext hj h)
          exact (Set.disjoint_left.mp (spectralCell_pairwise_disjoint ((k : ℝ) * t) n hr)) hp1.2 hp2.2
        · exact (Set.disjoint_left.mp (spectralCell_pairwise_disjoint t n hj)) hp1.1 hp2.1
      have hL : ((spectralApprox theory t n) ^ k) state =
          ∑ jr : Fin (2 ^ n) × Fin (2 ^ n),
            ((((jr.1 : ℝ) / (2 : ℝ) ^ n) ^ k : ℝ) : ℂ) • P (S jr) state := by
        rw [spectralApprox_pow_eq theory t n k hk, sum_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [smul_apply, ← Finset.smul_sum]
        congr 1
        have hU : (⋃ r : Fin (2 ^ n), S (j, r)) = spectralCell t n j := by
          dsimp only [S]
          rw [← Set.inter_iUnion, spectralCell_iUnion (mul_nonneg (Nat.cast_nonneg k) ht) n]
          exact Set.inter_eq_left.mpr Set.inter_subset_left
        have hsum := projection_finite_sum theory (fun r => S (j, r))
          (fun r => hS_meas (j, r)) (fun r1 r2 hr => hS_disj (by simp [hr])) state
        rw [hU] at hsum
        exact hsum.symm
      have hR : spectralApprox theory ((k : ℝ) * t) n state =
          ∑ jr : Fin (2 ^ n) × Fin (2 ^ n),
            (((jr.2 : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) • P (S jr) state := by
        rw [spectralApprox_apply, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        rw [← Finset.smul_sum]
        congr 1
        have hU : (⋃ j : Fin (2 ^ n), S (j, r)) = spectralCell ((k : ℝ) * t) n r := by
          dsimp only [S]
          rw [← Set.iUnion_inter, spectralCell_iUnion ht n]
          exact Set.inter_eq_right.mpr Set.inter_subset_left
        have hsum := projection_finite_sum theory (fun j => S (j, r))
          (fun j => hS_meas (j, r)) (fun j1 j2 hj => hS_disj (by simp [hj])) state
        rw [hU] at hsum
        exact hsum.symm
      let c : Fin (2 ^ n) × Fin (2 ^ n) → ℝ := fun jr =>
        if (S jr).Nonempty then ((jr.1 : ℝ) / (2 : ℝ) ^ n) ^ k - (jr.2 : ℝ) / (2 : ℝ) ^ n else 0
      have hdiff : ((spectralApprox theory t n) ^ k - spectralApprox theory ((k : ℝ) * t) n) state =
          ∑ jr : Fin (2 ^ n) × Fin (2 ^ n), (c jr : ℂ) • P (S jr) state := by
        rw [sub_apply, hL, hR, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun jr _ => ?_
        by_cases hne : (S jr).Nonempty
        · dsimp only [c]; rw [if_pos hne, Complex.ofReal_sub, sub_smul]
        · have hS0 : S jr = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          dsimp only [c, P]; rw [if_neg hne, hS0, theory.energyMomentum.empty]; simp
      have hc_bd : ∀ jr, |c jr| ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := fun jr => by
        by_cases hne : (S jr).Nonempty
        · dsimp only [c]; rw [if_pos hne]
          obtain ⟨p, hp⟩ := hne
          have hy1 := hp.1.2
          have hy2 := hp.2.2
          simp only [dyadicInterval, Set.mem_preimage, Set.mem_Ioc] at hy1 hy2
          set a := (jr.1 : ℝ) / (2 : ℝ) ^ n
          set b := (jr.2 : ℝ) / (2 : ℝ) ^ n
          set y := Real.exp (-t * YangMills.time p)
          have htp : 0 ≤ YangMills.time p := le_trans (norm_nonneg (YangMills.spatial p)) hp.1.1
          have hyk : Real.exp (-((k : ℝ) * t) * YangMills.time p) = y ^ k := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have ha0 : 0 ≤ a := by positivity
          have ha1 : a ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast jr.1.isLt.le
          have hy0 : 0 ≤ y := (Real.exp_pos _).le
          have hy1_le : y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hadd1 : ((jr.1 : ℝ) + 1) / (2 : ℝ) ^ n = a + (1 / 2 : ℝ) ^ n := by
            simp only [a]; rw [one_div, inv_pow]; ring
          have hadd2 : ((jr.2 : ℝ) + 1) / (2 : ℝ) ^ n = b + (1 / 2 : ℝ) ^ n := by
            simp only [b]; rw [one_div, inv_pow]; ring
          have hay : |a - y| ≤ (1 / 2 : ℝ) ^ n :=
            abs_le.mpr ⟨by linarith [hy1.1, hy1.2, hadd1], by linarith [hy1.1, hy1.2, hadd1]⟩
          have hby : |y ^ k - b| ≤ (1 / 2 : ℝ) ^ n := by
            rw [← hyk]
            exact abs_le.mpr ⟨by linarith [hy2.1, hy2.2, hadd2], by linarith [hy2.1, hy2.2, hadd2]⟩
          calc |a ^ k - b| = |(a ^ k - y ^ k) + (y ^ k - b)| := by ring_nf
            _ ≤ |a ^ k - y ^ k| + |y ^ k - b| := abs_add_le _ _
            _ ≤ (k : ℝ) * |a - y| + (1 / 2 : ℝ) ^ n :=
                add_le_add (abs_pow_sub_pow_le ha0 ha1 hy0 hy1_le k) hby
            _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by
                linarith [mul_le_mul_of_nonneg_left hay (Nat.cast_nonneg k)]
            _ = ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by ring
        · dsimp only [c]; rw [if_neg hne, abs_zero]; positivity
      have hsq : ‖((spectralApprox theory t n) ^ k - spectralApprox theory ((k : ℝ) * t) n) state‖ ^ 2 ≤
          (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n * ‖state‖) ^ 2 := by
        rw [hdiff, orthogonal_sum_norm_sq theory S hS_meas hS_disj c state]
        calc ∑ jr : Fin (2 ^ n) × Fin (2 ^ n), (c jr) ^ 2 *
                (theory.energyMomentum.diagonal state).real (S jr)
            ≤ ∑ jr : Fin (2 ^ n) × Fin (2 ^ n), (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) ^ 2 *
                (theory.energyMomentum.diagonal state).real (S jr) := by
              refine Finset.sum_le_sum fun jr _ =>
                mul_le_mul_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg
              rw [← sq_abs (c jr)]
              exact sq_le_sq' (by linarith [abs_nonneg (c jr), hc_bd jr]) (hc_bd jr)
          _ = (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) ^ 2 *
                ∑ jr : Fin (2 ^ n) × Fin (2 ^ n), (theory.energyMomentum.diagonal state).real (S jr) := by
              rw [Finset.mul_sum]
          _ ≤ (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) ^ 2 * ‖state‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hsum_eq : ∑ jr : Fin (2 ^ n) × Fin (2 ^ n),
                  (theory.energyMomentum.diagonal state).real (S jr) =
                  (theory.energyMomentum.diagonal state).real YangMills.forwardCone := by
                rw [← MeasureTheory.measureReal_biUnion_finset (fun jr _ jr' _ h => hS_disj h)
                  (fun jr _ => hS_meas jr)]
                congr 1
                ext p
                simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
                constructor
                · rintro ⟨jr, hp⟩; exact hp.1.1
                · intro hp
                  have h1 := hp
                  rw [← spectralCell_iUnion ht n, Set.mem_iUnion] at h1
                  obtain ⟨j, hj⟩ := h1
                  have h2 := hp
                  rw [← spectralCell_iUnion (mul_nonneg (Nat.cast_nonneg k) ht) n,
                    Set.mem_iUnion] at h2
                  obtain ⟨r, hr⟩ := h2
                  exact ⟨(j, r), hj, hr⟩
              rw [hsum_eq]
              have hle : (theory.energyMomentum.diagonal state).real YangMills.forwardCone ≤
                  (theory.energyMomentum.diagonal state).real Set.univ :=
                MeasureTheory.measureReal_mono (Set.subset_univ _)
              have huniv : (theory.energyMomentum.diagonal state).real Set.univ = ‖state‖ ^ 2 := by
                have h := theory.energyMomentum.diagonalIdentity MeasurableSet.univ state
                rw [theory.energyMomentum.univ, ContinuousLinearMap.id_apply,
                  inner_self_eq_norm_sq_to_K] at h
                have h' : ((theory.energyMomentum.diagonal state).real Set.univ : ℂ) =
                    ((‖state‖ ^ 2 : ℝ) : ℂ) := by simpa using h
                exact_mod_cast h'
              linarith
          _ = (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n * ‖state‖) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hpow0 : Tendsto (fun n : ℕ => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul ((k : ℝ) + 1)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hpow0
  have hsub_lim := hpow_lim.sub hkt_lim
  have heq0 : (oaiEuclideanSemigroup theory t) ^ k - oaiEuclideanSemigroup theory ((k : ℝ) * t) = 0 :=
    tendsto_nhds_unique hsub_lim hdiff_lim
  exact sub_eq_zero.mp heq0

theorem oai_euclideanSemigroup_norm_sq_eq_inner
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (state : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    ‖oaiEuclideanSemigroup theory t state‖ ^ 2 =
      (inner ℂ state (oaiEuclideanSemigroup theory (2 * t) state)).re := by
  let T := oaiEuclideanSemigroup theory t
  have hpow : oaiEuclideanSemigroup theory (2 * t) = T ^ 2 := by
    simpa [Nat.cast_ofNat] using (oaiEuclideanSemigroup_pow theory hW0 ht 2).symm
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (oaiEuclideanSemigroup_isSelfAdjoint theory hW0 ht)
  have h1 : inner ℂ state (oaiEuclideanSemigroup theory (2 * t) state) =
      inner ℂ (T state) (T state) := by
    rw [hpow, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (hsa state (T state)).symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma oai_diagonal_vacuum
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2) :
    theory.energyMomentum.diagonal theory.fields.vacuum.1 =
      ENNReal.ofReal (‖theory.fields.vacuum.1‖ ^ 2) • Measure.dirac 0 := by
  let Ω := theory.fields.vacuum.1
  have : IsFiniteMeasure (ENNReal.ofReal (‖Ω‖ ^ 2) • Measure.dirac (0 : YangMills.Spacetime)) :=
    ⟨by simp⟩
  apply MeasureTheory.Measure.ext_of_charFun
  ext y
  have htr : theory.translations.operator y Ω = Ω := by
    rw [← theory.translationCompatibility y]
    exact hW2.vacuumInvariant (theory.poincare.pureTranslation y)
  have hL : MeasureTheory.charFun (theory.energyMomentum.diagonal Ω) y = (‖Ω‖ ^ 2 : ℂ) := by
    rw [hW0.spectralRepresentation Ω y, htr, inner_self_eq_norm_sq_to_K]
    rfl
  have hR : MeasureTheory.charFun
      (ENNReal.ofReal (‖Ω‖ ^ 2) • Measure.dirac (0 : YangMills.Spacetime)) y = (‖Ω‖ ^ 2 : ℂ) := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac]
    simp
  exact hL.trans hR.symm

theorem oaiEuclideanSemigroup_vacuum
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW2 : theory.W2) {t : ℝ} (ht : 0 ≤ t) :
    oaiEuclideanSemigroup theory t theory.fields.vacuum.1 = theory.fields.vacuum.1 := by
  let Ω := theory.fields.vacuum.1
  have hnorm_t : ∀ {s : ℝ}, 0 ≤ s → ‖oaiEuclideanSemigroup theory s Ω‖ ^ 2 = ‖Ω‖ ^ 2 := by
    intro s hs
    rw [oai_euclideanSemigroup_norm_sq theory hW0 Ω hs, oai_diagonal_vacuum theory hW0 hW2,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
    have htime0 : YangMills.time (0 : YangMills.Spacetime) = 0 := rfl
    simp [htime0, Ω]
  have hinner_re : (inner ℂ (oaiEuclideanSemigroup theory t Ω) Ω).re = ‖Ω‖ ^ 2 := by
    have hsym : (inner ℂ (oaiEuclideanSemigroup theory t Ω) Ω).re =
        (inner ℂ Ω (oaiEuclideanSemigroup theory t Ω)).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hsym]
    have h2 : 2 * (t / 2) = t := by ring
    rw [← h2, ← oai_euclideanSemigroup_norm_sq_eq_inner theory hW0 Ω (div_nonneg ht zero_le_two)]
    exact hnorm_t (div_nonneg ht zero_le_two)
  have hsub : ‖oaiEuclideanSemigroup theory t Ω - Ω‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) (oaiEuclideanSemigroup theory t Ω) Ω, hnorm_t ht]
    change ‖Ω‖ ^ 2 - 2 * (inner ℂ (oaiEuclideanSemigroup theory t Ω) Ω).re + ‖Ω‖ ^ 2 = 0
    rw [hinner_re]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

theorem oai_euclideanSemigroup_connected_inner
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    (v : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    let Ω := theory.fields.vacuum.1
    let u := v - inner ℂ Ω v • Ω
    inner ℂ u (oaiEuclideanSemigroup theory t u) =
      inner ℂ v (oaiEuclideanSemigroup theory t v) - (‖inner ℂ Ω v‖ ^ 2 : ℂ) := by
  intro Ω u
  let T := oaiEuclideanSemigroup theory t
  have hTΩ : T Ω = Ω := oaiEuclideanSemigroup_vacuum theory hW0 hW2 ht
  have hΩ1 : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hW1.domain.normalizedVacuum]
    simp
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (oaiEuclideanSemigroup_isSelfAdjoint theory hW0 ht)
  have hΩTv : inner ℂ Ω (T v) = inner ℂ Ω v :=
    (hsa Ω v).symm.trans (by change inner ℂ (T Ω) v = inner ℂ Ω v; rw [hTΩ])
  have hvTΩ : inner ℂ v (T Ω) = inner ℂ v Ω := by rw [hTΩ]
  have hΩTΩ : inner ℂ Ω (T Ω) = (1 : ℂ) := by rw [hTΩ, hΩ1]
  have hcc : starRingEnd ℂ (inner ℂ Ω v) * inner ℂ Ω v = (‖inner ℂ Ω v‖ ^ 2 : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have hcc' : inner ℂ Ω v * inner ℂ v Ω = (‖inner ℂ Ω v‖ ^ 2 : ℂ) := by
    rw [← inner_conj_symm v Ω, mul_comm]
    exact hcc
  have hcc'' : inner ℂ Ω v * starRingEnd ℂ (inner ℂ Ω v) = (‖inner ℂ Ω v‖ ^ 2 : ℂ) := by
    rw [mul_comm]
    exact hcc
  change inner ℂ u (T u) = inner ℂ v (T v) - (‖inner ℂ Ω v‖ ^ 2 : ℂ)
  dsimp only [u]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hΩTv, hvTΩ, hΩTΩ, mul_one, hcc]
  rw [← inner_conj_symm v Ω]
  ring

theorem oai_euclideanSemigroup_inner_eq_integral
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    inner ℂ v (oaiEuclideanSemigroup theory t v) =
      ((∫ p, Real.exp (-t * YangMills.time p) ∂(theory.energyMomentum.diagonal v) : ℝ) : ℂ) := by
  have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have h2 : 2 * (t / 2) = t := by ring
  have hre : (inner ℂ v (oaiEuclideanSemigroup theory t v)).re =
      ∫ p, Real.exp (-t * YangMills.time p) ∂(theory.energyMomentum.diagonal v) := by
    conv_lhs => rw [← h2]
    rw [← oai_euclideanSemigroup_norm_sq_eq_inner theory hW0 v ht2,
      oai_euclideanSemigroup_norm_sq theory hW0 v ht2]
    congr 1; ext p; congr 1; ring
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (oaiEuclideanSemigroup_isSelfAdjoint theory hW0 ht)
  have him : (inner ℂ v (oaiEuclideanSemigroup theory t v)).im = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ v (oaiEuclideanSemigroup theory t v)) =
        inner ℂ v (oaiEuclideanSemigroup theory t v) := by
      rw [inner_conj_symm]
      simpa using hsa v v
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Unit vector in the positive time direction (`Spacetime` has time in the final coordinate). -/
def oaiTimeUnit : YangMills.Spacetime :=
  WithLp.toLp 2 (Pi.single YangMills.timeAxis (1 : ℝ))

lemma oai_inner_timeUnit (p : YangMills.Spacetime) :
    inner ℝ p oaiTimeUnit = YangMills.time p := by
  rw [PiLp.inner_apply]
  simp only [oaiTimeUnit, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single YangMills.timeAxis
    (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (by simp)]
  simp [YangMills.time]

/-- Fourier-Laplace continuation of the diagonal spectral measure into `{z : ℂ | 0 ≤ z.im}`. -/
def oaiSpectralLaplace
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (v : H.carrier) (z : ℂ) : ℂ :=
  ∫ p, Complex.exp (Complex.I * z * (YangMills.time p : ℂ)) ∂(theory.energyMomentum.diagonal v)

theorem oaiSpectralLaplace_real
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) (s : ℝ) :
    oaiSpectralLaplace theory v (s : ℂ) =
      inner ℂ v (theory.translations.operator (s • oaiTimeUnit) v) := by
  rw [← hW0.spectralRepresentation v (s • oaiTimeUnit), MeasureTheory.charFun_apply]
  unfold oaiSpectralLaplace
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [inner_smul_right, oai_inner_timeUnit]
  push_cast
  ring_nf

theorem oaiSpectralLaplace_imag
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    oaiSpectralLaplace theory v (Complex.I * (t : ℂ)) =
      inner ℂ v (oaiEuclideanSemigroup theory t v) := by
  rw [oai_euclideanSemigroup_inner_eq_integral theory hW0 v ht]
  unfold oaiSpectralLaplace
  have heq : (fun p : YangMills.Spacetime =>
      Complex.exp (Complex.I * (Complex.I * (t : ℂ)) * (YangMills.time p : ℂ))) =
      fun p : YangMills.Spacetime => ((Real.exp (-t * YangMills.time p) : ℝ) : ℂ) := by
    ext p
    rw [Complex.ofReal_exp]
    congr 1
    calc Complex.I * (Complex.I * (t : ℂ)) * (YangMills.time p : ℂ)
        = (Complex.I * Complex.I) * ((t : ℂ) * (YangMills.time p : ℂ)) := by ring
      _ = (-1 : ℂ) * ((t : ℂ) * (YangMills.time p : ℂ)) := by rw [Complex.I_mul_I]
      _ = ((-t * YangMills.time p : ℝ) : ℂ) := by push_cast; ring
  rw [heq, integral_complex_ofReal]

private lemma oai_diagonal_ae_nonneg_time
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) :
    ∀ᵐ p ∂(theory.energyMomentum.diagonal v), 0 ≤ YangMills.time p := by
  have hcompl_zero : theory.energyMomentum.diagonal v YangMills.forwardConeᶜ = 0 := by
    have : IsFiniteMeasure (theory.energyMomentum.diagonal v) := theory.energyMomentum.finite v
    rw [← MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)]
    apply Complex.ofReal_injective
    rw [theory.energyMomentum.diagonalIdentity forwardCone_measurable.compl v,
      hW0.positiveEnergy, zero_apply, inner_zero_right, Complex.ofReal_zero]
  have hae : ∀ᵐ p ∂(theory.energyMomentum.diagonal v), p ∈ YangMills.forwardCone :=
    MeasureTheory.ae_iff.mpr hcompl_zero
  exact hae.mono fun p hp => (norm_nonneg (YangMills.spatial p)).trans hp

theorem oaiSpectralLaplace_continuousOn
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) :
    ContinuousOn (oaiSpectralLaplace theory v) {z : ℂ | 0 ≤ z.im} := by
  have : IsFiniteMeasure (theory.energyMomentum.diagonal v) := theory.energyMomentum.finite v
  have htime : Continuous YangMills.time :=
    PiLp.continuous_apply 2 (fun _ => ℝ) YangMills.timeAxis
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ : YangMills.Spacetime => (1 : ℝ))
    (fun z _ => (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    (fun z hz => (oai_diagonal_ae_nonneg_time theory hW0 v).mono fun p hp => ?_)
    (MeasureTheory.integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun p =>
      (show Continuous fun z : ℂ =>
        Complex.exp (Complex.I * z * (YangMills.time p : ℂ)) from by fun_prop).continuousOn)
  rw [Complex.norm_exp]
  have hre : (Complex.I * z * (YangMills.time p : ℂ)).re = -z.im * YangMills.time p := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hp)

theorem oaiSpectralLaplace_differentiableOn
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (v : H.carrier) :
    DifferentiableOn ℂ (oaiSpectralLaplace theory v) {z : ℂ | 0 < z.im} := by
  have : IsFiniteMeasure (theory.energyMomentum.diagonal v) := theory.energyMomentum.finite v
  have htime : Continuous YangMills.time :=
    PiLp.continuous_apply 2 (fun _ => ℝ) YangMills.timeAxis
  intro z₀ hz₀
  have hδ : 0 < z₀.im / 2 := half_pos hz₀
  let ε : ℝ := z₀.im / 2
  have hball_im : ∀ z ∈ Metric.ball z₀ ε, ε ≤ z.im := by
    intro z hz
    have hdist := Complex.abs_im_le_norm (z - z₀)
    rw [← Complex.dist_eq] at hdist
    have hlt : |z.im - z₀.im| < ε := by
      simpa [Complex.sub_im] using hdist.trans_lt (Metric.mem_ball.mp hz)
    have hε : z₀.im - ε = ε := by dsimp only [ε]; ring
    linarith [(abs_lt.mp hlt).1, hε]
  have hderiv : HasDerivAt (oaiSpectralLaplace theory v)
      (∫ p, Complex.I * (YangMills.time p : ℂ) *
        Complex.exp (Complex.I * z₀ * (YangMills.time p : ℂ)) ∂(theory.energyMomentum.diagonal v))
      z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z p =>
        Complex.exp (Complex.I * z * (YangMills.time p : ℂ)))
      (F' := fun z p => Complex.I * (YangMills.time p : ℂ) *
        Complex.exp (Complex.I * z * (YangMills.time p : ℂ)))
      (bound := fun _ : YangMills.Spacetime => 1 / ε)
      (Metric.ball_mem_nhds z₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun z =>
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    · refine (MeasureTheory.integrable_const (1 : ℝ)).mono'
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable
        ((oai_diagonal_ae_nonneg_time theory hW0 v).mono fun p hp => ?_)
      rw [Complex.norm_exp]
      have hre : (Complex.I * z₀ * (YangMills.time p : ℂ)).re = -z₀.im * YangMills.time p := by
        simp [Complex.mul_re]
      rw [hre]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz₀.le) hp)
    · exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    · refine (oai_diagonal_ae_nonneg_time theory hW0 v).mono fun p hp z hz => ?_
      have hzim : ε ≤ z.im := hball_im z hz
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, Complex.norm_exp]
      have hre : (Complex.I * z * (YangMills.time p : ℂ)).re = -z.im * YangMills.time p := by
        simp [Complex.mul_re]
      rw [hre]
      have hle_exp : YangMills.time p * Real.exp (-z.im * YangMills.time p) ≤
          YangMills.time p * Real.exp (-ε * YangMills.time p) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp
        nlinarith
      refine hle_exp.trans ?_
      have hexp1 : ε * YangMills.time p ≤ Real.exp (ε * YangMills.time p) := by
        linarith [Real.add_one_le_exp (ε * YangMills.time p)]
      have hpos_exp : 0 < Real.exp (ε * YangMills.time p) := Real.exp_pos _
      rw [neg_mul, Real.exp_neg]
      have hε0 : ε ≠ 0 := hδ.ne'
      calc YangMills.time p * (Real.exp (ε * YangMills.time p))⁻¹
          = (ε * YangMills.time p) / (ε * Real.exp (ε * YangMills.time p)) := by
              field_simp [hε0]
        _ ≤ Real.exp (ε * YangMills.time p) / (ε * Real.exp (ε * YangMills.time p)) := by
              gcongr
        _ = 1 / ε := by field_simp [hε0, hpos_exp.ne']
    · exact MeasureTheory.integrable_const (1 / ε)
    · refine Filter.Eventually.of_forall fun p z _ => ?_
      have hd : HasDerivAt (fun w : ℂ => Complex.I * w * (YangMills.time p : ℂ))
          (Complex.I * (YangMills.time p : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (YangMills.time p : ℂ)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hd.cexp
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Adjoint-reversed field word for converting inner products `⟪vector w₁, vector w₂⟫`
into vacuum expectation values `⟪Ω, vector (oaiAdjointWord theory w₁ ++ w₂)⟫`. -/
def oaiAdjointWord
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) :
    List (Labels.carrier × YangMills.TestFunction) →
      List (Labels.carrier × YangMills.TestFunction)
  | [] => []
  | letter :: rest =>
      oaiAdjointWord theory rest ++
        [(theory.adjointLabel letter.1, YangMills.conjugateTest letter.2)]

/-- Poincare-transformed field word under `theory.poincare.onLabels` and `onTests`. -/
def oaiTransformWord
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (g : theory.poincare.Symmetry)
    (word : List (Labels.carrier × YangMills.TestFunction)) :
    List (Labels.carrier × YangMills.TestFunction) :=
  word.map fun p => (theory.poincare.onLabels g p.1, theory.poincare.onTests g p.2)

lemma oai_poincare_vector
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW2 : theory.W2) (g : theory.poincare.Symmetry)
    (word : List (Labels.carrier × YangMills.TestFunction)) :
    theory.poincare.onStates g (theory.fields.vector word).1 =
      (theory.fields.vector (oaiTransformWord theory g word)).1 := by
  induction word with
  | nil =>
    simpa [oaiTransformWord, YangMills.FieldSystem.vector] using hW2.vacuumInvariant g
  | cons letter rest ih =>
    simp only [oaiTransformWord, List.map_cons, YangMills.FieldSystem.vector]
    have hcov := hW2.fieldCovariance g letter.1 letter.2 (theory.fields.vector rest)
    have hrest : theory.poincare.onStates g (theory.fields.vector rest).1 =
        (theory.fields.vector (oaiTransformWord theory g rest)).1 := ih
    have hdom := hW2.domainInvariant g (SetLike.coe_mem (theory.fields.vector rest))
    have heq_sub : (⟨theory.poincare.onStates g (theory.fields.vector rest).1, hdom⟩ :
        theory.fields.domain) = theory.fields.vector (oaiTransformWord theory g rest) :=
      Subtype.ext hrest
    rw [hcov, heq_sub]
    rfl

lemma oai_vector_inner_eq_vacuum
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW1 : theory.W1)
    (w₁ w₂ : List (Labels.carrier × YangMills.TestFunction)) :
    inner ℂ (theory.fields.vector w₁).1 (theory.fields.vector w₂).1 =
      inner ℂ theory.fields.vacuum.1
        (theory.fields.vector (oaiAdjointWord theory w₁ ++ w₂)).1 := by
  induction w₁ generalizing w₂ with
  | nil => rfl
  | cons letter rest ih =>
    simp only [oaiAdjointWord, List.append_assoc, List.singleton_append]
    change inner ℂ (theory.fields.field letter.1 letter.2 (theory.fields.vector rest)).1
        (theory.fields.vector w₂).1 = _
    rw [hW1.adjoint letter.1 letter.2 (theory.fields.vector rest) (theory.fields.vector w₂)]
    exact ih ((theory.adjointLabel letter.1, YangMills.conjugateTest letter.2) :: w₂)

theorem oaiSpectralLaplace_real_eq_vacuum
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    (word : List (Labels.carrier × YangMills.TestFunction)) (s : ℝ) :
    oaiSpectralLaplace theory (theory.fields.vector word).1 (s : ℂ) =
      inner ℂ theory.fields.vacuum.1
        (theory.fields.vector (oaiAdjointWord theory word ++
          oaiTransformWord theory (theory.poincare.pureTranslation (s • oaiTimeUnit)) word)).1 := by
  rw [oaiSpectralLaplace_real theory hW0, ← theory.translationCompatibility (s • oaiTimeUnit),
    oai_poincare_vector theory hW2, oai_vector_inner_eq_vacuum theory hW1]

lemma oai_vacuum_inner_eq_vacuumExpectation
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem H Labels)
    (word : List (Labels.carrier × YangMills.TestFunction)) :
    inner ℂ fields.vacuum.1 (fields.vector word).1 =
      fields.vacuumExpectation
        (fun i : Fin word.length => (word.get i).1)
        (fun i : Fin word.length => (word.get i).2) := by
  unfold YangMills.FieldSystem.vacuumExpectation
  congr 2
  have hof : (List.ofFn fun i : Fin word.length => ((word.get i).1, (word.get i).2)) = word := by
    refine List.ext_get (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hof]

theorem oaiSpectralLaplace_real_eq_vacuumExpectation
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels)
    (hW0 : theory.W0) (hW1 : theory.W1) (hW2 : theory.W2)
    (word : List (Labels.carrier × YangMills.TestFunction)) (s : ℝ) :
    let fullWord := oaiAdjointWord theory word ++
      oaiTransformWord theory (theory.poincare.pureTranslation (s • oaiTimeUnit)) word
    oaiSpectralLaplace theory (theory.fields.vector word).1 (s : ℂ) =
      theory.fields.vacuumExpectation
        (fun i : Fin fullWord.length => (fullWord.get i).1)
        (fun i : Fin fullWord.length => (fullWord.get i).2) := by
  intro fullWord
  rw [oaiSpectralLaplace_real_eq_vacuum theory hW0 hW1 hW2 word s,
    oai_vacuum_inner_eq_vacuumExpectation theory.fields fullWord]

private lemma differentiableAt_conj_comp_conj {g : ℂ → ℂ} {x : ℂ}
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ x)) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) x := by
  have hd := hg.hasDerivAt
  refine (HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv g (starRingEnd ℂ x))) ?_)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have hconj : Continuous (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj
  have htend : Filter.Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(hconj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp only [map_zero]; exact le_rfl),
       eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
  have hcomp := (hconj.continuousAt.tendsto.comp (hd.comp htend))
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  simp [map_sub, map_add]

/-- Schwarz reflection uniqueness on the upper half-plane: any function
continuous on `{z : ℂ | 0 ≤ z.im}`, holomorphic on `{z : ℂ | 0 < z.im}`,
and vanishing on `ℝ` vanishes identically on `{z : ℂ | 0 ≤ z.im}`. -/
theorem oai_upper_half_plane_eq_zero
    {g : ℂ → ℂ}
    (hcont : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hreal : ∀ s : ℝ, g (s : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.im → g z = 0 := by
  let G : ℂ → ℂ := fun z => if 0 ≤ z.im then g z else starRingEnd ℂ (g (starRingEnd ℂ z))
  let S₁ : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let S₂ : Set ℂ := {z : ℂ | z.im ≤ 0}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const Complex.continuous_im
  have hS₂ : IsClosed S₂ := isClosed_le Complex.continuous_im continuous_const
  have hG_S₁ : Set.EqOn G g S₁ := fun z hz => if_pos hz
  have hG_S₂ : Set.EqOn G (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) S₂ := by
    intro z hz
    by_cases h0 : 0 ≤ z.im
    · have him : z.im = 0 := le_antisymm hz h0
      have hzre : z = (z.re : ℂ) := Complex.ext rfl him
      dsimp only [G]
      rw [if_pos h0, hzre, Complex.conj_ofReal, hreal, map_zero]
    · exact if_neg h0
  have hG_cont : Continuous G := by
    rw [← continuousOn_univ, show (Set.univ : Set ℂ) = S₁ ∪ S₂ from by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, true_iff]
      exact (le_total z.im 0).symm]
    refine (hcont.congr hG_S₁).union_of_isClosed ?_ hS₁ hS₂
    refine (Complex.continuous_conj.comp_continuousOn
      (hcont.comp Complex.continuous_conj.continuousOn fun z hz => ?_)).congr hG_S₂
    simpa [S₁, S₂] using hz
  let rectInt (z w : ℂ) : ℂ := Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G
  have hrect_upper : ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → rectInt z w = 0 := by
    intro z w hz hw
    dsimp only [rectInt]
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G z w
      hG_cont.continuousOn fun x hx => ?_
    have him : 0 < x.im := by
      have hx2 := hx.2.1
      have hmin : 0 ≤ min z.im w.im := le_min hz hw
      linarith
    have hmem : x ∈ {u : ℂ | 0 < u.im} := him
    have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
    have hd : DifferentiableAt ℂ g x := hdiff.differentiableAt (hopen.mem_nhds hmem)
    exact (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem)
      fun u hu => if_pos (le_of_lt (show 0 < u.im from hu)))).differentiableWithinAt
  have hrect_lower : ∀ z w : ℂ, z.im ≤ 0 → w.im ≤ 0 → rectInt z w = 0 := by
    intro z w hz hw
    dsimp only [rectInt]
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G z w
      hG_cont.continuousOn fun x hx => ?_
    have him : x.im < 0 := by
      have hx2 := hx.2.2
      have hmax : max z.im w.im ≤ 0 := max_le hz hw
      linarith
    have hmem : starRingEnd ℂ x ∈ {u : ℂ | 0 < u.im} := by simpa using him
    have hopenU : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
    have hopenL : IsOpen {u : ℂ | u.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hd : DifferentiableAt ℂ (fun u => starRingEnd ℂ (g (starRingEnd ℂ u))) x :=
      differentiableAt_conj_comp_conj (hdiff.differentiableAt (hopenU.mem_nhds hmem))
    exact (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopenL.mem_nhds him)
      fun u hu => if_neg (not_le_of_gt (show u.im < 0 from hu)))).differentiableWithinAt
  have hrect_all : ∀ z w : ℂ, rectInt z w = 0 := by
    intro z w
    by_cases hz : 0 ≤ z.im <;> by_cases hw : 0 ≤ w.im
    · exact hrect_upper z w hz hw
    · have hsplit (a b : ℂ) : rectInt a b = rectInt a (b.re : ℂ) + rectInt (a.re : ℂ) b := by
        simp only [rectInt, Complex.wedgeIntegral_add_wedgeIntegral_eq]
        have hre0 : ∀ u v : ℝ, (∫ x : ℝ in u..v, G (x + (0 : ℝ) * Complex.I)) = 0 := by
          intro u v
          simp only [show ∀ x : ℝ, G (x + (0 : ℝ) * Complex.I) = 0 from fun x => by
            simpa [G] using hreal x, intervalIntegral.integral_zero]
        have hy1 : (∫ y : ℝ in a.im..b.im, G (b.re + y * Complex.I)) =
            (∫ y : ℝ in a.im..0, G (b.re + y * Complex.I)) +
            (∫ y : ℝ in (0 : ℝ)..b.im, G (b.re + y * Complex.I)) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)).symm
        have hy2 : (∫ y : ℝ in a.im..b.im, G (a.re + y * Complex.I)) =
            (∫ y : ℝ in a.im..0, G (a.re + y * Complex.I)) +
            (∫ y : ℝ in (0 : ℝ)..b.im, G (a.re + y * Complex.I)) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)).symm
        simp only [Complex.ofReal_re, Complex.ofReal_im, hre0, hy1, hy2, smul_add, sub_zero, zero_sub]
        ring
      rw [hsplit z w, hrect_upper z (w.re : ℂ) hz (by simp),
        hrect_lower (z.re : ℂ) w (by simp) (le_of_not_ge hw), add_zero]
    · have hswap : rectInt z w = rectInt w z := add_comm _ _
      rw [hswap]
      have hsplit (a b : ℂ) : rectInt a b = rectInt a (b.re : ℂ) + rectInt (a.re : ℂ) b := by
        simp only [rectInt, Complex.wedgeIntegral_add_wedgeIntegral_eq]
        have hre0 : ∀ u v : ℝ, (∫ x : ℝ in u..v, G (x + (0 : ℝ) * Complex.I)) = 0 := by
          intro u v
          simp only [show ∀ x : ℝ, G (x + (0 : ℝ) * Complex.I) = 0 from fun x => by
            simpa [G] using hreal x, intervalIntegral.integral_zero]
        have hy1 : (∫ y : ℝ in a.im..b.im, G (b.re + y * Complex.I)) =
            (∫ y : ℝ in a.im..0, G (b.re + y * Complex.I)) +
            (∫ y : ℝ in (0 : ℝ)..b.im, G (b.re + y * Complex.I)) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)).symm
        have hy2 : (∫ y : ℝ in a.im..b.im, G (a.re + y * Complex.I)) =
            (∫ y : ℝ in a.im..0, G (a.re + y * Complex.I)) +
            (∫ y : ℝ in (0 : ℝ)..b.im, G (a.re + y * Complex.I)) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)
            ((hG_cont.comp (by fun_prop)).intervalIntegrable _ _)).symm
        simp only [Complex.ofReal_re, Complex.ofReal_im, hre0, hy1, hy2, smul_add, sub_zero, zero_sub]
        ring
      rw [hsplit w z, hrect_upper w (z.re : ℂ) hw (by simp),
        hrect_lower (w.re : ℂ) z (by simp) (le_of_not_ge hz), add_zero]
    · exact hrect_lower z w (le_of_not_ge hz) (le_of_not_ge hw)
  have hG_cons : Complex.IsConservativeOn G Set.univ :=
    fun z w _ => add_eq_zero_iff_eq_neg.mp (hrect_all z w)
  have hG_diff_on : DifferentiableOn ℂ G Set.univ :=
    (hG_cons.isExactOn_univ hG_cont).differentiableOn isOpen_univ
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := hG_diff_on.analyticOnNhd isOpen_univ
  have htend : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹ : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_add_atTop_nat 1)))).congr' ?_
      exact Filter.Eventually.of_forall fun k => by simp
    · exact Filter.Eventually.of_forall fun k => by simp [Nat.cast_add_one_ne_zero]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 :=
    htend.frequently (Filter.Eventually.of_forall (fun k => by
      simpa [G] using hreal (((k + 1 : ℕ) : ℝ)⁻¹))).frequently
  have hzero : Set.EqOn G 0 Set.univ :=
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) hfreq
  intro z hz
  have := hzero (Set.mem_univ z)
  simpa [G, if_pos hz] using this

/-- Uniqueness in the upper half-plane from real-axis agreement: any two functions
continuous on `{z : ℂ | 0 ≤ z.im}` and holomorphic on `{z : ℂ | 0 < z.im}` that
agree on `ℝ` agree on all of `{z : ℂ | 0 ≤ z.im}`. -/
theorem oai_upper_half_plane_eq_of_real_eq
    {f₁ f₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn f₁ {z : ℂ | 0 ≤ z.im})
    (hd₁ : DifferentiableOn ℂ f₁ {z : ℂ | 0 < z.im})
    (hc₂ : ContinuousOn f₂ {z : ℂ | 0 ≤ z.im})
    (hd₂ : DifferentiableOn ℂ f₂ {z : ℂ | 0 < z.im})
    (hreal : ∀ s : ℝ, f₁ (s : ℂ) = f₂ (s : ℂ)) :
    ∀ z : ℂ, 0 ≤ z.im → f₁ z = f₂ z := by
  intro z hz
  have hdiff0 := oai_upper_half_plane_eq_zero (hc₁.sub hc₂) (hd₁.sub hd₂)
    (fun s => by simp [hreal s]) z hz
  exact sub_eq_zero.mp hdiff0

/-- Any upper half-plane holomorphic continuation `F : ℂ → ℂ` (continuous up to `ℝ`)
whose real-axis values equal `oaiSpectralLaplace theory u (s : ℂ)` agrees identically
with `oaiSpectralLaplace theory u` on `{z : ℂ | 0 ≤ z.im}`, and in particular at
`z = Complex.I * t` (`inner ℂ u (oaiEuclideanSemigroup theory t u)`). -/
theorem oaiSpectralLaplace_eq_of_real_eq
    {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (theory : YangMills.WightmanTheory H Labels) (hW0 : theory.W0)
    (u : H.carrier) (F : ℂ → ℂ)
    (hF_cont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_real : ∀ s : ℝ, F (s : ℂ) = oaiSpectralLaplace theory u (s : ℂ)) :
    ∀ z : ℂ, 0 ≤ z.im → F z = oaiSpectralLaplace theory u z :=
  oai_upper_half_plane_eq_of_real_eq hF_cont hF_diff
    (oaiSpectralLaplace_continuousOn theory hW0 u)
    (oaiSpectralLaplace_differentiableOn theory hW0 u)
    hF_real

end

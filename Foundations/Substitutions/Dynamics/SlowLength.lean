import Foundations.Substitutions.Dynamics.SlowSpan
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Slow chains cancel every chain of positive length

`dens ell X` is the signed density of a chain: the sum of its tiles' interval indicators.
It is exactly self-similar under inflation (`dens_infl`), and its integral is the total
signed length (`integral_dens`). A chain of positive length therefore has an open window
of constant positive density, and a slow chain clears a lattice tile inside that window.
From that level on, every inflation level carries a tile on which the positive chain is
positive and the slow chain is exactly zero (`slow_cancels`). No gap or error term is used.
-/

namespace PisotSpec.SlowLength

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkItinerary TileChains
open SlowSpan MeasureTheory Set Filter Topology

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Indicator of the tile `(c, w)` at the point `t`. -/
noncomputable def cell (ell : Fin n → ℝ) (c : Fin n) (t : ℝ) (w : Fin n → ℤ) : ℝ :=
  (Ico (observedLength ell w) (observedLength ell w + ell c)).indicator 1 t

/-- Signed density of a chain. -/
noncomputable def dens (ell : Fin n → ℝ) (X : Fin n → Lau n) (t : ℝ) : ℝ :=
  ∑ c, ev (cell ell c t) (X c)

/-- Total signed length of a chain. -/
noncomputable def totalLength (ell : Fin n → ℝ) (X : Fin n → Lau n) : ℝ :=
  ∑ c, ell c * ev (fun _ => 1) (X c)

theorem ev_zsmul (h : (Fin n → ℤ) → ℝ) (c : ℤ) (f : Lau n) : ev h (c • f) = c * ev h f := by
  conv_lhs => rw [expand f, Finset.smul_sum, ev_sum]
  conv_rhs => rw [expand f, ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [AddMonoidAlgebra.smul_single, ev_single, ev_single]
  simp [mul_assoc]

theorem ev_mu (h : (Fin n → ℤ) → ℝ) (k : ℕ) (f : Lau n) :
    ev h (mu sigma k f) = ev (fun v => h ((sigma.mat^k) *ᵥ v)) f := by
  conv_lhs => rw [expand f, map_sum, ev_sum]
  conv_rhs => rw [ev]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mu_single, ev_single]

theorem dens_add (X Y : Fin n → Lau n) (t : ℝ) : dens ell (X+Y) t = dens ell X t + dens ell Y t := by
  simp only [dens, Pi.add_apply, ev_add, Finset.sum_add_distrib]

theorem dens_neg (X : Fin n → Lau n) (t : ℝ) : dens ell (-X) t = -dens ell X t := by
  simp only [dens, Pi.neg_apply, ev_neg, Finset.sum_neg_distrib]

theorem dens_zero (t : ℝ) : dens ell (0 : Fin n → Lau n) t = 0 := by
  simp [dens, ev_zero]

theorem dens_zsmul (c : ℤ) (X : Fin n → Lau n) (t : ℝ) : dens ell (c • X) t = c * dens ell X t := by
  simp only [dens, Pi.smul_apply, ev_zsmul, Finset.mul_sum]

theorem dens_sum {ι : Type*} (s : Finset ι) (F : ι → Fin n → Lau n) (t : ℝ) :
    dens ell (∑ i ∈ s, F i) t = ∑ i ∈ s, dens ell (F i) t := by
  simp only [dens, Finset.sum_apply, ev_sum]
  exact Finset.sum_comm

theorem dens_tile (a : Fin n) (D : Fin n → ℤ) (t : ℝ) :
    dens ell (Pi.single a (mon D)) t = cell ell a t D := by
  unfold dens
  rw [Finset.sum_eq_single a, Pi.single_eq_same, ev_mon]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, ev_zero]
  · simp

theorem length_ab_nonneg (lengths : sigma.LengthVec beta ell) (u : List (Fin n)) :
    0 ≤ observedLength ell (ab u) := by
  unfold observedLength ab
  exact Finset.sum_nonneg fun i _ => mul_nonneg (lengths.1 i).le (by push_cast; positivity)

private theorem ico_join {p α γ t : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    (Ico p (p+α)).indicator (1 : ℝ → ℝ) t + (Ico (p+α) (p+α+γ)).indicator 1 t =
      (Ico p (p+(α+γ))).indicator 1 t := by
  have e := congrFun (indicator_union_of_disjoint
    (Ico_disjoint_Ico_same (a := p) (b := p+α) (c := p+α+γ)) (1 : ℝ → ℝ)) t
  rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)] at e
  rw [← add_assoc]
  exact e.symm

/-- A chain is the indicator of its covered interval. -/
theorem dens_chain (lengths : sigma.LengthVec beta ell) (u : List (Fin n)) (D : Fin n → ℤ) (t : ℝ) :
    dens ell (chain u D) t =
      (Ico (observedLength ell D) (observedLength ell D + observedLength ell (ab u))).indicator 1 t := by
  induction u generalizing D with
  | nil => simp [chain, dens_zero, ab_nil, observedLength]
  | cons a u ih =>
    rw [chain, dens_add, dens_tile, ih, cell, length_add, length_single, ab_cons, length_add,
      length_single]
    exact ico_join (lengths.1 a).le (length_ab_nonneg lengths u)

theorem dens_smul_chain (f : Lau n) (u : List (Fin n)) (t : ℝ) :
    dens ell (f • chain u 0) t = ev (fun v => dens ell (chain u v) t) f := by
  conv_lhs => rw [expand f, Finset.sum_smul, dens_sum]
  conv_rhs => rw [ev]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : AddMonoidAlgebra.single v (f.coeff v) = (f.coeff v) • mon v := by
    simp [mon, AddMonoidAlgebra.smul_single]
  rw [e, smul_assoc, mon_chain, add_zero, dens_zsmul]

/-- Exact self-similarity of the density. -/
theorem dens_infl (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (k : ℕ)
    (X : Fin n → Lau n) (s : ℝ) : dens ell (infl sigma k X) (beta^k * s) = dens ell X s := by
  unfold infl
  rw [dens_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dens_smul_chain, ev_mu]
  congr 1
  funext v
  have la : observedLength ell (ab (sigma.iter k a)) = beta^k * ell a := by
    rw [← sigma.len_iter lengths k a, Subst.len, sum_map_eq_ab, observedLength]
  rw [dens_chain lengths, length_pow lengths, la, cell]
  have hk : 0 < beta^k := pow_pos hb k
  simp only [indicator_apply, mem_Ico]
  refine if_congr ?_ rfl rfl
  rw [← mul_add, mul_le_mul_iff_right₀ hk, mul_lt_mul_iff_right₀ hk]

theorem cell_integrable (c : Fin n) (w : Fin n → ℤ) : Integrable (fun t => cell ell c t w) := by
  unfold cell
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

theorem integral_cell (lengths : sigma.LengthVec beta ell) (c : Fin n) (w : Fin n → ℤ) :
    ∫ t, cell ell c t w = ell c := by
  unfold cell
  rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith [lengths.1 c])]
  ring

/-- The integral of the density is the total signed length. -/
theorem integral_dens (lengths : sigma.LengthVec beta ell) (X : Fin n → Lau n) :
    ∫ t, dens ell X t = totalLength ell X := by
  unfold dens totalLength
  rw [integral_finsetSum _ fun c _ => ?_]
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold ev
    rw [integral_finsetSum _ fun w _ => (cell_integrable c w).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul, integral_cell lengths]
    ring
  · unfold ev
    exact integrable_finsetSum _ fun w _ => (cell_integrable c w).const_mul _

private theorem cell_eventually {c : Fin n} {w : Fin n → ℤ} {x : ℝ} (hp : x ≠ observedLength ell w)
    (hq : x ≠ observedLength ell w + ell c) : ∀ᶠ t in 𝓝 x, cell ell c t w = cell ell c x w := by
  unfold cell
  by_cases h : x ∈ Ioo (observedLength ell w) (observedLength ell w + ell c)
  · filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
    rw [indicator_of_mem (Ioo_subset_Ico_self ht), indicator_of_mem (Ioo_subset_Ico_self h)]; rfl
  · have out : x ∈ (Icc (observedLength ell w) (observedLength ell w + ell c))ᶜ :=
      fun hc => h ⟨lt_of_le_of_ne hc.1 (Ne.symm hp), lt_of_le_of_ne hc.2 hq⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds out] with t ht
    rw [indicator_of_notMem (fun h' => ht (Ico_subset_Icc_self h')),
      indicator_of_notMem (fun h' => out (Ico_subset_Icc_self h'))]

/-- Away from tile endpoints the density is locally constant. -/
theorem dens_eventually {X : Fin n → Lau n} {x : ℝ}
    (hx : ∀ c, ∀ w ∈ (X c).coeff.support, x ≠ observedLength ell w ∧ x ≠ observedLength ell w + ell c) :
    ∀ᶠ t in 𝓝 x, dens ell X t = dens ell X x := by
  have all : ∀ᶠ t in 𝓝 x, ∀ c, ∀ w ∈ (X c).coeff.support, cell ell c t w = cell ell c x w :=
    eventually_all.mpr fun c => (eventually_all_finset _).mpr fun w hw =>
      cell_eventually (hx c w hw).1 (hx c w hw).2
  filter_upwards [all] with t ht
  unfold dens ev
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w hw => by rw [ht c w hw]

/-- A chain of positive length has positive density at a point off its tile endpoints. -/
theorem exists_pos_point (lengths : sigma.LengthVec beta ell) {X : Fin n → Lau n}
    (pos : 0 < totalLength ell X) :
    ∃ x : ℝ, (∀ c, ∀ w ∈ (X c).coeff.support,
      x ≠ observedLength ell w ∧ x ≠ observedLength ell w + ell c) ∧ 0 < dens ell X x := by
  classical
  let E : Finset ℝ := Finset.univ.biUnion fun c =>
    (X c).coeff.support.biUnion fun w => {observedLength ell w, observedLength ell w + ell c}
  by_contra no
  push Not at no
  have ae : (fun t => dens ell X t) ≤ᵐ[volume] 0 := by
    filter_upwards [E.countable_toSet.ae_notMem volume] with t ht
    refine no t fun c w hw => ?_
    constructor <;> intro e <;> apply ht <;>
      simp only [E, Finset.coe_biUnion, Finset.coe_univ, mem_iUnion, Finset.mem_coe,
        Finset.coe_insert, Finset.coe_singleton] <;>
      exact ⟨c, mem_univ c, w, hw, by simp [e]⟩
  have := integral_nonpos_of_ae ae
  rw [integral_dens lengths] at this
  linarith

theorem length_single_int (c : Fin n) (m : ℤ) : observedLength ell (Pi.single c m) = ell c * m := by
  unfold observedLength
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

/-- **A slow chain cancels every chain of positive length.** If `X` is slow and `Y` has positive
total length, then from some level on, every inflation level has a tile where `Y` is positive
and `X` is exactly zero. -/
theorem slow_cancels (lengths : sigma.LengthVec beta ell) (hb : 1 < beta) {X Y : Fin n → Lau n}
    (slow : Slow sigma ell X) (pos : 0 < totalLength ell Y) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∃ T : Tile n,
      0 < coef (infl sigma k Y) T ∧ coef (infl sigma k X) T = 0 := by
  have hb0 : 0 < beta := zero_lt_one.trans hb
  obtain ⟨x, hx, px⟩ := exists_pos_point lengths pos
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp (dens_eventually hx)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [totalLength] at pos
    · exact h
  let c : Fin n := ⟨0, hn⟩
  have lc := lengths.1 c
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (ell c / ε) hb
  have big : ell c < ε * beta^k₀ := by rw [div_lt_iff₀ hε] at hk₀; linarith
  set P := beta^k₀ * (x - ε) with hP
  let m : ℤ := ⌊P / ell c⌋ + 1
  have m1 : P < ell c * m := by
    have := Int.lt_floor_add_one (P / ell c)
    rw [div_lt_iff₀ lc] at this
    simp only [m]; push_cast; linarith
  have m2 : ell c * m ≤ P + ell c := by
    have := Int.floor_le (P / ell c)
    rw [le_div_iff₀ lc] at this
    simp only [m]; push_cast; linarith
  let Q : Tile n := (c, Pi.single c m)
  have hQl : lft ell Q = ell c * m := length_single_int c m
  have hQr : rgt ell Q = ell c * m + ell c := by simp only [rgt, Q]; rw [length_single_int]
  obtain ⟨j, R, below, clr⟩ := slow k₀ Q
  obtain ⟨bl, br⟩ := below_inside lengths below
  have lr := lft_lt_rgt lengths R
  refine ⟨k₀ + j, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have clr' := Cleared.infl lengths hb0.le clr i
  have hk0 : 0 < beta^k₀ := pow_pos hb0 _
  have hj0 : 0 < beta^j := pow_pos hb0 _
  have hi0 : 0 < beta^i := pow_pos hb0 _
  let s := (lft ell R + rgt ell R) / 2 / beta^(k₀+j)
  let t := beta^i * ((lft ell R + rgt ell R) / 2)
  have ts : t = beta^(k₀+j+i) * s := by
    simp only [t, s, pow_add]; field_simp
  have sx : dist s x < ε := by
    rw [Real.dist_eq, abs_lt]
    have e : s * (beta^k₀ * beta^j) = (lft ell R + rgt ell R) / 2 := by
      simp only [s, pow_add]; field_simp
    have lo : beta^j * lft ell Q < (lft ell R + rgt ell R) / 2 := by linarith
    have hi : (lft ell R + rgt ell R) / 2 < beta^j * rgt ell Q := by linarith
    rw [hQl] at lo; rw [hQr] at hi
    constructor
    · by_contra h; push Not at h
      have : s * (beta^k₀ * beta^j) ≤ (x - ε) * (beta^k₀ * beta^j) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    · by_contra h; push Not at h
      have : (x + ε) * (beta^k₀ * beta^j) ≤ s * (beta^k₀ * beta^j) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  have dt : 0 < dens ell (infl sigma (k₀+j+i) Y) t := by
    rw [ts, dens_infl lengths hb0, near sx]; exact px
  unfold dens ev at dt
  obtain ⟨c', -, hc'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (by simpa using dt)
  obtain ⟨w, -, hw⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hc')
  have mem : t ∈ Ico (observedLength ell w) (observedLength ell w + ell c') := by
    by_contra h
    simp [cell, indicator_of_notMem h] at hw
  have hw' : (0 : ℝ) < ((infl sigma (k₀+j+i) Y c').coeff w : ℝ) := by
    simpa [cell, indicator_of_mem mem] using hw
  refine ⟨(c', w), by exact_mod_cast hw', ?_⟩
  by_contra ne
  rcases clr' (c', w) ne with h | h
  · simp only [rgt] at h
    have : beta^i * lft ell R < t := by simp only [t]; nlinarith
    linarith [mem.2]
  · simp only [lft] at h
    have : t < beta^i * rgt ell R := by simp only [t]; nlinarith
    linarith [mem.1]

theorem totalLength_neg (X : Fin n → Lau n) : totalLength ell (-X) = -totalLength ell X := by
  simp only [totalLength, Pi.neg_apply, ev_neg, mul_neg, Finset.sum_neg_distrib]

/-- A slow chain has total signed length zero. -/
theorem length_eq_zero_of_slow (lengths : sigma.LengthVec beta ell) (hb : 1 < beta)
    {X : Fin n → Lau n} (slow : Slow sigma ell X) : totalLength ell X = 0 := by
  rcases lt_trichotomy (totalLength ell X) 0 with h | h | h
  · have pos : 0 < totalLength ell (-X) := by rw [totalLength_neg]; linarith
    obtain ⟨K, hK⟩ := slow_cancels lengths hb slow pos
    obtain ⟨T, p, z⟩ := hK K le_rfl
    rw [infl_neg, coef_neg, z] at p
    exact absurd p (lt_irrefl 0)
  · exact h
  · obtain ⟨K, hK⟩ := slow_cancels lengths hb slow h
    obtain ⟨T, p, z⟩ := hK K le_rfl
    rw [z] at p
    exact absurd p (lt_irrefl 0)

end PisotSpec.SlowLength

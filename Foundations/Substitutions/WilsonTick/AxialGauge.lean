import Foundations.Substitutions.WilsonTick.ZTree

/-! Partial private-plaquette covers and the complete axial forest.

`ZTree.energy_mean_tree` assumed a ranked private-plaquette cover of *every* non-tree link. On the
periodic lattice no such cover exists: the flat connections (commuting holonomies around the four
periods) form a positive-dimensional zero-action family in tree gauge, so `Z(β)` decays more slowly
than `β^{-3M/2}`. The comparison is changed at that term:

* `energy_mean_partial`: if only `N ⊆` (non-tree links) is covered, with `D = M - |N|` uncovered,
  `E_β energy ≤ (2/β)(|N| log 128 + 16 |F| + D log(8π β^{3/2}))`.
* `energy_plaq_partial`: per plaquette, the uncovered links cost `D log(8π β^{3/2}) / (6 n⁴)`, which
  vanishes in the volume limit at fixed `β` — the mesh-then-volume order is what removes it.
* `axialForest`: the complete axial forest on `(ℤ/n)⁴` (parent link along the first nonzero
  coordinate), with `mem_axial_T`: `(z, μ)` is a tree link iff `z_r = 0` for `r < μ` and `z_μ ≠ n - 1`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (A A_upper)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-! ### Partial covers -/

/-- **Energy mean with a partial private-plaquette cover.** -/
theorem energy_mean_partial (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (R : Forest n)
    (Nall N : Finset (Edge (Site n))) (hNall : ∀ e, e ∈ Nall ↔ e ∉ R.T) (hsub : N ⊆ Nall)
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e) :
    ∫ U : Cf, energy U ∂wmeas β ≤
      2 / β * (N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ) +
        (Nall.card - N.card : ℕ) * Real.log (8 * π * (β * √β))) := by
  have hβ0 : 0 < β := by linarith
  have hNT : ∀ e ∈ N, e ∉ R.T := fun e he => (hNall e).mp (hsub he)
  have hZ := partition_pos (G := SUtwo) (n := n) β
  have hZ2 := partition_pos (G := SUtwo) (n := n) (β / 2)
  have hpi := Real.pi_pos
  set r := 1 / β
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [div_le_one hβ0]; exact hβ
  set b := ∫ g, bump r g ∂SUtwo.probHaar
  set b0 := r * √r / (8 * π)
  have hb : b0 ≤ b := bump_mean hr0 hr1
  have hb0 : 0 < b0 := by positivity
  set K0 := 8 * π * (β * √β)
  have hK0 : 0 < K0 := by positivity
  have hbK : b0 * K0 = 1 := by
    have hs : √r = 1 / √β := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ0
    simp only [b0, K0, hs, r]
    field_simp
  set D := Nall.card - N.card
  have hcard : N.card + D = Nall.card := by
    have := Finset.card_le_card hsub; omega
  have hup := Z_upper hn (by linarith : (0 : ℝ) ≤ β / 2) R N π' kp ρ hNT hspec hrank
  have hlow := Z_lower hβ0.le hr0 R Nall hNall
  have hrβ : -β * (16 * r * (Fintype.card (Face (Per n)) : ℝ)) =
      -(16 * (Fintype.card (Face (Per n)) : ℝ)) := by simp only [r]; field_simp
  rw [hrβ] at hlow
  have hI : 2 / π * A (β / 2) ≤ 128 * b := (weight_vs_bump hβ).trans (by linarith)
  have hA0 : 0 ≤ 2 / π * A (β / 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
      fun v _ => Radial.rad_nonneg _ v)
  have hbpos : 0 < b := lt_of_lt_of_le hb0 hb
  -- `b^{|N|} ≤ b^{|Nall|} K0^D`
  have hpowb : b ^ N.card ≤ b ^ Nall.card * K0 ^ D := by
    rw [← hcard, pow_add, mul_assoc]
    have h1 : b0 ^ D * K0 ^ D = 1 := by rw [← mul_pow, hbK, one_pow]
    have h2 : b0 ^ D ≤ b ^ D := pow_le_pow_left₀ hb0.le hb _
    have h3 : 1 ≤ b ^ D * K0 ^ D := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    calc b ^ N.card = b ^ N.card * 1 := (mul_one _).symm
      _ ≤ b ^ N.card * (b ^ D * K0 ^ D) := mul_le_mul_of_nonneg_left h3 (by positivity)
  set Fc := (Fintype.card (Face (Per n)) : ℝ)
  have hratio : partition SUtwo n (β / 2) ≤
      (128 : ℝ) ^ N.card * K0 ^ D * Real.exp (16 * Fc) * partition SUtwo n β := by
    calc partition SUtwo n (β / 2) ≤ (2 / π * A (β / 2)) ^ N.card := hup
      _ ≤ (128 * b) ^ N.card := pow_le_pow_left₀ hA0 hI _
      _ = (128 : ℝ) ^ N.card * b ^ N.card := mul_pow _ _ _
      _ ≤ (128 : ℝ) ^ N.card * (b ^ Nall.card * K0 ^ D) :=
          mul_le_mul_of_nonneg_left hpowb (by positivity)
      _ = (128 : ℝ) ^ N.card * K0 ^ D * Real.exp (16 * Fc) *
            (Real.exp (-(16 * Fc)) * b ^ Nall.card) := by
          have : Real.exp (16 * Fc) * Real.exp (-(16 * Fc)) = 1 := by rw [← Real.exp_add]; simp
          linear_combination (-(128 : ℝ) ^ N.card * K0 ^ D * b ^ Nall.card) * this
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hlog : Real.log (partition SUtwo n (β / 2)) - Real.log (partition SUtwo n β) ≤
      N.card * Real.log 128 + 16 * Fc + D * Real.log K0 := by
    have h1 := Real.log_le_log hZ2 hratio
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at h1
    linarith
  have hJ := energy_ratio (n := n) hβ0
  rw [show 2 / β * (N.card * Real.log 128 + 16 * Fc + (D : ℝ) * Real.log K0) =
    (N.card * Real.log 128 + 16 * Fc + (D : ℝ) * Real.log K0) / (β / 2) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Per plaquette, volume first**: the uncovered links cost `D log(8πβ^{3/2})/(6 n⁴)`. -/
theorem energy_plaq_partial (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (R : Forest n)
    (Nall N : Finset (Edge (Site n))) (hNall : ∀ e, e ∈ Nall ↔ e ∉ R.T) (hsub : N ⊆ Nall)
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4) (ρ : Edge (Site n) → ℕ)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e)
    {Dm : ℕ} (hD : Nall.card ≤ N.card + Dm) :
    (∫ U : Cf, energy U ∂wmeas β) / (Fintype.card (Face (Per n)) : ℝ) ≤
      2 / β * (2 / 3 * Real.log 128 + 16 +
        Dm * Real.log (8 * π * (β * √β)) / (6 * ((n : ℕ) : ℝ) ^ 4)) := by
  have hβ0 : 0 < β := by linarith
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have hE := energy_mean_partial hn hβ R Nall N hNall hsub π' kp ρ hspec hrank
  have hNc : (N.card : ℝ) ≤ 4 * ((n : ℕ) : ℝ) ^ 4 := by
    have h2 : (N.card : ℝ) ≤ (Fintype.card (Edge (Site n)) : ℝ) := by
      exact_mod_cast Finset.card_le_univ N
    rw [card_edge_n] at h2; push_cast at h2; exact h2
  have hK : 0 ≤ Real.log (8 * π * (β * √β)) := by
    apply Real.log_nonneg
    have hs : 1 ≤ √β := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hβ
    have h1 : 1 ≤ β * √β := one_le_mul_of_one_le_of_one_le hβ hs
    have hp := Real.pi_gt_three
    calc (1 : ℝ) ≤ 8 * π * 1 := by nlinarith
      _ ≤ 8 * π * (β * √β) := by gcongr
  have hDc : ((Nall.card - N.card : ℕ) : ℝ) ≤ Dm := by exact_mod_cast (by omega : Nall.card - N.card ≤ Dm)
  have hl : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  rw [card_face_n]; push_cast
  rw [div_le_iff₀ (by positivity)]
  refine hE.trans ?_
  rw [card_face_n]; push_cast
  rw [show 2 / β * (2 / 3 * Real.log 128 + 16 + Dm * Real.log (8 * π * (β * √β)) /
      (6 * ((n : ℕ) : ℝ) ^ 4)) * (6 * ((n : ℕ) : ℝ) ^ 4) =
    2 / β * (4 * ((n : ℕ) : ℝ) ^ 4 * Real.log 128 + 16 * (6 * ((n : ℕ) : ℝ) ^ 4) +
      Dm * Real.log (8 * π * (β * √β))) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hDc hK]
/-! ### The complete axial forest -/

lemma zmod_val_sub_one {N : ℕ} [NeZero N] (a : ZMod N) (h : a.val ≠ 0) : (a - 1).val = a.val - 1 := by
  have hN : 1 < N := by have := ZMod.val_lt a; omega
  haveI : Fact (1 < N) := ⟨hN⟩
  rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]

lemma zmod_val_add_one {N : ℕ} [NeZero N] (a : ZMod N) (h : a.val + 1 < N) : (a + 1).val = a.val + 1 := by
  have hN : 1 < N := by omega
  haveI : Fact (1 < N) := ⟨hN⟩
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact h), ZMod.val_one]

/-- Depth: the sum of the coordinates' representatives in `[0, n)`. -/
def axDepth (x : Site n) : ℕ := ∑ r : Axis, (x r).val

/-- The parent direction: the first nonzero coordinate. -/
def axAxis (x : Site n) : Axis :=
  if (x 0).val ≠ 0 then 0 else if (x 1).val ≠ 0 then 1 else if (x 2).val ≠ 0 then 2 else 3

lemma axAxis_val (x : Site n) (h : axDepth x ≠ 0) : (x (axAxis x)).val ≠ 0 := by
  unfold axAxis
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · intro h3
    apply h
    simp only [ne_eq, not_not] at h0 h1 h2
    unfold axDepth
    rw [Fin.sum_univ_four, h0, h1, h2, h3]

lemma axDepth_sub_step (x : Site n) (μ : Axis) (h : (x μ).val ≠ 0) :
    axDepth (x - (step μ : Site n)) + 1 = axDepth x := by
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  unfold axDepth
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
  have e1 : ((x - (step μ : Site n)) μ).val = (x μ).val - 1 := by
    rw [show (x - (step μ : Site n)) μ = x μ - 1 by simp [step]]; exact zmod_val_sub_one _ h
  have e2 : ∑ r ∈ Finset.univ.erase μ, ((x - (step μ : Site n)) r).val =
      ∑ r ∈ Finset.univ.erase μ, (x r).val :=
    Finset.sum_congr rfl fun r hr => by
      rw [show (x - (step μ : Site n)) r = x r by
        simp [step, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hr)]]
  rw [e1, e2]; omega

/-- **The complete axial forest** on `(ℤ/n)⁴`, rooted at `0`. -/
def axialForest : Forest n where
  depth := axDepth
  up x := (x - (step (axAxis x) : Site n), axAxis x)
  head _ := true
  up_end x _ := ⟨fun _ => sub_add_cancel _ _, fun h => by simp at h⟩
  parent_lt x hx := by
    show axDepth (x - (step (axAxis x) : Site n)) < axDepth x
    have := axDepth_sub_step x (axAxis x) (axAxis_val x hx)
    omega

/-- Direction-`0` links below the wrap are tree links. -/
lemma axial_mem_T0 (z : Site n) (hz : (z 0).val + 1 < (n : ℕ)) :
    (z, (0 : Axis)) ∈ axialForest.T := by
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hx0 : ((z + (step (0 : Axis) : Site n)) 0).val = (z 0).val + 1 := by
    rw [show (z + (step (0 : Axis) : Site n)) 0 = z 0 + 1 by simp [step]]; exact zmod_val_add_one _ hz
  have hax : axAxis (z + (step (0 : Axis) : Site n)) = 0 := by
    unfold axAxis; rw [if_pos (by rw [hx0]; omega)]
  unfold Forest.T
  refine Finset.mem_image.mpr ⟨z + (step 0 : Site n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · show axDepth (z + (step 0 : Site n)) ≠ 0
    have : ((z + (step (0 : Axis) : Site n)) 0).val ≤ axDepth (z + (step 0 : Site n)) :=
      Finset.single_le_sum (f := fun r => ((z + (step (0 : Axis) : Site n)) r).val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (0 : Axis))
    omega
  · show (z + (step 0 : Site n) - (step (axAxis (z + (step 0 : Site n))) : Site n), axAxis (z + (step 0 : Site n))) = (z, 0)
    rw [hax, add_sub_cancel_right]

/-- Tree links in a direction `μ ≠ 0` have vanishing `0`-coordinate. -/
lemma axial_T_coord (e : Edge (Site n)) (he : e ∈ axialForest.T) (h2 : e.2 ≠ 0) :
    (e.1 0).val = 0 := by
  unfold Forest.T at he
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
  change axAxis x ≠ 0 at h2
  change ((x - (step (axAxis x) : Site n)) 0).val = 0
  have hx0 : (x 0).val = 0 := by
    by_contra h; apply h2; unfold axAxis; rw [if_pos h]
  rw [show (x - (step (axAxis x) : Site n)) 0 = x 0 by simp [step, Pi.single_apply, Ne.symm h2]]
  exact hx0

/-! ### The bulk private-plaquette cover -/

/-- The private plaquette of a bulk link `(y, μ)`, `μ ≠ 0`: the face `(y - e₀; 0, μ)`. -/
def bulkPlaq (e : Edge (Site n)) : Face (Per n) :=
  if h : (0 : Axis) < e.2 then (e.1 - (step 0 : Site n), ⟨((0 : Axis), e.2), h⟩)
  else (e.1, ⟨((0 : Axis), 1), by decide⟩)

/-- The bulk links: direction `≠ 0` and `0`-coordinate `≠ 0`. -/
def bulkSet : Finset (Edge (Site n)) := Finset.univ.filter fun e => e.2 ≠ 0 ∧ (e.1 0).val ≠ 0

lemma bulk_flink (e : Edge (Site n)) (he : e.2 ≠ 0) :
    flink (bulkPlaq e) 0 = (e.1 - (step 0 : Site n), 0) ∧ flink (bulkPlaq e) 1 = e ∧
      flink (bulkPlaq e) 2 = (e.1 - (step 0 : Site n) + (step e.2 : Site n), 0) ∧ flink (bulkPlaq e) 3 = (e.1 - (step 0 : Site n), e.2) := by
  have h : (0 : Axis) < e.2 := Fin.pos_iff_ne_zero.mpr he
  have hb : bulkPlaq e = (e.1 - (step 0 : Site n), ⟨((0 : Axis), e.2), h⟩) := dif_pos h
  rw [hb]
  have hv := flink_vals (e.1 - (step 0 : Site n), (⟨((0 : Axis), e.2), h⟩ : PlaqAxes))
  exact ⟨hv.1, by rw [hv.2.1]; simp only [sub_add_cancel], hv.2.2.1, hv.2.2.2⟩

lemma coord0_sub_step (y : Site n) (μ : Axis) (hμ : μ ≠ 0) (h : (y 0).val ≠ 0) :
    ((y - (step 0 : Site n) + (step μ : Site n)) 0).val = (y 0).val - 1 ∧ ((y - (step 0 : Site n)) 0).val = (y 0).val - 1 := by
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have e1 : (y - (step 0 : Site n)) 0 = y 0 - 1 := by simp [step]
  have e2 : (y - (step 0 : Site n) + (step μ : Site n)) 0 = y 0 - 1 := by simp [step, Pi.single_apply, Ne.symm hμ]
  rw [e1, e2]
  exact ⟨zmod_val_sub_one _ h, zmod_val_sub_one _ h⟩

lemma bulk_spec : ∀ e ∈ (bulkSet (n := n)), flink (bulkPlaq e) ((fun _ => (1 : Fin 4)) e) = e :=
  fun e he => (bulk_flink e (Finset.mem_filter.mp he).2.1).2.1

lemma bulk_rank : ∀ e ∈ (bulkSet (n := n)), ∀ j, j ≠ (fun _ => (1 : Fin 4)) e →
    flink (bulkPlaq e) j ∈ axialForest.T ∨
      (fun e : Edge (Site n) => (e.1 0).val) (flink (bulkPlaq e) j) < (fun e : Edge (Site n) => (e.1 0).val) e := by
  intro e he j hj
  obtain ⟨h2, h0⟩ := (Finset.mem_filter.mp he).2
  have hlt : (e.1 0).val < (n : ℕ) := by haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩; exact ZMod.val_lt _
  obtain ⟨f0, -, f2, f3⟩ := bulk_flink e h2
  obtain ⟨c1, c2⟩ := coord0_sub_step e.1 e.2 h2 h0
  fin_cases j
  · left; show flink (bulkPlaq e) 0 ∈ _
    rw [f0]; exact axial_mem_T0 _ (by rw [c2]; omega)
  · exact absurd rfl hj
  · left; show flink (bulkPlaq e) 2 ∈ _
    rw [f2]; exact axial_mem_T0 _ (by rw [c1]; omega)
  · right; show ((flink (bulkPlaq e) 3).1 0).val < (e.1 0).val
    rw [f3]; show ((e.1 - (step 0 : Site n)) 0).val < _; rw [c2]; omega

lemma bulk_not_T : ∀ e ∈ (bulkSet (n := n)), e ∉ axialForest.T := fun e he hT => by
  obtain ⟨h2, h0⟩ := (Finset.mem_filter.mp he).2
  exact h0 (axial_T_coord e hT h2)

/-- Fibres of the `0`-coordinate have at most `n³` sites. -/
private lemma axial_fiber_card (k : ℕ) :
    (Finset.univ.filter fun y : Site n => (y 0).val = k).card ≤ (n : ℕ) ^ 3 := by
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hinj : Set.InjOn (fun y : Site n => (Fin.tail y : Fin 3 → Per n))
      (Finset.univ.filter fun y : Site n => (y 0).val = k) := by
    intro y hy y' hy' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    have h0 : y 0 = y' 0 := ZMod.val_injective _ (hy.trans hy'.symm)
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y']
    simp only at h
    rw [h0, h]
  calc _ ≤ (Finset.univ : Finset (Fin 3 → Per n)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = (n : ℕ) ^ 3 := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **At most `5 n³` non-tree links are not bulk links.** -/
lemma nontree_card :
    (Finset.univ.filter fun e : Edge (Site n) => e ∉ axialForest.T).card ≤
      (bulkSet (n := n)).card + 5 * (n : ℕ) ^ 3 := by
  classical
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  set A := Finset.univ.filter fun e : Edge (Site n) => e.2 = 0 ∧ (e.1 0).val + 1 = (n : ℕ)
  set B := Finset.univ.filter fun e : Edge (Site n) => (e.1 0).val = 0
  have hsub : (Finset.univ.filter fun e : Edge (Site n) => e ∉ axialForest.T) ⊆ bulkSet ∪ (A ∪ B) := by
    intro e he
    have hT := (Finset.mem_filter.mp he).2
    simp only [Finset.mem_union, bulkSet, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : (e.1 0).val = 0
    · exact Or.inr (Or.inr h0)
    · by_cases h2 : e.2 = 0
      · right; left
        refine ⟨h2, ?_⟩
        have hlt : (e.1 0).val < (n : ℕ) := ZMod.val_lt _
        by_contra hne
        apply hT
        have : e = (e.1, (0 : Axis)) := Prod.ext rfl h2
        rw [this]; exact axial_mem_T0 _ (by omega)
      · exact Or.inl ⟨h2, h0⟩
  have hA : A.card ≤ (n : ℕ) ^ 3 := by
    refine le_trans ?_ (axial_fiber_card ((n : ℕ) - 1))
    refine Finset.card_le_card_of_injOn Prod.fst (fun e he => ?_) (fun e he e' he' h => ?_)
    · simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      omega
    · simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he he'
      exact Prod.ext h (he.1.trans he'.1.symm)
  have hB : B.card ≤ 4 * (n : ℕ) ^ 3 := by
    have hsubB : B ⊆ (Finset.univ.filter fun y : Site n => (y 0).val = 0) ×ˢ Finset.univ := by
      intro e he
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, Finset.mem_univ _⟩
    refine (Finset.card_le_card hsubB).trans ?_
    rw [Finset.card_product, Finset.card_univ, show Fintype.card Axis = 4 from rfl]
    have := axial_fiber_card (n := n) 0
    nlinarith
  calc _ ≤ (bulkSet ∪ (A ∪ B)).card := Finset.card_le_card hsub
    _ ≤ bulkSet.card + (A.card + B.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ _ := by omega

/-- **Energy per plaquette in the complete axial forest**: the `O(n³)` boundary links
contribute `5 log(8π β^{3/2}) / (6 n)`, which vanishes in the volume limit `n → ∞` at fixed `β`. -/
theorem energy_plaq_axial (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) :
    (∫ U : Cf, energy U ∂wmeas β) / (Fintype.card (Face (Per n)) : ℝ) ≤
      2 / β * (2 / 3 * Real.log 128 + 16 +
        5 * Real.log (8 * π * (β * √β)) / (6 * ((n : ℕ) : ℝ))) := by
  classical
  let Nall : Finset (Edge (Site n)) := Finset.univ.filter fun e => e ∉ axialForest.T
  have hNall : ∀ e, e ∈ Nall ↔ e ∉ axialForest.T := fun e => by simp [Nall]
  have hsub : bulkSet (n := n) ⊆ Nall := fun e he => (hNall e).mpr (bulk_not_T e he)
  have h := energy_plaq_partial hn hβ axialForest Nall bulkSet hNall hsub
    bulkPlaq (fun _ => 1) (fun e => (e.1 0).val) bulk_spec bulk_rank (nontree_card (n := n))
  refine h.trans_eq ?_
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (n : ℕ) := n.pos
    positivity
  push_cast
  congr 2
  field_simp [hn0]

end

end Foundations.Substitutions.WilsonTick.Orient

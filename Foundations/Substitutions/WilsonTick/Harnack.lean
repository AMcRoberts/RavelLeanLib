import Foundations.Substitutions.WilsonTick.Ground

/-! Local ratio bound for the slab-transfer vacuum.

If two slices `X`, `X'` agree outside a set `B` of spatial links, then for `β ≥ 0`

`heat X Y ≤ R_B · heat X' Y` and `h X ≤ R_B · h X'`, with `R_B = exp (β · (T_B + 2 |B|))`,

where `T_B` counts the small spatial faces that touch `B`. The constant depends only on `B`, not
on the volume. At the running coupling `β_N ≈ s log (1/a_N)` it is `a_N^(-s (T_B + 2|B|))`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin Classical

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} {a : Axis}

variable (a) in
/-- A small spatial face touches `B` when one of its four links lies in `B`. -/
def touches (B : Finset (Tile a n)) (f : SmallFace a n) : Prop :=
  (f.1, f.2.val.1) ∈ B ∨ (forward a f.1 f.2.val.1, f.2.val.2) ∈ B ∨
    (forward a f.1 f.2.val.2, f.2.val.1) ∈ B ∨ (f.1, f.2.val.2) ∈ B

variable (a) in
/-- Number of small spatial faces touching `B`. -/
def faceCount (B : Finset (Tile a n)) : ℕ := (Finset.univ.filter (touches a B)).card

variable {B : Finset (Tile a n)} {X X' : Leaf G a n}

lemma smallLoop_agree (hX : ∀ p, p ∉ B → X p = X' p) (f : SmallFace a n) (hf : ¬ touches a B f) :
    smallLoop a X f = smallLoop a X' f := by
  simp only [touches, not_or] at hf
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [smallLoop]
  rw [hX _ h1, hX _ h2, hX _ h3, hX _ h4]

lemma potential_local (hX : ∀ p, p ∉ B → X p = X' p) :
    potential a X' ≤ potential a X + 2 * faceCount a B := by
  unfold potential faceCount
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (touches a B),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (touches a B)
      (fun i => G.price (smallLoop a X i))]
  have e : ∑ i ∈ Finset.univ.filter (fun f => ¬ touches a B f), G.price (smallLoop a X' i) =
      ∑ i ∈ Finset.univ.filter (fun f => ¬ touches a B f), G.price (smallLoop a X i) :=
    Finset.sum_congr rfl fun i hi =>
      by rw [smallLoop_agree hX i (Finset.mem_filter.mp hi).2]
  have t : ∑ i ∈ Finset.univ.filter (touches a B), G.price (smallLoop a X' i) ≤
      ∑ i ∈ Finset.univ.filter (touches a B), (G.price (smallLoop a X i) + 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [(G.price_range (smallLoop a X' i)).2, (G.price_range (smallLoop a X i)).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at t
  rw [e]
  push_cast
  linarith

lemma transition_local (hX : ∀ p, p ∉ B → X p = X' p) (Y : Leaf G a n) (u : Thread G a n) :
    transition a X' Y u ≤ transition a X Y u + 2 * B.card := by
  unfold transition
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)
      (fun v => G.price (connect a X Y u v))]
  have e : ∑ v ∈ Finset.univ.filter (fun p => ¬ p ∈ B), G.price (connect a X' Y u v) =
      ∑ v ∈ Finset.univ.filter (fun p => ¬ p ∈ B), G.price (connect a X Y u v) :=
    Finset.sum_congr rfl fun v hv => by
      simp only [connect]; rw [hX v (Finset.mem_filter.mp hv).2]
  have t : ∑ v ∈ Finset.univ.filter (· ∈ B), G.price (connect a X' Y u v) ≤
      ∑ v ∈ Finset.univ.filter (· ∈ B), (G.price (connect a X Y u v) + 2) :=
    Finset.sum_le_sum fun v _ => by
      linarith [(G.price_range (connect a X' Y u v)).2, (G.price_range (connect a X Y u v)).1]
  have hc : (Finset.univ.filter (· ∈ B)).card = B.card := by congr 1; ext; simp
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc] at t
  rw [e]
  linarith

variable {β : ℝ}

/-- Local ratio constant. -/
def localRatio (a : Axis) (β : ℝ) (B : Finset (Tile a n)) : ℝ :=
  Real.exp (β * (faceCount a B + 2 * B.card))

lemma weight_local (hβ : 0 ≤ β) (hX : ∀ p, p ∉ B → X p = X' p) (Y : Leaf G a n)
    (u : Thread G a n) :
    Slice.weight a β X Y u ≤ localRatio a β B * Slice.weight a β X' Y u := by
  have hp := potential_local hX
  have ht := transition_local hX Y u
  unfold Slice.weight evenPart localRatio
  have hY := Real.exp_pos (-β * potential a Y / 2)
  have key : Real.exp (-β * potential a X / 2) * Real.exp (-β * transition a X Y u) ≤
      Real.exp (β * (faceCount a B + 2 * B.card)) *
        (Real.exp (-β * potential a X' / 2) * Real.exp (-β * transition a X' Y u)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hp hβ
    have h2 := mul_le_mul_of_nonneg_left ht hβ
    nlinarith
  calc Real.exp (-β * potential a X / 2) * Real.exp (-β * transition a X Y u) *
        Real.exp (-β * potential a Y / 2)
      ≤ Real.exp (β * (faceCount a B + 2 * B.card)) *
        (Real.exp (-β * potential a X' / 2) * Real.exp (-β * transition a X' Y u)) *
          Real.exp (-β * potential a Y / 2) := mul_le_mul_of_nonneg_right key hY.le
    _ = _ := by ring

theorem heat_local (hβ : 0 ≤ β) (hX : ∀ p, p ∉ B → X p = X' p) (Y : Leaf G a n) :
    heatR a β X Y ≤ localRatio a β B * heatR a β X' Y := by
  unfold heatR
  rw [← integral_const_mul]
  exact integral_mono (weight_integrable a β X Y) ((weight_integrable a β X' Y).const_mul _)
    fun u => weight_local hβ hX Y u

/-- Local ratio bound for the vacuum: changing the links in `B` changes `h` by at most `R_B`. -/
theorem top_local (hβ : 0 ≤ β) (hX : ∀ p, p ∉ B → X p = X' p) :
    top (trans n G a) (heatR a β) X ≤ localRatio a β B * top (trans n G a) (heatR a β) X' := by
  have hk := slab_bounds (a := a) (G := G) (n := n) hβ
  have hG := heat_ground (a := a) (G := G) (n := n) hβ
  set h := top (trans n G a) (heatR a β)
  set l := lam (trans n G a) (heatR (G := G) a β)
  have hl : 0 < l := hG.lam_pos
  have e : l * h X ≤ l * (localRatio a β B * h X') := by
    rw [← hG.eigen X, mul_left_comm, ← hG.eigen X']
    unfold op
    rw [← integral_const_mul]
    exact integral_mono ((hk.row_bm X).mul hG.bm).int (((hk.row_bm X').mul hG.bm).int.const_mul _)
      fun Y => by
        have := heat_local hβ hX Y
        have h0 := (hG.weight.pos Y).le
        calc heatR a β X Y * h Y ≤ localRatio a β B * heatR a β X' Y * h Y :=
              mul_le_mul_of_nonneg_right this h0
          _ = localRatio a β B * (heatR a β X' Y * h Y) := by ring
  exact le_of_mul_le_mul_left e hl

end

end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.Factor
import Foundations.Substitutions.WilsonTick.Harnack

/-! Conditional covariance structure of the actual one-slab Wilson transfer.

Write `M = evenPart` (spatial half-weight), `h = top` (vacuum), `w = M h`, and
`I X = ∫ kin X Y · w Y dμ`. Let `q_X (dY) = kin X Y · w Y dμ / I X`.

* `lam_factor`: `λ h X = M X · I X` (eigen-equation through `heat_factor`).
* `step_eq`: on gauge-invariant bounded `f`, the vacuum-normalized step is `E_{q_X} f`.
* `kin_joint`: for a change `X_B` supported in `B` and a change `X_C` that leaves `B` alone,
  `kin X_BC · kin X = kin X_B · kin X_C` (per-link product, `kin_prod`). So with
  `R_B = kin X_B / kin X`, `kin X_BC = kin X · R_B · R_C`.
* `norm_joint`: `I X_BC · I X / (I X_B · I X_C) = 1 + Cov_q(R_B,R_C)/(E_q R_B · E_q R_C)`.
* `potential_mixed`, `half_one`: the half-weight mixed term only sees small faces that touch
  both changes; it is `1` if none does.
* `vacuum_mixed`: `h X_BC · h X / (h X_B · h X_C)` = half-weight term × the covariance term.
* `copy_shift`: two copies `X`, `X_B`: `P f (X_B) - P f X = Cov_q(f, R_B) / E_q R_B`.
* `density_mixed`: the cross-interaction of the density of `q_X` between two disjoint changes
  of `Y` is the squared half-weight term times the next-step covariance term. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin Classical

noncomputable section

set_option autoImplicit false

namespace Tilt

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (kin : X → X → ℝ) (w : X → ℝ)

/-- Normalizer `I x = ∫ kin x y · w y`. -/
def norm (x : X) : ℝ := ∫ y, kin x y * w y ∂μ

/-- Expectation under `q_x (dy) = kin x y · w y dμ / I x`. -/
def ex (x : X) (f : X → ℝ) : ℝ := (∫ y, kin x y * w y * f y ∂μ) / norm μ kin w x

/-- Covariance under `q_x`. -/
def cov (x : X) (f g : X → ℝ) : ℝ := ex μ kin w x (fun y => f y * g y) - ex μ kin w x f * ex μ kin w x g

variable {μ kin w}

/-- If `kin x' = kin x · R`, the tilted integrals are `q_x`-expectations times `I x`. -/
lemma tilt_int {x x' : X} {R : X → ℝ} (hR : ∀ y, kin x' y = kin x y * R y)
    (hI : norm μ kin w x ≠ 0) (f : X → ℝ) :
    ∫ y, kin x' y * w y * f y ∂μ = norm μ kin w x * ex μ kin w x (fun y => f y * R y) := by
  unfold ex
  rw [mul_div_cancel₀ _ hI]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [hR]; ring)

lemma tilt_norm {x x' : X} {R : X → ℝ} (hR : ∀ y, kin x' y = kin x y * R y)
    (hI : norm μ kin w x ≠ 0) : norm μ kin w x' = norm μ kin w x * ex μ kin w x R := by
  have := tilt_int (w := w) hR hI (fun _ => 1)
  simp only [mul_one, one_mul] at this
  exact this

/-- Tilted expectation: `E_{q_{x'}} f = E_q (f R) / E_q R`. -/
lemma ex_tilt {x x' : X} {R : X → ℝ} (hR : ∀ y, kin x' y = kin x y * R y)
    (hI : norm μ kin w x ≠ 0) (f : X → ℝ) :
    ex μ kin w x' f = ex μ kin w x (fun y => f y * R y) / ex μ kin w x R := by
  have hn := tilt_norm (w := w) hR hI
  have e : ex μ kin w x' f = (∫ y, kin x' y * w y * f y ∂μ) / norm μ kin w x' := rfl
  rw [e, tilt_int hR hI, hn, mul_div_mul_left _ _ hI]

/-- Shift of the expectation under a tilt: `E_{q'} f - E_q f = Cov_q (f, R) / E_q R`. -/
theorem shift {x x' : X} {R : X → ℝ} (hR : ∀ y, kin x' y = kin x y * R y)
    (hI : norm μ kin w x ≠ 0) (hE : ex μ kin w x R ≠ 0) (f : X → ℝ) :
    ex μ kin w x' f - ex μ kin w x f = cov μ kin w x f R / ex μ kin w x R := by
  rw [ex_tilt hR hI, cov]
  field_simp

/-- Joint ratio for two tilts whose product is the joint tilt. -/
theorem joint {x xB xC xBC : X} {RB RC : X → ℝ} (hB : ∀ y, kin xB y = kin x y * RB y)
    (hC : ∀ y, kin xC y = kin x y * RC y) (hBC : ∀ y, kin xBC y = kin x y * (RB y * RC y))
    (hI : norm μ kin w x ≠ 0) (hEB : ex μ kin w x RB ≠ 0) (hEC : ex μ kin w x RC ≠ 0) :
    norm μ kin w xBC * norm μ kin w x / (norm μ kin w xB * norm μ kin w xC) =
      1 + cov μ kin w x RB RC / (ex μ kin w x RB * ex μ kin w x RC) := by
  rw [tilt_norm hBC hI, tilt_norm hB hI, tilt_norm hC hI, cov]
  field_simp
  ring

end Tilt

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

variable (G n a) in
/-- Vacuum `h` of the one-slab transfer. -/
abbrev vh (β : ℝ) : Leaf G a n → ℝ := top (trans n G a) (heatR a β)

variable (G n a) in
/-- Top eigenvalue. -/
abbrev vl (β : ℝ) : ℝ := lam (trans n G a) (heatR (G := G) a β)

variable (G n a) in
/-- `w = M h`. -/
def wv (β : ℝ) (Y : Leaf G a n) : ℝ := evenPart a β Y * vh G n a β Y

variable (G n a) in
/-- `I X = ∫ kin X Y · w Y`. -/
abbrev nI (β : ℝ) : Leaf G a n → ℝ := Tilt.norm (trans n G a) (kin a β) (wv G n a β)

variable (G n a) in
/-- `E_{q_X}`. -/
abbrev qE (β : ℝ) : Leaf G a n → (Leaf G a n → ℝ) → ℝ := Tilt.ex (trans n G a) (kin a β) (wv G n a β)

variable (G n a) in
/-- `Cov_{q_X}`. -/
abbrev qC (β : ℝ) : Leaf G a n → (Leaf G a n → ℝ) → (Leaf G a n → ℝ) → ℝ :=
  Tilt.cov (trans n G a) (kin a β) (wv G n a β)

lemma evenPart_pos (β : ℝ) (Y : Leaf G a n) : 0 < evenPart a β Y := Real.exp_pos _

lemma kin_pos (β : ℝ) (X Y : Leaf G a n) : 0 < kin a β X Y := Real.exp_pos _

lemma vh_pos (hβ : 0 ≤ β) (Y : Leaf G a n) : 0 < vh G n a β Y :=
  (heat_ground (a := a) (G := G) (n := n) hβ).weight.pos Y

/-- Gauge-invariant bounded inputs: the kernel `heat` integrates them as `M · kin · M`. -/
lemma heat_factor' (hβ : 0 ≤ β) (X : Leaf G a n) {F : Leaf G a n → ℝ} (hF : BM F)
    (hinv : ∀ (s : Thread G a n) Y, F (repaint a Y s) = F Y) :
    ∫ Y, heatR a β X Y * F Y ∂(trans n G a) =
      evenPart a β X * ∫ Y, kin a β X Y * evenPart a β Y * F Y ∂(trans n G a) := by
  rw [heat_factor hβ X hF hinv, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by simp only [weight_one]; ring)

/-- The eigen-equation in factored form: `λ h X = M X · I X`. -/
theorem lam_factor (hβ : 0 ≤ β) (X : Leaf G a n) :
    vl G n a β * vh G n a β X = evenPart a β X * nI G n a β X := by
  have hG := heat_ground (a := a) (G := G) (n := n) hβ
  rw [← hG.eigen X]
  unfold op
  rw [heat_factor' hβ X hG.bm (fun s Y => top_repaint hβ Y s)]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by simp only [wv]; ring)

lemma nI_pos (hβ : 0 ≤ β) (X : Leaf G a n) : 0 < nI G n a β X := by
  have h := lam_factor (G := G) (n := n) (a := a) hβ X
  have hl := (heat_ground (a := a) (G := G) (n := n) hβ).lam_pos
  have hp : 0 < vl G n a β * vh G n a β X := mul_pos hl (vh_pos hβ X)
  rw [h] at hp
  exact pos_of_mul_pos_right hp (evenPart_pos β X).le

/-- `h = M I / λ`. -/
lemma vh_eq (hβ : 0 ≤ β) (X : Leaf G a n) :
    vh G n a β X = evenPart a β X * nI G n a β X / vl G n a β := by
  have hl := (heat_ground (a := a) (G := G) (n := n) hβ).lam_pos
  rw [← lam_factor hβ X]
  field_simp

/-- On gauge-invariant bounded `f`, the vacuum-normalized step is the expectation under `q_X`. -/
theorem step_eq (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f)
    (hinv : ∀ (s : Thread G a n) Y, f (repaint a Y s) = f Y) (X : Leaf G a n) :
    ratio (trans n G a) (heatR a β) (vh G n a β) f X = qE G n a β X f := by
  have hG := heat_ground (a := a) (G := G) (n := n) hβ
  have hfh : BM fun Y => f Y * vh G n a β Y := hf.mul hG.bm
  have hinv' : ∀ (s : Thread G a n) Y, (fun Y => f Y * vh G n a β Y) (repaint a Y s) =
      (fun Y => f Y * vh G n a β Y) Y := fun s Y => by
    simp only [hinv s Y, vh, top_repaint hβ Y s]
  unfold ratio
  rw [hG.eigen X, lam_factor hβ X]
  unfold op
  rw [heat_factor' hβ X hfh hinv']
  have hM := (evenPart_pos (G := G) (n := n) (a := a) β X).ne'
  show _ = (∫ Y, kin a β X Y * wv G n a β Y * f Y ∂(trans n G a)) / nI G n a β X
  rw [mul_div_mul_left _ _ hM]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by simp only [wv]; ring)

/-! ### Two disjoint changes -/

/-- The joint configuration: links of `B` from `XB`, the rest from `XC`. -/
def joinAt (B : Finset (Tile a n)) (XB XC : Leaf G a n) : Leaf G a n :=
  fun p => if p ∈ B then XB p else XC p

/-- Per-link factorization of the kinetic kernel under two changes that do not overlap. -/
theorem kin_joint (β : ℝ) {B : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC : ∀ p, p ∈ B → XC p = X p) (Y : Leaf G a n) :
    kin a β (joinAt B XB XC) Y * kin a β X Y = kin a β XB Y * kin a β XC Y := by
  simp only [kin_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ B
  · simp [joinAt, hp, hC p hp, mul_comm]
  · simp [joinAt, hp, hB p hp, mul_comm]

variable (a) in
/-- `R_B = kin X_B / kin X`, a function of `Y` on the links where `X_B` differs from `X`. -/
def rat (β : ℝ) (X X' : Leaf G a n) (Y : Leaf G a n) : ℝ := kin a β X' Y / kin a β X Y

lemma rat_spec (β : ℝ) (X X' Y : Leaf G a n) : kin a β X' Y = kin a β X Y * rat a β X X' Y := by
  unfold rat; field_simp [(kin_pos (a := a) β X Y).ne']

lemma rat_pos (β : ℝ) (X X' Y : Leaf G a n) : 0 < rat a β X X' Y :=
  div_pos (kin_pos β X' Y) (kin_pos β X Y)

lemma rat_joint (β : ℝ) {B : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC : ∀ p, p ∈ B → XC p = X p) (Y : Leaf G a n) :
    kin a β (joinAt B XB XC) Y = kin a β X Y * (rat a β X XB Y * rat a β X XC Y) := by
  have hk := kin_joint (a := a) β hB hC Y
  have h0 := (kin_pos (a := a) β X Y).ne'
  unfold rat
  field_simp
  linarith [hk]

/-- `E_q R = I X' / I X > 0`. -/
lemma qE_rat (hβ : 0 ≤ β) (X X' : Leaf G a n) :
    qE G n a β X (rat a β X X') = nI G n a β X' / nI G n a β X := by
  have hI := (nI_pos (G := G) hβ X).ne'
  have h := Tilt.tilt_norm (μ := trans n G a) (w := wv G n a β) (fun Y => rat_spec β X X' Y) hI
  show _ = Tilt.norm (trans n G a) (kin a β) (wv G n a β) X' / _
  rw [h]
  field_simp

lemma qE_rat_pos (hβ : 0 ≤ β) (X X' : Leaf G a n) : 0 < qE G n a β X (rat a β X X') := by
  rw [qE_rat hβ]; exact div_pos (nI_pos hβ X') (nI_pos hβ X)

/-- The joint normalizer ratio is one plus the normalized `q`-covariance of `R_B` and `R_C`. -/
theorem norm_joint (hβ : 0 ≤ β) {B : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC : ∀ p, p ∈ B → XC p = X p) :
    nI G n a β (joinAt B XB XC) * nI G n a β X / (nI G n a β XB * nI G n a β XC) =
      1 + qC G n a β X (rat a β X XB) (rat a β X XC) /
        (qE G n a β X (rat a β X XB) * qE G n a β X (rat a β X XC)) :=
  Tilt.joint (fun Y => rat_spec β X XB Y) (fun Y => rat_spec β X XC Y) (rat_joint β hB hC)
    (nI_pos hβ X).ne' (qE_rat_pos hβ X XB).ne' (qE_rat_pos hβ X XC).ne'

/-! ### The spatial half-weight term -/

/-- Mixed plaquette term of one small face. -/
def faceMixed (B : Finset (Tile a n)) (X XB XC : Leaf G a n) (f : SmallFace a n) : ℝ :=
  G.price (smallLoop a (joinAt B XB XC) f) + G.price (smallLoop a X f) -
    G.price (smallLoop a XB f) - G.price (smallLoop a XC f)

/-- The mixed second difference of the spatial potential only sees faces touching both changes. -/
theorem potential_mixed {B C : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC' : ∀ p, p ∉ C → XC p = X p) :
    potential a (joinAt B XB XC) + potential a X - potential a XB - potential a XC =
      ∑ f ∈ Finset.univ.filter (fun f => touches a B f ∧ touches a C f), faceMixed B X XB XC f := by
  have hz : ∀ f, ¬ (touches a B f ∧ touches a C f) → faceMixed B X XB XC f = 0 := by
    intro f hf
    unfold faceMixed
    by_cases hb : touches a B f
    · have hc : ¬ touches a C f := fun hc => hf ⟨hb, hc⟩
      have e1 : smallLoop a (joinAt B XB XC) f = smallLoop a XB f := by
        refine smallLoop_agree (B := C) (fun p hpC => ?_) f hc
        unfold joinAt
        split_ifs with hp
        · rfl
        · rw [hC' p hpC, hB p hp]
      have e2 : smallLoop a XC f = smallLoop a X f :=
        smallLoop_agree (B := C) (fun p hp => hC' p hp) f hc
      rw [e1, e2]; ring
    · have e1 : smallLoop a (joinAt B XB XC) f = smallLoop a XC f :=
        smallLoop_agree (B := B) (fun p hp => by simp [joinAt, hp]) f hb
      have e2 : smallLoop a XB f = smallLoop a X f :=
        smallLoop_agree (B := B) (fun p hp => hB p hp) f hb
      rw [e1, e2]; ring
  have hsum : potential a (joinAt B XB XC) + potential a X - potential a XB - potential a XC =
      ∑ f, faceMixed B X XB XC f := by
    unfold potential faceMixed
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f => touches a B f ∧ touches a C f)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter _) fun f hf => hz f (Finset.mem_filter.mp hf).2]
  ring


/-- Half-weight mixed ratio: `M X_BC M X / (M X_B M X_C) = exp (-β/2 · Σ_{faces touching B and C} mixed)`. -/
theorem half_mixed (β : ℝ) {B C : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC' : ∀ p, p ∉ C → XC p = X p) :
    evenPart a β (joinAt B XB XC) * evenPart a β X / (evenPart a β XB * evenPart a β XC) =
      Real.exp (-β / 2 * ∑ f ∈ Finset.univ.filter (fun f => touches a B f ∧ touches a C f),
        faceMixed B X XB XC f) := by
  rw [← potential_mixed hB hC']
  unfold evenPart
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-- If no small face touches both changes, the half-weight term is exactly `1`. -/
theorem half_one (β : ℝ) {B C : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC' : ∀ p, p ∉ C → XC p = X p)
    (hno : ∀ f, ¬ (touches a B f ∧ touches a C f)) :
    evenPart a β (joinAt B XB XC) * evenPart a β X / (evenPart a β XB * evenPart a β XC) = 1 := by
  rw [half_mixed β hB hC']
  have : Finset.univ.filter (fun f => touches a B f ∧ touches a C f) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun f _ => hno f
  simp [this]

/-- Mixed ratio of the vacuum: half-weight term times `1 + Cov_q(R_B,R_C)/(E_q R_B E_q R_C)`. -/
theorem vacuum_mixed (hβ : 0 ≤ β) {B : Finset (Tile a n)} {X XB XC : Leaf G a n}
    (hB : ∀ p, p ∉ B → XB p = X p) (hC : ∀ p, p ∈ B → XC p = X p) :
    vh G n a β (joinAt B XB XC) * vh G n a β X / (vh G n a β XB * vh G n a β XC) =
      (evenPart a β (joinAt B XB XC) * evenPart a β X / (evenPart a β XB * evenPart a β XC)) *
        (1 + qC G n a β X (rat a β X XB) (rat a β X XC) /
          (qE G n a β X (rat a β X XB) * qE G n a β X (rat a β X XC))) := by
  rw [← norm_joint hβ hB hC, vh_eq hβ, vh_eq hβ X, vh_eq hβ XB, vh_eq hβ XC]
  have hl := (heat_ground (a := a) (G := G) (n := n) hβ).lam_pos.ne'
  have h1 := (nI_pos (G := G) hβ XB).ne'
  have h2 := (nI_pos (G := G) hβ XC).ne'
  have m1 := (evenPart_pos (G := G) (n := n) (a := a) β XB).ne'
  have m2 := (evenPart_pos (G := G) (n := n) (a := a) β XC).ne'
  field_simp

/-- Two copies that differ on `B`: the next-step expectations of a gauge-invariant observable
differ by `Cov_q(f, R_B) / E_q R_B`. -/
theorem copy_shift (hβ : 0 ≤ β) {f : Leaf G a n → ℝ} (hf : BM f)
    (hinv : ∀ (s : Thread G a n) Y, f (repaint a Y s) = f Y) (X X' : Leaf G a n) :
    ratio (trans n G a) (heatR a β) (vh G n a β) f X' -
        ratio (trans n G a) (heatR a β) (vh G n a β) f X =
      qC G n a β X f (rat a β X X') / qE G n a β X (rat a β X X') := by
  rw [step_eq hβ hf hinv, step_eq hβ hf hinv]
  exact Tilt.shift (fun Y => rat_spec β X X' Y) (nI_pos hβ X).ne' (qE_rat_pos hβ X X').ne' f

/-! ### Cross-interaction of the next-slice law -/

/-- Per-link factorization in the second slot. -/
theorem kin_joint_right (β : ℝ) {B : Finset (Tile a n)} {Y YB YC : Leaf G a n}
    (hB : ∀ p, p ∉ B → YB p = Y p) (hC : ∀ p, p ∈ B → YC p = Y p) (X : Leaf G a n) :
    kin a β X (joinAt B YB YC) * kin a β X Y = kin a β X YB * kin a β X YC := by
  simp only [kin_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ B
  · simp [joinAt, hp, hC p hp, mul_comm]
  · simp [joinAt, hp, hB p hp, mul_comm]

/-- The density `kin X Y · w Y` of `q_X`, as a function of the next slice `Y`, has cross-interaction
between disjoint changes `B`, `C` of `Y` equal to the squared half-weight term times the
next-step covariance term under `q_Y`. The kinetic factor contributes nothing. -/
theorem density_mixed (hβ : 0 ≤ β) (X : Leaf G a n) {B : Finset (Tile a n)} {Y YB YC : Leaf G a n}
    (hB : ∀ p, p ∉ B → YB p = Y p) (hC : ∀ p, p ∈ B → YC p = Y p) :
    kin a β X (joinAt B YB YC) * wv G n a β (joinAt B YB YC) * (kin a β X Y * wv G n a β Y) /
        (kin a β X YB * wv G n a β YB * (kin a β X YC * wv G n a β YC)) =
      (evenPart a β (joinAt B YB YC) * evenPart a β Y / (evenPart a β YB * evenPart a β YC)) ^ 2 *
        (1 + qC G n a β Y (rat a β Y YB) (rat a β Y YC) /
          (qE G n a β Y (rat a β Y YB) * qE G n a β Y (rat a β Y YC))) := by
  have hk := kin_joint_right (a := a) β hB hC X
  have hv := vacuum_mixed (G := G) hβ hB hC
  set Z := joinAt B YB YC
  have k1 := (kin_pos (a := a) β X YB).ne'
  have k2 := (kin_pos (a := a) β X YC).ne'
  have e1 := (evenPart_pos (G := G) (n := n) (a := a) β YB).ne'
  have e2 := (evenPart_pos (G := G) (n := n) (a := a) β YC).ne'
  have v1 := (vh_pos (G := G) (n := n) (a := a) hβ YB).ne'
  have v2 := (vh_pos (G := G) (n := n) (a := a) hβ YC).ne'
  unfold wv
  have : kin a β X Z * kin a β X Y / (kin a β X YB * kin a β X YC) = 1 := by
    rw [hk]; field_simp
  calc kin a β X Z * (evenPart a β Z * vh G n a β Z) * (kin a β X Y * (evenPart a β Y * vh G n a β Y)) /
        (kin a β X YB * (evenPart a β YB * vh G n a β YB) * (kin a β X YC * (evenPart a β YC * vh G n a β YC)))
      = (kin a β X Z * kin a β X Y / (kin a β X YB * kin a β X YC)) *
        (evenPart a β Z * evenPart a β Y / (evenPart a β YB * evenPart a β YC)) *
        (vh G n a β Z * vh G n a β Y / (vh G n a β YB * vh G n a β YC)) := by
        field_simp
    _ = _ := by
        rw [this, one_mul, vacuum_mixed hβ hB hC]
        ring

end

end Foundations.Substitutions.WilsonTick

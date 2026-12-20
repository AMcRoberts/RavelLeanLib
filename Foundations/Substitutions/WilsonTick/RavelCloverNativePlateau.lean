import Foundations.Substitutions.WilsonTick.RavelCloverNativeDifference

/-! # A common bound in every direction, including even and odd separations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


variable {l : ℕ+} {h : ℕ} {β : ℝ}
open CloverSplit

def transverse (d : Site l) (i : Axis) :=
  Function.update (permuteSite (Equiv.swap timeAxis i) d) timeAxis 0

theorem transverse_eq {d e : Site l} {i : Axis} (agree : ∀ j, j ≠ i → d j = e j) :
    transverse d i = transverse e i := by
  funext j
  by_cases a : j = timeAxis
  · simp [transverse,a]
  simp only [transverse,Function.update_of_ne a]
  let σ := Equiv.swap timeAxis i
  change d (σ.symm j) = e (σ.symm j)
  apply agree
  intro he
  have eq := congrArg σ he
  rw [Equiv.apply_symm_apply] at eq
  exact a (eq.trans (Equiv.swap_apply_right _ _))

theorem orient (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (hl : l.val = 2*h) (hh : 2 ≤ h) (d : Site l) (i : Axis) :
    let μ := wilsonLaw g l β haar
    cloverPair μ d 0 =
      cloverPair μ (transverse d i + tsite l (axisTicks d i)) 0 := by
  intro μ
  let σ := Equiv.swap timeAxis i
  let u := permuteSite σ d
  have a : u timeAxis = d i := by change d (σ.symm timeAxis) = _; simp [σ]
  have eq : cloverPair μ d 0 = cloverPair μ u 0 :=
    clover_pair_permute (β := β) haar σ d 0
  rw [eq]
  by_cases e : (d i).val ≤ l.val - (d i).val
  · have v : transverse d i + tsite l (axisTicks d i) = u := by
      funext j
      change (Function.update u timeAxis 0 + tsite l (axisTicks d i)) j = u j
      by_cases hj : j = timeAxis
      · subst j; simp [axisTicks,min_eq_left e,tsite,a]
      · simp [tsite,hj]
    rw [v]
  have v : transverse d i + tsite l (axisTicks d i) = turnSite timeAxis u := by
    funext j
    change (Function.update u timeAxis 0 + tsite l (axisTicks d i)) j = _
    by_cases hj : j = timeAxis
    · subst j
      simp [tsite,axisTicks,min_eq_right (le_of_not_ge e),turnSite,a,
        Nat.cast_sub (d i).val_lt.le]
    · simp [tsite,hj,turnSite]
  rw [v]
  have zero : turnSite timeAxis (0 : Site l) = 0 := by
    simp [turnSite]
  have z := turn_integral (β := β) hl hh haar timeAxis
    (fun U => (cloverEnergy u U - sliceMean μ) * (cloverEnergy 0 U - sliceMean μ))
  simp only [clover_turn hl hh,zero] at z
  exact z.symm

def budget (g : GaugeGroup) (slope : ℝ) (N p k M : ℕ) :=
  let A := read g slope N p
  A (2*k+1) * (2 * (A (2*k+1) - A (2*M+1)))

theorem axis_change (hs : 0 ≤ slope) {N p k M : ℕ} (hk : 1 ≤ k)
    (fit : 2*M+5 ≤ (p+1)*(N+2)) (i : Axis)
    (x y : Site (ravelLattice g slope N p)) (agree : ∀ j, j ≠ i → x j = y j)
    (hx : 2*k+1 ≤ axisTicks x i ∧ axisTicks x i ≤ k+M+1)
    (hy : 2*k+1 ≤ axisTicks y i ∧ axisTicks y i ≤ k+M+1) :
    (pair g slope N p x 0 - pair g slope N p y 0)^2 ≤ budget g slope N p k M := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let l := ravelLattice g slope N p
  let μ := wilsonLaw g l (W.beta N p) W.haar
  have hl := ravel_lattice_even (g := g) slope N p
  let a := axisTicks x i - k - 1
  let b := axisTicks y i - k - 1
  have h := transverse_difference W.haar hl (by omega) (ravel_beta_nonneg (g := g) hs N p)
    (transverse x i) (by unfold transverse; exact Function.update_self ..) (i := a) (j := b) hk
    (by unfold a; omega) (by unfold a; omega) (by unfold b; omega) (by unfold b; omega) fit
  dsimp only at h
  rw [show k+a+1=axisTicks x i by unfold a; omega,
      show k+b+1=axisTicks y i by unfold b; omega] at h
  have ex := orient (β := W.beta N p) W.haar hl (by omega) x i
  have ey := orient (β := W.beta N p) W.haar hl (by omega) y i
  dsimp only at ex ey
  rw [← ex,transverse_eq agree,← ey] at h
  let Z := scale g slope N p
  change (Z^2*cloverPair μ x 0 - Z^2*cloverPair μ y 0)^2 ≤
    Z^2*cloverF μ (2*k+1) * (2*(Z^2*cloverF μ (2*k+1) - Z^2*cloverF μ (2*M+1)))
  rw [← mul_sub, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (Z^2))).trans_eq (by unfold μ l W; ring)


def box (k M : ℕ) (x : Site l) := ∀ i, 2*k+1 ≤ axisTicks x i ∧ axisTicks x i ≤ k+M+1

theorem box_change (hs : 0 ≤ slope) {N p k M : ℕ} (hk : 1 ≤ k)
    (fit : 2*M+5 ≤ (p+1)*(N+2)) (x y : Site (ravelLattice g slope N p))
    (hx : box k M x) (hy : box k M y) :
    |pair g slope N p x 0 - pair g slope N p y 0| ≤
      4 * Real.sqrt (budget g slope N p k M) := by
  let B := Real.sqrt (budget g slope N p k M)
  let f := fun z => pair g slope N p z 0
  have step (S : Finset Axis) : ∀ z, box k M z → (∀ i, i ∉ S → z i = y i) →
      |f z - f y| ≤ (S.card:ℝ) * B := by
    induction S using Finset.induction_on with
    | empty =>
      intro z hz eq
      have e : z = y := funext fun i => eq i (by simp)
      simp [e]
    | @insert i S hi ih =>
      intro z hz agree
      let w := Function.update z i (y i)
      have hw : box k M w := by
        intro j
        by_cases e : j = i
        · subst j
          have e : w i = y i := Function.update_self ..
          simpa only [axisTicks,e] using hy i
        · have a : w j = z j := Function.update_of_ne e _ _
          simpa only [axisTicks,a] using hz j
      have cont := ih w hw (by
        intro j hj
        by_cases e : j = i
        · subst j; exact Function.update_self ..
        · exact (Function.update_of_ne e _ _).trans (agree j (by simp [e,hj])))
      have mv : |f z - f w| ≤ B := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (axis_change hs hk fit i z w
          (fun j e => (Function.update_of_ne e _ _).symm) (hz i) (hw i))
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (abs_sub_le (f z) (f w) (f y)).trans ((add_le_add mv cont).trans_eq (by ring))
  simpa only [Finset.card_univ,show Fintype.card Axis = 4 by decide,Nat.cast_ofNat] using
    step Finset.univ x hx (by simp)
end
end Foundations.Substitutions.WilsonTick.CloverNative

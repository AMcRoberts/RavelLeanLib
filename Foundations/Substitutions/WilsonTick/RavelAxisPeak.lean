import Foundations.Substitutions.WilsonTick.RavelBalanceZero
import Foundations.Substitutions.WilsonTick.RavelTraceAxes

/-! # Where a large four-axis cost must be realized -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section

def axisTicks {l : ℕ+} (d : Site l) (i : Axis) :=
  min (d i).val (l.val-(d i).val)

def stripWidth (N n : ℕ) := min 1 ((n:ℝ) / ((N:ℝ)+2))

theorem width_bounds (N n : ℕ) : 0 ≤ stripWidth N n ∧ stripWidth N n ≤ 1 :=
  ⟨le_min one_pos.le (by positivity),min_le_left _ _⟩

variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ}

theorem axis_at_pair (x : Fin 2 → Site (ravelLattice g slope N p)) (i : Axis) :
    let z := pairPlace (criticalFamily g slope) N p x
    min 1 (min (axisGap z i) |2*((p:ℝ)+1)-axisGap z i|) =
      stripWidth N (axisTicks (x 1-x 0) i) := by
  intro z
  let a := x 0 i
  let b := x 1 i
  let D := (N:ℝ)+2
  let l := ravelLattice g slope N p
  have dp : 0 < D := by unfold D; positivity
  have len : (l.val:ℝ) = 2*((p:ℝ)+1)*D := by
    rw [show l.val = _ from ravel_lattice_even slope N p]
    unfold D
    push_cast
    ring
  have dist : axisGap z i =
      D⁻¹ * |(b.valMinAbs:ℝ)-a.valMinAbs| := by
    change |(((N+2:ℕ):ℝ))⁻¹ * (b.valMinAbs:ℝ) - (((N+2:ℕ):ℝ))⁻¹ * (a.valMinAbs:ℝ)| = _
    rw [← mul_sub,abs_mul]
    simp only [Nat.cast_add,Nat.cast_ofNat,abs_of_pos (by positivity : 0 < ((N:ℝ)+2)⁻¹)]
    rfl
  have sz : 2*((p:ℝ)+1) = D⁻¹ * (l.val:ℝ) := by rw [len]; field_simp
  have bd : axisGap z i ≤ 2*((p:ℝ)+1) := by
    rw [dist,sz]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr dp).le
    have u := ZMod.valMinAbs_mem_Ioc a
    have v := ZMod.valMinAbs_mem_Ioc b
    simp only [mem_Ioc] at u v
    have e : |b.valMinAbs-a.valMinAbs| ≤ ((ravelLattice g slope N p).val:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast e
  rw [abs_of_nonneg (sub_nonneg.mpr bd),dist,sz,← mul_sub,
    ← mul_min_of_nonneg _ _ (inv_pos.mpr dp).le,periodic_gap]
  exact congrArg (min (1:ℝ)) (div_eq_inv_mul _ _).symm

theorem boxPair_split (x : Fin 2 → Site (ravelLattice g slope N p)) :
    ‖boxPair g slope (traceNormalization g slope) N p x‖ =
    ∑ i : Axis, stripWidth N (axisTicks (x 1-x 0) i)^8 *
      |traceDisplacement g slope (traceNormalization g slope) N p (x 1-x 0)| := by
  rw [boxPair_norm,boxWeight,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [axis_at_pair]

theorem axis_peak {b : ℝ} (large : max 1 (4*b) < boxCost g slope N) :
    ∃ p : ℕ, ∃ d : Site (ravelLattice g slope N p), ∃ i : Axis,
      b < stripWidth N (axisTicks d i)^8 *
        |traceDisplacement g slope (traceNormalization g slope) N p d| := by
  obtain ⟨_,mem,h⟩ := exists_lt_of_lt_csSup (s := boxLevels g slope N)
    ⟨1,.inl rfl⟩ large
  rcases mem with rfl | ⟨p,x,rfl⟩
  · exact False.elim ((not_lt_of_ge (le_max_left _ _)) h)
  rw [boxPair_split] at h
  refine ⟨p,x 1-x 0,?_⟩
  by_contra! all
  have bnd := Finset.sum_le_sum (s := Finset.univ) fun i _ => all i
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 4 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] at bnd
  exact (not_lt_of_ge (bnd.trans (le_max_right _ _))) h

theorem time_axis_cap (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ B > 0, ∀ᶠ N in atTop, ∀ p : ℕ, ∀ d : Site (ravelLattice g slope N p),
      stripWidth N (axisTicks d timeAxis)^8 *
        |traceDisplacement g slope (traceNormalization g slope) N p d| ≤ B := by
  obtain ⟨K,kp,c⟩ := critical_placement_bound hg hs
  let a := traceRadius/2
  have ap : 0 < a := half_pos radius_pos
  refine ⟨K/a^8,by positivity,?_⟩
  filter_upwards [c] with N h p d
  let w := stripWidth N (axisTicks d timeAxis)
  have e : 0 ≤ w := (width_bounds _ _).1
  have v : a*w ≤ traceRadius :=
    (mul_le_of_le_one_right ap.le (width_bounds _ _).2).trans (half_le_self radius_pos.le)
  have u : a*w ≤ (tickDistance d:ℝ)/(2*((N:ℝ)+2)) := by
    have s : a ≤ 1/2 := by unfold a; linarith [radius_lt]
    apply (mul_le_mul s (min_le_right _ _) e (by norm_num)).trans_eq
    change 1/2 * ((tickDistance d:ℝ)/((N:ℝ)+2)) = _
    field_simp
  rw [le_div_iff₀ (by positivity),mul_comm _ (a^8),← mul_assoc,← mul_pow]
  exact h _ d _ (mul_nonneg ap.le e) v u

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.time_axis_cap

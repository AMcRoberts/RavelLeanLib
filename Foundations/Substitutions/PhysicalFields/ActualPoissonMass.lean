import Foundations.Substitutions.PhysicalFields.PoissonUnitAverage
import Foundations.Substitutions.PhysicalFields.ActualCauchyUniformBound
import Foundations.Substitutions.PhysicalFields.PhysicalCauchyContinuity

/-! Uniform pointwise and unit-time averaged Poisson masses of the
ACTUAL full endpoint set. The average gains a height power. Original
positive lengths alone supply all constants; no source density oracle. -/
namespace ActualPoissonMass
open Foundations.Substitutions.Geometry ActualCauchySummability ActualSubstitutionCauchyRefinement
open ActualCauchyUniformBound PhysicalCauchyContinuity BoundedPrimitiveCauchy PoissonUnitAverage
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A] {ell : A → ℝ}

def mass (P : LabelledIntervalPartition A ell) (x y : ℝ) : ℝ :=
  ∑' n : ℤ, poisson (P.endpointAt (anchor P) n) y x

theorem mass_terms_summable (P : LabelledIntervalPartition A ell) (x y : ℝ) (hy : y ≠ 0) :
    Summable (fun n : ℤ => poisson (P.endpointAt (anchor P) n) y x) := by
  have h := indexed_norm_summable_of_ne_zero P (anchor P) (fun _ => (1:ℂ)) x y hy
  simpa only [norm_mul,norm_one,one_mul,kernel_norm_eq_poisson] using h

theorem mass_nonneg (P : LabelledIntervalPartition A ell) (x y : ℝ) : 0 ≤ mass P x y :=
  tsum_nonneg (fun _ => by unfold poisson; positivity)

theorem mass_eq_index (P : LabelledIntervalPartition A ell) (q : P.Tile) (x y : ℝ) :
    mass P x y=∑' n : ℤ, poisson (P.endpointAt q n) y x := by
  calc
    _ = ∑' t : P.Tile, poisson t.val.1 y x := (indexTileEquiv P (anchor P)).tsum_eq _
    _ = _ := ((indexTileEquiv P q).tsum_eq (fun t : P.Tile => poisson t.val.1 y x)).symm

theorem height_one_mass_bound (P : LabelledIntervalPartition A ell) (m L : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L) (hmin : ∀ a, m ≤ ell a) (hmax : ∀ a, ell a ≤ L) (x : ℝ) :
    mass P x 1 ≤ ((m^2+2*L^2+2)/m^2)*(∑' n : ℤ, (1+(n:ℝ)^2)⁻¹) := by
  obtain ⟨q,hq,hl,hu⟩ := P.cover x
  let t : P.Tile := ⟨q,hq⟩
  have hnear : |q.1-x| ≤ L := by rw [abs_of_nonpos (by linarith)]; linarith [hmax q.2]
  have hterms (n : ℤ) : poisson (P.endpointAt t n) 1 x ≤
      ((m^2+2*L^2+2)/m^2)*(1+(n:ℝ)^2)⁻¹ := by
    have hd := endpoint_distance_lower P t m hmin n
    have hz : P.endpointAt t 0=q.1 := by simp [LabelledIntervalPartition.endpointAt,LabelledIntervalPartition.tileAt,t]
    rw [hz] at hd
    have ht : |P.endpointAt t n-q.1| ≤ |P.endpointAt t n-x|+|q.1-x| := by
      convert abs_sub (P.endpointAt t n-x) (q.1-x) using 1 <;> congr 1 <;> ring
    have hs : m*|(n:ℝ)| ≤ |P.endpointAt t n-x|+L := by linarith
    have hp := poisson_uniform_majorant m L 1 (P.endpointAt t n-x) (n:ℝ) hm one_ne_zero hL hs
    have he : (x-P.endpointAt t n)^2=(P.endpointAt t n-x)^2 := by ring
    simpa only [poisson,he,one_pow,mul_one] using hp
  rw [mass_eq_index P t]
  have hs : Summable (fun n : ℤ => poisson (P.endpointAt t n) 1 x) := by
    have h := indexed_norm_summable_of_ne_zero P t (fun _ => (1:ℂ)) x 1 one_ne_zero
    simpa only [norm_mul,norm_one,one_mul,kernel_norm_eq_poisson] using h
  have hb := summable_int_poisson.mul_left ((m^2+2*L^2+2)/m^2)
  have h := hs.tsum_le_tsum hterms hb
  simpa only [tsum_mul_left] using h

/-- A single finite constant controls height-one mass for ALL actual
partitions and ALL real horizontal positions. -/
theorem exists_uniform_one_mass (ell : A → ℝ) (hell : ∀ a, 0 < ell a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : LabelledIntervalPartition A ell, ∀ x : ℝ, mass P x 1 ≤ B := by
  obtain ⟨m,hm,hmin⟩ := SelfReplicatingTiling.exists_pos_le_of_finite
    (Set.univ : Set A) Set.finite_univ ell (fun a _ => hell a)
  let L : ℝ := ∑ a, ell a
  have hL : 0 ≤ L := Finset.sum_nonneg (fun a _ => (hell a).le)
  have hmax (a : A) : ell a ≤ L := Finset.single_le_sum (fun a _ => (hell a).le) (Finset.mem_univ a)
  let B := ((m^2+2*L^2+2)/m^2)*(∑' n : ℤ, (1+(n:ℝ)^2)⁻¹)
  exact ⟨|B|,abs_nonneg _,fun P x =>
    (height_one_mass_bound P m L hm hL (fun a => hmin a (Set.mem_univ a)) hmax x).trans (le_abs_self B)⟩

theorem poisson_small_height (r x y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    poisson r y x ≤ (1/y^2)*poisson r 1 x := by
  have hd : 0 < y^2*((x-r)^2+1) := by positivity
  have hle : y^2*((x-r)^2+1) ≤ (x-r)^2+y^2 := by
    have hs : y^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (x-r))]
  calc
    _ = 1/((x-r)^2+y^2) := by simp only [poisson,one_div]
    _ ≤ 1/(y^2*((x-r)^2+1)) := one_div_le_one_div_of_le hd hle
    _ = _ := by unfold poisson; simp only [one_pow,one_div,mul_inv]

theorem mass_small_height_bound (P : LabelledIntervalPartition A ell) (B : ℝ)
    (hB : ∀ x : ℝ, mass P x 1 ≤ B) (x y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    mass P x y ≤ B/y^2 := by
  have hm := (mass_terms_summable P x 1 one_ne_zero).mul_left (1/y^2)
  have h := (mass_terms_summable P x y (ne_of_gt hy)).tsum_le_tsum
    (fun n => poisson_small_height (P.endpointAt (anchor P) n) x y hy hy1) hm
  rw [tsum_mul_left] at h
  change mass P x y ≤ (1/y^2)*mass P x 1 at h
  calc
    _ ≤ (1/y^2)*mass P x 1 := h
    _ ≤ (1/y^2)*B := mul_le_mul_of_nonneg_left (hB x) (by positivity)
    _ = _ := by ring

theorem indicator_curvature_le_mass (P : LabelledIntervalPartition A ell) (a : A) (x y : ℝ) (hy : y ≠ 0) :
    ‖curvature P (labelIndicator a) x y‖ ≤ mass P x y := by
  have hw (b : A) : ‖labelIndicator a b‖ ≤ 1 := by by_cases h : a=b <;> simp [labelIndicator,h]
  apply tsum_of_norm_bounded (mass_terms_summable P x y hy).hasSum
  intro n
  rw [norm_mul,kernel_norm_eq_poisson]
  exact mul_le_of_le_one_left (by unfold poisson; positivity) (hw _)

/-- One full endpoint mass is time-integrable; the summability of its
integrated norms is proved by the universal weighted single-endpoint bound. -/
theorem mass_average_bound (P : LabelledIntervalPartition A ell) (B : ℝ)
    (hB : mass P 0 1 ≤ B) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    average (fun t => mass P t y) ≤ ((2+3*Real.pi)/y)*B := by
  let r := fun n : ℤ => P.endpointAt (anchor P) n
  have hm : Summable (fun n : ℤ => ((2+3*Real.pi)/y)*(1+(r n)^2)⁻¹) := by
    have h := mass_terms_summable P 0 1 one_ne_zero
    change Summable (fun n : ℤ => poisson (r n) 1 0) at h
    have he (n : ℤ) : poisson (r n) 1 0=(1+(r n)^2)⁻¹ := by simp [poisson,r,add_comm]
    simpa only [he] using h.mul_left ((2+3*Real.pi)/y)
  have hn (n : ℤ) : (∫ t, ‖poisson (r n) y t‖ ∂unitTime)=average (poisson (r n) y) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t => Real.norm_of_nonneg (by unfold poisson; positivity))
  have hi (n : ℤ) : Integrable (poisson (r n) y) unitTime := average_poisson_integrable _ _ (ne_of_gt hy)
  have hsum : Summable (fun n : ℤ => ∫ t, ‖poisson (r n) y t‖ ∂unitTime) := by
    apply Summable.of_norm_bounded hm
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _)),hn]
    exact average_poisson_weighted_bound _ _ hy hy1
  have he := integral_tsum_of_summable_integral_norm hi hsum
  have hs : Summable (fun n : ℤ => average (poisson (r n) y)) := by simpa only [hn] using hsum
  have hle := hs.tsum_le_tsum (fun n => average_poisson_weighted_bound (r n) y hy hy1) hm
  rw [tsum_mul_left] at hle
  have hp : (∑' n : ℤ, (1+(r n)^2)⁻¹)=mass P 0 1 := by simp [mass,poisson,r,add_comm]
  rw [hp] at hle
  have hEq : average (fun t => mass P t y)=∑' n : ℤ, average (poisson (r n) y) := he.symm
  rw [hEq]
  exact hle.trans (mul_le_mul_of_nonneg_left hB (by positivity))

theorem poisson_horizontal_continuous (r y : ℝ) (hy : y ≠ 0) : Continuous (poisson r y) := by
  unfold poisson
  apply Continuous.inv₀ (by fun_prop)
  intro t
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (t-r)) (sq_pos_of_ne_zero hy))

theorem mass_horizontal_measurable (P : LabelledIntervalPartition A ell) (y : ℝ) (hy : y ≠ 0) :
    Measurable (fun x => mass P x y) := by
  exact Measurable.tsum (fun n : ℤ => (poisson_horizontal_continuous (P.endpointAt (anchor P) n) y hy).measurable)

theorem mass_unit_integrable (P : LabelledIntervalPartition A ell) (B : ℝ)
    (hB : ∀ x : ℝ, mass P x 1 ≤ B) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    Integrable (fun t => mass P t y) unitTime := by
  apply (integrable_const (B/y^2)).mono' (mass_horizontal_measurable P y (ne_of_gt hy)).aestronglyMeasurable
  exact ae_of_all _ (fun t => by
    rw [Real.norm_of_nonneg (mass_nonneg P t y)]
    exact mass_small_height_bound P B hB t y hy hy1)

#print axioms mass_terms_summable
#print axioms mass_nonneg
#print axioms mass_eq_index
#print axioms height_one_mass_bound
#print axioms exists_uniform_one_mass
#print axioms poisson_small_height
#print axioms mass_small_height_bound
#print axioms indicator_curvature_le_mass
#print axioms mass_average_bound
#print axioms mass_horizontal_measurable
#print axioms mass_unit_integrable
end
end ActualPoissonMass

import Mathlib
import Foundations.Substitutions.PhysicalFields.CompactOriginalPhysicalSource
import Foundations.Substitutions.PhysicalFields.ActualCauchyUniformBound

/-! The full actual labelled Cauchy fields are continuous on the
CONSTRUCTED original physical quotient. A locally uniform summable
majorant retains both infinite tails; field continuity is not a premise. -/
namespace PhysicalCauchyContinuity
open Foundations.WordSubstitution Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open OriginalPhysicalPartition CompactOriginalPhysicalSource
open ActualCauchySummability ActualSubstitutionCauchyRefinement ActualCauchyUniformBound
open Filter Topology
open scoped Topology BigOperators
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {sigma : A → List A} {ell : A → ℝ}

def configurationCurvature (weight : A → ℂ) (a y : ℝ) (C : Configuration sigma ell) : ℂ :=
  ∑' n : ℤ, weight (C.label n)*kernel a y (C.endpoint n)

def configurationIndexTileEquiv (hell : ∀ a, 0 < ell a) (C : Configuration sigma ell) :
    ℤ ≃ (partition hell C).Tile := Equiv.ofBijective
  (fun i => (⟨(C.endpoint i,C.label i),⟨i,rfl⟩⟩ : (partition hell C).Tile)) (by
    constructor
    · intro i j h
      exact C.increasing.injective (congrArg (fun t : (partition hell C).Tile => t.val.1) h)
    · intro t
      obtain ⟨i,hi⟩ := t.property
      exact ⟨i,Subtype.ext hi⟩)

theorem configurationCurvature_eq_actual (hell : ∀ a, 0 < ell a)
    (weight : A → ℂ) (a y : ℝ) (C : Configuration sigma ell) :
    configurationCurvature weight a y C=curvature (partition hell C) weight a y := by
  calc
    _ = tileCurvature (partition hell C) weight a y :=
      (configurationIndexTileEquiv hell C).tsum_eq
        (fun t => weight t.val.2*kernel a y t.val.1)
    _ = _ := tileCurvature_eq_canonical _ _ _ _

theorem configuration_growth (C : Configuration sigma ell) (m : ℝ)
    (hmin : ∀ a, m ≤ ell a) (i : ℤ) (n : ℕ) :
    C.endpoint i+(n:ℝ)*m ≤ C.endpoint (i+(n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := C.length_eq (i+(n:ℤ))
    have hm := hmin (C.label (i+(n:ℤ)))
    rw [show i+((n+1:ℕ):ℤ)=(i+(n:ℤ))+1 by omega]
    push_cast
    linarith

theorem configuration_spacing (C : Configuration sigma ell) (m : ℝ)
    (hmin : ∀ a, m ≤ ell a) (n : ℤ) : m*|(n:ℝ)| ≤ |C.endpoint n-C.endpoint 0| := by
  have hmono := C.increasing.monotone
  by_cases hn : 0 ≤ n
  · have hi : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn
    have hr : (n.toNat:ℝ)=(n:ℝ) := by exact_mod_cast hi
    have hg := configuration_growth C m hmin 0 n.toNat
    rw [zero_add,hi,hr] at hg
    rw [abs_of_nonneg (by exact_mod_cast hn),abs_of_nonneg (sub_nonneg.mpr (hmono hn))]
    linarith
  · have hn' : n ≤ 0 := (not_le.mp hn).le
    have hi : ((-n).toNat:ℤ)= -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn')
    have hr : ((-n).toNat:ℝ)= -(n:ℝ) := by exact_mod_cast hi
    have hg := configuration_growth C m hmin n (-n).toNat
    rw [hi,add_neg_cancel,hr] at hg
    rw [abs_of_nonpos (by exact_mod_cast hn'),abs_of_nonpos (sub_nonpos.mpr (hmono hn'))]
    linarith

theorem configuration_label_continuous (n : ℤ) :
    Continuous (fun C : Configuration sigma ell => C.label n) := by
  have hc : Continuous (fun C : Configuration sigma ell => (C.label,C.endpoint)) := continuous_induced_dom
  exact (continuous_apply n).comp (continuous_fst.comp hc)

theorem configuration_endpoint_continuous (n : ℤ) :
    Continuous (fun C : Configuration sigma ell => C.endpoint n) := by
  have hc : Continuous (fun C : Configuration sigma ell => (C.label,C.endpoint)) := continuous_induced_dom
  exact (continuous_apply n).comp (continuous_snd.comp hc)

theorem kernel_endpoint_continuous (a y : ℝ) (hy : y ≠ 0) : Continuous (fun x : ℝ => kernel a y x) := by
  have hz (x : ℝ) : (a:ℂ)+(y:ℂ)*Complex.I-(x:ℂ) ≠ 0 := by
    intro h
    apply hy
    have hi := congrArg Complex.im h
    simpa using hi
  unfold kernel
  apply Continuous.inv₀
  · fun_prop
  · intro x
    exact pow_ne_zero 2 (hz x)

theorem configuration_term_continuous (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) (n : ℤ) :
    Continuous (fun C : Configuration sigma ell => weight (C.label n)*kernel a y (C.endpoint n)) :=
  ((continuous_of_discreteTopology : Continuous weight).comp (configuration_label_continuous n)).mul
    ((kernel_endpoint_continuous a y hy).comp (configuration_endpoint_continuous n))

/-- Local bounded-origin regions give one summable majorant for ALL
actual configurations in the region and ALL integer endpoint indices. -/
theorem configuration_kernel_majorant (C : Configuration sigma ell) (m R a y : ℝ)
    (hm : 0 < m) (hmin : ∀ b, m ≤ ell b) (hR : 0 ≤ R) (hy : y ≠ 0)
    (horigin : |C.endpoint 0-a| ≤ R) (n : ℤ) :
    ‖kernel a y (C.endpoint n)‖ ≤
      ((m^2+2*R^2+2*y^2)/(m^2*y^2))*(1+(n:ℝ)^2)⁻¹ := by
  have hsep : m*|(n:ℝ)| ≤ |C.endpoint n-a|+R := by
    have hg := configuration_spacing C m hmin n
    have ht : |C.endpoint n-C.endpoint 0| ≤ |C.endpoint n-a|+|C.endpoint 0-a| := by
      convert abs_sub (C.endpoint n-a) (C.endpoint 0-a) using 1 <;> congr 1 <;> ring
    linarith
  rw [kernel_norm]
  exact poisson_uniform_majorant m R y (C.endpoint n-a) (n:ℝ) hm hy hR hsep

theorem configurationCurvature_continuous (hell : ∀ a, 0 < ell a)
    (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    Continuous (configurationCurvature (sigma := sigma) (ell := ell) weight a y) := by
  classical
  obtain ⟨m,hm,hmin⟩ := SelfReplicatingTiling.exists_pos_le_of_finite
    (Set.univ : Set A) Set.finite_univ ell (fun b _ => hell b)
  have hm' (b : A) : m ≤ ell b := hmin b (Set.mem_univ b)
  let W : ℝ := ∑ b : A, ‖weight b‖
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hw (b : A) : ‖weight b‖ ≤ W :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  apply continuous_iff_continuousAt.mpr
  intro C₀
  let R : ℝ := |C₀.endpoint 0-a|+1
  let S : Set (Configuration sigma ell) := {C | |C.endpoint 0-a| ≤ R}
  let B : ℝ := (m^2+2*R^2+2*y^2)/(m^2*y^2)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs := summable_int_poisson.mul_left (W*B)
  have hbound (n : ℤ) (C : Configuration sigma ell) (hC : C ∈ S) :
      ‖weight (C.label n)*kernel a y (C.endpoint n)‖ ≤ (W*B)*(1+(n:ℝ)^2)⁻¹ := by
    rw [norm_mul]
    calc
      _ ≤ W*‖kernel a y (C.endpoint n)‖ := mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
      _ ≤ W*(B*(1+(n:ℝ)^2)⁻¹) := mul_le_mul_of_nonneg_left
        (configuration_kernel_majorant C m R a y hm hm' hR hy hC n) hW
      _ = _ := by ring
  have hcont : ContinuousOn (configurationCurvature weight a y) S :=
    continuousOn_tsum (fun n => (configuration_term_continuous weight a y hy n).continuousOn) hs hbound
  have ho : Continuous (fun C : Configuration sigma ell => |C.endpoint 0-a|) :=
    ((configuration_endpoint_continuous 0).sub continuous_const).abs
  have hlt : |C₀.endpoint 0-a| < R := by dsimp [R]; linarith
  have hev := (ho.tendsto C₀).eventually (eventually_lt_nhds hlt)
  have hnhds : S ∈ 𝓝 C₀ := hev.mono (fun _ h => h.le)
  exact hcont.continuousAt hnhds

/-- Continuity descends to the ACTUAL original physical quotient by its
proved physical field identity. No Hausdorff property is assumed. -/
theorem actual_physical_curvature_continuous (sigma : A → List A) (ell : A → ℝ)
    (hell : ∀ a, 0 < ell a) (weight : A → ℂ) (a y : ℝ) (hy : y ≠ 0) :
    Continuous (fun T : PhysicalTiling sigma ell =>
      curvature (physicalPartition sigma ell hell T) weight a y) := by
  have hq : IsQuotientMap (@Quotient.mk (Configuration sigma ell) (physicalSetoid sigma ell)) :=
    isQuotientMap_quotient_mk'
  apply hq.continuous_iff.mpr
  change Continuous (fun C : Configuration sigma ell => curvature (partition hell C) weight a y)
  convert! configurationCurvature_continuous (sigma := sigma) hell weight a y hy using 1
  funext C
  exact (configurationCurvature_eq_actual hell weight a y C).symm

#print axioms configurationIndexTileEquiv
#print axioms configurationCurvature_eq_actual
#print axioms configuration_growth
#print axioms configuration_spacing
#print axioms kernel_endpoint_continuous
#print axioms configuration_term_continuous
#print axioms configuration_kernel_majorant
#print axioms configurationCurvature_continuous
#print axioms actual_physical_curvature_continuous
end
end PhysicalCauchyContinuity

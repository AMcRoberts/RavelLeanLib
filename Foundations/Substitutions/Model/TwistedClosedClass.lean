import Foundations.Substitutions.Model.TwistedEscape

/-! A genuine closed class with character-coboundary phases obstructs the
global twisted boundary. The class includes every positive-weight child;
no coincidence exit may be discarded to obtain the hypotheses. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]

theorem flat_closed_class_forbids_twisted_surjective (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (S : Finset Node) (nonempty : S.Nonempty)
    (closed : ∀ s∈S, (∑ e, K.weight s a e)=1 ∧
      ∀ e, 0 < K.weight s a e → K.target s a e∈S)
    (potential : Node → ℂ) (nonzero : ∀ s∈S, potential s≠0)
    (flat : ∀ s∈S, ∀ e, 0 < K.weight s a e →
      phase s a e*potential (K.target s a e)=potential s) :
    ¬ Function.Surjective ((1 : Module.End ℂ (Node → ℂ))-twistedLinearTransfer K phase a) := by
  classical
  intro surjective
  obtain ⟨f,equation⟩ := surjective potential
  let realField := fun s => (f s/potential s).re
  have poisson (s : Node) (member : s∈S) :
      realField s-∑ e, K.weight s a e*realField (K.target s a e)=1 := by
    have term (e : Edge) :
        ((K.weight s a e:ℂ)*phase s a e*f (K.target s a e))/potential s=
          (K.weight s a e:ℂ)*(f (K.target s a e)/potential (K.target s a e)) := by
      by_cases positive : 0 < K.weight s a e
      · have targetNonzero := nonzero _ ((closed s member).2 e positive)
        have ratio : phase s a e/potential s=1/potential (K.target s a e) := by
          apply (div_eq_div_iff (nonzero s member) targetNonzero).mpr
          simpa only [one_mul] using flat s member e positive
        calc
          _ = (K.weight s a e:ℂ)*f (K.target s a e)*(phase s a e/potential s) := by ring
          _ = (K.weight s a e:ℂ)*f (K.target s a e)*(1/potential (K.target s a e)) := by rw [ratio]
          _ = _ := by ring
      · have zero : K.weight s a e=0 := le_antisymm (le_of_not_gt positive) (K.nonneg s a e)
        simp [zero]
    have pointEquation := congrFun equation s
    change f s-twistedTransfer K phase a f s=potential s at pointEquation
    have scaled := congrArg (fun z : ℂ => z/potential s) pointEquation
    rw [sub_div,twistedTransfer,Finset.sum_div] at scaled
    simp_rw [term] at scaled
    rw [div_self (nonzero s member)] at scaled
    have realEquation := congrArg Complex.re scaled
    simpa only [realField,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re] using realEquation
  obtain ⟨s,member,minimum⟩ := Finset.exists_min_image S realField nonempty
  have each (e : Edge) : K.weight s a e*realField s ≤
      K.weight s a e*realField (K.target s a e) := by
    by_cases positive : 0 < K.weight s a e
    · exact mul_le_mul_of_nonneg_left
        (minimum _ ((closed s member).2 e positive)) (K.nonneg s a e)
    · have zero : K.weight s a e=0 := le_antisymm (le_of_not_gt positive) (K.nonneg s a e)
      simp [zero]
  have total := Finset.sum_le_sum (fun e (_ : e∈Finset.univ) => each e)
  rw [← Finset.sum_mul,(closed s member).1,one_mul] at total
  linarith [poisson s member]

/-- Finite-dimensionality converts the obstruction into an actual nonzero
twisted fixed vector, without a choice of values on transient states. -/
theorem flat_closed_class_has_twisted_zero (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (S : Finset Node) (nonempty : S.Nonempty)
    (closed : ∀ s∈S, (∑ e, K.weight s a e)=1 ∧
      ∀ e, 0 < K.weight s a e → K.target s a e∈S)
    (potential : Node → ℂ) (nonzero : ∀ s∈S, potential s≠0)
    (flat : ∀ s∈S, ∀ e, 0 < K.weight s a e →
      phase s a e*potential (K.target s a e)=potential s) :
    ∃ f : Node → ℂ, f≠0 ∧ twistedTransfer K phase a f=f := by
  classical
  let boundary : Module.End ℂ (Node → ℂ) := 1-twistedLinearTransfer K phase a
  have notSurjective : ¬ Function.Surjective boundary :=
    flat_closed_class_forbids_twisted_surjective K phase a S nonempty closed potential nonzero flat
  have notInjective : ¬ Function.Injective boundary :=
    fun injective => notSurjective ((LinearMap.injective_iff_surjective).mp injective)
  simp only [Function.Injective,not_forall] at notInjective
  obtain ⟨f,g,fail⟩ := notInjective
  obtain ⟨equal, different⟩ := fail
  refine ⟨f-g,sub_ne_zero.mpr different,?_⟩
  have zero : boundary (f-g)=0 := by rw [map_sub,equal,sub_self]
  have hzero : (f-g)-twistedTransfer K phase a (f-g)=0 := zero
  exact (sub_eq_zero.mp hzero).symm

theorem complex_unit_disk_rigid (z : ℂ) (bound : ‖z‖ ≤ 1) (realPart : z.re=1) : z=1 := by
  have square := Complex.sq_norm_sub_sq_re z
  have imaginary : z.im=0 := by
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linear_combination -square + mul_le_mul bound bound (norm_nonneg z) zero_le_one - (z.re + 1) * realPart) (sq_nonneg _))
  exact Complex.ext (by simpa using realPart) (by simpa using imaginary)

/-- Equality at the extreme point 1 of the complex unit disk forces every
positive-weight summand to be 1, and forbids missing row mass. -/
theorem substochastic_unit_average_rigid (weight : Edge → ℝ) (value : Edge → ℂ)
    (nonnegative : ∀ e, 0 ≤ weight e) (row : ∑ e, weight e ≤ 1)
    (bound : ∀ e, ‖value e‖ ≤ 1)
    (average : ∑ e, (weight e:ℂ)*value e=1) :
    (∑ e, weight e)=1 ∧ ∀ e, 0 < weight e → value e=1 := by
  have realAverage := congrArg Complex.re average
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.one_re] at realAverage
  have deficitNonnegative (e : Edge) : 0 ≤ weight e*(1-(value e).re) :=
    mul_nonneg (nonnegative e) (sub_nonneg.mpr ((Complex.re_le_norm _).trans (bound e)))
  have total : (∑ e, weight e*(1-(value e).re))=(∑ e, weight e)-1 := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,realAverage]
  have rowEqual : (∑ e, weight e)=1 := by
    have totalNonnegative := Finset.sum_nonneg (fun e (_ : e∈Finset.univ) => deficitNonnegative e)
    rw [total] at totalNonnegative
    linarith
  have deficitsZero : ∑ e, weight e*(1-(value e).re)=0 := by rw [total,rowEqual,sub_self]
  have eachZero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e (_ : e∈Finset.univ) => deficitNonnegative e)).mp deficitsZero
  refine ⟨rowEqual,?_⟩
  intro e positive
  have realOne : (value e).re=1 := by
    have term := eachZero e (Finset.mem_univ e)
    have one := (mul_eq_zero.mp term).resolve_left (ne_of_gt positive)
    linarith
  exact complex_unit_disk_rigid _ (bound e) realOne

/-- A nonzero twisted fixed vector supplies its own phase potential on a
nonempty FULL closed class: the set where its modulus is maximal. -/
theorem twisted_zero_has_flat_closed_class (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (f : Node → ℂ) (nonzero : f≠0) (fixed : twistedTransfer K phase a f=f) :
    ∃ S : Finset Node, S.Nonempty ∧
      (∀ s∈S, (∑ e, K.weight s a e)=1 ∧
        ∀ e, 0 < K.weight s a e → K.target s a e∈S) ∧
      (∀ s∈S, f s≠0) ∧
      ∀ s∈S, ∀ e, 0 < K.weight s a e →
        phase s a e*f (K.target s a e)=f s := by
  classical
  obtain ⟨largestNode,_,largest⟩ := Finset.exists_max_image Finset.univ (fun s => ‖f s‖)
    Finset.univ_nonempty
  have largestNonzero : f largestNode≠0 := by
    intro zero
    apply nonzero
    funext s
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [zero,norm_zero] using largest s (Finset.mem_univ s))
      (norm_nonneg _)
  let S := Finset.univ.filter (fun s => ‖f s‖=‖f largestNode‖)
  have maximal (s : Node) (member : s∈S) : ‖f s‖=‖f largestNode‖ :=
    (Finset.mem_filter.mp member).2
  have nonvanishing (s : Node) (member : s∈S) : f s≠0 := by
    apply norm_pos_iff.mp
    rw [maximal s member]
    exact norm_pos_iff.mpr largestNonzero
  have localRigidity (s : Node) (member : s∈S) :
      (∑ e, K.weight s a e)=1 ∧
      ∀ e, 0 < K.weight s a e → phase s a e*f (K.target s a e)=f s := by
    let value := fun e => phase s a e*f (K.target s a e)/f s
    have bound (e : Edge) : ‖value e‖ ≤ 1 := by
      rw [show value e=phase s a e*f (K.target s a e)/f s from rfl,norm_div]
      apply (div_le_one (norm_pos_iff.mpr (nonvanishing s member))).mpr
      rw [norm_mul]
      calc
        _ ≤ 1*‖f (K.target s a e)‖ := mul_le_mul_of_nonneg_right (phaseBound s e) (norm_nonneg _)
        _ ≤ ‖f s‖ := by
          rw [one_mul,maximal s member]
          exact largest _ (Finset.mem_univ _)
    have average : ∑ e, (K.weight s a e:ℂ)*value e=1 := by
      calc
        _ = (∑ e, (K.weight s a e:ℂ)*phase s a e*f (K.target s a e))/f s := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro e _
          dsimp [value]
          ring
        _ = 1 := by
          have point := congrFun fixed s
          change (∑ e, (K.weight s a e:ℂ)*phase s a e*f (K.target s a e))=f s at point
          rw [point,div_self (nonvanishing s member)]
    have rigid := substochastic_unit_average_rigid (K.weight s a) value
      (K.nonneg s a) (K.row_le s a) bound average
    exact ⟨rigid.1,fun e positive => (div_eq_one_iff_eq (nonvanishing s member)).mp (rigid.2 e positive)⟩
  refine ⟨S,⟨largestNode,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,?_,nonvanishing,?_⟩
  · intro s member
    refine ⟨(localRigidity s member).1,?_⟩
    intro e positive
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have alignment := (localRigidity s member).2 e positive
    have lower : ‖f s‖ ≤ ‖f (K.target s a e)‖ := by
      calc
        _ = ‖phase s a e*f (K.target s a e)‖ := congrArg norm alignment.symm
        _ = ‖phase s a e‖*‖f (K.target s a e)‖ := norm_mul _ _
        _ ≤ 1*‖f (K.target s a e)‖ := mul_le_mul_of_nonneg_right (phaseBound s e) (norm_nonneg _)
        _ = _ := one_mul _
    exact le_antisymm (largest _ (Finset.mem_univ _)) ((maximal s member).symm.le.trans lower)
  · intro s member
    exact (localRigidity s member).2

def HasFlatClosedClass (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act) : Prop :=
  ∃ S : Finset Node, S.Nonempty ∧
    (∀ s∈S, (∑ e, K.weight s a e)=1 ∧
      ∀ e, 0 < K.weight s a e → K.target s a e∈S) ∧
    ∃ potential : Node → ℂ, (∀ s∈S, potential s≠0) ∧
      ∀ s∈S, ∀ e, 0 < K.weight s a e →
        phase s a e*potential (K.target s a e)=potential s

/-- Exact closed-class/coboundary zero-mode criterion for any finite
indexed substochastic carrier and any norm-bounded complex phases. -/
theorem twisted_zero_iff_flat_closed_class (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1) :
    (∃ f : Node → ℂ, f≠0 ∧ twistedTransfer K phase a f=f) ↔
      HasFlatClosedClass K phase a := by
  constructor
  · rintro ⟨f,nonzero,fixed⟩
    obtain ⟨S,nonempty,closed,nonvanishing,flat⟩ :=
      twisted_zero_has_flat_closed_class K phase a phaseBound f nonzero fixed
    exact ⟨S,nonempty,closed,f,nonvanishing,flat⟩
  · rintro ⟨S,nonempty,closed,potential,nonzero,flat⟩
    exact flat_closed_class_has_twisted_zero K phase a S nonempty closed potential nonzero flat

def indexedPathEnd (K : Kernel Node Act Edge) (a : Act) : Node → List Edge → Node
  | s,[] => s
  | s,e::rest => indexedPathEnd K a (K.target s a e) rest

def indexedPhaseProduct (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act) : Node → List Edge → ℂ
  | _,[] => 1
  | s,e::rest => phase s a e*indexedPhaseProduct K phase a (K.target s a e) rest

def PositiveIndexedPath (K : Kernel Node Act Edge) (a : Act) : Node → List Edge → Prop
  | _,[] => True
  | s,e::rest => 0 < K.weight s a e ∧ PositiveIndexedPath K a (K.target s a e) rest

theorem flat_indexed_path_transport (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act) (S : Finset Node)
    (closed : ∀ s∈S, ∀ e, 0 < K.weight s a e → K.target s a e∈S)
    (potential : Node → ℂ)
    (flat : ∀ s∈S, ∀ e, 0 < K.weight s a e →
      phase s a e*potential (K.target s a e)=potential s)
    (path : List Edge) (s : Node) (member : s∈S)
    (positive : PositiveIndexedPath K a s path) :
    indexedPhaseProduct K phase a s path*potential (indexedPathEnd K a s path)=potential s := by
  induction path generalizing s with
  | nil => simp [indexedPhaseProduct,indexedPathEnd]
  | cons e rest inductionHypothesis =>
      rcases positive with ⟨positive,later⟩
      simp only [indexedPhaseProduct,indexedPathEnd,mul_assoc]
      rw [inductionHypothesis _ (closed s member e positive) later,flat s member e positive]

theorem flat_indexed_cycle_holonomy (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act) (S : Finset Node)
    (closed : ∀ s∈S, ∀ e, 0 < K.weight s a e → K.target s a e∈S)
    (potential : Node → ℂ) (nonzero : ∀ s∈S, potential s≠0)
    (flat : ∀ s∈S, ∀ e, 0 < K.weight s a e →
      phase s a e*potential (K.target s a e)=potential s)
    (path : List Edge) (s : Node) (member : s∈S)
    (positive : PositiveIndexedPath K a s path) (cycle : indexedPathEnd K a s path=s) :
    indexedPhaseProduct K phase a s path=1 := by
  have transport := flat_indexed_path_transport K phase a S closed potential flat path s member positive
  rw [cycle] at transport
  exact (mul_right_cancel₀ (nonzero s member)) (by simpa only [one_mul] using transport)

end Foundations.Substitutions.Model

import Foundations.Substitutions.WilsonTick.RavelEqualTime

/-! # Exact symmetry of the finite smeared trace in the two time coordinates -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ContDiff
noncomputable section

theorem swap_support (t : WilsonFamily.SeparatedTest 2) :
    tsupport (fun x => t (swapClock x)) ⊆ swapClock ⁻¹' tsupport t := by
  apply closure_minimal _ ((isClosed_tsupport t).preimage swapClock_smooth.continuous)
  exact fun _ h => subset_tsupport _ h

theorem swap_injective (x : Points 2) (h : Function.Injective (swapClock x).ofLp) :
    Function.Injective x.ofLp := by
  intro i j e
  apply h
  apply WithLp.ofLp_injective
  funext d
  change (if d = timeAxis then x (Equiv.swap 0 1 i) d else x i d) =
    if d = timeAxis then x (Equiv.swap 0 1 j) d else x j d
  have a : x i d = x j d := congrArg (fun z : Spacetime => z d) e
  split
  · fin_cases i <;> fin_cases j <;> simp at a ⊢ <;> first | exact a | exact a.symm
  · exact a

def swapTest (t : WilsonFamily.SeparatedTest 2) : WilsonFamily.SeparatedTest 2 where
  toFun x := t (swapClock x)
  contDiff' := t.contDiff.comp swapClock_smooth
  hasCompactSupport' := by
    apply HasCompactSupport.intro (t.hasCompactSupport.isCompact.image swapClock_smooth.continuous)
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx ⟨swapClock x,h,swapClock_twice x⟩
  tsupport_subset' := fun x hx => swap_injective x (t.tsupport_subset (swap_support t hx))

theorem swap_suitable {g : GaugeGroup} (C : WilsonFamily g) {t : WilsonFamily.SeparatedTest 2}
    {p : ℕ} (h : C.suitable p t) : C.suitable p (t + swapTest t) := by
  intro x hx i d
  have e : x ∈ tsupport (fun x => t x + t (swapClock x)) := hx
  rcases tsupport_add t (fun x => t (swapClock x)) e with a|a
  · exact h a _ _
  have u := h (swap_support t a)
  by_cases hd : d = timeAxis
  · simpa [swapClock,hd] using u (Equiv.swap 0 1 i) d
  · simpa [swapClock,hd] using u i d

theorem clock_even_smear (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest 2) :
    let C := criticalFamily g slope
    C.smear N p traceLabels (t + swapTest t) = 2 * C.smear N p traceLabels t := by
  intro C
  let A := Fin 2 → Site (C.period p * C.denominator N)
  let e : A ≃ A := ⟨exchangeTimes,exchangeTimes,exchangeTimes_twice,exchangeTimes_twice⟩
  let f := fun x : A => t (pairPlace C N p x) * C.finiteMoment N p traceLabels x
  have eq (x : A) : (t + swapTest t) (pairPlace C N p x) * C.finiteMoment N p traceLabels x =
      f x + f (e x) := by
    change (t (pairPlace C N p x) + t (swapClock (pairPlace C N p x))) * _ =
      f x + f (exchangeTimes x)
    unfold f
    rw [add_mul,← pairPlace_swap]
    have a : C.finiteMoment N p traceLabels (exchangeTimes x) =
        C.finiteMoment N p traceLabels x := trace_pair_exchange g slope N p x
    rw [a]
  change (C.mesh N : ℂ) ^ (4*2) *
    (∑ x : A, (t + swapTest t) (pairPlace C N p x) * C.finiteMoment N p traceLabels x) =
    2 * ((C.mesh N : ℂ) ^ (4*2) * ∑ x : A, f x)
  simp_rw [eq,Finset.sum_add_distrib,Equiv.sum_comp e f]
  ring

theorem even_test_factor (t : WilsonFamily.SeparatedTest 2) (h : ZeroEvenData t) :
    HasClockFactor (t + swapTest t) := by
  obtain ⟨u,cu,e⟩ := even_factor t.contDiff h
  exact clock_factor_eighth u cu e

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_even_smear
#print axioms Foundations.Substitutions.WilsonTick.even_test_factor

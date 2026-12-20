import Foundations.Substitutions.WilsonTick.RavelPairAverage

/-! # The unresolved part of the critical pair depends only on four even jets

The datum consists of functions on the equal-time plane. We compare the
original, unweighted finite smears and take the two limits in order.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ContDiff
noncomputable section

abbrev ClockPlane := {x : Points 2 // signedClock x = 0}
abbrev ClockData := Fin 4 → ClockPlane → ℂ

def evenData (t : WilsonFamily.SeparatedTest 2) : ClockData :=
  fun j x => normalD t timeNormal (2*j.val) x.val

theorem normalD_sub (s t : WilsonFamily.SeparatedTest 2) (k : ℕ) :
    normalD (s-t : WilsonFamily.SeparatedTest 2) timeNormal k =
      normalD s timeNormal k - normalD t timeNormal k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [Pi.sub_apply,normalD,normalD,normalD,ih]
    dsimp only
    rw [fderiv_sub
      ((normalD_smooth timeNormal s.contDiff k).differentiable (by simp) x)
      ((normalD_smooth timeNormal t.contDiff k).differentiable (by simp) x)]
    rfl

theorem evenData_eq {s t : WilsonFamily.SeparatedTest 2} (h : evenData s = evenData t) :
    ZeroEvenData (s-t : WilsonFamily.SeparatedTest 2) := by
  intro x hx k hk
  rw [normalD_sub,Pi.sub_apply,sub_eq_zero]
  exact congrFun (congrFun h ⟨k,hk⟩) ⟨x,hx⟩

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {G : Points 2 → ℂ}

def pairedDensity (G : Points 2 → ℂ) (t : WilsonFamily.SeparatedTest 2) (x : Points 2) :=
  (t x + t (swapClock x)) * G x / 2

theorem TimePairConverges.zero_even (L : TimePairConverges g slope m hm o G)
    (t : WilsonFamily.SeparatedTest 2) (van : ZeroEvenData t) :
    let C := refineWilsonMesh (criticalFamily g slope) m hm
    Integrable (pairedDensity G t) volume ∧
    ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun n => C.smear n p traceLabels t) atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (o j)) atTop (𝓝 (∫ x, pairedDensity G t x)) := by
  intro C
  obtain ⟨hi,_,r,mesh,vol⟩ := L.2 _ (even_test_factor t van)
  refine ⟨hi.div_const _,fun p => r p / 2,?_,?_⟩
  · intro p hp
    refine ((mesh p (swap_suitable C hp)).div_const 2).congr fun i => ?_
    change (criticalFamily g slope).smear (m i) p traceLabels (t + swapTest t) / 2 = _
    rw [clock_even_smear,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    rfl
  · unfold pairedDensity
    rw [integral_div]
    exact vol.div_const _

theorem TimePairConverges.equal_data (L : TimePairConverges g slope m hm o G)
    (s t : WilsonFamily.SeparatedTest 2) (h : evenData s = evenData t) :
    let C := refineWilsonMesh (criticalFamily g slope) m hm
    Integrable (pairedDensity G (s-t)) volume ∧
    ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p s → C.suitable p t →
        Tendsto (fun n => C.smear n p traceLabels s - C.smear n p traceLabels t)
          atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (o j)) atTop (𝓝 (∫ x, pairedDensity G (s-t) x)) := by
  intro C
  obtain ⟨i,r,mesh,vol⟩ := L.zero_even (s-t) (evenData_eq h)
  refine ⟨i,r,fun p a b => ?_,vol⟩
  have ok : C.suitable p (s-t) := by
    intro x hx
    have e : x ∈ tsupport (fun x => s x - t x) := hx
    rcases tsupport_sub s t e with d|d
    · exact a d
    · exact b d
  exact (mesh p ok).congr fun n => by
    change C.smear n p traceLabels (s-t) = _
    simp [WilsonFamily.smear,sub_mul,Finset.sum_sub_distrib,mul_sub]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.TimePairConverges.equal_data

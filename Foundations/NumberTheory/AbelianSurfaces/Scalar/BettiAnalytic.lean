/- Ravel Project, various models
Analytic sections in complex frame coordinates. The condition is local
on the open symmetric domain. It does not impose extension at cusps. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSource

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open NumberField Topology Filter
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {F : Type} [Field F] [NumberField F]

/-- Trivialize the similitude line before testing complex analyticity. -/
def analyticReadings (F : Type) [Field F] [NumberField F] :
    Submodule ℂ (FrameOrbit F → ℂ) where
  carrier := {f | ∀ x : FrameOrbit F, ∃ g : (InfinitePlace F → Frame) → ℂ,
    AnalyticAt ℂ g x.val.1 ∧ ∀ᶠ P in 𝓝 x.val.1, ∀ y : FrameOrbit F,
      y.val.1 = P → f y = y.val.2^3 * g P}
  zero_mem' := by
    intro x
    exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun P y _ => by simp⟩
  add_mem' := by
    intro f h hf hh x
    obtain ⟨g,ag,eg⟩ := hf x
    obtain ⟨l,al,el⟩ := hh x
    refine ⟨fun P => g P + l P,ag.add al,?_⟩
    filter_upwards [eg,el] with P a b
    intro y ey
    rw [Pi.add_apply,a y ey,b y ey,mul_add]
  smul_mem' := by
    intro c f hf x
    obtain ⟨g,ag,eg⟩ := hf x
    refine ⟨fun P => c*g P,analyticAt_const.mul ag,?_⟩
    filter_upwards [eg] with P a
    intro y ey
    rw [Pi.smul_apply,smul_eq_mul,a y ey,mul_left_comm]

variable (K : Subgroup (FinitePart F))
def analyticSections : Submodule ℂ (sections K) where
  carrier := {f | ∀ b, (fun x => f.val x b) ∈ analyticReadings F}
  zero_mem' := fun _ => (analyticReadings F).zero_mem
  add_mem' := fun {_ _} hf hg b => (analyticReadings F).add_mem (hf b) (hg b)
  smul_mem' := fun c _ h b => (analyticReadings F).smul_mem c (h b)

theorem hecke_analytic (t : FinitePart F) [Fintype (Sheets K t)]
    (f : sections K) (hf : f ∈ analyticSections K) :
    sectionHecke K t f ∈ analyticSections K := by
  intro b
  let v (i : Sheets K t) (x : FrameOrbit F) := summand K t (f.val x) (f.property.2.1 x) b i
  have hv (i) : v i ∈ analyticReadings F := by
    induction i using QuotientGroup.induction_on with
    | _ k => exact hf (b*k.val*t)
  have eq : (fun x => (sectionHecke K t f).val x b) = ∑ i, v i := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [eq]
  exact (analyticReadings F).sum_mem fun i _ => hv i

def analyticHecke (t : FinitePart F) [Fintype (Sheets K t)] :
    Module.End ℂ (analyticSections K) :=
  (sectionHecke K t).restrict (hecke_analytic K t)

/-- A complex analytic deformation of the archimedean frames gives a
holomorphic function of the parameter after removing the multiplier. -/
theorem analytic_family (f : analyticSections K) (b : FinitePart F)
    (a : ℂ → Arch F) (z : ℂ)
    (path : AnalyticAt ℂ (fun w => movingFrame (a w)) z) :
    AnalyticAt ℂ (fun w => adelic K f.val (a w,b) / normMultiplier F (a w)^3) z := by
  obtain ⟨g,hg,eq⟩ := f.property b (point (a z))
  have nonzero (x : Arch F) : normMultiplier F x ≠ 0 := by
    exact (Group.isUnit x).map (normMultiplier F) |>.ne_zero
  have ag : AnalyticAt ℂ (g ∘ fun w => movingFrame (a w)) z := AnalyticAt.comp (f := fun w => movingFrame (a w)) hg path
  apply ag.congr
  have ev : ∀ᶠ w in 𝓝 z, ∀ y : FrameOrbit F, y.val.1 = movingFrame (a w) →
      f.val.val y b = y.val.2^3 * g (movingFrame (a w)) :=
    path.continuousAt.eventually eq
  filter_upwards [ev] with w hw
  change g (movingFrame (a w)) = f.val.val (point (a w)) b / normMultiplier F (a w)^3
  rw [hw (point (a w)) rfl]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 3 (nonzero (a w)))).symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

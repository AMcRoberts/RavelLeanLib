import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSharedReadings

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime

attribute [local instance] routeFinite

namespace Shared

/-- Schedule an arbitrary family of translated rows, with every word
label in the finite blocks present at each successive test site. -/
def requests (ys : ℕ → G) (q : ℕ → Rows) (j : ℕ) : Window n S :=
  ⟨{frameIndex (ys j)},blocks n S j,{q j}⟩

omit [NeZero n] in
theorem requested (ys : ℕ → G) (q : ℕ → Rows) (j : ℕ) :
    ys j ∈ frameOrbit (requests ys q j).frames :=
  index_mem (Finset.mem_singleton_self _)

theorem joint (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (c : ℕ → Sites n) (base : G → ℂ), ∀ ρ : Reader,
      let f := ρ.field fun m => stage w (c m)
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ y, f (ratAdele n γ * y) = f y) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
      (∀ x : List Addr, ∀ ts : List Rows, traceAt f ts (endAtPath x) = rawWord ts base (endAtPath x)) ∧
      (∀ T : Finset P, ¬ CommonOutside S T f) ∧
      (∀ q : Rows, q.j = n → ∀ y, equation f α q y) ∧
      (∀ g ∈ orbitAt w S 1, ∀ q : Rows, equation f α q g) ∧
      (∀ U : Finset A, ContinuousOn f (frameOrbit U) ∧
        ∃ z ∈ insert 1 (frameOrbit U), ∀ y ∈ insert 1 (frameOrbit U), ‖f y‖ ≤ ‖f z‖) ∧
      ∀ W : ℕ → Window n S,
        CompleteSurvival.{0,0} (L:=fun m => ↥(level w W c ρ hw m)) (restrict w W c ρ hw) ∧
        ∃! b : Tower w W c ρ hw,
          (∀ m, (b.val m).val ∈ family c ∧ IsCuspForm (stage w (b.val m).val).val ∧
            (stage w (b.val m).val).val 1 = 1) ∧
          (∀ m k, m ≤ k → proj w W c (m+1) (b.val k).val = (b.val m).val) ∧
          (∀ m i, i ≤ m+1 → ∀ y ∈ frameOrbit (W i).frames,
            (stage w (b.val m).val).val y = f y ∧
            (∀ ts ∈ (W i).words, ∀ a : Route ts,
              (stage w (b.val m).val).val (y * walk ts a) = f (y * walk ts a)) ∧
            ∀ q ∈ (W i).rows,
              (residual w q (q.expected α) (b.val m).val).val y = rowValue α f q y ∧
              (equation (stage w (b.val m).val).val α q y ↔ equation f α q y)) ∧
          (∀ m i j, i ≤ m+1 → j ≤ m+1 →
            ∀ y ∈ frameOrbit (W i).frames, ∀ z ∈ frameOrbit (W j).frames,
            ∀ ts ∈ (W i).words, ts ∈ (W j).words →
              signed w ts y z (b.val m).val = traceAt f ts y - traceAt f ts z) := by
  obtain ⟨α,c,base,_,_,run⟩ := exact_frames w hw hn
  refine ⟨α,c,base,fun ρ => ?_⟩
  intro f
  obtain ⟨path,root,_,one,cus,left,good,top,at1,diff,frames⟩ := run ρ
  refine ⟨one,cus,left,good,root,path,diff,top,fun y hy => (at1 y hy).2,
    fun U => ⟨(frames U).1,(frames U).2.1⟩,fun W => ?_⟩
  obtain ⟨sys,⟨b⟩⟩ := survives w W c ρ hw
  refine ⟨sys,b,⟨fun m => ⟨member w W c ρ hw b m,cusp_stage w W c ρ hw b m one⟩,
    fun _ _ le => compatible w W c ρ hw b le,?_,?_⟩,?_⟩
  · intro m i hi y hy
    exact ⟨atRoot w W c ρ hw b m i hi y hy,
      fun ts ht => atRoute w W c ρ hw b m i hi y hy ts (Finset.mem_union_left _ ht),
      fun r hr => ⟨atRow w W c ρ hw b α m i hi y hy r hr,
        atEquation w W c ρ hw b α m i hi y hy r hr⟩⟩
  · intro m i j hi hj y hy z hz ts a d
    exact atContrast w W c ρ hw b m i j hi hj y z hy hz ts a d
  intro a _
  apply Subtype.ext
  funext m
  exact Subtype.ext ((canonical w W c ρ hw a m).trans (canonical w W c ρ hw b m).symm)

#print axioms joint
end Shared
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

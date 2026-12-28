import research.CausalCylinderWordFields

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words
open YangMills Filter Topology
open scoped Classical InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
  (Motion slide slide_add coordinates testMove test_mul test_one test_formula)
noncomputable section


variable {L : FieldLabels} {H : HilbertSpace}
  {T : TranslationAction H} {A : Labels L}

namespace Orbit
variable (O : Orbit T A)

theorem extension (U V : Module.End ℂ O.domain) (eq : ∀ w, U (O.node w) = V (O.node w)) :
    U = V := by
  apply LinearMap.ext
  intro x
  rw [← O.expand x]
  simp only [map_sum,map_smul,eq]

theorem stable (g : Motion) :
    Set.MapsTo (O.state g) (O.domain : Set H.carrier) (O.domain : Set H.carrier) := by
  intro y hy
  obtain ⟨f,rfl⟩ := (show y ∈ LinearMap.range O.sum from hy)
  simp only [sum,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,O.on_word]
  exact O.domain.sum_mem fun w _ => O.domain.smul_mem _ (O.node _).property

def carry (g : Motion) : Module.End ℂ O.domain := (O.state g).toLinearMap.restrict (O.stable g)

theorem carry_node (g : Motion) (w : Word L) :
    O.carry g (O.node w) = O.node (changeWord A g w) := Subtype.ext (O.on_word g w)

def Exchange : Prop :=
  ∀ a b f k, FieldSystem.SpacelikeSeparated f k → ∀ w u,
    ⟪O.vector ((a,f)::(b,k)::w),O.vector u⟫_ℂ =
      ⟪O.vector ((b,k)::(a,f)::w),O.vector u⟫_ℂ

end Orbit
namespace Readings
variable {O : Orbit T A} (M : Readings O)

def theory := Frequency.theory T O.action O.compatible M.system M.adj

include M in
theorem carry_field (g : Motion) (a : L.carrier) (f : TestFunction) :
    (O.carry g).comp (O.act a f) =
      (O.act (A.op g a) (testMove g f)).comp (O.carry g) := by
  apply O.extension
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,M.letter,O.carry_node,O.carry_node,M.letter]
  rfl

theorem covariance : M.theory.W2 where
  labelIdentity := A.one
  labelComposition := A.mul
  domainInvariant := O.stable
  vacuumInvariant g := O.on_word g []
  fieldCovariance g a f x :=
    congrArg Subtype.val (DFunLike.congr_fun (M.carry_field g a f) x)

theorem locality (swap : O.Exchange) : M.theory.W3 where
  locality := by
    intro a b f k sep x
    have eq : (O.act a f).comp (O.act b k) = (O.act b k).comp (O.act a f) := by
      apply O.extension
      intro w
      rw [LinearMap.comp_apply,LinearMap.comp_apply,M.letter,M.letter,M.letter,M.letter]
      exact Subtype.ext (O.separate _ _ (swap a b f k sep w))
    exact DFunLike.congr_fun eq x

theorem word_axioms (unit : ‖O.vector []‖ = 1) (swap : O.Exchange)
    (zero : (Frequency.joint T).projection (YangMills.time ⁻¹' Set.Iio 0) = 0)
    (fixed : ∀ x, (∀ p, T.operator p x = x) → ∃ c : ℂ, c • O.vector [] = x) :
    M.theory.Axioms :=
  ⟨Frequency.w0 T O.action O.compatible M.system M.adj zero fixed,
    ⟨M.domain_axioms unit,M.adjoint⟩,M.covariance,M.locality swap⟩

open Connected

theorem connected {R : TranslationAction H} {U : Orbit (dynamics R) A} (N : Readings U)
    (vac : U.vector [] = unitWord R) (swap : U.Exchange)
    (zero : (Frequency.joint (dynamics R)).projection (YangMills.time ⁻¹' Set.Iio 0) = 0) :
    N.theory.Axioms := by
  apply N.word_axioms (vac ▸ unit_norm R) swap zero
  rw [vac]
  exact Connected.unique R

end Readings

open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {Z : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) Z) W S row base rows}
  (B : Action (grid g slope) Z K) (Q : Translation B)


local notation "R" => translations (native B Q)
theorem native_axioms (hs : 0 < slope) {A' : Labels L} {O : Orbit (dynamics R) A'}
    (N : Readings O) (vac : O.vector [] = unitWord R) (swap : O.Exchange) :
    N.theory.Axioms :=
  Readings.connected N vac swap (Frequency.no_negative B Q hs)

#print axioms Readings.covariance
#print axioms Readings.locality
#print axioms native_axioms

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words


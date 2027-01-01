import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicIndividualChart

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

def frameIndex (g : G) := ratArch n (intFactor (finite n g)) * arch n g

omit [NeZero n] in
theorem index_mem {U : Finset A} {g : G} (h : frameIndex g ∈ U) : g ∈ frameOrbit U := by
  let γ := intFactor (finite n g)
  let k : K := ⟨ratFinite n γ * finite n g,intFactor_spec (finite n g)⟩
  refine ⟨frameIndex g,h,1,zero_lt_one,k,γ⁻¹,?_⟩
  rw [map_one,mul_one,map_inv,eq_inv_mul_iff_mul_eq]
  apply joint
  · rw [map_mul,arch_ratAdele,frame_arch]
    rfl
  rw [map_mul,finite_ratAdele,frame_finite]

/-- A finite set of real frames determined by the actual individual
endpoints of a word. Repeated primes impose no restriction. -/
def framesFor (g : G) (rs : List Rows) : Finset A :=
  (sites g rs).image frameIndex

/-- The whole directed family uses one reader and one profile. Agreement
holds for each endpoint as soon as its frame enters the cut. -/
theorem history (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (F : A → K → ℂ)
      (ψ : Finset A → spherical n S),
      let f := glAdelicExtend F
      f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ k : G, levelFour w (finite n k) →
        ∀ t : ℝˣ, 0 < t.val → arch n k = GeneralLinearGroup.scalar (Fin n) t →
        equation f α r (ratAdele n γ * k)) ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ U, IsCuspForm (ψ U).val.val ∧ (ψ U).val.val 1 = 1 ∧
        (∀ g ∈ frameOrbit U, (ψ U).val.val g = f g)) ∧
      (∀ g : G, ∀ x : List Addr, ∀ U, frameIndex (g * endAtPath x) ∈ U →
        (ψ U).val.val (g * endAtPath x) = f (g * endAtPath x)) ∧
      (∀ g : G, ∀ rs : List Rows, ∀ U, framesFor g rs ⊆ U →
        (∀ y ∈ sites g rs, (ψ U).val.val y = f y) ∧
        (word rs (ψ U).val).val g = rawWord rs f g) ∧
      (∀ rs : List Rows, ∀ U, framesFor 1 rs ⊆ U →
        (word rs (ψ U).val).val 1 = profile α rs) := by
  obtain ⟨α,F,c,ρ,one,_,cusp,left,good,fc,top,all,_,level,_,cover⟩ :=
    unified (n:=n) w hw
  let f := glAdelicExtend F
  have realization (U : Finset A) : ∃ φ : spherical n S, IsCuspForm φ.val.val ∧
      φ.val.val 1 = 1 ∧ ∀ g ∈ frameOrbit U, φ.val.val g = f g := by
    obtain ⟨φ,h,norm,_,matchAt,_⟩ := cover U {1}
    refine ⟨φ,h,norm,fun g hg => ?_⟩
    simpa only [mul_one] using matchAt 1 (Finset.mem_singleton_self _) g hg
  choose ψ spec using realization
  have atSite (y : G) (U : Finset A) (hy : frameIndex y ∈ U) :
      (ψ U).val.val y = f y := (spec U).2.2 y (index_mem hy)
  have exactWord (g : G) (rs : List Rows) (U : Finset A) (hu : framesFor g rs ⊆ U) :
      (∀ y ∈ sites g rs, (ψ U).val.val y = f y) ∧
      (word rs (ψ U).val).val g = rawWord rs f g := by
    have each (y) (hy : y ∈ sites g rs) : (ψ U).val.val y = f y :=
      atSite y U (hu (Finset.mem_image_of_mem _ hy))
    exact ⟨each,sites_agree _ _ _ _ each⟩
  exact ⟨α,F,ψ,one,cusp,left,good,fc,top,level,all,spec,
    fun g x => atSite (g * endAtPath x),exactWord,
    fun rs U hu => (exactWord 1 rs U hu).2.trans (all rs)⟩

#print axioms history
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

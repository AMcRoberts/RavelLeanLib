import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteHistory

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

/-- A nonzero root reading in a continuous cusp section forces
different readings at two actual child sheets of the same path. -/
theorem distinct_children (hn : 1 < n) (φ : spherical n S)
    (central : φ ∈ centralSpace n S) (rs : List Rows)
    (nz : (word rs φ.val).val 1 ≠ 0) :
    ∃ (r : Rows) (x : List Addr) (s t : r.Sheet), s ≠ t ∧
      (r.p :: primes x).Nodup ∧
      (word rs φ.val).val (endAtPath x * point r s) ≠
        (word rs φ.val).val (endAtPath x * point r t) := by
  let v := word rs φ.val
  have keep (x : List Addr) (g : G) (h : track x g) : v.val g = v.val (endAtPath x) := by
    obtain ⟨a,u,rfl⟩ := h
    have e := same_value _ (homogeneous_word _ φ.property rs) (endAtPath x * (travel a)⁻¹) 1 u
    rw [map_one,one_mul] at e
    exact e.trans (fixed_read φ central a rs (endAtPath x))
  by_contra missing
  let z := (v.val 1)⁻¹ • v
  have same : SameSheets S z.val := by
    intro r x s t nd g h hg hh
    change (v.val 1)⁻¹ * v.val g = (v.val 1)⁻¹ * v.val h
    rw [keep _ _ hg,keep _ _ hh]
    by_cases eq : s = t
    · rw [eq]
    exact congrArg ((v.val 1)⁻¹ * ·)
      (Classical.byContradiction fun ne => missing ⟨r,x,s,t,eq,nd,ne⟩)
  have one : z.val 1 = 1 := inv_mul_cancel₀ nz
  obtain ⟨co,_,left,cusp⟩ := z.property
  exact cusp_test hn _ same left one co cusp

/-- On every larger cut the discrepancy itself must distinguish two
actual children. Both are evaluated with the same coefficients. -/
theorem surviving_contrast (hn : 1 < n) (p : P) :
    ∀ᶠ u : P in cofinite, ∀ T : Finset P, p ∉ T → u ∈ T →
    ∃ (α : P → Fin n → ℂ) (c : ℕ → Sites n) (ρ : Reader)
      (d : Finset A → Sites n) (rs : List (HeckeConstraint n T)),
      let f := ρ.field fun m => stage u (c m)
      (∀ ts : List (HeckeConstraint n T), rawWord ts f 1 = profile α ts) ∧
      (∀ U, ∀ g ∈ frameOrbit U, (stage u (d U)).val g = f g) ∧
      ∀ U, framesFor 1 rs ⊆ U →
        let h := word rs (stage u (d U) - source u n)
        h.val 1 = profile α rs - (word rs (source u n)).val 1 ∧ h.val 1 ≠ 0 ∧
        ∃ (r : HeckeConstraint n T) (x : List (Address n T)) (s t : r.Sheet), s ≠ t ∧
          (r.p :: primes x).Nodup ∧
          h.val (endAtPath x * point r s) ≠ h.val (endAtPath x * point r t) := by
  filter_upwards [return_separates hn p] with u sep
  intro T hp hu
  obtain ⟨α,c,ρ,d,_,_,all,live,_,probeLaw⟩ := surviving_sites (n:=n) u hu
  obtain ⟨rs,ne⟩ := not_forall.mp (sep T hp α)
  refine ⟨α,c,ρ,d,rs,all,fun U => (live U).2.2.2,?_⟩
  intro U hU h
  have root : h.val 1 = profile α rs - (word rs (source u n)).val 1 := by
    unfold h
    rw [map_sub,Submodule.coe_sub,Pi.sub_apply,total u hu,probeLaw rs U hU]
  have nz : h.val 1 ≠ 0 := by rw [root]; exact sub_ne_zero.mpr (Ne.symm ne)
  let v : spherical n T := ⟨stage u (d U),blend_unramified u hu _⟩
  let b : spherical n T := ⟨source u n,fun q hq => source_good u q (fun e => hq (e.symm ▸ hu))⟩
  have fix : v-b ∈ centralSpace n T :=
    fun q g => congrArg₂ (· - ·) (blend_global u (d U) q g) (source_centre u q g)
  exact ⟨root,nz,distinct_children hn (v-b) fix rs nz⟩

#print axioms surviving_contrast
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

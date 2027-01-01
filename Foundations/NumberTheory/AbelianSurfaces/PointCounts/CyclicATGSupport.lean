import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGTypes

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
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "O" => LocalInt w
local notation "L" => LocalField w
local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)
local notation "B" => (Fin n → Fin n → LocalInt w)
local notation "I" => LocalTypes w n
open Foundations.Logic.CapacityRank

def fibre (k : ℕ) (b : B) : G :=
  matrixAt w (unipotent k (fun i j => (b i j).val))

omit [NeZero n] in
theorem fibre_read (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (k : ℕ) (b : B) : sectionAt k 1 f (localClass w b) = f (fibre w k b) := by
  let z := fun i j => ((localClass w b i j).out)
  let v := placeData w b
  have point (i j : Fin n) : ∃ r : ℚ, z i j = algebraMap ℚ 𝔸[ℚ] r + v i j := by
    have mk : (QuotientAddGroup.mk (z i j) : AdeleClass ℚ) = QuotientAddGroup.mk (v i j) :=
      Quotient.out_eq' (QuotientAddGroup.mk (v i j) : AdeleClass ℚ)
    obtain ⟨r,hr⟩ := QuotientAddGroup.eq.mp mk.symm
    have sub : z i j - v i j = algebraMap ℚ 𝔸[ℚ] r := by
      rw [sub_eq_add_neg,add_comm]
      exact hr.symm
    exact ⟨r,(sub_add_cancel _ _).symm.trans (congrArg (· + v i j) sub)⟩
  choose r hr using point
  change f (unipotent k z * 1) = _
  rw [mul_one,show z = fun i j => algebraMap ℚ 𝔸[ℚ] (r i j) + v i j from funext fun i => funext (hr i),
    unipotent_add_mat,show unipotent k (fun i j => algebraMap ℚ 𝔸[ℚ] (r i j)) =
      ratAdele n (unipotent k r) from (ATG.Phase.unip_map (algebraMap ℚ 𝔸[ℚ]) _ _).symm,left]
  exact congrArg f (lift_unip w k (fun i j => (b i j).val))

/-- Coordinates touched by the finite product of local differences. -/
def stencil (a : I → B) : List I → Finset B
  | [] => {0}
  | i :: l => (stencil a l).image (fun b => b + a i) ∪ stencil a l

theorem stencil_value (a : I → B) (s : I → ℂ) (l : List I) (f : Y → ℂ)
    (z : Y) (v : ℂ) (h : ∀ b ∈ stencil w a l, f (localClass w b + z) = v) :
    Cancellation.product (fun i => localClass w (a i)) s l f z =
      (l.map fun i => 1 - s i).prod * v := by
  induction l generalizing z with
  | nil =>
    have e := h 0 (by simp [stencil])
    rw [localClass_zero,zero_add] at e
    simpa only [List.map_nil,List.prod_nil,one_mul,Cancellation.product,LinearMap.id_apply] using e
  | cons i l ih =>
    rw [stencil] at h
    have hi (b) (hb : b ∈ stencil w a l) : f (localClass w b + (localClass w (a i) + z)) = v := by
      rw [← add_assoc,← localClass_add]
      exact h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩))
    have rest := ih z (fun b hb => h b (Finset.mem_union_right _ hb))
    rw [Cancellation.product,LinearMap.comp_apply,List.map_cons,List.prod_cons]
    let p := Cancellation.product (fun i => localClass w (a i)) s l
    change p f (localClass w (a i) + z) - s i * p f z = _
    unfold p
    rw [ih _ hi,rest,mul_assoc,sub_mul,one_mul]

theorem finite_test (hn : 1 < n) :
    ∃ E : Finset B, ∀ (c : ℕ → Sites n) (ρ : Reader),
      let f := ρ.field fun m => stage w (c m)
      f 1 ≠ 0 → ∃ b ∈ E, f (fibre w (n-1) b) ≠ f 1 := by
  let k := n-1
  obtain ⟨a,s,l,ne,kill⟩ := type_product w (n:=n) k (Nat.sub_pos_of_lt hn)
    (Nat.sub_lt (NeZero.pos n) one_pos)
  refine ⟨stencil w a l,?_⟩
  intro c ρ f nz
  let D := Cancellation.product (fun i => localClass w (a i)) s l
  let φ := fun m => stage w (c m)
  have van (m : ℕ) : D (sectionAt k 1 (φ m).val) = 0 := by
    have one : pr w (1:G) ∈ glK w n := by
      rw [pr,map_one,map_one]
      exact (glK w n).one_mem
    have src := source_killed w hn kill
    have kids : φ m ∈ killed w k 1 D := by
      simp only [φ,stage,blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _
        (shifted_killed w src _ (normal_good w u)))
    have e := kids 1 one
    rw [mul_one] at e
    exact e
  have zero : D (sectionAt k 1 f) 0 = 0 := by
    refine (Cancellation.through_reader _ s l ρ (fun m => sectionAt k 1 (φ m).val) 0).trans ?_
    change ρ.L (fun m => D (sectionAt k 1 (φ m).val) 0) = 0
    simp only [van,Pi.zero_apply]
    exact map_zero _
  have coeff : (l.map fun i => 1 - s i).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact ne i (sub_eq_zero.mp eq).symm
  by_contra miss
  have const (b) (hb : b ∈ stencil w a l) : sectionAt k 1 f (localClass w b + 0) = f 1 := by
    rw [add_zero,fibre_read w f (ρ.left _)]
    exact Classical.byContradiction fun e => miss ⟨b,hb,e⟩
  exact mul_ne_zero coeff nz ((stencil_value w a s l (sectionAt k 1 f) 0 (f 1) const).symm.trans zero)

#print axioms finite_test
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

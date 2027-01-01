import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepresentativeAction
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFullSchedule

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
namespace FullHistory
open Preselect
namespace InvariantMove
variable {I : Type} (v : I → ℕ → ℂ)

/-- Include the normalization coordinate in the same space as the tests. -/
def rows := Submodule.span ℂ (insert (1 : ℕ → ℂ) (Set.range v))

/-- An admissible stage respects every exact linear identity among the
scheduled coordinates, including affine identities against the mark. -/
def Fixed (m : ℕ) : Prop := ∀ x ∈ rows v, x ∈ transient → x m = 0

theorem available [Finite I] : ∃ k, ∀ m ≥ k, Fixed v m := by
  let U := rows v ⊓ transient
  let _ : FiniteDimensional ℂ (rows v) :=
    Module.Finite.span_of_finite ℂ ((Set.finite_range v).insert 1)
  let _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le
    (show U ≤ rows v from inf_le_left)
  let b := Module.finBasis ℂ U
  have each (i) : ∃ k, ∀ m ≥ k, (b i).val m = 0 := (b i).property.2
  choose cutoff kills using each
  refine ⟨Finset.univ.sup cutoff,?_⟩
  intro m hm x hx ht
  let y : U := ⟨x,hx,ht⟩
  have eq : x = ∑ i, (b.repr y i) • (b i).val := by
    have h := congrArg Subtype.val (b.sum_repr y).symm
    refine h.trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul]
  rw [eq,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Pi.smul_apply,kills i m ((Finset.le_sup hi).trans hm),smul_zero]

theorem coordinate (i : I) : v i ∈ rows v :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

theorem equal {m : ℕ} (ok : Fixed v m) (i j : I)
    (h : ∀ ρ : Reader, ρ.L (v i) = ρ.L (v j)) : v i m = v j m := by
  have eq : v i - v j ∈ transient := (reader_separation _).mp fun ρ => by
    rw [map_sub,h ρ,sub_self]
  exact sub_eq_zero.mp (ok _ ((rows v).sub_mem (coordinate v i) (coordinate v j)) eq)

theorem constant {m : ℕ} (ok : Fixed v m) (i : I) (z : ℂ)
    (h : ∀ ρ : Reader, ρ.L (v i) = z) : v i m = z := by
  have one : (1 : ℕ → ℂ) ∈ rows v := Submodule.subset_span (Set.mem_insert _ _)
  have eq : v i - z • (1 : ℕ → ℂ) ∈ transient := (reader_separation _).mp fun ρ => by
    rw [map_sub,map_smul,ρ.norm,smul_eq_mul,mul_one,h ρ,sub_self]
  have same := ok _ ((rows v).sub_mem (coordinate v i) ((rows v).smul_mem z one)) eq
  rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at same
  exact sub_eq_zero.mp same

def prefixRows (D : ℕ → ℕ → ℂ) (k : ℕ) := fun i : Fin k => D i.val

theorem earlier (D : ℕ → ℕ → ℂ) {k l m : ℕ} (le : k ≤ l)
    (ok : Fixed (prefixRows D l) m) : Fixed (prefixRows D k) m := by
  have sub : rows (prefixRows D k) ≤ rows (prefixRows D l) := by
    apply Submodule.span_mono
    apply Set.insert_subset_insert
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castLE le,rfl⟩
  exact fun x hx => ok x (sub hx)
end InvariantMove

#print axioms InvariantMove.available
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

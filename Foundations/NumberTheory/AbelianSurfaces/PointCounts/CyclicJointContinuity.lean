import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicAllPrimes
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicOutsideContinuity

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

theorem joint_sheet_read (hw : w ∈ S) (F : Finset P) (e : ℕ → Sites n)
    (h : Joint w F e S) (ρ : Reader) :
    SameSheets (S ∪ F) (ρ.field fun m => stage w (e m)) := by
  let row (r : HeckeConstraint n (S ∪ F)) : Rows :=
    ⟨r.p,fun hp => r.hp (Finset.mem_union_left _ hp),r.ϖ,r.hϖ,r.j,r.lo,r.hj,r.g⟩
  let addr (a : Address n (S ∪ F)) : Addr := ⟨row a.1,a.2⟩
  have point_eq (x : List (Address n (S ∪ F))) : endAtPath (x.map addr) = endAtPath x := by
    induction x with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,endAtPath,endAtPath,ih]; rfl
  let f := ρ.field fun m => stage w (e m)
  have keep (x : List (Address n (S ∪ F))) (g : G) (hit : track x g) : f g = f (endAtPath x) := by
    obtain ⟨a,u,rfl⟩ := hit
    apply congrArg ρ.L
    funext m
    let φ : spherical n (S ∪ F) :=
      ⟨stage w (e m),fun p hp => blend_unramified w hw _ p
        (fun h => hp (Finset.mem_union_left _ h))⟩
    have fix : φ ∈ centralSpace n (S ∪ F) := blend_global w _
    have eq := same_value _ φ.property (endAtPath x * (travel a)⁻¹) 1 u
    rw [map_one,one_mul] at eq
    exact eq.trans (fixed_read φ fix a [] (endAtPath x))
  intro r x s t nd g z hg hz
  have fresh : (row r).p ∉ F := fun hp => r.hp (Finset.mem_union_right _ hp)
  have eq : primes (x.map addr) = primes x := by rw [primes,primes,List.map_map]; rfl
  have flat := first_flat w hw h ρ (row r) fresh (x.map addr) (by rw [eq]; exact nd) s t []
  dsimp only at flat
  rw [point_eq] at flat
  exact (keep _ _ hg).trans (flat.trans (keep _ _ hz).symm)


theorem joint_common (hw : w ∈ S) (hn : 1 < n) (F : Finset P) (e : ℕ → Sites n)
    (h : Joint w F e S) (ρ : Reader) :
    CommonOutside S F (ρ.field fun m => stage w (e m)) := by
  let f := ρ.field fun m => stage w (e m)
  intro r t hr ht same away
  refine ⟨(rawWord [r,t] f 1 / r.degree - f 1) / ((t.degree - 1 : ℕ) : ℂ),?_⟩
  intro s a ha
  have v := outside_value w hw hn h ρ r t hr ht same away [] (by simp [primes]) s a ha []
  rw [endAtPath,one_mul] at v
  exact v

theorem joint_continuity_test (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (e : ℕ → Sites n) (h : Joint w F e S) (ρ : Reader) :
    let f := ρ.field fun m => stage w (e m)
    f 1 = 1 → ¬ Continuous f := by
  intro f one
  exact outside_continuity_test w hn hw F e ρ (one.trans_ne one_ne_zero)
    (joint_common w hw hn F e h ρ)

#print axioms joint_continuity_test
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

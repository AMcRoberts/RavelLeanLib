import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSharedCuts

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

variable (W : ℕ → Window n S) (c : ℕ → Sites n) (ρ : Reader) (hw : w ∈ S)
variable (b : Tower w W c ρ hw)

theorem member (m : ℕ) : (b.val m).val ∈ family c := by
  rw [canonical w W c ρ hw b m]
  exact Sections.maps _ _ _ (supply w W c ρ hw _).choose_spec.1

theorem atSite (m : ℕ) (z : G) (h : seen W (m+1) z) :
    (stage w (b.val m).val).val z = ρ.field (fun l => stage w (c l)) z := by
  rw [canonical w W c ρ hw b m,retains w W c _ _ z h]
  exact sample_read w W c ρ hw _ z h

theorem compatible {m k : ℕ} (le : m ≤ k) :
    proj w W c (m+1) (b.val k).val = (b.val m).val := by
  rw [canonical w W c ρ hw b k,canonical w W c ρ hw b m]
  exact (Sections.earlier (family c) (kernel w W) (kernel_anti w W)
    (Nat.succ_le_succ le) _).trans (earlier w W c ρ hw (Nat.succ_le_succ le))

theorem atRoot (m : ℕ) (i : ℕ) (hi : i ≤ m+1) (y : G) (hy : y ∈ frameOrbit (W i).frames) :
    (stage w (b.val m).val).val y = ρ.field (fun l => stage w (c l)) y :=
  atSite w W c ρ hw b m y (Or.inr ⟨i,hi,1,Finset.mem_insert_self _ _,y,hy,(mul_one _).symm⟩)

theorem atRoute (m i : ℕ) (hi : i ≤ m+1) (y : G) (hy : y ∈ frameOrbit (W i).frames)
    (ts : List Rows) (ht : ts ∈ (W i).words ∪ (W i).rows.image (fun r => [r])) (a : Route ts) :
    (stage w (b.val m).val).val (y * walk ts a) =
      ρ.field (fun l => stage w (c l)) (y * walk ts a) := by
  apply atSite w W c ρ hw b m
  exact Or.inr ⟨i,hi,walk ts a,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨ts,ht,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩),y,hy,rfl⟩

theorem atWord (m i : ℕ) (hi : i ≤ m+1) (y : G) (hy : y ∈ frameOrbit (W i).frames)
    (ts : List Rows) (ht : ts ∈ (W i).words ∪ (W i).rows.image (fun r => [r])) :
    (word ts (stage w (b.val m).val)).val y =
      traceAt (ρ.field (fun l => stage w (c l))) ts y := by
  rw [← trace_stage]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a _ =>
    atRoute w W c ρ hw b m i hi y hy ts ht a

theorem atRow (α : P → Fin n → ℂ) (m i : ℕ) (hi : i ≤ m+1) (y : G)
    (hy : y ∈ frameOrbit (W i).frames) (r : Rows) (hr : r ∈ (W i).rows) :
    (residual w r (r.expected α) (b.val m).val).val y =
      rowValue α (ρ.field (fun l => stage w (c l))) r y := by
  rw [residual_apply,atRoot w W c ρ hw b m i hi y hy,
    atWord w W c ρ hw b m i hi y hy [r] (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨r,hr,rfl⟩))]
  rfl

theorem atContrast (m i j : ℕ) (hi : i ≤ m+1) (hj : j ≤ m+1)
    (y z : G) (hy : y ∈ frameOrbit (W i).frames) (hz : z ∈ frameOrbit (W j).frames)
    (ts : List Rows) (a : ts ∈ (W i).words) (d : ts ∈ (W j).words) :
    signed w ts y z (b.val m).val =
      traceAt (ρ.field (fun l => stage w (c l))) ts y -
      traceAt (ρ.field (fun l => stage w (c l))) ts z := by
  rw [signed,atWord w W c ρ hw b m i hi y hy ts (Finset.mem_union_left _ a),
    atWord w W c ρ hw b m j hj z hz ts (Finset.mem_union_left _ d)]

theorem cusp_stage (m : ℕ) (one : ρ.field (fun l => stage w (c l)) 1 = 1) :
    IsCuspForm (stage w (b.val m).val).val ∧
      (stage w (b.val m).val).val 1 = 1 := by
  have norm := (atSite w W c ρ hw b m 1 (Or.inl rfl)).trans one
  obtain ⟨co,bd,left,z⟩ := (stage w (b.val m).val).property
  exact ⟨⟨fun eq => one_ne_zero (norm.symm.trans (congrFun eq 1)),co,bd,left,z⟩,norm⟩

theorem atEquation (α : P → Fin n → ℂ) (m i : ℕ) (hi : i ≤ m+1) (y : G)
    (hy : y ∈ frameOrbit (W i).frames) (r : Rows) (hr : r ∈ (W i).rows) :
    equation (stage w (b.val m).val).val α r y ↔
      equation (ρ.field (fun l => stage w (c l))) α r y := by
  have good : IsUnramified r.p (stage w (b.val m).val).val :=
    blend_unramified w hw _ _ r.hp
  refine Iff.trans ?_ (equation_of_read w hw c ρ r y α).symm
  rw [equation,as_sum _ _ good,← sub_eq_zero]
  change (residual w r (r.expected α) (b.val m).val).val y = 0 ↔ _
  rw [atRow w W c ρ hw b α m i hi y hy r hr,rowValue,traceAt,exact_filter,sub_eq_zero]

#print axioms compatible
#print axioms atEquation
end Shared
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

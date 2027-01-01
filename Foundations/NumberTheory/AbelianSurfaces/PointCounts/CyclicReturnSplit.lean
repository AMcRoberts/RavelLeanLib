import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReturnCount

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

def outside (r t : Rows) (ts : List Rows) (f : G → ℂ) (g : G) :=
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let _ := localSheetsGLFintype t.p n t.j t.hj
  ∑ s : r.Sheet, ∑ j : t.Sheet with ¬ returnsTo r t s j,
    rawWord ts f (g * point r s * point t j)

theorem return_read (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (r t : Rows) (s : r.Sheet) (j : t.Sheet) (hit : returnsTo r t s j)
    (ts : List Rows) (g : G) :
    let f := ρ.field (fun m => stage w (c m))
    rawWord ts f (g * point r s * point t j) = rawWord ts f g := by
  intro f
  obtain ⟨a,ha⟩ := hit
  unfold f
  rw [read_word,read_word]
  apply congrArg ρ.L
  funext m
  have ur := homogeneous_word _ (blend_unramified w hw (c m)) ts r.p r.hp
  have move := ur a.val (by rw [compact_eq]; exact a.property) (g * point r s * point t j)
  unfold stage
  rw [← move,mul_assoc g (point r s),mul_assoc g,ha]
  exact word_centre ts _ (blend_global w (c m)) r.p g

/-- The indexed return calculation only uses equality on the unique
returning sheet. Keep it available before choosing the section. -/
theorem split_return_at (f : G → ℂ) (r t : Rows)
    (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (ts : List Rows) (g : G)
    (back : ∀ s j, returnsTo r t s j →
      rawWord ts f (g * point r s * point t j) = rawWord ts f g) :
    outside r t ts f g =
      rawWord (r::t::ts) f g - (r.degree : ℂ) * rawWord ts f g := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let v := fun (s : r.Sheet) (j : t.Sheet) => rawWord ts f (g * point r s * point t j)
  have split (s : r.Sheet) :
      (∑ j : t.Sheet with ¬ returnsTo r t s j, v s j) + rawWord ts f g =
        ∑ j : t.Sheet, v s j := by
    obtain ⟨j,hj,unique⟩ := single_return r t hr ht same s
    have only : Finset.univ.filter (returnsTo r t s) = {j} := by
      ext a
      rw [Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ _)]
      exact ⟨unique _,fun h => h.symm ▸ hj⟩
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (returnsTo r t s) (v s)
    rw [only,Finset.sum_singleton,show v s j = rawWord ts f g from
      back s j hj,add_comm] at h
    exact h
  have eq := congrArg (fun h : r.Sheet → ℂ => ∑ s : r.Sheet, h s) (funext split)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  apply eq_sub_iff_add_eq.mpr
  rw [rawWord_cons,rawWord_cons]
  exact eq

theorem split_return (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (ts : List Rows) (g : G) :
    let f := ρ.field (fun m => stage w (c m))
    outside r t ts f g =
      rawWord (r::t::ts) f g - (r.degree : ℂ) * rawWord ts f g := by
  intro f
  exact split_return_at f r t hr ht same ts g
    (fun s j hj => return_read w hw c ρ r t s j hj ts g)

#print axioms split_return
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

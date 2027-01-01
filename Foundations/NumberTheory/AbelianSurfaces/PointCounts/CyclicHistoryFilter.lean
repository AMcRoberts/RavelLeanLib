import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCarry

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
local notation "Γ" => GL (Fin n) ℤ
open PointCounts.HeckeCoincidence

/-- A separate index at every step, even when endpoints coincide. -/
def Route (rs : List Rows) : Type := rs.foldr (fun r V => r.Sheet × V) Unit

@[instance_reducible] def routeFinite : (rs : List Rows) → Fintype (Route rs)
  | [] => inferInstanceAs (Fintype Unit)
  | r :: rs =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    let _ := routeFinite rs
    inferInstanceAs (Fintype (r.Sheet × Route rs))

attribute [local instance] routeFinite

def walk : (rs : List Rows) → Route rs → G
  | [] => fun _ => 1
  | r :: rs => fun z => point r z.1 * walk rs z.2

def agreesAt (r : Rows) (s t : r.Sheet) : Prop :=
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let idx := Fintype.equivFin r.Sheet
  ∀ b, (idx s,idx t) ∈ exits r.degree_pos b

def accepted : (rs : List Rows) → Route rs → Route rs → Prop
  | [] => fun _ _ => True
  | r :: rs => fun x y => agreesAt r x.1 y.1 ∧ accepted rs x.2 y.2

theorem agreesAt_iff (r : Rows) (s t : r.Sheet) : agreesAt r s t ↔ s = t := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let idx := Fintype.equivFin r.Sheet
  constructor
  · intro h
    exact idx.injective ((exits_iff r.degree_pos (idx s,idx t) (idx s) (idx t)).mp (h _))
  intro e b
  exact (exits_iff r.degree_pos b (idx s) (idx t)).mpr (congrArg idx e)

theorem accepted_iff (rs : List Rows) (x y : Route rs) : accepted rs x y ↔ x = y := by
  induction rs with
  | nil => exact iff_of_true trivial (Subsingleton.elim (α:=Unit) x y)
  | cons r rs ih =>
    change (agreesAt r x.1 y.1 ∧ accepted rs x.2 y.2) ↔ x = y
    exact (and_congr (agreesAt_iff r x.1 y.1) (ih x.2 y.2)).trans
      (show x.1 = y.1 ∧ x.2 = y.2 ↔ x = y from ⟨fun h => Prod.ext h.1 h.2,fun h => by subst y; exact ⟨rfl,rfl⟩⟩)

theorem counted (rs : List Rows) (f : G → ℂ) (y : G) :
    rawWord rs f y = ∑ a : Route rs, f (y * walk rs a) := by
  induction rs generalizing y with
  | nil =>
    change f y = ∑ _ : Unit, f (y * 1)
    simp
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [rawWord_cons]
    change (∑ s : r.Sheet, rawWord rs f (y * point r s)) =
      ∑ a : r.Sheet × Route rs, f (y * (point r a.1 * walk rs a.2))
    rw [Fintype.sum_prod_type]
    simp only [ih,mul_assoc]

theorem carry_route (rs : List Rows) (k : G) (hk : finite n k ∈ K) :
    ∃ σ : Equiv.Perm (Route rs), ∀ a, ∃ l : G, finite n l ∈ K ∧
      k * walk rs a = walk rs (σ a) * l ∧
      ∀ φ : spherical n S, transport l φ.val = transport k φ.val := by
  induction rs generalizing k with
  | nil => exact ⟨1,fun _ => ⟨k,hk,by rw [walk,mul_one,one_mul],fun _ => rfl⟩⟩
  | cons r rs ih =>
    obtain ⟨π,step⟩ := carry_indexed k hk r
    choose l mem head keep using step
    choose τ rest using fun s => ih (l s) (mem s)
    let σ := (Equiv.prodCongrRight τ).trans (Equiv.prodCongr π (Equiv.refl (Route rs)))
    refine ⟨σ,?_⟩
    rintro ⟨s,a⟩
    obtain ⟨b,hb,tail,fix⟩ := rest s a
    refine ⟨b,hb,?_,fun φ => (fix φ).trans (keep s φ)⟩
    change k * (point r s * walk rs a) = point r (π s) * walk rs (τ s a) * b
    rw [← mul_assoc,head,mul_assoc,tail,mul_assoc]

theorem filtered_rotation (rs : List Rows) (g : Γ) :
    ∃ σ : Equiv.Perm (Route rs),
      (∀ x y, accepted rs (σ x) (σ y) ↔ x = y) ∧
      ∀ x, ∀ φ : spherical n S, φ.val.val (walk rs x * shiftBy g) = φ.val.val (walk rs (σ x)) := by
  let k := (shiftBy g)⁻¹
  have mem : finite n k ∈ K := by
    unfold k
    rw [map_inv]
    exact (integralLevelGL n).inv_mem (shift_integral g)
  obtain ⟨σ,h⟩ := carry_route rs k mem
  refine ⟨σ,fun x y => (accepted_iff _ _ _).trans σ.apply_eq_iff_eq,?_⟩
  intro x φ
  obtain ⟨l,_,e,keep⟩ := h x
  have v := congrFun (congrArg Subtype.val (keep (shifted g φ))) (walk rs (σ x))
  change φ.val.val (walk rs (σ x)*l*shiftBy g) = φ.val.val (walk rs (σ x)*k*shiftBy g) at v
  rw [← e,mul_assoc,show walk rs (σ x)*k*shiftBy g = walk rs (σ x) from inv_mul_cancel_right _ _] at v
  rw [show k = ratAdele n (toRat n g) by unfold k; rw [shiftBy,← map_inv,inv_inv],φ.val.property.2.2.1] at v
  exact v

#print axioms accepted_iff
#print axioms counted
#print axioms filtered_rotation

/-- Count before endpoint projection. Each accepted pair contributes once
even when other paths have the same value. -/
theorem exact_filter (rs : List Rows) (f : G → ℂ) (y : G) :
    (∑ a : Route rs, ∑ b : Route rs with accepted rs a b, f (y * walk rs b)) =
      rawWord rs f y := by
  rw [counted]
  apply Finset.sum_congr rfl
  intro a _
  have only : Finset.univ.filter (accepted rs a) = {a} := by
    ext b
    rw [Finset.mem_filter,accepted_iff,Finset.mem_singleton,and_iff_right (Finset.mem_univ _),eq_comm]
  rw [only,Finset.sum_singleton]

theorem central_copies [NeZero n] (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1)
    (same : r.p = t.p) :
    ∃ j : r.Sheet → t.Sheet,
      (∀ s, returnsTo r t s (j s)) ∧
      ∀ a b : r.Sheet, accepted [r,t] (a,j a,()) (b,j b,()) ↔ a = b := by
  choose j hit using fun s => (single_return r t hr ht same s).exists
  refine ⟨j,hit,fun a b => ?_⟩
  refine (accepted_iff [r,t] (a,j a,()) (b,j b,())).trans ?_
  exact ⟨fun h => congrArg Prod.fst h,fun h => h ▸ rfl⟩

#print axioms exact_filter
#print axioms central_copies
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicAllChildren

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

/-- The outgoing compact factor is carried into the next indexed sheet.
At a repeated prime it need not act trivially on that sheet. -/
theorem carry_indexed (k : G) (hk : finite n k ∈ K) (r : Rows) :
    ∃ σ : Equiv.Perm r.Sheet, ∀ s : r.Sheet, ∃ l : G,
      finite n l ∈ K ∧ k * point r s = point r (σ s) * l ∧
      ∀ φ : spherical n S, transport l φ.val = transport k φ.val := by
  let a : glK r.p n := ⟨pr r.p k,hk r.p⟩
  let u := k * (matrixAt r.p a.val)⁻¹
  have off : pr r.p u = 1 := by
    unfold u
    rw [pr,map_mul (finite n),map_inv (finite n),matrix_at,map_mul,map_inv,
      projGLAt_embedGLAt_same]
    exact mul_inv_cancel _
  have mem (b : glK r.p n) : finite n (matrixAt r.p b.val) ∈ K := by
    rw [matrix_at]
    exact (embedIntegralGL n r.p b).property
  refine ⟨MulAction.toPermHom (glK r.p n) r.Sheet a,?_⟩
  intro s
  obtain ⟨b,hb⟩ := shift_column r.p (glHecke r.p n r.j) a s
  refine ⟨u * matrixAt r.p b.val,?_,?_,?_⟩
  · rw [map_mul]
    refine (integralLevelGL n).mul_mem ?_ (mem b)
    unfold u
    rw [map_mul,map_inv]
    exact (integralLevelGL n).mul_mem hk ((integralLevelGL n).inv_mem (mem a))
  · have decomp : u * matrixAt r.p a.val = k := inv_mul_cancel_right _ _
    calc
      _ = u * matrixAt r.p a.val * point r s := by rw [decomp]
      _ = _ := by
        rw [mul_assoc,point,← map_mul,hb,map_mul (matrixAt r.p),← mul_assoc,
          ← commute_at r.p u off,mul_assoc]
        rfl
  intro φ
  rw [drop_component k r.p hk _ (φ.property _ r.hp)]
  apply Subtype.ext
  funext y
  change φ.val.val (y * (u * matrixAt r.p b.val)) = φ.val.val (y*u)
  rw [← mul_assoc]
  exact φ.property _ r.hp _ (by rw [compact_eq]; exact b.property) _

theorem carry_step (k : G) (hk : finite n k ∈ K) (r : Rows) (s : r.Sheet) :
    ∃ (j : r.Sheet) (l : G), finite n l ∈ K ∧ k * point r s = point r j * l ∧
      ∀ φ : spherical n S, transport l φ.val = transport k φ.val := by
  obtain ⟨σ,h⟩ := carry_indexed k hk r
  exact ⟨σ s,h s⟩

theorem carry_word (rs : List Rows) (a y y' k : G) (hk : finite n k ∈ K)
    (start : a*y = y'*k) (z : G) (hz : z ∈ sites y rs) :
    ∃ v ∈ sites y' rs, ∃ l : G, a*z = v*l ∧
      ∀ φ : spherical n S, transport l φ.val = transport k φ.val := by
  induction rs generalizing y y' k with
  | nil =>
    rw [sites,Finset.mem_singleton] at hz
    exact ⟨y',by rw [sites]; exact Finset.mem_singleton_self _,k,hz.symm ▸ start,fun _ => rfl⟩
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [sites] at hz ⊢
    obtain ⟨s,_,h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j,l,hl,step,fix⟩ := carry_step k hk r s
    have next : a * sheetsAt y r s = sheetsAt y' r j * l := by
      change a * (y * point r s) = y' * point r j * l
      rw [← mul_assoc,start,mul_assoc,step,mul_assoc]
    obtain ⟨v,hv,b,e,keep⟩ := ih _ _ _ hl next h
    exact ⟨v,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hv⟩,b,e,
      fun φ => (keep φ).trans (fix φ)⟩

def shifted (g : Γ) (φ : spherical n S) : spherical n S :=
  ⟨transport (shiftBy g) φ.val,fun p hp =>
    (integral_shift (S:=S) _ (shift_integral g) p _ (φ.property p hp)).1⟩

theorem carry_read (rs : List Rows) (g : Γ) (z : G) (hz : z ∈ sites 1 rs) :
    ∃ v ∈ sites 1 rs, ∀ φ : spherical n S, φ.val.val (z * shiftBy g) = φ.val.val v := by
  let a := (shiftBy g)⁻¹
  have mem : finite n a ∈ K := by
    unfold a
    rw [map_inv]
    exact (integralLevelGL n).inv_mem (shift_integral g)
  obtain ⟨v,hv,l,h,keep⟩ := carry_word rs a 1 1 a mem (by rw [mul_one,one_mul]) z hz
  refine ⟨v,hv,fun φ => ?_⟩
  have e := congrFun (congrArg Subtype.val (keep (shifted g φ))) v
  change φ.val.val (v*l*shiftBy g) = φ.val.val (v*a*shiftBy g) at e
  have left : φ.val.val (a * (z * shiftBy g)) = φ.val.val (z * shiftBy g) := by
    unfold a
    rw [shiftBy,← map_inv,inv_inv]
    exact φ.val.property.2.2.1 _ _
  rw [← h,mul_assoc, left,show v*a*shiftBy g = v from inv_mul_cancel_right _ _] at e
  exact e

#print axioms carry_read
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteTransport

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

theorem stage_add (c d : Sites n) : stage w (c+d) = stage w c + stage w d := by
  apply Subtype.ext
  funext g
  rw [Submodule.coe_add,Pi.add_apply,stage_linear,stage_linear,stage_linear,map_add]

theorem stage_sub (c d : Sites n) : stage w (c-d) = stage w c - stage w d := by
  apply Subtype.ext
  funext g
  rw [Submodule.coe_sub,Pi.sub_apply,stage_linear,stage_linear,stage_linear,map_sub]

theorem stage_smul (a : ℂ) (c : Sites n) : stage w (a • c) = a • stage w c := by
  apply Subtype.ext
  funext g
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,stage_linear,stage_linear,map_smul]

def signed (rs : List Rows) (y z : G) (c : Sites n) :=
  (word rs (stage w c)).val y - (word rs (stage w c)).val z

theorem adjust (rs : List Rows) (y z : G) (c d : Sites n) (a : ℂ) :
    signed w rs y z (c + a • d) = signed w rs y z c + a * signed w rs y z d := by
  unfold signed
  rw [stage_add,stage_smul,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_sub,add_sub_add_comm]

private theorem second_label {I : Type} [Fintype I] (π : Equiv.Perm I) (v : I → ℂ) (i : I)
    (ne : v (π i) ≠ v i) : ∃ j, i ≠ j ∧ v (π i) - v i ≠ v (π j) - v j := by
  by_contra no
  have e (j : I) : v (π j) - v j = v (π i) - v i := by
    by_cases h : i = j
    · rw [h]
    exact (Classical.byContradiction fun n => no ⟨j,h,n⟩ : v (π i) - v i = v (π j) - v j).symm
  have zero : (∑ j : I, (v (π j) - v j)) = 0 := by
    rw [Finset.sum_sub_distrib,Equiv.sum_comp π v,sub_self]
  simp_rw [e] at zero
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zero
  let _ : Nonempty I := ⟨i⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (sub_ne_zero.mpr ne) zero

/-- A single signed test sees a direction invisible to all root words. -/
theorem kernel_pair (hw : w ∈ S) (hn : 1 < n) (rs : List Rows) (c : Sites n)
    (nz : (word rs (stage w c)).val 1 ≠ 0) :
    ∃ (r : Rows) (x : List Addr) (s t : r.Sheet) (d : Sites n),
      s ≠ t ∧ (r.p :: primes x).Nodup ∧
      (∀ ts : List Rows, (word ts (stage w d)).val 1 = 0) ∧
      signed w rs (endAtPath x * point r s) (endAtPath x * point r t) d ≠ 0 := by
  let φ : spherical n S := ⟨stage w c,blend_unramified w hw c⟩
  have cent : φ ∈ centralSpace n S := blend_global w c
  obtain ⟨r,x,s,b,_,nd,diff⟩ := distinct_children hn φ cent rs nz
  have hp : r.p ∉ (primes x).toFinset :=
    fun e => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp e)
  obtain ⟨g,fix,dg,hit⟩ := deep_move w r (fun h => r.hp (h.symm ▸ hw)) _ hp s b
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let v := fun a : r.Sheet => (word rs (stage w c)).val (endAtPath x * point r a)
  obtain ⟨t,st,dist⟩ := second_label (perm r g) v s (by rw [hit]; exact Ne.symm diff)
  refine ⟨r,x,s,t,rotateSites g c - c,st,nd,fun ts => ?_,?_⟩
  · rw [stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,rotate_root w hw g dg,sub_self]
  rw [signed,stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,
    rotate_child w hw g dg c rs r x nd fix,rotate_child w hw g dg c rs r x nd fix]
  exact sub_ne_zero.mpr dist

/-- The same direction works for every sampling window and every requested
signed value. All the original Hecke word tests stay unchanged. -/
theorem pin (hw : w ∈ S) (hn : 1 < n) (rs : List Rows) (c : Sites n)
    (nz : (word rs (stage w c)).val 1 ≠ 0) :
    ∃ (r : Rows) (x : List Addr) (s t : r.Sheet),
      s ≠ t ∧ (r.p :: primes x).Nodup ∧
      ∀ (a : ℂ) (b : Sites n), ∃ e : Sites n,
        (∀ ts : List Rows, (word ts (stage w e)).val 1 = (word ts (stage w b)).val 1) ∧
        signed w rs (endAtPath x * point r s) (endAtPath x * point r t) e = a := by
  obtain ⟨r,x,s,t,d,ne,nd,zero,hit⟩ := kernel_pair w hw hn rs c nz
  refine ⟨r,x,s,t,ne,nd,fun a b => ?_⟩
  let D := signed w rs (endAtPath x * point r s) (endAtPath x * point r t)
  refine ⟨b + ((a-D b)/D d) • d,fun ts => ?_,?_⟩
  · rw [stage_add,stage_smul,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
      Pi.add_apply,Pi.smul_apply,zero,smul_zero,add_zero]
  rw [adjust]
  change D b + ((a-D b)/D d) * D d = a
  rw [div_mul_cancel₀ _ hit,add_sub_cancel]

#print axioms kernel_pair
#print axioms pin
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

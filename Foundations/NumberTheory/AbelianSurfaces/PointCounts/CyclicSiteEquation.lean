import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteSequence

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

def residual (q : Rows) (a : ℂ) (b : Sites n) : space n :=
  sheets q (stage w b) - a • stage w b

theorem residual_apply (q : Rows) (a : ℂ) (b : Sites n) (g : G) :
    (residual w q a b).val g =
    (word [q] (stage w b)).val g - a * (stage w b).val g := rfl

theorem residual_shift (q : Rows) (a : ℂ) (b c : Sites n) (v : ℂ) :
    residual w q a (b + v • c) = residual w q a b + v • residual w q a c := by
  rw [residual,residual,residual,stage_add,stage_smul,map_add,map_smul,
    smul_add,smul_comm a v,smul_sub,add_sub_add_comm]

theorem residual_away (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (q : Rows) (a : ℂ) (c : Sites n) (nz : (residual w q a c).val 1 ≠ 0) :
    ∃ i : Pair n S, i.row.p ∉ F ∧
      (residual w q a c).val i.y ≠ (residual w q a c).val i.z := by
  let v : spherical n (S ∪ F) := ⟨residual w q a c,by
    intro p hp k hk g
    have away : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
    have u := blend_unramified w hw c p away
    exact congrArg₂ (· - ·) (compact_transport q p _ u k hk g) (congrArg (a * ·) (u k hk g))⟩
  have cent : v ∈ centralSpace n (S ∪ F) := by
    intro p g
    exact congrArg₂ (· - ·) (word_centre [q] _ (blend_global w c) p g)
      (congrArg (a * ·) (blend_global w c p g))
  obtain ⟨r,x,s,t,ne,nd,diff⟩ := distinct_children hn v cent [] nz
  let row (r : HeckeConstraint n (S ∪ F)) : Rows :=
    ⟨r.p,fun h => r.hp (Finset.mem_union_left _ h),r.ϖ,r.hϖ,r.j,r.lo,r.hj,r.g⟩
  let addr (i : Address n (S ∪ F)) : Addr := ⟨row i.1,i.2⟩
  have eq (l : List (Address n (S ∪ F))) : endAtPath (l.map addr) = endAtPath l := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,endAtPath,endAtPath,ih]; rfl
  have nd' : ((row r).p :: primes (x.map addr)).Nodup := by
    rw [primes,List.map_map]
    exact nd
  refine ⟨⟨row r,x.map addr,s,t,ne,nd'⟩,fun h => r.hp (Finset.mem_union_right _ h),?_⟩
  change (residual w q a c).val (endAtPath (x.map addr) * point r s) ≠
    (residual w q a c).val (endAtPath (x.map addr) * point r t)
  rw [eq]
  exact diff

/-- Test whether a row can move at all. If it cannot move at the root
for any site, it vanishes everywhere by testing all point masses. -/
theorem residual_rigid (hw : w ∈ S) (q : Rows) (a : ℂ)
    (zero : ∀ c : Sites n, (residual w q a c).val 1 = 0) (b : Sites n) :
    residual w q a b = 0 := by
  have sourceEq : (node w [q]).val = a • (source w n) := by
    apply Subtype.ext
    funext g
    have e := zero (Finsupp.single g 1)
    rw [residual_apply,total w hw] at e
    have startEq : (stage w (Finsupp.single g 1)).val 1 = (source w n).val g := by
      have t := total w hw (Finsupp.single g 1) []
      change _ = (Finsupp.single g (1:ℂ)).sum (fun y z => z * (source w n).val y) at t
      rw [Finsupp.sum_single_index (zero_mul _),one_mul] at t
      exact t
    rw [startEq] at e
    change (Finsupp.single g (1:ℂ)).sum (fun y z => z * (node w [q]).val.val y) -
      a * (source w n).val g = 0 at e
    rw [Finsupp.sum_single_index (zero_mul _),one_mul,sub_eq_zero] at e
    exact e
  have e := blend_word w hw b [q]
  rw [sourceEq,map_smul] at e
  exact sub_eq_zero.mpr e

theorem solve_fresh (hw : w ∈ S) (hn : 1 < n) (F : Finset P) (q : Rows) (a : ℂ) :
    ∃ i : Pair n S, i.row.p ∉ F ∧
      ∀ b : Sites n, ∃ e : Sites n, Protect w S F b e ∧ (residual w q a e).val i.y = 0 := by
  by_cases h : ∀ c : Sites n, (residual w q a c).val 1 = 0
  · obtain ⟨_,c,_,live,_⟩ := survival (n:=n) w hw
    obtain ⟨r,x,s,t,hp,ne,nd,_⟩ := fresh_pin w hw hn F [] (c 0) ((live 0).2.trans_ne one_ne_zero)
    refine ⟨⟨r,x,s,t,ne,nd⟩,hp,fun b => ⟨b,fun _ _ _ _ => rfl,?_⟩⟩
    rw [residual_rigid w hw q a h]
    rfl
  obtain ⟨c,nz⟩ := not_forall.mp h
  obtain ⟨i,away,diff⟩ := residual_away w hw hn F q a c nz
  have hp : i.row.p ∉ F ∪ (primes i.parents).toFinset := by
    rw [Finset.mem_union,List.mem_toFinset]
    exact fun e => e.elim away (List.nodup_cons.mp i.distinct).1
  obtain ⟨g,fix,dg,hit⟩ := deep_move w i.row (fun e => i.row.hp (e.symm ▸ hw)) _ hp i.s i.t
  have old : Fixes F g := fun p e => fix p (Finset.mem_union_left _ e)
  have pre : Fixes (primes i.parents).toFinset g := fun p e => fix p (Finset.mem_union_right _ e)
  have moved (rs : List Rows) :
      (word rs (stage w (rotateSites g c))).val i.y = (word rs (stage w c)).val i.z := by
    rw [Pair.y,Pair.z,rotate_child w hw g dg c rs i.row i.parents i.distinct pre,hit]
  let d := rotateSites g c - c
  have live : (residual w q a d).val i.y ≠ 0 := by
    have e : residual w q a d = residual w q a (rotateSites g c) - residual w q a c := by
      unfold d residual
      rw [stage_sub,map_sub,smul_sub,sub_sub_sub_comm]
    rw [e,Submodule.coe_sub,Pi.sub_apply,sub_ne_zero]
    have turn : (residual w q a (rotateSites g c)).val i.y = (residual w q a c).val i.z :=
      congrArg₂ (· - ·) (moved [q]) (congrArg (a * ·) (moved []))
    exact turn.trans_ne (Ne.symm diff)
  refine ⟨i,away,fun b => ?_⟩
  let v := -(residual w q a b).val i.y / (residual w q a d).val i.y
  refine ⟨b + v • d,safe_adjust w hw g dg c b F old v,?_⟩
  rw [residual_shift,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,show v = _ from rfl,div_mul_cancel₀ _ live,add_neg_cancel]

#print axioms solve_fresh
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFixedPair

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
local notation "Γ" => GL (Fin n) ℤ

/-- Protect all readings on previous distinct-prime paths. Continuation
words may be arbitrary, including repeated primes. -/
def Protect (S F : Finset P) (c d : Sites n) :=
  ∀ (x : List (Address n S)), (primes x).Nodup → (primes x).toFinset ⊆ F →
    ∀ rs : List (HeckeConstraint n S),
    (word rs (stage w d)).val (endAtPath x) = (word rs (stage w c)).val (endAtPath x)

theorem safe_rotation (hw : w ∈ S) (g : Γ) (dg : deep w g) (c : Sites n)
    (F : Finset P) (fix : Fixes F g) : Protect w S F c (rotateSites g c) := by
  intro x nd sub rs
  have same : x.map (turn g) = x := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro a ha
    have p : a.1.p ∈ F := sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
    unfold turn
    rw [keep_other _ _ _ fix p]
    rfl
  have good (p) (hp : p ∈ primes x) : p ∉ S := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact a.1.hp
  rw [rotate_word w hw g dg]
  have h := path_turn (word rs (stage w c)) x nd
    (fun p hp => homogeneous_word _ (blend_unramified w hw c) rs p (good p hp)) g
  rw [same] at h
  exact h

theorem safe_adjust (hw : w ∈ S) (g : Γ) (dg : deep w g) (c b : Sites n)
    (F : Finset P) (fix : Fixes F g) (a : ℂ) :
    Protect w S F b (b + a • (rotateSites g c - c)) := by
  intro x nd sub rs
  rw [stage_add,stage_smul,stage_sub,map_add,map_smul,map_sub,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Submodule.coe_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    safe_rotation w hw g dg c F fix x nd sub rs,sub_self,smul_zero,add_zero]

omit [NeZero n] in
theorem word_centre (rs : List Rows) (φ : space n)
    (hc : ∀ p g, φ.val (g * centralStep n p) = φ.val g) (p : P) (g : G) :
    (word rs φ).val (g * centralStep n p) = (word rs φ).val g := by
  induction rs generalizing g with
  | nil => exact hc _ _
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,read_sheets,read_sheets]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc,centre_comm,← mul_assoc,ih]

theorem away_children (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (rs : List Rows) (c : Sites n) (nz : (word rs (stage w c)).val 1 ≠ 0) :
    ∃ (r : Rows) (x : List Addr) (s t : r.Sheet), r.p ∉ F ∧
      (r.p :: primes x).Nodup ∧
      (word rs (stage w c)).val (endAtPath x * point r s) ≠
        (word rs (stage w c)).val (endAtPath x * point r t) := by
  let b : spherical n (S ∪ F) := ⟨word rs (stage w c),fun p hp =>
    homogeneous_word _ (blend_unramified w hw c) rs p
      (fun h => hp (Finset.mem_union_left _ h))⟩
  have cent : b ∈ centralSpace n (S ∪ F) := word_centre rs _ (blend_global w c)
  obtain ⟨r,x,s,t,_,nd,diff⟩ := distinct_children hn b cent [] nz
  let row (q : HeckeConstraint n (S ∪ F)) : Rows :=
    ⟨q.p,fun h => q.hp (Finset.mem_union_left _ h),q.ϖ,q.hϖ,q.j,q.lo,q.hj,q.g⟩
  let addr (a : Address n (S ∪ F)) : Addr := ⟨row a.1,a.2⟩
  have eq (l : List (Address n (S ∪ F))) : endAtPath (l.map addr) = endAtPath l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,endAtPath,endAtPath,ih]; rfl
  refine ⟨row r,x.map addr,s,t,fun h => r.hp (Finset.mem_union_right _ h),?_,?_⟩
  · rw [primes,List.map_map]
    exact nd
  rw [eq]
  exact diff

private theorem other_label {I : Type} [Fintype I] (π : Equiv.Perm I) (v : I → ℂ) (i : I)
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

theorem fresh_pin (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (rs : List Rows) (c : Sites n) (nz : (word rs (stage w c)).val 1 ≠ 0) :
    ∃ (r : Rows) (x : List Addr) (s t : r.Sheet), r.p ∉ F ∧ s ≠ t ∧
      (r.p :: primes x).Nodup ∧
      ∀ (a : ℂ) (b : Sites n), ∃ e : Sites n,
        Protect w S F b e ∧ signed w rs (endAtPath x * point r s) (endAtPath x * point r t) e = a := by
  obtain ⟨r,x,s,j,away,nd,diff⟩ := away_children w hw hn F rs c nz
  have hp : r.p ∉ F ∪ (primes x).toFinset := by
    rw [Finset.mem_union,List.mem_toFinset]
    exact fun h => h.elim away (List.nodup_cons.mp nd).1
  obtain ⟨g,fix,dg,hit⟩ := deep_move w r (fun h => r.hp (h.symm ▸ hw)) _ hp s j
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let v := fun a : r.Sheet => (word rs (stage w c)).val (endAtPath x * point r a)
  obtain ⟨t,st,dist⟩ := other_label (perm r g) v s (by rw [hit]; exact Ne.symm diff)
  have old : Fixes F g := fun p h => fix p (Finset.mem_union_left _ h)
  have pre : Fixes (primes x).toFinset g := fun p h => fix p (Finset.mem_union_right _ h)
  let D := signed w rs (endAtPath x * point r s) (endAtPath x * point r t)
  let d := rotateSites g c - c
  have nonzero : D d ≠ 0 := by
    unfold D d
    rw [signed,stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,
      rotate_child w hw g dg c rs r x nd pre,rotate_child w hw g dg c rs r x nd pre]
    exact sub_ne_zero.mpr dist
  refine ⟨r,x,s,t,away,st,nd,fun a b => ⟨b + ((a-D b)/D d) • d,
    safe_adjust w hw g dg c b F old _,?_⟩⟩
  rw [adjust]
  change D b + ((a-D b)/D d) * D d = a
  rw [div_mul_cancel₀ _ nonzero,add_sub_cancel]

#print axioms fresh_pin
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

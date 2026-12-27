/- Ravel Project, various models
Native Hamiltonians on the common finite lattice pool. The pool is
constructed with every indexed successor for every member. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixPrecision
import Foundations.Substitutions.Model.NativeMass
import Foundations.Substitutions.Model.NeutralZeroGap

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic PisotSpec.NonunitReturnSeparation
open PisotSpec.ExposedPairExclusion Foundations.Substitutions.Model
open PisotMassGap PairedOccurrenceEnumeration
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : AdelicSadic.Family n)
local notation "V" => Fin n → ℤ

structure LatticePool where
  nodes : Finset (Overlap n)
  valid : ∀ o ∈ nodes, IsOverlap F.ell o ∧ F.IntegralOffset o
  closed : ∀ a o c, o ∈ nodes → (F.subst a).IsChild F.beta F.ell o c → c ∈ nodes

namespace LatticePool
variable {F} (P : LatticePool F) (a : F.ι)
abbrev Node := ↥P.nodes

open Classical in
def edge (i : P.Node) (jk : ℕ × ℕ) : P.Node :=
  if h : ∃ c : P.Node, ∃ t, (jk,t) ∈ overlappingChildren (data (F.subst a) F.beta F.ell)
      (place i.val) ∧ normalise t = place c.val then h.choose else i

theorem edge_spec (i : P.Node) (e : (ℕ × ℕ) × PairState (Fin n) ℝ)
    (he : e ∈ overlappingChildren (data (F.subst a) F.beta F.ell) (place i.val)) :
    normalise e.2 = place (P.edge a i e.1).val := by
  have h : ∃ c : P.Node, ∃ t, (e.1,t) ∈ overlappingChildren (data (F.subst a) F.beta F.ell)
      (place i.val) ∧ normalise t = place c.val :=
    ⟨⟨_,P.closed a _ _ i.property (child_of_mem he)⟩,e.2,he,rfl⟩
  obtain ⟨t,ht,eq⟩ := h.choose_spec
  have same : t = e.2 := by
    have p := childAt_of_legal _ _ _ _ _ ((mem_children_iff _ _ _ _ _).mp ht).1
    have q := childAt_of_legal _ _ _ _ _ ((mem_children_iff _ _ _ _ _).mp
      (show ((e.1.1,e.1.2),e.2) ∈ _ from he)).1
    exact Option.some.inj (p.symm.trans q)
  rw [edge,dif_pos h,← eq,same]

def packet : CompletePacket (Fin n) P.Node ℝ where
  system := data (F.subst a) F.beta F.ell
  one_le_beta := F.pisot.2.1.le
  length_positive := (F.lengths a).1
  substitution_length := fun i => (wordLength_eq F.ell _).trans ((F.subst a).len_img (F.lengths a) i)
  state := fun i => place i.val
  state_injective := fun _ _ h => Subtype.ext (place_injective h)
  normalised := fun i => by simp [normalise,separation,place]
  overlap := fun i => (overlap_iff i.val).mpr (P.valid _ i.property).1
  target := P.edge a
  child_normalises := P.edge_spec a

local notation "C" => P.packet a

theorem nc (i : P.Node) : (C).coincidence i = false ↔ ¬ coincident i.val := by
  simp [CompletePacket.coincidence,packet,coincident,separation,place]

theorem access (hn : 2 ≤ n) : ∀ i : (C).NC, (C).ReachesCoincidence i := by
  classical
  by_contra miss
  obtain ⟨S,⟨i,hi⟩,cl⟩ := (C).closed_nc_iff_not_all_reach.mpr miss
  let T := S.image fun j => j.val.val
  apply no_lattice_trap (sigma := F.subst a) hn (by rw [F.same_mat]; exact F.pisot)
    (PisotSpec.NoRealTrap.onlyLength_of_det (by rw [F.same_mat]; exact F.pisot) (F.lengths a) (by rw [F.same_mat]; exact F.nonsingular)) (F.lengths a)
    (T := T) _ i.val.val (Finset.mem_image_of_mem _ hi) (P.valid _ i.val.property).2
  refine ⟨?_,?_,?_⟩
  · intro o ho
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact (P.valid _ j.val.property).1
  · intro o ho
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    exact (P.nc a j.val).mp j.property
  · intro o ho c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨e,he,eq⟩ := mem_of_child hc
    obtain ⟨k,hk,ek⟩ := cl j hj e he
    refine Finset.mem_image.mpr ⟨k,hk,place_injective ?_⟩
    change (C).state k.val = _
    rw [← ek,← (C).child_normalises j.val e he,eq]

def HasSmall : Prop :=
  ∃ i t, (i,i,t) ∈ P.nodes ∧ 0 < t ∧ ∀ b, F.beta*t < F.ell b

theorem moving (small : P.HasSmall) :
    ∃ _ : Nonempty (C).NC, velocity (C) ≠ 0 := by
  obtain ⟨i,t,mem,pos,lt⟩ := small
  have grow : t < F.beta*t := lt_mul_of_one_lt_left pos F.pisot.2.1
  have h : 0 < ((F.subst a).img i).length :=
    List.length_pos_of_ne_nil ((F.subst a).img_ne_nil
      (by rw [F.same_mat]; exact F.nonsingular) i)
  let j := ((F.subst a).img i)[0]
  have step : (F.subst a).IsChild F.beta F.ell (i,i,t) (j,j,F.beta*t) := by
    refine ⟨0,0,h,h,?_,lt j,(neg_neg_of_pos ((F.lengths a).1 j)).trans (pos.trans grow)⟩
    simp [PisotSpec.Subst.pos,j]
  let x : (C).NC := ⟨⟨_,mem⟩,(P.nc a _).mpr fun hx => pos.ne' hx.2⟩
  let y : (C).NC := ⟨⟨_,P.closed a _ _ mem step⟩,(P.nc a _).mpr fun hy => (pos.trans grow).ne' hy.2⟩
  refine ⟨⟨x⟩,fun zero => ?_⟩
  obtain ⟨e,he,eq⟩ := mem_of_child step
  have hit : (C).target x.val e.1 = y.val :=
    (C).state_injective (((C).child_normalises x.val e he).symm.trans eq)
  have live : 0 < (C).neutralSurvival x y :=
    (C).full_entry_positive_of_child x.val y.val ⟨e,he,hit⟩
  apply live.ne'
  apply NativeMass.edge_of_velocity_zero (C) zero x y
  change F.beta*t - 0 ≠ t - 0
  simpa only [sub_zero] using grow.ne'

theorem positive_mass (hn : 2 ≤ n) (small : P.HasSmall) :
    ∃ _ : Nonempty (C).NC, 0 < massGap (C) := by
  obtain ⟨ne,mv⟩ := P.moving a small
  exact ⟨ne,(massGap_pos_iff (C) (P.access a hn)).mpr mv⟩
end LatticePool

theorem lattice_pool (hn : 2 ≤ n) (i : Fin n) (seeds : Finset (V)) :
    ∃ P : LatticePool F, P.HasSmall ∧
      ∀ v ∈ seeds, ∀ j k, IsOverlap F.ell (j,k,observedLength F.ell v) →
        (j,k,observedLength F.ell v) ∈ P.nodes := by
  classical
  let a := Classical.arbitrary F.ι
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ F.ell Finset.univ_nonempty
  let f : (V) →+ ℝ := {
    toFun := observedLength F.ell
    map_zero' := by simp [observedLength]
    map_add' := length_add F.ell }
  have inj : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply length_faithful F a
    exact (map_sub f x y).trans (sub_eq_zero.mpr e)
  have exp := F.pisot.2.1
  have bp := zero_lt_one.trans exp
  obtain ⟨_,⟨pos,lt⟩,z,rfl⟩ := (dense_integer_positions hn f inj).inter_open_nonempty
    (Set.Ioo 0 (F.ell b / F.beta)) isOpen_Ioo
    (Set.nonempty_Ioo.mpr (div_pos ((F.lengths a).1 b) bp))
  have bound (j) : F.beta * f z < F.ell j :=
    ((lt_div_iff₀' bp).mp lt).trans_le (hb j (Finset.mem_univ _))
  obtain ⟨B,ok,cl,inc⟩ := F.finite_pool hn (insert z seeds)
  have ov : IsOverlap F.ell (i,i,observedLength F.ell z) :=
    ⟨(lt_mul_of_one_lt_left pos exp).trans (bound i),
      (neg_neg_of_pos ((F.lengths a).1 i)).trans pos⟩
  exact ⟨⟨B,ok,cl⟩,⟨i,_,inc i i z (Finset.mem_insert_self _ _) ov,pos,bound⟩,
    fun v h j k => inc j k v (Finset.mem_insert_of_mem h)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

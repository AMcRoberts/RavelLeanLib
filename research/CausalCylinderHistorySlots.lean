import research.CausalCylinderPaths
import Foundations.Substitutions.Evolution.SubstitutionCA

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling PisotSpec.SingularTiling
open Matrix TileChains OrderedResidueSupport OrderedSourceRefinement
open Foundations.Substitutions.Evolution
open scoped Classical
noncomputable section
namespace HistorySlots

variable {n : ℕ} {u v : List (Fin n)} (σ : Subst n)

theorem same_width (eq : ab u = ab v) :
    (u.flatMap σ.img).length = (v.flatMap σ.img).length := by
  have e : ab (σ.image u) = ab (σ.image v) := by rw [ab_image,ab_image,eq]
  have s := congrArg (fun z : Fin n → ℤ => ∑ i, z i) e
  simp only [sum_ab] at s
  exact Int.ofNat_inj.mp s

/-- Both orders retain the original parent occurrence and its local child.
A compatible pair occupies the same output column. -/
def Compatible (u v : List (Fin n)) (l : Slot σ u) (r : Slot σ v) : Prop :=
  (place σ u l).val = (place σ v r).val

def partner (eq : ab u = ab v) : Slot σ u ≃ Slot σ v :=
  (Equiv.ofBijective _ (place_bijective σ u)).trans
    ((finCongr (same_width σ eq)).trans (Equiv.ofBijective _ (place_bijective σ v)).symm)

theorem partner_at (eq : ab u = ab v) (l : Slot σ u) :
    Compatible σ u v l (partner σ eq l) := by
  let e := Equiv.ofBijective _ (place_bijective σ v)
  let j := finCongr (same_width σ eq) (place σ u l)
  exact (congrArg Fin.val (e.apply_symm_apply j)).symm

theorem compatible_iff (eq : ab u = ab v) (l : Slot σ u) (r : Slot σ v) :
    Compatible σ u v l r ↔ partner σ eq l = r := by
  refine ⟨fun hit => (place_bijective σ v).1 (Fin.ext
    ((partner_at σ eq l).symm.trans hit)),?_⟩
  rintro rfl
  exact partner_at σ eq _

def jointMatrix (u v : List (Fin n)) : Matrix (Slot σ u) (Slot σ v) ℤ :=
  fun l r => if Compatible σ u v l r then 1 else 0

theorem from_slots (eq : ab u = ab v) (l : Slot σ u) (r : Slot σ v) :
    jointMatrix σ u v l r =
      ∑ j, slotMatrix σ u l j * slotMatrix σ v r (finCongr (same_width σ eq) j) := by
  simp only [slotMatrix,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold jointMatrix Compatible
  have matchAt : place σ v r = finCongr (same_width σ eq) (place σ u l) ↔
      (place σ u l).val = (place σ v r).val := by rw [eq_comm,Fin.ext_iff]; rfl
  split
  · next h => rw [if_pos (matchAt.mpr h)]
  · next h => rw [if_neg (mt matchAt.mp h)]

theorem identity_block (eq : ab u = ab v) :
    (jointMatrix σ u v).submatrix id (partner σ eq) = 1 := by
  ext l r
  simp only [Matrix.submatrix_apply,id_eq,jointMatrix,compatible_iff σ eq,
    Equiv.apply_eq_iff_eq,Matrix.one_apply]

theorem full_rank (eq : ab u = ab v) :
    ((jointMatrix σ u v).map (Int.castRingHom ℚ)).rank = (u.flatMap σ.img).length := by
  have low := ExactATG.cut_rank_int (d := 0) (by simp) (Z := jointMatrix σ u v)
    (fun i j => by simp) id (partner σ eq) (identity_block σ eq)
  have card := Fintype.card_congr (Equiv.ofBijective _ (place_bijective σ u))
  rw [Fintype.card_fin] at card
  rw [← card]
  exact le_antisymm (Matrix.rank_le_card_height _) low

#print axioms full_rank

open NonunitReturnSeparation StaggeredReturnFamily OrderedShiftTurns ExposedPairExclusion
open DigitOccupancy SignedBlockBudget NormGapPacking LevelBalance RareJointZero ResetBranching
open ForkPersistence ForkItinerary SlowSpan UnmatchedDecay

def tileAt (u : List (Fin n)) (i : Fin u.length) : Tile n :=
  (u.get i, (0 : Fin n → ℤ) + cut u i.val)

def readSlot (u : List (Fin n)) (l : Slot σ u) : Tile n :=
  tileAt (u.flatMap σ.img) (place σ u l)

theorem prefix_read (l : Slot σ u) :
    readSlot σ u l =
      ((σ.img (u.get l.1)).get l.2, σ.mat *ᵥ cut u l.1 + cut (σ.img (u.get l.1)) l.2) := by
  unfold readSlot tileAt place cut
  rw [embed_label,embed_prefix,ab_append,zero_add]
  have step := ab_image σ (u.take l.1.val)
  unfold Subst.image at step
  rw [step]

theorem column_mem {i : Fin u.length} {j : Fin v.length} (atIndex : i.val = j.val) :
    tileAt u i ∈ tiles v 0 ↔ tileAt u i = tileAt v j := by
  constructor
  · intro hit
    obtain ⟨k,_,h⟩ := Finset.mem_image.mp hit
    change tileAt v k = tileAt u i at h
    have cuts : cut v k = cut u i := add_left_cancel (congrArg Prod.snd h)
    have eq := congrArg (fun z : Fin n → ℤ => ∑ a, z a) cuts
    simp only [sum_cut _ k.isLt.le,sum_cut _ i.isLt.le] at eq
    have same : k = j := Fin.ext ((Int.ofNat_inj.mp eq).trans atIndex)
    exact h.symm.trans (congrArg (tileAt v) same)
  intro eq
  rw [eq]
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

def difference (u v : List (Fin n)) := chain (u.flatMap σ.img) 0 - chain (v.flatMap σ.img) 0

theorem outcomes (eq : ab u = ab v) (l : Slot σ u) :
    let A := readSlot σ u l
    let B := readSlot σ v (partner σ eq l)
    (A = B ∧ coef (difference σ u v) A = 0 ∧ coef (difference σ u v) B = 0) ∨
    (A ≠ B ∧ coef (difference σ u v) A = 1 ∧ coef (difference σ u v) B = -1) := by
  intro A B
  have link := partner_at σ eq l
  have aa : A ∈ tiles (u.flatMap σ.img) 0 := (column_mem rfl).mpr rfl
  have bb : B ∈ tiles (v.flatMap σ.img) 0 := (column_mem rfl).mpr rfl
  have ab' : A ∈ tiles (v.flatMap σ.img) 0 ↔ A = B := column_mem link
  have ba : B ∈ tiles (u.flatMap σ.img) 0 ↔ B = A := column_mem link.symm
  by_cases same : A = B
  · left
    refine ⟨same,?_,?_⟩ <;>
      simp only [difference,sub_eq_add_neg,coef_add,coef_neg,chain_eq_chi,coef_chi,
        if_pos aa,if_pos bb,if_pos (ab'.mpr same),if_pos (ba.mpr same.symm)] <;> decide
  right
  refine ⟨same,?_,?_⟩ <;>
    simp only [difference,sub_eq_add_neg,coef_add,coef_neg,chain_eq_chi,coef_chi,
      if_pos aa,if_pos bb,if_neg (mt ab'.mp same),if_neg (mt ba.mp (Ne.symm same))] <;> decide

#print axioms from_slots
#print axioms prefix_read
#print axioms outcomes

open FaceOracle

theorem path_head (W : Words n) (w : List (Fin n)) (k : ℕ)
    (z : Leaf n) (h : z ∈ FaceOracle.expand W k w) : ∃ j ≥ k, ∃ t, z.1 = j :: t := by
  induction w generalizing k with
  | nil => simp [FaceOracle.expand] at h
  | cons i w ih =>
    rw [FaceOracle.expand,List.mem_append] at h
    rcases h with l|r
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp l
      exact ⟨k,le_rfl,a.1,rfl⟩
    obtain ⟨j,le,t,e⟩ := ih _ r
    exact ⟨j,Nat.le_of_succ_le le,t,e⟩

theorem expand_unique (W : Words n) (one : ∀ i, ((W i).map Prod.fst).Nodup)
    (w : List (Fin n)) (k : ℕ) : ((FaceOracle.expand W k w).map Prod.fst).Nodup := by
  induction w generalizing k with
  | nil => simp [FaceOracle.expand]
  | cons i w ih =>
    rw [FaceOracle.expand,List.map_append,List.nodup_append']
    refine ⟨?_,ih _,?_⟩
    · have eq : ((W i).map (prepend k)).map Prod.fst =
          ((W i).map Prod.fst).map (List.cons k) := by rw [List.map_map,List.map_map]; rfl
      rw [eq]
      exact (one i).map (fun _ _ h => (List.cons.inj h).2)
    intro a ha hb
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hb
    obtain ⟨j,le,t,e⟩ := path_head _ _ _ _ hz
    exact (Nat.ne_of_gt le) (List.cons.inj (e.symm.trans eq)).1

theorem unfolded_unique (seq : List (Rule n)) (i : Fin n) :
    ((unfolded n seq i).map Prod.fst).Nodup := by
  induction seq using List.reverseRecOn generalizing i with
  | nil => simp [unfolded]
  | append_singleton seq s ih =>
    unfold unfolded
    rw [List.foldl_append]
    exact expand_unique (unfolded n seq) ih (s i) 0

def paths (seq : List (Rule n)) (w : List (Fin n)) :=
  (FaceOracle.expand (unfolded n seq) 0 w).map Prod.fst

theorem paths_length (seq : List (Rule n)) (w : List (Fin n)) :
    (paths seq w).length = (w.flatMap (Ravel.CA.rule seq).img).length := by
  have h := congrArg List.length (Ravel.CA.letters (unfolded n seq) 0 w)
  rw [List.length_map] at h
  rw [paths,List.length_map]
  exact h

def address (seq : List (Rule n)) (w : List (Fin n)) (l : Slot (Ravel.CA.rule seq) w) :=
  (paths seq w).get (Fin.cast (paths_length seq w).symm (place (Ravel.CA.rule seq) w l))

theorem address_unique (seq : List (Rule n)) (w : List (Fin n)) :
    Function.Injective (address seq w) := by
  have ok : (paths seq w).Nodup := expand_unique _ (unfolded_unique seq) w 0
  intro a b e
  have step := List.nodup_iff_injective_get.mp ok e
  exact (place_bijective _ _).1 (Fin.ext (congrArg (@Fin.val (paths seq w).length) step))

theorem address_onto (seq : List (Rule n)) (w : List (Fin n)) (p : List ℕ) :
    p ∈ paths seq w ↔ ∃! l, address seq w l = p := by
  constructor
  · intro mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨l,hl⟩ := (place_bijective (Ravel.CA.rule seq) w).2 (Fin.cast (paths_length seq w) i)
    have eq : address seq w l = (paths seq w).get i := by simp [address,hl]
    exact ⟨l,eq,fun j h => address_unique seq w (h.trans eq.symm)⟩
  rintro ⟨l,rfl,_⟩
  exact List.get_mem _ _

theorem filtered_rank (eq : ab u = ab v) (S : Finset (Slot σ u)) :
    (((jointMatrix σ u v).submatrix (fun l : ↥S => l.val) id).map (Int.castRingHom ℚ)).rank =
      S.card := by
  let Y := (jointMatrix σ u v).submatrix (fun l : ↥S => l.val) id
  have block : Y.submatrix id (fun l : ↥S => partner σ eq l.val) = 1 := by
    ext i j
    simp only [Y,Matrix.submatrix_apply,id_eq,jointMatrix,compatible_iff σ eq,
      Equiv.apply_eq_iff_eq,Subtype.val_inj,Matrix.one_apply]
  have low := ExactATG.cut_rank_int (d := 0) (by simp) (Z := Y)
    (fun i j => by simp) _ _ block
  rw [Fintype.card_coe] at low
  exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe S)) low

#print axioms address_onto
#print axioms filtered_rank

theorem column_unique (eq : ab u = ab v)
    (j : Fin (u.flatMap σ.img).length) :
    ∃! z : Slot σ u × Slot σ v, place σ u z.1 = j ∧
      place σ v z.2 = finCongr (same_width σ eq) j := by
  obtain ⟨l,hl⟩ := (place_bijective σ u).2 j
  obtain ⟨r,hr⟩ := (place_bijective σ v).2 (finCongr (same_width σ eq) j)
  exact ⟨(l,r),⟨hl,hr⟩,fun z h => Prod.ext ((place_bijective σ u).1 (h.1.trans hl.symm))
    ((place_bijective σ v).1 (h.2.trans hr.symm))⟩

theorem slot_mem (w : List (Fin n)) (Q : Tile n) :
    Q ∈ tiles (w.flatMap σ.img) 0 ↔ ∃ l, readSlot σ w l = Q := by
  constructor
  · intro hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨l,eq⟩ := (place_bijective σ w).2 j
    exact ⟨l,congrArg (tileAt _) eq⟩
  rintro ⟨l,rfl⟩
  exact Finset.mem_image.mpr ⟨place σ w l,Finset.mem_univ _,rfl⟩

theorem exhaust (eq : ab u = ab v) (Q : Tile n) :
    coef (difference σ u v) Q ≠ 0 ↔
      ∃ l : Slot σ u, readSlot σ u l ≠ readSlot σ v (partner σ eq l) ∧
        (Q = readSlot σ u l ∨ Q = readSlot σ v (partner σ eq l)) := by
  constructor
  · intro nz
    have hit : Q ∈ tiles (u.flatMap σ.img) 0 ∨ Q ∈ tiles (v.flatMap σ.img) 0 := by
      by_contra! h
      apply nz
      simp only [difference,sub_eq_add_neg,coef_add,coef_neg,chain_eq_chi,coef_chi,
        if_neg h.1,if_neg h.2,neg_zero,add_zero]
    rw [slot_mem,slot_mem] at hit
    rcases hit with ⟨l,rfl⟩|⟨r,rfl⟩
    · exact ⟨l,fun h => nz (((outcomes σ eq l).resolve_right fun bad => bad.1 h).2.1),Or.inl rfl⟩
    obtain ⟨l,rfl⟩ := (partner σ eq).surjective r
    exact ⟨l,fun h => nz (((outcomes σ eq l).resolve_right fun bad => bad.1 h).2.2),Or.inr rfl⟩
  rintro ⟨l,ne,h⟩
  obtain ⟨_,a,b⟩ := (outcomes σ eq l).resolve_left fun same => ne same.1
  rcases h with rfl|rfl
  · rw [a]; decide
  rw [b]; decide

def matched (eq : ab u = ab v) : Finset (Slot σ u) :=
  Finset.univ.filter fun l => readSlot σ u l = readSlot σ v (partner σ eq l)

theorem rank_partition (eq : ab u = ab v) :
    let f := fun S : Finset (Slot σ u) =>
      (((jointMatrix σ u v).submatrix (fun l : ↥S => l.val) id).map (Int.castRingHom ℚ)).rank
    f (matched σ eq) + f (matched σ eq)ᶜ = (u.flatMap σ.img).length := by
  dsimp only
  rw [filtered_rank σ eq,filtered_rank σ eq,Finset.card_add_card_compl,
    Fintype.card_congr (Equiv.ofBijective _ (place_bijective σ u)),Fintype.card_fin]

def accounted (eq : ab u = ab v) : Prop :=
  (∀ j : Fin (u.flatMap σ.img).length, ∃! z : Slot σ u × Slot σ v,
    place σ u z.1 = j ∧ place σ v z.2 = finCongr (same_width σ eq) j) ∧
  (∀ Q, coef (difference σ u v) Q ≠ 0 ↔
      ∃ l : Slot σ u, readSlot σ u l ≠ readSlot σ v (partner σ eq l) ∧
        (Q = readSlot σ u l ∨ Q = readSlot σ v (partner σ eq l))) ∧
  (∀ S : Finset (Slot σ u),
    (((jointMatrix σ u v).submatrix (fun l : ↥S => l.val) id).map (Int.castRingHom ℚ)).rank =
      S.card)

theorem account (eq : ab u = ab v) : accounted σ eq :=
  ⟨column_unique σ eq,exhaust σ eq,filtered_rank σ eq⟩

open UV.Recut Bands.Wordwise _root_.YangMills

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

/-- One pair of source words for all levels, directive blocks and seed predicates. -/
theorem wilson_levels (x y : Fin n) (i : ℕ) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (H : ℕ) :
    ∃ u v : List (Fin n), ∃ eq : ab u = ab v,
      netSheet x y C.law i fit H = chain u 0 - chain v 0 ∧
      (∀ seq : List (Rule n), ∀ pred : Vec n → Bool, ∀ k : ℕ,
        let block := Ravel.CA.blocks seq k
        let τ := Ravel.CA.rule block
        (∀ w ∈ [u,v], Function.Bijective (place τ w) ∧
          ((slotMatrix τ w).map (Int.castRingHom ℚ)).rank =
            (w.map (IntrinsicTiling.width (Ravel.CA.rule seq) k)).sum ∧
          ∀ p, p ∈ paths block w ↔ ∃! l, address block w l = p) ∧
        FaceOracle.history pred block =
          ((FaceOracle.compile n block).col,(FaceOracle.compile n block).read pred) ∧
        accounted τ eq ∧
        difference τ u v = infl (Ravel.CA.rule seq) k (netSheet x y C.law i fit H)) ∧
      ∀ (τ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ), τ.LengthVec β ℓ → 1 < β →
        ExactExchange τ β ℓ u v 0 := by
  obtain ⟨u,v,eq,net⟩ := paired_paths x y i C hs fit H
  refine ⟨u,v,eq,net,?_,fun _ _ _ len ex => exchange_reads len ex x eq 0⟩
  intro seq pred k
  obtain ⟨ca,_,_,slots⟩ := (Ravel.ca_equivalence seq pred).1 k
  refine ⟨fun w _ => ⟨(slots w).1,(slots w).2,address_onto _ w⟩,ca,account _ eq,?_⟩
  rw [net,infl_sub,infl_chain,infl_chain,Matrix.mulVec_zero,Ravel.CA.iterates]
  rfl

#print axioms rank_partition
#print axioms wilson_levels

theorem slot_sum (w : List (Fin n)) :
    chain (w.flatMap σ.img) 0 = ∑ l : Slot σ w, tl (readSlot σ w l) := by
  rw [chain_sum]
  exact ((Equiv.ofBijective _ (place_bijective σ w)).sum_comp
    (fun j => tl (tileAt (w.flatMap σ.img) j))).symm

theorem difference_sum (eq : ab u = ab v) :
    difference σ u v = ∑ l ∈ (matched σ eq)ᶜ,
      (tl (readSlot σ u l) - tl (readSlot σ v (partner σ eq l))) := by
  rw [difference,slot_sum,slot_sum,← (partner σ eq).sum_comp (fun l => tl (readSlot σ v l)),
    ← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ out
  have same := (Finset.mem_filter.mp (Finset.notMem_compl.mp out)).2
  rw [same,sub_self]

def slotBill (eq : ab u = ab v) (y : Fin n) (price : (Fin n → ℤ) → ℝ) :=
  ∑ l ∈ (matched σ eq)ᶜ,
    (SlowSpan.ev price (tl (readSlot σ u l) y) -
      SlowSpan.ev price (tl (readSlot σ v (partner σ eq l)) y))

theorem bill_exact (eq : ab u = ab v) (y : Fin n) (price : (Fin n → ℤ) → ℝ) :
    slotBill σ eq y price = SlowSpan.ev price (difference σ u v y) := by
  rw [difference_sum σ eq,Finset.sum_apply,SlowSpan.ev_sum]
  exact Finset.sum_congr rfl fun l _ => (SlowSpan.ev_sub price _ _).symm

theorem wilson_price (x y : Fin n) (ne : x ≠ y) (i : ℕ) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ∃ eq : ab u = ab v,
      (∀ seq : List (Rule n), ∀ k : ℕ,
        let τ := Ravel.CA.rule (Ravel.CA.blocks seq k)
        accounted τ eq ∧
        slotBill τ eq y (weightedPrice x y i) =
          SlowSpan.ev (weightedPrice x y i)
            (infl (Ravel.CA.rule seq) k (netSheet x y C.law i fit H) y)) ∧
      slotBill (Ravel.CA.rule []) eq y (weightedPrice x y i) +
          (∑ j ∈ Finset.range H, edges C.law i fit j) =
        logReading C.law (i+H) - logReading C.law i ∧
      ∀ (τ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ), τ.LengthVec β ℓ → 1 < β →
        ExactExchange τ β ℓ u v 0 := by
  obtain ⟨u,v,eq,rootEq,levels,all⟩ := wilson_levels C x y i hs fit H
  have read (seq : List (Rule n)) (k : ℕ) :=
    (levels seq (fun _ => false) k).2.2
  refine ⟨u,v,eq,fun seq k => ⟨(read seq k).1,?_⟩,?_,all⟩
  · rw [bill_exact,(read seq k).2]
  have root : difference (Ravel.CA.rule []) u v = netSheet x y C.law i fit H := by
    rw [rootEq,difference]
    simp [show (Ravel.CA.rule ([] : List (Rule n))).img = (fun i => [i]) from rfl]
  rw [bill_exact,root]
  exact net_balance x y C.law i ne fit H

#print axioms difference_sum
#print axioms wilson_price

/-- Singularity is decided for the actual signed Wilson chain. On each
persistent window the two opposite source tiles fill the entire physical
column and the same occupants compose through every further refinement. -/
theorem singular_columns (x y : Fin n) (i : ℕ) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (H : ℕ)
    {β : ℝ} {ℓ : Fin n → ℝ} (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    let X := netSheet x y C.law i fit H
    TileChains.Slow σ ℓ X ∨
    ∃ k Q, CriticalCarrier.Tiled σ β ℓ X k Q ∧
      ∀ d R, Below σ d Q R →
        ∃ j B lo hi U, Below σ j R B ∧ lft ℓ B ≤ lo ∧ hi ≤ rgt ℓ B ∧
        ResetBranching.Family σ β ℓ (fun a b => a = b) lo hi U ∧ U.card = 2 ∧
        (∃ P ∈ U, ∃ T ∈ U, coef (infl σ (k+d+j) X) P = 1 ∧
          coef (infl σ (k+d+j) X) T = -1) ∧
        ∀ r t, β^r * lo ≤ t → t < β^r * hi →
          (cfg σ ℓ U r t).card = 2 ∧
          ((CriticalCarrier.columnMatrix σ ℓ U r t).map (Int.castRingHom ℚ)).rank = 2 ∧
          ∀ P ∈ U, ∀ h : ℕ,
            ResetBranching.tileAt σ ℓ h (β^h*t) (ResetBranching.tileAt σ ℓ r t P) =
              ResetBranching.tileAt σ ℓ (r+h) (β^h*t) P := by
  intro X
  by_cases slow : TileChains.Slow σ ℓ X
  · exact Or.inl slow
  obtain ⟨k,Q,tiled⟩ := (CriticalCarrier.non_slow_iff_tiled len ex
    (signed_closed x y C.law i fit H)).mp slow
  refine Or.inr ⟨k,Q,tiled,?_⟩
  intro d R below
  obtain ⟨j,B,lo,hi,U,hB,l,r,family,many,supp,col,_⟩ := tiled.2 d R below
  obtain ⟨size,both⟩ := two_columns len x y i C hs fit H _ family many supp
  refine ⟨j,B,lo,hi,U,hB,l,r,family,size,both,?_⟩
  intro m t left right
  have result := col m t left right
  rwa [size] at result

open _root_.NativePisotInterface.Singular.Past.Wilson
open Repoint
variable (K : Record (allWords (grid g slope) A) W S row base rows)

/-- Evaluate the assembly reserve on the paired words themselves. The
zero reading is separated because Lean's real logarithm is total. -/
theorem slot_reserve (x y : Fin n) (ne : x ≠ y) (i : ℕ)
    (hs : 0 < slope) (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ∃ eq : ab u = ab v,
      (∀ seq : List (Rule n), ∀ k : ℕ,
        accounted (Ravel.CA.rule (Ravel.CA.blocks seq k)) eq) ∧
      netSheet x y K.law i fit H = chain u 0 - chain v 0 ∧
      relativeReserve K.law (i+H) =
        (zoomWeight (radius (i+H)) +
          if size K.law (i+H) = 0 then 0 else
            Real.exp (slotBill (Ravel.CA.rule []) eq y (weightedPrice x y i) +
              (∑ j ∈ Finset.range H, edges K.law i fit j) + logReading K.law i))⁻¹ := by
  obtain ⟨u,v,eq,root,levels,_⟩ := wilson_levels K x y i hs fit H
  refine ⟨u,v,eq,fun seq k => (levels seq (fun _ => false) k).2.2.1,root,?_⟩
  have baseEq : difference (Ravel.CA.rule []) u v = netSheet x y K.law i fit H := by
    rw [root,difference]
    simp [show (Ravel.CA.rule ([] : List (Rule n))).img = (fun i => [i]) from rfl]
  have sm := (radius_anti (Nat.le_add_right i H)).trans fit
  rw [reciprocal K _ sm,exact_diagonal K,bill_exact,baseEq,← net,
    net_balance x y K.law i ne fit H,sub_add_cancel,logReading,Real.exp_add,
    Real.exp_log (zoomWeight_pos (radius_positive _) (sm.trans_lt radius_lt)),size_eq K]
  rcases (limit_order S.pair.axial hs (radius_positive (i+H)) le_rfl).1.eq_or_lt with z|pos
  · rw [if_pos z.symm,← z,mul_zero]
  rw [if_neg pos.ne',Real.exp_log pos]

#print axioms singular_columns
#print axioms slot_reserve
end HistorySlots
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair

import Foundations.Substitutions.WilsonTick.FieldContinuumColumnRuns

/-! The Pisot finite weighted union applied to Wilson column routes.
Each certificate retains its face indices and the link at every turn. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open YM YM.Lattice YM.Wilson Finset
open Foundations.Spectral.ReplicaCluster
open scoped BigOperators

noncomputable section
open Classical

def columnWords {X I : Type*} (moves : X → Finset (I × X × Option Bool)) :
    ℕ → X → Option Bool → Finset (List (I × X × Option Bool))
  | 0, _, _ => {[]}
  | N+1, x, last =>
      insert [] (((moves x).filter (fun e => canFollow last e.2.2)).biUnion fun e =>
        (columnWords moves N e.2.1 e.2.2).map ⟨List.cons e, List.cons_injective⟩)

def columnWordWeight {X I : Type*} (weight : X → I × X × Option Bool → ℝ) :
    X → List (I × X × Option Bool) → ℝ
  | _, [] => 1
  | x, e :: l => weight x e * columnWordWeight weight e.2.1 l

def columnWordEnd {X I : Type*} : X → List (I × X × Option Bool) → X
  | x, [] => x
  | _, e :: l => columnWordEnd e.2.1 l

private theorem column_word_nonneg {X I : Type*} {weight : X → I × X × Option Bool → ℝ}
    (nn : ∀ x e, 0 ≤ weight x e) (x : X) (l : List (I × X × Option Bool)) :
    0 ≤ columnWordWeight weight x l := by
  induction l generalizing x with
  | nil => exact zero_le_one
  | cons e l ih => exact mul_nonneg (nn x e) (ih e.2.1)

theorem column_word_sum_le_mass {X I : Type*} (moves : X → Finset (I × X × Option Bool))
    (weight : X → I × X × Option Bool → ℝ) (nn : ∀ x e, 0 ≤ weight x e)
    (N : ℕ) (x : X) (last : Option Bool) :
    (∑ l ∈ columnWords moves N x last, columnWordWeight weight x l) ≤
      columnRouteMass moves weight N x last := by
  induction N generalizing x last with
  | zero => simp [columnWords,columnWordWeight,columnRouteMass]
  | succ N ih =>
    let F := (moves x).filter (fun e => canFollow last e.2.2)
    let tails := fun e : I × X × Option Bool =>
      (columnWords moves N e.2.1 e.2.2).map ⟨List.cons e,List.cons_injective⟩
    have empty : [] ∉ F.biUnion tails := by
      simp [Finset.mem_biUnion,tails]
    change (∑ l ∈ insert [] (F.biUnion tails), columnWordWeight weight x l) ≤ _
    rw [Finset.sum_insert empty]
    change 1 + (∑ l ∈ F.biUnion tails, columnWordWeight weight x l) ≤
      1 + ∑ e ∈ F, weight x e * columnRouteMass moves weight N e.2.1 e.2.2
    apply add_le_add_right
    refine (PisotSpec.UnmatchedDecay.sum_biUnion_le F tails _ (column_word_nonneg nn x)).trans ?_
    apply Finset.sum_le_sum
    intro e _
    rw [show tails e = _ from rfl,Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk,columnWordWeight,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih e.2.1 e.2.2) (nn x e)

private theorem column_walk_mem_words {X I : Type*}
    {moves small : X → Finset (I × X × Option Bool)} (sub : ∀ x, small x ⊆ moves x)
    {x y : X} {last : Option Bool} {faces : List I} (walk : ColumnWalk small x last y faces) :
    ∀ N, faces.length ≤ N → ∃ l ∈ columnWords moves N x last,
      l.map Prod.fst = faces ∧ columnWordEnd x l = y := by
  induction walk with
  | nil x last =>
    intro N _
    exact ⟨[],by cases N <;> simp [columnWords],rfl,rfl⟩
  | @cons x w y last next p tail he follow route ih =>
    intro N len
    cases N with
    | zero => simp at len
    | succ N =>
      obtain ⟨l,hl,eq,ending⟩ := ih N (by simpa using len)
      exact ⟨(p,w,next) :: l, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨sub x he,follow⟩,
          Finset.mem_map.mpr ⟨l,hl,rfl⟩⟩), by simp [eq],ending⟩

private theorem column_walk_faces {X I : Type*} {moves : X → Finset (I × X × Option Bool)}
    (P : I → Prop) (allowed : ∀ x e, e ∈ moves x → P e.1)
    {x y : X} {last : Option Bool} {l : List I} (walk : ColumnWalk moves x last y l) :
    ∀ p ∈ l, P p := by
  induction walk with
  | nil => simp
  | cons mv _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact allowed _ _ mv
    · exact ih p hp

def columnTilt {X I : Type*} (height : X → ℝ) (s : ℝ)
    (weight : X → I × X × Option Bool → ℝ) (x : X) (e : I × X × Option Bool) : ℝ :=
  weight x e * Real.exp (s * (height e.2.1 - height x))

theorem column_word_tilt {X I : Type*} (height : X → ℝ) (s : ℝ)
    (weight : X → I × X × Option Bool → ℝ) (x : X) (l : List (I × X × Option Bool)) :
    columnWordWeight (columnTilt height s weight) x l =
      columnWordWeight weight x l * Real.exp (s * (height (columnWordEnd x l) - height x)) := by
  induction l generalizing x with
  | nil => simp [columnWordWeight,columnWordEnd]
  | cons e l ih =>
    simp only [columnWordWeight,ih,columnTilt,columnWordEnd]
    rw [show s * (height (columnWordEnd e.2.1 l) - height x) =
      s * (height e.2.1 - height x) + s * (height (columnWordEnd e.2.1 l) - height e.2.1) by ring,
      Real.exp_add]
    ring

theorem column_distant_word_sum_le {X I : Type*}
    (moves : X → Finset (I × X × Option Bool)) (weight : X → I × X × Option Bool → ℝ)
    (nn : ∀ x e, 0 ≤ weight x e) (height : X → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (L : ℝ) (N : ℕ) (x : X) (last : Option Bool)
    (W : Finset (List (I × X × Option Bool))) (sub : W ⊆ columnWords moves N x last)
    (far : ∀ l ∈ W, L ≤ height (columnWordEnd x l) - height x) :
    (∑ l ∈ W, columnWordWeight weight x l) ≤
      Real.exp (-s*L) * columnRouteMass moves (columnTilt height s weight) N x last := by
  have nn' (x : X) (e : I × X × Option Bool) : 0 ≤ columnTilt height s weight x e :=
    mul_nonneg (nn x e) (Real.exp_pos _).le
  calc
    _ ≤ ∑ l ∈ W, Real.exp (-s*L) * columnWordWeight (columnTilt height s weight) x l := by
      apply Finset.sum_le_sum
      intro l hl
      rw [column_word_tilt,mul_comm (Real.exp _) _,mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_right (column_word_nonneg nn x l) (Real.one_le_exp (by
        nlinarith only [mul_nonneg hs (sub_nonneg.mpr (far l hl))]))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun l _ _ => column_word_nonneg nn' x l)).trans
        (column_word_sum_le_mass moves _ nn' N x last)


private theorem column_face_product {X I : Type*} [DecidableEq I] (act : I → ℝ) (x : X)
    (l : List (I × X × Option Bool)) (nd : (l.map Prod.fst).Nodup) :
    columnWordWeight (fun (_ : X) e => act e.1) x l =
      ∏ p ∈ (l.map Prod.fst).toFinset, act p := by
  induction l generalizing x with
  | nil => simp [columnWordWeight]
  | cons e l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.toFinset_cons,Finset.prod_insert (by simpa using hn)]
    exact congrArg (act e.1 * ·) (ih e.2.1 ht)

variable {n : Side} {G : Gauge}

/-- The actual total expansion weight of open-strip connections is
bounded by the exponentially tilted column recursion. The only
required plaquettes are those of the selected loop-erased witness. -/
theorem wilson_open_strip_column_charge
    (a : Axis) (hn : 2 ≤ n.val) (β : ℝ) (U V : Config G n)
    (color : Edge (Site n) → Bool) (C : Finset (Face (Per n)))
    (openFaces : ∀ p ∈ C, (p.1 a).val+1 < n.val)
    (left right : Finset (Edge (Site n))) (L : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (height : Edge (Site n) → ℝ)
    (distance : ∀ e ∈ left, ∀ v ∈ right, L ≤ height v - height e) :
    let X := fixT (continuumTemporalForest a hn).T U
    let Y := fixT (continuumTemporalForest a hn).T V
    let support := unmatchedPlaquetteSupport X Y
    let moves := continuumColumnMoves a support C
    let weight := fun (_ : Edge (Site n)) (e : Face (Per n) × Edge (Site n) × Option Bool) =>
      wilsonContactActivation β X Y color e.1
    let N := Fintype.card (Face (Per n))
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => ∃ v ∈ right, Reached support (A ∩ C) left v),
      expansionWeight (pairedPlaquetteWeight β X Y) (pairedPlaquetteCommon β X Y)
        Finset.univ A color) ≤
      (∑ e ∈ left, Real.exp (-s*L) * columnRouteMass moves (columnTilt height s weight) N e none) *
        ∏ p, pairedPlaquetteWeight β X Y p color := by
  intro X Y support moves weight N
  let all := (Finset.univ : Finset (Face (Per n)))
  let w := pairedPlaquetteWeight β X Y
  let b := pairedPlaquetteCommon β X Y
  let g := fun A => expansionWeight w b all A color
  let prodW := ∏ p ∈ all, w p color
  let words := fun e => (columnWords moves N e none).filter fun l =>
    (l.map Prod.fst).Nodup ∧ L ≤ height (columnWordEnd e l) - height e
  let family := fun (l : List (Face (Per n) × Edge (Site n) × Option Bool)) =>
    all.powerset.filter fun A => (l.map Prod.fst).toFinset ⊆ A
  have nn (A) : 0 ≤ g A :=
    expansionWeight_nonneg w b all A color (paired_common_nonnegative β X Y)
      (fun p => paired_common_le β X Y p color)
  have nonneg (x : Edge (Site n)) (e : Face (Per n) × Edge (Site n) × Option Bool) :
      0 ≤ weight x e := wilson_contact_activation_nonneg β X Y color e.1
  have prodNonneg : 0 ≤ prodW := Finset.prod_nonneg fun p _ => (Real.exp_pos _).le
  have incl : all.powerset.filter (fun A => ∃ v ∈ right, Reached support (A ∩ C) left v)
      ⊆ left.biUnion (fun e => (words e).biUnion family) := by
    intro A hA
    obtain ⟨ha,v,hv,r⟩ := Finset.mem_filter.mp hA
    obtain ⟨e,he,l,nd,walk⟩ := continuum_reached_column_walk a hn U V (A ∩ C)
      (fun p hp => openFaces p (Finset.mem_inter.mp hp).2) left v r
    have mono (x : Edge (Site n)) : continuumColumnMoves a support (A ∩ C) x ⊆ moves x := by
      intro k hk
      obtain ⟨p,hp,hk⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨hp,hxp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).2,hxp⟩,hk⟩
    have subA : l.toFinset ⊆ A := by
      intro p hp
      apply column_walk_faces (fun j => j ∈ A) (moves := continuumColumnMoves a support (A ∩ C)) _ walk
        p (List.mem_toFinset.mp hp)
      intro x k mk
      obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp mk
      obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hm
      have eq' := congrArg Prod.fst eq
      exact eq' ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp hj).1).1
    have len : l.length ≤ N := by
      rw [← List.toFinset_card_of_nodup nd]
      exact Finset.card_le_card (Finset.subset_univ _)
    obtain ⟨l',hm,eq,ending⟩ := column_walk_mem_words mono walk N len
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr
      ⟨l',Finset.mem_filter.mpr ⟨hm,by rw [eq,ending]; exact ⟨nd,distance e he v hv⟩⟩,
       Finset.mem_filter.mpr ⟨ha,by rw [eq]; exact subA⟩⟩⟩
  have one (e : Edge (Site n)) (l : List (Face (Per n) × Edge (Site n) × Option Bool))
      (nd : (l.map Prod.fst).Nodup) :
      (∑ A ∈ family l, g A) = columnWordWeight weight e l * prodW := by
    let S := (l.map Prod.fst).toFinset
    change (∑ A ∈ all.powerset.filter (fun A => S ⊆ A),
      expansionWeight w b all A color) = _
    rw [required_interaction_weight w b all S (Finset.subset_univ _) color]
    have factor (p : Face (Per n)) : w p color - b p =
        wilsonContactActivation β X Y color p * w p color := by
      unfold wilsonContactActivation
      exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
    rw [show columnWordWeight weight e l = ∏ p ∈ S, wilsonContactActivation β X Y color p
      by
        dsimp only [weight,S]
        exact column_face_product (wilsonContactActivation β X Y color) e l nd]
    simp_rw [factor,Finset.prod_mul_distrib,mul_assoc]
    congr 1
    rw [mul_comm,Finset.prod_sdiff (Finset.subset_univ _)]
  calc
    _ ≤ ∑ A ∈ left.biUnion (fun e => (words e).biUnion family), g A :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (fun A _ _ => nn A)
    _ ≤ ∑ e ∈ left, ∑ A ∈ (words e).biUnion family, g A :=
      PisotSpec.UnmatchedDecay.sum_biUnion_le left _ g nn
    _ ≤ ∑ e ∈ left, (∑ l ∈ words e, columnWordWeight weight e l) * prodW := by
      apply Finset.sum_le_sum
      intro e _
      refine (PisotSpec.UnmatchedDecay.sum_biUnion_le (words e) family g nn).trans_eq ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l hl => one e l (Finset.mem_filter.mp hl).2.1
    _ ≤ _ := by
      change _ ≤ (∑ e ∈ left, _) * prodW
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (column_distant_word_sum_le moves weight nonneg height hs
        L N e none (words e) (Finset.filter_subset _ _) (fun l hl => (Finset.mem_filter.mp hl).2.2))
        prodNonneg


/-- A crossing of the deleted time seam starts at one of the two
boundary layers of the open strip. Spatial faces based at the top
layer are also accounted for by that boundary. -/
theorem continuum_seam_face_link
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (seam : ¬ (p.1 a).val + 1 < n.val) (e : Edge (Site n))
    (he : e ∈ plaquetteSupport p) :
    (e.1 a).val = 0 ∨ (e.1 a).val + 1 = n.val := by
  have top : (p.1 a).val + 1 = n.val := by
    have lt := (p.1 a).val_lt
    omega
  have shifted (j : Axis) :
      ((p.1 + step j : Site n) a).val = 0 ∨
      ((p.1 + step j : Site n) a).val + 1 = n.val := by
    by_cases h : j = a
    · subst j
      left
      rw [TorusPlaquetteOrder.next_val hn,top,Nat.mod_self]
    · right
      rw [TorusPlaquetteOrder.next_other _ (fun eq => h eq.symm),top]
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  fin_cases k
  · change ((flink p 0).1 a).val = 0 ∨ ((flink p 0).1 a).val + 1 = n.val
    rw [h₀]
    exact Or.inr top
  · change ((flink p 1).1 a).val = 0 ∨ ((flink p 1).1 a).val + 1 = n.val
    rw [h₁]
    exact shifted _
  · change ((flink p 2).1 a).val = 0 ∨ ((flink p 2).1 a).val + 1 = n.val
    rw [h₂]
    exact shifted _
  · change ((flink p 3).1 a).val = 0 ∨ ((flink p 3).1 a).val + 1 = n.val
    rw [h₃]
    exact Or.inr top

def continuumOpenFaces (n : Side) (a : Axis) : Finset (Face (Per n)) :=
  Finset.univ.filter fun p => (p.1 a).val + 1 < n.val

def continuumSeamLinks (n : Side) (a : Axis) : Finset (Edge (Site n)) :=
  Finset.univ.filter fun e => (e.1 a).val = 0 ∨ (e.1 a).val + 1 = n.val

/-- First exit from the open strip. A route that uses the seam has
already reached a boundary layer using only open-strip faces. -/
theorem continuum_reached_strip_or_seam
    (a : Axis) (hn : 2 ≤ n.val) (U V : Config G n)
    (A : Finset (Face (Per n))) (left : Finset (Edge (Site n))) {v : Edge (Site n)}
    (reach : Reached (unmatchedPlaquetteSupport U V) A left v) :
    let support := unmatchedPlaquetteSupport U V
    let C := continuumOpenFaces n a
    Reached support (A ∩ C) left v ∨
      ∃ e ∈ continuumSeamLinks n a, Reached support (A ∩ C) left e := by
  induction reach with
  | seed hv => exact Or.inl (.seed hv)
  | @cross p u v hp hu hv _ ih =>
    rcases ih with r | h
    · by_cases inside : (p.1 a).val + 1 < n.val
      · exact Or.inl (.cross (Finset.mem_inter.mpr
          ⟨hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩⟩) hu hv r)
      · have edge := continuum_seam_face_link a hn p inside u (Finset.mem_filter.mp hu).1
        exact Or.inr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,r⟩
    · exact Or.inr h


/-- The connected expansion on the torus pays for reaching the
readout or for reaching a boundary layer before crossing the seam.
The two height orientations use the same indexed column moves. -/
theorem wilson_torus_column_charge
    (a : Axis) (hn : 2 ≤ n.val) (β : ℝ) (U V : Config G n) (color : Edge (Site n) → Bool)
    (left right : Finset (Edge (Site n))) (L : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (low : ∀ e ∈ left, L ≤ ((e.1 a).val : ℝ))
    (high : ∀ e ∈ left, ((e.1 a).val : ℝ) + L ≤ (n.val : ℝ)-1)
    (far : ∀ e ∈ left, ∀ v ∈ right, ((e.1 a).val : ℝ) + L ≤ ((v.1 a).val : ℝ)) :
    let X := fixT (continuumTemporalForest a hn).T U
    let Y := fixT (continuumTemporalForest a hn).T V
    let support := unmatchedPlaquetteSupport X Y
    let moves := continuumColumnMoves a support (continuumOpenFaces n a)
    let weight := fun (_ : Edge (Site n)) (e : Face (Per n) × Edge (Site n) × Option Bool) =>
      wilsonContactActivation β X Y color e.1
    let N := Fintype.card (Face (Per n))
    let height := fun e : Edge (Site n) => ((e.1 a).val : ℝ)
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => ∃ v ∈ right, Reached support A left v),
      expansionWeight (pairedPlaquetteWeight β X Y) (pairedPlaquetteCommon β X Y)
        Finset.univ A color) ≤
      (∑ e ∈ left, Real.exp (-s*L) * (columnRouteMass moves (columnTilt height s weight) N e none +
        columnRouteMass moves (columnTilt (fun v => -height v) s weight) N e none)) *
        ∏ p, pairedPlaquetteWeight β X Y p color := by
  intro X Y support moves weight N height
  let C := continuumOpenFaces n a
  let upper := right ∪ Finset.univ.filter (fun e : Edge (Site n) => (e.1 a).val+1 = n.val)
  let lower := Finset.univ.filter (fun e : Edge (Site n) => (e.1 a).val = 0)
  let all := (Finset.univ : Finset (Face (Per n)))
  let w := pairedPlaquetteWeight β X Y
  let b := pairedPlaquetteCommon β X Y
  let eweight := fun A => expansionWeight w b all A color
  let event := fun P : Finset (Edge (Site n)) =>
    all.powerset.filter fun A => ∃ v ∈ P, Reached support (A ∩ C) left v
  have nn (A) : 0 ≤ eweight A :=
    expansionWeight_nonneg w b all A color (paired_common_nonnegative β X Y)
      (fun p => paired_common_le β X Y p color)
  have sub : all.powerset.filter (fun A => ∃ v ∈ right, Reached support A left v) ⊆
      event upper ∪ event lower := by
    intro A ha
    obtain ⟨hA,v,hv,r⟩ := Finset.mem_filter.mp ha
    rcases continuum_reached_strip_or_seam a hn X Y A left r with h | ⟨e,he,h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hA,v,Finset.mem_union_left _ hv,h⟩)
    · rcases (Finset.mem_filter.mp he).2 with bottom | top
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hA,e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bottom⟩,h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hA,e,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,top⟩),h⟩)
  have upDist (e) (he : e ∈ left) (v) (hv : v ∈ upper) : L ≤ height v - height e := by
    rcases Finset.mem_union.mp hv with hr | htop
    · change L ≤ ((v.1 a).val : ℝ) - ((e.1 a).val : ℝ)
      linarith only [far e he v hr]
    · have top : (v.1 a).val+1 = n.val := (Finset.mem_filter.mp htop).2
      have rt : ((v.1 a).val : ℝ) + 1 = n.val := by exact_mod_cast top
      change L ≤ ((v.1 a).val : ℝ) - ((e.1 a).val : ℝ)
      linarith only [high e he,rt]
  have downDist (e) (he : e ∈ left) (v) (hv : v ∈ lower) : L ≤ -height v - (-height e) := by
    have bottom : (v.1 a).val = 0 := (Finset.mem_filter.mp hv).2
    change L ≤ -((v.1 a).val : ℝ) - (-((e.1 a).val : ℝ))
    rw [bottom, Nat.cast_zero]
    linarith only [low e he]
  have openC (p) (hp : p ∈ C) : (p.1 a).val+1 < n.val := (Finset.mem_filter.mp hp).2
  have u := wilson_open_strip_column_charge a hn β U V color C openC left upper L hs height upDist
  have d := wilson_open_strip_column_charge a hn β U V color C openC left lower L hs
    (fun v => -height v) downDist
  calc
    _ ≤ ∑ A ∈ event upper ∪ event lower, eweight A :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => nn A)
    _ ≤ (∑ A ∈ event upper, eweight A) + ∑ A ∈ event lower, eweight A :=
      by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun A _ => nn A)
    _ ≤ _ := by
      refine (add_le_add u d).trans_eq ?_
      rw [← add_mul,← Finset.sum_add_distrib]
      simp_rw [mul_add]
      rfl


theorem column_route_mass_mono {X I : Type*} (moves more : X → Finset (I × X × Option Bool))
    (sub : ∀ x, moves x ⊆ more x) (w : X → I × X × Option Bool → ℝ)
    (nn : ∀ x e, 0 ≤ w x e) (N : ℕ) (x : X) (last : Option Bool) :
    columnRouteMass moves w N x last ≤ columnRouteMass more w N x last := by
  have massNonneg (N : ℕ) (x : X) (last : Option Bool) :
      0 ≤ columnRouteMass more w N x last := by
    induction N generalizing x last with
    | zero => exact zero_le_one
    | succ N ih =>
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun p _ => mul_nonneg (nn _ _) (ih _ _))
  induction N generalizing x last with
  | zero => exact le_rfl
  | succ N ih =>
    simp only [columnRouteMass]
    apply add_le_add_right
    refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _ _) (nn _ _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (sub _))
      (fun e _ _ => mul_nonneg (nn _ _) (massNonneg _ _ _))

def continuumGeometricMoves (a : Axis) (hn : 2 ≤ n.val) :
    Edge (Site n) → Finset (Face (Per n) × Edge (Site n) × Option Bool) :=
  continuumColumnMoves a (fun p => plaquetteSupport p \ (continuumTemporalForest a hn).T)
    (continuumOpenFaces n a)

theorem continuum_column_moves_le_geometric (a : Axis) (hn : 2 ≤ n.val)
    (U V : Config G n) (x : Edge (Site n)) :
    continuumColumnMoves a (unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V)) (continuumOpenFaces n a) x ⊆
      continuumGeometricMoves a hn x := by
  have sub (p : Face (Per n)) :
      unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
        (fixT (continuumTemporalForest a hn).T V) p ⊆
        plaquetteSupport p \ (continuumTemporalForest a hn).T := by
    intro e he
    obtain ⟨h,ne⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨h,fun tree => ne (by simp [fixT,tree])⟩
  intro k hk
  obtain ⟨hp,hx,hd,ne,dir⟩ := (mem_continuum_column_moves a _ _ x k).mp hk
  exact (mem_continuum_column_moves a _ _ x k).mpr ⟨hp,sub _ hx,sub _ hd,ne,dir⟩

/-- A fixed route geometry makes the weighted column sum continuous
in the replica variables. The activation factors are still evaluated
on the actual gauge-fixed pair. -/
def wilsonColumnBudget (a : Axis) (hn : 2 ≤ n.val) (β s : ℝ)
    (left : Finset (Edge (Site n))) (X Y : Config G n) (color : Edge (Site n) → Bool) : ℝ :=
  let moves := continuumGeometricMoves a hn
  let weight := fun (_ : Edge (Site n)) (e : Face (Per n) × Edge (Site n) × Option Bool) =>
    wilsonContactActivation β X Y color e.1
  let N := Fintype.card (Face (Per n))
  let height := fun e : Edge (Site n) => ((e.1 a).val : ℝ)
  ∑ e ∈ left, (columnRouteMass moves (columnTilt height s weight) N e none +
    columnRouteMass moves (columnTilt (fun v => -height v) s weight) N e none)

theorem wilson_torus_column_budget (a : Axis) (hn : 2 ≤ n.val) (β : ℝ) (U V : Config G n)
    (color : Edge (Site n) → Bool) (left right : Finset (Edge (Site n))) (L : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (low : ∀ e ∈ left, L ≤ ((e.1 a).val : ℝ))
    (high : ∀ e ∈ left, ((e.1 a).val : ℝ) + L ≤ (n.val : ℝ)-1)
    (far : ∀ e ∈ left, ∀ v ∈ right, ((e.1 a).val : ℝ) + L ≤ ((v.1 a).val : ℝ)) :
    let X := fixT (continuumTemporalForest a hn).T U
    let Y := fixT (continuumTemporalForest a hn).T V
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport X Y) A left v),
      expansionWeight (pairedPlaquetteWeight β X Y) (pairedPlaquetteCommon β X Y)
        Finset.univ A color) ≤
      Real.exp (-s*L) * wilsonColumnBudget a hn β s left X Y color *
        ∏ p, pairedPlaquetteWeight β X Y p color := by
  intro X Y
  refine (wilson_torus_column_charge a hn β U V color left right L hs low high far).trans ?_
  dsimp only [wilsonColumnBudget]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add <;>
    apply column_route_mass_mono _ _ (continuum_column_moves_le_geometric a hn U V) <;>
    intro x k <;>
    exact mul_nonneg (wilson_contact_activation_nonneg β X Y color k.1) (Real.exp_pos _).le

end
end Foundations.Substitutions.WilsonTick.Orient

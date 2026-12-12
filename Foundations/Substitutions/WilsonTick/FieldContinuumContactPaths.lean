import Foundations.Substitutions.WilsonTick.FieldContinuumTimeWindows
import Foundations.Substitutions.WilsonTick.FieldContinuumThermalContacts
import Foundations.Substitutions.Dynamics.UnmatchedDecay

/-! Wilson contact routes, with loops erased before counting the
possible certificates of a long connection. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open YM YM.Lattice YM.Wilson Finset
open Foundations.Spectral.ReplicaCluster

noncomputable section

variable {n : Side} {G : Gauge}

inductive ContactRoute {V I : Type*} (support : I → Finset V) (A : Finset I) :
    V → V → List I → Prop where
  | nil (u : V) : ContactRoute support A u u []
  | cons {u w v : V} {i : I} {tail : List I} :
      i ∈ A → u ∈ support i → w ∈ support i →
      ContactRoute support A w v tail → ContactRoute support A u v (i :: tail)

private theorem ContactRoute.append_contact {V I : Type*}
    {support : I → Finset V} {A : Finset I} {u v w : V} {l : List I}
    (r : ContactRoute support A u v l) {i : I} (hi : i ∈ A) (hv : v ∈ support i)
    (hw : w ∈ support i) : ContactRoute support A u w (l ++ [i]) := by
  induction r with
  | nil => exact .cons hi hv hw (.nil _)
  | cons a b c _ ih => exact .cons a b c (ih hv)

private theorem ContactRoute.after_contact {V I : Type*}
    {support : I → Finset V} {A : Finset I} {u v : V} {l : List I}
    (r : ContactRoute support A u v l) (hd : l.Nodup) {i : I} (hi : i ∈ l) :
    ∃ w tail, w ∈ support i ∧ ContactRoute support A w v tail ∧ tail.Nodup ∧ i ∉ tail := by
  induction r with
  | nil => simp at hi
  | @cons x w y j tail _ _ hw r ih =>
    have hn := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with h | h
    · subst j
      exact ⟨w,tail,hw,r,hn.2,hn.1⟩
    · exact ih hn.2 h

private theorem ContactRoute.erase_loops {V I : Type*}
    {support : I → Finset V} {A : Finset I} {u v : V} {l : List I}
    (r : ContactRoute support A u v l) :
    ∃ l', ContactRoute support A u v l' ∧ l'.Nodup := by
  classical
  induction r with
  | nil => exact ⟨[],.nil _,List.nodup_nil⟩
  | @cons x w y i tail hi hx _ r ih =>
    obtain ⟨l',r',nd⟩ := ih
    by_cases hm : i ∈ l'
    · obtain ⟨z,t,hz,rt,nt,hnot⟩ := r'.after_contact nd hm
      exact ⟨i::t,.cons hi hx hz rt,List.nodup_cons.mpr ⟨hnot,nt⟩⟩
    · exact ⟨i::l',.cons hi hx (by assumption) r',List.nodup_cons.mpr ⟨hm,nd⟩⟩

private theorem reached_contact_route {V I : Type*} [DecidableEq V] [DecidableEq I]
    {support : I → Finset V} {A : Finset I} {left : Finset V} {v : V}
    (reach : Reached support A left v) :
    ∃ u ∈ left, ∃ l, ContactRoute support A u v l := by
  induction reach with
  | seed hu => exact ⟨_,hu,[],.nil _⟩
  | cross hi hu hv _ ih =>
    obtain ⟨u,hu',l,lr⟩ := ih
    exact ⟨u,hu',_,lr.append_contact hi hu hv⟩

/-- A reached link has a route that uses each face at most once. -/
theorem reached_simple_contact_route {V I : Type*} [DecidableEq V] [DecidableEq I]
    {support : I → Finset V} {A : Finset I} {left : Finset V} {v : V}
    (reach : Reached support A left v) :
    ∃ u ∈ left, ∃ l, ContactRoute support A u v l ∧ l.Nodup := by
  obtain ⟨u,hu,l,route⟩ := reached_contact_route reach
  obtain ⟨l',route',nd⟩ := route.erase_loops
  exact ⟨u,hu,l',route',nd⟩

/-- The native address of an incident plaquette is a transverse
direction and a side of the read link. -/
theorem wilson_through_address (e : Edge (Site n)) (p : Face (Per n)) (hp : p ∈ through e) :
    ∃ j : {j : Axis // j ≠ e.2}, ∃ side : Bool,
      (e.1 - (if side then step j.val else 0), PlaqAxes.ordered e.2 j.val j.property.symm) = p := by
  classical
  have ht := pos_spec e p hp
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  have axes : p.2.val.1 < p.2.val.2 := p.2.property
  generalize pos e p = k at ht
  fin_cases k
  · change flink p (0 : Fin 4) = e at ht
    have ee := ht.symm.trans h₀
    clear ht hp
    subst e
    refine ⟨⟨p.2.val.2,axes.ne.symm⟩,false,?_⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [PlaqAxes.ordered, axes.le]
  · change flink p (1 : Fin 4) = e at ht
    have ee := ht.symm.trans h₁
    clear ht hp
    subst e
    refine ⟨⟨p.2.val.1,axes.ne⟩,true,?_⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [PlaqAxes.ordered, axes.le]
  · change flink p (2 : Fin 4) = e at ht
    have ee := ht.symm.trans h₂
    clear ht hp
    subst e
    refine ⟨⟨p.2.val.2,axes.ne.symm⟩,true,?_⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [PlaqAxes.ordered, axes.le]
  · change flink p (3 : Fin 4) = e at ht
    have ee := ht.symm.trans h₃
    clear ht hp
    subst e
    refine ⟨⟨p.2.val.1,axes.ne⟩,false,?_⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [PlaqAxes.ordered, axes.le]

/-- Each incident face is determined by the transverse axis and
whether the link is the near or the far side of that face. -/
theorem wilson_through_card_six (e : Edge (Site n)) : (through e).card ≤ 6 := by
  classical
  let f := fun y : {j : Axis // j ≠ e.2} × Bool =>
    (e.1 - (if y.2 then step y.1.val else 0), PlaqAxes.ordered e.2 y.1.val y.1.property.symm)
  have sub : through e ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨j,side,eq⟩ := wilson_through_address e p hp
    exact Finset.mem_image.mpr ⟨(j,side),Finset.mem_univ _,eq⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod]
  have hr : Fintype.card {j : Axis // j ≠ e.2} = 3 := by
    rw [Fintype.card_subtype_compl (fun j : Axis => j = e.2), Fintype.card_subtype_eq]
    decide
  rw [hr]
  decide

/-- The next distinct plaquette can touch any of the four links on
this face. The current face already occupies one of the six places
available at each link. -/
def wilsonNextContact (p : Face (Per n)) : Finset (Face (Per n)) :=
  (plaquetteSupport p).biUnion fun e => (through e).erase p

theorem wilson_next_contact_card (p : Face (Per n)) :
    (wilsonNextContact p).card ≤ 20 := by
  have h₁ : (plaquetteSupport p).card ≤ 4 := by
    unfold plaquetteSupport
    exact Finset.card_image_le.trans (by simp)
  have h₂ := Finset.card_biUnion_le_card_mul (plaquetteSupport p)
    (fun e => (through e).erase p) 5 (fun e he => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      have mem : p ∈ through e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩
      rw [Finset.card_erase_of_mem mem]
      have h := wilson_through_card_six e
      omega)
  exact h₂.trans (by omega)

private theorem through_mem_of_support {e : Edge (Site n)} {p : Face (Per n)}
    (h : e ∈ plaquetteSupport p) : p ∈ through e := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩

/-- Finite words of adjacent plaquettes, enumerated from a fixed set of
first faces. Only the degree of a face enters the branching bound. -/
def wilsonContactWords (S : Finset (Face (Per n))) : ℕ → Finset (List (Face (Per n)))
  | 0 => {[]}
  | m+1 => S.biUnion fun p => (wilsonContactWords (wilsonNextContact p) m).image (List.cons p)

private theorem contact_words_mono {S T : Finset (Face (Per n))} (h : S ⊆ T) (m : ℕ) :
    wilsonContactWords S m ⊆ wilsonContactWords T m := by
  cases m with
  | zero => exact Finset.Subset.rfl
  | succ m =>
    intro l hl
    have hh := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,hl⟩ := hh
    exact Finset.mem_biUnion.mpr ⟨p,h hp,hl⟩

theorem wilson_contact_words_card (m : ℕ) (S : Finset (Face (Per n))) :
    (wilsonContactWords S (m+1)).card ≤ S.card * 20^m := by
  induction m generalizing S with
  | zero =>
    unfold wilsonContactWords
    simpa [wilsonContactWords] using Finset.card_biUnion_le_card_mul S (fun p => ({[]} : Finset (List (Face (Per n)))).image
      (List.cons p)) 1 (fun p _ => by simp)
  | succ m ih =>
    unfold wilsonContactWords
    refine Finset.card_biUnion_le_card_mul S _ _ (fun p _ => Finset.card_image_le.trans ?_)
    rw [pow_succ, mul_comm (20^m)]
    exact (ih _).trans (Nat.mul_le_mul_right _ (wilson_next_contact_card p))

private theorem contact_words_erase {S : Finset (Face (Per n))} {p : Face (Per n)}
    {m : ℕ} {l : List (Face (Per n))}
    (hl : l ∈ wilsonContactWords S m) (hn : p ∉ l) :
    l ∈ wilsonContactWords (S.erase p) m := by
  classical
  cases m with
  | zero => exact hl
  | succ m =>
    obtain ⟨q,hq,hl⟩ := Finset.mem_biUnion.mp hl
    have ne : q ≠ p := by
      intro he
      obtain ⟨tail,_,rfl⟩ := Finset.mem_image.mp hl
      exact hn (by simp [he])
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_erase.mpr ⟨ne,hq⟩,hl⟩

private theorem ContactRoute.mem_contact_words
    {support : Face (Per n) → Finset (Edge (Site n))}
    (sub : ∀ p, support p ⊆ plaquetteSupport p)
    {A : Finset (Face (Per n))} {u v : Edge (Site n)} {l : List (Face (Per n))}
    (route : ContactRoute support A u v l) (nd : l.Nodup) :
    l ∈ wilsonContactWords (through u) l.length := by
  induction route with
  | nil => simp [wilsonContactWords]
  | @cons x y z p tail hp hx hy _ ih =>
    have hnd := List.nodup_cons.mp nd
    have hs : (through y).erase p ⊆ wilsonNextContact p := fun f hf =>
      Finset.mem_biUnion.mpr ⟨y,sub p hy,hf⟩
    exact Finset.mem_biUnion.mpr ⟨p,through_mem_of_support (sub p hx),
      Finset.mem_image.mpr ⟨tail,contact_words_mono hs tail.length
        (contact_words_erase (ih hnd.2) hnd.1),rfl⟩⟩

private theorem ContactRoute.all_active {V I : Type*}
    {support : I → Finset V} {A : Finset I} {u v : V} {l : List I}
    (route : ContactRoute support A u v l) : ∀ i ∈ l, i ∈ A := by
  induction route with
  | nil => simp
  | cons hi _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact hi
    · exact ih j h

private theorem ContactRoute.depth_bound {V I : Type*}
    {support : I → Finset V} {A : Finset I} {u v : V} {l : List I}
    (route : ContactRoute support A u v l) (depth : V → ℕ)
    (width : ∀ i ∈ A, ∀ x ∈ support i, ∀ y ∈ support i, depth y ≤ depth x + 1) :
    depth v ≤ depth u + l.length := by
  induction route with
  | nil => simp
  | cons hi hx hy _ ih => have h := width _ hi _ hx _ hy; simp only [List.length_cons]; omega

/-- Every active connection has a certificate with distinct faces.
The certificate starts on a face read by the initial support and its
length dominates the cyclic temporal depth traversed. -/
theorem wilson_reached_simple_contact_word (a : Axis) (origin : Per n) (k : ℕ)
    (U V : Config G n) (A : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (reach : Reached (unmatchedPlaquetteSupport U V) A left v) :
    ∃ l : List (Face (Per n)),
      l ∈ wilsonContactWords (patchFaces left) l.length ∧
      l.Nodup ∧ (∀ p ∈ l, p ∈ A) ∧ wilsonTimeDepth a origin v - k ≤ l.length := by
  obtain ⟨u,hu,l,path⟩ := reached_contact_route reach
  obtain ⟨w,route,nd⟩ := path.erase_loops
  have hs (p : Face (Per n)) : unmatchedPlaquetteSupport U V p ⊆ plaquetteSupport p :=
    Finset.filter_subset _ _
  have hfirst : through u ⊆ patchFaces left := fun p hp => Finset.mem_biUnion.mpr ⟨u,hu,hp⟩
  have hd := route.depth_bound (wilsonTimeDepth a origin) (fun p _ e he d hd =>
    wilson_plaquette_depth_width a origin p e d (hs p he) (hs p hd))
  refine ⟨w,contact_words_mono hfirst w.length (route.mem_contact_words hs nd), nd,
    route.all_active, ?_⟩
  have h := initial u hu
  omega

private theorem contact_words_take {N m : ℕ} (h : m ≤ N)
    {S : Finset (Face (Per n))} {l : List (Face (Per n))}
    (hl : l ∈ wilsonContactWords S N) : l.take m ∈ wilsonContactWords S m := by
  induction N generalizing m S l with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst m
      simp [wilsonContactWords]
  | succ N ih =>
      cases m with
      | zero => simp [wilsonContactWords]
      | succ m =>
        obtain ⟨p,hp,himage⟩ := Finset.mem_biUnion.mp hl
        obtain ⟨t,ht,hEq⟩ := Finset.mem_image.mp himage
        subst l
        exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr
          ⟨t.take m,ih (Nat.le_of_succ_le_succ h) ht, rfl⟩⟩

/-- Possible prefixes of a surviving route, with both repeated faces
and charges outside the specified contact set removed. -/
def wilsonChargedContactWords (C : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (L : ℕ) : Finset (List (Face (Per n))) := by
  classical
  exact (wilsonContactWords (patchFaces left) L).filter
    (fun l => l.length = L ∧ l.Nodup ∧ l.toFinset ⊆ C)

theorem wilson_reached_charged_prefix (a : Axis) (origin : Per n) (k L : ℕ)
    (U V : Config G n) (A C : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (reach : Reached (unmatchedPlaquetteSupport U V) (A ∩ C) left v)
    (distance : L ≤ wilsonTimeDepth a origin v - k) :
    ∃ w ∈ wilsonChargedContactWords C left L, w.toFinset ⊆ A := by
  classical
  obtain ⟨l,hl,nd,act,dep⟩ := wilson_reached_simple_contact_word a origin k U V (A ∩ C) left initial reach
  have hlen := distance.trans dep
  have sub : ∀ p ∈ (l.take L).toFinset, p ∈ A ∩ C :=
    fun p hp => act p (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  refine ⟨l.take L, Finset.mem_filter.mpr ⟨contact_words_take hlen hl, ?_⟩,
    fun p hp => (Finset.mem_inter.mp (sub p hp)).1⟩
  exact ⟨by simp [List.length_take, min_eq_left hlen], (List.take_sublist _ _).nodup nd,
    fun p hp => (Finset.mem_inter.mp (sub p hp)).2⟩

/-- The fraction of the local Wilson weight assigned to its active
interaction. It is evaluated on the original pair and coloring. -/
def wilsonContactActivation (β : ℝ) (U V : Config G n) (color : Edge (Site n) → Bool)
    (p : Face (Per n)) : ℝ :=
  (pairedPlaquetteWeight β U V p color - pairedPlaquetteCommon β U V p) /
    pairedPlaquetteWeight β U V p color

theorem wilson_contact_activation_nonneg (β : ℝ) (U V : Config G n)
    (color : Edge (Site n) → Bool) (p : Face (Per n)) :
    0 ≤ wilsonContactActivation β U V color p :=
  div_nonneg (sub_nonneg.mpr (paired_common_le β U V p color)) (Real.exp_pos _).le

open Classical in
/-- The Wilson route sum. Each certificate is charged the product of
its actual activation fractions, including mixed contact types. The
weighted union estimate is the one from Pisot unmatched decay. -/
theorem wilson_reached_support_weight_by_contact_words (a : Axis) (origin : Per n) (k L : ℕ)
    (β : ℝ) (U V : Config G n) (color : Edge (Site n) → Bool)
    (C : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (right : Finset (Edge (Site n))) (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k) :
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport U V) (A ∩ C) left v),
      expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
        Finset.univ A color) ≤
      (∑ l ∈ wilsonChargedContactWords C left L, ∏ p ∈ l.toFinset, wilsonContactActivation β U V color p) *
        ∏ p, pairedPlaquetteWeight β U V p color := by
  classical
  let W := wilsonChargedContactWords C left L
  let s := (Finset.univ : Finset (Face (Per n)))
  let w := pairedPlaquetteWeight β U V
  let b := pairedPlaquetteCommon β U V
  let g := fun A => expansionWeight w b s A color
  let family := fun l : List (Face (Per n)) => s.powerset.filter (fun A => l.toFinset ⊆ A)
  have nn (A) : 0 ≤ g A :=
    expansionWeight_nonneg w b s A color (paired_common_nonnegative β U V)
      (fun p => paired_common_le β U V p color)
  have incl : s.powerset.filter (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport U V) (A ∩ C) left v)
      ⊆ W.biUnion family := by
    intro A hA
    obtain ⟨v,hv,reached⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨l,hl,hsub⟩ := wilson_reached_charged_prefix a origin k L U V A C left initial
      reached (distance v hv)
    exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,hsub⟩⟩

  have one (l : List (Face (Per n))) :
      ∑ A ∈ family l, g A =
        (∏ p ∈ l.toFinset, wilsonContactActivation β U V color p) * ∏ p, w p color := by
    unfold family g
    rw [required_interaction_weight w b s l.toFinset (Finset.subset_univ _) color]
    have e (p : Face (Per n)) :
        w p color - b p = wilsonContactActivation β U V color p * w p color := by
      unfold wilsonContactActivation
      exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
    simp_rw [e]
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    change (∏ p ∈ l.toFinset, w p color) * (∏ p ∈ s \ l.toFinset, w p color) =
      ∏ p ∈ s, w p color
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ l.toFinset)]
  calc
    _ ≤ ∑ A ∈ W.biUnion family, g A := Finset.sum_le_sum_of_subset_of_nonneg incl (fun A _ _ => nn A)
    _ ≤ ∑ l ∈ W, ∑ A ∈ family l, g A := PisotSpec.UnmatchedDecay.sum_biUnion_le W family g nn
    _ = _ := by simp_rw [one, ← Finset.sum_mul]; rfl


open Classical in
theorem wilson_reached_weight_by_contact_words (a : Axis) (origin : Per n) (k L : ℕ)
    (β : ℝ) (U V : Config G n) (color : Edge (Site n) → Bool)
    (C : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (distance : L ≤ wilsonTimeDepth a origin v - k) :
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => Reached (unmatchedPlaquetteSupport U V) (A ∩ C) left v),
      expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
        Finset.univ A color) ≤
      (∑ l ∈ wilsonChargedContactWords C left L, ∏ p ∈ l.toFinset, wilsonContactActivation β U V color p) *
        ∏ p, pairedPlaquetteWeight β U V p color := by
  simpa using wilson_reached_support_weight_by_contact_words a origin k L β U V color C left
    initial {v} (fun z hz => by simpa [Finset.mem_singleton.mp hz] using distance)

open Classical in
/-- Sum over the actual active expansions connecting the readout
through the designated capped contacts. Each certificate pays a
product of (L) activation factors. The Pisot weighted union bound
charges at most the number of bounded-branching prefix certificates. -/
theorem wilson_reached_charged_weight_bound (a : Axis) (origin : Per n) (k m : ℕ)
    (β q : ℝ) (hq : 0 ≤ q) (U V : Config G n) (color : Edge (Site n) → Bool)
    (C : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (distance : m+1 ≤ wilsonTimeDepth a origin v - k)
    (activation : ∀ p ∈ C, pairedPlaquetteWeight β U V p color -
      pairedPlaquetteCommon β U V p ≤ q * pairedPlaquetteWeight β U V p color) :
    (∑ A ∈ (Finset.univ : Finset (Face (Per n))).powerset.filter
        (fun A => Reached (unmatchedPlaquetteSupport U V) (A ∩ C) left v),
      expansionWeight (pairedPlaquetteWeight β U V) (pairedPlaquetteCommon β U V)
        Finset.univ A color) ≤
      ((patchFaces left).card : ℝ) * 20^m * q^(m+1) * ∏ p, pairedPlaquetteWeight β U V p color := by
  classical
  let W := wilsonChargedContactWords C left (m+1)
  let w := pairedPlaquetteWeight β U V
  have aBound (p : Face (Per n)) (hp : p ∈ C) : wilsonContactActivation β U V color p ≤ q := by
    unfold wilsonContactActivation
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (activation p hp)
  have count : (W.card : ℝ) ≤ ((patchFaces left).card : ℝ) * 20^m := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (wilson_contact_words_card m _)
  have word (l : List (Face (Per n))) (hl : l ∈ W) :
      ∏ p ∈ l.toFinset, wilsonContactActivation β U V color p ≤ q^(m+1) := by
    obtain ⟨len,nd,sub⟩ := (Finset.mem_filter.mp hl).2
    calc
      _ ≤ ∏ _ ∈ l.toFinset, q :=
        Finset.prod_le_prod (fun p _ => wilson_contact_activation_nonneg β U V color p)
          (fun p hp => aBound p (sub hp))
      _ = _ := by rw [Finset.prod_const, List.toFinset_card_of_nodup nd, len]
  have cost : (∑ l ∈ W, ∏ p ∈ l.toFinset, wilsonContactActivation β U V color p) ≤
      ((patchFaces left).card : ℝ) * 20^m * q^(m+1) := by
    calc
      _ ≤ ∑ _ ∈ W, q^(m+1) := Finset.sum_le_sum word
      _ = W.card * q^(m+1) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count (pow_nonneg hq _)
  exact (wilson_reached_weight_by_contact_words a origin k (m+1) β U V color C left initial
    distance).trans (mul_le_mul_of_nonneg_right cost (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))

/-- A pair of local readouts can correlate through the exchange
expansion only by paying the actual path-product sum. The sum here
uses every possible face, including mixed strong and weak routes. -/
theorem wilson_local_readout_contact_bound (a : Axis) (origin : Per n) (k L : ℕ)
    (β : ℝ) (U V : Config G n) (left right : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    (distance : ∀ v ∈ right, L ≤ wilsonTimeDepth a origin v - k)
    (f g : (Edge (Site n) → Bool) → ℝ)
    (hf : readsOn left f) (hg : readsOn right g)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (bf : ∀ η, |signedRead f η| ≤ F) (bg : ∀ η, |signedRead g η| ≤ H) :
    |∑ η : Edge (Site n) → Bool,
      (∏ p, pairedPlaquetteWeight β U V p η) * (signedRead f η * signedRead g η)| ≤
      (F * H) * ∑ η : Edge (Site n) → Bool,
        ((∑ l ∈ wilsonChargedContactWords Finset.univ left L,
          ∏ p ∈ l.toFinset, wilsonContactActivation β U V η p) *
          ∏ p, pairedPlaquetteWeight β U V p η) := by
  classical
  let s := (Finset.univ : Finset (Face (Per n)))
  let w := pairedPlaquetteWeight β U V
  let b := pairedPlaquetteCommon β U V
  let R := s.powerset.filter (fun A => ∃ v ∈ right, Reached (unmatchedPlaquetteSupport U V) A left v)
  let term := fun A η => expansionWeight w b s A η
  have nn (A) (η) : 0 ≤ term A η :=
    expansionWeight_nonneg w b s A η (paired_common_nonnegative β U V)
      (fun p => paired_common_le β U V p η)
  rw [reached_correlation (unmatchedPlaquetteSupport U V) w
    (pairedPlaquette_unmatched_local β U V) (pairedPlaquette_even β U V) b s left right hf hg]
  change |∑ A ∈ R, ∑ η, term A η * (signedRead f η * signedRead g η)| ≤ _
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro η _
  have first :
      |∑ A ∈ R, term A η * (signedRead f η * signedRead g η)| ≤
        (F * H) * ∑ A ∈ R, term A η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [abs_mul, abs_mul, abs_of_nonneg (nn A η), mul_comm (F*H)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (bf η) (bg η) (abs_nonneg _) hF) (nn A η)
  refine first.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hF hH))
  have h := wilson_reached_support_weight_by_contact_words a origin k L β U V η
    Finset.univ left initial right distance
  simpa only [Finset.inter_univ, R, s, term, w, b] using h


end
end Foundations.Substitutions.WilsonTick.Orient

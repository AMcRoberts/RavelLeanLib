import Foundations.Substitutions.WilsonTick.FieldContinuumRailTube
import Foundations.Substitutions.Dynamics.OrderedShiftTurns

/-! Bounded chronological spans of spatially short pieces of a
Pisot reference rail. These spans let a slice-independent frame use
short returns even when its two anchors occur at different slices. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators

private theorem rail_window_mem {g : Axis → List Axis} {d : Axis} {c : ℕ}
    (cpos : 0 < c) (cap : ∀ r, (g r).length ≤ c) (each : ∀ r, d ∈ g r)
    (V P W S : List Axis) (split : V.flatMap g = P ++ W ++ S) (long : 2*c ≤ W.length) :
    d ∈ W := by
  have fits : P.length+2*c ≤ (V.flatMap g).length := by
    rw [split]; simp only [List.length_append]; omega
  obtain ⟨j,hj,lo,hi⟩ := PisotSpec.OrderedShiftTurns.window_contains_block g V c P.length cpos cap fits
  let Q := (V.take j).flatMap g
  obtain ⟨k,hk,at_k⟩ := List.getElem_of_mem (each V[j])
  have start : V = V.take j ++ V[j] :: V.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]
  have parts : V.flatMap g = Q ++ g V[j] ++ (V.drop (j+1)).flatMap g := by
    conv_lhs => rw [start]
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc,Q]
  have jlo : P.length ≤ Q.length := lo
  have jhi : Q.length+(g V[j]).length ≤ P.length+2*c := hi
  let m := Q.length+k
  have p_m : P.length ≤ m := by dsimp [m]; omega
  have pw_m : m < (P ++ W).length := by
    simp only [List.length_append]
    dsimp [m]; omega
  have q_m : m < (Q ++ g V[j]).length := by
    simp only [List.length_append,m]; omega
  have top : m < (V.flatMap g).length := by
    rw [parts,List.length_append]; omega
  have read₀ : (V.flatMap g)[m] = d := by
    simp only [parts,List.getElem_append_left q_m,List.getElem_append_right (show Q.length ≤ m by dsimp [m]; omega)]
    simpa only [m,Nat.add_sub_cancel_left] using at_k
  have read₁ : (V.flatMap g)[m] = W[m-P.length]'(by simp only [List.length_append] at pw_m; omega) := by
    simp only [split,List.getElem_append_left pw_m,List.getElem_append_right p_m]
  rw [read₁] at read₀
  rw [← read₀]
  exact List.getElem_mem _

private theorem length_le_spatial_count_of_windows (a d : Axis) (ne : d ≠ a)
    (L : ℕ) (pos : 0 < L) (P W S : List Axis)
    (window : ∀ P' W' S', P ++ W ++ S = P' ++ W' ++ S' → L ≤ W'.length → d ∈ W') :
    W.length ≤ L*(W.countP (fun r => r != a)+1) := by
  induction hw : W.length using Nat.strong_induction_on generalizing P W S with
  | h len ih =>
    rw [← hw]
    by_cases short : W.length < L
    · calc
        W.length ≤ L := short.le
        _ = L*1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left L (by omega)
    · let U := W.take L
      let V := W.drop L
      have split : W = U ++ V := (List.take_append_drop ..).symm
      have ul : U.length = L := by simp [U, Nat.min_eq_left (not_lt.mp short)]
      have vl : V.length < W.length := by simp only [V,List.length_drop]; omega
      have hd : d ∈ U := window P U (V ++ S) (by rw [split]; simp [List.append_assoc]) (by omega)
      have dc : 0 < U.countP (fun r => r != a) := List.countP_pos_iff.mpr ⟨d,hd,by simp [ne]⟩
      have next := ih V.length (hw ▸ vl) (P ++ U) V S (fun P' W' S' eq h =>
        window P' W' S' ((by rw [split]; simp [List.append_assoc] :
          P ++ W ++ S = (P ++ U) ++ V ++ S).trans eq) h) rfl
      have cnt : V.countP (fun r => r != a)+1 ≤ W.countP (fun r => r != a) := by
        rw [split,List.countP_append]; omega
      have paid := next.trans (Nat.mul_le_mul_left L cnt)
      have wl : W.length = L+V.length := by
        conv_lhs => rw [split]
        rw [List.length_append,ul]
      rw [wl,Nat.mul_succ]
      omega

/-- Taxicab distance of the spatial projections in the integer cover. -/
def railSpatialDistance (a : Axis) (x y : Cover) : ℤ :=
  ∑ d ∈ Finset.univ.erase a, |x d-y d|

private theorem sum_spatial_counts (a : Axis) (W : List Axis) :
    ∑ d ∈ Finset.univ.erase a, ab W d = (W.countP (fun r => r != a):ℤ) := by
  classical
  induction W with
  | nil => simp [ab_nil]
  | cons r W ih =>
    rw [ab_cons]
    simp only [Pi.add_apply,Finset.sum_add_distrib,ih,List.countP_cons]
    by_cases eq : r = a
    · subst r
      have z : ∑ j ∈ Finset.univ.erase a, Pi.single a (1:ℤ) j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1 _
      simp [z]
    · have h : r ∈ (Finset.univ : Finset Axis).erase a := by simp [eq]
      have z : ∑ j ∈ Finset.univ.erase a, Pi.single r (1:ℤ) j = 1 := by
        rw [Finset.sum_eq_single_of_mem r h (fun j _ hne => Pi.single_eq_of_ne hne _),Pi.single_eq_same]
      simp [z,eq,add_comm]

/-- Spatial displacement counts the non-temporal steps exactly
because all reference occurrences are positive. -/
theorem rail_spatial_distance_eq_count (a : Axis) (c : Cover) (P W S : List Axis) :
    railSpatialDistance a (c+cut (P++W++S) (P++W).length) (c+cut (P++W++S) P.length) =
      (W.countP (fun r => r != a):ℤ) := by
  have lo : (P++W++S).take P.length = P := by rw [List.append_assoc,List.take_left]
  have hi : (P++W++S).take (P++W).length = P++W := by rw [List.take_left]
  unfold railSpatialDistance cut
  rw [lo,hi,ab_append,← sum_spatial_counts]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Pi.add_apply]
  rw [show c d+(ab P d+ab W d)-(c d+ab P d) = ab W d by ring]
  exact abs_of_nonneg (Int.natCast_nonneg _)

/-- Vertices of the integer cube around a marked reference occurrence. -/
def railBoxVertices (r : ℕ) (p : Cover) : Finset Cover :=
  (Finset.univ : Finset (Axis → Fin (2*r+1))).image
    (fun f d => p d+(f d).val-(r:ℤ))

theorem mem_rail_box_vertices (r : ℕ) (p x : Cover) :
    x ∈ railBoxVertices r p ↔ ∀ d : Axis, |x d-p d| ≤ (r:ℤ) := by
  classical
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    intro d
    have hf := (f d).isLt
    change |p d+(f d).val-(r:ℤ)-p d| ≤ (r:ℤ)
    rw [abs_le]
    constructor <;> omega
  · intro h
    have bound (d : Axis) := abs_le.mp (h d)
    let f (d : Axis) : Fin (2*r+1) :=
      ⟨(x d - p d +(r:ℤ)).toNat,by have := bound d; omega⟩
    refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
    funext d
    have := bound d
    dsimp [f]
    omega

/-- The complete spatial interior in a marked cube, using the actual
positive addresses of links. Both endpoint rows belong to the cube. -/
def railBoxLinks (a : Axis) (r : ℕ) (p : Cover) : Finset (Edge Cover) :=
  (railBoxVertices r p ×ˢ (Finset.univ : Finset Axis)).filter
    (fun e => e.2 ≠ a ∧ e.1+step e.2 ∈ railBoxVertices r p)

theorem rail_box_links_card (a : Axis) (r : ℕ) (p : Cover) :
    (railBoxLinks a r p).card ≤ (2*r+1)^4*4 := by
  have V : (railBoxVertices r p).card ≤ (2*r+1)^4 := by
    unfold railBoxVertices
    exact Finset.card_image_le.trans_eq (by simp [Axis])
  unfold railBoxLinks
  exact (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_product,Finset.card_univ]; simpa [Axis] using Nat.mul_le_mul_right 4 V)

/-- The integer-cover addresses of the actual occurrences, before
reducing them to native time and spatial row coordinates. -/
def railOccurrenceEdge (b : Cover) (w : List Axis) (i : ℕ) : Edge Cover :=
  ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)

def railReferenceLinks (a : Axis) (b : Cover) (w : List Axis) : Finset (Edge Cover) :=
  (Finset.univ.image (fun i : Fin w.length => railOccurrenceEdge b w i)).filter
    (fun e => e.2 ≠ a)

def railExceptionalIndices (b : Cover) (w v : List Axis) : Finset (Fin w.length) :=
  Finset.univ.filter (fun i => exchangeOccurrence b w i ≠ exchangeOccurrence b v i)

/-- The mask adds all spatial links in a fixed cube only at an
exceptional ordered occurrence. -/
def railTubeLinks (a : Axis) (r : ℕ) (b : Cover) (w v : List Axis) : Finset (Edge Cover) :=
  railReferenceLinks a b w ∪ (railExceptionalIndices b w v).biUnion
    (fun i => railBoxLinks a (r+1) (railOccurrenceEdge b w i).1)

/-- Both rails are held. At an exact match no box is used. At an
exception the Pisot prefix width locates both comparison endpoints
inside that occurrence's box. -/
theorem rail_comparison_edge_in_tube (a : Axis) (r : ℕ) (b : Cover) (w v : List Axis)
    (i : Fin w.length) (space : (railOccurrenceEdge b v i).2 ≠ a)
    (width : ∀ d : Axis, |cut v i d - cut w i d| ≤ (r:ℤ)) :
    railOccurrenceEdge b v i ∈ railTubeLinks a r b w v := by
  classical
  by_cases same : exchangeOccurrence b w i = exchangeOccurrence b v i
  · have edge : railOccurrenceEdge b w i = railOccurrenceEdge b v i := by
      simp only [railOccurrenceEdge,same]
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,edge⟩,space⟩
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,space,?_⟩
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      simp only [railOccurrenceEdge,exchangeOccurrence,Pi.add_apply]
      rw [show b d+cut v i d-(b d+cut w i d) = cut v i d-cut w i d by ring]
      exact (width d).trans (by omega)
    · apply (mem_rail_box_vertices _ _ _).mpr
      intro d
      have hs : |(step (railOccurrenceEdge b v i).2 : Cover) d| ≤ 1 := by
        simp [step_apply]
        split <;> norm_num
      simp only [railOccurrenceEdge,exchangeOccurrence,Pi.add_apply] at hs ⊢
      have h : |cut v i d-cut w i d+(step (v.getD i 0) : Cover) d| ≤ (r:ℤ)+1 :=
        (abs_add_le ..).trans (add_le_add (width d) hs)
      convert h using 2 <;> push_cast <;> ring

/-- Every member of the actual integer-cover tube is anchored at
one of the original reference occurrences. -/
theorem rail_tube_member_has_reference (a : Axis) (r : ℕ) (c : Cover)
    (w v : List Axis) (e : Edge Cover) (he : e ∈ railTubeLinks a r c w v) :
    ∃ i : Fin w.length, ∀ d : Axis, |e.1 d-(c+cut w i) d| ≤ (r:ℤ)+1 := by
  classical
  rcases Finset.mem_union.mp he with old|new
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp old).1
    subst e
    exact ⟨i,fun d => by simp [railOccurrenceEdge,exchangeOccurrence]; positivity⟩
  · obtain ⟨i,_,box⟩ := Finset.mem_biUnion.mp new
    have src := (Finset.mem_product.mp (Finset.mem_filter.mp box).1).1
    refine ⟨i,fun d => ?_⟩
    simpa [railOccurrenceEdge,exchangeOccurrence] using
      (mem_rail_box_vertices _ _ _).mp src d

private theorem rail_spatial_distance_triangle (a : Axis) (x y z : Cover) :
    railSpatialDistance a x z ≤ railSpatialDistance a x y + railSpatialDistance a y z := by
  unfold railSpatialDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  exact abs_sub_le _ _ _

private theorem rail_spatial_distance_of_coordinate_bound (a : Axis) (x y : Cover)
    (r : ℕ) (h : ∀ d : Axis, |x d-y d| ≤ r) :
    railSpatialDistance a x y ≤ 4*(r:ℤ) := by
  unfold railSpatialDistance
  have bound : (∑ _ ∈ Finset.univ.erase a, (r:ℤ)) ≤ ∑ _ : Axis, (r:ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun d _ => h d).trans (bound.trans_eq ?_)
  simp [Axis,Finset.sum_const]

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators

end Foundations.Substitutions.WilsonTick

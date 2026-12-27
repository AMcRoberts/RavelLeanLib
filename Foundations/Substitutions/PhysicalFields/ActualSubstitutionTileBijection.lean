import Mathlib
import Foundations.Substitutions.Geometry.IntervalTilingEnumeration

/-! Complete actual one-level substitution geometry. Every child is
indexed by its original parent TILE and its occurrence position. Covering
and positivity derive completeness and uniqueness; no child-pruning,
alphabet-size or unit hypothesis is imposed. -/
namespace ActualSubstitutionTileBijection
open Foundations.Substitutions.Geometry
noncomputable section
variable {A : Type*}

def total (ell : A → ℝ) (w : List A) : ℝ := (w.map ell).sum
def offset (ell : A → ℝ) (w : List A) (j : ℕ) : ℝ := total ell (w.take j)

theorem total_nonneg (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A) : 0 ≤ total ell w := by
  induction w with
  | nil => simp [total]
  | cons a w ih => simpa [total] using add_nonneg (hp a).le ih

theorem prefix_total_le (ell : A → ℝ) (hp : ∀ a, 0 < ell a)
    {u w : List A} (hu : u <+: w) : total ell u ≤ total ell w := by
  obtain ⟨v,rfl⟩ := hu
  have hv := total_nonneg ell hp v
  simp only [total,List.map_append,List.sum_append] at *
  linarith

theorem offset_nonneg (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A) (j : ℕ) :
    0 ≤ offset ell w j := total_nonneg ell hp _

theorem offset_le_total (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A) (j : ℕ) :
    offset ell w j ≤ total ell w := prefix_total_le ell hp (List.take_prefix j w)

theorem offset_step (ell : A → ℝ) (w : List A) (j : ℕ) (hj : j < w.length) :
    offset ell w (j+1)=offset ell w j+ell w[j] := by
  have he := congrArg (total ell) (List.take_succ_eq_append_getElem hj)
  simpa only [offset,total,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] using he

theorem offset_mono (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A) :
    Monotone (offset ell w) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < w.length
  · rw [offset_step ell w j hj]
    linarith [hp w[j]]
  · have hj' : w.length ≤ j := by omega
    have hj1 : w.length ≤ j+1 := by omega
    simp [offset,List.take_of_length_le hj',List.take_of_length_le hj1]

theorem offset_lt_of_lt (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A)
    (j k : ℕ) (hjk : j < k) (hk : k ≤ w.length) : offset ell w j < offset ell w k := by
  have hj : j < w.length := by omega
  have hstep : offset ell w j < offset ell w (j+1) := by
    rw [offset_step ell w j hj]
    linarith [hp w[j]]
  exact hstep.trans_le (offset_mono ell hp w (by omega : j+1 ≤ k))

theorem offset_lt_total (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A)
    (j : ℕ) (hj : j < w.length) : offset ell w j < total ell w := by
  have hs := offset_step ell w j hj
  have hb := offset_le_total ell hp w (j+1)
  linarith [hp w[j]]

/-- Every point in the original word interval has an actual occurrence
owner, derived by scanning the ordered word. -/
theorem word_cover (ell : A → ℝ) (hp : ∀ a, 0 < ell a) (w : List A)
    (x : ℝ) (hx : 0 ≤ x) (hupper : x < total ell w) :
    ∃ j : Fin w.length, offset ell w j.val ≤ x ∧ x < offset ell w j.val+ell w[j.val] := by
  induction w generalizing x with
  | nil => simp [total] at hupper; linarith
  | cons a w ih =>
    by_cases ha : x < ell a
    · refine ⟨⟨0,by simp⟩,?_,?_⟩
      · simpa [offset,total] using hx
      · simpa [offset,total] using ha
    · have hx' : 0 ≤ x-ell a := by linarith
      have hu' : x-ell a < total ell w := by change x < ell a+total ell w at hupper; linarith
      obtain ⟨j,hjlow,hjhigh⟩ := ih (x-ell a) hx' hu'
      refine ⟨⟨j.val+1,by simp only [List.length_cons]; omega⟩,?_,?_⟩
      · change ell a+offset ell w j.val ≤ x
        linarith
      · change x < ell a+offset ell w j.val+ell w[j.val]
        linarith

variable {ell : A → ℝ}

def Child (P : LabelledIntervalPartition A ell) (sigma : A → List A) :=
  Σ t : P.Tile, Fin (sigma t.val.2).length

def childPoint (P : LabelledIntervalPartition A ell) (sigma : A → List A) (beta : ℝ)
    (c : Child P sigma) : ℝ×A :=
  (beta*c.1.val.1+offset ell (sigma c.1.val.2) c.2.val,(sigma c.1.val.2)[c.2.val])

/-- A child start divided by beta belongs to its ACTUAL original parent.
This is a geometric ownership statement, not membership in Z[beta]. -/
theorem child_parent_owns (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a)
    (c : Child P sigma) :
    c.1.val.1 ≤ (childPoint P sigma beta c).1/beta ∧
      (childPoint P sigma beta c).1/beta < c.1.val.1+ell c.1.val.2 := by
  rcases c with ⟨t,j⟩
  have h0 := offset_nonneg ell P.length_pos (sigma t.val.2) j.val
  have h1 := offset_lt_total ell P.length_pos (sigma t.val.2) j.val j.isLt
  rw [hlen] at h1
  dsimp [childPoint]
  constructor
  · apply (le_div_iff₀ hb).mpr
    linear_combination h0
  · apply (div_lt_iff₀ hb).mpr
    linear_combination h1

theorem childPoint_injective (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a) :
    Function.Injective (childPoint P sigma beta) := by
  intro c d heq
  rcases c with ⟨t,j⟩
  rcases d with ⟨u,k⟩
  have hleft := congrArg Prod.fst heq
  have hc := child_parent_owns P sigma beta hb hlen ⟨t,j⟩
  have hd := child_parent_owns P sigma beta hb hlen ⟨u,k⟩
  rw [hleft] at hc
  have ht : t=u := Subtype.ext (P.owner_unique t.property u.property hc hd)
  cases ht
  have hoff : offset ell (sigma t.val.2) j.val=offset ell (sigma t.val.2) k.val := by
    dsimp [childPoint] at hleft
    linarith
  have hjval : j.val=k.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := offset_lt_of_lt ell P.length_pos (sigma t.val.2) j.val k.val hlt k.isLt.le
      linarith
    · have h := offset_lt_of_lt ell P.length_pos (sigma t.val.2) k.val j.val hlt j.isLt.le
      linarith
  have hj : j=k := Fin.ext hjval
  cases hj
  rfl

/-- Complete actual child coverage. No enumeration graph or selected
noncoincidence predicate appears. -/
theorem children_cover (P : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a) (x : ℝ) :
    ∃ c : Child P sigma, (childPoint P sigma beta c).1 ≤ x ∧
      x < (childPoint P sigma beta c).1+ell (childPoint P sigma beta c).2 := by
  obtain ⟨t,ht,hl,hu⟩ := P.cover (x/beta)
  have hlow : 0 ≤ x-beta*t.1 := by
    have h := (le_div_iff₀ hb).mp hl
    linear_combination h
  have hhigh : x-beta*t.1 < total ell (sigma t.2) := by
    rw [hlen]
    have h := (div_lt_iff₀ hb).mp hu
    linear_combination h
  obtain ⟨j,hjlow,hjhigh⟩ := word_cover ell P.length_pos (sigma t.2) (x-beta*t.1) hlow hhigh
  refine ⟨⟨⟨t,ht⟩,j⟩,?_,?_⟩ <;> dsimp [childPoint] <;> linarith

/-- Only forward inclusion of ALL actual children into an actual output
partition is supplied. Its own covering/disjointness force surjectivity;
extra output tiles cannot be hidden from the source sum. -/
theorem child_tile_bijective (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles) :
    Function.Bijective (fun c : Child P sigma => (⟨childPoint P sigma beta c,himages c⟩ : Q.Tile)) := by
  constructor
  · intro c d h
    exact childPoint_injective P sigma beta hb hlen (congrArg Subtype.val h)
  · intro q
    obtain ⟨c,hc⟩ := children_cover P sigma beta hb hlen q.val.1
    refine ⟨c,Subtype.ext ?_⟩
    exact Q.owner_unique (himages c) q.property hc
      ⟨le_rfl,by have := Q.length_pos q.val.2; linarith⟩

noncomputable def childTileEquiv (P Q : LabelledIntervalPartition A ell) (sigma : A → List A)
    (beta : ℝ) (hb : 0 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a)
    (himages : ∀ c : Child P sigma, childPoint P sigma beta c ∈ Q.tiles) :
    Child P sigma ≃ Q.Tile := Equiv.ofBijective _ (child_tile_bijective P Q sigma beta hb hlen himages)

#print axioms offset_step
#print axioms offset_mono
#print axioms offset_lt_of_lt
#print axioms offset_lt_total
#print axioms word_cover
#print axioms child_parent_owns
#print axioms childPoint_injective
#print axioms children_cover
#print axioms child_tile_bijective
#print axioms childTileEquiv
end
end ActualSubstitutionTileBijection

import Mathlib
import Foundations.Substitutions.Geometry.ConstantDegree

/-! Ordering lemmas for the actual labelled interval partitions produced by
geometric realization. These depend only on covering, disjointness, and positive
lengths, not on a named arithmetic law or a presumed symbolic realization. -/
namespace Foundations.Substitutions.Geometry

structure LabelledIntervalPartition (Label : Type*) (length : Label → ℝ) where
  tiles : Set (ℝ × Label)
  length_pos : ∀ b, 0 < length b
  cover : ∀ x : ℝ, ∃ tile ∈ tiles, tile.1 ≤ x ∧ x < tile.1 + length tile.2
  disjoint : ∀ tile ∈ tiles, ∀ other ∈ tiles, tile ≠ other →
    Disjoint (Set.Ico tile.1 (tile.1 + length tile.2))
      (Set.Ico other.1 (other.1 + length other.2))

namespace LabelledIntervalPartition
variable {Label : Type*} {length : Label → ℝ}
  (P : LabelledIntervalPartition Label length)

/-- The tile owning a point is unique, including at a shared half-open endpoint. -/
theorem owner_unique {x : ℝ} {tile other : ℝ × Label}
    (ht : tile ∈ P.tiles) (ho : other ∈ P.tiles)
    (hx : tile.1 ≤ x ∧ x < tile.1 + length tile.2)
    (hy : other.1 ≤ x ∧ x < other.1 + length other.2) : tile = other := by
  by_contra different
  exact (Set.disjoint_left.mp (P.disjoint tile ht other ho different)) hx hy

/-- Covering the old tile's right endpoint produces its immediate successor.
The new start is proved equal to that endpoint, rather than assumed as input. -/
theorem successor_exists (tile : ℝ × Label) (ht : tile ∈ P.tiles) :
    ∃ next ∈ P.tiles, next.1 = tile.1 + length tile.2 := by
  obtain ⟨next, hn, hlow, hhigh⟩ := P.cover (tile.1 + length tile.2)
  refine ⟨next, hn, ?_⟩
  apply le_antisymm hlow
  by_contra h
  have strict : next.1 < tile.1 + length tile.2 := lt_of_not_ge h
  have distinct : tile ≠ next := by
    intro same
    subst next
    exact (lt_irrefl _ hhigh)
  have lower : tile.1 < tile.1 + length tile.2 := by
    have := P.length_pos tile.2
    linarith
  have overlapOld : max tile.1 next.1 ∈ Set.Ico tile.1 (tile.1 + length tile.2) :=
    ⟨le_max_left _ _, max_lt lower strict⟩
  have overlapNext : max tile.1 next.1 ∈ Set.Ico next.1 (next.1 + length next.2) :=
    ⟨le_max_right _ _, (max_lt lower strict).trans hhigh⟩
  exact (Set.disjoint_left.mp (P.disjoint tile ht next hn distinct)) overlapOld overlapNext

include P in
/-- Finite alphabets provide the uniform gap needed for two-sided indexing. -/
theorem uniform_lower_bound [Finite Label] :
    ∃ minimum : ℝ, 0 < minimum ∧ ∀ b, minimum ≤ length b := by
  obtain ⟨minimum, positive, bounded⟩ :=
    SelfReplicatingTiling.exists_pos_le_of_finite (Set.univ : Set Label)
      Set.finite_univ length (fun b _ => P.length_pos b)
  exact ⟨minimum, positive, fun b => bounded b (Set.mem_univ b)⟩

/-- A uniform positive length bound lets one recover the preceding tile
without assuming that the geometric set has an integer enumeration. -/
theorem predecessor_exists (minimum : ℝ) (positive : 0 < minimum)
    (bounded : ∀ b, minimum ≤ length b) (tile : ℝ × Label) (ht : tile ∈ P.tiles) :
    ∃ previous ∈ P.tiles, previous.1 + length previous.2 = tile.1 := by
  obtain ⟨previous, hp, hlow, hhigh⟩ := P.cover (tile.1 - minimum/2)
  obtain ⟨next, hn, hnext⟩ := P.successor_exists previous hp
  have different : previous ≠ tile := by
    intro same
    subst previous
    linarith
  have endsBefore : previous.1 + length previous.2 ≤ tile.1 := by
    by_contra h
    have endsAfter : tile.1 < previous.1 + length previous.2 := lt_of_not_ge h
    have beginsBefore : previous.1 ≤ tile.1 := by linarith
    have tileOwns : tile.1 ∈ Set.Ico tile.1 (tile.1 + length tile.2) :=
      ⟨le_rfl, by have := P.length_pos tile.2; linarith⟩
    exact (Set.disjoint_left.mp (P.disjoint previous hp tile ht different))
      ⟨beginsBefore, endsAfter⟩ tileOwns
  have nextOwns : next.1 ≤ tile.1 ∧ tile.1 < next.1 + length next.2 := by
    have hsize := bounded next.2
    rw [hnext]
    constructor
    · exact endsBefore
    · linarith
  have tileOwns : tile.1 ≤ tile.1 ∧ tile.1 < tile.1 + length tile.2 :=
    ⟨le_rfl, by have := P.length_pos tile.2; linarith⟩
  have same := P.owner_unique hn ht nextOwns tileOwns
  exact ⟨previous, hp, by simpa [same] using hnext.symm⟩
/-- Every tile of a finite-alphabet geometric partition has a predecessor. -/
theorem predecessor_exists_finite [Finite Label] (tile : ℝ × Label) (ht : tile ∈ P.tiles) :
    ∃ previous ∈ P.tiles, previous.1 + length previous.2 = tile.1 := by
  obtain ⟨minimum, positive, bounded⟩ := P.uniform_lower_bound
  exact P.predecessor_exists minimum positive bounded tile ht

/-- Ordered distinct endpoints are separated by the full preceding tile length. -/
theorem length_le_endpoint_gap {tile other : ℝ × Label}
    (ht : tile ∈ P.tiles) (ho : other ∈ P.tiles) (ordered : tile.1 < other.1) :
    length tile.2 ≤ other.1 - tile.1 := by
  have different : tile ≠ other := by intro same; simpa [same] using ordered
  have endBefore : tile.1 + length tile.2 ≤ other.1 := by
    by_contra h
    have overlap : other.1 ∈ Set.Ico tile.1 (tile.1 + length tile.2) :=
      ⟨ordered.le, lt_of_not_ge h⟩
    have selfOwns : other.1 ∈ Set.Ico other.1 (other.1 + length other.2) :=
      ⟨le_rfl, by have := P.length_pos other.2; linarith⟩
    exact (Set.disjoint_left.mp (P.disjoint tile ht other ho different)) overlap selfOwns
  linarith

/-- Geometry itself, with its membership proof, is the state of the indexing walk. -/
abbrev Tile := {tile : ℝ × Label // tile ∈ P.tiles}

noncomputable def nextTile (tile : P.Tile) : P.Tile :=
  ⟨(P.successor_exists tile.val tile.property).choose,
    (P.successor_exists tile.val tile.property).choose_spec.1⟩

theorem nextTile_left (tile : P.Tile) :
    (P.nextTile tile).val.1 = tile.val.1 + length tile.val.2 :=
  (P.successor_exists tile.val tile.property).choose_spec.2

noncomputable def previousTile [Finite Label] (tile : P.Tile) : P.Tile :=
  ⟨(P.predecessor_exists_finite tile.val tile.property).choose,
    (P.predecessor_exists_finite tile.val tile.property).choose_spec.1⟩

theorem previousTile_right [Finite Label] (tile : P.Tile) :
    (P.previousTile tile).val.1 + length (P.previousTile tile).val.2 = tile.val.1 :=
  (P.predecessor_exists_finite tile.val tile.property).choose_spec.2

/-- Equal starts specify the same geometric tile. -/
theorem tile_eq_of_left_eq (tile other : P.Tile) (same : tile.val.1 = other.val.1) : tile = other := by
  apply Subtype.ext
  apply P.owner_unique tile.property other.property
  · exact ⟨le_rfl, by have := P.length_pos tile.val.2; linarith⟩
  · exact ⟨same.ge, by have := P.length_pos other.val.2; linarith⟩

/-- Equal ends also specify the same geometric tile. -/
theorem tile_eq_of_right_eq (tile other : P.Tile)
    (same : tile.val.1 + length tile.val.2 = other.val.1 + length other.val.2) :
    tile = other := by
  apply Subtype.ext
  by_contra different
  have hp := P.length_pos tile.val.2
  have hq := P.length_pos other.val.2
  have hmax : max tile.val.1 other.val.1 < tile.val.1 + length tile.val.2 := by
    apply max_lt <;> linarith
  exact (Set.disjoint_left.mp (P.disjoint tile.val tile.property other.val other.property different))
    ⟨le_max_left _ _, hmax⟩ ⟨le_max_right _ _, by simpa [same] using hmax⟩

/-- Successor and predecessor are inverse; an integer mark is merely a choice of origin. -/
noncomputable def adjacencyEquiv [Finite Label] : P.Tile ≃ P.Tile where
  toFun := P.nextTile
  invFun := P.previousTile
  left_inv tile := by
    apply P.tile_eq_of_right_eq
    rw [P.previousTile_right, P.nextTile_left]
  right_inv tile := by
    apply P.tile_eq_of_left_eq
    rw [P.nextTile_left, P.previousTile_right]

/-- Follow the reversible adjacency walk at an arbitrary integer index. -/
noncomputable def tileAt [Finite Label] (origin : P.Tile) (index : ℤ) : P.Tile :=
  (P.adjacencyEquiv ^ index) origin

theorem tileAt_step [Finite Label] (origin : P.Tile) (index : ℤ) :
    P.tileAt origin (index+1) = P.nextTile (P.tileAt origin index) := by
  unfold tileAt
  rw [show index+1 = 1+index by omega, zpow_add, zpow_one]
  rfl

noncomputable def endpointAt [Finite Label] (origin : P.Tile) (index : ℤ) : ℝ :=
  (P.tileAt origin index).val.1

noncomputable def labelAt [Finite Label] (origin : P.Tile) (index : ℤ) : Label :=
  (P.tileAt origin index).val.2

theorem endpointAt_step [Finite Label] (origin : P.Tile) (index : ℤ) :
    P.endpointAt origin (index+1) = P.endpointAt origin index + length (P.labelAt origin index) := by
  unfold endpointAt labelAt
  rw [P.tileAt_step, P.nextTile_left]

theorem endpointAt_strictMono [Finite Label] (origin : P.Tile) :
    StrictMono (P.endpointAt origin) := by
  apply strictMono_int_of_lt_succ
  intro index
  rw [P.endpointAt_step]
  have := P.length_pos (P.labelAt origin index)
  linarith

/-- The uniform gap forces the enumeration to escape every bounded interval. -/
theorem endpointAt_growth [Finite Label] (origin : P.Tile) (minimum : ℝ)
    (bounded : ∀ b, minimum ≤ length b) (index : ℤ) (n : ℕ) :
    P.endpointAt origin index + (n : ℝ)*minimum ≤ P.endpointAt origin (index+(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := P.endpointAt_step origin (index+(n : ℤ))
    have hmin := bounded (P.labelAt origin (index+(n : ℤ)))
    have indexEq : index+((n+1 : ℕ) : ℤ) = (index+(n : ℤ))+1 := by omega
    rw [indexEq]
    push_cast
    linarith

/-- Every real point is covered by two consecutive enumerated endpoints. -/
theorem endpointAt_covers [Finite Label] (origin : P.Tile) (x : ℝ) :
    ∃ index : ℤ, P.endpointAt origin index ≤ x ∧ x < P.endpointAt origin (index+1) := by
  classical
  obtain ⟨minimum, positive, bounded⟩ := P.uniform_lower_bound
  obtain ⟨n, hn⟩ := exists_nat_gt ((P.endpointAt origin 0-x)/minimum)
  have multiplied : P.endpointAt origin 0-x < (n : ℝ)*minimum :=
    (div_lt_iff₀ positive).mp hn
  let lower : ℤ := -(n : ℤ)
  have growth := P.endpointAt_growth origin minimum bounded lower n
  have lowerBound : P.endpointAt origin lower ≤ x := by
    have cancel : lower+(n : ℤ) = 0 := by dsimp [lower]; omega
    rw [cancel] at growth
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((x-P.endpointAt origin lower)/minimum)
  have multiplied' : x-P.endpointAt origin lower < (m : ℝ)*minimum :=
    (div_lt_iff₀ positive).mp hm
  have eventuallyAbove : ∃ step : ℕ, x < P.endpointAt origin (lower+(step : ℤ)+1) := by
    refine ⟨m, ?_⟩
    have gm := P.endpointAt_growth origin minimum bounded lower m
    have step := (P.endpointAt_strictMono origin) (show lower+(m : ℤ) < lower+(m : ℤ)+1 by omega)
    linarith
  let first := Nat.find eventuallyAbove
  refine ⟨lower+(first : ℤ), ?_, Nat.find_spec eventuallyAbove⟩
  by_cases zero : first = 0
  · simpa [zero] using lowerBound
  · have before : first-1 < Nat.find eventuallyAbove := by dsimp [first] at *; omega
    have notAbove := Nat.find_min eventuallyAbove before
    have positions : lower+((first-1 : ℕ) : ℤ)+1 = lower+(first : ℤ) := by omega
    rw [positions] at notAbove
    exact le_of_not_gt notAbove

/-- The adjacency walk lists all tiles, rather than one orbit subset. -/
theorem tileAt_surjective [Finite Label] (origin : P.Tile) : Function.Surjective (P.tileAt origin) := by
  intro tile
  obtain ⟨index, hleft, hright⟩ := P.endpointAt_covers origin tile.val.1
  refine ⟨index, ?_⟩
  apply Subtype.ext
  apply P.owner_unique (P.tileAt origin index).property tile.property
  · change P.endpointAt origin index ≤ tile.val.1 ∧
      tile.val.1 < P.endpointAt origin index + length (P.labelAt origin index)
    rw [← P.endpointAt_step]
    exact ⟨hleft, hright⟩
  · exact ⟨le_rfl, by have := P.length_pos tile.val.2; linarith⟩

/-- Changing the anchor changes only the integer index, not the labelled tiling.
This removes the arbitrary semantic choice of the zero-owning representative
from subsequent legality and quotient arguments. -/
theorem tileAt_change_origin [Finite Label] (origin other : P.Tile) :
    ∃ shift : ℤ, ∀ index : ℤ,
      P.tileAt other index = P.tileAt origin (index+shift) := by
  obtain ⟨shift, same⟩ := P.tileAt_surjective origin other
  refine ⟨shift, fun index => ?_⟩
  rw [← same]
  unfold tileAt
  rw [zpow_add]
  rfl

/-- All indexed coordinates change together under the same integer reindexing. -/
theorem indexed_coordinates_change_origin [Finite Label] (origin other : P.Tile) :
    ∃ shift : ℤ, ∀ index : ℤ,
      P.endpointAt other index = P.endpointAt origin (index+shift) ∧
      P.labelAt other index = P.labelAt origin (index+shift) := by
  obtain ⟨shift, same⟩ := P.tileAt_change_origin origin other
  exact ⟨shift, fun index =>
    ⟨congrArg (fun tile : P.Tile => tile.val.1) (same index),
      congrArg (fun tile : P.Tile => tile.val.2) (same index)⟩⟩


end LabelledIntervalPartition
end Foundations.Substitutions.Geometry

import Implementation.Substitutions.SourceInflationHierarchy

/-! Integer indices are addresses, not extra geometric coordinates. Reindexing
all inflation levels preserves the actual physical tiles and the phase of the
same seed. Independence of the choice of physical seed is a separate result. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def reindexConfiguration (p : ParrySourceParam) (s : ℤ)
    (C : TilingConfiguration p) : TilingConfiguration p where
  label i := C.label (i+s)
  endpoint i := C.endpoint (i+s)
  increasing := by intro i j hij; apply C.increasing; omega
  length_eq := by intro i; simpa only [add_assoc,add_comm,add_left_comm] using C.length_eq (i+s)
  covers := by
    intro x
    obtain ⟨i,hi,hj⟩ := C.covers x
    refine ⟨i-s,by simpa using hi,?_⟩
    change x < C.endpoint (i-s+1+s)
    convert hj using 1 <;> congr 1 <;> omega
  legal := by
    intro i n
    simpa only [add_assoc,add_comm,add_left_comm] using C.legal (i+s) n

theorem tileSet_reindex (p : ParrySourceParam) (s : ℤ) (C : TilingConfiguration p) :
    tileSet p (reindexConfiguration p s C) = tileSet p C := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨i+s,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨i-s,by simp [reindexConfiguration]⟩

theorem physicalConfiguration_reindex (p : ParrySourceParam) (s : ℤ)
    (C : TilingConfiguration p) :
    (Quotient.mk (configurationSetoid p) (reindexConfiguration p s C) : PhysicalTiling p) =
      Quotient.mk (configurationSetoid p) C :=
  Quotient.sound (tileSet_reindex p s C)

def reindexHierarchy (p : ParrySourceParam) (s : ℕ → ℤ)
    (H : InflationHierarchy p) : InflationHierarchy p where
  configuration k := reindexConfiguration p (s k) (H.configuration k)
  parent k i := H.parent k (i+s k)-s (k+1)
  occurrence k i := H.occurrence k (i+s k)
  occurrence_valid k i := H.occurrence_valid k (i+s k)
  child_label k i := H.child_label k (i+s k)
  parent_label := by intro k i; simpa [reindexConfiguration] using H.parent_label k (i+s k)
  vertex_refinement := by
    intro k i
    simpa [reindexConfiguration] using H.vertex_refinement k (i+s k)

theorem reindexHierarchy_ancestor (p : ParrySourceParam) (s : ℕ → ℤ)
    (H : InflationHierarchy p) (mark : ℤ) (k : ℕ) :
    (reindexHierarchy p s H).ancestor mark k = H.ancestor (mark+s 0) k-s k := by
  induction k with
  | zero => simp [InflationHierarchy.ancestor]
  | succ k ih =>
    change H.parent k ((reindexHierarchy p s H).ancestor mark k+s k)-s (k+1) =
      H.parent k (H.ancestor (mark+s 0) k)-s (k+1)
    rw [ih]
    simp

theorem reindexHierarchy_address (p : ParrySourceParam) (s : ℕ → ℤ)
    (H : InflationHierarchy p) (mark : ℤ) (k : ℕ) :
    (reindexHierarchy p s H).address mark k = H.address (mark+s 0) k := by
  unfold InflationHierarchy.address
  rw [reindexHierarchy_ancestor]
  simp [reindexHierarchy]

theorem reindexHierarchy_lift (p : ParrySourceParam) (s : ℕ → ℤ)
    (H : InflationHierarchy p) (mark : ℤ) (k : ℕ) :
    (reindexHierarchy p s H).lift mark k = H.lift (mark+s 0) k := by
  have hv : (reindexHierarchy p s H).vertex mark k = H.vertex (mark+s 0) k := by
    unfold InflationHierarchy.vertex
    rw [reindexHierarchy_ancestor]
    simp [reindexHierarchy,reindexConfiguration]
  have hs : (reindexHierarchy p s H).stableAddress mark k = H.stableAddress (mark+s 0) k := by
    unfold InflationHierarchy.stableAddress
    congr 1
    funext j
    simp only [InflationHierarchy.stableTerm,InflationHierarchy.digit,reindexHierarchy_address]
  simp only [InflationHierarchy.lift,hv,hs]

theorem hierarchyPhase_reindex (p : ParrySourceParam) (s : ℕ → ℤ)
    (H : InflationHierarchy p) (mark : ℤ) :
    hierarchyPhase p (reindexHierarchy p s H) mark = hierarchyPhase p H (mark+s 0) := by
  apply Foundations.NaturalExtension.ext_coord
  intro k
  funext i
  change ((_ : ℝ) : UnitAddCircle) = ((_ : ℝ) : UnitAddCircle)
  rw [reindexHierarchy_lift]

end Implementation.Substitutions.SourceCoordinates

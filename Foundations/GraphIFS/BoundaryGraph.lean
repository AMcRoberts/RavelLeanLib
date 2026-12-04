import Mathlib
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.GraphConnectivity
import Foundations.GraphWalk

/-!
# Boundary walk sets and finite graph descent

For a graph-directed iterated function system, `GIFS.BoundaryNode G q`
records that two pieces meet after translation. `GIFS.BoundaryWalkSet G q`
pairs their infinite addresses. `boundaryWalkSet_eq_inter` identifies
the resulting set with their geometric intersection, following Siegel
and Thuswaldner.

`hasInfiniteWalk_of_no_sink` is the finite-graph König argument used
to turn a supplied successor property into an infinite walk.
-/

namespace Foundations
namespace GraphIFS

open Topology TopologicalSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι] [Nonempty V] [Nonempty ι]

/-- The `v`-translate of a set (same shape as Siegel's `translateSet`). -/
def translateSet (s : Set V) (v : V) : Set V := {z | ∃ x ∈ s, z = x + v}

theorem mem_translateSet {s : Set V} {v z : V} :
    z ∈ translateSet s v ↔ ∃ x ∈ s, z = x + v := Iff.rfl

theorem translateSet_eq_image (s : Set V) (v : V) :
    translateSet s v = (fun x => x + v) '' s := by
  ext z; simp only [translateSet, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem isCompact_translateSet {s : Set V} (hs : IsCompact s) (v : V) :
    IsCompact (translateSet s v) := by
  rw [translateSet_eq_image]
  exact hs.image (by fun_prop)

namespace GIFS

/-- A boundary-graph node `q = (i, v, j)`: piece `i` meets the `v`-translate
of piece `j`. -/
def BoundaryNode (G : GIFS ι V) (q : ι × V × ι) : Prop :=
  ((G.attractor q.1 : Set V) ∩ translateSet (G.attractor q.2.2) q.2.1).Nonempty

/-- The boundary walk set of `q = (i, v, j)`: points carrying an infinite
address in piece `i` and, after subtracting `v`, an infinite address in
piece `j`. -/
def BoundaryWalkSet (G : GIFS ι V) (q : ι × V × ι) : Set V :=
  {x | (∃ p : GIFS.InfPath G q.1, x = p.value) ∧
       (∃ p : GIFS.InfPath G q.2.2, x = p.value + q.2.1)}

/-- **Siegel `theorem57` / `corollary59`, abstract form.**  The boundary walk
set is exactly the geometric intersection of piece `i` with the `v`-translate
of piece `j`. -/
theorem boundaryWalkSet_eq_inter (G : GIFS ι V) (q : ι × V × ι) :
    G.BoundaryWalkSet q =
      (G.attractor q.1 : Set V) ∩ translateSet (G.attractor q.2.2) q.2.1 := by
  ext x
  simp only [BoundaryWalkSet, translateSet, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨p', hp'⟩⟩
    exact ⟨p.value_mem_attractor, p'.value, p'.value_mem_attractor, hp'⟩
  · rintro ⟨hx1, y, hy, hxy⟩
    obtain ⟨p, hp⟩ := G.exists_address q.1 hx1
    obtain ⟨p', hp'⟩ := G.exists_address q.2.2 hy
    exact ⟨⟨p, hp⟩, ⟨p', by rw [hxy, hp']⟩⟩

theorem mem_boundaryWalkSet_iff (G : GIFS ι V) (q : ι × V × ι) (x : V) :
    x ∈ G.BoundaryWalkSet q ↔
      x ∈ (G.attractor q.1 : Set V) ∩ translateSet (G.attractor q.2.2) q.2.1 := by
  rw [boundaryWalkSet_eq_inter]

/-- The boundary walk set is compact. -/
theorem isCompact_boundaryWalkSet (G : GIFS ι V) (q : ι × V × ι) :
    IsCompact (G.BoundaryWalkSet q) := by
  rw [boundaryWalkSet_eq_inter]
  exact (G.attractor q.1).isCompact.inter_right
    (isCompact_translateSet (G.attractor q.2.2).isCompact q.2.1).isClosed

/-- The boundary node predicate is exactly nonemptiness of the boundary walk
set. -/
theorem boundaryNode_iff_boundaryWalkSet_nonempty (G : GIFS ι V) (q : ι × V × ι) :
    G.BoundaryNode q ↔ (G.BoundaryWalkSet q).Nonempty := by
  rw [BoundaryNode, boundaryWalkSet_eq_inter]

/-- **Siegel `lemma67`.**  A boundary node has a nonempty boundary walk set.
Immediate from the definition of `BoundaryNode`. -/
theorem boundaryWalkSet_nonempty_of_boundaryNode (G : GIFS ι V) {q : ι × V × ι}
    (hq : G.BoundaryNode q) : (G.BoundaryWalkSet q).Nonempty :=
  (boundaryNode_iff_boundaryWalkSet_nonempty G q).1 hq

/-!
### Geometric hypotheses for boundary walk sets

A singleton overlap lies on the frontier when the pieces satisfy the
regular-closedness conditions of the tiling argument. Connectedness of a
boundary walk set can be obtained from the paired graph-directed system
under a suitable connectivity hypothesis.
-/

end GIFS

/-! ## Bare-relation (finite) graph layer -/

/-- A forward-infinite walk in a bare directed relation (Siegel's
`graphHasInfiniteWalk`). -/
def HasInfiniteWalk {W : Type*} (step : W → W → Prop) (v : W) : Prop :=
  ∃ w : ℕ → W, w 0 = v ∧ ∀ n, step (w n) (w (n + 1))

/-- **König for a finite node set.**  If every node of `S` has a successor in
`S`, every node of `S` starts a forward-infinite walk.  This is the
finite-graph step behind Siegel `proposition518` / `proposition533`
(those also need the geometric fact that a boundary node has a boundary-node
successor). -/
theorem hasInfiniteWalk_of_no_sink {W : Type*} (step : W → W → Prop)
    (S : Set W) (hSfin : S.Finite)
    (hout : ∀ v ∈ S, ∃ v' ∈ S, step v v') (v : W) (hv : v ∈ S) :
    HasInfiniteWalk step v := by
  classical
  let T := {x : W // x ∈ S}
  have hTfin : Finite T := hSfin.to_subtype
  letI : Fintype T := Fintype.ofFinite T
  let r : T → T → Prop := fun a b => step a.1 b.1
  letI : DecidableRel r := fun _ _ => Classical.propDecidable _
  have hout' : ∀ a : T, ∃ b : T, r a b := by
    intro a
    obtain ⟨b, hb, hab⟩ := hout a.1 a.2
    exact ⟨⟨b, hb⟩, hab⟩
  obtain ⟨p⟩ := exists_infWalk_of_forall_out r hout' (⟨v, hv⟩ : T)
  exact ⟨fun n => (p.state n).1, congrArg Subtype.val p.state_zero,
    fun n => p.advance n⟩

/-- The contact graph on a bare relation with a seed (Siegel's
`contactGraph`). -/
def contactGraph {W : Type*} (step : W → W → Prop) (seed : Set W) :
    Set (W × W) :=
  {e | (e.1 ∈ seed ∨ e.2 ∈ seed) ∧ step e.1 e.2}

/-- **Siegel `proposition521`.**  If a seed node has an outgoing edge, the
contact graph is nonempty. -/
theorem contactGraph_nonempty_of_seed {W : Type*} (step : W → W → Prop)
    {seed : Set W} {s : W} (hs : s ∈ seed) {s' : W} (hstep : step s s') :
    (contactGraph step seed).Nonempty :=
  ⟨(s, s'), Or.inl hs, hstep⟩

end GraphIFS
end Foundations

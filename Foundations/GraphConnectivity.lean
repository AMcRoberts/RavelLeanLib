import Mathlib
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.HausdorffLimitConnected

/-!
# Connectivity of graph-directed attractors

`walkSet_eq_attractor` (address surjectivity ⇒ walk set = attractor) is
unconditional and proved here, along with the consequence that connected
attractor pieces have connected walk sets.

Hata's theorem itself (a touching-graph-connected GIFS has a connected
attractor, and a connected self-similar set is a Peano continuum) is parked in
`Foundations.GraphConnectivityHata` — its topological core
(`Foundations.isConnected_of_forall_smallDiam_touchingConnected_cover`) is
proved in `HausdorffLimitConnected`, only the GIFS walk-cover book-keeping
remains.  Nothing in the Siegel development uses Hata's forward direction: the
central tile's connectedness is established by Siegel's own graph criterion and
consumed as a hypothesis.
-/

namespace Foundations
namespace GraphIFS

open Topology TopologicalSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι] [Nonempty V] [Nonempty ι]

namespace GIFS

/-- Two GIFS pieces are adjacent when their attractor pieces meet. -/
def Adjacent (G : GIFS ι V) (i j : ι) : Prop :=
  ((G.attractor i : Set V) ∩ (G.attractor j : Set V)).Nonempty

/-- The points obtained from infinite walks from `i`. -/
def WalkSet (G : GIFS ι V) (i : ι) : Set V :=
  {x | ∃ p : GIFS.InfPath G i, x = p.value}

/-- **Address surjectivity ⇒ walk set = attractor.**  Unconditional. -/
theorem walkSet_eq_attractor (G : GIFS ι V) (i : ι) :
    G.WalkSet i = (G.attractor i : Set V) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact p.value_mem_attractor
  · intro hx
    obtain ⟨p, hp⟩ := G.exists_address i hx
    exact ⟨p, hp⟩

/-- If every attractor piece is connected then so is every walk set (they are
equal). -/
theorem isConnected_walkSet_of_isConnected_attractor (G : GIFS ι V)
    (hconn : ∀ i, IsConnected (G.attractor i : Set V)) (i : ι) :
    IsConnected (G.WalkSet i) := by
  rw [walkSet_eq_attractor]
  exact hconn i

end GIFS
end GraphIFS
end Foundations

import Foundations.Substitutions.WilsonTick.FieldContinuumPlacedCopy
import Foundations.Substitutions.WilsonTick.FieldContinuumPisotPlacement

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side}

/-- The history address of one refined occurrence, through the chart:
empty for a clock step, one link otherwise. -/
def occurrenceAddress (L : ℕ) (t : Cover) (Q : PisotSpec.ResetBranching.Tile 4) :
    Finset (PinnedLink L a n) :=
  nativeRailAddresses a n L t {(Q.2,Q.1)}

theorem occurrence_address_card (L : ℕ) (t : Cover) (Q : PisotSpec.ResetBranching.Tile 4) :
    (occurrenceAddress (a := a) (n := n) L t Q).card ≤ 1 :=
  (native_rail_addresses_card_le a n L t _).trans (by simp)

/-- The history addresses of the refined occurrences of a word placed at `c`. -/
def wordAddresses (L : ℕ) (t c : Cover) (w : List Axis) : Finset (PinnedLink L a n) :=
  (Finset.univ : Finset (Fin w.length)).biUnion fun i => occurrenceAddress L t (exchangeOccurrence c w i)

end

end Foundations.Substitutions.WilsonTick

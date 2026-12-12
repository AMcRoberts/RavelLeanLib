import Foundations.Substitutions.ConstructorHistories
import Foundations.Substitutions.ParrySchema

namespace Foundations.Substitutions

/-- Compatibility instance; the history-aware constructor itself is generic. -/
def parryHistorySource (p : ParrySourceParam) :
    HistoryAwareConstructorOutput parrySchema () () p :=
  universalHistoryAwareConstructor parrySchema () () p

theorem parryHistorySource_words (p : ParrySourceParam) :
    (parryHistorySource p).words = p.sigma := by
  rw [(parryHistorySource p).words_are_constructor_words]
  exact parrySchema_derivedSubstitution () () p

end Foundations.Substitutions

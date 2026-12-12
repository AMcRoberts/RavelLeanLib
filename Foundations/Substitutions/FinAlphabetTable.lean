import Foundations.FiniteAdelicCarrier.PrefixSuffixCore

/-! The standard alphabet table of a finite alphabet `Fin n` (substitution-independent). -/

namespace Foundations.Substitutions

open Foundations.FiniteAdelicCarrier.Executable

/-- The alphabet table of a finite alphabet `Fin n`. -/
def finAlphabetTable (n : ℕ) : AlphabetTable (Fin n) where
  letters := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

end Foundations.Substitutions

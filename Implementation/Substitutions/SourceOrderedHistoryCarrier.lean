import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.Substitutions.Dynamics.OrderedWordCarrier

/-!
# The native ordered-history carrier

Keep FOUR tagged ordered words: plus prefix, minus prefix, return-left prefix,
return-right prefix. Counts are a later explicit projection, never the initial
state identification. All source words and global return data remain present.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable
namespace SourcePairReturn

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev OrderedHistorySpace (p : SourceData) := Fin 4 → OrderedWordCarrier.Words (Fin p.N)

def SeedWitness.orderedState {p : SourceData} (s : SeedWitness p) : OrderedHistorySpace p :=
  ![OrderedWordCarrier.word s.plus.pre,OrderedWordCarrier.word s.minus.pre,
    OrderedWordCarrier.word s.returnLeft.pre,OrderedWordCarrier.word s.returnRight.pre]

def orderedCountProjection (p : SourceData) : OrderedHistorySpace p →ₗ[ℚ] (Fin p.N → ℚ) where
  toFun x := OrderedWordCarrier.countProjection (x 1)-OrderedWordCarrier.countProjection (x 0)-
    OrderedWordCarrier.countProjection (x 2)+OrderedWordCarrier.countProjection (x 3)
  map_add' x y := by simp only [Pi.add_apply,map_add]; abel
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,smul_sub,smul_add,RingHom.id_apply]

def orderedHistoryStep (p : SourceData) (ij : pE p × pE p) :
    OrderedHistorySpace p →ₗ[ℚ] OrderedHistorySpace p where
  toFun x := ![
    OrderedWordCarrier.appendRight ((pL p).get ij.1).pre (OrderedWordCarrier.substitute p.sigma (x 0)),
    OrderedWordCarrier.appendRight ((pL p).get ij.2).pre (OrderedWordCarrier.substitute p.sigma (x 1)),
    OrderedWordCarrier.substitute p.sigma (x 2),OrderedWordCarrier.substitute p.sigma (x 3)]
  map_add' x y := by
    funext role
    fin_cases role <;> simp [map_add]
  map_smul' c x := by
    funext role
    fin_cases role <;> simp [map_smul]

/-- Only AFTER keeping the four ordered words do we recover the original
count defect. The return terms are included, with their actual signs. -/
theorem SeedWitness.orderedState_count_projection {p : SourceData} (s : SeedWitness p) :
    orderedCountProjection p s.orderedState = fun a => (s.originalDefect a : ℚ) := by
  simp only [orderedCountProjection,LinearMap.coe_mk,AddHom.coe_mk,
    SeedWitness.orderedState,Matrix.cons_val_zero,Matrix.cons_val_one,
    OrderedWordCarrier.countProjection_word]
  ext a
  simp [OrderedWordCarrier.counts,SeedWitness.originalDefect,SeedWitness.returnVector]
  ring

/-- The actual source-history constructor realizes the word-module action.
This checks the ordered prefixes, not merely their Parikh images. -/
theorem SeedWitness.orderedState_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).orderedState = orderedHistoryStep p ij s.orderedState := by
  funext role
  fin_cases role <;>
    simp [SeedWitness.orderedState,orderedHistoryStep,SeedWitness.extend,Occurrence.extend,
      firstEdge,OrderedWordCarrier.substitute_word,OrderedWordCarrier.appendRight_word]

end
end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

import Implementation.Substitutions.SourceLocalComparison
import Implementation.Substitutions.SourcePeriodicWords
import Foundations.Substitutions.ComponentActions.BackwardContactHistory
import Foundations.Substitutions.ComponentActions.NestedSourceHistory
import Foundations.Substitutions.ComponentActions.HistoryCofinality

/-! An actual inverse contact orbit produces a literal nested original
substitution-word history, uniformly and without multiplicity one. Cofinality
is to be derived from the geometry, not supplied by this constructor. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution Implementation.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Foundations.Substitutions.ComponentActions.CoverFibreTransport
open Foundations.Substitutions.ComponentActions.NestedSourceHistory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def sourceBackwardHistory (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) : History p.sigma where
  ancestor n := (backwardContact (sourceTiling p) z regular r n).val.2
  occurrence n := (pL p).get ((sourceTiling p).pe
    (backwardContact (sourceTiling p) z regular r (n+1)).val
    (backwardContact (sourceTiling p) z regular r (n+1)).property.1)
  actual n := mem_substitutionSteps_valid _ _ (List.get_mem _ _)
  parent n := ((sourceTiling p).pe_spec
    (backwardContact (sourceTiling p) z regular r (n+1)).val
    (backwardContact (sourceTiling p) z regular r (n+1)).property.1).1
  child n := by
    have step := congrArg Prod.snd (backwardContact_step (sourceTiling p) z regular r n)
    rw [(sourceTiling p).pmap_snd _ (backwardContact (sourceTiling p) z regular r (n+1)).property.1] at step
    exact step

theorem sourceBackwardHistory_root (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) :
    (sourceBackwardHistory p z regular r).ancestor 0=r.val.2 := rfl

theorem sourceBackwardHistory_full (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) (n : ℕ) :
    ((sourceBackwardHistory p z regular r).level n).full=
      Foundations.WordSubstitution.substituteIterate p.sigma n
        (backwardContact (sourceTiling p) z regular r n).val.2 :=
  (sourceBackwardHistory p z regular r).level_full n

theorem source_wordQ_expand (p : SourceData) (n : ℕ) (w : List (Fin p.N)) :
    SourcePairReturn.wordQ p (expandWord p.sigma n w)=
      ((sourceBetaIntegerLinear p)^n) (SourcePairReturn.wordQ p w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expandWord,Function.iterate_succ_apply',SourcePairReturn.wordQ_substitute]
    change rationalBetaMul p.ring (SourcePairReturn.wordQ p (expandWord p.sigma n w))=_
    rw [ih,pow_succ',Module.End.mul_apply]
    exact rationalBetaMul_eq_ratAct _ _

/-- The original ordered prefix is the exact arithmetic offset between
the inverse ancestor and the retained root. No localization or prefix term
is removed. -/
theorem sourceBackwardHistory_prefix_charge (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) (n : ℕ) :
    ((sourceBetaIntegerLinear p)^n) (backwardContact (sourceTiling p) z regular r n).val.1.val=
      r.val.1.val+SourcePairReturn.wordQ p ((sourceBackwardHistory p z regular r).level n).pre := by
  induction n with
  | zero => simp [History.level,SourcePairReturn.wordQ_nil,backwardContact]
  | succ n ih =>
    let c := backwardContact (sourceTiling p) z regular r (n+1)
    let H := sourceBackwardHistory p z regular r
    have update := congrArg (fun x : PQ p => x.val) ((sourceTiling p).pmap_fst c.val c.property.1)
    have step := congrArg (fun x : PQ p × Fin p.N => x.1.val)
      (backwardContact_step (sourceTiling p) z regular r n)
    change ((sourceTiling p).pmap c.val).1.val=_ at update step
    rw [update] at step
    have moved : sourceBetaIntegerLinear p c.val.1.val=
        (backwardContact (sourceTiling p) z regular r n).val.1.val+
          SourcePairReturn.wordQ p (H.occurrence n).pre := by
      apply eq_add_of_sub_eq
      exact step
    change ((sourceBetaIntegerLinear p)^(n+1)) c.val.1.val=
      r.val.1.val+SourcePairReturn.wordQ p
        (expandWord p.sigma n (H.occurrence n).pre ++ (H.level n).pre)
    rw [pow_succ,Module.End.mul_apply,moved,map_add,ih,
      SourcePairReturn.wordQ_append,source_wordQ_expand]
    abel

theorem sourcePhi_integer_power (p : SourceData) (n : ℕ) (q : QCoordinateState p.rel.length) :
    (sourceΦ p)^[n] (sourceArithmeticEmbedding p q)=
      sourceArithmeticEmbedding p (((sourceBetaIntegerLinear p)^n) q) := by
  have power : ((sourceBetaIntegerLinear p)^n) q=rationalBetaPowMul p.ring n q := by
    rw [Module.End.pow_apply]
    change (Foundations.Spectral.BetaPrimary.ratAct (sourceCompanion p))^[n] q=_
    exact (rationalBetaPowMul_eq_iterate _ _ _).symm
  rw [power]
  exact sourcePhi_arithmetic_beta_pow p q n

theorem sourcePhi_iterate_sub (p : SourceData) (n : ℕ) (x y : PT p) :
    (sourceΦ p)^[n] (x-y)=(sourceΦ p)^[n] x-(sourceΦ p)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]

theorem sourcePhi_backPoint (p : SourceData) (z : PT p) (n : ℕ) :
    (sourceΦ p)^[n] (backPoint (sourceTiling p) z n)=z :=
  Function.LeftInverse.iterate (fun x => (sourceΦ p).apply_symm_apply x) n z

theorem sourceBackwardHistory_prefix_center (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) (n : ℕ) :
    (sourceΦ p)^[n] (pγ p (backwardContact (sourceTiling p) z regular r n).val.1)=
      sourceArithmeticEmbedding p
        (r.val.1.val+SourcePairReturn.wordQ p ((sourceBackwardHistory p z regular r).level n).pre) := by
  change (sourceΦ p)^[n]
    (sourceArithmeticEmbedding p (backwardContact (sourceTiling p) z regular r n).val.1.val)=_
  rw [sourcePhi_integer_power,sourceBackwardHistory_prefix_charge]

theorem sourceBackwardHistory_right_center (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) (n : ℕ) :
    (sourceΦ p)^[n]
      (pγ p (backwardContact (sourceTiling p) z regular r n).val.1-
        sourceArithmeticEmbedding p (SourcePairReturn.wordQ p
          [(backwardContact (sourceTiling p) z regular r n).val.2]))=
      sourceArithmeticEmbedding p (r.val.1.val-
        SourcePairReturn.wordQ p (r.val.2 :: ((sourceBackwardHistory p z regular r).level n).post)) := by
  let H := sourceBackwardHistory p z regular r
  have label : ∀ k, (H.level k).label=r.val.2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have whole : ((sourceBetaIntegerLinear p)^n)
      (SourcePairReturn.wordQ p [(backwardContact (sourceTiling p) z regular r n).val.2])=
      SourcePairReturn.wordQ p (H.level n).pre+
        SourcePairReturn.wordQ p (r.val.2 :: (H.level n).post) := by
    rw [← source_wordQ_expand,expandWord_singleton,← sourceBackwardHistory_full p z regular r n]
    change SourcePairReturn.wordQ p ((H.level n).pre ++ (H.level n).label :: (H.level n).post)=_
    rw [SourcePairReturn.wordQ_append,label]
  change (sourceΦ p)^[n]
      (sourceArithmeticEmbedding p (backwardContact (sourceTiling p) z regular r n).val.1.val-
        sourceArithmeticEmbedding p (SourcePairReturn.wordQ p
          [(backwardContact (sourceTiling p) z regular r n).val.2]))=_
  rw [sourcePhi_iterate_sub,sourcePhi_integer_power,sourcePhi_integer_power,
    ← map_sub,sourceBackwardHistory_prefix_charge,whole]
  congr 1
  abel

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

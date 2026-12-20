import Implementation.Substitutions.SourceContactCofinality

/-! Arbitrary physical arithmetic shifts inside sufficiently large ACTUAL
ancestor words. Both height-window and completed-tile membership are derived.
This is the geometric producer needed before proving physical return closure.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.CoverFibreTransport
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.ComponentActions
open Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem source_word_value (p : SourceData) (w : List (Fin p.N)) :
    p.expanding.value (SourcePairReturn.wordQ p w)=(w.map p.perronData.omega_dual).sum :=
  value_rationalize_wordPowerBasisVector_sum p.ring p.perronData
    (finAlphabetTable p.N) p.weight p.expanding w

theorem source_beta_power_value (p : SourceData) (n : ℕ) (q : QCoordinateState p.rel.length) :
    p.expanding.value (((sourceBetaIntegerLinear p)^n) q)=p.domain.β^n*p.expanding.value q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change p.expanding.value (Foundations.Spectral.BetaPrimary.ratAct (sourceCompanion p)
      (((sourceBetaIntegerLinear p)^n) q))=_
    rw [← rationalBetaMul_eq_ratAct,p.expanding.beta,p.lam_eq,ih,pow_succ']
    ring

/-- The mass of BOTH literal sides grows beyond any requested physical
distance, uniformly over all later ancestor depths. -/
theorem source_ancestor_masses_unbounded (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z)
    (distance : ℝ) :
    ∃ N : ℕ, ∀ n≥N,
      distance<p.expanding.value (SourcePairReturn.wordQ p
        ((sourceBackwardHistory p z regular r).level n).pre) ∧
      distance<p.expanding.value (SourcePairReturn.wordQ p
        ((sourceBackwardHistory p z regular r).level n).post) := by
  obtain ⟨minimum,positive,lower⟩ := uniform_positive_length p.perronData.omega_dual
    p.perronData.omega_dual_pos r.val.2
  have bound (w : List (Fin p.N)) : minimum*w.length≤p.expanding.value (SourcePairReturn.wordQ p w) := by
    rw [source_word_value]
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]; nlinarith [lower a]
  obtain ⟨R,hR⟩ := exists_nat_gt (distance/minimum)
  have enough : distance < minimum*R := by
    have h := (div_lt_iff₀ positive).mp hR
    nlinarith
  let H := sourceContactCofinalHistory p z regular nonarithmetic r
  refine ⟨H.depthForRadius R,?_⟩
  intro n hn
  have pre := (H.fills R).1.trans ((H.toHistory.pre_suffix _ _ hn).length_le)
  have post := (H.fills R).2.trans ((H.toHistory.post_prefix _ _ hn).length_le)
  constructor
  · exact enough.trans_le ((mul_le_mul_of_nonneg_left (by exact_mod_cast pre) positive.le).trans (bound _))
  · exact enough.trans_le ((mul_le_mul_of_nonneg_left (by exact_mod_cast post) positive.le).trans (bound _))

theorem source_ancestor_height_equations (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z) (n : ℕ) :
    p.domain.β^n * pv p (backwardContact (sourceTiling p) z regular r n).val.1=
      pv p r.val.1+p.expanding.value (SourcePairReturn.wordQ p
        ((sourceBackwardHistory p z regular r).level n).pre) ∧
    p.domain.β^n * p.perronData.omega_dual (backwardContact (sourceTiling p) z regular r n).val.2=
      p.expanding.value (SourcePairReturn.wordQ p ((sourceBackwardHistory p z regular r).level n).pre)+
        p.perronData.omega_dual r.val.2+
          p.expanding.value (SourcePairReturn.wordQ p ((sourceBackwardHistory p z regular r).level n).post) := by
  constructor
  · have h := congrArg p.expanding.value (sourceBackwardHistory_prefix_charge p z regular r n)
    change p.expanding.value (((sourceBetaIntegerLinear p)^n)
      (backwardContact (sourceTiling p) z regular r n).val.1.val)=
      p.expanding.value (r.val.1.val+SourcePairReturn.wordQ p
        ((sourceBackwardHistory p z regular r).level n).pre) at h
    rw [source_beta_power_value,map_add] at h
    exact h
  · let H := sourceBackwardHistory p z regular r
    have h := source_wordQ_expand p n [(backwardContact (sourceTiling p) z regular r n).val.2]
    rw [expandWord_singleton,← sourceBackwardHistory_full p z regular r n] at h
    have value := congrArg p.expanding.value h
    rw [source_beta_power_value] at value
    change p.expanding.value (SourcePairReturn.wordQ p (H.level n).full)=
      p.domain.β^n*p.expanding.value (SourcePairReturn.wordQ p
        [(backwardContact (sourceTiling p) z regular r n).val.2]) at value
    rw [source_word_value p (H.level n).full,source_word_value p [_]] at value
    simp only [List.map_singleton,List.sum_singleton] at value
    have root : ∀ k, (H.level k).label=r.val.2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    change ((H.level n).full.map p.perronData.omega_dual).sum=_ at value
    simp only [PointedHistory.MarkedWord.full,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,root] at value
    rw [source_word_value,source_word_value]
    linarith [value]

/-- Shifted ancestral contacts really belong to the translated completed
carrier. This covers ANY arithmetic shift, with no finite distance cap. -/
theorem source_translated_ancestors (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) :
    ∃ N : ℕ, ∀ n≥N,
      ((backwardContact (sourceTiling p) z regular r n).val.1+backShift (sourceTiling p) shift n,
        (backwardContact (sourceTiling p) z regular r n).val.2) ∈
          (sourceTiling p).cov (backPoint (sourceTiling p) (z+pγ p shift) n) := by
  obtain ⟨N,masses⟩ := source_ancestor_masses_unbounded p z regular nonarithmetic r
    (|pv p r.val.1+pv p shift|+1)
  refine ⟨N,?_⟩
  intro n hn
  let c := backwardContact (sourceTiling p) z regular r n
  have equations := source_ancestor_height_equations p z regular r n
  have mass := masses n hn
  have shifted := backShift_height (sourceTiling p) shift n
  change p.perronData.lam^n * pv p (backShift (sourceTiling p) shift n)=pv p shift at shifted
  rw [p.lam_eq] at shifted
  have factor : 0<p.domain.β^n := pow_pos (lt_trans zero_lt_one p.domain.one_lt) n
  constructor
  · change 0≤pv p (c.val.1+backShift (sourceTiling p) shift n) ∧
      pv p (c.val.1+backShift (sourceTiling p) shift n)<p.perronData.omega_dual c.val.2
    rw [map_add]
    have rootpos := p.perronData.omega_dual_pos r.val.2
    have abslo := neg_abs_le (pv p r.val.1+pv p shift)
    have abshi := le_abs_self (pv p r.val.1+pv p shift)
    constructor <;> nlinarith [equations.1,equations.2,mass.1,mass.2]
  · change backPoint (sourceTiling p) (z+pγ p shift) n-
      pγ p (c.val.1+backShift (sourceTiling p) shift n)∈ptile p c.val.2
    change backPoint (sourceTiling p) (z+(sourceTiling p).γ shift) n-
      (sourceTiling p).γ (c.val.1+backShift (sourceTiling p) shift n)∈(sourceTiling p).tile c.val.2
    rw [backPoint_add_gamma (sourceTiling p) z shift n]
    rw [map_add]
    change backPoint (sourceTiling p) z n+pγ p (backShift (sourceTiling p) shift n)-
      (pγ p c.val.1+pγ p (backShift (sourceTiling p) shift n))∈ptile p c.val.2
    have cancel : backPoint (sourceTiling p) z n+pγ p (backShift (sourceTiling p) shift n)-
        (pγ p c.val.1+pγ p (backShift (sourceTiling p) shift n))=
          backPoint (sourceTiling p) z n-pγ p c.val.1 := by abel
    rw [cancel]
    exact c.property.2

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

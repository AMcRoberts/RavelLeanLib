import Implementation.Substitutions.SourceHierarchyMark
import Foundations.Substitutions.Geometry.LegalWordBounds

/-! Uniform contraction for actual legal segments, even when both their
locations and lengths vary with the inflation level. All quantitative bounds
come from the computed substitution and the law, not caller-supplied estimates. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.LegalWordBounds
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def legalEmbeddingBound (p : ParrySourceParam) (i : Fin p.rel.length) : ℝ :=
  letI : Nonempty (Fin p.scan.N) := ⟨⟨0,p.scan_pos⟩⟩
  2*(maxBlockLength (A := Fin p.scan.N) (hierarchySigma p) : ℝ)*
    maxWeightEval (hierarchyRing p) p.weight (p.domain.embedding i) /
      (1-‖p.domain.embedding i‖)

theorem legal_word_embedding_bound (p : ParrySourceParam) (w : List (Fin p.scan.N))
    (hw : legalWord p w) (i : Fin p.rel.length) (hi : i ≠ p.domain.principal) :
    ‖qEvalCZ (hierarchyRing p) (p.domain.embedding i)
      (wordPowerBasisVector p.rel.length p.weight w)‖ ≤ legalEmbeddingBound p i := by
  letI : Nonempty (Fin p.scan.N) := ⟨⟨0,p.scan_pos⟩⟩
  have hv := p.derived_weightTransport () ()
  change ExactWeightTransportValid (hierarchyRing p) (hierarchySigma p) p.weight at hv
  have hr : (p.domain.embedding i)^p.rel.length =
      -∑ j : Fin p.rel.length, (zcoeff (hierarchyRing p).relation j.val : ℂ)*
        (p.domain.embedding i)^j.val := by
    have hz (j : Fin p.rel.length) : (zcoeff (hierarchyRing p).relation j.val : ℂ) =
        -(p.rel.getD j.val 0 : ℂ) := by
      simp [hierarchyRing,zcoeff,List.getD_eq_getElem?_getD,List.getElem?_map]
    simp_rw [hz,neg_mul,Finset.sum_neg_distrib,neg_neg]
    exact p.domain.roots i
  exact norm_infix_word_eval_le (A := Fin p.scan.N) (hierarchyRing p) (hierarchySigma p) p.weight hv
    (p.derived_nonErasing () ()) (p.domain.embedding i) p.pos hr
    (p.domain.contract i hi) w hw

theorem powerEvaluation_vectorReal (p : ParrySourceParam) (z : ℂ) (v : ZVector) :
    complexPowerEvaluation z (vectorReal (hierarchyRing p) v) = qEvalCZ (hierarchyRing p) z v := by
  simp [complexPowerEvaluation,vectorReal,qEvalCZ,qEvalC,ccoeff,toC,rationalizeZVector]

theorem tileLength_weight_evaluation (p : ParrySourceParam) (b : Fin p.scan.N) :
    tileLength p b = realEvaluation p.domain.β (vectorReal (hierarchyRing p) (p.weight b)) := by
  simp [tileLength,
    Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.wvec,
    qeval,realEvaluation,vectorReal,rationalizeZVector]

theorem word_weight_evaluation (p : ParrySourceParam) (w : List (Fin p.scan.N)) :
    realEvaluation p.domain.β
      (vectorReal (hierarchyRing p) (wordPowerBasisVector p.rel.length p.weight w)) =
        (w.map (tileLength p)).sum := by
  apply Complex.ofReal_injective
  rw [← complexPowerEvaluation_real,powerEvaluation_vectorReal,qEvalCZ_wordPowerBasisVector]
  have hl (b : Fin p.scan.N) : qEvalCZ (hierarchyRing p) (p.domain.β : ℂ) (p.weight b) =
      (tileLength p b : ℂ) := by
    rw [← powerEvaluation_vectorReal,complexPowerEvaluation_real,← tileLength_weight_evaluation]
  simp_rw [hl]
  simpa only [List.map_map,Function.comp_def,Complex.ofRealHom_eq_coe] using
    (map_list_sum Complex.ofRealHom (w.map (tileLength p))).symm

/-- Physical displacement is exactly the evaluation of the finite integer
word weight, at every starting index and every length. -/
theorem configuration_segment_displacement (p : ParrySourceParam) (C : TilingConfiguration p)
    (a : ℤ) (n : ℕ) :
    realEvaluation p.domain.β (vectorReal (hierarchyRing p)
      (wordPowerBasisVector p.rel.length p.weight
        ((List.range n).map fun (j : ℕ) => C.label (a+(j : ℤ))))) =
      C.endpoint (a+(n : ℤ))-C.endpoint a := by
  rw [word_weight_evaluation]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    rw [ih]
    have hx : a+((n+1 : ℕ) : ℤ) = (a+(n : ℤ))+1 := by omega
    rw [hx,C.length_eq]
    ring

/-- This applies in particular to segments between any two ancestor indices
in H.configuration k, without requiring their ancestry to coalesce. -/
theorem configuration_segments_contract (p : ParrySourceParam)
    (C : ℕ → TilingConfiguration p) (start : ℕ → ℤ) (count : ℕ → ℕ) :
    Tendsto (fun k => powerBasisStableProjection p.domain
      ((realGreedyCompanion p.rel).mulVec^[k]
        (vectorReal (hierarchyRing p) (wordPowerBasisVector p.rel.length p.weight
          ((List.range (count k)).map fun (j : ℕ) => (C k).label (start k+(j : ℤ)))))))
      atTop (nhds 0) := by
  let M := ∑ i : Fin p.rel.length, |legalEmbeddingBound p i|
  apply powerBasisStableProjection_varying_iterates_tendsto_zero p.domain p.law _ M
  intro k i hi
  rw [powerEvaluation_vectorReal]
  have hw : legalWord p ((List.range (count k)).map fun (j : ℕ) =>
      (C k).label (start k+(j : ℤ))) := by
    have hh := (C k).legal (start k) (count k)
    simp only [bind_pure_comp] at hh
    change legalWord p (((List.range (count k)).map fun (n : ℕ) => (n : ℤ)).map
      fun (j : ℤ) => (C k).label (start k+j)) at hh
    simpa only [List.map_map,Function.comp_def] using hh
  have hb := legal_word_embedding_bound p _ hw i hi
  apply hb.trans
  apply (le_abs_self _).trans
  dsimp only [M]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (legalEmbeddingBound p j)) (Finset.mem_univ i)

end Implementation.Substitutions.SourceCoordinates

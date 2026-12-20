import Implementation.Substitutions.SourceArithmeticDensity
import Foundations.Substitutions.Geometry.ExactGammaIntegerCut

/-! Representation by a finite INTEGER cut, with an arbitrary Gamma tail. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Filter Topology
open Foundations.RauzyTiling
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A letter on a cycle of the head map: zero lies in its exact set. -/
noncomputable def seedLetter (p : SourceData) : Fin p.N :=
  haveI : Nonempty (Fin p.N) := ⟨⟨0,p.N_pos⟩⟩
  Classical.choose (exists_head_cycle p.sigma p.nonErasing)

theorem source_zero_exactQ (p : SourceData) :
    (0 : StrandLattice (Fin p.N)) ∈ exactQ (p.sigma) (seedLetter p) := by
  haveI : Nonempty (Fin p.N) := ⟨⟨0,p.N_pos⟩⟩
  obtain ⟨k,hk,hcyc⟩ := Classical.choose_spec (exists_head_cycle p.sigma p.nonErasing)
  exact zero_mem_exactQ_of_head_cycle p.sigma p.nonErasing _ k hk hcyc

theorem source_positive_finite_integer_cut (p : SourceData)
    (q : QCoordinateState p.rel.length) (hq : q ∈ sourceLocalizedGroup p)
    (hpos : 0 ≤ p.expanding.value q) :
    ∃ (b : Fin p.N) (r : QCoordinateState p.rel.length) (v : StrandLattice (Fin p.N)),
      (r,b) ∈ sourceGamma p ∧ v ∈ exactQ (p.sigma) b ∧
      q = rationalizeZVector p.rel.length (sourceWeightedBase p v)+r := by
  let R := p.ring
  let P := p.perronData
  let E := p.expanding
  let a : Fin p.N := seedLetter p
  have ht := (tendsto_pow_atTop_atTop_of_one_lt P.lam_gt_one).atTop_mul_const (P.omega_dual_pos a)
  obtain ⟨k,hk⟩ := (ht.eventually_ge_atTop (E.value q+1)).exists
  let q0 := betaInvPow R k q
  have hc : (zcoeff R.relation 0 : ℚ) ≠ 0 := by exact_mod_cast p.rel0_neg_ne
  have hq0 : q0 ∈ betaLocalizedReturnCarrier R
      (p.sigma) (finAlphabetTable p.N) p.weight :=
    betaInvPow_mem_localized R _ _ _ p.pos hc q hq k
  have hback : rationalBetaPowMul R k q0 = q :=
    rationalBetaPowMul_betaInvPow R hc p.pos k q
  have hval : P.lam^k*E.value q0 = E.value q := by
    rw [← expanding_betaPow R _ _ _ P E k q0,hback]
  have hpow : 0 < P.lam^k := pow_pos (by linarith [P.lam_gt_one]) k
  have hstart : (q0,a) ∈ exactGammaStates R
      (p.sigma) (finAlphabetTable p.N) p.weight P E := by
    refine ⟨hq0,?_,?_⟩
    · nlinarith
    · nlinarith
  obtain ⟨b,r,v,hr,hv,he⟩ := exactGamma_integer_cut R
    (p.sigma) (finAlphabetTable p.N) p.weight P E
    p.nonErasing p.weightTransport p.prefixReturns
    a (source_zero_exactQ p) q0 hstart k
  refine ⟨b,r,v,hr,hv,?_⟩
  rw [hback] at he
  exact he

theorem sourcePositiveLocalizedRepresentation : SourcePositiveLocalizedRepresentation := by
  intro p z hz
  obtain ⟨q,hq,hpos,hval⟩ := hz
  obtain ⟨b,r,v,hr,hv,hcut⟩ := source_positive_finite_integer_cut p q hq hpos
  apply Set.mem_iUnion.mpr
  refine ⟨⟨(r,b),hr⟩,?_⟩
  change z.val.val ∈ translatedTile (sourceMTPieces p b) (sourceGammaTranslation p r)
  refine ⟨sourceMTPoint p v,?_,?_⟩
  · exact subset_closure ⟨v,hv,rfl⟩
  · have hg := congrArg (sourceArithmeticEmbedding p) hcut
    rw [map_add] at hg
    have he : (sourceArithmeticEmbedding p (rationalizeZVector p.rel.length (sourceWeightedBase p v))).val =
        sourceMTPoint p v := by
      rw [sourceMTPoint_formula]
      apply Prod.ext
      · change Foundations.Spectral.RationalLyapunov.powerBasisStableProjection p.domain _ = _
        congr 1
      · funext i
        change Foundations.Spectral.BetaPrimary.mk _ _ _ = Foundations.Spectral.BetaPrimary.mk _ _ _
        congr 1
    have hg' := congrArg Subtype.val hg
    change sourceGammaTranslation p q =
      (sourceArithmeticEmbedding p (rationalizeZVector p.rel.length (sourceWeightedBase p v))).val +
        sourceGammaTranslation p r at hg'
    rw [he] at hg'
    exact hval.trans hg'

theorem sourceArithmeticCover_dense (p : SourceData) : Dense (sourceArithmeticCover p) :=
  (sourcePositiveLocalizedDensity p).mono (sourcePositiveLocalizedRepresentation p)

/-- Coverage now has just one remaining arithmetic obligation: local
finiteness of the Gamma-translated compact pieces. Property (F) is absent. -/
theorem sourceArithmeticGammaCoverage_of_localFiniteness
    (hlocal : SourceGammaLocalFiniteness) : SourceArithmeticGammaCoverage :=
  sourceArithmeticGammaCoverage_of_arithmetic sourcePositiveLocalizedDensity
    sourcePositiveLocalizedRepresentation hlocal

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

import Implementation.Substitutions.ParryArithmeticDensity
import Foundations.Substitutions.Geometry.ExactGammaIntegerCut

/-! Representation by a finite INTEGER cut, with an arbitrary Gamma tail. -/
namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions Foundations.Substitutions.ParryReturn
open Foundations.Substitutions.ParryEndpoint Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
open Filter Topology
open Foundations.RauzyTiling
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem parry_zero_exactQ (p : ParrySourceParam) :
    (0 : StrandLattice (Fin p.scan.N)) ∈
      exactQ (derivedSubstitution (parrySchema.at () ()) p) ⟨0,p.scan_pos⟩ := by
  have hd := p.canonicalOrbit.first_digit_pos p.scan_pos
  obtain ⟨d,heq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hd)
  have hform := parrySubstitution_formula p.scan.digits p.scan.N p.scan.wrap p.scan_pos
    (⟨0,p.scan_pos⟩ : Fin p.scan.N)
  rw [heq,List.replicate_succ,List.cons_append] at hform
  rw [parrySchema_derivedSubstitution]
  apply zero_mem_exactQ_of_head_selfloop p.sigma ⟨0,p.scan_pos⟩ _
  exact hform

theorem parry_positive_finite_integer_cut (p : ParrySourceParam)
    (q : QCoordinateState p.1.length) (hq : q ∈ parryLocalizedGroup p)
    (hpos : 0 ≤ (p.expanding () ()).value q) :
    ∃ (b : Fin p.scan.N) (r : QCoordinateState p.1.length) (v : StrandLattice (Fin p.scan.N)),
      (r,b) ∈ parryGamma p ∧ v ∈ exactQ (derivedSubstitution (parrySchema.at () ()) p) b ∧
      q = rationalizeZVector p.1.length (parryWeightedBase p v)+r := by
  let R := parrySchema.basis () () p
  let P := p.perronData () ()
  let E := p.expanding () ()
  let a : Fin p.scan.N := ⟨0,p.scan_pos⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt P.lam_gt_one).atTop_mul_const (P.omega_dual_pos a)
  obtain ⟨k,hk⟩ := (ht.eventually_ge_atTop (E.value q+1)).exists
  let q0 := betaInvPow R k q
  have hc : (zcoeff R.relation 0 : ℚ) ≠ 0 := p.rel0_neg_ne
  have hq0 : q0 ∈ betaLocalizedReturnCarrier R
      (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight :=
    betaInvPow_mem_localized R _ _ _ p.pos hc q hq k
  have hback : rationalBetaPowMul R k q0 = q :=
    rationalBetaPowMul_betaInvPow R hc p.pos k q
  have hval : P.lam^k*E.value q0 = E.value q := by
    rw [← expanding_betaPow R _ _ _ P E k q0,hback]
  have hpow : 0 < P.lam^k := pow_pos (by linarith [P.lam_gt_one]) k
  have hstart : (q0,a) ∈ exactGammaStates R
      (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight P E := by
    refine ⟨hq0,?_,?_⟩
    · nlinarith
    · nlinarith
  obtain ⟨b,r,v,hr,hv,he⟩ := exactGamma_integer_cut R
    (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight P E
    (p.derived_nonErasing () ()) (p.derived_weightTransport () ()) (p.derived_returnLattice () ())
    a (parry_zero_exactQ p) q0 hstart k
  refine ⟨b,r,v,hr,hv,?_⟩
  rw [hback] at he
  exact he

theorem parryPositiveLocalizedRepresentation : ParryPositiveLocalizedRepresentation := by
  intro p z hz
  obtain ⟨q,hq,hpos,hval⟩ := hz
  obtain ⟨b,r,v,hr,hv,hcut⟩ := parry_positive_finite_integer_cut p q hq hpos
  apply Set.mem_iUnion.mpr
  refine ⟨⟨(r,b),hr⟩,?_⟩
  change z.val.val ∈ translatedTile (parryMTPieces p b) (parryGammaTranslation p r)
  refine ⟨parryMTPoint p v,?_,?_⟩
  · change parryMTPoint p v ∈ closure ((parryBoundary p).nativeQRealization.qImage b)
    exact subset_closure ⟨v,hv,rfl⟩
  · have hg := congrArg (parryArithmeticEmbedding p) hcut
    rw [map_add] at hg
    have he : (parryArithmeticEmbedding p (rationalizeZVector p.1.length (parryWeightedBase p v))).val =
        parryMTPoint p v := by
      rw [parryMTPoint_formula]
      apply Prod.ext
      · change Foundations.Spectral.RationalLyapunov.powerBasisStableProjection p.domain _ = _
        congr 1
      · funext i
        change Foundations.Spectral.BetaPrimary.mk _ _ _ = Foundations.Spectral.BetaPrimary.mk _ _ _
        congr 1
    have hg' := congrArg Subtype.val hg
    change parryGammaTranslation p q =
      (parryArithmeticEmbedding p (rationalizeZVector p.1.length (parryWeightedBase p v))).val +
        parryGammaTranslation p r at hg'
    rw [he] at hg'
    exact hval.trans hg'

theorem parryArithmeticCover_dense (p : ParrySourceParam) : Dense (parryArithmeticCover p) :=
  (parryPositiveLocalizedDensity p).mono (parryPositiveLocalizedRepresentation p)

/-- Coverage now has just one remaining arithmetic obligation: local
finiteness of the Gamma-translated compact pieces. Property (F) is absent. -/
theorem parryArithmeticGammaCoverage_of_localFiniteness
    (hlocal : ParryGammaLocalFiniteness) : ParryArithmeticGammaCoverage :=
  parryArithmeticGammaCoverage_of_arithmetic parryPositiveLocalizedDensity
    parryPositiveLocalizedRepresentation hlocal

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

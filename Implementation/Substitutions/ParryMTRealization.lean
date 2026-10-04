import Implementation.Substitutions.ParryFinalConclusion
import Foundations.Substitutions.Geometry.UnimodularSpecialization
import Foundations.Substitutions.Geometry.StableIntegerSeparation

/-! # From the closed Parry Boundary to the full MT history target

These declarations fill the existing geometric bridge namespaces. They are
inflation/shift semiconjugacies, not an invented real translation flow.
Injectivity is stated through the actual power-basis weight kernel, never
through the trivial return-lattice solenoid.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization

open Foundations Foundations.WordSubstitution Foundations.Substitutions
open Foundations.Substitutions.Semantics Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Spectral.RationalLyapunov
open Implementation.Substitutions
open Foundations.Spectral.BetaPrimary

namespace GeometricRealization

abbrev parryMTTarget (p : ParrySourceParam) : Type :=
  (Fin p.1.length → ℝ) × betaLocal ⟨p.1.length,p.1.map Neg.neg⟩

def parryWeightedBase (p : ParrySourceParam) (x : StrandLattice (Fin p.scan.N)) : ZVector :=
  latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight x

noncomputable def parryMTPoint (p : ParrySourceParam)
    (x : StrandLattice (Fin p.scan.N)) : parryMTTarget p :=
  (parryBoundary p).nativeQRealization.point x

theorem parryMTPoint_formula (p : ParrySourceParam) (x : StrandLattice (Fin p.scan.N)) :
    parryMTPoint p x =
      (powerBasisStableProjection p.domain
        (vectorReal ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p x)),
       fun i => betaPoint ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p x) i) := rfl

theorem parry_ring_rel0_ne (p : ParrySourceParam) :
    zcoeff (⟨p.1.length,p.1.map Neg.neg⟩ : ExactPowerBasisRing).relation 0 ≠ 0 := by
  have := p.rel0_neg_ne
  simpa using this

/-- A zero-digit carrier edge encodes the linear inflation action. No
claim is made that this synthetic edge is an occurrence in sigma. -/
def zeroCarrierEdge (p : ParrySourceParam) : PrefixSuffixStep (Fin p.scan.N) :=
  ⟨⟨0,p.scan_pos⟩,⟨0,p.scan_pos⟩,[],[]⟩

noncomputable def parryMTInflate (p : ParrySourceParam) : parryMTTarget p → parryMTTarget p :=
  fun z => ((realGreedyCompanion p.1).mulVec z.1,
    fun i => primAct ((betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i)
      (betaCompanionMatrix ⟨p.1.length,p.1.map Neg.neg⟩)
      (companion_det_ne_zero _ p.pos (parry_ring_rel0_ne p)) (z.2 i))

theorem parryMTPoint_incidence (p : ParrySourceParam) (x : StrandLattice (Fin p.scan.N)) :
    parryMTPoint p ((incidenceMatrixInt p.sigma).mulVec x) = parryMTInflate p (parryMTPoint p x) := by
  have hw : ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩ p.sigma p.weight := by
    have h := p.derived_weightTransport () ()
    change ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩
      (derivedSubstitution (parrySchema.at () ()) p) p.weight at h
    exact (congrArg (fun sigma : Substitution (Fin p.scan.N) =>
      ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩ sigma p.weight)
      (parrySchema_derivedSubstitution () () p)).mp h
  have ht := latticePowerBasisVector_incidence_of_weightTransport
    (⟨p.1.length,p.1.map Neg.neg⟩ : ExactPowerBasisRing) (finAlphabetTable p.scan.N) p.sigma p.weight hw x
  change parryWeightedBase p ((incidenceMatrixInt p.sigma).mulVec x) =
    (⟨p.1.length,p.1.map Neg.neg⟩ : ExactPowerBasisRing).betaMul (parryWeightedBase p x) at ht
  rw [parryMTPoint_formula,parryMTPoint_formula]
  unfold parryMTInflate
  rw [ht,vectorReal_betaMul,powerBasisStableProjection_commutes p.domain p.law]
  congr 1
  funext i
  unfold betaPoint
  rw [primAct_mk]
  congr 1
  rw [padicPoint_betaMul _ _ p.pos]
  rfl

noncomputable def parryStrandRealization (p : ParrySourceParam)
    (g : FiniteStrand (Fin p.scan.N)) : parryMTTarget p := parryMTPoint p g.base

theorem parryStrandRealization_inflate (p : ParrySourceParam) (g : FiniteStrand (Fin p.scan.N)) :
    parryStrandRealization p (substituteStrand p.sigma g) =
      parryMTInflate p (parryStrandRealization p g) := parryMTPoint_incidence p g.base

noncomputable def parryHistoryRealization (p : ParrySourceParam)
    (x : NaturalExtension (substituteStrand p.sigma)) : NaturalExtension (parryMTInflate p) :=
  NaturalExtension.map (parryStrandRealization p) (parryStrandRealization_inflate p) x

theorem parryHistoryRealization_forward (p : ParrySourceParam)
    (x : NaturalExtension (substituteStrand p.sigma)) :
    parryHistoryRealization p x.forward = (parryHistoryRealization p x).forward :=
  NaturalExtension.map_forward _ _ x

noncomputable def parryHistoryPoint (p : ParrySourceParam)
    (x : NaturalExtension (substituteStrand p.sigma)) : parryMTTarget p :=
  parryMTPoint p (x.coord 0).base

theorem parryHistoryPoint_forward (p : ParrySourceParam)
    (x : NaturalExtension (substituteStrand p.sigma)) :
    parryHistoryPoint p x.forward = parryMTInflate p (parryHistoryPoint p x) :=
  parryMTPoint_incidence p (x.coord 0).base

/-- Degree one: `β` is the integer `a ≥ 2`, the stable space is zero, and at a prime
dividing `a` the unit part of the local space vanishes, so the β-primary coordinate is
injective on integer vectors. -/
theorem parry_degreeOne_point_injective (p : ParrySourceParam)
    (hdeg : ¬ 2 ≤ p.1.length) (x y : StrandLattice (Fin p.scan.N))
    (h : ((powerBasisStableProjection p.domain
        (vectorReal ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p x)),
      fun i => betaPoint ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p x) i) :
        parryMTTarget p) =
      ((powerBasisStableProjection p.domain
        (vectorReal ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p y)),
      fun i => betaPoint ⟨p.1.length,p.1.map Neg.neg⟩ (parryWeightedBase p y) i) :
        parryMTTarget p)) :
    parryWeightedBase p x = parryWeightedBase p y := by
  have hlen : p.1.length = 1 := by have := p.pos; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  set R : ExactPowerBasisRing := ⟨p.1.length,p.1.map Neg.neg⟩ with hR
  -- β is the integer a, and a ≥ 2
  have hbeta : p.domain.β = (a : ℝ) := by
    have hh := p.domain.root
    rw [Fin.sum_univ_eq_sum_range (fun i => ((p.1.getD i 0 : ℤ) : ℝ) * p.domain.β ^ i)
      p.1.length, hlen] at hh
    simpa [ha] using hh
  have ha2 : 2 ≤ a := by
    have := p.domain.one_lt
    rw [hbeta] at this
    have : (1 : ℝ) < a := this
    exact_mod_cast (by exact_mod_cast this : (1 : ℤ) < a)
  have hz : zcoeff R.relation 0 = -a := by
    show zcoeff (p.1.map Neg.neg) 0 = -a
    rw [ha]; simp [zcoeff]
  -- a prime dividing a
  have hne : a.natAbs ≠ 0 := by omega
  have hq : (Nat.minFac a.natAbs) ∈ betaPrimes R := by
    refine List.mem_dedup.2 ?_
    rw [hz, Int.natAbs_neg, Nat.mem_primeFactorsList hne]
    refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.1 hq
  haveI : Fact (Nat.Prime ((betaPrimes R).get i0)) := betaPrime_fact R i0
  have hdvd : (((betaPrimes R).get i0 : ℕ) : ℤ) ∣ a := by
    rw [hi0]
    exact Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have hsmall : ‖((a : ℤ) : ℚ_[(betaPrimes R).get i0])‖ < 1 :=
    (Padic.norm_intCast_lt_one_iff).2 hdvd
  have hbot : unitPart ((betaPrimes R).get i0) (betaCompanionMatrix R) = ⊥ := by
    refine unitPart_eq_bot _ _ (norm_nonneg _) hsmall fun i j => ?_
    have hi : i.1 = 0 := by have := i.2; change i.1 < p.1.length at this; omega
    have hj : j.1 = 0 := by have := j.2; change j.1 < p.1.length at this; omega
    rw [betaCompanionMatrix_apply]
    have hj' : j.1 = R.rank - 1 := by
      change j.1 = p.1.length - 1; omega
    rw [if_pos hj', hi, hz]
    simp
  have hloc := congrFun (congrArg Prod.snd h) i0
  have hinj := mk_injective_of_unitPart_eq_bot _ _ hbot
  have hpt : padicPoint R ((betaPrimes R).get i0) (parryWeightedBase p x) =
      padicPoint R ((betaPrimes R).get i0) (parryWeightedBase p y) := hinj hloc
  apply list_eq_of_zcoeff (latticePowerBasisVector_length _ _ _ _)
    (latticePowerBasisVector_length _ _ _ _)
  intro i hi
  have hc := congrFun hpt (⟨i,hi⟩ : Fin p.1.length)
  change ((zcoeff (parryWeightedBase p x) i : ℤ) : ℚ_[(betaPrimes R).get i0]) =
    ((zcoeff (parryWeightedBase p y) i : ℤ) : ℚ_[(betaPrimes R).get i0]) at hc
  exact_mod_cast hc

/-- Point equality is weight equality, for every relation.  For degree at least two the
stable factor alone separates (`β` is irrational); in degree one the stable space is zero
and the β-primary local factor separates, the unit part vanishing at a prime dividing `β`. -/
theorem parryMTPoint_eq_iff_weight_eq (p : ParrySourceParam)
    (x y : StrandLattice (Fin p.scan.N)) :
    parryMTPoint p x = parryMTPoint p y ↔ parryWeightedBase p x = parryWeightedBase p y := by
  constructor
  · intro h
    rw [parryMTPoint_formula,parryMTPoint_formula] at h
    by_cases hdeg : 2 ≤ p.1.length
    · have hirr := Foundations.Substitutions.Geometry.greedyDomain_beta_irrational p.domain
        p.law.1 hdeg
      have hs := congrArg Prod.fst h
      have hint := Foundations.Substitutions.Geometry.powerBasisStableProjection_injective_on_integers
        p.domain p.law hirr (fun i => zcoeff (parryWeightedBase p x) i.val)
        (fun i => zcoeff (parryWeightedBase p y) i.val) hs
      apply list_eq_of_zcoeff (latticePowerBasisVector_length _ _ _ _)
        (latticePowerBasisVector_length _ _ _ _)
      intro i hi
      exact congrFun hint (⟨i,hi⟩ : Fin p.1.length)
    · exact parry_degreeOne_point_injective p hdeg x y h
  · intro h
    rw [parryMTPoint_formula,parryMTPoint_formula,h]

theorem parryHistoryPoint_injective_iff_weight_separation (p : ParrySourceParam) :
    Function.Injective (parryHistoryPoint p) ↔
      ∀ x y : NaturalExtension (substituteStrand p.sigma),
        parryWeightedBase p (x.coord 0).base = parryWeightedBase p (y.coord 0).base → x = y := by
  constructor
  · intro hi x y hw
    exact hi ((parryMTPoint_eq_iff_weight_eq p _ _).mpr hw)
  · intro hs x y he
    exact hs x y ((parryMTPoint_eq_iff_weight_eq p _ _).mp he)

theorem parryMTPoint_stable_kernel (p : ParrySourceParam) (x : StrandLattice (Fin p.scan.N)) :
    realEvaluation p.domain.β (parryMTPoint p x).1 = 0 := by
  rw [parryMTPoint_formula]
  exact powerBasisStableProjection_kernel p.domain p.law _

end GeometricRealization

namespace MinervinoThuswaldnerBridge

open GeometricRealization Foundations.Substitutions.Geometry.ExactGamma Foundations.RauzyTiling

noncomputable def parryGamma (p : ParrySourceParam) :
    Set (QCoordinateState p.1.length × Fin p.scan.N) :=
  exactGammaStates (parrySchema.basis () () p) (derivedSubstitution (parrySchema.at () ()) p)
    (finAlphabetTable p.scan.N) p.weight (p.perronData () ()) (p.expanding () ())

noncomputable def parryGammaTranslation (p : ParrySourceParam)
    (q : QCoordinateState p.1.length) : parryMTTarget p :=
  (powerBasisStableProjection p.domain (fun i => (q i : ℝ)),
    fun i => mk ((betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i)
      (betaCompanionMatrix ⟨p.1.length,p.1.map Neg.neg⟩)
      (fun j => (q j : ℚ_[(betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i])))

noncomputable def parryMTPieces (p : ParrySourceParam) (b : Fin p.scan.N) : Set (parryMTTarget p) :=
  (parryConclusionWitness p).certificate.mtSubtile b

noncomputable def parryMTTranslations (p : ParrySourceParam) : Set (parryMTTarget p × Fin p.scan.N) :=
  (fun qb => (parryGammaTranslation p qb.1,qb.2)) '' parryGamma p

def parryStableKernel (p : ParrySourceParam) : Set (parryMTTarget p) :=
  {z | realEvaluation p.domain.β z.1 = 0}

theorem parryStableKernel_closed (p : ParrySourceParam) : IsClosed (parryStableKernel p) := by
  apply isClosed_eq
  · unfold realEvaluation;fun_prop
  · fun_prop

/-- The actual relative carrier is the stable kernel with all selected local
coordinates, not the ambient power-basis real vector space. -/
def parryRelativeSubgroup (p : ParrySourceParam) : AddSubgroup (parryMTTarget p) where
  carrier := parryStableKernel p
  zero_mem' := by simp [parryStableKernel,realEvaluation]
  add_mem' := by
    intro x y hx hy
    change realEvaluation p.domain.β x.1 = 0 at hx
    change realEvaluation p.domain.β y.1 = 0 at hy
    change realEvaluation p.domain.β (x.1+y.1) = 0
    simp only [realEvaluation,Pi.add_apply,add_mul,Finset.sum_add_distrib] at hx hy ⊢
    rw [hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change realEvaluation p.domain.β x.1 = 0 at hx
    change realEvaluation p.domain.β (-x.1) = 0
    simpa [realEvaluation,Finset.sum_neg_distrib] using congrArg Neg.neg hx

abbrev parryRelativeMTTarget (p : ParrySourceParam) : Type := parryRelativeSubgroup p

instance parryRelativeMTTarget_proper (p : ParrySourceParam) :
    ProperSpace (parryRelativeMTTarget p) :=
  ProperSpace.of_isClosed (parryStableKernel_closed p)

theorem parryMTPieces_subset_stableKernel (p : ParrySourceParam) (b : Fin p.scan.N) :
    parryMTPieces p b ⊆ parryStableKernel p := by
  change closure ((parryBoundary p).nativeQRealization.qImage b) ⊆ parryStableKernel p
  apply closure_minimal _ (parryStableKernel_closed p)
  rintro z ⟨x,hx,rfl⟩
  exact parryMTPoint_stable_kernel p x

theorem parryTranslatedPieces_subset_stableKernel (p : ParrySourceParam)
    (q : QCoordinateState p.1.length) (b : Fin p.scan.N) :
    translatedTile (parryMTPieces p b) (parryGammaTranslation p q) ⊆ parryStableKernel p := by
  rintro z ⟨x,hx,rfl⟩
  have ht := powerBasisStableProjection_kernel p.domain p.law (fun i => (q i : ℝ))
  have hs := parryMTPieces_subset_stableKernel p b hx
  change realEvaluation p.domain.β x.1 = 0 at hs
  change realEvaluation p.domain.β (x.1+(parryGammaTranslation p q).1) = 0
  simp only [realEvaluation,Pi.add_apply,add_mul,Finset.sum_add_distrib] at hs ht ⊢
  change (∑ i, x.1 i*p.domain.β^i.val)+
    (∑ i, powerBasisStableProjection p.domain (fun i => (q i : ℝ)) i*p.domain.β^i.val) = 0
  rw [hs,ht,zero_add]

/-- Coverage of the current ambient target is impossible, not a missing
measure argument: every tile and Gamma translation has zero beta coordinate. -/
theorem parryMT_not_ambient_tiling (p : ParrySourceParam) (Ω : Set (parryMTTarget p)) :
    ¬ isTilingOn Ω (parryMTPieces p) (parryMTTranslations p) := by
  intro h
  have hcover := h.1
  let z : parryMTTarget p := (Pi.single (⟨0,p.pos⟩ : Fin p.1.length) 1,0)
  have hz : z ∈ tileCover (parryMTPieces p) (parryMTTranslations p) := by rw [← hcover];trivial
  obtain ⟨w,hw,hm⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨qb,hqb,rfl⟩ := hw
  have hker := parryTranslatedPieces_subset_stableKernel p qb.1 qb.2 hm
  change realEvaluation p.domain.β z.1 = 0 at hker
  have he : realEvaluation p.domain.β z.1 = 1 := by simp [z,realEvaluation,Pi.single_apply]
  rw [he] at hker
  exact one_ne_zero hker

/-- Exact coverage at every point of the proper relative carrier. This is
stated, NOT assumed. The local factors are now beta-primary quotients;
geometric coverage still requires localized arithmetic approximation and
representation, not merely contraction of those factors. -/
def ParryMTGammaCoverage : Prop :=
  ∀ p : ParrySourceParam, ∀ z : parryRelativeMTTarget p,
      ∃ qb, qb ∈ parryGamma p ∧
        z.val ∈ translatedTile (parryMTPieces p qb.2) (parryGammaTranslation p qb.1)

theorem parryMTGammaCoverage_iff : ParryMTGammaCoverage ↔
    ∀ p : ParrySourceParam, ∀ z : parryMTTarget p,
      realEvaluation p.domain.β z.1 = 0 →
        ∃ qb, qb ∈ parryGamma p ∧
          z ∈ translatedTile (parryMTPieces p qb.2) (parryGammaTranslation p qb.1) := by
  constructor
  · intro h p z hz
    exact h p ⟨z,hz⟩
  · intro h p z
    exact h p z.val z.property

/-- Existing numerical tiling criterion, exposed in the previously empty
bridge namespace.  The tiling is exact off the tile boundaries (`offBoundary`).  The block `M`
is produced for every admitted relation by `parryMultipleTilingBlock`
(`ParryTilingBlock.lean`): covering, local finiteness and the constant multiplicity are
theorems. -/
theorem tiling_of_unique_cover {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations) (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations) (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations → x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    isTilingOn (offBoundary M.pieces M.translations) M.pieces M.translations :=
  Foundations.MinervinoThuswaldnerBridge.isTiling_of_unique_cover M x hxoff q0 hq0 hx0 huniq

end MinervinoThuswaldnerBridge

namespace FlowSpectrum

/-- No flow instance is fabricated for discrete strand histories. Once
genuine inflation-flow systems and a faithful geometric realization are
constructed, the existing eigenfamily separation theorem applies here. -/
theorem eigenfamily_separation_of_faithful_realization {X Y I : Type*}
    {S : InflationFlowSystem X} {T : InflationFlowSystem Y}
    (R : Foundations.GeometricRealization.Realization S T) (hi : Function.Injective R.toFun)
    (freq : I → ℝ) (f : I → Y → ℂ)
    (he : ∀ i, IsFlowEigenfunction T.toRealFlow (freq i) (f i))
    (hs : ∀ y1 y2, (∀ i, f i y1 = f i y2) → y1 = y2) :
    (∀ i, IsFlowEigenfunction S.toRealFlow (freq i) ((f i) ∘ R.toFun)) ∧
      ∀ x1 x2, (∀ i, f i (R.toFun x1) = f i (R.toFun x2)) → x1 = x2 :=
  R.pullback_eigenfamily_separates hi freq f he hs

end FlowSpectrum
end Foundations.Substitutions.Geometry.UnimodularSpecialization

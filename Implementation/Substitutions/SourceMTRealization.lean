import Implementation.Substitutions.SourceLocalFactor
import Foundations.Substitutions.SourceData
import Foundations.Substitutions.Geometry.StableIntegerSeparation

/-! # The full MT history target of a source (any substitution over an irreducible Pisot relation)

These declarations fill the existing geometric bridge namespaces. They are
inflation/shift semiconjugacies, not an invented real translation flow.
Injectivity is stated through the actual power-basis weight kernel, never
through the trivial return-lattice solenoid.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation

open Foundations Foundations.WordSubstitution Foundations.Substitutions
open Foundations.Substitutions.Semantics Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Spectral.RationalLyapunov
open Implementation.Substitutions
open Foundations.Spectral.BetaPrimary

namespace GeometricRealization

abbrev sourceMTTarget (p : SourceData) : Type :=
  (Fin p.rel.length → ℝ) × betaLocal p.ring

def sourceWeightedBase (p : SourceData) (x : StrandLattice (Fin p.N)) : ZVector :=
  latticePowerBasisVector p.rel.length (finAlphabetTable p.N) p.weight x

noncomputable def sourceMTPoint (p : SourceData)
    (x : StrandLattice (Fin p.N)) : sourceMTTarget p :=
  (powerBasisStableProjection p.domain (vectorReal p.ring (sourceWeightedBase p x)),
    fun i => betaPoint p.ring (sourceWeightedBase p x) i)

theorem sourceMTPoint_formula (p : SourceData) (x : StrandLattice (Fin p.N)) :
    sourceMTPoint p x =
      (powerBasisStableProjection p.domain
        (vectorReal p.ring (sourceWeightedBase p x)),
       fun i => betaPoint p.ring (sourceWeightedBase p x) i) := rfl

theorem source_ring_rel0_ne (p : SourceData) :
    zcoeff (p.ring : ExactPowerBasisRing).relation 0 ≠ 0 := by
  have := p.rel0_neg_ne
  simpa using this

/-- A zero-digit carrier edge encodes the linear inflation action. No
claim is made that this synthetic edge is an occurrence in sigma. -/
def zeroCarrierEdge (p : SourceData) : PrefixSuffixStep (Fin p.N) :=
  ⟨⟨0,p.N_pos⟩,⟨0,p.N_pos⟩,[],[]⟩

noncomputable def sourceMTInflate (p : SourceData) : sourceMTTarget p → sourceMTTarget p :=
  fun z => ((realGreedyCompanion p.rel).mulVec z.1,
    fun i => primAct ((betaPrimes p.ring).get i)
      (betaCompanionMatrix p.ring)
      (companion_det_ne_zero _ p.pos (source_ring_rel0_ne p)) (z.2 i))

theorem sourceMTPoint_incidence (p : SourceData) (x : StrandLattice (Fin p.N)) :
    sourceMTPoint p ((incidenceMatrixInt p.sigma).mulVec x) = sourceMTInflate p (sourceMTPoint p x) := by
  have hw : ExactWeightTransportValid p.ring p.sigma p.weight := p.weightTransport
  have ht := latticePowerBasisVector_incidence_of_weightTransport
    (p.ring : ExactPowerBasisRing) (finAlphabetTable p.N) p.sigma p.weight hw x
  change sourceWeightedBase p ((incidenceMatrixInt p.sigma).mulVec x) =
    (p.ring : ExactPowerBasisRing).betaMul (sourceWeightedBase p x) at ht
  rw [sourceMTPoint_formula,sourceMTPoint_formula]
  unfold sourceMTInflate
  rw [ht,vectorReal_betaMul,powerBasisStableProjection_commutes p.domain p.law]
  congr 1
  funext i
  unfold betaPoint
  rw [primAct_mk]
  congr 1
  rw [padicPoint_betaMul _ _ p.pos]
  rfl

noncomputable def sourceStrandRealization (p : SourceData)
    (g : FiniteStrand (Fin p.N)) : sourceMTTarget p := sourceMTPoint p g.base

theorem sourceStrandRealization_inflate (p : SourceData) (g : FiniteStrand (Fin p.N)) :
    sourceStrandRealization p (substituteStrand p.sigma g) =
      sourceMTInflate p (sourceStrandRealization p g) := sourceMTPoint_incidence p g.base

noncomputable def sourceHistoryRealization (p : SourceData)
    (x : NaturalExtension (substituteStrand p.sigma)) : NaturalExtension (sourceMTInflate p) :=
  NaturalExtension.map (sourceStrandRealization p) (sourceStrandRealization_inflate p) x

theorem sourceHistoryRealization_forward (p : SourceData)
    (x : NaturalExtension (substituteStrand p.sigma)) :
    sourceHistoryRealization p x.forward = (sourceHistoryRealization p x).forward :=
  NaturalExtension.map_forward _ _ x

noncomputable def sourceHistoryPoint (p : SourceData)
    (x : NaturalExtension (substituteStrand p.sigma)) : sourceMTTarget p :=
  sourceMTPoint p (x.coord 0).base

theorem sourceHistoryPoint_forward (p : SourceData)
    (x : NaturalExtension (substituteStrand p.sigma)) :
    sourceHistoryPoint p x.forward = sourceMTInflate p (sourceHistoryPoint p x) :=
  sourceMTPoint_incidence p (x.coord 0).base

/-- Degree one: `β` is the integer `a ≥ 2`, the stable space is zero, and at a prime
dividing `a` the unit part of the local space vanishes, so the β-primary coordinate is
injective on integer vectors. -/
theorem source_degreeOne_point_injective (p : SourceData)
    (hdeg : ¬ 2 ≤ p.rel.length) (x y : StrandLattice (Fin p.N))
    (h : ((powerBasisStableProjection p.domain
        (vectorReal p.ring (sourceWeightedBase p x)),
      fun i => betaPoint p.ring (sourceWeightedBase p x) i) :
        sourceMTTarget p) =
      ((powerBasisStableProjection p.domain
        (vectorReal p.ring (sourceWeightedBase p y)),
      fun i => betaPoint p.ring (sourceWeightedBase p y) i) :
        sourceMTTarget p)) :
    sourceWeightedBase p x = sourceWeightedBase p y := by
  have hlen : p.rel.length = 1 := by have := p.pos; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  set R : ExactPowerBasisRing := p.ring with hR
  -- β is the integer a, and a ≥ 2
  have hbeta : p.domain.β = (a : ℝ) := by
    have hh := p.domain.root
    rw [Fin.sum_univ_eq_sum_range (fun i => ((p.1.getD i 0 : ℤ) : ℝ) * p.domain.β ^ i)
      p.rel.length, hlen] at hh
    simpa [ha] using hh
  have ha2 : 2 ≤ a := by
    have := p.domain.one_lt
    rw [hbeta] at this
    have : (1 : ℝ) < a := this
    exact_mod_cast (by exact_mod_cast this : (1 : ℤ) < a)
  have hz : zcoeff R.relation 0 = -a := by
    show zcoeff (p.rel.map Neg.neg) 0 = -a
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
    have hi : i.1 = 0 := by have := i.2; change i.1 < p.rel.length at this; omega
    have hj : j.1 = 0 := by have := j.2; change j.1 < p.rel.length at this; omega
    rw [betaCompanionMatrix_apply]
    have hj' : j.1 = R.rank - 1 := by
      change j.1 = p.rel.length - 1; omega
    rw [if_pos hj', hi, hz]
    simp
  have hloc := congrFun (congrArg Prod.snd h) i0
  have hinj := mk_injective_of_unitPart_eq_bot _ _ hbot
  have hpt : padicPoint R ((betaPrimes R).get i0) (sourceWeightedBase p x) =
      padicPoint R ((betaPrimes R).get i0) (sourceWeightedBase p y) := hinj hloc
  apply zvector_ext_of_length_of_coeff (latticePowerBasisVector_length _ _ _ _)
    (latticePowerBasisVector_length _ _ _ _)
  intro i hi
  have hc := congrFun hpt (⟨i,hi⟩ : Fin p.rel.length)
  change ((zcoeff (sourceWeightedBase p x) i : ℤ) : ℚ_[(betaPrimes R).get i0]) =
    ((zcoeff (sourceWeightedBase p y) i : ℤ) : ℚ_[(betaPrimes R).get i0]) at hc
  exact_mod_cast hc

/-- Point equality is weight equality, for every relation.  For degree at least two the
stable factor alone separates (`β` is irrational); in degree one the stable space is zero
and the β-primary local factor separates, the unit part vanishing at a prime dividing `β`. -/
theorem sourceMTPoint_eq_iff_weight_eq (p : SourceData)
    (x y : StrandLattice (Fin p.N)) :
    sourceMTPoint p x = sourceMTPoint p y ↔ sourceWeightedBase p x = sourceWeightedBase p y := by
  constructor
  · intro h
    rw [sourceMTPoint_formula,sourceMTPoint_formula] at h
    by_cases hdeg : 2 ≤ p.rel.length
    · have hirr := Foundations.Substitutions.Geometry.greedyDomain_beta_irrational p.domain
        p.law.1 hdeg
      have hs := congrArg Prod.fst h
      have hint := Foundations.Substitutions.Geometry.powerBasisStableProjection_injective_on_integers
        p.domain p.law hirr (fun i => zcoeff (sourceWeightedBase p x) i.val)
        (fun i => zcoeff (sourceWeightedBase p y) i.val) hs
      apply zvector_ext_of_length_of_coeff (latticePowerBasisVector_length _ _ _ _)
        (latticePowerBasisVector_length _ _ _ _)
      intro i hi
      exact congrFun hint (⟨i,hi⟩ : Fin p.rel.length)
    · exact source_degreeOne_point_injective p hdeg x y h
  · intro h
    rw [sourceMTPoint_formula,sourceMTPoint_formula,h]

theorem sourceHistoryPoint_injective_iff_weight_separation (p : SourceData) :
    Function.Injective (sourceHistoryPoint p) ↔
      ∀ x y : NaturalExtension (substituteStrand p.sigma),
        sourceWeightedBase p (x.coord 0).base = sourceWeightedBase p (y.coord 0).base → x = y := by
  constructor
  · intro hi x y hw
    exact hi ((sourceMTPoint_eq_iff_weight_eq p _ _).mpr hw)
  · intro hs x y he
    exact hs x y ((sourceMTPoint_eq_iff_weight_eq p _ _).mp he)

theorem sourceMTPoint_stable_kernel (p : SourceData) (x : StrandLattice (Fin p.N)) :
    realEvaluation p.domain.β (sourceMTPoint p x).1 = 0 := by
  rw [sourceMTPoint_formula]
  exact powerBasisStableProjection_kernel p.domain p.law _

end GeometricRealization

namespace MinervinoThuswaldnerBridge

open GeometricRealization Foundations.Substitutions.Geometry.ExactGamma Foundations.RauzyTiling

noncomputable def sourceGamma (p : SourceData) :
    Set (QCoordinateState p.rel.length × Fin p.N) :=
  exactGammaStates p.ring p.sigma (finAlphabetTable p.N) p.weight p.perronData p.expanding

noncomputable def sourceGammaTranslation (p : SourceData)
    (q : QCoordinateState p.rel.length) : sourceMTTarget p :=
  (powerBasisStableProjection p.domain (fun i => (q i : ℝ)),
    fun i => mk ((betaPrimes p.ring).get i)
      (betaCompanionMatrix p.ring)
      (fun j => (q j : ℚ_[(betaPrimes p.ring).get i])))

noncomputable def sourceMTPieces (p : SourceData) (b : Fin p.N) : Set (sourceMTTarget p) :=
  closure (sourceMTPoint p '' exactQ p.sigma b)

/-- The represented exact sets are bounded: the stable factor by the weighted power-basis
bound, the β-primary local factor by its unit ball. -/
theorem sourceMTPoint_image_bounded (p : SourceData) (b : Fin p.N) :
    Bornology.IsBounded (sourceMTPoint p '' Foundations.Substitutions.Dynamics.ExactQCarrier.exactQ p.sigma b) := by
  have hs := Foundations.Substitutions.Geometry.weightedPowerBasisStableFactor_bounded p.domain p.law
    p.rel0_neg_ne (finAlphabetTable p.N) p.sigma p.weight p.weightTransport b
  have hl := betaLocal_bounded_image p.ring
    (latticePowerBasisVector p.ring.rank (finAlphabetTable p.N) p.weight ''
      Foundations.Substitutions.Dynamics.ExactQCarrier.exactQ p.sigma b)
  refine (hs.prod hl).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩

/-- Every MT piece is compact. -/
theorem sourceMTPieces_compact (p : SourceData) (b : Fin p.N) : IsCompact (sourceMTPieces p b) :=
  (sourceMTPoint_image_bounded p b).isCompact_closure

noncomputable def sourceMTTranslations (p : SourceData) : Set (sourceMTTarget p × Fin p.N) :=
  (fun qb => (sourceGammaTranslation p qb.1,qb.2)) '' sourceGamma p

def sourceStableKernel (p : SourceData) : Set (sourceMTTarget p) :=
  {z | realEvaluation p.domain.β z.1 = 0}

theorem sourceStableKernel_closed (p : SourceData) : IsClosed (sourceStableKernel p) := by
  apply isClosed_eq
  · unfold realEvaluation;fun_prop
  · fun_prop

/-- The actual relative carrier is the stable kernel with all selected local
coordinates, not the ambient power-basis real vector space. -/
def sourceRelativeSubgroup (p : SourceData) : AddSubgroup (sourceMTTarget p) where
  carrier := sourceStableKernel p
  zero_mem' := by simp [sourceStableKernel,realEvaluation]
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

abbrev sourceRelativeMTTarget (p : SourceData) : Type := sourceRelativeSubgroup p

instance sourceRelativeMTTarget_proper (p : SourceData) :
    ProperSpace (sourceRelativeMTTarget p) :=
  ProperSpace.of_isClosed (sourceStableKernel_closed p)

theorem sourceMTPieces_subset_stableKernel (p : SourceData) (b : Fin p.N) :
    sourceMTPieces p b ⊆ sourceStableKernel p := by
  apply closure_minimal _ (sourceStableKernel_closed p)
  rintro z ⟨x,hx,rfl⟩
  exact sourceMTPoint_stable_kernel p x

theorem sourceTranslatedPieces_subset_stableKernel (p : SourceData)
    (q : QCoordinateState p.rel.length) (b : Fin p.N) :
    translatedTile (sourceMTPieces p b) (sourceGammaTranslation p q) ⊆ sourceStableKernel p := by
  rintro z ⟨x,hx,rfl⟩
  have ht := powerBasisStableProjection_kernel p.domain p.law (fun i => (q i : ℝ))
  have hs := sourceMTPieces_subset_stableKernel p b hx
  change realEvaluation p.domain.β x.1 = 0 at hs
  change realEvaluation p.domain.β (x.1+(sourceGammaTranslation p q).1) = 0
  simp only [realEvaluation,Pi.add_apply,add_mul,Finset.sum_add_distrib] at hs ht ⊢
  change (∑ i, x.1 i*p.domain.β^i.val)+
    (∑ i, powerBasisStableProjection p.domain (fun i => (q i : ℝ)) i*p.domain.β^i.val) = 0
  rw [hs,ht,zero_add]

/-- Coverage of the current ambient target is impossible, not a missing
measure argument: every tile and Gamma translation has zero beta coordinate. -/
theorem sourceMT_not_ambient_tiling (p : SourceData) (Ω : Set (sourceMTTarget p)) :
    ¬ isTilingOn Ω (sourceMTPieces p) (sourceMTTranslations p) := by
  intro h
  have hcover := h.1
  let z : sourceMTTarget p := (Pi.single (⟨0,p.pos⟩ : Fin p.rel.length) 1,0)
  have hz : z ∈ tileCover (sourceMTPieces p) (sourceMTTranslations p) := by rw [← hcover];trivial
  obtain ⟨w,hw,hm⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨qb,hqb,rfl⟩ := hw
  have hker := sourceTranslatedPieces_subset_stableKernel p qb.1 qb.2 hm
  change realEvaluation p.domain.β z.1 = 0 at hker
  have he : realEvaluation p.domain.β z.1 = 1 := by simp [z,realEvaluation,Pi.single_apply]
  rw [he] at hker
  exact one_ne_zero hker

/-- Exact coverage at every point of the proper relative carrier. This is
stated, NOT assumed. The local factors are now beta-primary quotients;
geometric coverage still requires localized arithmetic approximation and
representation, not merely contraction of those factors. -/
def SourceMTGammaCoverage : Prop :=
  ∀ p : SourceData, ∀ z : sourceRelativeMTTarget p,
      ∃ qb, qb ∈ sourceGamma p ∧
        z.val ∈ translatedTile (sourceMTPieces p qb.2) (sourceGammaTranslation p qb.1)

theorem sourceMTGammaCoverage_iff : SourceMTGammaCoverage ↔
    ∀ p : SourceData, ∀ z : sourceMTTarget p,
      realEvaluation p.domain.β z.1 = 0 →
        ∃ qb, qb ∈ sourceGamma p ∧
          z ∈ translatedTile (sourceMTPieces p qb.2) (sourceGammaTranslation p qb.1) := by
  constructor
  · intro h p z hz
    exact h p ⟨z,hz⟩
  · intro h p z
    exact h p z.val z.property

/-- Existing numerical tiling criterion, exposed in the previously empty
bridge namespace.  The tiling is exact off the tile boundaries (`offBoundary`).  The block `M`
is produced for every admitted relation by `sourceMultipleTilingBlock`
(`SourceTilingBlock.lean`): covering, local finiteness and the constant multiplicity are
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
end Foundations.Substitutions.Geometry.AdelicRepresentation

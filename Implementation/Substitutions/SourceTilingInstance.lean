import Implementation.Substitutions.SourceTilingData
import Implementation.Substitutions.SourceCarrierRepresentation
import Implementation.Substitutions.SourceLocalFiniteness
import Foundations.FiniteAdelicCarrier.PrefixSuffixSums
import Foundations.Substitutions.Geometry.ConstantDegree

/-!
# The source self-replicating tiling: arithmetic data

The group `Q` of β-localized return vectors with its lift `γ : Q → T` and Perron height
`v : Q → ℝ`, the automorphism `A` (multiplication by `β`), the edge digits, and the
equivariance relations feeding `SelfReplicatingTiling`.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The group of β-localized return vectors. -/
abbrev PQ (p : SourceData) : Type := ↥(sourceLocalizedGroup p)

/-- The lift of the localized group to the relative target. -/
noncomputable def pγ (p : SourceData) : PQ p →+ PT p :=
  (sourceArithmeticEmbedding p).comp (sourceLocalizedGroup p).subtype

/-- The Perron height. -/
noncomputable def pv (p : SourceData) : PQ p →+ ℝ :=
  (p.expanding.value.toAddMonoidHom).comp (sourceLocalizedGroup p).subtype

theorem pγ_val (p : SourceData) (q : PQ p) :
    ((pγ p q : PT p) : sourceMTTarget p) = sourceGammaTranslation p q.val := rfl

theorem pv_apply (p : SourceData) (q : PQ p) :
    pv p q = p.expanding.value q.val := rfl

/-- `ℚ`-coordinate multiplication by `β` as an endomorphism of the group. -/
noncomputable def pAhom (p : SourceData) : PQ p →+ PQ p where
  toFun q := ⟨ratAct (sourceCompanion p) q.val, by
    have := rationalBetaMul_mem_betaLocalizedReturnCarrier p.ring
      p.sigma (finAlphabetTable p.N) p.weight
      p.nonErasing p.weightTransport q.property
    show ratAct (sourceCompanion p) q.val ∈ _
    rw [← rationalBetaMul_eq_ratAct]
    exact this⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem pAhom_val (p : SourceData) (q : PQ p) :
    ((pAhom p q : PQ p) : QCoordinateState p.rel.length) = ratAct (sourceCompanion p) q.val := rfl

theorem pAhom_injective (p : SourceData) : Function.Injective (pAhom p) := by
  intro x y h
  apply Subtype.ext
  exact ratAct_injective (sourceCompanion p) (sourceCompanion_det_ne_zero p)
    (congrArg Subtype.val h)

theorem pAhom_surjective (p : SourceData) : Function.Surjective (pAhom p) := by
  intro y
  obtain ⟨q, hq, hqe⟩ := exists_localized_preimage p 1 y.val y.property
  refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
  have h1 : (⇑(ratAct (sourceCompanion p)))^[1] q = ratAct (sourceCompanion p) q := rfl
  rw [h1] at hqe
  exact hqe

/-- Multiplication by `β` as an additive automorphism of the localized group. -/
noncomputable def pA (p : SourceData) : PQ p ≃+ PQ p :=
  AddEquiv.ofBijective (pAhom p) ⟨pAhom_injective p, pAhom_surjective p⟩

theorem pA_val (p : SourceData) (q : PQ p) :
    ((pA p q : PQ p) : QCoordinateState p.rel.length) = ratAct (sourceCompanion p) q.val := rfl

theorem pA_γ (p : SourceData) (q : PQ p) : pγ p (pA p q) = sourceΦ p (pγ p q) := by
  apply Subtype.ext
  show sourceGammaTranslation p (ratAct (sourceCompanion p) q.val) =
    sourceMTInflate p (sourceGammaTranslation p q.val)
  exact sourceGammaTranslation_ratAct p q.val

theorem pA_v (p : SourceData) (q : PQ p) :
    pv p (pA p q) = p.perronData.lam * pv p q := by
  show p.expanding.value (ratAct (sourceCompanion p) q.val) = _
  rw [← rationalBetaMul_eq_ratAct]
  exact p.expanding.beta q.val

/-- The Perron scale constant is nonzero. -/
theorem source_value_scale_ne_zero (p : SourceData) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ q : QCoordinateState p.rel.length,
      p.expanding.value q = c * realEvaluation p.domain.β (fun i => (q i : ℝ)) := by
  obtain ⟨c, hc⟩ := source_value_eq p
  refine ⟨c, ?_, hc⟩
  intro h0
  have hl := p.expanding.letter ⟨0, p.N_pos⟩
  have hv : p.expanding.value (rationalizeZVector p.ring.rank
      (p.weight ⟨0, p.N_pos⟩)) = 0 := by rw [hc, h0, zero_mul]
  rw [hv] at hl
  exact p.perronData.omega_dual_pos ⟨0, p.N_pos⟩ |>.ne hl

/-- Slab finiteness for the whole localized group. -/
theorem sourceCarrier_slab_finite (p : SourceData) (K : ℝ) :
    Set.Finite {q : QCoordinateState p.rel.length | q ∈ sourceLocalizedGroup p ∧
      ‖(sourceGammaTranslation p q).1‖ ≤ K ∧ (∀ i, ‖(sourceGammaTranslation p q).2 i‖ ≤ K) ∧
      |p.expanding.value q| ≤ K} := by
  obtain ⟨c, hc0, hc⟩ := source_value_scale_ne_zero p
  have hfin := betaLocalizedReturnCarrier_slab_finite
    p.ring p.pos (source_ring_rel0_ne p)
    p.sigma (finAlphabetTable p.N) p.weight K
    (K + (K / |c|) * |realEvaluation p.domain.β (principalRight p.domain)|⁻¹ *
      ‖principalRight p.domain‖)
  refine hfin.subset ?_
  rintro q ⟨hq, h1, h2, h3⟩
  refine ⟨hq, fun i => ?_, h2⟩
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have hE : |realEvaluation p.domain.β (fun i => (q i : ℝ))| ≤ K / |c| := by
    rw [hc q, abs_mul] at h3
    rw [le_div_iff₀ hcpos, mul_comm]
    exact h3
  exact coordinate_bound_of_stable_and_eval p.domain (fun i => (q i : ℝ)) K (K / |c|) h1 hE i

theorem pnorm_bound (p : SourceData) (z : PT p) :
    ‖z.val.1‖ ≤ ‖z‖ ∧ ∀ i, ‖z.val.2 i‖ ≤ ‖z‖ := by
  refine ⟨norm_fst_le z.val, fun i => ?_⟩
  exact (norm_le_pi_norm z.val.2 i).trans (norm_snd_le z.val)

theorem pslab (p : SourceData) (K : ℝ) :
    {q : PQ p | ‖pγ p q‖ ≤ K ∧ |pv p q| ≤ K}.Finite := by
  refine ((sourceCarrier_slab_finite p K).preimage Subtype.val_injective.injOn).subset ?_
  rintro q ⟨h1, h2⟩
  obtain ⟨b1, b2⟩ := pnorm_bound p (pγ p q)
  exact ⟨q.property, b1.trans h1, fun i => (b2 i).trans h1, h2⟩

/-- Degree one: at a prime dividing `β = a` the unit part vanishes. -/
theorem source_degreeOne_unitPart_bot (p : SourceData) (hdeg : ¬ 2 ≤ p.rel.length) :
    ∃ i0 : Fin (betaPrimes (relationRing p)).length,
      unitPart ((betaPrimes (relationRing p)).get i0) (sourceCompanion p) = ⊥ := by
  have hlen : p.rel.length = 1 := by have := p.pos; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  set R : ExactPowerBasisRing := relationRing p with hR
  have hbeta : p.domain.β = (a : ℝ) := by
    have hh := p.domain.root
    rw [Fin.sum_univ_eq_sum_range (fun i => ((p.rel.getD i 0 : ℤ) : ℝ) * p.domain.β ^ i)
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
  refine ⟨i0, unitPart_eq_bot _ _ (norm_nonneg _) hsmall fun i j => ?_⟩
  have hi : i.1 = 0 := by have := i.2; change i.1 < p.rel.length at this; omega
  have hj : j.1 = 0 := by have := j.2; change j.1 < p.rel.length at this; omega
  rw [show sourceCompanion p i j = betaCompanionMatrix R i j from rfl, betaCompanionMatrix_apply]
  have hj' : j.1 = R.rank - 1 := by
    change j.1 = p.rel.length - 1; omega
  rw [if_pos hj', hi, hz]
  simp

theorem pγ_eq_zero (p : SourceData) (q : PQ p) (h : pγ p q = 0) : q = 0 := by
  have hz : sourceGammaTranslation p q.val = 0 := by
    have := congrArg Subtype.val h
    exact this
  have hs : powerBasisStableProjection p.domain (fun i => (q.val i : ℝ)) = 0 :=
    congrArg Prod.fst hz
  have hl : ∀ i, mk ((betaPrimes (relationRing p)).get i) (sourceCompanion p)
      (fun j => (q.val j : ℚ_[(betaPrimes (relationRing p)).get i])) = 0 := fun i =>
    congrFun (congrArg Prod.snd hz) i
  apply Subtype.ext
  by_cases hdeg : 2 ≤ p.rel.length
  · -- stable part separates (β irrational)
    have hirr := Foundations.Substitutions.Geometry.greedyDomain_beta_irrational p.domain
      p.law.1 hdeg
    set Nn : ℕ := ∏ i, (q.val i).den with hNn
    have hNpos : 0 < Nn := Finset.prod_pos fun i _ => (q.val i).den_pos
    have hint : ∀ i, ∃ a : ℤ, (Nn : ℚ) * q.val i = a := by
      intro i
      have hd : (q.val i).den ∣ Nn := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨m, hm⟩ := hd
      refine ⟨(q.val i).num * m, ?_⟩
      have h1 : ((q.val i).den : ℚ) ≠ 0 := by exact_mod_cast (q.val i).den_nz
      rw [hm]
      push_cast
      have hx : (q.val i) * ((q.val i).den : ℚ) = (q.val i).num := Rat.mul_den_eq_num _
      calc ((q.val i).den : ℚ) * (m : ℚ) * q.val i = (m : ℚ) * (q.val i * ((q.val i).den : ℚ)) := by ring
        _ = _ := by rw [hx]; ring
    choose a ha using hint
    have h1 : powerBasisStableProjection p.domain (fun i => (a i : ℝ)) =
        powerBasisStableProjection p.domain (fun i => ((0 : Fin p.rel.length → ℤ) i : ℝ)) := by
      have e1 : (fun i => (a i : ℝ)) = (Nn : ℝ) • (fun i => (q.val i : ℝ)) := by
        funext i
        have := congrArg (fun r : ℚ => (r : ℝ)) (ha i)
        simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
        show (a i : ℝ) = (Nn : ℝ) * (q.val i : ℝ)
        exact this.symm
      rw [e1, map_smul, hs]
      simp only [smul_zero]
      have h0 : (fun i : Fin p.rel.length => (((0 : Fin p.rel.length → ℤ) i : ℤ) : ℝ)) = 0 := by
        funext i; simp
      rw [h0, map_zero]
    have h2 := Foundations.Substitutions.Geometry.powerBasisStableProjection_injective_on_integers
      p.domain p.law hirr a 0 h1
    funext i
    have h3 := ha i
    rw [show a i = 0 from congrFun h2 i] at h3
    simp only [Int.cast_zero, mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact absurd h3 (by exact_mod_cast hNpos.ne')
    · simpa using h3
  · obtain ⟨i0, hbot⟩ := source_degreeOne_unitPart_bot p hdeg
    haveI : Fact ((betaPrimes (relationRing p)).get i0).Prime := betaPrime_fact _ i0
    have hinj := mk_injective_of_unitPart_eq_bot _ _ hbot
    have h0 := @hinj (fun j => ((q.val j : ℚ) : ℚ_[(betaPrimes (relationRing p)).get i0])) 0
      (by rw [hl i0, map_zero])
    funext j
    have hj : ((q.val j : ℚ) : ℚ_[(betaPrimes (relationRing p)).get i0]) = 0 := congrFun h0 j
    exact_mod_cast hj

theorem pγ_injective (p : SourceData) : Function.Injective (pγ p) := by
  intro x y h
  have : pγ p (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (pγ_eq_zero p _ this)

/-! ### Tiles, digits and the edge table -/

/-- The MT subtile as a subset of the relative target. -/
def ptile (p : SourceData) (b : Fin p.N) : Set (PT p) :=
  Subtype.val ⁻¹' sourceMTPieces p b

theorem ptile_compact (p : SourceData) (b : Fin p.N) : IsCompact (ptile p b) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' ptile p b = sourceMTPieces p b := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz
      exact ⟨⟨z, sourceMTPieces_subset_stableKernel p b hz⟩, hz, rfl⟩
  rw [he]
  exact sourceMTPieces_compact p b

/-- The exact power-basis digit of an edge, rationalized. -/
def digitQ (p : SourceData) (e : PrefixSuffixStep (Fin p.N)) :
    QCoordinateState p.rel.length :=
  rationalizeZVector p.rel.length (wordPowerBasisVector p.rel.length p.weight e.pre)

theorem rationalizeZVector_zadd' (n : ℕ) (x y : ZVector) :
    rationalizeZVector n (zadd n x y) = rationalizeZVector n x + rationalizeZVector n y := by
  funext i
  simp only [rationalizeZVector, Pi.add_apply]
  rw [zcoeff_zadd_of_lt n i.1 x y i.isLt]
  push_cast; ring

theorem rationalizeZVector_znormalize (n : ℕ) (x : ZVector) :
    rationalizeZVector n (znormalize n x) = rationalizeZVector n x := by
  funext i
  simp only [rationalizeZVector_apply, zcoeff_znormalize_of_lt _ _ _ i.isLt]

theorem weight_mem (p : SourceData) (a : Fin p.N) :
    rationalizeZVector p.rel.length (p.weight a) ∈ sourceLocalizedGroup p := by
  refine ⟨1, wordVector (p.sigma a), ?_, ?_⟩
  · have h := p.prefixReturns a (p.sigma a).length
    simpa using h
  · rw [latticePowerBasisVector_wordVector]
    change rationalBetaMul p.ring (rationalizeZVector p.ring.rank (p.weight a)) = _
    rw [← p.weightTransport a, ← rationalBetaMul_rationalizeZVector,
      rationalizeZVector_znormalize]

theorem word_mem (p : SourceData) (w : List (Fin p.N)) :
    rationalizeZVector p.rel.length (wordPowerBasisVector p.rel.length p.weight w) ∈
      sourceLocalizedGroup p := by
  induction w with
  | nil =>
    have : rationalizeZVector p.rel.length (wordPowerBasisVector p.rel.length p.weight []) = 0 := by
      funext i; simp [rationalizeZVector, zcoeff, zzero]
    rw [this]; exact (sourceLocalizedGroup p).zero_mem
  | cons a t ih =>
    rw [wordPowerBasisVector_cons, rationalizeZVector_zadd', rationalizeZVector_znormalize]
    exact (sourceLocalizedGroup p).add_mem (weight_mem p a) ih

theorem digitQ_mem (p : SourceData) (e : PrefixSuffixStep (Fin p.N)) :
    digitQ p e ∈ sourceLocalizedGroup p := word_mem p e.pre

/-- The affine branch is `γ(digit) + Φ`. -/
theorem source_affine_eq (p : SourceData) (e : PrefixSuffixStep (Fin p.N))
    (z : sourceMTTarget p) :
    (sourceMTProper p).exact.affine e z =
      sourceGammaTranslation p (digitQ p e) + sourceMTInflate p z := by
  apply Prod.ext
  · show powerBasisStableProjection p.domain
        (vectorReal ⟨p.rel.length,p.rel.map Neg.neg⟩ (e.powerBasisDigit p.rel.length p.weight)) +
          (realGreedyCompanion p.rel).mulVec z.1 = _
    congr 1
  · funext i
    show primAct _ _ (companion_det_ne_zero _ p.pos (source_ring_rel0_ne p)) (z.2 i) +
      betaPoint ⟨p.rel.length,p.rel.map Neg.neg⟩ (e.powerBasisDigit p.rel.length p.weight) i = _
    rw [add_comm]
    congr 1

/-- The prefix–suffix edge table of the source substitution. -/
abbrev pL (p : SourceData) : List (PrefixSuffixStep (Fin p.N)) :=
  (finAlphabetTable p.N).steps p.sigma

/-- Edge indices. -/
abbrev pE (p : SourceData) : Type := Fin (pL p).length

def pletter (p : SourceData) (i : pE p) : Fin p.N := ((pL p).get i).letter
def pparent (p : SourceData) (i : pE p) : Fin p.N := ((pL p).get i).parent

/-- The digit of an edge as an element of the localized group. -/
noncomputable def pdq (p : SourceData) (i : pE p) : PQ p :=
  ⟨digitQ p ((pL p).get i), digitQ_mem p _⟩

theorem pf_source (p : SourceData) (c : Fin p.N) :
    ∑ i ∈ Finset.univ.filter (fun i : pE p => pparent p i = c),
      p.perronData.omega_dual (pletter p i) =
      p.perronData.lam * p.perronData.omega_dual c := by
  have h1 := sum_fin_filter (pL p) (fun e => e.parent = c)
    (fun e => p.perronData.omega_dual e.letter)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : pE p => pparent p i = c),
      p.perronData.omega_dual (pletter p i) =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => ((pL p).get i).parent = c),
        p.perronData.omega_dual ((pL p).get i).letter := rfl
  rw [h2, h1]
  have h3 := substitutionSteps_filter_parent_map_letter (finAlphabetTable p.N).letters
    (finAlphabetTable p.N).nodup p.sigma c
    ((finAlphabetTable p.N).complete c)
  have h5 : List.map (fun e : PrefixSuffixStep (Fin p.N) =>
      p.perronData.omega_dual e.letter)
        (List.filter (fun x => decide (x.parent = c)) (pL p)) =
      ((List.filter (fun x => decide (x.parent = c)) (pL p)).map PrefixSuffixStep.letter).map
        p.perronData.omega_dual := by rw [List.map_map]; rfl
  rw [h5]
  have h4 : (List.filter (fun x => decide (x.parent = c)) (pL p)).map PrefixSuffixStep.letter =
      p.sigma c := h3
  rw [h4]
  exact sigma_letters_omega_dual_sum _ p.perronData c

theorem parent_exists_source (p : SourceData) (q : PQ p) (c : Fin p.N)
    (h0 : 0 ≤ pv p q) (h1 : pv p q < p.perronData.omega_dual c) :
    ∃ i : pE p, pparent p i = c ∧ 0 ≤ pv p (pA p q - pdq p i) ∧
      pv p (pA p q - pdq p i) < p.perronData.omega_dual (pletter p i) := by
  have hlen : 0 < (p.sigma c).length := by
    exact List.length_pos_iff.2 (p.nonErasing.image_ne_nil c)
  obtain ⟨j, hj, hj0, hj1⟩ := exists_child_of_box p.ring
    p.perronData (finAlphabetTable p.N) p.weight p.expanding c hlen q.val h0 h1
  set σc := p.sigma c with hσc
  set a := σc.get ⟨j, hj⟩ with ha
  have hdec : σc = σc.take j ++ [a] ++ σc.drop (j + 1) := by
    have h := List.take_append_drop (j + 1) σc
    rw [List.take_add_one, List.getElem?_eq_getElem hj] at h
    simp only [Option.toList_some, List.append_assoc] at h ⊢
    simpa [ha] using h.symm
  set e : PrefixSuffixStep (Fin p.N) :=
    { parent := c, letter := a, pre := σc.take j, suffix := σc.drop (j + 1) } with he
  have hmem : e ∈ pL p := by
    unfold pL AlphabetTable.steps substitutionSteps
    rw [List.mem_flatMap]
    refine ⟨c, (finAlphabetTable p.N).complete c, ?_⟩
    have := mem_wordSteps_of_decomposition c [] (σc.take j) a (σc.drop (j + 1))
    rw [← hdec] at this
    exact this
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  refine ⟨i, ?_, ?_, ?_⟩
  · show ((pL p).get i).parent = c
    rw [hi]
  · have : pv p (pA p q - pdq p i) = p.expanding.value
        (rationalBetaMul p.ring q.val -
          rationalizeZVector p.ring.rank
            (wordPowerBasisVector p.ring.rank p.weight (σc.take j))) := by
      show p.expanding.value (ratAct (sourceCompanion p) q.val - digitQ p ((pL p).get i)) = _
      rw [hi, rationalBetaMul_eq_ratAct]
      rfl
    rw [this]; exact hj0
  · have : pv p (pA p q - pdq p i) = p.expanding.value
        (rationalBetaMul p.ring q.val -
          rationalizeZVector p.ring.rank
            (wordPowerBasisVector p.ring.rank p.weight (σc.take j))) := by
      show p.expanding.value (ratAct (sourceCompanion p) q.val - digitQ p ((pL p).get i)) = _
      rw [hi, rationalBetaMul_eq_ratAct]
      rfl
    rw [this]
    have hl : pletter p i = a := by
      show ((pL p).get i).letter = a
      rw [hi]
    rw [hl]; exact hj1

theorem cover_source (p : SourceData) (x : PT p) :
    ∃ (q : PQ p) (b : Fin p.N), 0 ≤ pv p q ∧ pv p q < p.perronData.omega_dual b ∧
      x - pγ p q ∈ ptile p b := by
  obtain ⟨qb, hqb, y, hy, hxe⟩ := sourceMTGammaCoverage p x
  obtain ⟨hq, h0, h1⟩ := hqb
  refine ⟨⟨qb.1, hq⟩, qb.2, h0, h1, ?_⟩
  show (x - pγ p ⟨qb.1, hq⟩).val ∈ sourceMTPieces p qb.2
  have : (x - pγ p ⟨qb.1, hq⟩).val = y := by
    show x.val - sourceGammaTranslation p qb.1 = y
    rw [hxe]; abel
  rw [this]; exact hy

theorem v_pos_source (p : SourceData) : ∃ q : PQ p, 0 < pv p q := by
  refine ⟨⟨sourceUnitShift p 0, sourceUnitShift_mem p 0⟩, ?_⟩
  show 0 < p.expanding.value (sourceUnitShift p 0)
  rw [sourceUnitShift_value]
  simpa using p.perronData.omega_dual_pos (unitLetter p)

theorem branch_sub_source (p : SourceData) (i : pE p) :
    (fun x => pγ p (pdq p i) + sourceΦ p x) '' ptile p (pparent p i) ⊆ ptile p (pletter p i) := by
  rintro _ ⟨x, hx, rfl⟩
  have he : (pL p).get i ∈ (finAlphabetTable p.N).steps
      p.sigma := List.get_mem _ _
  have h := sourceMTBranch p ((pL p).get i) he
  have hmem : (pγ p (pdq p i) + sourceΦ p x).val =
      (sourceMTProper p).exact.affine ((pL p).get i) x.val := by
    rw [source_affine_eq]; rfl
  show (pγ p (pdq p i) + sourceΦ p x).val ∈ sourceMTPieces p (pletter p i)
  rw [hmem]
  exact h ⟨x.val, hx, rfl⟩

theorem tile_sub_source (p : SourceData) (b : Fin p.N) :
    ∃ z0 : PT p, ptile p b ⊆ {z0} ∪
      ⋃ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (fun x => pγ p (pdq p i) + sourceΦ p x) '' ptile p (pparent p i) := by
  classical
  by_cases hex : ∃ z1 ∈ ptile p b,
      z1.val = (sourceMTProper p).exact.point 0
  · obtain ⟨z1, hz1, hz1e⟩ := hex
    refine ⟨z1, ?_⟩
    intro z hz
    have hgifs := sourceMTGIFS p b
    have hz' : z.val ∈ (sourceMTProper p).completedRHS b := by
      rw [← hgifs]; exact hz
    rcases hz' with ⟨h0', hze⟩ | hbr
    · left
      have : z = z1 := Subtype.ext (hze.trans hz1e.symm)
      simp [this]
    · right
      obtain ⟨e, he, hl, y, hy, hye⟩ := ((sourceMTProper p).mem_completedBranchUnion_incoming_iff
        b z.val).1 hbr
      obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.1 he
      refine Set.mem_iUnion₂.2 ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((pL p).get i).letter = b
        rw [hi]; exact hl
      · have hy' : y ∈ sourceMTPieces p e.parent := hy
        refine ⟨⟨y, sourceMTPieces_subset_stableKernel p e.parent hy'⟩, ?_, ?_⟩
        · show y ∈ sourceMTPieces p (pparent p i)
          have : pparent p i = e.parent := by
            show ((pL p).get i).parent = e.parent
            rw [hi]
          rw [this]; exact hy'
        · apply Subtype.ext
          show (pγ p (pdq p i)).val + sourceMTInflate p y = z.val
          rw [← hye, source_affine_eq]
          show sourceGammaTranslation p (digitQ p ((pL p).get i)) + sourceMTInflate p y =
            sourceGammaTranslation p (digitQ p e) + sourceMTInflate p y
          rw [hi]
  · refine ⟨0, ?_⟩
    intro z hz
    have hgifs := sourceMTGIFS p b
    have hz' : z.val ∈ (sourceMTProper p).completedRHS b := by
      rw [← hgifs]; exact hz
    rcases hz' with ⟨h0', hze⟩ | hbr
    · exact absurd ⟨z, hz, hze⟩ hex
    · right
      obtain ⟨e, he, hl, y, hy, hye⟩ := ((sourceMTProper p).mem_completedBranchUnion_incoming_iff
        b z.val).1 hbr
      obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.1 he
      refine Set.mem_iUnion₂.2 ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((pL p).get i).letter = b
        rw [hi]; exact hl
      · have hy' : y ∈ sourceMTPieces p e.parent := hy
        refine ⟨⟨y, sourceMTPieces_subset_stableKernel p e.parent hy'⟩, ?_, ?_⟩
        · show y ∈ sourceMTPieces p (pparent p i)
          have : pparent p i = e.parent := by
            show ((pL p).get i).parent = e.parent
            rw [hi]
          rw [this]; exact hy'
        · apply Subtype.ext
          show (pγ p (pdq p i)).val + sourceMTInflate p y = z.val
          rw [← hye, source_affine_eq]
          show sourceGammaTranslation p (digitQ p ((pL p).get i)) + sourceMTInflate p y =
            sourceGammaTranslation p (digitQ p e) + sourceMTInflate p y
          rw [hi]

/-- **The source self-replicating tiling data.** -/
noncomputable def sourceTiling (p : SourceData) :
    SelfReplicatingTiling (PT p) (Fin p.N) (pE p) (PQ p) where
  letter := pletter p
  parent := pparent p
  tile := ptile p
  tile_compact := ptile_compact p
  Φ := sourceΦ p
  Φ_cont := sourceΦ_continuous p
  Φ_cont' := sourceΦ_symm_continuous p
  Φ_contract := sourceΦ_contract p
  lam := p.perronData.lam
  lam_gt := p.perronData.lam_gt_one
  γ := pγ p
  v := pv p
  dq := pdq p
  w := p.perronData.omega_dual
  w_pos := p.perronData.omega_dual_pos
  pf := pf_source p
  branch_sub := branch_sub_source p
  tile_sub := tile_sub_source p
  A := pA p
  A_γ := pA_γ p
  A_v := pA_v p
  slab := pslab p
  inj0 := fun q h1 _ => pγ_eq_zero p q h1
  cover := cover_source p
  parent_exists := parent_exists_source p
  v_pos := v_pos_source p

noncomputable instance (p : SourceData) : MeasurableSpace (PT p) := borel _
instance (p : SourceData) : BorelSpace (PT p) := ⟨rfl⟩

/-- **Constant covering degree** of the Γ-translated subtiles of every admitted relation, at
every point of the relative representation space lying on no tile frontier. -/
theorem source_degree_const (p : SourceData) (y1 y2 : PT p)
    (h1 : y1 ∈ (sourceTiling p).Off) (h2 : y2 ∈ (sourceTiling p).Off) :
    (sourceTiling p).degree y1 = (sourceTiling p).degree y2 :=
  (sourceTiling p).degree_eq_of_off y1 y2 h1 h2

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

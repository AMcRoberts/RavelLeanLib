import Implementation.Substitutions.ParryTilingData
import Implementation.Substitutions.ParryLocalFiniteness
import Foundations.FiniteAdelicCarrier.PrefixSuffixSums
import Foundations.Substitutions.Geometry.ConstantDegree

/-!
# The Parry self-replicating tiling: arithmetic data

The group `Q` of β-localized return vectors with its lift `γ : Q → T` and Perron height
`v : Q → ℝ`, the automorphism `A` (multiplication by `β`), the edge digits, and the
equivariance relations feeding `SelfReplicatingTiling`.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The group of β-localized return vectors. -/
abbrev PQ (p : ParrySourceParam) : Type := ↥(parryLocalizedGroup p)

/-- The lift of the localized group to the relative target. -/
noncomputable def pγ (p : ParrySourceParam) : PQ p →+ PT p :=
  (parryArithmeticEmbedding p).comp (parryLocalizedGroup p).subtype

/-- The Perron height. -/
noncomputable def pv (p : ParrySourceParam) : PQ p →+ ℝ :=
  ((p.expanding () ()).value.toAddMonoidHom).comp (parryLocalizedGroup p).subtype

theorem pγ_val (p : ParrySourceParam) (q : PQ p) :
    ((pγ p q : PT p) : parryMTTarget p) = parryGammaTranslation p q.val := rfl

theorem pv_apply (p : ParrySourceParam) (q : PQ p) :
    pv p q = (p.expanding () ()).value q.val := rfl

/-- `ℚ`-coordinate multiplication by `β` as an endomorphism of the group. -/
noncomputable def pAhom (p : ParrySourceParam) : PQ p →+ PQ p where
  toFun q := ⟨ratAct (parryCompanion p) q.val, by
    have := rationalBetaMul_mem_betaLocalizedReturnCarrier (parrySchema.basis () () p)
      (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight
      (p.derived_nonErasing () ()) (p.derived_weightTransport () ()) q.property
    show ratAct (parryCompanion p) q.val ∈ _
    rw [← rationalBetaMul_eq_ratAct]
    exact this⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem pAhom_val (p : ParrySourceParam) (q : PQ p) :
    ((pAhom p q : PQ p) : QCoordinateState p.1.length) = ratAct (parryCompanion p) q.val := rfl

theorem pAhom_injective (p : ParrySourceParam) : Function.Injective (pAhom p) := by
  intro x y h
  apply Subtype.ext
  exact ratAct_injective (parryCompanion p) (parryCompanion_det_ne_zero p)
    (congrArg Subtype.val h)

theorem pAhom_surjective (p : ParrySourceParam) : Function.Surjective (pAhom p) := by
  intro y
  obtain ⟨q, hq, hqe⟩ := exists_localized_preimage p 1 y.val y.property
  refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
  have h1 : (⇑(ratAct (parryCompanion p)))^[1] q = ratAct (parryCompanion p) q := rfl
  rw [h1] at hqe
  exact hqe

/-- Multiplication by `β` as an additive automorphism of the localized group. -/
noncomputable def pA (p : ParrySourceParam) : PQ p ≃+ PQ p :=
  AddEquiv.ofBijective (pAhom p) ⟨pAhom_injective p, pAhom_surjective p⟩

theorem pA_val (p : ParrySourceParam) (q : PQ p) :
    ((pA p q : PQ p) : QCoordinateState p.1.length) = ratAct (parryCompanion p) q.val := rfl

theorem pA_γ (p : ParrySourceParam) (q : PQ p) : pγ p (pA p q) = parryΦ p (pγ p q) := by
  apply Subtype.ext
  show parryGammaTranslation p (ratAct (parryCompanion p) q.val) =
    parryMTInflate p (parryGammaTranslation p q.val)
  exact parryGammaTranslation_ratAct p q.val

theorem pA_v (p : ParrySourceParam) (q : PQ p) :
    pv p (pA p q) = (p.perronData () ()).lam * pv p q := by
  show (p.expanding () ()).value (ratAct (parryCompanion p) q.val) = _
  rw [← rationalBetaMul_eq_ratAct]
  exact (p.expanding () ()).beta q.val

/-- The Perron scale constant is nonzero. -/
theorem parry_value_scale_ne_zero (p : ParrySourceParam) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ q : QCoordinateState p.1.length,
      (p.expanding () ()).value q = c * realEvaluation p.domain.β (fun i => (q i : ℝ)) := by
  obtain ⟨c, hc⟩ := parry_value_eq p
  refine ⟨c, ?_, hc⟩
  intro h0
  have hl := (p.expanding () ()).letter ⟨0, p.scan_pos⟩
  have hv : (p.expanding () ()).value (rationalizeZVector (parrySchema.basis () () p).rank
      (p.weight ⟨0, p.scan_pos⟩)) = 0 := by rw [hc, h0, zero_mul]
  rw [hv] at hl
  exact (p.perronData () ()).omega_dual_pos ⟨0, p.scan_pos⟩ |>.ne hl

/-- Slab finiteness for the whole localized group. -/
theorem parryCarrier_slab_finite (p : ParrySourceParam) (K : ℝ) :
    Set.Finite {q : QCoordinateState p.1.length | q ∈ parryLocalizedGroup p ∧
      ‖(parryGammaTranslation p q).1‖ ≤ K ∧ (∀ i, ‖(parryGammaTranslation p q).2 i‖ ≤ K) ∧
      |(p.expanding () ()).value q| ≤ K} := by
  obtain ⟨c, hc0, hc⟩ := parry_value_scale_ne_zero p
  have hfin := betaLocalizedReturnCarrier_slab_finite
    (parrySchema.basis () () p) p.pos (parry_ring_rel0_ne p)
    (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight K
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

theorem pnorm_bound (p : ParrySourceParam) (z : PT p) :
    ‖z.val.1‖ ≤ ‖z‖ ∧ ∀ i, ‖z.val.2 i‖ ≤ ‖z‖ := by
  refine ⟨norm_fst_le z.val, fun i => ?_⟩
  exact (norm_le_pi_norm z.val.2 i).trans (norm_snd_le z.val)

theorem pslab (p : ParrySourceParam) (K : ℝ) :
    {q : PQ p | ‖pγ p q‖ ≤ K ∧ |pv p q| ≤ K}.Finite := by
  refine ((parryCarrier_slab_finite p K).preimage Subtype.val_injective.injOn).subset ?_
  rintro q ⟨h1, h2⟩
  obtain ⟨b1, b2⟩ := pnorm_bound p (pγ p q)
  exact ⟨q.property, b1.trans h1, fun i => (b2 i).trans h1, h2⟩

/-- Degree one: at a prime dividing `β = a` the unit part vanishes. -/
theorem parry_degreeOne_unitPart_bot (p : ParrySourceParam) (hdeg : ¬ 2 ≤ p.1.length) :
    ∃ i0 : Fin (betaPrimes (parryRing p)).length,
      unitPart ((betaPrimes (parryRing p)).get i0) (parryCompanion p) = ⊥ := by
  have hlen : p.1.length = 1 := by have := p.pos; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  set R : ExactPowerBasisRing := parryRing p with hR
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
  have hi : i.1 = 0 := by have := i.2; change i.1 < p.1.length at this; omega
  have hj : j.1 = 0 := by have := j.2; change j.1 < p.1.length at this; omega
  rw [show parryCompanion p i j = betaCompanionMatrix R i j from rfl, betaCompanionMatrix_apply]
  have hj' : j.1 = R.rank - 1 := by
    change j.1 = p.1.length - 1; omega
  rw [if_pos hj', hi, hz]
  simp

theorem pγ_eq_zero (p : ParrySourceParam) (q : PQ p) (h : pγ p q = 0) : q = 0 := by
  have hz : parryGammaTranslation p q.val = 0 := by
    have := congrArg Subtype.val h
    exact this
  have hs : powerBasisStableProjection p.domain (fun i => (q.val i : ℝ)) = 0 :=
    congrArg Prod.fst hz
  have hl : ∀ i, mk ((betaPrimes (parryRing p)).get i) (parryCompanion p)
      (fun j => (q.val j : ℚ_[(betaPrimes (parryRing p)).get i])) = 0 := fun i =>
    congrFun (congrArg Prod.snd hz) i
  apply Subtype.ext
  by_cases hdeg : 2 ≤ p.1.length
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
        powerBasisStableProjection p.domain (fun i => ((0 : Fin p.1.length → ℤ) i : ℝ)) := by
      have e1 : (fun i => (a i : ℝ)) = (Nn : ℝ) • (fun i => (q.val i : ℝ)) := by
        funext i
        have := congrArg (fun r : ℚ => (r : ℝ)) (ha i)
        simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
        show (a i : ℝ) = (Nn : ℝ) * (q.val i : ℝ)
        exact this.symm
      rw [e1, map_smul, hs]
      simp only [smul_zero]
      have h0 : (fun i : Fin p.1.length => (((0 : Fin p.1.length → ℤ) i : ℤ) : ℝ)) = 0 := by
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
  · obtain ⟨i0, hbot⟩ := parry_degreeOne_unitPart_bot p hdeg
    haveI : Fact ((betaPrimes (parryRing p)).get i0).Prime := betaPrime_fact _ i0
    have hinj := mk_injective_of_unitPart_eq_bot _ _ hbot
    have h0 := @hinj (fun j => ((q.val j : ℚ) : ℚ_[(betaPrimes (parryRing p)).get i0])) 0
      (by rw [hl i0, map_zero])
    funext j
    have hj : ((q.val j : ℚ) : ℚ_[(betaPrimes (parryRing p)).get i0]) = 0 := congrFun h0 j
    exact_mod_cast hj

theorem pγ_injective (p : ParrySourceParam) : Function.Injective (pγ p) := by
  intro x y h
  have : pγ p (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (pγ_eq_zero p _ this)

/-! ### Tiles, digits and the edge table -/

/-- The MT subtile as a subset of the relative target. -/
def ptile (p : ParrySourceParam) (b : Fin p.scan.N) : Set (PT p) :=
  Subtype.val ⁻¹' parryMTPieces p b

theorem ptile_compact (p : ParrySourceParam) (b : Fin p.scan.N) : IsCompact (ptile p b) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' ptile p b = parryMTPieces p b := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz
      exact ⟨⟨z, parryMTPieces_subset_stableKernel p b hz⟩, hz, rfl⟩
  rw [he]
  exact (parryConclusionWitness p).certificate.mtSubtile_compact b

/-- The exact power-basis digit of an edge, rationalized. -/
noncomputable def digitQ (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N)) :
    QCoordinateState p.1.length :=
  rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight e.pre)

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

theorem weight_mem (p : ParrySourceParam) (a : Fin p.scan.N) :
    rationalizeZVector p.1.length (p.weight a) ∈ parryLocalizedGroup p := by
  have h := rationalizedReturn_mem_betaLocalizedReturnCarrier (parrySchema.basis () () p)
    (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight
    (v := basisVector a) (by rw [p.derived_returnLattice () ()]; trivial)
  rw [latticePowerBasisVector_basis] at h
  have e : rationalizeZVector (parrySchema.basis () () p).rank
      (znormalize (parrySchema.basis () () p).rank (p.weight a)) =
      rationalizeZVector p.1.length (p.weight a) := rationalizeZVector_znormalize _ _
  rw [e] at h
  exact h

theorem word_mem (p : ParrySourceParam) (w : List (Fin p.scan.N)) :
    rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight w) ∈
      parryLocalizedGroup p := by
  induction w with
  | nil =>
    have : rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight []) = 0 := by
      funext i; simp [rationalizeZVector, zcoeff, zzero]
    rw [this]; exact (parryLocalizedGroup p).zero_mem
  | cons a t ih =>
    rw [wordPowerBasisVector_cons, rationalizeZVector_zadd', rationalizeZVector_znormalize]
    exact (parryLocalizedGroup p).add_mem (weight_mem p a) ih

theorem digitQ_mem (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N)) :
    digitQ p e ∈ parryLocalizedGroup p := word_mem p e.pre

/-- The affine branch is `γ(digit) + Φ`. -/
theorem parry_affine_eq (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N))
    (z : parryMTTarget p) :
    (parryConclusionWitness p).certificate.mtRepresentation.exact.affine e z =
      parryGammaTranslation p (digitQ p e) + parryMTInflate p z := by
  apply Prod.ext
  · show powerBasisStableProjection p.domain
        (vectorReal ⟨p.1.length,p.1.map Neg.neg⟩ (e.powerBasisDigit p.1.length p.weight)) +
          (realGreedyCompanion p.1).mulVec z.1 = _
    congr 1
  · funext i
    show primAct _ _ (companion_det_ne_zero _ p.pos (parry_ring_rel0_ne p)) (z.2 i) +
      betaPoint ⟨p.1.length,p.1.map Neg.neg⟩ (e.powerBasisDigit p.1.length p.weight) i = _
    rw [add_comm]
    congr 1

/-- The prefix–suffix edge table of the Parry substitution. -/
abbrev pL (p : ParrySourceParam) : List (PrefixSuffixStep (Fin p.scan.N)) :=
  (finAlphabetTable p.scan.N).steps (derivedSubstitution (parrySchema.at () ()) p)

/-- Edge indices. -/
abbrev pE (p : ParrySourceParam) : Type := Fin (pL p).length

def pletter (p : ParrySourceParam) (i : pE p) : Fin p.scan.N := ((pL p).get i).letter
def pparent (p : ParrySourceParam) (i : pE p) : Fin p.scan.N := ((pL p).get i).parent

/-- The digit of an edge as an element of the localized group. -/
noncomputable def pdq (p : ParrySourceParam) (i : pE p) : PQ p :=
  ⟨digitQ p ((pL p).get i), digitQ_mem p _⟩

theorem pf_parry (p : ParrySourceParam) (c : Fin p.scan.N) :
    ∑ i ∈ Finset.univ.filter (fun i : pE p => pparent p i = c),
      (p.perronData () ()).omega_dual (pletter p i) =
      (p.perronData () ()).lam * (p.perronData () ()).omega_dual c := by
  have h1 := sum_fin_filter (pL p) (fun e => e.parent = c)
    (fun e => (p.perronData () ()).omega_dual e.letter)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : pE p => pparent p i = c),
      (p.perronData () ()).omega_dual (pletter p i) =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => ((pL p).get i).parent = c),
        (p.perronData () ()).omega_dual ((pL p).get i).letter := rfl
  rw [h2, h1]
  have h3 := substitutionSteps_filter_parent_map_letter (finAlphabetTable p.scan.N).letters
    (finAlphabetTable p.scan.N).nodup (derivedSubstitution (parrySchema.at () ()) p) c
    ((finAlphabetTable p.scan.N).complete c)
  have h5 : List.map (fun e : PrefixSuffixStep (Fin p.scan.N) =>
      (p.perronData () ()).omega_dual e.letter)
        (List.filter (fun x => decide (x.parent = c)) (pL p)) =
      ((List.filter (fun x => decide (x.parent = c)) (pL p)).map PrefixSuffixStep.letter).map
        (p.perronData () ()).omega_dual := by rw [List.map_map]; rfl
  rw [h5]
  have h4 : (List.filter (fun x => decide (x.parent = c)) (pL p)).map PrefixSuffixStep.letter =
      (derivedSubstitution (parrySchema.at () ()) p) c := h3
  rw [h4]
  exact sigma_letters_omega_dual_sum _ (p.perronData () ()) c

theorem parent_exists_parry (p : ParrySourceParam) (q : PQ p) (c : Fin p.scan.N)
    (h0 : 0 ≤ pv p q) (h1 : pv p q < (p.perronData () ()).omega_dual c) :
    ∃ i : pE p, pparent p i = c ∧ 0 ≤ pv p (pA p q - pdq p i) ∧
      pv p (pA p q - pdq p i) < (p.perronData () ()).omega_dual (pletter p i) := by
  have hlen : 0 < ((derivedSubstitution (parrySchema.at () ()) p) c).length := by
    exact List.length_pos_iff.2 ((p.derived_nonErasing () ()).image_ne_nil c)
  obtain ⟨j, hj, hj0, hj1⟩ := exists_child_of_box (parrySchema.basis () () p)
    (p.perronData () ()) (finAlphabetTable p.scan.N) p.weight (p.expanding () ()) c hlen q.val h0 h1
  set σc := (derivedSubstitution (parrySchema.at () ()) p) c with hσc
  set a := σc.get ⟨j, hj⟩ with ha
  have hdec : σc = σc.take j ++ [a] ++ σc.drop (j + 1) := by
    have h := List.take_append_drop (j + 1) σc
    rw [List.take_add_one, List.getElem?_eq_getElem hj] at h
    simp only [Option.toList_some, List.append_assoc] at h ⊢
    simpa [ha] using h.symm
  set e : PrefixSuffixStep (Fin p.scan.N) :=
    { parent := c, letter := a, pre := σc.take j, suffix := σc.drop (j + 1) } with he
  have hmem : e ∈ pL p := by
    unfold pL AlphabetTable.steps substitutionSteps
    rw [List.mem_flatMap]
    refine ⟨c, (finAlphabetTable p.scan.N).complete c, ?_⟩
    have := mem_wordSteps_of_decomposition c [] (σc.take j) a (σc.drop (j + 1))
    rw [← hdec] at this
    exact this
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  refine ⟨i, ?_, ?_, ?_⟩
  · show ((pL p).get i).parent = c
    rw [hi]
  · have : pv p (pA p q - pdq p i) = (p.expanding () ()).value
        (rationalBetaMul (parrySchema.basis () () p) q.val -
          rationalizeZVector (parrySchema.basis () () p).rank
            (wordPowerBasisVector (parrySchema.basis () () p).rank p.weight (σc.take j))) := by
      show (p.expanding () ()).value (ratAct (parryCompanion p) q.val - digitQ p ((pL p).get i)) = _
      rw [hi, rationalBetaMul_eq_ratAct]
      rfl
    rw [this]; exact hj0
  · have : pv p (pA p q - pdq p i) = (p.expanding () ()).value
        (rationalBetaMul (parrySchema.basis () () p) q.val -
          rationalizeZVector (parrySchema.basis () () p).rank
            (wordPowerBasisVector (parrySchema.basis () () p).rank p.weight (σc.take j))) := by
      show (p.expanding () ()).value (ratAct (parryCompanion p) q.val - digitQ p ((pL p).get i)) = _
      rw [hi, rationalBetaMul_eq_ratAct]
      rfl
    rw [this]
    have hl : pletter p i = a := by
      show ((pL p).get i).letter = a
      rw [hi]
    rw [hl]; exact hj1

theorem cover_parry (p : ParrySourceParam) (x : PT p) :
    ∃ (q : PQ p) (b : Fin p.scan.N), 0 ≤ pv p q ∧ pv p q < (p.perronData () ()).omega_dual b ∧
      x - pγ p q ∈ ptile p b := by
  obtain ⟨qb, hqb, y, hy, hxe⟩ := parryMTGammaCoverage p x
  obtain ⟨hq, h0, h1⟩ := hqb
  refine ⟨⟨qb.1, hq⟩, qb.2, h0, h1, ?_⟩
  show (x - pγ p ⟨qb.1, hq⟩).val ∈ parryMTPieces p qb.2
  have : (x - pγ p ⟨qb.1, hq⟩).val = y := by
    show x.val - parryGammaTranslation p qb.1 = y
    rw [hxe]; abel
  rw [this]; exact hy

theorem v_pos_parry (p : ParrySourceParam) : ∃ q : PQ p, 0 < pv p q := by
  refine ⟨⟨parryUnitShift p 0, parryUnitShift_mem p 0⟩, ?_⟩
  show 0 < (p.expanding () ()).value (parryUnitShift p 0)
  rw [parryUnitShift_value]
  simpa using (p.perronData () ()).omega_dual_pos ⟨0, p.scan_pos⟩

theorem branch_sub_parry (p : ParrySourceParam) (i : pE p) :
    (fun x => pγ p (pdq p i) + parryΦ p x) '' ptile p (pparent p i) ⊆ ptile p (pletter p i) := by
  rintro _ ⟨x, hx, rfl⟩
  have he : (pL p).get i ∈ (finAlphabetTable p.scan.N).steps
      (derivedSubstitution (parrySchema.at () ()) p) := List.get_mem _ _
  have h := (parryConclusionWitness p).certificate.mtBranch ((pL p).get i) he
  have hmem : (pγ p (pdq p i) + parryΦ p x).val =
      (parryConclusionWitness p).certificate.mtRepresentation.exact.affine ((pL p).get i) x.val := by
    rw [parry_affine_eq]; rfl
  show (pγ p (pdq p i) + parryΦ p x).val ∈ parryMTPieces p (pletter p i)
  rw [hmem]
  exact h ⟨x.val, hx, rfl⟩

theorem tile_sub_parry (p : ParrySourceParam) (b : Fin p.scan.N) :
    ∃ z0 : PT p, ptile p b ⊆ {z0} ∪
      ⋃ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (fun x => pγ p (pdq p i) + parryΦ p x) '' ptile p (pparent p i) := by
  classical
  by_cases hex : ∃ z1 ∈ ptile p b,
      z1.val = (parryConclusionWitness p).certificate.mtRepresentation.exact.point 0
  · obtain ⟨z1, hz1, hz1e⟩ := hex
    refine ⟨z1, ?_⟩
    intro z hz
    have hgifs := (parryConclusionWitness p).certificate.mtGIFS b
    have hz' : z.val ∈ (parryConclusionWitness p).certificate.mtRepresentation.completedRHS b := by
      rw [← hgifs]; exact hz
    rcases hz' with ⟨h0', hze⟩ | hbr
    · left
      have : z = z1 := Subtype.ext (hze.trans hz1e.symm)
      simp [this]
    · right
      obtain ⟨e, he, hl, y, hy, hye⟩ := ((parryConclusionWitness p).certificate.mtRepresentation.mem_completedBranchUnion_incoming_iff
        b z.val).1 hbr
      obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.1 he
      refine Set.mem_iUnion₂.2 ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((pL p).get i).letter = b
        rw [hi]; exact hl
      · have hy' : y ∈ parryMTPieces p e.parent := hy
        refine ⟨⟨y, parryMTPieces_subset_stableKernel p e.parent hy'⟩, ?_, ?_⟩
        · show y ∈ parryMTPieces p (pparent p i)
          have : pparent p i = e.parent := by
            show ((pL p).get i).parent = e.parent
            rw [hi]
          rw [this]; exact hy'
        · apply Subtype.ext
          show (pγ p (pdq p i)).val + parryMTInflate p y = z.val
          rw [← hye, parry_affine_eq]
          show parryGammaTranslation p (digitQ p ((pL p).get i)) + parryMTInflate p y =
            parryGammaTranslation p (digitQ p e) + parryMTInflate p y
          rw [hi]
  · refine ⟨0, ?_⟩
    intro z hz
    have hgifs := (parryConclusionWitness p).certificate.mtGIFS b
    have hz' : z.val ∈ (parryConclusionWitness p).certificate.mtRepresentation.completedRHS b := by
      rw [← hgifs]; exact hz
    rcases hz' with ⟨h0', hze⟩ | hbr
    · exact absurd ⟨z, hz, hze⟩ hex
    · right
      obtain ⟨e, he, hl, y, hy, hye⟩ := ((parryConclusionWitness p).certificate.mtRepresentation.mem_completedBranchUnion_incoming_iff
        b z.val).1 hbr
      obtain ⟨i, hi⟩ : ∃ i : pE p, (pL p).get i = e := List.mem_iff_get.1 he
      refine Set.mem_iUnion₂.2 ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((pL p).get i).letter = b
        rw [hi]; exact hl
      · have hy' : y ∈ parryMTPieces p e.parent := hy
        refine ⟨⟨y, parryMTPieces_subset_stableKernel p e.parent hy'⟩, ?_, ?_⟩
        · show y ∈ parryMTPieces p (pparent p i)
          have : pparent p i = e.parent := by
            show ((pL p).get i).parent = e.parent
            rw [hi]
          rw [this]; exact hy'
        · apply Subtype.ext
          show (pγ p (pdq p i)).val + parryMTInflate p y = z.val
          rw [← hye, parry_affine_eq]
          show parryGammaTranslation p (digitQ p ((pL p).get i)) + parryMTInflate p y =
            parryGammaTranslation p (digitQ p e) + parryMTInflate p y
          rw [hi]

/-- **The Parry self-replicating tiling data.** -/
noncomputable def parryTiling (p : ParrySourceParam) :
    SelfReplicatingTiling (PT p) (Fin p.scan.N) (pE p) (PQ p) where
  letter := pletter p
  parent := pparent p
  tile := ptile p
  tile_compact := ptile_compact p
  Φ := parryΦ p
  Φ_cont := parryΦ_continuous p
  Φ_cont' := parryΦ_symm_continuous p
  Φ_contract := parryΦ_contract p
  lam := (p.perronData () ()).lam
  lam_gt := (p.perronData () ()).lam_gt_one
  γ := pγ p
  v := pv p
  dq := pdq p
  w := (p.perronData () ()).omega_dual
  w_pos := (p.perronData () ()).omega_dual_pos
  pf := pf_parry p
  branch_sub := branch_sub_parry p
  tile_sub := tile_sub_parry p
  A := pA p
  A_γ := pA_γ p
  A_v := pA_v p
  slab := pslab p
  inj0 := fun q h1 _ => pγ_eq_zero p q h1
  cover := cover_parry p
  parent_exists := parent_exists_parry p
  v_pos := v_pos_parry p

noncomputable instance (p : ParrySourceParam) : MeasurableSpace (PT p) := borel _
instance (p : ParrySourceParam) : BorelSpace (PT p) := ⟨rfl⟩

/-- **Constant covering degree** of the Γ-translated subtiles of every admitted relation, at
every point of the relative representation space lying on no tile frontier. -/
theorem parry_degree_const (p : ParrySourceParam) (y1 y2 : PT p)
    (h1 : y1 ∈ (parryTiling p).Off) (h2 : y2 ∈ (parryTiling p).Off) :
    (parryTiling p).degree y1 = (parryTiling p).degree y2 :=
  (parryTiling p).degree_eq_of_off y1 y2 h1 h2

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

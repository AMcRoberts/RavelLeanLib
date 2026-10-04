import Foundations.Spectral.BetaPrimaryPowerCertificate
import Implementation.Substitutions.ParryNeighborBox

/-! Exact non-unit local pruning on the existing beta-primary carrier.
The power-divisibility check is an optional sound fast path only; it is not
a gate on the general quotient-aware neighbor method. -/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
open Implementation.Substitutions Foundations.Substitutions
open Foundations.Spectral Foundations.Spectral.BetaPrimary
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def primaryPowerCheck (R : ExactPowerBasisRing) (K : ℕ) : Bool :=
  (betaPrimes R).all fun ℓ => powerDivisible ℓ (betaCompanionMatrix R) K

theorem primaryPowerCheck_sound (R : ExactPowerBasisRing) (K : ℕ)
    (h : primaryPowerCheck R K = true) (i : Fin (betaPrimes R).length) :
    unitPart ((betaPrimes R).get i) (betaCompanionMatrix R) = ⊥ :=
  unitPart_eq_bot_of_powerDivisible _ _ K
    (List.all_eq_true.mp h _ (List.get_mem _ _))

theorem betaPoint_norm_le_one (R : ExactPowerBasisRing) (x : ZVector)
    (i : Fin (betaPrimes R).length) : ‖betaPoint R x i‖ ≤ 1 := by
  refine (norm_mk_le _ _ _).trans ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact padicPoint_norm_le_one R _ x

/-- Every completed subtile retains the exact integral local bound. -/
theorem ptile_local_le_one (p : ParrySourceParam) (b : Fin p.scan.N)
    (x : PT p) (hx : x ∈ ptile p b) (i : Fin (betaPrimes (parryRing p)).length) :
    ‖x.val.2 i‖ ≤ 1 := by
  have hs : parryMTPieces p b ⊆ {z : parryMTTarget p | ‖z.2 i‖ ≤ 1} := by
    change closure ((parryConclusionWitness p).certificate.mtRepresentation.exact.qImage b) ⊆ _
    apply closure_minimal
    · rintro z ⟨v,hv,rfl⟩
      change ‖betaPoint (parryRing p)
        (latticePowerBasisVector p.rel.length (finAlphabetTable p.scan.N) p.weight v) i‖ ≤ 1
      exact betaPoint_norm_le_one _ _ _
    · exact isClosed_le (continuous_norm.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  exact hs hx

def parryPrimaryOutside (p : ParrySourceParam) (K : ℕ) (q : QV p.rel) : Bool :=
  (List.finRange (betaPrimes (parryRing p)).length).any fun i =>
    primaryFractionOutside ((betaPrimes (parryRing p)).get i) (parryCompanion p) K q

theorem parryPrimaryOutside_sound (p : ParrySourceParam) (K : ℕ) (q : QV p.rel)
    (h : parryPrimaryOutside p K q = true) :
    ∃ i, 1 < ‖(parryGammaTranslation p q).2 i‖ := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i, primaryFractionOutside_sound _ _ K q hi⟩

/-- An exact denominator witness certifies an empty contact, not a budget stop. -/
theorem contact_empty_of_parryPrimaryOutside (p : ParrySourceParam) (K : ℕ)
    (d : PQ p) (b b' : Fin p.scan.N) (h : parryPrimaryOutside p K d.val = true) :
    (parryTiling p).contact d b b' = ∅ := by
  obtain ⟨i,_,hlocal⟩ := List.any_eq_true.mp h
  have hi := primaryFractionOutside_sound _ (parryCompanion p) K d.val hlocal
  have hb := unitPart_eq_bot_of_powerDivisible _ (parryCompanion p) K
    (Bool.and_eq_true_iff.mp hlocal).1
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hx'⟩
  have h1 := ptile_local_le_one p b x hx i
  have h2 := ptile_local_le_one p b' (x-pγ p d) hx' i
  have he : (pγ p d).val.2 i = x.val.2 i - (x-pγ p d).val.2 i := by simp
  have hd : ‖(pγ p d).val.2 i‖ ≤ 1 := by
    rw [he]
    have ht : ‖x.val.2 i - (x-pγ p d).val.2 i‖ ≤
        max ‖x.val.2 i‖ ‖(x-pγ p d).val.2 i‖ := by
      exact norm_sub_le_max_of_unitPart_bot _ _ hb _ _
    exact ht.trans (max_le h1 h2)
  exact (not_lt_of_ge hd) hi

/-- With a checked local power certificate, a nonempty contact has integer
power-basis coordinates, even when beta is not an algebraic unit. -/
theorem pQ_int_of_contact_primaryCheck (p : ParrySourceParam) (K : ℕ)
    (hc : primaryPowerCheck (parryRing p) K = true) (d : PQ p)
    (b b' : Fin p.scan.N) (hne : (parryTiling p).contact d b b' ≠ ∅) :
    ∀ j, ∃ z : ℤ, d.val j = z := by
  obtain ⟨x,hx,hx'⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hloc : ∀ i : Fin (betaPrimes (parryRing p)).length,
      ‖mk ((betaPrimes (parryRing p)).get i) (parryCompanion p)
        (fun j => (d.val j : ℚ_[(betaPrimes (parryRing p)).get i]))‖ ≤ 1 := by
    intro i
    have hb := primaryPowerCheck_sound _ K hc i
    have he : (pγ p d).val.2 i = x.val.2 i - (x-pγ p d).val.2 i := by simp
    change ‖(pγ p d).val.2 i‖ ≤ 1
    rw [he]
    exact (norm_sub_le_max_of_unitPart_bot _ _ hb _ _).trans
      (max_le (ptile_local_le_one p b x hx i) (ptile_local_le_one p b' _ hx' i))
  obtain ⟨m,v,_,hv⟩ := d.property
  have hint : (⇑(ratAct (parryCompanion p)))^[m] d.val =
      fun j => (zcoeff (latticePowerBasisVector p.rel.length
        (finAlphabetTable p.scan.N) p.weight v) j.val : ℚ) := by
    rw [← rationalBetaPowMul_eq_iterate]
    exact hv
  intro j
  apply isInt_of_forall_padicNorm_le_one
  intro ℓ hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hmem : ℓ ∈ (betaPrimes (parryRing p)).toFinset
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hmem)
    subst ℓ
    have hn := hloc i
    rw [norm_mk_eq_of_unitPart_bot _ _ (primaryPowerCheck_sound _ K hc i)] at hn
    have hj := (norm_le_pi_norm
      (fun k : Fin p.rel.length => (d.val k : ℚ_[(betaPrimes (parryRing p)).get i])) j).trans hn
    rw [Padic.eq_padicNorm] at hj
    exact_mod_cast hj
  · have hd := not_dvd_det_of_not_mem_betaPrimes (parryRing p) p.pos ℓ hℓ hmem
      (parry_constructor_constant_ne_zero () () p)
    have hiter : (⇑(act ℓ (parryCompanion p)))^[m]
        (fun k => (d.val k : ℚ_[ℓ])) ∈ lattice ℓ := by
      rw [act_iterate_cast,hint]
      exact cast_mem_lattice_of_int ℓ _
    have hl := mem_lattice_of_iterate_mem_lattice ℓ (parryCompanion p) hd m _ hiter
    rw [lattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hl
    have hj := hl j
    rw [Padic.eq_padicNorm] at hj
    exact_mod_cast hj

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

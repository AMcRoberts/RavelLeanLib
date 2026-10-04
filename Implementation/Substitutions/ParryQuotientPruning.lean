import Foundations.Spectral.BetaPrimaryIntegralLattice
import Implementation.Substitutions.ParryPrimaryPruning

/-! Quotient-aware arithmetic pruning, with no zero-unit-part requirement.
The compact integral lattice is `mk '' lattice` in the existing `Prim`.
For beta-localized arithmetic vectors, simultaneous membership in these
lattices is equivalent to integer power-basis coordinates. -/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
open Implementation.Substitutions Foundations.Substitutions
open Foundations.Spectral Foundations.Spectral.BetaPrimary
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ptile_local_mem_integralPrimary (p : ParrySourceParam) (b : Fin p.scan.N)
    (x : PT p) (hx : x ∈ ptile p b) (i : Fin (betaPrimes (parryRing p)).length) :
    x.val.2 i ∈ integralPrimary ((betaPrimes (parryRing p)).get i) (parryCompanion p) := by
  have hs : parryMTPieces p b ⊆ {z : parryMTTarget p |
      z.2 i ∈ integralPrimary ((betaPrimes (parryRing p)).get i) (parryCompanion p)} := by
    change closure ((parryConclusionWitness p).certificate.mtRepresentation.exact.qImage b) ⊆ _
    apply closure_minimal
    · rintro z ⟨v,hv,rfl⟩
      refine ⟨padicPoint (parryRing p) ((betaPrimes (parryRing p)).get i)
        (latticePowerBasisVector p.rel.length (finAlphabetTable p.scan.N) p.weight v),?_,rfl⟩
      rw [lattice,mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
      exact padicPoint_norm_le_one _ _ _
    · exact (integralPrimary_isCompact _ _).isClosed.preimage
        ((continuous_apply i).comp continuous_snd)
  exact hs hx

theorem pQ_int_of_integralPrimary (p : ParrySourceParam) (d : PQ p)
    (hloc : ∀ i : Fin (betaPrimes (parryRing p)).length,
      (pγ p d).val.2 i ∈ integralPrimary ((betaPrimes (parryRing p)).get i) (parryCompanion p)) :
    ∀ j, ∃ z : ℤ, d.val j = z := by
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
  have hiter : (⇑(act ℓ (parryCompanion p)))^[m]
      (fun k => (d.val k : ℚ_[ℓ])) ∈ lattice ℓ := by
    rw [act_iterate_cast,hint]
    exact cast_mem_lattice_of_int ℓ _
  have hl : (fun k => (d.val k : ℚ_[ℓ])) ∈ lattice ℓ := by
    by_cases hmem : ℓ ∈ (betaPrimes (parryRing p)).toFinset
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hmem)
      subst ℓ
      exact mem_lattice_of_integralPrimary _ _ (parryCompanion_det_ne_zero p) m _ hiter (hloc i)
    · have hd := not_dvd_det_of_not_mem_betaPrimes (parryRing p) p.pos ℓ hℓ hmem
        (parry_constructor_constant_ne_zero () () p)
      exact mem_lattice_of_iterate_mem_lattice _ _ hd m _ hiter
  rw [lattice,mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one] at hl
  have hj := hl j
  rw [Padic.eq_padicNorm] at hj
  exact_mod_cast hj

theorem pQ_int_of_nonempty_contact (p : ParrySourceParam) (d : PQ p)
    (b b' : Fin p.scan.N) (hne : (parryTiling p).contact d b b' ≠ ∅) :
    ∀ j, ∃ z : ℤ, d.val j = z := by
  obtain ⟨x,hx,hx'⟩ := Set.nonempty_iff_ne_empty.mpr hne
  apply pQ_int_of_integralPrimary p d
  intro i
  have he : (pγ p d).val.2 i = x.val.2 i - (x-pγ p d).val.2 i := by simp
  rw [he]
  exact integralPrimary_sub_mem _ _ (ptile_local_mem_integralPrimary p b x hx i)
    (ptile_local_mem_integralPrimary p b' _ hx' i)

theorem pQ_integralPrimary_iff_integer (p : ParrySourceParam) (d : PQ p) :
    (∀ i : Fin (betaPrimes (parryRing p)).length,
      (pγ p d).val.2 i ∈ integralPrimary ((betaPrimes (parryRing p)).get i) (parryCompanion p)) ↔
      ∀ j, ∃ z : ℤ, d.val j = z := by
  constructor
  · exact pQ_int_of_integralPrimary p d
  · intro h i
    choose z hz using h
    refine ⟨(fun j => (d.val j : ℚ_[(betaPrimes (parryRing p)).get i])),?_,rfl⟩
    have he : (fun j => (d.val j : ℚ_[(betaPrimes (parryRing p)).get i])) =
        fun j => (((z j : ℤ) : ℚ) : ℚ_[(betaPrimes (parryRing p)).get i]) := by
      funext j; rw [hz j]
    rw [he]
    exact cast_mem_lattice_of_int _ z

def localizedFractionOutside {rel : List ℤ} (q : QV rel) : Bool :=
  (List.finRange rel.length).any fun i => decide ((q i).den ≠ 1)

theorem contact_empty_of_localizedFractionOutside (p : ParrySourceParam) (d : PQ p)
    (b b' : Fin p.scan.N) (h : localizedFractionOutside d.val = true) :
    (parryTiling p).contact d b b' = ∅ := by
  by_contra hne
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  obtain ⟨z,hz⟩ := pQ_int_of_nonempty_contact p d b b' hne i
  have hd := of_decide_eq_true hi
  simpa [hz] using hd

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

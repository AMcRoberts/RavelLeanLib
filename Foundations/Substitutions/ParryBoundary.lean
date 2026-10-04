import Foundations.Substitutions.ParrySchema
import Foundations.Substitutions.ParryFirstCoincidenceIndex
import Foundations.Substitutions.ParryExpanding
import Foundations.Substitutions.ParryGammaDescent

/-!
# Boundary data of the Parry constructor

The exact first-coincidence index of the Parry substitution replaces the
constant bound: the constructor's own `boundedCoincidence` scan succeeds at
`parryFirstCoincidenceIndex`, which is the exact first index at which every pair
of letters coincides.
-/

namespace Foundations.Substitutions

open Foundations.WordSubstitution Foundations.Substitutions.ParryEndpoint ParryReturn

namespace ParryReturn.CanonicalGreedyOrbit

/-- The first digit of a canonical greedy orbit is positive, including the
one-letter case (where `β` is an integer `≥ 2`). -/
theorem first_digit_pos {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}
    (O : CanonicalGreedyOrbit digits N wrap) (hn : 0 < N) : 0 < digits.getD 0 0 := by
  by_cases hN : 2 ≤ N
  · exact O.first_positive hN
  · have hN1 : N = 1 := by omega
    subst hN1
    have hw : wrap = none := by
      rcases Option.eq_none_or_eq_some wrap with h | ⟨m, h⟩
      · exact h
      · subst h
        obtain ⟨hm0, hm, _⟩ := O.wrap_constraints hn m rfl
        omega
    subst hw
    have hs := O.step 0 (by omega)
    have hf := O.finite rfl
    rw [O.initial] at hs
    have hb := O.beta_gt_one
    by_contra h
    have h0 : digits.getD 0 0 = 0 := by omega
    rw [h0] at hs
    simp at hs
    rw [hf] at hs
    linarith

end ParryReturn.CanonicalGreedyOrbit

/-- The exact first-coincidence index of the Parry constructor at `p`. -/
def ParrySourceParam.coincidenceBound (p : ParrySourceParam) : ℕ :=
  parryFirstCoincidenceIndex (p.scan.digits) (p.scan.N) (p.scan.wrap)

theorem pairCoincidenceAt_iff (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (a b : Fin ((S.at o l).alphabetLength p)) (n : ℕ) :
    pairCoincidenceAt S o l p a b n = true ↔
      coincidenceTest (substituteIterate (derivedSubstitution (S.at o l) p) n a)
        (substituteIterate (derivedSubstitution (S.at o l) p) n b) = true := by
  simp only [pairCoincidenceAt, coincidenceTest, List.any_eq_true, List.mem_range]
  refine exists_congr fun i => and_congr_right fun hi =>
    exists_congr fun j => and_congr_right fun hj => ?_
  rcases hx : (substituteIterate (derivedSubstitution (S.at o l) p) n a)[i]? with _ | x <;>
  rcases hy : (substituteIterate (derivedSubstitution (S.at o l) p) n b)[j]? with _ | y <;>
  simp

/-- **The constructor's bounded all-pairs coincidence scan succeeds at the exact
first-coincidence index.** -/
theorem parrySchema_boundedCoincidence (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) :
    boundedCoincidence parrySchema o l p p.coincidenceBound = true := by
  have hd := parrySchema_derivedSubstitution o l p
  let O := p.canonicalOrbit
  have hn := p.scan_pos
  have hcert := parryFirstCoincidenceIndex_certified (p.scan.digits)
    (p.scan.N) (p.scan.wrap) hn
    (O.first_digit_pos hn)
    (fun m hm => (O.periodic m hm).1)
    (fun hw => O.terminal_positive hn hw)
    (fun m hm => O.cycle_positive m hm)
  unfold parryBoundedCoincidence at hcert
  unfold boundedCoincidence
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  apply List.any_eq_true.mpr
  obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hcert a (List.mem_finRange a)) b (List.mem_finRange b))
  refine ⟨k, hk, (pairCoincidenceAt_iff parrySchema o l p a b k).mpr ?_⟩
  rw [hd]
  exact hkt

/-! ### The Γ-descent of the Parry constructor -/

section GammaDescent

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
  Foundations.Substitutions.Geometry.ExactGamma Foundations.Substitutions.Dynamics

theorem ParrySourceParam.derived_images (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) :
    ParryImages (p.scan.digits) (p.scan.N) (p.scan.wrap)
      (p.scan_pos) (derivedSubstitution (parrySchema.at o l) p) := by
  rw [parrySchema_derivedSubstitution]
  exact parrySubstitution_images _ _ _ _

theorem ParrySourceParam.derived_nonErasing (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    NonErasing (derivedSubstitution (parrySchema.at o l) p) := by
  rw [parrySchema_derivedSubstitution]
  let O := p.canonicalOrbit
  exact parry_nonErasing _ _ _ (p.scan_pos)
    (fun m hm => (O.periodic m hm).1) (fun hw => O.terminal_positive (p.scan_pos) hw)

theorem ParrySourceParam.derived_returnLattice (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    SubstitutionRecurrence.returnLattice (derivedSubstitution (parrySchema.at o l) p) = ⊤ := by
  rw [parrySchema_derivedSubstitution]
  have ht (s : ScanResult) (hn : 0 < s.N)
      (he : s = ⟨greedyDigits p.domain,greedyCut p.domain,greedyWrap p.domain⟩) :
      SubstitutionRecurrence.returnLattice (parrySubstitution s.digits s.N s.wrap hn) = ⊤ := by
    cases he
    exact greedy_returnLattice_eq_top p.domain
  exact ht p.scan p.scan_pos p.scan_eq

theorem ParrySourceParam.derived_weightTransport (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    ExactWeightTransportValid (parrySchema.basis o l p)
      (derivedSubstitution (parrySchema.at o l) p) p.weight := by
  rw [parrySchema_derivedSubstitution]
  change ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩ p.sigma p.weight
  have hw : p.weight = (fun b : Fin p.scan.N => List.ofFn (greedyVec p.domain b.val)) :=
    funext p.weight_eq
  rw [hw]
  have ht (s : ScanResult) (hn : 0 < s.N)
      (he : s = ⟨greedyDigits p.domain,greedyCut p.domain,greedyWrap p.domain⟩) :
      ExactWeightTransportValid ⟨p.1.length,p.1.map Neg.neg⟩
        (parrySubstitution s.digits s.N s.wrap hn)
        (fun b : Fin s.N => List.ofFn (greedyVec p.domain b.val)) := by
    cases he
    exact parry_weightTransport p.domain p.irreducible
  exact ht p.scan p.scan_pos p.scan_eq

/-- **The Γ-descent of the Parry constructor**: every state of the translation
carrier descends, by the box-descent step, to the label-`0` slab, with a rank
that drops at every step. -/
noncomputable def ParrySourceParam.gammaDescent (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    ExactGammaDescent (parrySchema.basis o l p) (derivedSubstitution (parrySchema.at o l) p)
      (finAlphabetTable (p.scan.N)) p.weight (p.perronData o l) (p.expanding o l)
      (parryGammaDual (derivedSubstitution (parrySchema.at o l) p) (parrySchema.basis o l p)
        (finAlphabetTable (p.scan.N)) p.weight (p.perronData o l) (p.expanding o l))
      (parryGammaLowerFaces (p.scan_pos)
        (derivedSubstitution (parrySchema.at o l) p) (parrySchema.basis o l p)
        (finAlphabetTable (p.scan.N)) p.weight (p.perronData o l) (p.expanding o l)) :=
  parryGammaDescent (p.scan_pos) (derivedSubstitution (parrySchema.at o l) p)
    (parrySchema.basis o l p) (finAlphabetTable (p.scan.N)) p.weight
    (p.perronData o l) (p.expanding o l) (p.derived_images o l) (p.derived_nonErasing o l)
    (p.derived_weightTransport o l) (p.derived_returnLattice o l)

end GammaDescent

end Foundations.Substitutions

import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.Substitutions.ParryComputedData
import Foundations.Substitutions.ParryWeightTransport
import Foundations.Substitutions.ParryConstructorData
import Foundations.Substitutions.PerronDataCanonicalRoot

/-!
# The constructor over the Parry substitution of the greedy orbit

The source parameter is a relation the irreducible Pisot law admits, so the
parameter type carries the law's proof content: the relation polynomial is
irreducible with a root `β > 1`, whence `rel(0) ≠ 0` and the power-basis
multiplication by `β` is invertible. No positivity or sign hypothesis on the
relation is used. The alphabet, substitution words, and integer weights now
come from the executable scan and digit replay in `ParryComputedData`. The
classical greedy orbit is used only for their semantic specifications.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Foundations.Substitutions.ParryEndpoint ParryReturn

/-- **The constructor.** `emit`/`blockLength` are the Parry substitution of the
greedy cut; `basis` is the relation's power basis; `advance` is the algebraic
residual (`betaInv`) that makes `step_decomposition` hold unconditionally. -/
def parrySchema : ParametricSubstitutionSchema where
  Outer := Unit
  LawParam _ := Unit
  SourceParam _ _ := ParrySourceParam
  basis _ _ p := ⟨p.1.length, p.1.map Neg.neg⟩
  alphabetLength _ _ p := p.scan.N
  blockLength _ _ p a := (p.sigma a).length
  initial _ _ _ _ := 0
  emit _ _ p a offset _ := (p.sigma a).getD offset ⟨0, p.scan_pos⟩
  advance _ _ p a offset state :=
    betaInv ⟨p.1.length, p.1.map Neg.neg⟩
      (state - p.digit ((p.sigma a).getD offset ⟨0, p.scan_pos⟩))
  normalizerDigit _ _ p b := p.digit b
  normalizerStep _ _ _ := id
  normalizerTerminal _ _ _ := fun _ => true
  normalizerRank _ _ _ := fun _ => 0
  normalizerLegal _ _ _ := fun _ => True
  normalizer_step_decreases _ _ _ _ h := by simp at h
  normalizer_step_preserves _ _ _ _ _ := rfl
  normalizer_terminal_legal _ _ _ _ _ := trivial
  step_decomposition _ _ p a offset state := by
    have hn : 0 < ({ rank := p.1.length, relation := p.1.map Neg.neg } :
        ExactPowerBasisRing).rank := p.pos
    have := rationalBetaMul_betaInv ⟨p.1.length, p.1.map Neg.neg⟩ p.rel0_neg_ne hn
      (state - p.digit ((p.sigma a).getD offset ⟨0, p.scan_pos⟩))
    rw [this]
    abel
  sourceDigits _ _ _ _ := []
  sourceResidual _ _ p q word :=
    betaInvPow ⟨p.1.length, p.1.map Neg.neg⟩ word.length
      (q - exactWordEval p.digit word)
  source_decomposition _ _ p q word := by
    have hn : 0 < ({ rank := p.1.length, relation := p.1.map Neg.neg } :
        ExactPowerBasisRing).rank := p.pos
    rw [rationalBetaPowMul_betaInvPow ⟨p.1.length, p.1.map Neg.neg⟩ p.rel0_neg_ne hn
      word.length _]
    abel

/-! ### The derived substitution is the Parry substitution -/

theorem List.range_getD_eq_self {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem l d h2]


private theorem parrySchema_emittedBlockAux
    (o : parrySchema.Outer) (l : parrySchema.LawParam o) (p : ParrySourceParam)
    (a : Fin ((parrySchema.at o l).alphabetLength p)) :
    ∀ n start (state : ExactScalarState (parrySchema.basis o l p)),
      (emittedBlockAux (parrySchema.at o l) p a n start state).1 =
        (List.range n).map (fun i =>
          (p.sigma a).getD (start + i) ⟨0, p.scan_pos⟩) := by
  intro n
  induction n with
  | zero => intro start state; rfl
  | succ n ih =>
      intro start state
      show ((parrySchema.at o l).emit p a start state ::
          (emittedBlockAux (parrySchema.at o l) p a n (start + 1)
            ((parrySchema.at o l).advance p a start state)).1) = _
      rw [ih (start + 1) ((parrySchema.at o l).advance p a start state)]
      rw [List.range_succ_eq_map, List.map_cons]
      have hhead : (parrySchema.at o l).emit p a start state =
          (p.sigma a).getD (start + 0) ⟨0, p.scan_pos⟩ := by
        rw [Nat.add_zero]; rfl
      rw [hhead]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      show (p.sigma a).getD (start + 1 + i) ⟨0, p.scan_pos⟩ = _
      congr 1
      omega

theorem parrySchema_derivedSubstitution
    (o : parrySchema.Outer) (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    derivedSubstitution (parrySchema.at o l) p = p.sigma := by
  funext a
  have hstep := parrySchema_emittedBlockAux o l p a
    ((parrySchema.at o l).blockLength p a) 0 ((parrySchema.at o l).initial p a)
  have hgoal : (emittedBlockAux (parrySchema.at o l) p a
      ((parrySchema.at o l).blockLength p a) 0 ((parrySchema.at o l).initial p a)).1 =
    p.sigma a := by
    rw [hstep]
    simp only [Nat.zero_add]
    exact List.range_getD_eq_self (p.sigma a) ⟨0, p.scan_pos⟩
  exact hgoal

/-! ### Expansion and reachability, from the greedy orbit alone -/

/-- The Perron datum of the derived substitution, with eigenvalue `β`, built
directly on the derived substitution from the orbit states. -/
noncomputable def ParrySourceParam.perronData (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    PerronData (derivedSubstitution (parrySchema.at o l) p) := by
  have hd := parrySchema_derivedSubstitution o l p
  haveI : Nonempty (Fin ((parrySchema.at o l).alphabetLength p)) :=
    ⟨⟨0, p.scan_pos⟩⟩
  have e : incMat (derivedSubstitution (parrySchema.at o l) p) =
      parryMatrix (p.scan.digits) (p.scan.N) (p.scan.wrap)
        (p.scan_pos) := by
    rw [hd]; rfl
  refine perronDataOfLeftEigen (derivedSubstitution (parrySchema.at o l) p)
    (fun a => orbitState (p.canonicalOrbit) a)
    (fun a => orbitState_pos _ a) p.domain.β p.domain.one_lt ?_ ?_
  · intro j
    rw [e]
    exact orbitState_left_eigen (p.scan_pos) (p.canonicalOrbit) j
  · intro i j
    rw [e]
    exact parry_hConn (p.scan_pos) (p.canonicalOrbit) i j

/-- **Expansion of the Parry constructor.** -/
noncomputable def parrySchema_expansion (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    UniversalConstructorExpansion parrySchema o l p :=
  { perronData := p.perronData o l
    rootCertificate := CanonicalPerronRootCertificate.ofPerronData (p.perronData o l)
    perron_lam_eq_root := PerronData.lam_eq_canonicalPerronRoot (p.perronData o l) }

theorem incidence_pow_castQ {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℕ) (k : ℕ) (i j : A) :
    ((M.map (fun n : ℕ => (n : ℚ))) ^ k) i j = (((M ^ k) i j : ℕ) : ℚ) := by
  have : M.map (fun n : ℕ => (n : ℚ)) = (Nat.castRingHom ℚ).mapMatrix M := rfl
  rw [this, ← map_pow]
  rfl

/-- **Reachability of the Parry constructor**: explicit paths in the matrix
quiver, with a uniform bound, from the strong connectivity of the graph. -/
noncomputable def parrySchema_reachability (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    UniversalConstructorReachability parrySchema o l p := by
  classical
  have hd := parrySchema_derivedSubstitution o l p
  have hconn : ∀ i j : Fin ((parrySchema.at o l).alphabetLength p), ∃ k : ℕ,
      0 < ((((incidenceMatrix (derivedSubstitution (parrySchema.at o l) p)).map
        (fun n : ℕ => (n : ℚ))) ^ k) i j) := by
    rw [hd]
    intro i j
    obtain ⟨k, hk⟩ := parry_hConn (p.scan_pos) (p.canonicalOrbit) i j
    refine ⟨k, ?_⟩
    rw [incidence_pow_castQ]
    have hk2 := (parryMatrix_pow_eq_cast (digits := p.scan.digits)
      (wrap := p.scan.wrap) (p.scan_pos) k i j) ▸ hk
    exact_mod_cast hk2
  choose k hk using hconn
  let M : Matrix (Fin ((parrySchema.at o l).alphabetLength p))
      (Fin ((parrySchema.at o l).alphabetLength p)) ℚ :=
    (incidenceMatrix (derivedSubstitution (parrySchema.at o l) p)).map
      (fun n : ℕ => (n : ℚ))
  have hnn : ∀ i j, 0 ≤ M i j := fun i j => by simp [M]
  letI : Quiver (Fin ((parrySchema.at o l).alphabetLength p)) := Matrix.toQuiver M
  have hpath : ∀ i j, Nonempty {q : Quiver.Path i j // q.length = k i j} := fun i j =>
    (Matrix.pow_apply_pos_iff_nonempty_path hnn (k i j) i j).mp (hk i j)
  exact
    { path := fun i j => (Classical.choice (hpath i j)).1
      bound := Finset.univ.sup (fun q : Fin ((parrySchema.at o l).alphabetLength p) ×
        Fin ((parrySchema.at o l).alphabetLength p) => k q.1 q.2)
      path_length_le := fun i j => by
        rw [(Classical.choice (hpath i j)).2]
        exact Finset.le_sup (f := fun q : Fin ((parrySchema.at o l).alphabetLength p) ×
          Fin ((parrySchema.at o l).alphabetLength p) => k q.1 q.2) (Finset.mem_univ (i, j)) }

end Foundations.Substitutions

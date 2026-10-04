import Foundations.Substitutions.ParryChoice
import Foundations.Substitutions.GreedyCertificateGenerator

/-!
# Total certificate search

The certificate is pure rational data, so it is countable.  Searching the countable
family for the first accepted code is a computable function whose termination is
exactly the completeness theorem.  No certificate is supplied by the caller.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable

/-- The data of a certificate, as an encodable tuple. -/
abbrev GreedyBoundCode (n : ℕ) : Type :=
  (Fin n → Fin n → ℚ) × (Fin n → Fin n → ℚ) × (Fin n → ℚ) × ℚ ×
    (ℚ × ℚ × ℚ × ℚ × (Fin n → Fin n → ℚ) × (Fin n → ℚ))

def GreedyBoundCode.toCertificate (rel : List ℤ) (c : GreedyBoundCode rel.length) :
    GreedyBoundCertificate rel :=
  ⟨⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩,
    ⟨c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1,
      c.2.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.2⟩⟩

def GreedyBoundCode.ofCertificate {rel : List ℤ} (C : GreedyBoundCertificate rel) :
    GreedyBoundCode rel.length :=
  (C.stein.form, C.stein.factor, C.stein.weights, C.stein.margin,
    (C.slab.lower, C.slab.upper, C.slab.tau, C.slab.margin, C.slab.factor, C.slab.weights))

theorem GreedyBoundCode.toCertificate_ofCertificate {rel : List ℤ}
    (C : GreedyBoundCertificate rel) :
    (GreedyBoundCode.ofCertificate C).toCertificate rel = C := by
  cases C with
  | mk s l => cases s; cases l; rfl

/-- The `k`-th candidate: even indices run the exact generator at level `k/2`, odd
indices enumerate every rational certificate code.  The generator makes the search
fast; the enumeration makes it total. -/
def certificateCandidate (rel : List ℤ) (k : ℕ) : Option (GreedyBoundCertificate rel) :=
  if k % 2 = 0 then CertificateGenerator.generate rel (k / 2)
  else (Encodable.decode (k / 2) : Option (GreedyBoundCode rel.length)).map
    (fun c => c.toCertificate rel)

def certificateAccepted (rel : List ℤ) (k : ℕ) : Bool :=
  match certificateCandidate rel k with
  | some C => C.check
  | none => false

theorem certificateAccepted_exists (rel : List ℤ)
    (h : ∃ C : GreedyBoundCertificate rel, C.check = true) :
    ∃ k, certificateAccepted rel k = true := by
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * Encodable.encode (GreedyBoundCode.ofCertificate C) + 1, ?_⟩
  have h1 : (2 * Encodable.encode (GreedyBoundCode.ofCertificate C) + 1) % 2 = 1 := by omega
  have h2 : (2 * Encodable.encode (GreedyBoundCode.ofCertificate C) + 1) / 2 =
      Encodable.encode (GreedyBoundCode.ofCertificate C) := by omega
  unfold certificateAccepted certificateCandidate
  rw [if_neg (by omega), h2, Encodable.encodek]
  simpa [GreedyBoundCode.toCertificate_ofCertificate] using hC

/-- **The total certificate search**: the first accepted candidate. -/
def searchCertificate (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) :
    GreedyBoundCertificate rel :=
  have h : ∃ k, certificateAccepted rel k = true :=
    certificateAccepted_exists rel (Law.irreduciblePisot_has_greedyBoundCertificate rel hlaw)
  match certificateCandidate rel (Nat.find h) with
  | some C => C
  | none => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

theorem searchCertificate_check_aux (rel : List ℤ) (d : Option (GreedyBoundCertificate rel))
    (hs : (match d with
      | some C => C.check
      | none => false) = true) :
    (match d with
      | some C => C
      | none => (⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩ : GreedyBoundCertificate rel)).check = true := by
  cases d with
  | none => exact Bool.noConfusion hs
  | some C => exact hs

theorem searchCertificate_check (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) :
    (searchCertificate rel hlaw).check = true := by
  have h : ∃ k, certificateAccepted rel k = true :=
    certificateAccepted_exists rel (Law.irreduciblePisot_has_greedyBoundCertificate rel hlaw)
  exact searchCertificate_check_aux rel _ (Nat.find_spec h)

/-- **The total choice function**: Parry data of every irreducible Pisot relation, from
the relation alone. -/
def parryChoiceTotal (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) : Option ScanResult :=
  parryChoice (searchCertificate rel hlaw) (searchCertificate_check rel hlaw) hlaw

theorem parryChoiceTotal_eq_classical (rel : List ℤ) (hlaw : Law.irreduciblePisot rel)
    (D : GreedyMethodDomain rel) :
    parryChoiceTotal rel hlaw = some ⟨ParryReturn.greedyDigits D, ParryReturn.greedyCut D,
      ParryReturn.greedyWrap D⟩ :=
  parryChoice_eq_classical _ _ hlaw D

/-- Stage-source data uses its accepted certificate, without another search. -/
def ParrySourceParam.parryData (p : ParrySourceParam) : Option ScanResult :=
  parryChoice p.certificate p.checked p.law

theorem ParrySourceParam.parryData_eq (p : ParrySourceParam) :
    p.parryData = some ⟨ParryReturn.greedyDigits p.domain, ParryReturn.greedyCut p.domain,
      ParryReturn.greedyWrap p.domain⟩ :=
  parryChoice_eq_classical p.certificate p.checked p.law p.domain

/-- The budgeted stage: an accepted certificate among the first `budget` candidates of
the same stream the total search walks (generator and enumeration interleaved), or `none`
-- never an unbounded search.  It consumes the `β`-inverse artifact, so it cannot be
applied to a relation for which `β` is not invertible (`rel₀ = 0`). -/
def searchCertificateFuel (rel : List ℤ)
    (_inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩) (budget : ℕ) :
    Option {C : GreedyBoundCertificate rel // C.check = true} :=
  (List.range budget).findSome? fun k =>
    match certificateCandidate rel k with
    | some C => if h : C.check = true then some ⟨C, h⟩ else none
    | none => none

/-- **It is there; the budget was too small.**  Under the law, enough budget always
finds a certificate, and stays found. -/
theorem searchCertificateFuel_isSome_of_law (rel : List ℤ) (hlaw : Law.irreduciblePisot rel)
    (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩) :
    ∃ N, ∀ M, N ≤ M → (searchCertificateFuel rel inv M).isSome = true := by
  obtain ⟨k, hk⟩ := certificateAccepted_exists rel
    (Law.irreduciblePisot_has_greedyBoundCertificate rel hlaw)
  refine ⟨k + 1, fun M hM => ?_⟩
  unfold searchCertificateFuel
  rw [List.findSome?_isSome_iff]
  refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  unfold certificateAccepted at hk
  cases hc : certificateCandidate rel k with
  | none => rw [hc] at hk; exact Bool.noConfusion hk
  | some C =>
    rw [hc] at hk
    simp [hk]

/-! ### Strictly ordered failure classification

The stages fail in a fixed order, and the first stage consumes the only failure point
the later stages share.

0. **The law.**  Multiplication by `β` on the power basis is invertible exactly when
   `rel₀ ≠ 0` (`constructBetaInverse`).  When it is not, the relation polynomial is
   divisible by `x`, so it is not irreducible with a root above one; the obstruction is
   the proof object, and every later stage fails outright because each one needs that
   inverse (the stable and local-field actions are homeomorphisms only then).
1. **The budget.**  With the inverse available, the exact generator is tried for a bounded
   number of levels.  Running out is only a resource statement: this relation is too far
   in to calculate under these constraints.  It says nothing about the law or the
   relation, which the technique cannot see.
2. **The choice.**  An accepted certificate feeds the scanner. -/

inductive RelOutcome (rel : List ℤ) where
  | lawFails (obstruction : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩)
  | budgetExhausted (levels : ℕ)
  | certified (C : GreedyBoundCertificate rel) (hc : C.check = true)

def classifyRelation (rel : List ℤ) (levels : ℕ) : RelOutcome rel :=
  match constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error o => .lawFails o
  | .ok inv =>
    match searchCertificateFuel rel inv levels with
    | some C => .certified C.1 C.2
    | none => .budgetExhausted levels

/-- Assemble the stage artifact source exactly when classification certifies.
The classifier itself and its failure meanings are unchanged. -/
def ParrySourceParam.ofClassification (rel : List ℤ) (levels : ℕ) :
    Option ParrySourceParam :=
  match hinv : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ with
  | .error _ => none
  | .ok inv =>
    match classifyRelation rel levels with
    | .certified C hc => some (ParrySourceParam.ofCertified rel inv hinv C hc)
    | _ => none

theorem ParrySourceParam.ofClassification_eq_of_certified (rel : List ℤ) (levels : ℕ)
    (inv : BetaInverseArtifact ⟨rel.length,rel.map Neg.neg⟩)
    (hinv : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ = .ok inv)
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hout : classifyRelation rel levels = .certified C hc) :
    ofClassification rel levels = some (ofCertified rel inv hinv C hc) := by
  unfold ofClassification
  split
  · rename_i e he
    rw [hinv] at he
    cases he
  · rename_i inv' he
    have hi : inv' = inv := by
      rw [hinv] at he
      exact (Except.ok.inj he).symm
    subst inv'
    simp [hout]

/-- Stage 0 is a proof of failure of the law. -/
theorem classifyRelation_lawFails_not_law (rel : List ℤ) (levels : ℕ)
    (o : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩)
    (h : classifyRelation rel levels = .lawFails o) : ¬ Law.irreduciblePisot rel := by
  intro hlaw
  have hok := Law.betaInversion_available_under_irreduciblePisot rel hlaw
  unfold classifyRelation at h
  cases hc : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | error e => rw [hc] at hok; cases hok
  | ok a =>
    cases hs : searchCertificateFuel rel a levels with
    | none => simp [hc, hs] at h
    | some C => simp [hc, hs] at h

/-- **Under the law, budget exhaustion is never final**: a larger budget certifies. -/
theorem classifyRelation_certified_of_law (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) :
    ∃ N, ∀ M, N ≤ M → ∃ (C : GreedyBoundCertificate rel) (hc : C.check = true),
      classifyRelation rel M = .certified C hc := by
  have hok := Law.betaInversion_available_under_irreduciblePisot rel hlaw
  cases hc : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | error e => rw [hc] at hok; cases hok
  | ok inv =>
    obtain ⟨N, hN⟩ := searchCertificateFuel_isSome_of_law rel hlaw inv
    refine ⟨N, fun M hM => ?_⟩
    have hs := hN M hM
    cases hf : searchCertificateFuel rel inv M with
    | none => rw [hf] at hs; cases hs
    | some C => exact ⟨C.1, C.2, by simp [classifyRelation, hc, hf]⟩

/-- Certified outcome data, using the successful inverse stage rather than
a caller-provided law annotation. -/
def RelOutcome.parryData {rel : List ℤ}
    (inv : BetaInverseArtifact ⟨rel.length,rel.map Neg.neg⟩)
    (hinv : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ = .ok inv) :
    RelOutcome rel → Option ScanResult
  | .certified C hc => (ParrySourceParam.ofCertified rel inv hinv C hc).parryData
  | _ => none

end Foundations.Substitutions

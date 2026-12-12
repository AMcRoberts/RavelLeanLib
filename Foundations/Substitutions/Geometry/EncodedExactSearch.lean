import Foundations.Substitutions.Geometry.ExactMethodCoverage

/-! Exhaustive exact-certificate search. Heuristic proposers may be interleaved,
but completeness comes from enumeration of every finite encoded certificate.
A settings limit never refutes certificate existence. -/
namespace Foundations.Substitutions

variable {Artifact : Type*} [Encodable Artifact]

def searchEncodedCertificate (check : Artifact → Bool) (settings : ℕ) :
    Option {artifact : Artifact // check artifact = true} :=
  (List.range settings).findSome? fun code =>
    match Encodable.decode code with
    | none => none
    | some artifact => if accepted : check artifact = true then some ⟨artifact, accepted⟩ else none

/-- Every accepted finite certificate is found at a finite setting and all larger settings. -/
theorem searchEncodedCertificate_eventually_complete (check : Artifact → Bool)
    (available : ∃ artifact, check artifact = true) :
    ∃ N, ∀ settings, N ≤ settings → (searchEncodedCertificate check settings).isSome = true := by
  obtain ⟨artifact, accepted⟩ := available
  refine ⟨Encodable.encode artifact + 1, fun settings hsettings => ?_⟩
  unfold searchEncodedCertificate
  rw [List.findSome?_isSome_iff]
  refine ⟨Encodable.encode artifact, List.mem_range.mpr (by omega), ?_⟩
  simp only [Encodable.encodek, accepted, dite_true, Option.isSome_some]

/-- The method's own admissibility is existence of a checkable exact certificate. -/
def encodedCertificateMethod (check : Artifact → Bool) :
    ExactMethod Unit (fun _ => {artifact : Artifact // check artifact = true}) ℕ where
  execute _ := searchEncodedCertificate check
  valid _ _ := True
  sound := fun _ _ _ _ => trivial

theorem encodedCertificateMethod_covered (check : Artifact → Bool) :
    (encodedCertificateMethod check).EventuallyCovers (fun _ => ∃ artifact, check artifact = true) := by
  intro input available
  obtain ⟨N, hN⟩ := searchEncodedCertificate_eventually_complete check available
  refine ⟨N, fun settings hsettings => ?_⟩
  have hs := hN settings hsettings
  cases executed : searchEncodedCertificate check settings with
  | none => rw [executed] at hs; cases hs
  | some artifact => exact ⟨artifact, executed⟩

#print axioms searchEncodedCertificate_eventually_complete
end Foundations.Substitutions

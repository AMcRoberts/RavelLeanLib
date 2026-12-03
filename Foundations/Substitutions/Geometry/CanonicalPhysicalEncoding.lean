import Foundations.Substitutions.Geometry.PhysicalHistoryFibres

/-! A shared canonical encoding for histories and physical tilings. The mark
is the unique tile whose half-open interval contains zero. Canonicalization
forgets the arbitrary history/index mark, while preserving the full ordered
word and physical position. Real definitions here are semantic; executable
coordinates and ownership tests are supplied by the exact encoding module. -/
namespace Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization
variable {A : Type*} [Fintype A] [DecidableEq A]
  {σ : Substitution A} {length : A → ℝ}

def OwnsZero (C : Configuration σ length) (i : ℤ) : Prop :=
  C.endpoint i ≤ 0 ∧ 0 < C.endpoint (i+1)

omit [Fintype A] [DecidableEq A] in
theorem ownsZero_unique (C : Configuration σ length) {i j : ℤ}
    (hi : OwnsZero C i) (hj : OwnsZero C j) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · have order := C.increasing.monotone (show i+1 ≤ j by omega)
    have left := hi.2
    have right := hj.1
    linarith
  · exact same
  · have order := C.increasing.monotone (show j+1 ≤ i by omega)
    have left := hj.2
    have right := hi.1
    linarith

abbrev CanonicalEncoding (σ : Substitution A) (length : A → ℝ) :=
  {C : Configuration σ length // OwnsZero C 0}

noncomputable def canonicalize (C : Configuration σ length) : CanonicalEncoding σ length :=
  ⟨reindex C (Classical.choose (C.covers 0)),by
    simpa [OwnsZero,reindex,add_comm] using Classical.choose_spec (C.covers 0)⟩

def canonicalDecode (code : CanonicalEncoding σ length) : PhysicalTiling σ length :=
  Quotient.mk _ code.val

theorem canonicalize_same_physical (C : Configuration σ length) :
    canonicalDecode (canonicalize C) = (Quotient.mk _ C : PhysicalTiling σ length) :=
  reindex_same_physical_tiling C _

/-- Equal physical states have exactly one normalized indexed encoding. -/
theorem canonical_unique (C D : CanonicalEncoding σ length)
    (same : canonicalDecode C = canonicalDecode D) : C = D := by
  obtain ⟨k,hk⟩ := (same_physical_iff_reindex C.val D.val).mp same
  have owns : OwnsZero D.val k := by
    have hc := C.property
    rw [hk] at hc
    simpa [OwnsZero,reindex,add_comm] using hc
  have zero : k = 0 := ownsZero_unique D.val owns D.property
  apply Subtype.ext
  rw [hk,zero]
  apply Configuration.ext <;> funext i <;> simp [reindex]

/-- The physical side uses the same canonical representation as the history
side. This is independent of the quotient representative supplied to it. -/
noncomputable def canonicalEncode : PhysicalTiling σ length → CanonicalEncoding σ length :=
  Quotient.lift canonicalize (by
    intro C D same
    apply canonical_unique
    rw [canonicalize_same_physical,canonicalize_same_physical]
    exact Quotient.sound same)

theorem canonicalDecode_encode (T : PhysicalTiling σ length) :
    canonicalDecode (canonicalEncode T) = T := by
  induction T using Quotient.inductionOn with
  | h C => exact canonicalize_same_physical C

theorem canonicalEncode_decode (code : CanonicalEncoding σ length) :
    canonicalEncode (canonicalDecode code) = code := by
  apply canonical_unique
  exact canonicalDecode_encode _

noncomputable def physicalCanonicalEquiv : PhysicalTiling σ length ≃ CanonicalEncoding σ length where
  toFun := canonicalEncode
  invFun := canonicalDecode
  left_inv := canonicalDecode_encode
  right_inv := canonicalEncode_decode

noncomputable def canonicalHistoryEncoding (H : CofinalHistory σ)
    (positive : ∀ a, 0 < length a) (origin : ℝ) : CanonicalEncoding σ length :=
  canonicalize (realizeHistory H length positive origin)

/-- Both sides agree literally in the canonical representation. -/
theorem history_encoding_is_physical_encoding (H : CofinalHistory σ)
    (positive : ∀ a, 0 < length a) (origin : ℝ) :
    canonicalHistoryEncoding H positive origin =
      canonicalEncode (realizeHistoryPhysical H length positive origin) := rfl

theorem history_physical_eq_iff_canonical (H K : CofinalHistory σ)
    (positive : ∀ a, 0 < length a) (originH originK : ℝ) :
    realizeHistoryPhysical H length positive originH =
        realizeHistoryPhysical K length positive originK ↔
      canonicalHistoryEncoding H positive originH = canonicalHistoryEncoding K positive originK := by
  rw [history_encoding_is_physical_encoding,history_encoding_is_physical_encoding]
  exact physicalCanonicalEquiv.injective.eq_iff.symm

#print axioms history_physical_eq_iff_canonical
end Foundations.Substitutions.Geometry.PhysicalWordRealization

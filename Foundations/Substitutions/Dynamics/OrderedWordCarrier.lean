import Foundations.Substitutions.Dynamics.FiniteStrand

/-!
# Ordered words before the original-count projection

This ambient module has a separate basis vector for each finite ordered word.
It is not identified with the smaller original letter-count module. Actual
substitution and prefix concatenation act on it directly. Counting letters is
an explicit linear projection, and its intertwining with original incidence
is proved rather than presumed. No NC persistence or factor theorem is assumed.
-/
namespace Foundations.Substitutions.Dynamics.OrderedWordCarrier

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev Words (A : Type*) := List A →₀ ℚ

def word (w : List A) : Words A := Finsupp.single w 1

def counts (w : List A) : A → ℚ := fun a => (wordVector w a : ℚ)

def countProjection : Words A →ₗ[ℚ] (A → ℚ) := Finsupp.linearCombination ℚ counts

/-- Total coefficient, kept separately from original letter counts. -/
def augmentation : Words A →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ : List A => 1)

def substitute (σ : Foundations.WordSubstitution.Substitution A) : Words A →ₗ[ℚ] Words A :=
  Finsupp.lmapDomain ℚ ℚ (Foundations.WordSubstitution.substituteWord σ)

def appendRight (suffix : List A) : Words A →ₗ[ℚ] Words A :=
  Finsupp.lmapDomain ℚ ℚ (fun w => w++suffix)

def originalAction (σ : Foundations.WordSubstitution.Substitution A) :
    (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
  ((incidenceMatrixInt σ).map (Int.castRingHom ℚ)).mulVecLin

@[simp] theorem countProjection_word (w : List A) : countProjection (word w) = counts w := by
  simp [countProjection,word]

@[simp] theorem substitute_word (σ : Foundations.WordSubstitution.Substitution A) (w : List A) :
    substitute σ (word w) = word (Foundations.WordSubstitution.substituteWord σ w) := by
  simp [substitute,word]

@[simp] theorem appendRight_word (suffix w : List A) :
    appendRight suffix (word w) = word (w++suffix) := by
  simp [appendRight,word]

theorem counts_substitute (σ : Foundations.WordSubstitution.Substitution A) (w : List A) :
    counts (Foundations.WordSubstitution.substituteWord σ w) = originalAction σ (counts w) := by
  ext a
  have hi := congrFun (wordVector_substituteWord σ w) a
  have hq := congrArg (fun x : ℤ => (x : ℚ)) hi
  simpa [counts,originalAction,Matrix.mulVec,dotProduct] using hq

/-- Exact incidence intertwining AFTER the explicit order-forgetting map. -/
theorem countProjection_substitute (σ : Foundations.WordSubstitution.Substitution A) :
    (countProjection : Words A →ₗ[ℚ] (A → ℚ)).comp (substitute σ) =
      (originalAction σ).comp countProjection := by
  apply Finsupp.lhom_ext
  intro w c
  simp [countProjection,substitute,counts_substitute]

/-- Order-only relations remain in the projection kernel under source
substitution. Their existence alone is not an obstruction to coincidence. -/
theorem count_kernel_invariant (σ : Foundations.WordSubstitution.Substitution A)
    (x : Words A) (zero : countProjection x = 0) : countProjection (substitute σ x) = 0 := by
  have he := LinearMap.congr_fun (countProjection_substitute σ) x
  change countProjection (substitute σ x) = originalAction σ (countProjection x) at he
  rw [he,zero,map_zero]

theorem counts_append (u v : List A) : counts (u++v) = counts u+counts v := by
  ext a
  simp [counts,wordVector_append]

@[simp] theorem augmentation_word (w : List A) : augmentation (word w) = 1 := by
  simp [augmentation,word]

theorem augmentation_substitute (σ : Foundations.WordSubstitution.Substitution A) :
    (augmentation : Words A →ₗ[ℚ] ℚ).comp (substitute σ) = augmentation := by
  apply Finsupp.lhom_ext
  intro w c
  simp [augmentation,substitute]

/-- Concatenating a source digit is linear on WORDS. Its count image has
the affine digit term because actual word states have augmentation one.
The ubiquitous augmentation coordinate is not an extra ORIGINAL factor. -/
theorem countProjection_appendRight (suffix : List A) (x : Words A) :
    countProjection (appendRight suffix x) = countProjection x+augmentation x • counts suffix := by
  have he : (countProjection : Words A →ₗ[ℚ] (A → ℚ)).comp (appendRight suffix) =
      countProjection+augmentation.smulRight (counts suffix) := by
    apply Finsupp.lhom_ext
    intro w c
    simp [countProjection,appendRight,augmentation,counts_append,smul_add]
  exact LinearMap.congr_fun he x

theorem word_injective : Function.Injective (word : List A → Words A) := by
  intro u v same
  by_contra different
  have he := congrArg (fun x : Words A => x u) same
  simp [word,Finsupp.single_apply,different,Ne.symm different] at he

theorem count_zero_of_equal_counts {u v : List A} (same : counts u = counts v) :
    countProjection (word u-word v) = 0 := by
  rw [map_sub,countProjection_word,countProjection_word,same,sub_self]

theorem word_difference_nonzero {u v : List A} (different : u ≠ v) : word u-word v ≠ 0 := by
  exact sub_ne_zero.mpr (fun same => different (word_injective same))

/-- Histories append the actual original prefix AFTER substituting the old
ordered prefix. This keeps the order data which letter counts suppress. -/
theorem source_prefix_extension (σ : Foundations.WordSubstitution.Substitution A)
    (pre digit : List A) :
    appendRight digit (substitute σ (word pre)) =
      word (Foundations.WordSubstitution.substituteWord σ pre++digit) := by
  rw [substitute_word,appendRight_word]

theorem source_prefix_extension_counts (σ : Foundations.WordSubstitution.Substitution A)
    (pre digit : List A) :
    countProjection (appendRight digit (substitute σ (word pre))) =
      originalAction σ (counts pre)+counts digit := by
  rw [source_prefix_extension,countProjection_word,counts_append,counts_substitute]

/-- The literal source-word update includes the ACTUAL appended prefix.
It is not the homogeneous substitution map with that prefix erased. -/
def prefixUpdate (σ : Foundations.WordSubstitution.Substitution A)
    (digit w : List A) : List A :=
  Foundations.WordSubstitution.substituteWord σ w ++ digit

/-- Exact composition of two source updates. The earlier digit is itself
substituted before the later digit is appended. -/
theorem prefixUpdate_comp (σ τ : Foundations.WordSubstitution.Substitution A)
    (later earlier w : List A) :
    prefixUpdate σ later (prefixUpdate τ earlier w) =
      Foundations.WordSubstitution.substituteWord σ
        (Foundations.WordSubstitution.substituteWord τ w) ++
        (Foundations.WordSubstitution.substituteWord σ earlier ++ later) := by
  simp [prefixUpdate,Foundations.WordSubstitution.substituteWord_append,List.append_assoc]

/-- The proposed ordinary-word-algebra hypothesis fails for EVERY
nonempty source prefix: the update is multiplicative exactly when its
appended digit is empty. Empty input words already detect the failure.
This rules out applying a unital/torsion word-automorphism lemma directly
to these actual branch maps. It is not an impossibility theorem for LCP. -/
theorem prefixUpdate_preserves_concat_iff (σ : Foundations.WordSubstitution.Substitution A)
    (digit : List A) :
    (∀ u v, prefixUpdate σ digit (u++v) =
      prefixUpdate σ digit u ++ prefixUpdate σ digit v) ↔ digit = [] := by
  constructor
  · intro preserves
    have h := congrArg List.length (preserves [] [])
    change digit.length = (digit ++ digit).length at h
    rw [List.length_append] at h
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl u v
    simp [prefixUpdate,Foundations.WordSubstitution.substituteWord_append]

end

end Foundations.Substitutions.Dynamics.OrderedWordCarrier

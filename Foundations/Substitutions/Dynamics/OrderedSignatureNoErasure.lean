import Foundations.Substitutions.Dynamics.SubstitutionMagnusSpectrum
import Foundations.Substitutions.Dynamics.OriginalCountErasure

/-! The leading ordered signature cannot disappear under a nonsingular
original incidence, even at an arbitrarily high order. -/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution Matrix Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The degree component of the action of a linear map on words. -/
def wordTensor {R : Type*} [CommMonoid R] (M : Matrix A A R) (d : ℕ) : Matrix (Fin d → A) (Fin d → A) R :=
  fun u v => ∏ i, M (u i) (v i)

theorem wordTensor_mul {R : Type*} [CommSemiring R] (M N : Matrix A A R) (d : ℕ) :
    wordTensor (M * N) d = wordTensor M d * wordTensor N d := by
  ext u v
  simp only [wordTensor, Matrix.mul_apply, ← prod_mul_distrib]
  exact Fintype.prod_sum (fun i a => M (u i) a * N a (v i))

theorem wordTensor_smul_one {R : Type*} [CommSemiring R] (c : R) (d : ℕ) :
    wordTensor (c • (1 : Matrix A A R)) d = c ^ d • (1 : Matrix (Fin d → A) (Fin d → A) R) := by
  ext u v
  by_cases eq : u = v
  · subst v
    simp [wordTensor, Matrix.one_apply]
  · have diff : ∃ i, u i ≠ v i := by
      by_contra! h
      exact eq (funext h)
    obtain ⟨i, hi⟩ := diff
    have vanish : (c • (1 : Matrix A A R)) (u i) (v i) = 0 := by
      simp [Matrix.one_apply, hi]
    rw [wordTensor, Finset.prod_eq_zero (mem_univ i) vanish]
    simp [eq]

/-- A determinant need only be nonzero. The tensor adjugate multiplies
by its degree power, so the claim is valid over integer counts. -/
theorem wordTensor_mulVec_injective {R : Type*} [CommRing R] [IsDomain R] (M : Matrix A A R) (det : M.det ≠ 0) (d : ℕ) :
    Function.Injective (fun x => wordTensor M d *ᵥ x) := by
  intro x y equal
  have left : wordTensor M.adjugate d * wordTensor M d =
      M.det ^ d • (1 : Matrix (Fin d → A) (Fin d → A) R) := by
    rw [← wordTensor_mul, Matrix.adjugate_mul, wordTensor_smul_one]
  have inverse := congrArg (fun z => wordTensor M.adjugate d *ᵥ z) equal
  simp only [mulVec_mulVec, left, smul_mulVec, one_mulVec] at inverse
  funext i
  have coord := congrFun inverse i
  change M.det ^ d * x i = M.det ^ d * y i at coord
  exact mul_left_cancel₀ (pow_ne_zero _ det) coord

/-- The actual Magnus diagonal blocks preserve every nonzero leading
difference if the original incidence is nonsingular. -/
theorem tensorBlock_mulVec_injective (σ : Substitution A)
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0) (d : ℕ) :
    Function.Injective (fun x => tensorBlock σ d *ᵥ x) :=
  wordTensor_mulVec_injective (Matrix.of fun a b : A => ((σ b).count a : ℤ)) det d

omit [Fintype A] [DecidableEq A] in
private theorem monomial_to_single (w : List A) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A)) (monomial w) =
      MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
  classical
  induction w with
  | nil => simp [monomial, MonoidAlgebra.one_def]
  | cons a w ih =>
    rw [monomial, map_mul, ih, FreeMonoid.ofList_cons]
    have gen : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A))
        (FreeAlgebra.ι ℤ a) = MonoidAlgebra.single (FreeMonoid.of a) 1 := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [gen, MonoidAlgebra.single_mul_single, mul_one]

private theorem evalTerms_coefficient (L : List (List A)) (q : List A) :
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A))
        (evalTerms L)).coeff (FreeMonoid.ofList q) = (L.count q : ℤ) := by
  classical
  induction L with
  | nil => simp
  | cons v L ih =>
    change ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A))
          (monomial v + evalTerms L)).coeff (FreeMonoid.ofList q) = _
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, monomial_to_single, ih,
      MonoidAlgebra.coeff_single]
    by_cases same : v = q
    · subst v
      simp [add_comm]
    · have diff : FreeMonoid.ofList v ≠ FreeMonoid.ofList q :=
        fun h => same (FreeMonoid.ofList.injective h)
      simp [diff, same]

private theorem terms_count_substitute (σ : Substitution A) (w q : List A) :
    (terms (substituteWord σ w)).count q = ((terms w).flatMap (expand σ)).count q := by
  have h := action_signature σ w
  have mapsTerms (L : List (List A)) : action σ (evalTerms L) =
      evalTerms (L.flatMap (expand σ)) := by
    induction L with
    | nil => simp
    | cons v L ih =>
      change action σ (monomial v + evalTerms L) =
        evalTerms (expand σ v ++ L.flatMap (expand σ))
      rw [map_add, ih, action_monomial, evalTerms_append]
  rw [signature_eq_terms, signature_eq_terms, map_add, map_one, mapsTerms] at h
  have equal := add_left_cancel h
  have ex := congrArg (fun P : Poly A =>
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A)) P).coeff (FreeMonoid.ofList q)) equal
  rw [evalTerms_coefficient, evalTerms_coefficient] at ex
  exact_mod_cast ex.symm

omit [Fintype A] in
private theorem list_weighted_sum (L : List (List A)) (S : Finset (List A))
    (covers : ∀ u ∈ L, u ∈ S) (f : List A → ℕ) :
    (L.map f).sum = ∑ u ∈ S, L.count u * f u := by
  classical
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => covers v (List.mem_cons_of_mem u hv))]
    have member : u ∈ S := covers u (by simp)
    simp only [List.count_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp only [beq_iff_eq]
    rw [sum_ite_eq, if_pos member, add_comm]

private theorem coefficient_substitute_sum (σ : Substitution A) (w q : List A)
    (S : Finset (List A)) (covers : ∀ u ∈ terms w, u ∈ S) :
    ((terms (substituteWord σ w)).count q : ℤ) =
      ∑ u ∈ S, ((terms w).count u : ℤ) * ((expand σ u).count q : ℤ) := by
  rw [terms_count_substitute, List.count_flatMap, list_weighted_sum _ S covers]
  push_cast
  rfl

/-- At an order where all lower coefficients agree, the signed
difference is carried exactly by the original incidence tensor. -/
theorem leading_signature_difference_transport (σ : Substitution A)
    (x y : List A) (d : ℕ)
    (lower : ∀ q : List A, q.length < d → (terms x).count q = (terms y).count q) :
    (fun u : Fin d → A => ((terms (substituteWord σ x)).count (List.ofFn u) : ℤ) -
      ((terms (substituteWord σ y)).count (List.ofFn u) : ℤ)) =
      tensorBlock σ d *ᵥ (fun v => ((terms x).count (List.ofFn v) : ℤ) -
        ((terms y).count (List.ofFn v) : ℤ)) := by
  classical
  let deg : Finset (List A) := Finset.univ.image (fun v : Fin d → A => List.ofFn v)
  let S : Finset (List A) := (terms x).toFinset ∪ (terms y).toFinset ∪ deg
  have sx : ∀ u ∈ terms x, u ∈ S := fun u hu =>
    mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr hu))
  have sy : ∀ u ∈ terms y, u ∈ S := fun u hu =>
    mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hu))
  have alldeg (w : List A) (eq : w.length = d) : w ∈ deg := by
    have e : w = List.ofFn (fun v : Fin d => w[(Fin.cast eq.symm v)]) := by
      subst d
      simp
    exact mem_image.mpr ⟨_, mem_univ _, e.symm⟩
  funext u
  let q := List.ofFn u
  have qdeg : q.length = d := List.length_ofFn
  change ((terms (substituteWord σ x)).count q : ℤ) -
    ((terms (substituteWord σ y)).count q : ℤ) = _
  rw [coefficient_substitute_sum σ x q S sx, coefficient_substitute_sum σ y q S sy, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  have onlyDeg :
      (∑ w ∈ deg, (((terms x).count w : ℤ) - ((terms y).count w : ℤ)) *
        ((expand σ w).count q : ℤ)) =
      ∑ w ∈ S, (((terms x).count w : ℤ) - ((terms y).count w : ℤ)) *
        ((expand σ w).count q : ℤ) := by
    apply sum_subset (fun w hw => mem_union_right _ hw)
    intro w _ out
    rcases lt_trichotomy w.length d with short | exactD | long
    · rw [lower _ short, sub_self, zero_mul]
    · exact (out (alldeg w exactD)).elim
    · have absent : q ∉ expand σ w := by
        intro mem
        have le := expand_length_le σ mem
        rw [qdeg] at le
        omega
      rw [List.count_eq_zero.mpr absent, Nat.cast_zero, mul_zero]
  rw [← onlyDeg]
  unfold deg
  rw [sum_image (fun a _ b _ eq => List.ofFn_injective eq)]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro v _
  rw [show q = List.ofFn u from rfl, expand_tensorBlock]
  ring

omit [Fintype A] in
private theorem subword_degree {w q : List A} (h : q ∈ terms w) :
    q.length ≤ w.length ∧ (q.length = w.length → q = w) := by
  induction w generalizing q with
  | nil => simp [terms] at h
  | cons a w ih =>
    simp only [terms, List.mem_append, List.mem_singleton, List.mem_map] at h
    rcases h with (rfl | h) | ⟨v, hv, rfl⟩
    · simp only [List.length_cons, List.length_nil]
      constructor
      · omega
      · intro len
        have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
        rw [empty]
    · have le := (ih h).1
      simp only [List.length_cons]
      exact ⟨by omega, by omega⟩
    · have ⟨le, exactWord⟩ := ih hv
      simp only [List.length_cons]
      exact ⟨by omega, fun eq => congrArg (a :: ·) (exactWord (by omega))⟩

omit [Fintype A] [DecidableEq A] in
private theorem word_mem_own_terms {w : List A} (nonempty : w ≠ []) : w ∈ terms w := by
  induction w with
  | nil => exact (nonempty rfl).elim
  | cons a w ih =>
    simp only [terms, List.mem_append, List.mem_singleton, List.mem_map]
    by_cases empty : w = []
    · exact Or.inl (Or.inl (by rw [empty]))
    · exact Or.inr ⟨w, ih empty, rfl⟩

/-- The full-length subword determines the word. This gives an actual
finite detecting order for any two distinct positive words. -/
theorem exists_signature_difference {x y : List A} (different : x ≠ y) :
    ∃ q : List A, (terms x).count q ≠ (terms y).count q := by
  have top {u v : List A} (ge : v.length ≤ u.length) (ne : u ≠ v) :
      (terms u).count u ≠ (terms v).count u := by
    have uNonempty : u ≠ [] := by
      intro empty
      subst u
      apply ne
      exact (List.length_eq_zero_iff.mp (by simpa using ge)).symm
    have absent : u ∉ terms v := by
      intro h
      have ⟨le, exactWord⟩ := subword_degree h
      exact ne (exactWord (le_antisymm le ge))
    rw [List.count_eq_zero.mpr absent]
    exact (List.count_pos_iff.mpr (word_mem_own_terms uNonempty)).ne'
  rcases le_total y.length x.length with h | h
  · exact ⟨x, top h different⟩
  · exact ⟨y, (top h different.symm).symm⟩

def FirstSignatureDifference (x y : List A) (d : ℕ) : Prop :=
  (∀ q : List A, q.length < d → (terms x).count q = (terms y).count q) ∧
    ∃ q : List A, q.length = d ∧ (terms x).count q ≠ (terms y).count q

theorem distinct_words_have_first_signature_difference {x y : List A} (different : x ≠ y) :
    ∃ d, FirstSignatureDifference x y d := by
  classical
  obtain ⟨q, hq⟩ := exists_signature_difference different
  have existsD : ∃ d, ∃ q : List A, q.length = d ∧ (terms x).count q ≠ (terms y).count q :=
    ⟨q.length, q, rfl, hq⟩
  exact ⟨Nat.find existsD, fun q shorter => by
    by_contra ne
    exact Nat.find_min existsD shorter ⟨q, rfl, ne⟩, Nat.find_spec existsD⟩

omit [Fintype A] [DecidableEq A] in
private theorem recover_list_as_word (q : List A) {d : ℕ} (len : q.length = d) :
    ∃ u : Fin d → A, List.ofFn u = q := by
  subst d
  exact ⟨fun i => q[i], by simp⟩

/-- The *first* disagreement survives the actual ordered substitution
at exactly the same degree. Both the preservation of lower agreement
and the nonvanishing of the leading difference are proved here. -/
theorem first_signature_difference_preserved (σ : Substitution A)
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    {x y : List A} {d : ℕ} (first : FirstSignatureDifference x y d) :
    FirstSignatureDifference (substituteWord σ x) (substituteWord σ y) d := by
  constructor
  · intro q short
    obtain ⟨u, hu⟩ := recover_list_as_word q rfl
    have next := congrFun (leading_signature_difference_transport σ x y q.length
      (fun v small => first.1 v (small.trans short))) u
    have zeros : (fun v : Fin q.length → A =>
        ((terms x).count (List.ofFn v) : ℤ) - ((terms y).count (List.ofFn v) : ℤ)) = 0 := by
      funext v
      have agree := first.1 (List.ofFn v) (by simpa only [List.length_ofFn] using short)
      simp [agree]
    rw [zeros, mulVec_zero, hu] at next
    exact_mod_cast (sub_eq_zero.mp next)
  · by_contra! none
    have output : (fun u : Fin d → A => ((terms (substituteWord σ x)).count (List.ofFn u) : ℤ) -
        ((terms (substituteWord σ y)).count (List.ofFn u) : ℤ)) = 0 := by
      funext u
      have agree := none (List.ofFn u) List.length_ofFn
      simp [agree]
    rw [leading_signature_difference_transport σ x y d first.1, ← mulVec_zero (tensorBlock σ d)]
      at output
    have eqVec := tensorBlock_mulVec_injective σ det d output
    obtain ⟨q, len, ne⟩ := first.2
    obtain ⟨u, hu⟩ := recover_list_as_word q len
    apply ne
    have drop := congrFun eqVec u
    rw [hu] at drop
    exact_mod_cast (sub_eq_zero.mp drop)

/-- Every physical inflation preserves the same first detecting order
as long as the original incidence has nonzero determinant. -/
theorem native_first_signature_difference_all_depths {n : ℕ} (σ : PisotSpec.Subst n)
    (det : σ.mat.det ≠ 0) {x y : List (Fin n)} {d : ℕ}
    (first : FirstSignatureDifference x y d) (r : ℕ) :
    FirstSignatureDifference (x.flatMap (σ.iter r)) (y.flatMap (σ.iter r)) d := by
  induction r with
  | zero => simpa [PisotSpec.Subst.iter] using first
  | succ r ih =>
    have expand (w : List (Fin n)) :
        w.flatMap (σ.iter (r + 1)) = substituteWord σ.img (w.flatMap (σ.iter r)) := by
      unfold substituteWord
      rw [List.flatMap_assoc]
      rfl
    rw [expand, expand]
    exact first_signature_difference_preserved σ.img det ih

/-- The degree-zero coefficient is included when composing pieces. -/
noncomputable def wordCoefficient (w q : List A) : ℤ :=
  ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := A)) (signature w)).coeff
    (FreeMonoid.ofList q)

theorem wordCoefficient_eq (w q : List A) :
    wordCoefficient w q = (if q = [] then 1 else 0) + (terms w).count q := by
  classical
  unfold wordCoefficient
  rw [signature_eq_terms, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    evalTerms_coefficient, map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  have eq : FreeMonoid.ofList q = (1 : FreeMonoid A) ↔ q = [] := by
    rw [← FreeMonoid.ofList_nil, FreeMonoid.ofList.injective.eq_iff]
  have reverse : (1 : FreeMonoid A) = FreeMonoid.ofList q ↔ q = [] := eq_comm.trans eq
  simp [Finsupp.single_apply, reverse]

@[simp] theorem wordCoefficient_empty (w : List A) : wordCoefficient w [] = 1 := by
  have no : ([] : List A) ∉ terms w := fun h => mem_terms_nonempty h rfl
  simp [wordCoefficient_eq, List.count_eq_zero.mpr no]

omit [Fintype A] [DecidableEq A] in
theorem wordCoefficient_concat (u v q : List A) :
    wordCoefficient (u ++ v) q =
      ∑ i ∈ range (q.length + 1), wordCoefficient u (q.take i) * wordCoefficient v (q.drop i) := by
  classical
  let split (i : ℕ) := (FreeMonoid.ofList (q.take i), FreeMonoid.ofList (q.drop i))
  let S := (range (q.length + 1)).image split
  have matchSplit {entry : FreeMonoid A × FreeMonoid A} :
      entry ∈ S ↔ entry.1 * entry.2 = FreeMonoid.ofList q := by
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      change FreeMonoid.ofList (q.take i) * FreeMonoid.ofList (q.drop i) = _
      rw [← FreeMonoid.ofList_append, List.take_append_drop]
    · intro h
      let l := entry.1.toList
      let r := entry.2.toList
      have decomposed : l ++ r = q := by
        apply FreeMonoid.ofList.injective
        simpa [l, r, FreeMonoid.ofList_append] using h
      have inside : l.length ∈ range (q.length + 1) := by
        rw [← decomposed, List.length_append, mem_range]
        omega
      apply mem_image.mpr
      refine ⟨l.length, inside, ?_⟩
      unfold split
      rw [← decomposed]
      simp [l, r]
  have splitInjective : Set.InjOn split (↑(range (q.length + 1)) : Set ℕ) := by
    intro i hi j hj eq
    have word : q.take i = q.take j := FreeMonoid.ofList.injective (congrArg Prod.fst eq)
    have lengths := congrArg List.length word
    have hi' : i ≤ q.length := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ q.length := by simpa [Nat.lt_succ_iff] using hj
    simpa only [List.length_take, min_eq_left hi', min_eq_left hj'] using lengths
  unfold wordCoefficient
  rw [signature_append, map_mul, MonoidAlgebra.coeff_mul_antidiag _ _ _ S (fun {_} => matchSplit)]
  unfold S
  rw [sum_image (fun _ h₁ _ h₂ h => splitInjective h₁ h₂ h)]

/-- Two matching lower-order profiles contribute additively at the
first order where either can disagree. This is the mechanism needed
when one substitution step is split into several balanced children. -/
theorem wordCoefficient_concat_difference (x y u v q : List A)
    (left : ∀ a : List A, a.length < q.length → wordCoefficient x a = wordCoefficient y a)
    (right : ∀ a : List A, a.length < q.length → wordCoefficient u a = wordCoefficient v a) :
    wordCoefficient (x ++ u) q - wordCoefficient (y ++ v) q =
      (wordCoefficient x q - wordCoefficient y q) + (wordCoefficient u q - wordCoefficient v q) := by
  by_cases empty : q = []
  · subst q
    simp
  have nz : q.length ≠ 0 := fun z => empty (List.length_eq_zero_iff.mp z)
  rw [wordCoefficient_concat, wordCoefficient_concat, ← sum_sub_distrib]
  have split (i : ℕ) (hi : i ∈ range (q.length + 1)) :
      wordCoefficient x (q.take i) * wordCoefficient u (q.drop i) -
          wordCoefficient y (q.take i) * wordCoefficient v (q.drop i) =
        (if i = q.length then wordCoefficient x q - wordCoefficient y q else 0) +
        (if i = 0 then wordCoefficient u q - wordCoefficient v q else 0) := by
    by_cases start : i = 0
    · subst i
      simp [Ne.symm nz]
    · by_cases finish : i = q.length
      · subst i
        simp [nz]
      · have bound : i < q.length := by have h := mem_range.mp hi; omega
        have smallL : (q.take i).length < q.length := by
          rw [List.length_take, min_eq_left bound.le]
          exact bound
        have smallR : (q.drop i).length < q.length := by
          rw [List.length_drop]
          omega
        rw [left _ smallL, right _ smallR, sub_self, if_neg finish, if_neg start, add_zero]
  rw [sum_congr rfl split, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (by simp : q.length ∈ range (q.length + 1)), if_pos (by simp : 0 ∈ range (q.length + 1))]

/-- Leading differences add across an entire literal decomposition,
retaining every child occurrence. -/
theorem wordCoefficient_flatMap_difference {V : Type*} (x y : V → List A)
    (children : List V) (q : List A)
    (lower : ∀ v ∈ children, ∀ a : List A, a.length < q.length →
      wordCoefficient (x v) a = wordCoefficient (y v) a) :
    wordCoefficient (children.flatMap x) q - wordCoefficient (children.flatMap y) q =
      (children.map (fun v => wordCoefficient (x v) q - wordCoefficient (y v) q)).sum := by
  induction children generalizing q with
  | nil => simp
  | cons v rest ih =>
    have tailSmall (a : List A) (small : a.length < q.length) :
        wordCoefficient (rest.flatMap x) a = wordCoefficient (rest.flatMap y) a := by
      have tail := ih a (fun t ht b hb => lower t (List.mem_cons_of_mem v ht) b (hb.trans small))
      have zero : (rest.map (fun t => wordCoefficient (x t) a -
          wordCoefficient (y t) a)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        rw [lower t (List.mem_cons_of_mem v ht) a small, sub_self]
      rw [zero] at tail
      exact sub_eq_zero.mp tail
    rw [List.flatMap_cons, List.flatMap_cons, wordCoefficient_concat_difference _ _ _ _ q
      (lower v (by simp)) tailSmall,
      ih q (fun t ht => lower t (List.mem_cons_of_mem v ht)), List.map_cons, List.sum_cons]

def leadingSignatureMatrix {V : Type*} (x y : V → List A) (d : ℕ) :
    Matrix (Fin d → A) V ℤ :=
  fun u s => ((terms (x s)).count (List.ofFn u) : ℤ) -
    ((terms (y s)).count (List.ofFn u) : ℤ)

/-- Exact intertwining between the original tensor and a family of
balanced children, at the first degree detected in that family. -/
theorem balanced_family_signature_intertwines {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Substitution A) (x y : V → List A) (children : V → List V) (d : ℕ)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (lower : ∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q) :
    tensorBlock σ d * leadingSignatureMatrix x y d =
      leadingSignatureMatrix x y d * Matrix.of (fun t s => ((children s).count t : ℤ)) := by
  ext u s
  let q := List.ofFn u
  have qLen : q.length = d := List.length_ofFn
  have inflated := congrFun (leading_signature_difference_transport σ (x s) (y s) d (lower s)) u
  have expanded := wordCoefficient_flatMap_difference x y (children s) q
    (fun t _ a h => by rw [wordCoefficient_eq, wordCoefficient_eq, lower t a (h.trans_eq qLen)])
  have removeConstant (a b : List A) :
      wordCoefficient a q - wordCoefficient b q =
        ((terms a).count q : ℤ) - ((terms b).count q : ℤ) := by
    rw [wordCoefficient_eq, wordCoefficient_eq]
    ring
  rw [← plus, ← minus, removeConstant] at expanded
  change (tensorBlock σ d *ᵥ (fun v => leadingSignatureMatrix x y d v s)) u =
    ∑ t : V, leadingSignatureMatrix x y d u t * ((children s).count t : ℤ)
  have expandSum (l : List V) :
      (l.map (fun t => wordCoefficient (x t) q - wordCoefficient (y t) q)).sum =
        ∑ t : V, leadingSignatureMatrix x y d u t * (l.count t : ℤ) := by
    classical
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, removeConstant]
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, if_true]
      exact add_comm _ _
  calc
    _ = ((terms (substituteWord σ (x s))).count q : ℤ) -
        ((terms (substituteWord σ (y s))).count q : ℤ) := inflated.symm
    _ = _ := expanded.trans (expandSum (children s))

theorem intertwining_powers {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Semiring R]
    (B : Matrix W W R) (H : Matrix W V R) (C : Matrix V V R)
    (equation : B * H = H * C) (r : ℕ) : B ^ r * H = H * C ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' B, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, equation, Matrix.mul_assoc,
      ← pow_succ' C]

private theorem mulVec_pow_injective {W : Type*} [Fintype W] [DecidableEq W]
    (B : Matrix W W ℤ) (injective : Function.Injective (fun x => B *ᵥ x)) (r : ℕ) :
    Function.Injective (fun x => B ^ r *ᵥ x) := by
  induction r with
  | zero => intro x y eq; simpa only [pow_zero, one_mulVec] using eq
  | succ r ih =>
    intro x y equal
    simp only [pow_succ', ← mulVec_mulVec] at equal
    exact ih (injective equal)

/-- Equal depth distributions at two family members force equality of
their leading signatures. This uses the actual finite child count
matrix and applies even when it is singular. -/
theorem balanced_family_equal_distribution_eq_signature {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Substitution A) (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V) (d : ℕ)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (lower : ∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q)
    (r : ℕ) (s t : V)
    (equal : ∀ v, (Matrix.of (fun u p : V => ((children p).count u : ℤ)) ^ r) v s =
      (Matrix.of (fun u p : V => ((children p).count u : ℤ)) ^ r) v t) :
    ∀ u, leadingSignatureMatrix x y d u s = leadingSignatureMatrix x y d u t := by
  let C := Matrix.of (fun u p : V => ((children p).count u : ℤ))
  let H := leadingSignatureMatrix x y d
  let B := tensorBlock σ d
  have recurrence : B ^ r * H = H * C ^ r :=
    intertwining_powers B H C (balanced_family_signature_intertwines σ x y children d plus minus lower) r
  have images : B ^ r *ᵥ (fun u => H u s) = B ^ r *ᵥ (fun u => H u t) := by
    funext u
    change (B ^ r * H) u s = (B ^ r * H) u t
    rw [recurrence]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [C, equal]
  have endo : Function.Injective (fun f => B *ᵥ f) := tensorBlock_mulVec_injective σ det d
  have result := mulVec_pow_injective B endo r images
  exact congrFun result

theorem intertwining_period_difference_powers {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Ring R]
    (B : Matrix W W R) (H : Matrix W V R) (C : Matrix V V R)
    (equation : B * H = H * C) (p k : ℕ) :
    (B ^ p - 1) ^ k * H = H * (C ^ p - 1) ^ k := by
  apply intertwining_powers
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    intertwining_powers B H C equation p]

/-- An eventual polynomial drift of period `p` in the reversal
contrast transports to a generalized periodic ordered signature. -/
theorem reversal_difference_annihilator_transports {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Substitution A)
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V) (d : ℕ)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (lower : ∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q)
    (v : V → ℤ) (delay p k : ℕ)
    (dies : let C := Matrix.of (fun s t : V => ((children t).count s : ℤ))
      C ^ delay *ᵥ ((C ^ p - 1) ^ k *ᵥ v) = 0) :
    let B := tensorBlock σ d
    let H := leadingSignatureMatrix x y d
    (B ^ p - 1) ^ k *ᵥ (H *ᵥ v) = 0 := by
  let B := tensorBlock σ d
  let H := leadingSignatureMatrix x y d
  let C := Matrix.of (fun s t : V => ((children t).count s : ℤ))
  have step : B * H = H * C :=
    balanced_family_signature_intertwines σ x y children d plus minus lower
  have prefixed : B ^ delay *ᵥ ((B ^ p - 1) ^ k *ᵥ (H *ᵥ v)) = 0 := by
    calc
      _ = B ^ delay *ᵥ (H *ᵥ ((C ^ p - 1) ^ k *ᵥ v)) := by
        congr 1
        rw [mulVec_mulVec, intertwining_period_difference_powers B H C step,
          ← mulVec_mulVec]
      _ = 0 := by
        rw [mulVec_mulVec, intertwining_powers B H C step, ← mulVec_mulVec, dies, mulVec_zero]
  apply mulVec_pow_injective B (tensorBlock_mulVec_injective σ det d) delay
  simpa only [mulVec_zero] using prefixed

/-- A repeated difference of descendant columns yields a periodic
leading order signal, even when the two columns themselves never merge. -/
theorem repeated_reversal_contrast_forces_periodic_signature {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Substitution A)
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V) (d : ℕ)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (lower : ∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q)
    (s t : V) (r p : ℕ)
    (repetition : let C := Matrix.of (fun u v : V => ((children v).count u : ℤ))
      ∀ v, (C ^ (r + p)) v s - (C ^ (r + p)) v t = (C ^ r) v s - (C ^ r) v t) :
    let H := leadingSignatureMatrix x y d
    let difference := fun u => H u s - H u t
    (tensorBlock σ d) ^ p *ᵥ difference = difference := by
  let C := Matrix.of (fun u v : V => ((children v).count u : ℤ))
  let H := leadingSignatureMatrix x y d
  let B := tensorBlock σ d
  let f := fun u => H u s - H u t
  have recurrence (m : ℕ) : B ^ m * H = H * C ^ m :=
    intertwining_powers B H C (balanced_family_signature_intertwines σ x y children d plus minus lower) m
  have image (m : ℕ) : B ^ m *ᵥ f =
      fun u => ∑ v, H u v * ((C ^ m) v s - (C ^ m) v t) := by
    funext u
    change ((B ^ m *ᵥ (fun u => H u s - H u t)) u) = _
    rw [show (fun u => H u s - H u t) = (fun u => H u s) - (fun u => H u t) from rfl,
      mulVec_sub]
    change (B ^ m * H) u s - (B ^ m * H) u t = _
    rw [recurrence, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
    simp only [mul_sub]
  have close : B ^ (r + p) *ᵥ f = B ^ r *ᵥ f := by
    rw [image, image]
    funext u
    exact sum_congr rfl (fun v _ => congrArg (H u v * ·) (repetition v))
  rw [pow_add, ← mulVec_mulVec] at close
  exact mulVec_pow_injective B (tensorBlock_mulVec_injective σ det d) r close

theorem first_detected_family_degree {V : Type*} (x y : V → List A)
    (different : ∃ s, x s ≠ y s) :
    ∃ (d : ℕ) (a : V) (q : List A), 0 < d ∧ q.length = d ∧
      (terms (x a)).count q ≠ (terms (y a)).count q ∧
      ∀ s w, w.length < d → (terms (x s)).count w = (terms (y s)).count w := by
  classical
  obtain ⟨s, diff⟩ := different
  obtain ⟨q, ne⟩ := exists_signature_difference diff
  let property (d : ℕ) := ∃ s q, q.length = d ∧ (terms (x s)).count q ≠ (terms (y s)).count q
  have existsD : ∃ d, property d := ⟨q.length, s, q, rfl, ne⟩
  let d := Nat.find existsD
  obtain ⟨a, q', len, detected⟩ := Nat.find_spec existsD
  have positive : 0 < d := by
    by_contra! h
    have empty : q' = [] := List.length_eq_zero_iff.mp (by omega)
    subst q'
    have none (w : List A) : ([] : List A) ∉ terms w := fun h => mem_terms_nonempty h rfl
    exact detected (by rw [List.count_eq_zero.mpr (none _), List.count_eq_zero.mpr (none _)])
  have lower (u : V) (w : List A) (small : w.length < d) :
      (terms (x u)).count w = (terms (y u)).count w := by
    by_contra ne
    exact Nat.find_min existsD small ⟨u, w, rfl, ne⟩
  exact ⟨d,a,q',positive,len,detected,lower⟩

/-- If the differences between each pair and its reversal have finite
range, a nontrivial balanced family forces a nonzero periodic tensor
at its first detecting degree. -/
theorem finite_reversal_contrasts_force_periodic_tensor {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Substitution A)
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (reversed : ∀ s, ∃ t, x s = y t ∧ y s = x t ∧
      (Set.range (fun r : ℕ => fun v =>
        (Matrix.of (fun u w : V => ((children w).count u : ℤ)) ^ r) v s -
        (Matrix.of (fun u w : V => ((children w).count u : ℤ)) ^ r) v t)).Finite)
    (different : ∃ s, x s ≠ y s) :
    ∃ (d p : ℕ) (f : (Fin d → A) → ℤ),
      0 < d ∧ 0 < p ∧ f ≠ 0 ∧ (tensorBlock σ d) ^ p *ᵥ f = f ∧
      (∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q) ∧
      ∃ s q, q.length = d ∧ (terms (x s)).count q ≠ (terms (y s)).count q := by
  classical
  obtain ⟨d, a, q', positive, len, detected, lower⟩ :=
    first_detected_family_degree x y different
  obtain ⟨b, xrel, yrel, finite⟩ := reversed a
  let C := Matrix.of (fun u v : V => ((children v).count u : ℤ))
  let trace (r : ℕ) (v : V) := (C ^ r) v a - (C ^ r) v b
  have finiteTrace : (Set.range trace).Finite := finite
  obtain ⟨r, t, order, same⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (fun j => Set.mem_range_self j) finiteTrace
  let p := t - r
  have period : 0 < p := by dsimp [p]; omega
  have repeated : ∀ v, trace (r + p) v = trace r v := by
    rw [show r + p = t by dsimp [p]; omega, same]
    intro v
    rfl
  let f := fun u => leadingSignatureMatrix x y d u a - leadingSignatureMatrix x y d u b
  have nonzero : f ≠ 0 := by
    intro trivial
    obtain ⟨u, place⟩ := recover_list_as_word q' (show q'.length = d from len)
    have e := congrFun trivial u
    change leadingSignatureMatrix x y d u a - leadingSignatureMatrix x y d u b = 0 at e
    unfold leadingSignatureMatrix at e
    rw [← xrel, ← yrel, place] at e
    have eqCounts : ((terms (x a)).count q' : ℤ) = (terms (y a)).count q' := by linarith
    apply detected
    exact_mod_cast eqCounts
  exact ⟨d,p,f,positive,period,nonzero,
    repeated_reversal_contrast_forces_periodic_signature σ det x y children d plus minus lower
      a b r p repeated, lower, a, q', len, detected⟩

/-- A balanced family whose reversed pairs have identical child
distributions at some depth contains only pairs of identical words
if the original incidence is nonsingular. -/
theorem balanced_family_excluded_by_reversed_distribution {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Substitution A) (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (reverse : ∀ s, ∃ t r, x s = y t ∧ y s = x t ∧
      ∀ v, (Matrix.of (fun u p : V => ((children p).count u : ℤ)) ^ r) v s =
        (Matrix.of (fun u p : V => ((children p).count u : ℤ)) ^ r) v t) :
    ∀ s, x s = y s := by
  classical
  by_contra! different
  obtain ⟨s, unequal⟩ := different
  obtain ⟨q, ne⟩ := exists_signature_difference unequal
  let property (d : ℕ) := ∃ s q, q.length = d ∧ (terms (x s)).count q ≠ (terms (y s)).count q
  have existsD : ∃ d, property d := ⟨q.length, s, q, rfl, ne⟩
  let d := Nat.find existsD
  obtain ⟨t, p, len, detected⟩ := Nat.find_spec existsD
  have low (u : V) (w : List A) (small : w.length < d) :
      (terms (x u)).count w = (terms (y u)).count w := by
    by_contra ne
    exact Nat.find_min existsD small ⟨u, w, rfl, ne⟩
  obtain ⟨t', r, xeq, yeq, equal⟩ := reverse t
  obtain ⟨u, place⟩ := recover_list_as_word p (show p.length = d from len)
  have same := balanced_family_equal_distribution_eq_signature σ det x y children d
    plus minus low r t t' equal u
  unfold leadingSignatureMatrix at same
  rw [← xeq, ← yeq, place] at same
  apply detected
  have diff : ((terms (x t)).count p : ℤ) = ((terms (y t)).count p : ℤ) := by linarith
  exact_mod_cast diff

section LiteralReduction

open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Dynamics.CoincidenceObstruction
open Foundations.Substitutions.Dynamics.TileAlignment

private theorem reduce_go_reconstruct (us vs curU curV : List A)
    (acc : List (List A × List A)) (lengths : us.length = vs.length)
    (pending : CurOk curU curV)
    (balanced : ParikhEquivalent (curU ++ us) (curV ++ vs)) :
    (reducePair.go us vs curU curV acc).flatMap Prod.fst =
      acc.reverse.flatMap Prod.fst ++ curU ++ us ∧
    (reducePair.go us vs curU curV acc).flatMap Prod.snd =
      acc.reverse.flatMap Prod.snd ++ curV ++ vs := by
  induction us generalizing vs curU curV acc with
  | nil =>
    have emptyV : vs = [] := List.length_eq_zero_iff.mp (by simpa using lengths.symm)
    subst vs
    have emptyCur : curU = [] ∧ curV = [] := by
      rcases pending with both | ⟨_,ne⟩
      · exact both
      · exact (ne (by simpa [ParikhEquivalent] using balanced)).elim
    obtain ⟨rfl,rfl⟩ := emptyCur
    simp [reducePair.go]
  | cons a us ih =>
    cases vs with
    | nil => simp at lengths
    | cons b vs =>
      have same : us.length = vs.length := by simpa using lengths
      simp only [reducePair.go]
      by_cases cut : parikh (curU ++ [a]) = parikh (curV ++ [b])
      · rw [if_pos cut]
        have rest : ParikhEquivalent us vs := by
          funext c
          have equal := congrFun balanced c
          change (curU ++ a :: us).count c = (curV ++ b :: vs).count c at equal
          rw [show curU ++ a :: us = (curU ++ [a]) ++ us by simp,
            show curV ++ b :: vs = (curV ++ [b]) ++ vs by simp] at equal
          have heads := congrFun cut c
          change (curU ++ [a]).count c = (curV ++ [b]).count c at heads
          change us.count c = vs.count c
          simp only [List.count_append] at equal heads
          rw [heads] at equal
          exact Nat.add_left_cancel equal
        have next := ih vs [] [] ((curU ++ [a], curV ++ [b]) :: acc) same
          (Or.inl ⟨rfl,rfl⟩) (by simpa using rest)
        simpa [List.reverse_cons, List.flatMap_append, List.append_assoc] using next
      · rw [if_neg cut]
        have next := ih vs (curU ++ [a]) (curV ++ [b]) acc same
          (Or.inr ⟨by simp, cut⟩) (by simpa [List.append_assoc] using balanced)
        simpa [List.append_assoc] using next

/-- A balanced input pair is reconstructed by the complete ordered
output of the earliest-cut decomposition. -/
theorem reducePair_reconstructs {u v : List A} (balanced : ParikhEquivalent u v) :
    (reducePair u v).flatMap Prod.fst = u ∧
    (reducePair u v).flatMap Prod.snd = v := by
  have lengths : u.length = v.length :=
    (List.perm_iff_count.mpr (fun a => congrFun balanced a)).length_eq
  simpa [reducePair] using
    reduce_go_reconstruct u v [] [] [] lengths (Or.inl ⟨rfl,rfl⟩) (by simpa using balanced)

/-- The actual earliest-cut offspring list of a closed finite family,
with all multiplicities intact. -/
def actualBalancedChildren (σ : Substitution A) (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (s : T) : List T :=
  (reducePair (substituteWord σ s.val.1) (substituteWord σ s.val.2)).attach.map
    (fun t => ⟨t.val, closed s.val s.property t.val t.property⟩)

theorem actualBalancedChildren_reconstruct (σ : Substitution A) (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2) (s : T) :
    (actualBalancedChildren σ T closed s).flatMap (fun t => t.val.1) = substituteWord σ s.val.1 ∧
    (actualBalancedChildren σ T closed s).flatMap (fun t => t.val.2) = substituteWord σ s.val.2 := by
  have h := reducePair_reconstructs (parikhEquivalent_flatMap σ (balanced s.val s.property))
  simpa only [actualBalancedChildren, List.flatMap_map, Function.comp_def,
    List.flatMap_def, List.map_map, List.attach_map_val, substituteWord] using h

/-- Reversal with equal descendant multiplicities excludes an actual
balanced-cut obstruction for every nonsingular incidence matrix. -/
theorem actual_balanced_family_excluded_by_reversal
    (σ : Substitution A) (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2)
    (reverse : ∀ s : T, ∃ (t : T) (r : ℕ), s.val.1 = t.val.2 ∧ s.val.2 = t.val.1 ∧
      ∀ v : T, (Matrix.of (fun u p : T => (@List.count T instBEqOfDecidableEq u (actualBalancedChildren σ T closed p) : ℤ)) ^ r) v s =
        (Matrix.of (fun u p : T => (@List.count T instBEqOfDecidableEq u (actualBalancedChildren σ T closed p) : ℤ)) ^ r) v t) :
    ∀ s ∈ T, s.1 = s.2 := by
  intro s hs
  exact balanced_family_excluded_by_reversed_distribution σ det
    (fun u : T => u.val.1) (fun u : T => u.val.2) (actualBalancedChildren σ T closed)
    (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).1.symm)
    (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).2.symm)
    reverse ⟨s,hs⟩

end LiteralReduction

end Foundations.Substitutions.Dynamics.SubstitutionMagnus

import Foundations.Substitutions.Dynamics.PisotCarrier

/-! ORIGINAL rational count lifts for the native trap specification.
Realization is supplied by the actual four source occurrences. A child
retains its indexed prefix counts. Original irreducibility forces uniqueness
at all depths, so this reduction does not assert a nonzero kernel witness. -/
namespace PisotSpec

variable {n : ℕ}

def wordCounts (w : List (Fin n)) : Fin n → ℚ := fun a => w.count a

theorem Lam_wordCounts (ell : Fin n → ℝ) (w : List (Fin n)) :
    Lam ell (wordCounts w)=(w.map ell).sum := by
  induction w with
  | nil => simp [Lam,wordCounts]
  | cons a w ih =>
    have counts : wordCounts (a::w)=wordCounts w+Pi.single a 1 := by
      funext b
      by_cases same : a=b
      · subst b
        simp [wordCounts,List.count_cons,Pi.single_apply]
      · simp [wordCounts,List.count_cons,Pi.single_apply,same,Ne.symm same]
    have singleton : Lam ell (Pi.single a 1)=ell a := by
      simp only [Lam,Pi.single_apply]
      simp [apply_ite,Finset.sum_ite_eq']
    rw [counts,Lam_add,ih,singleton]
    simp [add_comm]

theorem Lam_injective_of_irreducible (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) :
    Function.Injective (Lam ell) := by
  intro D E same
  by_contra different
  have nonzero : D-E≠0 := sub_ne_zero.mpr different
  have zero : Lam ell (D-E)=0 := by
    have negative : Lam ell (-E) = -Lam ell E := by simp [Lam]
    rw [sub_eq_add_neg,Lam_add,negative,same,add_neg_cancel]
  exact no_carrier_of_irreducible sigma.mat irreducible beta ell lengths.1 lengths.2
    (D-E) nonzero zero

def HasOriginalLift (ell : Fin n → ℝ) (o : Subst.Overlap n) : Prop :=
  ∃ D : Fin n → ℚ, Lam ell D=o.2.2

/-- The native source witness itself supplies a lift with the GLOBAL
return subtracted, not merely an element of an ambient beta-field. -/
theorem realOverlap_has_original_lift (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (o : Subst.Overlap n)
    (realized : sigma.RealOverlap beta ell o) : HasOriginalLift ell o := by
  obtain ⟨depth,root,i,j,r₁,r₂,hi,hj,h₁,h₂,sameLabel,plus,minus,offset,overlap⟩ := realized
  let w := sigma.iter depth root
  refine ⟨wordCounts (w.take j) + (-1 : ℚ) • wordCounts (w.take i) +
    (-1 : ℚ) • wordCounts (w.take r₁) + wordCounts (w.take r₂),?_⟩
  rw [Lam_add,Lam_add,Lam_add,Lam_smul,Lam_smul]
  simp only [Lam_wordCounts,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  rw [offset]
  unfold Subst.pos
  ring

/-- A supplied indexed child has the exact original count update. -/
theorem indexed_child_original_lift (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (o : Subst.Overlap n) (D : Fin n → ℚ) (lift : Lam ell D=o.2.2)
    (j k : ℕ) (_hj : j<(sigma.img o.1).length) (_hk : k<(sigma.img o.2.1).length) :
    Lam ell ((sigma.mat.map (Int.castRingHom ℚ)).mulVec D +
      wordCounts ((sigma.img o.2.1).take k) +
      (-1 : ℚ) • wordCounts ((sigma.img o.1).take j)) =
      beta*o.2.2+Subst.pos ell (sigma.img o.2.1) k-Subst.pos ell (sigma.img o.1) j := by
  rw [Lam_add,Lam_add,Lam_smul,Lam_mulVec sigma.mat beta ell lengths.2,
    lift,Lam_wordCounts,Lam_wordCounts]
  simp [Subst.pos,sub_eq_add_neg]

inductive NativeReach (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (seed : Subst.Overlap n) : Subst.Overlap n → Prop
  | root : NativeReach sigma beta ell seed seed
  | child {o c : Subst.Overlap n} : NativeReach sigma beta ell seed o →
      sigma.IsChild beta ell o c → NativeReach sigma beta ell seed c

theorem nativeReach_has_original_lift (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (seed : Subst.Overlap n) (realized : sigma.RealOverlap beta ell seed)
    {o : Subst.Overlap n} (reaches : NativeReach sigma beta ell seed o) :
    HasOriginalLift ell o := by
  induction reaches with
  | root => exact realOverlap_has_original_lift sigma beta ell seed realized
  | @child parent child reaches legal ih =>
    obtain ⟨D,lift⟩ := ih
    obtain ⟨j,k,hj,hk,equal,overlap⟩ := legal
    subst child
    exact ⟨_,indexed_child_original_lift sigma beta ell lengths parent D lift j k hj hk⟩

/-- All native histories, of any depth, have ONE original count lift per
geometric state in the one-factor hypothesis. This is derived consistency,
not the nonzero length-kernel relation still required for LCP. -/
theorem nativeReach_unique_original_lift (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (seed : Subst.Overlap n) (realized : sigma.RealOverlap beta ell seed)
    {o : Subst.Overlap n} (reaches : NativeReach sigma beta ell seed o) :
    ∃! D : Fin n → ℚ, Lam ell D=o.2.2 := by
  obtain ⟨D,lift⟩ := nativeReach_has_original_lift sigma beta ell lengths seed realized reaches
  refine ⟨D,lift,?_⟩
  intro E other
  exact Lam_injective_of_irreducible sigma irreducible beta ell lengths (other.trans lift.symm)

abbrev OriginalOverlap (n : ℕ) := Fin n × Fin n × (Fin n → ℚ)

noncomputable def originalProjection (ell : Fin n → ℝ) (v : OriginalOverlap n) : Subst.Overlap n :=
  (v.1,v.2.1,Lam ell v.2.2)

theorem originalProjection_injective (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) :
    Function.Injective (originalProjection ell) := by
  intro v w same
  apply Prod.ext
  · exact congrArg (fun o : Subst.Overlap n => o.1) same
  · apply Prod.ext
    · exact congrArg (fun o : Subst.Overlap n => o.2.1) same
    · exact Lam_injective_of_irreducible sigma irreducible beta ell lengths
        (congrArg (fun o : Subst.Overlap n => o.2.2) same)

def originalChild (sigma : Subst n) (v : OriginalOverlap n) (j k : ℕ)
    (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length) : OriginalOverlap n :=
  ((sigma.img v.1)[j],(sigma.img v.2.1)[k],
    (sigma.mat.map (Int.castRingHom ℚ)).mulVec v.2.2+
      wordCounts ((sigma.img v.2.1).take k)+
      (-1 : ℚ) • wordCounts ((sigma.img v.1).take j))

theorem originalChild_projection (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (v : OriginalOverlap n) (j k : ℕ)
    (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length) :
    originalProjection ell (originalChild sigma v j k hj hk)=
      ((sigma.img v.1)[j],(sigma.img v.2.1)[k],
        beta*(originalProjection ell v).2.2+Subst.pos ell (sigma.img v.2.1) k-
          Subst.pos ell (sigma.img v.1) j) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact indexed_child_original_lift sigma beta ell lengths (originalProjection ell v)
        v.2.2 rfl j k hj hk

/-- Changing an invisible original coordinate cannot change overlap or
coincidence when the same indexed child is taken. Any effect on the
physical graph must come through which native histories are admitted. -/
theorem originalChild_projection_eq_of_same_parent (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (v w : OriginalOverlap n) (same : originalProjection ell v = originalProjection ell w)
    (j k : ℕ)
    (hj : j < (sigma.img v.1).length) (hk : k < (sigma.img v.2.1).length)
    (hj' : j < (sigma.img w.1).length) (hk' : k < (sigma.img w.2.1).length) :
    originalProjection ell (originalChild sigma v j k hj hk) =
      originalProjection ell (originalChild sigma w j k hj' hk') := by
  let advance (o : Subst.Overlap n) : Subst.Overlap n :=
    ((sigma.img o.1).getD j o.1, (sigma.img o.2.1).getD k o.2.1,
      beta * o.2.2 + Subst.pos ell (sigma.img o.2.1) k - Subst.pos ell (sigma.img o.1) j)
  have obs (s : OriginalOverlap n)
      (hsj : j < (sigma.img s.1).length) (hsk : k < (sigma.img s.2.1).length) :
      originalProjection ell (originalChild sigma s j k hsj hsk) =
        advance (originalProjection ell s) := by
    rw [originalChild_projection sigma beta ell lengths s j k hsj hsk]
    unfold advance originalProjection
    rw [List.getD_eq_getElem _ _ hsj, List.getD_eq_getElem _ _ hsk]
  exact (obs v hj hk).trans ((congrArg advance same).trans (obs w hj' hk').symm)

theorem NativeReach.mem_closed {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    {seed o : Subst.Overlap n} (reaches : NativeReach sigma beta ell seed o)
    (T : Finset (Subst.Overlap n)) (root : seed∈T)
    (closed : ∀ a∈T, ∀ b, sigma.IsChild beta ell a b → b∈T) : o∈T := by
  induction reaches with
  | root => exact root
  | child _ legal ih => exact closed _ ih _ legal

/-- Direct finite original-coordinate reduction of an ACTUAL native trap.
All indexed children remain quantified; equal targets do not license
discarding occurrences. No Gamma-cover realization theorem is needed. -/
theorem native_trap_has_finite_original_lift (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (seed : Subst.Overlap n) (root : seed∈T)
    (realized : sigma.RealOverlap beta ell seed)
    (legal : ∀ o∈T, Subst.IsOverlap ell o ∧ ¬Subst.coincident o)
    (closed : ∀ o∈T, ∀ c, sigma.IsChild beta ell o c → c∈T) :
    ∃ V : Set (OriginalOverlap n), V.Finite ∧ V.Nonempty ∧
      (∃ v∈V, originalProjection ell v=seed) ∧
      (∀ v∈V, originalProjection ell v∈T) ∧
      (∀ v∈V, NativeReach sigma beta ell seed (originalProjection ell v)) ∧
      (∀ v∈V, Subst.IsOverlap ell (originalProjection ell v) ∧
        ¬Subst.coincident (originalProjection ell v)) ∧
      (∀ v∈V, ∀ (j k : ℕ) (hj : j<(sigma.img v.1).length)
          (hk : k<(sigma.img v.2.1).length),
        Subst.IsOverlap ell (originalProjection ell (originalChild sigma v j k hj hk)) →
          originalChild sigma v j k hj hk∈V) := by
  classical
  let R : Set (Subst.Overlap n) := {o | NativeReach sigma beta ell seed o}
  let V : Set (OriginalOverlap n) := (originalProjection ell) ⁻¹' R
  have subset : R ⊆ (T : Set (Subst.Overlap n)) := fun o ho => ho.mem_closed T root closed
  have finite : V.Finite := (T.finite_toSet.subset subset).preimage
    (originalProjection_injective sigma irreducible beta ell lengths).injOn
  obtain ⟨D,lift⟩ := realOverlap_has_original_lift sigma beta ell seed realized
  let v₀ : OriginalOverlap n := (seed.1,seed.2.1,D)
  have projection : originalProjection ell v₀=seed := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact lift
  have member : v₀∈V := by
    change NativeReach sigma beta ell seed (originalProjection ell v₀)
    rw [projection]
    exact NativeReach.root
  refine ⟨V,finite,⟨v₀,member⟩,⟨v₀,member,projection⟩,?_,?_,?_,?_⟩
  · intro v hv
    exact subset hv
  · intro v hv
    exact hv
  · intro v hv
    exact legal _ (subset hv)
  · intro v hv j k hj hk overlap
    change NativeReach sigma beta ell seed (originalProjection ell (originalChild sigma v j k hj hk))
    apply NativeReach.child hv
    refine ⟨j,k,hj,hk,?_,overlap⟩
    exact originalChild_projection sigma beta ell lengths v j k hj hk

end PisotSpec

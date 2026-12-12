import Foundations.Substitutions.ComponentActions.PointedHistory

/-! Unique half-open ownership in a finite positive-length source word.
No disjointness of different Rauzy tiles is assumed. -/
namespace Foundations.WordSubstitution.FiniteWordOwner

variable {A : Type*}

def mass (length : A → ℝ) (w : List A) : ℝ := (w.map length).sum
def prefixMass (length : A → ℝ) (w : List A) (i : ℕ) : ℝ := mass length (w.take i)

theorem prefixMass_mono (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (w : List A) {i j : ℕ} (ordered : i ≤ j) : prefixMass length w i ≤ prefixMass length w j := by
  induction j,ordered using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    by_cases inside : j < w.length
    · have step : prefixMass length w (j+1)=prefixMass length w j+length w[j] := by
        unfold prefixMass mass
        rw [List.take_succ_eq_append_getElem inside,List.map_append,List.sum_append]
        simp
      rw [step]
      linarith [positive w[j]]
    · have step : prefixMass length w (j+1)=prefixMass length w j := by
        simp only [prefixMass,List.take_of_length_le (by omega : w.length ≤ j),
          List.take_of_length_le (by omega : w.length ≤ j+1)]
      rw [step]
      exact ih

theorem owner_index_unique (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (w : List A) (x : ℝ) (i j : ℕ)
    (left : prefixMass length w i ≤ x ∧ x < prefixMass length w (i+1))
    (right : prefixMass length w j ≤ x ∧ x < prefixMass length w (j+1)) : i=j := by
  rcases lt_trichotomy i j with before | same | after
  · have gap := prefixMass_mono length positive w (show i+1 ≤ j by omega)
    linarith [left.2,right.1]
  · exact same
  · have gap := prefixMass_mono length positive w (show j+1 ≤ i by omega)
    linarith [right.2,left.1]

/-- Two actual decompositions of one word cannot both own the same
physical point unless their complete marked data agree. -/
theorem decomposition_owner_unique (length : A → ℝ) (positive : ∀ a, 0<length a)
    (w pre post pre' post' : List A) (a a' : A)
    (first : w=pre++a::post) (second : w=pre'++a'::post') (x : ℝ)
    (left : mass length pre ≤ x ∧ x < mass length pre+length a)
    (right : mass length pre' ≤ x ∧ x < mass length pre'+length a') :
    pre=pre' ∧ a=a' ∧ post=post' := by
  have leftBefore : prefixMass length w pre.length=mass length pre := by simp [prefixMass,first]
  have leftAfter : prefixMass length w (pre.length+1)=mass length pre+length a := by
    simp [prefixMass,mass,first,List.take_append,List.take_of_length_le (by simp : (pre.map length).length ≤ pre.length+1)]
  have rightBefore : prefixMass length w pre'.length=mass length pre' := by simp [prefixMass,second]
  have rightAfter : prefixMass length w (pre'.length+1)=mass length pre'+length a' := by
    simp [prefixMass,mass,second,List.take_append,List.take_of_length_le (by simp : (pre'.map length).length ≤ pre'.length+1)]
  have count := owner_index_unique length positive w x pre.length pre'.length
    (by simpa only [leftBefore,leftAfter] using left)
    (by simpa only [rightBefore,rightAfter] using right)
  have prefixes : pre=pre' := by
    calc
      pre=w.take pre.length := by simp [first]
      _=w.take pre'.length := by rw [count]
      _=pre' := by simp [second]
  have tails : a::post=a'::post' := by
    apply List.append_cancel_left (as := pre')
    simpa only [prefixes] using first.symm.trans second
  exact ⟨prefixes,List.cons.inj tails⟩

end Foundations.WordSubstitution.FiniteWordOwner

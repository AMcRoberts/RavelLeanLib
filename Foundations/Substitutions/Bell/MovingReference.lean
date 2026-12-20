import Foundations.Substitutions.Bell.MotionVote

/-! A path in a moving lattice chart. Global translations act on
numerators, hence their chart image generally varies with the step. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

variable {V I W : Type*} [AddCommGroup V]

def relativePath (o : I) (u : I → V) : I → V := fun t => u t - u o

theorem relative_shift (o : I) (u : I → V) (a : V) :
    relativePath o (fun t => u t + a) = relativePath o u := by
  funext t
  simp [relativePath]

theorem relative_complete (o : I) (u v : I → V) :
    relativePath o u = relativePath o v ↔ ∃ a, ∀ t, v t = u t + a := by
  constructor
  · intro h
    refine ⟨v o - u o, fun t => ?_⟩
    have e := congrFun h t
    change u t - u o = v t - v o at e
    rw [show v t = u t - u o + v o from (sub_eq_iff_eq_add.mp e.symm)]
    abel
  · rintro ⟨a,h⟩
    rw [show v = fun t => u t + a from funext h,relative_shift]

theorem invariant_factors (o : I) (read : (I → V) → W) :
    (∀ u a, read (fun t => u t + a) = read u) ↔
    ∀ u, read u = read (relativePath o u) := by
  constructor
  · intro h u
    unfold relativePath
    simp only [sub_eq_add_neg]
    exact (h u (-(u o))).symm
  · intro h u a
    rw [h (fun t => u t + a),relative_shift,← h u]

/-- U_t = origin + P_start * local_t, P_t = P_start * B_t.
After removing the moving reference, even a noncommuting product
cancels in the correct order. -/
theorem cancel_history (P : V ≃+ V) (B : I → V ≃+ V) (a : V)
    (v : I → V) (o : I) (h : v o = 0) (t : I) :
    (B t).symm (P.symm (relativePath o (fun j => a + P (v j)) t)) =
    (B t).symm (v t) := by
  simp [relativePath,h]

theorem moving_reference (P : I → V ≃+ V) (u : I → V) (o t : I) :
    (P t).symm (relativePath o u t) =
      (P t).symm (u t) - (P t).symm (u o) := by
  simp [relativePath]

end
end Foundations.Substitutions.Bell.FaceRace

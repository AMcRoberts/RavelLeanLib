import Foundations.Substitutions.Dynamics.TrapCharge
import Foundations.Substitutions.Dynamics.BoundaryConnectivity

/-!
# Seam slots of a trap and strong coincidence

A *left seam* is an overlap `(x, y, 0)`: the two tiles share their left cut.

* `seam_child`: its first-subtile child is the seam `(f x, f y, 0)`, `f = firstL`.
* `seam_orbit`: a trap holding `(x, y, 0)` holds `(fᵏ x, fᵏ y, 0)` for all `k`, and
  `fᵏ x ≠ fᵏ y` — so a trapped seam needs two first-letter orbits that never merge
  (closed form of the seam slots: their survival is bounded by the merge time of `f`).
* `strongCoincidence_excludes_seam`: if `σᵐ(c)` and `σᵐ(d)` hold the same letter after
  prefixes with the same Parikh vector (prefix strong coincidence for `(c, d)`), the seam
  `(c, d, 0)` lies in no trap.
* `pos_eq_iff_count_eq` (invertible Pisot): equal positions ⇔ equal Parikh prefixes. So for an
  irreducible substitution, "the seam `(c, d, 0)` reaches a coincidence" is exactly prefix
  strong coincidence for `(c, d)` (Arnoux–Ito), a positional statement with no alias room.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem firstL_eq_getElem (hne : ∀ a, σ.img a ≠ []) (a : Fin n) :
    σ.firstL a = (σ.img a)[0]'(List.length_pos_iff.2 (hne a)) := by
  obtain ⟨B, hB⟩ := σ.img_eq_first hne a
  simp [hB]

/-- The first-subtile child of a left seam is a left seam. -/
theorem seam_child (hne : ∀ a, σ.img a ≠ []) {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a)
    (x y : Fin n) : σ.IsChild β ℓ (x, y, 0) (σ.firstL x, σ.firstL y, 0) := by
  refine ⟨0, 0, List.length_pos_iff.2 (hne x), List.length_pos_iff.2 (hne y), ?_, ?_⟩
  · simp [firstL_eq_getElem σ hne, pos_zero]
  · exact ⟨hpos _, by simpa using hpos (σ.firstL y)⟩

/-- **Seam orbit.** A trap holding the seam `(x, y, 0)` holds `(fᵏ x, fᵏ y, 0)` for every `k`,
and the two first-letter orbits never meet. -/
theorem seam_orbit (hne : ∀ a, σ.img a ≠ []) {β : ℝ} {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnc : ∀ o ∈ T, ¬ coincident o) {x y : Fin n} (h : (x, y, (0 : ℝ)) ∈ T) (k : ℕ) :
    (σ.firstL^[k] x, σ.firstL^[k] y, (0 : ℝ)) ∈ T ∧ σ.firstL^[k] x ≠ σ.firstL^[k] y := by
  have hmem : ∀ k, (σ.firstL^[k] x, σ.firstL^[k] y, (0 : ℝ)) ∈ T := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT _ ih _ (σ.seam_child hne hpos _ _)
  refine ⟨hmem k, fun he => hnc _ (hmem k) ⟨he, rfl⟩⟩

/-- **Prefix strong coincidence excludes the seam.** If `σᵐ(c)[i] = σᵐ(d)[k]` after prefixes with
equal letter counts, the seam `(c, d, 0)` lies in no child-closed non-coincident set. -/
theorem strongCoincidence_excludes_seam {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnc : ∀ o ∈ T, ¬ coincident o) {c d : Fin n} (hcd : (c, d, (0 : ℝ)) ∈ T)
    (m i k : ℕ) (hi : i < (σ.iter m c).length) (hk : k < (σ.iter m d).length)
    (hlet : (σ.iter m c)[i] = (σ.iter m d)[k])
    (hcnt : ∀ a, ((σ.iter m c).take i).count a = ((σ.iter m d).take k).count a) : False := by
  have hp : pos ℓ (σ.iter m d) k = pos ℓ (σ.iter m c) i := by
    rw [pos_eq_count, pos_eq_count]
    exact Finset.sum_congr rfl fun a _ => by rw [hcnt a]
  have hoff : β ^ m * (0 : ℝ) + pos ℓ (σ.iter m d) k - pos ℓ (σ.iter m c) i = 0 := by
    rw [hp]; ring
  have hov : IsOverlap ℓ ((σ.iter m c)[i], (σ.iter m d)[k],
      β ^ m * (0 : ℝ) + pos ℓ (σ.iter m d) k - pos ℓ (σ.iter m c) i) := by
    rw [hoff]
    exact ⟨hℓ.1 _, by simpa using hℓ.1 ((σ.iter m d)[k])⟩
  obtain ⟨hmem, _⟩ := σ.descendant hℓ hβ T hT (fun _ => 0) 0 (by intros; simp)
    (c, d, 0) hcd m i k hi hk hov
  exact hnc _ hmem ⟨hlet, hoff⟩

/-- **Irreducible: position = Parikh prefix.** -/
theorem pos_eq_iff_count_eq (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (w w' : List (Fin n))
    (i k : ℕ) :
    pos ℓ w i = pos ℓ w' k ↔ ∀ a, (w.take i).count a = (w'.take k).count a := by
  constructor
  · intro h
    have h0 := σ.lam_injective_of_invertiblePisot hσ hP hℓ
      (fun a => ((w.take i).count a : ℤ) - ((w'.take k).count a : ℤ)) (by
        rw [pos_eq_count, pos_eq_count] at h
        have : ∑ a, ℓ a * ((((w.take i).count a : ℤ) - ((w'.take k).count a : ℤ) : ℤ) : ℝ)
            = ∑ a, ℓ a * ((w.take i).count a : ℝ) - ∑ a, ℓ a * ((w'.take k).count a : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [this, h, sub_self])
    intro a
    have := congrFun h0 a
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · intro h
    rw [pos_eq_count, pos_eq_count]
    exact Finset.sum_congr rfl fun a _ => by rw [h a]

end Subst

end PisotSpec

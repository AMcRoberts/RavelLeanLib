import Mathlib.Logic.Relation
import Foundations.Substitutions.Dynamics.TrapCharge

/-!
# Eventual source folds preserve coincidence reachability

The graph theorem includes lifting EVERY quotient edge, not a choice of one
favoured child. A quotient coincidence may initially identify distinct source
letters; it is sufficient that these letters synchronize after finitely many
source iterations. Unary vertices with the same branching root and delay have
exactly this property.
-/

namespace PisotSpec.EventualFoldCoincidence

variable {X Y : Type*}

theorem reach_lifts (R : X → X → Prop) (S : Y → Y → Prop) (π : X → Y)
    (lift : ∀ x y, S (π x) y → ∃ z, R x z ∧ π z = y)
    {x : X} {y : Y} (path : Relation.ReflTransGen S (π x) y) :
    ∃ z, Relation.ReflTransGen R x z ∧ π z = y := by
  induction path with
  | refl => exact ⟨x, .refl, rfl⟩
  | @tail y z path edge ih =>
    obtain ⟨w, hw, equal⟩ := ih
    obtain ⟨v, hv, hvz⟩ := lift w z (equal ▸ edge)
    exact ⟨v, hw.tail hv, hvz⟩

/-- An eventual fold preserves the existence of a coincidence path, hence its
absence as well. No assumption about unit determinants occurs. -/
theorem reaches_coincidence_iff
    (R : X → X → Prop) (S : Y → Y → Prop) (π : X → Y)
    (coinX : X → Prop) (coinY : Y → Prop)
    (project : ∀ x z, R x z → S (π x) (π z))
    (lift : ∀ x y, S (π x) y → ∃ z, R x z ∧ π z = y)
    (coin_project : ∀ x, coinX x → coinY (π x))
    (eventual : ∀ x, coinY (π x) → ∃ z, Relation.ReflTransGen R x z ∧ coinX z)
    (x : X) :
    (∃ z, Relation.ReflTransGen R x z ∧ coinX z) ↔
      ∃ y, Relation.ReflTransGen S (π x) y ∧ coinY y := by
  constructor
  · rintro ⟨z, path, hc⟩
    refine ⟨π z, ?_, coin_project z hc⟩
    clear hc
    induction path with
    | refl => exact .refl
    | tail path edge ih => exact ih.tail (project _ _ edge)
  · rintro ⟨y, path, hc⟩
    obtain ⟨z, hz, hzy⟩ := reach_lifts R S π lift path
    obtain ⟨w, hw, hcw⟩ := eventual z (hzy ▸ hc)
    exact ⟨w, hz.trans hw, hcw⟩

end PisotSpec.EventualFoldCoincidence

namespace PisotSpec.Subst

variable {n : ℕ} (σ : Subst n)

/-- A chain of unary images, retaining its exact generation delay. -/
inductive UnaryPath : ℕ → Fin n → Fin n → Prop
  | root (a : Fin n) : UnaryPath 0 a a
  | step {h : ℕ} {a b c : Fin n} (image : σ.img a = [b])
      (tail : UnaryPath h b c) : UnaryPath (h + 1) a c

theorem unaryPath_iter {h : ℕ} {a b : Fin n} (path : σ.UnaryPath h a b) :
    σ.iter h a = [b] := by
  induction path with
  | root a => rfl
  | @step h a b c image tail ih =>
    rw [show h + 1 = 1 + h by omega, σ.iter_add]
    simpa [iter, image] using ih

/-- The synchronizing fibre has a literal child path, not just equal lengths
or equality in an arithmetic quotient. Both occurrence indices are zero at
each unary step. -/
theorem unary_pair_reaches_coincidence {β : ℝ} {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {h : ℕ} {a b root : Fin n}
    (left : σ.UnaryPath h a root) (right : σ.UnaryPath h b root) :
    Relation.ReflTransGen (σ.IsChild β ℓ) (a,b,0) (root,root,0) := by
  induction left generalizing b with
  | root a =>
    cases right
    exact .refl
  | @step h a next root image tail ih =>
    cases right with
    | @step _ _ nextB _ imageB tailB =>
      have child : σ.IsChild β ℓ (a,b,0) (next,nextB,0) := by
        refine ⟨0,0,by simp [image],by simp [imageB],?_,?_⟩
        · simp [image,imageB,pos]
        · exact ⟨positive next, neg_neg_of_pos (positive nextB)⟩
      exact (ih tailB).head child

/-- Distinct labels with the same future word cannot survive as an aligned
pair in a fully child-closed NC set. This is the synchronizing-fibre fact used
when folding unary vertices with the same root and delay. -/
theorem eventually_equal_pair_not_in_trap
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n))
    (closed : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (nc : ∀ o ∈ T, ¬ coincident o)
    (a b : Fin n) (h : ℕ) (same : σ.iter h a = σ.iter h b) :
    (a,b,0) ∉ T := by
  intro hab
  have positive : 0 < len ℓ (σ.iter h a) := by
    rw [σ.len_iter hℓ]
    exact mul_pos (pow_pos hβ h) (hℓ.1 a)
  have nonempty : σ.iter h a ≠ [] := by
    intro empty
    simp [empty, len] at positive
  have ha : 0 < (σ.iter h a).length := by
    cases he : σ.iter h a with
    | nil => exact False.elim (nonempty he)
    | cons c rest => simp
  have hb : 0 < (σ.iter h b).length := by rwa [← same]
  have head : (σ.iter h a)[0] = (σ.iter h b)[0] := by simp [same]
  have overlap : IsOverlap ℓ ((σ.iter h a)[0], (σ.iter h b)[0],
      β^h * (0 : ℝ) + pos ℓ (σ.iter h b) 0 - pos ℓ (σ.iter h a) 0) := by
    simp only [pos_zero, mul_zero, add_zero, sub_zero, IsOverlap]
    exact ⟨hℓ.1 _, neg_neg_of_pos (hℓ.1 _)⟩
  have member := (σ.descendant hℓ hβ T closed (fun _ => 0) 1
    (by intros; simp) (a,b,0) hab h 0 0 ha hb overlap).1
  apply nc _ member
  exact ⟨head, by simp [pos_zero]⟩

/-- Every fibre of the unary root-and-delay fold synchronizes. Therefore no
closed NC set can project one of these aligned fibre pairs to a coincidence. -/
theorem unary_fibre_not_in_trap
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n))
    (closed : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (nc : ∀ o ∈ T, ¬ coincident o)
    (a b root : Fin n) (h : ℕ)
    (left : σ.UnaryPath h a root) (right : σ.UnaryPath h b root) :
    (a,b,0) ∉ T :=
  σ.eventually_equal_pair_not_in_trap hℓ hβ T closed nc a b h
    ((σ.unaryPath_iter left).trans (σ.unaryPath_iter right).symm)

end PisotSpec.Subst

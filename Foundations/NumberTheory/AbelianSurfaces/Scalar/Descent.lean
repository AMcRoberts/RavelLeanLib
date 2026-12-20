/- Ravel Project, various models
Scalar-two Taylor return, the coefficient triangles and (5).
See docs/AbelianSurfaces.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Primary

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar

section Layers
/-- Descent along small extensions. A basis of the homogeneous scalar
factor indexes the copies in L j. E combines all adjacent faces. Only
exactness in the middle is needed for P. For the adjacent targets
only injectivity on the new layer is needed. -/
theorem descend {V W : Type} [AddZeroClass V] [AddCommGroup W]
    {P H : ℕ → Type} [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (H j)]
    (L : ℕ → Type)
    (E : ∀ j, P j →+ H j) (edge : V →+ W)
    (down : ∀ j, P (j+1) →+ P j) (restrict : ∀ j, H (j+1) →+ H j)
    (layer : ∀ j, (L j → V) →+ P (j+1))
    (adjacent : ∀ j, (L j → W) →+ H (j+1))
    (base : ∀ p : P 0, p = 0)
    (n : ℕ)
    (exactP : ∀ j < n, ∀ p, down j p = 0 → ∃ x, layer j x = p)
    (injH : ∀ j < n, Function.Injective (adjacent j))
    (naturality : ∀ j < n, ∀ p, E j (down j p) = restrict j (E (j+1) p))
    (graded : ∀ j < n, ∀ x, E (j+1) (layer j x) = adjacent j (fun i => edge (x i)))
    (p : P n) (nz : p ≠ 0) (closed : E n p = 0) :
    ∃ v : V, v ≠ 0 ∧ edge v = 0 := by
  induction n with
  | zero => exact (nz (base p)).elim
  | succ n ih =>
    by_cases van : down n p = 0
    · obtain ⟨x,hx⟩ := exactP n (Nat.lt_succ_self _) p van
      have zero : (fun i => edge (x i)) = 0 := by
        apply injH n (Nat.lt_succ_self _)
        rw [← graded n (Nat.lt_succ_self _),hx,closed,map_zero]
      have some_index : ∃ i, x i ≠ 0 := by
        by_contra! h
        have z : x = 0 := funext h
        rw [z,map_zero] at hx
        exact nz hx.symm
      obtain ⟨i,hi⟩ := some_index
      exact ⟨x i,hi,congrFun zero i⟩
    · refine ih (fun j hj => exactP j (Nat.lt_succ_of_lt hj))
        (fun j hj => injH j (Nat.lt_succ_of_lt hj))
        (fun j hj => naturality j (Nat.lt_succ_of_lt hj))
        (fun j hj => graded j (Nat.lt_succ_of_lt hj)) (down n p) van ?_
      rw [naturality n (Nat.lt_succ_self _),closed,map_zero]

/-- For each adjacent face the closed detector factors as an actual
boundary followed by two injective maps and a nonzero scalar. -/
theorem detect {K V W A B : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup A] [AddCommGroup B] [Module K B]
    (d : V →+ W) (t : W →+ A) (i : A →+ B)
    (ht : Function.Injective t) (hi : Function.Injective i)
    {z : K} (hz : z ≠ 0) (v : V)
    (vanish : z • i (t (d v)) = 0) : d v = 0 := by
  apply ht
  apply hi
  rw [map_zero,map_zero]
  exact (smul_eq_zero.mp vanish).resolve_left hz

/-- A proper lift of a residue primary lies in the same primary.
Only exactness and equivariance are used. -/
theorem proper_eigenvector {B U V W : Type*} [CommRing B]
    [AddCommGroup U] [Module B U] [AddCommGroup V] [Module B V]
    [AddCommGroup W] (I : Ideal B)
    (inc : U →ₗ[B] V) (inject : Function.Injective inc)
    (d : V →+ W) (exactRow : ∀ v, d v = 0 → ∃ u, inc u = v)
    (v : V) (nv : v ≠ 0) (closed : d v = 0)
    (primary : ∃ N : ℕ, ∀ b ∈ I^N, b • v = 0) :
    ∃ u : U, u ≠ 0 ∧ (∀ b ∈ I, b • u = 0) ∧ ∃ b : B, inc u = b • v := by
  obtain ⟨u,hu⟩ := exactRow v closed
  have n : u ≠ 0 := fun eq => nv (by rw [← hu,eq,map_zero])
  obtain ⟨N,hN⟩ := primary
  have kernel : ∀ b ∈ I^N, b • u = 0 := by
    intro b hb
    apply inject
    rw [map_smul,hu,hN b hb,map_zero]
  obtain ⟨w,nw,⟨b,eq⟩,kill⟩ := last_nonzero I u n ⟨N,kernel⟩
  exact ⟨w,nw,kill,b,by rw [eq,map_smul,hu]⟩
end Layers
end Foundations.NumberTheory.AbelianSurfaces.Scalar

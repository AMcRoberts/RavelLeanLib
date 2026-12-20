/- Ravel Project, various models
References in docs/AbelianSurfaces.md. Scalar weight two has Sen roots
−3 and −2. Subtracting −3 makes the semisimple horizontal test an
idempotent. The coefficient algebra itself may have nilpotents. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiveDirections
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section

variable {B V U L : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup U] [Module B U]

/-- Successive projection on the literal horizontal kernels keeps the
quotient value and the annihilating ideal power. -/
theorem horizontal_lift (I : Ideal B) (N : ℕ) (q : V →ₗ[B] U)
    (D : L → Module.End B V)
    (commute : ∀ i j x, D i (D j x) = D j (D i x))
    (idem : ∀ i x, (∀ a ∈ I^N, a • x = 0) → D i (D i x) = D i x)
    (intertwine : ∀ i x, q (D i x) = 0)
    (v : V) (primary : ∀ a ∈ I^N, a • v = 0) (s : Finset L) :
    ∃ y : V, q y = q v ∧ (∀ a ∈ I^N, a • y = 0) ∧ ∀ i ∈ s, D i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v,rfl,primary,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨y,eq,h,ker⟩ := ih
    refine ⟨y-D i y,by rw [map_sub,intertwine,sub_zero,eq],?_,?_⟩
    · intro a m
      rw [smul_sub,← map_smul,h a m,map_zero,sub_zero]
    · intro j hj
      rw [map_sub]
      rcases Finset.mem_insert.mp hj with rfl|m
      · rw [idem _ _ h,sub_self]
      · rw [commute j i,ker j m,map_zero,sub_zero]

theorem lift_visible [IsArtinianRing B] [Fintype L]
    (I : Ideal B) (q : V →ₗ[B] U) (onto : Function.Surjective q)
    (D : L → Module.End B V)
    (commute : ∀ i j x, D i (D j x) = D j (D i x))
    (idem : ∀ i x, (∃ N : ℕ, ∀ a ∈ I^N, a • x = 0) → D i (D i x) = D i x)
    (intertwine : ∀ i x, q (D i x) = 0)
    (u : U) (primary : ∃ N : ℕ, ∀ a ∈ I^N, a • u = 0) :
    ∃ v : V, q v = u ∧ (∃ N : ℕ, ∀ a ∈ I^N, a • v = 0) ∧ ∀ i, D i v = 0 := by
  obtain ⟨N,h⟩ := primary
  obtain ⟨e,k,_,mem,kill⟩ := primary_projector I N
  obtain ⟨x,hx⟩ := onto u
  have fix := h _ mem
  rw [sub_smul,one_smul,sub_eq_zero] at fix
  have prim : ∀ a ∈ I^k, a • (e • x) = 0 := by
    intro a m
    rw [← mul_smul,mul_comm,kill a m,zero_smul]
  obtain ⟨v,eq,hv,l⟩ := horizontal_lift I k q D commute
    (fun i y hy => idem i y ⟨k,hy⟩) intertwine _ prim Finset.univ
  rw [map_smul,hx,fix] at eq
  exact ⟨v,eq,⟨k,hv⟩,fun i => l i (Finset.mem_univ _)⟩

/-- A comparison with a singleton at the shifted weight would supply
a nonzero primitive period row. These are the explicit local conclusions
used from the filtered comparison, not an assumption excluding matches. -/
def ShiftedRow (K : Type) [Field K] : Prop :=
  ∃ (a b c d x y z eigenvalue : K) (r : Fin 5 → K),
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a*b = c*d ∧
    Function.Injective (![a^2,b^2,c^2,d^2] : Fin 4 → K) ∧
    x*y*z*(x*z-y^2) ≠ 0 ∧ r ≠ 0 ∧
    (∀ i, r i * roots a b c d i = eigenvalue * r i) ∧ r ⬝ᵥ graph x y z = 0

theorem no_shifted_row (K : Type) [Field K] : ¬ ShiftedRow K := by
  rintro ⟨a,b,c,d,x,y,z,l,r,ha,hb,hc,hd,hp,distinct,good,nz,e,van⟩
  have cyc := graph_cyclic (roots_injective ha hb hc hd hp distinct) good
  exact nz (eigenrow_zero cyc r l e van)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar

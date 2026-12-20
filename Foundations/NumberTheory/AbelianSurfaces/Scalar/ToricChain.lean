/- Ravel Project, various models
Chaining conjugate rank-one carriers.

Let `D` be a subspace of matrices closed under multiplication, and let `O` be a set of
vectors whose symplectic carriers `x (J x)ᵀ` lie in `D`. For example, `O` can be the
Galois orbit of a toric monodromy vector, read on any normal open subgroup. Since
`(x (J y)ᵀ)(z (J z)ᵀ) = ((J y)·z) x (J z)ᵀ`, the carriers chain along pairs with
nonzero pairing. If the pairing graph on `O` is connected and `O` spans, then `D` is
the full matrix algebra. Vectors in different components pair to zero. Nothing here
depends on the coefficient prime or on the surface. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierSpan
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]

theorem vml (x x' y : n → K) : vecMulVec (x + x') y = vecMulVec x y + vecMulVec x' y := by
  ext; simp [vecMulVec_apply, add_mul]
theorem vmr (x y y' : n → K) : vecMulVec x (y + y') = vecMulVec x y + vecMulVec x y' := by
  ext; simp [vecMulVec_apply, mul_add]
theorem vsl (c : K) (x y : n → K) : vecMulVec (c • x) y = c • vecMulVec x y := by
  ext; simp [vecMulVec_apply, mul_assoc]
theorem vsr (c : K) (x y : n → K) : vecMulVec x (c • y) = c • vecMulVec x y := by
  ext; simp [vecMulVec_apply]; ring

/-- Adjacency in the pairing graph on `O`. -/
def Linked (J : Matrix n n K) (O : Set (n → K)) (a b : n → K) : Prop :=
  a ∈ O ∧ b ∈ O ∧ (J *ᵥ a) ⬝ᵥ b ≠ 0

/-- **Chaining.** Carriers propagate along paths of the pairing graph. -/
theorem chain_mem (D : Submodule K (Matrix n n K))
    (mul : ∀ X Y, X ∈ D → Y ∈ D → X * Y ∈ D) (J : Matrix n n K) (O : Set (n → K))
    (carrier : ∀ x ∈ O, vecMulVec x (J *ᵥ x) ∈ D) {x z : n → K} (hx : x ∈ O)
    (path : Relation.ReflTransGen (Linked J O) x z) : vecMulVec x (J *ᵥ z) ∈ D := by
  induction path with
  | refl => exact carrier x hx
  | @tail y z _ hyz ih =>
    obtain ⟨-, hz, c⟩ := hyz
    have prod := mul _ _ ih (carrier z hz)
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul] at prod
    have := D.smul_mem ((J *ᵥ y) ⬝ᵥ z)⁻¹ prod
    rwa [smul_smul, inv_mul_cancel₀ c, one_smul] at this

/-- **Connected carriers fill the algebra.** If every two vectors of a spanning set `O`
are joined in the pairing graph and `J` is invertible, then `D = ⊤`. -/
theorem connected_full (D : Submodule K (Matrix n n K))
    (mul : ∀ X Y, X ∈ D → Y ∈ D → X * Y ∈ D) (J : Matrix n n K) (hJ : IsUnit J.det)
    (O : Set (n → K)) (carrier : ∀ x ∈ O, vecMulVec x (J *ᵥ x) ∈ D)
    (conn : ∀ x ∈ O, ∀ z ∈ O, Relation.ReflTransGen (Linked J O) x z)
    (span : Submodule.span K O = ⊤) : D = ⊤ := by
  have pair (x z : n → K) (hx : x ∈ O) (hz : z ∈ O) : vecMulVec x (J *ᵥ z) ∈ D :=
    chain_mem D mul J O carrier hx (conn x hx z hz)
  have right (x : n → K) (hx : x ∈ O) (y : n → K) : vecMulVec x (J *ᵥ y) ∈ D := by
    have hy : y ∈ Submodule.span K O := by rw [span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => exact pair x y hx hy
    | zero => convert D.zero_mem using 1; ext; simp [vecMulVec_apply]
    | add a c _ _ ha hc =>
      rw [mulVec_add, vmr]; exact D.add_mem ha hc
    | smul r a _ ha =>
      rw [mulVec_smul, vsr]; exact D.smul_mem r ha
  have all (x y : n → K) : vecMulVec x y ∈ D := by
    have hy : y = J *ᵥ (J⁻¹ *ᵥ y) := by
      rw [mulVec_mulVec, mul_nonsing_inv J hJ, one_mulVec]
    rw [hy]
    have hx : x ∈ Submodule.span K O := by rw [span]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact right x hx _
    | zero => convert D.zero_mem using 1; ext; simp [vecMulVec_apply]
    | add a c _ _ ha hc => rw [vml]; exact D.add_mem ha hc
    | smul r a _ ha => rw [vsl]; exact D.smul_mem r ha
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], single_eq_single_vecMulVec_single]
  exact D.smul_mem _ (all _ _)

/-- **Components are orthogonal.** Vectors of `O` in different components of the pairing
graph pair to zero. -/
theorem components_orthogonal (J : Matrix n n K) (O : Set (n → K)) {x y : n → K}
    (hx : x ∈ O) (hy : y ∈ O) (apart : ¬ Relation.ReflTransGen (Linked J O) x y) :
    (J *ᵥ x) ⬝ᵥ y = 0 := by
  by_contra h
  exact apart (Relation.ReflTransGen.single ⟨hx, hy, h⟩)

/-- On a Galois span the chaining applies directly: the span of a multiplicative family is
closed under multiplication. -/
theorem orbit_carriers_full {G : Type} [Monoid G] (ρ : G →* Matrix n n K)
    (J : Matrix n n K) (hJ : IsUnit J.det) (O : Set (n → K))
    (carrier : ∀ x ∈ O, vecMulVec x (J *ᵥ x) ∈ Submodule.span K (Set.range ρ))
    (conn : ∀ x ∈ O, ∀ z ∈ O, Relation.ReflTransGen (Linked J O) x z)
    (span : Submodule.span K O = ⊤) : Submodule.span K (Set.range ρ) = ⊤ :=
  connected_full _ (fun _ _ hX hY => span_mul_mem ρ hX hY) J hJ O carrier conn span

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

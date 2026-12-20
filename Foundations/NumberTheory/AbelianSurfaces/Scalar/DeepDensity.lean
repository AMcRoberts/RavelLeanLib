/- Ravel Project, various models
The positive-exponent branch, for every surface and every coefficient prime.

`rank_lifted_LCP` identifies `r = 0` with `uniformFrames`: on each finite-index
subgroup the span of the Galois image is the full matrix algebra. Its failure is
split here by the Jacobson density theorem, with no reduction type, no curve and
no residual witness. On a finite-index subgroup either the 16-word frame exists,
or the subgroup stabilizes a proper nonzero subspace over `ℚ_p`, or a nonscalar
matrix commutes with its whole image. The second and third alternatives are the
Galois-side objects that a geometric argument must exclude: an invariant lattice
chain, or Galois endomorphisms that are not scalars. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierSpan
import Mathlib.RingTheory.SimpleModule.Basic

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section

/-- **Density.** A subalgebra of endomorphisms of a finite-dimensional space that acts
simply and whose commutant is scalar is the full endomorphism algebra. -/
theorem eq_top_of_density {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Subalgebra K (Module.End K V)) [FiniteDimensional K V] [IsSimpleModule S V]
    (scalar : ∀ φ : Module.End K V, (∀ s : S, φ * s = s * φ) → ∃ c : K, φ = algebraMap K _ c) :
    S = ⊤ := by
  classical
  rw [eq_top_iff]
  intro T _
  have comm (φ : Module.End S V) (v : V) : T (φ v) = φ (T v) := by
    let ψ : Module.End K V :=
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun c v => by
          have := φ.map_smul (algebraMap K S c) v
          simp }
    obtain ⟨c, hc⟩ := scalar ψ fun s => LinearMap.ext fun v => (φ.map_smul s v)
    have hv (x : V) : φ x = c • x := by
      have := LinearMap.congr_fun hc x
      simpa [ψ, Module.algebraMap_end_apply] using this
    rw [hv, hv, T.map_smul]
  let f : Module.End (Module.End S V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun φ v => comm φ v }
  let b := Module.finBasis K V
  obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image b)
  have : T = (r : Module.End K V) :=
    b.ext fun i => hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [this]; exact r.2

variable {K n G : Type} [Field K] [Fintype n] [DecidableEq n] [Nonempty n] [Monoid G]

/-- The span of a multiplicative family as a subalgebra. -/
def spanAlgebra (ρ : G →* Matrix n n K) : Subalgebra K (Matrix n n K) :=
  (Submodule.span K (Set.range ρ)).toSubalgebra
    (Submodule.subset_span ⟨1, map_one ρ⟩) (fun _ _ hx hy => span_mul_mem ρ hx hy)

/-- **Trichotomy.** A multiplicative family of matrices spans the full matrix algebra,
or stabilizes a proper nonzero subspace, or commutes with a nonscalar matrix. -/
theorem span_trichotomy (ρ : G →* Matrix n n K) :
    Submodule.span K (Set.range ρ) = ⊤ ∨
    (∃ W : Submodule K (n → K), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g, ∀ w ∈ W, ρ g *ᵥ w ∈ W) ∨
    (∃ X : Matrix n n K, (∀ g, X * ρ g = ρ g * X) ∧ ∀ c : K, X ≠ Matrix.scalar n c) := by
  classical
  let e := (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K))
  let S := (spanAlgebra ρ).map e.toAlgHom
  have mem (g : G) : e (ρ g) ∈ S := ⟨ρ g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
  by_cases simple : IsSimpleModule S (n → K)
  · by_cases sc : ∀ φ : Module.End K (n → K), (∀ s : S, φ * s = s * φ) →
        ∃ c : K, φ = algebraMap K _ c
    · left
      have top := eq_top_of_density S sc
      rw [eq_top_iff]
      intro X _
      have hX : e X ∈ S := by rw [top]; trivial
      obtain ⟨Y, hY, hYX⟩ := hX
      have : Y = X := e.injective hYX
      exact this ▸ hY
    · right; right
      push Not at sc
      obtain ⟨φ, hφ, hns⟩ := sc
      refine ⟨e.symm φ, fun g => ?_, fun c h => hns c ?_⟩
      · apply e.injective
        rw [map_mul, map_mul, e.apply_symm_apply]
        exact hφ ⟨e (ρ g), mem g⟩
      · have hs : Matrix.scalar n c = algebraMap K (Matrix n n K) c := by
          rw [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal]; rfl
        rw [← e.apply_symm_apply φ, h, hs, e.commutes]
  · right; left
    have nt : Nontrivial (Submodule S (n → K)) := (Submodule.nontrivial_iff S).mpr inferInstance
    obtain ⟨W, hb, ht⟩ : ∃ W : Submodule S (n → K), W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra h
      push Not at h
      haveI : IsSimpleOrder (Submodule S (n → K)) :=
        { eq_bot_or_eq_top := fun W => (em (W = ⊥)).elim Or.inl fun hb => Or.inr (h W hb) }
      exact simple ⟨⟩
    let W' : Submodule K (n → K) :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun c x hx => by
          have := W.smul_mem (algebraMap K S c) hx
          simpa [Subalgebra.smul_def, Subalgebra.coe_algebraMap,
            Module.algebraMap_end_apply] using this }
    refine ⟨W', fun h => hb ?_, fun h => ht ?_, fun g w hw => ?_⟩
    · rw [eq_bot_iff]; intro x hx
      have : x ∈ W' := hx
      rw [h] at this; exact this
    · rw [eq_top_iff]; intro x _
      have : x ∈ W' := by rw [h]; trivial
      exact this
    · change w ∈ W at hw
      change ρ g *ᵥ w ∈ W
      have := W.smul_mem ⟨e (ρ g), mem g⟩ hw
      simpa [Subalgebra.smul_def, e, Matrix.toLin'_apply] using this

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

/-- **The positive branch, split.** For every finite-index subgroup of the absolute
Galois group the 16-word frame of `uniformFrames` exists, or the subgroup stabilizes a
proper nonzero `ℚ_p`-subspace of the Tate module, or a nonscalar matrix commutes with
its image. No reduction type, residual image or particular prime is used. -/
theorem frame_trichotomy (H : Subgroup Galois) :
    (∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0) ∨
    (∃ W : Submodule ℚ_[p] (Index → ℚ_[p]), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ g : H, ∀ w ∈ W, restrictAction A b H g *ᵥ w ∈ W) ∨
    (∃ X : Matrix Index Index ℚ_[p], (∀ g : H, X * restrictAction A b H g =
      restrictAction A b H g * X) ∧ ∀ c : ℚ_[p], X ≠ Matrix.scalar Index c) := by
  rcases span_trichotomy (restrictAction A b H) with s | w | c
  · left
    have sel := select_words (restrictAction A b H) s
    rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
    exact sel
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr c)

/-- Hence `r > 0` (failure of `uniformFrames`) produces, on one finite-index subgroup,
an invariant proper subspace or a nonscalar Galois commutant. -/
theorem positive_branch (h : ¬ uniformFrames A b) :
    ∃ H : Subgroup Galois, H.FiniteIndex ∧
      ((∃ W : Submodule ℚ_[p] (Index → ℚ_[p]), W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∀ g : H, ∀ w ∈ W, restrictAction A b H g *ᵥ w ∈ W) ∨
      (∃ X : Matrix Index Index ℚ_[p], (∀ g : H, X * restrictAction A b H g =
        restrictAction A b H g * X) ∧ ∀ c : ℚ_[p], X ≠ Matrix.scalar Index c)) := by
  unfold uniformFrames at h
  push Not at h
  obtain ⟨H, fin, none⟩ := h
  refine ⟨H, fin, ?_⟩
  rcases frame_trichotomy A b H with ⟨a, ha⟩ | rest
  · exact absurd ha (by simpa using none a)
  · exact rest

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

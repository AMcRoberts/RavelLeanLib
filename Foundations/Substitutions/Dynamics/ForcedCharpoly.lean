import Mathlib

/-! # Characteristic polynomials along invariant submodules

`charpoly_eq_restrict_mul_mapQ`: for an endomorphism `f` of a finite-dimensional vector space and an `f`-invariant
submodule `W`, `charpoly f = charpoly (f|_W) * charpoly (f on V ⧸ W)`. This is the algebraic core of the forced congruence
(REDUCTION_THEOREM.md, Lemma 5): the transfer of the coincidence cover preserves `F_p^Y ⊗ (G-submodule)`, so its
characteristic polynomial mod p is the product over the graded pieces. -/

namespace Foundations.Substitutions.Dynamics.ForcedCharpoly

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem charpoly_eq_restrict_mul_mapQ (f : Module.End K V) (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) :
    f.charpoly = (f.restrict hW).charpoly * (W.mapQ W f (fun w hw => hW w hw)).charpoly := by
  classical
  obtain ⟨W', hc⟩ := Submodule.exists_isCompl W
  let e : (W × W') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W W' hc
  let b₁ := Module.finBasis K W
  let b₂ := Module.finBasis K W'
  let b : Basis (Fin (finrank K W) ⊕ Fin (finrank K W')) K V := (b₁.prod b₂).map e
  -- the compressed map on the complement
  let g : Module.End K W' := (W'.projectionOnto W hc.symm) ∘ₗ f ∘ₗ W'.subtype
  let A12 : Matrix (Fin (finrank K W)) (Fin (finrank K W')) K :=
    Matrix.of fun i j => b₁.repr (W.projectionOnto W' hc (f (b₂ j))) i
  have hblock : LinearMap.toMatrix b b f =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict hW)) A12 0 (LinearMap.toMatrix b₂ b₂ g) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      simp [b, e, Basis.map_apply, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
      rw [Submodule.projectionOnto_apply_of_mem_left hc (hW _ (b₁ j).2)]
      rfl
    · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply]
      simp [b, e, A12, Basis.map_apply, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply]
      simp [b, e, Basis.map_apply, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
      have h0 : (W'.projectionOnto W hc.symm) (f (b₁ j)) = 0 :=
        (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).2 (hW _ (b₁ j).2)
      rw [h0, map_zero, Finsupp.zero_apply]
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
      simp [b, e, g, Basis.map_apply, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  rw [← LinearMap.charpoly_toMatrix f b, hblock, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  congr 1
  -- g is the quotient map transported by quotientEquivOfIsCompl
  let q : (V ⧸ W) ≃ₗ[K] W' := Submodule.quotientEquivOfIsCompl W W' hc
  have hg : g = q.conj (W.mapQ W f (fun w hw => hW w hw)) := by
    apply LinearMap.ext
    intro y
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, g,
      Submodule.subtype_apply]
    have hy : q.symm y = Submodule.Quotient.mk (y : V) := by
      apply q.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (Submodule.quotientEquivOfIsCompl_apply_mk_right hc y).symm
    rw [hy, Submodule.mapQ_apply, Submodule.quotientEquivOfIsCompl_apply_mk]
  rw [hg, LinearEquiv.charpoly_conj]

/-- **Coarse forced congruence (charpoly form).** If `A` on `V` and `B` on `U` are related by an injection `ι : U → V` and a
surjection `Φ : V → U` with `Φ ∘ ι = 0`, `A ∘ ι = ι ∘ B` and `Φ ∘ A = B ∘ Φ`, then `charpoly B ^ 2 ∣ charpoly A`. In the
coincidence cover over a field of characteristic `p ∣ cr`, `ι` is the inclusion of fibre-constant functions and `Φ` the
fibre sum; their composite is multiplication by `cr = 0`. -/
theorem charpoly_sq_dvd {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (A : Module.End K V) (B : Module.End K U) (ι : U →ₗ[K] V) (Φ : V →ₗ[K] U)
    (hι : Function.Injective ι) (hΦ : Function.Surjective Φ) (hΦι : Φ ∘ₗ ι = 0)
    (hA : A ∘ₗ ι = ι ∘ₗ B) (hB : Φ ∘ₗ A = B ∘ₗ Φ) : B.charpoly ^ 2 ∣ A.charpoly := by
  classical
  -- W₂ = ker Φ is A-invariant
  have h2 : ∀ v ∈ LinearMap.ker Φ, A v ∈ LinearMap.ker Φ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := congrArg (fun F => F v) hB
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hv, map_zero]
  rw [charpoly_eq_restrict_mul_mapQ A (LinearMap.ker Φ) h2]
  -- quotient piece ≅ B
  have hq : ((LinearMap.ker Φ).mapQ (LinearMap.ker Φ) A (fun w hw => h2 w hw)).charpoly = B.charpoly := by
    let e : (V ⧸ LinearMap.ker Φ) ≃ₗ[K] U := Φ.quotKerEquivOfSurjective hΦ
    have : e.conj ((LinearMap.ker Φ).mapQ (LinearMap.ker Φ) A (fun w hw => h2 w hw)) = B := by
      apply LinearMap.ext
      intro u
      obtain ⟨v, rfl⟩ := hΦ u
      simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      have hs : e.symm (Φ v) = Submodule.Quotient.mk v := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [hs, Submodule.mapQ_apply]
      change Φ (A v) = B (Φ v)
      exact congrArg (fun F => F v) hB
    rw [← this, LinearEquiv.charpoly_conj]
  -- inside ker Φ, the image of ι is invariant and ≅ B
  let A₂ := A.restrict h2
  let W₁ : Submodule K (LinearMap.ker Φ) := (LinearMap.range ι).comap (LinearMap.ker Φ).subtype
  have h1 : ∀ w ∈ W₁, A₂ w ∈ W₁ := by
    intro w hw
    simp only [W₁, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range] at hw ⊢
    obtain ⟨u, hu⟩ := hw
    refine ⟨B u, ?_⟩
    have := congrArg (fun F => F u) hA
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [← this, hu]
    rfl
  rw [charpoly_eq_restrict_mul_mapQ A₂ W₁ h1]
  have hr : (A₂.restrict h1).charpoly = B.charpoly := by
    -- U ≃ W₁ via u ↦ ι u
    have hmemK : ∀ u, ι u ∈ LinearMap.ker Φ := fun u => by
      rw [LinearMap.mem_ker]; exact congrArg (fun F => F u) hΦι
    let j : U →ₗ[K] LinearMap.ker Φ := LinearMap.codRestrict _ ι hmemK
    have hmem1 : ∀ u, j u ∈ W₁ := fun u => by
      simp only [W₁, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
      exact ⟨u, rfl⟩
    let j₁ : U →ₗ[K] W₁ := LinearMap.codRestrict _ j hmem1
    have hj₁ : Function.Bijective j₁ := by
      constructor
      · intro u u' h
        apply hι
        have := congrArg (fun w : W₁ => ((w : LinearMap.ker Φ) : V)) h
        simpa [j₁, j] using this
      · intro w
        obtain ⟨u, hu⟩ := (Submodule.mem_comap.1 w.2 : ((w : LinearMap.ker Φ) : V) ∈ LinearMap.range ι)
        refine ⟨u, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        simpa [j₁, j] using hu
    let e : U ≃ₗ[K] W₁ := LinearEquiv.ofBijective j₁ hj₁
    have : e.conj B = A₂.restrict h1 := by
      apply LinearMap.ext
      intro w
      obtain ⟨u, rfl⟩ := e.surjective w
      simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply]
      apply Subtype.ext; apply Subtype.ext
      have := congrArg (fun F => F u) hA
      simp only [LinearMap.coe_comp, Function.comp_apply] at this
      simp [e, j₁, j, A₂, LinearMap.restrict_apply, this]
    rw [← this, LinearEquiv.charpoly_conj]
  rw [hr, hq]
  exact Dvd.intro (W₁.mapQ W₁ A₂ (fun w hw => h1 w hw)).charpoly (by ring)

end Foundations.Substitutions.Dynamics.ForcedCharpoly

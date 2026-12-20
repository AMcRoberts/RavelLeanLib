/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
From the Weyl calculation in two degrees to the integral comparison. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorCone
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorTrace
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorCells

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open Matrix
variable {K : Type} [Field K] [CharP K 3] [DecidableEq K]

section Residue
variable {M : Type} [AddCommGroup M] [Module K M]

def invariantSpace (ρ : Weyl →* Module.End K M) : Submodule K M where
  carrier := {x | ∀ w, ρ w x = x}
  zero_mem' w := map_zero _
  add_mem' := by intro x y hx hy w; rw [map_add,hx w,hy w]
  smul_mem' := by intro c x hx w; rw [map_smul,hx w]

def orbitTrace (ρ : Weyl →* Module.End K M) : M →ₗ[K] invariantSpace ρ :=
  (∑ w, ρ w).codRestrict _ (by
    intro x u
    simp only [LinearMap.sum_apply,map_sum,← Module.End.mul_apply,← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft u) (fun w => ρ w x))

omit [CharP K 3] [DecidableEq K] in
theorem orbit_index (ρ : Weyl →* Module.End K M) (y : invariantSpace ρ) :
    orbitTrace ρ y.val = (8 : K) • y := by
  apply Subtype.ext
  change (∑ w, ρ w) y.val = (8 : K) • y.val
  have hy : ∀ w, ρ w y.val = y.val := y.property
  simp only [LinearMap.sum_apply,hy,Finset.sum_const,Finset.card_univ,eight]
  rw [← Nat.cast_smul_eq_nsmul K]
  norm_num

/-- A finite primary is its orbit span. There is no assumption on
eigenspace dimensions or injectivity of the chamber projection. -/
def invariantChamber (ρ : Weyl →* Module.End K M) (C : Submodule K M)
    (z : Slot → Kˣ) (hz : Function.Injective z) (T : Bool → Module.End K M) (k : ℕ)
    (block : orbit ρ C = ⊤)
    (jet : ∀ w, ∀ x ∈ C, ∀ i, ∃ m ≤ 3^k,
      ((T i - value z w i • 1)^m : Module.End K M) (ρ w x) = 0) :
    invariantSpace ρ ≃ₗ[K] C :=
  chamberEquiv ρ C (invariantSpace ρ).subtype (orbitTrace ρ) z hz T k
    (orbit_index ρ) (fun x => LinearMap.sum_apply Finset.univ (fun w => ρ w) x) (by simp [block]) jet

/-- Cohomology coordinates are required only on cycles. Identification
of the comparison map is checked on representatives. -/
structure OrbitData (K : Type) [Field K] [DecidableEq K] (M : Type)
    [AddCommGroup M] [Module K M] where
  action : Weyl →* Module.End K M
  C : Submodule K M
  roots : Slot → Kˣ
  simple : Function.Injective roots
  T : Bool → Module.End K M
  k : ℕ
  block : orbit action C = ⊤
  jet : ∀ w, ∀ x ∈ C, ∀ i, ∃ m ≤ 3^k,
    ((T i - value roots w i • 1)^m : Module.End K M) (action w x) = 0

def OrbitData.equiv (O : OrbitData K M) : invariantSpace O.action ≃ₗ[K] O.C :=
  invariantChamber O.action O.C O.roots O.simple O.T O.k O.block O.jet

theorem OrbitData.eval (O : OrbitData K M) (x : invariantSpace O.action) :
    (O.equiv x).val = projection O.roots O.T O.k others x.val := rfl
end Residue

variable {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L]
    [Fintype U] [Fintype V] [Fintype W]
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

omit [Fintype L] [Fintype W] in
/-- In degree zero the target needs a class readout with boundary kernel.
In degree one it is the source that needs that kernel. The complementary
readouts only need surjectivity and vanishing on boundaries respectively. -/
theorem compares_of_chambers
    (a : Matrix V U K) (b : Matrix W V K) (c : Matrix J I K)
    (d : Matrix L J K) (f : Matrix V I K) (g : Matrix W J K)
    (sq : b*f = g*c) (P : OrbitData K M) (Q : OrbitData K N)
    (s₀ : (I → K) →ₗ[K] invariantSpace P.action) (t₀ : (V → K) →ₗ[K] P.C)
    (s₁ : (J → K) →ₗ[K] invariantSpace Q.action) (t₁ : (W → K) →ₗ[K] Q.C)
    (reps : ∀ z, ∃ t, c *ᵥ t = 0 ∧ s₀ t = z)
    (boundary₀ : ∀ y, b *ᵥ y = 0 → t₀ y = 0 → ∃ u, a *ᵥ u = y)
    (boundary₁ : ∀ x, d *ᵥ x = 0 → s₁ x = 0 → ∃ t, c *ᵥ t = x)
    (zero : ∀ y, t₁ (b *ᵥ y) = 0)
    (eval₀ : ∀ t, c *ᵥ t = 0 → (t₀ (f *ᵥ t)).val =
      projection P.roots P.T P.k others (s₀ t).val)
    (eval₁ : ∀ x, d *ᵥ x = 0 → (t₁ (g *ᵥ x)).val =
      projection Q.roots Q.T Q.k others (s₁ x).val) :
    compares a b c d f g := by
  constructor
  · intro y hy
    obtain ⟨t,ht,rep⟩ := reps (P.equiv.symm (t₀ y))
    have e : t₀ (f *ᵥ t) = P.equiv (s₀ t) := Subtype.ext (eval₀ t ht)
    obtain ⟨u,hu⟩ := boundary₀ (y - f *ᵥ t)
      (by rw [mulVec_sub,hy,mulVec_mulVec,sq,← mulVec_mulVec,ht,mulVec_zero,sub_zero])
      (by rw [map_sub,e,rep,LinearEquiv.apply_symm_apply,sub_self])
    exact ⟨t,u,ht,by rw [hu,sub_add_cancel]⟩
  · intro x hx y hy
    apply boundary₁ x hx
    apply Q.equiv.injective
    have e : t₁ (g *ᵥ x) = Q.equiv (s₁ x) := Subtype.ext (eval₁ x hx)
    rw [← e,hy,zero,map_zero]

/-- The two residual chamber calculations give the comparison on
arbitrary coefficient changes. The last two equations specify the
actual restriction followed by the ordered projector on cycles. -/
theorem integral_taylor_comparison
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {R : Type} [CommRing R] (φ : R →+* K) (onto : Function.Surjective φ)
    (units : ∀ r, φ r ≠ 0 → IsUnit r)
    (a : Matrix V U R) (b : Matrix W V R) (c : Matrix J I R)
    (d : Matrix L J R) (f : Matrix V I R) (g : Matrix W J R)
    (ab : b*a = 0) (cd : d*c = 0) (sq : b*f = g*c)
    (P : OrbitData K M) (Q : OrbitData K N)
    (s₀ : (I → K) →ₗ[K] invariantSpace P.action) (t₀ : (V → K) →ₗ[K] P.C)
    (s₁ : (J → K) →ₗ[K] invariantSpace Q.action) (t₁ : (W → K) →ₗ[K] Q.C)
    (reps : ∀ z, ∃ t, c.map φ *ᵥ t = 0 ∧ s₀ t = z)
    (boundary₀ : ∀ y, b.map φ *ᵥ y = 0 → t₀ y = 0 → ∃ u, a.map φ *ᵥ u = y)
    (boundary₁ : ∀ x, d.map φ *ᵥ x = 0 → s₁ x = 0 → ∃ t, c.map φ *ᵥ t = x)
    (zero : ∀ y, t₁ (b.map φ *ᵥ y) = 0)
    (eval₀ : ∀ t, c.map φ *ᵥ t = 0 → (t₀ (f.map φ *ᵥ t)).val =
      projection P.roots P.T P.k others (s₀ t).val)
    (eval₁ : ∀ x, d.map φ *ᵥ x = 0 → (t₁ (g.map φ *ᵥ x)).val =
      projection Q.roots Q.T Q.k others (s₁ x).val)
    {S : Type} [CommRing S] (ψ : R →+* S) :
    compares (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) (f.map ψ) (g.map ψ) := by
  apply integral_comparison a b c d f g φ onto units ab cd sq _ ψ
  exact compares_of_chambers _ _ _ _ _ _ (by rw [← Matrix.map_mul,← Matrix.map_mul,sq])
    P Q s₀ t₀ s₁ t₁ reps boundary₀ boundary₁ zero eval₀ eval₁

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor

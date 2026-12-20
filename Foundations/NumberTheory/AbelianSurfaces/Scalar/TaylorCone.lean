/- Ravel Project, various models
Modularity of abelian surfaces over Q, prop:native-taylor-augmentation.
Passage from residual cohomology to arbitrary integral coefficient change,
on two consecutive degrees of the comparison cone. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExactLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open Matrix

variable {R I J L U V W : Type} [CommRing R]
    [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]

def cone (a : Matrix V U R) (f : Matrix V I R) (c : Matrix J I R) :
    Matrix (V ⊕ J) (U ⊕ I) R := fromBlocks a f 0 (-c)

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
theorem cone_map (a : Matrix V U R) (f : Matrix V I R) (c : Matrix J I R)
    {S : Type} [CommRing S] (φ : R →+* S) :
    (cone a f c).map φ = cone (a.map φ) (f.map φ) (c.map φ) := by
  unfold cone
  rw [fromBlocks_map]
  congr 1 <;> ext i j <;> simp

variable (a : Matrix V U R) (b : Matrix W V R) (c : Matrix J I R)
    (d : Matrix L J R) (f : Matrix V I R) (g : Matrix W J R)

omit [Fintype I] [Fintype L] [Fintype U] [Fintype W] in
theorem cone_chain (ab : b*a = 0) (cd : d*c = 0) (sq : b*f = g*c) :
    cone b g d * cone a f c = 0 := by
  simp [cone,fromBlocks_multiply,ab,cd,sq]

/-- Onto cohomology in the first degree and injective in the next.
The second statement reads that an element sent to a boundary was
already a boundary. -/
def compares : Prop :=
  (∀ y, b *ᵥ y = 0 → ∃ t u, c *ᵥ t = 0 ∧ a *ᵥ u + f *ᵥ t = y) ∧
  (∀ x, d *ᵥ x = 0 → ∀ y, g *ᵥ x = b *ᵥ y → ∃ t, c *ᵥ t = x)

omit [Fintype J] [Fintype V] in
theorem cone_components (z : U ⊕ I → R) :
    (cone a f c *ᵥ z) ∘ Sum.inl = a *ᵥ (z ∘ Sum.inl) + f *ᵥ (z ∘ Sum.inr) ∧
    (cone a f c *ᵥ z) ∘ Sum.inr = -(c *ᵥ (z ∘ Sum.inr)) := by
  rw [cone,fromBlocks_mulVec,zero_mulVec,zero_add,neg_mulVec]
  exact ⟨rfl,rfl⟩

omit [Fintype J] [Fintype V] in
theorem cone_eq (z : U ⊕ I → R) (v : V ⊕ J → R) :
    cone a f c *ᵥ z = v ↔
      a *ᵥ (z ∘ Sum.inl) + f *ᵥ (z ∘ Sum.inr) = v ∘ Sum.inl ∧
      -(c *ᵥ (z ∘ Sum.inr)) = v ∘ Sum.inr := by
  rw [← (cone_components a c f z).1,← (cone_components a c f z).2]
  constructor
  · intro h; rw [h]; exact ⟨rfl,rfl⟩
  · rintro ⟨l,r⟩
    funext i
    cases i with
    | inl j => exact congrFun l j
    | inr j => exact congrFun r j

omit [Fintype L] [Fintype W] in
theorem cone_exact (sq : b*f = g*c) (h : compares a b c d f g) :
    ∀ z, cone b g d *ᵥ z = 0 → ∃ v, cone a f c *ᵥ v = z := by
  intro z hz
  let y := z ∘ Sum.inl
  let x := z ∘ Sum.inr
  obtain ⟨top,bot⟩ := (cone_eq b d g z 0).mp hz
  change b *ᵥ y + g *ᵥ x = 0 at top
  change -(d *ᵥ x) = 0 at bot
  obtain ⟨s,hs⟩ := h.2 x (neg_eq_zero.mp bot) (-y)
    (by rw [mulVec_neg]; exact eq_neg_of_add_eq_zero_right top)
  have cy : b *ᵥ (y + f *ᵥ s) = 0 := by
    rw [mulVec_add,mulVec_mulVec,sq,← mulVec_mulVec,hs,top]
  obtain ⟨t,u,ht,hu⟩ := h.1 _ cy
  refine ⟨Sum.elim u (t-s),(cone_eq a c f _ _).mpr ?_⟩
  change a *ᵥ u + f *ᵥ (t-s) = y ∧ -(c *ᵥ (t-s)) = x
  rw [mulVec_sub,mulVec_sub,← add_sub_assoc,hu,add_sub_cancel_right,ht,hs]
  simp

omit [Fintype L] [Fintype W] in
theorem of_cone_exact (h : ∀ z, cone b g d *ᵥ z = 0 → ∃ v, cone a f c *ᵥ v = z) :
    compares a b c d f g := by
  constructor
  · intro y hy
    obtain ⟨v,hv⟩ := h (Sum.elim y 0) (by
      apply (cone_eq b d g _ _).mpr
      change b *ᵥ y + g *ᵥ 0 = 0 ∧ -(d *ᵥ 0) = 0
      simp [hy])
    obtain ⟨l,r⟩ := (cone_eq a c f _ _).mp hv
    exact ⟨v ∘ Sum.inr,v ∘ Sum.inl,neg_eq_zero.mp r,l⟩
  · intro x hx y hy
    obtain ⟨v,hv⟩ := h (Sum.elim y (-x)) (by
      apply (cone_eq b d g _ _).mpr
      change b *ᵥ y + g *ᵥ (-x) = 0 ∧ -(d *ᵥ (-x)) = 0
      simp [mulVec_neg,hx,hy])
    exact ⟨v ∘ Sum.inr,neg_injective ((cone_eq a c f _ _).mp hv).2⟩

theorem integral_comparison [DecidableEq I] [DecidableEq J] [DecidableEq L]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {K : Type} [Field K] (φ : R →+* K) (onto : Function.Surjective φ)
    (units : ∀ r, φ r ≠ 0 → IsUnit r)
    (ab : b*a = 0) (cd : d*c = 0) (sq : b*f = g*c)
    (h : compares (a.map φ) (b.map φ) (c.map φ) (d.map φ) (f.map φ) (g.map φ))
    {S : Type} [CommRing S] (ψ : R →+* S) :
    compares (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) (f.map ψ) (g.map ψ) := by
  have er := cone_exact _ _ _ _ _ _ (by rw [← Matrix.map_mul,← Matrix.map_mul,sq]) h
  rw [← cone_map,← cone_map] at er
  have es := exact_after_change φ onto units _ _ (cone_chain a b c d f g ab cd sq) er ψ
  rw [cone_map,cone_map] at es
  exact of_cone_exact _ _ _ _ _ _ es
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor

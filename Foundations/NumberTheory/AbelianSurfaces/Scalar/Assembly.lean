/- Ravel Project, various models
See docs/AbelianSurfaces.md. The scalar-two return for finite-column
models, prior to arithmetic descent to the ground field. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Resolution
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Return

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
noncomputable section
open Matrix

variable {R K T J W L V Q : Type} [CommRing R] [Field K]
  [Fintype T] [Fintype J] [DecidableEq J] [Fintype W] [Fintype V] [Fintype L]

/-- A choice of free coordinates on a pulled-back jet. E is the first
compact arrow with all singleton targets combined. No comparison to E
at an arithmetic point is needed. -/
structure Diagram (C : W × W → T → R) (A : L × V → T × J → R)
    (q : Q → T × J → R) {F : Type} [CommRing F] (φ : R →+* F)
    {P H : Type} [AddCommGroup P] [AddCommGroup H] (face : P →+ (L → H)) where
  tests : T → Module.End F (V → F)
  singletons : T → Module.End F (W → F)
  gen : J → V → F
  resolution : Resolution (V → F) (W → F)
  linear : (V → F) →ₗ[F] (W → F)
  leading : ∀ x, resolution.first x = linear x
  inter : ∀ i x, linear (tests i x) = singletons i (linear x)
  entries : ∀ i w k, singletons i w k = ∑ a, φ (C (k,a) i) * w a
  weight : L → Module.End F (V → F)
  horizontal : ∀ i j l k, weight l (tests i (gen j)) k = φ (A (l,k) (i,j))
  out : (V → F) →ₗ[F] (Q → F)
  outEntry : ∀ i j b, out (tests i (gen j)) b = φ (q b (i,j))
  up : L → resolution.X →+ resolution.X
  closedUp : ∀ l x, resolution.d x = 0 → resolution.d (up l x) = 0
  topUp : ∀ l x, resolution.d x = 0 →
    resolution.top (up l x) = weight l (resolution.top x)
  finite : resolution.X →+ P
  includeQ : P →+ (Q → F)
  readout : L → resolution.X →+ H
  square : ∀ x, resolution.d x = 0 → includeQ (finite x) = out (resolution.top x)
  edge : ∀ l x, resolution.d x = 0 → face (finite x) l = readout l (up l x)
  kills : ∀ l m, readout l (resolution.prev m) = 0

section Specialization
variable {F P H : Type} [CommRing F] [AddCommGroup P] [AddCommGroup H]
  {C : W × W → T → R} {A : L × V → T × J → R} {q : Q → T × J → R}
  {φ : R →+* F} {face : P →+ (L → H)}

omit [DecidableEq J] [Fintype V] [Fintype L] in
theorem Diagram.specialize (D : Diagram C A q φ face)
    (y : T × J → F) (b : Q)
    (zero : ∀ d j, ∑ i, φ (C d i) * y (i,j) = 0)
    (hz : ∀ h, readRow φ (A h) y = 0) (hit : readRow φ (q b) y ≠ 0) :
    ∃ p, p ≠ 0 ∧ face p = 0 := by
  let v : V → F := ∑ j, ∑ i, y (i,j) • D.tests i (D.gen j)
  have ker : D.resolution.first v = 0 := by
    rw [D.leading]
    refine compact_kernel (fun d i => φ (C d i)) D.tests D.singletons D.gen
      D.linear D.inter ?_ y zero
    intro a vanish w
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D.entries,Finset.mul_sum,Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    simp_rw [← mul_assoc,← Finset.sum_mul,mul_comm (a _) (φ _)]
    rw [vanish,zero_mul]
  have read (Z : Type) (f : (V → F) →ₗ[F] (Z → F)) (r : Z → T × J → R)
      (compat : ∀ i j k, f (D.tests i (D.gen j)) k = φ (r k (i,j))) (k : Z) :
      f v k = readRow φ (r k) y := by
    simp only [v,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      compat,readRow,dotProduct,Fintype.sum_prod_type,Function.comp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hor (l : L) : D.weight l v = 0 := by
    funext k
    exact (read V (D.weight l) (fun z => A (l,z)) (fun i j => D.horizontal i j l) k).trans
      (hz (l,k))
  have nz : D.out v ≠ 0 := by
    intro bad
    apply hit
    rw [← read Q D.out q D.outEntry b,bad]
    rfl
  exact D.resolution.finite_image (fun l => (D.weight l).toAddMonoidHom) D.up
    D.closedUp D.topUp D.finite D.out.toAddMonoidHom D.includeQ face D.readout
    D.square D.edge D.kills v ker hor nz
end Specialization

/-- The tower is only required to supply coefficient exactness,
not surjectivity of the reduction maps. The conclusion is an actual
nonzero simultaneous eigenvector in U. -/
theorem scalar_return [IsDomain R] [IsNoetherianRing R]
    (C : W × W → T → R) (A : L × V → T × J → R) (q : Q → T × J → R)
    (dense : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ ArithmeticPoint φ C A q)
    (I : Ideal R) (proper : I ≠ ⊤)
    {P H : ℕ → Type} [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (H j)]
    (E : ∀ j, P j →+ (L → H j))
    (diagrams : ∀ j : ℕ, Diagram C A q (Ideal.Quotient.mk (I^(j+1))) (E (j+1)))
    {B U M N : Type} [CommRing B] [AddCommGroup U] [Module B U]
    [AddCommGroup M] [Module B M] [AddCommGroup N]
    (index : ℕ → Type) (edge : M →+ N)
    (down : ∀ j, P (j+1) →+ P j) (restrict : ∀ j, (L → H (j+1)) →+ (L → H j))
    (layer : ∀ j, (index j → M) →+ P (j+1))
    (adjacent : ∀ j, (index j → N) →+ (L → H (j+1)))
    (base : ∀ p : P 0, p = 0)
    (exactP : ∀ j p, down j p = 0 → ∃ x, layer j x = p)
    (injH : ∀ j, Function.Injective (adjacent j))
    (naturality : ∀ j p, E j (down j p) = restrict j (E (j+1) p))
    (graded : ∀ j x, E (j+1) (layer j x) = adjacent j (fun i => edge (x i)))
    (J₀ : Ideal B) (inc : U →ₗ[B] M) (inject : Function.Injective inc)
    (support : ∀ v, edge v = 0 → ∃ u, inc u = v)
    (old : ∀ v : M, ∃ N : ℕ, ∀ b ∈ J₀^N, b • v = 0) :
    ∃ u : U, u ≠ 0 ∧ ∀ a ∈ J₀, a • u = 0 := by
  obtain ⟨j,y,b,c,h,hit⟩ := arithmetic_to_jet C A q dense I proper
  obtain ⟨p,nz,closed⟩ := (diagrams j).specialize y b c h hit
  obtain ⟨v,nv,ev⟩ := descend index E edge down restrict layer adjacent base
    (j+1) (fun k _ => exactP k) (fun k _ => injH k)
    (fun k _ => naturality k) (fun k _ => graded k) p nz closed
  obtain ⟨u,nu,eig,_⟩ := proper_eigenvector J₀ inc inject edge support v nv ev (old v)
  exact ⟨u,nu,eig⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar

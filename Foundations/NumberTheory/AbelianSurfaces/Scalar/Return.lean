/- Ravel Project, various models
See docs/AbelianSurfaces.md. Assemble the algebra of the scalar-two return.
Arithmetic and geometric inputs are explicit. This file asserts no
comparison between an arbitrary surface and a Shimura tower. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Arithmetic
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Descent

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section

variable {R K : Type} [CommRing R] [Field K]
  {T J D H Q : Type} [Fintype T] [Fintype J] [DecidableEq J]

/-- A point where the quotient has the specified system of eigenvalues.
The quotient vector need not have a horizontal lift in the input.
The shifted singletons are tested on their direct sum W. -/
inductive ArithmeticPoint (φ : R →+* K)
    (C : D → T → R) (A : H → T × J → R) (q : Q → T × J → R) : Prop where
  | of_actions {B V W U L : Type} [CommRing B] [Algebra K B] [IsArtinianRing B]
      [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V] [SMulCommClass B K V]
      [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W]
      [AddCommGroup U] [Module K U] [Module B U] [IsScalarTower K B U] [Fintype L]
      (t : T → B) (g : J → V) (s : D → W) (l : D → W →ₗ[K] K)
      (h : H → V →ₗ[K] K) (out : Q → U →ₗ[K] K)
      (ht : Submodule.span K (Set.range t) = ⊤)
      (hg : Submodule.span K (Set.range g) = ⊤)
      (I : Ideal B) (proj : V →ₗ[B] U) (onto : Function.Surjective proj)
      (op : L → Module.End B V)
      (commute : ∀ i j x, op i (op j x) = op j (op i x))
      (idem : ∀ i x, (∃ N : ℕ, ∀ a ∈ I^N, a • x = 0) → op i (op i x) = op i x)
      (intertwine : ∀ i x, proj (op i x) = 0)
      (horizontal : ∀ x, (∀ i, op i x = 0) → ∀ d, h d x = 0)
      (exclude : ∀ w : W, (∀ b ∈ I, b • w = 0) → w = 0)
      (u : U) (primary : ∃ N : ℕ, ∀ a ∈ I^N, a • u = 0)
      (visible : ∃ d, out d u ≠ 0)
      (cs : ∀ d i, φ (C d i) = l d (t i • s d))
      (ac : ∀ d i j, φ (A d (i,j)) = h d (t i • g j))
      (qc : ∀ d i j, φ (q d (i,j)) = out d (proj (t i • g j))) :
      ArithmeticPoint φ C A q

theorem ArithmeticPoint.solution {φ : R →+* K}
    {C : D → T → R} {A : H → T × J → R} {q : Q → T × J → R}
    (point : ArithmeticPoint φ C A q) :
    ∃ (x : T × J → K) (d : Q), (∀ r, readRow φ (stack C A r) x = 0) ∧
      readRow φ (q d) x ≠ 0 := by
  cases point with
  | of_actions t g s l h out ht hg I proj onto op comm idem inter hor exc u prim vis cs ac qc =>
    obtain ⟨v,eq,hv,hl⟩ := lift_visible I proj onto op comm idem inter u prim
    refine fibre φ C A q t g s l h (fun d => (out d).comp (proj.restrictScalars K))
      ht hg cs ac qc I v exc hv (hor _ hl) ?_
    obtain ⟨d,ne⟩ := vis
    exact ⟨d,by simpa only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,eq] using ne⟩

variable [Fintype D] [Fintype H] [IsDomain R] [IsNoetherianRing R]

/-- Specialize at a possibly singular central point, keeping all
nilpotents through the first nonzero coefficient of the output. -/
theorem arithmetic_to_jet (C : D → T → R) (A : H → T × J → R) (q : Q → T × J → R)
    (dense : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ ArithmeticPoint φ C A q)
    (I : Ideal R) (proper : I ≠ ⊤) :
    ∃ n : ℕ, ∃ v : T × J → R ⧸ (I^(n+1)), ∃ b : Q,
      (∀ d j, ∑ t, Ideal.Quotient.mk (I^(n+1)) (C d t) * v (t,j) = 0) ∧
      (∀ h, readRow (Ideal.Quotient.mk (I^(n+1))) (A h) v = 0) ∧
      readRow (Ideal.Quotient.mk (I^(n+1))) (q b) v ≠ 0 := by
  have pts : ∀ d : R, d ≠ 0 → ∃ (φ : R →+* K) (x : T × J → K) (b : Q),
      φ d ≠ 0 ∧ (∀ a, readRow φ (stack C A a) x = 0) ∧ readRow φ (q b) x ≠ 0 := by
    intro d nd
    obtain ⟨φ,nz,p⟩ := dense d nd
    obtain ⟨v,b,h,l⟩ := p.solution
    exact ⟨φ,v,b,nz,h,l⟩
  obtain ⟨n,y,b,_,_,_,spec⟩ := jet_class C A q pts I proper
  exact ⟨n,Ideal.Quotient.mk (I^(n+1)) ∘ y,b,spec _ Ideal.mk_ker⟩

omit [DecidableEq J] [Fintype D] in
/-- Compact arrows are only used on the actual finite jet. If the
tests intertwine them and the recorded singleton coordinates vanish,
the class lies in their joint kernel. -/
theorem compact_kernel {U V W : Type} [CommRing U]
    [AddCommGroup V] [Module U V] [AddCommGroup W] [Module U W]
    (C : D → T → U) (t : T → Module.End U V) (s : T → Module.End U W)
    (g : J → V) (E : V →ₗ[U] W)
    (inter : ∀ i x, E (t i x) = s i (E x))
    (faithful : ∀ a : T → U, (∀ d, ∑ i, C d i * a i = 0) → ∀ w, ∑ i, a i • s i w = 0)
    (v : T × J → U) (zero : ∀ d j, ∑ i, C d i * v (i,j) = 0) :
    E (∑ j, ∑ i, v (i,j) • t i (g j)) = 0 := by
  simp only [map_sum,map_smul,inter]
  exact Finset.sum_eq_zero fun j _ => faithful (fun i => v (i,j)) (fun d => zero d j) _

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar

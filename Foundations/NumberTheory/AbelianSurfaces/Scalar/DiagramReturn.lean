/- Ravel Project, various models
The finite free return from arithmetic matrices. The face matrix may
vary on each jet and only needs the same residue. No chosen compatible
family of kernel vectors or flatness of the kernel is used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticFibre
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix

variable {R K E T V W L Q Z : Type} [CommRing R] [Field K] [Field E]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [Fintype Q] [DecidableEq Q] [Fintype Z]

abbrev Jet (π : R →+* E) (n : ℕ) := R ⧸ (RingHom.ker π)^(n+1)
def down (π : R →+* E) (n : ℕ) : Jet π n →+* E :=
  Ideal.Quotient.lift _ π (Ideal.pow_le_self (Nat.succ_ne_zero n))

theorem down_onto (π : R →+* E) (onto : Function.Surjective π) (n : ℕ) :
    Function.Surjective (down π n) := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨Ideal.Quotient.mk _ x,rfl⟩

theorem down_units (π : R →+* E) (onto : Function.Surjective π) (n : ℕ)
    (x : Jet π n) (h : down π n x ≠ 0) : IsUnit x := by
  have : (RingHom.ker π).IsMaximal := RingHom.ker_isMaximal_of_surjective π onto
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.isUnit_mk_pow_of_notMem _ (show y ∉ RingHom.ker π from h)

/-- The compact differential only needs to be supplied where it is
defined. The four identities here are entrywise matrix equations. -/
structure Arrows (π : R →+* E) (n : ℕ)
    (a : T → Matrix V V R) (s : T → Matrix W W R) (h : L → Matrix V V R)
    (o : Matrix Q V R) (face : L → Matrix Z Q E) where
  D : Matrix W V (Jet π n)
  u : L → Matrix W W (Jet π n)
  e : L → Matrix Z Q (Jet π n)
  r : L → Matrix Z V (Jet π n)
  b : L → Matrix Z W (Jet π n)
  inter : ∀ i, D * (a i).map (Ideal.Quotient.mk _) = (s i).map (Ideal.Quotient.mk _) * D
  up : ∀ l, D * (h l).map (Ideal.Quotient.mk _) = u l * D
  edge : ∀ l, e l * o.map (Ideal.Quotient.mk _) =
    r l * (h l).map (Ideal.Quotient.mk _) + b l * D
  reduce : ∀ l, (e l).map (down π n) = face l

theorem finite_return [IsDomain R] [IsNoetherianRing R]
    (π : R →+* E) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R) (face : L → Matrix Z Q E)
    (points : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o face)) :
    ∃ v : Q → E, v ≠ 0 ∧ faces face v = 0 := by
  have proper : RingHom.ker π ≠ ⊤ := RingHom.ker_ne_top π
  obtain ⟨n,y,i,_,_,_,spec⟩ := jet_class (K := K) (singletonRows s)
    (weightRows a h) (outputRows a o) (by
      intro d nd
      obtain ⟨φ,nz,⟨r⟩⟩ := points d nd
      obtain ⟨x,b,ker,hit⟩ := r.solution
      exact ⟨φ,x,b,nz,ker,hit⟩) (RingHom.ker π) proper
  let ψ := Ideal.Quotient.mk ((RingHom.ker π)^(n+1))
  obtain ⟨zero,hz,hi⟩ := spec ψ Ideal.mk_ker
  obtain ⟨A⟩ := arrows n
  let D := build ψ a s h o A.D A.u A.e A.r A.b A.inter A.up A.edge
  obtain ⟨v,nv,ev⟩ := D.specialize (ψ ∘ y) i zero hz hi
  have result := specialize_kernel (down π n) (down_onto π onto n) (down_units π onto n) A.e v nv ev
  simpa only [A.reduce] using result
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram

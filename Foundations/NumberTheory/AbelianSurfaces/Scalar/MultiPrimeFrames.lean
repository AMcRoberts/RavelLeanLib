import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeLift

/-! Enumerate all coefficient primes admitting a four-coordinate Tate frame.
The sequence can choose one basis at each prime. Even before passage to
complex numbers this choice has no effect on any of the finite factors. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti ArithmeticDiagram CategoryTheory AlgebraicGeometry FiniteSurvivalModularity
open SheetSelection
open scoped Classical CategoryTheory.MonObj Matrix
noncomputable section
attribute [local instance] primeFact finiteCosets
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

abbrev Frame (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (p : Nat.Primes) := Module.Basis Index ℤ_[p.val] (Surface.Integral A p.val)

variable (bad : Finset (Surface.Place ℚ))

theorem frame_independent (p : Nat.Primes) (b c : Frame A p) :
    Surface.integralFactor A b bad = Surface.integralFactor A c bad ∧
    (∀ n, Surface.finiteFactor A b bad n = Surface.finiteFactor A c bad n) ∧
    Surface.spinFactor A b bad = Surface.spinFactor A c bad := by
  have eq : Surface.integralFactor A b bad = Surface.integralFactor A c bad := by
    funext v
    let u := Tate.action p.val (Surface.action A) (Surface.placesFrob ℚ p.val bad v)⁻¹
    let _ := Module.Free.of_basis b
    let _ := Module.Finite.of_basis b
    change (LinearMap.toMatrix b b u)ᵀ.charpoly = (LinearMap.toMatrix c c u)ᵀ.charpoly
    rw [Matrix.charpoly_transpose,Matrix.charpoly_transpose,
      LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]
  refine ⟨eq,?_,?_⟩
  · intro n
    funext v
    rw [← Surface.factor_reduction,← Surface.factor_reduction,eq]
  funext v
  rw [← Surface.factor_complex,← Surface.factor_complex,eq]

def atPrime (seed : Chart A) (p : Nat.Primes) : Chart A :=
  if h : Nonempty (Frame A p) then ⟨p,Classical.choice h⟩ else seed

def frames (seed : Chart A) (n : ℕ) : Chart A :=
  if h : n.Prime then atPrime seed ⟨n,h⟩ else seed

def allMatch (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (bad : Finset (Surface.Place ℚ)) (f : Source) : Prop :=
  ∀ (p : Nat.Primes) (b : Frame A p) (v : Surface.Away ℚ p.val bad) (j : Fin 3),
    sectionHecke principalFour (heckeElement ℚ p.val bad (v,j)) f.val =
      Surface.readback bad (Radial.system (Surface.spinFactor A b bad)) (v,j) • f.val

theorem all_frames (seed : Chart A) (f : Source) :
    fullMatch (frames seed) bad f ↔ allMatch A bad f := by
  constructor
  · intro h p b
    have existsFrame : Nonempty (Frame A p) := ⟨b⟩
    have eq : frames seed p.val = ⟨p,Classical.choice existsFrame⟩ := by
      rw [frames,dif_pos p.property]
      change atPrime seed p = _
      rw [atPrime,dif_pos existsFrame]
    let good (c : Chart A) := ∀ (v : Surface.Away ℚ c.p.val bad) (j : Fin 3),
      sectionHecke principalFour (heckeElement ℚ c.p.val bad (v,j)) f.val =
        Surface.readback bad (Radial.system (Surface.spinFactor A c.basis bad)) (v,j) • f.val
    have e : good ⟨p,Classical.choice existsFrame⟩ := (congrArg good eq).mp (h p.val)
    rw [(frame_independent bad p b (Classical.choice existsFrame)).2.2]
    exact e
  intro h i
  exact h _ (frames seed i).basis

theorem same_operator (a b : Datum A bad) (e : a.op = b.op) (f : Source) :
    (matchesAt a f ∧ matchesAt b f) ↔ matchesAt a f ∧ (a.target = b.target ∨ f = 0) := by
  unfold matchesAt
  rw [e]
  constructor
  · rintro ⟨ha,hb⟩
    have zero : (a.target - b.target) • f.val = 0 := by
      exact (_root_.sub_smul a.target b.target f.val).trans (sub_eq_zero.mpr (ha.symm.trans hb))
    refine ⟨ha,?_⟩
    rcases smul_eq_zero.mp zero with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    exact Or.inr (Subtype.ext h)
  rintro ⟨ha,h|h⟩
  · exact ⟨ha,by rw [ha,h]⟩
  exact ⟨ha,by rw [h,Submodule.coe_zero,map_zero,smul_zero]⟩

theorem central_free (D : ℕ → Datum A bad) (z : Probe) (f : Source)
    (hit : row D z f ≠ 0) : (D z.1).slot ≠ 0 := by
  intro eq
  apply hit
  rw [row_value]
  have central : matchesAt (D z.1) f := by
    unfold matchesAt Datum.op Datum.target Datum.value
    rw [eq]
    exact SurfaceMatch.actual_central A _ bad _ f.val
  rw [show sectionHecke principalFour (D z.1).op f.val = _ from central,
    map_smul,Pi.smul_apply,smul_eq_mul,sub_self]

#print axioms same_operator
#print axioms central_free
#print axioms frame_independent
#print axioms all_frames
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime

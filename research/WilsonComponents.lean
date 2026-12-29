import research.WilsonSquare

/-! The signs of the actual multiplier classes. Every ordered record
has a rational representative. The sign used to group the coefficients
is determined before imposing any eigenvalue conditions. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open NumberField Places Betti.Central
open scoped NumberField.AdeleRing
local notation "R" => 𝔸ᶠ[ℚ]

theorem cl_unit (u : Rˣ) (hu : PrincipalUnit u) : cl u = 1 := by
  let d : Index → Rˣ := Sum.elim (fun _ => 1) (fun _ => u)
  let g := diagonalSimilitude d u (fun i => by simp [d])
  have mu : multiplier R g = u := rfl
  have diagonal (w : Rˣ) (h : w.val ∈ intSubring ℚ) (i j : Index) :
      Matrix.diagonal (fun x : Index => ((Sum.elim (fun _ => (1:Rˣ)) (fun _ => w) x).val))
        i j ∈ intSubring ℚ := by
    by_cases eq : i = j
    · subst j
      cases i <;> simp [h]
    simp [Matrix.diagonal_apply_ne _ eq]
  have base : g ∈ integralLevel ℚ := by
    refine ⟨diagonal u hu.integral.1,?_,hu.integral.1,?_⟩
    · intro i j
      change Matrix.diagonal (fun x : Index => (↑(d x)⁻¹ : R)) i j ∈ intSubring ℚ
      by_cases eq : i = j
      · subst j
        cases i <;> simp [d,hu.integral.2]
      simp [Matrix.diagonal_apply_ne _ eq]
    rw [map_inv,mu]
    exact hu.integral.2
  have h : g ∈ principalFour := by
    refine ⟨base,?_⟩
    intro w hw
    rw [← four_value hw]
    refine ⟨?_,hu.2 w hw⟩
    intro i j
    change Valued.v (Matrix.diagonal (fun x : Index => (d x).val) i j w -
      (1 : Four (w.adicCompletion ℚ)) i j) ≤ _
    by_cases eq : i = j
    · subst j
      cases i <;> simp [d,show (1:R) w = 1 from rfl,hu.2 w hw]
    simp [eq,show (0:R) w = 0 from rfl]
  exact level_one g h

def RationalClass (u : Component) : Prop := ∃ a, u = rational a

theorem one_class : RationalClass 1 := ⟨1,(map_one rational).symm⟩

theorem RationalClass.mul {a b : Component} (ha : RationalClass a) (hb : RationalClass b) :
    RationalClass (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y,(map_mul rational x y).symm⟩

theorem RationalClass.pow {a : Component} (ha : RationalClass a) (n : ℕ) :
    RationalClass (a^n) := by
  obtain ⟨x,rfl⟩ := ha
  exact ⟨x^n,(map_pow rational x n).symm⟩

section Places
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

theorem spin_class : RationalClass (component (symbol v false)) := by
  obtain ⟨a,u,hu,eq⟩ := signed_prime v.val
  refine ⟨a,?_⟩
  change cl (localUniformizer ℚ v.val) = cl (scalarMap a)
  rw [eq,map_mul,cl_unit u hu]
  exact _root_.mul_one (cl (scalarMap a))

theorem generator_class (j : Fin 3) :
    RationalClass (component (heckeElement ℚ p bad (v,j))) := by
  have sq := (spin_class v).pow 2
  rw [pow_two] at sq
  have h : RationalClass (cl ((localUniformizer ℚ v.val)^2)) := by
    rw [pow_two,map_mul]
    exact sq
  fin_cases j
  · exact h
  · exact spin_class v
  exact h
end Places

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)

theorem ordered_class (d n i : ℕ) :
    RationalClass (component (ordered D (towers D d) n i)) := by
  rw [ordered]
  split
  · change RationalClass (component (tower (D i).place d))
    rw [tower,map_pow]
    exact (spin_class (D i).place).pow _
  exact generator_class (D (i-n)).place (D (i-n)).slot

theorem history_class (d n N : ℕ) (w : Paths (ordered D (towers D d) n) N) :
    RationalClass (component (move (ordered D (towers D d) n) N w)) := by
  let t := ordered D (towers D d) n
  induction N with
  | zero => rw [move_component]; exact one_class
  | succ N ih =>
    change Option (Cosets (t N)) × Paths t N at w
    obtain ⟨_|a,x⟩ := w
    · exact ih x
    rw [move_component t (N+1) (some a,x)]
    exact (ordered_class D d n N).mul (ih x)

#print axioms cl_unit
#print axioms generator_class
#print axioms history_class
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective

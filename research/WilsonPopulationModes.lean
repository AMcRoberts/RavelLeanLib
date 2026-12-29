import research.WilsonCoupled

/-! Reconstruct a whole simultaneous mode from its incoming sum.
Only the total T x is required to be present in the finite span. The
individual translates making up x need not satisfy a return equation. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (N : ℕ) {I : Type} (B : I → MultiPrime.Lift t N) (j : ℕ)
local notation "SecA" => sector t N 1
local notation "SecB" => sector t N (other (Datum.place (D j)))
local notation "T" => Op t N (D j)
local notation "c" => Datum.target (D j)
local notation "SpaceV" => MultiPrime.Lift t N

def Grouped : Prop := ∀ i, B i ∈ SecA ∨ B i ∈ SecB

def assemble (x : SpaceV) := c • x + T x

def Incoming (x : SpaceV) : Prop :=
  x ∈ space B ∧ x ∈ SecA ∧ x ≠ 0 ∧ T x ∈ space B ∧
    ∀ q, Equation t N (D q) (c • x) (T x)

theorem flips (hit : detects bad (D j)) :
    component (D j).op = other (D j).place ∧ ¬ positive (component (D j).op) := by
  have e : (D j).op = symbol (D j).place false := by
    unfold Datum.op
    rw [hit.1]
    rfl
  rw [e]
  exact ⟨rfl,negative _ hit.2.1⟩

theorem across (hit : detects bad (D j)) {x : SpaceV} (hx : x ∈ SecA) : T x ∈ SecB := by
  have h := sector_action t N (D j).op hx
  rw [_root_.mul_one (component _),(flips D j hit).1] at h
  exact h

theorem reconstruct (hit : detects bad (D j)) {x : SpaceV} (h : Incoming D t N B j x) :
    let f := assemble D t N j x
    f ∈ space B ∧ f ≠ 0 ∧ joint D t N f ∧ T x ≠ 0 ∧ T (T x) = c^2 • x := by
  intro f
  obtain ⟨inside,left,nz,moved,all⟩ := h
  have right := across D t N j hit left
  have scaled := (SecA).smul_mem c left
  have jointHit := (all_equations _ t N hit.2.1 D scaled right).mp all
  have row := all j
  rw [Equation,if_neg (flips D j hit).2,smul_smul,← pow_two] at row
  have ne : c^2 • x ≠ 0 := smul_ne_zero (pow_ne_zero _ hit.2.2) nz
  refine ⟨(space B).add_mem ((space B).smul_mem c inside) moved,?_,jointHit,?_,row.2⟩
  · intro zero
    have eq : c • x + T x = (0 : SpaceV) + 0 := zero.trans (zero_add _).symm
    have dead := ((separate (V := SpaceV) (U := SecA) (W := SecB)
      (sector_disjoint _ t N hit.2.1) (x := c • x) (y := T x) (a := 0) (b := 0)
      scaled right ((SecA).zero_mem) ((SecB).zero_mem)).mp eq).1
    exact smul_ne_zero hit.2.2 nz dead
  intro zero
  exact ne (row.2.symm.trans (by rw [zero,map_zero]))

theorem incoming_unique (hit : detects bad (D j)) {x z : SpaceV} (hx : x ∈ SecA) (hz : z ∈ SecA)
    (eq : assemble D t N j x = assemble D t N j z) : x = z := by
  have e := (separate (V := SpaceV) (U := SecA) (W := SecB) (sector_disjoint _ t N hit.2.1)
      (x := c • x) (y := T x) (a := c • z) (b := T z)
      ((SecA).smul_mem c hx) (across D t N j hit hx)
      ((SecA).smul_mem c hz) (across D t N j hit hz)).mp eq
  exact smul_right_injective SpaceV hit.2.2 e.1

theorem recover_incoming (hit : detects bad (D j)) (parts : Grouped D t N B j)
    {f : SpaceV} (inside : f ∈ space B) (live : f ≠ 0) (all : joint D t N f) :
    ∃! x, Incoming D t N B j x ∧ assemble D t N j x = f := by
  obtain ⟨⟨a,b⟩,⟨ha,ax,hb,by',e⟩,_⟩ :=
    @split_span SpaceV I (inferInstanceAs (AddCommGroup SpaceV)) (inferInstanceAs (Module ℂ SpaceV))
      (SecA) (SecB) (sector_disjoint _ t N hit.2.1) B parts f inside
  change a+b = f at e
  have eq := (all_equations _ t N hit.2.1 D (x := a) (y := b) ax by').mpr
    (show joint D t N (a+b) from e.symm ▸ all)
  have row := eq j
  rw [Equation,if_neg (flips D j hit).2] at row
  let x := c⁻¹ • a
  have left : x ∈ SecA := (SecA).smul_mem _ ax
  have incoming : c • x = a := smul_inv_smul₀ hit.2.2 a
  have outgoing : T x = b := by
    unfold x
    rw [map_smul,row.1,inv_smul_smul₀ hit.2.2]
  have sum : assemble D t N j x = f := by rw [assemble,incoming,outgoing,e]
  refine ⟨x,⟨⟨(space B).smul_mem _ ha,left,?_,outgoing.symm ▸ hb,?_⟩,sum⟩,?_⟩
  · intro zero
    apply live
    rw [← sum,assemble,zero,smul_zero,map_zero,zero_add]
  · rw [incoming,outgoing]
    exact eq
  rintro y ⟨hy,ey⟩
  exact incoming_unique D t N j hit hy.2.1 left (ey.trans sum.symm)

#print axioms across
#print axioms reconstruct
#print axioms incoming_unique
#print axioms recover_incoming
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective

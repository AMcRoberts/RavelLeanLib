import research.WilsonCollective

/-! The entire incoming sum and the entire companion sum. Hecke operators
are applied to those sums, including every cross-slot contribution. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
section Linear
variable {V I : Type} [AddCommGroup V] [Module ℂ V]

theorem separate {U W : Submodule ℂ V} (dis : Disjoint U W)
    {x y a b : V} (hx : x ∈ U) (hy : y ∈ W) (ha : a ∈ U) (hb : b ∈ W) :
    x+y = a+b ↔ x = a ∧ y = b := by
  constructor
  · intro e
    have eq : (x-a)+(y-b) = 0 := by
      rw [show (x-a)+(y-b) = (x+y)-(a+b) by abel,e,sub_self]
    obtain ⟨u,w⟩ := Submodule.disjoint_iff_add_eq_zero.mp dis (U.sub_mem hx ha) (W.sub_mem hy hb) eq
    exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp w⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem split_span (U W : Submodule ℂ V) (dis : Disjoint U W) (B : I → V)
    (parts : ∀ i, B i ∈ U ∨ B i ∈ W) (f : V) (hf : f ∈ space B) :
    ∃! z : V × V, z.1 ∈ space B ∧ z.1 ∈ U ∧ z.2 ∈ space B ∧ z.2 ∈ W ∧ z.1 + z.2 = f := by
  have sub : space B ≤ (space B ⊓ U) ⊔ (space B ⊓ W) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem : B i ∈ space B := Submodule.subset_span (Set.mem_range_self i)
    rcases parts i with a|b
    · exact Submodule.mem_sup_left ⟨mem,a⟩
    exact Submodule.mem_sup_right ⟨mem,b⟩
  obtain ⟨x,⟨bx,hx⟩,y,⟨by',hy⟩,e⟩ := Submodule.mem_sup.mp (sub hf)
  refine ⟨(x,y),⟨bx,hx,by',hy,e⟩,?_⟩
  rintro ⟨a,b⟩ ⟨_,ha,_,hb,fab⟩
  obtain ⟨rfl,rfl⟩ := (separate dis ha hb hx hy).mp (fab.trans e.symm)
  rfl

end Linear

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
  (t : ℕ → GroupAt) (N : ℕ)
  {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

abbrev Op (a : Datum A bad) := analyticHecke (level t N) a.op

theorem transverse {a : GroupAt} (exchange : ∃ r, positive r ∧ component a = r * other v)
    {x y : MultiPrime.Lift t N} (hx : x ∈ sector t N 1) (hy : y ∈ sector t N (other v)) :
    analyticHecke (level t N) a x ∈ sector t N (other v) ∧
      analyticHecke (level t N) a y ∈ sector t N 1 := by
  obtain ⟨r,hr,eq⟩ := exchange
  have first := sector_action t N a hx
  have second := sector_action t N a hy
  rw [_root_.mul_one (component a),eq] at first
  rw [eq,mul_assoc] at second
  have sq : positive (other v * other v) := spin_square v
  have pos := hr.mul sq
  refine ⟨erase_sector t N hr first,erase_sector t N pos ?_⟩
  rw [_root_.mul_one (r * _)]
  exact second

def Equation (a : Datum A bad) (x y : MultiPrime.Lift t N) : Prop :=
  if positive (component a.op) then
    Op t N a x = a.target • x ∧ Op t N a y = a.target • y
  else Op t N a x = a.target • y ∧ Op t N a y = a.target • x

theorem equation_iff (flip : ChangesClass v) (a : Datum A bad)
    {x y : MultiPrime.Lift t N} (hx : x ∈ sector t N 1) (hy : y ∈ sector t N (other v)) :
    Equation t N a x y ↔ Op t N a (x+y) = a.target • (x+y) := by
  rw [Equation,map_add,smul_add]
  have dis := sector_disjoint v t N flip
  have ax := (sector t N 1).smul_mem a.target hx
  have ay := (sector t N (other v)).smul_mem a.target hy
  split
  · rename_i pos
    have e1 : Op t N a x ∈ sector t N 1 :=
      erase_sector t N (b := 1) pos (sector_action t N a.op hx)
    have e2 : Op t N a y ∈ sector t N (other v) :=
      erase_sector t N (b := other v) pos (sector_action t N a.op hy)
    exact (separate (V := MultiPrime.Lift t N) (U := sector t N 1) (W := sector t N (other v))
      (x := Op t N a x) (y := Op t N a y) (a := a.target • x) (b := a.target • y)
      dis e1 e2 ax ay).symm
  rename_i ng
  have cl : RationalClass (component a.op) := generator_class a.place a.slot
  obtain ⟨tx,ty⟩ := transverse v t N (a := a.op)
    ((classify v flip cl).resolve_left ng) hx hy
  rw [add_comm (a.target • x)]
  exact (separate (V := MultiPrime.Lift t N) (U := sector t N (other v)) (W := sector t N 1)
    (x := Op t N a x) (y := Op t N a y) (a := a.target • y) (b := a.target • x)
    dis.symm tx ty ay ax).symm

theorem all_equations (flip : ChangesClass v) (D : ℕ → Datum A bad)
    {x y : MultiPrime.Lift t N} (hx : x ∈ sector t N 1) (hy : y ∈ sector t N (other v)) :
    (∀ j, Equation t N (D j) x y) ↔ joint D t N (x+y) := by
  constructor
  · intro eq j
    exact congrArg Subtype.val ((equation_iff v t N flip _ hx hy).mp (eq j))
  intro hit j
  exact (equation_iff v t N flip _ hx hy).mpr (Subtype.ext (hit j))

#print axioms split_span
#print axioms transverse
#print axioms equation_iff
#print axioms all_equations
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective

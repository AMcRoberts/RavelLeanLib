import research.WilsonReturnTest

/-! The amplitude test on the entire two-section span. No scalar
normalization of the Hecke sum can repair a nonproportional return. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open SheetSelection
universe v

section Linear
variable {V G : Type} [AddCommGroup V] [Module ℂ V]
def pair (T : Module.End ℂ V) (f : V) (i : Bool) : V := if i then T f else f

theorem pair_empty (T : Module.End ℂ V) (f : V) (E : V →ₗ[ℂ] (G → ℂ))
    (incoming : G → Prop)
    (zero : ∀ g, incoming g → E (T f) g = 0)
    (diff : ∀ c : ℂ, ∃ g, incoming g ∧ E (T (T f)) g ≠ c * E f g) :
    ∀ z ∈ space (pair T f), ∀ c : ℂ, T z = c • z → z = 0 := by
  have weights (a b c : ℂ) (e : T (a • f + b • T f) = c • (a • f + b • T f)) :
      b = 0 := by
    by_contra nb
    obtain ⟨g,hg,miss⟩ := diff (c*a/b)
    apply miss
    have h := congrFun (congrArg E e) g
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero g hg,
      mul_zero,zero_add,add_zero] at h
    rw [div_mul_eq_mul_div,eq_div_iff nb,mul_comm _ b,mul_assoc c a]
    exact h
  intro z mem c eig
  obtain ⟨w,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  rw [Fintype.sum_bool] at eq
  change w true • T f + w false • f = z at eq
  rw [add_comm] at eq
  have e := eig
  rw [← eq] at e
  have b := weights (w false) (w true) c e
  rw [b,zero_smul,add_zero] at eq
  have again : T (T z) = c • T z := by rw [eig,map_smul,eig]
  have ez : (0:ℂ) • f + w false • T f = T z := by
    rw [zero_smul,zero_add,← eq,map_smul]
  rw [← ez] at again
  have a := weights 0 (w false) c again
  rw [← eq,a,zero_smul]

theorem mixed_error (T : Module.End ℂ V) (f : V) (E : V →ₗ[ℂ] (G → ℂ)) (c : ℂ) (g : G) :
    E (T (T f + c • f)) g = c * E (T f + c • f) g → E (T (T f)) g = c^2 * E f g := by
  intro eq
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
  rw [mul_add,← mul_assoc c c,← pow_two,add_comm (c * E (T f) g)] at eq
  exact add_right_cancel eq

end Linear

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (N : ℕ)

abbrev op (j : ℕ) := analyticHecke (level t N) (D j).op
def read : MultiPrime.Lift t N →ₗ[ℂ] (Global ℚ → ℂ) :=
  (adelic (level t N)).comp (analyticSections (level t N)).subtype

def FailedReturn (j : ℕ) (f : MultiPrime.Lift t N) (u : Component) : Prop :=
  let T := op D t N j
  let E := read t N
  let B := pair T f
  let d := Carrier.down t N B D
  let z := T f + (D j).target • f
  (∀ c : ℂ, ∃ g, supported u g ∧ E (T (T f)) g ≠ c * E f g) ∧
  (∃ g, supported u g ∧ E (T z) g ≠ (D j).target * E z g) ∧
  (∀ a ∈ space B, ∀ c : ℂ, T a = c • a → a = 0) ∧
  CompleteSurvival.{0,v} d ∧
  (∀ q > j, IsEmpty (Carrier.Level t N B D q)) ∧
  (∀ q, stableImage d q = ∅) ∧
  (∃! q, FirstEmpty (Carrier.Level t N B D) q ∧ 0 < q ∧ q ≤ j+1) ∧
  ∀ a : Thread (cut D t), Modes.multiplicity B (actionRow D t N a) = 0

theorem test_pair (j : ℕ) (f : MultiPrime.Lift t N) (u : Component)
    (zero : ∀ g, supported u g → read t N (op D t N j f) g = 0)
    (miss : ∀ c : ℂ, ∃ g, supported u g ∧
        read t N (op D t N j (op D t N j f)) g ≠ c * read t N f g) :
    FailedReturn.{v} D t N j f u := by
  unfold FailedReturn
  intro T E B d z
  have no := pair_empty T f E (supported u) zero miss
  have dead (q : ℕ) (lt : j < q) : IsEmpty (Carrier.Level t N B D q) := by
    constructor
    intro packet
    obtain ⟨g,hg,nz,labels⟩ := packet.property.1
    exact nz (no g hg _ (labels ⟨j,lt⟩))
  have live : f ≠ 0 := by
    obtain ⟨g,_,ne⟩ := miss 0
    intro h
    apply ne
    rw [h,map_zero,map_zero,map_zero,zero_mul]
    rfl
  have initial : Nonempty (Carrier.Level t N B D 0) :=
    ⟨⟨fun i => Fin.elim0 i,⟨f,Submodule.subset_span (Set.mem_range_self (f := B) false),
      live,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩⟩
  obtain ⟨full,alt⟩ := complete_survival.{0,v} d
  rcases alt with has|⟨⟨q,first,uniq⟩,void⟩
  · exact ((full.existence.mp has (j+1)).elim (dead _ (Nat.lt_succ_self j)).false).elim
  have positive : 0 < q := lt_of_not_ge fun le => initial.elim (first.2 _ le).false
  have bound : q ≤ j+1 := le_of_not_gt fun lt =>
    (first.1 _ lt).elim (dead _ (Nat.lt_succ_self j)).false
  refine ⟨miss,?_,no,full,dead,void,⟨q,⟨first,positive,bound⟩,fun _ h => uniq _ h.1⟩,?_⟩
  · let c := (D j).target
    obtain ⟨g,hg,ne⟩ := miss (c^2)
    refine ⟨g,hg,?_⟩
    exact mt (mixed_error T f E c g) ne
  intro a
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨g,hg,nz,_,eig⟩ := (Carrier.present t N B D a).mp pos
  have e : T g = (D j).target • g := Subtype.ext (eig j)
  exact nz (by rw [no g hg _ e,Submodule.coe_zero,map_zero])

#print axioms pair_empty
#print axioms test_pair
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest

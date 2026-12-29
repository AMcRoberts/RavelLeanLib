import research.LocalWilsonReturn

/-! A nonzero section on both components and the exact spin equation
on the new component. The remaining equality is kept in the same
space with the same Hecke normalization. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open MultiPrime.Support SpinHistory
open Foundations.Substitutions.Evolution LorentzChart HistorySupport
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
open SheetSelection
variable (ν : History.Law) (i : ℕ) (births : Finset ℕ) (n : ℕ)

def Signal (x : Slots ν i births) (j l : ℕ) : Prop :=
  let m := j+1+l
  let t := shiftSeq D ν i births n
  let N := (n+m)
  let L := level t N
  let B := sectionsAt D O s k y ν i births n m
  let T := analyticHecke L (D j).op
  let c := (D j).target
  let E := fun f : MultiPrime.Lift t N => adelic L f.val
  ∃ a : IndexAt D O s k y ν i births n m, a.val.1 = x ∧
    let f := B a
    let z := T f + c • f
    z ∈ space B ∧ E z ≠ 0 ∧ E (T f) ≠ 0 ∧
    (∀ g, E f g ≠ 0 → E z g = c * E f g) ∧
    (∀ g, E (T f) g ≠ 0 → E z g ≠ 0 ∧ E (T z) g = c * E z g) ∧
    (T z - c • z = T (T f) - c^2 • f) ∧
    ∃ u : Component, (∀ g, E f g ≠ 0 → supported u g) ∧
      ∀ g, ¬ supported u g → E (T z) g = c * E z g

private theorem two_steps {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (c : ℂ) (f : V) :
    T (T f + c • f) - c • (T f + c • f) = T (T f) - c^2 • f := by
  rw [map_add,map_smul,smul_add,smul_smul,sq]
  abel

private theorem single_mixed (t : ℕ → GroupAt) (N : ℕ) (d : Datum A bad)
    (test : detects bad d) (f : MultiPrime.Lift t N) (w : Paths t N)
    (nz : adelic (level t N) f.val ≠ 0)
    (dis : ∀ g, adelic (level t N) f.val g ≠ 0 →
      adelic (level t N) (translated t N w).val g = 0)
    (act : analyticHecke (level t N) d.op f =
      (Fintype.card (Sheets (level t N) d.op) : ℂ) • translated t N w)
    (live : analyticHecke (level t N) d.op f ≠ 0) :
    let L := level t N
    let T := analyticHecke L d.op
    let c := d.target
    let E := fun h : MultiPrime.Lift t N => adelic L h.val
    let z := T f + c • f
    E z ≠ 0 ∧ E (T f) ≠ 0 ∧
    (∀ g, E f g ≠ 0 → E z g = c * E f g) ∧
    (∀ g, E (T f) g ≠ 0 → E z g ≠ 0 ∧ E (T z) g = c * E z g) ∧
    (T z - c • z = T (T f) - c^2 • f) := by
  intro L T c E z
  let b := translated t N w
  let r : ℂ := Fintype.card (Sheets L d.op)
  have stepEq : T f = r • b := act
  have zero (g : Global ℚ) (h : E f g ≠ 0) : E (T f) g = 0 := by
    rw [stepEq]
    change adelic L (r • (translated t N w).val) g = _
    rw [map_smul,Pi.smul_apply,dis g h,smul_zero]
  have sum (g : Global ℚ) : E z g = E (T f) g + c * E f g := by
    change adelic L ((T f).val + c • f.val) g = _
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have nonzeroT : E (T f) ≠ 0 :=
    fun e => live (Subtype.ext (adelic_injective L (e.trans (map_zero _).symm)))
  have left (g : Global ℚ) (h : E f g ≠ 0) : E z g = c * E f g := by
    rw [sum,zero g h,zero_add]
  have confirmed : E z ≠ 0 := by
    obtain ⟨g,hg⟩ := Function.ne_iff.mp nz
    intro eq
    exact (mul_ne_zero test.2.2 hg) ((left g hg).symm.trans (congrFun eq g))
  refine ⟨confirmed,nonzeroT,left,?_,two_steps T c f⟩
  intro g right
  have gone : E f g = 0 := by
    by_contra h
    exact right (zero g h)
  have agree : E z g = E (T f) g := by rw [sum,gone,mul_zero,add_zero]
  refine ⟨fun h => right (agree.symm.trans h),?_⟩
  have here : E b g ≠ 0 := by
    intro h
    apply right
    rw [stepEq]
    change adelic L (r • b.val) g = _
    rw [map_smul,Pi.smul_apply]
    exact (congrArg (fun a : ℂ => r • a) h).trans (smul_zero _)
  have goneAgain : E (T b) g = 0 := by
    have op : d.op = ThetaTest.symbol d.place false := by
      unfold Datum.op
      rw [test.1]
      rfl
    change adelic L (sectionHecke L d.op b.val) g = 0
    rw [op]
    exact spin_disjoint d.place t N (fun _ : Unit => w) (component (move t N w))
      test.2.1 (fun _ => rfl) b (Submodule.subset_span
        (Set.mem_range_self (f := translated t N ∘ fun _ : Unit => w) ())) g here
  have second : E (T (T f)) g = 0 := by
    rw [stepEq,map_smul]
    change adelic L (r • (T b).val) g = _
    rw [map_smul,Pi.smul_apply]
    exact (congrArg (fun a : ℂ => r • a) goneAgain).trans (smul_zero _)
  rw [agree]
  unfold z
  rw [map_add,map_smul]
  change adelic L ((T (T f)).val + c • (T f).val) g = _
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  change E (T (T f)) g + c * E (T f) g = _
  rw [second,zero_add]

theorem outer_equation (t : ℕ → GroupAt) (N : ℕ) (d : Datum A bad) (test : detects bad d)
    (w : Paths t N) :
    let L := level t N
    let f := translated t N w
    let T := analyticHecke L d.op
    let c := d.target
    let z := T f + c • f
    let E := fun f : MultiPrime.Lift t N => adelic L f.val
    ∃ u : Component, (∀ g, E f g ≠ 0 → supported u g) ∧
      ∀ g, ¬ supported u g → E (T z) g = c * E z g := by
  intro L f T c z E
  let u := component (move t N w)
  have orig (g : Global ℚ) (nz : E f g ≠ 0) : supported u g :=
    translate_support (move t N) w g nz
  refine ⟨u,orig,?_⟩
  intro g away
  have absent : E f g = 0 := Classical.byContradiction fun ne => away (orig g ne)
  have twice : E (T (T f)) g = 0 := by
    have op : d.op = ThetaTest.symbol d.place false := by
      unfold Datum.op
      rw [test.1]
      rfl
    unfold T
    rw [op]
    by_contra nz
    exact away (return_support d.place t N w g nz)
  have value := congrArg (fun a => E a g) (two_steps T c f)
  change adelic L ((T z).val - c • z.val) g =
    adelic L ((T (T f)).val - c^2 • f.val) g at value
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at value
  change E (T z) g - c * E z g = E (T (T f)) g - c^2 * E f g at value
  rw [twice,absent,mul_zero,sub_zero] at value
  exact sub_eq_zero.mp value

theorem mixed_signal (x : Slots ν i births) (j l : ℕ) (test : detects bad (D j))
    (pair : ActivePair D O s k y ν i births n x j l) :
    Signal D O s k y ν i births n x j l := by
  obtain ⟨a,b,ha,_,_,na,_,dis,act,live,inside,_⟩ := pair
  unfold Signal
  intro m t N L B T c E
  refine ⟨a,ha,?_⟩
  intro f z
  have base : f ∈ space B := Submodule.subset_span (Set.mem_range_self a)
  refine ⟨(space B).add_mem inside ((space B).smul_mem c base),?_⟩
  let w : Paths t N := pathAt D (towerSeq D ν i births) n
    (routeAt D ν i births n) m b.val
  obtain ⟨nz,moved,lh,rh,rem⟩ := single_mixed t N (D j) test f w na dis act live
  let old : Paths t N := pathAt D (towerSeq D ν i births) n
    (routeAt D ν i births n) m a.val
  exact ⟨nz,moved,lh,rh,rem,outer_equation t N (D j) test old⟩

#print axioms outer_equation
#print axioms mixed_signal
end
end Foundations.Logic.Survival.ExactWilson.Local

import research.WilsonPairSurvival
import research.LocalWilsonModularity

/-! The return test on the same local histories, without enlarging or
reordering their prime schedule. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open SheetSelection PisotSpec.AdelicSadic Filter
universe v

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (n : ℕ) {j l m : ℕ}

private theorem return_test (d : ℕ) (x : Paths (towers D d) n)
    (test : (D j).slot = 1 ∧ ChangesClass (D j).place) (fresh : Fresh D n (D j).place.val)
    (jl : j < l) (lm : l < m) (same : (D l).op = (D j).op)
    (f : MultiPrime.Lift (ordered D (towers D d) n) (n+m))
    (hf : ∀ g, adelic (level (ordered D (towers D d) n) (n+m)) f.val g =
      adelic principalFour thetaBase.val (g*(1,move (towers D d) n x))) :
    FailedReturn.{v} D (ordered D (towers D d) n) (n+m) j f
      (component (move (towers D d) n x)) := by
  let t := ordered D (towers D d) n
  let v₀ := (D j).place
  let W := move (towers D d) n x
  have eq : (D j).op = symbol v₀ false := by
    unfold Datum.op
    rw [test.1]
    rfl
  obtain ⟨first,second⟩ := repeated (towers D d) D n m x jl lm same
  change Represented t (n+m) ((D j).op * W) at first
  change Represented t (n+m) ((D j).op * ((D j).op*W)) at second
  rw [eq] at first second
  have unit := as_unit D n d (loc v₀.val) fresh x
  have delta := incoming_difference v₀ t (n+m) W test.2 unit first second f hf
  apply test_pair D t (n+m) j f
  · intro g hg
    unfold op
    rw [eq]
    exact moved_off v₀ t (n+m) W test.2 f hf g hg
  unfold op
  rw [eq]
  exact delta.2

variable {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
  (ν : History.Law) (i : ℕ) (births : Finset ℕ)

def Incoming (m j : ℕ) : Prop :=
  let t := shiftSeq D ν i births n
  let N := n+m
  let B := sectionsAt D O s k y ν i births n m
  let L := level t N
  let T := op D t N j
  ∀ x : Slots ν i births, ∃ a : IndexAt D O s k y ν i births n m,
    a.val = (x,idle D (towerSeq D ν i births) n m) ∧
    (∀ g, adelic L (B a).val g =
      adelic (level (towerSeq D ν i births) n) (population D ν i births n x).val g) ∧
    T (B a) ∈ space B ∧ T (B a) ∉ Submodule.span ℂ {B a} ∧
    FailedReturn.{v} D t N j (B a) (wordClass D (births.sup (width ν i)) n)

theorem incoming_at_horizon (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (j l m : ℕ) (jl : j < l) (lm : l < m) :
    let S := schedule (frames seed) bad
    ((S j).slot = 1 ∧ ChangesClass (S j).place) → Fresh S n (S j).place.val → (S l).op = (S j).op →
    AtHorizon.{v} O s k y ν i births n m seed bad →
    Incoming.{v} S n O s k y ν i births m j := by
  intro S test fresh same window
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (jl.trans lm)
  subst m
  let d := births.sup (width ν i)
  let t := towerSeq S ν i births
  let m := j+1+r
  let L := level (shiftSeq S ν i births n) (n+m)
  let B := sectionsAt S O s k y ν i births n m
  let key : Fibre S t n j := QuotientGroup.mk (1 : level t n)
  unfold Incoming
  intro u N Bs K T x
  let b := index ν i births x
  have all := window.1 x
  have entry := (idle_iff S t n O s k y b m).mp (all (idle S t n m))
  have heard := ((single_step S O s k y t n b j key r).2.mp
    (all (single S t n j key r))).2
  obtain ⟨a,w,ha,hw,na,nw,act,_,ind⟩ := pair_at S O s k y t n (routeAt S ν i births n)
    (index ν i births) x j r key entry heard test
  have old (g : Global ℚ) : adelic L (B a).val g = adelic (level t n) (population S ν i births n x).val g := by
    unfold B sectionsAt
    rw [evaluation,ha]
    change adelic (level t n) (population S ν i births n x).val
      (g*(1,advance S t n m (idle S t n m))) = _
    rw [idle_move,show ((1 : Arch ℚ),(1 : GroupAt)) = (1 : Global ℚ) from rfl,mul_one]
  have shift (g : Global ℚ) :
      adelic L (B w).val g = adelic L (B a).val (g*(1,(S j).op)) := by
    rw [act,old,old]
    exact identity_sheet (S j).op (population S ν i births n x).val g
  let count : ℂ := Fintype.card (Sheets L (S j).op)
  have fact : T (B a) = count • B w :=
    Subtype.ext (actual_action (S j).op (B a).val (B w).val shift)
  refine ⟨a,ha,old,?_,?_,?_⟩
  · rw [fact]
    exact (space B).smul_mem _ (Submodule.subset_span (Set.mem_range_self w))
  · rw [fact]
    intro mem
    have nz : count ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have undo := (Submodule.span ℂ {B a}).smul_mem count⁻¹ mem
    rw [inv_smul_smul₀ nz] at undo
    exact ind undo
  have h := return_test.{v} S n d (routeAt S ν i births n x) test fresh jl lm same
    (B a) (fun g => (old g).trans (congrFun (thetaTranslate_eval (move t n)
      (routeAt S ν i births n x)) g))
  unfold routeAt at h
  rw [route_class] at h
  exact h

#print axioms return_test
#print axioms incoming_at_horizon

variable {p : ℕ} [Fact p.Prime]
/-- For any fixed initial Wilson depth, the surface comparisons supply
one scheduled spin test outside the preceding places. Its repeat is on
the same schedule. The failure persists for every later horizon on a
single nested observer history. The full population's spectrum is
retained separately in AtHorizon. -/
theorem observer_return (seed : Chart A) (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place ℚ)) (start : O.seed ∈ O.domain) :
    ¬ Surface.allComparisons A torsion.basis ∨
    (∃ w, ¬ Surface.commonSpin ℚ A torsion bad w) ∨
    let S := schedule (frames seed) bad
    ∃ j l : ℕ, j < l ∧ detects bad (S j) ∧ Fresh S n (S j).place.val ∧
      (S l).op = (S j).op ∧
      ∀ᶠ K in atTop, ∀ m > l,
        let r := horizon ν i births m
        let P := through O r
        let last := receive P r (through_available O start r r le_rfl)
        let finish := event P s K last
        word P = word O ∧
        AtHorizon.{v} P s K finish ν i births n m seed bad ∧
        Incoming.{v} S n P s K finish ν i births m j := by
  rcases fresh_detection n seed torsion bad with missing|missing|⟨test,fresh,hit,again⟩
  · exact Or.inl missing
  · exact Or.inr (Or.inl missing)
  right
  right
  intro S
  obtain ⟨repeatAt,later,same⟩ := again test
  refine ⟨test,repeatAt,later,hit,fresh,same,?_⟩
  obtain ⟨constant,_,windows⟩ := observer_history.{v} O s ν i births seed bad start
  refine windows.mono ?_
  intro K all M after r P last finish
  have localWindow := all M n
  exact ⟨constant r,localWindow,incoming_at_horizon.{v} n P s K finish ν i births
    seed bad test repeatAt M later after ⟨hit.1,hit.2.1⟩ fresh same localWindow⟩

#print axioms observer_return
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest

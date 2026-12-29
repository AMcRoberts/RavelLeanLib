import research.WilsonIndependent

/-! A lower bound on the actual dimension, uniform over fully observed
histories. The independent vectors are themselves records of the same
population. No independent copies of the observer are used. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open ReturnTest
open Foundations.Substitutions.Evolution HistorySupport LorentzChart
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic Filter
universe v

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad) (t : ℕ → GroupAt) (n : ℕ)

theorem power_supply (s : GroupAt) (again : ∀ b : ℕ, ∃ j > b, (D j).op = s) (r : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ t : ℕ → GroupAt, ∀ n k : ℕ, k ≤ r → generated D t n m (s^k) := by
  induction r with
  | zero =>
    refine ⟨0,?_⟩
    intro m _ t n k h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ⟨idle D t n m,1,by rw [pow_zero,idle_move,Subgroup.coe_one,mul_one]⟩
  | succ r ih =>
    obtain ⟨M,all⟩ := ih
    obtain ⟨j,lt,eq⟩ := again M
    refine ⟨j+1,?_⟩
    intro m le t n k h
    rcases h.eq_or_lt with e|small
    · have next := push D t n (all j lt.le t n r le_rfl)
      rw [eq,← pow_succ'] at next
      rw [e]
      exact preserve D t n le next
    exact all m (lt.le.trans ((Nat.le_succ _).trans le)) t n k (Nat.le_of_lt_succ small)

theorem recorded_power {m : ℕ} {u : GroupAt} (gen : generated D t n m u)
    : ∃ w : Record D t n m, ∀ (X : Paths t n) (g : Global ℚ),
      adelic (level t n) (translated t n X).val (g*(1,advance D t n m w)) =
        adelic principalFour thetaBase.val (g*(1,u)*(1,move t n X)) := by
  obtain ⟨w,k,eq⟩ := gen
  refine ⟨w,?_⟩
  intro X g
  let B := translated t n X
  have fixed := (adelic_laws (level t n) B.val).2.1 (g*(1,advance D t n m w)) _ k.property
  have step : ((1 : Arch ℚ),u) = (1,advance D t n m w)*(1,k.val) := Prod.ext (one_mul _).symm eq
  rw [← fixed, mul_assoc,← step]
  exact congrFun (thetaTranslate_eval (move t n) X) (g*(1,u))

variable {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
  (ν : History.Law) (i : ℕ) (bs : Finset ℕ)
def IndependentRows (m r : ℕ) : Prop :=
  let B := sectionsAt D O s k y ν i bs n m
  ∃ w : Fin r → Record D (towerSeq D ν i bs) n m,
    ∃ rows : Slots ν i bs → Fin r → IndexAt D O s k y ν i bs n m,
      (∀ x h, (rows x h).val = (x,w h)) ∧ ∀ x, LinearIndependent ℂ (B ∘ rows x)

theorem rank_at (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (m r : ℕ) (v : Surface.Away ℚ seed.p.val bad) :
    let S := schedule (frames seed) bad
    let t := towerSeq S ν i bs
    2 < prime v → Fresh S n v.val →
    (∀ a : Fin r, generated S t n m ((symbol v false)^a.val)) →
    AtHorizon.{v} O s k y ν i bs n m seed bad →
    IndependentRows S n O s k y ν i bs m r := by
  intro S t odd fresh supply horizon
  let B := sectionsAt S O s k y ν i bs n m
  choose w hw using fun a : Fin r => recorded_power S t n (supply a)
  let rows : Slots ν i bs → Fin r → IndexAt S O s k y ν i bs n m := fun x a =>
    ⟨(x,w a),horizon.1 x (w a)⟩
  refine ⟨w,rows,fun _ _ => rfl,?_⟩
  intro x
  let X := routeAt S ν i bs n x
  have unit := as_unit S n (bs.sup (width ν i)) (loc v.val) fresh X
  exact independent (V := MultiPrime.Lift (shiftSeq S ν i bs n) (n+m)) v odd (move t n X) unit
    (ReturnTest.read (shiftSeq S ν i bs n) (n+m)) r (B ∘ rows x)
    (fun a g => (evaluation S O s k y t n (routeAt S ν i bs n)
      (index ν i bs) m (rows x a) g).trans (hw a X g))

theorem supply_on_history (seed : Chart A) (bad : Finset (Surface.Place ℚ)) (r : ℕ) :
    let S := schedule (frames seed) bad
    ∃ M : ℕ, ∀ m ≥ M, ∀ K : ℕ, ∀ Y : Event 3,
      AtHorizon.{v} O s K Y ν i bs n m seed bad →
      IndependentRows S n O s K Y ν i bs m r := by
  intro S
  let excluded := bad ∪ avoid S n
  obtain ⟨w,odd,_⟩ := good_place seed.p.val excluded 2
  have out := not_or.mp (mt Finset.mem_union.mpr w.property.2)
  let v₀ : Surface.Away ℚ seed.p.val bad := ⟨w.val,w.property.1,out.1⟩
  have again (b : ℕ) : ∃ j > b, (S j).op = symbol v₀ false := by
    obtain ⟨j,bj,e⟩ := repeats seed v₀ b
    refine ⟨j,bj,?_⟩
    refine (congrArg Datum.op e).trans ?_
    rfl
  obtain ⟨M,all⟩ := power_supply S _ again r
  refine ⟨M,?_⟩
  intro m hm K Y full
  exact rank_at n O s K Y ν i bs seed bad m r v₀ odd (fresh_of_out S n _ out.2)
    (fun a => all m hm _ _ _ a.isLt.le) full

#print axioms supply_on_history
#print axioms power_supply
#print axioms recorded_power
#print axioms rank_at
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective

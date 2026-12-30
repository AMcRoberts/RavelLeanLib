import research.ModularWilson
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSpinSheets
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! Wilson readings on indexed spin sheets. The two-by-two chart is the
restriction of the actual shear to one symplectic coordinate pair. Its
Weierstrass model retains the marking, including the choice of coordinates. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open Filter Topology _root_.YangMills NumberField
open scoped Classical NumberField.AdeleRing
noncomputable section
variable {A : Surface.Variety} (M : Model A) {bad : Finset Place} (v : PointCounts.Site bad)

section Chart
open SpinSheets

abbrev FieldAt := (loc v.val).adicCompletion ℚ

def shearCoordinate (i : ℕ) : FieldAt v :=
  (standard 𝔸ᶠ[ℚ] (rep v.val i).val).val (.inr 0) (.inl 0) (loc v.val)

theorem shear_exact (i : ℕ) : shearCoordinate v i = πv v.val ^ depth v.val i := by
  change lower (entry v.val i) (.inr 0) (.inl 0) (loc v.val) = _
  rw [SpinSheets.lower,Matrix.fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,mul_one,entry_local]

theorem shear_injective : Function.Injective (shearCoordinate v) := by
  intro i j same
  rw [shear_exact,shear_exact] at same
  have e := congrArg (fun a : FieldAt v => Valued.v a) same
  rw [val_pow,val_pow] at e
  have h : (depth v.val i : ℤ) = depth v.val j :=
    neg_injective (WithZero.exp_injective e)
  exact Nat.add_left_cancel (Int.ofNat_injective h)

def markedCurve (E : WeierstrassCurve (FieldAt v)) (i : ℕ) :=
  (⟨1,0,shearCoordinate v i,0⟩ : WeierstrassCurve.VariableChange (FieldAt v)) • E

theorem marked_curve_law (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (i : ℕ) :
    (markedCurve v E i).IsElliptic ∧ (markedCurve v E i).Δ = E.Δ ∧
      ((markedCurve v E i).a₁ - E.a₁) / 2 = shearCoordinate v i := by
  have : CharZero (FieldAt v) := charZero_of_injective_algebraMap (algebraMap ℚ (FieldAt v)).injective
  unfold markedCurve
  refine ⟨inferInstance,?_,?_⟩
  · simp [WeierstrassCurve.variableChange_Δ]
  rw [WeierstrassCurve.variableChange_a₁]
  simp only [inv_one,Units.val_one,one_mul,add_sub_cancel_left]
  rw [mul_comm,mul_div_cancel_right₀ _ (by norm_num : (2:FieldAt v) ≠ 0)]

def markedIndex (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (n : ℕ) :
    Fin n ↪ WeierstrassCurve (FieldAt v) where
  toFun i := markedCurve v E i.val
  inj' := by
    intro i j eq
    change markedCurve v E i.val = markedCurve v E j.val at eq
    apply Fin.ext
    apply shear_injective v
    rw [← (marked_curve_law v E i.val).2.2,← (marked_curve_law v E j.val).2.2,eq]

theorem chart_equivalence (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (n : ℕ) :
    ∃ e : Set.range (embed v n) ≃ Set.range (markedIndex v E n), ∀ i : Fin n,
      (e ⟨embed v n i,Set.mem_range_self i⟩).val = markedCurve v E i.val := by
  let a := Equiv.ofInjective (embed v n) (embed v n).injective
  let b := Equiv.ofInjective (markedIndex v E n) (markedIndex v E n).injective
  refine ⟨a.symm.trans b,fun i => ?_⟩
  change (b (a.symm (a i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end Chart

def incoming (k : ℕ) (i : Fin (k+1)) : FiniteG :=
  (SpinSheets.rep v.val i.val).val * SpinSheets.tower v (k+1)

def amplitude (k : ℕ) (i : Fin (k+1)) := globalProfile M bad (incoming v k i)

theorem amplitude_ne (k : ℕ) (i : Fin (k+1)) : amplitude M v k i ≠ 0 :=
  profile_ne_zero M bad _

theorem indexed (k : ℕ) :
    Function.Injective (fun i : Fin (k+1) => (QuotientGroup.mk (incoming v k i) :
      FiniteG ⧸ principalFour)) := by
  intro i j eq
  apply (SpinSheets.embed v (k+1)).injective
  apply column_injective
  change column principalFour _ (QuotientGroup.mk (SpinSheets.rep v.val i.val)) =
    column principalFour _ (QuotientGroup.mk (SpinSheets.rep v.val j.val))
  rw [column_eq,column_eq]
  exact eq

theorem matrix_rank (k : ℕ) :
    (Matrix.diagonal (amplitude M v k)).rank = k+1 := by
  rw [Matrix.rank_diagonal]
  let e : {i // amplitude M v k i ≠ 0} ≃ Fin (k+1) :=
    ⟨Subtype.val,fun i => ⟨i,amplitude_ne M v k i⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

variable (g : GaugeGroup) (s : ℝ)

def encode (k : ℕ) (x : Fine.RowsAt g s k) : Fine.RowsAt g s k :=
  fun i a u => amplitude M v k i * x i a u

def decode (k : ℕ) (x : Fine.RowsAt g s k) : Fine.RowsAt g s k :=
  fun i a u => x i a u / amplitude M v k i

def rowEquiv (k : ℕ) : Fine.RowsAt g s k ≃ Fine.RowsAt g s k where
  toFun := encode M v g s k
  invFun := decode M v g s k
  left_inv x := by
    funext i a u
    exact mul_div_cancel_left₀ _ (amplitude_ne M v k i)
  right_inv x := by
    funext i a u
    exact mul_div_cancel₀ _ (amplitude_ne M v k i)

def downRows (k : ℕ) (y : Fine.RowsAt g s (k+1)) : Fine.RowsAt g s k :=
  fun i a u => amplitude M v k i * (y i.castSucc a u / amplitude M v (k+1) i.castSucc)

theorem down_encode (k : ℕ) (x : Fine.RowsAt g s (k+1)) :
    downRows M v g s k (encode M v g s (k+1) x) =
      encode M v g s k (fun i => x i.castSucc) := by
  funext i a u
  rw [downRows,encode,mul_div_cancel_left₀ _ (amplitude_ne M v (k+1) i.castSucc)]
  rfl

abbrev SheetLevel (k : ℕ) : Type :=
  ↥(Set.range (fun x : Fine.Level g s k => encode M v g s k x.val))

def compile (k : ℕ) : Fine.Level g s k ≃ SheetLevel M v g s k :=
  Equiv.ofInjective _ (fun _ _ h => Subtype.ext ((rowEquiv M v g s k).injective h))

def down (k : ℕ) (y : SheetLevel M v g s (k+1)) : SheetLevel M v g s k :=
  ⟨downRows M v g s k y.val,by
    obtain ⟨x,eq⟩ := y.property
    exact ⟨Fine.forgetGrid g s k x,by rw [← eq,down_encode]; rfl⟩⟩

theorem compile_down (k : ℕ) (x : Fine.Level g s (k+1)) :
    down M v g s k (compile M v g s (k+1) x) =
      compile M v g s k (Fine.forgetGrid g s k x) :=
  Subtype.ext (down_encode M v g s k x.val)

def historyEquiv : Thread (Fine.forgetGrid g s) ≃ Thread (down M v g s) where
  toFun x := ⟨fun n => compile M v g s n (x.val n),fun n => by
    rw [compile_down,x.property]⟩
  invFun y := ⟨fun n => (compile M v g s n).symm (y.val n),fun n => by
    apply (compile M v g s n).injective
    rw [← compile_down,Equiv.apply_symm_apply,y.property,Equiv.apply_symm_apply]⟩
  left_inv x := Subtype.ext (funext fun n => (compile M v g s n).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun n => (compile M v g s n).apply_symm_apply _)

theorem wilson_equivalence (hs : 0 < s) :
    (∀ k : ℕ, Function.Injective (fun i : Fin (k+1) =>
      (QuotientGroup.mk (incoming v k i) : FiniteG ⧸ principalFour)) ∧
      (Matrix.diagonal (amplitude M v k)).rank = k+1 ∧
      Function.Bijective (encode M v g s k) ∧
      ∀ x : Fine.Level g s (k+1), down M v g s k (compile M v g s (k+1) x) =
        compile M v g s k (Fine.forgetGrid g s k x)) ∧
    CompleteSurvival.{0,0} (down M v g s) ∧
    ∃! y : Thread (down M v g s),
      Fine.FullReadings g s ((historyEquiv M v g s).symm y) ∧
      ∀ k (i : Fin (k+1)), let z := gridIndex.symm i.val
        ∀ a u, (y.val k).val i a u / amplitude M v k i =
          (family g s).finiteMoment z.2.1 z.2.2 a u := by
  let e := historyEquiv M v g s
  let : ∀ n, Finite (SheetLevel M v g s n) := fun n => by
    have : Subsingleton (Fine.Level g s n) := Fine.uniqueLevel g s hs n
    exact Finite.of_injective (compile M v g s n).symm (compile M v g s n).symm.injective
  obtain ⟨survival,_⟩ := complete_survival.{0,0} (down M v g s)
  obtain ⟨x,full,unique⟩ := Fine.fullReadings g s hs
  refine ⟨fun k => ⟨indexed v k,matrix_rank M v k,(rowEquiv M v g s k).bijective,
      compile_down M v g s k⟩,survival,e x,⟨?_,?_⟩,?_⟩
  · exact (e.symm_apply_apply x).symm ▸ full
  · intro k i z a u
    exact (mul_div_cancel_left₀ ((x.val k).val i a u) (amplitude_ne M v k i)).trans
      (Fine.level_exact g s hs (x.val k) i a u)
  intro y good
  exact (e.symm_apply_eq.mp (unique (e.symm y) good.1))

#print axioms chart_equivalence
#print axioms wilson_equivalence
end
end Foundations.Logic.Survival.ExactWilson.Modular

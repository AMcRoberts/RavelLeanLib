import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSpinSheets
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceContinuity
import Foundations.NumberTheory.AbelianSurfaces.ATG.Layer
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! **Wilson Equivalence Principles on Indexed Spin Sheets**
(Pure ATG + Finite Survival + DVR Linear Algebra; zero `research.*`, zero `MeasureTheory`,
zero `YangMills`, zero `Real`):

1. `chart_equivalence`: at any good place `v : Site bad`, the lower symplectic shear coordinate
   `shearCoordinate v i = π_v^{depth v i}` is injective and embeds indexed spin sheets into
   marked Weierstrass curves preserving discriminant `Δ`.
2. `indexed` and `indexed_integral`: incoming representatives `incoming v k i` stay strictly
   separated modulo `principalFour` and modulo `Places.integralLevel ℚ`.
3. `wilson_equivalence`: for any finite inverse system `(Level, forget)` of `ℂ`-linear row tables
   `Fin (k + 1) → Row k`, diagonal profile encoding `encode` by nonzero `amplitude` weights has
   full rank `k + 1`, is bijective (`rowEquiv`), commutes with restriction (`compile_down`),
   preserves `CompleteSurvival.{0,0}`, and transports unique threads (`historyEquiv`).
4. `row_hecke`: right Hecke operators `heckeElement ℚ 1 bad t` at level `Places.integralLevel ℚ`
   act on every left-translated row `rowAt M v k x i b` by `PointCounts.target M bad t`. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence

open Foundations.Logic.Survival
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open NumberField IsDedekindDomain Matrix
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
  rw [SpinSheets.lower, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one, entry_local]

theorem shear_injective : Function.Injective (shearCoordinate v) := by
  intro i j same
  rw [shear_exact, shear_exact] at same
  have e := congrArg (fun a : FieldAt v => Valued.v a) same
  rw [val_pow, val_pow] at e
  have h : (depth v.val i : ℤ) = depth v.val j :=
    neg_injective (WithZero.exp_injective e)
  exact Nat.add_left_cancel (Int.ofNat_injective h)

def markedCurve (E : WeierstrassCurve (FieldAt v)) (i : ℕ) :=
  (⟨1, 0, shearCoordinate v i, 0⟩ : WeierstrassCurve.VariableChange (FieldAt v)) • E

theorem marked_curve_law (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (i : ℕ) :
    (markedCurve v E i).IsElliptic ∧ (markedCurve v E i).Δ = E.Δ ∧
      ((markedCurve v E i).a₁ - E.a₁) / 2 = shearCoordinate v i := by
  have : CharZero (FieldAt v) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (FieldAt v)).injective
  unfold markedCurve
  refine ⟨inferInstance, ?_, ?_⟩
  · simp [WeierstrassCurve.variableChange_Δ]
  rw [WeierstrassCurve.variableChange_a₁]
  simp only [inv_one, Units.val_one, one_mul, add_sub_cancel_left]
  rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : FieldAt v) ≠ 0)]

def markedIndex (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (n : ℕ) :
    Fin n ↪ WeierstrassCurve (FieldAt v) where
  toFun i := markedCurve v E i.val
  inj' := by
    intro i j eq
    change markedCurve v E i.val = markedCurve v E j.val at eq
    apply Fin.ext
    apply shear_injective v
    rw [← (marked_curve_law v E i.val).2.2, ← (marked_curve_law v E j.val).2.2, eq]

theorem chart_equivalence (E : WeierstrassCurve (FieldAt v)) [E.IsElliptic] (n : ℕ) :
    ∃ e : Set.range (embed v n) ≃ Set.range (markedIndex v E n), ∀ i : Fin n,
      (e ⟨embed v n i, Set.mem_range_self i⟩).val = markedCurve v E i.val := by
  let a := Equiv.ofInjective (embed v n) (embed v n).injective
  let b := Equiv.ofInjective (markedIndex v E n) (markedIndex v E n).injective
  refine ⟨a.symm.trans b, fun i => ?_⟩
  change (b (a.symm (a i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end Chart

def incoming (k : ℕ) (i : Fin (k + 1)) : FiniteG :=
  (SpinSheets.rep v.val i.val).val * SpinSheets.tower v (k + 1)

def amplitude (k : ℕ) (i : Fin (k + 1)) : ℂ := globalProfile M bad (incoming v k i)

theorem amplitude_ne (k : ℕ) (i : Fin (k + 1)) : amplitude M v k i ≠ 0 :=
  profile_ne_zero M bad _

theorem indexed (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) => (QuotientGroup.mk (incoming v k i) :
      FiniteG ⧸ principalFour)) := by
  intro i j eq
  apply (SpinSheets.embed v (k + 1)).injective
  apply column_injective
  change column principalFour _ (QuotientGroup.mk (SpinSheets.rep v.val i.val)) =
    column principalFour _ (QuotientGroup.mk (SpinSheets.rep v.val j.val))
  rw [column_eq, column_eq]
  exact eq

section IntegralSeparation
open SpinSheets

private theorem integral_separation (k : ℕ) (i j : Fin (k + 1)) (hij : i < j)
    (eq : (QuotientGroup.mk (incoming v k i) : FiniteG ⧸ Places.integralLevel ℚ) =
      QuotientGroup.mk (incoming v k j)) : False := by
  let t := tower v (k + 1)
  let x := (rep v.val i.val).val
  let y := (rep v.val j.val).val
  let h := (incoming v k i)⁻¹ * incoming v k j
  have mem : h ∈ Places.integralLevel ℚ := QuotientGroup.eq.mp eq
  have rel : (x⁻¹ * y) * t = t * h := by
    change x⁻¹ * y * t = t * ((x * t)⁻¹ * (y * t))
    simp only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  let a := (standard 𝔸ᶠ[ℚ] h).val (.inr 0) (.inl 0)
  have mat := congrArg (fun z => (standard 𝔸ᶠ[ℚ] z).val (.inr 0) (.inl 0)) rel
  change (standard 𝔸ᶠ[ℚ] (x⁻¹ * y * t)).val (.inr 0) (.inl 0) =
    (standard 𝔸ᶠ[ℚ] (t * h)).val (.inr 0) (.inl 0) at mat
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul] at mat
  change ((standard 𝔸ᶠ[ℚ] ((shear (entry v.val i.val))⁻¹ * shear (entry v.val j.val))).val *
    (standard 𝔸ᶠ[ℚ] (tower v (k + 1))).val) (.inr 0) (.inl 0) =
    ((standard 𝔸ᶠ[ℚ] (tower v (k + 1))).val * (standard 𝔸ᶠ[ℚ] h).val) (.inr 0) (.inl 0) at mat
  rw [shear_sub, spin_matrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at mat
  have clean : entry v.val j.val - entry v.val i.val =
      (localUniformizer ℚ v.val).val ^ depth v.val (k + 1) * a := by
    simpa [SpinSheets.lower, a] using mat
  have cap : Valued.v (a (loc v.val)) ≤ 1 := mem.1 _ _ (loc v.val)
  have ev := congrArg (fun u : 𝔸ᶠ[ℚ] => u (loc v.val)) clean
  change entry v.val j.val (loc v.val) - entry v.val i.val (loc v.val) =
    πv v.val ^ depth v.val (k + 1) * a (loc v.val) at ev
  have lt {d e : ℕ} (de : d < e) :
      WithZero.exp (-(depth v.val e : ℤ)) < WithZero.exp (-(depth v.val d : ℤ)) :=
    WithZero.exp_lt_exp.mpr (neg_lt_neg (Int.ofNat_lt.mpr (Nat.add_lt_add_left de _)))
  rw [entry_local, entry_local] at ev
  have cmp := congrArg (fun z : FieldAt v => Valued.v z) ev
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [val_pow, val_pow]; exact lt hij),
    map_mul, val_pow, val_pow] at cmp
  exact (lt i.isLt).not_ge (cmp.trans_le (mul_le_of_le_one_right zero_le cap))

theorem indexed_integral (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) => (QuotientGroup.mk (incoming v k i) :
      FiniteG ⧸ Places.integralLevel ℚ)) := by
  intro i j eq
  rcases lt_trichotomy i j with lt | e | gt
  · exact (integral_separation v k i j lt eq).elim
  · exact e
  · exact (integral_separation v k j i gt eq.symm).elim

end IntegralSeparation

theorem matrix_rank (k : ℕ) :
    (Matrix.diagonal (amplitude M v k)).rank = k + 1 := by
  rw [Matrix.rank_diagonal]
  let e : {i // amplitude M v k i ≠ 0} ≃ Fin (k + 1) :=
    ⟨Subtype.val, fun i => ⟨i, amplitude_ne M v k i⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

section LinearEncoding

variable (Row : Type) [AddCommGroup Row] [Module ℂ Row]

/-- Diagonal profile encoding of a `(k + 1)`-row cut array by `amplitude M v k`. -/
def encode (k : ℕ) (x : Fin (k + 1) → Row) : Fin (k + 1) → Row :=
  fun i => amplitude M v k i • x i

def decode (k : ℕ) (x : Fin (k + 1) → Row) : Fin (k + 1) → Row :=
  fun i => (amplitude M v k i)⁻¹ • x i

def rowEquiv (k : ℕ) : (Fin (k + 1) → Row) ≃ (Fin (k + 1) → Row) where
  toFun := encode M v Row k
  invFun := decode M v Row k
  left_inv x := by
    funext i
    simp [encode, decode, inv_smul_smul₀ (amplitude_ne M v k i)]
  right_inv x := by
    funext i
    simp [encode, decode, smul_inv_smul₀ (amplitude_ne M v k i)]

def downRows (k : ℕ) (y : Fin (k + 2) → Row) : Fin (k + 1) → Row :=
  fun i => (amplitude M v k i * (amplitude M v (k + 1) i.castSucc)⁻¹) • y i.castSucc

theorem down_encode (k : ℕ) (x : Fin (k + 2) → Row) :
    downRows M v Row k (encode M v Row (k + 1) x) =
      encode M v Row k (fun i => x i.castSucc) := by
  funext i
  rw [downRows, encode, smul_smul, mul_assoc,
    inv_mul_cancel₀ (amplitude_ne M v (k + 1) i.castSucc), mul_one]
  rfl

/-- General finite-survival carrier bridge: any finite inverse system `(Level, forgetLevel)`
whose levels embed injectively into row arrays `Fin (k + 1) → Row` lifts losslessly across
`encode` / `downRows` into a `CompleteSurvival` system `down`. -/
structure RowSystem (Row : Type) where
  Level : ℕ → Type
  forgetLevel : ∀ k, Level (k + 1) → Level k
  toRows : ∀ k, Level k → (Fin (k + 1) → Row)
  toRows_inj : ∀ k, Function.Injective (toRows k)
  toRows_forget : ∀ k (x : Level (k + 1)) (i : Fin (k + 1)),
    toRows k (forgetLevel k x) i = toRows (k + 1) x i.castSucc

variable {Row} (S : RowSystem Row)

abbrev SheetLevel (k : ℕ) : Type :=
  ↥(Set.range (fun x : S.Level k => encode M v Row k (S.toRows k x)))

def compile (k : ℕ) : S.Level k ≃ SheetLevel M v S k :=
  Equiv.ofInjective _ (fun _ _ h => S.toRows_inj k ((rowEquiv M v Row k).injective h))

def down (k : ℕ) (y : SheetLevel M v S (k + 1)) : SheetLevel M v S k :=
  ⟨downRows M v Row k y.val, by
    obtain ⟨x, eq⟩ := y.property
    refine ⟨S.forgetLevel k x, ?_⟩
    dsimp only
    rw [← eq, down_encode]
    exact congrArg (encode M v Row k) (funext fun i => S.toRows_forget k x i)⟩

theorem compile_down (k : ℕ) (x : S.Level (k + 1)) :
    down M v S k (compile M v S (k + 1) x) =
      compile M v S k (S.forgetLevel k x) := by
  apply Subtype.ext
  change downRows M v Row k (encode M v Row (k + 1) (S.toRows (k + 1) x)) =
    encode M v Row k (S.toRows k (S.forgetLevel k x))
  rw [down_encode]
  congr 1; funext i
  exact (S.toRows_forget k x i).symm

def historyEquiv : Thread S.forgetLevel ≃ Thread (down M v S) where
  toFun x := ⟨fun n => compile M v S n (x.val n), fun n => by
    rw [compile_down, x.property]⟩
  invFun y := ⟨fun n => (compile M v S n).symm (y.val n), fun n => by
    apply (compile M v S n).injective
    rw [← compile_down, Equiv.apply_symm_apply, y.property, Equiv.apply_symm_apply]⟩
  left_inv x := Subtype.ext (funext fun n => (compile M v S n).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun n => (compile M v S n).apply_symm_apply _)

theorem wilson_equivalence [finiteLevel : ∀ k, Finite (S.Level k)] :
    (∀ k : ℕ, Function.Injective (fun i : Fin (k + 1) =>
      (QuotientGroup.mk (incoming v k i) : FiniteG ⧸ Places.integralLevel ℚ)) ∧
      (Matrix.diagonal (amplitude M v k)).rank = k + 1 ∧
      Function.Bijective (encode M v Row k) ∧
      ∀ x : S.Level (k + 1), down M v S k (compile M v S (k + 1) x) =
        compile M v S k (S.forgetLevel k x)) ∧
    CompleteSurvival.{0, 0} (down M v S) ∧
    ((∃! _x : Thread S.forgetLevel, True) → ∃! _y : Thread (down M v S), True) := by
  let _ : ∀ k, Finite (SheetLevel M v S k) := fun k =>
    letI := finiteLevel k
    Finite.of_injective (compile M v S k).symm (compile M v S k).symm.injective
  obtain ⟨survival, _⟩ := complete_survival.{0, 0} (down M v S)
  refine ⟨fun k => ⟨indexed_integral v k, matrix_rank M v k, (rowEquiv M v Row k).bijective,
      compile_down M v S k⟩, survival, ?_⟩
  rintro ⟨x, _, ux⟩
  let e := historyEquiv M v S
  refine ⟨e x, trivial, fun y _ => ?_⟩
  exact e.symm_apply_eq.mp (ux (e.symm y) trivial)

end LinearEncoding

section HeckeAction

/-- Left translation by `incoming v k i` transports `globalProfile` across every right Hecke
operator `heckeElement ℚ 1 bad t` at level `Places.integralLevel ℚ`. -/
def rowAt {Row : Type} [AddCommGroup Row] [Module ℂ Row]
    (k : ℕ) (x : Fin (k + 1) → Row) (i : Fin (k + 1)) (b : FiniteG) : Row :=
  globalProfile M bad (incoming v k i * b) • x i

theorem row_identity {Row : Type} [AddCommGroup Row] [Module ℂ Row]
    (k : ℕ) (x : Fin (k + 1) → Row) (i : Fin (k + 1)) :
    rowAt M v k x i 1 = encode M v Row k x i := by
  rw [rowAt, mul_one]; rfl

theorem row_hecke {Row : Type} [AddCommGroup Row] [Module ℂ Row]
    (k : ℕ) (x : Fin (k + 1) → Row) (i : Fin (k + 1)) (b : FiniteG) (t : Test bad) :
    let K := Places.integralLevel ℚ
    letI : ∀ g, Fintype (Sheets K g) :=
      fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
    (∑ r : Sheets K (heckeElement ℚ 1 bad t),
      rowAt M v k x i (b * stepAt K (heckeElement ℚ 1 bad t) r)) =
      PointCounts.target M bad t • rowAt M v k x i b := by
  intro K
  let _ : ∀ g, Fintype (Sheets K g) :=
    fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
  have heig : (∑ r : Sheets K (heckeElement ℚ 1 bad t),
      globalProfile M bad ((incoming v k i * b) * stepAt K (heckeElement ℚ 1 bad t) r)) =
      PointCounts.target M bad t * globalProfile M bad (incoming v k i * b) := by
    have hp := (globalProfile_finiteProfile M bad).2.2 t (incoming v k i * b)
    rw [← step_eq_move K (heckeElement ℚ 1 bad)] at hp
    exact hp
  simp only [rowAt, ← mul_assoc, ← Finset.sum_smul]
  rw [heig, mul_smul]

end HeckeAction

#print axioms chart_equivalence
#print axioms indexed_integral
#print axioms wilson_equivalence
#print axioms row_hecke
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence

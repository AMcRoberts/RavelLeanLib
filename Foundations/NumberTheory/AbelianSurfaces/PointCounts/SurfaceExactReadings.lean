import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePointCounts
import Foundations.Logic.FiniteSurvivalComplete
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpin

/-! Read a reciprocal quartic from the two surface point counts.
The finite equations are evaluated before division. In particular
a prime dividing the common denominator is still tested. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory Scalar.Betti Foundations.Logic.Survival
open scoped Classical
noncomputable section

structure Counts where
  q : ℕ
  one : ℕ
  two : ℕ
  size : 0 < q
  pointed : 0 < one

def counts {A : Over (base ℚ)} (M : Model A) (K : Type) [Field K] [Finite K] : Counts :=
  letI : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  ⟨Nat.card K,count M K,count M (FiniteField.Extension K (ringChar K) 2),
    Nat.card_pos,count_pos M K⟩

namespace Counts
variable (C : Counts)

def factor : ℕ := 2 * (C.q + 1) * C.one
def scale : ℕ := C.q^2 * C.factor
def pivot : ℕ := C.q^3 * C.factor

theorem factor_pos : 0 < C.factor :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) C.pointed

theorem scale_pos : 0 < C.scale := Nat.mul_pos (pow_pos C.size _) C.factor_pos

theorem pivot_pos : 0 < C.pivot := Nat.mul_pos (pow_pos C.size _) C.factor_pos

def numerators : Fin 3 → ℤ :=
  let q : ℤ := C.q
  let n : ℤ := C.one
  let u : ℤ := C.two - n^2
  let b := C.factor * (n - 1 - q^2) + (q+1)*u
  ![(C.factor : ℤ),q^2*u,q*b-(q^2+1)*C.factor]

def value (j : Fin 3) : ℂ := (C.numerators j : ℂ) / C.scale

def middle {R : Type} [CommRing R] (x : Fin 3 → R) :=
  (C.q : R) * x 2 + ((C.q : R)^3 + C.q) * x 0

/-- The second count is the product of the two opposite evaluations.
The first count multiplies the negative evaluation, avoiding division. -/
def Equations {R : Type} [CommRing R] (d : R) (x : Fin 3 → R) : Prop :=
  (C.q : R)^2 * x 0 = d ∧
  C.middle x - (C.q + 1 : R) * x 1 = ((C.one : R) - 1 - (C.q : R)^2) * d ∧
  (C.one : R) * (C.middle x + (C.q + 1 : R) * x 1) =
    ((C.two : R) - C.one * (1 + (C.q : R)^2)) * d

theorem solved (R : Type) [CommRing R] :
    C.Equations (C.scale : R) (fun i => (C.numerators i : R)) := by
  unfold Equations middle numerators scale factor
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  constructor
  · ring
  constructor <;> ring

theorem forced {R : Type} [CommRing R] {x y : Fin 3 → R} {d : R}
    (hx : C.Equations d x) (hy : C.Equations d y) (j : Fin 3) :
    (C.pivot : R) * (x j - y j) = 0 := by
  let q : R := C.q
  let n : R := C.one
  let z := x 0 - y 0
  let a := x 1 - y 1
  let b := x 2 - y 2
  let u := C.middle x - C.middle y
  have hz : q^2*z = 0 := by
    rw [show q^2*z = (C.q : R)^2*x 0 - (C.q : R)^2*y 0 from mul_sub _ _ _,hx.1,hy.1,sub_self]
  have neg : u - (q+1)*a = 0 := by
    rw [show u - (q+1)*a = (C.middle x - (q+1)*x 1) - (C.middle y - (q+1)*y 1) by
      unfold u a; ring]
    exact sub_eq_zero.mpr (hx.2.1.trans hy.2.1.symm)
  have pos : n*(u+(q+1)*a) = 0 := by
    rw [show n*(u+(q+1)*a) = n*(C.middle x + (q+1)*x 1) - n*(C.middle y + (q+1)*y 1) by
      unfold u a; ring]
    exact sub_eq_zero.mpr (hx.2.2.trans hy.2.2.symm)
  have ha : (C.factor : R)*a = 0 := by
    calc
      _ = n*(u+(q+1)*a) - n*(u-(q+1)*a) := by unfold factor; push_cast; unfold n q; ring
      _ = 0 := by rw [pos,neg,mul_zero,sub_zero]
  have hp : (C.pivot : R) = q^3 * C.factor := by rw [pivot,Nat.cast_mul,Nat.cast_pow]
  rw [hp]
  fin_cases j
  · change q^3 * C.factor * z = 0
    rw [show q^3 * C.factor * z = q * C.factor * (q^2*z) by ring,hz,mul_zero]
  · change q^3 * C.factor * a = 0
    rw [mul_assoc,ha,mul_zero]
  change q^3 * C.factor * b = 0
  calc
    _ = q^2 * (C.factor : R)*(u-(q+1)*a) + q^2*(q+1)*(C.factor*a) -
        C.factor*(q^3+q)*(q^2*z) := by
      unfold u middle a z b q
      ring
    _ = 0 := by rw [neg,ha,hz,mul_zero,mul_zero,mul_zero,add_zero,sub_zero]

theorem value_equations : C.Equations (1 : ℂ) C.value := by
  have hs : (C.scale : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.scale_pos.ne'
  obtain ⟨a,b,c⟩ := C.solved ℂ
  unfold middle at b c
  unfold Equations middle value
  rw [mul_one,mul_one,← mul_div_assoc,a,div_self hs]
  simp only [← mul_div_assoc,← add_div,← sub_div,b,c,mul_div_cancel_right₀ _ hs, true_and]

theorem central : C.value 0 = ((C.q : ℂ)^2)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact C.value_equations.1)

theorem recover (x : Fin 3 → ℂ) :
    C.Equations 1 x ↔ x = C.value := by
  refine ⟨fun h => funext fun i => ?_,fun h => h.symm ▸ C.value_equations⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp (C.forced h C.value_equations i)).resolve_left
    (Nat.cast_ne_zero.mpr C.pivot_pos.ne'))

/-- Recover the two counts by evaluating the same spin polynomial at
opposite arguments. No division by the point count occurs here. -/
def polynomial (x : Fin 3 → ℂ) (u : ℂ) :=
  reciprocalSpin (C.q : ℂ) (x 0) (x 1) (x 2) u

theorem point_identities (x : Fin 3 → ℂ) :
    (x 0 = ((C.q : ℂ)^2)⁻¹ ∧ C.polynomial x 1 = C.one ∧
      C.polynomial x 1 * C.polynomial x (-1) = C.two) ↔ x = C.value := by
  have hq : (C.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.size.ne'
  have read (h : x 0 = ((C.q : ℂ)^2)⁻¹) :
      C.polynomial x 1 = 1 + (C.q : ℂ)^2 + (C.middle x - (C.q + 1 : ℂ)*x 1) ∧
      C.polynomial x (-1) = 1 + (C.q : ℂ)^2 + (C.middle x + (C.q + 1 : ℂ)*x 1) := by
    unfold polynomial reciprocalSpin middle
    rw [h]
    constructor <;> field_simp <;> ring
  rw [← C.recover x]
  constructor
  · rintro ⟨cent,atOne,prod⟩
    obtain ⟨e,f⟩ := read cent
    rw [atOne,f,mul_add] at prod
    rw [e] at atOne
    refine ⟨by rw [cent,mul_inv_cancel₀ (pow_ne_zero _ hq)],?_,?_⟩
    · rw [mul_one,← atOne]
      ring
    rw [mul_one,← prod]
    ring
  rintro ⟨a,b,c⟩
  have cent := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact a :
    x 0 * (C.q : ℂ)^2 = 1)
  obtain ⟨e,f⟩ := read cent
  have one : C.polynomial x 1 = C.one := by rw [e,b]; ring
  refine ⟨cent,one,?_⟩
  rw [one,f,mul_add,c]
  ring

def modulus (n : ℕ) := n.factorial * C.pivot^n

instance nonzero_modulus (n : ℕ) : NeZero (C.modulus n) :=
  ⟨(Nat.mul_pos (Nat.factorial_pos n) (pow_pos C.pivot_pos n)).ne'⟩

theorem covers_modulus (b : ℕ) (hb : 0 < b) : b ∣ C.modulus b :=
  dvd_mul_of_dvd_left (Nat.dvd_factorial hb le_rfl) _

theorem step_dvd (n : ℕ) : C.pivot * C.modulus n ∣ C.modulus (n+1) := by
  refine ⟨n+1,?_⟩
  rw [modulus,modulus,Nat.factorial_succ,pow_succ]
  ring

theorem divides (n : ℕ) : C.modulus n ∣ C.modulus (n+1) :=
  (dvd_mul_left _ _).trans (C.step_dvd n)

def Level (n : ℕ) := {x : Fin 3 → ZMod (C.modulus n) // C.Equations (C.scale : ZMod (C.modulus n)) x}

instance finite_level (n : ℕ) : Finite (C.Level n) := by
  unfold Level
  infer_instance

def witness (n : ℕ) : C.Level n :=
  ⟨fun i => C.numerators i,C.solved _⟩

def restrict (n : ℕ) (x : C.Level (n+1)) : C.Level n := by
  let f := ZMod.castHom (C.divides n) (ZMod (C.modulus n))
  refine ⟨f ∘ x.val,?_⟩
  obtain ⟨a,b,c⟩ := x.property
  unfold Equations middle
  unfold middle at b c
  exact ⟨by simpa using congrArg f a,by simpa using congrArg f b,by simpa using congrArg f c⟩

private theorem descend {a b c : ℕ} [NeZero b] (pos : 0 < c) (le : a ∣ b) (big : c*a ∣ b)
    {x : ZMod b} (kill : c*x = 0) : ZMod.castHom le (ZMod a) x = 0 := by
  have dz : b ∣ c*x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,kill]
  have div : a ∣ x.val := Nat.dvd_of_mul_dvd_mul_left pos (big.trans dz)
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr div

theorem one_step (n : ℕ) (x : C.Level (n+1)) : C.restrict n x = C.witness n := by
  apply Subtype.ext
  funext j
  let f := ZMod.castHom (C.divides n) (ZMod (C.modulus n))
  have zero := descend C.pivot_pos (C.divides n) (C.step_dvd n)
    (C.forced x.property (C.solved _) j)
  rw [map_sub,map_intCast] at zero
  exact sub_eq_zero.mp zero

theorem all_levels :
    CompleteSurvival.{0,0} C.restrict ∧
    (∃! h : Thread C.restrict, ∀ n, h.val n = C.witness n) ∧
    ∀ n, stableImage C.restrict n = {C.witness n} := by
  obtain ⟨full,_⟩ := complete_survival.{0,0} C.restrict
  obtain ⟨h⟩ := full.existence.mpr (fun n => ⟨C.witness n⟩)
  have eq (b : Thread C.restrict) (n : ℕ) : b.val n = C.witness n :=
    (b.property n).symm.trans (C.one_step n _)
  refine ⟨full,⟨h,eq h,fun b _ => Subtype.ext (funext fun n =>
    (eq b n).trans (eq h n).symm)⟩,?_⟩
  intro n
  ext x
  rw [← full.extension,Set.mem_singleton_iff]
  exact ⟨fun ⟨b,e⟩ => e.symm.trans (eq b n),fun e => ⟨h,(eq h n).trans e.symm⟩⟩

theorem every_modulus (b : ℕ) (hb : 0 < b) (h : Thread C.restrict) (j : Fin 3) :
    ZMod.castHom (C.covers_modulus b hb) (ZMod b) ((h.val b).val j) =
      (C.numerators j : ZMod b) := by
  rw [← h.property b,C.one_step]
  exact map_intCast _ _

#print axioms point_identities
#print axioms every_modulus
#print axioms covers_modulus
#print axioms one_step
#print axioms all_levels

#print axioms solved
#print axioms forced
#print axioms recover
end Counts
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts

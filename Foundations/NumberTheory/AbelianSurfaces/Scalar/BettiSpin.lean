/- Ravel Project, various models
Exact scalar and unitarily normalized spin factors, ncs:native-classical.
The Hecke readings are ordered T₀,T₁,T₂. -/
import Foundations.NumberTheory.AbelianSurfaces.Local
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

variable {K : Type} [Field K]

def fullSpin (q a b c X : K) :=
  X^4 - b*X^3 + (q*c+(q^3+q)*a)*X^2 - q^3*a*b*X + q^6*a^2

def normalizedSpin (q a b c X : K) :=
  X^4 - b/a*X^3 + (q*c/a^2+(q^3+q)/a)*X^2 - q^3*b/a^2*X + q^6/a^2

theorem spin_rescale (q a b c X : K) (ha : a ≠ 0) :
    normalizedSpin q a b c X = fullSpin q a b c (a*X)/a^4 := by
  unfold normalizedSpin fullSpin
  field_simp

def reciprocalSpin (q a b c T : K) :=
  1 - b*T + (q*c+(q^3+q)*a)*T^2 - q^3*a*b*T^3 + q^6*a^2*T^4

theorem spin_reverse (q a b c X : K) (h : X ≠ 0) :
    fullSpin q a b c X = X^4 * reciprocalSpin q a b c X⁻¹ := by
  unfold fullSpin reciprocalSpin
  field_simp

/-- Solve coefficient comparison over the residue cardinality field.
The middle coefficient determines the last reading, even at non-prime q. -/
def recoverSpin (q trace middle : K) : K × K × K :=
  ((q^2)⁻¹,trace,(middle-(q^3+q)*(q^2)⁻¹)/q)

theorem spin_match (q t m : K) (hq : q ≠ 0) (T : K) :
    let h := recoverSpin q t m
    reciprocalSpin q h.1 h.2.1 h.2.2 T =
      1 - t*T + m*T^2 - q*t*T^3 + q^2*T^4 := by
  simp only [recoverSpin,reciprocalSpin]
  field_simp
  ring

theorem spin_iff (q t m a b c : K) (hq : q ≠ 0) :
    (a = (q^2)⁻¹ ∧ b = t ∧ q*c+(q^3+q)*a = m) ↔ (a,b,c) = recoverSpin q t m := by
  simp only [recoverSpin,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,e⟩
    refine ⟨rfl,rfl,(eq_div_iff hq).mpr ?_⟩
    rw [mul_comm,eq_sub_iff_add_eq,e]
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,by rw [mul_div_cancel₀ _ hq,sub_add_cancel]⟩

def evalEuler (e : Euler) (T : K) : K :=
  1 + T*((e.c₁ : K)+T*((e.c₂ : K)+T*((e.c₃ : K)+T*(e.c₄ : K))))

theorem good_spin (q t m : ℤ) (hq : (q : K) ≠ 0) (T : K) :
    let h := recoverSpin (q : K) t m
    reciprocalSpin (q : K) h.1 h.2.1 h.2.2 T = evalEuler (Euler.good q t m) T := by
  refine (spin_match (q : K) t m hq T).trans ?_
  simp [evalEuler,Euler.good]
  ring

theorem unitary_spin (q t m : K) (hq : q ≠ 0) (r : K) (hr : r^2 = q) (T : K) :
    let h := recoverSpin q t m
    reciprocalSpin q h.1 h.2.1 h.2.2 (T/r) =
      1 - (t/r)*T + (m/q)*T^2 - (t/r)*T^3 + T^4 := by
  have e := spin_match q t m hq (T/r)
  refine e.trans ?_
  subst q
  have nz : r ≠ 0 := fun h => hq (by rw [h]; norm_num)
  field_simp
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

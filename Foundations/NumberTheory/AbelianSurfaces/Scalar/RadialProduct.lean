/- Ravel Project, various models
All four elementary shift operators and their simultaneous eigenfunction
on the restricted product of exponent lattices. Polynomial normalization,
before identification with double cosets. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadialSpin
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
open Polynomial Betti
variable {K : Type} [CommRing K]

def elementary (r : ℕ) (w : Exponents → K) (n : Exponents) :=
  ∑ S : Finset (Fin 4), if S.card = r then w (advance S n) else 0

noncomputable def symbol (w : Exponents → K) (n : Exponents) : K[X] :=
  ∑ S : Finset (Fin 4), monomial (4-S.card) ((-1:K)^S.card * w (advance S n))

theorem symbol_eval (w : Exponents → K) (n : Exponents) (t : K) :
    (symbol w n).eval t = pencil w n t := by
  rw [symbol,eval_finsetSum,pencil]
  apply Finset.sum_congr rfl
  intro S _
  rw [eval_monomial]
  ring

theorem symbol_coeff (r : ℕ) (hr : r ≤ 4) (w : Exponents → K) (n : Exponents) :
    (symbol w n).coeff (4-r) = (-1:K)^r * elementary r w n := by
  rw [symbol,finsetSum_coeff,elementary,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have b : S.card ≤ 4 := by simpa using S.card_le_univ
  by_cases h : S.card = r
  · simp [h]
  · have e : 4-S.card ≠ 4-r := by omega
    simp [coeff_monomial,h,e]

theorem elementary_eq [IsDomain K] [Infinite K] (C₀ : FourByFour K) (r : ℕ) (hr : r ≤ 4) (n : Exponents) :
    elementary r (value C₀) n = ((-1:K)^r * C₀.charpoly.coeff (4-r)) * value C₀ n := by
  have eq : symbol (value C₀) n = C (value C₀ n) * C₀.charpoly := by
    apply Polynomial.funext
    intro t
    rw [symbol_eval,pencil_eq,eval_mul,eval_C]
  have h := symbol_coeff r hr (value C₀) n
  rw [eq,coeff_C_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero) : (-1:K)^r ≠ 0)
  rw [← h]
  have u : (-1:K)^r * (-1:K)^r = 1 := by rw [← mul_pow]; simp
  linear_combination -C₀.charpoly.coeff (4-r) * value C₀ n * u

variable {Ω : Type}
open scoped Classical
noncomputable section

abbrev Profile (Ω : Type) := Ω →₀ Exponents

def globalValue (M : Ω → FourByFour K) (x : Profile Ω) :=
  x.prod fun v n => value (M v) (origin+n)

def changeAt (x : Profile Ω) (v : Ω) (S : Finset (Fin 4)) := x.update v (advance S (x v))

def operator (v : Ω) (r : ℕ) : Module.End K (Profile Ω → K) where
  toFun f x := ∑ S : Finset (Fin 4), if S.card = r then f (changeAt x v S) else 0
  map_add' f g := by
    funext x; rw [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; split <;> simp
  map_smul' a f := by
    funext x; rw [Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl; intro S _; split <;> simp

theorem global_one (M : Ω → FourByFour K) : globalValue M 0 = 1 := by
  simp [globalValue]

variable (M : Ω → FourByFour K) (unit : ∀ v, value (M v) origin = 1)

include unit in
theorem global_split (x : Profile Ω) (v : Ω) (n : Exponents) :
    globalValue M (x.update v n) =
      value (M v) (origin+n) * ∏ w ∈ x.support.erase v, value (M w) (origin+x w) := by
  rw [globalValue,Finsupp.prod_of_support_subset _ (Finsupp.support_update_subset x v) _
    (by intro i _; simp [unit]),← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v x.support)]
  simp only [Finsupp.update_apply,ite_true,Finset.erase_insert_eq_erase]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  rw [if_neg (Finset.ne_of_mem_erase hw)]

include unit in
theorem simultaneous [IsDomain K] [Infinite K] (v : Ω) (r : ℕ) (hr : r ≤ 4) :
    operator v r (globalValue M) =
      ((-1:K)^r * (M v).charpoly.coeff (4-r)) • globalValue M := by
  funext x
  let c := ∏ w ∈ x.support.erase v, value (M w) (origin+x w)
  have base : globalValue M x = value (M v) (origin+x v) * c := by
    simpa only [Finsupp.update_self] using global_split M unit x v (x v)
  have next (S : Finset (Fin 4)) : globalValue M (changeAt x v S) =
      value (M v) (advance S (origin+x v)) * c := by
    have eq : origin + advance S (x v) = advance S (origin+x v) := by
      funext i; simp only [Pi.add_apply,advance]; split <;> omega
    rw [changeAt,global_split M unit,eq]
  change (∑ S : Finset (Fin 4), if S.card = r then globalValue M (changeAt x v S) else 0) =
    _ * globalValue M x
  rw [base,← mul_assoc,← elementary_eq _ _ hr,elementary,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _; rw [next]; split <;> simp

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial

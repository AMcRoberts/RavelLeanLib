/- Ravel Project, various models
Transport the entire arithmetic family through the native killed kernel.
The estimates retain every class and count every indexed transition. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixEnergySum
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open Foundations.Substitutions.Model Foundations.Substitutions.Dynamics.SurvivalMass
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] {F : AdelicSadic.Family n}
variable (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a

theorem bounded_defect (f : (C).NC → ℝ) (u : ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ u) :
    P.defect a f ≤ Fintype.card (C).NC * u^2 := by
  unfold LatticePool.defect
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sub_mulVec,one_mulVec,Pi.sub_apply]
  have lo : 0 ≤ ((C).neutralSurvival *ᵥ f) j := (C).ncKernel.transfer_nonneg () (fun t => (hf t).1) j
  have hi : ((C).neutralSurvival *ᵥ f) j ≤ u := by
    calc
      _ ≤ ∑ t, (C).neutralSurvival j t * u := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hf t).2 ((C).survival_nonnegative j t)
      _ ≤ u := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left ((hf j).1.trans (hf j).2) ((C).survival_substochastic j)
  exact sq_le_sq' (by linarith [(hf j).1]) (by linarith [(hf j).2])

theorem order_budget (p r k : ℕ) (hp : 1 ≤ p) (h : (Fin n → ℤ) → ℤ) :
    ∑ t ∈ Finset.range k, ((p:ℝ)^(r*(t+1)) - (p:ℝ)^(r*t)) *
        P.defect a (orderSignal F a P p h (t+1)) ≤
      ((p:ℝ)^(r*k)-1) * Fintype.card (C).NC := by
  have ht : (∑ t ∈ Finset.range k, ((p:ℝ)^(r*(t+1)) - (p:ℝ)^(r*t))) =
      (p:ℝ)^(r*k)-1 := by
    simpa using Finset.sum_range_sub (fun t => (p:ℝ)^(r*t)) k
  rw [← ht,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.mpr (pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.mul_le_mul_left r (Nat.le_succ t))))
  have le := bounded_defect P a (orderSignal F a P p h (t+1)) 1 (by
    intro j; unfold orderSignal; split <;> norm_num)
  simpa using le

theorem native_block [Nonempty (C).NC] (hn : 2 ≤ n) (p : ℕ) (hp : 1 < p) :
    ∃ D : ℕ, 0 < D ∧ ∃ q : ℝ, 0 ≤ q ∧ (p:ℝ)^15*q^2 < 1 ∧
      ∀ k j, (C).ncKernel.survival () (D*k) j ≤ q^k := by
  obtain ⟨d,r,lo,lt,block⟩ := reachable_gives_uniform_block (C).ncKernel ()
    (fun j => (C).reachesCoincidence_reachesAbsorption j (P.access a hn j))
  have d0 : 0 < d := by
    by_contra! e
    have t := block (Classical.arbitrary _)
    rw [Nat.eq_zero_of_le_zero e,Kernel.survival] at t
    exact lt.not_ge t
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp
  have denom : 1 < (p:ℝ)^15 := one_lt_pow₀ pp (by decide)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(p:ℝ)^15 by positivity) lt
  have lim : r^j < 1 := hj.trans ((div_lt_one (zero_lt_one.trans denom)).mpr denom)
  have j0 : 0 < j := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at lim
    exact lt_irrefl _ lim
  refine ⟨d*j,Nat.mul_pos d0 j0,r^j,pow_nonneg lo _,?_,fun k t => ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < (p:ℝ)^15)).mp
      ((pow_le_of_le_one (pow_nonneg lo _) lim.le (by decide : (2:ℕ) ≠ 0)).trans_lt hj)
  · rw [Nat.mul_assoc,← pow_mul]
    exact (C).ncKernel.survival_block_bound () d r lo block _ t

theorem evolved_defect (q : ℝ) (D k : ℕ)
    (bound : ∀ j, (C).ncKernel.survival () (D*k) j ≤ q^k)
    (f : (C).NC → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    P.defect a (((C).ncKernel.transfer ())^[D*k] f) ≤
      Fintype.card (C).NC * (q^k)^2 := by
  have pos (l : ℕ) (j) : 0 ≤ ((C).ncKernel.transfer ())^[l] f j := by
    induction l generalizing j with
    | zero => exact (hf j).1
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact (C).ncKernel.transfer_nonneg () ih j
  apply bounded_defect
  intro j
  refine ⟨pos _ _,?_⟩
  have e := (C).ncKernel.transfer_iterate_le_survival () (D*k) 1 f (fun t => (hf t).2) j
  rw [one_mul] at e
  exact e.trans (bound j)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)

/-- One clock multiplier for all levels and all families of bounded
signals on the lost subgroup, including all choices of Tate lifts. -/
theorem joint_survival [Nonempty (C).NC] (hn : 2 ≤ n) :
    ∃ M D : ℕ, 0 < D ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m ≥ M, ∀ k : ℕ,
      letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
      ∀ f : lost A d m k → (C).NC → ℝ, (∀ x j, 0 ≤ f x j ∧ f x j ≤ 1) →
        ∑ x, P.defect a (((C).ncKernel.transfer ())^[D*k] (f x)) ≤
          Fintype.card (C).NC * ρ^k := by
  obtain ⟨M,r,_,g⟩ := exact_growth A d
  have cap := (exponent_balance A d M r g).2.2
  obtain ⟨D,hD,q,lo,lt,block⟩ := native_block P a hn p (Fact.out : p.Prime).one_lt
  refine ⟨M,D,hD,(p:ℝ)^15*q^2,by positivity,lt,fun m hm k => ?_⟩
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  intro f hf
  have le := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    evolved_defect P a q D k (block k) (f x) (hf x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    show Nat.card (lost A d m k) = p^(r*k) from g m hm k,Nat.cast_pow] at le
  refine le.trans ?_
  calc
    _ ≤ (p:ℝ)^(15*k) * (Fintype.card (C).NC * (q^k)^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (Nat.mul_le_mul_right k cap)) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul,show (q^k)^2 = (q^2)^k by rw [← pow_mul,← pow_mul,Nat.mul_comm k 2]]; ring
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

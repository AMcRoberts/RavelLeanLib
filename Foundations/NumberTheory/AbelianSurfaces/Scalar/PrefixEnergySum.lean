/- Ravel Project, various models
Exact sum over the arithmetic fibres of the lifted Pisot energy. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixDistribution
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LossOrders
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "V" => Fin n → ℤ
local notation "U" => Index → Integral A p
local notation "O" => ℤ_[p]
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)

theorem sum_order_filtration {M r : ℕ} (growth : ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k))
    (m k : ℕ) (hm : M ≤ m) (f : lost A d m k → ℝ) (g : ℕ → ℝ) (zero : g 0 = 0)
    (byOrder : ∀ x t, addOrderOf (x : lost A d m k).val = p^t → f x = g t) :
    letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
    ∑ x, f x = ∑ t ∈ Finset.range k, ((p:ℝ)^(r*(t+1)) - (p:ℝ)^(r*t))*g (t+1) := by
  classical
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  let S (t : ℕ) := Finset.univ.filter fun x : lost A d m k => p^t • x.val = 0
  have mem (x : lost A d m k) (t j : ℕ) (e : addOrderOf x.val = p^j) :
      x ∈ S t ↔ j ≤ t := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,
      ← addOrderOf_dvd_iff_nsmul_eq_zero,e,Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
  have count (t : ℕ) (le : t ≤ k) : (S t).card = p^(r*t) := by
    have h := loss_order_count A d growth m k t hm le
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact h
  have step (t : ℕ) (le : t ≤ k) :
      ∑ x ∈ S t, f x = ∑ j ∈ Finset.range t, ((p:ℝ)^(r*(j+1)) - (p:ℝ)^(r*j))*g (j+1) := by
    induction t with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty]
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨j,_,e⟩ := loss_order_power A d m k x
      have z := (mem x 0 j e).mp hx
      rw [byOrder x j e,show j = 0 by omega,zero]
    | succ t ih =>
      have sub : S t ⊆ S (t+1) := by
        intro x hx
        obtain ⟨j,_,e⟩ := loss_order_power A d m k x
        exact (mem x _ j e).mpr (Nat.le_succ_of_le ((mem x _ j e).mp hx))
      have layer : ∑ x ∈ S (t+1) \ S t, f x = ((p:ℝ)^(r*(t+1)) - (p:ℝ)^(r*t))*g (t+1) := by
        have same (x) (hx : x ∈ S (t+1) \ S t) : f x = g (t+1) := by
          obtain ⟨j,_,e⟩ := loss_order_power A d m k x
          rw [Finset.mem_sdiff,mem x _ j e,mem x _ j e] at hx
          rw [byOrder x j e,show j = t+1 by omega]
        rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset sub,
          Nat.cast_sub (Finset.card_le_card sub),count _ le,count t (by omega),Nat.cast_pow,Nat.cast_pow]
      rw [Finset.sum_range_succ,← ih (by omega),← layer]
      exact (Finset.sum_sdiff sub (f := f)).symm.trans (add_comm _ _)
  have full : S k = Finset.univ := by
    ext x
    obtain ⟨j,hj,e⟩ := loss_order_power A d m k x
    exact iff_of_true ((mem x k j e).mpr hj) (Finset.mem_univ _)
  simpa only [full] using step k le_rfl

variable (P : LatticePool F)
local notation "C" => P.packet a

def orderSignal (p : ℕ) (h : (V) → ℤ) (t : ℕ) (j : (C).NC) : ℝ :=
  if (p:ℤ)^t ∣ h (P.offset j.val) then 0 else 1

theorem exact_energy_sum {M r : ℕ} (growth : ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k))
    (m k : ℕ) (hm : M ≤ m) (s : ℕ) (c : O) (l : ℕ) (w : List F.ι)
    (b : Fin n) (B : ℤ) (h : (V) → ℤ)
    (factor : ∀ (u : U) z, prefixRow F a A d s c (m+k) l w b B u z =
      h z • (Q) (m+k) (strand A u k))
    (T : lost A d m k → (U)) (rep : ∀ x, (Q) (m+k) (strand A (T x) k) = x.val) :
    letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
    ∑ x, rowCost F a A d P s c (m+k) l w b B (T x) =
      ∑ t ∈ Finset.range k, ((p:ℝ)^(r*(t+1)) - (p:ℝ)^(r*t)) *
        P.defect a (orderSignal F a P p h (t+1)) := by
  classical
  apply sum_order_filtration A d growth m k hm _ (fun t => P.defect a (orderSignal F a P p h t))
  · have z : orderSignal F a P p h 0 = 0 := by ext; simp [orderSignal]
    simp [z,LatticePool.defect]
  intro x t e
  unfold rowCost
  congr 1
  funext j
  have test : (∃ _ : Fin n, prefixRow F a A d s c (m+k) l w b B (T x) (P.offset j.val) ≠ 0) ↔
      ¬ (p:ℤ)^t ∣ h (P.offset j.val) := by
    have : Nonempty (Fin n) := ⟨b⟩
    simp only [factor,rep,ne_eq,← addOrderOf_dvd_iff_zsmul_eq_zero,e,Int.natCast_pow,
      exists_const]
  unfold LatticePool.signal orderSignal
  split_ifs <;> first | rfl | tauto
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

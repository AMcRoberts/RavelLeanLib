/- Ravel Project, various models
An explicit inclusion-exclusion detector for conjugates of powers.
All subgroups omitting the target are used, so this works for
arbitrary finite groups, with no character classification. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
open Finset
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def avoiding (x : G) := univ.filter (fun H : Subgroup G => x ∉ H)
def cuts (x : G) := (avoiding x).powerset
def meet (T : Finset (Subgroup G)) := ⨅ H ∈ T, H
def weight (T : Finset (Subgroup G)) : ℤ :=
  (-1:ℤ)^T.card * Fintype.card (meet T)

def fiber (a : G → G) (H : Subgroup G) := univ.filter (fun u => a u ∈ H)

theorem mem_inter (a : G → G) (T : Finset (Subgroup G)) (u : G) :
    u ∈ T.inf (fiber a) ↔ ∀ H ∈ T, a u ∈ H := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert H T nh ih => simp [Finset.inf_insert,ih,fiber]

theorem intersections (a : G → G) (T : Finset (Subgroup G)) :
    T.inf (fiber a) = fiber a (meet T) := by
  ext u
  simp only [mem_inter,fiber,meet,Finset.mem_filter,mem_univ,true_and,Subgroup.mem_iInf]

theorem generator_iff (x : G) (a : G → G) (u : G) :
    u ∈ (avoiding x).inf (fun H => (fiber a H)ᶜ) ↔ ∃ n : ℕ, a u ^ n = x := by
  have e (T : Finset (Subgroup G)) :
      u ∈ T.inf (fun H => (fiber a H)ᶜ) ↔ ∀ H ∈ T, a u ∉ H := by
    simp only [Finset.mem_inf,mem_compl,fiber,mem_filter,mem_univ,true_and]
  rw [e]
  constructor
  · intro h
    have z : x ∈ Subgroup.zpowers (a u) := by
      by_contra miss
      exact h _ (mem_filter.mpr ⟨mem_univ _,miss⟩) (Subgroup.mem_zpowers _)
    exact (isOfFinOrder_of_finite (a u)).mem_powers_iff_mem_zpowers.mpr z
  · rintro ⟨n,rfl⟩ H hh hu
    exact (mem_filter.mp hh).2 (H.pow_mem hu n)

theorem mass_pos (x : G) : 0 < ∑ T ∈ cuts x, weight T := by
  have e := inclusion_exclusion_card_inf_compl (avoiding x) (fiber id)
  have h (T : Finset (Subgroup G)) : (T.inf (fiber id)).card = Fintype.card (meet T) := by
    rw [intersections]
    simp [fiber,Fintype.card_subtype]
  simp_rw [h] at e
  unfold weight cuts
  rw [← e]
  exact_mod_cast (Finset.card_pos.mpr ⟨x,(generator_iff x id x).mpr ⟨1,pow_one x⟩⟩)

def fixed (H : Subgroup G) (g : G) :=
  (univ.filter (fun z : G ⧸ H => g • z = z)).card

theorem fixed_count (H : Subgroup G) (g : G) :
    (fiber (fun u => u⁻¹*g*u) H).card = Fintype.card H * fixed H g := by
  let e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  have eq (u : G) : g • (e u).1 = (e u).1 ↔ u⁻¹*g*u ∈ H := by
    change (QuotientGroup.mk (g*u) : G ⧸ H) = QuotientGroup.mk u ↔ _
    rw [eq_comm,QuotientGroup.eq,← mul_assoc]
  let f := fun y : (G ⧸ H) × H => if g • y.1 = y.1 then (1:ℕ) else 0
  have h := Equiv.sum_comp e f
  unfold f at h
  rw [Fintype.sum_prod_type] at h
  have row (z : G ⧸ H) : (∑ k : H, if g • (z,k).1 = (z,k).1 then (1:ℕ) else 0) =
      Fintype.card H * (if g • z = z then 1 else 0) := by by_cases h : g • z = z <;> simp [h]
  simp_rw [row] at h
  rw [← Finset.mul_sum] at h
  simp only [eq,Finset.sum_boole,Nat.cast_id] at h
  exact h

theorem cancellation (x g : G) (miss : ∀ m : ℕ, ¬IsConj (g^m) x) (k : ℕ) :
    ∑ T ∈ cuts x, weight T * fixed (meet T) (g^k) = 0 := by
  let a := fun u : G => u⁻¹*g^k*u
  have empty : (avoiding x).inf (fun H => (fiber a H)ᶜ) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨n,hn⟩ := (generator_iff x a u).mp hu
    apply miss (k*n)
    rw [isConj_iff]
    refine ⟨u⁻¹,?_⟩
    unfold a at hn
    rw [pow_mul,← conj_pow,inv_inv]
    exact hn
  have h := inclusion_exclusion_card_inf_compl (avoiding x) (fiber a)
  rw [empty,card_empty,Nat.cast_zero] at h
  unfold a at h
  simp_rw [intersections,fixed_count,Nat.cast_mul] at h
  unfold cuts weight
  simp_rw [mul_assoc]
  exact h.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector

import Foundations.Substitutions.WilsonTick.RavelCloverNativeSparseSmear

/-! # Exact packing of shifted cuts in the finite site torus -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {N p d : ℕ}

def Packed {l : ℕ+} (S : Finset (Fin d → Site l)) : Prop :=
  ∃ v : ZMod l.val → (Fin d → Site l),
    Function.Injective (fun a : ↥S × ZMod l.val => a.1.val + v a.2)

theorem pack_fibre {l : ℕ+} {S : Finset (Fin d → Site l)}
    (φ : (Fin d → Site l) →+ ZMod l.val)
    (onto : Function.Surjective φ) (c : ZMod l.val) (fibre : ∀ x ∈ S, φ x = c) :
    Packed S := by
  choose v hv using onto
  refine ⟨v,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  change x.val + v i = y.val + v j at eq
  have t := congrArg φ eq
  rw [map_add,map_add,hv,hv,fibre _ x.property,fibre _ y.property] at t
  have e := add_left_cancel t
  subst j
  exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl

theorem packed_size {l : ℕ+} {S : Finset (Fin d → Site l)} (h : Packed S) :
    S.card*l.val ≤ l.val^(4*d) := by
  obtain ⟨v,hv⟩ := h
  have a := Fintype.card_le_of_injective _ hv
  have card : Fintype.card (Site l) = l.val^4 := by
    simp [Site,ZMod.card,show Fintype.card Axis = 4 by decide]
  simpa only [Fintype.card_prod,Fintype.card_coe,ZMod.card,Fintype.card_fun,
    Fintype.card_fin,card,pow_mul] using a

theorem packed_volume {S : Finset (Sites g slope N p d)} (h : Packed S) :
    (S.card:ℝ)*((N:ℝ)+2) ≤ (2*((p:ℝ)+1))^(4*d)*((N:ℝ)+2)^(4*d) := by
  have a := packed_size h
  rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p] at a
  have b : N+2 ≤ 2*((p+1)*(N+2)) :=
    (Nat.le_mul_of_pos_left _ (show 0 < p+1 by omega)).trans (by omega)
  rw [← mul_pow,mul_assoc]
  exact_mod_cast (Nat.mul_le_mul_left S.card b).trans a

theorem test_bounded (t : WilsonFamily.SeparatedTest d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖t x‖ ≤ B := by
  obtain ⟨B,h⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn t.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport t
  · exact (h x hx).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  exact le_max_left _ _

open scoped Classical in
def trimWeights (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d)
    (S : ∀ N p, Finset (Sites g slope N p d)) : Coefficients g slope d :=
  fun N p x => if x ∈ S N p then 0 else testWeights g slope t N p x

theorem packing_cost (t : WilsonFamily.SeparatedTest d)
    (S : ∀ N p, Finset (Sites g slope N p d)) {B : ℝ} (hB : ∀ x, ‖t x‖ ≤ B)
    (bp : 0 ≤ B) (h : Packed (S N p)) :
    (∑ x, ‖(testWeights g slope t - trimWeights g slope t S) N p x‖) * ((N:ℝ)+2) ≤
      (2*((p:ℝ)+1))^(4*d)*B := by
  classical
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2 : ℕ) : ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  have bound : (∑ x, ‖(testWeights g slope t - trimWeights g slope t S) N p x‖) ≤
      ((S N p).card:ℝ) * (D⁻¹^(4*d)*B) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S N p)) (by
      intro x _ hx
      simp [trimWeights,hx])]
    refine (Finset.sum_le_card_nsmul _ _ _ ?_).trans_eq (by rw [nsmul_eq_mul])
    intro x hx
    simp only [Pi.sub_apply,trimWeights,if_pos hx,sub_zero,testWeights,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,mesh,abs_of_pos (inv_pos.mpr dp)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  refine (mul_le_mul_of_nonneg_right bound dp.le).trans ?_
  have u := mul_le_mul_of_nonneg_right (packed_volume h) (by positivity : 0 ≤ D⁻¹^(4*d)*B)
  change (↑(S N p).card:ℝ) * D * _ ≤ _ * D^(4*d) * _ at u
  change _ * D ≤ _
  rw [mul_right_comm]
  refine u.trans_eq ?_
  rw [inv_pow]
  field_simp

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

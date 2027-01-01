import research.AdelicPhase
import research.ChallengeSatake

namespace Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Scalar Scalar.Places NumberField Matrix RamanujanBound.Statement
open PointCounts.GlobalGLn LocalHecke
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {n : ℕ} {R : Type} [CommRing R]
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Edge (n : ℕ) := {j : Fin n // 0 < j.val}
def prev (j : Edge n) : Fin n := ⟨j.val.val-1,by omega⟩
theorem lt_edge (j : Edge n) : prev j < j.val := by
  change j.val.val-1 < j.val.val
  exact Nat.sub_lt j.property zero_lt_one

def Upper (g : Mat n R) : Prop :=
  (∀ i j, j < i → g i j = 0) ∧ (∀ i, g i i = 1)

theorem upper_one : Upper (1 : Mat n R) :=
  ⟨fun _ _ h => Matrix.one_apply_ne (ne_of_gt h),Matrix.one_apply_eq⟩

theorem upper_mul {a b : Mat n R} (ha : Upper a) (hb : Upper b) : Upper (a*b) := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with l|l
    · rw [ha.1 _ _ l,zero_mul]
    rw [hb.1 _ _ (h.trans_le l),mul_zero]
  intro i
  rw [Matrix.mul_apply,Finset.sum_eq_single i,ha.2,hb.2,one_mul]
  · intro k _ ne
    rcases ne.lt_or_gt with l|l
    · rw [ha.1 _ _ l,zero_mul]
    rw [hb.1 _ _ l,mul_zero]
  · exact fun no => (no (Finset.mem_univ _)).elim

def traceU (g : Mat n R) := ∑ j : Edge n, g (prev j) j.val

theorem trace_mul {a b : Mat n R} (ha : Upper a) (hb : Upper b) :
    traceU (a*b) = traceU a + traceU b := by
  rw [traceU,traceU,traceU,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j.val),
    Finset.sum_eq_single (prev j)]
  · rw [ha.2,hb.2,mul_one,one_mul]
  · intro k mem ne
    have kj := (Finset.mem_erase.mp mem).1
    rcases ne.lt_or_gt with h|h
    · rw [ha.1 _ _ h,zero_mul]
    have jk : j.val < k := by
      have := j.property
      change j.val.val - 1 < k.val at h
      have neq : k.val ≠ j.val.val := fun e => kj (Fin.ext e)
      omega
    rw [hb.1 _ _ jk,mul_zero]
  · exact fun no => (no (Finset.mem_erase.mpr ⟨(lt_edge j).ne,Finset.mem_univ _⟩)).elim

def U (n : ℕ) (R : Type) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {a | Upper a.val ∧ Upper a.inv}
  one_mem' := ⟨upper_one,upper_one⟩
  mul_mem' ha hb := ⟨upper_mul ha.1 hb.1,upper_mul hb.2 ha.2⟩
  inv_mem' ha := ⟨ha.2,ha.1⟩

theorem unip_mem (k : ℕ) (x : Fin n → Fin n → R) : unipotent k x ∈ U n R := by
  have off (i j : Fin n) (h : j ≤ i) : ¬(i.val < k ∧ k ≤ j.val) :=
    fun e => e.1.not_ge (e.2.trans h)
  constructor <;> constructor
  · intro i j h
    simp only [unipotent,Matrix.add_apply,Matrix.one_apply_ne (ne_of_gt h),
      Matrix.of_apply,if_neg (off i j h.le),add_zero]
  · intro i
    simp only [unipotent,Matrix.add_apply,Matrix.one_apply_eq,Matrix.of_apply,
      if_neg (off i i le_rfl),add_zero]
  · intro i j h
    simp only [unipotent,Matrix.sub_apply,Matrix.one_apply_ne (ne_of_gt h),
      Matrix.of_apply,if_neg (off i j h.le),sub_zero]
  · intro i
    simp only [unipotent,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.of_apply,
      if_neg (off i i le_rfl),sub_zero]

theorem trace_unip (k : ℕ) (lo : 0 < k) (hi : k < n) (x : Fin n → Fin n → R) :
    let j : Edge n := ⟨⟨k,hi⟩,lo⟩
    traceU (unipotent k x).val = x (prev j) j.val := by
  intro j
  rw [traceU,Finset.sum_eq_single j]
  · simp only [unipotent,Matrix.add_apply,Matrix.one_apply_ne (lt_edge j).ne,
      Matrix.of_apply,zero_add]
    exact if_pos ⟨lt_edge j,le_rfl⟩
  · intro l _ ne
    have no : ¬ ((prev l).val < k ∧ k ≤ l.val.val) := by
      intro h
      apply ne
      apply Subtype.ext
      apply Fin.ext
      change l.val.val = k
      change l.val.val - 1 < k ∧ k ≤ l.val.val at h
      omega
    simp only [unipotent,Matrix.add_apply,Matrix.one_apply_ne (lt_edge l).ne,
      Matrix.of_apply,if_neg no,zero_add]
  · exact fun no => (no (Finset.mem_univ _)).elim

open PointCounts.GlobalGLn.Challenge
open Filter Topology
local notation "F" => 𝔸ᶠ[ℚ]

def cell (g : FiniteGL n) := ∃ u : U n F, u.val⁻¹ * g ∈ integralLevelGL n

def finiteWave (g : FiniteGL n) : ℂ :=
  if h : cell g then phase (0, traceU h.choose.val.val) else 0

theorem on_cell (g : FiniteGL n) (u : U n F) (e : u.val⁻¹ * g ∈ integralLevelGL n) :
    finiteWave g = phase (0,traceU u.val.val) := by
  have a : cell g := ⟨u,e⟩
  rw [finiteWave,dif_pos a]
  let v := a.choose
  let k := u⁻¹ * v
  have mem : k.val ∈ integralLevelGL n := by
    have m := (integralLevelGL n).mul_mem e ((integralLevelGL n).inv_mem a.choose_spec)
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at m
    exact m
  have z : traceU k.val.val ∈ intSubring ℚ :=
    (intSubring ℚ).sum_mem fun j _ w => (mem w).1 (prev j) j.val
  have e₁ := trace_mul u.property.1 k.property.1
  have e₂ : traceU v.val.val = traceU u.val.val + traceU k.val.val := by
    rw [← e₁]
    exact congrArg (fun a : U n F => traceU a.val.val) (mul_inv_cancel_left u v).symm
  change phase (0,traceU v.val.val) = _
  rw [e₂,show ((0,traceU u.val.val + traceU k.val.val) : 𝔸[ℚ]) =
    (0,traceU u.val.val) + (0,traceU k.val.val) from Prod.ext (zero_add _).symm rfl]
  exact (phase_add (0,traceU u.val.val) (0,traceU k.val.val)).trans (by rw [integral_phase _ z,mul_one])

theorem finite_one : finiteWave (1 : FiniteGL n) = 1 := by
  rw [on_cell _ (1 : U n F) (by simp)]
  apply integral_phase
  exact (intSubring ℚ).sum_mem fun i _ w =>
    ((integralLevelGL n).one_mem w).1 (prev i) i.val

theorem finite_right (g k : FiniteGL n) (hk : k ∈ integralLevelGL n) :
    finiteWave (g*k) = finiteWave g := by
  have eq (u : U n F) : u.val⁻¹ * (g*k) ∈ integralLevelGL n ↔
      u.val⁻¹ * g ∈ integralLevelGL n := by
    rw [← mul_assoc]
    exact (integralLevelGL n).mul_mem_cancel_right hk
  by_cases h : cell g
  · rw [on_cell _ h.choose ((eq _).mpr h.choose_spec),on_cell _ h.choose h.choose_spec]
  have no : ¬cell (g*k) := fun ⟨v,hv⟩ => h ⟨v,(eq _).mp hv⟩
  rw [finiteWave,finiteWave,dif_neg no,dif_neg h]

theorem finite_left (u : U n F) (g : FiniteGL n) :
    finiteWave (u.val * g) = phase (0,traceU u.val.val) * finiteWave g := by
  by_cases h : cell g
  · let v := h.choose
    have mem : (u*v).val⁻¹ * (u.val*g) ∈ integralLevelGL n := by
      rw [Subgroup.coe_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      exact h.choose_spec
    rw [on_cell _ (u*v) mem,on_cell g v h.choose_spec,Subgroup.coe_mul,Units.val_mul,
      trace_mul u.property.1 v.property.1,← phase_add (0,traceU u.val.val) (0,traceU v.val.val)]
    exact congrArg phase (Prod.ext (zero_add _).symm rfl)
  have no : ¬cell (u.val*g) := by
    rintro ⟨w,hw⟩
    apply h
    refine ⟨u⁻¹*w,?_⟩
    rw [Subgroup.coe_mul,Subgroup.coe_inv,_root_.mul_inv_rev,inv_inv,mul_assoc]
    exact hw
  rw [finiteWave,finiteWave,dif_neg no,dif_neg h,mul_zero]

theorem finite_cont : Continuous (fun g : GL (Fin n) 𝔸[ℚ] => finiteWave (finite n g)) := by
  have near (g : GL (Fin n) 𝔸[ℚ]) :
      ∀ᶠ x in nhds g, finite n (g⁻¹ * x) ∈ integralLevelGL n := by
    have entries (a : GL (Fin n) 𝔸[ℚ] → GL (Fin n) 𝔸[ℚ])
        (c : Continuous a) (e : a g = 1) :
        ∀ᶠ x in nhds g, ∀ i j, (finite n (a x)).val i j ∈ intSubring ℚ := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      have cont : Continuous (fun x => (finite n (a x)).val i j) :=
        ((Units.continuous_val.comp c).matrix_elem i j).snd
      apply cont.continuousAt.eventually
      apply (intSubring_isOpen ℚ).eventually_mem
      change (finite n (a g)).val i j ∈ intSubring ℚ
      rw [e,map_one,Units.val_one,Matrix.one_apply]
      split <;> [exact one_mem _; exact zero_mem _]
    filter_upwards [entries (fun x => g⁻¹ * x) (continuous_const.mul continuous_id)
      (inv_mul_cancel g),entries (fun x => (g⁻¹ * x)⁻¹)
      (continuous_const.mul continuous_id).inv (by rw [inv_mul_cancel,inv_one])] with x hv hi
    rw [map_inv] at hi
    exact fun z => ⟨fun i j => hv i j z, fun i j => hi i j z⟩
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [near g] with x hx
  have h := finite_right (finite n g) _ hx
  rw [← map_mul,mul_inv_cancel_left] at h
  exact h

end
end Foundations.NumberTheory.AbelianSurfaces.ATG.Phase

import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthCoverage

/-! # Exact overlap of integer windows at physical cut widths -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

variable {m : ℕ → ℕ}

theorem width_pair {N : ℕ} (P : ℕ → Prop)
    (mass : ENNReal.ofReal (3/4) < volume {x ∈ Ioo (0:ℝ) 1 | P (oddScale x N)})
    (j : ℕ) (small : 8*j ≤ N+2) :
    ∃ t, P t ∧ P (j+t) ∧ j+t ≤ N+2 := by
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have meas : Measurable (fun x => oddScale x N) := by
    unfold oddScale
    exact ((measurable_id.mul_const _).div_const _).nat_floor
  have mt : MeasurableSet {x ∈ Ioo (0:ℝ) 1 | P (oddScale x N)} :=
    measurableSet_Ioo.inter ((show MeasurableSet {j | P j} from Set.to_countable _ |>.measurableSet).preimage meas)
  let δ := 2*(j:ℝ)/D
  have le : δ ≤ 1/4 := by
    have a : 8*(j:ℝ) ≤ D := by unfold D; exact_mod_cast small
    apply (div_le_iff₀ dp).mpr
    linarith
  obtain ⟨x,⟨hx,p⟩,h,q⟩ := common_width mt (fun _ h => h.1) mass
    (by unfold δ; positivity : 0 ≤ δ) le
  have eq : oddScale (x+δ) N = j + oddScale x N := by
    change ⌊(x+δ)*D/2⌋₊ = j + ⌊x*D/2⌋₊
    rw [show (x+δ)*D/2=x*D/2+j by unfold δ; field_simp,
      Nat.floor_add_natCast (div_nonneg (mul_nonneg hx.1.le dp.le) (by norm_num)),add_comm]
  refine ⟨_,p,eq ▸ q,?_⟩
  rw [← eq]
  have a := Nat.floor_le (div_nonneg (mul_nonneg h.1.le dp.le) (by norm_num : (0:ℝ) ≤ 2))
  have b := mul_le_mul_of_nonneg_right h.2.le dp.le
  change ⌊(x+δ)*D/2⌋₊ ≤ N+2
  have c : (↑⌊(x+δ)*D/2⌋₊ : ℝ) ≤ D := by linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact c

theorem paired_widths (P : ℕ × ℕ → ℕ → ℕ → Prop)
    (inc : ∀ a i j, i ≤ j → ∀ t, P a i t → P a j t)
    (each : ∀ x ∈ Ioo (0:ℝ) 1, ∃ i, ∀ᶠ a in nested, P a i (oddScale x (m a.2))) :
    ∃ i, ∀ᶠ a in nested, ∀ j, 8*j ≤ m a.2+2 →
      ∃ t, P a i t ∧ P a i (j+t) ∧ j+t ≤ m a.2+2 := by
  obtain ⟨i,h⟩ := uniform_widths (P := fun a i x => P a i (oddScale x (m a.2)))
    (fun a i j le _ => inc a i j le _) each
  exact ⟨i,h.mono fun a ha => width_pair (P a i) ha⟩
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

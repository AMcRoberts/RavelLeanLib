import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutPhysical

/-! # Fixed physical margins for arbitrarily many cuts of the same track -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


theorem timing (T : Track g slope) (sep : Function.Injective T.time) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ,
      (∀ i, s < (T.time i).val ∧ (T.time i).val + 5 < (R:ℝ)) ∧
      ∀ i j, i ≠ j → 2*s < |(T.time i).val - (T.time j).val| := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, s < (T.time i).val :=
    eventually_all.mpr fun i => (gt_mem_nhds (show 0 < (T.time i).val from (T.time i).property) :
      ∀ᶠ s in 𝓝 (0:ℝ), s < (T.time i).val).filter_mono nhdsWithin_le_nhds
  have gaps : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      2*s < |(T.time i).val - (T.time j).val| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have pos := abs_pos.mpr (sub_ne_zero.mpr (show (T.time i).val ≠ (T.time j).val from
      fun eq => e (sep (Subtype.ext eq))))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos pos))] with s h _
    change s < _ / 2 at h
    linarith
  obtain ⟨s,sp,sm,lo,split⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (((show ∀ᶠ s in 𝓝 (0:ℝ), s < 1 from gt_mem_nhds one_pos).filter_mono
      nhdsWithin_le_nhds).and (all.and gaps))).exists
  obtain ⟨R,up⟩ := exists_nat_gt ((∑ i, (T.time i).val) + 5)
  refine ⟨s,sp,sm,R,fun i => ⟨lo i,?_⟩,split⟩
  have q := Finset.single_le_sum (f := fun j => (T.time j).val)
    (fun j _ => (show 0 < (T.time j).val from (T.time j).property).le) (Finset.mem_univ i)
  linarith

theorem address_gap {s a b : ℝ} (ap : 0 < a) (bp : 0 < b) (gap : 2*s < |a-b|)
    {N : ℕ} (wide : 4 ≤ s*((N:ℝ)+2)) (sp : 0 < s) :
    oddAddress N a + (2*oddScale s N+1) ≤ oddAddress N b ∨
    oddAddress N b + (2*oddScale s N+1) ≤ oddAddress N a := by
  have low := oddScale_bounds (N := N) ap.le
  have high := oddScale_bounds (N := N) bp.le
  have size := oddScale_bounds (N := N) sp.le
  have z := mul_lt_mul_of_pos_right gap (by positivity : 0 < (N:ℝ)+2)
  unfold oddAddress
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (by linarith)] at z
    left
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    linarith
  · rw [abs_of_nonneg (by linarith)] at z
    right
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    linarith

def Window (g : GaugeGroup) (slope : ℝ) (N p n R : ℕ) (s : ℝ) (x : Sites g slope N p n) :=
  Strip (oddScale s N) (R*(N+2)) x ∧ Apart (2*oddScale s N+1) x

theorem windows (L : Joint g slope m o F G) (T : Track g slope)
    (sep : Function.Injective T.time) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∀ k : ℕ,
      ∀ᶠ a in nested,
        let N := m a.2
        let p := o a.1
        let x := T.sites N p
        2^k*(R*(N+2)) ≤ half N p ∧ 1 ≤ oddScale s N ∧
        Window g slope N p T.arity R s x ∧ Window g slope N p T.arity R s (advance x 1) := by
  obtain ⟨s,sp,sm,R,lo,gaps⟩ := timing T sep
  refine ⟨s,sp,sm,R,fun k => ?_⟩
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have size : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp top
  filter_upwards [T.placed L,(size.const_mul_atTop sp).eventually_ge_atTop 4,
    (L.volumeMono.tendsto_atTop.comp nested_volume).eventually_ge_atTop (2^k*R),
    top.eventually (oddScale_eventually sp (p := 0) (by simpa using sm))] with a h wide volume large
  let N := m a.2
  let p := o a.1
  let x := T.sites N p
  change 2^k*R ≤ p at volume
  change 4 ≤ s*((N:ℝ)+2) at wide
  have site (i) : siteTime (x i) = oddAddress N (T.time i).val := (h i).1
  have step (i) : siteTime (advance x 1 i) = siteTime (x i)+1 := by
    apply forward_time
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p,site]
    have eq : 2*oddAddress N (T.time i).val + 5 ≤ (p+1)*(N+2) := (h i).2
    omega
  have span (i) : oddScale s N ≤ siteTime (x i) ∧
      siteTime (x i)+oddScale s N+2 ≤ R*(N+2) := by
    rw [site]
    have q := tick_mono (lo i).1.le N
    have e := (oddScale_bounds (N := N) (show 0 < (T.time i).val from (T.time i).property).le).2
    have b := (oddScale_bounds (N := N) sp.le).2
    have u := mul_lt_mul_of_pos_right (lo i).2 (by positivity : 0 < (N:ℝ)+2)
    unfold oddAddress at *
    refine ⟨by omega,?_⟩
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast at e b ⊢
    linarith [mul_lt_mul_of_pos_right sm (by positivity : 0 < (N:ℝ)+2),
      Nat.cast_nonneg (α := ℝ) N]
  have apart : Apart (2*oddScale s N+1) x := by
    intro i j ne
    rw [site,site]
    exact address_gap (T.time i).property (T.time j).property (gaps i j ne) wide sp
  refine ⟨?_,large.1,⟨fun i => ?_,apart⟩,⟨fun i => ?_,fun i j ne => ?_⟩⟩
  · change 2^k*(R*(N+2)) ≤ (p+1)*(N+2)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have := span i
    change oddScale s N ≤ siteTime (x i) ∧ siteTime (x i)+oddScale s N+1 ≤ R*(N+2)
    omega
  · change oddScale s N ≤ siteTime (advance x 1 i) ∧
      siteTime (advance x 1 i)+oddScale s N+1 ≤ R*(N+2)
    rw [step]
    have := span i
    omega
  · have e := apart i j ne
    change siteTime (advance x 1 i) + (2*oddScale s N+1) ≤ siteTime (advance x 1 j) ∨
      siteTime (advance x 1 j) + (2*oddScale s N+1) ≤ siteTime (advance x 1 i)
    rw [step,step]
    omega

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

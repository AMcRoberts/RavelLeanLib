import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryThermal

/-! # Uniform thermal cost of both reflected copies at every depth -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

theorem thermal_power (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sep : Function.Injective (T i).time) (size : (T i).arity = n+1) :
    ∃ C > 0, ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1;
      ‖readWord T N p i i‖^(2^k) ≤ A^(2^k-1:ℕ) *
        (C * factorRatio g slope N p)^(2*(2^k*n+1)) := by
  obtain ⟨s,sp,sm,H,win⟩ := windows L (T i) sep
  obtain ⟨C,cp,cap⟩ := moment_ceiling hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine ⟨C,cp,ceiling s,ceiling_one s,fun k => ?_⟩
  filter_upwards [win k,far.eventually env,far.eventually cap,far.eventually (physical_recut hg hs sp sm)]
    with a w e cost grow
  let N := m a.2
  let p := o a.1
  let X := ‖readWord T N p i i‖
  let A := ceiling s
  let q := (2:ℕ)^k
  have ap : 0 < A := zero_lt_one.trans_le (ceiling_one _)
  have qp : 0 < q := by unfold q; positivity
  obtain ⟨fit,hd,x,y⟩ := w
  obtain ⟨z,wz,le⟩ := choose_cut hs.le e.2.2.1 fit hd x y
  change X ≤ diag g slope N p z at le
  change X^q ≤ A^(q-1) * (C * factorRatio g slope N p)^(2*(q*n+1))
  have nn := ratio_nn g hs N p
  by_contra! fail
  let Y := (C * factorRatio g slope N p)^(2*(q*n+1))
  have mid : A*(X/A)^q > Y := by
    rw [div_pow,← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity)).mpr
    have id : A^q = A*A^(q-1) := by rw [← pow_succ',Nat.sub_add_cancel qp]
    rw [id]
    change A^(q-1)*Y < X^q at fail
    linarith only [mul_lt_mul_of_pos_left fail ap]
  have yp : 0 ≤ Y := by unfold Y; positivity
  have xp : 0 < X := by
    have a : 0 ≤ X := norm_nonneg _
    by_contra! b
    rw [le_antisymm b a,zero_pow qp.ne'] at fail
    exact fail.not_ge (mul_nonneg (by positivity) yp)
  obtain ⟨γ,gg,less⟩ := exists_between (show Y < A*(X/A)^q from mid)
  have below : ∃ u : ℝ, 0 < u ∧ A*u < X ∧ Y < A*u^q := by
    have c : ContinuousAt (fun t : ℝ => A*t^q) (X/A) := by fun_prop
    have pos := div_pos xp ap
    have ev := (c.eventually (lt_mem_nhds (gg.trans less))).filter_mono
      (nhdsWithin_le_nhds (s := Iio (X/A)))
    obtain ⟨u,h,up,small⟩ := (ev.and (((lt_mem_nhds pos : ∀ᶠ v in 𝓝 (X/A), 0 < v).filter_mono
      nhdsWithin_le_nhds).and (show ∀ᶠ v in 𝓝[<] (X/A), v < X/A from self_mem_nhdsWithin))).exists
    exact ⟨u,up,(lt_div_iff₀' ap).mp small,h⟩
  obtain ⟨u,up,small,high⟩ := below
  have produce : ∃ b : ℕ, b = q*n+1 ∧ ∃ t : Sites g slope N p b,
      Strip (oddScale s N) (q*(H*(N+2))) t ∧ Apart (oddScale s N) t ∧
        A*u^q < diag g slope N p t := by
    revert le wz
    revert z
    rw [size]
    intro z wz le
    exact grow p n (H*(N+2)) k z wz.1 wz.2 fit u up (small.trans_le le)
  obtain ⟨b,eq,t,st,at',big⟩ := produce
  have f := strip_fit (g := g) (slope := slope) (N := N) (p := p) hd (strip_mono st fit)
  have it := apart_injective hd at'
  have bnd := cost p _ _ (join_injective f f it it)
  change ‖moment g slope N p (join t t)‖ ≤ unitCost g slope C N p ^ (b+b) at bnd
  conv_rhs at bnd => rw [cost_factor,← two_mul,eq]
  exact (high.trans big).not_ge ((Complex.re_le_norm _).trans bnd)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.thermal_power

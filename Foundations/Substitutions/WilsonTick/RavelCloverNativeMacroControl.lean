import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroBlock

/-! # The comparison holds on an interval of fixed physical duration -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def duration (s K B : ℝ) := s / (64*(1+Real.sqrt (8*B*K)))

theorem physical_ticks {s K B : ℝ} (sp : 0 < s) (sm : s < 1)
    (kp : 0 < K) (bp : 0 < B) :
    let r := duration s K B
    0 < r ∧ r < 1 ∧
    ∀ᶠ N in atTop, let L := oddScale (s/16) N; let t := oddScale r N;
      1 ≤ L ∧ 16*L ≤ oddScale s N ∧ 0 < t ∧ t ≤ L ∧
      8*B*(t:ℝ)^2*K ≤ (L:ℝ)^2 := by
  let u := Real.sqrt (8*B*K)
  have up : 0 < u := by unfold u; positivity
  let r := duration s K B
  have rp : 0 < r := by unfold r duration; positivity
  have small : r < 1 := (div_lt_one (by positivity : 0 < 64*(1+u))).mpr (by linarith)
  refine ⟨rp,small,?_⟩
  filter_upwards [shrink_steps sp sm,oddScale_eventually rp (p := 0) (by simpa using small)]
    with N h t0
  let L := oddScale (s/16) N
  let t := oddScale r N
  have z := (oddScale_bounds (N := N) rp.le).2
  have tpos : 0 < t := t0.1
  have e : 2*(t:ℝ) ≤ r*((N:ℝ)+2) := by push_cast at z; unfold t; linarith
  have ubd : (1+u)*(t:ℝ) ≤ L := by
    have bt : (t:ℝ) ≤ r * (64/s * L) :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) t] : (t:ℝ) ≤ r*((N:ℝ)+2))
        (mul_le_mul_of_nonneg_left h.2.2.2 rp.le)
    apply (le_div_iff₀' (by positivity : 0 < 1+u)).mp
    refine bt.trans_eq ?_
    change s / (64*(1+u)) * _ = _
    field_simp
  have tp : 0 < (t:ℝ) := by positivity
  have tl : (t:ℝ) ≤ L := by nlinarith
  refine ⟨h.1,h.2.1,tpos,by exact_mod_cast tl,?_⟩
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ u*(t:ℝ)) (by linarith : u*(t:ℝ) ≤ L) 2
  rw [mul_pow,show u^2=8*B*K from Real.sq_sqrt (by positivity)] at p
  linarith only [p]

theorem duration_limit (g : GaugeGroup) (slope : ℝ) {r : ℝ} (rp : 0 < r) :
    Tendsto (fun N : ℕ => (oddScale r N:ℝ) * (family g slope).mesh N) atTop (𝓝 (r/2)) := by
  have h := oddScale_tendsto rp.le
  have inv : Tendsto (fun N : ℕ => ((N:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have t := (h.sub inv).div_const 2
  rw [sub_zero] at t
  refine t.congr fun N => ?_
  change ((((2 * oddScale r N + 1 : ℕ):ℝ) / ((N:ℝ)+2)) - ((N:ℝ)+2)⁻¹) / 2 =
    (oddScale r N:ℝ) * (((N+2:ℕ):ℝ))⁻¹
  push_cast
  ring

theorem fixed_width (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (control : ControlledArity g slope m o n)
    {s K : ℝ} (sp : 0 < s) (sm : s < 1) (kp : 0 < K) (R : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∀ c ≤ R*(N+2), ∀ x : Site (ravelLattice g slope N p), ∀ y : Sites g slope N p n,
        Strip (oddScale s N) c (fun _ : Fin 1 => x) →
        Window g slope N p n R s y →
        secondMass g slope N p c x y ≤ K * firstMass g slope N p c x y ^ 2 →
        firstMass g slope N p c x y ≤ 4 * blockRead g slope N p c (oddScale r N) 0 x y := by
  obtain ⟨B,bp,bound⟩ := control (s/16) (by positivity) (by linarith) (2*R)
  obtain ⟨rp,small,ticks⟩ := physical_ticks sp sm kp bp
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  refine ⟨duration s K B,rp,small,?_⟩
  filter_upwards [bound,far.eventually ticks,far.eventually env,far.eventually_ge_atTop 1,
    vol.eventually_ge_atTop (3*R)] with a b h e large hi
  intro N p c hc x y hx hy two
  change 1 ≤ N at large
  change 3*R ≤ p at hi
  have big : 3 ≤ half N p :=
    (by omega : 3 ≤ N+2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have fit : 3*(R*(N+2)) ≤ half N p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))
  have z := block_or_second hs.le e.2.2.1 bp.le big h.1 h.2.1 hx hc fit
    hy.1 hy.2 (fun v st sep => b v ⟨by rw [mul_assoc]; exact st,sep⟩) h.2.2.1 h.2.2.2.1
  apply z.resolve_right
  intro bad
  have pay := mul_le_mul_of_nonneg_right h.2.2.2.2 (sq_nonneg (firstMass g slope N p c x y))
  exact bad.not_ge ((mul_le_mul_of_nonneg_left two (by positivity : 0 ≤
    8*B*(oddScale (duration s K B) N:ℝ)^2)).trans (by rw [← mul_assoc]; exact pay))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.fixed_width

import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeGrowth

/-! # Subpolynomial insertion growth away from fixed-width divergence -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


theorem absorb_power {r d : ℕ} (hd : 0 < d) {C D J X : ℝ}
    (_cp : 0 < C) (_jp : 0 < J) (dx : 0 ≤ X) (h₁ : 1 ≤ D)
    (h₂ : C ≤ D) (h₃ : J^r ≤ D)
    (h : J < X → X^(r*d+3) ≤ C*D^(d-1)) : X^r ≤ D := by
  by_cases small : X ≤ 1
  · exact (pow_le_one₀ dx small).trans h₁
  by_cases high : J < X
  · have u := pow_le_pow_right₀ (le_of_not_ge small) (show r*d ≤ r*d+3 by omega)
    have b : (X^r)^d ≤ D^d := by
      rw [← pow_mul]
      refine (u.trans (h high)).trans ?_
      calc
        _ ≤ D*D^(d-1) := mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hd]
    exact le_of_not_gt (fun bad => b.not_gt (pow_lt_pow_left₀ bad (by positivity) hd.ne'))
  exact (pow_le_pow_left₀ dx (le_of_not_gt high) r).trans h₃

def Subpower (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (n R : ℕ) (s : ℝ) :=
  ∀ r : ℕ, ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
    ∀ c ≤ R*(N+2), ∀ x : Site (ravelLattice g slope N p), ∀ y : Sites g slope N p n,
      Strip (oddScale s N) c (fun _ : Fin 1 => x) →
      Window g slope N p n R s y →
      firstMass g slope N p c x y ^ r ≤ (N:ℝ)+2

theorem capped_diag {N p : ℕ} {B : ℝ} (hz : 0 < traceNormalization g slope N)
    (cap : ∀ n, ∀ x : Sites g slope N p n, ∀ k, costAt g slope N p x k ≤ sourceCap B N n)
    {x : Sites g slope N p n} (fx : Fits g slope N p x) :
    diag g slope N p x ≤ sourceCap B N n := by
  have z : advance x 0 = x := by
    funext i
    simp only [advance,tsite,Nat.cast_zero,Pi.single_zero,add_zero]
  have h := cap n x 0
  rwa [costAt,z,← diag_eq hz fx] at h

theorem primitive_subpower (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) (R : ℕ)
    (pr : UniformPrimitive g slope m o n R s) :
    Subpower g slope m o n R s := by
  intro r
  let d := 8*(n+(1+(1+n)))+1
  obtain ⟨B,bp,cap⟩ := costs_capped hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  have far' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp far
  have bound : ∀ᶠ a in nested, ∀ x : Sites g slope (m a.2) (o a.1) n,
      Window g slope (m a.2) (o a.1) n (2*R) (s/16) x →
        diag g slope (m a.2) (o a.1) x ≤ sourceCap B (m a.2) n := by
    filter_upwards [far.eventually cap,far.eventually env,far.eventually (shrink_steps sp sm),
      vol.eventually_ge_atTop (2*R)] with a top e h hi x hx
    apply capped_diag e.2.2.1 (top _)
    exact strip_fit h.1 (strip_mono hx.1 (Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))))
  obtain ⟨C,cp,J,jp,bd⟩ := variable_spike_growth hg hs L sp sm (fun N => sourceCap B N n)
    bound pr (Nat.succ_pos (r*d))
  filter_upwards [bd,far.eventually cap,far.eventually env,far.eventually (shrink_steps sp sm),
    vol.eventually_ge_atTop (3*R),far'.eventually_ge_atTop (C*2*B^(n+(1+(1+n)))),
    far'.eventually_ge_atTop (J^r)] with a est top e h hi many many'
  intro N p c hc x y hx hy
  change 3*R ≤ p at hi
  change C*2*B^(n+(1+(1+n))) ≤ (N:ℝ) at many
  change J^r ≤ (N:ℝ) at many'
  have fit : 3*(R*(N+2)) ≤ half N p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))
  have dp : 1 ≤ oddScale s N := by
    have hp : 1 ≤ oddScale (s/16) N := h.1
    have hu : 16*oddScale (s/16) N ≤ oddScale s N := h.2.1
    omega
  have hz : 0 < traceNormalization g slope N := e.2.2.1
  have fr : Fits g slope N p (returnWord c x y) :=
    walk_fit (y := (⟨n,y⟩ : Chain (ravelLattice g slope N p))) dp hx hy.1 (by omega)
  have fx : Fits g slope N p (attach c (fun _ : Fin 1 => x) y) :=
    walk_fit (k := 1) (y := (⟨n,y⟩ : Chain (ravelLattice g slope N p))) dp hx hy.1 (by omega)
  have nn : 0 ≤ firstMass g slope N p c x y := diag_nn hs.le hz fx
  apply absorb_power (d := d) (Nat.succ_pos _) (C := C*2*B^(n+(1+(1+n)))) (by positivity)
    jp nn (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith) (by linarith)
  intro high
  refine (est c hc x y hx hy high).trans ?_
  have zcap : secondMass g slope N p c x y ≤ sourceCap B N (1+(1+n)) :=
    capped_diag hz (top p) fr
  have nn' : 0 ≤ C * (2*sourceCap B N n) := by unfold sourceCap; positivity
  refine (mul_le_mul_of_nonneg_left zcap nn').trans_eq ?_
  unfold sourceCap d
  rw [Nat.add_sub_cancel,pow_mul,pow_add B,pow_add (_ ^ 8),mul_pow,mul_pow]
  ring

theorem width_or_subpower (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) (R : ℕ) :
    FixedBlocks g slope m o n R s ∨ Subpower g slope m o n R s := by
  exact (fixed_or_primitive hg hs L sp sm n R).imp_right (primitive_subpower hg hs L sp sm R)

end Recut


end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.width_or_subpower

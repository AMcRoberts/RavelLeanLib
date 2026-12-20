import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeScale

/-! # Uniform comparison of every fixed power with the second returned mass -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


theorem variable_spike_growth (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) {R : ℕ}
    (B : ℕ → ℝ) (bound : ∀ᶠ a in nested, ∀ x : Sites g slope (m a.2) (o a.1) n,
      Window g slope (m a.2) (o a.1) n (2*R) (s/16) x → diag g slope (m a.2) (o a.1) x ≤ B (m a.2))
    (primitive : UniformPrimitive g slope m o n R s) {k : ℕ} (kp : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℝ, 0 < J ∧
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∀ c ≤ R*(N+2), ∀ x : Site (ravelLattice g slope N p), ∀ y : Sites g slope N p n,
        Strip (oddScale s N) c (fun _ : Fin 1 => x) →
        Window g slope N p n R s y → J < firstMass g slope N p c x y →
        firstMass g slope N p c x y ^ (k+2) ≤ C * (2*B N) * secondMass g slope N p c x y := by
  obtain ⟨A,pr⟩ := primitive
  obtain ⟨C,cp,J,jp,recov⟩ := spike_scale k (Nat.cast_nonneg (α := ℝ) A)
    (by positivity : 0 < 64/s*(2*k))
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  have vol := L.volumeMono.tendsto_atTop.comp nested_volume
  have far' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp far
  refine ⟨C,cp,J,jp,?_⟩
  filter_upwards [bound,pr,far.eventually (shrink_steps sp sm),far.eventually env,
    far.eventually_ge_atTop 6,vol.eventually_ge_atTop (3*R),
    far'.eventually_ge_atTop (64/s*k)] with a b prim h e large hi many
  intro N p c hc x y hx hy high
  change 6 ≤ N at large
  change 3*R ≤ p at hi
  change 64/s*k ≤ (N:ℝ) at many
  let W := oddScale (s/16) N
  have du : (N:ℝ)+2 ≤ 64/s*W := h.2.2.2
  have wk : k ≤ W := by
    have z : (k:ℝ) ≤ W := le_of_mul_le_mul_left (by linarith only [du,many])
      (by positivity : 0 < 64/s)
    exact_mod_cast z
  let l := W/k
  have lp : 1 ≤ l := (Nat.le_div_iff_mul_le kp).mpr (by simpa using wk)
  have inset : l*k ≤ W := Nat.div_mul_le_self W k
  have lw : l ≤ W := Nat.div_le_self W k
  have upper : W ≤ 2*k*l := by
    have h₁ : W%k < k := Nat.mod_lt _ kp
    have h₂ : W%k + k*l = W := Nat.mod_add_div W k
    have h₃ : k ≤ k*l := Nat.le_mul_of_pos_right _ lp
    rw [mul_assoc]
    omega
  have scale : (N:ℝ)+2 ≤ 64/s*(2*k)*l := by
    rw [mul_assoc (64/s)]
    exact du.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast upper) (by positivity))
  have big : 3 ≤ half N p :=
    (by omega : 3 ≤ N+2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have fit : 3*(R*(N+2)) ≤ half N p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))
  obtain ⟨f,eq,pre,jet⟩ := anchor_jet hs.le e.2.2.1 big kp inset lp h.2.1 hx hc fit
    hy.1 hy.2 (fun v st sep => b v ⟨by rw [mul_assoc]; exact st,sep⟩)
    (prim _ ⟨c,hc,x,y,hx,hy,rfl⟩)
  have hw : 6*W ≤ N+2 := h.2.2.1
  change f 0 = firstMass g slope N p c x y at eq
  rw [← eq,mul_assoc C]
  exact recov N W l f _ large lw (by omega) scale (by rwa [eq]) pre jet

theorem spike_growth (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (control : ControlledArity g slope m o n)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) {R : ℕ}
    (primitive : UniformPrimitive g slope m o n R s) {k : ℕ} (kp : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℝ, 0 < J ∧
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∀ c ≤ R*(N+2), ∀ x : Site (ravelLattice g slope N p), ∀ y : Sites g slope N p n,
        Strip (oddScale s N) c (fun _ : Fin 1 => x) →
        Window g slope N p n R s y → J < firstMass g slope N p c x y →
        firstMass g slope N p c x y ^ (k+2) ≤ C * secondMass g slope N p c x y := by
  obtain ⟨B,bp,bound⟩ := control (s/16) (by positivity) (by linarith) (2*R)
  obtain ⟨C,cp,J,jp,h⟩ := variable_spike_growth hg hs L sp sm (fun _ => B) bound primitive kp
  exact ⟨C*(2*B),by positivity,J,jp,h⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

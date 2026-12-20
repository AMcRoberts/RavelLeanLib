import Foundations.Substitutions.WilsonTick.RavelCloverNativeLocalAxis

/-! # Uniform oscillation of the original lattice observables near a separated tuple -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


def genericPair (x : Points 2) := ∀ i : Axis, 0 < axisGap x i

variable {N p : ℕ}

theorem physical_gap (x : Fin 2 → Site (ravelLattice g slope N p)) (i : Axis) :
    let z := pairPlace (criticalFamily g slope) N p x
    min (axisGap z i) |2*((p:ℝ)+1)-axisGap z i| =
      radialGap N i (x 1-x 0) := by
  intro z
  let a := x 0 i
  let b := x 1 i
  let D := (N:ℝ)+2
  let l := ravelLattice g slope N p
  have dp : 0 < D := by unfold D; positivity
  have len : (l.val:ℝ) = 2*((p:ℝ)+1)*D := by
    rw [show l.val = _ from ravel_lattice_even slope N p]
    unfold D
    push_cast
    ring
  have dist : axisGap z i =
      D⁻¹ * |(b.valMinAbs:ℝ)-a.valMinAbs| := by
    change |(((N+2:ℕ):ℝ))⁻¹ * (b.valMinAbs:ℝ) - (((N+2:ℕ):ℝ))⁻¹ * (a.valMinAbs:ℝ)| = _
    rw [← mul_sub,abs_mul]
    simp only [Nat.cast_add,Nat.cast_ofNat,abs_of_pos (by positivity : 0 < ((N:ℝ)+2)⁻¹)]
    rfl
  have sz : 2*((p:ℝ)+1) = D⁻¹ * (l.val:ℝ) := by rw [len]; field_simp
  have bd : axisGap z i ≤ 2*((p:ℝ)+1) := by
    rw [dist,sz]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr dp).le
    have u := ZMod.valMinAbs_mem_Ioc a
    have v := ZMod.valMinAbs_mem_Ioc b
    simp only [mem_Ioc] at u v
    have e : |b.valMinAbs-a.valMinAbs| ≤ ((ravelLattice g slope N p).val:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast e
  rw [abs_of_nonneg (sub_nonneg.mpr bd),dist,sz,← mul_sub,
    ← mul_min_of_nonneg _ _ (inv_pos.mpr dp).le,periodic_gap]
  exact (div_eq_inv_mul _ _).symm


private theorem move_axes {x y : Site (ravelLattice g slope N p)} {ε : ℝ}
    (P : Axis → ℝ → Prop) (hx : ∀ i, P i (radialGap N i x))
    (hy : ∀ i, P i (radialGap N i y))
    (step : ∀ i, ∀ u v : Site (ravelLattice g slope N p), (∀ j, j ≠ i → u j = v j) →
      P i (radialGap N i u) → P i (radialGap N i v) →
      |pair g slope N p u 0 - pair g slope N p v 0| < ε) :
    |pair g slope N p x 0 - pair g slope N p y 0| ≤ 4*ε := by
  let f := fun z => pair g slope N p z 0
  have walk (S : Finset Axis) : ∀ z, (∀ i, P i (radialGap N i z)) →
      (∀ i, i ∉ S → z i = y i) → |f z - f y| ≤ (S.card:ℝ) * ε := by
    induction S using Finset.induction_on with
    | empty =>
      intro z hz eq
      have e : z = y := funext fun i => eq i (by simp)
      simp [e]
    | @insert i S hi ih =>
      intro z hz agree
      let w := Function.update z i (y i)
      have hw (j) : P j (radialGap N j w) := by
        by_cases e : j = i
        · subst j
          have e : w i = y i := Function.update_self ..
          simpa only [radialGap,axisTicks,e] using hy i
        · have a : w j = z j := Function.update_of_ne e _ _
          simpa only [radialGap,axisTicks,a] using hz j
      have cont := ih w hw (by
        intro j hj
        by_cases e : j = i
        · subst j; exact Function.update_self ..
        · exact (Function.update_of_ne e _ _).trans (agree j (by simp [e,hj])))
      have mv := step i z w (fun j e => (Function.update_of_ne e _ _).symm) (hz i) (hw i)
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (abs_sub_le (f z) (f w) (f y)).trans ((add_le_add mv.le cont).trans_eq (by ring))
  simpa only [Finset.card_univ,show Fintype.card Axis = 4 by decide,Nat.cast_ofNat] using
    walk Finset.univ x hx (by simp)

abbrev Pairs (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  Fin 2 → Site (ravelLattice g slope N p)

def whereAt (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Pairs g slope N p) :=
  pairPlace (criticalFamily g slope) N p x

def obs (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Pairs g slope N p) :=
  (family g slope).finiteMoment N p (labels 1) x

theorem translate (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, ∀ x : Pairs g slope N p,
      obs g slope N p x = (pair g slope N p (x 1-x 0) 0 : ℂ) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  filter_upwards [moment_one hg hs] with N hm p x
  rw [obs,hm]
  have q := clover_pair_shift (β := W.beta N p) W.haar (x 1-x 0) 0 (x 0)
  rw [sub_add_cancel,zero_add] at q
  exact congrArg Complex.ofReal (congrArg (scale g slope N p ^ 2 * ·) q)

theorem congruent_oscillation (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {z : Points 2} (hz : genericPair z)
    {b : Points 2} (σ : Equiv.Perm Axis)
    (eqv : ∀ i, axisGap b (σ.symm i) = axisGap z i) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ a in nested, ∀ x y : Pairs g slope (m a.2) (o a.1),
      whereAt g slope (m a.2) (o a.1) x ∈ Metric.ball z r →
      whereAt g slope (m a.2) (o a.1) y ∈ Metric.ball b r →
      dist (obs g slope (m a.2) (o a.1) x) (obs g slope (m a.2) (o a.1) y) ≤ ε := by
  choose δ hd step using fun i => axis_modulus hs L R (hz i) (by positivity : 0 < ε/4)
  have near (u : Points 2) (τ : Equiv.Perm Axis) (eq : ∀ i, axisGap u (τ.symm i) = axisGap z i)
      (i : Axis) : ∀ᶠ w in 𝓝 u,
      |axisGap w (τ.symm i) - axisGap z i| ≤ δ i ∧ axisGap w (τ.symm i) < axisGap z i + 1 := by
    have c : ContinuousAt (fun w => axisGap w (τ.symm i)) u := by unfold axisGap; fun_prop
    rw [← eq i]
    filter_upwards [c.eventually (Metric.ball_mem_nhds _ (hd i)),
      c.eventually (gt_mem_nhds (lt_add_one (axisGap u (τ.symm i))))] with w small lt
    exact ⟨by simpa only [Real.dist_eq] using (Metric.mem_ball.mp small).le,lt⟩
  obtain ⟨r,rp,bx⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr (near z 1 (fun _ => rfl)))
  obtain ⟨d,dp,by'⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr (near b σ eqv))
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (L.volumeMono.tendsto_atTop.comp nested_volume)
  refine ⟨min r d,lt_min rp dp,?_⟩
  filter_upwards [eventually_all.mpr step,
    eventually_all.mpr (fun i => big.eventually_ge_atTop (axisGap z i)),
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually (translate hg hs)] with a move room e x y hx hy
  simp only [Function.comp_apply] at e room
  have fit (τ : Equiv.Perm Axis) (w : Pairs g slope (m a.2) (o a.1)) (i : Axis)
      (hw : let u := whereAt g slope (m a.2) (o a.1) w
            |axisGap u (τ.symm i)-axisGap z i| ≤ δ i ∧ axisGap u (τ.symm i) < axisGap z i + 1) :
      |radialGap (m a.2) i (permuteSite τ (w 1-w 0)) - axisGap z i| ≤ δ i := by
    obtain ⟨v,u⟩ := hw
    let q := axisGap (whereAt g slope (m a.2) (o a.1) w) (τ.symm i)
    change |radialGap (m a.2) (τ.symm i) (w 1-w 0) - axisGap z i| ≤ δ i
    have small : q ≤ |2*((o a.1:ℝ)+1)-q| :=
      le_trans (by change q < axisGap z i + 1 at u; linarith [room i]) (le_abs_self _)
    have eq := physical_gap (g := g) (slope := slope) (N := m a.2) (p := o a.1) w (τ.symm i)
    change min q |2*((o a.1:ℝ)+1)-q| = _ at eq
    rw [min_eq_left small] at eq
    rw [← eq]
    exact v
  rw [e _ x,e _ y,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have rot : pair g slope (m a.2) (o a.1) (y 1-y 0) 0 =
      pair g slope (m a.2) (o a.1) (permuteSite σ (y 1-y 0)) 0 :=
    congrArg (scale g slope (m a.2) (o a.1)^2 * ·)
      (clover_pair_permute (β := W.beta (m a.2) (o a.1)) W.haar σ (y 1-y 0) 0)
  rw [rot]
  exact (move_axes (g := g) (slope := slope) (N := m a.2) (p := o a.1)
    (fun i t => |t-axisGap z i| ≤ δ i)
      (fun i => fit 1 x i (bx (Metric.ball_subset_ball (min_le_left _ _) hx) i))
      (fun i => fit σ y i (by' (Metric.ball_subset_ball (min_le_right _ _) hy) i))
      (fun i => move i i)).trans_eq (by ring)

theorem oscillation (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {z : Points 2} (hz : genericPair z) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ a in nested, ∀ x y : Pairs g slope (m a.2) (o a.1),
      whereAt g slope (m a.2) (o a.1) x ∈ Metric.ball z r →
      whereAt g slope (m a.2) (o a.1) y ∈ Metric.ball z r →
      dist (obs g slope (m a.2) (o a.1) x) (obs g slope (m a.2) (o a.1) y) ≤ ε := by
  exact congruent_oscillation hg hs L R hz (b := z) 1 (fun _ => rfl) he

end
end Foundations.Substitutions.WilsonTick.CloverNative

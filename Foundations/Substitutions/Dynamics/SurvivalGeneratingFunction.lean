import Foundations.Substitutions.Dynamics.SurvivalMass

/-! Abel transforms of exact indexed survival and first-exit mass.
The outer weights permit all finite graphs at once, without a uniform
bound on their sizes or on their individual absorption rates. -/

namespace Foundations.Substitutions.Dynamics.SurvivalMass

open Filter Finset
open scoped Topology

noncomputable def survivalSeries (s : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, t ^ m * s m

def firstExit (s : ℕ → ℝ) (m : ℕ) : ℝ := s m - s (m + 1)

private theorem weightedSurvival_summable {s : ℕ → ℝ} {t : ℝ}
    (nonnegative : ∀ m, 0 ≤ s m) (bound : ∀ m, s m ≤ 1)
    (ht : 0 ≤ t) (lt : t < 1) :
    Summable (fun m : ℕ => t ^ m * s m) := by
  apply (summable_geometric_of_lt_one ht lt).of_norm_bounded
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht _) (nonnegative _))]
  exact mul_le_of_le_one_right (pow_nonneg ht _) (bound _)

private theorem exit_telescope (s : ℕ → ℝ) (r : ℕ) :
    (∑ m ∈ range r, firstExit s m) = s 0 - s r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, firstExit]
    ring

/-- The resolvent of survivor mass is expressed by actual first exits.
This identity keeps the missing mass from each indexed row. -/
theorem survivalSeries_eq_firstExit {s : ℕ → ℝ} {t : ℝ}
    (initial : s 0 = 1) (nonnegative : ∀ m, 0 ≤ s m) (bound : ∀ m, s m ≤ 1)
    (ht : 0 ≤ t) (lt : t < 1) :
    (1 - t) * survivalSeries s t = 1 - t * survivalSeries (firstExit s) t := by
  have h := weightedSurvival_summable nonnegative bound ht lt
  have hshift := weightedSurvival_summable (fun m => nonnegative (m + 1))
    (fun m => bound (m + 1)) ht lt
  have split :
      survivalSeries (firstExit s) t =
        survivalSeries s t - ∑' m : ℕ, t ^ m * s (m + 1) := by
    unfold survivalSeries firstExit
    simp only [mul_sub]
    exact h.tsum_sub hshift
  have tail : survivalSeries s t = 1 + t * ∑' m : ℕ, t ^ m * s (m + 1) := by
    unfold survivalSeries
    conv_lhs => rw [h.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, initial, ← tsum_mul_left, pow_succ']
    apply congrArg (1 + ·)
    apply tsum_congr
    intro m
    ring
  rw [split]
  linear_combination tail

theorem survivalSeries_renormalized_bounds {s : ℕ → ℝ} {t : ℝ}
    (nonnegative : ∀ m, 0 ≤ s m) (bound : ∀ m, s m ≤ 1)
    (ht : 0 ≤ t) (lt : t < 1) :
    0 ≤ (1 - t) * survivalSeries s t ∧ (1 - t) * survivalSeries s t ≤ 1 := by
  have z := sub_pos.mpr lt
  constructor
  · exact mul_nonneg z.le (tsum_nonneg (fun m => mul_nonneg (pow_nonneg ht _) (nonnegative m)))
  · have comparison :=
      (weightedSurvival_summable nonnegative bound ht lt).tsum_le_tsum
        (fun m => mul_le_of_le_one_right (pow_nonneg ht _) (bound m))
        (summable_geometric_of_lt_one ht lt)
    rw [tsum_geometric_of_lt_one ht lt] at comparison
    exact (mul_le_mul_of_nonneg_left comparison z.le).trans_eq (mul_inv_cancel₀ z.ne')

theorem survivalSeries_normalized_limit {s : ℕ → ℝ} {b : ℝ}
    (initial : s 0 = 1) (nonnegative : ∀ m, 0 ≤ s m) (bound : ∀ m, s m ≤ 1)
    (limit : Tendsto s atTop (𝓝 b)) :
    Tendsto (fun t : ℝ => (1 - t) * survivalSeries s t) (𝓝[Set.Ioo 0 1] 1) (𝓝 b) := by
  have hab : Tendsto (fun r : ℕ => ∑ m ∈ range r, firstExit s m) atTop (𝓝 (1 - b)) := by
    simpa only [exit_telescope, initial] using tendsto_const_nhds.sub limit
  have loss : Tendsto (survivalSeries (firstExit s)) (𝓝[Set.Ioo 0 1] 1) (𝓝 (1 - b)) := by
    have ls := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hab).mono_left
      (nhdsWithin_mono 1 (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Iio 1 from fun _ hx => hx.2))
    refine ls.congr (fun t => ?_)
    exact tsum_congr (fun m => mul_comm _ _)
  have input : Tendsto (fun t : ℝ => t) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have one : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
    tendsto_const_nhds
  have after := one.sub (input.mul loss)
  have formula :
      (fun t : ℝ => (1 - t) * survivalSeries s t) =ᶠ[𝓝[Set.Ioo 0 1] 1]
        (fun t : ℝ => 1 - t * survivalSeries (firstExit s) t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact survivalSeries_eq_firstExit initial nonnegative bound ht.1.le ht.2
  have stable := after.congr' formula.symm
  convert stable using 1
  ring

/-- Transfer generating function with the same dilation as the
Lambert test, retaining every finite survival horizon. -/
noncomputable def globalSurvivalSeries (w : ℕ → ℝ) (s : ℕ → ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' i : ℕ, w i * z ^ (i + 1) * survivalSeries (s i) (z ^ (i + 1))

/-- Reconstruct the global generating function from child exits;
no Boolean infinite-survival flag is used in this expression. -/
theorem globalSurvivalSeries_eq_firstExit (w : ℕ → ℝ) (s : ℕ → ℕ → ℝ) {z : ℝ}
    (initial : ∀ i, s i 0 = 1) (nonnegative : ∀ i m, 0 ≤ s i m)
    (bounded : ∀ i m, s i m ≤ 1) (hz : 0 ≤ z) (lt : z < 1) :
    globalSurvivalSeries w s z =
      ∑' i : ℕ, w i * (z ^ (i + 1) / (1 - z ^ (i + 1))) *
        (1 - z ^ (i + 1) * survivalSeries (firstExit (s i)) (z ^ (i + 1))) := by
  unfold globalSurvivalSeries
  apply tsum_congr
  intro i
  have small : z ^ (i + 1) < 1 := pow_lt_one₀ hz lt (Nat.succ_ne_zero i)
  rw [← survivalSeries_eq_firstExit (initial i) (nonnegative i) (bounded i)
    (pow_nonneg hz _) small]
  field_simp [ne_of_gt (sub_pos.mpr small)]

noncomputable def dilationFactor (i : ℕ) (z : ℝ) : ℝ :=
  z ^ (i + 1) / ∑ m ∈ range (i + 1), z ^ m

private theorem finiteGeom_ge_one (i : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (1 : ℝ) ≤ ∑ m ∈ range (i + 1), z ^ m := by
  simpa only [pow_zero] using
    (single_le_sum (f := fun m : ℕ => z ^ m) (fun m _ => pow_nonneg hz m)
      (show 0 ∈ range (i + 1) by simp))

private theorem dilationFactor_bounds {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) (i : ℕ) :
    0 ≤ dilationFactor i z ∧ dilationFactor i z ≤ 1 := by
  have b := finiteGeom_ge_one i hz
  have d : 0 < ∑ m ∈ range (i + 1), z ^ m := zero_lt_one.trans_le b
  exact ⟨div_nonneg (pow_nonneg hz _) d.le,
    (div_le_one d).mpr ((pow_le_one₀ hz ht.le).trans b)⟩

private theorem weightedTransfer_eq {w z : ℝ} (hz : 0 ≤ z) (i : ℕ) (s : ℕ → ℝ) :
    (1 - z) * (w * z ^ (i + 1) * survivalSeries s (z ^ (i + 1))) =
      w * dilationFactor i z * ((1 - z ^ (i + 1)) * survivalSeries s (z ^ (i + 1))) := by
  have d : 0 < ∑ m ∈ range (i + 1), z ^ m :=
    zero_lt_one.trans_le (finiteGeom_ge_one i hz)
  rw [← geom_sum_mul_neg z (i + 1)]
  unfold dilationFactor
  field_simp

/-- The one global boundary value is the weighted sum of the actual
terminal survival masses, with no uniform rate assumption. -/
theorem globalSurvivalSeries_boundary {w : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (weights : Summable w) (hw : ∀ i, 0 ≤ w i)
    (initial : ∀ i, s i 0 = 1) (nonnegative : ∀ i m, 0 ≤ s i m)
    (bounded : ∀ i m, s i m ≤ 1) (converges : ∀ i, Tendsto (s i) atTop (𝓝 (b i))) :
    Tendsto (fun z : ℝ => (1 - z) * globalSurvivalSeries w s z)
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (∑' i : ℕ, w i / (i + 1 : ℕ) * b i)) := by
  have term (i : ℕ) :
      Tendsto (fun z : ℝ => w i * dilationFactor i z *
        ((1 - z ^ (i + 1)) * survivalSeries (s i) (z ^ (i + 1))))
        (𝓝[Set.Ioo 0 1] 1) (𝓝 (w i / (i + 1 : ℕ) * b i)) := by
    have pow1 : Tendsto (fun z : ℝ => z ^ (i + 1)) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
      have cont : ContinuousAt (fun z : ℝ => z ^ (i + 1)) 1 := by fun_prop
      simpa only [one_pow] using cont.tendsto.mono_left nhdsWithin_le_nhds
    have powIn : Tendsto (fun z : ℝ => z ^ (i + 1))
        (𝓝[Set.Ioo 0 1] 1) (𝓝[Set.Ioo 0 1] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨pow1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨pow_pos hz.1 _, pow_lt_one₀ hz.1.le hz.2 (by omega)⟩
    have surv := (survivalSeries_normalized_limit (initial i) (nonnegative i)
      (bounded i) (converges i)).comp powIn
    have geom : Tendsto (fun z : ℝ => ∑ m ∈ range (i + 1), z ^ m)
        (𝓝[Set.Ioo 0 1] 1) (𝓝 ((i + 1 : ℕ) : ℝ)) := by
      have hc : ContinuousAt (fun z : ℝ => ∑ m ∈ range (i + 1), z ^ m) 1 := by fun_prop
      simpa only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have nonzero : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have dil := pow1.div geom nonzero
    have wi : Tendsto (fun _ : ℝ => w i) (𝓝[Set.Ioo 0 1] 1) (𝓝 (w i)) :=
      tendsto_const_nhds
    have all := (wi.mul dil).mul surv
    simpa only [dilationFactor, Function.comp_apply, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply,
      one_mul] using all
  have absBound {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
      ‖w i * dilationFactor i z *
        ((1 - z ^ (i + 1)) * survivalSeries (s i) (z ^ (i + 1)))‖ ≤ w i := by
    have d := dilationFactor_bounds hz.1.le hz.2 i
    have p := survivalSeries_renormalized_bounds (t := z ^ (i + 1)) (nonnegative i) (bounded i)
      (pow_nonneg hz.1.le _) (pow_lt_one₀ hz.1.le hz.2 (by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hw i) d.1) p.1)]
    exact (mul_le_of_le_one_right (mul_nonneg (hw i) d.1) p.2).trans
      (mul_le_of_le_one_right (hw i) d.2)
  have limit := tendsto_tsum_of_dominated_convergence weights term (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact absBound hz)
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (∑' i : ℕ, w i * dilationFactor i z *
      ((1 - z ^ (i + 1)) * survivalSeries (s i) (z ^ (i + 1)))) =
      (1 - z) * globalSurvivalSeries w s z
  rw [globalSurvivalSeries, ← tsum_mul_left]
  exact tsum_congr (fun i => (weightedTransfer_eq hz.1.le i (s i)).symm)

section FiniteKernel

variable {Node Edge Act : Type*} [Fintype Node] [Fintype Edge]

/-- If the graph before killing is strongly connected, a single row
that loses mass forces all survivor mass to tend to zero. The comparison
keeps the complete indexed list, including parallel occurrences. -/
theorem connected_kernel_loses_all_mass (base kept : Kernel Node Act Edge) (a : Act)
    (same : ∀ s e, kept.target s a e = base.target s a e)
    (dominated : ∀ s e, kept.weight s a e ≤ base.weight s a e)
    (connected : ∀ s t : Node,
      Relation.ReflTransGen (fun u v => ∃ e, 0 < base.weight u a e ∧ base.target u a e = v) s t)
    (escape : ∃ s, ∑ e, kept.weight s a e < 1) (s : Node) :
    Tendsto (fun r : ℕ => kept.survival a r s) atTop (𝓝 0) := by
  obtain ⟨stop, deficit⟩ := escape
  let profile (u : Node) := ⨅ r : ℕ, kept.survival a r u
  have convergence (u : Node) : Tendsto (fun r : ℕ => kept.survival a r u) atTop (𝓝 (profile u)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun r => kept.survival_antitone_step a r u)
      ⟨0, by rintro _ ⟨r, rfl⟩; exact kept.survival_nonneg a r u⟩
  have nonnegative (u : Node) : 0 ≤ profile u :=
    ge_of_tendsto' (convergence u) (fun r => kept.survival_nonneg a r u)
  have fixed (u : Node) : kept.transfer a profile u = profile u := by
    have response : Tendsto (fun r : ℕ => kept.survival a (r + 1) u) atTop
        (𝓝 (kept.transfer a profile u)) := by
      change Tendsto (fun r : ℕ => ∑ e, kept.weight u a e * kept.survival a r (kept.target u a e))
        atTop (𝓝 (∑ e, kept.weight u a e * profile (kept.target u a e)))
      exact tendsto_finsetSum univ fun e _ =>
        tendsto_const_nhds.mul (convergence (kept.target u a e))
    exact tendsto_nhds_unique response ((convergence u).comp (tendsto_add_atTop_nat 1))
  obtain ⟨peak, _, maxPeak⟩ := (univ : Finset Node).exists_max_image profile
    ⟨stop, mem_univ _⟩
  have bound (u : Node) := maxPeak u (mem_univ u)
  have dead : profile peak = 0 := by
    by_contra nonzero
    have pos := lt_of_le_of_ne (nonnegative peak) (Ne.symm nonzero)
    have propagates (u : Node) (hu : profile u = profile peak) :
        (∑ e, kept.weight u a e) = 1 ∧
        ∀ e, 0 < base.weight u a e → profile (base.target u a e) = profile peak := by
      have compare : profile peak ≤ (∑ e, kept.weight u a e) * profile peak := by
        calc
          profile peak = kept.transfer a profile u := by rw [fixed u, hu]
          _ ≤ (∑ e, kept.weight u a e) * profile peak := by
            rw [Kernel.transfer, sum_mul]
            exact sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (bound _) (kept.nonneg _ _ _)
      have full : (∑ e, kept.weight u a e) = 1 := by
        have ge : 1 ≤ ∑ e, kept.weight u a e :=
          le_of_mul_le_mul_right (by simpa only [one_mul] using compare) pos
        exact le_antisymm (kept.row_le u a) ge
      have baseFull : (∑ e, base.weight u a e) = 1 := by
        refine le_antisymm (base.row_le u a) ?_
        rw [← full]
        exact sum_le_sum (fun e _ => dominated u e)
      have lost : ∑ e, (base.weight u a e - kept.weight u a e) = 0 := by
        rw [sum_sub_distrib, baseFull, full, sub_self]
      have losses := (sum_eq_zero_iff_of_nonneg (fun e _ => sub_nonneg.mpr (dominated u e))).mp lost
      have gaps : ∑ e, kept.weight u a e * (profile peak - profile (kept.target u a e)) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        change (∑ e, kept.weight u a e) * profile peak - kept.transfer a profile u = 0
        rw [full, one_mul, fixed u, hu, sub_self]
      have gapsZero := (sum_eq_zero_iff_of_nonneg (fun e _ =>
        mul_nonneg (kept.nonneg u a e) (sub_nonneg.mpr (bound _)))).mp gaps
      refine ⟨full, fun e live => ?_⟩
      have equal := sub_eq_zero.mp (losses e (mem_univ e))
      have keptLive := equal ▸ live
      exact (by
        rw [← same u e]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp (gapsZero e (mem_univ e))).resolve_left
          (ne_of_gt keptLive))).symm)
    have atPeak {t : Node} (reaches : Relation.ReflTransGen
        (fun u v => ∃ e, 0 < base.weight u a e ∧ base.target u a e = v) peak t) :
        profile t = profile peak := by
      induction reaches with
      | refl => rfl
      | @tail u v _ link prev =>
        obtain ⟨e, live, rfl⟩ := link
        exact (propagates u prev).2 e live
    exact deficit.ne (propagates stop (atPeak (connected peak stop))).1
  have zero : profile s = 0 := le_antisymm ((bound s).trans_eq dead) (nonnegative s)
  simpa only [zero] using convergence s

omit [Fintype Node] in
theorem kernel_conserves_survival (K : Kernel Node Act Edge) (a : Act)
    (rows : ∀ s, ∑ e, K.weight s a e = 1) (n : ℕ) (s : Node) :
    K.survival a n s = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [Kernel.survival, Kernel.transfer, ih, rows]

/-- Killing an indexed child removes its mass from the row, keeping
the same target and all the other indexed weights. -/
noncomputable def killIndexed (K : Kernel Node Act Edge)
    (passes : Node → Act → Edge → Prop) : Kernel Node Act Edge := by
  classical
  exact
    { target := K.target
      weight := fun s a e => if passes s a e then K.weight s a e else 0
      nonneg := by intro s a e; split_ifs; exacts [K.nonneg _ _ _, le_rfl]
      row_le := fun s a => le_trans (sum_le_sum (fun e _ => by
        split_ifs; exacts [le_rfl, K.nonneg _ _ _])) (K.row_le _ _) }

omit [Fintype Node] in
theorem killed_row_is_full_iff (K : Kernel Node Act Edge)
    (passes : Node → Act → Edge → Prop) (s : Node) (a : Act)
    (baseFull : (∑ e, K.weight s a e) = 1) :
    (∑ e, (killIndexed K passes).weight s a e) = 1 ↔
      ∀ e, 0 < K.weight s a e → passes s a e := by
  classical
  have dominated (e : Edge) : (killIndexed K passes).weight s a e ≤ K.weight s a e := by
    unfold killIndexed
    dsimp only
    split_ifs
    · rfl
    · exact K.nonneg _ _ _
  constructor
  · intro full e hpos
    have total : (∑ x, (K.weight s a x - (killIndexed K passes).weight s a x)) = 0 := by
      rw [sum_sub_distrib, baseFull, full, sub_self]
    have same := (sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (dominated x))).mp total
      e (mem_univ _)
    by_contra no
    change K.weight s a e - (if passes s a e then K.weight s a e else 0) = 0 at same
    rw [if_neg no, sub_zero] at same
    exact hpos.ne' same
  · intro all
    rw [← baseFull]
    apply sum_congr rfl
    intro e _
    change (if passes s a e then K.weight s a e else 0) = K.weight s a e
    by_cases yes : passes s a e
    · rw [if_pos yes]
    · rw [if_neg yes]
      exact (le_antisymm (le_of_not_gt (mt (all e) yes)) (K.nonneg _ _ _)).symm

end FiniteKernel

section CountableFamily

variable {Node Edge : ℕ → Type*} [∀ i, Fintype (Node i)] [∀ i, Fintype (Edge i)]

noncomputable def rowIndicator (K : ∀ i, Kernel (Node i) Unit (Edge i)) (i : ℕ) : ℝ := by
  classical
  exact if ∀ s : Node i, ∑ e, (K i).weight s () e = 1 then 1 else 0

theorem survivor_limit_indicator {V E : Type*} [Fintype V] [Fintype E]
    (base kept : Kernel V Unit E) (seed : V)
    (same : ∀ s e, kept.target s () e = base.target s () e)
    (dominated : ∀ s e, kept.weight s () e ≤ base.weight s () e)
    (connected : ∀ s t,
      Relation.ReflTransGen (fun u v => ∃ e, 0 < base.weight u () e ∧
        base.target u () e = v) s t) :
    Tendsto (fun n => kept.survival () n seed) atTop
      (𝓝 (if ∀ s, ∑ e, kept.weight s () e = 1 then 1 else 0)) := by
  classical
  by_cases full : ∀ s, ∑ e, kept.weight s () e = 1
  · have constant : (fun n => kept.survival () n seed) = fun _ => 1 :=
      funext (fun n => kernel_conserves_survival kept () full n seed)
    rw [if_pos full, constant]
    exact tendsto_const_nhds
  · have deficit : ∃ s, ∑ e, kept.weight s () e < 1 := by
      push Not at full
      obtain ⟨s, ne⟩ := full
      exact ⟨s, lt_of_le_of_ne (kept.row_le s ()) ne⟩
    rw [if_neg full]
    exact connected_kernel_loses_all_mass base kept () same dominated connected deficit seed

/-- One boundary value tests all finite connected candidates at once.
Connectivity is required before cuts are killed. The only possible
residue comes from candidates with every indexed row still full. -/
theorem indexed_family_boundary
    (base kept : ∀ i, Kernel (Node i) Unit (Edge i)) (seed : ∀ i, Node i)
    (same : ∀ i s e, (kept i).target s () e = (base i).target s () e)
    (dominated : ∀ i s e, (kept i).weight s () e ≤ (base i).weight s () e)
    (connected : ∀ i s t,
      Relation.ReflTransGen (fun u v => ∃ e, 0 < (base i).weight u () e ∧
        (base i).target u () e = v) s t)
    {w : ℕ → ℝ} (weights : Summable w) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun z : ℝ => (1 - z) * globalSurvivalSeries w
      (fun i n => (kept i).survival () n (seed i)) z)
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (∑' i : ℕ, w i / (i + 1 : ℕ) * rowIndicator kept i)) := by
  classical
  refine globalSurvivalSeries_boundary weights hw (fun _ => rfl)
    (fun i n => (kept i).survival_nonneg () n (seed i))
    (fun i n => (kept i).survival_le_one () n (seed i)) ?_
  intro i
  exact survivor_limit_indicator (base i) (kept i) (seed i) (same i) (dominated i) (connected i)

/-- The original Lambert series is the exact limit of finite-depth
indexed survival, at every fixed parameter in the open interval. -/
theorem lambert_from_indexed_paths
    (base kept : ∀ i, Kernel (Node i) Unit (Edge i)) (seed : ∀ i, Node i)
    (same : ∀ i s e, (kept i).target s () e = (base i).target s () e)
    (dominated : ∀ i s e, (kept i).weight s () e ≤ (base i).weight s () e)
    (connected : ∀ i s t,
      Relation.ReflTransGen (fun u v => ∃ e, 0 < (base i).weight u () e ∧
        (base i).target u () e = v) s t)
    {w : ℕ → ℝ} (weights : Summable w) (hw : ∀ i, 0 ≤ w i)
    {z : ℝ} (hz : 0 ≤ z) (lt : z < 1) :
    Tendsto (fun r : ℕ => ∑' i : ℕ,
      w i * (z ^ (i + 1) / (1 - z ^ (i + 1))) * (kept i).survival () r (seed i))
      atTop (𝓝 (∑' i : ℕ, w i * (z ^ (i + 1) / (1 - z ^ (i + 1))) * rowIndicator kept i)) := by
  have term (i : ℕ) := survivor_limit_indicator (base i) (kept i) (seed i)
    (same i) (dominated i) (connected i)
  apply tendsto_tsum_of_dominated_convergence (bound := fun i => (1 - z)⁻¹ * w i)
    (weights.mul_left _)
  · intro i
    have factor : Tendsto (fun _ : ℕ => w i * (z ^ (i + 1) / (1 - z ^ (i + 1))))
        atTop (𝓝 (w i * (z ^ (i + 1) / (1 - z ^ (i + 1))))) := tendsto_const_nhds
    exact factor.mul (term i)
  · apply Eventually.of_forall
    intro r i
    have hpow : 0 ≤ z ^ (i + 1) := pow_nonneg hz _
    have zpow_le_z : z ^ (i + 1) ≤ z := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hz (pow_le_one₀ hz lt.le)
    have denom : 0 < 1 - z ^ (i + 1) := sub_pos.mpr (zpow_le_z.trans_lt lt)
    have coeff : 0 ≤ w i * (z ^ (i + 1) / (1 - z ^ (i + 1))) :=
      mul_nonneg (hw i) (div_nonneg hpow denom.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg coeff ((kept i).survival_nonneg () r (seed i)))]
    calc
      _ ≤ w i * (z ^ (i + 1) / (1 - z ^ (i + 1))) :=
        mul_le_of_le_one_right coeff ((kept i).survival_le_one () r (seed i))
      _ ≤ w i * (1 / (1 - z)) := by
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply div_le_div_of_nonneg_left hpow (sub_pos.mpr lt) (by linarith) |>.trans
        exact (div_le_div_iff_of_pos_right (sub_pos.mpr lt)).mpr (zpow_le_z.trans lt.le)
      _ = _ := by rw [one_div, mul_comm]

end CountableFamily

end Foundations.Substitutions.Dynamics.SurvivalMass

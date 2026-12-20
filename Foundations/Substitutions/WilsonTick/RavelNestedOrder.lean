import Foundations.Substitutions.WilsonTick.RavelLogWilson
import Foundations.Substitutions.WilsonTick.RavelExpandingWindow

/-! # Full iterated spectral convergence from the two axial sectors

The first coordinate indexes volume, the second indexes mesh. A cofinal
counterexample must still pass any finite list of integer-time comparisons.
-/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills CompactlySupported
noncomputable section

abbrev nested : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem nested_volume : Tendsto Prod.fst nested atTop := by
  exact tendsto_atTop.2 fun k => eventually_curry_iff.mpr
    ((eventually_ge_atTop k).mono fun _ h => Eventually.of_forall fun _ => h)

theorem nested_mesh : Tendsto Prod.snd nested atTop := by
  exact tendsto_atTop.2 fun k => eventually_curry_iff.mpr
    (Eventually.of_forall fun _ => eventually_ge_atTop k)

theorem nested_limit {X : ℕ → ℕ → ℝ} {Y : ℕ → ℝ} {z : ℝ}
    (h : ∀ᶠ i in atTop, Tendsto (X i) atTop (𝓝 (Y i)))
    (v : Tendsto Y atTop (𝓝 z)) :
    Tendsto (fun a => X a.1 a.2) nested (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  rw [eventually_curry_iff]
  filter_upwards [h,Metric.tendsto_nhds.mp v _ (half_pos hp)] with i hi h1
  filter_upwards [Metric.tendsto_nhds.mp hi _ (half_pos hp)] with j h2
  exact lt_of_le_of_lt (dist_triangle _ (Y i) _) ((add_lt_add h2 h1).trans_eq (add_halves ε))

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ} {ρ τ : Measure ℝ}

theorem integer_limits (L : Joint g slope m o F G) (n : ℕ) :
    Tendsto (fun a => ravelTraceSample g slope (traceNormalization g slope)
      (m a.2) (o a.1) ((n:ℝ)+1)) nested (𝓝 (G true ((n:ℝ)+1) + G false ((n:ℝ)+1))) := by
  refine nested_limit (X := fun i j => ravelTraceSample g slope (traceNormalization g slope)
    (m j) (o i) ((n:ℝ)+1)) ?_ ((L.volume true _ (by positivity)).add
      (L.volume false _ (by positivity)))
  filter_upwards [L.volumeMono.tendsto_atTop.eventually_gt_atTop n] with i hi
  have hp : 0 < (n:ℝ)+1 := by positivity
  have fit : (n:ℝ)+1 ∈ timeRange (o i) :=
    ⟨hp,add_lt_add_left (by exact_mod_cast hi) _⟩
  exact mesh_total L _ _ fit _ ((oddScale_tendsto hp.le).comp L.meshMono.tendsto_atTop)

/-- Select a witness from each finite intersection, even when the iterated
filter itself has no countable basis. -/
theorem select_witness {P : ℕ × ℕ → Prop} (bad : ∃ᶠ a in nested, P a)
    {X : ℕ → ℕ × ℕ → ℝ} {Y : ℕ → ℝ} (c : ∀ n, Tendsto (X n) nested (𝓝 (Y n))) :
    ∃ u : ℕ → ℕ × ℕ, (∀ i, P (u i)) ∧ Tendsto (Prod.fst ∘ u) atTop atTop ∧
      Tendsto (Prod.snd ∘ u) atTop atTop ∧
      ∀ n, Tendsto (fun i => X n (u i)) atTop (𝓝 (Y n)) := by
  have pick (i : ℕ) : ∃ a : ℕ × ℕ, P a ∧ i ≤ a.1 ∧ i ≤ a.2 ∧
      ∀ n ∈ Finset.range (i+1), dist (X n a) (Y n) < ((i:ℝ)+1)⁻¹ := by
    have tests : ∀ᶠ a in nested, ∀ n ∈ Finset.range (i+1),
        dist (X n a) (Y n) < ((i:ℝ)+1)⁻¹ :=
      (eventually_all_finset _).mpr fun n _ => Metric.tendsto_nhds.mp (c n) _ (by positivity)
    exact (bad.and_eventually ((nested_volume.eventually_ge_atTop i).and
      ((nested_mesh.eventually_ge_atTop i).and tests))).exists
  choose u h b d e using pick
  refine ⟨u,h,tendsto_atTop_mono b tendsto_id,tendsto_atTop_mono d tendsto_id,fun n => ?_⟩
  have inv : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [eventually_ge_atTop n,inv.eventually (gt_mem_nhds hp)] with i hi he
  exact (e i n (Finset.mem_range.mpr (by omega))).trans he

section
variable {N p : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hp : Tendsto p atTop atTop)
include hN hp in
theorem ordered_address {n : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (lim : Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, 3 ≤ n i ∧ 2*n i ≤ (ravelLattice g slope (N i) (p i)).val := by
  have den : Tendsto (fun i => (N i:ℝ)+2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp hN
  have vol : Tendsto (fun i => (p i:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hp
  have small : Tendsto (fun i => 3*((N i:ℝ)+2)⁻¹) atTop (𝓝 0) := by
    simpa using den.inv_tendsto_atTop.const_mul (3:ℝ)
  filter_upwards [small.eventually (gt_mem_nhds (half_pos ht)),
    lim.eventually (lt_mem_nhds (half_lt_self ht)),lim.eventually (gt_mem_nhds
      (show t < t+1 by linarith)),vol.eventually_ge_atTop (t+1)] with i a b c d
  have lo : (3:ℝ) ≤ n i := le_of_mul_le_mul_right (a.trans b).le (by positivity : 0 < ((N i:ℝ)+2)⁻¹)
  have hi : (n i:ℝ) ≤ ((p i:ℝ)+1)*((N i:ℝ)+2) := by
    apply (div_le_iff₀ (by positivity)).mp
    rw [div_eq_mul_inv]
    exact c.le.trans d
  rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
  exact ⟨by exact_mod_cast lo,Nat.mul_le_mul_left _ (by exact_mod_cast hi)⟩


end

theorem persistent_law (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ)
    {P : ℕ × ℕ → Prop} (bad : ∃ᶠ a in nested, P a) :
    ∃ u : ℕ → ℕ × ℕ, (∀ i, P (u i)) ∧
      Tendsto (fun i => m (u i).2) atTop atTop ∧ Tendsto (fun i => o (u i).1) atTop atTop ∧
      NativeLimit g hs (fun i => m (u i).2) (fun i => o (u i).1) (ρ+τ) := by
  obtain ⟨u,h,hv,hm,dia⟩ := select_witness bad (integer_limits L)
  let N := fun i => m (u i).2
  let p := fun i => o (u i).1
  have hN : Tendsto N atTop atTop := L.meshMono.tendsto_atTop.comp hm
  have hp : Tendsto p atTop atTop := L.volumeMono.tendsto_atTop.comp hv
  obtain ⟨v,hv',σ,S⟩ := native_limit hg hs hN p
  obtain ⟨cut,zero,_,total,_⟩ := split_total hg hs L hr ht
  have far := hN.comp hv'.tendsto_atTop
  have big := hp.comp hv'.tendsto_atTop
  have eq : σ = ρ+τ := by
    apply energy_ext S.cut cut S.pos zero
    intro n
    let t := (n:ℝ)+1
    have pos : 0 < t := by unfold t; positivity
    have time : Tendsto (fun i => readTime (N (v i)) t) atTop (𝓝 t) := by
      simpa only [readTime,wilsonTime,oddAddress,div_eq_mul_inv,Function.comp_def] using
        (oddScale_tendsto pos.le).comp far
    let Y := fun i => cooled (spectralLaw g hs.le (traceNormalization g slope)
      (N (v i)) (p (v i))) (readTime (N (v i)) t)
    have low : Tendsto Y atTop (𝓝 (energyRead σ t)) := S.moving _ pos _ time
    have den : Tendsto (fun i => ((p (v i)):ℝ)+1) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp big
    have up := ((time.div_atTop den).const_add 1).mul low
    rw [add_zero,one_mul] at up
    have lim : Tendsto (fun i => ravelTraceSample g slope (traceNormalization g slope)
        (N (v i)) (p (v i)) t) atTop (𝓝 (energyRead σ t)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
      · exact ((ordered_address (g := g) (slope := slope) (n := fun i => oddAddress (N (v i)) t) far big pos time).and (far.eventually_ge_atTop 1)).mono fun i hi =>
          (spectralLaw_bounds hs.le _ hi.2 hi.1.1 hi.1.2).1
      · exact ((ordered_address (g := g) (slope := slope) (n := fun i => oddAddress (N (v i)) t) far big pos time).and (far.eventually_ge_atTop 1)).mono fun i hi =>
          (spectralLaw_bounds hs.le _ hi.2 hi.1.1 hi.1.2).2
    rw [total _ pos]
    exact tendsto_nhds_unique lim ((dia n).comp hv'.tendsto_atTop)
  subst σ
  exact ⟨u ∘ v,fun i => h _,far,big,S⟩

end
end Foundations.Substitutions.WilsonTick.CloverSplit

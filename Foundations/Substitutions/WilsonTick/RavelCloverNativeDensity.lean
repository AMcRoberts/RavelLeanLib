import Foundations.Substitutions.WilsonTick.RavelCloverNativeObservable

/-! # Identifying the Wilson density by local differentiation -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H K : Points 2 → ℂ}

open Metric
open scoped ContDiff

theorem generic_ae : ∀ᵐ x : Points 2, genericPair x := by
  apply ae_all_iff.mpr
  intro i
  let D : Points 2 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 1 i - x 0 i
      map_add' := by intro x y; simp; ring
      map_smul' := by intro a x; simp; ring }
  have nt : LinearMap.ker D ≠ ⊤ := by
    let z : Points 2 := WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun _ => if j = 1 then 1 else 0))
    intro h
    have hz : z ∈ LinearMap.ker D := by rw [h]; trivial
    change z 1 i - z 0 i = 0 at hz
    norm_num [z] at hz
  rw [ae_iff]
  exact measure_mono_null (t := (LinearMap.ker D : Set (Points 2)))
    (fun x hx => not_not.mp (abs_pos.not.mp hx)) (Measure.addHaar_submodule volume _ nt)

def lens (x : Points 2) (r : ℝ) : ContDiffBump x :=
  if h : 0 < r then ⟨r/2,r,half_pos h,half_lt_self h⟩
  else ⟨1,2,one_pos,one_lt_two⟩

theorem differentiate {f : Points 2 → ℂ} (hf : Integrable f) :
    ∀ᵐ x : Points 2, Tendsto
      (fun r => ∫ y, (lens x r).normed volume y • f y) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    hf.locallyIntegrable] with x hx
  have a := hx.comp (Besicovitch.tendsto_filterAt volume x)
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    (2 ^ Module.finrank ℝ (Points 2)) a
  · exact Eventually.of_forall fun _ => hf.integrableOn
  · simp only [ContDiffBump.integral_normed]
    exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [ContDiffBump.support_normed_eq]
    simpa [lens,show 0 < r from hr] using (ball_subset_closedBall (x := x) (ε := r))
  · filter_upwards [self_mem_nhdsWithin] with r hr y
    have hr' : 0 < r := hr
    rw [abs_of_nonneg ((lens x r).nonneg_normed _)]
    have b := (lens x r).normed_le_div_measure_closedBall_rOut volume 2
      (by simp [lens,hr']; linarith) y
    simpa [lens,hr'] using b

theorem local_integrable_patch (P : PairLimit g slope m hm o H)
    {x : Points 2} (hx : genericPair x) :
    ∃ U : Set (Points 2), IsOpen U ∧ x ∈ U ∧
      ∃ f : Points 2 → ℂ, Integrable f ∧ EqOn f H U := by
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp
    ((WilsonFamily.separated 2).isOpen.mem_nhds (separated hx))
  let u : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have eq : Function.support (fun y => (u y : ℂ)) = Function.support u := by
    ext y; simp
  let t : WilsonFamily.SeparatedTest 2 :=
    ⟨fun y => (u y : ℂ), Complex.ofRealCLM.contDiff.comp u.contDiff,
      by unfold HasCompactSupport tsupport; rw [eq]; exact u.hasCompactSupport,
      by
        unfold tsupport
        rw [eq, ← tsupport, u.tsupport_eq]
        exact (closedBall_subset_ball (half_lt_self rp)).trans b⟩
  refine ⟨ball x u.rIn,isOpen_ball,mem_ball_self u.rIn_pos,
    _,(P.2 t).1,fun y hy => ?_⟩
  change (u y : ℂ) * H y = H y
  rw [u.one_of_mem_closedBall (ball_subset_closedBall hy),Complex.ofReal_one,one_mul]

theorem patch_limit (k : PairFunction g slope m o H K) {x : Points 2}
    (hx : genericPair x) {f : Points 2 → ℂ} (eq : f =ᶠ[𝓝 x] H) :
    Tendsto (fun r => ∫ y, (lens x r).normed volume y • f y) (𝓝[>] 0) (𝓝 (K x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,dp,e⟩ := k.localized x hx ε he
  obtain ⟨a,ap,b⟩ := Metric.mem_nhds_iff.mp
    (inter_mem eq ((WilsonFamily.separated 2).isOpen.mem_nhds (separated hx)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min dp ap))] with r hr small
  have rp : 0 < r := hr
  have h := lt_min_iff.mp (show r < min d a from small)
  let u := lens x r
  have supp : tsupport (u.normed volume) ⊆ closedBall x r := by
    rw [u.tsupport_normed_eq]
    exact le_of_eq (by simp [u,lens,rp])
  let w : LocalTest x d := ⟨u.normed volume,u.contDiff_normed,u.hasCompactSupport_normed,
    u.nonneg_normed,u.integral_normed,supp.trans (closedBall_subset_ball h.1),
    fun y hy => (b (closedBall_subset_ball h.2 (supp hy))).2⟩
  have same : (∫ y, u.normed volume y • f y) = average w H := by
    apply integral_congr_ae
    filter_upwards with y
    change u.normed volume y • f y = (u.normed volume y : ℂ) * H y
    rw [← Complex.real_smul]
    by_cases z : u.normed volume y = 0
    · simp [z]
    have ey : f y = H y := (b (closedBall_subset_ball h.2 (supp (subset_tsupport _ z)))).1
    rw [ey]
  exact same.symm ▸ e d le_rfl w

theorem density_eq (P : PairLimit g slope m hm o H) (k : PairFunction g slope m o H K) :
    H =ᵐ[volume] K := by
  let A := {x : Points 2 | genericPair x}
  choose U op mem f hf eq using fun x : A => local_integrable_patch P x.property
  obtain ⟨c,hc,cov⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover
    U op (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  filter_upwards [generic_ae,ae_ball_iff hc |>.mpr
    (fun i _ => differentiate (hf i))] with x hx diff
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (cov hx)
  have near : f i =ᶠ[𝓝 x] H := Filter.mem_of_superset ((op i).mem_nhds xi) (fun y hy => eq i hy)
  exact (eq i xi).symm.trans (tendsto_nhds_unique (diff i hi) (patch_limit k hx near))

theorem continuous_pair_limit (P : PairLimit g slope m hm o H)
    (k : PairFunction g slope m o H K) : PairLimit g slope m hm o K := by
  have e := density_eq P k
  refine ⟨P.1.congr e,fun t => ?_⟩
  obtain ⟨hi,hp,row,a,b⟩ := P.2 t
  have z : (fun x => t x * H x) =ᵐ[volume] (fun x => t x * K x) :=
    e.mono fun x h => congrArg (t x * ·) h
  exact ⟨hi.congr z,hp,row,a,by rw [← integral_congr_ae z]; exact b⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative

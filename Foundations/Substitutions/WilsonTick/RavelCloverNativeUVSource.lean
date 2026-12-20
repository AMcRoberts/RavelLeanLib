import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVLimit

/-! # The physical and tangent profiles on precisely the same lattice sequence -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

theorem physical_uniform (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ a in nested, ∀ t ∈ Icc δ traceRadius, |sample g slope m o a t - G t| < δ := by
  apply (isCompact_Icc (a := δ) (b := traceRadius)).induction_on
    (p := fun S => ∀ᶠ a in nested, ∀ t ∈ S, |sample g slope m o a t - G t| < δ)
  · simp
  · exact fun _ _ sub e => e.mono fun _ q t ht => q t (sub ht)
  · exact fun _ _ u v => (u.and v).mono fun _ h t ht =>
      ht.elim (fun a => h.1 t a) (fun b => h.2 t b)
  intro t ht
  have tp := dp.trans_le ht.1
  have cont := (trace_shape hg hs L R).1.continuousAt (Ioi_mem_nhds tp)
  have lim := ((moving_read hg hs L R tp ht.2).sub (cont.tendsto.comp tendsto_snd)).abs
  rw [sub_self,abs_zero] at lim
  obtain ⟨_,ha,V,hV,small⟩ := eventually_prod_iff.mp (lim.eventually (gt_mem_nhds dp))
  exact ⟨{z | V z},mem_nhdsWithin_of_mem_nhds hV,ha.mono fun _ e _ z => small e z⟩

def guardRadius (i : ℕ) := ((i:ℝ)+1)⁻¹

def Aligned (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ) (r : ℕ → ℝ) (G : ℝ → ℝ) :=
  ∀ i, r i < guardRadius i ^ 2 ∧
    ∀ t ∈ Icc (guardRadius i) traceRadius, |atTime g slope (N i) (p i) t - G t| < guardRadius i

theorem aligned_run (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ)
    (inter : Intermediate g slope m o) :
    ∃ u v : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
      ∃ r, Run g slope (m ∘ u) (o ∘ v) r ∧
        Aligned g slope (m ∘ u) (o ∘ v) r G := by
  have hm := L.meshMono
  have ho := L.volumeMono
  let δ := fun i : ℕ => ((i:ℝ)+1)⁻¹
  have dp (i) : 0 < δ i := by unfold δ; positivity
  have down : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have ex (i : ℕ) : ∃ a : ℕ × ℕ, i ≤ a.1 ∧ i ≤ a.2 ∧
      (∀ t ∈ Icc (δ i) traceRadius, |sample g slope m o a t - G t| < δ i) ∧
      ∃ t ∈ Ioo (0:ℝ) (δ i ^ 2), BandAt g slope m o a t ∧
        (i:ℝ) < resolution (m a.2) t ∧ 1-δ i < signal g slope (m a.2) (o a.1) t := by
    obtain ⟨a,h,h₁,h₂,h₃⟩ := ((inter _ (pow_pos (dp i) 2) i (1-δ i) (by linarith [dp i])).and
      ((CloverSplit.nested_volume.eventually_ge_atTop i).and
        ((nested_mesh.eventually_ge_atTop i).and (physical_uniform hg hs L R (dp i))))).exists
    exact ⟨a,h₁,h₂,h₃,h⟩
  choose a hv hu matchG t mem band ticks high using ex
  have um : Tendsto (fun i => (a i).2) atTop atTop := tendsto_atTop_mono hu tendsto_id
  have vm : Tendsto (fun i => (a i).1) atTop atTop := tendsto_atTop_mono hv tendsto_id
  refine ⟨_,_,um,vm,t,?_,fun i => ⟨(mem i).2,matchG i⟩⟩
  refine ⟨hm.tendsto_atTop.comp um,ho.tendsto_atTop.comp vm,
    fun i => ⟨(mem i).1,(band i).2.1⟩,?_,?_,?_⟩
  · have d2 : Tendsto (fun i => δ i ^ 2) atTop (𝓝 0) := by simpa using down.pow 2
    exact squeeze_zero (fun i => (mem i).1.le) (fun i => (mem i).2.le) d2
  · exact tendsto_atTop_mono (fun i => (ticks i).le) tendsto_natCast_atTop_atTop
  have low := down.const_sub 1
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (Eventually.of_forall fun i => (high i).le) ?_
  filter_upwards [(hm.tendsto_atTop.comp um).eventually (scale_exact hg hs)] with i e
  have j : 1 ≤ oddScale (t i) (m (a i).2) := by
    apply Nat.le_floor
    push_cast
    linarith only [(band i).2.2.1]
  exact (e _).1 _ (mem i).1 (band i).2.1 j


end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative

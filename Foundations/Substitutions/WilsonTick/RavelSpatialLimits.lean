import Foundations.Substitutions.WilsonTick.RavelSpatialProfiles

/-! # Ordered mesh and volume limits with arbitrary spatial placements -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α : Type*} (D : SiteSchedule g slope α)

def SpatialMesh (φ : ℕ → ℕ) (F : α → ℕ → ℝ → ℝ) : Prop :=
  ∀ a p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
    Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
    Tendsto (fun i => spatialEntry g slope (traceNormalization g slope) (φ i) p
      (D a (φ i) p) (j i)) atTop (𝓝 (F a p t))

theorem spatial_moving (hg : g.IsSimple) (hs : 0 < slope) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {F : α → ℕ → ℝ → ℝ} (base : ∀ a p t, t ∈ timeRange p →
      Tendsto (fun i => shiftedSample D a (φ i) p t) atTop (𝓝 (F a p t))) :
    SpatialMesh D φ F := by
  intro a p t ht j hj
  let Z := traceNormalization g slope
  let A := fun i => spatialEntry g slope Z (φ i) p (D a (φ i) p) (j i)
  let B := fun i => shiftedSample D a (φ i) p t
  have close : Tendsto (fun i => A i - B i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have s := half_pos ht.1
    have fit := (half_lt_self ht.1).trans ht.2
    have m := ravel_trace_physical_modulus hs.le Z p φ hφ.tendsto_atTop s
      (show t/2 < min t t by rw [min_self]; exact half_lt_self ht.1)
      (by rw [max_self]; exact ht.2)
      hj ((oddScale_tendsto ht.1.le).comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually ((envelope_cutoff hg hs _ s).mono fun _ h => h p fit))
      (half_pos he)
    have lo : Tendsto (fun i => ((φ i:ℝ)+2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp
        hφ.tendsto_atTop).inv_tendsto_atTop
    filter_upwards [m,hφ.tendsto_atTop.eventually (oddScale_eventually ht.1 ht.2),
      hj.eventually (gt_mem_nhds ht.2),hj.eventually (lt_mem_nhds (half_lt_self ht.1)),
      lo.eventually (gt_mem_nhds s)] with i b h upper lower small
    simp only [max_self,min_self,sub_self,zero_div,mul_zero,zero_add] at b
    have up : 2*j i+1 ≤ (p+1)*(φ i+2) := by
      have e := (div_lt_iff₀ (by positivity : 0 < (φ i:ℝ)+2)).mp upper
      exact_mod_cast e.le
    have low : 1 ≤ j i := by
      by_contra! e
      have eq : oddTraceTime (φ i) (j i) = ((φ i:ℝ)+2)⁻¹ := by
        simp [oddTraceTime,show j i = 0 by omega,one_div]
      exact (not_lt_of_ge ((eq.le.trans small.le))) lower
    rw [Real.dist_eq,sub_zero]
    rcases le_total (j i) (oddScale t (φ i)) with le|le
    · exact (spatialEntry_drop Z _ _ hs.le (D a (φ i) p) low le h.2).trans_lt
        ((le_abs_self _).trans_lt (b.trans_lt (half_lt_self he)))
    · rw [abs_sub_comm]
      rw [abs_sub_comm] at b
      exact (spatialEntry_drop Z _ _ hs.le (D a (φ i) p) h.1 le up).trans_lt
        ((le_abs_self _).trans_lt (b.trans_lt (half_lt_self he)))
  simpa only [zero_add,sub_add_cancel,A,B,Z] using close.add (base a p t ht)

theorem spatial_limits [Countable α] (hg : g.IsSimple) (hs : 0 < slope)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : α → ℕ → ℝ → ℝ, SpatialMesh D (φ ∘ ψ) F ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : α → ℝ → ℝ,
      (∀ a, ContinuousOn (G a) (Ioi 0)) ∧
      ∀ a t, 0 < t → Tendsto (fun i => F a (p (q i)) t) atTop (𝓝 (G a t)) := by
  obtain ⟨ψ,hψ,F,h⟩ := extract_spatial_mesh hg hs D hφ
  have m := (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ,hψ,F,spatial_moving D hg hs (hφ.comp hψ) h,fun p hp => ?_⟩
  let A := fun i a => F a (p i)
  have large (x : ℝ) (hx : 0 < x) : ∀ᶠ i in atTop, x ∈ timeRange (p i) :=
    ((tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop x).mono
      fun i b => ⟨hx,by change x < (p i:ℝ) at b; linarith⟩
  have b (a : α) (x : ℝ) (hx : 0 < x) : ∃ C : ℝ, ∀ᶠ i in atTop, |A i a x| ≤ C := by
    refine ⟨traceCap x,?_⟩
    filter_upwards [large x hx] with i hi
    apply le_of_tendsto (h a _ _ hi).abs
    filter_upwards [m.eventually (shift_bound hs D a hi),m.eventually (envelope_cutoff hg hs x hx)]
      with n e f
    exact e.trans (f _ hi.2)
  have c (a : α) (x : ℝ) (hx : 0 < x) (ε : ℝ) (he : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ Ioi (0:ℝ), |y-x| < δ → ∀ᶠ i in atTop, |A i a y - A i a x| ≤ ε := by
    obtain ⟨δ,hd,v⟩ := shift_modulus hg hs D a hx he
    refine ⟨δ,hd,fun y hy le => ?_⟩
    filter_upwards [large x hx,large y hy] with i px py
    exact le_of_tendsto ((h a _ _ py).sub (h a _ _ px)).abs (m.eventually (v y le _ px py))
  exact extract_trace_profiles (fun _ => Ioi (0:ℝ)) (fun _ => isOpen_Ioi) A b c

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spatial_limits

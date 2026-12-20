import Foundations.Substitutions.WilsonTick.RavelSpatialEnvelope

/-! # Compactness for spatial probes controlled by the axial trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α : Type*}

abbrev SiteSchedule (g : GaugeGroup) (slope : ℝ) (α : Type*) :=
  ∀ (_ : α) (N p : ℕ), spatialSite (ravelLattice g slope N p)

def shiftedSample (D : SiteSchedule g slope α) (a : α) (N p : ℕ) (t : ℝ) :=
  spatialEntry g slope (traceNormalization g slope) N p (D a N p) (oddScale t N)

def timeRange (p : ℕ) := Ioo (0:ℝ) ((p:ℝ)+1)

theorem shift_bound (hs : 0 < slope) (D : SiteSchedule g slope α) (a : α)
    {p : ℕ} {t : ℝ} (ht : t ∈ timeRange p) :
    ∀ᶠ N in atTop, |shiftedSample D a N p t| ≤
      ravelTraceSample g slope (traceNormalization g slope) N p t := by
  filter_upwards [oddScale_eventually ht.1 ht.2] with N h
  exact spatialEntry_bound _ _ _ hs.le _ h.1 h.2

theorem shift_change (hs : 0 < slope) (D : SiteSchedule g slope α) (a : α)
    {p : ℕ} {x y : ℝ} (hx : x ∈ timeRange p) (hy : y ∈ timeRange p) :
    let A := ravelTraceSample g slope (traceNormalization g slope)
    ∀ᶠ N in atTop, |shiftedSample D a N p y - shiftedSample D a N p x| ≤
      |A N p y - A N p x| := by
  intro A
  filter_upwards [oddScale_eventually hx.1 hx.2,oddScale_eventually hy.1 hy.2] with N bx by'
  rcases le_total (oddScale y N) (oddScale x N) with le|le
  · exact (spatialEntry_drop _ _ _ hs.le (D a N p) by'.1 le bx.2).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (A N p y)]
    exact (spatialEntry_drop _ _ _ hs.le (D a N p) bx.1 le by'.2).trans (le_abs_self _)

theorem shift_modulus (hg : g.IsSimple) (hs : 0 < slope) (D : SiteSchedule g slope α) (a : α)
    {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, |y-x| < δ → ∀ p, x ∈ timeRange p → y ∈ timeRange p →
      ∀ᶠ N in atTop, |shiftedSample D a N p y - shiftedSample D a N p x| ≤ ε := by
  let s := x/2
  have sp : 0 < s := half_pos hx
  have sx : s < x := half_lt_self hx
  let B : ℝ := traceCap s
  let F := fun y => B * ((max y x - min y x)/(min y x - s))
  have c : ContinuousAt F x := by
    unfold F
    fun_prop (disch := simpa using (sub_pos.mpr sx).ne')
  have eq : F x = 0 := by simp [F]
  have good : ∀ᶠ y in 𝓝 x, s < y ∧ F y < ε :=
    (lt_mem_nhds sx : ∀ᶠ y in 𝓝 x, s < y).and (c.eventually (gt_mem_nhds (eq.symm ▸ he)))
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨δ,hd,fun y le p px py => ?_⟩
  rw [← Real.dist_eq] at le
  obtain ⟨sy,small⟩ := h le
  have before := lt_min sy sx
  have fit := max_lt py.2 px.2
  have b := ravel_trace_physical_modulus hs.le (traceNormalization g slope) p id
    tendsto_id sp before fit (oddScale_tendsto py.1.le) (oddScale_tendsto px.1.le)
    ((envelope_cutoff hg hs s sp).mono fun N hN => hN p (sx.trans px.2))
    (sub_pos.mpr small)
  filter_upwards [shift_change hs D a px py,b] with N h1 h2
  exact h1.trans (h2.trans (le_of_eq (add_sub_cancel _ _)))

theorem extract_spatial_mesh [Countable α] (hg : g.IsSimple) (hs : 0 < slope)
    (D : SiteSchedule g slope α) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : α → ℕ → ℝ → ℝ,
      ∀ a p t, t ∈ timeRange p →
        Tendsto (fun n => shiftedSample D a (φ (ψ n)) p t) atTop (𝓝 (F a p t)) := by
  let A := fun n (i : α × ℕ) => shiftedSample D i.1 (φ n) i.2
  have ub (i : α × ℕ) (x : ℝ) (hx : x ∈ timeRange i.2) :
      ∃ C : ℝ, ∀ᶠ n in atTop, |A n i x| ≤ C := by
    refine ⟨traceCap x,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (shift_bound hs D i.1 hx),
      hφ.tendsto_atTop.eventually (envelope_cutoff hg hs _ hx.1)] with N b h
    exact b.trans (h i.2 hx.2)
  have modl (i : α × ℕ) (x : ℝ) (hx : x ∈ timeRange i.2) (ε : ℝ) (he : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ timeRange i.2, |y-x| < δ →
        ∀ᶠ n in atTop, |A n i y - A n i x| ≤ ε := by
    obtain ⟨δ,hδ,m⟩ := shift_modulus hg hs D i.1 hx.1 he
    exact ⟨δ,hδ,fun y hy near => hφ.tendsto_atTop.eventually (m y near _ hx hy)⟩
  obtain ⟨ψ,hψ,F,_,v⟩ := extract_trace_profiles (fun i : α × ℕ => timeRange i.2)
    (fun _ => isOpen_Ioo) A ub modl
  exact ⟨ψ,hψ,fun a p => F (a,p),fun a p => v (a,p)⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.extract_spatial_mesh

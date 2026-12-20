import Foundations.Substitutions.WilsonTick.RavelCloverNativeModulus

/-! # Shared positive-time limits for the retained scalar -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


def atTime (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t : ℝ) :=
  read g slope N p (oddAddress N t)

def Mesh (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (F : ℕ → ℝ → ℝ) :=
  ∀ p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
    Tendsto (fun i => oddTraceTime (m i) (j i)) atTop (𝓝 t) →
    Tendsto (fun i => read g slope (m i) p (2*j i+1)) atTop (𝓝 (F p t))

theorem shift_modulus (hg : g.IsSimple) (hs : 0 < slope)
    {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, |y-x| < δ → ∀ p, x ∈ timeRange p → y ∈ timeRange p →
      ∀ᶠ N in atTop, |atTime g slope N p y - atTime g slope N p x| ≤ ε := by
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
  have b := physical_modulus (g := g) hs.le p id
    tendsto_id sp before fit (oddScale_tendsto py.1.le) (oddScale_tendsto px.1.le)
    ((cutoff hg hs s sp).mono fun N hN => (le_abs_self _).trans (hN p (sx.trans px.2)))
    (sub_pos.mpr small)
  exact b.mono fun _ h2 => h2.trans (le_of_eq (add_sub_cancel _ _))

theorem moving (hg : g.IsSimple) (hs : 0 < slope) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {F : ℕ → ℝ → ℝ} (base : ∀ p t, t ∈ timeRange p →
      Tendsto (fun i => atTime g slope (φ i) p t) atTop (𝓝 (F p t))) :
    Mesh g slope φ F := by
  intro p t ht j hj
  let A := fun i => read g slope (φ i) p (2*j i+1)
  let B := fun i => atTime g slope (φ i) p t
  have close : Tendsto (fun i => A i - B i) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have s := half_pos ht.1
    have fit := (half_lt_self ht.1).trans ht.2
    have m := physical_modulus (g := g) hs.le p φ hφ.tendsto_atTop s
      (show t/2 < min t t by rw [min_self]; exact half_lt_self ht.1)
      (by rw [max_self]; exact ht.2)
      hj ((oddScale_tendsto ht.1.le).comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually ((cutoff hg hs _ s).mono fun _ h =>
        (le_abs_self _).trans (h p fit))) (half_pos he)
    filter_upwards [m] with i b
    simp only [max_self,min_self,sub_self,zero_div,mul_zero,zero_add] at b
    rw [Real.dist_eq,sub_zero]
    exact b.trans_lt (half_lt_self he)
  simpa only [zero_add,sub_add_cancel,A,B] using close.add (base p t ht)

theorem axial_limits (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ F : ℕ → ℝ → ℝ, Mesh g slope m F ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : ℝ → ℝ,
      ∀ t, 0 < t → Tendsto (fun i => F (p (q i)) t) atTop (𝓝 (G t)) := by
  obtain ⟨m,hm,F,_,b⟩ := extract_trace_profiles timeRange (fun _ => isOpen_Ioo)
    (atTime g slope)
    (fun p t ht => ⟨traceCap t,(cutoff hg hs t ht.1).mono fun _ h => h p ht.2⟩)
    (by
      intro p x hx ε he
      obtain ⟨δ,hd,h⟩ := shift_modulus hg hs hx.1 he
      exact ⟨δ,hd,fun y hy le => h y le p hx hy⟩)
  refine ⟨m,hm,F,moving hg hs hm b,fun p hp => ?_⟩
  have large (x : ℝ) (hx : 0 < x) : ∀ᶠ i in atTop, x ∈ timeRange (p i) :=
    ((tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop x).mono
      fun i v => ⟨hx,by change x < (p i:ℝ) at v; linarith⟩
  obtain ⟨q,hq,G,_,v⟩ := extract_trace_profiles (fun _ : Unit => Ioi (0:ℝ))
    (fun _ => isOpen_Ioi) (fun i _ => F (p i))
    (by
      intro _ t ht
      refine ⟨traceCap t,?_⟩
      filter_upwards [large t ht] with i hi
      exact le_of_tendsto (b _ _ hi).abs
        (hm.tendsto_atTop.eventually ((cutoff hg hs t ht).mono fun _ e => e _ hi.2)))
    (by
      intro _ x hx ε he
      obtain ⟨δ,hd,v⟩ := shift_modulus hg hs hx he
      refine ⟨δ,hd,fun y hy le => ?_⟩
      filter_upwards [large x hx,large y hy] with i px py
      exact le_of_tendsto ((b _ _ py).sub (b _ _ px)).abs
        (hm.tendsto_atTop.eventually (v y le _ px py)))
  exact ⟨q,hq,G (),v ()⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative

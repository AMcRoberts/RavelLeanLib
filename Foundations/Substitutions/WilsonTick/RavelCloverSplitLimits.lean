import Foundations.Substitutions.WilsonTick.RavelCloverSplitOrder

/-! # Joint compactness for the two complementary reflection sectors -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
namespace CloverSplit
variable {g : GaugeGroup} {slope : ℝ}

def sample (g : GaugeGroup) (slope : ℝ) (a : Bool) (N p : ℕ) (t : ℝ) :=
  value g slope a N p (2*oddScale t N+1)

theorem bound (hs : 0 < slope) (a : Bool)
    {p : ℕ} {t : ℝ} (ht : t ∈ timeRange p) :
    ∀ᶠ N in atTop, |sample g slope a N p t| ≤
      ravelTraceSample g slope (traceNormalization g slope) N p t := by
  filter_upwards [oddScale_eventually ht.1 ht.2] with N h
  have pos (b) := (order (g := g) b hs.le N p h.1 le_rfl h.2).1
  rw [sample,abs_of_nonneg (pos a),ravelTraceSample,← value_total]
  cases a
  · exact le_add_of_nonneg_left (pos true)
  · exact le_add_of_nonneg_right (pos false)

theorem shift_change (hs : 0 < slope) (a : Bool)
    {p : ℕ} {x y : ℝ} (hx : x ∈ timeRange p) (hy : y ∈ timeRange p) :
    let A := ravelTraceSample g slope (traceNormalization g slope)
    ∀ᶠ N in atTop, |sample g slope a N p y - sample g slope a N p x| ≤
      |A N p y - A N p x| := by
  intro A
  filter_upwards [oddScale_eventually hx.1 hx.2,oddScale_eventually hy.1 hy.2] with N bx by'
  rcases le_total (oddScale y N) (oddScale x N) with le|le
  · exact (drop (g := g) a hs.le N p by'.1 le bx.2).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (A N p y)]
    exact (drop (g := g) a hs.le N p bx.1 le by'.2).trans (le_abs_self _)

theorem shift_modulus (hg : g.IsSimple) (hs : 0 < slope) (a : Bool)
    {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, |y-x| < δ → ∀ p, x ∈ timeRange p → y ∈ timeRange p →
      ∀ᶠ N in atTop, |sample g slope a N p y - sample g slope a N p x| ≤ ε := by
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
  filter_upwards [shift_change (g := g) hs a px py,b] with N h1 h2
  exact h1.trans (h2.trans (le_of_eq (add_sub_cancel _ _)))

theorem extract_mesh (hg : g.IsSimple) (hs : 0 < slope)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : Bool → ℕ → ℝ → ℝ,
      ∀ a p t, t ∈ timeRange p →
        Tendsto (fun n => sample g slope a (φ (ψ n)) p t) atTop (𝓝 (F a p t)) := by
  let A := fun n (i : Bool × ℕ) => sample g slope i.1 (φ n) i.2
  have ub (i : Bool × ℕ) (x : ℝ) (hx : x ∈ timeRange i.2) :
      ∃ C : ℝ, ∀ᶠ n in atTop, |A n i x| ≤ C := by
    refine ⟨traceCap x,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (bound (g := g) hs i.1 hx),
      hφ.tendsto_atTop.eventually (envelope_cutoff hg hs _ hx.1)] with N b h
    exact b.trans (h i.2 hx.2)
  have modl (i : Bool × ℕ) (x : ℝ) (hx : x ∈ timeRange i.2) (ε : ℝ) (he : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ timeRange i.2, |y-x| < δ →
        ∀ᶠ n in atTop, |A n i y - A n i x| ≤ ε := by
    obtain ⟨δ,hδ,m⟩ := shift_modulus hg hs i.1 hx.1 he
    exact ⟨δ,hδ,fun y hy near => hφ.tendsto_atTop.eventually (m y near _ hx hy)⟩
  obtain ⟨ψ,hψ,F,_,v⟩ := extract_trace_profiles (fun i : Bool × ℕ => timeRange i.2)
    (fun _ => isOpen_Ioo) A ub modl
  exact ⟨ψ,hψ,fun a p => F (a,p),fun a p => v (a,p)⟩
def SplitMesh (g : GaugeGroup) (slope : ℝ) (φ : ℕ → ℕ) (F : Bool → ℕ → ℝ → ℝ) : Prop :=
  ∀ a p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
    Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
    Tendsto (fun i => value g slope a (φ i) p (2*j i+1)) atTop (𝓝 (F a p t))

theorem moving (hg : g.IsSimple) (hs : 0 < slope) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {F : Bool → ℕ → ℝ → ℝ} (base : ∀ a p t, t ∈ timeRange p →
      Tendsto (fun i => sample g slope a (φ i) p t) atTop (𝓝 (F a p t))) :
    SplitMesh g slope φ F := by
  intro a p t ht j hj
  let Z := traceNormalization g slope
  let A := fun i => value g slope a (φ i) p (2*j i+1)
  let B := fun i => sample g slope a (φ i) p t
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
    · exact (drop (g := g) a hs.le (φ i) p low le h.2).trans_lt
        ((le_abs_self _).trans_lt (b.trans_lt (half_lt_self he)))
    · rw [abs_sub_comm]
      rw [abs_sub_comm] at b
      exact (drop (g := g) a hs.le (φ i) p h.1 le up).trans_lt
        ((le_abs_self _).trans_lt (b.trans_lt (half_lt_self he)))
  simpa only [zero_add,sub_add_cancel,A,B,Z] using close.add (base a p t ht)

theorem limits (hg : g.IsSimple) (hs : 0 < slope)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : Bool → ℕ → ℝ → ℝ, SplitMesh g slope (φ ∘ ψ) F ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : Bool → ℝ → ℝ,
      (∀ a, ContinuousOn (G a) (Ioi 0)) ∧
      ∀ a t, 0 < t → Tendsto (fun i => F a (p (q i)) t) atTop (𝓝 (G a t)) := by
  obtain ⟨ψ,hψ,F,h⟩ := extract_mesh hg hs hφ
  have m := (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ,hψ,F,moving hg hs (hφ.comp hψ) h,fun p hp => ?_⟩
  let A := fun i a => F a (p i)
  have large (x : ℝ) (hx : 0 < x) : ∀ᶠ i in atTop, x ∈ timeRange (p i) :=
    ((tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop x).mono
      fun i b => ⟨hx,by change x < (p i:ℝ) at b; linarith⟩
  have b (a : Bool) (x : ℝ) (hx : 0 < x) : ∃ C : ℝ, ∀ᶠ i in atTop, |A i a x| ≤ C := by
    refine ⟨traceCap x,?_⟩
    filter_upwards [large x hx] with i hi
    apply le_of_tendsto (h a _ _ hi).abs
    filter_upwards [m.eventually (bound (g := g) hs a hi),m.eventually (envelope_cutoff hg hs x hx)]
      with n e f
    exact e.trans (f _ hi.2)
  have c (a : Bool) (x : ℝ) (hx : 0 < x) (ε : ℝ) (he : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ Ioi (0:ℝ), |y-x| < δ → ∀ᶠ i in atTop, |A i a y - A i a x| ≤ ε := by
    obtain ⟨δ,hd,v⟩ := shift_modulus hg hs a hx he
    refine ⟨δ,hd,fun y hy le => ?_⟩
    filter_upwards [large x hx,large y hy] with i px py
    exact le_of_tendsto ((h a _ _ py).sub (h a _ _ px)).abs (m.eventually (v y le _ px py))
  exact extract_trace_profiles (fun _ => Ioi (0:ℝ)) (fun _ => isOpen_Ioi) A b c

end CloverSplit
end
end Foundations.Substitutions.WilsonTick

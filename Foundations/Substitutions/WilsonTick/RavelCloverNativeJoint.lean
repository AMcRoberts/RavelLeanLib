import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpectrum

/-! # Ordered spectral and smeared limits on the same retained Wilson insertion -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open CloverSplit (nested nested_limit nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

theorem joint_limit (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        (∃ H, PairLimit g slope m hm (p ∘ q) H) ∧
        ∃ G : ℝ → ℝ, Joint g slope m (p ∘ q) F G ∧
          ∃ ρ : Measure ℝ, CloverSplit.Represents G ρ := by
  obtain ⟨u,hu,M,mesh,vol⟩ := axial_limits hg hs
  obtain ⟨v,hv,reg,full⟩ := limits hg hs hu
  have base (p : ℕ) (t : ℝ) (ht : t ∈ timeRange p) :=
    (mesh p t ht _ ((oddScale_tendsto ht.1.le).comp hu.tendsto_atTop)).comp hv.tendsto_atTop
  have refineMesh : Mesh g slope (u ∘ v) M := moving hg hs (hu.comp hv) base
  refine ⟨u ∘ v,hu.comp hv,M,reg,refineMesh,fun p hp => ?_⟩
  obtain ⟨q,hq,A,lim⟩ := vol p hp
  obtain ⟨z,hz,H,hH⟩ := full (p ∘ q) (hp.comp hq)
  have L : Joint g slope (u ∘ v) (p ∘ (q ∘ z)) M A :=
    ⟨hu.comp hv,hp.comp (hq.comp hz),refineMesh,fun t ht => (lim t ht).comp hz.tendsto_atTop⟩
  exact ⟨q ∘ z,hq.comp hz,⟨H,hH⟩,A,L,measure L hg hs⟩

theorem time_limit (L : Joint g slope m o F G) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun a : ℕ × ℕ => atTime g slope (m a.2) (o a.1) t) nested (𝓝 (G t)) := by
  apply nested_limit (X := fun i j => atTime g slope (m j) (o i) t) _ (L.volume t ht)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop t]
    with i hi
  have fit : t < (o i:ℝ)+1 := by change t < (o i:ℝ) at hi; linarith
  exact L.mesh (o i) t ⟨ht,fit⟩ _ ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)

theorem insertion_limit (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (c t : ℝ) (ht : 0 < t) :
    Tendsto (fun a : ℕ × ℕ => axial g slope c (m a.2) (o a.1) (oddAddress (m a.2) t))
      nested (𝓝 (c^2 * energyRead ρ t)) := by
  obtain ⟨_,_,_,_,eq,_⟩ := R
  rw [← eq t ht]
  refine ((time_limit L t ht).const_mul _).congr' ?_
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually (axial_eq hg hs)] with a h
  exact (h _ _ c).symm

/-- The loss of every positive-time read forces all near-maximizers, in
every sufficiently late volume and mesh, into arbitrarily small radii. -/
theorem escape (hs : 0 < slope) (L : Joint g slope m o F G)
    (zero : ∀ t : ℝ, 0 < t → G t = 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a in nested, ∀ r : ℝ, 0 < r → r ≤ traceRadius →
      1/2 ≤ signal g slope (m a.2) (o a.1) r → r < ε := by
  let s := min ε traceRadius
  have sp : 0 < s := lt_min he radius_pos
  have sl : s < 1 := (min_le_right _ _).trans_lt radius_lt
  have h := (time_limit L s sp).const_mul (zoomWeight traceRadius)
  rw [zero s sp,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually
      (oddScale_eventually (p := 0) sp (by simpa using sl))] with a hi fit r hr tr big
  by_contra! far
  have sr : s ≤ r := (min_le_left _ _).trans far
  have le : oddScale s (m a.2) ≤ oddScale r (m a.2) := Nat.floor_le_floor (by gcongr)
  have v : oddAddress (m a.2) r ≤ (o a.1+1)*(m a.2+2) :=
    (address_fit hr tr).trans (le_mul_of_one_le_left (by omega) (by omega))
  have b := read_order (g := g) hs.le _ _ fit.1 le v
  exact hi.not_ge (big.trans (mul_le_mul (zoomWeight_mono hr tr le_rfl) b.2 b.1
    (zoomWeight_pos radius_pos radius_lt).le))

theorem normalized_escape (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (zero : ∀ t : ℝ, 0 < t → G t = 0) :
    ∃ r : ℕ × ℕ → ℝ, Tendsto r nested (𝓝[>] 0) ∧
      Tendsto (fun a => signal g slope (m a.2) (o a.1) (r a)) nested (𝓝 1) ∧
      ∀ᶠ a in nested, 1 ≤ oddScale (r a) (m a.2) ∧
        29/32 < crossing g slope (m a.2) (o a.1) (r a) := by
  classical
  let hN := L.meshMono.tendsto_atTop.comp nested_mesh
  let b (a : ℕ × ℕ) := 1 - 1/((a.2:ℝ)+2)
  let good (a : ℕ × ℕ) (r : ℝ) := 0 < r ∧ r ≤ traceRadius ∧ 1 ≤ oddScale r (m a.2) ∧
    b a < signal g slope (m a.2) (o a.1) r
  have choice : ∀ᶠ a in nested, ∃ r, good a r := by
    filter_upwards [hN.eventually (scale_exact hg hs)] with a h
    exact (h (o a.1)).2 (b a) (sub_lt_self _ (by positivity))
  let r := fun a => if h : ∃ t, good a t then h.choose else 1
  have gr : ∀ᶠ a in nested, good a (r a) := by
    filter_upwards [choice] with a h
    simpa only [r,dif_pos h] using h.choose_spec
  have b1 : Tendsto b nested (𝓝 1) := by
    have far : Tendsto (fun a : ℕ × ℕ => (a.2:ℝ)+2) nested atTop :=
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp nested_mesh
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop far).const_sub 1
  have peak : Tendsto (fun a => signal g slope (m a.2) (o a.1) (r a)) nested (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b1 tendsto_const_nhds
      (gr.mono fun a h => h.2.2.2.le) ?_
    filter_upwards [gr,hN.eventually (scale_exact hg hs)] with a h e
    exact (e _).1 _ h.1 h.2.1 h.2.2.1
  have sh : Tendsto r nested (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => gr.mono fun _ e => h.trans e.1,fun ε he => ?_⟩
    filter_upwards [escape hs L zero ε he,gr,peak.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a small h high
    exact small _ h.1 h.2.1 high.le
  refine ⟨r,tendsto_nhdsWithin_iff.mpr ⟨sh,gr.mono fun _ h => h.1⟩,peak,?_⟩
  filter_upwards [gr,hN.eventually (charge hg hs),hN.eventually (axial_eq hg hs),
    peak.eventually (lt_mem_nhds (by norm_num : (15:ℝ)/16 < 1)),
    sh.eventually (gt_mem_nhds (half_pos radius_pos)),
    sh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with a h c iden high tr sm
  have pay := (c (o a.1) (r a) h.1 (by linarith) sm.le h.2.2.1).2.2
  simp only [Function.comp_apply] at iden pay
  have eq : crossing g slope (m a.2) (o a.1) (r a) = square g slope (m a.2) (o a.1) (r a) := by
    simp only [crossing,square,iden,one_pow,one_mul]
  rw [eq]
  exact ⟨h.2.2.1,by linarith⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.joint_limit
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.normalized_escape

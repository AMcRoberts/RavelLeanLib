import Foundations.Substitutions.WilsonTick.RavelCloverNativeOrderedExistence

/-! # A single source for word histories, spectral times, and selected cuts

The odd slots retain an arbitrary countable family of words. The even slots
insert axial probes. Both are integrated on the same Wilson law. At positive
times the cross Gram matrix, including its off-diagonal entries, agrees
with the one reconstructed from the energy measure.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


abbrev axisTrack (g : GaugeGroup) (slope : ℝ) (s : Times) : History.Track g slope :=
  ⟨1,fun _ => s,fun _ _ _ => 0⟩

def mixed (τ : ℕ → Times) (T : History.Family g slope) : History.Family g slope :=
  fun j => if j % 2 = 0 then axisTrack g slope (τ (j / 2)) else T (j / 2)

theorem even (τ : ℕ → Times) (T : History.Family g slope) (i : ℕ) :
    mixed τ T (2*i) = axisTrack g slope (τ i) := by
  simp [mixed]

theorem odd (τ : ℕ → Times) (T : History.Family g slope) (i : ℕ) :
    mixed τ T (2*i+1) = T i := by
  unfold mixed
  rw [if_neg (by omega),show (2*i+1)/2=i by omega]

theorem probe_site (g : GaugeGroup) (slope : ℝ) (s : Times) (N p : ℕ) :
    (axisTrack g slope s).sites N p (0 : Fin 1) = tsite _ (oddAddress N s.val) := by
  funext i
  by_cases h : i = timeAxis
  · subst i
    rw [History.Track.sites,Function.update_self,tsite,Pi.single_eq_same]
  rw [History.Track.sites,Function.update_of_ne h,tsite,Pi.single_eq_of_ne h]
  rfl

theorem exact_cross (hg : g.IsSimple) (hs : 0 < slope) (τ : ℕ → Times)
    (T : History.Family g slope) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ p,
      History.readWord (mixed τ T) N p (2*i) (2*j) =
        (read g slope N p (oddAddress N (τ i).val + oddAddress N (τ j).val + 2) : ℂ) := by
  filter_upwards [moment_one hg hs] with N h p
  let l := ravelLattice g slope N p
  let u := oddAddress N (τ i).val
  let v := oddAddress N (τ j).val
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have shift : tsite l (u+v+2) + reflSite (tsite l v) = tsite l u + tsite l 1 := by
    funext a
    by_cases ha : a = timeAxis
    · subst a
      simp only [Pi.add_apply,tsite,Pi.single_eq_same,reflSite_time]
      push_cast
      ring
    simp [Pi.add_apply,reflSite_space _ ha,tsite,ha]
  unfold History.readWord
  rw [even,even]
  let x := (axisTrack g slope (τ i)).sites N p
  let y := (axisTrack g slope (τ j)).sites N p
  have eq : moment g slope N p (join (advance x 1) y) =
      (pair g slope N p (reflSite (y (0 : Fin 1))) (x (0 : Fin 1)+tsite l 1) : ℂ) :=
    h p (join (advance x 1) y)
  rw [eq]
  unfold x y
  rw [probe_site,probe_site]
  apply congrArg Complex.ofReal
  change pair g slope N p (reflSite (tsite l v)) (tsite l u + tsite l 1) =
    read g slope N p (u+v+2)
  apply congrArg (scale g slope N p ^ 2 * ·)
  have q := clover_pair_shift (β := W.beta N p) W.haar 0 (tsite l (u+v+2))
    (reflSite (tsite l v))
  rw [zero_add,shift] at q
  exact q

theorem later_odd (L : Joint g slope m o F G) (s t : Times) :
    Tendsto (fun a : ℕ × ℕ => read g slope (m a.2) (o a.1)
      (oddAddress (m a.2) s.val + oddAddress (m a.2) t.val + 3))
      nested (𝓝 (G (s.val+t.val))) := by
  have sp : 0 < s.val := s.property
  have tp : 0 < t.val := t.property
  apply CloverSplit.nested_limit (X := fun i j => read g slope (m j) (o i)
    (oddAddress (m j) s.val + oddAddress (m j) t.val + 3)) _ (L.volume _ (add_pos sp tp))
  filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop
    (s.val+t.val)] with i hi
  change s.val+t.val < (o i:ℝ) at hi
  let J := fun j => oddScale s.val (m j) + oddScale t.val (m j) + 2
  have eq (j) : oddAddress (m j) s.val + oddAddress (m j) t.val + 3 = 2*J j+1 := by
    unfold oddAddress J
    omega
  simp_rw [eq]
  apply L.mesh (o i) _ ⟨add_pos sp tp,by linarith⟩ J
  have inv : Tendsto (fun j => ((m j:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.comp
      L.meshMono.tendsto_atTop
  have h := (((oddScale_tendsto sp.le).add (oddScale_tendsto tp.le)).comp
    L.meshMono.tendsto_atTop).add (inv.const_mul 3)
  rw [mul_zero,add_zero] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply,oddTraceTime,J]
  push_cast
  ring

theorem cross_limit (hs : 0 < slope) (L : Joint g slope m o F G) (s t : Times) :
    Tendsto (fun a : ℕ × ℕ => read g slope (m a.2) (o a.1)
      (oddAddress (m a.2) s.val + oddAddress (m a.2) t.val + 2))
      nested (𝓝 (G (s.val+t.val))) := by
  have sp : 0 < s.val := s.property
  have tp : 0 < t.val := t.property
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let X := axisTrack g slope s
  let Y := axisTrack g slope t
  have bounds : ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let z := oddAddress N s.val + oddAddress N t.val
      read g slope N p (z+3) ≤ read g slope N p (z+2) ∧
      read g slope N p (z+2) ≤ read g slope N p (z+1) := by
    filter_upwards [X.placed L,Y.placed L] with a left right
    let N := m a.2
    let p := o a.1
    let k := oddScale s.val N + oddScale t.val N + 1
    have f : 2*oddAddress N s.val + 5 ≤ (p+1)*(N+2) := (left (0 : Fin 1)).2
    have e : 2*oddAddress N t.val + 5 ≤ (p+1)*(N+2) := (right (0 : Fin 1)).2
    have eq : oddAddress N s.val + oddAddress N t.val = 2*k := by
      unfold k oddAddress
      omega
    have b := parity W.haar (ravel_lattice_even (g := g) slope N p) (by omega)
      (ravel_beta_nonneg (g := g) hs.le N p) (k := k) (by unfold k; omega) (by omega)
    change read g slope N p (_+3) ≤ read g slope N p (_+2) ∧
      read g slope N p (_+2) ≤ read g slope N p (_+1)
    rw [eq]
    exact ⟨mul_le_mul_of_nonneg_left b.1 (sq_nonneg _),mul_le_mul_of_nonneg_left b.2 (sq_nonneg _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (later_odd L s t) (entry_limit L sp tp)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem decoded_gram (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {τ : ℕ → Times} {T : History.Family g slope} {row base : ℕ → History.Law} {ν P : History.Law}
    (h : History.Built (mixed τ T) m o row base ν P) (i j : ℕ) :
    History.decode ν (2*i+1) (2*j+1) = G ((τ i).val+(τ j).val) := by
  have a (n) : (mixed τ T (2*n)).arity = 1 := by rw [even]
  have q := h.recoverable (2*i) (2*j) (h.singles _ (a i)) (h.singles _ (a j))
  rw [← History.decode_eq] at q
  have e := (Complex.continuous_ofReal.tendsto _).comp (cross_limit hs L (τ i) (τ j))
  apply Complex.ofReal_injective
  apply tendsto_nhds_unique q
  exact e.congr' (((L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (exact_cross hg hs τ T i j)).mono fun a ha => (ha (o a.1)).symm)

/-- Every requested word occurs with its original positions in the
same history as the axial probes. -/
theorem keep_words (τ : ℕ → Times) (T : History.Family g slope) (N p i j : ℕ) :
    History.readWord (mixed τ T) N p (2*i+1) (2*j+1) = History.readWord T N p i j := by
  unfold History.readWord
  rw [odd,odd]

structure Coupled (τ : ℕ → Times) (T : History.Family g slope)
    (tables : Recut.Tables) (S : Row g slope m o hm F)
    (row base : ℕ → History.Law) (r : Bands.Rows) where
  law : History.Law
  physical : History.Law
  densities : Bands.Densities
  built : History.Built (mixed τ T) m o row base law physical
  clipped : Recorded g slope m o r densities
  gram : ∀ i j, History.decode law (2*i+1) (2*j+1) = S.timeRead ((τ i).val+(τ j).val)
  split : ∀ i j, S.timeRead ((τ i).val+(τ j).val) =
    (∫ x, History.ratio law (2*i+1) x * History.ratio law (2*j+1) x
      ∂(physical : Measure History.Cube)) + History.boundary law (2*i+1) (2*j+1)
  cuts : ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
    Recut.WidthLoss g slope m o n R s ∨ Recut.WidthLoss g slope m o b R s ∨
      Recut.StableCuts g slope m o n b R s tables

theorem common_selection (hg : g.IsSimple) (hs : 0 < slope)
    (τ : ℕ → Times) (T : History.Family g slope) (tables : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → History.Law, ∃ r : Bands.Rows,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => History.actual (mixed τ T) (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F, Nonempty (Coupled τ T tables S row base r) := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,orig,vol⟩ := mobile_construction hg hs (mixed τ T) tables
  refine ⟨m,hm,F,row,base,r,reg,mesh,orig,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,D,pair,built,rec,recov,pairs,mobile,words,cuts⟩ := vol p hp
  let S : Row g slope m (p ∘ q) hm F :=
    ⟨K,G,ρ,D,hp.comp hq,pair,recov,pairs,mobile,words⟩
  have gram := decoded_gram hg hs pair.axial built
  exact ⟨q,hq,S,⟨ν,P,H,built,rec,gram,fun i j =>
    (gram i j).symm.trans (built.split _ _),cuts⟩⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.decoded_gram
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.common_selection


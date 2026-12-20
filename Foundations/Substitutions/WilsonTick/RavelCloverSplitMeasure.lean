import Foundations.Substitutions.WilsonTick.RavelCloverSplitLimits
import Foundations.Substitutions.WilsonTick.RavelSpatialBoundary

/-! # Separate spectral measures for the retained and rejected axial fields
The two measures use the same mesh and volume refinements. Both kernels
come from the same Wilson measure and the same normalization.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ENNReal InnerProductSpace
noncomputable section
namespace CloverSplit
variable {g : GaugeGroup} {slope : ℝ}

theorem reflection {κ : Type*} [Fintype κ] (hs : 0 ≤ slope)
    (N p : ℕ) (a : Bool)
    (t : κ → ℕ) (ht₀ : ∀ i, 1 ≤ t i)
    (ht₁ : ∀ i, t i + 2 ≤ (p+1)*(N+2)) (v : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * value g slope a N p (t i + t j + 1) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  have H := clover_gram_order C.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) t v ht₀ ht₁
  have bound : 0 ≤ reflectedSum (part a μ) t v := by
    cases a
    · simpa only [reflectedSum,part,Bool.false_eq_true,if_false,mul_sub,Finset.sum_sub_distrib]
        using sub_nonneg.mpr H.2
    · exact H.1
  apply (mul_nonneg (sq_nonneg (traceNormalization g slope N)) bound).trans_eq
  simp only [reflectedSum,value,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem hankel_limit {κ : Type*} [Fintype κ] (hs : 0 ≤ slope)
    (a : Bool)
    {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {m o : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (ho : Tendsto o atTop atTop)
    (hM : ∀ (p : ℕ) (R : ℝ), 0 < R → R < (p : ℝ) + 1 → ∀ k : ℕ → ℕ,
      Tendsto (fun N => oddTraceTime (m N) (k N)) atTop (𝓝 R) →
      Tendsto (fun N => value g slope a (m N) p (2 * k N + 1)) atTop (𝓝 (Gp p R)))
    (hV : ∀ R : ℝ, 0 < R → Tendsto (fun p => Gp (o p) R) atTop (𝓝 (G R)))
    (t v : κ → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i * v j * G (t i + t j) := by
  classical
  let L := ∑ i, t i
  have htL (i : κ) : t i ≤ L := Finset.single_le_sum
    (f := t) (fun j _ => (ht j).le) (Finset.mem_univ i)
  have mesh (p : ℕ) (hp : 2 * L < (p : ℝ) + 1) :
      0 ≤ ∑ i, ∑ j, v i * v j * Gp p (t i + t j) := by
    let k (i : κ) (N : ℕ) := oddScale (t i) (m N)
    let u (N : ℕ) (i : κ) := 2 * k i N + 1
    have ha (N : ℕ) : 0 < ((m N : ℝ) + 2) := by positivity
    have hu (i : κ) : Tendsto (fun N => (u N i : ℝ) / ((m N : ℝ) + 2)) atTop (𝓝 (t i)) :=
      (oddScale_tendsto (ht i).le).comp hm
    have hinv' : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hinv : Tendsto (fun N : ℕ => ((m N : ℝ) + 2)⁻¹) atTop (𝓝 0) := hinv'.comp hm
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => (ht j).le
    have incoming : ∀ᶠ N in atTop, ∀ i, u N i + 2 ≤ (p + 1) * (m N + 2) := by
      rw [Filter.eventually_all]
      intro i
      have hti : t i < (p : ℝ) + 1 := (htL i).trans_lt (by linarith)
      have hconv : Tendsto (fun N => ((u N i : ℝ) + 2) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i)) := by
        simpa only [add_div, div_eq_mul_inv (2 : ℝ), mul_zero, add_zero] using
          (hu i).add (hinv.const_mul 2)
      filter_upwards [hconv.eventually (gt_mem_nhds hti)] with N hN
      have hc := (div_lt_iff₀ (ha N)).mp hN
      exact_mod_cast hc.le
    have hentry (i j : κ) :
        Tendsto (fun N => value g slope a (m N) p (u N i + u N j + 1))
          atTop (𝓝 (Gp p (t i + t j))) := by
      let K (N : ℕ) := k i N + k j N + 1
      have he (N : ℕ) : u N i + u N j + 1 = 2 * K N + 1 := by dsimp [u, K]; omega
      have hsep : Tendsto (fun N => ((2 * K N + 1 : ℕ) : ℝ) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i + t j)) := by
        have hsum := ((hu i).add (hu j)).add hinv
        rw [add_zero] at hsum
        refine hsum.congr fun N => ?_
        rw [← he]
        push_cast
        ring
      simp_rw [he]
      exact hM p _ (add_pos (ht i) (ht j)) (by linarith [htL i, htL j]) K hsep
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (hentry i j).const_mul (v i * v j))
    filter_upwards [incoming] with N hN
    exact reflection (g := g) hs (m N) p a (u N) (fun i => by dsimp [u]; omega) hN v
  have hvol := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (hV (t i + t j) (add_pos (ht i) (ht j))).const_mul (v i * v j)
  apply ge_of_tendsto hvol
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho).eventually_gt_atTop (2 * L)] with p hp
  change 2 * L < (o p : ℝ) at hp
  exact mesh (o p) (by linarith)


structure Joint (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (F : Bool → ℕ → ℝ → ℝ) (G : Bool → ℝ → ℝ) : Prop where
  meshMono : StrictMono m
  volumeMono : StrictMono o
  mesh : SplitMesh g slope m F
  volume : ∀ a t, 0 < t → Tendsto (fun i => F a (o i) t) atTop (𝓝 (G a t))

variable {m o : ℕ → ℕ} {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ}
  (L : Joint g slope m o F G)

include L in
theorem limit_order (a : Bool) (hs : 0 < slope) {x y : ℝ} (hx : 0 < x) (le : x ≤ y) :
    0 ≤ G a y ∧ G a y ≤ G a x := by
  have hy := hx.trans_le le
  have both : ∀ᶠ i in atTop, 0 ≤ F a (o i) y ∧ F a (o i) y ≤ F a (o i) x := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_gt_atTop y]
      with i hi
    have hpy : y < (o i:ℝ)+1 := by change y < (o i:ℝ) at hi; linarith
    have hpx := le.trans_lt hpy
    have b (t : ℝ) (ht : 0 < t) (fit : t < (o i:ℝ)+1) :=
      L.mesh a (o i) t ⟨ht,fit⟩ _ ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)
    have e := L.meshMono.tendsto_atTop.eventually
      ((oddScale_eventually hx hpx).and (oddScale_eventually hy hpy))
    have j : ∀ᶠ n in atTop, 0 ≤ sample g slope a (m n) (o i) y ∧
        sample g slope a (m n) (o i) y ≤ sample g slope a (m n) (o i) x := by
      filter_upwards [e] with n bn
      have k : oddScale x (m n) ≤ oddScale y (m n) := Nat.floor_le_floor (by gcongr)
      exact order a hs.le _ _ bn.1.1 k bn.2.2
    exact ⟨ge_of_tendsto (b y hy hpy) (j.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (b y hy hpy) (b x hx hpx) (j.mono fun _ h => h.2)⟩
  exact ⟨ge_of_tendsto (L.volume a _ hy) (both.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (L.volume a _ hy) (L.volume a _ hx) (both.mono fun _ h => h.2)⟩

include L in
theorem limit_cap (a : Bool) {t : ℝ} (ht : 0 < t) (fit : t ≤ traceRadius)
    (hg : g.IsSimple) (hs : 0 < slope) : zoomWeight t * G a t ≤ 1 := by
  apply le_of_tendsto ((L.volume a _ ht).const_mul _)
  refine Eventually.of_forall fun i => ?_
  have hi : t ∈ timeRange (o i) := ⟨ht,by linarith [fit.trans_lt radius_lt,Nat.cast_nonneg (α := ℝ) (o i)]⟩
  have c := L.mesh a _ _ hi _ ((oddScale_tendsto ht.le).comp L.meshMono.tendsto_atTop)
  apply le_of_tendsto (c.const_mul _)
  filter_upwards [L.meshMono.tendsto_atTop.eventually (bound (g := g) hs a hi),
    L.meshMono.tendsto_atTop.eventually (envelope_exact hg hs),
    L.meshMono.tendsto_atTop.eventually (oddScale_eventually ht hi.2)] with n b e z
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans b)
    (zoomWeight_pos ht (fit.trans_lt radius_lt)).le).trans (e.1 _ _ ht fit z.1)

def Represents (A : ℝ → ℝ) (ρ : Measure ℝ) : Prop :=
  ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0,
    IsFiniteMeasureOnCompacts ρ ∧ ρ.HasTemperateGrowth ∧
    (∀ t : ℝ, 0 < t → A t = energyRead ρ t) ∧
    (∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead ρ t ≤ 1) ∧
    DifferentiableOn ℂ (timeTube ρ) (Hierarchy.orderedTube 2) ∧
    (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
      timeTube ρ ![-(s:ℂ)*Complex.I,(t:ℂ)*Complex.I] =
        ⟪traceState cut a,traceState cut b⟫_ℂ) ∧
    (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 ≤ t,
      evolve hn b (traceState cut a) = traceState cut (add_pos_of_nonneg_of_pos b a)) ∧
    ∃ B : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f : SchwartzMap ℝ ℂ,
      B f = timeBoundary ρ f ∧
      Tendsto (fun h => ∫ x, timeTube ρ (timeTestPair h x) * f x) (𝓝[>] 0) (𝓝 (B f))

include L in
theorem measure (hg : g.IsSimple) (hs : 0 < slope) (a : Bool) :
    ∃ ρ : Measure ℝ, Represents (G a) ρ := by
  let A := G a
  have non (t : ℝ) (ht : 0 < t) : 0 ≤ A t := (limit_order L a hs ht le_rfl).1
  have down : AntitoneOn A (Ioi 0) := fun _ ht _ _ le => (limit_order L a hs ht le).2
  have hankel (s h : ℝ) (hp : 0 < s) (hh : 0 < h) :
      HankelPositive (fun n => A (s + (n:ℝ)*h)) := by
    intro n k v
    let t (i : Fin k) := (s + (n : ℝ)*h)/2 + (i.val:ℝ)*h
    have pos (i : Fin k) : 0 < t i := by dsimp [t]; positivity
    have e := hankel_limit (g := g) (G := A)
      (Gp := F a)
      hs.le a L.meshMono.tendsto_atTop L.volumeMono.tendsto_atTop
      (fun p t ht fit => L.mesh a p t ⟨ht,fit⟩) (L.volume a) t v pos
    have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val : ℕ) : ℝ) * h := by
      dsimp [t]
      push_cast
      ring
    simpa only [eq] using e
  obtain ⟨ρ,hc,hn,eq⟩ := trace_kernel_laplace_measure A non down hankel
  have cut : HasEnergyCutoffs ρ := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have read (t : ℝ) (ht : 0 < t) : A t = energyRead ρ t := by
    rw [energyRead_eq cut ht,eq t ht,ENNReal.toReal_ofReal (non t ht)]
  have cap (t : ℝ) (ht : 0 < t) (fit : t ≤ traceRadius) :
      zoomWeight t * energyRead ρ t ≤ 1 := by
    rw [← read t ht]
    exact limit_cap L a ht fit hg hs
  have temp := trace_temperate_scaled cut cap
  refine ⟨ρ,cut,hn,hc,temp,read,cap,timeTube_analytic hn cut,?_,
    fun _ _ a b => evolve_trace hn cut a b,boundaryFunctional ρ,fun f => ⟨rfl,?_⟩⟩
  · intro s t a b
    rw [traceState_gram,← Complex.ofReal_neg,timeTube_root,sub_neg_eq_add,add_comm t s]
  · simp_rw [timeTestPair_eq]
    exact time_boundary_of_temperate hn cut f


end CloverSplit
end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.measure

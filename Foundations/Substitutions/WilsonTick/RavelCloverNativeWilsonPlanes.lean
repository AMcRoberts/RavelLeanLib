import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonHazard
import Foundations.Substitutions.WilsonTick.RavelTraceBoundary

/-! # One exterior for the conditional clover exits

Translate the centered pair to a common source and leave a complete
plaquette row on each side of the cut. The same two planes work for
all sufficiently resolved times, independent of the list of windows.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set Function
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {l : ℕ+} {H h N p : ℕ}

theorem clover_support (hl : l.val = 2*H) {x : Site l}
    (lo : 1 ≤ siteTime x) (hi : siteTime x + 1 < l.val) :
    DependsOn (cloverEnergy (g := g) x)
      {e : Site l × Axis | siteTime x - 1 ≤ siteTime e.1 ∧ siteTime e.1 ≤ siteTime x + 1} := by
  intro U V eq
  unfold cloverEnergy cornerAction
  refine congrArg (· / 16) (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_)
  let z := cornerBase x d b
  have loc : siteTime z = siteTime x - 1 ∨ siteTime z = siteTime x := by
    by_cases h : (timeAxis = d.val.1 ∨ timeAxis = d.val.2) ∧ b timeAxis = true
    · left
      rw [← siteTime_sub_eT hl lo (by omega)]
      simp [siteTime,z,cornerBase,h,eT]
    right
    simp [siteTime,z,cornerBase,h]
  have next (a : Axis) : siteTime x - 1 ≤ siteTime (z + Pi.single a 1) ∧
      siteTime (z + Pi.single a 1) ≤ siteTime x + 1 := by
    by_cases ha : a = timeAxis
    · rw [ha,siteTime_add_time,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [siteTime_add_space z ha]
    omega
  apply plaqEnergy_depends_on_links (z,d)
  intro e he
  apply eq
  change e ∈ tracePlaquetteLinks (z,d) at he
  simp only [tracePlaquetteLinks,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨by dsimp; omega,by dsimp; omega⟩
  · exact next _
  · exact next _
  · exact ⟨by dsimp; omega,by dsimp; omega⟩

def centered (μ : Measure (Configuration g l)) (x : Site l) (U : Configuration g l) :=
  cloverEnergy x U - sliceMean μ

def conditioned (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (I : Finset (Site l × Axis)) (x : Site l) :=
  wilsonSlabRead haar β I (centered (wilsonLaw g l β haar) x)

theorem two_planes (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (hl : l.val = 2*H) {x y : Site l}
    (left : 2 ≤ siteTime x) (gap : siteTime x + 1 < h)
    (right : h+1 ≤ siteTime y) (endpt : siteTime y + 1 < l.val) :
    let μ := wilsonLaw g l β haar
    let P := conditioned haar β (traceSlabBefore l h) x
    let Q := conditioned haar β (traceSlabAfter l h) y
    DependsOn P (↑(tracePlaneLinks l h) : Set (Site l × Axis)) ∧
    DependsOn Q (↑(tracePlaneLinks l h) : Set (Site l × Axis)) ∧
    cloverPair μ x y = ∫ U, P U * Q U ∂μ := by
  let A := traceSlabBefore l h
  let B := traceSlabAfter l h
  let μ := wilsonLaw g l β haar
  let F := centered μ x
  let G := centered μ y
  have cx : Continuous F := (clover_cont x).sub continuous_const
  have cy : Continuous G := (clover_cont y).sub continuous_const
  have fx : DependsOn F (↑B : Set (Site l × Axis))ᶜ := by
    intro U V e
    apply congrArg (· - sliceMean μ)
    apply clover_support hl (x := x) (by omega) (by omega)
    intro b hb
    apply e b
    change siteTime x - 1 ≤ siteTime b.1 ∧ siteTime b.1 ≤ siteTime x + 1 at hb
    by_cases ht : b.2 = timeAxis <;> simp [B,traceSlabAfter,ht] <;> omega
  have gy : DependsOn G (↑A : Set (Site l × Axis))ᶜ := by
    intro U V e
    apply congrArg (· - sliceMean μ)
    apply clover_support hl (x := y) (by omega) endpt
    intro b hb
    apply e b
    change siteTime y - 1 ≤ siteTime b.1 ∧ siteTime b.1 ≤ siteTime y + 1 at hb
    by_cases ht : b.2 = timeAxis <;> simp [A,traceSlabBefore,ht] <;> omega
  have sep := traceSlabs_separated (l := l) (show h < l.val by omega)
  have dx := wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h) sep cx fx
  have dy := wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h).symm
    (fun q => (sep q).symm) cy gy
  have planes : (↑(tracePlaneLinks l h) : Set (Site l × Axis)) =
      (↑(A ∪ B) : Set (Site l × Axis))ᶜ := by
    rw [← traceSlabs_exterior]
    ext; simp [A,B]
  dsimp only
  rw [planes]
  refine ⟨dx,?_,?_⟩
  · rw [Finset.union_comm]; exact dy
  change (∫ U, F U * G U ∂μ) =
    ∫ U, wilsonSlabRead haar β A F U * wilsonSlabRead haar β B G U ∂μ
  rw [wilson_moment_on_exterior haar β (traceSlabs_disjoint h) sep cx cy fx gy]
  apply wilsonExteriorAverage_eq_integral haar β (A ∪ B)
    ((wilsonSlabRead_continuous haar β A cx).mul (wilsonSlabRead_continuous haar β B cy))
  intro U V eq
  exact congrArg₂ (· * ·) (dx eq) (dy (by rw [Finset.union_comm]; exact eq))

def front (g : GaugeGroup) (slope : ℝ) (N p : ℕ) : Config g slope N p → ℝ :=
  let W := ravelWilsonFamily g slope
  let _ : IsProbabilityMeasure W.haar := W.probability
  conditioned W.haar (W.beta N p) (traceSlabBefore _ 4) (tsite _ 2)

def back (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) : Config g slope N p → ℝ :=
  let W := ravelWilsonFamily g slope
  let _ : IsProbabilityMeasure W.haar := W.probability
  conditioned W.haar (W.beta N p) (traceSlabAfter _ 4) (tsite _ (2*q+3))

theorem raw_planes (g : GaugeGroup) (slope : ℝ) {q : ℕ}
    (lo : 2 ≤ q) (hi : 2*q+1 ≤ (p+1)*(N+2)) :
    let E := (↑(tracePlaneLinks (ravelLattice g slope N p) 4) : Set _)
    DependsOn (front g slope N p) E ∧ DependsOn (back g slope N p q) E ∧
    raw g slope N p (2*q+1) =
      ∫ U, front g slope N p U * back g slope N p q U ∂law g slope N p := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  let l := ravelLattice g slope N p
  have hl : (ravelLattice g slope N p).val = 2*((p+1)*(N+2)) := ravel_lattice_even (g := g) slope N p
  have hx : siteTime (tsite l 2) = 2 := siteTime_tsite (by unfold l; omega)
  have hy : siteTime (tsite l (2*q+3)) = 2*q+3 := siteTime_tsite (by unfold l; omega)
  obtain ⟨fx,gy,eq⟩ := two_planes W.haar (W.beta N p) hl (h := 4)
    (x := tsite l 2) (y := tsite l (2*q+3)) (by omega) (by omega) (by omega) (by omega)
  have sh := clover_pair_shift (β := W.beta N p) W.haar (0 : Site l)
    (tsite l (2*q+1)) (tsite l 2)
  have add : tsite l (2*q+1) + tsite l 2 = tsite l (2*q+3) := by
    funext k
    by_cases h : k = timeAxis <;> simp [tsite,h]; ring
  rw [zero_add,add] at sh
  exact ⟨fx,gy,sh.symm.trans eq⟩

def response (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) (U : Config g slope N p) :=
  scale g slope N p ^ 2 * (front g slope N p U *
    (back g slope N p q U - back g slope N p (q+1) U)) / remain g slope N p q

theorem mixed_integrable (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :
    Integrable (fun U => front g slope N p U * back g slope N p q U) (law g slope N p) := by
  have := law_prob g slope N p
  have hp : IsProbabilityMeasure (ravelWilsonFamily g slope).haar := (ravelWilsonFamily g slope).probability
  have f : Continuous (front g slope N p) := by
    unfold front conditioned
    apply wilsonSlabRead_continuous
    exact (clover_cont _).sub continuous_const
  have b : Continuous (back g slope N p q) := by
    unfold back conditioned
    apply wilsonSlabRead_continuous
    exact (clover_cont _).sub continuous_const
  exact (f.mul b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem response_integrable (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :
    Integrable (response g slope N p q) (law g slope N p) := by
  unfold response
  simp only [mul_sub (front _ _ _ _ _)]
  exact (((mixed_integrable g slope N p q).sub
    (mixed_integrable g slope N p (q+1))).const_mul _).div_const _

theorem conditional_exit (g : GaugeGroup) (slope : ℝ) {q : ℕ}
    (lo : 2 ≤ q) (hi : 2*(q+1)+1 ≤ (p+1)*(N+2)) :
    DependsOn (response g slope N p q)
      (↑(tracePlaneLinks (ravelLattice g slope N p) 4) : Set _) ∧
    hazard g slope N p q =
      ∫ U, response g slope N p q U ∂law g slope N p := by
  obtain ⟨f,b,e⟩ := raw_planes g slope (N := N) (p := p) lo (by omega)
  obtain ⟨_,c,h⟩ := raw_planes g slope (by omega : 2 ≤ q+1) hi
  constructor
  · intro U V eq
    rw [response,response,f eq,b eq,c eq]
  unfold response
  simp only [mul_sub (front _ _ _ _ _)]
  rw [integral_div,integral_const_mul,integral_sub (mixed_integrable g slope N p q)
    (mixed_integrable g slope N p (q+1)),← e,← h,hazard]
  congr 1
  unfold remain read
  ring

variable {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

def geometric (i : ℕ) (w : ℕ × ℕ) :=
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  Real.log (zoomWeight (middle j n)) - Real.log (zoomWeight (radius n))

def packet (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (L : List (ℕ × ℕ))
    (U : Config g slope N p) :=
  (L.map fun w => ∑ q ∈ cells N i w, response g slope N p q U).sum

theorem packet_integrable (g : GaugeGroup) (slope : ℝ) (N p i : ℕ)
    (L : List (ℕ × ℕ)) : Integrable (packet g slope N p i L) (law g slope N p) := by
  induction L with
  | nil => exact integrable_zero _ _ _
  | cons w L ih =>
    exact (integrable_finsetSum (cells N i w) (fun q _ => response_integrable g slope N p q)).add ih

theorem packet_identity (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (L : List (ℕ × ℕ)) (long : ∀ w ∈ L, 8 ≤ w.2) :
    ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      DependsOn (packet g slope N p i L)
        (↑(tracePlaneLinks (ravelLattice g slope N p) 4) : Set _) ∧
      net g slope N p i L = (L.map (geometric i)).sum -
        ∫ U, packet g slope N p i L U ∂law g slope N p := by
  induction L with
  | nil =>
    apply Eventually.of_forall
    intro a
    simp [packet,net,DependsOn]
  | cons w L ih =>
    let j := i+w.1+1
    let n := i+(w.1+w.2-2)
    have len := long w List.mem_cons_self
    have le : j ≤ n := by unfold j n; omega
    have sm : middle j n ≤ traceRadius := by
      unfold middle
      linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
    have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
    have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
    filter_upwards [pair_eventually S.pair.axial small 2,
      ih (fun z hz => long z (List.mem_cons_of_mem _ hz))] with a ord tail
    let N := m a.2
    let p := o a.1
    have low : 2 ≤ oddScale (radius n) N := ord.1.trans (odd_mono (radius_anti (Nat.le_succ n)))
    have high : 2*oddScale (middle j n) N+1 ≤ (p+1)*(N+2) :=
      (address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have each (q) (hq : q ∈ cells N i w) :=
      conditional_exit g slope (low.trans (Finset.mem_Ico.mp hq).1)
        (N := N) (p := p) (by
          have lt : q < oddScale (middle j n) N := (Finset.mem_Ico.mp hq).2
          omega)
    constructor
    · intro U V eq
      change (∑ q ∈ cells N i w, response g slope N p q U) + packet g slope N p i L U =
        (∑ q ∈ cells N i w, response g slope N p q V) + packet g slope N p i L V
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun q h => (each q h).1 eq) (tail.1 eq)
    · have eq : (∫ U, packet g slope N p i (w::L) U ∂law g slope N p) =
          (∑ q ∈ cells N i w, hazard g slope N p q) +
            ∫ U, packet g slope N p i L U ∂law g slope N p := by
        have ints (q : ℕ) (_ : q ∈ cells N i w) := response_integrable g slope N p q
        exact (integral_add (integrable_finsetSum _ ints) (packet_integrable g slope N p i L)).trans
          (congrArg (· + (∫ U, packet g slope N p i L U ∂law g slope N p))
            ((integral_finsetSum _ ints).trans (Finset.sum_congr rfl fun q h => (each q h).2.symm)))
      change geometric i w - (∑ q ∈ cells N i w, hazard g slope N p q) + net g slope N p i L =
        geometric i w + (L.map (geometric i)).sum -
          ∫ U, packet g slope N p i (w::L) U ∂law g slope N p
      rw [eq]
      have t : net g slope N p i L = _ := tail.2
      rw [t]
      dsimp only [N,p]; ring

theorem plane_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B c : ℝ} (rate : c < 43/192)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, (L.map (geometric i)).sum - (B + c * bill i L) ≤
        ∫ U, packet g slope (m a.2) (o a.1) i L U ∂law g slope (m a.2) (o a.1)) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  apply conditioned_transfer hg hs C fit rate (B := B)
  intro L ord ok
  apply ((bound L ord ok).and_eventually (packet_identity C fit L (fun w h => (ok w h).2))).mono
  rintro a ⟨low,_,eq⟩
  rw [eq]
  exact sub_le_comm.mp low

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner

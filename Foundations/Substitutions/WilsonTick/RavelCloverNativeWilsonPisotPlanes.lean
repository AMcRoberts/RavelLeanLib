import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonStripLimit

/-! # Pisot first entry on the conditioned Wilson measure

Sort the geometric mass by first coincidence. Lay it along increasing
odd addresses, sharing a cell fractionally at a cut. The last portion
is exactly the normalized unmatched width. Reflection positivity orders
the integrated responses in the opposite direction.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {N p i l r : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target}

/-- Rightmost fraction u of the cells in [l,r). -/
def share (l r : ℕ) (u : ℝ) (q : ℕ) :=
  min 1 (max 0 ((q:ℝ)+1-((r:ℝ)-u*((r:ℝ)-l))))

theorem share_sum (lr : l ≤ r) {u : ℝ} (un : 0 ≤ u) (up : u ≤ 1) :
    ∑ q ∈ Finset.Ico l r, share l r u q = ((r-l:ℕ):ℝ)*u := by
  let z := (r:ℝ)-u*((r:ℝ)-l)
  have h := sub_nonneg.mpr (show (l:ℝ) ≤ r by exact_mod_cast lr)
  have low : (l:ℝ) ≤ z := by unfold z; linarith only [mul_le_of_le_one_left h up]
  have high : z ≤ r := sub_le_self _ (mul_nonneg un h)
  have partialSum (s : ℕ) (le : l ≤ s) :
      ∑ q ∈ Finset.Ico l s, share l r u q = max 0 ((s:ℝ)-z) := by
    induction s,le using Nat.le_induction with
    | base => simp [max_eq_left (sub_nonpos.mpr low)]
    | succ s le ih =>
      rw [Finset.sum_Ico_succ_top le,ih,Nat.cast_add,Nat.cast_one]
      change max 0 ((s:ℝ)-z) + min 1 (max 0 ((s:ℝ)+1-z)) = _
      rcases le_total z (s:ℝ) with ge|lt
      · rw [max_eq_right (by linarith : 0 ≤ (s:ℝ)-z),
          max_eq_right (by linarith : 0 ≤ (s:ℝ)+1-z),min_eq_left (by linarith)]
        ring
      rw [max_eq_left (sub_nonpos.mpr lt),min_eq_right (max_le (by norm_num) (by linarith)),zero_add]
  rw [partialSum _ lr,max_eq_right (sub_nonneg.mpr high),Nat.cast_sub lr]
  unfold z
  ring

def unpaidPart (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) (u : ℝ) :=
  ∑ q ∈ Finset.Ico l r, share l r u q * hazard g slope N p q

theorem tail_comparison (hs : 0 < slope) (low : 1 ≤ l) (lr : l ≤ r)
    (high : 2*r+1 ≤ (p+1)*(N+2)) {u : ℝ} (un : 0 ≤ u) (up : u ≤ 1) :
    0 ≤ unpaidPart g slope N p l r u ∧
    unpaidPart g slope N p l r u ≤ u * ∑ q ∈ Finset.Ico l r, hazard g slope N p q := by
  have mono : Monotone (share l r u) := by
    intro q s le
    unfold share
    gcongr
  have anti : AntitoneOn (hazard g slope N p) (↑(Finset.Ico l r) : Set ℕ) := by
    intro q hq s hS le
    obtain ⟨lo,_⟩ := Finset.mem_Ico.mp hq
    have sr := (Finset.mem_Ico.mp hS).2
    clear hS
    induction s,le using Nat.le_induction with
    | base => exact le_rfl
    | succ s qs ih => exact (hazard_step hs (by omega : 1 ≤ s) (by omega)).trans (ih (by omega))
  constructor
  · apply Finset.sum_nonneg
    intro q hq
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hq
    exact mul_nonneg (le_min zero_le_one (le_max_left _ _))
      (hazard_range hs (low.trans a) (by omega)).1
  rcases lr.eq_or_lt with eq|lt
  · simp [unpaidPart,eq]
  have c := ((mono.monotoneOn _).antivaryOn anti).card_mul_sum_le_sum_mul_sum
  rw [Nat.card_Ico,share_sum lr un up,mul_assoc] at c
  exact le_of_mul_le_mul_left c (by exact_mod_cast Nat.sub_pos_of_lt lt : (0:ℝ) < ↑(r-l:ℕ))

def residual (g : GaugeGroup) (slope : ℝ) (N p l r : ℕ) (u : ℝ)
    (U : Config g slope N p) :=
  ∑ q ∈ Finset.Ico l r, share l r u q * response g slope N p q U

theorem residual_integral (g : GaugeGroup) (slope : ℝ) (low : 2 ≤ l)
    (high : 2*r+1 ≤ (p+1)*(N+2)) (u : ℝ) :
    (∫ U, residual g slope N p l r u U ∂law g slope N p) = unpaidPart g slope N p l r u := by
  unfold residual unpaidPart
  rw [integral_finsetSum _ (fun q _ => (response_integrable g slope N p q).const_mul _)]
  refine Finset.sum_congr rfl fun q h => ?_
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
  rw [integral_const_mul,(conditional_exit g slope (low.trans a)
    (N := N) (p := p) (by omega)).2]

def fraction (F : Forest P) (b : Fin F.roots) (d : ℕ) :=
  F.liveWidth b d / ovLen P.ell (F.seed b)

/-- A single block depth and one rate for every realized root, strip,
mesh, volume and positive coupling slope. -/
theorem pisot_planes (P : Target) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (F : Forest P) (b : Fin F.roots) (d : ℕ),
      ∀ (g : GaugeGroup) (slope : ℝ), 0 < slope →
      ∀ (N p l r : ℕ), 2 ≤ l → l ≤ r → 2*r+1 ≤ (p+1)*(N+2) →
        let left := ∫ U, residual g slope N p l r (fraction F b (d*K)) U ∂law g slope N p
        0 ≤ left ∧ left ≤ θ^d * ∑ q ∈ Finset.Ico l r, hazard g slope N p q := by
  obtain ⟨K,θ,kp,tn,ts,decay⟩ := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  refine ⟨K,θ,kp,tn,ts,?_⟩
  intro F b d g slope hs N p l r low lr high
  have nn : 0 ≤ fraction F b (d*K) := div_nonneg (F.live_nn b _) (F.root_pos b).le
  have le : fraction F b (d*K) ≤ θ^d := by
    apply (div_le_iff₀ (F.root_pos b)).mpr
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans P.pisot.2.1) (d*K))).mpr
    exact (decay _ (F.realized b) d).trans_eq (by ring)
  have bound := tail_comparison (g := g) hs (by omega : 1 ≤ l) lr high nn
    (le.trans (pow_le_one₀ tn ts.le))
  dsimp only
  rw [residual_integral g slope low high]
  refine ⟨bound.1,bound.2.trans (mul_le_mul_of_nonneg_right le ?_)⟩
  apply Finset.sum_nonneg
  intro q h
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
  exact (hazard_range hs (by omega : 1 ≤ q) (by omega)).1

def leftOn (F : Forest P) (b : Fin F.roots) (d : ℕ)
    (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) :=
  ∫ U, residual g slope N p (oddScale (radius (i+(w.1+w.2-2))) N)
    (oddScale (middle (i+w.1+1) (i+(w.1+w.2-2))) N)
    (fraction F b d) U ∂law g slope N p

/-- The depth index in this sum counts Pisot blocks. Both endpoints
and every clover insertion stay on the original conditioned grid. -/
theorem strip_remainder_series (P : Target) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (F : Forest P) (b : Fin F.roots) (s : ℝ), 0 < s →
      ∀ (g : GaugeGroup) (N p l r : ℕ), 2 ≤ l → l ≤ r → 2*r+1 ≤ (p+1)*(N+2) →
        let R := fun d : ℕ => ∫ U, residual g s N p l r (fraction F b (d*K)) U ∂law g s N p
        let T := ∑ q ∈ Finset.Ico l r, hazard g s N p q
        Summable R ∧ (∑' d, R d) ≤ (1-θ)⁻¹*T ∧ ∀ d : ℕ, (1-θ^d)*T ≤ T-R d := by
  obtain ⟨K,θ,kp,tn,ts,est⟩ := pisot_planes P
  refine ⟨K,θ,kp,tn,ts,?_⟩
  intro F b s hs g N p l r low lr high R T
  have pay (d : ℕ) : 0 ≤ R d ∧ R d ≤ θ^d*T := est F b d g s hs N p l r low lr high
  have geom := (hasSum_geometric_of_lt_one tn ts).mul_right T
  have sm := Summable.of_nonneg_of_le (fun d => (pay d).1)
    (fun d => (pay d).2) geom.summable
  refine ⟨sm,(sm.tsum_le_tsum (fun d => (pay d).2) geom.summable).trans_eq geom.tsum_eq,?_⟩
  intro d
  rw [sub_mul,one_mul]
  exact sub_le_sub_left (pay d).2 _

/-- A uniform comparison on the actual response. Only the strip is
fixed before taking the grid filter. The depth is still free afterwards. -/
theorem native_block (P : Target) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (w : ℕ × ℕ), 8 ≤ w.2 → ∀ᶠ a in nested,
        ∀ (F : Forest P) (b : Fin F.roots) (d : ℕ),
          let T := ∫ U, packet g slope (m a.2) (o a.1) i [w] U ∂law g slope (m a.2) (o a.1)
          let R := leftOn F b (d*K) g slope (m a.2) (o a.1) i w
          0 ≤ R ∧ (1-θ^d)*T ≤ T-R := by
  obtain ⟨K,θ,kp,tn,ts,est⟩ := pisot_planes P
  refine ⟨K,θ,kp,tn,ts,fun w long => ?_⟩
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : j ≤ n := by unfold j n; omega
  have sm : middle j n ≤ traceRadius := by
    unfold middle
    linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
  have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  filter_upwards [pair_eventually S.pair.axial small 2,strip_value hs C fit w long,
    strip_on_planes hs C fit w long] with a ord row planes F b d
  let l := oddScale (radius n) (m a.2)
  let r := oddScale (middle j n) (m a.2)
  have low : 2 ≤ l := ord.1.trans (odd_mono (radius_anti (Nat.le_succ n)))
  have lr : l ≤ r := odd_mono (by unfold middle; linarith only [radius_anti le])
  have hi : 2*r+1 ≤ (o a.1+1)*(m a.2+2) :=
    (address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e := est F b d g slope hs _ _ l r low lr hi
  dsimp only
  rw [← planes,row,sub_mul,one_mul]
  exact ⟨e.1,sub_le_sub_left e.2 _⟩

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner

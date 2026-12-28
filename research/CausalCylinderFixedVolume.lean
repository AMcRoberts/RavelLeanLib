import research.CausalCylinderMobile

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise
open Recut (half cost)
open scoped ComplexConjugate
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}
local notation "L" => ravelLattice g slope N p

variable {v : Letters (k+1)} {i : Fin (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}

/-- The other insertions only need a lattice margin at the plane.
The distinguished insertion keeps its physical separation. -/
theorem padded_zero (hg : g.IsSimple) (hs : 0 < slope)
    (single : SingleScale (promote ∘ v) i) {r ε : ℝ}
    (rp : 0 < r) (fit : r ≤ traceRadius) (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p (k+1),
      Mobile i p r (tickPad N) (locate (family g slope) N p z) →
      ‖entry g slope v N p z‖ ≤ ε := by
  obtain ⟨B,bp,cap⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have cp := div_pos bp (pow_pos (half_pos rp) 8)
  have small := div_pos (pow_pos ep 2) cp
  filter_upwards [cap,env,compression hg hs v,(far.atTop_mul_const rp).eventually_ge_atTop 4,
    thermal_pair hs g k small] with N plane ready cmp wide pair p z inside
  refine (cmp p z).trans ?_
  obtain ⟨w,y,hy,iy,gap,rest⟩ := mobile_place rp wide inside
  let f := promote ∘ v
  obtain ⟨u,x,ix,eq⟩ := centered_split hs ready.2.2.1 i f single
    (fun j => z j + w) y iy hy rest
  have move : entry g slope f N p (fun j => z j + w) = entry g slope f N p z :=
    moment_translate hs N p (basis ∘ f) z w
  rw [← move,eq]
  apply le_of_sq_le_sq _ ep.le
  have pay := plane p y iy (f i) single.1 _ (half_pos rp) ((half_lt_self rp).le.trans fit) gap
  exact (pair p (fun _ => false) u x ix _ (real_cont _ _ _ _ _ _)).trans
    ((mul_le_mul_of_nonneg_left pay small.le).trans_eq (div_mul_cancel₀ _ cp.ne'))

/-- At every suitable volume, keep the entire tested value at sites
where the lattice cut cannot fit. No site is discarded. -/
theorem tested_zero (hg : g.IsSimple) (hs : 0 < slope)
    (single : SingleScale (promote ∘ v) i)
    (box : (family g slope).suitable p t) (ok : CheckBox (promote ∘ v) i p t)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z : Sites g slope N p (k+1),
      ‖t (locate (family g slope) N p z) * entry g slope v N p z‖ ≤ ε := by
  obtain ⟨M,mn,bound⟩ := Recut.test_bounded t
  have mp := add_pos_of_nonneg_of_pos mn one_pos
  have useSmall {w : ℂ} (q : Points (k+1)) (h : ‖w‖ ≤ ε/(M+1)) :
      ‖t q * w‖ ≤ ε := by
    rw [norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left ((bound q).trans (le_add_of_nonneg_right one_pos.le))
      (norm_nonneg _)).trans ((le_div_iff₀ mp).mp h)
  rcases ok with all|⟨clear,safe⟩
  · obtain ⟨r,rp,fit,good⟩ := compact_cut all
    filter_upwards [mobile_vanish hg hs single rp fit (div_pos ep mp)] with N small z
    by_cases mem : locate (family g slope) N p z ∈ tsupport t
    · exact useSmall _ (small p z (good _ mem))
    rw [image_eq_zero_of_notMem_tsupport mem,zero_mul,norm_zero]
    exact ep.le
  obtain ⟨r,rp,fit,B,bp,flat⟩ := mobile_flat box clear safe
  obtain ⟨A,_,cap⟩ := single_cap hg hs single
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N : ℕ => B*A / ((N:ℝ)+2)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp far)
  filter_upwards [padded_zero hg hs single rp fit (div_pos ep mp),flat,cap,
    compression hg hs v,lim.eventually (gt_mem_nhds ep)] with N small out raw cmp price z
  by_cases hit : Mobile i p r (tickPad N) (locate (family g slope) N p z)
  · exact useSmall _ (small p z hit)
  rw [norm_mul]
  exact (mul_le_mul (out _ hit) ((cmp p z).trans (raw p z)) (norm_nonneg _)
    (by positivity)).trans ((le_of_eq (by field_simp :
      B/((N:ℝ)+2)^8 * (A*((N:ℝ)+2)^4) = B*A/((N:ℝ)+2)^4)).trans price.le)


theorem absolute_fixed (hg : g.IsSimple) (hs : 0 < slope)
    (single : SingleScale (promote ∘ v) i)
    (box : (family g slope).suitable p t) (ok : CheckBox (promote ∘ v) i p t) :
    Tendsto (fun N => ∑ z, ‖contribution g slope v t N p z‖) atTop (𝓝 0) := by
  have vp : 0 < (2*((p:ℝ)+1))^(4*(k+1)) := by positivity
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [tested_zero hg hs single box ok (div_pos (half_pos ep) vp)] with N small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have pay := Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
    mul_le_mul_of_nonneg_left (small z) (norm_nonneg (((family g slope).mesh N:ℂ)^(4*(k+1)))))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,rectangle_cost,
    mul_div_cancel₀ _ vp.ne'] at pay
  refine lt_of_le_of_lt (le_trans (Finset.sum_le_sum ?_) pay) (half_lt_self ep)
  intro z _
  rw [contribution,Recut.testWeights,mul_assoc,norm_mul]
  exact le_rfl

theorem fixed_zero (hg : g.IsSimple) (hs : 0 < slope)
    (single : SingleScale (promote ∘ v) i)
    (box : (family g slope).suitable p t) (ok : CheckBox (promote ∘ v) i p t) :
    Tendsto (fun N => full g slope (basis ∘ v) t N p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (absolute_fixed hg hs single box ok) (fun _ => norm_nonneg _) fun N => ?_
  rw [full_sum]
  exact norm_sum_le _ _

end
end NativePisotInterface.Singular.Past.Wilson

#print axioms NativePisotInterface.Singular.Past.Wilson.absolute_fixed
#print axioms NativePisotInterface.Singular.Past.Wilson.fixed_zero

import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseLinear

/-! # Extracting a signed contribution on a small set of sites -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

variable {ι : Type*}

theorem halve (S : Finset ι) (f : ι → ℝ) {δ : ℝ}
    (h : 2*δ < ∑ i ∈ S, |f i|) :
    ∃ T ⊆ S, δ < |∑ i ∈ T, f i| := by
  classical
  by_contra! no
  have a := no (S.filter (fun i => 0 ≤ f i)) (Finset.filter_subset _ _)
  have b := no (S.filter (fun i => ¬ 0 ≤ f i)) (Finset.filter_subset _ _)
  have e : ∑ i ∈ S, |f i| = (∑ i ∈ S with 0 ≤ f i, f i) -
      (∑ i ∈ S with ¬ 0 ≤ f i, f i) := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p : 0 ≤ f i
    · simp [p,abs_of_nonneg p]
    simp [p,abs_of_neg (lt_of_not_ge p)]
  rw [e] at h
  linarith only [h,(abs_le.mp a).2,(abs_le.mp b).1]

theorem signed_piece (S : Finset ι) (z : ι → ℂ) {ε : ℝ}
    (h : ε < ∑ i ∈ S, ‖z i‖) :
    ∃ T ⊆ S, ε/4 < ‖∑ i ∈ T, z i‖ := by
  have e := h.trans_le (Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (z i))
  rw [Finset.sum_add_distrib] at e
  by_cases p : 2*(ε/4) < ∑ i ∈ S, |(z i).re|
  · obtain ⟨T,sub,hT⟩ := halve S (fun i => (z i).re) p
    rw [← Complex.re_sum] at hT
    exact ⟨T,sub,hT.trans_le (Complex.abs_re_le_norm _)⟩
  obtain ⟨T,sub,hT⟩ := halve S (fun i => (z i).im) (δ := ε/4) (by linarith only [p,e])
  rw [← Complex.im_sum] at hT
  exact ⟨T,sub,hT.trans_le (Complex.abs_im_le_norm _)⟩

theorem small_piece (S : Finset ι) (w : ι → ℝ) (z : ι → ℂ) {ε δ : ℝ}
    (ep : 0 < ε) (dp : 0 < δ) (nn : ∀ i, 0 ≤ w i)
    (tiny : ∀ i, w i ≤ δ/2)
    (high : ∀ i ∈ S, 2*ε/δ * w i ≤ ‖z i‖)
    (massive : ε < ∑ i ∈ S, ‖z i‖) :
    ∃ T ⊆ S, (∑ i ∈ T, w i) ≤ δ ∧ ε/4 < ‖∑ i ∈ T, z i‖ := by
  classical
  let A := S.powerset.filter fun T => ε < ∑ i ∈ T, ‖z i‖
  have ne : A.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,massive⟩⟩
  obtain ⟨U,hU,least⟩ := Finset.exists_min_image A Finset.card ne
  obtain ⟨us,massU⟩ := Finset.mem_filter.mp hU
  have sub := Finset.mem_powerset.mp us
  have un : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro e
    rw [e,Finset.sum_empty] at massU
    exact ep.not_gt massU)
  obtain ⟨i,hi⟩ := un
  have rest : (∑ j ∈ U.erase i, ‖z j‖) ≤ ε := by
    by_contra! bad
    exact (Finset.card_erase_lt_of_mem hi).not_ge (least _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),bad⟩))
  have bound : (∑ j ∈ U.erase i, w j) ≤ δ/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*ε/δ)
    rw [Finset.mul_sum,show 2*ε/δ*(δ/2)=ε by field_simp]
    exact (Finset.sum_le_sum fun j hj => high j (sub (Finset.mem_of_mem_erase hj))).trans rest
  obtain ⟨T,tu,pay⟩ := signed_piece U z massU
  refine ⟨T,tu.trans sub,(Finset.sum_le_sum_of_subset_of_nonneg tu (fun j _ _ => nn j)).trans ?_,pay⟩
  linarith only [Finset.sum_erase_add _ w hi,bound,tiny i]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

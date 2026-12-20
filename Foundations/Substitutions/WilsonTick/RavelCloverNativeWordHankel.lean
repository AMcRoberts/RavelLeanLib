import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordLaw

/-! # An exact positive spectrum for the connected Wilson word at every tick -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


theorem plane_gram {m : ℕ} (X : Fin m → Config g slope N p → ℝ)
    (cx : ∀ i, Continuous (X i)) (loc : ∀ i, PlaneLocal g slope N p (X i))
    (v : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (plane g slope N p (X i) (X j) * v j) := by
  have := law_prob g slope N p
  let F := fun U => ∑ i, v i * X i U
  have cf : Continuous F := continuous_finsetSum _ fun i _ => (cx i).const_mul _
  have lf : PlaneLocal g slope N p F := by
    intro U V same
    exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (loc i U V same)
  have pos := plane_nonneg F
  rw [plane_eq cf cf lf lf] at pos
  refine pos.trans_eq ?_
  have hi (i j : Fin m) : Integrable (fun U => v i * X i U * (v j * X j (reflConf U)))
      (law g slope N p) :=
    (((cx i).const_mul _).mul (((cx j).comp reflConf_continuous).const_mul _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold F
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [plane_eq (cx i) (cx j) (loc i) (loc j),← integral_mul_const,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U => by ring)

theorem site_cut (hz : 0 < traceNormalization g slope N) (big : 3 ≤ (p+1)*(N+2))
    {x : Sites g slope N p n} {m : ℕ} (room : Room g slope N p x m) :
    cutForm (fun j => residual g slope N p x (j-2)) 3 m := by
  intro v
  let X := fun i : Fin m => centeredWord g slope N p (advance (advance x i.val) 1)
  have cx (i) : Continuous (X i) := fluct_cont (field_cont _ _ _ _ _)
  have loc (i : Fin m) : PlaneLocal g slope N p (X i) :=
    PlaneLocal.fluctuate (field_local big (room.fits (show i.val ≤ m by omega)).next_inside)
  refine (plane_gram X cx loc v).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have eq : plane g slope N p (X i) (X j) = residual g slope N p x (i.val+j.val+1) :=
    site_entry hz big room (by omega) (by omega)
  simp only [eq,show i.val+j.val+3-2 = i.val+j.val+1 by omega]

theorem connected_quadrature (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n} {m : ℕ}
    (hm : 1 ≤ m) (room : Room g slope N p x m) :
    ∃ d : ℕ, ∃ r w : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, 1 ≤ k → k+1 ≤ 2*m → residual g slope N p x k = ∑ i, w i*r i^k := by
  obtain ⟨d,r,w,hr,hw,e⟩ := cut_quadrature hm (link_cut hs hz room) (site_cut hz big room)
  refine ⟨d,r,w,hr,hw,?_⟩
  rintro (_|k) lo hk
  · omega
  · simpa only [show k+3-2 = k+1 by omega] using e k (by omega)

end
end Foundations.Substitutions.WilsonTick.CloverNative

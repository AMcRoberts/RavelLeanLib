import Foundations.Substitutions.WilsonTick.RavelReflectionKernel

/-! # Strict detection of a positive boundary fiber by a finite moment -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology
noncomputable section
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [Fintype ι]

private theorem peak_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def Blind (μ : Measure X) (v : X → ι → ℝ) (f : X → ℝ) :=
  ∀ n : ℕ, ∀ g : Fin n → ι, (∫ x, f x * ∏ j, v x (g j) ∂μ) = 0

section
variable {v : X → ι → ℝ} {f : X → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [Fintype ι] in
private theorem blind_step (h : Blind μ v f) (i : ι) :
    Blind μ v (fun x => f x * v x i) := by
  intro n g
  have a := h (n+1) (Fin.cons i g)
  simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using a

omit [Fintype ι] in
private theorem blind_sub (hv : ∀ i, Continuous (fun x => v x i))
    (hf : Continuous f) (h : Blind μ v f) (i : ι) (c : ℝ) :
    Blind μ v (fun x => f x * (v x i - c)) := by
  intro n g
  have hp : Continuous (fun x => ∏ j, v x (g j)) := continuous_finsetProd _ fun j _ => hv _
  have eq (x : X) : f x * (v x i - c) * (∏ j, v x (g j)) =
      f x * v x i * (∏ j, v x (g j)) - c * (f x * ∏ j, v x (g j)) := by ring
  simp_rw [eq]
  have a : Integrable (fun x => f x * v x i * ∏ j, v x (g j)) μ := peak_int ((hf.mul (hv i)).mul hp)
  have b : Integrable (fun x => c * (f x * ∏ j, v x (g j))) μ := peak_int ((hf.mul hp).const_mul _)
  rw [integral_sub a b,integral_const_mul,blind_step h i n g,h n g,mul_zero,sub_zero]

private def featureDist (v : X → ι → ℝ) (z x : X) := ∑ i, (v x i - v z i)^2

private theorem blind_peak (hv : ∀ i, Continuous (fun x => v x i))
    (hf : Continuous f) (h : Blind μ v f) (z : X) (K : ℝ) (m : ℕ) :
    Blind μ v (fun x => f x * (K - featureDist v z x)^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    let F := fun x => f x * (K - featureDist v z x)^m
    let d := fun i x => v x i - v z i
    have cd (i) : Continuous (d i) := (hv i).sub continuous_const
    have cf : Continuous F := hf.mul ((continuous_const.sub
      (continuous_finsetSum _ fun i _ => (cd i).pow 2)).pow m)
    intro n g
    let p := fun x => ∏ j, v x (g j)
    have cp : Continuous p := continuous_finsetProd _ fun j _ => hv _
    have eq (x : X) : f x * (K - featureDist v z x)^(m+1) * p x =
        K * (F x*p x) - ∑ i, F x * d i x * d i x * p x := by
      unfold F
      rw [pow_succ,mul_sub ( _ ^ m),mul_sub,sub_mul]
      congr 1
      · ring
      · conv_lhs => unfold featureDist
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by unfold d featureDist; ring
    have ib (i) : Integrable (fun x => F x * d i x * d i x * p x) μ :=
      peak_int (((cf.mul (cd i)).mul (cd i)).mul cp)
    have ia : Integrable (fun x => K * (F x*p x)) μ := peak_int ((cf.mul cp).const_mul _)
    change (∫ x, f x * (K - featureDist v z x)^(m+1) * p x ∂μ) = 0
    simp_rw [eq]
    rw [integral_sub ia (integrable_finsetSum _ fun i _ => ib i),integral_const_mul,
      integral_finsetSum _ fun i _ => ib i]
    have zero : (∫ x, F x*p x ∂μ) = 0 := ih n g
    rw [zero,mul_zero,Finset.sum_eq_zero,sub_zero]
    intro i _
    exact blind_sub hv (cf.mul (cd i)) (blind_sub hv cf ih i (v z i)) i (v z i) n g

variable [μ.IsOpenPosMeasure]

private theorem not_blind (hv : ∀ i, Continuous (fun x => v x i)) (hf : Continuous f)
    (z : X) (pos : ∀ x, v x = v z → 0 < f x) : ¬ Blind μ v f := by
  intro h
  let D := featureDist v z
  have cd : Continuous D := continuous_finsetSum _ fun i _ => ((hv i).sub continuous_const).pow 2
  have dz : D z = 0 := by simp [D,featureDist]
  have nd (x : X) : 0 ≤ D x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have dpos (x : X) (hx : f x ≤ 0) : 0 < D x := by
    by_contra! he
    apply (not_lt_of_ge hx) (pos x _)
    funext i
    have hi : (v x i - v z i)^2 ≤ D x := Finset.single_le_sum
      (f := fun i => (v x i - v z i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans he) (sq_nonneg _)))
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨z,Set.mem_univ _⟩ cd.continuousOn
  have upper (x) : D x ≤ D w := hw (Set.mem_univ x)
  obtain ⟨δ,hd,hδ⟩ : ∃ δ > 0, ∀ x, f x ≤ 0 → δ ≤ D x := by
    by_cases ne : {x | f x ≤ 0}.Nonempty
    · obtain ⟨u,hu,hmin⟩ := (isClosed_le hf continuous_const).isCompact.exists_isMinOn ne cd.continuousOn
      exact ⟨_,dpos u hu,fun x hx => hmin hx⟩
    · exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩
  let K := D w + δ
  let r := D w + δ/2
  have hr : 0 < r := add_pos_of_nonneg_of_pos (nd _) (half_pos hd)
  let q := D w / r
  have hq : 0 ≤ q := div_nonneg (nd _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr (by unfold r; linarith)
  let p := fun x => (K - D x) / r
  have cp : Continuous p := (continuous_const.sub cd).div_const _
  have np (x) : 0 ≤ p x := div_nonneg (by unfold K; linarith [upper x]) hr.le
  let b := fun x => max 0 (min (f x) (p x - 1))
  have cb : Continuous b := continuous_const.max (hf.min (cp.sub continuous_const))
  have bp : 0 < ∫ x, b x ∂μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := z) cb (peak_int cb) (fun x => le_max_left _ _)
    apply ne_of_gt
    apply lt_max_of_lt_right
    apply lt_min (pos z rfl)
    have e : 1 < p z := (one_lt_div hr).mpr (by unfold K r; linarith)
    linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (∫ x, |f x| ∂μ)
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds bp)).exists
  have pt (x : X) : b x ≤ f x * p x ^ m + q^m * |f x| := by
    rcases le_total (f x) 0 with hx|hx
    · have pq : p x ≤ q := div_le_div_of_nonneg_right (by unfold K; linarith [hδ x hx]) hr.le
      have hn := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (np x) pq m) hx
      rw [abs_of_nonpos hx]
      unfold b
      apply max_le <;> linarith [min_le_left (f x) (p x - 1)]
    have nn := mul_nonneg (pow_nonneg hq m) (abs_nonneg (f x))
    have nn' := mul_nonneg hx (pow_nonneg (np x) m)
    apply max_le (add_nonneg nn' nn)
    rcases le_total 1 (p x) with a|a
    · exact (min_le_left _ _).trans ((le_mul_of_one_le_right hx (one_le_pow₀ a)).trans
        (le_add_of_nonneg_right nn))
    · exact (min_le_right _ _).trans ((sub_nonpos.mpr a).trans (add_nonneg nn' nn))
  have hz : (∫ x, f x * p x ^ m ∂μ) = 0 := by
    have e := blind_peak hv hf h z K m 0 Fin.elim0
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at e
    unfold p D
    simp_rw [div_pow,← mul_div_assoc,integral_div,e,zero_div]
  have a : Integrable (fun x => f x * p x ^ m) μ := peak_int (hf.mul (cp.pow m))
  have b' : Integrable (fun x => q^m * |f x|) μ := (peak_int hf.abs).const_mul _
  have k := integral_mono (peak_int cb) (a.add b') pt
  simp only [Pi.add_apply] at k
  rw [integral_add a b',hz,zero_add,integral_const_mul] at k
  exact (not_lt_of_ge k) hm

theorem positive_feature_degree (hv : ∀ i, Continuous (fun x => v x i))
    (hf : Continuous f) (z : X) (pos : ∀ x, v x = v z → 0 < f x) :
    ∃ m, 0 < featurePower μ v (fun x => (f x : ℂ)) m := by
  have h := not_blind (μ := μ) hv hf z pos
  unfold Blind at h
  push Not at h
  obtain ⟨n,g,hg⟩ := h
  refine ⟨n,Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨g,Finset.mem_univ _,?_⟩⟩
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal]
  exact Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hg)

end
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.positive_feature_degree

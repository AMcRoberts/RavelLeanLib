import Foundations.Substitutions.WilsonTick.ReturnCarrierStability
import Foundations.Substitutions.WilsonTick.FieldContinuumTransport

/-! Uniform observation of the transported Wilson field by its based
loop traces. The estimate spends the existing exponential path budget. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.RG YM.Next.Foundations
open SU2 Bridge Orient
open scoped Matrix.Norms.Frobenius Quaternion Topology

noncomputable section

private theorem walk_discrepancy_le_length {G : Gauge} (U V : CoverConfig G)
    (d : ℝ) (close : ∀ e, ‖G.mat (U e)-G.mat (V e)‖ ≤ d) (x : Cover) (w : Walk) :
    wilsonWalkDiscrepancy U V x w ≤ w.length*d := by
  induction w generalizing x with
  | nil => simp [wilsonWalkDiscrepancy]
  | cons e w ih =>
    simp only [wilsonWalkDiscrepancy, wilson_step_discrepancy,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    have h := add_le_add (close (e.used x)) (ih (x+e.vec))
    linarith only [h]

/-- The path budget gives a Lipschitz bound in the uniform link
distance, with no factor for lattice volume or number of paths. -/
theorem wilson_continuum_norm_link_bound {G : Gauge}
    (a : Slot → ℝ) {σ C d : ℝ} (σ0 : 0 < σ) (d0 : 0 ≤ d)
    (H : SumBudget (fun s => |a s| * Real.exp (σ*s.length)) C) (U V : CoverConfig G)
    (close : ∀ e, ‖G.mat (U e)-G.mat (V e)‖ ≤ d) :
    |‖wilsonContinuumRow a U‖ - ‖wilsonContinuumRow a V‖| ≤
      (max 4 (G.colorScale⁻¹)*d/σ)*C := by
  have absSummable : Summable (fun s => |a s|) := H.2.1.of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun s =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))
  let K := max 4 (G.colorScale⁻¹)
  let q := K*d/σ
  have K0 : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)
  have q0 : 0 ≤ q := div_nonneg (mul_nonneg K0 d0) σ0.le
  have slot (s : Slot) : wilsonSlotDiscrepancy s U V ≤ K*d*s.length := by
    have ht := walk_discrepancy_le_length U V d close 0 s.walk
    have hl := walk_discrepancy_le_length U V d close s.offset (square s.plaq.val.1 s.plaq.val.2)
    change wilsonWalkDiscrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2) ≤ (4:ℝ)*d at hl
    apply (min_le_right _ _).trans
    have h₁ : 4 * wilsonWalkDiscrepancy U V 0 s.walk ≤ K*(s.walk.length*d) :=
      (mul_le_mul_of_nonneg_left ht (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h₂ : wilsonWalkDiscrepancy U V s.offset (square s.plaq.val.1 s.plaq.val.2) / G.colorScale ≤
        K*(4*d) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ (4*d)*G.colorScale⁻¹ :=
          mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr G.colorScale_pos.le)
        _ ≤ K*(4*d) := by
          rw [mul_comm (4*d)]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    unfold Slot.length
    push_cast
    nlinarith only [h₁,h₂]
  have scale (s : Slot) : K*d*s.length ≤ q*Real.exp (σ*s.length) := by
    have hl : σ*s.length ≤ Real.exp (σ*s.length) := by
      have t := Real.add_one_le_exp (σ*s.length)
      linarith only [t]
    calc
      _ = q*(σ*s.length) := by unfold q; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl q0
  refine (wilson_continuum_norm_soft_discrepancy absSummable U V).trans ?_
  unfold wilsonFieldDiscrepancy
  calc
    _ ≤ ∑' s, q * (|a s| * Real.exp (σ*s.length)) :=
      (wilson_field_discrepancy_summable absSummable U V).tsum_le_tsum (fun s => by
        rw [mul_left_comm q]
        exact mul_le_mul_of_nonneg_left ((slot s).trans (scale s)) (abs_nonneg _))
        (H.2.1.mul_left q)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left H.2.2 q0

/-- A prescribed error in the transported physical field is achieved
by one tolerance for based Wilson traces at every periodic cutoff.
All coefficients and paths are those of the original readout. -/
theorem wilson_based_traces_control_field {σ C ε : ℝ} (σ0 : 0 < σ) (C0 : 0 ≤ C)
    (e0 : 0 < ε) :
    ∃ δ > 0, ∀ {n : Side} (U V : Config SUtwo n) (b : Site n)
      (R : PathData SUtwo) (p : PlaqAxes) {c : Clip} {Λ : ℝ} (_H : R.Bounds c σ C Λ),
      (∀ w : Walk, stop b w = b →
        |SUtwo.price (travel U b w)-SUtwo.price (travel V b w)| ≤ δ) →
      |‖wilsonCoverRow R p (expandAt b U)‖ - ‖wilsonCoverRow R p (expandAt b V)‖| < ε := by
  let K := max 4 ((SUtwo : Gauge).colorScale⁻¹)
  let L := (K*Real.sqrt 2/σ)*C
  have K0 : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)
  have L0 : 0 ≤ L := by unfold L; positivity
  let tol := ε/(1+L)
  have t0 : 0 < tol := div_pos e0 (by linarith only [L0])
  obtain ⟨δ,δ0,align⟩ := wilson_trace_alignment t0
  refine ⟨δ,δ0,?_⟩
  intro n U V b R p c Λ H reads
  obtain ⟨g,hg⟩ := align U V b Set.univ
    (fun e _ => reads _ (based_link_walk_closed b e))
    (fun e _ f _ => reads _ (by simp only [stop_append,based_link_walk_closed]))
    (fun e _ f _ k _ => reads _ (by simp only [stop_append,based_link_walk_closed]))
  let U' := expandAt b (Lattice.gauge g U)
  let V' := expandAt b V
  have close (e : Edge Cover) : ‖SUtwo.mat (U' e)-SUtwo.mat (V' e)‖ ≤ Real.sqrt 2*tol := by
    change ‖SUtwo.mat (Lattice.gauge g U (wrap n e.1+b,e.2)) -
      SUtwo.mat (V (wrap n e.1+b,e.2))‖ ≤ _
    let u := Lattice.gauge g U (wrap n e.1+b,e.2)
    let v := V (wrap n e.1+b,e.2)
    have eq : ‖SUtwo.mat u-SUtwo.mat v‖ =
        Real.sqrt 2 * ‖(Orient.lift u : ℍ[ℝ])-(Orient.lift v : ℍ[ℝ])‖ := by
      rw [mat_lift,mat_lift]
      exact SU2.φ_dist _ _
    change ‖SUtwo.mat u-SUtwo.mat v‖ ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left (hg _ (Set.mem_univ _)).le (Real.sqrt_nonneg _)
  have src : ‖wilsonCoverRow R p (expandAt b U)‖ = ‖wilsonCoverRow R p U'‖ := by
    unfold U'
    rw [expandAt_gauge]
    exact (wilson_cover_row_norm_gauge R p H (fun x => g (wrap n x+b)) (expandAt b U)).symm
  rw [src,wilson_continuum_reindex R p _ H,wilson_continuum_reindex R p _ H]
  have bound := wilson_continuum_norm_link_bound (wilsonContinuumCoefficient R p) σ0
    (mul_nonneg (Real.sqrt_nonneg 2) t0.le)
    (wilson_continuum_coefficient_budget R p (H.rows p)) U' V' close
  refine bound.trans_lt ?_
  change (K*(Real.sqrt 2*tol)/σ)*C < ε
  rw [show (K*(Real.sqrt 2*tol)/σ)*C = L*tol by unfold L; ring]
  unfold tol
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by linarith only [L0])).mpr (by nlinarith only [e0])

private theorem wrap_visit_distance {n : Side} (b : Site n) (w : Walk) (x y : Cover)
    (hy : y ∈ visits x w) :
    separation (wrap n x+b) (wrap n y+b) ≤ w.length := by
  induction w generalizing x y with
  | nil =>
    have e : y=x := by simpa [visits] using hy
    subst y
    simp
  | cons d w ih =>
    change y ∈ x :: visits (x+d.vec) w at hy
    rcases List.mem_cons.mp hy with rfl | ht
    · simp
    · have next : separation (wrap n x+b) (wrap n (x+d.vec)+b) ≤ 1 := by
        rw [map_add,wrap_vec,separation_comm,separation,show
          wrap n x+(d.vec : Site n)+b - (wrap n x+b) = d.vec by abel]
        unfold Step.vec
        split
        · rw [pdist_neg]
          exact pdist_step _
        · exact pdist_step _
      have near := separation_triangle (wrap n x+b) (wrap n (x+d.vec)+b) (wrap n y+b)
      have h := near.trans (Nat.add_le_add next (ih (x+d.vec) y ht))
      simpa only [List.length_cons,Nat.add_comm] using h

private theorem stop_mem_visits (w : Walk) (x : Cover) : stop x w ∈ visits x w := by
  induction w generalizing x with
  | nil => simp [stop,visits]
  | cons d w ih =>
    simp only [stop,visits,List.mem_cons]
    exact Or.inr (ih (x+d.vec))

private theorem stencil_wrap_distance {n : Side} (b : Site n) (s : Slot)
    (y : Cover) (hy : y ∈ s.stencil) : separation b (wrap n y+b) ≤ s.length := by
  have first (y : Cover) (hy : y ∈ visits 0 s.walk) :
      separation b (wrap n y+b) ≤ s.walk.length := by
    simpa only [map_zero,zero_add] using wrap_visit_distance b s.walk 0 y hy
  rcases Finset.mem_union.mp hy with h | h
  · exact (first y (List.mem_toFinset.mp h)).trans (Nat.le_add_right _ _)
  · have v := wrap_visit_distance b (square s.plaq.val.1 s.plaq.val.2)
      s.offset y (List.mem_toFinset.mp h)
    have off : separation b (wrap n s.offset+b) ≤ s.walk.length :=
      first s.offset (stop_mem_visits s.walk 0)
    exact (separation_triangle b (wrap n s.offset+b) (wrap n y+b)).trans
      (Nat.add_le_add off v)

/-- The same field estimate only needs bounded-length loops near the
base. Long path slots contribute the original exponential tail,
uniformly in the period. -/
theorem wilson_short_based_traces_control_field {σ C ε : ℝ} (σ0 : 0 < σ) (C0 : 0 ≤ C)
    (e0 : 0 < ε) (m : ℕ) (tail : 4*C*Real.exp (-σ*m) < ε/2) :
    ∃ δ > 0, ∀ {n : Side} (U V : Config SUtwo n) (b : Site n)
      (R : PathData SUtwo) (p : PlaqAxes) {c : Clip} {Λ : ℝ} (_H : R.Bounds c σ C Λ),
      (∀ w : Walk, stop b w = b → w.length ≤ 24*m+3 →
        |SUtwo.price (travel U b w)-SUtwo.price (travel V b w)| ≤ δ) →
      |‖wilsonCoverRow R p (expandAt b U)‖ - ‖wilsonCoverRow R p (expandAt b V)‖| < ε := by
  classical
  let K := max 4 ((SUtwo : Gauge).colorScale⁻¹)
  let L := (K*Real.sqrt 2/σ)*C
  have L0 : 0 ≤ L := by unfold L K; positivity
  let tol := (ε/2)/(1+L)
  have tol0 : 0 < tol := div_pos (by positivity) (by linarith only [L0])
  obtain ⟨δ,δ0,align⟩ := wilson_trace_alignment tol0
  refine ⟨δ,δ0,?_⟩
  intro n U V b R p c Λ H reads
  let E : Set (Edge (Site n)) := {e | separation b e.1 ≤ m ∧ separation b (e.1+step e.2) ≤ m}
  have len (e : Edge (Site n)) (he : e ∈ E) : (basedLinkWalk b e).length ≤ 8*m+1 :=
    basedLinkWalk_length b e m he.1 he.2
  obtain ⟨g,hg⟩ := align U V b E
    (fun e he => reads _ (based_link_walk_closed b e) (by have h := len e he; omega))
    (fun e he f hf => reads _ (by simp only [stop_append,based_link_walk_closed])
      (by rw [List.length_append]; have h := len e he; have h' := len f hf; omega))
    (fun e he f hf k hk => reads _ (by simp only [stop_append,based_link_walk_closed])
      (by simp only [List.length_append]; have h := len e he; have h' := len f hf; have h'' := len k hk; omega))
  let W := Lattice.gauge g U
  let Z : Config SUtwo n := fun e => if e ∈ E then V e else W e
  let W' := expandAt b W
  let Z' := expandAt b Z
  let V' := expandAt b V
  let a := wilsonContinuumCoefficient R p
  have budget := wilson_continuum_coefficient_budget R p (H.rows p)
  have close (e : Edge Cover) : ‖SUtwo.mat (W' e)-SUtwo.mat (Z' e)‖ ≤ Real.sqrt 2*tol := by
    let l : Edge (Site n) := (wrap n e.1+b,e.2)
    change ‖SUtwo.mat (W l)-SUtwo.mat (Z l)‖ ≤ _
    by_cases he : l ∈ E
    · rw [show Z l=V l from if_pos he]
      have eq : ‖SUtwo.mat (W l)-SUtwo.mat (V l)‖ =
          Real.sqrt 2 * ‖(Orient.lift (W l) : ℍ[ℝ])-(Orient.lift (V l) : ℍ[ℝ])‖ := by
        rw [mat_lift,mat_lift]
        exact SU2.φ_dist _ _
      rw [eq]
      exact mul_le_mul_of_nonneg_left (hg l he).le (Real.sqrt_nonneg _)
    · rw [show Z l=W l from if_neg he,sub_self,norm_zero]
      positivity
  let S := (wilson_continuum_slots_finite m).toFinset
  have guard (s : Slot) (hs : s ∉ S) : m ≤ s.length := by
    have h : ¬ s.length ≤ m := by simpa [S] using hs
    omega
  have short (s : Slot) (hs : s ∈ S) : s.eval Z' = s.eval V' := by
    have h : s.length ≤ m := by simpa [S] using hs
    apply s.covered
    intro e h₁ h₂
    have lo := (stencil_wrap_distance b s e.1 h₁).trans h
    have hi := (stencil_wrap_distance b s (e.1+step e.2) h₂).trans h
    rw [map_add,wrap_step,add_right_comm] at hi
    have he : (wrap n e.1+b,e.2) ∈ E := ⟨lo,hi⟩
    exact if_pos he
  let low : SUtwo.Color := ∑ s ∈ S, a s • s.eval V'
  have eZ : ‖wilsonContinuumRow a Z' - low‖ ≤ 2*Real.exp (-σ*m)*C := by
    have h := wilson_continuum_row_window_error σ0.le budget m S guard Z'
    have eq : (∑ s ∈ S, a s • s.eval Z') = low :=
      Finset.sum_congr rfl fun s hs => congrArg (fun v : SUtwo.Color => a s • v) (short s hs)
    rwa [eq] at h
  have eV : ‖wilsonContinuumRow a V' - low‖ ≤ 2*Real.exp (-σ*m)*C :=
    wilson_continuum_row_window_error σ0.le budget m S guard V'
  have tailBound : |‖wilsonContinuumRow a Z'‖-‖wilsonContinuumRow a V'‖| < ε/2 := by
    refine (abs_norm_sub_norm_le _ _).trans_lt ?_
    rw [show wilsonContinuumRow a Z' - wilsonContinuumRow a V' =
      (wilsonContinuumRow a Z'-low)-(wilsonContinuumRow a V'-low) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith only [eZ,eV,tail])
  have core : |‖wilsonContinuumRow a W'‖-‖wilsonContinuumRow a Z'‖| < ε/2 := by
    refine (wilson_continuum_norm_link_bound a σ0 (mul_nonneg (Real.sqrt_nonneg 2) tol0.le)
      budget W' Z' close).trans_lt ?_
    change (K*(Real.sqrt 2*tol)/σ)*C < ε/2
    rw [show (K*(Real.sqrt 2*tol)/σ)*C = L*tol by unfold L; ring]
    unfold tol
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by linarith only [L0])).mpr (by nlinarith only [e0])
  have src : ‖wilsonCoverRow R p (expandAt b U)‖ = ‖wilsonCoverRow R p W'‖ := by
    unfold W' W
    rw [expandAt_gauge]
    exact (wilson_cover_row_norm_gauge R p H (fun x => g (wrap n x+b)) (expandAt b U)).symm
  rw [src,wilson_continuum_reindex R p _ H,wilson_continuum_reindex R p _ H]
  change |‖wilsonContinuumRow a W'‖-‖wilsonContinuumRow a V'‖| < ε
  have ab := abs_sub_le (‖wilsonContinuumRow a W'‖) (‖wilsonContinuumRow a Z'‖) (‖wilsonContinuumRow a V'‖)
  linarith only [ab,core,tailBound]


private theorem walks_of_bounded_length_finite (m : ℕ) : {w : Walk | w.length ≤ m}.Finite := by
  let : Fintype Step := Fintype.ofInjective (fun d : Step => (d.dir,d.neg))
    (by rintro ⟨i,s⟩ ⟨j,t⟩ h; cases h; rfl)
  let h : Finite {w : Walk // w.length ≤ m} := Finite.of_injective
    (fun w : {w : Walk // w.length ≤ m} =>
      (⟨⟨w.1.length,Nat.lt_succ_of_le w.2⟩,List.get w.1⟩ :
        Σ j : Fin (m+1), Fin j.val → Step))
    (by
      intro x y eq
      exact Subtype.ext (by simpa using (congrArg
        (fun z : (Σ j : Fin (m+1), Fin j.val → Step) => List.ofFn z.2) eq)))
  exact Set.finite_coe_iff.mp h

/-- The exact finite family of closed Wilson walks at the chosen
base and length cutoff. Its ambient word set is period independent. -/
def shortBasedWilsonWalks {n : Side} (b : Site n) (m : ℕ) : Finset Walk :=
  ((walks_of_bounded_length_finite m).subset
    (show {w : Walk | w.length ≤ m ∧ stop b w = b} ⊆ _ from fun _ h => h.1)).toFinset

theorem mem_shortBasedWilsonWalks {n : Side} (b : Site n) (m : ℕ) (p : Walk) :
    p ∈ shortBasedWilsonWalks b m ↔ p.length ≤ m ∧ stop b p = b := by
  simp [shortBasedWilsonWalks]

private theorem wilson_cover_norm_le_budget {G : Gauge} (R : PathData G) (p : PlaqAxes)
    (U : CoverConfig G) {c : Clip} {σ C Λ : ℝ} (H : R.Bounds c σ C Λ) :
    ‖wilsonCoverRow R p U‖ ≤ 2*C := by
  rw [wilson_continuum_reindex R p U H]
  simpa using wilson_continuum_row_window_error H.width.le
    (wilson_continuum_coefficient_budget R p (H.rows p)) 0 ∅
    (fun s _ => Nat.zero_le s.length) U

/-- Finite quadratic observation of the physical field under any
pairing of the Wilson configurations. The witness length and all
constants depend only on the path budget and the requested error. -/
theorem wilson_field_loss_le_short_trace_losses {σ C ε : ℝ} (σ0 : 0 < σ) (C0 : 0 ≤ C)
    (e0 : 0 < ε) :
    ∃ m : ℕ, ∃ δ > 0, ∀ {n : Side} (μ : Measure (Config SUtwo n × Config SUtwo n))
      [IsProbabilityMeasure μ] (b : Site n)
      (R : PathData SUtwo) (p : PlaqAxes) {c : Clip} {Λ : ℝ} (_H : R.Bounds c σ C Λ),
      let F := fun U => ‖wilsonCoverRow R p (expandAt b U)‖
      let T := shortBasedWilsonWalks b (24*m+3)
      (∫ q, (F q.1 - F q.2)^2 ∂μ) ≤
        ε^2 + (16*C^2/δ^2) * ∑ w ∈ T,
          ∫ q, (SUtwo.price (travel q.1 b w)-SUtwo.price (travel q.2 b w))^2 ∂μ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8*C/(σ*ε))
  have h₁ : 8*C < (m : ℝ)*(σ*ε) := (div_lt_iff₀ (mul_pos σ0 e0)).mp hm
  have h₂ : σ*m ≤ Real.exp (σ*m) := by linarith only [Real.add_one_le_exp (σ*m)]
  have h₃ : 8*C < ε * Real.exp (σ*m) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ e0.le]
  have tail : 4*C*Real.exp (-σ*m) < ε/2 := by
    rw [neg_mul, Real.exp_neg,← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith only [h₃])
  obtain ⟨δ,δ0,cover⟩ := wilson_short_based_traces_control_field σ0 C0 e0 m tail
  refine ⟨m,δ,δ0,?_⟩
  intro n μ inst b R p c Λ H F T
  let g := fun w (q : Config SUtwo n × Config SUtwo n) =>
    SUtwo.price (travel q.1 b w)-SUtwo.price (travel q.2 b w)
  let K := 16*C^2/δ^2
  have K0 : 0 ≤ K := by unfold K; positivity
  have pwise (q : Config SUtwo n × Config SUtwo n) :
      (F q.1-F q.2)^2 ≤ ε^2+K*∑ w ∈ T, (g w q)^2 := by
    have hn : 0 ≤ ∑ w ∈ T, (g w q)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : ∀ w ∈ T, |g w q| ≤ δ
    · have he : |F q.1-F q.2| < ε := cover q.1 q.2 b R p H
        (fun w hc hl => h w ((mem_shortBasedWilsonWalks _ _ _).mpr ⟨hl,hc⟩))
      have he' : (F q.1-F q.2)^2 ≤ ε^2 := by
        rw [← sq_abs (F q.1-F q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) he.le 2
      exact he'.trans (le_add_of_nonneg_right (mul_nonneg K0 hn))
    · push Not at h
      obtain ⟨w,hw,hd⟩ := h
      have hz : |F q.1-F q.2| ≤ 4*C := by
        exact (abs_sub _ _).trans (by
          have h₁ := wilson_cover_norm_le_budget R p (expandAt b q.1) H
          have h₂ := wilson_cover_norm_le_budget R p (expandAt b q.2) H
          change F q.1 ≤ 2*C at h₁
          change F q.2 ≤ 2*C at h₂
          rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
          linarith only [h₁,h₂])
      have hz' : (F q.1-F q.2)^2 ≤ (4*C)^2 := by
        rw [← sq_abs (F q.1-F q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have hd' : δ^2 ≤ (g w q)^2 := by
        rw [← sq_abs (g w q)]
        exact pow_le_pow_left₀ δ0.le hd.le 2
      calc
        _ ≤ (4*C)^2 := hz'
        _ = K*δ^2 := by unfold K; field_simp; ring
        _ ≤ K*(g w q)^2 := mul_le_mul_of_nonneg_left hd' K0
        _ ≤ K*∑ j ∈ T, (g j q)^2 :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => sq_nonneg (g j q)) hw) K0
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  have gC (w) : Continuous (g w) :=
    (SUtwo.continuous_price.comp ((continuous_travel w b).comp continuous_fst)).sub
      (SUtwo.continuous_price.comp ((continuous_travel w b).comp continuous_snd))
  have fC : Continuous F := ((wilson_cover_row_continuous R p H).comp (by
    apply continuous_pi
    intro e
    exact continuous_apply (wrap n e.1+b,e.2))).norm
  have int (q : Config SUtwo n × Config SUtwo n → ℝ) (hq : Continuous q) : Integrable q μ :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lhs : Integrable (fun q => (F q.1 - F q.2)^2) μ :=
    int _ (((fC.comp continuous_fst).sub (fC.comp continuous_snd)).pow 2)
  have sumC : Continuous (fun q => ∑ w ∈ T, (g w q)^2) :=
    continuous_finsetSum T (fun w _ => (gC w).pow 2)
  have rhs : Integrable (fun q => ε^2+K*∑ w ∈ T, (g w q)^2) μ :=
    int _ (continuous_const.add (sumC.const_mul K))
  have h := integral_mono lhs rhs pwise
  change (∫ q, (F q.1 - F q.2)^2 ∂μ) ≤ ∫ q, ε^2+K*∑ w ∈ T, (g w q)^2 ∂μ at h
  have sumInt : (∫ q, ∑ w ∈ T, (g w q)^2 ∂μ) = ∑ w ∈ T, ∫ q, (g w q)^2 ∂μ :=
    integral_finsetSum (f := fun w q => (g w q)^2) T (fun w _ => int _ ((gC w).pow 2))
  rw [integral_add (f := fun _ => ε^2) (g := fun q => K*∑ w ∈ T, (g w q)^2)
    (integrable_const _) (int _ (sumC.const_mul K)),
    integral_const,integral_const_mul,sumInt,probReal_univ,smul_eq_mul,one_mul] at h
  exact h


open Classical in
/-- The disagreement of a based Wilson trace under a pair law.
An open path contributes zero, so the same word can be used at
every cutoff. -/
def basedTraceLoss {n : Side} (μ : Measure (Config SUtwo n × Config SUtwo n))
    (b : Site n) (w : Walk) : ℝ :=
  if stop b w = b then
    ∫ q, (SUtwo.price (travel q.1 b w)-SUtwo.price (travel q.2 b w))^2 ∂μ
  else 0

theorem based_trace_loss_nonneg {n : Side} (μ : Measure (Config SUtwo n × Config SUtwo n))
    (b : Site n) (w : Walk) : 0 ≤ basedTraceLoss μ b w := by
  unfold basedTraceLoss
  split
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact le_rfl

/-- Per-word silence forces the mean squared transported-field
distinction to vanish. The word set needed at each requested error
is finite before taking the limit, and independent of the cutoff. -/
theorem wilson_field_loss_tendsto_of_based_traces {J : Type*} (l : Filter J)
    (n : J → Side)
    (μ : ∀ j, Measure (Config SUtwo (n j) × Config SUtwo (n j)))
    [∀ j, IsProbabilityMeasure (μ j)] (b : ∀ j, Site (n j))
    {σ C : ℝ} (σ0 : 0 < σ) (C0 : 0 ≤ C)
    (R : J → PathData SUtwo) (p : J → PlaqAxes)
    (c : J → Clip) (Λ : J → ℝ) (H : ∀ j, (R j).Bounds (c j) σ C (Λ j))
    (silent : ∀ w : Walk, Tendsto (fun j => basedTraceLoss (μ j) (b j) w) l (𝓝 0)) :
    Tendsto (fun j => ∫ q,
      (‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.1)‖ -
        ‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.2)‖)^2 ∂μ j) l (𝓝 0) := by
  classical
  let V := fun j => ∫ q,
    (‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.1)‖ -
      ‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.2)‖)^2 ∂μ j
  change Tendsto V l (𝓝 0)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun j =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro a ha
  let ε := Real.sqrt a / 2
  have e0 : 0 < ε := div_pos (Real.sqrt_pos.mpr ha) (by norm_num)
  have e₂ : ε^2 = a/4 := by unfold ε; rw [div_pow,Real.sq_sqrt ha.le]; norm_num
  obtain ⟨m,δ,δ0,pay⟩ := wilson_field_loss_le_short_trace_losses σ0 C0 e0
  let W := (walks_of_bounded_length_finite (24*m+3)).toFinset
  let K := 16*C^2/δ^2
  have K0 : 0 ≤ K := by unfold K; positivity
  have size (j : J) :
      V j ≤ ε^2 + K*∑ w ∈ W, basedTraceLoss (μ j) (b j) w := by
    have row := pay (μ j) (b j) (R j) (p j) (H j)
    refine row.trans ?_
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ K0
    calc
      _ = ∑ w ∈ shortBasedWilsonWalks (b j) (24*m+3),
        basedTraceLoss (μ j) (b j) w := by
          apply Finset.sum_congr rfl
          intro w hw
          have h := (mem_shortBasedWilsonWalks _ _ _).mp hw
          simp [basedTraceLoss,h.2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun w hw => by simpa [W] using ((mem_shortBasedWilsonWalks _ _ _).mp hw).1)
        (fun w _ _ => based_trace_loss_nonneg _ _ _)
  have ht : Tendsto (fun j => K*∑ w ∈ W, basedTraceLoss (μ j) (b j) w) l (𝓝 0) := by
    have hs := tendsto_finsetSum W (fun w _ => silent w)
    have ht := tendsto_const_nhds.mul hs (a := K)
    simpa using ht
  filter_upwards [ht (gt_mem_nhds (show 0 < a/2 by positivity))] with j hj
  have hj' : K*∑ w ∈ W, basedTraceLoss (μ j) (b j) w < a/2 := hj
  linarith only [size j,e₂,hj',ha]


/-- A persisting mean squared field distinction leaves a single
based Wilson word with nonvanishing fluctuation along the cutoff
filter. The word is fixed before passing to that filter. -/
theorem wilson_surviving_field_has_based_trace {J : Type*} (l : Filter J)
    (n : J → Side)
    (μ : ∀ j, Measure (Config SUtwo (n j) × Config SUtwo (n j)))
    [∀ j, IsProbabilityMeasure (μ j)] (b : ∀ j, Site (n j))
    {σ C : ℝ} (σ0 : 0 < σ) (C0 : 0 ≤ C)
    (R : J → PathData SUtwo) (p : J → PlaqAxes)
    (c : J → Clip) (Λ : J → ℝ) (H : ∀ j, (R j).Bounds (c j) σ C (Λ j))
    (survive : ¬ Tendsto (fun j => ∫ q,
      (‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.1)‖ -
        ‖wilsonCoverRow (R j) (p j) (expandAt (b j) q.2)‖)^2 ∂μ j) l (𝓝 0)) :
    ∃ w : Walk, ∃ a > 0, ∃ᶠ j in l, a ≤ basedTraceLoss (μ j) (b j) w := by
  classical
  by_contra noWitness
  apply survive
  apply wilson_field_loss_tendsto_of_based_traces l n μ b σ0 C0 R p c Λ H
  intro w
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun j =>
    ha.trans_le (based_trace_loss_nonneg _ _ _), ?_⟩
  intro a ha
  exact (not_frequently.mp (fun h => noWitness ⟨w,a,ha,h⟩)).mono
    (fun _ hj => lt_of_not_ge hj)


end
end Foundations.Substitutions.WilsonTick

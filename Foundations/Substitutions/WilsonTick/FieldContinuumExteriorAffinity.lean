import Foundations.Substitutions.WilsonTick.FieldContinuumCompleteCut
import Foundations.Substitutions.WilsonTick.RadialExterior

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Real Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private def exteriorPairedWindowScores (β : ℝ) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (z : PairedHistory N a n) : ℍ[ℝ] × ℍ[ℝ] :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  (middleLinkTransportedStaple β (firstHistoryMiddleWindow j room z) l 1 1,
    middleLinkTransportedStaple β (firstHistoryMiddleWindow j room (swapPairedHistory z)) l 1 1)

private def exteriorFirstIncidentPrice (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (z : PairedHistory N a n) : ℝ :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  ∑ f ∈ Orient.through l, SUtwo.price (faceValue (firstHistoryMiddleWindow j room z) f)

private theorem continuous_swap_exterior_history :
    Continuous (swapPairedHistory (a := a) (n := n) (N := N)) :=
  (continuous_swap.comp continuous_fst).prodMk
    (continuous_pi fun j => continuous_swap.comp ((continuous_apply j).comp continuous_snd))

private theorem continuous_exterior_first_incident_price (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) : Continuous (exteriorFirstIncidentPrice j room e) := by
  unfold exteriorFirstIncidentPrice
  exact continuous_finsetSum _ fun f _ =>
    SUtwo.continuous_price.comp
      ((show Continuous (fun U : Config SUtwo n => faceValue U f) by unfold faceValue; fun_prop).comp
        (first_history_middle_window_continuous j room))

private theorem continuous_exterior_paired_window_scores (β : ℝ) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) : Continuous (exteriorPairedWindowScores β j room e) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have score : Continuous (fun z : PairedHistory N a n =>
      middleLinkTransportedStaple β (firstHistoryMiddleWindow j room z) l 1 1) := by
    unfold middleLinkTransportedStaple
    have b : Continuous (fun _ : PairedHistory N a n => (β:ℝ)) := continuous_const
    exact b.smul (continuous_const.mul
      ((continuous_star.comp (Orient.sq_cont l)).comp (first_history_middle_window_continuous j room))
        |>.mul continuous_const)
  exact score.prodMk (score.comp continuous_swap_exterior_history)

/-- Radial debit of the actual frozen exterior pivot in the native
two-replica history. -/
def nativeExteriorRadialDebit (β : ℝ) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (z : PairedHistory N a n) : ℝ :=
  let s := exteriorPairedWindowScores β j room e z
  wilsonExteriorRadialLoss ‖s.1‖ ‖s.2‖

/-- Coefficient for the radial part of a whole set of exterior draws. -/
def nativeExteriorRadialCoefficient (β : ℝ) : ℝ :=
  32*Radial.K+4*(Real.log 8+1+2*Real.log (1+6*β))

private theorem native_exterior_radial_coefficient_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ nativeExteriorRadialCoefficient β := by
  unfold nativeExteriorRadialCoefficient Radial.K
  have a := Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)
  have b := Real.log_nonneg (show (1:ℝ) ≤ 1+6*β by linarith)
  positivity

private theorem native_exterior_radial_debit_pointwise
    (hn : 3 ≤ n.val) {β : ℝ} (β2 : 2 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (z : PairedHistory N a n) :
    nativeExteriorRadialDebit β j room e z ≤
      nativeExteriorRadialCoefficient β*
        (exteriorFirstIncidentPrice j room e z+exteriorFirstIncidentPrice j room e (swapPairedHistory z)) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let D : ℝ := (Orient.through l).card
  have D1 : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ (Orient.through l).card from (Orient.through_nonempty l).card_pos)
  have D6 : D ≤ 6 := by
    unfold D
    exact_mod_cast Orient.wilson_through_card_six l
  have β0 : 0 ≤ β := by linarith
  let c (x : PairedHistory N a n) :=
    ‖middleLinkTransportedStaple β (firstHistoryMiddleWindow j room x) l 1 1‖
  have shape (x : PairedHistory N a n) : c x = β*‖Orient.sq (firstHistoryMiddleWindow j room x) l‖ := by
    unfold c middleLinkTransportedStaple
    simp only [Orient.lift_one,one_mul,star_one,mul_one,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg β0,norm_star]
  have capped (x : PairedHistory N a n) : c x ≤ β*D := by
    rw [shape]
    exact mul_le_mul_of_nonneg_left (Orient.sq_norm_le _ _) β0
  have deficit (x : PairedHistory N a n) : β*D-c x ≤ β*(exteriorFirstIncidentPrice j room e x) := by
    have eq := Orient.local_le (by omega : 2 ≤ n.val) (firstHistoryMiddleWindow j room x) l
    rw [Orient.D_through (by omega : 2 ≤ n.val)] at eq
    rw [shape,← mul_sub]
    exact mul_le_mul_of_nonneg_left eq β0
  have prices (x : PairedHistory N a n) : 0 ≤ exteriorFirstIncidentPrice j room e x :=
    Finset.sum_nonneg fun _ _ => (SUtwo.price_range _).1
  exact radial_loss_le_native_price β _ _ _ _ _ β2 D1 D6
    (norm_nonneg _) (norm_nonneg _) (capped z) (capped (swapPairedHistory z))
    (prices z) (prices (swapPairedHistory z)) (deficit z) (deficit (swapPairedHistory z))

private theorem native_exterior_radial_bm (β : ℝ) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) : BM (nativeExteriorRadialDebit β j room e) := by
  have c : Continuous (exteriorPairedWindowScores β j room e) :=
    continuous_exterior_paired_window_scores β j room e
  have r := continuous_exterior_radial_partition.comp c.fst.norm
  have s := continuous_exterior_radial_partition.comp c.snd.norm
  have m := continuous_exterior_radial_partition.comp ((c.fst.norm.add c.snd.norm).div_const 2)
  have first := (r.mul s).sqrt
  let f (z : PairedHistory N a n) :=
    Real.sqrt (Radial.A ‖(exteriorPairedWindowScores β j room e z).1‖ *
      Radial.A ‖(exteriorPairedWindowScores β j room e z).2‖)
  have f0 (z : PairedHistory N a n) : 0 < f z :=
    Real.sqrt_pos.2 (mul_pos (exterior_radial_partition_pos _) (exterior_radial_partition_pos _))
  have m0 (z : PairedHistory N a n) :
      0 < Radial.A ((‖(exteriorPairedWindowScores β j room e z).1‖+
        ‖(exteriorPairedWindowScores β j room e z).2‖)/2) := exterior_radial_partition_pos _
  have loss : Continuous (nativeExteriorRadialDebit β j room e) := by
    have div := first.div m (fun z => (m0 z).ne')
    exact div.log (fun z => (div_pos (f0 z) (m0 z)).ne')
  obtain ⟨C,cap⟩ := (isCompact_univ.image loss.abs).bddAbove
  exact ⟨loss.measurable,C,fun z => cap ⟨z,Set.mem_univ _,rfl⟩⟩

/-- Under the actual survivor, the radial part of one native exterior
log-affinity debit is at most O(log β / β). Only the two stationary
thermal first moments are used, with no independence premise on W. -/
theorem native_exterior_radial_survivor_mean
    (hn : 3 ≤ n.val) {β : ℝ} (β2 : 2 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (W : PairedHistory N a n → ℝ)
    (WB : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1) :
    (∫ z,W z*nativeExteriorRadialDebit β j room e z ∂wilsonStationaryPairPathLaw β N) ≤
      (48*wilsonVacuumLocalThermalConstant a)*nativeExteriorRadialCoefficient β/β := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := by linarith
  have βp : 0 < β := by linarith
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let P := exteriorFirstIncidentPrice j room e
  let Q := fun z => P (swapPairedHistory z)
  let C := nativeExteriorRadialCoefficient β
  have PB : BM P := by
    have c : Continuous P := continuous_exterior_first_incident_price j room e
    obtain ⟨K,hK⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable,K,fun z => hK ⟨z,Set.mem_univ _,rfl⟩⟩
  have QB : BM Q := Replica.bm_comp PB continuous_swap_exterior_history.measurable
  have C0 : 0 ≤ C := native_exterior_radial_coefficient_nonneg β0
  have p0 (z) : 0 ≤ P z := Finset.sum_nonneg fun _ _ => (SUtwo.price_range _).1
  have q0 (z) : 0 ≤ Q z := p0 (swapPairedHistory z)
  have point (z) : W z*nativeExteriorRadialDebit β j room e z ≤ C*(P z+Q z) := by
    have h := mul_le_mul_of_nonneg_left (native_exterior_radial_debit_pointwise hn β2 j room e z)
      (w0 z)
    exact h.trans (mul_le_of_le_one_left (mul_nonneg C0 (add_nonneg (p0 z) (q0 z))) (w1 z))
  have ap : β*(∫ z,P z ∂μ) ≤ 24*wilsonVacuumLocalThermalConstant a :=
    wilson_middle_window_incident_thermal_mean hn (by linarith) j room e
  have aq : (∫ z,Q z ∂μ) = ∫ z,P z ∂μ := wilson_stationary_pair_swap_mean β0 PB
  have ib : Integrable (fun z => C*(P z+Q z)) μ :=
    ((PB.int (μ := μ)).add QB.int).const_mul C
  have upper := integral_mono ((WB.mul (native_exterior_radial_bm β j room e)).int (μ := μ)) ib point
  rw [integral_const_mul,integral_add (f := P) (g := Q) PB.int QB.int,aq] at upper
  refine upper.trans ?_
  have h := mul_le_mul_of_nonneg_left ap (show 0 ≤ 2*C by positivity)
  apply (le_div_iff₀ βp).mpr
  change (C*((∫ z,P z ∂μ)+(∫ z,P z ∂μ)))*β ≤ (48*wilsonVacuumLocalThermalConstant a)*C
  nlinarith only [h]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Real Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

def nativeExteriorAngularDebit (β : ℝ) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (z : PairedHistory N a n) : ℝ :=
  let s := exteriorPairedWindowScores β j room e z
  (‖s.1‖+‖s.2‖)/2 - ‖(1/2:ℝ) • (s.1+s.2)‖

/-- The exact normalized affinity of the two active Wilson
conditionals in their original based frames. -/
def nativeExteriorLogAffinity (β : ℝ) (j : Fin N)
    (e : Tile a n) (z : PairedHistory N a n) : ℝ :=
  -Real.log (∫ u, Real.sqrt
    (middleLinkFrameDensity β z.1.1 (fun i => (z.2 i).1) j e 1 1 u*
      middleLinkFrameDensity β z.1.2 (fun i => (z.2 i).2) j e 1 1 u) ∂SUtwo.probHaar)

private theorem native_exterior_log_affinity_exact
    (hn : 3 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (z : PairedHistory N a n) :
    let s := exteriorPairedWindowScores β j room e z
    nativeExteriorLogAffinity β j e z =
      nativeExteriorAngularDebit β j room e z +
        Real.log (Real.sqrt (Radial.A ‖s.1‖*Radial.A ‖s.2‖) /
          Radial.A ‖(1/2:ℝ) • (s.1+s.2)‖) := by
  intro s
  have eq := (wilson_middle_link_log_affinity_split hn β0 z.1.1 z.1.2
    (fun i => (z.2 i).1) (fun i => (z.2 i).2) j room e 1 1 1 1).2
  have left (i : Fin (N+1)) :
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i).1) =
        Fin.cons (α := fun _ => Leaf SUtwo a n) z.1.1 (fun x => (z.2 x).1) i := by
    induction i using Fin.cases <;> rfl
  have right (i : Fin (N+1)) :
      ((Fin.cons (α := fun _ => WilsonSlicePair a n) (swapPairedHistory z).1
        (swapPairedHistory z).2 i).1) =
        Fin.cons (α := fun _ => Leaf SUtwo a n) z.1.2 (fun x => (z.2 x).2) i := by
    induction i using Fin.cases <;> rfl
  unfold nativeExteriorLogAffinity nativeExteriorAngularDebit s exteriorPairedWindowScores
  simp only [firstHistoryMiddleWindow,left,right,swapPairedHistory,Prod.swap] at *
  exact eq

/-- The thermal radial loss can be charged at the mean of the
two concentrations. All of the actual angle remains in the bill. -/
theorem native_exterior_log_affinity_le_angle_add_radial
    (hn : 3 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (z : PairedHistory N a n) :
    nativeExteriorLogAffinity β j e z ≤
      nativeExteriorAngularDebit β j room e z+nativeExteriorRadialDebit β j room e z := by
  rw [native_exterior_log_affinity_exact hn β0 j room e z]
  unfold nativeExteriorRadialDebit
  apply add_le_add_right
  unfold wilsonExteriorRadialLoss
  let s := (exteriorPairedWindowScores β j room e z).1
  let t := (exteriorPairedWindowScores β j room e z).2
  have le : ‖(1/2:ℝ) • (s+t)‖ ≤ (‖s‖+‖t‖)/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [norm_add_le s t]
  have p : 0 ≤ Real.sqrt (Radial.A ‖s‖*Radial.A ‖t‖) := Real.sqrt_nonneg _
  exact Real.log_le_log
    (div_pos (Real.sqrt_pos.2 (mul_pos (exterior_radial_partition_pos _) (exterior_radial_partition_pos _)))
      (exterior_radial_partition_pos _))
    (div_le_div_of_nonneg_left p (exterior_radial_partition_pos _) (exterior_radial_partition_antitone le))

private theorem native_exterior_continuous_angle (β : ℝ) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) : Continuous (nativeExteriorAngularDebit β j room e) := by
  have d := continuous_exterior_paired_window_scores β j room e
  have h : Continuous (fun _ : PairedHistory N a n => (1/2:ℝ)) := continuous_const
  exact ((d.fst.norm.add d.snd.norm).div_const 2).sub ((h.smul (d.fst.add d.snd)).norm)

private theorem native_exterior_continuous_log_affinity
    (hn : 3 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) : Continuous (nativeExteriorLogAffinity β j e) := by
  have pair := continuous_exterior_paired_window_scores β j room e
  have cs : Continuous (fun _ : PairedHistory N a n => (1/2:ℝ)) := continuous_const
  have p := continuous_exterior_radial_partition.comp pair.fst.norm
  have t := continuous_exterior_radial_partition.comp pair.snd.norm
  have d := continuous_exterior_radial_partition.comp (cs.smul (pair.fst.add pair.snd)).norm
  have ratios := (p.mul t).sqrt.div d (fun _ => (exterior_radial_partition_pos _).ne')
  have eq (z : PairedHistory N a n) := native_exterior_log_affinity_exact hn β0 j room e z
  rw [funext eq]
  exact (native_exterior_continuous_angle β j room e).add (ratios.log (fun z =>
    (div_pos (Real.sqrt_pos.2 (mul_pos (exterior_radial_partition_pos _) (exterior_radial_partition_pos _)))
      (exterior_radial_partition_pos _)).ne'))

private theorem bm_of_continuous_exterior_history {f : PairedHistory N a n → ℝ}
    (h : Continuous f) : BM f := by
  obtain ⟨C,b⟩ := (isCompact_univ.image h.abs).bddAbove
  exact ⟨h.measurable,C,fun z => b ⟨z,Set.mem_univ _,rfl⟩⟩

/-- Sum the split on every member of a chosen exterior roster. Each
survivor may depend on the entire original fine field. The radial
contribution is paid by the native thermal laws of the two sheets. -/
theorem native_exterior_log_affinity_survivor_budget {ι : Type*}
    (I : Finset ι) (hn : 3 ≤ n.val) {β : ℝ} (β2 : 2 ≤ β)
    (j : ι → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ι → Tile a n)
    (W : ι → PairedHistory N a n → ℝ) (WB : ∀ k ∈ I, BM (W k))
    (w0 : ∀ k z, 0 ≤ W k z) (w1 : ∀ k z, W k z ≤ 1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∑ k ∈ I,∫ z,W k z*nativeExteriorLogAffinity β (j k) (e k) z ∂μ) ≤
      (∑ k ∈ I,∫ z,W k z*nativeExteriorAngularDebit β (j k) (room k) (e k) z ∂μ) +
        (I.card:ℝ)*((48*wilsonVacuumLocalThermalConstant a)*nativeExteriorRadialCoefficient β/β) := by
  intro μ
  have β0 : 0 ≤ β := by linarith
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let C := (48*wilsonVacuumLocalThermalConstant a)*nativeExteriorRadialCoefficient β/β
  have step (k : ι) (hk : k ∈ I) :
      (∫ z,W k z*nativeExteriorLogAffinity β (j k) (e k) z ∂μ) ≤
        (∫ z,W k z*nativeExteriorAngularDebit β (j k) (room k) (e k) z ∂μ)+C := by
    have aB := bm_of_continuous_exterior_history (native_exterior_continuous_angle β (j k) (room k) (e k))
    have rB := native_exterior_radial_bm β (j k) (room k) (e k)
    have lB := bm_of_continuous_exterior_history
      (native_exterior_continuous_log_affinity hn β0 (j k) (room k) (e k))
    have bound := integral_mono (μ := μ) ((WB k hk).mul lB).int
      ((((WB k hk).mul aB).int).add (((WB k hk).mul rB).int))
      (fun z => (mul_le_mul_of_nonneg_left
        (native_exterior_log_affinity_le_angle_add_radial hn β0 (j k) (room k) (e k) z)
        (w0 k z)).trans_eq (mul_add _ _ _))
    change _ ≤ ∫ z,W k z*nativeExteriorAngularDebit β (j k) (room k) (e k) z +
      W k z*nativeExteriorRadialDebit β (j k) (room k) (e k) z ∂μ at bound
    rw [integral_add (((WB k hk).mul aB).int) (((WB k hk).mul rB).int)] at bound
    exact bound.trans (add_le_add le_rfl (native_exterior_radial_survivor_mean hn β2
      (j k) (room k) (e k) (W k) (WB k hk) (w0 k) (w1 k)))
  have sum := Finset.sum_le_sum step
  simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,C] using sum

end
end Foundations.Substitutions.WilsonTick

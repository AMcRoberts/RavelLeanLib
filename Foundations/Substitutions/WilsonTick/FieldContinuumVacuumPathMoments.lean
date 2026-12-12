import Foundations.Substitutions.WilsonTick.VacuumThermalPressure
import Foundations.Substitutions.WilsonTick.FieldContinuumCollarRecurrence
import Foundations.Substitutions.WilsonTick.FieldContinuumContourOdds

/-! Local thermal moments at actual cuts of the two independent
vacuum-normalized Wilson histories. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators
noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X}
  [IsProbabilityMeasure μ] {k : X → X → ℝ} {l δ : ℝ} {h : X → ℝ}

omit [Nonempty X] in
private theorem collar_pair_vacuum_sq_integral :
    (∫ p, (collarPairGround h p)^2 ∂μ.prod μ) = (∫ x, h x^2 ∂μ)^2 := by
  change (∫ p : X × X, (h p.1 * h p.2)^2 ∂μ.prod μ) = _
  have e (p : X × X) : (h p.1 * h p.2)^2 = (h p.1)^2 * (h p.2)^2 := mul_pow _ _ _
  simp_rw [e]
  rw [pow_two]
  exact integral_prod_mul (μ := μ) (ν := μ) (fun x => h x^2) (fun x => h x^2)

/-- The two native sheets have independent vacuum parents. -/
theorem collar_pair_vacuum_law (G : Ground μ k l h) :
    wilsonVacuumLaw (μ.prod μ) (collarPairGround h) =
      (wilsonVacuumLaw μ h).prod (wilsonVacuumLaw μ h) := by
  unfold wilsonVacuumLaw
  have p : Measurable (fun x => ENNReal.ofReal (h x^2 / ∫ z, h z^2 ∂μ)) :=
    (G.sq_bm.1.div_const _).ennreal_ofReal
  rw [prod_withDensity p p]
  congr 1
  funext q
  rw [collar_pair_vacuum_sq_integral (h := h),← ENNReal.ofReal_mul
    (div_nonneg (sq_nonneg _) G.sq_int_pos.le)]
  congr 1
  unfold collarPairGround
  rw [mul_pow,div_mul_div_comm,pow_two (∫ z, h z^2 ∂μ)]

omit [Nonempty X] in
private theorem collar_pair_two_slice_density (p q : X × X) :
    groundTwoSliceDensity (μ.prod μ) (collarPairKernel k) (l*l) (collarPairGround h) (p,q) =
      groundTwoSliceDensity μ k l h (p.1,q.1) * groundTwoSliceDensity μ k l h (p.2,q.2) := by
  unfold groundTwoSliceDensity collarPairKernel
  rw [collar_pair_vacuum_sq_integral (h := h)]
  unfold collarPairGround
  rw [div_mul_div_comm]
  congr 1 <;> ring

/-- The two physical collar draws have the product of the original
vacuum laws. This uses the actual ground normalization of each. -/
theorem collar_pair_two_slice_product_mean (G : Ground μ k l h) (hk : Bounds k δ)
    {F H : X × X → ℝ} (Fb : BM F) (Hb : BM H) :
    let D := groundTwoSliceDensity (μ.prod μ) (collarPairKernel k) (l*l) (collarPairGround h)
    let d := groundTwoSliceDensity μ k l h
    (∫ w : (X × X) × (X × X), D w * F (w.1.1,w.2.1)*H (w.1.2,w.2.2) ∂(μ.prod μ).prod (μ.prod μ)) =
      (∫ w, d w * F w ∂μ.prod μ)*(∫ w, d w*H w ∂μ.prod μ) := by
  intro D d
  have kb : BM (Function.uncurry k) := by
    refine ⟨hk.meas.measurable,1,fun p => ?_⟩
    exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hk.pos.trans_le (hk.low _ _)).le,hk.high _ _⟩
  have db : BM d := G.two_slice_density_bm kb
  have Db : BM D :=
    (collar_pair_ground G).two_slice_density_bm
      ((Replica.bm_comp kb (measurable_fst.fst.prodMk measurable_snd.fst)).mul
        (Replica.bm_comp kb (measurable_fst.snd.prodMk measurable_snd.snd)))
  have b : BM (fun w : (X × X) × (X × X) => D w * F (w.1.1,w.2.1)*H (w.1.2,w.2.2)) :=
    (Db.mul (Replica.bm_comp Fb (measurable_fst.fst.prodMk measurable_snd.fst))).mul
      (Replica.bm_comp Hb (measurable_fst.snd.prodMk measurable_snd.snd))
  rw [integral_prod _ b.int]
  let I := fun x => ∫ y, d (x,y)*F (x,y) ∂μ
  let J := fun x => ∫ y, d (x,y)*H (x,y) ∂μ
  have step (w : X × X) : (∫ q : X × X, D (w,q)*F (w.1,q.1)*H (w.2,q.2) ∂μ.prod μ) = I w.1*J w.2 := by
    have h (q : X × X) : D (w,q)*F (w.1,q.1)*H (w.2,q.2) = (d (w.1,q.1)*F (w.1,q.1))*(d (w.2,q.2)*H (w.2,q.2)) := by
      change groundTwoSliceDensity (μ.prod μ) (collarPairKernel k) (l*l) (collarPairGround h)
        (w,q)*F (w.1,q.1)*H (w.2,q.2) = _
      rw [collar_pair_two_slice_density]
      ring
    simp_rw [h]
    exact integral_prod_mul (fun q => d (w.1,q)*F (w.1,q)) (fun q => d (w.2,q)*H (w.2,q))
  simp_rw [step]
  rw [integral_prod_mul I J,← integral_prod _ (db.mul Fb).int,← integral_prod _ (db.mul Hb).int]

/-- Reading only one sheet at a stationary two-sheet collar gives
the original one-sheet law, with no comparison constants. -/
theorem collar_pair_two_slice_first_mean (G : Ground μ k l h) (hk : Bounds k δ)
    {F : X × X → ℝ} (Fb : BM F) :
    let D := groundTwoSliceDensity (μ.prod μ) (collarPairKernel k) (l*l) (collarPairGround h)
    let d := groundTwoSliceDensity μ k l h
    (∫ w : (X × X) × (X × X), D w * F (w.1.1,w.2.1) ∂(μ.prod μ).prod (μ.prod μ)) =
      ∫ w, d w * F w ∂μ.prod μ := by
  intro D d
  have h := collar_pair_two_slice_product_mean G hk Fb (BM.const (1:ℝ))
  dsimp only at h
  have one : (∫ w, d w*1 ∂μ.prod μ) = 1 := by
    simp only [mul_one]
    exact G.two_slice_density_one ⟨hk.meas.measurable,1,fun p =>
      abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hk.pos.trans_le (hk.low _ _)).le,hk.high _ _⟩⟩
  have H : (∫ w : (X × X) × (X × X), D w * F (w.1.1,w.2.1)*1 ∂(μ.prod μ).prod (μ.prod μ)) =
      (∫ w, d w * F w ∂μ.prod μ)*(∫ w, d w*1 ∂μ.prod μ) := h
  rw [one] at H
  simpa only [mul_one] using H

/-- The thermal test of either one sheet can be evaluated at every
native two-sheet collar. The clock and the amount of future
padding do not enter its stationary marginal. -/
theorem wilson_stationary_pair_collar_first_mean {β : ℝ} (hβ : 0 ≤ β)
    {n : Side} {a : Axis} (N M : ℕ)
    (F : Leaf SUtwo a n × Leaf SUtwo a n → ℝ) (Fb : BM F) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    let K := fun X Y => Slice.weight a β X Y 1
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) (top ν (heatR a β))
    (∫ p : WilsonSlicePair a n, ∫ q : Fin (N+1+M) → WilsonSlicePair a n,
      wilsonHistoryDensity (wilsonDirectPairRow β) p q *
        F ((wilsonHistoryFinalPair p (q ∘ pref)).1.1,(wilsonHistoryFinalPair p (q ∘ pref)).2.1)
        ∂Measure.pi (fun _ => ν.prod ν) ∂ρ.prod ρ) =
      ∫ w, d w*F w ∂ν.prod ν := by
  intro ν ρ pref K d
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let hk := temporal_kernel_bounds (a := a) (n := n) hβ
  let D := collar_pair_ground G
  let mark := fun w : (WilsonSlicePair a n) × (WilsonSlicePair a n) => F (w.1.1,w.2.1)
  have mb : BM mark := Replica.bm_comp Fb (measurable_fst.fst.prodMk measurable_snd.fst)
  have symm (x y : WilsonSlicePair a n) : collarPairKernel K x y = collarPairKernel K y x := by
    have s (x y : Leaf SUtwo a n) : K x y = K y x := by
      simpa only [inv_one] using (Slice.weight_reflect a β x y 1).symm
    unfold collarPairKernel
    rw [s x.1 y.1,s x.2 y.2]
  have row : rowDensity (ν.prod ν) (collarPairKernel K) (collarPairGround (top ν (heatR a β))) =
      wilsonDirectPairRow β := by
    funext p q
    rw [collar_pair_row G]
    unfold wilsonDirectPairRow
    rw [temporal_row_ground_density,temporal_row_ground_density]
  have station := D.vacuum_history_collar_mean (collar_pair_bounds hk) symm mb N M
  dsimp only at station
  rw [row,collar_pair_vacuum_law G] at station
  exact station.trans (collar_pair_two_slice_first_mean G hk Fb)


variable {a : Axis} {n : Side}

/-- The actual two-sheet stationary path law. The parent draw still
uses the vacuum law and each continuation keeps its physical row. -/
def wilsonStationaryPairPathLaw (β : ℝ) (N : ℕ) :
    Measure (WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  ((ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)).withDensity (fun w =>
    ENNReal.ofReal (wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2))

theorem wilson_stationary_pair_path_integral {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    {F : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) → ℝ} (Fb : BM F) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    (∫ w, F w ∂wilsonStationaryPairPathLaw β N) =
      ∫ p, ∫ q, wilsonHistoryDensity (wilsonDirectPairRow β) p q*F (p,q)
        ∂Measure.pi (fun _ : Fin N => ν.prod ν) ∂ρ.prod ρ := by
  intro ν ρ
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let _ : IsProbabilityMeasure ρ := G.wilson_vacuum_probability
  let d := fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
    wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (w) : 0 ≤ d w := direct_path_nonneg hβ w.1 w.2
  change (∫ w, F w ∂((ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)).withDensity
      (fun w => ENNReal.ofReal (d w))) = _
  rw [integral_withDensity_eq_integral_toReal_smul db.1.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (d0 _),smul_eq_mul]
  exact integral_prod _ ((db.mul Fb).int (μ := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)))

theorem wilson_stationary_pair_path_probability {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    IsProbabilityMeasure (wilsonStationaryPairPathLaw (a := a) (n := n) β N) := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (temporal_kernel_ground hβ).wilson_vacuum_probability
  let d := fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
    wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  constructor
  change (((ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)).withDensity
    (fun w => ENNReal.ofReal (d w))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (db.int (μ := (ρ.prod ρ).prod _))
      (Eventually.of_forall fun w => direct_path_nonneg hβ w.1 w.2),
    integral_prod _ (db.int (μ := (ρ.prod ρ).prod _))]
  simp_rw [show ∀ p : WilsonSlicePair a n, (∫ q, d (p,q) ∂Measure.pi (fun _ : Fin N => ν.prod ν)) = 1
    from wilson_direct_history_mass hβ N]
  simp

/-- Exact transfer of a one-sheet local thermal observable from
the vacuum collar to any selected time of the full paired path. -/
theorem wilson_stationary_pair_path_collar_first_mean {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ)
    {F : Leaf SUtwo a n × Leaf SUtwo a n → ℝ} (Fb : BM F) :
    let ν := trans n SUtwo a
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    let K := fun X Y => Slice.weight a β X Y 1
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) (top ν (heatR a β))
    (∫ w : WilsonSlicePair a n × (Fin (N+1+M) → WilsonSlicePair a n),
      F ((wilsonHistoryFinalPair w.1 (w.2 ∘ pref)).1.1,(wilsonHistoryFinalPair w.1 (w.2 ∘ pref)).2.1)
      ∂wilsonStationaryPairPathLaw β (N+1+M)) =
      ∫ w, d w*F w ∂ν.prod ν := by
  intro ν pref K d
  let H := WilsonSlicePair a n × (Fin (N+1+M) → WilsonSlicePair a n)
  let collar := fun w : H => wilsonHistoryFinalPair w.1 (w.2 ∘ pref)
  have node (i : Fin (N+2)) : Measurable (fun w : H =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 (w.2 ∘ pref) i) := by
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply (pref j)).comp measurable_snd
  have cm : Measurable collar :=
    (node (Fin.last N).castSucc).prodMk (node (Fin.last (N+1)))
  have e := wilson_stationary_pair_path_integral hβ
    (Replica.bm_comp Fb (cm.fst.fst.prodMk cm.snd.fst))
  exact e.trans (wilson_stationary_pair_collar_first_mean hβ N M F Fb)


/-- The two genuine slice reads adjacent to any native temporal
link have the original stationary two-slice marginal. -/
theorem wilson_stationary_pair_path_adjacent_first_mean
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (j : Fin N)
    {F : Leaf SUtwo a n × Leaf SUtwo a n → ℝ} (Fb : BM F) :
    let ν := trans n SUtwo a
    let K := fun X Y => Slice.weight a β X Y 1
    let d := groundTwoSliceDensity ν K (lam ν (heatR a β)) (top ν (heatR a β))
    (∫ w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n),
      let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
      F ((node j.castSucc).1,(node j.succ).1) ∂wilsonStationaryPairPathLaw β N) =
      ∫ w,d w*F w ∂ν.prod ν := by
  have split : j.val+1+(N-(j.val+1)) = N := by omega
  have m := wilson_stationary_pair_path_collar_first_mean hβ j.val (N-(j.val+1)) Fb
  generalize hk : j.val = k at split m
  generalize hr : N-(k+1) = r at split m
  subst N
  have ej : j = (⟨k,by omega⟩ : Fin (k+1+r)) := Fin.ext hk
  rw [ej]
  cases k <;> exact m

/-- Thermal charge on the given spacetime stencil, in the same
normalization used for the two stationary pressure estimates. -/
def vacuumCollarPlaquetteCost (β : ℝ) (edges : Finset (Tile a n))
    (faces : Finset (SmallFace a n)) (p : Leaf SUtwo a n × Leaf SUtwo a n) : ℝ :=
  (β/2)*(∑ e ∈ edges, SUtwo.price (connect a p.1 p.2 1 e)) +
  (β/4)*(∑ f ∈ faces, SUtwo.price (smallLoop a p.1 f))

def vacuumLocalThermalBound (a : Axis) (β : ℝ) : ℝ :=
  16*((Fintype.card (Pair a) : ℝ)+(Fintype.card (Flat a) : ℝ)) -
    (Fintype.card (Flat a) : ℝ)*Real.log (β⁻¹*Real.sqrt (β⁻¹)/(8*Real.pi))

private theorem vacuum_collar_plaquette_cost_bm (β : ℝ) (edges : Finset (Tile a n))
    (faces : Finset (SmallFace a n)) : BM (vacuumCollarPlaquetteCost β edges faces) := by
  have c : Continuous (vacuumCollarPlaquetteCost β edges faces) := by
    unfold vacuumCollarPlaquetteCost connect
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_univ.image c.abs).bddAbove
  exact ⟨c.measurable,B,fun p => hB ⟨p,Set.mem_univ _,rfl⟩⟩

/-- The vacuum thermal bounds charge the actual local stencil at
an arbitrary location of the physical path. The number of later
rows does not enter this estimate. -/
private theorem wilson_stationary_path_local_thermal_mean_from_each {β C : ℝ}
    (zero : 0 ≤ β)
    (temporal : let ν := trans n SUtwo a
      let d := groundTwoSliceDensity ν (fun X Y => Slice.weight a β X Y 1)
        (lam ν (heatR a β)) (top ν (heatR a β))
      ∀ e : Tile a n, β/2*(∫ p, d p*SUtwo.price (connect a p.1 p.2 1 e) ∂ν.prod ν) ≤ C)
    (spatial : let ν := trans n SUtwo a
      let d := groundTwoSliceDensity ν (fun X Y => Slice.weight a β X Y 1)
        (lam ν (heatR a β)) (top ν (heatR a β))
      ∀ f : SmallFace a n, β/4*(∫ p, d p*SUtwo.price (smallLoop a p.1 f) ∂ν.prod ν) ≤ C) (N M : ℕ) (edges : Finset (Tile a n)) (faces : Finset (SmallFace a n)) :
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    let F := fun (w : WilsonSlicePair a n × (Fin (N+1+M) → WilsonSlicePair a n)) =>
      let z := wilsonHistoryFinalPair w.1 (w.2 ∘ pref)
      vacuumCollarPlaquetteCost β edges faces (z.1.1,z.2.1)
    (∫ w, F w ∂wilsonStationaryPairPathLaw β (N+1+M)) ≤
      ((edges.card : ℝ)+(faces.card : ℝ))*C := by
  intro pref F
  let ν := trans n SUtwo a
  let P := Leaf SUtwo a n × Leaf SUtwo a n
  let d := groundTwoSliceDensity ν (fun X Y => Slice.weight a β X Y 1)
    (lam ν (heatR a β)) (top ν (heatR a β))
  have kb : BM (Function.uncurry (fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1)) := by
    have h := temporal_kernel_bounds (a := a) (n := n) zero
    refine ⟨h.meas.measurable,1,fun p => ?_⟩
    exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (h.pos.trans_le (h.low _ _)).le,h.high _ _⟩
  have db : BM d := (temporal_kernel_ground (a := a) (n := n) zero).two_slice_density_bm kb
  have T (e : Tile a n) : BM (fun p : P => SUtwo.price (connect a p.1 p.2 1 e)) := by
    have c : Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n =>
        SUtwo.price (connect a p.1 p.2 1 e)) := by unfold connect; fun_prop
    exact ⟨c.measurable,2,fun p => by
      rw [abs_of_nonneg (SUtwo.price_range _).1]
      exact (SUtwo.price_range _).2⟩
  have S (f : SmallFace a n) : BM (fun p : P => SUtwo.price (smallLoop a p.1 f)) :=
    ⟨(SUtwo.continuous_price.comp ((small_con a f).comp continuous_fst)).measurable,2,fun p => by
      rw [abs_of_nonneg (SUtwo.price_range _).1]
      exact (SUtwo.price_range _).2⟩
  have eq := wilson_stationary_pair_path_collar_first_mean zero N M
    (vacuum_collar_plaquette_cost_bm β edges faces)
  change (∫ w, F w ∂wilsonStationaryPairPathLaw β (N+1+M)) =
    ∫ p, d p*vacuumCollarPlaquetteCost β edges faces p ∂ν.prod ν at eq
  rw [eq]
  let K := C
  let E := fun p : P => (β/2)*∑ e ∈ edges, d p*SUtwo.price (connect a p.1 p.2 1 e)
  let S₀ := fun p : P => (β/4)*∑ f ∈ faces, d p*SUtwo.price (smallLoop a p.1 f)
  have ex (p : P) : d p*vacuumCollarPlaquetteCost β edges faces p = E p+S₀ p := by
    unfold E S₀ vacuumCollarPlaquetteCost
    simp_rw [← Finset.mul_sum]
    ring
  have ei : Integrable E (ν.prod ν) :=
    (integrable_finsetSum _ (fun e _ => ((db.mul (T e)).int (μ := ν.prod ν)))).const_mul _
  have si : Integrable S₀ (ν.prod ν) :=
    (integrable_finsetSum _ (fun f _ => ((db.mul (S f)).int (μ := ν.prod ν)))).const_mul _
  simp_rw [ex]
  rw [integral_add ei si]
  unfold E S₀
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum edges (fun e _ => ((db.mul (T e)).int (μ := ν.prod ν))),
    integral_finsetSum faces (fun f _ => ((db.mul (S f)).int (μ := ν.prod ν))),
    Finset.mul_sum,Finset.mul_sum]
  have e : (∑ e ∈ edges, (β/2)*∫ p, d p*SUtwo.price (connect a p.1 p.2 1 e) ∂ν.prod ν) ≤
      ∑ _e ∈ edges, K :=
    Finset.sum_le_sum fun e _ => temporal e
  have s : (∑ f ∈ faces, (β/4)*∫ p, d p*SUtwo.price (smallLoop a p.1 f) ∂ν.prod ν) ≤
      ∑ _f ∈ faces, K :=
    Finset.sum_le_sum fun f _ => spatial f
  refine (add_le_add e s).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (edges.card:ℝ)*K+(faces.card:ℝ)*K = ((edges.card:ℝ)+(faces.card:ℝ))*K
  ring

theorem wilson_stationary_path_local_thermal_mean (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (N M : ℕ) (edges : Finset (Tile a n)) (faces : Finset (SmallFace a n)) :
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    let F := fun (w : WilsonSlicePair a n × (Fin (N+1+M) → WilsonSlicePair a n)) =>
      let z := wilsonHistoryFinalPair w.1 (w.2 ∘ pref)
      vacuumCollarPlaquetteCost β edges faces (z.1.1,z.2.1)
    (∫ w, F w ∂wilsonStationaryPairPathLaw β (N+1+M)) ≤
      ((edges.card : ℝ)+(faces.card : ℝ))*vacuumLocalThermalBound a β := by
  exact wilson_stationary_path_local_thermal_mean_from_each (zero_le_one.trans hβ)
    (wilson_vacuum_temporal_link_thermal_mean hn hβ) (wilson_vacuum_spatial_face_thermal_mean hn hβ)
    N M edges faces

/-- Uniform local plaquette prices on the stationary history. The same
constant applies at every cutoff and at any selected time. -/
theorem wilson_stationary_path_local_uniform_thermal_mean (hn : 2 ≤ n.val) {β : ℝ}
    (hβ : 1 ≤ β) (N M : ℕ) (edges : Finset (Tile a n)) (faces : Finset (SmallFace a n)) :
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    let F := fun (w : WilsonSlicePair a n × (Fin (N+1+M) → WilsonSlicePair a n)) =>
      let z := wilsonHistoryFinalPair w.1 (w.2 ∘ pref)
      vacuumCollarPlaquetteCost β edges faces (z.1.1,z.2.1)
    (∫ w, F w ∂wilsonStationaryPairPathLaw β (N+1+M)) ≤
      ((edges.card : ℝ)+(faces.card : ℝ))*wilsonVacuumLocalThermalConstant a := by
  exact wilson_stationary_path_local_thermal_mean_from_each (zero_le_one.trans hβ)
    (wilson_vacuum_temporal_link_uniform_thermal_mean hn hβ)
    (wilson_vacuum_spatial_face_uniform_thermal_mean hn hβ)
    N M edges faces

/-- A readout weight can be put on the full stationary path, even
when it is correlated with the chosen collar. The discarded
readout mass is charged using the actual stationary thermal mean. -/
theorem wilson_stationary_weighted_cut_tail {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    {W A : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) → ℝ}
    (Wb : BM W) (Ab : BM A) (W0 : ∀ q, 0 ≤ W q) (A0 : ∀ q, 0 ≤ A q)
    {C B Wmax : ℝ} (C0 : 0 < C) (upper : ∀ q, W q ≤ Wmax)
    (mean : (∫ q, A q ∂wilsonStationaryPairPathLaw β N) ≤ B) :
    C * (∫ q in {q | C ≤ A q}, W q ∂wilsonStationaryPairPathLaw β N) ≤ Wmax*B := by
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let E := {q | C ≤ A q}
  have em : MeasurableSet E := measurableSet_le measurable_const Ab.1
  have bw : 0 ≤ Wmax := (W0 (Classical.arbitrary _)).trans (upper _)
  have cap : (∫ q in E, W q ∂law) ≤ Wmax * law.real E := by
    have e := setIntegral_mono_on (μ := law) Wb.int.integrableOn (integrable_const Wmax).integrableOn
      em (fun q _ => upper q)
    rw [setIntegral_const,smul_eq_mul,mul_comm] at e
    exact e
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := law)
    (Eventually.of_forall A0) Ab.int C
  calc
    _ ≤ C*(Wmax*law.real E) := mul_le_mul_of_nonneg_left cap C0.le
    _ = Wmax*(C*law.real E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mark.trans mean) bw


/-- The product of the initial and terminal distinctions is twice
the physical centered correlation. This identifies the signed
readout used in a stationary path estimate with the actual
vacuum transfer correlation. -/
theorem wilson_stationary_pair_path_correlation {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top ν k
    let P := ratio ν k h
    let g := fun p : WilsonSlicePair a n => f p.1 - f p.2
    (∫ q : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n),
      g q.1*g (wilsonHistoryEnd q.1 q.2) ∂wilsonStationaryPairPathLaw β N) =
      2*(vac ν h (fun x => f x * (P^[N]) f x) - (vac ν h f)^2) := by
  intro ν k h P g
  let ρ := wilsonVacuumLaw ν h
  let G := heat_ground (a := a) (G := SUtwo) (n := n) hβ
  let _ : IsProbabilityMeasure ρ := G.wilson_vacuum_probability
  let φ := (P^[N]) f
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have node (j : Fin (N+1)) : Measurable
      (fun q : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
        Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have wb : BM (fun q : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) =>
      g q.1*g (wilsonHistoryEnd q.1 q.2)) :=
    (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb (node (Fin.last N)))
  rw [wilson_stationary_pair_path_integral hβ wb]
  have inn (p : WilsonSlicePair a n) :
      (∫ q : Fin N → WilsonSlicePair a n,
        wilsonHistoryDensity (wilsonDirectPairRow β) p q*(g p*g (wilsonHistoryEnd p q))
          ∂Measure.pi (fun _ => ν.prod ν)) =
            g p*(φ p.1-φ p.2) := by
    have a (q : Fin N → WilsonSlicePair a n) :
        wilsonHistoryDensity (wilsonDirectPairRow β) p q*(g p*g (wilsonHistoryEnd p q)) =
        g p*(wilsonHistoryDensity (wilsonDirectPairRow β) p q*g (wilsonHistoryEnd p q)) := by ring
    simp_rw [a,integral_const_mul]
    exact congrArg (g p * ·) (wilson_pinned_read_is_physical_transfer (N := N) hβ p fb inv)
  change (∫ p : WilsonSlicePair a n, ∫ q : Fin N → WilsonSlicePair a n,
    wilsonHistoryDensity (wilsonDirectPairRow β) p q*(g p*g (wilsonHistoryEnd p q))
      ∂Measure.pi (fun _ => ν.prod ν) ∂ρ.prod ρ) = _
  simp_rw [inn]
  have station : ∀ j, BM ((P^[j]) f) ∧ (∫ x, (P^[j]) f x ∂ρ) = vac ν h f := by
    intro j
    induction j with
    | zero => exact ⟨fb,G.wilson_vacuum_integral fb⟩
    | succ j ih =>
      have hk := slab_bounds (a := a) (G := SUtwo) (n := n) hβ
      have b := hk.ratio_bm (μ := ν) G.weight ih.1
      rw [Function.iterate_succ_apply']
      refine ⟨b,?_⟩
      have e : (∫ x, P ((P^[j]) f) x ∂ρ) = ∫ x, (P^[j]) f x ∂ρ := by
        rw [G.wilson_vacuum_integral b,G.wilson_vacuum_integral ih.1]
        unfold vac
        rw [G.stationary hk (heatR_symm a β) ih.1]
      exact e.trans ih.2
  have pb : BM φ := (station N).1
  have e (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      g p*(φ p.1-φ p.2) =
        ((f p.1*φ p.1+f p.2*φ p.2) - f p.1*φ p.2) - f p.2*φ p.1 := by unfold g; ring
  simp_rw [e]
  have p₁ := (Replica.bm_comp (fb.mul pb) measurable_fst).int (μ := ρ.prod ρ)
  have p₂ := (Replica.bm_comp (fb.mul pb) measurable_snd).int (μ := ρ.prod ρ)
  have p₃ := ((Replica.bm_comp fb measurable_fst).mul (Replica.bm_comp pb measurable_snd)).int (μ := ρ.prod ρ)
  have p₄ := ((Replica.bm_comp fb measurable_snd).mul (Replica.bm_comp pb measurable_fst)).int (μ := ρ.prod ρ)
  have e₁ := integral_sub (f := fun p : WilsonSlicePair a n =>
      f p.1*φ p.1 + f p.2*φ p.2 - f p.1*φ p.2)
    (g := fun p => f p.2*φ p.1) ((p₁.add p₂).sub p₃) p₄
  have e₂ := integral_sub (f := fun p : WilsonSlicePair a n => f p.1*φ p.1+f p.2*φ p.2)
    (g := fun p => f p.1*φ p.2) (p₁.add p₂) p₃
  have e₃ := integral_add (f := fun p : WilsonSlicePair a n => f p.1*φ p.1)
    (g := fun p => f p.2*φ p.2) p₁ p₂
  rw [e₁,e₂,e₃]
  have a₁ : (∫ p : Leaf SUtwo a n × Leaf SUtwo a n, f p.1*φ p.1 ∂ρ.prod ρ) = vac ν h (fun x => f x*φ x) := by
    calc
      _ = (∫ x, f x*φ x ∂ρ)*(∫ y : Leaf SUtwo a n, (1:ℝ) ∂ρ) := by
        simpa only [mul_one] using integral_prod_mul (μ := ρ) (ν := ρ) (fun x => f x*φ x) (fun _ => (1:ℝ))
      _ = _ := by
        simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
        exact G.wilson_vacuum_integral (fb.mul pb)
  have a₂ : (∫ p : Leaf SUtwo a n × Leaf SUtwo a n, f p.2*φ p.2 ∂ρ.prod ρ) = vac ν h (fun x => f x*φ x) := by
    have e := integral_prod_swap (μ := ρ) (ν := ρ) (fun p : Leaf SUtwo a n × Leaf SUtwo a n => f p.1*φ p.1)
    exact e.trans a₁
  have a₃ : (∫ p : Leaf SUtwo a n × Leaf SUtwo a n, f p.1*φ p.2 ∂ρ.prod ρ) = (vac ν h f)^2 := by
    rw [integral_prod_mul f φ,G.wilson_vacuum_integral fb,(station N).2,pow_two]
  have a₄ : (∫ p : Leaf SUtwo a n × Leaf SUtwo a n, f p.2*φ p.1 ∂ρ.prod ρ) = (vac ν h f)^2 := by
    exact (integral_prod_swap (μ := ρ) (ν := ρ) (fun p : Leaf SUtwo a n × Leaf SUtwo a n => f p.1*φ p.2)).trans a₃
  rw [a₁,a₂,a₃,a₄]
  change _ = 2*(vac ν h (fun x => f x*φ x) - (vac ν h f)^2)
  ring


set_option maxHeartbeats 2100000 in
/-- Disjoint realized contours convert an unconditional stationary
mean of the local expenses into a physical correlation estimate.
The thermal tail is paid by the bounded readout and no independence
of the observed contour prices is used. -/
theorem wilson_vacuum_correlation_from_contour_mean {β D B E : ℝ}
    (hβ : 0 ≤ β) (B0 : 0 < B) (D0 : 0 ≤ D) {N : ℕ}
    (f : Leaf SUtwo a n → ℝ) (fc : Continuous f) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    {J : Type*} (cuts : Finset J) (hc : cuts.Nonempty) (R : J → Finset (PinnedLink N a n))
    (left : ∀ p, ∀ j ∈ cuts, pinnedDisagreement N p ⊆ R j)
    (right : ∀ j ∈ cuts, Disjoint (pinnedTerminalStencil N S) (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (mean : (∫ w, pinnedMeanContourExpense β w.1 w.2 cuts R
      ∂wilsonStationaryPairPathLaw β N) ≤ E) :
    let ν := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top ν k
    let P := ratio ν k h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * (Real.exp (-((cuts.card : ℝ)*Real.exp (-B))) + E/B) := by
  intro ν k h P
  let H := WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)
  let ρ := wilsonVacuumLaw ν h
  let path := Measure.pi (fun _ : Fin N => ν.prod ν)
  let base := (ρ.prod ρ).prod path
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let d := fun q : H => wilsonHistoryDensity (wilsonDirectPairRow β) q.1 q.2
  let g := fun p : WilsonSlicePair a n => f p.1-f p.2
  let F := fun q : H => g q.1*g (wilsonHistoryEnd q.1 q.2)
  let A := fun q : H => pinnedMeanContourExpense β q.1 q.2 cuts R
  let L := (cuts.card : ℝ)
  let Q := fun q : H => Real.exp (-(L*Real.exp (-A q)))
  let W := fun q : H => |F q| *Q q
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (q : H) : 0 ≤ d q := direct_path_nonneg hβ q.1 q.2
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have node (j : Fin (N+1)) : Measurable (fun q : H =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have Fb : BM F := (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb (node (Fin.last N)))
  have Ac : Continuous A := pinned_mean_contour_expense_continuous hβ cuts R
  have Qc : Continuous Q := Real.continuous_exp.comp (((Real.continuous_exp.comp Ac.neg).const_mul L).neg)
  have makeBM (g : H → ℝ) (gc : Continuous g) : BM g := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact ⟨gc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  have Ab : BM A := makeBM A Ac
  have Qb : BM Q := makeBM Q Qc
  have Wb : BM W := by
    obtain ⟨M,hM⟩ := Fb.2
    exact (show BM (fun q => |F q|) from ⟨Fb.1.abs,M,fun q => by rw [abs_abs]; exact hM q⟩).mul Qb
  have derive (p : WilsonSlicePair a n) :
      |∫ q, d (p,q)*F (p,q) ∂path| ≤ ∫ q, d (p,q)*W (p,q) ∂path := by
    let conn := wilsonPinnedConnection (N := N) β p S
    have connB : BM conn :=
      ⟨(pinned_connection_continuous hβ p S).measurable,1,fun q => by
        have h := wilsonPinnedConnection_bounds hβ p S q
        exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans h.1,h.2⟩⟩
    have e : (∫ q, d (p,q)*F (p,q) ∂path) =
        ∫ q, (d (p,q)*conn q)*F (p,q) ∂path := by
      have eq := wilson_pinned_connection_identity (N := N) hβ p S f fc localRead
      have l (q) : d (p,q)*F (p,q) = g p*(d (p,q)*g (wilsonHistoryEnd p q)) := by unfold F; ring
      have r (q) : (d (p,q)*conn q)*F (p,q) =
          g p*((d (p,q)*conn q)*g (wilsonHistoryEnd p q)) := by unfold F; ring
      simp_rw [l,r,integral_const_mul]
      exact congrArg (g p * ·) eq
    rw [e]
    let E := fun q => (d (p,q)*conn q)*F (p,q)
    have pM : Measurable (fun q : Fin N → WilsonSlicePair a n => (p,q)) :=
      measurable_const.prodMk measurable_id
    have eb : BM E := ((Replica.bm_comp db pM).mul connB).mul (Replica.bm_comp Fb pM)
    have intAbs : Integrable (fun q => |E q|) path := eb.int.abs
    refine (norm_integral_le_integral_norm (μ := path) E).trans ?_
    simp only [Real.norm_eq_abs]
    refine integral_mono (μ := path) intAbs
      (((Replica.bm_comp db pM).mul (Replica.bm_comp Wb pM)).int) fun q => ?_
    unfold E W
    rw [abs_mul,abs_mul,abs_of_nonneg (d0 (p,q)),
      abs_of_nonneg (wilsonPinnedConnection_bounds hβ p S q).1]
    have le := wilson_pinned_connection_le_contour_expense hβ p S q cuts hc R (left p) right apart
    change conn q ≤ Q (p,q) at le
    calc
      _ = (d (p,q)*|F (p,q)|)*conn q := by ring
      _ ≤ (d (p,q)*|F (p,q)|)*Q (p,q) :=
        mul_le_mul_of_nonneg_left le (mul_nonneg (d0 (p,q)) (abs_nonneg _))
      _ = _ := by ring
  have corr := wilson_stationary_pair_path_correlation hβ N f fb inv
  change (∫ w, F w ∂law) = _ at corr
  have raw := wilson_stationary_pair_path_integral hβ Fb
  change (∫ w, F w ∂law) = ∫ p, ∫ q, d (p,q)*F (p,q) ∂path ∂ρ.prod ρ at raw
  have mF := ((db.mul Fb).int (μ := base)).integral_prod_left
  have mW := ((db.mul Wb).int (μ := base)).integral_prod_left
  have a : |∫ w, F w ∂law| ≤ ∫ w, W w ∂law := by
    rw [raw,wilson_stationary_pair_path_integral hβ Wb]
    have h := norm_integral_le_integral_norm (μ := ρ.prod ρ) (fun p => ∫ q, d (p,q)*F (p,q) ∂path)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (integral_mono mF.abs mW derive)
  let q₀ := Real.exp (-(L*Real.exp (-B)))
  have pt (w : H) : W w ≤ D^2*(q₀+A w/B) := by
    have nonneg : 0 ≤ A w := pinned_mean_contour_expense_nonneg hβ w.1 w.2 cuts R
    have F0 : |F w| ≤ D^2 := by
      unfold F g
      rw [abs_mul,pow_two]
      exact mul_le_mul (osc _ _) (osc _ _) (abs_nonneg _) D0
    have Q0 : 0 ≤ Q w := (Real.exp_pos _).le
    have two : Q w ≤ q₀+A w/B := by
      by_cases h : A w ≤ B
      · have small : Q w ≤ q₀ := by
          apply Real.exp_le_exp.mpr
          exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h))
            (Nat.cast_nonneg _))
        exact small.trans (le_add_of_nonneg_right (div_nonneg nonneg B0.le))
      · have big : 1 ≤ A w/B := (le_div_iff₀ B0).mpr (by linarith)
        have q1 : Q w ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
        exact q1.trans (big.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    exact (mul_le_mul_of_nonneg_right F0 Q0).trans (mul_le_mul_of_nonneg_left two (sq_nonneg _))
  have qint : Integrable (fun w => q₀+A w/B) law := (integrable_const _).add (Ab.int.div_const _)
  have bound := integral_mono (μ := law) Wb.int (qint.const_mul (D^2)) pt
  change (∫ w, W w ∂law) ≤ ∫ w, D^2*(q₀+A w/B) ∂law at bound
  rw [integral_const_mul, integral_add (integrable_const _) (Ab.int.div_const _),
    integral_const,probReal_univ,one_smul,integral_div] at bound
  have final := (a.trans bound).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right mean B0.le)) (sq_nonneg D))
  rw [corr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at final
  linarith only [final]


set_option maxHeartbeats 1400000 in
/-- At an arbitrary readout slice the exact contour charges bound the real
two-history correlation by the mass surviving every separating cut. The
extra vacuum slice may lie outside all contours. -/
theorem wilson_stationary_read_survival_from_contour_weights {β D : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) {N : ℕ}
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (safe : ∀ p, ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (cover : ∀ j ∈ cuts, ∀ e ∈ S, (i,e) ∈ R j)
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (L : J → (WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) → ℝ)
    (Lc : ∀ j ∈ cuts, Continuous (L j))
    (pay : ∀ j ∈ cuts, ∀ w, |contourOdds (pinnedContourLogAction β w.1 w.2 (R j))| ≤ L j w) :
    let g := fun p : WilsonSlicePair a n => f p.1 - f p.2
    |∫ w, g w.1 * g (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i)
      ∂wilsonStationaryPairPathLaw β N| ≤
      D^2 * (∫ w, ∏ j ∈ cuts, L j w
        ∂wilsonStationaryPairPathLaw β N) := by
  classical
  intro g
  let ν := trans n SUtwo a
  let H := WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let path := Measure.pi (fun _ : Fin N => ν.prod ν)
  let base := (ρ.prod ρ).prod path
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let d := fun q : H => wilsonHistoryDensity (wilsonDirectPairRow β) q.1 q.2
  let F := fun q : H => g q.1*g (Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 i)
  let Q := fun w : H => ∏ j ∈ cuts, L j w
  let W := fun w : H => |F w| * Q w
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (q : H) : 0 ≤ d q := direct_path_nonneg hβ q.1 q.2
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have node (j : Fin (N+1)) : Measurable (fun q : H =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have Fb : BM F := (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb (node i))
  have Q0 (w : H) : 0 ≤ Q w := Finset.prod_nonneg fun j hj =>
    (abs_nonneg _).trans (pay j hj w)
  have Qc : Continuous Q := continuous_finsetProd _ Lc
  have makeBM (g : H → ℝ) (gc : Continuous g) : BM g := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact ⟨gc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  have Qb : BM Q := makeBM Q Qc
  have Wb : BM W := by
    obtain ⟨M,hM⟩ := Fb.2
    exact (show BM (fun q => |F q|) from ⟨Fb.1.abs,M,fun q => by rw [abs_abs]; exact hM q⟩).mul Qb
  have derive (p : WilsonSlicePair a n) :
      |∫ q, d (p,q)*F (p,q) ∂path| ≤ ∫ q, d (p,q)*W (p,q) ∂path := by
    let A₀ := fun j (q : Fin N → WilsonSlicePair a n) => pinnedContourLogAction β p q (R j)
    let C := fun q => ∏ j ∈ cuts, contourOdds (A₀ j q)
    have cB : BM C := by
      have cont : Continuous C := continuous_finsetProd _ fun j _ =>
        continuous_contourOdds.comp (pinned_contour_log_action_continuous hβ p (R j))
      obtain ⟨M,hM⟩ := (isCompact_univ.image cont.abs).bddAbove
      exact ⟨cont.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
    have e : (∫ q, d (p,q)*F (p,q) ∂path) =
        ∫ q, (d (p,q)*F (p,q))*C q ∂path := by
      have eq := wilson_pinned_read_eq_contourOdds_product hβ p cuts R i S
        (safe p) cover apart f fb localRead
      have l (q) : d (p,q)*F (p,q) = g p*(d (p,q)*g (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i)) := by unfold F; ring
      have r (q) : d (p,q)*F (p,q)*C q =
          g p*(d (p,q)*g (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i)*C q) := by unfold F; ring
      simp_rw [r,l,integral_const_mul]
      exact congrArg (g p * ·) eq
    rw [e]
    let E := fun q => d (p,q)*F (p,q)*C q
    have pM : Measurable (fun q : Fin N → WilsonSlicePair a n => (p,q)) :=
      measurable_const.prodMk measurable_id
    have eb : BM E := ((Replica.bm_comp db pM).mul (Replica.bm_comp Fb pM)).mul cB
    refine (norm_integral_le_integral_norm (μ := path) E).trans ?_
    simp only [Real.norm_eq_abs]
    refine integral_mono (μ := path) eb.int.abs
      (((Replica.bm_comp db pM).mul (Replica.bm_comp Wb pM)).int) fun q => ?_
    have h : |C q| ≤ Q (p,q) := by
      unfold C Q
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => pay j hj (p,q)
    unfold E W
    rw [abs_mul, abs_mul, abs_of_nonneg (d0 (p,q)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (d0 (p,q)) (abs_nonneg _))
  have raw := wilson_stationary_pair_path_integral hβ Fb
  change (∫ w, F w ∂law) = ∫ p, ∫ q, d (p,q)*F (p,q) ∂path ∂ρ.prod ρ at raw
  have mF := ((db.mul Fb).int (μ := base)).integral_prod_left
  have mW := ((db.mul Wb).int (μ := base)).integral_prod_left
  have a : |∫ w, F w ∂law| ≤ ∫ w, W w ∂law := by
    rw [raw,wilson_stationary_pair_path_integral hβ Wb]
    have h := norm_integral_le_integral_norm (μ := ρ.prod ρ) (fun p => ∫ q, d (p,q)*F (p,q) ∂path)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (integral_mono mF.abs mW derive)
  refine a.trans ?_
  rw [← integral_const_mul]
  apply integral_mono (μ := law) Wb.int (Qb.int.const_mul _)
  intro w
  have bound : |F w| ≤ D^2 := by
    unfold F g
    rw [abs_mul,pow_two]
    exact mul_le_mul (osc _ _) (osc _ _) (abs_nonneg _) D0
  exact mul_le_mul_of_nonneg_right bound (Q0 w)


/-- The local plaquette budget gives a nonnegative survival weight. -/
theorem wilson_stationary_read_survival_from_thermal_contours {β D : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) {N : ℕ}
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    {J : Type*} (cuts : Finset J) (R : J → Finset (PinnedLink N a n))
    (safe : ∀ p, ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (cover : ∀ j ∈ cuts, ∀ e ∈ S, (i,e) ∈ R j)
    (vacuum : ∀ j ∈ cuts, (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions (R j))
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k))) :
    let g := fun p : WilsonSlicePair a n => f p.1 - f p.2
    |∫ w, g w.1 * g (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i)
      ∂wilsonStationaryPairPathLaw β N| ≤
      D^2 * (∫ w, ∏ j ∈ cuts, (1 - Real.exp (-pinnedContourThermalBudget β w.1 w.2 (R j)))
        ∂wilsonStationaryPairPathLaw β N) := by
  apply wilson_stationary_read_survival_from_contour_weights hβ D0 f fb osc i S
    localRead cuts R safe cover apart
    (fun j w => 1 - Real.exp (-pinnedContourThermalBudget β w.1 w.2 (R j)))
  · intro j _
    exact continuous_const.sub (Real.continuous_exp.comp
      (pinned_contour_joint_thermal_budget_continuous hβ (R j)).neg)
  · intro j hj w
    exact (abs_contourOdds_le _).trans (sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg
        (pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 (R j)
          (safe w.1 j hj) (vacuum j hj)))) 1)

/-- Padding only gives the separating contours room to close. The readout
at the original boundary still gives the physical covariance at time (N). -/
theorem wilson_stationary_pair_path_padded_correlation {β : ℝ} (hβ : 0 ≤ β) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    let i : Fin (N+M+1) := ⟨N, by omega⟩
    let g := fun p : WilsonSlicePair a n => f p.1-f p.2
    (∫ w, g w.1 * g (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i)
      ∂wilsonStationaryPairPathLaw β (N+M)) =
      2*(vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2) := by
  intro ν h P i g
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  let node (L : ℕ) (j : Fin (L+1)) (w : WilsonSlicePair a n × (Fin L → WilsonSlicePair a n)) :=
    Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j
  have nodeM (L : ℕ) (j : Fin (L+1)) : Measurable (node L j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have bm (L : ℕ) (j : Fin (L+1)) : BM (fun w => g w.1*g (node L j w)) :=
    (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb (nodeM L j))
  rw [wilson_stationary_pair_path_integral hβ (bm (N+M) i)]
  have corr := wilson_stationary_pair_path_correlation hβ N f fb inv
  change (∫ w, g w.1 * g (node N (Fin.last N) w) ∂wilsonStationaryPairPathLaw β N) = _ at corr
  rw [← corr,wilson_stationary_pair_path_integral hβ (bm N (Fin.last N))]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  let K := wilsonDirectPairRow (a := a) (n := n) β
  have normal (p : WilsonSlicePair a n) : (∫ y, K p y ∂ν.prod ν) = 1 := by
    unfold K wilsonDirectPairRow
    rw [integral_prod_mul,temporal_row_normalized hβ,temporal_row_normalized hβ,mul_one]
  let F := fun (q : Fin N → WilsonSlicePair a n) => g p * g (wilsonHistoryEnd p q)
  have Fb : BM F := Replica.bm_comp (bm N (Fin.last N)) (measurable_const.prodMk measurable_id)
  have eq (q : Fin (N+M) → WilsonSlicePair a n) :
      F (q ∘ Fin.castLE (Nat.le_add_right N M)) = g p * g (node (N+M) i (p,q)) := by
    cases N <;> rfl
  have pe := wilson_history_prefix_integral (ν.prod ν) K (direct_pair_row_bm hβ) normal N M p F Fb
  simp_rw [eq] at pe
  exact pe


/-- Each native time step up to the readout supplies one separating shell
when the path is padded by the same amount. The shell geometry gives
disjoint interaction sets and avoids both outer boundaries. -/
theorem wilson_vacuum_correlation_from_stencil_shells {β D : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * (∫ w, ∏ r ∈ Finset.range N,
        (1 - Real.exp (-pinnedContourThermalBudget β w.1 w.2 (pinnedStencilShell i S r)))
          ∂wilsonStationaryPairPathLaw β (N+N)) := by
  intro ν h P i
  let R := pinnedStencilShell i S
  have good (r : ℕ) (hr : r ∈ Finset.range N) (p : WilsonSlicePair a n) :=
    pinned_stencil_shell_parent_and_vacuum i S
      (show r < i.val from Finset.mem_range.mp hr)
      (show i.val+r < N+N from Nat.add_lt_add_left (Finset.mem_range.mp hr) N) p
  have bound := wilson_stationary_read_survival_from_thermal_contours hβ D0 f fb osc i S
    localRead (Finset.range N) R (fun p r hr => (good r hr p).1)
    (fun r _ e he => pinned_stencil_shell_contains i S r e he)
    (fun r hr => (good r hr (1,1)).2)
    (fun _ _ _ _ ne => pinned_stencil_shells_apart i S ne)
  have corr := wilson_stationary_pair_path_padded_correlation hβ N N f fb inv
  dsimp only at bound corr
  rw [corr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at bound
  linarith only [bound]

/-- Surviving-shell affordability yields a multiplicative drop per
native tick. The bound is exponential at every physical tick duration
for which the drop dominates (m) times that duration. -/
theorem wilson_vacuum_correlation_physical_from_shell_means {β D C τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (C0 : 0 ≤ C) (clock : m*τ ≤ Real.exp (-C)) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    let B := fun r (w : WilsonSlicePair a n × (Fin (N+N) → WilsonSlicePair a n)) =>
      pinnedContourThermalBudget β w.1 w.2 (pinnedStencilShell i S r)
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
    (∀ r < N, (∫ w, contourSurvival B r w*B r w ∂law) ≤
      C*(∫ w, contourSurvival B r w ∂law)) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i B law means ν h P
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ (N+N)
  have bb (r : ℕ) (_ : r < N) : BM (B r) := by
    have cont : Continuous (B r) :=
      pinned_contour_joint_thermal_budget_continuous hβ (pinnedStencilShell i S r)
    obtain ⟨M,hM⟩ := (isCompact_univ.image cont.abs).bddAbove
    exact ⟨cont.measurable,M,fun w => hM ⟨w,Set.mem_univ _,rfl⟩⟩
  have b0 (r : ℕ) (hr : r < N) (w : WilsonSlicePair a n × (Fin (N+N) → WilsonSlicePair a n)) :
      0 ≤ B r w := by
    have good := pinned_stencil_shell_parent_and_vacuum i S (show r < i.val from hr)
      (show i.val+r < N+N from Nat.add_lt_add_left hr N) w.1
    exact (abs_nonneg _).trans
      (pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 _ good.1 good.2)
  have mass := contour_survival_le_pow (μ := law) B N C0 bb b0 means
  have p0 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr C0))
  have pow : (1-Real.exp (-C))^N ≤ Real.exp (-m*(τ*N)) := by
    calc
      _ ≤ (Real.exp (-Real.exp (-C)))^N := pow_le_pow_left₀ p0
        (by linarith only [Real.add_one_le_exp (-Real.exp (-C))]) _
      _ = Real.exp (-(Real.exp (-C)*(N:ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have t := mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        linarith only [t]
  exact (wilson_vacuum_correlation_from_stencil_shells hβ D0 N f fb osc inv S localRead).trans
    (mul_le_mul_of_nonneg_left (mass.trans pow) (by positivity))

set_option maxHeartbeats 1400000 in
/-- A jointly stationary thermal cost for the actual straddling plaquettes
controls the physical covariance through exact replica-exchange odds. -/
theorem wilson_vacuum_correlation_from_thermal_contours {β D B E : ℝ}
    (hβ : 0 ≤ β) (B0 : 0 < B) (D0 : 0 ≤ D) {N : ℕ}
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    {J : Type*} (cuts : Finset J) (hc : cuts.Nonempty) (R : J → Finset (PinnedLink N a n))
    (safe : ∀ p, ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (terminal : ∀ j ∈ cuts, ∀ e : Tile a n, (Fin.last N,e) ∈ R j)
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (mean : (∫ w, (∑ j ∈ cuts, pinnedContourThermalBudget β w.1 w.2 (R j))/(cuts.card : ℝ)
      ∂wilsonStationaryPairPathLaw β N) ≤ E) :
    let ν := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top ν k
    let P := ratio ν k h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * (Real.exp (-((cuts.card : ℝ)*Real.exp (-B))) + E/B) := by
  classical
  intro ν k h P
  let H := WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)
  let ρ := wilsonVacuumLaw ν h
  let path := Measure.pi (fun _ : Fin N => ν.prod ν)
  let base := (ρ.prod ρ).prod path
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let d := fun q : H => wilsonHistoryDensity (wilsonDirectPairRow β) q.1 q.2
  let g := fun p : WilsonSlicePair a n => f p.1-f p.2
  let F := fun q : H => g q.1*g (wilsonHistoryEnd q.1 q.2)
  let A := fun q : H => (∑ j ∈ cuts, pinnedContourThermalBudget β q.1 q.2 (R j))/(cuts.card : ℝ)
  let L := (cuts.card : ℝ)
  let Q := fun q : H => Real.exp (-(L*Real.exp (-A q)))
  let W := fun q : H => |F q| *Q q
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (q : H) : 0 ≤ d q := direct_path_nonneg hβ q.1 q.2
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have node (j : Fin (N+1)) : Measurable (fun q : H =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) q.1 q.2 j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have Fb : BM F := (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb (node (Fin.last N)))
  have Ac : Continuous A := (continuous_finsetSum _ fun j _ =>
    pinned_contour_joint_thermal_budget_continuous hβ (R j)).div_const _
  have price (w : H) (j : J) (hj : j ∈ cuts) :
      |pinnedContourLogAction β w.1 w.2 (R j)| ≤
        pinnedContourThermalBudget β w.1 w.2 (R j) :=
    pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 _ (safe w.1 j hj)
      (pinned_vacuum_off_contour _ (.inl (terminal j hj)))
  have Qc : Continuous Q := Real.continuous_exp.comp (((Real.continuous_exp.comp Ac.neg).const_mul L).neg)
  have makeBM (g : H → ℝ) (gc : Continuous g) : BM g := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact ⟨gc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  have Ab : BM A := makeBM A Ac
  have Qb : BM Q := makeBM Q Qc
  have Wb : BM W := by
    obtain ⟨M,hM⟩ := Fb.2
    exact (show BM (fun q => |F q|) from ⟨Fb.1.abs,M,fun q => by rw [abs_abs]; exact hM q⟩).mul Qb
  have derive (p : WilsonSlicePair a n) :
      |∫ q, d (p,q)*F (p,q) ∂path| ≤ ∫ q, d (p,q)*W (p,q) ∂path := by
    let A₀ := fun j (q : Fin N → WilsonSlicePair a n) => pinnedContourLogAction β p q (R j)
    let C := fun q => ∏ j ∈ cuts, contourOdds (A₀ j q)
    have cB : BM C := by
      have cont : Continuous C := continuous_finsetProd _ fun j _ =>
        continuous_contourOdds.comp (pinned_contour_log_action_continuous hβ p (R j))
      obtain ⟨M,hM⟩ := (isCompact_univ.image cont.abs).bddAbove
      exact ⟨cont.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
    have e : (∫ q, d (p,q)*F (p,q) ∂path) =
        ∫ q, (d (p,q)*F (p,q))*C q ∂path := by
      have eq := wilson_pinned_read_eq_contourOdds_product hβ p cuts R (Fin.last N) S
        (safe p) (fun j hj e _ => terminal j hj e) apart f fb localRead
      have l (q) : d (p,q)*F (p,q) = g p*(d (p,q)*g (wilsonHistoryEnd p q)) := by unfold F; ring
      have r (q) : d (p,q)*F (p,q)*C q =
          g p*(d (p,q)*g (wilsonHistoryEnd p q)*C q) := by unfold F; ring
      simp_rw [r,l,integral_const_mul]
      exact congrArg (g p * ·) eq
    rw [e]
    let E := fun q => d (p,q)*F (p,q)*C q
    have pM : Measurable (fun q : Fin N → WilsonSlicePair a n => (p,q)) :=
      measurable_const.prodMk measurable_id
    have eb : BM E := ((Replica.bm_comp db pM).mul (Replica.bm_comp Fb pM)).mul cB
    refine (norm_integral_le_integral_norm (μ := path) E).trans ?_
    simp only [Real.norm_eq_abs]
    refine integral_mono (μ := path) eb.int.abs
      (((Replica.bm_comp db pM).mul (Replica.bm_comp Wb pM)).int) fun q => ?_
    have h : |C q| ≤ Q (p,q) :=
      abs_contourOdds_product_le cuts hc (fun j => A₀ j q)
        (fun j => pinnedContourThermalBudget β p q (R j)) (price (p,q))
    unfold E W
    rw [abs_mul, abs_mul, abs_of_nonneg (d0 (p,q)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (d0 (p,q)) (abs_nonneg _))
  have corr := wilson_stationary_pair_path_correlation hβ N f fb inv
  change (∫ w, F w ∂law) = _ at corr
  have raw := wilson_stationary_pair_path_integral hβ Fb
  change (∫ w, F w ∂law) = ∫ p, ∫ q, d (p,q)*F (p,q) ∂path ∂ρ.prod ρ at raw
  have mF := ((db.mul Fb).int (μ := base)).integral_prod_left
  have mW := ((db.mul Wb).int (μ := base)).integral_prod_left
  have a : |∫ w, F w ∂law| ≤ ∫ w, W w ∂law := by
    rw [raw,wilson_stationary_pair_path_integral hβ Wb]
    have h := norm_integral_le_integral_norm (μ := ρ.prod ρ) (fun p => ∫ q, d (p,q)*F (p,q) ∂path)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (integral_mono mF.abs mW derive)
  let q₀ := Real.exp (-(L*Real.exp (-B)))
  have pt (w : H) : W w ≤ D^2*(q₀+A w/B) := by
    have nonneg : 0 ≤ A w :=
      div_nonneg (Finset.sum_nonneg fun j hj => (abs_nonneg _).trans (price w j hj))
        (Nat.cast_nonneg _)
    have F0 : |F w| ≤ D^2 := by
      unfold F g
      rw [abs_mul,pow_two]
      exact mul_le_mul (osc _ _) (osc _ _) (abs_nonneg _) D0
    have Q0 : 0 ≤ Q w := (Real.exp_pos _).le
    have two : Q w ≤ q₀+A w/B := by
      by_cases h : A w ≤ B
      · have small : Q w ≤ q₀ := by
          apply Real.exp_le_exp.mpr
          exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h))
            (Nat.cast_nonneg _))
        exact small.trans (le_add_of_nonneg_right (div_nonneg nonneg B0.le))
      · have big : 1 ≤ A w/B := (le_div_iff₀ B0).mpr (by linarith)
        have q1 : Q w ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
        exact q1.trans (big.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    exact (mul_le_mul_of_nonneg_right F0 Q0).trans (mul_le_mul_of_nonneg_left two (sq_nonneg _))
  have qint : Integrable (fun w => q₀+A w/B) law := (integrable_const _).add (Ab.int.div_const _)
  have bound := integral_mono (μ := law) Wb.int (qint.const_mul (D^2)) pt
  change (∫ w, W w ∂law) ≤ ∫ w, D^2*(q₀+A w/B) ∂law at bound
  rw [integral_const_mul, integral_add (integrable_const _) (Ab.int.div_const _),
    integral_const,probReal_univ,one_smul,integral_div] at bound
  have final := (a.trans bound).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right mean B0.le)) (sq_nonneg D))
  rw [corr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at final
  linarith only [final]

end
end Foundations.Substitutions.WilsonTick

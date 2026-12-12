import Foundations.Substitutions.WilsonTick.ReturnTraceGram
import Foundations.Substitutions.WilsonTick.ReturnPathExtension
import Foundations.Substitutions.WilsonTick.ReturnFibre
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Chebyshev

/-! Native Wilson moment control for path tails at a running field
normalization. The estimate uses the actual one-plaquette mean. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.RG YM.Next.Foundations
open Orient TorusPlaquetteOrder
open scoped BigOperators Topology Quaternion ENNReal

noncomputable section

variable {n : Side}

/-- The ranked torus estimate per site, retaining the contribution
from the four unranked winding coordinates. -/
def thermalPlaquetteBudget (n : Side) (β : ℝ) : ℝ :=
  2 * (4*Real.log 128 + 96 + 4*Real.log (8*Real.pi*β*Real.sqrt β)/(n.val:ℝ)^4)

theorem wilson_plaquette_thermal_moment (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (p : Face (Per n)) :
    β * (∫ U, SUtwo.price (faceValue U p) ∂wmeas β) ≤ thermalPlaquetteBudget n β := by
  have b0 : 0 < β := zero_lt_one.trans_le hβ
  have n0 : 0 < (n.val : ℝ)^4 := pow_pos (by exact_mod_cast n.pos) _
  have z0 : 0 < partition SUtwo n β := partition_pos β
  have face : (n.val : ℝ)^4 * (∫ U, SUtwo.price (faceValue U p) ∂wmeas β) ≤
      ∫ U : Config SUtwo n, energy U ∂wmeas β := by
    rw [integral_wmeas β (face_cont p),integral_wmeas β energy_cont,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (price_mean_le β p) z0.le
  have L : (↑(rankedLinks n).card : ℝ) ≤ 4*(n.val:ℝ)^4 := by
    have h := Finset.card_le_univ (rankedLinks n)
    rw [card_edge_n] at h
    exact_mod_cast h
  have hs : ∫ U : Config SUtwo n, energy U ∂wmeas β ≤
      2/β * (4*(n.val:ℝ)^4*Real.log 128 +
        96*(n.val:ℝ)^4 + 4*Real.log (8*Real.pi*β*Real.sqrt β)) := by
    refine (ranked_energy_torus hn hβ).trans ?_
    rw [card_face_n]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_right L (Real.log_nonneg (by norm_num : 1 ≤ (128:ℝ)))
    linarith only [h]
  unfold thermalPlaquetteBudget
  calc
    _ ≤ β*((∫ U : Config SUtwo n, energy U ∂wmeas β)/(n.val:ℝ)^4) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ n0).mpr (by simpa only [mul_comm] using face)) b0.le
    _ ≤ β*((2/β * (4*(n.val:ℝ)^4*Real.log 128 +
        96*(n.val:ℝ)^4 + 4*Real.log (8*Real.pi*β*Real.sqrt β)))/(n.val:ℝ)^4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs n0.le) b0.le
    _ = _ := by field_simp

/-- The plaquette filling receipts obey the native Wilson thermal
moment in either orientation. Degenerate squares carry zero price. -/
theorem wilson_oriented_square_thermal_moment (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (x : Site n) (i j : Axis) :
    β * (∫ U : Config SUtwo n, SUtwo.price (travel U x (square i j)) ∂wmeas β) ≤
      thermalPlaquetteBudget n β := by
  rcases lt_trichotomy i j with lt | eq | gt
  · let p : Face (Per n) := (x, ⟨(i,j),lt⟩)
    exact wilson_plaquette_thermal_moment hn hβ p
  · subst j
    have e (U : Config SUtwo n) : travel U x (square i i) = 1 := by
      have wr : square i i = [posDir i, posDir i] ++ reverse [posDir i, posDir i] := by rfl
      rw [wr, travel_append, travel_reverse, mul_inv_cancel]
    simp only [e, SUtwo.price_one, integral_zero, mul_zero]
    let f : Face (Per n) := (x, ⟨(0,1), by decide⟩)
    have h := wilson_plaquette_thermal_moment hn hβ f
    have hp (U : Config SUtwo n) : 0 ≤ SUtwo.price (faceValue U f) := by
      have hs := sq_nonneg (SUtwo.chord (faceValue U f))
      rw [SUtwo.chord_price] at hs
      linarith
    exact (mul_nonneg (by linarith) (integral_nonneg hp)).trans h
  · have square_rev : square i j = reverse (square j i) := by rfl
    have price (U : Config SUtwo n) :
        SUtwo.price (travel U x (square i j)) = SUtwo.price (travel U x (square j i)) := by
      rw [square_rev, ← square_stop x j i, travel_reverse, SUtwo.price_inv]
      simp
    simp_rw [price]
    exact wilson_plaquette_thermal_moment hn hβ (x, ⟨(j,i),gt⟩)

/-- Every finite collection of geometrically specified filling
receipts pays its thermal price under the actual Wilson Gibbs law. -/
theorem wilson_square_receipts_thermal_moment {J : Type*} (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (s : Finset J) (x : J → Site n) (i j : J → Axis) :
    β * (∫ U : Config SUtwo n,
      ∑ k ∈ s, SUtwo.price (travel U (x k) (square (i k) (j k))) ∂wmeas β) ≤
      (s.card : ℝ) * thermalPlaquetteBudget n β := by
  have cg (k : J) :
      Continuous (fun U : Config SUtwo n => SUtwo.price (travel U (x k) (square (i k) (j k)))) :=
    SUtwo.continuous_price.comp (continuous_travel (square (i k) (j k)) (x k))
  rw [integral_finsetSum _ (fun k _ => cf_int β (cg k)), Finset.mul_sum]
  exact (Finset.sum_le_sum fun k _ => wilson_oriented_square_thermal_moment hn hβ (x k)
    (i k) (j k)).trans_eq (by simp [nsmul_eq_mul])

/-- The square of a return chord is paid by the indexed plaquette
prices of its actual filling. -/
theorem wilson_return_price_le_square_receipts (b : Site n) (w : Walk)
    (cells : List (Site n × Axis × Axis)) (U : Config SUtwo n)
    (pay : returnChord (travel U b w) 1 ≤
      (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum) :
    SUtwo.price (travel U b w) ≤ (cells.length : ℝ)*
      (cells.map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum := by
  let f (c : Site n × Axis × Axis) := returnChord (travel U c.1 (square c.2.1 c.2.2)) 1
  have sum_eq (g : Site n × Axis × Axis → ℝ) :
      (∑ j : Fin cells.length, g cells[j]) = (cells.map g).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map cells g
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin cells.length => f cells[j])
  rw [sum_eq f,sum_eq (fun c => (f c)^2),Finset.card_univ,Fintype.card_fin] at cs
  have bound := (pow_le_pow_left₀ (norm_nonneg _) pay 2).trans cs
  change returnChord (travel U b w) 1 ^ 2 ≤ _ at bound
  simp only [f,return_chord_identity_sq,List.sum_map_mul_left] at bound
  linarith only [bound]

/-- The receipt list controls the Wilson price in the original Gibbs
measure. Repeated receipts are charged at every occurrence. -/
theorem wilson_return_moment_of_receipts (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (b : Site n) (w : Walk)
    (cells : List (Site n × Axis × Axis))
    (pay : ∀ U : Config SUtwo n, returnChord (travel U b w) 1 ≤
      (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum) :
    β * (∫ U : Config SUtwo n, SUtwo.price (travel U b w) ∂wmeas β) ≤
      (cells.length : ℝ)^2 * thermalPlaquetteBudget n β := by
  let c (k : Fin cells.length) := cells.get k
  let P (k : Fin cells.length) (U : Config SUtwo n) :=
    SUtwo.price (travel U (c k).1 (square (c k).2.1 (c k).2.2))
  have point (U : Config SUtwo n) : SUtwo.price (travel U b w) ≤
      (cells.length : ℝ)*∑ k, P k U := by
    have sum_eq : (∑ k, P k U) =
        (cells.map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum := by
      rw [← List.sum_ofFn]
      congr
      exact List.ofFn_getElem_eq_map cells
        (fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2)))
    rw [sum_eq]
    exact wilson_return_price_le_square_receipts b w cells U (pay U)
  have continuity (k : Fin cells.length) : Continuous (P k) :=
    SUtwo.continuous_price.comp (continuous_travel _ _)
  have bound := integral_mono (μ := wmeas β)
    (cf_int β (SUtwo.continuous_price.comp (continuous_travel w b)))
    (cf_int β ((continuous_finsetSum _ fun k _ => continuity k).const_mul (cells.length:ℝ))) point
  rw [integral_const_mul] at bound
  have all := wilson_square_receipts_thermal_moment hn hβ (Finset.univ : Finset (Fin cells.length))
    (fun k => (c k).1) (fun k => (c k).2.1) (fun k => (c k).2.2)
  simp only [Finset.card_univ,Fintype.card_fin] at all
  calc
    _ ≤ β*((cells.length : ℝ)*(∫ U, ∑ k, P k U ∂wmeas β)) :=
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans hβ)
    _ = (cells.length : ℝ)*(β*(∫ U, ∑ k, P k U ∂wmeas β)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left all (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The normalized Pisot filling contraction holds for the thermal
moment of actual ordered torus Wilson returns. Only the original
substitution words and the original Wilson density enter. -/
theorem pisot_native_wilson_return_thermal (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : Cover) (w : Walk), stop b w = b → ∃ C : ℕ,
      ∀ (m : ℕ) (n : Side), 2 ≤ n.val → ∀ {β : ℝ}, 1 ≤ β →
        β * (∫ U : Config SUtwo n,
          SUtwo.price (travel (substitutionTorusReturnField sigma m U) (exchangeTorusSite n b) w)
            ∂wmeas β) / lambda^(2*m) ≤
          ((C:ℝ)*(1/2)^(m/k))^2 * thermalPlaquetteBudget n β := by
  obtain ⟨k,k0,receipt⟩ := pisot_geometric_return_receipts sigma pisot irreducible lengths
  refine ⟨k,k0,fun b w hw => ?_⟩
  obtain ⟨C,count⟩ := receipt b w hw
  refine ⟨C,fun m n hn β hβ => ?_⟩
  obtain ⟨cells,cost,pay⟩ := count m
  let mapCell (c : Cover × Axis × Axis) := (exchangeTorusSite n c.1,c.2.1,c.2.2)
  have point (U : Config SUtwo n) :=
    pay (fun c => U (exchangeTorusSite n c.1,c.2))
  have reading (U : Config SUtwo n) : returnChord
      (travel U (exchangeTorusSite n ((sigma.mat^m).mulVec b))
        (refineReturnWalk (substitutionReturnPath sigma m) w)) 1 ≤
      ((cells.map mapCell).map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum := by
    rw [List.map_map]
    simpa only [exchange_torus_travel,Function.comp_def,mapCell] using point U
  have moment := wilson_return_moment_of_receipts hn hβ _ _ (cells.map mapCell) reading
  simp only [List.length_map] at moment
  have lambda_pos := zero_lt_one.trans pisot.2.1
  have b0 : 0 ≤ thermalPlaquetteBudget n β :=
    (mul_nonneg (zero_le_one.trans hβ)
      (integral_nonneg fun U => (SUtwo.price_range (faceValue U
        ((0 : Site n),⟨(0,1),by decide⟩))).1)).trans
      (wilson_plaquette_thermal_moment hn hβ ((0 : Site n),⟨(0,1),by decide⟩))
  simp_rw [substitution_torus_return_field_read]
  rw [mul_comm 2 m,pow_mul]
  calc
    _ ≤ ((cells.length:ℝ)^2*thermalPlaquetteBudget n β)/(lambda^m)^2 :=
      div_le_div_of_nonneg_right moment (sq_nonneg _)
    _ = ((cells.length:ℝ)/lambda^m)^2*thermalPlaquetteBudget n β := by rw [div_pow,mul_div_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (pow_nonneg lambda_pos.le _)) cost 2) b0

/-- A bounded nonwrapping chart has an incoming discrepancy
majorant with a native thermal first moment. One gauge works
throughout the chart. Its bound is the sum of the separate
plaquette costs of the two fields. -/
theorem wilson_local_chart_thermal_discrepancy (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (b : Site n) (C : Finset (Edge (Site n))) (D : ℕ)
    (size : ∀ e ∈ C, returnChartLength b e.1 + 1 ≤ D)
    (noWrap : ∀ e ∈ C, (e.1 e.2-b e.2).val + 1 < n.val) :
    ∃ A : Config SUtwo n → ℝ, Continuous A ∧ (∀ U, 0 ≤ A U) ∧
      (∫ U, A U ∂wmeas β) ≤
        4 * (C.card : ℝ) * (returnReceiptCap D : ℝ)^2 * thermalPlaquetteBudget n β ∧
      ∀ U V : Config SUtwo n, ∃ t : Site n → SUtwo.El,
        β * ∑ e ∈ C, ‖(lift (Lattice.gauge t U e) : ℍ[ℝ]) - lift (V e)‖^2 ≤ A U + A V := by
  classical
  obtain ⟨cells, count, gauge⟩ := gauge_extension_thermal_plaquette_budget b
  let m : ℝ := returnReceiptCap D
  let F (e : Edge (Site n)) (k : Fin (cells e).length) (U : Config SUtwo n) :=
    let cell := (cells e)[k]
    SUtwo.price (travel U (stop b (positiveWalk cell.1)) (square cell.2.1 cell.2.2))
  let G (e : Edge (Site n)) (U : Config SUtwo n) := ∑ k, F e k U
  have cF (e) (k) : Continuous (F e k) := SUtwo.continuous_price.comp (continuous_travel _ _)
  have cG (e) : Continuous (G e) := continuous_finsetSum _ fun k _ => cF e k
  have f0 (e) (k) (U) : 0 ≤ F e k U := by
    dsimp only [F]
    have h := sq_nonneg (SUtwo.chord
      (travel U (stop b (positiveWalk (cells e)[k].1)) (square (cells e)[k].2.1 (cells e)[k].2.2)))
    rw [SUtwo.chord_price] at h
    linarith
  have g0 (e) (U) : 0 ≤ G e U := Finset.sum_nonneg fun k _ => f0 e k U
  have cap (e) (he : e ∈ C) : ((cells e).length : ℝ) ≤ m := by
    change ((cells e).length : ℝ) ≤ ((returnReceiptCap D : ℕ) : ℝ)
    exact_mod_cast ((count e).trans (return_receipt_cap_mono (size e he)))
  have moment (e) :
      β * (∫ U, G e U ∂wmeas β) ≤ ((cells e).length : ℝ) * thermalPlaquetteBudget n β := by
    have H := wilson_square_receipts_thermal_moment hn hβ
      (Finset.univ : Finset (Fin (cells e).length))
      (fun k => stop b (positiveWalk (cells e)[k].1))
      (fun k => (cells e)[k].2.1) (fun k => (cells e)[k].2.2)
    simpa only [G, F, Finset.card_univ, Fintype.card_fin] using H
  have budget0 : 0 ≤ thermalPlaquetteBudget n β := by
    let f : Face (Per n) := (b, ⟨(0,1), by decide⟩)
    have hp (U : Config SUtwo n) : 0 ≤ SUtwo.price (faceValue U f) := by
      have h := sq_nonneg (SUtwo.chord (faceValue U f))
      rw [SUtwo.chord_price] at h
      linarith
    have hmean : 0 ≤ (∫ U : Config SUtwo n, SUtwo.price (faceValue U f) ∂wmeas β) :=
      integral_nonneg hp
    exact (mul_nonneg (by linarith) hmean).trans (wilson_plaquette_thermal_moment hn hβ f)
  let A := fun U => (4*m) * (β * ∑ e ∈ C, G e U)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨A, ((continuous_finsetSum _ fun e _ => cG e).const_mul β).const_mul _, ?_, ?_, ?_⟩
  · intro U
    exact mul_nonneg (by positivity) (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun e _ => g0 e U))
  · unfold A
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun e _ => cf_int β (cG e)), Finset.mul_sum]
    have bound : (∑ e ∈ C, β * ∫ U, G e U ∂wmeas β) ≤
        (C.card : ℝ) * (m * thermalPlaquetteBudget n β) := by
      calc
        _ ≤ ∑ _ ∈ C, m * thermalPlaquetteBudget n β := by
          exact Finset.sum_le_sum fun e he =>
            (moment e).trans (mul_le_mul_of_nonneg_right (cap e he) budget0)
        _ = _ := by simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by unfold m; ring)
  · intro U V
    obtain ⟨t, h⟩ := gauge U V
    refine ⟨t, ?_⟩
    have bound (e) (he : e ∈ C) :
        ‖(lift (Lattice.gauge t U e) : ℍ[ℝ]) - lift (V e)‖^2 ≤
          (4*m) * (G e U + G e V) := by
      have hₑ := h e (noWrap e he)
      change _ ≤ 4*((cells e).length : ℝ) * ∑ k, (F e k U + F e k V) at hₑ
      rw [Finset.sum_add_distrib] at hₑ
      exact hₑ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cap e he) (by norm_num)) (add_nonneg (g0 e U) (g0 e V)))
    have hi := mul_le_mul_of_nonneg_left (Finset.sum_le_sum bound) (show 0 ≤ β by linarith)
    refine hi.trans_eq ?_
    unfold A
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    ring

/-- Under any coupling with the actual Gibbs marginals, the local
chart admits a common frame outside an explicit thermal tail.
The same frame and bound apply to the entire specified chart. -/
theorem wilson_local_chart_thermal_pair_tail (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (b : Site n) (C : Finset (Edge (Site n))) (D : ℕ)
    (size : ∀ e ∈ C, returnChartLength b e.1 + 1 ≤ D)
    (noWrap : ∀ e ∈ C, (e.1 e.2-b e.2).val + 1 < n.val)
    (μ : Measure (Config SUtwo n × Config SUtwo n))
    (left : μ.map Prod.fst = wmeas β) (right : μ.map Prod.snd = wmeas β) (B : ℝ) :
    ∃ E : Set (Config SUtwo n × Config SUtwo n), MeasurableSet E ∧
      B * μ.real Eᶜ ≤
        8 * (C.card : ℝ) * (returnReceiptCap D : ℝ)^2 * thermalPlaquetteBudget n β ∧
      ∀ q ∈ E, ∃ t : Site n → SUtwo.El,
        β * ∑ e ∈ C, ‖(lift (Lattice.gauge t q.1 e) : ℍ[ℝ]) - lift (q.2 e)‖^2 ≤ B := by
  obtain ⟨A, cA, a0, mean, bound⟩ := wilson_local_chart_thermal_discrepancy hn hβ b C D size noWrap
  let J := fun q : Config SUtwo n × Config SUtwo n => A q.1 + A q.2
  let E := {q | J q < B}
  have cJ : Continuous J := (cA.comp continuous_fst).add (cA.comp continuous_snd)
  have il : Integrable (A ∘ Prod.fst) μ := by
    apply (integrable_map_measure cA.measurable.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [left]
    exact cf_int β cA
  have ir : Integrable (A ∘ Prod.snd) μ := by
    apply (integrable_map_measure cA.measurable.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [right]
    exact cf_int β cA
  refine ⟨E, measurableSet_lt cJ.measurable measurable_const, ?_, ?_⟩
  · have m := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := J)
      (Eventually.of_forall (fun q => add_nonneg (a0 q.1) (a0 q.2))) (il.add ir) B
    have eq : Eᶜ = {q | B ≤ J q} := by ext; simp [E, not_lt]
    rw [eq]
    refine m.trans ?_
    change (∫ q, (A ∘ Prod.fst) q + (A ∘ Prod.snd) q ∂μ) ≤ _
    rw [integral_add il ir]
    change ((∫ q, A q.1 ∂μ) + ∫ q, A q.2 ∂μ) ≤ _
    rw [← integral_map measurable_fst.aemeasurable cA.measurable.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable cA.measurable.aestronglyMeasurable, left, right]
    linarith only [mean]
  · intro q hq
    obtain ⟨t, h⟩ := bound q.1 q.2
    exact ⟨t, h.trans (le_of_lt hq)⟩


private theorem thermal_wilson_law_eq (β : ℝ) :
    YM.Wilson.law SUtwo n β = wmeas β := by
  ext S hS
  unfold YM.Wilson.law wmeas
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS,withDensity_apply _ hS]
  rw [← lintegral_const_mul _ ((measurable_bare β).ennreal_ofReal) (μ := (prior SUtwo n).restrict S)]
  apply lintegral_congr
  intro U
  unfold YM.Wilson.weight
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (partition_pos β).le), div_eq_inv_mul]

private theorem return_face_price_from_free_links {c : Side} (g : Ratio c n) (p : Face (Per n))
    (free : ∀ k : Fin 4, flink p k ∉ Set.range (returnFirstLink g))
    (U : Config SUtwo n) :
    SUtwo.price (faceValue ((wilsonReturnFibreChart g).symm (1,(wilsonReturnFibreChart g U).2)) p) =
      SUtwo.price (faceValue U p) := by
  rw [price_fq,price_fq]
  congr 2
  apply fq_congr
  intro k
  let e : ReturnFibreLink g := ⟨flink p k, free k⟩
  have h := (wilson_return_fibre_reconstruction g 1 (wilsonReturnFibreChart g U).2).2 e
  rw [wilson_return_fibre_chart_apply] at h
  exact h

private theorem face_chord_sq_at_identity (z : SUtwo.El) :
    ‖(lift z : ℍ[ℝ]) - 1‖^2 = 2*SUtwo.price z := by
  rw [norm_sub_one_sq _ (lift_norm z)]
  have hp := Bridge.price_Φ (lift z)
  rw [Φ_lift] at hp
  linarith only [hp]

set_option maxHeartbeats 1000000 in
/-- Build the rotation from actual fine plaquette readings in the retained
fibre. The low-cost set is measured in the original Wilson law. -/
theorem wilson_native_thermal_return_rotation {c : Side} (g : Ratio c n)
    (hn : 2 ≤ n.val) {β B : ℝ} (hβ : 1 ≤ β) (B0 : 0 < B)
    (marks : Finset (Edge (Site c))) (face : Edge (Site c) → Face (Per n))
    (free : ∀ e ∈ marks, ∀ k : Fin 4, flink (face e) k ∉ Set.range (returnFirstLink g)) :
    let read := fun U : Config SUtwo n => (wilsonReturnFibreChart g U).2
    let μ := (YM.Wilson.law SUtwo n β).map read
    ∃ (E : Set (ReturnFibre g)) (R : ReturnFibre g → Config SUtwo c), MeasurableSet E ∧
      Measurable R ∧
      B * μ.real Eᶜ ≤ 2*(marks.card : ℝ)*thermalPlaquetteBudget n β ∧
      (∀ F ∈ E, ∀ e ∈ marks, R F e = faceValue ((wilsonReturnFibreChart g).symm (1,F)) (face e)) ∧
      (∀ F, β * (∑ e : Edge (Site c), ‖(lift (R F e) : ℍ[ℝ])-1‖^2) ≤ B) ∧
      ENNReal.ofReal (Real.exp (-(384*B))/2) * μ E ≤
        ((wilsonReturnPivotPair g R β).map (read ∘ Prod.fst)) E := by
  classical
  intro read μ
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  let L := YM.Wilson.law SUtwo n β
  let X := fun F : ReturnFibre g => (wilsonReturnFibreChart g).symm (1,F)
  let F₀ := fun F : ReturnFibre g => 2*β * ∑ e ∈ marks, SUtwo.price (faceValue (X F) (face e))
  let E := {F | F₀ F ≤ B}
  let raw (F : ReturnFibre g) (e : Edge (Site c)) :=
    if e ∈ marks then faceValue (X F) (face e) else 1
  let R := E.piecewise raw (fun _ => 1)
  have Xm : Measurable X := (wilsonReturnFibreChart g).symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  have readM : Measurable read := (wilsonReturnFibreChart g).measurable.snd
  have Fc : ∀ e, Continuous (fun U : Config SUtwo n => SUtwo.price (faceValue U (face e))) :=
    fun e => face_cont (face e)
  have Fm : Measurable F₀ := measurable_const.mul
    (Finset.measurable_sum _ fun e _ => (Fc e).measurable.comp Xm)
  have Em : MeasurableSet E := measurableSet_le Fm measurable_const
  have Rm : Measurable R := by
    apply Measurable.piecewise Em _ measurable_const
    apply measurable_pi_lambda
    intro e
    by_cases he : e ∈ marks
    · have h : Continuous (fun U : Config SUtwo n => faceValue U (face e)) :=
        continuous_travel (G := SUtwo) _ _
      simp only [raw,if_pos he]
      change Measurable ((fun U : Config SUtwo n => faceValue U (face e)) ∘ X)
      exact h.measurable.comp Xm
    · simpa only [raw,if_neg he] using (measurable_const (a := (1:SUtwo.El)) :
        Measurable (fun _ : ReturnFibre g => (1:SUtwo.El)))
  have cap (F) : β * (∑ e : Edge (Site c), ‖(lift (R F e) : ℍ[ℝ])-1‖^2) ≤ B := by
    by_cases hF : F ∈ E
    · have rp : R F = raw F := Set.piecewise_eq_of_mem E raw _ hF
      rw [rp]
      have er (e) : ‖(lift (raw F e) : ℍ[ℝ])-1‖^2 =
          if e ∈ marks then 2*SUtwo.price (faceValue (X F) (face e)) else 0 := by
        by_cases he : e ∈ marks
        · simp only [raw,if_pos he,face_chord_sq_at_identity]
        · simp only [raw,if_neg he,lift_one,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      simp_rw [er]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      exact (show β * (2 * ∑ e ∈ marks, SUtwo.price (faceValue (X F) (face e))) ≤ B by
        rw [← mul_assoc, mul_comm β 2]; exact hF)
    · rw [show R F = 1 from Set.piecewise_eq_of_notMem E raw _ hF]
      simp [lift_one,B0.le]
  let V := fun U : Config SUtwo n => ∑ e ∈ marks, SUtwo.price (faceValue U (face e))
  have eq (U : Config SUtwo n) : F₀ (read U) = 2*β * V U := by
    change 2*β * (∑ e ∈ marks, SUtwo.price (faceValue (X (read U)) (face e))) =
      2*β * (∑ e ∈ marks, SUtwo.price (faceValue U (face e)))
    exact congrArg (fun z : ℝ => 2*β*z)
      (Finset.sum_congr rfl fun e he => return_face_price_from_free_links g (face e) (free e he) U)
  have Fi : Integrable F₀ μ := by
    apply (integrable_map_measure Fm.aestronglyMeasurable readM.aemeasurable).mpr
    have cont : Continuous (fun U => 2*β * V U) :=
      continuous_const.mul (continuous_finsetSum _ fun e _ => Fc e)
    have eq' : F₀ ∘ read = fun U => 2*β * V U := funext eq
    rw [eq']
    exact YM.Wilson.continuous_integrable β cont
  have avg : (∫ F, F₀ F ∂μ) ≤ 2*(marks.card : ℝ)*thermalPlaquetteBudget n β := by
    change (∫ F, F₀ F ∂L.map read) ≤ _
    rw [integral_map readM.aemeasurable Fm.aestronglyMeasurable]
    simp_rw [eq]
    rw [integral_const_mul]
    unfold V
    rw [integral_finsetSum marks (fun e _ => YM.Wilson.continuous_integrable β (Fc e))]
    change (2*β) * (∑ e ∈ marks, ∫ U, SUtwo.price (faceValue U (face e)) ∂L) ≤ _
    have law : L = wmeas β := thermal_wilson_law_eq β
    rw [law,Finset.mul_sum]
    calc
      _ ≤ ∑ _e ∈ marks, 2 * thermalPlaquetteBudget n β :=
        Finset.sum_le_sum fun e _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (wilson_plaquette_thermal_moment hn hβ (face e))
            (by norm_num)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have F0 (F) : 0 ≤ F₀ F := by
    unfold F₀
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro e _
    have q := face_chord_sq_at_identity (faceValue (X F) (face e))
    linarith only [q,sq_nonneg ‖(lift (faceValue (X F) (face e)) : ℍ[ℝ])-1‖]
  have tail : B * μ.real Eᶜ ≤ 2*(marks.card : ℝ)*thermalPlaquetteBudget n β := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := F₀)
      (Eventually.of_forall F0) Fi B
    have sub : Eᶜ ⊆ {F | B ≤ F₀ F} := by
      intro F hF
      change ¬ F₀ F ≤ B at hF
      exact (lt_of_not_ge hF).le
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) B0.le).trans (h.trans avg)
  refine ⟨E,R,Em,Rm,tail,?_,cap,?_⟩
  · intro F hF e he
    simp only [R,Set.piecewise_eq_of_mem E raw _ hF,raw,if_pos he,X]
  · have h := (wilson_return_pivot_pair_fibre_minorization g R Rm hβ0 cap).1 E
    rw [Measure.smul_apply,smul_eq_mul] at h
    exact h


/-- At least half the native fibre law supplies actual plaquettes
when the budget is twice the total thermal mean bound. The resulting
paired mass pays its cutoff-independent fraction on that same set. -/
theorem wilson_thermal_return_has_matched_mass {c : Side} (g : Ratio c n)
    (hn : 2 ≤ n.val) {β B : ℝ} (hβ : 1 ≤ β) (B0 : 0 < B)
    (marks : Finset (Edge (Site c))) (face : Edge (Site c) → Face (Per n))
    (free : ∀ e ∈ marks, ∀ k : Fin 4, flink (face e) k ∉ Set.range (returnFirstLink g))
    (enough : 4*(marks.card : ℝ)*thermalPlaquetteBudget n β ≤ B) :
    let read := fun U : Config SUtwo n => (wilsonReturnFibreChart g U).2
    let μ := (YM.Wilson.law SUtwo n β).map read
    ∃ (E : Set (ReturnFibre g)) (R : ReturnFibre g → Config SUtwo c), MeasurableSet E ∧
      Measurable R ∧ (1/2 : ℝ≥0∞) ≤ μ E ∧
      (∀ F ∈ E, ∀ e ∈ marks, R F e = faceValue ((wilsonReturnFibreChart g).symm (1,F)) (face e)) ∧
      (∀ F, β * (∑ e : Edge (Site c), ‖(lift (R F e) : ℍ[ℝ])-1‖^2) ≤ B) ∧
      ENNReal.ofReal (Real.exp (-(384*B))/4) ≤
        ((wilsonReturnPivotPair g R β).map (read ∘ Prod.fst)) E := by
  intro read μ
  have readM : Measurable read := (wilsonReturnFibreChart g).measurable.snd
  let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map readM.aemeasurable
  obtain ⟨E,R,Em,Rm,tail,reads,cap,paid⟩ :=
    wilson_native_thermal_return_rotation g hn hβ B0 marks face free
  have tail' : B * (1 - μ.real E) ≤ B/2 := by
    rw [← probReal_compl_eq_one_sub Em]
    exact tail.trans (by linarith only [enough])
  have half : (1/2 : ℝ) ≤ μ.real E := by
    have h : B * (1 - μ.real E) ≤ B * (1/2) := tail'.trans_eq (by ring)
    have hh := le_of_mul_le_mul_left h B0
    linarith only [hh]
  have hhalf : ENNReal.ofReal (1/2) ≤ μ E := by
    have h := ENNReal.ofReal_le_ofReal half
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have HH : (1/2 : ℝ≥0∞) ≤ μ E := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using hhalf
  refine ⟨E,R,Em,Rm,HH,reads,cap,?_⟩
  refine le_trans ?_ paid
  have hs := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-(384*B))/2))) hhalf
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (by norm_num)),
    show Real.exp (-(384*B))/2 * (1/2) = Real.exp (-(384*B))/4 by ring] at hs
  exact hs


/-- A fine plaquette offset in a transverse residue class has no
pivot links. Every coarse vertex supplies such a plaquette under
genuine subdivision. -/
def freeReturnPlaquette {c : Side} (g : Ratio c n) (x : Site c) : Face (Per n) :=
  (g.embed x + step 2, ⟨(0,1),by decide⟩)

theorem free_return_plaquette_reads_fibre {c : Side} (g : Ratio c n)
    (fine : 2 ≤ g.count.val) (x : Site c) (k : Fin 4) :
    flink (freeReturnPlaquette g x) k ∉ Set.range (returnFirstLink g) := by
  let p := freeReturnPlaquette g x
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  have res (i : Axis) : g.residue (step i : Site n) = step i := by
    rw [← wrap_step n,g.residue_wrap,wrap_step]
  have i₀ : g.residue p.1 2 = 1 := by
    change g.residue (g.embed x + step 2) 2 = 1
    rw [map_add, g.residue_embed, zero_add,res]
    simp [step_apply]
  have i₁ : g.residue (p.1 + step p.2.val.1) 2 = 1 := by
    rw [map_add,Pi.add_apply,i₀,res]
    change (1 : Per g.count) + (step 0 : Site g.count) 2 = 1
    simp [step_apply]
  have i₂ : g.residue (p.1 + step p.2.val.2) 2 = 1 := by
    rw [map_add,Pi.add_apply,i₀,res]
    change (1 : Per g.count) + (step 1 : Site g.count) 2 = 1
    simp [step_apply]
  have v : g.residue (flink p k).1 2 = 1 := by
    fin_cases k
    · exact h₀ ▸ i₀
    · exact h₁ ▸ i₁
    · exact h₂ ▸ i₂
    · exact h₃ ▸ i₀
  rintro ⟨e,he⟩
  have h := congrArg (fun E : Edge (Site n) => g.residue E.1 2) he
  change g.residue (g.embed e.1) 2 = g.residue (flink p k).1 2 at h
  rw [g.residue_embed,Pi.zero_apply,v] at h
  have n0 : (1 : Per g.count).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have z := congrArg ZMod.val h
  rw [ZMod.val_zero,n0] at z
  omega

/-- Concrete native thermal rotations exist at every genuine cubic
refinement. Their plaquettes are read one fine step from the
associated coarse vertices, using only the unchanged links. -/
theorem wilson_thermal_return_from_transverse_plaquettes {c : Side} (g : Ratio c n)
    (fine : 2 ≤ g.count.val) (hn : 2 ≤ n.val) {β B : ℝ} (hβ : 1 ≤ β) (B0 : 0 < B)
    (marks : Finset (Edge (Site c))) (enough : 4*(marks.card : ℝ)*thermalPlaquetteBudget n β ≤ B) :
    let read := fun U : Config SUtwo n => (wilsonReturnFibreChart g U).2
    let μ := (YM.Wilson.law SUtwo n β).map read
    ∃ (E : Set (ReturnFibre g)) (R : ReturnFibre g → Config SUtwo c), MeasurableSet E ∧
      Measurable R ∧ (1/2 : ℝ≥0∞) ≤ μ E ∧
      (∀ F ∈ E, ∀ e ∈ marks, R F e =
        faceValue ((wilsonReturnFibreChart g).symm (1,F)) (freeReturnPlaquette g e.1)) ∧
      (∀ F, β * (∑ e : Edge (Site c), ‖(lift (R F e) : ℍ[ℝ])-1‖^2) ≤ B) ∧
      ENNReal.ofReal (Real.exp (-(384*B))/4) ≤
        ((wilsonReturnPivotPair g R β).map (read ∘ Prod.fst)) E :=
  wilson_thermal_return_has_matched_mass g hn hβ B0 marks (fun e => freeReturnPlaquette g e.1)
    (fun e _ k => free_return_plaquette_reads_fibre g fine e.1 k) enough


/-- One plaquette has a uniform thermal budget while the coupling
grows at most as the number of sites. -/
theorem thermal_plaquette_budget_le_constant {β : ℝ} (hβ : 1 ≤ β)
    (growth : β ≤ (n.val : ℝ)^4) :
    thermalPlaquetteBudget n β ≤ 2*(4*Real.log 128 + 96 + 4*(Real.log (8*Real.pi) + 3/2)) := by
  have βp : 0 < β := zero_lt_one.trans_le hβ
  have center : 0 < 8 * Real.pi := by positivity
  have L0 : 0 ≤ Real.log (8*Real.pi) :=
    Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have N1 : (1:ℝ) ≤ (n.val:ℝ)^4 := hβ.trans growth
  have N0 : 0 < (n.val:ℝ)^4 := zero_lt_one.trans_le N1
  have logBound : Real.log (8*Real.pi*β*Real.sqrt β) ≤ Real.log (8*Real.pi) + (3/2)*β := by
    rw [Real.log_mul (mul_pos center βp).ne' (Real.sqrt_pos.mpr βp).ne',
      Real.log_mul center.ne' βp.ne', Real.log_sqrt βp.le]
    linarith only [Real.log_le_sub_one_of_pos βp]
  have bound : Real.log (8*Real.pi*β*Real.sqrt β) / (n.val:ℝ)^4 ≤
      Real.log (8*Real.pi) + 3/2 := by
    apply (div_le_iff₀ N0).2
    have a : Real.log (8*Real.pi) ≤ Real.log (8*Real.pi)*(n.val:ℝ)^4 :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left N1 L0
    have b := mul_le_mul_of_nonneg_left growth (by norm_num : (0:ℝ) ≤ 3/2)
    nlinarith only [logBound,a,b]
  unfold thermalPlaquetteBudget
  rw [mul_div_assoc]
  linarith only [bound]

/-- At fixed coarse marks, a positive amount of native paired mass
is available uniformly over genuine fine subdivisions. -/
theorem wilson_thermal_return_uniform_matched_mass {c : Side} (g : Ratio c n)
    (fine : 2 ≤ g.count.val) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (growth : β ≤ (n.val : ℝ)^4) (marks : Finset (Edge (Site c))) :
    let B := 1 + 8*(marks.card : ℝ)*(4*Real.log 128 + 96 + 4*(Real.log (8*Real.pi) + 3/2))
    let read := fun U : Config SUtwo n => (wilsonReturnFibreChart g U).2
    let μ := (YM.Wilson.law SUtwo n β).map read
    ∃ (E : Set (ReturnFibre g)) (R : ReturnFibre g → Config SUtwo c), MeasurableSet E ∧
      Measurable R ∧ (1/2 : ℝ≥0∞) ≤ μ E ∧
      (∀ F ∈ E, ∀ e ∈ marks, R F e =
        faceValue ((wilsonReturnFibreChart g).symm (1,F)) (freeReturnPlaquette g e.1)) ∧
      (∀ F, β * (∑ e : Edge (Site c), ‖(lift (R F e) : ℍ[ℝ])-1‖^2) ≤ B) ∧
      ENNReal.ofReal (Real.exp (-(384*B))/4) ≤
        ((wilsonReturnPivotPair g R β).map (read ∘ Prod.fst)) E := by
  intro B read μ
  have a : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  have b : 0 ≤ Real.log (8*Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have B0 : 0 < B := by unfold B; positivity
  have enough : 4*(marks.card : ℝ)*thermalPlaquetteBudget n β ≤ B := by
    have h := mul_le_mul_of_nonneg_left (thermal_plaquette_budget_le_constant hβ growth)
      (by positivity : 0 ≤ 4*(marks.card : ℝ))
    unfold B
    linarith only [h]
  exact wilson_thermal_return_from_transverse_plaquettes g fine hn hβ B0 marks enough

theorem wilson_slot_scaled_moment (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (r : ℝ) (b : Site n) (s : Slot) :
    (∫ U : Config SUtwo n, ‖r • s.eval (expandAt b U)‖^2 ∂wmeas β) ≤
      2*(r^2/β)*thermalPlaquetteBudget n β := by
  let p : Face (Per n) := (wrap n s.offset+b,s.plaq)
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have point (U : Config SUtwo n) :
      ‖r • s.eval (expandAt b U)‖^2 ≤ (2*r^2) * SUtwo.price (faceValue U p) := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold Slot.eval
    rw [SUtwo.norm_adjoint,show faceValue (expandAt b U) (s.offset,s.plaq) = faceValue U p from
      travel_at b U s.offset _]
    have ht := pow_le_pow_left₀ (norm_nonneg _) (SUtwo.curvature_norm (faceValue U p)) 2
    rw [SUtwo.chord_price] at ht
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg r)).trans_eq (by ring)
  have cf : Continuous (fun U : Config SUtwo n => ‖r • s.eval (expandAt b U)‖^2) := by
    have h : Continuous (fun U : Config SUtwo n => expandAt b U) := by
      apply continuous_pi
      intro e
      exact continuous_apply (wrap n e.1+b,e.2)
    exact ((((Slot.cont (G := SUtwo) s).comp h).const_smul r).norm).pow 2
  have h := integral_mono (cf_int β cf) (cf_int β ((face_cont p).const_mul (2*r^2))) point
  rw [integral_const_mul] at h
  refine h.trans ?_
  have e := wilson_plaquette_thermal_moment hn hβ p
  have e' : (∫ U, SUtwo.price (faceValue U p) ∂wmeas β) ≤ thermalPlaquetteBudget n β / β :=
    (le_div_iff₀ hβ0).mpr (by simpa only [mul_comm] using e)
  exact (mul_le_mul_of_nonneg_left e' (by positivity)).trans_eq (by ring)

private theorem weighted_sq_sum {I : Type*} (S : Finset I)
    (w x : I → ℝ) (w0 : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * x i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * (x i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*x i)
  have e (i : I) : Real.sqrt (w i) * (Real.sqrt (w i)*x i) = w i*x i := by
    rw [← mul_assoc, Real.mul_self_sqrt (w0 i)]
  simp_rw [e,mul_pow,Real.sq_sqrt (w0 _)] at h
  exact h

private theorem weighted_series_sq_moment {I Ω V : Type*} [Countable I]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : I → ℝ) (ha : Summable (fun i => |a i|))
    (f : I → Ω → V) (cf : ∀ i, Continuous (f i)) {B M : ℝ} (_B0 : 0 ≤ B)
    (cap : ∀ i x, ‖f i x‖ ≤ B) (moment : ∀ i, (∫ x, ‖f i x‖^2 ∂μ) ≤ M) :
    (∫ x, ‖∑' i, a i • f i x‖^2 ∂μ) ≤ ((∑' i, |a i|)^2)*M := by
  let w := fun i => |a i|
  let P := ∑' i, w i
  let F := fun x => ∑' i, a i • f i x
  let g := fun i x => w i * ‖f i x‖^2
  let G := fun x => ∑' i, g i x
  have cw (i : I) : 0 ≤ w i := abs_nonneg _
  have P0 : 0 ≤ P := tsum_nonneg cw
  have fg (i : I) : Continuous (g i) := ((cf i).norm.pow 2).const_mul _
  have g0 (i : I) (x : Ω) : 0 ≤ g i x := mul_nonneg (cw i) (sq_nonneg _)
  have gB (i : I) (x : Ω) : ‖g i x‖ ≤ w i * B^2 := by
    rw [Real.norm_of_nonneg (g0 i x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap i x) 2) (cw i)
  have cb (i : I) (x : Ω) : ‖a i • f i x‖ ≤ w i * B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cap i x) (cw i)
  have Fc : Continuous F := continuous_tsum (fun i => (cf i).const_smul _) (ha.mul_right B) cb
  have Gc : Continuous G := continuous_tsum fg (ha.mul_right (B^2)) gB
  have int (h : Ω → ℝ) (ch : Continuous h) : Integrable h μ :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (x : Ω) : ‖F x‖^2 ≤ P*G x := by
    let v := fun i => a i • f i x
    have H : HasSum v (F x) := ((ha.mul_right B).of_norm_bounded (fun i => cb i x)).hasSum
    have hG : HasSum (fun i => g i x) (G x) :=
      ((ha.mul_right (B^2)).of_norm_bounded (fun i => gB i x)).hasSum
    have Ht : Tendsto (fun s : Finset I => ∑ i ∈ s, w i) atTop (𝓝 P) := ha.hasSum
    have It : Tendsto (fun s : Finset I => ∑ i ∈ s, g i x) atTop (𝓝 (G x)) := hG
    exact le_of_tendsto_of_tendsto' (H.norm.pow 2) (Ht.mul It) (fun s => by
      have hs : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, w i * ‖f i x‖ := by
        have hh := norm_sum_le s v
        simpa only [v,w,norm_smul,Real.norm_eq_abs] using hh
      exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
        (weighted_sq_sum s w (fun i => ‖f i x‖) cw))
  have eq : ∫ x, G x ∂μ = ∑' i, ∫ x, g i x ∂μ := by
    apply (integral_tsum_of_summable_integral_norm (fun i => int _ (fg i)) ?_).symm
    refine (ha.mul_right (B^2)).of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) ?_
    intro i
    have le := integral_mono (int _ (fg i).norm) (integrable_const (w i*B^2)) (gB i)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using le
  have bound : (∫ x, G x ∂μ) ≤ P*M := by
    rw [eq, ← tsum_mul_right]
    have sumInt : Summable (fun i => ∫ x, g i x ∂μ) := by
      refine (ha.mul_right (B^2)).of_nonneg_of_le (fun i => integral_nonneg (g0 i)) ?_
      intro i
      have le := integral_mono (int _ (fg i)) (integrable_const (w i*B^2))
        (fun x => (le_abs_self _).trans (gB i x))
      simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using le
    exact sumInt.tsum_le_tsum (fun i => by
      unfold g
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment i) (cw i)) (ha.mul_right M)
  calc
    _ ≤ ∫ x, P*G x ∂μ := integral_mono (int _ (Fc.norm.pow 2)) (int _ (Gc.const_mul _)) point
    _ ≤ P*(P*M) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left bound P0
    _ = _ := by unfold P w; ring

/-- Truncating the transported field at a finite path window is
uniform in the native Wilson thermal second moment. The factor
`r²/β` keeps the actual normalization visible. -/
theorem wilson_scaled_field_tail_moment (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (r : ℝ) (b : Site n) (a : Slot → ℝ) {σ C : ℝ} (σ0 : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ*s.length)) C)
    (m : ℕ) (S : Finset Slot) (cover : ∀ s, s ∉ S → m ≤ s.length) :
    (∫ U : Config SUtwo n,
      ‖r • (wilsonContinuumRow a (expandAt b U) -
        ∑ s ∈ S, a s • s.eval (expandAt b U))‖^2 ∂wmeas β) ≤
      (C*Real.exp (-σ*m))^2 * (2*(r^2/β)*thermalPlaquetteBudget n β) := by
  classical
  let : Fintype Step := Fintype.ofInjective (fun d : Step => (d.dir,d.neg))
    (by rintro ⟨i,b⟩ ⟨j,c⟩ h; cases h; rfl)
  let : Countable Slot :=
    (show Function.Injective (fun s : Slot => (s.walk,s.plaq)) from
      by rintro ⟨w,p⟩ ⟨v,q⟩ h; cases h; rfl).countable
  let I := {s : Slot // s ∉ S}
  let f := fun (s : I) (U : Config SUtwo n) => r • s.val.eval (expandAt b U)
  let B := 2*|r|
  let M := 2*(r^2/β)*thermalPlaquetteBudget n β
  have b0 : 0 < β := zero_lt_one.trans_le hβ
  have M0 : 0 ≤ M := by
    have h := wilson_slot_scaled_moment hn hβ r b ⟨[],PlaqAxes.ordered 0 1 (by decide)⟩
    exact (integral_nonneg (fun _ => sq_nonneg _)).trans h
  have ta : Summable (fun s => |a s|) :=
    H.2.1.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))
  have ka : Summable (fun s : I => |a s.val|) := ta.comp_injective Subtype.coe_injective
  have dw : ∀ (s : I) (U : Config SUtwo n), ‖f s U‖ ≤ B := by
    intro s U
    unfold f B
    rw [norm_smul,Real.norm_eq_abs,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (s.val.eval_norm _) (abs_nonneg _)
  have Cexp : 0 ≤ C*Real.exp (-σ*m) :=
    mul_nonneg ((tsum_nonneg H.1).trans H.2.2) (Real.exp_nonneg _)
  have bounded : (∑' s : I, |a s.val|) ≤ C*Real.exp (-σ*m) := by
    let w := fun s : Slot => |a s| * Real.exp (σ*s.length)
    calc
      _ ≤ ∑' s : I, Real.exp (-σ*m)*w s.val :=
        ka.tsum_le_tsum (fun s => by
          unfold w
          rw [mul_left_comm,← Real.exp_add]
          have le : (m:ℝ) ≤ s.val.length := by exact_mod_cast cover _ s.property
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by
            linarith only [mul_le_mul_of_nonneg_left le σ0])))
          ((H.2.1.comp_injective Subtype.coe_injective).mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left,mul_comm C]
        exact mul_le_mul_of_nonneg_left
          ((Summable.tsum_subtype_le w {s | s ∉ S} H.1 H.2.1).trans H.2.2)
          (Real.exp_nonneg _)
  have ex : Continuous (fun U : Config SUtwo n => expandAt b U) := by
    apply continuous_pi
    intro e
    exact continuous_apply (wrap n e.1+b,e.2)
  have cp (s : I) : Continuous (f s) := ((Slot.cont s.val).comp ex).const_smul r
  let _ : IsProbabilityMeasure (wmeas (n := n) β) := wmeas_prob β
  have h := weighted_series_sq_moment (wmeas β) (fun s : I => a s.val) ka f cp
    (by unfold B; positivity) dw (fun s => wilson_slot_scaled_moment hn hβ r b s.val)
  have sum (U : Config SUtwo n) :
      (∑' s : I, a s.val • f s U) =
        r • (wilsonContinuumRow a (expandAt b U) - ∑ s ∈ S, a s • s.eval (expandAt b U)) := by
    have sa : Summable (fun s => a s • s.eval (expandAt b U)) :=
      (ta.mul_right 2).of_norm_bounded (fun s => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (s.eval_norm _) (abs_nonneg _))
    have e := sa.sum_add_tsum_subtype_compl S
    have tail : (∑' s : I, a s.val • s.val.eval (expandAt b U)) =
        wilsonContinuumRow a (expandAt b U) - ∑ s ∈ S, a s • s.eval (expandAt b U) := by
      change _ = (∑' s, a s • s.eval (expandAt b U)) - _
      rw [← e, add_sub_cancel_left]
    calc
      _ = ∑' s : I, r • (a s.val • s.val.eval (expandAt b U)) :=
        tsum_congr fun s => smul_comm (a s.val) r _
      _ = r • (∑' s : I, a s.val • s.val.eval (expandAt b U)) := tsum_const_smul'' _
      _ = _ := by rw [tail]
  simp_rw [sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tsum_nonneg fun _ => abs_nonneg _) bounded 2) M0)

/-- Running-normalized Gram disagreement for the two transported
plaquette loops. For each pair of slot indices it uses precisely the
two individual traces and the trace of their concatenation. -/
def wilson_scaled_gram_loss (μ : Measure (Config SUtwo n × Config SUtwo n))
    (r : ℝ) (b : Site n) (s t : Slot) : ℝ :=
  let g := fun U : Config SUtwo n =>
    scaledTraceGram r (travel U b (transportedPlaquetteLoop s))
      (travel U b (transportedPlaquetteLoop t))
  ∫ q, |g q.1 - g q.2| ∂μ

private theorem scaled_trace_gram_cont (r : ℝ) :
    Continuous (fun p : SUtwo.El × SUtwo.El => scaledTraceGram r p.1 p.2) := by
  have c : Continuous wilsonHalfTrace :=
    Quaternion.continuous_re.comp (continuous_subtype_val.comp lift_cont)
  unfold scaledTraceGram
  exact (((c.comp continuous_fst).mul (c.comp continuous_snd)).sub
    (c.comp (continuous_fst.mul continuous_snd))).const_mul _

private theorem scaled_gram_data_cont (r : ℝ) (b : Site n) (s t : Slot) :
    Continuous (fun U : Config SUtwo n => scaledTraceGram r
      (travel U b (transportedPlaquetteLoop s)) (travel U b (transportedPlaquetteLoop t))) :=
  (scaled_trace_gram_cont r).comp
    ((continuous_travel _ _).prodMk (continuous_travel _ _))


private theorem adjoint_inner (Q : SUtwo.El) (x y : SUtwo.Color) :
    inner ℝ (SUtwo.adjoint Q x) (SUtwo.adjoint Q y) = inner ℝ x y := by
  have h := norm_add_sq_real (SUtwo.adjoint Q x) (SUtwo.adjoint Q y)
  rw [← map_add, SUtwo.norm_adjoint, SUtwo.norm_adjoint, SUtwo.norm_adjoint, norm_add_sq_real] at h
  linarith only [h]

/-- The normalized signed slot discrepancy in a common base frame. -/
def wilson_scaled_signed_slot_loss (μ : Measure (Config SUtwo n × Config SUtwo n))
    (r : ℝ) (b : Site n) (frame : Config SUtwo n × Config SUtwo n → SUtwo.El)
    (s : Slot) : ℝ :=
  ∫ q, ‖r • s.eval (expandAt b q.1) -
    SUtwo.adjoint (frame q) (r • s.eval (expandAt b q.2))‖^2 ∂μ

private theorem paired_inner_difference_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y u v : V) {h : ℝ} (h0 : 0 < h) :
    |inner ℝ x y-inner ℝ u v| ≤
      (‖x-u‖^2+‖y-v‖^2)/(2*h) + (h/2)*(‖y‖^2+‖u‖^2) := by
  have he : inner ℝ x y-inner ℝ u v =
      inner ℝ (x-u) y+inner ℝ u (y-v) := by rw [inner_sub_left,inner_sub_right]; ring
  rw [he]
  calc
    _ ≤ |inner ℝ (x-u) y| + |inner ℝ u (y-v)| := abs_add_le _ _
    _ ≤ ‖x-u‖*‖y‖ + ‖y-v‖*‖u‖ := by
      rw [mul_comm ‖y-v‖]
      exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ _ := by
      have e₁ : ‖x-u‖*‖y‖ ≤ (‖x-u‖^2+(h*‖y‖)^2)/(2*h) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (‖x-u‖-h*‖y‖)])
      have e₂ : ‖y-v‖*‖u‖ ≤ (‖y-v‖^2+(h*‖u‖)^2)/(2*h) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (‖y-v‖-h*‖u‖)])
      exact (add_le_add e₁ e₂).trans_eq (by field_simp; ring)

/-- A shared-frame comparison of the original transported
plaquettes pays the normalized trace Gram losses. -/
theorem wilson_scaled_gram_loss_le_signed_slots (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (b : Site n)
    (μ : Measure (Config SUtwo n × Config SUtwo n)) [IsFiniteMeasure μ]
    (left : μ.map Prod.fst ≤ wmeas β) (right : μ.map Prod.snd ≤ wmeas β)
    (frame : Config SUtwo n × Config SUtwo n → SUtwo.El) (cf : Continuous frame)
    (s t : Slot) {h : ℝ} (h0 : 0 < h) :
    wilson_scaled_gram_loss μ r b s t ≤
      (wilson_scaled_signed_slot_loss μ r b frame s + wilson_scaled_signed_slot_loss μ r b frame t)/(2*h) +
      h*(2*(r^2/β)*thermalPlaquetteBudget n β) := by
  let X := Config SUtwo n
  let F := fun (s : Slot) (U : X) => r • s.eval (expandAt b U)
  let U := fun s (q : X × X) => F s q.1
  let V := fun s (q : X × X) => SUtwo.adjoint (frame q) (F s q.2)
  let D := fun s (q : X × X) => ‖U s q-V s q‖^2
  let M := 2*(r^2/β)*thermalPlaquetteBudget n β
  have extc : Continuous (fun U : X => expandAt b U) := by
    apply continuous_pi
    intro e
    exact continuous_apply (wrap n e.1+b,e.2)
  have fc (s : Slot) : Continuous (F s) := ((Slot.cont s).comp extc).const_smul r
  have uc (s : Slot) : Continuous (U s) := (fc s).comp continuous_fst
  have vc (s : Slot) : Continuous (V s) := by
    have m := (SUtwo.continuous_mat.comp cf)
    have col : Continuous (fun q : X × X => SUtwo.colorMat (F s q.2)) :=
      SUtwo.colorMat.continuous_of_finiteDimensional.comp ((fc s).comp continuous_snd)
    change Continuous (fun q => SUtwo.projectColor
      (SUtwo.mat (frame q) * SUtwo.colorMat (F s q.2) * star (SUtwo.mat (frame q))))
    exact SUtwo.projectColor.continuous_of_finiteDimensional.comp ((m.mul col).mul m.star)
  have dc (s : Slot) : Continuous (D s) := (((uc s).sub (vc s)).norm).pow 2
  have point (q : X × X) :
      |scaledTraceGram r (travel q.1 b (transportedPlaquetteLoop s)) (travel q.1 b (transportedPlaquetteLoop t)) -
       scaledTraceGram r (travel q.2 b (transportedPlaquetteLoop s)) (travel q.2 b (transportedPlaquetteLoop t))| ≤
      (D s q+D t q)/(2*h)+(h/2)*(‖U t q‖^2+‖V s q‖^2) := by
    rw [transported_slot_gram_at_site,transported_slot_gram_at_site]
    change |inner ℝ (U s q) (U t q)-inner ℝ (F s q.2) (F t q.2)| ≤ _
    rw [← adjoint_inner (frame q) (F s q.2) (F t q.2)]
    exact paired_inner_difference_le _ _ _ _ h0
  have int (g : X × X → ℝ) (hc : Continuous g) : Integrable g μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ma : (∫ q, ‖U t q‖^2 ∂μ) ≤ M := by
    change (∫ q, ‖F t q.1‖^2 ∂μ) ≤ _
    rw [← integral_map_of_stronglyMeasurable (μ := μ) measurable_fst
      (show StronglyMeasurable (fun x : X => ‖F t x‖^2) from ((fc t).norm.pow 2).stronglyMeasurable)]
    exact (integral_mono_measure left (Eventually.of_forall fun _ => sq_nonneg _) (cf_int β ((fc t).norm.pow 2))).trans
      (wilson_slot_scaled_moment hn hβ r b t)
  have mb : (∫ q, ‖V s q‖^2 ∂μ) ≤ M := by
    simp_rw [V,SUtwo.norm_adjoint]
    rw [← integral_map_of_stronglyMeasurable (μ := μ) measurable_snd
      (show StronglyMeasurable (fun x : X => ‖F s x‖^2) from ((fc s).norm.pow 2).stronglyMeasurable)]
    exact (integral_mono_measure right (Eventually.of_forall fun _ => sq_nonneg _) (cf_int β ((fc s).norm.pow 2))).trans
      (wilson_slot_scaled_moment hn hβ r b s)
  have lC := ((scaled_gram_data_cont r b s t).comp continuous_fst).sub
    ((scaled_gram_data_cont r b s t).comp continuous_snd)
  have first := int _ ((dc s).add (dc t))
  have second := int _ (((uc t).norm.pow 2).add ((vc s).norm.pow 2))
  have cmp := integral_mono (int _ lC.abs)
    ((first.div_const (2*h)).add (second.const_mul (h/2))) point
  change wilson_scaled_gram_loss μ r b s t ≤
    ∫ q, (D s q+D t q)/(2*h)+(h/2)*(‖U t q‖^2+‖V s q‖^2) ∂μ at cmp
  rw [integral_add (f := fun q => (D s q+D t q)/(2*h))
    (g := fun q => (h/2)*(‖U t q‖^2+‖V s q‖^2))
      (first.div_const _) (second.const_mul _), integral_div, integral_const_mul,
    integral_add (f := D s) (g := D t) (int _ (dc s)) (int _ (dc t)),
    integral_add (f := fun q => ‖U t q‖^2) (g := fun q => ‖V s q‖^2)
      (int _ ((uc t).norm.pow 2)) (int _ ((vc s).norm.pow 2))] at cmp
  refine cmp.trans ?_
  have bnd := mul_le_mul_of_nonneg_left (add_le_add ma mb) (by positivity : 0 ≤ h/2)
  change _ ≤ ((∫ q, D s q ∂μ)+(∫ q, D t q ∂μ))/(2*h)+h*M
  linarith only [bnd]

private theorem square_norm_difference_le_energy_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ |x^2-y^2| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h 2))]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h 2))]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)]

private theorem wilson_scaled_finite_field_pointwise (r : ℝ) (b : Site n)
    (a : Slot → ℝ) (S : Finset Slot) (U V : Config SUtwo n) :
    let g := fun W : Config SUtwo n => fun s t => scaledTraceGram r
      (travel W b (transportedPlaquetteLoop s)) (travel W b (transportedPlaquetteLoop t))
    (‖r • (∑ s ∈ S, a s • s.eval (expandAt b U))‖ -
      ‖r • (∑ s ∈ S, a s • s.eval (expandAt b V))‖)^2 ≤
        ∑ s ∈ S, ∑ t ∈ S, |a s * a t| * |g U s t - g V s t| := by
  intro g
  refine (square_norm_difference_le_energy_difference (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [wilson_finite_field_trace_gram,wilson_finite_field_trace_gram,← Finset.sum_sub_distrib]
  have e (s : Slot) : ((∑ t ∈ S, a s*a t*g U s t) - ∑ t ∈ S, a s*a t*g V s t) =
      ∑ t ∈ S, a s*a t*(g U s t-g V s t) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change |∑ s ∈ S, ((∑ t ∈ S, a s*a t*g U s t) - ∑ t ∈ S, a s*a t*g V s t)| ≤ _
  simp_rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  exact abs_mul _ _

private theorem norm_comparison_sq_bound {V : Type*} [NormedAddCommGroup V] (x y u v : V) :
    (‖x‖-‖y‖)^2 ≤ 3*(‖x-u‖^2 + ‖y-v‖^2 + (‖u‖-‖v‖)^2) := by
  let z := ‖x-u‖
  let w := ‖y-v‖
  let d := |‖u‖-‖v‖|
  have tri : |‖x‖-‖y‖| ≤ z+d+w := by
    have e₁ : |‖x‖ - ‖u‖| ≤ z := abs_norm_sub_norm_le _ _
    have e₂ : |‖v‖ - ‖y‖| ≤ w := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    have hmid : |‖u‖ - ‖y‖| ≤ d+w :=
      (abs_sub_le (‖u‖) (‖v‖) (‖y‖)).trans (add_le_add le_rfl e₂)
    exact (abs_sub_le (‖x‖) (‖u‖) (‖y‖)).trans
      ((add_le_add e₁ hmid).trans_eq (by ring))
  have sc : (z+d+w)^2 ≤ 3*(z^2+w^2+d^2) := by
    nlinarith only [sq_nonneg (z-d),sq_nonneg (z-w),sq_nonneg (d-w)]
  rw [← sq_abs (‖x‖-‖y‖)]
  refine (pow_le_pow_left₀ (abs_nonneg _) tri 2).trans (sc.trans_eq ?_)
  unfold d
  rw [sq_abs]

private theorem integrated_norm_comparison {X V : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup V]
    (μ : Measure (X × X)) [IsFiniteMeasure μ] {A K : X → V}
    (Ac : Continuous A) (Kc : Continuous K) :
    (∫ q, (‖A q.1‖-‖A q.2‖)^2 ∂μ) ≤
      3*((∫ q, ‖A q.1-K q.1‖^2 ∂μ)+(∫ q, ‖A q.2-K q.2‖^2 ∂μ)+
        ∫ q, (‖K q.1‖-‖K q.2‖)^2 ∂μ) := by
  let E := fun v => ‖A v-K v‖^2
  let L := fun q : X × X => (‖K q.1‖-‖K q.2‖)^2
  have Ec : Continuous E := (Ac.sub Kc).norm.pow 2
  have Lc : Continuous L := (((Kc.norm).comp continuous_fst).sub
    ((Kc.norm).comp continuous_snd)).pow 2
  have int (f : X × X → ℝ) (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ q, (‖A q.1‖-‖A q.2‖)^2 ∂μ) ≤ ∫ q, 3*(E q.1+E q.2+L q) ∂μ :=
    integral_mono (int _ (((Ac.norm.comp continuous_fst).sub
      (Ac.norm.comp continuous_snd)).pow 2))
      (int _ ((((Ec.comp continuous_fst).add (Ec.comp continuous_snd)).add Lc).const_mul 3))
      (fun q => norm_comparison_sq_bound (A q.1) (A q.2) (K q.1) (K q.2))
  have il : Integrable (fun q : X × X => E q.1) μ := int _ (Ec.comp continuous_fst)
  have ir : Integrable (fun q : X × X => E q.2) μ := int _ (Ec.comp continuous_snd)
  have both : Integrable (fun q : X × X => E q.1+E q.2) μ := il.add ir
  rw [integral_const_mul, integral_add both (int _ Lc), integral_add il ir] at e
  exact e

set_option maxHeartbeats 600000 in
/-- A paired Wilson history at a running scale is observed by the
scaled Gram losses in a finite slot window. The omitted part is
paid in the original Gibbs marginals by the thermal second moment. -/
theorem wilson_scaled_field_loss_le_trace_gram (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (r : ℝ) (b : Site n)
    (μ : Measure (Config SUtwo n × Config SUtwo n)) [IsFiniteMeasure μ]
    (left : μ.map Prod.fst ≤ wmeas β) (right : μ.map Prod.snd ≤ wmeas β)
    (a : Slot → ℝ) {σ C : ℝ} (σ0 : 0 ≤ σ)
    (H : SumBudget (fun s => |a s| * Real.exp (σ*s.length)) C)
    (m : ℕ) (S : Finset Slot) (cover : ∀ s, s ∉ S → m ≤ s.length) :
    (∫ q, (‖r • wilsonContinuumRow a (expandAt b q.1)‖ -
      ‖r • wilsonContinuumRow a (expandAt b q.2)‖)^2 ∂μ) ≤
      6 * (C*Real.exp (-σ*m))^2 * (2*(r^2/β)*thermalPlaquetteBudget n β) +
        3*C^2 * ∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss μ r b s t := by
  let X := Config SUtwo n
  let A := fun U : X => r • wilsonContinuumRow a (expandAt b U)
  let K := fun U : X => r • (∑ s ∈ S, a s • s.eval (expandAt b U))
  let E := fun U : X => ‖A U-K U‖^2
  let L := fun q : X × X => (‖K q.1‖-‖K q.2‖)^2
  let M := (C*Real.exp (-σ*m))^2 * (2*(r^2/β)*thermalPlaquetteBudget n β)
  have Xc : Continuous (fun U : X => expandAt b U) := by
    apply continuous_pi
    intro e
    exact continuous_apply (wrap n e.1+b,e.2)
  have Ac : Continuous A :=
    ((wilson_continuum_row_continuous (G := SUtwo) a σ0 H).comp Xc).const_smul r
  have Kc : Continuous K := (continuous_finsetSum S fun s _ =>
    ((Slot.cont s).comp Xc).const_smul (a s)).const_smul r
  have Ec : Continuous E := (Ac.sub Kc).norm.pow 2
  have Lc : Continuous L := (((Kc.norm).comp continuous_fst).sub
    ((Kc.norm).comp continuous_snd)).pow 2
  have pull : (∫ U, E U ∂wmeas β) ≤ M := by
    unfold E A K M
    simp_rw [← smul_sub]
    exact wilson_scaled_field_tail_moment hn hβ r b a σ0 H m S cover
  have Ltail : (∫ q : X × X, E q.1 ∂μ) ≤ M := by
    rw [← integral_map_of_stronglyMeasurable measurable_fst Ec.stronglyMeasurable]
    exact (integral_mono_measure left (Eventually.of_forall fun _ => sq_nonneg _) (cf_int β Ec)).trans pull
  have Rtail : (∫ q : X × X, E q.2 ∂μ) ≤ M := by
    rw [← integral_map_of_stronglyMeasurable measurable_snd Ec.stronglyMeasurable]
    exact (integral_mono_measure right (Eventually.of_forall fun _ => sq_nonneg _) (cf_int β Ec)).trans pull
  have int (h : X × X → ℝ) (hc : Continuous h) : Integrable h μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g := fun s t U => scaledTraceGram r
    (travel U b (transportedPlaquetteLoop s)) (travel U b (transportedPlaquetteLoop t))
  let G := fun s t (q : X × X) => |g s t q.1 - g s t q.2|
  have gc (s t : Slot) : Continuous (G s t) :=
    (((scaled_gram_data_cont r b s t).comp continuous_fst).sub
      ((scaled_gram_data_cont r b s t).comp continuous_snd)).abs
  have C0 : 0 ≤ C := (tsum_nonneg H.1).trans H.2.2
  have aC (s : Slot) : |a s| ≤ C :=
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))).trans
      ((H.2.1.le_tsum s (fun i _ => H.1 i)).trans H.2.2)
  have Lshort : (∫ q, L q ∂μ) ≤ C^2*∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss μ r b s t := by
    have point (q : X × X) : L q ≤ C^2*∑ s ∈ S, ∑ t ∈ S, G s t q := by
      refine (wilson_scaled_finite_field_pointwise r b a S q.1 q.2).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [abs_mul,pow_two]
      exact mul_le_mul (aC s) (aC t) (abs_nonneg _) C0
    have gcSum : Continuous (fun q => ∑ s ∈ S, ∑ t ∈ S, G s t q) :=
      continuous_finsetSum S fun s _ => continuous_finsetSum S fun t _ => gc s t
    have e := integral_mono (int _ Lc) (int _ (gcSum.const_mul (C^2))) point
    rw [integral_const_mul,
      integral_finsetSum (f := fun s q => ∑ t ∈ S, G s t q) S
        (fun s _ => int _ (continuous_finsetSum S fun t _ => gc s t))] at e
    have eq (s : Slot) :
        (∫ q, ∑ t ∈ S, G s t q ∂μ) = ∑ t ∈ S, ∫ q, G s t q ∂μ :=
      integral_finsetSum (f := fun t q => G s t q) S (fun t _ => int _ (gc s t))
    have sumEq : (∑ s ∈ S, ∫ q, ∑ t ∈ S, G s t q ∂μ) =
        ∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss μ r b s t :=
      Finset.sum_congr rfl fun s _ => eq s
    exact e.trans_eq (congrArg (fun y : ℝ => C^2*y) sumEq)
  have e := integrated_norm_comparison μ Ac Kc
  change (∫ q, (‖A q.1‖-‖A q.2‖)^2 ∂μ) ≤
    3*((∫ q, E q.1 ∂μ)+(∫ q, E q.2 ∂μ)+∫ q, L q ∂μ) at e
  refine e.trans ?_
  calc
    _ ≤ 3*(M+M+C^2*∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss μ r b s t) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add Ltail Rtail) Lshort) (by norm_num)
    _ = _ := by unfold M; ring


/-- When the native thermal second moment is bounded at the chosen
running normalization, silence of every fixed trace Gram coefficient
forces silence of the transported field at that normalization. -/
theorem wilson_scaled_field_tendsto_of_trace_gram {J : Type*} (l : Filter J)
    (n : J → Side) (β r : J → ℝ) (b : ∀ j, Site (n j))
    (μ : ∀ j, Measure (Config SUtwo (n j) × Config SUtwo (n j)))
    [∀ j, IsFiniteMeasure (μ j)]
    (left : ∀ j, (μ j).map Prod.fst ≤ wmeas (β j))
    (right : ∀ j, (μ j).map Prod.snd ≤ wmeas (β j))
    {σ C M : ℝ} (σ0 : 0 < σ) (M0 : 0 ≤ M)
    (a : J → Slot → ℝ)
    (budget : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ*s.length)) C)
    (thermal : ∀ᶠ j in l, 2 ≤ (n j).val ∧ 1 ≤ β j ∧
      2*((r j)^2/(β j))*thermalPlaquetteBudget (n j) (β j) ≤ M)
    (silent : ∀ s t, Tendsto (fun j => wilson_scaled_gram_loss (μ j) (r j) (b j) s t) l (𝓝 0)) :
    Tendsto (fun j => ∫ q,
      (‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.1)‖ -
        ‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.2)‖)^2 ∂μ j) l (𝓝 0) := by
  classical
  let F := fun j => ∫ q,
    (‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.1)‖ -
      ‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.2)‖)^2 ∂μ j
  change Tendsto F l (𝓝 0)
  apply tendsto_order.mpr
  refine ⟨fun ε hh => Eventually.of_forall fun j =>
    hh.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε e0
  obtain ⟨m,hm⟩ := exists_nat_gt (12*C^2*M/(σ*ε))
  let S := (wilson_continuum_slots_finite m).toFinset
  have cover (s : Slot) (hs : s ∉ S) : m ≤ s.length := by
    have h : ¬ s.length ≤ m := by simpa [S] using hs
    omega
  have cap : 6*(C*Real.exp (-σ*m))^2*M < ε/2 := by
    have h := (div_lt_iff₀ (mul_pos σ0 e0)).mp hm
    have z := Real.add_one_le_exp (σ*m)
    have h' : 12*C^2*M < ε * Real.exp (σ*m) := by
      linarith only [h,mul_le_mul_of_nonneg_left (show σ*m ≤ Real.exp (σ*m) by linarith only [z]) e0.le]
    have e : Real.exp (-σ*m) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ0.le) (Nat.cast_nonneg _))
    have e' : Real.exp (-σ*m)^2 ≤ Real.exp (-σ*m) := by
      rw [pow_two]
      exact mul_le_of_le_one_left (Real.exp_pos _).le e
    calc
      _ = 6*C^2*M * Real.exp (-σ*m)^2 := by ring
      _ ≤ 6*C^2*M * Real.exp (-σ*m) :=
        mul_le_mul_of_nonneg_left e' (by positivity)
      _ < _ := by
        rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
        exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith only [h'])
  have recover : Tendsto (fun j => 3*C^2 * ∑ s ∈ S, ∑ t ∈ S,
      wilson_scaled_gram_loss (μ j) (r j) (b j) s t) l (𝓝 0) := by
    have h := tendsto_finsetSum S (fun s _ => tendsto_finsetSum S (fun t _ => silent s t))
    simpa using h.const_mul (3*C^2)
  filter_upwards [budget, thermal, recover (gt_mem_nhds (show 0 < ε/2 by positivity))]
    with j hj ht hp
  change 3*C^2 * (∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss (μ j) (r j) (b j) s t) < ε/2 at hp
  have h := wilson_scaled_field_loss_le_trace_gram ht.1 ht.2.1 (r j) (b j) (μ j)
    (left j) (right j) (a j) σ0.le hj m S cover
  have hM := mul_le_mul_of_nonneg_left ht.2.2
    (show 0 ≤ 6*(C*Real.exp (-σ*m))^2 by positivity)
  have bound : F j ≤ 6*(C*Real.exp (-σ*m))^2*M +
      3*C^2 * ∑ s ∈ S, ∑ t ∈ S, wilson_scaled_gram_loss (μ j) (r j) (b j) s t :=
    h.trans (add_le_add hM le_rfl)
  linarith only [bound,cap,hp]

/-- A distinction persisting at the running normalization has a
fixed pair of Wilson slots whose normalized trace Gram difference
has a nonzero mean along a subnet. -/
theorem wilson_scaled_survival_has_trace_gram {J : Type*} (l : Filter J)
    (n : J → Side) (β r : J → ℝ) (b : ∀ j, Site (n j))
    (μ : ∀ j, Measure (Config SUtwo (n j) × Config SUtwo (n j)))
    [∀ j, IsFiniteMeasure (μ j)]
    (left : ∀ j, (μ j).map Prod.fst ≤ wmeas (β j))
    (right : ∀ j, (μ j).map Prod.snd ≤ wmeas (β j))
    {σ C M : ℝ} (σ0 : 0 < σ) (M0 : 0 ≤ M)
    (a : J → Slot → ℝ)
    (budget : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ*s.length)) C)
    (thermal : ∀ᶠ j in l, 2 ≤ (n j).val ∧ 1 ≤ β j ∧
      2*((r j)^2/(β j))*thermalPlaquetteBudget (n j) (β j) ≤ M)
    (persist : ¬ Tendsto (fun j => ∫ q,
      (‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.1)‖ -
        ‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.2)‖)^2 ∂μ j) l (𝓝 0)) :
    ∃ s t : Slot, ∃ d > 0, ∃ᶠ j in l, d ≤ wilson_scaled_gram_loss (μ j) (r j) (b j) s t := by
  classical
  by_contra noWitness
  apply persist
  apply wilson_scaled_field_tendsto_of_trace_gram l n β r b μ left right σ0 M0 a budget thermal
  intro s t
  apply tendsto_order.mpr
  refine ⟨fun d hd => Eventually.of_forall fun j => hd.trans_le
    (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro d hd
  exact (not_frequently.mp (fun h => noWitness ⟨s,t,d,hd,h⟩)).mono
    (fun _ hj => lt_of_not_ge hj)


/-- At the running normalization, a surviving field has a fixed
transported signed plaquette whose discrepancy persists in the
chosen common root frames. The frames can vary with both histories
at every cutoff. -/
theorem wilson_scaled_survival_has_signed_slot {J : Type*} (l : Filter J)
    (n : J → Side) (β r : J → ℝ) (b : ∀ j, Site (n j))
    (μ : ∀ j, Measure (Config SUtwo (n j) × Config SUtwo (n j)))
    [∀ j, IsFiniteMeasure (μ j)]
    (left : ∀ j, (μ j).map Prod.fst ≤ wmeas (β j))
    (right : ∀ j, (μ j).map Prod.snd ≤ wmeas (β j))
    (frame : ∀ j, Config SUtwo (n j) × Config SUtwo (n j) → SUtwo.El)
    (cf : ∀ j, Continuous (frame j))
    {σ C M : ℝ} (σ0 : 0 < σ) (M0 : 0 ≤ M)
    (a : J → Slot → ℝ)
    (budget : ∀ᶠ j in l, SumBudget (fun s => |a j s| * Real.exp (σ*s.length)) C)
    (thermal : ∀ᶠ j in l, 2 ≤ (n j).val ∧ 1 ≤ β j ∧
      2*((r j)^2/(β j))*thermalPlaquetteBudget (n j) (β j) ≤ M)
    (persist : ¬ Tendsto (fun j => ∫ q,
      (‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.1)‖ -
        ‖(r j) • wilsonContinuumRow (a j) (expandAt (b j) q.2)‖)^2 ∂μ j) l (𝓝 0)) :
    ∃ s : Slot, ∃ d > 0, ∃ᶠ j in l, d ≤ wilson_scaled_signed_slot_loss (μ j) (r j) (b j) (frame j) s := by
  classical
  by_contra noWitness
  let D := fun s j => wilson_scaled_signed_slot_loss (μ j) (r j) (b j) (frame j) s
  have zero (s : Slot) : Tendsto (D s) l (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun ε h => Eventually.of_forall fun j =>
      h.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
    intro ε h
    exact (not_frequently.mp (fun hh => noWitness ⟨s,ε,h,hh⟩)).mono (fun _ x => lt_of_not_ge x)
  apply persist
  apply wilson_scaled_field_tendsto_of_trace_gram l n β r b μ left right σ0 M0 a budget thermal
  intro s t
  apply tendsto_order.mpr
  refine ⟨fun ε h => Eventually.of_forall fun j =>
    h.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε hε
  let h := ε/(2*(1+M))
  have h0 : 0 < h := div_pos hε (by positivity)
  have small : h*M < ε/2 := by
    unfold h
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hε])
  have near : Tendsto (fun j => (D s j+D t j)/(2*h)) l (𝓝 0) := by
    simpa using ((zero s).add (zero t)).div_const (2*h)
  filter_upwards [thermal,near (gt_mem_nhds (show 0 < ε/2 by positivity))] with j ht hh
  have g := wilson_scaled_gram_loss_le_signed_slots ht.1 ht.2.1 (r j) (b j) (μ j)
    (left j) (right j) (frame j) (cf j) s t h0
  change wilson_scaled_gram_loss (μ j) (r j) (b j) s t ≤
    (D s j+D t j)/(2*h)+h*(2*((r j)^2/(β j))*thermalPlaquetteBudget (n j) (β j)) at g
  have Γ := mul_le_mul_of_nonneg_left ht.2.2 h0.le
  change (D s j+D t j)/(2*h) < ε/2 at hh
  linarith only [g,Γ,hh,small]


end
end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumSharedReturn

/-! Apply the bounded Pisot prefix width before squaring Wilson
discrepancies. There is one square per paid occurrence of the rail,
so the thermal estimate uses the physical clock. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators ENNReal Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

private def railCoverField (t : Cover) (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :
    CoverConfig SUtwo :=
  fun e => stationaryHistoryTorusField z.1 z.2 (exchangeTorusSite n (t+e.1),e.2)

private def railCellPrice (t : Cover) (c : Cover × Step × Step)
    (z : PairedHistory N a n) : ℝ :=
  SUtwo.price (travel (railCoverField t (pairedHistoryFirst z)) c.1
    (signedReturnPlaquette c.2.1 c.2.2)) +
  SUtwo.price (travel (railCoverField t (pairedHistorySecond z)) c.1
    (signedReturnPlaquette c.2.1 c.2.2))

private theorem rail_cell_price_thermal (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (t : Cover) (c : Cover × Step × Step)
    (recorded : (exchangeTorusSite n (t+signedPlaquetteCorner c.1 c.2.1 c.2.2) a).val < N ∧
      (exchangeTorusSite n (t+signedPlaquetteCorner c.1 c.2.1 c.2.2) a).val+1 < n.val) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    Integrable (railCellPrice t c) μ ∧
      β*(∫ z,railCellPrice t c z ∂μ) ≤ 8*wilsonVacuumLocalThermalConstant a := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let x := signedPlaquetteCorner c.1 c.2.1 c.2.2
  let b := exchangeTorusSite n (t+x)
  let s := square c.2.1.dir c.2.2.dir
  let p (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :=
    SUtwo.price (travel (stationaryHistoryTorusField z.1 z.2) b s)
  have read (z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :
      SUtwo.price (travel (railCoverField t z) c.1 (signedReturnPlaquette c.2.1 c.2.2)) = p z := by
    rw [signed_plaquette_price]
    unfold p railCoverField
    have h := cover_travel_shift (fun e => stationaryHistoryTorusField z.1 z.2
      (exchangeTorusSite n e.1,e.2)) t x s
    change travel (railCoverField t z) x s = _ at h
    rw [exchange_torus_travel] at h
    exact congrArg SUtwo.price h
  have eq (z : PairedHistory N a n) : railCellPrice t c z =
      p (pairedHistoryFirst z)+p (pairedHistorySecond z) := by
    unfold railCellPrice
    rw [read,read]
  have ct : Continuous (fun z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
      travel (stationaryHistoryTorusField z.1 z.2) b s) :=
    (continuous_travel s b).comp continuous_stationary_history_torus_field
  have pc : Continuous p := SUtwo.continuous_price.comp ct
  have pb : BM p := ⟨pc.measurable,2,fun z => by
    change |SUtwo.price _| ≤ 2
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2⟩
  refine ⟨?_,?_⟩
  · rw [show railCellPrice t c = (fun z => p (pairedHistoryFirst z)+p (pairedHistorySecond z)) from funext eq]
    exact ((Replica.bm_comp pb measurable_paired_history_first).int (μ := μ)).add
      (Replica.bm_comp pb measurable_paired_history_second).int
  · have paid := wilson_stationary_return_thermal_of_receipts (a := a) (N := N) hn hβ b s
      (fun _ => 1) (BM.const 1) (fun _ => le_rfl)
      [(b,c.2.1.dir,c.2.2.dir)] (fun y hy => by
        have e := List.mem_singleton.mp hy
        rw [e]
        exact recorded)
      (fun U => by simp [s])
    simpa only [eq,p,one_mul,List.length_singleton,Nat.cast_one,one_pow,mul_one] using paid

private theorem rail_receipt_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (t : Cover) (L : List (Cover × Step × Step))
    (recorded : ∀ c ∈ L,
      let p := exchangeTorusSite n (t+signedPlaquetteCorner c.1 c.2.1 c.2.2)
      (p a).val < N ∧ (p a).val+1 < n.val) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    Integrable (fun z => (L.map fun c => railCellPrice t c z).sum) μ ∧
      β*(∫ z,(L.map fun c => railCellPrice t c z).sum ∂μ) ≤
        8*wilsonVacuumLocalThermalConstant a*(L.length:ℝ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨x,b⟩ := ih (fun c hc => recorded c (List.mem_cons_of_mem _ hc))
    obtain ⟨p,cost⟩ := rail_cell_price_thermal hn hβ t c (recorded c (by simp))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine ⟨p.add x,?_⟩
    rw [integral_add p x,mul_add]
    linarith only [b,cost]

private theorem chord_sum_sq {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map f).sum^2 ≤ (L.length:ℝ)*(L.map (fun i => (f i)^2)).sum := by
  have listed (g : ι → ℝ) : (∑ j : Fin L.length,g L[j]) = (L.map g).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map L g
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin L.length => f L[j])
  rwa [listed f,listed (fun i => (f i)^2),Finset.card_univ,Fintype.card_fin] at h

/-- Paired lower-rail reads in their common reference frame. -/
def railHeldChordSq (t b : Cover) (w v : List Axis) (i : Fin w.length)
    (z : PairedHistory N a n) : ℝ :=
  let edge := ((exchangeOccurrence b v i).2,(exchangeOccurrence b v i).1)
  let U := railCoverField t (pairedHistoryFirst z)
  let V := railCoverField t (pairedHistorySecond z)
  (returnChord (Lattice.gauge (wilsonStripFrame U b w) U edge)
    (Lattice.gauge (wilsonStripFrame V b w) V edge))^2

theorem rail_held_chord_sq_continuous (t b : Cover) (w v : List Axis) (i : Fin w.length) :
    Continuous (railHeldChordSq (a := a) (n := n) (N := N) t b w v i) := by
  let edge := ((exchangeOccurrence b v i).2,(exchangeOccurrence b v i).1)
  have field : Continuous (railCoverField (a := a) (n := n) (N := N) t) := by
    apply continuous_pi
    intro e
    exact (continuous_apply (exchangeTorusSite n (t+e.1),e.2)).comp
      continuous_stationary_history_torus_field
  have frame (x : Cover) : Continuous (fun U : CoverConfig SUtwo => wilsonStripFrame U b w x) := by
    unfold wilsonStripFrame
    exact (continuous_travel _ _).mul (continuous_travel _ _)
  have g : Continuous (fun U : CoverConfig SUtwo => Lattice.gauge (wilsonStripFrame U b w) U edge) :=
    ((frame edge.1).mul (continuous_apply edge)).mul ((frame (edge.1+step edge.2)).inv)
  have l : Continuous (fun U => (Orient.lift (Lattice.gauge (wilsonStripFrame U b w) U edge) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp g
  have p : Continuous (pairedHistoryFirst : PairedHistory N a n → _) :=
    continuous_fst.fst.prodMk
      (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).fst)
  have q : Continuous (pairedHistorySecond : PairedHistory N a n → _) :=
    continuous_fst.snd.prodMk
      (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).snd)
  unfold railHeldChordSq returnChord
  exact ((l.comp (field.comp p)).sub (l.comp (field.comp q))).norm.pow 2

set_option maxHeartbeats 1000000 in
private theorem rail_held_chord_thermal (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (t b : Cover) (w v : List Axis) (i : Fin w.length) (L : List (Cover × Step × Step))
    (pay : ∀ U : CoverConfig SUtwo,
      returnChord (Lattice.gauge (wilsonStripFrame U b w) U
        ((exchangeOccurrence b v i).2,(exchangeOccurrence b v i).1)) 1 ≤
        (L.map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum)
    (recorded : ∀ c ∈ L,
      let p := exchangeTorusSite n (t+signedPlaquetteCorner c.1 c.2.1 c.2.2)
      (p a).val < N ∧ (p a).val+1 < n.val) :
    β*(∫ z,railHeldChordSq (a := a) (n := n) (N := N) t b w v i z
      ∂wilsonStationaryPairPathLaw β N) ≤
      32*(L.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  obtain ⟨ib,payL⟩ := rail_receipt_mean hn hβ t L recorded
  have pt (z : PairedHistory N a n) : railHeldChordSq t b w v i z ≤
      4*(L.length:ℝ)*(L.map fun c => railCellPrice t c z).sum := by
    let U := railCoverField t (pairedHistoryFirst z)
    let V := railCoverField t (pairedHistorySecond z)
    let edge := ((exchangeOccurrence b v i).2,(exchangeOccurrence b v i).1)
    let x := Lattice.gauge (wilsonStripFrame U b w) U edge
    let y := Lattice.gauge (wilsonStripFrame V b w) V edge
    let l (c : Cover × Step × Step) := returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1
    let r (c : Cover × Step × Step) := returnChord (travel V c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1
    have lp : returnChord x 1 ≤ (L.map l).sum := pay U
    have rp : returnChord 1 y ≤ (L.map r).sum := by
      rw [returnChord_symm 1 y]
      exact pay V
    have tri := (returnChord_triangle x 1 y).trans (add_le_add lp rp)
    rw [← List.sum_map_add] at tri
    have h := (pow_le_pow_left₀ (show 0 ≤ returnChord x y from norm_nonneg _) tri 2).trans
      (chord_sum_sq L (fun c => l c+r c))
    have point (c : Cover × Step × Step) : (l c+r c)^2 ≤ 4*railCellPrice t c z := by
      have l2 : (l c)^2 = 2*SUtwo.price (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) :=
        return_chord_identity_sq _
      have r2 : (r c)^2 = 2*SUtwo.price (travel V c.1 (signedReturnPlaquette c.2.1 c.2.2)) :=
        return_chord_identity_sq _
      unfold railCellPrice
      nlinarith only [l2,r2,sq_nonneg (l c-r c)]
    have s := List.sum_le_sum (fun c (_ : c ∈ L) => point c)
    rw [List.sum_map_mul_left] at s
    exact h.trans ((mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)).trans_eq (by ring))
  have h := integral_mono_of_nonneg (μ := μ) (Eventually.of_forall fun z => by
    unfold railHeldChordSq
    positivity) (ib.const_mul (4*(L.length:ℝ))) (Eventually.of_forall pt)
  rw [integral_const_mul] at h
  have q := mul_le_mul_of_nonneg_left h (zero_le_one.trans hβ)
  have bound := mul_le_mul_of_nonneg_left payL (show 0 ≤ 4*(L.length:ℝ) by positivity)
  linarith only [q,bound]

set_option maxHeartbeats 1550000 in
/-- For the same two balanced return words at both ends, the native
slow energy of the common-gauge comparison rails vanishes in
physical time. The argument pays each short unmatched cell separately
before adding occurrences. -/
theorem pisot_shared_rail_physical_slow_energy (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v)
    (a : Axis) :
    ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let p := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ size : ℕ, ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
        4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
        ∀ (endIndex : Bool) {β : ℝ}, 1 ≤ β →
        let t := returnWindowShift a size gap endIndex
        β*(∑ j : Fin w.length, ∫ z,railHeldChordSq (a := a) (n := nf) (N := Nf) t c w p j z
          ∂wilsonStationaryPairPathLaw β Nf)/lambda^m ≤
          32*(D:ℝ)^2*wilsonVacuumLocalThermalConstant a*ε := by
  classical
  obtain ⟨D,bound⟩ := pisot_refined_exchange_local_gauge_receipts sigma pisot irreducible lengths u v b balanced
  refine ⟨D,fun ε ε0 => ?_⟩
  obtain ⟨K,levels⟩ := bound ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w p c
  obtain ⟨cells,count,len,pay⟩ := levels m hm
  let support := Finset.univ.biUnion fun j : Fin w.length =>
    ((cells j).map (fun c => signedPlaquetteCorner c.1 c.2.1 c.2.2)).toFinset
  let size := support.sup fun x => (x a).natAbs
  refine ⟨size,fun gap nf Nf cutoff history endIndex β hβ => ?_⟩
  intro t
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let q := fun j : Fin w.length => exchangeOccurrence c w j ≠ exchangeOccurrence c p j
  let H := 32*(D:ℝ)^2*wilsonVacuumLocalThermalConstant a
  have H0 : 0 ≤ H := by
    have K0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
      unfold wilsonVacuumLocalThermalConstant
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    dsimp [H]
    positivity
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have each (j : Fin w.length) :
      β*(∫ z,railHeldChordSq (a := a) (n := nf) (N := Nf) t c w p j z ∂μ) ≤
        if q j then H else 0 := by
    have recorded (r : Cover × Step × Step) (hr : r ∈ cells j) :
        let x := signedPlaquetteCorner r.1 r.2.1 r.2.2
        (exchangeTorusSite nf (t+x) a).val < Nf ∧
        (exchangeTorusSite nf (t+x) a).val+1 < nf.val := by
      intro x
      have xv : x ∈ support := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        List.mem_toFinset.mpr (List.mem_map_of_mem hr)⟩
      have cap := (return_window_recorded a endIndex x
        (Finset.le_sup (f := fun x : Cover => (x a).natAbs) xv) nf cutoff).2
      change (exchangeTorusSite nf (t+x) a).val ≤ returnWindowStart size gap endIndex+2*size at cap
      have h : returnWindowStart size gap endIndex ≤ 2*size+gap+3 := by
        unfold returnWindowStart
        split_ifs <;> omega
      omega
    have pq := rail_held_chord_thermal (a := a) (N := Nf) (by omega : 2 ≤ nf.val) hβ
      t c w p j (cells j) (fun U => (pay U j).2) recorded
    have matchLen : (cells j).length ≤ if q j then D else 0 := len j
    by_cases h : q j
    · have len' : ((cells j).length:ℝ) ≤ D := by
        exact_mod_cast (show (cells j).length ≤ D by simpa only [if_pos h] using matchLen)
      rw [if_pos h]
      exact pq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) len' 2) (by norm_num)) C0)
    · have zero : (cells j).length = 0 :=
        Nat.eq_zero_of_le_zero (by simpa only [if_neg h] using matchLen)
      rw [zero,Nat.cast_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul] at pq
      simpa only [if_neg h] using pq
  have scale : 0 < lambda^m := pow_pos (zero_lt_one.trans pisot.2.1) m
  apply (div_le_iff₀ scale).mpr
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin w.length, if q j then H else 0 := Finset.sum_le_sum fun j _ => each j
    _ = ((Finset.univ.filter q).card:ℝ)*H := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ (ε*lambda^m)*H := mul_le_mul_of_nonneg_right count H0
    _ = _ := by dsimp [H]; ring

end

end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumEndReturnThermal

/-! Two occurrences of one finite return family on the original
stationary Wilson history. Both use the same ordered fillings at
each refinement and have separate recorded time windows. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal Quaternion

noncomputable section

def returnWindowStart (size gap : ℕ) (endIndex : Bool) : ℕ :=
  if endIndex then 2*size+gap+3 else 1

def returnWindowShift (a : Axis) (size gap : ℕ) (endIndex : Bool) : Cover :=
  fun i => if i = a then (size + returnWindowStart size gap endIndex : ℕ) else 0

theorem return_window_recorded (a : Axis) {size gap : ℕ}
    (endIndex : Bool) (x : Cover) (cap : (x a).natAbs ≤ size)
    (nf : Side) (volume : 4*size+gap+4 < nf.val) :
    let start := returnWindowStart size gap endIndex
    let read := (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val
    start ≤ read ∧ read ≤ start+2*size := by
  intro start read
  let v : ℤ := (size:ℤ)+start+x a
  have lo : (start:ℤ) ≤ v := by dsimp [v]; omega
  have hi : v ≤ (start:ℤ)+2*size := by dsimp [v]; omega
  have pos : 0 ≤ v := by omega
  have bound : v.toNat < nf.val := by
    have hs : start ≤ 2*size+gap+3 := by
      dsimp only [start,returnWindowStart]
      split_ifs <;> omega
    omega
  have addr : exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a = (v.toNat : Per nf) := by
    have hv : (v:Per nf) = (v.toNat:Per nf) := by rw [← Int.cast_natCast,Int.toNat_of_nonneg pos]
    rw [← hv]
    simp [exchangeTorusSite,returnWindowShift,v,start,Pi.add_apply,Nat.cast_add,Int.cast_add,add_assoc]
  change start ≤ (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val ∧
    (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val ≤ start+2*size
  rw [addr,ZMod.val_natCast_of_lt bound]
  omega

set_option maxHeartbeats 1400000 in
/-- A fixed finite family of closed returns supplies both actual
end charts, at every refinement. The gap can be prescribed in fine
ticks. The ordered words and every filling occurrence are shared
by translation, and the bound uses the original stationary law. -/
theorem pisot_shared_return_charts (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) :
    ∃ k : ℕ, 0 < k ∧ ∀ {J : Type} [Fintype J] (b : J → Cover) (word : J → Walk),
      (∀ j, stop (b j) (word j) = b j) → ∃ C : J → ℕ, ∀ m : ℕ,
        ∃ (size : ℕ) (cells : J → List (Cover × Axis × Axis)),
          (∀ j, (cells j).length ≤ (C j:ℝ)*lambda^m*(1/2)^(m/k)) ∧
          ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
            4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
            ∀ (endIndex : Bool) (j : J),
            let shift := returnWindowShift a size gap endIndex
            let start := returnWindowStart size gap endIndex
            let root := exchangeTorusSite nf (shift+(sigma.mat^m).mulVec (b j))
            let path := refineReturnWalk (substitutionReturnPath sigma m) (word j)
            let mapped := (cells j).map (fun c => (exchangeTorusSite nf (shift+c.1),c.2.1,c.2.2))
            stop root path = root ∧
            (∀ e ∈ returnReadLinks root path, start ≤ (e.1 a).val ∧ (e.1 a).val ≤ start+2*size) ∧
            (∀ c ∈ mapped, start ≤ (c.1 a).val ∧ (c.1 a).val ≤ start+2*size) ∧
            ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W → (∀ z, W z ≤ 1) →
            let V (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) := stationaryHistoryTorusField z.1 z.2
            β*(∫ z : PairedHistory Nf a nf, W z *
              (SUtwo.price (travel (V (pairedHistoryFirst z)) root path) +
               SUtwo.price (travel (V (pairedHistorySecond z)) root path))
              ∂wilsonStationaryPairPathLaw β Nf)/lambda^(2*m) ≤
              8*((C j:ℝ)*(1/2)^(m/k))^2*wilsonVacuumLocalThermalConstant a := by
  classical
  obtain ⟨k,k0,receipts⟩ := pisot_geometric_return_receipts sigma pisot irreducible lengths
  refine ⟨k,k0,fun {J} _ b word closed => ?_⟩
  choose C fill using fun j => receipts (b j) (word j) (closed j)
  refine ⟨C,fun m => ?_⟩
  choose cells count pay using fun j => fill j m
  let base (j : J) := (sigma.mat^m).mulVec (b j)
  let refined (j : J) := refineReturnWalk (substitutionReturnPath sigma m) (word j)
  let all := Finset.univ.biUnion fun j : J =>
    (((coverReturnReadLinks (base j) (refined j)).map Prod.fst ++ (cells j).map Prod.fst).toFinset)
  let size := all.sup fun x => (x a).natAbs
  have lh : 0 < lambda := zero_lt_one.trans pisot.2.1
  have scale : 0 < lambda^m := pow_pos lh m
  have counted (j : J) : (cells j).length ≤ (C j:ℝ)*lambda^m*(1/2)^(m/k) := by
    have h := (div_le_iff₀ scale).mp (count j)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  refine ⟨size,cells,counted,fun gap nf Nf volume history endIndex j => ?_⟩
  intro shift start root path mapped
  have bounded (x : Cover) (hx : x ∈ all) :
      start ≤ (exchangeTorusSite nf (shift+x) a).val ∧
      (exchangeTorusSite nf (shift+x) a).val ≤ start+2*size :=
    return_window_recorded a endIndex x
      (Finset.le_sup (f := fun x : Cover => (x a).natAbs) hx) nf volume
  have seenCells (c : Site nf × Axis × Axis) (hc : c ∈ mapped) :
      start ≤ (c.1 a).val ∧ (c.1 a).val ≤ start+2*size := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact bounded r.1 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hr))⟩)
  have closedNative : stop root path = root := by
    change stop (exchangeTorusSite nf (shift+base j)) (refined j) =
      exchangeTorusSite nf (shift+base j)
    rw [← wilson_cover_project_stop,show stop (base j) (refined j) = base j by
      exact (refine_return_stop _ _ (substitution_cover_endpoint sigma m) (b j) (word j)).trans
        (congrArg ((sigma.mat^m).mulVec) (closed j))]
  refine ⟨closedNative,?_,seenCells,?_⟩
  · intro e he
    change e ∈ returnReadLinks (exchangeTorusSite nf (shift+base j)) (refined j) at he
    rw [wilson_cover_read_links_project] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact bounded p.1 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hp))⟩)
  intro β hβ W wb W1 V
  have startCap : start ≤ 2*size+gap+3 := by
    dsimp only [start,returnWindowStart]
    split_ifs <;> omega
  have recorded (c : Site nf × Axis × Axis) (hc : c ∈ mapped) :
      (c.1 a).val < Nf ∧ (c.1 a).val+1 < nf.val := by
    have h := (seenCells c hc).2
    omega
  have charge (U : Config SUtwo nf) : SUtwo.price (travel U root path) ≤
      (mapped.length:ℝ)*(mapped.map fun p => SUtwo.price (travel U p.1 (square p.2.1 p.2.2))).sum := by
    apply wilson_return_price_le_square_receipts
    let X : CoverConfig SUtwo := fun p => U (exchangeTorusSite nf p.1,p.2)
    have h := pay j (fun p => X (shift+p.1,p.2))
    simp only [cover_travel_shift] at h
    unfold mapped
    rw [List.map_map]
    simpa only [exchange_torus_travel,Function.comp_def,X,root,path] using h
  have thermal := wilson_stationary_return_thermal_of_receipts (a := a) (N := Nf)
    (show 2 ≤ nf.val by omega) hβ root path W wb W1 mapped recorded charge
  change β*(∫ z : PairedHistory Nf a nf,W z*
    (SUtwo.price (travel (V (pairedHistoryFirst z)) root path) +
      SUtwo.price (travel (V (pairedHistorySecond z)) root path))
      ∂wilsonStationaryPairPathLaw β Nf) ≤ _ at thermal
  rw [show lambda^(2*m) = (lambda^m)^2 by rw [Nat.mul_comm,pow_mul]]
  refine (div_le_div_of_nonneg_right thermal (sq_nonneg _)).trans ?_
  have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have h : (mapped.length:ℝ)/lambda^m ≤ (C j:ℝ)*(1/2)^(m/k) := by
    simpa only [mapped,List.length_map] using count j
  have q := pow_le_pow_left₀ (by positivity : 0 ≤ (mapped.length:ℝ)/lambda^m) h 2
  rw [div_pow] at q
  calc
    _ = 8*((mapped.length:ℝ)^2/(lambda^m)^2)*wilsonVacuumLocalThermalConstant a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (by norm_num)) c0

private theorem return_reads_append_left {n : Side} (b : Site n) (p q : Walk) :
    ∀ e ∈ returnReadLinks b p, e ∈ returnReadLinks b (p++q) := by
  induction p generalizing b with
  | nil => simp [returnReadLinks]
  | cons d p ih =>
    simp only [List.cons_append,returnReadLinks,List.mem_cons]
    exact fun e => Or.imp id (ih _ e)

variable {a : Axis} {n : Side} {N : ℕ}

private def sharedChartRow (b v : Row a n) : Cover :=
  fun d => if hd : d = a then 0 else ((v ⟨d,hd⟩-b ⟨d,hd⟩).val : ℤ)

/-- The actual off-tree members of one held collar, with every
original straddling incidence in its weight. -/
def sharedHeldEndEnergy {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) : ℝ :=
  ∑ v ∈ heldCutCycleMembers F, heldCutMemberWeight R v*heldBasedChordSq F v z

set_option maxHeartbeats 1700000 in
/-- Choose the held forest and the full return family on the original
stencil once. Both refined occurrences record the complete shell.
The same constants pay the retained read at either end, with the
original stationary fine law and arbitrary survival weight. -/
theorem pisot_shared_held_end_returns (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (hn : 2 ≤ n.val)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (seedBase : Row a n) (radius r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox seedBase radius e.1) (room : i.val+r < N)
    (thin : 2*(radius+r+1)+1 < n.val) :
    let R := pinnedStencilShell i S r
    ∃ (F : HeldShellForest R) (b : Row a n) (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ m : ℕ, ∃ size : ℕ, ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
        4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
        ∀ endIndex : Bool,
          let t := returnWindowShift a size gap endIndex
          refinedWilsonHistoryRecorded sigma m t b N nf Nf ∧
          ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W →
            (∀ z, 0 ≤ W z ∧ W z ≤ 1) →
            β*(∫ z, W z*sharedHeldEndEnergy F (refinedWilsonHistory sigma m t b z)
              ∂wilsonStationaryPairPathLaw β Nf)/lambda^(2*m) ≤ B*((1/2)^(m/k))^2 := by
  intro R
  classical
  obtain ⟨F,parents,roots⟩ := held_shell_forest_exists R (by omega)
  obtain ⟨b,chart⟩ := pinned_stencil_shell_nonwrapping_base i S seedBase radius r seed room thin
  have nowrap (v : WilsonFreeHistoryLink N a n) (hv : (v.1.succ,v.2) ∈ pinnedHeldCollar R) :
      (v.2.1 v.2.2-b v.2.2).val+1 < n.val := by
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1
    exact (chart k hk (v.1.succ,v.2) hmem v.2.2).2
  have parents' (x : Row a n) (h : F.depth x ≠ 0) :
      ((F.link x).2.1 (F.link x).2.2-b (F.link x).2.2).val+1 < n.val :=
    nowrap _ (parents x h)
  let members := heldCutCycleMembers F
  let Record := Fin (N+1) × Tile a n
  let base (v : members) := sharedChartRow b (F.rootVertex v.1.1.2.1)
  let native (v : members) := F.nativeCycle v.1.1
  let recordPath (v : Record) := chartedHistoryRoute a v.1.val v.2.2.val
  let starts : members ⊕ Record → Cover :=
    Sum.elim base (fun v => sharedChartRow b v.2.1)
  let words : members ⊕ Record → Walk :=
    Sum.elim native (fun v => recordPath v ++ reverse (recordPath v))
  have member (v : members) : (v.1.1.1.succ,v.1.1.2) ∈ pinnedHeldCollar R :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).2
  have closed (v : members ⊕ Record) : stop (starts v) (words v) = starts v := by
    cases v with
    | inl v =>
      change stop (base v) (F.nativeCycle v.1.1) = base v
      rw [F.native_cycle_cover_stop]
      funext d
      rw [cover_signed_stop,F.spatial_cycle_zero_displacement_of_chart b hn parents'
        v.1.1 (roots v.1.1 (member v)) (nowrap v.1.1 (member v)) d,add_zero]
    | inr v =>
      simp only [starts,words,Sum.elim_inr,stop_append,reverse_stop]
  obtain ⟨k,k0,estimate⟩ := pisot_shared_return_charts sigma pisot irreducible lengths a
  obtain ⟨C,table⟩ := estimate starts words closed
  let K := wilsonVacuumLocalThermalConstant a
  have K0 : 0 ≤ K := by
    unfold K wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let B := 32*K*∑ v : members, heldCutMemberWeight R v.1*(C (.inl v):ℝ)^2
  have w0 (v : members) : 0 ≤ heldCutMemberWeight R v.1 := Nat.cast_nonneg _
  have B0 : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun v _ => mul_nonneg (w0 v) (sq_nonneg _)))
  refine ⟨F,b,k,B,k0,B0,fun m => ?_⟩
  obtain ⟨size,cells,_,placed⟩ := table m
  refine ⟨size,fun gap nf Nf cutoff history endIndex => ?_⟩
  intro t
  have timeCap : returnWindowStart size gap endIndex+2*size < Nf := by
    unfold returnWindowStart
    split_ifs <;> omega
  have recorded : refinedWilsonHistoryRecorded sigma m t b N nf Nf := by
    intro s e root' path' l hl
    let v : Record := (s,e)
    have p := (placed gap nf Nf cutoff history endIndex (.inr v)).2.1
    have em : l ∈ returnReadLinks root'
        (refineReturnWalk (substitutionReturnPath sigma m) (recordPath v++reverse (recordPath v))) := by
      rw [refine_return_append]
      exact return_reads_append_left root' path' _ l hl
    exact ((p l em).2).trans_lt timeCap
  refine ⟨recorded,?_⟩
  intro β hβ W wb wRange
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) Nf
  let π := refinedWilsonHistory (N := N) (nf := nf) (Nf := Nf) sigma m t b
  let charge (v : members) (z : PairedHistory Nf a nf) := heldBasedChordSq F v.1 (π z)
  let q := (1/2:ℝ)^(m/k)
  have scale : 0 < lambda^(2*m) := pow_pos (zero_lt_one.trans pisot.2.1) _
  have chargeBM (v : members) : BM (charge v) := by
    let read (z : ShellInteriorField R) := F.basedLink z v.1
    have rc : Continuous read :=
      (((F.continuous_transport v.1.1.2.1).mul (continuous_apply v.1)).mul
        ((F.continuous_transport (forward a v.1.1.2.1 v.1.1.2.2)).inv))
    have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    have c : Continuous (fun z => (returnChord (read z).1 (read z).2)^2) :=
      ((lift.comp rc.fst).sub (lift.comp rc.snd)).norm.pow 2
    obtain ⟨D,hD⟩ := (isCompact_univ.image c.abs).bddAbove
    refine ⟨c.measurable.comp (measurable_fst.comp (joinStationaryShell R).symm.measurable |>.comp
      (continuous_refined_wilson_history sigma m t b).measurable),D,fun z => ?_⟩
    exact hD ⟨((joinStationaryShell R).symm (π z)).1,Set.mem_univ _,rfl⟩
  have pay (v : members) :
      β*(∫ z,W z*charge v z ∂μ)/lambda^(2*m) ≤ 32*((C (.inl v):ℝ)*q)^2*K := by
    let root := exchangeTorusSite nf (t+(sigma.mat^m).mulVec (base v))
    let path := refineReturnWalk (substitutionReturnPath sigma m) (native v)
    let read (z : Leaf SUtwo a nf × (Fin Nf → Leaf SUtwo a nf)) :=
      travel (stationaryHistoryTorusField z.1 z.2) root path
    let P (z : PairedHistory Nf a nf) := SUtwo.price (read (pairedHistoryFirst z)) +
      SUtwo.price (read (pairedHistorySecond z))
    have rc : Continuous read :=
      (continuous_travel _ _).comp continuous_stationary_history_torus_field
    have pc : BM P := by
      refine ⟨((SUtwo.continuous_price.comp rc).measurable.comp measurable_paired_history_first).add
        ((SUtwo.continuous_price.comp rc).measurable.comp measurable_paired_history_second),4,?_⟩
      intro z
      have l := SUtwo.price_range (read (pairedHistoryFirst z))
      have r := SUtwo.price_range (read (pairedHistorySecond z))
      unfold P
      rw [abs_of_nonneg (add_nonneg l.1 r.1)]
      linarith only [l.2,r.2]
    have therm := (placed gap nf Nf cutoff history endIndex (.inl v)).2.2.2 hβ W wb
      (fun z => (wRange z).2)
    change β*(∫ z,W z*P z ∂μ)/lambda^(2*m) ≤ 8*((C (.inl v):ℝ)*q)^2*K at therm
    have bound (z : PairedHistory Nf a nf) : charge v z ≤ 4*P z := by
      have e := held_based_chord_sq_refined_history sigma m t F b hn parents'
        v.1 (nowrap v.1.1 (member v)) (roots v.1.1 (member v)) z
      dsimp only at e
      rw [HeldShellForest.travel_pair_components] at e
      let u := read (pairedHistoryFirst z)
      let d := read (pairedHistorySecond z)
      change charge v z = (returnChord u d)^2 at e
      have l : 0 ≤ returnChord u d := norm_nonneg _
      have tri := returnChord_triangle u 1 d
      rw [returnChord_symm 1 d] at tri
      have sq := pow_le_pow_left₀ l tri 2
      rw [e]
      change _ ≤ 4*(SUtwo.price u+SUtwo.price d)
      nlinarith only [sq,return_chord_identity_sq u,return_chord_identity_sq d,
        sq_nonneg (returnChord u 1-returnChord d 1)]
    have cmp := integral_mono (μ := μ) (wb.mul (chargeBM v)).int
      ((wb.mul pc).int.const_mul 4) fun z =>
        (mul_le_mul_of_nonneg_left (bound z) (wRange z).1).trans_eq (by ring)
    rw [integral_const_mul] at cmp
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (zero_le_one.trans hβ)) scale.le
    exact h.trans ((le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left therm (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)))
  have roster (z : PairedHistory Nf a nf) :
      sharedHeldEndEnergy F (π z) = ∑ v : members, heldCutMemberWeight R v.1*charge v z :=
    (Finset.sum_coe_sort members (fun v => heldCutMemberWeight R v*heldBasedChordSq F v (π z))).symm
  change β*(∫ z,W z*sharedHeldEndEnergy F (π z) ∂μ)/lambda^(2*m) ≤ B*q^2
  simp_rw [roster,Finset.mul_sum]
  have commute (z : PairedHistory Nf a nf) (v : members) :
      W z*(heldCutMemberWeight R v.1*charge v z) = heldCutMemberWeight R v.1*(W z*charge v z) := by ring
  simp_rw [commute]
  rw [integral_finsetSum _ (fun v _ => ((wb.mul (chargeBM v)).int (μ := μ)).const_mul _)]
  simp_rw [integral_const_mul,Finset.mul_sum,Finset.sum_div]
  calc
    _ = ∑ v : members, heldCutMemberWeight R v.1*(β*(∫ z,W z*charge v z ∂μ)/lambda^(2*m)) := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ ∑ v : members, heldCutMemberWeight R v.1*(32*((C (.inl v):ℝ)*q)^2*K) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (pay v) (w0 v)
    _ = _ := by
      unfold B
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      ring

private theorem shared_held_end_energy_bm {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : BM (sharedHeldEndEnergy F) := by
  classical
  have read (v : {v // wilsonShellInterior R v}) : BM (heldBasedChordSq F v) := by
    let read (x : ShellInteriorField R) := F.basedLink x v
    have rc : Continuous read :=
      (((F.continuous_transport v.1.2.1).mul (continuous_apply v)).mul
        ((F.continuous_transport (forward a v.1.2.1 v.1.2.2)).inv))
    let l (u : SUtwo.El) := (Orient.lift u : ℍ[ℝ])
    have lc : Continuous l := continuous_subtype_val.comp Orient.lift_cont
    have c : Continuous (fun x => (returnChord (read x).1 (read x).2)^2) :=
      ((lc.comp rc.fst).sub (lc.comp rc.snd)).norm.pow 2
    obtain ⟨K,hK⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable.comp (measurable_fst.comp (joinStationaryShell R).symm.measurable),
      K,fun z => hK ⟨((joinStationaryShell R).symm z).1,Set.mem_univ _,rfl⟩⟩
  have sum (U : Finset {v // wilsonShellInterior R v}) :
      BM (fun z => ∑ v ∈ U,heldCutMemberWeight R v*heldBasedChordSq F v z) := by
    induction U using Finset.induction_on with
    | empty => simpa using (BM.const (X := PairedHistory N a n) 0)
    | @insert v U h ih =>
      simp only [Finset.sum_insert h]
      have b := (BM.const (heldCutMemberWeight R v)).mul (read v)
      simpa only [zero_sub,sub_neg_eq_add] using b.sub ((BM.const 0).sub ih)
  exact sum _

private theorem shared_held_end_energy_nonneg {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (z : PairedHistory N a n) : 0 ≤ sharedHeldEndEnergy F z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem retained_joint_mark {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} (wb : BM W) (ab : BM A)
    (w0 : ∀ z, 0 ≤ W z) (a0 : ∀ z, 0 ≤ A z) {ε B : ℝ} (ε0 : 0 < ε)
    (pay : (∫ z,W z*A z ∂μ) ≤ B) :
    let good := {z | A z ≤ ε}
    MeasurableSet good ∧ (∫ z,W z ∂μ) - B/ε ≤ ∫ z in good,W z ∂μ := by
  intro good
  have gm : MeasurableSet good := measurableSet_le ab.1 measurable_const
  refine ⟨gm,?_⟩
  have split : (∫ z in good,W z ∂μ) + (∫ z in goodᶜ,W z ∂μ) = ∫ z,W z ∂μ :=
    integral_add_compl gm wb.int
  have step : ε*(∫ z in goodᶜ,W z ∂μ) ≤ ∫ z,W z*A z ∂μ := by
    rw [← integral_const_mul]
    have hside : (∫ z in goodᶜ,ε*W z ∂μ) ≤ ∫ z in goodᶜ,W z*A z ∂μ := by
      apply setIntegral_mono_on
        ((wb.int.const_mul ε).integrableOn) (wb.mul ab).int.integrableOn gm.compl
      intro z hz
      have outside : ε < A z := lt_of_not_ge hz
      exact (mul_le_mul_of_nonneg_right outside.le (w0 z)).trans_eq (mul_comm _ _)
    exact hside.trans (setIntegral_le_integral (wb.mul ab).int
      (Eventually.of_forall fun z => mul_nonneg (w0 z) (a0 z)))
  have loss : (∫ z in goodᶜ,W z ∂μ) ≤ B/ε := by
    apply (le_div_iff₀ ε0).mpr
    rw [mul_comm]
    exact step.trans pay
  linarith only [loss,split]

set_option maxHeartbeats 1400000 in
/-- Both actual end reads belong to a single prescribed low-energy
class on the retained histories. The same coarse forest chooses the
class at every refinement, with a geometric bound on discarded mass. -/
theorem pisot_shared_held_ends_preserve_mass (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (hn : 2 ≤ n.val)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (seedBase : Row a n) (radius r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox seedBase radius e.1) (room : i.val+r < N)
    (thin : 2*(radius+r+1)+1 < n.val) :
    let R := pinnedStencilShell i S r
    ∃ (F : HeldShellForest R) (b : Row a n) (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ m : ℕ, ∃ size : ℕ, ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
        4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
        (∀ side : Bool, refinedWilsonHistoryRecorded sigma m (returnWindowShift a size gap side) b N nf Nf) ∧
        ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W →
          (∀ z, 0 ≤ W z ∧ W z ≤ 1) →
        ∀ ε : ℝ, 0 < ε →
        let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
        let energy (side : Bool) (z : PairedHistory Nf a nf) :=
          (β/lambda^(2*m))*sharedHeldEndEnergy F
            (refinedWilsonHistory sigma m (returnWindowShift a size gap side) b z)
        let good := {z | energy false z+energy true z ≤ ε}
        MeasurableSet good ∧
          (∫ z,W z ∂μ)-2*B*((1/2)^(m/k))^2/ε ≤ ∫ z in good,W z ∂μ := by
  intro R
  obtain ⟨F,b,k,B,k0,B0,charts⟩ :=
    pisot_shared_held_end_returns sigma pisot irreducible lengths hn i S seedBase radius r seed room thin
  refine ⟨F,b,k,B,k0,B0,fun m => ?_⟩
  obtain ⟨size,placed⟩ := charts m
  refine ⟨size,fun gap nf Nf cutoff history => ?_⟩
  refine ⟨fun side => (placed gap nf Nf cutoff history side).1,?_⟩
  intro β hβ W wb wRange ε ε0 μ energy good
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) Nf
  have l : 0 < lambda := zero_lt_one.trans pisot.2.1
  have w0 (z) := (wRange z).1
  have e0 (side : Bool) (z : PairedHistory Nf a nf) : 0 ≤ energy side z :=
    mul_nonneg (div_nonneg (zero_le_one.trans hβ) (pow_nonneg l.le _))
      (shared_held_end_energy_nonneg F _)
  have eb (side : Bool) : BM (energy side) :=
    (BM.const (β/lambda^(2*m))).mul
      (Replica.bm_comp (shared_held_end_energy_bm F)
        (continuous_refined_wilson_history sigma m (returnWindowShift a size gap side) b).measurable)
  have ep (side : Bool) :
      (∫ z,W z*energy side z ∂μ) ≤ B*((1/2)^(m/k))^2 := by
    have p := (placed gap nf Nf cutoff history side).2 hβ W wb wRange
    let Q := fun z : PairedHistory Nf a nf =>
      sharedHeldEndEnergy F (refinedWilsonHistory sigma m (returnWindowShift a size gap side) b z)
    change (∫ z,W z*((β/lambda^(2*m))*Q z) ∂μ) ≤ _
    simp_rw [show ∀ z, W z*((β/lambda^(2*m))*Q z) = (β/lambda^(2*m))*(W z*Q z) by intro z; ring]
    rw [integral_const_mul]
    exact (le_of_eq (by ring)).trans p
  have totalB : BM (fun z => energy false z+energy true z) := by
    simpa only [zero_sub,sub_neg_eq_add] using (eb false).sub ((BM.const 0).sub (eb true))
  have totalPay : (∫ z,W z*(energy false z+energy true z) ∂μ) ≤ 2*B*((1/2)^(m/k))^2 := by
    simp_rw [mul_add]
    rw [integral_add (wb.mul (eb false)).int (wb.mul (eb true)).int]
    linarith only [ep false,ep true]
  exact retained_joint_mark wb totalB w0 (fun z => add_nonneg (e0 false z) (e0 true z)) ε0 totalPay

/-- The pointwise slow part of the native action uses the squared
held-member sum in each straddling plaquette. -/
def heldEndSlowAction {R : Finset (PinnedLink N a n)}
    (β : ℝ) (F : HeldShellForest R) (z : PairedHistory N a n) : ℝ :=
  ∑ k ∈ pinnedCutInteractions R, pinnedInteractionWeight β k*(nativeHeldCutChord R F k z)^2

private theorem held_end_slow_action_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R) (z : PairedHistory N a n) :
    0 ≤ heldEndSlowAction β F z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pinned_interaction_weight_nonneg hβ k) (sq_nonneg _)

set_option maxHeartbeats 1150000 in
/-- The slow cut action is paid by the fixed roster of held returns.
Each occurrence is counted with its native interaction weight and
the parent occurrences disappear exactly. -/
theorem held_end_slow_action_le_shared_returns {β : ℝ} (hβ : 0 ≤ β)
    (hn : 2 ≤ n.val) {R : Finset (PinnedLink N a n)}
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (F : HeldShellForest R) (z : PairedHistory N a n) :
    heldEndSlowAction β F z ≤ 4*β*sharedHeldEndEnergy F z := by
  classical
  let x := ((joinStationaryShell R).symm z).1
  let y := ((joinStationaryShell R).symm z).2
  let q := repaintPairedHistory (F.frame x)⁻¹ z
  let d (v : PinnedLink N a n) := if v ∈ R then pinnedExchangeChord q.1 q.2 v else 0
  have squares (k : PinnedInteraction N a n) :
      (pinnedInteractionMemberSum d k)^2 ≤ 4*pinnedInteractionMemberSum (fun v => (d v)^2) k := by
    rcases k with h|⟨j,e|f|f⟩
    · simp [pinnedInteractionMemberSum]
    · change (d (j.castSucc,e)+d (j.succ,e))^2 ≤ 4*(d (j.castSucc,e)^2+d (j.succ,e)^2)
      nlinarith only [sq_nonneg (d (j.castSucc,e)-d (j.succ,e)),
        sq_nonneg (d (j.castSucc,e)),sq_nonneg (d (j.succ,e))]
    · simpa only [pinnedInteractionMemberSum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun k => d (j.castSucc,smallFaceMember f k))
    · simpa only [pinnedInteractionMemberSum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun k => d (j.succ,smallFaceMember f k))
  have weight (k : PinnedInteraction N a n) : pinnedInteractionWeight β k ≤ β := by
    rcases k with _|⟨_,e|f|f⟩ <;> simp [pinnedInteractionWeight,hβ]
  have cap : heldEndSlowAction β F z ≤ 4*β*pinnedContourMemberSum R (fun v => (d v)^2) := by
    unfold heldEndSlowAction pinnedContourMemberSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := (mul_le_mul_of_nonneg_right (weight k) (sq_nonneg (nativeHeldCutChord R F k z))).trans
      (mul_le_mul_of_nonneg_left (squares k) hβ)
    exact h.trans_eq (by ring)
  let c (v : {v // wilsonShellInterior R v}) := heldBasedChordSq F v z
  have chord (v : {v // wilsonShellInterior R v}) :
      (pinnedExchangeChord q.1 q.2 (v.1.1.succ,v.1.2))^2 = c v := by
    have read := held_shell_framed_occurrence_chord R F x y v
    dsimp only at read
    rw [show joinStationaryShell R (x,y) = z from (joinStationaryShell R).apply_symm_apply z] at read
    change (pinnedExchangeChord q.1 q.2 (v.1.1.succ,v.1.2))^2 = _
    rw [read]
    rfl
  have cost : (fun v : PinnedLink N a n => (d v)^2) =
      (fun v : PinnedLink N a n => Fin.cases (fun _ => (0:ℝ))
        (fun j e => if h : wilsonShellInterior R (j,e) then c ⟨(j,e),h⟩ else 0) v.1 v.2) := by
    funext v
    rcases v with ⟨t,e⟩
    induction t using Fin.cases with
    | zero =>
      change (d (0,e))^2 = 0
      simp [d,noParent e]
    | succ j =>
      by_cases hm : wilsonShellInterior R (j,e)
      · have h : (j.succ,e) ∈ R := hm
        simpa only [d,if_pos h,Fin.cases_succ,dif_pos hm] using chord ⟨(j,e),hm⟩
      · have h : (j.succ,e) ∉ R := hm
        simp [d,hm]
  have sum : (∑ v ∈ heldCutMembers R,heldCutMemberWeight R v*c v) = sharedHeldEndEnergy F z := by
    symm
    unfold sharedHeldEndEnergy heldCutCycleMembers
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv out
    have parent : v.1 ∈ F.parentOccurrences := by
      by_contra notParent
      exact out (Finset.mem_filter.mpr ⟨hv,notParent⟩)
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp parent
    have hu' := (Finset.mem_filter.mp hu).2
    have e : (⟨F.link u,F.held u hu'⟩ : {v // wilsonShellInterior R v}) = v := Subtype.ext eq
    rw [← e]
    simp [heldBasedChordSq,F.based_link_parent _ u hu',returnChord]
  rw [cost,held_member_sum_eq_weighted hn R noParent noVacuum c,sum] at cap
  exact cap

set_option maxHeartbeats 1450000 in
/-- The same coarse return family now pays the slow part of the
actual recut likelihood at both translated observations. The clock
normalization and the fine stationary source are explicit. -/
theorem pisot_shared_held_ends_slow_action (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (hn : 2 ≤ n.val)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (seedBase : Row a n) (radius r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox seedBase radius e.1)
    (past : r < i.val) (room : i.val+r < N)
    (thin : 2*(radius+r+1)+1 < n.val) :
    let R := pinnedStencilShell i S r
    ∃ (F : HeldShellForest R) (b : Row a n) (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ m : ℕ, ∃ size : ℕ, ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
        4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
        ∀ endIndex : Bool,
          let t := returnWindowShift a size gap endIndex
          refinedWilsonHistoryRecorded sigma m t b N nf Nf ∧
          ∀ {β : ℝ}, 1 ≤ β → ∀ (W : PairedHistory Nf a nf → ℝ), BM W →
            (∀ z, 0 ≤ W z ∧ W z ≤ 1) →
            (∫ z, W z*heldEndSlowAction β F (refinedWilsonHistory sigma m t b z)
              ∂wilsonStationaryPairPathLaw β Nf)/lambda^(2*m) ≤ B*((1/2)^(m/k))^2 := by
  intro R
  obtain ⟨F,b,k,B,k0,B0,data⟩ :=
    pisot_shared_held_end_returns sigma pisot irreducible lengths hn i S seedBase radius r seed room thin
  refine ⟨F,b,k,4*B,k0,by positivity,fun m => ?_⟩
  obtain ⟨size,placed⟩ := data m
  refine ⟨size,fun gap nf Nf cutoff history endIndex => ?_⟩
  intro t
  obtain ⟨recorded,pay⟩ := placed gap nf Nf cutoff history endIndex
  refine ⟨recorded,?_⟩
  intro β hβ W wb kept
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 Nf
  let π := refinedWilsonHistory (N := N) (nf := nf) (Nf := Nf) sigma m t b
  have noParent (e : Tile a n) : (0,e) ∉ R := by
    intro hit
    have left := (pinned_stencil_shell_time_bound i S r hit).1
    change i.val ≤ 0+r at left
    omega
  have noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R := by
    apply pinned_vacuum_off_contour
    right
    intro e hit
    have ht := (pinned_stencil_shell_time_bound i S r hit).2
    rw [Fin.val_last] at ht
    omega
  have bm : BM (fun z => sharedHeldEndEnergy F (π z)) :=
    Replica.bm_comp (shared_held_end_energy_bm F)
      (continuous_refined_wilson_history sigma m t b).measurable
  have cmp := integral_mono_of_nonneg (μ := μ)
    (Eventually.of_forall (fun z => mul_nonneg (kept z).1 (held_end_slow_action_nonneg β0 F (π z))))
    ((wb.mul bm).int.const_mul (4*β))
    (Eventually.of_forall fun z => ((mul_le_mul_of_nonneg_left
      (held_end_slow_action_le_shared_returns β0 hn noParent noVacuum F (π z))
      (kept z).1).trans_eq (by ring)))
  rw [integral_const_mul] at cmp
  have scale : 0 ≤ lambda^(2*m) := pow_nonneg (zero_le_one.trans pisot.2.1.le) _
  let Q := (∫ z,W z*sharedHeldEndEnergy F (π z) ∂μ)
  calc
    _ ≤ (4*β*Q)/lambda^(2*m) := div_le_div_of_nonneg_right cmp scale
    _ = 4*((β*Q)/lambda^(2*m)) := by ring
    _ ≤ 4*(B*((1/2)^(m/k))^2) := mul_le_mul_of_nonneg_left (pay hβ W wb kept) (by norm_num)
    _ = _ := by ring

private theorem shared_travel_on_reads {U V : Links (Per n) WilsonPairedLink}
    (x : Site n) (p : Walk) (same : ∀ e ∈ returnReadLinks x p, U e = V e) :
    travel U x p = travel V x p := by
  induction p generalizing x with
  | nil => rfl
  | cons d p ih =>
    have head : U (d.used x) = V (d.used x) := same _ (List.mem_cons_self ..)
    have tail : travel U (x+d.vec) p = travel V (x+d.vec) p :=
      ih _ (fun e h => same e (List.mem_cons_of_mem _ h))
    simp only [travel,tail,Step.read]
    split <;> rw [head]

private theorem shared_travel_swap (V : Links (Per n) WilsonPairedLink)
    (x : Site n) (w : Walk) :
    travel (fun e => (V e).swap) x w = (travel V x w).swap := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [travel,ih,Step.read]
    split <;> rfl

/-- An actual pinned exchange moves the whole ordered read on
a route whose spatial occurrences all have one color. -/
theorem pinned_exchange_shared_return_read (E : Finset (PinnedLink N a n))
    (safe : ∀ e : Tile a n, (0,e) ∉ E)
    (z : PairedHistory N a n) (x : Site n) (w : Walk) (moves : Bool)
    (colors : WilsonFineRouteColor E x w moves) :
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) x w
    travel (HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2)) x w =
      if moves then u.swap else u := by
  intro u
  classical
  have allowed : Disjoint E (pinnedDisagreement N z.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hm hd
    have h : j = 0 := ((Finset.mem_filter.mp hd).2).1
    exact safe e (h ▸ hm)
  let V := HeldShellForest.nativeHistoryLinks z.1 z.2
  let Q := HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2)
  have eq (l : Edge (Site n)) (hl : l ∈ returnReadLinks x w) :
      Q l = if moves then (V l).swap else V l := by
    by_cases space : l.2 ≠ a
    · obtain ⟨recorded,side⟩ := colors l hl space
      have first := fine_history_spatial_read z l space recorded
      have second := fine_history_spatial_read (z.1,exchangePinnedHistory E z.2) l space recorded
      change V l = _ at first
      change Q l = _ at second
      rw [first,second,pinnedHistoryLink_exchange z.1 z.2 E allowed]
      cases moves with
      | false => exact if_neg (fun h => Bool.noConfusion (side.mp h))
      | true => exact if_pos (side.mpr rfl)
    · have dir : l.2 = a := not_ne_iff.mp space
      have first : V l = 1 := by
        obtain ⟨p,d⟩ := l
        change d = a at dir
        subst d
        exact fine_history_time_read z p
      have second : Q l = 1 := by
        obtain ⟨p,d⟩ := l
        change d = a at dir
        subst d
        exact fine_history_time_read (z.1,exchangePinnedHistory E z.2) p
      rw [first,second]
      cases moves <;> rfl
  change travel Q x w = if moves then (travel V x w).swap else travel V x w
  cases moves
  · exact shared_travel_on_reads x w (fun l hl => eq l hl)
  · exact (shared_travel_on_reads x w (fun l hl => eq l hl)).trans (shared_travel_swap V x w)

set_option maxHeartbeats 1100000 in
/-- One native fine mask exchanges every read of the first returned
chart and preserves every read of the second. No inferred coarse
transition is used: the mask contains the actual fine addresses. -/
theorem fine_exchange_for_separated_return_charts
    {J : Type*} [Fintype J] (root : Bool → J → Site n) (word : J → Walk) (cut : ℕ)
    (near : ∀ j l, l ∈ returnReadLinks (root false j) (word j) →
      0 < (l.1 a).val ∧ (l.1 a).val < cut ∧ (l.1 a).val < N)
    (far : ∀ j l, l ∈ returnReadLinks (root true j) (word j) →
      cut ≤ (l.1 a).val ∧ (l.1 a).val < N) :
    ∃ E : Finset (PinnedLink N a n),
      (∀ e : Tile a n, (0,e) ∉ E) ∧
      (∀ e : Tile a n, (Fin.last N,e) ∉ E) ∧
      ∀ (z : PairedHistory N a n) (j : J) (endIndex : Bool),
        let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (root endIndex j) (word j)
        travel (HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2))
          (root endIndex j) (word j) = if endIndex then u else u.swap := by
  classical
  let E := Finset.univ.biUnion (fun j => wilsonFineRouteSupport N a (root false j) (word j))
  have below (v : PinnedLink N a n) (hv : v ∈ E) :
      0 < v.1.val ∧ v.1.val < cut ∧ v.1.val < N := by
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,sp,tm,eq⟩ := (Finset.mem_filter.mp hm).2
    rw [← eq]
    exact near j l hl
  have noParent (e : Tile a n) : (0,e) ∉ E := by
    intro h
    have p : (0:ℕ) < 0 := (below _ h).1
    omega
  have noTerminal (e : Tile a n) : (Fin.last N,e) ∉ E := by
    intro h
    have p : N < N := (below _ h).2.2
    omega
  refine ⟨E,noParent,noTerminal,fun z j side => ?_⟩
  cases side with
  | false =>
    have move : WilsonFineRouteColor E (root false j) (word j) true := by
      intro l hl space
      have tm : (l.1 a).val < N+1 := (near j l hl).2.2.trans (Nat.lt_succ_self _)
      refine ⟨tm,?_⟩
      simp only [iff_true]
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,tm,rfl⟩⟩
    exact pinned_exchange_shared_return_read E noParent z (root false j) (word j) true move
  | true =>
    have keep : WilsonFineRouteColor E (root true j) (word j) false := by
      intro l hl space
      have tm : (l.1 a).val < N+1 := (far j l hl).2.trans (Nat.lt_succ_self _)
      refine ⟨tm,?_⟩
      simp only [Bool.false_eq_true,iff_false]
      intro hm
      exact (not_le_of_gt (below _ hm).2.1) (far j l hl).1
    exact pinned_exchange_shared_return_read E noParent z (root true j) (word j) false keep

set_option maxHeartbeats 1050000 in
/-- At every refinement the shared return charts have an exact
native fine exchange. Each occurrence is still the ordered read
of the same source word on the original fine history. -/
theorem pisot_shared_return_native_exchange (sigma : PisotSpec.Subst 4)
    {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis)
    {J : Type} [Fintype J] (b : J → Cover) (word : J → Walk)
    (closed : ∀ j, stop (b j) (word j) = b j) (m : ℕ) :
    ∃ size : ℕ, ∀ (gap : ℕ) (nf : Side) (Nf : ℕ),
      4*size+gap+4 < nf.val → 4*size+gap+4 ≤ Nf →
      let root (side : Bool) (j : J) :=
        exchangeTorusSite nf (returnWindowShift a size gap side+(sigma.mat^m).mulVec (b j))
      let path (j : J) := refineReturnWalk (substitutionReturnPath sigma m) (word j)
      ∃ E : Finset (PinnedLink Nf a nf),
        (∀ e : Tile a nf, (0,e) ∉ E) ∧ (∀ e : Tile a nf, (Fin.last Nf,e) ∉ E) ∧
        ∀ (z : PairedHistory Nf a nf) (j : J) (side : Bool),
          let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (root side j) (path j)
          travel (HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2))
            (root side j) (path j) = if side then u else u.swap := by
  obtain ⟨k,_,estimate⟩ := pisot_shared_return_charts sigma pisot irreducible lengths a
  obtain ⟨C,stages⟩ := estimate b word closed
  obtain ⟨size,cells,_,placed⟩ := stages m
  refine ⟨size,fun gap nf Nf cutoff history => ?_⟩
  intro root path
  apply fine_exchange_for_separated_return_charts root path (returnWindowStart size gap true)
  · intro j l hl
    have h := (placed gap nf Nf cutoff history false j).2.1 l hl
    change 1 ≤ (l.1 a).val ∧ (l.1 a).val ≤ 1+2*size at h
    refine ⟨by omega,?_,by omega⟩
    change (l.1 a).val < 2*size+gap+3
    omega
  · intro j l hl
    have h := (placed gap nf Nf cutoff history true j).2.1 l hl
    change 2*size+gap+3 ≤ (l.1 a).val ∧ (l.1 a).val ≤ 2*size+gap+3+2*size at h
    exact ⟨h.1,by omega⟩

end

end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumEndReturnThermal

/-! A paid native cut is inherited by the actual Wilson descendants.
The appended row uses the same frame on both endpoints of the edge.
Its normalized density factor cancels in the undivided likelihood. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Drop the last draw, keeping the actual pinned parent. -/
def nativeHistoryPrefix (z : PairedHistory (N+1) a n) : PairedHistory N a n :=
  (z.1,fun j => z.2 j.castSucc)

private def extendPinnedAddress : PinnedLink N a n ↪ PinnedLink (N+1) a n :=
  ⟨fun v => (v.1.castSucc,v.2),fun _ _ h =>
    Prod.ext (Fin.ext (congrArg (fun v : PinnedLink (N+1) a n => v.1.val) h)) (congrArg (fun v : PinnedLink (N+1) a n => v.2) h)⟩

/-- Keep the previously held links. The complete appended slice is
on the exchange side of the same cut. -/
def continuedShell (R : Finset (PinnedLink N a n)) : Finset (PinnedLink (N+1) a n) :=
  R.map extendPinnedAddress

private theorem extend_mem_continued (R : Finset (PinnedLink N a n)) (v : PinnedLink N a n) :
    extendPinnedAddress v ∈ continuedShell R ↔ v ∈ R :=
  Finset.mem_map' _

private theorem continued_shell_terminal (R : Finset (PinnedLink N a n)) (e : Tile a n) :
    (Fin.last (N+1),e) ∉ continuedShell R := by
  intro h
  obtain ⟨v,_,eq⟩ := Finset.mem_map.mp h
  have same := congrArg (fun p : PinnedLink (N+1) a n => p.1.val) eq
  change v.1.val = N+1 at same
  have := v.1.isLt
  omega

private theorem continued_shell_parent (R : Finset (PinnedLink N a n))
    (guard : ∀ e : Tile a n, (0,e) ∉ R) (e : Tile a n) :
    (0,e) ∉ continuedShell R := by
  intro h
  exact guard e ((extend_mem_continued R (0,e)).mp h)

private def continueHeldAddress (R : Finset (PinnedLink N a n))
    (v : {j // wilsonShellInterior R j}) : {j // wilsonShellInterior (continuedShell R) j} :=
  ⟨(v.1.1.castSucc,v.1.2),(extend_mem_continued R (v.1.1.succ,v.1.2)).mpr v.2⟩

/-- The frame is chosen from exactly the same held variables. -/
def continuedShellFrame (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (x : ShellInteriorField (continuedShell R)) : Thread SUtwo a n :=
  U (fun v => x (continueHeldAddress R v))

theorem continued_shell_frame_measurable (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (continuedShellFrame R U) :=
  Um.comp (measurable_pi_lambda _ fun v => measurable_pi_apply (continueHeldAddress R v))

private theorem continued_frame_prefix (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (z : PairedHistory (N+1) a n) :
    continuedShellFrame R U ((joinStationaryShell (continuedShell R)).symm z).1 =
      U ((joinStationaryShell R).symm (nativeHistoryPrefix z)).1 := by
  unfold continuedShellFrame
  congr 1

private theorem native_history_ext (z z' : PairedHistory N a n)
    (links : ∀ v, pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink z'.1 z'.2 v) : z = z' := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext e
    exact congrArg Prod.fst (links (0,e))
  · funext e
    exact congrArg Prod.snd (links (0,e))
  · funext j
    refine Prod.ext ?_ ?_
    · funext e
      exact congrArg Prod.fst (links (j.succ,e))
    · funext e
      exact congrArg Prod.snd (links (j.succ,e))

private theorem prefix_held_read (z : PairedHistory (N+1) a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (nativeHistoryPrefix z).1 (nativeHistoryPrefix z).2 v =
      pinnedHistoryLink z.1 z.2 (extendPinnedAddress v) := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases <;> rfl

theorem continued_shell_exchange_prefix (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ R) (z : PairedHistory (N+1) a n) :
    nativeHistoryPrefix (exchangeSelectedShell (continuedShell R) (continuedShellFrame R U) z) =
      exchangeSelectedShell R U (nativeHistoryPrefix z) := by
  apply native_history_ext
  intro v
  rw [prefix_held_read]
  simp only [exchange_selected_shell_link_read (continuedShell R) _ (continued_shell_parent R guard),
    exchange_selected_shell_link_read R U guard]
  simp only [extend_mem_continued,continued_frame_prefix,prefix_held_read]
  rfl

private theorem exterior_terminal_exchange (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ R) (edge : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (z : PairedHistory N a n) :
    let y := exchangeSelectedShell R U z
    let u := U ((joinStationaryShell R).symm z).1
    wilsonHistoryEnd y.1 y.2 = exchangeFramedLeaf u (wilsonHistoryEnd z.1 z.2) := by
  intro y u
  have h (e : Tile a n) := exchange_selected_shell_link_read R U guard z (Fin.last N,e)
  simp only [if_neg (edge _)] at h
  apply Prod.ext <;> funext e
  · simpa only [y,u,wilsonHistoryEnd,pinnedHistoryLink,exchangeFramedLeaf,repaint,Pi.inv_apply,inv_inv] using
      congrArg Prod.fst (h e)
  · simpa only [y,u,wilsonHistoryEnd,pinnedHistoryLink,exchangeFramedLeaf,repaint,Pi.inv_apply,inv_inv] using
      congrArg Prod.snd (h e)

private theorem framed_pair_row_invariant {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (x y : WilsonSlicePair a n) :
    wilsonDirectPairRow β (exchangeFramedLeaf u x) (exchangeFramedLeaf u y) =
      wilsonDirectPairRow β x y := by
  unfold wilsonDirectPairRow exchangeFramedLeaf
  simp only [temporal_row_common_frame hβ]
  exact mul_comm _ _

private theorem one_more_history_row {X : Type*} (K : X → X → ℝ) (p : X) (q : Fin (N+1) → X) :
    wilsonHistoryDensity K p q =
      wilsonHistoryDensity K p (fun j => q j.castSucc) *
        K (wilsonHistoryEnd p (fun j => q j.castSucc)) (q (Fin.last N)) := by
  have eq : Fin.snoc (α := fun _ => X) (fun j : Fin N => q j.castSucc) (q (Fin.last N)) = q :=
    Fin.snoc_init_self q
  conv_lhs => rw [← eq]
  unfold wilsonHistoryDensity wilsonHistoryEnd
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.cons_snoc_eq_snoc_cons,← Fin.castSucc_succ,
    Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

/-- Under a compatible prefix exchange, the only new likelihood
factor is the last physical row. The equation uses undivided action
on both sides and permits any choice of held links on the new slice. -/
theorem native_shell_last_row_likelihood {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (S : Finset (PinnedLink (N+1) a n)) (V : ShellInteriorField S → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ R) (guard' : ∀ e : Tile a n, (0,e) ∉ S)
    (z : PairedHistory (N+1) a n) :
    let p := nativeHistoryPrefix z
    let w := exchangeSelectedShell S V z
    let v := exchangeSelectedShell R U p
    nativeHistoryPrefix w = v →
      Real.exp (-selectedShellLogAction β S V z) *
        wilsonDirectPairRow β (wilsonHistoryEnd p.1 p.2) (z.2 (Fin.last N)) =
      Real.exp (-selectedShellLogAction β R U p) *
        wilsonDirectPairRow β (wilsonHistoryEnd v.1 v.2) (w.2 (Fin.last N)) := by
  intro p w v hprefix
  let K := wilsonDirectPairRow (a := a) (n := n) β
  let d := fun s : PairedHistory (N+1) a n => wilsonHistoryDensity K s.1 s.2
  have row (s : PairedHistory (N+1) a n) : let p := nativeHistoryPrefix s
      d s = wilsonHistoryDensity K p.1 p.2*K (wilsonHistoryEnd p.1 p.2) (s.2 (Fin.last N)) :=
    one_more_history_row K s.1 s.2
  have native := selected_shell_log_density hβ S V guard' z
  change d w = Real.exp (-selectedShellLogAction β S V z)*d z at native
  rw [row w,row z,hprefix] at native
  have old : wilsonHistoryDensity K v.1 v.2 =
      Real.exp (-selectedShellLogAction β R U p)*wilsonHistoryDensity K p.1 p.2 :=
    selected_shell_log_density hβ R U guard p
  rw [old] at native
  have dp := (pinned_direct_history_density_pos hβ p.1 p.2).ne'
  apply mul_left_cancel₀ dp
  linear_combination -native

/-- Appending a real Wilson draw outside a settled cut adds zero to its
full signed log likelihood. The terminal half weights and vacuum
normalization are already included in the physical row. -/
theorem continued_shell_undivided_action {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (z : PairedHistory (N+1) a n) :
    selectedShellLogAction β (continuedShell R) (continuedShellFrame R U) z =
      selectedShellLogAction β R U (nativeHistoryPrefix z) := by
  let R' := continuedShell R
  let U' := continuedShellFrame R U
  let p := nativeHistoryPrefix z
  let w := exchangeSelectedShell R' U' z
  let v := exchangeSelectedShell R U p
  let u := U ((joinStationaryShell R).symm p).1
  let K := wilsonDirectPairRow (a := a) (n := n) β
  have wp : nativeHistoryPrefix w = v := continued_shell_exchange_prefix R U guard z
  have last : w.2 (Fin.last N) = exchangeFramedLeaf u (z.2 (Fin.last N)) := by
    have ends := exterior_terminal_exchange R' U' (continued_shell_parent R guard)
      (continued_shell_terminal R) z
    dsimp only at ends
    change wilsonHistoryEnd w.1 w.2 =
      exchangeFramedLeaf (continuedShellFrame R U ((joinStationaryShell (continuedShell R)).symm z).1)
        (wilsonHistoryEnd z.1 z.2) at ends
    rw [continued_frame_prefix] at ends
    simpa only [wilsonHistoryEnd,← Fin.succ_last,Fin.cons_succ] using ends
  have lastOld : wilsonHistoryEnd v.1 v.2 = exchangeFramedLeaf u (wilsonHistoryEnd p.1 p.2) :=
    exterior_terminal_exchange R U guard outside p
  have bill := native_shell_last_row_likelihood hβ R U R' U' guard
    (continued_shell_parent R guard) z wp
  change Real.exp (-selectedShellLogAction β R' U' z)*K (wilsonHistoryEnd p.1 p.2) (z.2 (Fin.last N)) =
    Real.exp (-selectedShellLogAction β R U p)*K (wilsonHistoryEnd v.1 v.2) (w.2 (Fin.last N)) at bill
  rw [last,lastOld,show K (exchangeFramedLeaf u (wilsonHistoryEnd p.1 p.2))
    (exchangeFramedLeaf u (z.2 (Fin.last N))) = K (wilsonHistoryEnd p.1 p.2) (z.2 (Fin.last N)) from
      framed_pair_row_invariant hβ u _ _] at bill
  have pos : 0 < K (wilsonHistoryEnd p.1 p.2) (z.2 (Fin.last N)) := by
    have h := pinned_direct_history_density_pos hβ (wilsonHistoryEnd p.1 p.2)
      (fun _ : Fin 1 => z.2 (Fin.last N))
    simpa [wilsonHistoryDensity] using h
  exact neg_injective (Real.exp_injective (mul_right_cancel₀ pos.ne' bill))


/-- Acceptance uses the original likelihood, with its native action
undivided. -/
def nativeShellAcceptance (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (z : PairedHistory N a n) : ℝ :=
  min 1 (Real.exp (-selectedShellLogAction β R U z))

theorem native_shell_acceptance_bm {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    BM (nativeShellAcceptance β R U) := by
  have ab := selected_shell_log_action_bm hβ R U Um
  refine ⟨measurable_const.min ab.1.neg.exp,1,?_⟩
  intro z
  unfold nativeShellAcceptance
  rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
  exact min_le_left _ _

private theorem stationary_pair_last_draw_integral {β : ℝ} (hβ : 0 ≤ β)
    {F : PairedHistory N a n → ℝ} (Fb : BM F) :
    (∫ z, F (nativeHistoryPrefix z) ∂wilsonStationaryPairPathLaw β (N+1)) =
      ∫ z,F z ∂wilsonStationaryPairPathLaw β N := by
  have pm : Measurable (nativeHistoryPrefix (a := a) (n := n) (N := N)) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
      (measurable_pi_apply j.castSucc).comp measurable_snd)
  have Fp : BM (F ∘ nativeHistoryPrefix) := Replica.bm_comp Fb pm
  rw [show (fun z : PairedHistory (N+1) a n => F (nativeHistoryPrefix z)) =
    F ∘ nativeHistoryPrefix from rfl, wilson_stationary_pair_path_integral hβ Fp,
    wilson_stationary_pair_path_integral hβ Fb]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  have b : BM (fun q : Fin N → WilsonSlicePair a n => F (p,q)) :=
    Replica.bm_comp Fb (measurable_const.prodMk measurable_id)
  let ν := trans n SUtwo a
  have one (x : WilsonSlicePair a n) : (∫ y, wilsonDirectPairRow β x y ∂ν.prod ν) = 1 := by
    unfold wilsonDirectPairRow
    rw [integral_prod_mul,temporal_row_normalized hβ,temporal_row_normalized hβ,mul_one]
  exact wilson_history_drop_last_integral (ν.prod ν) (wilsonDirectPairRow β)
    (direct_pair_row_bm hβ) one p _ b

/-- Pisot continuation for the full native common mass. The accepted
submeasure has the same total mass after the genuine next row is
attached to both orientations. -/
theorem continued_shell_common_mass {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ R) :
    (∫ z, nativeShellAcceptance β (continuedShell R) (continuedShellFrame R U) z
      ∂wilsonStationaryPairPathLaw β (N+1)) =
      ∫ z,nativeShellAcceptance β R U z ∂wilsonStationaryPairPathLaw β N := by
  unfold nativeShellAcceptance
  simp_rw [continued_shell_undivided_action hβ R U guard outside]
  exact stationary_pair_last_draw_integral hβ (native_shell_acceptance_bm hβ R U Um)

/-- Any finite number of native steps can be attached after the
first paid cut. There is a common submeasure of the original and
exchanged full histories of exactly the initial accepted mass. -/
theorem native_shell_common_after_continuation {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ R) (M : ℕ) :
    ∃ (S : Finset (PinnedLink (N+M) a n))
      (V : ShellInteriorField S → Thread SUtwo a n),
      Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧
      (∀ e : Tile a n, (Fin.last (N+M),e) ∉ S) ∧
      (∀ v ∈ S, v.1.val ≤ N) ∧
      let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
      ∃ common : Measure (PairedHistory (N+M) a n), common ≤ μ ∧
        common ≤ μ.map (exchangeSelectedShell S V) ∧
        common.real Set.univ = ∫ z,nativeShellAcceptance β R U z ∂wilsonStationaryPairPathLaw β N := by
  have paid :
      ∃ (S : Finset (PinnedLink (N+M) a n)) (V : ShellInteriorField S → Thread SUtwo a n),
        Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧
        (∀ e : Tile a n, (Fin.last (N+M),e) ∉ S) ∧
        (∀ v ∈ S, v.1.val ≤ N) ∧
        (∫ z,nativeShellAcceptance β S V z ∂wilsonStationaryPairPathLaw β (N+M)) =
          (∫ z,nativeShellAcceptance β R U z ∂wilsonStationaryPairPathLaw β N) := by
    induction M with
    | zero => exact ⟨R,U,Um,guard,outside,fun v _ => Nat.le_of_lt_succ v.1.isLt, rfl⟩
    | succ M ih =>
      obtain ⟨S,V,Vm,nop,last,support,h⟩ := ih
      refine ⟨continuedShell S,continuedShellFrame S V,continued_shell_frame_measurable S V Vm,
        continued_shell_parent S nop,continued_shell_terminal S,?_,?_⟩
      · intro v hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hv
        exact support e he
      · exact (continued_shell_common_mass hβ S V Vm nop last).trans h
  obtain ⟨S,V,Vm,nop,last,support,h⟩ := paid
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
  let p := nativeShellAcceptance β S V
  let common := μ.withDensity (fun z => ENNReal.ofReal (p z))
  have pb := native_shell_acceptance_bm hβ S V Vm
  have p0 (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  refine ⟨S,V,Vm,nop,last,support,common,?_,?_,?_⟩
  · have Q : common ≤ μ.withDensity (1 : PairedHistory (N+M) a n → ℝ≥0∞) := by
      apply withDensity_mono
      exact Eventually.of_forall (fun z => by
        change ENNReal.ofReal (p z) ≤ 1
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
    simpa only [withDensity_one] using Q
  · rw [stationary_shell_exchange_map hβ S V Vm nop]
    exact withDensity_mono (Eventually.of_forall (fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  · have eq : common.real Set.univ = ∫ z,p z ∂μ := by
      unfold common Measure.real
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← integral_toReal pb.1.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => ENNReal.toReal_ofReal (p0 z)
    exact eq.trans h


/-- Pay for a settled finite collar once. Its common mass propagates
through an arbitrary number of actual Wilson draws with no further
action budget. The initial charge uses the full stationary action. -/
theorem native_thermal_cut_common_after_continuation
    {β : ℝ} (hβ : 1 ≤ β) (hn : 2 ≤ n.val)
    (R H : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ R)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (matched : ∀ e ∈ H, ∀ z, selectedHeldChord R U e z = 0)
    (Q : ℝ) (Q0 : 0 ≤ Q)
    (thermal : ∀ e ∈ R \ H, β*(∫ z, (selectedHeldChord R U e z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ Q) (M : ℕ) :
    let C := ((R \ H).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
      (32*Q+8*wilsonVacuumLocalThermalConstant a)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    ∃ (S : Finset (PinnedLink (N+M) a n)) (V : ShellInteriorField S → Thread SUtwo a n)
      (common : Measure (PairedHistory (N+M) a n)),
      Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧ (∀ v ∈ S, v.1.val ≤ N) ∧
        common ≤ μ ∧ common ≤ μ.map (exchangeSelectedShell S V) ∧
        Real.exp (-C) ≤ common.real Set.univ := by
  intro C μ
  let β0 := zero_le_one.trans hβ
  obtain ⟨S,V,Vm,noParent,_,support,common,cfirst,csecond,cmass⟩ :=
    native_shell_common_after_continuation β0 R U Um guard outside M
  refine ⟨S,V,common,Vm,noParent,support,cfirst,csecond,?_⟩
  rw [cmass]
  let seed := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure seed := wilson_stationary_pair_path_probability β0 N
  let A := selectedShellLogAction β R U
  have Ab := selected_shell_log_action_bm β0 R U Um
  have absB : BM (fun z => |A z|) := by
    obtain ⟨K,hK⟩ := Ab.2
    exact ⟨Ab.1.abs,K,by simpa only [abs_abs] using hK⟩
  have cost : (∫ z,|A z| ∂seed) ≤ C :=
    selected_held_cut_action_le_sparse_thermal hn hβ R H outside U Um matched Q Q0 thermal
  have norm : (∫ _z : PairedHistory N a n,(1:ℝ) ∂seed) = 1 := by simp
  have h := contour_paid_mass_from_mean (μ := seed) (BM.const 1) absB (fun _ => zero_le_one)
    (C := C) (by simpa only [one_mul,norm,mul_one] using cost)
  simp only [norm,mul_one,one_mul] at h
  have fastB : BM (fun z => Real.exp (-|A z|)) :=
    ⟨absB.1.neg.exp,1,fun z => by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
  refine h.trans (integral_mono fastB.int (native_shell_acceptance_bm β0 R U Um).int ?_)
  intro z
  exact le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
    (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))


/-- The continued exchange has the exact orientation on an entire
closed return in the appended history. Every read may be an actual
fine descendant occurrence. The two trace reads swap because the
single appended frame cancels down to conjugacy. -/
theorem continued_shell_future_return {M : ℕ}
    (S : Finset (PinnedLink (N+M) a n))
    (V : ShellInteriorField S → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ S) (support : ∀ v ∈ S, v.1.val ≤ N)
    (z : PairedHistory (N+M) a n) (x : Site n) (w : Walk) (closed : stop x w = x)
    (future : ∀ e ∈ returnReadLinks x w, e.2 ≠ a → N < (e.1 a).val ∧ (e.1 a).val < N+M+1) :
    let y := exchangeSelectedShell S V z
    let p := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) x w
    let q := travel (HeldShellForest.nativeHistoryLinks y.1 y.2) x w
    (SUtwo.price q.1, SUtwo.price q.2) = (SUtwo.price p.2, SUtwo.price p.1) := by
  intro y p q
  have color : WilsonFineRouteColor S x w false := by
    intro e he space
    obtain ⟨lo,hi⟩ := future e he space
    refine ⟨hi,?_⟩
    simp only [Bool.false_eq_true,iff_false]
    intro hm
    exact (not_le_of_gt lo) (support _ hm)
  have eq := fine_route_exchange_read S V guard z x w false color
  dsimp only at eq
  rw [closed] at eq
  change q =
    (fineExchangeRouteFrame (V ((joinStationaryShell S).symm z).1) x)*p.swap*
      (fineExchangeRouteFrame (V ((joinStationaryShell S).symm z).1) x)⁻¹ at eq
  rw [eq]
  exact Prod.ext (SUtwo.price_conj _ _) (SUtwo.price_conj _ _)

/-! The two ends of a settled collar are exchanged; its exterior
remains fixed. Continuing this exchange concerns the original
likelihood, including the normalization and the terminal row. -/

private def continuedEndExterior (E : Finset (PinnedLink N a n))
    (x : EndFrameExterior (continuedShell E)) : EndFrameExterior E :=
  (x.1, fun v => x.2 ⟨(v.1.1.castSucc,v.1.2), fun h =>
    v.2 ((extend_mem_continued E (v.1.1.succ,v.1.2)).mp h)⟩)

def continuedEndFrame (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (x : EndFrameExterior (continuedShell E)) : Fin (N+2) → Thread SUtwo a n :=
  Fin.lastCases 1 (U (continuedEndExterior E x))

theorem continued_end_frame_measurable (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (continuedEndFrame E U) := by
  have m : Measurable (continuedEndExterior E) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun _ =>
      (measurable_pi_apply _).comp measurable_snd)
  apply measurable_pi_lambda
  intro j
  induction j using Fin.lastCases with
  | last => simp [continuedEndFrame]
  | cast j =>
    simp only [continuedEndFrame,Fin.lastCases_castSucc]
    change Measurable ((fun f : Fin (N+1) → Thread SUtwo a n => f j) ∘ U ∘ continuedEndExterior E)
    exact (measurable_pi_apply j).comp (Um.comp m)

private theorem continued_end_frame_prefix (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory (N+1) a n) (j : Fin (N+1)) :
    continuedEndFrame E U ((joinStationaryShell (continuedShell E)).symm z).2 j.castSucc =
      U ((joinStationaryShell E).symm (nativeHistoryPrefix z)).2 j := by
  simp only [continuedEndFrame,Fin.lastCases_castSucc]
  congr 2

private theorem framed_ends_parent (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) :
    (exchangeFramedEnds E u z).1 = z.1 := by
  change pinnedStripRepaintPair (u 0) (pinnedStripRepaintPair ((u 0)⁻¹) z.1) = z.1
  rcases z.1 with ⟨p,q⟩
  simp [pinnedStripRepaintPair,repaint_split,mul_inv_cancel,repaint_one]

private theorem framed_ends_link (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n) (j : Fin N) (e : Tile a n) :
    let w := (exchangeFramedEnds E u z).2 j
    (w.1 e,w.2 e) =
      if (j.succ,e) ∈ E then
        ((u j.succ e.1)⁻¹*(z.2 j).2 e*u j.succ (forward a e.1 e.2),
          u j.succ e.1*(z.2 j).1 e*(u j.succ (forward a e.1 e.2))⁻¹)
      else ((z.2 j).1 e,(z.2 j).2 e) := by
  let v := u j.succ
  let y := exchangePinnedHistory E (fun k => pinnedStripRepaintPair ((u k.succ)⁻¹) (z.2 k)) j
  change (y.1 e,(repaint a y.2 v) e) = _
  by_cases he : (j.succ,e) ∈ E
  · simp [y,v,exchangePinnedHistory,Replica.exch,he,pinnedStripRepaintPair,repaint]
  · simp [y,v,exchangePinnedHistory,Replica.exch,he,pinnedStripRepaintPair,repaint,mul_assoc]

private theorem continued_end_exchange_prefix (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory (N+1) a n) :
    nativeHistoryPrefix (exchangeSelectedFramedEnds (continuedShell E) (continuedEndFrame E U) z) =
      exchangeSelectedFramedEnds E U (nativeHistoryPrefix z) := by
  let p := nativeHistoryPrefix z
  let u := U ((joinStationaryShell E).symm p).2
  let v := continuedEndFrame E U ((joinStationaryShell (continuedShell E)).symm z).2
  apply Prod.ext
  · exact (framed_ends_parent _ v z).trans (framed_ends_parent _ u p).symm
  · funext j
    have h (e : Tile a n) :
        (((exchangeFramedEnds (continuedShell E) v z).2 j.castSucc).1 e,
          ((exchangeFramedEnds (continuedShell E) v z).2 j.castSucc).2 e) =
        (((exchangeFramedEnds E u p).2 j).1 e,((exchangeFramedEnds E u p).2 j).2 e) := by
      rw [framed_ends_link,framed_ends_link,← Fin.castSucc_succ]
      have mem : (j.succ.castSucc,e) ∈ continuedShell E ↔ (j.succ,e) ∈ E :=
        extend_mem_continued E (j.succ,e)
      have frame : v j.succ.castSucc = u j.succ := continued_end_frame_prefix E U z j.succ
      simp only [mem,frame,p,nativeHistoryPrefix]
    exact Prod.ext (funext fun e => congrArg Prod.fst (h e))
      (funext fun e => congrArg Prod.snd (h e))

private theorem framed_ends_terminal (E : Finset (PinnedLink N a n))
    (u : Fin (N+1) → Thread SUtwo a n) (z : PairedHistory N a n)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ E) :
    let w := exchangeFramedEnds E u z
    wilsonHistoryEnd w.1 w.2 = wilsonHistoryEnd z.1 z.2 := by
  cases N with
  | zero => exact framed_ends_parent E u z
  | succ N =>
    have read (e : Tile a n) := framed_ends_link E u z (Fin.last N) e
    simp only [Fin.succ_last,if_neg (outside _)] at read
    exact Prod.ext (funext fun e => congrArg Prod.fst (read e))
      (funext fun e => congrArg Prod.snd (read e))

/-- The complete signed action of the selected two-end exchange. -/
def selectedEndAction (β : ℝ) (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (z : PairedHistory N a n) : ℝ :=
  framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z

/-- The signed Wilson likelihood charge is the same function of
the old history after one real transition is appended beyond the
paid ends. The exchange leaves both endpoints of the appended
transition fixed, so its likelihood cancels. -/
theorem continued_framed_ends_undivided_action {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ E)
    (z : PairedHistory (N+1) a n) :
    selectedEndAction β (continuedShell E) (continuedEndFrame E U) z =
      selectedEndAction β E U (nativeHistoryPrefix z) := by
  let p := nativeHistoryPrefix z
  let w := exchangeSelectedFramedEnds (continuedShell E) (continuedEndFrame E U) z
  let v := exchangeSelectedFramedEnds E U p
  let K := wilsonDirectPairRow (a := a) (n := n) β
  let d (x : PairedHistory (N+1) a n) := wilsonHistoryDensity K x.1 x.2
  let d₀ (x : PairedHistory N a n) := wilsonHistoryDensity K x.1 x.2
  have oldPrefix : nativeHistoryPrefix w = v := continued_end_exchange_prefix E U z
  have ends : wilsonHistoryEnd v.1 v.2 = wilsonHistoryEnd p.1 p.2 :=
    framed_ends_terminal E _ p outside
  have last : w.2 (Fin.last N) = z.2 (Fin.last N) := by
    have eq := framed_ends_terminal (continuedShell E)
      (continuedEndFrame E U ((joinStationaryShell (continuedShell E)).symm z).2) z
      (continued_shell_terminal E)
    exact eq
  have row (x : PairedHistory (N+1) a n) :
      d x = d₀ (nativeHistoryPrefix x) *
        K (wilsonHistoryEnd (nativeHistoryPrefix x).1 (nativeHistoryPrefix x).2) (x.2 (Fin.last N)) :=
    one_more_history_row K x.1 x.2
  have new : d w = Real.exp (-selectedEndAction β (continuedShell E) (continuedEndFrame E U) z)*d z :=
    framed_end_density hβ (continuedShell E) (continued_shell_parent E guard) _ z
  have old : d₀ v = Real.exp (-selectedEndAction β E U p)*d₀ p :=
    framed_end_density hβ E guard _ p
  rw [row w,oldPrefix,ends,last,old] at new
  rw [mul_assoc,show d₀ p * K (wilsonHistoryEnd p.1 p.2) (z.2 (Fin.last N)) = d z
    from (row z).symm] at new
  have hp : 0 < d z := pinned_direct_history_density_pos hβ z.1 z.2
  exact neg_injective (Real.exp_injective (mul_right_cancel₀ hp.ne' new.symm))

private theorem nativeHistoryPrefix_preserving {β : ℝ} (hβ : 0 ≤ β) :
    MeasurePreserving (nativeHistoryPrefix (a := a) (n := n) (N := N))
      (wilsonStationaryPairPathLaw β (N+1)) (wilsonStationaryPairPathLaw β N) := by
  let P := nativeHistoryPrefix (a := a) (n := n) (N := N)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let ν := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+1)
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsProbabilityMeasure ν := wilson_stationary_pair_path_probability hβ (N+1)
  have pm : Measurable P := measurable_fst.prodMk
    (measurable_pi_lambda _ fun j => (measurable_pi_apply j.castSucc).comp measurable_snd)
  refine ⟨pm,?_⟩
  ext s hs
  rw [Measure.map_apply pm hs]
  have hb : BM (s.indicator (fun _ : PairedHistory N a n => (1:ℝ))) :=
    ⟨measurable_const.indicator hs,1,fun x => by
      by_cases h : x ∈ s <;> simp [h]⟩
  have eq := stationary_pair_last_draw_integral hβ hb
  change (∫ z,s.indicator (fun _ => (1:ℝ)) (P z) ∂ν) =
    ∫ z,s.indicator (fun _ => (1:ℝ)) z ∂μ at eq
  have pre : (fun z => s.indicator (fun _ => (1:ℝ)) (P z)) =
      (P ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases h : P z ∈ s
    · simp [h]
    · simp [h]
  simp only [pre,integral_indicator (pm hs),integral_indicator hs,integral_const,
    measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul,mul_one] at eq
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ _) |>.mp eq

/-- The accepted part of the native exchange law. -/
def nativeFramedEndsCommon (β : ℝ) (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) :
    Measure (PairedHistory N a n) :=
  (wilsonStationaryPairPathLaw β N).withDensity
    (fun z => ENNReal.ofReal (min 1 (Real.exp (-selectedEndAction β E U z))))

set_option maxHeartbeats 1000000 in
/-- The accepted measure itself, on every old cylinder, is
preserved by continuing the paid collar. -/
theorem continued_framed_ends_common_map {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ E) :
    (nativeFramedEndsCommon β (continuedShell E) (continuedEndFrame E U)).map nativeHistoryPrefix =
      nativeFramedEndsCommon β E U := by
  unfold nativeFramedEndsCommon
  simp_rw [continued_framed_ends_undivided_action hβ E U guard outside]
  have Am : Measurable (selectedEndAction β E U) :=
    (selected_framed_end_action_bm hβ E guard U Um).1
  exact map_density_composition (nativeHistoryPrefix_preserving hβ) _
    (measurable_const.min Am.neg.exp).ennreal_ofReal

set_option maxHeartbeats 1000000 in
/-- The minimum of the two densities is the greatest common
submeasure of the two native path laws. -/
theorem native_framed_ends_common_eq_inf {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ E) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    nativeFramedEndsCommon β E U = μ ⊓ μ.map (exchangeSelectedFramedEnds E U) := by
  intro μ
  let T := exchangeSelectedFramedEnds E U
  let r (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-selectedEndAction β E U z))
  have rm : Measurable r := (selected_framed_end_action_bm hβ E guard U Um).1.neg.exp.ennreal_ofReal
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have Tm : Measurable T := (exchange_selected_framed_ends_preserving hβ E U Um).measurable
  let _ : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  let _ : IsFiniteMeasure (μ ⊓ μ.map T) := isFiniteMeasure_of_le μ inf_le_left
  have tilt : μ.map T = μ.withDensity r := selected_framed_ends_exchange_map hβ E guard U Um
  have exactCommon : nativeFramedEndsCommon β E U = μ.withDensity (fun z => min 1 (r z)) := by
    unfold nativeFramedEndsCommon
    congr 1
    funext z
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  rw [exactCommon]
  apply le_antisymm
  · refine le_inf ?_ ?_
    · simpa only [withDensity_one] using (withDensity_mono (μ := μ)
        (f := fun z => min 1 (r z)) (g := 1) (Eventually.of_forall fun _ => min_le_left _ _))
    · rw [tilt]
      exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
  · have ac : μ.map T ≪ μ := by
      rw [tilt]
      exact withDensity_absolutelyContinuous _ _
    have h := measure_le_likelihood_overlap (J := μ) (K := μ ⊓ μ.map T)
      (L := μ.map T) inf_le_left inf_le_right ac
    apply h.trans_eq
    apply withDensity_congr_ae
    have rr : (μ.map T).rnDeriv μ =ᵐ[μ] r := by
      rw [tilt]
      exact Measure.rnDeriv_withDensity μ rm
    filter_upwards [rr] with z hz
    rw [hz]

set_option maxHeartbeats 1000000 in
/-- Every genuine next row keeps the end exchange, its accepted
mass and its original mean absolute action. The same addresses
are used at all horizons. -/
private theorem native_framed_ends_after_continuation {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ E) (M : ℕ) :
    ∃ (S : Finset (PinnedLink (N+M) a n))
      (V : EndFrameExterior S → Fin (N+M+1) → Thread SUtwo a n),
      Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧ (∀ e : Tile a n, (Fin.last (N+M),e) ∉ S) ∧
      (∀ v, v ∈ S ↔ ∃ u ∈ E, u.1.val = v.1.val ∧ u.2 = v.2) ∧
      (nativeFramedEndsCommon β S V).real Set.univ = (nativeFramedEndsCommon β E U).real Set.univ ∧
      (∫ z, |selectedEndAction β S V z| ∂wilsonStationaryPairPathLaw β (N+M)) =
        ∫ z, |selectedEndAction β E U z| ∂wilsonStationaryPairPathLaw β N := by
  induction M with
  | zero =>
    refine ⟨E,U,Um,guard,outside,fun v => ⟨fun hv => ⟨v,hv,rfl,rfl⟩,?_⟩,rfl,rfl⟩
    rintro ⟨u,hu,time,tile⟩
    rwa [← Prod.ext (Fin.ext time) tile]
  | succ M ih =>
    obtain ⟨S,V,Vm,nop,last,addresses,mass,action⟩ := ih
    refine ⟨continuedShell S,continuedEndFrame S V,continued_end_frame_measurable S V Vm,
      continued_shell_parent S nop,continued_shell_terminal S,?_,?_,?_⟩
    · intro v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
        exact (addresses u).mp hu
      · rintro ⟨u,hu,time,tile⟩
        have bound : v.1.val < N+M+1 := by
          have h := u.1.isLt
          omega
        let y : PinnedLink (N+M) a n := (⟨v.1.val,bound⟩,v.2)
        have hy : y ∈ S := (addresses y).mpr ⟨u,hu,time,tile⟩
        exact Finset.mem_map.mpr ⟨y,hy,Prod.ext (Fin.ext rfl) rfl⟩
    · have eq := continued_framed_ends_common_map hβ S V Vm nop last
      refine Eq.trans ?_ mass
      rw [← eq,Measure.real,Measure.real,Measure.map_apply
        (nativeHistoryPrefix_preserving (N := N+M) (a := a) (n := n) hβ).measurable MeasurableSet.univ,
        Set.preimage_univ]
    · calc
        _ = ∫ z, |selectedEndAction β S V (nativeHistoryPrefix z)|
            ∂wilsonStationaryPairPathLaw β (N+M+1) := by
          simp_rw [continued_framed_ends_undivided_action hβ S V nop last]
          rfl
        _ = ∫ z, |selectedEndAction β S V z| ∂wilsonStationaryPairPathLaw β (N+M) := by
          have ab : BM (selectedEndAction β S V) :=
            selected_framed_end_action_bm hβ S nop V Vm
          obtain ⟨C,cap⟩ := ab.2
          exact stationary_pair_last_draw_integral hβ
            ⟨ab.1.abs,C,fun z => by simpa only [abs_abs] using cap z⟩
        _ = _ := action

set_option maxHeartbeats 1000000 in
/-- Once the ends have been paid for, any number of actual rows
can be added with the same common mass and the same settled
support. The common parts also agree on the old path at each
single-row extension. -/
theorem native_framed_ends_common_after_continuation {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n) (Um : Measurable U)
    (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (outside : ∀ e : Tile a n, (Fin.last N,e) ∉ E) (M : ℕ) :
    ∃ (S : Finset (PinnedLink (N+M) a n))
      (V : EndFrameExterior S → Fin (N+M+1) → Thread SUtwo a n),
      Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧ (∀ e : Tile a n, (Fin.last (N+M),e) ∉ S) ∧
      (∀ v, v ∈ S ↔ ∃ u ∈ E, u.1.val = v.1.val ∧ u.2 = v.2) ∧
      (nativeFramedEndsCommon β S V).real Set.univ = (nativeFramedEndsCommon β E U).real Set.univ := by
  obtain ⟨S,V,Vm,parent,terminal,addresses,common,_⟩ :=
    native_framed_ends_after_continuation hβ E U Um guard outside M
  exact ⟨S,V,Vm,parent,terminal,addresses,common⟩

set_option maxHeartbeats 1100000 in
/-- Attach the same native continuation to a family of exchanges.
All likelihoods are pulled back along one physical prefix map. The
old addresses keep their ownership, and the added rows have the same
ownership in every member of the family. -/
theorem native_framed_ends_joint_continuation {β : ℝ} (hβ : 0 ≤ β)
    {I : Type*} (E : I → Finset (PinnedLink N a n))
    (U : ∀ i, EndFrameExterior (E i) → Fin (N+1) → Thread SUtwo a n)
    (Um : ∀ i, Measurable (U i)) (guard : ∀ i (e : Tile a n), (0,e) ∉ E i)
    (outside : ∀ i (e : Tile a n), (Fin.last N,e) ∉ E i) (M : ℕ) :
    ∃ P : PairedHistory (N+M) a n → PairedHistory N a n,
      MeasurePreserving P (wilsonStationaryPairPathLaw β (N+M)) (wilsonStationaryPairPathLaw β N) ∧
      (∀ z, (P z).1 = z.1 ∧ ∀ j : Fin N, (P z).2 j = z.2 (j.castAdd M)) ∧
      ∀ i, ∃ (S : Finset (PinnedLink (N+M) a n))
        (V : EndFrameExterior S → Fin (N+M+1) → Thread SUtwo a n),
        Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧
        (∀ e : Tile a n, (Fin.last (N+M),e) ∉ S) ∧
        (∀ v, v ∈ S ↔ ∃ u ∈ E i, u.1.val = v.1.val ∧ u.2 = v.2) ∧
        ∀ z, selectedEndAction β S V z = selectedEndAction β (E i) (U i) (P z) := by
  induction M with
  | zero =>
    refine ⟨id,MeasurePreserving.id _,fun _ => ⟨rfl,fun _ => rfl⟩,
      fun i => ⟨E i,U i,Um i,guard i,outside i,?_,fun _ => rfl⟩⟩
    intro v
    refine ⟨fun h => ⟨v,h,rfl,rfl⟩,?_⟩
    rintro ⟨u,hu,time,tile⟩
    rwa [← Prod.ext (Fin.ext time) tile]
  | succ M ih =>
    obtain ⟨P,Pm,reads,extend⟩ := ih
    let p := nativeHistoryPrefix (a := a) (n := n) (N := N+M)
    refine ⟨P ∘ p,Pm.comp (nativeHistoryPrefix_preserving hβ),?_,fun i => ?_⟩
    · intro z
      obtain ⟨old,rest⟩ := reads (p z)
      exact ⟨old,fun j => rest j⟩
    · obtain ⟨S,V,Vm,nop,last,addresses,action⟩ := extend i
      refine ⟨continuedShell S,continuedEndFrame S V,continued_end_frame_measurable S V Vm,
        continued_shell_parent S nop,continued_shell_terminal S,?_,fun z => ?_⟩
      · intro v
        constructor
        · intro hv
          obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
          exact (addresses u).mp hu
        · rintro ⟨u,hu,time,tile⟩
          let y : PinnedLink (N+M) a n := (⟨v.1.val,by have := u.1.isLt; omega⟩,v.2)
          have hy : y ∈ S := (addresses y).mpr ⟨u,hu,time,tile⟩
          exact Finset.mem_map.mpr ⟨y,hy,Prod.ext (Fin.ext rfl) rfl⟩
      · exact (continued_framed_ends_undivided_action hβ S V nop last z).trans (action (p z))

/-- The relative likelihood of two completed ends is preserved on
the original common part after any length of shared continuation. -/
theorem native_framed_ends_relative_continued_integral {β : ℝ} (hβ : 0 ≤ β)
    {I : Type*} (E : I → Finset (PinnedLink N a n))
    (U : ∀ i, EndFrameExterior (E i) → Fin (N+1) → Thread SUtwo a n)
    (Um : ∀ i, Measurable (U i)) (guard : ∀ i (e : Tile a n), (0,e) ∉ E i)
    (outside : ∀ i (e : Tile a n), (Fin.last N,e) ∉ E i) (M : ℕ) :
    ∃ P : PairedHistory (N+M) a n → PairedHistory N a n,
      MeasurePreserving P (wilsonStationaryPairPathLaw β (N+M)) (wilsonStationaryPairPathLaw β N) ∧
      ∃ A : I → PairedHistory (N+M) a n → ℝ,
        (∀ i, ∃ (S : Finset (PinnedLink (N+M) a n))
          (V : EndFrameExterior S → Fin (N+M+1) → Thread SUtwo a n),
          Measurable V ∧ (∀ e : Tile a n, (0,e) ∉ S) ∧
          (∀ v, v ∈ S ↔ ∃ u ∈ E i, u.1.val = v.1.val ∧ u.2 = v.2) ∧
          A i = selectedEndAction β S V) ∧
        ∀ i j, let action := fun k => selectedEndAction β (E k) (U k)
          (∫ z,min 1 (Real.exp (-A i z))*|A j z-A i z| ∂wilsonStationaryPairPathLaw β (N+M)) =
          ∫ z,min 1 (Real.exp (-action i z))*|action j z-action i z| ∂wilsonStationaryPairPathLaw β N := by
  obtain ⟨P,Pm,_,extension⟩ := native_framed_ends_joint_continuation hβ E U Um guard outside M
  let action (i : I) := selectedEndAction β (E i) (U i)
  refine ⟨P,Pm,fun i => action i ∘ P,?_,fun i j => ?_⟩
  · intro i
    obtain ⟨S,V,Vm,nop,_,addresses,act⟩ := extension i
    exact ⟨S,V,Vm,nop,addresses,(funext act).symm⟩
  · dsimp only [Function.comp_apply]
    let f (z : PairedHistory N a n) := min 1 (Real.exp (-action i z))*|action j z-action i z|
    have meas (i) : Measurable (action i) := (selected_framed_end_action_bm hβ (E i) (guard i) (U i) (Um i)).1
    have fm : Measurable f := (measurable_const.min (meas i).neg.exp).mul ((meas j).sub (meas i)).abs
    change (∫ z,f (P z) ∂wilsonStationaryPairPathLaw β (N+M)) =
      ∫ z,f z ∂wilsonStationaryPairPathLaw β N
    have fm' : AEStronglyMeasurable f ((wilsonStationaryPairPathLaw β (N+M)).map P) := by
      rw [Pm.map_eq]
      exact fm.aestronglyMeasurable
    rw [← integral_map Pm.measurable.aemeasurable fm',Pm.map_eq]

set_option maxHeartbeats 1000000 in
/-- The literal Wilson collar of a fixed stencil has a bound on its
full action at every physical horizon. The same bound pays a positive
fraction of every retained weight whose mass is at least `b`. -/
theorem wilson_stencil_ends_retained_floor_after_continuation
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val) (M : ℕ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    ∃ (E : Finset (PinnedLink (N+M) a n))
      (U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n),
      Measurable U ∧ E = pinnedStencilStrip S s (s+w) ∪ pinnedStencilStrip S t (t+w) ∧
      (∀ e : Tile a n, (0,e) ∉ E) ∧
      let C := 2*stencilEndThermalBound a S.card w
      let A := selectedEndAction β E U
      (∫ z, |A z| ∂μ) ≤ C ∧
      ∀ (W : PairedHistory (N+M) a n → ℝ), BM W →
        (∀ z, 0 ≤ W z) → (∀ z, W z ≤ 1) →
        ∀ {b : ℝ}, 0 < b → b ≤ (∫ z, W z ∂μ) →
        Real.exp (-(C/b))*(∫ z,W z ∂μ) ≤ ∫ z,W z*Real.exp (-|A z|) ∂μ := by
  intro μ
  let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
  let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
  let E := L ∪ R
  let β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 (N+M)
  obtain ⟨FL,FR,dL,dR,Vm,guard,paid⟩ :=
    wilson_stencil_ends_action_mean hn hβ S padded gap buffer short
  let V (x : EndFrameExterior E) :=
    twoEndFrames (N := N) (s+w+1) (endForestFrame FL dL x) (endForestFrame FR dR x)
  have outside (e : Tile a n) : (Fin.last N,e) ∉ E := by
    intro he
    rcases Finset.mem_union.mp he with hl|hr
    · have h := (mem_pinned_stencil_strip.mp hl).1.2
      simp only [Fin.val_last] at h
      omega
    · have h := (mem_pinned_stencil_strip.mp hr).1.2
      simp only [Fin.val_last] at h
      omega
  obtain ⟨G,U,Um,g0,_,addresses,_,action⟩ :=
    native_framed_ends_after_continuation β0 E V Vm guard outside M
  refine ⟨G,U,Um,?_,g0,?_⟩
  · ext v
    rcases v with ⟨j,e⟩
    rw [addresses]
    constructor
    · rintro ⟨⟨i,f⟩,hu,time,tile⟩
      change i.val = j.val at time
      change f = e at tile
      simpa only [E,L,R,Finset.mem_union,mem_pinned_stencil_strip,time,tile] using hu
    · intro hv
      have bound : j.val < N+1 := by
        simp only [Finset.mem_union,mem_pinned_stencil_strip] at hv
        rcases hv with h|h <;> have h' := h.1.2 <;> omega
      let u : PinnedLink N a n := (⟨j.val,bound⟩,e)
      exact ⟨u,by simpa only [u,E,L,R,Finset.mem_union,mem_pinned_stencil_strip] using hv,rfl,rfl⟩
  · intro C A
    have budget : (∫ z,|A z| ∂μ) ≤ C := action.trans_le paid
    refine ⟨budget,?_⟩
    intro W Wb W0 W1 b b0 retained
    have Ab : BM A := selected_framed_end_action_bm β0 G g0 U Um
    have absB : BM (fun z => |A z|) := by
      obtain ⟨L,cap⟩ := Ab.2
      exact ⟨Ab.1.abs,L,fun z => by simpa only [abs_abs] using cap z⟩
    have mean : (∫ z,W z*|A z| ∂μ) ≤ C := by
      refine (integral_mono (Wb.mul absB).int absB.int ?_).trans budget
      intro z
      exact mul_le_of_le_one_left (abs_nonneg _) (W1 z)
    have C0 : 0 ≤ C := (integral_nonneg fun z => abs_nonneg (A z)).trans budget
    have paid' : C ≤ (C/b)*(∫ z,W z ∂μ) := by
      calc
        C = (C/b)*b := (div_mul_cancel₀ C b0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left retained (div_nonneg C0 b0.le)
    exact contour_paid_mass_from_mean Wb absB W0 (mean.trans paid')

set_option maxHeartbeats 1000000 in
/-- The finite stencil supplies the actual seed of common mass.
The same explicit positive floor applies after every number of
native continuations at full coupling. -/
theorem wilson_stencil_ends_common_floor_after_continuation
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val) (M : ℕ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    ∃ (E : Finset (PinnedLink (N+M) a n))
      (U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n),
      Measurable U ∧ E = pinnedStencilStrip S s (s+w) ∪ pinnedStencilStrip S t (t+w) ∧
      Real.exp (-(2*stencilEndThermalBound a S.card w)) ≤
        (μ ⊓ μ.map (exchangeSelectedFramedEnds E U)).real Set.univ := by
  intro μ
  let β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 (N+M)
  obtain ⟨E,U,Um,shape,guard,_,retained⟩ :=
    wilson_stencil_ends_retained_floor_after_continuation hn hβ S padded gap buffer short M
  refine ⟨E,U,Um,shape,?_⟩
  let A := selectedEndAction β E U
  let p (z : PairedHistory (N+M) a n) := min 1 (Real.exp (-A z))
  have p0 (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have Am : Measurable A := (selected_framed_end_action_bm β0 E guard U Um).1
  have pb : BM p :=
    ⟨measurable_const.min Am.neg.exp,1,fun z => (abs_of_nonneg (p0 z)).trans_le (min_le_left _ _)⟩
  rw [← native_framed_ends_common_eq_inf β0 E U Um guard]
  have mass : (nativeFramedEndsCommon β E U).real Set.univ = ∫ z,p z ∂μ := by
    unfold nativeFramedEndsCommon Measure.real
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← integral_toReal pb.1.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (p0 _)]
    rfl
  rw [mass]
  have unitMass : (∫ _ : PairedHistory (N+M) a n, (1:ℝ) ∂μ) = 1 := by simp
  have pay := retained (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (b := 1) one_pos unitMass.ge
  change Real.exp (-(2*stencilEndThermalBound a S.card w/1))*
    (∫ _ : PairedHistory (N+M) a n, (1:ℝ) ∂μ) ≤ ∫ z,1*Real.exp (-|A z|) ∂μ at pay
  simp only [unitMass,div_one,mul_one,one_mul] at pay
  have Eb : BM (fun z => Real.exp (-|A z|)) :=
    ⟨Am.abs.neg.exp,1,fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))⟩
  exact pay.trans (integral_mono Eb.int pb.int fun z => le_min
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
    (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _))))


private theorem static_end_repaint_action_zero {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) (z : PairedHistory N a n) :
    temporalFrameAction β (fun _ => u) z = 0 := by
  let d (v : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) v.1 v.2
  have ratio := temporal_frame_repaint_density hβ (fun _ : Fin (N+1) => u) z
  change d (repaintPairedHistory u z) = Real.exp (-temporalFrameAction β (fun _ => u) z)*d z at ratio
  rw [show d (repaintPairedHistory u z) = d z from pinned_strip_repaint_density hβ u z.1 z.2] at ratio
  have eq : Real.exp (-temporalFrameAction β (fun _ => u) z) = Real.exp 0 := by
    apply mul_right_cancel₀ (pinned_direct_history_density_pos hβ z.1 z.2).ne'
    rw [Real.exp_zero,one_mul,← ratio]
  exact neg_eq_zero.mp (Real.exp_injective eq)

set_option maxHeartbeats 1050000 in
/-- One finite native collar gives the paid seed. Its frame is read
from the adjoining held plaquettes, and its budget is measured in
the complete Wilson action. -/
theorem wilson_single_stencil_action_mean
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val) :
    let E : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    ∃ U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n,
      Measurable U ∧
      (∫ z,|selectedEndAction β E U z| ∂wilsonStationaryPairPathLaw β N) ≤
        stencilEndThermalBound a S.card w := by
  classical
  intro E
  let K := stencilEndCapacity a S.card w
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have h0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability h0 N
  obtain ⟨held,charged⟩ := stencil_end_geometry_caps S buffer
  obtain ⟨F,parents,roots,depth⟩ := held_shell_forest_exists_with_depth_bound Eᶜ
    (show 0 < N by omega)
  have outside : Disjoint F.frameSupport E := Finset.disjoint_left.mpr
    (fun _ hv => Finset.mem_compl.mp (F.frameSupport_subset hv))
  let U (x : EndFrameExterior E) (_ : Fin (N+1)) := endForestFrame F outside x
  have Um : Measurable U := measurable_pi_lambda _ fun _ => end_forest_frame_measurable F outside
  refine ⟨U,Um,?_⟩
  have identity (z : PairedHistory N a n) :
      selectedEndAction β E U z = selectedShellLogAction β Eᶜ F.frame z := by
    let u := endForestFrame F outside ((joinStationaryShell E).symm z).2
    unfold selectedEndAction framedEndLogAction
    change _ + (temporalFrameAction β (fun _ => u) _-temporalFrameAction β (fun _ => u) _) = _
    rw [static_end_repaint_action_zero h0,static_end_repaint_action_zero h0,sub_self,add_zero]
    change pinnedContourLogAction β (repaintPairedHistory u⁻¹ z).1
      (repaintPairedHistory u⁻¹ z).2 E = _
    rw [← pinned_contour_action_complement β E (repaintPairedHistory u⁻¹ z)]
    exact congrArg (fun v => pinnedContourLogAction β (repaintPairedHistory v⁻¹ z).1
      (repaintPairedHistory v⁻¹ z).2 Eᶜ) (end_forest_frame_eq_native F outside z)
  simp_rw [identity]
  have thermal := stencil_end_native_bill_le hn hβ S padded buffer K short F
    (fun x => (depth x).trans held) parents roots
  have bill := native_held_cut_action_mean h0 μ Eᶜ F (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
  simp only [one_mul] at bill
  let C : ℕ := (2*K+1)^2+(2*K+1)*(w+1)
  let slow := 16*(32*(C:ℝ)^2*wilsonVacuumLocalThermalConstant a)
  let fast := 8*wilsonVacuumLocalThermalConstant a
  have H0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have slow0 : 0 ≤ slow := by dsimp [slow]; positivity
  have term0 : 0 ≤ slow+2*Real.sqrt (slow*fast) := by positivity
  change nativeHeldCutActionBill β μ Eᶜ F (fun _ => 1) ≤
    ((pinnedCutInteractions Eᶜ).card:ℝ)*(slow+2*Real.sqrt (slow*fast)) at thermal
  exact bill.trans (thermal.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast charged) term0))

private theorem native_framed_ends_common_real_eq_integral {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (Um : Measurable U) (guard : ∀ e : Tile a n, (0,e) ∉ E) :
    (nativeFramedEndsCommon β E U).real Set.univ =
      ∫ z,min 1 (Real.exp (-selectedEndAction β E U z)) ∂wilsonStationaryPairPathLaw β N := by
  let p (z : PairedHistory N a n) := min 1 (Real.exp (-selectedEndAction β E U z))
  have p0 (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have pm : Measurable p :=
    measurable_const.min (selected_framed_end_action_bm hβ E guard U Um).1.neg.exp
  unfold nativeFramedEndsCommon Measure.real
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← integral_toReal pm.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (p0 _)]
  rfl

set_option maxHeartbeats 1000000 in
/-- The same complete native common measure survives every appended
row. Its positive floor is the cost of the one paid stencil. -/
private theorem wilson_single_stencil_continued_budget_and_mass
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val) (M : ℕ) :
    let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
    ∃ U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n,
      Measurable U ∧
      (∫ z, |selectedEndAction β E U z| ∂wilsonStationaryPairPathLaw β (N+M)) ≤
        stencilEndThermalBound a S.card w ∧
      Real.exp (-stencilEndThermalBound a S.card w) ≤ (nativeFramedEndsCommon β E U).real Set.univ := by
  classical
  intro G
  let E : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have h0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability h0 N
  obtain ⟨U,Um,bill⟩ := wilson_single_stencil_action_mean hn hβ S padded buffer short
  have guard (e : Tile a n) : (0,e) ∉ E := fun h =>
    Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp h).1.1
  have outside (e : Tile a n) : (Fin.last N,e) ∉ E := fun h => by
    have ht := (mem_pinned_stencil_strip.mp h).1.2
    simp only [Fin.val_last] at ht
    omega
  obtain ⟨F,V,Vm,_,_,addresses,mass,action⟩ :=
    native_framed_ends_after_continuation h0 E U Um guard outside M
  have shape : F = G := by
    ext v
    rcases v with ⟨j,e⟩
    rw [addresses]
    constructor
    · rintro ⟨⟨i,f⟩,hu,time,tile⟩
      change i.val = j.val at time
      change f = e at tile
      simpa only [E,G,mem_pinned_stencil_strip,time,tile] using hu
    · intro hv
      have time := (mem_pinned_stencil_strip.mp hv).1.2
      let x : PinnedLink N a n := (⟨j.val,by omega⟩,e)
      exact ⟨x,by simpa only [x,E,G,mem_pinned_stencil_strip] using hv,rfl,rfl⟩
  subst F
  refine ⟨V,Vm,action.trans_le bill,?_⟩
  rw [mass,native_framed_ends_common_real_eq_integral h0 E U Um guard]
  let A := selectedEndAction β E U
  let C := stencilEndThermalBound a S.card w
  have ab : BM A := selected_framed_end_action_bm h0 E guard U Um
  obtain ⟨K,cap⟩ := ab.2
  have absB : BM (fun z => |A z|) :=
    ⟨ab.1.abs,K,fun z => by simpa only [abs_abs] using cap z⟩
  have unit : (∫ _z : PairedHistory N a n,(1:ℝ) ∂μ) = 1 := by simp
  have lower := contour_paid_mass_from_mean (μ := μ) (BM.const 1) absB (fun _ => zero_le_one)
    (C := C) (by simpa only [one_mul,unit,mul_one] using bill)
  change Real.exp (-C)*(∫ _z : PairedHistory N a n,(1:ℝ) ∂μ) ≤
    ∫ z,(1:ℝ)*Real.exp (-|A z|) ∂μ at lower
  simp only [unit,mul_one,one_mul] at lower
  have pb : BM (fun z => min 1 (Real.exp (-A z))) :=
    ⟨measurable_const.min ab.1.neg.exp,1,fun z =>
      (abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))).trans_le (min_le_left _ _)⟩
  have eb : BM (fun z => Real.exp (-|A z|)) :=
    ⟨ab.1.abs.neg.exp,1,fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))⟩
  exact lower.trans (integral_mono eb.int pb.int fun z => le_min
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
    (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _))))


set_option maxHeartbeats 1000000 in
/-- The same complete native common measure survives every appended
row. Its positive floor is the cost of the one paid stencil. -/
theorem wilson_single_stencil_common_floor_after_continuation
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val) (M : ℕ) :
    let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
    ∃ U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n,
      Measurable U ∧
      Real.exp (-stencilEndThermalBound a S.card w) ≤ (nativeFramedEndsCommon β E U).real Set.univ := by
  intro E
  obtain ⟨U,Um,_,floor⟩ :=
    wilson_single_stencil_continued_budget_and_mass hn hβ S padded buffer short M
  exact ⟨U,Um,floor⟩

private theorem common_part_map_involution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) (Tm : Measurable T) (inv : Function.Involutive T) :
    (μ ⊓ μ.map T).map T = μ ⊓ μ.map T := by
  let κ := μ ⊓ μ.map T
  have twice (ν : Measure X) : (ν.map T).map T = ν := by
    rw [Measure.map_map Tm Tm,show T ∘ T = id from funext inv,Measure.map_id]
  have sub : κ.map T ≤ κ :=
    le_inf ((Measure.map_mono inf_le_right Tm).trans_eq (twice μ))
      (Measure.map_mono inf_le_left Tm)
  exact le_antisymm sub ((twice κ).symm.le.trans (Measure.map_mono sub Tm))

/-- An odd read vanishes on the whole common part. Only its
unmatched probability contributes to the original integral. -/
theorem native_framed_ends_odd_integral_le_unmatched {β : ℝ} (hβ : 0 ≤ β)
    (E : Finset (PinnedLink N a n)) (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (Um : Measurable U) (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (f : PairedHistory N a n → ℝ) (fb : BM f) {B : ℝ} (cap : ∀ z, |f z| ≤ B)
    (odd : ∀ z, f (exchangeSelectedFramedEnds E U z) = -f z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    |∫ z,f z ∂μ| ≤ B*(1-(nativeFramedEndsCommon β E U).real Set.univ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let T := exchangeSelectedFramedEnds E U
  let κ := μ ⊓ μ.map T
  have tm : Measurable T := (exchange_selected_framed_ends_preserving hβ E U Um).measurable
  have inv : Function.Involutive T := exchange_selected_framed_ends_involutive E U
  have fix : κ.map T = κ := common_part_map_involution μ T tm inv
  have hκ : κ ≤ μ := inf_le_left
  let _ : IsFiniteMeasure κ := isFiniteMeasure_of_le μ hκ
  let ν := μ-κ
  have join : ν+κ = μ := Measure.sub_add_cancel_of_le hκ
  have hν : ν ≤ μ := by
    rw [← join]
    exact Measure.le_add_right le_rfl
  have zero : (∫ z,f z ∂κ) = 0 := by
    have h := integral_map (μ := κ) tm.aemeasurable fb.1.aestronglyMeasurable
    rw [fix] at h
    change (∫ z,f z ∂κ) = ∫ z,f (T z) ∂κ at h
    have hodd (z) : f (T z) = -f z := odd z
    simp_rw [hodd,integral_neg] at h
    linarith only [h]
  have iκ : Integrable f κ := fb.int.mono_measure hκ
  have iν : Integrable f ν := fb.int.mono_measure hν
  have reduce : (∫ z,f z ∂μ) = ∫ z,f z ∂ν := by rw [← join,integral_add_measure iν iκ,zero,add_zero]
  have total : ν.real Set.univ = 1-κ.real Set.univ := by
    unfold ν Measure.real
    rw [Measure.sub_apply MeasurableSet.univ hκ,ENNReal.toReal_sub_of_le (hκ _) (measure_ne_top μ _),
      measure_univ,ENNReal.toReal_one]
  rw [native_framed_ends_common_eq_inf hβ E U Um guard,reduce,← total]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono iν.abs (integrable_const B) cap).trans_eq (by rw [integral_const,smul_eq_mul,mul_comm]))

set_option maxHeartbeats 1000000 in
/-- A single paid source stencil reverses the whole supported gauge
read at its recorded slice. Every appended Wilson slice is left
fixed, so the common measure applies to any joint future read. -/
theorem wilson_single_stencil_common_carries_every_read
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (M : ℕ) :
    let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
    ∃ U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n,
      Measurable U ∧
      (∫ z, |selectedEndAction β E U z| ∂wilsonStationaryPairPathLaw β (N+M)) ≤
        stencilEndThermalBound a S.card w ∧
      Real.exp (-stencilEndThermalBound a S.card w) ≤ (nativeFramedEndsCommon β E U).real Set.univ ∧
      ∀ z : PairedHistory (N+M) a n,
        let y := exchangeSelectedFramedEnds E U z
        let j := anchor.castAdd M
        (∀ (f : Leaf SUtwo a n → ℝ),
          (∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) →
          (∀ v X, f (repaint a X v) = f X) →
          (f (y.2 j).1,f (y.2 j).2) = (f (z.2 j).2,f (z.2 j).1)) ∧
          ∀ i : Fin M, y.2 (i.natAdd N) = z.2 (i.natAdd N) := by
  classical
  intro E
  obtain ⟨U,Um,charge,mass⟩ :=
    wilson_single_stencil_continued_budget_and_mass hn hβ S padded buffer short M
  refine ⟨U,Um,charge,mass,fun z => ?_⟩
  intro y j
  let u := U ((joinStationaryShell E).symm z).2
  have reads (i : Fin (N+M)) (e : Tile a n) :
      ((y.2 i).1 e,(y.2 i).2 e) =
        if (i.succ,e) ∈ E then
          ((u i.succ e.1)⁻¹*(z.2 i).2 e*u i.succ (forward a e.1 e.2),
            u i.succ e.1*(z.2 i).1 e*(u i.succ (forward a e.1 e.2))⁻¹)
        else ((z.2 i).1 e,(z.2 i).2 e) := framed_ends_link E u z i e
  have on (e : Tile a n) (he : e ∈ S) : (j.succ,e) ∈ E :=
    mem_pinned_stencil_strip.mpr ⟨⟨left,right⟩,he⟩
  have fst (e : Tile a n) (he : e ∈ S) :
      (y.2 j).1 e = repaint a (z.2 j).2 (u j.succ)⁻¹ e := by
    have r := congrArg Prod.fst (reads j e)
    rw [if_pos (on e he)] at r
    simpa only [repaint,Pi.inv_apply,inv_inv] using r
  have snd (e : Tile a n) (he : e ∈ S) :
      (y.2 j).2 e = repaint a (z.2 j).1 (u j.succ) e := by
    have r := congrArg Prod.snd (reads j e)
    rw [if_pos (on e he)] at r
    simpa only [repaint] using r
  refine ⟨fun _ localRead invariant => Prod.ext ((localRead _ _ fst).trans (invariant _ _))
    ((localRead _ _ snd).trans (invariant _ _)),fun i => ?_⟩
  have off (e : Tile a n) : ((i.natAdd N).succ,e) ∉ E := fun h => by
    have ht := (mem_pinned_stencil_strip.mp h).1.2
    simp only [Fin.val_succ,Fin.val_natAdd] at ht
    omega
  have h (e : Tile a n) := (reads (i.natAdd N) e).trans (if_neg (off e))
  exact Prod.ext (funext fun e => congrArg Prod.fst (h e)) (funext fun e => congrArg Prod.snd (h e))


set_option maxHeartbeats 1000000 in
/-- A single paid source stencil reverses the whole supported gauge
read at its recorded slice. Every appended Wilson slice is left
fixed, so the common measure applies to any joint future read. -/
theorem wilson_single_stencil_common_carries_full_future
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ v X, f (repaint a X v) = f X) (M : ℕ) :
    let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
    ∃ U : EndFrameExterior E → Fin (N+M+1) → Thread SUtwo a n,
      Measurable U ∧
      (∫ z, |selectedEndAction β E U z| ∂wilsonStationaryPairPathLaw β (N+M)) ≤
        stencilEndThermalBound a S.card w ∧
      Real.exp (-stencilEndThermalBound a S.card w) ≤ (nativeFramedEndsCommon β E U).real Set.univ ∧
      ∀ z : PairedHistory (N+M) a n,
        let y := exchangeSelectedFramedEnds E U z
        let j := anchor.castAdd M
        (f (y.2 j).1,f (y.2 j).2) = (f (z.2 j).2,f (z.2 j).1) ∧
          ∀ i : Fin M, y.2 (i.natAdd N) = z.2 (i.natAdd N) := by
  intro E
  obtain ⟨U,Um,charge,mass,orient⟩ :=
    wilson_single_stencil_common_carries_every_read hn hβ S padded buffer short anchor left right M
  exact ⟨U,Um,charge,mass,fun z => ⟨(orient z).1 f localRead invariant,(orient z).2⟩⟩

set_option maxHeartbeats 1450000 in
/-- The paid future child follows two surviving source weights.
Keep the pointwise common amount after transporting one weight
through the physical exchange. The difference of the two source
weights may be measured on the whole original path. -/
theorem native_framed_ends_common_of_source_weights {Y : Type*} [MeasurableSpace Y]
    {β : ℝ} (hβ : 0 ≤ β) (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (Um : Measurable U) (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (W V : PairedHistory N a n → ℝ) (Wm : Measurable W) (Vm : Measurable V)
    (W0 : ∀ z, 0 ≤ W z) (V0 : ∀ z, 0 ≤ V z) (W1 : ∀ z, W z ≤ 1)
    (read : PairedHistory N a n → Y) (rm : Measurable read)
    (held : ∀ z, read (exchangeSelectedFramedEnds E U z) = read z) {b C : ℝ} (b0 : 0 < b) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    b ≤ (∫ z, min (W z) (V (exchangeSelectedFramedEnds E U z)) ∂μ) →
    (∫ z, |selectedEndAction β E U z| ∂μ) ≤ C →
    ∃ ν : Measure Y, ν ≤ (μ.withDensity (fun z => ENNReal.ofReal (W z))).map read ∧
      ν ≤ (μ.withDensity (fun z => ENNReal.ofReal (V z))).map read ∧
      b*Real.exp (-(C/b)) ≤ ν.real Set.univ := by
  intro μ mass budget
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let Z := PairedHistory N a n
  let T := exchangeSelectedFramedEnds E U
  let κ := nativeFramedEndsCommon β E U
  let L (z : Z) := min (W z) (V (T z))
  let R (z : Z) := L (T z)
  let ν := (κ.withDensity (fun z => ENNReal.ofReal (L z))).map read
  have tm : Measurable T := (exchange_selected_framed_ends_preserving hβ E U Um).measurable
  have inv : Function.Involutive T := exchange_selected_framed_ends_involutive E U
  have lm : Measurable L := Wm.min (Vm.comp tm)
  have L0 (z) : 0 ≤ L z := le_min (W0 z) (V0 (T z))
  have L1 (z) : L z ≤ 1 := (min_le_left _ _).trans (W1 z)
  have rV (z) : R z ≤ V z := by
    change min (W (T z)) (V (T (T z))) ≤ V z
    rw [inv z]
    exact min_le_right _ _
  have inf : κ = μ ⊓ μ.map T := native_framed_ends_common_eq_inf hβ E U Um guard
  have fix : κ.map T = κ := by
    rw [inf]
    exact common_part_map_involution μ T tm inv
  have bound : κ ≤ μ := inf.trans_le inf_le_left
  have dom (f g : Z → ℝ) (sub : ∀ z, f z ≤ g z) :
      (κ.withDensity (fun z => ENNReal.ofReal (f z))) ≤ μ.withDensity (fun z => ENNReal.ofReal (g z)) := by
    refine (withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (sub z))).trans ?_
    apply Measure.le_iff.mpr
    intro s hs
    simp only [withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono_measure bound s) le_rfl
  have advance : (κ.withDensity (fun z => ENNReal.ofReal (L z))).map T =
      κ.withDensity (fun z => ENNReal.ofReal (R z)) := by
    have hp := map_density_composition (⟨tm,fix⟩ : MeasurePreserving T κ κ)
      (fun z => ENNReal.ofReal (R z)) (lm.comp tm).ennreal_ofReal
    have equal : (fun z => ENNReal.ofReal (R (T z))) = fun z => ENNReal.ofReal (L z) := by
      funext z
      change ENNReal.ofReal (L (T (T z))) = _
      rw [inv z]
    rwa [equal] at hp
  refine ⟨ν,Measure.map_mono (dom L W (fun _ => min_le_left _ _)) rm,?_,?_⟩
  · have same :
        ((κ.withDensity (fun z => ENNReal.ofReal (L z))).map T).map read = ν := by
      rw [Measure.map_map rm tm,show read ∘ T = read from funext held]
    rw [← same,advance]
    exact Measure.map_mono (dom R V rV) rm
  · let A := selectedEndAction β E U
    let p (z : Z) := min 1 (Real.exp (-A z))
    have p0 (z) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
    have ab : BM A := selected_framed_end_action_bm hβ E guard U Um
    have pb : BM p := ⟨measurable_const.min ab.1.neg.exp,1,fun z =>
      (abs_of_nonneg (p0 z)).trans_le (min_le_left _ _)⟩
    have lB : BM L := ⟨lm,1,fun z => (abs_of_nonneg (L0 z)).trans_le (L1 z)⟩
    obtain ⟨K,cap⟩ := ab.2
    have absB : BM (fun z => |A z|) := ⟨ab.1.abs,K,fun z => by simpa only [abs_abs] using cap z⟩
    have C0 : 0 ≤ C := (integral_nonneg fun z => abs_nonneg (A z)).trans budget
    have cost : (∫ z,L z*|A z| ∂μ) ≤ (C/b)*(∫ z,L z ∂μ) := by
      refine (integral_mono (lB.mul absB).int absB.int
        (fun z => mul_le_of_le_one_left (abs_nonneg _) (L1 z))).trans (budget.trans ?_)
      exact (div_mul_cancel₀ C b0.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left mass (div_nonneg C0 b0.le))
    have pay := contour_paid_mass_from_mean (μ := μ) lB absB L0 cost
    have payB : BM (fun z => Real.exp (-|A z|)) := ⟨absB.1.neg.exp,1,fun z =>
      (abs_of_nonneg (Real.exp_nonneg _)).trans_le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))⟩
    have acceptance : (∫ z,L z*Real.exp (-|A z|) ∂μ) ≤ ∫ z,L z*p z ∂μ :=
      integral_mono (lB.mul payB).int (lB.mul pb).int fun z =>
        mul_le_mul_of_nonneg_left
          (le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
            (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))) (L0 z)
    have readMass : ν.real Set.univ = ∫ z,L z*p z ∂μ := by
      unfold ν Measure.real
      rw [Measure.map_apply rm MeasurableSet.univ,Set.preimage_univ]
      change (((μ.withDensity (fun z => ENNReal.ofReal (p z))).withDensity
        (fun z => ENNReal.ofReal (L z))) Set.univ).toReal = _
      rw [← withDensity_mul _ pb.1.ennreal_ofReal lm.ennreal_ofReal,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      have equal (z) : ((fun z => ENNReal.ofReal (p z)) * (fun z => ENNReal.ofReal (L z))) z =
          ENNReal.ofReal (L z*p z) := by
        rw [Pi.mul_apply,← ENNReal.ofReal_mul (p0 z),mul_comm]
      simp_rw [equal]
      rw [← integral_toReal (lB.mul pb).1.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (mul_nonneg (L0 _) (p0 _))]
      rfl
    rw [readMass,mul_comm]
    exact (mul_le_mul_of_nonneg_left mass (Real.exp_nonneg _)).trans (pay.trans acceptance)

set_option maxHeartbeats 1250000 in
/-- A selected live branch of the native law retains a common
future child. The two source marks exchange, and the entire
projected future is held. Restriction preserves the actual
Wilson likelihood. -/
theorem native_framed_ends_common_on_opposite_source_marks {Y : Type*} [MeasurableSpace Y]
    {β : ℝ} (hβ : 0 ≤ β) (E : Finset (PinnedLink N a n))
    (U : EndFrameExterior E → Fin (N+1) → Thread SUtwo a n)
    (Um : Measurable U) (guard : ∀ e : Tile a n, (0,e) ∉ E)
    (I J : Set (PairedHistory N a n)) (Im : MeasurableSet I) (Jm : MeasurableSet J)
    (opposite : exchangeSelectedFramedEnds E U ⁻¹' J = I)
    (read : PairedHistory N a n → Y) (rm : Measurable read)
    (held : ∀ z, read (exchangeSelectedFramedEnds E U z) = read z) {b C : ℝ} (b0 : 0 < b) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    b ≤ μ.real I →
    (∫ z, |selectedEndAction β E U z| ∂μ) ≤ C →
    ∃ ν : Measure Y, ν ≤ (μ.restrict I).map read ∧ ν ≤ (μ.restrict J).map read ∧
      b*Real.exp (-(C/b)) ≤ ν.real Set.univ := by
  intro μ mass budget
  let Z := PairedHistory N a n
  let T := exchangeSelectedFramedEnds E U
  let W := I.indicator (fun _ : Z => (1:ℝ))
  let V := J.indicator (fun _ : Z => (1:ℝ))
  have exchange (z) : V (T z) = W z := by
    have hs : T z ∈ J ↔ z ∈ I := Set.ext_iff.mp opposite z
    by_cases h : z ∈ I
    · simp [W,V,h,hs.mpr h]
    · simp [W,V,h,mt hs.mp h]
  have w0 (z) : 0 ≤ W z := by by_cases h : z ∈ I <;> simp [W,h]
  have v0 (z) : 0 ≤ V z := by by_cases h : z ∈ J <;> simp [V,h]
  have w1 (z) : W z ≤ 1 := by by_cases h : z ∈ I <;> simp [W,h]
  have piece : b ≤ (∫ z,min (W z) (V (T z)) ∂μ) := by
    simp_rw [exchange,min_self]
    have eq : (∫ z,W z ∂μ) = μ.real I := by
      rw [show W = I.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator Im,integral_const,
        measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul,mul_one]
    exact eq.symm ▸ mass
  have one (A : Set Z) (Am : MeasurableSet A) :
      μ.withDensity (fun z => ENNReal.ofReal (A.indicator (fun _ => (1:ℝ)) z)) = μ.restrict A := by
    have eq : (fun z => ENNReal.ofReal (A.indicator (fun _ => (1:ℝ)) z)) = A.indicator 1 := by
      funext z
      by_cases h : z ∈ A <;> simp [h]
    rw [eq,withDensity_indicator_one Am]
  obtain ⟨ν,left,right,paid⟩ := native_framed_ends_common_of_source_weights hβ E U Um guard
    W V (measurable_const.indicator Im) (measurable_const.indicator Jm) w0 v0 w1 read rm held b0 piece budget
  rw [one I Im] at left
  rw [one J Jm] at right
  exact ⟨ν,left,right,paid⟩

end
end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumRecutLikelihood
import Foundations.Substitutions.WilsonTick.Equipart

/-! A single recorded Wilson pivot in the frame of its preceding link.
The exchange is an involution on the original paired history and its
payment uses the incident action on the original stationary law. -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion BigOperators ENNReal
noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem single_link_energy_change_le_incident (hn : 2 ≤ n.val)
    (U : Config SUtwo n) (l : Edge (Site n)) (v : SUtwo.El) :
    |energy (Function.update U l v)-energy U| ≤
      ((Orient.through l).card:ℝ)*(returnChord v (U l))^2+Orient.fe l U := by
  let x : ℍ[ℝ] := Orient.lift (U l)
  let y : ℍ[ℝ] := Orient.lift v
  let s := star (Orient.sq U l)
  let k : ℝ := (Orient.through l).card
  let d := returnChord v (U l)
  let P := Orient.fe l U
  let r := ‖s-k • x‖
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have P0 : 0 ≤ P := Orient.fe_nonneg _ _
  have nx : ‖x‖ = 1 := Orient.lift_norm _
  have ny : ‖y‖ = 1 := Orient.lift_norm _
  have dsq : d^2 = 2-2*inner ℝ y x := by
    change ‖y-x‖^2 = _
    rw [norm_sub_sq_real,ny,nx]
    ring
  have price : P = k-inner ℝ x s := by
    have h := Orient.fe_update hn U l (Orient.lift (U l))
    rw [Orient.Φ_lift,Function.update_eq_self] at h
    exact h
  have sn : ‖s‖ ≤ k := by
    unfold s
    rw [norm_star]
    exact Orient.sq_norm_le U l
  have rSq : r^2 ≤ 2*k*P := by
    unfold r
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg k0,nx,mul_one,
      real_inner_smul_right]
    have cross : inner ℝ s x = k-P := by
      calc
        _ = inner ℝ x s := real_inner_comm _ _
        _ = _ := by linarith only [price]
    rw [cross]
    have bs := pow_le_pow_left₀ (norm_nonneg _) sn 2
    nlinarith only [bs]
  have linear : inner ℝ (x-y) (k • x) = k*d^2/2 := by
    rw [real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,nx,dsq]
    ring
  have action : energy (Function.update U l v)-energy U = inner ℝ (x-y) s := by
    have p := Orient.fe_update hn U l (Orient.lift v)
    rw [Orient.Φ_lift] at p
    rw [Orient.energy_fe (Function.update U l v) l,Orient.Eout_update,Orient.energy_fe U l]
    change Orient.fe l (Function.update U l v) = k-inner ℝ y s at p
    change Orient.Eout U l+Orient.fe l (Function.update U l v)-(Orient.Eout U l+P) = _
    rw [p,price,inner_sub_left]
    ring
  have young : d*r ≤ k*d^2/2+P := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity : 0 ≤ k*d^2/2+P)
    rw [mul_pow]
    calc
      _ ≤ d^2*(2*k*P) := mul_le_mul_of_nonneg_left rSq (sq_nonneg d)
      _ ≤ d^2*(2*k*P)+(k*d^2/2-P)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by ring
  rw [action,show s = k • x+(s-k • x) by abel,inner_add_right,linear]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ k*d^2/2)]
  have term : |inner ℝ (x-y) (s-k • x)| ≤ d*r := by
    have h := abs_real_inner_le_norm (x-y) (s-k • x)
    rw [norm_sub_rev] at h
    exact h
  change _ ≤ k*d^2+P
  linarith only [term,young]

private theorem pinned_history_link_continuous (v : PinnedLink N a n) :
    Continuous (fun w : PairedHistory N a n => pinnedHistoryLink w.1 w.2 v) := by
  rcases v with ⟨t,e⟩
  have node : Continuous (fun w : PairedHistory N a n =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 t) := by
    induction t using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  exact ((continuous_apply e).comp node.fst).prodMk ((continuous_apply e).comp node.snd)

private theorem pinned_history_link_measurable (v : PinnedLink N a n) :
    Measurable (fun w : PairedHistory N a n => pinnedHistoryLink w.1 w.2 v) :=
  (pinned_history_link_continuous v).measurable

private theorem paired_history_ext_links (w z : PairedHistory N a n)
    (h : ∀ v : PinnedLink N a n, pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v) :
    w = z := by
  apply Prod.ext
  · exact Prod.ext (funext fun e => congrArg Prod.fst (h (0,e)))
      (funext fun e => congrArg Prod.snd (h (0,e)))
  · funext j
    exact Prod.ext (funext fun e => congrArg Prod.fst (h (j.succ,e)))
      (funext fun e => congrArg Prod.snd (h (j.succ,e)))

theorem update_both_pivot_read (w : PairedHistory N a n) (j : Fin N) (e : Tile a n)
    (u v : SUtwo.El) (l : PinnedLink N a n) :
    pinnedHistoryLink w.1 (updateBothHistoryLinks w.2 j e u v) l =
      if l = (j.succ,e) then (u,v) else pinnedHistoryLink w.1 w.2 l := by
  classical
  rcases l with ⟨t,f⟩
  induction t using Fin.cases with
  | zero =>
    have ne : ((0,f) : PinnedLink N a n) ≠ (j.succ,e) := fun h =>
      Fin.succ_ne_zero j (congrArg Prod.fst h).symm
    rw [if_neg ne]
    rfl
  | succ k =>
    by_cases hk : k = j
    · subst k
      by_cases hf : f = e
      · subst f
        simp [pinnedHistoryLink,updateBothHistoryLinks]
      · simp [pinnedHistoryLink,updateBothHistoryLinks,hf]
    · simp [pinnedHistoryLink,updateBothHistoryLinks,hk,Fin.succ_inj]

/-- The pivot coordinate as a temporal plaquette based on the preceding
recorded slice. The anchor is outside the edited coordinate. -/
def pastPivotCoordinate (j : Fin N) (e : Tile a n) (w : PairedHistory N a n) : WilsonPairedLink :=
  let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
  let q := pinnedHistoryLink w.1 w.2 (j.succ,e)
  (q.1*p.1⁻¹,q.2*p.2⁻¹)

private theorem next_past_address_ne (j : Fin N) (e : Tile a n) :
    (j.castSucc,e) ≠ (j.succ,e) := by
  intro h
  have eq := congrArg (fun v : PinnedLink N a n => v.1.val) h
  simp only [Fin.val_castSucc,Fin.val_succ] at eq
  omega

/-- Exchange the two anchored pivot coordinates and restore each
sheet's own preceding link. The two records at the selected address
are the only edited variables. -/
def exchangePastPivot (j : Fin N) (e : Tile a n) (w : PairedHistory N a n) : PairedHistory N a n :=
  let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
  let v := pastPivotCoordinate j e w
  (w.1,updateBothHistoryLinks w.2 j e (v.2*p.1) (v.1*p.2))

theorem exchange_past_pivot_read (j : Fin N) (e : Tile a n) (w : PairedHistory N a n) (l : PinnedLink N a n) :
    let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
    let v := pastPivotCoordinate j e w
    let T := exchangePastPivot j e w
    pinnedHistoryLink T.1 T.2 l =
      if l = (j.succ,e) then (v.2*p.1,v.1*p.2) else pinnedHistoryLink w.1 w.2 l := by
  intro p v T
  unfold T exchangePastPivot
  exact update_both_pivot_read w j e _ _ l

theorem exchange_past_pivot_coordinate (j : Fin N) (e : Tile a n) (w : PairedHistory N a n) :
    pastPivotCoordinate j e (exchangePastPivot j e w) = (pastPivotCoordinate j e w).swap := by
  unfold pastPivotCoordinate
  rw [exchange_past_pivot_read,if_neg (next_past_address_ne j e),exchange_past_pivot_read,if_pos rfl]
  change ((_ * _) * _⁻¹, (_ * _) * _⁻¹) = (pastPivotCoordinate j e w).swap
  rcases pastPivotCoordinate j e w with ⟨u,v⟩
  exact Prod.ext (by dsimp; group) (by dsimp; group)

theorem exchange_past_pivot_involutive (j : Fin N) (e : Tile a n) :
    Function.Involutive (exchangePastPivot j e) := by
  classical
  intro w
  apply paired_history_ext_links
  intro l
  rw [exchange_past_pivot_read]
  by_cases h : l = (j.succ,e)
  · subst l
    rw [if_pos rfl,exchange_past_pivot_read,if_neg (next_past_address_ne j e),exchange_past_pivot_coordinate]
    simp [pastPivotCoordinate,mul_assoc]
  · rw [if_neg h,exchange_past_pivot_read,if_neg h]

private abbrev PivotExterior (R : Finset (PinnedLink N a n)) :=
  WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)

private theorem singleton_pivot_join_read (j : Fin N) (e : Tile a n)
    (y : PivotExterior ({(j.succ,e)} : Finset (PinnedLink N a n)))
    (z : WilsonPairedLink) (v : PinnedLink N a n) :
    let R : Finset (PinnedLink N a n) := {(j.succ,e)}
    let w := joinStationaryShell R (fun _ => z,y)
    let w0 := joinStationaryShell R (fun _ => (1 : WilsonPairedLink),y)
    pinnedHistoryLink w.1 w.2 v =
      if v = (j.succ,e) then z else pinnedHistoryLink w0.1 w0.2 v := by
  classical
  intro R w w0
  rcases v with ⟨t,f⟩
  induction t using Fin.cases with
  | zero =>
    have ne : ((0,f) : PinnedLink N a n) ≠ (j.succ,e) := fun h =>
      Fin.succ_ne_zero j (congrArg Prod.fst h).symm
    rw [if_neg ne]
    rfl
  | succ k =>
    let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R)
      (fun _ : WilsonFreeHistoryLink N a n => WilsonPairedLink)
    change E.symm (fun _ => z,y.2) (k,f) =
      if (k.succ,f) = (j.succ,e) then z else E.symm (fun _ => 1,y.2) (k,f)
    by_cases h : (k.succ,f) = (j.succ,e)
    · have yes : wilsonShellInterior R (k,f) := Finset.mem_singleton.mpr h
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos yes,if_pos h]
    · have no : ¬ wilsonShellInterior R (k,f) := fun m => h (Finset.mem_singleton.mp m)
      simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg no,if_neg h]

private theorem paired_past_swap_haar (p : WilsonPairedLink) :
    let θ := SUtwo.probHaar.prod SUtwo.probHaar
    MeasurePreserving (fun v : WilsonPairedLink =>
      (v.2*p.2⁻¹*p.1,v.1*p.1⁻¹*p.2)) θ θ := by
  intro θ
  let A := fun v : SUtwo.El => v*(p.2⁻¹*p.1)
  let B := fun v : SUtwo.El => v*(p.1⁻¹*p.2)
  have eq : (fun v : WilsonPairedLink => (v.2*p.2⁻¹*p.1,v.1*p.1⁻¹*p.2)) =
      (Prod.map A B) ∘ Prod.swap := by
    funext v
    exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  rw [eq]
  have ap : MeasurePreserving A SUtwo.probHaar SUtwo.probHaar :=
    measurePreserving_mul_right SUtwo.probHaar (p.2⁻¹*p.1)
  have bp : MeasurePreserving B SUtwo.probHaar SUtwo.probHaar :=
    measurePreserving_mul_right SUtwo.probHaar (p.1⁻¹*p.2)
  exact (ap.prod bp).comp (Measure.measurePreserving_swap (μ := SUtwo.probHaar) (ν := SUtwo.probHaar))

/-- The current link relative to an anchor on the retained history. -/
def historyPivotFrameRead (j : Fin N) (e : Tile a n)
    (anchor : PairedHistory N a n → WilsonPairedLink) (w : PairedHistory N a n) : WilsonPairedLink :=
  let p := anchor w
  let q := pinnedHistoryLink w.1 w.2 (j.succ,e)
  (q.1*p.1⁻¹,q.2*p.2⁻¹)

/-- Swap the two pivot values in their respective retained frames. -/
def exchangeHistoryPivot (j : Fin N) (e : Tile a n)
    (anchor : PairedHistory N a n → WilsonPairedLink) (w : PairedHistory N a n) : PairedHistory N a n :=
  let p := anchor w
  let z := historyPivotFrameRead j e anchor w
  (w.1,updateBothHistoryLinks w.2 j e (z.2*p.1) (z.1*p.2))

theorem exchange_history_pivot_frame_read (j : Fin N) (e : Tile a n)
    (anchor : PairedHistory N a n → WilsonPairedLink) (w : PairedHistory N a n) (l : PinnedLink N a n) :
    let p := anchor w
    let v := historyPivotFrameRead j e anchor w
    let T := exchangeHistoryPivot j e anchor w
    pinnedHistoryLink T.1 T.2 l =
      if l = (j.succ,e) then (v.2*p.1,v.1*p.2) else pinnedHistoryLink w.1 w.2 l := by
  intro p v T
  unfold T exchangeHistoryPivot
  exact update_both_pivot_read w j e _ _ l

theorem exchange_history_pivot_coordinate (j : Fin N) (e : Tile a n)
    (anchor : PairedHistory N a n → WilsonPairedLink)
    (frozen : ∀ (w : PairedHistory N a n) u v,
      anchor (w.1,updateBothHistoryLinks w.2 j e u v) = anchor w)
    (w : PairedHistory N a n) :
    historyPivotFrameRead j e anchor (exchangeHistoryPivot j e anchor w) =
      (historyPivotFrameRead j e anchor w).swap := by
  have p : anchor (exchangeHistoryPivot j e anchor w) = anchor w := frozen w _ _
  unfold historyPivotFrameRead
  rw [p,exchange_history_pivot_frame_read,if_pos rfl]
  change ((_ * _) * _⁻¹, (_ * _) * _⁻¹) = (historyPivotFrameRead j e anchor w).swap
  rcases historyPivotFrameRead j e anchor w with ⟨u,v⟩
  exact Prod.ext (by dsimp; group) (by dsimp; group)

theorem exchange_history_pivot_involutive (j : Fin N) (e : Tile a n)
    (anchor : PairedHistory N a n → WilsonPairedLink)
    (frozen : ∀ (w : PairedHistory N a n) u v,
      anchor (w.1,updateBothHistoryLinks w.2 j e u v) = anchor w) :
    Function.Involutive (exchangeHistoryPivot j e anchor) := by
  classical
  intro w
  apply paired_history_ext_links
  intro l
  rw [exchange_history_pivot_frame_read]
  by_cases h : l = (j.succ,e)
  · subst l
    have p : anchor (exchangeHistoryPivot j e anchor w) = anchor w := frozen w _ _
    rw [if_pos rfl,p,exchange_history_pivot_coordinate j e anchor frozen]
    simp [historyPivotFrameRead,mul_assoc]
  · rw [if_neg h,exchange_history_pivot_frame_read,if_neg h]

set_option maxHeartbeats 950000 in
/-- A retained frame can depend on the other recorded coordinates.
Each conditional exchange preserves its original pair of Haar draws. -/
theorem exchange_history_pivot_reference_preserving {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (e : Tile a n) (anchor : PairedHistory N a n → WilsonPairedLink)
    (am : Measurable anchor) (frozen : ∀ (w : PairedHistory N a n) u v,
      anchor (w.1,updateBothHistoryLinks w.2 j e u v) = anchor w) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let prior := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangeHistoryPivot j e anchor) prior prior := by
  classical
  intro ν ρ prior
  let R : Finset (PinnedLink N a n) := {(j.succ,e)}
  let _ : DecidablePred (wilsonShellInterior R) :=
    fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : Unique {v // wilsonShellInterior R v} :=
    ⟨⟨(j,e),Finset.mem_singleton_self _⟩,fun v => Subtype.ext (by
      obtain ⟨⟨i,l⟩,hm⟩ := v
      have eq : (i.succ,l) = (j.succ,e) := Finset.mem_singleton.mp hm
      change (i,l) = (j,e)
      have same : l = e := congrArg Prod.snd eq
      exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst eq)) same)⟩
  let _ : Fintype {v // wilsonShellInterior R v} := Subtype.fintype _
  let _ : IsProbabilityMeasure exterior := by unfold exterior; infer_instance
  let E := (MeasurableEquiv.funUnique {v // wilsonShellInterior R v} WilsonPairedLink).symm
  let J : (PivotExterior R × WilsonPairedLink) ≃ᵐ PairedHistory N a n :=
    MeasurableEquiv.prodComm.trans ((E.prodCongr (MeasurableEquiv.refl _)).trans (joinStationaryShell R))
  have eval : MeasurePreserving E.symm (Measure.pi fun _ : {v // wilsonShellInterior R v} => θ) θ :=
    measurePreserving_eval (fun _ : {v // wilsonShellInterior R v} => θ) default
  have jm : MeasurePreserving J (exterior.prod θ) prior :=
    (join_stationary_shell_preserving R (ρ.prod ρ)).comp
      ((eval.symm.prod (MeasurePreserving.id exterior)).comp Measure.measurePreserving_swap)
  let P (y : PivotExterior R) := anchor (J (y,1))
  have pm : Measurable P := am.comp (J.measurable.comp (measurable_id.prodMk measurable_const))
  let G (y : PivotExterior R) (v : WilsonPairedLink) :=
    (v.2*(P y).2⁻¹*(P y).1,v.1*(P y).1⁻¹*(P y).2)
  have gm : Measurable (Function.uncurry G) := by
    let pm' := pm.comp (measurable_fst : Measurable (Prod.fst :
      PivotExterior R × WilsonPairedLink → PivotExterior R))
    exact ((measurable_snd.snd.mul pm'.snd.inv).mul pm'.fst).prodMk
      ((measurable_snd.fst.mul pm'.fst.inv).mul pm'.snd)
  have localHaar (y : PivotExterior R) : MeasurePreserving (G y) θ θ :=
    paired_past_swap_haar (P y)
  let T (q : PivotExterior R × WilsonPairedLink) := (q.1,G q.1 q.2)
  have preserve : MeasurePreserving T (exterior.prod θ) (exterior.prod θ) :=
    (MeasurePreserving.id exterior).skew_product gm
      (Eventually.of_forall fun y => (localHaar y).map_eq)
  have eq : J ∘ T ∘ J.symm = exchangeHistoryPivot j e anchor := by
    funext w
    obtain ⟨⟨y,z⟩,rfl⟩ := J.surjective w
    simp only [Function.comp_apply,J.symm_apply_apply]
    change J (y,G y z) = exchangeHistoryPivot j e anchor (J (y,z))
    apply paired_history_ext_links
    intro v
    have a (u : WilsonPairedLink) (l : PinnedLink N a n) :
        pinnedHistoryLink (J (y,u)).1 (J (y,u)).2 l =
          if l = (j.succ,e) then u else pinnedHistoryLink (J (y,1)).1 (J (y,1)).2 l :=
      singleton_pivot_join_read j e y u l
    have replace : (J (y,z)) = ((J (y,1)).1,updateBothHistoryLinks (J (y,1)).2 j e z.1 z.2) := by
      apply paired_history_ext_links
      intro l
      rw [a z l,update_both_pivot_read (J (y,1))]
    have sameAnchor : anchor (J (y,z)) = P y := by rw [replace,frozen]
    have value : historyPivotFrameRead j e anchor (J (y,z)) =
        (z.1*(P y).1⁻¹,z.2*(P y).2⁻¹) := by
      unfold historyPivotFrameRead
      rw [sameAnchor,a z _,if_pos rfl]
    rw [a (G y z) _,exchange_history_pivot_frame_read]
    by_cases isPivot : v = (j.succ,e)
    · rw [if_pos isPivot,if_pos isPivot,sameAnchor,value]
    · rw [if_neg isPivot,if_neg isPivot]
      exact ((a z v).trans (if_neg isPivot)).symm
  rw [← eq]
  exact jm.comp (preserve.comp jm.symm)

/-- The exchange preserves the original product reference measure,
with the vacuum parent and preceding link held fixed in the fibre. -/
theorem exchange_past_pivot_reference_preserving {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (e : Tile a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let prior := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangePastPivot j e) prior prior := by
  let anchor (w : PairedHistory N a n) := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
  exact exchange_history_pivot_reference_preserving hβ j e anchor
    (pinned_history_link_measurable _) (fun w u v => by
      change pinnedHistoryLink w.1 (updateBothHistoryLinks w.2 j e u v) (j.castSucc,e) =
        pinnedHistoryLink w.1 w.2 (j.castSucc,e)
      rw [update_both_pivot_read,if_neg (next_past_address_ne j e)])

private theorem single_history_pivot_action (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (u : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    wilsonHistoryDensity (temporalRow β) p (Function.update q j (Function.update (q j) e u)) =
      Real.exp (-β*(energy (Function.update W l u)-energy W))*wilsonHistoryDensity (temporalRow β) p q := by
  intro X Z W l
  have ratio := wilson_middle_link_gibbs_ratio hn hβ p q j room e u
  dsimp only at ratio
  apply (mul_right_cancel₀ (show bare β W ≠ 0 from (Real.exp_pos _).ne'))
  refine ratio.trans ?_
  unfold bare
  rw [mul_right_comm,← Real.exp_add,mul_comm]
  congr 2
  ring

private theorem update_both_history_project (w : PairedHistory N a n)
    (j : Fin N) (e : Tile a n) (u v : SUtwo.El) :
    (fun i => (updateBothHistoryLinks w.2 j e u v i).1) =
      Function.update (fun i => (w.2 i).1) j (Function.update (w.2 j).1 e u) ∧
    (fun i => (updateBothHistoryLinks w.2 j e u v i).2) =
      Function.update (fun i => (w.2 i).2) j (Function.update (w.2 j).2 e v) := by
  constructor <;> funext i <;> by_cases h : i = j <;> simp [updateBothHistoryLinks,h]

/-- The actual action of the pivot exchange is the change in its two
three-slice Wilson windows. All other action terms cancel. -/
def pastPivotAction (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
  let v := pastPivotCoordinate j e w
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  β*((energy (Function.update X l (v.2*p.1))-energy X)+
    (energy (Function.update Y l (v.1*p.2))-energy Y))

/-- The action for replacing a pivot in each sheet of the original
history. Its windows contain exactly the incident action terms. -/
def historyPivotUpdateAction (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) (u v : SUtwo.El) : ℝ :=
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  β*((energy (Function.update X l u)-energy X)+(energy (Function.update Y l v)-energy Y))

theorem history_pivot_update_density (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) (u v : SUtwo.El) :
    wilsonHistoryDensity (wilsonDirectPairRow β) w.1 (updateBothHistoryLinks w.2 j e u v) =
      Real.exp (-historyPivotUpdateAction β j room e w u v)*
        wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 := by
  have q := update_both_history_project w j e u v
  rw [paired_history_density_product,paired_history_density_product,q.1,q.2]
  have prior (s : Fin (N+1)) :
      Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun j => (w.2 j).1) s =
        (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s).1 ∧
      Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.2 (fun j => (w.2 j).2) s =
        (Fin.cons (α := fun _ => WilsonSlicePair a n) (swapPairedHistory w).1 (swapPairedHistory w).2 s).1 := by
    induction s using Fin.cases <;> exact ⟨rfl,rfl⟩
  have p1 := single_history_pivot_action hn hβ w.1.1 (fun j => (w.2 j).1) j room e u
  have p2 := single_history_pivot_action hn hβ w.1.2 (fun j => (w.2 j).2) j room e v
  dsimp only at p1 p2
  rw [(prior j.castSucc).1] at p1
  rw [(prior j.castSucc).2] at p2
  rw [p1,p2]
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let A := energy (Function.update X l u)-energy X
  let B := energy (Function.update Y l v)-energy Y
  let c := wilsonHistoryDensity (temporalRow β) w.1.1 (fun j => (w.2 j).1)
  let d := wilsonHistoryDensity (temporalRow β) w.1.2 (fun j => (w.2 j).2)
  change (Real.exp (-β*A)*c)*(Real.exp (-β*B)*d) = Real.exp (-(β*(A+B)))*(c*d)
  rw [show -(β*(A+B)) = -β*A + -β*B by ring,Real.exp_add]
  ring

theorem exchange_past_pivot_density (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    let T := exchangePastPivot j e w
    wilsonHistoryDensity (wilsonDirectPairRow β) T.1 T.2 =
      Real.exp (-pastPivotAction β j room e w)*wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 :=
  history_pivot_update_density hn hβ j room e w _ _

theorem exchange_past_pivot_map (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map (exchangePastPivot j e) =
      μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-pastPivotAction β j room e w))) :=
  stationary_involution_exchange_map hβ _ _
    (exchange_past_pivot_reference_preserving hβ j e) (exchange_past_pivot_involutive j e)
    (exchange_past_pivot_density hn hβ j room e)

private def pastPivotIncident (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  Orient.fe l (firstHistoryMiddleWindow j room w)+
    Orient.fe l (firstHistoryMiddleWindow j room (swapPairedHistory w))

private def pastPivotAnchorPrice (j : Fin N) (e : Tile a n) (w : PairedHistory N a n) : ℝ :=
  SUtwo.price (pastPivotCoordinate j e w).1+SUtwo.price (pastPivotCoordinate j e w).2

theorem past_pivot_action_le_incident (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    |pastPivotAction β j room e w| ≤
      β*(pastPivotIncident j room e w+48*pastPivotAnchorPrice j e w) := by
  let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
  let q := pinnedHistoryLink w.1 w.2 (j.succ,e)
  let v := pastPivotCoordinate j e w
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have readX : X l = q.1 := first_history_middle_window_link (by omega : 2 ≤ n.val) j room e w
  have readY : Y l = q.2 := first_history_middle_window_link (by omega : 2 ≤ n.val) j room e (swapPairedHistory w)
  have pX : v.1*p.1 = q.1 := by unfold v pastPivotCoordinate p q; dsimp only; group
  have pY : v.2*p.2 = q.2 := by unfold v pastPivotCoordinate p q; dsimp only; group
  let d := returnChord v.1 v.2
  have cX : returnChord (v.2*p.1) (X l) = d := by
    rw [readX,← pX,returnChord_right,returnChord_symm v.2 v.1]
  have cY : returnChord (v.1*p.2) (Y l) = d := by
    rw [readY,← pY,returnChord_right]
  have Dsq : d^2 ≤ 4*pastPivotAnchorPrice j e w := by
    have h := returnChord_triangle v.1 1 v.2
    rw [returnChord_symm 1 v.2] at h
    have sq := pow_le_pow_left₀ (show 0 ≤ d from norm_nonneg _) h 2
    change d^2 ≤ 4*(SUtwo.price v.1+SUtwo.price v.2)
    nlinarith only [sq,return_chord_identity_sq v.1,return_chord_identity_sq v.2,
      sq_nonneg (returnChord v.1 1-returnChord v.2 1)]
  have aX := single_link_energy_change_le_incident (by omega : 2 ≤ n.val) X l (v.2*p.1)
  have aY := single_link_energy_change_le_incident (by omega : 2 ≤ n.val) Y l (v.1*p.2)
  rw [cX] at aX
  rw [cY] at aY
  have count : ((Orient.through l).card:ℝ) ≤ 6 :=
    by exact_mod_cast Orient.wilson_through_card_six l
  have cap := mul_le_mul_of_nonneg_right count (sq_nonneg d)
  change |β*((energy (Function.update X l (v.2*p.1))-energy X)+
    (energy (Function.update Y l (v.1*p.2))-energy Y))| ≤
      β*(Orient.fe l X+Orient.fe l Y+48*pastPivotAnchorPrice j e w)
  rw [abs_mul,abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  refine (abs_add_le _ _).trans ?_
  linarith only [aX,aY,cap,Dsq]

/-- The unnormalized incident and anchoring plaquette budget. -/
def pastPivotBudget (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  β*(pastPivotIncident j room e w+48*pastPivotAnchorPrice j e w)

private theorem past_pivot_budget_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    0 ≤ pastPivotBudget β j room e w := by
  unfold pastPivotBudget pastPivotIncident pastPivotAnchorPrice
  exact mul_nonneg hβ (add_nonneg (add_nonneg (Orient.fe_nonneg _ _) (Orient.fe_nonneg _ _))
    (mul_nonneg (by norm_num) (add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1)))

private theorem past_pivot_coordinate_continuous (j : Fin N) (e : Tile a n) :
    Continuous (pastPivotCoordinate j e) := by
  have prev := pinned_history_link_continuous (j.castSucc,e)
  have curr := pinned_history_link_continuous (j.succ,e)
  exact (curr.fst.mul prev.fst.inv).prodMk (curr.snd.mul prev.snd.inv)

private theorem past_pivot_bm_of_continuous {f : PairedHistory N a n → ℝ} (fc : Continuous f) :
    BM f := by
  obtain ⟨U,hU⟩ := (isCompact_univ.image fc.abs).bddAbove
  exact ⟨fc.measurable,U,fun w => hU ⟨w,Set.mem_univ _,rfl⟩⟩

private theorem past_pivot_budget_bm (β : ℝ) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) : BM (pastPivotBudget β j room e) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have fc : Continuous (fun w : PairedHistory N a n => Orient.fe l (firstHistoryMiddleWindow j room w)) :=
    (Orient.fe_cont l).comp (first_history_middle_window_continuous j room)
  have swapC : Continuous (swapPairedHistory (N := N) (a := a) (n := n)) := by
    exact (continuous_swap.comp continuous_fst).prodMk
      (continuous_pi fun j => continuous_swap.comp ((continuous_apply j).comp continuous_snd))
  have h := past_pivot_coordinate_continuous j e
  have p : Continuous (pastPivotAnchorPrice j e) :=
    (SUtwo.continuous_price.comp h.fst).add (SUtwo.continuous_price.comp h.snd)
  apply past_pivot_bm_of_continuous
  unfold pastPivotBudget pastPivotIncident
  exact continuous_const.mul ((fc.add (fc.comp swapC)).add (continuous_const.mul p))

private theorem past_pivot_anchor_first_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (e : Tile a n) :
    β*(∫ w : PairedHistory N a n, SUtwo.price (pastPivotCoordinate j e w).1
      ∂wilsonStationaryPairPathLaw β N) ≤ 2*wilsonVacuumLocalThermalConstant a := by
  let F (p : Leaf SUtwo a n × Leaf SUtwo a n) := SUtwo.price (connect a p.1 p.2 1 e)
  have con : Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n => connect a p.1 p.2 1 e) := by
    unfold connect
    fun_prop
  have cF : Continuous F := SUtwo.continuous_price.comp con
  have fb : BM F := ⟨cF.measurable,2,fun w => by
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2⟩
  have read (w : PairedHistory N a n) :
      let node := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
      SUtwo.price (pastPivotCoordinate j e w).1 = F ((node j.castSucc).1,(node j.succ).1) := by
    intro node
    unfold F pastPivotCoordinate
    change SUtwo.price ((node j.succ).1 e*((node j.castSucc).1 e)⁻¹) = _
    simp only [connect,Pi.one_apply,mul_one,inv_one]
    rw [← SUtwo.price_inv ((node j.succ).1 e*((node j.castSucc).1 e)⁻¹),mul_inv_rev,inv_inv]
  simp_rw [read]
  rw [wilson_stationary_pair_path_adjacent_first_mean (zero_le_one.trans hβ) j fb]
  have cap := wilson_vacuum_temporal_link_uniform_thermal_mean hn hβ e
  dsimp [F] at cap ⊢
  linarith only [cap]

private theorem past_pivot_budget_mean (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    (∫ w,pastPivotBudget β j room e w ∂wilsonStationaryPairPathLaw β N) ≤
      240*wilsonVacuumLocalThermalConstant a := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let E₁ (w : PairedHistory N a n) := Orient.fe l (firstHistoryMiddleWindow j room w)
  let P₁ (w : PairedHistory N a n) := SUtwo.price (pastPivotCoordinate j e w).1
  have eb : BM E₁ := past_pivot_bm_of_continuous
    ((Orient.fe_cont l).comp (first_history_middle_window_continuous j room))
  have pb : BM P₁ := past_pivot_bm_of_continuous
    (SUtwo.continuous_price.comp (past_pivot_coordinate_continuous j e).fst)
  have swapM : Measurable (swapPairedHistory (N := N) (a := a) (n := n)) :=
    (measurable_swap.comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun j => measurable_swap.comp ((measurable_pi_apply j).comp measurable_snd))
  have same (w : PairedHistory N a n) (v : PinnedLink N a n) :
      pinnedHistoryLink (swapPairedHistory w).1 (swapPairedHistory w).2 v =
        (pinnedHistoryLink w.1 w.2 v).swap := by
    rcases v with ⟨t,e⟩
    induction t using Fin.cases <;> rfl
  have anchor (w : PairedHistory N a n) :
      pastPivotAnchorPrice j e w = P₁ w+P₁ (swapPairedHistory w) := by
    unfold pastPivotAnchorPrice P₁ pastPivotCoordinate
    rw [same,same]
    rfl
  have inc := wilson_middle_window_incident_thermal_mean (a := a) (n := n) hn hβ j room e
  change β*(∫ w,E₁ w ∂μ) ≤ 24*wilsonVacuumLocalThermalConstant a at inc
  have anc := past_pivot_anchor_first_mean (by omega : 2 ≤ n.val) hβ j e
  change β*(∫ w,P₁ w ∂μ) ≤ 2*wilsonVacuumLocalThermalConstant a at anc
  simp_rw [pastPivotBudget,pastPivotIncident,anchor]
  change (∫ w,β*(E₁ w+E₁ (swapPairedHistory w)+48*(P₁ w+P₁ (swapPairedHistory w))) ∂μ) ≤ _
  have Ei : Integrable (fun w => E₁ w+E₁ (swapPairedHistory w)) μ :=
    eb.int.add ((Replica.bm_comp eb swapM).int (μ := μ))
  have Pi : Integrable (fun w => P₁ w+P₁ (swapPairedHistory w)) μ :=
    pb.int.add ((Replica.bm_comp pb swapM).int (μ := μ))
  rw [integral_const_mul,integral_add Ei (Pi.const_mul 48),integral_const_mul,
    integral_add eb.int (Replica.bm_comp eb swapM).int,integral_add pb.int (Replica.bm_comp pb swapM).int,
    wilson_stationary_pair_swap_mean (zero_le_one.trans hβ) eb,
    wilson_stationary_pair_swap_mean (zero_le_one.trans hβ) pb]
  linarith only [inc,anc]

/-- A genuine buffered pivot has an unnormalized overlap payment.
The coefficient depends only on the local Wilson thermal constant.
The weight may be the mass surviving earlier contour exchanges. -/
theorem past_pivot_paid_mass (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ w, 0 ≤ W w) (w1 : ∀ w, W w ≤ 1) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let t := ∫ w,W w ∂μ
    0 < t →
      t*Real.exp (-(240*wilsonVacuumLocalThermalConstant a/t)) ≤
        ∫ w,W w*min 1 (Real.exp (-pastPivotAction β j room e w)) ∂μ := by
  intro μ t t0
  let hβ0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ0 N
  let B := pastPivotBudget β j room e
  have bb : BM B := past_pivot_budget_bm β j room e
  have b0 (w) : 0 ≤ B w := past_pivot_budget_nonneg hβ0 j room e w
  have budget := past_pivot_budget_mean hn hβ j room e
  have compare := integral_mono (wb.mul bb).int (bb.int (μ := μ)) fun w =>
    (mul_le_mul_of_nonneg_right (w1 w) (b0 w)).trans_eq (one_mul _)
  have mean : (∫ w,W w*B w ∂μ) ≤ (240*wilsonVacuumLocalThermalConstant a/t)*t := by
    rw [div_mul_cancel₀ _ t0.ne']
    exact compare.trans budget
  have pay := contour_paid_mass_from_mean wb bb w0 mean
  let A := pastPivotAction β j room e
  have ratioM : Measurable (fun w => Real.exp (-A w)) := by
    let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
    have dm : Measurable d := (history_density_joint_bm _ (direct_pair_row_bm hβ0) N).1
    have tm := (exchange_past_pivot_reference_preserving hβ0 j e).measurable
    have ratio (w) : Real.exp (-A w) = d (exchangePastPivot j e w)/d w :=
      (eq_div_iff (pinned_direct_history_density_pos hβ0 w.1 w.2).ne').2
        (exchange_past_pivot_density hn hβ0 j room e w).symm
    simp_rw [ratio]
    exact (dm.comp tm).div dm
  have fastB : BM (fun w => Real.exp (-B w)) :=
    ⟨bb.1.neg.exp,1,fun w => by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 w))⟩
  have acceptB : BM (fun w => min 1 (Real.exp (-A w))) :=
    ⟨measurable_const.min ratioM,1,fun w => by
      rw [abs_of_nonneg (le_min zero_le_one (Real.exp_pos _).le)]
      exact min_le_left _ _⟩
  rw [mul_comm]
  exact pay.trans (integral_mono (wb.mul fastB).int (wb.mul acceptB).int (fun w =>
    mul_le_mul_of_nonneg_left (le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 w)))
      (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans
        (past_pivot_action_le_incident hn hβ0 j room e w))))) (w0 w)))

/-- A native past-frame exchange swaps the central coordinate of
every licensed ordered read through its pivot. The original prefix
and suffix transports remain as the endpoint frames. -/
theorem exchange_past_pivot_ordered_return
    (j : Fin N) (inside : j.val+1 < n.val) (e : Tile a n) (r : OrderedReturnOccurrence n)
    (pivot : r.pivot = (plane a ((j.val+1 : ℕ) : Per n) e.1,e.2.val))
    (positive : r.step.neg = false)
    (lead_free : r.pivot ∉ returnReadLinks r.base r.lead)
    (trail_free : r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail)
    (w : PairedHistory N a n) :
    let U := stationaryHistoryTorusField w.1.1 (fun i => (w.2 i).1)
    let V := stationaryHistoryTorusField w.1.2 (fun i => (w.2 i).2)
    let p := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
    let v := pastPivotCoordinate j e w
    let T := exchangePastPivot j e w
    (travel (stationaryHistoryTorusField T.1.1 (fun i => (T.2 i).1)) r.base r.word,
     travel (stationaryHistoryTorusField T.1.2 (fun i => (T.2 i).2)) r.base r.word) =
      (r.before U*v.2*(p.1*r.after U),r.before V*v.1*(p.2*r.after V)) := by
  intro U V p v T
  have shifts := update_both_history_project w j e (v.2*p.1) (v.1*p.2)
  have first : stationaryHistoryTorusField T.1.1 (fun i => (T.2 i).1) =
      Function.update U r.pivot (v.2*p.1) := by
    unfold T exchangePastPivot
    rw [shifts.1,stationary_history_torus_field_update _ _ j inside,← pivot]
  have second : stationaryHistoryTorusField T.1.2 (fun i => (T.2 i).2) =
      Function.update V r.pivot (v.1*p.2) := by
    unfold T exchangePastPivot
    rw [shifts.2,stationary_history_torus_field_update _ _ j inside,← pivot]
  rw [first,second,r.read_update U lead_free trail_free,r.read_update V lead_free trail_free]
  simp [positive,mul_assoc]

/-- A common submeasure for the anchored exchange on the native Gibbs
law. Any measurable read of the same histories inherits this common
mass by pushforward. -/
theorem past_pivot_common_measure (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let κ := μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-pastPivotBudget β j room e w)))
    κ ≤ μ ∧ κ ≤ μ.map (exchangePastPivot j e) ∧
      ENNReal.ofReal (Real.exp (-(240*wilsonVacuumLocalThermalConstant a))) ≤ κ Set.univ := by
  intro μ κ
  have hb := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hb N
  have b0 (w : PairedHistory N a n) : 0 ≤ pastPivotBudget β j room e w :=
    past_pivot_budget_nonneg hb j room e w
  refine ⟨?_,?_,?_⟩
  · have bound : κ ≤ μ.withDensity 1 := by
      refine withDensity_mono (Eventually.of_forall fun w => ?_)
      change ENNReal.ofReal (Real.exp (-pastPivotBudget β j room e w)) ≤ 1
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 w)))
    simpa only [withDensity_one] using bound
  · rw [exchange_past_pivot_map hn hb j room e]
    exact withDensity_mono (Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans (past_pivot_action_le_incident hn hb j room e w)))))
  · let B := pastPivotBudget β j room e
    have Bb := past_pivot_budget_bm β j room e
    have bound := contour_paid_mass_from_mean (μ := μ) (BM.const 1) Bb (fun _ => zero_le_one)
      (C := 240*wilsonVacuumLocalThermalConstant a) (by simpa using past_pivot_budget_mean hn hβ j room e)
    change ENNReal.ofReal _ ≤ μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-B w))) Set.univ
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (show Integrable (fun w => Real.exp (-B w)) μ from
          (show BM (fun w => Real.exp (-B w)) from
            ⟨Bb.1.neg.exp,1,fun w => by
              rw [abs_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 w))⟩).int)
        (Eventually.of_forall fun w => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (by simpa using bound)

/-- A spatial chart address strictly between the parent and terminal
slices is a native free link with both temporal neighbors recorded. -/
theorem interior_spatial_address_is_buffered_pivot
    (l : Edge (Site n)) (space : l.2 ≠ a) (early : 0 < (l.1 a).val) (late : (l.1 a).val < N) :
    ∃ (j : Fin N) (_room : j.val+1 < N) (e : Tile a n),
      j.val+1 < n.val ∧ l = (plane a ((j.val+1 : ℕ) : Per n) e.1,e.2.val) := by
  let j : Fin N := ⟨(l.1 a).val-1,by omega⟩
  let e : Tile a n := (drop a l.1,⟨l.2,space⟩)
  have index : j.val+1 = (l.1 a).val := by dsimp [j]; omega
  have slice : (((j.val+1 : ℕ) : Per n)) = l.1 a := by rw [index,ZMod.natCast_zmod_val]
  refine ⟨j,index ▸ (by omega : j.val+1 < N),e,?_ ,?_⟩
  · rw [index]
    exact ZMod.val_lt _
  · apply Prod.ext
    · rw [slice]
      exact (plane_from a l.1).symm
    · rfl

/-- The Pisot common sections give a positive density of actual
Wilson pivots. Every pivot carries a common submeasure with the same
floor, measured with its full Wilson likelihood. -/
theorem pisot_wilson_chart_spatial_pivot_density
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (S : Finset (PinnedLink N a n)) (direction : Flat a) :
    let E := wilsonRefinedChartEdges b S
    ∃ (o : Cover) (δ : ℝ), 0 < δ ∧ ∃ K : ℕ, ∀ m ≥ K,
      let C := pisotRefinedCoverEdges sigma m E
      let c := (sigma.mat^m).mulVec o
      ∃ (t : Cover) (M : ℕ), ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
        Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C) ∧
        ∀ l ∈ E, ∃ P : Finset (Edge Cover), δ*lambda^m < (P.card:ℝ) ∧
          ∀ d ∈ P, d ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
            (substitutionReturnPath sigma m l.2) ∧
          ∃ (j : Fin Nf) (room : j.val+1 < Nf) (e : Tile a nf),
            j.val+1 < nf.val ∧
            (exchangeTorusSite nf (t+d.1),d.2) = (plane a ((j.val+1 : ℕ) : Per nf) e.1,e.2.val) ∧
            (∀ q ∈ C, coverStripLayer c q.1 = coverStripLayer c d.1 → q = d) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
              let κ := μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-pastPivotBudget β j room e w)))
              κ ≤ μ ∧ κ ≤ μ.map (exchangePastPivot j e) ∧
                ENNReal.ofReal (Real.exp (-(240*wilsonVacuumLocalThermalConstant a))) ≤ κ Set.univ := by
  intro E
  obtain ⟨o,δ,δ0,K₁,sections⟩ := pisot_refined_chart_common_section_density sigma pisot irreducible
    lengths E direction.val
  obtain ⟨K₂,record⟩ := pisot_refined_wilson_chart_thermal sigma pisot irreducible lengths b S 1 (by norm_num)
  refine ⟨o,δ,δ0,max K₁ K₂,fun m hm => ?_⟩
  intro C c
  obtain ⟨_,t,M,placed⟩ := record m ((le_max_right K₁ K₂).trans hm)
  refine ⟨t,max M 2,fun nf Nf hn hN => ?_⟩
  obtain ⟨injective,_,recorded,_,_⟩ := placed nf Nf ((le_max_left M 2).trans_lt hn) ((le_max_left M 2).trans hN)
  refine ⟨injective,fun l hl => ?_⟩
  obtain ⟨P,many,sectionsP⟩ := sections m ((le_max_left K₁ K₂).trans hm) l hl
  refine ⟨P,many,fun d hdP => ?_⟩
  obtain ⟨hd,axis,cut⟩ := sectionsP d hdP
  have dC : d ∈ C := Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr hd⟩
  have dtime := recorded d dC
  have space : d.2 ≠ a := axis.symm ▸ direction.property
  obtain ⟨j,room,e,inside,address⟩ := interior_spatial_address_is_buffered_pivot
    (exchangeTorusSite nf (t+d.1),d.2) space dtime.1 dtime.2
  refine ⟨hd,j,room,e,inside,address,cut,?_⟩
  intro β hβ
  have n3 : 3 ≤ nf.val := by have := (le_max_right M 2).trans_lt hn; omega
  exact past_pivot_common_measure n3 hβ j room e

/-- Every coarse chart edge has a spatial mandatory crossing whose
actual fine exchange has a positive common part on the stationary
history law. The lower bound is independent of depth and coupling. -/
theorem pisot_wilson_chart_spatial_pivot_common_mass
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (S : Finset (PinnedLink N a n)) (direction : Flat a) :
    let E := wilsonRefinedChartEdges b S
    ∃ (o : Cover) (K : ℕ), ∀ m ≥ K,
      let C := pisotRefinedCoverEdges sigma m E
      let c := (sigma.mat^m).mulVec o
      ∃ (t : Cover) (M : ℕ), ∀ (nf : Side) (Nf : ℕ), M < nf.val → M ≤ Nf →
        Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C) ∧
        ∀ l ∈ E, ∃ d ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
            (substitutionReturnPath sigma m l.2),
          ∃ (j : Fin Nf) (room : j.val+1 < Nf) (e : Tile a nf),
            j.val+1 < nf.val ∧
            (exchangeTorusSite nf (t+d.1),d.2) = (plane a ((j.val+1 : ℕ) : Per nf) e.1,e.2.val) ∧
            (∀ q ∈ C, coverStripLayer c q.1 = coverStripLayer c d.1 → q = d) ∧
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
              let κ := μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-pastPivotBudget β j room e w)))
              κ ≤ μ ∧ κ ≤ μ.map (exchangePastPivot j e) ∧
                ENNReal.ofReal (Real.exp (-(240*wilsonVacuumLocalThermalConstant a))) ≤ κ Set.univ := by
  intro E
  obtain ⟨o,δ,δ0,K,sections⟩ :=
    pisot_wilson_chart_spatial_pivot_density sigma pisot irreducible lengths b S direction
  refine ⟨o,K,fun m hm => ?_⟩
  obtain ⟨t,M,placed⟩ := sections m hm
  refine ⟨t,M,fun nf Nf hn hN => ?_⟩
  obtain ⟨inj,pivots⟩ := placed nf Nf hn hN
  refine ⟨inj,fun l hl => ?_⟩
  obtain ⟨P,many,paid⟩ := pivots l hl
  have positive : 0 < (P.card:ℝ) :=
    (mul_pos δ0 (pow_pos (zero_lt_one.trans pisot.2.1) _)).trans many
  obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp positive)
  exact ⟨e,paid e he⟩

private theorem staple_mode_norm (W : Config SUtwo n) (l : Edge (Site n)) :
    ‖wilsonConditionalStapleCenter W l‖ = 1 := by
  classical
  unfold wilsonConditionalStapleCenter
  split_ifs with h
  · exact norm_one
  · exact Orient.cq_norm l W h

/-- The maximizing rotation of a frozen Wilson staple. For a zero
staple, the identity is one of its maximizers. -/
def wilsonStapleMode (W : Config SUtwo n) (l : Edge (Site n)) : SUtwo.El :=
  Bridge.Φ ⟨wilsonConditionalStapleCenter W l,by
    simpa only [Bridge.S3,Metric.mem_sphere,dist_zero_right] using staple_mode_norm W l⟩

private theorem measurable_wilson_staple_mode (l : Edge (Site n)) :
    Measurable (fun W : Config SUtwo n => wilsonStapleMode W l) := by
  have sqM := (Orient.sq_cont (n := n) l).measurable
  have nn : Measurable (fun W : Config SUtwo n => Orient.cq l W) := by
    unfold Orient.cq
    exact sqM.norm.inv.smul (continuous_star.measurable.comp sqM)
  have cm : Measurable (fun W : Config SUtwo n => wilsonConditionalStapleCenter W l) := by
    classical
    unfold wilsonConditionalStapleCenter
    exact measurable_const.piecewise (measurableSet_eq_fun sqM measurable_const) nn
  exact Bridge.Φ_meas.comp cm.subtype_mk

private theorem wilson_staple_mode_update (hn : 2 ≤ n.val)
    (W : Config SUtwo n) (l : Edge (Site n)) (u : SUtwo.El) :
    wilsonStapleMode (Function.update W l u) l = wilsonStapleMode W l := by
  unfold wilsonStapleMode
  apply congrArg Bridge.Φ
  apply Subtype.ext
  change wilsonConditionalStapleCenter (Function.update W l u) l = wilsonConditionalStapleCenter W l
  unfold wilsonConditionalStapleCenter Orient.cq
  rw [Orient.sq_update hn]

private theorem update_first_as_both (w : PairedHistory N a n)
    (j : Fin N) (e : Tile a n) (u : SUtwo.El) :
    updateFirstHistoryLink w.2 j e u = updateBothHistoryLinks w.2 j e u ((w.2 j).2 e) := by
  unfold updateFirstHistoryLink updateBothHistoryLinks
  rw [Function.update_eq_self]

private theorem swap_both_pivot_update (w : PairedHistory N a n)
    (j : Fin N) (e : Tile a n) (u v : SUtwo.El) :
    swapPairedHistory (w.1,updateBothHistoryLinks w.2 j e u v) =
      ((swapPairedHistory w).1,updateBothHistoryLinks (swapPairedHistory w).2 j e v u) := by
  classical
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases h : i = j
  · subst i
    simp [swapPairedHistory,updateBothHistoryLinks]
  · simp [swapPairedHistory,updateBothHistoryLinks,Function.update_of_ne h]

private theorem middle_windows_both_pivot_update (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) (u v : SUtwo.El) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let w' : PairedHistory N a n := (w.1,updateBothHistoryLinks w.2 j e u v)
    firstHistoryMiddleWindow j room w' = Function.update (firstHistoryMiddleWindow j room w) l u ∧
      firstHistoryMiddleWindow j room (swapPairedHistory w') =
        Function.update (firstHistoryMiddleWindow j room (swapPairedHistory w)) l v := by
  intro l w'
  have first (w : PairedHistory N a n) (u v : SUtwo.El) :
      firstHistoryMiddleWindow j room (w.1,updateBothHistoryLinks w.2 j e u v) =
      Function.update (firstHistoryMiddleWindow j room w) l u := by
    have eq : firstHistoryMiddleWindow j room (w.1,updateBothHistoryLinks w.2 j e u v) =
        firstHistoryMiddleWindow j room (w.1,updateFirstHistoryLink w.2 j e u) := by
      rw [update_first_as_both w j e u]
      have hist : (fun i => (updateBothHistoryLinks w.2 j e u v i).1) =
          fun i => (updateBothHistoryLinks w.2 j e u ((w.2 j).2 e) i).1 :=
        (update_both_history_project w j e u v).1.trans
          (update_both_history_project w j e u ((w.2 j).2 e)).1.symm
      have node (Q : Fin N → WilsonSlicePair a n) (i : Fin (N+1)) :
          (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 Q i).1 =
            Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun k => (Q k).1) i := by
        induction i using Fin.cases <;> rfl
      unfold firstHistoryMiddleWindow
      simp only [node,hist]
      exact congrArg₂ (fun g h => wilsonMiddleWindow
        (Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun k =>
          (updateBothHistoryLinks w.2 j e u ((w.2 j).2 e) k).1) j.castSucc) g h)
        (congrFun hist j) (congrFun hist (nextHistoryRow j room))
    exact eq.trans (first_history_middle_window_pivot_update hn j room e u w.1 w.2)
  refine ⟨first w u v,?_⟩
  unfold w'
  rw [swap_both_pivot_update]
  exact first (swapPairedHistory w) v u

private theorem pivot_swap_measurable :
    Measurable (swapPairedHistory (N := N) (a := a) (n := n)) :=
  (measurable_swap.comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun j => measurable_swap.comp ((measurable_pi_apply j).comp measurable_snd))

/-- The retained frames are the two conditional minimum rotations,
read from the original three-slice windows. -/
def centeredPivotFrame (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : WilsonPairedLink :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  (wilsonStapleMode (firstHistoryMiddleWindow j room w) l,
    wilsonStapleMode (firstHistoryMiddleWindow j room (swapPairedHistory w)) l)

theorem centered_pivot_frame_measurable (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    Measurable (centeredPivotFrame j room e) := by
  have hm := (measurable_wilson_staple_mode (plane a 1 e.1,e.2.val)).comp
    (first_history_middle_window_continuous (a := a) (n := n) j room).measurable
  exact hm.prodMk (hm.comp pivot_swap_measurable)

theorem centered_pivot_frame_frozen (hn : 3 ≤ n.val) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) (u v : SUtwo.El) :
    centeredPivotFrame j room e (w.1,updateBothHistoryLinks w.2 j e u v) = centeredPivotFrame j room e w := by
  obtain ⟨left,right⟩ := middle_windows_both_pivot_update hn j room e w u v
  simp only [centeredPivotFrame,left,right,wilson_staple_mode_update (by omega : 2 ≤ n.val)]

/-- The full native exchange in the two staple frames. -/
def exchangeCenteredPivot (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    PairedHistory N a n → PairedHistory N a n :=
  exchangeHistoryPivot j e (centeredPivotFrame j room e)

/-- The exact action of the centered swap. -/
def centeredPivotAction (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let c := centeredPivotFrame j room e w
  let z := historyPivotFrameRead j e (centeredPivotFrame j room e) w
  historyPivotUpdateAction β j room e w (z.2*c.1) (z.1*c.2)

theorem exchange_centered_pivot_map (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    μ.map (exchangeCenteredPivot j room e) =
      μ.withDensity (fun w => ENNReal.ofReal (Real.exp (-centeredPivotAction β j room e w))) := by
  have hm := centered_pivot_frame_measurable j room e
  have stay := centered_pivot_frame_frozen hn j room e
  exact stationary_involution_exchange_map hβ _ _
    (exchange_history_pivot_reference_preserving hβ j e _ hm stay)
    (exchange_history_pivot_involutive j e _ stay)
    (fun w => history_pivot_update_density hn hβ j room e w _ _)

private theorem staple_mode_excess (hn : 2 ≤ n.val) (W : Config SUtwo n) (l : Edge (Site n))
    (z : SUtwo.El) :
    Orient.linkExcess l (Function.update W l (z*wilsonStapleMode W l)) =
      ‖Orient.sq W l‖*(returnChord z 1)^2/2 := by
  let c := wilsonStapleMode W l
  have lift : (Orient.lift c : ℍ[ℝ]) = wilsonConditionalStapleCenter W l := by
    unfold c wilsonStapleMode
    rw [Orient.lift_Φ]
  have h := wilson_link_excess_eq_center_chord hn W l (z*c)
  rw [← lift] at h
  change ‖Orient.sq W l‖*(returnChord (z*c) c)^2 =
    2*Orient.linkExcess l (Function.update W l (z*c)) at h
  have eq := returnChord_right c z 1
  rw [one_mul] at eq
  rw [eq] at h
  linarith only [h]

private theorem middle_link_action_from_excess (hn : 2 ≤ n.val) (W : Config SUtwo n) (l : Edge (Site n))
    (u : SUtwo.El) :
    energy (Function.update W l u)-energy W =
      Orient.linkExcess l (Function.update W l u)-Orient.linkExcess l W := by
  rw [Orient.energy_fe (Function.update W l u) l,Orient.Eout_update,Orient.energy_fe W l]
  unfold Orient.linkExcess
  rw [Orient.sq_update hn]
  ring

/-- A small Haar cap about the staple mode pays a polynomial
fraction even at a weak or zero staple. -/
def centeredPivotCapFloor (β : ℝ) : ℝ :=
  Real.exp (-1) * ((1 / (12 * β)) ^ 2 / (8 * Real.pi))

private theorem centered_staple_laplace_floor {β : ℝ} (hβ : 1 ≤ β)
    (s : ℝ) (s0 : 0 ≤ s) (s6 : s ≤ 6) (c : SUtwo.El) :
    centeredPivotCapFloor β *
      (∫ u, Real.exp (-(β*s*SUtwo.price (u*c⁻¹))) ∂SUtwo.probHaar) ≤
      ∫ u, Real.exp (-(6*β*SUtwo.price (u*c⁻¹))) *
        Real.exp (-(β*s*SUtwo.price (u*c⁻¹))) ∂SUtwo.probHaar := by
  let r : ℝ := 1/(12*β)
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have r0 : 0 < r := by dsimp [r]; positivity
  have r1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one (by positivity : 0 < 12*β)]
    linarith
  have B : r^2/(8*Real.pi) ≤ ∫ u, Orient.bump r (u*c⁻¹) ∂SUtwo.probHaar := by
    have small : r ≤ Real.sqrt r := by
      have h : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt r1
      calc
        r = Real.sqrt r * Real.sqrt r := by rw [← pow_two,Real.sq_sqrt r0.le]
        _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg r) h
    have h := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small r0.le)
      (by positivity : 0 ≤ 8*Real.pi)).trans (Orient.bump_mean r0 r1)
    rw [pow_two]
    have move := measurePreserving_mul_right SUtwo.probHaar c⁻¹
    rwa [← integral_map move.measurable.aemeasurable
      (Orient.bump_cont r).measurable.aestronglyMeasurable,move.map_eq]
  have base :
      (∫ u, Real.exp (-(β*s*SUtwo.price (u*c⁻¹))) ∂SUtwo.probHaar) ≤ 1 := by
    have cf : Continuous (fun u : SUtwo.El => Real.exp (-(β*s*SUtwo.price (u*c⁻¹)))) := by
      fun_prop
    simpa using integral_mono (μ := SUtwo.probHaar) (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (1:ℝ)) (fun u => Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg β0.le s0) (SUtwo.price_range _).1)))
  have bumpC : Continuous (fun u : SUtwo.El => Orient.bump r (u*c⁻¹)) :=
    (Orient.bump_cont r).comp (continuous_id.mul continuous_const)
  have productC : Continuous (fun u : SUtwo.El => Real.exp (-(6*β*SUtwo.price (u*c⁻¹))) *
      Real.exp (-(β*s*SUtwo.price (u*c⁻¹)))) := by fun_prop
  have pay := integral_mono (μ := SUtwo.probHaar)
    ((bumpC.const_mul (Real.exp (-1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (productC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun u => by
      let p := SUtwo.price (u*c⁻¹)
      by_cases hp : r ≤ p
      · rw [Orient.bump_zero r0 _ hp,mul_zero]
        positivity
      · have p0 : 0 ≤ p := (SUtwo.price_range _).1
        have r_eq : (12*β)*r = 1 := by
          dsimp [r]
          field_simp [β0.ne']
        have h : 0 ≤ (6*β+β*s) := by positivity
        have bound : (6*β+β*s)*p ≤ 1 := by
          have slope : 6*β+β*s ≤ 12*β := by nlinarith [mul_nonneg β0.le (sub_nonneg.mpr s6)]
          calc
            _ ≤ (12*β)*p := mul_le_mul_of_nonneg_right slope p0
            _ ≤ (12*β)*r := mul_le_mul_of_nonneg_left (le_of_not_ge hp) (by positivity)
            _ = 1 := r_eq
        rw [← Real.exp_add]
        refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Orient.bump_le_one r0 _)).trans ?_
        apply Real.exp_le_exp.mpr
        linarith only [bound])
  rw [integral_const_mul] at pay
  have δ0 : 0 ≤ centeredPivotCapFloor β := by unfold centeredPivotCapFloor; positivity
  calc
    _ ≤ centeredPivotCapFloor β := mul_le_of_le_one_right δ0 base
    _ ≤ Real.exp (-1)*(∫ u, Orient.bump r (u*c⁻¹) ∂SUtwo.probHaar) :=
      mul_le_mul_of_nonneg_left B (Real.exp_nonneg _)
    _ ≤ _ := pay

/-- The actual conditional density of the middle link gives the
same polynomial payment on every surrounding history. -/
private theorem middle_centered_link_laplace_floor (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let V := wilsonMiddleWindow X (q j) (q (nextHistoryRow j room))
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let c := wilsonStapleMode V l
    let d u := wilsonHistoryDensity (temporalRow β) p (Function.update q j (Function.update (q j) e u))
    centeredPivotCapFloor β*(∫ u,d u ∂SUtwo.probHaar) ≤
      ∫ u,Real.exp (-(6*β*SUtwo.price (u*c⁻¹)))*d u ∂SUtwo.probHaar := by
  intro X V l c d
  let r := ‖Orient.sq V l‖
  let C := (wilsonHistoryDensity (temporalRow β) p q / bare β V)*bare β (Function.update V l c)
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  have C0 : 0 ≤ C := by
    unfold C
    apply mul_nonneg _ (Real.exp_pos _).le
    apply div_nonneg _ (Real.exp_pos _).le
    unfold wilsonHistoryDensity
    refine Finset.prod_nonneg fun k _ => ?_
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds β0).rowDensity_nonneg (temporal_kernel_ground β0).weight _ _
  have excess (u : SUtwo.El) :
      Orient.linkExcess l (Function.update V l u) = r*SUtwo.price (u*c⁻¹) := by
    have h := staple_mode_excess (by omega : 2 ≤ n.val) V l (u*c⁻¹)
    change Orient.linkExcess l (Function.update V l ((u*c⁻¹)*c)) =
      r*returnChord (u*c⁻¹) 1 ^ 2/2 at h
    rw [show (u*c⁻¹)*c = u by group,return_chord_identity_sq] at h
    linarith
  have fact (u : SUtwo.El) : d u = C*Real.exp (-(β*r*SUtwo.price (u*c⁻¹))) := by
    have h := wilson_middle_link_gibbs_ratio hn β0 p q j room e u
    change d u*bare β V = wilsonHistoryDensity (temporalRow β) p q*bare β (Function.update V l u) at h
    have e1 := middle_link_action_from_excess (by omega : 2 ≤ n.val) V l u
    have e0 := middle_link_action_from_excess (by omega : 2 ≤ n.val) V l c
    rw [excess u] at e1
    have p1 : SUtwo.price (1 : SUtwo.El) = 0 := Gauge.price_one SUtwo
    rw [excess c,mul_inv_cancel,p1,mul_zero] at e0
    have diff : energy (Function.update V l u) =
        energy (Function.update V l c)+r*SUtwo.price (u*c⁻¹) := by linarith only [e0,e1]
    have bareEq : bare β (Function.update V l u) =
        bare β (Function.update V l c)*Real.exp (-(β*r*SUtwo.price (u*c⁻¹))) := by
      unfold bare
      rw [diff,← Real.exp_add]
      congr 1
      ring
    have b0 : bare β V ≠ 0 := (Real.exp_pos _).ne'
    apply mul_right_cancel₀ b0
    rw [h,bareEq]
    unfold C
    field_simp [b0]
  have sr : r ≤ 6 := (Orient.sq_norm_le V l).trans (by exact_mod_cast Orient.wilson_through_card_six l)
  have h := mul_le_mul_of_nonneg_left (centered_staple_laplace_floor hβ r (norm_nonneg _) sr c) C0
  simp_rw [fact,show ∀ x y : ℝ, x*(C*y) = C*(x*y) by intros; ring,integral_const_mul]
  rw [mul_left_comm (centeredPivotCapFloor β)]
  exact h

/-- The two strengths of the native staples after their phases have
been aligned. -/
def centeredPivotStrength (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ × ℝ :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  (‖Orient.sq (firstHistoryMiddleWindow j room w) l‖,
    ‖Orient.sq (firstHistoryMiddleWindow j room (swapPairedHistory w)) l‖)

/-- A strong pair has both staples at least half their maximum possible
strength. This is decided entirely before the pivot draw. -/
def centeredPivotGood (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) : Prop :=
  let r := centeredPivotStrength j room e w
  let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
  k ≤ 2*r.1 ∧ k ≤ 2*r.2

/-- The centered action contains only the strength mismatch and the
two radial fluctuations. The directional part of the staple has
already been transferred by its native frame. -/
theorem centered_pivot_action_eq_radial (hn : 3 ≤ n.val) (β : ℝ)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    let r := centeredPivotStrength j room e w
    let z := historyPivotFrameRead j e (centeredPivotFrame j room e) w
    centeredPivotAction β j room e w =
      β*(r.1-r.2)*((returnChord z.2 1)^2-(returnChord z.1 1)^2)/2 := by
  intro r z
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let c := centeredPivotFrame j room e w
  have x : z.1*c.1 = X l := by
    have read : X l = (w.2 j).1 e :=
      first_history_middle_window_link (by omega : 2 ≤ n.val) j room e w
    rw [read]
    unfold z historyPivotFrameRead c
    dsimp only
    group; rfl
  have y : z.2*c.2 = Y l := by
    have read : Y l = (w.2 j).2 e :=
      first_history_middle_window_link (by omega : 2 ≤ n.val) j room e (swapPairedHistory w)
    rw [read]
    unfold z historyPivotFrameRead c
    dsimp only
    group; rfl
  have first (u : SUtwo.El) :
      Orient.linkExcess l (Function.update X l (u*c.1)) = r.1*(returnChord u 1)^2/2 :=
    staple_mode_excess (by omega : 2 ≤ n.val) X l u
  have second (u : SUtwo.El) :
      Orient.linkExcess l (Function.update Y l (u*c.2)) = r.2*(returnChord u 1)^2/2 :=
    staple_mode_excess (by omega : 2 ≤ n.val) Y l u
  have oldX : Orient.linkExcess l X = r.1*(returnChord z.1 1)^2/2 := by
    have h := first z.1
    rwa [x,Function.update_eq_self] at h
  have oldY : Orient.linkExcess l Y = r.2*(returnChord z.2 1)^2/2 := by
    have h := second z.2
    rwa [y,Function.update_eq_self] at h
  change β*((energy (Function.update X l (z.2*c.1))-energy X)+
    (energy (Function.update Y l (z.1*c.2))-energy Y)) = _
  rw [middle_link_action_from_excess (by omega : 2 ≤ n.val),
    middle_link_action_from_excess (by omega : 2 ≤ n.val),first,second,oldX,oldY]
  ring

/-- The actual thermal excess of the two refreshed links, in their
original stationary law. -/
def centeredPivotFast (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  β*(Orient.linkExcess l (firstHistoryMiddleWindow j room w)+
    Orient.linkExcess l (firstHistoryMiddleWindow j room (swapPairedHistory w)))

private theorem centered_pivot_action_le_fast_factor (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n)
    (factor : ℝ)
    (cmp₁ : let r := centeredPivotStrength j room e w; |r.1-r.2| ≤ factor*r.1)
    (cmp₂ : let r := centeredPivotStrength j room e w; |r.1-r.2| ≤ factor*r.2) :
    |centeredPivotAction β j room e w| ≤ factor*centeredPivotFast β j room e w := by
  let r := centeredPivotStrength j room e w
  let c := centeredPivotFrame j room e w
  let z := historyPivotFrameRead j e (centeredPivotFrame j room e) w
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  have x : z.1*c.1 = X l := by
    have read : X l = (w.2 j).1 e :=
      first_history_middle_window_link (by omega : 2 ≤ n.val) j room e w
    rw [read]
    unfold z historyPivotFrameRead c
    dsimp only
    group; rfl
  have y : z.2*c.2 = Y l := by
    have read : Y l = (w.2 j).2 e :=
      first_history_middle_window_link (by omega : 2 ≤ n.val) j room e (swapPairedHistory w)
    rw [read]
    unfold z historyPivotFrameRead c
    dsimp only
    group; rfl
  have first : Orient.linkExcess l X = r.1*(returnChord z.1 1)^2/2 := by
    have h := staple_mode_excess (by omega : 2 ≤ n.val) X l z.1
    change Orient.linkExcess l (Function.update X l (z.1*c.1)) = r.1*(returnChord z.1 1)^2/2 at h
    rwa [x,Function.update_eq_self] at h
  have second : Orient.linkExcess l Y = r.2*(returnChord z.2 1)^2/2 := by
    have h := staple_mode_excess (by omega : 2 ≤ n.val) Y l z.2
    change Orient.linkExcess l (Function.update Y l (z.2*c.2)) = r.2*(returnChord z.2 1)^2/2 at h
    rwa [y,Function.update_eq_self] at h
  let D₁ := (returnChord z.1 1)^2
  let D₂ := (returnChord z.2 1)^2
  have h := centered_pivot_action_eq_radial hn β j room e w
  change centeredPivotAction β j room e w = β*(r.1-r.2)*(D₂-D₁)/2 at h
  rw [h,abs_div,abs_mul,abs_mul,abs_of_nonneg hβ,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change _ ≤ factor*(β*(Orient.linkExcess l X+Orient.linkExcess l Y))
  rw [first,second]
  have d₁ : 0 ≤ D₁ := sq_nonneg _
  have d₂ : 0 ≤ D₂ := sq_nonneg _
  have a : |D₂-D₁| ≤ D₂+D₁ := by
    have h := abs_sub D₂ D₁
    rwa [abs_of_nonneg d₂,abs_of_nonneg d₁] at h
  have sep : |r.1-r.2| * (D₂+D₁) ≤ factor*r.2*D₂+factor*r.1*D₁ := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right cmp₂ d₂) (mul_le_mul_of_nonneg_right cmp₁ d₁)
  have cap := (mul_le_mul_of_nonneg_left a (abs_nonneg (r.1-r.2))).trans sep
  have scaled := mul_le_mul_of_nonneg_left cap hβ
  nlinarith only [scaled]

theorem centered_pivot_action_le_fast_of_good (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n)
    (good : centeredPivotGood j room e w) :
    |centeredPivotAction β j room e w| ≤ centeredPivotFast β j room e w := by
  let r := centeredPivotStrength j room e w
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let k : ℝ := (Orient.through l).card
  change k ≤ 2*r.1 ∧ k ≤ 2*r.2 at good
  have r₁ : r.1 ≤ k := Orient.sq_norm_le _ l
  have r₂ : r.2 ≤ k := Orient.sq_norm_le _ l
  have n₁ : 0 ≤ r.1 := norm_nonneg _
  have n₂ : 0 ≤ r.2 := norm_nonneg _
  have p : |r.1-r.2| ≤ 1*r.1 := abs_le.mpr ⟨by linarith only [r₂,good.1],by linarith only [n₂]⟩
  have q : |r.1-r.2| ≤ 1*r.2 := abs_le.mpr ⟨by linarith only [n₁],by linarith only [r₁,good.2]⟩
  simpa only [one_mul] using centered_pivot_action_le_fast_factor hn hβ j room e w 1 p q

private theorem centered_pivot_strength_continuous (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    Continuous (centeredPivotStrength j room e) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have fc := ((Orient.sq_cont l).comp (first_history_middle_window_continuous (a := a) (n := n) j room)).norm
  have sw : Continuous (swapPairedHistory (a := a) (n := n) (N := N)) :=
    (continuous_swap.comp continuous_fst).prodMk
      (continuous_pi fun i => continuous_swap.comp ((continuous_apply i).comp continuous_snd))
  exact fc.prodMk (fc.comp sw)

theorem centered_pivot_good_set (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    MeasurableSet {w : PairedHistory N a n | centeredPivotGood j room e w} := by
  let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
  have hm := (centered_pivot_strength_continuous j room e).measurable
  exact (measurableSet_le (measurable_const (a := k)) (measurable_const.mul hm.fst)).inter
    (measurableSet_le measurable_const (measurable_const.mul hm.snd))

private theorem centered_pivot_good_update (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) (u v : SUtwo.El) :
    centeredPivotGood j room e (w.1,updateBothHistoryLinks w.2 j e u v) ↔
      centeredPivotGood j room e w := by
  obtain ⟨h₁,h₂⟩ := middle_windows_both_pivot_update hn j room e w u v
  simp only [centeredPivotGood,centeredPivotStrength,h₁,h₂,Orient.sq_update (by omega : 2 ≤ n.val)]

private theorem centered_pivot_fast_bm (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    BM (centeredPivotFast β j room e) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have cf := (Orient.link_excess_continuous l).comp (first_history_middle_window_continuous (a := a) (n := n) j room)
  have sw : Continuous (swapPairedHistory (a := a) (n := n) (N := N)) :=
    (continuous_swap.comp continuous_fst).prodMk
      (continuous_pi fun i => continuous_swap.comp ((continuous_apply i).comp continuous_snd))
  exact past_pivot_bm_of_continuous (continuous_const.mul (cf.add (cf.comp sw)))

private theorem centered_pivot_fast_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    0 ≤ centeredPivotFast β j room e w :=
  mul_nonneg hβ (add_nonneg (Orient.link_excess_nonnegative _ _) (Orient.link_excess_nonnegative _ _))

theorem centered_pivot_fast_retained_mean (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ w, 0 ≤ W w)
    (frozen : ∀ w u v, W (w.1,updateBothHistoryLinks w.2 j e u v) = W w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,W w*centeredPivotFast β j room e w ∂μ) ≤
      (2*max (2*Radial.K) 2)*(∫ w,W w ∂μ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let f (w : PairedHistory N a n) := Orient.linkExcess l (firstHistoryMiddleWindow j room w)
  have fb : BM f := past_pivot_bm_of_continuous
    ((Orient.link_excess_continuous l).comp (first_history_middle_window_continuous j room))
  have left := wilson_stationary_retained_link_excess hn hβ j room e wb w0
    (fun p q u => by rw [update_first_as_both (p,q)]; exact frozen (p,q) _ _)
  let S := swapPairedHistory (a := a) (n := n) (N := N)
  have sm := pivot_swap_measurable (a := a) (n := n) (N := N)
  have right := wilson_stationary_retained_link_excess hn hβ j room e (Replica.bm_comp wb sm)
    (fun w => w0 (S w))
    (fun p q u => by
      rw [update_first_as_both (p,q),swap_both_pivot_update (p,q)]
      exact frozen (S (p,q)) _ _)
  have back : (∫ w,W (S w)*f w ∂μ) = ∫ w,W w*f (S w) ∂μ := by
    have h := wilson_stationary_pair_swap_mean hβ.le (wb.mul (Replica.bm_comp fb sm))
    change (∫ w,W (S w)*f (S (S w)) ∂μ) = _ at h
    have invol (w : PairedHistory N a n) : S (S w) = w := by cases w; rfl
    simpa only [invol] using h
  let K := max (2*Radial.K) 2
  change (∫ w,W w*f w ∂μ) ≤ (K/β)*(∫ w,W w ∂μ) at left
  change (∫ w,W (S w)*f w ∂μ) ≤ (K/β)*(∫ w,W (S w) ∂μ) at right
  rw [back,wilson_stationary_pair_swap_mean hβ.le wb] at right
  have firstI : Integrable (fun w => W w*f w) μ := (wb.mul fb).int
  have secondI : Integrable (fun w => W w*f (S w)) μ := (wb.mul (Replica.bm_comp fb sm)).int
  change (∫ w,W w*(β*(f w+f (S w))) ∂μ) ≤ _
  simp_rw [show ∀ a b c : ℝ, a*(β*(b+c)) = β*(a*b+a*c) by intros; ring]
  rw [integral_const_mul,integral_add firstI secondI]
  have combined := mul_le_mul_of_nonneg_left (add_le_add left right) hβ.le
  refine combined.trans_eq ?_
  field_simp [hβ.ne']
  change K*((∫ w,W w ∂μ)+(∫ w,W w ∂μ)) = (∫ w,W w ∂μ)*2*K
  ring

private def centeredPivotBadIndicator (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  ({w : PairedHistory N a n | centeredPivotGood j room e w}ᶜ).indicator (fun _ => 1) w

private theorem centered_pivot_bad_indicator_bm (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    BM (centeredPivotBadIndicator j room e) := by
  refine ⟨measurable_const.indicator (centered_pivot_good_set j room e).compl,1,fun w => ?_⟩
  unfold centeredPivotBadIndicator
  by_cases h : centeredPivotGood j room e w <;> simp [h]

private theorem centered_pivot_bad_le_incident (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) :
    centeredPivotBadIndicator j room e w ≤ 2*pastPivotIncident j room e w := by
  classical
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let k : ℝ := (Orient.through l).card
  by_cases good : centeredPivotGood j room e w
  · simp only [centeredPivotBadIndicator,Set.indicator_apply,Set.mem_compl_iff,Set.mem_ofPred_eq,good,
      not_true_eq_false,if_false]
    exact mul_nonneg (by norm_num) (add_nonneg (Orient.fe_nonneg _ _) (Orient.fe_nonneg _ _))
  have bad : ¬ (k ≤ 2*‖Orient.sq X l‖ ∧ k ≤ 2*‖Orient.sq Y l‖) := good
  have k1 : 1 ≤ k := by
    suffices h : 1 ≤ (Orient.through l).card by
      change (1:ℝ) ≤ ((Orient.through l).card:ℝ)
      exact_mod_cast h
    by_contra! zero
    have z : k = 0 := by
      change ((Orient.through l).card : ℝ) = 0
      exact_mod_cast (by omega : (Orient.through l).card = 0)
    exact bad ⟨by rw [z]; positivity,by rw [z]; positivity⟩
  have p := Orient.link_excess_nonnegative l X
  have q := Orient.link_excess_nonnegative l Y
  change 0 ≤ Orient.fe l X-(k-‖Orient.sq X l‖) at p
  change 0 ≤ Orient.fe l Y-(k-‖Orient.sq Y l‖) at q
  have Px := Orient.fe_nonneg l X
  have Py := Orient.fe_nonneg l Y
  simp only [centeredPivotBadIndicator,Set.indicator_apply,Set.mem_compl_iff,Set.mem_ofPred_eq,good,not_false_eq_true,if_true]
  change (1:ℝ) ≤ 2*(Orient.fe l X+Orient.fe l Y)
  rcases not_and_or.mp bad with hx|hy
  · linarith only [k1,lt_of_not_ge hx,p,Py]
  · linarith only [k1,lt_of_not_ge hy,q,Px]

/-- Weak-staple cuts are charged only to unweighted stationary
curvature. Their probability tends to zero at high coupling, uniformly
in the cut location and volume. -/
theorem centered_pivot_bad_mass (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    (∫ w,centeredPivotBadIndicator j room e w ∂wilsonStationaryPairPathLaw β N) ≤
      480*wilsonVacuumLocalThermalConstant a/β := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  let B := pastPivotBudget β j room e
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have ub (w : PairedHistory N a n) : centeredPivotBadIndicator j room e w ≤ (2/β)*B w := by
    refine (centered_pivot_bad_le_incident j room e w).trans ?_
    unfold B pastPivotBudget
    rw [← mul_assoc,div_mul_cancel₀ _ β0.ne']
    have p0 : 0 ≤ pastPivotAnchorPrice j e w :=
      add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have compare := integral_mono (μ := μ) (centered_pivot_bad_indicator_bm j room e).int
    ((past_pivot_budget_bm β j room e).int.const_mul (2/β)) ub
  rw [integral_const_mul] at compare
  exact compare.trans ((mul_le_mul_of_nonneg_left (past_pivot_budget_mean hn hβ j room e)
    (by positivity : 0 ≤ 2/β)).trans_eq (by ring))

theorem centered_pivot_action_measurable (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    Measurable (centeredPivotAction β j room e) := by
  let A := centeredPivotAction β j room e
  let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have dm : Measurable d := (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1
  have tm := (exchange_history_pivot_reference_preserving hβ j e _
    (centered_pivot_frame_measurable j room e) (centered_pivot_frame_frozen hn j room e)).measurable
  have eq (w : PairedHistory N a n) : Real.exp (-A w) = d (exchangeCenteredPivot j room e w)/d w := by
    apply (eq_div_iff (pinned_direct_history_density_pos hβ w.1 w.2).ne').mpr
    exact (history_pivot_update_density hn hβ j room e w _ _).symm
  have em : Measurable (fun w => Real.exp (-A w)) := by
    simp_rw [eq]
    exact (dm.comp tm).div dm
  have h := em.log.neg
  change Measurable (fun w => -Real.log (Real.exp (-A w))) at h
  simpa only [Real.log_exp,neg_neg,A] using h

private def centeredPivotLinkPenalty (β : ℝ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  Real.exp (-(6*β*SUtwo.price ((w.2 j).1 e*(centeredPivotFrame j room e w).1⁻¹)))

private theorem centered_pivot_link_penalty_bm {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    BM (centeredPivotLinkPenalty β j room e) := by
  have cm := (centered_pivot_frame_measurable j room e).fst
  have um : Measurable (fun w : PairedHistory N a n => (w.2 j).1 e) :=
    (measurable_pi_apply e).comp ((measurable_pi_apply j).comp measurable_snd).fst
  have price := (Gauge.continuous_price SUtwo).measurable.comp (um.mul cm.inv)
  refine ⟨(measurable_const.mul price).neg.exp,1,fun w => ?_⟩
  unfold centeredPivotLinkPenalty
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by positivity) (SUtwo.price_range _).1))

private theorem centered_pivot_link_penalty_update (hn : 3 ≤ n.val) (β : ℝ)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) (u v : SUtwo.El) :
    centeredPivotLinkPenalty β j room e (w.1,updateBothHistoryLinks w.2 j e u v) =
      Real.exp (-(6*β*SUtwo.price (u*(centeredPivotFrame j room e w).1⁻¹))) := by
  unfold centeredPivotLinkPenalty
  rw [centered_pivot_frame_frozen hn j room e w u v]
  simp [updateBothHistoryLinks]

set_option maxHeartbeats 1200000 in
private theorem stationary_retained_centered_pivot_penalty (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z)
    (frozen : ∀ p q u, W (p,updateFirstHistoryLink q j e u) = W (p,q)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    centeredPivotCapFloor β*(∫ z,W z ∂μ) ≤
      ∫ z,W z*centeredPivotLinkPenalty β j room e z ∂μ := by
  intro μ
  let β0 := zero_le_one.trans hβ
  rw [← integral_const_mul]
  apply wilson_stationary_pair_first_link_fibre_le β0 j e ((BM.const _).mul wb)
    (wb.mul (centered_pivot_link_penalty_bm β0 j room e))
  intro p q
  let d := fun u => wilsonHistoryDensity (temporalRow β) p.1
    (Function.update (fun k => (q k).1) j (Function.update (q j).1 e u))
  let m := wilsonHistoryDensity (temporalRow β) p.2 (fun k => (q k).2)
  let C := W (p,q)*m
  let c := (centeredPivotFrame j room e (p,q)).1
  have C0 : 0 ≤ C := by
    apply mul_nonneg (w0 _)
    unfold m wilsonHistoryDensity
    refine Finset.prod_nonneg fun k _ => ?_
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds β0).rowDensity_nonneg (temporal_kernel_ground β0).weight _ _
  have fact (u) : wilsonHistoryDensity (wilsonDirectPairRow β) p (updateFirstHistoryLink q j e u) = d u*m := by
    have pr := update_both_history_project (p,q) j e u ((q j).2 e)
    rw [paired_history_density_product,update_first_as_both (p,q) j e u]
    change wilsonHistoryDensity (temporalRow β) p.1
      (fun i => (updateBothHistoryLinks q j e u ((q j).2 e) i).1) *
        wilsonHistoryDensity (temporalRow β) p.2
          (fun i => (updateBothHistoryLinks q j e u ((q j).2 e) i).2) = _
    rw [pr.1,pr.2,Function.update_eq_self,Function.update_eq_self]
  have price (u) : centeredPivotLinkPenalty β j room e (p,updateFirstHistoryLink q j e u) =
      Real.exp (-(6*β*SUtwo.price (u*c⁻¹))) := by
    rw [update_first_as_both (p,q) j e u]
    exact centered_pivot_link_penalty_update hn β j room e (p,q) u _
  have node (i : Fin (N+1)) :
      Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun k => (q k).1) i =
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).1 := by
    induction i using Fin.cases <;> rfl
  have h := middle_centered_link_laplace_floor hn hβ p.1 (fun k => (q k).1) j room e
  dsimp only at h
  simp only [node] at h
  change centeredPivotCapFloor β*(∫ u,d u ∂SUtwo.probHaar) ≤
    ∫ u,Real.exp (-(6*β*SUtwo.price (u*c⁻¹)))*d u ∂SUtwo.probHaar at h
  dsimp only
  simp_rw [fact,price,frozen,
    show ∀ x : ℝ, centeredPivotCapFloor β*W (p,q)*(x*m) = C*(centeredPivotCapFloor β*x)
      by intro x; unfold C; ring,
    show ∀ x y : ℝ, W (p,q)*x*(y*m) = C*(x*y) by intros; unfold C; ring,
    integral_const_mul]
  have bound := mul_le_mul_of_nonneg_left h C0
  rw [← integral_const_mul] at bound
  simpa only [integral_const_mul,mul_assoc] using bound

set_option maxHeartbeats 1100000 in
/-- Both centered link draws contribute a uniform polynomial payment
under the original survivor weight, including at vanishing staples. -/
theorem centered_pivot_survivor_payment_without_rejection (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z)
    (frozen : ∀ z u v, W (z.1,updateBothHistoryLinks z.2 j e u v) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (centeredPivotCapFloor β)^2*(∫ z,W z ∂μ) ≤
      ∫ z,W z*(1-|contourOdds (centeredPivotAction β j room e z)|) ∂μ := by
  intro μ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let L := centeredPivotLinkPenalty β j room e
  let S := swapPairedHistory (a := a) (n := n) (N := N)
  let D := centeredPivotCapFloor β
  have D0 : 0 ≤ D := by unfold D centeredPivotCapFloor; positivity
  have lb : BM L := centered_pivot_link_penalty_bm β0 j room e
  have lsb : BM (L ∘ S) := Replica.bm_comp lb pivot_swap_measurable
  have frozenFirst (p q u) : W (p,updateFirstHistoryLink q j e u) = W (p,q) := by
    rw [update_first_as_both (p,q)]
    exact frozen (p,q) _ _
  have frozenSecond (p q u) : L (S (p,updateFirstHistoryLink q j e u)) = L (S (p,q)) := by
    change L (swapPairedHistory (p,updateFirstHistoryLink q j e u)) = _
    rw [update_first_as_both (p,q),swap_both_pivot_update (p,q)]
    change centeredPivotLinkPenalty β j room e
      ((S (p,q)).1,updateBothHistoryLinks (S (p,q)).2 j e ((q j).2 e) u) =
        centeredPivotLinkPenalty β j room e (S (p,q))
    rw [centered_pivot_link_penalty_update hn]
    rfl
  have first := stationary_retained_centered_pivot_penalty hn hβ j room e
    (fun z => W z*L (S z)) (wb.mul lsb)
    (fun z => mul_nonneg (w0 z) (Real.exp_nonneg _))
    (fun p q u => by rw [frozenFirst p q u,frozenSecond p q u])
  have second := stationary_retained_centered_pivot_penalty hn hβ j room e
    (W ∘ S) (Replica.bm_comp wb pivot_swap_measurable) (fun z => w0 (S z))
    (fun p q u => by
      change W (swapPairedHistory (p,updateFirstHistoryLink q j e u)) = _
      rw [update_first_as_both (p,q),swap_both_pivot_update (p,q)]
      exact frozen (S (p,q)) _ _)
  have joint := wilson_stationary_pair_swap_mean β0 (wb.mul lsb)
  have mass := wilson_stationary_pair_swap_mean β0 wb
  have sinv (z : PairedHistory N a n) : S (S z) = z := by cases z; rfl
  change (∫ z,W (S z)*L (S (S z)) ∂μ) = ∫ z,W z*L (S z) ∂μ at joint
  simp_rw [sinv] at joint
  change D*(∫ z,W (S z) ∂μ) ≤ ∫ z,W (S z)*L z ∂μ at second
  change (∫ z,W (S z) ∂μ) = ∫ z,W z ∂μ at mass
  rw [mass,joint] at second
  have combined : D^2*(∫ z,W z ∂μ) ≤ ∫ z,W z*L (S z)*L z ∂μ := by
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left second D0).trans first
  have ab := centered_pivot_action_measurable hn β0 j room e
  have oddsB : BM (fun z => |contourOdds (centeredPivotAction β j room e z)|) :=
    ⟨(continuous_contourOdds.measurable.comp ab).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  refine combined.trans (integral_mono ((wb.mul lsb).mul lb).int
    (wb.mul ((BM.const 1).sub oddsB)).int fun z => ?_)
  let r := centeredPivotStrength j room e z
  let c := centeredPivotFrame j room e z
  let x := (z.2 j).1 e*c.1⁻¹
  let y := (z.2 j).2 e*c.2⁻¹
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  have bound : |r.1-r.2| ≤ 6 := by
    have r1 : r.1 ≤ 6 := (Orient.sq_norm_le _ l).trans (by exact_mod_cast Orient.wilson_through_card_six l)
    have r2 : r.2 ≤ 6 := (Orient.sq_norm_le _ l).trans (by exact_mod_cast Orient.wilson_through_card_six l)
    exact abs_le.mpr ⟨by linarith only [r2,show 0 ≤ r.1 from norm_nonneg _],
      by linarith only [r1,show 0 ≤ r.2 from norm_nonneg _]⟩
  have p0 : 0 ≤ SUtwo.price x := (SUtwo.price_range _).1
  have q0 : 0 ≤ SUtwo.price y := (SUtwo.price_range _).1
  have diff : |SUtwo.price y-SUtwo.price x| ≤ SUtwo.price y+SUtwo.price x := by
    simpa only [abs_of_nonneg q0,abs_of_nonneg p0] using abs_sub (SUtwo.price y) (SUtwo.price x)
  have formula := centered_pivot_action_eq_radial hn β j room e z
  change centeredPivotAction β j room e z = β*(r.1-r.2)*(returnChord y 1 ^ 2-returnChord x 1 ^ 2)/2 at formula
  simp only [return_chord_identity_sq] at formula
  have bill : |centeredPivotAction β j room e z| ≤ 6*β*(SUtwo.price y+SUtwo.price x) := by
    rw [show centeredPivotAction β j room e z = β*(r.1-r.2)*(SUtwo.price y-SUtwo.price x) by
      rw [formula]; ring,abs_mul,abs_mul,abs_of_nonneg β0]
    have h := mul_le_mul bound diff (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6)
    calc
      _ ≤ β*(6*(SUtwo.price y+SUtwo.price x)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h β0
      _ = _ := by ring
  change W z*Real.exp (-(6*β*SUtwo.price y))*Real.exp (-(6*β*SUtwo.price x)) ≤ _
  rw [mul_assoc,← Real.exp_add]
  have gain : Real.exp (-(6*β*SUtwo.price y)+-(6*β*SUtwo.price x)) ≤
      1-|contourOdds (centeredPivotAction β j room e z)| := by
    calc
      _ ≤ Real.exp (-|centeredPivotAction β j room e z|) :=
        Real.exp_le_exp.mpr (by nlinarith only [bill])
      _ ≤ _ := by linarith only [abs_contourOdds_le (centeredPivotAction β j room e z)]
  exact mul_le_mul_of_nonneg_left gain (w0 z)

/-- The fast part pays a fixed fraction of the surviving mass. Weak
staples contribute an additive error on the original stationary
measure. The weight can depend on all retained history coordinates. -/
theorem centered_pivot_survivor_payment (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ w, 0 ≤ W w) (w1 : ∀ w, W w ≤ 1)
    (frozen : ∀ w u v, W (w.1,updateBothHistoryLinks w.2 j e u v) = W w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let δ := Real.exp (-(2*max (2*Radial.K) 2))
    δ*((∫ w,W w ∂μ)-480*wilsonVacuumLocalThermalConstant a/β) ≤
      ∫ w,W w*(1-|contourOdds (centeredPivotAction β j room e w)|) ∂μ := by
  classical
  intro μ δ
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0.le N
  let A := centeredPivotAction β j room e
  let B := centeredPivotFast β j room e
  let bad := centeredPivotBadIndicator j room e
  let G := {w : PairedHistory N a n | centeredPivotGood j room e w}.indicator (fun _ => (1:ℝ))
  let Wg (w : PairedHistory N a n) := W w*G w
  have Gm : Measurable G := measurable_const.indicator (centered_pivot_good_set j room e)
  have gb : BM G := ⟨Gm,1,fun w => by
    by_cases h : centeredPivotGood j room e w <;> simp [G,h]⟩
  have g0 (w : PairedHistory N a n) : 0 ≤ G w := by
    by_cases h : centeredPivotGood j room e w <;> simp [G,h]
  have wg := wb.mul gb
  have wg0 (w) : 0 ≤ Wg w := mul_nonneg (w0 w) (g0 w)
  have kept (w : PairedHistory N a n) (u v : SUtwo.El) :
      Wg (w.1,updateBothHistoryLinks w.2 j e u v) = Wg w := by
    unfold Wg G
    rw [frozen w u v]
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,centered_pivot_good_update hn j room e w u v]
  have mean := centered_pivot_fast_retained_mean hn β0 j room e Wg wg wg0 kept
  have bb := centered_pivot_fast_bm β j room e
  have paid := contour_paid_mass_from_mean wg bb wg0 mean
  have loss : (∫ w,W w ∂μ)-480*wilsonVacuumLocalThermalConstant a/β ≤ ∫ w,Wg w ∂μ := by
    have eq (w : PairedHistory N a n) : W w = Wg w+W w*bad w := by
      by_cases h : centeredPivotGood j room e w <;>
        simp [Wg,G,bad,centeredPivotBadIndicator,Set.indicator_apply,h]
    have ib := centered_pivot_bad_indicator_bm j room e
    have cost := integral_mono (wb.mul ib).int (ib.int (μ := μ)) fun w => by
      have h0 : 0 ≤ bad w := by
        by_cases h : centeredPivotGood j room e w <;> simp [bad,centeredPivotBadIndicator,h]
      exact (mul_le_mul_of_nonneg_right (w1 w) h0).trans_eq (one_mul _)
    have bound := cost.trans (centered_pivot_bad_mass hn hβ j room e)
    have total : (∫ w,W w ∂μ) = ∫ w,Wg w+W w*bad w ∂μ :=
      integral_congr_ae (Eventually.of_forall eq)
    rw [total,integral_add (wg.int (μ := μ)) (wb.mul ib).int]
    linarith only [bound]
  have fastExpB : BM (fun w => Real.exp (-B w)) :=
    ⟨bb.1.neg.exp,1,fun w => by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (centered_pivot_fast_nonneg β0.le j room e w))⟩
  have oddsM : Measurable (fun w => |contourOdds (A w)|) :=
    (continuous_contourOdds.measurable.comp (centered_pivot_action_measurable hn β0.le j room e)).abs
  have odds1 (w) : |contourOdds (A w)| ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have acceptB : BM (fun w => 1-|contourOdds (A w)|) :=
    ⟨measurable_const.sub oddsM,1,fun w => by
      rw [abs_of_nonneg (sub_nonneg.mpr (odds1 w))]
      exact sub_le_self _ (abs_nonneg _)⟩
  have compare := integral_mono (μ := μ) (wg.mul fastExpB).int (wb.mul acceptB).int fun w => by
    change Wg w*Real.exp (-B w) ≤ W w*(1-|contourOdds (A w)|)
    by_cases good : centeredPivotGood j room e w
    · have h := centered_pivot_action_le_fast_of_good hn β0.le j room e w good
      have le := (Real.exp_le_exp.mpr (neg_le_neg h)).trans
        (show Real.exp (-|A w|) ≤ 1-|contourOdds (A w)| by linarith only [abs_contourOdds_le (A w)])
      have eq : Wg w = W w := by simp [Wg,G,Set.indicator_apply,good]
      rw [eq]
      exact mul_le_mul_of_nonneg_left le (w0 w)
    · have eq : Wg w = 0 := by simp [Wg,G,Set.indicator_apply,good]
      rw [eq,zero_mul]
      exact mul_nonneg (w0 w) (sub_nonneg.mpr (odds1 w))
  exact (mul_le_mul_of_nonneg_left loss (Real.exp_pos _).le).trans (paid.trans compare)

private theorem centered_pivot_action_frozen_by_later_draw (β : ℝ)
    (j k : Fin N) (room : j.val+1 < N) (e f : Tile a n) (gap : j.val+1 < k.val)
    (w : PairedHistory N a n) (u v : SUtwo.El) :
    centeredPivotAction β j room e (w.1,updateBothHistoryLinks w.2 k f u v) =
      centeredPivotAction β j room e w := by
  let w' : PairedHistory N a n := (w.1,updateBothHistoryLinks w.2 k f u v)
  have window (z : PairedHistory N a n) (s t : SUtwo.El) :
      firstHistoryMiddleWindow j room (z.1,updateBothHistoryLinks z.2 k f s t) =
        firstHistoryMiddleWindow j room z := by
    have node (i : Fin (N+1)) (hi : i.val ≤ j.val+2) :
        Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 (updateBothHistoryLinks z.2 k f s t) i =
          Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i := by
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        have ne : i ≠ k := by
          intro eq
          have bound := congrArg Fin.val eq
          simp only [Fin.val_succ] at hi
          omega
        change updateBothHistoryLinks z.2 k f s t i = z.2 i
        exact Function.update_of_ne ne _ _
    have h₀ := node j.castSucc (by simp)
    have h₁ := node j.succ (by simp)
    have h₂ := node (nextHistoryRow j room).succ (by simp [nextHistoryRow])
    unfold firstHistoryMiddleWindow
    rw [h₀]
    exact congrArg₂ (fun y t => wilsonMiddleWindow
      (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j.castSucc).1 y t)
      (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
  have before : firstHistoryMiddleWindow j room w' = firstHistoryMiddleWindow j room w :=
    window w u v
  have after : firstHistoryMiddleWindow j room (swapPairedHistory w') =
      firstHistoryMiddleWindow j room (swapPairedHistory w) := by
    unfold w'
    rw [swap_both_pivot_update w]
    exact window (swapPairedHistory w) v u
  have read : pinnedHistoryLink w'.1 w'.2 (j.succ,e) =
      pinnedHistoryLink w.1 w.2 (j.succ,e) := by
    have ne : (j.succ,e) ≠ (k.succ,f) := by
      intro h
      have eq := congrArg (fun l : PinnedLink N a n => l.1.val) h
      simp only [Fin.val_succ] at eq
      omega
    exact (update_both_pivot_read w k f u v (j.succ,e)).trans (if_neg ne)
  change centeredPivotAction β j room e w' = _
  simp only [centeredPivotAction,historyPivotUpdateAction,centeredPivotFrame,historyPivotFrameRead,before,after,read]

private theorem ordered_survival_with_leakage {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (q : ℕ → X → ℝ) (M : ℕ) {δ err : ℝ}
    (δ1 : δ ≤ 1) (err0 : 0 ≤ err)
    (qm : ∀ j < M, Measurable (q j)) (q0 : ∀ j < M, ∀ x, 0 ≤ q j x) (q1 : ∀ j < M, ∀ x, q j x ≤ 1)
    (pay : ∀ j < M,
      let W := fun x => ∏ i ∈ Finset.range j,q i x
      δ*((∫ x,W x ∂μ)-err) ≤ ∫ x,W x*(1-q j x) ∂μ) :
    (∫ x,∏ i ∈ Finset.range M,q i x ∂μ) ≤ Real.exp (-(δ*(M:ℝ)))+err := by
  let W (j : ℕ) (x : X) := ∏ i ∈ Finset.range j,q i x
  have wb (j : ℕ) (hj : j ≤ M) : BM (W j) := by
    refine ⟨Finset.measurable_prod _ (fun i hi => qm i ((Finset.mem_range.mp hi).trans_le hj)),1,fun x => ?_⟩
    rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => q0 i ((Finset.mem_range.mp hi).trans_le hj) x)]
    exact Finset.prod_le_one (fun i hi => q0 i ((Finset.mem_range.mp hi).trans_le hj) x)
      (fun i hi => q1 i ((Finset.mem_range.mp hi).trans_le hj) x)
  have bound (j : ℕ) (hj : j ≤ M) : (∫ x,W j x ∂μ) ≤ (1-δ)^j+err := by
    induction j with
    | zero => simpa [W] using err0
    | succ j ih =>
      have hj' : j < M := hj
      have h := pay j hj'
      change δ*((∫ x,W j x ∂μ)-err) ≤ ∫ x,W j x*(1-q j x) ∂μ at h
      have loss (x : X) : W j x*(1-q j x) = W j x-W (j+1) x := by
        simp only [W,Finset.prod_range_succ,mul_sub,mul_one]
      simp_rw [loss] at h
      rw [integral_sub (wb j hj'.le).int (wb (j+1) hj).int] at h
      have next : (∫ x,W (j+1) x ∂μ) ≤ (1-δ)*(∫ x,W j x ∂μ)+δ*err := by linarith only [h]
      refine next.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih hj'.le) (sub_nonneg.mpr δ1)) le_rfl).trans_eq ?_)
      rw [pow_succ]
      ring
  refine (bound M le_rfl).trans (add_le_add ?_ le_rfl)
  have power := pow_le_pow_left₀ (sub_nonneg.mpr δ1)
    (show 1-δ ≤ Real.exp (-δ) by linarith only [Real.add_one_le_exp (-δ)]) M
  exact power.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

/-- Time-separated centered exchanges remove a uniform fraction
from the native surviving odds, with an additive error that vanishes
as the coupling grows. The error does not grow with the number of
cuts. -/
theorem centered_pivot_ordered_survival_le (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (M : ℕ) (j : ℕ → Fin N) (room : ∀ r, (j r).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k < M, ∀ i < k, (j i).val+1 < (j k).val) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let q (r : ℕ) (w : PairedHistory N a n) := |contourOdds (centeredPivotAction β (j r) (room r) (e r) w)|
    let δ := Real.exp (-(2*max (2*Radial.K) 2))
    (∫ w,∏ r ∈ Finset.range M,q r w ∂μ) ≤
      Real.exp (-(δ*(M:ℝ)))+480*wilsonVacuumLocalThermalConstant a/β := by
  intro μ q δ
  have hβ0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ0 N
  have δ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0:ℝ) ≤ max (2*Radial.K) 2 := le_trans (by norm_num) (le_max_right _ _)
    change -(2*max (2*Radial.K) 2) ≤ 0
    linarith)
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have qM (k : ℕ) : Measurable (q k) :=
    (continuous_contourOdds.measurable.comp (centered_pivot_action_measurable hn hβ0 (j k) (room k) (e k))).abs
  have q0 (k) (w) : 0 ≤ q k w := abs_nonneg _
  have q1 (k) (w) : q k w ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  refine ordered_survival_with_leakage q M δ1 (by positivity) (fun k _ => qM k)
    (fun k _ => q0 k) (fun k _ => q1 k) ?_
  intro k hk W
  have w0 (w) : 0 ≤ W w := Finset.prod_nonneg (fun i _ => q0 i w)
  have w1 (w) : W w ≤ 1 := Finset.prod_le_one (fun i _ => q0 i w) (fun i _ => q1 i w)
  have wb : BM W := ⟨Finset.measurable_prod _ (fun i _ => qM i),1,
    fun w => by rw [abs_of_nonneg (w0 w)]; exact w1 w⟩
  have frozen (w : PairedHistory N a n) (u v : SUtwo.El) :
      W (w.1,updateBothHistoryLinks w.2 (j k) (e k) u v) = W w := by
    apply Finset.prod_congr rfl
    intro i hi
    change |contourOdds (centeredPivotAction β (j i) (room i) (e i)
      (w.1,updateBothHistoryLinks w.2 (j k) (e k) u v))| = |contourOdds (centeredPivotAction β (j i) (room i) (e i) w)|
    rw [centered_pivot_action_frozen_by_later_draw β (j i) (j k) (room i) (e i) (e k)
      (spaced k hk i (Finset.mem_range.mp hi)) w u v]
  exact centered_pivot_survivor_payment hn hβ (j k) (room k) (e k) W wb w0 w1 frozen

/-- The centered schedule pays from the actual current survivor at
every date. Its bound has no additive weak-staple error. -/
theorem centered_pivot_ordered_survival_le_without_rejection (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (M : ℕ) (j : ℕ → Fin N) (room : ∀ r, (j r).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k < M, ∀ i < k, (j i).val+1 < (j k).val) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let δ := (centeredPivotCapFloor β)^2
    (∫ w,∏ r ∈ Finset.range M, |contourOdds (centeredPivotAction β (j r) (room r) (e r) w)| ∂μ) ≤
      Real.exp (-(δ*(M:ℝ))) := by
  intro μ δ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let q (r : ℕ) (w : PairedHistory N a n) := |contourOdds (centeredPivotAction β (j r) (room r) (e r) w)|
  have D0 : 0 ≤ centeredPivotCapFloor β := by unfold centeredPivotCapFloor; positivity
  have D1 : centeredPivotCapFloor β ≤ 1 := by
    unfold centeredPivotCapFloor
    have h : 1/(12*β) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 12*β)]
      linarith
    have square : (1/(12*β))^2 ≤ 1 := (pow_le_pow_left₀ (by positivity) h 2).trans_eq (one_pow _)
    have div : (1/(12*β))^2/(8*Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [square,Real.pi_gt_three]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) div).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  have δ1 : δ ≤ 1 := (pow_le_pow_left₀ D0 D1 2).trans_eq (one_pow _)
  have qm (k : ℕ) : Measurable (q k) :=
    (continuous_contourOdds.measurable.comp (centered_pivot_action_measurable hn β0 (j k) (room k) (e k))).abs
  have q0 (k) (z) : 0 ≤ q k z := abs_nonneg _
  have q1 (k) (z) : q k z ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have survival := integral_survival_product_le_of_paid_mass (μ := μ) q M (fun _ => δ)
    (fun _ _ => δ1) (fun k _ => qm k) (fun k _ => q0 k) (fun k _ => q1 k) ?_
  · have power := pow_le_pow_left₀ (sub_nonneg.mpr δ1)
      (show 1-δ ≤ Real.exp (-δ) by linarith only [Real.add_one_le_exp (-δ)]) M
    simp only [Finset.prod_const,Finset.card_range] at survival
    exact survival.trans (power.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring))
  · intro k hk
    let W (w : PairedHistory N a n) := ∏ i ∈ Finset.range k,q i w
    have w0 (z) : 0 ≤ W z := Finset.prod_nonneg fun i _ => q0 i z
    have wb : BM W := ⟨Finset.measurable_prod _ (fun i _ => qm i),1,fun z => by
      rw [abs_of_nonneg (w0 z)]
      exact Finset.prod_le_one (fun i _ => q0 i z) (fun i _ => q1 i z)⟩
    have frozen (z : PairedHistory N a n) (u v : SUtwo.El) :
        W (z.1,updateBothHistoryLinks z.2 (j k) (e k) u v) = W z := by
      apply Finset.prod_congr rfl
      intro i hi
      change |contourOdds (centeredPivotAction β (j i) (room i) (e i)
        (z.1,updateBothHistoryLinks z.2 (j k) (e k) u v))| = |contourOdds (centeredPivotAction β (j i) (room i) (e i) z)|
      rw [centered_pivot_action_frozen_by_later_draw β (j i) (j k) (room i) (e i) (e k)
        (spaced k hk i (Finset.mem_range.mp hi)) z u v]
    exact centered_pivot_survivor_payment_without_rejection hn hβ (j k) (room k) (e k) W wb w0 frozen

/-- A centered native block of sufficient length pays at least
half of the original mass, uniformly in the volume. -/
theorem centered_pivot_block_pays_half (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (M : ℕ) (j : ℕ → Fin N) (room : ∀ r, (j r).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k < M, ∀ i < k, (j i).val+1 < (j k).val)
    (enough : Real.log 2 ≤ (centeredPivotCapFloor β)^2*(M:ℝ)) :
    (∫ w,∏ r ∈ Finset.range M, |contourOdds (centeredPivotAction β (j r) (room r) (e r) w)|
      ∂wilsonStationaryPairPathLaw β N) ≤ 1/2 := by
  refine (centered_pivot_ordered_survival_le_without_rejection hn hβ M j room e spaced).trans ?_
  calc
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg enough)
    _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ)),one_div]

/-- A late centered block contracts the mass that actually reaches
it. The earlier centered pivots leave each later draw fresh. -/
theorem centered_pivot_relative_block_decay (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (start M : ℕ) (j : ℕ → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k < start+M, ∀ i < k, (j i).val+1 < (j k).val) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (centeredPivotAction β (j i) (room i) (e i) z)|
    (∫ z,W (start+M) z ∂μ) ≤
      Real.exp (-((centeredPivotCapFloor β)^2*(M:ℝ)))*(∫ z,W start z ∂μ) := by
  intro μ W
  let δ := (centeredPivotCapFloor β)^2
  let q k z := |contourOdds (centeredPivotAction β (j k) (room k) (e k) z)|
  let mass k := ∫ z,W k z ∂μ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have qm (k : ℕ) : Measurable (q k) :=
    (continuous_contourOdds.measurable.comp (centered_pivot_action_measurable hn β0 (j k) (room k) (e k))).abs
  have q0 (k) (z) : 0 ≤ q k z := abs_nonneg _
  have q1 (k) (z) : q k z ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have w0 (k) (z) : 0 ≤ W k z := Finset.prod_nonneg fun i _ => q0 i z
  have wb (k) : BM (W k) := ⟨Finset.measurable_prod _ (fun i _ => qm i),1,fun z => by
    rw [abs_of_nonneg (w0 k z)]
    exact Finset.prod_le_one (fun i _ => q0 i z) (fun i _ => q1 i z)⟩
  have step (k : ℕ) (hk : k < start+M) : mass (k+1) ≤ Real.exp (-δ)*mass k := by
    have frozen (z : PairedHistory N a n) (u v : SUtwo.El) :
        W k (z.1,updateBothHistoryLinks z.2 (j k) (e k) u v) = W k z := by
      apply Finset.prod_congr rfl
      intro i hi
      change q i (z.1,updateBothHistoryLinks z.2 (j k) (e k) u v) = q i z
      unfold q
      rw [centered_pivot_action_frozen_by_later_draw β (j i) (j k) (room i) (e i) (e k)
        (spaced k hk i (Finset.mem_range.mp hi)) z u v]
    have pay := centered_pivot_survivor_payment_without_rejection hn hβ (j k) (room k) (e k)
      (W k) (wb k) (w0 k) frozen
    have next (z : PairedHistory N a n) : W (k+1) z = W k z*q k z := Finset.prod_range_succ _ _
    change δ*mass k ≤ ∫ z,W k z*(1-q k z) ∂μ at pay
    simp_rw [mul_sub,mul_one,← next] at pay
    rw [integral_sub (wb k).int (wb (k+1)).int] at pay
    have h : mass (k+1) ≤ (1-δ)*mass k := by unfold mass at *; linarith only [pay]
    have rate : 1-δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    exact h.trans (mul_le_mul_of_nonneg_right rate (integral_nonneg (w0 k)))
  have bound (r : ℕ) (hr : r ≤ M) :
      mass (start+r) ≤ Real.exp (-(δ*(r:ℝ)))*mass start := by
    induction r with
    | zero => simp
    | succ r ih =>
      have active : start+r < start+M := by omega
      calc
        _ ≤ Real.exp (-δ)*mass (start+r) := step (start+r) active
        _ ≤ Real.exp (-δ)*(Real.exp (-(δ*(r:ℝ)))*mass start) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) (Real.exp_nonneg _)
        _ = _ := by rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]; congr 2; ring
  exact bound M le_rfl

/-- A literal recorded time rail supplies ordered native spatial
exchanges. The survival bound is uniform in the fine depth, and its
weak-staple error vanishes at high coupling. -/
theorem pisot_centered_chart_time_rail_survival
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (S : Finset (PinnedLink N a n)) (v : PinnedLink N a n) (hv : v ∈ S)
    (direction : Flat a) (M : ℕ) (long : 3*M ≤ v.1.val) :
    let E := wilsonRefinedChartEdges b S
    ∃ (x o : Cover) (K : ℕ), ∀ m ≥ K,
      let C := pisotRefinedCoverEdges sigma m E
      let c := (sigma.mat^m).mulVec o
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        Set.InjOn (fun x => exchangeTorusSite nf (t+x)) ↑(coverChartVertices C) ∧
        ∃ (j : ℕ → Fin Nf) (room : ∀ i, (j i).val+1 < Nf) (e : ℕ → Tile a nf),
          (∀ i < M, ∃ d ∈ coverReturnReadLinks ((sigma.mat^m).mulVec (spacedCoverTimeEdge a x i).1)
            (substitutionReturnPath sigma m a),
            (exchangeTorusSite nf (t+d.1),d.2) =
              (plane a (((j i).val+1 : ℕ) : Per nf) (e i).1,(e i).2.val) ∧
            (∀ q ∈ C, coverStripLayer c q.1 = coverStripLayer c d.1 → q = d)) ∧
          ∀ {β : ℝ}, 1 ≤ β →
            let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
            let δ := Real.exp (-(2*max (2*Radial.K) 2))
            (∫ w,∏ i ∈ Finset.range M,
              |contourOdds (centeredPivotAction β (j i) (room i) (e i) w)| ∂μ) ≤
              Real.exp (-(δ*(M:ℝ)))+480*wilsonVacuumLocalThermalConstant a/β := by
  classical
  intro E
  obtain ⟨x,rail⟩ := wilson_refined_chart_has_time_rail b S v hv M long
  obtain ⟨o,K₁,sections⟩ := pisot_refined_spaced_temporal_sections sigma pisot irreducible lengths
    E a direction.val x M rail
  obtain ⟨K₂,record⟩ := pisot_refined_wilson_chart_thermal sigma pisot irreducible lengths b S 1 (by norm_num)
  refine ⟨x,o,max K₁ K₂,fun m hm => ?_⟩
  intro C c
  obtain ⟨d,licensed,ordering⟩ := sections m ((le_max_left K₁ K₂).trans hm)
  obtain ⟨_,t,B,placed⟩ := record m ((le_max_right K₁ K₂).trans hm)
  refine ⟨t,max B 2,fun nf Nf hn hN => ?_⟩
  obtain ⟨injective,changeTime,recorded,_,_⟩ :=
    placed nf Nf ((le_max_left B 2).trans_lt hn) ((le_max_left B 2).trans hN)
  have dC (i : Fin M) : d i ∈ C := Finset.mem_biUnion.mpr
    ⟨spacedCoverTimeEdge a x i,rail i,List.mem_toFinset.mpr (licensed i).1⟩
  have dV (i : Fin M) : (d i).1 ∈ coverChartVertices C :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d i,dC i,rfl⟩)
  have available (i : Fin M) :=
    interior_spatial_address_is_buffered_pivot (N := Nf) (exchangeTorusSite nf (t+(d i).1),(d i).2)
      ((licensed i).2.1.symm ▸ direction.property) (recorded (d i) (dC i)).1 (recorded (d i) (dC i)).2
  choose j room e native using available
  have cutTime (i : Fin M) : (exchangeTorusSite nf (t+(d i).1) a).val = (j i).val+1 := by
    let q := congrArg (fun l : Edge (Site nf) => (l.1 a).val) (native i).2
    simpa only [plane_pos,ZMod.val_natCast_of_lt (native i).1] using q
  have gap (i k : Fin M) (ord : i < k) : (j i).val+1 < (j k).val := by
    have eq := changeTime (d i).1 (dV i) (d k).1 (dV k)
    rw [cutTime i,cutTime k] at eq
    have h := ordering i k ord
    omega
  have bufferN : 2 ≤ Nf := (le_max_right B 2).trans hN
  let J (i : ℕ) : Fin Nf := if hi : i < M then j ⟨i,hi⟩ else ⟨0,by omega⟩
  let E' (i : ℕ) : Tile a nf := if hi : i < M then e ⟨i,hi⟩ else (0,direction)
  have H (i : ℕ) : (J i).val+1 < Nf := by
    unfold J
    split_ifs with hi
    · exact room ⟨i,hi⟩
    · change 1 < Nf
      omega
  refine ⟨injective,J,H,E',?_,?_⟩
  · intro i hi
    refine ⟨d ⟨i,hi⟩,(licensed ⟨i,hi⟩).1,?_,(licensed ⟨i,hi⟩).2.2⟩
    simpa only [J,E',dif_pos hi] using (native ⟨i,hi⟩).2
  intro β hβ
  have n3 : 3 ≤ nf.val := by have := (le_max_right B 2).trans_lt hn; omega
  exact centered_pivot_ordered_survival_le n3 hβ M J H E' (fun k hk i hi => by
    simpa only [J,dif_pos hk,dif_pos (hi.trans hk)] using
      gap ⟨i,hi.trans hk⟩ ⟨k,hk⟩ hi)

private theorem centered_pivot_action_reverse (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    centeredPivotAction β j room e (exchangeCenteredPivot j room e w) =
      -centeredPivotAction β j room e w := by
  let T := exchangeCenteredPivot j room e
  let A := centeredPivotAction β j room e
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  have invol : T (T w) = w := exchange_history_pivot_involutive j e _
    (centered_pivot_frame_frozen hn j room e) w
  have changeLaw (z) : d (T z) = Real.exp (-A z)*d z :=
    history_pivot_update_density hn hβ j room e z _ _
  have eq : Real.exp (-A (T w)+ -A w) = 1 := by
    apply (mul_right_cancel₀ (pinned_direct_history_density_pos hβ w.1 w.2).ne')
    rw [Real.exp_add,mul_assoc,← changeLaw w,← changeLaw (T w),invol,one_mul]
  have exponent := Real.exp_injective (eq.trans Real.exp_zero.symm)
  change A (T w) = -A w
  linarith only [exponent]

/-- The signed recurrence is the same ordered cancellation used for
contour exchanges. A read that changes sign at each selected native
pivot inherits the exponential bound, including the weak-staple error. -/
theorem centered_pivot_odd_read_decay (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (M : ℕ) (j : ℕ → Fin N) (room : ∀ r, (j r).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k < M, ∀ i < k, (j i).val+1 < (j k).val)
    (F : PairedHistory N a n → ℝ) (fb : BM F)
    (odd : ∀ k < M, ∀ w, F (exchangeCenteredPivot (j k) (room k) (e k) w) = -F w)
    {L : ℝ} (L0 : 0 ≤ L) (bound : ∀ w, |F w| ≤ L) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let δ := Real.exp (-(2*max (2*Radial.K) 2))
    |∫ w,F w ∂μ| ≤ L*(Real.exp (-(δ*(M:ℝ)))+480*wilsonVacuumLocalThermalConstant a/β) := by
  intro μ δ
  have hβ0 := zero_le_one.trans hβ
  let ν := Slice.trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ0).wilson_vacuum_probability
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ0 N
  let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ0) N
  let A (k : ℕ) := centeredPivotAction β (j k) (room k) (e k)
  let T (k : ℕ) := exchangeCenteredPivot (j k) (room k) (e k)
  have Am (k) : Measurable (A k) := centered_pivot_action_measurable hn hβ0 (j k) (room k) (e k)
  have pres (k) : MeasurePreserving (T k) base base :=
    exchange_history_pivot_reference_preserving hβ0 (j k) (e k) _
      (centered_pivot_frame_measurable (j k) (room k) (e k))
      (centered_pivot_frame_frozen hn (j k) (room k) (e k))
  have weight (k) (w) : d (T k w) = Real.exp (-A k w)*d w :=
    history_pivot_update_density hn hβ0 (j k) (room k) (e k) w _ _
  have reverse (k) (w) : A k (T k w) = -A k w :=
    centered_pivot_action_reverse hn hβ0 (j k) (room k) (e k) w
  have earlier (i k) (hi : i < k) (hk : k < M) (w) : A i (T k w) = A i w :=
    centered_pivot_action_frozen_by_later_draw β (j i) (j k) (room i) (e i) (e k) (spaced k hk i hi) w _ _
  have signed := integral_eq_ordered_contourOdds_product (μ := base) db fb M A T
    (fun k _ => Am k) (fun k _ => pres k) odd (fun k _ => weight k) (fun k _ => reverse k) earlier
  have integralNative (G : PairedHistory N a n → ℝ) (Gb : BM G) :
      (∫ w,G w ∂μ) = ∫ w,d w*G w ∂base := by
    rw [wilson_stationary_pair_path_integral hβ0 Gb]
    exact (integral_prod _ ((db.mul Gb).int (μ := base))).symm
  let Q (w : PairedHistory N a n) := ∏ i ∈ Finset.range M,contourOdds (A i w)
  have point (k) (w : PairedHistory N a n) : |contourOdds (A k w)| ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have qb : BM Q := ⟨Finset.measurable_prod _ (fun i _ => continuous_contourOdds.measurable.comp (Am i)),1,
    fun w => by
      unfold Q
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => point i w)⟩
  have qabs : BM (fun w => |Q w|) := ⟨qb.1.abs,1,fun w => by
    rw [abs_abs]
    unfold Q
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => point i w)⟩
  have eq : (∫ w,F w ∂μ) = ∫ w,F w*Q w ∂μ := by
    rw [integralNative F fb,integralNative _ (fb.mul qb)]
    simpa only [Q,mul_assoc] using signed
  have absI : Integrable (fun w => |F w*Q w|) μ := (fb.mul qb).int.abs
  have cmp := integral_mono absI (qabs.int.const_mul L) fun w => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound w) (abs_nonneg _)
  change (∫ w,|F w*Q w| ∂μ) ≤ ∫ w,L*|Q w| ∂μ at cmp
  rw [integral_const_mul] at cmp
  have survive := centered_pivot_ordered_survival_le hn hβ M j room e spaced
  have qcap : (∫ w,|Q w| ∂μ) ≤ Real.exp (-(δ*(M:ℝ)))+480*wilsonVacuumLocalThermalConstant a/β := by
    simpa only [Q,Finset.abs_prod] using survive
  rw [eq]
  have absolute : |∫ w,F w*Q w ∂μ| ≤ ∫ w,|F w*Q w| ∂μ :=
    abs_integral_le_integral_abs
  exact absolute.trans (cmp.trans (mul_le_mul_of_nonneg_left qcap L0))


/-- The reference pivot pays against the actual earlier shell odds.
Only the positive part of the integrated, surviving-mass discrepancy
is charged, and the leakage bound has no factor multiplying it by M. -/
theorem selected_shell_survival_le_centered_pivot_leakage
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) (M : ℕ)
    (j : ℕ → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ℕ → Tile a n)
    (R : ℕ → Finset (PinnedLink N a n))
    (U : ∀ k, ShellInteriorField (R k) → Thread SUtwo a n) (Um : ∀ k, Measurable (U k))
    (fresh : ∀ k < M, ∀ i < k, ((j k).succ,e k) ∉ pinnedContourGrow (R i)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let q k (w : PairedHistory N a n) := |contourOdds (selectedShellLogAction β (R k) (U k) w)|
    let p k (w : PairedHistory N a n) := |contourOdds (centeredPivotAction β (j k) (room k) (e k) w)|
    let W k (w : PairedHistory N a n) := ∏ i ∈ Finset.range k,q i w
    let δ := Real.exp (-(2*max (2*Radial.K) 2))
    let mismatch k := ∫ w,W k w*(q k w-p k w) ∂μ
    let bills := insert 0 ((Finset.range M).image mismatch)
    (∫ w,W M w ∂μ) ≤ Real.exp (-(δ*(M:ℝ)))+
      480*wilsonVacuumLocalThermalConstant a/β+bills.max' (Finset.insert_nonempty _ _)/δ := by
  classical
  intro μ q p W δ mismatch bills
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have oddsB {f : PairedHistory N a n → ℝ} (fm : Measurable f) :
      BM (fun w => |contourOdds (f w)|) :=
    ⟨(continuous_contourOdds.measurable.comp fm).abs,1,fun w => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
  have qb (k) : BM (q k) :=
    oddsB (selected_shell_log_action_bm β0 (R k) (U k) (Um k)).1
  have pb (k) : BM (p k) := oddsB (centered_pivot_action_measurable hn β0 (j k) (room k) (e k))
  have q0 (k) (w) : 0 ≤ q k w := abs_nonneg _
  have q1 (k) (w) : q k w ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  let b := bills.max' (Finset.insert_nonempty _ _)
  have b0 : 0 ≤ b := Finset.le_max' bills 0 (Finset.mem_insert_self _ _)
  have δ0 : 0 < δ := Real.exp_pos _
  have δ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have h : (0:ℝ) ≤ max (2*Radial.K) 2 := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _)
    change -(2*max (2*Radial.K) 2) ≤ 0
    linarith)
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let err := 480*wilsonVacuumLocalThermalConstant a/β+b/δ
  have err0 : 0 ≤ err := add_nonneg (by positivity) (div_nonneg b0 δ0.le)
  have bound := ordered_survival_with_leakage (μ := μ) q M δ1 err0
    (fun k _ => (qb k).1) (fun k _ => q0 k) (fun k _ => q1 k)
  have loss (k : ℕ) (hk : k < M) :
      δ*((∫ w,W k w ∂μ)-err) ≤ ∫ w,W k w*(1-q k w) ∂μ := by
    have w0 (w) : 0 ≤ W k w := Finset.prod_nonneg (fun i _ => q0 i w)
    have w1 (w) : W k w ≤ 1 := Finset.prod_le_one (fun i _ => q0 i w) (fun i _ => q1 i w)
    have wb : BM (W k) := ⟨Finset.measurable_prod _ (fun i _ => (qb i).1),1,fun w => by
      rw [abs_of_nonneg (w0 w)]
      exact w1 w⟩
    have frozen (w : PairedHistory N a n) (u v : SUtwo.El) :
        W k (w.1,updateBothHistoryLinks w.2 (j k) (e k) u v) = W k w := by
      apply Finset.prod_congr rfl
      intro i hi
      have out := fresh k hk i (Finset.mem_range.mp hi)
      let x : PairedHistory N a n := (w.1,updateBothHistoryLinks w.2 (j k) (e k) u v)
      have eq (l : PinnedLink N a n) (hl : l ∈ pinnedContourGrow (R i)) :
          pinnedHistoryLink x.1 x.2 l = pinnedHistoryLink w.1 w.2 l := by
        have ne : l ≠ ((j k).succ,e k) := fun h => out (h ▸ hl)
        exact (update_both_pivot_read w (j k) (e k) u v l).trans (if_neg ne)
      have action := selected_shell_log_action_congr β (R i) (U i) x w
        (fun l hl => eq l (Finset.mem_union_left _ hl)) (fun I hI l hl => by
          obtain ⟨c,hc,hin⟩ := (Finset.mem_filter.mp hI).2.1
          exact eq l (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,I,hl,c,hc,hin⟩)))
      change |contourOdds (selectedShellLogAction β (R i) (U i) x)| =
        |contourOdds (selectedShellLogAction β (R i) (U i) w)|
      rw [action]
    have paid := centered_pivot_survivor_payment hn hβ (j k) (room k) (e k) (W k) wb w0 w1 frozen
    change δ*((∫ w,W k w ∂μ)-480*wilsonVacuumLocalThermalConstant a/β) ≤
      ∫ w,W k w*(1-p k w) ∂μ at paid
    have changeLoss :
        (∫ w,W k w*(1-p k w) ∂μ) =
          (∫ w,W k w*(1-q k w) ∂μ)+mismatch k := by
      have point (w : PairedHistory N a n) :
          W k w*(1-p k w) = W k w*(1-q k w)+W k w*(q k w-p k w) := by ring
      simp_rw [point]
      exact integral_add (wb.mul ((BM.const 1).sub (qb k))).int (wb.mul ((qb k).sub (pb k))).int
    have cap : mismatch k ≤ b := Finset.le_max' bills _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩))
    rw [changeLoss] at paid
    have eδ : δ*err = δ*(480*wilsonVacuumLocalThermalConstant a/β)+b := by
      dsimp [err]
      rw [mul_add,mul_comm δ (b/δ),div_mul_cancel₀ _ δ0.ne']
    rw [mul_sub,eδ]
    rw [mul_sub] at paid
    linarith only [cap,paid]
  have limit := bound (fun k hk => loss k hk)
  simpa only [W,err,b,add_assoc] using limit


private def centeredPivotDeficit (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let k : ℝ := (Orient.through l).card
  let r := centeredPivotStrength j room e w
  (k-r.1)+(k-r.2)

private theorem centered_pivot_deficit_bm (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    BM (centeredPivotDeficit j room e) := by
  let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
  have c := centered_pivot_strength_continuous j room e
  exact past_pivot_bm_of_continuous
    (((continuous_const (y := k)).sub c.fst).add ((continuous_const (y := k)).sub c.snd))

private theorem centered_pivot_deficit_nonneg (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : 0 ≤ centeredPivotDeficit j room e w := by
  unfold centeredPivotDeficit centeredPivotStrength
  exact add_nonneg (sub_nonneg.mpr (Orient.sq_norm_le _ _)) (sub_nonneg.mpr (Orient.sq_norm_le _ _))

private theorem centered_pivot_deficit_frozen (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n)
    (u v : SUtwo.El) :
    centeredPivotDeficit j room e (w.1,updateBothHistoryLinks w.2 j e u v) =
      centeredPivotDeficit j room e w := by
  obtain ⟨left,right⟩ := middle_windows_both_pivot_update hn j room e w u v
  simp only [centeredPivotDeficit,centeredPivotStrength,left,right,Orient.sq_update (by omega : 2 ≤ n.val)]

private theorem centered_pivot_deficit_le_incident (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) :
    centeredPivotDeficit j room e w ≤ pastPivotIncident j room e w := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let k : ℝ := (Orient.through l).card
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  have p := Orient.link_excess_nonnegative l X
  have q := Orient.link_excess_nonnegative l Y
  change 0 ≤ Orient.fe l X-(k-‖Orient.sq X l‖) at p
  change 0 ≤ Orient.fe l Y-(k-‖Orient.sq Y l‖) at q
  change (k-‖Orient.sq X l‖)+(k-‖Orient.sq Y l‖) ≤ Orient.fe l X+Orient.fe l Y
  linarith only [p,q]

private theorem centered_pivot_action_le_deficit_mul_fast (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n)
    (good : centeredPivotGood j room e w) :
    |centeredPivotAction β j room e w| ≤
      (2*centeredPivotDeficit j room e w)*centeredPivotFast β j room e w := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let k : ℝ := (Orient.through l).card
  let r := centeredPivotStrength j room e w
  let D := centeredPivotDeficit j room e w
  have k1 : 1 ≤ k := by
    change (1:ℝ) ≤ ((Orient.through l).card:ℝ)
    exact_mod_cast (show 1 ≤ (Orient.through l).card from (Orient.through_nonempty l).card_pos)
  have r₁ : r.1 ≤ k := Orient.sq_norm_le _ l
  have r₂ : r.2 ≤ k := Orient.sq_norm_le _ l
  change k ≤ 2*r.1 ∧ k ≤ 2*r.2 at good
  have d₀ : 0 ≤ D := centered_pivot_deficit_nonneg j room e w
  have h : |r.1-r.2| ≤ D := by
    change |r.1-r.2| ≤ (k-r.1)+(k-r.2)
    exact abs_le.mpr ⟨by linarith only [r₂],by linarith only [r₁]⟩
  have p : D ≤ (2*D)*r.1 := by
    have := mul_le_mul_of_nonneg_right (k1.trans good.1) d₀
    nlinarith only [this]
  have q : D ≤ (2*D)*r.2 := by
    have := mul_le_mul_of_nonneg_right (k1.trans good.2) d₀
    nlinarith only [this]
  exact centered_pivot_action_le_fast_factor hn hβ j room e w (2*D) (h.trans p) (h.trans q)

/-- After the two staple directions are aligned, the undivided
action is paid by the product of the strength deficit and the
conditional thermal fluctuation. The probability of a weak staple
is paid separately on the very same native path law. -/
theorem centered_pivot_undivided_loss_le_inverse_beta
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ w, 0 ≤ W w) (w1 : ∀ w, W w ≤ 1)
    (frozen : ∀ w u v, W (w.1,updateBothHistoryLinks w.2 j e u v) = W w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,W w*(1-Real.exp (-|centeredPivotAction β j room e w|)) ∂μ) ≤
      480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β := by
  intro μ
  let β0 : 0 < β := zero_lt_one.trans_le hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0.le N
  let A := centeredPivotAction β j room e
  let B := centeredPivotFast β j room e
  let D := centeredPivotDeficit j room e
  let bad := centeredPivotBadIndicator j room e
  let K := 2*max (2*Radial.K) 2
  let H := wilsonVacuumLocalThermalConstant a
  let WD (w : PairedHistory N a n) := W w*D w
  have db := centered_pivot_deficit_bm j room e
  have bB := centered_pivot_fast_bm β j room e
  have badB := centered_pivot_bad_indicator_bm j room e
  have d0 := centered_pivot_deficit_nonneg j room e
  have bd0 := centered_pivot_fast_nonneg β0.le j room e
  have integr : BM WD := wb.mul db
  have weighted := centered_pivot_fast_retained_mean hn β0 j room e WD integr
    (fun z => mul_nonneg (w0 z) (d0 z)) (fun z u v => by
      unfold WD D
      rw [frozen z u v,centered_pivot_deficit_frozen hn j room e z u v])
  have deficit : (∫ w,WD w ∂μ) ≤ 240*H/β := by
    have budget := past_pivot_budget_mean hn hβ j room e
    have pay (w : PairedHistory N a n) : WD w ≤ (1/β)*pastPivotBudget β j room e w := by
      refine (mul_le_of_le_one_left (d0 w) (w1 w)).trans
        ((centered_pivot_deficit_le_incident j room e w).trans ?_)
      unfold pastPivotBudget
      rw [← mul_assoc,one_div,mul_comm β⁻¹ β,mul_inv_cancel₀ β0.ne',one_mul]
      have price : 0 ≤ pastPivotAnchorPrice j e w :=
        add_nonneg (SUtwo.price_range _).1 (SUtwo.price_range _).1
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) price)
    have t := integral_mono (μ := μ) integr.int
      ((past_pivot_budget_bm β j room e).int.const_mul (1/β)) pay
    rw [integral_const_mul] at t
    exact t.trans ((mul_le_mul_of_nonneg_left budget
      (div_nonneg zero_le_one β0.le)).trans_eq (by ring))
  have dropB : BM (fun w : PairedHistory N a n => 1-Real.exp (-|A w|)) := by
    refine ⟨measurable_const.sub (centered_pivot_action_measurable hn β0.le j room e).abs.neg.exp,
      1,fun w => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))]
    exact sub_le_self _ (Real.exp_nonneg _)
  have point (w : PairedHistory N a n) :
      W w*(1-Real.exp (-|A w|)) ≤ 2*(WD w*B w)+bad w := by
    have t : 1-Real.exp (-|A w|) ≤ |A w| := by linarith only [Real.add_one_le_exp (-|A w|)]
    by_cases h : centeredPivotGood j room e w
    · have e := centered_pivot_action_le_deficit_mul_fast hn β0.le j room e w h
      have p := mul_le_mul_of_nonneg_left (t.trans e) (w0 w)
      have zero : bad w = 0 := by simp [bad,centeredPivotBadIndicator,h]
      rw [zero,add_zero]
      exact p.trans_eq (by dsimp only [WD,D,B]; ring)
    · have one : bad w = 1 := by simp [bad,centeredPivotBadIndicator,h]
      rw [one]
      have p : W w*(1-Real.exp (-|A w|)) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (w0 w)).trans
          ((mul_one _).trans_le (w1 w))
      exact p.trans (le_add_of_nonneg_left (by dsimp only [WD]; positivity [w0 w,d0 w,bd0 w]))
  have i := integral_mono (μ := μ) (wb.mul dropB).int
    (((integr.mul bB).int.const_mul 2).add badB.int) point
  change _ ≤ ∫ w,2*(WD w*B w)+bad w ∂μ at i
  rw [integral_add (f := fun w => 2*(WD w*B w)) (((integr.mul bB).int).const_mul 2) badB.int,
    integral_const_mul] at i
  have first := weighted.trans (mul_le_mul_of_nonneg_left deficit
    (show 0 ≤ K from mul_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))))
  have second := centered_pivot_bad_mass hn hβ j room e
  refine i.trans ((add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) second).trans_eq ?_)
  dsimp only [K,H]
  ring


/-- A shell edit with aligned conditional centers has exactly the
radial pivot action. Conjugation by the frame at the source row
leaves the distance of each centered draw unchanged. -/
theorem history_pivot_action_eq_centered_of_aligned_staples
    (hn : 3 ≤ n.val) (β : ℝ)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) (L R : SUtwo.El) :
    let c := centeredPivotFrame j room e w
    let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
    L⁻¹*c.2*R = c.1 →
      historyPivotUpdateAction β j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹) =
        centeredPivotAction β j room e w := by
  intro c p align
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let z := historyPivotFrameRead j e (centeredPivotFrame j room e) w
  have left : L⁻¹*p.2*R = (L⁻¹*z.2*L)*c.1 := by
    rw [← align]
    unfold z historyPivotFrameRead
    change L⁻¹*p.2*R = (L⁻¹*(p.2*c.2⁻¹)*L)*(L⁻¹*c.2*R)
    group
  have right : L*p.1*R⁻¹ = (L*z.1*L⁻¹)*c.2 := by
    unfold z historyPivotFrameRead
    change L*p.1*R⁻¹ = (L*(p.1*c.1⁻¹)*L⁻¹)*c.2
    rw [← align]
    group
  have same (g v : SUtwo.El) : returnChord (g*v*g⁻¹) 1 = returnChord v 1 := by
    have h := returnChord_right g⁻¹ (g*v) g
    rw [mul_inv_cancel] at h
    exact h.trans (by simpa only [mul_one] using returnChord_left g v 1)
  have eqX :
      Orient.linkExcess l (Function.update X l ((L⁻¹*z.2*L)*c.1)) =
      Orient.linkExcess l (Function.update X l (z.2*c.1)) := by
    change Orient.linkExcess l (Function.update X l ((L⁻¹*z.2*L)*wilsonStapleMode X l)) =
      Orient.linkExcess l (Function.update X l (z.2*wilsonStapleMode X l))
    rw [staple_mode_excess (by omega : 2 ≤ n.val),staple_mode_excess (by omega : 2 ≤ n.val)]
    have h : returnChord (L⁻¹*z.2*L) 1 = returnChord z.2 1 :=
      by simpa only [inv_inv] using same L⁻¹ z.2
    rw [h]
  have eqY :
      Orient.linkExcess l (Function.update Y l ((L*z.1*L⁻¹)*c.2)) =
      Orient.linkExcess l (Function.update Y l (z.1*c.2)) := by
    change Orient.linkExcess l (Function.update Y l ((L*z.1*L⁻¹)*wilsonStapleMode Y l)) =
      Orient.linkExcess l (Function.update Y l (z.1*wilsonStapleMode Y l))
    rw [staple_mode_excess (by omega : 2 ≤ n.val),staple_mode_excess (by omega : 2 ≤ n.val),same]
  change historyPivotUpdateAction β j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹) =
    historyPivotUpdateAction β j room e w (z.2*c.1) (z.1*c.2)
  rw [left,right]
  unfold historyPivotUpdateAction
  change β*((energy (Function.update X l ((L⁻¹*z.2*L)*c.1))-energy X)+
    (energy (Function.update Y l ((L*z.1*L⁻¹)*c.2))-energy Y)) =
    β*((energy (Function.update X l (z.2*c.1))-energy X)+
    (energy (Function.update Y l (z.1*c.2))-energy Y))
  simp only [middle_link_action_from_excess (by omega : 2 ≤ n.val),eqX,eqY]


/-- The contour of an actual free address is exactly its native
two-link update action. Both spatial half weights and both temporal
faces are included in the identity. -/
theorem framed_singleton_contour_eq_pivot_update (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (u : Thread SUtwo a n) (w : PairedHistory N a n) :
    let q := repaintPairedHistory u⁻¹ w
    let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
    let L := u e.1
    let R := u (forward a e.1 e.2)
    pinnedContourLogAction β q.1 q.2 {(j.succ,e)} =
      historyPivotUpdateAction β j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹) := by
  intro q p L R
  let v : PinnedLink N a n := (j.succ,e)
  let E : Finset (PinnedLink N a n) := {v}
  let w' : PairedHistory N a n := (w.1,updateBothHistoryLinks w.2 j e (L⁻¹*p.2*R) (L*p.1*R⁻¹))
  have read (s : PairedHistory N a n) (f : PinnedLink N a n) :
      pinnedHistoryLink (repaintPairedHistory u⁻¹ s).1 (repaintPairedHistory u⁻¹ s).2 f =
        ((pinnedHistoryLink s.1 s.2 f).1,
          (u f.2.1)⁻¹*(pinnedHistoryLink s.1 s.2 f).2*u (forward a f.2.1 f.2.2)) := by
    rcases f with ⟨t,e⟩
    induction t using Fin.cases <;>
      simp [pinnedHistoryLink,repaintPairedHistory,pinnedStripRepaint,pinnedStripRepaintPair,repaint]
  have safe : Disjoint E (pinnedDisagreement N q.1) := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    have atPivot : f = v := Finset.mem_singleton.mp hf
    have atParent := ((Finset.mem_filter.mp h).2).1
    rw [atPivot] at atParent
    exact Fin.succ_ne_zero j atParent
  have frames : repaintPairedHistory u⁻¹ w' = (q.1,exchangePinnedHistory E q.2) := by
    apply paired_history_ext_links
    intro f
    rw [read,pinnedHistoryLink_exchange q.1 q.2 E safe]
    have upd := update_both_pivot_read w j e (L⁻¹*p.2*R) (L*p.1*R⁻¹) f
    change pinnedHistoryLink w'.1 w'.2 f = _ at upd
    rw [upd]
    by_cases h : f = v
    · subst f
      rw [if_pos rfl,if_pos (Finset.mem_singleton_self v)]
      have r := read w v
      change pinnedHistoryLink q.1 q.2 v = (p.1,L⁻¹*p.2*R) at r
      rw [r]
      apply Prod.ext
      · rfl
      · change L⁻¹*(L*p.1*R⁻¹)*R = p.1
        group
    · rw [if_neg h,if_neg (fun hf => h (Finset.mem_singleton.mp hf))]
      exact (read w f).symm
  have re := pinned_strip_repaint_density hβ u⁻¹ w'.1 w'.2
  change wilsonHistoryDensity (wilsonDirectPairRow β) (repaintPairedHistory u⁻¹ w').1
    (repaintPairedHistory u⁻¹ w').2 = _ at re
  rw [frames] at re
  have cut := pinned_contour_log_density hβ q.1 q.2 E safe
  rw [re] at cut
  have update := history_pivot_update_density hn hβ j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹)
  change wilsonHistoryDensity (wilsonDirectPairRow β) w'.1 w'.2 = _ at update
  have gauge : wilsonHistoryDensity (wilsonDirectPairRow β) q.1 q.2 =
      wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 :=
    pinned_strip_repaint_density hβ u⁻¹ w.1 w.2
  rw [gauge] at cut
  exact neg_injective (Real.exp_injective (mul_right_cancel₀
    (pinned_direct_history_density_pos hβ w.1 w.2).ne' (cut.symm.trans update)))

/-- The shared forest frame aligns every retained tree comparison.
For a closing link, the exact obstruction is the based return,
with the two original oriented staple products. -/
theorem held_forest_aligned_link_iff_based
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (c : ShellInteriorField S) (v : {v // wilsonShellInterior S v}) :
    let e := v.1.2
    let u := F.frame c
    (u e.1)⁻¹*(c v).2*u (forward a e.1 e.2) = (c v).1 ↔
      (F.basedLink c v).1 = (F.basedLink c v).2 := by
  intro e u
  let x := F.transport c e.1
  let y := F.transport c (forward a e.1 e.2)
  change (x.2⁻¹*x.1)⁻¹*(c v).2*(y.2⁻¹*y.1) = (c v).1 ↔
    x.1*(c v).1*y.1⁻¹ = x.2*(c v).2*y.2⁻¹
  constructor
  · intro h
    have p := congrArg (fun z : SUtwo.El => x.1*z*y.1⁻¹) h
    change x.1*((x.2⁻¹*x.1)⁻¹*(c v).2*(y.2⁻¹*y.1))*y.1⁻¹ = x.1*(c v).1*y.1⁻¹ at p
    have t : x.1*((x.2⁻¹*x.1)⁻¹*(c v).2*(y.2⁻¹*y.1))*y.1⁻¹ = x.2*(c v).2*y.2⁻¹ := by group
    exact p.symm.trans t
  · intro h
    have p := congrArg (fun z : SUtwo.El => x.1⁻¹*z*y.1) h
    change x.1⁻¹*(x.1*(c v).1*y.1⁻¹)*y.1 = x.1⁻¹*(x.2*(c v).2*y.2⁻¹)*y.1 at p
    have l : x.1⁻¹*(x.1*(c v).1*y.1⁻¹)*y.1 = (c v).1 := by group
    have r : x.1⁻¹*(x.2*(c v).2*y.2⁻¹)*y.1 = (x.2⁻¹*x.1)⁻¹*(c v).2*(y.2⁻¹*y.1) := by group
    exact r.symm.trans (p.symm.trans l)

/-- A recorded tree link framed using the actual conditional centers
pays the radial action only. Closing links are the only places where
a further return comparison is required. -/
theorem held_forest_parent_contour_eq_radial
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (c : ShellInteriorField S) (x : Row a n) (hx : F.depth x ≠ 0)
    (w : PairedHistory N a n)
    (room : (F.link x).1.val+1 < N)
    (read : c ⟨F.link x,F.held x hx⟩ = centeredPivotFrame (F.link x).1 room (F.link x).2 w) :
    let q := repaintPairedHistory (F.frame c)⁻¹ w
    pinnedContourLogAction β q.1 q.2 {((F.link x).1.succ,(F.link x).2)} =
      centeredPivotAction β (F.link x).1 room (F.link x).2 w := by
  intro q
  let v : {v // wilsonShellInterior S v} := ⟨F.link x,F.held x hx⟩
  have align := (held_forest_aligned_link_iff_based F c v).mpr (by
    rw [F.based_link_parent c x hx]
    rfl)
  rw [show c v = centeredPivotFrame (F.link x).1 room (F.link x).2 w from read] at align
  exact (framed_singleton_contour_eq_pivot_update hn hβ _ room _ (F.frame c) w).trans
    (history_pivot_action_eq_centered_of_aligned_staples hn β _ room _ w _ _ align)


/-- A complete common staple gives exactly zero undivided action.
The two draws can differ. The incident energy functions, including
their normalizers, agree on every possible replacement. -/
theorem singleton_contour_zero_of_shared_staple (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n)
    (same : let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
      Orient.sq (firstHistoryMiddleWindow j room w) l =
        Orient.sq (firstHistoryMiddleWindow j room (swapPairedHistory w)) l) :
    pinnedContourLogAction β w.1 w.2 {(j.succ,e)} = 0 := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
  have hx : X l = p.1 :=
    first_history_middle_window_link (by omega : 2 ≤ n.val) j room e w
  have hy : Y l = p.2 :=
    first_history_middle_window_link (by omega : 2 ≤ n.val) j room e (swapPairedHistory w)
  have id : repaintPairedHistory (1 : Thread SUtwo a n) w = w := by
    apply Prod.ext
    · simp [repaintPairedHistory,pinnedStripRepaintPair,repaint_one]
    · funext i
      change pinnedStripRepaintPair 1 (w.2 i) = w.2 i
      simp [pinnedStripRepaintPair,repaint_one]
  have cut := framed_singleton_contour_eq_pivot_update hn hβ j room e (1 : Thread SUtwo a n) w
  dsimp only at cut
  simp only [inv_one,id,Pi.one_apply,one_mul,mul_one] at cut
  change pinnedContourLogAction β w.1 w.2 {(j.succ,e)} =
    historyPivotUpdateAction β j room e w p.2 p.1 at cut
  rw [cut]
  have excess (u : SUtwo.El) : Orient.linkExcess l (Function.update X l u) =
      Orient.linkExcess l (Function.update Y l u) := by
    unfold Orient.linkExcess
    rw [Orient.sq_update (by omega : 2 ≤ n.val),Orient.sq_update (by omega : 2 ≤ n.val)]
    have a := Orient.fe_update (by omega : 2 ≤ n.val) X l (Orient.lift u)
    have b := Orient.fe_update (by omega : 2 ≤ n.val) Y l (Orient.lift u)
    rw [Orient.Φ_lift] at a b
    change Orient.sq X l = Orient.sq Y l at same
    rw [a,b,same]
  have a : Orient.linkExcess l (Function.update Y l p.1) = Orient.linkExcess l X := by
    rw [← excess,← hx,Function.update_eq_self]
  have b : Orient.linkExcess l (Function.update X l p.2) = Orient.linkExcess l Y := by
    rw [excess,← hy,Function.update_eq_self]
  change β*((energy (Function.update X l p.2)-energy X)+
    (energy (Function.update Y l p.1)-energy Y)) = 0
  simp only [middle_link_action_from_excess (by omega : 2 ≤ n.val),a,b]
  ring


private theorem return_chord_conjugacy_at_one (u z : SUtwo.El) :
    returnChord (u*z*u⁻¹) 1 = returnChord z 1 := by
  have h := returnChord_right u⁻¹ (u*z) u
  rw [mul_inv_cancel] at h
  exact h.trans (by simpa only [mul_one] using returnChord_left u z 1)

private theorem return_chord_mul_sq_change (z d : SUtwo.El) :
    |(returnChord (z*d) 1)^2-(returnChord z 1)^2| ≤
      (returnChord d 1)^2+2*returnChord d 1*returnChord z 1 := by
  let A := returnChord (z*d) 1
  let B := returnChord z 1
  let D := returnChord d 1
  have a₀ : 0 ≤ A := norm_nonneg _
  have b₀ : 0 ≤ B := norm_nonneg _
  have d₀ : 0 ≤ D := norm_nonneg _
  have left : returnChord (z*d) z = D := by
    simpa only [mul_one] using returnChord_left z d 1
  have a : A ≤ B+D := by
    have h := returnChord_triangle (z*d) z 1
    rw [left] at h
    change A ≤ D+B at h
    linarith only [h]
  have b : B ≤ A+D := by
    have h := returnChord_triangle z (z*d) 1
    rw [returnChord_symm z (z*d),left] at h
    change B ≤ D+A at h
    linarith only [h]
  have h : |A-B| ≤ D := abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
  change |A^2-B^2| ≤ D^2+2*D*B
  rw [show A^2-B^2 = (A-B)*(A+B) by ring,abs_mul,abs_of_nonneg (add_nonneg a₀ b₀)]
  have m := mul_le_mul h (show A+B ≤ D+2*B by linarith only [a]) (add_nonneg a₀ b₀) d₀
  exact m.trans_eq (by ring)

private theorem two_mul_le_scaled_squares {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    2*x*y ≤ η⁻¹*x^2+η*y^2 := by
  have h : (2*x*y)*η ≤ x^2+(η*y)^2 := by
    nlinarith only [sq_nonneg (x-η*y)]
  have q : (η⁻¹*x^2+η*y^2)*η = x^2+(η*y)^2 := by
    field_simp [hη.ne']
  exact (le_of_mul_le_mul_right (h.trans_eq q.symm) hη)

/-- The actual static exchange at one buffered address decomposes
into its centered radial action and a correction paid by the phase
of the two transported conditional centers. The physical coupling
multiplies the squared phase discrepancy only once. -/
theorem framed_pivot_action_phase_correction
    (hn : 3 ≤ n.val) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) (L R : SUtwo.El)
    (good : centeredPivotGood j room e w) :
    let c := centeredPivotFrame j room e w
    let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
    let d := returnChord (L⁻¹*c.2*R) c.1
    let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
    |historyPivotUpdateAction β j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹) -
      centeredPivotAction β j room e w| ≤
      k*(1+η⁻¹)*β*d^2+2*η*centeredPivotFast β j room e w := by
  intro c p d k
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room w
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory w)
  let r := centeredPivotStrength j room e w
  let z := historyPivotFrameRead j e (centeredPivotFrame j room e) w
  let D := L⁻¹*c.2*R*c.1⁻¹
  let D' := L*c.1*R⁻¹*c.2⁻¹
  let x := L⁻¹*z.2*L
  let y := L*z.1*L⁻¹
  have hx : L⁻¹*p.2*R = x*D*c.1 := by
    change L⁻¹*p.2*R = (L⁻¹*(p.2*c.2⁻¹)*L)*(L⁻¹*c.2*R*c.1⁻¹)*c.1
    group
  have hy : L*p.1*R⁻¹ = y*D'*c.2 := by
    change L*p.1*R⁻¹ = (L*(p.1*c.1⁻¹)*L⁻¹)*(L*c.1*R⁻¹*c.2⁻¹)*c.2
    group
  have d₁ : returnChord D 1 = d := by
    unfold D d
    simpa only [mul_inv_cancel] using returnChord_right c.1⁻¹ (L⁻¹*c.2*R) c.1
  have d₂ : returnChord D' 1 = d := by
    have e : D' = L*D⁻¹*L⁻¹ := by dsimp [D',D]; group
    rw [e,return_chord_conjugacy_at_one]
    have eq := returnChord_right D D⁻¹ 1
    rw [inv_mul_cancel,one_mul,returnChord_symm 1 D] at eq
    exact eq.symm.trans d₁
  have sx : returnChord x 1 = returnChord z.2 1 := by
    simpa only [inv_inv,x] using return_chord_conjugacy_at_one L⁻¹ z.2
  have sy : returnChord y 1 = returnChord z.1 1 := return_chord_conjugacy_at_one L z.1
  have first (q : SUtwo.El) :
      Orient.linkExcess l (Function.update X l (q*c.1)) =
        r.1*(returnChord q 1)^2/2 := staple_mode_excess (by omega : 2 ≤ n.val) X l q
  have second (q : SUtwo.El) :
      Orient.linkExcess l (Function.update Y l (q*c.2)) =
        r.2*(returnChord q 1)^2/2 := staple_mode_excess (by omega : 2 ≤ n.val) Y l q
  have bX : Orient.linkExcess l X = r.1*(returnChord z.1 1)^2/2 := by
    have t := first z.1
    have q : z.1*c.1 = p.1 := by change p.1*c.1⁻¹*c.1 = _; group
    have pos : X l = p.1 := first_history_middle_window_link (by omega : 2 ≤ n.val) j room e w
    rw [q,← pos,Function.update_eq_self] at t
    exact t
  have bY : Orient.linkExcess l Y = r.2*(returnChord z.2 1)^2/2 := by
    have t := second z.2
    have q : z.2*c.2 = p.2 := by change p.2*c.2⁻¹*c.2 = _; group
    have pos : Y l = p.2 :=
      first_history_middle_window_link (by omega : 2 ≤ n.val) j room e (swapPairedHistory w)
    rw [q,← pos,Function.update_eq_self] at t
    exact t
  let c₁ := returnChord z.1 1
  let c₂ := returnChord z.2 1
  let p₁ := (returnChord (x*D) 1)^2-c₂^2
  let p₂ := (returnChord (y*D') 1)^2-c₁^2
  have px : |p₁| ≤ d^2+2*d*c₂ := by
    have t := return_chord_mul_sq_change x D
    rwa [d₁,sx] at t
  have py : |p₂| ≤ d^2+2*d*c₁ := by
    have t := return_chord_mul_sq_change y D'
    rwa [d₂,sy] at t
  have a₁ : 0 ≤ r.1 := norm_nonneg _
  have a₂ : 0 ≤ r.2 := norm_nonneg _
  have r₁ : r.1 ≤ k := Orient.sq_norm_le X l
  have r₂ : r.2 ≤ k := Orient.sq_norm_le Y l
  have g : k ≤ 2*r.1 ∧ k ≤ 2*r.2 := good
  have by₁ : |p₁| ≤ (1+η⁻¹)*d^2+η*c₂^2 := by
    exact px.trans (by linarith only [two_mul_le_scaled_squares hη d c₂])
  have by₂ : |p₂| ≤ (1+η⁻¹)*d^2+η*c₁^2 := by
    exact py.trans (by linarith only [two_mul_le_scaled_squares hη d c₁])
  have total : |r.1*p₁+r.2*p₂| ≤
      2*k*((1+η⁻¹)*d^2)+2*η*(r.1*c₁^2+r.2*c₂^2) := by
    have zx := mul_le_mul_of_nonneg_left by₁ a₁
    have zy := mul_le_mul_of_nonneg_left by₂ a₂
    have t := abs_add_le (r.1*p₁) (r.2*p₂)
    rw [abs_mul,abs_of_nonneg a₁,abs_mul,abs_of_nonneg a₂] at t
    have C : 0 ≤ (1+η⁻¹)*d^2 := by positivity
    have w₁ := mul_le_mul_of_nonneg_right (r₁.trans g.2) (mul_nonneg hη.le (sq_nonneg c₂))
    have w₂ := mul_le_mul_of_nonneg_right (r₂.trans g.1) (mul_nonneg hη.le (sq_nonneg c₁))
    nlinarith only [t,zx,zy,mul_le_mul_of_nonneg_right r₁ C,
      mul_le_mul_of_nonneg_right r₂ C,w₁,w₂]
  have diff :
      historyPivotUpdateAction β j room e w (L⁻¹*p.2*R) (L*p.1*R⁻¹) -
        centeredPivotAction β j room e w = β*(r.1*p₁+r.2*p₂)/2 := by
    rw [hx,hy]
    change β*((energy (Function.update X l (x*D*c.1))-energy X)+
      (energy (Function.update Y l (y*D'*c.2))-energy Y)) -
      (β*((energy (Function.update X l (z.2*c.1))-energy X)+
      (energy (Function.update Y l (z.1*c.2))-energy Y))) = _
    simp only [middle_link_action_from_excess (by omega : 2 ≤ n.val),first,second,p₁,p₂,c₁,c₂]
    ring
  rw [diff,abs_div,abs_mul,abs_of_nonneg hβ,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change _ ≤ k*(1+η⁻¹)*β*d^2+2*η*(β*(Orient.linkExcess l X+Orient.linkExcess l Y))
  rw [bX,bY]
  have paid := mul_le_mul_of_nonneg_left total hβ
  nlinarith only [paid]


private theorem capped_exponential_loss_le_of_change (x y : ℝ) :
    1-Real.exp (-|x|) ≤ (1-Real.exp (-|y|))+|x-y| := by
  have s : |x| ≤ |y|+|x-y| := by
    have h := abs_add_le y (x-y)
    rwa [show y+(x-y) = x by ring] at h
  have h := Real.exp_le_exp.mpr (neg_le_neg s)
  rw [neg_add,Real.exp_add] at h
  have d : 1-Real.exp (-|x-y|) ≤ |x-y| := by
    linarith only [Real.add_one_le_exp (-|x-y|)]
  have b : 0 ≤ 1-Real.exp (-|x-y|) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have t := mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))) b
  nlinarith only [h,d,t]

/-- On the full original path law a closing phase pays its squared
native thermal bill, plus a freely chosen share of the fast
fluctuation. Weak staples and the radial strength mismatch retain
the reciprocal-coupling bound. -/
theorem framed_pivot_undivided_loss_le_phase
    (hn : 3 ≤ n.val) {β η : ℝ} (hβ : 1 ≤ β) (hη : 0 < η)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (L R : PairedHistory N a n → SUtwo.El)
    (W : PairedHistory N a n → ℝ) (wb : BM W)
    (w0 : ∀ w, 0 ≤ W w) (w1 : ∀ w, W w ≤ 1)
    (frozen : ∀ w u v, W (w.1,updateBothHistoryLinks w.2 j e u v) = W w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A (w : PairedHistory N a n) :=
      let p := pinnedHistoryLink w.1 w.2 (j.succ,e)
      historyPivotUpdateAction β j room e w ((L w)⁻¹*p.2*R w) (L w*p.1*(R w)⁻¹)
    let d (w : PairedHistory N a n) :=
      let c := centeredPivotFrame j room e w
      returnChord ((L w)⁻¹*c.2*R w) c.1
    let phase := {w : PairedHistory N a n | centeredPivotGood j room e w}.indicator (fun w => (d w)^2)
    Measurable A → BM d →
    (∫ w,W w*(1-Real.exp (-|A w|)) ∂μ) ≤
      (6*(1+η⁻¹)*β)*(∫ w,W w*phase w ∂μ)+
        (2*η*(2*max (2*Radial.K) 2))*(∫ w,W w ∂μ)+
        480*(2*max (2*Radial.K) 2+2)*wilsonVacuumLocalThermalConstant a/β := by
  classical
  intro μ A d phase Am db
  let β0 := zero_lt_one.trans_le hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0.le N
  let P := centeredPivotAction β j room e
  let B := centeredPivotFast β j room e
  let bad := centeredPivotBadIndicator j room e
  let C := 6*(1+η⁻¹)*β
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have dbB : BM (fun w => (d w)^2) := by simpa only [pow_two] using db.mul db
  obtain ⟨Q,hQ⟩ := dbB.2
  have phase_eq (w : PairedHistory N a n) :
      phase w = if centeredPivotGood j room e w then (d w)^2 else 0 := by
    classical
    exact Set.indicator_apply _ _ _
  have BQ : BM phase := by
    refine ⟨dbB.1.indicator (centered_pivot_good_set j room e),max Q 0,fun w => ?_⟩
    by_cases good : centeredPivotGood j room e w
    · rw [phase_eq,if_pos good]
      exact (hQ w).trans (le_max_left Q 0)
    · rw [phase_eq,if_neg good,abs_zero]
      exact le_max_right Q 0
  have lossB {f : PairedHistory N a n → ℝ} (hf : Measurable f) :
      BM (fun w => 1-Real.exp (-|f w|)) := by
    refine ⟨measurable_const.sub hf.abs.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))]
    exact sub_le_self _ (Real.exp_nonneg _)
  have pB := lossB (centered_pivot_action_measurable hn β0.le j room e)
  have bB := centered_pivot_fast_bm β j room e
  have weak := centered_pivot_bad_indicator_bm j room e
  have pt (w : PairedHistory N a n) :
      W w*(1-Real.exp (-|A w|)) ≤
        (C*(W w*phase w)+(2*η)*(W w*B w))+
          (W w*(1-Real.exp (-|P w|))+bad w) := by
    have b0 := centered_pivot_fast_nonneg β0.le j room e w
    by_cases h : centeredPivotGood j room e w
    · have eq : bad w = 0 := by simp [bad,centeredPivotBadIndicator,h]
      have t := framed_pivot_action_phase_correction hn β0.le hη j room e w (L w) (R w) h
      let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
      have k₆ : k ≤ 6 := by
        change ((Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card:ℝ) ≤ 6
        exact_mod_cast Orient.wilson_through_card_six ((plane a 1 e.1,e.2.val) : Edge (Site n))
      have cap := mul_le_mul_of_nonneg_right k₆
        (show 0 ≤ (1+η⁻¹)*β*(d w)^2 by positivity)
      change |A w-P w| ≤ k*(1+η⁻¹)*β*(d w)^2+2*η*B w at t
      have t' : |A w-P w| ≤ C*(d w)^2+2*η*B w := by dsimp [C]; linarith only [t,cap]
      have final := mul_le_mul_of_nonneg_left
        ((capped_exponential_loss_le_of_change (A w) (P w)).trans (add_le_add le_rfl t')) (w0 w)
      rw [eq,add_zero,phase_eq,if_pos h]
      exact final.trans_eq (by ring)
    · have eq : bad w = 1 := by simp [bad,centeredPivotBadIndicator,h]
      rw [eq,phase_eq,if_neg h]
      have t : W w*(1-Real.exp (-|A w|)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (Real.exp_nonneg _)) (w0 w)).trans
          ((mul_one _).trans_le (w1 w))
      have v := mul_nonneg (w0 w) (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (P w)))))
      have p := mul_nonneg (show 0 ≤ 2*η by positivity) (mul_nonneg (w0 w) b0)
      nlinarith only [t,v,p]
  have D := ((wb.mul BQ).int (μ := μ)).const_mul C
  have E := ((wb.mul bB).int (μ := μ)).const_mul (2*η)
  have F := (wb.mul pB).int (μ := μ)
  have G := weak.int (μ := μ)
  have h := integral_mono (μ := μ) (wb.mul (lossB Am)).int ((D.add E).add (F.add G)) pt
  change _ ≤ ∫ w,(C*(W w*phase w)+(2*η)*(W w*B w))+
    (W w*(1-Real.exp (-|P w|))+bad w) ∂μ at h
  rw [integral_add (f := fun w => C*(W w*phase w)+(2*η)*(W w*B w))
    (g := fun w => W w*(1-Real.exp (-|P w|))+bad w) (D.add E) (F.add G),
    integral_add (f := fun w => C*(W w*phase w)) (g := fun w => (2*η)*(W w*B w)) D E,
    integral_add F G,integral_const_mul,integral_const_mul] at h
  have fast := centered_pivot_fast_retained_mean hn β0 j room e W wb w0 frozen
  have radial := centered_pivot_undivided_loss_le_inverse_beta hn hβ j room e W wb w0 w1 frozen
  have badmass := centered_pivot_bad_mass hn hβ j room e
  refine h.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left fast (by positivity)))
    (add_le_add radial badmass)).trans_eq ?_)
  dsimp only [C]
  ring

end
end Foundations.Substitutions.WilsonTick

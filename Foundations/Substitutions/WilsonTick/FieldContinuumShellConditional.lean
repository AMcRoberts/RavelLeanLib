import Mathlib.Combinatorics.SimpleGraph.Metric
import Foundations.Substitutions.WilsonTick.FieldContinuumVacuumPathMoments
import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation
import Foundations.Substitutions.WilsonTick.FieldContinuumOrbitDistance

/-! Conditioning the actual paired path on all links inside a Wilson shell. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators Quaternion
noncomputable section

private def zipHistoryLeaves (I X : Type*) [MeasurableSpace X] :
    ((I → X) × (I → X)) ≃ᵐ (I → X × X) where
  toFun p := fun i => (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv := fun _ => rfl
  right_inv := fun f => funext fun i => Prod.eta (f i)
  measurable_toFun := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)

private theorem zip_history_leaves_preserving {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (zipHistoryLeaves I X)
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ))
      (Measure.pi fun _ : I => μ.prod μ) := by
  classical
  let E := zipHistoryLeaves I X
  let μ₀ := Measure.pi fun _ : I => μ
  refine ⟨E.measurable, ?_⟩
  symm
  let C : Set (Set (X × X)) := Set.image2 (· ×ˢ ·)
    {s : Set X | MeasurableSet s} {s : Set X | MeasurableSet s}
  have g : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (X × X)) := generateFrom_prod
  have sys : IsPiSystem C := isPiSystem_prod
  have fin : (μ.prod μ).FiniteSpanningSetsIn C :=
    μ.toFiniteSpanningSetsIn.prod μ.toFiniteSpanningSetsIn
  refine Measure.pi_eq_generateFrom (μ := fun _ : I => μ.prod μ) (C := fun _ => C)
    (fun _ => g) (fun _ => sys) (fun _ => fin) ?_
  intro s hs
  choose A hA B hB e using hs
  have pre : E ⁻¹' Set.pi Set.univ s = (Set.pi Set.univ A) ×ˢ (Set.pi Set.univ B) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      have hh (i) : (x.1 i,x.2 i) ∈ A i ×ˢ B i := by
        have hi : (x.1 i,x.2 i) ∈ s i := h i
        rwa [← e i] at hi
      exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
    · rintro ⟨a,b⟩ i
      rw [← e i]
      exact ⟨a i,b i⟩
  have sm (i) : MeasurableSet (s i) := e i ▸ (hA i).prod (hB i)
  rw [Measure.map_apply E.measurable (MeasurableSet.univ_pi sm),pre,
    Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← e i,Measure.prod_prod]

private theorem flatten_history_preserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : I × J => μ) := by
  let E := (MeasurableEquiv.curry I J X).symm
  refine ⟨E.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have pre : E ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun i : I =>
      Set.pi Set.univ (fun j : J => s (i,j))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    exact ⟨fun h i j => h (i,j),fun h ij => h ij.1 ij.2⟩
  rw [Measure.map_apply E.measurable (MeasurableSet.univ_pi hs),pre,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

variable {a : Axis} {n : Side} {N : ℕ}

abbrev WilsonFreeHistoryLink (N : ℕ) (a : Axis) (n : Side) := Fin N × Tile a n
abbrev WilsonPairedLink := SUtwo.El × SUtwo.El

private def flatPairedHistory :
    (Fin N → WilsonSlicePair a n) ≃ᵐ (WilsonFreeHistoryLink N a n → WilsonPairedLink) where
  toFun q := fun v => ((q v.1).1 v.2,(q v.1).2 v.2)
  invFun f := fun j => ((fun e => (f (j,e)).1),fun e => (f (j,e)).2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := measurable_pi_lambda _ fun v =>
    ((measurable_pi_apply v.2).comp (measurable_pi_apply v.1).fst).prodMk
      ((measurable_pi_apply v.2).comp (measurable_pi_apply v.1).snd)
  measurable_invFun := measurable_pi_lambda _ fun j =>
    (measurable_pi_lambda _ fun e => (measurable_pi_apply (j,e)).fst).prodMk
      (measurable_pi_lambda _ fun e => (measurable_pi_apply (j,e)).snd)

private theorem flat_paired_history_preserving :
    let ν := trans n SUtwo a
    MeasurePreserving (flatPairedHistory (N := N) (a := a) (n := n))
      (Measure.pi fun _ : Fin N => ν.prod ν)
      (Measure.pi fun _ : WilsonFreeHistoryLink N a n => SUtwo.probHaar.prod SUtwo.probHaar) := by
  intro ν
  have step : MeasurePreserving (fun q : Fin N → WilsonSlicePair a n =>
      fun j => zipHistoryLeaves (Tile a n) SUtwo.El (q j))
      (Measure.pi fun _ : Fin N => ν.prod ν)
      (Measure.pi fun _ : Fin N =>
        Measure.pi fun _ : Tile a n => SUtwo.probHaar.prod SUtwo.probHaar) :=
    measurePreserving_pi _ _ (fun _ : Fin N => zip_history_leaves_preserving (I := Tile a n) SUtwo.probHaar)
  exact (flatten_history_preserving (I := Fin N) (J := Tile a n)
    (SUtwo.probHaar.prod SUtwo.probHaar)).comp step

abbrev wilsonShellInterior (R : Finset (PinnedLink N a n)) (v : WilsonFreeHistoryLink N a n) : Prop :=
  (v.1.succ,v.2) ∈ R

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

def wilsonShellCoordinates (R : Finset (PinnedLink N a n)) :=
  (flatPairedHistory (N := N) (a := a) (n := n)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : WilsonFreeHistoryLink N a n => WilsonPairedLink) (wilsonShellInterior R))

private theorem shell_split_preserving (R : Finset (PinnedLink N a n)) :
    let ν := trans n SUtwo a
    let θ := SUtwo.probHaar.prod SUtwo.probHaar
    MeasurePreserving (wilsonShellCoordinates R) (Measure.pi fun _ : Fin N => ν.prod ν)
      ((Measure.pi fun _ : {v // wilsonShellInterior R v} => θ).prod
        (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)) := by
  intro ν θ
  exact (measurePreserving_piEquivPiSubtypeProd (fun _ : WilsonFreeHistoryLink N a n => θ) (wilsonShellInterior R)).comp
    flat_paired_history_preserving

private theorem shell_join_agrees_inside (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (p p' : WilsonSlicePair a n)
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (y z : {v // ¬ wilsonShellInterior R v} → WilsonPairedLink) :
    ∀ v ∈ R, pinnedHistoryLink p ((wilsonShellCoordinates R).symm (x,y)) v =
      pinnedHistoryLink p' ((wilsonShellCoordinates R).symm (x,z)) v := by
  rintro ⟨t,e⟩ hv
  induction t using Fin.cases with
  | zero => exact False.elim (noParent e hv)
  | succ j =>
    have m : wilsonShellInterior R (j,e) := hv
    change ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)).symm (x,y)) (j,e) =
      ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)).symm (x,z)) (j,e)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos m]

def joinStationaryShell (R : Finset (PinnedLink N a n)) :
    (({v // wilsonShellInterior R v} → WilsonPairedLink) ×
      (WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink))) ≃ᵐ
      (WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl _).prodCongr (wilsonShellCoordinates R).symm)))

theorem join_stationary_shell_preserving (R : Finset (PinnedLink N a n))
    (parent : Measure (WilsonSlicePair a n)) [IsProbabilityMeasure parent] :
    let ν := trans n SUtwo a
    let θ := SUtwo.probHaar.prod SUtwo.probHaar
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} => θ)
    let exterior := parent.prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
    MeasurePreserving (joinStationaryShell R) (interior.prod exterior)
      (parent.prod (Measure.pi fun _ : Fin N => ν.prod ν)) := by
  intro ν θ interior exterior
  let free := Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  exact ((MeasurePreserving.id parent).prod (shell_split_preserving R).symm).comp
    ((measurePreserving_prodAssoc parent interior free).comp
      ((Measure.measurePreserving_swap (μ := interior) (ν := parent)).prod (MeasurePreserving.id free) |>.comp
        (measurePreserving_prodAssoc interior parent free).symm))

/-- The original paired path integral with the interior held fixed.
The initial pair remains in the exterior integral with its vacuum weight. -/
private theorem shell_history_integral (R : Finset (PinnedLink N a n))
    (parent : Measure (WilsonSlicePair a n)) [IsProbabilityMeasure parent]
    (F : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) → ℝ) (fb : BM F) :
    let ν := trans n SUtwo a
    let θ := SUtwo.probHaar.prod SUtwo.probHaar
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} => θ)
    let exterior := parent.prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
    (∫ q, F q ∂parent.prod (Measure.pi fun _ : Fin N => ν.prod ν)) =
      ∫ x, ∫ y, F (joinStationaryShell R (x,y)) ∂exterior ∂interior := by
  intro ν θ interior exterior
  have h := join_stationary_shell_preserving R parent
  have b := Replica.bm_comp fb (joinStationaryShell R).measurable
  rw [← h.integral_comp' (g := F)]
  exact integral_prod _ b.int

/-- The unnormalized exterior weight of the paired Wilson law above a
prescribed interior. The exterior reference law includes the parent pair. -/
def wilsonShellExteriorDensity (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (y : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)) : ℝ :=
  let w := joinStationaryShell R (x,y)
  wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2

/-- Swap the two replicas at every free exterior link and at the parent.
This fixes the named interior exactly. -/
def swapShellExterior (R : Finset (PinnedLink N a n))
    (y : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)) :
    WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink) :=
  (y.1.swap,fun v => (y.2 v).swap)

private theorem swap_shell_exterior_preserving (R : Finset (PinnedLink N a n))
    (ρ : Measure (Leaf SUtwo a n)) [IsProbabilityMeasure ρ] :
    let μ := (ρ.prod ρ).prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
    MeasurePreserving (swapShellExterior R) μ μ :=
  (Measure.measurePreserving_swap (μ := ρ) (ν := ρ)).prod
    (measurePreserving_pi _ _ fun _ =>
      Measure.measurePreserving_swap (μ := SUtwo.probHaar) (ν := SUtwo.probHaar))

private theorem swap_shell_exterior_involutive (R : Finset (PinnedLink N a n)) :
    Function.Involutive (swapShellExterior R) := by
  intro y
  rfl

private theorem shell_swap_free_history (R : Finset (PinnedLink N a n))
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (y : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)) :
    let w := joinStationaryShell R (x,y)
    (joinStationaryShell R (x,swapShellExterior R y)).2 =
      fun j => (exchangePinnedHistory R w.2 j).swap := by
  intro w
  funext j
  have read (z : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink))
      (e : Tile a n) :
      (((joinStationaryShell R (x,z)).2 j).1 e,((joinStationaryShell R (x,z)).2 j).2 e) =
        ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)).symm (x,z.2)) (j,e) := rfl
  have eq (e : Tile a n) :
      (((joinStationaryShell R (x,swapShellExterior R y)).2 j).1 e,
        ((joinStationaryShell R (x,swapShellExterior R y)).2 j).2 e) =
        (((exchangePinnedHistory R w.2 j).swap).1 e,((exchangePinnedHistory R w.2 j).swap).2 e) := by
    rw [read]
    by_cases h : (j.succ,e) ∈ R
    · have m : wilsonShellInterior R (j,e) := h
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos m]
      have rr := read y e
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos m] at rr
      rw [← rr]
      simp [w,exchangePinnedHistory,Replica.exch,Prod.swap,h]
    · have m : ¬ wilsonShellInterior R (j,e) := h
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg m,swapShellExterior]
      have rr := read y e
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg m] at rr
      rw [← rr]
      simp [w,exchangePinnedHistory,Replica.exch,Prod.swap,h]
  exact Prod.ext (funext fun e => congrArg Prod.fst (eq e))
    (funext fun e => congrArg Prod.snd (eq e))

/-- In the exterior fibre, swapping ownership changes exactly the
signed straddling action. The fixed interior and the reference measure
are the same for the two orientations. -/
theorem wilson_shell_exterior_swap_likelihood {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (y : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)) :
    let w := joinStationaryShell R (x,y)
    wilsonShellExteriorDensity β R x (swapShellExterior R y) =
      Real.exp (-pinnedContourLogAction β w.1 w.2 R) * wilsonShellExteriorDensity β R x y := by
  classical
  intro w
  have safe : Disjoint R (pinnedDisagreement N w.1) := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨t,e⟩ := v
    have zero := (Finset.mem_filter.mp hd).2.1
    exact noParent e (zero ▸ hv)
  have h := pinned_contour_log_density hβ w.1 w.2 R safe
  change wilsonHistoryDensity (wilsonDirectPairRow β)
    (joinStationaryShell R (x,swapShellExterior R y)).1
    (joinStationaryShell R (x,swapShellExterior R y)).2 = _
  rw [shell_swap_free_history]
  change wilsonHistoryDensity (wilsonDirectPairRow β) w.1.swap
    (fun j => (exchangePinnedHistory R w.2 j).swap) = _
  have swapD (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
      wilsonHistoryDensity (wilsonDirectPairRow β) p.swap (fun j => (q j).swap) =
        wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
    have node (j : Fin (N+1)) :
        Fin.cons (α := fun _ => WilsonSlicePair a n) p.swap (fun j => (q j).swap) j =
          (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j).swap := by
      induction j using Fin.cases <;> rfl
    unfold wilsonHistoryDensity
    simp_rw [node]
    apply Finset.prod_congr rfl
    intro _ _
    exact mul_comm _ _
  rw [swapD]
  exact h

abbrev ShellInteriorField (R : Finset (PinnedLink N a n)) :=
  {v // wilsonShellInterior R v} → WilsonPairedLink

private abbrev ShellExteriorField (R : Finset (PinnedLink N a n)) :=
  WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)

abbrev PairedHistory (N : ℕ) (a : Axis) (n : Side) :=
  WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)

private def repaintPairedLink (u : Thread SUtwo a n) (e : Tile a n) (x : WilsonPairedLink) :
    WilsonPairedLink :=
  (x.1, u e.1 * x.2 * (u (forward a e.1 e.2))⁻¹)

private def repaintShellInterior (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (x : ShellInteriorField R) : ShellInteriorField R :=
  fun v => repaintPairedLink u v.1.2 (x v)

private def repaintShellExterior (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (y : ShellExteriorField R) : ShellExteriorField R :=
  (pinnedStripRepaintPair u y.1,fun v => repaintPairedLink u v.1.2 (y.2 v))

/-- Apply one spatial frame to the second replica at every slice. -/
def repaintPairedHistory (u : Thread SUtwo a n) (w : PairedHistory N a n) :
    PairedHistory N a n :=
  (pinnedStripRepaintPair u w.1,pinnedStripRepaint u w.2)

private theorem join_stationary_shell_repaint (R : Finset (PinnedLink N a n))
    (u : Thread SUtwo a n) (x : ShellInteriorField R) (y : ShellExteriorField R) :
    joinStationaryShell R (repaintShellInterior R u x,repaintShellExterior R u y) =
      repaintPairedHistory u (joinStationaryShell R (x,y)) := by
  let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)
  have e (j : Fin N) (l : Tile a n) :
      E.symm (repaintShellInterior R u x,(repaintShellExterior R u y).2) (j,l) =
        repaintPairedLink u l (E.symm (x,y.2) (j,l)) := by
    by_cases h : wilsonShellInterior R (j,l)
    · simp [E,Equiv.piEquivPiSubtypeProd_symm_apply,h,repaintShellInterior]
    · simp [E,Equiv.piEquivPiSubtypeProd_symm_apply,h,repaintShellExterior]
  refine Prod.ext ?_ ?_
  · rfl
  · funext j
    refine Prod.ext ?_ ?_
    · funext l
      change (E.symm (repaintShellInterior R u x,(repaintShellExterior R u y).2) (j,l)).1 =
        (repaintPairedLink u l (E.symm (x,y.2) (j,l))).1
      exact congrArg Prod.fst (e j l)
    · funext l
      change (E.symm (repaintShellInterior R u x,(repaintShellExterior R u y).2) (j,l)).2 =
        (repaintPairedLink u l (E.symm (x,y.2) (j,l))).2
      exact congrArg Prod.snd (e j l)

private theorem repaint_shell_interior_inv (R : Finset (PinnedLink N a n))
    (u : Thread SUtwo a n) (x : ShellInteriorField R) :
    repaintShellInterior R u (repaintShellInterior R u⁻¹ x) = x := by
  funext v
  dsimp [repaintShellInterior,repaintPairedLink]
  refine Prod.ext ?_ ?_
  · rfl
  · dsimp
    group

private theorem repaint_shell_exterior_inv (R : Finset (PinnedLink N a n))
    (u : Thread SUtwo a n) (y : ShellExteriorField R) :
    repaintShellExterior R u (repaintShellExterior R u⁻¹ y) = y := by
  refine Prod.ext ?_ (funext fun v => ?_)
  · simp [repaintShellExterior,pinnedStripRepaintPair,repaint_split]
  · dsimp [repaintShellExterior,repaintPairedLink]
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp
      group

/-- Rotate the second replica into the chosen frame, exchange the
exterior, then restore the original frame. The interior is held fixed. -/
def exchangeFramedShellExterior (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (y : ShellExteriorField R) : ShellExteriorField R :=
  repaintShellExterior R u (swapShellExterior R (repaintShellExterior R u⁻¹ y))

theorem exchange_framed_shell_exterior_involutive (R : Finset (PinnedLink N a n))
    (u : Thread SUtwo a n) : Function.Involutive (exchangeFramedShellExterior R u) := by
  intro y
  unfold exchangeFramedShellExterior
  have inv (z : ShellExteriorField R) := repaint_shell_exterior_inv R u⁻¹ z
  simp only [inv_inv] at inv
  rw [inv,swap_shell_exterior_involutive R,repaint_shell_exterior_inv]

/-- The frame changes the straddling action and leaves the exact
likelihood formula intact. -/
theorem wilson_framed_shell_exterior_likelihood {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (u : Thread SUtwo a n) (x : ShellInteriorField R) (y : ShellExteriorField R) :
    let w := repaintPairedHistory u⁻¹ (joinStationaryShell R (x,y))
    wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R u y) =
      Real.exp (-pinnedContourLogAction β w.1 w.2 R) * wilsonShellExteriorDensity β R x y := by
  intro w
  let x' := repaintShellInterior R u⁻¹ x
  let y' := repaintShellExterior R u⁻¹ y
  have a (z : ShellExteriorField R) :
      wilsonShellExteriorDensity β R (repaintShellInterior R u x') (repaintShellExterior R u z) =
        wilsonShellExteriorDensity β R x' z := by
    unfold wilsonShellExteriorDensity
    rw [join_stationary_shell_repaint]
    exact pinned_strip_repaint_density hβ u _ _
  have h := wilson_shell_exterior_swap_likelihood hβ R noParent x' y'
  change wilsonShellExteriorDensity β R x' (swapShellExterior R y') = _ at h
  have start : wilsonShellExteriorDensity β R x' y' = wilsonShellExteriorDensity β R x y := by
    rw [← a y']
    simp only [x', y', repaint_shell_interior_inv, repaint_shell_exterior_inv]
  unfold exchangeFramedShellExterior
  rw [← repaint_shell_interior_inv R u x, ← show x' = repaintShellInterior R u⁻¹ x from rfl]
  -- Use the same frame on both instances of the held data.
  calc
    wilsonShellExteriorDensity β R (repaintShellInterior R u x')
      (repaintShellExterior R u (swapShellExterior R y')) =
        wilsonShellExteriorDensity β R x' (swapShellExterior R y') := a _
    _ = Real.exp (-pinnedContourLogAction β w.1 w.2 R) * wilsonShellExteriorDensity β R x' y' := by
      simpa only [x', y', join_stationary_shell_repaint, w] using h
    _ = _ := by rw [start, repaint_shell_interior_inv]

private theorem repaint_vacuum_preserving {β : ℝ} (hβ : 0 ≤ β) (u : Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    MeasurePreserving (fun X : Leaf SUtwo a n => repaint a X u) ρ ρ := by
  intro ν ρ
  let T := fun X : Leaf SUtwo a n => repaint a X u
  let h := top ν (heatR (G := SUtwo) (n := n) a β)
  let p := fun X => ENNReal.ofReal (h X ^ 2 / ∫ z, h z ^ 2 ∂ν)
  have P : MeasurePreserving T ν ν :=
    measurePreserving_pi _ _ fun e : Tile a n => Orient.conj_mp (u e.1) (u (forward a e.1 e.2))
  have pm : Measurable p := ((heat_top_continuous hβ).measurable.pow_const 2 |>.div_const _).ennreal_ofReal
  have inv (X) : p (T X) = p X := by
    unfold p h T
    rw [top_repaint hβ]
  refine ⟨P.measurable, ?_⟩
  ext s hs
  change (Measure.map T (ν.withDensity p)) s = (ν.withDensity p) s
  rw [Measure.map_apply P.measurable hs, withDensity_apply _ (P.measurable hs),withDensity_apply _ hs]
  simpa only [inv] using P.setLIntegral_comp_preimage hs pm

/-- A fixed spatial repaint of one replica is a symmetry of the
original stationary path, including the vacuum parent. -/
theorem repaint_stationary_pair_path_preserving {β : ℝ} (hβ : 0 ≤ β)
    (u : Thread SUtwo a n) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    MeasurePreserving (repaintPairedHistory u) μ μ := by
  intro μ
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let T := repaintPairedHistory (N := N) u
  let d (z : PairedHistory N a n) :=
    ENNReal.ofReal (wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2)
  have mp : MeasurePreserving T base base :=
    ((MeasurePreserving.id ρ).prod (repaint_vacuum_preserving hβ u)).prod
      (pinned_strip_repaint_preserving u)
  have meas : Measurable d :=
    (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1.ennreal_ofReal
  have same (z : PairedHistory N a n) : d (T z) = d z :=
    congrArg ENNReal.ofReal (pinned_strip_repaint_density hβ u z.1 z.2)
  refine ⟨mp.measurable,?_⟩
  change (base.withDensity d).map T = base.withDensity d
  simpa only [same] using (map_density_composition mp d meas)

set_option maxHeartbeats 1000000 in
private theorem repaint_shell_exterior_preserving {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := (ρ.prod ρ).prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
    MeasurePreserving (repaintShellExterior R u) μ μ := by
  intro ν ρ μ
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  exact ((MeasurePreserving.id ρ).prod (repaint_vacuum_preserving hβ u)).prod
    (measurePreserving_pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar)
      (fun _ => SUtwo.probHaar.prod SUtwo.probHaar) fun v =>
      (MeasurePreserving.id SUtwo.probHaar).prod
        (Orient.conj_mp (u v.1.2.1) (u (forward a v.1.2.1 v.1.2.2))))

private theorem framed_shell_exterior_preserving {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := (ρ.prod ρ).prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
    MeasurePreserving (exchangeFramedShellExterior R u) μ μ := by
  intro ν ρ μ
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  exact (repaint_shell_exterior_preserving hβ R u).comp
    ((swap_shell_exterior_preserving R ρ).comp (repaint_shell_exterior_preserving hβ R u⁻¹))

private theorem repaint_shell_exterior_continuous (R : Finset (PinnedLink N a n)) :
    Continuous (fun z : Thread SUtwo a n × ShellExteriorField R =>
      repaintShellExterior R z.1 z.2) := by
  refine (pinned_strip_repaint_pair_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk ?_
  apply continuous_pi
  intro v
  have hv : Continuous (fun z : Thread SUtwo a n × ShellExteriorField R => z.2.2 v) :=
    (continuous_apply v).comp continuous_snd.snd
  have h₁ := (continuous_apply v.1.2.1).comp
    (continuous_fst : Continuous (Prod.fst : Thread SUtwo a n × ShellExteriorField R → _))
  have h₂ := (continuous_apply (forward a v.1.2.1 v.1.2.2)).comp
    (continuous_fst : Continuous (Prod.fst : Thread SUtwo a n × ShellExteriorField R → _))
  exact hv.fst.prodMk ((h₁.mul hv.snd).mul h₂.inv)

private theorem framed_shell_exterior_continuous (R : Finset (PinnedLink N a n)) :
    Continuous (fun z : Thread SUtwo a n × ShellExteriorField R =>
      exchangeFramedShellExterior R z.1 z.2) := by
  have swap : Continuous (swapShellExterior R) :=
    continuous_fst.snd.prodMk continuous_fst.fst |>.prodMk
      (continuous_pi fun v => let h := (continuous_apply v).comp continuous_snd
        h.snd.prodMk h.fst)
  exact (repaint_shell_exterior_continuous R).comp (continuous_fst.prodMk (swap.comp
    ((repaint_shell_exterior_continuous R).comp (continuous_fst.inv.prodMk continuous_snd))))

/-- A frame may be chosen independently on each held interior. Each
such choice acts by a measure-preserving involution on the actual
exterior reference law, including the vacuum draw of the parent. -/
def exchangeSelectedShell (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (w : PairedHistory N a n) :
    PairedHistory N a n :=
  let (x,y) := (joinStationaryShell R).symm w
  joinStationaryShell R (x,exchangeFramedShellExterior R (U x) y)

set_option maxHeartbeats 1200000 in
theorem exchange_selected_shell_preserving {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (exchangeSelectedShell R U) base base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} => θ)
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  let G := fun z : Thread SUtwo a n × ShellExteriorField R =>
    exchangeFramedShellExterior R z.1 z.2
  let F := fun z : ShellInteriorField R × ShellExteriorField R => (U z.1,z.2)
  have Gm : Measurable G := (framed_shell_exterior_continuous R).measurable
  have Fm : Measurable F := (Um.comp measurable_fst).prodMk measurable_snd
  have fm : Measurable (G ∘ F) := Gm.comp Fm
  have skew := (MeasurePreserving.id interior).skew_product
    (g := fun x => exchangeFramedShellExterior R (U x)) (μc := exterior) (μd := exterior)
    fm (Eventually.of_forall fun x => (framed_shell_exterior_preserving hβ R (U x)).map_eq)
  have join := join_stationary_shell_preserving R (ρ.prod ρ)
  exact join.comp (skew.comp join.symm)

theorem exchange_selected_shell_involutive (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) : Function.Involutive (exchangeSelectedShell R U) := by
  intro w
  rcases (joinStationaryShell R).surjective w with ⟨⟨x,y⟩,rfl⟩
  simp only [exchangeSelectedShell,(joinStationaryShell R).symm_apply_apply]
  rw [exchange_framed_shell_exterior_involutive R (U x) y]

/-- All held links agree before and after an exterior frame exchange. -/
theorem exchange_selected_shell_fixes_interior (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (w : PairedHistory N a n) :
    ∀ v ∈ R, pinnedHistoryLink (exchangeSelectedShell R U w).1 (exchangeSelectedShell R U w).2 v =
      pinnedHistoryLink w.1 w.2 v := by
  rcases (joinStationaryShell R).surjective w with ⟨⟨x,y⟩,rfl⟩
  simp only [exchangeSelectedShell,(joinStationaryShell R).symm_apply_apply]
  exact shell_join_agrees_inside R noParent _ _ x _ _

/-- The signed action is evaluated in the frame selected from
the held interior of this shell. -/
def selectedShellLogAction (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (w : PairedHistory N a n) : ℝ :=
  let u := U ((joinStationaryShell R).symm w).1
  let w' := repaintPairedHistory u⁻¹ w
  pinnedContourLogAction β w'.1 w'.2 R

theorem selected_shell_log_density {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (w : PairedHistory N a n) :
    let d := fun z : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    d (exchangeSelectedShell R U w) = Real.exp (-selectedShellLogAction β R U w)*d w := by
  intro d
  rcases (joinStationaryShell R).surjective w with ⟨⟨x,y⟩,rfl⟩
  simpa only [d,wilsonShellExteriorDensity,exchangeSelectedShell, selectedShellLogAction,
    (joinStationaryShell R).symm_apply_apply] using
      wilson_framed_shell_exterior_likelihood hβ R noParent (U x) x y

theorem selected_shell_log_action_odd {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R) (w : PairedHistory N a n) :
    selectedShellLogAction β R U (exchangeSelectedShell R U w) =
      -selectedShellLogAction β R U w := by
  let d := fun z : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let A := selectedShellLogAction β R U
  let T := exchangeSelectedShell R U
  have h : d (T (T w)) = Real.exp (-A (T w))*d (T w) :=
    selected_shell_log_density hβ R U noParent (T w)
  rw [show T (T w) = w from exchange_selected_shell_involutive R U w,
    show d (T w) = Real.exp (-A w)*d w from selected_shell_log_density hβ R U noParent w,
    ← mul_assoc, ← Real.exp_add, ← one_mul (d w)] at h
  have dp : d w ≠ 0 := (pinned_direct_history_density_pos hβ w.1 w.2).ne'
  have e : Real.exp (-A (T w) + -A w) = 1 := by
    apply mul_right_cancel₀ dp
    simpa only [one_mul] using h.symm
  rw [← Real.exp_zero] at e
  have z := Real.exp_injective e
  change A (T w) = -A w
  linarith only [z]

private theorem repaint_paired_history_link (u : Thread SUtwo a n)
    (w : PairedHistory N a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (repaintPairedHistory u w).1 (repaintPairedHistory u w).2 v =
      repaintPairedLink u v.2 (pinnedHistoryLink w.1 w.2 v) := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases <;> rfl

private theorem swap_join_exterior_reads (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (y : ShellExteriorField R) (v : PinnedLink N a n) (outside : v ∉ R) :
    let p := joinStationaryShell R (x,y)
    let q := joinStationaryShell R (x,swapShellExterior R y)
    pinnedHistoryLink q.1 q.2 v = (pinnedHistoryLink p.1 p.2 v).swap := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => rfl
  | succ j =>
    let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)
    have off : ¬ wilsonShellInterior R (j,e) := outside
    change E.symm (x,(swapShellExterior R y).2) (j,e) = (E.symm (x,y.2) (j,e)).swap
    simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg off,swapShellExterior]

/-- At a recorded address the fine shell either holds the link or
exchanges it in the chosen endpoint frames. -/
theorem exchange_selected_shell_link_read (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (w : PairedHistory N a n) (v : PinnedLink N a n) :
    let z := exchangeSelectedShell R U w
    let u := U ((joinStationaryShell R).symm w).1
    let p := pinnedHistoryLink w.1 w.2 v
    pinnedHistoryLink z.1 z.2 v =
      if v ∈ R then p else
        ((u v.2.1)⁻¹*p.2*u (forward a v.2.1 v.2.2),
          u v.2.1*p.1*(u (forward a v.2.1 v.2.2))⁻¹) := by
  classical
  intro z u p
  by_cases h : v ∈ R
  · rw [if_pos h]
    exact exchange_selected_shell_fixes_interior R U noParent w v h
  · rw [if_neg h]
    let x := ((joinStationaryShell R).symm w).1
    let y := ((joinStationaryShell R).symm w).2
    have join : joinStationaryShell R (x,y) = w := (joinStationaryShell R).apply_symm_apply w
    have edited : z =
        repaintPairedHistory u (joinStationaryShell R
          (repaintShellInterior R u⁻¹ x,swapShellExterior R (repaintShellExterior R u⁻¹ y))) := by
      rw [← join_stationary_shell_repaint,repaint_shell_interior_inv]
      rfl
    rw [edited,repaint_paired_history_link,swap_join_exterior_reads R _ _ v h,
      join_stationary_shell_repaint,join,repaint_paired_history_link]
    simp only [repaintPairedLink,Prod.fst_swap,Prod.snd_swap,Pi.inv_apply,inv_inv]
    rfl

/-- The original plaquette prices in the cut bound are unchanged by
the frame chosen from the held history, even when it varies with that
history. -/
theorem pinned_pair_plaquette_price_repaint (u : Thread SUtwo a n)
    (w : PairedHistory N a n) (k : PinnedInteraction N a n) :
    pinnedPairPlaquettePrice (repaintPairedHistory u w).1 (repaintPairedHistory u w).2 k =
      pinnedPairPlaquettePrice w.1 w.2 k := by
  have spatial (s : Fin (N+1)) (f : SmallFace a n) :
      let X := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s
      let Y := Fin.cons (α := fun _ => WilsonSlicePair a n)
        (repaintPairedHistory u w).1 (repaintPairedHistory u w).2 s
      SUtwo.price (smallLoop a Y.1 f) + SUtwo.price (smallLoop a Y.2 f) =
        SUtwo.price (smallLoop a X.1 f) + SUtwo.price (smallLoop a X.2 f) := by
    have loop (v : Thread SUtwo a n) (Z : Leaf SUtwo a n) :
        SUtwo.price (smallLoop a (repaint a Z v) f) = SUtwo.price (smallLoop a Z f) := by
      rcases f with ⟨x,⟨⟨b,c⟩,hbc⟩⟩
      have comm : forward a (forward a x b) c = forward a (forward a x c) b := by
        unfold forward
        abel
      rw [show smallLoop a (repaint a Z v) (x,⟨(b,c),hbc⟩) =
          v x * smallLoop a Z (x,⟨(b,c),hbc⟩) * (v x)⁻¹ by
        simp [smallLoop,repaint,comm,mul_assoc], SUtwo.price_conj]
    induction s using Fin.cases <;> exact congrArg₂ (· + ·) rfl (loop u _)
  rcases k with _ | ⟨j,e|f|f⟩
  · rfl
  · simp only [pinnedPairPlaquettePrice,repaint_paired_history_link]
    let x := pinnedHistoryLink w.1 w.2 (j.castSucc,e)
    let y := pinnedHistoryLink w.1 w.2 (j.succ,e)
    have temp : (u e.1*x.2*(u (forward a e.1 e.2))⁻¹)*
        (u e.1*y.2*(u (forward a e.1 e.2))⁻¹)⁻¹ = u e.1*(x.2*y.2⁻¹)*(u e.1)⁻¹ := by group
    change SUtwo.price (x.1*y.1⁻¹) +
      SUtwo.price ((u e.1*x.2*(u (forward a e.1 e.2))⁻¹)*
        (u e.1*y.2*(u (forward a e.1 e.2))⁻¹)⁻¹) =
      SUtwo.price (x.1*y.1⁻¹) + SUtwo.price (x.2*y.2⁻¹)
    rw [temp,SUtwo.price_conj]
  · exact spatial j.castSucc f
  · exact spatial j.succ f

private theorem selected_shell_frame_congr (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (w z : PairedHistory N a n)
    (agree : ∀ v ∈ R, pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v) :
    U ((joinStationaryShell R).symm w).1 = U ((joinStationaryShell R).symm z).1 := by
  apply congrArg U
  funext v
  exact agree (v.1.1.succ,v.1.2) v.2

theorem selected_shell_log_action_congr (β : ℝ)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (w z : PairedHistory N a n)
    (held : ∀ v ∈ R, pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v)
    (agree : ∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k,
      pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink z.1 z.2 v) :
    selectedShellLogAction β R U w = selectedShellLogAction β R U z := by
  unfold selectedShellLogAction
  rw [selected_shell_frame_congr R U w z held]
  let u := (U ((joinStationaryShell R).symm z).1)⁻¹
  let w' := repaintPairedHistory u w
  let z' := repaintPairedHistory u z
  change pinnedContourLogAction β w'.1 w'.2 R = pinnedContourLogAction β z'.1 z'.2 R
  unfold pinnedContourLogAction
  apply Finset.sum_congr rfl
  intro k hk
  have eq (v) (hv : v ∈ pinnedInteractionSupport k) :
      pinnedHistoryLink w'.1 w'.2 v = pinnedHistoryLink z'.1 z'.2 v := by
    unfold w' z'
    rw [repaint_paired_history_link,repaint_paired_history_link,agree k hk v hv]
  unfold pinnedInteractionLogCharge
  rw [pinnedPairFactor_congr_history β w'.1 z'.1 w'.2 z'.2 k _ eq,
    pinnedPairFactor_congr_history β w'.1 z'.1 w'.2 z'.2 k _ eq]

set_option maxHeartbeats 1400000 in
/-- Bounded measurable test functions in a measurable held frame. -/
theorem bm_of_selected_shell_frame
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (F : PairedHistory N a n → ℝ) (Fc : Continuous F) :
    BM (fun w => F (repaintPairedHistory (U ((joinStationaryShell R).symm w).1)⁻¹ w)) := by
  let G := fun x : Thread SUtwo a n × PairedHistory N a n =>
    F (repaintPairedHistory x.1⁻¹ x.2)
  have rC : Continuous (fun x : Thread SUtwo a n × PairedHistory N a n =>
      repaintPairedHistory x.1⁻¹ x.2) := by
    refine (pinned_strip_repaint_pair_continuous.comp
      (continuous_fst.inv.prodMk continuous_snd.fst)).prodMk ?_
    apply continuous_pi
    intro j
    exact pinned_strip_repaint_pair_continuous.comp
      (continuous_fst.inv.prodMk ((continuous_apply j).comp continuous_snd.snd))
  have cF : Continuous G := Fc.comp rC
  obtain ⟨M,hM⟩ := (isCompact_univ.image cF.abs).bddAbove
  let H := fun w : PairedHistory N a n => (U ((joinStationaryShell R).symm w).1,w)
  have hm : Measurable H :=
    (Um.comp (measurable_fst.comp (joinStationaryShell R).symm.measurable)).prodMk measurable_id
  have FM : Measurable (G ∘ H) := cF.measurable.comp hm
  exact ⟨FM,M,fun w => hM ⟨H w,Set.mem_univ _,rfl⟩⟩

theorem selected_shell_log_action_bm {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U) :
    BM (selectedShellLogAction β R U) :=
  bm_of_selected_shell_frame R U Um _ (pinned_contour_joint_log_action_continuous hβ R)

private theorem stencil_shell_no_parent (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ)
    (past : r < i.val) (e : Tile a n) : (0,e) ∉ pinnedStencilShell i S r := by
  intro he
  have lo := (pinned_stencil_shell_time_bound i S r he).1
  simp only [Fin.val_zero,zero_add] at lo
  exact (not_le_of_gt past) lo

/-- The exterior members of the straddling interactions form the collar.
This includes temporal links on the neighbouring slices. -/
def pinnedExteriorCollar (R : Finset (PinnedLink N a n)) : Finset (PinnedLink N a n) :=
  ((pinnedCutInteractions R).biUnion pinnedInteractionSupport) \ R

/-- On the conditional exterior the likelihood ratio is determined by
the collar. Remote completions enter through the marginal law of that
collar, while the charge is the same for each completion. -/
theorem wilson_shell_exterior_likelihood_congr_collar {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink)
    (y z : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior R v} → WilsonPairedLink)) :
    let w := joinStationaryShell R (x,y)
    let w' := joinStationaryShell R (x,z)
    (∀ v ∈ pinnedExteriorCollar R, pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink w'.1 w'.2 v) →
    wilsonShellExteriorDensity β R x (swapShellExterior R y) / wilsonShellExteriorDensity β R x y =
      wilsonShellExteriorDensity β R x (swapShellExterior R z) / wilsonShellExteriorDensity β R x z := by
  classical
  intro w w' agree
  have eq : pinnedContourLogAction β w.1 w.2 R = pinnedContourLogAction β w'.1 w'.2 R := by
    unfold pinnedContourLogAction
    apply Finset.sum_congr rfl
    intro k hk
    have localEq (v) (hv : v ∈ pinnedInteractionSupport k) :
        pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink w'.1 w'.2 v := by
      by_cases inside : v ∈ R
      · exact shell_join_agrees_inside R noParent y.1 z.1 x y.2 z.2 v inside
      · exact agree v (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k,hk,hv⟩,inside⟩)
    unfold pinnedInteractionLogCharge
    rw [pinnedPairFactor_congr_history β w.1 w'.1 w.2 w'.2 k _ localEq,
      pinnedPairFactor_congr_history β w.1 w'.1 w.2 w'.2 k _ localEq]
  have dy : wilsonShellExteriorDensity β R x y ≠ 0 :=
    (pinned_direct_history_density_pos hβ w.1 w.2).ne'
  have dz : wilsonShellExteriorDensity β R x z ≠ 0 :=
    (pinned_direct_history_density_pos hβ w'.1 w'.2).ne'
  rw [wilson_shell_exterior_swap_likelihood hβ R noParent x y,
    wilson_shell_exterior_swap_likelihood hβ R noParent x z, mul_div_cancel_right₀ _ dy,
    mul_div_cancel_right₀ _ dz]
  exact congrArg (fun a => Real.exp (-a)) eq


private theorem integral_odds_eq_mass_sub_overlap {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (d A : X → ℝ) (db : BM d) (Am : Measurable A)
    (T : X → X) (pres : MeasurePreserving T μ μ) (inv : Function.Involutive T)
    (pos : ∀ x, 0 < d x) (ratio : ∀ x, d (T x) = Real.exp (-A x)*d x) :
    (∫ x, d x * |contourOdds (A x)| ∂μ) =
      (∫ x, d x ∂μ) - ∫ x, min (d x) (d (T x)) ∂μ := by
  let U := fun x => |contourOdds (A x)|
  have ub : BM U :=
    ⟨(continuous_contourOdds.measurable.comp Am).abs,1,fun x => by
      rw [abs_of_nonneg (abs_nonneg _)]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
  let F := fun x => d x*U x
  have fb : BM F := db.mul ub
  have rb : BM (fun x => d (T x)) := Replica.bm_comp db pres.measurable
  have find (x) : U x = |d x-d (T x)| / (d x+d (T x)) := by
    unfold U contourOdds
    rw [ratio x,abs_div,abs_of_nonneg (by positivity : 0 ≤ 1+Real.exp (-A x))]
    have top : |d x-Real.exp (-A x)*d x| = |1-Real.exp (-A x)| * d x := by
      rw [show d x-Real.exp (-A x)*d x = (1-Real.exp (-A x))*d x by ring,
        abs_mul,abs_of_pos (pos x)]
    rw [top,show d x+Real.exp (-A x)*d x = (1+Real.exp (-A x))*d x by ring]
    exact (mul_div_mul_right _ _ (pos x).ne').symm
  have fixed (x) : U (T x) = U x := by
    rw [find, find, inv x, abs_sub_comm, add_comm]
  let M := fun x => min (d x) (d (T x))
  have mb : BM M := by
    obtain ⟨D,hD⟩ := db.2
    refine ⟨db.1.min rb.1,D,fun x => ?_⟩
    rw [abs_of_nonneg (le_min (pos x).le (pos _).le)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hD x))
  have id (x) : F x + F (T x) = d x + d (T x) - 2*M x := by
    unfold F M
    rw [fixed,← add_mul,find]
    have p : 0 < d x+d (T x) := add_pos (pos x) (pos _)
    rw [mul_div_cancel₀ _ p.ne']
    by_cases h : d x ≤ d (T x)
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := (le_of_not_ge h)
      rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  have move (K : X → ℝ) (kb : BM K) : (∫ x, K (T x) ∂μ) = ∫ x, K x ∂μ := by
    rw [← integral_map pres.measurable.aemeasurable kb.1.aestronglyMeasurable, pres.map_eq]
  have eq := congrArg (fun k : X → ℝ => ∫ x, k x ∂μ) (funext id)
  rw [integral_add fb.int (Replica.bm_comp fb pres.measurable).int,
    integral_sub (f := fun x => d x + d (T x)) (g := fun x => 2 * M x) (db.int.add rb.int) (mb.int.const_mul _), integral_add db.int rb.int,
    integral_const_mul, move F fb,move d db] at eq
  linarith only [eq]


/-- Integrated survival on a conditional exterior is exactly its total
mass minus the common mass of the two legal orientations. -/
theorem wilson_shell_exterior_survival_eq_mass_sub_overlap {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : {v // wilsonShellInterior R v} → WilsonPairedLink) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let exterior := (ρ.prod ρ).prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
    let d := wilsonShellExteriorDensity β R x
    (∫ y, let w := joinStationaryShell R (x,y)
      d y * |contourOdds (pinnedContourLogAction β w.1 w.2 R)| ∂exterior) =
      (∫ y, d y ∂exterior) - ∫ y, min (d y) (d (swapShellExterior R y)) ∂exterior := by
  intro ν ρ exterior d
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let J := fun y => joinStationaryShell R (x,y)
  have jm : Measurable J := (joinStationaryShell R).measurable.comp
    (measurable_const.prodMk measurable_id)
  have db : BM d := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N) jm
  exact integral_odds_eq_mass_sub_overlap d _ db
    ((pinned_contour_joint_log_action_continuous hβ R).measurable.comp jm)
    (swapShellExterior R) (swap_shell_exterior_preserving R ρ)
    (swap_shell_exterior_involutive R) (fun y => pinned_direct_history_density_pos hβ (J y).1 (J y).2)
    (wilson_shell_exterior_swap_likelihood hβ R noParent x)

/-- The next shell is paid when its common weight consumes at least
the fraction δ of the exterior mass on every held interior. -/
def WilsonShellPays (β : ℝ) (R : Finset (PinnedLink N a n)) (δ : ℝ) : Prop :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let exterior := (ρ.prod ρ).prod (Measure.pi
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
  ∀ x, δ * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
    ∫ y, let w := joinStationaryShell R (x,y)
      wilsonShellExteriorDensity β R x y * Real.exp (-pinnedContourThermalBudget β w.1 w.2 R)
      ∂exterior

set_option maxHeartbeats 1200000 in
private theorem wilson_stencil_shell_integrate_payment {β δ : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (past : r < i.val)
    (B : ℕ → (WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) → ℝ)
    (bm : ∀ j ≤ r, Measurable (B j)) (bound : ∀ j ≤ r, ∀ w, 0 ≤ B j w)
    (held : ∀ p p' q q', (∀ v ∈ pinnedStencilShell i S r,
      pinnedHistoryLink p q v = pinnedHistoryLink p' q' v) →
      contourSurvival B r (p,q) = contourSurvival B r (p',q'))
    (pay : let R := pinnedStencilShell i S r
      let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let exterior := (ρ.prod ρ).prod (Measure.pi
        (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
      ∀ x, δ * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
        ∫ y, wilsonShellExteriorDensity β R x y * Real.exp (-B r (joinStationaryShell R (x,y)))
          ∂exterior) :
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    δ*(∫ w, contourSurvival B r w ∂law) ≤
      ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law := by
  intro law
  let R := pinnedStencilShell i S r
  let H := WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)
  let W := contourSurvival B r
  let L := fun w => Real.exp (-B r w)
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let path := Measure.pi (fun _ : Fin N => ν.prod ν)
  let d := fun w : H => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have w0 (w : H) : 0 ≤ W w :=
    Finset.prod_nonneg fun j hj => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (bound j (Finset.mem_range.mp hj).le w)))
  have wm : Measurable W :=
    Finset.measurable_prod _ fun j hj => measurable_const.sub
      (bm j (Finset.mem_range.mp hj).le).neg.exp
  have wb : BM W := by
    refine ⟨wm,1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one
      (fun j hj => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (bound j (Finset.mem_range.mp hj).le w))))
      (fun _ _ => sub_le_self _ (Real.exp_pos _).le)
  have lb : BM L := ⟨(bm r le_rfl).neg.exp,1,fun w => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (bound r le_rfl w))⟩
  change δ*(∫ w, W w ∂law) ≤ ∫ w, W w*L w ∂law
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} => θ)
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  let J := joinStationaryShell R
  let u := fun w => d w*W w
  let v := fun w => d w*(W w*L w)
  have integ {F : H → ℝ} (Fb : BM F) :
      (∫ w, F w ∂law) = ∫ w, d w*F w ∂(ρ.prod ρ).prod path := by
    rw [wilson_stationary_pair_path_integral hβ Fb]
    exact (integral_prod _ ((db.mul Fb).int (μ := (ρ.prod ρ).prod path))).symm
  rw [integ wb, integ (wb.mul lb)]
  change δ*(∫ w, u w ∂(ρ.prod ρ).prod path) ≤ ∫ w, v w ∂(ρ.prod ρ).prod path
  have ub : BM u := db.mul wb
  have vb : BM v := db.mul (wb.mul lb)
  rw [shell_history_integral R (ρ.prod ρ) u ub, shell_history_integral R (ρ.prod ρ) v vb,
    ← integral_const_mul]
  have ui := (Replica.bm_comp ub J.measurable).int (μ := interior.prod exterior)
  have vi := (Replica.bm_comp vb J.measurable).int (μ := interior.prod exterior)
  apply integral_mono (ui.integral_prod_left.const_mul δ) vi.integral_prod_left
  intro x
  let Q := W (J (x,((1,1),fun _ => (1,1))))
  have noParent (e : Tile a n) (he : (0,e) ∈ R) : False := by
    have lo := (pinned_stencil_shell_time_bound i S r he).1
    simp only [Fin.val_zero,zero_add] at lo
    exact (not_le_of_gt past) lo
  have eq (y) : W (J (x,y)) = Q :=
    held _ _ _ _
      (shell_join_agrees_inside R noParent _ _ x _ _)
  change δ*(∫ y, d (J (x,y))*W (J (x,y)) ∂exterior) ≤
    ∫ y, d (J (x,y))*(W (J (x,y))*L (J (x,y))) ∂exterior
  simp_rw [eq,show ∀ y, d (J (x,y))*(Q*L (J (x,y))) =
    Q*(d (J (x,y))*L (J (x,y))) by intro y; ring]
  rw [integral_mul_const,integral_const_mul]
  calc
    _ = Q*(δ*(∫ y, d (J (x,y)) ∂exterior)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pay x) (w0 _)


set_option maxHeartbeats 1200000 in
/-- Exterior loss is inherited by the histories that have survived earlier
shells. The weighting and the conditional comparison are both evaluated
under the actual paired vacuum law. -/
theorem wilson_stencil_shell_exterior_pays_survival {β δ : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (past : r < i.val) (future : i.val+r < N)
    (pay : WilsonShellPays β (pinnedStencilShell i S r) δ) :
    let B := fun j (w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) =>
      pinnedContourThermalBudget β w.1 w.2 (pinnedStencilShell i S j)
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    δ*(∫ w, contourSurvival B r w ∂law) ≤
      ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law := by
  classical
  intro B law
  apply wilson_stencil_shell_integrate_payment hβ i S r past B
  · intro j _
    exact (pinned_contour_joint_thermal_budget_continuous hβ (pinnedStencilShell i S j)).measurable
  · intro j hj w
    have good := pinned_stencil_shell_parent_and_vacuum i S (hj.trans_lt past)
      (show i.val+j < N by omega) w.1
    exact (abs_nonneg _).trans
      (pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 _ good.1 good.2)
  · intro p p' q q' agree
    exact pinned_shell_survival_inner_local β p p' q q' i S r past.le future.le agree
  · exact pay

/-- The factors supported entirely inside the shell cancel from its
conditional comparison. The remaining density is the product of the
actual exterior and straddling factors with the original normalization. -/
theorem wilson_shell_pays_iff_exterior_factors {β δ : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R) :
    WilsonShellPays β R δ ↔
      let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let exterior := (ρ.prod ρ).prod (Measure.pi
        (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
      ∀ x, δ * (∫ y, let w := joinStationaryShell R (x,y)
        pinnedExteriorFactor β w.1 w.2 R ∂exterior) ≤
        ∫ y, let w := joinStationaryShell R (x,y)
          pinnedExteriorFactor β w.1 w.2 R * Real.exp (-pinnedContourThermalBudget β w.1 w.2 R)
          ∂exterior := by
  unfold WilsonShellPays
  dsimp only
  apply forall_congr'
  intro x
  let w₀ := joinStationaryShell R (x,((1,1),fun _ => (1,1)))
  let c := ∏ k ∈ Finset.univ.filter (fun k => pinnedInteractionSupport k ⊆ R),
    pinnedPairFactor β w₀.1 w₀.2 k (fun _ => false)
  have cp : 0 < c := pinned_interior_factor_pos hβ w₀.1 w₀.2 R
  have eq (y) : wilsonShellExteriorDensity β R x y =
      c * pinnedExteriorFactor β (joinStationaryShell R (x,y)).1
        (joinStationaryShell R (x,y)).2 R :=
    pinned_history_density_factor_exterior hβ _ _ _ _ R
      (shell_join_agrees_inside R noParent _ _ x _ _)
  simp_rw [eq, mul_assoc, integral_const_mul]
  rw [mul_left_comm δ c]
  exact mul_le_mul_iff_right₀ cp


/-- Only completions with a paid charge are needed to supply common mass
on an exterior fibre. The comparison uses the untouched exterior law. -/
theorem wilson_shell_pays_from_exterior_event {β C ε : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n))
    (prob : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let exterior := (ρ.prod ρ).prod (Measure.pi
        (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
      ∀ x, ε * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
        ∫ y in {y | let w := joinStationaryShell R (x,y)
          pinnedContourThermalBudget β w.1 w.2 R ≤ C}, wilsonShellExteriorDensity β R x y ∂exterior) :
    WilsonShellPays β R (ε*Real.exp (-C)) := by
  unfold WilsonShellPays
  intro ν ρ exterior x
  let J := fun y => joinStationaryShell R (x,y)
  let D := wilsonShellExteriorDensity β R x
  let B := fun y => pinnedContourThermalBudget β (J y).1 (J y).2 R
  let G := {y | B y ≤ C}
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  have jm : Measurable J := (joinStationaryShell R).measurable.comp
    (measurable_const.prodMk measurable_id)
  have db : BM D := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N) jm
  have d0 (y) : 0 ≤ D y := direct_path_nonneg hβ (J y).1 (J y).2
  have bb : BM B := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image (pinned_contour_joint_thermal_budget_continuous hβ R).abs).bddAbove
    exact ⟨(pinned_contour_joint_thermal_budget_continuous hβ R).measurable.comp jm,
      M,fun y => hM ⟨J y, Set.mem_univ _,rfl⟩⟩
  have eb : BM (fun y => Real.exp (-B y)) := by
    obtain ⟨M,hM⟩ := bb.2
    exact ⟨bb.1.neg.exp,Real.exp M,fun y => by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hM y))⟩
  have gm : MeasurableSet G := measurableSet_le bb.1 measurable_const
  have hh := mul_le_mul_of_nonneg_left (prob x) (Real.exp_pos (-C)).le
  change (ε*Real.exp (-C))*(∫ y, D y ∂exterior) ≤ ∫ y, D y*Real.exp (-B y) ∂exterior
  calc
    _ = Real.exp (-C)*(ε*(∫ y, D y ∂exterior)) := by ring
    _ ≤ Real.exp (-C)*(∫ y in G, D y ∂exterior) := hh
    _ ≤ _ := by
      rw [← integral_const_mul, ← integral_indicator gm]
      apply integral_mono ((db.int (μ := exterior)).const_mul _ |>.indicator gm)
        ((db.mul eb).int (μ := exterior))
      intro y
      by_cases hy : y ∈ G
      · rw [Set.indicator_of_mem hy, mul_comm (Real.exp (-C))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy)) (d0 y)
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (d0 y) (Real.exp_pos _).le


private def oddsCharge (A : ℝ) : ℝ := -Real.log (1 - |contourOdds A|)

private theorem odds_left_pos (A : ℝ) : 0 < 1 - |contourOdds A| := by
  linarith only [abs_contourOdds_le A, Real.exp_pos (-|A|)]

private theorem exp_neg_odds_charge (A : ℝ) :
    Real.exp (-oddsCharge A) = 1-|contourOdds A| := by
  rw [oddsCharge,neg_neg,Real.exp_log (odds_left_pos A)]

private theorem odds_charge_nonneg (A : ℝ) : 0 ≤ oddsCharge A :=
  neg_nonneg.mpr (Real.log_nonpos (odds_left_pos A).le (sub_le_self _ (abs_nonneg _)))

private theorem continuous_oddsCharge : Continuous oddsCharge :=
  ((continuous_const.sub continuous_contourOdds.abs).log (fun A => (odds_left_pos A).ne')).neg

/-- Common mass of the two exterior ownerships, compared with the mass
of one orientation, at each prescribed interior. -/
def WilsonShellCommonMass (β : ℝ) (R : Finset (PinnedLink N a n)) (δ : ℝ) : Prop :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let exterior := (ρ.prod ρ).prod (Measure.pi
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
  ∀ x, δ * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
    ∫ y, min (wilsonShellExteriorDensity β R x y)
      (wilsonShellExteriorDensity β R x (swapShellExterior R y)) ∂exterior

private def stencilOddsCharge (β : ℝ) (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ)
    (w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) : ℝ :=
  oddsCharge (pinnedContourLogAction β w.1 w.2 (pinnedStencilShell i S r))

private theorem continuous_stencilOddsCharge {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) :
    Continuous (stencilOddsCharge β i S r) :=
  continuous_oddsCharge.comp (pinned_contour_joint_log_action_continuous hβ _)

private theorem wilson_stencil_shell_overlap_pays_survival {β δ : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (past : r < i.val)
    (pay : WilsonShellCommonMass β (pinnedStencilShell i S r) δ) :
    let B := stencilOddsCharge β i S
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    δ*(∫ w, contourSurvival B r w ∂law) ≤
      ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law := by
  classical
  intro B law
  apply wilson_stencil_shell_integrate_payment hβ i S r past B
    (fun j _ => (continuous_stencilOddsCharge hβ i S j).measurable)
    (fun j _ w => odds_charge_nonneg _)
  · intro p p' q q' agree
    unfold contourSurvival
    apply Finset.prod_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    have eq : pinnedContourLogAction β p q (pinnedStencilShell i S j) =
        pinnedContourLogAction β p' q' (pinnedStencilShell i S j) := by
      unfold pinnedContourLogAction
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hk
      have same (v) (hv : v ∈ pinnedInteractionSupport k) :
          pinnedHistoryLink p q v = pinnedHistoryLink p' q' v := by
        apply agree
        apply pinned_stencil_shell_mono i S lt
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hv,u,hu,inside⟩)
      unfold pinnedInteractionLogCharge
      rw [pinnedPairFactor_congr_history β p p' q q' k _ same,
        pinnedPairFactor_congr_history β p p' q q' k _ same]
    simp only [B,stencilOddsCharge,eq]
  · intro R ν ρ exterior x
    let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
    have noParent (e : Tile a n) (he : (0,e) ∈ R) : False := by
      have lo := (pinned_stencil_shell_time_bound i S r he).1
      simp only [Fin.val_zero,zero_add] at lo
      exact (not_le_of_gt past) lo
    let D := wilsonShellExteriorDensity β R x
    let A := fun y => let w := joinStationaryShell R (x,y); pinnedContourLogAction β w.1 w.2 R
    have dm : BM D := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N)
      ((joinStationaryShell R).measurable.comp (measurable_const.prodMk measurable_id))
    have am : Measurable A := (pinned_contour_joint_log_action_continuous hβ R).measurable.comp
      ((joinStationaryShell R).measurable.comp (measurable_const.prodMk measurable_id))
    have ob : BM (fun y => |contourOdds (A y)|) :=
      ⟨(continuous_contourOdds.measurable.comp am).abs,1,fun y => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
    change δ*(∫ y, D y ∂exterior) ≤ ∫ y, D y*Real.exp (-oddsCharge (A y)) ∂exterior
    simp_rw [exp_neg_odds_charge,mul_sub,mul_one]
    rw [integral_sub dm.int (dm.mul ob).int]
    have exactCommon := wilson_shell_exterior_survival_eq_mass_sub_overlap hβ R noParent x
    change (∫ y, D y*|contourOdds (A y)| ∂exterior) =
      (∫ y, D y ∂exterior) - ∫ y, min (D y) (D (swapShellExterior R y)) ∂exterior at exactCommon
    rw [exactCommon,sub_sub_cancel]
    exact pay x


/-- Common weight on the actual exterior fibres gives exponential decay
at the physical clock when its payment dominates the tick duration. -/
theorem wilson_vacuum_correlation_physical_from_exterior {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (clock : m*τ ≤ δ) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    (∀ r < N, WilsonShellPays β (pinnedStencilShell i S r) δ) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i pays ν h P
  let B := fun r (w : WilsonSlicePair a n × (Fin (N+N) → WilsonSlicePair a n)) =>
    pinnedContourThermalBudget β w.1 w.2 (pinnedStencilShell i S r)
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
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
  have mass := contour_survival_le_pow_of_paid_mass (μ := law) B N δ1 bb b0
    (fun r hr => wilson_stencil_shell_exterior_pays_survival hβ i S r
      (show r < i.val from hr) (show i.val+r < N+N from Nat.add_lt_add_left hr N) (pays r hr))
  have p0 := sub_nonneg.mpr δ1
  have pow : (1-δ)^N ≤ Real.exp (-m*(τ*N)) := by
    calc
      _ ≤ (Real.exp (-δ))^N := pow_le_pow_left₀ p0
        (by linarith only [Real.add_one_le_exp (-δ)]) _
      _ = Real.exp (-(δ*(N:ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have t := mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        linarith only [t]
  exact (wilson_vacuum_correlation_from_stencil_shells hβ D0 N f fb osc inv S localRead).trans
    (mul_le_mul_of_nonneg_left (mass.trans pow) (by positivity))



/-- The physical rate follows from common exterior mass directly.
The transition uses the two actual ownership densities on each shell. -/
theorem wilson_vacuum_correlation_physical_from_conditional_overlap {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (clock : m*τ ≤ δ) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    (∀ r < N, WilsonShellCommonMass β (pinnedStencilShell i S r) δ) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i pays ν h P
  let B := stencilOddsCharge β i S
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ (N+N)
  have bb (r : ℕ) (_ : r < N) : BM (B r) := by
    have cont : Continuous (B r) :=
      continuous_stencilOddsCharge hβ i S r
    obtain ⟨M,hM⟩ := (isCompact_univ.image cont.abs).bddAbove
    exact ⟨cont.measurable,M,fun w => hM ⟨w,Set.mem_univ _,rfl⟩⟩
  have b0 (r : ℕ) (_ : r < N) (w : WilsonSlicePair a n × (Fin (N+N) → WilsonSlicePair a n)) :
      0 ≤ B r w := odds_charge_nonneg _
  have mass := contour_survival_le_pow_of_paid_mass (μ := law) B N δ1 bb b0
    (fun r hr => wilson_stencil_shell_overlap_pays_survival hβ i S r
      (show r < i.val from hr) (pays r hr))
  have p0 := sub_nonneg.mpr δ1
  have pow : (1-δ)^N ≤ Real.exp (-m*(τ*N)) := by
    calc
      _ ≤ (Real.exp (-δ))^N := pow_le_pow_left₀ p0
        (by linarith only [Real.add_one_le_exp (-δ)]) _
      _ = Real.exp (-(δ*(N:ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have t := mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        linarith only [t]
  let R := pinnedStencilShell i S
  have path := wilson_stationary_read_survival_from_contour_weights hβ D0 f fb osc i S localRead
    (Finset.range N) R
    (fun p r hr => (pinned_stencil_shell_parent_and_vacuum i S
      (show r < i.val from Finset.mem_range.mp hr)
      (show i.val+r < N+N from Nat.add_lt_add_left (Finset.mem_range.mp hr) N) p).1)
    (fun r _ e he => pinned_stencil_shell_contains i S r e he)
    (fun _ _ _ _ ne => pinned_stencil_shells_apart i S ne)
    (fun j w => 1-Real.exp (-B j w))
    (fun j _ => continuous_const.sub (Real.continuous_exp.comp (continuous_stencilOddsCharge hβ i S j).neg))
    (fun j _ w => by simpa only [B,stencilOddsCharge,exp_neg_odds_charge,sub_sub_cancel,R] using le_rfl)
  have corr := wilson_stationary_pair_path_padded_correlation hβ N N f fb inv
  dsimp only at path corr
  rw [corr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at path
  change 2*|vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
    D^2*(∫ w, contourSurvival B N w ∂law) at path
  have e := mul_le_mul_of_nonneg_left (mass.trans pow) (sq_nonneg D)
  linarith only [path,e]
/-- Common mass after applying the selected relative frame in the actual
conditional exterior. This compares unnormalized densities on one fibre,
so its normalization is the same for both orientations. -/
def WilsonSelectedShellCommonMass (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (δ : ℝ) : Prop :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let exterior := (ρ.prod ρ).prod (Measure.pi
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
  ∀ x, δ * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
    ∫ y, min (wilsonShellExteriorDensity β R x y)
      (wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R (U x) y)) ∂exterior

private theorem wilson_selected_exterior_exact_survival {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R) (x : ShellInteriorField R) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let exterior := (ρ.prod ρ).prod (Measure.pi
      (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
    let d := wilsonShellExteriorDensity β R x
    let A := fun y => selectedShellLogAction β R U (joinStationaryShell R (x,y))
    (∫ y, d y * |contourOdds (A y)| ∂exterior) =
      (∫ y, d y ∂exterior) -
        ∫ y, min (d y) (d (exchangeFramedShellExterior R (U x) y)) ∂exterior := by
  intro ν ρ exterior d A
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let J := fun y => joinStationaryShell R (x,y)
  have jm : Measurable J := (joinStationaryShell R).measurable.comp
    (measurable_const.prodMk measurable_id)
  have db : BM d := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N) jm
  exact integral_odds_eq_mass_sub_overlap d A db
    ((selected_shell_log_action_bm hβ R U Um).1.comp jm)
    (exchangeFramedShellExterior R (U x)) (framed_shell_exterior_preserving hβ R (U x))
    (exchange_framed_shell_exterior_involutive R (U x))
    (fun y => pinned_direct_history_density_pos hβ (J y).1 (J y).2)
    (fun y => by simpa only [A,selectedShellLogAction,(joinStationaryShell R).symm_apply_apply]
      using wilson_framed_shell_exterior_likelihood hβ R noParent (U x) x y)

def selectedStencilCharge (β : ℝ) (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (r : ℕ) (w : PairedHistory N a n) : ℝ :=
  oddsCharge (selectedShellLogAction β (pinnedStencilShell i S r) (U r) w)

theorem selected_stencil_charge_nonneg (β : ℝ)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (r : ℕ) (w : PairedHistory N a n) :
    0 ≤ selectedStencilCharge β i S U r w := odds_charge_nonneg _

private theorem selected_stencil_charge_bm {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (Um : ∀ r, Measurable (U r)) (r : ℕ) : BM (selectedStencilCharge β i S U r) := by
  let A := selectedShellLogAction β (pinnedStencilShell i S r) (U r)
  have ab := selected_shell_log_action_bm hβ _ _ (Um r)
  obtain ⟨M,hM⟩ := ab.2
  refine ⟨continuous_oddsCharge.measurable.comp ab.1,M,fun w => ?_⟩
  change |oddsCharge (A w)| ≤ _
  rw [abs_of_nonneg (odds_charge_nonneg _)]
  have e := abs_contourOdds_le (A w)
  have less : Real.exp (-|A w|) ≤ 1-|contourOdds (A w)| := by linarith only [e]
  have ll := Real.log_le_log (Real.exp_pos _) less
  rw [Real.log_exp] at ll
  exact (neg_le_neg ll).trans (by simpa only [neg_neg] using hM w)

private theorem wilson_selected_shell_pays_survival {β δ : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (Um : ∀ r, Measurable (U r)) (r : ℕ) (past : r < i.val)
    (pay : WilsonSelectedShellCommonMass β (pinnedStencilShell i S r) (U r) δ) :
    let B := selectedStencilCharge β i S U
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    δ*(∫ w, contourSurvival B r w ∂law) ≤
      ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law := by
  classical
  intro B law
  apply wilson_stencil_shell_integrate_payment hβ i S r past B
    (fun j _ => (selected_stencil_charge_bm hβ i S U Um j).1)
    (fun j _ w => odds_charge_nonneg _)
  · intro p p' q q' agree
    unfold contourSurvival
    apply Finset.prod_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    have eq : selectedShellLogAction β (pinnedStencilShell i S j) (U j) (p,q) =
        selectedShellLogAction β (pinnedStencilShell i S j) (U j) (p',q') := by
      apply selected_shell_log_action_congr
      · exact fun v hv => agree v (pinned_stencil_shell_mono i S lt.le hv)
      · intro k hk v hv
        obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hk
        apply agree
        apply pinned_stencil_shell_mono i S lt
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hv,u,hu,inside⟩)
    simp only [B,selectedStencilCharge,eq]
  · intro R ν ρ exterior x
    let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
    let D := wilsonShellExteriorDensity β R x
    let A := fun y => selectedShellLogAction β R (U r) (joinStationaryShell R (x,y))
    have jm : Measurable (fun y => joinStationaryShell R (x,y)) :=
      (joinStationaryShell R).measurable.comp (measurable_const.prodMk measurable_id)
    have dm : BM D := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N) jm
    have am : Measurable A := (selected_shell_log_action_bm hβ R (U r) (Um r)).1.comp jm
    have ob : BM (fun y => |contourOdds (A y)|) :=
      ⟨(continuous_contourOdds.measurable.comp am).abs,1,fun y => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
    change δ*(∫ y, D y ∂exterior) ≤ ∫ y, D y*Real.exp (-oddsCharge (A y)) ∂exterior
    simp_rw [exp_neg_odds_charge,mul_sub,mul_one]
    rw [integral_sub dm.int (dm.mul ob).int]
    have eq := wilson_selected_exterior_exact_survival hβ R (U r) (Um r)
      (stencil_shell_no_parent i S r past) x
    change (∫ y, D y*|contourOdds (A y)| ∂exterior) =
      (∫ y, D y ∂exterior) - ∫ y, min (D y) (D (exchangeFramedShellExterior R (U r x) y)) ∂exterior at eq
    rw [eq,sub_sub_cancel]
    exact pay x

private theorem selected_shell_boundary_read_odd
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (cover : ∀ e ∈ S, (i,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (w : PairedHistory N a n) :
    let g := fun p : WilsonSlicePair a n => f p.1-f p.2
    let F := fun z : PairedHistory N a n =>
      g z.1*g (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i)
    F (exchangeSelectedShell R U w) = -F w := by
  intro g F
  let z := exchangeSelectedShell R U w
  have he (e : Tile a n) (he' : e ∈ S) :=
    exchange_selected_shell_fixes_interior R U noParent w (i,e) (cover e he')
  have eq (j : Bool) :
      f (if j then (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i).1
        else (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i).2) =
      f (if j then (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i).1
        else (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i).2) := by
    apply localRead
    intro e he'
    cases j
    · exact congrArg Prod.snd (he e he')
    · exact congrArg Prod.fst (he e he')
  have terminal : g (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i) =
      g (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i) := by
    unfold g
    have a := eq true
    have b := eq false
    simp only [if_true, Bool.false_eq_true, if_false] at a b
    rw [a,b]
  have parent : g z.1 = -g w.1 := by
    rcases (joinStationaryShell R).surjective w with ⟨⟨x,y⟩,rfl⟩
    have zz : (exchangeSelectedShell R U (joinStationaryShell R (x,y))).1 =
        (repaint a y.1.2 (U x)⁻¹, repaint a y.1.1 (U x)) := by
      simp only [exchangeSelectedShell,(joinStationaryShell R).symm_apply_apply]
      rfl
    change g (exchangeSelectedShell R U (joinStationaryShell R (x,y))).1 = -g y.1
    rw [zz]
    simp only [g,inv]
    ring
  change g z.1*g (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 i) = _
  rw [parent,terminal,neg_mul]

set_option maxHeartbeats 1750000 in
/-- Ordered exterior exchanges read a covariance through the product of
their actual likelihood odds. Each earlier cut and all its straddling
members are held fixed by every later exchange. -/
theorem wilson_vacuum_covariance_le_ordered_exchange_survival {β D : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (N M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (R : ℕ → Finset (PinnedLink (N+N) a n))
    (noParent : ∀ j < M, ∀ e : Tile a n, (0,e) ∉ R j)
    (cover : ∀ j < M, ∀ e ∈ S, ((⟨N,by omega⟩ : Fin (N+N+1)),e) ∈ R j)
    (nested : ∀ j k, j < k → k < M → pinnedContourGrow (R j) ⊆ R k)
    (U : ∀ j, ShellInteriorField (R j) → Thread SUtwo a n)
    (Um : ∀ j, Measurable (U j)) :
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * (∫ w, ∏ j ∈ Finset.range M, |contourOdds (selectedShellLogAction β (R j) (U j) w)|
        ∂wilsonStationaryPairPathLaw β (N+N)) := by
  classical
  intro ν h P
  let i : Fin (N+N+1) := ⟨N,by omega⟩
  let H := PairedHistory (N+N) a n
  let A := fun j => selectedShellLogAction β (R j) (U j)
  let T := fun j => exchangeSelectedShell (R j) (U j)
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
  let ρ := wilsonVacuumLaw ν h
  let prior := (ρ.prod ρ).prod (Measure.pi fun _ : Fin (N+N) => ν.prod ν)
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ (N+N)
  let d := fun w : H => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  let g := fun p : WilsonSlicePair a n => f p.1-f p.2
  let node := fun w : H => Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i
  let F := fun w : H => g w.1*g (node w)
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) _
  have gb : BM g := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have nodeM : Measurable node := by
    unfold node
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have Fb : BM F := (Replica.bm_comp gb measurable_fst).mul (Replica.bm_comp gb nodeM)
  have ab (r) : BM (A r) := selected_shell_log_action_bm hβ _ _ (Um r)
  have priorEq := integral_eq_ordered_contourOdds_product (μ := prior) db Fb M A T
    (fun j _ => (ab j).1)
    (fun j _ => exchange_selected_shell_preserving hβ (R j) (U j) (Um j))
    (fun j hj => selected_shell_boundary_read_odd (R j) (U j) (noParent j hj) i S
      (cover j hj) f localRead inv)
    (fun j hj => selected_shell_log_density hβ (R j) (U j) (noParent j hj))
    (fun j hj => selected_shell_log_action_odd hβ (R j) (U j) (noParent j hj))
    (by
      intro j k lt hk w
      have fixed := exchange_selected_shell_fixes_interior (R k) (U k) (noParent k hk) w
      apply selected_shell_log_action_congr
      · exact fun v hv => fixed v (nested j k lt hk (Finset.mem_union_left _ hv))
      · intro x hx v hv
        obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hx
        exact fixed v (nested j k lt hk (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,hv,u,hu,inside⟩))))
  let C := fun w : H => ∏ j ∈ Finset.range M, contourOdds (A j w)
  have Cb : BM C := by
    refine ⟨Finset.measurable_prod _ (fun j _ => continuous_contourOdds.measurable.comp (ab j).1),
      1,fun w => ?_⟩
    unfold C
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))
  have Sb : BM (fun w => |C w|) := by
    obtain ⟨K,hK⟩ := Cb.2
    exact ⟨Cb.1.abs,K,fun w => by simpa only [abs_abs] using hK w⟩
  have integ {K : H → ℝ} (kb : BM K) : (∫ w, K w ∂law) = ∫ w, d w*K w ∂prior := by
    rw [wilson_stationary_pair_path_integral hβ kb]
    exact (integral_prod _ ((db.mul kb).int (μ := prior))).symm
  have main : |∫ w, F w ∂law| ≤ D^2*(∫ w, |C w| ∂law) := by
    rw [integ Fb,integ Sb,priorEq,← integral_const_mul]
    refine (norm_integral_le_integral_norm (μ := prior) (fun w => d w*F w*C w)).trans ?_
    simp only [Real.norm_eq_abs]
    refine integral_mono ((db.mul Fb).mul Cb).int.abs
      (((db.mul Sb).int (μ := prior)).const_mul _) fun w => ?_
    have dw := direct_path_nonneg hβ w.1 w.2
    have read : |F w| ≤ D^2 := by
      unfold F g
      rw [abs_mul,pow_two]
      exact mul_le_mul (osc _ _) (osc _ _) (abs_nonneg _) D0
    have h0 := mul_le_mul_of_nonneg_right read (mul_nonneg dw (abs_nonneg (C w)))
    have h1 : |d w*F w*C w| = |F w| * (d w * |C w|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg dw]
      ring
    change |d w*F w*C w| ≤ D^2*(d w*|C w|)
    rw [h1]
    exact h0
  have corr := wilson_stationary_pair_path_padded_correlation hβ N N f fb inv
  change (∫ w, F w ∂law) = _ at corr
  rw [corr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at main
  have product (w : H) : |C w| = ∏ j ∈ Finset.range M, |contourOdds (A j w)| := by
    unfold C
    rw [Finset.abs_prod]
  simp_rw [product] at main
  linarith only [main]

set_option maxHeartbeats 1750000 in
/-- Ordered exterior swaps with independently chosen relative frames
contract the actual Wilson covariance when their conditional common
mass pays at the physical clock. -/
theorem wilson_vacuum_correlation_physical_from_shell_schedule {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (N M : ℕ) (radius : ℕ → ℕ)
    (inside : ∀ j < M, radius j < N)
    (ordered : ∀ j k, j < k → k < M → radius j < radius k)
    (clock : m*(τ*(N:ℝ)) ≤ δ*(M:ℝ))
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (let B := selectedStencilCharge β i S U ∘ radius
     let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
     ∀ r < M, δ*(∫ w, contourSurvival B r w ∂law) ≤
       ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i U Um pays ν h P
  let R := fun j => pinnedStencilShell i S (radius j)
  let A := fun j => selectedShellLogAction β (R j) (U (radius j))
  let B := selectedStencilCharge β i S U ∘ radius
  let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
  have noParent (j) (hj : j < M) :=
    stencil_shell_no_parent i S (radius j) (show radius j < i.val from inside j hj)
  have nested (j k) (lt : j < k) (hk : k < M) : pinnedContourGrow (R j) ⊆ R k :=
    pinned_stencil_shell_mono i S (ordered j k lt hk)
  have cov := wilson_vacuum_covariance_le_ordered_exchange_survival hβ D0 N M f fb osc inv S localRead
    R noParent (fun j _ => pinned_stencil_shell_contains i S (radius j)) nested
    (fun j => U (radius j)) (fun j => Um (radius j))
  have eqC (w : PairedHistory (N+N) a n) :
      (∏ j ∈ Finset.range M, |contourOdds (A j w)|) = contourSurvival B M w := by
    unfold contourSurvival
    apply Finset.prod_congr rfl
    intro j _
    simp only [B,Function.comp_apply,selectedStencilCharge,exp_neg_odds_charge,sub_sub_cancel,A,R]
  change |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
    D^2/2 * (∫ w, ∏ j ∈ Finset.range M, |contourOdds (A j w)| ∂law) at cov
  simp_rw [eqC] at cov
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ (N+N)
  have mass := contour_survival_le_pow_of_paid_mass (μ := law) B M δ1
    (fun r _ => selected_stencil_charge_bm hβ i S U Um (radius r)) (fun _ _ _ => odds_charge_nonneg _)
    pays
  have pow : (1-δ)^M ≤ Real.exp (-m*(τ*N)) := by
    calc
      _ ≤ (Real.exp (-δ))^M := pow_le_pow_left₀ (sub_nonneg.mpr δ1)
        (by linarith only [Real.add_one_le_exp (-δ)]) _
      _ = Real.exp (-(δ*(M:ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using neg_le_neg clock
  exact cov.trans (mul_le_mul_of_nonneg_left (mass.trans pow) (by positivity))

private theorem wilson_vacuum_correlation_physical_from_selected_paid_mass {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (clock : m*τ ≤ δ) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (let B := selectedStencilCharge β i S U
     let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
     ∀ r < N, δ*(∫ w, contourSurvival B r w ∂law) ≤
       ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i U Um pays ν h P
  have t := mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have time : m*(τ*(N:ℝ)) ≤ δ*(N:ℝ) := by linarith only [t]
  apply wilson_vacuum_correlation_physical_from_shell_schedule hβ D0 δ1 N N id
    (fun j hj => hj) (fun _ _ h _ => h) time f fb osc inv S localRead U Um
  simpa only [Function.comp_id] using pays

/-- Odd-radius cuts leave one shell between successive interfaces.
At two native ticks per attempt the same ordered exchange proof gives
a physical decay bound from the payments on the buffered schedule. -/
theorem wilson_vacuum_correlation_physical_from_buffered_paid_mass {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (clock : m*(2*τ) ≤ δ) (M : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let N := 2*M
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (let B := selectedStencilCharge β i S U ∘ (fun j => 2*j+1)
     let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
     ∀ j < M, δ*(∫ w, contourSurvival B j w ∂law) ≤
       ∫ w, contourSurvival B j w * Real.exp (-B j w) ∂law) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro N i U Um pays ν h P
  have rate : m*(τ*(N:ℝ)) ≤ δ*(M:ℝ) := by
    have h := mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    simp only [N,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  exact wilson_vacuum_correlation_physical_from_shell_schedule hβ D0 δ1 N M (fun j => 2*j+1)
    (fun j hj => by dsimp [N]; omega) (fun j k hj _ => by omega) rate
    f fb osc inv S localRead U Um pays

/-- Conditional common mass pays for each successive native tick
under independently chosen frames. -/
theorem wilson_vacuum_correlation_physical_from_selected_overlap {β D δ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (δ1 : δ ≤ 1) (clock : m*τ ≤ δ) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (∀ r < N, WilsonSelectedShellCommonMass β (pinnedStencilShell i S r) (U r) δ) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i U Um pays ν h P
  exact wilson_vacuum_correlation_physical_from_selected_paid_mass hβ D0 δ1 clock N
    f fb osc inv S localRead U Um (fun r hr =>
      wilson_selected_shell_pays_survival hβ i S U Um r (show r < i.val from hr) (pays r hr))

/-- From a countable family of frames, choose the first whose actual
conditional overlap pays the requested amount. The choice depends
only on the held interior. -/
theorem wilson_choose_paying_shell_frame {β δ : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (frames : ℕ → Thread SUtwo a n)
    (pay : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let exterior := (ρ.prod ρ).prod (Measure.pi
        (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
      ∀ x, ∃ j : ℕ, δ * (∫ y, wilsonShellExteriorDensity β R x y ∂exterior) ≤
        ∫ y, min (wilsonShellExteriorDensity β R x y)
          (wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R (frames j) y)) ∂exterior) :
    ∃ U : ShellInteriorField R → Thread SUtwo a n,
      Measurable U ∧ WilsonSelectedShellCommonMass β R U δ := by
  classical
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let exterior := (ρ.prod ρ).prod (Measure.pi
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
  let D := fun z : ShellInteriorField R × ShellExteriorField R => wilsonShellExteriorDensity β R z.1 z.2
  let K := fun j (z : ShellInteriorField R × ShellExteriorField R) =>
    min (D z) (D (z.1,exchangeFramedShellExterior R (frames j) z.2))
  let P := fun x j => δ*(∫ y, D (x,y) ∂exterior) ≤ ∫ y, K j (x,y) ∂exterior
  have dm : Measurable D :=
    (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1.comp (joinStationaryShell R).measurable
  have km (j) : Measurable (K j) := by
    have m := (framed_shell_exterior_preserving hβ R (frames j)).measurable
    exact dm.min (dm.comp (measurable_fst.prodMk (m.comp measurable_snd)))
  have pm (j) : MeasurableSet {x | P x j} :=
    measurableSet_le ((dm.stronglyMeasurable.integral_prod_right' (ν := exterior)).measurable.const_mul δ)
      ((km j).stronglyMeasurable.integral_prod_right' (ν := exterior)).measurable
  have exists_ (x) : ∃ j, P x j := pay x
  let U := fun x => frames (Nat.find (exists_ x))
  refine ⟨U, (measurable_of_countable frames).comp (measurable_find exists_ pm),?_⟩
  exact fun x => Nat.find_spec (exists_ x)

/-- A signed mean action on the held exterior pays for common mass
through its Hellinger affinity. Large individual positive charges can
be averaged against the actual likelihood law. -/
theorem wilson_selected_shell_common_mass_from_mean {β C : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (Um : Measurable U) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (mean : let ν := trans n SUtwo a
      let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
      let exterior := (ρ.prod ρ).prod (Measure.pi
        (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar))
      ∀ x, (∫ y, wilsonShellExteriorDensity β R x y *
        selectedShellLogAction β R U (joinStationaryShell R (x,y)) ∂exterior) ≤
        C*(∫ y, wilsonShellExteriorDensity β R x y ∂exterior)) :
    WilsonSelectedShellCommonMass β R U (Real.exp (-C)/2) := by
  unfold WilsonSelectedShellCommonMass
  intro ν ρ exterior x
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let J := fun y => joinStationaryShell R (x,y)
  let d := wilsonShellExteriorDensity β R x
  let A := fun y => selectedShellLogAction β R U (J y)
  let T := exchangeFramedShellExterior R (U x)
  let q := d ∘ T
  let M := ∫ y, d y ∂exterior
  have jm : Measurable J := (joinStationaryShell R).measurable.comp
    (measurable_const.prodMk measurable_id)
  have db : BM d := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N) jm
  have ab : BM A := Replica.bm_comp (selected_shell_log_action_bm hβ R U Um) jm
  have d0 (y) : 0 ≤ d y := direct_path_nonneg hβ (J y).1 (J y).2
  have pres := framed_shell_exterior_preserving hβ R (U x)
  have qb : BM q := Replica.bm_comp db pres.measurable
  have qn : (∫ y, q y ∂exterior) = M := by
    change (∫ y,d (T y) ∂exterior) = _
    rw [← integral_map pres.measurable.aemeasurable db.1.aestronglyMeasurable,pres.map_eq]
  have law (y) : q y = Real.exp (-A y)*d y := by
    simpa only [q,Function.comp_apply,T,d,A,J,selectedShellLogAction,(joinStationaryShell R).symm_apply_apply]
      using wilson_framed_shell_exterior_likelihood hβ R noParent (U x) x y
  have affinity (y) : √(d y*q y) = d y * Real.exp (-(A y/2)) := by
    rw [law,show d y*(Real.exp (-A y)*d y) = Real.exp (-A y)*(d y)^2 by ring,
      Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_sq (d0 y),← Real.exp_half]
    rw [show -A y/2 = -(A y/2) by ring,mul_comm]
  have ai : Integrable (fun y => √(d y*q y)) exterior := by
    obtain ⟨L,hL⟩ := (db.mul qb).2
    refine Integrable.of_bound ((db.1.mul qb.1).sqrt.aestronglyMeasurable) (√L)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hL y))
  have halfB : BM (fun y => A y/2) := by
    obtain ⟨M,hM⟩ := ab.2
    refine ⟨ab.1.div_const _,M/2,fun y => ?_⟩
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (hM y) (by norm_num)
  have half :
      (∫ y, d y*(A y/2) ∂exterior) ≤ (C/2)*(∫ y,d y ∂exterior) := by
    simp_rw [← mul_div_assoc, integral_div]
    linarith only [mean x]
  have lower := contour_paid_mass_from_mean (μ := exterior) db halfB d0 half
  simp_rw [← affinity] at lower
  have hcommon := common_mass_of_affinity d q (Real.exp_pos (-(C/2))) d0
    (fun y => d0 (T y)) db.int qb.int ai rfl qn lower
  have square : Real.exp (-(C/2))^2 = Real.exp (-C) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [square] at hcommon
  exact hcommon


/-- The selected frame pays the whole shell from its held link
receipts and the actual temporal plaquettes connecting those links
to the straddlers. Only the members of straddling plaquettes are charged. -/
theorem selected_shell_log_action_le_temporal_members {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (w : PairedHistory N a n) (s : Fin (N+1)) (anchorCost : Tile a n → ℝ) :
    let u := U ((joinStationaryShell R).symm w).1
    let z := repaintPairedHistory u⁻¹ w
    (∀ k ∈ pinnedCutInteractions R, ∀ v ∈ pinnedInteractionSupport k,
      β*‖(Orient.lift (pinnedHistoryLink z.1 z.2 (s,v.2)).1 : ℍ[ℝ]) -
        Orient.lift (pinnedHistoryLink z.1 z.2 (s,v.2)).2‖^2 ≤ anchorCost v.2) →
    |selectedShellLogAction β R U w| ≤
      pinnedContourMemberSum R (fun v => pinnedTemporalMemberCost β z.1 z.2 s v anchorCost)/2 := by
  classical
  intro u z held
  have safe : Disjoint R (pinnedDisagreement N z.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,e⟩ hm hd
    have zero := (Finset.mem_filter.mp hd).2.1
    exact noParent e (zero ▸ hm)
  change |pinnedContourLogAction β z.1 z.2 R| ≤ _
  refine (pinned_abs_contour_log_action_le_thermal_budget hβ z.1 z.2 R safe noVacuum).trans ?_
  exact pinned_contour_thermal_budget_from_member_bounds hβ z.1 z.2 R noVacuum _
    (fun k hk v hv => pinned_temporal_member_cost_pays_link hβ z.1 z.2 s v anchorCost (held k hk v hv))


/-- Form a relative return frame from a held slice. Values outside the
held region are used only for return paths that leave the region. -/
def heldReturnShellFrame (b : Site n) (R : Finset (PinnedLink N a n)) (s : Fin N)
    (x : ShellInteriorField R) : Thread SUtwo a n :=
  let pair := fun e : Tile a n => if h : wilsonShellInterior R (s,e) then x ⟨(s,e),h⟩ else (1,1)
  returnSliceFrame b ((fun e => (pair e).1),fun e => (pair e).2)

theorem held_return_shell_frame_measurable (b : Site n) (R : Finset (PinnedLink N a n)) (s : Fin N) :
    Measurable (heldReturnShellFrame b R s) := by
  let pair := fun (x : ShellInteriorField R) e =>
    if h : wilsonShellInterior R (s,e) then x ⟨(s,e),h⟩ else (1,1)
  have pm (e : Tile a n) : Measurable (fun x => pair x e) := by
    by_cases h : wilsonShellInterior R (s,e)
    · simp only [pair,dif_pos h]
      exact measurable_pi_apply _
    · simp only [pair,dif_neg h]
      exact measurable_const
  exact (return_slice_frame_continuous b).measurable.comp
    ((measurable_pi_lambda _ fun e => (pm e).fst).prodMk (measurable_pi_lambda _ fun e => (pm e).snd))

/-- The frame at a vertex equals the canonical return frame of the
actual native slice as soon as the return to that vertex stays inside
the held links. The rest of the slice is free. -/
theorem held_return_shell_frame_matches (b : Site n) (R : Finset (PinnedLink N a n))
    (s : Fin N) (w : PairedHistory N a n) (x : Row a n)
    (held : ∀ e ∈ returnSliceFrameLinks b x, (s.succ,e) ∈ R) :
    heldReturnShellFrame b R s ((joinStationaryShell R).symm w).1 x =
      returnSliceFrame b (w.2 s) x := by
  unfold heldReturnShellFrame
  apply return_slice_frame_congr_links
  intro e he
  have h : wilsonShellInterior R (s,e) := held e he
  simp only [dif_pos h]
  exact ⟨rfl,rfl⟩

private theorem repaint_link_norm_eq (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n) (e : Tile a n) :
    ‖(Orient.lift (repaint a X u e) : ℍ[ℝ])-Orient.lift (repaint a Y u e)‖ =
      ‖(Orient.lift (X e) : ℍ[ℝ])-Orient.lift (Y e)‖ := by
  simp only [repaint,Orient.lift_mul]
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Orient.lift_norm,Orient.lift_norm,mul_one,one_mul]

/-- The anchored part of the shell cost uses the ordered return squares
of the held spatial slice and its winding charge at periodic seams. -/
def heldReturnAnchorCost (β : ℝ) (b : Site n)
    (cells : Edge (Site n) → List (List Axis × Axis × Axis))
    (P : WilsonSlicePair a n) (e : Tile a n) : ℝ :=
  β * (returnLinkBudget b cells (chain a fun _ => (P.1,1)) (chain a fun _ => (P.2,1))
    (plane a 0 e.1,e.2.val))^2

/-- Both endpoint returns of this link are recorded in the held slice. -/
def heldLinkReturnAvailable (b : Site n) (R : Finset (PinnedLink N a n)) (s : Fin N)
    (e : Tile a n) : Prop :=
  (∀ l ∈ returnSliceFrameLinks b e.1, (s.succ,l) ∈ R) ∧
  (∀ l ∈ returnSliceFrameLinks b (forward a e.1 e.2), (s.succ,l) ∈ R)

/-- Incomplete returns are charged at the full unit-quaternion
diameter. Complete returns use the smaller of that charge and the
transported plaquette and winding receipts. -/
def heldReturnMemberCost (β : ℝ) (b : Site n)
    (cells : Edge (Site n) → List (List Axis × Axis × Axis))
    (R : Finset (PinnedLink N a n)) (s : Fin N) (w : PairedHistory N a n) (v : PinnedLink N a n) : ℝ := by
  classical
  let u := heldReturnShellFrame b R s ((joinStationaryShell R).symm w).1
  let z := repaintPairedHistory u⁻¹ w
  exact if heldLinkReturnAvailable b R s v.2 then
    min (4*β) (pinnedTemporalMemberCost β z.1 z.2 s.succ v (heldReturnAnchorCost β b cells (w.2 s)))
    else 4*β

set_option maxHeartbeats 1500000 in
/-- All native shells use the same member accounting. The held data give
exactly the criterion for which members can use an ordered return. -/
theorem held_return_shell_mixed_bound (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ {β : ℝ}, 0 ≤ β → ∀ (R : Finset (PinnedLink N a n)),
        (∀ e : Tile a n, (0,e) ∉ R) →
        (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R →
        ∀ (s : Fin N) (w : PairedHistory N a n),
      |selectedShellLogAction β R (heldReturnShellFrame b R s) w| ≤
        pinnedContourMemberSum R (heldReturnMemberCost β b cells R s w)/2 := by
  classical
  obtain ⟨cells,count,pay⟩ := return_slice_link_receipts (a := a) b
  refine ⟨cells,count,?_⟩
  intro β hβ R noParent noVacuum s w
  let U := heldReturnShellFrame b R s
  let u := U ((joinStationaryShell R).symm w).1
  let z := repaintPairedHistory u⁻¹ w
  let P := w.2 s
  have safe : Disjoint R (pinnedDisagreement N z.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,e⟩ hm hd
    have zero := (Finset.mem_filter.mp hd).2.1
    exact noParent e (zero ▸ hm)
  change |pinnedContourLogAction β z.1 z.2 R| ≤ _
  refine (pinned_abs_contour_log_action_le_thermal_budget hβ z.1 z.2 R safe noVacuum).trans ?_
  apply pinned_contour_thermal_budget_from_member_bounds hβ z.1 z.2 R noVacuum
  intro k hk v hv
  have raw : β*‖(Orient.lift (pinnedHistoryLink z.1 z.2 v).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink z.1 z.2 v).2‖^2 ≤ 4*β := by
    have tri := norm_sub_le (Orient.lift (pinnedHistoryLink z.1 z.2 v).1 : ℍ[ℝ])
      (Orient.lift (pinnedHistoryLink z.1 z.2 v).2)
    rw [Orient.lift_norm,Orient.lift_norm,one_add_one_eq_two] at tri
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) tri 2) hβ]
  by_cases available : heldLinkReturnAvailable b R s v.2
  · simp only [heldReturnMemberCost,if_pos available]
    apply le_min raw
    apply pinned_temporal_member_cost_pays_link hβ
    obtain ⟨left,right⟩ := available
    let e := v.2
    have p := pay P e
    have L := held_return_shell_frame_matches b R s w e.1 left
    have H := held_return_shell_frame_matches b R s w (forward a e.1 e.2) right
    change u e.1 = returnSliceFrame b P e.1 at L
    change u (forward a e.1 e.2) = returnSliceFrame b P (forward a e.1 e.2) at H
    have fit : repaint a P.1 u e = repaint a P.1 (returnSliceFrame b P) e := by
      unfold repaint
      rw [L,H]
    change β * ‖(Orient.lift (P.1 e) : ℍ[ℝ])-Orient.lift (repaint a P.2 u⁻¹ e)‖^2 ≤ _
    have same := repaint_link_norm_eq P.1 (repaint a P.2 u⁻¹) u e
    rw [repaint_split,mul_inv_cancel,repaint_one,fit] at same
    rw [← same]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p 2) hβ
  · simpa only [heldReturnMemberCost,if_neg available] using raw

abbrev WilsonShellInteriorLeaf (R : Finset (PinnedLink N a n)) :=
  {v // wilsonShellInterior R v} → SUtwo.El

abbrev WilsonShellExteriorLeaf (R : Finset (PinnedLink N a n)) :=
  Leaf SUtwo a n × ({v // ¬ wilsonShellInterior R v} → SUtwo.El)

def joinSingleShell (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) :
    Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) :=
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : WilsonFreeHistoryLink N a n => SUtwo.El)
    (wilsonShellInterior R)
  (y.1, fun j e => E.symm (x,y.2) (j,e))

theorem join_single_shell_measurable (R : Finset (PinnedLink N a n)) :
    Measurable (fun z : WilsonShellInteriorLeaf R × WilsonShellExteriorLeaf R => joinSingleShell R z.1 z.2) := by
  refine measurable_snd.fst.prodMk ?_
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : WilsonFreeHistoryLink N a n => SUtwo.El)
    (wilsonShellInterior R)
  have hm : Measurable (fun z : WilsonShellInteriorLeaf R × WilsonShellExteriorLeaf R =>
      E.symm (z.1,z.2.2)) := E.symm.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  exact measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun e =>
    (measurable_pi_apply (j,e)).comp hm

/-- Density of one replica's free exterior with its held links fixed.
The parent is still a vacuum draw in the reference measure. -/
def wilsonSingleShellExteriorDensity (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) : ℝ :=
  let w := joinSingleShell R x y
  wilsonHistoryDensity (temporalRow β) w.1 w.2

theorem wilson_single_shell_density_bm {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R) :
    BM (wilsonSingleShellExteriorDensity β R x) :=
  Replica.bm_comp (history_density_joint_bm _ (temporal_row_bm_joint hβ) N)
    ((join_single_shell_measurable R).comp (measurable_const.prodMk measurable_id))

theorem wilson_single_shell_density_pos {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) :
    0 < wilsonSingleShellExteriorDensity β R x y := by
  unfold wilsonSingleShellExteriorDensity wilsonHistoryDensity
  apply Finset.prod_pos
  intro i _
  rw [temporal_row_ground_density]
  unfold rowDensity
  have K := temporal_kernel_bounds (a := a) (n := n) hβ
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  exact div_pos (mul_pos (K.pos.trans_le (K.low _ _)) (G.weight.pos _)) (K.op_pos G.weight _)

def zipShellExterior (R : Finset (PinnedLink N a n))
    (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) : ShellExteriorField R :=
  ((y.1.1,y.2.1),fun v => (y.1.2 v,y.2.2 v))

private theorem zip_shell_exterior_preserving (R : Finset (PinnedLink N a n))
    (ρ : Measure (Leaf SUtwo a n)) [IsProbabilityMeasure ρ] :
    let η := Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar)
    let θ := Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar.prod SUtwo.probHaar)
    MeasurePreserving (zipShellExterior R) ((ρ.prod η).prod (ρ.prod η)) ((ρ.prod ρ).prod θ) := by
  intro η θ
  let O := {v // ¬ wilsonShellInterior R v}
  let Z := MeasurePreserving.id ρ
  let a₀ := measurePreserving_prodAssoc ρ η (ρ.prod η)
  let a₁ := Z.prod (measurePreserving_prodAssoc η ρ η).symm
  let a₂ := Z.prod ((Measure.measurePreserving_swap (μ := η) (ν := ρ)).prod (MeasurePreserving.id η))
  let a₃ := Z.prod (measurePreserving_prodAssoc ρ η η)
  let a₄ := (measurePreserving_prodAssoc ρ ρ (η.prod η)).symm
  let a₅ := (MeasurePreserving.id (ρ.prod ρ)).prod
    (zip_history_leaves_preserving (I := O) SUtwo.probHaar)
  exact a₅.comp (a₄.comp (a₃.comp (a₂.comp (a₁.comp a₀))))

theorem join_shell_replica_projection (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
    let w := joinStationaryShell R (x,zipShellExterior R y)
    (w.1.1,fun j => (w.2 j).1) = joinSingleShell R (fun v => (x v).1) y.1 ∧
    (w.1.2,fun j => (w.2 j).2) = joinSingleShell R (fun v => (x v).2) y.2 := by
  let I := wilsonShellInterior R
  let E := Equiv.piEquivPiSubtypeProd I (fun _ => WilsonPairedLink)
  let F := Equiv.piEquivPiSubtypeProd I (fun _ => SUtwo.El)
  have step (j : Fin N) (e : Tile a n) :
      E.symm (x,(zipShellExterior R y).2) (j,e) =
        (F.symm ((fun v => (x v).1),y.1.2) (j,e),
         F.symm ((fun v => (x v).2),y.2.2) (j,e)) := by
    by_cases h : I (j,e)
    · simp [E,F,Equiv.piEquivPiSubtypeProd_symm_apply,h]
    · simp [E,F,Equiv.piEquivPiSubtypeProd_symm_apply,h,zipShellExterior]
  constructor
  all_goals
    refine Prod.ext ?_ ?_
    · rfl
    · funext j e
      first
      | exact congrArg Prod.fst (step j e)
      | exact congrArg Prod.snd (step j e)

/-- No interaction couples the replicas before the exchange. The
conditional density is the product of two actual one-sheet densities. -/
theorem wilson_shell_exterior_density_factorizes (β : ℝ) (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
    wilsonShellExteriorDensity β R x (zipShellExterior R y) =
      wilsonSingleShellExteriorDensity β R (fun v => (x v).1) y.1 *
      wilsonSingleShellExteriorDensity β R (fun v => (x v).2) y.2 := by
  let w := joinStationaryShell R (x,zipShellExterior R y)
  obtain ⟨l,r⟩ := join_shell_replica_projection R x y
  have node (i : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun j => (w.2 j).1) i,
         Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.2 (fun j => (w.2 j).2) i) := by
    induction i using Fin.cases <;> rfl
  unfold wilsonShellExteriorDensity wilsonSingleShellExteriorDensity
  rw [← l,← r]
  change wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2 = _
  unfold wilsonHistoryDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [node,node]
  rfl

private theorem integral_comp_preserving_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {T : X → Y} (pres : MeasurePreserving T μ ν) {F : Y → ℝ} (fm : Measurable F) :
    (∫ x, F (T x) ∂μ) = ∫ y, F y ∂ν := by
  have m : AEStronglyMeasurable F (μ.map T) := fm.aestronglyMeasurable
  rw [← integral_map pres.measurable.aemeasurable m,pres.map_eq]

/-- Split the actual stationary law at the held reads and expose
the two independent exterior factors before normalizing them. -/
theorem wilson_stationary_pair_path_integral_over_exterior_sheets
    {β : ℝ} (hβ : 0 ≤ β) (R : Finset (PinnedLink N a n))
    (F : PairedHistory N a n → ℝ) (Fb : BM F) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior R v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
    (∫ w,F w ∂wilsonStationaryPairPathLaw β N) =
      ∫ x : ShellInteriorField R, ∫ y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R,
        (wilsonSingleShellExteriorDensity β R (fun v => (x v).1) y.1 *
          wilsonSingleShellExteriorDensity β R (fun v => (x v).2) y.2) *
        F (joinStationaryShell R (x,zipShellExterior R y)) ∂μ.prod μ ∂interior := by
  intro ν ρ interior μ
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let ext := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  let d := fun w : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have b : BM (fun w => d w*F w) := db.mul Fb
  rw [wilson_stationary_pair_path_integral hβ Fb]
  change (∫ p, ∫ q,d (p,q)*F (p,q) ∂Measure.pi (fun _ : Fin N => ν.prod ν) ∂ρ.prod ρ) = _
  rw [← integral_prod _ (b.int (μ := (ρ.prod ρ).prod
    (Measure.pi (fun _ : Fin N => ν.prod ν)))),shell_history_integral R (ρ.prod ρ) _ b]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  let f := fun y : ShellExteriorField R =>
    d (joinStationaryShell R (x,y))*F (joinStationaryShell R (x,y))
  have fm : Measurable f := b.1.comp
    ((joinStationaryShell R).measurable.comp (measurable_const.prodMk measurable_id))
  have zip : MeasurePreserving (zipShellExterior R) (μ.prod μ) ext :=
    zip_shell_exterior_preserving R ρ
  change (∫ y,f y ∂ext) = _
  rw [← integral_comp_preserving_measurable zip fm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change wilsonShellExteriorDensity β R x (zipShellExterior R y) * _ = _
  rw [wilson_shell_exterior_density_factorizes]

theorem wilson_single_shell_integral_pos {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : WilsonShellInteriorLeaf R)
    (μ : Measure (WilsonShellExteriorLeaf R)) [IsProbabilityMeasure μ] :
    0 < ∫ y, wilsonSingleShellExteriorDensity β R x y ∂μ := by
  have pos := wilson_single_shell_density_pos hβ R x
  apply (integral_pos_iff_support_of_nonneg (fun y => (pos y).le)
    (wilson_single_shell_density_bm hβ R x).int).mpr
  have sup : Function.support (wilsonSingleShellExteriorDensity β R x) = Set.univ :=
    Set.eq_univ_of_forall fun y => (pos y).ne'
  rw [sup,measure_univ]
  exact zero_lt_one

theorem normalized_pair_swap_overlap_sq {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] (p q : Y → ℝ) (pb : BM p) (qb : BM q)
    (p0 : ∀ y, 0 ≤ p y) (q0 : ∀ y, 0 ≤ q y)
    (P0 : 0 < ∫ y, p y ∂μ) (Q0 : 0 < ∫ y, q y ∂μ) {γ : ℝ} (γ0 : 0 ≤ γ)
    (pay : γ ≤ ∫ y, min (p y / (∫ z, p z ∂μ)) (q y / (∫ z, q z ∂μ)) ∂μ) :
    γ^2 * ((∫ y, p y ∂μ)*(∫ y, q y ∂μ)) ≤
      ∫ y : Y × Y, min (p y.1*q y.2) (p y.2*q y.1) ∂μ.prod μ := by
  let P := ∫ y, p y ∂μ
  let Q := ∫ y, q y ∂μ
  let k := fun y => min (p y/P) (q y/Q)
  have k0 (y) : 0 ≤ k y := le_min (div_nonneg (p0 y) P0.le) (div_nonneg (q0 y) Q0.le)
  have ki : Integrable k μ := (pb.int.div_const P).inf (qb.int.div_const Q)
  have pp : Integrable (fun y : Y × Y => p y.1*q y.2) (μ.prod μ) := pb.int.mul_prod qb.int
  have qq : Integrable (fun y : Y × Y => p y.2*q y.1) (μ.prod μ) := by
    simpa only [mul_comm] using qb.int.mul_prod pb.int
  have pt (y : Y × Y) : (P*Q)*(k y.1*k y.2) ≤ min (p y.1*q y.2) (p y.2*q y.1) := by
    have left (z : Y) : P*k z ≤ p z := by
      calc
        _ ≤ P*(p z/P) := mul_le_mul_of_nonneg_left (min_le_left _ _) P0.le
        _ = _ := by field_simp [show P ≠ 0 from P0.ne']
    have right (z : Y) : Q*k z ≤ q z := by
      calc
        _ ≤ Q*(q z/Q) := mul_le_mul_of_nonneg_left (min_le_right _ _) Q0.le
        _ = _ := by field_simp [show Q ≠ 0 from Q0.ne']
    apply le_min
    · calc
        _ = (P*k y.1)*(Q*k y.2) := by ring
        _ ≤ _ := mul_le_mul (left _) (right _) (mul_nonneg Q0.le (k0 _)) (p0 _)
    · calc
        _ = (P*k y.2)*(Q*k y.1) := by ring
        _ ≤ _ := mul_le_mul (left _) (right _) (mul_nonneg Q0.le (k0 _)) (p0 _)
  have h := integral_mono ((ki.mul_prod ki).const_mul (P*Q)) (pp.inf qq) pt
  change (∫ y : Y × Y, (P*Q)*(k y.1*k y.2) ∂μ.prod μ) ≤ _ at h
  rw [integral_const_mul,integral_prod_mul k k,← pow_two] at h
  calc
    _ ≤ (P*Q)*(∫ y,k y ∂μ)^2 := by
      rw [mul_comm (γ^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ γ0 pay 2) (mul_nonneg P0.le Q0.le)
    _ ≤ _ := h

/-- On a held interior compare the two single-sheet exterior laws after
aligning the second sheet. Normalize each one by its own partition
integral before measuring their common mass. -/
def WilsonAlignedSingleShellOverlap (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (γ : ℝ) : Prop :=
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  ∀ x, let z := repaintShellInterior R (U x)⁻¹ x
    let p := wilsonSingleShellExteriorDensity β R (fun v => (z v).1)
    let q := wilsonSingleShellExteriorDensity β R (fun v => (z v).2)
    γ ≤ ∫ y, min (p y / (∫ w, p w ∂μ)) (q y / (∫ w, q w ∂μ)) ∂μ

set_option maxHeartbeats 1400000 in
/-- Conditional one-sheet overlap pays the exact framed exchange. The
return mass in the pair is at least the square of the one-sheet fraction. -/
theorem wilson_selected_shell_common_mass_from_single_overlap {β γ : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (γ0 : 0 ≤ γ) (paid : WilsonAlignedSingleShellOverlap β R U γ) :
    WilsonSelectedShellCommonMass β R U (γ^2) := by
  unfold WilsonSelectedShellCommonMass
  intro ν ρ exterior x
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let u := U x
  let z := repaintShellInterior R u⁻¹ x
  let p := wilsonSingleShellExteriorDensity β R (fun v => (z v).1)
  let q := wilsonSingleShellExteriorDensity β R (fun v => (z v).2)
  let J := fun y => repaintShellExterior R u (zipShellExterior R y)
  have JP : MeasurePreserving J (μ.prod μ) exterior :=
    (repaint_shell_exterior_preserving hβ R u).comp (zip_shell_exterior_preserving R ρ)
  let D := wilsonShellExteriorDensity β R x
  let T := exchangeFramedShellExterior R u
  have db : BM D := Replica.bm_comp (history_density_joint_bm _ (direct_pair_row_bm hβ) N)
    ((joinStationaryShell R).measurable.comp (measurable_const.prodMk measurable_id))
  have tm : Measurable T := (framed_shell_exterior_preserving hβ R u).measurable
  have funlaw (y : ShellExteriorField R) :
      D (repaintShellExterior R u y) = wilsonShellExteriorDensity β R z y := by
    change wilsonShellExteriorDensity β R x (repaintShellExterior R u y) = _
    unfold wilsonShellExteriorDensity
    have ex : repaintShellInterior R u z = x := repaint_shell_interior_inv R u x
    have gl : joinStationaryShell R (x,repaintShellExterior R u y) =
        repaintPairedHistory u (joinStationaryShell R (z,y)) := by
      rw [← join_stationary_shell_repaint,ex]
    rw [gl]
    exact pinned_strip_repaint_density hβ u _ _
  have law₁ (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      D (J y) = p y.1*q y.2 :=
    (funlaw _).trans (wilson_shell_exterior_density_factorizes β R z y)
  have law₂ (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) :
      D (T (J y)) = p y.2*q y.1 := by
    have h (v : ShellExteriorField R) := repaint_shell_exterior_inv R u⁻¹ v
    simp only [inv_inv] at h
    change D (repaintShellExterior R u
      (swapShellExterior R (repaintShellExterior R u⁻¹ (repaintShellExterior R u (zipShellExterior R y))))) = _
    rw [h,funlaw]
    exact wilson_shell_exterior_density_factorizes β R z y.swap
  change γ^2*(∫ y, D y ∂exterior) ≤ ∫ y, min (D y) (D (T y)) ∂exterior
  rw [← integral_comp_preserving_measurable JP db.1,
    ← integral_comp_preserving_measurable JP (F := fun y => min (D y) (D (T y)))
      (db.1.min (db.1.comp tm))]
  simp_rw [law₁,law₂]
  rw [integral_prod_mul p q]
  exact normalized_pair_swap_overlap_sq p q (wilson_single_shell_density_bm hβ R _)
    (wilson_single_shell_density_bm hβ R _) (fun y => (wilson_single_shell_density_pos hβ R _ y).le)
    (fun y => (wilson_single_shell_density_pos hβ R _ y).le)
    (wilson_single_shell_integral_pos hβ R _ μ) (wilson_single_shell_integral_pos hβ R _ μ) γ0 (paid x)


/-- The cross-ratio of two single-sheet exterior densities is exactly
one straddling charge. Partition functions cancel, so one completion
may be used as the reference when comparing the likelihood at another. -/
theorem wilson_single_exterior_cross_ratio {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : ShellInteriorField R) (y z : WilsonShellExteriorLeaf R) :
    let p := wilsonSingleShellExteriorDensity β R (fun v => (x v).1)
    let q := wilsonSingleShellExteriorDensity β R (fun v => (x v).2)
    let w := joinStationaryShell R (x,zipShellExterior R (y,z))
    (q y / p y) / (q z / p z) = Real.exp (-pinnedContourLogAction β w.1 w.2 R) := by
  intro p q w
  have h := wilson_shell_exterior_swap_likelihood hβ R noParent x (zipShellExterior R (y,z))
  change wilsonShellExteriorDensity β R x (zipShellExterior R (z,y)) =
    Real.exp (-pinnedContourLogAction β w.1 w.2 R) *
      wilsonShellExteriorDensity β R x (zipShellExterior R (y,z)) at h
  rw [wilson_shell_exterior_density_factorizes,wilson_shell_exterior_density_factorizes] at h
  change p z*q y = Real.exp (-pinnedContourLogAction β w.1 w.2 R)*(p y*q z) at h
  have py : p y ≠ 0 := (wilson_single_shell_density_pos hβ R _ y).ne'
  have pz : p z ≠ 0 := (wilson_single_shell_density_pos hβ R _ z).ne'
  have qz : q z ≠ 0 := (wilson_single_shell_density_pos hβ R _ z).ne'
  calc
    _ = (p z*q y)/(p y*q z) := by field_simp
    _ = _ := by rw [h,mul_div_cancel_right₀ _ (mul_ne_zero py qz)]


/-- With independently selected frames the physical rate can be
obtained from one-sheet overlap. A fraction γ at a held shell
provides the paired loss γ² at its native tick. -/
theorem wilson_vacuum_correlation_physical_from_single_overlap {β D γ τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (clock : m*τ ≤ γ^2) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (∀ r < N, WilsonAlignedSingleShellOverlap β (pinnedStencilShell i S r) (U r) γ) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i U Um pays ν h P
  have γsq : γ^2 ≤ 1 := by
    have b := pow_le_pow_left₀ γ0 γ1 2
    simpa using b
  exact wilson_vacuum_correlation_physical_from_selected_overlap hβ D0 γsq clock N f fb osc inv
    S localRead U Um (fun r hr => wilson_selected_shell_common_mass_from_single_overlap hβ _ _ γ0 (pays r hr))


private def heldContourChordBill (β : ℝ) (R : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) : ℝ :=
  4*pinnedContourMemberSum R (fun v => if v ∈ R then
    β*‖(Orient.lift (pinnedHistoryLink w.1 w.2 v).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink w.1 w.2 v).2‖ else 0)

private theorem continuous_held_contour_chord_bill (β : ℝ) (R : Finset (PinnedLink N a n)) :
    Continuous (heldContourChordBill β R) := by
  unfold heldContourChordBill
  apply Continuous.const_mul
  apply continuous_pinned_contour_member_sum
  rintro ⟨t,e⟩
  by_cases hm : (t,e) ∈ R
  · simp only [if_pos hm]
    have node : Continuous (fun w : PairedHistory N a n =>
        Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 t) := by
      induction t using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    have lc : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    exact (((lc.comp ((continuous_apply e).comp node.fst)).sub
      (lc.comp ((continuous_apply e).comp node.snd))).norm).const_mul β
  · simp only [if_neg hm]
    exact continuous_const

/-- The framed charge bound reads only the held plaquette members.
Exterior variables have already been bounded by their unit diameter. -/
def selectedHeldContourChordBill (β : ℝ) (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (w : PairedHistory N a n) : ℝ :=
  heldContourChordBill β R (repaintPairedHistory (U ((joinStationaryShell R).symm w).1)⁻¹ w)

theorem selected_shell_log_action_le_held_chord_bill {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (w : PairedHistory N a n) :
    |selectedShellLogAction β R U w| ≤ selectedHeldContourChordBill β R U w := by
  classical
  let z := repaintPairedHistory (U ((joinStationaryShell R).symm w).1)⁻¹ w
  have safe : Disjoint R (pinnedDisagreement N z.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,e⟩ hm hd
    have zero := (Finset.mem_filter.mp hd).2.1
    exact noParent e (zero ▸ hm)
  exact (pinned_abs_contour_log_action_le_thermal_budget hβ z.1 z.2 R safe noVacuum).trans
    (pinned_contour_thermal_budget_from_held_chords hβ z.1 z.2 R noVacuum)

set_option maxHeartbeats 1200000 in
/-- A surviving-mass mean of the held chord bill suffices to fund the
next shell. The mean is with respect to the original paired vacuum
law multiplied by the actual preceding survival factors. -/
private theorem selected_stencil_held_mean_pays_tick {β C : ℝ} (hβ : 0 ≤ β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (Um : ∀ r, Measurable (U r)) (r : ℕ) (past : r < i.val) (future : i.val+r < N)
    (mean : let B := selectedStencilCharge β i S U
      let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
      (∫ w, contourSurvival B r w *
        selectedHeldContourChordBill β (pinnedStencilShell i S r) (U r) w ∂law) ≤
        C*(∫ w, contourSurvival B r w ∂law)) :
    let B := selectedStencilCharge β i S U
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    Real.exp (-C)*(∫ w, contourSurvival B r w ∂law) ≤
      ∫ w, contourSurvival B r w * Real.exp (-B r w) ∂law := by
  intro B law
  let _ : IsProbabilityMeasure law := wilson_stationary_pair_path_probability hβ N
  let R := pinnedStencilShell i S r
  let D := selectedHeldContourChordBill β R (U r)
  let W := contourSurvival B r
  let L := fun w => Real.exp (-B r w)
  have b0 (j) (w : PairedHistory N a n) : 0 ≤ B j w := odds_charge_nonneg _
  have bm (j) : BM (B j) := selected_stencil_charge_bm hβ i S U Um j
  have term0 (j) (w : PairedHistory N a n) : 0 ≤ 1-Real.exp (-B j w) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 j w)))
  have w0 (w) : 0 ≤ W w := Finset.prod_nonneg fun j _ => term0 j w
  have wb : BM W := by
    refine ⟨Finset.measurable_prod _ (fun j _ => measurable_const.sub (bm j).1.neg.exp),1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one (fun j _ => term0 j w) (fun _ _ => sub_le_self _ (Real.exp_pos _).le)
  have db : BM D := bm_of_selected_shell_frame R (U r) (Um r) _ (continuous_held_contour_chord_bill β R)
  have noParent := stencil_shell_no_parent i S r past
  have paid (w : PairedHistory N a n) : |selectedShellLogAction β R (U r) w| ≤ D w :=
    selected_shell_log_action_le_held_chord_bill hβ R (U r) noParent
      (pinned_stencil_shell_parent_and_vacuum i S past future w.1).2 w
  have eb : BM (fun w => Real.exp (-D w)) := by
    refine ⟨db.1.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((abs_nonneg _).trans (paid w)))
  have lb : BM L := by
    refine ⟨(bm r).1.neg.exp,1,fun w => ?_⟩
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b0 r w))
  have budget := contour_paid_mass_from_mean (μ := law) wb db w0 mean
  refine budget.trans (integral_mono ((wb.mul eb).int (μ := law)) (wb.mul lb).int fun w => ?_)
  apply mul_le_mul_of_nonneg_left _ (w0 w)
  change _ ≤ Real.exp (-oddsCharge (selectedShellLogAction β R (U r) w))
  rw [exp_neg_odds_charge]
  exact (Real.exp_le_exp.mpr (neg_le_neg (paid w))).trans (by linarith only [abs_contourOdds_le (selectedShellLogAction β R (U r) w)])


/-- A bound on the held-collar mean after earlier loss gives the physical
rate. This uses the surviving interiors in the actual vacuum law. -/
theorem wilson_vacuum_correlation_physical_from_held_chord_mean {β D C τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (C0 : 0 ≤ C) (clock : m*τ ≤ Real.exp (-C)) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    ∀ (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n),
    (∀ r, Measurable (U r)) →
    (let B := selectedStencilCharge β i S U
     let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
     ∀ r < N, (∫ w, contourSurvival B r w *
          selectedHeldContourChordBill β (pinnedStencilShell i S r) (U r) w ∂law) ≤
        C*(∫ w, contourSurvival B r w ∂law)) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i U Um mean ν h P
  exact wilson_vacuum_correlation_physical_from_selected_paid_mass hβ D0
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr C0)) clock N f fb osc inv S localRead U Um
      (fun r hr => selected_stencil_held_mean_pays_tick hβ i S U Um r (show r < i.val from hr)
        (show i.val+r < N+N from Nat.add_lt_add_left hr N) (mean r hr))


/-- The inner side of the straddling interactions. Other held links
can affect the interior partition weight but cancel in the normalized
law on the exterior. -/
def pinnedHeldCollar (R : Finset (PinnedLink N a n)) : Finset (PinnedLink N a n) :=
  ((pinnedCutInteractions R).biUnion pinnedInteractionSupport) ∩ R

private theorem join_stationary_shell_reads_held (R : Finset (PinnedLink N a n))
    (x : ShellInteriorField R) (y : ShellExteriorField R)
    (j : Fin N) (e : Tile a n) (h : (j.succ,e) ∈ R) :
    let w := joinStationaryShell R (x,y)
    pinnedHistoryLink w.1 w.2 (j.succ,e) = x ⟨(j,e),h⟩ := by
  intro w
  have m : wilsonShellInterior R (j,e) := h
  change ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => WilsonPairedLink)).symm
    (x,y.2)) (j,e) = x ⟨(j,e),m⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos m]

private theorem held_zero_bill_of_matched_collar {β : ℝ}
    (R : Finset (PinnedLink N a n)) (w : PairedHistory N a n)
    (heq : ∀ v ∈ pinnedHeldCollar R, (pinnedHistoryLink w.1 w.2 v).1 =
      (pinnedHistoryLink w.1 w.2 v).2) : heldContourChordBill β R w = 0 := by
  classical
  unfold heldContourChordBill
  apply mul_eq_zero.mpr
  right
  apply pinned_contour_member_sum_zero
  intro k hk v hv
  by_cases hm : v ∈ R
  · have h := heq v (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k,hk,hv⟩,hm⟩)
    simp [hm,h]
  · simp [hm]

/-- Exact boundary Markov property. Two held records that agree on the
interior members of the straddling plaquettes induce the same normalized
one-sheet exterior density. Interior links away from that collar can
differ arbitrarily. -/
theorem wilson_single_shell_normalized_eq_of_held_collar {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (x x' : WilsonShellInteriorLeaf R)
    (agree : ∀ v, (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar R → x v = x' v)
    (y : WilsonShellExteriorLeaf R) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
    let p := wilsonSingleShellExteriorDensity β R x
    let q := wilsonSingleShellExteriorDensity β R x'
    p y / (∫ z,p z ∂μ) = q y / (∫ z,q z ∂μ) := by
  classical
  intro ν ρ μ p q
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let X : ShellInteriorField R := fun v => (x v,x' v)
  have rel (z : WilsonShellExteriorLeaf R) : (q z/p z)/(q y/p y) = 1 := by
    let w := joinStationaryShell R (X,zipShellExterior R (z,y))
    have eq (v) (hv : v ∈ pinnedHeldCollar R) :
        (pinnedHistoryLink w.1 w.2 v).1 = (pinnedHistoryLink w.1 w.2 v).2 := by
      rcases v with ⟨t,e⟩
      have H := (Finset.mem_inter.mp hv).2
      induction t using Fin.cases with
      | zero => exact False.elim (noParent e H)
      | succ j =>
        have h := join_stationary_shell_reads_held R X (zipShellExterior R (z,y)) j e H
        change pinnedHistoryLink w.1 w.2 (j.succ,e) = _ at h
        rw [h]
        exact agree ⟨(j,e),H⟩ hv
    have safe : Disjoint R (pinnedDisagreement N w.1) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨t,e⟩ hm hd
      exact noParent e ((Finset.mem_filter.mp hd).2.1 ▸ hm)
    have bound :=
      (pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 R safe noVacuum).trans
        (pinned_contour_thermal_budget_from_held_chords hβ w.1 w.2 R noVacuum)
    change |pinnedContourLogAction β w.1 w.2 R| ≤ heldContourChordBill β R w at bound
    rw [held_zero_bill_of_matched_collar R w eq, abs_nonpos_iff] at bound
    have h := wilson_single_exterior_cross_ratio hβ R noParent X z y
    change (q z/p z)/(q y/p y) = Real.exp (-pinnedContourLogAction β w.1 w.2 R) at h
    rw [bound,neg_zero,Real.exp_zero] at h
    exact h
  let c := q y/p y
  have qeq (z : WilsonShellExteriorLeaf R) : q z = c*p z := by
    have hz : 0 < p z := wilson_single_shell_density_pos hβ R x z
    have cy : 0 < c := div_pos (wilson_single_shell_density_pos hβ R x' y)
      (wilson_single_shell_density_pos hβ R x y)
    have e := (div_eq_iff cy.ne').mp (rel z)
    have e' := (div_eq_iff hz.ne').mp e
    simpa using e'
  have int : (∫ z, q z ∂μ) = c*(∫ z, p z ∂μ) := by simp_rw [qeq,integral_const_mul]
  rw [int,qeq y]
  have cy : 0 < c := div_pos (wilson_single_shell_density_pos hβ R x' y)
    (wilson_single_shell_density_pos hβ R x y)
  exact (mul_div_mul_left _ _ cy.ne').symm


/-- A bound on the oscillation of the relative exterior action gives
a sharp one-sided comparison after each sheet is normalized separately.
Its exponent is the single cross-ratio charge. -/
theorem wilson_single_shell_normalized_lower {β C : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (x : ShellInteriorField R)
    (bound : ∀ y z : WilsonShellExteriorLeaf R,
      let w := joinStationaryShell R (x,zipShellExterior R (y,z))
      pinnedContourLogAction β w.1 w.2 R ≤ C)
    (y : WilsonShellExteriorLeaf R) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
    let p := wilsonSingleShellExteriorDensity β R (fun v => (x v).1)
    let q := wilsonSingleShellExteriorDensity β R (fun v => (x v).2)
    Real.exp (-C) * (p y / (∫ z,p z ∂μ)) ≤ q y / (∫ z,q z ∂μ) := by
  intro ν ρ μ p q
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  have p0 := wilson_single_shell_density_pos hβ R (fun v => (x v).1)
  have q0 := wilson_single_shell_density_pos hβ R (fun v => (x v).2)
  have pi : Integrable p μ := (wilson_single_shell_density_bm hβ R _).int
  have qi : Integrable q μ := (wilson_single_shell_density_bm hβ R _).int
  have tick (z) : (Real.exp (-C)*p y)*q z ≤ (q y)*p z := by
    let w := joinStationaryShell R (x,zipShellExterior R (y,z))
    have he := wilson_single_exterior_cross_ratio hβ R noParent x y z
    change (q y/p y)/(q z/p z) = Real.exp (-pinnedContourLogAction β w.1 w.2 R) at he
    have a := Real.exp_le_exp.mpr (neg_le_neg (bound y z))
    rw [← he] at a
    have b := (le_div_iff₀ (div_pos (q0 z) (p0 z))).mp a
    have c := (le_div_iff₀ (p0 y)).mp b
    have d := mul_le_mul_of_nonneg_right c (p0 z).le
    change Real.exp (-C)*(q z/p z)*p y*p z ≤ q y*p z at d
    calc
      _ = (Real.exp (-C)*p y)*((q z/p z)*p z) := by rw [div_mul_cancel₀ _ (p0 z).ne']
      _ = _ := by ring
      _ ≤ _ := d
  have e := integral_mono (qi.const_mul (Real.exp (-C)*p y)) (pi.const_mul (q y)) tick
  change (∫ z, (Real.exp (-C)*p y)*q z ∂μ) ≤ ∫ z, (q y)*p z ∂μ at e
  rw [integral_const_mul,integral_const_mul] at e
  have pp : 0 < ∫ z, p z ∂μ := wilson_single_shell_integral_pos hβ R _ μ
  have qq : 0 < ∫ z, q z ∂μ := wilson_single_shell_integral_pos hβ R _ μ
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ pp qq).mpr e


/-- A rooted forest of actual held links, allowing each parent link
to come from whichever held time slice contains it. -/
structure HeldShellForest (R : Finset (PinnedLink N a n)) where
  depth : Row a n → ℕ
  parent : Row a n → Row a n
  link : Row a n → WilsonFreeHistoryLink N a n
  forwardRead : Row a n → Bool
  held : ∀ x, depth x ≠ 0 → wilsonShellInterior R (link x)
  parent_lt : ∀ x, depth x ≠ 0 → depth (parent x) < depth x
  endpoints : ∀ x, depth x ≠ 0 →
    let e := (link x).2
    if forwardRead x then parent x = e.1 ∧ x = forward a e.1 e.2
    else parent x = forward a e.1 e.2 ∧ x = e.1

namespace HeldShellForest

variable {R : Finset (PinnedLink N a n)}

def transport (F : HeldShellForest R) (x : ShellInteriorField R) (v : Row a n) : WilsonPairedLink :=
  if h : F.depth v = 0 then 1
  else
    let p := x ⟨F.link v,F.held v h⟩
    F.transport x (F.parent v) * (if F.forwardRead v then p else p⁻¹)
termination_by F.depth v
decreasing_by exact F.parent_lt v h

/-- The root reached by the actual decreasing forest path. -/
def rootVertex (F : HeldShellForest R) (v : Row a n) : Row a n :=
  if _h : F.depth v = 0 then v else F.rootVertex (F.parent v)
termination_by F.depth v
decreasing_by exact F.parent_lt v _h

theorem transport_parent (F : HeldShellForest R) (x : ShellInteriorField R) (v : Row a n)
    (h : F.depth v ≠ 0) :
    F.transport x v =
      F.transport x (F.parent v) *
        (if F.forwardRead v then x ⟨F.link v,F.held v h⟩ else (x ⟨F.link v,F.held v h⟩)⁻¹) := by
  rw [transport]
  simp only [dif_neg h]

/-- The relative frame aligns the two transports from the same root. -/
def frame (F : HeldShellForest R) (x : ShellInteriorField R) : Thread SUtwo a n :=
  fun v => (F.transport x v).2⁻¹ * (F.transport x v).1

theorem continuous_transport (F : HeldShellForest R) (v : Row a n) :
    Continuous (fun x : ShellInteriorField R => F.transport x v) := by
  induction h : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : F.depth v = 0
    · have ev (x) : F.transport x v = 1 := by rw [transport,dif_pos hv]
      simp_rw [ev]
      exact continuous_const
    · have prev : Continuous (fun x : ShellInteriorField R => F.transport x (F.parent v)) :=
        ih _ (h ▸ F.parent_lt v hv) _ rfl
      simp_rw [transport_parent F _ v hv]
      apply prev.mul
      cases b : F.forwardRead v
      · simp only [Bool.false_eq_true, if_false]
        have cc : Continuous (fun x : ShellInteriorField R => x ⟨F.link v,F.held v hv⟩) :=
          continuous_apply _
        exact cc.inv
      · simpa only [b, if_true] using
          (continuous_apply (⟨F.link v,F.held v hv⟩ : {v // wilsonShellInterior R v}))

theorem continuous_frame (F : HeldShellForest R) : Continuous F.frame := by
  apply continuous_pi
  intro v
  exact (F.continuous_transport v).snd.inv.mul (F.continuous_transport v).fst

/-- Read a held link in the based transports of each sheet. For a
non-tree link this is the based return obtained by adjoining that link
to the two tree paths. -/
def basedLink (F : HeldShellForest R) (x : ShellInteriorField R)
    (v : {v // wilsonShellInterior R v}) : WilsonPairedLink :=
  let e := v.1.2
  let a₀ := F.transport x e.1
  let a₁ := F.transport x (forward a e.1 e.2)
  a₀ * x v * a₁⁻¹

/-- Tree links have identical based values, in fact the identity in
each sheet. They contribute zero to the contour cost. -/
theorem based_link_parent (F : HeldShellForest R) (x : ShellInteriorField R) (v : Row a n)
    (hv : F.depth v ≠ 0) : F.basedLink x ⟨F.link v,F.held v hv⟩ = 1 := by
  have e := F.endpoints v hv
  dsimp only at e
  unfold basedLink
  dsimp only
  cases h : F.forwardRead v
  · simp only [h,Bool.false_eq_true,if_false] at e
    have l := congrArg (F.transport x) e.2
    have r := congrArg (F.transport x) e.1
    rw [← l,← r,transport_parent F x v hv]
    simp only [h,Bool.false_eq_true,if_false]
    group
  · simp only [h,if_true] at e
    have l := congrArg (F.transport x) e.1
    have r := congrArg (F.transport x) e.2
    rw [← l,← r,transport_parent F x v hv]
    simp only [h,if_true]
    group

/-- On every held link the framed chord is exactly the discrepancy of
the two based returns. This equality also covers links crossing the
periodic seam. -/
theorem framed_held_link_eq_based (F : HeldShellForest R) (x : ShellInteriorField R)
    (v : {v // wilsonShellInterior R v}) :
    ‖(Orient.lift (repaintPairedLink (F.frame x)⁻¹ v.1.2 (x v)).1 : ℍ[ℝ]) -
      Orient.lift (repaintPairedLink (F.frame x)⁻¹ v.1.2 (x v)).2‖ =
      ‖(Orient.lift (F.basedLink x v).1 : ℍ[ℝ]) - Orient.lift (F.basedLink x v).2‖ := by
  let e := v.1.2
  let s := F.transport x e.1
  let t := F.transport x (forward a e.1 e.2)
  have h :
      (repaintPairedLink (F.frame x)⁻¹ e (x v)).2 =
        s.1⁻¹*(s.2*(x v).2*t.2⁻¹)*t.1 := by
    change ((s.2⁻¹*s.1)⁻¹)*(x v).2*((t.2⁻¹*t.1)⁻¹)⁻¹ = _
    group
  change ‖(Orient.lift (x v).1 : ℍ[ℝ]) - Orient.lift (repaintPairedLink (F.frame x)⁻¹ e (x v)).2‖ =
    ‖(Orient.lift (s.1*(x v).1*t.1⁻¹) : ℍ[ℝ]) - Orient.lift (s.2*(x v).2*t.2⁻¹)‖
  rw [h]
  let A := (Orient.lift (x v).1 : ℍ[ℝ])
  let B := (Orient.lift (s.2*(x v).2*t.2⁻¹) : ℍ[ℝ])
  let L := (Orient.lift s.1 : ℍ[ℝ])
  let K := (Orient.lift t.1 : ℍ[ℝ])
  have L1 : ‖L‖ = 1 := Orient.lift_norm _
  have K1 : ‖K‖ = 1 := Orient.lift_norm _
  have invK : ‖star K‖ = 1 := by rw [_root_.norm_star,K1]
  have invL : star L * L = 1 := by
    change star (Orient.lift s.1 : ℍ[ℝ]) * (Orient.lift s.1 : ℍ[ℝ]) = 1
    rw [← Orient.lift_inv,← Orient.lift_mul,inv_mul_cancel,Orient.lift_one]
  have cancelK : star K * K = 1 := by
    change star (Orient.lift t.1 : ℍ[ℝ]) * (Orient.lift t.1 : ℍ[ℝ]) = 1
    rw [← Orient.lift_inv,← Orient.lift_mul,inv_mul_cancel,Orient.lift_one]
  change ‖A-(Orient.lift (s.1⁻¹*(s.2*(x v).2*t.2⁻¹)*t.1) : ℍ[ℝ])‖ =
    ‖(Orient.lift (s.1*(x v).1*t.1⁻¹) : ℍ[ℝ])-B‖
  have hB : (Orient.lift (s.2*(x v).2*t.2⁻¹) : ℍ[ℝ]) = B := rfl
  have hh : (Orient.lift (s.1⁻¹*(s.2*(x v).2*t.2⁻¹)*t.1) : ℍ[ℝ]) = star L*B*K := by
    rw [Orient.lift_mul,Orient.lift_mul,Orient.lift_inv,hB]
  have hA : (Orient.lift (s.1*(x v).1*t.1⁻¹) : ℍ[ℝ]) = L*A*star K := by
    rw [Orient.lift_mul,Orient.lift_mul,Orient.lift_inv]
  rw [hh,hA]
  have eq : star L * (L*A*star K-B) * K = A-star L*B*K := by
    rw [mul_sub,sub_mul, ← mul_assoc (star L) (L*A) (star K)]
    rw [← mul_assoc (star L) L A,invL,one_mul,mul_assoc A (star K) K,cancelK,mul_one]
  rw [← eq,norm_mul,norm_mul,_root_.norm_star,L1,K1,one_mul,mul_one]

end HeldShellForest


/-- The row graph retains an actual recorded occurrence as
evidence for each spatial adjacency. -/
def heldShellAddressGraph (C : Finset (PinnedLink N a n)) : SimpleGraph (Row a n) where
  Adj v w := v ≠ w ∧ ∃ l : WilsonFreeHistoryLink N a n,
    (l.1.succ,l.2) ∈ C ∧
      ((v = l.2.1 ∧ w = forward a l.2.1 l.2.2) ∨
       (w = l.2.1 ∧ v = forward a l.2.1 l.2.2))
  symm := ⟨by
    intro v w
    rintro ⟨ne,l,hm,h⟩
    exact ⟨ne.symm,l,hm,h.symm⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

/-- The rooted shell forest can use a prescribed set of recorded
held addresses. In particular it can include held temporal routes
along with the crossing collar. -/
theorem held_shell_forest_on_with_depth_bound (R C : Finset (PinnedLink N a n))
    (held : C ⊆ R) (hN : 0 < N) :
    ∃ F : HeldShellForest R,
      (∀ v, F.depth v ≠ 0 → ((F.link v).1.succ,(F.link v).2) ∈ C) ∧
      (∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ C →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) ∧
      (∀ v, F.depth v ≤ (C).card) := by
  classical
  let G := heldShellAddressGraph C
  let root (v : Row a n) :=
    (G.connectedComponentMk v).nonempty_supp.choose
  let depth (v : Row a n) := G.dist v (root v)
  have root_eq {v w : Row a n} (h : G.Adj v w) : root v = root w := by
    exact congrArg (fun c : G.ConnectedComponent => c.nonempty_supp.choose)
      (SimpleGraph.ConnectedComponent.sound h.reachable)
  let Witness := Row a n × WilsonFreeHistoryLink N a n × Bool
  let good (v : Row a n) (z : Witness) :=
    depth z.1 < depth v ∧ (z.2.1.1.succ,z.2.1.2) ∈ C ∧
    (if z.2.2 then z.1 = z.2.1.2.1 ∧ v = forward a z.2.1.2.1 z.2.1.2.2
       else z.1 = forward a z.2.1.2.1 z.2.1.2.2 ∧ v = z.2.1.2.1)
  have step (v : Row a n) (hv : depth v ≠ 0) : ∃ z, good v z := by
    obtain ⟨w,len⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hv
    have nonnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by
      rw [len]
      exact Nat.pos_of_ne_zero hv)
    have edge := w.adj_snd nonnil
    have dr : depth w.snd < depth v := by
      have b := SimpleGraph.dist_le w.tail
      have l := w.length_tail_add_one nonnil
      change G.dist w.snd (root w.snd) < G.dist v (root v)
      rw [← root_eq edge]
      omega
    obtain ⟨_,l,hl,e|e⟩ := edge
    · exact ⟨(w.snd,l,false),dr,hl,e.2,e.1⟩
    · exact ⟨(w.snd,l,true),dr,hl,e.1,e.2⟩
  let d : Flat a := ⟨a+1,by fin_cases a <;> decide⟩
  let fallback : WilsonFreeHistoryLink N a n := (⟨0,hN⟩,(0,d))
  let z (v : Row a n) : Witness := if hv : depth v = 0 then (v,fallback,true)
    else (step v hv).choose
  have zgood (v : Row a n) (h : depth v ≠ 0) : good v (z v) := by
    simpa only [z,dif_neg h] using (step v h).choose_spec
  let F : HeldShellForest R := {
    depth := depth
    parent := fun v => (z v).1
    link := fun v => (z v).2.1
    forwardRead := fun v => (z v).2.2
    held := fun v hv => held (zgood v hv).2.1
    parent_lt := fun v hv => (zgood v hv).1
    endpoints := fun v hv => (zgood v hv).2.2
  }
  have rootReach (v : Row a n) : G.Reachable v (root v) := by
    have h := (G.connectedComponentMk v).nonempty_supp.choose_spec
    exact SimpleGraph.ConnectedComponent.exact h |>.symm
  have allRoot (v : Row a n) : F.rootVertex v = root v := by
    induction h : depth v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hv : depth v = 0
      · have veq := (rootReach v).dist_eq_zero_iff.mp hv
        rw [HeldShellForest.rootVertex,dif_pos (show F.depth v = 0 from hv)]
        exact veq
      · have adj : G.Adj v (F.parent v) := by
          have good := zgood v hv
          have e := good.2.2
          have ne : v ≠ F.parent v := fun h => (ne_of_lt good.1) (congrArg depth h.symm)
          refine ⟨ne,(z v).2.1,good.2.1,?_⟩
          cases hb : (z v).2.2
          · simp only [hb,Bool.false_eq_true,if_false] at e
            exact .inl ⟨e.2,e.1⟩
          · simp only [hb,if_true] at e
            exact .inr ⟨e.1,e.2⟩
        rw [HeldShellForest.rootVertex,dif_neg (show F.depth v ≠ 0 from hv)]
        rw [ih _ (h ▸ F.parent_lt v hv) _ rfl,root_eq adj]
  refine ⟨F,(fun v hv => (zgood v hv).2.1),?_,?_⟩
  · intro l hm
    rw [allRoot,allRoot]
    by_cases h : l.2.1 = forward a l.2.1 l.2.2
    · rw [← h]
    · exact root_eq ⟨h,l,hm,.inl ⟨rfl,rfl⟩⟩
  · let edge := fun v : PinnedLink N a n => Sym2.mk v.2.1 (forward a v.2.1 v.2.2)
    have sub : G.edgeFinset ⊆ (C).image edge := by
      intro z
      refine Sym2.inductionOn z (fun u v hz => ?_)
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at hz
      obtain ⟨_,l,hm,h|h⟩ := hz
      · exact Finset.mem_image.mpr ⟨(l.1.succ,l.2),hm,by simp [edge,h.1,h.2]⟩
      · refine Finset.mem_image.mpr ⟨(l.1.succ,l.2),hm,?_⟩
        change Sym2.mk l.2.1 (forward a l.2.1 l.2.2) = Sym2.mk u v
        rw [h.1,h.2,Sym2.eq_swap]
    intro v
    obtain ⟨w,path,len⟩ := (rootReach v).exists_path_of_dist
    change G.dist v (root v) ≤ (C).card
    rw [← len]
    exact path.isTrail.length_le_card_edgeFinset.trans
      ((Finset.card_le_card sub).trans Finset.card_image_le)

/-- The native held collar provides the prescribed addresses. -/
theorem held_shell_forest_exists_with_depth_bound (R : Finset (PinnedLink N a n)) (hN : 0 < N) :
    ∃ F : HeldShellForest R,
      (∀ v, F.depth v ≠ 0 → ((F.link v).1.succ,(F.link v).2) ∈ pinnedHeldCollar R) ∧
      (∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ pinnedHeldCollar R →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) ∧
      (∀ v, F.depth v ≤ (pinnedHeldCollar R).card) :=
  held_shell_forest_on_with_depth_bound R (pinnedHeldCollar R)
    (fun _ hm => (Finset.mem_inter.mp hm).2) hN

theorem held_shell_forest_exists (R : Finset (PinnedLink N a n)) (hN : 0 < N) :
    ∃ F : HeldShellForest R,
      (∀ v, F.depth v ≠ 0 → ((F.link v).1.succ,(F.link v).2) ∈ pinnedHeldCollar R) ∧
      (∀ l : WilsonFreeHistoryLink N a n, (l.1.succ,l.2) ∈ pinnedHeldCollar R →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) := by
  obtain ⟨F,held,roots,_⟩ := held_shell_forest_exists_with_depth_bound R hN
  exact ⟨F,held,roots⟩

/-- The retained cost is the discrepancy of the two based returns
on the held side of each straddling plaquette. Tree links have zero
cost, and every remaining link has its original multiplicity. -/
def heldShellBasedReturnBill (β : ℝ) (R : Finset (PinnedLink N a n))
    (F : HeldShellForest R) (x : ShellInteriorField R) : ℝ :=
  4*pinnedContourMemberSum R (fun v => Fin.cases (fun _ => 0)
    (fun j e => if hm : wilsonShellInterior R (j,e) then
      β*‖(Orient.lift (F.basedLink x ⟨(j,e),hm⟩).1 : ℍ[ℝ]) -
        Orient.lift (F.basedLink x ⟨(j,e),hm⟩).2‖ else 0) v.1 v.2)

theorem held_shell_framed_occurrence_chord (R : Finset (PinnedLink N a n))
    (F : HeldShellForest R) (x : ShellInteriorField R) (y : ShellExteriorField R)
    (v : {v // wilsonShellInterior R v}) :
    let w := repaintPairedHistory (F.frame x)⁻¹ (joinStationaryShell R (x,y))
    pinnedExchangeChord w.1 w.2 (v.1.1.succ,v.1.2) =
      ‖(Orient.lift (F.basedLink x v).1 : ℍ[ℝ]) - Orient.lift (F.basedLink x v).2‖ := by
  rcases v with ⟨⟨j,e⟩,h⟩
  intro w
  unfold pinnedExchangeChord
  rw [norm_sub_rev,repaint_paired_history_link,join_stationary_shell_reads_held R x y j e h]
  exact F.framed_held_link_eq_based x ⟨(j,e),h⟩

theorem held_shell_bill_eq_based_return (β : ℝ) (R : Finset (PinnedLink N a n))
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (F : HeldShellForest R) (x : ShellInteriorField R) (y : ShellExteriorField R) :
    selectedHeldContourChordBill β R F.frame (joinStationaryShell R (x,y)) =
      heldShellBasedReturnBill β R F x := by
  unfold selectedHeldContourChordBill heldContourChordBill heldShellBasedReturnBill
  rw [(joinStationaryShell R).symm_apply_apply]
  apply congrArg (fun c => 4*pinnedContourMemberSum R c)
  funext v
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => simp [noParent e]
  | succ j =>
    by_cases h : (j.succ,e) ∈ R
    · have hh : wilsonShellInterior R (j,e) := h
      simp only [h,if_true,Fin.cases_succ]
      -- The held pair in the reconstructed history is exactly its sampled value.
      change β*‖(Orient.lift (pinnedHistoryLink
        (repaintPairedHistory (F.frame x)⁻¹ (joinStationaryShell R (x,y))).1
        (repaintPairedHistory (F.frame x)⁻¹ (joinStationaryShell R (x,y))).2 (j.succ,e)).1 : ℍ[ℝ]) -
        Orient.lift (pinnedHistoryLink
        (repaintPairedHistory (F.frame x)⁻¹ (joinStationaryShell R (x,y))).1
        (repaintPairedHistory (F.frame x)⁻¹ (joinStationaryShell R (x,y))).2 (j.succ,e)).2‖ = _
      exact congrArg (β * ·) (by
        rw [← norm_sub_rev]
        exact held_shell_framed_occurrence_chord R F x y ⟨(j,e),hh⟩)
    · simp [h]


/-- Conditional mass removed by the frame built from a held spanning
forest. The entire tree part is matched exactly. The exponential uses
only the based returns left by the other held links. -/
theorem held_shell_based_returns_pay_exterior {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (F : HeldShellForest R) (x : ShellInteriorField R) (y : ShellExteriorField R) :
    Real.exp (-heldShellBasedReturnBill β R F x) * wilsonShellExteriorDensity β R x y ≤
      min (wilsonShellExteriorDensity β R x y)
        (wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R (F.frame x) y)) := by
  let w := joinStationaryShell R (x,y)
  let A := selectedShellLogAction β R F.frame w
  let D := heldShellBasedReturnBill β R F x
  let p := wilsonShellExteriorDensity β R x y
  have hh := selected_shell_log_action_le_held_chord_bill hβ R F.frame noParent noVacuum w
  rw [show selectedHeldContourChordBill β R F.frame w = D from
    held_shell_bill_eq_based_return β R noParent F x y] at hh
  have bound : |A| ≤ D := hh
  have p0 : 0 ≤ p := direct_path_nonneg hβ w.1 w.2
  have law : wilsonShellExteriorDensity β R x (exchangeFramedShellExterior R (F.frame x) y) =
      Real.exp (-A)*p := by
    simpa only [A,p,w,selectedShellLogAction,(joinStationaryShell R).symm_apply_apply]
      using wilson_framed_shell_exterior_likelihood hβ R noParent (F.frame x) x y
  rw [law]
  apply le_min
  · change Real.exp (-D)*p ≤ p
    have D0 := (abs_nonneg _).trans bound
    have E := Real.exp_le_one_iff.mpr (neg_nonpos.mpr D0)
    exact (mul_le_mul_of_nonneg_right E p0).trans_eq (one_mul p)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans bound))) p0


/-- The held spanning forests supply the frames in the physical
decay proof. Only based-return discrepancies on the straddling
collars enter the surviving-mass mean. -/
theorem wilson_vacuum_correlation_physical_from_based_returns {β D C τ m : ℝ}
    (hβ : 0 ≤ β) (D0 : 0 ≤ D) (C0 : 0 ≤ C) (clock : m*τ ≤ Real.exp (-C)) (N : ℕ)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (osc : ∀ X Y, |f X-f Y| ≤ D)
    (inv : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X)
    (S : Finset (Tile a n)) (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let i : Fin (N+N+1) := ⟨N, by omega⟩
    let R := pinnedStencilShell i S
    ∀ (F : ∀ r : ℕ, HeldShellForest (R r)),
    (let B := selectedStencilCharge β i S (fun r => (F r).frame)
     let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+N)
     ∀ r < N, (∫ w, contourSurvival B r w *
          heldShellBasedReturnBill β (R r) (F r) ((joinStationaryShell (R r)).symm w).1 ∂law) ≤
        C*(∫ w, contourSurvival B r w ∂law)) →
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let P := ratio ν (heatR a β) h
    |vac ν h (fun x => f x*(P^[N]) f x) - (vac ν h f)^2| ≤
      D^2/2 * Real.exp (-m*(τ*N)) := by
  intro i R F mean ν h P
  apply wilson_vacuum_correlation_physical_from_held_chord_mean hβ D0 C0 clock N f fb osc inv
    S localRead (fun r => (F r).frame) (fun r => (F r).continuous_frame.measurable)
  intro B law r hr
  have eq (w : PairedHistory (N+N) a n) :
      selectedHeldContourChordBill β (R r) (F r).frame w =
        heldShellBasedReturnBill β (R r) (F r) ((joinStationaryShell (R r)).symm w).1 := by
    rcases (joinStationaryShell (R r)).surjective w with ⟨⟨x,y⟩,rfl⟩
    rw [(joinStationaryShell (R r)).symm_apply_apply]
    exact held_shell_bill_eq_based_return β (R r)
      (stencil_shell_no_parent i S r (show r < i.val from hr)) (F r) x y
  change (∫ w, contourSurvival B r w * selectedHeldContourChordBill β (R r) (F r).frame w ∂law) ≤
    C*(∫ w, contourSurvival B r w ∂law)
  simp_rw [eq]
  exact mean r hr


/-- The earlier survival weights are determined by the held data
through the next shell. This is functional locality, including for a
frame selected from the original held links. -/
theorem selected_stencil_schedule_survival_congr_inside (β : ℝ)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k m : ℕ) (inside : ∀ j < k, radius j+1 ≤ m)
    (p q : PairedHistory N a n)
    (agree : ∀ v ∈ pinnedStencilShell i S m,
      pinnedHistoryLink p.1 p.2 v = pinnedHistoryLink q.1 q.2 v) :
    contourSurvival (selectedStencilCharge β i S U ∘ radius) k p =
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k q := by
  classical
  unfold contourSurvival
  apply Finset.prod_congr rfl
  intro j hj
  have le := inside j (Finset.mem_range.mp hj)
  have eq : selectedShellLogAction β (pinnedStencilShell i S (radius j)) (U (radius j)) p =
      selectedShellLogAction β (pinnedStencilShell i S (radius j)) (U (radius j)) q := by
    apply selected_shell_log_action_congr
    · exact fun v hv => agree v (pinned_stencil_shell_mono i S (Nat.le_trans (Nat.le_succ _) le) hv)
    · intro l hl v hv
      exact agree v (pinned_stencil_shell_mono i S le
        (pinned_stencil_shell_support_between i S hl hv).1)
  simp only [Function.comp_apply,selectedStencilCharge,eq]

theorem selected_stencil_survival_congr_inside (β : ℝ)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (k : ℕ) (p q : PairedHistory N a n)
    (agree : ∀ v ∈ pinnedStencilShell i S k,
      pinnedHistoryLink p.1 p.2 v = pinnedHistoryLink q.1 q.2 v) :
    contourSurvival (selectedStencilCharge β i S U) k p =
      contourSurvival (selectedStencilCharge β i S U) k q := by
  simpa only [Function.comp_id] using
    selected_stencil_schedule_survival_congr_inside β i S U id k k
      (fun j hj => hj) p q agree


private def swapFreeShellLinks (H E : Finset (PinnedLink N a n))
    (y : ShellExteriorField H) : ShellExteriorField H :=
  (y.1,fun v => if (v.1.1.succ,v.1.2) ∈ E then (y.2 v).swap else y.2 v)

private theorem swap_free_shell_links_preserving (H E : Finset (PinnedLink N a n))
    (parent : Measure (WilsonSlicePair a n)) [IsProbabilityMeasure parent] :
    let ν := parent.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior H v} =>
      SUtwo.probHaar.prod SUtwo.probHaar))
    MeasurePreserving (swapFreeShellLinks H E) ν ν := by
  intro ν
  let _ : IsFiniteMeasure parent := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite parent := IsFiniteMeasure.toSigmaFinite parent
  let E₀ := {v // ¬ wilsonShellInterior H v}
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let μ := Measure.pi (fun _ : E₀ => θ)
  let X (v : E₀) (x : WilsonPairedLink) := if (v.1.1.succ,v.1.2) ∈ E then x.swap else x
  have per (v : E₀) : MeasurePreserving (X v) θ θ := by
    by_cases hv : (v.1.1.succ,v.1.2) ∈ E
    · simpa only [X,if_pos hv] using
        (Measure.measurePreserving_swap (μ := SUtwo.probHaar) (ν := SUtwo.probHaar))
    · have noEdit : X v = (id : WilsonPairedLink → WilsonPairedLink) := by
        funext x
        exact if_neg hv
      rw [noEdit]
      exact MeasurePreserving.id θ
  have prod : MeasurePreserving (fun y : E₀ → WilsonPairedLink => fun v => X v (y v)) μ μ :=
    measurePreserving_pi _ _ per
  have whole := (MeasurePreserving.id parent).prod prod
  exact whole

private theorem swap_free_shell_links_continuous (H E : Finset (PinnedLink N a n)) :
    Continuous (swapFreeShellLinks H E) := by
  refine continuous_fst.prodMk (continuous_pi fun v => ?_)
  by_cases h : (v.1.1.succ,v.1.2) ∈ E
  · simpa only [if_pos h,Function.comp_def] using
      continuous_swap.comp ((continuous_apply v).comp (continuous_snd : Continuous
        (Prod.snd : ShellExteriorField H → _)))
  · simpa only [if_neg h,Function.comp_def] using
      (continuous_apply v).comp (continuous_snd : Continuous (Prod.snd : ShellExteriorField H → _))

/-- Freeze the recorded frame data and the parent. Swap any chosen
free links in the frame read from the frozen data. -/
def exchangeHeldFramedLinks (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) : PairedHistory N a n :=
  let (x,y) := (joinStationaryShell H).symm w
  let u := U x
  joinStationaryShell H (x,repaintShellExterior H u
    (swapFreeShellLinks H E (repaintShellExterior H u⁻¹ y)))

set_option maxHeartbeats 1000000 in
theorem exchange_held_framed_links_preserving {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi (fun _ : Fin N => ν.prod ν))
    MeasurePreserving (exchangeHeldFramedLinks H U E) base base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let interior := Measure.pi (fun _ : {v // wilsonShellInterior H v} => θ)
  let exterior := (ρ.prod ρ).prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior H v} => θ))
  let T (u : Thread SUtwo a n) (y : ShellExteriorField H) :=
    repaintShellExterior H u (swapFreeShellLinks H E (repaintShellExterior H u⁻¹ y))
  have tm : Continuous (Function.uncurry T) :=
    (repaint_shell_exterior_continuous H).comp (continuous_fst.prodMk
      ((swap_free_shell_links_continuous H E).comp
        ((repaint_shell_exterior_continuous H).comp (continuous_fst.inv.prodMk continuous_snd))))
  have tp (u) : MeasurePreserving (T u) exterior exterior :=
    (repaint_shell_exterior_preserving hβ H u).comp
      ((swap_free_shell_links_preserving H E (ρ.prod ρ)).comp
        (repaint_shell_exterior_preserving hβ H u⁻¹))
  have m : Measurable (fun z : ShellInteriorField H × ShellExteriorField H => T (U z.1) z.2) :=
    tm.measurable.comp ((Um.comp measurable_fst).prodMk measurable_snd)
  have skew := (MeasurePreserving.id interior).skew_product m
    (Eventually.of_forall fun x => (tp (U x)).map_eq)
  have join := join_stationary_shell_preserving H (ρ.prod ρ)
  exact join.comp (skew.comp join.symm)

theorem exchange_held_framed_links_parent (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) : (exchangeHeldFramedLinks H U E w).1 = w.1 := by
  rcases (joinStationaryShell H).surjective w with ⟨⟨x,y⟩,rfl⟩
  simp only [exchangeHeldFramedLinks,(joinStationaryShell H).symm_apply_apply]
  apply Prod.ext
  · rfl
  · change repaint a (repaint a y.1.2 (U x)⁻¹) (U x) = y.1.2
    simp [repaint_split]

theorem exchange_held_framed_links_frame (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) :
    U ((joinStationaryShell H).symm (exchangeHeldFramedLinks H U E w)).1 =
      U ((joinStationaryShell H).symm w).1 := by
  rcases (joinStationaryShell H).surjective w with ⟨⟨x,y⟩,rfl⟩
  simp only [exchangeHeldFramedLinks,(joinStationaryShell H).symm_apply_apply]

private theorem swap_free_shell_links_join (H E : Finset (PinnedLink N a n))
    (dis : Disjoint E H) (x : ShellInteriorField H) (y : ShellExteriorField H) :
    let z := joinStationaryShell H (x,y)
    joinStationaryShell H (x,swapFreeShellLinks H E y) = (z.1,exchangePinnedHistory E z.2) := by
  classical
  intro z
  apply Prod.ext
  · rfl
  · funext j
    have read (z : ShellExteriorField H) (e : Tile a n) :
        (((joinStationaryShell H (x,z)).2 j).1 e,((joinStationaryShell H (x,z)).2 j).2 e) =
          ((Equiv.piEquivPiSubtypeProd (wilsonShellInterior H)
            (fun _ => WilsonPairedLink)).symm (x,z.2)) (j,e) := rfl
    have eq (e : Tile a n) :
        (((joinStationaryShell H (x,swapFreeShellLinks H E y)).2 j).1 e,
          ((joinStationaryShell H (x,swapFreeShellLinks H E y)).2 j).2 e) =
        ((exchangePinnedHistory E z.2 j).1 e,(exchangePinnedHistory E z.2 j).2 e) := by
      rw [read]
      have rr := read y e
      by_cases h : wilsonShellInterior H (j,e)
      · have out : (j.succ,e) ∉ E := fun he => Finset.disjoint_left.mp dis he h
        simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos h] at rr ⊢
        rw [← rr]
        simp [z,exchangePinnedHistory,Replica.exch,out]
      · simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg h] at rr ⊢
        by_cases he : (j.succ,e) ∈ E
        · rw [show (swapFreeShellLinks H E y).2 ⟨(j,e),h⟩ = (y.2 ⟨(j,e),h⟩).swap
            from if_pos he,← rr]
          simp [z,exchangePinnedHistory,Replica.exch,he,Prod.swap]
        · rw [show (swapFreeShellLinks H E y).2 ⟨(j,e),h⟩ = y.2 ⟨(j,e),h⟩
            from if_neg he,← rr]
          simp [z,exchangePinnedHistory,Replica.exch,he]
    exact Prod.ext (funext fun e => congrArg Prod.fst (eq e))
      (funext fun e => congrArg Prod.snd (eq e))

theorem exchange_held_framed_links_in_frame (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (dis : Disjoint E H) (w : PairedHistory N a n) :
    let u := U ((joinStationaryShell H).symm w).1
    let z := repaintPairedHistory u⁻¹ w
    repaintPairedHistory u⁻¹ (exchangeHeldFramedLinks H U E w) = (z.1,exchangePinnedHistory E z.2) := by
  rcases (joinStationaryShell H).surjective w with ⟨⟨x,y⟩,rfl⟩
  simp only [exchangeHeldFramedLinks,(joinStationaryShell H).symm_apply_apply]
  rw [← join_stationary_shell_repaint,← join_stationary_shell_repaint]
  have inv (z : ShellExteriorField H) :
      repaintShellExterior H (U x)⁻¹ (repaintShellExterior H (U x) z) = z := by
    simpa only [inv_inv] using repaint_shell_exterior_inv H (U x)⁻¹ z
  rw [inv]
  exact swap_free_shell_links_join H E dis _ _

/-- Only the recorded parent occurrences of a rooted forest
are needed to choose its frame. -/
def HeldShellForest.frameSupport {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : Finset (PinnedLink N a n) :=
  (Finset.univ.filter (fun v => F.depth v ≠ 0)).image
    (fun v => ((F.link v).1.succ,(F.link v).2))

def HeldShellForest.onFrameSupport {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : HeldShellForest F.frameSupport where
  depth := F.depth
  parent := F.parent
  link := F.link
  forwardRead := F.forwardRead
  held := fun v h => Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  parent_lt := F.parent_lt
  endpoints := F.endpoints

theorem HeldShellForest.frameSupport_subset {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : F.frameSupport ⊆ R := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact F.held x (Finset.mem_filter.mp hx).2

theorem HeldShellForest.frameSupport_no_parent {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (e : Tile a n) : (0,e) ∉ F.frameSupport := by
  intro h
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero _ (congrArg Prod.fst hx)

/-- Each actual tree link becomes identical in the two replicas.
The frame is selected using only these data. -/
theorem HeldShellForest.frameSupport_agrees {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (w : PairedHistory N a n)
    (v : PinnedLink N a n) (hv : v ∈ F.frameSupport) :
    let u := F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1
    let w' := repaintPairedHistory u⁻¹ w
    (pinnedHistoryLink w'.1 w'.2 v).1 = (pinnedHistoryLink w'.1 w'.2 v).2 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  let K := F.frameSupport
  let G := F.onFrameSupport
  let y := (joinStationaryShell K).symm w
  let t := G.frame y.1
  have depth : G.depth j ≠ 0 := (Finset.mem_filter.mp hj).2
  let z : {v // wilsonShellInterior K v} := ⟨G.link j,G.held j depth⟩
  let v : PinnedLink N a n := (z.1.1.succ,z.1.2)
  let a := repaintPairedLink t⁻¹ z.1.2 (y.1 z)
  have read : pinnedHistoryLink w.1 w.2 v = y.1 z := by
    have h := join_stationary_shell_reads_held K y.1 y.2 z.1.1 z.1.2 z.2
    change pinnedHistoryLink (joinStationaryShell K y).1 (joinStationaryShell K y).2 v = _ at h
    rw [show joinStationaryShell K y = w from (joinStationaryShell K).apply_symm_apply w] at h
    exact h
  have chord := G.framed_held_link_eq_based y.1 z
  rw [show G.basedLink y.1 z = 1 from G.based_link_parent _ _ depth] at chord
  have eq : a.1 = a.2 := by
    apply Orient.lift_inj
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖(Orient.lift a.1 : ℍ[ℝ])-Orient.lift a.2‖ = 0
    simpa only [Prod.fst_one,Prod.snd_one,sub_self,norm_zero,a,t] using chord
  change (pinnedHistoryLink (repaintPairedHistory t⁻¹ w).1 (repaintPairedHistory t⁻¹ w).2 v).1 =
    (pinnedHistoryLink (repaintPairedHistory t⁻¹ w).1 (repaintPairedHistory t⁻¹ w).2 v).2
  rw [repaint_paired_history_link,read]
  exact eq

theorem shell_coordinate_read (R : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) (v : {l // wilsonShellInterior R l}) :
    ((joinStationaryShell R).symm w).1 v = pinnedHistoryLink w.1 w.2 (v.1.1.succ,v.1.2) := by
  let z := (joinStationaryShell R).symm w
  have e := join_stationary_shell_reads_held R z.1 z.2 v.1.1 v.1.2 v.2
  change pinnedHistoryLink (joinStationaryShell R z).1 (joinStationaryShell R z).2 (v.1.1.succ,v.1.2) =
    z.1 v at e
  rw [show joinStationaryShell R z = w from (joinStationaryShell R).apply_symm_apply w] at e
  exact e.symm

theorem HeldShellForest.frame_on_support_eq {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (w : PairedHistory N a n) :
    F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1 =
      F.frame ((joinStationaryShell R).symm w).1 := by
  let G := F.onFrameSupport
  let y := ((joinStationaryShell F.frameSupport).symm w).1
  let x := ((joinStationaryShell R).symm w).1
  have tr (v : Row a n) : G.transport y v = F.transport x v := by
    induction h : F.depth v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hv : F.depth v = 0
      · have g0 : G.depth v = 0 := hv
        have h₁ : G.transport y v = 1 := by rw [HeldShellForest.transport,dif_pos g0]
        have h₂ : F.transport x v = 1 := by rw [HeldShellForest.transport,dif_pos hv]
        exact h₁.trans h₂.symm
      · have hv' : G.depth v ≠ 0 := hv
        have eq := ih _ (h ▸ F.parent_lt v hv) _ rfl
        have read := (shell_coordinate_read F.frameSupport w ⟨G.link v,G.held v hv'⟩).trans
          (shell_coordinate_read R w ⟨F.link v,F.held v hv⟩).symm
        change y ⟨G.link v,G.held v hv'⟩ = x ⟨F.link v,F.held v hv⟩ at read
        rw [G.transport_parent _ _ hv',F.transport_parent _ _ hv,read,show G.parent v = F.parent v from rfl,eq]
        rfl
  funext v
  change (G.transport y v).2⁻¹*(G.transport y v).1 = (F.transport x v).2⁻¹*(F.transport x v).1
  rw [tr]

/-- A chord in the frame selected by the agreed tree is the
chord of the corresponding based return in the original
records. This includes the off-chart links admitted to the forest. -/
theorem HeldShellForest.frame_support_chord_eq_based {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (w : PairedHistory N a n) (v : {l // wilsonShellInterior R l}) :
    let z := repaintPairedHistory (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1)⁻¹ w
    pinnedExchangeChord z.1 z.2 (v.1.1.succ,v.1.2) =
      ‖(Orient.lift (F.basedLink ((joinStationaryShell R).symm w).1 v).1 : ℍ[ℝ]) -
        Orient.lift (F.basedLink ((joinStationaryShell R).symm w).1 v).2‖ := by
  intro z
  unfold pinnedExchangeChord z
  rw [F.frame_on_support_eq,repaint_paired_history_link,← shell_coordinate_read R w v,norm_sub_rev]
  exact F.framed_held_link_eq_based _ _

end
end Foundations.Substitutions.WilsonTick

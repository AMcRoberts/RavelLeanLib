import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedExchange
import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation
import Foundations.Substitutions.WilsonTick.Decor
import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedRoutes
import Foundations.Substitutions.WilsonTick.FieldContinuumOrbitDistance
import Foundations.Substitutions.WilsonTick.VacuumThermalPressure
import Foundations.Substitutions.WilsonTick.FieldContinuumShellConditional

/-! Opposite local rotations in the actual vacuum-normalized path
law. The endpoint factors are held fixed, and the cost is charged
to the actual plaquettes along the open slab. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient Doeblin
open scoped ENNReal Quaternion BigOperators
noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

def openSlabRotationBudget (r s : Leaf SUtwo a n) : ℝ :=
  (∑ e : Tile a n, (‖(lift (r e) : ℍ[ℝ])-1‖ + ‖(lift (s e) : ℍ[ℝ])-1‖)^2) +
  ((∑ f : SmallFace a n, spatialFaceRotationChord r f ^ 2) +
    ∑ f : SmallFace a n, spatialFaceRotationChord s f ^ 2)/2


private theorem spatial_rotation_budget_le_chords (r : Leaf SUtwo a n) :
    (∑ f : SmallFace a n, spatialFaceRotationChord r f ^ 2) ≤
      384 * ∑ e : Tile a n, ‖(lift (r e) : ℍ[ℝ])-1‖^2 := by
  classical
  let edge (f : SmallFace a n) (k : Fin 4) : Tile a n :=
    ![(f.1,f.2.val.1), (forward a f.1 f.2.val.1,f.2.val.2),
      (forward a f.1 f.2.val.2,f.2.val.1), (f.1,f.2.val.2)] k
  let place (e : Tile a n) : Edge (Site n) := (plane a 0 e.1,e.2.val)
  let F : SmallFace a n → Face (Per n) := spatialFace a 0
  have inj : Function.Injective F := by
    intro p q h
    have a := (Slice.calendar (a := a) (n := n)).1
      (show Sum.elim (fun p : Per n × SmallFace a n => spatialFace a p.1 p.2)
        (fun p : Per n × Tile a n => timely a p.1 p.2) (Sum.inl (0,p)) =
        Sum.elim (fun p : Per n × SmallFace a n => spatialFace a p.1 p.2)
        (fun p : Per n × Tile a n => timely a p.1 p.2) (Sum.inl (0,q)) from h)
    exact congrArg Prod.snd (Sum.inl.inj a)
  have liftEdge (f : SmallFace a n) (k : Fin 4) : flink (F f) k = place (edge f k) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals (F f)
    fin_cases k
    · exact h₀
    · change flink (F f) 1 = place (edge f 1)
      rw [h₁]
      change (plane a 0 f.1 + step f.2.val.1.val, f.2.val.2.val) =
        (plane a 0 (forward a f.1 f.2.val.1), f.2.val.2.val)
      rw [Slice.shift]
    · change flink (F f) 2 = place (edge f 2)
      rw [h₂]
      change (plane a 0 f.1 + step f.2.val.2.val, f.2.val.1.val) =
        (plane a 0 (forward a f.1 f.2.val.2), f.2.val.1.val)
      rw [Slice.shift]
    · exact h₃
  let d (e : Tile a n) := ‖(lift (r e) : ℍ[ℝ])-1‖
  let I (e : Tile a n) := Finset.univ.filter fun f => ∃ k, edge f k = e
  have count (e) : (I e).card ≤ 24 := by
    have sub : (I e).image F ⊆ through (place e) := by
      intro p hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,by rw [liftEdge,hk]⟩
    calc
      _ = ((I e).image F).card := (Finset.card_image_of_injective _ inj).symm
      _ ≤ (through (place e)).card := Finset.card_le_card sub
      _ ≤ _ := card_through_le _
  have price (f : SmallFace a n) :
      spatialFaceRotationChord r f ^ 2 ≤ 4 * ∑ k : Fin 4, d (edge f k)^2 := by
    change (d (edge f 0)+d (edge f 1)+d (edge f 2)+d (edge f 3))^2 ≤ _
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (d (edge f 0)-d (edge f 1)),sq_nonneg (d (edge f 0)-d (edge f 2)),
      sq_nonneg (d (edge f 0)-d (edge f 3)),sq_nonneg (d (edge f 1)-d (edge f 2)),
      sq_nonneg (d (edge f 1)-d (edge f 3)),sq_nonneg (d (edge f 2)-d (edge f 3))]
  let cost (e : Tile a n) (f : SmallFace a n) :=
    ∑ k : Fin 4, if edge f k = e then d e ^ 2 else 0
  have row (e) : (∑ f : SmallFace a n, cost e f) ≤ 96 * d e ^ 2 := by
    calc
      _ = ∑ f ∈ I e, cost e f := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro f _ h
        apply Finset.sum_eq_zero
        intro k _
        exact if_neg (fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,he⟩))
      _ ≤ ∑ _f ∈ I e, 4 * d e ^ 2 := by
        apply Finset.sum_le_sum
        intro f _
        calc
          _ ≤ ∑ _ : Fin 4, d e ^ 2 := Finset.sum_le_sum fun k _ => by
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
          _ = _ := by simp
      _ = ((I e).card : ℝ) * (4 * d e ^ 2) := by simp
      _ ≤ 24 * (4 * d e ^ 2) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast count e) (by positivity)
      _ = _ := by ring
  have expand (f) : (∑ k : Fin 4, d (edge f k)^2) = ∑ e : Tile a n, cost e f := by
    unfold cost
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    symm
    rw [Finset.sum_eq_single (edge f k)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb.symm]
    · simp
  calc
    _ ≤ 4 * ∑ f : SmallFace a n, ∑ k : Fin 4, d (edge f k)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f _ => price f
    _ ≤ 4 * (96 * ∑ e : Tile a n, d e ^ 2) := by
      simp_rw [expand]
      rw [Finset.sum_comm, Finset.mul_sum (s := Finset.univ) (a := (96:ℝ))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => row e) (by norm_num)
    _ = _ := by unfold d; ring

def pinnedSliceChordSq (r : WilsonSlicePair a n) : ℝ :=
  (∑ e : Tile a n, ‖(lift (r.1 e) : ℍ[ℝ])-1‖^2) +
    ∑ e : Tile a n, ‖(lift (r.2 e) : ℍ[ℝ])-1‖^2

private theorem open_slab_rotation_budget_le (r s : Leaf SUtwo a n) :
    openSlabRotationBudget r s ≤
      194 * ((∑ e : Tile a n, ‖(lift (r e) : ℍ[ℝ])-1‖^2) +
        ∑ e : Tile a n, ‖(lift (s e) : ℍ[ℝ])-1‖^2) := by
  have h : (∑ e : Tile a n, (‖(lift (r e) : ℍ[ℝ])-1‖ + ‖(lift (s e) : ℍ[ℝ])-1‖)^2) ≤
      2 * ((∑ e : Tile a n, ‖(lift (r e) : ℍ[ℝ])-1‖^2) +
        ∑ e : Tile a n, ‖(lift (s e) : ℍ[ℝ])-1‖^2) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by
      nlinarith only [sq_nonneg (‖(lift (r e) : ℍ[ℝ])-1‖ - ‖(lift (s e) : ℍ[ℝ])-1‖)]
  unfold openSlabRotationBudget
  linarith only [h,spatial_rotation_budget_le_chords r,spatial_rotation_budget_le_chords s]

private theorem open_slab_symmetric_action (r s X Y : Leaf SUtwo a n) :
    openWilsonSlabAction (r*X) (s*Y) + openWilsonSlabAction (r⁻¹*X) (s⁻¹*Y) -
      2*openWilsonSlabAction X Y ≤ openSlabRotationBudget r s := by
  have spatial (q Z : Leaf SUtwo a n) :
      Slice.potential a (q*Z) + Slice.potential a (q⁻¹*Z) - 2*Slice.potential a Z ≤
        ∑ f : SmallFace a n, spatialFaceRotationChord q f ^ 2 := by
    unfold Slice.potential
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun f _ =>
      (le_abs_self _).trans (circle_spatial_price_central q Z f)
  have temp : Slice.transition a (r*X) (s*Y) 1 + Slice.transition a (r⁻¹*X) (s⁻¹*Y) 1 -
      2*Slice.transition a X Y 1 ≤
        ∑ e : Tile a n, (‖(lift (r e) : ℍ[ℝ])-1‖ + ‖(lift (s e) : ℍ[ℝ])-1‖)^2 := by
    unfold Slice.transition
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    simp only [connect,Pi.one_apply,inv_one,mul_one,Pi.mul_apply,Pi.inv_apply]
    exact (le_abs_self _).trans (symmetric_open_temporal_price _ _ _ _)
  unfold openWilsonSlabAction openSlabRotationBudget
  linarith only [temp,spatial r X,spatial s Y]

def pinnedWilsonAction (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  ∑ j : Fin N, (openWilsonSlabAction (x j.castSucc).1 (x j.succ).1 +
    openWilsonSlabAction (x j.castSucc).2 (x j.succ).2)

def pinnedRotationBudget (r : Fin N → WilsonSlicePair a n) : ℝ :=
  let u := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
  ∑ j : Fin N, (openSlabRotationBudget (u j.castSucc).1 (u j.succ).1 +
    openSlabRotationBudget (u j.castSucc).2 (u j.succ).2)


/-- Each spacetime link is charged only by its incident plaquettes.
The constant is independent of the periods and number of time slices. -/
theorem pinned_rotation_budget_le_marked_chords (r : Fin N → WilsonSlicePair a n) :
    pinnedRotationBudget r ≤ 388 * ∑ j : Fin N, pinnedSliceChordSq (r j) := by
  let u := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
  have g (j : Fin N) :
      openSlabRotationBudget (u j.castSucc).1 (u j.succ).1 +
      openSlabRotationBudget (u j.castSucc).2 (u j.succ).2 ≤
        194 * (pinnedSliceChordSq (u j.castSucc)+pinnedSliceChordSq (u j.succ)) := by
    have h := add_le_add (open_slab_rotation_budget_le (u j.castSucc).1 (u j.succ).1)
      (open_slab_rotation_budget_le (u j.castSucc).2 (u j.succ).2)
    unfold pinnedSliceChordSq
    exact h.trans_eq (by ring)
  have ub : ∀ x : WilsonSlicePair a n, 0 ≤ pinnedSliceChordSq x := by
    intro x
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have sun : (∑ j : Fin (N+1), pinnedSliceChordSq (u j)) = ∑ j : Fin N, pinnedSliceChordSq (r j) := by
    rw [Fin.sum_univ_succ]
    simp [u,pinnedSliceChordSq,lift_one]
  have casts : (∑ j : Fin N, pinnedSliceChordSq (u j.castSucc)) ≤
      ∑ j : Fin N, pinnedSliceChordSq (r j) := by
    rw [← sun,Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (ub _)
  unfold pinnedRotationBudget
  calc
    _ ≤ ∑ j : Fin N, 194*(pinnedSliceChordSq (u j.castSucc)+pinnedSliceChordSq (u j.succ)) :=
      Finset.sum_le_sum fun j _ => g j
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      change 194 * ((∑ j : Fin N, pinnedSliceChordSq (u j.castSucc)) +
        ∑ j : Fin N, pinnedSliceChordSq (r j)) ≤ _
      linarith only [casts]

private theorem pinned_history_density_action {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let e := wilsonHistoryEnd p q
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      (h e.1 / (lam μ k ^ N * h p.1) *
        (h e.2 / (lam μ k ^ N * h p.2))) * Real.exp (-β * pinnedWilsonAction p q) := by
  dsimp only
  rw [pinned_history_density_endpoints hβ p q]
  simp_rw [open_wilson_slab_weight,← Real.exp_add]
  unfold pinnedWilsonAction
  rw [← Real.exp_sum,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pinned_symmetric_action (p : WilsonSlicePair a n)
    (q r : Fin N → WilsonSlicePair a n) :
    pinnedWilsonAction p (r*q) + pinnedWilsonAction p (r⁻¹*q) - 2*pinnedWilsonAction p q ≤
      pinnedRotationBudget r := by
  let x := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  let u := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
  have eq (i : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) p (r*q) i = u i*x i := by
    induction i using Fin.cases with
    | zero => simp [u,x]
    | succ j => rfl
  have ei (i : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) p (r⁻¹*q) i = (u i)⁻¹*x i := by
    induction i using Fin.cases with
    | zero => simp [u,x]
    | succ j => rfl
  unfold pinnedWilsonAction pinnedRotationBudget
  simp only [eq,ei]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have plus := open_slab_symmetric_action (u j.castSucc).1 (u j.succ).1
    (x j.castSucc).1 (x j.succ).1
  have minus := open_slab_symmetric_action (u j.castSucc).2 (u j.succ).2
    (x j.castSucc).2 (x j.succ).2
  change _ ≤ openSlabRotationBudget (u j.castSucc).1 (u j.succ).1 +
    openSlabRotationBudget (u j.castSucc).2 (u j.succ).2
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv]
  linarith only [plus,minus]

/-- Holding the endpoint makes the vacuum normalization cancel
from the geometric mean of the two physical path densities. -/
theorem pinned_symmetric_density {β B : ℝ} (hβ : 0 ≤ β) (p : WilsonSlicePair a n)
    (q r : Fin N → WilsonSlicePair a n)
    (fixed : ∀ j : Fin N, j.succ = Fin.last N → r j = 1)
    (budget : β*pinnedRotationBudget r ≤ B) :
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    Real.exp (-B/2)*d q ≤ √(d (r*q)*d (r⁻¹*q)) := by
  intro d
  have endP : wilsonHistoryEnd p (r*q) = wilsonHistoryEnd p q := by
    unfold wilsonHistoryEnd
    generalize (Fin.last N) = i at fixed ⊢
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ,Pi.mul_apply,fixed j rfl,one_mul]
  have endQ : wilsonHistoryEnd p (r⁻¹*q) = wilsonHistoryEnd p q := by
    unfold wilsonHistoryEnd
    generalize (Fin.last N) = i at fixed ⊢
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ,Pi.mul_apply,Pi.inv_apply,fixed j rfl,inv_one,one_mul]
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let e := wilsonHistoryEnd p q
  let Z := h e.1 / (lam μ k ^ N * h p.1) * (h e.2 / (lam μ k ^ N * h p.2))
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  have z0 : 0 ≤ Z := by
    exact mul_nonneg (div_nonneg (G.weight.pos _).le
      (mul_nonneg (pow_nonneg G.lam_pos.le _) (G.weight.pos _).le))
      (div_nonneg (G.weight.pos _).le
      (mul_nonneg (pow_nonneg G.lam_pos.le _) (G.weight.pos _).le))
  have eq : d q = Z * Real.exp (-β*pinnedWilsonAction p q) :=
    pinned_history_density_action hβ p q
  have ep : d (r*q) = Z * Real.exp (-β*pinnedWilsonAction p (r*q)) := by
    have h := pinned_history_density_action hβ p (r*q)
    dsimp only at h
    rw [endP] at h
    exact h
  have em : d (r⁻¹*q) = Z * Real.exp (-β*pinnedWilsonAction p (r⁻¹*q)) := by
    have h := pinned_history_density_action hβ p (r⁻¹*q)
    dsimp only at h
    rw [endQ] at h
    exact h
  rw [eq,ep,em]
  rw [show (Z * Real.exp (-β*pinnedWilsonAction p (r*q))) *
      (Z * Real.exp (-β*pinnedWilsonAction p (r⁻¹*q))) =
        Z^2 * (Real.exp (-β*pinnedWilsonAction p (r*q))*Real.exp (-β*pinnedWilsonAction p (r⁻¹*q)))
        by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq z0,← Real.exp_add,← Real.exp_half,
      mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ z0
  apply Real.exp_le_exp.mpr
  have gain := (mul_le_mul_of_nonneg_left (pinned_symmetric_action p q r) hβ).trans budget
  linarith only [gain]


/-- The interior rotation schedule is read off the fixed exterior.
Its value is the identity at every held slice. -/
def pinnedExteriorRotation (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) : WilsonSlicePair a n :=
  if s.val < j.succ.val ∧ j.succ.val ≤ t.val then R (pinnedTimeStripExterior p s t q) j else 1

theorem pinned_exterior_rotation_terminal (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (j : Fin N)
    (hj : j.succ = Fin.last N) : pinnedExteriorRotation p s t R q j = 1 := by
  unfold pinnedExteriorRotation
  rw [if_neg]
  intro h
  have eq : j.succ.val = N := congrArg Fin.val hj
  omega

theorem pinned_exterior_rotation_preserving (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    MeasurePreserving (fun q => (pinnedExteriorRotation p s t R q)*q) μ μ := by
  intro μ
  let ν := trans n SUtwo a
  let T (j : Fin N) (r : Fin N → WilsonSlicePair a n) (q : WilsonSlicePair a n) := r j*q
  have Tm (j) : Measurable (Function.uncurry (T j)) :=
    ((measurable_pi_apply j).comp measurable_fst).mul measurable_snd
  have Tp (j) (r : Fin N → WilsonSlicePair a n) :
      MeasurePreserving (T j r) (ν.prod ν) (ν.prod ν) := by
    have tr (v : Leaf SUtwo a n) :
        MeasurePreserving (fun X => v*X) ν ν :=
      measurePreserving_pi _ _ fun e => measurePreserving_mul_left SUtwo.probHaar (v e)
    exact (tr (r j).1).prod (tr (r j).2)
  have h := exterior_selected_pi_preserving (ν.prod ν) p s t R Rm T Tm Tp
  have form : (fun q => (pinnedExteriorRotation p s t R q)*q) =
      (fun q j => if s.val < j.succ.val ∧ j.succ.val ≤ t.val then
        T j (R (pinnedTimeStripExterior p s t q)) (q j) else q j) := by
    funext q j
    unfold pinnedExteriorRotation T
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  rw [form]
  exact h

theorem pinned_exterior_rotation_inv (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    (pinnedExteriorRotation p s t R q)⁻¹ = pinnedExteriorRotation p s t (fun z => (R z)⁻¹) q := by
  funext j
  unfold pinnedExteriorRotation
  simp only [Pi.inv_apply]
  split_ifs <;> simp

theorem pinned_exterior_rotation_fixed (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    pinnedTimeStripExterior p s t ((pinnedExteriorRotation p s t R q)*q) =
      pinnedTimeStripExterior p s t q := by
  funext i
  unfold pinnedTimeStripExterior
  rcases Fin.eq_zero_or_eq_succ i.val with h | ⟨j,h⟩
  · rw [h,Fin.cons_zero,Fin.cons_zero]
  · have outside : ¬ (s.val < j.succ.val ∧ j.succ.val ≤ t.val) := h ▸ i.property
    simp only [h,Fin.cons_succ,Pi.mul_apply,pinnedExteriorRotation,if_neg outside,one_mul]

/-- At an actual pinned cut the two edited histories keep the
unmodified reference law on their common exterior. Their matched
mass is paid by the quadratic Wilson action alone. -/
theorem pinned_exterior_symmetric_rotation_match {β B : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R)
    (budget : ∀ q, β*pinnedRotationBudget (pinnedExteriorRotation p s t R q) ≤ B)
    (w : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) → ℝ)
    (wb : BM w) (w0 : ∀ z, 0 ≤ w z) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let read := pinnedTimeStripExterior p s t
    let r := pinnedExteriorRotation p s t R
    let P := fun q => r q*q
    let Q := fun q => (r q)⁻¹*q
    Real.exp (-B)/2 * (∫ q, w (read q)*d q ∂μ) ≤
      ∫ q, w (read q)*min (d (P q)) (d (Q q)) ∂μ := by
  intro μ d read r P Q
  have pP : MeasurePreserving P μ μ := pinned_exterior_rotation_preserving p s t R Rm
  have qeq (q) : Q q = (pinnedExteriorRotation p s t (fun z => (R z)⁻¹) q)*q := by
    unfold Q r
    rw [pinned_exterior_rotation_inv]
  have pQ : MeasurePreserving Q μ μ := by
    rw [funext qeq]
    exact pinned_exterior_rotation_preserving p s t _ Rm.inv
  have pread (q) : read (P q) = read q := pinned_exterior_rotation_fixed p s t R q
  have qread (q) : read (Q q) = read q := by
    rw [qeq]
    exact pinned_exterior_rotation_fixed p s t _ q
  have readM : Measurable read := by
    apply measurable_pi_lambda
    intro j
    let node (i : Fin (N+1)) (q : Fin N → WilsonSlicePair a n) :=
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    have m (i) : Measurable (node i) := by
      induction i using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact measurable_pi_apply i
    exact m j.1
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have bound := symmetric_weighted_density_match (μ := μ) db (Replica.bm_comp wb readM)
    (direct_path_nonneg hβ p) (fun q => w0 (read q)) P Q pP pQ
    (fun q => congrArg w (pread q)) (fun q => congrArg w (qread q))
    (Real.exp_pos (-B/2)) (fun q => pinned_symmetric_density hβ p q (r q)
      (pinned_exterior_rotation_terminal p s t R q) (budget q))
  rw [pow_two,← Real.exp_add,show -B/2 + -B/2 = -B by ring] at bound
  exact bound


/-- On each side of the pair the terminal readout is retained.
The available common part is therefore bounded below under the
readout-weighted law, at the actual pinned sources. -/
theorem pinned_rotations_pay_terminal_readout {β B : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R)
    (budget : ∀ q, 388*β*(∑ j, pinnedSliceChordSq (pinnedExteriorRotation p s t R q j)) ≤ B)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let r := pinnedExteriorRotation p s t R
    let P := fun q => r q*q
    let Q := fun q => (r q)⁻¹*q
    let W := fun q => |f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2|
    Real.exp (-B)/2 * (∫ q, W q*d q ∂μ) ≤
      ∫ q, W q*min (d (P q)) (d (Q q)) ∂μ := by
  intro μ d r P Q W
  let last : {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} :=
    ⟨Fin.last N,fun h => Nat.not_le_of_lt t.isLt h.2⟩
  let w := fun z : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) =>
    |f (z last).1 - f (z last).2|
  have wb : BM w := by
    let V := {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n
    have ev : Measurable (fun z : V => z last) := measurable_pi_apply last
    have F := Replica.bm_comp fb ev.fst
    have G := Replica.bm_comp fb ev.snd
    obtain ⟨m,hm⟩ := (F.sub G).2
    exact ⟨(F.sub G).1.abs,m,fun z => by rw [abs_abs]; exact hm z⟩
  have cap (q) : β*pinnedRotationBudget (pinnedExteriorRotation p s t R q) ≤ B :=
    (mul_le_mul_of_nonneg_left (pinned_rotation_budget_le_marked_chords _) hβ).trans
      ((budget q).trans_eq' (by ring))
  exact pinned_exterior_symmetric_rotation_match hβ p s t R Rm cap w wb (fun _ => abs_nonneg _)


/-- Two accepted edits cancel an odd readout if they preserve
opposite signs of the same terminal distinction. Only the mean
of their combined action is needed. -/
theorem paired_odd_readout_loss_of_mean {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d g A : X → ℝ}
    (db : BM d) (gb : BM g) (ab : BM A) (d0 : ∀ x, 0 ≤ d x)
    (P Q : X → X) (pPres : MeasurePreserving P μ μ) (qPres : MeasurePreserving Q μ μ)
    (posRead : ∀ x, g (P x) = g x) (negRead : ∀ x, g (Q x) = -g x)
    (point : ∀ x, Real.exp (-A x/2) * d x ≤ √(d (P x)*d (Q x))) {C : ℝ}
    (avg : (∫ x, |g x| * d x * A x ∂μ) ≤ C*(∫ x, |g x| * d x ∂μ)) :
    |∫ x, d x * g x ∂μ| ≤ (1-Real.exp (-C)/2)*(∫ x, |g x| * d x ∂μ) := by
  let w := fun x => |g x|
  let p := fun x => w x * d (P x)
  let q := fun x => w x * d (Q x)
  let M := ∫ x, w x*d x ∂μ
  let I := ∫ x, d x*g x ∂μ
  have wb : BM w := by
    obtain ⟨b,hb⟩ := gb.2
    exact ⟨gb.1.abs,b,fun x => by change abs (abs (g x)) ≤ b; rw [abs_abs]; exact hb x⟩
  have pb : BM p := wb.mul (Replica.bm_comp db pPres.measurable)
  have qb : BM q := wb.mul (Replica.bm_comp db qPres.measurable)
  have p0 (x) : 0 ≤ p x := mul_nonneg (abs_nonneg _) (d0 _)
  have q0 (x) : 0 ≤ q x := mul_nonneg (abs_nonneg _) (d0 _)
  have ai : Integrable (fun x => √(p x*q x)) μ := by
    obtain ⟨U,hU⟩ := (pb.mul qb).2
    refine Integrable.of_bound ((pb.1.mul qb.1).sqrt.aestronglyMeasurable) (√U)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hU x))
  have move (T : X → X) (pres : MeasurePreserving T μ μ) (f : X → ℝ) (fm : Measurable f) :
      (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
    have h : AEStronglyMeasurable f (μ.map T) := by
      rw [pres.map_eq]
      exact fm.aestronglyMeasurable
    rw [← integral_map pres.measurable.aemeasurable h,pres.map_eq]
  have pn : (∫ x, p x ∂μ) = M := by
    have e (x) : p x = (fun y => w y*d y) (P x) := by simp [p,w,posRead]
    simp_rw [e]
    exact move P pPres _ (wb.1.mul db.1)
  have qn : (∫ x, q x ∂μ) = M := by
    have e (x) : q x = (fun y => w y*d y) (Q x) := by simp [q,w,negRead]
    simp_rw [e]
    exact move Q qPres _ (wb.1.mul db.1)
  let c := Real.exp (-C/2)
  let W := fun x => w x*d x
  have Wb := wb.mul db
  have t (x) : c * ((1+C/2)*W x - W x*A x/2) ≤ √(p x*q x) := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((C-A x)/2)) (Real.exp_pos (-C/2)).le
    rw [← Real.exp_add, show (C-A x)/2 + -C/2 = -A x/2 by ring] at e
    have h := mul_le_mul_of_nonneg_right e (mul_nonneg (abs_nonneg (g x)) (d0 x))
    have m : √(p x*q x) = w x * √(d (P x)*d (Q x)) := by
      rw [show p x*q x = (w x)^2*(d (P x)*d (Q x)) by unfold p q; ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]
    rw [m]
    calc
      _ ≤ w x*(Real.exp (-A x/2)*d x) := by unfold W c at *; nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left (point x) (abs_nonneg _)
  have wa := (Wb.mul ab).int (μ := μ)
  have ww := Wb.int (μ := μ)
  have H := integral_mono (((ww.const_mul (1+C/2)).sub (wa.div_const 2)).const_mul c) ai t
  change (∫ x, c * ((1+C/2)*W x - W x*A x/2) ∂μ) ≤ _ at H
  rw [integral_const_mul,integral_sub (ww.const_mul _) (wa.div_const 2),
    integral_const_mul,integral_div] at H
  have aff : c*M ≤ ∫ x, √(p x*q x) ∂μ := by
    have a : (∫ x, W x*A x ∂μ) ≤ C*M := avg
    change c * ((1+C/2)*M - (∫ x, W x*A x ∂μ)/2) ≤ _ at H
    nlinarith only [H,mul_le_mul_of_nonneg_left a (Real.exp_pos (-C/2)).le]
  have paid := common_mass_of_affinity p q (Real.exp_pos (-C/2)) p0 q0 pb.int qb.int ai pn qn aff
  change (c^2/2)*M ≤ _ at paid
  have c2 : c^2 = Real.exp (-C) := by unfold c; rw [pow_two,← Real.exp_add]; congr 1; ring
  rw [c2] at paid
  have ip : (∫ x, d (P x)*g x ∂μ) = I := by
    have e (x) : d (P x)*g x = (fun y => d y*g y) (P x) := by rw [← posRead x]
    simp_rw [e]
    exact move P pPres _ (db.1.mul gb.1)
  have iq : (∫ x, d (Q x)*g x ∂μ) = -I := by
    have e (x) : d (Q x)*g x = -((fun y => d y*g y) (Q x)) := by simp [negRead]
    simp_rw [e]
    rw [integral_neg]
    exact congrArg Neg.neg (move Q qPres _ (db.1.mul gb.1))
  let z := fun x => (d (P x)-d (Q x))*g x
  have zb : BM z := ((Replica.bm_comp db pPres.measurable).sub
    (Replica.bm_comp db qPres.measurable)).mul gb
  have iz : (∫ x, z x ∂μ) = 2*I := by
    have e (x) : z x = d (P x)*g x-d (Q x)*g x := by unfold z; ring
    simp_rw [e]
    rw [integral_sub ((Replica.bm_comp db pPres.measurable).mul gb).int
      ((Replica.bm_comp db qPres.measurable).mul gb).int,ip,iq]
    ring
  have absz (x) : |z x| = p x + q x - 2*min (p x) (q x) := by
    unfold z
    rw [abs_mul,show p x = w x*d (P x) from rfl,show q x = w x*d (Q x) from rfl,
      ← mul_min_of_nonneg _ _ (abs_nonneg (g x))]
    change |d (P x)-d (Q x)| *w x = _
    rcases le_total (d (P x)) (d (Q x)) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
      ring
  have H' := norm_integral_le_integral_norm (μ := μ) z
  simp only [Real.norm_eq_abs] at H'
  simp_rw [absz] at H'
  have pi := pb.int (μ := μ)
  have qi := qb.int (μ := μ)
  rw [iz,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    integral_sub (f := fun x => p x+q x) (g := fun x => 2*min (p x) (q x))
      (pi.add qi) ((pi.inf qi).const_mul 2),
    integral_add pi qi,integral_const_mul,pn,qn] at H'
  change |I| ≤ (1-Real.exp (-C)/2)*M
  nlinarith only [H',paid]


private theorem pinned_rotation_budget_continuous :
    Continuous (pinnedRotationBudget (N := N) (a := a) (n := n)) := by
  let X := Fin N → WilsonSlicePair a n
  let u (i : Fin (N+1)) (q : X) := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 q i
  have node (i : Fin (N+1)) : Continuous (u i) := by
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j
  have chord (z : X → Leaf SUtwo a n) (zc : Continuous z) (e : Tile a n) :
      Continuous (fun q => ‖(lift (z q e) : ℍ[ℝ])-1‖) :=
    (((continuous_subtype_val.comp lift_cont).comp ((continuous_apply e).comp zc)).sub
      continuous_const).norm
  have sp (z : X → Leaf SUtwo a n) (zc : Continuous z) (f : SmallFace a n) :
      Continuous (fun q => spatialFaceRotationChord (z q) f) := by
    unfold spatialFaceRotationChord
    exact (((chord z zc _).add (chord z zc _)).add (chord z zc _)).add (chord z zc _)
  have slab (r s : X → Leaf SUtwo a n) (rc : Continuous r) (sc : Continuous s) :
      Continuous (fun q => openSlabRotationBudget (r q) (s q)) := by
    unfold openSlabRotationBudget
    exact (continuous_finsetSum _ fun e _ => ((chord r rc e).add (chord s sc e)).pow 2).add
      (((continuous_finsetSum _ fun f _ => (sp r rc f).pow 2).add
        (continuous_finsetSum _ fun f _ => (sp s sc f).pow 2)).div_const 2)
  unfold pinnedRotationBudget
  exact continuous_finsetSum _ fun j _ =>
    (slab _ _ (node j.castSucc).fst (node j.succ).fst).add
      (slab _ _ (node j.castSucc).snd (node j.succ).snd)

private theorem pinned_exterior_rotation_measurable (p : WilsonSlicePair a n) (s t : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R) :
    Measurable (pinnedExteriorRotation p s t R) := by
  have readM : Measurable (pinnedTimeStripExterior p s t) := by
    apply measurable_pi_lambda
    intro j
    let node (i : Fin (N+1)) (q : Fin N → WilsonSlicePair a n) :=
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    have m (i) : Measurable (node i) := by
      induction i using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    exact m j.1
  apply measurable_pi_lambda
  intro j
  by_cases valid : s.val < j.succ.val ∧ j.succ.val ≤ t.val
  · have rr : Measurable (fun q => R (pinnedTimeStripExterior p s t q) j) :=
      (measurable_pi_apply j).comp (Rm.comp readM)
    simpa only [pinnedExteriorRotation,if_pos valid] using rr
  · simp only [pinnedExteriorRotation,if_neg valid]
    exact measurable_const

/-- The local rotation pays its quadratic action. One subsequent
exchange of the tail reverses the terminal distinction and pays
only the signed crossing charge at the chosen cut. -/
def pinnedRotationTailAction (β : ℝ) (p : WilsonSlicePair a n) (s t cut : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) : ℝ :=
  let r := pinnedExteriorRotation p s t R q
  β*pinnedRotationBudget r + pinnedTimeStripAction β p (r⁻¹*q) cut cut / 2

private theorem pinned_tail_density {β : ℝ} (hβ : 0 ≤ β) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (s : Fin N) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p (pairedPathTailExchange s q) =
      Real.exp (-(pinnedTimeStripAction β p q s s / 2)) *
      wilsonHistoryDensity (wilsonDirectPairRow β) p q := by
  have positive (x y : Leaf SUtwo a n) : 0 < temporalRow β x y := by
    rw [temporal_row_ground_density]
    have hk := temporal_kernel_bounds (a := a) (n := n) hβ
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    unfold rowDensity
    exact div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (G.weight.pos y))
      (hk.op_pos G.weight x)
  let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  let x := v s.castSucc
  let y := v s.succ
  have a : pairedRowLogAction (temporalRow β) x y = pinnedTimeStripAction β p q s s / 2 := by
    have e := paired_row_cross_exp positive x y
    have c := temporal_cross_cost β x.1 x.2 y.1 y.2
    change temporalRow β x.1 y.2 * temporalRow β x.2 y.1 =
      Real.exp (-β * stripContact x.1 x.2 y.1 y.2) *
        (temporalRow β x.1 y.1 * temporalRow β x.2 y.2) at c
    have f : pairedRow (temporalRow β) x.swap y = temporalRow β x.1 y.2 * temporalRow β x.2 y.1 :=
      mul_comm _ _
    rw [f,c] at e
    have expEq := mul_right_cancel₀ (mul_pos (positive x.1 y.1) (positive x.2 y.2)).ne' e
    have act := Real.exp_injective expEq
    change _ = β*(stripContact x.1 x.2 y.1 y.2 + stripContact x.1 x.2 y.1 y.2)/2
    linarith only [act]
  have law := paired_path_tail_log_density positive p q s
  change _ = Real.exp (-pairedRowLogAction (temporalRow β) x y) *
    wilsonHistoryDensity (wilsonDirectPairRow β) p q at law
  rw [a] at law
  exact law

set_option maxHeartbeats 1700000 in
/-- A measured cost for the native, pinned, odd continuation gives
a strict readout loss at this block. The cost uses the untouched
exterior to choose the rotations and the true Wilson charge at the
final ownership exchange. -/
theorem pinned_rotation_tail_readout_loss {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (s t cut : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let A := pinnedRotationTailAction β p s t cut R
    (∫ q, |g q| *d q*A q ∂μ) ≤ C*(∫ q, |g q| *d q ∂μ) →
    |∫ q, d q*g q ∂μ| ≤ (1-Real.exp (-C)/2)*(∫ q, |g q| *d q ∂μ) := by
  intro μ d g A avg
  let r := pinnedExteriorRotation p s t R
  let P := fun q => r q*q
  let V := fun q => (r q)⁻¹*q
  let T := pairedPathTailExchange (X := Leaf SUtwo a n) cut
  let Q := T ∘ V
  have pP : MeasurePreserving P μ μ := pinned_exterior_rotation_preserving p s t R Rm
  have veq (q) : V q = (pinnedExteriorRotation p s t (fun z => (R z)⁻¹) q)*q := by
    unfold V r
    rw [pinned_exterior_rotation_inv]
  have vP : MeasurePreserving V μ μ := by
    rw [funext veq]
    exact pinned_exterior_rotation_preserving p s t _ Rm.inv
  have tP : MeasurePreserving T μ μ := paired_path_tail_preserving (trans n SUtwo a) cut
  have qP : MeasurePreserving Q μ μ := tP.comp vP
  have fixed (R₀) (q) : wilsonHistoryEnd p (pinnedExteriorRotation p s t R₀ q * q) =
      wilsonHistoryEnd p q := by
    let last : {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} :=
      ⟨Fin.last N,fun h => Nat.not_le_of_lt t.isLt h.2⟩
    exact congrFun (pinned_exterior_rotation_fixed p s t R₀ q) last
  have gp (q) : g (P q) = g q := by
    unfold g P r
    rw [fixed]
  have gq (q) : g (Q q) = -g q := by
    unfold g Q
    simp only [Function.comp_apply]
    unfold T
    rw [paired_path_tail_terminal,veq,fixed]
    exact (neg_sub _ _).symm
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have endM : Measurable (wilsonHistoryEnd (N := N) p) := by
    unfold wilsonHistoryEnd
    generalize Fin.last N = i
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have gb : BM g := (Replica.bm_comp fb endM.fst).sub (Replica.bm_comp fb endM.snd)
  have makeBM (F : (Fin N → WilsonSlicePair a n) → ℝ) (Fc : Continuous F) : BM F := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image Fc.abs).bddAbove
    exact ⟨Fc.measurable,C,fun q => hC ⟨q,Set.mem_univ _,rfl⟩⟩
  have rBM : BM (fun q => pinnedRotationBudget (r q)) :=
    Replica.bm_comp (φ := r) (makeBM pinnedRotationBudget pinned_rotation_budget_continuous)
      (pinned_exterior_rotation_measurable p s t R Rm)
  have ac : BM (fun q => pinnedTimeStripAction β p (V q) cut cut) :=
    Replica.bm_comp (φ := V) (makeBM _ (pinned_time_strip_action_continuous β p cut cut)) vP.measurable
  have ab : BM A := by
    have e : A = (fun q => β*pinnedRotationBudget (r q) -
        pinnedTimeStripAction β p (V q) cut cut * (-(2:ℝ)⁻¹)) := by
      funext q
      change β*pinnedRotationBudget (r q) + pinnedTimeStripAction β p (V q) cut cut / 2 =
        β*pinnedRotationBudget (r q) - pinnedTimeStripAction β p (V q) cut cut * (-(2:ℝ)⁻¹)
      ring
    rw [e]
    exact ((BM.const β).mul rBM).sub (ac.mul (BM.const (-(2:ℝ)⁻¹)))
  have point (q) : Real.exp (-A q/2)*d q ≤ √(d (P q)*d (Q q)) := by
    have S := pinned_symmetric_density hβ p q (r q)
      (pinned_exterior_rotation_terminal p s t R q) le_rfl
    have Qe : d (Q q) = Real.exp (-(pinnedTimeStripAction β p (V q) cut cut / 2)) * d (V q) :=
      pinned_tail_density hβ p (V q) cut
    rw [Qe,show d (P q) * (Real.exp (-(pinnedTimeStripAction β p (V q) cut cut / 2)) * d (V q)) =
      Real.exp (-(pinnedTimeStripAction β p (V q) cut cut / 2)) * (d (P q)*d (V q)) by ring,
      Real.sqrt_mul (Real.exp_pos _).le,← Real.exp_half]
    have e : Real.exp (-A q/2)*d q =
        Real.exp (-(pinnedTimeStripAction β p (V q) cut cut / 2)/2) *
          (Real.exp (-(β*pinnedRotationBudget (r q))/2)*d q) := by
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      unfold A pinnedRotationTailAction V r
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left S (Real.exp_pos _).le
  exact paired_odd_readout_loss_of_mean db gb ab (direct_path_nonneg hβ p) P Q pP qP gp gq point avg


/-- A separating collar pays only the two boundary discrepancies.
This is the native charge read from the already edited history. -/
theorem pinned_rotation_tail_action_le_collar {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (s t cut : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (C : Finset (Tile a n)) :
    let r := pinnedExteriorRotation p s t R q
    let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p (r⁻¹*q)
    let X := v cut.castSucc
    let Y := v cut.succ
    (∀ e ∉ C, X.1 e = X.2 e ∨ Y.1 e = Y.2 e) →
    pinnedRotationTailAction β p s t cut R q ≤ 388*β*(∑ j, pinnedSliceChordSq (r j)) +
      Real.sqrt (thermalCollarDistance β C X.1 X.2 * thermalCollarDistance β C Y.1 Y.2) := by
  intro r v X Y off
  have a := mul_le_mul_of_nonneg_left (pinned_rotation_budget_le_marked_chords r) hβ
  have b := thermal_strip_contact_bound hβ C X.1 X.2 Y.1 Y.2 off
  change β*pinnedRotationBudget r +
    β*(stripContact X.1 X.2 Y.1 Y.2+stripContact X.1 X.2 Y.1 Y.2)/2 ≤ _
  linarith only [a,b]

/-- The odd pairing acts on the actual vacuum-normalized transfer.
Its loss is measured against the terminal distinction of the true
pinned physical history. -/
theorem wilson_physical_transfer_loss_from_rotation_tail_mean {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (s t cut : Fin N)
    (R : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Fin N → WilsonSlicePair a n) (Rm : Measurable R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let A := pinnedRotationTailAction β p s t cut R
    (∫ q, |g q| * d q*A q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ P d g A avg
  have e := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb invariant
  change (∫ q, d q*g q ∂μ) = (P^[N]) f p.1 - (P^[N]) f p.2 at e
  rw [← e]
  exact pinned_rotation_tail_readout_loss hβ p s t cut R Rm f fb avg


/-- Exchange a shaped region around a readout at any slice.
Its signed mean includes precisely the actual straddlers of that
region. -/
theorem pinned_slice_readout_loss_from_contour_mean {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (safe : Disjoint R (pinnedDisagreement N p)) (i : Fin (N+1)) (S : Finset (Tile a n))
    (cover : ∀ e ∈ S, (i,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let node := fun q => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    let g := fun q => f (node q).1 - f (node q).2
    let A := fun q => pinnedContourLogAction β p q R
    (∫ q, |g q| * d q*A q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |∫ q, d q*g q ∂μ| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ d node g A avg
  let T := exchangePinnedHistory R
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have endM : Measurable node := by
    unfold node
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have gb : BM g := (Replica.bm_comp fb endM.fst).sub (Replica.bm_comp fb endM.snd)
  have ab : BM A := by
    have c : Continuous A := pinned_contour_log_action_continuous hβ p R
    obtain ⟨B,hB⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable,B,fun q => hB ⟨q,Set.mem_univ _,rfl⟩⟩
  have gT (q) : g (T q) = -g q := pinnedSliceRead_exchange p q R safe i S cover f localRead
  have d0 (q) : 0 ≤ d q := direct_path_nonneg hβ p q
  have point (q) : Real.exp (-A q/2)*d q ≤ √(d (id q)*d (T q)) := by
    have law : d (T q) = Real.exp (-A q)*d q := pinned_contour_log_density hβ p q R safe
    rw [id,law,show d q*(Real.exp (-A q)*d q) = Real.exp (-A q)*(d q)^2 by ring,
      Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (d0 q),← Real.exp_half]
  exact paired_odd_readout_loss_of_mean db gb ab d0 id T (MeasurePreserving.id μ)
    (exchangePinnedHistory_preserving R) (fun _ => rfl) gT point avg


/-- Exchange a shaped spacetime region containing the terminal
readout. The signed mean charges only the actual straddlers, even
if the source and the terminal readout occupy very different sets. -/
theorem wilson_physical_transfer_loss_from_contour_mean {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (safe : Disjoint R (pinnedDisagreement N p)) (S : Finset (Tile a n))
    (cover : ∀ e ∈ S, (Fin.last N,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := fun q => f (wilsonHistoryEnd p q).1 - f (wilsonHistoryEnd p q).2
    let A := fun q => pinnedContourLogAction β p q R
    (∫ q, |g q| * d q*A q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ P d g A avg
  have eq := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb invariant
  change (∫ q, d q*g q ∂μ) = (P^[N]) f p.1 - (P^[N]) f p.2 at eq
  rw [← eq]
  exact pinned_slice_readout_loss_from_contour_mean hβ p R safe (Fin.last N) S cover f fb localRead avg


/-- The physical readout may sit inside a padded history.
An arbitrary contour can then enclose just its support and stop
before the terminal vacuum. The integration of that extra row
leaves the physical readout exactly the same. -/
theorem wilson_physical_transfer_loss_from_interior_contour {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink (N+1) a n))
    (safe : Disjoint R (pinnedDisagreement (N+1) p)) (S : Finset (Tile a n))
    (cover : ∀ e ∈ S, ((Fin.last N).castSucc,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin (N+1) => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let d := wilsonHistoryDensity (N := N+1) (wilsonDirectPairRow β) p
    let node := fun q => Fin.cons (α := fun _ => WilsonSlicePair a n) p q (Fin.last N).castSucc
    let g := fun q => f (node q).1 - f (node q).2
    let A := fun q => pinnedContourLogAction β p q R
    (∫ q, |g q| * d q*A q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ P d node g A avg
  let read := fun x : WilsonSlicePair a n => f x.1-f x.2
  have rd : BM read := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have normal (x : WilsonSlicePair a n) :
      (∫ y, wilsonDirectPairRow β x y ∂ν.prod ν) = 1 := by
    unfold wilsonDirectPairRow
    rw [integral_prod_mul,temporal_row_normalized hβ,temporal_row_normalized hβ,mul_one]
  have marginal := wilson_history_penultimate_integral (ν.prod ν) (wilsonDirectPairRow β)
    (direct_pair_row_bm hβ) normal (N := N) p read rd
  have phys := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb invariant
  have eq : (∫ q, d q*g q ∂μ) = (P^[N]) f p.1 - (P^[N]) f p.2 :=
    marginal.trans phys
  rw [← eq]
  exact pinned_slice_readout_loss_from_contour_mean hβ p R safe (Fin.last N).castSucc
    S cover f fb localRead avg


set_option maxHeartbeats 1300000 in
/-- The exact readout stencil is a vacuum-free contour at the
penultimate slice. Its thermal mean controls the actual physical
transfer using only the straddling plaquettes. -/
theorem wilson_physical_transfer_loss_on_spatial_stencil {β C : ℝ} (hβ : 0 ≤ β)
    (depth : 0 < N) (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin (N+1) => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let d := wilsonHistoryDensity (N := N+1) (wilsonDirectPairRow β) p
    let i := (Fin.last N).castSucc
    let R := pinnedSliceContour i S
    let node := fun q => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    let g := fun q => f (node q).1 - f (node q).2
    let B := fun q => pinnedContourThermalBudget β p q R
    (∫ q, |g q| * d q*B q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ P d i R node g B avg
  have safe : Disjoint R (pinnedDisagreement (N+1) p) := by
    apply pinned_slice_contour_safe i S _ p
    intro eq
    have h : N = 0 := congrArg Fin.val eq
    omega
  have cover (e) (he : e ∈ S) : (i,e) ∈ R :=
    (mem_pinned_slice_contour i i S e).mpr ⟨rfl,he⟩
  have nodeM : Measurable node := by
    unfold node
    generalize i = j
    induction j using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have gb : BM g := (Replica.bm_comp fb nodeM.fst).sub (Replica.bm_comp fb nodeM.snd)
  have absB : BM (fun q => |g q|) := by
    obtain ⟨A,hA⟩ := gb.2
    exact ⟨gb.1.abs,A,fun q => by rw [abs_abs]; exact hA q⟩
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N+1)
    simpa only [mul_one] using h
  have bm (F : (Fin (N+1) → WilsonSlicePair a n) → ℝ) (fc : Continuous F) : BM F := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  let A := fun q => pinnedContourLogAction β p q R
  have Ab := bm A (pinned_contour_log_action_continuous hβ p R)
  have Bb := bm B (pinned_contour_thermal_budget_continuous hβ p R)
  have term (q) : |g q| * d q * A q ≤ |g q| * d q * B q :=
    mul_le_mul_of_nonneg_left (pinned_contour_log_action_le_thermal_budget hβ p q R)
      (mul_nonneg (abs_nonneg _) (direct_path_nonneg hβ p q))
  have cost := integral_mono (μ := μ) (((absB.mul db).mul Ab).int)
    (((absB.mul db).mul Bb).int) term
  exact wilson_physical_transfer_loss_from_interior_contour hβ p R safe S cover f fb localRead invariant
    (cost.trans avg)


set_option maxHeartbeats 1300000 in
/-- The local contour can use a measurable alignment selected from
the held history. The same pinned physical readout and density enter
the estimate, and only the contour charge is evaluated in the
selected frame. -/
theorem pinned_slice_readout_loss_from_selected_frame_mean {β C : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R : Finset (PinnedLink N a n)) (s t : Fin N)
    (inside : ∀ v ∈ R, s.val < v.1.val ∧ v.1.val ≤ t.val)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (cover : ∀ e ∈ S, (i,e) ∈ R)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let node := fun q => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    let g := fun q => f (node q).1-f (node q).2
    let u := fun q => U (pinnedTimeStripExterior p s t q)
    let A := fun q => pinnedContourLogAction β (pinnedStripRepaintPair (u q)⁻¹ p)
      (pinnedStripRepaint (u q)⁻¹ q) R
    (∫ q, |g q| * d q*A q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |∫ q, d q*g q ∂μ| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ d node g u A avg
  let T := fun q => exchangeTransportedPinnedContour (u q) R q
  have pres : MeasurePreserving T μ μ :=
    pinned_contour_selected_frame_preserving p s t R inside U Um
  have safe (q) : Disjoint R (pinnedDisagreement N (pinnedStripRepaintPair (u q)⁻¹ p)) :=
    pinned_contour_interval_safe _ s t R inside
  have gT (q) : g (T q) = -g q :=
    pinned_transported_contour_read_exchange (u q) p q R (safe q) i S cover f localRead invariant
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have nodeM : Measurable node := by
    unfold node
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have gb : BM g := (Replica.bm_comp fb nodeM.fst).sub (Replica.bm_comp fb nodeM.snd)
  have d0 (q) : 0 < d q := pinned_direct_history_density_pos hβ p q
  have law (q) : d (T q) = Real.exp (-A q)*d q :=
    pinned_contour_transported_log_density hβ (u q) p q R (safe q)
  have logc : Continuous (fun q => Real.log (d q)) :=
    (pinned_direct_history_density_continuous hβ p).log (fun q => (d0 q).ne')
  have logB : BM (fun q => Real.log (d q)) := by
    obtain ⟨M,hM⟩ := (isCompact_univ.image logc.abs).bddAbove
    exact ⟨logc.measurable,M,fun q => hM ⟨q,Set.mem_univ _,rfl⟩⟩
  have ab : BM A := by
    have eq : A = fun q => Real.log (d q) - Real.log (d (T q)) := by
      funext q
      rw [law,Real.log_mul (Real.exp_pos _).ne' (d0 q).ne',Real.log_exp]
      ring
    rw [eq]
    exact logB.sub (Replica.bm_comp logB pres.measurable)
  have point (q) : Real.exp (-A q/2)*d q ≤ √(d (id q)*d (T q)) := by
    rw [id,law,show d q*(Real.exp (-A q)*d q) = Real.exp (-A q)*(d q)^2 by ring,
      Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_sq (d0 q).le,← Real.exp_half]
  exact paired_odd_readout_loss_of_mean db gb ab (fun q => (d0 q).le) id T
    (MeasurePreserving.id μ) pres (fun _ => rfl) gT point avg

/-- The concrete readout contour uses the ordered return frame read
from the preceding held slice. The adjacent spacetime plaquettes
are charged in that frame and the final vacuum lies outside. -/
theorem wilson_physical_transfer_loss_from_held_return_frame {β C : ℝ} (hβ : 0 ≤ β)
    (depth : 0 < N) (b : Site n) (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ (u : Thread SUtwo a n) X, f (repaint a X u) = f X) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin (N+1) => ν.prod ν)
    let P := ratio ν (heatR a β) (top ν (heatR a β))
    let d := wilsonHistoryDensity (N := N+1) (wilsonDirectPairRow β) p
    let i := (Fin.last N).castSucc
    let j : Fin (N+1) := ⟨N-1,by omega⟩
    let R := pinnedSliceContour i S
    let node := fun q k => Fin.cons (α := fun _ => WilsonSlicePair a n) p q k
    let g := fun q => f (node q i).1 - f (node q i).2
    let u := fun q => returnSliceFrame b (node q j.castSucc)
    let B := fun q => pinnedContourThermalBudget β (pinnedStripRepaintPair (u q)⁻¹ p)
      (pinnedStripRepaint (u q)⁻¹ q) R
    (∫ q, |g q| * d q*B q ∂μ) ≤ C*(∫ q, |g q| * d q ∂μ) →
    |(P^[N]) f p.1 - (P^[N]) f p.2| ≤
      (1-Real.exp (-C)/2)*(∫ q, |g q| * d q ∂μ) := by
  intro ν μ P d i j R node g u B avg
  let t := Fin.last N
  let held : {k : Fin (N+2) // ¬ (j.val < k.val ∧ k.val ≤ t.val)} :=
    ⟨j.castSucc,by simp⟩
  let U := fun z : ({k : Fin (N+2) // ¬ (j.val < k.val ∧ k.val ≤ t.val)} → WilsonSlicePair a n) =>
    returnSliceFrame b (z held)
  have ev : Measurable (fun z : ({k : Fin (N+2) // ¬ (j.val < k.val ∧ k.val ≤ t.val)} → WilsonSlicePair a n) =>
    z held) := measurable_pi_apply held
  have Um : Measurable U := (return_slice_frame_continuous b).measurable.comp ev
  have inside (v) (hv : v ∈ R) : j.val < v.1.val ∧ v.1.val ≤ t.val := by
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp hv
    rw [← eq]
    change N-1 < N ∧ N ≤ N
    omega
  have cover (e) (he : e ∈ S) : (i,e) ∈ R :=
    (mem_pinned_slice_contour i i S e).mpr ⟨rfl,he⟩
  let A := fun q => pinnedContourLogAction β (pinnedStripRepaintPair (u q)⁻¹ p)
    (pinnedStripRepaint (u q)⁻¹ q) R
  have nodeM (k) : Measurable (fun q => node q k) := by
    unfold node
    induction k using Fin.cases with
    | zero => exact measurable_const
    | succ k => exact measurable_pi_apply k
  have uM : Measurable u := (return_slice_frame_continuous b).measurable.comp (nodeM j.castSucc)
  let edit := fun q : Fin (N+1) → WilsonSlicePair a n =>
    (pinnedStripRepaintPair (u q)⁻¹ p,pinnedStripRepaint (u q)⁻¹ q)
  have editM : Measurable edit := by
    have c := (pinned_strip_repaint_pair_continuous (a := a) (n := n)).measurable
    apply Measurable.prodMk
    · exact c.comp (uM.inv.prodMk measurable_const)
    · apply measurable_pi_lambda
      intro k
      exact c.comp (uM.inv.prodMk (measurable_pi_apply k))
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N+1)
    simpa only [mul_one] using h
  have gb : BM g := (Replica.bm_comp fb (nodeM i).fst).sub (Replica.bm_comp fb (nodeM i).snd)
  have wb : BM (fun q => |g q|) := by
    obtain ⟨M,hM⟩ := gb.2
    exact ⟨gb.1.abs,M,fun q => by rw [abs_abs]; exact hM q⟩
  have aB : BM A := by
    have gc : Continuous (fun v : WilsonSlicePair a n × (Fin (N+1) → WilsonSlicePair a n) =>
        pinnedContourLogAction β v.1 v.2 R) := pinned_contour_joint_log_action_continuous hβ R
    obtain ⟨M,hM⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact Replica.bm_comp (φ := edit)
      ⟨gc.measurable,M,fun v => hM ⟨v,Set.mem_univ _,rfl⟩⟩ editM
  have bB : BM B := by
    have gc : Continuous (fun v : WilsonSlicePair a n × (Fin (N+1) → WilsonSlicePair a n) =>
        pinnedContourThermalBudget β v.1 v.2 R) := pinned_contour_joint_thermal_budget_continuous hβ R
    obtain ⟨M,hM⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact Replica.bm_comp (φ := edit)
      ⟨gc.measurable,M,fun v => hM ⟨v,Set.mem_univ _,rfl⟩⟩ editM
  have wp (q) : |g q| * d q * A q ≤ |g q| * d q * B q :=
    mul_le_mul_of_nonneg_left (pinned_contour_log_action_le_thermal_budget hβ _ _ R)
      (mul_nonneg (abs_nonneg _) (direct_path_nonneg hβ p q))
  have cost := integral_mono (μ := μ) (((wb.mul db).mul aB).int) (((wb.mul db).mul bB).int) wp
  have loss := pinned_slice_readout_loss_from_selected_frame_mean hβ p R j t inside U Um i S cover
    f fb localRead invariant (cost.trans avg)
  let read := fun x : WilsonSlicePair a n => f x.1-f x.2
  have rd : BM read := (Replica.bm_comp fb measurable_fst).sub (Replica.bm_comp fb measurable_snd)
  have normal (x : WilsonSlicePair a n) :
      (∫ y, wilsonDirectPairRow β x y ∂ν.prod ν) = 1 := by
    unfold wilsonDirectPairRow
    rw [integral_prod_mul,temporal_row_normalized hβ,temporal_row_normalized hβ,mul_one]
  have marginal := wilson_history_penultimate_integral (ν.prod ν) (wilsonDirectPairRow β)
    (direct_pair_row_bm hβ) normal (N := N) p read rd
  have phys := wilson_pinned_read_is_physical_transfer (N := N) hβ p fb invariant
  have eq : (∫ q, d q*g q ∂μ) = (P^[N]) f p.1 - (P^[N]) f p.2 :=
    marginal.trans phys
  rw [← eq]
  exact loss

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin Orient
open scoped Quaternion BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The central difference of three Wilson prices uses the actual
holonomy increments. The original curvature multiplies the sum of
the two increments, so they can cancel before a norm is taken. -/
theorem symmetric_price_holonomy_polarization (x p q : SUtwo.El) :
    let f : ℍ[ℝ] := lift x
    let dp : ℍ[ℝ] := lift p - f
    let dq : ℍ[ℝ] := lift q - f
    SUtwo.price p + SUtwo.price q - 2*SUtwo.price x =
      (‖dp‖^2+‖dq‖^2)/2 + inner ℝ (f-1) (dp+dq) := by
  intro f dp dq
  have hp := norm_add_sq_real (f-1) dp
  have hq := norm_add_sq_real (f-1) dq
  have ps : f-1+dp = (lift p : ℍ[ℝ])-1 := by unfold dp; abel
  have qs : f-1+dq = (lift q : ℍ[ℝ])-1 := by unfold dq; abel
  rw [ps,lift_sub_one_sq] at hp
  rw [qs,lift_sub_one_sq] at hq
  have hf : ‖f-1‖^2 = 2*SUtwo.price x := lift_sub_one_sq x
  rw [inner_add_right]
  linarith only [hp,hq,hf]

theorem symmetric_price_le_holonomy_cost (x p q : SUtwo.El) :
    let f : ℍ[ℝ] := lift x
    let dp : ℍ[ℝ] := lift p - f
    let dq : ℍ[ℝ] := lift q - f
    SUtwo.price p + SUtwo.price q - 2*SUtwo.price x ≤
      (‖dp‖^2+‖dq‖^2)/2 + ‖f-1‖*‖dp+dq‖ := by
  intro f dp dq
  have h : inner ℝ (f-1) (dp+dq) ≤ ‖f-1‖*‖dp+dq‖ :=
    (le_abs_self (inner ℝ (f-1) (dp+dq))).trans (abs_real_inner_le_norm (f-1) (dp+dq))
  rw [symmetric_price_holonomy_polarization]
  exact add_le_add le_rfl h

/-- The spatial cost compares the edited faces after putting them
back in the original frame. The comparison repaints have no action. -/
def spatialBasedEditBudget (X P Q : Leaf SUtwo a n) (u v : Thread SUtwo a n) : ℝ :=
  ∑ f : SmallFace a n,
    let x : ℍ[ℝ] := lift (smallLoop a X f)
    let dp : ℍ[ℝ] := lift (smallLoop a (repaint a P u) f)-x
    let dq : ℍ[ℝ] := lift (smallLoop a (repaint a Q v) f)-x
    (‖dp‖^2+‖dq‖^2)/2 + ‖x-1‖*‖dp+dq‖


/-- Once the common faces have the same based holonomy, the
spatial bill is supported exactly on the chosen defect roster. -/
theorem spatial_based_edit_budget_eq_on_defects
    (X P Q : Leaf SUtwo a n) (u v : Thread SUtwo a n) (J : Finset (SmallFace a n))
    (common : ∀ f ∉ J,
      smallLoop a (repaint a P u) f = smallLoop a X f ∧
      smallLoop a (repaint a Q v) f = smallLoop a X f) :
    spatialBasedEditBudget X P Q u v =
      ∑ f ∈ J,
        let x : ℍ[ℝ] := lift (smallLoop a X f)
        let dp : ℍ[ℝ] := lift (smallLoop a (repaint a P u) f)-x
        let dq : ℍ[ℝ] := lift (smallLoop a (repaint a Q v) f)-x
        (‖dp‖^2+‖dq‖^2)/2 + ‖x-1‖*‖dp+dq‖ := by
  classical
  unfold spatialBasedEditBudget
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ outside
  obtain ⟨hp,hq⟩ := common f outside
  simp [hp,hq]


theorem potential_symmetric_le_based_edit_budget (X P Q : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    Slice.potential a P+Slice.potential a Q-2*Slice.potential a X ≤
      spatialBasedEditBudget X P Q u v := by
  rw [← Slice.cost_same a P u,← Slice.cost_same a Q v]
  unfold Slice.potential spatialBasedEditBudget
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun f _ => symmetric_price_le_holonomy_cost _ _ _

/-- Use the actual face cost on the two spatial boundary leaves and
the incremental, commuting taper cost in the temporal plaquettes. -/
def openSlabBasedEditBudget (r s X Y : Leaf SUtwo a n)
    (ux vx uy vy : Thread SUtwo a n) : ℝ :=
  (spatialBasedEditBudget X (r*X) (r⁻¹*X) ux vx +
    spatialBasedEditBudget Y (s*Y) (s⁻¹*Y) uy vy)/2 +
  ∑ e : Tile a n, ‖(lift (r e) : ℍ[ℝ])-lift (s e)‖^2

theorem open_slab_symmetric_le_based_edit_budget (r s X Y : Leaf SUtwo a n)
    (ux vx uy vy : Thread SUtwo a n) (commutes : ∀ e : Tile a n, Commute (r e) (s e)) :
    openWilsonSlabAction (r*X) (s*Y) + openWilsonSlabAction (r⁻¹*X) (s⁻¹*Y) -
      2*openWilsonSlabAction X Y ≤ openSlabBasedEditBudget r s X Y ux vx uy vy := by
  have hx := potential_symmetric_le_based_edit_budget X (r*X) (r⁻¹*X) ux vx
  have hy := potential_symmetric_le_based_edit_budget Y (s*Y) (s⁻¹*Y) uy vy
  have t : Slice.transition a (r*X) (s*Y) 1 + Slice.transition a (r⁻¹*X) (s⁻¹*Y) 1 -
      2*Slice.transition a X Y 1 ≤ ∑ e : Tile a n, ‖(lift (r e) : ℍ[ℝ])-lift (s e)‖^2 := by
    unfold Slice.transition
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hc : Commute (r e) (temporalRotationAtSource (1 : Thread SUtwo a n) s e) := by
      simpa only [temporalRotationAtSource,Pi.one_apply,inv_one,one_mul,mul_one] using commutes e
    have ht := circle_temporal_price_central r s X Y 1 e hc
    simp only [temporalRotationAtSource,connect,bridgeRotateLeaf,Pi.mul_apply,Pi.inv_apply,
      Pi.one_apply,inv_one,one_mul,mul_one] at ht ⊢
    exact (le_abs_self _).trans ht
  unfold openWilsonSlabAction openSlabBasedEditBudget
  linarith only [hx,hy,t]

/-- The sharper budget on the physical pinned history retains both
replica rows, both spatial half weights, and every temporal increment. -/
def pinnedBasedEditBudget (p : WilsonSlicePair a n) (q r : Fin N → WilsonSlicePair a n)
    (u₁ v₁ u₂ v₂ : Fin (N+1) → Thread SUtwo a n) : ℝ :=
  let z := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  let T := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
  ∑ j : Fin N,
    (openSlabBasedEditBudget (T j.castSucc).1 (T j.succ).1 (z j.castSucc).1 (z j.succ).1
      (u₁ j.castSucc) (v₁ j.castSucc) (u₁ j.succ) (v₁ j.succ) +
    openSlabBasedEditBudget (T j.castSucc).2 (T j.succ).2 (z j.castSucc).2 (z j.succ).2
      (u₂ j.castSucc) (v₂ j.castSucc) (u₂ j.succ) (v₂ j.succ))

theorem pinned_symmetric_action_le_based_edit_budget
    (p : WilsonSlicePair a n) (q r : Fin N → WilsonSlicePair a n)
    (u₁ v₁ u₂ v₂ : Fin (N+1) → Thread SUtwo a n)
    (commutes : let T := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
      ∀ j : Fin N, ∀ e : Tile a n, Commute ((T j.castSucc).1 e) ((T j.succ).1 e) ∧
        Commute ((T j.castSucc).2 e) ((T j.succ).2 e)) :
    pinnedWilsonAction p (r*q) + pinnedWilsonAction p (r⁻¹*q) - 2*pinnedWilsonAction p q ≤
      pinnedBasedEditBudget p q r u₁ v₁ u₂ v₂ := by
  let z := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
  let T := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
  have ep (i : Fin (N+1)) : Fin.cons (α := fun _ => WilsonSlicePair a n) p (r*q) i = T i*z i := by
    induction i using Fin.cases with
    | zero => simp [T,z]
    | succ j => rfl
  have em (i : Fin (N+1)) : Fin.cons (α := fun _ => WilsonSlicePair a n) p (r⁻¹*q) i = (T i)⁻¹*z i := by
    induction i using Fin.cases with
    | zero => simp [T,z]
    | succ j => rfl
  unfold pinnedWilsonAction pinnedBasedEditBudget
  simp only [ep,em]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp := open_slab_symmetric_le_based_edit_budget (T j.castSucc).1 (T j.succ).1
    (z j.castSucc).1 (z j.succ).1 (u₁ j.castSucc) (v₁ j.castSucc) (u₁ j.succ) (v₁ j.succ)
    (fun e => (commutes j e).1)
  have hm := open_slab_symmetric_le_based_edit_budget (T j.castSucc).2 (T j.succ).2
    (z j.castSucc).2 (z j.succ).2 (u₂ j.castSucc) (v₂ j.castSucc) (u₂ j.succ) (v₂ j.succ)
    (fun e => (commutes j e).2)
  change _ ≤ openSlabBasedEditBudget (T j.castSucc).1 (T j.succ).1 (z j.castSucc).1 (z j.succ).1
      (u₁ j.castSucc) (v₁ j.castSucc) (u₁ j.succ) (v₁ j.succ) +
    openSlabBasedEditBudget (T j.castSucc).2 (T j.succ).2 (z j.castSucc).2 (z j.succ).2
      (u₂ j.castSucc) (v₂ j.castSucc) (u₂ j.succ) (v₂ j.succ)
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv]
  linarith only [hp,hm]


/-- The original pinned density pays the true spatial holonomy budget.
The two endpoint normalizers agree because the actual edit fixes the
terminal slice. The comparison gauges do not enter either density. -/
theorem pinned_symmetric_density_from_based_budget {β B : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q r : Fin N → WilsonSlicePair a n)
    (u₁ v₁ u₂ v₂ : Fin (N+1) → Thread SUtwo a n)
    (commutes : let T := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 r
      ∀ j : Fin N, ∀ e : Tile a n, Commute ((T j.castSucc).1 e) ((T j.succ).1 e) ∧
        Commute ((T j.castSucc).2 e) ((T j.succ).2 e))
    (fixed : ∀ j : Fin N, j.succ = Fin.last N → r j = 1)
    (budget : β*pinnedBasedEditBudget p q r u₁ v₁ u₂ v₂ ≤ B) :
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    Real.exp (-B/2)*d q ≤ √(d (r*q)*d (r⁻¹*q)) := by
  intro d
  have endP : wilsonHistoryEnd p (r*q) = wilsonHistoryEnd p q := by
    unfold wilsonHistoryEnd
    generalize (Fin.last N) = i at fixed ⊢
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ,Pi.mul_apply,fixed j rfl,one_mul]
  have endQ : wilsonHistoryEnd p (r⁻¹*q) = wilsonHistoryEnd p q := by
    unfold wilsonHistoryEnd
    generalize (Fin.last N) = i at fixed ⊢
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ,Pi.mul_apply,Pi.inv_apply,fixed j rfl,inv_one,one_mul]
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let e := wilsonHistoryEnd p q
  let Z := h e.1 / (lam μ k ^ N * h p.1) * (h e.2 / (lam μ k ^ N * h p.2))
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  have z0 : 0 ≤ Z := by
    exact mul_nonneg (div_nonneg (G.weight.pos _).le
      (mul_nonneg (pow_nonneg G.lam_pos.le _) (G.weight.pos _).le))
      (div_nonneg (G.weight.pos _).le (mul_nonneg (pow_nonneg G.lam_pos.le _) (G.weight.pos _).le))
  have eq : d q = Z * Real.exp (-β*pinnedWilsonAction p q) := pinned_history_density_action hβ p q
  have ep : d (r*q) = Z * Real.exp (-β*pinnedWilsonAction p (r*q)) := by
    have hp := pinned_history_density_action hβ p (r*q)
    dsimp only at hp
    rw [endP] at hp
    exact hp
  have em : d (r⁻¹*q) = Z * Real.exp (-β*pinnedWilsonAction p (r⁻¹*q)) := by
    have hm := pinned_history_density_action hβ p (r⁻¹*q)
    dsimp only at hm
    rw [endQ] at hm
    exact hm
  rw [eq,ep,em]
  rw [show (Z * Real.exp (-β*pinnedWilsonAction p (r*q))) *
      (Z * Real.exp (-β*pinnedWilsonAction p (r⁻¹*q))) =
        Z^2 * (Real.exp (-β*pinnedWilsonAction p (r*q))*Real.exp (-β*pinnedWilsonAction p (r⁻¹*q)))
        by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq z0,← Real.exp_add,← Real.exp_half,
      mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ z0
  apply Real.exp_le_exp.mpr
  have gain := (mul_le_mul_of_nonneg_left
    (pinned_symmetric_action_le_based_edit_budget p q r u₁ v₁ u₂ v₂ commutes) hβ).trans budget
  linarith only [gain]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Pay the completed source cut by an inverse pair of physical rotations.
This compares the full vacuum-stationary densities, so the completed
exchange may swap the parent. The rotation part leaves that parent fixed. -/
theorem selected_shell_paired_rotation_payment {β C : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n)) (U : ShellInteriorField S → Thread SUtwo a n)
    (Um : Measurable U) (safe : ∀ e : Tile a n, (0,e) ∉ S)
    (r : PairedHistory N a n → Fin N → WilsonSlicePair a n)
    (u₁ v₁ u₂ v₂ : PairedHistory N a n → Fin (N+1) → Thread SUtwo a n)
    (commutes : ∀ z, let T := Fin.cons (α := fun _ => WilsonSlicePair a n) 1 (r z)
      ∀ j : Fin N, ∀ e : Tile a n, Commute ((T j.castSucc).1 e) ((T j.succ).1 e) ∧
        Commute ((T j.castSucc).2 e) ((T j.succ).2 e))
    (fixed : ∀ z j, j.succ = Fin.last N → r z j = 1)
    (B : PairedHistory N a n → ℝ) (Bb : BM B)
    (bill : ∀ z, β*pinnedBasedEditBudget z.1 z.2 (r z) (u₁ z) (v₁ z) (u₂ z) (v₂ z) ≤ B z)
    (g : PairedHistory N a n → ℝ) (gb : BM g) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    let P (z : PairedHistory N a n) := (z.1,r z*z.2)
    let V (z : PairedHistory N a n) := (z.1,(r z)⁻¹*z.2)
    let T := exchangeSelectedShell S U
    MeasurePreserving P base base → MeasurePreserving V base base →
    (∀ z, g (P z) = g z ∧ g (V z) = g z) →
    (∀ z, g (T z) = -g z) →
    (∫ z,|g z| * (B z+selectedShellLogAction β S U (V z)) ∂μ) ≤
      C*(∫ z,|g z| ∂μ) →
    |∫ z,g z ∂μ| ≤ (1-Real.exp (-C)/2)*(∫ z,|g z| ∂μ) := by
  intro μ ν ρ base P V T pP vP reads odd mean
  let Q := T ∘ V
  let A (z : PairedHistory N a n) := B z+selectedShellLogAction β S U (V z)
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let _ : IsProbabilityMeasure ρ := (temporal_kernel_ground (a := a) (n := n) hβ).wilson_vacuum_probability
  let _ : IsProbabilityMeasure base := by unfold base; infer_instance
  have tP : MeasurePreserving T base base := exchange_selected_shell_preserving hβ S U Um
  have qP : MeasurePreserving Q base base := tP.comp vP
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (z) : 0 ≤ d z := direct_path_nonneg hβ z.1 z.2
  have cs := Replica.bm_comp (selected_shell_log_action_bm hβ S U Um) vP.measurable
  have ab : BM A := by
    obtain ⟨K,hK⟩ := Bb.2
    obtain ⟨L,hL⟩ := cs.2
    exact ⟨Bb.1.add cs.1,K+L,fun z => (abs_add_le _ _).trans (add_le_add (hK z) (hL z))⟩
  have point (z : PairedHistory N a n) : Real.exp (-A z/2)*d z ≤ √(d (P z)*d (Q z)) := by
    have h := pinned_symmetric_density_from_based_budget hβ z.1 z.2 (r z)
      (u₁ z) (v₁ z) (u₂ z) (v₂ z) (commutes z) (fixed z) (bill z)
    change Real.exp (-B z/2)*d z ≤ √(d (P z)*d (V z)) at h
    have q : d (Q z) = Real.exp (-selectedShellLogAction β S U (V z))*d (V z) :=
      selected_shell_log_density hβ S U safe (V z)
    rw [q,mul_left_comm,Real.sqrt_mul (Real.exp_nonneg _),← Real.exp_half]
    rw [show -A z/2 = -selectedShellLogAction β S U (V z)/2 + -B z/2 by unfold A; ring,
      Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  have integrate (f : PairedHistory N a n → ℝ) :
      (∫ z,f z ∂μ) = ∫ z,d z*f z ∂base := by
    change (∫ z, f z ∂base.withDensity (fun z => ENNReal.ofReal (d z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul db.1.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (d0 _),smul_eq_mul]
  change (∫ z, |g z| * A z ∂μ) ≤ _ at mean
  rw [integrate,integrate] at mean
  simp_rw [show ∀ z, d z*(|g z| * A z) = |g z| * d z*A z by intro; ring,
    show ∀ z, d z*|g z| = |g z| * d z by intro; ring] at mean
  have paid := paired_odd_readout_loss_of_mean db gb ab d0 P Q pP qP
    (fun z => (reads z).1) (fun z => (odd (V z)).trans (congrArg Neg.neg (reads z).2)) point mean
  rw [integrate,integrate]
  simpa only [mul_comm (d _) (|g _|)] using paid


local instance rotationShellInteriorDecidable (R : Finset (PinnedLink N a n)) :
    DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-- Compute a rotation only from the held shell, and act only on
free links. Unlike a mask by time slices, this can act on free
partners at a source face's own date. -/
def heldShellMaskedRotation (S : Finset (PinnedLink N a n))
    (U : ShellInteriorField S → Fin N → WilsonSlicePair a n)
    (z : PairedHistory N a n) (j : Fin N) : WilsonSlicePair a n :=
  let x := ((joinStationaryShell S).symm z).1
  (fun e => if (j.succ,e) ∈ S then 1 else (U x j).1 e,
    fun e => if (j.succ,e) ∈ S then 1 else (U x j).2 e)

set_option maxHeartbeats 800000 in
/-- Conditional left multiplication of the free coordinates preserves
the physical Haar reference with its actual vacuum parent. The choice
of rotation may use all held history links. -/
theorem held_shell_masked_rotation_preserving {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n))
    (U : ShellInteriorField S → Fin N → WilsonSlicePair a n) (Um : Measurable U) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (fun z : PairedHistory N a n => (z.1,heldShellMaskedRotation S U z*z.2))
      base base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let I := {v // wilsonShellInterior S v}
  let J := {v // ¬ wilsonShellInterior S v}
  let Y := WilsonSlicePair a n × (J → WilsonPairedLink)
  let interior := Measure.pi (fun _ : I => θ)
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : J => θ)
  let R (x : ShellInteriorField S) (l : J) : WilsonPairedLink :=
    ((U x l.1.1).1 l.1.2,(U x l.1.1).2 l.1.2)
  let T (x : ShellInteriorField S) (y : Y) := (y.1,fun l => R x l*y.2 l)
  have Rm (l : J) : Measurable (fun x => R x l) := by
    have m := (measurable_pi_apply l.1.1).comp Um
    exact ((measurable_pi_apply l.1.2).comp m.fst).prodMk ((measurable_pi_apply l.1.2).comp m.snd)
  have Tm : Measurable (fun xy : ShellInteriorField S × Y => T xy.1 xy.2) := by
    exact measurable_snd.fst.prodMk (measurable_pi_lambda _ fun l =>
      ((Rm l).comp measurable_fst).mul ((measurable_pi_apply l).comp measurable_snd.snd))
  have Tp (x : ShellInteriorField S) : MeasurePreserving (T x) exterior exterior := by
    exact (MeasurePreserving.id (ρ.prod ρ)).prod (measurePreserving_pi _ _ fun l =>
      measurePreserving_mul_left θ (R x l))
  have skew := (MeasurePreserving.id interior).skew_product (g := T) (μc := exterior) (μd := exterior)
    Tm (Eventually.of_forall fun x => (Tp x).map_eq)
  let joint := joinStationaryShell S
  have jp := join_stationary_shell_preserving S (ρ.prod ρ)
  have form (z : PairedHistory N a n) :
      (z.1,heldShellMaskedRotation S U z*z.2) = joint ((joint.symm z).1,T (joint.symm z).1 (joint.symm z).2) := by
    rcases joint.surjective z with ⟨⟨x,y⟩,rfl⟩
    simp only [MeasurableEquiv.symm_apply_apply]
    let G := Equiv.piEquivPiSubtypeProd (wilsonShellInterior S) (fun _ => WilsonPairedLink)
    have coords (j : Fin N) (e : Tile a n) :
        (((heldShellMaskedRotation S U (joint (x,y))* (joint (x,y)).2) j).1 e,
          ((heldShellMaskedRotation S U (joint (x,y))* (joint (x,y)).2) j).2 e) =
          G.symm (x,(T x y).2) (j,e) := by
      have xeq : ((joinStationaryShell S).symm (joint (x,y))).1 = x := by
        unfold joint
        rw [(joinStationaryShell S).symm_apply_apply]
      unfold heldShellMaskedRotation
      rw [xeq]
      simp only [Pi.mul_apply,Prod.fst_mul,Prod.snd_mul]
      change ((if (j.succ,e) ∈ S then 1 else (U x j).1 e)*(G.symm (x,y.2) (j,e)).1,
        (if (j.succ,e) ∈ S then 1 else (U x j).2 e)*(G.symm (x,y.2) (j,e)).2) =
        G.symm (x,(T x y).2) (j,e)
      by_cases h : wilsonShellInterior S (j,e)
      · simp [G,Equiv.piEquivPiSubtypeProd_symm_apply,h]
      · simp [G,Equiv.piEquivPiSubtypeProd_symm_apply,h,T,R]; rfl
    refine Prod.ext ?_ ?_
    · rfl
    · funext j
      exact Prod.ext (funext fun e => congrArg Prod.fst (coords j e))
        (funext fun e => congrArg Prod.snd (coords j e))
  rw [funext form]
  exact jp.comp (skew.comp jp.symm)


theorem held_shell_masked_rotation_inv
    (S : Finset (PinnedLink N a n))
    (U : ShellInteriorField S → Fin N → WilsonSlicePair a n) (z : PairedHistory N a n) :
    heldShellMaskedRotation S (fun x => (U x)⁻¹) z = (heldShellMaskedRotation S U z)⁻¹ := by
  funext j
  apply Prod.ext <;> funext e <;>
    by_cases h : (j.succ,e) ∈ S <;>
    simp [heldShellMaskedRotation,h,Pi.inv_apply,Prod.fst_inv,Prod.snd_inv]

theorem held_shell_masked_rotation_fixes
    (S : Finset (PinnedLink N a n))
    (U : ShellInteriorField S → Fin N → WilsonSlicePair a n)
    (z : PairedHistory N a n) (v : PinnedLink N a n) (hv : v ∈ S) :
    pinnedHistoryLink z.1 (heldShellMaskedRotation S U z*z.2) v =
      pinnedHistoryLink z.1 z.2 v := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [pinnedHistoryLink,heldShellMaskedRotation,Pi.mul_apply,Prod.fst_mul,Prod.snd_mul,hv]

/-- The inverse edit uses the very same held read to select its
physical rotations, and preserves the same reference law. -/
theorem held_shell_masked_inverse_rotation_preserving {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (PinnedLink N a n))
    (U : ShellInteriorField S → Fin N → WilsonSlicePair a n) (Um : Measurable U) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    MeasurePreserving (fun z : PairedHistory N a n => (z.1,(heldShellMaskedRotation S U z)⁻¹*z.2))
      base base := by
  simpa only [held_shell_masked_rotation_inv] using
    held_shell_masked_rotation_preserving hβ S (fun x => (U x)⁻¹) Um.inv

end
end Foundations.Substitutions.WilsonTick

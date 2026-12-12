import Foundations.Substitutions.WilsonTick.FieldContinuumResidualReadout
import Foundations.Substitutions.WilsonTick.FieldContinuumContactPaths
import Foundations.Substitutions.WilsonTick.Center

/-! Transport the residual of the matched Wilson sweep through its
actual plaquette dependencies. The incoming disagreement is charged
at every read occurrence, at the native cut. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations YM.RG
open Orient
open scoped BigOperators Quaternion Matrix.Norms.Frobenius

noncomputable section

variable {a : Axis} {n : Side}

/-- A staple reads the other three links on each incident face. The
indices are retained so repeated reads have their actual multiplicity. -/
def stapleRead (l : Edge (Site n)) (p : Face (Per n)) (j : Fin 4) : Edge (Site n) :=
  flink p (pos l p + j)

/-- Squared incoming discrepancy on the exact reads of a staple. -/
def stapleReadBudget (β : ℝ) (U V : Config SUtwo n) (l : Edge (Site n)) : ℝ :=
  ∑ p ∈ through l, ∑ j ∈ ({1,2,3} : Finset (Fin 4)),
    β^2 * dlink U V (stapleRead l p j)^2

theorem staple_read_budget_nonneg (β : ℝ) (U V : Config SUtwo n) (l : Edge (Site n)) :
    0 ≤ stapleReadBudget β U V l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- At any cutoff the local score change is paid by at most six
plaquette occurrences with three incoming link reads apiece. -/
theorem staple_read_budget_controls_score (β : ℝ)
    (U V : Config SUtwo n) (l : Edge (Site n)) :
    β^2 * ‖sq V l - sq U l‖^2 ≤ 9 * stapleReadBudget β U V l := by
  let B := stapleReadBudget β U V l
  have h := center_sq U V (through l) (pos l) (β := β^2) (sq_nonneg β)
  change β^2 * ‖stapleSum U l - stapleSum V l‖^2 ≤ 3 * ((through l).card : ℝ) * B at h
  have convertNorm : ‖stapleSum U l - stapleSum V l‖ =
      Real.sqrt 2 * ‖sq U l-sq V l‖ := by
    rw [stapleSum_q,stapleSum_q]
    exact SU2.φ_dist _ _
  rw [convertNorm,mul_pow,Real.sq_sqrt (by norm_num),norm_sub_rev (sq U l) (sq V l)] at h
  change _ ≤ 9*B
  have hcard : ((through l).card : ℝ) ≤ 6 := by exact_mod_cast wilson_through_card_six l
  have hB := staple_read_budget_nonneg β U V l
  nlinarith only [h,mul_le_mul_of_nonneg_right hcard hB]

/-- Without an incoming disagreement on one of the staple reads,
the two child laws have the same score, and the link is selected. -/
theorem wilson_anchor_selected_of_agree_on_staple (β : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (F G : Circle SUtwo a n) (t : Per n) (c : Flat a × (Flat a → Fin 3))
    (e : Tile a n) (hc : bridgeCellClass e = c)
    (agree : let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
      ∀ p ∈ through l, ∀ j ∈ ({1,2,3} : Finset (Fin 4)),
        chain a F (stapleRead l p j) = chain a G (stapleRead l p j)) :
    e ∈ wilsonCommonAnchorLinks β R F G t c := by
  classical
  let W := chain a F
  let Z := chain a G
  let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
  have budget_zero : stapleReadBudget β W Z l = 0 := by
    unfold stapleReadBudget
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro j hj
    rw [dlink_shared W Z _ (agree p hp j hj),zero_pow (by norm_num),mul_zero]
  have bound := staple_read_budget_controls_score β W Z l
  rw [budget_zero,mul_zero] at bound
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hc,?_⟩
  exact bound.trans (mul_nonneg hR (zero_le_one.trans (le_max_left _ _)))

/-- For every readout, the influence weight on links missed at the
current cut is paid by disagreements from the preceding staple reads.
The denominator uses the actual source staple, with a floor for weak
staples. -/
theorem wilson_unmatched_influence_le_staple_reads (β : ℝ) {R : ℝ} (hR : 0 < R)
    (F G : Circle SUtwo a n) (t : Per n) (c : Flat a × (Flat a → Fin 3))
    (w : Tile a n → ℝ) :
    let W := chain a F
    let Z := chain a G
    let l := fun e : Tile a n => (plane a (t+1) e.1,e.2.val)
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let S := wilsonCommonAnchorLinks β R F G t c
    (∑ e ∈ B \ S, (w e)^2/2) ≤
      (9 / (2*R)) * ∑ e ∈ B, ((w e)^2 / max 1 (β*‖sq W (l e)‖)) *
        stapleReadBudget β W Z (l e) := by
  classical
  intro W Z l B S
  let κ := fun e => max 1 (β*‖sq W (l e)‖)
  let fee := fun e => (w e)^2 / κ e * stapleReadBudget β W Z (l e)
  have kp (e : Tile a n) : 0 < κ e := zero_lt_one.trans_le (le_max_left _ _)
  have fee0 (e : Tile a n) : 0 ≤ fee e :=
    mul_nonneg (div_nonneg (sq_nonneg _) (kp e).le) (staple_read_budget_nonneg _ _ _ _)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ B \ S, (9/(2*R)) * fee e := by
      refine Finset.sum_le_sum fun e he => ?_
      have hh := Finset.mem_sdiff.mp he
      have hc := (Finset.mem_filter.mp hh.1).2
      have active : R*κ e < β^2*‖sq Z (l e) - sq W (l e)‖^2 := by
        apply lt_of_not_ge
        intro h
        exact hh.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,h⟩)
      have cost := (active.trans_le (staple_read_budget_controls_score β W Z (l e))).le
      have one : 1 ≤ (9*stapleReadBudget β W Z (l e))/(R*κ e) :=
        (le_div_iff₀ (mul_pos hR (kp e))).mpr (by simpa only [one_mul] using cost)
      calc
        _ = ((w e)^2/2) * 1 := by rw [mul_one]
        _ ≤ ((w e)^2/2) * ((9*stapleReadBudget β W Z (l e))/(R*κ e)) :=
          mul_le_mul_of_nonneg_left one (by positivity)
        _ = _ := by unfold fee; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun e _ _ =>
      mul_nonneg (by positivity) (fee0 e))

/-- All the native read occurrences are assigned to their input links.
This keeps multiplicity when a link is read by more than one staple. -/
private def stapleReadCount (l k : Edge (Site n)) : ℕ := by
  classical
  exact ((through l ×ˢ ({1,2,3} : Finset (Fin 4))).filter
    (fun q => stapleRead l q.1 q.2 = k)).card

private theorem staple_read_budget_fiber (β : ℝ) (U V : Config SUtwo n) (l : Edge (Site n)) :
    stapleReadBudget β U V l =
      ∑ k : Edge (Site n), (stapleReadCount l k : ℝ) * (β^2*dlink U V k^2) := by
  classical
  let S := through l ×ˢ ({1,2,3} : Finset (Fin 4))
  let f := fun q : Face (Per n) × Fin 4 => stapleRead l q.1 q.2
  let W := fun k : Edge (Site n) => β^2*dlink U V k^2
  have sum : (∑ k : Edge (Site n), ∑ q ∈ S.filter (fun q => f q = k), W (f q)) =
      ∑ q ∈ S, W (f q) := Finset.sum_fiberwise S f (fun q => W (f q))
  calc
    _ = ∑ q ∈ S, W (f q) := (Finset.sum_product (through l) ({1,2,3} : Finset (Fin 4))
      (fun q => W (f q))).symm
    _ = ∑ k : Edge (Site n), ∑ q ∈ S.filter (fun q => f q = k), W (f q) := sum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have h (q : Face (Per n) × Fin 4) (hq : q ∈ S.filter (fun q => f q = k)) :
          W (f q) = W k := congrArg W (Finset.mem_filter.mp hq).2
      rw [Finset.sum_congr rfl h, Finset.sum_const,nsmul_eq_mul]
      rfl

/-- The influence of late, unmatched stencils traced to each earlier
link by the actual plaquette incidences. -/
def wilsonIncomingInfluence (β : ℝ) (F : Circle SUtwo a n) (t : Per n)
    (c : Flat a × (Flat a → Fin 3)) (w : Tile a n → ℝ) (k : Edge (Site n)) : ℝ := by
  classical
  let l := fun e : Tile a n => (plane a (t+1) e.1,e.2.val)
  exact ∑ e ∈ Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c),
    ((w e)^2 / max 1 (β*‖sq (chain a F) (l e)‖)) * stapleReadCount (l e) k

/-- The missed-link weight is controlled by the previous
disagreements weighted by their downstream influence. -/
theorem wilson_unmatched_influence_le_parent_charge (β : ℝ) {R : ℝ} (hR : 0 < R)
    (F G : Circle SUtwo a n) (t : Per n) (c : Flat a × (Flat a → Fin 3))
    (w : Tile a n → ℝ) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let S := wilsonCommonAnchorLinks β R F G t c
    (∑ e ∈ B \ S, (w e)^2/2) ≤
      (9 / (2*R)) * ∑ k : Edge (Site n), wilsonIncomingInfluence β F t c w k *
        (β^2 * dlink (chain a F) (chain a G) k^2) := by
  classical
  intro B S
  refine (wilson_unmatched_influence_le_staple_reads β hR F G t c w).trans_eq ?_
  simp_rw [staple_read_budget_fiber]
  apply congrArg (fun z : ℝ => (9/(2*R))*z)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold wilsonIncomingInfluence
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- If a link has no contact with the initial disagreements, its
next conditional match is available even for a weak staple. -/
theorem wilson_anchor_selected_off_adjacent_disagreement (β : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (F G : Circle SUtwo a n) (t : Per n) (c : Flat a × (Flat a → Fin 3))
    (D : Set (Edge (Site n))) (outside : ∀ k ∉ D, chain a F k = chain a G k)
    (e : Tile a n) (hc : bridgeCellClass e = c)
    (remote : ∀ k ∈ D, ¬ adj k (plane a (t+1) e.1,e.2.val)) :
    e ∈ wilsonCommonAnchorLinks β R F G t c := by
  refine wilson_anchor_selected_of_agree_on_staple β hR F G t c e hc ?_
  dsimp only
  intro p hp j _
  apply outside
  intro hd
  exact remote _ hd ⟨p,hp,_,rfl⟩


/-- The exact support statement for a single common sweep. Every
outgoing disagreement has an adjacent incoming disagreement. Links
outside the pass retain their original records. -/
theorem wilson_common_sweep_has_parent (β : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (F G F' G' : Circle SUtwo a n) (t : Per n) (c : Flat a × (Flat a → Fin 3))
    (off : ∀ l : Edge (Site n),
      (∀ e : Tile a n, bridgeCellClass e = c → l ≠ (plane a (t+1) e.1,e.2.val)) →
      chain a F' l = chain a F l ∧ chain a G' l = chain a G l)
    (matched : ∀ e ∈ wilsonCommonAnchorLinks β R F G t c,
      chain a F' (plane a (t+1) e.1,e.2.val) = chain a G' (plane a (t+1) e.1,e.2.val))
    (l : Edge (Site n)) (unequal : chain a F' l ≠ chain a G' l) :
    ∃ k : Edge (Site n), chain a F k ≠ chain a G k ∧ (k=l ∨ adj k l) := by
  classical
  by_cases h : ∃ e : Tile a n, bridgeCellClass e = c ∧ l = (plane a (t+1) e.1,e.2.val)
  · obtain ⟨e,hc,rfl⟩ := h
    by_contra! none
    let D := {k : Edge (Site n) | chain a F k ≠ chain a G k}
    have same : ∀ k ∉ D, chain a F k = chain a G k := by
      intro k hk
      exact not_not.mp hk
    have remote : ∀ k ∈ D, ¬ adj k (plane a (t+1) e.1,e.2.val) := fun k hk ha =>
      (none k hk).2 ha
    exact unequal (matched e (wilson_anchor_selected_off_adjacent_disagreement β hR
      F G t c D same e hc remote))
  · have away := off l (fun e hc he => h ⟨e,hc,he⟩)
    exact ⟨l,fun h => unequal (away.1.trans (h.trans away.2.symm)),.inl rfl⟩

private theorem adjacent_sites_distance (l k : Edge (Site n)) (h : adj k l) :
    separation k.1 l.1 ≤ 2 := by
  obtain ⟨p,hp,j,hj⟩ := h
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hp).2
  have al : l ∈ plaquetteSupport p :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have ak : k ∈ plaquetteSupport p :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have dl := face_link_near p al
  have dk := face_link_near p ak
  have htri := separation_triangle k.1 p.1 l.1
  rw [separation_comm l.1 p.1] at dl
  omega

/-- Along any sequence of these actual sweeps, an unmatched link
has a parent within two sites per pass. This concerns the ancestry of
a disagreement, independent of the size of the torus. -/
theorem wilson_common_sweeps_finite_speed (β : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (F G : ℕ → Circle SUtwo a n) (t : ℕ → Per n) (c : ℕ → Flat a × (Flat a → Fin 3))
    (off : ∀ j (l : Edge (Site n)),
      (∀ e : Tile a n, bridgeCellClass e = c j → l ≠ (plane a (t j+1) e.1,e.2.val)) →
      chain a (F (j+1)) l = chain a (F j) l ∧ chain a (G (j+1)) l = chain a (G j) l)
    (matched : ∀ j, ∀ e ∈ wilsonCommonAnchorLinks β R (F j) (G j) (t j) (c j),
      chain a (F (j+1)) (plane a (t j+1) e.1,e.2.val) =
        chain a (G (j+1)) (plane a (t j+1) e.1,e.2.val))
    (j : ℕ) (l : Edge (Site n)) (unequal : chain a (F j) l ≠ chain a (G j) l) :
    ∃ k : Edge (Site n), chain a (F 0) k ≠ chain a (G 0) k ∧ separation k.1 l.1 ≤ 2*j := by
  induction j generalizing l with
  | zero => exact ⟨l,unequal,by simp⟩
  | succ j ih =>
    obtain ⟨k,hk,near⟩ := wilson_common_sweep_has_parent β hR (F j) (G j)
      (F (j+1)) (G (j+1)) (t j) (c j) (off j) (matched j) l unequal
    obtain ⟨p,hp,dist⟩ := ih k hk
    have hnear : separation k.1 l.1 ≤ 2 := by
      rcases near with rfl | h
      · simp
      · exact adjacent_sites_distance _ _ h
    have b := separation_triangle p.1 k.1 l.1
    exact ⟨p,hp,by omega⟩


end
end Foundations.Substitutions.WilsonTick

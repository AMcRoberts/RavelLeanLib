import Foundations.Substitutions.WilsonTick.FieldContinuumWindowMoments
import Foundations.Substitutions.WilsonTick.ClusterExchange

/-! Separated windows along a reached Wilson component. Time is
measured by cyclic distance from the first support, so crossing the
periodic seam cannot bypass the required levels. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open YM YM.Lattice YM.Wilson Finset
open Foundations.Spectral.ReplicaCluster

noncomputable section

variable {n : Side} {G : Gauge}

/-- Depth of a link in the time direction of the periodic Wilson lattice. -/
def wilsonTimeDepth (a : Axis) (origin : Per n) (e : Edge (Site n)) : ℕ :=
  (e.1 a - origin).valMinAbs.natAbs

private theorem time_modulus_triangle (x y : Per n) :
    (x+y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le ..)

private theorem time_modulus_one_le : (1 : Per n).valMinAbs.natAbs ≤ 1 := by
  by_cases hn : 2 ≤ n.val
  · have h : 1 ≤ n.val / 2 := by omega
    have e := ZMod.valMinAbs_natCast_of_le_half (n := n.val) (a := 1) h
    simpa using congrArg Int.natAbs e |>.le
  · have h : n.val / 2 = 0 := by omega
    exact (ZMod.natAbs_valMinAbs_le (1 : Per n)).trans (by rw [h]; decide)

private theorem time_modulus_succ (x : Per n) :
    (x+1).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + 1 ∧
      x.valMinAbs.natAbs ≤ (x+1).valMinAbs.natAbs + 1 := by
  refine ⟨(time_modulus_triangle x 1).trans (Nat.add_le_add_left time_modulus_one_le _), ?_⟩
  have h := time_modulus_triangle (x+1) (-1)
  rw [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h
  exact h.trans (Nat.add_le_add_left time_modulus_one_le _)

/-- Every plaquette moves cyclic depth by at most one, including
plaquettes crossing the seam. -/
theorem wilson_plaquette_depth_width (a : Axis) (origin : Per n) (p : Face (Per n))
    (e d : Edge (Site n)) (he : e ∈ plaquetteSupport p) (hd : d ∈ plaquetteSupport p) :
    wilsonTimeDepth a origin d ≤ wilsonTimeDepth a origin e + 1 := by
  have h (g : Edge (Site n)) (hg : g ∈ plaquetteSupport p) :
      g.1 a = p.1 a ∨ g.1 a = p.1 a + 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
    fin_cases j
    · exact Or.inl (congrArg (fun e : Edge (Site n) => e.1 a) h₀)
    · change (flink p (1 : Fin 4)).1 a = _ ∨ (flink p (1 : Fin 4)).1 a = _
      simp only [h₁, Pi.add_apply, step_apply]
      split <;> simp
    · change (flink p (2 : Fin 4)).1 a = _ ∨ (flink p (2 : Fin 4)).1 a = _
      simp only [h₂, Pi.add_apply, step_apply]
      split <;> simp
    · exact Or.inl (congrArg (fun e : Edge (Site n) => e.1 a) h₃)
  have hc := time_modulus_succ (p.1 a - origin)
  unfold wilsonTimeDepth
  rcases h e he with h₀ | h₀ <;> rcases h d hd with h₁ | h₁ <;>
    rw [h₀,h₁]
  · omega
  · rw [show p.1 a + 1 - origin = (p.1 a - origin) + 1 by abel]
    exact hc.1
  · rw [show p.1 a + 1 - origin = (p.1 a - origin) + 1 by abel]
    exact hc.2
  · omega

/-- A whole temporal band. Consecutive selected bands leave one
unselected depth between their link sets. -/
def wilsonTimeWindow (a : Axis) (origin : Per n) (start width : ℕ) :
    Finset (Edge (Site n)) :=
  Finset.univ.filter fun e =>
    start ≤ wilsonTimeDepth a origin e ∧ wilsonTimeDepth a origin e < start + width

theorem wilson_time_windows_separate (a : Axis) (origin : Per n) (k w : ℕ)
    {i j : ℕ} (hne : i ≠ j) :
    Disjoint (patchFaces (wilsonTimeWindow a origin (k+i*(w+1)) w))
      (patchFaces (wilsonTimeWindow a origin (k+j*(w+1)) w)) := by
  classical
  have ordered (i j : ℕ) (hij : i < j) :
      Disjoint (patchFaces (wilsonTimeWindow a origin (k+i*(w+1)) w))
        (patchFaces (wilsonTimeWindow a origin (k+j*(w+1)) w)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e, he, hep⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨d, hd, hdp⟩ := Finset.mem_biUnion.mp hq
    have sup (g : Edge (Site n)) (hg : p ∈ through g) : g ∈ plaquetteSupport p := by
      obtain ⟨j, hj⟩ : ∃ j, flink p j = g := by simpa [through] using hg
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    have wd := wilson_plaquette_depth_width a origin p e d (sup e hep) (sup d hdp)
    have hi := (Finset.mem_filter.mp he).2.2
    have hj := (Finset.mem_filter.mp hd).2.1
    have gap := Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at gap
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

private theorem wilson_reached_at_cut (a : Axis) (origin : Per n) (t : ℕ)
    (U V : Config G n) (A : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ t)
    {v : Edge (Site n)} (reach : Reached (unmatchedPlaquetteSupport U V) A left v)
    (cut : t < wilsonTimeDepth a origin v) :
    ∃ p ∈ A, ∀ g ∈ plaquetteSupport p,
      t ≤ wilsonTimeDepth a origin g ∧ wilsonTimeDepth a origin g ≤ t+1 := by
  obtain ⟨p, hp, e, he, d, hd, hlo, hhi⟩ := reached_crosses_level
    (unmatchedPlaquetteSupport U V) (wilsonTimeDepth a origin) t initial reach cut
  have ep := (Finset.mem_filter.mp he).1
  have dp := (Finset.mem_filter.mp hd).1
  have ww := wilson_plaquette_depth_width a origin p e d ep dp
  have exact_lo : wilsonTimeDepth a origin e = t := by omega
  have exact_hi : wilsonTimeDepth a origin d = t+1 := by omega
  refine ⟨p,hp,fun g hg => ?_⟩
  have hu₁ := wilson_plaquette_depth_width a origin p e g ep hg
  have hu₂ := wilson_plaquette_depth_width a origin p g d hg dp
  rw [exact_lo] at hu₁
  rw [exact_hi] at hu₂
  omega

/-- A reached endpoint forces a fully interior active plaquette in
each selected time window. The selected windows have disjoint face
footprints, even if the active route wanders in the spatial axes. -/
theorem wilson_reached_time_windows (a : Axis) (origin : Per n) (k w : ℕ) (hw : 2 ≤ w)
    (U V : Config G n) (A : Finset (Face (Per n))) (left : Finset (Edge (Site n)))
    (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (reach : Reached (unmatchedPlaquetteSupport U V) A left v) :
    let m := (wilsonTimeDepth a origin v - k) / (w + 1)
    let B := fun i => wilsonTimeWindow a origin (k+i*(w+1)) w
    (∀ i ∈ Finset.range m, ∃ p ∈ A, p ∈ interiorFaces (B i)) ∧
    (∀ i j : ℕ, i ≠ j → Disjoint (patchFaces (B i)) (patchFaces (B j))) := by
  classical
  intro m B
  refine ⟨?_, fun i j h => wilson_time_windows_separate a origin k w h⟩
  intro i hi
  let t := k + i*(w+1)
  have cut : t < wilsonTimeDepth a origin v := by
    have h := Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hd := Nat.div_mul_le_self (wilsonTimeDepth a origin v - k) (w+1)
    rw [Nat.succ_mul] at h
    dsimp [m] at h
    dsimp [t]
    omega
  obtain ⟨p,hp,hwindow⟩ := wilson_reached_at_cut a origin t U V A left
    (fun e he => (initial e he).trans (by dsimp [t]; omega)) reach cut
  have all (g : Edge (Site n)) (hg : g ∈ plaquetteSupport p) : g ∈ B i := by
    obtain ⟨lo,hi⟩ := hwindow g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t ≤ _ ∧ _ < t+w; omega⟩
  have face : p ∈ patchFaces (B i) := by
    refine Finset.mem_biUnion.mpr ⟨flink p 0,all _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),?_⟩
    simp [through]
  refine ⟨p,hp,Finset.mem_filter.mpr ⟨face,?_⟩⟩
  exact fun j => all _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem time_depth_lipschitz (a : Axis) (origin : Per n)
    (e d : Edge (Site n)) :
    wilsonTimeDepth a origin e ≤ wilsonTimeDepth a origin d + separation e.1 d.1 := by
  have ht := time_modulus_triangle (d.1 a-origin) (e.1 a-d.1 a)
  rw [show d.1 a - origin + (e.1 a - d.1 a) = e.1 a-origin by abel] at ht
  exact ht.trans (Nat.add_le_add_left (component_le (e.1-d.1) a) _)

private theorem step_pdist_le_one (i : Axis) : pdist (step i : Site n) ≤ 1 := by
  apply Finset.sup_le
  intro j _
  change ((step i : Site n) j).valMinAbs.natAbs ≤ 1
  rw [step_apply]
  split
  · exact time_modulus_one_le
  · simp

theorem face_link_near (p : Face (Per n)) {e : Edge (Site n)}
    (he : e ∈ plaquetteSupport p) : separation e.1 p.1 ≤ 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  fin_cases j
  · change separation (flink p (0 : Fin 4)).1 p.1 ≤ 1
    simp [h₀]
  · change separation (flink p (1 : Fin 4)).1 p.1 ≤ 1
    simpa [h₁, separation] using (step_pdist_le_one (n := n) p.2.val.1)
  · change separation (flink p (2 : Fin 4)).1 p.1 ≤ 1
    simpa [h₂, separation] using (step_pdist_le_one (n := n) p.2.val.2)
  · change separation (flink p (3 : Fin 4)).1 p.1 ≤ 1
    simp [h₃]

/-- A local Wilson window uses the torus max distance on link tails. -/
def wilsonContactWindow (x : Site n) (r : ℕ) : Finset (Edge (Site n)) :=
  Finset.univ.filter fun e => separation e.1 x ≤ r

set_option maxHeartbeats 750000 in
/-- The required temporal windows can be localized around actual
contacts. Each ball fits in its assigned band and contains the
crossing plaquette in its interior. This controls the footprint of
every selected window independently of the spatial volume. -/
theorem wilson_reached_local_contact_windows (a : Axis) (origin : Per n) (k r : ℕ)
    (hr : 1 ≤ r) (U V : Config G n) (A : Finset (Face (Per n)))
    (left : Finset (Edge (Site n))) (initial : ∀ e ∈ left, wilsonTimeDepth a origin e ≤ k)
    {v : Edge (Site n)} (reach : Reached (unmatchedPlaquetteSupport U V) A left v) :
    let m := (wilsonTimeDepth a origin v - k) / (2*r+3)
    ∃ pick : ∀ i ∈ Finset.range m, Face (Per n),
      (∀ i (hi : i ∈ Finset.range m), pick i hi ∈ A ∧ pick i hi ∈ interiorFaces (wilsonContactWindow (pick i hi).1 r)) ∧
      (∀ i (hi : i ∈ Finset.range m) j (hj : j ∈ Finset.range m), i ≠ j →
        Disjoint (patchFaces (wilsonContactWindow (pick i hi).1 r))
          (patchFaces (wilsonContactWindow (pick j hj).1 r))) := by
  classical
  intro m
  let w := 2*r+2
  let start := fun i => k+i*(w+1)
  have each (i : ℕ) (hi : i ∈ Finset.range m) :
      ∃ p ∈ A, ∀ g ∈ plaquetteSupport p,
        start i + r ≤ wilsonTimeDepth a origin g ∧ wilsonTimeDepth a origin g ≤ start i+r+1 := by
    have cut : start i + r < wilsonTimeDepth a origin v := by
      have h := Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      rw [Nat.succ_mul] at h
      have hd := Nat.div_mul_le_self (wilsonTimeDepth a origin v-k) (w+1)
      have eq : w+1 = 2*r+3 := by omega
      rw [eq] at hd
      dsimp [m] at h
      rw [eq] at h
      dsimp [start]
      rw [eq]
      omega
    exact wilson_reached_at_cut a origin (start i+r) U V A left
      (fun g hg => (initial g hg).trans (by dsimp [start]; omega)) reach cut
  choose! pick active atCut using each
  have subset (i : ℕ) (hi : i ∈ Finset.range m) :
      wilsonContactWindow (pick i hi).1 r ⊆ wilsonTimeWindow a origin (start i) w := by
    intro e he
    let d := flink (pick i hi) 0
    have eq : d.1 = (pick i hi).1 := congrArg Prod.fst (flink_vals (pick i hi)).1
    have dp : d ∈ plaquetteSupport (pick i hi) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨lo,hu⟩ := atCut i hi d dp
    have dist : separation e.1 d.1 ≤ r := by rw [eq]; exact (Finset.mem_filter.mp he).2
    have le₁ := (time_depth_lipschitz a origin e d).trans (Nat.add_le_add_left dist _)
    have dist' : separation d.1 e.1 ≤ r := by simpa only [separation_comm d.1 e.1] using dist
    have le₂ := (time_depth_lipschitz a origin d e).trans (Nat.add_le_add_left dist' _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  refine ⟨pick,?_,?_⟩
  · intro i hi
    have all (j : Fin 4) : flink (pick i hi) j ∈ wilsonContactWindow (pick i hi).1 r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (face_link_near _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans hr⟩
    have face : pick i hi ∈ patchFaces (wilsonContactWindow (pick i hi).1 r) :=
      Finset.mem_biUnion.mpr ⟨flink (pick i hi) 0,all 0,by simp [through]⟩
    exact ⟨active i hi, Finset.mem_filter.mpr ⟨face,all⟩⟩
  · intro i hi j hj hne
    have mono {B C : Finset (Edge (Site n))} (h : B ⊆ C) : patchFaces B ⊆ patchFaces C := by
      intro p hp
      obtain ⟨e,he,hep⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨e,h he,hep⟩
    have sep : Disjoint (patchFaces (wilsonTimeWindow a origin (start i) w))
        (patchFaces (wilsonTimeWindow a origin (start j) w)) :=
      wilson_time_windows_separate a origin k w hne
    exact sep.mono (mono (subset i hi)) (mono (subset j hj))


end
end Foundations.Substitutions.WilsonTick.Orient

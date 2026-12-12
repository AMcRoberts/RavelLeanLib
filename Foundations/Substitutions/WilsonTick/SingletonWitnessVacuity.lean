import Foundations.Substitutions.WilsonTick.FieldContinuumPisotMassGap

/-!
# The singleton witnesses force an empty target

`Sadic4DSingletonColumnWitness` and `Sadic4DSingletonChainWitness` ask for `exteriorQuiet`: at every
contour layer `k < layers`, no interaction straddles the cut `pinnedContourLayers Target k \ H`
outside the matched links `H`. In the theorems that consume these witnesses, `H` is the frame
support of a held-shell forest, which carries at most one time per tile
(`HeldShellForest.frameSupport_unique_time`).

Quietness forces every temporal step out of a cut link to be blocked by `H`. Following the time
axis down and up from a cut link of tile `e` therefore meets `H` twice for the same tile, once
below and once above, contradicting uniqueness. So quiet layers lie inside `H`. Two quiet layers,
the target and its first growth, cannot both lie in `H`, because a target link `(t, e)` and its
temporal neighbour `(t + 1, e)` would be two times for one tile.

Hence (`quiet_two_layers_target_empty`) two quiet layers force `Target = ∅`. Every column witness
has at least two layers, so a column witness over a frame support always has an empty target
(`Sadic4DSingletonColumnWitness.target_eq_empty`), and the covariance clause of
`sadic_4d_singleton_column_packet_gap_and_covariance_bound` only ever applies to observables `g`
whose target support is empty. The same holds for chain witnesses with at least two caps.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

section Steps

variable (H G : Finset (PinnedLink N a n))
  (quiet : pinnedCutInteractionsOffMatches H (G \ H) = ∅)
include quiet

/-- A temporal step down from a quiet cut link stays in the cut unless it lands in `H`. -/
private lemma quiet_step_down (e : Tile a n) (k : ℕ) (hk : k + 1 ≤ N)
    (hx : ((⟨k + 1, by omega⟩ : Fin (N + 1)), e) ∈ G \ H)
    (hy : ((⟨k, by omega⟩ : Fin (N + 1)), e) ∉ H) :
    ((⟨k, by omega⟩ : Fin (N + 1)), e) ∈ G \ H := by
  classical
  by_contra hc
  let j : Fin N := ⟨k, by omega⟩
  let i : PinnedInteraction N a n := Sum.inr (j, Sum.inl e)
  have hsupp : pinnedInteractionSupport i = {(j.castSucc, e), (j.succ, e)} := rfl
  have hmem : i ∈ pinnedCutInteractionsOffMatches H (G \ H) := by
    unfold pinnedCutInteractionsOffMatches
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(j.succ, e), ?_, hx⟩, ⟨(j.castSucc, e), ?_, hc⟩⟩
    · refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hx).2⟩
      rw [hsupp]; simp
    · refine Finset.mem_sdiff.mpr ⟨?_, hy⟩
      rw [hsupp]; simp
  rw [quiet] at hmem
  exact Finset.notMem_empty _ hmem

/-- A temporal step up from a quiet cut link stays in the cut unless it lands in `H`. -/
private lemma quiet_step_up (e : Tile a n) (k : ℕ) (hk : k + 1 ≤ N)
    (hx : ((⟨k, by omega⟩ : Fin (N + 1)), e) ∈ G \ H)
    (hy : ((⟨k + 1, by omega⟩ : Fin (N + 1)), e) ∉ H) :
    ((⟨k + 1, by omega⟩ : Fin (N + 1)), e) ∈ G \ H := by
  classical
  by_contra hc
  let j : Fin N := ⟨k, by omega⟩
  let i : PinnedInteraction N a n := Sum.inr (j, Sum.inl e)
  have hsupp : pinnedInteractionSupport i = {(j.castSucc, e), (j.succ, e)} := rfl
  have hmem : i ∈ pinnedCutInteractionsOffMatches H (G \ H) := by
    unfold pinnedCutInteractionsOffMatches
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(j.castSucc, e), ?_, hx⟩, ⟨(j.succ, e), ?_, hc⟩⟩
    · refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hx).2⟩
      rw [hsupp]; simp
    · refine Finset.mem_sdiff.mpr ⟨?_, hy⟩
      rw [hsupp]; simp
  rw [quiet] at hmem
  exact Finset.notMem_empty _ hmem

/-- Running down the time axis from a quiet cut link `(t, e)` meets `H` before time `0`,
provided `(0, e) ∉ G`. -/
private lemma quiet_meets_below (e : Tile a n) (t : ℕ) (ht : t ≤ N)
    (hx : ((⟨t, by omega⟩ : Fin (N + 1)), e) ∈ G \ H)
    (h0 : ((0 : Fin (N + 1)), e) ∉ G) :
    ∃ s : ℕ, ∃ hs : s < t, ((⟨s, by omega⟩ : Fin (N + 1)), e) ∈ H := by
  by_contra hno
  push_neg at hno
  have run : ∀ d : ℕ, ∀ hd : d ≤ t, ((⟨t - d, by omega⟩ : Fin (N + 1)), e) ∈ G \ H := by
    intro d
    induction d with
    | zero => intro _; simpa using hx
    | succ d ih =>
      intro hd
      have prev := ih (by omega)
      have hk : t - (d + 1) + 1 ≤ N := by omega
      have eq : t - d = t - (d + 1) + 1 := by omega
      have prev' : ((⟨t - (d + 1) + 1, by omega⟩ : Fin (N + 1)), e) ∈ G \ H := by
        have : (⟨t - d, by omega⟩ : Fin (N + 1)) = ⟨t - (d + 1) + 1, by omega⟩ := Fin.ext eq
        rw [← this]; exact prev
      exact quiet_step_down H G quiet e (t - (d + 1)) hk prev' (hno _ (by omega))
  have h := (Finset.mem_sdiff.mp (run t le_rfl)).1
  have : (⟨t - t, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
  rw [this] at h
  exact h0 h

/-- Running up the time axis from a quiet cut link `(t, e)` meets `H` before time `N`,
provided `(N, e) ∉ G`. -/
private lemma quiet_meets_above (e : Tile a n) (t : ℕ) (ht : t ≤ N)
    (hx : ((⟨t, by omega⟩ : Fin (N + 1)), e) ∈ G \ H)
    (hN : (Fin.last N, e) ∉ G) :
    ∃ s : ℕ, ∃ hs : t < s ∧ s ≤ N, ((⟨s, by omega⟩ : Fin (N + 1)), e) ∈ H := by
  by_contra hno
  push_neg at hno
  have run : ∀ d : ℕ, ∀ hd : t + d ≤ N, ((⟨t + d, by omega⟩ : Fin (N + 1)), e) ∈ G \ H := by
    intro d
    induction d with
    | zero => intro _; simpa using hx
    | succ d ih =>
      intro hd
      have prev := ih (by omega)
      have step := quiet_step_up H G quiet e (t + d) (by omega) prev (hno _ ⟨by omega, by omega⟩)
      have : (⟨t + d + 1, by omega⟩ : Fin (N + 1)) = ⟨t + (d + 1), by omega⟩ := Fin.ext (by show t + d + 1 = t + (d + 1); omega)
      rw [← this]; exact step
  have h := (Finset.mem_sdiff.mp (run (N - t) (by omega))).1
  have : (⟨t + (N - t), by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp; omega)
  rw [this] at h
  exact hN h

end Steps

/-- A quiet layer over a frame support lies inside the frame support. -/
theorem HeldShellForest.quiet_layer_subset_frameSupport {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) (G : Finset (PinnedLink N a n))
    (quiet : pinnedCutInteractionsOffMatches F.frameSupport (G \ F.frameSupport) = ∅)
    (h0 : ∀ e : Tile a n, ((0 : Fin (N + 1)), e) ∉ G)
    (hN : ∀ e : Tile a n, (Fin.last N, e) ∉ G) :
    G ⊆ F.frameSupport := by
  intro x hxG
  by_contra hxH
  obtain ⟨⟨t, ht⟩, e⟩ := x
  have hx : ((⟨t, by omega⟩ : Fin (N + 1)), e) ∈ G \ F.frameSupport :=
    Finset.mem_sdiff.mpr ⟨hxG, hxH⟩
  obtain ⟨s, hs, hsH⟩ := quiet_meets_below _ G quiet e t (by omega) hx (h0 e)
  obtain ⟨s', ⟨hs', _⟩, hs'H⟩ := quiet_meets_above _ G quiet e t (by omega) hx (hN e)
  have eq := F.frameSupport_unique_time hsH hs'H rfl
  have := congrArg (fun v : PinnedLink N a n => v.1.val) eq
  simp at this
  omega

/-- No link of the first contour growth of `Target` sits at time `0`, when every target link
has time greater than `1` and earlier than `N`. -/
private lemma grow_avoids_zero (Target : Finset (PinnedLink N a n))
    (hlow : ∀ r ∈ Target, 1 < r.1.val) (hhigh : ∀ r ∈ Target, r.1.val < N) (e : Tile a n) :
    ((0 : Fin (N + 1)), e) ∉ pinnedContourGrow Target := by
  classical
  intro hv
  unfold pinnedContourGrow at hv
  rcases Finset.mem_union.mp hv with hT | hF
  · have := hlow _ hT; simp at this
  obtain ⟨-, k, hvk, u, huk, huT⟩ := Finset.mem_filter.mp hF
  rcases k with _ | ⟨j, (e' | f | f)⟩
  · -- terminal factor: every support link has time `N`
    simp only [pinnedInteractionSupport, Finset.mem_image, Finset.mem_univ, true_and] at huk
    obtain ⟨_, rfl⟩ := huk
    have := hhigh _ huT; simp at this
  · -- temporal link between `j` and `j + 1`
    simp only [pinnedInteractionSupport, Finset.mem_insert, Finset.mem_singleton] at hvk huk
    have hj : j.val = 0 := by
      rcases hvk with h | h
      · have := congrArg (fun v : PinnedLink N a n => v.1.val) h; simp at this; omega
      · have := congrArg (fun v : PinnedLink N a n => v.1.val) h; simp at this
    have hu := hlow _ huT
    rcases huk with rfl | rfl <;> simp at hu <;> omega
  · -- spatial face at time `j`
    simp only [pinnedInteractionSupport, Finset.mem_image] at hvk huk
    obtain ⟨_, _, hv'⟩ := hvk
    obtain ⟨_, _, rfl⟩ := huk
    have h1 := congrArg (fun v : PinnedLink N a n => v.1.val) hv'
    have hu := hlow _ huT
    simp at h1 hu; omega
  · -- spatial face at time `j + 1`
    simp only [pinnedInteractionSupport, Finset.mem_image] at hvk
    obtain ⟨_, _, hv'⟩ := hvk
    have h1 := congrArg (fun v : PinnedLink N a n => v.1.val) hv'
    simp at h1

/-- **Two quiet layers force an empty target.** -/
theorem quiet_two_layers_target_empty {S : Finset (PinnedLink N a n)} (F : HeldShellForest S)
    (Target : Finset (PinnedLink N a n)) (layers : ℕ) (hl : 2 ≤ layers)
    (window : ∀ r ∈ Target, layers < r.1.val ∧ r.1.val + layers < N)
    (layerTerm : ∀ k < layers, ∀ e : Tile a n, (Fin.last N, e) ∉ pinnedContourLayers Target k)
    (quiet : ∀ k < layers, pinnedCutInteractionsOffMatches F.frameSupport
      (nativeFreeLayerCut F.frameSupport Target k) = ∅) :
    Target = ∅ := by
  classical
  by_contra hne
  obtain ⟨⟨⟨t, ht⟩, e⟩, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hw : layers < t ∧ t + layers < N := window _ hr
  -- layer 0
  have h0 : Target ⊆ F.frameSupport :=
    F.quiet_layer_subset_frameSupport Target (quiet 0 (by omega))
      (fun e' h => by have := (window _ h).1; simp at this)
      (fun e' => layerTerm 0 (by omega) e')
  -- layer 1
  have h1 : pinnedContourGrow Target ⊆ F.frameSupport :=
    F.quiet_layer_subset_frameSupport (pinnedContourGrow Target) (quiet 1 (by omega))
      (grow_avoids_zero Target (fun r h => by have := (window r h).1; omega)
        (fun r h => by have := (window r h).2; omega))
      (fun e' => layerTerm 1 (by omega) e')
  -- the temporal neighbour `(t + 1, e)` lies in the first growth
  have hnext : ((⟨t + 1, by omega⟩ : Fin (N + 1)), e) ∈ pinnedContourGrow Target := by
    unfold pinnedContourGrow
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Sum.inr (⟨t, by omega⟩, Sum.inl e), ?_, ((⟨t, by omega⟩ : Fin (N + 1)), e), ?_, hr⟩)
    · show _ ∈ ({_, _} : Finset _); simp [Fin.ext_iff]
    · show _ ∈ ({_, _} : Finset _); simp [Fin.ext_iff]
  have eq := F.frameSupport_unique_time (h0 hr) (h1 hnext) rfl
  have := congrArg (fun v : PinnedLink N a n => v.1.val) eq
  simp at this

private lemma column_times {G : ℕ} (p : Fin (G + 1) → PinnedLink N a n)
    (step : ∀ k (hk : k + 1 < G + 1), (p ⟨k, by omega⟩).1.val + 1 < (p ⟨k + 1, hk⟩).1.val) :
    ∀ k (hk : k < G + 1), (p ⟨0, by omega⟩).1.val + 2 * k ≤ (p ⟨k, hk⟩).1.val := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have := ih (by omega)
    have := step k hk
    omega

/-- **Every singleton column witness over a frame support has an empty target.** -/
theorem Sadic4DSingletonColumnWitness.target_eq_empty {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) {Chart Target Source : Finset (PinnedLink N a n)}
    {M : ℕ} {beta : ℝ} {m : ℕ} {debit δ η : ℝ}
    (w : Sadic4DSingletonColumnWitness Chart F.frameSupport Target Source M beta m debit δ η) :
    Target = ∅ := by
  have ht := column_times w.p w.stepMem (w.groups * M) (Nat.lt_succ_self _)
  have hup := w.upperBound
  have hlow := w.lowerBound
  have hl : 2 ≤ w.layers := by
    have := w.hK0
    omega
  exact quiet_two_layers_target_empty F Target w.layers hl w.window w.layerTerm w.exteriorQuiet

/-- A singleton chain witness with at least two caps over a frame support has an empty target. -/
theorem Sadic4DSingletonChainWitness.target_eq_empty {S : Finset (PinnedLink N a n)}
    (F : HeldShellForest S) {Chart Target Source : Finset (PinnedLink N a n)}
    {M : ℕ} {beta : ℝ} {m : ℕ} {debit δ η : ℝ}
    (w : Sadic4DSingletonChainWitness Chart F.frameSupport Target Source M beta m debit δ η)
    (two : 2 ≤ w.groups * M) :
    Target = ∅ := by
  have key : ∀ k (hk : k < w.groups * M),
      (w.l ⟨0, w.hK0⟩).1.val + 2 * k ≤ (w.l ⟨k, hk⟩).1.val := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := w.stepMem k hk
      omega
  have ht := key (w.groups * M - 1) (Nat.sub_lt w.hK0 Nat.one_pos)
  have hup := w.upperBound
  have hlow := w.lowerBound
  have hl : 2 ≤ w.layers := by omega
  exact quiet_two_layers_target_empty F Target w.layers hl w.window w.layerTerm w.exteriorQuiet

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.quiet_two_layers_target_empty
#print axioms Foundations.Substitutions.WilsonTick.Sadic4DSingletonColumnWitness.target_eq_empty
#print axioms Foundations.Substitutions.WilsonTick.Sadic4DSingletonChainWitness.target_eq_empty

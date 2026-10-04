import Mathlib

/-!
# Connectedness is preserved by Hausdorff limits of compact sets

If a sequence of nonempty compact preconnected sets `K n` converges, in
Hausdorff distance, to a nonempty compact set `L`, then `L` is preconnected
(`isPreconnected_of_tendsto_hausdorffDist`).  Mathlib has no lemma of this
shape; it is the keystone for showing that the attractor of a connected
graph-directed IFS is connected (Hata's theorem), since the attractor is the
Hausdorff limit of the iterates of the Hutchinson map applied to a connected
seed.
-/

namespace Foundations

open Filter Topology Metric

/-- **Hausdorff limits preserve preconnectedness (compact case).**  If each
`K n` is nonempty, compact and preconnected, and `hausdorffDist (K n) L → 0`
with `L` nonempty compact, then `L` is preconnected. -/
theorem isPreconnected_of_tendsto_hausdorffDist
    {α : Type*} [MetricSpace α] {K : ℕ → Set α} {L : Set α}
    (hKne : ∀ n, (K n).Nonempty) (hKco : ∀ n, IsCompact (K n))
    (hKpc : ∀ n, IsPreconnected (K n))
    (hLne : L.Nonempty) (hLco : IsCompact L)
    (htend : Tendsto (fun n => Metric.hausdorffDist (K n) L) atTop (𝓝 0)) :
    IsPreconnected L := by
  classical
  by_contra hnc
  -- unfold the failure of preconnectedness into an open separation of `L`
  unfold IsPreconnected at hnc
  push_neg at hnc
  obtain ⟨u, v, hu, hv, hLuv, ⟨p, hp⟩, ⟨q, hq⟩, hsep⟩ := hnc
  -- `hsep : L ∩ (u ∩ v) = ∅`
  -- the two closed pieces
  set A : Set α := L ∩ vᶜ with hA
  set B : Set α := L ∩ uᶜ with hB
  have hAclosed : IsClosed A := hLco.isClosed.inter hv.isClosed_compl
  have hBclosed : IsClosed B := hLco.isClosed.inter hu.isClosed_compl
  have hAco : IsCompact A := hLco.of_isClosed_subset hAclosed Set.inter_subset_left
  have hBco : IsCompact B := hLco.of_isClosed_subset hBclosed Set.inter_subset_left
  -- membership facts: on `L`, `u` and `v` partition
  have hmemL : ∀ x ∈ L, (x ∈ u ∧ x ∉ v) ∨ (x ∈ v ∧ x ∉ u) := by
    intro x hxL
    have hxuv : x ∈ u ∪ v := hLuv hxL
    have hnot : x ∉ u ∩ v := by
      intro hx
      have : x ∈ L ∩ (u ∩ v) := ⟨hxL, hx⟩
      rw [hsep] at this; exact this
    rcases hxuv with hxu | hxv
    · exact Or.inl ⟨hxu, fun hxv => hnot ⟨hxu, hxv⟩⟩
    · exact Or.inr ⟨hxv, fun hxu => hnot ⟨hxu, hxv⟩⟩
  have hAne : A.Nonempty := by
    refine ⟨p, hp.1, ?_⟩
    rcases hmemL p hp.1 with h | h
    · exact h.2
    · exact absurd hp.2 h.2
  have hBne : B.Nonempty := by
    refine ⟨q, hq.1, ?_⟩
    rcases hmemL q hq.1 with h | h
    · exact absurd hq.2 h.2
    · exact h.2
  have hLAB : L ⊆ A ∪ B := by
    intro x hxL
    rcases hmemL x hxL with h | h
    · exact Or.inl ⟨hxL, h.2⟩
    · exact Or.inr ⟨hxL, h.2⟩
  have hABdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro a ⟨haL, hav⟩ b ⟨hbL, hbu⟩ rfl
    rcases hmemL a haL with h | h
    · exact hbu h.1
    · exact hav h.1
  -- positive separation of the two disjoint compacts
  obtain ⟨w, hwmem, hwmin⟩ :=
    (hAco.prod hBco).exists_isMinOn (hAne.prod hBne)
      (continuous_dist.continuousOn (s := A ×ˢ B))
  obtain ⟨hwA, hwB⟩ := Set.mem_prod.1 hwmem
  set δ : ℝ := dist w.1 w.2 with hδ
  have hδpos : 0 < δ := dist_pos.2 (hABdisj w.1 hwA w.2 hwB)
  have hmin : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
    intro a ha b hb
    have := (isMinOn_iff.1 hwmin) (a, b) (Set.mem_prod.2 ⟨ha, hb⟩)
    simpa [hδ] using this
  have h3 : (0 : ℝ) < δ / 3 := by positivity
  -- thickened opens
  set u' : Set α := Metric.thickening (δ / 3) A with hu'
  set v' : Set α := Metric.thickening (δ / 3) B with hv'
  have hu'open : IsOpen u' := Metric.isOpen_thickening
  have hv'open : IsOpen v' := Metric.isOpen_thickening
  have hAu' : A ⊆ u' := Metric.self_subset_thickening h3 A
  have hBv' : B ⊆ v' := Metric.self_subset_thickening h3 B
  have hLu'v' : L ⊆ u' ∪ v' := hLAB.trans (Set.union_subset_union hAu' hBv')
  have hu'v'empty : u' ∩ v' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxu', hxv'⟩
    obtain ⟨a, haA, hxa⟩ := Metric.mem_thickening_iff.1 hxu'
    obtain ⟨b, hbB, hxb⟩ := Metric.mem_thickening_iff.1 hxv'
    have : dist a b < δ := by
      calc dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
        _ = dist x a + dist x b := by rw [dist_comm a x]
        _ < δ / 3 + δ / 3 := by exact add_lt_add hxa hxb
        _ < δ := by linarith
    exact absurd (hmin a haA b hbB) (not_le.2 this)
  -- pick `n` with the pieces Hausdorff-close to `L`
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const h3).exists
  have hfin : Metric.hausdorffEDist (K n) L ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hKne n) hLne
      (hKco n).isBounded hLco.isBounded
  -- `K n` gets separated by `u'`, `v'` — contradicting its preconnectedness
  have hKsub : K n ⊆ u' ∪ v' := by
    intro x hx
    obtain ⟨y, hyL, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx hn hfin
    rcases hLAB hyL with hyA | hyB
    · exact Or.inl (Metric.mem_thickening_iff.2 ⟨y, hyA, hxy⟩)
    · exact Or.inr (Metric.mem_thickening_iff.2 ⟨y, hyB, hxy⟩)
  have hKu' : (K n ∩ u').Nonempty := by
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨z, hz, hazd⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (haA.1) hn hfin
    exact ⟨z, hz, Metric.mem_thickening_iff.2 ⟨a, haA, hazd⟩⟩
  have hKv' : (K n ∩ v').Nonempty := by
    obtain ⟨b, hbB⟩ := hBne
    obtain ⟨z, hz, hbzd⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (hbB.1) hn hfin
    exact ⟨z, hz, Metric.mem_thickening_iff.2 ⟨b, hbB, hbzd⟩⟩
  have hbad := hKpc n u' v' hu'open hv'open hKsub hKu' hKv'
  rw [hu'v'empty, Set.inter_empty] at hbad
  exact hbad.ne_empty rfl

/-- **Hausdorff limits preserve connectedness (compact case).** -/
theorem isConnected_of_tendsto_hausdorffDist
    {α : Type*} [MetricSpace α] {K : ℕ → Set α} {L : Set α}
    (hKne : ∀ n, (K n).Nonempty) (hKco : ∀ n, IsCompact (K n))
    (hKc : ∀ n, IsConnected (K n))
    (hLne : L.Nonempty) (hLco : IsCompact L)
    (htend : Tendsto (fun n => Metric.hausdorffDist (K n) L) atTop (𝓝 0)) :
    IsConnected L :=
  ⟨hLne, isPreconnected_of_tendsto_hausdorffDist hKne hKco
    (fun n => (hKc n).isPreconnected) hLne hLco htend⟩

/-- **A compact set with arbitrarily fine touching-connected finite covers is
connected.**  If for every `ε > 0` the compact set `K` admits a finite family
`C : β → Set α` of nonempty subsets of `K`, each of diameter `≤ ε`, covering
`K`, whose "`C b` meets `C b'`" graph is connected, then `K` is connected.

This is the non-circular core of Hata's theorem: it needs only that touching
cover pieces of small diameter cannot straddle a separation, never that the
pieces themselves are connected. -/
theorem isConnected_of_forall_smallDiam_touchingConnected_cover
    {α : Type*} [MetricSpace α] {K : Set α} (hKco : IsCompact K) (hKne : K.Nonempty)
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ (β : Type) (_ : Fintype β) (C : β → Set α),
      (∀ b, (C b).Nonempty) ∧ (∀ b, C b ⊆ K) ∧ (∀ b, Metric.diam (C b) ≤ ε) ∧
      K ⊆ ⋃ b, C b ∧
      (∀ b b', Relation.ReflTransGen (fun x y => (C x ∩ C y).Nonempty) b b')) :
    IsConnected K := by
  classical
  refine ⟨hKne, ?_⟩
  by_contra hnc
  unfold IsPreconnected at hnc
  push_neg at hnc
  obtain ⟨u, v, hu, hv, hKuv, ⟨p, hp⟩, ⟨q, hq⟩, hsep⟩ := hnc
  set A : Set α := K ∩ vᶜ with hAdef
  set B : Set α := K ∩ uᶜ with hBdef
  have hAco : IsCompact A := hKco.of_isClosed_subset
    (hKco.isClosed.inter hv.isClosed_compl) Set.inter_subset_left
  have hBco : IsCompact B := hKco.of_isClosed_subset
    (hKco.isClosed.inter hu.isClosed_compl) Set.inter_subset_left
  have hmemK : ∀ x ∈ K, (x ∈ u ∧ x ∉ v) ∨ (x ∈ v ∧ x ∉ u) := by
    intro x hxK
    have hxnot : x ∉ u ∩ v := fun hx => by
      have : x ∈ K ∩ (u ∩ v) := ⟨hxK, hx⟩; rw [hsep] at this; exact this
    rcases hKuv hxK with hxu | hxv
    · exact Or.inl ⟨hxu, fun hxv => hxnot ⟨hxu, hxv⟩⟩
    · exact Or.inr ⟨hxv, fun hxu => hxnot ⟨hxu, hxv⟩⟩
  have hAne : A.Nonempty := ⟨p, hp.1, by
    rcases hmemK p hp.1 with h | h; exacts [h.2, absurd hp.2 h.2]⟩
  have hBne : B.Nonempty := ⟨q, hq.1, by
    rcases hmemK q hq.1 with h | h; exacts [absurd hq.2 h.2, h.2]⟩
  have hKAB : K ⊆ A ∪ B := by
    intro x hxK
    rcases hmemK x hxK with h | h
    · exact Or.inl ⟨hxK, h.2⟩
    · exact Or.inr ⟨hxK, h.2⟩
  have hABdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro a ⟨_, hav⟩ b ⟨hbK, hbu⟩ hab
    subst hab
    rcases hmemK a hbK with h | h
    · exact hbu h.1
    · exact hav h.1
  -- positive gap between the two disjoint compacts
  obtain ⟨w, hwmem, hwmin⟩ :=
    (hAco.prod hBco).exists_isMinOn (hAne.prod hBne)
      (continuous_dist.continuousOn (s := A ×ˢ B))
  obtain ⟨hwA, hwB⟩ := Set.mem_prod.1 hwmem
  set δ : ℝ := dist w.1 w.2 with hδdef
  have hδpos : 0 < δ := dist_pos.2 (hABdisj w.1 hwA w.2 hwB)
  have hgap : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
    intro a ha b hb
    simpa [hδdef] using (isMinOn_iff.1 hwmin) (a, b) (Set.mem_prod.2 ⟨ha, hb⟩)
  -- a cover finer than the gap
  obtain ⟨β, _, C, hCne, hCK, hCdiam, hCcov, hCchain⟩ := hcov (δ / 2) (by linarith)
  have hKbdd : Bornology.IsBounded K := hKco.isBounded
  -- each cover piece lies entirely in `A` or entirely in `B`
  have hside : ∀ b, C b ⊆ A ∨ C b ⊆ B := by
    intro b
    by_contra hcon
    rw [not_or, Set.not_subset, Set.not_subset] at hcon
    obtain ⟨⟨x, hxC, hxA⟩, ⟨y, hyC, hyB⟩⟩ := hcon
    have hxB : x ∈ B := by
      rcases hKAB (hCK b hxC) with h | h
      exacts [absurd h hxA, h]
    have hyA : y ∈ A := by
      rcases hKAB (hCK b hyC) with h | h
      exacts [h, absurd h hyB]
    have hd : dist y x ≤ δ / 2 :=
      le_trans (Metric.dist_le_diam_of_mem (hKbdd.subset (hCK b)) hyC hxC) (hCdiam b)
    exact absurd (hgap y hyA x hxB) (by linarith)
  -- touching pieces are on the same side
  have hPtouch : ∀ b b', (C b ∩ C b').Nonempty → ((C b ⊆ A) ↔ (C b' ⊆ A)) := by
    rintro b b' ⟨z, hzb, hzb'⟩
    constructor
    · intro hPb
      rcases hside b' with h | h
      · exact h
      · exact absurd rfl (hABdisj z (hPb hzb) z (h hzb'))
    · intro hPb'
      rcases hside b with h | h
      · exact h
      · exact absurd rfl (hABdisj z (hPb' hzb') z (h hzb))
  have hPconst : ∀ b b', (C b ⊆ A) ↔ (C b' ⊆ A) := by
    intro b b'
    refine Relation.ReflTransGen.head_induction_on (hCchain b b') Iff.rfl ?_
    intro x y hxy _ ih
    exact (hPtouch x y hxy).trans ih
  -- some piece is nonempty ⇒ `β` is nonempty
  obtain ⟨b₀⟩ : Nonempty β := by
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨b, -⟩ := Set.mem_iUnion.1 (hCcov hx)
    exact ⟨b⟩
  by_cases hP0 : C b₀ ⊆ A
  · have hall : ∀ b, C b ⊆ A := fun b => (hPconst b b₀).2 hP0
    have hKA : K ⊆ A := hCcov.trans (Set.iUnion_subset hall)
    obtain ⟨y, hyB⟩ := hBne
    exact absurd rfl (hABdisj y (hKA hyB.1) y hyB)
  · have hall : ∀ b, C b ⊆ B := by
      intro b
      rcases hside b with h | h
      · exact absurd ((hPconst b b₀).1 h) hP0
      · exact h
    have hKB : K ⊆ B := hCcov.trans (Set.iUnion_subset hall)
    obtain ⟨x, hxA⟩ := hAne
    exact absurd rfl (hABdisj x hxA x (hKB hxA.1))

end Foundations

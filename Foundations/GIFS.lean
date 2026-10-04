import Mathlib

open TopologicalSpace

namespace Foundations

namespace GraphIFS

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

structure GIFS (ι : Type*) [Fintype ι] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  Edge : ι → Type*
  fintypeEdge : ∀ i, Fintype (Edge i)
  nonemptyEdge : ∀ i, Nonempty (Edge i)
  tgt : ∀ i, Edge i → ι
  φ : ∀ i, Edge i → (V → V)
  c : ℝ
  c_nonneg : 0 ≤ c
  c_lt_one : c < 1
  φ_lipschitz : ∀ i (e : Edge i),
    LipschitzWith ⟨c, c_nonneg⟩ (φ i e)

private theorem hausdorffEDist_image_le {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {f : α → β} {K : NNReal} (hf : LipschitzWith K f)
    {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty) :
    Metric.hausdorffEDist (f '' s) (f '' t) ≤ K * Metric.hausdorffEDist s t := by
  refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    letI : Nonempty α := ⟨a⟩
    rw [Metric.infEDist, iInf_image]
    calc
      (⨅ b ∈ t, edist (f a) (f b)) ≤ ⨅ b ∈ t, K * edist a b := by
        gcongr with b hb
        exact hf a b
      _ = K * (⨅ b ∈ t, edist a b) := by
        letI : Nonempty t := ht.to_subtype
        simp only [iInf_subtype']
        rw [ENNReal.mul_iInf]
        intro hK hzero
        simp at hK
      _ = K * Metric.infEDist a t := rfl
      _ ≤ K * Metric.hausdorffEDist s t := by
        gcongr
        exact Metric.infEDist_le_hausdorffEDist_of_mem ha
  · rintro _ ⟨b, hb, rfl⟩
    letI : Nonempty α := ⟨b⟩
    rw [Metric.infEDist, iInf_image]
    calc
      (⨅ a ∈ s, edist (f b) (f a)) ≤ ⨅ a ∈ s, K * edist b a := by
        gcongr with a ha
        exact hf b a
      _ = K * Metric.infEDist b s := by
        letI : Nonempty s := hs.to_subtype
        rw [Metric.infEDist]
        simp only [iInf_subtype']
        rw [← ENNReal.mul_iInf]
        intro hK hzero
        simp at hK
      _ ≤ K * Metric.hausdorffEDist s t := by
        gcongr
        rw [Metric.hausdorffEDist_comm]
        exact Metric.infEDist_le_hausdorffEDist_of_mem hb

variable {ι : Type*} [Fintype ι]

namespace GIFS

noncomputable def map {ι : Type*} [Fintype ι] (G : GIFS ι V) :
    (ι → NonemptyCompacts V) → (ι → NonemptyCompacts V) := fun K i => by
  letI := G.fintypeEdge i
  letI := G.nonemptyEdge i
  exact Finset.sup' Finset.univ Finset.univ_nonempty
    (fun e => (K (G.tgt i e)).map (G.φ i e) (G.φ_lipschitz i e).continuous)

@[simp] theorem coe_map {ι : Type*} [Fintype ι] (G : GIFS ι V)
    (K : ι → NonemptyCompacts V) (i : ι) :
    ((G.map K) i : Set V) = ⋃ e : G.Edge i, G.φ i e '' (K (G.tgt i e)) := by
  classical
  letI := G.fintypeEdge i
  letI := G.nonemptyEdge i
  let f : G.Edge i → NonemptyCompacts V := fun e =>
    (K (G.tgt i e)).map (G.φ i e) (G.φ_lipschitz i e).continuous
  have hf : ∀ (s : Finset (G.Edge i)) (hs : s.Nonempty),
      ((s.sup' hs f : NonemptyCompacts V) : Set V) =
        ⋃ e ∈ s, G.φ i e '' (K (G.tgt i e)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact False.elim (hs.elim (fun e he => by simpa using he))
    | @insert a s ha ih =>
        by_cases hs' : s.Nonempty
        · rw [Finset.sup'_insert hs' f, NonemptyCompacts.coe_sup, ih hs']
          simp [f]
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst s
          simp [Finset.sup'_singleton, f]
  rw [map]
  simpa [f] using hf Finset.univ Finset.univ_nonempty

theorem map_lipschitz (G : GIFS ι V) :
    LipschitzWith ⟨G.c, G.c_nonneg⟩ G.map := by
  change ∀ K L, edist (G.map K) (G.map L) ≤
    ENNReal.ofNNReal ⟨G.c, G.c_nonneg⟩ * edist K L
  intro K L
  rw [edist_pi_le_iff]
  intro i
  classical
  letI := G.fintypeEdge i
  letI := G.nonemptyEdge i
  rw [show edist (G.map K i) (G.map L i) =
      Metric.hausdorffEDist ((G.map K i : NonemptyCompacts V) : Set V)
        ((G.map L i : NonemptyCompacts V) : Set V) by rfl]
  rw [G.coe_map, G.coe_map]
  refine le_trans (Metric.hausdorffEDist_iUnion_le
    (s := fun e : G.Edge i => G.φ i e '' (K (G.tgt i e)))
    (t := fun e : G.Edge i => G.φ i e '' (L (G.tgt i e)))) ?_
  simp only [iSup_le_iff]
  intro e
  refine (hausdorffEDist_image_le (G.φ_lipschitz i e)
    (K (G.tgt i e)).nonempty (L (G.tgt i e)).nonempty).trans ?_
  gcongr
  exact (edist_pi_le_iff.mp (le_refl (edist K L))) (G.tgt i e)

theorem map_contracting (G : GIFS ι V) :
    ContractingWith ⟨G.c, G.c_nonneg⟩ G.map :=
  ⟨by exact_mod_cast G.c_lt_one, G.map_lipschitz⟩

noncomputable def attractor [Nonempty V] (G : GIFS ι V) : ι → NonemptyCompacts V :=
  ContractingWith.fixedPoint _ G.map_contracting

theorem map_attractor [Nonempty V] (G : GIFS ι V) :
    G.map G.attractor = G.attractor :=
  ContractingWith.fixedPoint_isFixedPt _

theorem attractor_unique [Nonempty V] (G : GIFS ι V)
    {K : ι → NonemptyCompacts V} (h : G.map K = K) : K = G.attractor :=
  G.map_contracting.fixedPoint_unique h

/-- **A graph-directed self-affine set is regular closed once one piece has
nonempty interior.**  If the digraph is (reflexively-transitively) connected,
each `φ` is an open map, and `K` solves the GIFS equation `G.map K = K` with
`interior (K i₀) ≠ ∅`, then every piece `K i` equals the closure of its
interior.  No open-set / separation condition is needed: the interiors spread
along edges, `G.map` preserves "lands inside the interiors", so every iterate
of a point-tuple stays inside the interiors, and its Hausdorff limit is `K`. -/
theorem regularClosed_of_interior_nonempty [Nonempty V] (G : GIFS ι V)
    (hopen : ∀ i (e : G.Edge i), IsOpenMap (G.φ i e))
    (hconn : ∀ i j : ι, Relation.ReflTransGen
      (fun a b => ∃ e : G.Edge a, G.tgt a e = b) i j)
    {K : ι → NonemptyCompacts V}
    (hK : G.map K = K)
    (i₀ : ι) (hint : (interior (K i₀ : Set V)).Nonempty) :
    ∀ i, (K i : Set V) = closure (interior (K i : Set V)) := by
  classical
  set W : ι → Set V := fun i => interior (K i : Set V) with hWdef
  -- carrier form of the GIFS equation
  have hcov : ∀ i, (K i : Set V)
      = ⋃ e : G.Edge i, G.φ i e '' (K (G.tgt i e) : Set V) := by
    intro i
    have h := congrArg (fun F : ι → NonemptyCompacts V => (F i : Set V)) hK
    rw [G.coe_map] at h
    exact h.symm
  -- `φ e` maps the interior of the target piece into the interior of the source
  have hφW : ∀ i (e : G.Edge i), G.φ i e '' (W (G.tgt i e)) ⊆ W i := by
    intro i e
    have hopen' : IsOpen (G.φ i e '' (W (G.tgt i e))) := hopen i e _ isOpen_interior
    have hsub : G.φ i e '' (W (G.tgt i e)) ⊆ (K i : Set V) := by
      refine (Set.image_mono interior_subset).trans ?_
      rw [hcov i]
      exact Set.subset_iUnion
        (fun e : G.Edge i => G.φ i e '' (K (G.tgt i e) : Set V)) e
    exact interior_maximal hsub hopen'
  -- step 1: every piece has nonempty interior
  have hWne : ∀ i, (W i).Nonempty := by
    intro i
    refine (hconn i i₀).head_induction_on hint ?_
    intro x y hxy _ ih
    obtain ⟨e, he⟩ := hxy
    obtain ⟨w, hw⟩ := ih
    exact ⟨G.φ x e w, hφW x e ⟨w, by rw [he]; exact hw, rfl⟩⟩
  -- step 2: `G.map` preserves "carriers ⊆ interiors"
  have hmapW : ∀ S : ι → NonemptyCompacts V, (∀ j, (S j : Set V) ⊆ W j) →
      ∀ i, ((G.map S) i : Set V) ⊆ W i := by
    intro S hS i
    rw [G.coe_map]
    refine Set.iUnion_subset (fun e => ?_)
    exact (Set.image_mono (hS _)).trans (hφW i e)
  -- step 3: iterate the point-tuple; stays inside the interiors
  set x : ι → V := fun j => (hWne j).choose with hxdef
  have hx : ∀ j, x j ∈ W j := fun j => (hWne j).choose_spec
  set K₀ : ι → NonemptyCompacts V := fun j =>
    ⟨⟨{x j}, isCompact_singleton⟩, Set.singleton_nonempty _⟩ with hK₀def
  have hK₀W : ∀ j, (K₀ j : Set V) ⊆ W j := by
    intro j; simpa [hK₀def] using Set.singleton_subset_iff.mpr (hx j)
  have hiterW : ∀ n i, ((G.map^[n] K₀) i : Set V) ⊆ W i := by
    intro n
    induction n with
    | zero => intro i; simpa using hK₀W i
    | succ n ih =>
        intro i
        rw [Function.iterate_succ_apply']
        exact hmapW _ ih i
  -- step 4: the iterates converge to `K`
  have htend : Filter.Tendsto (fun n => G.map^[n] K₀) Filter.atTop
      (nhds G.attractor) :=
    G.map_contracting.tendsto_iterate_fixedPoint K₀
  have htendK : Filter.Tendsto (fun n => G.map^[n] K₀) Filter.atTop (nhds K) := by
    rw [G.attractor_unique hK]; exact htend
  -- step 5: pieces are the closure of their interior
  intro i
  refine Set.Subset.antisymm ?_
    (closure_minimal interior_subset (K i).isCompact.isClosed)
  intro y hy
  -- Hausdorff distance of the `i`-th coordinates tends to 0
  have htendi : Filter.Tendsto (fun n => (G.map^[n] K₀) i) Filter.atTop (nhds (K i)) :=
    ((continuous_apply i).tendsto K).comp htendK
  have hdist : Filter.Tendsto
      (fun n => edist ((G.map^[n] K₀) i) (K i)) Filter.atTop (nhds 0) := by
    simpa [edist_self] using htendi.edist (tendsto_const_nhds (x := K i))
  -- `y` is in the closure of the union of the (interior-contained) iterates
  set U : Set V := ⋃ n, ((G.map^[n] K₀) i : Set V) with hUdef
  have hyU : y ∈ closure U := by
    rw [Metric.mem_closure_iff_infEDist_zero]
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto hdist (Filter.Eventually.of_forall (fun n => ?_))
    have hle1 : Metric.infEDist y U
        ≤ Metric.infEDist y ((G.map^[n] K₀) i : Set V) :=
      Metric.infEDist_anti
        (Set.subset_iUnion (fun n => ((G.map^[n] K₀) i : Set V)) n)
    have hle2 : Metric.infEDist y ((G.map^[n] K₀) i : Set V)
        ≤ Metric.hausdorffEDist ((G.map^[n] K₀) i : Set V) (K i : Set V) := by
      rw [Metric.hausdorffEDist_comm]
      exact Metric.infEDist_le_hausdorffEDist_of_mem hy
    exact le_trans (le_trans hle1 hle2) (le_of_eq rfl)
  have hUW : U ⊆ W i := Set.iUnion_subset (fun n => hiterW n i)
  exact closure_mono hUW hyU

end GIFS

end GraphIFS

end Foundations

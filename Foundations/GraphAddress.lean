import Mathlib
import Foundations.GIFS

/-!
# `Foundations.GraphAddress`

The address map for a graph-directed iterated function system.  Every point of
the attractor piece `G.attractor i` is the limit of the compositions
`φ e₀ ∘ φ e₁ ∘ …` along some infinite edge-path from `i` (`exists_address`),
and conversely every such infinite path converges to a point of
`G.attractor i` (`InfPath.value_mem_attractor`).  This is the engine behind the
"boundary-graph walk set" characterisations of Siegel–Thuswaldner (Chapter 5):
an intersection `K i ∩ (K j + t)` is exactly the set of common addresses.

Also: a finite digraph in which every node has at least one out-edge carries an
infinite forward walk from every node (`exists_infinitePath_of_out`).
-/

namespace Foundations
namespace GraphIFS

open Filter Topology Metric TopologicalSpace
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

namespace GIFS

/-- An infinite edge-path in the digraph of `G`, starting at node `i`. -/
structure InfPath (G : GIFS ι V) (i : ι) where
  state : ℕ → ι
  edge : ∀ n, G.Edge (state n)
  state_zero : state 0 = i
  state_succ : ∀ n, state (n + 1) = G.tgt (state n) (edge n)

variable {G : GIFS ι V} {i : ι}

/-- The `j`-th attractor piece as a carrier set, unfolded through the GIFS
equation once. -/
theorem attractor_carrier_eq (G : GIFS ι V) [Nonempty V] (j : ι) :
    (G.attractor j : Set V)
      = ⋃ e : G.Edge j, G.φ j e '' (G.attractor (G.tgt j e) : Set V) := by
  have h := congrArg (fun F : ι → NonemptyCompacts V => (F j : Set V)) G.map_attractor
  rw [G.coe_map] at h
  exact h.symm

/-- The image of an attractor point under one edge map stays in the source
attractor piece. -/
theorem phi_mem_attractor [Nonempty V] (G : GIFS ι V) (j : ι) (e : G.Edge j)
    {z : V} (hz : z ∈ (G.attractor (G.tgt j e) : Set V)) :
    G.φ j e z ∈ (G.attractor j : Set V) := by
  rw [attractor_carrier_eq]
  exact Set.mem_iUnion.2 ⟨e, ⟨z, hz, rfl⟩⟩

/-- A uniform bound on the diameters of the attractor pieces. -/
noncomputable def diamBound (G : GIFS ι V) [Nonempty V] : ℝ :=
  ⨆ j : ι, Metric.diam (G.attractor j : Set V)

theorem diam_le_diamBound (G : GIFS ι V) [Nonempty V] (j : ι) :
    Metric.diam (G.attractor j : Set V) ≤ G.diamBound :=
  le_ciSup (f := fun j => Metric.diam (G.attractor j : Set V))
    ((Set.finite_range _).bddAbove) j

theorem diamBound_nonneg (G : GIFS ι V) [Nonempty V] : 0 ≤ G.diamBound :=
  le_trans Metric.diam_nonneg (G.diam_le_diamBound (Classical.arbitrary ι))

namespace InfPath

variable {G : GIFS ι V} {i : ι}

/-- `approx p n = φ e₀ ∘ φ e₁ ∘ … ∘ φ e_{n-1}` (as a self-map of `V`), via the
inner recursion `approx (n+1) x = approx n (φ eₙ x)`. -/
noncomputable def approx (p : InfPath G i) : ℕ → V → V
  | 0 => id
  | (n + 1) => fun x => p.approx n (G.φ (p.state n) (p.edge n) x)

@[simp] theorem approx_zero (p : InfPath G i) : p.approx 0 = id := rfl

theorem approx_succ (p : InfPath G i) (n : ℕ) (x : V) :
    p.approx (n + 1) x = p.approx n (G.φ (p.state n) (p.edge n) x) := rfl

/-- Each `approx p n` is `cⁿ`-Lipschitz. -/
theorem approx_lipschitz (p : InfPath G i) (n : ℕ) :
    LipschitzWith (⟨G.c, G.c_nonneg⟩ ^ n) (p.approx n) := by
  set K : ℝ≥0 := ⟨G.c, G.c_nonneg⟩ with hK
  induction n with
  | zero =>
      show LipschitzWith (K ^ 0) (id : V → V)
      rw [pow_zero K]
      exact LipschitzWith.id
  | succ n ih =>
      have hφ : LipschitzWith K (G.φ (p.state n) (p.edge n)) := by
        rw [hK]; exact G.φ_lipschitz (p.state n) (p.edge n)
      have hcomp := ih.comp hφ
      show LipschitzWith (K ^ (n + 1))
        (p.approx n ∘ G.φ (p.state n) (p.edge n))
      rw [pow_succ K n]
      exact hcomp

theorem approx_dist_le (p : InfPath G i) (n : ℕ) (a b : V) :
    dist (p.approx n a) (p.approx n b) ≤ G.c ^ n * dist a b := by
  have h := (p.approx_lipschitz n).dist_le_mul a b
  calc dist (p.approx n a) (p.approx n b)
      ≤ ((⟨G.c, G.c_nonneg⟩ : ℝ≥0) ^ n : ℝ) * dist a b := h
    _ = G.c ^ n * dist a b := by norm_cast

/-- If `z` lies in the attractor piece at `p.state n`, then `approx p n z`
lands back in the attractor piece at `i`. -/
theorem approx_mem_attractor [Nonempty V] (p : InfPath G i) :
    ∀ n z, z ∈ (G.attractor (p.state n) : Set V) →
      p.approx n z ∈ (G.attractor i : Set V) := by
  intro n
  induction n with
  | zero =>
      intro z hz
      rw [approx_zero]
      rw [p.state_zero] at hz
      exact hz
  | succ n ih =>
      intro z hz
      rw [approx_succ]
      refine ih _ ?_
      rw [p.state_succ n] at hz
      rw [attractor_carrier_eq]
      exact Set.mem_iUnion.2 ⟨p.edge n, ⟨z, hz, rfl⟩⟩

/-- For any admissible point-choice `y n ∈ attractor (p.state n)`, consecutive
terms of `n ↦ approx p n (y n)` are geometrically close. -/
theorem approxSeq_dist_le [Nonempty V] (p : InfPath G i) (y : ℕ → V)
    (hy : ∀ n, y n ∈ (G.attractor (p.state n) : Set V)) (n : ℕ) :
    dist (p.approx n (y n)) (p.approx (n + 1) (y (n + 1)))
      ≤ G.diamBound * G.c ^ n := by
  rw [approx_succ]
  have hmem2 : G.φ (p.state n) (p.edge n) (y (n + 1))
      ∈ (G.attractor (p.state n) : Set V) := by
    have hy1 : y (n + 1) ∈ (G.attractor (G.tgt (p.state n) (p.edge n)) : Set V) := by
      have := hy (n + 1); rwa [p.state_succ n] at this
    exact phi_mem_attractor G (p.state n) (p.edge n) hy1
  have hdist : dist (y n) (G.φ (p.state n) (p.edge n) (y (n + 1)))
      ≤ Metric.diam (G.attractor (p.state n) : Set V) :=
    Metric.dist_le_diam_of_mem (G.attractor (p.state n)).isCompact.isBounded (hy n) hmem2
  calc dist (p.approx n (y n))
        (p.approx n (G.φ (p.state n) (p.edge n) (y (n + 1))))
      ≤ G.c ^ n * dist (y n) (G.φ (p.state n) (p.edge n) (y (n + 1))) :=
        p.approx_dist_le n _ _
    _ ≤ G.c ^ n * Metric.diam (G.attractor (p.state n) : Set V) :=
        mul_le_mul_of_nonneg_left hdist (pow_nonneg G.c_nonneg n)
    _ ≤ G.c ^ n * G.diamBound :=
        mul_le_mul_of_nonneg_left (G.diam_le_diamBound _) (pow_nonneg G.c_nonneg n)
    _ = G.diamBound * G.c ^ n := by ring

theorem approxSeq_cauchy [Nonempty V] (p : InfPath G i) (y : ℕ → V)
    (hy : ∀ n, y n ∈ (G.attractor (p.state n) : Set V)) :
    CauchySeq (fun n => p.approx n (y n)) :=
  cauchySeq_of_le_geometric G.c G.diamBound G.c_lt_one
    (fun n => p.approxSeq_dist_le y hy n)

/-- Canonical admissible point-choice: a chosen point of each attractor piece. -/
noncomputable def canSeq (p : InfPath G i) [Nonempty V] (n : ℕ) : V :=
  (G.attractor (p.state n)).nonempty.choose

theorem canSeq_mem (p : InfPath G i) [Nonempty V] (n : ℕ) :
    p.canSeq n ∈ (G.attractor (p.state n) : Set V) :=
  (G.attractor (p.state n)).nonempty.choose_spec

/-- The point addressed by the infinite path `p`. -/
noncomputable def value (p : InfPath G i) [Nonempty V] : V :=
  (cauchySeq_tendsto_of_complete (p.approxSeq_cauchy p.canSeq p.canSeq_mem)).choose

theorem tendsto_value_canSeq (p : InfPath G i) [Nonempty V] :
    Tendsto (fun n => p.approx n (p.canSeq n)) atTop (𝓝 p.value) :=
  (cauchySeq_tendsto_of_complete (p.approxSeq_cauchy p.canSeq p.canSeq_mem)).choose_spec

/-- Any admissible point-choice addresses the same point. -/
theorem tendsto_value_of_mem [Nonempty V] (p : InfPath G i) (y : ℕ → V)
    (hy : ∀ n, y n ∈ (G.attractor (p.state n) : Set V)) :
    Tendsto (fun n => p.approx n (y n)) atTop (𝓝 p.value) := by
  have hbound : ∀ n, dist (p.approx n (p.canSeq n)) (p.approx n (y n))
      ≤ G.diamBound * G.c ^ n := by
    intro n
    have hdd : dist (p.canSeq n) (y n)
        ≤ Metric.diam (G.attractor (p.state n) : Set V) :=
      Metric.dist_le_diam_of_mem (G.attractor (p.state n)).isCompact.isBounded
        (p.canSeq_mem n) (hy n)
    calc dist (p.approx n (p.canSeq n)) (p.approx n (y n))
        ≤ G.c ^ n * dist (p.canSeq n) (y n) := p.approx_dist_le n _ _
      _ ≤ G.c ^ n * Metric.diam (G.attractor (p.state n) : Set V) :=
          mul_le_mul_of_nonneg_left hdd (pow_nonneg G.c_nonneg n)
      _ ≤ G.c ^ n * G.diamBound :=
          mul_le_mul_of_nonneg_left (G.diam_le_diamBound _) (pow_nonneg G.c_nonneg n)
      _ = G.diamBound * G.c ^ n := by ring
  have hgeom : Tendsto (fun n => G.diamBound * G.c ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one G.c_nonneg G.c_lt_one
    simpa using (this.const_mul G.diamBound)
  have hdist0 : Tendsto
      (fun n => dist (p.approx n (p.canSeq n)) (p.approx n (y n))) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg) hbound hgeom
  exact (p.tendsto_value_canSeq).congr_dist hdist0

theorem value_mem_attractor [Nonempty V] (p : InfPath G i) :
    p.value ∈ (G.attractor i : Set V) :=
  IsClosed.mem_of_tendsto (G.attractor i).isCompact.isClosed
    p.tendsto_value_canSeq
    (Eventually.of_forall (fun n =>
      p.approx_mem_attractor n (p.canSeq n) (p.canSeq_mem n)))

end InfPath

/-- **Address surjectivity.** Every point of the attractor piece `G.attractor i`
is addressed by some infinite edge-path from `i`. -/
theorem exists_address [Nonempty V] (G : GIFS ι V) (i : ι) {x : V}
    (hx : x ∈ (G.attractor i : Set V)) :
    ∃ p : InfPath G i, x = p.value := by
  classical
  have hdecomp : ∀ (j : ι) (z : V), z ∈ (G.attractor j : Set V) →
      ∃ (e : G.Edge j) (z' : V),
        z' ∈ (G.attractor (G.tgt j e) : Set V) ∧ z = G.φ j e z' := by
    intro j z hz
    rw [attractor_carrier_eq] at hz
    obtain ⟨e, hze⟩ := Set.mem_iUnion.1 hz
    obtain ⟨z', hz', hzz⟩ := hze
    exact ⟨e, z', hz', hzz.symm⟩
  choose E W hWmem hWeq using hdecomp
  -- iterate the decomposition, carrying the membership proof
  let S : (Σ' (j : ι), {z : V // z ∈ (G.attractor j : Set V)}) →
      (Σ' (j : ι), {z : V // z ∈ (G.attractor j : Set V)}) := fun s =>
    ⟨G.tgt s.1 (E s.1 s.2.1 s.2.2),
      ⟨W s.1 s.2.1 s.2.2, hWmem s.1 s.2.1 s.2.2⟩⟩
  let go : ℕ → Σ' (j : ι), {z : V // z ∈ (G.attractor j : Set V)} := fun n =>
    Nat.rec ⟨i, ⟨x, hx⟩⟩ (fun _ s => S s) n
  let p : InfPath G i :=
    { state := fun n => (go n).1
      edge := fun n => E (go n).1 (go n).2.1 (go n).2.2
      state_zero := rfl
      state_succ := fun n => rfl }
  have hpt_mem : ∀ n, (go n).2.1 ∈ (G.attractor (p.state n) : Set V) :=
    fun n => (go n).2.2
  have happrox : ∀ n, p.approx n ((go n).2.1) = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [InfPath.approx_succ]
        have hkey : G.φ (p.state n) (p.edge n) ((go (n + 1)).2.1) = (go n).2.1 :=
          (hWeq (go n).1 (go n).2.1 (go n).2.2).symm
        rw [hkey]; exact ih
  have htende : Tendsto (fun n => p.approx n ((go n).2.1)) atTop (𝓝 p.value) :=
    p.tendsto_value_of_mem (fun n => (go n).2.1) hpt_mem
  have htendx : Tendsto (fun n => p.approx n ((go n).2.1)) atTop (𝓝 x) := by
    have h : (fun n => p.approx n ((go n).2.1)) = (fun _ => x) := funext happrox
    rw [h]; exact tendsto_const_nhds
  exact ⟨p, tendsto_nhds_unique htendx htende⟩

/-- **König for finite digraphs.** If every node of a finite digraph has at
least one out-edge, then from every node there is an infinite forward walk. -/
theorem exists_infinitePath_of_out (G : GIFS ι V) (i : ι) :
    Nonempty (InfPath G i) := by
  classical
  let e : ∀ j : ι, G.Edge j := fun j => Classical.choice (G.nonemptyEdge j)
  let st : ℕ → ι := fun n => Nat.rec i (fun _ j => G.tgt j (e j)) n
  exact ⟨{ state := st
           edge := fun n => e (st n)
           state_zero := rfl
           state_succ := fun n => rfl }⟩

end GIFS

end GraphIFS
end Foundations

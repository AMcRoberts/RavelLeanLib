import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.GIFS
import Foundations.GraphAddress

/-!
# Siegel central tiles as graph-directed IFS attractors

Parted out of `Sources/SiegelRauzyFractals.lean` (Siegel–Thuswaldner, *Topological
properties of Rauzy fractals*, Mém. SMF 118, ch. 2).  Faithful transcription of
Siegel's own presentation — deliberately not routed through Queffélec,
*Substitution Dynamical Systems – Spectral Analysis* (paywalled).

`siegelPrefixVector`, `siegelCentralTile` / `siegelCentralSubtile`, the
`CentralTileSetup` data with its projection / tile / subtile / `srs` /
`dualSubstitution` / `dualIterate` accessors, compactness, the prefix–suffix
edge set `EdgeInto`, the induced `Foundations.GraphIFS.GIFS` (`toGIFS`), and
Theorem 2.6's GIFS equation (`theorem26_gifs_proof`) + attractor identity
(`toGIFS_attractor_core`).  Theorem 2.6's regular-closedness `⊆`-direction is a
auxiliary dependency and stays in `Sources/SiegelRauzyFractals.lean` for now.
-/

namespace Foundations
namespace RauzyCentralTile

open Filter Topology Function
open scoped BigOperators Matrix
open Foundations.GraphIFS

def siegelPrefixVector {A : Type*} [DecidableEq A]
    (u : ℕ → A) (k : ℕ) : A → ℤ :=
  fun a => (Foundations.WordSubstitution.parikh (List.ofFn
    (fun i : Fin k => u i.1)) a : ℤ)

def betaContractingSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (conjugateEigenvectors : Set E) : Submodule ℝ E :=
  Submodule.span ℝ conjugateEigenvectors

def betaExpandingLine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dominantEigenvector : E) : Submodule ℝ E :=
  Submodule.span ℝ {dominantEigenvector}

def betaSupplementarySpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (minimalPolynomialAction : E →ₗ[ℝ] E) : Submodule ℝ E :=
  LinearMap.range minimalPolynomialAction

def contractingProjection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Submodule ℝ E) (L : E →ₗ[ℝ] P) : E →ₗ[ℝ] P := L

def siegelCentralTile {A E : Type*} [DecidableEq A] [TopologicalSpace E]
    (u : ℕ → A) (projection : (A → ℤ) → E) : Set E :=
  closure {x | ∃ k, x = projection (siegelPrefixVector u k)}

def siegelCentralSubtile {A E : Type*} [DecidableEq A] [TopologicalSpace E]
    (u : ℕ → A) (projection : (A → ℤ) → E) (a : A) : Set E :=
  closure {x | ∃ k, u k = a ∧ x = projection (siegelPrefixVector u k)}

structure CentralTileSetup (A : Type*) [Fintype A] [DecidableEq A] where
  σ : Foundations.WordSubstitution.Substitution A
  hne : ∀ a, σ a ≠ []
  u : ℕ → A
  hfix : Foundations.Substitutions.Dynamics.IsFixedPoint σ u
  split : Foundations.RauzyProjection.ContractingSplitting (A → ℝ)
  hM : split.M = Matrix.mulVecLin ((Foundations.WordSubstitution.incidenceMatrix σ).map
    (fun n : ℕ => (n : ℝ)))
  hprim : ∃ n, 0 < n ∧ ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate σ n a
  hHc_inj : Function.Injective (fun w : ↥split.Hc =>
    (⟨split.M w, split.Hc_invariant w w.2⟩ : ↥split.Hc))
  /-- The positive Perron left eigenvector used in the face model of `Γ_srs`.
  This is part of the arithmetic realization, not a conclusion of any tile
  theorem. -/
  pairing : A → ℝ
  pairing_pos : ∀ a, 0 < pairing a
  pairingEigenvalue : ℝ
  pairingEigenvalue_gt_one : 1 < pairingEigenvalue
  pairing_eigen : ∀ x : A → ℝ,
    ∑ a, (split.M x) a * pairing a =
      pairingEigenvalue * ∑ a, x a * pairing a
  /-- Uniform separation of the actual self-replicating faces. Concludes
  from `p.1 ≠ q.1` (the real-valued projections differ), not `p ≠ q`: the
  source (Siegel–Thuswaldner, Def. 3.2) allows a single point `π(x)` to lie
  in several letters' faces `[π(x), i]` at once — indeed `x = 0` trivially
  satisfies every letter's window `0 ≤ ⟨x,v⟩ < ⟨eᵢ,v⟩` since the window is
  nonempty (`pairing_pos`) — so `p ≠ q → δ ≤ dist p.1 q.1` is unsatisfiable
  in general (take `p = (⟨proj 0, _⟩, a)`, `q = (⟨proj 0, _⟩, b)` for any
  `a ≠ b`: `p ≠ q` but `dist p.1 q.1 = 0`). What the source, and every
  actual use of this field, needs is only that *distinct real points* are
  separated. -/
  srs_uniformlyDiscrete : ∃ δ > 0, ∀ p q : (↥split.Hc × A),
    (∃ x : A → ℤ, p.1 = ⟨split.proj (fun a => (x a : ℝ)),
      split.proj_mem (fun a => (x a : ℝ))⟩ ∧
      0 ≤ ∑ a, (x a : ℝ) * pairing a ∧
      ∑ a, (x a : ℝ) * pairing a < pairing p.2) →
    (∃ x : A → ℤ, q.1 = ⟨split.proj (fun a => (x a : ℝ)),
      split.proj_mem (fun a => (x a : ℝ))⟩ ∧
      0 ≤ ∑ a, (x a : ℝ) * pairing a ∧
      ∑ a, (x a : ℝ) * pairing a < pairing q.2) →
    p.1 ≠ q.1 → δ ≤ dist p.1 q.1
  hzero : ∀ b, (0 : A → ℝ) ∈ siegelCentralSubtile u
    (fun v => split.proj (fun x => (v x : ℝ))) b

noncomputable def CentralTileSetup.embed {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : (A → ℤ) → (A → ℝ) :=
  fun v a => (v a : ℝ)

noncomputable def CentralTileSetup.proj {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : (A → ℤ) → (A → ℝ) :=
  fun v => T.split.proj (T.embed v)

noncomputable def CentralTileSetup.tile {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : Set (A → ℝ) :=
  siegelCentralTile T.u T.proj

noncomputable def CentralTileSetup.subtile {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) : Set (A → ℝ) :=
  siegelCentralSubtile T.u T.proj a

theorem CentralTileSetup.tile_eq_iUnion_subtile {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : T.tile = ⋃ a, T.subtile a := by
  classical
  unfold CentralTileSetup.tile CentralTileSetup.subtile siegelCentralTile
    siegelCentralSubtile
  let s : A → Set (A → ℝ) := fun a =>
    {x | ∃ k, T.u k = a ∧ x = T.proj (siegelPrefixVector T.u k)}
  have hs : (⋃ a, s a) = {x | ∃ k, x = T.proj (siegelPrefixVector T.u k)} := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨a, ⟨k, hak, rfl⟩⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact Set.mem_iUnion.2 ⟨T.u k, ⟨k, rfl, rfl⟩⟩
  have hc : closure (⋃ a, s a) = ⋃ a, closure (s a) := by
    apply le_antisymm
    · have hsub : (⋃ a, s a) ⊆ ⋃ a, closure (s a) :=
        Set.iUnion_mono fun a => subset_closure
      apply closure_minimal hsub
      exact isClosed_iUnion_of_finite (fun a => isClosed_closure)
    · intro x hx
      rcases Set.mem_iUnion.1 hx with ⟨a, hax⟩
      exact closure_mono (Set.subset_iUnion s a) hax
  rw [← hs, hc]

theorem CentralTileSetup.proj_prefixVector_succ_blockLen
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) (k : ℕ) :
    T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u
      (Foundations.Substitutions.Dynamics.blockLen T.σ T.u k)) =
      T.split.M (T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u k)) := by
  have hp := T.hfix.substituteWord_streamPrefix_eq k
  have hv := Foundations.Substitutions.Dynamics.parikh_substituteWord_eq_mulVec
    T.σ (Foundations.Substitutions.Dynamics.streamPrefix T.u k)
  have hcast : T.embed (Foundations.Substitutions.Dynamics.prefixVector T.u
      (Foundations.Substitutions.Dynamics.blockLen T.σ T.u k)) =
      T.split.M (T.embed (Foundations.Substitutions.Dynamics.prefixVector T.u k)) := by
    rw [T.hM]
    have hv' := congrArg (fun q : A → ℕ => fun a => (q a : ℝ)) hv
    rw [hp] at hv'
    change (fun a => ((Foundations.WordSubstitution.parikh
      (Foundations.Substitutions.Dynamics.streamPrefix T.u
        (Foundations.Substitutions.Dynamics.blockLen T.σ T.u k)) a : ℤ) : ℝ)) = _
    change (fun a => ((Foundations.WordSubstitution.parikh
      (Foundations.Substitutions.Dynamics.streamPrefix T.u
        (Foundations.Substitutions.Dynamics.blockLen T.σ T.u k)) a : ℤ) : ℝ)) =
      ((Foundations.WordSubstitution.incidenceMatrix T.σ).map
        (fun n : ℕ => (n : ℝ))).mulVec
        (fun b => ((Foundations.Substitutions.Dynamics.prefixVector T.u k b : ℤ) : ℝ))
    funext a
    have hva := congrFun hv' a
    simpa [CentralTileSetup.embed, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Foundations.Substitutions.Dynamics.prefixVector,
      Nat.cast_sum, Nat.cast_mul, Matrix.map_apply] using hva
  unfold CentralTileSetup.proj
  rw [hcast, T.split.proj_comm]

/-- `embed` intertwines the integer incidence action with `split.M`. -/
theorem CentralTileSetup.embed_mulVec_incidence
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) (v : A → ℤ) :
    T.embed (((Foundations.WordSubstitution.incidenceMatrix T.σ).map
        (fun n : ℕ => (n : ℤ))) *ᵥ v)
      = T.split.M (T.embed v) := by
  rw [T.hM, Matrix.mulVecLin_apply]
  funext a
  simp only [CentralTileSetup.embed, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  ring

/-- Deliverable 4 — Siegel–Thuswaldner §2.2.3: the projected broken line stays
bounded (Pisot ⇒ the discrete line stays at bounded distance of the expanding
direction).  The greedy `DesubStep` recursion self-bounds: the block-collapse
case forces the projected prefix into the fixed set of a strict contraction
(hence norm `0`), and the descent case yields `‖·‖ ≤ B/(1-c)` by strong
induction. -/
theorem CentralTileSetup.isBounded_proj_prefixImages
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) :
    Bornology.IsBounded (T.split.proj '' {x |
      ∃ k, x = T.embed (Foundations.Substitutions.Dynamics.prefixVector T.u k)}) := by
  classical
  haveI : Nonempty A := ⟨T.u 0⟩
  -- abbreviations (plain `let`-free; write them out to avoid fold/unfold friction)
  have hc1 : (0 : ℝ) < 1 - T.split.c := by have := T.split.c_lt_one; linarith
  set Bset : Finset ℝ :=
    Finset.univ.biUnion (fun b : A =>
      (Finset.range ((T.σ b).length + 1)).image
        (fun r => ‖T.split.proj (T.embed
          (fun a => (Foundations.WordSubstitution.parikh ((T.σ b).take r) a : ℤ)))‖))
    with hBsetdef
  have hBset_ne : Bset.Nonempty :=
    ⟨_, Finset.mem_biUnion.2 ⟨Classical.arbitrary A, Finset.mem_univ _,
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩⟩
  set B : ℝ := Bset.max' hBset_ne with hBdef
  have hB0 : 0 ≤ B :=
    le_trans (norm_nonneg _) (Bset.le_max' _
      (Finset.mem_biUnion.2 ⟨Classical.arbitrary A, Finset.mem_univ _,
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩))
  set R : ℝ := B / (1 - T.split.c) with hRdef
  have hR0 : 0 ≤ R := div_nonneg hB0 hc1.le
  -- every short-prefix projection is ≤ B
  have hshort_le : ∀ (b : A) (r : ℕ), r < (T.σ b).length →
      ‖T.split.proj (T.embed
        (fun a => (Foundations.WordSubstitution.parikh ((T.σ b).take r) a : ℤ)))‖ ≤ B :=
    fun b r hr => Bset.le_max' _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
        Finset.mem_image.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_lt hr), rfl⟩⟩)
  -- key: every projected prefix has norm ≤ R
  have key : ∀ k, ‖T.split.proj (T.embed
      (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖ ≤ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨d⟩ := Foundations.Substitutions.Dynamics.exists_desubStep T.hfix T.hne k
      by_cases hjk : d.j = k
      · -- block collapse: proj(pv k) is a fixed vector of a strict contraction
        have hbk : Foundations.Substitutions.Dynamics.blockLen T.σ T.u k = k := by
          have h1 : k ≤ Foundations.Substitutions.Dynamics.blockLen T.σ T.u k := by
            rw [← hjk]; exact Foundations.Substitutions.Dynamics.le_blockLen T.hne d.j
          have h2 : Foundations.Substitutions.Dynamics.blockLen T.σ T.u k ≤ k := by
            calc Foundations.Substitutions.Dynamics.blockLen T.σ T.u k
                = Foundations.Substitutions.Dynamics.blockLen T.σ T.u d.j := by rw [hjk]
              _ ≤ k := d.block_le
          exact le_antisymm h2 h1
        have hfix : T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))
            = T.split.M (T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))) := by
          have h := T.proj_prefixVector_succ_blockLen k
          rw [hbk] at h
          simpa [CentralTileSetup.proj] using h
        have hmem : T.split.proj (T.embed
            (Foundations.Substitutions.Dynamics.prefixVector T.u k)) ∈ T.split.Hc :=
          T.split.proj_mem _
        have hle : ‖T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖
            ≤ T.split.c * ‖T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖ := by
          calc ‖T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖
              = ‖T.split.M (T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u k)))‖ := by rw [← hfix]
            _ ≤ T.split.c * ‖T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖ :=
                T.split.contract _ hmem
        nlinarith [norm_nonneg (T.split.proj (T.embed
          (Foundations.Substitutions.Dynamics.prefixVector T.u k))), T.split.c_lt_one, hR0]
      · -- descent
        have hlt : d.j < k := lt_of_le_of_ne d.j_le hjk
        have hih := ih d.j hlt
        have hrec : T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))
            = T.split.M (T.split.proj (T.embed
                (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)))
              + T.split.proj (T.embed
                (fun a => (Foundations.WordSubstitution.parikh
                  ((T.σ (T.u d.j)).take d.r) a : ℤ))) := by
          have hEk : T.embed (Foundations.Substitutions.Dynamics.prefixVector T.u k)
              = T.split.M (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u d.j))
                + T.embed (fun a => (Foundations.WordSubstitution.parikh
                    ((T.σ (T.u d.j)).take d.r) a : ℤ)) := by
            rw [← T.embed_mulVec_incidence
              (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)]
            funext a
            have hpea := congrArg (fun z : ℤ => (z : ℝ))
              (congrFun d.prefixVector_eq a)
            simpa [CentralTileSetup.embed, Pi.add_apply, Int.cast_add] using hpea
          rw [hEk, map_add, T.split.proj_comm]
        have hmemj : T.split.proj (T.embed
            (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)) ∈ T.split.Hc :=
          T.split.proj_mem _
        have hshle : ‖T.split.proj (T.embed
              (fun a => (Foundations.WordSubstitution.parikh
                ((T.σ (T.u d.j)).take d.r) a : ℤ)))‖ ≤ B :=
          hshort_le (T.u d.j) d.r d.r_lt
        have hstep : ‖T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖
            ≤ T.split.c * ‖T.split.proj (T.embed
              (Foundations.Substitutions.Dynamics.prefixVector T.u d.j))‖ + B := by
          calc ‖T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u k))‖
              = ‖T.split.M (T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)))
                + T.split.proj (T.embed
                  (fun a => (Foundations.WordSubstitution.parikh
                    ((T.σ (T.u d.j)).take d.r) a : ℤ)))‖ := by rw [hrec]
            _ ≤ ‖T.split.M (T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)))‖
                + ‖T.split.proj (T.embed
                  (fun a => (Foundations.WordSubstitution.parikh
                    ((T.σ (T.u d.j)).take d.r) a : ℤ)))‖ := norm_add_le _ _
            _ ≤ T.split.c * ‖T.split.proj (T.embed
                  (Foundations.Substitutions.Dynamics.prefixVector T.u d.j))‖ + B :=
                add_le_add (T.split.contract _ hmemj) hshle
        have hcR : T.split.c * R + B = R := by
          rw [hRdef]; field_simp; ring
        nlinarith [hstep, hih, hcR, mul_le_mul_of_nonneg_left hih T.split.c_nonneg,
          T.split.c_nonneg]
  -- conclude
  have hsub : (T.split.proj '' {x | ∃ k, x = T.embed
      (Foundations.Substitutions.Dynamics.prefixVector T.u k)})
      ⊆ Metric.closedBall (0 : A → ℝ) R := by
    rintro _ ⟨x, ⟨k, rfl⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using key k
  exact Metric.isBounded_closedBall.subset hsub

theorem CentralTileSetup.tile_isCompact
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) :
    IsCompact T.tile := by
  unfold CentralTileSetup.tile siegelCentralTile CentralTileSetup.proj
  have hset : {x | ∃ k, x = T.split.proj (T.embed
      (siegelPrefixVector T.u k))} =
      T.split.proj '' {x | ∃ k, x = T.embed
        (siegelPrefixVector T.u k)} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
  rw [hset]
  apply Foundations.RauzyProjection.ContractingSplitting.isCompact_closure_projImage
  exact T.isBounded_proj_prefixImages

theorem CentralTileSetup.subtile_isCompact
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A)
    (a : A) : IsCompact (T.subtile a) := by
  unfold CentralTileSetup.subtile siegelCentralSubtile
  let s : Set (A → ℝ) := {x | ∃ k, T.u k = a ∧
    x = T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u k)}
  have hs : s ⊆ T.split.proj '' {x | ∃ k, x = T.embed
      (Foundations.Substitutions.Dynamics.prefixVector T.u k)} := by
    intro x hx
    rcases hx with ⟨k, _, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  have hb : Bornology.IsBounded s :=
    T.isBounded_proj_prefixImages.subset hs
  exact hb.isCompact_closure

/-- A prefix–suffix edge into the letter `a` (Canterini–Siegel): `(p, j, s)`
with `σ j = p ++ a :: s` — an edge `a → j` labelled `(p, a, s)`. -/
def CentralTileSetup.EdgeInto {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) : Type _ :=
  {q : List A × A × List A // T.σ q.2.1 = q.1 ++ a :: q.2.2}

/-- The GIFS piece attached to an edge `e = (p, j, s)` into `a`:
`h · T(j) + π l(p)` (Siegel–Thuswaldner (2.7)). -/
noncomputable def CentralTileSetup.gifsPiece {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) {a : A} (e : T.EdgeInto a) : Set (A → ℝ) :=
  (fun y => y + T.split.proj (T.embed
      (fun x => (Foundations.WordSubstitution.parikh e.1.1 x : ℤ))))
    '' (T.split.M '' T.subtile e.1.2.1)

/-- The edge set `EdgeInto a` is finite: an edge is pinned by its target letter
and the length of its prefix (`≤ |σ j|`). -/
instance CentralTileSetup.finiteEdgeInto
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) (a : A) :
    Finite (T.EdgeInto a) := by
  classical
  apply Finite.of_injective
    (β := Σ j : A, Fin ((T.σ j).length + 1))
    (fun e => ⟨e.1.2.1, ⟨e.1.1.length, by
      have h := e.2
      have hl : (T.σ e.1.2.1).length
          = e.1.1.length + (e.1.2.2.length + 1) := by
        rw [h]; simp [List.length_append]
      omega⟩⟩)
  rintro ⟨⟨p₁, j₁, s₁⟩, h₁⟩ ⟨⟨p₂, j₂, s₂⟩, h₂⟩ hEq
  have hj : j₁ = j₂ := congrArg Sigma.fst hEq
  subst hj
  have hlen : p₁.length = p₂.length := by
    have := (Sigma.mk.inj_iff.1 hEq).2
    simpa using congrArg Fin.val (eq_of_heq this)
  have hp : p₁ = p₂ := by
    have e1 : (T.σ j₁).take p₁.length = p₁ := by rw [h₁]; simp
    have e2 : (T.σ j₁).take p₂.length = p₂ := by rw [h₂]; simp
    rw [← e1, ← e2, hlen]
  subst hp
  have hs : s₁ = s₂ := by
    have hh : p₁ ++ (a :: s₁) = p₁ ++ (a :: s₂) := h₁.symm.trans h₂
    simpa using List.append_cancel_left hh
  subst hs
  rfl

theorem CentralTileSetup.edgeInto_nonempty
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) : Nonempty (T.EdgeInto a) := by
  obtain ⟨n, hn, hprim⟩ := T.hprim
  have hn' : 0 < n := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn')
  have h := hprim a a
  rw [Foundations.WordSubstitution.substituteIterate_succ] at h
  change a ∈ List.flatMap T.σ
    (Foundations.WordSubstitution.substituteIterate T.σ k a) at h
  obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp h
  obtain ⟨p, s, hs⟩ := List.mem_iff_append.mp hac
  exact ⟨⟨(p, c, s), hs⟩⟩

noncomputable def CentralTileSetup.toGIFSMap
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) (e : T.EdgeInto a) : ↥T.split.Hc → ↥T.split.Hc :=
  fun y => ⟨T.split.M y.1 + T.split.proj (T.embed
          (fun x => (Foundations.WordSubstitution.parikh e.1.1 x : ℤ))),
    T.split.Hc.add_mem (T.split.Hc_invariant _ y.2) (T.split.proj_mem _)⟩

theorem CentralTileSetup.toGIFS_phi_lipschitz
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) (e : T.EdgeInto a) :
    LipschitzWith ⟨T.split.c, T.split.c_nonneg⟩ (T.toGIFSMap a e) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  change dist (T.split.M x.1 + _) (T.split.M y.1 + _) ≤
    T.split.c * dist x y
  simpa [Subtype.dist_eq, dist_eq_norm, map_sub, add_sub_add_right_eq_sub] using
    T.split.contract (x.1 - y.1) (T.split.Hc.sub_mem x.2 y.2)

noncomputable def CentralTileSetup.toGIFS
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) :
    Foundations.GraphIFS.GIFS A (↥T.split.Hc) where
  Edge := T.EdgeInto
  fintypeEdge := fun a => by
    letI := T.finiteEdgeInto a
    exact Fintype.ofFinite (T.EdgeInto a)
  nonemptyEdge := by
    intro a
    -- Intended signature: primitivity gives an edge in `EdgeInto T a`.
    exact CentralTileSetup.edgeInto_nonempty T a
  tgt := fun a e => e.1.2.1
  φ := fun a e y =>
    ⟨T.split.M y.1 + T.split.proj (T.embed
      (fun x => (Foundations.WordSubstitution.parikh e.1.1 x : ℤ))), by
      exact T.split.Hc.add_mem
        (T.split.Hc_invariant _ y.2) (T.split.proj_mem _)⟩
  c := T.split.c
  c_nonneg := T.split.c_nonneg
  c_lt_one := T.split.c_lt_one
  φ_lipschitz := by
    intro a e
    -- Intended signature: the affine restriction of `M` has Lipschitz
    -- constant `T.split.c`; this is the subtype form of `T.split.contract`.
    exact CentralTileSetup.toGIFS_phi_lipschitz T a e

/-- **Theorem 2.6 — GIFS equation (2.7).**  Each subtile solves
`T(a) = ⋃_{a→j, σ j = p·a·s} h·T(j) + π l(p)`. -/
theorem theorem26_gifs_proof {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : ∀ a : A,
    T.subtile a = ⋃ e : T.EdgeInto a, T.gifsPiece e := by
  classical
  intro a
  set S : A → Set (A → ℝ) := fun b =>
    {x | ∃ k, T.u k = b ∧
      x = T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u k)} with hSdef
  have hsubtile : ∀ b, T.subtile b = closure (S b) := fun b => rfl
  -- projected one-step identity for any DesubStep
  have hstep : ∀ (kk : ℕ) (dd : Foundations.Substitutions.Dynamics.DesubStep T.σ T.u kk),
      T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u kk)
        = T.split.M (T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u dd.j))
          + T.split.proj (T.embed
              (fun x => (Foundations.WordSubstitution.parikh
                ((T.σ (T.u dd.j)).take dd.r) x : ℤ))) := by
    intro kk dd
    have hpe := dd.prefixVector_eq
    have hEk : T.embed (Foundations.Substitutions.Dynamics.prefixVector T.u kk)
        = T.split.M (T.embed
            (Foundations.Substitutions.Dynamics.prefixVector T.u dd.j))
          + T.embed (fun x => (Foundations.WordSubstitution.parikh
              ((T.σ (T.u dd.j)).take dd.r) x : ℤ)) := by
      rw [← T.embed_mulVec_incidence
        (Foundations.Substitutions.Dynamics.prefixVector T.u dd.j)]
      funext x
      have hx := congrArg (fun z : ℤ => (z : ℝ)) (congrFun hpe x)
      simpa [CentralTileSetup.embed, Pi.add_apply, Int.cast_add] using hx
    show T.split.proj (T.embed _) = _
    rw [hEk, map_add, T.split.proj_comm]
    rfl
  -- continuity of the affine GIFS map (finite dimension)
  have hMcont : Continuous (T.split.M : (A → ℝ) → (A → ℝ)) :=
    T.split.M.continuous_of_finiteDimensional
  refine Set.Subset.antisymm ?_ ?_
  · -- T.subtile a ⊆ ⋃ e, gifsPiece e
    have hRHS_closed : IsClosed (⋃ e : T.EdgeInto a, T.gifsPiece e) := by
      refine isClosed_iUnion_of_finite (fun e => ?_)
      have h1 : IsCompact (T.split.M '' T.subtile e.1.2.1) :=
        (T.subtile_isCompact e.1.2.1).image hMcont
      exact (h1.image (by fun_prop)).isClosed
    rw [hsubtile a]
    refine closure_minimal ?_ hRHS_closed
    rintro x ⟨k, hk, rfl⟩
    obtain ⟨d⟩ := Foundations.Substitutions.Dynamics.exists_desubStep T.hfix T.hne k
    have hlet := d.letter_eq
    have hσj : T.σ (T.u d.j)
        = (T.σ (T.u d.j)).take d.r ++ T.u k :: (T.σ (T.u d.j)).drop (d.r + 1) := by
      conv_lhs => rw [← List.take_append_drop d.r (T.σ (T.u d.j))]
      rw [hlet]
      congr 1
      exact List.drop_eq_getElem_cons d.r_lt
    have hedge : T.σ (T.u d.j)
        = (T.σ (T.u d.j)).take d.r ++ a :: (T.σ (T.u d.j)).drop (d.r + 1) := by
      rw [hk] at hσj; exact hσj
    refine Set.mem_iUnion.2
      ⟨⟨((T.σ (T.u d.j)).take d.r, T.u d.j, (T.σ (T.u d.j)).drop (d.r + 1)), hedge⟩, ?_⟩
    refine ⟨T.split.M (T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u d.j)),
      ⟨T.proj (Foundations.Substitutions.Dynamics.prefixVector T.u d.j),
        subset_closure ⟨d.j, rfl, rfl⟩, rfl⟩, ?_⟩
    simpa [CentralTileSetup.gifsPiece] using (hstep k d).symm
  · -- ⋃ e, gifsPiece e ⊆ T.subtile a
    refine Set.iUnion_subset (fun e => ?_)
    obtain ⟨⟨p, j, s⟩, hpjs⟩ := e
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [hsubtile j] at hz
    rw [hsubtile a]
    have hmap : Continuous
        (fun w : A → ℝ => T.split.M w + T.split.proj (T.embed
          (fun x => (Foundations.WordSubstitution.parikh p x : ℤ)))) := by fun_prop
    have hmem : Set.MapsTo
        (fun w : A → ℝ => T.split.M w + T.split.proj (T.embed
          (fun x => (Foundations.WordSubstitution.parikh p x : ℤ)))) (S j) (S a) := by
      rintro w ⟨k, hk, rfl⟩
      have hσuk : T.σ (T.u k) = p ++ a :: s := by rw [hk]; exact hpjs
      have hpltσ : p.length < (T.σ (T.u k)).length := by rw [hσuk]; simp
      set L : ℕ := Foundations.Substitutions.Dynamics.blockLen T.σ T.u k with hLdef
      have hblk : Foundations.Substitutions.Dynamics.blockLen T.σ T.u (k + 1)
          = L + (T.σ (T.u k)).length :=
        Foundations.Substitutions.Dynamics.blockLen_succ T.σ T.u k
      -- k' := L + |p|
      obtain ⟨d'⟩ := Foundations.Substitutions.Dynamics.exists_desubStep T.hfix T.hne
        (L + p.length)
      have hj' : d'.j = k := by
        refine Foundations.Substitutions.Dynamics.DesubStep.j_eq T.hne d' ?_ ?_
        · have hle := Foundations.Substitutions.Dynamics.le_blockLen (w := T.u) T.hne k
          omega
        · rw [hblk]; omega
      have hr' : d'.r = p.length := by
        have ho := d'.offset
        rw [hj'] at ho
        omega
      have hletter : T.u (L + p.length) = a := by
        have hle := d'.letter_eq
        simp only [hj', hr'] at hle
        simp only [hσuk] at hle
        simpa using hle
      refine ⟨L + p.length, hletter, ?_⟩
      have hval := hstep (L + p.length) d'
      rw [hj', hr'] at hval
      have htake : (T.σ (T.u k)).take p.length = p := by rw [hσuk]; simp
      rw [htake] at hval
      simpa using hval.symm
    have := (hmem.closure hmap) hz
    simpa using this

/-- The subtile pulled back into its natural ambient space `↥Hc` (the
`β`-contracting subspace).  Regular-closedness of `T.subtile a` is only
meaningful relative to `Hc`: the subtile lies inside the proper subspace
`T.split.Hc`, so its interior *in `A → ℝ`* is empty. -/
def CentralTileSetup.subtileInHc {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) : Set ↥T.split.Hc :=
  (Subtype.val : ↥T.split.Hc → (A → ℝ)) ⁻¹' T.subtile a

/-- Every subtile sits inside the contracting subspace `Hc`: its generators are
projections, and `Hc` is closed. -/
theorem CentralTileSetup.subtile_subset_Hc {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) :
    T.subtile a ⊆ (T.split.Hc : Set (A → ℝ)) := by
  apply closure_minimal _ T.split.Hc.complete_of_finiteDimensional.isClosed
  rintro x ⟨k, -, rfl⟩
  exact T.split.proj_mem _

theorem CentralTileSetup.toGIFS_attractor_core
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) :
    (T.toGIFS.attractor a : Set ↥T.split.Hc) = T.subtileInHc a := by
  classical
  let hclosed : IsClosed (T.split.Hc : Set (A → ℝ)) :=
    T.split.Hc.complete_of_finiteDimensional.isClosed
  let K : A → TopologicalSpace.NonemptyCompacts (↥T.split.Hc) := fun b =>
    ⟨⟨T.subtileInHc b, hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (T.subtile_isCompact b)⟩,
      ⟨⟨0, T.split.Hc.zero_mem⟩, T.hzero b⟩⟩
  have hcarrier : ∀ b, ((K b : TopologicalSpace.NonemptyCompacts (↥T.split.Hc)) :
      Set ↥T.split.Hc) = T.subtileInHc b := fun _ => rfl
  have hK : T.toGIFS.map K = K := by
    funext b
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [T.toGIFS.coe_map, hcarrier]
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨e, y, hy, rfl⟩
      have hyv : (y : A → ℝ) ∈ T.subtile (e.1.2.1) := by
        have := hy
        rwa [hcarrier, CentralTileSetup.subtileInHc, Set.mem_preimage] at this
      show ((T.toGIFS.φ b e) y : A → ℝ) ∈ T.subtile b
      rw [theorem26_gifs_proof T b]
      refine Set.mem_iUnion.2 ⟨e, T.split.M (y : A → ℝ), ⟨(y : A → ℝ), hyv, rfl⟩, rfl⟩
    · intro hx
      have hxv : (x : A → ℝ) ∈ T.subtile b := by
        rwa [CentralTileSetup.subtileInHc, Set.mem_preimage] at hx
      rw [theorem26_gifs_proof T b, Set.mem_iUnion] at hxv
      obtain ⟨e, w, ⟨z, hz, rfl⟩, hwx⟩ := hxv
      have hzHc : z ∈ T.split.Hc := T.subtile_subset_Hc _ hz
      refine ⟨e, ⟨z, hzHc⟩, ?_, Subtype.ext hwx⟩
      show (z : A → ℝ) ∈ T.subtile (T.toGIFS.tgt b e)
      exact hz
  have h := T.toGIFS.attractor_unique hK
  have ha := congrArg (fun F : A → TopologicalSpace.NonemptyCompacts (↥T.split.Hc) =>
    (F a : Set ↥T.split.Hc)) h.symm
  exact ha.trans (hcarrier a)

theorem CentralTileSetup.toGIFS_attractor
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) :
    (T.toGIFS.attractor a : Set ↥T.split.Hc) = T.subtileInHc a := by
  -- The GIFS equation is theorem 2.6, and `attractor_unique` identifies its
  -- compact fixed point.  The remaining subtype/carrier transport is local.
  exact CentralTileSetup.toGIFS_attractor_core T a

theorem CentralTileSetup.isClosed_subtileInHc {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (a : A) : IsClosed (T.subtileInHc a) :=
  (T.subtile_isCompact a).isClosed.preimage continuous_subtype_val

theorem relativeRegularClosed_of_gifs
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [Nonempty V]
    (G : Foundations.GraphIFS.GIFS ι V)
    (hopen : ∀ i (e : G.Edge i), IsOpenMap (G.φ i e))
    (hconn : ∀ i j : ι, Relation.ReflTransGen
      (fun a b => ∃ e : G.Edge a, G.tgt a e = b) i j)
    (K : ι → TopologicalSpace.NonemptyCompacts V)
    (hK : G.map K = K) (i₀ : ι)
    (hint : (interior (K i₀ : Set V)).Nonempty) :
    ∀ i, (K i : Set V) = closure (interior (K i : Set V)) := by
  exact G.regularClosed_of_interior_nonempty hopen hconn hK i₀ hint

noncomputable def CentralTileSetup.srs
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) :
    Set (↥T.split.Hc × A) :=
  {q | ∃ x : A → ℤ,
    q = (⟨T.proj x, T.split.proj_mem (T.embed x)⟩, q.2) ∧
      0 ≤ ∑ a, (x a : ℝ) * T.pairing a ∧
      ∑ a, (x a : ℝ) * T.pairing a < T.pairing q.2}

noncomputable def CentralTileSetup.dualSubstitution
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A)
    (X : Set (↥T.split.Hc × A)) : Set (↥T.split.Hc × A) :=
  {q | ∃ x ∈ X, ∃ p s : List A,
    T.σ q.2 = p ++ [x.2] ++ s ∧
    q.1 = (⟨T.split.M x.1 + T.proj (fun a =>
      (Foundations.WordSubstitution.parikh p a : ℤ)),
      T.split.Hc.add_mem (T.split.Hc_invariant _ x.1.2)
        (T.split.proj_mem (T.embed (fun a =>
          (Foundations.WordSubstitution.parikh p a : ℤ))))⟩ : ↥T.split.Hc)}

def CentralTileSetup.dualIterate
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A)
    (X : Set (↥T.split.Hc × A)) (m : ℕ) : Set (↥T.split.Hc × A) :=
  (T.dualSubstitution)^[m] X


-- ── appended from Sources/SiegelRauzyFractals.lean (capstone-scaffolding split) ──

structure SiegelSubstitutionData (A : Type*) [Fintype A] [DecidableEq A] where
  substitution : Foundations.WordSubstitution.Substitution A
  nonempty_image : ∀ a, substitution a ≠ []
  growing_letter : ∃ a, Tendsto (fun k =>
    (Foundations.WordSubstitution.substituteIterate substitution k a).length)
    atTop atTop
  incidence : Matrix A A ℕ

structure SiegelPisotSubstitution (A : Type*) [Fintype A] [DecidableEq A]
    extends SiegelSubstitutionData A where
  primitive : Matrix.IsPrimitive (incidence.map (fun n => (n : ℝ)))
  dominantEigenvalue : ℝ
  dominant_gt_one : 1 < dominantEigenvalue
  dominant_is_eigenvalue :
    ∃ v : A → ℝ, v ≠ 0 ∧
      (incidence.map (fun n => (n : ℝ))) *ᵥ v = dominantEigenvalue • v
  conjugates : Set ℂ
  conjugates_contract : ∀ γ ∈ conjugates, ‖γ‖ < 1
  algebraicNorm : ℚ
  unit : algebraicNorm = 1 ∨ algebraicNorm = -1
  irreducible : (minpoly ℚ dominantEigenvalue).natDegree = Fintype.card A

-- `isPisotNumber`, `isUnitPisotNumber`, `isUnitPisotSubstitution`,
-- `isIrreducibleSubstitution` are shared vocabulary, defined in
-- `Foundations.Pisot` and opened at the top of this file.

def siegelDiscreteLine {A : Type*} [DecidableEq A]
    (u : ℕ → A) (k : ℕ) : A → ℤ :=
  siegelPrefixVector u k

structure SiegelContractingDecomposition (A ambient : Type*)
    [AddCommGroup ambient] [Module ℝ ambient] where
  contracting : Submodule ℝ ambient
  expanding : Submodule ℝ ambient
  supplementary : Submodule ℝ ambient
  projection : ambient →ₗ[ℝ] contracting
  incidence : ambient →ₗ[ℝ] ambient
  contractingAction : contracting →ₗ[ℝ] contracting
  decomposition : ∀ x : ambient,
    ∃ hc : contracting, ∃ he : expanding, ∃ hs : supplementary,
      x = (hc : ambient) + he + hs
  commutes_with_incidence : ∀ x,
    projection (incidence x) = contractingAction (projection x)
  rational_projection_criterion : ∀ x y : ambient,
    projection x = projection y → x = y

def centralTileSubtileUnion {A E : Type*}
    (central : Set E) (subtiles : A → Set E) : Prop :=
  central = ⋃ a, subtiles a

structure GIFSBlock where
  nodes : Type*
  edges : Type*
  finite_nodes : Fintype nodes
  finite_edges : Fintype edges
  source : edges → nodes
  targetNode : edges → nodes
  map : edges → (nodes → ℝ) → (nodes → ℝ)
  contract : ∀ e : edges, ∃ c : ℝ, 0 ≤ c ∧ c < 1

def gifSetEquation {V E : Type*}
    (maps : V → V → (E → E)) (sets : V → Set E) : Prop :=
  ∀ v, sets v = ⋃ w, maps v w '' sets w

def gifAttractorCandidate {V E : Type*}
    [TopologicalSpace E]
    (maps : V → V → (E → E)) (sets : V → Set E) : Prop :=
  (∀ v, IsCompact (sets v)) ∧ gifSetEquation maps sets

structure GIFSAttractorBlock (G : GIFSBlock) where
  attractor : GIFSBlock.nodes G → Set (GIFSBlock.nodes G → ℝ)
  compact : ∀ i, IsCompact (attractor i)
  nonempty : ∀ i, (attractor i).Nonempty
  fixed_point : ∀ i, attractor i =
    ⋃ e, GIFSBlock.map G e '' attractor (GIFSBlock.targetNode G e)

structure PrefixSuffixEdge (A : Type*) where
  source : A
  targetLetter : A
  pre : List A
  suffix : List A

structure PrefixSuffixGraph (A : Type*) [Fintype A] where
  substitution : Foundations.WordSubstitution.Substitution A
  edges : Set (PrefixSuffixEdge A)
  source_target : PrefixSuffixEdge A → A × A
  source_target_eq : ∀ e, source_target e = (e.source, e.targetLetter)

def prefixSuffixEdgeValid {A : Type*}
    (σ : Foundations.WordSubstitution.Substitution A)
    (e : PrefixSuffixEdge A) : Prop :=
  ∃ j, σ j = e.pre ++ [e.source] ++ e.suffix

def prefixSuffixEdgeSet {A : Type*} [Fintype A]
    (σ : Foundations.WordSubstitution.Substitution A) :
    Set (PrefixSuffixEdge A) :=
  {e | prefixSuffixEdgeValid σ e}

def subtileInteriorsDisjoint {A E : Type*} [TopologicalSpace E]
    (subtiles : A → Set E) : Prop :=
  Pairwise (Disjoint on fun a => interior (subtiles a))

def theorem26Statement {A E : Type*} [TopologicalSpace E]
    (tile : Set E) (subtiles : A → Set E) : Prop :=
  IsCompact tile ∧ ∀ a, IsCompact (subtiles a) ∧
    subtiles a = closure (interior (subtiles a))

def measureDisjoint {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (s t : Set E) : Prop := μ (s ∩ t) = 0

def centralTileGIFSClosureProperty {A E : Type*}
    (T : Set E) (subtiles : A → Set E) : Prop :=
  T = ⋃ a, subtiles a

structure CentralTileTheoremBlock (A E : Type*) [Fintype A] [DecidableEq A]
    [TopologicalSpace E] where
  data : SiegelPisotSubstitution A
  tile : Set E
  subtile : A → Set E
  compact : IsCompact tile
  compact_subtile : ∀ a, IsCompact (subtile a)
  closure_interior : ∀ a, IsClosed (subtile a)
  prefix_suffix_equation : ∀ a, subtile a ⊆ tile

end RauzyCentralTile
end Foundations

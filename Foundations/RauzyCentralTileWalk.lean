import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.RauzyCentralTile

/-!
# `CentralTileWalk` and Corollary 2.8 (h-ary / prefix–suffix representation)

Parted out of `Sources/SiegelRauzyFractals.lean`.  An infinite prefix–suffix
walk in the central-tile GIFS, its term / partial-sum series, and the
convergent representation of subtile points (Siegel–Thuswaldner Cor. 2.8,
`⇐` direction + convergence).  The `⇒` direction
(`exists_centralTileWalk_of_mem_subtileInHc`) uses the corresponding
address-limit core and stays in the capstone file.
-/

namespace Foundations
namespace RauzyCentralTile

open Filter Topology Function
open scoped BigOperators Matrix
open Foundations.GraphIFS

def hAryRepresentation {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (digits : ℕ → E) (x : E) : Prop :=
  ∃ N, x = Finset.sum (Finset.range N) (fun k => h^[k] (digits k))

def hAryRepresentedPointSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (digits : ℕ → E) : Set E :=
  {x | hAryRepresentation h digits x}

def prefixSuffixRepresentationStatement {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (h : E →ₗ[ℝ] E) (digits : ℕ → E) (x : E) : Prop :=
  hAryRepresentation h digits x

structure CentralTileWalk {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (i : A) where
  state : ℕ → A
  edge : ∀ n, T.EdgeInto (state n)
  start : state 0 = i
  next : ∀ n, (edge n).1.2.1 = state (n + 1)

noncomputable def CentralTileWalk.term
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : CentralTileSetup A} {i : A} (w : CentralTileWalk T i) (n : ℕ) : A → ℝ :=
  T.split.M^[n] (T.split.proj (T.embed
    (fun a => (Foundations.WordSubstitution.parikh (w.edge n).1.1 a : ℤ))))

noncomputable def CentralTileWalk.partialSum
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : CentralTileSetup A} {i : A} (w : CentralTileWalk T i) (N : ℕ) : A → ℝ :=
  Finset.sum (Finset.range N) (fun n => w.term n)

noncomputable def CentralTileWalk.tail
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : CentralTileSetup A} {i : A} (w : CentralTileWalk T i) :
    CentralTileWalk T (w.state 1) where
  state n := w.state (n + 1)
  edge n := by
    change T.EdgeInto (w.state (n + 1))
    exact w.edge (n + 1)
  start := by simp
  next n := w.next (n + 1)

theorem prefixSuffixPartialSum_mem_subtile
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A)
    (i : A) (w : CentralTileWalk T i) :
    ∀ N, w.partialSum N ∈ T.subtile i := by
  intro N
  induction N using Nat.strong_induction_on generalizing i w with
  | h N ih =>
    cases N with
    | zero =>
      change (0 : A → ℝ) ∈ T.subtile i
      convert T.hzero i using 1 <;> rfl
    | succ N =>
      have htail : w.tail.partialSum N ∈ T.subtile (w.state 1) :=
        ih N (by omega) (w.state 1) w.tail
      have htailterm : ∀ m, T.split.M (w.tail.term m) = w.term (m + 1) := by
        intro m
        simp [CentralTileWalk.term, CentralTileWalk.tail,
          Function.iterate_succ_apply']
      have hshift : ∀ m, Finset.sum (Finset.range m) (fun n => w.term (n + 1)) =
          T.split.M (w.tail.partialSum m) := by
        intro m
        induction m with
        | zero => simp [CentralTileWalk.partialSum]
        | succ m hm =>
            change (Finset.sum (Finset.range (m + 1)) (fun n => w.term (n + 1))) =
              T.split.M (Finset.sum (Finset.range (m + 1)) (fun n => w.tail.term n))
            rw [Finset.sum_range_succ, Finset.sum_range_succ, hm]
            rw [map_add]
            rw [← hm, map_sum]
            rw [htailterm m]
            congr 1
            exact Finset.sum_congr rfl (fun n hn => (htailterm n).symm)
      have hpiece : w.partialSum (N + 1) ∈ T.gifsPiece (w.edge 0) := by
        refine ⟨T.split.M (w.tail.partialSum N), ?_, ?_⟩
        · exact ⟨w.tail.partialSum N, by simpa [w.next 0] using htail, rfl⟩
        · change T.split.M (w.tail.partialSum N) +
              T.split.proj (T.embed (fun x =>
                (Foundations.WordSubstitution.parikh (w.edge 0).1.1 x : ℤ))) =
            w.partialSum (N + 1)
          simp only [CentralTileWalk.partialSum]
          rw [Finset.sum_range_succ']
          have hs := hshift N
          simp only [CentralTileWalk.partialSum] at hs
          rw [← hs]
          simp [CentralTileWalk.term, CentralTileWalk.tail,
            Function.iterate_succ_apply', add_comm]
      have hi : w.partialSum (N + 1) ∈ T.subtile (w.state 0) := by
        rw [theorem26_gifs_proof T (w.state 0)]
        exact Set.mem_iUnion.2 ⟨w.edge 0, hpiece⟩
      simpa [w.start] using hi

theorem CentralTileSetup.subtile_mem_of_prefixSuffixSeries
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) (i : A)
    (w : CentralTileWalk T i) (x : A → ℝ)
    (hpartial : ∀ N, w.partialSum N ∈ T.subtile i)
    (hlim : Tendsto w.partialSum atTop (𝓝 x)) :
    x ∈ T.subtile i := by
  apply (T.subtile_isCompact i).isClosed.mem_of_tendsto hlim
  exact Filter.Eventually.of_forall hpartial

theorem prefixSuffixSeries_converges
    {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) (i : A)
    (w : CentralTileWalk T i) (x : A → ℝ)
    (hx : x = ∑' n, w.term n) : Tendsto w.partialSum atTop (𝓝 x) := by
  classical
  letI : Nonempty A := ⟨i⟩
  let Bset : Finset ℝ := Finset.univ.biUnion (fun b : A =>
    (Finset.range ((T.σ b).length + 1)).image (fun r => ‖T.split.proj (T.embed
      (fun a => (Foundations.WordSubstitution.parikh ((T.σ b).take r) a : ℤ)))‖))
  have hBne : Bset.Nonempty := by
    refine ⟨_, Finset.mem_biUnion.2 ⟨Classical.arbitrary A, Finset.mem_univ _,
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩⟩
  let B : ℝ := Bset.max' hBne
  have hB : ∀ (b : A) (r : ℕ), r < (T.σ b).length →
      ‖T.split.proj (T.embed (fun a =>
        (Foundations.WordSubstitution.parikh ((T.σ b).take r) a : ℤ)))‖ ≤ B := by
    intro b r hr
    exact Bset.le_max' _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_lt hr), rfl⟩⟩)
  have hterm : ∀ n, ‖w.term n‖ ≤ T.split.c ^ n * B := by
    intro n
    let e := w.edge n
    have he : T.σ e.1.2.1 = e.1.1 ++ (w.state n) :: e.1.2.2 := e.2
    have hp : e.1.1.length < (T.σ e.1.2.1).length := by
      rw [he]; simp
    have hm : T.split.proj (T.embed (fun a =>
        (Foundations.WordSubstitution.parikh e.1.1 a : ℤ))) ∈ T.split.Hc :=
      T.split.proj_mem _
    have htake : (T.σ e.1.2.1).take e.1.1.length = e.1.1 := by
      rw [he]; simp
    have hd : ‖T.split.proj (T.embed (fun a =>
        (Foundations.WordSubstitution.parikh e.1.1 a : ℤ)))‖ ≤ B := by
      rw [← htake]
      exact hB e.1.2.1 e.1.1.length hp
    rw [CentralTileWalk.term]
    exact (T.split.norm_iterate_le hm n).trans
      (mul_le_mul_of_nonneg_left hd (pow_nonneg T.split.c_nonneg n))
  have hgeom : Summable (fun n : ℕ => T.split.c ^ n * B) := by
    exact (summable_geometric_of_norm_lt_one (K := ℝ) (x := T.split.c)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg T.split.c_nonneg] using T.split.c_lt_one)).mul_right B
  have hs : Summable w.term := hgeom.of_norm_bounded hterm
  rw [hx]
  convert hs.hasSum.tendsto_sum_nat using 1 <;> rfl

end RauzyCentralTile
end Foundations

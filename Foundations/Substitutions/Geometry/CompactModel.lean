import Foundations.Substitutions.Geometry.ModelTiling
import Foundations.CentralTileGeometricBridge

/-! # The compact model of a self-replicating tiling

For an arbitrary `SelfReplicatingTiling S` (no substitution presentation, alphabet size, unit
or Pisot hypothesis), the ambient group is `T × ℝ` and the return lattice is the image of the
diagonal embedding `S.g = (γ, v)`.  A point `x = (z, s)` of the ambient group determines the
labelled tile set

`{(-v q + s, b) | z - γ q ∈ tile b}`,

the tile `(a, b)` occupying `[a, a + w b)`.  Adding a lattice vector only reindexes `q`, so the
tile set descends to the compact model `(T × ℝ) / g(Q)`; adding `(0, t)` translates every tile by
`t`.  A point is regular when every lattice translate of its `T`-coordinate is off every tile
frontier; regularity descends and is flow invariant.  At a regular point of a degree-one tiling
the tile intervals partition the real line (`compactTiling`).

The construction is the general cut-and-project producer of physical tilings.  It reads the
ordering of the substitution from the window geometry itself (the tiles are built from the
actual prefix digits), so no count or component state has to recover it. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The labelled tile set of an ambient point. -/
def ambientTileSet (x : T × ℝ) : Set (ℝ × B) :=
  {r | ∃ q : Q, x.1 - S.γ q ∈ S.tile r.2 ∧ r.1 = -S.v q + x.2}

/-- The interval occupied by a labelled tile. -/
def tileInterval (r : ℝ × B) : Set ℝ := Set.Ico r.1 (r.1 + S.w r.2)

/-- Adding a return-lattice vector only reindexes the tiles. -/
theorem ambientTileSet_add_lattice (x : T × ℝ) (q₀ : Q) :
    S.ambientTileSet (x + S.g q₀) = S.ambientTileSet x := by
  ext r
  constructor
  · rintro ⟨q, hq, hr⟩
    refine ⟨q - q₀, ?_, ?_⟩
    · have : x.1 - S.γ (q - q₀) = (x + S.g q₀).1 - S.γ q := by
        simp only [g, Prod.fst_add, AddMonoidHom.prod_apply, map_sub]; abel
      rw [this]; exact hq
    · rw [hr]; simp [g, map_sub]; try ring
  · rintro ⟨q, hq, hr⟩
    refine ⟨q + q₀, ?_, ?_⟩
    · have : (x + S.g q₀).1 - S.γ (q + q₀) = x.1 - S.γ q := by
        simp only [g, Prod.fst_add, AddMonoidHom.prod_apply, map_add]; abel
      rw [this]; exact hq
    · rw [hr]; simp [g, map_add]; try ring

/-- Translating the ambient height by `t` translates every tile by `t`. -/
theorem ambientTileSet_add_time (x : T × ℝ) (t : ℝ) :
    S.ambientTileSet ((0, t) + x) = (fun r : ℝ × B => (r.1 + t, r.2)) '' S.ambientTileSet x := by
  ext r
  constructor
  · rintro ⟨q, hq, hr⟩
    refine ⟨(r.1 - t, r.2), ⟨q, by simpa using hq, ?_⟩, by simp⟩
    rw [hr]; simp; ring
  · rintro ⟨u, ⟨q, hq, hu⟩, rfl⟩
    refine ⟨q, by simpa using hq, ?_⟩
    simp only [Prod.snd_add]
    rw [hu]; ring

/-- The return lattice in the ambient group. -/
def returnLattice : AddSubgroup (T × ℝ) := S.g.range

/-- **The compact model** `(T × ℝ) / g(Q)`. -/
abbrev CompactModel := (T × ℝ) ⧸ S.returnLattice

/-- The tile set descends to the compact model. -/
def compactTileSet : S.CompactModel → Set (ℝ × B) :=
  Quotient.lift (S.ambientTileSet) (by
    intro x y hxy
    have h : -x + y ∈ S.returnLattice := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨q, hq⟩ := h
    have hy : y = x + S.g q := by rw [hq]; abel
    rw [hy, S.ambientTileSet_add_lattice])

theorem compactTileSet_mk (x : T × ℝ) :
    S.compactTileSet (QuotientAddGroup.mk x) = S.ambientTileSet x := rfl

/-- The translation flow on the compact model: add `(0, t)`. -/
def modelFlow : RealFlow S.CompactModel where
  act t := fun x => (QuotientAddGroup.mk ((0, t) : T × ℝ) : S.CompactModel) + x
  zero_act := by
    intro x
    show (QuotientAddGroup.mk ((0, 0) : T × ℝ) : S.CompactModel) + x = x
    rw [show ((0, 0) : T × ℝ) = 0 from rfl, QuotientAddGroup.mk_zero, zero_add]
  add_act := by
    intro s t x
    rw [← add_assoc, ← QuotientAddGroup.mk_add]
    congr 2
    ext <;> simp

theorem modelFlow_mk (t : ℝ) (x : T × ℝ) :
    S.modelFlow.act t (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((0, t) + x) := rfl

/-- Flow time translates the tile set. -/
theorem compactTileSet_flow (t : ℝ) (x : S.CompactModel) :
    S.compactTileSet (S.modelFlow.act t x) =
      (fun r : ℝ × B => (r.1 + t, r.2)) '' S.compactTileSet x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [modelFlow_mk, compactTileSet_mk, compactTileSet_mk, ambientTileSet_add_time]

/-- Regular ambient points: every lattice translate of the `T`-coordinate is off every frontier. -/
def AmbientRegular (x : T × ℝ) : Prop := ∀ q : Q, x.1 + S.γ q ∈ S.Off

theorem ambientRegular_add_lattice {x : T × ℝ} (hx : S.AmbientRegular x) (q₀ : Q) :
    S.AmbientRegular (x + S.g q₀) := by
  intro q
  have : (x + S.g q₀).1 + S.γ q = x.1 + S.γ (q₀ + q) := by simp [g, map_add]; abel
  rw [this]; exact hx (q₀ + q)

theorem ambientRegular_add_time {x : T × ℝ} (hx : S.AmbientRegular x) (t : ℝ) :
    S.AmbientRegular ((0, t) + x) := by
  intro q
  simpa using hx q

/-- Regularity on the compact model. -/
def Regular : S.CompactModel → Prop :=
  Quotient.lift (S.AmbientRegular) (by
    intro x y hxy
    have h : -x + y ∈ S.returnLattice := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨q, hq⟩ := h
    have hy : y = x + S.g q := by rw [hq]; abel
    apply propext
    constructor
    · intro hx; rw [hy]; exact S.ambientRegular_add_lattice hx q
    · intro hyr
      have hx : x = y + S.g (-q) := by rw [hy, map_neg]; abel
      rw [hx]; exact S.ambientRegular_add_lattice hyr (-q))

theorem regular_flow {x : S.CompactModel} (hx : S.Regular x) (t : ℝ) :
    S.Regular (S.modelFlow.act t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H y => exact S.ambientRegular_add_time hx t

/-- **The compact-model tiling.**  If every off-frontier point has covering degree one, the tiles
of a regular point of the compact model partition the real line. -/
theorem compactTiling (hdeg : ∀ y ∈ S.Off, S.degree y = 1) {x : S.CompactModel}
    (hx : S.Regular x) :
    (∀ h : ℝ, ∃ r ∈ S.compactTileSet x, h ∈ S.tileInterval r) ∧
    (∀ r ∈ S.compactTileSet x, ∀ r' ∈ S.compactTileSet x, r ≠ r' →
      Disjoint (S.tileInterval r) (S.tileInterval r')) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    have hd : ∀ q' : Q, S.degree (y.1 + S.γ q') = 1 := fun q' => hdeg _ (hx q')
    obtain ⟨hcover, hdisj⟩ := S.model_tiling y.1 hd
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨⟨q, b⟩, hq, hh⟩ := hcover (h - y.2)
      refine ⟨(-S.v q + y.2, b), ⟨q, hq, rfl⟩, ?_⟩
      simp only [modelInterval, Set.mem_Ico] at hh
      simp only [tileInterval, Set.mem_Ico]
      constructor <;> linarith [hh.1, hh.2]
    · rintro r ⟨q, hq, hr⟩ r' ⟨q', hq', hr'⟩ hne
      have hpair : (q, r.2) ≠ (q', r'.2) := by
        intro heq
        apply hne
        have h1 : q = q' := (Prod.mk.inj heq).1
        have h2 : r.2 = r'.2 := (Prod.mk.inj heq).2
        exact Prod.ext (by rw [hr, hr', h1]) h2
      have hm := hdisj (q, r.2) hq (q', r'.2) hq' hpair
      rw [Set.disjoint_left] at hm ⊢
      intro h hh hh'
      apply hm (a := h - y.2)
      · simp only [tileInterval, Set.mem_Ico] at hh
        simp only [modelInterval, Set.mem_Ico]
        rw [hr] at hh
        constructor <;> linarith [hh.1, hh.2]
      · simp only [tileInterval, Set.mem_Ico] at hh'
        simp only [modelInterval, Set.mem_Ico]
        rw [hr'] at hh'
        constructor <;> linarith [hh'.1, hh'.2]

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

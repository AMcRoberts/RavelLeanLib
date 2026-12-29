/- Ravel Project
Exact arbitrary-arity, normalization-error-free Wilson survival readings and
common-matrix adelic S-adic finite-survival bridge.

Built directly on `Foundations.Logic.Survival.finite_compatibilist_survival`,
`research.SurvivalReadings`, `research.CausalCylinderLevelRank`, and
`research.CausalCylinderTiledWords`, with:
- ZERO normalization errors (no division by `traceNormalization`, no division by
  vanishing `slack`, no `0⁻¹` at `h = 0` where `zoomWeight (radius 0) = 0`),
- NO arity-2 restriction (every finite-table identity, reflected Gram matrix,
  clipped Wilson order, quiet order, and undivided physical-word uniform limit
  holds at arbitrary arity `d : ℕ`),
- Common-matrix adelic S-adic (`Internal M`, `ShiftSpace E σ`, `AllBad E σ P` at
  horizon `2 ^ P.card`, and `LatticePool E` exit-matrix rank) wired directly into
  the Wilson survival stack for all `2 ≤ n` and `M.det ≠ 0` (unit or non-unit).
-/
import research.SurvivalReadings
import research.CausalCylinderLevelRank
import research.CausalCylinderTiledWords
import research.CausalCylinderContinuum
import research.CausalCylinderSourceTrace
import research.CausalCylinderWordJoint

namespace Foundations.Logic.Survival.ExactWilson
open Foundations.Logic.Survival Foundations.Logic.Survival.WilsonSlots
open MeasureTheory Filter Topology _root_.YangMills
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open Bands Bands.Wordwise UV.Recut UV.Recut.SpectralBalance Waiting
open _root_.NativePisotInterface.Singular.Past.Wilson Repoint
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic PisotSpec.AdelicSadic.SadicGeomContext
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Foundations.Substitutions.Model
open scoped Classical InnerProductSpace NNReal

noncomputable section

/-! ## Section 1. Zero-normalization-error, arbitrary-arity reflected Gram matrix on `Fine.forgetGrid` -/

section ArbitraryArityGram

variable (g : GaugeGroup) (s : ℝ)

/-- Exact reflected Gram matrix entry for ANY track family `T : History.Family g s`
of arbitrary arities `(T i).arity`, computed directly from the unique
`finite_compatibilist_survival` thread `b : Thread (Fine.forgetGrid g s)`
with zero division by `traceNormalization` and no arity-2 restriction. -/
def wordGram (b : Thread (Fine.forgetGrid g s)) (T : History.Family g s)
    (N p i j : ℕ) : ℝ :=
  let u := fun a c => (Fine.reflected g s b (T a) (T c) N p).re
  let w := fun a => Real.sqrt (History.budget (a + 1) / (1 + u a a))
  if i + 1 < N ∧ j + 1 < N then w i * w j * u i j else 0

/-- Diagonal reflected entries at arbitrary arity `(T i).arity` are nonnegative on every grid
where the track fits, so `1 + (Fine.reflected ...).re ≥ 1 > 0` without any normalization cutoff. -/
theorem reflected_diag_nonneg (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    (T : History.Family g s) (N p i : ℕ) (hi : i + 1 < N)
    (fit : CloverNative.Fits g s N p ((T i).sites N p)) :
    0 ≤ (Fine.reflected g s b (T i) (T i) N p).re := by
  rw [Fine.reflected_record g s hs b T N p i i hi hi fit fit, Complex.ofReal_re,
    History.decode]
  apply div_nonneg
  · rw [← raw_inner, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Division-free budget balance at arbitrary arity `(T i).arity` on every grid `(N, p)`.
No positivity of `traceNormalization` and no `d ≤ 2` restriction is assumed. -/
theorem wordBalance_exact (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    (T : History.Family g s) (N p i : ℕ) :
    (i + 1 < N → CloverNative.Fits g s N p ((T i).sites N p) →
      History.slack (History.wilson (History.source T) N p) (i + 1) *
        (1 + (Fine.reflected g s b (T i) (T i) N p).re) = History.budget (i + 1)) ∧
    (¬ i + 1 < N →
      History.slack (History.wilson (History.source T) N p) (i + 1) = History.budget (i + 1)) := by
  let ν := History.wilson (History.source T) N p
  let info := History.records_wilson (History.source T) N p
  constructor
  · intro hi fit
    rw [Fine.reflected_record g s hs b T N p i i hi hi fit fit, Complex.ofReal_re,
      info.read _ hi _ hi]
    exact info.balance hi
  · intro miss
    have blank := Fine.blank_entry g s (History.source T) N p (i + 1) (i + 1)
      (fun both => miss both.1)
    rw [History.slack, blank, sub_zero]

/-- Exact arbitrary-arity recorded Gram matrix identity from the unique `Fine.forgetGrid`
thread, together with the division-free multiplicative form. -/
theorem wordGram_exact (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    (T : History.Family g s) (N p i j : ℕ)
    (fitI : i + 1 < N → CloverNative.Fits g s N p ((T i).sites N p))
    (fitJ : j + 1 < N → CloverNative.Fits g s N p ((T j).sites N p)) :
    wordGram g s b T N p i j =
      History.entry (History.wilson (History.source T) N p) (i + 1) (j + 1) ∧
    (i + 1 < N → j + 1 < N →
      History.entry (History.wilson (History.source T) N p) (i + 1) (j + 1) =
        Real.sqrt (History.slack (History.wilson (History.source T) N p) (i + 1)) *
        Real.sqrt (History.slack (History.wilson (History.source T) N p) (j + 1)) *
        (Fine.reflected g s b (T i) (T j) N p).re) := by
  let ν := History.wilson (History.source T) N p
  let info := History.records_wilson (History.source T) N p
  have mulForm (hi : i + 1 < N) (hj : j + 1 < N) :
      History.entry ν (i + 1) (j + 1) =
        Real.sqrt (History.slack ν (i + 1)) * Real.sqrt (History.slack ν (j + 1)) *
          (Fine.reflected g s b (T i) (T j) N p).re := by
    rw [Fine.reflected_record g s hs b T N p i j hi hj (fitI hi) (fitJ hj),
      Complex.ofReal_re, History.decode,
      mul_div_cancel₀ _ (mul_pos (Real.sqrt_pos.mpr (info.finite _ hi))
        (Real.sqrt_pos.mpr (info.finite _ hj))).ne']
  refine ⟨?_, mulForm⟩
  unfold wordGram
  dsimp only
  split
  · next both =>
    obtain ⟨hi, hj⟩ := both
    have diagSlack (a : ℕ) (ha : a + 1 < N)
        (fitA : CloverNative.Fits g s N p ((T a).sites N p)) :
        History.budget (a + 1) / (1 + (Fine.reflected g s b (T a) (T a) N p).re) =
          History.slack ν (a + 1) := by
      have bal := (wordBalance_exact g s hs b T N p a).1 ha fitA
      have nz : 1 + (Fine.reflected g s b (T a) (T a) N p).re ≠ 0 := by
        have nn := reflected_diag_nonneg g s hs b T N p a ha fitA
        linarith
      exact (div_eq_iff nz).mpr bal.symm
    rw [diagSlack i hi (fitI hi), diagSlack j hj (fitJ hj), ← mulForm hi hj]
  · next missing =>
    exact (Fine.blank_entry g s (History.source T) N p (i + 1) (j + 1) missing).symm

/-- Both mesh and volume orders for the entire arbitrary-arity recorded Gram matrix,
plus the division-free limit law and singular-slack alternative for every pair `(i, j)`. -/
theorem wordGram_orders (hg : g.IsSimple) (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (hr : StrictMono r) :
    (∀ p, Tendsto (fun j i l =>
      History.entry (History.wilson (History.source (sourceWords A)) (m (r j)) p) (i + 1) (l + 1))
      atTop (𝓝 (fun i l => History.entry (row p) (i + 1) (l + 1)))) ∧
    Tendsto (fun k i l => History.entry (row (o k)) (i + 1) (l + 1))
      atTop (𝓝 (fun i l => History.entry K.law (i + 1) (l + 1))) ∧
    (∀ i l, 0 < History.slack K.law (i + 1) → 0 < History.slack K.law (l + 1) →
      Tendsto (fun z : ℕ × ℕ => Fine.reflected g s b (sourceWords A i) (sourceWords A l)
        (m (r z.2)) (o z.1)) CloverSplit.nested
        (𝓝 (History.decode K.law (i + 1) (l + 1) : ℂ))) ∧
    (∀ i l, (History.slack K.law (i + 1) = 0 ∨ History.slack K.law (l + 1) = 0) →
      History.entry K.law (i + 1) (l + 1) ≠ 0 →
      Tendsto (fun z : ℕ × ℕ => ‖Fine.reflected g s b (sourceWords A i) (sourceWords A l)
        (m (r z.2)) (o z.1)‖) CloverSplit.nested atTop) := by
  have refined : Tendsto (fun z : ℕ × ℕ => (z.1, r z.2)) CloverSplit.nested CloverSplit.nested :=
    fun U hU => eventually_curry_iff.mpr
      ((eventually_curry_iff.mp hU).mono fun _ hl => hr.tendsto_atTop.eventually hl)
  refine ⟨fun p => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
      History.entry_limit ((K.built.recorded.mesh p).comp hr.tendsto_atTop) (i + 1) (l + 1),
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
      History.entry_limit K.built.recorded.vol (i + 1) (l + 1),
    ?_, ?_⟩
  · intro i l hi hl
    have lim := K.built.recoverable i l hi hl
    rw [← History.decode_eq] at lim
    exact (lim.comp refined).congr fun z => by
      simp only [Function.comp_apply, Fine.reflected_exact g s hs]
      rfl
  · intro i l zero nz
    have esc := singular_mixed K hg hs i l zero nz
    exact (esc.comp refined).congr fun z => by
      simp only [Function.comp_apply, Fine.reflected_exact g s hs]
      rfl

end ArbitraryArityGram

/-! ## Section 2. Zero-normalization-error reserve balance for ALL `h : ℕ` (including `h = 0`) -/

section ExactReserve

variable (g : GaugeGroup) (s : ℝ)

/-- Exact unused budget fraction at probe `h` read from the `Fine.forgetGrid` thread.
Always lies in `(0, 1]` and never divides by `zoomWeight (radius h)` (eliminating
the `0⁻¹` junk value at `h = 0`). -/
def reserveBudgetRatio (b : Thread (Fine.forgetGrid g s)) (N p h : ℕ) : ℝ :=
  if 2 * h + 1 < N then (1 + Fine.samplePair g s b 1 id id (p, N) h h)⁻¹ else 1

/-- Exact identity for `reserveBudgetRatio` on EVERY grid `(N, p)` and EVERY probe `h : ℕ`,
including `h = 0`, `N ≤ 2`, and absent indices `¬ (2 * h + 1 < N)`. -/
theorem reserveBudgetRatio_exact (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    (A : History.Family g s) (N p h : ℕ) :
    reserveBudgetRatio g s b N p h =
      reserveRatio (History.wilson (History.source (sourceWords A)) N p) h := by
  let T := History.source (sourceWords A)
  let ν := History.wilson T N p
  let info := History.records_wilson T N p
  unfold reserveBudgetRatio reserveRatio
  split
  · next stored =>
    rw [Fine.probe_record g s hs b A N p h h stored stored, info.read _ stored _ stored]
    have bal := info.balance stored
    have nz : 1 + History.kernel T N p (2 * h + 1) (2 * h + 1) ≠ 0 := by
      intro z
      rw [z, mul_zero] at bal
      exact (History.budget_pos _).ne bal
    apply eq_div_iff (History.budget_pos _).ne' |>.mpr
    rw [← bal, mul_left_comm, inv_mul_cancel₀ nz, mul_one]
  · next missing =>
    have blank := Fine.blank_entry g s T N p (2 * h + 1) (2 * h + 1)
      (fun both => missing both.1)
    rw [History.slack, blank, sub_zero, div_self (History.budget_pos _).ne']

/-- Division-free reserve balance on EVERY grid `(N, p)` and EVERY `h : ℕ` (including `h = 0`). -/
theorem reserve_balance_all (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    (A : History.Family g s) (N p h : ℕ) :
    (2 * h + 1 < N →
      reserveRatio (History.wilson (History.source (sourceWords A)) N p) h *
        (zoomWeight (radius h) +
          zoomWeight (radius h) * Fine.samplePair g s b 1 id id (p, N) h h) =
        zoomWeight (radius h)) ∧
    (¬ 2 * h + 1 < N →
      reserveRatio (History.wilson (History.source (sourceWords A)) N p) h = 1) := by
  constructor
  · intro stored
    rw [← reserveBudgetRatio_exact g s hs b A N p h, reserveBudgetRatio, if_pos stored]
    have bal := (History.records_wilson (History.source (sourceWords A)) N p).balance stored
    rw [← (History.records_wilson (History.source (sourceWords A)) N p).read _ stored _ stored,
      ← Fine.probe_record g s hs b A N p h h stored stored] at bal
    have nz : 1 + Fine.samplePair g s b 1 id id (p, N) h h ≠ 0 := by
      intro z
      rw [z, mul_zero] at bal
      exact (History.budget_pos _).ne bal
    have hfac : zoomWeight (radius h) +
        zoomWeight (radius h) * Fine.samplePair g s b 1 id id (p, N) h h =
        (1 + Fine.samplePair g s b 1 id id (p, N) h h) * zoomWeight (radius h) := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ nz, one_mul]
  · intro missing
    rw [← reserveBudgetRatio_exact g s hs b A N p h, reserveBudgetRatio, if_neg missing]

/-- Both mesh and volume orders for the undivided `reserveRatio` across ALL `h : ℕ`
(including `h = 0`), with the exact division-free balance equation on `K.law` and
the exact singular-fork equivalence `S.spectrum = 0 ↔ ∀ h, reserveRatio K.law h = 1`. -/
theorem reserveBudgetRatio_orders (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows) (hr : StrictMono r) :
    (∀ p, Tendsto (fun j h => reserveBudgetRatio g s b (m (r j)) p h)
      atTop (𝓝 (reserveRatio (row p)))) ∧
    Tendsto (fun l => reserveRatio (row (o l))) atTop (𝓝 (reserveRatio K.law)) ∧
    (∀ h, 0 < reserveRatio K.law h ∧ reserveRatio K.law h ≤ 1 ∧
      reserveRatio K.law h * (zoomWeight (radius h) + diagonal K.law h) =
        zoomWeight (radius h)) ∧
    ((S.spectrum = 0 ∧ ∀ h, reserveRatio K.law h = 1) ∨
      (S.spectrum ≠ 0 ∧ ∀ h, reserveRatio K.law h < 1)) := by
  refine ⟨fun p => ?_,
    tendsto_pi_nhds.mpr fun h =>
      (History.slack_limit K.built.recorded.vol (2 * h + 1)).div_const (History.budget (2 * h + 1)),
    fun h => ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro h
    have lim := (History.slack_limit ((K.built.recorded.mesh p).comp hr.tendsto_atTop)
      (2 * h + 1)).div_const (History.budget (2 * h + 1))
    exact lim.congr fun j => (reserveBudgetRatio_exact g s hs b (allWords (grid g s) A) (m (r j)) p h).symm
  · have hpos : 0 < reserveRatio K.law h :=
      div_pos (live_slot K h) (History.budget_pos _)
    have hle : reserveRatio K.law h ≤ 1 := by
      rw [reserveRatio, div_le_one (History.budget_pos _), History.slack]
      have hnn : 0 ≤ History.entry K.law (2 * h + 1) (2 * h + 1) := by
        rw [← raw_inner, real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      linarith
    exact ⟨hpos, hle, fourth_balance K h⟩
  · rcases Fine.probe_fork K hs b hr with ⟨hz, _, blank, _, _, _⟩ | ⟨hnz, hpos⟩
    · left
      refine ⟨hz, fun h => ?_⟩
      have b0 : History.entry K.law (2 * h + 1) (2 * h + 1) = 0 := blank h h
      rw [reserveRatio, History.slack, b0, sub_zero, div_self (History.budget_pos _).ne']
    · right
      refine ⟨hnz, fun h => ?_⟩
      have gpos : 0 < History.entry K.law (2 * h + 1) (2 * h + 1) := (hpos h h).1
      rw [reserveRatio, div_lt_one (History.budget_pos _), History.slack]
      linarith

end ExactReserve

/-! ## Section 3. Arbitrary-arity `d` finite survival on `Fine.forgetGrid` (NO `d ≤ 2` assumption) -/

section ArbitraryArityWilson

variable (g : GaugeGroup) (s : ℝ)

/-- Evaluate the `K`-clipped `d`-point Wilson smear for ANY arity `d : ℕ` and ANY
compactly supported probe `t : Bands.Probe d` directly from `Fine.entry` on the unique
`finite_compatibilist_survival` thread `b`, with arbitrary extra table rows `extra`. -/
def tableClipProbe (b : Thread (Fine.forgetGrid g s)) {d : ℕ} (a : Letters d)
    (K N p : ℕ) (t : Bands.Probe d) (extra : ℕ) : ℂ :=
  ((family g s).mesh N : ℂ) ^ (4 * d) *
    ∑ x : Sites g s N p d,
      let v := Fine.entry g s (b.val (gridIndex (d, N, p) + extra)) (d, N, p)
        (Nat.le_add_right _ extra) (basis ∘ a) x
      t (locate (family g s) N p x) * (if ‖v‖ ≤ K then v else 0)

theorem tableClipProbe_exact (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {d : ℕ} (a : Letters d) (K N p : ℕ) (t : Bands.Probe d) :
    tableClipProbe g s b a K N p t =
      fun _ => Bands.kernelSmear (Wordwise.clip g s a K) N p t := by
  funext extra
  unfold tableClipProbe Bands.kernelSmear Wordwise.clip Wordwise.entry
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fine.entry_exact g s hs]
  rfl

/-- Evaluate the `K`-clipped `d`-point Wilson smear for ANY arity `d : ℕ` directly from
`Fine.entry` on the unique `finite_compatibilist_survival` thread `b`, with arbitrary extra
table rows `extra`. -/
def tableClipSmear (b : Thread (Fine.forgetGrid g s)) {d : ℕ} (a : Letters d)
    (K N p : ℕ) (t : WilsonFamily.SeparatedTest d) (extra : ℕ) : ℂ :=
  tableClipProbe g s b a K N p (Bands.probe t) extra

/-- Exact table-index elimination at EVERY arity `d : ℕ`, EVERY basis word `a : Letters d`,
and EVERY amplitude cutoff `K : ℕ`. -/
theorem tableClipSmear_exact (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {d : ℕ} (a : Letters d) (K N p : ℕ) (t : WilsonFamily.SeparatedTest d) :
    tableClipSmear g s b a K N p t =
      fun _ => Bands.kernelSmear (Wordwise.clip g s a K) N p (Bands.probe t) :=
  tableClipProbe_exact g s hs b a K N p (Bands.probe t)

/-- Both Wilson orders (mesh then volume) hold at **ARBITRARY ARITY `d : ℕ`** for every
clipped basis word `a : Letters d`, every cutoff `K : ℕ`, every `t : SeparatedTest d`,
and any moving choice `extra : ℕ → ℕ`, directly from `Fine.forgetGrid` (no `d ≤ 2` restriction!). -/
theorem allArities_clipped_orders (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (hr : StrictMono r)
    (d : ℕ) (a : Letters d) (cut : ℕ) (t : WilsonFamily.SeparatedTest d) :
    (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
    (∀ p, (family g s).suitable p t → ∀ extra : ℕ → ℕ,
      Tendsto (fun j => tableClipSmear g s b a cut (m (r j)) p t (extra j))
        atTop (𝓝 (rows ⟨d, a, cut⟩ (Bands.probe t) p))) ∧
    Tendsto (fun l => rows ⟨d, a, cut⟩ (Bands.probe t) (o l))
      atTop (𝓝 (∫ x, t x * K.densities ⟨d, a, cut⟩ x)) := by
  have hd := (K.clipped d a cut).2 (Bands.probe t)
  refine ⟨(Bands.box_eventually (Bands.probe t) S.order).mono fun l hl =>
      (Bands.box_iff g s t _).mpr hl,
    fun p hp extra => ?_, hd.2.2⟩
  have hmesh := (hd.2.1 p ((Bands.box_iff g s t p).mp hp)).comp hr.tendsto_atTop
  exact hmesh.congr fun j => by
    simp only [Function.comp_apply, tableClipSmear_exact g s hs]

/-- At **ARBITRARY ARITY `d : ℕ`** (no `d ≤ 2` assumption), every quiet basis word
converges in both Wilson orders directly on `Fine.forgetGrid` with arbitrary moving `extra`. -/
theorem allArities_quiet_orders (hs : 0 < s) (b : Thread (Fine.forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    (S : Row g s m o hm F) (hr : StrictMono r)
    (d : ℕ) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (quiet : Quiet g s m o a t) :
    Fine.Orders g s b (m ∘ r) o (basis ∘ a) t (∫ x, t x * S.answers d a x) := by
  obtain ⟨_, fit, rw_fn, hmesh, hvol⟩ := (S.recover d a).2 t quiet
  refine ⟨fit, rw_fn, fun p hp extra => ?_, hvol⟩
  exact ((hmesh p hp).comp hr.tendsto_atTop).congr fun j => by
    simp only [Function.comp_apply, Fine.table_value g s hs, Fine.readSmear g s hs]
    rfl

/-- Uniform convergence over **ALL arities `d : ℕ` and ALL index tuples `a : Fin d → ℕ`**
simultaneously on the undivided physical recording `History.actual`, with zero normalization
division and no `BandControl`. -/
theorem allArities_physical_uniform
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) :
    (∀ p, TendstoUniformly (fun j (w : TiledWords.Word) =>
        physicalWord w.2 (History.actual (sourceWords A) (m j) p))
      (fun w => physicalWord w.2 (base p)) atTop) ∧
    TendstoUniformly (fun l (w : TiledWords.Word) => physicalWord w.2 (base (o l)))
      (fun w => physicalWord w.2 K.physical) atTop :=
  ⟨fun p => TiledWords.mesh_all K p, TiledWords.volume_all K⟩

end ArbitraryArityWilson

/-! ## Section 4. Common-matrix adelic S-adic finite survival wired into the Wilson stack -/

section SAdicCommonMatrixSurvival

/-- One-step restriction map `Residue M (n + 1) → Residue M n` for the common-matrix
internal completion `Internal M`. -/
def stepResidue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    Residue M (n + 1) → Residue M n :=
  restrictLevel M (Nat.le_succ n)

theorem project_stepResidue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) {n m : ℕ} (h : n ≤ m)
    (x : Residue M m) :
    Foundations.Logic.Survival.project (stepResidue M) h x = restrictLevel M h x := by
  induction m, h using Nat.le_induction with
  | base =>
    unfold Foundations.Logic.Survival.project
    rw [show (CategoryTheory.homOfLE (le_refl n)).op =
        CategoryTheory.CategoryStruct.id (Opposite.op n) from Subsingleton.elim _ _,
      (diagram (stepResidue M)).map_id]
    obtain ⟨z, rfl⟩ := (level M n).mkQ_surjective x
    rfl
  | succ m h ih =>
    rw [project_comp (stepResidue M) h (Nat.le_succ m), project_next, ih]
    obtain ⟨z, rfl⟩ := (level M (m + 1)).mkQ_surjective x
    rfl

/-- Canonical equivalence `Internal M ≃ Thread (stepResidue M)`. -/
def internalEquivThread {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    Internal M ≃ Thread (stepResidue M) where
  toFun x := ⟨fun n => read M n x, fun n => reduce_read M x (Nat.le_succ n)⟩
  invFun b := ⟨b.val, fun i j h => by
    rw [← project_stepResidue M h, project_thread (stepResidue M) b h]⟩
  left_inv _ := internal_ext M fun _ => rfl
  right_inv _ := Subtype.ext (funext fun _ => rfl)

/-- **Common-matrix internal completion via `finite_compatibilist_survival`**
(all `d`, all `M.det ≠ 0`, unit or non-unit, with unit collapse `|M.det| = 1`). -/
theorem sadic_internal_survival {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (det : M.det ≠ 0) :
    Nonempty (Internal M) ∧
    (∀ n (r : Residue M n), ∃ x : Internal M, read M n x = r) ∧
    (∀ {Y : Type} (n : ℕ) (obs : Internal M → Y),
      (∀ a b : Internal M, (∀ k ≤ n, read M k a = read M k b) → obs a = obs b) ↔
      ∃! g : Residue M n → Y, ∀ x : Internal M, g (read M n x) = obs x) ∧
    (M.det.natAbs = 1 → Subsingleton (Internal M)) := by
  have : ∀ n, Finite (Residue M n) := fun n =>
    Nat.finite_of_card_ne_zero
      ((residue_card M det n).symm ▸ pow_ne_zero n (Int.natAbs_ne_zero.mpr det))
  have : ∀ n, Nonempty (Residue M n) := fun n => ⟨0⟩
  have hsurj : ∀ n, stableImage (stepResidue M) n = Set.univ := fun n => by
    ext y
    simp only [Set.mem_univ, iff_true]
    intro j
    obtain ⟨z, rfl⟩ := (level M n).mkQ_surjective y
    exact ⟨residue M (n + j) z, by rw [project_stepResidue M (Nat.le_add_right n j)]; rfl⟩
  obtain ⟨⟨b, hb⟩, hext, _, _, hfac⟩ := finite_compatibilist_survival.{0, 0} (stepResidue M)
  refine ⟨⟨(internalEquivThread M).symm ⟨b, hb⟩⟩, ?_, ?_, ?_⟩
  · intro n r
    obtain ⟨t, ht⟩ := (hext n r).mpr (by rw [hsurj]; trivial)
    exact ⟨(internalEquivThread M).symm t, ht⟩
  · intro Y n obs
    let obsT : Thread (stepResidue M) → Y := fun t => obs ((internalEquivThread M).symm t)
    have hloc : (∀ a b : Internal M, (∀ k ≤ n, read M k a = read M k b) → obs a = obs b) ↔
        (∀ a b : Thread (stepResidue M), (∀ k ≤ n, a.val k = b.val k) → obsT a = obsT b) := by
      constructor
      · intro h a b hab
        exact h _ _ fun k hk => hab k hk
      · intro h a b hab
        have h1 := h (internalEquivThread M a) (internalEquivThread M b) hab
        simpa [obsT] using h1
    rw [hloc, hfac Y n obsT]
    constructor
    · rintro ⟨g, hg, huniq⟩
      refine ⟨fun r => g ⟨r, by rw [hsurj]; trivial⟩, fun x => ?_, ?_⟩
      · exact (hg (internalEquivThread M x)).trans (by simp [obsT])
      · intro g' hg'
        have hsub : (fun s : stableImage (stepResidue M) n => g' s.val) = g :=
          huniq _ fun t => hg' ((internalEquivThread M).symm t)
        funext r
        exact congrFun hsub ⟨r, by rw [hsurj]; trivial⟩
    · rintro ⟨g, hg, huniq⟩
      refine ⟨fun s => g s.val, fun t => hg ((internalEquivThread M).symm t), fun g' hg' => ?_⟩
      have heq : (fun r => g' ⟨r, by rw [hsurj]; trivial⟩) = g :=
        huniq _ fun x => (hg' (internalEquivThread M x)).trans (by simp [obsT])
      funext s
      exact congrFun heq s.val
  · intro hunit
    have hsub : ∀ n, Subsingleton (stableImage (stepResidue M) n) := fun n => by
      have hcard : Nat.card (Residue M n) = 1 := by
        rw [residue_card M det n, hunit, one_pow]
      have : Subsingleton (Residue M n) := (Nat.card_eq_one_iff_unique.mp hcard).1
      infer_instance
    obtain ⟨_, _, hunique⟩ := (unique_thread_iff (stepResidue M)).mpr hsub
    refine ⟨fun x y => (internalEquivThread M).injective (Subtype.ext ?_)⟩
    exact (hunique _ (internalEquivThread M x).property).trans
      (hunique _ (internalEquivThread M y).property).symm

/-- Reversed directive prefix of length `n` for an S-adic directive sequence `σ`. -/
def revSeg {d : ℕ} (E : PisotSpec.AdelicSadic.Family d) (σ : ℕ → E.ι) : ℕ → List E.ι
  | 0 => []
  | n + 1 => σ n :: revSeg E σ n

theorem revSeg_length {d : ℕ} (E : PisotSpec.AdelicSadic.Family d) (σ : ℕ → E.ι) (n : ℕ) :
    (revSeg E σ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [revSeg, ih]

/-- Finite overlap survival level: overlaps in `P` none of whose depth-`n` S-adic
descendants are coincident. -/
abbrev AllBad {d : ℕ} (E : PisotSpec.AdelicSadic.Family d) (σ : ℕ → E.ι)
    (P : Finset (Overlap d)) (n : ℕ) :=
  { o : P // ∀ y : Overlap d,
      SAdicCommonMatrix.Desc (fun s => (E.subst s).IsChild E.beta E.ell)
        (revSeg E σ n) o.val y → ¬ coincident y }

/-- Uniform S-adic coincidence as exact finite-horizon survival emptiness at `2 ^ P.card`. -/
theorem sadic_overlap_horizon {d : ℕ} (E : PisotSpec.AdelicSadic.Family d) (σ : ℕ → E.ι)
    (hd : 2 ≤ d) (P : Finset (Overlap d))
    (ok : ∀ o ∈ P, IsOverlap E.ell o ∧ E.IntegralOffset o)
    (cl : ∀ s o c, o ∈ P → (E.subst s).IsChild E.beta E.ell o c → c ∈ P) :
    IsEmpty (AllBad E σ P (2 ^ P.card)) := by
  refine ⟨fun x => ?_⟩
  set N := 2 ^ P.card
  have hlen : 2 ^ P.card ≤ (revSeg E σ N).length := by rw [revSeg_length]
  have hne : revSeg E σ N ≠ [] := by
    intro h0
    have h1 := revSeg_length E σ N
    rw [h0, List.length_nil] at h1
    have hpos : 0 < 2 ^ P.card := pow_pos (by norm_num) P.card
    omega
  obtain ⟨c, hc, hcoin⟩ := E.uniform_pool hd P ok cl (revSeg E σ N) hlen x.val.val x.val.property
  have hdesc : SAdicCommonMatrix.Desc (fun s => (E.subst s).IsChild E.beta E.ell)
      (revSeg E σ N) x.val.val c := by
    have hiff := SAdicCommonMatrix.product_child_iff E.subst
      (zero_lt_one.trans E.pisot.2.1) (E.lengths (Classical.arbitrary E.ι)).1
      E.lengths (revSeg E σ N) hne x.val.val c
    exact hiff.mp (by simpa [Family.block, revSeg_length] using hc)
  exact x.property c hdesc hcoin

set_option maxHeartbeats 600000 in
/-- **Unified Common-Matrix S-adic ↔ Wilson Survival Bridge** (`2 ≤ n`, `E.mat.det ≠ 0`,
unit or non-unit, zero `BandControl`, zero normalization errors, zero arity-2 restriction):
For ANY common-matrix Pisot S-adic family `E : PisotSpec.AdelicSadic.Family n` (all `a : E.ι`
share `E.mat` with `E.nonsingular : E.mat.det ≠ 0`, unit or non-unit), ANY directive sequence
`σ : ℕ → E.ι`, ANY `x ≠ y : Fin n`, and ANY selected Wilson record `K` on the unique
`Fine.forgetGrid` thread `b`:
1. `Internal E.mat` obeys `finite_compatibilist_survival` (with unit collapse when `|E.mat.det| = 1`);
2. The S-adic overlap survival system `AllBad E σ P` is empty at the exact horizon `2 ^ P.card`;
3. The `step_pool` lattice pool `P_lat : LatticePool E` carries a non-coincident node `j`
   (`offset = stepVector x y`) and exit step `t` (`0 < releaseAt P_lat a j t`) where the
   exact exit matrix `levelIndex` is the identity on `oldMarks K.law i t k` and bounds
   `ATG.census K.law i k ≤ rank(levelIndex) + (t + 1)`;
4. Whenever the S-adic exit matrix `levelIndex` admits a summable finite-rank factorization
   `FactorsAt ... (D k)` (`Summable (fun k => SpectralBalance.tick (i + k) * D k)`), the singular
   fork is eliminated (`S.spectrum ≠ 0` and `∀ h, reserveRatio K.law h < 1`),
   `relativeReserve K.law` is Cauchy with positive reciprocal limit `c⁻¹` (`c > 0`), and
   `S.Calibrated (√(target g / c))` holds unconditionally on the same record. -/
theorem sadic_wilson_bridge
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (E : PisotSpec.AdelicSadic.Family n) (σ : ℕ → E.ι) (x y : Fin n) (ne : x ≠ y)
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    (b : Thread (Fine.forgetGrid g s))
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows) (hr : StrictMono r)
    {i : ℕ} (fit : radius i ≤ traceRadius) :
    (Nonempty (Internal E.mat) ∧ (E.mat.det.natAbs = 1 → Subsingleton (Internal E.mat))) ∧
    (∃ P : Finset (Overlap n),
      (∀ o ∈ P, IsOverlap E.ell o ∧ E.IntegralOffset o) ∧
      (∀ a o c, o ∈ P → (E.subst a).IsChild E.beta E.ell o c → c ∈ P) ∧
      IsEmpty (AllBad E σ P (2 ^ P.card))) ∧
    ∃ (P_lat : LatticePool E) (a : E.ι) (j : (P_lat.packet a).NC) (t : ℕ),
      P_lat.offset j.val = ReturnPair.stepVector x y ∧
      0 < ReturnPair.releaseAt P_lat a j t ∧
      (∀ k, ReturnPair.levelIndex x y K.law i P_lat a j t k = 1) ∧
      (∀ k, ATG.census K.law i k ≤
        ((ReturnPair.levelIndex x y K.law i P_lat a j t k).map (Int.castRingHom ℚ)).rank + (t + 1)) ∧
      (∀ D : ℕ → ℕ,
        (∀ k, ReturnPair.FactorsAt x y K.law i P_lat a j t k (D k)) →
        Summable (fun k => SpectralBalance.tick (i + k) * (D k : ℝ)) →
        BddAbove (Set.range (ATG.price K.law i)) ∧
        S.spectrum ≠ 0 ∧
        (∀ h, reserveRatio K.law h < 1) ∧
        CauchySeq (relativeReserve K.law) ∧
        ∃ c : ℝ, 0 < c ∧ Tendsto (diagonal K.law) atTop (𝓝 c) ∧
          Tendsto (relativeReserve K.law) atTop (𝓝 c⁻¹) ∧
          S.Calibrated (Real.sqrt (target g / c))) := by
  have hInt := sadic_internal_survival E.mat E.nonsingular
  obtain ⟨P, ok, cl, _⟩ := E.finite_pool hn {ReturnPair.stepVector x y}
  obtain ⟨P_lat, _, hnodes⟩ := ReturnPair.step_pool x y E hn ne
  let a : E.ι := Classical.choice E.nonemptyι
  obtain ⟨j, hoff⟩ := hnodes a
  have : Nonempty (P_lat.packet a).NC := ⟨j⟩
  obtain ⟨t, htpos⟩ := ReturnPair.some_release P_lat a j hn
  refine ⟨⟨hInt.1, hInt.2.2.2⟩, ⟨P, ok, cl, sadic_overlap_horizon E σ hn P ok cl⟩,
    P_lat, a, j, t, hoff, htpos,
    fun k => ReturnPair.full_block x y K.law i P_lat a j htpos k,
    fun k => ReturnPair.census_rank x y K.law i P_lat a j htpos k,
    ?_⟩
  intro D hfac hsum
  have hpay : BddAbove (Set.range (ATG.price K.law i)) :=
    ReturnPair.level_payment x y K.law i P_lat a j htpos D hfac hsum
  obtain ⟨B0, hpass⟩ := (ATG.grid_iff K hs fit).mp hpay
  obtain ⟨c, hlaw, hlo, hhi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit hpass
  have hcpos : 0 < c := hlo.trans_le hhi
  have hdiag : Tendsto (diagonal K.law) atTop (𝓝 c) := (diagonal_law K hg hs c).mpr hlaw
  have hres : Tendsto (relativeReserve K.law) atTop (𝓝 c⁻¹) := (clock_limit K hcpos).mp hdiag
  have hcal : S.Calibrated (Real.sqrt (target g / c)) :=
    (record_calibration K hg hs hcpos hdiag _).mpr rfl
  have hnz : S.spectrum ≠ 0 := by
    intro hz
    obtain ⟨_, _, _, _, hspec, _⟩ := S.pair.spectral
    have hzero : Tendsto (diagonal K.law) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr
      intro k
      rw [exact_diagonal K, hspec _ (radius_positive k), hz, energyRead,
        integral_zero_measure, mul_zero]
    exact hcpos.ne' (tendsto_nhds_unique hdiag hzero)
  have hratio : ∀ h, reserveRatio K.law h < 1 := by
    rcases (reserveBudgetRatio_orders g s hs b K hr).2.2.2 with ⟨hz, _⟩ | ⟨_, hlt⟩
    · exact (hnz hz).elim
    · exact hlt
  exact ⟨hpay, hnz, hratio, hres.cauchySeq, c, hcpos, hdiag, hres, hcal⟩

end SAdicCommonMatrixSurvival

/-! ## Section 5. Exact `finite_compatibilist_survival` characterization of `CauchySeq (relativeReserve K.law)` -/

section ReserveThreadCharacterization

/-- Fixed enumeration of `ℚ` for testing finite rational cuts of `diagonal K.law`. -/
def ratEnum : ℕ ≃ ℚ := Classical.choice nonempty_equiv_of_countable

/-- Finite cut answers at probe depth `h`: whether `(ratEnum j : ℝ) < diagonal ν h`. -/
def diagAnswer (ν : History.Law) (k h : ℕ) : Fin k → Bool :=
  fun j => decide ((ratEnum j.val : ℝ) < diagonal ν h)

/-- Recurring cut-answer level: finite tuples occurring arbitrarily late as `h → ∞`. -/
abbrev DiagCutLevel (ν : History.Law) (k : ℕ) :=
  { w : Fin k → Bool // ∃ᶠ h in atTop, diagAnswer ν k h = w }

/-- Forget the `k`-th rational cut. -/
def restrictDiagCut (ν : History.Law) (k : ℕ) (w : DiagCutLevel ν (k + 1)) :
    DiagCutLevel ν k :=
  ⟨fun j => w.val j.castSucc, w.property.mono fun _ eq =>
    funext fun j => congrFun eq j.castSucc⟩

theorem diagCut_nonempty (ν : History.Law) (k : ℕ) : Nonempty (DiagCutLevel ν k) := by
  have hall : ∀ᶠ h in atTop, ∀ w : Fin k → Bool,
      diagAnswer ν k h = w → ∃ᶠ n in atTop, diagAnswer ν k n = w := by
    apply eventually_all.mpr
    intro w
    by_cases hw : ∃ᶠ n in atTop, diagAnswer ν k n = w
    · exact Eventually.of_forall fun _ _ => hw
    · exact (not_frequently.mp hw).mono fun _ hno heq => False.elim (hno heq)
  obtain ⟨h, hh⟩ := hall.exists
  exact ⟨⟨diagAnswer ν k h, hh _ rfl⟩⟩

/-- Filter associated to a surviving thread of rational cuts: `atTop` refined by all
finite-cut events along the thread. -/
def diagThreadFilter (ν : History.Law) (t : Thread (restrictDiagCut ν)) : Filter ℕ :=
  atTop ⊓ ⨅ k : ℕ, 𝓟 { h : ℕ | diagAnswer ν k h = (t.val k).val }

theorem diagThreadFilter_neBot (ν : History.Law) (t : Thread (restrictDiagCut ν)) :
    (diagThreadFilter ν t).NeBot := by
  have hval : ∀ {a b : ℕ} (hab : a ≤ b) (j : Fin a),
      (t.val a).val j = (t.val b).val ⟨j.val, lt_of_lt_of_le j.isLt hab⟩ := by
    intro a b hab j
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hstep := t.property m
      have := congrArg (fun x : DiagCutLevel ν m => x.val ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) hstep
      exact ih.trans this.symm
  have hanti : Antitone (fun k : ℕ => 𝓟 { h : ℕ | diagAnswer ν k h = (t.val k).val }) := by
    intro a b hab
    rw [le_principal_iff, mem_principal]
    intro h hh
    funext j
    have hj := congrFun hh ⟨j.val, lt_of_lt_of_le j.isLt hab⟩
    simpa [diagAnswer, hval hab j] using hj
  rw [diagThreadFilter, inf_iInf]
  refine Filter.iInf_neBot_of_directed'
    (fun i j => ⟨max i j, inf_le_inf_left atTop (hanti (le_max_left i j)),
      inf_le_inf_left atTop (hanti (le_max_right i j))⟩)
    (fun k => Filter.frequently_iff_neBot.mp (t.val k).property)

/-- Every surviving thread `t` of `restrictDiagCut K.law` settles `diagonal K.law` to a
unique limit in `Continuum.values K.law ⊆ [0, 1]`. -/
theorem diagThread_tendsto
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (t : Thread (restrictDiagCut K.law)) :
    ∃! c : ℝ, Tendsto (diagonal K.law) (diagThreadFilter K.law t) (𝓝 c) := by
  have : (diagThreadFilter K.law t).NeBot := diagThreadFilter_neBot K.law t
  let U := Ultrafilter.of (diagThreadFilter K.law t)
  have hU_le : (U : Filter ℕ) ≤ diagThreadFilter K.law t := Ultrafilter.of_le _
  have hU_top : (U : Filter ℕ) ≤ atTop := hU_le.trans inf_le_left
  obtain ⟨c, _, hc⟩ := Continuum.limit_on K hg hs hU_top
  have hlim : Tendsto (diagonal K.law) (diagThreadFilter K.law t) (𝓝 c) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨q, aq, qc⟩ := exists_rat_btwn ha
      let k := ratEnum.symm q
      have hmem : ∀ᶠ h in diagThreadFilter K.law t, diagAnswer K.law (k + 1) h = (t.val (k + 1)).val :=
        Filter.mem_inf_of_right (Filter.mem_iInf_of_mem (k + 1) (Filter.mem_principal_self _))
      have hq_eq : (ratEnum k : ℝ) = (q : ℝ) := by simp [k]
      have htrue : (t.val (k + 1)).val ⟨k, Nat.lt_succ_self k⟩ = true := by
        have hgt : ∀ᶠ h in (U : Filter ℕ), (q : ℝ) < diagonal K.law h := hc.eventually (lt_mem_nhds qc)
        obtain ⟨h, h1, h2⟩ := (hgt.and (hU_le hmem)).exists
        have hbit := congrFun h2 ⟨k, Nat.lt_succ_self k⟩
        simp only [diagAnswer, hq_eq] at hbit
        exact hbit.symm.trans (decide_eq_true h1)
      exact hmem.mono fun h hh => by
        have hbit := congrFun hh ⟨k, Nat.lt_succ_self k⟩
        rw [htrue] at hbit
        simp only [diagAnswer, hq_eq, decide_eq_true_iff] at hbit
        exact aq.trans hbit
    · intro a ha
      obtain ⟨q, cq, qa⟩ := exists_rat_btwn ha
      let k := ratEnum.symm q
      have hmem : ∀ᶠ h in diagThreadFilter K.law t, diagAnswer K.law (k + 1) h = (t.val (k + 1)).val :=
        Filter.mem_inf_of_right (Filter.mem_iInf_of_mem (k + 1) (Filter.mem_principal_self _))
      have hq_eq : (ratEnum k : ℝ) = (q : ℝ) := by simp [k]
      have hfalse : (t.val (k + 1)).val ⟨k, Nat.lt_succ_self k⟩ = false := by
        have hlt : ∀ᶠ h in (U : Filter ℕ), diagonal K.law h < (q : ℝ) := hc.eventually (gt_mem_nhds cq)
        obtain ⟨h, h1, h2⟩ := (hlt.and (hU_le hmem)).exists
        have hbit := congrFun h2 ⟨k, Nat.lt_succ_self k⟩
        simp only [diagAnswer, hq_eq] at hbit
        exact hbit.symm.trans (decide_eq_false (not_lt.mpr h1.le))
      exact hmem.mono fun h hh => by
        have hbit := congrFun hh ⟨k, Nat.lt_succ_self k⟩
        rw [hfalse] at hbit
        simp only [diagAnswer, hq_eq, decide_eq_false_iff_not, not_lt] at hbit
        exact hbit.trans_lt qa
  exact ⟨c, hlim, fun c' hc' => tendsto_nhds_unique hc' hlim⟩

/-- The unique limit value carried by a surviving rational-cut thread. -/
def diagThreadValue
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (t : Thread (restrictDiagCut K.law)) : ℝ :=
  (diagThread_tendsto hg hs K t).choose

theorem diagThreadValue_spec
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) (t : Thread (restrictDiagCut K.law)) :
    Tendsto (diagonal K.law) (diagThreadFilter K.law t) (𝓝 (diagThreadValue hg hs K t)) :=
  (diagThread_tendsto hg hs K t).choose_spec.1

/-- The range of values carried by surviving threads of `restrictDiagCut K.law` is
**exact**: it equals `Continuum.values K.law`. -/
theorem diagThread_range_eq_values
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record A W S row base rows) :
    Set.range (diagThreadValue hg hs K) = Continuum.values K.law := by
  ext c
  constructor
  · rintro ⟨t, rfl⟩
    have : (diagThreadFilter K.law t).NeBot := diagThreadFilter_neBot K.law t
    let U := Ultrafilter.of (diagThreadFilter K.law t)
    have hU : (U : Filter ℕ) ≤ diagThreadFilter K.law t := Ultrafilter.of_le _
    exact ⟨U, hU.trans inf_le_left, (diagThreadValue_spec hg hs K t).mono_left hU⟩
  · rintro ⟨U, hU, hlim⟩
    have hchoose : ∀ k : ℕ, ∃ w : Fin k → Bool,
        ∀ᶠ h in (U : Filter ℕ), diagAnswer K.law k h = w := by
      intro k
      by_contra hno
      push Not at hno
      obtain ⟨h, hh⟩ := (eventually_all.mpr hno).exists
      exact hh (diagAnswer K.law k h) rfl
    choose w hw using hchoose
    have hfreq : ∀ k, ∃ᶠ h in atTop, diagAnswer K.law k h = w k := fun k hno => by
      have h1 : ∀ᶠ h in (U : Filter ℕ), diagAnswer K.law k h ≠ w k := hU hno
      obtain ⟨h, ha, hb⟩ := ((hw k).and h1).exists
      exact hb ha
    let t : Thread (restrictDiagCut K.law) :=
      ⟨fun k => ⟨w k, hfreq k⟩, fun k => by
        apply Subtype.ext
        obtain ⟨h, h1, h2⟩ := ((hw (k + 1)).and (hw k)).exists
        funext j
        have a1 := congrFun h1 j.castSucc
        have a2 := congrFun h2 j
        exact a1.symm.trans a2⟩
    refine ⟨t, ?_⟩
    have hU_le : (U : Filter ℕ) ≤ diagThreadFilter K.law t := by
      refine le_inf hU (le_iInf fun k => le_principal_iff.mpr (hw k))
    exact tendsto_nhds_unique ((diagThreadValue_spec hg hs K t).mono_left hU_le) hlim

/-- **Exact `finite_compatibilist_survival` characterization of `CauchySeq (relativeReserve K.law)`:**
Applying `finite_compatibilist_survival` to `restrictDiagCut K.law`, `relativeReserve K.law` is
Cauchy (and uniquely calibrates `S`) **if and only if** the surviving threads take at most
countably many values and avoid the singular `0` thread. In particular, whenever
`stableImage (restrictDiagCut K.law) n` is a subsingleton for all `n` (`unique_thread_iff`)
and the unique surviving thread has positive value, `CauchySeq (relativeReserve K.law)` and
`∃! c, S.Calibrated c` follow immediately from `finite_compatibilist_survival`. -/
theorem reserve_cauchy_iff_threads
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows) :
    (CauchySeq (relativeReserve K.law) ↔
      (Set.range (diagThreadValue hg hs K)).Countable ∧
        0 ∉ Set.range (diagThreadValue hg hs K)) ∧
    ((∀ n, Subsingleton (stableImage (restrictDiagCut K.law) n)) →
      0 ∉ Set.range (diagThreadValue hg hs K) →
      CauchySeq (relativeReserve K.law) ∧ ∃! c, S.Calibrated c) := by
  have : ∀ n, Finite (DiagCutLevel K.law n) := fun _ => inferInstance
  have : ∀ n, Nonempty (DiagCutLevel K.law n) := diagCut_nonempty K.law
  have hiff : CauchySeq (relativeReserve K.law) ↔
      (Set.range (diagThreadValue hg hs K)).Countable ∧
        0 ∉ Set.range (diagThreadValue hg hs K) := by
    rw [diagThread_range_eq_values hg hs K]
    constructor
    · intro hcau
      obtain ⟨r, hfloor, _, hdiag, _⟩ := finite_reserve K hg hs hcau
      have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hfloor)
      have hcnt : (Continuum.values K.law).Countable :=
        (Continuum.countable_iff K hg hs).mpr
          ⟨r⁻¹, ⟨hpos.le, inv_le_one_of_one_le₀ hfloor⟩, hdiag⟩
      refine ⟨hcnt, ?_⟩
      rintro ⟨U, hU, h0⟩
      exact hpos.ne' (tendsto_nhds_unique (hdiag.mono_left hU) h0)
    · rintro ⟨hcnt, hnz⟩
      obtain ⟨b, hb, hdiag⟩ := (Continuum.countable_iff K hg hs).mp hcnt
      have hbpos : 0 < b := lt_of_le_of_ne hb.1 (fun heq => by
        subst heq
        exact hnz ⟨Ultrafilter.of atTop, Ultrafilter.of_le _, hdiag.mono_left (Ultrafilter.of_le _)⟩)
      exact ((clock_limit K hbpos).mp hdiag).cauchySeq
  refine ⟨hiff, fun hsub hnz => ?_⟩
  obtain ⟨b, hb, huniq⟩ := (unique_thread_iff (restrictDiagCut K.law)).mpr hsub
  have hrange : Set.range (diagThreadValue hg hs K) = {diagThreadValue hg hs K ⟨b, hb⟩} := by
    ext c
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t = ⟨b, hb⟩ := Subtype.ext (huniq t.val t.property)
      rw [ht]
    · rintro rfl
      exact ⟨⟨b, hb⟩, rfl⟩
  have hcnt : (Set.range (diagThreadValue hg hs K)).Countable := by
    rw [hrange]; exact Set.countable_singleton _
  have hcau : CauchySeq (relativeReserve K.law) := hiff.mpr ⟨hcnt, hnz⟩
  obtain ⟨r, hfloor, _, hdiag, _⟩ := finite_reserve K hg hs hcau
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hfloor)
  have hcal := record_calibration K hg hs hpos hdiag
  exact ⟨hcau, Real.sqrt (target g / r⁻¹), (hcal _).mpr rfl, fun c hc => (hcal c).mp hc⟩

end ReserveThreadCharacterization

/-! ## Section 6. Exact Tileworld Core and Minimal Final Continuous Interface to `JointExistence` -/

section TileworldToContinuum
open Foundations.Substitutions.Evolution CrossTime

/-- Arbitrary-arity Wilson convergence on `Orbit.meshModel` directly from `Quiet` on
`d ≥ 3` safe non-`LocalPieces` basis words: no `BandControl`, no `GroupedBands`,
no `MobileFailure`, and no arity-2 restriction. -/
theorem wilson_from_exact_quiet {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F)
    (quietHigh : ∀ d, 3 ≤ d → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
      (∀ i, promote (a i) ≠ traceLetter) → ¬ LocalPieces g s a t →
      Quiet g s m o a t) :
    (Orbit.meshModel g s m hm).Converges o
      (fun v => Wordwise.extend (Orbit.centeredAnswers S.answers) v) := by
  intro n v t
  by_cases low : n ≤ 2
  · exact Orbit.low_convergence S low v t
  have limit : ReadLimit g s m o (Orbit.center ∘ v)
      (Wordwise.extend S.answers (Orbit.center ∘ v)) t := by
    by_contra miss
    obtain ⟨a, nz, noise, vis, _, _⟩ := coefficient_loss hg hs hm S.order S.recover miss
    have lose := (lose_iff hm (Nat.zero_lt_of_lt (lt_of_not_ge low))).mpr vis
    exact noise (quietHigh n (lt_of_not_ge low) a t (Orbit.safe_support v a nz)
      (fun loc => lose (pieces_tight hg hs hm S.order loc)))
  rw [show Wordwise.extend S.answers (Orbit.center ∘ v) =
      Wordwise.extend (Orbit.centeredAnswers S.answers) v from
    funext (Orbit.extend_center _ _)] at limit
  exact limit.2

set_option maxHeartbeats 800000 in
/-- **Exact Tileworld Core:** packages all four discrete/finite survival pillars on one
selected record with zero normalization errors, no arity-2 restriction, and no `BandControl`:
1. Exact Oracle / CA equivalence (`Ravel.ca_equivalence`) for any directive block `u`;
2. Exact common-matrix adelic S-adic finite survival (`Internal E.mat`, `AllBad` emptiness
   at `2 ^ P.card`, and `LatticePool E` exit matrix `levelIndex = 1` bounding `ATG.census`);
3. Exact arbitrary-arity Wilson table survival (`Fine.fullReadings`, undivided `wordBalance_exact`,
   undivided `reserveBudgetRatio_exact` including `h = 0`, arbitrary-arity `tableClipSmear_exact`,
   and uniform all-arity `History.actual` convergence);
4. Exact `finite_compatibilist_survival` thread characterization of `CauchySeq (relativeReserve K.law)`. -/
theorem tileworld_exact_core
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : List (FaceOracle.Rule n)) (p0 : FaceOracle.Vec n → Bool)
    (E : PisotSpec.AdelicSadic.Family n) (σ : ℕ → E.ι) (x y : Fin n) (ne : x ≠ y)
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows) (hr : StrictMono r)
    {i : ℕ} (fit : radius i ≤ traceRadius) :
    -- (1) Oracle / CA exact equivalence
    (∀ k : ℕ, let v := Ravel.CA.blocks u k
      FaceOracle.history p0 v =
        ((FaceOracle.compile n v).col, (FaceOracle.compile n v).read p0) ∧
      (∀ b a, (FaceOracle.history p0 v).1 b a = ((Ravel.CA.rule u).mat ^ k) a b)) ∧
    (IntrinsicTiling.hasTiling (Ravel.CA.rule u) = true ↔ Ravel.CA.unbounded u p0) ∧
    -- (2) Unique exact arbitrary-arity Wilson survival thread
    ∃! history : Thread (Fine.forgetGrid g s),
      Fine.FullReadings g s history ∧
      -- Undivided reserve ratio at all `h` including `h = 0`
      (∀ N p h, reserveBudgetRatio g s history N p h =
        reserveRatio (History.wilson (History.source (sourceWords (allWords (grid g s) A))) N p) h) ∧
      -- Arbitrary-arity clipped table exactness
      (∀ d (a : Letters d) cut N p (t : WilsonFamily.SeparatedTest d),
        tableClipSmear g s history a cut N p t =
          fun _ => Bands.kernelSmear (Wordwise.clip g s a cut) N p (Bands.probe t)) ∧
      -- Exact finite-survival thread characterization of reserve convergence
      (CauchySeq (relativeReserve K.law) ↔
        (Set.range (diagThreadValue hg hs K)).Countable ∧
          0 ∉ Set.range (diagThreadValue hg hs K)) ∧
      -- Common-matrix adelic S-adic finite survival + `LatticePool` exit-matrix rank bridge
      (Nonempty (Internal E.mat) ∧ (E.mat.det.natAbs = 1 → Subsingleton (Internal E.mat))) ∧
      (∃ P : Finset (Overlap n),
        (∀ o ∈ P, IsOverlap E.ell o ∧ E.IntegralOffset o) ∧
        (∀ a o c, o ∈ P → (E.subst a).IsChild E.beta E.ell o c → c ∈ P) ∧
        IsEmpty (AllBad E σ P (2 ^ P.card))) ∧
      ∃ (P_lat : LatticePool E) (a : E.ι) (j : (P_lat.packet a).NC) (t : ℕ),
        P_lat.offset j.val = ReturnPair.stepVector x y ∧
        0 < ReturnPair.releaseAt P_lat a j t ∧
        (∀ k, ReturnPair.levelIndex x y K.law i P_lat a j t k = 1) ∧
        (∀ k, ATG.census K.law i k ≤
          ((ReturnPair.levelIndex x y K.law i P_lat a j t k).map (Int.castRingHom ℚ)).rank + (t + 1)) := by
  have hca := Ravel.ca_equivalence u p0
  obtain ⟨history, hfull, huniq⟩ := Fine.fullReadings g s hs
  have hsadic := sadic_wilson_bridge hn E σ x y ne hg hs history K hr fit
  refine ⟨fun k => ⟨(hca.1 k).1, (hca.1 k).2.2.1⟩, hca.2.1, history,
    ⟨hfull,
      fun N p h => reserveBudgetRatio_exact g s hs history (allWords (grid g s) A) N p h,
      fun d a cut N p t => tableClipSmear_exact g s hs history a cut N p t,
      (reserve_cauchy_iff_threads hg hs K).1,
      hsadic.1, hsadic.2.1, ?_⟩,
    fun b hb => huniq b hb.1⟩
  obtain ⟨P_lat, a, j, t, hoff, htpos, hblk, hrank, _⟩ := hsadic.2.2
  exact ⟨P_lat, a, j, t, hoff, htpos, hblk, hrank⟩

/-- **Final Continuous Interface ("Fig Leaf") from the Exact Survival Core to `YangMills.JointExistence`:**
Takes zero `BandControl`, zero `MobileFailure`, zero `GroupedBands`, and zero normalization
divisions—only the three exact thread-collapse / continuum-dress obligations right at the end:
1. Higher-arity (`d ≥ 3`) safe non-`LocalPieces` tail quietness (`Quiet`);
2. Reserve thread collapse on `restrictDiagCut K.law` (`Countable ∧ 0 ∉ range`, e.g., from
   `unique_thread_iff` or from a summable S-adic `LatticePool` exit-matrix rank `FactorsAt`);
3. The final continuous `Hierarchy` dress on the uniquely calibrated record. -/
theorem tileworld_to_joint_existence
    (figLeaf : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ s : ℝ, ∃ hs : 0 < s,
      ∃ A : History.Family g s, ∃ W : Recut.Tables,
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g s m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g s) A) W S row base rows)
        (B : Action (grid g s) A K) (_ : Translation B),
        -- (1) Higher-arity quietness (replaces BandControl / GroupedBands)
        (∀ d, 3 ≤ d → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
          (∀ i, promote (a i) ≠ traceLetter) → ¬ LocalPieces g s a t →
          Quiet g s m o a t) ∧
        -- (2) Finite-survival thread collapse (replaces analytic CauchySeq)
        ((Set.range (diagThreadValue hg hs K)).Countable ∧
          0 ∉ Set.range (diagThreadValue hg hs K)) ∧
        -- (3) Final continuous `Hierarchy` dress on the calibrated record
        ∀ r ≥ (1 : ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 r) →
          ∃ T : Hierarchy (model g s m hm), T.Reconstructed ∧ PhaseEstimates T ∧
            Identifies T (Orbit.centeredAnswers S.answers) S.spectrum
              (Real.sqrt (target g * r))) :
    JointExistence := by
  intro g hg
  obtain ⟨s, hs, A, W, inputs⟩ := figLeaf g hg
  obtain ⟨m, hm, F, row, base, rows, reg, _, pick⟩ := Orbit.selection_two hg hs A W
  refine ⟨_, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, S, K, B, ⟨Q⟩, _⟩ := pick p hp
  obtain ⟨hquiet, hthreads, hdress⟩ := inputs K B Q
  have hcau : CauchySeq (relativeReserve K.law) :=
    (reserve_cauchy_iff_threads hg hs K).1.mpr hthreads
  obtain ⟨r, hfloor, hlim, _, hcal⟩ := finite_reserve K hg hs hcau
  obtain ⟨T, hrecon, hphase, hident⟩ := hdress r hfloor hlim
  have hconv := wilson_from_exact_quiet hg hs S hquiet
  refine ⟨q, hq, Orbit.transport T, ?_, Orbit.transport_reconstruction hrecon,
    Orbit.transport_ope (CloverNative.Assembly.expansion T hrecon hphase),
    Orbit.transport_nonfree (CloverNative.Assembly.nonfree hg S.pair.spectral hrecon hident hcal.2)⟩
  intro n v t
  obtain ⟨fit, rw_fn, hmesh, hvol⟩ := hconv n v t
  refine ⟨fit, rw_fn, hmesh, ?_⟩
  have heq : (∫ x, t x * (Orbit.transport T).correlation none
        ((Orbit.transport T).project ∘ v) x) =
      ∫ x, t x * Wordwise.extend (Orbit.centeredAnswers S.answers) v x := by
    apply integral_congr_ae
    filter_upwards [hident.mixture n v] with x hx
    by_cases z : t x = 0
    · simp only [z, zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    change t x * T.correlation none (T.project ∘ v) x = _
    rw [← hrecon.mixture (T.project ∘ v) x sep, hx sep]
  rw [← heq] at hvol
  exact hvol

end TileworldToContinuum

/-! ## Section 7. Arbitrary-arity `tableTail` on `Fine.forgetGrid` and Native Scalar Realization -/

section RealizationAndFullJoint

open Foundations.Substitutions.Evolution CrossTime SpaceTime

/-- Exact difference between the full `d`-point smeared reading and its `K`-clipped
reading on the unique `Fine.forgetGrid` survival thread `b`, at ANY arity `d : ℕ`
and ANY extra table rows `extra`. -/
def tableTail (g : GaugeGroup) (s : ℝ) (b : Thread (Fine.forgetGrid g s))
    {d : ℕ} (a : Letters d) (K N p : ℕ) (t : WilsonFamily.SeparatedTest d) (extra : ℕ) : ℂ :=
  Fine.tableSmear g s b N p (basis ∘ a) t extra - tableClipSmear g s b a K N p t extra

/-- Exact table-index elimination for the `d`-point tail at EVERY arity `d : ℕ`:
`‖tableTail‖ = mismatch` independently of `extra`, with zero normalization error. -/
theorem tableTail_exact (g : GaugeGroup) (s : ℝ) (hs : 0 < s)
    (b : Thread (Fine.forgetGrid g s)) {d : ℕ} (a : Letters d)
    (K N p : ℕ) (t : WilsonFamily.SeparatedTest d) (extra : ℕ) :
    ‖tableTail g s b a K N p t extra‖ = Wordwise.mismatch g s a t K N p := by
  rw [tableTail, Fine.table_value g s hs, Fine.readSmear g s hs,
    tableClipSmear_exact g s hs, Wordwise.mismatch, dist_eq_norm]
  rfl

/-- Arbitrary-arity tail quietness phrased purely in terms of the exact `Fine.forgetGrid`
table readings `tableTail` and `tableClipProbe` (no `BandControl`, no `GroupedBands`,
no `MobileFailure`, no `d ≤ 2`). -/
def TableQuiet (g : GaugeGroup) (s : ℝ) (b : Thread (Fine.forgetGrid g s))
    (m o : ℕ → ℕ) {d : ℕ} (a : Letters d) (t : WilsonFamily.SeparatedTest d) : Prop :=
  (∀ p, (family g s).suitable p t → ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop,
    ∀ᶠ j in atTop, ∀ extra : ℕ, ‖tableTail g s b a K (m j) p t extra‖ ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ l in atTop, ∀ᶠ j in atTop,
    ∀ extra : ℕ, ‖tableTail g s b a K (m j) (o l) t extra‖ ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ K ≥ k, ∀ L ≥ k,
    ∀ u : Points d → ℂ, ∀ c : Continuous u, (∀ x, ‖u x‖ ≤ 1) →
      ∀ᶠ l in atTop, ∀ᶠ j in atTop, ∀ extra : ℕ,
        ‖tableClipProbe g s b a K (m j) (o l) (Bands.rotate t u c) extra -
          tableClipProbe g s b a L (m j) (o l) (Bands.rotate t u c) extra‖ ≤ ε)

/-- Exact equivalence between `TableQuiet` on `Fine.forgetGrid` and `Quiet` at EVERY arity `d`. -/
theorem tableQuiet_iff_quiet (g : GaugeGroup) (s : ℝ) (hs : 0 < s)
    (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ)
    {d : ℕ} (a : Letters d) (t : WilsonFamily.SeparatedTest d) :
    TableQuiet g s b m o a t ↔ Quiet g s m o a t := by
  have hrot (K N p : ℕ) (u : Points d → ℂ) (c : Continuous u) (extra : ℕ) :
      tableClipProbe g s b a K N p (Bands.rotate t u c) extra =
        Bands.kernelSmear (Wordwise.clip g s a K) N p (Bands.rotate t u c) :=
    congrFun (tableClipProbe_exact g s hs b a K N p (Bands.rotate t u c)) extra
  unfold TableQuiet Quiet
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp ε ep => (h1 p hp ε ep).mono fun K hK => hK.mono fun j hj => ?_,
      fun ε ep => (h2 ε ep).mono fun K hK => hK.mono fun l hl => hl.mono fun j hj => ?_,
      fun ε ep => ?_⟩
    · simpa only [tableTail_exact g s hs] using hj 0
    · simpa only [tableTail_exact g s hs] using hj 0
    · obtain ⟨k, hk⟩ := h3 ε ep
      refine ⟨k, fun K hK L hL u c hu => (hk K hK L hL u c hu).mono fun l hl => hl.mono fun j hj => ?_⟩
      simpa only [hrot] using hj 0
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp ε ep => (h1 p hp ε ep).mono fun K hK => hK.mono fun j hj extra => ?_,
      fun ε ep => (h2 ε ep).mono fun K hK => hK.mono fun l hl => hl.mono fun j hj extra => ?_,
      fun ε ep => ?_⟩
    · simpa only [tableTail_exact g s hs] using hj
    · simpa only [tableTail_exact g s hs] using hj
    · obtain ⟨k, hk⟩ := h3 ε ep
      refine ⟨k, fun K hK L hL u c hu => (hk K hK L hL u c hu).mono fun l hl => hl.mono fun j hj extra => ?_⟩
      simpa only [hrot] using hj

/-- Arbitrary-arity Wilson convergence on `Orbit.meshModel` directly from `TableQuiet`
on the unique `Fine.forgetGrid` survival thread `b`. -/
theorem wilson_from_table_quiet {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    (b : Thread (Fine.forgetGrid g s))
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F)
    (quietHigh : ∀ d, 3 ≤ d → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
      (∀ i, promote (a i) ≠ traceLetter) → ¬ LocalPieces g s a t →
      TableQuiet g s b m o a t) :
    (Orbit.meshModel g s m hm).Converges o
      (fun v => Wordwise.extend (Orbit.centeredAnswers S.answers) v) :=
  wilson_from_exact_quiet hg hs S fun d hd a t hsafe hloc =>
    (tableQuiet_iff_quiet g s hs b m o a t).mp (quietHigh d hd a t hsafe hloc)

/-- Purely scalar realization dress on the **already-constructed** native physical
Hilbert space `space (SpaceTime.translations (native B Q))` (`nativeClosure`/`probeClosure`):
no new Hilbert space, vacuum, translation action, energy positivity, cyclicity,
`WightmanTheory`, `Reconstructed`, `OperatorProductExpansion`, or `TraceTest` needs to be
built separately. Only scalar word readings `Source.Scalar` (saturated against vacuum +
single trace) and channel compatibility `Words.Channels` are supplied at the end. -/
def ScalarRealization {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B)
    {c : ℝ} (cal : S.Calibrated c) : Prop :=
  ∃ (labels : FieldLabels) (J : Words.Labels labels)
    (F₀ : Source.Scalar (Source.traceProbe B Q hg hs cal) J)
    (D : Words.Channels (model g s m hm) labels),
      let M := Source.fromScalar B Q hg hs cal F₀
      D.toLabel 4 D.centeredTrace = F₀.trace ∧
      D.Laws M ∧
      PhaseEstimates (D.build M) ∧
      Orbit.Matched (D.build M) (Orbit.centeredAnswers S.answers) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, (D.build M).traceTwo r = ((c ^ 2 * S.timeRead r : ℝ) : ℂ)

/-- Assemble the complete `ChallengeSpec.Hierarchy` (`Reconstructed`, `OperatorProductExpansion`,
`TraceTest`, and `Matched`) on the already-constructed native Hilbert space from
`ScalarRealization` alone. -/
theorem realization_from_scalar_readings {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B)
    {c : ℝ} (cal : S.Calibrated c)
    (real : ScalarRealization hg hs B Q cal) :
    ∃ T : Hierarchy (model g s m hm),
      T.Reconstructed ∧
      T.OperatorProductExpansion ∧
      T.TraceTest ∧
      Orbit.Matched T (Orbit.centeredAnswers S.answers) := by
  obtain ⟨labels, J, F₀, D, htag, hlaws, hphase, hmatch, hpair⟩ := real
  let M := Source.fromScalar B Q hg hs cal F₀
  have hrecon : (D.build M).Reconstructed := word_reconstruction B Q hs M F₀.vacuum D hlaws
  have hope : (D.build M).OperatorProductExpansion := CloverNative.Assembly.expansion (D.build M) hrecon hphase
  have htrace : (D.build M).TraceTest := Source.calibrated_trace B Q hg hs cal F₀ D htag hpair
  exact ⟨D.build M, hrecon, hope, htrace, hmatch⟩

/-- Three exact discrete routes closing the Wilson reserve (`CauchySeq (relativeReserve K.law)`
and unique calibration `∃! c, S.Calibrated c`):
1. Finite-survival reserve thread collapse on `restrictDiagCut K.law`;
2. Summable common-matrix adelic S-adic `LatticePool` exit-matrix rank factorization `FactorsAt`;
3. Automorphic / Betti sheet-tower recurrence (`Betti.Sheets level u` for any group `B` and
   level subgroup `level : Subgroup B`, including `B = FinitePart F` from
   `AutomorphicAbelianSurface`) + separation (`¬ SameColumn K.law i b 0 1`). -/
def SurvivalReserveClosure.{u} {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows) : Prop :=
  ((Set.range (diagThreadValue hg hs K)).Countable ∧
    0 ∉ Set.range (diagThreadValue hg hs K)) ∨
  (∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
    ∃ (E : PisotSpec.AdelicSadic.Family.{u} n) (x y : Fin n), x ≠ y ∧
      ∃ (P_lat : LatticePool E) (a : E.ι) (j : (P_lat.packet a).NC) (t i : ℕ),
        radius i ≤ traceRadius ∧
        0 < ReturnPair.releaseAt P_lat a j t ∧
        ∃ D : ℕ → ℕ,
          (∀ k, ReturnPair.FactorsAt x y K.law i P_lat a j t k (D k)) ∧
          Summable (fun k => SpectralBalance.tick (i + k) * (D k : ℝ))) ∨
  (∃ (i T L D : ℕ),
      radius i ≤ traceRadius ∧
      (∀ a ≥ T, ∃ b ∈ Finset.Icc a (a + L), Horizon.FitsLayer K.law i b D) ∧
      (∀ a, ∃ b ≥ a, ¬ Horizon.SameColumn K.law i b 0 1))

/-- All three branches of `SurvivalReserveClosure` discharge `CauchySeq (relativeReserve K.law)`
and unique calibration `∃! c, S.Calibrated c` unconditionally. -/
theorem survival_reserve_discharges.{u} {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows)
    (hres : SurvivalReserveClosure.{u} hg hs K) :
    CauchySeq (relativeReserve K.law) ∧ ∃! c, S.Calibrated c := by
  rcases hres with hthreads | ⟨n, _, _, E, x, y, _, P_lat, a, j, t, i, fit, htpos, D, hfac, hsum⟩ |
      ⟨i, T, L, D, fit, hfits, hsep⟩
  · have hcau := (reserve_cauchy_iff_threads hg hs K).1.mpr hthreads
    obtain ⟨r, hfloor, _, hdiag, _⟩ := finite_reserve K hg hs hcau
    have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hfloor)
    have hcal := record_calibration K hg hs hpos hdiag
    exact ⟨hcau, Real.sqrt (target g / r⁻¹), (hcal _).mpr rfl, fun c hc => (hcal c).mp hc⟩
  · have hpay : BddAbove (Set.range (ATG.price K.law i)) :=
      ReturnPair.level_payment x y K.law i P_lat a j htpos D hfac hsum
    obtain ⟨_, hpass⟩ := (ATG.grid_iff K hs fit).mp hpay
    obtain ⟨c, hlaw, hlo, hhi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit hpass
    have hcpos : 0 < c := hlo.trans_le hhi
    have hdiag : Tendsto (diagonal K.law) atTop (𝓝 c) := (diagonal_law K hg hs c).mpr hlaw
    have hlim : Tendsto (relativeReserve K.law) atTop (𝓝 c⁻¹) := (clock_limit K hcpos).mp hdiag
    have hcal := record_calibration K hg hs hcpos hdiag
    exact ⟨hlim.cauchySeq, Real.sqrt (target g / c), (hcal _).mpr rfl, fun d hd => (hcal d).mp hd⟩
  · obtain ⟨_, hcalU, _⟩ := Horizon.recurrent_trace K hg hs fit hfits hsep
    obtain ⟨c, hcal, huniq⟩ := hcalU
    have hdenom : 0 < c ^ 2 := pow_pos hcal.1 2
    have hlaw : UVRead S.timeRead (target g / c ^ 2) := by
      have h := hcal.2
      unfold UVRead at *
      apply (h.div_const (c ^ 2)).congr
      intro r
      rw [mul_left_comm, mul_div_cancel_left₀ _ hdenom.ne']
    have hpos : 0 < target g / c ^ 2 := div_pos (Wick.amplitude_positive hg) hdenom
    have hdiag : Tendsto (diagonal K.law) atTop (𝓝 (target g / c ^ 2)) :=
      (diagonal_law K hg hs _).mpr hlaw
    have hlim : Tendsto (relativeReserve K.law) atTop (𝓝 (target g / c ^ 2)⁻¹) :=
      (clock_limit K hpos).mp hdiag
    exact ⟨hlim.cauchySeq, c, hcal, huniq⟩

/-- **Complete End-to-End Exact Survival → `YangMills.JointExistence` Theorem:**
Carries the exact finite-survival / tileworld view all the way through arbitrary-arity
Wilson tables (`Fine.forgetGrid`), reserve thread collapse / S-adic common-matrix exit-matrix
rank (`SurvivalReserveClosure`), and native-space scalar realization (`ScalarRealization`),
applying the continuous `ChallengeSpec.Hierarchy` dress only at the final step.
Zero `BandControl`, zero `GroupedBands`, zero `MobileFailure`, zero normalization errors,
and zero arity-2 restriction. -/
theorem exact_survival_to_joint_existence.{u}
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ s : ℝ, ∃ hs : 0 < s,
      ∃ A : History.Family g s, ∃ W : Recut.Tables,
      ∀ (history : Thread (Fine.forgetGrid g s)), Fine.FullReadings g s history →
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g s m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g s) A) W S row base rows)
        (B : Action (grid g s) A K) (Q : Translation B),
        -- (1) Higher-arity (`d ≥ 3`) table-tail vanishing directly on `Fine.forgetGrid`
        (∀ d, 3 ≤ d → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
          (∀ i, promote (a i) ≠ traceLetter) → ¬ LocalPieces g s a t →
          TableQuiet g s history m o a t) ∧
        -- (2) Finite-survival reserve thread collapse OR summable S-adic exit-matrix rank
        SurvivalReserveClosure.{u} hg hs K ∧
        -- (3) Purely scalar realization dress on the already-built native Hilbert space
        ∀ c, ∀ cal : S.Calibrated c, ScalarRealization hg hs B Q cal) :
    JointExistence := by
  intro g hg
  obtain ⟨s, hs, A, W, hdata⟩ := input g hg
  obtain ⟨history, hfull, _⟩ := Fine.fullReadings g s hs
  obtain ⟨m, hm, F, row, base, rows, reg, _, pick⟩ := Orbit.selection_two hg hs A W
  refine ⟨_, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, S, K, B, ⟨Q⟩, _⟩ := pick p hp
  obtain ⟨hquiet, hres, hreal⟩ := hdata history hfull K B Q
  obtain ⟨_, c, hcal, _⟩ := survival_reserve_discharges hg hs K hres
  obtain ⟨T, hrecon, hope, htrace, hmatch⟩ := realization_from_scalar_readings hg hs B Q hcal (hreal c hcal)
  have hconv := wilson_from_table_quiet hg hs history S hquiet
  refine ⟨q, hq, Orbit.transport T, ?_, Orbit.transport_reconstruction hrecon,
    Orbit.transport_ope hope, Orbit.transport_nonfree htrace⟩
  intro n v t
  obtain ⟨fit, rw_fn, hmesh, hvol⟩ := hconv n v t
  refine ⟨fit, rw_fn, hmesh, ?_⟩
  have heq : (∫ x, t x * (Orbit.transport T).correlation none
        ((Orbit.transport T).project ∘ v) x) =
      ∫ x, t x * Wordwise.extend (Orbit.centeredAnswers S.answers) v x := by
    apply integral_congr_ae
    filter_upwards [hmatch n v] with x hx
    by_cases z : t x = 0
    · simp only [z, zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    change t x * T.correlation none (T.project ∘ v) x = _
    rw [← hrecon.mixture (T.project ∘ v) x sep, hx sep]
  rw [← heq] at hvol
  exact hvol

end RealizationAndFullJoint

/-! ## Section 8. Modularity / Betti Sheet-Tower Bridge to Wilson Reserve -/

section ModularitySheetBridge

open Foundations.NumberTheory.AbelianSurfaces.ATG
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

/-- **Modularity Sheet Tower → Wilson Reserve Discharge:**
For ANY ambient group `B` and level subgroup `level : Subgroup B` (in particular
`B = FinitePart F` and any open level `level` from `AutomorphicAbelianSurface` /
`FiniteSurvivalModularity`), recurrent finite double-coset sheet layers `Betti.Sheets level u`
with separation (`¬ SameColumn K.law i b 0 1`) unconditionally discharge both triviality and
oscillation on the Wilson record `K`, producing `SurvivalReserveClosure`,
`CauchySeq (relativeReserve K.law)`, and unique calibration `∃! c, S.Calibrated c`. -/
theorem sheetTower_to_wilson_reserve {B : Type} [Group B] (level : Subgroup B)
    {g : GaugeGroup} {s : ℝ} (hg : g.IsSimple) (hs : 0 < s)
    {m o : ℕ → ℕ} {hm : StrictMono m} {F_mesh : ℕ → ℝ → ℝ}
    {S : Row g s m o hm F_mesh} {A_fam : History.Family g s} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A_fam) W S row base rows)
    {i T L D : ℕ} (fit : radius i ≤ traceRadius)
    (hrep : ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a + L), ∃ (u : B)
      (_ : Fintype (Sheets level u)),
      Fintype.card (Sheets level u) ≤ D ∧
      ∃ labels : ℕ → Sheets level u,
        ∀ r s, column level u (labels r) = column level u (labels s) →
          Horizon.SameColumn K.law i b r s)
    (hsep : ∀ a, ∃ b ≥ a, ¬ Horizon.SameColumn K.law i b 0 1) :
    SurvivalReserveClosure.{0} hg hs K ∧
    CauchySeq (relativeReserve K.law) ∧
    (∃! c, S.Calibrated c) := by
  have hfits : ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a + L), Horizon.FitsLayer K.law i b D := by
    intro a ha
    obtain ⟨b, hb, u, fin, hcard, labels, hdesc⟩ := hrep a ha
    exact ⟨b, hb, B, inferInstance, level, u, fin, hcard, labels, hdesc⟩
  have hcl : SurvivalReserveClosure.{0} hg hs K :=
    Or.inr (Or.inr ⟨i, T, L, D, fit, hfits, hsep⟩)
  exact ⟨hcl, survival_reserve_discharges hg hs K hcl⟩

end ModularitySheetBridge

#print axioms reflected_diag_nonneg
#print axioms wordBalance_exact
#print axioms wordGram_exact
#print axioms wordGram_orders
#print axioms reserveBudgetRatio_exact
#print axioms reserve_balance_all
#print axioms reserveBudgetRatio_orders
#print axioms tableClipProbe_exact
#print axioms tableClipSmear_exact
#print axioms allArities_clipped_orders
#print axioms allArities_quiet_orders
#print axioms allArities_physical_uniform
#print axioms sadic_internal_survival
#print axioms sadic_overlap_horizon
#print axioms sadic_wilson_bridge
#print axioms diagThread_tendsto
#print axioms diagThread_range_eq_values
#print axioms reserve_cauchy_iff_threads
#print axioms wilson_from_exact_quiet
#print axioms tileworld_exact_core
#print axioms tileworld_to_joint_existence
#print axioms tableTail_exact
#print axioms tableQuiet_iff_quiet
#print axioms wilson_from_table_quiet
#print axioms realization_from_scalar_readings
#print axioms survival_reserve_discharges
#print axioms exact_survival_to_joint_existence
#print axioms sheetTower_to_wilson_reserve

end
end Foundations.Logic.Survival.ExactWilson

import ChallengeSpec
import YM.Gauge.MatrixGroup

/-!
# Our Wilson family

The first component of `YangMills.JointExistence`: a Wilson family for every gauge group,
together with `WilsonRegularity`. Built only from OAI's public specification (`PublicWilson`)
and the matrix-group basics, not from their construction.

* lattices: period `2p + 2` (even, so every lattice is reflection symmetric), denominator `N + 2`;
* coupling schedule `β N p = slope * log (N + 2)`, so `β / log (mesh⁻¹) = slope` exactly;
* tokens: plaquette directions, read as the trace of the plaquette holonomy. These are
  continuous, gauge invariant, and supported on a four-site stencil.

The token set is the seed of the field coverage later; it can be enlarged without touching
the regularity proof's structure.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter

noncomputable section

/-- A public gauge group as a matrix gauge group. -/
def gaugeCore (g : GaugeGroup) : YM.Gauge := ⟨g.n, g.image, g.imageClosed⟩

/-- The trace of the plaquette holonomy in the plane `d` at the site `x`. -/
def plaqTrace {g : GaugeGroup} {l : ℕ+} (d : Directions) (x : Site l)
    (U : Configuration g l) : ℂ :=
  ((plaquette U x d.val.1 d.val.2 : g.image) : UnitaryRepresentation g.n).val.trace

/-- Our Wilson family, with coupling slope `slope`. -/
def ravelWilsonFamily (g : GaugeGroup) (slope : ℝ) : WilsonFamily g where
  period p := ⟨2 * p + 2, by omega⟩
  denominator N := ⟨N + 2, by omega⟩
  periodStrict := fun a b h => by simp only [PNat.mk_coe]; omega
  denominatorStrict := fun a b h => by simpa using h
  beta N _ := slope * Real.log ((N : ℝ) + 2)
  haar := (gaugeCore g).probHaar
  probability := inferInstanceAs (IsProbabilityMeasure (gaugeCore g).probHaar)
  invariantHaar := inferInstanceAs (gaugeCore g).probHaar.IsHaarMeasure
  Token := Directions
  insertion _ _ d x U := plaqTrace d x U

/-- The coupling schedule runs at exactly the chosen slope. -/
theorem ravelWilsonFamily_running (g : GaugeGroup) {slope : ℝ} (hs : 0 < slope) :
    ∃ s : ℝ, 0 < s ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |(ravelWilsonFamily g slope).beta N p /
        Real.log ((ravelWilsonFamily g slope).mesh N)⁻¹ - s| < ε := by
  refine ⟨slope, hs, fun ε hε => Eventually.of_forall fun N p => ?_⟩
  have hlog : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by have := N.cast_nonneg (α := ℝ); linarith)
  have hmesh : ((ravelWilsonFamily g slope).mesh N)⁻¹ = (N : ℝ) + 2 := by
    simp [WilsonFamily.mesh, ravelWilsonFamily]
  rw [hmesh]
  change |slope * Real.log ((N : ℝ) + 2) / Real.log ((N : ℝ) + 2) - slope| < ε
  rw [mul_div_assoc, div_self hlog.ne', mul_one, sub_self, abs_zero]
  exact hε

/-- Plaquette traces are continuous in the configuration. -/
theorem plaqTrace_continuous {g : GaugeGroup} {l : ℕ+} (d : Directions) (x : Site l) :
    Continuous (plaqTrace (g := g) d x) := by
  unfold plaqTrace plaquette
  have hv : ∀ e : Site l × Axis, Continuous fun U : Configuration g l => U e :=
    fun e => continuous_apply e
  have hm : Continuous fun A : g.image => ((A : UnitaryRepresentation g.n)).val :=
    continuous_subtype_val.comp continuous_subtype_val
  refine Continuous.matrix_trace (hm.comp ?_)
  fun_prop

/-- Plaquette traces are gauge invariant: the holonomy is conjugated by the gauge
transformation at its base point, and the trace is conjugation invariant. -/
theorem plaqTrace_invariant {g : GaugeGroup} {l : ℕ+} (d : Directions) (x : Site l)
    (t : Site l → g.image) (U : Configuration g l) :
    plaqTrace d x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = plaqTrace d x U := by
  obtain ⟨⟨i, j⟩, _⟩ := d
  have hc : x + Pi.single i 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single i 1 :=
    add_right_comm _ _ _
  have hP : plaquette (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) x i j =
      t x * plaquette U x i j * (t x)⁻¹ := by
    simp only [plaquette]
    rw [hc]
    group
  unfold plaqTrace
  simp only
  rw [hP]
  set a : UnitaryRepresentation g.n := ((t x : g.image) : UnitaryRepresentation g.n)
  set q : UnitaryRepresentation g.n := ((plaquette U x i j : g.image) : UnitaryRepresentation g.n)
  have hcoe : ((t x * plaquette U x i j * (t x)⁻¹ : g.image) : UnitaryRepresentation g.n) =
      a * q * a⁻¹ := by
    simp [a, q]
  have hinv : (a⁻¹).val * a.val = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel a)
    simpa using this
  rw [hcoe]
  change (a.val * q.val * (a⁻¹).val).trace = q.val.trace
  rw [Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]

private lemma cast_single {L : ℕ} (i : Axis) :
    (fun k => (((Pi.single i (1 : ℤ) : Axis → ℤ) k : ℤ) : ZMod L)) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Pi.single_apply, h]

/-- The four-site stencil of a plaquette in the plane `(i, j)`. -/
def plaqStencil (d : Directions) : Finset (Axis → ℤ) :=
  {0, Pi.single d.val.1 1, Pi.single d.val.2 1, Pi.single d.val.1 1 + Pi.single d.val.2 1}

/-- Plaquette traces only read the edges inside their stencil. -/
theorem plaqTrace_local {g : GaugeGroup} {l : ℕ+} (d : Directions) (x : Site l)
    (U V : Configuration g l)
    (h : ∀ e : Site l × Axis,
      e.1 ∈ (plaqStencil d).image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      e.1 + Pi.single e.2 1 ∈ (plaqStencil d).image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      U e = V e) :
    plaqTrace d x U = plaqTrace d x V := by
  obtain ⟨⟨i, j⟩, hij⟩ := d
  set S := (plaqStencil ⟨(i, j), hij⟩).image (fun z => (fun k => (z k : ZMod l.val)) + x)
  have m0 : x ∈ S := Finset.mem_image.mpr ⟨0, by simp [plaqStencil], by funext k; simp⟩
  have mi : x + Pi.single i 1 ∈ S := Finset.mem_image.mpr ⟨Pi.single i 1, by simp [plaqStencil],
    by rw [cast_single]; exact add_comm _ _⟩
  have mj : x + Pi.single j 1 ∈ S := Finset.mem_image.mpr ⟨Pi.single j 1, by simp [plaqStencil],
    by rw [cast_single]; exact add_comm _ _⟩
  have hij' : (fun k => (((Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Axis → ℤ) k : ℤ) : ZMod l.val)) =
      Pi.single i 1 + Pi.single j 1 := by
    funext k
    have hi := congrFun (cast_single (L := l.val) i) k
    have hj := congrFun (cast_single (L := l.val) j) k
    simp only [Pi.add_apply, Int.cast_add, hi, hj]
  have mij : x + Pi.single i 1 + Pi.single j 1 ∈ S :=
    Finset.mem_image.mpr ⟨Pi.single i 1 + Pi.single j 1, by simp [plaqStencil],
      by rw [hij']; abel⟩
  have mji : x + Pi.single j 1 + Pi.single i 1 ∈ S := by
    rw [add_right_comm]; exact mij
  have e1 := h (x, i) m0 mi
  have e2 := h (x + Pi.single i 1, j) mi mij
  have e3 := h (x + Pi.single j 1, i) mj mji
  have e4 := h (x, j) m0 mj
  unfold plaqTrace plaquette
  simp only at e1 e2 e3 e4 ⊢
  rw [e1, e2, e3, e4]

/-- **Our Wilson family is regular.** -/
theorem ravelWilsonFamily_regular (g : GaugeGroup) {slope : ℝ} (hs : 0 < slope) :
    WilsonRegularity (ravelWilsonFamily g slope) where
  running := ravelWilsonFamily_running g hs
  continuous _ _ v x := plaqTrace_continuous v x
  invariant _ _ v x t U := plaqTrace_invariant v x t U
  localSupport v := ⟨plaqStencil v, fun _ _ x U V h => plaqTrace_local v x U V h⟩

end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravelWilsonFamily_regular

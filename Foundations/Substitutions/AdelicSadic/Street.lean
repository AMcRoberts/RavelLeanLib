/- Ravel Project, various models
Prisms over the adelic subtiles, normalized on a fundamental cube.
The half-open conventions follow Dan Rust and Claude. -/
import Foundations.Substitutions.AdelicSadic.Tiling
namespace PisotSpec.AdelicSadic
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d}
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ
local notation "law" => adelicVolume F.mat F.nonsingular


omit [NeZero d] in
theorem internal_sc (M : Matrix (Fin d) (Fin d) ℤ) (det : M.det ≠ 0) :
    SecondCountableTopology (Internal M) := by
  have c (n) : Countable (Residue M n) := by
    have : Finite (Residue M n) := Nat.finite_of_card_ne_zero
      (by rw [residue_card M det]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr det))
    infer_instance
  have sc (n) : SecondCountableTopology (Residue M n) := by have := c n; infer_instance
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

namespace SadicGeomContext
variable (ctx : SadicGeomContext d F)

def street (s : Set (E)) (a : ℝ) :=
  {x : E | -a < psiR ctx.v x.1 ∧ psiR ctx.v x.1 ≤ 0 ∧ ctx.phase x ∈ s}

theorem street_meas {s : Set (E)} (hs : MeasurableSet s) (a : ℝ) :
    MeasurableSet (ctx.street s a) := by
  have p : Measurable ctx.phase :=
    ((ctx.proj_continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable (fun x : E => psiR ctx.v x.1) := ctx.psiR_continuous.measurable.comp measurable_fst
  exact (measurableSet_lt measurable_const h).inter
    ((measurableSet_le h measurable_const).inter (hs.preimage p))

lemma level_null {s : Set (Ambient F.mat)} (hs : MeasurableSet s) (hfin : (law) (ctx.prism s 0 1) ≠ ⊤) (c : ℝ) :
    (law) { w : Ambient F.mat | psiR ctx.v w.1 = c ∧ ctx.phase w ∈ s } = 0 := by
  set V := (law) (ctx.prism s 0 1)
  set X := (law) { w : Ambient F.mat | psiR ctx.v w.1 = c ∧ ctx.phase w ∈ s }
  have hle : ∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal ε * V := fun ε hε => by
    rw [show ENNReal.ofReal ε = ENNReal.ofReal ((c + ε) - c) by ring_nf, ← ctx.prism_scale hs c (c + ε)]
    refine measure_mono fun w hw => ?_
    obtain ⟨h1, h2⟩ := hw
    exact ⟨h1.ge, by rw [h1]; linarith, h2⟩
  have hXfin : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hle 1 one_pos)
  have hreal : ∀ ε : ℝ, 0 < ε → X.toReal ≤ ε * V.toReal := fun ε hε => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hle ε hε)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at this
  have hX0 : X.toReal ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    have h := hreal (X.toReal / (2 * (V.toReal + 1))) (by positivity)
    have : X.toReal / (2 * (V.toReal + 1)) * V.toReal < X.toReal := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := (ENNReal.toReal_eq_zero_iff X).mp (le_antisymm hX0 ENNReal.toReal_nonneg)
  exact this.resolve_right hXfin
lemma street_volume {s : Set (Ambient F.mat)} (hs : MeasurableSet s) (hfin : (law) (ctx.prism s 0 1) ≠ ⊤) (a : ℝ) :
    (law) (ctx.street s a) = ENNReal.ofReal a * (law) (ctx.prism s 0 1) := by
  have hae : ctx.street s a =ᵐ[(law)] ctx.prism s (-a) 0 := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hs hfin 0)
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm h2 ?_, h3⟩
      by_contra hlt; push Not at hlt
      exact h4 ⟨h1.le, hlt, h3⟩
    · refine measure_mono_null (fun w hw => ?_) (ctx.level_null hs hfin (-a))
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
      refine ⟨le_antisymm ?_ h1, h3⟩
      by_contra hlt; push Not at hlt
      exact h4 ⟨hlt, h2.le, h3⟩
  rw [measure_congr hae, ctx.prism_scale hs, sub_neg_eq_add, zero_add]

def streetTile (σ : ℕ → F.ι) (i : Fin d) := ctx.street (ctx.subtile σ i) (ctx.v i)

theorem streetTile_meas (σ : ℕ → F.ι) (i : Fin d) : MeasurableSet (ctx.streetTile σ i) := by
  have := internal_sc F.mat F.nonsingular
  exact ctx.street_meas (ctx.compact_subtile σ i).measurableSet _

def lat (F : Family d) (p : Z) : Ambient F.mat := (fun i => (p i : ℝ),diagonal F.mat p)

theorem street_cover (σ : ℕ → F.ι) (x : E) (p : Z) (i : Fin d) :
    x - lat F p ∈ ctx.streetTile σ i ↔ ctx.coversAt σ (psiR ctx.v x.1) (ctx.phase x) (p,i) := by
  have e : ctx.phase (x-lat F p) = ctx.phase x - ctx.liftAddress p := by
    rw [sub_eq_neg_add]; exact ctx.phase_lattice p x
  have h : psiR ctx.v (x - lat F p).1 = psiR ctx.v x.1 - psi ctx.v p := psiR_sub _ _ _
  change (-ctx.v i < psiR ctx.v (x-lat F p).1 ∧ psiR ctx.v (x-lat F p).1 ≤ 0 ∧
    ctx.phase (x-lat F p) ∈ ctx.subtile σ i) ↔
    Gamma ctx.v (psiR ctx.v x.1) p i ∧ ctx.phase x - ctx.liftAddress p ∈ ctx.subtile σ i
  rw [e,h,Gamma]
  constructor
  · rintro ⟨l,r,t⟩; exact ⟨⟨by linarith,by linarith⟩,t⟩
  · rintro ⟨⟨l,r⟩,t⟩; exact ⟨by linarith,by linarith,t⟩

def cube (F : Family d) : Set (Ambient F.mat) :=
  Set.univ.pi (fun _ => Set.Ico (0:ℝ) 1) ×ˢ Set.univ

omit [NeZero d] in
theorem cube_meas (F : Family d) : MeasurableSet (cube F) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).prod MeasurableSet.univ

omit [NeZero d] in
theorem cube_mass (F : Family d) : adelicVolume F.mat F.nonsingular (cube F) = 1 := by
  rw [adelicVolume,cube,Measure.prod_prod,volume_pi_pi]
  simp [Real.volume_Ico]

omit [NeZero d] in
theorem cube_spec (y : E) (p : Z) :
    lat F p + y ∈ cube F ↔ p = fun i => -⌊y.1 i⌋ := by
  constructor
  · intro h
    funext i
    obtain ⟨l,r⟩ := h.1 i (Set.mem_univ _)
    change 0 ≤ (p i : ℝ) + y.1 i at l
    change (p i : ℝ) + y.1 i < 1 at r
    have z := Int.floor_eq_iff.mpr (show ((-p i : ℤ):ℝ) ≤ y.1 i ∧
        y.1 i < ((-p i : ℤ):ℝ) + 1 by push_cast; constructor <;> linarith)
    simp [z]
  · rintro rfl
    refine ⟨fun i _ => ?_,Set.mem_univ _⟩
    change ((-⌊y.1 i⌋ : ℤ):ℝ) + y.1 i ∈ Set.Ico (0:ℝ) 1
    rw [Int.cast_neg,neg_add_eq_sub]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
end SadicGeomContext
end
end PisotSpec.AdelicSadic

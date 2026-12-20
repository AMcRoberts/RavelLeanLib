import Foundations.Substitutions.WilsonTick.RavelCloverNativeFinitePassage

/-! # Identifying the selected axis from the very same history as the word rows

The first observation stays at a strictly positive time while the second
approaches zero. Their sum therefore accumulates inside the holomorphic
domain. No uniqueness statement at its boundary is used.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut

def probes (n : ℕ) : Times := ⟨radius n/2,half_pos (radius_positive n)⟩
def sampleTime (n : ℕ) := (probes n).val+(probes 0).val
theorem sampleTime_pos (n : ℕ) : 0 < sampleTime n :=
  add_pos (probes n).property (probes 0).property

def point (n : ℕ) : ℂ := sampleTime n
def center : ℂ := (probes 0).val

theorem points_tend : Tendsto point atTop (𝓝[≠] center) := by
  have z := (radius_small.div_const 2).add_const (probes 0).val
  rw [zero_div,zero_add] at z
  refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto _).comp z,?_⟩
  refine Eventually.of_forall fun n => ?_
  change point n ≠ center
  exact Complex.ofReal_injective.ne (ne_of_gt (lt_add_of_pos_left _
    (show 0 < (probes n).val from (probes n).property)))

def ray (z : ℂ) : Hierarchy.OPEComplexTimes 2 :=
  ![-(z/2)*Complex.I,(z/2)*Complex.I]

def rightHalf := {z : ℂ | 0 < z.re}

theorem ray_diff : DifferentiableOn ℂ ray rightHalf := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i <;> simp [ray] <;> fun_prop

theorem ray_inside : MapsTo ray rightHalf (Hierarchy.orderedTube 2) := by
  intro z hz i j lt
  have a : i = 0 := by omega
  have b : j = 1 := by omega
  subst i j
  change 0 < z.re at hz
  change (-(z/2)*Complex.I).im < ((z/2)*Complex.I).im
  simp
  linarith

theorem uniqueness {f h : ℂ → ℂ} (a : DifferentiableOn ℂ f rightHalf)
    (b : DifferentiableOn ℂ h rightHalf) (e : ∀ n, f (point n) = h (point n)) :
    EqOn f h rightHalf := by
  have op : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  have mem : center ∈ rightHalf := by
    unfold center rightHalf
    simp only [mem_ofPred_eq,Complex.ofReal_re]
    exact (probes 0).property
  apply (a.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq (b.analyticOnNhd op)
    (convex_halfSpace_re_gt 0).isPreconnected mem
  by_contra bad
  obtain ⟨n,h⟩ := (points_tend.eventually (not_frequently.mp bad)).exists
  exact h (e n)

theorem ray_times (r : ℝ) :
    Hierarchy.imaginaryTimes (Hierarchy.timePair r) = ray r := by
  funext i
  fin_cases i
  · change ((-(r/2):ℝ):ℂ)*Complex.I = -((r:ℂ)/2)*Complex.I
    push_cast
    rfl
  change ((r/2:ℝ):ℂ)*Complex.I = ((r:ℂ)/2)*Complex.I
  push_cast
  rfl

theorem ray_space (r : ℝ) :
    Hierarchy.spatialPoints (Hierarchy.timePair r) = 0 := by
  funext i
  ext j
  fin_cases j <;> rfl

variable {S : Row g slope m o hm F}
  {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {T : Hierarchy (model g slope m hm)} {c : ℝ}

/-- Only sampled selected-phase correlations are used for the axial
identification. The unselected all-word condition is kept separate. -/
structure Samples (C : Coupled probes A W S row base rows)
    (T : Hierarchy (model g slope m hm)) (c : ℝ) : Prop where
  mixture : ∀ n (v : Fin n → Bands.Token), ∀ᵐ x : Points n,
    x ∈ WilsonFamily.separated n →
      (∫ i, T.correlation (some i) (T.project ∘ v) x ∂T.phaseMeasure) =
        Bands.Wordwise.extend S.answers v x
  one : ∀ n space, T.continuation (traceTags T 1) (fun _ => point n) space = 0
  pair : ∀ n, T.traceTwo (sampleTime n) =
    (c:ℂ)^2 * (History.decode C.law (2*n+1) 1 : ℂ)

theorem singleton_extend (h : T.Reconstructed)
    (z : ∀ n space, T.continuation (traceTags T 1) (fun _ => point n) space = 0) :
    ∀ u space, T.continuation (traceTags T 1) u space = 0 := by
  intro u space
  let f := fun v : ℂ => T.continuation (traceTags T 1) (fun _ => v) space
  have d : DifferentiableOn ℂ f univ := by
    apply (h.analytic (traceTags T 1) space).comp (f := fun v : ℂ => fun _ : Fin 1 => v)
    · exact differentiableOn_pi.mpr fun _ => differentiableOn_id
    intro v _ i j lt
    omega
  have a : EqOn f (fun _ => (0:ℂ)) univ := by
    apply (d.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const isPreconnected_univ (mem_univ center)
    by_contra bad
    obtain ⟨n,ne⟩ := (points_tend.eventually (not_frequently.mp bad)).exists
    exact ne (z n space)
  have k := a (mem_univ (u 0))
  exact (show (fun _ : Fin 1 => u 0) = u by funext i; rw [Subsingleton.elim i 0]) ▸ k

theorem identifies (C : Coupled probes A W S row base rows)
    (h : T.Reconstructed) (e : Samples C T c) : Identifies T S.answers S.spectrum c := by
  refine ⟨e.mixture,singleton_extend h e.one,?_⟩
  obtain ⟨cut,_,_,_,read,_,analytic,tube,_⟩ := S.pair.spectral
  let f := fun z => T.continuation (traceTags T 2) (ray z) 0
  let b := fun z => (c:ℂ)^2 * timeTube S.spectrum (ray z)
  have df : DifferentiableOn ℂ f rightHalf :=
    (h.analytic (traceTags T 2) 0).comp ray_diff ray_inside
  have db : DifferentiableOn ℂ b rightHalf :=
    (analytic.comp ray_diff ray_inside).const_mul _
  have eq (n : ℕ) : f (point n) = b (point n) := by
    let r := sampleTime n
    have rp := sampleTime_pos n
    have order : StrictMono (fun i => YangMills.time ((Hierarchy.timePair r).ofLp i)) := by
      intro i j lt
      have a : i = 0 := by omega
      have b : j = 1 := by omega
      subst i j
      change -(sampleTime n/2) < sampleTime n/2
      linarith
    have y := h.root (traceTags T 2) (Hierarchy.timePair r) order
    rw [ray_times,ray_space] at y
    have gram : History.decode C.law (2*n+1) 1 = S.timeRead r := C.gram n 0
    change T.continuation (traceTags T 2) (ray r) 0 = (c:ℂ)^2 * timeTube S.spectrum (ray r)
    rw [y]
    change T.traceTwo r = _
    have q : ray r = ![-((r/2:ℝ):ℂ)*Complex.I,((r/2:ℝ):ℂ)*Complex.I] := by
      unfold ray
      push_cast
      rfl
    rw [q,tube _ _ (half_pos rp) (half_pos rp),traceState_gram,add_halves]
    exact (e.pair n).trans (by rw [gram,read _ rp])
  intro r rp
  have q := uniqueness df db eq (show (r:ℂ) ∈ rightHalf by simpa [rightHalf] using rp)
  rw [ray_times,ray_space]
  unfold f b ray at q
  push_cast
  exact q

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.identifies


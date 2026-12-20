import Foundations.Substitutions.WilsonTick.RavelTransferPositivity
import Foundations.Substitutions.WilsonTick.RavelTraceSandwich

/-!
# The trace-law target for our Wilson family

The trace field in the constructive Wilson family uses one centered lattice
insertion. The same native observable supplies its finite moments and the
trace-law target in the existence construction.

`RavelTraceLaw g slope`: for a renormalization `Z N`, the connected two-point function of the
time-symmetric slice energy `symE` at physical time separation `R` (odd lattice separations
`2k+1`, `(2k+1)/(N+2) → R`) has a mesh limit at each volume, then a volume limit `G R`, and
`R^8 (log R⁻¹)^2 · G R → 3 · dim g / π^4`.

Proved here, from reflection positivity (`RavelTransferPositivity`):
* `ravel_trace_positive`: the lattice two-point function is nonnegative;
* `ravel_trace_antitone`: it is nonincreasing in the separation on the half lattice;
* `ravelTraceLaw_of_limits`: the target follows from the mesh and volume limits together with
  the law along ONE sequence of scales `r i → 0`, `r (i+1) / r i → 1`.

What remains is the analytic core: existence of the limits `Gp`, `G` and the scale law.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology

noncomputable section

variable {g : GaugeGroup}

variable (g) in
/-- The lattice of our family at mesh index `N` and volume index `p`. -/
abbrev ravelLattice (slope : ℝ) (N p : ℕ) : ℕ+ :=
  (ravelWilsonFamily g slope).period p * (ravelWilsonFamily g slope).denominator N

variable (g) in
/-- Connected slice two-point function of our family at lattice time separation `n`. -/
def ravelTwoPoint (slope : ℝ) (N p n : ℕ) : ℝ :=
  sliceF (wilsonLaw g (ravelLattice g slope N p) ((ravelWilsonFamily g slope).beta N p)
    (ravelWilsonFamily g slope).haar) n

/-- The source trace insertion uses the same Wilson law as the original
tokens, with centering at that mesh and volume. -/
def ravelTraceInsertion (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) : ℂ :=
  (Z N * (symE x U -
    sliceMean (wilsonLaw g (ravelLattice g slope N p) ((ravelWilsonFamily g slope).beta N p)
      (ravelWilsonFamily g slope).haar)) : ℝ)

/-- Tokens for plaquette linear combinations, the renormalized trace, and
the zero insertion in each degree of the public hierarchy. -/
inductive RavelTraceToken
  | plaquette (coeff : Directions → ℂ)
  | trace (coeff : ℂ)
  | zeroInDegree (degree : ℕ)

variable (g) in
/-- Extend the original Wilson family by the renormalized trace insertion. -/
def ravelTraceWilsonFamily (slope : ℝ) (Z : ℕ → ℝ) : WilsonFamily g :=
  { ravelWilsonFamily g slope with
    Token := RavelTraceToken
    insertion := fun N p v x U => match v with
      | .plaquette c => ∑ d, c d * plaqTrace d x U
      | .trace c => c * ravelTraceInsertion slope Z N p x U
      | .zeroInDegree _ => 0 }

/-- The public coverage condition rules out finite token types. Even an
identically zero field family has a distinct zero tag at each degree. -/
theorem finiteWilsonTokens_no_reconstruction (C : WilsonFamily g) [Finite C.Token]
    (T : Hierarchy C) : ¬ T.Reconstructed := by
  intro h
  let : Finite T.Tag := Finite.of_surjective T.project h.represents
  have : Finite ℕ := Finite.of_injective (fun d : ℕ => (⟨d, 0⟩ : T.Tag)) (by
    intro i j hij
    exact congrArg Sigma.fst hij)
  exact not_finite ℕ

private def traceStencil : Finset (Axis → ℤ) :=
  Finset.univ.biUnion fun d : Directions =>
    plaqStencil d ∪ (plaqStencil d).image (fun z => z - Pi.single timeAxis 1)

private theorem traceStencil_contains {l : ℕ+} (x : Site l) (d : Directions)
    (b : Bool) :
    (plaqStencil d).image (fun z => (fun k => (z k : ZMod l.val)) +
      (if b then x - eT l else x)) ⊆
    traceStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
  have ins {w : Axis → ℤ} (hw : w ∈ plaqStencil d ∪
      (plaqStencil d).image (fun a => a - Pi.single timeAxis 1)) : w ∈ traceStencil :=
    Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hw⟩
  cases b
  · exact Finset.mem_image.mpr ⟨z, ins (Finset.mem_union_left _ hz), rfl⟩
  · refine Finset.mem_image.mpr
      ⟨z - Pi.single timeAxis 1, ins (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)), ?_⟩
    funext k
    change ((z k - (Pi.single timeAxis (1 : ℤ) : Axis → ℤ) k : ℤ) : ZMod l.val) + x k =
      (z k : ZMod l.val) + (x k - (Pi.single timeAxis (1 : ZMod l.val) : Site l) k)
    by_cases hk : k = timeAxis
    · subst k
      simp only [Int.cast_sub, Pi.single_eq_same, Int.cast_one]
      abel
    · simp [hk]

private theorem symE_trace_local {l : ℕ+} (x : Site l) (U V : Configuration g l)
    (h : ∀ e : Site l × Axis,
      e.1 ∈ traceStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
      e.1 + Pi.single e.2 1 ∈ traceStencil.image (fun z => (fun k => (z k : ZMod l.val)) + x) →
        U e = V e) : symE x U = symE x V := by
  have each (d : Directions) (b : Bool) :
      plaqTrace d (if b then x - eT l else x) U =
        plaqTrace d (if b then x - eT l else x) V :=
    plaqTrace_local d _ U V fun e h₁ h₂ =>
      h e (traceStencil_contains x d b h₁) (traceStencil_contains x d b h₂)
  have eqE (d : Directions) (b : Bool) :
      plaqEnergy (if b then x - eT l else x) d U =
        plaqEnergy (if b then x - eT l else x) d V := by
    change 1 - (plaqTrace d _ U).re / _ = 1 - (plaqTrace d _ V).re / _
    rw [each d b]
  have h₀ (d : Directions) : plaqEnergy x d U = plaqEnergy x d V := eqE d false
  have h₁ (d : Directions) : plaqEnergy (x - eT l) d U = plaqEnergy (x - eT l) d V := eqE d true
  simp only [symE, spatialE, temporalE, h₀, h₁]

private theorem symE_trace_invariant {l : ℕ+} (x : Site l) (t : Site l → g.image)
    (U : Configuration g l) :
    symE x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = symE x U := by
  have each (y : Site l) (d : Directions) :
      plaqEnergy y d (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = plaqEnergy y d U := by
    change 1 - (plaqTrace d y _).re / _ = 1 - (plaqTrace d y U).re / _
    rw [plaqTrace_invariant]
  simp only [symE, spatialE, temporalE, each]

/-- The trace field uses a fixed stencil. Its renormalization and its centering
can depend on the regulator without affecting the Wilson regularity proof. -/
theorem ravelTraceWilsonFamily_regular {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    WilsonRegularity (ravelTraceWilsonFamily g slope Z) where
  running := ravelWilsonFamily_running g hs
  continuous N p v x := by
    cases v with
    | plaquette c =>
      change Continuous (fun U => ∑ d, c d * plaqTrace d x U)
      exact continuous_finsetSum Finset.univ fun d _ => (plaqTrace_continuous d x).const_mul (c d)
    | trace c =>
      exact (Complex.continuous_ofReal.comp
        ((symE_continuous x).sub continuous_const |>.const_mul _)).const_mul c
    | zeroInDegree _ => exact continuous_const
  invariant N p v x t U := by
    cases v with
    | plaquette c =>
      change (∑ d, c d * plaqTrace d x _) = ∑ d, c d * plaqTrace d x U
      exact Finset.sum_congr rfl fun d _ => congrArg (c d * ·) (plaqTrace_invariant d x t U)
    | trace c =>
      change c * ravelTraceInsertion slope Z N p x _ = c * ravelTraceInsertion slope Z N p x U
      let V : Configuration g (ravelLattice g slope N p) :=
        fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹
      have hV : symE x V = symE x U := symE_trace_invariant x t U
      let m := sliceMean (wilsonLaw g (ravelLattice g slope N p)
        ((ravelWilsonFamily g slope).beta N p) (ravelWilsonFamily g slope).haar)
      exact congrArg (fun a : ℝ => c * Complex.ofReal (Z N * (a - m))) hV
    | zeroInDegree _ => rfl
  localSupport v := by
    cases v with
    | plaquette c =>
      refine ⟨traceStencil, fun N p x U V h => ?_⟩
      change (∑ d, c d * plaqTrace d x U) = ∑ d, c d * plaqTrace d x V
      refine Finset.sum_congr rfl fun d _ => congrArg (c d * ·) (plaqTrace_local d x U V ?_)
      exact fun e h₁ h₂ => h e (traceStencil_contains x d false h₁)
        (traceStencil_contains x d false h₂)
    | trace c =>
      refine ⟨traceStencil, fun N p x U V h => ?_⟩
      change c * ravelTraceInsertion slope Z N p x U = c * ravelTraceInsertion slope Z N p x V
      unfold ravelTraceInsertion
      rw [symE_trace_local (l := ravelLattice g slope N p) x U V h]
    | zeroInDegree _ => exact ⟨∅, fun _ _ _ _ _ _ => rfl⟩

/-- The new family's finite two-point function reads the existing native
Wilson covariance with exactly the squared trace normalization. -/
theorem ravelTraceWilsonFamily_two_point (slope : ℝ) (Z : ℕ → ℝ) (N p n : ℕ) :
    (ravelTraceWilsonFamily g slope Z).finiteMoment N p (fun _ : Fin 2 => RavelTraceToken.trace 1)
      ![(0 : Site (ravelLattice g slope N p)), tsite (ravelLattice g slope N p) n] =
      ((Z N ^ 2 * ravelTwoPoint g slope N p n : ℝ) : ℂ) := by
  let μ := wilsonLaw g (ravelLattice g slope N p) ((ravelWilsonFamily g slope).beta N p)
    (ravelWilsonFamily g slope).haar
  let y := tsite (ravelLattice g slope N p) n
  show (∫ U, ∏ i : Fin 2, (1 : ℂ) * ravelTraceInsertion slope Z N p (![0, y] i) U ∂μ) = _
  simp only [one_mul, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h (U : Configuration g (ravelLattice g slope N p)) :
      ravelTraceInsertion slope Z N p 0 U * ravelTraceInsertion slope Z N p y U =
        ((Z N ^ 2 * ((symE 0 U - sliceMean μ) * (symE y U - sliceMean μ)) : ℝ) : ℂ) := by
    simp only [ravelTraceInsertion, μ, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [h]
  let f : Configuration g (ravelLattice g slope N p) → ℝ :=
    fun U => Z N ^ 2 * ((symE 0 U - sliceMean μ) * (symE y U - sliceMean μ))
  change (∫ U, Complex.ofReal (f U) ∂μ) = _
  rw [integral_complex_ofReal (f := f)]
  congr 1
  unfold f
  rw [integral_const_mul]
  rfl

/-- Finite-volume centering is exact at every insertion site. -/
theorem ravelTraceInsertion_integral_zero (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (x : Site (ravelLattice g slope N p)) :
    (∫ U, ravelTraceInsertion slope Z N p x U
      ∂wilsonLaw g (ravelLattice g slope N p) ((ravelWilsonFamily g slope).beta N p)
        (ravelWilsonFamily g slope).haar) = 0 := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  let f : Configuration g (ravelLattice g slope N p) → ℝ :=
    fun U => Z N * (symE x U - sliceMean μ)
  change (∫ U, Complex.ofReal (f U) ∂μ) = 0
  rw [integral_complex_ofReal (f := f)]
  have hi : Integrable (symE x) μ :=
    (symE_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold f
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const]
  have hmean : ∫ U, symE x U ∂μ = sliceMean μ := sliceMean_eq C.haar x
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  simp [hmean, MeasureTheory.Measure.real]

/-- The mesh limit at volume `p` exists and equals `Gp p R`. -/
def MeshLimits (slope : ℝ) (Z : ℕ → ℝ) (Gp : ℕ → ℝ → ℝ) : Prop :=
  ∀ (p : ℕ) (R : ℝ), 0 < R → R < (p : ℝ) + 1 → ∀ k : ℕ → ℕ,
    Tendsto (fun N => ((2 * k N + 1 : ℕ) : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 R) →
    Tendsto (fun N => Z N ^ 2 * ravelTwoPoint g slope N p (2 * k N + 1)) atTop (𝓝 (Gp p R))

/-- The volume limit exists and equals `G R`. -/
def VolumeLimits (Gp : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ R, 0 < R → Tendsto (fun p => Gp p R) atTop (𝓝 (G R))

variable (g) in
/-- **The trace-law target.** -/
def RavelTraceLaw (slope : ℝ) : Prop :=
  ∃ (Z : ℕ → ℝ) (Gp : ℕ → ℝ → ℝ) (G : ℝ → ℝ), MeshLimits (g := g) slope Z Gp ∧ VolumeLimits Gp G ∧
    Tendsto (fun R => zoomWeight R * G R) (𝓝[>] 0)
      (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4))

/-! ## Lattice positivity and monotonicity, from reflection positivity -/

theorem ravel_h_ge (N p : ℕ) : 2 ≤ (p + 1) * (N + 2) := by nlinarith

theorem ravel_beta_nonneg {slope : ℝ} (hs : 0 ≤ slope) (N p : ℕ) :
    0 ≤ (ravelWilsonFamily g slope).beta N p := by
  show 0 ≤ slope * Real.log ((N : ℝ) + 2)
  exact mul_nonneg hs (Real.log_nonneg (by linarith [N.cast_nonneg (α := ℝ)]))

/-- **Lattice positivity** at odd separations. -/
theorem ravel_trace_positive {slope : ℝ} (hs : 0 ≤ slope) (N p k : ℕ) (hk : 1 ≤ k)
    (hkh : k + 2 ≤ (p + 1) * (N + 2)) : 0 ≤ ravelTwoPoint g slope N p (2 * k + 1) := by
  have := (ravelWilsonFamily g slope).probability
  have := (ravelWilsonFamily g slope).invariantHaar
  exact sliceF_odd_nonneg (ravel_lattice_even slope N p) (ravel_h_ge N p)
    (ravel_beta_nonneg hs N p) _ hk hkh

/-- **Lattice monotonicity** at odd separations on the half lattice. -/
theorem ravel_trace_antitone {slope : ℝ} (hs : 0 ≤ slope) (N p k k' : ℕ) (hk : 1 ≤ k)
    (hkk : k ≤ k') (hk' : 2 * k' + 1 ≤ (p + 1) * (N + 2)) :
    ravelTwoPoint g slope N p (2 * k' + 1) ≤ ravelTwoPoint g slope N p (2 * k + 1) := by
  have := (ravelWilsonFamily g slope).probability
  have := (ravelWilsonFamily g slope).invariantHaar
  set h := (p + 1) * (N + 2) with hdef
  have hl := ravel_lattice_even (g := g) slope N p
  have hl' : ((ravelLattice g slope N p : ℕ+) : ℕ) = 2 * h := hl
  have hh := ravel_h_ge N p
  have hβ := ravel_beta_nonneg (g := g) hs N p
  set a : ℕ → ℝ := fun j => ravelTwoPoint g slope N p (2 * j + 1)
  have step := logconvex_symm_antitone a (h - 2)
    (fun j hj1 hj2 => sliceF_odd_nonneg hl hh hβ _ hj1 (by omega))
    (fun j hj2 hjK => by
      have := sliceF_logconvex hl hh hβ (ravelWilsonFamily g slope).haar (t := j - 1) (s := j + 1)
        (by omega) (by omega) (by omega) (by omega)
      rw [show j - 1 + (j + 1) + 1 = 2 * j + 1 by omega,
        show 2 * (j - 1) + 1 = 2 * (j - 1) + 1 from rfl] at this
      exact this)
    (fun j hj1 hj2 => by
      show sliceF _ (2 * j + 1) = sliceF _ (2 * (h - 2 + 1 - j) + 1)
      rw [← sliceF_symm (β := (ravelWilsonFamily g slope).beta N p) (ravelWilsonFamily g slope).haar
        (n := 2 * j + 1) (by omega)]
      congr 1
      omega)
  -- chain the single steps
  have chain : ∀ m, k + m ≤ k' → a (k + m) ≤ a k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := step (k + m) (by omega) (by omega)
      have h2 := ih (by omega)
      rw [show k + (m + 1) = k + m + 1 by ring]
      linarith
  have := chain (k' - k) (by omega)
  rwa [show k + (k' - k) = k' by omega] at this

/-- Every finite reflection Gram matrix of the native trace insertions
is positive, with the same renormalization on every entry. -/
theorem ravel_trace_hankel_nonneg {ι : Type*} [Fintype ι] {slope : ℝ} (hs : 0 ≤ slope)
    (N p : ℕ) (t : ι → ℕ) (ht₀ : ∀ i, 1 ≤ t i)
    (ht₁ : ∀ i, t i + 2 ≤ (p + 1) * (N + 2)) (Z : ℝ) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * (Z ^ 2 * ravelTwoPoint g slope N p (t i + t j + 1)) := by
  classical
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  let l := ravelLattice g slope N p
  let h := (p + 1) * (N + 2)
  let μ := wilsonLaw g l (C.beta N p) C.haar
  let f (i : ι) : (PosLink (l := l) h → g.image) → ℝ :=
    fun X => (Z * v i) * sliceObs (h := h) μ (t i) X
  have hf (i : ι) : Continuous (f i) := (sliceObs_continuous μ (t i)).const_mul _
  let F : (PosLink (l := l) h → g.image) → ℝ := fun X => ∑ i, f i X
  have hF : Continuous F := continuous_finsetSum _ fun i _ => hf i
  have hpos := reflForm_self_nonneg (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p)
    (ravel_beta_nonneg (g := g) hs N p) C.haar hF
  change 0 ≤ reflForm μ F F at hpos
  have hint (i j : ι) : Integrable (fun U : Configuration g l =>
      f i (posPart U) * f j (mirPart U)) μ := reflForm_integrable μ (hf i) (hf j)
  have expand : reflForm μ F F = ∑ i, ∑ j, reflForm μ (f i) (f j) := by
    unfold reflForm
    change (∫ U, (∑ i, f i (posPart U)) * (∑ j, f j (mirPart U)) ∂μ) = _
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
  have entry (i j : ι) : reflForm μ (f i) (f j) =
      v i * v j * (Z ^ 2 * ravelTwoPoint g slope N p (t i + t j + 1)) := by
    have hf' : reflForm μ (f i) (f j) = ((Z * v i) * (Z * v j)) *
        reflForm μ (sliceObs (h := h) μ (t i)) (sliceObs (h := h) μ (t j)) := by
      unfold reflForm
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun U => by dsimp only [f]; ring
    rw [hf', show reflForm μ (sliceObs (h := h) μ (t i)) (sliceObs (h := h) μ (t j)) =
        ravelTwoPoint g slope N p (t i + t j + 1) from
      reflForm_slices (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p)
        C.haar (ht₀ i) (ht₁ i) (ht₀ j) (ht₁ j)]
    ring
  rwa [expand, show (∑ i, ∑ j, reflForm μ (f i) (f j)) =
      ∑ i, ∑ j, v i * v j * (Z ^ 2 * ravelTwoPoint g slope N p (t i + t j + 1)) from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => entry i j] at hpos

/-- A nonnegative sequence with decreasing forward drops has the following
interior modulus. Both factors count exact steps in the sequence. -/
private theorem trace_index_drop_of_convex (f : ℕ → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hnonneg : ∀ j, a ≤ j → j ≤ c → 0 ≤ f j)
    (hconv : ∀ j, a ≤ j → j + 2 ≤ c →
      f (j + 1) - f (j + 2) ≤ f j - f (j + 1)) :
    f b - f c ≤ ((c - b : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) * f a := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  let d (j : ℕ) := f j - f (j + 1)
  have order (i j : ℕ) (hai : a ≤ i) (hij : i ≤ j) (hj : j < c) : d j ≤ d i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih =>
      have step : d (i + k + 1) ≤ d (i + k) := hconv (i + k) (by omega) (by omega)
      exact step.trans (ih (by omega) (by omega))
  have telescope (i k : ℕ) : (∑ j ∈ Finset.range k, d (i + j)) = f i - f (i + k) := by
    have e := Finset.sum_range_sub' (fun j => f (i + j)) k
    simpa only [d, Nat.add_zero, Nat.add_assoc] using e
  have card : 0 < ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (b - a)
  have average : d b ≤ f a / ((b - a + 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ card).mpr
    calc
      _ = ∑ j ∈ Finset.range (b - a + 1), d b := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.range (b - a + 1), d (a + j) :=
        Finset.sum_le_sum fun j hj => order (a + j) b (by omega)
          (by have := Finset.mem_range.mp hj; omega) hbc
      _ = f a - f (a + (b - a + 1)) := telescope a _
      _ ≤ f a := sub_le_self _ (hnonneg _ (by omega) (by omega))
  calc
    f b - f c = ∑ j ∈ Finset.range (c - b), d (b + j) := by
      rw [telescope, Nat.add_sub_of_le hbc.le]
    _ ≤ ∑ _j ∈ Finset.range (c - b), d b :=
      Finset.sum_le_sum fun j hj => order b (b + j) hab (by omega)
        (by have := Finset.mem_range.mp hj; omega)
    _ = ((c - b : ℕ) : ℝ) * d b := by simp [nsmul_eq_mul]
    _ ≤ ((c - b : ℕ) : ℝ) * (f a / ((b - a + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left average (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Positive-time regularity of the actual Wilson trace samples. The earliest
sample pays for the change between two later odd-time samples. -/
theorem ravel_trace_index_drop_le {slope : ℝ} (hs : 0 ≤ slope)
    (N p : ℕ) (Z : ℝ) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 2 * c + 1 ≤ (p + 1) * (N + 2)) :
    Z ^ 2 * ravelTwoPoint g slope N p (2 * b + 1) -
      Z ^ 2 * ravelTwoPoint g slope N p (2 * c + 1) ≤
      ((c - b : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) *
        (Z ^ 2 * ravelTwoPoint g slope N p (2 * a + 1)) := by
  let f (j : ℕ) := Z ^ 2 * ravelTwoPoint g slope N p (2 * j + 1)
  have nonneg (j : ℕ) (hj : a ≤ j) (hjc : j ≤ c) : 0 ≤ f j :=
    mul_nonneg (sq_nonneg _) (ravel_trace_positive hs N p j (by omega) (by omega))
  have convex (j : ℕ) (hj : a ≤ j) (hjc : j + 2 ≤ c) :
      f (j + 1) - f (j + 2) ≤ f j - f (j + 1) := by
    let C := ravelWilsonFamily g slope
    have : IsProbabilityMeasure C.haar := C.probability
    have : C.haar.IsHaarMeasure := C.invariantHaar
    have hlog := sliceF_logconvex (g := g) (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p)
      (ravel_beta_nonneg (g := g) hs N p) C.haar (t := j) (s := j + 2)
        (by omega) (by omega) (by omega) (by omega)
    rw [show j + (j + 2) + 1 = 2 * (j + 1) + 1 by omega] at hlog
    change (ravelTwoPoint g slope N p (2 * (j + 1) + 1)) ^ 2 ≤
      ravelTwoPoint g slope N p (2 * j + 1) *
        ravelTwoPoint g slope N p (2 * (j + 2) + 1) at hlog
    have hlog' : f (j + 1) ^ 2 ≤ f j * f (j + 2) := by
      dsimp only [f]
      nlinarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (Z ^ 2))]
    have hsum : 0 ≤ f j + f (j + 2) := add_nonneg (nonneg j hj (by omega))
      (nonneg (j + 2) (by omega) hjc)
    have sq : (2 * f (j + 1)) ^ 2 ≤ (f j + f (j + 2)) ^ 2 := by
      nlinarith [sq_nonneg (f j - f (j + 2))]
    have := (sq_le_sq₀ (mul_nonneg (by norm_num) (nonneg (j + 1) (by omega) (by omega)))
      hsum).mp sq
    linarith
  exact trace_index_drop_of_convex f hab hbc nonneg convex

/-! ## Reduction of the target -/

/-- Odd lattice points approaching `R`: `k N = ⌊R (N+2) / 2⌋`. -/
def oddScale (R : ℝ) (N : ℕ) : ℕ := ⌊R * ((N : ℝ) + 2) / 2⌋₊

theorem oddScale_bounds {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    R * ((N : ℝ) + 2) - 1 ≤ ((2 * oddScale R N + 1 : ℕ) : ℝ) ∧
      ((2 * oddScale R N + 1 : ℕ) : ℝ) ≤ R * ((N : ℝ) + 2) + 1 := by
  have hx : 0 ≤ R * ((N : ℝ) + 2) / 2 := by positivity
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one (R * ((N : ℝ) + 2) / 2)
  unfold oddScale
  push_cast
  constructor <;> linarith

theorem oddScale_tendsto {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun N => ((2 * oddScale R N + 1 : ℕ) : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 R) := by
  have hx : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) := hx.inv_tendsto_atTop
  have hlo : Tendsto (fun N : ℕ => R - ((N : ℝ) + 2)⁻¹) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.sub hinv
  have hhi : Tendsto (fun N : ℕ => R + ((N : ℝ) + 2)⁻¹) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun N => ?_) (fun N => ?_)
  · have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    rw [le_div_iff₀ hN]
    have := (oddScale_bounds hR N).1
    rw [sub_mul, inv_mul_cancel₀ hN.ne']
    linarith
  · have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hN]
    have := (oddScale_bounds hR N).2
    rw [add_mul, inv_mul_cancel₀ hN.ne']
    linarith

/-- Eventually the odd scale is in the positive, half-lattice range. -/
theorem oddScale_eventually {R : ℝ} (hR : 0 < R) {p : ℕ} (hRp : R < (p : ℝ) + 1) :
    ∀ᶠ N in atTop, 1 ≤ oddScale R N ∧ 2 * oddScale R N + 1 ≤ (p + 1) * (N + 2) := by
  have hx : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e1 := (hx.const_mul_atTop hR).eventually_ge_atTop 2
  have e2 := (hx.const_mul_atTop (sub_pos.mpr hRp)).eventually_ge_atTop 1
  filter_upwards [e1, e2] with N h1 h2
  constructor
  · unfold oddScale
    exact Nat.le_floor (by push_cast; linarith)
  · have := (oddScale_bounds hR.le N).2
    have hc : ((2 * oddScale R N + 1 : ℕ) : ℝ) ≤ (((p + 1) * (N + 2) : ℕ) : ℝ) := by
      push_cast at this ⊢; nlinarith
    exact_mod_cast hc

theorem meshLimit_nonneg {slope : ℝ} (hs : 0 ≤ slope) {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) {p : ℕ} {R : ℝ} (hR : 0 < R)
    (hRp : R < (p : ℝ) + 1) : 0 ≤ Gp p R :=
  ge_of_tendsto (hM p R hR hRp _ (oddScale_tendsto hR.le))
    ((oddScale_eventually hR hRp).mono fun N hN => mul_nonneg (sq_nonneg _)
      (ravel_trace_positive hs N p _ hN.1 (by omega)))

theorem meshLimit_antitone {slope : ℝ} (hs : 0 ≤ slope) {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) {p : ℕ} {R R' : ℝ} (hR : 0 < R) (hRR : R ≤ R')
    (hRp : R' < (p : ℝ) + 1) : Gp p R' ≤ Gp p R := by
  have hR' : 0 < R' := hR.trans_le hRR
  refine le_of_tendsto_of_tendsto (hM p R' hR' hRp _ (oddScale_tendsto hR'.le))
    (hM p R hR (hRR.trans_lt hRp) _ (oddScale_tendsto hR.le)) ?_
  filter_upwards [oddScale_eventually hR (hRR.trans_lt hRp), oddScale_eventually hR' hRp]
    with N h1 h2
  have hmono : oddScale R N ≤ oddScale R' N := by
    unfold oddScale
    exact Nat.floor_le_floor (by gcongr)
  exact mul_le_mul_of_nonneg_left (ravel_trace_antitone hs N p _ _ h1.1 hmono h2.2) (sq_nonneg _)

/-- The full native reflection Gram inequality survives mesh removal and
the volume limit. The entries use one insertion and one normalization. -/
theorem ravel_volume_trace_hankel_nonneg_along {ι : Type*} [Fintype ι]
    {slope : ℝ} (hs : 0 ≤ slope) {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {m o : ℕ → ℕ} (hm : Tendsto m atTop atTop) (ho : Tendsto o atTop atTop)
    (hM : ∀ (p : ℕ) (R : ℝ), 0 < R → R < (p : ℝ) + 1 → ∀ k : ℕ → ℕ,
      Tendsto (fun N => ((2 * k N + 1 : ℕ) : ℝ) / ((m N : ℝ) + 2)) atTop (𝓝 R) →
      Tendsto (fun N => Z (m N) ^ 2 * ravelTwoPoint g slope (m N) p (2 * k N + 1))
        atTop (𝓝 (Gp p R)))
    (hV : ∀ R : ℝ, 0 < R → Tendsto (fun p => Gp (o p) R) atTop (𝓝 (G R)))
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i * v j * G (t i + t j) := by
  classical
  let L := ∑ i, t i
  have htL (i : ι) : t i ≤ L := Finset.single_le_sum
    (f := t) (fun j _ => (ht j).le) (Finset.mem_univ i)
  have mesh (p : ℕ) (hp : 2 * L < (p : ℝ) + 1) :
      0 ≤ ∑ i, ∑ j, v i * v j * Gp p (t i + t j) := by
    let k (i : ι) (N : ℕ) := oddScale (t i) (m N)
    let u (N : ℕ) (i : ι) := 2 * k i N + 1
    have ha (N : ℕ) : 0 < ((m N : ℝ) + 2) := by positivity
    have hu (i : ι) : Tendsto (fun N => (u N i : ℝ) / ((m N : ℝ) + 2)) atTop (𝓝 (t i)) :=
      (oddScale_tendsto (ht i).le).comp hm
    have hinv' : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hinv : Tendsto (fun N : ℕ => ((m N : ℝ) + 2)⁻¹) atTop (𝓝 0) := hinv'.comp hm
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => (ht j).le
    have incoming : ∀ᶠ N in atTop, ∀ i, u N i + 2 ≤ (p + 1) * (m N + 2) := by
      rw [Filter.eventually_all]
      intro i
      have hti : t i < (p : ℝ) + 1 := (htL i).trans_lt (by linarith)
      have hconv : Tendsto (fun N => ((u N i : ℝ) + 2) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i)) := by
        simpa only [add_div, div_eq_mul_inv (2 : ℝ), mul_zero, add_zero] using
          (hu i).add (hinv.const_mul 2)
      filter_upwards [hconv.eventually (gt_mem_nhds hti)] with N hN
      have hc := (div_lt_iff₀ (ha N)).mp hN
      exact_mod_cast hc.le
    have hentry (i j : ι) :
        Tendsto (fun N => Z (m N) ^ 2 * ravelTwoPoint g slope (m N) p (u N i + u N j + 1))
          atTop (𝓝 (Gp p (t i + t j))) := by
      let K (N : ℕ) := k i N + k j N + 1
      have he (N : ℕ) : u N i + u N j + 1 = 2 * K N + 1 := by dsimp [u, K]; omega
      have hsep : Tendsto (fun N => ((2 * K N + 1 : ℕ) : ℝ) / ((m N : ℝ) + 2))
          atTop (𝓝 (t i + t j)) := by
        have hsum := ((hu i).add (hu j)).add hinv
        rw [add_zero] at hsum
        refine hsum.congr fun N => ?_
        rw [← he]
        push_cast
        ring
      simp_rw [he]
      exact hM p _ (add_pos (ht i) (ht j)) (by linarith [htL i, htL j]) K hsep
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (hentry i j).const_mul (v i * v j))
    filter_upwards [incoming] with N hN
    exact ravel_trace_hankel_nonneg hs (m N) p (u N) (fun i => by dsimp [u]; omega) hN (Z (m N)) v
  have hvol := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (hV (t i + t j) (add_pos (ht i) (ht j))).const_mul (v i * v j)
  apply ge_of_tendsto hvol
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho).eventually_gt_atTop (2 * L)] with p hp
  change 2 * L < (o p : ℝ) at hp
  exact mesh (o p) (by linarith)

/-- The un-reindexed trace limits are a specialization of the Gram
limit for arbitrary cofinal mesh and volume indices. -/
theorem ravel_volume_trace_hankel_nonneg {ι : Type*} [Fintype ι]
    {slope : ℝ} (hs : 0 ≤ slope) {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) (hV : VolumeLimits Gp G)
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, v i * v j * G (t i + t j) :=
  ravel_volume_trace_hankel_nonneg_along hs tendsto_id tendsto_id hM hV t v ht

/-- **Reduction of the trace law.** For slope `≥ 0`, the target follows from the mesh and
volume limits and the law along one sequence of scales. Positivity and monotonicity are proved
(reflection positivity); they are not hypotheses. -/
theorem ravelTraceLaw_of_limits {slope : ℝ} (hs : 0 ≤ slope) {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ}
    {G : ℝ → ℝ} (hM : MeshLimits (g := g) slope Z Gp) (hV : VolumeLimits Gp G)
    (r : ℕ → ℝ) (hr0 : ∀ i, 0 < r i) (hdec : ∀ i, r (i + 1) ≤ r i)
    (hrlim : Tendsto r atTop (𝓝 0)) (hratio : Tendsto (fun i => r (i + 1) / r i) atTop (𝓝 1))
    (hconv : Tendsto (fun i => zoomWeight (r i) * G (r i)) atTop
      (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4))) :
    RavelTraceLaw g slope := by
  have hlarge : ∀ R : ℝ, ∀ᶠ p : ℕ in atTop, R < (p : ℝ) + 1 := fun R =>
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop R).mono fun p hp => by linarith
  have hGpos : ∀ s, 0 < s → 0 ≤ G s := fun s hs' =>
    ge_of_tendsto (hV s hs') ((hlarge s).mono fun p hp => meshLimit_nonneg hs hM hs' hp)
  have hGanti : AntitoneOn G (Set.Ioi 0) := by
    intro R hR R' _ hRR
    exact le_of_tendsto_of_tendsto (hV R' (lt_of_lt_of_le hR hRR)) (hV R hR)
      ((hlarge R').mono fun p hp => meshLimit_antitone hs hM hR hRR hp)
  exact ⟨Z, Gp, G, hM, hV,
    short_distance_of_scales G hGanti hGpos r hr0 hdec hrlim hratio hconv⟩

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravelTraceLaw_of_limits
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_antitone
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_hankel_nonneg
#print axioms Foundations.Substitutions.WilsonTick.ravel_volume_trace_hankel_nonneg
#print axioms Foundations.Substitutions.WilsonTick.finiteWilsonTokens_no_reconstruction
#print axioms Foundations.Substitutions.WilsonTick.ravelTraceWilsonFamily_regular
#print axioms Foundations.Substitutions.WilsonTick.ravelTraceWilsonFamily_two_point
#print axioms Foundations.Substitutions.WilsonTick.ravelTraceInsertion_integral_zero
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_index_drop_le

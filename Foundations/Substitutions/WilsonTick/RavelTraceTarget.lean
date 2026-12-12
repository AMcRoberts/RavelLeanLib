import Foundations.Substitutions.WilsonTick.RavelTransferPositivity
import Foundations.Substitutions.WilsonTick.RavelTraceSandwich

/-!
# The trace-law target for our Wilson family

Everything else in `JointExistence` hangs off one statement about our family:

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

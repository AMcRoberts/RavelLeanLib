import Foundations.Substitutions.WilsonTick.RavelWilsonSolenoid

/-!
# Dyadic Wilson refinement tower and continuum solenoid measure

Instantiates `WilsonTower g` for dyadic lattice refinements `L m = 2 ^ m * L₀` with
ordered-product coarsening `dyadicStepDown` (`U(2x, a) * U(2x + e_a, a)`), proves continuity
and step composition without dependent casts, and extracts the projective continuum measure
`ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

/-- Dyadic lattice sizes `2 ^ m * L₀`. -/
def dyadicLen (L₀ : ℕ+) (m : ℕ) : ℕ+ :=
  ⟨2 ^ m * L₀.val, Nat.mul_pos (pow_pos (by decide) m) L₀.pos⟩

/-- Lift a coarse site `x : Site (dyadicLen L₀ m)` to `Site (dyadicLen L₀ (m + 1))`
by doubling each coordinate. -/
def dyadicLiftSite (L₀ : ℕ+) (m : ℕ) (x : Site (dyadicLen L₀ m)) :
    Site (dyadicLen L₀ (m + 1)) :=
  fun i => ((2 * (x i).val : ℕ) : ZMod (dyadicLen L₀ (m + 1)).val)

/-- One-step ordered-product coarsening: a coarse link `(x, a)` at level `m` reads the
product of the two fine links `(2x, a)` and `(2x + e_a, a)` at level `m + 1`. -/
def dyadicStepDown (L₀ : ℕ+) (m : ℕ) (U : Configuration g (dyadicLen L₀ (m + 1))) :
    Configuration g (dyadicLen L₀ m) :=
  fun ⟨x, a⟩ =>
    U (dyadicLiftSite L₀ m x, a) * U (dyadicLiftSite L₀ m x + Pi.single a 1, a)

theorem dyadicStepDown_continuous (L₀ : ℕ+) (m : ℕ) :
    Continuous (dyadicStepDown (g := g) L₀ m) := by
  refine continuous_pi fun ⟨x, a⟩ => ?_
  have h1 : Continuous fun U : Configuration g (dyadicLen L₀ (m + 1)) =>
      U (dyadicLiftSite L₀ m x, a) := continuous_apply _
  have h2 : Continuous fun U : Configuration g (dyadicLen L₀ (m + 1)) =>
      U (dyadicLiftSite L₀ m x + Pi.single a 1, a) := continuous_apply _
  exact h1.mul h2

/-- Multi-step coarsening from level `M` to level `m` defined by recursion on `M`. -/
def dyadicDown (L₀ : ℕ+) (m : ℕ) :
    (M : ℕ) → Configuration g (dyadicLen L₀ M) → Configuration g (dyadicLen L₀ m)
  | 0 => if h : m = 0 then h ▸ id else fun _ _ => 1
  | M + 1 => if h : m = M + 1 then h ▸ id else dyadicDown L₀ m M ∘ dyadicStepDown L₀ M

theorem dyadicDown_self (L₀ : ℕ+) (m : ℕ) :
    dyadicDown (g := g) L₀ m m = id := by
  cases m with
  | zero => simp [dyadicDown]
  | succ m => simp [dyadicDown]

theorem dyadicDown_succ_left (L₀ : ℕ+) (m : ℕ) :
    dyadicDown (g := g) L₀ m (m + 1) = dyadicStepDown L₀ m := by
  simp [dyadicDown, dyadicDown_self]

theorem dyadicDown_continuous (L₀ : ℕ+) (m M : ℕ) :
    Continuous (dyadicDown (g := g) L₀ m M) := by
  induction M with
  | zero =>
    by_cases h : m = 0
    · subst h; simp [dyadicDown]; exact continuous_id
    · simp [dyadicDown, h]; exact continuous_const
  | succ M ih =>
    by_cases h : m = M + 1
    · subst h; simp [dyadicDown]; exact continuous_id
    · simp only [dyadicDown, dif_neg h]
      exact ih.comp (dyadicStepDown_continuous L₀ M)

theorem dyadicDown_step (L₀ : ℕ+) (m M : ℕ) (h : m < M) :
    dyadicDown (g := g) L₀ m M =
      dyadicDown (g := g) L₀ m (m + 1) ∘ dyadicDown (g := g) L₀ (m + 1) M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases heq : m + 1 = M + 1
    · have hm : m = M := by omega
      subst hm
      rw [dyadicDown_self, Function.comp_id]
    · have hlt : m < M := by omega
      have hm1 : m ≠ M + 1 := by omega
      have ih' := ih hlt
      simp only [dyadicDown, dif_neg hm1, dif_neg heq]
      rw [ih', Function.comp_assoc]
      rfl

/-- Concrete dyadic `WilsonTower g` for any base lattice `L₀` and coupling schedule `β`. -/
def dyadicWilsonTower (g : GaugeGroup) (L₀ : ℕ+) (β : ℕ → ℝ) : WilsonTower g where
  L := dyadicLen L₀
  β := β
  down := dyadicDown L₀
  down_cont := dyadicDown_continuous L₀
  down_step := dyadicDown_step L₀

/-- Existence of a consistent projective continuum measure family `ν` along a subsequence
for the dyadic Wilson tower `dyadicWilsonTower g L₀ β`. -/
theorem dyadic_tower_limit_integral (g : GaugeGroup) (L₀ : ℕ+) (β : ℕ → ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m)),
        (∀ m, (ν (m + 1)).map (dyadicDown_continuous L₀ m (m + 1)).measurable.aemeasurable = ν m) ∧
        ∀ m (F : Configuration g (dyadicLen L₀ m) →ᵇ ℝ),
          Tendsto (fun j => ∫ U, F (dyadicDown L₀ m (φ j) U)
              ∂wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar)
            atTop (𝓝 (∫ U, F U ∂(ν m : Measure (Configuration g (dyadicLen L₀ m))))) :=
  (dyadicWilsonTower g L₀ β).tower_limit_integral haar

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.dyadic_tower_limit_integral

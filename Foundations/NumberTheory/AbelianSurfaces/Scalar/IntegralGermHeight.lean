/- Ravel Project, various models
**Stage C, part 1: the Arakelov covolume height of the integral canonical germ tower.**

Generic part (any antitone lattice chain `Ω n` with `#(Ω n ⧸ Ω (n+1)) = p ^ e n` and kernel
sizes `κ n` growing by `p ^ a` per step beyond a depth `N`):
* `chain_cumulative_card`: `#(Ω 0 ⧸ Ω n) = p ^ (∑ j < n, e j)`.
* `chainHeight F κ Ω n = ½ log κ n − [F:ℚ]⁻¹ log #(Ω 0 ⧸ Ω n)`, with exact step law
  `chainHeight_step` (`= stepHeightDefect F p a (e n)`) and `chainHeight_telescoping`.
* `chainHeight_bounded_iff`: the height is bounded iff the partial sums of
  `2 e n − a [F:ℚ]` are bounded; if `e` is stable at `d` from some depth, iff `2 d = a [F:ℚ]`.

Instance on the `𝒪_L`-dual germ tower `Ω_n = L_n^{germ,*}` (`intGermLDual_step_card`):
* `intGermLDual_cumul_card`: `#(L_0^{germ,*} ⧸ L_n^{germ,*}) = p ^ (∑ j < n, intGermStepExp j)`.
* `germArakelovHeight n`, `germArakelovHeight_step`, `germArakelovHeight_telescoping`.
* `germHeight_balance_iff`: `germArakelovHeight` is bounded iff the germ balance defects
  `2 · intGermStepExp n − (16 − r)[L:ℚ]` have bounded partial sums, and, once `intGermStepExp`
  is stable at `d_∞`, iff `2 d_∞ = (16 − r) [L : ℚ]`.
* `intGermStepExp_le`: `intGermStepExp n ≤ dim_ℚ T_0(D_0)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalSpan
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalHeightBalance
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section ChainHeight
variable {V : Type*} [AddCommGroup V] (F : Type*) [Field F] [NumberField F] (p : ℕ)

/-- **Cumulative index of an antitone chain** with step cards `p ^ e n`. -/
theorem chain_cumulative_card [Fact p.Prime] (Ω : ℕ → AddSubgroup V)
    (hanti : ∀ n, Ω (n + 1) ≤ Ω n) (e : ℕ → ℕ)
    (hcard : ∀ n, Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ e n) (n : ℕ) :
    Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) = p ^ (∑ j ∈ Finset.range n, e j) := by
  have hfin : ∀ k, Finite (Ω k ⧸ (Ω (k + 1)).addSubgroupOf (Ω k)) := fun k => by
    have hpos : 0 < Nat.card (Ω k ⧸ (Ω (k + 1)).addSubgroupOf (Ω k)) := by
      rw [hcard k]
      exact pow_pos (Fact.out : p.Prime).pos _
    exact Nat.finite_of_card_ne_zero hpos.ne'
  exact (anti_cumulative_index_card Ω hanti e hfin hcard n).2.2

/-- **Covolume height of level `n` of a lattice chain**:
`½ log κ n − [F:ℚ]⁻¹ log #(Ω 0 ⧸ Ω n)`. -/
def chainHeight (κ : ℕ → ℕ) (Ω : ℕ → AddSubgroup V) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (κ n : ℝ) -
    (1 / (Module.finrank ℚ F : ℝ)) * Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ)

/-- **Exact step law of `chainHeight`.** -/
theorem chainHeight_step [Fact p.Prime] (κ : ℕ → ℕ) (Ω : ℕ → AddSubgroup V)
    (hanti : ∀ n, Ω (n + 1) ≤ Ω n) (e : ℕ → ℕ)
    (hcard : ∀ n, Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ e n)
    {a n : ℕ} (hκ0 : κ n ≠ 0) (hκ : κ (n + 1) = κ n * p ^ a) :
    chainHeight F κ Ω (n + 1) - chainHeight F κ Ω n = stepHeightDefect F p a (e n) := by
  have hppos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hκr : (κ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ0
  have hlogK : Real.log (κ (n + 1) : ℝ) - Real.log (κ n : ℝ) = (a : ℝ) * Real.log p := by
    rw [hκ, Nat.cast_mul, Nat.cast_pow, Real.log_mul hκr (pow_ne_zero _ hppos), Real.log_pow]
    ring
  have hlogΩ : Real.log (Nat.card (Ω 0 ⧸ (Ω (n + 1)).addSubgroupOf (Ω 0)) : ℝ) -
      Real.log (Nat.card (Ω 0 ⧸ (Ω n).addSubgroupOf (Ω 0)) : ℝ) = (e n : ℝ) * Real.log p := by
    rw [chain_cumulative_card p Ω hanti e hcard (n + 1), chain_cumulative_card p Ω hanti e hcard n,
      Finset.sum_range_succ, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ hppos) (pow_ne_zero _ hppos), Real.log_pow, Real.log_pow]
    ring
  unfold chainHeight stepHeightDefect
  linear_combination (1 / 2 : ℝ) * hlogK - (1 / (Module.finrank ℚ F : ℝ)) * hlogΩ

/-- **Telescoping law of `chainHeight`** beyond a depth `N` where `κ` grows by `p ^ a`. -/
theorem chainHeight_telescoping [Fact p.Prime] (κ : ℕ → ℕ) (Ω : ℕ → AddSubgroup V)
    (hanti : ∀ n, Ω (n + 1) ≤ Ω n) (e : ℕ → ℕ)
    (hcard : ∀ n, Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ e n)
    {a N : ℕ} (hκ0 : ∀ n ≥ N, κ n ≠ 0) (hκ : ∀ n ≥ N, κ (n + 1) = κ n * p ^ a) (k : ℕ) :
    chainHeight F κ Ω (N + k) - chainHeight F κ Ω N =
      ∑ j ∈ Finset.range k, stepHeightDefect F p a (e (N + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc,
      ← chainHeight_step F p κ Ω hanti e hcard (hκ0 _ (Nat.le_add_right N k))
        (hκ _ (Nat.le_add_right N k))]
    ring

/-- `stepHeightDefect` as a multiple of the balance discrepancy `2 b − a [F:ℚ]`. -/
theorem stepHeightDefect_eq_mul (a b : ℕ) :
    stepHeightDefect F p a b = -(Real.log p / (2 * Module.finrank ℚ F)) *
      (2 * (b : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ)) := by
  have hf : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  unfold stepHeightDefect
  field_simp
  ring

/-- **Boundedness of `chainHeight` ⇔ balance.** The height is bounded iff the partial sums of
`2 e n − a [F:ℚ]` from `N` are bounded; if `e n = d` from `N₀` on, iff `2 d = a [F:ℚ]`. -/
theorem chainHeight_bounded_iff [Fact p.Prime] (κ : ℕ → ℕ) (Ω : ℕ → AddSubgroup V)
    (hanti : ∀ n, Ω (n + 1) ≤ Ω n) (e : ℕ → ℕ)
    (hcard : ∀ n, Nat.card (Ω n ⧸ (Ω (n + 1)).addSubgroupOf (Ω n)) = p ^ e n)
    {a N : ℕ} (hκ0 : ∀ n ≥ N, κ n ≠ 0) (hκ : ∀ n ≥ N, κ (n + 1) = κ n * p ^ a) :
    ((∃ B : ℝ, ∀ n, |chainHeight F κ Ω n| ≤ B) ↔
      ∃ C : ℝ, ∀ k : ℕ, |∑ j ∈ Finset.range k,
        (2 * (e (N + j) : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ))| ≤ C) ∧
    ∀ N₀ d : ℕ, (∀ n ≥ N₀, e n = d) →
      ((∃ B : ℝ, ∀ n, |chainHeight F κ Ω n| ≤ B) ↔ 2 * d = a * Module.finrank ℚ F) := by
  have hκpos : Real.log p / (2 * Module.finrank ℚ F) ≠ 0 := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hf : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    exact (div_pos (Real.log_pos hp) (by linarith)).ne'
  have hpos : 0 < |Real.log p / (2 * Module.finrank ℚ F)| := abs_pos.mpr hκpos
  have key : ∀ N' ≥ N, ((∃ B : ℝ, ∀ n, |chainHeight F κ Ω n| ≤ B) ↔
      ∃ C : ℝ, ∀ k : ℕ, |∑ j ∈ Finset.range k,
        (2 * (e (N' + j) : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ))| ≤ C) := by
    intro N' hN'
    rw [bounded_iff_partial_sums _ (fun n => stepHeightDefect F p a (e n)) N'
      (chainHeight_telescoping F p κ Ω hanti e hcard (fun n hn => hκ0 n (hN'.trans hn))
        (fun n hn => hκ n (hN'.trans hn)))]
    have hs : ∀ k, ∑ j ∈ Finset.range k, stepHeightDefect F p a (e (N' + j)) =
        -(Real.log p / (2 * Module.finrank ℚ F)) * ∑ j ∈ Finset.range k,
          (2 * (e (N' + j) : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ)) := fun k => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => stepHeightDefect_eq_mul F p a _
    simp_rw [hs, abs_mul, abs_neg]
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C / |Real.log p / (2 * Module.finrank ℚ F)|, fun k => by
        rw [le_div_iff₀ hpos, mul_comm]; exact hC k⟩
    · rintro ⟨C, hC⟩
      exact ⟨|Real.log p / (2 * Module.finrank ℚ F)| * C, fun k =>
        mul_le_mul_of_nonneg_left (hC k) hpos.le⟩
  refine ⟨key N le_rfl, fun N₀ dd hconst => ?_⟩
  rw [key (max N N₀) (le_max_left _ _)]
  have hlin : ∀ k, ∑ j ∈ Finset.range k,
      (2 * (e (max N N₀ + j) : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ)) =
      (k : ℝ) * (2 * (dd : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ)) := fun k => by
    rw [Finset.sum_congr rfl fun j _ => by
      rw [hconst _ (le_trans (le_max_right _ _) (Nat.le_add_right _ _))]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hlin]
  constructor
  · rintro ⟨C, hC⟩
    have h0 := eq_zero_of_linear_bounded _ C hC
    have h1 : ((2 * dd : ℕ) : ℝ) = ((a * Module.finrank ℚ F : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  · intro hbal
    refine ⟨0, fun k => ?_⟩
    have h1 : 2 * (dd : ℝ) - (a : ℝ) * (Module.finrank ℚ F : ℝ) = 0 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) hbal
      push_cast at this ⊢
      linarith
    rw [h1, mul_zero, abs_zero]

end ChainHeight

section GermHeight
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

local notation "TT" => Additive (tangent (closedPoint L) (arithObject A d L 0))

/-- **Cumulative codifferent index of the germ tower:**
`#(L_0^{germ,*} ⧸ L_n^{germ,*}) = p ^ (∑ j < n, intGermStepExp j)`. -/
theorem intGermLDual_cumul_card (n : ℕ) :
    Nat.card (intGermLDual A d L eq 0 ⧸ (intGermLDual A d L eq n).addSubgroupOf
      (intGermLDual A d L eq 0)) = p ^ (∑ j ∈ Finset.range n, intGermStepExp A d L eq j) :=
  chain_cumulative_card p (intGermLDual A d L eq) (intGermLDual_anti A d L eq)
    (intGermStepExp A d L eq) (intGermLDual_step_card A d L eq) n

/-- `intGermStepExp n ≤ dim_ℚ T_0(D_0)`. -/
theorem intGermStepExp_le (n : ℕ) :
    intGermStepExp A d L eq n ≤ Module.finrank L TT * Module.finrank ℚ L := by
  have h := (intGermTower_exponent_spec A d L eq n).2.2
  omega

/-- **The Arakelov covolume height of `D_n` on the integral germ tower:**
`½ log #K_n − [L:ℚ]⁻¹ log #(L_0^{germ,*} ⧸ L_n^{germ,*})`. -/
def germArakelovHeight (n : ℕ) : ℝ :=
  chainHeight L (fun k => Nat.card (orbitKernel A d.basis L.fixingSubgroup k))
    (intGermLDual A d L eq) n

omit [NumberField L] in
include eq in
/-- Kernel growth beyond the stable depth of `tower_volume`. -/
theorem orbitKernel_card_step :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      (∀ n, Nat.card (orbitKernel A d.basis L.fixingSubgroup n) ≠ 0) ∧
      ∀ n ≥ M + 1, Nat.card (orbitKernel A d.basis L.fixingSubgroup (n + 1)) =
        Nat.card (orbitKernel A d.basis L.fixingSubgroup n) * p ^ (16 - r) := by
  obtain ⟨M, r, hiff, hle, hvol⟩ := tower_volume A d
  refine ⟨M, r, hiff, hle, fun n => ?_, fun n hn => ?_⟩
  · have : Finite (orbitKernel A d.basis L.fixingSubgroup n) :=
      kernel_finite A d.basis L.fixingSubgroup n
    have : Nonempty (orbitKernel A d.basis L.fixingSubgroup n) := ⟨0⟩
    exact Nat.card_pos.ne'
  · rw [eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := hvol (M + k) (Nat.le_add_right M k) 1
    rw [mul_one] at h1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

/-- **Exact step law of the germ height:** beyond `M + 1`,
`h(D_{n+1}) − h(D_n) = stepHeightDefect L p (16 − r) (intGermStepExp n)`. -/
theorem germArakelovHeight_step :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M + 1, germArakelovHeight A d L eq (n + 1) - germArakelovHeight A d L eq n =
        stepHeightDefect L p (16 - r) (intGermStepExp A d L eq n) := by
  obtain ⟨M, r, hiff, hle, hne, hstep⟩ := orbitKernel_card_step A d L eq
  exact ⟨M, r, hiff, hle, fun n hn => chainHeight_step L p _ _ (intGermLDual_anti A d L eq) _
    (intGermLDual_step_card A d L eq) (hne n) (hstep n hn)⟩

/-- **Telescoping law of the germ height** beyond `M + 1`. -/
theorem germArakelovHeight_telescoping :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ k : ℕ, germArakelovHeight A d L eq (M + 1 + k) - germArakelovHeight A d L eq (M + 1) =
        ∑ j ∈ Finset.range k, stepHeightDefect L p (16 - r) (intGermStepExp A d L eq (M + 1 + j)) := by
  obtain ⟨M, r, hiff, hle, hne, hstep⟩ := orbitKernel_card_step A d L eq
  exact ⟨M, r, hiff, hle, chainHeight_telescoping L p _ _ (intGermLDual_anti A d L eq) _
    (intGermLDual_step_card A d L eq) (fun n _ => hne n) hstep⟩

/-- **The germ height is bounded iff the germ balance holds.** `germArakelovHeight` is bounded
iff the partial sums of `2 · intGermStepExp n − (16 − r)[L:ℚ]` beyond `M + 1` are bounded, and,
once `intGermStepExp` is stable at `d_∞`, iff `2 d_∞ = (16 − r) [L : ℚ]`. -/
theorem germHeight_balance_iff :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ((∃ B : ℝ, ∀ n, |germArakelovHeight A d L eq n| ≤ B) ↔
        ∃ C : ℝ, ∀ k : ℕ, |∑ j ∈ Finset.range k,
          (2 * (intGermStepExp A d L eq (M + 1 + j) : ℝ) -
            ((16 - r : ℕ) : ℝ) * (Module.finrank ℚ L : ℝ))| ≤ C) ∧
      ∀ N₀ d_inf : ℕ, (∀ n ≥ N₀, intGermStepExp A d L eq n = d_inf) →
        ((∃ B : ℝ, ∀ n, |germArakelovHeight A d L eq n| ≤ B) ↔
          2 * d_inf = (16 - r) * Module.finrank ℚ L) := by
  obtain ⟨M, r, hiff, hle, hne, hstep⟩ := orbitKernel_card_step A d L eq
  exact ⟨M, r, hiff, hle, chainHeight_bounded_iff L p _ _ (intGermLDual_anti A d L eq) _
    (intGermLDual_step_card A d L eq) (fun n _ => hne n) hstep⟩

end GermHeight

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

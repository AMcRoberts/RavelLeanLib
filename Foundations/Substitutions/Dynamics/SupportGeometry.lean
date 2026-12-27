import Foundations.Substitutions.Dynamics.RootArithmetic
import Foundations.Substitutions.Dynamics.SplitMahler
import Foundations.Substitutions.Dynamics.SplitActive
import Foundations.Substitutions.Dynamics.ChainSpeed
import Foundations.Substitutions.Dynamics.ChainArity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Support Geometry and Convex-Hull Ledger

Elementary, constructive, wrapper-free coupling of all four ATG pillars:
1. Full convex-hull support function (`topVal` along arbitrary injective directions `φ`),
   exact normal-fan shear `supportFn φ (mu₁ A) = supportFn (φ ∘ M) A`, constructive
   singleton-`Finset.sum` leading terms (zero `Classical.choose`), and unit-free / `muInv`-free
   3-term elimination (`mahler_linear_three_term_general`).
2. Multi-site carrying capacity (`carrying_capacity_of_slow`, exact covering of a persistent tile
   by the persistent hulls of the copies, zero `SplitData`), division-free 4-line stochastic
   contraction (`stochastic_contraction_all_real`, all `t : ℝ`), and all-`d`, sign-agnostic
   contracting-conjugate diameter bounds (`(1 - λ)` for `0 < λ < 1` and stronger `(1 + |λ|)` for
   `-1 < λ < 0`).
3. Unified finite-place coset identity (`coset_char_kill`: `s(χ) * S(χ) = 0`, all `q(0) ≠ 0`).
4. Acceptance-criterion certificate structures (`DominantFactorCert`, `FaithfulProjCert`,
   `SlowCarryCert`, `IrredSubalgebraCert`) eliminating external hypothesis threading.
-/

namespace PisotSpec.SupportGeometry

open Matrix Subst Polynomial PisotSpec PisotSpec.SplitSlow PisotSpec.RootArithmetic
open PisotSpec.ChainSpeed PisotSpec.ChainArity
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

variable {n : ℕ}

/-! ## Pillar 1: Convex-Hull Support Function, Normal-Fan Shear, and Constructive Leading Terms -/

/-- Constructive leading exponent via singleton `Finset.sum` (zero `Classical.choose`). -/
noncomputable def topArg (phi : (Fin n → ℤ) → ℝ) (A : Lau n) (hA : A ≠ 0) : Fin n → ℤ :=
  ∑ v ∈ A.coeff.support.filter (fun v => phi v = topVal phi A hA), v

/-- Constructive leading coefficient via singleton `Finset.sum` (zero `Classical.choose`). -/
noncomputable def topCoeff (phi : (Fin n → ℤ) → ℝ) (A : Lau n) (hA : A ≠ 0) : ℤ :=
  ∑ v ∈ A.coeff.support.filter (fun v => phi v = topVal phi A hA), A.coeff v

theorem topFilter_eq_singleton {phi : (Fin n → ℤ) → ℝ} {A : Lau n} (hA : A ≠ 0)
    (hinj : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w) :
    ∃ v ∈ A.coeff.support,
      A.coeff.support.filter (fun u => phi u = topVal phi A hA) = {v} ∧
      phi v = topVal phi A hA := by
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hA
  refine ⟨v, hv, ?_, ev⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, eu⟩
    exact hinj u hu v hv (eu.trans ev.symm)
  · rintro rfl
    exact ⟨hv, ev⟩

theorem topArg_spec {phi : (Fin n → ℤ) → ℝ} {A : Lau n} (hA : A ≠ 0)
    (hinj : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w) :
    topArg phi A hA ∈ A.coeff.support ∧
      phi (topArg phi A hA) = topVal phi A hA ∧
      topCoeff phi A hA = A.coeff (topArg phi A hA) ∧
      topCoeff phi A hA ≠ 0 := by
  obtain ⟨v, hv, hfilt, ev⟩ := topFilter_eq_singleton hA hinj
  have harg : topArg phi A hA = v := by simp [topArg, hfilt]
  have hcoef : topCoeff phi A hA = A.coeff v := by simp [topCoeff, hfilt]
  rw [harg, hcoef]
  exact ⟨hv, ev, rfl, Finsupp.mem_support_iff.mp hv⟩

/-- Triangle inequality for the convex-hull support function `topVal`. -/
theorem topVal_add_le (phi : (Fin n → ℤ) → ℝ) {A B : Lau n} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A + B ≠ 0) :
    topVal phi (A + B) hAB ≤ max (topVal phi A hA) (topVal phi B hB) := by
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hAB
  rw [← ev]
  have hnz : (A + B).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  by_cases ha : A.coeff v = 0
  · have hb : B.coeff v ≠ 0 := by
      intro h
      apply hnz
      change (A.coeff + B.coeff) v = 0
      simp [Finsupp.add_apply, ha, h]
    exact (le_topVal phi hB (Finsupp.mem_support_iff.mpr hb)).trans (le_max_right _ _)
  · exact (le_topVal phi hA (Finsupp.mem_support_iff.mpr ha)).trans (le_max_left _ _)

theorem topVal_neg (phi : (Fin n → ℤ) → ℝ) {A : Lau n} (hA : A ≠ 0) (hnA : -A ≠ 0) :
    topVal phi (-A) hnA = topVal phi A hA := by
  have hsupp : (-A).coeff.support = A.coeff.support := by
    ext v
    simp [Finsupp.mem_support_iff]
  unfold topVal
  congr 1

/-- In any 3-term vanishing sum `A + B + C = 0`, every term's support function is bounded by the
maximum of the other two along EVERY direction `phi`. -/
theorem topVal_three_sum_le (phi : (Fin n → ℤ) → ℝ) {A B C : Lau n}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hsum : A + B + C = 0) :
    topVal phi C hC ≤ max (topVal phi A hA) (topVal phi B hB) := by
  have hAB : A + B ≠ 0 := by
    intro h; rw [h, zero_add] at hsum; exact hC hsum
  have hCeq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
  have hnAB : -(A + B) ≠ 0 := neg_ne_zero.mpr hAB
  have h1 : topVal phi C hC = topVal phi (-(A + B)) hnAB := by
    subst hCeq; rfl
  rw [h1, topVal_neg phi hAB hnAB]
  exact topVal_add_le phi hA hB hAB

/-- **Exact hyperbolic normal-fan shear** under `mu sigma 1`: for ANY direction `phi` and any
`A` on whose support `sigma.mat *ᵥ ·` is injective, `topVal phi (mu₁ A) = topVal (phi ∘ M) A`. -/
theorem topVal_mu_one_shear {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ) {A : Lau n}
    (hA : A ≠ 0) (hMA : mu sigma 1 A ≠ 0)
    (hinj : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support,
      sigma.mat *ᵥ v = sigma.mat *ᵥ w → v = w) :
    topVal phi (mu sigma 1 A) hMA = topVal (fun v => phi (sigma.mat *ᵥ v)) A hA := by
  classical
  have hsupp : (mu sigma 1 A).coeff.support = A.coeff.support.image (fun v => sigma.mat *ᵥ v) := by
    have hcoeff : (mu sigma 1 A).coeff = Finsupp.mapDomain (fun v => sigma.mat *ᵥ v) A.coeff := by
      rw [mu_coeff]; simp only [pow_one]
    ext u
    rw [hcoeff]
    constructor
    · intro hu
      exact Finsupp.mapDomain_support hu
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hval : (Finsupp.mapDomain (fun w => sigma.mat *ᵥ w) A.coeff) (sigma.mat *ᵥ v) = A.coeff v :=
        Finsupp.mapDomain_apply' (A.coeff.support : Set (Fin n → ℤ)) A.coeff
          (fun w hw => hw) (fun x hx y hy hxy => hinj x hx y hy hxy) hv
      rw [Finsupp.mem_support_iff, hval]
      exact Finsupp.mem_support_iff.mp hv
  unfold topVal
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun u hu => ?_
    rw [hsupp] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.le_sup' (fun v => phi (sigma.mat *ᵥ v)) hv
  · refine Finset.sup'_le _ _ fun v hv => ?_
    have hu : sigma.mat *ᵥ v ∈ (mu sigma 1 A).coeff.support := by
      rw [hsupp]; exact Finset.mem_image_of_mem _ hv
    exact Finset.le_sup' phi hu

/-- **Constructive multiplicative leading exponent & coefficient** along ANY additive direction
`phi` that is injective on `supp(A) + supp(B)` (works for ALL directions: expanding `±ell` AND
contracting conjugates `±ell_λ`, zero `Classical.choose`). -/
theorem topVal_mul_and_coeff {phi : (Fin n → ℤ) → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {A B : Lau n} (hA : A ≠ 0) (hB : B ≠ 0)
    (hinjA : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w)
    (hinjB : ∀ v ∈ B.coeff.support, ∀ w ∈ B.coeff.support, phi v = phi w → v = w)
    (hinjAB : ∀ v ∈ (A * B).coeff.support, ∀ w ∈ (A * B).coeff.support, phi v = phi w → v = w) :
    ∃ hAB : A * B ≠ 0,
      topVal phi (A * B) hAB = topVal phi A hA + topVal phi B hB ∧
      topArg phi (A * B) hAB = topArg phi A hA + topArg phi B hB ∧
      topCoeff phi (A * B) hAB = topCoeff phi A hA * topCoeff phi B hB := by
  classical
  obtain ⟨hvA, hphiA, hcA, hnzA⟩ := topArg_spec hA hinjA
  obtain ⟨hvB, hphiB, hcB, hnzB⟩ := topArg_spec hB hinjB
  set vA := topArg phi A hA
  set vB := topArg phi B hB
  -- Coefficient of A * B at vA + vB equals A.coeff vA * B.coeff vB:
  have hcoeff_sum : (A * B).coeff (vA + vB) = A.coeff vA * B.coeff vB := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single vA]
    · rw [Finsupp.sum, Finset.sum_eq_single vB]
      · simp
      · intro wB hwB hne
        have hlt : phi wB < phi vB := by
          have hle := le_topVal phi hB hwB
          rw [← hphiB] at hle
          exact lt_of_le_of_ne hle (fun heq => hne (hinjB wB hwB vB hvB heq))
        have hne' : vA + wB ≠ vA + vB := by
          intro h; have := congrArg phi h; rw [hadd, hadd] at this; linarith
        simp [hne']
      · intro hnot; exact absurd hvB hnot
    · intro wA hwA hne
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro wB hwB
      have hltA : phi wA < phi vA := by
        have hle := le_topVal phi hA hwA
        rw [← hphiA] at hle
        exact lt_of_le_of_ne hle (fun heq => hne (hinjA wA hwA vA hvA heq))
      have hleB : phi wB ≤ phi vB := by
        rw [hphiB]; exact le_topVal phi hB hwB
      have hne' : wA + wB ≠ vA + vB := by
        intro h; have := congrArg phi h; rw [hadd, hadd] at this; linarith
      simp [hne']
    · intro hnot; exact absurd hvA hnot
  have hnzAB : (A * B).coeff (vA + vB) ≠ 0 := by
    rw [hcoeff_sum, ← hcA, ← hcB]
    exact mul_ne_zero hnzA hnzB
  have hAB : A * B ≠ 0 := by
    intro h; rw [h] at hnzAB; simp at hnzAB
  have hval : topVal phi (A * B) hAB = topVal phi A hA + topVal phi B hB := by
    apply le_antisymm
    · obtain ⟨w, hw, ew⟩ := exists_topVal phi hAB
      rw [← ew]
      have hnz : (A * B).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hnz
      obtain ⟨wA, hwA, hwA'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Finsupp.sum] at hwA'
      obtain ⟨wB, hwB, hwB'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwA'
      have heq : wA + wB = w := by
        by_contra hne
        simp [hne] at hwB'
      rw [← heq, hadd]
      exact add_le_add (le_topVal phi hA hwA) (le_topVal phi hB hwB)
    · rw [← hphiA, ← hphiB, ← hadd]
      exact le_topVal phi hAB (Finsupp.mem_support_iff.mpr hnzAB)
  obtain ⟨hvAB, hphiAB, hcAB, _⟩ := topArg_spec hAB hinjAB
  have harg : topArg phi (A * B) hAB = vA + vB := by
    apply hinjAB _ hvAB (vA + vB) (Finsupp.mem_support_iff.mpr hnzAB)
    rw [hphiAB, hval, hadd, hphiA, hphiB]
  refine ⟨hAB, hval, harg, ?_⟩
  rw [hcAB, harg, hcoeff_sum, hcA, hcB]

/-- **Convex-hull width (diameter)** of `A ≠ 0` along ANY direction `phi`:
`diam phi A hA = max_{v ∈ supp A} phi v - min_{v ∈ supp A} phi v`. -/
noncomputable def diam (phi : (Fin n → ℤ) → ℝ) (A : Lau n) (hA : A ≠ 0) : ℝ :=
  topVal phi A hA + topVal (fun v => -phi v) A hA

theorem diam_nonneg (phi : (Fin n → ℤ) → ℝ) {A : Lau n} (hA : A ≠ 0) :
    0 ≤ diam phi A hA := by
  obtain ⟨v, hv, _⟩ := exists_topVal phi hA
  have h1 : phi v ≤ topVal phi A hA := le_topVal phi hA hv
  have h2 : -phi v ≤ topVal (fun u => -phi u) A hA := le_topVal (fun u => -phi u) hA hv
  unfold diam
  linarith

/-- **Exact additivity of convex-hull width** along ANY additive injective direction `phi`
(expanding `±ell`, contracting conjugates `±ell_λ`, or generic hyperplane normal). -/
theorem diam_mul {phi : (Fin n → ℤ) → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {A B : Lau n} (hA : A ≠ 0) (hB : B ≠ 0)
    (hinjA : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w)
    (hinjB : ∀ v ∈ B.coeff.support, ∀ w ∈ B.coeff.support, phi v = phi w → v = w)
    (hinjAB : ∀ v ∈ (A * B).coeff.support, ∀ w ∈ (A * B).coeff.support, phi v = phi w → v = w) :
    ∃ hAB : A * B ≠ 0, diam phi (A * B) hAB = diam phi A hA + diam phi B hB := by
  have hadd' : ∀ u v, -phi (u + v) = -phi u + -phi v := fun u v => by rw [hadd]; ring
  have hinjA' : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, -phi v = -phi w → v = w :=
    fun v hv w hw h => hinjA v hv w hw (neg_inj.mp h)
  have hinjB' : ∀ v ∈ B.coeff.support, ∀ w ∈ B.coeff.support, -phi v = -phi w → v = w :=
    fun v hv w hw h => hinjB v hv w hw (neg_inj.mp h)
  have hinjAB' : ∀ v ∈ (A * B).coeff.support, ∀ w ∈ (A * B).coeff.support, -phi v = -phi w → v = w :=
    fun v hv w hw h => hinjAB v hv w hw (neg_inj.mp h)
  obtain ⟨hAB, hval, _, _⟩ := topVal_mul_and_coeff hadd hA hB hinjA hinjB hinjAB
  obtain ⟨_, hval', _, _⟩ := topVal_mul_and_coeff hadd' hA hB hinjA' hinjB' hinjAB'
  refine ⟨hAB, ?_⟩
  unfold diam
  linarith

/-- **Exact hyperbolic scaling of convex-hull width** under `mu₁`: for ANY eigenfunctional
`phi (M *ᵥ v) = lam * phi v` (expanding `lam = β > 1`, contracting `0 < |lam| < 1`, positive OR
negative!), `diam phi (mu₁ A) = |lam| * diam phi A`. -/
theorem diam_mu_one_scale {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ) {lam : ℝ}
    (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    {A : Lau n} (hA : A ≠ 0) (hMA : mu sigma 1 A ≠ 0)
    (hinj : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support,
      sigma.mat *ᵥ v = sigma.mat *ᵥ w → v = w) :
    diam phi (mu sigma 1 A) hMA = |lam| * diam phi A hA := by
  have htop : topVal phi (mu sigma 1 A) hMA = topVal (fun v => lam * phi v) A hA := by
    rw [topVal_mu_one_shear phi hA hMA hinj]
    congr 1; ext v; exact hscale v
  have hbot : topVal (fun v => -phi v) (mu sigma 1 A) hMA =
      topVal (fun v => -(lam * phi v)) A hA := by
    rw [topVal_mu_one_shear (fun v => -phi v) hA hMA hinj]
    congr 1; ext v; rw [hscale v]
  have hpos_scale : ∀ (c : ℝ), 0 ≤ c → ∀ (ψ : (Fin n → ℤ) → ℝ),
      topVal (fun v => c * ψ v) A hA = c * topVal ψ A hA := by
    intro c hc ψ
    apply le_antisymm
    · obtain ⟨v, hv, ev⟩ := exists_topVal (fun v => c * ψ v) hA
      rw [← ev]
      exact mul_le_mul_of_nonneg_left (le_topVal ψ hA hv) hc
    · obtain ⟨v, hv, ev⟩ := exists_topVal ψ hA
      rw [← ev]
      exact le_topVal (fun v => c * ψ v) hA hv
  unfold diam
  rw [htop, hbot]
  rcases le_total 0 lam with hlam | hlam
  · have h1 := hpos_scale lam hlam phi
    have h2 := hpos_scale lam hlam (fun v => -phi v)
    have h2' : topVal (fun v => -(lam * phi v)) A hA = lam * topVal (fun v => -phi v) A hA := by
      have : (fun v => -(lam * phi v)) = (fun v => lam * -phi v) := by ext v; ring
      rw [this]; exact h2
    rw [h1, h2', abs_of_nonneg hlam]; ring
  · have hnl : 0 ≤ -lam := neg_nonneg.mpr hlam
    have h1 := hpos_scale (-lam) hnl (fun v => -phi v)
    have h1' : topVal (fun v => lam * phi v) A hA = (-lam) * topVal (fun v => -phi v) A hA := by
      have : (fun v => lam * phi v) = (fun v => (-lam) * -phi v) := by ext v; ring
      rw [this]; exact h1
    have h2 := hpos_scale (-lam) hnl phi
    have h2' : topVal (fun v => -(lam * phi v)) A hA = (-lam) * topVal phi A hA := by
      have : (fun v => -(lam * phi v)) = (fun v => (-lam) * phi v) := by ext v; ring
      rw [this]; exact h2
    rw [h1', h2', abs_of_nonpos hlam]; ring

/-- **Zero-diameter characterization**: along any injective direction `phi`, `diam phi A = 0`
if and only if `A` is a single nonzero monomial `c • mon v`. -/
theorem diam_eq_zero_iff_single {phi : (Fin n → ℤ) → ℝ} {A : Lau n} (hA : A ≠ 0)
    (hinj : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w) :
    diam phi A hA = 0 ↔ ∃ v : Fin n → ℤ, ∃ c : ℤ, c ≠ 0 ∧ A = AddMonoidAlgebra.single v c := by
  constructor
  · intro hd
    obtain ⟨v, hv, ev⟩ := exists_topVal phi hA
    have hconst : ∀ w ∈ A.coeff.support, w = v := by
      intro w hw
      have h1 : phi w ≤ topVal phi A hA := le_topVal phi hA hw
      have h2 : -phi w ≤ topVal (fun u => -phi u) A hA := le_topVal (fun u => -phi u) hA hw
      have h3 : phi w = topVal phi A hA := by unfold diam at hd; linarith
      exact hinj w hw v hv (h3.trans ev.symm)
    refine ⟨v, A.coeff v, Finsupp.mem_support_iff.mp hv, ?_⟩
    ext w
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hw : w = v
    · subst hw; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hw]
      by_contra hnz
      exact hw (hconst w (Finsupp.mem_support_iff.mpr hnz))
  · rintro ⟨v, c, hc, rfl⟩
    have hmem : v ∈ (AddMonoidAlgebra.single v c : Lau n).coeff.support := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact hc
    have hsub : ∀ u ∈ (AddMonoidAlgebra.single v c : Lau n).coeff.support, u = v := by
      intro u hu
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hu
      by_contra hne
      exact hu (Finsupp.single_eq_of_ne hne)
    have h1 : topVal phi (AddMonoidAlgebra.single v c) hA = phi v :=
      le_antisymm
        (Finset.sup'_le _ _ fun u hu => by rw [hsub u hu])
        (le_topVal phi hA hmem)
    have h2 : topVal (fun u => -phi u) (AddMonoidAlgebra.single v c) hA = -phi v :=
      le_antisymm
        (Finset.sup'_le _ _ fun u hu => by rw [hsub u hu])
        (le_topVal (fun u => -phi u) hA hmem)
    unfold diam; linarith

/-- **Unit-free, `muInv`-free 3-term Mahler linearization** (works for ALL `q.coeff 0 ≠ 0`,
unit and non-unit, all `k ≥ 1`, zero `SplitData` needed!). -/
theorem mahler_linear_three_term_general {sigma : Subst n}
    {f₀ f₁ f₂ P Q D A B f₀' f₂' : Lau n}
    (hF : f₀ * Q * mu sigma 1 Q + f₁ * P * mu sigma 1 Q + f₂ * P * mu sigma 1 P = 0)
    (hP : P = D * A) (hQ : mu sigma 1 Q = D * B)
    (hf₀ : f₀ = A * f₀') (hf₂ : f₂ = B * f₂')
    (hDAB : D * A * B ≠ 0) :
    f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D = 0 := by
  have hmuP : mu sigma 1 P = mu sigma 1 D * mu sigma 1 A := by rw [hP, map_mul]
  have hfac : (D * A * B) * (f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D) = 0 := by
    calc (D * A * B) * (f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D)
        = (A * f₀') * Q * (D * B) + f₁ * (D * A) * (D * B) +
          (B * f₂') * (D * A) * (mu sigma 1 D * mu sigma 1 A) := by ring
      _ = f₀ * Q * mu sigma 1 Q + f₁ * P * mu sigma 1 Q + f₂ * P * mu sigma 1 P := by
          rw [← hf₀, ← hQ, ← hP, ← hf₂, ← hmuP]
      _ = 0 := hF
  exact (mul_eq_zero.mp hfac).resolve_left hDAB

/-- **Multi-direction convex-hull 3-term bound** (unit-free, `muInv`-free):
in `f₀' * Q + f₁ * D + f₂' * mu₁ A * mu₁ D = 0`, along ANY direction `phi`, every term's
support function is bounded by the max of the other two — working simultaneously on expanding
(`±ell`) and contracting (`±ell_λ`) directions. -/
theorem convex_hull_three_term_bound {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ)
    {f₀ f₁ f₂ P Q D A B f₀' f₂' : Lau n}
    (hF : f₀ * Q * mu sigma 1 Q + f₁ * P * mu sigma 1 Q + f₂ * P * mu sigma 1 P = 0)
    (hP : P = D * A) (hQ : mu sigma 1 Q = D * B)
    (hf₀ : f₀ = A * f₀') (hf₂ : f₂ = B * f₂')
    (hDAB : D * A * B ≠ 0)
    (h1 : f₀' * Q ≠ 0) (h2 : f₁ * D ≠ 0) (h3 : f₂' * mu sigma 1 A * mu sigma 1 D ≠ 0) :
    topVal phi (f₂' * mu sigma 1 A * mu sigma 1 D) h3 ≤
      max (topVal phi (f₀' * Q) h1) (topVal phi (f₁ * D) h2) :=
  topVal_three_sum_le phi h1 h2 h3 (mahler_linear_three_term_general hF hP hQ hf₀ hf₂ hDAB)

/-! ## Pillar 2: Constructive Carrying Capacity, 4-Line Division-Free Stochastic Contraction,
    and All-`d` Sign-Agnostic Contracting-Conjugate Bounds -/

/-- **Constructive carrying capacity** — no `SplitData`, no extreme values, no growth bound, no
`IsPisotPoly`. Given ANY chain `C₀`, ANY multiplier `B`, a persistent tile `W₀` of `B • C₀` at level
`k₀`, and `R : ℕ → Lau n` such that `μₖ B • inflᵏ C₀ - (B * R k) • C₀` is slow for every `k`:
`capConst C₀ k₀ W₀ · βᵏ ≤ wt 1 (B * R k)` at every `k`. The tile inflates to `βᵏ` length, covered by
the bounded persistent hulls of the copies `mon v • C₀`, `v ∈ supp (B * R k)` (`TileChains.capacity_wt`). -/
theorem carrying_capacity_of_slow {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n} {B : Lau n}
    {k₀ : ℕ} {W₀ : ResetBranching.Tile n} (p₀ : Persistent sigma ell (B • C₀) k₀ W₀) (R : ℕ → Lau n)
    (hslow : ∀ k, Slow sigma ell (mu sigma k B • infl sigma k C₀ - (B * R k) • C₀)) (k : ℕ) :
    capConst beta ell C₀ k₀ W₀ * beta ^ k ≤ wt (fun _ => 1) (B * R k) :=
  capacity_wt lengths hb p₀ k _ (hslow k)

/-- Corollary: `β ≤ wt 1 r₀` directly from `carrying_capacity_of_slow` (no `SplitData`). -/
theorem carrying_capacity_base_le {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n} {B r₀ : Lau n}
    (hnotSlow : ¬ Slow sigma ell (B • C₀))
    (hslow : ∀ k, Slow sigma ell (mu sigma k B • infl sigma k C₀ - (B * muProd sigma r₀ k) • C₀)) :
    beta ≤ wt (fun _ => 1) r₀ := by
  obtain ⟨k₀, W₀, p₀⟩ := not_slow_iff.mp hnotSlow
  have hcap := carrying_capacity_of_slow lengths hb p₀ (muProd sigma r₀) hslow
  refine le_of_capacity (capConst_pos lengths hb C₀ k₀ W₀) hb (wt_nonneg one_pos' r₀) (W := wt (fun _ => 1) B) fun k _ => ?_
  exact (hcap k).trans ((wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _).trans
    (mul_le_mul_of_nonneg_left (wt_muProd_le sigma r₀ k) (wt_nonneg one_pos' B)))

/-- **4-line division-free stochastic contraction** for ALL `t : ℝ` and ALL `sigma` with
`LengthVec beta ell` (`0 < beta`) — ZERO `IsPisotPoly`, ZERO `SplitData`, ZERO `Slow`, ZERO `t ≠ 0`! -/
theorem stochastic_col_sum {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (t : ℝ) (b : Fin n) :
    ∑ a : Fin n, |Real.exp (t * ell a) - 1| *
      ((sigma.img b).zipIdx.filter (fun p => p.1 = a) |>.map
        (fun p => Real.exp (t * observedLength ell (ab ((sigma.img b).take p.2))))).sum =
      |Real.exp (t * (beta * ell b)) - 1| := by
  classical
  have hobs_cons : ∀ (c : Fin n) (ws : List (Fin n)),
      observedLength ell (ab (c :: ws)) = ell c + observedLength ell (ab ws) := by
    intro c ws
    have h1 : ∀ i : Fin n, ab (c :: ws) i = (if i = c then 1 else 0) + ab ws i := by
      intro i
      simp only [ab, List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases h : c = i
      · subst h; simp [add_comm]
      · simp [h, Ne.symm h]
    simp only [observedLength, h1, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      mul_add, Finset.sum_add_distrib]
    have hsingle : ∑ i : Fin n, ell i * (if i = c then (1 : ℝ) else 0) = ell c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hsingle]
  have hobs_len : ∀ w : List (Fin n), observedLength ell (ab w) = len ell w := by
    intro w
    induction w with
    | nil => simp [ab, observedLength, len]
    | cons c ws ih => rw [hobs_cons, ih]; simp [len]
  have hstep : ∀ w : List (Fin n),
      ∑ a : Fin n, (Real.exp (t * ell a) - 1) *
        ((w.zipIdx.filter (fun p => p.1 = a)).map
          (fun p => Real.exp (t * observedLength ell (ab (w.take p.2))))).sum =
        Real.exp (t * observedLength ell (ab w)) - 1 := by
    intro w
    induction w with
    | nil => simp [ab, observedLength]
    | cons c ws ih =>
      have hsplit : ∀ a : Fin n,
          (((c :: ws).zipIdx.filter (fun p => p.1 = a)).map
            (fun p => Real.exp (t * observedLength ell (ab ((c :: ws).take p.2))))).sum =
          (if c = a then 1 else 0) +
            Real.exp (t * ell c) *
              ((ws.zipIdx.filter (fun p => p.1 = a)).map
                (fun p => Real.exp (t * observedLength ell (ab (ws.take p.2))))).sum := by
        intro a
        rw [List.zipIdx_cons', List.filter_cons]
        have htail :
            (((ws.zipIdx.map (Prod.map id (fun x => x + 1))).filter (fun p => p.1 = a)).map
              (fun p => Real.exp (t * observedLength ell (ab ((c :: ws).take p.2))))).sum =
            Real.exp (t * ell c) *
              ((ws.zipIdx.filter (fun p => p.1 = a)).map
                (fun p => Real.exp (t * observedLength ell (ab (ws.take p.2))))).sum := by
          rw [List.filter_map, List.map_map, ← List.sum_map_mul_left]
          refine congrArg List.sum ?_
          apply List.map_congr_left
          rintro ⟨x, k⟩ _
          simp only [Function.comp_apply, Prod.map_apply, List.take_succ_cons]
          rw [hobs_cons, mul_add, Real.exp_add]
        by_cases hca : c = a
        · subst hca
          simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons, List.take_zero]
          have h0 : Real.exp (t * observedLength ell (ab [])) = 1 := by simp [ab, observedLength]
          rw [h0, htail]
        · simp only [decide_eq_false_iff_not.mpr hca, Bool.false_eq_true, ↓reduceIte,
            if_neg hca, zero_add]
          exact htail
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      have hfirst : ∑ a : Fin n, (Real.exp (t * ell a) - 1) * (if c = a then (1 : ℝ) else 0) =
          Real.exp (t * ell c) - 1 := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro a _ ha; simp [ha.symm]
        · simp
      have hsecond : ∑ a : Fin n, (Real.exp (t * ell a) - 1) *
          (Real.exp (t * ell c) * ((ws.zipIdx.filter (fun p => p.1 = a)).map
            (fun p => Real.exp (t * observedLength ell (ab (ws.take p.2))))).sum) =
          Real.exp (t * ell c) * (Real.exp (t * observedLength ell (ab ws)) - 1) := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfirst, hsecond, hobs_cons, mul_add, Real.exp_add]
      ring
  have hlen : observedLength ell (ab (sigma.img b)) = beta * ell b := by
    rw [hobs_len]
    exact sigma.len_img lengths b
  have hraw := hstep (sigma.img b)
  rw [hlen] at hraw
  have hbpos : 0 ≤ beta * ell b := by
    rw [← hlen]
    unfold observedLength
    refine Finset.sum_nonneg fun i _ => ?_
    have hi : (0 : ℝ) ≤ (ab (sigma.img b) i : ℝ) := by
      simp only [ab, Int.cast_natCast]; exact Nat.cast_nonneg _
    exact mul_nonneg (lengths.1 i).le hi
  rcases le_total 0 t with ht | ht
  · have hpos : ∀ a, 0 ≤ Real.exp (t * ell a) - 1 := fun a =>
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (lengths.1 a).le))
    have hposb' : 0 ≤ Real.exp (t * (beta * ell b)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hbpos))
    simp only [abs_of_nonneg (hpos _), abs_of_nonneg hposb']
    exact hraw
  · have hneg : ∀ a, Real.exp (t * ell a) - 1 ≤ 0 := fun a =>
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (lengths.1 a).le))
    have hnegb : Real.exp (t * (beta * ell b)) - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hbpos))
    simp only [abs_of_nonpos (hneg _), abs_of_nonpos hnegb]
    have hneg_raw : ∑ a : Fin n, -(Real.exp (t * ell a) - 1) *
        ((sigma.img b).zipIdx.filter (fun p => p.1 = a) |>.map
          (fun p => Real.exp (t * observedLength ell (ab ((sigma.img b).take p.2))))).sum =
        -(Real.exp (t * (beta * ell b)) - 1) := by
      rw [← hraw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    exact hneg_raw

/-- **4-line division-free `ℓ¹`-contraction** for ANY `t : ℝ` and ANY vector `w : Fin n → ℝ`. -/
theorem stochastic_contraction_all_real {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (t : ℝ) (w : Fin n → ℝ) :
    let A : Matrix (Fin n) (Fin n) ℝ := fun a b =>
      ((sigma.img b).zipIdx.filter (fun p => p.1 = a) |>.map
        (fun p => Real.exp (t * observedLength ell (ab ((sigma.img b).take p.2))))).sum
    ∑ a : Fin n, |Real.exp (t * ell a) - 1| * |(A *ᵥ w) a| ≤
      ∑ b : Fin n, |Real.exp (t * (beta * ell b)) - 1| * |w b| := by
  intro A
  have hA0 : ∀ a b, 0 ≤ A a b := fun a b =>
    List.sum_nonneg (fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact (Real.exp_pos _).le)
  calc ∑ a : Fin n, |Real.exp (t * ell a) - 1| * |(A *ᵥ w) a|
      ≤ ∑ a : Fin n, |Real.exp (t * ell a) - 1| * ∑ b : Fin n, A a b * |w b| := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(A *ᵥ w) a| = |∑ b : Fin n, A a b * w b| := rfl
          _ ≤ ∑ b : Fin n, |A a b * w b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin n, A a b * |w b| := by
              refine Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (hA0 a b)]
    _ = ∑ b : Fin n, (∑ a : Fin n, |Real.exp (t * ell a) - 1| * A a b) * |w b| := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ b : Fin n, |Real.exp (t * (beta * ell b)) - 1| * |w b| := by
        refine Finset.sum_congr rfl fun b _ => by rw [stochastic_col_sum lengths t b]

/-- **All-`d`, sign-agnostic contracting-conjugate diameter bound** (unified for ALL `lam : ℝ`,
covering both `0 < lam < 1` and negative units/non-units `-1 < lam < 0` without squaring `σ`):
from `M_s + M_V ≤ M_B + max (lam * M_V) (lam * m_V)` and `m_B + min (lam * M_V) (lam * m_V) ≤ m_s + m_V`,
we get `(1 - |lam|) * (M_V - m_V) + (M_s - m_s) ≤ M_B - m_B`. -/
theorem contracting_diam_bound {lam M_V m_V M_s m_s M_B m_B : ℝ} (hVm : m_V ≤ M_V)
    (hmax : M_s + M_V ≤ M_B + max (lam * M_V) (lam * m_V))
    (hmin : m_B + min (lam * M_V) (lam * m_V) ≤ m_s + m_V) :
    (1 - |lam|) * (M_V - m_V) + (M_s - m_s) ≤ M_B - m_B := by
  rcases le_total 0 lam with hlam | hlam
  · have h1 : lam * m_V ≤ lam * M_V := mul_le_mul_of_nonneg_left hVm hlam
    rw [max_eq_left h1] at hmax
    rw [min_eq_right h1] at hmin
    rw [abs_of_nonneg hlam]
    linarith
  · have h1 : lam * M_V ≤ lam * m_V := mul_le_mul_of_nonpos_left hVm hlam
    rw [max_eq_right h1] at hmax
    rw [min_eq_left h1] at hmin
    rw [abs_of_nonpos hlam]
    linarith

/-! ## Pillar 3: Non-Unit Finite-Place Coset Identity -/

/-- Character evaluation `Lau n →+* ℂ` for any additive character `χ : (Fin n → ℤ) → ℂ`. -/
noncomputable def evalChar (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) : Lau n →+* ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ)
    { toFun := fun v => χ (Multiplicative.toAdd v)
      map_one' := h0
      map_mul' := fun v w => hadd (Multiplicative.toAdd v) (Multiplicative.toAdd w) }

theorem evalChar_apply (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) (f : Lau n) :
    evalChar χ h0 hadd f = f.coeff.sum (fun v c => (c : ℂ) * χ v) := by
  let ψ : Lau n →ₐ[ℤ] ℂ := AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ)
    { toFun := fun v => χ (Multiplicative.toAdd v)
      map_one' := h0
      map_mul' := fun v w => hadd (Multiplicative.toAdd v) (Multiplicative.toAdd w) }
  change ψ f = _
  simp only [ψ, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  rfl

theorem evalChar_mu {sigma : Subst n} (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) (p : ℕ) (f : Lau n) :
    evalChar χ h0 hadd (mu sigma p f) =
      f.coeff.sum (fun v c => (c : ℂ) * χ ((sigma.mat ^ p) *ᵥ v)) := by
  rw [evalChar_apply, mu_coeff, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]

theorem evalChar_norm_le_wt (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) (hunit : ∀ v, ‖χ v‖ = 1) (f : Lau n) :
    ‖evalChar χ h0 hadd f‖ ≤ wt (fun _ => 1) f := by
  rw [evalChar_apply, Finsupp.sum]
  refine (norm_sum_le _ _).trans ?_
  unfold wt
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_mul, hunit v, mul_one, mul_one, Complex.norm_intCast]

/-- **Non-unit finite-place coset identity**: if `A_σ · mu₁(S) = s · S`, `ev₁(S) = 0`, and
`χ (M *ᵥ v) = 1` for all `v`, then `evalChar χ s * evalChar χ (S a) = 0` for all `a`. -/
theorem coset_char_kill {sigma : Subst n} {A : Matrix (Fin n) (Fin n) (Lau n)}
    {S : Fin n → Lau n} {s : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a)
    (hevS : ∀ b, (S b).coeff.sum (fun _ c => (c : ℂ)) = 0)
    (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w)
    (hχM : ∀ v, χ (sigma.mat *ᵥ v) = 1) (a : Fin n) :
    evalChar χ h0 hadd s * evalChar χ h0 hadd (S a) = 0 := by
  have hmu : ∀ b, evalChar χ h0 hadd (mu sigma 1 (S b)) = 0 := by
    intro b
    rw [evalChar_mu, ← hevS b]
    refine Finsupp.sum_congr fun v _ => ?_
    simp [pow_one, hχM v]
  have h := congrArg (evalChar χ h0 hadd) (heig a)
  rw [map_mul, map_sum] at h
  have hzero : ∑ b : Fin n, evalChar χ h0 hadd (A a b * mu sigma 1 (S b)) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [map_mul, hmu b, mul_zero]
  rw [hzero] at h
  exact h.symm

/-- **Real Laplace evaluation ring hom** `Lau n →+* ℝ` along ANY additive functional `phi`
(works for expanding `ell` AND all contracting real conjugates `ell_λ`, all `d ≥ 2`). -/
noncomputable def lapEval (phi : (Fin n → ℤ) → ℝ) (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (t : ℝ) : Lau n →+* ℝ :=
  AddMonoidAlgebra.lift ℤ ℝ (Fin n → ℤ)
    { toFun := fun v => Real.exp (t * phi (Multiplicative.toAdd v))
      map_one' := by
        have h0 : phi 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
        simp [toAdd_one, h0]
      map_mul' := fun v w => by
        change Real.exp (t * phi (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [hadd, mul_add, Real.exp_add] }

theorem lapEval_apply (phi : (Fin n → ℤ) → ℝ) (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (t : ℝ) (f : Lau n) :
    lapEval phi hadd t f = f.coeff.sum (fun v c => (c : ℝ) * Real.exp (t * phi v)) := by
  have h0 : phi 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
  let ψ : Lau n →ₐ[ℤ] ℝ := AddMonoidAlgebra.lift ℤ ℝ (Fin n → ℤ)
    { toFun := fun v => Real.exp (t * phi (Multiplicative.toAdd v))
      map_one' := by simp [toAdd_one, h0]
      map_mul' := fun v w => by
        change Real.exp (t * phi (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [hadd, mul_add, Real.exp_add] }
  change ψ f = _
  simp only [ψ, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  rfl

/-- **Laplace-Mahler conjugation identity**: along ANY eigenfunctional `phi (M *ᵥ v) = lam * phi v`
(expanding OR contracting, positive OR negative), `lapEval phi t (mu₁ A) = lapEval phi (lam * t) A`. -/
theorem lapEval_mu_one {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ)
    (hadd : ∀ u v, phi (u + v) = phi u + phi v) {lam : ℝ}
    (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v) (t : ℝ) (A : Lau n) :
    lapEval phi hadd t (mu sigma 1 A) = lapEval phi hadd (lam * t) A := by
  rw [lapEval_apply, lapEval_apply, mu_coeff, pow_one,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  refine Finsupp.sum_congr fun v _ => ?_
  rw [hscale v]; ring_nf

/-- **All-`d` Laplace eigen-equation**: `A_σ · mu₁(S) = s · S` maps directly to
`∑ b, lap(t, A a b) * lap(lam * t, S b) = lap(t, s) * lap(t, S a)` for ALL `t : ℝ`. -/
theorem lapEval_eig {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ)
    (hadd : ∀ u v, phi (u + v) = phi u + phi v) {lam : ℝ}
    (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    {A : Matrix (Fin n) (Fin n) (Lau n)} {S : Fin n → Lau n} {s : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a) (t : ℝ) (a : Fin n) :
    ∑ b, lapEval phi hadd t (A a b) * lapEval phi hadd (lam * t) (S b) =
      lapEval phi hadd t s * lapEval phi hadd t (S a) := by
  have h := congrArg (lapEval phi hadd t) (heig a)
  rw [map_sum, map_mul] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, lapEval_mu_one phi hadd hscale t (S b)]

/-- Helper: support of a finite sum of Laurent polynomials is contained in the union of supports. -/
theorem coeff_support_sum_subset {ι : Type*} (F : Finset ι) (f : ι → Lau n) {v : Fin n → ℤ}
    (hv : v ∈ (∑ i ∈ F, f i).coeff.support) :
    ∃ i ∈ F, v ∈ (f i).coeff.support := by
  classical
  have hnz : (∑ i ∈ F, f i).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have hsum : ∀ G : Finset ι, (∑ i ∈ G, f i).coeff v = ∑ i ∈ G, (f i).coeff v := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsum F] at hnz
  obtain ⟨i, hi, hiz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  exact ⟨i, hi, Finsupp.mem_support_iff.mpr hiz⟩

/-- Helper: every exponent in `A * mu₁ B` is `u + M *ᵥ w` with `u ∈ supp A`, `w ∈ supp B`. -/
theorem coeff_support_mul_mu_one {sigma : Subst n} {A B : Lau n} {v : Fin n → ℤ}
    (hv : v ∈ (A * mu sigma 1 B).coeff.support) :
    ∃ u ∈ A.coeff.support, ∃ w ∈ B.coeff.support, u + sigma.mat *ᵥ w = v := by
  classical
  have hnz : (A * mu sigma 1 B).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hnz
  obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Finsupp.sum] at hu'
  obtain ⟨z, hz, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu'
  have huz : u + z = v := by by_contra hne; simp [hne] at hz'
  have hz'supp : z ∈ (Finsupp.mapDomain (fun w => sigma.mat *ᵥ w) B.coeff).support := by
    have hc : (mu sigma 1 B).coeff = Finsupp.mapDomain (fun w => sigma.mat *ᵥ w) B.coeff := by
      rw [mu_coeff]; simp only [pow_one]
    rwa [← hc]
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz'supp)
  exact ⟨u, hu, w, hw, huz⟩

/-- **All-`d`, sign-agnostic contracting-conjugate matrix-eigenvector diameter bound**:
for ANY `r ≥ 1` (e.g. `r = n` for `d = 2` or `r = C(n, d-1)` for general Plücker `⋀^{d-1} A_σ`),
ANY eigen-equation `A · mu₁(S) = s · S`, and ANY additive eigenfunctional `φ(M v) = λ φ(v)`
(positive OR negative `λ`, zero `SplitData`, zero `IsPisotPoly`),
`(1 - |λ|) * (M_S - m_S) + diam φ s ≤ M_A - m_A`. -/
theorem contracting_eig_diam_bound {sigma : Subst n} {r : ℕ}
    {phi : (Fin n → ℤ) → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {lam : ℝ} (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    {A : Matrix (Fin r) (Fin r) (Lau n)} {S : Fin r → Lau n} {s : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a)
    (hs : s ≠ 0)
    (hinjs : ∀ v ∈ s.coeff.support, ∀ w ∈ s.coeff.support, phi v = phi w → v = w)
    (hinjS : ∀ a, ∀ v ∈ (S a).coeff.support, ∀ w ∈ (S a).coeff.support, phi v = phi w → v = w)
    (hinjsS : ∀ a, ∀ v ∈ (s * S a).coeff.support, ∀ w ∈ (s * S a).coeff.support, phi v = phi w → v = w)
    {M_S m_S M_A m_A : ℝ} (hSm : m_S ≤ M_S)
    (hA_bnd : ∀ a b, ∀ v ∈ (A a b).coeff.support, m_A ≤ phi v ∧ phi v ≤ M_A)
    (hS_bnd : ∀ b, ∀ v ∈ (S b).coeff.support, m_S ≤ phi v ∧ phi v ≤ M_S)
    (hM_att : ∃ a, ∃ hSa : S a ≠ 0, topVal phi (S a) hSa = M_S)
    (hm_att : ∃ a, ∃ hSa : S a ≠ 0, -topVal (fun v => -phi v) (S a) hSa = m_S) :
    (1 - |lam|) * (M_S - m_S) + diam phi s hs ≤ M_A - m_A := by
  have hmax : topVal phi s hs + M_S ≤ M_A + max (lam * M_S) (lam * m_S) := by
    obtain ⟨a, hSa, htop⟩ := hM_att
    obtain ⟨hsSa, hval, _, _⟩ := topVal_mul_and_coeff hadd hs hSa hinjs (hinjS a) (hinjsS a)
    obtain ⟨v, hv, ev⟩ := exists_topVal phi hsSa
    rw [← heig a] at hv
    obtain ⟨b, _, hvb⟩ := coeff_support_sum_subset Finset.univ _ hv
    obtain ⟨u, hu, w, hw, rfl⟩ := coeff_support_mul_mu_one hvb
    rw [hadd, hscale] at ev
    have huM := (hA_bnd a b u hu).2
    have hwb := hS_bnd b w hw
    have hlam_le : lam * phi w ≤ max (lam * M_S) (lam * m_S) := by
      rcases le_total 0 lam with h0 | h0
      · exact (mul_le_mul_of_nonneg_left hwb.2 h0).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_left hwb.1 h0).trans (le_max_right _ _)
    linarith
  have hmin : m_A + min (lam * M_S) (lam * m_S) ≤ -topVal (fun v => -phi v) s hs + m_S := by
    obtain ⟨a, hSa, hbot⟩ := hm_att
    have hadd' : ∀ u v, -phi (u + v) = -phi u + -phi v := fun u v => by rw [hadd]; ring
    have hinjs' : ∀ v ∈ s.coeff.support, ∀ w ∈ s.coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjs v hv w hw (neg_inj.mp h)
    have hinjSa' : ∀ v ∈ (S a).coeff.support, ∀ w ∈ (S a).coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjS a v hv w hw (neg_inj.mp h)
    have hinjsSa' : ∀ v ∈ (s * S a).coeff.support, ∀ w ∈ (s * S a).coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjsS a v hv w hw (neg_inj.mp h)
    obtain ⟨hsSa, hval, _, _⟩ := topVal_mul_and_coeff hadd' hs hSa hinjs' hinjSa' hinjsSa'
    obtain ⟨v, hv, ev⟩ := exists_topVal (fun u => -phi u) hsSa
    rw [← heig a] at hv
    obtain ⟨b, _, hvb⟩ := coeff_support_sum_subset Finset.univ _ hv
    obtain ⟨u, hu, w, hw, rfl⟩ := coeff_support_mul_mu_one hvb
    have hφ : -phi (u + sigma.mat *ᵥ w) = -(phi u + lam * phi w) := by rw [hadd, hscale]
    have hum := (hA_bnd a b u hu).1
    have hwb := hS_bnd b w hw
    have hlam_ge : min (lam * M_S) (lam * m_S) ≤ lam * phi w := by
      rcases le_total 0 lam with h0 | h0
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hwb.1 h0)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left hwb.2 h0)
    linarith
  have h := contracting_diam_bound hSm hmax hmin
  unfold diam
  linarith

/-- **All-`d` expanding-direction tile-shifted eigen-bound**:
for `A · mu₁(S) = s · S` along an expanding eigenfunctional `φ(M v) = β φ(v)` with tile offsets
`c : Fin r → ℝ` satisfying `0 ≤ φ u` and `φ u + c a ≤ β * c b` for all `u ∈ supp(A a b)`,
we get `diam φ s ≤ (β - 1) * (U - L)`. -/
theorem expanding_eig_diam_bound {sigma : Subst n} {r : ℕ}
    {phi : (Fin n → ℤ) → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {beta : ℝ} (hb : 0 ≤ beta) (hscale : ∀ v, phi (sigma.mat *ᵥ v) = beta * phi v)
    {A : Matrix (Fin r) (Fin r) (Lau n)} {S : Fin r → Lau n} {s : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a)
    (hs : s ≠ 0)
    (hinjs : ∀ v ∈ s.coeff.support, ∀ w ∈ s.coeff.support, phi v = phi w → v = w)
    (hinjS : ∀ a, ∀ v ∈ (S a).coeff.support, ∀ w ∈ (S a).coeff.support, phi v = phi w → v = w)
    (hinjsS : ∀ a, ∀ v ∈ (s * S a).coeff.support, ∀ w ∈ (s * S a).coeff.support, phi v = phi w → v = w)
    (c : Fin r → ℝ) {U L : ℝ}
    (hA_bnd : ∀ a b, ∀ u ∈ (A a b).coeff.support, 0 ≤ phi u ∧ phi u + c a ≤ beta * c b)
    (hS_bnd : ∀ b, ∀ w ∈ (S b).coeff.support, L ≤ phi w ∧ phi w + c b ≤ U)
    (hU_att : ∃ a, ∃ hSa : S a ≠ 0, topVal phi (S a) hSa + c a = U)
    (hL_att : ∃ a, ∃ hSa : S a ≠ 0, -topVal (fun v => -phi v) (S a) hSa = L) :
    diam phi s hs ≤ (beta - 1) * (U - L) := by
  have htop : topVal phi s hs + U ≤ beta * U := by
    obtain ⟨a, hSa, hU⟩ := hU_att
    obtain ⟨hsSa, hval, _, _⟩ := topVal_mul_and_coeff hadd hs hSa hinjs (hinjS a) (hinjsS a)
    obtain ⟨v, hv, ev⟩ := exists_topVal phi hsSa
    rw [← heig a] at hv
    obtain ⟨b, _, hvb⟩ := coeff_support_sum_subset Finset.univ _ hv
    obtain ⟨u, hu, w, hw, rfl⟩ := coeff_support_mul_mu_one hvb
    rw [hadd, hscale] at ev
    have hu' := (hA_bnd a b u hu).2
    have hw' := (hS_bnd b w hw).2
    have hmul : beta * (phi w + c b) ≤ beta * U := mul_le_mul_of_nonneg_left hw' hb
    linarith
  have hbot : beta * L ≤ -topVal (fun v => -phi v) s hs + L := by
    obtain ⟨a, hSa, hL⟩ := hL_att
    have hadd' : ∀ u v, -phi (u + v) = -phi u + -phi v := fun u v => by rw [hadd]; ring
    have hinjs' : ∀ v ∈ s.coeff.support, ∀ w ∈ s.coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjs v hv w hw (neg_inj.mp h)
    have hinjSa' : ∀ v ∈ (S a).coeff.support, ∀ w ∈ (S a).coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjS a v hv w hw (neg_inj.mp h)
    have hinjsSa' : ∀ v ∈ (s * S a).coeff.support, ∀ w ∈ (s * S a).coeff.support, -phi v = -phi w → v = w :=
      fun v hv w hw h => hinjsS a v hv w hw (neg_inj.mp h)
    obtain ⟨hsSa, hval, _, _⟩ := topVal_mul_and_coeff hadd' hs hSa hinjs' hinjSa' hinjsSa'
    obtain ⟨v, hv, ev⟩ := exists_topVal (fun u => -phi u) hsSa
    rw [← heig a] at hv
    obtain ⟨b, _, hvb⟩ := coeff_support_sum_subset Finset.univ _ hv
    obtain ⟨u, hu, w, hw, rfl⟩ := coeff_support_mul_mu_one hvb
    have hφ : -phi (u + sigma.mat *ᵥ w) = -(phi u + beta * phi w) := by rw [hadd, hscale]
    have hu0 := (hA_bnd a b u hu).1
    have hw0 := (hS_bnd b w hw).1
    have hmul : beta * L ≤ beta * phi w := mul_le_mul_of_nonneg_left hw0 hb
    linarith
  unfold diam
  linarith

/-- **All-`d` contracting Laplace zero-freeness**: if `0 < lam < 1`, `A(t) *ᵥ S(lam * t) = s(t) • S(t)`,
`A(t)` is nonnegative with a positive entry in every row, `s(t) > 0` for all `t > 0`, and
`S(t) > 0` for small `t ∈ (0, δ)`, then `S(t) > 0` for ALL `t > 0` (zero positive real zeros!). -/
theorem lapEval_pos_of_small_pos {sigma : Subst n}
    {phi : (Fin n → ℤ) → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    {A : Matrix (Fin n) (Fin n) (Lau n)} {S : Fin n → Lau n} {s : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma 1 (S b) = s * S a)
    (hA_nonneg : ∀ t > 0, ∀ a b, 0 ≤ lapEval phi hadd t (A a b))
    (hA_rowpos : ∀ t > 0, ∀ a, ∃ b, 0 < lapEval phi hadd t (A a b))
    (hs_pos : ∀ t > 0, 0 < lapEval phi hadd t s)
    {δ : ℝ} (hδ : 0 < δ)
    (hS_small : ∀ t, 0 < t → t < δ → ∀ a, 0 < lapEval phi hadd t (S a)) :
    ∀ t > 0, ∀ a, 0 < lapEval phi hadd t (S a) := by
  have hstep : ∀ k : ℕ, ∀ t > 0, lam ^ k * t < δ → ∀ a, 0 < lapEval phi hadd t (S a) := by
    intro k
    induction k with
    | zero =>
      intro t ht hlt a
      rw [pow_zero, one_mul] at hlt
      exact hS_small t ht hlt a
    | succ k ih =>
      intro t ht hlt a
      have hlt' : lam ^ k * (lam * t) < δ := by
        have : lam ^ k * (lam * t) = lam ^ (k + 1) * t := by rw [pow_succ]; ring
        rwa [this]
      have hprev : ∀ b, 0 < lapEval phi hadd (lam * t) (S b) :=
        ih (lam * t) (mul_pos hlam0 ht) hlt'
      have heq := lapEval_eig phi hadd hscale heig t a
      obtain ⟨b₀, hb₀⟩ := hA_rowpos t ht a
      have hsum_pos : 0 < ∑ b, lapEval phi hadd t (A a b) * lapEval phi hadd (lam * t) (S b) := by
        refine Finset.sum_pos' (fun b _ => mul_nonneg (hA_nonneg t ht a b) (hprev b).le) ?_
        exact ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (hprev b₀)⟩
      rw [heq] at hsum_pos
      exact pos_of_mul_pos_right hsum_pos (hs_pos t ht).le
  intro t ht a
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht) hlam1
  exact hstep k t ht ((lt_div_iff₀ ht).mp hk) a

/-! ## Constructive Bridge: `L²` Carrying Capacity, Uniform Contracting Tube, and Periodic-Orbit Upper Bound -/

/-- **Constructive finite-sum Cauchy–Schwarz `L²` lower bound**:
if `c ≤ wt₁(F)` and `#supp(F) ≤ S` (`0 < S`, `0 ≤ c`), then `c² / S ≤ ∑_{v ∈ supp F} (F.coeff v)²`. -/
theorem l2_norm_ge_of_capacity_and_supp {F : Lau n} {c S : ℝ}
    (hc0 : 0 ≤ c) (hS0 : 0 < S)
    (hcap : c ≤ wt (fun _ => 1) F)
    (hsupp : (F.coeff.support.card : ℝ) ≤ S) :
    c ^ 2 / S ≤ ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) := by
  have hcs : (∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)| * 1) ^ 2 ≤
      (∑ _v ∈ F.coeff.support, (1 : ℝ) ^ 2) * ∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)| ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq F.coeff.support
      (fun _ => (1 : ℝ)) (fun v => |(F.coeff v : ℝ)|)
    simpa only [one_mul, mul_one] using h
  have hwt : wt (fun _ => 1) F = ∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)| * 1 := rfl
  have hcard : ∑ _v ∈ F.coeff.support, (1 : ℝ) ^ 2 = (F.coeff.support.card : ℝ) := by simp
  have hsq : ∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)| ^ 2 =
      ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun v _ => sq_abs _
  rw [← hwt, hcard, hsq] at hcs
  have hsum_nonneg : 0 ≤ ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc2 : c ^ 2 ≤ (wt (fun _ => 1) F) ^ 2 := pow_le_pow_left₀ hc0 hcap 2
  have hS_mul : (F.coeff.support.card : ℝ) * ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) ≤
      S * ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hsupp hsum_nonneg
  rw [div_le_iff₀ hS0]
  linarith

theorem diam_congr (phi : (Fin n → ℤ) → ℝ) {A A' : Lau n} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    diam phi A hA = diam phi A' hA' := by subst h; rfl

/-- Helper: `diam phi (mu sigma j A) = |lam|^j * diam phi A` for any eigenfunctional
`phi (M *ᵥ v) = lam * phi v` and any `j : ℕ`. -/
theorem diam_mu_pow_scale {sigma : Subst n} (phi : (Fin n → ℤ) → ℝ) {lam : ℝ}
    (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    (j : ℕ) {A : Lau n} (hA : A ≠ 0) (hMjA : mu sigma j A ≠ 0)
    (hinj : ∀ m < j, ∀ v ∈ (mu sigma m A).coeff.support, ∀ w ∈ (mu sigma m A).coeff.support,
      sigma.mat *ᵥ v = sigma.mat *ᵥ w → v = w) :
    diam phi (mu sigma j A) hMjA = |lam| ^ j * diam phi A hA := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact diam_congr phi (mu_zero_level A) hMjA hA
  | succ j ih =>
    have hcomp : mu sigma (j + 1) A = mu sigma 1 (mu sigma j A) :=
      (mu_comp sigma j 1 A).symm
    have hprev : mu sigma j A ≠ 0 := by
      intro h0
      apply hMjA
      rw [hcomp, h0, map_zero]
    have h1 : mu sigma 1 (mu sigma j A) ≠ 0 := by rwa [← hcomp]
    rw [diam_congr phi hcomp hMjA h1,
      diam_mu_one_scale phi hscale hprev h1 (hinj j (Nat.lt_succ_self j)),
      ih hprev (fun m hm => hinj m (Nat.lt_succ_of_lt hm)), pow_succ']
    ring

/-- **Exact 1D separated-set cardinality bound** (floor-bucket injection, 10 lines, zero sorting):
if every pair of distinct points in `S` has `δ ≤ |φ v - φ w|` (`0 < δ`) and `diam_φ(S) ≤ L`,
then `(S.card : ℝ) ≤ 1 + L / δ`. -/
theorem supp_card_le_of_spacing {S : Finset (Fin n → ℤ)} {phi : (Fin n → ℤ) → ℝ}
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → δ ≤ |phi v - phi w|)
    (hdiam : ∀ v ∈ S, ∀ w ∈ S, phi v - phi w ≤ L) :
    (S.card : ℝ) ≤ 1 + L / δ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ L / δ := div_nonneg hL hδ.le
    linarith
  obtain ⟨v₀, hv₀, hv₀_min⟩ : ∃ v₀ ∈ S, ∀ v ∈ S, phi v₀ ≤ phi v := by
    obtain ⟨v₀, hv₀, heq⟩ := Finset.exists_mem_eq_inf' hne phi
    exact ⟨v₀, hv₀, fun v hv => heq ▸ Finset.inf'_le phi hv⟩
  let bucket : (Fin n → ℤ) → ℕ := fun v => Nat.floor ((phi v - phi v₀) / δ)
  have hinj : Set.InjOn bucket S := by
    intro v hv w hw hEq
    by_contra hvw
    have hgap := hsep v hv w hw hvw
    have hnonneg_v : 0 ≤ (phi v - phi v₀) / δ := div_nonneg (sub_nonneg.mpr (hv₀_min v hv)) hδ.le
    have hnonneg_w : 0 ≤ (phi w - phi v₀) / δ := div_nonneg (sub_nonneg.mpr (hv₀_min w hw)) hδ.le
    rcases le_total (phi v) (phi w) with hle | hle
    · have hdiff : δ ≤ phi w - phi v := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hgap
      have h1 : (phi v - phi v₀) / δ + 1 ≤ (phi w - phi v₀) / δ := by
        rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have hfl : bucket v + 1 ≤ bucket w := by
        have := Nat.floor_mono h1
        rwa [Nat.floor_add_one hnonneg_v] at this
      omega
    · have hdiff : δ ≤ phi v - phi w := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
      have h1 : (phi w - phi v₀) / δ + 1 ≤ (phi v - phi v₀) / δ := by
        rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have hfl : bucket w + 1 ≤ bucket v := by
        have := Nat.floor_mono h1
        rwa [Nat.floor_add_one hnonneg_w] at this
      omega
  have hmaps : ∀ v ∈ S, bucket v ∈ Finset.range (Nat.floor (L / δ) + 1) := by
    intro v hv
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hdiam v hv v₀ hv₀) hδ.le)
  have hcard : S.card ≤ Nat.floor (L / δ) + 1 := by
    calc S.card = (S.image bucket).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Nat.floor (L / δ) + 1)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = Nat.floor (L / δ) + 1 := Finset.card_range _
  have hcast : (S.card : ℝ) ≤ (Nat.floor (L / δ) : ℝ) + 1 := by exact_mod_cast hcard
  have hfl : (Nat.floor (L / δ) : ℝ) ≤ L / δ := Nat.floor_le (div_nonneg hL hδ.le)
  linarith

/-- **End-to-end `L²` carrying-capacity bound in a separated tube**:
chains `supp_card_le_of_spacing` + `l2_norm_ge_of_capacity_and_supp`. -/
theorem l2_capacity_of_tube {F : Lau n} {phi : (Fin n → ℤ) → ℝ} {c δ L : ℝ}
    (hc0 : 0 ≤ c) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hcap : c ≤ wt (fun _ => 1) F)
    (hsep : ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, v ≠ w → δ ≤ |phi v - phi w|)
    (hdiam : ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, phi v - phi w ≤ L) :
    c ^ 2 / (1 + L / δ) ≤ ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
  l2_norm_ge_of_capacity_and_supp hc0 (by positivity) hcap
    (supp_card_le_of_spacing hδ hL hsep hdiam)

/-- Helper: support of a product `A * B` lies in any `AddSubmonoid` containing `supp A` and `supp B`. -/
theorem coeff_support_mul_submonoid (L : AddSubmonoid (Fin n → ℤ)) {A B : Lau n}
    (hA : ∀ v ∈ A.coeff.support, v ∈ L) (hB : ∀ v ∈ B.coeff.support, v ∈ L) :
    ∀ v ∈ (A * B).coeff.support, v ∈ L := by
  intro v hv
  have hnz : (A * B).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hnz
  obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Finsupp.sum] at hu'
  obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu'
  have heq : u + w = v := by by_contra hne; simp [hne] at hw'
  rw [← heq]
  exact L.add_mem (hA u hu) (hB w hw)

/-- Helper: support of `mu sigma j A` lies in any `M`-invariant `AddSubmonoid` containing `supp A`. -/
theorem coeff_support_mu_submonoid {sigma : Subst n} (L : AddSubmonoid (Fin n → ℤ))
    (hLM : ∀ v ∈ L, sigma.mat *ᵥ v ∈ L) (j : ℕ) {A : Lau n}
    (hA : ∀ v ∈ A.coeff.support, v ∈ L) :
    ∀ v ∈ (mu sigma j A).coeff.support, v ∈ L := by
  have hpow : ∀ m, ∀ v ∈ L, (sigma.mat ^ m) *ᵥ v ∈ L := by
    intro m
    induction m with
    | zero => intro v hv; simpa using hv
    | succ m ih =>
      intro v hv
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hLM _ (ih v hv)
  intro v hv
  rw [mu_coeff] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  exact hpow j u (hA u hu)

/-- **Uniform contracting-tube diameter bound for Mahler products** (sublattice-local: works on
any `M`-invariant sublattice `L` such as `L_P = {v | P *ᵥ v = v}`, where `phi` is injective on `L`
even when `det M = 0`!):
along any contracting eigenfunctional `φ(M v) = λ φ(v)` with `|λ| < 1`,
`diam φ (B * muProd σ r₀ k) ≤ diam φ B + diam φ r₀ / (1 - |λ|)` uniformly in `k`. -/
theorem mahler_tube_diam_bound {sigma : Subst n} {phi : (Fin n → ℤ) → ℝ}
    (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {lam : ℝ} (hlam : |lam| < 1) (hscale : ∀ v, phi (sigma.mat *ᵥ v) = lam * phi v)
    (L : AddSubmonoid (Fin n → ℤ)) (hLM : ∀ v ∈ L, sigma.mat *ᵥ v ∈ L)
    (hLinj : Set.InjOn phi L)
    (hLM_inj : Set.InjOn (fun v => sigma.mat *ᵥ v) L)
    {B r₀ : Lau n} (hB : B ≠ 0) (hr₀ : r₀ ≠ 0) (k : ℕ)
    (hBL : ∀ v ∈ B.coeff.support, v ∈ L) (hrL : ∀ v ∈ r₀.coeff.support, v ∈ L)
    (hmu_ne : ∀ j, mu sigma j r₀ ≠ 0) :
    ∃ hBR : B * muProd sigma r₀ k ≠ 0,
      diam phi (B * muProd sigma r₀ k) hBR ≤ diam phi B hB + diam phi r₀ hr₀ / (1 - |lam|) := by
  have hinjOf : ∀ {A : Lau n}, (∀ v ∈ A.coeff.support, v ∈ L) →
      ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support, phi v = phi w → v = w :=
    fun hAL v hv w hw h => hLinj (hAL v hv) (hAL w hw) h
  have hM_inj : ∀ j, ∀ v ∈ (mu sigma j r₀).coeff.support, ∀ w ∈ (mu sigma j r₀).coeff.support,
      sigma.mat *ᵥ v = sigma.mat *ᵥ w → v = w := fun j v hv w hw h =>
    hLM_inj (coeff_support_mu_submonoid L hLM j hrL v hv)
      (coeff_support_mu_submonoid L hLM j hrL w hw) h
  have hprod : ∀ m : ℕ, ∃ hR : muProd sigma r₀ m ≠ 0,
      (∀ v ∈ (muProd sigma r₀ m).coeff.support, v ∈ L) ∧
      diam phi (muProd sigma r₀ m) hR =
        (∑ j ∈ Finset.range m, |lam| ^ j) * diam phi r₀ hr₀ := by
    intro m
    induction m with
    | zero =>
      have h1 : (muProd sigma r₀ 0 : Lau n) = 1 := rfl
      have hne : (muProd sigma r₀ 0 : Lau n) ≠ 0 := by rw [h1]; exact one_ne_zero
      have hL1 : ∀ v ∈ (muProd sigma r₀ 0 : Lau n).coeff.support, v ∈ L := by
        intro v hv
        have hsingle : (muProd sigma r₀ 0 : Lau n) = AddMonoidAlgebra.single 0 1 := by rw [h1]; rfl
        rw [hsingle, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hv
        by_cases hv0 : v = 0
        · subst hv0; exact L.zero_mem
        · exact absurd (Finsupp.single_eq_of_ne hv0) hv
      refine ⟨hne, hL1, ?_⟩
      rw [Finset.range_zero, Finset.sum_empty, zero_mul]
      have hsingle : (muProd sigma r₀ 0 : Lau n) = AddMonoidAlgebra.single 0 1 := by rw [h1]; rfl
      exact (diam_eq_zero_iff_single hne (hinjOf hL1)).mpr ⟨0, 1, one_ne_zero, hsingle⟩
    | succ m ih =>
      obtain ⟨hRm, hLm, hdm⟩ := ih
      have hsucc : muProd sigma r₀ (m + 1) = muProd sigma r₀ m * mu sigma m r₀ := muProd_succ r₀ m
      have hLmu : ∀ v ∈ (mu sigma m r₀).coeff.support, v ∈ L :=
        coeff_support_mu_submonoid L hLM m hrL
      have hLmul : ∀ v ∈ (muProd sigma r₀ m * mu sigma m r₀).coeff.support, v ∈ L :=
        coeff_support_mul_submonoid L hLm hLmu
      obtain ⟨hmul, hdmul⟩ := diam_mul hadd hRm (hmu_ne m)
        (hinjOf hLm) (hinjOf hLmu) (hinjOf hLmul)
      have hne : muProd sigma r₀ (m + 1) ≠ 0 := by rwa [hsucc]
      have hLsucc : ∀ v ∈ (muProd sigma r₀ (m + 1)).coeff.support, v ∈ L := by
        rwa [hsucc]
      refine ⟨hne, hLsucc, ?_⟩
      rw [diam_congr phi hsucc hne hmul, hdmul, hdm,
        diam_mu_pow_scale phi hscale m hr₀ (hmu_ne m) (fun j _ => hM_inj j),
        Finset.sum_range_succ, add_mul]
  obtain ⟨hRk, hLRk, hdRk⟩ := hprod k
  have hLBR : ∀ v ∈ (B * muProd sigma r₀ k).coeff.support, v ∈ L :=
    coeff_support_mul_submonoid L hBL hLRk
  obtain ⟨hBR, hdBR⟩ := diam_mul hadd hB hRk (hinjOf hBL) (hinjOf hLRk) (hinjOf hLBR)
  refine ⟨hBR, ?_⟩
  rw [hdBR, hdRk]
  have hgeom : ∑ j ∈ Finset.range k, |lam| ^ j ≤ 1 / (1 - |lam|) := by
    have h1 : 0 < 1 - |lam| := sub_pos.mpr hlam
    have hsum : (∑ j ∈ Finset.range k, |lam| ^ j) * (1 - |lam|) = 1 - |lam| ^ k := by
      have := geom_sum_mul |lam| k
      linarith
    have hpow : 0 ≤ |lam| ^ k := pow_nonneg (abs_nonneg _) k
    rw [le_div_iff₀ h1]
    linarith
  have hd0 : 0 ≤ diam phi r₀ hr₀ := diam_nonneg phi hr₀
  have hmul_le : (∑ j ∈ Finset.range k, |lam| ^ j) * diam phi r₀ hr₀ ≤
      (1 / (1 - |lam|)) * diam phi r₀ hr₀ :=
    mul_le_mul_of_nonneg_right hgeom hd0
  linarith [show (1 / (1 - |lam|)) * diam phi r₀ hr₀ = diam phi r₀ hr₀ / (1 - |lam|) by ring]

/-- Helper: left Perron eigenvector identity `∑ a, ell a * (M^p) a b = β^p * ell b`. -/
theorem left_eigen_pow {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (p : ℕ) (b : Fin n) :
    ∑ a : Fin n, ell a * ((sigma.mat ^ p) a b : ℝ) = beta ^ p * ell b := by
  have h := ell_pow_hom lengths p (Pi.single b 1)
  have h1 : observedLength ell (Pi.single b 1) = ell b := by
    simp only [observedLength]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · simp
  have h2 : observedLength ell ((sigma.mat ^ p) *ᵥ Pi.single b 1) =
      ∑ a : Fin n, ell a * ((sigma.mat ^ p) a b : ℝ) := by
    simp only [observedLength, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · simp
  rw [← h2, h, h1]

/-- **Constructive periodic-character spectral upper bound (exact bridge)**:
for ANY `M^p`-periodic unit-modulus character `χ`, ANY eigen-equation `A · μ_p(S) = R · S`
with `∀ a b, wt₁(A a b) ≤ (M^p) a b`, and positive Perron lengths `ell`, whenever
`∃ a, evalChar χ (S a) ≠ 0`, we have **`‖evalChar χ R‖ ≤ β^p`**. -/
theorem periodic_char_eig_bound {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (p : ℕ)
    {A : Matrix (Fin n) (Fin n) (Lau n)} {S : Fin n → Lau n} {R : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma p (S b) = R * S a)
    (hA_wt : ∀ a b, wt (fun _ => 1) (A a b) ≤ ((sigma.mat ^ p) a b : ℝ))
    (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w)
    (hunit : ∀ v, ‖χ v‖ = 1)
    (hper : ∀ v, χ ((sigma.mat ^ p) *ᵥ v) = χ v)
    (hSne : ∃ a, evalChar χ h0 hadd (S a) ≠ 0) :
    ‖evalChar χ h0 hadd R‖ ≤ beta ^ p := by
  have hmu_fix : ∀ f : Lau n, evalChar χ h0 hadd (mu sigma p f) = evalChar χ h0 hadd f := fun f => by
    rw [evalChar_mu, evalChar_apply]
    exact Finsupp.sum_congr fun v _ => by rw [hper v]
  have hrow : ∀ a : Fin n,
      ‖evalChar χ h0 hadd R‖ * ‖evalChar χ h0 hadd (S a)‖ ≤
        ∑ b : Fin n, ((sigma.mat ^ p) a b : ℝ) * ‖evalChar χ h0 hadd (S b)‖ := by
    intro a
    have h := congrArg (evalChar χ h0 hadd) (heig a)
    rw [map_mul, map_sum] at h
    rw [← norm_mul, ← h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [map_mul, hmu_fix (S b), norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((evalChar_norm_le_wt χ h0 hadd hunit (A a b)).trans (hA_wt a b)) (norm_nonneg _)
  have hpos : 0 < ∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖ := by
    obtain ⟨a₀, ha₀⟩ := hSne
    refine Finset.sum_pos' (fun a _ => mul_nonneg (lengths.1 a).le (norm_nonneg _)) ?_
    exact ⟨a₀, Finset.mem_univ a₀, mul_pos (lengths.1 a₀) (norm_pos_iff.mpr ha₀)⟩
  have htotal : ‖evalChar χ h0 hadd R‖ * (∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖) ≤
      beta ^ p * (∑ b : Fin n, ell b * ‖evalChar χ h0 hadd (S b)‖) := by
    calc ‖evalChar χ h0 hadd R‖ * (∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖)
        = ∑ a : Fin n, ell a * (‖evalChar χ h0 hadd R‖ * ‖evalChar χ h0 hadd (S a)‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : Fin n, ell a * ∑ b : Fin n, ((sigma.mat ^ p) a b : ℝ) * ‖evalChar χ h0 hadd (S b)‖ :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (lengths.1 a).le
      _ = ∑ b : Fin n, (∑ a : Fin n, ell a * ((sigma.mat ^ p) a b : ℝ)) * ‖evalChar χ h0 hadd (S b)‖ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      _ = ∑ b : Fin n, (beta ^ p * ell b) * ‖evalChar χ h0 hadd (S b)‖ :=
          Finset.sum_congr rfl fun b _ => by rw [left_eigen_pow lengths p b]
      _ = beta ^ p * (∑ b : Fin n, ell b * ‖evalChar χ h0 hadd (S b)‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  exact le_of_mul_le_mul_right htotal hpos

/-- **Strict `< β^p` spectral bound under ANY phase cancellation**:
if in addition there exist `a₀, b₀` with `‖evalChar χ (A a₀ b₀)‖ < (M^p)_{a₀ b₀}` and
`evalChar χ (S b₀) ≠ 0`, then **`‖evalChar χ R‖ < β^p`** strictly. -/
theorem periodic_char_eig_lt_of_phase_cancel {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (p : ℕ)
    {A : Matrix (Fin n) (Fin n) (Lau n)} {S : Fin n → Lau n} {R : Lau n}
    (heig : ∀ a, ∑ b, A a b * mu sigma p (S b) = R * S a)
    (hA_wt : ∀ a b, wt (fun _ => 1) (A a b) ≤ ((sigma.mat ^ p) a b : ℝ))
    (χ : (Fin n → ℤ) → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w)
    (hunit : ∀ v, ‖χ v‖ = 1)
    (hper : ∀ v, χ ((sigma.mat ^ p) *ᵥ v) = χ v)
    {a₀ b₀ : Fin n}
    (hcancel : ‖evalChar χ h0 hadd (A a₀ b₀)‖ < ((sigma.mat ^ p) a₀ b₀ : ℝ))
    (hSb₀ : evalChar χ h0 hadd (S b₀) ≠ 0) :
    ‖evalChar χ h0 hadd R‖ < beta ^ p := by
  have hmu_fix : ∀ f : Lau n, evalChar χ h0 hadd (mu sigma p f) = evalChar χ h0 hadd f := fun f => by
    rw [evalChar_mu, evalChar_apply]
    exact Finsupp.sum_congr fun v _ => by rw [hper v]
  have hrow : ∀ a : Fin n,
      ‖evalChar χ h0 hadd R‖ * ‖evalChar χ h0 hadd (S a)‖ ≤
        ∑ b : Fin n, ((sigma.mat ^ p) a b : ℝ) * ‖evalChar χ h0 hadd (S b)‖ := by
    intro a
    have h := congrArg (evalChar χ h0 hadd) (heig a)
    rw [map_mul, map_sum] at h
    rw [← norm_mul, ← h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [map_mul, hmu_fix (S b), norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((evalChar_norm_le_wt χ h0 hadd hunit (A a b)).trans (hA_wt a b)) (norm_nonneg _)
  have hrow_strict :
      ‖evalChar χ h0 hadd R‖ * ‖evalChar χ h0 hadd (S a₀)‖ <
        ∑ b : Fin n, ((sigma.mat ^ p) a₀ b : ℝ) * ‖evalChar χ h0 hadd (S b)‖ := by
    have h := congrArg (evalChar χ h0 hadd) (heig a₀)
    rw [map_mul, map_sum] at h
    rw [← norm_mul, ← h]
    refine (norm_sum_le _ _).trans_lt ?_
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
    · rw [map_mul, hmu_fix (S b), norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((evalChar_norm_le_wt χ h0 hadd hunit (A a₀ b)).trans (hA_wt a₀ b)) (norm_nonneg _)
    · rw [map_mul, hmu_fix (S b₀), norm_mul]
      exact mul_lt_mul_of_pos_right hcancel (norm_pos_iff.mpr hSb₀)
  have hpos : 0 < ∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖ := by
    refine Finset.sum_pos' (fun a _ => mul_nonneg (lengths.1 a).le (norm_nonneg _)) ?_
    exact ⟨b₀, Finset.mem_univ b₀, mul_pos (lengths.1 b₀) (norm_pos_iff.mpr hSb₀)⟩
  have htotal : ‖evalChar χ h0 hadd R‖ * (∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖) <
      beta ^ p * (∑ b : Fin n, ell b * ‖evalChar χ h0 hadd (S b)‖) := by
    calc ‖evalChar χ h0 hadd R‖ * (∑ a : Fin n, ell a * ‖evalChar χ h0 hadd (S a)‖)
        = ∑ a : Fin n, ell a * (‖evalChar χ h0 hadd R‖ * ‖evalChar χ h0 hadd (S a)‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ < ∑ a : Fin n, ell a * ∑ b : Fin n, ((sigma.mat ^ p) a b : ℝ) * ‖evalChar χ h0 hadd (S b)‖ :=
          Finset.sum_lt_sum
            (fun a _ => mul_le_mul_of_nonneg_left (hrow a) (lengths.1 a).le)
            ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left hrow_strict (lengths.1 a₀)⟩
      _ = ∑ b : Fin n, (∑ a : Fin n, ell a * ((sigma.mat ^ p) a b : ℝ)) * ‖evalChar χ h0 hadd (S b)‖ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      _ = ∑ b : Fin n, (beta ^ p * ell b) * ‖evalChar χ h0 hadd (S b)‖ :=
          Finset.sum_congr rfl fun b _ => by rw [left_eigen_pow lengths p b]
      _ = beta ^ p * (∑ b : Fin n, ell b * ‖evalChar χ h0 hadd (S b)‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  exact lt_of_mul_lt_mul_right htotal hpos.le

/-- **General eigenfunctional telescoping column-sum identity**:
for ANY additive functional `φ : (Fin n → ℤ) → ℝ` (expanding `ell`, contracting conjugates `ell_λ`,
or arbitrary charge), ANY word `w : List (Fin n)`, and ANY `t : ℝ`:
`∑ a, (exp(t φ(e_a)) - 1) * ∑_{p : prefix of w at a} exp(t φ(ab p)) = exp(t φ(ab w)) - 1`. -/
theorem telescoping_col_sum_any_hom (phi : (Fin n → ℤ) → ℝ)
    (hadd : ∀ u v, phi (u + v) = phi u + phi v) (t : ℝ) (w : List (Fin n)) :
    ∑ a : Fin n, (Real.exp (t * phi (Pi.single a 1)) - 1) *
      ((w.zipIdx.filter (fun p => p.1 = a)).map
        (fun p => Real.exp (t * phi (ab (w.take p.2))))).sum =
      Real.exp (t * phi (ab w)) - 1 := by
  classical
  have h0 : phi 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
  have hab_cons : ∀ (c : Fin n) (ws : List (Fin n)),
      ab (c :: ws) = Pi.single c 1 + ab ws := by
    intro c ws; ext i
    simp only [ab, Pi.add_apply, Pi.single_apply, List.count_cons, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    by_cases h : i = c
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]
  induction w with
  | nil =>
    have hnil : ab ([] : List (Fin n)) = 0 := by ext i; simp [ab]
    simp [hnil, h0]
  | cons c ws ih =>
    have hsplit : ∀ a : Fin n,
        (((c :: ws).zipIdx.filter (fun p => p.1 = a)).map
          (fun p => Real.exp (t * phi (ab ((c :: ws).take p.2))))).sum =
        (if c = a then 1 else 0) +
          Real.exp (t * phi (Pi.single c 1)) *
            ((ws.zipIdx.filter (fun p => p.1 = a)).map
              (fun p => Real.exp (t * phi (ab (ws.take p.2))))).sum := by
      intro a
      rw [List.zipIdx_cons', List.filter_cons]
      have htail :
          (((ws.zipIdx.map (Prod.map id (fun x => x + 1))).filter (fun p => p.1 = a)).map
            (fun p => Real.exp (t * phi (ab ((c :: ws).take p.2))))).sum =
          Real.exp (t * phi (Pi.single c 1)) *
            ((ws.zipIdx.filter (fun p => p.1 = a)).map
              (fun p => Real.exp (t * phi (ab (ws.take p.2))))).sum := by
        rw [List.filter_map, List.map_map, ← List.sum_map_mul_left]
        refine congrArg List.sum ?_
        apply List.map_congr_left
        rintro ⟨x, k⟩ _
        simp only [Function.comp_apply, Prod.map_apply, List.take_succ_cons]
        rw [hab_cons, hadd, mul_add, Real.exp_add]
      by_cases hca : c = a
      · subst hca
        simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons, List.take_zero]
        have hnil : ab ([] : List (Fin n)) = 0 := by ext i; simp [ab]
        rw [hnil, h0, mul_zero, Real.exp_zero, htail]
      · simp only [decide_eq_false_iff_not.mpr hca, Bool.false_eq_true, ↓reduceIte,
          if_neg hca, zero_add]
        exact htail
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ a : Fin n, (Real.exp (t * phi (Pi.single a 1)) - 1) * (if c = a then (1 : ℝ) else 0) =
        Real.exp (t * phi (Pi.single c 1)) - 1 := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    have hsecond : ∑ a : Fin n, (Real.exp (t * phi (Pi.single a 1)) - 1) *
        (Real.exp (t * phi (Pi.single c 1)) * ((ws.zipIdx.filter (fun p => p.1 = a)).map
          (fun p => Real.exp (t * phi (ab (ws.take p.2))))).sum) =
        Real.exp (t * phi (Pi.single c 1)) * (Real.exp (t * phi (ab ws)) - 1) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfirst, hsecond, hab_cons, hadd, mul_add, Real.exp_add]
    ring

/-! ## Pillar 4: Acceptance-Criterion Certificate Structures -/

/-- Layer 0 acceptance criterion: a monic irreducible dominant factor `q` with root `β`
(NO `IsPisotPoly`, covers Pisot, Salem, and non-Pisot Perron factors uniformly). -/
structure DominantFactorCert (q : ℤ[X]) (β : ℝ) : Prop where
  monic : q.Monic
  irr : Irreducible q
  deg_ge_two : 2 ≤ q.natDegree
  isRoot : (q.map (Int.castRingHom ℂ)).IsRoot (β : ℂ)
  dominant : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → z ≠ (β : ℂ) → ‖z‖ < |β|

theorem DominantFactorCert.zpow_irrational {q : ℤ[X]} {β : ℝ} (C : DominantFactorCert q β)
    {e : ℤ} (he : e ≠ 0) (r : ℚ) : β ^ e ≠ (r : ℝ) :=
  perron_zpow_irrational C.monic C.irr C.deg_ge_two C.isRoot C.dominant e he r

theorem DominantFactorCert.plucker_pin {q : ℤ[X]} {β : ℝ} (C : DominantFactorCert q β)
    {m z : ℤ}
    (h : ((-1 : ℝ) ^ q.natDegree * (q.coeff 0 : ℝ)) * β ^ (((q.natDegree : ℤ) - 2) - m) = (z : ℝ)) :
    m = (q.natDegree : ℤ) - 2 ∧ z = (-1 : ℤ) ^ q.natDegree * q.coeff 0 :=
  plucker_exponent_pin C.monic C.irr C.deg_ge_two C.isRoot C.dominant h

/-- Layer 1 acceptance criterion: a faithful `M`-invariant projection lattice `L` (e.g.
`L_P = {v | Dsp.P *ᵥ v = v}`) on which `ell` and `M` are injective, and `GhostsDie` holds
(Pisot-free: feeds Layer 2 without threading `IsPisotPoly` or `SplitData`). -/
structure FaithfulProjCert (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) where
  hb : 0 < beta
  lengths : sigma.LengthVec beta ell
  nil : GhostsDie sigma ell
  L : AddSubmonoid (Fin n → ℤ)
  hLM : ∀ v ∈ L, sigma.mat *ᵥ v ∈ L
  hLinj : Set.InjOn (observedLength ell) L
  hLM_inj : Set.InjOn (fun v => sigma.mat *ᵥ v) L

/-- Layer 2 acceptance criterion: a non-slow multiple `B • C₀` and a telescoped slow
multiplier `(B, r₀)` — outputs `carrying_capacity` and `β ≤ wt₁(r₀)` directly with zero `SplitData`
and zero `IsPisotPoly`. -/
structure SlowCarryCert (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) where
  hb : 0 < beta
  lengths : sigma.LengthVec beta ell
  C₀ : Fin n → Lau n
  B : Lau n
  r₀ : Lau n
  hnotSlow : ¬ Slow sigma ell (B • C₀)
  hslow : ∀ k, Slow sigma ell (mu sigma k B • infl sigma k C₀ - (B * muProd sigma r₀ k) • C₀)

theorem SlowCarryCert.capacity {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} (C : SlowCarryCert sigma beta ell)
    {k₀ : ℕ} {W₀ : ResetBranching.Tile n} (p₀ : Persistent sigma ell (C.B • C.C₀) k₀ W₀) (k : ℕ) :
    capConst beta ell C.C₀ k₀ W₀ * beta ^ k ≤ wt (fun _ => 1) (C.B * muProd sigma C.r₀ k) :=
  carrying_capacity_of_slow C.lengths C.hb p₀ (muProd sigma C.r₀) C.hslow k

theorem SlowCarryCert.base_le {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} (C : SlowCarryCert sigma beta ell) :
    beta ≤ wt (fun _ => 1) C.r₀ :=
  carrying_capacity_base_le C.lengths C.hb C.hnotSlow C.hslow

/-- Layer 0 matrix-algebra acceptance criterion (all dimensions `d ≥ 1`, any field `K`,
zero Galois/Faltings, feeds `carrierRank = 0` directly). -/
structure IrredSubalgebraCert (K : Type*) [Field K] (d : ℕ)
    (D : Subalgebra K (Matrix (Fin d) (Fin d) K)) where
  F₁ : Matrix (Fin d) (Fin d) K
  hF₁ : F₁ ∈ D
  irr : Irreducible F₁.charpoly
  centralizer_trivial : ∀ Z ∈ Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K)),
    (∀ X ∈ D, Z * X = X * Z) → ∃ c : K, Z = c • 1

theorem IrredSubalgebraCert.eq_top {K : Type*} [Field K] {d : ℕ}
    {D : Subalgebra K (Matrix (Fin d) (Fin d) K)} (C : IrredSubalgebraCert K d D) :
    D = ⊤ :=
  full_matrix_algebra_of_irreducible D C.hF₁ C.irr C.centralizer_trivial

/-! ## Pillar 5: Finite-Torus Parseval Identity & Contracting-Tube Capacity Bridge -/

section Parseval

/-- Finite-torus character `v ↦ exp(2πi (∑ a, (ξ a).val * v a) / N)` for `ξ : Fin n → ZMod N`. -/
noncomputable def torusChar (N : ℕ) (ξ : Fin n → ZMod N) (v : Fin n → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ a : Fin n, ((ξ a).val : ℂ) * (v a : ℂ)) / (N : ℂ)))

theorem torusChar_zero (N : ℕ) (ξ : Fin n → ZMod N) : torusChar N ξ 0 = 1 := by
  simp [torusChar]

theorem torusChar_add (N : ℕ) (ξ : Fin n → ZMod N) (v w : Fin n → ℤ) :
    torusChar N ξ (v + w) = torusChar N ξ v * torusChar N ξ w := by
  unfold torusChar
  rw [← Complex.exp_add]
  refine congrArg Complex.exp ?_
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem torusChar_unit (N : ℕ) (ξ : Fin n → ZMod N) (v : Fin n → ℤ) :
    ‖torusChar N ξ v‖ = 1 := by
  unfold torusChar
  have hr : (2 * Real.pi * Complex.I *
      ((∑ a : Fin n, ((ξ a).val : ℂ) * (v a : ℂ)) / (N : ℂ))) =
      ((2 * Real.pi * ((∑ a : Fin n, ((ξ a).val : ℝ) * (v a : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [hr]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem torusChar_conj_mul (N : ℕ) (ξ : Fin n → ZMod N) (v w : Fin n → ℤ) :
    starRingEnd ℂ (torusChar N ξ w) * torusChar N ξ v =
      ∏ a : Fin n, Complex.exp (2 * Real.pi * Complex.I *
        ((v a - w a : ℤ) : ℂ) / (N : ℂ)) ^ (ξ a).val := by
  unfold torusChar
  have hre : ∀ z : Fin n → ℤ,
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        ((∑ a : Fin n, ((ξ a).val : ℂ) * (z a : ℂ)) / (N : ℂ)))) =
      Complex.exp (- (2 * Real.pi * Complex.I *
        ((∑ a : Fin n, ((ξ a).val : ℂ) * (z a : ℂ)) / (N : ℂ)))) := by
    intro z
    have hreal : (2 * Real.pi * Complex.I *
        ((∑ a : Fin n, ((ξ a).val : ℂ) * (z a : ℂ)) / (N : ℂ))) =
        ((2 * Real.pi * ((∑ a : Fin n, ((ξ a).val : ℝ) * (z a : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [hreal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hre w, ← Complex.exp_add]
  have hrhs :
      (∏ a : Fin n, Complex.exp (2 * Real.pi * Complex.I *
        ((v a - w a : ℤ) : ℂ) / (N : ℂ)) ^ (ξ a).val) =
      Complex.exp (∑ a : Fin n, ((ξ a).val : ℂ) *
        (2 * Real.pi * Complex.I * ((v a - w a : ℤ) : ℂ) / (N : ℂ))) := by
    simp only [← Complex.exp_nat_mul, Complex.exp_sum]
  rw [hrhs]
  refine congrArg Complex.exp ?_
  rw [neg_add_eq_sub]
  have hterm (z : Fin n → ℤ) :
      2 * Real.pi * Complex.I * ((∑ a : Fin n, ((ξ a).val : ℂ) * (z a : ℂ)) / (N : ℂ)) =
        ∑ a : Fin n, ((ξ a).val : ℂ) * (2 * Real.pi * Complex.I * (z a : ℂ) / (N : ℂ)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hterm v, hterm w, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

private theorem sum_zmod_root_pow (N : ℕ) [NeZero N] (d : ℤ) :
    ∑ x : ZMod N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) ^ x.val =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let ω := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  have hωN : ω ^ N = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNc]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I d
  have hsum : ∑ x : ZMod N, ω ^ x.val = ∑ k ∈ Finset.range N, ω ^ k := by
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
      (fun x _ y _ h => ZMod.val_injective N h) ?_ (fun _ _ => rfl)
    intro k hk
    exact ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  rw [hsum]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hω1 : ω = 1 := by
      dsimp [ω]
      have hmul : 2 * Real.pi * Complex.I * (((N : ℤ) * k : ℤ) : ℂ) / (N : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        push_cast
        field_simp [hNc]
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hω1]
  · have hω1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmul : (2 * Real.pi * Complex.I) * (d : ℂ) =
          (2 * Real.pi * Complex.I) * (((N : ℤ) * k : ℤ) : ℂ) := by
        have := congrArg (· * (N : ℂ)) hk
        rw [div_mul_cancel₀ _ hNc] at this
        push_cast
        linear_combination this
      have hdC : (d : ℂ) = (((N : ℤ) * k : ℤ) : ℂ) := mul_left_cancel₀ h2piI hmul
      exact hd ⟨k, Int.cast_injective hdC⟩
    have hmul : (∑ k ∈ Finset.range N, ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hωN, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)

/-- **Exact finite-torus Parseval identity** (elementary, zero measure theory):
for ANY `N > 0` (`[NeZero N]`) and ANY `f : Lau n` whose support injects into `(ℤ/Nℤ)^n`
(`(v a - w a)` divisible by `N` for all `a` implies `v = w`),
`(N : ℝ)^n * ∑ v ∈ f.coeff.support, (f.coeff v : ℝ)^2 = ∑ ξ : Fin n → ZMod N, ‖evalChar (torusChar N ξ) f‖^2`. -/
theorem finite_torus_parseval (N : ℕ) [NeZero N] (f : Lau n)
    (hinj : ∀ v ∈ f.coeff.support, ∀ w ∈ f.coeff.support,
      (∀ a : Fin n, (N : ℤ) ∣ v a - w a) → v = w) :
    (N : ℝ) ^ n * ∑ v ∈ f.coeff.support, ((f.coeff v : ℝ) ^ 2) =
      ∑ ξ : Fin n → ZMod N,
        ‖evalChar (torusChar N ξ) (torusChar_zero N ξ) (torusChar_add N ξ) f‖ ^ 2 := by
  classical
  let s := f.coeff.support
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z => by
    rw [Complex.conj_mul']
    push_cast
    ring
  have hC : (((N : ℝ) ^ n * ∑ v ∈ s, (f.coeff v : ℝ) ^ 2 : ℝ) : ℂ) =
      ∑ ξ : Fin n → ZMod N,
        ((‖evalChar (torusChar N ξ) (torusChar_zero N ξ) (torusChar_add N ξ) f‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hsq, evalChar_apply, Finsupp.sum, map_sum, map_mul, map_intCast]
    have hswap :
        (∑ ξ : Fin n → ZMod N,
          (∑ w ∈ s, (f.coeff w : ℂ) * starRingEnd ℂ (torusChar N ξ w)) *
            ∑ v ∈ s, (f.coeff v : ℂ) * torusChar N ξ v) =
        ∑ w ∈ s, ∑ v ∈ s, (f.coeff w : ℂ) * (f.coeff v : ℂ) *
          ∑ ξ : Fin n → ZMod N, starRingEnd ℂ (torusChar N ξ w) * torusChar N ξ v := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun ξ _ => ?_
      ring
    rw [hswap]
    have hsum_ξ : ∀ w v : Fin n → ℤ,
        ∑ ξ : Fin n → ZMod N, starRingEnd ℂ (torusChar N ξ w) * torusChar N ξ v =
          if ∀ a : Fin n, (N : ℤ) ∣ v a - w a then (N : ℂ) ^ n else 0 := by
      intro w v
      simp_rw [torusChar_conj_mul]
      rw [← Fintype.prod_sum (fun a (x : ZMod N) =>
        Complex.exp (2 * Real.pi * Complex.I * ((v a - w a : ℤ) : ℂ) / (N : ℂ)) ^ x.val)]
      simp_rw [sum_zmod_root_pow N]
      split_ifs with hd
      · simp [hd]
      · push Not at hd
        obtain ⟨a₀, ha₀⟩ := hd
        exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg ha₀)
    simp_rw [hsum_ξ]
    have hdiag : (∑ w ∈ s, ∑ v ∈ s, (f.coeff w : ℂ) * (f.coeff v : ℂ) *
        if ∀ a : Fin n, (N : ℤ) ∣ v a - w a then (N : ℂ) ^ n else 0) =
        ∑ v ∈ s, (f.coeff v : ℂ) * (f.coeff v : ℂ) * (N : ℂ) ^ n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro w hw hne
        have hnd : ¬ ∀ a : Fin n, (N : ℤ) ∣ v a - w a := fun h => hne (hinj v hv w hw h).symm
        simp [hnd]
      · intro hv'; exact absurd hv hv'
    have hL : (((N : ℝ) ^ n * ∑ v ∈ s, (f.coeff v : ℝ) ^ 2 : ℝ) : ℂ) =
        ∑ v ∈ s, (f.coeff v : ℂ) * (f.coeff v : ℂ) * (N : ℂ) ^ n := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hdiag, ← hL]
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  exact hre

/-- **Parseval + tube-capacity lower bound**: if `f : Lau n` sits in a `mod N`-injective box
with `#supp f ≤ C * β^k` (`C > 0`) and `c * β^k ≤ wt₁ f` (`0 ≤ c`), then the total torus-character
energy over `(ℤ/Nℤ)^n` satisfies `(N^n) * (c^2 / C) * β^k ≤ ∑ ξ, ‖evalChar (torusChar N ξ) f‖^2`. -/
theorem parseval_tube_capacity_bound (N : ℕ) [NeZero N] (f : Lau n)
    (hinj : ∀ v ∈ f.coeff.support, ∀ w ∈ f.coeff.support,
      (∀ a : Fin n, (N : ℤ) ∣ v a - w a) → v = w)
    {C c beta : ℝ} (hC : 0 < C) (hc : 0 ≤ c) (hb : 0 < beta) (k : ℕ)
    (hsupp : (f.coeff.support.card : ℝ) ≤ C * beta ^ k)
    (hwt : c * beta ^ k ≤ wt (fun _ => 1) f) :
    (N : ℝ) ^ n * (c ^ 2 / C * beta ^ k) ≤
      ∑ ξ : Fin n → ZMod N,
        ‖evalChar (torusChar N ξ) (torusChar_zero N ξ) (torusChar_add N ξ) f‖ ^ 2 := by
  have hl2_raw : (c * beta ^ k) ^ 2 / (C * beta ^ k) ≤
      ∑ v ∈ f.coeff.support, ((f.coeff v : ℝ) ^ 2) :=
    l2_norm_ge_of_capacity_and_supp (by positivity) (by positivity) hwt hsupp
  have hb0 : beta ^ k ≠ 0 := (pow_pos hb k).ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hl2 : c ^ 2 / C * beta ^ k ≤ ∑ v ∈ f.coeff.support, ((f.coeff v : ℝ) ^ 2) := by
    have heq : c ^ 2 / C * beta ^ k = (c * beta ^ k) ^ 2 / (C * beta ^ k) := by
      field_simp [hb0, hC0]
    exact heq ▸ hl2_raw
  rw [← finite_torus_parseval N f hinj]
  exact mul_le_mul_of_nonneg_left hl2 (by positivity)

end Parseval

/-! ## Pillar 6: Unconditional Cramer Slow-Relation & ActiveSetup / Mahler Producer

Eliminates the external existence hypothesis for `g • infl¹ Y₀ - h • Y₀` slow (`ActiveSetup`)
and its nontrivial `P`-fixed Mahler equation (`ghost_mahler_zero`):
1. `exists_non_slow_square`: any slow-moment annihilator `ψ` nonzero on a length-zero ghost `G₀`
   produces an explicit closed non-slow elementary square `Y₀ = chain [a, b] 0 - chain [b, a] 0`.
2. `cramer_slow_quotient`: for ANY `k ≥ 1`, Cramer's rule over `Lau (p + 1)` projected by
   `Dsp.projLau` produces one fixed `P`-fixed `g ≠ 0` reducing every closed chain modulo slow
   chains into the non-slow basis coordinates.
3. `exists_active_setup_of_k_eq_one`: for `k = 1` (`χ = X · q`), combines `only_length` +
   `split_outer_of_k_eq_one` + `cramer_slow_quotient` + `mahler_h_ne_zero` to produce
   `ActiveSetup sigma beta ell Dsp [a, b] [b, a] g h` unconditionally.
4. `exists_proj_mahler_relation_of_closed` & `exists_active_mahler_of_k_eq_one`: uses linear
   dependence over `FractionRing (RingHom.range Dsp.projLau)` and `Dsp.ghost_mahler_zero` to
   produce a nontrivial `P`-fixed degree-`p` Mahler equation for `(g, h)` automatically.
-/

section CramerSlowRelation

theorem projLau_idem {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n) :
    Dsp.projLau (Dsp.projLau f) = Dsp.projLau f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [map_sum, SplitData.projLau_single]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_mulVec, Dsp.idem]

theorem projChain_sum {sigma : Subst n} (Dsp : SplitData sigma) {ι : Type*}
    (s : Finset ι) (X : ι → Fin n → Lau n) :
    Dsp.projChain (∑ i ∈ s, X i) = ∑ i ∈ s, Dsp.projChain (X i) := by
  funext a
  simp only [SplitData.projChain, Finset.sum_apply, map_sum]

theorem obs_single (f : Fin n → ℝ) (a : Fin n) : observedLength f (Pi.single a 1) = f a := by
  simp only [observedLength]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
  · simp

/-- Moment of a 2-letter chain `chain [a, b] 0` at coordinate `c`. -/
theorem moment_chain_pair (ell : Fin n → ℝ) (a b c : Fin n) :
    moment ell (chain [a, b] 0) c = if c = b then ell a else 0 := by
  unfold moment
  simp only [chain, Pi.add_apply, add_zero, zero_add]
  rw [ev_add]
  have h1 : ev (observedLength ell) ((Pi.single a (mon (0 : Fin n → ℤ)) : Fin n → Lau n) c) = 0 := by
    by_cases hca : c = a
    · subst hca; simp [ev_mon, obs_zero]
    · simp [Pi.single_eq_of_ne hca, ev_zero]
  have h2 : ev (observedLength ell) ((Pi.single b (mon (Pi.single a 1 : Fin n → ℤ)) : Fin n → Lau n) c) =
      if c = b then ell a else 0 := by
    by_cases hcb : c = b
    · subst hcb; simp [ev_mon, obs_single]
    · simp [ev_zero, hcb]
  rw [h1, h2, zero_add]

/-- Any slow-moment annihilator `ψ` that is nonzero on a length-zero vector `G₀` witnesses an
explicit closed non-slow elementary square `Y₀ = chain [a, b] 0 - chain [b, a] 0`. -/
theorem exists_non_slow_square {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (lengths : sigma.LengthVec beta ell)
    (ψ : Fin (p + 1) → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ c, ψ c * moment ell X c = 0)
    (G₀ : Fin (p + 1) → ℤ) (hG_ell : observedLength ell G₀ = 0)
    (hG_ψ : observedLength ψ G₀ ≠ 0) :
    ∃ a b : Fin (p + 1), a ≠ b ∧
      bd (chain [a, b] 0 - chain [b, a] 0) = 0 ∧
      len ell [b, a] = len ell [a, b] ∧
      (∑ c, ψ c * moment ell (chain [a, b] 0 - chain [b, a] 0) c ≠ 0) ∧
      ¬ Slow sigma ell (chain [a, b] 0 - chain [b, a] 0) := by
  have hmom : ∀ a b : Fin (p + 1),
      ∑ c, ψ c * moment ell (chain [a, b] 0 - chain [b, a] 0) c =
        ψ b * ell a - ψ a * ell b := by
    intro a b
    have hsub : ∀ c, moment ell (chain [a, b] 0 - chain [b, a] 0) c =
        (if c = b then ell a else 0) - (if c = a then ell b else 0) := fun c => by
      unfold moment
      rw [Pi.sub_apply, ev_sub]
      exact congrArg₂ (· - ·) (moment_chain_pair ell a b c) (moment_chain_pair ell b a c)
    simp only [hsub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hex : ∃ a b : Fin (p + 1), ψ b * ell a - ψ a * ell b ≠ 0 := by
    by_contra! hall
    have h0 : ell 0 ≠ 0 := (lengths.1 0).ne'
    have hprop : ∀ b : Fin (p + 1), ψ b = (ψ 0 / ell 0) * ell b := fun b => by
      have hb := hall 0 b
      field_simp [h0]
      linarith
    apply hG_ψ
    unfold observedLength at hG_ell ⊢
    calc ∑ b, ψ b * (G₀ b : ℝ)
        = ∑ b, (ψ 0 / ell 0) * ell b * (G₀ b : ℝ) :=
          Finset.sum_congr rfl fun b _ => by rw [hprop b]
      _ = (ψ 0 / ell 0) * ∑ b, ell b * (G₀ b : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hG_ell, mul_zero]
  obtain ⟨a, b, hab⟩ := hex
  have hne : a ≠ b := by
    rintro rfl
    exact hab (by ring)
  have hbd : bd (chain [a, b] 0 - chain [b, a] 0) = 0 := by
    rw [bd_sub, bd_chain, bd_chain, ab_cons, ab_cons, ab_nil, ab_cons, ab_cons, ab_nil]
    have heq : (0 : Fin (p + 1) → ℤ) + (Pi.single a 1 + (Pi.single b 1 + 0)) =
        0 + (Pi.single b 1 + (Pi.single a 1 + 0)) := by abel
    rw [heq]; abel
  have hlen : len ell [b, a] = len ell [a, b] := by
    unfold len
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hnz : ∑ c, ψ c * moment ell (chain [a, b] 0 - chain [b, a] 0) c ≠ 0 := by
    rw [hmom]; exact hab
  exact ⟨a, b, hne, hbd, hlen, hnz, fun hs => hnz (kill _ hbd hs)⟩

/-- **General Cramer slow-quotient presentation (all `k ≥ 1`)**: given `p` closed chains `U`
with linearly independent moments, where the indices in `S_idx` are slow, there exists one fixed
`P`-fixed `g ≠ 0` such that every closed chain `Z` reduces modulo slow chains into the
complement indices `S_idxᶜ` with `P`-fixed coefficients. -/
theorem cramer_slow_quotient {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (Dsp : SplitData sigma)
    (U : Fin p → Fin (p + 1) → Lau (p + 1))
    (hclosed : ∀ j, bd (U j) = 0)
    (hindep : LinearIndependent ℝ (fun j => moment ell (U j)))
    (S_idx : Finset (Fin p)) (hslow : ∀ j ∈ S_idx, Slow sigma ell (U j)) :
    ∃ g : Lau (p + 1), Dsp.projLau g = g ∧ g ≠ 0 ∧
      ∀ Z : Fin (p + 1) → Lau (p + 1), bd Z = 0 →
        ∃ c : Fin p → Lau (p + 1), (∀ j, Dsp.projLau (c j) = c j) ∧
          Slow sigma ell (g • Z - ∑ j ∈ S_idxᶜ, c j • U j) := by
  classical
  let A : Matrix (Fin p) (Fin p) (Lau (p + 1)) := Matrix.of fun i j => U j i.succ
  have real : (Matrix.of fun i j => ev (observedLength ell) (A i j)).det ≠ 0 := by
    intro z
    obtain ⟨t, t0, ht⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    apply t0
    have all : ∑ j, t j • moment ell (U j) = 0 := by
      have succ (i : Fin p) : (∑ j, t j • moment ell (U j)) i.succ = 0 := by
        have h := congrFun ht i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
        rw [Finset.sum_apply, ← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [A, moment, mul_comm]
      have len : ∑ a, ell a * (∑ j, t j • moment ell (U j)) a = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := moment_len ell (hclosed j)
        calc ∑ a, ell a * (t j * moment ell (U j) a) =
              t j * ∑ a, ell a * moment ell (U j) a := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [this, mul_zero]
      rw [Fin.sum_univ_succ] at len
      simp only [succ, mul_zero, Finset.sum_const_zero, add_zero] at len
      have z0 := (mul_eq_zero.mp len).resolve_left (lengths.1 0).ne'
      funext a
      exact Fin.cases z0 (fun i => succ i) a
    funext j
    exact Fintype.linearIndependent_iff.mp hindep t all j
  let w : Lau (p + 1) := mon (Pi.single 0 1) - 1
  have ew : ev (observedLength ell) w ≠ 0 := by
    intro h
    simp only [w] at h
    rw [ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at h
    exact (lengths.1 0).ne' h
  have detK : mu sigma (p + 1) A.det ≠ 0 := by
    rw [RingHom.map_det]
    refine det_ne_zero ell _ (fun i j => ?_) ?_
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [ev_mu_one]
      exact aug_zero (hclosed j) i.succ
    · have e : (Matrix.of fun i j => ev (observedLength ell) (((mu sigma (p + 1)).mapMatrix A) i j)) =
          beta ^ (p + 1) • Matrix.of fun i j => ev (observedLength ell) (A i j) := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [ev_mu_len lengths]
      rw [e, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_pos hb (p + 1)).ne') real
  have wK : mu sigma (p + 1) w ≠ 0 := mu_ne_zero_of_ev lengths hb (p + 1) ew
  let g : Lau (p + 1) := Dsp.projLau (w * A.det)
  have fg : Dsp.projLau g = g := projLau_idem Dsp (w * A.det)
  have hMP : sigma.mat ^ (p + 1) * Dsp.P = sigma.mat ^ (p + 1) := by
    have gh := Dsp.ghost
    rw [mul_sub, mul_one, sub_eq_zero] at gh
    exact gh.symm
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : mu sigma (p + 1) (w * A.det) = 0 := by
      rw [← Dsp.mu_projLau hMP (w * A.det)]
      change mu sigma (p + 1) g = 0
      rw [h0, map_zero]
    rw [map_mul] at hm
    exact mul_ne_zero wK detK hm
  refine ⟨g, fg, hg0, fun Z hZ => ?_⟩
  let b : Fin p → Lau (p + 1) := fun i => Z i.succ
  let c0 : Fin p → Lau (p + 1) := A.cramer b
  have cram : A *ᵥ c0 = A.det • b := A.mulVec_cramer b
  have rows (i : Fin p) : A.det * Z i.succ = ∑ j, c0 j * U j i.succ := by
    have := congrFun cram i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have first : w * (A.det * Z 0) = w * ∑ j, c0 j * U j 0 := by
    have h₁ : bd (A.det • Z - ∑ j, c0 j • U j) = 0 := by
      rw [bd_sub, bd_smul, hZ, mul_zero, bd_sum, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [bd_smul, hclosed, mul_zero]
    unfold bd at h₁
    rw [Fin.sum_univ_succ] at h₁
    have z : ∑ i : Fin p, (mon (Pi.single i.succ 1) - 1) *
        (A.det • Z - ∑ j, c0 j • U j) i.succ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (A.det • Z - ∑ j, c0 j • U j) i.succ = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [rows i, sub_self]
      rw [this, mul_zero]
    rw [z, add_zero] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sub] at h₁
    exact sub_eq_zero.mp h₁
  have whole : (w * A.det) • Z = ∑ j, (w * c0 j) • U j := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have e : ∑ j, w * c0 j * U j a = w * ∑ j, c0 j * U j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [e, mul_assoc]
    exact Fin.cases first (fun i => by rw [rows i]) a
  have hsplit : (w * A.det) • Z - ∑ j ∈ S_idxᶜ, (w * c0 j) • U j =
      ∑ j ∈ S_idx, (w * c0 j) • U j := by
    rw [whole, ← Finset.sum_add_sum_compl S_idx (fun j => (w * c0 j) • U j), add_sub_cancel_right]
  have hs_raw : Slow sigma ell ((w * A.det) • Z - ∑ j ∈ S_idxᶜ, (w * c0 j) • U j) := by
    rw [hsplit]
    exact Slow.sum lengths hb.le _ _ fun j hj => (hslow j hj).smul lengths hb.le _
  let c : Fin p → Lau (p + 1) := fun j => Dsp.projLau (w * c0 j)
  refine ⟨c, fun j => projLau_idem Dsp (w * c0 j), ?_⟩
  rw [← Dsp.slow_projChain_iff lengths hb]
  rw [Dsp.projChain_sub, Dsp.projChain_smul, fg, projChain_sum]
  have heq : Dsp.projLau (w * A.det) • Dsp.projChain Z -
      ∑ j ∈ S_idxᶜ, Dsp.projChain (c j • U j) =
      Dsp.projChain ((w * A.det) • Z - ∑ j ∈ S_idxᶜ, (w * c0 j) • U j) := by
    rw [Dsp.projChain_sub, Dsp.projChain_smul, projChain_sum]
    refine sub_right_inj.mpr ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Dsp.projChain_smul, Dsp.projChain_smul, projLau_idem Dsp]
  rw [heq]
  exact (Dsp.slow_projChain_iff lengths hb _).mpr hs_raw

/-- **Unconditional `ActiveSetup` existence for `k = 1`**: for any split Pisot substitution with
`χ_M = X · q`, `q(0) ≠ 0`, `det M = 0`, and a nonzero neutral slow-moment annihilator `ψ`,
Cramer's rule over `Lau` produces an explicit closed non-slow square `Y₀ = chain [a, b] 0 - chain [b, a] 0`
and nonzero `P`-fixed `g, h` with `ActiveSetup sigma beta ell Dsp [a, b] [b, a] g h` (and a
uniform rank-1 slow quotient reduction for every closed chain `Z`). -/
theorem exists_active_setup_of_k_eq_one {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (det : sigma.mat.det = 0) (ψ : Fin (p + 1) → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat ^ (p + 1)) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (a b : Fin (p + 1)) (g h : Lau (p + 1)),
      a ≠ b ∧ g ≠ 0 ∧ h ≠ 0 ∧
      Dsp.projLau g = g ∧ Dsp.projLau h = h ∧
      bd (chain [a, b] 0 - chain [b, a] 0) = 0 ∧
      ActiveSetup sigma beta ell Dsp [a, b] [b, a] g h ∧
      (∀ Z : Fin (p + 1) → Lau (p + 1), bd Z = 0 →
        ∃ hZ : Lau (p + 1), Dsp.projLau hZ = hZ ∧
          Slow sigma ell (g • Z - hZ • (chain [a, b] 0 - chain [b, a] 0))) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, c, hQ, one, ψM, MG, hψ⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det ψ perron
  have c0 : c ≠ 0 := by rintro rfl; exact ne (by rw [hψ, zero_smul])
  have hG_ell : observedLength ell G₀ = 0 := by
    have h := ell_pow_hom lengths 1 G₀
    rw [pow_one, pow_one, MG, obs_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hb.ne'
  have hG_ψ : observedLength ψ G₀ ≠ 0 := by
    rw [obs_outer hψ, one, Int.cast_one, mul_one]
    exact c0
  obtain ⟨a, b, hab, hbd, hlen, hnz, hnotSlow⟩ :=
    exists_non_slow_square lengths ψ kill G₀ hG_ell hG_ψ
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hdeg := congrArg Polynomial.natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (fun h => hq0 (by rw [h, Polynomial.coeff_zero])),
      Polynomial.natDegree_X] at hdeg
    have hqdeg : q.natDegree = 0 := by omega
    have hqmon : q.Monic := by
      have hm := sigma.mat.charpoly_monic
      rw [hpq] at hm
      exact Polynomial.Monic.of_mul_monic_left Polynomial.monic_X hm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmon hqdeg
    rw [hq1, mul_one] at hpq
    have htr : sigma.mat.charpoly = X := hpq
    have hroot := pisot.2.2.1
    have hb0 : (beta : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [htr, Polynomial.map_X, Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hb0])] at hroot
    exact zero_ne_one hroot
  -- Dimension of slow closed moments is at least `p - 1`
  let S : Set (Fin (p + 1) → ℝ) := {y | ∃ X, bd X = 0 ∧ Slow sigma ell X ∧ moment ell X = y}
  let V := Submodule.span ℝ S
  let φ_ell : (Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun i => ell i)
  let φ_ψZ : (Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun i => (ψZ i : ℝ))
  have hle : V.dualAnnihilator ≤ Submodule.span ℝ ({φ_ell, φ_ψZ} : Set ((Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ)) := by
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have rep (y : Fin (p + 1) → ℝ) : φ y = ∑ i, φ (Pi.single i 1) * y i := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (y i) : Fin (p + 1) → ℝ) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hkill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ i, φ (Pi.single i 1) * moment ell X i = 0 :=
      fun X h1 h2 => by rw [← rep]; exact hφ _ (Submodule.subset_span ⟨X, h1, h2, rfl⟩)
    obtain ⟨c₁, hc₁⟩ := only_length pisot lengths (fun i => φ (Pi.single i 1)) hkill
    let η : Fin (p + 1) → ℝ := (fun i => φ (Pi.single i 1)) - c₁ • ell
    have hηP (x : Fin (p + 1) → ℤ) : observedLength η (Dsp.P *ᵥ x) = 0 := by
      have hN : observedLength η (Dsp.N • (Dsp.P *ᵥ x)) = 0 := by
        rw [← Matrix.smul_mulVec, Dsp.perron, ← Matrix.mulVec_mulVec]
        exact hc₁ (Dsp.W *ᵥ x)
      rw [obs_zsmul] at hN
      exact (mul_eq_zero.mp hN).resolve_left (by exact_mod_cast Dsp.N0)
    have hηi (i : Fin (p + 1)) : η i = observedLength η G₀ * (ψZ i : ℝ) := by
      have hg := Dsp.ghost_apply hQ (Pi.single i 1)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hg
      have heq : (Pi.single i 1 : Fin (p + 1) → ℤ) =
          Dsp.P *ᵥ (Pi.single i 1) + (ψZ ⬝ᵥ Pi.single i 1) • G₀ := by
        rw [← hg]; abel
      have hdot : ψZ ⬝ᵥ (Pi.single i 1 : Fin (p + 1) → ℤ) = ψZ i := by
        rw [dotProduct_single, mul_one]
      rw [hdot] at heq
      have ho := congrArg (observedLength η) heq
      rw [obs_single, obsLen_add, hηP, zero_add, obs_zsmul] at ho
      linarith
    have hφeq : φ = c₁ • φ_ell + observedLength η G₀ • φ_ψZ := by
      apply LinearMap.ext
      intro y
      rw [rep, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hηi i
      simp only [η, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hval : φ (Pi.single i 1) = c₁ * ell i + observedLength η G₀ * (ψZ i : ℝ) := by linarith
      rw [hval]; ring
    rw [hφeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hdim_ann : Module.finrank ℝ V.dualAnnihilator ≤ 2 := by
    have hcard := finrank_span_le_card (R := ℝ) ({φ_ell, φ_ψZ} : Set ((Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ))
    have h2 : ({φ_ell, φ_ψZ} : Set ((Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ)).toFinset.card ≤ 2 := by
      simpa using Finset.card_insert_le φ_ell {φ_ψZ}
    exact (Submodule.finrank_mono hle).trans (hcard.trans h2)
  have hdim : p - 1 ≤ Module.finrank ℝ V := by
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.finrank_fin_fun] at hann
    omega
  obtain ⟨bs, bsS, spanb, indepb⟩ := exists_linearIndependent ℝ S
  have finb : bs.Finite := indepb.setFinite
  have cardb : Module.finrank ℝ V = finb.toFinset.card := by
    have : Fintype bs := finb.fintype
    change Module.finrank ℝ (Submodule.span ℝ S) = _
    rw [← spanb, finrank_span_set_eq_card indepb, Set.Finite.toFinset_eq_toFinset finb]
  rw [cardb] at hdim
  obtain ⟨t, tb, tc⟩ := Finset.exists_subset_card_eq hdim
  let m := p - 1
  have hm : m + 1 = p := by omega
  let e : Fin m ≃ t := (t.equivFinOfCardEq tc).symm
  have mem (j : Fin m) : ((e j : t) : Fin (p + 1) → ℝ) ∈ bs :=
    (Set.Finite.mem_toFinset finb).mp (tb (e j).2)
  choose Xs hXs_bd hXs_slow hXs_mom using fun j => bsS (mem j)
  let Y₀ : Fin (p + 1) → Lau (p + 1) := chain [a, b] 0 - chain [b, a] 0
  let U : Fin (m + 1) → Fin (p + 1) → Lau (p + 1) := Fin.snoc Xs Y₀
  have hU_closed : ∀ j : Fin (m + 1), bd (U j) = 0 := fun j =>
    Fin.lastCases (by simp [U, Y₀, hbd]) (fun i => by simp [U, hXs_bd i]) j
  have hU_indep : LinearIndependent ℝ (fun j : Fin (m + 1) => moment ell (U j)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hlast : f (Fin.last m) = 0 := by
      have hsum : ∑ c, ψ c * (∑ j : Fin (m + 1), f j • moment ell (U j)) c = 0 := by
        rw [hf]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum
      rw [Finset.sum_comm, Fin.sum_univ_castSucc] at hsum
      have hkill_i : ∀ i : Fin m, ∑ c, ψ c * (f i.castSucc * moment ell (U i.castSucc) c) = 0 := by
        intro i
        have hi := kill (Xs i) (hXs_bd i) (hXs_slow i)
        calc ∑ c, ψ c * (f i.castSucc * moment ell (U i.castSucc) c)
            = f i.castSucc * ∑ c, ψ c * moment ell (Xs i) c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
              simp only [U, Fin.snoc_castSucc]; ring
          _ = 0 := by rw [hi, mul_zero]
      simp only [hkill_i, Finset.sum_const_zero, zero_add] at hsum
      have hfact : ∑ c, ψ c * (f (Fin.last m) * moment ell (U (Fin.last m)) c) =
          f (Fin.last m) * ∑ c, ψ c * moment ell Y₀ c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        simp only [U, Fin.snoc_last]; ring
      rw [hfact] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hnz
    rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hf
    have hXs_indep : LinearIndependent ℝ (fun i : Fin m => moment ell (Xs i)) := by
      have : (fun i : Fin m => moment ell (Xs i)) = fun i => ((⟨_, mem i⟩ : bs) : Fin (p + 1) → ℝ) :=
        funext fun i => hXs_mom i
      rw [this]
      refine indepb.comp (fun i => (⟨_, mem i⟩ : bs)) fun i j hij => ?_
      exact e.injective (Subtype.ext (congrArg (fun x : bs => x.val) hij))
    have hcast : ∀ i : Fin m, f i.castSucc = 0 := by
      have hf' : ∑ i : Fin m, f i.castSucc • moment ell (Xs i) = 0 := by
        simpa [U, Fin.snoc_castSucc] using hf
      exact Fintype.linearIndependent_iff.mp hXs_indep (fun i => f i.castSucc) hf'
    exact fun j => Fin.lastCases hlast hcast j
  -- Transport `U` from `Fin (m + 1)` to `Fin p`
  let eqP : Fin p ≃ Fin (m + 1) := finCongr hm.symm
  let Up : Fin p → Fin (p + 1) → Lau (p + 1) := U ∘ eqP
  let lastP : Fin p := eqP.symm (Fin.last m)
  let S_idx : Finset (Fin p) := Finset.univ.erase lastP
  have hUp_closed : ∀ j : Fin p, bd (Up j) = 0 := fun j => hU_closed (eqP j)
  have hUp_indep : LinearIndependent ℝ (fun j : Fin p => moment ell (Up j)) :=
    hU_indep.comp eqP eqP.injective
  have hUp_slow : ∀ j ∈ S_idx, Slow sigma ell (Up j) := by
    intro j hj
    have hne : eqP j ≠ Fin.last m := fun h =>
      (Finset.mem_erase.mp hj).1 (eqP.injective (by simp [lastP, h]))
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne
    change Slow sigma ell (U (eqP j))
    rw [← hi]
    simpa [U, Fin.snoc_castSucc] using hXs_slow i
  obtain ⟨g, fg, hg0, hred⟩ := cramer_slow_quotient lengths hb Dsp Up hUp_closed hUp_indep S_idx hUp_slow
  have hcompl : S_idxᶜ = {lastP} := by
    ext j
    simp [S_idx]
  have hUlast : Up lastP = Y₀ := by
    simp [Up, lastP, U]
  have hred' : ∀ Z : Fin (p + 1) → Lau (p + 1), bd Z = 0 →
      ∃ hZ : Lau (p + 1), Dsp.projLau hZ = hZ ∧ Slow sigma ell (g • Z - hZ • Y₀) := by
    intro Z hZ
    obtain ⟨cZ, hcZ, hsZ⟩ := hred Z hZ
    rw [hcompl, Finset.sum_singleton, hUlast] at hsZ
    exact ⟨cZ lastP, hcZ lastP, hsZ⟩
  obtain ⟨h, fh, hslow⟩ := hred' (infl sigma 1 Y₀) (by rw [bd_infl, hbd, map_zero])
  have hh0 : h ≠ 0 := Dsp.mahler_h_ne_zero hb nil lengths fg hg0 hnotSlow hslow
  exact ⟨a, b, g, h, hab, hg0, hh0, fg, fh, hbd,
    ⟨expands, nil, lengths, hnotSlow, fg, fh, hslow⟩, hred'⟩

/-- **Automatic nontrivial `P`-fixed Mahler equation**: for any closed non-slow chain `Y₀`
with a `P`-fixed slow relation `g • infl¹ Y₀ - h • Y₀` (`g ≠ 0`), linear dependence over the
fraction field of `RingHom.range Dsp.projLau` plus `Dsp.ghost_mahler_zero` yields a nonzero
`P`-fixed tuple `f : Fin (p + 1) → Lau (p + 1)` with
`∑ j, f j * muTail sigma g j.1 p * muProd sigma h j.1 = 0`. -/
theorem exists_proj_mahler_relation_of_closed {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {Y₀ : Fin (p + 1) → Lau (p + 1)} (hbd : bd Y₀ = 0) (hnotSlow : ¬ Slow sigma ell Y₀)
    {g h : Lau (p + 1)} (fg : Dsp.projLau g = g) (fh : Dsp.projLau h = h) (hg0 : g ≠ 0)
    (hslow : Slow sigma ell (g • infl sigma 1 Y₀ - h • Y₀)) :
    ∃ f : Fin (p + 1) → Lau (p + 1),
      (∀ j, Dsp.projLau (f j) = f j) ∧
      (∃ j, f j ≠ 0) ∧
      (∑ j : Fin (p + 1), f j • Dsp.projChain (infl sigma j.1 Y₀) = 0) ∧
      (∑ j : Fin (p + 1), f j * muTail sigma g j.1 p * muProd sigma h j.1 = 0) := by
  classical
  let R := Dsp.projLau.range
  let B : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun i j => ⟨Dsp.projChain (infl sigma j.1 Y₀) i, ⟨infl sigma j.1 Y₀ i, rfl⟩⟩
  let α : Fin (p + 1) → R :=
    fun i => ⟨Dsp.projLau (mon (Pi.single i 1) - 1), ⟨mon (Pi.single i 1) - 1, rfl⟩⟩
  have hα0 : α 0 ≠ 0 := by
    intro h0
    have hv : Dsp.projLau (mon (Pi.single 0 1) - 1) = 0 := congrArg Subtype.val h0
    have hev := congrArg (ev (observedLength ell)) hv
    rw [map_sub, Dsp.projLau_mon, map_one, ev_sub, ev_mon, ← mon_zero, ev_mon, obs_zero, sub_zero,
      ev_zero] at hev
    rw [Dsp.obs_proj lengths hb, obs_single] at hev
    exact (lengths.1 0).ne' hev
  have hrow : α ᵥ* B = 0 := by
    funext j
    apply Subtype.ext
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, ZeroMemClass.coe_zero,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, B, α, Matrix.of_apply]
    have hbdj : bd (infl sigma j.1 Y₀) = 0 := by rw [bd_infl, hbd, map_zero]
    have hproj := congrArg Dsp.projLau hbdj
    rw [map_zero] at hproj
    unfold bd at hproj
    rw [map_sum] at hproj
    simpa only [map_mul, SplitData.projChain] using hproj
  let K := FractionRing R
  let ιK : R →+* K := algebraMap R K
  have hdetK : (B.map ιK).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => ιK (α i),
      fun h => hα0 (IsFractionRing.injective R K ((congrFun h 0).trans (map_zero ιK).symm)), ?_⟩
    ext j
    have h1 := congrArg ιK (congrFun hrow j)
    simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using h1
  obtain ⟨vK, hvK0, hvK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  -- Clear denominators in `FractionRing R`
  have hrep : ∀ j : Fin (p + 1), ∃ (a : R) (s : nonZeroDivisors R), vK j = IsLocalization.mk' K a s := by
    intro j
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (vK j)
    exact ⟨a, s, h.symm⟩
  choose a s hs using hrep
  let denom : nonZeroDivisors R := ∏ j : Fin (p + 1), s j
  let fR : Fin (p + 1) → R := fun j => a j * ∏ k ∈ Finset.univ.erase j, (s k : R)
  have hfR_eq : ∀ j : Fin (p + 1), ιK (fR j) = ιK (denom : R) * vK j := by
    intro j
    rw [hs j]
    have hprod : (denom : R) = (s j : R) * ∏ k ∈ Finset.univ.erase j, (s k : R) := by
      simp only [denom, Submonoid.coe_finsetProd]
      exact (Finset.mul_prod_erase Finset.univ (fun k => (s k : R)) (Finset.mem_univ j)).symm
    have hcancel : ιK (s j : R) * IsLocalization.mk' K (a j) (s j) = ιK (a j) :=
      IsLocalization.mk'_spec' K (a j) (s j)
    simp only [fR, hprod, map_mul]
    rw [mul_comm (ιK (s j : R)), mul_assoc, hcancel, mul_comm]
  have hfR_nz : ∃ j, fR j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hvK0
    refine ⟨j, fun h0 => ?_⟩
    have h1 := hfR_eq j
    rw [h0, map_zero] at h1
    have hd0 : ιK (denom : R) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero denom.2 (IsFractionRing.injective R K (h.trans (map_zero ιK).symm))
    exact hj ((mul_eq_zero.mp h1.symm).resolve_left hd0)
  have hfR_mul : B *ᵥ fR = 0 := by
    funext i
    apply IsFractionRing.injective R K
    simp only [Pi.zero_apply, map_zero]
    have h1 : ιK ((B *ᵥ fR) i) = ιK (denom : R) * ((B.map ιK) *ᵥ vK) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hfR_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hvK, Pi.zero_apply, mul_zero]
  let f : Fin (p + 1) → Lau (p + 1) := fun j => (fR j).val
  have hff : ∀ j, Dsp.projLau (f j) = f j := fun j => by
    obtain ⟨x, hx⟩ := (fR j).property
    change Dsp.projLau (fR j).val = (fR j).val
    rw [← hx, projLau_idem]
  have hfnz : ∃ j, f j ≠ 0 := by
    obtain ⟨j, hj⟩ := hfR_nz
    exact ⟨j, fun h0 => hj (Subtype.ext h0)⟩
  have hrel : ∑ j : Fin (p + 1), f j • Dsp.projChain (infl sigma j.1 Y₀) = 0 := by
    funext i
    have hi := congrArg Subtype.val (congrFun hfR_mul i)
    simp only [Matrix.mulVec, dotProduct, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, B, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [f, mul_comm] using hi
  exact ⟨f, hff, hfnz, hrel, (Dsp.ghost_mahler_zero hb nil lengths fg fh hg0 hnotSlow hslow f hff hrel).2⟩

/-- **Combined unconditional `k = 1` ActiveSetup + extreme-alignment + Mahler-equation theorem**:
wires `trap_neutral_charge` directly into `ActiveSetup`, `ActiveSetup.top_max`,
`ActiveSetup.top_min`, and a nontrivial `P`-fixed Mahler equation of degree `p`. -/
theorem exists_active_mahler_of_k_eq_one {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (det : sigma.mat.det = 0) (ψ : Fin (p + 1) → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat ^ (p + 1)) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (a b : Fin (p + 1)) (g h : Lau (p + 1)) (hg : g ≠ 0) (hh : h ≠ 0)
      (f : Fin (p + 1) → Lau (p + 1)),
      a ≠ b ∧ Dsp.projLau g = g ∧ Dsp.projLau h = h ∧
      ActiveSetup sigma beta ell Dsp [a, b] [b, a] g h ∧
      (maxLen ell h hh - maxLen ell g hg =
        (beta - 1) * topP sigma beta ell (chain [a, b] 0 - chain [b, a] 0) ∧
        |lcLen ell h hh| = |lcLen ell g hg|) ∧
      (minLen ell h hh - minLen ell g hg =
        (beta - 1) * botP sigma beta ell (chain [a, b] 0 - chain [b, a] 0) ∧
        |tcLen ell h hh| = |tcLen ell g hg|) ∧
      (∀ j, Dsp.projLau (f j) = f j) ∧
      (∃ j, f j ≠ 0) ∧
      ∑ j : Fin (p + 1), f j * muTail sigma g j.1 p * muProd sigma h j.1 = 0 := by
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨a, b, g, h, hab, hg, hh, fg, fh, hbd, hA, -⟩ :=
    exists_active_setup_of_k_eq_one pisot lengths Dsp hpq hq0 det ψ ne perron kill
  obtain ⟨f, hff, hfnz, -, hmahler⟩ :=
    exists_proj_mahler_relation_of_closed hb nil lengths Dsp hbd hA.notSlow fg fh hg hA.slow
  exact ⟨a, b, g, h, hg, hh, f, hab, fg, fh, hA, hA.top_max hg hh, hA.top_min hg hh, hff, hfnz, hmahler⟩

end CramerSlowRelation

/-! ## Pillar 7: Discrete Valuation `ordEll`, Non-Kernel Active Squares & Exact Eigenchain (`p = 2, k = 1`)

Refines Pillar 6 with pure algebraic tools (zero limits, zero derivatives):
1. `taylorCoeff` / `ordEll`: exact discrete valuation along `ell` on `P`-fixed Laurent polynomials
   (`ordEll (f * g) = ordEll f + ordEll g`, `ordEll (mu 1 f) = ordEll f`).
2. `exists_active_square_nonker`: for `p ≥ 2`, `k = 1`, constructs an explicit closed non-slow
   elementary square `Y₀ = chain [a, b] 0 - chain [b, a] 0` with BOTH `ψ · moment Y₀ ≠ 0` AND
   `M *ᵥ moment Y₀ ≠ 0` (and `M² *ᵥ moment Y₀ ≠ 0`).
3. `ordEll_cramer_drop`: proves `ordEll g = p + 1 < ordEll h` for the Cramer slow-quotient pair.
4. `exact_slow_eigenchain_of_p_eq_two`: for `p = 2, k = 1`, kills all degenerate cases (`f 2 = 0`,
   `f 0 = 0`, `S̃₀ = 0`), produces a nonzero closed slow eigenchain `S̃₀` with
   `(f 2 * h) • projChain (infl 1 S̃₀) = (f 0 * mu 1 g) • S̃₀`, and proves the exact cross-product
   determinant identity `f 0 * mu 1 g * mu 1 w̃₀ * α₀ = f 2 * g * w̃₀ * mu 1 α₀ * det(projSubLau)`
   together with `(projSubLau Dsp).det ≠ 0`.
-/

section ExactEigenchain

open Polynomial

/-- Normalized `m`-th moment (formal `m`-th Taylor coefficient of `t ↦ ev (exp (t · ℓ)) f` at `0`). -/
noncomputable def taylorCoeff (ell : Fin n → ℝ) (m : ℕ) (f : Lau n) : ℝ :=
  ev (fun v => (observedLength ell v) ^ m) f / (m.factorial : ℝ)

theorem taylorCoeff_zero_fun (ell : Fin n → ℝ) (m : ℕ) : taylorCoeff ell m (0 : Lau n) = 0 := by
  simp [taylorCoeff, ev_zero]

theorem taylorCoeff_add (ell : Fin n → ℝ) (m : ℕ) (f g : Lau n) :
    taylorCoeff ell m (f + g) = taylorCoeff ell m f + taylorCoeff ell m g := by
  simp [taylorCoeff, ev_add, add_div]

theorem taylorCoeff_neg (ell : Fin n → ℝ) (m : ℕ) (f : Lau n) :
    taylorCoeff ell m (-f) = -taylorCoeff ell m f := by
  simp [taylorCoeff, ev_neg, neg_div]

theorem taylorCoeff_sub (ell : Fin n → ℝ) (m : ℕ) (f g : Lau n) :
    taylorCoeff ell m (f - g) = taylorCoeff ell m f - taylorCoeff ell m g := by
  simp [taylorCoeff, ev_sub, sub_div]

theorem taylorCoeff_sum {ι : Type*} (ell : Fin n → ℝ) (m : ℕ) (s : Finset ι) (f : ι → Lau n) :
    taylorCoeff ell m (∑ i ∈ s, f i) = ∑ i ∈ s, taylorCoeff ell m (f i) := by
  simp [taylorCoeff, ev_sum, Finset.sum_div]

theorem taylorCoeff_single (ell : Fin n → ℝ) (m : ℕ) (v : Fin n → ℤ) (c : ℤ) :
    taylorCoeff ell m (AddMonoidAlgebra.single v c) =
      (c : ℝ) * (observedLength ell v) ^ m / (m.factorial : ℝ) := by
  unfold taylorCoeff
  refine congrArg (· / _) ?_
  by_cases hc : c = 0
  · subst hc; simp [ev_zero]
  · simp [ev, Finsupp.support_single, hc]

theorem taylorCoeff_zsmul (ell : Fin n → ℝ) (m : ℕ) (c : ℤ) (f : Lau n) :
    taylorCoeff ell m (c • f) = (c : ℝ) * taylorCoeff ell m f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  rw [Finset.smul_sum, taylorCoeff_sum, taylorCoeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AddMonoidAlgebra.smul_single', taylorCoeff_single, taylorCoeff_single, Int.cast_mul]
  ring

theorem taylorCoeff_zero_idx (ell : Fin n → ℝ) (f : Lau n) :
    taylorCoeff ell 0 f = ev (fun _ => 1) f := by
  simp [taylorCoeff]

theorem taylorCoeff_one_idx (ell : Fin n → ℝ) (f : Lau n) :
    taylorCoeff ell 1 f = ev (observedLength ell) f := by
  simp [taylorCoeff]

theorem taylorCoeff_mul (ell : Fin n → ℝ) (m : ℕ) (f g : Lau n) :
    taylorCoeff ell m (f * g) =
      ∑ k ∈ Finset.range (m + 1), taylorCoeff ell k f * taylorCoeff ell (m - k) g := by
  conv_lhs => rw [expand f, expand g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, taylorCoeff_sum]
  have hsingle (u v : Fin n → ℤ) (a b : ℤ) :
      taylorCoeff ell m (AddMonoidAlgebra.single u a * AddMonoidAlgebra.single v b) =
        ∑ k ∈ Finset.range (m + 1),
          taylorCoeff ell k (AddMonoidAlgebra.single u a) *
          taylorCoeff ell (m - k) (AddMonoidAlgebra.single v b) := by
    rw [AddMonoidAlgebra.single_mul_single, taylorCoeff_single, obsLen_add, add_pow]
    simp_rw [taylorCoeff_single]
    rw [Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (m.choose k : ℝ) = (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hkm
      have hR : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast hnat
      have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hmk0 : ((m - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - k)
      rw [eq_div_iff (mul_ne_zero hk0 hmk0), ← mul_assoc, hR]
    have hm0 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hmk0 : ((m - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - k)
    rw [hch]
    field_simp [hm0, hk0, hmk0]
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [expand f, expand g, taylorCoeff_sum, taylorCoeff_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem taylorCoeff_mu_one {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (m : ℕ) (f : Lau n) :
    taylorCoeff ell m (mu sigma 1 f) = beta ^ m * taylorCoeff ell m f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  rw [map_sum, taylorCoeff_sum, taylorCoeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mu_single, taylorCoeff_single, taylorCoeff_single, ell_pow_hom lengths 1 v, pow_one, mul_pow]
  ring

theorem taylorCoeff_projLau {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Dsp : SplitData sigma) (m : ℕ) (f : Lau n) :
    taylorCoeff ell m (Dsp.projLau f) = taylorCoeff ell m f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  rw [map_sum, taylorCoeff_sum, taylorCoeff_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [SplitData.projLau_single, taylorCoeff_single, taylorCoeff_single, Dsp.obs_proj lengths hb]

/-- Any nonzero `P`-fixed Laurent polynomial has a nonzero Taylor coefficient along `ell`. -/
theorem exists_taylorCoeff_ne_zero {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) :
    ∃ m : ℕ, taylorCoeff ell m f ≠ 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := lau_support_nonempty hf
  let Q : ℝ[X] := ∏ u ∈ f.coeff.support.erase v₀, (X - C (observedLength ell u))
  have hQ0 : Q.eval (observedLength ell v₀) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    have hinj := Dsp.ell_inj_supp hb nil lengths ff v₀ u
      (Finsupp.mem_support_iff.mp hv₀)
      (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hu)) heq
    exact (Finset.mem_erase.mp hu).1 hinj.symm
  have hQother : ∀ u ∈ f.coeff.support, u ≠ v₀ → Q.eval (observedLength ell u) = 0 := by
    intro u hu hne
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hu⟩) ?_
    simp
  have hsum_ne : ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * Q.eval (observedLength ell v) ≠ 0 := by
    rw [Finset.sum_eq_single v₀]
    · exact mul_ne_zero (by exact_mod_cast Finsupp.mem_support_iff.mp hv₀) hQ0
    · intro u hu hne; rw [hQother u hu hne, mul_zero]
    · intro h; exact absurd hv₀ h
  by_contra! hall
  apply hsum_ne
  have hQexp : ∀ x : ℝ, Q.eval x = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * x ^ j := fun x =>
    Polynomial.eval_eq_sum_range x
  simp_rw [hQexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := hall j
  unfold taylorCoeff ev at hj
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h0 : ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * observedLength ell v ^ j = 0 :=
    (div_eq_zero_iff.mp hj).resolve_right hfac
  calc ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * (Q.coeff j * observedLength ell v ^ j)
      = Q.coeff j * ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * observedLength ell v ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by rw [h0, mul_zero]

/-- Exact vanishing order of a nonzero `P`-fixed Laurent polynomial along `ell`. -/
noncomputable def ordEll {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) : ℕ :=
  Nat.find (exists_taylorCoeff_ne_zero hb nil lengths Dsp ff hf)

theorem taylorCoeff_ordEll_ne_zero {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) :
    taylorCoeff ell (ordEll hb nil lengths Dsp ff hf) f ≠ 0 :=
  Nat.find_spec (exists_taylorCoeff_ne_zero hb nil lengths Dsp ff hf)

theorem taylorCoeff_lt_ordEll {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0)
    {m : ℕ} (hm : m < ordEll hb nil lengths Dsp ff hf) :
    taylorCoeff ell m f = 0 :=
  not_not.mp (Nat.find_min (exists_taylorCoeff_ne_zero hb nil lengths Dsp ff hf) hm)

theorem ordEll_eq_of_spec {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) {r : ℕ}
    (hlo : ∀ k < r, taylorCoeff ell k f = 0) (hne : taylorCoeff ell r f ≠ 0) :
    ordEll hb nil lengths Dsp ff hf = r := by
  have hle : ordEll hb nil lengths Dsp ff hf ≤ r := Nat.find_min' _ hne
  by_contra hne'
  exact taylorCoeff_ordEll_ne_zero hb nil lengths Dsp ff hf (hlo _ (lt_of_le_of_ne hle hne'))

theorem ordEll_mul {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f g : Lau n} (ff : Dsp.projLau f = f) (fg : Dsp.projLau g = g)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordEll hb nil lengths Dsp (by rw [Dsp.projLau_mul, ff, fg]) (mul_ne_zero hf hg) =
      ordEll hb nil lengths Dsp ff hf + ordEll hb nil lengths Dsp fg hg ∧
    taylorCoeff ell (ordEll hb nil lengths Dsp ff hf + ordEll hb nil lengths Dsp fg hg) (f * g) =
      taylorCoeff ell (ordEll hb nil lengths Dsp ff hf) f *
      taylorCoeff ell (ordEll hb nil lengths Dsp fg hg) g := by
  set rf := ordEll hb nil lengths Dsp ff hf
  set rg := ordEll hb nil lengths Dsp fg hg
  have hlo : ∀ m < rf + rg, taylorCoeff ell m (f * g) = 0 := by
    intro m hm
    rw [taylorCoeff_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkf : k < rf
    · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp ff hf hkf, zero_mul]
    · have hkg : m - k < rg := by omega
      rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fg hg hkg, mul_zero]
  have htop : taylorCoeff ell (rf + rg) (f * g) =
      taylorCoeff ell rf f * taylorCoeff ell rg g := by
    rw [taylorCoeff_mul, Finset.sum_eq_single rf]
    · simp
    · intro k hk hne
      have hkm : k ≤ rf + rg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkf : k < rf
      · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp ff hf hkf, zero_mul]
      · have hkg : rf + rg - k < rg := by omega
        rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fg hg hkg, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hne : taylorCoeff ell (rf + rg) (f * g) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp ff hf)
      (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fg hg)
  exact ⟨ordEll_eq_of_spec hb nil lengths Dsp _ _ hlo hne, htop⟩

theorem ordEll_mu_one {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) :
    ordEll hb nil lengths Dsp (Dsp.projLau_fix_mu ff 1) (Dsp.mu_one_ne_zero hb nil lengths ff hf) =
      ordEll hb nil lengths Dsp ff hf := by
  set rf := ordEll hb nil lengths Dsp ff hf
  refine ordEll_eq_of_spec hb nil lengths Dsp _ _ (fun k hk => ?_) ?_
  · rw [taylorCoeff_mu_one lengths, taylorCoeff_lt_ordEll hb nil lengths Dsp ff hf hk, mul_zero]
  · rw [taylorCoeff_mu_one lengths]
    exact mul_ne_zero (pow_ne_zero _ hb.ne') (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp ff hf)

/-- Product of `|s|` Laurent polynomials each having augmentation `0` has `taylorCoeff m = 0` for
`m < |s|` and `taylorCoeff |s| = ∏ i ∈ s, ev ell (F i)`. -/
theorem taylorCoeff_prod_of_aug_zero {ι : Type*} [DecidableEq ι] (ell : Fin n → ℝ)
    (s : Finset ι) (F : ι → Lau n) (haug : ∀ i ∈ s, ev (fun _ => 1) (F i) = 0) :
    (∀ m < s.card, taylorCoeff ell m (∏ i ∈ s, F i) = 0) ∧
    taylorCoeff ell s.card (∏ i ∈ s, F i) = ∏ i ∈ s, ev (observedLength ell) (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm => absurd hm (by simp), ?_⟩
    simp only [Finset.card_empty, Finset.prod_empty, taylorCoeff_zero_idx]
    rw [← mon_zero, ev_mon]
  | insert a s ha ih =>
    obtain ⟨ih_lo, ih_top⟩ := ih (fun i hi => haug i (Finset.mem_insert_of_mem hi))
    have ha0 : taylorCoeff ell 0 (F a) = 0 := by
      rw [taylorCoeff_zero_idx]; exact haug a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    constructor
    · intro m hm
      rw [taylorCoeff_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [ha0, zero_mul]
      · have hms : m - k < s.card := by omega
        rw [ih_lo (m - k) hms, mul_zero]
    · rw [taylorCoeff_mul, Finset.prod_insert ha, Finset.sum_eq_single 1]
      · rw [taylorCoeff_one_idx, Nat.add_sub_cancel, ih_top]
      · intro k hk hne
        have hkm : k ≤ s.card + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [ha0, zero_mul]
        · have hms : s.card + 1 - k < s.card := by omega
          rw [ih_lo _ hms, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Determinant of a `p × p` matrix of augmentation-zero Laurent polynomials has vanishing Taylor
coefficients below `p`, and `p`-th Taylor coefficient equal to `det (ev ell A)`. -/
theorem taylorCoeff_det_of_aug_zero {p : ℕ} (ell : Fin (p + 1) → ℝ)
    (A : Matrix (Fin p) (Fin p) (Lau (p + 1)))
    (haug : ∀ i j, ev (fun _ => 1) (A i j) = 0) :
    (∀ m < p, taylorCoeff ell m A.det = 0) ∧
    taylorCoeff ell p A.det = (Matrix.of fun i j => ev (observedLength ell) (A i j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  constructor
  · intro m hm
    rw [taylorCoeff_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, taylorCoeff_zsmul]
    have hprod := (taylorCoeff_prod_of_aug_zero ell Finset.univ (fun i => A (σ i) i)
      (fun i _ => haug (σ i) i)).1 m (by simpa using hm)
    rw [hprod, mul_zero]
  · rw [taylorCoeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, taylorCoeff_zsmul]
    have hprod := (taylorCoeff_prod_of_aug_zero ell Finset.univ (fun i => A (σ i) i)
      (fun i _ => haug (σ i) i)).2
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    simp [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]

/-- For `k = 1`, `M` is injective on `Im(P)`, so `M *ᵥ v = 0` over `ℝ` forces `P *ᵥ v = 0` and
`v = (ψZ · v) • G₀`, and `M² *ᵥ v = 0` forces `M *ᵥ v = 0`. -/
theorem ker_mat_real_of_k_eq_one {p : ℕ} {sigma : Subst (p + 1)} (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin (p + 1) → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) :
    (∀ v : Fin (p + 1) → ℝ, (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v = 0 →
      v = (∑ c, (ψZ c : ℝ) * v c) • (fun a => (G₀ a : ℝ))) ∧
    (∀ v : Fin (p + 1) → ℝ,
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v) = 0 →
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v = 0) := by
  set M := sigma.mat
  set MR := M.map (Int.castRingHom ℝ)
  set PR := Dsp.P.map (Int.castRingHom ℝ)
  have hMP : M * Dsp.P = M := by
    have h : M * (1 - Dsp.P) = 0 := by
      refine mat_ext_mulVec fun x => ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, Dsp.ghost_apply hQ,
        Matrix.mulVec_smul, MG, smul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hmap_mul (X Y : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ) :
      (X * Y).map (Int.castRingHom ℝ) = X.map (Int.castRingHom ℝ) * Y.map (Int.castRingHom ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  have hMPR : MR * PR = MR := by rw [← hmap_mul, hMP]
  have hPM : Dsp.P * M = M := Dsp.comm.trans hMP
  have hPMR : PR * MR = MR := by rw [← hmap_mul, hPM]
  -- `(aeval M q) * M^(p+1) = 0` by Cayley-Hamilton
  have hCH : M * aeval M q = 0 := by
    have h := Matrix.aeval_self_charpoly M
    rw [hpq, map_mul, aeval_X] at h
    exact h
  have hcomm : aeval M q * M = M * aeval M q := by
    have h1 := map_mul (aeval M) q X
    have h2 := map_mul (aeval M) X q
    rw [aeval_X] at h1 h2
    rw [← h1, mul_comm q X, h2]
  have hQpow : aeval M q * M ^ (p + 1) = 0 := by
    rw [pow_succ', ← mul_assoc, hcomm, mul_assoc, ← mul_assoc M (aeval M q), hCH, zero_mul]
  have hQP : aeval M q * Dsp.P = 0 := by
    have hN : Dsp.N • (aeval M q * Dsp.P) = 0 := by
      rw [← mul_smul_comm, Dsp.perron, ← mul_assoc, hQpow, zero_mul]
    ext i j
    have hij := congrArg (fun A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ => A i j) hN
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    exact (mul_eq_zero.mp hij).resolve_left Dsp.N0
  have hmap_add (X Y : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ) :
      (X + Y).map (Int.castRingHom ℝ) = X.map (Int.castRingHom ℝ) + Y.map (Int.castRingHom ℝ) := by
    ext i j; simp
  have hmap_aeval (r : ℤ[X]) : (aeval M r).map (Int.castRingHom ℝ) = aeval MR r := by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ =>
      rw [map_add, map_add, hmap_add, ih₁, ih₂]
    | monomial n c =>
      have hpow : (M ^ n).map (Int.castRingHom ℝ) = MR ^ n := by
        induction n with
        | zero => ext a b; by_cases h : a = b <;> simp [h]
        | succ k ihk => rw [pow_succ, pow_succ, hmap_mul, ihk]
      ext i j
      have hsc := congrArg (fun A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => A i j) hpow
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hsc
      simp only [aeval_monomial, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Int.cast_mul, hsc, Pi.algebraMap_apply]
      rfl
  have hQPR : aeval MR q * PR = 0 := by
    rw [← hmap_aeval, ← hmap_mul, hQP]
    ext i j; simp
  have hPv0 : ∀ v : Fin (p + 1) → ℝ, MR *ᵥ v = 0 → PR *ᵥ v = 0 := by
    intro v hv
    have hMPv : MR *ᵥ (PR *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, hMPR, hv]
    have hqdec : q = X * q.divX + C (q.coeff 0) := (Polynomial.X_mul_divX_add q).symm
    have h0 : (aeval MR q) *ᵥ (PR *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, hQPR, Matrix.zero_mulVec]
    rw [hqdec, map_add, map_mul, aeval_X, aeval_C, Matrix.add_mulVec] at h0
    have hcommR : MR * aeval MR q.divX = aeval MR q.divX * MR := by
      have h1 := map_mul (aeval MR) X q.divX
      have h2 := map_mul (aeval MR) q.divX X
      rw [aeval_X] at h1 h2
      rw [← h1, mul_comm X q.divX, h2]
    rw [hcommR, ← Matrix.mulVec_mulVec, hMPv, Matrix.mulVec_zero, zero_add] at h0
    have hsc : (algebraMap ℤ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (q.coeff 0)) *ᵥ (PR *ᵥ v) =
        (q.coeff 0 : ℝ) • (PR *ᵥ v) := by
      ext i
      rw [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
      rfl
    rw [hsc] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hq0)
  constructor
  · intro v hv
    have hpv := hPv0 v hv
    have hQR : (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) - PR =
        Matrix.vecMulVec (fun a => (G₀ a : ℝ)) (fun b => (ψZ b : ℝ)) := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) hQ
      ext i j
      have hij := congrArg (fun A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => A i j) h
      simpa [PR, Matrix.vecMulVec_apply, Matrix.one_apply] using hij
    have h1 := congrArg (fun A => A *ᵥ v) hQR
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hpv, sub_zero] at h1
    ext i
    have hi := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro v hv2
    have hp := hPv0 (MR *ᵥ v) hv2
    rw [Matrix.mulVec_mulVec, hPMR] at hp
    exact hp

/-- For `p ≥ 2` and `k = 1`, there exists an explicit closed non-slow elementary square
`Y₀ = chain [a, b] 0 - chain [b, a] 0` with BOTH `ψ · moment Y₀ ≠ 0` AND `M *ᵥ moment Y₀ ≠ 0`. -/
theorem exists_active_square_nonker {p : ℕ} (hp2 : 2 ≤ p) {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin (p + 1) → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) {c : ℝ} (ψ : Fin (p + 1) → ℝ)
    (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (_c0 : c ≠ 0)
    (hG_ell : observedLength ell G₀ = 0) (hG_ψ : observedLength ψ G₀ ≠ 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ a b : Fin (p + 1), a ≠ b ∧
      bd (chain [a, b] 0 - chain [b, a] 0) = 0 ∧
      len ell [b, a] = len ell [a, b] ∧
      (∑ d, ψ d * moment ell (chain [a, b] 0 - chain [b, a] 0) d ≠ 0) ∧
      ¬ Slow sigma ell (chain [a, b] 0 - chain [b, a] 0) ∧
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell (chain [a, b] 0 - chain [b, a] 0) ≠ 0 := by
  have hmom_sq (a b : Fin (p + 1)) :
      moment ell (chain [a, b] 0 - chain [b, a] 0) =
        fun d => (if d = b then ell a else 0) - (if d = a then ell b else 0) := by
    funext d
    unfold moment
    rw [Pi.sub_apply, ev_sub]
    exact congrArg₂ (· - ·) (moment_chain_pair ell a b d) (moment_chain_pair ell b a d)
  have hψ_sq (a b : Fin (p + 1)) :
      ∑ d, ψ d * moment ell (chain [a, b] 0 - chain [b, a] 0) d = ψ b * ell a - ψ a * ell b := by
    simp only [hmom_sq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbd_sq (a b : Fin (p + 1)) : bd (chain [a, b] 0 - chain [b, a] 0) = 0 := by
    rw [bd_sub, bd_chain, bd_chain, ab_cons, ab_cons, ab_nil, ab_cons, ab_cons, ab_nil]
    have heq : (0 : Fin (p + 1) → ℤ) + (Pi.single a 1 + (Pi.single b 1 + 0)) =
        0 + (Pi.single b 1 + (Pi.single a 1 + 0)) := by abel
    rw [heq]; abel
  have hlen_sq (a b : Fin (p + 1)) : len ell [b, a] = len ell [a, b] := by
    unfold len; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  obtain ⟨a₀, b₀, hab₀, hbd₀, hlen₀, hnz₀, hns₀⟩ :=
    exists_non_slow_square lengths ψ kill G₀ hG_ell hG_ψ
  by_cases hM₀ : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell (chain [a₀, b₀] 0 - chain [b₀, a₀] 0) ≠ 0
  · exact ⟨a₀, b₀, hab₀, hbd₀, hlen₀, hnz₀, hns₀, hM₀⟩
  push Not at hM₀
  have hker := (ker_mat_real_of_k_eq_one Dsp hpq hq0 hQ MG).1 _ hM₀
  have hψZ_nz : ∑ d, (ψZ d : ℝ) * moment ell (chain [a₀, b₀] 0 - chain [b₀, a₀] 0) d ≠ 0 := by
    intro h0
    apply hnz₀
    rw [hψ]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ d, c * (ψZ d : ℝ) * moment ell (chain [a₀, b₀] 0 - chain [b₀, a₀] 0) d
        = c * ∑ d, (ψZ d : ℝ) * moment ell (chain [a₀, b₀] 0 - chain [b₀, a₀] 0) d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  -- Pick a third letter `c₁ ∉ {a₀, b₀}`
  have hcard : ({a₀, b₀} : Finset (Fin (p + 1))).card < (Finset.univ : Finset (Fin (p + 1))).card := by
    have h1 : ({a₀, b₀} : Finset (Fin (p + 1))).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₁, _, hc₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hca : c₁ ≠ a₀ := fun h => hc₁ (by simp [h])
  have hcb : c₁ ≠ b₀ := fun h => hc₁ (by simp [h])
  have hG_c₁ : (G₀ c₁ : ℝ) = 0 := by
    have h1 := congrFun hker c₁
    have h0 : moment ell (chain [a₀, b₀] 0 - chain [b₀, a₀] 0) c₁ = 0 := by
      rw [hmom_sq]; simp [hcb, hca]
    rw [h0] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hψZ_nz
  have hM_ne : ∀ x : Fin (p + 1), x ≠ c₁ →
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell (chain [x, c₁] 0 - chain [c₁, x] 0) ≠ 0 := by
    intro x hx hMx
    have hk := (ker_mat_real_of_k_eq_one Dsp hpq hq0 hQ MG).1 _ hMx
    have hc := congrFun hk c₁
    rw [hmom_sq] at hc
    simp only [↓reduceIte, hx.symm, sub_zero, Pi.smul_apply, smul_eq_mul, hG_c₁, mul_zero] at hc
    exact (lengths.1 x).ne' hc
  by_cases ha_nz : ψ c₁ * ell a₀ - ψ a₀ * ell c₁ ≠ 0
  · have hnz : ∑ d, ψ d * moment ell (chain [a₀, c₁] 0 - chain [c₁, a₀] 0) d ≠ 0 := by
      rw [hψ_sq]; exact ha_nz
    exact ⟨a₀, c₁, hca.symm, hbd_sq a₀ c₁, hlen_sq a₀ c₁, hnz,
      fun hs => hnz (kill _ (hbd_sq a₀ c₁) hs), hM_ne a₀ hca.symm⟩
  · push Not at ha_nz
    have hb_nz : ψ c₁ * ell b₀ - ψ b₀ * ell c₁ ≠ 0 := by
      intro hb0
      apply hnz₀
      rw [hψ_sq]
      have hlc : ell c₁ ≠ 0 := (lengths.1 c₁).ne'
      have hmul : (ψ b₀ * ell a₀ - ψ a₀ * ell b₀) * ell c₁ = 0 := by
        linear_combination ell b₀ * ha_nz - ell a₀ * hb0
      exact (mul_eq_zero.mp hmul).resolve_right hlc
    have hnz : ∑ d, ψ d * moment ell (chain [b₀, c₁] 0 - chain [c₁, b₀] 0) d ≠ 0 := by
      rw [hψ_sq]; exact hb_nz
    exact ⟨b₀, c₁, hcb.symm, hbd_sq b₀ c₁, hlen_sq b₀ c₁, hnz,
      fun hs => hnz (kill _ (hbd_sq b₀ c₁) hs), hM_ne b₀ hcb.symm⟩

/-- Projected Laurent substitution matrix: `projSubLau Dsp a b = Dsp.projLau (subLau sigma a b)`. -/
noncomputable def projSubLau {sigma : Subst n} (Dsp : SplitData sigma) :
    Matrix (Fin n) (Fin n) (Lau n) :=
  fun a b => Dsp.projLau (subLau sigma a b)

theorem projChain_infl_one_eq_mulVec {sigma : Subst n} (Dsp : SplitData sigma)
    {G₀ ψZ : Fin n → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) (X : Fin n → Lau n) (a : Fin n) :
    Dsp.projChain (infl sigma 1 X) a =
      ∑ b, projSubLau Dsp a b * mu sigma 1 (Dsp.projChain X b) := by
  have h1 : infl sigma 1 X = infl sigma 1 (Dsp.projChain X) :=
    (Dsp.infl_projChain_one hQ MG X).symm
  rw [h1]
  simp only [SplitData.projChain, infl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul, projSubLau, subLau]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Dsp.projLau_fix_mu (projLau_idem Dsp (X b)) 1, mul_comm]

theorem projLau_bd_row_projSubLau {sigma : Subst n} (Dsp : SplitData sigma) (b : Fin n) :
    ∑ a, Dsp.projLau (mon (Pi.single a 1) - 1) * projSubLau Dsp a b =
      mu sigma 1 (Dsp.projLau (mon (Pi.single b 1) - 1)) := by
  have hbd : bd (chain (sigma.iter 1 b) 0) = mon (ab (sigma.iter 1 b)) - 1 := by
    rw [bd_chain, zero_add, mon_zero]
  have hab : ab (sigma.iter 1 b) = sigma.mat *ᵥ Pi.single b 1 := by
    funext a
    simp only [ab, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Subst.mat, Subst.iter]
    simp
  have hp := congrArg Dsp.projLau hbd
  unfold bd at hp
  rw [map_sum] at hp
  simp only [map_mul] at hp
  have hp2 : Dsp.projLau (mon (ab (sigma.iter 1 b)) - 1) =
      mon (Dsp.P *ᵥ ab (sigma.iter 1 b)) - 1 := by
    rw [map_sub, Dsp.projLau_mon, map_one]
  rw [hp2] at hp
  change ∑ a, Dsp.projLau (mon (Pi.single a 1) - 1) * projSubLau Dsp a b =
    mon (Dsp.P *ᵥ ab (sigma.iter 1 b)) - 1 at hp
  rw [hp, hab, map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one,
    Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]

/-- 3D cross product over any commutative ring. -/
def cross3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

theorem cross3_self {R : Type*} [CommRing R] (u : Fin 3 → R) : cross3 u u = 0 := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_right {R : Type*} [CommRing R] (u v : Fin 3 → R) (c : R) :
    cross3 u (c • v) = c • cross3 u v := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_left {R : Type*} [CommRing R] (u v : Fin 3 → R) (c : R) :
    cross3 (c • u) v = c • cross3 u v := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_sub_right {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem fin3_forall (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem cross3_mulVec_adjugate {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (u v : Fin 3 → R) :
    cross3 (A *ᵥ u) (A *ᵥ v) = A.adjugate.transpose *ᵥ cross3 u v := by
  funext i
  refine fin3_forall (fun i => cross3 (A *ᵥ u) (A *ᵥ v) i = (A.adjugate.transpose *ᵥ cross3 u v) i) ?_ ?_ ?_ i
  · simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem cross3_proportional_of_orth {R : Type*} [CommRing R] (w u v : Fin 3 → R)
    (hu : w ⬝ᵥ u = 0) (hv : w ⬝ᵥ v = 0) (a b : Fin 3) :
    w b * cross3 u v a = w a * cross3 u v b := by
  simp only [dotProduct, Fin.sum_univ_three] at hu hv
  refine fin3_forall (fun a => ∀ b, w b * cross3 u v a = w a * cross3 u v b) ?_ ?_ ?_ a b
  · refine fin3_forall _ (by simp [cross3])
      (by simp only [cross3]; linear_combination v 2 * hu - u 2 * hv)
      (by simp only [cross3]; linear_combination u 1 * hv - v 1 * hu)
  · refine fin3_forall _
      (by simp only [cross3]; linear_combination u 2 * hv - v 2 * hu)
      (by simp [cross3])
      (by simp only [cross3]; linear_combination v 0 * hu - u 0 * hv)
  · refine fin3_forall _
      (by simp only [cross3]; linear_combination v 1 * hu - u 1 * hv)
      (by simp only [cross3]; linear_combination u 0 * hv - v 0 * hu)
      (by simp [cross3])

theorem cross3_zero_iff_collinear_0 {R : Type*} [CommRing R] [IsDomain R] (w u v : Fin 3 → R)
    (hu : w ⬝ᵥ u = 0) (hv : w ⬝ᵥ v = 0) (hw0 : w 0 ≠ 0) :
    cross3 u v 0 = 0 ↔ cross3 u v = 0 := by
  constructor
  · intro h0
    funext i
    have h := cross3_proportional_of_orth w u v hu hv i 0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hw0
  · intro h; exact congrFun h 0

theorem cross3_det_identity_of_eigen {sigma : Subst 3} (Dsp : SplitData sigma)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {g h f0 f2 : Lau 3} (hh : h ≠ 0)
    {Y₀ S₀ : Fin 3 → Lau 3} (hbd : bd Y₀ = 0)
    (hS₀_def : S₀ = g • Dsp.projChain (infl sigma 1 Y₀) - h • Dsp.projChain Y₀)
    (hS₀_fix : ∀ d, Dsp.projLau (S₀ d) = S₀ d)
    (heigen : (f2 * h) • Dsp.projChain (infl sigma 1 S₀) = (f0 * mu sigma 1 g) • S₀) :
    let wt0 := fun d : Fin 3 => Dsp.projLau (mon (Pi.single d 1) - 1)
    let α₀ := cross3 S₀ (Dsp.projChain Y₀) 0
    f0 * mu sigma 1 g * mu sigma 1 (wt0 0) * α₀ =
      f2 * g * wt0 0 * mu sigma 1 α₀ * (projSubLau Dsp).det := by
  intro wt0 α₀
  set P₀ : Fin 3 → Lau 3 := Dsp.projChain Y₀
  set P₁ : Fin 3 → Lau 3 := Dsp.projChain (infl sigma 1 Y₀)
  have hbd1 : bd (infl sigma 1 Y₀) = 0 := by rw [bd_infl, hbd, map_zero]
  have hwt0_orth : ∀ Z : Fin 3 → Lau 3, bd Z = 0 → wt0 ⬝ᵥ Dsp.projChain Z = 0 := by
    intro Z hZ
    have hp := congrArg Dsp.projLau hZ
    unfold bd at hp
    rw [map_sum, map_zero] at hp
    simp only [map_mul] at hp
    exact hp
  have hP₀_orth : wt0 ⬝ᵥ P₀ = 0 := hwt0_orth Y₀ hbd
  have hP₁_orth : wt0 ⬝ᵥ P₁ = 0 := hwt0_orth (infl sigma 1 Y₀) hbd1
  have hS₀_orth : wt0 ⬝ᵥ S₀ = 0 := by
    rw [hS₀_def]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ d : Fin 3, wt0 d * (g * P₁ d) = g * (wt0 ⬝ᵥ P₁) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have h2 : ∑ d : Fin 3, wt0 d * (h * P₀ d) = h * (wt0 ⬝ᵥ P₀) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, h2, hP₁_orth, hP₀_orth, mul_zero, mul_zero, sub_self]
  set Ap : Matrix (Fin 3) (Fin 3) (Lau 3) := projSubLau Dsp
  have hS₀_infl_mat : Dsp.projChain (infl sigma 1 S₀) = Ap *ᵥ (fun d => mu sigma 1 (S₀ d)) := by
    funext i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG S₀ i]
    simp only [Matrix.mulVec, dotProduct, Ap, SplitData.projChain, hS₀_fix]
  have hP₁_mat : P₁ = Ap *ᵥ (fun d => mu sigma 1 (P₀ d)) := by
    funext i
    change Dsp.projChain (infl sigma 1 Y₀) i = _
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG Y₀ i]
    rfl
  have hcross_infl : cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁ =
      Ap.adjugate.transpose *ᵥ (fun d => mu sigma 1 (cross3 S₀ P₀ d)) := by
    rw [hS₀_infl_mat, hP₁_mat, cross3_mulVec_adjugate]
    refine congrArg (Ap.adjugate.transpose *ᵥ ·) ?_
    funext i
    fin_cases i <;> simp [cross3, map_sub, map_mul]
  have hrow_w : Ap.transpose *ᵥ wt0 = fun d => mu sigma 1 (wt0 d) := by
    funext b
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Ap, wt0]
    convert projLau_bd_row_projSubLau Dsp b using 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hadj_w : Ap.adjugate.transpose *ᵥ (fun d => mu sigma 1 (wt0 d)) = Ap.det • wt0 := by
    rw [← hrow_w, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_adjugate,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcross_prop : wt0 0 • cross3 S₀ P₀ = α₀ • wt0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, α₀]
    exact (cross3_proportional_of_orth wt0 S₀ P₀ hS₀_orth hP₀_orth i 0).trans (mul_comm _ _)
  have hmu_cross_prop : mu sigma 1 (wt0 0) • (fun d => mu sigma 1 (cross3 S₀ P₀ d)) =
      mu sigma 1 α₀ • (fun d => mu sigma 1 (wt0 d)) := by
    funext i
    have hi := congrArg (mu sigma 1) (congrFun hcross_prop i)
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using hi
  have hstep1 : mu sigma 1 (wt0 0) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁ =
      (mu sigma 1 α₀ * Ap.det) • wt0 := by
    rw [hcross_infl, ← Matrix.mulVec_smul, hmu_cross_prop, Matrix.mulVec_smul, hadj_w, smul_smul]
  have hstep2 : g • cross3 S₀ P₁ = h • cross3 S₀ P₀ := by
    funext i
    rw [hS₀_def]
    fin_cases i <;> simp [cross3] <;> ring
  have hL : (f2 * h * g * mu sigma 1 (wt0 0)) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁ =
      (f0 * mu sigma 1 g * h * mu sigma 1 (wt0 0)) • cross3 S₀ P₀ := by
    calc (f2 * h * g * mu sigma 1 (wt0 0)) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁
        = (g * mu sigma 1 (wt0 0)) • cross3 ((f2 * h) • Dsp.projChain (infl sigma 1 S₀)) P₁ := by
          rw [cross3_smul_left, smul_smul]; exact congrArg (· • _) (by ring)
      _ = (g * mu sigma 1 (wt0 0)) • cross3 ((f0 * mu sigma 1 g) • S₀) P₁ := by rw [heigen]
      _ = (f0 * mu sigma 1 g * mu sigma 1 (wt0 0)) • (g • cross3 S₀ P₁) := by
          rw [cross3_smul_left, smul_smul, smul_smul]; exact congrArg (· • _) (by ring)
      _ = (f0 * mu sigma 1 g * h * mu sigma 1 (wt0 0)) • cross3 S₀ P₀ := by
          rw [hstep2, smul_smul]; exact congrArg (· • _) (by ring)
  have hR : (f2 * h * g * mu sigma 1 (wt0 0)) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁ =
      (f2 * h * g * (mu sigma 1 α₀ * Ap.det)) • wt0 := by
    calc (f2 * h * g * mu sigma 1 (wt0 0)) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁
        = (f2 * h * g) • (mu sigma 1 (wt0 0) • cross3 (Dsp.projChain (infl sigma 1 S₀)) P₁) := by
          rw [smul_smul]
      _ = (f2 * h * g * (mu sigma 1 α₀ * Ap.det)) • wt0 := by
          rw [hstep1, smul_smul]
  have heq0 := congrFun (hL.symm.trans hR) 0
  simp only [Pi.smul_apply, smul_eq_mul] at heq0
  change f0 * mu sigma 1 g * h * mu sigma 1 (wt0 0) * α₀ =
    f2 * h * g * (mu sigma 1 α₀ * Ap.det) * wt0 0 at heq0
  have hfac : h * (f0 * mu sigma 1 g * mu sigma 1 (wt0 0) * α₀ -
      f2 * g * wt0 0 * mu sigma 1 α₀ * Ap.det) = 0 := by linear_combination heq0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hh)

/-- **Refined `p = 2, k = 1` ActiveSetup + Exact Slow Eigenchain + Cross-Product Determinant Identity**:
Under the `p = 2` (`n = 3, k = 1, deg q = 2`) trap hypotheses of `higher`, produces:
- an explicit non-slow square `Y₀ = chain [a, b] 0 - chain [b, a] 0` with `M *ᵥ moment Y₀ ≠ 0`,
- `P`-fixed `g, h ≠ 0` with `ordEll g = 3 < ordEll h` and `Slow (g • infl 1 Y₀ - h • Y₀)`,
- `P`-fixed `f : Fin 3 → Lau 3` with `f 0 ≠ 0`, `f 2 ≠ 0`,
- a **nonzero** closed **slow** projected chain `S̃₀ := g • Π₁ - h • Π₀` satisfying the exact
  1-step eigen-equation `(f 2 * h) • projChain (infl 1 S̃₀) = (f 0 * mu 1 g) • S̃₀`,
- the exact cross-product determinant identity
  `f 0 * mu 1 g * mu 1 w̃₀ * α₀ = f 2 * g * w̃₀ * mu 1 α₀ * (projSubLau Dsp).det`
  with `α₀ ≠ 0`, `w̃₀ ≠ 0`, and **`(projSubLau Dsp).det ≠ 0`**. -/
theorem exact_slow_eigenchain_of_p_eq_two {sigma : Subst 3} {beta : ℝ}
    {ell : Fin 3 → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (det : sigma.mat.det = 0) (ψ : Fin 3 → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat ^ 3) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (a b : Fin 3) (g h : Lau 3) (fg : Dsp.projLau g = g) (fh : Dsp.projLau h = h)
      (hg : g ≠ 0) (hh : h ≠ 0) (f : Fin 3 → Lau 3) (S₀ : Fin 3 → Lau 3) (α₀ : Lau 3),
      a ≠ b ∧
      (∀ j, Dsp.projLau (f j) = f j) ∧
      f 0 ≠ 0 ∧ f 2 ≠ 0 ∧
      ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fg hg <
      ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fh hh ∧
      S₀ = g • Dsp.projChain (infl sigma 1 (chain [a, b] 0 - chain [b, a] 0)) -
           h • Dsp.projChain (chain [a, b] 0 - chain [b, a] 0) ∧
      ¬ Slow sigma ell (chain [a, b] 0 - chain [b, a] 0) ∧
      S₀ ≠ 0 ∧ (∀ d, Dsp.projLau (S₀ d) = S₀ d) ∧
      (∑ d : Fin 3, Dsp.projLau (mon (Pi.single d 1) - 1) * S₀ d = 0) ∧
      Slow sigma ell S₀ ∧
      (f 2 * h) • Dsp.projChain (infl sigma 1 S₀) = (f 0 * mu sigma 1 g) • S₀ ∧
      Dsp.projLau α₀ = α₀ ∧ α₀ ≠ 0 ∧
      α₀ = cross3 S₀ (Dsp.projChain (chain [a, b] 0 - chain [b, a] 0)) 0 ∧
      f 0 * mu sigma 1 g * mu sigma 1 (Dsp.projLau (mon (Pi.single 0 1) - 1)) * α₀ =
        f 2 * g * Dsp.projLau (mon (Pi.single 0 1) - 1) * mu sigma 1 α₀ * (projSubLau Dsp).det ∧
      (projSubLau Dsp).det ≠ 0 ∧
      f 0 * g * mu sigma 1 g + f 1 * h * mu sigma 1 g + f 2 * h * mu sigma 1 h = 0 ∧
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ
        moment ell (chain [a, b] 0 - chain [b, a] 0) ≠ 0 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, c, hQ, one, ψM, MG, hψ⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det ψ perron
  have c0 : c ≠ 0 := by rintro rfl; exact ne (by rw [hψ, zero_smul])
  have hG_ell : observedLength ell G₀ = 0 := by
    have h := ell_pow_hom lengths 1 G₀
    rw [pow_one, pow_one, MG, obs_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hb.ne'
  have hG_ψ : observedLength ψ G₀ ≠ 0 := by
    rw [obs_outer hψ, one, Int.cast_one, mul_one]; exact c0
  obtain ⟨a, b, hab, hbd, hlen, hnz, hnotSlow, hM_mom⟩ :=
    exists_active_square_nonker (p := 2) le_rfl lengths Dsp hpq hq0 hQ MG ψ hψ c0 hG_ell hG_ψ kill
  let Y₀ : Fin 3 → Lau 3 := chain [a, b] 0 - chain [b, a] 0
  have hbd1 : bd (infl sigma 1 Y₀) = 0 := by rw [bd_infl, hbd, map_zero]
  have hbd2 : bd (infl sigma 2 Y₀) = 0 := by rw [bd_infl, hbd, map_zero]
  -- Pick 1 slow closed chain `X₀` with nonzero moment (`finrank V ≥ 1`)
  let S : Set (Fin 3 → ℝ) := {y | ∃ X, bd X = 0 ∧ Slow sigma ell X ∧ moment ell X = y}
  let V := Submodule.span ℝ S
  let φ_ell : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun i => ell i)
  let φ_ψZ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun i => (ψZ i : ℝ))
  have hle : V.dualAnnihilator ≤ Submodule.span ℝ ({φ_ell, φ_ψZ} : Set ((Fin 3 → ℝ) →ₗ[ℝ] ℝ)) := by
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have rep (y : Fin 3 → ℝ) : φ y = ∑ i, φ (Pi.single i 1) * y i := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (y i) : Fin 3 → ℝ) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hkill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ i, φ (Pi.single i 1) * moment ell X i = 0 :=
      fun X h1 h2 => by rw [← rep]; exact hφ _ (Submodule.subset_span ⟨X, h1, h2, rfl⟩)
    obtain ⟨c₁, hc₁⟩ := only_length pisot lengths (fun i => φ (Pi.single i 1)) hkill
    let η : Fin 3 → ℝ := (fun i => φ (Pi.single i 1)) - c₁ • ell
    have hηP (x : Fin 3 → ℤ) : observedLength η (Dsp.P *ᵥ x) = 0 := by
      have hN : observedLength η (Dsp.N • (Dsp.P *ᵥ x)) = 0 := by
        rw [← Matrix.smul_mulVec, Dsp.perron, ← Matrix.mulVec_mulVec]
        exact hc₁ (Dsp.W *ᵥ x)
      rw [obs_zsmul] at hN
      exact (mul_eq_zero.mp hN).resolve_left (by exact_mod_cast Dsp.N0)
    have hηi (i : Fin 3) : η i = observedLength η G₀ * (ψZ i : ℝ) := by
      have hg := Dsp.ghost_apply hQ (Pi.single i 1)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hg
      have heq : (Pi.single i 1 : Fin 3 → ℤ) =
          Dsp.P *ᵥ (Pi.single i 1) + (ψZ ⬝ᵥ Pi.single i 1) • G₀ := by rw [← hg]; abel
      rw [dotProduct_single, mul_one] at heq
      have ho := congrArg (observedLength η) heq
      rw [obs_single, obsLen_add, hηP, zero_add, obs_zsmul] at ho
      linarith
    have hφeq : φ = c₁ • φ_ell + observedLength η G₀ • φ_ψZ := by
      apply LinearMap.ext; intro y
      rw [rep, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hηi i
      simp only [η, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hval : φ (Pi.single i 1) = c₁ * ell i + observedLength η G₀ * (ψZ i : ℝ) := by linarith
      rw [hval]; ring
    rw [hφeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hdim_ann : Module.finrank ℝ V.dualAnnihilator ≤ 2 := by
    have hcard := finrank_span_le_card (R := ℝ) ({φ_ell, φ_ψZ} : Set ((Fin 3 → ℝ) →ₗ[ℝ] ℝ))
    have h2 : ({φ_ell, φ_ψZ} : Set ((Fin 3 → ℝ) →ₗ[ℝ] ℝ)).toFinset.card ≤ 2 := by
      simpa using Finset.card_insert_le φ_ell {φ_ψZ}
    exact (Submodule.finrank_mono hle).trans (hcard.trans h2)
  have hdim : 1 ≤ Module.finrank ℝ V := by
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.finrank_fin_fun] at hann; omega
  have hVne : V ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨y₀, hy₀S, hy₀ne⟩ : ∃ y ∈ S, y ≠ 0 := by
    by_contra! hall
    apply hVne
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Submodule.span_induction (fun y hy => hall y hy) rfl
      (fun _ _ _ _ h1 h2 => by rw [h1, h2, add_zero])
      (fun c _ _ h1 => by rw [h1, smul_zero]) hx
  obtain ⟨X₀, hX₀_bd, hX₀_slow, hX₀_mom⟩ := hy₀S
  -- Build explicit 2×2 Cramer matrix `A` from `U = ![X₀, Y₀]`
  let U : Fin 2 → Fin 3 → Lau 3 := ![X₀, Y₀]
  have hU_closed : ∀ j : Fin 2, bd (U j) = 0 := fun j => by
    fin_cases j <;> [exact hX₀_bd; exact hbd]
  have hU_indep : LinearIndependent ℝ (fun j : Fin 2 => moment ell (U j)) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    rw [Fin.sum_univ_two] at ht
    have ht1 : t 1 = 0 := by
      have hsum : ∑ d, ψ d * (t 0 • moment ell X₀ + t 1 • moment ell Y₀) d = 0 := by
        rw [show t 0 • moment ell X₀ + t 1 • moment ell Y₀ = 0 from ht]; simp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib] at hsum
      have hk0 : ∑ d, ψ d * (t 0 * moment ell X₀ d) = 0 := by
        calc ∑ d, ψ d * (t 0 * moment ell X₀ d)
            = t 0 * ∑ d, ψ d * moment ell X₀ d := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
          _ = 0 := by rw [kill X₀ hX₀_bd hX₀_slow, mul_zero]
      have hk1 : ∑ d, ψ d * (t 1 * moment ell Y₀ d) = t 1 * ∑ d, ψ d * moment ell Y₀ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hk0, zero_add, hk1] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hnz
    rw [ht1, zero_smul, add_zero] at ht
    have ht0 : t 0 = 0 := (smul_eq_zero.mp ht).resolve_right (by change moment ell X₀ ≠ 0; rw [hX₀_mom]; exact hy₀ne)
    intro j; fin_cases j <;> [exact ht0; exact ht1]
  -- Explicit Cramer `g` and `h` (so we control `ordEll g = 3` and `ordEll h ≥ 4`)
  let A : Matrix (Fin 2) (Fin 2) (Lau 3) := Matrix.of fun i j => U j i.succ
  have hdetA_ev : (Matrix.of fun i j => ev (observedLength ell) (A i j)).det ≠ 0 := by
    intro z
    obtain ⟨t, t0, ht⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    apply t0
    have all : ∑ j : Fin 2, t j • moment ell (U j) = 0 := by
      have succ (i : Fin 2) : (∑ j : Fin 2, t j • moment ell (U j)) i.succ = 0 := by
        have h := congrFun ht i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
        rw [Finset.sum_apply, ← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [A, moment, mul_comm]
      have hlen0 : ∑ d, ell d * (∑ j : Fin 2, t j • moment ell (U j)) d = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        calc ∑ d, ell d * (t j * moment ell (U j) d) = t j * ∑ d, ell d * moment ell (U j) d := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          _ = 0 := by rw [moment_len ell (hU_closed j), mul_zero]
      rw [Fin.sum_univ_succ] at hlen0
      simp only [succ, mul_zero, Finset.sum_const_zero, add_zero] at hlen0
      have z0 := (mul_eq_zero.mp hlen0).resolve_left (lengths.1 0).ne'
      funext d; exact Fin.cases z0 (fun i => succ i) d
    funext j; exact Fintype.linearIndependent_iff.mp hU_indep t all j
  let w : Lau 3 := mon (Pi.single 0 1) - 1
  have ew : ev (observedLength ell) w = ell 0 := by
    simp only [w]
    rw [ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero]
  have ew_ne : ev (observedLength ell) w ≠ 0 := by rw [ew]; exact (lengths.1 0).ne'
  have hw0_aug : ev (fun _ => 1) w = 0 := by
    simp only [w]; rw [ev_sub, ev_mon, ← mon_zero, ev_mon, sub_self]
  let bvec : Fin 2 → Lau 3 := fun i => (infl sigma 1 Y₀) i.succ
  let c0 : Fin 2 → Lau 3 := A.cramer bvec
  let g : Lau 3 := Dsp.projLau (w * A.det)
  let h : Lau 3 := Dsp.projLau (w * c0 1)
  have fg : Dsp.projLau g = g := projLau_idem Dsp _
  have fh : Dsp.projLau h = h := projLau_idem Dsp _
  -- Prove `ordEll g = 3` (which also gives `g ≠ 0`!)
  have hA_aug : ∀ i j, ev (fun _ => 1) (A i j) = 0 := fun i j => aug_zero (hU_closed j) i.succ
  have htdet := taylorCoeff_det_of_aug_zero ell A hA_aug
  have hg_lo : ∀ m < 3, taylorCoeff ell m g = 0 := by
    intro m hm
    rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [taylorCoeff_zero_idx, hw0_aug, zero_mul]
    · rw [htdet.1 (m - k) (by omega), mul_zero]
  have hg_3 : taylorCoeff ell 3 g = ell 0 * (Matrix.of fun i j => ev (observedLength ell) (A i j)).det := by
    rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_mul, Finset.sum_eq_single 1]
    · rw [taylorCoeff_one_idx, ew, show 3 - 1 = 2 by rfl, htdet.2]
    · intro k hk hne
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [taylorCoeff_zero_idx, hw0_aug, zero_mul]
      · rw [htdet.1 (3 - k) (by omega), mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hg_3_ne : taylorCoeff ell 3 g ≠ 0 := by
    rw [hg_3]; exact mul_ne_zero (lengths.1 0).ne' hdetA_ev
  have hg : g ≠ 0 := fun h0 => hg_3_ne (by rw [h0, taylorCoeff_zero_fun])
  have hord_g : ordEll hb nil lengths Dsp fg hg = 3 :=
    ordEll_eq_of_spec hb nil lengths Dsp fg hg hg_lo hg_3_ne
  -- Prove `Slow (g • infl 1 Y₀ - h • Y₀)`
  have hslow : Slow sigma ell (g • infl sigma 1 Y₀ - h • Y₀) := by
    have cram : A *ᵥ c0 = A.det • bvec := A.mulVec_cramer bvec
    have rows (i : Fin 2) : A.det * (infl sigma 1 Y₀) i.succ = ∑ j, c0 j * U j i.succ := by
      have := congrFun cram i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply, bvec] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have first : w * (A.det * (infl sigma 1 Y₀) 0) = w * ∑ j, c0 j * U j 0 := by
      have h₁ : bd (A.det • infl sigma 1 Y₀ - ∑ j, c0 j • U j) = 0 := by
        rw [bd_sub, bd_smul, hbd1, mul_zero, bd_sum, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j _ => by rw [bd_smul, hU_closed, mul_zero]
      unfold bd at h₁
      rw [Fin.sum_univ_succ] at h₁
      have z : ∑ i : Fin 2, (mon (Pi.single i.succ 1) - 1) *
          (A.det • infl sigma 1 Y₀ - ∑ j, c0 j • U j) i.succ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have : (A.det • infl sigma 1 Y₀ - ∑ j, c0 j • U j) i.succ = 0 := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          rw [rows i, sub_self]
        rw [this, mul_zero]
      rw [z, add_zero] at h₁
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sub] at h₁
      exact sub_eq_zero.mp h₁
    have whole : (w * A.det) • infl sigma 1 Y₀ - (w * c0 1) • Y₀ = (w * c0 0) • X₀ := by
      funext d
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have htot : w * (A.det * infl sigma 1 Y₀ d) = w * ∑ j, c0 j * U j d :=
        Fin.cases first (fun i => by rw [rows i]) d
      rw [Fin.sum_univ_two] at htot
      simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one] at htot
      linear_combination htot
    have hs_raw : Slow sigma ell ((w * A.det) • infl sigma 1 Y₀ - (w * c0 1) • Y₀) := by
      rw [whole]; exact hX₀_slow.smul lengths hb.le _
    rw [← Dsp.slow_projChain_iff lengths hb, Dsp.projChain_sub, Dsp.projChain_smul, Dsp.projChain_smul,
      fg, fh]
    have heq : Dsp.projChain ((w * A.det) • infl sigma 1 Y₀ - (w * c0 1) • Y₀) =
        g • Dsp.projChain (infl sigma 1 Y₀) - h • Dsp.projChain Y₀ := by
      rw [Dsp.projChain_sub, Dsp.projChain_smul, Dsp.projChain_smul]
    change Slow sigma ell (g • Dsp.projChain (infl sigma 1 Y₀) - h • Dsp.projChain Y₀)
    rw [← heq]
    exact (Dsp.slow_projChain_iff lengths hb _).mpr hs_raw
  have hh : h ≠ 0 := Dsp.mahler_h_ne_zero hb nil lengths fg hg hnotSlow hslow
  -- Prove `ordEll h ≥ 4` (using `ψ · moment X₀ = 0` and `ψ · moment (infl 1 Y₀) = 0`)
  have hord_h_ge : 4 ≤ ordEll hb nil lengths Dsp fh hh := by
    let A' : Matrix (Fin 2) (Fin 2) (Lau 3) := A.updateCol 1 bvec
    have hc01 : c0 1 = A'.det := by simp [c0, A', Matrix.cramer_apply]
    have hA'_aug : ∀ i j, ev (fun _ => 1) (A' i j) = 0 := by
      intro i j; fin_cases j
      · simp only [A']
        exact hA_aug i 0
      · simp only [A', bvec]
        exact aug_zero hbd1 i.succ
    have htA' := taylorCoeff_det_of_aug_zero ell A' hA'_aug
    have hdetA'_zero : (Matrix.of fun i j => ev (observedLength ell) (A' i j)).det = 0 := by
      -- Both columns `moment X₀` and `moment (infl 1 Y₀)` are orthogonal to both `ell` and `ψ`,
      -- which are linearly independent (since `ell · G₀ = 0` and `ψ · G₀ ≠ 0`)!
      have hψ1 : ∑ d, ψ d * moment ell (infl sigma 1 Y₀) d = 0 := by
        rw [moment_infl lengths 1 hbd ψ]
        have h0 : ∀ a, observedLength ψ ((sigma.mat ^ 1) *ᵥ Pi.single a 1) = 0 := by
          intro a
          rw [pow_one, obs_outer hψ]
          have hdot : ψZ ⬝ᵥ (sigma.mat *ᵥ Pi.single a 1) = 0 := by
            rw [Matrix.dotProduct_mulVec, ψM, zero_dotProduct]
          rw [hdot, Int.cast_zero, mul_zero]
        simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
      have hkill_col : ∀ j : Fin 2,
          (∑ d, ell d * (if j = 0 then moment ell X₀ d else moment ell (infl sigma 1 Y₀) d) = 0) ∧
          (∑ d, ψ d * (if j = 0 then moment ell X₀ d else moment ell (infl sigma 1 Y₀) d) = 0) := by
        intro j; fin_cases j
        · exact ⟨moment_len ell hX₀_bd, kill X₀ hX₀_bd hX₀_slow⟩
        · exact ⟨moment_len ell hbd1, hψ1⟩
      -- If `det ≠ 0`, then `moment X₀` and `moment (infl 1 Y₀)` are linearly independent in `ℝ³`,
      -- contradicting `finrank (span {ell, ψ}) = 2`!
      by_contra hne_det
      let v0 : Fin 3 → ℝ := moment ell X₀
      let v1 : Fin 3 → ℝ := moment ell (infl sigma 1 Y₀)
      have hdet_eq : (Matrix.of fun i j => ev (observedLength ell) (A' i j)) =
          Matrix.of fun (i j : Fin 2) => if j = 0 then v0 i.succ else v1 i.succ := by
        ext i j; fin_cases j
        · simp [A', A, U, v0, moment]
        · simp [A', bvec, v1, moment]
      rw [hdet_eq] at hne_det
      -- `v0` and `v1` are linearly independent because their `(1, 2)` minor is nonzero
      have hlin : LinearIndependent ℝ (![v0, v1] : Fin 2 → Fin 3 → ℝ) := by
        rw [Fintype.linearIndependent_iff]
        intro t ht
        have hmv : (Matrix.of fun (i j : Fin 2) => if j = 0 then v0 i.succ else v1 i.succ) *ᵥ t = 0 := by
          ext i
          have hi := congrFun ht i.succ
          simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hi
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Pi.zero_apply]
          linarith
        have ht0 : t = 0 := by
          by_contra htne
          exact hne_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨t, htne, hmv⟩)
        intro j; exact congrFun ht0 j
      -- Also `ell` and `ψ` are linearly independent in `ℝ³`
      have hlin_dual : LinearIndependent ℝ (![ell, ψ] : Fin 2 → Fin 3 → ℝ) := by
        rw [Fintype.linearIndependent_iff]
        intro t ht
        rw [Fin.sum_univ_two] at ht
        have ht1 : t 1 = 0 := by
          have hobs : observedLength (t 0 • ell + t 1 • ψ) G₀ = 0 := by
            rw [show t 0 • ell + t 1 • ψ = 0 from ht]; simp [observedLength]
          unfold observedLength at hobs hG_ell hG_ψ
          have hexp : ∑ d, (t 0 • ell + t 1 • ψ) d * (G₀ d : ℝ) =
              t 0 * ∑ d, ell d * (G₀ d : ℝ) + t 1 * ∑ d, ψ d * (G₀ d : ℝ) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
              Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun d _ => by ring
          rw [hexp, hG_ell, mul_zero, zero_add] at hobs
          exact (mul_eq_zero.mp hobs).resolve_right hG_ψ
        rw [ht1, zero_smul, add_zero] at ht
        have ht0 : t 0 = 0 := (smul_eq_zero.mp ht).resolve_right fun h =>
          (lengths.1 0).ne' (congrFun h 0)
        intro j; fin_cases j <;> [exact ht0; exact ht1]
      -- Now `span {v0, v1}` has dim 2 and its dual annihilator contains `span {φ_ell, φ_ψ}` of dim 2,
      -- impossible since `2 + 2 = 4 > 3 = finrank ℝ (Fin 3 → ℝ)`!
      let W := Submodule.span ℝ (Set.range (![v0, v1] : Fin 2 → Fin 3 → ℝ))
      have hdimW : Module.finrank ℝ W = 2 := by
        rw [finrank_span_eq_card hlin, Fintype.card_fin]
      let φ₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ ell
      let φ₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ ψ
      have hlin_φ : LinearIndependent ℝ (![φ₁, φ₂] : Fin 2 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
        rw [Fintype.linearIndependent_iff]
        intro t ht
        refine Fintype.linearIndependent_iff.mp hlin_dual t ?_
        funext d
        have hd := LinearMap.congr_fun ht (Pi.single d 1)
        simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, φ₁, φ₂, Fintype.linearCombination_apply,
          smul_eq_mul] at hd
        have heval (u : Fin 3 → ℝ) : ∑ i : Fin 3, (Pi.single d (1 : ℝ) : Fin 3 → ℝ) i * u i = u d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro x _ hxd; simp [Pi.single_eq_of_ne hxd]
          · intro hd; exact absurd (Finset.mem_univ d) hd
        rw [heval ell, heval ψ] at hd
        simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
        exact hd
      have hsub : Submodule.span ℝ (Set.range (![φ₁, φ₂] : Fin 2 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) ≤
          W.dualAnnihilator := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change (![φ₁, φ₂] : Fin 2 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) i ∈ W.dualAnnihilator
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        refine Submodule.span_induction (fun y hy => ?_) (map_zero _)
          (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          (fun r _ _ h1 => by rw [map_smul, h1, smul_zero]) hx
        rcases hy with ⟨j, rfl⟩
        have hk00 : φ₁ v0 = 0 := by
          have h1 := (hkill_col 0).1
          simp only [↓reduceIte] at h1
          simpa [φ₁, Fintype.linearCombination_apply, smul_eq_mul, mul_comm, v0] using h1
        have hk10 : φ₂ v0 = 0 := by
          have h2 := (hkill_col 0).2
          simp only [↓reduceIte] at h2
          simpa [φ₂, Fintype.linearCombination_apply, smul_eq_mul, mul_comm, v0] using h2
        have hk01 : φ₁ v1 = 0 := by
          have h3 := (hkill_col 1).1
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h3
          simpa [φ₁, Fintype.linearCombination_apply, smul_eq_mul, mul_comm, v1] using h3
        have hk11 : φ₂ v1 = 0 := by
          have h4 := (hkill_col 1).2
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h4
          simpa [φ₂, Fintype.linearCombination_apply, smul_eq_mul, mul_comm, v1] using h4
        fin_cases i <;> fin_cases j
        · exact hk00
        · exact hk01
        · exact hk10
        · exact hk11
      have hdimAnn : 2 ≤ Module.finrank ℝ W.dualAnnihilator := by
        have := Submodule.finrank_mono hsub
        rwa [finrank_span_eq_card hlin_φ, Fintype.card_fin] at this
      have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      rw [Module.finrank_fin_fun] at hann
      omega
    have hh_lo : ∀ m < 4, taylorCoeff ell m h = 0 := by
      intro m hm
      rw [taylorCoeff_projLau lengths hb Dsp, hc01, taylorCoeff_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [taylorCoeff_zero_idx, hw0_aug, zero_mul]
      · by_cases hmk : m - k < 2
        · rw [htA'.1 (m - k) hmk, mul_zero]
        · have hmk2 : m - k = 2 := by omega
          rw [hmk2, htA'.2, hdetA'_zero, mul_zero]
    by_contra hlt
    exact taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fh hh (hh_lo _ (by omega))
  have hord_lt : ordEll hb nil lengths Dsp fg hg < ordEll hb nil lengths Dsp fh hh := by omega
  -- Produce the nontrivial `P`-fixed degree-2 Mahler relation for `Y₀`
  obtain ⟨f, hff, hfnz, hrel, hmahler⟩ :=
    exists_proj_mahler_relation_of_closed hb nil lengths Dsp hbd hnotSlow fg fh hg hslow
  -- Helper: `taylorCoeff ell 0` and `1` of a closed projected chain `Dsp.projChain Z`
  have htc_closed_0 (Z : Fin 3 → Lau 3) (hZ : bd Z = 0) (d : Fin 3) :
      taylorCoeff ell 0 (Dsp.projChain Z d) = 0 := by
    rw [SplitData.projChain, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_idx]
    exact aug_zero hZ d
  have htc_closed_1 (Z : Fin 3 → Lau 3) (d : Fin 3) :
      taylorCoeff ell 1 (Dsp.projChain Z d) = moment ell Z d := by
    rw [SplitData.projChain, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx]; rfl
  have hmom_infl_vec (k : ℕ) (Z : Fin 3 → Lau 3) (hZ : bd Z = 0) :
      moment ell (infl sigma k Z) =
        beta ^ k • (((sigma.mat ^ k).map (Int.castRingHom ℝ)) *ᵥ moment ell Z) := by
    funext d
    have h := moment_infl lengths k hZ (Pi.single d 1)
    have hlhs : ∑ e, (Pi.single d (1 : ℝ) : Fin 3 → ℝ) e * moment ell (infl sigma k Z) e =
        moment ell (infl sigma k Z) d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hxd; simp [Pi.single_eq_of_ne hxd]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    rw [hlhs] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun e _ => ?_)
    refine congrArg (· * _) ?_
    unfold observedLength
    rw [Finset.sum_eq_single d]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro x _ hxd; simp [Pi.single_eq_of_ne hxd]
    · intro hd; exact absurd (Finset.mem_univ d) hd
  -- Kill Case 1 (`f 2 = 0`) and Subcase 3a (`S₀ = 0`): no nonzero `A • Π₁ = B • Π₀`!
  have hno_exact_10 : ∀ (A B : Lau 3), Dsp.projLau A = A → Dsp.projLau B = B → A ≠ 0 → B ≠ 0 →
      A • Dsp.projChain (infl sigma 1 Y₀) = B • Dsp.projChain Y₀ → False := by
    intro A B fA fB hA hB heq
    set rA := ordEll hb nil lengths Dsp fA hA
    set rB := ordEll hb nil lengths Dsp fB hB
    have hcoeff (m : ℕ) (d : Fin 3) :
        taylorCoeff ell m (A * Dsp.projChain (infl sigma 1 Y₀) d) =
        taylorCoeff ell m (B * Dsp.projChain Y₀ d) := by
      have := congrFun heq d
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]
    have htop (X : Lau 3) (fX : Dsp.projLau X = X) (hX : X ≠ 0) (Z : Fin 3 → Lau 3) (hZ : bd Z = 0)
        (d : Fin 3) :
        taylorCoeff ell (ordEll hb nil lengths Dsp fX hX + 1) (X * Dsp.projChain Z d) =
          taylorCoeff ell (ordEll hb nil lengths Dsp fX hX) X * moment ell Z d := by
      rw [taylorCoeff_mul, Finset.sum_eq_single (ordEll hb nil lengths Dsp fX hX)]
      · rw [Nat.add_sub_cancel_left, htc_closed_1]
      · intro k hk hne
        have hkm : k ≤ ordEll hb nil lengths Dsp fX hX + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hlt : k < ordEll hb nil lengths Dsp fX hX
        · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fX hX hlt, zero_mul]
        · have hk1 : k = ordEll hb nil lengths Dsp fX hX + 1 := by omega
          rw [hk1, Nat.sub_self, htc_closed_0 Z hZ, mul_zero]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    have hlo_mul (X : Lau 3) (fX : Dsp.projLau X = X) (hX : X ≠ 0) (Z : Fin 3 → Lau 3) (hZ : bd Z = 0)
        (m : ℕ) (hm : m ≤ ordEll hb nil lengths Dsp fX hX) (d : Fin 3) :
        taylorCoeff ell m (X * Dsp.projChain Z d) = 0 := by
      rw [taylorCoeff_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hlt : k < ordEll hb nil lengths Dsp fX hX
      · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fX hX hlt, zero_mul]
      · have hmk : m - k = 0 := by omega
        rw [hmk, htc_closed_0 Z hZ, mul_zero]
    rcases lt_trichotomy rA rB with hlt | heqr | hgt
    · -- `rA + 1 ≤ rB`: `taylorCoeff (rA + 1)` kills `B • Π₀`, forcing `moment (infl 1 Y₀) = 0`
      apply hM_mom
      funext d
      have h1 := hcoeff (rA + 1) d
      rw [htop A fA hA _ hbd1 d, hlo_mul B fB hB _ hbd (rA + 1) (by omega) d] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fA hA)
      have h3 := congrFun (hmom_infl_vec 1 Y₀ hbd) d
      rw [pow_one, pow_one, Pi.smul_apply, smul_eq_mul] at h3
      rw [h3] at h2
      exact (mul_eq_zero.mp h2).resolve_left hb.ne'
    · -- `rA = rB`: `cA * moment (infl 1 Y₀) = cB * moment Y₀`, dot with `ψ` gives `0 ≠ 0`!
      have hvec : taylorCoeff ell rA A • moment ell (infl sigma 1 Y₀) =
          taylorCoeff ell rB B • moment ell Y₀ := by
        funext d
        have h1 := hcoeff (rA + 1) d
        rw [htop A fA hA _ hbd1 d, heqr, htop B fB hB _ hbd d] at h1
        exact h1
      have hψ1 : ∑ d, ψ d * moment ell (infl sigma 1 Y₀) d = 0 := by
        rw [moment_infl lengths 1 hbd ψ]
        have h0 : ∀ e, observedLength ψ ((sigma.mat ^ 1) *ᵥ Pi.single e 1) = 0 := by
          intro e; rw [pow_one, obs_outer hψ]
          have hdot : ψZ ⬝ᵥ (sigma.mat *ᵥ Pi.single e 1) = 0 := by
            rw [Matrix.dotProduct_mulVec, ψM, zero_dotProduct]
          rw [hdot, Int.cast_zero, mul_zero]
        simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
      have hdot : ∑ d, ψ d * (taylorCoeff ell rA A • moment ell (infl sigma 1 Y₀)) d =
          ∑ d, ψ d * (taylorCoeff ell rB B • moment ell Y₀) d := by rw [hvec]
      have hl : ∑ d, ψ d * (taylorCoeff ell rA A • moment ell (infl sigma 1 Y₀)) d = 0 := by
        calc _ = taylorCoeff ell rA A * ∑ d, ψ d * moment ell (infl sigma 1 Y₀) d := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by simp; ring
          _ = 0 := by rw [hψ1, mul_zero]
      have hr : ∑ d, ψ d * (taylorCoeff ell rB B • moment ell Y₀) d =
          taylorCoeff ell rB B * ∑ d, ψ d * moment ell Y₀ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by simp; ring
      rw [hl, hr] at hdot
      exact mul_ne_zero (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fB hB) hnz hdot.symm
    · -- `rB + 1 ≤ rA`: forces `moment Y₀ = 0`, contradicting `hnz`
      apply hnz
      refine Finset.sum_eq_zero fun d _ => ?_
      have h1 := hcoeff (rB + 1) d
      rw [hlo_mul A fA hA _ hbd1 (rB + 1) (by omega) d, htop B fB hB _ hbd d] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fB hB)
      rw [h2, mul_zero]
  -- Expand `hrel` and `hmahler` for `Fin 3`
  rw [Fin.sum_univ_three] at hrel hmahler
  have hrel' : f 0 • Dsp.projChain Y₀ + f 1 • Dsp.projChain (infl sigma 1 Y₀) +
      f 2 • Dsp.projChain (infl sigma 2 Y₀) = 0 := by
    simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, infl_zero_level] using hrel
  have hmahler' : f 0 * (g * mu sigma 1 g) + f 1 * (mu sigma 1 g) * h + f 2 * (h * mu sigma 1 h) = 0 := by
    have h0m : muTail sigma g 0 2 * muProd sigma h 0 = g * mu sigma 1 g := by
      simp [muTail, muProd, Finset.prod_range_succ, mu_zero_level]
    have h1m : muTail sigma g 1 2 * muProd sigma h 1 = mu sigma 1 g * h := by
      simp [muTail, muProd, mu_zero_level]
    have h2m : muTail sigma g 2 2 * muProd sigma h 2 = h * mu sigma 1 h := by
      simp [muTail, muProd, Finset.prod_range_succ, mu_zero_level]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hmahler
    rw [mul_assoc (f 0), h0m, mul_assoc (f 1), h1m, mul_assoc (f 2), h2m] at hmahler
    linear_combination hmahler
  -- Kill `f 2 = 0` (Case 1)
  have hf2 : f 2 ≠ 0 := by
    intro hf20
    rw [hf20, zero_smul, add_zero] at hrel'
    rw [hf20, zero_mul, add_zero] at hmahler'
    have hf1 : f 1 ≠ 0 := by
      intro hf10
      rw [hf10, zero_mul, zero_mul, add_zero] at hmahler'
      have hg1 : mu sigma 1 g ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fg hg
      have hf0 : f 0 = 0 := (mul_eq_zero.mp hmahler').resolve_right (mul_ne_zero hg hg1)
      obtain ⟨j, hj⟩ := hfnz
      exact hj (fin3_forall (fun i => f i = 0) hf0 hf10 hf20 j)
    have hf0 : f 0 ≠ 0 := by
      intro hf00
      rw [hf00, zero_mul, zero_add] at hmahler'
      have hg1 : mu sigma 1 g ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fg hg
      exact hf1 ((mul_eq_zero.mp ((mul_eq_zero.mp hmahler').resolve_right hh)).resolve_right hg1)
    have hneg : (-f 0) ≠ 0 := neg_ne_zero.mpr hf0
    have hfneg : Dsp.projLau (-f 0) = -f 0 := by rw [map_neg, hff 0]
    exact hno_exact_10 (f 1) (-f 0) (hff 1) hfneg hf1 hneg (by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel')
  -- Kill `f 0 = 0` (Case 2) using `ordEll g < ordEll h` and `M² *ᵥ moment Y₀ ≠ 0`
  have hf0 : f 0 ≠ 0 := by
    intro hf00
    rw [hf00, zero_smul, zero_add] at hrel'
    rw [hf00, zero_mul, zero_add] at hmahler'
    -- `h * (f 1 * mu 1 g + f 2 * mu 1 h) = 0`, so `f 1 * mu 1 g = - f 2 * mu 1 h`
    have hlin : f 1 * mu sigma 1 g + f 2 * mu sigma 1 h = 0 := by
      have : h * (f 1 * mu sigma 1 g + f 2 * mu sigma 1 h) = 0 := by linear_combination hmahler'
      exact (mul_eq_zero.mp this).resolve_left hh
    -- Multiply `hrel'` by `mu 1 g` and substitute `f 1 * mu 1 g = -f 2 * mu 1 h`, cancel `f 2 ≠ 0`
    have hmul_rel : f 2 • (mu sigma 1 g • Dsp.projChain (infl sigma 2 Y₀) -
        mu sigma 1 h • Dsp.projChain (infl sigma 1 Y₀)) = 0 := by
      funext d
      have hd := congrFun hrel' d
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hd ⊢
      linear_combination mu sigma 1 g * hd - Dsp.projChain (infl sigma 1 Y₀) d * hlin
    have h21 : mu sigma 1 g • Dsp.projChain (infl sigma 2 Y₀) =
        mu sigma 1 h • Dsp.projChain (infl sigma 1 Y₀) := by
      funext d
      have hd := congrFun hmul_rel d
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hf2)
    -- Compare `taylorCoeff (ordEll (mu 1 g) + 1) = taylorCoeff 4`:
    -- LHS = `taylorCoeff 3 (mu 1 g) * moment (infl 2 Y₀)`, RHS = `0` (since `ordEll (mu 1 h) ≥ 4`)!
    have hord_mg : ordEll hb nil lengths Dsp (Dsp.projLau_fix_mu fg 1)
        (Dsp.mu_one_ne_zero hb nil lengths fg hg) = 3 := by
      rw [ordEll_mu_one hb nil lengths Dsp fg hg, hord_g]
    have hord_mh : 4 ≤ ordEll hb nil lengths Dsp (Dsp.projLau_fix_mu fh 1)
        (Dsp.mu_one_ne_zero hb nil lengths fh hh) := by
      rw [ordEll_mu_one hb nil lengths Dsp fh hh]; exact hord_h_ge
    have hM2_zero : moment ell (infl sigma 2 Y₀) = 0 := by
      funext d
      have h1 := congrArg (taylorCoeff ell 4) (congrFun h21 d)
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [taylorCoeff_mul, taylorCoeff_mul] at h1
      have hlhs : ∑ k ∈ Finset.range 5, taylorCoeff ell k (mu sigma 1 g) *
            taylorCoeff ell (4 - k) (Dsp.projChain (infl sigma 2 Y₀) d) =
          taylorCoeff ell 3 (mu sigma 1 g) * moment ell (infl sigma 2 Y₀) d := by
        rw [Finset.sum_eq_single 3]
        · rw [show 4 - 3 = 1 by rfl, htc_closed_1]
        · intro k hk hne
          have hk4' : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hlt : k < 3
          · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp (Dsp.projLau_fix_mu fg 1)
              (Dsp.mu_one_ne_zero hb nil lengths fg hg) (by omega), zero_mul]
          · have hk4 : k = 4 := by omega
            rw [hk4, Nat.sub_self, htc_closed_0 _ hbd2, mul_zero]
        · intro h3; exact absurd (Finset.mem_range.mpr (by omega)) h3
      have hrhs : ∑ k ∈ Finset.range 5, taylorCoeff ell k (mu sigma 1 h) *
            taylorCoeff ell (4 - k) (Dsp.projChain (infl sigma 1 Y₀) d) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk4' : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hlt : k < 4
        · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp (Dsp.projLau_fix_mu fh 1)
            (Dsp.mu_one_ne_zero hb nil lengths fh hh) (by omega), zero_mul]
        · have hk4 : k = 4 := by omega
          rw [hk4, Nat.sub_self, htc_closed_0 _ hbd1, mul_zero]
      rw [hlhs, hrhs] at h1
      have hne3 : taylorCoeff ell 3 (mu sigma 1 g) ≠ 0 := by
        rw [taylorCoeff_mu_one lengths]; exact mul_ne_zero (pow_ne_zero 3 hb.ne') hg_3_ne
      exact (mul_eq_zero.mp h1).resolve_left hne3
    rw [hmom_infl_vec 2 Y₀ hbd] at hM2_zero
    have hM2 : ((sigma.mat ^ 2).map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀ = 0 :=
      (smul_eq_zero.mp hM2_zero).resolve_left (pow_ne_zero 2 hb.ne')
    have hM2' : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ
        ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_two]; exact hM2
    exact hM_mom ((ker_mat_real_of_k_eq_one Dsp hpq hq0 hQ MG).2 _ hM2')
  -- Define the slow projected chain `S₀ = g • P₁ - h • P₀`
  let P₀ : Fin 3 → Lau 3 := Dsp.projChain Y₀
  let P₁ : Fin 3 → Lau 3 := Dsp.projChain (infl sigma 1 Y₀)
  let P₂ : Fin 3 → Lau 3 := Dsp.projChain (infl sigma 2 Y₀)
  let S₀ : Fin 3 → Lau 3 := g • P₁ - h • P₀
  have hS₀_ne : S₀ ≠ 0 := fun h0 => hno_exact_10 g h fg fh hg hh (sub_eq_zero.mp h0)
  have hS₀_fix : ∀ d, Dsp.projLau (S₀ d) = S₀ d := fun d => by
    simp only [S₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, fg, fh,
      P₁, P₀, SplitData.projChain, projLau_idem]
  have hS₀_slow : Slow sigma ell S₀ := by
    have heq : S₀ = Dsp.projChain (g • infl sigma 1 Y₀ - h • Y₀) := by
      rw [Dsp.projChain_sub, Dsp.projChain_smul, Dsp.projChain_smul, fg, fh]
    rw [heq]
    exact (Dsp.slow_projChain_iff lengths hb _).mpr hslow
  let wt0 : Fin 3 → Lau 3 := fun d => Dsp.projLau (mon (Pi.single d 1) - 1)
  have hwt0_orth : ∀ Z : Fin 3 → Lau 3, bd Z = 0 → wt0 ⬝ᵥ Dsp.projChain Z = 0 := by
    intro Z hZ
    have hp := congrArg Dsp.projLau hZ
    unfold bd at hp
    rw [map_sum, map_zero] at hp
    simp only [map_mul] at hp
    exact hp
  have hP₀_orth : wt0 ⬝ᵥ P₀ = 0 := hwt0_orth Y₀ hbd
  have hP₁_orth : wt0 ⬝ᵥ P₁ = 0 := hwt0_orth (infl sigma 1 Y₀) hbd1
  have hS₀_orth : wt0 ⬝ᵥ S₀ = 0 := by
    simp only [dotProduct, S₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    have h1 : ∑ d : Fin 3, wt0 d * (g * P₁ d) = g * (wt0 ⬝ᵥ P₁) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have h2 : ∑ d : Fin 3, wt0 d * (h * P₀ d) = h * (wt0 ⬝ᵥ P₀) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, h2, hP₁_orth, hP₀_orth, mul_zero, mul_zero, sub_self]
  have hwt0_0_ne : wt0 0 ≠ 0 := by
    intro h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero] at hev
    change ev (observedLength ell) (Dsp.projLau w) = 0 at hev
    rw [← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx, ew] at hev
    exact (lengths.1 0).ne' hev
  -- Compute `Dsp.projChain (infl sigma 1 S₀) = mu 1 g • P₂ - mu 1 h • P₁`
  have hinfl_S₀ : Dsp.projChain (infl sigma 1 S₀) = mu sigma 1 g • P₂ - mu sigma 1 h • P₁ := by
    have h1 : infl sigma 1 S₀ = mu sigma 1 g • infl sigma 2 Y₀ - mu sigma 1 h • infl sigma 1 Y₀ := by
      simp only [S₀, infl_sub, infl_smul, P₁, P₀, Dsp.infl_projChain_one hQ MG, infl_comp]
    rw [h1, Dsp.projChain_sub, Dsp.projChain_smul, Dsp.projChain_smul,
      Dsp.projLau_fix_mu fg 1, Dsp.projLau_fix_mu fh 1]
  -- Exact slow eigenchain equation: `(f 2 * h) • projChain (infl 1 S₀) = (f 0 * mu 1 g) • S₀`
  have heigen : (f 2 * h) • Dsp.projChain (infl sigma 1 S₀) = (f 0 * mu sigma 1 g) • S₀ := by
    funext d
    have hr := congrFun hrel' d
    have hinf := congrFun hinfl_S₀ d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hr hinf ⊢
    have hcomb : g * ((f 2 * h) * Dsp.projChain (infl sigma 1 S₀) d - (f 0 * mu sigma 1 g) * S₀ d) = 0 := by
      rw [hinf]
      simp only [S₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (h * g * mu sigma 1 g) * hr - (h * P₀ d) * hmahler' - (g * P₁ d - h * P₀ d) * hmahler'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hg)
  -- Cross-product determinant identity
  let α₀ : Lau 3 := cross3 S₀ P₀ 0
  have hα₀_fix : Dsp.projLau α₀ = α₀ := by
    simp only [α₀, cross3, map_sub, map_mul, hS₀_fix, P₀, SplitData.projChain, projLau_idem]
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    have hcr0 : cross3 S₀ P₀ = 0 := (cross3_zero_iff_collinear_0 wt0 S₀ P₀ hS₀_orth hP₀_orth hwt0_0_ne).mp h0
    have hcr1 : g • cross3 P₁ P₀ = 0 := by
      have : cross3 S₀ P₀ = g • cross3 P₁ P₀ := by
        funext i; fin_cases i <;> simp [S₀, cross3] <;> ring
      rw [← this, hcr0]
    have hcr_pi : cross3 P₁ P₀ = 0 := by
      funext i
      exact (mul_eq_zero.mp (congrFun hcr1 i)).resolve_left hg
    have hP₀a_ne : P₀ a ≠ 0 := by
      intro hza
      have h1 := congrArg (ev (observedLength ell)) hza
      rw [ev_zero, ← taylorCoeff_one_idx, show P₀ a = Dsp.projChain Y₀ a from rfl,
        htc_closed_1 Y₀ a] at h1
      have hma : moment ell Y₀ a = -ell b := by
        have hm1 := moment_chain_pair ell a b a
        have hm2 := moment_chain_pair ell b a a
        unfold Y₀ moment at hm1 hm2 ⊢
        rw [Pi.sub_apply, ev_sub, hm1, hm2]
        simp [hab]
      rw [hma, neg_eq_zero] at h1
      exact (lengths.1 b).ne' h1
    have hprop : P₀ a • P₁ = P₁ a • P₀ := by
      funext d
      have h1 : P₁ d * P₀ a - P₁ a * P₀ d = 0 := by
        have hc0 := congrFun hcr_pi 0
        have hc1 := congrFun hcr_pi 1
        have hc2 := congrFun hcr_pi 2
        simp only [cross3, Pi.zero_apply] at hc0 hc1 hc2
        refine fin3_forall (fun a => ∀ d, P₁ d * P₀ a - P₁ a * P₀ d = 0) ?_ ?_ ?_ a d
        · refine fin3_forall _ (by ring) (by linear_combination -hc2) (by linear_combination hc1)
        · refine fin3_forall _ (by linear_combination hc2) (by ring) (by linear_combination -hc0)
        · refine fin3_forall _ (by linear_combination -hc1) (by linear_combination hc0) (by ring)
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination h1
    have hP₁a_ne : P₁ a ≠ 0 := by
      intro hza
      rw [hza, zero_smul] at hprop
      have hP₁0 : P₁ = 0 := by
        funext d
        exact (mul_eq_zero.mp (congrFun hprop d)).resolve_left hP₀a_ne
      apply hM_mom
      funext d
      have h1 := congrArg (taylorCoeff ell 1) (congrFun hP₁0 d)
      simp only [Pi.zero_apply, taylorCoeff_zero_fun] at h1
      rw [show P₁ d = Dsp.projChain (infl sigma 1 Y₀) d from rfl, htc_closed_1] at h1
      have h3 := congrFun (hmom_infl_vec 1 Y₀ hbd) d
      rw [pow_one, pow_one, Pi.smul_apply, smul_eq_mul] at h3
      rw [h3] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb.ne'
    exact hno_exact_10 (P₀ a) (P₁ a) (projLau_idem Dsp _) (projLau_idem Dsp _) hP₀a_ne hP₁a_ne hprop
  have hdet_id : f 0 * mu sigma 1 g * mu sigma 1 (wt0 0) * α₀ =
      f 2 * g * wt0 0 * mu sigma 1 α₀ * (projSubLau Dsp).det :=
    cross3_det_identity_of_eigen Dsp hQ MG hh hbd rfl hS₀_fix heigen
  have hdetA_ne : (projSubLau Dsp).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_id
    have hmg : mu sigma 1 g ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fg hg
    have hmw0 : mu sigma 1 (wt0 0) ≠ 0 :=
      Dsp.mu_one_ne_zero hb nil lengths (projLau_idem Dsp _) hwt0_0_ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hmg) hmw0) hα₀_ne hdet_id
  exact ⟨a, b, g, h, fg, fh, hg, hh, f, S₀, α₀, hab, hff, hf0, hf2, hord_lt,
    rfl, hnotSlow, hS₀_ne, hS₀_fix, hS₀_orth, hS₀_slow, heigen, hα₀_fix, hα₀_ne, rfl, hdet_id, hdetA_ne,
    by linear_combination hmahler', hM_mom⟩

end ExactEigenchain

/-! ## Pillar 8: UFD on `Dsp.projLau.range`, Denominator-Free Primitive Eigenchain & Leading-Coefficient Obstruction

1. `ufd_addMonoidAlgebra_fin_int` & `ufd_projLau_range`: proves `UniqueFactorizationMonoid Dsp.projLau.range`
   for EVERY `n` and EVERY `SplitData` (via `Submodule.basisOfPid` + localization of `Polynomial R` at `{X^k}`).
2. `exists_primitive_eigenchain_of_proj`: for ALL `n` and `k ≥ 1`, clears denominators from any
   `P`-fixed eigenrelation `A • (M *ᵥ muVec S₀) = B • S₀` to produce a primitive `X̂` and
   denominator-free polynomial `r ∈ Dsp.projLau.range` with `M *ᵥ muVec X̂ = r • X̂`.
3. `primitive_slow_eigenchain_of_p_eq_two`: combines Pillar 7 + UFD denominator clearing to produce
   a primitive slow eigenchain `Dsp.projChain (infl 1 X̂) = r • X̂`, the exact simplified determinant
   identity `h * r * mu 1 (wt0 0) * α̂₀ = g * wt0 0 * mu 1 α̂₀ * (projSubLau Dsp).det`, the
   coefficient-matching identities `|lcLen r| = |lcLen det(projSubLau)|` and
   `|tcLen r| = |tcLen det(projSubLau)|`, and the exact unit `|lcLen det(projSubLau)| = 1`.
4. `no_real_trap_of_p_eq_two_det_zero`: unconditional `TrapFree` for 3-letter split Pisot
   substitutions with `(projSubLau Dsp).det = 0`.
-/

section ProjUFDAndCapacity

open Polynomial

/-- Localization step: if `R` is a UFD domain, then `AddMonoidAlgebra R ℤ` is a UFD. -/
theorem ufd_addMonoidAlgebra_int_step (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : UniqueFactorizationMonoid (AddMonoidAlgebra R ℤ) := by
  classical
  let ι : Polynomial R →+* AddMonoidAlgebra R ℤ :=
    Polynomial.eval₂RingHom (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := ℤ))
      (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
  have hι_X : ι X = AddMonoidAlgebra.single (1 : ℤ) (1 : R) := by
    simp [ι]
  have hι_C (c : R) : ι (C c) = AddMonoidAlgebra.single (0 : ℤ) c := by
    simp [ι]
  have hι_pow (k : ℕ) : ι (X ^ k) = AddMonoidAlgebra.single (k : ℤ) (1 : R) := by
    induction k with
    | zero =>
      simp only [pow_zero, map_one, Nat.cast_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, map_mul, ih, hι_X, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]
  have hι_mon (k : ℕ) (c : R) : ι (Polynomial.monomial k c) = AddMonoidAlgebra.single (k : ℤ) c := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hι_C, hι_pow,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hι_coeff (p : Polynomial R) (k : ℕ) : (ι p).coeff (k : ℤ) = p.coeff k := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, Polynomial.coeff_add]
    | monomial m c =>
      rw [hι_mon, AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial]
      by_cases h : m = k
      · subst h; simp
      · have h' : (m : ℤ) ≠ (k : ℤ) := by exact_mod_cast h
        simp [h, h']
  let _alg : Algebra (Polynomial R) (AddMonoidAlgebra R ℤ) := ι.toAlgebra
  let S : Submonoid (Polynomial R) := Submonoid.powers (X : Polynomial R)
  have hloc : IsLocalization S (AddMonoidAlgebra R ℤ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ι (X ^ k))
      rw [hι_pow]
      refine ⟨⟨AddMonoidAlgebra.single (k : ℤ) 1, AddMonoidAlgebra.single (-(k : ℤ)) 1, ?_, ?_⟩, rfl⟩
      · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
      · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
    · intro f
      let N : ℕ := f.coeff.support.sup fun z : ℤ => (-z).toNat
      have hN : ∀ z ∈ f.coeff.support, 0 ≤ z + (N : ℤ) := by
        intro z hz
        have hle : (-z).toNat ≤ N := Finset.le_sup (f := fun z : ℤ => (-z).toNat) hz
        omega
      let p : Polynomial R := ∑ z ∈ f.coeff.support, Polynomial.monomial (z + (N : ℤ)).toNat (f.coeff z)
      refine ⟨⟨p, ⟨X ^ N, N, rfl⟩⟩, ?_⟩
      change f * ι (X ^ N) = ι p
      rw [hι_pow]
      have hexp : f = ∑ z ∈ f.coeff.support, AddMonoidAlgebra.single z (f.coeff z) := by
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun u => ?_
        rw [AddMonoidAlgebra.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
        by_cases hu : u ∈ f.coeff.support
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; simp [hbu]
          · intro h; exact absurd hu h
        · rw [Finsupp.notMem_support_iff.mp hu]
          exact (Finset.sum_eq_zero fun b hb => by simp [show b ≠ u from fun h => hu (h ▸ hb)]).symm
      conv_lhs => rw [hexp]
      simp only [Finset.sum_mul, map_sum, p]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hι_mon, AddMonoidAlgebra.single_mul_single, mul_one, Int.toNat_of_nonneg (hN z hz)]
    · intro p q hpq
      refine ⟨1, ?_⟩
      change (1 : Polynomial R) * p = 1 * q
      rw [one_mul, one_mul]
      ext k
      have h := congrArg (fun x : AddMonoidAlgebra R ℤ => x.coeff (k : ℤ)) hpq
      change (ι p).coeff (k : ℤ) = (ι q).coeff (k : ℤ) at h
      rwa [hι_coeff, hι_coeff] at h
  exact UniqueFactorizationMonoid.of_isLocalization S (AddMonoidAlgebra R ℤ)

/-- Currying equivalence `AddMonoidAlgebra R (G × H) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G) H`. -/
noncomputable def addMonoidAlgebraProdEquiv (R G H : Type*) [CommRing R] [AddCommGroup G]
    [AddCommGroup H] :
    AddMonoidAlgebra R (G × H) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G) H := by
  classical
  let toF (f : AddMonoidAlgebra R (G × H)) : AddMonoidAlgebra (AddMonoidAlgebra R G) H :=
    ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p.2 (AddMonoidAlgebra.single p.1 (f.coeff p))
  let invF (F : AddMonoidAlgebra (AddMonoidAlgebra R G) H) : AddMonoidAlgebra R (G × H) :=
    ∑ h ∈ F.coeff.support, ∑ g ∈ (F.coeff h).coeff.support,
      AddMonoidAlgebra.single (g, h) ((F.coeff h).coeff g)
  have hto_coeff (f : AddMonoidAlgebra R (G × H)) (h : H) (g : G) :
      ((toF f).coeff h).coeff g = f.coeff (g, h) := by
    simp only [toF, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hmem : (g, h) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (g, h)]
      · simp
      · intro p _ hp
        by_cases hp2 : p.2 = h
        · have hp1 : p.1 ≠ g := fun h1 => hp (Prod.ext h1 hp2)
          simp [hp2, hp1]
        · simp [hp2]
      · intro hm; exact absurd hmem hm
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ (g, h) := fun h1 => hmem (h1 ▸ hp)
      by_cases hp2 : p.2 = h
      · have hp1 : p.1 ≠ g := fun h1 => hne (Prod.ext h1 hp2)
        simp [hp2, hp1]
      · simp [hp2]
  have hinv_coeff (F : AddMonoidAlgebra (AddMonoidAlgebra R G) H) (p : G × H) :
      (invF F).coeff p = (F.coeff p.2).coeff p.1 := by
    rcases p with ⟨g, h⟩
    simp only [invF, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hh : h ∈ F.coeff.support
    · rw [Finset.sum_eq_single h]
      · by_cases hg : g ∈ (F.coeff h).coeff.support
        · rw [Finset.sum_eq_single g]
          · simp
          · intro g' _ hg'; simp [hg']
          · intro hm; exact absurd hg hm
        · rw [Finsupp.notMem_support_iff.mp hg]
          refine Finset.sum_eq_zero fun g' hg' => ?_
          have hne : g' ≠ g := fun h1 => hg (h1 ▸ hg')
          simp [hne]
      · intro h' _ hh'
        refine Finset.sum_eq_zero fun g' _ => ?_
        simp [hh']
      · intro hm; exact absurd hh hm
    · have hz : F.coeff h = 0 := Finsupp.notMem_support_iff.mp hh
      rw [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun h' hh' => ?_
      have hne : h' ≠ h := fun h1 => hh (h1 ▸ hh')
      refine Finset.sum_eq_zero fun g' _ => ?_
      simp [hne]
  have hto_single (g : G) (h : H) (r : R) :
      toF (AddMonoidAlgebra.single (g, h) r) =
        AddMonoidAlgebra.single h (AddMonoidAlgebra.single g r) := by
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun h' => ?_
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun g' => ?_
    rw [hto_coeff]
    by_cases hh : h = h'
    · subst hh
      by_cases hg : g = g'
      · subst hg; simp
      · simp [hg]
    · simp [hh]
  have hto_add (f₁ f₂ : AddMonoidAlgebra R (G × H)) : toF (f₁ + f₂) = toF f₁ + toF f₂ := by
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun h => ?_
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun g => ?_
    simp [hto_coeff]
  have hto_sum (s : Finset (G × H)) (u : G × H → AddMonoidAlgebra R (G × H)) :
      toF (∑ i ∈ s, u i) = ∑ i ∈ s, toF (u i) := by
    induction s using Finset.induction_on with
    | empty =>
      apply AddMonoidAlgebra.ext; refine Finsupp.ext fun h => ?_
      apply AddMonoidAlgebra.ext; refine Finsupp.ext fun g => ?_
      simp [hto_coeff]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hto_add, ih]
  have hexp_gh (f : AddMonoidAlgebra R (G × H)) :
      f = ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p (f.coeff p) := by
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun u => ?_
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; simp [hbu]
      · intro h; exact absurd hu h
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact (Finset.sum_eq_zero fun b hb => by simp [show b ≠ u from fun h => hu (h ▸ hb)]).symm
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun f => by
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun p => ?_
        rw [hinv_coeff, hto_coeff]
      right_inv := fun F => by
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun h => ?_
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun g => ?_
        rw [hto_coeff, hinv_coeff]
      map_add' := hto_add
      map_mul' := fun f₁ f₂ => by
        conv_lhs => rw [hexp_gh f₁, hexp_gh f₂]
        conv_rhs => rw [hexp_gh f₁, hexp_gh f₂]
        rw [Finset.sum_mul, hto_sum, hto_sum, hto_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, hto_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, hto_single, hto_single, hto_single,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single] }

/-- Every multivariable Laurent polynomial ring `ℤ[x₁^±1, …, x_d^±1]` is a UFD. -/
theorem ufd_addMonoidAlgebra_fin_int :
    ∀ d : ℕ, UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin d → ℤ))
  | 0 => by
    have e : AddMonoidAlgebra ℤ (Fin 0 → ℤ) ≃+* ℤ :=
      { toFun := fun f => f.coeff 0
        invFun := fun z => AddMonoidAlgebra.single 0 z
        left_inv := fun f => by
          apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
          have hv : v = 0 := Subsingleton.elim v 0
          subst hv; simp
        right_inv := fun z => by simp
        map_mul' := fun f g => by
          have hf : f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
            apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
            rw [Subsingleton.elim v 0]; simp
          have hg : g = AddMonoidAlgebra.single 0 (g.coeff 0) := by
            apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
            rw [Subsingleton.elim v 0]; simp
          conv_lhs => rw [hf, hg]
          rw [AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single]
          simp
        map_add' := fun f g => by simp }
    exact MulEquiv.uniqueFactorizationMonoid e.symm.toMulEquiv inferInstance
  | d + 1 => by
    have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin d → ℤ)) :=
      ufd_addMonoidAlgebra_fin_int d
    have : UniqueFactorizationMonoid (AddMonoidAlgebra (AddMonoidAlgebra ℤ (Fin d → ℤ)) ℤ) :=
      ufd_addMonoidAlgebra_int_step (AddMonoidAlgebra ℤ (Fin d → ℤ))
    let eAdd : (Fin (d + 1) → ℤ) ≃+ ((Fin d → ℤ) × ℤ) :=
      { toFun := fun v => (fun i => v i.succ, v 0)
        invFun := fun p => Fin.cons p.2 p.1
        left_inv := fun v => by funext i; exact Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨u, z⟩ => by ext <;> rfl
        map_add' := fun u v => rfl }
    let e1 : AddMonoidAlgebra ℤ (Fin (d + 1) → ℤ) ≃+* AddMonoidAlgebra ℤ ((Fin d → ℤ) × ℤ) :=
      (AddMonoidAlgebra.domCongr ℤ ℤ eAdd).toRingEquiv
    let e2 := addMonoidAlgebraProdEquiv ℤ (Fin d → ℤ) ℤ
    exact MulEquiv.uniqueFactorizationMonoid (e1.trans e2).symm.toMulEquiv inferInstance

/-- **Every split Perron Laurent subring `Dsp.projLau.range` is a UFD** (all `n`, all `k ≥ 1`). -/
theorem ufd_projLau_range {sigma : Subst n} (Dsp : SplitData sigma) :
    UniqueFactorizationMonoid Dsp.projLau.range := by
  classical
  let L : Submodule ℤ (Fin n → ℤ) := LinearMap.range Dsp.P.mulVecLin
  obtain ⟨d, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  let eL : L ≃+ (Fin d → ℤ) := B.equivFun.toAddEquiv
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin d → ℤ)) :=
    ufd_addMonoidAlgebra_fin_int d
  have hmem_range (f : Lau n) : f ∈ Dsp.projLau.range ↔ ∀ v ∈ f.coeff.support, v ∈ L := by
    constructor
    · rintro ⟨g, rfl⟩ v hv
      have hfix : Dsp.P *ᵥ v = v := Dsp.projLau_support (Finsupp.mem_support_iff.mp hv)
      exact ⟨v, hfix⟩
    · intro h
      refine ⟨f, ?_⟩
      conv_lhs => rw [expand f]
      conv_rhs => rw [expand f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [SplitData.projLau_single]
      obtain ⟨w, hw⟩ := h v hv
      have hPv : Dsp.P *ᵥ v = v := by
        change Dsp.P *ᵥ w = v at hw
        rw [← hw, Matrix.mulVec_mulVec, Dsp.idem]
      rw [hPv]
  -- Equivalence `AddMonoidAlgebra ℤ L ≃+* Dsp.projLau.range`
  let incl : AddMonoidAlgebra ℤ L →+* Lau n :=
    AddMonoidAlgebra.mapDomainRingHom ℤ L.subtype.toAddMonoidHom
  have hincl_mem (p : AddMonoidAlgebra ℤ L) : incl p ∈ Dsp.projLau.range := by
    rw [hmem_range]
    intro v hv
    have hv' := Finsupp.mapDomain_support hv
    rw [Finset.mem_image] at hv'
    obtain ⟨u, _, rfl⟩ := hv'
    exact u.2
  let toR : AddMonoidAlgebra ℤ L →+* Dsp.projLau.range :=
    incl.codRestrict Dsp.projLau.range hincl_mem
  have htoR_bij : Function.Bijective toR := by
    constructor
    · intro p q hpq
      have h1 : incl p = incl q := congrArg Subtype.val hpq
      apply AddMonoidAlgebra.ext
      exact Finsupp.mapDomain_injective Subtype.val_injective (congrArg AddMonoidAlgebra.coeff h1)
    · rintro ⟨f, hf⟩
      have hsupp := (hmem_range f).mp hf
      let p : AddMonoidAlgebra ℤ L :=
        ∑ v ∈ f.coeff.support.attach, AddMonoidAlgebra.single ⟨v.1, hsupp v.1 v.2⟩ (f.coeff v.1)
      refine ⟨p, Subtype.ext ?_⟩
      change incl p = f
      simp only [p, map_sum, incl, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      conv_rhs => rw [expand f]
      exact Finset.sum_attach f.coeff.support (fun v => AddMonoidAlgebra.single v (f.coeff v))
  let e1 : AddMonoidAlgebra ℤ L ≃+* Dsp.projLau.range := RingEquiv.ofBijective toR htoR_bij
  let e2 : AddMonoidAlgebra ℤ L ≃+* AddMonoidAlgebra ℤ (Fin d → ℤ) :=
    (AddMonoidAlgebra.domCongr ℤ ℤ eL).toRingEquiv
  exact MulEquiv.uniqueFactorizationMonoid (e2.symm.trans e1).toMulEquiv inferInstance

/-- Recursive `gcd` of a finite tuple in a `GCDMonoid`. -/
def vecGcd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] : ∀ {m : ℕ}, (Fin m → R) → R
  | 0, _ => 0
  | _ + 1, v => gcd (v 0) (vecGcd (fun i => v i.succ))

theorem vecGcd_dvd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] :
    ∀ {m : ℕ} (v : Fin m → R) (i : Fin m), vecGcd v ∣ v i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, i =>
    Fin.cases (gcd_dvd_left _ _) (fun j => dvd_trans (gcd_dvd_right _ _) (vecGcd_dvd _ j)) i

theorem dvd_vecGcd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] :
    ∀ {m : ℕ} (v : Fin m → R) {a : R}, (∀ i, a ∣ v i) → a ∣ vecGcd v
  | 0, _, _, _ => dvd_zero _
  | _ + 1, _, _, h => dvd_gcd (h 0) (dvd_vecGcd _ fun j => h j.succ)

/-- Abstract UFD denominator-clearing for any semilinear eigenchain `a • (M *ᵥ mu(s)) = b • s`. -/
theorem exists_primitive_eigenchain_of_ufd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {m : ℕ} (muR : R →+* R) (hmu_inj : ∀ x, x ≠ 0 → muR x ≠ 0)
    (mR : Matrix (Fin m) (Fin m) R) {sR : Fin m → R} (hsR_ne : sR ≠ 0)
    {aR bR : R} (haR : aR ≠ 0) (hbR : bR ≠ 0)
    (heig : ∀ i, aR * (mR *ᵥ fun j => muR (sR j)) i = bR * sR i) :
    ∃ (dR rR : R) (xR : Fin m → R),
      dR ≠ 0 ∧ rR ≠ 0 ∧ xR ≠ 0 ∧
      (∀ i, sR i = dR * xR i) ∧
      (∀ i, (mR *ᵥ fun j => muR (xR j)) i = rR * xR i) ∧
      aR * muR dR * rR = bR * dR ∧
      (∀ z : R, (∀ i, z ∣ xR i) → IsUnit z) := by
  classical
  let _gcd : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let dR : R := vecGcd sR
  have hdR_ne : dR ≠ 0 := by
    intro h0
    apply hsR_ne
    funext i
    have hdvd := vecGcd_dvd sR i
    rw [show vecGcd sR = dR from rfl, h0, zero_dvd_iff] at hdvd
    exact hdvd
  choose xR hxR using fun i => vecGcd_dvd sR i
  have hgcd_xR : IsUnit (vecGcd xR) := by
    have hdvd : dR * vecGcd xR ∣ dR * 1 := by
      rw [mul_one]
      refine dvd_vecGcd sR fun i => ?_
      rw [hxR i]
      exact mul_dvd_mul_left dR (vecGcd_dvd xR i)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hdR_ne).mp hdvd)
  have hxR_ne : xR ≠ 0 := by
    intro h0; apply hsR_ne; funext i; rw [hxR i, h0, Pi.zero_apply, mul_zero]
  have heig' : ∀ i, (aR * muR dR) * (mR *ᵥ fun j => muR (xR j)) i = (bR * dR) * xR i := by
    intro i
    have hi := heig i
    have hmul : (mR *ᵥ fun j => muR (sR j)) i = muR dR * (mR *ᵥ fun j => muR (xR j)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxR j, map_mul]; ring
    rw [hmul, hxR i] at hi
    linear_combination hi
  let cR : R := gcd (aR * muR dR) (bR * dR)
  have hcR_ne : cR ≠ 0 := by
    intro h0
    have hdvd := gcd_dvd_left (aR * muR dR) (bR * dR)
    rw [show gcd (aR * muR dR) (bR * dR) = cR from rfl, h0, zero_dvd_iff] at hdvd
    exact mul_ne_zero haR (hmu_inj dR hdR_ne) hdvd
  obtain ⟨a1, ha1⟩ := gcd_dvd_left (aR * muR dR) (bR * dR)
  obtain ⟨b1, hb1⟩ := gcd_dvd_right (aR * muR dR) (bR * dR)
  have hrel1 : ∀ i, a1 * (mR *ᵥ fun j => muR (xR j)) i = b1 * xR i := by
    intro i
    have h' : cR * (a1 * (mR *ᵥ fun j => muR (xR j)) i) = cR * (b1 * xR i) := by
      rw [← mul_assoc, ← mul_assoc]
      change gcd (aR * muR dR) (bR * dR) * a1 * (mR *ᵥ fun j => muR (xR j)) i =
        gcd (aR * muR dR) (bR * dR) * b1 * xR i
      rw [← ha1, ← hb1]
      exact heig' i
    exact mul_left_cancel₀ hcR_ne h'
  have hgcd_ab : IsUnit (gcd a1 b1) := by
    have hdvd : cR * gcd a1 b1 ∣ cR * 1 := by
      rw [mul_one]
      refine dvd_gcd ?_ ?_
      · rw [ha1]; exact mul_dvd_mul_left cR (gcd_dvd_left a1 b1)
      · rw [hb1]; exact mul_dvd_mul_left cR (gcd_dvd_right a1 b1)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hcR_ne).mp hdvd)
  have hrel_ab : IsRelPrime a1 b1 := fun z hz1 hz2 =>
    isUnit_of_dvd_unit (dvd_gcd hz1 hz2) hgcd_ab
  have ha1_dvd_x : ∀ i, a1 ∣ xR i := fun i =>
    hrel_ab.dvd_of_dvd_mul_left ⟨(mR *ᵥ fun j => muR (xR j)) i, (hrel1 i).symm⟩
  have ha1_unit : IsUnit a1 :=
    isUnit_of_dvd_unit (dvd_trans (dvd_vecGcd xR ha1_dvd_x) hgcd_xR.dvd) isUnit_one
  obtain ⟨u, hu⟩ := ha1_unit
  let rR : R := ↑u⁻¹ * b1
  have hrR_eq : a1 * rR = b1 := by rw [← hu]; simp [rR]
  have hb1_ne : b1 ≠ 0 := fun h0 => mul_ne_zero hbR hdR_ne (by rw [hb1, h0, mul_zero])
  have hrR_ne : rR ≠ 0 := fun h0 => hb1_ne (by rw [← hrR_eq, h0, mul_zero])
  refine ⟨dR, rR, xR, hdR_ne, hrR_ne, hxR_ne, hxR, fun i => ?_, ?_,
    fun z hz => isUnit_of_dvd_unit (dvd_vecGcd xR hz) hgcd_xR⟩
  · have h := hrel1 i
    rw [← hrR_eq, mul_assoc] at h
    exact mul_left_cancel₀ (by rw [← hu]; exact u.ne_zero) h
  · calc aR * muR dR * rR = cR * a1 * rR := by conv_lhs => rw [ha1]
      _ = cR * (a1 * rR) := mul_assoc _ _ _
      _ = cR * b1 := by rw [hrR_eq]
      _ = bR * dR := hb1.symm

/-- **Denominator-free primitive eigenchain (all `n`, all `k ≥ 1`, all `SplitData`)**. -/
theorem exists_primitive_eigenchain_of_proj {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma)
    (M : Matrix (Fin n) (Fin n) (Lau n)) (hMfix : ∀ i j, Dsp.projLau (M i j) = M i j)
    {S₀ : Fin n → Lau n} (hS₀_ne : S₀ ≠ 0) (hS₀_fix : ∀ i, Dsp.projLau (S₀ i) = S₀ i)
    {A B : Lau n} (fA : Dsp.projLau A = A) (fB : Dsp.projLau B = B) (hA : A ≠ 0) (hB : B ≠ 0)
    (heigen : A • (M *ᵥ fun i => mu sigma 1 (S₀ i)) = B • S₀) :
    ∃ (d r : Lau n) (Xhat : Fin n → Lau n),
      Dsp.projLau d = d ∧ Dsp.projLau r = r ∧ (∀ i, Dsp.projLau (Xhat i) = Xhat i) ∧
      d ≠ 0 ∧ r ≠ 0 ∧ Xhat ≠ 0 ∧
      S₀ = d • Xhat ∧
      (M *ᵥ fun i => mu sigma 1 (Xhat i)) = r • Xhat ∧
      A * mu sigma 1 d * r = B * d ∧
      (∀ z : Lau n, Dsp.projLau z = z → (∀ i, ∃ q, Dsp.projLau q = q ∧ Xhat i = z * q) →
        ∃ u, Dsp.projLau u = u ∧ z * u = 1) := by
  classical
  let R := Dsp.projLau.range
  have : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let toR : ∀ x : Lau n, Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
  let muR : R →+* R :=
    (mu sigma 1).restrict R R fun x ⟨y, hy⟩ => ⟨mu sigma 1 x, by
      have hfix : Dsp.projLau x = x := by rw [← hy, projLau_idem]
      exact Dsp.projLau_fix_mu hfix 1⟩
  have hmu_inj : ∀ x : R, x ≠ 0 → muR x ≠ 0 := by
    intro x hx h0
    have hfix : Dsp.projLau x.val = x.val := by obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
    exact Dsp.mu_one_ne_zero hb nil lengths hfix (fun h => hx (Subtype.ext h))
      (congrArg Subtype.val h0)
  let sR : Fin n → R := fun i => toR (S₀ i) (hS₀_fix i)
  let aR : R := toR A fA
  let bR : R := toR B fB
  let mR : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => toR (M i j) (hMfix i j)
  have hsR_ne : sR ≠ 0 := fun h => hS₀_ne (funext fun i => congrArg Subtype.val (congrFun h i))
  have haR_ne : aR ≠ 0 := fun h => hA (congrArg Subtype.val h)
  have hbR_ne : bR ≠ 0 := fun h => hB (congrArg Subtype.val h)
  have heigR : ∀ i, aR * (mR *ᵥ fun j => muR (sR j)) i = bR * sR i := by
    intro i; apply Subtype.ext
    simpa [Matrix.mulVec, dotProduct, mR, aR, bR, sR, muR, toR] using congrFun heigen i
  obtain ⟨dR, rR, xR, hdR, hrR, hxR_ne, hfac, heigX, hdr, hprim⟩ :=
    exists_primitive_eigenchain_of_ufd muR hmu_inj mR hsR_ne haR_ne hbR_ne heigR
  have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  refine ⟨dR.val, rR.val, fun i => (xR i).val, hfixR dR, hfixR rR, fun i => hfixR (xR i),
    fun h => hdR (Subtype.ext h), fun h => hrR (Subtype.ext h),
    fun h => hxR_ne (funext fun i => Subtype.ext (congrFun h i)),
    funext fun i => congrArg Subtype.val (hfac i),
    funext fun i => by simpa [Matrix.mulVec, dotProduct, mR, muR, toR] using congrArg Subtype.val (heigX i),
    congrArg Subtype.val hdr, ?_⟩
  intro z fz hdvd
  have hunit : IsUnit (toR z fz) := hprim (toR z fz) fun i => by
    obtain ⟨q, fq, hq⟩ := hdvd i
    exact ⟨toR q fq, Subtype.ext hq⟩
  obtain ⟨u, hu⟩ := hunit
  exact ⟨(u⁻¹ : Rˣ).val.val, hfixR _, by
    have hmul : (u : R) * (u⁻¹ : Rˣ).val = 1 := Units.mul_inv u
    rw [hu] at hmul
    exact congrArg Subtype.val hmul⟩

section EigenchainLInfty

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Every `P`-projected literal word chain has coefficients in `{0, 1}`, and every vector in
its support has observed length at least `observedLength ell D`. -/
theorem projLau_chain_coeff_zero_or_one (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) (w : List (Fin n)) (D : Fin n → ℤ) (i : Fin n) :
    (∀ u, (Dsp.projLau ((chain w D) i)).coeff u = 0 ∨ (Dsp.projLau ((chain w D) i)).coeff u = 1) ∧
    (∀ u ∈ (Dsp.projLau ((chain w D) i)).coeff.support,
      observedLength ell D ≤ observedLength ell u) := by
  have hlen_P : ∀ v : Fin n → ℤ, observedLength ell (Dsp.P *ᵥ v) = observedLength ell v :=
    fun v => Dsp.obs_proj lengths hb v
  induction w generalizing D with
  | nil =>
    simp [chain]
  | cons a u ih =>
    obtain ⟨h01, hsup⟩ := ih (D + Pi.single a 1)
    have hsplit : Dsp.projLau ((chain (a :: u) D) i) =
        Dsp.projLau ((Pi.single a (mon D) : Fin n → Lau n) i) +
          Dsp.projLau ((chain u (D + Pi.single a 1)) i) := by
      simp [chain, map_add]
    have hlt_tail : ∀ v ∈ (Dsp.projLau ((chain u (D + Pi.single a 1)) i)).coeff.support,
        observedLength ell D < observedLength ell v := by
      intro v hv
      have h1 := hsup v hv
      have h2 : observedLength ell (D + Pi.single a 1) = observedLength ell D + ell a := by
        rw [obsLen_add, obs_single]
      linarith [lengths.1 a]
    have hnot_mem : Dsp.P *ᵥ D ∉ (Dsp.projLau ((chain u (D + Pi.single a 1)) i)).coeff.support := by
      intro hm
      have hlt := hlt_tail _ hm
      rw [hlen_P] at hlt
      exact lt_irrefl _ hlt
    have htail_at_D : (Dsp.projLau ((chain u (D + Pi.single a 1)) i)).coeff (Dsp.P *ᵥ D) = 0 :=
      Finsupp.notMem_support_iff.mp hnot_mem
    have hhead : ∀ v, (Dsp.projLau ((Pi.single a (mon D) : Fin n → Lau n) i)).coeff v =
        if i = a ∧ v = Dsp.P *ᵥ D then 1 else 0 := by
      intro v
      by_cases hia : i = a
      · subst hia
        rw [Pi.single_eq_same, Dsp.projLau_mon]
        change (AddMonoidAlgebra.single (Dsp.P *ᵥ D) (1 : ℤ)).coeff v = _
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hv : v = Dsp.P *ᵥ D
        · subst hv; simp
        · simp [hv, Ne.symm hv]
      · rw [Pi.single_eq_of_ne hia, map_zero]
        simp [hia]
    constructor
    · intro v
      rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hhead v]
      by_cases hv : v = Dsp.P *ᵥ D
      · subst hv
        rw [htail_at_D, add_zero]
        split_ifs <;> simp
      · simp [hv, h01 v]
    · intro v hv
      rw [hsplit] at hv
      have hsub := Finsupp.support_add (g₁ := (Dsp.projLau ((Pi.single a (mon D) : Fin n → Lau n) i)).coeff)
        (g₂ := (Dsp.projLau ((chain u (D + Pi.single a 1)) i)).coeff)
      rw [← AddMonoidAlgebra.coeff_add] at hsub
      rcases Finset.mem_union.mp (hsub hv) with h1 | h2
      · have hne : (Dsp.projLau ((Pi.single a (mon D) : Fin n → Lau n) i)).coeff v ≠ 0 :=
          Finsupp.mem_support_iff.mp h1
        rw [hhead v] at hne
        have hvD : v = Dsp.P *ᵥ D := by
          by_contra hne'
          exact hne (by simp [hne'])
        rw [hvD, hlen_P]
      · exact (hlt_tail v h2).le

/-- **Uniform `L^∞` coefficient bound** for EVERY chain `X` and EVERY inflation level `m`:
no two tiles in a single inflated word can collide after `P`-projection, so every projected
coefficient of `infl sigma m X` is bounded in magnitude by `nrm X` (independent of `m`). -/
theorem projChain_infl_coeff_abs_le (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) (X : Fin n → Lau n) (m : ℕ) (i : Fin n) (u : Fin n → ℤ) :
    |((Dsp.projChain (infl sigma m X) i).coeff u : ℝ)| ≤ nrm X := by
  have hexp : infl sigma m X = ∑ a : Fin n, ∑ v ∈ (X a).coeff.support,
      ((X a).coeff v : ℤ) • chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v) := by
    unfold infl
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [expand (X a)]
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mu_single]
    have h1 : AddMonoidAlgebra.single ((sigma.mat ^ m) *ᵥ v) ((X a).coeff v) =
        ((X a).coeff v) • mon ((sigma.mat ^ m) *ᵥ v) := by
      rw [mon, AddMonoidAlgebra.smul_single', mul_one]
    rw [h1, smul_assoc, mon_chain, add_zero]
  have hproj_i : Dsp.projChain (infl sigma m X) i =
      ∑ a : Fin n, ∑ v ∈ (X a).coeff.support,
        ((X a).coeff v : ℤ) • Dsp.projLau ((chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v)) i) := by
    simp only [SplitData.projChain, hexp, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]
  rw [hproj_i]
  have hcoeff : ((∑ a : Fin n, ∑ v ∈ (X a).coeff.support,
        ((X a).coeff v : ℤ) • Dsp.projLau ((chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v)) i)).coeff u : ℝ) =
      ∑ a : Fin n, ∑ v ∈ (X a).coeff.support,
        (((X a).coeff v : ℝ) *
          ((Dsp.projLau ((chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v)) i)).coeff u : ℝ)) := by
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rw [hcoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold nrm wt
  refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun v _ => ?_
  rw [abs_mul, mul_one]
  have h01 := (projLau_chain_coeff_zero_or_one hb lengths Dsp (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v) i).1 u
  have hle1 : |((Dsp.projLau ((chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v)) i)).coeff u : ℝ)| ≤ 1 := by
    rcases h01 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  calc |((X a).coeff v : ℝ)| * |((Dsp.projLau ((chain (sigma.iter m a) ((sigma.mat ^ m) *ᵥ v)) i)).coeff u : ℝ)|
      ≤ |((X a).coeff v : ℝ)| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
    _ = |((X a).coeff v : ℝ)| := mul_one _

/-- **Unit extreme coefficients of ANY projected eigenchain (no `Slow` needed, all `n`)**:
whenever a nonzero `P`-fixed chain `Xhat` satisfies `Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat`
for all `m`, the uniform `L^∞` bound forces `|SplitSlow.topCoeff phi r hr| = 1` for every `±ell`
linear functional `phi`. -/
theorem abs_topCoeff_eq_one_of_eigenchain (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {phi : (Fin n → ℤ) → ℝ}
    (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (hinj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → phi u = phi v → u = v)
    (hM : ∀ v, Dsp.P *ᵥ v = v → phi ((sigma.mat ^ 1) *ᵥ v) = beta * phi v)
    {r : Lau n} {Xhat : Fin n → Lau n} (fr : Dsp.projLau r = r)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i) (hr : r ≠ 0) (hXhat : Xhat ≠ 0)
    (hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat) :
    |SplitSlow.topCoeff phi r hr| = 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, Xhat i₀ ≠ 0 := Function.ne_iff.mp hXhat
  have hmu_ne (j : ℕ) : mu sigma j r ≠ 0 := by
    induction j with
    | zero => rw [mu_zero_level]; exact hr
    | succ j ih =>
      have hstep : mu sigma (j + 1) r = mu sigma 1 (mu sigma j r) := by rw [mu_comp, Nat.add_comm]
      rw [hstep]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fr j) ih
  have hprod_ne (m : ℕ) : muProd sigma r m ≠ 0 := by
    induction m with
    | zero => simp [muProd]
    | succ m ih => rw [muProd_succ]; exact mul_ne_zero ih (hmu_ne m)
  have htop_mu (j : ℕ) :
      SplitSlow.topCoeff phi (mu sigma j r) (hmu_ne j) = SplitSlow.topCoeff phi r hr := by
    induction j with
    | zero => congr 1; exact mu_zero_level r
    | succ j ih =>
      have hstep : mu sigma (j + 1) r = mu sigma 1 (mu sigma j r) := by rw [mu_comp, Nat.add_comm]
      have h1 : SplitSlow.topCoeff phi (mu sigma (j + 1) r) (hmu_ne (j + 1)) =
          SplitSlow.topCoeff phi (mu sigma 1 (mu sigma j r))
            (Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fr j) (hmu_ne j)) := by
        congr 1
      rw [h1, Dsp.topCoeff_mu_one hb hM hinj (Dsp.projLau_fix_mu fr j) (hmu_ne j) _, ih]
  have htop_prod (m : ℕ) :
      SplitSlow.topCoeff phi (muProd sigma r m) (hprod_ne m) = (SplitSlow.topCoeff phi r hr) ^ m := by
    induction m with
    | zero =>
      have h1 : muProd sigma r 0 = 1 := by simp [muProd]
      have hsupp1 : (muProd sigma r 0).coeff.support = {0} := by
        rw [h1]; change (mon (0 : Fin n → ℤ)).coeff.support = {0}; simp [mon]
      have hpt : topPt phi (muProd sigma r 0) (hprod_ne 0) = 0 := by
        refine topPt_eq_of_inj (hprod_ne 0)
          (fun u v hu hv e => hinj u v (Dsp.projLau_support (by rw [Dsp.projLau_muProd fr 0]; exact hu))
            (Dsp.projLau_support (by rw [Dsp.projLau_muProd fr 0]; exact hv)) e) ?_ ?_
        · rw [h1]; change (mon (0 : Fin n → ℤ)).coeff 0 ≠ 0; simp [mon]
        · unfold topVal
          refine le_antisymm (Finset.le_sup' _ (by rw [hsupp1]; simp))
            (Finset.sup'_le _ _ fun v hv => by rw [hsupp1, Finset.mem_singleton] at hv; rw [hv])
      unfold SplitSlow.topCoeff
      rw [hpt, h1, pow_zero]
      change (mon (0 : Fin n → ℤ)).coeff 0 = 1
      simp [mon]
    | succ m ih =>
      have heq : SplitSlow.topCoeff phi (muProd sigma r (m + 1)) (hprod_ne (m + 1)) =
          SplitSlow.topCoeff phi (muProd sigma r m * mu sigma m r)
            (mul_ne_zero (hprod_ne m) (hmu_ne m)) := by
        congr 1; exact muProd_succ r m
      rw [heq, Dsp.topCoeff_mul hadd hinj (Dsp.projLau_muProd fr m) (Dsp.projLau_fix_mu fr m)
        (hprod_ne m) (hmu_ne m) _, ih, htop_mu m, pow_succ]
  have hX_ge : (1 : ℝ) ≤ |(SplitSlow.topCoeff phi (Xhat i₀) hi₀ : ℝ)| := by
    have hspec := topPt_spec_of_inj hi₀ (fun u v hu hv e => hinj u v
      (Dsp.projLau_support (by rw [fXhat i₀]; exact hu))
      (Dsp.projLau_support (by rw [fXhat i₀]; exact hv)) e)
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hspec.1)
  have hbound : ∀ m : ℕ, |(SplitSlow.topCoeff phi r hr : ℝ)| ^ m ≤ nrm Xhat := by
    intro m
    have hprod_X_ne : muProd sigma r m * Xhat i₀ ≠ 0 := mul_ne_zero (hprod_ne m) hi₀
    have htc := Dsp.topCoeff_mul hadd hinj (Dsp.projLau_muProd fr m) (fXhat i₀)
      (hprod_ne m) hi₀ hprod_X_ne
    rw [htop_prod m] at htc
    have hle := projChain_infl_coeff_abs_le hb lengths Dsp Xhat m i₀
      (topPt phi (muProd sigma r m * Xhat i₀) hprod_X_ne)
    rw [hinfl_pow m] at hle
    change |((muProd sigma r m * Xhat i₀).coeff (topPt phi (muProd sigma r m * Xhat i₀) hprod_X_ne) : ℝ)| ≤
      nrm Xhat at hle
    change |(SplitSlow.topCoeff phi (muProd sigma r m * Xhat i₀) hprod_X_ne : ℝ)| ≤ nrm Xhat at hle
    rw [htc, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow] at hle
    calc |(SplitSlow.topCoeff phi r hr : ℝ)| ^ m
        = |(SplitSlow.topCoeff phi r hr : ℝ)| ^ m * 1 := (mul_one _).symm
      _ ≤ |(SplitSlow.topCoeff phi r hr : ℝ)| ^ m * |(SplitSlow.topCoeff phi (Xhat i₀) hi₀ : ℝ)| :=
          mul_le_mul_of_nonneg_left hX_ge (by positivity)
      _ ≤ nrm Xhat := hle
  have hr_ge1 : (1 : ℤ) ≤ |SplitSlow.topCoeff phi r hr| := by
    have hspec := topPt_spec_of_inj hr (fun u v hu hv e => hinj u v
      (Dsp.projLau_support (by rw [fr]; exact hu))
      (Dsp.projLau_support (by rw [fr]; exact hv)) e)
    exact Int.one_le_abs (Finsupp.mem_support_iff.mp hspec.1)
  by_contra hne1
  have hge2 : (2 : ℝ) ≤ |(SplitSlow.topCoeff phi r hr : ℝ)| := by
    have : (2 : ℤ) ≤ |SplitSlow.topCoeff phi r hr| := by omega
    exact_mod_cast this
  obtain ⟨m, hm⟩ := exists_nat_gt (nrm Xhat)
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hpow : (2 : ℝ) ^ m ≤ |(SplitSlow.topCoeff phi r hr : ℝ)| ^ m :=
    pow_le_pow_left₀ (by norm_num) hge2 m
  linarith [hbound m]
end EigenchainLInfty

/-- **Primitive slow eigenchain + determinant matching + exact unit leading coefficient
for `p = 2, k = 1`**: clears denominators from `exact_slow_eigenchain_of_p_eq_two` to produce:
1. A nonzero `P`-fixed slow closed projected chain `Xhat` and polynomial `r ≠ 0` with
   `Dsp.projChain (infl 1 Xhat) = r • Xhat` (exact, denominator-free!),
2. Exact determinant identity `h * r * mu 1 (wt0 0) * αhat = g * wt0 0 * mu 1 αhat * det(projSubLau)`,
3. Exact extreme-coefficient matching `|lcLen r| = |lcLen det(projSubLau)|` and
   `|tcLen r| = |tcLen det(projSubLau)|`,
4. Exact unit leading coefficient **`|lcLen ell (projSubLau Dsp).det hdet| = 1`**. -/
theorem primitive_slow_eigenchain_of_p_eq_two {sigma : Subst 3} {beta : ℝ}
    {ell : Fin 3 → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (det : sigma.mat.det = 0) (ψ : Fin 3 → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat ^ 3) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (a b : Fin 3) (g h r αhat : Lau 3) (Xhat : Fin 3 → Lau 3)
      (hdet : (projSubLau Dsp).det ≠ 0) (hr : r ≠ 0),
      a ≠ b ∧ Dsp.projLau g = g ∧ Dsp.projLau h = h ∧ Dsp.projLau r = r ∧
      Dsp.projLau αhat = αhat ∧ (∀ i, Dsp.projLau (Xhat i) = Xhat i) ∧
      g ≠ 0 ∧ h ≠ 0 ∧ αhat ≠ 0 ∧ Xhat ≠ 0 ∧
      Slow sigma ell Xhat ∧
      Dsp.projChain (infl sigma 1 Xhat) = r • Xhat ∧
      h * r * mu sigma 1 (Dsp.projLau (mon (Pi.single 0 1) - 1)) * αhat =
        g * Dsp.projLau (mon (Pi.single 0 1) - 1) * mu sigma 1 αhat * (projSubLau Dsp).det ∧
      |lcLen ell r hr| = |lcLen ell (projSubLau Dsp).det hdet| ∧
      |tcLen ell r hr| = |tcLen ell (projSubLau Dsp).det hdet| ∧
      |lcLen ell (projSubLau Dsp).det hdet| = 1 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, c, hQ, -, -, MG, -⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det ψ perron
  obtain ⟨a, b, g, h, fg, fh, hg, hh, f, S₀, α₀, hab, hff, hf0, hf2, -,
    hS₀_def, hnotSlow, hS₀_ne, hS₀_fix, -, hS₀_slow, heigen, -, hα₀_ne, hα₀_def, hdet_id, hdetA_ne, -, -⟩ :=
    exact_slow_eigenchain_of_p_eq_two pisot lengths Dsp hpq hq0 det ψ ne perron kill
  let Y₀ : Fin 3 → Lau 3 := chain [a, b] 0 - chain [b, a] 0
  have hS₀_infl_mat : Dsp.projChain (infl sigma 1 S₀) =
      projSubLau Dsp *ᵥ (fun d => mu sigma 1 (S₀ d)) := by
    funext i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG S₀ i]
    simp only [Matrix.mulVec, dotProduct, SplitData.projChain, hS₀_fix]
  rw [hS₀_infl_mat] at heigen
  have hf2h_fix : Dsp.projLau (f 2 * h) = f 2 * h := by rw [Dsp.projLau_mul, hff 2, fh]
  have hf0mg_fix : Dsp.projLau (f 0 * mu sigma 1 g) = f 0 * mu sigma 1 g := by
    rw [Dsp.projLau_mul, hff 0, Dsp.projLau_fix_mu fg 1]
  have hf2h_ne : f 2 * h ≠ 0 := mul_ne_zero hf2 hh
  have hf0mg_ne : f 0 * mu sigma 1 g ≠ 0 := mul_ne_zero hf0 (Dsp.mu_one_ne_zero hb nil lengths fg hg)
  obtain ⟨d, r, Xhat, fd, fr, fXhat, hd, hr, hXhat_ne, hS₀_fac, hXhat_mat, hdr_eq, -⟩ :=
    exists_primitive_eigenchain_of_proj hb nil lengths Dsp (projSubLau Dsp)
      (fun i j => projLau_idem Dsp _) hS₀_ne hS₀_fix hf2h_fix hf0mg_fix hf2h_ne hf0mg_ne heigen
  have hXhat_infl : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat := by
    rw [← hXhat_mat]
    funext i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i]
    simp only [Matrix.mulVec, dotProduct, SplitData.projChain, fXhat]
  have hXhat_slow : Slow sigma ell Xhat := by
    rw [hS₀_fac] at hS₀_slow
    exact Slow.of_smul lengths hb nil (Dsp.mu_ne_zero_of_projLau hb nil lengths fd hd) hS₀_slow
  let wt0 : Lau 3 := Dsp.projLau (mon (Pi.single 0 1) - 1)
  have fwt0 : Dsp.projLau wt0 = wt0 := projLau_idem Dsp _
  have hwt0_ne : wt0 ≠ 0 := by
    intro h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
      ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
    exact (lengths.1 0).ne' hev
  let αhat : Lau 3 := cross3 Xhat (Dsp.projChain Y₀) 0
  have fαhat : Dsp.projLau αhat = αhat := by
    simp only [αhat, cross3, map_sub, map_mul, fXhat, SplitData.projChain, projLau_idem]
  have hα₀_fac : α₀ = d * αhat := by
    rw [hα₀_def, hS₀_fac, cross3_smul_left]
    rfl
  have hαhat_ne : αhat ≠ 0 := fun h0 => hα₀_ne (by rw [hα₀_fac, h0, mul_zero])
  -- Derive `h * r * mu 1 wt0 * αhat = g * wt0 * mu 1 αhat * (projSubLau Dsp).det`
  have hdet_simp : h * r * mu sigma 1 wt0 * αhat = g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det := by
    have hmu_d : mu sigma 1 d ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fd hd
    have hcomb : (f 2 * d * mu sigma 1 d) *
        (h * r * mu sigma 1 wt0 * αhat - g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det) = 0 := by
      have h1 : f 0 * mu sigma 1 g * d = f 2 * h * mu sigma 1 d * r := hdr_eq.symm
      have h2 : mu sigma 1 α₀ = mu sigma 1 d * mu sigma 1 αhat := by rw [hα₀_fac, map_mul]
      linear_combination (d * mu sigma 1 wt0 * αhat) * (-h1) + d * hdet_id +
        (f 2 * g * wt0 * (projSubLau Dsp).det * d) * h2 +
        (f 0 * mu sigma 1 g * mu sigma 1 wt0 * d) * (-hα₀_fac)
    have hfac_ne : f 2 * d * mu sigma 1 d ≠ 0 := mul_ne_zero (mul_ne_zero hf2 hd) hmu_d
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hfac_ne)
  -- ActiveSetup for `(g, h)` on `Y₀` gives `|lcLen h| = |lcLen g|` and `|tcLen h| = |tcLen g|`
  have hY₀_len : len ell [b, a] = len ell [a, b] := by
    unfold len; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hslow_gh : Slow sigma ell (g • infl sigma 1 Y₀ - h • Y₀) := by
    rw [← Dsp.slow_projChain_iff lengths hb, Dsp.projChain_sub, Dsp.projChain_smul, Dsp.projChain_smul,
      fg, fh, ← hS₀_def]
    exact hS₀_slow
  have hA : ActiveSetup sigma beta ell Dsp [a, b] [b, a] g h :=
    ⟨expands, nil, lengths, hnotSlow, fg, fh, hslow_gh⟩
  have hlc_gh : |lcLen ell h hh| = |lcLen ell g hg| := (hA.top_max hg hh).2
  have htc_gh : |tcLen ell h hh| = |tcLen ell g hg| := (hA.top_min hg hh).2
  have fdet : Dsp.projLau (projSubLau Dsp).det = (projSubLau Dsp).det := by
    rw [RingHom.map_det]
    refine congrArg Matrix.det ?_
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact projLau_idem Dsp (subLau sigma i j)
  -- General helper: `|SplitSlow.topCoeff phi r| = |SplitSlow.topCoeff phi (det A_p)|` for `±ell`
  have htop_match : ∀ (phi : (Fin 3 → ℤ) → ℝ),
      (∀ u v, phi (u + v) = phi u + phi v) →
      (∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → phi u = phi v → u = v) →
      (∀ v, Dsp.P *ᵥ v = v → phi ((sigma.mat ^ 1) *ᵥ v) = beta * phi v) →
      |SplitSlow.topCoeff phi h hh| = |SplitSlow.topCoeff phi g hg| →
      |SplitSlow.topCoeff phi r hr| = |SplitSlow.topCoeff phi (projSubLau Dsp).det hdetA_ne| := by
    intro phi hadd hinj hM hhg_eq
    have fmu_w : Dsp.projLau (mu sigma 1 wt0) = mu sigma 1 wt0 := Dsp.projLau_fix_mu fwt0 1
    have fmu_α : Dsp.projLau (mu sigma 1 αhat) = mu sigma 1 αhat := Dsp.projLau_fix_mu fαhat 1
    have hmu_w : mu sigma 1 wt0 ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fwt0 hwt0_ne
    have hmu_α : mu sigma 1 αhat ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fαhat hαhat_ne
    have hL_ne : h * r * mu sigma 1 wt0 * αhat ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hh hr) hmu_w) hαhat_ne
    have hR_ne : g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hg hwt0_ne) hmu_α) hdetA_ne
    have hL_tc : SplitSlow.topCoeff phi (h * r * mu sigma 1 wt0 * αhat) hL_ne =
        SplitSlow.topCoeff phi h hh * SplitSlow.topCoeff phi r hr *
          SplitSlow.topCoeff phi wt0 hwt0_ne * SplitSlow.topCoeff phi αhat hαhat_ne := by
      have f1 : Dsp.projLau (h * r) = h * r := by rw [Dsp.projLau_mul, fh, fr]
      have f2 : Dsp.projLau (h * r * mu sigma 1 wt0) = h * r * mu sigma 1 wt0 := by
        rw [Dsp.projLau_mul, f1, fmu_w]
      have h12 := Dsp.topCoeff_mul hadd hinj f2 fαhat (mul_ne_zero (mul_ne_zero hh hr) hmu_w) hαhat_ne hL_ne
      have h11 := Dsp.topCoeff_mul hadd hinj f1 fmu_w (mul_ne_zero hh hr) hmu_w (mul_ne_zero (mul_ne_zero hh hr) hmu_w)
      have h10 := Dsp.topCoeff_mul hadd hinj fh fr hh hr (mul_ne_zero hh hr)
      have hmu := Dsp.topCoeff_mu_one hb hM hinj fwt0 hwt0_ne hmu_w
      rw [h12, h11, h10, hmu]
    have hR_tc : SplitSlow.topCoeff phi (g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det) hR_ne =
        SplitSlow.topCoeff phi g hg * SplitSlow.topCoeff phi wt0 hwt0_ne *
          SplitSlow.topCoeff phi αhat hαhat_ne * SplitSlow.topCoeff phi (projSubLau Dsp).det hdetA_ne := by
      have f1 : Dsp.projLau (g * wt0) = g * wt0 := by rw [Dsp.projLau_mul, fg, fwt0]
      have f2 : Dsp.projLau (g * wt0 * mu sigma 1 αhat) = g * wt0 * mu sigma 1 αhat := by
        rw [Dsp.projLau_mul, f1, fmu_α]
      have h12 := Dsp.topCoeff_mul hadd hinj f2 fdet (mul_ne_zero (mul_ne_zero hg hwt0_ne) hmu_α) hdetA_ne hR_ne
      have h11 := Dsp.topCoeff_mul hadd hinj f1 fmu_α (mul_ne_zero hg hwt0_ne) hmu_α (mul_ne_zero (mul_ne_zero hg hwt0_ne) hmu_α)
      have h10 := Dsp.topCoeff_mul hadd hinj fg fwt0 hg hwt0_ne (mul_ne_zero hg hwt0_ne)
      have hmu := Dsp.topCoeff_mu_one hb hM hinj fαhat hαhat_ne hmu_α
      rw [h12, h11, h10, hmu]
    have heq_tc : SplitSlow.topCoeff phi (h * r * mu sigma 1 wt0 * αhat) hL_ne =
        SplitSlow.topCoeff phi (g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det) hR_ne := by
      congr 1
    rw [hL_tc, hR_tc] at heq_tc
    have habs := congrArg abs heq_tc
    simp only [abs_mul] at habs
    rw [hhg_eq] at habs
    have hnz_c (F : Lau 3) (fF : Dsp.projLau F = F) (hF : F ≠ 0) :
        |SplitSlow.topCoeff phi F hF| ≠ 0 := by
      rw [abs_ne_zero]
      have hspec := topPt_spec_of_inj hF (fun u v hu hv e => hinj u v
        (Dsp.projLau_support (by rw [fF]; exact hu)) (Dsp.projLau_support (by rw [fF]; exact hv)) e)
      exact Finsupp.mem_support_iff.mp hspec.1
    have hc1 : |SplitSlow.topCoeff phi g hg| * |SplitSlow.topCoeff phi wt0 hwt0_ne| *
        |SplitSlow.topCoeff phi αhat hαhat_ne| ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hnz_c g fg hg) (hnz_c wt0 fwt0 hwt0_ne)) (hnz_c αhat fαhat hαhat_ne)
    have hmul : (|SplitSlow.topCoeff phi g hg| * |SplitSlow.topCoeff phi wt0 hwt0_ne| *
        |SplitSlow.topCoeff phi αhat hαhat_ne|) * |SplitSlow.topCoeff phi r hr| =
        (|SplitSlow.topCoeff phi g hg| * |SplitSlow.topCoeff phi wt0 hwt0_ne| *
        |SplitSlow.topCoeff phi αhat hαhat_ne|) *
        |SplitSlow.topCoeff phi (projSubLau Dsp).det hdetA_ne| := by
      linear_combination habs
    exact mul_left_cancel₀ hc1 hmul
  have hinj_ell : ∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hlc_eq : |lcLen ell r hr| = |lcLen ell (projSubLau Dsp).det hdetA_ne| :=
    htop_match (observedLength ell) (ell_add_hom ell) hinj_ell
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]) hlc_gh
  have htc_eq : |tcLen ell r hr| = |tcLen ell (projSubLau Dsp).det hdetA_ne| :=
    htop_match (fun v => -observedLength ell v) (negell_add_hom ell)
      (fun u v hu hv e => hinj_ell u v hu hv (neg_inj.mp e))
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]; ring) htc_gh
  -- Strict leading-coefficient bound `|(lcLen r : ℝ)| < beta` from `Slow Xhat`!
  have hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat := by
    intro m
    induction m with
    | zero =>
      rw [infl_zero_level, muProd, Finset.range_zero, Finset.prod_empty, one_smul]
      funext i; exact fXhat i
    | succ m ih =>
      have h1 : infl sigma (m + 1) Xhat = infl sigma 1 (infl sigma m Xhat) := by
        rw [infl_comp, Nat.add_comm]
      rw [h1, ← Dsp.infl_projChain_one hQ MG (infl sigma m Xhat), ih, infl_smul,
        Dsp.projChain_smul, Dsp.projLau_fix_mu (Dsp.projLau_muProd fr m) 1, hXhat_infl, smul_smul]
      refine congrArg (· • Xhat) ?_
      have hprod : mu sigma 1 (muProd sigma r m) * r = muProd sigma r (m + 1) := by
        unfold muProd
        rw [map_prod, Finset.prod_range_succ', mu_zero_level]
        refine congrArg (· * r) ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [mu_comp, Nat.add_comm]
      exact hprod
  have hlc_one : |lcLen ell (projSubLau Dsp).det hdetA_ne| = 1 :=
    hlc_eq.symm.trans (abs_topCoeff_eq_one_of_eigenchain hb nil lengths Dsp (ell_add_hom ell) hinj_ell
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]) fr fXhat hr hXhat_ne hinfl_pow)
  exact ⟨a, b, g, h, r, αhat, Xhat, hdetA_ne, hr, hab, fg, fh, fr, fαhat, fXhat,
    hg, hh, hαhat_ne, hXhat_ne, hXhat_slow, hXhat_infl, hdet_simp, hlc_eq, htc_eq, hlc_one⟩

/-- **Unconditional `TrapFree` for 3-letter split Pisot substitutions with `(projSubLau Dsp).det = 0`
or `beta ≤ |lcLen (projSubLau Dsp).det|`**. -/
theorem no_real_trap_of_p_eq_two_det_obstruction {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (hobs : (projSubLau Dsp).det = 0 ∨
      ∀ hdet : (projSubLau Dsp).det ≠ 0, beta ≤ |(lcLen ell (projSubLau Dsp).det hdet : ℝ)|) :
    TrapFree sigma beta ell := by
  intro T trap o ho real
  by_cases hdetM : sigma.mat.det = 0
  · obtain ⟨ψ, ne, -, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
    obtain ⟨-, -, -, -, -, -, -, hdetA_ne, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt⟩ :=
      primitive_slow_eigenchain_of_p_eq_two pisot lengths Dsp hpq hq0 hdetM ψ ne perron kill
    rcases hobs with hz | hge
    · exact hdetA_ne hz
    · have h := hge hdetA_ne
      rw [← Int.cast_abs, hlt, Int.cast_one] at h
      exact absurd pisot.2.1 (not_lt_of_ge h)
  · exact no_real_trap_of_det_ne_zero pisot lengths hdetM T trap o ho real

end ProjUFDAndCapacity

/-! ## Pillar 9: Uniform `L^∞` Eigenchain Bounds, Unified UFD Coprime Preservation, Exact Arithmetic Pin, and Satisfiable Eigenchain Reduction -/

section PillarNine

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- **Upgraded `primitive_slow_eigenchain_of_p_eq_two` with exact extreme coefficients
(`|lcLen r| = |tcLen r| = |lcLen det(Ap)| = |tcLen det(Ap)| = 1`).** -/
theorem primitive_slow_eigenchain_of_p_eq_two_pinned {sigma : Subst 3} {beta : ℝ}
    {ell : Fin 3 → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (det : sigma.mat.det = 0) (ψ : Fin 3 → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat ^ 3) *ᵥ D) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ (a b : Fin 3) (g h r αhat : Lau 3) (Xhat : Fin 3 → Lau 3)
      (hdet : (projSubLau Dsp).det ≠ 0) (hr : r ≠ 0),
      a ≠ b ∧ Dsp.projLau g = g ∧ Dsp.projLau h = h ∧ Dsp.projLau r = r ∧
      Dsp.projLau αhat = αhat ∧ (∀ i, Dsp.projLau (Xhat i) = Xhat i) ∧
      g ≠ 0 ∧ h ≠ 0 ∧ αhat ≠ 0 ∧ Xhat ≠ 0 ∧
      Slow sigma ell Xhat ∧
      Dsp.projChain (infl sigma 1 Xhat) = r • Xhat ∧
      h * r * mu sigma 1 (Dsp.projLau (mon (Pi.single 0 1) - 1)) * αhat =
        g * Dsp.projLau (mon (Pi.single 0 1) - 1) * mu sigma 1 αhat * (projSubLau Dsp).det ∧
      |lcLen ell r hr| = 1 ∧ |tcLen ell r hr| = 1 ∧
      |lcLen ell (projSubLau Dsp).det hdet| = 1 ∧
      |tcLen ell (projSubLau Dsp).det hdet| = 1 := by
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, c, hQ, -, -, MG, -⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det ψ perron
  obtain ⟨a, b, g, h, r, αhat, Xhat, hdet, hr, hab, fg, fh, fr, fαhat, fXhat,
    hg, hh, hαhat, hXhat, hXhat_slow, hXhat_infl, hdet_simp, hlc_eq, htc_eq, -⟩ :=
    primitive_slow_eigenchain_of_p_eq_two pisot lengths Dsp hpq hq0 det ψ ne perron kill
  have hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat := by
    intro m
    induction m with
    | zero =>
      rw [infl_zero_level, muProd, Finset.range_zero, Finset.prod_empty, one_smul]
      funext i; exact fXhat i
    | succ m ih =>
      have h1 : infl sigma (m + 1) Xhat = infl sigma 1 (infl sigma m Xhat) := by
        rw [infl_comp, Nat.add_comm]
      rw [h1, ← Dsp.infl_projChain_one hQ MG (infl sigma m Xhat), ih, infl_smul,
        Dsp.projChain_smul, Dsp.projLau_fix_mu (Dsp.projLau_muProd fr m) 1, hXhat_infl, smul_smul]
      refine congrArg (· • Xhat) ?_
      unfold muProd
      rw [map_prod, Finset.prod_range_succ', mu_zero_level]
      refine congrArg (· * r) ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mu_comp, Nat.add_comm]
  have hinj_ell : ∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hlc_r1 : |lcLen ell r hr| = 1 :=
    abs_topCoeff_eq_one_of_eigenchain hb nil lengths Dsp (ell_add_hom ell) hinj_ell
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]) fr fXhat hr hXhat hinfl_pow
  have htc_r1 : |tcLen ell r hr| = 1 :=
    abs_topCoeff_eq_one_of_eigenchain hb nil lengths Dsp (negell_add_hom ell)
      (fun u v hu hv e => hinj_ell u v hu hv (neg_inj.mp e))
      (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]; ring) fr fXhat hr hXhat hinfl_pow
  exact ⟨a, b, g, h, r, αhat, Xhat, hdet, hr, hab, fg, fh, fr, fαhat, fXhat,
    hg, hh, hαhat, hXhat, hXhat_slow, hXhat_infl, hdet_simp, hlc_r1, htc_r1,
    hlc_eq.symm.trans hlc_r1, htc_eq.symm.trans htc_r1⟩

/-- **Unconditional `TrapFree` for 3-letter split Pisot substitutions whenever
`(projSubLau Dsp).det = 0` or `|lcLen (projSubLau Dsp).det| ≠ 1` or `|tcLen (projSubLau Dsp).det| ≠ 1`**
(all `q(0) ≠ 0`, zero unit assumption). -/
theorem no_real_trap_of_p_eq_two_det_extremes {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (hobs : (projSubLau Dsp).det = 0 ∨
      (∀ hdet : (projSubLau Dsp).det ≠ 0,
        |lcLen ell (projSubLau Dsp).det hdet| ≠ 1 ∨ |tcLen ell (projSubLau Dsp).det hdet| ≠ 1)) :
    TrapFree sigma beta ell := by
  intro T trap o ho real
  by_cases hdetM : sigma.mat.det = 0
  · obtain ⟨ψ, ne, -, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
    obtain ⟨-, -, -, -, -, -, -, hdetA_ne, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hlc1, htc1⟩ :=
      primitive_slow_eigenchain_of_p_eq_two_pinned pisot lengths Dsp hpq hq0 hdetM ψ ne perron kill
    rcases hobs with hz | hne
    · exact hdetA_ne hz
    · rcases hne hdetA_ne with h1 | h2
      · exact h1 hlc1
      · exact h2 htc1
  · exact no_real_trap_of_det_ne_zero pisot lengths hdetM T trap o ho real

/-! ### Unified UFD Coprime Preservation (`mu_isRelPrime_of_proj`) for ALL `n`, ALL `k`, ALL `q(0) ≠ 0` -/

/-- **General coprime preservation for finite-index additive group monomorphisms**:
for any injective `φ : L →+ L` on an `AddCommGroup L` with `Finite (L ⧸ φ.range)`,
if `R := AddMonoidAlgebra ℤ L` is a UFD, then the induced Laurent substitution
`μ := AddMonoidAlgebra.mapDomainRingHom ℤ φ` preserves `IsRelPrime`.
The unit case is simply the `Fintype.card (L ⧸ φ.range) = 1` corner. -/
theorem mapDomain_isRelPrime_of_finite_quot {L : Type*} [AddCommGroup L]
    [UniqueFactorizationMonoid (AddMonoidAlgebra ℤ L)]
    (φ : L →+ L) (hφ_inj : Function.Injective φ) (hfin : Finite (L ⧸ φ.range))
    {g h : AddMonoidAlgebra ℤ L} (hcop : IsRelPrime g h) :
    IsRelPrime (AddMonoidAlgebra.mapDomainRingHom ℤ φ g)
      (AddMonoidAlgebra.mapDomainRingHom ℤ φ h) := by
  classical
  let _instFin : Fintype (L ⧸ φ.range) := Fintype.ofFinite (L ⧸ φ.range)
  let R := AddMonoidAlgebra ℤ L
  let μ : R →+* R := AddMonoidAlgebra.mapDomainRingHom ℤ φ
  have hμ_inj : Function.Injective μ := AddMonoidAlgebra.mapDomain_injective hφ_inj
  have hμ_single : ∀ (w : L) (c : ℤ), μ (AddMonoidAlgebra.single w c) = AddMonoidAlgebra.single (φ w) c := by
    intro w c
    change AddMonoidAlgebra.mapDomain φ (AddMonoidAlgebra.single w c) = AddMonoidAlgebra.single (φ w) c
    exact AddMonoidAlgebra.mapDomain_single
  have hexp : ∀ x : R, x = ∑ w ∈ x.coeff.support, AddMonoidAlgebra.single w (x.coeff w) := by
    intro x
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun u => ?_
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ x.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; simp [hbu]
      · intro hm; exact absurd hu hm
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact (Finset.sum_eq_zero fun b hb => by simp [show b ≠ u from fun h => hu (h ▸ hb)]).symm
  let S : Subring R := μ.range
  let eS : R ≃+* S := RingEquiv.ofBijective μ.rangeRestrict
    ⟨fun a b hab => hμ_inj (congrArg Subtype.val hab), μ.rangeRestrict_surjective⟩
  let rep : L ⧸ φ.range → L := Quotient.out
  have hrep_mk : ∀ c : L ⧸ φ.range, QuotientAddGroup.mk (rep c) = c := Quotient.out_eq
  let bFun : (L ⧸ φ.range) → R := fun c => AddMonoidAlgebra.single (rep c) 1
  let coordR : (L ⧸ φ.range) → R → R := fun c x =>
    ∑ v ∈ x.coeff.support.filter (fun v => QuotientAddGroup.mk v = c),
      AddMonoidAlgebra.single (v - rep c) (x.coeff v)
  have hcoord_mem : ∀ c x, coordR c x ∈ S := by
    intro c x
    refine S.sum_mem fun v hv => ?_
    have hmk : QuotientAddGroup.mk v = c := (Finset.mem_filter.mp hv).2
    have hsub : v - rep c ∈ φ.range := by
      rw [← QuotientAddGroup.eq_iff_sub_mem, hmk, hrep_mk]
    obtain ⟨w, hw⟩ := hsub
    exact ⟨AddMonoidAlgebra.single w (x.coeff v), by rw [hμ_single, hw]⟩
  let coord : R → (L ⧸ φ.range → S) := fun x c => ⟨coordR c x, hcoord_mem c x⟩
  have hdecomp : ∀ x : R, ∑ c : L ⧸ φ.range, (coord x c : R) * bFun c = x := by
    intro x
    have h1 : ∀ c, (coord x c : R) * bFun c =
        ∑ v ∈ x.coeff.support.filter (fun v => QuotientAddGroup.mk v = c),
          AddMonoidAlgebra.single v (x.coeff v) := by
      intro c
      change coordR c x * AddMonoidAlgebra.single (rep c) 1 = _
      unfold coordR
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel, mul_one]
    simp_rw [h1]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun v : L => (QuotientAddGroup.mk v : L ⧸ φ.range))
      (fun _ _ => Finset.mem_univ _)]
    exact (hexp x).symm
  have huniq : ∀ (f : L ⧸ φ.range → S),
      (∑ c : L ⧸ φ.range, (f c : R) * bFun c = 0) → f = 0 := by
    intro f hsum
    funext c
    apply Subtype.ext
    obtain ⟨r_c, hr_c⟩ := (f c).2
    have hcoeff_all : ∀ v : L, ((f c : R) * bFun c).coeff (v + rep c) = (f c : R).coeff v := by
      intro v
      conv_lhs => rw [hexp (f c : R)]
      rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hv : v ∈ (f c : R).coeff.support
      · rw [Finset.sum_eq_single v]
        · dsimp only [bFun]
          rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same]
        · intro w _ hwv
          dsimp only [bFun]
          rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          have hne : w + rep c ≠ v + rep c := fun heq => hwv (add_right_cancel heq)
          simp [hne]
        · intro hm; exact absurd hv hm
      · rw [Finsupp.notMem_support_iff.mp hv]
        refine Finset.sum_eq_zero fun w hw => ?_
        dsimp only [bFun]
        rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        have hne : w + rep c ≠ v + rep c := fun heq => hv (add_right_cancel heq ▸ hw)
        simp [hne]
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
    change ((f c : R).coeff v) = (0 : R).coeff v
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hv : v ∈ φ.range
    · have h0 := congrArg (fun x : R => x.coeff (v + rep c)) hsum
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply] at h0
      rw [Finset.sum_eq_single c] at h0
      · rw [hcoeff_all] at h0; exact h0
      · intro c' _ hc'
        obtain ⟨rc', hrc'⟩ := (f c').2
        rw [← hrc', hexp rc', map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hμ_single]
        dsimp only [bFun]
        rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        have hne : φ w + rep c' ≠ v + rep c := by
          intro heq
          have hmk := congrArg (QuotientAddGroup.mk : L → L ⧸ φ.range) heq
          rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
            (QuotientAddGroup.eq_zero_iff (φ w)).mpr (AddMonoidHom.mem_range.mpr ⟨w, rfl⟩),
            (QuotientAddGroup.eq_zero_iff v).mpr hv, zero_add, zero_add,
            hrep_mk, hrep_mk] at hmk
          exact hc' hmk
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    · rw [← hr_c, hexp r_c, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hμ_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hne : φ w ≠ v := fun heq => hv ⟨w, heq⟩
      simp [hne]
  let equivSR : R ≃ₗ[S] (L ⧸ φ.range → S) :=
    LinearEquiv.ofBijective
      ({ toFun := coord
         map_add' := fun x y => by
           have hsum : ∑ c, ((coord (x + y) c - (coord x c + coord y c) : S) : R) * bFun c = 0 := by
             simp only [AddSubgroupClass.coe_sub, Subring.coe_add, sub_mul, add_mul,
               Finset.sum_sub_distrib, Finset.sum_add_distrib, hdecomp, sub_self]
           exact sub_eq_zero.mp (huniq _ hsum)
         map_smul' := fun s x => by
           have hsum : ∑ c, ((coord (s • x) c - s • coord x c : S) : R) * bFun c = 0 := by
             simp only [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib, hdecomp]
             have hmul : ∑ c, ((s • coord x c : S) : R) * bFun c = (s : R) * x := by
               calc ∑ c, ((s • coord x c : S) : R) * bFun c
                   = ∑ c, (s : R) * ((coord x c : R) * bFun c) :=
                     Finset.sum_congr rfl fun c _ => by
                       change ((s : R) * (coord x c : R)) * bFun c = _
                       ring
                 _ = (s : R) * ∑ c, (coord x c : R) * bFun c := (Finset.mul_sum _ _ _).symm
                 _ = (s : R) * x := by rw [hdecomp]
             rw [hmul]
             change (s : R) * x - (s : R) * x = 0
             ring
           exact sub_eq_zero.mp (huniq _ hsum) } : R →ₗ[S] (L ⧸ φ.range → S))
      ⟨fun x y hxy => by
         have hxy' : coord x = coord y := hxy
         rw [← hdecomp x, ← hdecomp y]
         refine Finset.sum_congr rfl fun c _ => ?_
         rw [congrFun hxy' c],
       fun f => ⟨∑ c, (f c : R) * bFun c, by
         have hsum : ∑ c, ((coord (∑ c', (f c' : R) * bFun c') c - f c : S) : R) * bFun c = 0 := by
           simp only [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib, hdecomp, sub_self]
         exact sub_eq_zero.mp (huniq _ hsum)⟩⟩
  let B : Module.Basis (L ⧸ φ.range) S R := Module.Basis.ofEquivFun equivSR
  intro p hpg hph
  obtain ⟨u, hu⟩ := hpg
  obtain ⟨v, hv⟩ := hph
  let mulMat : R → Matrix (L ⧸ φ.range) (L ⧸ φ.range) S :=
    fun a => LinearMap.toMatrix B B (LinearMap.mulLeft S a)
  have hmulMat_mul : ∀ a b : R, mulMat (a * b) = mulMat a * mulMat b := by
    intro a b
    dsimp only [mulMat]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.mulLeft_mul]
  have hmulMat_s : ∀ s : S, mulMat (s : R) = s • (1 : Matrix (L ⧸ φ.range) (L ⧸ φ.range) S) := by
    intro s
    have hlm : LinearMap.mulLeft S (s : R) = s • LinearMap.id := by
      ext x; rfl
    dsimp only [mulMat]
    rw [hlm, map_smul, LinearMap.toMatrix_id]
  let r : ℕ := Fintype.card (L ⧸ φ.range)
  have hdet_p_g : (mulMat p).det ∣ (eS g) ^ r := by
    refine ⟨(mulMat u).det, ?_⟩
    rw [← Matrix.det_mul, ← hmulMat_mul, ← hu]
    have hgs : μ g = (eS g : R) := rfl
    rw [hgs, hmulMat_s, Matrix.det_smul, Matrix.det_one, mul_one]
  have hdet_p_h : (mulMat p).det ∣ (eS h) ^ r := by
    refine ⟨(mulMat v).det, ?_⟩
    rw [← Matrix.det_mul, ← hmulMat_mul, ← hv]
    have hhs : μ h = (eS h : R) := rfl
    rw [hhs, hmulMat_s, Matrix.det_smul, Matrix.det_one, mul_one]
  let Np : R := eS.symm (mulMat p).det
  have hNp_g : Np ∣ g ^ r := by
    obtain ⟨w, hw⟩ := hdet_p_g
    refine ⟨eS.symm w, ?_⟩
    have := congrArg eS.symm hw
    simpa [Np, map_pow, map_mul] using this
  have hNp_h : Np ∣ h ^ r := by
    obtain ⟨w, hw⟩ := hdet_p_h
    refine ⟨eS.symm w, ?_⟩
    have := congrArg eS.symm hw
    simpa [Np, map_pow, map_mul] using this
  have hcop_pow : IsRelPrime (g ^ r) (h ^ r) := (hcop.pow_left (m := r)).pow_right (n := r)
  have hNp_unit : IsUnit Np := hcop_pow hNp_g hNp_h
  have hdet_unit : IsUnit (mulMat p).det := by
    have : (mulMat p).det = eS Np := (eS.apply_symm_apply _).symm
    rw [this]; exact hNp_unit.map eS
  obtain ⟨dInv, hdInv⟩ := hdet_unit.exists_right_inv
  let invM : Matrix (L ⧸ φ.range) (L ⧸ φ.range) S := dInv • (mulMat p).adjugate
  have hmul_inv : mulMat p * invM = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm dInv, hdInv, one_smul]
  let q : R := B.equivFun.symm (invM *ᵥ B.equivFun 1)
  have hpq_one : p * q = 1 := by
    apply B.equivFun.injective
    have h1 : B.equivFun (p * q) = mulMat p *ᵥ B.equivFun q := by
      simpa [mulMat] using (LinearMap.toMatrix_mulVec_repr B B (LinearMap.mulLeft S p) q).symm
    have hq_repr : B.equivFun q = invM *ᵥ B.equivFun 1 := B.equivFun.apply_symm_apply _
    rw [h1, hq_repr, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  exact isUnit_iff_exists_inv.mpr ⟨q, hpq_one⟩

/-- **Unified coprime preservation on `Dsp.projLau.range` for ALL `n`, ALL `k`, ALL `q(0) ≠ 0`**:
`mu sigma 1` restricted to the UFD `Dsp.projLau.range` preserves `IsRelPrime` with zero unit
assumption on `q(0)`. -/
theorem mu_isRelPrime_of_proj (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0) :
    let R := Dsp.projLau.range
    let muR : R →+* R := (mu sigma 1).restrict R R fun x ⟨y, hy⟩ =>
      ⟨mu sigma 1 x, Dsp.projLau_fix_mu (by rw [← hy, projLau_idem]) 1⟩
    ∀ g h : R, IsRelPrime g h → IsRelPrime (muR g) (muR h) := by
  classical
  intro R muR g h hcop
  let L : Submodule ℤ (Fin n → ℤ) := LinearMap.range Dsp.P.mulVecLin
  have hmem_L : ∀ v : Fin n → ℤ, v ∈ L ↔ Dsp.P *ᵥ v = v := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩
      change Dsp.P *ᵥ (Dsp.P *ᵥ w) = Dsp.P *ᵥ w
      rw [Matrix.mulVec_mulVec, Dsp.idem]
    · intro hv; exact ⟨v, hv⟩
  obtain ⟨d, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  let eL : L ≃+ (Fin d → ℤ) := bL.equivFun.toAddEquiv
  let eAlgL : AddMonoidAlgebra ℤ L ≃+* AddMonoidAlgebra ℤ (Fin d → ℤ) :=
    AddMonoidAlgebra.mapDomainRingEquiv ℤ eL
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ L) :=
    MulEquiv.uniqueFactorizationMonoid eAlgL.symm.toMulEquiv (ufd_addMonoidAlgebra_fin_int d)
  let ιL : AddMonoidAlgebra ℤ L →+* Lau n :=
    AddMonoidAlgebra.mapDomainRingHom ℤ L.subtype.toAddMonoidHom
  have hιL_single : ∀ (w : L) (c : ℤ), ιL (AddMonoidAlgebra.single w c) = AddMonoidAlgebra.single w.1 c := by
    intro w c
    change AddMonoidAlgebra.mapDomain L.subtype.toAddMonoidHom (AddMonoidAlgebra.single w c) = _
    exact AddMonoidAlgebra.mapDomain_single
  have hexpL : ∀ f : AddMonoidAlgebra ℤ L,
      f = ∑ w ∈ f.coeff.support, AddMonoidAlgebra.single w (f.coeff w) := by
    intro f
    apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
    by_cases hv : v ∈ f.coeff.support
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbu; simp [hbu]
      · intro hm; exact absurd hv hm
    · rw [Finsupp.notMem_support_iff.mp hv]
      exact (Finset.sum_eq_zero fun b hb => by simp [show b ≠ v from fun h => hv (h ▸ hb)]).symm
  have hιL_mem : ∀ f : AddMonoidAlgebra ℤ L, ιL f ∈ R := by
    intro f
    refine ⟨ιL f, ?_⟩
    conv_lhs => rw [hexpL f]
    conv_rhs => rw [hexpL f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hιL_single, SplitData.projLau_single, (hmem_L w.1).mp w.2]
  let eRL : AddMonoidAlgebra ℤ L ≃+* R :=
    RingEquiv.ofBijective (ιL.codRestrict R hιL_mem)
      ⟨fun f₁ f₂ h => AddMonoidAlgebra.mapDomain_injective Subtype.val_injective (congrArg Subtype.val h),
       fun f => by
         have hfix : Dsp.projLau f.1 = f.1 := by obtain ⟨y, hy⟩ := f.2; rw [← hy, projLau_idem]
         have hmem_s : ∀ v ∈ f.1.coeff.support, v ∈ L := fun v hv =>
           (hmem_L v).mpr (Dsp.projLau_support (by rw [hfix]; exact Finsupp.mem_support_iff.mp hv))
         refine ⟨∑ v ∈ f.1.coeff.support,
             if hv : v ∈ L then AddMonoidAlgebra.single ⟨v, hv⟩ (f.1.coeff v) else 0, Subtype.ext ?_⟩
         change ιL _ = f.1
         rw [map_sum]
         conv_rhs => rw [expand f.1]
         refine Finset.sum_congr rfl fun v hv => ?_
         simp [hmem_s v hv, hιL_single]⟩
  let φ : L →+ L :=
    { toFun := fun v => ⟨sigma.mat *ᵥ v.1, (hmem_L _).mpr (by
        rw [Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec, (hmem_L v.1).mp v.2])⟩
      map_zero' := Subtype.ext (Matrix.mulVec_zero sigma.mat)
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add sigma.mat u.1 v.1) }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    apply Subtype.ext
    have hM : sigma.mat *ᵥ u.1 = sigma.mat *ᵥ v.1 := congrArg Subtype.val huv
    have hlen : observedLength ell u.1 = observedLength ell v.1 := by
      have h1 := congrArg (observedLength ell) hM
      rw [← pow_one sigma.mat, ell_pow_hom lengths 1, ell_pow_hom lengths 1, pow_one] at h1
      exact mul_left_cancel₀ hb.ne' h1
    exact Dsp.ell_inj_on_proj hb nil lengths ((hmem_L u.1).mp u.2) ((hmem_L v.1).mp v.2) hlen
  have hP_aeval : ∀ r : ℤ[X], Dsp.P * aeval sigma.mat r = aeval sigma.mat r * Dsp.P := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, mul_add, add_mul, ih₁, ih₂]
    | monomial m c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      refine congrArg (c • ·) ?_
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, Dsp.comm, ← mul_assoc]
  have hq0_mem : ∀ v : L, q.coeff 0 • v ∈ φ.range := by
    intro v
    let Bmat := aeval sigma.mat (-q.divX) * Dsp.P
    have hB_mem : Bmat *ᵥ v.1 ∈ L := (hmem_L _).mpr (by
      change Dsp.P *ᵥ ((aeval sigma.mat (-q.divX) * Dsp.P) *ᵥ v.1) = _
      rw [Matrix.mulVec_mulVec, ← mul_assoc, hP_aeval, mul_assoc, Dsp.idem])
    refine ⟨⟨Bmat *ᵥ v.1, hB_mem⟩, Subtype.ext ?_⟩
    change sigma.mat *ᵥ (Bmat *ᵥ v.1) = q.coeff 0 • v.1
    rw [Matrix.mulVec_mulVec, ← (Dsp.q0_peaks hpq hq0).2.1, Matrix.smul_mulVec,
      (hmem_L v.1).mp v.2]
  have hfin : Finite (L ⧸ φ.range) := by
    let N : ℕ := (q.coeff 0).natAbs
    have hNpos : 0 < N := Int.natAbs_pos.mpr hq0
    have : NeZero N := ⟨hNpos.ne'⟩
    let psi : (Fin d → ZMod N) → L ⧸ φ.range :=
      fun x => QuotientAddGroup.mk (eL.symm (fun i => ((x i).val : ℤ)))
    have hsurj : Function.Surjective psi := by
      intro c
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
      let w : Fin d → ℤ := eL v
      refine ⟨fun i => (w i : ZMod N), ?_⟩
      change QuotientAddGroup.mk (eL.symm (fun i => (((w i : ZMod N).val : ℤ)))) =
        QuotientAddGroup.mk v
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have hdiv : ∀ i : Fin d, q.coeff 0 ∣ ((w i : ZMod N).val : ℤ) - w i := by
        intro i
        have hmod : ((w i : ZMod N).val : ℤ) ≡ w i [ZMOD (N : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
        dsimp only [N] at ht
        rcases Int.natAbs_eq (q.coeff 0) with hq | hq
        · exact ⟨t, by rw [ht, ← hq]⟩
        · have hneg : ((q.coeff 0).natAbs : ℤ) = -(q.coeff 0) := by omega
          exact ⟨-t, by rw [ht, hneg]; ring⟩
      choose t ht using hdiv
      have hsub_eq : eL.symm (fun i => (((w i : ZMod N).val : ℤ))) - v =
          q.coeff 0 • eL.symm t := by
        apply eL.injective
        rw [map_sub, map_zsmul, eL.apply_symm_apply, eL.apply_symm_apply]
        funext i
        exact ht i
      rw [hsub_eq]; exact hq0_mem _
    exact Finite.of_surjective psi hsurj
  have hcomm : ∀ f : AddMonoidAlgebra ℤ L,
      eRL (AddMonoidAlgebra.mapDomainRingHom ℤ φ f) = muR (eRL f) := by
    intro f
    conv_lhs => rw [hexpL f]
    conv_rhs => rw [hexpL f]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun w _ => Subtype.ext ?_
    change ιL ((AddMonoidAlgebra.mapDomainRingHom ℤ φ) (AddMonoidAlgebra.single w (f.coeff w))) =
      mu sigma 1 (ιL (AddMonoidAlgebra.single w (f.coeff w)))
    have h1 : (AddMonoidAlgebra.mapDomainRingHom ℤ φ) (AddMonoidAlgebra.single w (f.coeff w)) =
        AddMonoidAlgebra.single (φ w) (f.coeff w) := AddMonoidAlgebra.mapDomain_single
    rw [h1, hιL_single, hιL_single, mu_single, pow_one]
    rfl
  have hcopL : IsRelPrime (eRL.symm g) (eRL.symm h) := by
    intro p hp1 hp2
    have h1 : eRL p ∣ g := by
      obtain ⟨u, hu⟩ := hp1
      refine ⟨eRL u, ?_⟩
      have := congrArg eRL hu
      simpa [map_mul] using this
    have h2 : eRL p ∣ h := by
      obtain ⟨u, hu⟩ := hp2
      refine ⟨eRL u, ?_⟩
      have := congrArg eRL hu
      simpa [map_mul] using this
    have hu : IsUnit (eRL p) := hcop h1 h2
    have := hu.map eRL.symm
    simpa using this
  have hcop_muL := mapDomain_isRelPrime_of_finite_quot φ hφ_inj hfin hcopL
  intro p hp1 hp2
  have h1 : eRL.symm p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ φ (eRL.symm g) := by
    obtain ⟨u, hu⟩ := hp1
    refine ⟨eRL.symm u, ?_⟩
    have := congrArg eRL.symm hu
    have hmg : eRL.symm (muR g) = AddMonoidAlgebra.mapDomainRingHom ℤ φ (eRL.symm g) := by
      apply eRL.injective; rw [eRL.apply_symm_apply, hcomm, eRL.apply_symm_apply]
    simpa [hmg, map_mul] using this
  have h2 : eRL.symm p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ φ (eRL.symm h) := by
    obtain ⟨u, hu⟩ := hp2
    refine ⟨eRL.symm u, ?_⟩
    have := congrArg eRL.symm hu
    have hmh : eRL.symm (muR h) = AddMonoidAlgebra.mapDomainRingHom ℤ φ (eRL.symm h) := by
      apply eRL.injective; rw [eRL.apply_symm_apply, hcomm, eRL.apply_symm_apply]
    simpa [hmh, map_mul] using this
  have hu : IsUnit (eRL.symm p) := hcop_muL h1 h2
  have := hu.map eRL
  simpa using this

/-! ### Unified Mahler Linearization & Multi-Direction Confinement (`mahler_linear_of_proj`) -/

/-- **Abstract UFD Mahler linearization (unified across all `q(0) ≠ 0`)**:
in any UFD `R` with an injective `IsRelPrime`-preserving endomorphism `muR`, every degree-2 Mahler
relation `f₀ g μg + f₁ h μg + f₂ h μh = 0` with `g, h, f₀, f₂ ≠ 0` factors into coprime `(P, Q)`,
`P = D A`, `μQ = D B`, `f₀ = A f₀'`, `f₂ = B f₂'` satisfying the linear three-term relation
`f₀' Q + f₁ D + f₂' (μA) (μD) = 0`. -/
theorem mahler_linear_of_ufd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (muR : R →+* R) (hmu_inj : ∀ x : R, x ≠ 0 → muR x ≠ 0)
    (hmu_cop : ∀ g h : R, IsRelPrime g h → IsRelPrime (muR g) (muR h))
    {g h f₀ f₁ f₂ : R} (hg : g ≠ 0) (hh : h ≠ 0) (hf₀ : f₀ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hrel : f₀ * g * muR g + f₁ * h * muR g + f₂ * h * muR h = 0) :
    ∃ (d₀ P Q D A B f₀' f₂' : R),
      d₀ ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ D ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ f₀' ≠ 0 ∧ f₂' ≠ 0 ∧
      IsRelPrime P Q ∧ IsRelPrime A B ∧
      h = d₀ * P ∧ g = d₀ * Q ∧
      P = D * A ∧ muR Q = D * B ∧
      f₀ = A * f₀' ∧ f₂ = B * f₂' ∧
      f₀' * Q + f₁ * D + f₂' * muR A * muR D = 0 := by
  classical
  let _instNorm : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let _instGCD : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let d₀ := gcd h g
  have hd₀ : d₀ ≠ 0 := fun h0 => hg (by
    obtain ⟨u, hu⟩ := gcd_dvd_right h g; rw [hu, show gcd h g = 0 from h0, zero_mul])
  obtain ⟨P, hP⟩ : d₀ ∣ h := gcd_dvd_left h g
  obtain ⟨Q, hQ⟩ : d₀ ∣ g := gcd_dvd_right h g
  have hP_ne : P ≠ 0 := fun h0 => hh (by rw [hP, h0, mul_zero])
  have hQ_ne : Q ≠ 0 := fun h0 => hg (by rw [hQ, h0, mul_zero])
  have hcopPQ : IsRelPrime P Q := by
    intro p hpP hpQ
    have hpd : d₀ * p ∣ d₀ := by
      refine dvd_gcd ?_ ?_
      · obtain ⟨u, hu⟩ := hpP; exact ⟨u, by rw [hP, hu]; ring⟩
      · obtain ⟨u, hu⟩ := hpQ; exact ⟨u, by rw [hQ, hu]; ring⟩
    obtain ⟨u, hu⟩ := hpd
    have h1 : d₀ * (p * u) = d₀ * 1 := by linear_combination -hu
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hd₀ h1⟩
  have hrelPQ : f₀ * Q * muR Q + f₁ * P * muR Q + f₂ * P * muR P = 0 := by
    have h1 : (d₀ * muR d₀) * (f₀ * Q * muR Q + f₁ * P * muR Q + f₂ * P * muR P) = 0 := by
      have hm1 : muR h = muR d₀ * muR P := by rw [hP, map_mul]
      have hm2 : muR g = muR d₀ * muR Q := by rw [hQ, map_mul]
      linear_combination hrel - (f₀ * g) * hm2 - (f₁ * h) * hm2 - (f₂ * h) * hm1 -
        (f₀ * muR d₀ * muR Q) * hQ - (f₁ * muR d₀ * muR Q + f₂ * muR d₀ * muR P) * hP
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hd₀ (hmu_inj d₀ hd₀))
  have hcop_mu : IsRelPrime (muR P) (muR Q) := hmu_cop P Q hcopPQ
  let D := gcd P (muR Q)
  have hD_ne : D ≠ 0 := fun h0 => hP_ne (by
    obtain ⟨u, hu⟩ := gcd_dvd_left P (muR Q); rw [hu, show gcd P (muR Q) = 0 from h0, zero_mul])
  obtain ⟨A, hA⟩ : D ∣ P := gcd_dvd_left P (muR Q)
  obtain ⟨B, hB⟩ : D ∣ muR Q := gcd_dvd_right P (muR Q)
  have hA_ne : A ≠ 0 := fun h0 => hP_ne (by rw [hA, h0, mul_zero])
  have hB_ne : B ≠ 0 := fun h0 => hmu_inj Q hQ_ne (by rw [hB, h0, mul_zero])
  have hcopAB : IsRelPrime A B := by
    intro p hpA hpB
    have hpd : D * p ∣ D := by
      refine dvd_gcd ?_ ?_
      · obtain ⟨u, hu⟩ := hpA; exact ⟨u, by rw [hA, hu]; ring⟩
      · obtain ⟨u, hu⟩ := hpB; exact ⟨u, by rw [hB, hu]; ring⟩
    obtain ⟨u, hu⟩ := hpd
    have h1 : D * (p * u) = D * 1 := by linear_combination -hu
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hD_ne h1⟩
  have hrel_D : f₀ * Q * B + f₁ * D * A * B + f₂ * A * muR P = 0 := by
    have h1 : D * (f₀ * Q * B + f₁ * D * A * B + f₂ * A * muR P) = 0 := by
      linear_combination hrelPQ - (f₀ * Q + f₁ * P) * hB - (f₁ * D * B + f₂ * muR P) * hA
    exact (mul_eq_zero.mp h1).resolve_left hD_ne
  have hA_cop_Q : IsRelPrime A Q := fun p hpA hpQ =>
    hcopPQ (dvd_trans hpA ⟨D, by rw [hA, mul_comm]⟩) hpQ
  have hA_dvd_f₀ : A ∣ f₀ := by
    have hdvd : A ∣ f₀ * (Q * B) := ⟨-(f₁ * D * B + f₂ * muR P), by linear_combination hrel_D⟩
    exact (hA_cop_Q.mul_right hcopAB).dvd_of_dvd_mul_right hdvd
  obtain ⟨f₀', hf₀'⟩ := hA_dvd_f₀
  have hf₀'_ne : f₀' ≠ 0 := fun h0 => hf₀ (by rw [hf₀', h0, mul_zero])
  have hB_cop_muP : IsRelPrime B (muR P) := fun p hpB hpP =>
    hcop_mu hpP (dvd_trans hpB ⟨D, by rw [hB, mul_comm]⟩)
  have hB_dvd_f₂ : B ∣ f₂ := by
    have hdvd : B ∣ f₂ * (A * muR P) := ⟨-(f₀ * Q + f₁ * D * A), by linear_combination hrel_D⟩
    exact (hcopAB.symm.mul_right hB_cop_muP).dvd_of_dvd_mul_right hdvd
  obtain ⟨f₂', hf₂'⟩ := hB_dvd_f₂
  have hf₂'_ne : f₂' ≠ 0 := fun h0 => hf₂ (by rw [hf₂', h0, mul_zero])
  have hlin : f₀' * Q + f₁ * D + f₂' * muR A * muR D = 0 := by
    have h1 : (A * B) * (f₀' * Q + f₁ * D + f₂' * muR A * muR D) = 0 := by
      have hmP : muR P = muR D * muR A := by rw [hA, map_mul]
      linear_combination hrel_D - (Q * B) * hf₀' - (A * muR P) * hf₂' - (B * f₂' * A) * hmP
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hA_ne hB_ne)
  exact ⟨d₀, P, Q, D, A, B, f₀', f₂', hd₀, hP_ne, hQ_ne, hD_ne, hA_ne, hB_ne, hf₀'_ne, hf₂'_ne,
    hcopPQ, hcopAB, hP, hQ, hA, hB, hf₀', hf₂', hlin⟩

/-- **Unconditional Mahler linearization & multi-direction convex-hull bound for ALL `n`,
ALL `k`, ALL `q(0) ≠ 0`** (single unified pipeline; `q(0)² = 1` is simply the
`Fintype.card (L ⧸ M L) = 1` corner). -/
theorem mahler_linear_of_proj (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0)
    {g h f₀ f₁ f₂ : Lau n}
    (fg : Dsp.projLau g = g) (fh : Dsp.projLau h = h)
    (ff₀ : Dsp.projLau f₀ = f₀) (ff₁ : Dsp.projLau f₁ = f₁) (ff₂ : Dsp.projLau f₂ = f₂)
    (hg : g ≠ 0) (hh : h ≠ 0) (hf₀ : f₀ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hrel : f₀ * g * mu sigma 1 g + f₁ * h * mu sigma 1 g + f₂ * h * mu sigma 1 h = 0) :
    ∃ (d₀ P Q D A B f₀' f₂' : Lau n),
      Dsp.projLau d₀ = d₀ ∧ Dsp.projLau P = P ∧ Dsp.projLau Q = Q ∧ Dsp.projLau D = D ∧
      Dsp.projLau A = A ∧ Dsp.projLau B = B ∧ Dsp.projLau f₀' = f₀' ∧ Dsp.projLau f₂' = f₂' ∧
      d₀ ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ D ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ f₀' ≠ 0 ∧ f₂' ≠ 0 ∧
      h = d₀ * P ∧ g = d₀ * Q ∧
      P = D * A ∧ mu sigma 1 Q = D * B ∧ f₀ = A * f₀' ∧ f₂ = B * f₂' ∧
      f₀' * Q + f₁ * D + f₂' * mu sigma 1 A * mu sigma 1 D = 0 ∧
      (∀ (phi : (Fin n → ℤ) → ℝ)
        (h1 : f₀' * Q ≠ 0) (h2 : f₁ * D ≠ 0) (h3 : f₂' * mu sigma 1 A * mu sigma 1 D ≠ 0),
        topVal phi (f₂' * mu sigma 1 A * mu sigma 1 D) h3 ≤
          max (topVal phi (f₀' * Q) h1) (topVal phi (f₁ * D) h2)) := by
  classical
  have hb := zero_lt_one.trans expands
  let R := Dsp.projLau.range
  have : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let toR : ∀ x : Lau n, Dsp.projLau x = x → R := fun x hx => ⟨x, ⟨x, hx⟩⟩
  let muR : R →+* R := (mu sigma 1).restrict R R fun x ⟨y, hy⟩ =>
    ⟨mu sigma 1 x, Dsp.projLau_fix_mu (by rw [← hy, projLau_idem]) 1⟩
  have hmu_inj : ∀ x : R, x ≠ 0 → muR x ≠ 0 := by
    intro x hx h0
    have hfix : Dsp.projLau x.1 = x.1 := by obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
    exact Dsp.mu_one_ne_zero hb nil lengths hfix (fun h => hx (Subtype.ext h)) (congrArg Subtype.val h0)
  have hmu_cop : ∀ u v : R, IsRelPrime u v → IsRelPrime (muR u) (muR v) :=
    mu_isRelPrime_of_proj hb nil lengths Dsp hpq hq0
  let gR := toR g fg; let hR := toR h fh
  let f₀R := toR f₀ ff₀; let f₁R := toR f₁ ff₁; let f₂R := toR f₂ ff₂
  have hrelR : f₀R * gR * muR gR + f₁R * hR * muR gR + f₂R * hR * muR hR = 0 :=
    Subtype.ext hrel
  obtain ⟨d₀R, PR, QR, DR, AR, BR, f₀'R, f₂'R,
    hd₀R, hPR, hQR, hDR, hAR, hBR, hf₀'R, hf₂'R,
    -, -, hhR, hgR, hPA, hQB, hf₀A, hf₂B, hlinR⟩ :=
    mahler_linear_of_ufd muR hmu_inj hmu_cop
      (fun h0 => hg (congrArg Subtype.val h0)) (fun h0 => hh (congrArg Subtype.val h0))
      (fun h0 => hf₀ (congrArg Subtype.val h0)) (fun h0 => hf₂ (congrArg Subtype.val h0)) hrelR
  have hfixR : ∀ x : R, Dsp.projLau x.1 = x.1 := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  have hneR : ∀ x : R, x ≠ 0 → x.1 ≠ 0 := fun x hx h0 => hx (Subtype.ext h0)
  have hlin : f₀'R.1 * QR.1 + f₁ * DR.1 + f₂'R.1 * mu sigma 1 AR.1 * mu sigma 1 DR.1 = 0 := by
    have h := congrArg Subtype.val hlinR
    simpa [f₁R, toR, muR, mul_assoc] using h
  refine ⟨d₀R.1, PR.1, QR.1, DR.1, AR.1, BR.1, f₀'R.1, f₂'R.1,
    hfixR d₀R, hfixR PR, hfixR QR, hfixR DR, hfixR AR, hfixR BR, hfixR f₀'R, hfixR f₂'R,
    hneR d₀R hd₀R, hneR PR hPR, hneR QR hQR, hneR DR hDR, hneR AR hAR, hneR BR hBR,
    hneR f₀'R hf₀'R, hneR f₂'R hf₂'R,
    congrArg Subtype.val hhR, congrArg Subtype.val hgR,
    congrArg Subtype.val hPA, congrArg Subtype.val hQB,
    congrArg Subtype.val hf₀A, congrArg Subtype.val hf₂B, hlin,
    fun phi h1 h2 h3 => topVal_three_sum_le phi h1 h2 h3 hlin⟩

/-! ### Exact Arithmetic Pin & Dichotomy on `r` and `Xhat` -/

/-- The 0th Taylor coefficient (augmentation) of `(chain w D) i` is the letter count `ab w i`. -/
theorem taylorCoeff_zero_chain (ell : Fin n → ℝ) (w : List (Fin n)) (D : Fin n → ℤ) (i : Fin n) :
    taylorCoeff ell 0 ((chain w D) i) = (ab w i : ℝ) := by
  induction w generalizing D with
  | nil => simp [chain, ab_nil, taylorCoeff, ev_zero]
  | cons a u ih =>
    simp only [chain, Pi.add_apply, taylorCoeff_add, ih, ab_cons, Pi.add_apply, Int.cast_add]
    refine congrArg (· + _) ?_
    by_cases hia : i = a
    · subst hia
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rw [mon, taylorCoeff_single]; simp
    · rw [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hia, taylorCoeff_zero_fun]; simp

/-- The 0th Taylor coefficient (augmentation) of `projSubLau Dsp i j` is `sigma.mat i j`. -/
theorem taylorCoeff_zero_projSubLau (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (Dsp : SplitData sigma) (i j : Fin n) :
    taylorCoeff ell 0 (projSubLau Dsp i j) = (sigma.mat i j : ℝ) := by
  unfold projSubLau subLau
  rw [taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_chain]
  simp [ab, Subst.mat, Subst.iter]

/-- Leading Taylor coefficient propagation through `Dsp.projChain (infl sigma 1 X)`. -/
theorem taylorCoeff_projChain_infl_one (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) {X : Fin n → Lau n} (fX : ∀ j, Dsp.projLau (X j) = X j)
    (k : ℕ) (hlo : ∀ j, ∀ t < k, taylorCoeff ell t (X j) = 0) :
    (∀ i, ∀ t < k, taylorCoeff ell t (Dsp.projChain (infl sigma 1 X) i) = 0) ∧
    (∀ i, taylorCoeff ell k (Dsp.projChain (infl sigma 1 X) i) =
      beta ^ k * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ (fun j => taylorCoeff ell k (X j))) i) := by
  have hmat : ∀ i, Dsp.projChain (infl sigma 1 X) i =
      ∑ j, projSubLau Dsp i j * mu sigma 1 (X j) := by
    intro i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG X i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SplitData.projChain, fX]
  constructor
  · intro i t ht
    rw [hmat i, taylorCoeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [taylorCoeff_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [taylorCoeff_mu_one lengths, hlo j (t - s) (by omega), mul_zero, mul_zero]
  · intro i
    rw [hmat i, taylorCoeff_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorCoeff_mul, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, taylorCoeff_zero_projSubLau lengths hb Dsp, taylorCoeff_mu_one lengths]
      ring
    · intro s hs hs0
      have hslt : s < k + 1 := Finset.mem_range.mp hs
      have hpos : 0 < s := Nat.pos_of_ne_zero hs0
      rw [taylorCoeff_mu_one lengths, hlo j (k - s) (by omega), mul_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

/-- A monic quadratic Pisot polynomial with nonzero constant term is irreducible over `ℤ`. -/
theorem irreducible_of_pisot_deg_two {q : ℤ[X]} {beta : ℝ}
    (hqP : IsPisotPoly q beta) (hdeg : q.natDegree = 2) (hq0 : q.coeff 0 ≠ 0) :
    Irreducible q := by
  have hmon : q.Monic := hqP.1
  have hne : q ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h => hne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne (by rw [hab, h, mul_zero])
    have hdeg_add : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab]; exact hmon.leadingCoeff
    have hau : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
    have hbu : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, (mul_comm b.leadingCoeff a.leadingCoeff).trans hlc⟩
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
      have : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha_deg]
      rw [this]; exact hau.map Polynomial.C
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
        have : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb_deg]
        rw [this]; exact hbu.map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hb1 : b.natDegree = 1 := by omega
        have hroot_lin (p : ℤ[X]) (hp1 : p.natDegree = 1) (hpu : IsUnit p.leadingCoeff) :
            ∃ r : ℤ, (p.map (Int.castRingHom ℂ)).IsRoot (r : ℂ) := by
          have hp_sum : p = C (p.coeff 0) + C p.leadingCoeff * X := by
            conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hp1]
            rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
              Polynomial.leadingCoeff, hp1]
          rcases Int.isUnit_iff.mp hpu with hu | hu
          · refine ⟨-p.coeff 0, ?_⟩
            rw [hp_sum, hu]; simp [Polynomial.IsRoot]
          · refine ⟨p.coeff 0, ?_⟩
            rw [hp_sum, hu]; simp [Polynomial.IsRoot]
        obtain ⟨r₁, hr₁⟩ := hroot_lin a ha1 hau
        obtain ⟨r₂, hr₂⟩ := hroot_lin b hb1 hbu
        have hqC : q.map (Int.castRingHom ℂ) = a.map (Int.castRingHom ℂ) * b.map (Int.castRingHom ℂ) := by
          rw [hab, Polynomial.map_mul]
        have hr₁q : (q.map (Int.castRingHom ℂ)).IsRoot (r₁ : ℂ) := by
          rw [hqC, Polynomial.IsRoot, Polynomial.eval_mul, hr₁, zero_mul]
        have hr₂q : (q.map (Int.castRingHom ℂ)).IsRoot (r₂ : ℂ) := by
          rw [hqC, Polynomial.IsRoot, Polynomial.eval_mul, hr₂, mul_zero]
        have hr_ne0 (r : ℤ) (hr : (q.map (Int.castRingHom ℂ)).IsRoot (r : ℂ)) : r ≠ 0 := by
          rintro rfl
          rw [Polynomial.IsRoot, Int.cast_zero, ← Polynomial.coeff_zero_eq_eval_zero,
            Polynomial.coeff_map, eq_intCast] at hr
          exact hq0 (Int.cast_eq_zero.mp hr)
        have hr_eq_beta (r : ℤ) (hr : (q.map (Int.castRingHom ℂ)).IsRoot (r : ℂ)) : (r : ℂ) = (beta : ℂ) := by
          by_contra hne_b
          have hlt := hqP.2.2.2 (r : ℂ) ((Polynomial.mem_roots (hmon.map (Int.castRingHom ℂ)).ne_zero).mpr hr) hne_b
          have hge1 : (1 : ℝ) ≤ ‖(r : ℂ)‖ := by
            rw [Complex.norm_intCast]
            exact_mod_cast Int.one_le_abs (hr_ne0 r hr)
          linarith
        have hb1_eq : (r₁ : ℂ) = (beta : ℂ) := hr_eq_beta r₁ hr₁q
        have hb2_eq : (r₂ : ℂ) = (beta : ℂ) := hr_eq_beta r₂ hr₂q
        have ha_dvd : (X - C (beta : ℂ)) ∣ a.map (Int.castRingHom ℂ) :=
          Polynomial.dvd_iff_isRoot.mpr (hb1_eq ▸ hr₁)
        have hb_dvd : (X - C (beta : ℂ)) ∣ b.map (Int.castRingHom ℂ) :=
          Polynomial.dvd_iff_isRoot.mpr (hb2_eq ▸ hr₂)
        have hsq : (X - C (beta : ℂ)) ^ 2 ∣ q.map (Int.castRingHom ℂ) := by
          rw [sq, hqC]; exact mul_dvd_mul ha_dvd hb_dvd
        have hmult : 2 ≤ (q.map (Int.castRingHom ℂ)).rootMultiplicity (beta : ℂ) :=
          (Polynomial.le_rootMultiplicity_iff (hmon.map (Int.castRingHom ℂ)).ne_zero).mpr hsq
        have hsimple := hqP.2.2.1
        omega

/-- **Exact arithmetic pin on `r` and `Xhat` for `p = 2, k = 1, deg q = 2`** (all `q(0) ≠ 0`). -/
theorem ordEll_r_zero_and_ev_eq_q0_of_eigenchain {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {r : Lau 3} {Xhat : Fin 3 → Lau 3} (fr : Dsp.projLau r = r)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i) (hr : r ≠ 0)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    (kX : ℕ) (hlo : ∀ j, ∀ t < kX, taylorCoeff ell t (Xhat j) = 0)
    (hMv : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ (fun j => taylorCoeff ell kX (Xhat j)) ≠ 0) :
    ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fr hr = 0 ∧
    kX = 1 ∧
    taylorCoeff ell 0 r = (q.coeff 0 : ℝ) ∧
    (∀ i, taylorCoeff ell 0 (Xhat i) = 0) ∧
    moment ell Xhat ≠ 0 ∧
    (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Xhat =
      ((q.coeff 0 : ℝ) / beta) • moment ell Xhat := by
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have nil := ghostsDie_of_pisot pisot lengths
  have hqne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have hdeg_q : q.natDegree = 2 := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_mul X_ne_zero hqne, natDegree_X] at h
    omega
  have hqP : IsPisotPoly q beta := by
    have hmon : q.Monic := by
      have hm := Matrix.charpoly_monic sigma.mat
      rw [hpq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hm
      exact hm
    have hX_ne_b : (beta : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hCeq : sigma.mat.charpoly.map (Int.castRingHom ℂ) = X * q.map (Int.castRingHom ℂ) := by
      rw [hpq, Polynomial.map_mul, Polynomial.map_X]
    refine ⟨hmon, expands, ?_, ?_⟩
    · have h1 := pisot.2.2.1
      have hrmX : (X : ℂ[X]).rootMultiplicity (beta : ℂ) = 0 := by
        rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.rootMultiplicity_X_sub_C,
          if_neg hX_ne_b]
      rw [hCeq, Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        hrmX, zero_add] at h1
      exact h1
    · intro z hz hzb
      refine pisot.2.2.2 z ?_ hzb
      rw [hCeq, Polynomial.mem_roots (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        Polynomial.IsRoot, Polynomial.eval_mul,
        (Polynomial.mem_roots (hmon.map _).ne_zero).mp hz, mul_zero]
  have hq_irr : Irreducible q := irreducible_of_pisot_deg_two hqP hdeg_q hq0
  let vX : Fin 3 → ℝ := fun j => taylorCoeff ell kX (Xhat j)
  have hvX_ne : vX ≠ 0 := fun h0 => hMv (by change _ *ᵥ vX = 0; rw [h0, Matrix.mulVec_zero])
  have hlhs := (taylorCoeff_projChain_infl_one lengths hb Dsp hQ MG fXhat kX hlo).2
  have hrhs : ∀ i, taylorCoeff ell kX ((r • Xhat) i) = taylorCoeff ell 0 r * vX i := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [taylorCoeff_mul, Finset.sum_eq_single 0]
    · simp [vX]
    · intro s hs hs0
      have hslt : s < kX + 1 := Finset.mem_range.mp hs
      rw [hlo i (kX - s) (by omega), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos kX)) h0
  have heig_v : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ vX =
      (taylorCoeff ell 0 r / beta ^ kX) • vX := by
    funext i
    have h1 := congrArg (taylorCoeff ell kX) (congrFun heig i)
    rw [hlhs i, hrhs i] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbk : beta ^ kX ≠ 0 := pow_ne_zero kX hb.ne'
    field_simp [hbk]
    linarith
  have hr0_ne : taylorCoeff ell 0 r ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_smul] at heig_v
    exact hMv heig_v
  have hord_r : ordEll hb nil lengths Dsp fr hr = 0 :=
    ordEll_eq_of_spec hb nil lengths Dsp fr hr (fun _ hk => by omega) hr0_ne
  let r0 : ℤ := ∑ v ∈ r.coeff.support, r.coeff v
  have hr0_eq : taylorCoeff ell 0 r = (r0 : ℝ) := by
    simp [taylorCoeff, ev, r0]
  let lam : ℝ := (r0 : ℝ) / beta ^ kX
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]
    rw [← hr0_eq]
    exact div_ne_zero hr0_ne (pow_ne_zero kX hb.ne')
  have heig_lam : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ vX = lam • vX := by
    simpa [lam, hr0_eq] using heig_v
  let mapM : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hmapM_eq : ∀ A : Matrix (Fin 3) (Fin 3) ℤ, mapM A = A.map (Int.castRingHom ℝ) :=
    fun _ => rfl
  have haeval_v : ∀ p : ℤ[X],
      (mapM (aeval sigma.mat p)) *ᵥ vX = ((p.map (Int.castRingHom ℝ)).eval lam) • vX := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, Matrix.add_mulVec, ih₁, ih₂, Polynomial.map_add,
        Polynomial.eval_add, add_smul]
    | monomial m c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Polynomial.map_monomial, Polynomial.eval_monomial]
      have hpow : mapM (sigma.mat ^ m) *ᵥ vX = (lam ^ m) • vX := by
        induction m with
        | zero => simp [mapM]
        | succ m ih =>
          rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, hmapM_eq sigma.mat, heig_lam,
            Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm lam (lam ^ m)]
      have hsm : mapM (c • sigma.mat ^ m) = (c : ℝ) • mapM (sigma.mat ^ m) := by
        ext i j
        change ((c * (sigma.mat ^ m) i j : ℤ) : ℝ) = (c : ℝ) * (((sigma.mat ^ m) i j : ℤ) : ℝ)
        exact Int.cast_mul _ _
      rw [hsm, Matrix.smul_mulVec, hpow, smul_smul]
      simp
  have hq_lam : (q.map (Int.castRingHom ℝ)).eval lam = 0 := by
    have hch := haeval_v sigma.mat.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero, Matrix.zero_mulVec, hpq,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at hch
    have h0 : lam * (q.map (Int.castRingHom ℝ)).eval lam = 0 := by
      by_contra hne
      exact hvX_ne ((smul_eq_zero.mp hch.symm).resolve_left hne)
    exact (mul_eq_zero.mp h0).resolve_left hlam_ne
  have hq_root_beta : (q.map (Int.castRingHom ℝ)).eval beta = 0 := by
    have hC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
      (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp
        (by rw [hqP.2.2.1]; exact Nat.one_pos)
    have heq : (q.map (Int.castRingHom ℂ)).eval (beta : ℂ) =
        (((q.map (Int.castRingHom ℝ)).eval beta : ℝ) : ℂ) := by
      have hcomp : q.map (Int.castRingHom ℂ) = (q.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
        rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
      rw [hcomp]
      exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := q.map (Int.castRingHom ℝ)) (x := beta)
    rw [Polynomial.IsRoot, heq] at hC
    exact Complex.ofReal_eq_zero.mp hC
  have hq_quad : ∀ x : ℝ, (q.map (Int.castRingHom ℝ)).eval x =
      x ^ 2 + (q.coeff 1 : ℝ) * x + (q.coeff 0 : ℝ) := by
    intro x
    have hq_c2 : q.coeff 2 = 1 := by
      have := hqP.1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg_q] at this
    have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hdeg_q]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, mul_one, pow_one, hq_c2, map_one, one_mul]
    conv_lhs => rw [hq_eq]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hprod_zero : (lam - beta) * (lam - (q.coeff 0 : ℝ) / beta) = 0 := by
    have h1 := hq_root_beta; rw [hq_quad] at h1
    have h2 := hq_lam; rw [hq_quad] at h2
    have hmul : beta * ((lam - beta) * (lam - (q.coeff 0 : ℝ) / beta)) = 0 := by
      have hb_ne : beta ≠ 0 := hb.ne'
      field_simp [hb_ne]
      linear_combination beta * h2 - lam * h1
    exact (mul_eq_zero.mp hmul).resolve_left hb.ne'
  have hrootC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
    (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp (by have := hqP.2.2.1; omega)
  have hperron : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → z ≠ (beta : ℂ) → ‖z‖ < |beta| := by
    intro z hz hzb
    have hlt := hqP.2.2.2 z ((Polynomial.mem_roots (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mpr hz) hzb
    rw [abs_of_pos hb]
    linarith
  have hkX_r0 : kX = 1 ∧ r0 = q.coeff 0 := by
    rcases mul_eq_zero.mp hprod_zero with hlb | hlb'
    · exfalso
      have hlam_eq : (r0 : ℝ) / beta ^ kX = beta := sub_eq_zero.mp hlb
      have hpow_eq : beta ^ ((kX + 1 : ℕ) : ℤ) = ((r0 : ℚ) : ℝ) := by
        rw [zpow_natCast, pow_succ, Rat.cast_intCast]
        have hbk : beta ^ kX ≠ 0 := pow_ne_zero kX hb.ne'
        rw [div_eq_iff hbk] at hlam_eq
        linarith
      exact perron_zpow_irrational hqP.1 hq_irr (by omega) hrootC hperron ((kX + 1 : ℕ) : ℤ)
        (by positivity) (r0 : ℚ) hpow_eq
    · have hlam_eq : (r0 : ℝ) / beta ^ kX = (q.coeff 0 : ℝ) / beta := sub_eq_zero.mp hlb'
      have hk1 : (kX : ℤ) - 1 = 0 := by
        by_contra hne
        have hpow_eq : beta ^ ((kX : ℤ) - 1) = (((r0 : ℚ) / (q.coeff 0 : ℚ) : ℚ) : ℝ) := by
          rw [zpow_sub₀ hb.ne', zpow_natCast, zpow_one, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
          have hbk : beta ^ kX ≠ 0 := pow_ne_zero kX hb.ne'
          have hq0R : (q.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hq0
          field_simp [hbk, hb.ne', hq0R] at hlam_eq ⊢
          linarith
        exact perron_zpow_irrational hqP.1 hq_irr (by omega) hrootC hperron _ hne _ hpow_eq
      have hkX1 : kX = 1 := by omega
      subst hkX1
      rw [pow_one] at hlam_eq
      have hr0_q0 : (r0 : ℝ) = (q.coeff 0 : ℝ) := by
        have := congrArg (· * beta) hlam_eq
        field_simp [hb.ne'] at this
        exact this
      exact ⟨rfl, by exact_mod_cast hr0_q0⟩
  obtain ⟨hkX1, hr0_q0⟩ := hkX_r0
  subst hkX1
  have hmom_eq : moment ell Xhat = vX := by
    funext i
    simp [vX, taylorCoeff_one_idx, moment]
  refine ⟨hord_r, rfl, by rw [hr0_eq, hr0_q0], fun i => hlo i 0 (by omega),
    by rw [hmom_eq]; exact hvX_ne, ?_⟩
  rw [hmom_eq, heig_lam]
  simp [lam, hr0_q0]

/-- **Exhaustive Taylor/moment dichotomy for ANY nonzero `P`-fixed eigenchain** (`p = 2, k = 1`, all `q(0) ≠ 0`):
either (A) `ev₁(r) = q(0)`, `ev₁(Xhat) = 0`, `moment ell Xhat ≠ 0`, and `M_ℝ *ᵥ moment ell Xhat = (q(0)/β) • moment ell Xhat`;
or (B) `ev₁(r) = 0` and the lowest nonzero Taylor vector `vX = taylorCoeff ell kX Xhat` lies in `ker M_ℝ`! -/
theorem ordEll_r_dichotomy_of_eigenchain {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {r : Lau 3} {Xhat : Fin 3 → Lau 3} (fr : Dsp.projLau r = r)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i) (hr : r ≠ 0) (hXhat : Xhat ≠ 0)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat) :
    (ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fr hr = 0 ∧
      taylorCoeff ell 0 r = (q.coeff 0 : ℝ) ∧
      (∀ i, taylorCoeff ell 0 (Xhat i) = 0) ∧
      moment ell Xhat ≠ 0 ∧
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Xhat =
        ((q.coeff 0 : ℝ) / beta) • moment ell Xhat) ∨
    (taylorCoeff ell 0 r = 0 ∧
      ∃ kX : ℕ, (∀ j, ∀ t < kX, taylorCoeff ell t (Xhat j) = 0) ∧
        (fun j => taylorCoeff ell kX (Xhat j)) ≠ 0 ∧
        (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ (fun j => taylorCoeff ell kX (Xhat j)) = 0) := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  have hex : ∃ k : ℕ, ∃ j : Fin 3, taylorCoeff ell k (Xhat j) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hXhat
    exact ⟨ordEll hb nil lengths Dsp (fXhat j) hj, j,
      taylorCoeff_ordEll_ne_zero hb nil lengths Dsp (fXhat j) hj⟩
  let kX : ℕ := Nat.find hex
  have hkX_spec : ∃ j : Fin 3, taylorCoeff ell kX (Xhat j) ≠ 0 := Nat.find_spec hex
  have hkX_min : ∀ j : Fin 3, ∀ t < kX, taylorCoeff ell t (Xhat j) = 0 := by
    intro j t ht
    by_contra hne
    exact Nat.find_min hex ht ⟨j, hne⟩
  have hvX_ne : (fun j => taylorCoeff ell kX (Xhat j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := hkX_spec
    exact fun h0 => hj (congrFun h0 j)
  by_cases hMv : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ (fun j => taylorCoeff ell kX (Xhat j)) = 0
  · right
    have hr0 : taylorCoeff ell 0 r = 0 := by
      obtain ⟨i, hi⟩ := hkX_spec
      have hlhs := (taylorCoeff_projChain_infl_one lengths hb Dsp hQ MG fXhat kX hkX_min).2 i
      rw [hMv, Pi.zero_apply, mul_zero] at hlhs
      have h1 := congrArg (taylorCoeff ell kX) (congrFun heig i)
      rw [hlhs] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [taylorCoeff_mul, Finset.sum_eq_single 0] at h1
      · rw [Nat.sub_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hi
      · intro s hs hs0
        have hslt : s < kX + 1 := Finset.mem_range.mp hs
        rw [hkX_min i (kX - s) (by omega), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos kX)) h0
    exact ⟨hr0, kX, hkX_min, hvX_ne, hMv⟩
  · left
    obtain ⟨hord, -, hevr, hevX, hmom_ne, hmom_eig⟩ :=
      ordEll_r_zero_and_ev_eq_q0_of_eigenchain pisot lengths Dsp hpq hq0 hQ MG fr fXhat hr heig
        kX hkX_min hMv
    exact ⟨hord, hevr, hevX, hmom_ne, hmom_eig⟩

/-! ### Periodic-Orbit Transfer-Matrix Eigenvector Identity (ALL `n`, ALL `d`, ALL `q(0) ≠ 0`) -/

/-- **Periodic-orbit transfer-matrix eigenvector identity**
(all `n`, all `d`, all `SplitData`, all `q(0) ≠ 0`):
for ANY character `χ : (Fin n → ℤ) → ℂ` of period `d` under `M`, any projected
eigenchain `Dsp.projChain (infl m Xhat) = muProd r m • Xhat` satisfies
`B_d(χ) *ᵥ Xhat(χ) = (∏_{j<d} r(χ_j)) • Xhat(χ)`. -/
theorem periodic_orbit_eigenvalue_eq (Dsp : SplitData sigma)
    {G₀ ψZ : Fin n → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {r : Lau n} {Xhat : Fin n → Lau n} (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat)
    (χ : (Fin n → ℤ) → ℂ) (hχ0 : χ 0 = 1) (hχadd : ∀ u v, χ (u + v) = χ u * χ v)
    (d : ℕ)
    (hper : ∀ v, χ ((sigma.mat ^ d) *ᵥ v) = χ v) :
    let χj : ℕ → (Fin n → ℤ) → ℂ := fun j v => χ ((sigma.mat ^ j) *ᵥ v)
    let evj : ℕ → Lau n →+* ℂ := fun j =>
      evalChar (χj j) (by simp [χj, hχ0]) (fun u v => by simp [χj, Matrix.mulVec_add, hχadd])
    let lam : ℂ := ∏ j ∈ Finset.range d, evj j r
    let B : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      Nat.rec 1 (fun j acc => acc * (projSubLau Dsp).map (evj j))
    B d *ᵥ (fun i => evalChar χ hχ0 hχadd (Xhat i)) = lam • (fun i => evalChar χ hχ0 hχadd (Xhat i)) := by
  intro χj evj lam B
  have hev_eq : ∀ j (f : Lau n), evj j f = evalChar χ hχ0 hχadd (mu sigma j f) := by
    intro j f
    rw [evalChar_mu, show evj j f = _ from evalChar_apply _ _ _ f]
  have hev0 : ∀ f : Lau n, evj 0 f = evalChar χ hχ0 hχadd f := by
    intro f; rw [hev_eq 0, mu_zero_level]
  have hev_mu1 : ∀ j (f : Lau n), evj j (mu sigma 1 f) = evj (j + 1) f := by
    intro j f
    rw [hev_eq j, mu_comp, hev_eq (j + 1), add_comm]
  have hstep : ∀ m : ℕ,
      B m *ᵥ (fun i => evj m (Xhat i)) =
        (∏ j ∈ Finset.range m, evj j r) • (fun i => evalChar χ hχ0 hχadd (Xhat i)) := by
    intro m
    induction m with
    | zero =>
      funext i; simp [B, hev0]
    | succ m ih =>
      have h1step : (projSubLau Dsp).map (evj m) *ᵥ (fun i => evj (m + 1) (Xhat i)) =
          evj m r • (fun i => evj m (Xhat i)) := by
        funext a
        have heig1 := congrFun (hinfl_pow 1) a
        rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat a] at heig1
        have hmu1 : muProd sigma r 1 = r := by
          unfold muProd; rw [Finset.prod_range_one, mu_zero_level]
        rw [hmu1] at heig1
        have hev := congrArg (evj m) heig1
        rw [map_sum] at hev
        simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hev ⊢
        rw [← hev]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [SplitData.projChain, fXhat b, hev_mu1 m (Xhat b)]
      change (B m * (projSubLau Dsp).map (evj m)) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, h1step, Matrix.mulVec_smul, ih, smul_smul,
        Finset.prod_range_succ, mul_comm]
  have hd_eq := hstep d
  have hevd : ∀ f, evj d f = evalChar χ hχ0 hχadd f := by
    intro f
    rw [hev_eq d, evalChar_mu, evalChar_apply]
    refine Finsupp.sum_congr fun v _ => by rw [hper v]
  simpa [hevd, lam] using hd_eq

end PillarNine

/-! ## Pillar 10: Direct `A → C` Slow-Determinant Bypass, Unconditional Case-B Elimination,
and Contracting-Conjugate Positivity & Exact Tropical Equations -/

section PillarTen

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-! ### Part 1: Direct `A → C` Slow-Determinant Bypass (ALL `p`, ALL `k`, ALL `q(0) ≠ 0`) -/

/-- **Direct Cramer slowness from Laurent determinant alone** (bypasses 1st-order moment
independence / `only` completely): if `p` slow closed chains `X : Fin p → Fin (p+1) → Lau (p+1)`
have `mu sigma K (Matrix.of fun i j => X j i.succ).det ≠ 0`, then EVERY closed chain `Z` is slow! -/
theorem all_slow_of_det_ne_zero {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat ^ K) *ᵥ D = 0)
    (X : Fin p → Fin (p + 1) → Lau (p + 1))
    (closed : ∀ j, bd (X j) = 0) (slow : ∀ j, Slow sigma ell (X j))
    (detK : mu sigma K (Matrix.of fun (i j : Fin p) => X j i.succ).det ≠ 0)
    (Z : Fin (p + 1) → Lau (p + 1)) (hZ : bd Z = 0) :
    Slow sigma ell Z := by
  classical
  let A : Matrix (Fin p) (Fin p) (Lau (p + 1)) := Matrix.of fun i j => X j i.succ
  let w : Lau (p + 1) := mon (Pi.single 0 1) - 1
  let b : Fin p → Lau (p + 1) := fun i => Z i.succ
  let c : Fin p → Lau (p + 1) := A.cramer b
  have cram : A *ᵥ c = A.det • b := A.mulVec_cramer b
  have rows (i : Fin p) : A.det * Z i.succ = ∑ j, c j * X j i.succ := by
    have := congrFun cram i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have first : w * (A.det * Z 0) = w * ∑ j, c j * X j 0 := by
    have h₁ : bd (A.det • Z - ∑ j, c j • X j) = 0 := by
      rw [bd_sub, bd_smul, hZ, mul_zero, bd_sum, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [bd_smul, closed, mul_zero]
    unfold bd at h₁
    rw [Fin.sum_univ_succ] at h₁
    have z : ∑ i : Fin p, (mon (Pi.single i.succ 1) - 1) * (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [rows i, sub_self]
      rw [this, mul_zero]
    rw [z, add_zero] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sub] at h₁
    exact sub_eq_zero.mp h₁
  have whole : w • (A.det • Z) = ∑ j, (w * c j) • X j := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have e : ∑ j, w * c j * X j a = w * ∑ j, c j * X j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [e]
    refine Fin.cases first (fun i => ?_) a
    rw [rows i]
  have ew : ev (observedLength ell) w ≠ 0 := by
    intro this
    simp only [w] at this
    rw [ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon] at this
    simp only [observedLength, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero] at this
    exact (lengths.1 0).ne' this
  have wK : mu sigma K w ≠ 0 := mu_ne_zero_of_ev lengths hb K ew
  refine Slow.of_smul lengths hb nil detK (Slow.of_smul lengths hb nil wK ?_)
  rw [whole]
  exact Slow.sum lengths hb.le _ _ fun j _ => (slow j).smul lengths hb.le _

/-- **Direct `A → C` TrapFree from `p` slow closed chains with nonzero Laurent determinant**
(bypasses `only` / 1st-order moment independence completely; works for ALL `p`, ALL `k`, ALL `q(0) ≠ 0`). -/
theorem no_real_trap_of_slow_det {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (expands : 1 < beta) (lengths : sigma.LengthVec beta ell) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat ^ K) *ᵥ D = 0)
    (X : Fin p → Fin (p + 1) → Lau (p + 1))
    (closed : ∀ j, bd (X j) = 0) (slow : ∀ j, Slow sigma ell (X j))
    (detK : mu sigma K (Matrix.of fun (i j : Fin p) => X j i.succ).det ≠ 0) :
    TrapFree sigma beta ell :=
  fun _ trap o ho real =>
    no_real_trap_of_slow expands lengths
      (all_slow_of_det_ne_zero lengths (zero_lt_one.trans expands) nil X closed slow detK)
      trap o ho real

/-- **A trap squeezes the slow closed chains below full rank**, for every letter count and every
singular order: with a real trap, the last-`p` minor of any `p` slow closed chains lies in the
ghost ideal. -/
theorem trap_slow_det_mem_ghost {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {T : Finset (Overlap (p + 1))}
    (trap : sigma.IsTrapSet beta ell T) (o : Overlap (p + 1)) (ho : o ∈ T)
    (real : sigma.RealOverlap beta ell o)
    (X : Fin p → Fin (p + 1) → Lau (p + 1)) (closed : ∀ j, bd (X j) = 0)
    (slow : ∀ j, Slow sigma ell (X j)) :
    (Matrix.of fun (i j : Fin p) => X j i.succ).det ∈ ghost sigma := by
  refine RingHom.mem_ker.mpr (Classical.byContradiction fun h => ?_)
  exact no_real_trap_of_slow_det pisot.2.1 lengths (ghosts_die pisot lengths) X closed slow h
    T trap o ho real

/-- **Slow rank of a trap (all `n = p + 1`)**: if a real trap exists, `p` closed slow chains never
have a nonzero projected determinant: `P det (Yⱼ (i+1)) = 0`. -/
theorem slow_closed_det_of_trap {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {T : Finset (Overlap (p + 1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p + 1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    (Y : Fin p → Fin (p + 1) → Lau (p + 1)) (closed : ∀ j, bd (Y j) = 0)
    (slow : ∀ j, Slow sigma ell (Y j)) :
    Dsp.projLau (Matrix.of fun (i j : Fin p) => Y j i.succ).det = 0 := by
  by_contra hne
  have hb := zero_lt_one.trans expands
  have hmu := Dsp.mu_ne_zero_of_projLau hb nil lengths (projLau_idem Dsp _) hne
  rw [Dsp.mu_projLau (by
    have h := Dsp.ghost
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm)] at hmu
  exact no_real_trap_of_slow_det expands lengths nil Y closed slow hmu T trap o ho real

/-- **The eigenchain of a trap (all `n = p + 2`)**: if `X` is closed and slow with
`P X = d • X̂`, `d ≠ 0`, then `X̂` is slow, and `X̂` together with any `p` closed slow chains has
zero projected determinant. -/
theorem eigenchain_slow_det_of_trap {p : ℕ} {sigma : Subst (p + 2)} {beta : ℝ} {ell : Fin (p + 2) → ℝ}
    (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {T : Finset (Overlap (p + 2))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p + 2)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    {d : Lau (p + 2)} {Xhat X : Fin (p + 2) → Lau (p + 2)} (hd : d ≠ 0)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hX_bd : bd X = 0) (hX_slow : Slow sigma ell X) (hX_proj : Dsp.projChain X = d • Xhat) :
    Slow sigma ell Xhat ∧
      ∀ Y : Fin p → Fin (p + 2) → Lau (p + 2), (∀ j, bd (Y j) = 0) → (∀ j, Slow sigma ell (Y j)) →
        (Matrix.of fun (i j : Fin (p + 1)) =>
          (Fin.cons Xhat (fun j => Dsp.projChain (Y j)) : Fin (p + 1) → Fin (p + 2) → Lau (p + 2))
            j i.succ).det = 0 := by
  classical
  have hb := zero_lt_one.trans expands
  have hX (i : Fin (p + 2)) : Dsp.projLau (X i) = d * Xhat i := by
    have := congrFun hX_proj i
    simpa only [SplitData.projChain, Pi.smul_apply, smul_eq_mul] using this
  refine ⟨?_, fun Y closed slow => ?_⟩
  · by_cases hX0 : Xhat = 0
    · rw [hX0]; exact slow_zero
    obtain ⟨i, hi⟩ : ∃ i, Xhat i ≠ 0 := Function.ne_iff.mp hX0
    have fd : Dsp.projLau d = d := by
      have e : Dsp.projLau (d * Xhat i) = d * Xhat i := by rw [← hX, projLau_idem]
      rw [Dsp.projLau_mul, fXhat] at e
      exact mul_right_cancel₀ hi e
    have sd : Slow sigma ell (d • Xhat) := by
      rw [← hX_proj]; exact (Dsp.slow_projChain_iff lengths hb X).mpr hX_slow
    exact Slow.of_smul lengths hb (K := p + 2) nil (Dsp.mu_ne_zero_of_projLau hb nil lengths fd hd) sd
  · let Y' : Fin (p + 1) → Fin (p + 2) → Lau (p + 2) := Fin.cons X Y
    have z := slow_closed_det_of_trap expands nil lengths Dsp trap o ho real Y'
      (fun j => Fin.cases (by simpa [Y'] using hX_bd) (fun j => by simpa [Y'] using closed j) j)
      (fun j => Fin.cases (by simpa [Y'] using hX_slow) (fun j => by simpa [Y'] using slow j) j)
    rw [RingHom.map_det] at z
    let v : Fin (p + 1) → Lau (p + 2) := Fin.cons d (fun _ => 1)
    let A : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 2)) := Matrix.of fun i j =>
      (Fin.cons Xhat (fun j => Dsp.projChain (Y j)) : Fin (p + 1) → Fin (p + 2) → Lau (p + 2)) j i.succ
    have e : Dsp.projLau.mapMatrix (Matrix.of fun (i j : Fin (p + 1)) => Y' j i.succ) =
        Matrix.of fun i j => v j * A i j := by
      ext i j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Y', v, A, hX]
      · simp [Y', v, A, SplitData.projChain]
    rw [e, Matrix.det_mul_row] at z
    simp only [v, Fin.prod_cons, Finset.prod_const_one, mul_one] at z
    exact (mul_eq_zero.mp z).resolve_left hd

/-- **Corollary for `p = 2`**: if a real trap exists, EVERY pair of slow closed chains `X, Y`
is `P`-projected collinear (`Dsp.projLau (cross3 X Y 0) = 0`). -/
theorem slow_closed_collinear_of_trap {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {T : Finset (Overlap 3)} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap 3) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    (X Y : Fin 3 → Lau 3) (hX : bd X = 0) (hY : bd Y = 0)
    (sX : Slow sigma ell X) (sY : Slow sigma ell Y) :
    Dsp.projLau (cross3 X Y 0) = 0 := by
  have z := slow_closed_det_of_trap (p := 2) expands nil lengths Dsp trap o ho real ![X, Y]
    (fun j => by fin_cases j <;> [exact hX; exact hY]) (fun j => by fin_cases j <;> [exact sX; exact sY])
  have e : (Matrix.of fun (i j : Fin 2) => (![X, Y] : Fin 2 → Fin 3 → Lau 3) j i.succ).det = cross3 X Y 0 := by
    rw [Matrix.det_fin_two]
    simp [cross3, mul_comm]
  rwa [e] at z

/-! ### Part 2: Unconditional Case-B Elimination (`ordEll r = 0`, `ev₁(r) = q(0)`, `ev₁(Xhat) = 0`) -/

/-- **Unconditional Case-B elimination**: whenever `S₀ = g • P(infl 1 Y₀) - h • P(Y₀) = d • Xhat`
with `ordEll g < ordEll h` and `M *ᵥ moment ell Y₀ ≠ 0`, the lowest nonzero Taylor vector of `S₀`
is at order `ordEll g + 1` and is NOT in `ker M`, forcing `M *ᵥ (taylorCoeff kX Xhat) ≠ 0`, hence
UNCONDITIONALLY `ordEll r = 0`, `ev₁(r) = q(0)`, `ev₁(Xhat) = 0`, `moment ell Xhat ≠ 0`, and
`M_ℝ *ᵥ moment ell Xhat = (q(0)/β) • moment ell Xhat`! -/
theorem ordEll_r_zero_unconditional_of_S₀ {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {Y₀ : Fin 3 → Lau 3} (hbd : bd Y₀ = 0)
    (hM_mom : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀ ≠ 0)
    {g h d r : Lau 3} {S₀ Xhat : Fin 3 → Lau 3}
    (fg : Dsp.projLau g = g) (fh : Dsp.projLau h = h) (fd : Dsp.projLau d = d)
    (fr : Dsp.projLau r = r) (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hg : g ≠ 0) (hh : h ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (hXhat : Xhat ≠ 0)
    (hord_lt : ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fg hg <
      ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fh hh)
    (hS₀_def : S₀ = g • Dsp.projChain (infl sigma 1 Y₀) - h • Dsp.projChain Y₀)
    (hS₀_fac : S₀ = d • Xhat)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat) :
    ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths Dsp fr hr = 0 ∧
    taylorCoeff ell 0 r = (q.coeff 0 : ℝ) ∧
    (∀ i, taylorCoeff ell 0 (Xhat i) = 0) ∧
    moment ell Xhat ≠ 0 ∧
    (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Xhat =
      ((q.coeff 0 : ℝ) / beta) • moment ell Xhat := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  set rg := ordEll hb nil lengths Dsp fg hg
  set rh := ordEll hb nil lengths Dsp fh hh
  have hbd1 : bd (infl sigma 1 Y₀) = 0 := by rw [bd_infl, hbd, map_zero]
  have htc0 (Z : Fin 3 → Lau 3) (hZ : bd Z = 0) (i : Fin 3) :
      taylorCoeff ell 0 (Dsp.projChain Z i) = 0 := by
    rw [SplitData.projChain, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_zero_idx]
    exact aug_zero hZ i
  have htc1 (Z : Fin 3 → Lau 3) (i : Fin 3) :
      taylorCoeff ell 1 (Dsp.projChain Z i) = moment ell Z i := by
    rw [SplitData.projChain, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx]; rfl
  -- `taylorCoeff ell m (S₀ i) = 0` for `m < rg + 1`
  have hS₀_lo : ∀ m < rg + 1, ∀ i, taylorCoeff ell m (S₀ i) = 0 := by
    intro m hm i
    rw [hS₀_def]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, taylorCoeff_sub, taylorCoeff_mul]
    have h1 : ∑ k ∈ Finset.range (m + 1), taylorCoeff ell k g *
        taylorCoeff ell (m - k) (Dsp.projChain (infl sigma 1 Y₀) i) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkg : k < rg
      · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fg hg hkg, zero_mul]
      · have hmk : m - k = 0 := by omega
        rw [hmk, htc0 _ hbd1, mul_zero]
    have h2 : ∑ k ∈ Finset.range (m + 1), taylorCoeff ell k h *
        taylorCoeff ell (m - k) (Dsp.projChain Y₀ i) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fh hh (by omega), zero_mul]
    rw [h1, h2, sub_self]
  -- `taylorCoeff ell (rg + 1) (S₀ i) = taylorCoeff ell rg g * beta * (M_ℝ *ᵥ moment ell Y₀) i`
  have hmom_infl1 : moment ell (infl sigma 1 Y₀) =
      beta • ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀) := by
    funext i
    have h := moment_infl lengths 1 hbd (Pi.single i 1)
    have hlhs : ∑ e, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) e * moment ell (infl sigma 1 Y₀) e =
        moment ell (infl sigma 1 Y₀) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hlhs, pow_one, pow_one] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun e _ => ?_)
    refine congrArg (· * _) ?_
    unfold observedLength
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hS₀_top : ∀ i, taylorCoeff ell (rg + 1) (S₀ i) =
      (taylorCoeff ell rg g * beta) * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀) i := by
    intro i
    rw [hS₀_def]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, taylorCoeff_sub, taylorCoeff_mul]
    have h1 : ∑ k ∈ Finset.range (rg + 1 + 1), taylorCoeff ell k g *
        taylorCoeff ell (rg + 1 - k) (Dsp.projChain (infl sigma 1 Y₀) i) =
        taylorCoeff ell rg g * moment ell (infl sigma 1 Y₀) i := by
      rw [Finset.sum_eq_single rg]
      · rw [show rg + 1 - rg = 1 by omega, htc1]
      · intro k hk hne
        have hkm : k ≤ rg + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkg : k < rg
        · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fg hg hkg, zero_mul]
        · have hk1 : k = rg + 1 := by omega
          rw [hk1, Nat.sub_self, htc0 _ hbd1, mul_zero]
      · intro hrg; exact absurd (Finset.mem_range.mpr (by omega)) hrg
    have h2 : ∑ k ∈ Finset.range (rg + 1 + 1), taylorCoeff ell k h *
        taylorCoeff ell (rg + 1 - k) (Dsp.projChain Y₀ i) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ rg + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkh : k < rh
      · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fh hh hkh, zero_mul]
      · have hmk : rg + 1 - k = 0 := by omega
        rw [hmk, htc0 _ hbd, mul_zero]
    rw [h1, h2, sub_zero, hmom_infl1, Pi.smul_apply, smul_eq_mul]
    ring
  -- `M_ℝ *ᵥ (fun i => taylorCoeff ell (rg + 1) (S₀ i)) ≠ 0`
  have hMS₀_ne : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ
      (fun i => taylorCoeff ell (rg + 1) (S₀ i)) ≠ 0 := by
    have hvec : (fun i => taylorCoeff ell (rg + 1) (S₀ i)) =
        (taylorCoeff ell rg g * beta) • ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀) :=
      funext hS₀_top
    rw [hvec, Matrix.mulVec_smul]
    have hc_ne : taylorCoeff ell rg g * beta ≠ 0 :=
      mul_ne_zero (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fg hg) hb.ne'
    intro h0
    have hM2 : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ
        ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Y₀) = 0 :=
      (smul_eq_zero.mp h0).resolve_left hc_ne
    exact hM_mom ((ker_mat_real_of_k_eq_one Dsp hpq hq0 hQ MG).2 _ hM2)
  -- Now compare with `S₀ = d • Xhat` at minimal Taylor order `kX` of `Xhat`
  have hex : ∃ k : ℕ, ∃ j : Fin 3, taylorCoeff ell k (Xhat j) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hXhat
    exact ⟨ordEll hb nil lengths Dsp (fXhat j) hj, j,
      taylorCoeff_ordEll_ne_zero hb nil lengths Dsp (fXhat j) hj⟩
  let kX : ℕ := Nat.find hex
  have hkX_spec : ∃ j : Fin 3, taylorCoeff ell kX (Xhat j) ≠ 0 := Nat.find_spec hex
  have hkX_min : ∀ j : Fin 3, ∀ t < kX, taylorCoeff ell t (Xhat j) = 0 := fun j t ht => by
    by_contra hne; exact Nat.find_min hex ht ⟨j, hne⟩
  set rd := ordEll hb nil lengths Dsp fd hd
  have hS₀_prod_lo : ∀ m < rd + kX, ∀ i, taylorCoeff ell m (S₀ i) = 0 := by
    intro m hm i
    rw [hS₀_fac, Pi.smul_apply, smul_eq_mul, taylorCoeff_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkd : k < rd
    · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fd hd hkd, zero_mul]
    · rw [hkX_min i (m - k) (by omega), mul_zero]
  have hS₀_prod_top : ∀ i, taylorCoeff ell (rd + kX) (S₀ i) =
      taylorCoeff ell rd d * taylorCoeff ell kX (Xhat i) := by
    intro i
    rw [hS₀_fac, Pi.smul_apply, smul_eq_mul, taylorCoeff_mul, Finset.sum_eq_single rd]
    · rw [Nat.add_sub_cancel_left]
    · intro k hk hne
      have hkm : k ≤ rd + kX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkd : k < rd
      · rw [taylorCoeff_lt_ordEll hb nil lengths Dsp fd hd hkd, zero_mul]
      · rw [hkX_min i (rd + kX - k) (by omega), mul_zero]
    · intro hrd; exact absurd (Finset.mem_range.mpr (by omega)) hrd
  have hord_eq : rd + kX = rg + 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨j, hj⟩ := hkX_spec
      have h0 := hS₀_lo (rd + kX) hlt j
      rw [hS₀_prod_top j] at h0
      exact mul_ne_zero (taylorCoeff_ordEll_ne_zero hb nil lengths Dsp fd hd) hj h0
    · apply hMS₀_ne
      have h0 : (fun i => taylorCoeff ell (rg + 1) (S₀ i)) = 0 := funext fun i => hS₀_prod_lo _ hgt i
      rw [h0, Matrix.mulVec_zero]
  have hMvX_ne : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ
      (fun j => taylorCoeff ell kX (Xhat j)) ≠ 0 := by
    intro h0
    apply hMS₀_ne
    have hvec : (fun i => taylorCoeff ell (rg + 1) (S₀ i)) =
        taylorCoeff ell rd d • (fun i => taylorCoeff ell kX (Xhat i)) := by
      funext i; rw [← hord_eq, hS₀_prod_top i]; rfl
    rw [hvec, Matrix.mulVec_smul, h0, smul_zero]
  obtain ⟨hord_r, -, hev_r, hev_X, hmom_ne, hmom_eig⟩ :=
    ordEll_r_zero_and_ev_eq_q0_of_eigenchain pisot lengths Dsp hpq hq0 hQ MG fr fXhat hr heig
      kX hkX_min hMvX_ne
  exact ⟨hord_r, hev_r, hev_X, hmom_ne, hmom_eig⟩

/-! ### Part 3: Contracting-Conjugate Positivity, Full Support, & Exact Tropical Fixed-Point Equations -/

/-- Real exponential evaluation ring homomorphism `mon v ↦ exp(observedLength φ v)`. -/
noncomputable def evExp (φ : Fin n → ℝ) : Lau n →+* ℝ :=
  AddMonoidAlgebra.lift ℤ ℝ (Fin n → ℤ)
    { toFun := fun v => Real.exp (observedLength φ (Multiplicative.toAdd v))
      map_one' := by simp [obs_zero]
      map_mul' := fun v w => by
        change Real.exp (observedLength φ (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [obsLen_add, Real.exp_add] }

theorem evExp_apply (φ : Fin n → ℝ) (f : Lau n) :
    evExp φ f = f.coeff.sum (fun v c => (c : ℝ) * Real.exp (observedLength φ v)) := by
  let ψ : Lau n →ₐ[ℤ] ℝ := AddMonoidAlgebra.lift ℤ ℝ (Fin n → ℤ)
    { toFun := fun v => Real.exp (observedLength φ (Multiplicative.toAdd v))
      map_one' := by simp [obs_zero]
      map_mul' := fun v w => by
        change Real.exp (observedLength φ (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [obsLen_add, Real.exp_add] }
  change ψ f = _
  rw [AddMonoidAlgebra.lift_apply]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [zsmul_eq_mul]; rfl

theorem evExp_zero_vec (f : Lau n) : evExp (0 : Fin n → ℝ) f = taylorCoeff (0 : Fin n → ℝ) 0 f := by
  rw [evExp_apply, taylorCoeff, ev]
  simp only [Finsupp.sum, observedLength, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]

theorem evExp_zero_eq_taylorCoeff (φ : Fin n → ℝ) (f : Lau n) :
    evExp ((0 : ℝ) • φ) f = taylorCoeff φ 0 f := by
  rw [zero_smul, evExp_apply, taylorCoeff, ev]
  simp only [Finsupp.sum, observedLength, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]

theorem evExp_mu_one (φ : Fin n → ℝ) (c : ℝ)
    (heig : ∀ b, ∑ a, φ a * (sigma.mat a b : ℝ) = c * φ b) (f : Lau n) :
    evExp φ (mu sigma 1 f) = evExp (c • φ) f := by
  have hobs : ∀ v : Fin n → ℤ, observedLength φ ((sigma.mat ^ 1) *ᵥ v) =
      observedLength (c • φ) v := by
    intro v
    rw [pow_one]
    unfold observedLength
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a, φ a * ((sigma.mat a b : ℝ) * (v b : ℝ))
        = (∑ a, φ a * (sigma.mat a b : ℝ)) * (v b : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = c * φ b * (v b : ℝ) := by rw [heig b]
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mu_single, evExp_apply, evExp_apply]
  have hobs1 : observedLength φ (sigma.mat *ᵥ v) = observedLength (c • φ) v := by
    simpa only [pow_one] using hobs v
  simp [Finsupp.sum_single_index, hobs1]

theorem hasDerivAt_evExp (φ : Fin n → ℝ) (f : Lau n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => evExp (t • φ) f)
      (∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * observedLength φ v *
        Real.exp (s * observedLength φ v)) s := by
  have heq : (fun t : ℝ => evExp (t • φ) f) =
      fun t : ℝ => ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * Real.exp (t * observedLength φ v) := by
    funext t
    rw [evExp_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsm : observedLength (t • φ) v = t * observedLength φ v := by
      simp [observedLength, Finset.mul_sum, mul_assoc]
    rw [hsm]
  rw [heq]
  have hd : ∀ v ∈ f.coeff.support,
      HasDerivAt (fun t : ℝ => (f.coeff v : ℝ) * Real.exp (t * observedLength φ v))
        ((f.coeff v : ℝ) * observedLength φ v * Real.exp (s * observedLength φ v)) s := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => t * observedLength φ v) (1 * observedLength φ v) s :=
      (hasDerivAt_id s).mul_const (observedLength φ v)
    rw [one_mul] at h1
    exact (h1.exp.const_mul (f.coeff v : ℝ)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum hd

theorem hasDerivAt_evExp_zero (φ : Fin n → ℝ) (f : Lau n) :
    HasDerivAt (fun t : ℝ => evExp (t • φ) f) (ev (observedLength φ) f) 0 := by
  have h := hasDerivAt_evExp φ f 0
  convert h using 1
  simp [ev]

theorem continuous_evExp (φ : Fin n → ℝ) (f : Lau n) :
    Continuous (fun t : ℝ => evExp (t • φ) f) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_evExp φ f s).continuousAt

/-- Every entry of `projSubLau Dsp` evaluated at `evExp φ` is nonnegative, and strictly positive
whenever `0 < sigma.mat i j`. -/
theorem evExp_projSubLau_nonneg (Dsp : SplitData sigma) (φ : Fin n → ℝ) (i j : Fin n) :
    0 ≤ evExp φ (projSubLau Dsp i j) := by
  have hchain : ∀ (w : List (Fin n)) (D : Fin n → ℤ), 0 ≤ evExp φ (Dsp.projLau ((chain w D) i)) := by
    intro w
    induction w with
    | nil => intro D; simp [chain]
    | cons a u ih =>
      intro D
      simp only [chain, Pi.add_apply, map_add]
      refine add_nonneg ?_ (ih _)
      by_cases hia : i = a
      · subst hia
        rw [Pi.single_eq_same, Dsp.projLau_mon, evExp_apply]
        change 0 ≤ (AddMonoidAlgebra.single (Dsp.P *ᵥ D) (1 : ℤ)).coeff.sum _
        simp [Finsupp.sum_single_index, (Real.exp_pos _).le]
      · rw [Pi.single_eq_of_ne hia, map_zero, map_zero]
  exact hchain (sigma.iter 1 j) 0

theorem evExp_projSubLau_pos (Dsp : SplitData sigma) (φ : Fin n → ℝ) (i j : Fin n)
    (hm : 0 < sigma.mat i j) :
    0 < evExp φ (projSubLau Dsp i j) := by
  have hmem : i ∈ sigma.iter 1 j := by
    change 0 < ((sigma.img j).count i : ℤ) at hm
    have hpos : 0 < (sigma.img j).count i := by exact_mod_cast hm
    have h1 : sigma.iter 1 j = sigma.img j := by simp [Subst.iter]
    rw [h1]
    exact List.count_pos_iff.mp hpos
  have hchain_pos : ∀ (w : List (Fin n)) (D : Fin n → ℤ),
      (0 ≤ evExp φ (Dsp.projLau ((chain w D) i))) ∧
      (i ∈ w → 0 < evExp φ (Dsp.projLau ((chain w D) i))) := by
    intro w
    induction w with
    | nil => intro D; exact ⟨by simp [chain], fun h => by simp at h⟩
    | cons a u ih =>
      intro D
      simp only [chain, Pi.add_apply, map_add]
      have hhead_nn : 0 ≤ evExp φ (Dsp.projLau ((Pi.single a (mon D) : Fin n → Lau n) i)) := by
        by_cases hia : i = a
        · subst hia
          rw [Pi.single_eq_same, Dsp.projLau_mon, evExp_apply]
          change 0 ≤ (AddMonoidAlgebra.single (Dsp.P *ᵥ D) (1 : ℤ)).coeff.sum _
          simp [Finsupp.sum_single_index, (Real.exp_pos _).le]
        · rw [Pi.single_eq_of_ne hia, map_zero, map_zero]
      refine ⟨add_nonneg hhead_nn (ih _).1, fun hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine add_pos_of_pos_of_nonneg ?_ (ih _).1
        rw [Pi.single_eq_same, Dsp.projLau_mon, evExp_apply]
        change 0 < (AddMonoidAlgebra.single (Dsp.P *ᵥ D) (1 : ℤ)).coeff.sum _
        simp [Finsupp.sum_single_index, Real.exp_pos]
      · exact add_pos_of_nonneg_of_pos hhead_nn ((ih _).2 htail)
  exact (hchain_pos (sigma.iter 1 j) 0).2 hmem

/-- **Contracting-conjugate positivity & full-support theorem (ALL `q(0) ≠ 0`, both signs)**:
for any `P`-fixed eigenchain `Dsp.projChain (infl 1 Xhat) = r • Xhat` with `ev₁(r) = q(0)`,
`ev₁(Xhat) = 0`, any contracting left eigenvector `ell'` (`ell' ᵥ* M = (q(0)/β) • ell'`), and any
strictly positive right Perron eigenvector `v_β` (`M *ᵥ v_β = β • v_β`, `∀ i, 0 < v_β i`):
if `moment ell' Xhat = c_p • v_β` with `c_p ≠ 0`, then:
1. **`∀ s : ℝ, 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r`** (`r(e^{s · ell'})` NEVER vanishes on `ℝ`!),
2. **`∀ s : ℝ, s ≠ 0 → ∀ i, 0 < (c_p * s) * evExp (s • ell') (Xhat i)`** (unique real zero at `s = 0`, uniform sign on `ℝ \ {0}`!),
3. **`∀ i : Fin n, Xhat i ≠ 0`** (full support!). -/
theorem contracting_positivity_of_eigenchain [NeZero n] (hb : 0 < beta) (Dsp : SplitData sigma)
    {G₀ ψZ : Fin n → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {q : ℤ[X]} (hq0 : q.coeff 0 ≠ 0) (hbp_lt : |(q.coeff 0 : ℝ) / beta| < 1)
    {r : Lau n} {Xhat : Fin n → Lau n} (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    (hevr : taylorCoeff ell 0 r = (q.coeff 0 : ℝ))
    (hevX : ∀ i, taylorCoeff ell 0 (Xhat i) = 0)
    (ell' : Fin n → ℝ) (hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = ((q.coeff 0 : ℝ) / beta) * ell' b)
    (v_beta : Fin n → ℝ) (hv_pos : ∀ i, 0 < v_beta i)
    (hv_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta = beta • v_beta)
    {c_p : ℝ} (hc_p : c_p ≠ 0) (hmom' : moment ell' Xhat = c_p • v_beta) :
    (∀ s : ℝ, 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r) ∧
    (∀ s : ℝ, s ≠ 0 → ∀ i : Fin n, 0 < (c_p * s) * evExp (s • ell') (Xhat i)) ∧
    (∀ i : Fin n, Xhat i ≠ 0) := by
  let bp : ℝ := (q.coeff 0 : ℝ) / beta
  have hq0R : (q.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hbp_ne : bp ≠ 0 := div_ne_zero hq0R hb.ne'
  have hbp_pos : 0 < |bp| := abs_pos.mpr hbp_ne
  -- Functional equation: `A(s) *ᵥ F(bp * s) = R(s) • F(s)`
  have hfunc : ∀ (s : ℝ) (i : Fin n),
      ∑ j, evExp (s • ell') (projSubLau Dsp i j) * evExp ((bp * s) • ell') (Xhat j) =
        evExp (s • ell') r * evExp (s • ell') (Xhat i) := by
    intro s i
    have hi := congrFun heig i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i] at hi
    have he := congrArg (evExp (s • ell')) hi
    rw [map_sum] at he
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, SplitData.projChain, fXhat] at he ⊢
    rw [← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (_ * ·) ?_
    rw [evExp_mu_one (s • ell') bp (fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ a, s * ell' a * (sigma.mat a b : ℝ)
          = s * ∑ a, ell' a * (sigma.mat a b : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = s * (bp * ell' b) := by rw [hell'_eig b]
        _ = bp * (s * ell' b) := by ring), smul_smul]
  -- Every row of `sigma.mat` has a positive entry (since `M *ᵥ v_beta = beta • v_beta > 0`)
  have hrow_pos : ∀ i : Fin n, ∃ j : Fin n, 0 < sigma.mat i j := by
    intro i
    have hi := congrFun hv_eig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.smul_apply, smul_eq_mul] at hi
    by_contra! hle
    have hsum_le : ∑ j, (sigma.mat i j : ℝ) * v_beta j ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle j) (hv_pos j).le
    have hpos : 0 < beta * v_beta i := mul_pos hb (hv_pos i)
    linarith
  -- Step 1: Local positivity near `0` (∃ δ > 0)
  have hR0 : evExp ((0 : ℝ) • ell') r = (q.coeff 0 : ℝ) := by
    rw [evExp_zero_eq_taylorCoeff]
    have h0 : taylorCoeff ell' 0 r = taylorCoeff ell 0 r := by simp [taylorCoeff, ev]
    rw [h0, hevr]
  have hF0 : ∀ i, evExp ((0 : ℝ) • ell') (Xhat i) = 0 := by
    intro i
    rw [evExp_zero_eq_taylorCoeff]
    have h0 : taylorCoeff ell' 0 (Xhat i) = taylorCoeff ell 0 (Xhat i) := by simp [taylorCoeff, ev]
    rw [h0, hevX i]
  have hloc_R : ∃ δR > 0, ∀ s : ℝ, |s| ≤ δR → 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r := by
    have hcont : ContinuousAt (fun s : ℝ => (q.coeff 0 : ℝ) * evExp (s • ell') r) 0 :=
      (continuous_const.mul (continuous_evExp ell' r)).continuousAt
    have hpos0 : 0 < (q.coeff 0 : ℝ) * evExp ((0 : ℝ) • ell') r := by
      rw [hR0]; exact mul_self_pos.mpr hq0R
    have hev := Metric.continuousAt_iff.mp hcont ((q.coeff 0 : ℝ) * evExp ((0 : ℝ) • ell') r / 2)
      (half_pos hpos0)
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ / 2, half_pos hδ, fun s hs => ?_⟩
    have hd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero]; linarith
    have h1 := hball hd
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hloc_F_i : ∀ i : Fin n, ∃ δi > 0, ∀ s : ℝ, 0 < |s| → |s| ≤ δi →
      0 < (c_p * s) * evExp (s • ell') (Xhat i) := by
    intro i
    have hder := hasDerivAt_evExp_zero ell' (Xhat i)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hder
    have hval : ev (observedLength ell') (Xhat i) = c_p * v_beta i := by
      simpa [moment, Pi.smul_apply, smul_eq_mul] using congrFun hmom' i
    rw [hval] at hslope
    have hscaled : Filter.Tendsto (fun t : ℝ => c_p * (t⁻¹ • (evExp (t • ell') (Xhat i) - evExp ((0 : ℝ) • ell') (Xhat i))))
        (nhdsWithin 0 {0}ᶜ) (nhds (c_p * (c_p * v_beta i))) := by
      simpa only [zero_add] using hslope.const_mul c_p
    have hpos0 : 0 < c_p * (c_p * v_beta i) := by
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc_p) (hv_pos i)
    have hev := Metric.tendsto_nhdsWithin_nhds.mp hscaled (c_p * (c_p * v_beta i) / 2) (half_pos hpos0)
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ / 2, half_pos hδ, fun s hs0 hsle => ?_⟩
    have hsne : s ≠ 0 := abs_pos.mp hs0
    have hmem : s ∈ ({0}ᶜ : Set ℝ) := hsne
    have hdist : dist s 0 < δ := by rw [Real.dist_eq, sub_zero]; linarith
    have h1 := hball hmem hdist
    rw [Real.dist_eq, abs_lt] at h1
    have hpos_q : 0 < c_p * (s⁻¹ * evExp (s • ell') (Xhat i)) := by
      rw [hF0 i, sub_zero, smul_eq_mul] at h1
      linarith
    have hsq : 0 < s * s := mul_self_pos.mpr hsne
    have heq : (c_p * s) * evExp (s • ell') (Xhat i) =
        (s * s) * (c_p * (s⁻¹ * evExp (s • ell') (Xhat i))) := by
      field_simp [hsne]
    rw [heq]
    exact mul_pos hsq hpos_q
  choose δF hδF_pos hδF_spec using hloc_F_i
  obtain ⟨δR, hδR_pos, hδR_spec⟩ := hloc_R
  -- Combine into a single uniform `δ > 0`
  let δ : ℝ := min δR ((Finset.univ : Finset (Fin n)).inf' ⟨0, Finset.mem_univ _⟩ δF)
  have hδ_pos : 0 < δ := lt_min hδR_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hδF_pos i)
  have hδ_le_R : δ ≤ δR := min_le_left _ _
  have hδ_le_F : ∀ i, δ ≤ δF i := fun i => (min_le_right _ _).trans (Finset.inf'_le δF (Finset.mem_univ i))
  -- Step 2: Induct on `m : ℕ` for all `|s| ≤ δ / |bp|^m`
  have hind : ∀ m : ℕ,
      (∀ s : ℝ, |s| ≤ δ / |bp| ^ m → 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r) ∧
      (∀ s : ℝ, 0 < |s| → |s| ≤ δ / |bp| ^ m → ∀ i : Fin n, 0 < (c_p * s) * evExp (s • ell') (Xhat i)) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, div_one]
      exact ⟨fun s hs => hδR_spec s (hs.trans hδ_le_R),
             fun s hs0 hsle i => hδF_spec i s hs0 (hsle.trans (hδ_le_F i))⟩
    | succ m ih =>
      set B : ℝ := δ / |bp| ^ (m + 1)
      have hB_pos : 0 < B := div_pos hδ_pos (pow_pos hbp_pos (m + 1))
      -- For every `0 < |s| ≤ B`, the product `(q0 * R(s)) * ((c_p * s) * F_i(s))` is strictly positive!
      have hprod_pos : ∀ s : ℝ, 0 < |s| → |s| ≤ B → ∀ i : Fin n,
          0 < ((q.coeff 0 : ℝ) * evExp (s • ell') r) * ((c_p * s) * evExp (s • ell') (Xhat i)) := by
        intro s hs0 hsle i
        have hbps_pos : 0 < |bp * s| := by rw [abs_mul]; exact mul_pos hbp_pos hs0
        have hbps_le : |bp * s| ≤ δ / |bp| ^ m := by
          rw [abs_mul]
          have h1 : |bp| * |s| ≤ |bp| * B := mul_le_mul_of_nonneg_left hsle hbp_pos.le
          have h2 : |bp| * B = δ / |bp| ^ m := by
            dsimp only [B]; rw [pow_succ]; field_simp [hbp_pos.ne']
          linarith
        have hihF := ih.2 (bp * s) hbps_pos hbps_le
        obtain ⟨j₀, hj₀⟩ := hrow_pos i
        have hsum_pos : 0 < ∑ j, evExp (s • ell') (projSubLau Dsp i j) *
            ((c_p * (bp * s)) * evExp ((bp * s) • ell') (Xhat j)) := by
          refine Finset.sum_pos' (fun j _ => mul_nonneg (evExp_projSubLau_nonneg Dsp (s • ell') i j)
            (hihF j).le) ⟨j₀, Finset.mem_univ j₀,
              mul_pos (evExp_projSubLau_pos Dsp (s • ell') i j₀ hj₀) (hihF j₀)⟩
        have hfactor : ∑ j, evExp (s • ell') (projSubLau Dsp i j) *
              ((c_p * (bp * s)) * evExp ((bp * s) • ell') (Xhat j)) =
            (c_p * (bp * s)) * (evExp (s • ell') r * evExp (s • ell') (Xhat i)) := by
          rw [← hfunc s i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfactor] at hsum_pos
        have hmul_b : 0 < beta * ((c_p * (bp * s)) * (evExp (s • ell') r * evExp (s • ell') (Xhat i))) :=
          mul_pos hb hsum_pos
        have hrew : beta * ((c_p * (bp * s)) * (evExp (s • ell') r * evExp (s • ell') (Xhat i))) =
            ((q.coeff 0 : ℝ) * evExp (s • ell') r) * ((c_p * s) * evExp (s • ell') (Xhat i)) := by
          dsimp only [bp]; field_simp [hb.ne']
        rwa [hrew] at hmul_b
      -- Therefore `q0 * R(s) ≠ 0` on ALL of `[-B, B]`, so by IVT `0 < q0 * R(s)` on `[-B, B]`!
      have hR_ne : ∀ s ∈ Set.Icc (-B) B, (q.coeff 0 : ℝ) * evExp (s • ell') r ≠ 0 := by
        intro s hs h0
        rcases eq_or_ne s 0 with rfl | hsne
        · rw [hR0] at h0; exact mul_self_ne_zero.mpr hq0R h0
        · have hsle : |s| ≤ B := abs_le.mpr hs
          have hpos := hprod_pos s (abs_pos.mpr hsne) hsle 0
          rw [h0, zero_mul] at hpos
          exact lt_irrefl 0 hpos
      have hR_pos : ∀ s : ℝ, |s| ≤ B → 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r := by
        intro s hs
        by_contra hle
        push Not at hle
        have hcont : ContinuousOn (fun t : ℝ => (q.coeff 0 : ℝ) * evExp (t • ell') r) (Set.Icc (-B) B) :=
          (continuous_const.mul (continuous_evExp ell' r)).continuousOn
        have h0mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, hB_pos.le⟩
        have hsmem : s ∈ Set.Icc (-B) B := abs_le.mp hs
        have hpos0 : (0 : ℝ) < (q.coeff 0 : ℝ) * evExp ((0 : ℝ) • ell') r := by
          rw [hR0]; exact mul_self_pos.mpr hq0R
        have h0_in : (0 : ℝ) ∈ Set.Icc ((q.coeff 0 : ℝ) * evExp (s • ell') r)
            ((q.coeff 0 : ℝ) * evExp ((0 : ℝ) • ell') r) := ⟨hle, hpos0.le⟩
        rcases le_total s 0 with hs0 | h0s
        · have hsub : Set.Icc s 0 ⊆ Set.Icc (-B) B := Set.Icc_subset_Icc hsmem.1 h0mem.2
          obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hs0 (hcont.mono hsub) h0_in
          exact hR_ne c (hsub hc) hcz
        · have hsub : Set.Icc 0 s ⊆ Set.Icc (-B) B := Set.Icc_subset_Icc h0mem.1 hsmem.2
          obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' h0s (hcont.mono hsub) h0_in
          exact hR_ne c (hsub hc) hcz
      refine ⟨hR_pos, fun s hs0 hsle i => ?_⟩
      have hp := hprod_pos s hs0 hsle i
      have hrp := hR_pos s hsle
      exact (pos_iff_pos_of_mul_pos hp).mp hrp
  -- Step 3: Cover all of `ℝ` using `|bp| < 1`
  have hcover : ∀ s : ℝ, ∃ m : ℕ, |s| ≤ δ / |bp| ^ m := by
    intro s
    have hinv : 1 < |bp|⁻¹ := one_lt_inv₀ hbp_pos |>.mpr hbp_lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|s| / δ) hinv
    refine ⟨m, ?_⟩
    rw [inv_pow] at hm
    rw [div_lt_iff₀ hδ_pos] at hm
    have hpow_pos : 0 < |bp| ^ m := pow_pos hbp_pos m
    rw [le_div_iff₀ hpow_pos]
    have : |s| * |bp| ^ m < δ * ((|bp| ^ m)⁻¹ * |bp| ^ m) := by
      have := mul_lt_mul_of_pos_right hm hpow_pos
      linarith
    rw [inv_mul_cancel₀ hpow_pos.ne', mul_one] at this
    exact this.le
  have hall_R : ∀ s : ℝ, 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r := fun s => by
    obtain ⟨m, hm⟩ := hcover s; exact (hind m).1 s hm
  have hall_F : ∀ s : ℝ, s ≠ 0 → ∀ i : Fin n, 0 < (c_p * s) * evExp (s • ell') (Xhat i) := by
    intro s hs i
    obtain ⟨m, hm⟩ := hcover s; exact (hind m).2 s (abs_pos.mpr hs) hm i
  refine ⟨hall_R, hall_F, fun i h0 => ?_⟩
  have hpos := hall_F 1 one_ne_zero i
  rw [h0, map_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For any nonzero `f` with `φ` injective on `f.coeff.support`,
`exp(-s * topVal φ f) * evExp (s • φ) f → topCoeff φ f` as `s → +∞`. -/
theorem tendsto_evExp_topCoeff (φ : Fin n → ℝ) {f : Lau n} (hf : f ≠ 0)
    (hinj : ∀ u ∈ f.coeff.support, ∀ v ∈ f.coeff.support,
      observedLength φ u = observedLength φ v → u = v) :
    Filter.Tendsto
      (fun s : ℝ => Real.exp (-s * topVal (observedLength φ) f hf) * evExp (s • φ) f)
      Filter.atTop
      (nhds (SplitSlow.topCoeff (observedLength φ) f hf : ℝ)) := by
  classical
  set M := topVal (observedLength φ) f hf
  set p := topPt (observedLength φ) f hf
  have hspec := topPt_spec_of_inj hf (fun u v hu hv e => hinj u (Finsupp.mem_support_iff.mpr hu)
    v (Finsupp.mem_support_iff.mpr hv) e)
  have hrew : (fun s : ℝ => Real.exp (-s * M) * evExp (s • φ) f) =
      fun s : ℝ => ∑ v ∈ f.coeff.support,
        (f.coeff v : ℝ) * Real.exp (s * (observedLength φ v - M)) := by
    funext s
    rw [evExp_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsm : observedLength (s • φ) v = s * observedLength φ v := by
      simp [observedLength, Finset.mul_sum, mul_assoc]
    rw [hsm, ← mul_left_comm, ← Real.exp_add]
    exact congrArg (_ * Real.exp ·) (by ring)
  rw [hrew]
  have hsum_lim : (SplitSlow.topCoeff (observedLength φ) f hf : ℝ) =
      ∑ v ∈ f.coeff.support, if v = p then (f.coeff v : ℝ) else 0 := by
    rw [Finset.sum_ite_eq' f.coeff.support p (fun v => (f.coeff v : ℝ)), if_pos hspec.1]
    rfl
  rw [hsum_lim]
  refine tendsto_finsetSum f.coeff.support
    (f := fun v s => (f.coeff v : ℝ) * Real.exp (s * (observedLength φ v - M)))
    (a := fun v => if v = p then (f.coeff v : ℝ) else 0) fun v hv => ?_
  by_cases hvp : v = p
  · subst hvp
    have hconst : (fun s : ℝ => (f.coeff p : ℝ) * Real.exp (s * (observedLength φ p - M))) =
        fun _ => (f.coeff p : ℝ) :=
      funext fun s => by rw [hspec.2, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [if_pos rfl, hconst]
    exact tendsto_const_nhds
  · rw [if_neg hvp]
    have hlt : observedLength φ v < M := by
      have hle := le_topVal (observedLength φ) hf hv
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hinj v hv p hspec.1 (h.trans hspec.2.symm)) hvp
    have hneg : observedLength φ v - M < 0 := sub_neg.mpr hlt
    have hlim : Filter.Tendsto (fun s : ℝ => s * (observedLength φ v - M)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id
    have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (s * (observedLength φ v - M))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlim
    simpa only [mul_zero] using hexp.const_mul (f.coeff v : ℝ)

/-- **Cancellation-free tropical fixed-point equation along any `±ell'` direction**
(simultaneously handles BOTH `q(0) > 0` and `q(0) < 0` and BOTH `+ell'` and `-ell'`!). -/
theorem tropical_fixed_point_of_eigenchain [NeZero n] (hb : 0 < beta) (Dsp : SplitData sigma)
    {G₀ ψZ : Fin n → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {q : ℤ[X]} (hq0 : q.coeff 0 ≠ 0) (hbp_lt : |(q.coeff 0 : ℝ) / beta| < 1)
    {r : Lau n} {Xhat : Fin n → Lau n} (fr : Dsp.projLau r = r)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i) (hr : r ≠ 0)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    (hevr : taylorCoeff ell 0 r = (q.coeff 0 : ℝ))
    (hevX : ∀ i, taylorCoeff ell 0 (Xhat i) = 0)
    (ell' : Fin n → ℝ) (hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = ((q.coeff 0 : ℝ) / beta) * ell' b)
    (hinj' : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → observedLength ell' u = observedLength ell' v → u = v)
    (v_beta : Fin n → ℝ) (hv_pos : ∀ i, 0 < v_beta i)
    (hv_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta = beta • v_beta)
    {c_p : ℝ} (hc_p : c_p ≠ 0) (hmom' : moment ell' Xhat = c_p • v_beta)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let φ : Fin n → ℝ := sgn • ell'
    ∀ i : Fin n,
      ∃ (hSi : (Finset.univ.filter fun j : Fin n => 0 < sigma.mat i j).Nonempty)
        (hXi : Xhat i ≠ 0)
        (hAp_ne : ∀ j, 0 < sigma.mat i j → projSubLau Dsp i j ≠ 0)
        (hmuX_ne : ∀ j, mu sigma 1 (Xhat j) ≠ 0),
        topVal (observedLength φ) (r * Xhat i) (mul_ne_zero hr hXi) =
          (Finset.univ.filter fun j : Fin n => 0 < sigma.mat i j).sup' hSi fun j =>
            if hj : 0 < sigma.mat i j then
              topVal (observedLength φ) (projSubLau Dsp i j * mu sigma 1 (Xhat j))
                (mul_ne_zero (hAp_ne j hj) (hmuX_ne j))
            else 0 := by
  classical
  obtain ⟨hRpos, hFpos, hXne⟩ :=
    contracting_positivity_of_eigenchain hb Dsp hQ MG hq0 hbp_lt fXhat heig hevr hevX
      ell' hell'_eig v_beta hv_pos hv_eig hc_p hmom'
  let bp : ℝ := (q.coeff 0 : ℝ) / beta
  have hq0R : (q.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hbp_ne : bp ≠ 0 := div_ne_zero hq0R hb.ne'
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  intro φ i
  have hrow_pos : ∃ j : Fin n, 0 < sigma.mat i j := by
    have hi := congrFun hv_eig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.smul_apply, smul_eq_mul] at hi
    by_contra! hle
    have hsum_le : ∑ j, (sigma.mat i j : ℝ) * v_beta j ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle j) (hv_pos j).le
    have hpos : 0 < beta * v_beta i := mul_pos hb (hv_pos i)
    linarith
  have hSi : (Finset.univ.filter fun j : Fin n => 0 < sigma.mat i j).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hrow_pos
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hAp_ne : ∀ j, 0 < sigma.mat i j → projSubLau Dsp i j ≠ 0 := by
    intro j hj h0
    have hpos := evExp_projSubLau_pos Dsp 0 i j hj
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hmuX_ne : ∀ j, mu sigma 1 (Xhat j) ≠ 0 := by
    intro j h0
    have h1 := congrArg (evExp ell') h0
    rw [map_zero, evExp_mu_one ell' bp hell'_eig] at h1
    have hpos := hFpos bp hbp_ne j
    rw [h1, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hAp_zero : ∀ j, ¬ (0 < sigma.mat i j) → projSubLau Dsp i j = 0 := by
    intro j hle
    have hcount0 : (sigma.img j).count i = 0 := by
      have : sigma.mat i j ≤ 0 := not_lt.mp hle
      change ((sigma.img j).count i : ℤ) ≤ 0 at this
      omega
    have hnot : i ∉ sigma.iter 1 j := by
      have h1 : sigma.iter 1 j = sigma.img j := by simp [Subst.iter]
      rw [h1]; exact List.count_eq_zero.mp hcount0
    have hchain0 : ∀ (w : List (Fin n)) (D : Fin n → ℤ), i ∉ w → (chain w D) i = 0 := by
      intro w
      induction w with
      | nil => intro D _; simp [chain]
      | cons a u ih =>
        intro D hni
        simp only [List.mem_cons, not_or] at hni
        simp only [chain, Pi.add_apply, Pi.single_eq_of_ne hni.1, zero_add, ih _ hni.2]
    change Dsp.projLau ((chain (sigma.iter 1 j) 0) i) = 0
    rw [hchain0 _ _ hnot, map_zero]
  refine ⟨hSi, hXne i, hAp_ne, hmuX_ne, ?_⟩
  let S := Finset.univ.filter fun j : Fin n => 0 < sigma.mat i j
  let fval : Fin n → ℝ := fun j =>
    if hj : 0 < sigma.mat i j then
      topVal (observedLength φ) (projSubLau Dsp i j * mu sigma 1 (Xhat j))
        (mul_ne_zero (hAp_ne j hj) (hmuX_ne j))
    else 0
  set M_lhs := S.sup' hSi fval
  set M_rhs := topVal (observedLength φ) (r * Xhat i) (mul_ne_zero hr (hXne i))
  have hsum_eq : r * Xhat i = ∑ j ∈ S, projSubLau Dsp i j * mu sigma 1 (Xhat j) := by
    have hi := congrFun heig i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, SplitData.projChain, fXhat] at hi
    rw [← hi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < sigma.mat i j
    · simp [hj]
    · simp [hj, hAp_zero j hj]
  -- `M_rhs ≤ M_lhs` (support of a sum is contained in union of supports)
  have hle : M_rhs ≤ M_lhs := by
    obtain ⟨u, hu, eu⟩ := exists_topVal (observedLength φ) (mul_ne_zero hr (hXne i))
    change topVal (observedLength φ) (r * Xhat i) (mul_ne_zero hr (hXne i)) ≤ M_lhs
    rw [← eu]
    have hne_u : (∑ j ∈ S, projSubLau Dsp i j * mu sigma 1 (Xhat j)).coeff u ≠ 0 := by
      rw [← hsum_eq]; exact Finsupp.mem_support_iff.mp hu
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne_u
    obtain ⟨j, hjS, hju⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_u
    have hj : 0 < sigma.mat i j := (Finset.mem_filter.mp hjS).2
    have h1 : observedLength φ u ≤ fval j := by
      dsimp only [fval]; rw [dif_pos hj]
      exact le_topVal (observedLength φ) (mul_ne_zero (hAp_ne j hj) (hmuX_ne j))
        (Finsupp.mem_support_iff.mpr hju)
    exact h1.trans (Finset.le_sup' fval hjS)
  -- `M_lhs ≤ M_rhs` (by `evExp` positivity as `s → +∞`, zero cancellation!)
  have hge : M_lhs ≤ M_rhs := by
    have hφ_inj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength φ u = observedLength φ v → u = v := by
      intro u v hu hv e
      have hsm : ∀ w, observedLength φ w = sgn * observedLength ell' w := fun w => by
        simp [φ, observedLength, Finset.mul_sum, mul_assoc]
      rw [hsm, hsm] at e
      exact hinj' u v hu hv (mul_left_cancel₀ hsgn_ne e)
    obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hSi fval
    have hj₀ : 0 < sigma.mat i j₀ := (Finset.mem_filter.mp hj₀S).2
    let term : Fin n → Lau n := fun j => projSubLau Dsp i j * mu sigma 1 (Xhat j)
    have hterm_fix : ∀ j, Dsp.projLau (term j) = term j := fun j => by
      dsimp only [term]
      rw [Dsp.projLau_mul, Dsp.projLau_fix_mu (fXhat j) 1]
      refine congrArg (· * _) ?_
      exact projLau_idem Dsp (subLau sigma i j)
    have hterm_ne : term j₀ ≠ 0 := mul_ne_zero (hAp_ne j₀ hj₀) (hmuX_ne j₀)
    have hterm_M : topVal (observedLength φ) (term j₀) hterm_ne = M_lhs := by
      have : fval j₀ = M_lhs := hj₀_eq.symm
      dsimp only [fval] at this; rw [dif_pos hj₀] at this; exact this
    have hterm_sign : ∀ j ∈ S, ∀ s : ℝ, 0 < s →
        0 < (c_p * bp * sgn) * evExp (s • φ) (term j) := by
      intro j hjS s hs
      have hj : 0 < sigma.mat i j := (Finset.mem_filter.mp hjS).2
      dsimp only [term]
      rw [map_mul, evExp_mu_one (s • φ) bp (fun b => by
        simp only [φ, Pi.smul_apply, smul_eq_mul]
        calc ∑ a, s * (sgn * ell' a) * (sigma.mat a b : ℝ)
            = (s * sgn) * ∑ a, ell' a * (sigma.mat a b : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = (s * sgn) * (bp * ell' b) := by rw [hell'_eig b]
          _ = bp * (s * (sgn * ell' b)) := by ring)]
      have hsm1 : (bp • (s • φ)) = (bp * s * sgn) • ell' := by
        ext a; simp [φ]; ring
      rw [hsm1]
      have hAp_p := evExp_projSubLau_pos Dsp (s • φ) i j hj
      have hF_p := hFpos (bp * s * sgn) (mul_ne_zero (mul_ne_zero hbp_ne hs.ne') hsgn_ne) j
      have hrew : (c_p * bp * sgn) * (evExp (s • φ) (projSubLau Dsp i j) *
            evExp ((bp * s * sgn) • ell') (Xhat j)) =
          s⁻¹ * evExp (s • φ) (projSubLau Dsp i j) *
            ((c_p * (bp * s * sgn)) * evExp ((bp * s * sgn) • ell') (Xhat j)) := by
        field_simp [hs.ne']
      rw [hrew]
      exact mul_pos (mul_pos (inv_pos.mpr hs) hAp_p) hF_p
    -- For all `s > 0`, `(c_p * bp * sgn) * evExp (s • φ) (term j₀) ≤ (c_p * bp * sgn) * evExp (s • φ) (r * Xhat i)`
    have hdom : ∀ s : ℝ, 0 < s →
        Real.exp (-s * M_lhs) * ((c_p * bp * sgn) * evExp (s • φ) (term j₀)) ≤
        Real.exp (-s * M_lhs) * ((c_p * bp * sgn) * evExp (s • φ) (r * Xhat i)) := by
      intro s hs
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [hsum_eq, map_sum, Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j => (c_p * bp * sgn) * evExp (s • φ) (term j))
        (fun j hjS => (hterm_sign j hjS s hs).le) hj₀S
    -- Left side tends to `(c_p * bp * sgn) * topCoeff φ (term j₀) ≠ 0`, and is `> 0`!
    have hlim_L : Filter.Tendsto
        (fun s : ℝ => Real.exp (-s * M_lhs) * ((c_p * bp * sgn) * evExp (s • φ) (term j₀)))
        Filter.atTop (nhds ((c_p * bp * sgn) * (SplitSlow.topCoeff (observedLength φ) (term j₀) hterm_ne : ℝ))) := by
      have h1 := (tendsto_evExp_topCoeff φ hterm_ne (fun u hu v hv e => hφ_inj u v
        (Dsp.projLau_support (by rw [hterm_fix j₀]; exact Finsupp.mem_support_iff.mp hu))
        (Dsp.projLau_support (by rw [hterm_fix j₀]; exact Finsupp.mem_support_iff.mp hv)) e)).const_mul (c_p * bp * sgn)
      rw [hterm_M] at h1
      refine h1.congr fun s => by ring
    have hL_nonneg : 0 ≤ (c_p * bp * sgn) * (SplitSlow.topCoeff (observedLength φ) (term j₀) hterm_ne : ℝ) :=
      ge_of_tendsto hlim_L (Filter.eventually_atTop.mpr ⟨1, fun s hs =>
        mul_nonneg (Real.exp_pos _).le (hterm_sign j₀ hj₀S s (by linarith)).le⟩)
    have htc_ne : (SplitSlow.topCoeff (observedLength φ) (term j₀) hterm_ne : ℝ) ≠ 0 := by
      have hsp := topPt_spec_of_inj hterm_ne (fun u v hu hv e => hφ_inj u v
        (Dsp.projLau_support (by rw [hterm_fix j₀]; exact hu))
        (Dsp.projLau_support (by rw [hterm_fix j₀]; exact hv)) e)
      exact_mod_cast Finsupp.mem_support_iff.mp hsp.1
    have hL_pos : 0 < (c_p * bp * sgn) * (SplitSlow.topCoeff (observedLength φ) (term j₀) hterm_ne : ℝ) :=
      lt_of_le_of_ne hL_nonneg (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_p hbp_ne) hsgn_ne) htc_ne).symm
    -- If `M_rhs < M_lhs`, RHS tends to `0`, contradicting `0 < L ≤ 0`!
    by_contra hlt
    push Not at hlt
    have hfix_rX : Dsp.projLau (r * Xhat i) = r * Xhat i := by rw [Dsp.projLau_mul, fr, fXhat i]
    have hlim_rX := tendsto_evExp_topCoeff φ (mul_ne_zero hr (hXne i)) (fun u hu v hv e => hφ_inj u v
      (Dsp.projLau_support (by rw [hfix_rX]; exact Finsupp.mem_support_iff.mp hu))
      (Dsp.projLau_support (by rw [hfix_rX]; exact Finsupp.mem_support_iff.mp hv)) e)
    have hlim_exp : Filter.Tendsto (fun s : ℝ => Real.exp (s * (M_rhs - M_lhs))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.mpr hlt) Filter.tendsto_id)
    have hlim_R : Filter.Tendsto
        (fun s : ℝ => Real.exp (-s * M_lhs) * ((c_p * bp * sgn) * evExp (s • φ) (r * Xhat i)))
        Filter.atTop (nhds 0) := by
      have hmul := ((hlim_exp.mul hlim_rX).const_mul (c_p * bp * sgn))
      rw [zero_mul, mul_zero] at hmul
      refine hmul.congr fun s => ?_
      have hexp : Real.exp (s * (M_rhs - M_lhs)) * Real.exp (-s * M_rhs) = Real.exp (-s * M_lhs) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      calc (c_p * bp * sgn) * (Real.exp (s * (M_rhs - M_lhs)) * (Real.exp (-s * M_rhs) * evExp (s • φ) (r * Xhat i)))
          = (Real.exp (s * (M_rhs - M_lhs)) * Real.exp (-s * M_rhs)) * ((c_p * bp * sgn) * evExp (s • φ) (r * Xhat i)) := by ring
        _ = Real.exp (-s * M_lhs) * ((c_p * bp * sgn) * evExp (s • φ) (r * Xhat i)) := by rw [hexp]
    have hle0 : (c_p * bp * sgn) * (SplitSlow.topCoeff (observedLength φ) (term j₀) hterm_ne : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_L hlim_R (Filter.eventually_atTop.mpr ⟨1, fun s hs => hdom s (by linarith)⟩)
    linarith
  exact le_antisymm hle hge

/-- **Existence and `im(P)`-injectivity of the contracting-conjugate left eigenvector `ell'`**
for every 3-letter split Pisot substitution with `charpoly = X * q` (`q(0) ≠ 0`, zero unit assumption):
there exists `ell' ≠ 0` with `ell' ᵥ* M = (q(0)/β) • ell'`, `0 < |q(0)/β| < 1`, and `ell'` is
injective on `im(P)`! -/
theorem exists_contracting_left_eigenvector_inj {sigma : Subst 3} {beta : ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (hdot : ψZ ⬝ᵥ G₀ = 1) (ψM : ψZ ᵥ* sigma.mat = 0) (MG : sigma.mat *ᵥ G₀ = 0) :
    ∃ ell' : Fin 3 → ℝ,
      ell' ≠ 0 ∧
      |(q.coeff 0 : ℝ) / beta| < 1 ∧
      (∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = ((q.coeff 0 : ℝ) / beta) * ell' b) ∧
      (∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength ell' u = observedLength ell' v → u = v) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have hqne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have hdeg_q : q.natDegree = 2 := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_mul X_ne_zero hqne, natDegree_X] at h
    omega
  have hqP : IsPisotPoly q beta := by
    have hmon : q.Monic := by
      have hm := Matrix.charpoly_monic sigma.mat
      rw [hpq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hm
      exact hm
    have hX_ne_b : (beta : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hCeq : sigma.mat.charpoly.map (Int.castRingHom ℂ) = X * q.map (Int.castRingHom ℂ) := by
      rw [hpq, Polynomial.map_mul, Polynomial.map_X]
    refine ⟨hmon, expands, ?_, ?_⟩
    · have h1 := pisot.2.2.1
      have hrmX : (X : ℂ[X]).rootMultiplicity (beta : ℂ) = 0 := by
        rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.rootMultiplicity_X_sub_C, if_neg hX_ne_b]
      rw [hCeq, Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        hrmX, zero_add] at h1
      exact h1
    · intro z hz hzb
      refine pisot.2.2.2 z ?_ hzb
      rw [hCeq, Polynomial.mem_roots (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        Polynomial.IsRoot, Polynomial.eval_mul,
        (Polynomial.mem_roots (hmon.map _).ne_zero).mp hz, mul_zero]
  have hq_irr : Irreducible q := irreducible_of_pisot_deg_two hqP hdeg_q hq0
  have hq_quad : ∀ x : ℝ, (q.map (Int.castRingHom ℝ)).eval x =
      x ^ 2 + (q.coeff 1 : ℝ) * x + (q.coeff 0 : ℝ) := by
    intro x
    have hq_c2 : q.coeff 2 = 1 := by
      have := hqP.1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg_q] at this
    have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hdeg_q]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, mul_one, pow_one, hq_c2, map_one, one_mul]
    conv_lhs => rw [hq_eq]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hq_root_beta : (q.map (Int.castRingHom ℝ)).eval beta = 0 := by
    have hC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
      (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp
        (by rw [hqP.2.2.1]; exact Nat.one_pos)
    have heq : (q.map (Int.castRingHom ℂ)).eval (beta : ℂ) =
        (((q.map (Int.castRingHom ℝ)).eval beta : ℝ) : ℂ) := by
      have hcomp : q.map (Int.castRingHom ℂ) = (q.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
        rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
      rw [hcomp]
      exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := q.map (Int.castRingHom ℝ)) (x := beta)
    rw [Polynomial.IsRoot, heq] at hC
    exact Complex.ofReal_eq_zero.mp hC
  let bp : ℝ := (q.coeff 0 : ℝ) / beta
  have hq0R : (q.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hbp_ne : bp ≠ 0 := div_ne_zero hq0R hb.ne'
  have hq_root_bp : (q.map (Int.castRingHom ℝ)).eval bp = 0 := by
    rw [hq_quad]
    have h1 := hq_root_beta; rw [hq_quad] at h1
    dsimp only [bp]
    have hb_ne : beta ≠ 0 := hb.ne'
    field_simp [hb_ne]
    linear_combination (q.coeff 0 : ℝ) * h1
  have hbp_ne_beta : bp ≠ beta := by
    intro heq
    have hmul : (q.coeff 0 : ℝ) = beta ^ 2 := by
      have := congrArg (· * beta) heq
      dsimp only [bp] at this
      field_simp [hb.ne'] at this
      linarith
    have hrootC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
      (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp
        (by rw [hqP.2.2.1]; exact Nat.one_pos)
    have hperron : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → z ≠ (beta : ℂ) → ‖z‖ < |beta| := by
      intro z hz hzb
      have hlt := hqP.2.2.2 z ((Polynomial.mem_roots (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mpr hz) hzb
      rw [abs_of_pos hb]; linarith
    exact perron_zpow_irrational hqP.1 hq_irr (by omega) hrootC hperron (2 : ℤ) (by norm_num)
      (q.coeff 0 : ℚ) (by rw [zpow_two, Rat.cast_intCast, ← sq, hmul])
  have hbp_lt : |bp| < 1 := by
    have hC : (q.map (Int.castRingHom ℂ)).IsRoot (bp : ℂ) := by
      have hcomp : q.map (Int.castRingHom ℂ) = (q.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
        rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
      rw [Polynomial.IsRoot, hcomp]
      change Polynomial.eval (Complex.ofRealHom bp) _ = 0
      rw [Polynomial.eval_map_apply, hq_root_bp, map_zero]
    have hlt := hqP.2.2.2 (bp : ℂ) ((Polynomial.mem_roots (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mpr hC)
      (by exact_mod_cast hbp_ne_beta)
    simpa [Complex.norm_real] using hlt
  -- Construct nonzero left eigenvector `ell'` of `M` for `bp` from `det(bp • I - Mᵀ) = 0`
  have hdet0 : (Matrix.scalar (Fin 3) bp - (sigma.mat.map (Int.castRingHom ℝ))ᵀ).det = 0 := by
    have hch : (sigma.mat.map (Int.castRingHom ℝ))ᵀ.charpoly = sigma.mat.charpoly.map (Int.castRingHom ℝ) := by
      rw [Matrix.charpoly_transpose, Matrix.charpoly_map]
    have hev : (sigma.mat.map (Int.castRingHom ℝ))ᵀ.charpoly.eval bp = 0 := by
      rw [hch, hpq, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
        hq_root_bp, mul_zero]
    rw [Matrix.eval_charpoly] at hev
    exact hev
  obtain ⟨ell', hell'_ne, hell'_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = bp * ell' b := by
    intro b
    have hdiag : (Matrix.diagonal fun _ : Fin 3 => bp) *ᵥ ell' = bp • ell' := by
      ext i; simp [Matrix.mulVec_diagonal]
    have hb1 := congrFun hell'_ker b
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, hdiag, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_eq_zero] at hb1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Int.coe_castRingHom] at hb1
    calc ∑ a, ell' a * (sigma.mat a b : ℝ)
        = ∑ a, (sigma.mat a b : ℝ) * ell' a := Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = bp * ell' b := hb1.symm
  -- Prove `ell'` is injective on `im(P)`!
  have hinj' : ∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell' u = observedLength ell' v → u = v := by
    intro u v hu hv heq
    set w : Fin 3 → ℤ := u - v
    have hPw : Dsp.P *ᵥ w = w := by rw [Matrix.mulVec_sub, hu, hv]
    have hlw : observedLength ell' w = 0 := by rw [obsLen_sub, heq, sub_self]
    by_contra huv
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
    have hψw : ψZ ⬝ᵥ w = 0 := by
      have h0 : (1 - Dsp.P) *ᵥ w = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPw, sub_self]
      rw [hQ, Matrix.vecMulVec_mulVec] at h0
      obtain ⟨i, hi⟩ : ∃ i, G₀ i ≠ 0 := Function.ne_iff.mp (fun h => by
        simp [h, dotProduct] at hdot)
      have h0i := congrFun h0 i
      simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, Pi.zero_apply] at h0i
      exact (mul_eq_zero.mp h0i).resolve_right hi
    have hobsM : ∀ z : Fin 3 → ℤ, observedLength ell' (sigma.mat *ᵥ z) = bp * observedLength ell' z := by
      intro z
      unfold observedLength
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b, ∑ a, ell' a * ((sigma.mat a b : ℝ) * (z b : ℝ))
          = ∑ b, (∑ a, ell' a * (sigma.mat a b : ℝ)) * (z b : ℝ) :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ b, (bp * ell' b) * (z b : ℝ) := Finset.sum_congr rfl fun b _ => by rw [hell'_eig b]
        _ = ∑ b, bp * (ell' b * (z b : ℝ)) := Finset.sum_congr rfl fun b _ => by ring
    have hlG : observedLength ell' G₀ = 0 := by
      have h := hobsM G₀; rw [MG, obs_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hbp_ne
    have hlMw : observedLength ell' (sigma.mat *ᵥ w) = 0 := by rw [hobsM, hlw, mul_zero]
    -- Show `G₀, w, M *ᵥ w` are ℝ-linearly independent (otherwise `w` gives a rational root of `q`!)
    let v0 : Fin 3 → ℝ := fun i => (G₀ i : ℝ)
    let v1 : Fin 3 → ℝ := fun i => (w i : ℝ)
    let v2 : Fin 3 → ℝ := fun i => ((sigma.mat *ᵥ w) i : ℝ)
    have hlin : LinearIndependent ℝ (![v0, v1, v2] : Fin 3 → Fin 3 → ℝ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      have hc0 : c 0 = 0 := by
        have hdot0 : ∑ i : Fin 3, (ψZ i : ℝ) * (c 0 • v0 + c 1 • v1 + c 2 • v2) i = 0 := by
          rw [hc]; simp
        have hd0 : ∑ i : Fin 3, (ψZ i : ℝ) * v0 i = 1 := by
          have : ((ψZ ⬝ᵥ G₀ : ℤ) : ℝ) = 1 := by exact_mod_cast hdot
          simpa [dotProduct, v0] using this
        have hd1 : ∑ i : Fin 3, (ψZ i : ℝ) * v1 i = 0 := by
          have : ((ψZ ⬝ᵥ w : ℤ) : ℝ) = 0 := by exact_mod_cast hψw
          simpa [dotProduct, v1] using this
        have hd2 : ∑ i : Fin 3, (ψZ i : ℝ) * v2 i = 0 := by
          have h0 : ψZ ⬝ᵥ (sigma.mat *ᵥ w) = 0 := by rw [Matrix.dotProduct_mulVec, ψM, zero_dotProduct]
          have : ((ψZ ⬝ᵥ (sigma.mat *ᵥ w) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
          simpa [dotProduct, v2] using this
        have hexp : ∑ i : Fin 3, (ψZ i : ℝ) * (c 0 • v0 + c 1 • v1 + c 2 • v2) i =
            c 0 * (∑ i, (ψZ i : ℝ) * v0 i) + c 1 * (∑ i, (ψZ i : ℝ) * v1 i) +
            c 2 * (∑ i, (ψZ i : ℝ) * v2 i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
            Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring) (Finset.sum_congr rfl fun i _ => by ring)) (Finset.sum_congr rfl fun i _ => by ring)
        rw [hexp, hd0, hd1, hd2] at hdot0
        linarith
      rw [hc0, zero_smul, zero_add] at hc
      have hc2 : c 2 = 0 := by
        by_contra hc2_ne
        let lam : ℝ := -(c 1 / c 2)
        have hMw_eq : ∀ i, v2 i = lam * v1 i := by
          intro i
          have hi := congrFun hc i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          dsimp only [lam]; field_simp [hc2_ne]; linarith
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
        have hlam_rat : lam = (((sigma.mat *ᵥ w) i₀ : ℚ) / (w i₀ : ℚ) : ℚ) := by
          have hi := hMw_eq i₀
          have hwi : (w i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
          dsimp only [v1, v2] at hi
          field_simp [hwi]; linarith
        -- `q(M) *ᵥ w = 0` gives `q(lam) = 0`!
        have hqM_w : aeval sigma.mat q *ᵥ w = 0 := by
          rw [← hPw, Matrix.mulVec_mulVec, (Dsp.q0_peaks (by rw [pow_one]; exact hpq) hq0).1,
            Matrix.zero_mulVec]
        have hq_c2 : q.coeff 2 = 1 := by
          have := hqP.1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg_q] at this
        have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
          conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hdeg_q]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
            pow_zero, mul_one, pow_one, hq_c2, map_one, one_mul]
        have hM2w : ((sigma.mat ^ 2 *ᵥ w) i₀ : ℝ) = lam ^ 2 * v1 i₀ := by
          have h1 : (sigma.mat ^ 2 *ᵥ w) = sigma.mat *ᵥ (sigma.mat *ᵥ w) := by
            rw [sq, Matrix.mulVec_mulVec]
          rw [h1]
          have h2 : ∑ j, (sigma.mat i₀ j : ℝ) * ((sigma.mat *ᵥ w) j : ℝ) =
              lam * ∑ j, (sigma.mat i₀ j : ℝ) * (w j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have := hMw_eq j; dsimp only [v1, v2] at this; rw [this]; ring
          have h3 : ∑ j, (sigma.mat i₀ j : ℝ) * (w j : ℝ) = v2 i₀ := by
            dsimp only [v2]; simp [Matrix.mulVec, dotProduct]
          have h4 : ((sigma.mat *ᵥ (sigma.mat *ᵥ w)) i₀ : ℝ) =
              ∑ j, (sigma.mat i₀ j : ℝ) * ((sigma.mat *ᵥ w) j : ℝ) := by
            simp [Matrix.mulVec, dotProduct]
          rw [h4, h2, h3, hMw_eq i₀]; ring
        have hq_lam : (q.map (Int.castRingHom ℝ)).eval lam = 0 := by
          rw [hq_quad]
          have hqM_exp : aeval sigma.mat q *ᵥ w =
              q.coeff 0 • w + q.coeff 1 • (sigma.mat *ᵥ w) + (sigma.mat ^ 2 *ᵥ w) := by
            conv_lhs => rw [hq_eq]
            rw [map_add, map_add, map_mul, map_pow, aeval_C, aeval_C, aeval_X,
              Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              smul_mul_assoc, one_mul, Matrix.smul_mulVec]
          have h0 : (((q.coeff 0 • w + q.coeff 1 • (sigma.mat *ᵥ w) + (sigma.mat ^ 2 *ᵥ w) : Fin 3 → ℤ) i₀) : ℝ) = 0 := by
            rw [← hqM_exp, hqM_w]; simp
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at h0
          rw [hM2w] at h0
          have h2 := hMw_eq i₀; dsimp only [v1, v2] at h2
          have hwi : (w i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
          have hfac : (lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ)) * (w i₀ : ℝ) = 0 := by
            dsimp only [v1] at h0
            linear_combination h0 - (q.coeff 1 : ℝ) * h2
          exact (mul_eq_zero.mp hfac).resolve_right hwi
        -- A rational root of monic `q ∈ ℤ[X]` contradicts `Irreducible q` of degree 2!
        let rQ : ℚ := ((sigma.mat *ᵥ w) i₀ : ℚ) / (w i₀ : ℚ)
        have hqQ : (q.map (Int.castRingHom ℚ)).IsRoot rQ := by
          have hcomp : q.map (Int.castRingHom ℝ) = (q.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
            rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
          have hev := Polynomial.eval_map_apply (f := Rat.castHom ℝ) (p := q.map (Int.castRingHom ℚ)) (x := rQ)
          simp only [Rat.coe_castHom] at hev
          rw [← hcomp, ← hlam_rat, hq_lam] at hev
          exact Rat.cast_eq_zero.mp hev.symm
        have hirrQ : Irreducible (q.map (Int.castRingHom ℚ)) :=
          (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hqP.1.isPrimitive).mp hq_irr
        obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hqQ
        rcases hirrQ.isUnit_or_isUnit hs with hu | hu
        · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_X_sub_C] at hdeg1; norm_num at hdeg1
        · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hdeg_eq := congrArg Polynomial.natDegree hs
          rw [hqP.1.natDegree_map, hdeg_q, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero rQ) hu.ne_zero,
            Polynomial.natDegree_X_sub_C, hdeg0] at hdeg_eq
          omega
      rw [hc2, zero_smul, add_zero] at hc
      have hv1_ne : v1 ≠ 0 := fun h0 => hw_ne (funext fun i => Int.cast_eq_zero.mp (congrFun h0 i))
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hv1_ne
      intro j; fin_cases j <;> [exact hc0; exact hc1; exact hc2]
    -- `ell'` annihilates a basis of `ℝ³`, so `ell' = 0`!
    let B := basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
    apply hell'_ne
    funext i
    have hrep := (B.sum_repr (Pi.single i (1 : ℝ))).symm
    have hdot_all : ∀ k : Fin 3, ∑ a, ell' a * B k a = 0 := fun k => by
      fin_cases k
      · simpa [B, v0, observedLength] using hlG
      · simpa [B, v1, observedLength] using hlw
      · simpa [B, v2, observedLength] using hlMw
    have hsum : ∑ a, ell' a * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) a = 0 := by
      conv_lhs => rw [hrep]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      calc ∑ a, ell' a * (B.repr (Pi.single i 1) k * B k a)
          = B.repr (Pi.single i 1) k * ∑ a, ell' a * B k a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hdot_all k, mul_zero]
    rw [Finset.sum_eq_single i] at hsum
    · simpa using hsum
    · intro a _ hai; simp [Pi.single_eq_of_ne hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨ell', hell'_ne, hbp_lt, hell'_eig, hinj'⟩

/-- **Unconditional `ell'`-moment positivity & `beta`-eigenvector theorem (no primitivity, no unit assumption)**:
for any 3-letter split Pisot eigenchain with `r(1) = q(0)`, `Xhat(1) = 0`, `(projSubLau Dsp).det ≠ 0`,
and contracting left eigenvector `ell'` injective on `im(P)`, `moment ell' Xhat` is a nonzero right
`beta`-eigenvector of `M_ℝ` of STRICT UNIFORM SIGN (`v_beta > 0`, `moment ell' Xhat = c_p • v_beta`, `c_p ≠ 0`). -/
theorem moment_ell'_eigen_beta_strict_sign {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ ψZ : Fin 3 → ℤ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    (hdot : ψZ ⬝ᵥ G₀ = 1) (ψM : ψZ ᵥ* sigma.mat = 0) (MG : sigma.mat *ᵥ G₀ = 0)
    {r : Lau 3} {Xhat : Fin 3 → Lau 3}
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hXhat : Xhat ≠ 0) (hdet : (projSubLau Dsp).det ≠ 0)
    (heig : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    (hevr : taylorCoeff ell 0 r = (q.coeff 0 : ℝ))
    (hevX : ∀ i, taylorCoeff ell 0 (Xhat i) = 0)
    (ell' : Fin 3 → ℝ) (hell'_ne : ell' ≠ 0) (hbp_lt : |(q.coeff 0 : ℝ) / beta| < 1)
    (hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = ((q.coeff 0 : ℝ) / beta) * ell' b)
    (hinj' : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → observedLength ell' u = observedLength ell' v → u = v) :
    ∃ (v_beta : Fin 3 → ℝ) (c_p : ℝ),
      (∀ i, 0 < v_beta i) ∧
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta = beta • v_beta ∧
      c_p ≠ 0 ∧ moment ell' Xhat = c_p • v_beta := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have hqne : q ≠ 0 := by intro h0; rw [h0] at hq0; simp at hq0
  have hdeg_q : q.natDegree = 2 := by
    have hdegM : sigma.mat.charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    rw [hpq, Polynomial.natDegree_X_mul hqne] at hdegM; omega
  have hqP : IsPisotPoly q beta := by
    have hmon : q.Monic := by
      have hm := Matrix.charpoly_monic sigma.mat
      rw [hpq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hm
      exact hm
    have hX_ne_b : (beta : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hCeq : sigma.mat.charpoly.map (Int.castRingHom ℂ) = X * q.map (Int.castRingHom ℂ) := by
      rw [hpq, Polynomial.map_mul, Polynomial.map_X]
    refine ⟨hmon, expands, ?_, ?_⟩
    · have h1 := pisot.2.2.1
      have hrmX : (X : ℂ[X]).rootMultiplicity (beta : ℂ) = 0 := by
        rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.rootMultiplicity_X_sub_C, if_neg hX_ne_b]
      rw [hCeq, Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        hrmX, zero_add] at h1
      exact h1
    · intro z hz hzb
      refine pisot.2.2.2 z ?_ hzb
      rw [hCeq, Polynomial.mem_roots (mul_ne_zero X_ne_zero (hmon.map _).ne_zero),
        Polynomial.IsRoot, Polynomial.eval_mul,
        (Polynomial.mem_roots (hmon.map _).ne_zero).mp hz, mul_zero]
  have hq_irr : Irreducible q := irreducible_of_pisot_deg_two hqP hdeg_q hq0
  have hq_c2 : q.coeff 2 = 1 := by
    have := hqP.1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg_q] at this
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hdeg_q]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, mul_one, pow_one, hq_c2, map_one, one_mul]
  have hq_quad : ∀ x : ℝ, (q.map (Int.castRingHom ℝ)).eval x =
      x ^ 2 + (q.coeff 1 : ℝ) * x + (q.coeff 0 : ℝ) := by
    intro x
    conv_lhs => rw [hq_eq]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]; ring
  have hq_root_beta : (q.map (Int.castRingHom ℝ)).eval beta = 0 := by
    have hC : (q.map (Int.castRingHom ℂ)).IsRoot (beta : ℂ) :=
      (Polynomial.rootMultiplicity_pos (hqP.1.map (Int.castRingHom ℂ)).ne_zero).mp
        (by rw [hqP.2.2.1]; exact Nat.one_pos)
    have heq : (q.map (Int.castRingHom ℂ)).eval (beta : ℂ) =
        (((q.map (Int.castRingHom ℝ)).eval beta : ℝ) : ℂ) := by
      have hcomp : q.map (Int.castRingHom ℂ) = (q.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
        rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
      rw [hcomp]
      exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := q.map (Int.castRingHom ℝ)) (x := beta)
    rw [Polynomial.IsRoot, heq] at hC
    exact Complex.ofReal_eq_zero.mp hC
  set bp : ℝ := (q.coeff 0 : ℝ) / beta
  have hq0R : (q.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hbp_ne : bp ≠ 0 := div_ne_zero hq0R hb.ne'
  have hbp_ne_beta : bp ≠ beta := by
    intro h; rw [h, abs_of_pos hb] at hbp_lt; linarith
  -- Integer root impossibility helper for irreducible degree-2 `q`.
  have hno_int_root : ∀ z : ℤ, (q.map (Int.castRingHom ℝ)).eval (z : ℝ) ≠ 0 := by
    intro z hz
    have hqQ : (q.map (Int.castRingHom ℚ)).IsRoot (z : ℚ) := by
      have hcomp : q.map (Int.castRingHom ℝ) = (q.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
        rw [Polynomial.map_map]; exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)
      have hev := Polynomial.eval_map_apply (f := Rat.castHom ℝ) (p := q.map (Int.castRingHom ℚ)) (x := (z : ℚ))
      simp only [Rat.coe_castHom, Rat.cast_intCast] at hev
      rw [← hcomp, hz] at hev
      exact Rat.cast_eq_zero.mp hev.symm
    have hirrQ : Irreducible (q.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hqP.1.isPrimitive).mp hq_irr
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hqQ
    rcases hirrQ.isUnit_or_isUnit hs with hu | hu
    · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg1; norm_num at hdeg1
    · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_eq := congrArg Polynomial.natDegree hs
      rw [hqP.1.natDegree_map, hdeg_q, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (z : ℚ)) hu.ne_zero,
        Polynomial.natDegree_X_sub_C, hdeg0] at hdeg_eq; omega
  -- Step 1: Taylor transfer along `ell'`.
  have hobsM : ∀ v : Fin 3 → ℤ, observedLength ell' (sigma.mat *ᵥ v) = bp * observedLength ell' v := by
    intro v
    unfold observedLength
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, ell' a * ((sigma.mat a b : ℝ) * (v b : ℝ))
        = ∑ b, (∑ a, ell' a * (sigma.mat a b : ℝ)) * (v b : ℝ) :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b, (bp * ell' b) * (v b : ℝ) := Finset.sum_congr rfl fun b _ => by rw [hell'_eig b]
      _ = ∑ b, bp * (ell' b * (v b : ℝ)) := Finset.sum_congr rfl fun b _ => by ring
  have htaylor_zero_indep : ∀ (f : Lau 3), taylorCoeff ell' 0 f = taylorCoeff ell 0 f := fun f => by
    simp [taylorCoeff, ev]
  have hevr' : taylorCoeff ell' 0 r = (q.coeff 0 : ℝ) := by rw [htaylor_zero_indep, hevr]
  have hevX' : ∀ i, taylorCoeff ell' 0 (Xhat i) = 0 := fun i => by rw [htaylor_zero_indep, hevX i]
  have h_mu_taylor : ∀ (m : ℕ) (f : Lau 3), taylorCoeff ell' m (mu sigma 1 f) = bp ^ m * taylorCoeff ell' m f := by
    intro m f
    conv_lhs => rw [expand f]
    conv_rhs => rw [expand f]
    rw [map_sum, taylorCoeff_sum, taylorCoeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mu_single, taylorCoeff_single, taylorCoeff_single]
    have hM1 : (sigma.mat ^ 1) *ᵥ v = sigma.mat *ᵥ v := by rw [pow_one]
    rw [hM1, hobsM v, mul_pow]; ring
  have h_sub_0 : ∀ i j, taylorCoeff ell' 0 (projSubLau Dsp i j) = (sigma.mat i j : ℝ) := fun i j => by
    rw [htaylor_zero_indep, taylorCoeff_zero_projSubLau lengths hb Dsp]
  -- Step 2: `Xhat ≠ 0` and `hinj'` imply `∃ m i, taylorCoeff ell' m (Xhat i) ≠ 0`.
  have hex_taylor : ∃ m : ℕ, ∃ i : Fin 3, taylorCoeff ell' m (Xhat i) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, Xhat i₀ ≠ 0 := Function.ne_iff.mp hXhat
    obtain ⟨v₀, hv₀⟩ := lau_support_nonempty hi₀
    let Q : ℝ[X] := ∏ u ∈ (Xhat i₀).coeff.support.erase v₀, (X - C (observedLength ell' u))
    have hQ0 : Q.eval (observedLength ell' v₀) ≠ 0 := by
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro heq
      have hu_supp : u ∈ (Xhat i₀).coeff.support := Finset.mem_of_mem_erase hu
      have hinj := hinj' v₀ u
        (Dsp.projLau_support (by rw [fXhat i₀]; exact Finsupp.mem_support_iff.mp hv₀))
        (Dsp.projLau_support (by rw [fXhat i₀]; exact Finsupp.mem_support_iff.mp hu_supp)) heq
      exact (Finset.mem_erase.mp hu).1 hinj.symm
    have hQother : ∀ u ∈ (Xhat i₀).coeff.support, u ≠ v₀ → Q.eval (observedLength ell' u) = 0 := by
      intro u hu hne
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hu⟩) (by simp)
    have hsum_ne : ∑ v ∈ (Xhat i₀).coeff.support, ((Xhat i₀).coeff v : ℝ) * Q.eval (observedLength ell' v) ≠ 0 := by
      rw [Finset.sum_eq_single v₀]
      · exact mul_ne_zero (by exact_mod_cast Finsupp.mem_support_iff.mp hv₀) hQ0
      · intro u hu hne; rw [hQother u hu hne, mul_zero]
      · intro h; exact absurd hv₀ h
    by_contra! hall
    apply hsum_ne
    have hQexp : ∀ x : ℝ, Q.eval x = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * x ^ j := fun x =>
      Polynomial.eval_eq_sum_range x
    simp_rw [hQexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := hall j i₀
    unfold taylorCoeff ev at hj
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h0 : ∑ v ∈ (Xhat i₀).coeff.support, ((Xhat i₀).coeff v : ℝ) * observedLength ell' v ^ j = 0 :=
      (div_eq_zero_iff.mp hj).resolve_right hfac
    calc ∑ v ∈ (Xhat i₀).coeff.support, ((Xhat i₀).coeff v : ℝ) * (Q.coeff j * observedLength ell' v ^ j)
        = Q.coeff j * ∑ v ∈ (Xhat i₀).coeff.support, ((Xhat i₀).coeff v : ℝ) * observedLength ell' v ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  -- Step 3: Minimal order `kX` MUST be `1`!
  set kX : ℕ := Nat.find hex_taylor
  have hkX_ne : ∃ i, taylorCoeff ell' kX (Xhat i) ≠ 0 := Nat.find_spec hex_taylor
  have hkX_lt : ∀ t < kX, ∀ i, taylorCoeff ell' t (Xhat i) = 0 := fun t ht i => by
    by_contra hne; exact Nat.find_min hex_taylor ht ⟨i, hne⟩
  have hkX_pos : 1 ≤ kX := by
    by_contra h0; push Not at h0
    have hk0 : kX = 0 := by omega
    obtain ⟨i, hi⟩ := hkX_ne; rw [hk0] at hi; exact hi (hevX' i)
  let vk : Fin 3 → ℝ := fun i => taylorCoeff ell' kX (Xhat i)
  have hvk_ne : vk ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hkX_ne; exact hi (congrFun h0 i)
  have heig_mat : ∀ i, ∑ j, projSubLau Dsp i j * mu sigma 1 (Xhat j) = r * Xhat i := by
    intro i
    have h1 := congrFun heig i
    rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i] at h1
    simpa only [SplitData.projChain, fXhat, Pi.smul_apply, smul_eq_mul] using h1
  have hvk_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ vk = ((q.coeff 0 : ℝ) / bp ^ kX) • vk := by
    funext i
    have hT := congrArg (taylorCoeff ell' kX) (heig_mat i)
    rw [taylorCoeff_sum, taylorCoeff_mul] at hT
    have hRHS : ∑ a ∈ Finset.range (kX + 1), taylorCoeff ell' a r * taylorCoeff ell' (kX - a) (Xhat i) =
        (q.coeff 0 : ℝ) * vk i := by
      rw [Finset.sum_eq_single 0]
      · simp [hevr', vk]
      · intro a ha ha0
        have hlt : kX - a < kX := by omega
        rw [hkX_lt (kX - a) hlt i, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ kX)) h
    have hLHS : ∑ j, taylorCoeff ell' kX (projSubLau Dsp i j * mu sigma 1 (Xhat j)) =
        bp ^ kX * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ vk) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [taylorCoeff_mul, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, h_sub_0, h_mu_taylor]
        simp only [Matrix.map_apply, Int.coe_castRingHom, vk]; ring
      · intro a ha ha0
        have hlt : kX - a < kX := by omega
        rw [h_mu_taylor, hkX_lt (kX - a) hlt j, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ kX)) h
    rw [hLHS, hRHS] at hT
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbp_pow_ne : bp ^ kX ≠ 0 := pow_ne_zero kX hbp_ne
    field_simp [hbp_pow_ne]; linarith
  -- Any real eigenvalue `lam` of `M_ℝ` satisfies `lam = 0 ∨ q(lam) = 0`, hence `lam ∈ {0, beta, bp}`.
  have heig_root : ∀ (lam : ℝ) (w : Fin 3 → ℝ), w ≠ 0 →
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ w = lam • w →
      lam = 0 ∨ lam = beta ∨ lam = bp := by
    intro lam w hw hMw
    let MR : Matrix (Fin 3) (Fin 3) ℝ := sigma.mat.map (Int.castRingHom ℝ)
    have hch : aeval MR (sigma.mat.charpoly.map (Int.castRingHom ℝ)) = 0 := by
      have hmap : sigma.mat.charpoly.map (Int.castRingHom ℝ) = MR.charpoly :=
        (Matrix.charpoly_map sigma.mat (Int.castRingHom ℝ)).symm
      rw [hmap]
      exact Matrix.aeval_self_charpoly MR
    have hpow : ∀ m : ℕ, (MR ^ m) *ᵥ w = (lam ^ m) • w := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMw, smul_smul, pow_succ]
    have hM1 : MR *ᵥ w = lam • w := hMw
    have hM2 : (MR ^ 2) *ᵥ w = (lam ^ 2) • w := hpow 2
    have hM3 : (MR ^ 3) *ᵥ w = (lam ^ 3) • w := hpow 3
    have hpq_exp : sigma.mat.charpoly = C (q.coeff 0) * X + C (q.coeff 1) * X ^ 2 + X ^ 3 := by
      conv_lhs => rw [hpq, hq_eq]
      ring
    have heval_w : (lam * (lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ))) • w = 0 := by
      have h0 : aeval MR (sigma.mat.charpoly.map (Int.castRingHom ℝ)) *ᵥ w = 0 := by
        rw [hch, Matrix.zero_mulVec]
      rw [hpq_exp] at h0
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_add, map_mul, map_pow, aeval_C, aeval_X, Int.coe_castRingHom,
        Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
        smul_mul_assoc, one_mul, hM1, hM2, hM3] at h0
      have heq : (lam * (lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ))) • w =
          (q.coeff 0 : ℝ) • (lam • w) + (q.coeff 1 : ℝ) • (lam ^ 2 • w) + lam ^ 3 • w := by
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact h0
    have hpoly : lam * (lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ)) = 0 :=
      (smul_eq_zero.mp heval_w).resolve_right hw
    rcases mul_eq_zero.mp hpoly with h0 | hq0'
    · left; exact h0
    · right
      have hfac : (lam - beta) * (lam - bp) = lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ) := by
        rw [hq_quad] at hq_root_beta
        have hq1 : (q.coeff 1 : ℝ) = -(beta + bp) := by
          dsimp only [bp]; field_simp [hb.ne']; linarith
        rw [hq1]; dsimp only [bp]; field_simp [hb.ne']; ring
      rw [← hfac] at hq0'
      rcases mul_eq_zero.mp hq0' with h1 | h2
      · left; linarith
      · right; linarith
  have hkX_eq_one : kX = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ kX := by omega
    set lam : ℝ := (q.coeff 0 : ℝ) / bp ^ kX
    have hlam_abs : beta < |lam| := by
      have h1 : lam = beta / bp ^ (kX - 1) := by
        have hk : kX = 1 + (kX - 1) := by omega
        conv_lhs => rw [show lam = (q.coeff 0 : ℝ) / bp ^ kX from rfl, hk, pow_add, pow_one]
        dsimp only [bp]; field_simp [hb.ne', hq0R, hbp_ne]
      rw [h1, abs_div, abs_of_pos hb, abs_pow]
      have hpow_pos : 0 < |bp| ^ (kX - 1) := pow_pos (abs_pos.mpr hbp_ne) _
      have hpow_lt : |bp| ^ (kX - 1) < 1 := pow_lt_one₀ (abs_nonneg bp) hbp_lt (by omega)
      rw [lt_div_iff₀ hpow_pos]; linarith [mul_lt_mul_of_pos_left hpow_lt hb]
    rcases heig_root lam vk hvk_ne hvk_eig with h0 | h1 | h2
    · rw [h0, abs_zero] at hlam_abs; linarith
    · rw [h1, abs_of_pos hb] at hlam_abs; linarith
    · rw [h2] at hlam_abs; linarith
  -- Hence `moment ell' Xhat` is a nonzero `beta`-eigenvector of `M_ℝ`!
  have hvk_eq_mom : vk = moment ell' Xhat := by
    funext i; dsimp only [vk]; rw [hkX_eq_one, taylorCoeff_one_idx]; rfl
  have hmom_ne : moment ell' Xhat ≠ 0 := by rw [← hvk_eq_mom]; exact hvk_ne
  have hmom_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell' Xhat = beta • moment ell' Xhat := by
    rw [← hvk_eq_mom, hvk_eig, hkX_eq_one, pow_one]
    refine congrArg (· • vk) ?_; dsimp only [bp]; field_simp [hb.ne', hq0R]
  -- Step 4: `M_ℝ *ᵥ |moment ell' Xhat| = beta • |moment ell' Xhat|` via `ell`-dot-product!
  let v : Fin 3 → ℝ := moment ell' Xhat
  let v_abs : Fin 3 → ℝ := fun i => |v i|
  have hv_abs_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_abs = beta • v_abs := by
    have hrow_le : ∀ i : Fin 3, beta * v_abs i ≤ ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_abs) i := by
      intro i
      have hi := congrFun hmom_eig i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc beta * |v i| = |beta * v i| := by rw [abs_mul, abs_of_pos hb]
        _ = |∑ j, (sigma.mat i j : ℝ) * v j| := by rw [← hi]
        _ ≤ ∑ j, |(sigma.mat i j : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, (sigma.mat i j : ℝ) * |v j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_nonneg (by exact_mod_cast sigma.mat_nonneg i j)]
    have hsum_eq : ∑ i : Fin 3, ell i * (((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_abs) i - beta * v_abs i) = 0 := by
      have h1 : ∑ i : Fin 3, ell i * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_abs) i =
          beta * ∑ j : Fin 3, ell j * v_abs j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ j, ∑ i, ell i * ((sigma.mat i j : ℝ) * v_abs j)
            = ∑ j, (∑ i, ell i * (sigma.mat i j : ℝ)) * v_abs j :=
              Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, (beta * ell j) * v_abs j := Finset.sum_congr rfl fun j _ => by
              rw [← lengths.2 j, mul_comm (ell j) beta]
          _ = ∑ j, beta * (ell j * v_abs j) := Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i : Fin 3, ell i * (beta * v_abs i) = beta * ∑ i : Fin 3, ell i * v_abs i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    funext i
    have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ ell a * (((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_abs) a - beta * v_abs a) := fun a _ =>
      mul_nonneg (lengths.1 a).le (sub_nonneg.mpr (hrow_le a))
    have h0i := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq i (Finset.mem_univ i)
    have hsub0 := (mul_eq_zero.mp h0i).resolve_left (lengths.1 i).ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  -- Step 5: `{ψZ_ℝ, ell, ell'}` is a basis of `ℝ³`, so the `beta`-eigenspace is 1-dimensional!
  let ψR : Fin 3 → ℝ := fun i => (ψZ i : ℝ)
  have hψR_ne : ψR ≠ 0 := fun h0 => by
    have : ψZ = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun h0 i)
    rw [this, zero_dotProduct] at hdot; norm_num at hdot
  have hψR_eig : ∀ b, ∑ a, ψR a * (sigma.mat a b : ℝ) = 0 := fun b => by
    have h := congrFun ψM b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
    have : ((∑ a, ψZ a * sigma.mat a b : ℤ) : ℝ) = 0 := by exact_mod_cast h
    simpa [ψR] using this
  have hell_eig : ∀ b, ∑ a, ell a * (sigma.mat a b : ℝ) = beta * ell b := fun b => by
    rw [← lengths.2 b, mul_comm]
  have hell_ne : ell ≠ 0 := fun h0 => (lengths.1 0).ne' (congrFun h0 0)
  have hlin_left : LinearIndependent ℝ (![ψR, ell, ell'] : Fin 3 → Fin 3 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc
    have hmul_row : ∀ (f : Fin 3 → ℝ) (lam : ℝ), (∀ b, ∑ a, f a * (sigma.mat a b : ℝ) = lam * f b) →
        ∀ b, ∑ a, f a * (sigma.mat a b : ℝ) = lam * f b := fun _ _ h => h
    have hcM1 : c 1 • (beta • ell) + c 2 • (bp • ell') = 0 := by
      funext b
      have h0 : ∑ a : Fin 3, (c 0 • ψR + c 1 • ell + c 2 • ell') a * (sigma.mat a b : ℝ) = 0 := by
        rw [hc]; simp
      have hexp : ∑ a : Fin 3, (c 0 • ψR + c 1 • ell + c 2 • ell') a * (sigma.mat a b : ℝ) =
          c 0 * (∑ a, ψR a * (sigma.mat a b : ℝ)) +
          c 1 * (∑ a, ell a * (sigma.mat a b : ℝ)) +
          c 2 * (∑ a, ell' a * (sigma.mat a b : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => by ring) (Finset.sum_congr rfl fun a _ => by ring)) (Finset.sum_congr rfl fun a _ => by ring)
      rw [hexp, hψR_eig b, hell_eig b, hell'_eig b, mul_zero, zero_add] at h0
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0
    have hcM2 : c 1 • (beta ^ 2 • ell) + c 2 • (bp ^ 2 • ell') = 0 := by
      funext b
      have h0 : ∑ a : Fin 3, (c 1 • (beta • ell) + c 2 • (bp • ell')) a * (sigma.mat a b : ℝ) = 0 := by
        rw [hcM1]; simp
      have hexp : ∑ a : Fin 3, (c 1 • (beta • ell) + c 2 • (bp • ell')) a * (sigma.mat a b : ℝ) =
          (c 1 * beta) * (∑ a, ell a * (sigma.mat a b : ℝ)) +
          (c 2 * bp) * (∑ a, ell' a * (sigma.mat a b : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => by ring) (Finset.sum_congr rfl fun a _ => by ring)
      rw [hexp, hell_eig b, hell'_eig b] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have hc2 : c 2 = 0 := by
      have hsub : (c 2 * bp * (bp - beta)) • ell' = 0 := by
        funext i
        have h1 := congrFun hcM1 i
        have h2 := congrFun hcM2 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
        linear_combination h2 - beta * h1
      have hcoef := (smul_eq_zero.mp hsub).resolve_right hell'_ne
      have hne : bp * (bp - beta) ≠ 0 := mul_ne_zero hbp_ne (sub_ne_zero.mpr hbp_ne_beta)
      have hfac : c 2 * (bp * (bp - beta)) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right hne
    rw [hc2, zero_smul, add_zero] at hcM1
    have hc1 : c 1 = 0 := by
      have h1 : (c 1 * beta) • ell = 0 := by
        funext i; have hi := congrFun hcM1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hell_ne)).resolve_right hb.ne'
    rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hψR_ne
    intro j; fin_cases j <;> [exact hc0; exact hc1; exact hc2]
  have hbeta_eig_zero_of_dot : ∀ u : Fin 3 → ℝ,
      (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ u = beta • u → ell ⬝ᵥ u = 0 → u = 0 := by
    intro u hu hdot_ell
    have hdot_ψ : ψR ⬝ᵥ u = 0 := by
      have h1 : beta * (ψR ⬝ᵥ u) = 0 := by
        calc beta * (ψR ⬝ᵥ u) = ψR ⬝ᵥ (beta • u) := by
              simp [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ψR ⬝ᵥ ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ u) := by rw [← hu]
          _ = ∑ j, (∑ i, ψR i * (sigma.mat i j : ℝ)) * u j := by
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hψR_eig j, zero_mul]
      exact (mul_eq_zero.mp h1).resolve_left hb.ne'
    have hdot_ell' : ell' ⬝ᵥ u = 0 := by
      have h1 : beta * (ell' ⬝ᵥ u) = bp * (ell' ⬝ᵥ u) := by
        calc beta * (ell' ⬝ᵥ u) = ell' ⬝ᵥ (beta • u) := by
              simp [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ell' ⬝ᵥ ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ u) := by rw [← hu]
          _ = ∑ j, (∑ i, ell' i * (sigma.mat i j : ℝ)) * u j := by
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, (bp * ell' j) * u j := Finset.sum_congr rfl fun j _ => by rw [hell'_eig j]
          _ = bp * (ell' ⬝ᵥ u) := by simp [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : (bp - beta) * (ell' ⬝ᵥ u) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hbp_ne_beta)
    let B := basisOfLinearIndependentOfCardEqFinrank hlin_left (by simp)
    funext i
    have hrep := (B.sum_repr (Pi.single i (1 : ℝ))).symm
    have hdot_B : ∀ k : Fin 3, B k ⬝ᵥ u = 0 := fun k => by
      fin_cases k
      · simpa [B] using hdot_ψ
      · simpa [B] using hdot_ell
      · simpa [B] using hdot_ell'
    have hsum : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ u = 0 := by
      rw [hrep]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      calc ∑ a, B.repr (Pi.single i 1) k * B k a * u a
          = B.repr (Pi.single i 1) k * (B k ⬝ᵥ u) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hdot_B k, mul_zero]
    rw [dotProduct, Finset.sum_eq_single i] at hsum
    · simpa using hsum
    · intro a _ hai; simp [Pi.single_eq_of_ne hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Step 6: `v = c_p • v_abs` with `c_p ≠ 0`, and `∀ i, 0 < v_abs i` via `hdet`!
  have hell_v_ne : ell ⬝ᵥ v ≠ 0 := fun h0 => hmom_ne (hbeta_eig_zero_of_dot v hmom_eig h0)
  have hell_vabs_pos : 0 < ell ⬝ᵥ v_abs := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hmom_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (lengths.1 i).le (abs_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (lengths.1 i₀) (abs_pos.mpr hi₀)⟩
  set c_p : ℝ := (ell ⬝ᵥ v) / (ell ⬝ᵥ v_abs)
  have hc_p_ne : c_p ≠ 0 := div_ne_zero hell_v_ne hell_vabs_pos.ne'
  have hv_eq_cp : v = c_p • v_abs := by
    have hu_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ (v - c_p • v_abs) = beta • (v - c_p • v_abs) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hmom_eig, hv_abs_eig, smul_sub, smul_comm]
    have hu_dot : ell ⬝ᵥ (v - c_p • v_abs) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      dsimp only [c_p]; field_simp [hell_vabs_pos.ne']; ring
    exact sub_eq_zero.mp (hbeta_eig_zero_of_dot _ hu_eig hu_dot)
  have hv_abs_pos : ∀ i : Fin 3, 0 < v_abs i := by
    intro i₀
    by_contra hle
    have hv0 : v i₀ = 0 := by
      have h0 : |v i₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      exact abs_eq_zero.mp h0
    have hrow_zero : ∀ j : Fin 3, v j ≠ 0 → sigma.mat i₀ j = 0 := by
      intro j hj
      have hi := congrFun hv_abs_eig i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Pi.smul_apply, smul_eq_mul, v_abs, hv0, abs_zero, mul_zero] at hi
      have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (sigma.mat i₀ a : ℝ) * |v a| :=
        fun a _ => mul_nonneg (by exact_mod_cast sigma.mat_nonneg i₀ a) (abs_nonneg _)
      have h0j := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hi j (Finset.mem_univ j)
      have hm0 : (sigma.mat i₀ j : ℝ) = 0 := (mul_eq_zero.mp h0j).resolve_right (abs_pos.mpr hj).ne'
      exact Int.cast_eq_zero.mp hm0
    -- Either `∃ j ≠ i₀` with `v j = 0` (so at most one `j` has `v j ≠ 0`, forcing `beta ∈ ℤ`),
    -- or `∀ j ≠ i₀, v j ≠ 0` (so row `i₀` has only diagonal entry `sigma.mat i₀ i₀`, which must be `0`, forcing `det(A_P) = 0`!).
    by_cases hall : ∀ j : Fin 3, j ≠ i₀ → v j ≠ 0
    · have hoff : ∀ j : Fin 3, j ≠ i₀ → sigma.mat i₀ j = 0 := fun j hj => hrow_zero j (hall j hj)
      have hdiag0 : sigma.mat i₀ i₀ = 0 := by
        by_contra hd_ne
        -- `Pi.single i₀ 1` is a left eigenvector of `M_ℝ` with eigenvalue `sigma.mat i₀ i₀ ∈ ℤ`!
        let e : Fin 3 → ℝ := Pi.single i₀ 1
        have he_ne : e ≠ 0 := fun h => by
          have := congrFun h i₀; simp [e] at this
        -- So `sigma.mat i₀ i₀` is an eigenvalue of `M_ℝᵀ`, hence a root of `charpoly M = X * q`!
        have he_eig : (sigma.mat.map (Int.castRingHom ℝ))ᵀ *ᵥ e = (sigma.mat i₀ i₀ : ℝ) • e := by
          funext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
            Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul, e]
          rw [Finset.sum_eq_single i₀]
          · by_cases hji : j = i₀
            · subst hji; simp
            · rw [hoff j hji, Int.cast_zero, zero_mul, Pi.single_eq_of_ne hji, mul_zero]
          · intro a _ hai; rw [Pi.single_eq_of_ne hai, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        let lam : ℝ := (sigma.mat i₀ i₀ : ℝ)
        let MT : Matrix (Fin 3) (Fin 3) ℝ := (sigma.mat.map (Int.castRingHom ℝ))ᵀ
        have hchT : aeval MT (sigma.mat.charpoly.map (Int.castRingHom ℝ)) = 0 := by
          have hmap : sigma.mat.charpoly.map (Int.castRingHom ℝ) = MT.charpoly := by
            dsimp only [MT]; rw [Matrix.charpoly_transpose]
            exact (Matrix.charpoly_map sigma.mat (Int.castRingHom ℝ)).symm
          rw [hmap]
          exact Matrix.aeval_self_charpoly MT
        have hpow : ∀ m : ℕ, (MT ^ m) *ᵥ e = (lam ^ m) • e := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he_eig, smul_smul, pow_succ]
        have hpq_exp : sigma.mat.charpoly = C (q.coeff 0) * X + C (q.coeff 1) * X ^ 2 + X ^ 3 := by
          conv_lhs => rw [hpq, hq_eq]
          ring
        have h0 : aeval MT (sigma.mat.charpoly.map (Int.castRingHom ℝ)) *ᵥ e = 0 := by
          rw [hchT, Matrix.zero_mulVec]
        rw [hpq_exp] at h0
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, map_add, map_mul, map_pow, aeval_C, aeval_X, Int.coe_castRingHom,
          Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
          smul_mul_assoc, one_mul, hpow 2, hpow 3] at h0
        have he1 : MT *ᵥ e = lam • e := he_eig
        rw [he1] at h0
        have heq : (lam * (lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ))) • e =
            (q.coeff 0 : ℝ) • (lam • e) + (q.coeff 1 : ℝ) • (lam ^ 2 • e) + lam ^ 3 • e := by
          funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [← heq] at h0
        have hpoly := (smul_eq_zero.mp h0).resolve_right he_ne
        have hq_lam : lam ^ 2 + (q.coeff 1 : ℝ) * lam + (q.coeff 0 : ℝ) = 0 :=
          (mul_eq_zero.mp hpoly).resolve_left (by dsimp only [lam]; exact_mod_cast hd_ne)
        exact hno_int_root (sigma.mat i₀ i₀) (by rw [hq_quad]; exact hq_lam)
      -- Now row `i₀` of `sigma.mat` is identically zero, so row `i₀` of `projSubLau Dsp` is identically zero!
      have hrow_mat0 : ∀ j : Fin 3, sigma.mat i₀ j = 0 := fun j => by
        by_cases hji : j = i₀
        · subst hji; exact hdiag0
        · exact hoff j hji
      have hrow_sub0 : ∀ j : Fin 3, projSubLau Dsp i₀ j = 0 := by
        intro j
        have hsub0 : subLau sigma i₀ j = 0 := by
          have hsum0 : ∑ v ∈ (subLau sigma i₀ j).coeff.support, ((subLau sigma i₀ j).coeff v : ℝ) = 0 := by
            have h := taylorCoeff_zero_projSubLau lengths hb Dsp i₀ j
            rw [hrow_mat0 j, Int.cast_zero, projSubLau, taylorCoeff_projLau lengths hb Dsp] at h
            simpa [taylorCoeff, ev] using h
          have hnonneg : ∀ v ∈ (subLau sigma i₀ j).coeff.support, (0 : ℝ) ≤ ((subLau sigma i₀ j).coeff v : ℝ) :=
            fun v _ => by exact_mod_cast chain_coeff_nonneg (sigma.iter 1 j) 0 i₀ v
          ext v
          by_cases hv : v ∈ (subLau sigma i₀ j).coeff.support
          · have h0v := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v hv
            exact Int.cast_eq_zero.mp h0v
          · exact Finsupp.notMem_support_iff.mp hv
        simp [projSubLau, hsub0]
      apply hdet
      exact Matrix.det_eq_zero_of_row_eq_zero i₀ hrow_sub0
    · -- `∃ j₁ ≠ i₀, v j₁ = 0`, so `v` is supported on at most one coordinate `j₀`!
      push Not at hall
      obtain ⟨j₁, hj₁_ne, hvj₁⟩ := hall
      obtain ⟨j₀, hvj₀⟩ : ∃ j₀, v j₀ ≠ 0 := Function.ne_iff.mp hmom_ne
      have hi0_ne_j0 : i₀ ≠ j₀ := fun h => hvj₀ (h ▸ hv0)
      have hj1_ne_j0 : j₁ ≠ j₀ := fun h => hvj₀ (h ▸ hvj₁)
      have hunique : ∀ j : Fin 3, j ≠ j₀ → v j = 0 := by
        intro j hne
        have hcases : j = i₀ ∨ j = j₁ := by
          have h1 : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
          have h2 : i₀.val ≠ j₀.val := fun h => hi0_ne_j0 (Fin.ext h)
          have h3 : j₁.val ≠ j₀.val := fun h => hj1_ne_j0 (Fin.ext h)
          have h4 : j₁.val ≠ i₀.val := fun h => hj₁_ne (Fin.ext h)
          rcases (by omega : j.val = i₀.val ∨ j.val = j₁.val) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases hcases with rfl | rfl
        · exact hv0
        · exact hvj₁
      have hi := congrFun hmom_eig j₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Pi.smul_apply, smul_eq_mul] at hi
      rw [Finset.sum_eq_single j₀] at hi
      · have hbeta_int : beta = (sigma.mat j₀ j₀ : ℝ) := by
          have h0 : ((sigma.mat j₀ j₀ : ℝ) - beta) * v j₀ = 0 := by linarith
          linarith [(mul_eq_zero.mp h0).resolve_right hvj₀]
        exact hno_int_root (sigma.mat j₀ j₀) (by rw [← hbeta_int]; exact hq_root_beta)
      · intro j _ hne; change (sigma.mat j₀ j : ℝ) * v j = 0; rw [hunique j hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  exact ⟨v_abs, c_p, hv_abs_pos, hv_abs_eig, hc_p_ne, hv_eq_cp⟩

/-! ### Part 4 (Pillar 11): Generalized Chain Speed Isolation & Three-Tier Spectral Gap -/

private theorem exists_mem_support_of_mem_support_mu {k : ℕ} {f : Lau n} {w : Fin n → ℤ}
    (hw : w ∈ (mu sigma k f).coeff.support) :
    ∃ v ∈ f.coeff.support, w = (sigma.mat ^ k) *ᵥ v := by
  have hne : (mu sigma k f).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hsum : (mu sigma k f).coeff w =
      ∑ v ∈ f.coeff.support, f.coeff v * (mon ((sigma.mat ^ k) *ᵥ v)).coeff w := by
    conv_lhs => rw [expand f, map_sum]
    have hcoeff_sum : ∀ (s : Finset (Fin n → ℤ)) (F : (Fin n → ℤ) → Lau n),
        (∑ v ∈ s, F v).coeff w = ∑ v ∈ s, (F v).coeff w := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mu_single]
    simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> ring
  rw [hsum] at hne
  obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨v, hv, ?_⟩
  have hmon : (mon ((sigma.mat ^ k) *ᵥ v)).coeff w ≠ 0 := right_ne_zero_of_mul hvne
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hmon
  by_contra hne_w
  exact hmon (if_neg (Ne.symm hne_w))

private theorem exists_mem_support_of_mem_support_mul {A B : Lau n} {w : Fin n → ℤ}
    (hw : w ∈ (A * B).coeff.support) :
    ∃ u ∈ A.coeff.support, ∃ v ∈ B.coeff.support, w = u + v := by
  have hne : (A * B).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hsum : (A * B).coeff w =
      ∑ u ∈ A.coeff.support, ∑ v ∈ B.coeff.support, A.coeff u * B.coeff v * (mon (u + v)).coeff w := by
    have hcoeff_sum : ∀ (s : Finset (Fin n → ℤ)) (F : (Fin n → ℤ) → Lau n),
        (∑ v ∈ s, F v).coeff w = ∑ v ∈ s, (F v).coeff w := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    conv_lhs => rw [expand A, expand B, Finset.sum_mul]
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, hcoeff_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (AddMonoidAlgebra.single u (A.coeff u) * AddMonoidAlgebra.single v (B.coeff v)).coeff w = _
    rw [AddMonoidAlgebra.single_mul_single]
    simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> ring
  rw [hsum] at hne
  obtain ⟨u, hu, hune⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨v, hv, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hune
  refine ⟨u, hu, v, hv, ?_⟩
  have hmon : (mon (u + v)).coeff w ≠ 0 := right_ne_zero_of_mul hvne
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hmon
  by_contra hne_w
  exact hmon (if_neg (Ne.symm hne_w))

/-- **Uniform contracting-conjugate support bound on `muProd sigma r m * f`**:
along any contracting left eigenvector `ell'` (`|bp| < 1`), every exponent `v` in the support of
`muProd sigma r m * f` satisfies `|observedLength ell' v| ≤ (1 - |bp|)⁻¹ ∑_{supp r} |ell'| + ∑_{supp f} |ell'|`
at every level `m`. -/
theorem supp_muProd_mul_obs_bound {sigma : Subst n} (ell' : Fin n → ℝ) {bp : ℝ} (hbp : |bp| < 1)
    (hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = bp * ell' b) (r f : Lau n) :
    ∀ m : ℕ, ∀ v ∈ (muProd sigma r m * f).coeff.support,
      |observedLength ell' v| ≤ (1 - |bp|)⁻¹ * ∑ v ∈ r.coeff.support, |observedLength ell' v| +
        ∑ v ∈ f.coeff.support, |observedLength ell' v| := by
  have hobs_step : ∀ v : Fin n → ℤ, observedLength ell' (sigma.mat *ᵥ v) = bp * observedLength ell' v := by
    intro v
    unfold observedLength
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a, ell' a * ((sigma.mat a b : ℝ) * (v b : ℝ))
        = (∑ a, ell' a * (sigma.mat a b : ℝ)) * (v b : ℝ) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = bp * ell' b * (v b : ℝ) := by rw [hell'_eig b]
      _ = bp * (ell' b * (v b : ℝ)) := by ring
  have hobs_pow : ∀ (j : ℕ) (v : Fin n → ℤ),
      observedLength ell' ((sigma.mat ^ j) *ᵥ v) = bp ^ j * observedLength ell' v := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      rw [pow_succ', ← Matrix.mulVec_mulVec, hobs_step, ih, pow_succ', mul_assoc]
  let Rr : ℝ := ∑ v ∈ r.coeff.support, |observedLength ell' v|
  let Rf : ℝ := ∑ v ∈ f.coeff.support, |observedLength ell' v|
  have hRr0 : 0 ≤ Rr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRf0 : 0 ≤ Rf := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRr_le : ∀ v ∈ r.coeff.support, |observedLength ell' v| ≤ Rr := fun v hv =>
    Finset.single_le_sum (f := fun u => |observedLength ell' u|) (fun _ _ => abs_nonneg _) hv
  have hRf_le : ∀ v ∈ f.coeff.support, |observedLength ell' v| ≤ Rf := fun v hv =>
    Finset.single_le_sum (f := fun u => |observedLength ell' u|) (fun _ _ => abs_nonneg _) hv
  have hprod_bound : ∀ (m : ℕ) (v : Fin n → ℤ), v ∈ (muProd sigma r m).coeff.support →
      |observedLength ell' v| ≤ (∑ j ∈ Finset.range m, |bp| ^ j) * Rr := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have h1 : muProd sigma r 0 = 1 := by simp [muProd]
      rw [h1] at hv
      have hv0 : v = 0 := by
        have hne : (1 : Lau n).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
        change (AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : ℤ)).coeff v ≠ 0 at hne
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
        by_contra hne0; exact hne (if_neg (Ne.symm hne0))
      rw [hv0, obs_zero, abs_zero, Finset.range_zero, Finset.sum_empty, zero_mul]
    | succ m ih =>
      intro v hv
      have hsplit : muProd sigma r (m + 1) = muProd sigma r m * mu sigma m r := by
        unfold muProd; rw [Finset.prod_range_succ]
      rw [hsplit] at hv
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := exists_mem_support_of_mem_support_mul hv
      obtain ⟨w, hw, rfl⟩ := exists_mem_support_of_mem_support_mu hu₂
      have h1 := ih u₁ hu₁
      have h2 : |observedLength ell' ((sigma.mat ^ m) *ᵥ w)| ≤ |bp| ^ m * Rr := by
        rw [hobs_pow, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hRr_le w hw) (pow_nonneg (abs_nonneg _) _)
      rw [obsLen_add, Finset.sum_range_succ, add_mul]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, |bp| ^ j ≤ (1 - |bp|)⁻¹ := by
    intro m
    have hpos : 0 < 1 - |bp| := sub_pos.mpr hbp
    rw [inv_eq_one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
    linarith [pow_nonneg (abs_nonneg bp) m]
  intro m v hv
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := exists_mem_support_of_mem_support_mul hv
  rw [obsLen_add]
  have h1 := (hprod_bound m u₁ hu₁).trans (mul_le_mul_of_nonneg_right (hgeom m) hRr0)
  have h2 := hRf_le u₂ hu₂
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Exact eigenchain growth.** A projected eigenchain `Dsp.projChain (infl m Xhat) = muProd r m • Xhat`
and a contracting eigen-row `ell' M = bp • ell'` (`|bp| < 1`) give, at every level `m`, the
closed-form bound `|evExp ell' (Xhat i₀)| · ∏_{j<m} |evExp (bp ^ j • ell') r| ≤ exp B · nrm (infl m Xhat)`
with `B = (1 - |bp|)⁻¹ ∑_{supp r} |ell'| + ∑_{supp Xhat i₀} |ell'|`. -/
theorem eigenchain_growth {sigma : Subst n} (Dsp : SplitData sigma)
    {r : Lau n} {Xhat : Fin n → Lau n}
    (hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat)
    (ell' : Fin n → ℝ) {bp : ℝ} (hbp : |bp| < 1)
    (hell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = bp * ell' b) (i₀ : Fin n) (m : ℕ) :
    |evExp ell' (Xhat i₀)| * ∏ j ∈ Finset.range m, |evExp (bp ^ j • ell') r| ≤
      Real.exp ((1 - |bp|)⁻¹ * ∑ v ∈ r.coeff.support, |observedLength ell' v| +
        ∑ v ∈ (Xhat i₀).coeff.support, |observedLength ell' v|) * nrm (infl sigma m Xhat) := by
  have hB := supp_muProd_mul_obs_bound ell' hbp hell'_eig r (Xhat i₀)
  set B := (1 - |bp|)⁻¹ * ∑ v ∈ r.coeff.support, |observedLength ell' v| +
    ∑ v ∈ (Xhat i₀).coeff.support, |observedLength ell' v| with hBdef
  have hev_le_wt : ∀ m : ℕ, |evExp ell' (muProd sigma r m * Xhat i₀)| ≤
      Real.exp B * nrm (infl sigma m Xhat) := by
    intro m
    let g := muProd sigma r m * Xhat i₀
    have h1 : |evExp ell' g| ≤ Real.exp B * wt (fun _ => 1) g := by
      rw [evExp_apply, Finsupp.sum]
      calc |∑ v ∈ g.coeff.support, (g.coeff v : ℝ) * Real.exp (observedLength ell' v)|
          ≤ ∑ v ∈ g.coeff.support, |(g.coeff v : ℝ) * Real.exp (observedLength ell' v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ g.coeff.support, Real.exp B * (|(g.coeff v : ℝ)| * 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_one, mul_comm (Real.exp B)]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB m v hv))) (abs_nonneg _)
        _ = Real.exp B * wt (fun _ => 1) g := by rw [← Finset.mul_sum]; rfl
    have h2 : wt (fun _ => 1) g ≤ nrm (Dsp.projChain (infl sigma m Xhat)) := by
      have hg : g = Dsp.projChain (infl sigma m Xhat) i₀ := by
        rw [hinfl_pow m]; rfl
      rw [hg]; unfold nrm
      exact Finset.single_le_sum (fun b _ => wt_nonneg one_pos' _) (Finset.mem_univ i₀)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (nrm_projChain_le Dsp _)) (Real.exp_pos B).le)
  have hev_mu : ∀ j : ℕ, evExp ell' (mu sigma j r) = evExp (bp ^ j • ell') r := by
    have hstep : ∀ s : ℝ, ∀ f : Lau n, evExp (s • ell') (mu sigma 1 f) = evExp ((s * bp) • ell') f := by
      intro s f
      have hs : ∀ b, ∑ a, (s • ell') a * (sigma.mat a b : ℝ) = bp * (s • ell') b := by
        intro b
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ a, s * ell' a * (sigma.mat a b : ℝ)
            = s * ∑ a, ell' a * (sigma.mat a b : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = s * (bp * ell' b) := by rw [hell'_eig b]
          _ = bp * (s * ell' b) := by ring
      rw [evExp_mu_one (s • ell') bp hs f, smul_smul, mul_comm]
    have hgen : ∀ (k : ℕ) (s : ℝ), evExp (s • ell') (mu sigma k r) = evExp ((s * bp ^ k) • ell') r := by
      intro k
      induction k with
      | zero => intro s; simp [mu_zero_level]
      | succ k ihk =>
        intro s
        rw [show mu sigma (k + 1) r = mu sigma 1 (mu sigma k r) by rw [mu_comp, add_comm],
          hstep s, ihk (s * bp), show s * bp * bp ^ k = s * bp ^ (k + 1) by rw [pow_succ]; ring]
    intro j
    simpa only [one_smul, one_mul] using hgen j 1
  have hev_prod : ∀ m : ℕ, |evExp ell' (muProd sigma r m * Xhat i₀)| =
      |evExp ell' (Xhat i₀)| * ∏ j ∈ Finset.range m, |evExp (bp ^ j • ell') r| := by
    intro m
    rw [map_mul, abs_mul, mul_comm]
    refine congrArg (|evExp ell' (Xhat i₀)| * ·) ?_
    unfold muProd
    rw [map_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun j _ => by rw [hev_mu j]
  rw [← hev_prod m]
  exact hev_le_wt m

/-- **Exact periodic-orbit growth.** For a unitary character `χ` periodic under `M ^ d`, the
eigenvalue `∏_{j<d} evⱼ r` of a projected eigenchain obeys, at every `k` and every coordinate `i₀`,
`‖∏_{j<d} evⱼ r‖ ^ k · ‖ev_χ (Xhat i₀)‖ ≤ nrm (infl (k d) Xhat)`. -/
theorem periodic_orbit_eigen_growth (Dsp : SplitData sigma)
    {r : Lau n} {Xhat : Fin n → Lau n}
    (hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat)
    (χ : (Fin n → ℤ) → ℂ) (hχ0 : χ 0 = 1) (hχadd : ∀ u v, χ (u + v) = χ u * χ v)
    (hunit : ∀ v, ‖χ v‖ = 1) (d : ℕ)
    (hper : ∀ v, χ ((sigma.mat ^ d) *ᵥ v) = χ v) :
    let χj : ℕ → (Fin n → ℤ) → ℂ := fun j v => χ ((sigma.mat ^ j) *ᵥ v)
    let evj : ℕ → Lau n →+* ℂ := fun j =>
      evalChar (χj j) (by simp [χj, hχ0]) (fun u v => by simp [χj, Matrix.mulVec_add, hχadd])
    ∀ (i₀ : Fin n) (k : ℕ), ‖∏ j ∈ Finset.range d, evj j r‖ ^ k *
      ‖evalChar χ hχ0 hχadd (Xhat i₀)‖ ≤ nrm (infl sigma (k * d) Xhat) := by
  intro χj evj
  let lam : ℂ := ∏ j ∈ Finset.range d, evj j r
  have hχj_per : ∀ q j v, χj (q * d + j) v = χj j v := by
    intro q j v
    induction q with
    | zero => simp [χj]
    | succ q ih =>
      have h1 : (q + 1) * d + j = d + (q * d + j) := by ring
      rw [h1]
      change χ ((sigma.mat ^ (d + (q * d + j))) *ᵥ v) = _
      rw [pow_add, ← Matrix.mulVec_mulVec, hper]
      exact ih
  have hprod_eval : ∀ k : ℕ, evalChar χ hχ0 hχadd (muProd sigma r (k * d)) = lam ^ k := by
    intro k
    induction k with
    | zero => simp [muProd]
    | succ k ih =>
      have hsplit : (k + 1) * d = k * d + d := by ring
      rw [hsplit]
      unfold muProd
      rw [Finset.prod_range_add, map_mul,
        show evalChar χ hχ0 hχadd (∏ x ∈ Finset.range (k * d), mu sigma x r) = lam ^ k from ih,
        pow_succ, map_prod]
      refine congrArg (_ * ·) ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [evalChar_mu, show evj j r = _ from evalChar_apply _ _ _ r]
      refine Finsupp.sum_congr fun v _ => by
        rw [show χ ((sigma.mat ^ (k * d + j)) *ᵥ v) = χj j v from hχj_per k j v]
  intro i₀ k
  have h1 : ‖lam‖ ^ k * ‖evalChar χ hχ0 hχadd (Xhat i₀)‖ =
      ‖evalChar χ hχ0 hχadd ((Dsp.projChain (infl sigma (k * d) Xhat)) i₀)‖ := by
    rw [hinfl_pow (k * d)]
    change ‖lam‖ ^ k * ‖evalChar χ hχ0 hχadd (Xhat i₀)‖ =
      ‖evalChar χ hχ0 hχadd (muProd sigma r (k * d) * Xhat i₀)‖
    rw [map_mul, hprod_eval k, norm_mul, norm_pow]
  change ‖lam‖ ^ k * ‖evalChar χ hχ0 hχadd (Xhat i₀)‖ ≤ _
  rw [h1]
  calc ‖evalChar χ hχ0 hχadd (Dsp.projChain (infl sigma (k * d) Xhat) i₀)‖
      ≤ wt (fun _ => 1) (Dsp.projChain (infl sigma (k * d) Xhat) i₀) :=
        evalChar_norm_le_wt χ hχ0 hχadd hunit _
    _ ≤ nrm (Dsp.projChain (infl sigma (k * d) Xhat)) :=
        Finset.single_le_sum (fun b _ => wt_nonneg one_pos' _) (Finset.mem_univ i₀)
    _ ≤ nrm (infl sigma (k * d) Xhat) := nrm_projChain_le Dsp _

/-! ### Part 5 (Pillar 12): Exact UFD Quotient `det(A_P) = r * s`, Unprojected `Yhat`, `ψZ`-Coboundary Criterion, & Arity Window -/

/-- **Exact UFD determinant factorization & companion adjugate equation (ALL `n`, ALL `k`, ALL `q(0) ≠ 0`)**:
any primitive `P`-fixed eigenchain `A *ᵥ μ₁(Xhat) = r • Xhat` with `A.det ≠ 0` forces `r ∣ A.det`
in `Lau_P`, producing an exact integral Laurent quotient `s ∈ Lau_P` with `A.det = r * s` and
`A.adjugate *ᵥ Xhat = s • μ₁(Xhat)`! -/
theorem det_eq_r_mul_s_of_primitive_eigenchain {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0)
    (A : Matrix (Fin n) (Fin n) (Lau n)) (hAfix : ∀ i j, Dsp.projLau (A i j) = A i j)
    (hdetA : A.det ≠ 0)
    {r : Lau n} {Xhat : Fin n → Lau n} (fr : Dsp.projLau r = r) (hr : r ≠ 0)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hprim : ∀ z : Lau n, Dsp.projLau z = z → (∀ i, ∃ q, Dsp.projLau q = q ∧ Xhat i = z * q) →
      ∃ u, Dsp.projLau u = u ∧ z * u = 1)
    (heig : A *ᵥ (fun i => mu sigma 1 (Xhat i)) = r • Xhat) :
    ∃ s : Lau n, Dsp.projLau s = s ∧ s ≠ 0 ∧ A.det = r * s ∧
      A.adjugate *ᵥ Xhat = s • (fun i => mu sigma 1 (Xhat i)) := by
  classical
  let R := Dsp.projLau.range
  have _ufd : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let _gcd : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let toR : ∀ x : Lau n, Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
  have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  let muR : R →+* R := (mu sigma 1).restrict R R fun x ⟨y, hy⟩ =>
    ⟨mu sigma 1 x, Dsp.projLau_fix_mu (by rw [← hy, projLau_idem]) 1⟩
  have hrel_mu : ∀ g h : R, IsRelPrime g h → IsRelPrime (muR g) (muR h) :=
    mu_isRelPrime_of_proj hb nil lengths Dsp hpq hq0
  let AR : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => toR (A i j) (hAfix i j)
  let rR : R := toR r fr
  let xR : Fin n → R := fun i => toR (Xhat i) (fXhat i)
  have hdet_eq : AR.det.val = A.det := by
    have hmap : A = (Dsp.projLau.range.subtype).mapMatrix AR := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det]; rfl
  have hadj_eq : ∀ i j, (AR.adjugate i j).val = A.adjugate i j := by
    intro i j
    have hmap : A = (Dsp.projLau.range.subtype).mapMatrix AR := by ext a b; rfl
    rw [hmap, ← RingHom.map_adjugate]; rfl
  have hrR_ne : rR ≠ 0 := fun h => hr (congrArg Subtype.val h)
  have hdetR_ne : AR.det ≠ 0 := fun h => hdetA (by rw [← hdet_eq, h]; rfl)
  have heigR : AR *ᵥ (fun j => muR (xR j)) = rR • xR := by
    funext i; apply Subtype.ext
    simpa [Matrix.mulVec, dotProduct, AR, muR, xR, rR, toR] using congrFun heig i
  have hadj_mul : rR • (AR.adjugate *ᵥ xR) = AR.det • (fun j => muR (xR j)) := by
    calc rR • (AR.adjugate *ᵥ xR) = AR.adjugate *ᵥ (rR • xR) := (Matrix.mulVec_smul _ _ _).symm
      _ = AR.adjugate *ᵥ (AR *ᵥ (fun j => muR (xR j))) := by rw [← heigR]
      _ = (AR.adjugate * AR) *ᵥ (fun j => muR (xR j)) := by rw [Matrix.mulVec_mulVec]
      _ = (AR.det • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ (fun j => muR (xR j)) := by rw [Matrix.adjugate_mul]
      _ = AR.det • (fun j => muR (xR j)) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  -- Primitivity of `xR` propagates to `muR ∘ xR` by induction on `m` via `vecGcd` + `hrel_mu`.
  have hprimR : ∀ z : R, (∀ i, z ∣ xR i) → IsUnit z := by
    intro z hz
    have hinv := hprim z.val (hfixR z) fun i => by
      obtain ⟨q, hq⟩ := hz i
      exact ⟨q.val, hfixR q, congrArg Subtype.val hq⟩
    obtain ⟨u, fu, hu⟩ := hinv
    exact isUnit_iff_exists_inv.mpr ⟨toR u fu, Subtype.ext hu⟩
  have hprime_mu_vecGcd : ∀ {m : ℕ} (v : Fin m → R) (π : R), Prime π →
      (∀ i, π ∣ muR (v i)) → π ∣ muR (vecGcd v) := by
    intro m
    induction m with
    | zero => intro v π _ _; simp [vecGcd]
    | succ m ih =>
      intro v π hπ hdiv
      have h1 : π ∣ muR (v 0) := hdiv 0
      have h2 : π ∣ muR (vecGcd (fun i => v i.succ)) := ih (fun i => v i.succ) π hπ fun i => hdiv i.succ
      change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)))
      let g : R := gcd (v 0) (vecGcd (fun i => v i.succ))
      by_cases hg0 : g = 0
      · change π ∣ muR g; rw [hg0, map_zero]; exact dvd_zero π
      · obtain ⟨u, hu⟩ := gcd_dvd_left (v 0) (vecGcd (fun i => v i.succ))
        obtain ⟨w, hw⟩ := gcd_dvd_right (v 0) (vecGcd (fun i => v i.succ))
        have hrel_uw : IsRelPrime u w := by
          intro z hzu hzw
          have hdvd : g * z ∣ g * 1 := by
            rw [mul_one]
            refine dvd_gcd ?_ ?_
            · change g * z ∣ v 0; rw [hu]; exact mul_dvd_mul_left g hzu
            · change g * z ∣ vecGcd (fun i => v i.succ); rw [hw]; exact mul_dvd_mul_left g hzw
          exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp hdvd)
        have hrel_mu_uw : IsRelPrime (muR u) (muR w) := hrel_mu u w hrel_uw
        have h1' : π ∣ muR g * muR u := by
          rw [← map_mul]; change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)) * u); rw [← hu]; exact h1
        have h2' : π ∣ muR g * muR w := by
          rw [← map_mul]; change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)) * w); rw [← hw]; exact h2
        rcases hπ.dvd_or_dvd h1' with hπg | hπu
        · exact hπg
        · rcases hπ.dvd_or_dvd h2' with hπg | hπw
          · exact hπg
          · exact absurd (hrel_mu_uw hπu hπw) hπ.not_isUnit
  -- Clear `d := gcd rR AR.det`: the leftover factor `r'` divides every `muR (xR i)`, hence is a unit!
  let d : R := gcd rR AR.det
  have hd_ne : d ≠ 0 := by
    intro h0
    have := gcd_dvd_left rR AR.det
    rw [show gcd rR AR.det = d from rfl, h0, zero_dvd_iff] at this
    exact hrR_ne this
  obtain ⟨r', hr'⟩ := gcd_dvd_left rR AR.det
  obtain ⟨s', hs'⟩ := gcd_dvd_right rR AR.det
  have hr'_ne : r' ≠ 0 := fun h0 => hrR_ne (by rw [hr', h0, mul_zero])
  have hrel_rs : IsRelPrime r' s' := by
    intro z hzr hzs
    have hdvd : d * z ∣ d * 1 := by
      rw [mul_one]
      refine dvd_gcd ?_ ?_
      · rw [hr']; exact mul_dvd_mul_left d hzr
      · rw [hs']; exact mul_dvd_mul_left d hzs
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd_ne).mp hdvd)
  have hr'_dvd_mu : ∀ i : Fin n, r' ∣ muR (xR i) := by
    intro i
    have hi := congrFun hadj_mul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hmul : d * (r' * (AR.adjugate *ᵥ xR) i) = d * (s' * muR (xR i)) := by
      calc d * (r' * (AR.adjugate *ᵥ xR) i) = rR * (AR.adjugate *ᵥ xR) i := by rw [← mul_assoc, ← hr']
        _ = AR.det * muR (xR i) := hi
        _ = d * (s' * muR (xR i)) := by rw [← mul_assoc, ← hs']
    have hcancel : r' * (AR.adjugate *ᵥ xR) i = s' * muR (xR i) := Subtype.ext <|
      mul_left_cancel₀ (show d.val ≠ 0 from fun h => hd_ne (Subtype.ext h)) (congrArg Subtype.val hmul)
    exact hrel_rs.dvd_of_dvd_mul_left ⟨(AR.adjugate *ᵥ xR) i, hcancel.symm⟩
  have hr'_unit : IsUnit r' := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr'_ne
    have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_gcd : π ∣ muR (vecGcd xR) :=
      hprime_mu_vecGcd xR π hπ fun i => hπ_dvd.trans (hr'_dvd_mu i)
    have hunit_gcd : IsUnit (vecGcd xR) := hprimR _ (vecGcd_dvd xR)
    exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_gcd (hunit_gcd.map muR))
  obtain ⟨u, hu⟩ := hr'_unit
  let sR : R := (u⁻¹ : Rˣ).val * s'
  have hdet_fac : AR.det = rR * sR := by
    calc AR.det = d * s' := hs'
      _ = d * ((u : R) * (u⁻¹ : Rˣ).val * s') := by simp
      _ = d * r' * sR := by rw [hu]; dsimp only [sR]; ring
      _ = rR * sR := by rw [← hr']
  have hsR_ne : sR ≠ 0 := fun h0 => hdetR_ne (by rw [hdet_fac, h0, mul_zero])
  have hadj_s : AR.adjugate *ᵥ xR = sR • (fun j => muR (xR j)) := by
    funext i
    have hi := congrFun hadj_mul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hdet_fac, mul_assoc] at hi
    exact Subtype.ext <|
      mul_left_cancel₀ (show rR.val ≠ 0 from fun h => hrR_ne (Subtype.ext h)) (congrArg Subtype.val hi)
  refine ⟨sR.val, hfixR sR, fun h => hsR_ne (Subtype.ext h), ?_, ?_⟩
  · rw [← hdet_eq, hdet_fac]; rfl
  · funext i
    have hi := congrArg Subtype.val (congrFun hadj_s i)
    have hmv : ((AR.adjugate *ᵥ xR) i).val = (A.adjugate *ᵥ Xhat) i := by
      simp only [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum,
        Subring.coe_mul, hadj_eq, xR, toR]
    rw [hmv] at hi
    exact hi

/-- **Pinning the exact UFD quotient `s = det(A_P) / r`**:
from `det(A_P) = r * s`, `det M = 0`, `ev₁(r) = q(0) ≠ 0`, and unit extreme coefficients of `r` and
`det(A_P)`, we get `ev₁(s) = 0` and `|lcLen ell s| = |tcLen ell s| = 1`! -/
theorem eigenchain_s_pinned {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hq0 : q.coeff 0 ≠ 0) (hdetM : sigma.mat.det = 0)
    {r s : Lau n} (fr : Dsp.projLau r = r) (fs : Dsp.projLau s = s)
    (hr : r ≠ 0) (hs : s ≠ 0) (hdet : (projSubLau Dsp).det ≠ 0)
    (hfac : (projSubLau Dsp).det = r * s)
    (hevr : taylorCoeff ell 0 r = (q.coeff 0 : ℝ))
    (hlc_r : |lcLen ell r hr| = 1) (htc_r : |tcLen ell r hr| = 1)
    (hlc_det : |lcLen ell (projSubLau Dsp).det hdet| = 1)
    (htc_det : |tcLen ell (projSubLau Dsp).det hdet| = 1) :
    taylorCoeff ell 0 s = 0 ∧ |lcLen ell s hs| = 1 ∧ |tcLen ell s hs| = 1 := by
  have hev0_eq : ∀ f : Lau n, taylorCoeff ell 0 f = evExp (0 : Fin n → ℝ) f := fun f => by
    have h := evExp_zero_eq_taylorCoeff ell f
    rw [zero_smul] at h; exact h.symm
  have hdet0 : taylorCoeff ell 0 (projSubLau Dsp).det = 0 := by
    rw [hev0_eq]
    have hmap : (evExp (0 : Fin n → ℝ)) (projSubLau Dsp).det =
        ((projSubLau Dsp).map (evExp (0 : Fin n → ℝ))).det := by
      simpa using (RingHom.map_det (evExp (0 : Fin n → ℝ)) (projSubLau Dsp))
    rw [hmap]
    have hentry : (projSubLau Dsp).map (evExp (0 : Fin n → ℝ)) =
        sigma.mat.map (Int.castRingHom ℝ) := by
      ext i j
      simp only [Matrix.map_apply, ← hev0_eq, Int.coe_castRingHom]
      exact taylorCoeff_zero_projSubLau lengths hb Dsp i j
    rw [hentry]
    have hdetR : (sigma.mat.map (Int.castRingHom ℝ)).det = (sigma.mat.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) sigma.mat).symm
    rw [hdetR, hdetM, Int.cast_zero]
  have hevs : taylorCoeff ell 0 s = 0 := by
    rw [hfac, hev0_eq, map_mul, ← hev0_eq, ← hev0_eq, hevr] at hdet0
    exact (mul_eq_zero.mp hdet0).resolve_left (Int.cast_ne_zero.mpr hq0)
  have hinj : ∀ u v : Fin n → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hlc_mul : lcLen ell (r * s) (mul_ne_zero hr hs) = lcLen ell r hr * lcLen ell s hs :=
    Dsp.topCoeff_mul (ell_add_hom ell) hinj fr fs hr hs (mul_ne_zero hr hs)
  have htc_mul : tcLen ell (r * s) (mul_ne_zero hr hs) = tcLen ell r hr * tcLen ell s hs :=
    Dsp.topCoeff_mul (negell_add_hom ell) (fun u v hu hv e => hinj u v hu hv (neg_inj.mp e))
      fr fs hr hs (mul_ne_zero hr hs)
  have hlc_eq : ∀ (A B : Lau n) (hA : A ≠ 0) (hB : B ≠ 0), A = B → lcLen ell A hA = lcLen ell B hB :=
    fun A _ _ _ h => by subst h; rfl
  have htc_eq : ∀ (A B : Lau n) (hA : A ≠ 0) (hB : B ≠ 0), A = B → tcLen ell A hA = tcLen ell B hB :=
    fun A _ _ _ h => by subst h; rfl
  have hlc_s : |lcLen ell s hs| = 1 := by
    have h1 : |lcLen ell (r * s) (mul_ne_zero hr hs)| = 1 := by
      rw [hlc_eq _ _ _ hdet hfac.symm]; exact hlc_det
    rw [hlc_mul, abs_mul, hlc_r, one_mul] at h1; exact h1
  have htc_s : |tcLen ell s hs| = 1 := by
    have h1 : |tcLen ell (r * s) (mul_ne_zero hr hs)| = 1 := by
      rw [htc_eq _ _ _ hdet hfac.symm]; exact htc_det
    rw [htc_mul, abs_mul, htc_r, one_mul] at h1; exact h1
  exact ⟨hevs, hlc_s, htc_s⟩

/-- **Exact `ell`-support box on `Xhat` from `adj(A_P) *ᵥ Xhat = s • μ₁(Xhat)` (ALL `n ≥ 1`)**:
because `s * mu 1 (Xhat i)` has zero cancellation, `s`'s diameter plus `(beta - 1)` times the
`ell`-span of `Xhat` is bounded above by the `ell`-span of `adj(A_P)`! -/
theorem eigenchain_ell_diameter_box {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)))
    {s : Lau (p + 1)} {Xhat : Fin (p + 1) → Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i) (hXfull : ∀ i, Xhat i ≠ 0)
    (hadj : A.adjugate *ᵥ Xhat = s • (fun i => mu sigma 1 (Xhat i)))
    (U_adj L_adj : ℝ)
    (hU_adj : ∀ i j, ∀ v ∈ (A.adjugate i j).coeff.support, observedLength ell v ≤ U_adj)
    (hL_adj : ∀ i j, ∀ v ∈ (A.adjugate i j).coeff.support, L_adj ≤ observedLength ell v) :
    let Umax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => topVal (observedLength ell) (Xhat i) (hXfull i)
    let Lmin : ℝ := -(Finset.univ.sup' Finset.univ_nonempty fun i => topVal (observedLength (-ell)) (Xhat i) (hXfull i))
    let Ds : ℝ := topVal (observedLength ell) s hs + topVal (observedLength (-ell)) s hs
    (beta - 1) * (Umax - Lmin) + Ds ≤ U_adj - L_adj := by
  intro Umax Lmin Ds
  have hinj_ell : ∀ u v : Fin (p + 1) → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hmu_ne : ∀ i, mu sigma 1 (Xhat i) ≠ 0 := fun i =>
    Dsp.mu_one_ne_zero hb nil lengths (fXhat i) (hXfull i)
  have hmu_fix : ∀ i, Dsp.projLau (mu sigma 1 (Xhat i)) = mu sigma 1 (Xhat i) := fun i =>
    Dsp.projLau_fix_mu (fXhat i) 1
  -- General upper bound for any linear functional `φ` (applied to `ell` and `-ell`)
  have hdir : ∀ (φ : Fin (p + 1) → ℝ)
      (hφ_eig : ∀ v : Fin (p + 1) → ℤ, observedLength φ (sigma.mat *ᵥ v) = beta * observedLength φ v)
      (hφ_inj : ∀ u v : Fin (p + 1) → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength φ u = observedLength φ v → u = v)
      (B_adj : ℝ) (hB : ∀ i j, ∀ v ∈ (A.adjugate i j).coeff.support, observedLength φ v ≤ B_adj),
      let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => topVal (observedLength φ) (Xhat i) (hXfull i)
      topVal (observedLength φ) s hs + beta * Mmax ≤ B_adj + Mmax := by
    intro φ hφ_eig hφ_inj B_adj hB Mmax
    obtain ⟨i₀, -, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => topVal (observedLength φ) (Xhat i) (hXfull i))
    have hprod_ne : s * mu sigma 1 (Xhat i₀) ≠ 0 := mul_ne_zero hs (hmu_ne i₀)
    -- `topVal φ (s * mu 1 (Xhat i₀)) = topVal φ s + topVal φ (mu 1 (Xhat i₀))`
    have htop_mul : topVal (observedLength φ) (s * mu sigma 1 (Xhat i₀)) hprod_ne =
        topVal (observedLength φ) s hs + topVal (observedLength φ) (mu sigma 1 (Xhat i₀)) (hmu_ne i₀) := by
      have hadd : ∀ u v, observedLength φ (u + v) = observedLength φ u + observedLength φ v :=
        fun u v => obsLen_add φ u v
      have fprod : Dsp.projLau (s * mu sigma 1 (Xhat i₀)) = s * mu sigma 1 (Xhat i₀) := by
        rw [Dsp.projLau_mul, fs, hmu_fix i₀]
      obtain ⟨_, htv, _, _⟩ := topVal_mul_and_coeff hadd hs (hmu_ne i₀)
        (fun u hu v hv e => hφ_inj u v (Dsp.projLau_support (by rw [fs]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [fs]; exact Finsupp.mem_support_iff.mp hv)) e)
        (fun u hu v hv e => hφ_inj u v (Dsp.projLau_support (by rw [hmu_fix i₀]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [hmu_fix i₀]; exact Finsupp.mem_support_iff.mp hv)) e)
        (fun u hu v hv e => hφ_inj u v (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hu))
          (Dsp.projLau_support (by rw [fprod]; exact Finsupp.mem_support_iff.mp hv)) e)
      exact htv
    -- `topVal φ (mu 1 (Xhat i₀)) = beta * topVal φ (Xhat i₀)`
    have htop_mu : topVal (observedLength φ) (mu sigma 1 (Xhat i₀)) (hmu_ne i₀) =
        beta * topVal (observedLength φ) (Xhat i₀) (hXfull i₀) := by
      have hne_supp : (Xhat i₀).coeff.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]; intro h; exact hXfull i₀ (by ext v; rw [h]; rfl)
      obtain ⟨v_max, hv_max, hv_eq⟩ := Finset.exists_mem_eq_sup' hne_supp (observedLength φ)
      have hle1 : topVal (observedLength φ) (mu sigma 1 (Xhat i₀)) (hmu_ne i₀) ≤
          beta * topVal (observedLength φ) (Xhat i₀) (hXfull i₀) := by
        unfold topVal
        rw [Finset.sup'_le_iff]
        intro w hw
        obtain ⟨v, hv, rfl⟩ := exists_mem_support_of_mem_support_mu hw
        rw [pow_one, hφ_eig]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (observedLength φ) hv) hb.le
      have hge1 : beta * topVal (observedLength φ) (Xhat i₀) (hXfull i₀) ≤
          topVal (observedLength φ) (mu sigma 1 (Xhat i₀)) (hmu_ne i₀) := by
        have hmem_mu : sigma.mat *ᵥ v_max ∈ (mu sigma 1 (Xhat i₀)).coeff.support := by
          rw [Finsupp.mem_support_iff]
          have hcoeff : (mu sigma 1 (Xhat i₀)).coeff (sigma.mat *ᵥ v_max) = (Xhat i₀).coeff v_max := by
            conv_lhs => rw [expand (Xhat i₀), map_sum]
            have hcs : ∀ (S : Finset (Fin (p + 1) → ℤ)) (F : (Fin (p + 1) → ℤ) → Lau (p + 1)),
                (∑ v ∈ S, F v).coeff (sigma.mat *ᵥ v_max) = ∑ v ∈ S, (F v).coeff (sigma.mat *ᵥ v_max) := by
              intro S F
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
            rw [hcs, Finset.sum_eq_single v_max]
            · rw [mu_single, pow_one]; simp [AddMonoidAlgebra.coeff_single]
            · intro v hv hne
              rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
              intro heq
              apply hne
              have h1 := congrArg (observedLength φ) heq
              rw [hφ_eig, hφ_eig] at h1
              exact hφ_inj v v_max (Dsp.projLau_support (by rw [fXhat i₀]; exact Finsupp.mem_support_iff.mp hv))
                (Dsp.projLau_support (by rw [fXhat i₀]; exact Finsupp.mem_support_iff.mp hv_max))
                (mul_left_cancel₀ hb.ne' h1)
            · intro h; exact absurd hv_max h
          rw [hcoeff]; exact Finsupp.mem_support_iff.mp hv_max
        have h1 : observedLength φ (sigma.mat *ᵥ v_max) ≤
            topVal (observedLength φ) (mu sigma 1 (Xhat i₀)) (hmu_ne i₀) :=
          Finset.le_sup' (observedLength φ) hmem_mu
        rw [hφ_eig, ← hv_eq] at h1
        exact h1
      linarith
    -- Every `w ∈ supp((A.adjugate *ᵥ Xhat) i₀)` has `observedLength φ w ≤ B_adj + Mmax`
    have hlhs_le : topVal (observedLength φ) (s * mu sigma 1 (Xhat i₀)) hprod_ne ≤ B_adj + Mmax := by
      unfold topVal
      rw [Finset.sup'_le_iff]
      intro w hw
      have hrow : (A.adjugate *ᵥ Xhat) i₀ = s * mu sigma 1 (Xhat i₀) := congrFun hadj i₀
      rw [← hrow] at hw
      have hne_w : ((A.adjugate *ᵥ Xhat) i₀).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
      have hcs : ∀ (S : Finset (Fin (p + 1))) (F : Fin (p + 1) → Lau (p + 1)),
          (∑ j ∈ S, F j).coeff w = ∑ j ∈ S, (F j).coeff w := by
        intro S F
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
      simp only [Matrix.mulVec, dotProduct] at hne_w
      rw [hcs] at hne_w
      obtain ⟨j, -, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_w
      obtain ⟨va, hva, vx, hvx, rfl⟩ := exists_mem_support_of_mem_support_mul (Finsupp.mem_support_iff.mpr hjne)
      rw [obsLen_add]
      have h1 : observedLength φ va ≤ B_adj := hB i₀ j va hva
      have h2 : observedLength φ vx ≤ topVal (observedLength φ) (Xhat j) (hXfull j) :=
        Finset.le_sup' (observedLength φ) hvx
      have h3 : topVal (observedLength φ) (Xhat j) (hXfull j) ≤ Mmax :=
        Finset.le_sup' (fun i => topVal (observedLength φ) (Xhat i) (hXfull i)) (Finset.mem_univ j)
      linarith
    rw [htop_mul, htop_mu, ← hi₀_eq] at hlhs_le
    exact hlhs_le
  have hneg_obs : ∀ v : Fin (p + 1) → ℤ, observedLength (-ell) v = -observedLength ell v := fun v => by
    unfold observedLength
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have h1 := hdir ell (fun v => by rw [← pow_one sigma.mat, ell_pow_hom lengths 1 v, pow_one])
    hinj_ell U_adj hU_adj
  have h2 := hdir (-ell)
    (fun v => by
      have h := ell_pow_hom lengths 1 v
      rw [pow_one, pow_one] at h
      rw [hneg_obs, hneg_obs, h]; ring)
    (fun u v hu hv e => hinj_ell u v hu hv (by rw [hneg_obs, hneg_obs] at e; linarith))
    (-L_adj) (fun i j v hv => by rw [hneg_obs]; linarith [hL_adj i j v hv])
  dsimp only [Umax, Lmin, Ds] at *
  linarith

/-- **Exact `m`-step denominator-free quotient identity (`cross3_infl_pow_eq_muProd_s`)**:
for ANY closed chain `Z` (`bd Z = 0`) and ANY `m : ℕ`,
`wt0 * cross3 Xhat (Dsp.projChain (infl sigma m Z)) 0 = mu sigma m wt0 * muProd sigma s m * mu sigma m (cross3 Xhat (Dsp.projChain Z) 0)`! -/
theorem cross3_infl_pow_eq_muProd_s {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {G₀ ψZ : Fin 3 → ℤ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    {r s : Lau 3} {Xhat : Fin 3 → Lau 3}
    (hr : r ≠ 0) (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hXhat_closed : ∑ i : Fin 3, Dsp.projLau (mon (Pi.single i 1) - 1) * Xhat i = 0)
    (hXhat_infl : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    (hfac : (projSubLau Dsp).det = r * s)
    (Z : Fin 3 → Lau 3) (hZ : bd Z = 0) (m : ℕ) :
    let wt0 : Lau 3 := Dsp.projLau (mon (Pi.single 0 1) - 1)
    mu sigma m wt0 * cross3 Xhat (Dsp.projChain (infl sigma m Z)) 0 =
      wt0 * muProd sigma s m * mu sigma m (cross3 Xhat (Dsp.projChain Z) 0) := by
  intro wt0
  let wt : Fin 3 → Lau 3 := fun i => Dsp.projLau (mon (Pi.single i 1) - 1)
  have hwt0_ne : wt0 ≠ 0 := by
    intro h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
      ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
    exact (lengths.1 0).ne' hev
  have hmu1_wt0_ne : mu sigma 1 wt0 ≠ 0 :=
    Dsp.mu_one_ne_zero hb nil lengths (projLau_idem Dsp _) hwt0_ne
  -- One-step recurrence: `mu 1 wt0 * cross3 Xhat Z_{k+1} 0 = s * wt0 * mu 1 (cross3 Xhat Z_k 0)`
  have hstep : ∀ U : Fin 3 → Lau 3, bd U = 0 →
      mu sigma 1 wt0 * cross3 Xhat (Dsp.projChain (infl sigma 1 U)) 0 =
        s * wt0 * mu sigma 1 (cross3 Xhat (Dsp.projChain U) 0) := by
    intro U hU
    have hU_closed : ∑ i : Fin 3, wt i * Dsp.projChain U i = 0 := by
      have h := congrArg Dsp.projLau hU
      rw [map_zero] at h; unfold bd at h; rw [map_sum] at h
      refine (Eq.trans ?_ h)
      refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul]; rfl
    have hAp_X : Dsp.projChain (infl sigma 1 Xhat) =
        projSubLau Dsp *ᵥ (fun d => mu sigma 1 (Xhat d)) := by
      funext i
      rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i]
      simp only [Matrix.mulVec, dotProduct, SplitData.projChain, fXhat]
    have hAp_U : Dsp.projChain (infl sigma 1 U) =
        projSubLau Dsp *ᵥ (fun d => mu sigma 1 (Dsp.projChain U d)) := by
      funext i
      rw [projChain_infl_one_eq_mulVec Dsp hQ MG U i]
      simp only [Matrix.mulVec, dotProduct, SplitData.projChain]
    have hcross1 : r • cross3 Xhat (Dsp.projChain (infl sigma 1 U)) =
        (projSubLau Dsp).adjugate.transpose *ᵥ
          (fun d => mu sigma 1 (cross3 Xhat (Dsp.projChain U) d)) := by
      rw [← cross3_smul_left, ← hXhat_infl, hAp_X, hAp_U, cross3_mulVec_adjugate]
      refine congrArg ((projSubLau Dsp).adjugate.transpose *ᵥ ·) (funext fun d => ?_); fin_cases d <;> simp [cross3, map_sub, map_mul]
    have hprop : wt0 • cross3 Xhat (Dsp.projChain U) = cross3 Xhat (Dsp.projChain U) 0 • wt := by
      funext d; simp only [Pi.smul_apply, smul_eq_mul]
      exact (cross3_proportional_of_orth wt Xhat (Dsp.projChain U) hXhat_closed hU_closed d 0).trans (mul_comm _ _)
    have hmu_prop : mu sigma 1 wt0 • (fun d => mu sigma 1 (cross3 Xhat (Dsp.projChain U) d)) =
        mu sigma 1 (cross3 Xhat (Dsp.projChain U) 0) • (fun d => mu sigma 1 (wt d)) := by
      funext d
      have hd := congrArg (mu sigma 1) (congrFun hprop d)
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using hd
    have hwt_vec : (projSubLau Dsp).transpose *ᵥ wt = fun j => mu sigma 1 (wt j) := by
      funext j
      have hab1 : ab (sigma.iter 1 j) = (sigma.mat ^ 1) *ᵥ Pi.single j 1 := by
        have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [j]
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] using h
      have hbd1 : Dsp.projLau (bd (chain (sigma.iter 1 j) 0)) = mu sigma 1 (wt j) := by
        rw [bd_chain, zero_add, hab1, map_sub, Dsp.projLau_mon, mon_zero, map_one]
        change mon (Dsp.P *ᵥ sigma.mat ^ 1 *ᵥ Pi.single j 1) - 1 =
          mu sigma 1 (Dsp.projLau (mon (Pi.single j 1) - 1))
        rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon,
          pow_one, Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]
      rw [← hbd1]
      unfold bd
      rw [map_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, projSubLau, wt]
      refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, mul_comm]; rfl
    have hadj_wt : (projSubLau Dsp).adjugate.transpose *ᵥ (fun d => mu sigma 1 (wt d)) =
        (projSubLau Dsp).det • wt := by
      rw [← hwt_vec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_adjugate,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hcomb := congrFun (show (mu sigma 1 wt0 * r) • cross3 Xhat (Dsp.projChain (infl sigma 1 U)) =
        (mu sigma 1 (cross3 Xhat (Dsp.projChain U) 0) * (projSubLau Dsp).det) • wt by
      rw [mul_smul, hcross1, ← Matrix.mulVec_smul, hmu_prop, Matrix.mulVec_smul, hadj_wt, smul_smul]) 0
    simp only [Pi.smul_apply, smul_eq_mul] at hcomb
    rw [hfac] at hcomb
    have hlin : r * (mu sigma 1 wt0 * cross3 Xhat (Dsp.projChain (infl sigma 1 U)) 0 -
        s * wt0 * mu sigma 1 (cross3 Xhat (Dsp.projChain U) 0)) = 0 := by
      linear_combination hcomb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hr)
  induction m with
  | zero =>
    rw [infl_zero_level, mu_zero_level, mu_zero_level, muProd, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ m ih =>
    have hinfl_eq : infl sigma (m + 1) Z = infl sigma 1 (infl sigma m Z) := by
      rw [infl_comp, Nat.add_comm]
    have hbd_m : bd (infl sigma m Z) = 0 := by rw [bd_infl, hZ, map_zero]
    have h1 := hstep (infl sigma m Z) hbd_m
    rw [← hinfl_eq] at h1
    have hih1 := congrArg (mu sigma 1) ih
    simp only [map_mul] at hih1
    have hmu_comp : ∀ f : Lau 3, mu sigma 1 (mu sigma m f) = mu sigma (m + 1) f := fun f => by
      rw [mu_comp, Nat.add_comm]
    rw [hmu_comp wt0, hmu_comp (cross3 Xhat (Dsp.projChain Z) 0)] at hih1
    have hprod_succ : s * mu sigma 1 (muProd sigma s m) = muProd sigma s (m + 1) := by
      unfold muProd
      rw [map_prod, Finset.prod_range_succ', mu_zero_level, mul_comm]
      refine congrArg (· * s) ?_
      refine Finset.prod_congr rfl fun j _ => by rw [mu_comp, Nat.add_comm]
    have hcomb : mu sigma 1 wt0 * (mu sigma (m + 1) wt0 * cross3 Xhat (Dsp.projChain (infl sigma (m + 1) Z)) 0 -
        wt0 * muProd sigma s (m + 1) * mu sigma (m + 1) (cross3 Xhat (Dsp.projChain Z) 0)) = 0 := by
      linear_combination mu sigma (m + 1) wt0 * h1 + s * wt0 * hih1 +
        (mu sigma 1 wt0 * wt0 * mu sigma (m + 1) (cross3 Xhat (Dsp.projChain Z) 0)) * hprod_succ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hmu1_wt0_ne)

/-- **Exact unprojected closed eigenchain `Yhat := infl sigma 1 Xhat` in `Lau 3`**:
lifts `Dsp.projChain (infl sigma 1 Xhat) = r • Xhat` to an exact unprojected closed chain
`bd Yhat = 0` satisfying `infl sigma m Yhat = mu sigma 1 (muProd sigma r m) • Yhat` directly in
`Lau 3` (no `Dsp.projChain` on the LHS!), AND proves `Yhat ≠ r • Xhat` (forced non-trivial
`z = mon G₀`-dependence from `Xhat_full_supp` + `ψZ ≠ 0` + `ψZ · v_beta = 0`)! -/
theorem unproj_eigenchain_of_proj {sigma : Subst 3} {beta : ℝ}
    (hb : 0 < beta) (Dsp : SplitData sigma) {G₀ ψZ : Fin 3 → ℤ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (one : ψZ ⬝ᵥ G₀ = 1)
    (ψM : ψZ ᵥ* sigma.mat = 0) (MG : sigma.mat *ᵥ G₀ = 0)
    {r : Lau 3} {Xhat : Fin 3 → Lau 3} (hr : r ≠ 0)
    (fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i)
    (hXhat_closed : ∑ i : Fin 3, Dsp.projLau (mon (Pi.single i 1) - 1) * Xhat i = 0)
    (hXhat_full : ∀ i, Xhat i ≠ 0)
    (hXhat_infl : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat)
    {v_beta : Fin 3 → ℝ} (hv_pos : ∀ i, 0 < v_beta i)
    (hv_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta = beta • v_beta) :
    let Yhat : Fin 3 → Lau 3 := infl sigma 1 Xhat
    bd Yhat = 0 ∧
    Dsp.projChain Yhat = r • Xhat ∧
    (∀ m : ℕ, infl sigma m Yhat = mu sigma 1 (muProd sigma r m) • Yhat) ∧
    Yhat ≠ r • Xhat := by
  intro Yhat
  have hbdY : bd Yhat = 0 := by
    dsimp only [Yhat]
    rw [bd_infl]
    have hmu_proj : mu sigma 1 (bd Xhat) = mu sigma 1 (Dsp.projLau (bd Xhat)) := by
      refine (Dsp.mu_projLau ?_ (bd Xhat)).symm
      rw [pow_one]
      have h : sigma.mat * (1 - Dsp.P) = 0 := by
        rw [hQ]
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
        have hi := congrFun MG i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        calc ∑ k, sigma.mat i k * (G₀ k * ψZ j) = (∑ k, sigma.mat i k * G₀ k) * ψZ j := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hi, zero_mul]
      rw [mul_sub, mul_one, sub_eq_zero] at h
      exact h.symm
    rw [hmu_proj]
    have hproj_bd : Dsp.projLau (bd Xhat) = 0 := by
      unfold bd; rw [map_sum]
      rw [← hXhat_closed]
      refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, fXhat i]
    rw [hproj_bd, map_zero]
  have hinfl1 : infl sigma 1 Yhat = mu sigma 1 r • Yhat := by
    dsimp only [Yhat]
    rw [← Dsp.infl_projChain_one hQ MG (infl sigma 1 Xhat), hXhat_infl, infl_smul]
  have hinfl_pow : ∀ m : ℕ, infl sigma m Yhat = mu sigma 1 (muProd sigma r m) • Yhat := by
    intro m
    induction m with
    | zero => rw [infl_zero_level, muProd, Finset.range_zero, Finset.prod_empty, map_one, one_smul]
    | succ m ih =>
      rw [← infl_comp, ih, infl_smul, hinfl1, smul_smul]
      refine congrArg (· • Yhat) ?_
      rw [← map_mul]
      refine congrArg (mu sigma 1) ?_
      unfold muProd
      rw [Finset.prod_range_succ', mu_zero_level, map_prod]
      refine congrArg (· * r) ?_
      refine Finset.prod_congr rfl fun j _ => by rw [mu_comp, Nat.add_comm]
  have hne : Yhat ≠ r • Xhat := by
    intro heq
    have hbdX : bd Xhat = 0 := by
      have h1 : bd (r • Xhat) = 0 := by rw [← heq]; exact hbdY
      rw [bd_smul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr
    -- `ψZ · v_beta = 0` with `v_beta > 0` and `ψZ ≠ 0` forces a unique max `> 0` OR unique min `< 0` in `Fin 3`!
    have hψ_ne : ψZ ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at one; norm_num at one
    have hψ_dot_v : ∑ i : Fin 3, (ψZ i : ℝ) * v_beta i = 0 := by
      have h1 : ∑ i : Fin 3, (ψZ i : ℝ) * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta) i = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun ψM j
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
        calc ∑ i : Fin 3, (ψZ i : ℝ) * ((sigma.mat i j : ℝ) * v_beta j)
            = (∑ i : Fin 3, (ψZ i : ℝ) * (sigma.mat i j : ℝ)) * v_beta j := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ((∑ i : Fin 3, ψZ i * sigma.mat i j : ℤ) : ℝ) * v_beta j := by push_cast; rfl
          _ = 0 := by rw [hj, Int.cast_zero, zero_mul]
      rw [hv_eig] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : beta * ∑ i : Fin 3, (ψZ i : ℝ) * v_beta i = 0 := by
        rw [Finset.mul_sum]; rw [← h1]; refine Finset.sum_congr rfl fun i _ => by ring
      exact (mul_eq_zero.mp h2).resolve_left hb.ne'
    have hpos_ex : ∃ i, 0 < ψZ i := by
      by_contra hall; push Not at hall
      obtain ⟨j, hj⟩ : ∃ j, ψZ j ≠ 0 := Function.ne_iff.mp hψ_ne
      have hj_lt : (ψZ j : ℝ) * v_beta j < 0 :=
        mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (lt_of_le_of_ne (hall j) hj)) (hv_pos j)
      have hle : ∑ i ∈ Finset.univ.erase j, (ψZ i : ℝ) * v_beta i ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hall i)) (hv_pos i).le
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hψ_dot_v
      linarith
    have hneg_ex : ∃ i, ψZ i < 0 := by
      by_contra hall; push Not at hall
      obtain ⟨j, hj⟩ : ∃ j, ψZ j ≠ 0 := Function.ne_iff.mp hψ_ne
      have hj_pos : 0 < (ψZ j : ℝ) * v_beta j :=
        mul_pos (Int.cast_pos.mpr (lt_of_le_of_ne (hall j) hj.symm)) (hv_pos j)
      have hle : 0 ≤ ∑ i ∈ Finset.univ.erase j, (ψZ i : ℝ) * v_beta i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hall i) (hv_pos i).le
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hψ_dot_v
      linarith
    -- In `Fin 3`, having a positive and a negative entry forces a unique nonzero extreme `i₀` (`ψZ i₀ ≠ 0` and `∀ j ≠ i₀, ψZ j ≠ ψZ i₀`)!
    have huniq : ∃ i₀ : Fin 3, ψZ i₀ ≠ 0 ∧ ∀ j : Fin 3, j ≠ i₀ → ψZ j ≠ ψZ i₀ := by
      have h012 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      obtain ⟨ip, hip⟩ := hpos_ex
      obtain ⟨in_, hin⟩ := hneg_ex
      rcases h012 ip with rfl | rfl | rfl <;> rcases h012 in_ with rfl | rfl | rfl
      · omega
      · by_cases h02 : ψZ 0 = ψZ 2
        · refine ⟨1, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · exact absurd rfl hj
          · omega
        · refine ⟨0, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · exact absurd rfl hj
          · omega
          · omega
      · by_cases h01 : ψZ 0 = ψZ 1
        · refine ⟨2, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · omega
          · exact absurd rfl hj
        · refine ⟨0, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · exact absurd rfl hj
          · omega
          · omega
      · by_cases h12 : ψZ 1 = ψZ 2
        · refine ⟨0, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · exact absurd rfl hj
          · omega
          · omega
        · refine ⟨1, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · exact absurd rfl hj
          · omega
      · omega
      · by_cases h01 : ψZ 0 = ψZ 1
        · refine ⟨2, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · omega
          · exact absurd rfl hj
        · refine ⟨1, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · exact absurd rfl hj
          · omega
      · by_cases h12 : ψZ 1 = ψZ 2
        · refine ⟨0, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · exact absurd rfl hj
          · omega
          · omega
        · refine ⟨2, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · omega
          · exact absurd rfl hj
      · by_cases h02 : ψZ 0 = ψZ 2
        · refine ⟨1, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · exact absurd rfl hj
          · omega
        · refine ⟨2, by omega, fun j hj => ?_⟩
          rcases h012 j with rfl | rfl | rfl
          · omega
          · omega
          · exact absurd rfl hj
      · omega
    obtain ⟨i₀, hψi₀, hψ_uniq⟩ := huniq
    have hsupp_psi : ∀ (j : Fin 3) (v : Fin 3 → ℤ), (Xhat j).coeff v ≠ 0 → ψZ ⬝ᵥ v = 0 := by
      intro j v hv
      have hPv : Dsp.P *ᵥ v = v := Dsp.projLau_support (by rw [fXhat j]; exact hv)
      have h1 : (1 - Dsp.P) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_self]
      rw [hQ] at h1
      have hdot : ψZ ⬝ᵥ (Matrix.vecMulVec G₀ ψZ *ᵥ v) = 0 := by rw [h1, dotProduct_zero]
      have hcalc : ψZ ⬝ᵥ (Matrix.vecMulVec G₀ ψZ *ᵥ v) = (ψZ ⬝ᵥ G₀) * (ψZ ⬝ᵥ v) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hcalc, one, one_mul] at hdot; exact hdot
    have hne0 : (Xhat i₀).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hs; exact hXhat_full i₀ (by ext v; rw [hs]; rfl)
    obtain ⟨v₀, hv₀⟩ := hne0
    have hv₀_ne : (Xhat i₀).coeff v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
    have hv₀_psi : ψZ ⬝ᵥ v₀ = 0 := hsupp_psi i₀ v₀ hv₀_ne
    let w₀ : Fin 3 → ℤ := v₀ + Pi.single i₀ 1
    have hw₀_psi : ψZ ⬝ᵥ w₀ = ψZ i₀ := by
      simp only [w₀, dotProduct_add, hv₀_psi, zero_add, dotProduct_single, mul_one]
    have hbd_coeff : (bd Xhat).coeff w₀ = 0 := by rw [hbdX]; rfl
    have hcoeff_sum : ∀ (s : Finset (Fin 3)) (F : Fin 3 → Lau 3),
        (∑ j ∈ s, F j).coeff w₀ = ∑ j ∈ s, (F j).coeff w₀ := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    unfold bd at hbd_coeff
    rw [hcoeff_sum] at hbd_coeff
    have hmon_mul : ∀ (j : Fin 3), (mon (Pi.single j 1) * Xhat j).coeff w₀ =
        (Xhat j).coeff (w₀ - Pi.single j 1) := by
      intro j
      conv_lhs => rw [expand (Xhat j), Finset.mul_sum]
      have hcs : ∀ (s : Finset (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → Lau 3),
          (∑ v ∈ s, F v).coeff w₀ = ∑ v ∈ s, (F v).coeff w₀ := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
      rw [hcs]
      have hterm : ∀ v : Fin 3 → ℤ, (mon (Pi.single j 1) * AddMonoidAlgebra.single v ((Xhat j).coeff v)).coeff w₀ =
          if Pi.single j 1 + v = w₀ then (Xhat j).coeff v else 0 := by
        intro v
        unfold mon
        rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp_rw [hterm]
      by_cases hm : w₀ - Pi.single j 1 ∈ (Xhat j).coeff.support
      · rw [Finset.sum_eq_single (w₀ - Pi.single j 1)]
        · rw [if_pos (by abel)]
        · intro v _ hvne; rw [if_neg (fun h => hvne (by rw [← h]; abel))]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hm]
        intro v hv
        rw [if_neg (fun h => hm (by rw [show w₀ - Pi.single j 1 = v by rw [← h]; abel]; exact hv))]
    have hterm_val : ∀ j : Fin 3, ((mon (Pi.single j 1) - 1) * Xhat j).coeff w₀ =
        if j = i₀ then (Xhat i₀).coeff v₀ else 0 := by
      intro j
      rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hmon_mul j]
      have hXj_w0 : (Xhat j).coeff w₀ = 0 := by
        by_contra hnz
        have := hsupp_psi j w₀ hnz
        rw [hw₀_psi] at this; exact hψi₀ this
      rw [hXj_w0, sub_zero]
      split_ifs with hji
      · subst hji; rw [show w₀ - Pi.single j 1 = v₀ by simp [w₀]]
      · by_contra hnz
        have h1 := hsupp_psi j (w₀ - Pi.single j 1) hnz
        rw [dotProduct_sub, hw₀_psi, dotProduct_single, mul_one, sub_eq_zero] at h1
        exact hψ_uniq j hji h1.symm
    simp_rw [hterm_val] at hbd_coeff
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbd_coeff
    exact hv₀_ne hbd_coeff
  exact ⟨hbdY, hXhat_infl, hinfl_pow, hne⟩

/-- **Exact `ψZ`-coboundary `det(A_P) = 0` criterion (ALL `n`, ALL `k`, ALL `q(0) ≠ 0`, ZERO unit
or irreducibility assumptions)**:
if `ψZ ᵥ* M = 0` (`ψZ ≠ 0`) and the `ψZ`-height `ψZ ⬝ᵥ ab ((sigma.img j).take t)` depends only on the
letter `(sigma.img j)[t]`, then the rows of `projSubLau Dsp` are `Lau_P`-linearly dependent,
forcing **`(projSubLau Dsp).det = 0`** unconditionally! -/
theorem det_projSubLau_eq_zero_of_height_coboundary {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {ψZ : Fin n → ℤ} (hψZ_ne : ψZ ≠ 0) (ψM : ψZ ᵥ* sigma.mat = 0)
    (c : Fin n → ℤ)
    (hcob : ∀ (j : Fin n) (t : Fin (sigma.img j).length),
      ψZ ⬝ᵥ ab ((sigma.img j).take t) = c ((sigma.img j)[t])) :
    (projSubLau Dsp).det = 0 := by
  let wt : Fin n → Lau n := fun a =>
    (c a + ψZ a) • Dsp.projLau (mon (Pi.single a 1)) - c a • (1 : Lau n)
  have htel : ∀ (w : List (Fin n)) (D : Fin n → ℤ),
      (∀ (t : ℕ) (ht : t < w.length), ψZ ⬝ᵥ (D + ab (w.take t)) = c (w[t])) →
      ∑ a : Fin n, wt a * Dsp.projLau (chain w D a) =
        (ψZ ⬝ᵥ (D + ab w)) • Dsp.projLau (mon (D + ab w)) -
        (ψZ ⬝ᵥ D) • Dsp.projLau (mon D) := by
    intro w
    induction w with
    | nil =>
      intro D _
      simp [chain, ab_nil]
    | cons b u ih =>
      intro D hD
      have hc0 : ψZ ⬝ᵥ D = c b := by
        have h := hD 0 (by simp)
        simpa [ab_nil] using h
      have hu : ∀ (t : ℕ) (ht : t < u.length),
          ψZ ⬝ᵥ ((D + Pi.single b 1) + ab (u.take t)) = c (u[t]) := by
        intro t ht
        have h := hD (t + 1) (by simp; omega)
        have hcut : ab ((b :: u).take (t + 1)) = Pi.single b 1 + ab (u.take t) := by
          simp [ab_cons]
        rw [hcut, ← add_assoc] at h
        exact h
      have hih := ih (D + Pi.single b 1) hu
      have hsum_split : ∑ a : Fin n, wt a * Dsp.projLau (chain (b :: u) D a) =
          wt b * Dsp.projLau (mon D) + ∑ a : Fin n, wt a * Dsp.projLau (chain u (D + Pi.single b 1) a) := by
        have hch : ∀ a : Fin n, Dsp.projLau (chain (b :: u) D a) =
            Dsp.projLau ((Pi.single b (mon D) : Fin n → Lau n) a) +
            Dsp.projLau (chain u (D + Pi.single b 1) a) := fun a => by
          simp [chain, map_add]
        simp_rw [hch, mul_add, Finset.sum_add_distrib]
        refine congrArg (· + _) ?_
        rw [Finset.sum_eq_single b]
        · rw [Pi.single_eq_same]
        · intro a _ hab; rw [Pi.single_eq_of_ne hab, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hsum_split, hih]
      have hhead : wt b * Dsp.projLau (mon D) =
          (ψZ ⬝ᵥ (D + Pi.single b 1)) • Dsp.projLau (mon (D + Pi.single b 1)) -
          (ψZ ⬝ᵥ D) • Dsp.projLau (mon D) := by
        dsimp only [wt]
        have hdot : ψZ ⬝ᵥ (D + Pi.single b 1) = c b + ψZ b := by
          rw [dotProduct_add, hc0, dotProduct_single, mul_one]
        have hmon : Dsp.projLau (mon (Pi.single b 1)) * Dsp.projLau (mon D) =
            Dsp.projLau (mon (D + Pi.single b 1)) := by
          rw [← map_mul, mon_mul, add_comm]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hmon, hdot, hc0]
      rw [hhead, ab_cons, show D + (Pi.single b 1 + ab u) = (D + Pi.single b 1) + ab u by abel]
      abel
  have hrow0 : wt ᵥ* projSubLau Dsp = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, projSubLau, subLau, Pi.zero_apply]
    have hiter : sigma.iter 1 j = sigma.img j := by simp [Subst.iter]
    rw [hiter]
    have h1 := htel (sigma.img j) 0 fun t ht => by
      rw [zero_add]; exact hcob j ⟨t, ht⟩
    rw [h1, zero_add, dotProduct_zero, zero_zsmul, sub_zero]
    have hab : ab (sigma.img j) = sigma.mat *ᵥ Pi.single j 1 := by
      have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [j]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero,
        pow_one, hiter] at h
      exact h
    have hdot0 : ψZ ⬝ᵥ ab (sigma.img j) = 0 := by
      rw [hab]
      have hj := congrFun ψM j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
      simpa [dotProduct, Matrix.mulVec_single_one] using hj
    rw [hdot0, zero_zsmul]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ψZ a₀ ≠ 0 := Function.ne_iff.mp hψZ_ne
  have hwt_a0_ne : wt a₀ ≠ 0 := by
    intro h0
    have hev0_eq : ∀ f : Lau n, taylorCoeff ell 0 f = evExp (0 : Fin n → ℝ) f := fun f => by
      have h := evExp_zero_eq_taylorCoeff ell f; rw [zero_smul] at h; exact h.symm
    have ha := congrArg (evExp (0 : Fin n → ℝ)) h0
    rw [map_zero] at ha
    dsimp only [wt] at ha
    rw [map_sub, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul] at ha
    have hmon1 : evExp (0 : Fin n → ℝ) (Dsp.projLau (mon (Pi.single a₀ 1))) = 1 := by
      rw [← hev0_eq, taylorCoeff_projLau lengths hb Dsp, hev0_eq, evExp_apply]
      have hobs0 : observedLength (0 : Fin n → ℝ) (Pi.single a₀ 1) = 0 := by simp [observedLength]
      simp [mon, Finsupp.sum_single_index, hobs0]
    rw [hmon1, mul_one, mul_one] at ha
    push_cast at ha
    have : (ψZ a₀ : ℝ) = 0 := by linarith
    exact ha₀ (Int.cast_eq_zero.mp this)
  have hmulT : (projSubLau Dsp)ᵀ *ᵥ wt = 0 := by rw [Matrix.mulVec_transpose]; exact hrow0
  have hdet_smul : (projSubLau Dsp)ᵀ.det • wt = 0 := by
    calc (projSubLau Dsp)ᵀ.det • wt = ((projSubLau Dsp)ᵀ.det • 1) *ᵥ wt := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((projSubLau Dsp)ᵀ.adjugate * (projSubLau Dsp)ᵀ) *ᵥ wt := by rw [Matrix.adjugate_mul]
      _ = (projSubLau Dsp)ᵀ.adjugate *ᵥ ((projSubLau Dsp)ᵀ *ᵥ wt) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmulT, Matrix.mulVec_zero]
  have ha0 := congrFun hdet_smul a₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha0
  rw [← Matrix.det_transpose]
  exact (mul_eq_zero.mp ha0).resolve_right hwt_a0_ne

/-- **Immediate contrapositive**: whenever `(projSubLau Dsp).det ≠ 0` and `ψZ ᵥ* M = 0` (`ψZ ≠ 0`),
there exists a letter `a` occurring at two STRICTLY DIFFERENT `ψZ`-heights inside `sigma.img`! -/
theorem exists_distinct_psiZ_height_of_det_ne_zero {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {ψZ : Fin n → ℤ} (hψZ_ne : ψZ ≠ 0) (ψM : ψZ ᵥ* sigma.mat = 0)
    (hdet : (projSubLau Dsp).det ≠ 0) :
    ∃ (a : Fin n) (j₁ j₂ : Fin n) (t₁ : Fin (sigma.img j₁).length) (t₂ : Fin (sigma.img j₂).length),
      (sigma.img j₁)[t₁] = a ∧ (sigma.img j₂)[t₂] = a ∧
      ψZ ⬝ᵥ ab ((sigma.img j₁).take t₁) ≠ ψZ ⬝ᵥ ab ((sigma.img j₂).take t₂) := by
  classical
  by_contra hnone
  push Not at hnone
  let c : Fin n → ℤ := fun a =>
    if h : ∃ (j : Fin n) (t : Fin (sigma.img j).length), (sigma.img j)[t] = a then
      ψZ ⬝ᵥ ab ((sigma.img h.choose).take h.choose_spec.choose)
    else 0
  apply hdet
  refine det_projSubLau_eq_zero_of_height_coboundary hb lengths Dsp hψZ_ne ψM c fun j t => ?_
  have hex : ∃ (j' : Fin n) (t' : Fin (sigma.img j').length), (sigma.img j')[t'] = (sigma.img j)[t] :=
    ⟨j, t, rfl⟩
  dsimp only [c]
  rw [dif_pos hex]
  exact hnone ((sigma.img j)[t]) j hex.choose t hex.choose_spec.choose rfl hex.choose_spec.choose_spec

/-! ### Satisfiable Master Reduction (`TrapEigenchainData` & `no_real_trap_of_eigenchain_reduction`) -/

/-- **Complete, self-contained, unit-free algebraic obstruction certificate** forced by any real
trap of a 3-letter split Pisot substitution with `charpoly = X * q` (`q(0) ≠ 0`).
Collapses the low-level trap/loop/ghost plumbing into ONE concrete algebraic object `(Xhat, r)`
carrying:
1. the split outer product `1 - P = G₀ ψZᵀ`,
2. the primitive slow closed eigenchain `Dsp.projChain (infl m Xhat) = muProd r m • Xhat`,
3. the exact cross-product determinant identity `h * r * μ₁(wt₀) * αhat = g * wt₀ * μ₁(αhat) * det(A_P)`,
4. exact unit extreme coefficients `|lcLen r| = |tcLen r| = |lcLen det(A_P)| = |tcLen det(A_P)| = 1`,
5. unconditional Taylor/moment pinning (`ev₁(r) = q(0)`, `ev₁(Xhat) = 0`, `moment ell Xhat ≠ 0`,
   `M *ᵥ moment ell Xhat = (q(0)/β) • moment ell Xhat` — Case B eliminated unconditionally),
6. the contracting conjugate `ell'` (injective on `im(P)`), strict-sign right `β`-eigenvector
   `moment ell' Xhat = c_p • v_beta` (`v_beta > 0`), contracting-conjugate positivity
   `q(0) · evExp (s • ell') r > 0` (`∀ s`), `(c_p · s) · evExp (s • ell') (Xhat i) > 0` (`∀ s ≠ 0`),
   full support `∀ i, Xhat i ≠ 0`, and cancellation-free tropical fixed-point equations along `±ell'`,
7. the unified UFD three-term Mahler linearization + multi-direction convex-hull bound,
8. the periodic-orbit transfer-matrix eigenvector identity,
9. universal slow closed-chain collinearity (`Dsp.projLau (cross3 X Y 0) = 0`). -/
structure TrapEigenchainData (sigma : Subst 3) (beta : ℝ) (ell : Fin 3 → ℝ)
    (Dsp : SplitData sigma) (q : ℤ[X]) where
  det_zero : sigma.mat.det = 0
  G₀ : Fin 3 → ℤ
  ψZ : Fin 3 → ℤ
  hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ
  ψZ_dot_G₀ : ψZ ⬝ᵥ G₀ = 1
  ψZ_mat : ψZ ᵥ* sigma.mat = 0
  mat_G₀ : sigma.mat *ᵥ G₀ = 0
  a : Fin 3
  b : Fin 3
  hab : a ≠ b
  g : Lau 3
  h : Lau 3
  r : Lau 3
  αhat : Lau 3
  Xhat : Fin 3 → Lau 3
  fg : Dsp.projLau g = g
  fh : Dsp.projLau h = h
  fr : Dsp.projLau r = r
  fαhat : Dsp.projLau αhat = αhat
  fXhat : ∀ i, Dsp.projLau (Xhat i) = Xhat i
  hg : g ≠ 0
  hh : h ≠ 0
  hr : r ≠ 0
  hαhat : αhat ≠ 0
  hXhat : Xhat ≠ 0
  hdet : (projSubLau Dsp).det ≠ 0
  Xhat_slow : Slow sigma ell Xhat
  Xhat_closed : ∑ i : Fin 3, Dsp.projLau (mon (Pi.single i 1) - 1) * Xhat i = 0
  infl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat
  det_id : h * r * mu sigma 1 (Dsp.projLau (mon (Pi.single 0 1) - 1)) * αhat =
    g * Dsp.projLau (mon (Pi.single 0 1) - 1) * mu sigma 1 αhat * (projSubLau Dsp).det
  lc_r_eq_one : |lcLen ell r hr| = 1
  tc_r_eq_one : |tcLen ell r hr| = 1
  lc_det_eq_one : |lcLen ell (projSubLau Dsp).det hdet| = 1
  tc_det_eq_one : |tcLen ell (projSubLau Dsp).det hdet| = 1
  ev_r_eq_q0 : taylorCoeff ell 0 r = (q.coeff 0 : ℝ)
  ev_Xhat_zero : ∀ i, taylorCoeff ell 0 (Xhat i) = 0
  moment_Xhat_ne : moment ell Xhat ≠ 0
  moment_Xhat_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ moment ell Xhat =
    ((q.coeff 0 : ℝ) / beta) • moment ell Xhat
  ell' : Fin 3 → ℝ
  ell'_ne : ell' ≠ 0
  bp_abs_lt_one : |(q.coeff 0 : ℝ) / beta| < 1
  ell'_eig : ∀ b, ∑ a, ell' a * (sigma.mat a b : ℝ) = ((q.coeff 0 : ℝ) / beta) * ell' b
  ell'_inj : ∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
    observedLength ell' u = observedLength ell' v → u = v
  v_beta : Fin 3 → ℝ
  v_beta_pos : ∀ i, 0 < v_beta i
  v_beta_eig : (sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v_beta = beta • v_beta
  c_p : ℝ
  c_p_ne : c_p ≠ 0
  moment_ell'_Xhat : moment ell' Xhat = c_p • v_beta
  r_evExp_pos : ∀ s : ℝ, 0 < (q.coeff 0 : ℝ) * evExp (s • ell') r
  Xhat_evExp_pos : ∀ s : ℝ, s ≠ 0 → ∀ i : Fin 3, 0 < (c_p * s) * evExp (s • ell') (Xhat i)
  Xhat_full_supp : ∀ i : Fin 3, Xhat i ≠ 0
  tropical_fp : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
    let φ : Fin 3 → ℝ := sgn • ell'
    ∀ i : Fin 3,
      ∃ (hSi : (Finset.univ.filter fun j : Fin 3 => 0 < sigma.mat i j).Nonempty)
        (hXi : Xhat i ≠ 0)
        (hAp_ne : ∀ j, 0 < sigma.mat i j → projSubLau Dsp i j ≠ 0)
        (hmuX_ne : ∀ j, mu sigma 1 (Xhat j) ≠ 0),
        topVal (observedLength φ) (r * Xhat i) (mul_ne_zero hr hXi) =
          (Finset.univ.filter fun j : Fin 3 => 0 < sigma.mat i j).sup' hSi fun j =>
            if hj : 0 < sigma.mat i j then
              topVal (observedLength φ) (projSubLau Dsp i j * mu sigma 1 (Xhat j))
                (mul_ne_zero (hAp_ne j hj) (hmuX_ne j))
            else 0
  slow_collinear : ∀ X Y : Fin 3 → Lau 3,
    bd X = 0 → bd Y = 0 → Slow sigma ell X → Slow sigma ell Y →
    Dsp.projLau (cross3 X Y 0) = 0
  d₀ : Lau 3
  P_m : Lau 3
  Q_m : Lau 3
  D_m : Lau 3
  A_m : Lau 3
  B_m : Lau 3
  f₀' : Lau 3
  f₁ : Lau 3
  f₂' : Lau 3
  fd₀ : Dsp.projLau d₀ = d₀
  fP_m : Dsp.projLau P_m = P_m
  fQ_m : Dsp.projLau Q_m = Q_m
  fD_m : Dsp.projLau D_m = D_m
  fA_m : Dsp.projLau A_m = A_m
  fB_m : Dsp.projLau B_m = B_m
  ff₀' : Dsp.projLau f₀' = f₀'
  ff₁ : Dsp.projLau f₁ = f₁
  ff₂' : Dsp.projLau f₂' = f₂'
  hd₀ : d₀ ≠ 0
  hP_m : P_m ≠ 0
  hQ_m : Q_m ≠ 0
  hD_m : D_m ≠ 0
  hA_m : A_m ≠ 0
  hB_m : B_m ≠ 0
  hf₀' : f₀' ≠ 0
  hf₂' : f₂' ≠ 0
  h_fac : h = d₀ * P_m
  g_fac : g = d₀ * Q_m
  P_fac : P_m = D_m * A_m
  muQ_fac : mu sigma 1 Q_m = D_m * B_m
  mahler_lin : f₀' * Q_m + f₁ * D_m + f₂' * mu sigma 1 A_m * mu sigma 1 D_m = 0
  hull_bound : ∀ (phi : (Fin 3 → ℤ) → ℝ)
    (h1 : f₀' * Q_m ≠ 0) (h2 : f₁ * D_m ≠ 0) (h3 : f₂' * mu sigma 1 A_m * mu sigma 1 D_m ≠ 0),
    topVal phi (f₂' * mu sigma 1 A_m * mu sigma 1 D_m) h3 ≤
      max (topVal phi (f₀' * Q_m) h1) (topVal phi (f₁ * D_m) h2)
  periodic_eigen : ∀ (χ : (Fin 3 → ℤ) → ℂ) (hχ0 : χ 0 = 1)
    (hχadd : ∀ u v, χ (u + v) = χ u * χ v)
    (d : ℕ) (_ : ∀ v, χ ((sigma.mat ^ d) *ᵥ v) = χ v),
    let χj : ℕ → (Fin 3 → ℤ) → ℂ := fun j v => χ ((sigma.mat ^ j) *ᵥ v)
    let evj : ℕ → Lau 3 →+* ℂ := fun j =>
      evalChar (χj j) (by simp [χj, hχ0]) (fun u v => by simp [χj, Matrix.mulVec_add, hχadd])
    let lam : ℂ := ∏ j ∈ Finset.range d, evj j r
    let B : ℕ → Matrix (Fin 3) (Fin 3) ℂ :=
      Nat.rec 1 (fun j acc => acc * (projSubLau Dsp).map (evj j))
    B d *ᵥ (fun i => evalChar χ hχ0 hχadd (Xhat i)) = lam • (fun i => evalChar χ hχ0 hχadd (Xhat i))
  trap_notSlow : ∃ Z : Fin 3 → Lau 3, bd Z = 0 ∧ ¬ Slow sigma ell Z
  s : Lau 3
  fs : Dsp.projLau s = s
  hs : s ≠ 0
  det_eq_r_mul_s : (projSubLau Dsp).det = r * s
  adj_Xhat_eq : (projSubLau Dsp).adjugate *ᵥ Xhat = s • (fun i => mu sigma 1 (Xhat i))
  ev_s_zero : taylorCoeff ell 0 s = 0
  lc_s_eq_one : |lcLen ell s hs| = 1
  tc_s_eq_one : |tcLen ell s hs| = 1
  cross3_quot_pow : ∀ (Z : Fin 3 → Lau 3) (_ : bd Z = 0) (m : ℕ),
    mu sigma m (Dsp.projLau (mon (Pi.single 0 1) - 1)) * cross3 Xhat (Dsp.projChain (infl sigma m Z)) 0 =
      Dsp.projLau (mon (Pi.single 0 1) - 1) * muProd sigma s m *
        mu sigma m (cross3 Xhat (Dsp.projChain Z) 0)
  Yhat : Fin 3 → Lau 3
  Yhat_bd : bd Yhat = 0
  Yhat_proj : Dsp.projChain Yhat = r • Xhat
  Yhat_infl_pow : ∀ m : ℕ, infl sigma m Yhat = mu sigma 1 (muProd sigma r m) • Yhat
  Yhat_ne_proj : Yhat ≠ r • Xhat
  exists_distinct_psiZ_height :
    ∃ (a : Fin 3) (j₁ j₂ : Fin 3) (t₁ : Fin (sigma.img j₁).length) (t₂ : Fin (sigma.img j₂).length),
      (sigma.img j₁)[t₁] = a ∧ (sigma.img j₂)[t₂] = a ∧
      ψZ ⬝ᵥ ab ((sigma.img j₁).take t₁) ≠ ψZ ⬝ᵥ ab ((sigma.img j₂).take t₂)

/-- **Satisfiable master reduction for 3-letter split Pisot substitutions (all `q(0) ≠ 0`, zero unit assumption)**:
any real trap with `det M = 0` produces a complete `TrapEigenchainData sigma beta ell Dsp q`;
ruling out `TrapEigenchainData` unconditionally yields `TrapFree sigma beta ell`. -/
theorem no_real_trap_of_eigenchain_reduction {sigma : Subst 3} {beta : ℝ} {ell : Fin 3 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (no_eigen : TrapEigenchainData sigma beta ell Dsp q → False) :
    TrapFree sigma beta ell := by
  classical
  intro T trap o ho real
  by_cases hdetM : sigma.mat.det = 0
  · have expands := pisot.2.1
    have hb := zero_lt_one.trans expands
    have nil := ghostsDie_of_pisot pisot lengths
    obtain ⟨ψ, ne, -, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
    obtain ⟨G₀, ψZ, c, hQ, one, ψM, MG, -⟩ := split_outer_of_k_eq_one Dsp hpq hq0 hdetM ψ perron
    obtain ⟨a, b, g, h, fg, fh, hg, hh, f, S₀, α₀, hab, hff, hf0, hf2, hord_lt,
      hS₀_def, hnotSlow, hS₀_ne, hS₀_fix, hS₀_orth, hS₀_slow, heigen, -, hα₀_ne, hα₀_def,
      hdet_id, hdetA_ne, hmahler, hM_mom⟩ :=
      exact_slow_eigenchain_of_p_eq_two pisot lengths Dsp hpq hq0 hdetM ψ ne perron kill
    let Y₀ : Fin 3 → Lau 3 := chain [a, b] 0 - chain [b, a] 0
    have hS₀_infl_mat : Dsp.projChain (infl sigma 1 S₀) =
        projSubLau Dsp *ᵥ (fun d => mu sigma 1 (S₀ d)) := by
      funext i
      rw [projChain_infl_one_eq_mulVec Dsp hQ MG S₀ i]
      simp only [Matrix.mulVec, dotProduct, SplitData.projChain, hS₀_fix]
    rw [hS₀_infl_mat] at heigen
    have hf2h_fix : Dsp.projLau (f 2 * h) = f 2 * h := by rw [Dsp.projLau_mul, hff 2, fh]
    have hf0mg_fix : Dsp.projLau (f 0 * mu sigma 1 g) = f 0 * mu sigma 1 g := by
      rw [Dsp.projLau_mul, hff 0, Dsp.projLau_fix_mu fg 1]
    obtain ⟨d, r, Xhat, fd, fr, fXhat, hd, hr, hXhat_ne, hS₀_fac, hXhat_mat, hdr_eq, hXhat_prim⟩ :=
      exists_primitive_eigenchain_of_proj hb nil lengths Dsp (projSubLau Dsp)
        (fun i j => projLau_idem Dsp _) hS₀_ne hS₀_fix hf2h_fix hf0mg_fix
        (mul_ne_zero hf2 hh) (mul_ne_zero hf0 (Dsp.mu_one_ne_zero hb nil lengths fg hg)) heigen
    have hXhat_infl : Dsp.projChain (infl sigma 1 Xhat) = r • Xhat := by
      rw [← hXhat_mat]
      funext i
      rw [projChain_infl_one_eq_mulVec Dsp hQ MG Xhat i]
      simp only [Matrix.mulVec, dotProduct, SplitData.projChain, fXhat]
    have hXhat_slow : Slow sigma ell Xhat := by
      rw [hS₀_fac] at hS₀_slow
      exact Slow.of_smul lengths hb nil (Dsp.mu_ne_zero_of_projLau hb nil lengths fd hd) hS₀_slow
    have hXhat_closed : ∑ i : Fin 3, Dsp.projLau (mon (Pi.single i 1) - 1) * Xhat i = 0 := by
      have hmul : d * ∑ i : Fin 3, Dsp.projLau (mon (Pi.single i 1) - 1) * Xhat i = 0 := by
        rw [Finset.mul_sum, ← hS₀_orth]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hS₀_fac, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hd
    have hinfl_pow : ∀ m : ℕ, Dsp.projChain (infl sigma m Xhat) = muProd sigma r m • Xhat := by
      intro m
      induction m with
      | zero =>
        rw [infl_zero_level, muProd, Finset.range_zero, Finset.prod_empty, one_smul]
        funext i; exact fXhat i
      | succ m ih =>
        have h1 : infl sigma (m + 1) Xhat = infl sigma 1 (infl sigma m Xhat) := by
          rw [infl_comp, Nat.add_comm]
        rw [h1, ← Dsp.infl_projChain_one hQ MG (infl sigma m Xhat), ih, infl_smul,
          Dsp.projChain_smul, Dsp.projLau_fix_mu (Dsp.projLau_muProd fr m) 1, hXhat_infl, smul_smul]
        refine congrArg (· • Xhat) ?_
        unfold muProd
        rw [map_prod, Finset.prod_range_succ', mu_zero_level]
        refine congrArg (· * r) ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [mu_comp, Nat.add_comm]
    let wt0 : Lau 3 := Dsp.projLau (mon (Pi.single 0 1) - 1)
    have fwt0 : Dsp.projLau wt0 = wt0 := projLau_idem Dsp _
    have hwt0_ne : wt0 ≠ 0 := by
      intro h0
      have hev := congrArg (ev (observedLength ell)) h0
      rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
        ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
      exact (lengths.1 0).ne' hev
    let αhat : Lau 3 := cross3 Xhat (Dsp.projChain Y₀) 0
    have fαhat : Dsp.projLau αhat = αhat := by
      simp only [αhat, cross3, map_sub, map_mul, fXhat, SplitData.projChain, projLau_idem]
    have hα₀_fac : α₀ = d * αhat := by
      rw [hα₀_def, hS₀_fac, cross3_smul_left]; rfl
    have hαhat_ne : αhat ≠ 0 := fun h0 => hα₀_ne (by rw [hα₀_fac, h0, mul_zero])
    have hdet_simp : h * r * mu sigma 1 wt0 * αhat = g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det := by
      have hmu_d : mu sigma 1 d ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths fd hd
      have hcomb : (f 2 * d * mu sigma 1 d) *
          (h * r * mu sigma 1 wt0 * αhat - g * wt0 * mu sigma 1 αhat * (projSubLau Dsp).det) = 0 := by
        have h1 : f 0 * mu sigma 1 g * d = f 2 * h * mu sigma 1 d * r := hdr_eq.symm
        have h2 : mu sigma 1 α₀ = mu sigma 1 d * mu sigma 1 αhat := by rw [hα₀_fac, map_mul]
        linear_combination (d * mu sigma 1 wt0 * αhat) * (-h1) + d * hdet_id +
          (f 2 * g * wt0 * (projSubLau Dsp).det * d) * h2 +
          (f 0 * mu sigma 1 g * mu sigma 1 wt0 * d) * (-hα₀_fac)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (mul_ne_zero hf2 hd) hmu_d))
    have hinj_ell : ∀ u v : Fin 3 → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
        observedLength ell u = observedLength ell v → u = v :=
      fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
    have hlc_r1 : |lcLen ell r hr| = 1 :=
      abs_topCoeff_eq_one_of_eigenchain hb nil lengths Dsp (ell_add_hom ell) hinj_ell
        (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]) fr fXhat hr hXhat_ne hinfl_pow
    have htc_r1 : |tcLen ell r hr| = 1 :=
      abs_topCoeff_eq_one_of_eigenchain hb nil lengths Dsp (negell_add_hom ell)
        (fun u v hu hv e => hinj_ell u v hu hv (neg_inj.mp e))
        (fun v _ => by rw [ell_pow_hom lengths 1 v, pow_one]; ring) fr fXhat hr hXhat_ne hinfl_pow
    -- Also extract `|lcLen det| = |tcLen det| = 1` via `primitive_slow_eigenchain_of_p_eq_two_pinned`
    obtain ⟨-, -, -, -, -, -, -, hdetA_ne', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hlc_det1', htc_det1'⟩ :=
      primitive_slow_eigenchain_of_p_eq_two_pinned pisot lengths Dsp hpq hq0 hdetM ψ ne perron kill
    have hlc_det1 : |lcLen ell (projSubLau Dsp).det hdetA_ne| = 1 := hlc_det1'
    have htc_det1 : |tcLen ell (projSubLau Dsp).det hdetA_ne| = 1 := htc_det1'
    have hbdY₀ : bd Y₀ = 0 := by
      dsimp only [Y₀]
      rw [bd_sub, bd_chain, bd_chain, ab_cons, ab_cons, ab_nil, ab_cons, ab_cons, ab_nil]
      have heq : (0 : Fin 3 → ℤ) + (Pi.single a 1 + (Pi.single b 1 + 0)) =
          0 + (Pi.single b 1 + (Pi.single a 1 + 0)) := by abel
      rw [heq]; abel
    obtain ⟨-, hevr_q0, hevX_0, hmom_ne, hmom_eig⟩ :=
      ordEll_r_zero_unconditional_of_S₀ pisot lengths Dsp hpq hq0 hQ MG hbdY₀ hM_mom
        fg fh fd fr fXhat hg hh hd hr hXhat_ne hord_lt hS₀_def hS₀_fac hXhat_infl
    obtain ⟨ell', hell'_ne, hbp_lt, hell'_eig, hinj'⟩ :=
      exists_contracting_left_eigenvector_inj pisot Dsp hpq hq0 hQ one ψM MG
    obtain ⟨v_beta, c_p, hv_pos, hv_eig, hc_p_ne, hmom'⟩ :=
      moment_ell'_eigen_beta_strict_sign pisot lengths Dsp hpq hq0 hQ one ψM MG fXhat
        hXhat_ne hdetA_ne hXhat_infl hevr_q0 hevX_0 ell' hell'_ne hbp_lt hell'_eig hinj'
    obtain ⟨hr_pos, hX_pos, hX_full⟩ :=
      contracting_positivity_of_eigenchain hb Dsp hQ MG hq0 hbp_lt fXhat hXhat_infl
        hevr_q0 hevX_0 ell' hell'_eig v_beta hv_pos hv_eig hc_p_ne hmom'
    have htrop := fun sgn hsgn =>
      tropical_fixed_point_of_eigenchain hb Dsp hQ MG hq0 hbp_lt fr fXhat hr hXhat_infl
        hevr_q0 hevX_0 ell' hell'_eig hinj' v_beta hv_pos hv_eig hc_p_ne hmom' sgn hsgn
    have hslow_coll := fun X Y hX hY hsX hsY =>
      slow_closed_collinear_of_trap expands nil lengths Dsp trap o ho real X Y hX hY hsX hsY
    have hpq1 : sigma.mat.charpoly = X ^ 1 * q := by rw [pow_one]; exact hpq
    obtain ⟨d₀, P_m, Q_m, D_m, A_m, B_m, f₀', f₂',
      fd₀, fP_m, fQ_m, fD_m, fA_m, fB_m, ff₀', ff₂',
      hd₀, hP_m, hQ_m, hD_m, hA_m, hB_m, hf₀', hf₂',
      hh_fac, hg_fac, hP_fac, hQ_fac, -, -, hlin, hhull⟩ :=
      mahler_linear_of_proj expands nil lengths Dsp hpq1 hq0 fg fh (hff 0) (hff 1) (hff 2)
        hg hh hf0 hf2 hmahler
    let X_unproj : Fin 3 → Lau 3 := g • infl sigma 1 Y₀ - h • Y₀
    have hX_unproj_bd : bd X_unproj = 0 := by
      dsimp only [X_unproj]
      rw [bd_sub, bd_smul, bd_infl, hbdY₀, map_zero, mul_zero, bd_smul, hbdY₀, mul_zero, sub_zero]
    have hX_unproj_proj : Dsp.projChain X_unproj = d • Xhat := by
      rw [← hS₀_fac, hS₀_def]
      funext i
      simp only [X_unproj, Y₀, SplitData.projChain, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        map_sub, Dsp.projLau_mul, fg, fh]
    have hX_unproj_slow : Slow sigma ell X_unproj := by
      rw [← Dsp.slow_projChain_iff lengths hb, hX_unproj_proj, ← hS₀_fac]
      exact hS₀_slow
    have htrap_notSlow : ∃ Z : Fin 3 → Lau 3, bd Z = 0 ∧ ¬ Slow sigma ell Z := by
      obtain ⟨d', root, y, D₀, closed, notSlow⟩ := trap_chain lengths expands trap o ho real
      exact ⟨_, closed, notSlow⟩
    obtain ⟨s, fs, hs, hdet_fac, hadj_Xhat⟩ :=
      det_eq_r_mul_s_of_primitive_eigenchain hb nil lengths Dsp hpq1 hq0
        (projSubLau Dsp) (fun i j => projLau_idem Dsp _) hdetA_ne fr hr fXhat hXhat_prim hXhat_mat
    obtain ⟨hevs_0, hlc_s1, htc_s1⟩ :=
      eigenchain_s_pinned hb nil lengths Dsp hq0 hdetM fr fs hr hs hdetA_ne hdet_fac
        hevr_q0 hlc_r1 htc_r1 hlc_det1 htc_det1
    have hcross_quot := fun Z hZ m =>
      cross3_infl_pow_eq_muProd_s hb nil lengths Dsp hQ MG hr fXhat hXhat_closed hXhat_infl hdet_fac Z hZ m
    obtain ⟨hYhat_bd, hYhat_proj, hYhat_pow, hYhat_ne⟩ :=
      unproj_eigenchain_of_proj hb Dsp hQ one ψM MG hr fXhat hXhat_closed hX_full hXhat_infl hv_pos hv_eig
    have hψZ_ne : ψZ ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at one; norm_num at one
    have hdist_height :=
      exists_distinct_psiZ_height_of_det_ne_zero hb lengths Dsp hψZ_ne ψM hdetA_ne
    exact no_eigen
      { det_zero := hdetM
        G₀ := G₀
        ψZ := ψZ
        hQ := hQ
        ψZ_dot_G₀ := one
        ψZ_mat := ψM
        mat_G₀ := MG
        a := a
        b := b
        hab := hab
        g := g
        h := h
        r := r
        αhat := αhat
        Xhat := Xhat
        fg := fg
        fh := fh
        fr := fr
        fαhat := fαhat
        fXhat := fXhat
        hg := hg
        hh := hh
        hr := hr
        hαhat := hαhat_ne
        hXhat := hXhat_ne
        hdet := hdetA_ne
        Xhat_slow := hXhat_slow
        Xhat_closed := hXhat_closed
        infl_pow := hinfl_pow
        det_id := hdet_simp
        lc_r_eq_one := hlc_r1
        tc_r_eq_one := htc_r1
        lc_det_eq_one := hlc_det1
        tc_det_eq_one := htc_det1
        ev_r_eq_q0 := hevr_q0
        ev_Xhat_zero := hevX_0
        moment_Xhat_ne := hmom_ne
        moment_Xhat_eig := hmom_eig
        ell' := ell'
        ell'_ne := hell'_ne
        bp_abs_lt_one := hbp_lt
        ell'_eig := hell'_eig
        ell'_inj := hinj'
        v_beta := v_beta
        v_beta_pos := hv_pos
        v_beta_eig := hv_eig
        c_p := c_p
        c_p_ne := hc_p_ne
        moment_ell'_Xhat := hmom'
        r_evExp_pos := hr_pos
        Xhat_evExp_pos := hX_pos
        Xhat_full_supp := hX_full
        tropical_fp := htrop
        slow_collinear := hslow_coll
        d₀ := d₀
        P_m := P_m
        Q_m := Q_m
        D_m := D_m
        A_m := A_m
        B_m := B_m
        f₀' := f₀'
        f₁ := f 1
        f₂' := f₂'
        fd₀ := fd₀
        fP_m := fP_m
        fQ_m := fQ_m
        fD_m := fD_m
        fA_m := fA_m
        fB_m := fB_m
        ff₀' := ff₀'
        ff₁ := hff 1
        ff₂' := ff₂'
        hd₀ := hd₀
        hP_m := hP_m
        hQ_m := hQ_m
        hD_m := hD_m
        hA_m := hA_m
        hB_m := hB_m
        hf₀' := hf₀'
        hf₂' := hf₂'
        h_fac := hh_fac
        g_fac := hg_fac
        P_fac := hP_fac
        muQ_fac := hQ_fac
        mahler_lin := hlin
        hull_bound := hhull
        periodic_eigen := fun χ hχ0 hχadd d hper =>
          periodic_orbit_eigenvalue_eq Dsp hQ MG fXhat hinfl_pow χ hχ0 hχadd d hper
        trap_notSlow := htrap_notSlow
        s := s
        fs := fs
        hs := hs
        det_eq_r_mul_s := hdet_fac
        adj_Xhat_eq := hadj_Xhat
        ev_s_zero := hevs_0
        lc_s_eq_one := hlc_s1
        tc_s_eq_one := htc_s1
        cross3_quot_pow := hcross_quot
        Yhat := infl sigma 1 Xhat
        Yhat_bd := hYhat_bd
        Yhat_proj := hYhat_proj
        Yhat_infl_pow := hYhat_pow
        Yhat_ne_proj := hYhat_ne
        exists_distinct_psiZ_height := hdist_height }
  · exact no_real_trap_of_det_ne_zero pisot lengths hdetM T trap o ho real

end PillarTen

/-! ## Pillar 13: All-`(p, k)` Arity Window, `det(A_P) = 0 ⟹ TrapFree` (All `p`, `k = 1`, All `q(0) ≠ 0`),
and Height-Coboundary Closure -/

section PillarThirteen

open PisotSpec.ChainSpeed PisotSpec.ChainArity

/-- Over any integral domain `R`, a square matrix with determinant `0` has a nonzero kernel vector. -/
theorem exists_mulVec_eq_zero_of_det_eq_zero {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hdet : A.det = 0) :
    ∃ v : Fin m → R, v ≠ 0 ∧ A *ᵥ v = 0 := by
  classical
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf_inj : Function.Injective f := IsFractionRing.injective R K
  let AK : Matrix (Fin m) (Fin m) K := A.map f
  have hdetK : AK.det = 0 := by
    have h := (RingHom.map_det f A).symm
    change AK.det = f A.det at h
    rw [h, hdet, map_zero]
  obtain ⟨vK, hvK_ne, hAKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  have hsurj : ∀ i : Fin m, ∃ a : R, ∃ b : nonZeroDivisors R,
      IsLocalization.mk' K a b = vK i := fun i => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (vK i)
    exact ⟨a, b, hab⟩
  choose a b hab using hsurj
  let D : R := ∏ j : Fin m, (b j : R)
  have hD_ne : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact nonZeroDivisors.ne_zero (b j).2
  let v : Fin m → R := fun i => (∏ j ∈ Finset.univ.erase i, (b j : R)) * a i
  have hv_img : ∀ i : Fin m, f (v i) = f D * vK i := by
    intro i
    have hmul : f (b i : R) * vK i = f (a i) := by
      rw [← hab i]
      exact IsLocalization.mk'_spec' K (a i) (b i)
    have hD_split : D = (b i : R) * ∏ j ∈ Finset.univ.erase i, (b j : R) :=
      (Finset.mul_prod_erase Finset.univ (fun j => (b j : R)) (Finset.mem_univ i)).symm
    dsimp only [v]
    rw [hD_split, map_mul, map_mul, mul_comm (f (b i : R)), mul_assoc, hmul]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hvK_ne
    funext i
    have hi := hv_img i
    rw [hv0, Pi.zero_apply, map_zero] at hi
    have hDf_ne : f D ≠ 0 := fun h0 => hD_ne (hf_inj (by rwa [map_zero]))
    exact (mul_eq_zero.mp hi.symm).resolve_left hDf_ne
  · funext i
    apply hf_inj
    rw [Pi.zero_apply, map_zero]
    have hcalc : f ((A *ᵥ v) i) = f D * (AK *ᵥ vK) i := by
      simp only [Matrix.mulVec, dotProduct, AK, Matrix.map_apply, map_sum, map_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv_img j]; ring
    rw [hcalc, hAKv, Pi.zero_apply, mul_zero]

/-- **General `SplitData` commutation**: `Dsp.projLau (mu sigma 1 f) = mu sigma 1 (Dsp.projLau f)`
for ALL `n` and ALL `SplitData sigma` (direct consequence of `Dsp.comm`). -/
theorem projLau_mu_one_comm {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n) :
    Dsp.projLau (mu sigma 1 f) = mu sigma 1 (Dsp.projLau f) := by
  rw [expand f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs : AddMonoidAlgebra.single v (f.coeff v) = f.coeff v • mon v := by
    unfold mon; rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_zsmul, map_zsmul, map_zsmul, map_zsmul, Dsp.projLau_mon, mu_mon, Dsp.projLau_mon,
    mu_mon, pow_one, Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]

/-- **General projected 1-step inflation matrix identity** (ALL `n`, ALL `k`, ALL `SplitData`):
`Dsp.projChain (infl sigma 1 U) = projSubLau Dsp *ᵥ (fun j => mu sigma 1 (Dsp.projChain U j))`. -/
theorem projChain_infl_one_eq_mulVec_general {sigma : Subst n} (Dsp : SplitData sigma)
    (U : Fin n → Lau n) :
    Dsp.projChain (infl sigma 1 U) =
      projSubLau Dsp *ᵥ (fun j => mu sigma 1 (Dsp.projChain U j)) := by
  funext i
  simp only [SplitData.projChain, infl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, projSubLau, subLau, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Dsp.projLau_mul, projLau_mu_one_comm Dsp (U j), mul_comm]

/-- **General rank floor for simple-zero characteristic polynomial** (ALL `p`, ALL `q(0) ≠ 0`,
zero unit or irreducibility assumptions): if `M.charpoly = X * q` with `q.coeff 0 ≠ 0`, then
`p ≤ ((M ^ k).map (Int.castRingHom ℝ)).rank` for every `k ≥ 1`. -/
theorem rank_mat_pow_ge_of_charpoly_X_mul_q {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ) {q : ℤ[X]}
    (hpq : M.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    p ≤ ((M ^ k).map (Int.castRingHom ℝ)).rank := by
  classical
  let Mr : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := M.map (Int.castRingHom ℝ)
  have hpow_map : (M ^ k).map (Int.castRingHom ℝ) = Mr ^ k := by
    have h := RingHom.mapMatrix_apply (Int.castRingHom ℝ) (M ^ k)
    rw [← h, map_pow]; rfl
  rw [hpow_map]
  let qR : ℝ[X] := q.map (Int.castRingHom ℝ)
  have hcpR : Mr.charpoly = X * qR := by
    have h := M.charpoly_map (Int.castRingHom ℝ)
    change Mr.charpoly = M.charpoly.map (Int.castRingHom ℝ) at h
    rw [h, hpq, Polynomial.map_mul, Polynomial.map_X]
  have hq0R : qR.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hq0
  -- Step 1: `ker (Mr ^ k) ≤ ker Mr`
  have hker_le : LinearMap.ker (Mr ^ k).mulVecLin ≤ LinearMap.ker Mr.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hCH : Mr * Polynomial.aeval Mr qR = 0 := by
      have h := Matrix.aeval_self_charpoly Mr
      rw [hcpR, map_mul, Polynomial.aeval_X] at h
      exact h
    have hq_decomp : qR = Polynomial.C (qR.coeff 0) + X * qR.divX := by
      have h := Polynomial.X_mul_divX_add qR
      linear_combination -h
    have hstep : ∀ m : ℕ, 1 ≤ m → (Mr ^ (m + 1)) *ᵥ v = 0 → (Mr ^ m) *ᵥ v = 0 := by
      intro m hm hzero
      have hcomm : Mr ^ m * Polynomial.aeval Mr qR = 0 := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [pow_add, pow_one, Matrix.mul_assoc, hCH, Matrix.mul_zero]
      have h0 : (Mr ^ m * Polynomial.aeval Mr qR) *ᵥ v = 0 := by rw [hcomm, Matrix.zero_mulVec]
      have haeval : Polynomial.aeval Mr qR =
          qR.coeff 0 • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) +
            Mr * Polynomial.aeval Mr qR.divX := by
        conv_lhs => rw [hq_decomp]
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
      have hcomm2 : Mr ^ m * (Mr * Polynomial.aeval Mr qR.divX) =
          Polynomial.aeval Mr qR.divX * Mr ^ (m + 1) := by
        have h1 : Mr ^ m * Mr = Mr ^ (m + 1) := by rw [pow_succ]
        have hcomm_Mr : Commute Mr (Polynomial.aeval Mr qR.divX) := by
          show Mr * Polynomial.aeval Mr qR.divX = Polynomial.aeval Mr qR.divX * Mr
          calc Mr * Polynomial.aeval Mr qR.divX
              = Polynomial.aeval Mr (X * qR.divX) := by rw [map_mul, Polynomial.aeval_X]
            _ = Polynomial.aeval Mr (qR.divX * X) := by rw [mul_comm]
            _ = Polynomial.aeval Mr qR.divX * Mr := by rw [map_mul, Polynomial.aeval_X]
        rw [← Matrix.mul_assoc, h1]
        exact hcomm_Mr.pow_left (m + 1)
      rw [haeval, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hcomm2, Matrix.add_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_left hq0R
    have hdown : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ m → (Mr ^ (m + d)) *ᵥ v = 0 → (Mr ^ m) *ᵥ v = 0 := by
      intro d
      induction d with
      | zero => intro m _ h; simpa using h
      | succ d ih =>
        intro m hm h
        apply ih m hm
        exact hstep (m + d) (by omega) (by rw [add_assoc]; exact h)
    have h1 := hdown (k - 1) 1 le_rfl (by rw [Nat.add_sub_of_le hk]; exact hv)
    simpa [pow_one] using h1
  -- Step 2: `finrank ℝ (ker Mr) ≤ 1` via block upper-triangularization on `ker Mr ⊕ W'`
  have hker_dim : Module.finrank ℝ (LinearMap.ker Mr.mulVecLin) ≤ 1 := by
    let f : Module.End ℝ (Fin (p + 1) → ℝ) := Mr.mulVecLin
    let W : Submodule ℝ (Fin (p + 1) → ℝ) := LinearMap.ker f
    obtain ⟨W', hc⟩ := Submodule.exists_isCompl W
    let e : (W × W') ≃ₗ[ℝ] (Fin (p + 1) → ℝ) := Submodule.prodEquivOfIsCompl W W' hc
    let b₁ := Module.finBasis ℝ W
    let b₂ := Module.finBasis ℝ W'
    let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ W')) ℝ
        (Fin (p + 1) → ℝ) := (b₁.prod b₂).map e
    let g : Module.End ℝ W' := (W'.projectionOnto W hc.symm) ∘ₗ f ∘ₗ W'.subtype
    let A12 : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W')) ℝ :=
      Matrix.of fun i j => b₁.repr (W.projectionOnto W' hc (f (b₂ j))) i
    have hbinl : ∀ j : Fin (Module.finrank ℝ W), f (b (Sum.inl j)) = 0 := fun j => by
      have hb_eq : b (Sum.inl j) = (b₁ j : Fin (p + 1) → ℝ) := by
        simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply,
          Submodule.coe_prodEquivOfIsCompl']
      rw [hb_eq]
      exact LinearMap.mem_ker.mp (b₁ j).2
    have hblock : LinearMap.toMatrix b b f =
        Matrix.fromBlocks (0 : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ)
          A12 0 (LinearMap.toMatrix b₂ b₂ g) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
          hbinl j, map_zero, Finsupp.zero_apply]
      · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply]
        simp [b, e, A12, Module.Basis.map_apply, Module.Basis.prod_apply,
          Submodule.coe_prodEquivOfIsCompl']
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
          hbinl j, map_zero, Finsupp.zero_apply]
      · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
        simp [b, e, g, Module.Basis.map_apply, Module.Basis.prod_apply,
          Submodule.coe_prodEquivOfIsCompl']
    have hcp_f : f.charpoly = Mr.charpoly := by
      have h := LinearMap.charpoly_toMatrix f (Pi.basisFun ℝ (Fin (p + 1)))
      have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin (p + 1)))
          (Pi.basisFun ℝ (Fin (p + 1))) f = Mr := by
        ext i j
        simp [f, Matrix.mulVec_single]
      rw [hmat] at h; exact h.symm
    have hcp_fac : X * qR = X ^ (Module.finrank ℝ W) * (LinearMap.toMatrix b₂ b₂ g).charpoly := by
      rw [← hcpR, ← hcp_f, ← LinearMap.charpoly_toMatrix f b, hblock,
        Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_fin]
    change Module.finrank ℝ W ≤ 1
    by_contra hgt
    have hge2 : 2 ≤ Module.finrank ℝ W := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge2
    have hX2 : X * qR = X * (X * (X ^ m * (LinearMap.toMatrix b₂ b₂ g).charpoly)) := by
      rw [hcp_fac, hm, pow_add, pow_two]; ring
    have hq_div : qR = X * (X ^ m * (LinearMap.toMatrix b₂ b₂ g).charpoly) :=
      mul_left_cancel₀ Polynomial.X_ne_zero hX2
    have hc0 : qR.coeff 0 = 0 := by rw [hq_div, Polynomial.coeff_X_mul_zero]
    exact hq0R hc0
  -- Step 3: rank-nullity on `Mr ^ k`
  have hrn := LinearMap.finrank_range_add_finrank_ker (Mr ^ k).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hmono := Submodule.finrank_mono hker_le
  have hrank : (Mr ^ k).rank = Module.finrank ℝ (LinearMap.range (Mr ^ k).mulVecLin) := rfl
  omega

/-- **Slow 1-step-inflated minor floor** (ALL `n`, ALL `k`, ALL `q(0) ≠ 0`, zero unit assumptions):
there are `rank (M ^ (n + 1)) - 1` exactly slow closed chains whose **1-step projected
inflations** `Dsp.projChain (infl sigma 1 (X j))` have a nonzero square minor! -/
theorem exists_slow_infl_minor {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) :
    ∃ X : Fin (((sigma.mat ^ (n + 1)).map (Int.castRingHom ℝ)).rank - 1) → Fin n → Lau n,
        (∀ j, bd (X j) = 0) ∧ (∀ j, Slow sigma ell (X j)) ∧
        ∃ rows : Fin (((sigma.mat ^ (n + 1)).map (Int.castRingHom ℝ)).rank - 1) → Fin n,
          Function.Injective rows ∧
          (Matrix.of fun i j => Dsp.projChain (infl sigma 1 (X j)) (rows i)).det ≠ 0 := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  have hall : ∀ φ : Fin n → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat ^ n) *ᵥ D) = 0 := fun φ kill => by
    rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨a⟩⟩
    · exact ⟨0, fun D => by simp [observedLength]⟩
    · exact ⟨_, slow_only_length_sub pisot lengths φ kill a⟩
  set Mr : Matrix (Fin n) (Fin n) ℝ := (sigma.mat ^ (n + 1)).map (Int.castRingHom ℝ) with hMr
  set d := Mr.rank - 1 with hd
  let S : Set (Fin n → ℝ) :=
    {y | ∃ X, bd X = 0 ∧ Slow sigma ell X ∧ moment ell (infl sigma 1 X) = y}
  let V := Submodule.span ℝ S
  let W := LinearMap.range Mr.mulVecLin
  let L : Module.Dual ℝ (Fin n → ℝ) := Fintype.linearCombination ℝ (fun a => ell a)
  have rep : ∀ (ψ : Module.Dual ℝ (Fin n → ℝ)) (y : Fin n → ℝ),
      ψ y = ∑ a, ψ (Pi.single a 1) * y a := by
    intro ψ y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (Pi.single a (y a) : Fin n → ℝ) = y a • Pi.single a 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have le : V.dualAnnihilator ≤ W.dualAnnihilator ⊔ Submodule.span ℝ {L} := by
    intro ψ hψ
    rw [Submodule.mem_dualAnnihilator] at hψ
    let φ : Fin n → ℝ := fun a => ∑ b, ψ (Pi.single b 1) * (sigma.mat b a : ℝ)
    have hkill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0 := by
      intro X hX hsp
      have h1 := hψ _ (Submodule.subset_span ⟨X, hX, hsp, rfl⟩)
      rw [rep] at h1
      have hmom := moment_infl lengths 1 hX (fun b => ψ (Pi.single b 1))
      rw [pow_one, pow_one] at hmom
      rw [hmom] at h1
      have hobs : ∀ a, observedLength (fun b => ψ (Pi.single b 1)) (sigma.mat *ᵥ Pi.single a 1) = φ a := fun a => by
        simp only [observedLength, φ, Matrix.mulVec_single_one]; rfl
      simp_rw [hobs] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb.ne'
    obtain ⟨c, hc⟩ := hall φ hkill
    let c' : ℝ := c / beta
    have key : ∀ b, ∑ a, (ψ (Pi.single a 1) - c' * ell a) * Mr a b = 0 := by
      intro b
      have h := hc (Pi.single b 1)
      have hpow : sigma.mat ^ (n + 1) = sigma.mat * sigma.mat ^ n := by rw [pow_succ']
      have hMr_ab : ∀ a, Mr a b = ∑ k, (sigma.mat a k : ℝ) * ((sigma.mat ^ n) k b : ℝ) := by
        intro a
        rw [hMr, Matrix.map_apply, Int.coe_castRingHom, hpow, Matrix.mul_apply]
        push_cast; rfl
      have hL_eig : ∀ k, ∑ a, ell a * (sigma.mat a k : ℝ) = beta * ell k := by
        intro k
        have := (lengths.2 k).symm
        simpa [dotProduct, Matrix.vecMul, mul_comm] using this
      calc ∑ a, (ψ (Pi.single a 1) - c' * ell a) * Mr a b
          = ∑ a, (ψ (Pi.single a 1) - c' * ell a) *
              ∑ k, (sigma.mat a k : ℝ) * ((sigma.mat ^ n) k b : ℝ) :=
            Finset.sum_congr rfl fun a _ => by rw [hMr_ab a]
        _ = ∑ k, (∑ a, (ψ (Pi.single a 1) - c' * ell a) * (sigma.mat a k : ℝ)) *
              ((sigma.mat ^ n) k b : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ k, (φ k - c * ell k) * ((sigma.mat ^ n) k b : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            refine congrArg (· * _) ?_
            simp only [sub_mul, Finset.sum_sub_distrib, φ]
            refine congrArg (_ - ·) ?_
            rw [show ∑ a, c' * ell a * (sigma.mat a k : ℝ) =
                c' * ∑ a, ell a * (sigma.mat a k : ℝ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring]
            rw [hL_eig k]
            dsimp only [c']; field_simp [hb.ne']
        _ = observedLength (φ - c • ell) ((sigma.mat ^ n) *ᵥ Pi.single b 1) := by
            simp only [observedLength, Matrix.mulVec_single, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ => by simp [Matrix.col]
        _ = 0 := h
    have expand : ∀ y : Fin n → ℝ,
        (ψ - c' • L) y = ∑ a, (ψ (Pi.single a 1) - c' * ell a) * y a := by
      intro y
      rw [LinearMap.sub_apply, LinearMap.smul_apply, rep ψ y]
      simp only [L, Fintype.linearCombination_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hW : ψ - c' • L ∈ W.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      rintro w ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, expand]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc ∑ a, (ψ (Pi.single a 1) - c' * ell a) * (Mr a b * z b)
          = z b * ∑ a, (ψ (Pi.single a 1) - c' * ell a) * Mr a b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [key b, mul_zero]
    have e : ψ = (ψ - c' • L) + c' • L := by abel
    rw [e]
    exact Submodule.add_mem_sup hW (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have annV := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have annW := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at annV annW
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.dualAnnihilator (Submodule.span ℝ {L})
  have hL : Module.finrank ℝ (Submodule.span ℝ ({L} : Set (Module.Dual ℝ (Fin n → ℝ)))) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({L} : Set (Module.Dual ℝ (Fin n → ℝ)))
  have hmono := Submodule.finrank_mono le
  have hrankW : Mr.rank = Module.finrank ℝ W := rfl
  have dim : d ≤ Module.finrank ℝ V := by omega
  obtain ⟨b, bS, spanb, indep⟩ := exists_linearIndependent ℝ S
  have fin : b.Finite := indep.setFinite
  have card : Module.finrank ℝ (Submodule.span ℝ b) = fin.toFinset.card := by
    have : Fintype b := fin.fintype
    rw [finrank_span_set_eq_card indep, Set.Finite.toFinset_eq_toFinset fin]
  rw [spanb] at card
  rw [card] at dim
  obtain ⟨t, tb, tc⟩ := Finset.exists_subset_card_eq dim
  let e : Fin d ≃ t := (t.equivFinOfCardEq tc).symm
  have mem (j : Fin d) : ((e j : t) : Fin n → ℝ) ∈ b :=
    (Set.Finite.mem_toFinset fin).mp (tb (e j).2)
  choose X h₁ h₂ h₃ using fun j => bS (mem j)
  have hindep : LinearIndependent ℝ (fun j => moment ell (infl sigma 1 (X j))) := by
    have heq : (fun j => moment ell (infl sigma 1 (X j))) =
        fun j => ((⟨_, mem j⟩ : b) : Fin n → ℝ) := funext fun j => h₃ j
    rw [heq]
    exact indep.comp (fun j => ⟨_, mem j⟩) fun j₁ j₂ h => by
      have h' : ((e j₁ : t) : Fin n → ℝ) = ((e j₂ : t) : Fin n → ℝ) :=
        congrArg (fun x : b => (x : Fin n → ℝ)) h
      exact e.injective (Subtype.ext h')
  obtain ⟨rows, hrows, hdet⟩ := exists_rows_det_ne_zero _ hindep
  refine ⟨X, h₁, h₂, rows, hrows, ?_⟩
  refine det_ne_zero ell _ (fun i j => ?_) ?_
  · simp only [Matrix.of_apply, SplitData.projChain]
    have haug := aug_zero (by rw [bd_infl (sigma := sigma) (k := 1), h₁ j, map_zero]) (rows i)
    have h0 : ev (fun _ => (1 : ℝ)) (Dsp.projLau (infl sigma 1 (X j) (rows i))) =
        ev (fun _ => (1 : ℝ)) (infl sigma 1 (X j) (rows i)) := by
      have h1 := taylorCoeff_projLau lengths hb Dsp 0 (infl sigma 1 (X j) (rows i))
      simpa [taylorCoeff] using h1
    rw [h0]; exact haug
  · have eA : (Matrix.of fun i j => ev (observedLength ell)
        ((Matrix.of fun i j => Dsp.projChain (infl sigma 1 (X j)) (rows i)) i j)) =
        Matrix.of fun i j => moment ell (infl sigma 1 (X j)) (rows i) := by
      ext i j
      simp only [Matrix.of_apply, SplitData.projChain]
      have h1 := taylorCoeff_projLau lengths hb Dsp 1 (infl sigma 1 (X j) (rows i))
      simpa [taylorCoeff, moment] using h1
    rw [eA]; exact hdet

/-- **Unconditional `TrapFree` when `(projSubLau Dsp).det = 0`** (ALL `p ≥ 1`, `k = 1`,
ALL `q(0) ≠ 0`, ZERO unit or irreducibility assumptions!):
if `charpoly(M) = X * q` (`q(0) ≠ 0`) and `(projSubLau Dsp).det = 0`, then the `p - 1` slow closed
chains from `exists_slow_infl_minor` already span `A_P(ker (μ₁ v_P)^T)` over `Frac(Lau_P)`,
forcing every closed chain to grow strictly slower than `beta` and eliminating all real traps! -/
theorem no_real_trap_of_projSubLau_det_eq_zero {p : ℕ} (hp : 1 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (hdet0 : (projSubLau Dsp).det = 0) :
    TrapFree sigma beta ell := by
  classical
  have expands := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  intro T trap o ho real
  obtain ⟨dZ, rootZ, yZ, DZ, hZ_bd, hZ_ns⟩ := trap_chain lengths expands trap o ho real
  set Z_trap := chain (sigma.iter dZ rootZ ++ yZ) DZ - chain (yZ ++ sigma.iter dZ rootZ) DZ with hZ_trap
  obtain ⟨X_all, hX_bd, hX_sl, rows_all, hrows_inj, hminor_ne⟩ :=
    exists_slow_infl_minor pisot lengths Dsp
  have hrank : p ≤ ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank :=
    rank_mat_pow_ge_of_charpoly_X_mul_q sigma.mat hpq hq0 (by omega)
  -- Wait: if `rank = p + 1` then `det M ≠ 0`, impossible since `charpoly = X * q`.
  -- So `rank = p`, hence `rank - 1 = p - 1`!
  have hdetM : sigma.mat.det = 0 := by
    have h0 : sigma.mat.charpoly.eval 0 = 0 := by rw [hpq]; simp
    have hev : sigma.mat.charpoly.eval 0 = (-sigma.mat).det := by
      have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) (Matrix.charmatrix sigma.mat)
      change sigma.mat.charpoly.eval 0 = ((Matrix.charmatrix sigma.mat).map (Polynomial.eval 0)).det at h
      rw [h]
      refine congrArg Matrix.det ?_; ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [hev, Matrix.det_neg, Fintype.card_fin] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
  have hrank_le : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank ≤ p := by
    by_contra hgt
    have hfull : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank = p + 1 := by
      have hle := Matrix.rank_le_width ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ))
      omega
    have hdet_pow : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).det = 0 := by
      have h1 := (RingHom.map_det (Int.castRingHom ℝ) (sigma.mat ^ (p + 1 + 1))).symm
      change ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).det =
        ((sigma.mat ^ (p + 1 + 1)).det : ℝ) at h1
      rw [h1, Matrix.det_pow, hdetM, zero_pow (by omega), Int.cast_zero]
    have hker0 : LinearMap.ker ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hr : Module.finrank ℝ (LinearMap.range
          ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin) = p + 1 := hfull
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v0, hv0_ne, hv0_mul⟩ :=
      exists_mulVec_eq_zero_of_det_eq_zero ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)) hdet_pow
    have hv0_mem : v0 ∈ LinearMap.ker ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin :=
      hv0_mul
    rw [hker0, Submodule.mem_bot] at hv0_mem
    exact hv0_ne hv0_mem
  have hrank_eq : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1 = p - 1 := by omega
  let e_idx : Fin (p - 1) ≃ Fin (((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1) :=
    finCongr hrank_eq.symm
  let X : Fin (p - 1) → Fin (p + 1) → Lau (p + 1) := fun j => X_all (e_idx j)
  let rows : Fin (p - 1) → Fin (p + 1) := fun i => rows_all (e_idx i)
  let Z : Fin (p - 1) → Fin (p + 1) → Lau (p + 1) := fun j => Dsp.projChain (infl sigma 1 (X j))
  let U : Fin (p - 1) → Fin (p + 1) → Lau (p + 1) := fun j a => mu sigma 1 (Dsp.projChain (X j) a)
  let Zt : Fin (p + 1) → Lau (p + 1) := Dsp.projChain (infl sigma 1 Z_trap)
  let Ut : Fin (p + 1) → Lau (p + 1) := fun a => mu sigma 1 (Dsp.projChain Z_trap a)
  have hminor : (Matrix.of fun i j => Z j (rows i)).det ≠ 0 := by
    have hreidx : (Matrix.of fun i j => Z j (rows i)) =
        Matrix.reindex e_idx.symm e_idx.symm
          (Matrix.of fun i j => Dsp.projChain (infl sigma 1 (X_all j)) (rows_all i)) := by
      ext i j; simp [Z, X, rows]
    rw [hreidx, Matrix.det_reindex_self]
    exact hminor_ne
  -- Work in the integral domain `R = Dsp.projLau.range`!
  let R := Dsp.projLau.range
  have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  let toR : (x : Lau (p + 1)) → Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
  let A : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun i j => toR (projSubLau Dsp i j) (projLau_idem Dsp _)
  have hdetA_R : A.det = 0 := by
    apply Subtype.ext
    have h := (RingHom.map_det R.subtype A).symm
    have hsub : R.subtype.mapMatrix A = projSubLau Dsp := by ext i j; rfl
    rw [hsub] at h
    exact h.symm.trans hdet0
  obtain ⟨wR, hwR_ne, hAwR⟩ := exists_mulVec_eq_zero_of_det_eq_zero A hdetA_R
  let w : Fin (p + 1) → Lau (p + 1) := fun a => (wR a).val
  have hw_ne : w ≠ 0 := fun h0 => hwR_ne (funext fun a => Subtype.ext (congrFun h0 a))
  have hAw : projSubLau Dsp *ᵥ w = 0 := by
    funext i
    have hi := congrArg Subtype.val (congrFun hAwR i)
    simpa [Matrix.mulVec, dotProduct, A, w, toR, AddSubmonoidClass.coe_finsetSum] using hi
  -- Weight vector `wt a = Dsp.projLau (mon (Pi.single a 1) - 1)` and its `mu 1` image `mwt`
  let wt : Fin (p + 1) → Lau (p + 1) := fun a => Dsp.projLau (mon (Pi.single a 1) - 1)
  let mwt : Fin (p + 1) → Lau (p + 1) := fun a => mu sigma 1 (wt a)
  have hmwt_ne : mwt 0 ≠ 0 := by
    have hwt0 : wt 0 ≠ 0 := by
      intro h0
      have hev := congrArg (ev (observedLength ell)) h0
      rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
        ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
      exact (lengths.1 0).ne' hev
    exact Dsp.mu_one_ne_zero hb (ghosts_die pisot lengths) lengths (projLau_idem Dsp _) hwt0
  have hwt_A : (projSubLau Dsp)ᵀ *ᵥ wt = mwt := by
    funext j
    have hab1 : ab (sigma.iter 1 j) = (sigma.mat ^ 1) *ᵥ Pi.single j 1 := by
      have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [j]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] using h
    have hbd1 : Dsp.projLau (bd (chain (sigma.iter 1 j) 0)) = mwt j := by
      rw [bd_chain, zero_add, hab1, map_sub, Dsp.projLau_mon, mon_zero, map_one]
      change mon (Dsp.P *ᵥ sigma.mat ^ 1 *ᵥ Pi.single j 1) - 1 =
        mu sigma 1 (Dsp.projLau (mon (Pi.single j 1) - 1))
      rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon,
        pow_one, Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]
    rw [← hbd1]
    unfold bd
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, projSubLau, wt]
    refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, mul_comm]; rfl
  have horth_w : mwt ⬝ᵥ w = 0 := by
    rw [← hwt_A]
    have hcalc : (projSubLau Dsp)ᵀ *ᵥ wt ⬝ᵥ w = wt ⬝ᵥ (projSubLau Dsp *ᵥ w) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcalc, hAw, dotProduct_zero]
  have horth_closed : ∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 →
      mwt ⬝ᵥ (fun a => mu sigma 1 (Dsp.projChain Y a)) = 0 := by
    intro Y hY
    have h1 := congrArg (fun f => mu sigma 1 (Dsp.projLau f)) hY
    rw [map_zero, map_zero] at h1
    unfold bd at h1
    rw [map_sum, map_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun a _ => by
      simp only [mwt, wt, SplitData.projChain, Dsp.projLau_mul, map_mul]
  -- Assemble the `(p + 1) × (p + 1)` matrix `B` over `R` with columns `[w, U_0..U_{p-2}, Ut]`
  let col : Fin (p + 1) → Fin (p + 1) → Lau (p + 1) := fun k =>
    if hk0 : k.val = 0 then w
    else if hklt : k.val < p then U ⟨k.val - 1, by omega⟩
    else Ut
  have fcol : ∀ k a, Dsp.projLau (col k a) = col k a := by
    intro k a
    dsimp only [col]
    split_ifs
    · exact hfixR (wR a)
    · dsimp only [U, SplitData.projChain]
      rw [projLau_mu_one_comm, projLau_idem]
    · dsimp only [Ut, SplitData.projChain]
      rw [projLau_mu_one_comm, projLau_idem]
  let BR : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun a k => toR (col k a) (fcol k a)
  have hB_orth : ∀ k : Fin (p + 1), mwt ⬝ᵥ col k = 0 := by
    intro k
    dsimp only [col]
    split_ifs with hk0 hklt
    · exact horth_w
    · exact horth_closed _ (hX_bd _)
    · exact horth_closed _ hZ_bd
  have hdetB_R : BR.det = 0 := by
    let B_lau : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)) := BR.map R.subtype
    have hBT : B_lauᵀ *ᵥ mwt = 0 := by
      funext k
      have hk := hB_orth k
      simpa [Matrix.mulVec, dotProduct, B_lau, BR, toR, mul_comm] using hk
    have hdet_smul : B_lauᵀ.det • mwt = 0 := by
      calc B_lauᵀ.det • mwt = (B_lauᵀ.det • 1) *ᵥ mwt := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (B_lauᵀ.adjugate * B_lauᵀ) *ᵥ mwt := by rw [Matrix.adjugate_mul]
        _ = B_lauᵀ.adjugate *ᵥ (B_lauᵀ *ᵥ mwt) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hBT, Matrix.mulVec_zero]
    have h0 := congrFun hdet_smul 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hdetB_lau : B_lau.det = 0 := by
      rw [← Matrix.det_transpose]
      exact (mul_eq_zero.mp h0).resolve_right hmwt_ne
    apply Subtype.ext
    have h := (RingHom.map_det R.subtype BR).symm
    exact h.symm.trans hdetB_lau
  obtain ⟨cR, hcR_ne, hBcR⟩ := exists_mulVec_eq_zero_of_det_eq_zero BR hdetB_R
  let c : Fin (p + 1) → Lau (p + 1) := fun k => (cR k).val
  have hc_ne : c ≠ 0 := fun h0 => hcR_ne (funext fun k => Subtype.ext (congrFun h0 k))
  have hcomb_U : ∑ k : Fin (p + 1), c k • col k = 0 := by
    funext a
    have ha := congrArg Subtype.val (congrFun hBcR a)
    simpa [Matrix.mulVec, dotProduct, BR, c, toR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddSubmonoidClass.coe_finsetSum, mul_comm] using ha
  -- Apply `projSubLau Dsp *ᵥ` to kill `w`:
  have hcomb_Z : ∑ k : Fin (p + 1), c k • (projSubLau Dsp *ᵥ col k) = 0 := by
    have h1 := congrArg (projSubLau Dsp *ᵥ ·) hcomb_U
    rw [Matrix.mulVec_zero] at h1
    refine Eq.trans ?_ h1
    funext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  let k_last : Fin (p + 1) := ⟨p, by omega⟩
  have hcol_0 : col ⟨0, by omega⟩ = w := by simp [col]
  have hcol_last : col k_last = Ut := by
    dsimp only [col, k_last]
    rw [dif_neg (by omega), dif_neg (by omega)]
  have hcol_mid : ∀ j : Fin (p - 1), col ⟨j.val + 1, by omega⟩ = U j := by
    intro j
    dsimp only [col]
    rw [dif_neg (by omega), dif_pos (by omega)]
    rfl
  have hA_col : ∀ k : Fin (p + 1), projSubLau Dsp *ᵥ col k =
      if hk0 : k.val = 0 then 0
      else if hklt : k.val < p then Z ⟨k.val - 1, by omega⟩
      else Zt := by
    intro k
    dsimp only [col]
    split_ifs
    · exact hAw
    · exact (projChain_infl_one_eq_mulVec_general Dsp (X _)).symm
    · exact (projChain_infl_one_eq_mulVec_general Dsp Z_trap).symm
  have hrel_Z : c k_last • Zt + ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ • Z j = 0 := by
    rw [← hcomb_Z]
    have hsplit : ∑ k : Fin (p + 1), c k • (projSubLau Dsp *ᵥ col k) =
        c ⟨0, by omega⟩ • (projSubLau Dsp *ᵥ col ⟨0, by omega⟩) +
        c k_last • (projSubLau Dsp *ᵥ col k_last) +
        ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ • (projSubLau Dsp *ᵥ col ⟨j.val + 1, by omega⟩) := by
      have huniv : (Finset.univ : Finset (Fin (p + 1))) =
          insert ⟨0, by omega⟩ (insert k_last
            (Finset.univ.image fun j : Fin (p - 1) => (⟨j.val + 1, by omega⟩ : Fin (p + 1)))) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        by_cases hk0 : k.val = 0
        · left; ext; exact hk0
        · by_cases hkp : k.val = p
          · right; left; ext; exact hkp
          · right; right; exact ⟨⟨k.val - 1, by omega⟩, trivial, by ext; simp; omega⟩
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
      · abel
      · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; simp at this; exact this
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; have := congrArg Fin.val h; dsimp [k_last] at this; omega
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨fun h => by have := congrArg Fin.val h; dsimp [k_last] at this; omega,
          fun j h => by have := congrArg Fin.val h; simp at this⟩
    rw [hsplit, hcol_0, hAw, smul_zero, zero_add, hcol_last,
      (projChain_infl_one_eq_mulVec_general Dsp Z_trap).symm]
    refine congrArg (c k_last • Zt + ·) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol_mid j, (projChain_infl_one_eq_mulVec_general Dsp (X j)).symm]
  -- Prove `c k_last ≠ 0`!
  have hclast_ne : c k_last ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hrel_Z
    let Msub : Matrix (Fin (p - 1)) (Fin (p - 1)) (Lau (p + 1)) :=
      Matrix.of fun i j => Z j (rows i)
    let cmid : Fin (p - 1) → Lau (p + 1) := fun j => c ⟨j.val + 1, by omega⟩
    have hMcmid : Msub *ᵥ cmid = 0 := by
      funext i
      have hi := congrFun hrel_Z (rows i)
      simpa [Msub, cmid, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hi
    have hcmid0 : cmid = 0 := by
      have hdet_smul : Msub.det • cmid = 0 := by
        calc Msub.det • cmid = (Msub.det • 1) *ᵥ cmid := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = (Msub.adjugate * Msub) *ᵥ cmid := by rw [Matrix.adjugate_mul]
          _ = Msub.adjugate *ᵥ (Msub *ᵥ cmid) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hMcmid, Matrix.mulVec_zero]
      funext j
      have hj := congrFun hdet_smul j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hminor
    have hc0_w : c ⟨0, by omega⟩ • w = 0 := by
      rw [← hcomb_U]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [hcol_0]
      · intro k _ hkne
        by_cases hkp : k = k_last
        · rw [hkp, h0, zero_smul]
        · have hklt : k.val < p := by
            have := k.isLt; have : k.val ≠ p := fun e => hkp (Fin.ext e); omega
          have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun e => hkne (Fin.ext e)
          have hcm : c k = 0 := by
            have h1 := congrFun hcmid0 ⟨k.val - 1, by omega⟩
            have heq : (⟨(⟨k.val - 1, by omega⟩ : Fin (p - 1)).val + 1, by omega⟩ : Fin (p + 1)) = k := by
              ext; simp; omega
            simpa only [cmid, heq, Pi.zero_apply] using h1
          rw [hcm, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc0_eq : c ⟨0, by omega⟩ = 0 := by
      obtain ⟨a₀, ha₀⟩ : ∃ a₀, w a₀ ≠ 0 := Function.ne_iff.mp hw_ne
      have h := congrFun hc0_w a₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right ha₀
    apply hc_ne
    funext k
    by_cases hk0 : k = ⟨0, by omega⟩
    · rw [hk0]; exact hc0_eq
    · by_cases hkp : k = k_last
      · rw [hkp]; exact h0
      · have hklt : k.val < p := by
          have := k.isLt; have : k.val ≠ p := fun e => hkp (Fin.ext e); omega
        have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun e => hk0 (Fin.ext e)
        have hcm := congrFun hcmid0 ⟨k.val - 1, by omega⟩
        have heq : (⟨(⟨k.val - 1, by omega⟩ : Fin (p - 1)).val + 1, by omega⟩ : Fin (p + 1)) = k := by
          ext; simp; omega
        simpa only [cmid, heq, Pi.zero_apply] using hcm
  -- Now `c k_last • Zt = - ∑ j, c _ • Z j` is slow!
  have hZt_smul_sl : Slow sigma ell (c k_last • Zt) := by
    have heq : c k_last • Zt = -(∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ • Z j) :=
      eq_neg_of_add_eq_zero_left hrel_Z
    rw [heq]
    refine Slow.neg (Slow.sum lengths hb.le Finset.univ _ fun j _ => ?_)
    refine Slow.smul lengths hb.le ?_ _
    rw [Slow.projChain_iff lengths hb Dsp]
    exact (hX_sl (e_idx j)).inflate 1
  have hclast_mu : mu sigma (p + 1) (c k_last) ≠ 0 :=
    Dsp.mu_ne_zero_of_projLau hb (ghosts_die pisot lengths) lengths (hfixR (cR k_last)) hclast_ne
  have hZt_sl : Slow sigma ell Zt :=
    Slow.of_smul lengths hb (ghosts_die pisot lengths) hclast_mu hZt_smul_sl
  exact hZ_ns (Slow.of_infl lengths hb 1 ((Slow.projChain_iff lengths hb Dsp _).mp hZt_sl))

/-- **Unconditional `TrapFree` for every height-coboundary substitution** (ALL `p ≥ 1`, `k = 1`,
ALL `q(0) ≠ 0`, ZERO unit or irreducibility assumptions!): combines
`det_projSubLau_eq_zero_of_height_coboundary` + `no_real_trap_of_projSubLau_det_eq_zero`. -/
theorem no_real_trap_of_height_coboundary {p : ℕ} (hp : 1 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {ψZ : Fin (p + 1) → ℤ} (hψZ_ne : ψZ ≠ 0) (ψM : ψZ ᵥ* sigma.mat = 0)
    (c : Fin (p + 1) → ℤ)
    (hcob : ∀ (j : Fin (p + 1)) (t : Fin (sigma.img j).length),
      ψZ ⬝ᵥ ab ((sigma.img j).take t) = c ((sigma.img j)[t])) :
    TrapFree sigma beta ell :=
  no_real_trap_of_projSubLau_det_eq_zero hp pisot lengths Dsp hpq hq0
    (det_projSubLau_eq_zero_of_height_coboundary (zero_lt_one.trans pisot.2.1) lengths Dsp hψZ_ne ψM c hcob)

/-- **The All-`(p, k)` Arity Window** (ALL `p`, ALL `k`, ALL `q(0) ≠ 0`, ZERO unit or irreducibility
assumptions): packages the exact two-sided rank squeeze on slow closed chains:
1. Lower floor (unconditional, `ChainArity.exists_slow_minor`): `rank(M^(p+1)) - 1` slow closed
   chains with a non-ghost minor.
2. Upper ceiling (on any real trap, `trap_slow_det_mem_ghost`): the last-`p` minor of every `p` slow
   closed chains lies in `ghost sigma`. -/
theorem all_pk_arity_window {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap (p + 1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p + 1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    (∃ X : Fin (((sigma.mat ^ (p + 1)).map (Int.castRingHom ℝ)).rank - 1) → Fin (p + 1) → Lau (p + 1),
        (∀ j, bd (X j) = 0) ∧ (∀ j, Slow sigma ell (X j)) ∧
        ∃ rows : Fin (((sigma.mat ^ (p + 1)).map (Int.castRingHom ℝ)).rank - 1) → Fin (p + 1),
          Function.Injective rows ∧ mu sigma (p + 1) (Matrix.of fun i j => X j (rows i)).det ≠ 0) ∧
    (∀ X : Fin p → Fin (p + 1) → Lau (p + 1),
      (∀ j, bd (X j) = 0) → (∀ j, Slow sigma ell (X j)) →
      (Matrix.of fun (i j : Fin p) => X j i.succ).det ∈ ghost sigma) :=
  ⟨exists_slow_minor pisot lengths,
    fun X hclosed hslow => trap_slow_det_mem_ghost pisot lengths trap o ho real X hclosed hslow⟩

end PillarThirteen

/-! ## Pillar 14: All-`p` Codimension-1 Dual-Quotient 2-Form, Exact `s`-Recurrence, and
Dimension-Free Master Reduction (ALL `p ≥ 1`, `k = 1`, ALL `q(0) ≠ 0`, ZERO fixed `n`,
ZERO unit assumption, ZERO irreducibility assumption, ZERO single-prime assumption) -/

section PillarFourteen

open PisotSpec.ChainSpeed PisotSpec.ChainArity

/-- **3-line dimension-free cofactor proportionality**: if every column of `M : Matrix (Fin (p + 1)) (Fin p) R`
is orthogonal to `wt : Fin (p + 1) → R`, then replacing column `0` by `e_a` vs `e_b` scales the
determinant by `wt a` vs `wt b`:
`wt b * det [e_a | M] = wt a * det [e_b | M]`. -/
theorem det_consCol_single_proportional {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin p) R) (wt : Fin (p + 1) → R) (hwt_ne : wt ≠ 0)
    (horth : ∀ j : Fin p, wt ⬝ᵥ (fun i => M i j) = 0) (a b : Fin (p + 1)) :
    let consCol : (Fin (p + 1) → R) → Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
      fun v => Matrix.of fun i j =>
        if hj : j.val = 0 then v i else M i ⟨j.val - 1, by omega⟩
    wt b * (consCol (Pi.single a 1)).det = wt a * (consCol (Pi.single b 1)).det := by
  intro consCol
  let v : Fin (p + 1) → R := wt b • Pi.single a 1 - wt a • Pi.single b 1
  have hv_orth : wt ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    ring
  have hNv : (consCol v)ᵀ *ᵥ wt = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, consCol, Matrix.of_apply,
      Pi.zero_apply]
    split_ifs with hj
    · simpa [dotProduct, mul_comm] using hv_orth
    · simpa [dotProduct, mul_comm] using horth ⟨j.val - 1, by omega⟩
  have hdet_v : (consCol v).det = 0 := by
    have hsmul : (consCol v)ᵀ.det • wt = 0 := by
      calc (consCol v)ᵀ.det • wt = ((consCol v)ᵀ.det • 1) *ᵥ wt := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = ((consCol v)ᵀ.adjugate * (consCol v)ᵀ) *ᵥ wt := by rw [Matrix.adjugate_mul]
        _ = (consCol v)ᵀ.adjugate *ᵥ ((consCol v)ᵀ *ᵥ wt) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hNv, Matrix.mulVec_zero]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, wt i₀ ≠ 0 := Function.ne_iff.mp hwt_ne
    have h := congrFun hsmul i₀
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [← Matrix.det_transpose]
    exact (mul_eq_zero.mp h).resolve_right hi₀
  have hupd_gen : ∀ u : Fin (p + 1) → R,
      consCol u = (consCol (Pi.single a 1)).updateCol ⟨0, by omega⟩ u := by
    intro u; ext i j
    simp only [consCol, Matrix.of_apply, Matrix.updateCol_apply]
    by_cases hj : j = ⟨0, by omega⟩
    · rw [if_pos hj, dif_pos (congrArg Fin.val hj)]
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [if_neg hj, dif_neg hj0, dif_neg hj0]
  have hlin : (consCol v).det =
      wt b * (consCol (Pi.single a 1)).det - wt a * (consCol (Pi.single b 1)).det := by
    rw [hupd_gen v, show v = wt b • Pi.single a 1 + (-wt a) • Pi.single b 1 by
        funext i; simp [v, sub_eq_add_neg],
      Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul,
      ← hupd_gen (Pi.single a 1), ← hupd_gen (Pi.single b 1)]
    ring
  rw [hlin] at hdet_v
  exact sub_eq_zero.mp hdet_v

/-- **Dimension-free UFD GCD helper**: for any ring hom `muR : R →+* R` preserving `IsRelPrime`
on a `GCDMonoid` / `UFD` `R`, any prime dividing every `muR (v i)` divides `muR (vecGcd v)`. -/
theorem prime_dvd_hom_vecGcd {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    (muR : R →+* R) (hrel_mu : ∀ g h : R, IsRelPrime g h → IsRelPrime (muR g) (muR h))
    {m : ℕ} (v : Fin m → R) (π : R) (hπ : Prime π)
    (hall : ∀ i : Fin m, π ∣ muR (v i)) :
    π ∣ muR (vecGcd v) := by
  induction m with
  | zero =>
    change π ∣ muR 0; rw [map_zero]; exact dvd_zero π
  | succ m ih =>
    have h1 : π ∣ muR (v 0) := hall 0
    have h2 : π ∣ muR (vecGcd (fun i : Fin m => v i.succ)) :=
      ih (fun i => v i.succ) fun i => hall i.succ
    change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)))
    let g : R := gcd (v 0) (vecGcd (fun i => v i.succ))
    by_cases hg0 : g = 0
    · change π ∣ muR g; rw [hg0, map_zero]; exact dvd_zero π
    · obtain ⟨u, hu⟩ := gcd_dvd_left (v 0) (vecGcd (fun i => v i.succ))
      obtain ⟨w, hw⟩ := gcd_dvd_right (v 0) (vecGcd (fun i => v i.succ))
      have hrel_uw : IsRelPrime u w := by
        intro z hzu hzw
        have hdvd : g * z ∣ g * 1 := by
          rw [mul_one]
          refine dvd_gcd ?_ ?_
          · change g * z ∣ v 0; rw [hu]; exact mul_dvd_mul_left g hzu
          · change g * z ∣ vecGcd (fun i => v i.succ); rw [hw]; exact mul_dvd_mul_left g hzw
        exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp hdvd)
      have hrel_mu_uw : IsRelPrime (muR u) (muR w) := hrel_mu u w hrel_uw
      have h1' : π ∣ muR g * muR u := by
        rw [← map_mul]; change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)) * u); rw [← hu]; exact h1
      have h2' : π ∣ muR g * muR w := by
        rw [← map_mul]; change π ∣ muR (gcd (v 0) (vecGcd (fun i => v i.succ)) * w); rw [← hw]; exact h2
      rcases hπ.dvd_or_dvd h1' with hπg | hπu
      · exact hπg
      · rcases hπ.dvd_or_dvd h2' with hπg | hπw
        · exact hπg
        · exact absurd (hrel_mu_uw hπu hπw) hπ.not_isUnit

/-- **Dimension-free bordered minor nonvanishing** via `Matrix.det_fromBlocks_zero₂₁`:
if `rows : Fin (p - 1) → Fin (p + 1)` is injective with `a₀ ≠ a₁` outside `range rows` and
`det (Z j (rows i)) ≠ 0`, then `det [e_{a₀} | Z_0 | ... | Z_{p-2} | e_{a₁}] ≠ 0`. -/
theorem det_border_single_ne_zero {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p)
    (Z : Fin (p - 1) → Fin (p + 1) → R) (rows : Fin (p - 1) → Fin (p + 1))
    (hrows : Function.Injective rows) {a₀ a₁ : Fin (p + 1)} (ha_ne : a₀ ≠ a₁)
    (ha₀_not : ∀ i, rows i ≠ a₀) (ha₁_not : ∀ i, rows i ≠ a₁)
    (hminor : (Matrix.of fun i j => Z j (rows i)).det ≠ 0) :
    (Matrix.of fun i (j : Fin (p + 1)) =>
      if hj0 : j.val = 0 then (Pi.single a₀ (1 : R) : Fin (p + 1) → R) i
      else if hjlt : j.val < p then Z ⟨j.val - 1, by omega⟩ i
      else (Pi.single a₁ (1 : R) : Fin (p + 1) → R) i).det ≠ 0 := by
  classical
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) R := Matrix.of fun i j =>
    if hj0 : j.val = 0 then (Pi.single a₀ (1 : R) : Fin (p + 1) → R) i
    else if hjlt : j.val < p then Z ⟨j.val - 1, by omega⟩ i
    else (Pi.single a₁ (1 : R) : Fin (p + 1) → R) i
  -- Bijections `Fin 2 ⊕ Fin (p - 1) ≃ Fin (p + 1)` for rows and columns!
  let frow : Fin 2 ⊕ Fin (p - 1) → Fin (p + 1)
    | Sum.inl 0 => a₀
    | Sum.inl 1 => a₁
    | Sum.inr i => rows i
  have hfrow_inj : Function.Injective frow := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y
      · rfl
      · exact absurd h ha_ne
      · exact absurd h.symm ha_ne
      · rfl
    · fin_cases x
      · exact absurd h.symm (ha₀_not y)
      · exact absurd h.symm (ha₁_not y)
    · fin_cases y
      · exact absurd h (ha₀_not x)
      · exact absurd h (ha₁_not x)
    · exact congrArg Sum.inr (hrows h)
  have hcard_eq : Fintype.card (Fin 2 ⊕ Fin (p - 1)) = Fintype.card (Fin (p + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e_row : Fin 2 ⊕ Fin (p - 1) ≃ Fin (p + 1) :=
    Equiv.ofBijective frow ((Fintype.bijective_iff_injective_and_card frow).mpr ⟨hfrow_inj, hcard_eq⟩)
  let fcol : Fin 2 ⊕ Fin (p - 1) → Fin (p + 1)
    | Sum.inl 0 => ⟨0, by omega⟩
    | Sum.inl 1 => ⟨p, by omega⟩
    | Sum.inr j => ⟨j.val + 1, by omega⟩
  have hfcol_inj : Function.Injective fcol := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y
      · rfl
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
      · rfl
    · fin_cases x
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
    · fin_cases y
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
      · have := congrArg Fin.val h; dsimp [fcol] at this; omega
    · have := congrArg Fin.val h; dsimp [fcol] at this; exact congrArg Sum.inr (Fin.ext (by omega))
  let e_col : Fin 2 ⊕ Fin (p - 1) ≃ Fin (p + 1) :=
    Equiv.ofBijective fcol ((Fintype.bijective_iff_injective_and_card fcol).mpr ⟨hfcol_inj, hcard_eq⟩)
  -- `M.submatrix e_row e_col = fromBlocks 1 B₁₂ 0 M_rows`!
  let B₁₂ : Matrix (Fin 2) (Fin (p - 1)) R := Matrix.of fun i j => Z j (frow (Sum.inl i))
  let M_rows : Matrix (Fin (p - 1)) (Fin (p - 1)) R := Matrix.of fun i j => Z j (rows i)
  have hblock : M.submatrix e_row e_col = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) B₁₂ 0 M_rows := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [M, e_row, e_col, frow, fcol, ha_ne, ha_ne.symm, show ¬ p = 0 by omega]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, B₁₂, Matrix.of_apply,
        M, e_row, e_col, Equiv.ofBijective_apply, fcol]
      rw [dif_neg (by omega), dif_pos (by omega)]
      rfl
    · fin_cases j
      · simp [M, e_row, e_col, frow, fcol, ha₀_not i]
      · simp [M, e_row, e_col, frow, fcol, ha₁_not i, show ¬ p = 0 by omega]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, M_rows, Matrix.of_apply,
        M, e_row, e_col, Equiv.ofBijective_apply, frow, fcol]
      rw [dif_neg (by omega), dif_pos (by omega)]
      rfl
  have hdet_block : (M.submatrix e_row e_col).det = M_rows.det := by
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let σ : Equiv.Perm (Fin (p + 1)) := e_col.symm.trans e_row
  have hsub_eq : M.submatrix e_row e_col = (M.submatrix σ id).submatrix e_col e_col := by
    ext x y; simp [σ]
  rw [hsub_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute] at hdet_block
  intro h0
  rw [h0, mul_zero] at hdet_block
  exact hminor hdet_block.symm

/-- **Dimension-free UFD primitive skew-form extraction** (ALL `n`, ALL `k`, ALL `q(0) ≠ 0`,
zero unit or single-prime assumptions): given a `P`-fixed skew-symmetric matrix `Φ` with `Φ a₀ a₁ ≠ 0`
satisfying `d₀ • (Aᵀ * Φ * A) = s₀ • Φ.map (mu 1)` where `A.det ≠ 0`, clears content over the UFD
`R = Dsp.projLau.range` to produce primitive `Φhat` and exact `s ≠ 0` with `Aᵀ * Φhat * A = s • Φhat.map (mu 1)`,
`s ∣ A.det ^ 2`, and `Φ = g • Φhat`. -/
theorem primitive_skew_congruence_of_proj {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0)
    (A Φ : Matrix (Fin n) (Fin n) (Lau n))
    (fA : ∀ i j, Dsp.projLau (A i j) = A i j)
    (fΦ : ∀ i j, Dsp.projLau (Φ i j) = Φ i j)
    (hdetA : A.det ≠ 0) (hskew : Φᵀ = -Φ)
    {a₀ a₁ : Fin n} (hΦ_ne : Φ a₀ a₁ ≠ 0)
    {d₀ s₀ : Lau n} (fd₀ : Dsp.projLau d₀ = d₀) (fs₀ : Dsp.projLau s₀ = s₀) (hd₀ : d₀ ≠ 0)
    (hcong : d₀ • (Aᵀ * Φ * A) = s₀ • (Φ.map (mu sigma 1))) :
    ∃ (g s : Lau n) (Φhat : Matrix (Fin n) (Fin n) (Lau n)),
      Dsp.projLau g = g ∧ g ≠ 0 ∧ Dsp.projLau s = s ∧ s ≠ 0 ∧
      (∀ i j, Dsp.projLau (Φhat i j) = Φhat i j) ∧
      (∀ i j, Φ i j = g * Φhat i j) ∧
      Φhatᵀ = -Φhat ∧ Φhat a₀ a₁ ≠ 0 ∧
      (∀ z : Lau n, Dsp.projLau z = z →
        (∀ i j, ∃ q, Dsp.projLau q = q ∧ Φhat i j = z * q) →
        ∃ u, Dsp.projLau u = u ∧ z * u = 1) ∧
      Aᵀ * Φhat * A = s • (Φhat.map (mu sigma 1)) ∧
      (∃ t : Lau n, Dsp.projLau t = t ∧ A.det ^ 2 = s * t) := by
  classical
  let R := Dsp.projLau.range
  let _ : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let toR : (x : Lau n) → Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
  have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
    obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
  let muR : R →+* R := (mu sigma 1).restrict R R fun x hx => by
    obtain ⟨y, hy⟩ := hx; exact ⟨mu sigma 1 y, by rw [← hy, projLau_mu_one_comm Dsp y]⟩
  have hrel_mu : ∀ g h : R, IsRelPrime g h → IsRelPrime (muR g) (muR h) :=
    mu_isRelPrime_of_proj hb nil lengths Dsp hpq hq0
  let ΦR : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => toR (Φ i j) (fΦ i j)
  let flat : Fin (n * n) → R := fun k => ΦR (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let gR : R := vecGcd flat
  have hgR_ne : gR ≠ 0 := by
    intro h0
    have hdvd := vecGcd_dvd flat (finProdFinEquiv (a₀, a₁))
    rw [show vecGcd flat = gR from rfl, h0, zero_dvd_iff] at hdvd
    have hval := congrArg Subtype.val hdvd
    simp only [flat, Equiv.symm_apply_apply, ΦR, Matrix.of_apply, toR, ZeroMemClass.coe_zero] at hval
    exact hΦ_ne hval
  have hdiv_all : ∀ i j, gR ∣ ΦR i j := fun i j => by
    have h := vecGcd_dvd flat (finProdFinEquiv (i, j))
    have hfl : flat (finProdFinEquiv (i, j)) = ΦR i j := by
      dsimp only [flat]; rw [Equiv.symm_apply_apply]
    rwa [hfl] at h
  choose ΦhatR hΦhatR using hdiv_all
  have hΦhatR_prim : ∀ z : R, (∀ i j, z ∣ ΦhatR i j) → IsUnit z := by
    intro z hz
    have hgz : gR * z ∣ gR * 1 := by
      rw [mul_one]
      refine dvd_vecGcd flat fun k => ?_
      dsimp only [flat]
      rw [hΦhatR]
      exact mul_dvd_mul_left gR (hz _ _)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hgR_ne).mp hgz)
  let AR : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => toR (A i j) (fA i j)
  let d₀R : R := toR d₀ fd₀
  let s₀R : R := toR s₀ fs₀
  have hcongR : ∀ i j, (d₀R * gR) * (ARᵀ * Matrix.of ΦhatR * AR) i j =
      (s₀R * muR gR) * muR (ΦhatR i j) := by
    intro i j
    apply Subtype.ext
    have h1 := congrFun (congrFun hcong i) j
    have hLHS : ((d₀R * gR) * (ARᵀ * Matrix.of ΦhatR * AR) i j).val = d₀ * (Aᵀ * Φ * A) i j := by
      simp only [Subring.coe_mul, d₀R, toR, Matrix.mul_apply, Matrix.transpose_apply, AR,
        Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hkl := congrArg Subtype.val (hΦhatR l k)
      simp only [ΦR, Matrix.of_apply, toR, Subring.coe_mul] at hkl
      rw [hkl]; ring
    have hRHS : ((s₀R * muR gR) * muR (ΦhatR i j)).val = s₀ * mu sigma 1 (Φ i j) := by
      have hij := congrArg Subtype.val (hΦhatR i j)
      simp only [ΦR, Matrix.of_apply, toR, Subring.coe_mul] at hij
      have hmu := congrArg (mu sigma 1) hij
      rw [map_mul] at hmu
      change (s₀ * mu sigma 1 gR.val) * mu sigma 1 (ΦhatR i j).val = _
      rw [mul_assoc, ← hmu]
    rw [hLHS, hRHS]
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using h1
  let Lcoef : R := d₀R * gR
  let Rcoef : R := s₀R * muR gR
  have hL_ne : Lcoef ≠ 0 := mul_ne_zero (fun h => hd₀ (congrArg Subtype.val h)) hgR_ne
  let hgcd : R := gcd Lcoef Rcoef
  have hgcd_ne : hgcd ≠ 0 := by
    intro h0
    have := gcd_dvd_left Lcoef Rcoef
    rw [show gcd Lcoef Rcoef = hgcd from rfl, h0, zero_dvd_iff] at this
    exact hL_ne this
  obtain ⟨aR, haR⟩ := gcd_dvd_left Lcoef Rcoef
  obtain ⟨bR, hbR⟩ := gcd_dvd_right Lcoef Rcoef
  have haR_ne : aR ≠ 0 := fun h => hL_ne (by rw [haR, h, mul_zero])
  have hrel_ab : IsRelPrime aR bR := by
    intro z hza hzb
    have hdvd : hgcd * z ∣ hgcd * 1 := by
      rw [mul_one]
      refine dvd_gcd ?_ ?_
      · rw [haR]; exact mul_dvd_mul_left hgcd hza
      · rw [hbR]; exact mul_dvd_mul_left hgcd hzb
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hgcd_ne).mp hdvd)
  have haR_cancel : ∀ i j, aR * (ARᵀ * Matrix.of ΦhatR * AR) i j = bR * muR (ΦhatR i j) := by
    intro i j
    have hij := hcongR i j
    have hmul : hgcd * (aR * (ARᵀ * Matrix.of ΦhatR * AR) i j) = hgcd * (bR * muR (ΦhatR i j)) := by
      calc hgcd * (aR * (ARᵀ * Matrix.of ΦhatR * AR) i j)
          = Lcoef * (ARᵀ * Matrix.of ΦhatR * AR) i j := by rw [← mul_assoc, ← haR]
        _ = Rcoef * muR (ΦhatR i j) := hij
        _ = hgcd * (bR * muR (ΦhatR i j)) := by rw [← mul_assoc, ← hbR]
    exact Subtype.ext <| mul_left_cancel₀ (show hgcd.val ≠ 0 from fun h => hgcd_ne (Subtype.ext h))
      (congrArg Subtype.val hmul)
  have haR_unit : IsUnit aR := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu haR_ne
    have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    let flatHat : Fin (n * n) → R :=
      fun k => ΦhatR (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hπ_gcd : π ∣ muR (vecGcd flatHat) :=
      prime_dvd_hom_vecGcd muR hrel_mu flatHat π hπ fun k =>
        hπ_dvd.trans (hrel_ab.dvd_of_dvd_mul_left ⟨_, (haR_cancel _ _).symm⟩)
    have hunit_gcd : IsUnit (vecGcd flatHat) := hΦhatR_prim _ fun i j => by
      have h := vecGcd_dvd flatHat (finProdFinEquiv (i, j))
      have hfl : flatHat (finProdFinEquiv (i, j)) = ΦhatR i j := by
        dsimp only [flatHat]; rw [Equiv.symm_apply_apply]
      rwa [hfl] at h
    exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_gcd (hunit_gcd.map muR))
  obtain ⟨u, hu⟩ := haR_unit
  let sR : R := (u⁻¹ : Rˣ).val * bR
  have hcong_exactR : ARᵀ * Matrix.of ΦhatR * AR = sR • ((Matrix.of ΦhatR).map muR) := by
    refine Matrix.ext fun i j => ?_
    have hmul_u := congrArg ((u⁻¹ : Rˣ).val * ·) (haR_cancel i j)
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, ← mul_assoc] at hmul_u
    simpa [sR, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using hmul_u
  let Φhat : Matrix (Fin n) (Fin n) (Lau n) := Matrix.of fun i j => (ΦhatR i j).val
  have hΦ_eq_g : ∀ i j, Φ i j = gR.val * Φhat i j := fun i j => by
    have h := congrArg Subtype.val (hΦhatR i j)
    simpa [ΦR, Φhat, toR] using h
  have hg_val_ne : gR.val ≠ 0 := fun h => hgR_ne (Subtype.ext h)
  have hΦhat_ne : Φhat a₀ a₁ ≠ 0 := fun h => hΦ_ne (by rw [hΦ_eq_g, h, mul_zero])
  have hΦhat_skew : Φhatᵀ = -Φhat := by
    refine Matrix.ext fun i j => ?_
    have h1 : gR.val * (Φhat j i + Φhat i j) = 0 := by
      have hsk := congrFun (congrFun hskew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
      have : Φ j i + Φ i j = 0 := by rw [hsk]; ring
      rw [← this, hΦ_eq_g j i, hΦ_eq_g i j]; ring
    have h2 : Φhat j i + Φhat i j = 0 := (mul_eq_zero.mp h1).resolve_left hg_val_ne
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using eq_neg_of_add_eq_zero_left h2
  have hcong_exact : Aᵀ * Φhat * A = sR.val • (Φhat.map (mu sigma 1)) := by
    refine Matrix.ext fun i j => ?_
    have h := congrArg Subtype.val (congrFun (congrFun hcong_exactR i) j)
    have hmuR_val : ∀ x : R, (muR x).val = mu sigma 1 x.val := fun _ => rfl
    simpa [AR, Φhat, toR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, AddSubmonoidClass.coe_finsetSum, hmuR_val] using h
  have hadj_sqR : (AR.det ^ 2) • Matrix.of ΦhatR =
      sR • (ARᵀ.adjugate * ((Matrix.of ΦhatR).map muR) * AR.adjugate) := by
    have h1 := congrArg (fun M => ARᵀ.adjugate * M * AR.adjugate) hcong_exactR
    have hL : ARᵀ.adjugate * (ARᵀ * Matrix.of ΦhatR * AR) * AR.adjugate =
        (AR.det ^ 2) • Matrix.of ΦhatR := by
      calc ARᵀ.adjugate * (ARᵀ * Matrix.of ΦhatR * AR) * AR.adjugate
          = (ARᵀ.adjugate * ARᵀ) * Matrix.of ΦhatR * (AR * AR.adjugate) := by
            simp only [Matrix.mul_assoc]
        _ = (ARᵀ.det • (1 : Matrix (Fin n) (Fin n) R)) * Matrix.of ΦhatR *
            (AR.det • 1) := by rw [Matrix.adjugate_mul, Matrix.mul_adjugate]
        _ = (AR.det ^ 2) • Matrix.of ΦhatR := by
            rw [Matrix.det_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
              Matrix.mul_one, smul_smul, pow_two]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
    exact h1
  have hdetAR : AR.det.val = A.det := by
    have h := (RingHom.map_det R.subtype AR).symm
    have hsub : R.subtype.mapMatrix AR = A := by ext i j; rfl
    rw [hsub] at h; exact h.symm
  have hs_ne : sR.val ≠ 0 := by
    intro hs0
    have hsR0 : sR = 0 := Subtype.ext hs0
    rw [hsR0, zero_smul] at hadj_sqR
    have h1 := congrArg Subtype.val (congrFun (congrFun hadj_sqR a₀) a₁)
    simp only [Matrix.smul_apply, smul_eq_mul, Subring.coe_mul, Subring.coe_pow, hdetAR,
      Matrix.zero_apply, ZeroMemClass.coe_zero] at h1
    exact mul_ne_zero (pow_ne_zero 2 hdetA) hΦhat_ne h1
  have hs_dvd_det_sq : ∃ t : Lau n, Dsp.projLau t = t ∧ A.det ^ 2 = sR.val * t := by
    let d : R := gcd sR (AR.det ^ 2)
    have hd_ne : d ≠ 0 := by
      intro h0
      have := gcd_dvd_left sR (AR.det ^ 2)
      rw [show gcd sR (AR.det ^ 2) = d from rfl, h0, zero_dvd_iff] at this
      exact hs_ne (congrArg Subtype.val this)
    obtain ⟨s', hs'⟩ := gcd_dvd_left sR (AR.det ^ 2)
    obtain ⟨t', ht'⟩ := gcd_dvd_right sR (AR.det ^ 2)
    have hrel_st : IsRelPrime s' t' := by
      intro z hzs hzt
      have hdvd : d * z ∣ d * 1 := by
        rw [mul_one]
        refine dvd_gcd ?_ ?_
        · rw [hs']; exact mul_dvd_mul_left d hzs
        · rw [ht']; exact mul_dvd_mul_left d hzt
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd_ne).mp hdvd)
    have hs'_dvd_Φ : ∀ i j, s' ∣ ΦhatR i j := by
      intro i j
      have hij := congrFun (congrFun hadj_sqR i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hij
      have hmul : d * (t' * ΦhatR i j) =
          d * (s' * (ARᵀ.adjugate * ((Matrix.of ΦhatR).map muR) * AR.adjugate) i j) := by
        calc d * (t' * ΦhatR i j) = (AR.det ^ 2) * ΦhatR i j := by rw [← mul_assoc, ← ht']
          _ = sR * (ARᵀ.adjugate * ((Matrix.of ΦhatR).map muR) * AR.adjugate) i j := hij
          _ = d * (s' * (ARᵀ.adjugate * ((Matrix.of ΦhatR).map muR) * AR.adjugate) i j) := by
            rw [← mul_assoc, ← hs']
      have hcancel : t' * ΦhatR i j =
          s' * (ARᵀ.adjugate * ((Matrix.of ΦhatR).map muR) * AR.adjugate) i j :=
        Subtype.ext <| mul_left_cancel₀ (show d.val ≠ 0 from fun h => hd_ne (Subtype.ext h))
          (congrArg Subtype.val hmul)
      exact hrel_st.dvd_of_dvd_mul_left ⟨_, hcancel⟩
    obtain ⟨u', hu'⟩ := hΦhatR_prim s' hs'_dvd_Φ
    let tR : R := (u'⁻¹ : Rˣ).val * t'
    have hfac : AR.det ^ 2 = sR * tR := by
      calc AR.det ^ 2 = d * t' := ht'
        _ = d * ((u' : R) * (u'⁻¹ : Rˣ).val * t') := by simp
        _ = d * s' * tR := by rw [hu']; dsimp only [tR]; ring
        _ = sR * tR := by rw [← hs']
    refine ⟨tR.val, hfixR tR, ?_⟩
    have h := congrArg Subtype.val hfac
    simpa [hdetAR] using h
  refine ⟨gR.val, sR.val, Φhat, hfixR gR, hg_val_ne, hfixR sR, hs_ne,
    fun i j => hfixR (ΦhatR i j), hΦ_eq_g, hΦhat_skew, hΦhat_ne, ?_, hcong_exact, hs_dvd_det_sq⟩
  intro z fz hdvd
  have hunit : IsUnit (toR z fz) := hΦhatR_prim (toR z fz) fun i j => by
    obtain ⟨q, fq, hq⟩ := hdvd i j
    exact ⟨toR q fq, Subtype.ext hq⟩
  obtain ⟨u', hu'⟩ := hunit
  exact ⟨(u'⁻¹ : Rˣ).val.val, hfixR _, by
    have hmul : (u' : R) * (u'⁻¹ : Rˣ).val = 1 := Units.mul_inv u'
    rw [hu'] at hmul
    exact congrArg Subtype.val hmul⟩

/-- **Dimension-free `m`-step `s`-quotient recurrence** (ALL `n`, ALL `k`, ALL `q(0) ≠ 0`):
from `(projSubLau Dsp)ᵀ * Φhat * (projSubLau Dsp) = s • μ₁(Φhat)` and proportionality
`wt a₀ • (Φhat *ᵥ U) = ((Φhat *ᵥ U) a₀) • wt` on `bd_P`-closed vectors, derives the exact
denominator-free `m`-step recurrence for every closed chain `Z`. -/
theorem all_p_quot_pow_of_skew_congruence {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) (a₀ : Fin n)
    (Φhat : Matrix (Fin n) (Fin n) (Lau n)) (s : Lau n)
    (hcong : (projSubLau Dsp)ᵀ * Φhat * (projSubLau Dsp) = s • (Φhat.map (mu sigma 1)))
    (hΦhat_prop : ∀ U : Fin n → Lau n,
      (fun a => Dsp.projLau (mon (Pi.single a 1) - 1)) ⬝ᵥ U = 0 →
      Dsp.projLau (mon (Pi.single a₀ 1) - 1) • (Φhat *ᵥ U) =
        ((Φhat *ᵥ U) a₀) • (fun a => Dsp.projLau (mon (Pi.single a 1) - 1)))
    (Z : Fin n → Lau n) (hZ : bd Z = 0) (m : ℕ) :
    mu sigma m (Dsp.projLau (mon (Pi.single a₀ 1) - 1)) * (Φhat *ᵥ Dsp.projChain (infl sigma m Z)) a₀ =
      Dsp.projLau (mon (Pi.single a₀ 1) - 1) * muProd sigma s m *
        mu sigma m ((Φhat *ᵥ Dsp.projChain Z) a₀) := by
  let wt : Fin n → Lau n := fun a => Dsp.projLau (mon (Pi.single a 1) - 1)
  have fwt : ∀ a, Dsp.projLau (wt a) = wt a := fun a => projLau_idem Dsp _
  have hwt_a0_ne : wt a₀ ≠ 0 := by
    intro h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
      ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
    exact (lengths.1 a₀).ne' hev
  have hmu1_wt_ne : mu sigma 1 (wt a₀) ≠ 0 := Dsp.mu_one_ne_zero hb nil lengths (fwt a₀) hwt_a0_ne
  have hwt_orth : ∀ Y : Fin n → Lau n, bd Y = 0 → wt ⬝ᵥ Dsp.projChain Y = 0 := by
    intro Y hY
    have h := congrArg Dsp.projLau hY
    rw [map_zero] at h; unfold bd at h; rw [map_sum] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun a _ => by rw [Dsp.projLau_mul]; rfl
  have hwt_A : (projSubLau Dsp)ᵀ *ᵥ wt = fun a => mu sigma 1 (wt a) := by
    funext j
    have hab1 : ab (sigma.iter 1 j) = (sigma.mat ^ 1) *ᵥ Pi.single j 1 := by
      have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [j]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] using h
    have hbd1 : Dsp.projLau (bd (chain (sigma.iter 1 j) 0)) = mu sigma 1 (wt j) := by
      rw [bd_chain, zero_add, hab1, map_sub, Dsp.projLau_mon, mon_zero, map_one]
      change mon (Dsp.P *ᵥ sigma.mat ^ 1 *ᵥ Pi.single j 1) - 1 =
        mu sigma 1 (Dsp.projLau (mon (Pi.single j 1) - 1))
      rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon,
        pow_one, Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]
    rw [← hbd1]; unfold bd; rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, projSubLau, wt]
    refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, mul_comm]; rfl
  have hstep : ∀ U : Fin n → Lau n, bd U = 0 →
      mu sigma 1 (wt a₀) * (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) a₀ =
        s * wt a₀ * mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀) := by
    intro U hU
    have hbd1 : bd (infl sigma 1 U) = 0 := by rw [bd_infl (sigma := sigma) (k := 1), hU, map_zero]
    have h1 : (projSubLau Dsp)ᵀ *ᵥ (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) =
        s • (fun i => mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) i)) := by
      rw [projChain_infl_one_eq_mulVec_general Dsp U, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hcong, Matrix.smul_mulVec]
      refine congrArg (s • ·) (funext fun i => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    have hLHS : wt a₀ • ((projSubLau Dsp)ᵀ *ᵥ (Φhat *ᵥ Dsp.projChain (infl sigma 1 U))) =
        (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) a₀ • (fun i => mu sigma 1 (wt i)) := by
      rw [← Matrix.mulVec_smul, hΦhat_prop _ (hwt_orth _ hbd1), Matrix.mulVec_smul, hwt_A]
    have hRHS : mu sigma 1 (wt a₀) • (fun i => mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) i)) =
        mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀) • (fun i => mu sigma 1 (wt i)) := by
      funext i
      have hi := congrArg (mu sigma 1) (congrFun (hΦhat_prop _ (hwt_orth _ hU)) i)
      change mu sigma 1 (wt a₀ * (Φhat *ᵥ Dsp.projChain U) i) =
        mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀ * wt i) at hi
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using hi
    have hcomb := congrFun (show (mu sigma 1 (wt a₀) * (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) a₀) •
        (fun i => mu sigma 1 (wt i)) =
        (s * wt a₀ * mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀)) • (fun i => mu sigma 1 (wt i)) by
      calc (mu sigma 1 (wt a₀) * (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) a₀) • (fun i => mu sigma 1 (wt i))
          = mu sigma 1 (wt a₀) • ((Φhat *ᵥ Dsp.projChain (infl sigma 1 U)) a₀ • (fun i => mu sigma 1 (wt i))) :=
            mul_smul _ _ _
        _ = mu sigma 1 (wt a₀) • (wt a₀ • ((projSubLau Dsp)ᵀ *ᵥ (Φhat *ᵥ Dsp.projChain (infl sigma 1 U)))) := by
            rw [hLHS]
        _ = mu sigma 1 (wt a₀) • (wt a₀ • (s • (fun i => mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) i)))) := by
            rw [h1]
        _ = (s * wt a₀) • (mu sigma 1 (wt a₀) • (fun i => mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) i))) := by
            rw [smul_smul, smul_smul, smul_smul]; exact congrArg (· • _) (by ring)
        _ = (s * wt a₀) • (mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀) • (fun i => mu sigma 1 (wt i))) := by
            rw [hRHS]
        _ = (s * wt a₀ * mu sigma 1 ((Φhat *ᵥ Dsp.projChain U) a₀)) • (fun i => mu sigma 1 (wt i)) := by
            rw [smul_smul]) a₀
    simp only [Pi.smul_apply, smul_eq_mul] at hcomb
    exact mul_right_cancel₀ hmu1_wt_ne hcomb
  induction m with
  | zero =>
    rw [infl_zero_level, mu_zero_level, mu_zero_level, muProd, Finset.range_zero,
      Finset.prod_empty, mul_one]
  | succ m ih =>
    have hinfl_eq : infl sigma (m + 1) Z = infl sigma 1 (infl sigma m Z) := by
      rw [infl_comp, Nat.add_comm]
    have hbd_m : bd (infl sigma m Z) = 0 := by rw [bd_infl, hZ, map_zero]
    have h1 := hstep (infl sigma m Z) hbd_m
    rw [← hinfl_eq] at h1
    have hih1 := congrArg (mu sigma 1) ih
    simp only [map_mul] at hih1
    have hmu_comp : ∀ f : Lau n, mu sigma 1 (mu sigma m f) = mu sigma (m + 1) f := fun f => by
      rw [mu_comp, Nat.add_comm]
    rw [hmu_comp (wt a₀), hmu_comp ((Φhat *ᵥ Dsp.projChain Z) a₀)] at hih1
    have hprod_succ : s * mu sigma 1 (muProd sigma s m) = muProd sigma s (m + 1) := by
      calc s * mu sigma 1 (muProd sigma s m)
          = mu sigma 0 s * ∏ j ∈ Finset.range m, mu sigma 1 (mu sigma j s) := by
            rw [mu_zero_level, muProd, map_prod]
        _ = mu sigma 0 s * ∏ j ∈ Finset.range m, mu sigma (j + 1) s :=
            congrArg (mu sigma 0 s * ·) (Finset.prod_congr rfl fun j _ => by rw [mu_comp, Nat.add_comm])
        _ = (∏ j ∈ Finset.range m, mu sigma (j + 1) s) * mu sigma 0 s := mul_comm _ _
        _ = muProd sigma s (m + 1) := (Finset.prod_range_succ' (fun j => mu sigma j s) m).symm
    have hcomb : mu sigma 1 (wt a₀) *
        (mu sigma (m + 1) (wt a₀) * (Φhat *ᵥ Dsp.projChain (infl sigma (m + 1) Z)) a₀ -
          wt a₀ * muProd sigma s (m + 1) * mu sigma (m + 1) ((Φhat *ᵥ Dsp.projChain Z) a₀)) = 0 := by
      linear_combination mu sigma (m + 1) (wt a₀) * h1 + s * wt a₀ * hih1 +
        (mu sigma 1 (wt a₀) * wt a₀ * mu sigma (m + 1) ((Φhat *ᵥ Dsp.projChain Z) a₀)) * hprod_succ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hmu1_wt_ne)

/-- **Dimension-free codimension-1 trap data (`AllPTrapData`)** for EVERY `p ≥ 1` (`n = p + 1`),
`k = 1`, EVERY `q(0) ≠ 0`, with ZERO fixed `n`, ZERO unit assumption, ZERO irreducibility
assumption, and ZERO single-prime restriction! -/
structure AllPTrapData {p : ℕ} (sigma : Subst (p + 1)) (beta : ℝ) (ell : Fin (p + 1) → ℝ)
    (Dsp : SplitData sigma) (q : ℤ[X]) where
  det_projSubLau_ne : (projSubLau Dsp).det ≠ 0
  a₀ : Fin (p + 1)
  a₁ : Fin (p + 1)
  ha_ne : a₀ ≠ a₁
  Φhat : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1))
  s : Lau (p + 1)
  fΦ : ∀ i j, Dsp.projLau (Φhat i j) = Φhat i j
  fs : Dsp.projLau s = s
  hs : s ≠ 0
  skew : Φhatᵀ = -Φhat
  Φ_a0a1_ne : Φhat a₀ a₁ ≠ 0
  Φ_prim : ∀ z : Lau (p + 1), Dsp.projLau z = z →
    (∀ i j, ∃ q, Dsp.projLau q = q ∧ Φhat i j = z * q) →
    ∃ u, Dsp.projLau u = u ∧ z * u = 1
  congruence : (projSubLau Dsp)ᵀ * Φhat * (projSubLau Dsp) = s • (Φhat.map (mu sigma 1))
  s_dvd_det_sq : ∃ t : Lau (p + 1), Dsp.projLau t = t ∧ (projSubLau Dsp).det ^ 2 = s * t
  kills_slow : ∀ Y : Fin (p + 1) → Lau (p + 1),
    bd Y = 0 → Slow sigma ell Y → Φhat *ᵥ Dsp.projChain Y = 0
  Z_trap : Fin (p + 1) → Lau (p + 1)
  Z_trap_bd : bd Z_trap = 0
  Z_trap_notSlow : ¬ Slow sigma ell Z_trap
  detects_trap : (Φhat *ᵥ Dsp.projChain Z_trap) a₀ ≠ 0
  quot_pow : ∀ (Z : Fin (p + 1) → Lau (p + 1)), bd Z = 0 → ∀ m : ℕ,
    mu sigma m (Dsp.projLau (mon (Pi.single a₀ 1) - 1)) * (Φhat *ᵥ Dsp.projChain (infl sigma m Z)) a₀ =
      Dsp.projLau (mon (Pi.single a₀ 1) - 1) * muProd sigma s m *
        mu sigma m ((Φhat *ᵥ Dsp.projChain Z) a₀)

/-- **Dimension-free codimension-1 dual-quotient theorem** (ALL `p ≥ 1`, `k = 1`, ALL `q(0) ≠ 0`,
ZERO fixed `n`, ZERO unit assumption, ZERO irreducibility assumption, ZERO single-prime assumption):
every real trap of a `(p + 1)`-letter `SplitData` Pisot substitution with `charpoly M = X * q`
(`q(0) ≠ 0`) produces a complete `AllPTrapData sigma beta ell Dsp q`! -/
theorem exists_all_p_trap_data {p : ℕ} (hp : 1 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {T : Finset (Overlap (p + 1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p + 1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    Nonempty (AllPTrapData sigma beta ell Dsp q) := by
  classical
  have expands := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil : GhostsDie sigma ell := ghosts_die pisot lengths
  have hdetA_ne : (projSubLau Dsp).det ≠ 0 := by
    intro h0
    exact no_real_trap_of_projSubLau_det_eq_zero hp pisot lengths Dsp hpq hq0 h0 T trap o ho real
  obtain ⟨dZ, rootZ, yZ, DZ, hZ_bd, hZ_ns⟩ := trap_chain lengths expands trap o ho real
  set Z_trap := chain (sigma.iter dZ rootZ ++ yZ) DZ - chain (yZ ++ sigma.iter dZ rootZ) DZ with hZ_trap
  obtain ⟨X_all, hX_bd, hX_sl, rows_all, hrows_inj, hminor_ne⟩ :=
    exists_slow_infl_minor pisot lengths Dsp
  have hrank : p ≤ ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank :=
    rank_mat_pow_ge_of_charpoly_X_mul_q sigma.mat hpq hq0 (by omega)
  have hdetM : sigma.mat.det = 0 := by
    have h0 : sigma.mat.charpoly.eval 0 = 0 := by rw [hpq]; simp
    have hev : sigma.mat.charpoly.eval 0 = (-sigma.mat).det := by
      have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) (Matrix.charmatrix sigma.mat)
      change sigma.mat.charpoly.eval 0 = ((Matrix.charmatrix sigma.mat).map (Polynomial.eval 0)).det at h
      rw [h]; refine congrArg Matrix.det ?_; ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [hev, Matrix.det_neg, Fintype.card_fin] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
  have hrank_le : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank ≤ p := by
    by_contra hgt
    have hfull : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank = p + 1 := by
      have hle := Matrix.rank_le_width ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ))
      omega
    have hdet_pow : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).det = 0 := by
      have h1 := (RingHom.map_det (Int.castRingHom ℝ) (sigma.mat ^ (p + 1 + 1))).symm
      change ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).det =
        ((sigma.mat ^ (p + 1 + 1)).det : ℝ) at h1
      rw [h1, Matrix.det_pow, hdetM, zero_pow (by omega), Int.cast_zero]
    have hker0 : LinearMap.ker ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hr : Module.finrank ℝ (LinearMap.range
          ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin) = p + 1 := hfull
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v0, hv0_ne, hv0_mul⟩ :=
      exists_mulVec_eq_zero_of_det_eq_zero ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)) hdet_pow
    have hv0_mem : v0 ∈ LinearMap.ker ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin :=
      hv0_mul
    rw [hker0, Submodule.mem_bot] at hv0_mem
    exact hv0_ne hv0_mem
  have hrank_eq : ((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1 = p - 1 := by omega
  let e_idx : Fin (p - 1) ≃ Fin (((sigma.mat ^ (p + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1) :=
    finCongr hrank_eq.symm
  let X : Fin (p - 1) → Fin (p + 1) → Lau (p + 1) := fun j => X_all (e_idx j)
  let rows : Fin (p - 1) → Fin (p + 1) := fun i => rows_all (e_idx i)
  have hrows : Function.Injective rows := hrows_inj.comp e_idx.injective
  let Z : Fin (p - 1) → Fin (p + 1) → Lau (p + 1) := fun j => Dsp.projChain (infl sigma 1 (X j))
  have hZ_fix : ∀ j a, Dsp.projLau (Z j a) = Z j a := fun j a => projLau_idem Dsp _
  have hminor : (Matrix.of fun i j => Z j (rows i)).det ≠ 0 := by
    have hreidx : (Matrix.of fun i j => Z j (rows i)) =
        Matrix.reindex e_idx.symm e_idx.symm
          (Matrix.of fun i j => Dsp.projChain (infl sigma 1 (X_all j)) (rows_all i)) := by
      ext i j; simp [Z, X, rows]
    rw [hreidx, Matrix.det_reindex_self]; exact hminor_ne
  let rem : Finset (Fin (p + 1)) := Finset.univ \ (Finset.univ.image rows)
  have hrem_card : rem.card = 2 := by
    have himg : (Finset.univ.image rows).card = p - 1 := by
      rw [Finset.card_image_of_injective _ hrows, Finset.card_fin]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, himg]; omega
  obtain ⟨a₀, a₁, ha_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have ha₀_not : ∀ i, rows i ≠ a₀ := fun i h => by
    have hmem : a₀ ∈ rem := by rw [hrem_eq]; simp
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  have ha₁_not : ∀ i, rows i ≠ a₁ := fun i h => by
    have hmem : a₁ ∈ rem := by rw [hrem_eq]; simp
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  let wt : Fin (p + 1) → Lau (p + 1) := fun a => Dsp.projLau (mon (Pi.single a 1) - 1)
  have fwt : ∀ a, Dsp.projLau (wt a) = wt a := fun a => projLau_idem Dsp _
  have hwt_ne_all : ∀ a : Fin (p + 1), wt a ≠ 0 := by
    intro a h0
    have hev := congrArg (ev (observedLength ell)) h0
    rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
      ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
    exact (lengths.1 a).ne' hev
  have hwt_ne : wt ≠ 0 := fun h => hwt_ne_all 0 (congrFun h 0)
  have hwt_orth : ∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 → wt ⬝ᵥ Dsp.projChain Y = 0 := by
    intro Y hY
    have h := congrArg Dsp.projLau hY
    rw [map_zero] at h; unfold bd at h; rw [map_sum] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun a _ => by rw [Dsp.projLau_mul]; rfl
  have hwt_Z : ∀ j, wt ⬝ᵥ Z j = 0 := fun j =>
    hwt_orth (infl sigma 1 (X j)) (by rw [bd_infl (sigma := sigma) (k := 1), hX_bd _, map_zero])
  have hwt_A : (projSubLau Dsp)ᵀ *ᵥ wt = fun a => mu sigma 1 (wt a) := by
    funext j
    have hab1 : ab (sigma.iter 1 j) = (sigma.mat ^ 1) *ᵥ Pi.single j 1 := by
      have h := OrderedResidueSupport.ab_flatMap_iter sigma 1 [j]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] using h
    have hbd1 : Dsp.projLau (bd (chain (sigma.iter 1 j) 0)) = mu sigma 1 (wt j) := by
      rw [bd_chain, zero_add, hab1, map_sub, Dsp.projLau_mon, mon_zero, map_one]
      change mon (Dsp.P *ᵥ sigma.mat ^ 1 *ᵥ Pi.single j 1) - 1 =
        mu sigma 1 (Dsp.projLau (mon (Pi.single j 1) - 1))
      rw [map_sub, map_one, Dsp.projLau_mon, map_sub, map_one, mu_mon,
        pow_one, Matrix.mulVec_mulVec, Dsp.comm, ← Matrix.mulVec_mulVec]
    rw [← hbd1]; unfold bd; rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, projSubLau, wt]
    refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, mul_comm]; rfl
  let matU : (Fin (p + 1) → Lau (p + 1)) → Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)) :=
    fun U => Matrix.of fun i j =>
      if hj0 : j.val = 0 then (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i
      else if hjlt : j.val < p then Z ⟨j.val - 1, by omega⟩ i
      else U i
  let ξ : Fin (p + 1) → Lau (p + 1) := fun a => (matU (Pi.single a 1)).det
  have hξ_dot : ∀ U : Fin (p + 1) → Lau (p + 1), ξ ⬝ᵥ U = (matU U).det := by
    intro U
    let k_last : Fin (p + 1) := ⟨p, by omega⟩
    have hupd : ∀ V : Fin (p + 1) → Lau (p + 1), matU V = (matU 0).updateCol k_last V := by
      intro V; ext i j
      simp only [matU, Matrix.of_apply, Matrix.updateCol_apply]
      by_cases hjk : j = k_last
      · subst hjk
        have h1 : ¬ (k_last.val = 0) := by dsimp [k_last]; omega
        have h2 : ¬ (k_last.val < p) := by dsimp [k_last]; omega
        simp [h1, h2]
      · have hne : j.val ≠ p := fun h => hjk (Fin.ext h)
        by_cases hj0 : j.val = 0
        · simp [hjk, hj0]
        · have hjlt : j.val < p := by omega
          simp [hjk, hj0, hjlt]
    have hsumU : U = ∑ a : Fin (p + 1), U a • Pi.single a (1 : Lau (p + 1)) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hdet_sum : ∀ (S : Finset (Fin (p + 1))) (F : Fin (p + 1) → Fin (p + 1) → Lau (p + 1)),
        ((matU 0).updateCol k_last (∑ a ∈ S, F a)).det =
          ∑ a ∈ S, ((matU 0).updateCol k_last (F a)).det := by
      intro S F
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact Matrix.det_eq_zero_of_column_eq_zero k_last fun i => by simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateCol_add, ih]
    conv_rhs => rw [hupd U, hsumU, hdet_sum]
    simp only [dotProduct, ξ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.det_updateCol_smul, ← hupd (Pi.single a 1), mul_comm]
  have fξ : ∀ a, Dsp.projLau (ξ a) = ξ a := by
    intro a; dsimp only [ξ]
    have h := (RingHom.map_det Dsp.projLau (matU (Pi.single a 1))).symm
    rw [← h]; refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matU, Matrix.of_apply]
    split_ifs
    · by_cases hia : i = a₀ <;> simp [hia]
    · exact hZ_fix _ _
    · by_cases hia : i = a <;> simp [hia]
  have hξ_a0 : ξ a₀ = 0 := by
    dsimp only [ξ]
    refine Matrix.det_zero_of_column_eq (i := ⟨0, by omega⟩) (j := ⟨p, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this; omega) fun i => ?_
    simp [matU, show ¬ p = 0 by omega]
  have hξ_Z : ∀ j : Fin (p - 1), ξ ⬝ᵥ Z j = 0 := by
    intro j; rw [hξ_dot]
    refine Matrix.det_zero_of_column_eq (i := ⟨j.val + 1, by omega⟩) (j := ⟨p, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this; omega) fun i => ?_
    simp only [matU, Matrix.of_apply]
    rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
    rfl
  have hξ_a1_ne : ξ a₁ ≠ 0 :=
    det_border_single_ne_zero hp Z rows hrows ha_ne ha₀_not ha₁_not hminor
  have hξ_kills_slow : ∀ Y : Fin (p + 1) → Lau (p + 1),
      bd Y = 0 → Slow sigma ell Y → ξ ⬝ᵥ Dsp.projChain Y = 0 := by
    intro Y hY_bd hY_slow
    rw [hξ_dot]
    let M_Y : Matrix (Fin (p + 1)) (Fin p) (Lau (p + 1)) := Matrix.of fun i j =>
      if hj : j.val < p - 1 then Z ⟨j.val, hj⟩ i else Dsp.projChain Y i
    have hM_orth : ∀ j : Fin p, wt ⬝ᵥ (fun i => M_Y i j) = 0 := by
      intro j
      have hcol : (fun i => M_Y i j) =
          if hj : j.val < p - 1 then Z ⟨j.val, hj⟩ else Dsp.projChain Y := by
        funext i; simp only [M_Y, Matrix.of_apply]; split_ifs <;> rfl
      rw [hcol]; split_ifs
      · exact hwt_Z _
      · exact hwt_orth Y hY_bd
    have hprop := det_consCol_single_proportional M_Y wt hwt_ne hM_orth a₀ 0
    have hmat_a0 : (Matrix.of fun i (j : Fin (p + 1)) =>
        if hj : j.val = 0 then (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i
        else M_Y i ⟨j.val - 1, by omega⟩) = matU (Dsp.projChain Y) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, M_Y, matU]
      split_ifs with h0 hlt hlt'
      · rfl
      · rfl
      · omega
      · omega
      · rfl
    have hdet0_eq : (Matrix.of fun i (j : Fin (p + 1)) =>
        if hj : j.val = 0 then (Pi.single (0 : Fin (p + 1)) (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i
        else M_Y i ⟨j.val - 1, by omega⟩).det =
        (Matrix.of fun (i j : Fin p) => M_Y i.succ j).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (p + 1))]
      · simp only [Fin.val_zero, pow_zero, Matrix.of_apply, dif_pos rfl, Pi.single_eq_same, one_mul]
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        simp [Fin.succAbove_zero]
      · intro i _ hi0
        simp only [Matrix.of_apply, Fin.val_zero, dif_pos rfl, Pi.single_eq_of_ne hi0, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let U_unproj : Fin p → Fin (p + 1) → Lau (p + 1) := fun j =>
      if hj : j.val < p - 1 then infl sigma 1 (X ⟨j.val, hj⟩) else Y
    have hU_bd : ∀ j, bd (U_unproj j) = 0 := fun j => by
      dsimp only [U_unproj]; split_ifs
      · rw [bd_infl (sigma := sigma) (k := 1), hX_bd _, map_zero]
      · exact hY_bd
    have hU_slow : ∀ j, Slow sigma ell (U_unproj j) := fun j => by
      dsimp only [U_unproj]; split_ifs
      · exact (hX_sl _).inflate 1
      · exact hY_slow
    have hproj := slow_closed_det_of_trap expands nil lengths Dsp trap o ho real U_unproj hU_bd hU_slow
    have hdetM_zero : (Matrix.of fun (i j : Fin p) => M_Y i.succ j).det = 0 := by
      rw [RingHom.map_det] at hproj
      refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) hproj
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M_Y, U_unproj]
      by_cases hj : j.val < p - 1
      · rw [dif_pos hj, dif_pos hj]; rfl
      · rw [dif_neg hj, dif_neg hj]; rfl
    dsimp only at hprop
    rw [hmat_a0, hdet0_eq, hdetM_zero, mul_zero] at hprop
    exact (mul_eq_zero.mp hprop).resolve_left (hwt_ne_all 0)
  have hξ_trap_ne : ξ ⬝ᵥ Dsp.projChain Z_trap ≠ 0 := by
    intro h0; rw [hξ_dot] at h0
    let R := Dsp.projLau.range
    have hfixR : ∀ x : R, Dsp.projLau x.val = x.val := fun x => by
      obtain ⟨y, hy⟩ := x.2; rw [← hy, projLau_idem]
    let toR : (x : Lau (p + 1)) → Dsp.projLau x = x → R := fun x hx => ⟨x, x, hx⟩
    have fmat : ∀ i j, Dsp.projLau (matU (Dsp.projChain Z_trap) i j) = matU (Dsp.projChain Z_trap) i j := by
      intro i j; simp only [matU, Matrix.of_apply]; split_ifs
      · by_cases hia : i = a₀ <;> simp [hia]
      · exact hZ_fix _ _
      · exact projLau_idem Dsp _
    let MR : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
      Matrix.of fun i j => toR (matU (Dsp.projChain Z_trap) i j) (fmat i j)
    have hdetMR : MR.det = 0 := by
      apply Subtype.ext
      have h := (RingHom.map_det R.subtype MR).symm
      have hsub : R.subtype.mapMatrix MR = matU (Dsp.projChain Z_trap) := by ext i j; rfl
      rw [hsub] at h; exact h.symm.trans h0
    obtain ⟨cR, hcR_ne, hMcR⟩ := exists_mulVec_eq_zero_of_det_eq_zero MR hdetMR
    let c : Fin (p + 1) → Lau (p + 1) := fun k => (cR k).val
    have hc_ne : c ≠ 0 := fun h => hcR_ne (funext fun k => Subtype.ext (congrFun h k))
    have hcomb : ∀ i : Fin (p + 1),
        c ⟨0, by omega⟩ * (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i +
        (∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ * Z j i) +
        c ⟨p, by omega⟩ * Dsp.projChain Z_trap i = 0 := by
      intro i
      have hi := congrArg Subtype.val (congrFun hMcR i)
      simp only [Matrix.mulVec, dotProduct, MR, toR, AddSubmonoidClass.coe_finsetSum,
        Subring.coe_mul, matU, Matrix.of_apply] at hi
      have huniv : (Finset.univ : Finset (Fin (p + 1))) =
          insert ⟨0, by omega⟩ (insert ⟨p, by omega⟩
            (Finset.univ.image fun j : Fin (p - 1) => (⟨j.val + 1, by omega⟩ : Fin (p + 1)))) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        by_cases hk0 : k.val = 0
        · left; ext; exact hk0
        · by_cases hkp : k.val = p
          · right; left; ext; exact hkp
          · right; right; exact ⟨⟨k.val - 1, by omega⟩, trivial, by ext; simp; omega⟩
      rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_image] at hi
      · simp only [dif_neg (show ¬ p = 0 by omega), dif_neg (show ¬ p < p by omega)] at hi
        have hmid : ∑ j : Fin (p - 1),
            (if h0 : (⟨j.val + 1, by omega⟩ : Fin (p + 1)).val = 0 then
                (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i
              else if hlt : (⟨j.val + 1, by omega⟩ : Fin (p + 1)).val < p then
                Z ⟨(⟨j.val + 1, by omega⟩ : Fin (p + 1)).val - 1, by omega⟩ i
              else Dsp.projChain Z_trap i) * (cR ⟨j.val + 1, by omega⟩).val =
            ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ * Z j i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dif_neg (by simp), dif_pos (by simp; omega), mul_comm]; rfl
        rw [hmid] at hi
        change (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i * c ⟨0, by omega⟩ +
          (Dsp.projChain Z_trap i * c ⟨p, by omega⟩ +
            ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ * Z j i) = 0 at hi
        linear_combination hi
      · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; simp at this; exact this
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; have := congrArg Fin.val h; simp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun j h => by have := congrArg Fin.val h; simp at this⟩
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      have hdot : ∑ i : Fin (p + 1), wt i *
          (c ⟨0, by omega⟩ * (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i +
          (∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ * Z j i) +
          c ⟨p, by omega⟩ * Dsp.projChain Z_trap i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hcomb i, mul_zero]
      simp_rw [mul_add, Finset.sum_add_distrib] at hdot
      have h1 : ∑ i : Fin (p + 1), wt i *
          (c ⟨0, by omega⟩ * (Pi.single a₀ (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) i) =
          wt a₀ * c ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single a₀]
        · rw [Pi.single_eq_same, mul_one]
        · intro i _ hia; rw [Pi.single_eq_of_ne hia, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ i : Fin (p + 1), wt i * ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ * Z j i = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ∑ i : Fin (p + 1), wt i * (c ⟨j.val + 1, by omega⟩ * Z j i) =
            c ⟨j.val + 1, by omega⟩ * (wt ⬝ᵥ Z j) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hj, hwt_Z j, mul_zero]
      have h3 : ∑ i : Fin (p + 1), wt i * (c ⟨p, by omega⟩ * Dsp.projChain Z_trap i) = 0 := by
        have ht : ∑ i : Fin (p + 1), wt i * (c ⟨p, by omega⟩ * Dsp.projChain Z_trap i) =
            c ⟨p, by omega⟩ * (wt ⬝ᵥ Dsp.projChain Z_trap) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [ht, hwt_orth Z_trap hZ_bd, mul_zero]
      rw [h1, h2, h3, add_zero, add_zero] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left (hwt_ne_all a₀)
    have hcp_ne : c ⟨p, by omega⟩ ≠ 0 := by
      intro hcp
      let Msub : Matrix (Fin (p - 1)) (Fin (p - 1)) (Lau (p + 1)) := Matrix.of fun i j => Z j (rows i)
      let cmid : Fin (p - 1) → Lau (p + 1) := fun j => c ⟨j.val + 1, by omega⟩
      have hMcmid : Msub *ᵥ cmid = 0 := by
        funext i
        have hi := hcomb (rows i)
        rw [hc0, zero_mul, zero_add, hcp, zero_mul, add_zero] at hi
        change ∑ j : Fin (p - 1), Z j (rows i) * c ⟨j.val + 1, by omega⟩ = 0
        rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hcmid0 : cmid = 0 := by
        have hsmul : Msub.det • cmid = 0 := by
          calc Msub.det • cmid = (Msub.det • 1) *ᵥ cmid := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
            _ = (Msub.adjugate * Msub) *ᵥ cmid := by rw [Matrix.adjugate_mul]
            _ = Msub.adjugate *ᵥ (Msub *ᵥ cmid) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hMcmid, Matrix.mulVec_zero]
        funext j
        have hj := congrFun hsmul j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hminor
      apply hc_ne; funext k
      by_cases hk0 : k = ⟨0, by omega⟩
      · rw [hk0]; exact hc0
      · by_cases hkp : k = ⟨p, by omega⟩
        · rw [hkp]; exact hcp
        · have hklt : k.val < p := by
            have := k.isLt; have : k.val ≠ p := fun e => hkp (Fin.ext e); omega
          have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun e => hk0 (Fin.ext e)
          have hcm := congrFun hcmid0 ⟨k.val - 1, by omega⟩
          have heq : (⟨(⟨k.val - 1, by omega⟩ : Fin (p - 1)).val + 1, by omega⟩ : Fin (p + 1)) = k := by
            ext; simp; omega
          simpa only [cmid, heq, Pi.zero_apply] using hcm
    have hsl : Slow sigma ell (c ⟨p, by omega⟩ • Dsp.projChain Z_trap) := by
      have heq : c ⟨p, by omega⟩ • Dsp.projChain Z_trap =
          -(∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ • Z j) := by
        funext i
        have hi := hcomb i
        rw [hc0, zero_mul, zero_add] at hi
        simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply]
        exact eq_neg_of_add_eq_zero_right hi
      rw [heq]
      refine Slow.neg (Slow.sum lengths hb.le Finset.univ _ fun j _ => ?_)
      refine Slow.smul lengths hb.le ?_ _
      rw [Slow.projChain_iff lengths hb Dsp]
      exact (hX_sl _).inflate 1
    have hmu_cp : mu sigma (p + 1) (c ⟨p, by omega⟩) ≠ 0 :=
      Dsp.mu_ne_zero_of_projLau hb nil lengths (hfixR (cR ⟨p, by omega⟩)) hcp_ne
    have hZt_sl : Slow sigma ell (Dsp.projChain Z_trap) := Slow.of_smul lengths hb nil hmu_cp hsl
    exact hZ_ns ((Slow.projChain_iff lengths hb Dsp _).mp hZt_sl)
  -- Build skew 2-form `Φ := wt ⊗ ξ - ξ ⊗ wt`, prove `d₀ • (Aᵀ * Φ * A) = s₀ • Φ.map (mu 1)`, and clear content!
  let Φ : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)) :=
    Matrix.of fun i j => wt i * ξ j - ξ i * wt j
  have fΦ : ∀ i j, Dsp.projLau (Φ i j) = Φ i j := fun i j => by
    simp only [Φ, Matrix.of_apply, map_sub, Dsp.projLau_mul, fwt, fξ]
  have hΦ_skew : Φᵀ = -Φ := by
    refine Matrix.ext fun i j => ?_
    simp only [Φ, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]; ring
  have hΦ_a0a1 : Φ a₀ a₁ ≠ 0 := by
    simp only [Φ, Matrix.of_apply, hξ_a0, zero_mul, sub_zero]
    exact mul_ne_zero (hwt_ne_all a₀) hξ_a1_ne
  let η : Fin (p + 1) → Lau (p + 1) := (projSubLau Dsp)ᵀ *ᵥ ξ
  have hη_orth : ∀ j : Fin (p - 1), η ⬝ᵥ (fun a => mu sigma 1 (Z j a)) = 0 := by
    intro j
    have hcalc : η ⬝ᵥ (fun a => mu sigma 1 (Z j a)) =
        ξ ⬝ᵥ (projSubLau Dsp *ᵥ (fun a => mu sigma 1 (Z j a))) := by
      simp only [η, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hcalc, (projChain_infl_one_eq_mulVec_general Dsp (infl sigma 1 (X j))).symm]
    exact hξ_kills_slow (infl sigma 1 (infl sigma 1 (X j)))
      (by rw [bd_infl (sigma := sigma) (k := 1), bd_infl (sigma := sigma) (k := 1), hX_bd _, map_zero, map_zero])
      (((hX_sl _).inflate 1).inflate 1)
  let d₀ : Lau (p + 1) := mu sigma 1 (wt a₀) * mu sigma 1 (ξ a₁)
  let s₀ : Lau (p + 1) := mu sigma 1 (wt a₀) * η a₁ - mu sigma 1 (wt a₁) * η a₀
  let c₀ : Lau (p + 1) := mu sigma 1 (ξ a₁) * η a₀
  have hd₀_ne : d₀ ≠ 0 :=
    mul_ne_zero (Dsp.mu_one_ne_zero hb nil lengths (fwt a₀) (hwt_ne_all a₀))
      (Dsp.mu_one_ne_zero hb nil lengths (fξ a₁) hξ_a1_ne)
  have fd₀ : Dsp.projLau d₀ = d₀ := by
    simp only [d₀, Dsp.projLau_mul, projLau_mu_one_comm, fwt, fξ]
  have fη : ∀ a, Dsp.projLau (η a) = η a := fun a => by
    simp only [η, Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Dsp.projLau_mul, projSubLau, projLau_idem, fξ]
  have fs₀ : Dsp.projLau s₀ = s₀ := by
    simp only [s₀, map_sub, Dsp.projLau_mul, projLau_mu_one_comm, fwt, fη]
  have hη_rel : d₀ • η = c₀ • (fun a => mu sigma 1 (wt a)) + s₀ • (fun a => mu sigma 1 (ξ a)) := by
    let δ : Fin (p + 1) → Lau (p + 1) :=
      d₀ • η - c₀ • (fun a => mu sigma 1 (wt a)) - s₀ • (fun a => mu sigma 1 (ξ a))
    have hδ_a0 : δ a₀ = 0 := by
      simp only [δ, d₀, c₀, s₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hξ_a0, map_zero, mul_zero,
        sub_zero]; ring
    have hδ_a1 : δ a₁ = 0 := by
      simp only [δ, d₀, c₀, s₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hδ_orth : ∀ j : Fin (p - 1), δ ⬝ᵥ (fun a => mu sigma 1 (Z j a)) = 0 := by
      intro j
      have h1 : (fun a => mu sigma 1 (wt a)) ⬝ᵥ (fun a => mu sigma 1 (Z j a)) = 0 := by
        have h := congrArg (mu sigma 1) (hwt_Z j)
        simpa [dotProduct, map_sum, map_mul] using h
      have h2 : (fun a => mu sigma 1 (ξ a)) ⬝ᵥ (fun a => mu sigma 1 (Z j a)) = 0 := by
        have h := congrArg (mu sigma 1) (hξ_Z j)
        simpa [dotProduct, map_sum, map_mul] using h
      simp only [δ, sub_dotProduct, smul_dotProduct, smul_eq_mul, hη_orth j, h1, h2, mul_zero, sub_self]
    have hδ_rows : ∀ i : Fin (p - 1), δ (rows i) = 0 := by
      let Mmu : Matrix (Fin (p - 1)) (Fin (p - 1)) (Lau (p + 1)) :=
        Matrix.of fun j i => mu sigma 1 (Z j (rows i))
      have hMmu_det : Mmu.det ≠ 0 := by
        have h1 : Mmu = ((Matrix.of fun i j => Z j (rows i)).map (mu sigma 1))ᵀ := by ext j i; rfl
        rw [h1, Matrix.det_transpose]
        have h2 := (RingHom.map_det (mu sigma 1) (Matrix.of fun i j => Z j (rows i))).symm
        change ((mu sigma 1).mapMatrix _).det = mu sigma 1 _ at h2
        rw [show ((Matrix.of fun i j => Z j (rows i)).map (mu sigma 1)) =
            (mu sigma 1).mapMatrix (Matrix.of fun i j => Z j (rows i)) from rfl, h2]
        have hf : Dsp.projLau (Matrix.of fun i j => Z j (rows i)).det =
            (Matrix.of fun i j => Z j (rows i)).det := by
          have h := (RingHom.map_det Dsp.projLau (Matrix.of fun i j => Z j (rows i))).symm
          rw [← h]; refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
          exact hZ_fix _ _
        exact Dsp.mu_one_ne_zero hb nil lengths hf hminor
      let vδ : Fin (p - 1) → Lau (p + 1) := fun i => δ (rows i)
      have hMv : Mmu *ᵥ vδ = 0 := by
        funext j
        have hj := hδ_orth j
        have huniv : (Finset.univ : Finset (Fin (p + 1))) =
            insert a₀ (insert a₁ (Finset.univ.image rows)) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
          by_cases hk : k ∈ Finset.univ.image rows
          · right; right; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk; exact ⟨i, trivial, hi⟩
          · have hmem : k ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · left; rfl
            · right; left; rfl
        simp only [dotProduct] at hj
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_image] at hj
        · rw [hδ_a0, zero_mul, zero_add, hδ_a1, zero_mul, zero_add] at hj
          change ∑ i : Fin (p - 1), mu sigma 1 (Z j (rows i)) * δ (rows i) = 0
          rw [← hj]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        · intro i₁ _ i₂ _ h; exact hrows h
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact ha₁_not
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
          exact ⟨ha_ne, ha₀_not⟩
      have hsmul : Mmu.det • vδ = 0 := by
        calc Mmu.det • vδ = (Mmu.det • 1) *ᵥ vδ := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = (Mmu.adjugate * Mmu) *ᵥ vδ := by rw [Matrix.adjugate_mul]
          _ = Mmu.adjugate *ᵥ (Mmu *ᵥ vδ) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hMv, Matrix.mulVec_zero]
      intro i
      have hi := congrFun hsmul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hMmu_det
    have hδ0 : δ = 0 := by
      funext a
      by_cases ha : a ∈ Finset.univ.image rows
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hδ_rows i
      · have hmem : a ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
        rw [hrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hδ_a0
        · exact hδ_a1
    funext a
    have ha := congrFun hδ0 a
    simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination ha
  have hΦ_cong_raw : d₀ • ((projSubLau Dsp)ᵀ * Φ * (projSubLau Dsp)) = s₀ • (Φ.map (mu sigma 1)) := by
    have hgen : ∀ {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
        (u v u' v' : Fin m → R) (dd cc ss : R),
        Aᵀ *ᵥ u = u' → dd • (Aᵀ *ᵥ v) = cc • u' + ss • v' →
        dd • (Aᵀ * (Matrix.of fun i j => u i * v j - v i * u j) * A) =
          ss • (Matrix.of fun i j => u' i * v' j - v' i * u' j) := by
      intro R _ m A u v u' v' dd cc ss hu hv
      refine Matrix.ext fun i j => ?_
      have hmul : (Aᵀ * (Matrix.of fun a b => u a * v b - v a * u b) * A) i j =
          (Aᵀ *ᵥ u) i * (Aᵀ *ᵥ v) j - (Aᵀ *ᵥ v) i * (Aᵀ *ᵥ u) j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
          dotProduct, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ ?_
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [Matrix.smul_apply, smul_eq_mul, hmul, hu, Matrix.of_apply]
      have hi := congrFun hv i
      have hj := congrFun hv j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi hj
      linear_combination u' i * hj - u' j * hi
    have hmap : Φ.map (mu sigma 1) =
        Matrix.of fun i j => mu sigma 1 (wt i) * mu sigma 1 (ξ j) - mu sigma 1 (ξ i) * mu sigma 1 (wt j) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Φ, Matrix.of_apply, map_sub, map_mul]
    rw [hmap]
    exact hgen (projSubLau Dsp) wt ξ (fun a => mu sigma 1 (wt a)) (fun a => mu sigma 1 (ξ a))
      d₀ c₀ s₀ hwt_A hη_rel
  have hpq1 : sigma.mat.charpoly = Polynomial.X ^ 1 * q := by rw [pow_one]; exact hpq
  obtain ⟨g, s, Φhat, _, hg_ne, fs, hs_ne, fΦhat, hΦ_eq_g, hΦhat_skew, hΦhat_a0a1, hΦ_prim,
    hcong_exact, hs_dvd_det_sq⟩ :=
    primitive_skew_congruence_of_proj hb nil lengths Dsp hpq1 hq0 (projSubLau Dsp) Φ
      (fun i j => projLau_idem Dsp _) fΦ hdetA_ne hΦ_skew hΦ_a0a1 fd₀ fs₀ hd₀_ne hΦ_cong_raw
  have hΦ_mulVec_closed : ∀ U : Fin (p + 1) → Lau (p + 1), wt ⬝ᵥ U = 0 →
      Φ *ᵥ U = (ξ ⬝ᵥ U) • wt := by
    intro U hU; funext i
    simp only [Matrix.mulVec, dotProduct, Φ, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j, wt i * ξ j * U j = wt i * (ξ ⬝ᵥ U) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, ξ i * wt j * U j = ξ i * (wt ⬝ᵥ U) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, hU, mul_zero, sub_zero, mul_comm]; rfl
  have hkills_slow : ∀ Y : Fin (p + 1) → Lau (p + 1),
      bd Y = 0 → Slow sigma ell Y → Φhat *ᵥ Dsp.projChain Y = 0 := by
    intro Y hY_bd hY_slow; funext i
    have hgmul : g * (Φhat *ᵥ Dsp.projChain Y) i = 0 := by
      have h1 : g * (Φhat *ᵥ Dsp.projChain Y) i = (Φ *ᵥ Dsp.projChain Y) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hΦ_eq_g i j]; ring
      rw [h1, hΦ_mulVec_closed _ (hwt_orth Y hY_bd), hξ_kills_slow Y hY_bd hY_slow, zero_smul,
        Pi.zero_apply]
    exact (mul_eq_zero.mp hgmul).resolve_left hg_ne
  have hdetects_trap : (Φhat *ᵥ Dsp.projChain Z_trap) a₀ ≠ 0 := by
    intro h0
    have h1 : (Φ *ᵥ Dsp.projChain Z_trap) a₀ = 0 := by
      have h2 : (Φ *ᵥ Dsp.projChain Z_trap) a₀ = g * (Φhat *ᵥ Dsp.projChain Z_trap) a₀ := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hΦ_eq_g a₀ j]; ring
      rw [h2, h0, mul_zero]
    rw [hΦ_mulVec_closed _ (hwt_orth Z_trap hZ_bd), Pi.smul_apply, smul_eq_mul] at h1
    exact hξ_trap_ne ((mul_eq_zero.mp h1).resolve_right (hwt_ne_all a₀))
  have hΦhat_prop : ∀ U : Fin (p + 1) → Lau (p + 1), wt ⬝ᵥ U = 0 →
      wt a₀ • (Φhat *ᵥ U) = ((Φhat *ᵥ U) a₀) • wt := by
    intro U hU; funext i
    have hgmul : g * (wt a₀ * (Φhat *ᵥ U) i - (Φhat *ᵥ U) a₀ * wt i) = 0 := by
      have h1 : ∀ k, g * (Φhat *ᵥ U) k = (Φ *ᵥ U) k := fun k => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hΦ_eq_g k j]; ring
      have h2 : g * (wt a₀ * (Φhat *ᵥ U) i - (Φhat *ᵥ U) a₀ * wt i) =
          wt a₀ * (Φ *ᵥ U) i - (Φ *ᵥ U) a₀ * wt i := by
        rw [← h1 i, ← h1 a₀]; ring
      rw [h2, hΦ_mulVec_closed U hU]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hgmul).resolve_left hg_ne)
  have hquot_pow : ∀ (Z : Fin (p + 1) → Lau (p + 1)), bd Z = 0 → ∀ m : ℕ,
      mu sigma m (wt a₀) * (Φhat *ᵥ Dsp.projChain (infl sigma m Z)) a₀ =
        wt a₀ * muProd sigma s m * mu sigma m ((Φhat *ᵥ Dsp.projChain Z) a₀) :=
    fun Z hZ m => all_p_quot_pow_of_skew_congruence hb nil lengths Dsp a₀ Φhat s
      hcong_exact hΦhat_prop Z hZ m
  exact ⟨{
    det_projSubLau_ne := hdetA_ne
    a₀ := a₀
    a₁ := a₁
    ha_ne := ha_ne
    Φhat := Φhat
    s := s
    fΦ := fΦhat
    fs := fs
    hs := hs_ne
    skew := hΦhat_skew
    Φ_a0a1_ne := hΦhat_a0a1
    Φ_prim := hΦ_prim
    congruence := hcong_exact
    s_dvd_det_sq := hs_dvd_det_sq
    kills_slow := hkills_slow
    Z_trap := Z_trap
    Z_trap_bd := hZ_bd
    Z_trap_notSlow := hZ_ns
    detects_trap := hdetects_trap
    quot_pow := hquot_pow }⟩

/-- **Dimension-free master reduction (`ALL p ≥ 1`, `k = 1`, `ALL q(0) ≠ 0`, ZERO fixed `n`,
ZERO unit assumption, ZERO irreducibility assumption, ZERO single-prime assumption)**:
ruling out `AllPTrapData sigma beta ell Dsp q` unconditionally proves `TrapFree sigma beta ell`
for EVERY letter count `p + 1`! -/
theorem no_real_trap_of_all_p_skew_reduction {p : ℕ} (hp : 1 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (no_data : AllPTrapData sigma beta ell Dsp q → False) :
    TrapFree sigma beta ell := fun _ trap o ho real =>
  let ⟨data⟩ := exists_all_p_trap_data hp pisot lengths Dsp hpq hq0 trap o ho real
  no_data data

end PillarFourteen

end PisotSpec.SupportGeometry

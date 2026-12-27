import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Foundations.Substitutions.Dynamics.RootArithmetic

/-!
# General Support Geometry and Faltings/Galois-Skipping Algebra Certificates

A lightweight, **substitution-free, Pisot-free** library designed for direct use across number
theory (e.g. Abelian surfaces / `carrierRank = 0` without Faltings or Galois machinery), Mahler
equations, dynamical endomorphisms, and arithmetic tensor geometry.

## Part 1: Lattice Support Geometry over any `AddCommGroup G` and endomorphism `T : G →+ G`
- Constructive convex-hull support function `topVal`, `topArg`, `topCoeff`, and width `diam`
  (singleton `Finset.sum`, zero `Classical.choose`).
- Exact normal-fan shear `topVal_push_shear` and hyperbolic width scaling `diam_push_scale`
  along ANY eigenfunctional `φ (T v) = λ · φ v` (expanding OR contracting, positive OR negative).
- Unit-free, `T⁻¹`-free 3-term linearization (`mahler_linear_three_term`) and multi-direction
  convex-hull confinement (`convex_hull_three_term_bound`).
- Exact 1D separated-set cardinality bound (`supp_card_le_of_spacing`), finite-sum Cauchy–Schwarz
  `L²` capacity (`l2_capacity_of_tube`), and sublattice-local uniform contracting-tube bound
  (`mahler_tube_diam_bound`, works even when `T` is singular!).
- All-dimension eigen-equation diameter bounds (`contracting_eig_diam_bound`,
  `expanding_eig_diam_bound`), character/coset kill (`coset_char_kill`), periodic-character
  spectral bounds (`periodic_char_eig_bound`, `periodic_char_eig_lt_of_phase_cancel`), and
  real Laplace evaluation (`lapEval`, `lapEval_push`, `lapEval_eig`, `lapEval_pos_of_small_pos`).

## Part 2: Faltings/Galois-Skipping Matrix & Polynomial Certificates (all `d ≥ 1`, any field `K`)
- `TwoWitnessFullAlgebraCert`: two witnesses `F₁, F₂ ∈ D ≤ M_d(K)` with `Irreducible F₁.charpoly`
  and no non-scalar element of `K[F₁]` commuting with `F₂` immediately force `D = ⊤` (e.g.
  `D = M_{2g}(ℚ_p)` / `carrierRank = 0` with zero Faltings or Galois machinery).
- `full_matrix_algebra_of_prime_deg`: when `d` is prime (e.g. `d = 2, 3, 5`), `F₁ * F₂ ≠ F₂ * F₁`
  alone forces `D = ⊤`.
- `DominantFactorCert`: Pisot-free Perron/Salem irrationality and Plücker exponent pin.
-/

namespace Foundations.LinearAlgebra.SupportGeometry

open Polynomial PisotSpec.RootArithmetic

/-! ## Part 1: General Support Geometry on `AddMonoidAlgebra ℤ G` -/

section GeneralLattice

variable {G : Type*} [AddCommGroup G]

/-- Laurent ring `ℤ[G]` over any additive commutative group `G`. -/
abbrev Lau (G : Type*) := AddMonoidAlgebra ℤ G

/-- Pushforward ring endomorphism `ℤ[G] →+* ℤ[G]` induced by any additive endomorphism `T : G →+ G`
(e.g. Frobenius, Hecke, abelian-variety endomorphism, or substitution incidence matrix). -/
noncomputable def push (T : G →+ G) : Lau G →+* Lau G :=
  AddMonoidAlgebra.mapDomainRingHom ℤ T

theorem push_coeff (T : G →+ G) (A : Lau G) :
    (push T A).coeff = Finsupp.mapDomain T A.coeff := rfl

theorem push_comp (T₁ T₂ : G →+ G) (A : Lau G) :
    push T₁ (push T₂ A) = push (T₁.comp T₂) A := by
  ext v
  simp only [push_coeff, Finsupp.mapDomain_comp, AddMonoidHom.coe_comp]

theorem push_id (A : Lau G) : push (AddMonoidHom.id G) A = A := by
  ext v
  simp only [push_coeff, AddMonoidHom.coe_id, Finsupp.mapDomain_id]

/-- `L¹` coefficient norm `wt₁(A) = ∑_{v ∈ supp A} |A.coeff v|`. -/
noncomputable def wt1 (A : Lau G) : ℝ :=
  ∑ v ∈ A.coeff.support, |(A.coeff v : ℝ)|

omit [AddCommGroup G] in
theorem wt1_nonneg (A : Lau G) : 0 ≤ wt1 A :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lau_support_nonempty {A : Lau G} (hA : A ≠ 0) : A.coeff.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
  exact hA (by ext v; simpa using congrFun (congrArg DFunLike.coe h) v)

/-- Convex-hull support function `topVal φ A = max_{v ∈ supp A} φ v`. -/
noncomputable def topVal (phi : G → ℝ) (A : Lau G) (hA : A ≠ 0) : ℝ :=
  A.coeff.support.sup' (lau_support_nonempty hA) phi

theorem le_topVal (phi : G → ℝ) {A : Lau G} (hA : A ≠ 0) {v : G} (hv : v ∈ A.coeff.support) :
    phi v ≤ topVal phi A hA :=
  Finset.le_sup' phi hv

theorem exists_topVal (phi : G → ℝ) {A : Lau G} (hA : A ≠ 0) :
    ∃ v ∈ A.coeff.support, phi v = topVal phi A hA := by
  obtain ⟨v, hv, ev⟩ := Finset.exists_mem_eq_sup' (lau_support_nonempty hA) phi
  exact ⟨v, hv, ev.symm⟩

theorem topVal_congr (phi : G → ℝ) {A A' : Lau G} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    topVal phi A hA = topVal phi A' hA' := by subst h; rfl

open Classical in
/-- Constructive leading exponent via singleton `Finset.sum` (zero `Classical.choose`). -/
noncomputable def topArg (phi : G → ℝ) (A : Lau G) (hA : A ≠ 0) : G :=
  ∑ v ∈ A.coeff.support.filter (fun v => phi v = topVal phi A hA), v

open Classical in
/-- Constructive leading coefficient via singleton `Finset.sum` (zero `Classical.choose`). -/
noncomputable def topCoeff (phi : G → ℝ) (A : Lau G) (hA : A ≠ 0) : ℤ :=
  ∑ v ∈ A.coeff.support.filter (fun v => phi v = topVal phi A hA), A.coeff v

theorem topFilter_eq_singleton {phi : G → ℝ} {A : Lau G} (hA : A ≠ 0)
    (hinj : Set.InjOn phi A.coeff.support) :
    ∃ v ∈ A.coeff.support,
      (open Classical in A.coeff.support.filter (fun u => phi u = topVal phi A hA)) = {v} ∧
      phi v = topVal phi A hA := by
  classical
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hA
  refine ⟨v, hv, ?_, ev⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hu, eu⟩ => hinj hu hv (eu.trans ev.symm), fun h => h ▸ ⟨hv, ev⟩⟩

theorem topArg_spec {phi : G → ℝ} {A : Lau G} (hA : A ≠ 0)
    (hinj : Set.InjOn phi A.coeff.support) :
    topArg phi A hA ∈ A.coeff.support ∧
      phi (topArg phi A hA) = topVal phi A hA ∧
      topCoeff phi A hA = A.coeff (topArg phi A hA) ∧
      topCoeff phi A hA ≠ 0 := by
  classical
  obtain ⟨v, hv, hfilt, ev⟩ := topFilter_eq_singleton hA hinj
  have harg : topArg phi A hA = v := by simp [topArg, hfilt]
  have hcoef : topCoeff phi A hA = A.coeff v := by simp [topCoeff, hfilt]
  rw [harg, hcoef]
  exact ⟨hv, ev, rfl, Finsupp.mem_support_iff.mp hv⟩

theorem topVal_add_le (phi : G → ℝ) {A B : Lau G} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    topVal phi (A + B) hAB ≤ max (topVal phi A hA) (topVal phi B hB) := by
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hAB
  rw [← ev]
  have hnz : (A + B).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  by_cases ha : A.coeff v = 0
  · have hb : B.coeff v ≠ 0 := by
      intro h; apply hnz; change (A.coeff + B.coeff) v = 0; simp [Finsupp.add_apply, ha, h]
    exact (le_topVal phi hB (Finsupp.mem_support_iff.mpr hb)).trans (le_max_right _ _)
  · exact (le_topVal phi hA (Finsupp.mem_support_iff.mpr ha)).trans (le_max_left _ _)

theorem topVal_neg (phi : G → ℝ) {A : Lau G} (hA : A ≠ 0) (hnA : -A ≠ 0) :
    topVal phi (-A) hnA = topVal phi A hA := by
  have hsupp : (-A).coeff.support = A.coeff.support := by ext v; simp [Finsupp.mem_support_iff]
  unfold topVal; congr 1

/-- In any 3-term vanishing sum `A + B + C = 0`, every term's support function is bounded by the
maximum of the other two along EVERY direction `φ`. -/
theorem topVal_three_sum_le (phi : G → ℝ) {A B C : Lau G}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hsum : A + B + C = 0) :
    topVal phi C hC ≤ max (topVal phi A hA) (topVal phi B hB) := by
  have hAB : A + B ≠ 0 := fun h => hC (by rwa [h, zero_add] at hsum)
  have hCeq : C = -(A + B) := eq_neg_of_add_eq_zero_right hsum
  have hnAB : -(A + B) ≠ 0 := neg_ne_zero.mpr hAB
  rw [topVal_congr phi hCeq hC hnAB, topVal_neg phi hAB hnAB]
  exact topVal_add_le phi hA hB hAB

/-- **Exact normal-fan shear**: for ANY direction `φ` and ANY endomorphism `T : G →+ G` injective
on `supp A`, `topVal φ (push T A) = topVal (φ ∘ T) A`. -/
theorem topVal_push_shear (T : G →+ G) (phi : G → ℝ) {A : Lau G}
    (hA : A ≠ 0) (hTA : push T A ≠ 0) (hinj : Set.InjOn T A.coeff.support) :
    topVal phi (push T A) hTA = topVal (fun v => phi (T v)) A hA := by
  classical
  have hsupp : (push T A).coeff.support = A.coeff.support.image T := by
    ext u
    rw [push_coeff]
    constructor
    · exact fun hu => Finsupp.mapDomain_support hu
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hval : (Finsupp.mapDomain T A.coeff) (T v) = A.coeff v :=
        Finsupp.mapDomain_apply' (A.coeff.support : Set G) A.coeff (fun _ hw => hw) hinj hv
      rw [Finsupp.mem_support_iff, hval]
      exact Finsupp.mem_support_iff.mp hv
  unfold topVal
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun u hu => ?_
    rw [hsupp] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.le_sup' (fun v => phi (T v)) hv
  · refine Finset.sup'_le _ _ fun v hv => ?_
    have hu : T v ∈ (push T A).coeff.support := by rw [hsupp]; exact Finset.mem_image_of_mem _ hv
    exact Finset.le_sup' phi hu

/-- **Constructive multiplicative leading term** along ANY additive direction `φ` injective on
`supp A`, `supp B`, and `supp (A * B)`. -/
theorem topVal_mul_and_coeff {phi : G → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {A B : Lau G} (hA : A ≠ 0) (hB : B ≠ 0)
    (hinjA : Set.InjOn phi A.coeff.support)
    (hinjB : Set.InjOn phi B.coeff.support)
    (hinjAB : Set.InjOn phi (A * B).coeff.support) :
    ∃ hAB : A * B ≠ 0,
      topVal phi (A * B) hAB = topVal phi A hA + topVal phi B hB ∧
      topArg phi (A * B) hAB = topArg phi A hA + topArg phi B hB ∧
      topCoeff phi (A * B) hAB = topCoeff phi A hA * topCoeff phi B hB := by
  classical
  obtain ⟨hvA, hphiA, hcA, hnzA⟩ := topArg_spec hA hinjA
  obtain ⟨hvB, hphiB, hcB, hnzB⟩ := topArg_spec hB hinjB
  set vA := topArg phi A hA
  set vB := topArg phi B hB
  have hcoeff_sum : (A * B).coeff (vA + vB) = A.coeff vA * B.coeff vB := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single vA]
    · rw [Finsupp.sum, Finset.sum_eq_single vB]
      · simp
      · intro wB hwB hne
        have hlt : phi wB < phi vB := by
          have hle := le_topVal phi hB hwB
          rw [← hphiB] at hle
          exact lt_of_le_of_ne hle (fun heq => hne (hinjB hwB hvB heq))
        have hne' : vA + wB ≠ vA + vB := fun h => by
          have := congrArg phi h; rw [hadd, hadd] at this; linarith
        simp [hne']
      · intro hnot; exact absurd hvB hnot
    · intro wA hwA hne
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro wB hwB
      have hltA : phi wA < phi vA := by
        have hle := le_topVal phi hA hwA
        rw [← hphiA] at hle
        exact lt_of_le_of_ne hle (fun heq => hne (hinjA hwA hvA heq))
      have hleB : phi wB ≤ phi vB := by rw [hphiB]; exact le_topVal phi hB hwB
      have hne' : wA + wB ≠ vA + vB := fun h => by
        have := congrArg phi h; rw [hadd, hadd] at this; linarith
      simp [hne']
    · intro hnot; exact absurd hvA hnot
  have hnzAB : (A * B).coeff (vA + vB) ≠ 0 := by
    rw [hcoeff_sum, ← hcA, ← hcB]; exact mul_ne_zero hnzA hnzB
  have hAB : A * B ≠ 0 := fun h => by rw [h] at hnzAB; simp at hnzAB
  have hval : topVal phi (A * B) hAB = topVal phi A hA + topVal phi B hB := by
    apply le_antisymm
    · obtain ⟨w, hw, ew⟩ := exists_topVal phi hAB
      rw [← ew]
      have hnz : (A * B).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hnz
      obtain ⟨wA, hwA, hwA'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Finsupp.sum] at hwA'
      obtain ⟨wB, hwB, hwB'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwA'
      have heq : wA + wB = w := by by_contra hne; simp [hne] at hwB'
      rw [← heq, hadd]
      exact add_le_add (le_topVal phi hA hwA) (le_topVal phi hB hwB)
    · rw [← hphiA, ← hphiB, ← hadd]
      exact le_topVal phi hAB (Finsupp.mem_support_iff.mpr hnzAB)
  obtain ⟨hvAB, hphiAB, hcAB, _⟩ := topArg_spec hAB hinjAB
  have harg : topArg phi (A * B) hAB = vA + vB :=
    hinjAB hvAB (Finsupp.mem_support_iff.mpr hnzAB) (by rw [hphiAB, hval, hadd, hphiA, hphiB])
  refine ⟨hAB, hval, harg, ?_⟩
  rw [hcAB, harg, hcoeff_sum, hcA, hcB]

/-- **Convex-hull width (diameter)** of `A ≠ 0` along ANY direction `φ`. -/
noncomputable def diam (phi : G → ℝ) (A : Lau G) (hA : A ≠ 0) : ℝ :=
  topVal phi A hA + topVal (fun v => -phi v) A hA

theorem diam_nonneg (phi : G → ℝ) {A : Lau G} (hA : A ≠ 0) : 0 ≤ diam phi A hA := by
  obtain ⟨v, hv, _⟩ := exists_topVal phi hA
  have h1 := le_topVal phi hA hv
  have h2 := le_topVal (fun u => -phi u) hA hv
  unfold diam; linarith

theorem diam_congr (phi : G → ℝ) {A A' : Lau G} (h : A = A') (hA : A ≠ 0) (hA' : A' ≠ 0) :
    diam phi A hA = diam phi A' hA' := by subst h; rfl

theorem diam_mul {phi : G → ℝ} (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {A B : Lau G} (hA : A ≠ 0) (hB : B ≠ 0)
    (hinjA : Set.InjOn phi A.coeff.support)
    (hinjB : Set.InjOn phi B.coeff.support)
    (hinjAB : Set.InjOn phi (A * B).coeff.support) :
    ∃ hAB : A * B ≠ 0, diam phi (A * B) hAB = diam phi A hA + diam phi B hB := by
  have hadd' : ∀ u v, -phi (u + v) = -phi u + -phi v := fun u v => by rw [hadd]; ring
  have hneg : ∀ {S : Set G}, Set.InjOn phi S → Set.InjOn (fun v => -phi v) S :=
    fun h u hu v hv e => h hu hv (neg_inj.mp e)
  obtain ⟨hAB, hval, _, _⟩ := topVal_mul_and_coeff hadd hA hB hinjA hinjB hinjAB
  obtain ⟨_, hval', _, _⟩ := topVal_mul_and_coeff hadd' hA hB (hneg hinjA) (hneg hinjB) (hneg hinjAB)
  exact ⟨hAB, by unfold diam; linarith⟩

/-- **Exact hyperbolic scaling of convex-hull width**: for ANY eigenfunctional `φ (T v) = λ · φ v`
(expanding OR contracting, positive OR negative), `diam φ (push T A) = |λ| * diam φ A`. -/
theorem diam_push_scale (T : G →+ G) (phi : G → ℝ) {lam : ℝ} (hscale : ∀ v, phi (T v) = lam * phi v)
    {A : Lau G} (hA : A ≠ 0) (hTA : push T A ≠ 0) (hinj : Set.InjOn T A.coeff.support) :
    diam phi (push T A) hTA = |lam| * diam phi A hA := by
  have htop : topVal phi (push T A) hTA = topVal (fun v => lam * phi v) A hA := by
    rw [topVal_push_shear T phi hA hTA hinj]; congr 1; ext v; exact hscale v
  have hbot : topVal (fun v => -phi v) (push T A) hTA = topVal (fun v => -(lam * phi v)) A hA := by
    rw [topVal_push_shear T (fun v => -phi v) hA hTA hinj]; congr 1; ext v; rw [hscale v]
  have hpos_scale : ∀ (c : ℝ), 0 ≤ c → ∀ (ψ : G → ℝ),
      topVal (fun v => c * ψ v) A hA = c * topVal ψ A hA := by
    intro c hc ψ
    apply le_antisymm
    · obtain ⟨v, hv, ev⟩ := exists_topVal (fun v => c * ψ v) hA
      rw [← ev]; exact mul_le_mul_of_nonneg_left (le_topVal ψ hA hv) hc
    · obtain ⟨v, hv, ev⟩ := exists_topVal ψ hA
      rw [← ev]; exact le_topVal (fun v => c * ψ v) hA hv
  unfold diam
  rw [htop, hbot]
  rcases le_total 0 lam with hlam | hlam
  · have h1 := hpos_scale lam hlam phi
    have h2 : topVal (fun v => -(lam * phi v)) A hA = lam * topVal (fun v => -phi v) A hA := by
      have : (fun v => -(lam * phi v)) = (fun v => lam * -phi v) := by ext v; ring
      rw [this]; exact hpos_scale lam hlam (fun v => -phi v)
    rw [h1, h2, abs_of_nonneg hlam]; ring
  · have hnl : 0 ≤ -lam := neg_nonneg.mpr hlam
    have h1 : topVal (fun v => lam * phi v) A hA = (-lam) * topVal (fun v => -phi v) A hA := by
      have : (fun v => lam * phi v) = (fun v => (-lam) * -phi v) := by ext v; ring
      rw [this]; exact hpos_scale (-lam) hnl (fun v => -phi v)
    have h2 : topVal (fun v => -(lam * phi v)) A hA = (-lam) * topVal phi A hA := by
      have : (fun v => -(lam * phi v)) = (fun v => (-lam) * phi v) := by ext v; ring
      rw [this]; exact hpos_scale (-lam) hnl phi
    rw [h1, h2, abs_of_nonpos hlam]; ring

theorem diam_eq_zero_iff_single {phi : G → ℝ} {A : Lau G} (hA : A ≠ 0)
    (hinj : Set.InjOn phi A.coeff.support) :
    diam phi A hA = 0 ↔ ∃ v : G, ∃ c : ℤ, c ≠ 0 ∧ A = AddMonoidAlgebra.single v c := by
  constructor
  · intro hd
    obtain ⟨v, hv, ev⟩ := exists_topVal phi hA
    have hconst : ∀ w ∈ A.coeff.support, w = v := by
      intro w hw
      have h1 := le_topVal phi hA hw
      have h2 := le_topVal (fun u => -phi u) hA hw
      have h3 : phi w = topVal phi A hA := by unfold diam at hd; linarith
      exact hinj hw hv (h3.trans ev.symm)
    refine ⟨v, A.coeff v, Finsupp.mem_support_iff.mp hv, ?_⟩
    ext w
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hw : w = v
    · subst hw; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hw]
      by_contra hnz
      exact hw (hconst w (Finsupp.mem_support_iff.mpr hnz))
  · rintro ⟨v, c, hc, rfl⟩
    have hmem : v ∈ (AddMonoidAlgebra.single v c : Lau G).coeff.support := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact hc
    have hsub : ∀ u ∈ (AddMonoidAlgebra.single v c : Lau G).coeff.support, u = v := by
      intro u hu
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hu
      by_contra hne; exact hu (Finsupp.single_eq_of_ne hne)
    have h1 : topVal phi (AddMonoidAlgebra.single v c) hA = phi v :=
      le_antisymm (Finset.sup'_le _ _ fun u hu => by rw [hsub u hu]) (le_topVal phi hA hmem)
    have h2 : topVal (fun u => -phi u) (AddMonoidAlgebra.single v c) hA = -phi v :=
      le_antisymm (Finset.sup'_le _ _ fun u hu => by rw [hsub u hu]) (le_topVal (fun u => -phi u) hA hmem)
    unfold diam; linarith

/-- **Unit-free, `T⁻¹`-free 3-term Mahler linearization** over ANY ring endomorphism `push T`
(on any domain `Lau G`, e.g. `G = Fin n → ℤ`). -/
theorem mahler_linear_three_term [NoZeroDivisors (Lau G)] (T : G →+ G)
    {f₀ f₁ f₂ P Q D A B f₀' f₂' : Lau G}
    (hF : f₀ * Q * push T Q + f₁ * P * push T Q + f₂ * P * push T P = 0)
    (hP : P = D * A) (hQ : push T Q = D * B)
    (hf₀ : f₀ = A * f₀') (hf₂ : f₂ = B * f₂')
    (hDAB : D * A * B ≠ 0) :
    f₀' * Q + f₁ * D + f₂' * push T A * push T D = 0 := by
  have hTP : push T P = push T D * push T A := by rw [hP, map_mul]
  have hfac : (D * A * B) * (f₀' * Q + f₁ * D + f₂' * push T A * push T D) = 0 := by
    calc (D * A * B) * (f₀' * Q + f₁ * D + f₂' * push T A * push T D)
        = (A * f₀') * Q * (D * B) + f₁ * (D * A) * (D * B) +
          (B * f₂') * (D * A) * (push T D * push T A) := by ring
      _ = f₀ * Q * push T Q + f₁ * P * push T Q + f₂ * P * push T P := by
          rw [← hf₀, ← hQ, ← hP, ← hf₂, ← hTP]
      _ = 0 := hF
  exact (mul_eq_zero.mp hfac).resolve_left hDAB

omit [AddCommGroup G] in
/-- **Exact 1D separated-set cardinality bound** (floor-bucket injection):
if every pair of distinct points in `S` has `δ ≤ |φ v - φ w|` (`0 < δ`) and `diam_φ(S) ≤ L`,
then `(S.card : ℝ) ≤ 1 + L / δ`. -/
theorem supp_card_le_of_spacing {S : Finset G} {phi : G → ℝ}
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
  let bucket : G → ℕ := fun v => Nat.floor ((phi v - phi v₀) / δ)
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
        have := Nat.floor_mono h1; rwa [Nat.floor_add_one hnonneg_v] at this
      omega
    · have hdiff : δ ≤ phi v - phi w := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
      have h1 : (phi w - phi v₀) / δ + 1 ≤ (phi v - phi v₀) / δ := by
        rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have hfl : bucket w + 1 ≤ bucket v := by
        have := Nat.floor_mono h1; rwa [Nat.floor_add_one hnonneg_w] at this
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

omit [AddCommGroup G] in
/-- **Constructive finite-sum Cauchy–Schwarz `L²` carrying-capacity bound in a separated tube**:
if `c ≤ wt₁(F)`, spacing `δ ≤ |φ v - φ w|` for `v ≠ w ∈ supp F`, and `diam_φ(F) ≤ L`, then
`c² / (1 + L / δ) ≤ ∑_{v ∈ supp F} (F.coeff v)²`. -/
theorem l2_capacity_of_tube {F : Lau G} {phi : G → ℝ} {c δ L : ℝ}
    (hc0 : 0 ≤ c) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hcap : c ≤ wt1 F)
    (hsep : ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, v ≠ w → δ ≤ |phi v - phi w|)
    (hdiam : ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, phi v - phi w ≤ L) :
    c ^ 2 / (1 + L / δ) ≤ ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) := by
  have hcs : (∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)|) ^ 2 ≤
      (F.coeff.support.card : ℝ) * ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq F.coeff.support
      (fun _ => (1 : ℝ)) (fun v => |(F.coeff v : ℝ)|)
    have hsq : ∑ v ∈ F.coeff.support, |(F.coeff v : ℝ)| ^ 2 =
        ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsq] using h
  have hsupp := supp_card_le_of_spacing hδ hL hsep hdiam
  have hsum0 : 0 ≤ ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 < 1 + L / δ := by positivity
  have hc2 : c ^ 2 ≤ (wt1 F) ^ 2 := by nlinarith
  have hmul : (F.coeff.support.card : ℝ) * ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) ≤
      (1 + L / δ) * ∑ v ∈ F.coeff.support, ((F.coeff v : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hsupp hsum0
  rw [div_le_iff₀ hS0]
  unfold wt1 at hc2
  linarith

/-- Character evaluation `Lau G →+* ℂ` for any additive character `χ : G → ℂ`. -/
noncomputable def evalChar (χ : G → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w) :
    Lau G →+* ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ G
    { toFun := fun v => χ (Multiplicative.toAdd v)
      map_one' := h0
      map_mul' := fun v w => hadd (Multiplicative.toAdd v) (Multiplicative.toAdd w) }

theorem evalChar_apply (χ : G → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w)
    (f : Lau G) :
    evalChar χ h0 hadd f = f.coeff.sum (fun v c => (c : ℂ) * χ v) := by
  let ψ : Lau G →ₐ[ℤ] ℂ := AddMonoidAlgebra.lift ℤ ℂ G
    { toFun := fun v => χ (Multiplicative.toAdd v)
      map_one' := h0
      map_mul' := fun v w => hadd (Multiplicative.toAdd v) (Multiplicative.toAdd w) }
  change ψ f = _
  simp only [ψ, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  rfl

theorem evalChar_push (T : G →+ G) (χ : G → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) (f : Lau G) :
    evalChar χ h0 hadd (push T f) = f.coeff.sum (fun v c => (c : ℂ) * χ (T v)) := by
  rw [evalChar_apply, push_coeff, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]

theorem evalChar_norm_le_wt1 (χ : G → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ v w, χ (v + w) = χ v * χ w) (hunit : ∀ v, ‖χ v‖ = 1) (f : Lau G) :
    ‖evalChar χ h0 hadd f‖ ≤ wt1 f := by
  rw [evalChar_apply, Finsupp.sum]
  refine (norm_sum_le _ _).trans ?_
  unfold wt1
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_mul, hunit v, mul_one, Complex.norm_intCast]

/-- **Non-unit finite-place coset identity** over ANY `AddCommGroup G` and endomorphism `T : G →+ G`. -/
theorem coset_char_kill {r : ℕ} (T : G →+ G) {A : Matrix (Fin r) (Fin r) (Lau G)}
    {S : Fin r → Lau G} {s : Lau G}
    (heig : ∀ a, ∑ b, A a b * push T (S b) = s * S a)
    (hevS : ∀ b, (S b).coeff.sum (fun _ c => (c : ℂ)) = 0)
    (χ : G → ℂ) (h0 : χ 0 = 1) (hadd : ∀ v w, χ (v + w) = χ v * χ w)
    (hχT : ∀ v, χ (T v) = 1) (a : Fin r) :
    evalChar χ h0 hadd s * evalChar χ h0 hadd (S a) = 0 := by
  have hmu : ∀ b, evalChar χ h0 hadd (push T (S b)) = 0 := fun b => by
    rw [evalChar_push, ← hevS b]
    exact Finsupp.sum_congr fun v _ => by simp [hχT v]
  have h := congrArg (evalChar χ h0 hadd) (heig a)
  rw [map_mul, map_sum] at h
  have hz : ∑ b : Fin r, evalChar χ h0 hadd (A a b * push T (S b)) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [map_mul, hmu b, mul_zero]
  rw [hz] at h
  exact h.symm

/-- **Real Laplace evaluation ring hom** `Lau G →+* ℝ` along ANY additive functional `φ : G → ℝ`. -/
noncomputable def lapEval (phi : G → ℝ) (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (t : ℝ) : Lau G →+* ℝ :=
  AddMonoidAlgebra.lift ℤ ℝ G
    { toFun := fun v => Real.exp (t * phi (Multiplicative.toAdd v))
      map_one' := by
        have h0 : phi 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
        simp [toAdd_one, h0]
      map_mul' := fun v w => by
        change Real.exp (t * phi (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [hadd, mul_add, Real.exp_add] }

theorem lapEval_apply (phi : G → ℝ) (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (t : ℝ) (f : Lau G) :
    lapEval phi hadd t f = f.coeff.sum (fun v c => (c : ℝ) * Real.exp (t * phi v)) := by
  have h0 : phi 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
  let ψ : Lau G →ₐ[ℤ] ℝ := AddMonoidAlgebra.lift ℤ ℝ G
    { toFun := fun v => Real.exp (t * phi (Multiplicative.toAdd v))
      map_one' := by simp [toAdd_one, h0]
      map_mul' := fun v w => by
        change Real.exp (t * phi (Multiplicative.toAdd v + Multiplicative.toAdd w)) = _
        rw [hadd, mul_add, Real.exp_add] }
  change ψ f = _
  simp only [ψ, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  rfl

theorem lapEval_push (T : G →+ G) (phi : G → ℝ) (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    {lam : ℝ} (hscale : ∀ v, phi (T v) = lam * phi v) (t : ℝ) (A : Lau G) :
    lapEval phi hadd t (push T A) = lapEval phi hadd (lam * t) A := by
  rw [lapEval_apply, lapEval_apply, push_coeff,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  refine Finsupp.sum_congr fun v _ => ?_
  rw [hscale v]; ring_nf

end GeneralLattice

/-! ## Part 2: Faltings/Galois-Skipping Matrix & Polynomial Certificates (all `d ≥ 1`, any field `K`) -/

section MatrixCertificates

variable {K : Type*} [Field K] {d : ℕ}

/-- **Two-witness Faltings/Galois-skipping full-matrix-algebra certificate** (all `d ≥ 1`, any
field `K`): given `F₁, F₂ ∈ D ≤ M_d(K)` where `F₁.charpoly` is irreducible over `K` and no
non-scalar element of `K[F₁]` commutes with `F₂`, we immediately get **`D = ⊤`** (e.g.
`D = M_{2g}(ℚ_p)` / `carrierRank = 0` for Abelian surfaces with zero Faltings or Galois
machinery!). -/
structure TwoWitnessFullAlgebraCert (K : Type*) [Field K] (d : ℕ)
    (D : Subalgebra K (Matrix (Fin d) (Fin d) K)) where
  F₁ : Matrix (Fin d) (Fin d) K
  F₂ : Matrix (Fin d) (Fin d) K
  hF₁ : F₁ ∈ D
  hF₂ : F₂ ∈ D
  irr : Irreducible F₁.charpoly
  no_nonscalar_comm : ∀ Z ∈ Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K)),
    Z * F₂ = F₂ * Z → ∃ c : K, Z = c • 1

theorem TwoWitnessFullAlgebraCert.eq_top {D : Subalgebra K (Matrix (Fin d) (Fin d) K)}
    (C : TwoWitnessFullAlgebraCert K d D) : D = ⊤ :=
  full_matrix_algebra_of_irreducible D C.hF₁ C.irr fun Z hZ hcomm =>
    C.no_nonscalar_comm Z hZ (hcomm C.F₂ C.hF₂)

/-- **Index-type-agnostic two-witness full-matrix-algebra theorem**: works for ANY finite index
type `ι` (e.g. `Index = Fin 2 ⊕ Fin 2` for Abelian surfaces `Four ℚ_[p]`, or `Fin g ⊕ Fin g`
for Abelian `g`-folds) via `Matrix.reindexAlgEquiv`. -/
theorem full_matrix_algebra_of_two_witnesses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Subalgebra K (Matrix ι ι K)) {F₁ F₂ : Matrix ι ι K}
    (hF₁ : F₁ ∈ D) (hF₂ : F₂ ∈ D) (irr : Irreducible F₁.charpoly)
    (no_nonscalar_comm : ∀ Z ∈ Algebra.adjoin K ({F₁} : Set (Matrix ι ι K)),
      Z * F₂ = F₂ * Z → ∃ c : K, Z = c • 1) :
    D = ⊤ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : Matrix ι ι K ≃ₐ[K] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K :=
    Matrix.reindexAlgEquiv K K e
  let D' : Subalgebra K (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K) :=
    D.map E.toAlgHom
  have hF₁' : E F₁ ∈ D' := ⟨F₁, hF₁, rfl⟩
  have hF₂' : E F₂ ∈ D' := ⟨F₂, hF₂, rfl⟩
  have hirr' : Irreducible (E F₁).charpoly := by
    have hcp : (E F₁).charpoly = F₁.charpoly := Matrix.charpoly_reindex e F₁
    rwa [hcp]
  have htop' : D' = ⊤ := by
    refine (TwoWitnessFullAlgebraCert.mk (E F₁) (E F₂) hF₁' hF₂' hirr' ?_).eq_top
    intro Z' hZ' hcomm'
    have hmem : E.symm Z' ∈ Algebra.adjoin K ({F₁} : Set (Matrix ι ι K)) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hZ' ⊢
      obtain ⟨p, rfl⟩ := hZ'
      refine ⟨p, ?_⟩
      have h := Polynomial.aeval_algHom_apply E.symm.toAlgHom (E F₁) p
      simpa using h
    have hcomm : E.symm Z' * F₂ = F₂ * E.symm Z' := by
      apply E.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact hcomm'
    obtain ⟨c, hc⟩ := no_nonscalar_comm (E.symm Z') hmem hcomm
    refine ⟨c, ?_⟩
    have := congrArg E hc
    simpa only [AlgEquiv.apply_symm_apply, map_smul, map_one] using this
  rw [eq_top_iff]
  intro X _
  have hEX : E X ∈ D' := by rw [htop']; trivial
  obtain ⟨Y, hY, hEq⟩ := hEX
  exact E.injective hEq ▸ hY

/-- **Pure-charpoly disjoint-fields full-matrix-algebra theorem** (zero commutation check needed!):
for ANY finite index type `ι` and ANY field `K`, if `F₁, F₂ ∈ D ≤ Matrix ι ι K` BOTH have
irreducible characteristic polynomials over `K`, and their subalgebras `K[F₁]` and `K[F₂]`
intersect only in scalars (`∀ Z ∈ K[F₁], Z ∈ K[F₂] → ∃ c : K, Z = c • 1`), then **`D = ⊤`**.
(By `RootArithmetic.centralizer_eq_aeval`, any `Z` commuting with `F₂` automatically lies in
`K[F₂]`!) -/
theorem full_matrix_algebra_of_disjoint_fields {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Subalgebra K (Matrix ι ι K)) {F₁ F₂ : Matrix ι ι K}
    (hF₁ : F₁ ∈ D) (hF₂ : F₂ ∈ D)
    (irr₁ : Irreducible F₁.charpoly) (irr₂ : Irreducible F₂.charpoly)
    (hdisj : ∀ Z ∈ Algebra.adjoin K ({F₁} : Set (Matrix ι ι K)),
      Z ∈ Algebra.adjoin K ({F₂} : Set (Matrix ι ι K)) → ∃ c : K, Z = c • 1) :
    D = ⊤ := by
  refine full_matrix_algebra_of_two_witnesses D hF₁ hF₂ irr₁ fun Z hZ₁ hcomm => ?_
  have hZ₂ : Z ∈ Algebra.adjoin K ({F₂} : Set (Matrix ι ι K)) := by
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let E : Matrix ι ι K ≃ₐ[K] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K :=
      Matrix.reindexAlgEquiv K K e
    have hirr₂' : Irreducible (E F₂).charpoly := by
      have hcp : (E F₂).charpoly = F₂.charpoly := Matrix.charpoly_reindex e F₂
      rwa [hcp]
    have hcomm' : E F₂ * E Z = E Z * E F₂ := by
      rw [← map_mul, ← map_mul, hcomm]
    obtain ⟨p, hp⟩ := centralizer_eq_aeval (E F₂) hirr₂' hcomm'
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨p, ?_⟩
    apply E.injective
    have h := Polynomial.aeval_algHom_apply E.toAlgHom F₂ p
    exact h.symm.trans hp.symm
  exact hdisj Z hZ₁ hZ₂

theorem adjoin_finrank_eq_of_irred_charpoly {d : ℕ} (hd : 0 < d) (F₁ : Matrix (Fin d) (Fin d) K)
    (irr : Irreducible F₁.charpoly) :
    Module.finrank K (Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K))) = d := by
  classical
  set A := Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K)) with hA
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hA_mem : ∀ X ∈ A, ∃ p : K[X], aeval F₁ p = X := fun X hX => by
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at hX
    exact hX
  have hdeg : F₁.charpoly.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmin_eq : minpoly K F₁ = F₁.charpoly := by
    have hdvd : minpoly K F₁ ∣ F₁.charpoly := Matrix.minpoly_dvd_charpoly F₁
    have hne : ¬ IsUnit (minpoly K F₁) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos : 0 < (minpoly K F₁).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral F₁)
      omega
    obtain ⟨c, hc⟩ := hdvd
    rcases irr.isUnit_or_isUnit hc with h1 | h2
    · exact absurd h1 hne
    · have hmc : (minpoly K F₁).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral F₁)
      have hcp : F₁.charpoly.Monic := Matrix.charpoly_monic F₁
      obtain ⟨u, _, rfl⟩ := Polynomial.isUnit_iff.mp h2
      have hlead := congrArg Polynomial.leadingCoeff hc
      rw [hcp.leadingCoeff, Polynomial.leadingCoeff_mul, hmc.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at hlead
      rw [← hlead, map_one, mul_one] at hc
      exact hc.symm
  let φ : Polynomial.degreeLT K d →ₗ[K] A :=
    { toFun := fun g => ⟨aeval F₁ (g : K[X]), by
        rw [hA, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩⟩
      map_add' := fun g h => by ext; simp
      map_smul' := fun c g => by ext; simp }
  have hbij : Function.Bijective φ := by
    constructor
    · intro g₁ g₂ h
      apply Subtype.ext
      by_contra hne
      have hsub : (g₁ : K[X]) - g₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_lt : ((g₁ : K[X]) - g₂).degree < d :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.mem_degreeLT.mp g₁.2) (Polynomial.mem_degreeLT.mp g₂.2))
      have hdvd : minpoly K F₁ ∣ (g₁ : K[X]) - g₂ := by
        apply minpoly.dvd
        have hval : aeval F₁ (g₁ : K[X]) = aeval F₁ (g₂ : K[X]) := congrArg Subtype.val h
        rw [map_sub, hval, sub_self]
      rw [hmin_eq] at hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hsub
      have hlt : ((g₁ : K[X]) - g₂).natDegree < d := by
        rw [Polynomial.degree_eq_natDegree hsub] at hdeg_lt; exact_mod_cast hdeg_lt
      omega
    · rintro ⟨Z, hZ⟩
      obtain ⟨p, rfl⟩ := hA_mem Z hZ
      let r := p %ₘ F₁.charpoly
      have hrdeg : r ∈ Polynomial.degreeLT K d := by
        rw [Polynomial.mem_degreeLT, ← hdeg,
          ← Polynomial.degree_eq_natDegree (Matrix.charpoly_monic F₁).ne_zero]
        exact Polynomial.degree_modByMonic_lt p (Matrix.charpoly_monic F₁)
      refine ⟨⟨r, hrdeg⟩, Subtype.ext ?_⟩
      show aeval F₁ r = aeval F₁ p
      have hdiv := Polynomial.modByMonic_add_div p F₁.charpoly
      conv_rhs => rw [← hdiv]
      rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, (Polynomial.degreeLTEquiv K d).finrank_eq]
  simp

/-- **Prime-degree full-matrix-algebra theorem** (any prime `d`, any field `K`, e.g. `d = 2, 3, 5`):
if `F₁, F₂ ∈ D ≤ M_d(K)` with `Irreducible F₁.charpoly` and `F₁ * F₂ ≠ F₂ * F₁`, then **`D = ⊤`**!
(Because the centralizer of `F₂` inside the prime-degree field `K[F₁]` is a proper `K`-subalgebra,
hence equals `K · 1`.) -/
theorem full_matrix_algebra_of_prime_deg (D : Subalgebra K (Matrix (Fin d) (Fin d) K))
    (hd : Nat.Prime d) {F₁ F₂ : Matrix (Fin d) (Fin d) K}
    (hF₁ : F₁ ∈ D) (hF₂ : F₂ ∈ D) (irr : Irreducible F₁.charpoly)
    (hnc : F₁ * F₂ ≠ F₂ * F₁) :
    D = ⊤ := by
  classical
  refine (TwoWitnessFullAlgebraCert.mk F₁ F₂ hF₁ hF₂ irr ?_).eq_top
  -- Let A = K[F₁] and C = {Z ∈ A | Z * F₂ = F₂ * Z}; C is a proper K-subalgebra of the field A
  set A := Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K)) with hA
  let C : Subalgebra K (Matrix (Fin d) (Fin d) K) :=
    { carrier := {Z | Z ∈ A ∧ Z * F₂ = F₂ * Z}
      mul_mem' := fun {x y} hx hy => ⟨A.mul_mem hx.1 hy.1, by
        rw [mul_assoc, hy.2, ← mul_assoc, hx.2, mul_assoc]⟩
      one_mem' := ⟨A.one_mem, by rw [one_mul, mul_one]⟩
      add_mem' := fun {x y} hx hy => ⟨A.add_mem hx.1 hy.1, by
        rw [add_mul, mul_add, hx.2, hy.2]⟩
      zero_mem' := ⟨A.zero_mem, by rw [zero_mul, mul_zero]⟩
      algebraMap_mem' := fun c => ⟨A.algebraMap_mem c, by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul, mul_one]⟩ }
  have hA_mem : ∀ X ∈ A, ∃ p : K[X], aeval F₁ p = X := fun X hX => by
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at hX
    exact hX
  -- Every nonzero element of A is invertible in A (via Bezout with irreducible F₁.charpoly)
  have hA_inv : ∀ Z ∈ A, Z ≠ 0 → ∃ W ∈ A, Z * W = 1 := by
    intro Z hZ hZ0
    obtain ⟨p, hp⟩ := hA_mem Z hZ
    have hndvd : ¬ F₁.charpoly ∣ p := by
      intro hdvd
      obtain ⟨r, rfl⟩ := hdvd
      apply hZ0
      rw [← hp, map_mul, Matrix.aeval_self_charpoly, zero_mul]
    obtain ⟨a, b, hab⟩ := irr.coprime_iff_not_dvd.mpr hndvd
    refine ⟨aeval F₁ b, ?_, ?_⟩
    · rw [hA, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨b, rfl⟩
    · have h := congrArg (aeval F₁) hab
      rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, zero_add] at h
      rw [← hp, ← map_mul, mul_comm p b, map_mul, h]
  -- Every nonzero element of C has its inverse in C too!
  have hC_inv : ∀ Z ∈ C, Z ≠ 0 → ∃ W ∈ C, Z * W = 1 := by
    intro Z hZ hZ0
    obtain ⟨W, hWA, hZW⟩ := hA_inv Z hZ.1 hZ0
    have hWZ : W * Z = 1 := by
      have hcomm_A : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X := by
        intro X hX Y hY
        obtain ⟨p, rfl⟩ := hA_mem X hX
        obtain ⟨q, rfl⟩ := hA_mem Y hY
        rw [← map_mul, mul_comm, map_mul]
      rw [hcomm_A W hWA Z hZ.1, hZW]
    refine ⟨W, ⟨hWA, ?_⟩, hZW⟩
    calc W * F₂ = W * (F₂ * (Z * W)) := by rw [hZW, mul_one]
      _ = W * ((Z * F₂) * W) := by rw [← mul_assoc F₂ Z W, ← hZ.2]
      _ = (W * Z) * (F₂ * W) := by simp only [mul_assoc]
      _ = F₂ * W := by rw [hWZ, one_mul]
  have hrankA : Module.finrank K A = d := adjoin_finrank_eq_of_irred_charpoly hd.pos F₁ irr
  -- C is a proper subalgebra of A, and C is a field, so finrank K C divides finrank K A = d
  have hCleA : C.toSubmodule ≤ A.toSubmodule := fun _ hx => hx.1
  have hC_lt : Module.finrank K C < d := by
    have hle : Module.finrank K C ≤ d :=
      (Submodule.finrank_mono hCleA).trans_eq hrankA
    refine lt_of_le_of_ne hle fun heq => hnc ?_
    have htop : C.toSubmodule = A.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hCleA (heq.trans hrankA.symm)
    have hF₁C : F₁ ∈ C := by
      have hF₁A : F₁ ∈ A.toSubmodule := Algebra.subset_adjoin (Set.mem_singleton F₁)
      rw [← htop] at hF₁A
      exact hF₁A
    exact hF₁C.2
  -- C is a division ring (field), and A is a C-vector space, so finrank K C ∣ finrank K A = d
  have hC_div : Module.finrank K C ∣ d := by
    -- Build Field instance on C from hC_inv + commutativity of A
    have hcommC : ∀ x y : C, x * y = y * x := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      apply Subtype.ext
      obtain ⟨p, rfl⟩ := hA_mem x hx.1
      obtain ⟨q, rfl⟩ := hA_mem y hy.1
      change aeval F₁ p * aeval F₁ q = aeval F₁ q * aeval F₁ p
      rw [← map_mul, mul_comm, map_mul]
    let _ : CommRing C := { (inferInstance : Ring C) with mul_comm := hcommC }
    have hNontrivC : Nontrivial C := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h10 : (1 : Matrix (Fin d) (Fin d) K) = 0 := congrArg Subtype.val h
      have hdpos : 0 < d := hd.pos
      have h00 := congrFun (congrFun h10 ⟨0, hdpos⟩) ⟨0, hdpos⟩
      simp at h00
    let _ : Field C :=
      { (inferInstance : CommRing C) with
        exists_pair_ne := exists_pair_ne C
        inv := fun x => if hx : x = 0 then 0 else
          ⟨Classical.choose (hC_inv x.1 x.2 (fun h => hx (Subtype.ext h))),
            (Classical.choose_spec (hC_inv x.1 x.2 (fun h => hx (Subtype.ext h)))).1⟩
        mul_inv_cancel := fun x hx => by
          simp only [dif_neg hx]
          have hspec := Classical.choose_spec (hC_inv x.1 x.2 (fun h => hx (Subtype.ext h)))
          apply Subtype.ext
          exact hspec.2
        inv_zero := by simp
        nnqsmul := _
        qsmul := _ }
    let _ : Module C A :=
      { smul := fun c a => ⟨c.1 * a.1, A.mul_mem c.2.1 a.2⟩
        one_smul := fun a => Subtype.ext (one_mul a.1)
        mul_smul := fun c₁ c₂ a => Subtype.ext (mul_assoc c₁.1 c₂.1 a.1)
        smul_zero := fun c => Subtype.ext (mul_zero c.1)
        smul_add := fun c a₁ a₂ => Subtype.ext (mul_add c.1 a₁.1 a₂.1)
        add_smul := fun c₁ c₂ a => Subtype.ext (add_mul c₁.1 c₂.1 a.1)
        zero_smul := fun a => Subtype.ext (zero_mul a.1) }
    have _ : IsScalarTower K C A :=
      { smul_assoc := fun k c a => Subtype.ext (smul_mul_assoc k c.1 a.1) }
    have hmul := Module.finrank_mul_finrank K C A
    rw [hrankA] at hmul
    exact ⟨Module.finrank C A, hmul.symm⟩
  -- Since d is prime and finrank K C < d and finrank K C ∣ d, finrank K C = 1!
  have hrankC1 : Module.finrank K C = 1 := by
    rcases hd.eq_one_or_self_of_dvd _ hC_div with h1 | hd'
    · exact h1
    · omega
  -- Therefore every Z ∈ C is a scalar multiple of 1!
  intro Z hZA hZF₂
  have hZC : Z ∈ C := ⟨hZA, hZF₂⟩
  have h1C : (1 : Matrix (Fin d) (Fin d) K) ∈ C := C.one_mem
  have h1ne : (⟨1, h1C⟩ : C) ≠ 0 := by
    intro h
    have h10 : (1 : Matrix (Fin d) (Fin d) K) = 0 := congrArg Subtype.val h
    have hdpos : 0 < d := hd.pos
    have h00 := congrFun (congrFun h10 ⟨0, hdpos⟩) ⟨0, hdpos⟩
    simp at h00
  have hspan : Submodule.span K ({⟨1, h1C⟩} : Set C) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton h1ne, hrankC1]
  have hmem : (⟨Z, hZC⟩ : C) ∈ Submodule.span K ({⟨1, h1C⟩} : Set C) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Irreducible witness + rank-one element (`d ≥ 1`, any field `K`)**:
if `D ≤ Matrix ι ι K` contains ANY element `F₁` with irreducible characteristic polynomial over `K`
AND ANY nonzero rank-one matrix `vecMulVec w φ` (`w ≠ 0`, `φ ≠ 0`, e.g. from a toric inertia
transvection `ρ(σ) - 1` at a semistable place `q ≠ p`), then **`D = ⊤`** (zero commutation check,
zero disjoint-fields check!). -/
private theorem full_matrix_algebra_of_irred_and_rank_one_fin {d : ℕ} (hd : 0 < d)
    (D : Subalgebra K (Matrix (Fin d) (Fin d) K)) {F₁ : Matrix (Fin d) (Fin d) K}
    {w φ : Fin d → K} (hF₁ : F₁ ∈ D) (irr : Irreducible F₁.charpoly)
    (hN : Matrix.vecMulVec w φ ∈ D) (hw : w ≠ 0) (hφ : φ ≠ 0) :
    D = ⊤ := by
  classical
  set A := Algebra.adjoin K ({F₁} : Set (Matrix (Fin d) (Fin d) K)) with hA
  have hA_le : A ≤ D := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hF₁)
  have hA_mem : ∀ X ∈ A, ∃ p : K[X], aeval F₁ p = X := fun X hX => by
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at hX
    exact hX
  have hA_inv : ∀ Z ∈ A, Z ≠ 0 → ∃ W ∈ A, Z * W = 1 ∧ W * Z = 1 := by
    intro Z hZ hZ0
    obtain ⟨p, hp⟩ := hA_mem Z hZ
    have hndvd : ¬ F₁.charpoly ∣ p := by
      intro hdvd
      obtain ⟨r, rfl⟩ := hdvd
      apply hZ0
      rw [← hp, map_mul, Matrix.aeval_self_charpoly, zero_mul]
    obtain ⟨a, b, hab⟩ := irr.coprime_iff_not_dvd.mpr hndvd
    have hbA : aeval F₁ b ∈ A := by
      rw [hA, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨b, rfl⟩
    have h := congrArg (aeval F₁) hab
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, zero_add] at h
    refine ⟨aeval F₁ b, hbA, ?_, ?_⟩
    · rw [← hp, ← map_mul, mul_comm p b, map_mul, h]
    · rw [← hp, h]
  have hrankA : Module.finrank K A = d := adjoin_finrank_eq_of_irred_charpoly hd F₁ irr
  let L : A →ₗ[K] (Fin d → K) :=
    { toFun := fun Z => Matrix.mulVec Z.1 w
      map_add' := fun X Y => Matrix.add_mulVec X.1 Y.1 w
      map_smul' := fun c X => Matrix.smul_mulVec c X.1 w }
  have hL_inj : Function.Injective L := by
    intro X Y hxy
    have hz : Matrix.mulVec (X - Y).1 w = 0 := by
      change Matrix.mulVec (X.1 - Y.1) w = 0
      rw [Matrix.sub_mulVec, sub_eq_zero]
      exact hxy
    by_contra hne
    have hne' : (X - Y).1 ≠ 0 := fun h => hne (sub_eq_zero.mp (Subtype.ext h))
    obtain ⟨W, _, _, hWZ⟩ := hA_inv (X - Y).1 (X - Y).2 hne'
    have hw0 : w = 0 := by
      calc w = Matrix.mulVec (1 : Matrix (Fin d) (Fin d) K) w := (Matrix.one_mulVec w).symm
        _ = Matrix.mulVec (W * (X - Y).1) w := by rw [hWZ]
        _ = Matrix.mulVec W (Matrix.mulVec (X - Y).1 w) := (Matrix.mulVec_mulVec w W (X - Y).1).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    exact hw hw0
  have hL_surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [← (LinearEquiv.ofInjective L hL_inj).finrank_eq, hrankA, Module.finrank_fin_fun]
  let R : A →ₗ[K] (Fin d → K) :=
    { toFun := fun Z => Matrix.vecMul φ Z.1
      map_add' := fun X Y => Matrix.vecMul_add X.1 Y.1 φ
      map_smul' := fun c X => Matrix.vecMul_smul φ c X.1 }
  have hR_inj : Function.Injective R := by
    intro X Y hxy
    have hz : Matrix.vecMul φ (X - Y).1 = 0 := by
      change Matrix.vecMul φ (X.1 - Y.1) = 0
      rw [Matrix.vecMul_sub, sub_eq_zero]
      exact hxy
    by_contra hne
    have hne' : (X - Y).1 ≠ 0 := fun h => hne (sub_eq_zero.mp (Subtype.ext h))
    obtain ⟨W, _, hZW, _⟩ := hA_inv (X - Y).1 (X - Y).2 hne'
    have hφ0 : φ = 0 := by
      calc φ = Matrix.vecMul φ (1 : Matrix (Fin d) (Fin d) K) := (Matrix.vecMul_one φ).symm
        _ = Matrix.vecMul φ ((X - Y).1 * W) := by rw [hZW]
        _ = Matrix.vecMul (Matrix.vecMul φ (X - Y).1) W := (Matrix.vecMul_vecMul φ (X - Y).1 W).symm
        _ = 0 := by rw [hz, Matrix.zero_vecMul]
    exact hφ hφ0
  have hR_surj : Function.Surjective R := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [← (LinearEquiv.ofInjective R hR_inj).finrank_eq, hrankA, Module.finrank_fin_fun]
  have hvmv : ∀ x y : Fin d → K, Matrix.vecMulVec x y ∈ D := by
    intro x y
    obtain ⟨A₁, hA₁⟩ := hL_surj x
    obtain ⟨A₂, hA₂⟩ := hR_surj y
    have hprod : A₁.1 * Matrix.vecMulVec w φ * A₂.1 = Matrix.vecMulVec x y := by
      rw [← hA₁, ← hA₂]
      ext i j
      simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [← hprod]
    exact D.mul_mem (D.mul_mem (hA_le A₁.2) hN) (hA_le A₂.2)
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem D.toSubmodule fun i _ => Submodule.sum_mem D.toSubmodule fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.single_eq_single_vecMulVec_single]
  exact D.smul_mem (hvmv _ _) (M i j)

theorem full_matrix_algebra_of_irred_and_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (D : Subalgebra K (Matrix ι ι K)) {F₁ : Matrix ι ι K} {w φ : ι → K}
    (hF₁ : F₁ ∈ D) (irr : Irreducible F₁.charpoly)
    (hN : Matrix.vecMulVec w φ ∈ D) (hw : w ≠ 0) (hφ : φ ≠ 0) :
    D = ⊤ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let E : Matrix ι ι K ≃ₐ[K] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K :=
    Matrix.reindexAlgEquiv K K e
  let D' : Subalgebra K (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K) :=
    D.map E.toAlgHom
  have hF₁' : E F₁ ∈ D' := ⟨F₁, hF₁, rfl⟩
  have hirr' : Irreducible (E F₁).charpoly := by
    have hcp : (E F₁).charpoly = F₁.charpoly := Matrix.charpoly_reindex e F₁
    rwa [hcp]
  have hvmv' : E (Matrix.vecMulVec w φ) =
      Matrix.vecMulVec (fun i => w (e.symm i)) (fun j => φ (e.symm j)) := by
    ext i j
    simp [E, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vecMulVec_apply]
  have hN' : Matrix.vecMulVec (fun i => w (e.symm i)) (fun j => φ (e.symm j)) ∈ D' :=
    hvmv' ▸ ⟨Matrix.vecMulVec w φ, hN, rfl⟩
  have hw' : (fun i => w (e.symm i)) ≠ 0 := fun h =>
    hw (funext fun i => by simpa using congrFun h (e i))
  have hφ' : (fun j => φ (e.symm j)) ≠ 0 := fun h =>
    hφ (funext fun j => by simpa using congrFun h (e j))
  have htop' : D' = ⊤ :=
    full_matrix_algebra_of_irred_and_rank_one_fin Fintype.card_pos D' hF₁' hirr' hN' hw' hφ'
  rw [eq_top_iff]
  intro X _
  have hEX : E X ∈ D' := by rw [htop']; trivial
  obtain ⟨Y, hY, hEq⟩ := hEX
  exact E.injective hEq ▸ hY

/-- **Dominant-factor acceptance certificate** (Pisot-free: covers Pisot, Salem, and general
Perron factors uniformly for irrationality and Plücker exponent pinning). -/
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

end MatrixCertificates

end Foundations.LinearAlgebra.SupportGeometry

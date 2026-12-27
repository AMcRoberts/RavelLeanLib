/- Ravel Project, various models
**Exact Raynaud–Weil balance `2 * d_∞ = (16 - r) * [F : ℚ]` and tower height boundedness**
(Piece 2.3).

1. `prod_prime_absNorm_pow_eq`: for every rational prime `ℓ`, the primes `w ∣ ℓ` of `𝓞 F` with
   their multiplicities `e_w` in `(ℓ)` satisfy `∏ w, (absNorm w) ^ e_w = ℓ ^ [F : ℚ]`.
2. `weil_balance_of_prod` (abstract form), `raynaud_weil_balance_eq` (and its `ℤ_p` form
   `raynaud_weil_balance_eq_int`): Weil purity `‖φ (χ w)‖ ^ 2 = (absNorm w) ^ h` at all `w ∣ ℓ`,
   together with the reciprocity identity `∏ w, (χ w) ^ (m * e_w) = ζ * ℓ ^ (m * d_∞)` with
   `‖φ ζ‖ = 1`, forces `ℓ ^ (2 m d_∞) = ℓ ^ (m h [F : ℚ])`, hence `2 * d_∞ = h * [F : ℚ]`.
   `raynaud_weil_balance_tower` specializes to `h = 16 - r = rank T_p(G_m)`, and
   `raynaud_weil_balance_frobenius` derives the purity input from Frobenius endomorphisms via
   `det_restrict_pi4_norm_sq_eq_pow`.
3. `global_formal_tower_height_bounded_of_weil_reciprocity` and
   `kernel_towerHeight_bounded_of_weil_reciprocity`: the balance feeds
   `global_formal_tower_height_stabilizes` / `kernel_towerHeight_stabilizes`, so the cumulative
   `towerHeight` is constant beyond the stabilization depth and uniformly bounded on all of `ℕ`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralRaynaudTate
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
open IsDedekindDomain HeightOneSpectrum NumberField

section PrimeNormFactorization
variable {F : Type*} [Field F] [NumberField F]

/-- **Prime norm factorization of a rational prime `ℓ`**:
`∏ w ∣ ℓ, (Ideal.absNorm w) ^ e_w = ℓ ^ [F : ℚ]`, with `e_w` the multiplicity of `w` in `(ℓ)`. -/
theorem prod_prime_absNorm_pow_eq {l : ℕ} (hl : l.Prime) :
    let S := formalPrimesOver (F := F) l
    let e := formalPrimeMultiplicity (F := F) l
    (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ S) ∧
    (∀ w : HeightOneSpectrum (𝓞 F), Ideal.span {(l : w.adicCompletionIntegers F)} =
        IsLocalRing.maximalIdeal (w.adicCompletionIntegers F) ^ e w ∧
      Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ^ e w ∧
      ¬ Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ^ (e w + 1)) ∧
    ∏ w ∈ S, Ideal.absNorm w.asIdeal ^ e w = l ^ Module.finrank ℚ F := by
  have hprod := prod_formalPrimesOver_quot_card (F := F) hl
  have he (w : HeightOneSpectrum (𝓞 F)) := adicInt_span_nat_eq_pow w hl.ne_zero
  refine ⟨fun w => (mem_formalPrimesOver hl w).symm, he, ?_⟩
  rw [← hprod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [(he w).1, adicInt_quot_pow_card]

end PrimeNormFactorization

section WeilBalance

/-- **Abstract Weil balance.** If `∏ N_w ^ e_w = ℓ ^ n`, the values `χ w` are pure of weight
`h` (`‖φ (χ w)‖ ^ 2 = N_w ^ h`) and `∏ χ_w ^ (m e_w) = ζ ℓ ^ (m d)` with `‖φ ζ‖ = 1`, then
`ℓ ^ (2 m d) = ℓ ^ (m h n)` and `2 d = h n`. -/
theorem weil_balance_of_prod {R Λ : Type*} [CommRing R] (φ : R →+* ℂ) (S : Finset Λ)
    (N e : Λ → ℕ) {l n : ℕ} (hl : 1 < l) (hprod : ∏ w ∈ S, N w ^ e w = l ^ n)
    {m h d_inf : ℕ} (hm : 1 ≤ m) (χ : Λ → R) (ζ : R) (hζ : ‖φ ζ‖ = 1)
    (hpure : ∀ w ∈ S, ‖φ (χ w)‖ ^ 2 = (N w : ℝ) ^ h)
    (hrec : ∏ w ∈ S, χ w ^ (m * e w) = ζ * (l : R) ^ (m * d_inf)) :
    (l : ℝ) ^ (2 * m * d_inf) = (l : ℝ) ^ (m * h * n) ∧ 2 * d_inf = h * n := by
  have hL : ‖φ (∏ w ∈ S, χ w ^ (m * e w))‖ ^ 2 = (l : ℝ) ^ (m * h * n) := by
    rw [map_prod, norm_prod, ← Finset.prod_pow]
    calc ∏ w ∈ S, ‖φ (χ w ^ (m * e w))‖ ^ 2
        = ∏ w ∈ S, ((N w : ℝ) ^ e w) ^ (m * h) := Finset.prod_congr rfl fun w hw => by
          rw [map_pow, norm_pow, ← pow_mul, mul_comm (m * e w) 2, pow_mul, hpure w hw,
            ← pow_mul, ← pow_mul]
          ring_nf
      _ = (((∏ w ∈ S, N w ^ e w : ℕ)) : ℝ) ^ (m * h) := by
          rw [Finset.prod_pow]; push_cast; rfl
      _ = (l : ℝ) ^ (m * h * n) := by
          rw [hprod]; push_cast; rw [← pow_mul]; ring_nf
  have hR : ‖φ (ζ * (l : R) ^ (m * d_inf))‖ ^ 2 = (l : ℝ) ^ (2 * m * d_inf) := by
    rw [map_mul, norm_mul, hζ, one_mul, map_pow, norm_pow, map_natCast, Complex.norm_natCast,
      ← pow_mul]
    ring_nf
  have heq : (l : ℝ) ^ (2 * m * d_inf) = (l : ℝ) ^ (m * h * n) := by
    rw [← hR, ← hrec, hL]
  refine ⟨heq, ?_⟩
  have hnat : 2 * m * d_inf = m * h * n := by
    apply Nat.pow_right_injective hl
    exact_mod_cast heq
  have hm0 : 0 < m := hm
  apply Nat.eq_of_mul_eq_mul_left hm0
  calc m * (2 * d_inf) = 2 * m * d_inf := by ring
    _ = m * h * n := hnat
    _ = m * (h * n) := by ring

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- **Exact Raynaud–Weil balance at a rational prime `ℓ`.** With the primes `w ∣ ℓ` and their
multiplicities `e_w` from `prod_prime_absNorm_pow_eq`, Weil purity of weight `h` of the local
Frobenius determinants `χ w ∈ ℚ_p` and the reciprocity identity at `ℓ ^ m` give
`ℓ ^ (2 m d_∞) = ℓ ^ (m h [F : ℚ])` and hence `2 * d_∞ = h * [F : ℚ]`. -/
theorem raynaud_weil_balance_eq {l : ℕ} (hl : l.Prime) (φ : ℚ_[p] →+* ℂ) :
    let S := formalPrimesOver (F := F) l
    let e := formalPrimeMultiplicity (F := F) l
    (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ S) ∧
    ∏ w ∈ S, Ideal.absNorm w.asIdeal ^ e w = l ^ Module.finrank ℚ F ∧
    ∀ (m h d_inf : ℕ) (χ : HeightOneSpectrum (𝓞 F) → ℚ_[p]) (ζ : ℚ_[p]), 1 ≤ m →
      ‖φ ζ‖ = 1 →
      (∀ w ∈ S, ‖φ (χ w)‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ h) →
      ∏ w ∈ S, χ w ^ (m * e w) = ζ * (l : ℚ_[p]) ^ (m * d_inf) →
      (l : ℝ) ^ (2 * m * d_inf) = (l : ℝ) ^ (m * h * Module.finrank ℚ F) ∧
        2 * d_inf = h * Module.finrank ℚ F := by
  obtain ⟨hS, -, hprod⟩ := prod_prime_absNorm_pow_eq (F := F) hl
  let S := formalPrimesOver (F := F) l
  let e := formalPrimeMultiplicity (F := F) l
  exact ⟨hS, hprod, fun m h d_inf χ ζ hm hζ hpure hrec =>
    weil_balance_of_prod φ S (fun w => Ideal.absNorm w.asIdeal) e hl.one_lt hprod hm χ ζ hζ
      hpure hrec⟩

/-- **`ℤ_p` form of the Raynaud–Weil balance**: integral Frobenius determinants `χ w ∈ ℤ_p`,
read in `ℂ` through `φ ∘ algebraMap ℤ_p ℚ_p`. -/
theorem raynaud_weil_balance_eq_int {l : ℕ} (hl : l.Prime) (φ : ℚ_[p] →+* ℂ) :
    let S := formalPrimesOver (F := F) l
    let e := formalPrimeMultiplicity (F := F) l
    (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ S) ∧
    ∏ w ∈ S, Ideal.absNorm w.asIdeal ^ e w = l ^ Module.finrank ℚ F ∧
    ∀ (m h d_inf : ℕ) (χ : HeightOneSpectrum (𝓞 F) → ℤ_[p]) (ζ : ℤ_[p]), 1 ≤ m →
      ‖φ (algebraMap ℤ_[p] ℚ_[p] ζ)‖ = 1 →
      (∀ w ∈ S, ‖φ (algebraMap ℤ_[p] ℚ_[p] (χ w))‖ ^ 2 =
        (Ideal.absNorm w.asIdeal : ℝ) ^ h) →
      ∏ w ∈ S, χ w ^ (m * e w) = ζ * (l : ℤ_[p]) ^ (m * d_inf) →
      (l : ℝ) ^ (2 * m * d_inf) = (l : ℝ) ^ (m * h * Module.finrank ℚ F) ∧
        2 * d_inf = h * Module.finrank ℚ F := by
  obtain ⟨hS, -, hprod⟩ := prod_prime_absNorm_pow_eq (F := F) hl
  let S := formalPrimesOver (F := F) l
  let e := formalPrimeMultiplicity (F := F) l
  exact ⟨hS, hprod, fun m h d_inf χ ζ hm hζ hpure hrec =>
    weil_balance_of_prod (φ.comp (algebraMap ℤ_[p] ℚ_[p])) S (fun w => Ideal.absNorm w.asIdeal)
      e hl.one_lt hprod hm χ ζ hζ hpure hrec⟩

/-- **Raynaud–Weil balance from Frobenius endomorphisms.** For each `w ∣ ℓ` let
`T_w : V →ₗ[ℚ_p] V` be a Frobenius endomorphism whose complex eigenvalues satisfy
`‖λ‖ ^ 2 = absNorm w`, and `W_w ≤ (Fin 4 → V)` a `diag T_w`-invariant subspace of dimension `h`.
If the determinants `det (diag T_w |_{W_w})` satisfy reciprocity at `ℓ ^ m`, then
`2 * d_∞ = h * [F : ℚ]` (purity comes from `det_restrict_pi4_norm_sq_eq_pow`). -/
theorem raynaud_weil_balance_frobenius {l : ℕ} (hl : l.Prime) (φ : ℚ_[p] →+* ℂ)
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] :
    let S := formalPrimesOver (F := F) l
    let e := formalPrimeMultiplicity (F := F) l
    (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ S) ∧
    ∏ w ∈ S, Ideal.absNorm w.asIdeal ^ e w = l ^ Module.finrank ℚ F ∧
    ∀ (m h d_inf : ℕ) (T : HeightOneSpectrum (𝓞 F) → V →ₗ[ℚ_[p]] V)
      (W : HeightOneSpectrum (𝓞 F) → Submodule ℚ_[p] (Fin 4 → V))
      (hW : ∀ w, ∀ x ∈ W w, diagEnd 4 (T w) x ∈ W w) (ζ : ℚ_[p]), 1 ≤ m → ‖φ ζ‖ = 1 →
      (∀ w ∈ S, Module.finrank ℚ_[p] (W w) = h) →
      (∀ w ∈ S, ∀ z ∈ ((T w).charpoly.map φ).roots,
        ‖z‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ)) →
      ∏ w ∈ S, LinearMap.det ((diagEnd 4 (T w)).restrict (hW w)) ^ (m * e w) =
        ζ * (l : ℚ_[p]) ^ (m * d_inf) →
      2 * d_inf = h * Module.finrank ℚ F := by
  obtain ⟨hS, hprod, hbal⟩ := raynaud_weil_balance_eq (F := F) hl φ
  refine ⟨hS, hprod, fun m h d_inf T W hW ζ hm hζ hdim hroots hrec => ?_⟩
  refine (hbal m h d_inf (fun w => LinearMap.det ((diagEnd 4 (T w)).restrict (hW w))) ζ hm hζ
    (fun w hw => ?_) hrec).2
  rw [det_restrict_pi4_norm_sq_eq_pow φ (T w) (W w) (hW w) _ (hroots w hw), hdim w hw]

end WeilBalance

section WeilTower
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **Raynaud–Weil balance on the tower**: the purity weight is the rank `16 - r` of the
kernel Tate module `T_p(G_m)`, so reciprocity gives `2 * d_∞ = (16 - r) * [F : ℚ]`. -/
theorem raynaud_weil_balance_tower (F : Type*) [Field F] [NumberField F] {l : ℕ} (hl : l.Prime)
    (φ : ℚ_[p] →+* ℂ) :
    let r := carrierRank A d
    (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      (∀ m : ℕ, Module.finrank ℤ_[p] (tateKernelSubmodule A d m) = 16 - r) ∧
      let S := formalPrimesOver (F := F) l
      let e := formalPrimeMultiplicity (F := F) l
      (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ S) ∧
      ∏ w ∈ S, Ideal.absNorm w.asIdeal ^ e w = l ^ Module.finrank ℚ F ∧
      ∀ (m d_inf : ℕ) (χ : HeightOneSpectrum (𝓞 F) → ℚ_[p]) (ζ : ℚ_[p]), 1 ≤ m →
        ‖φ ζ‖ = 1 →
        (∀ w ∈ S, ‖φ (χ w)‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (16 - r)) →
        ∏ w ∈ S, χ w ^ (m * e w) = ζ * (l : ℚ_[p]) ^ (m * d_inf) →
        2 * d_inf = (16 - r) * Module.finrank ℚ F := by
  obtain ⟨-, hiff, -, hle, -, hb⟩ := tateKernel_basis A d
  obtain ⟨hS, hprod, hbal⟩ := raynaud_weil_balance_eq (F := F) hl φ
  exact ⟨hiff, hle, fun m => (hb m).1, hS, hprod,
    fun m d_inf χ ζ hm hζ hpure hrec => (hbal m (16 - carrierRank A d) d_inf χ ζ hm hζ hpure hrec).2⟩

end WeilTower

section WeilHeightBounded

/-- **Global formal tower height is bounded under Weil reciprocity.**
With the data of `global_formal_tower_height_stabilizes` (`g = 8`), Weil purity of weight
`16 - r` and reciprocity at any rational prime `ℓ` for the stabilized exponent `d_∞` force
the exact balance `2 * d_∞ = (16 - r) * [F : ℚ]`. Hence the cumulative `towerHeight` is
identically constant beyond `n₀` and uniformly bounded on the whole tower. -/
theorem global_formal_tower_height_bounded_of_weil_reciprocity {F : Type*} [Field F]
    [NumberField F] {p : ℕ} [Fact p.Prime]
    (G : ∀ v : HeightOneSpectrum (𝓞 F), IntFGL (v.adicCompletionIntegers F) (Fin 8))
    (H : ∀ v : HeightOneSpectrum (𝓞 F),
      ℕ → AddSubgroup ((G v).Pt (adicMaxTopNil (K := F) v)))
    (hle : ∀ v n, H v n ≤ H v (n + 1))
    (hcard : ∀ v n, ∃ e, Nat.card (H v n) = p ^ e)
    (hstep_p : ∀ v n, ∀ s ∈ H v (n + 1), p • s ∈ H v n)
    (hsat : ∀ v, ∃ M, ∀ n ≥ M, ∀ s ∈ H v (n + 2), p • s ∈ H v n → s ∈ H v (n + 1))
    {l : ℕ} (hl : l.Prime) (φ : ℚ_[p] →+* ℂ) :
    let e_step := formalTowerStepExp G H p
    let e_dual := formalTowerDualExp G H p
    ∃ n₀ : ℕ,
      let d_inf := e_step n₀
      let dDual_inf := e_dual n₀
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = 8 * Module.finrank ℚ F ∧
      let Sl := formalPrimesOver (F := F) l
      let el := formalPrimeMultiplicity (F := F) l
      (∀ w, Ideal.span {(l : 𝓞 F)} ≤ w.asIdeal ↔ w ∈ Sl) ∧
      ∏ w ∈ Sl, Ideal.absNorm w.asIdeal ^ el w = l ^ Module.finrank ℚ F ∧
      ∀ r ≤ 16, ∀ (m : ℕ) (χ : HeightOneSpectrum (𝓞 F) → ℚ_[p]) (ζ : ℚ_[p]), 1 ≤ m →
        ‖φ ζ‖ = 1 →
        (∀ w ∈ Sl, ‖φ (χ w)‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (16 - r)) →
        ∏ w ∈ Sl, χ w ^ (m * el w) = ζ * (l : ℚ_[p]) ^ (m * d_inf) →
        2 * d_inf = (16 - r) * Module.finrank ℚ F ∧
        (∀ n ≥ n₀,
          towerHeight F p (fun _ => 16 - r) e_step n =
            towerHeight F p (fun _ => 16 - r) e_step n₀) ∧
        ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - r) e_step n| ≤ B := by
  obtain ⟨n₀, -, hconst, hsum, h8⟩ :=
    global_formal_tower_height_stabilizes 8 G H hle hcard hstep_p hsat
  let d_inf := formalTowerStepExp G H p n₀
  obtain ⟨hSl, hprod, hbal⟩ := raynaud_weil_balance_eq (F := F) hl φ
  refine ⟨n₀, hconst, hsum, hSl, hprod,
    fun r hr m χ ζ hm hζ hpure hrec => ?_⟩
  have hb := (hbal m (16 - r) d_inf χ ζ hm hζ hpure hrec).2
  exact ⟨hb, ((h8 rfl r hr).2.2 hb).1, ((h8 rfl r hr).2.2 hb).2⟩

/-- **Faltings–Raynaud kernel tower height is bounded under Weil reciprocity.**
Combining `kernel_towerHeight_stabilizes` with `raynaud_weil_balance_eq` over the number field
`L`: Weil purity of weight `16 - r` and reciprocity for the stabilized cotangent exponent `d_∞`
give `2 * d_∞ = (16 - r) * [L : ℚ]`, so the cumulative height of the kernel tower is constant
beyond `k₀` and uniformly bounded. -/
theorem kernel_towerHeight_bounded_of_weil_reciprocity {p : ℕ} [Fact p.Prime] (A : Variety)
    [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] (d : FirstLevel A p)
    (L : IntermediateField ℚ Closure) [NumberField L]
    (eq : L.fixingSubgroup = principalFrame A d.basis) {l : ℕ} (hl : l.Prime)
    (φ : ℚ_[p] →+* ℂ) :
    let r := carrierRank A d
    ∃ M k₀ : ℕ,
      let d_inf := kerCotExp A d L M k₀
      (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      (∀ k ≥ k₀, kerCotExp A d L M k = d_inf) ∧
      let Sl := formalPrimesOver (F := L) l
      let el := formalPrimeMultiplicity (F := L) l
      (∀ w, Ideal.span {(l : 𝓞 L)} ≤ w.asIdeal ↔ w ∈ Sl) ∧
      ∏ w ∈ Sl, Ideal.absNorm w.asIdeal ^ el w = l ^ Module.finrank ℚ L ∧
      ∀ (m : ℕ) (χ : HeightOneSpectrum (𝓞 L) → ℚ_[p]) (ζ : ℚ_[p]), 1 ≤ m → ‖φ ζ‖ = 1 →
        (∀ w ∈ Sl, ‖φ (χ w)‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (16 - r)) →
        ∏ w ∈ Sl, χ w ^ (m * el w) = ζ * (l : ℚ_[p]) ^ (m * d_inf) →
        2 * d_inf = (16 - r) * Module.finrank ℚ L ∧
        (∀ k ≥ k₀,
          towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k =
            towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k₀) ∧
        ∃ B : ℝ, ∀ k : ℕ, |towerHeight L p (fun _ => 16 - r) (kerCotExp A d L M) k| ≤ B := by
  obtain ⟨M, k₀, hiff, hle, -, hconst, -, hbounded⟩ :=
    kernel_towerHeight_stabilizes A d L eq
  obtain ⟨hSl, hprod, hbal⟩ := raynaud_weil_balance_eq (F := L) hl φ
  let d_inf := kerCotExp A d L M k₀
  refine ⟨M, k₀, hiff, hle, hconst, hSl, hprod,
    fun m χ ζ hm hζ hpure hrec => ?_⟩
  have hb := (hbal m (16 - carrierRank A d) d_inf χ ζ hm hζ hpure hrec).2
  exact ⟨hb, (hbounded hb).1, (hbounded hb).2⟩

end WeilHeightBounded

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

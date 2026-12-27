import Foundations.Substitutions.Dynamics.SkewRigidity
import Foundations.Substitutions.Dynamics.HeightDerivative
import Foundations.Substitutions.Dynamics.ChainArity

/-!
# Pillar 16: Integral Wedge Factorization, Dual Gauges, and Coupled Rate Bounds (`ALL p ≥ 2`)

Dimension-free (`∀ p ≥ 2`, `k = 1`, `SplitData`, `∀ q(0) ≠ 0`, ZERO unit/irreducibility/single-prime
assumptions, ZERO denominators) continuation of `SkewRigidity.lean`.

## Main results
1. **Elementary Koszul / Wedge Algebra** (`addMonoidAlgebra_skew_wedge`):
   Over `A = AddMonoidAlgebra ℤ (Fin d → ℤ)` (`d ≥ 2`), every augmentation-zero skew-symmetric
   matrix `Ψ` satisfying the 3-term Plücker identity against the basis binomials `stdBinom d r`
   factors integrally as `Ψ r s = stdBinom d r * ξ s - stdBinom d s * ξ r`.
2. **Plücker 3-Term Identity** (`all_p_plucker_three_term`):
   For every `AllPTrapData sigma beta ell Dsp q` (`p ≥ 2`),
   `bdRow Dsp i * D.Φhat j k + bdRow Dsp j * D.Φhat k i + bdRow Dsp k * D.Φhat i j = 0`.
3. **Integral Wedge Factorization & Height-Derivative Coupling** (`all_p_wedge_factorization`):
   `∃ G₀ ψZ η γ r m₀ Δ'` with `m₀ ≠ 0`, `D.Φhat i j = bdRow Dsp i * η j - η i * bdRow Dsp j`,
   `aug (η a) = m₀ * ψZ a`,
   `(η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b))`,
   `(fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate = r • (η - γ • bdRow Dsp)`,
   `η ⬝ᵥ Dsp.projChain Y = 0` on all slow closed `Y`, and
   `m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ) =
     (bdRow Dsp ᵥ* (Δ' - γ • 1)) ᵥ* projSubLau Dsp - D.s • (fun b => mu sigma 1 (η b))`.
4. **Dual canonical gauges** (`dual_gauges`, built from `ell_strip_top` and `ell_strip_bot`):
   with `α_top = -max_ℓ s / (β - 1)` and `α_bot = -min_ℓ s / (β - 1)`, gauges `f, g` put
   `η + f • w` in `(α_top, ℓ_a + α_top]` with its `γ` below `α_top`, and `η + (f + g) • w` in
   `[α_bot, ℓ_a + α_bot)` with its `γ` above `α_bot`; the defect `g` lies in `(α_top, α_bot)`.
5. **Four-disjoint-interval law** (`four_interval_law`): for every level `m` and letter `b`,
   `‖P_m μ_m(η^top_b + t^{P e_b} g)‖ = ‖P_m μ_m g‖ + ∑_a ‖η^top_a‖ · |σ^m(b)|_a`
   for the `L¹` norm and the squared `L²` norm (`P_m = muProd s m`).
6. **Growth of the trap multiplier** (`all_p_s_l1_lower_bound`): `β^k ≤ ‖muProd s k‖₁` for every
   `k`, via `tiles_ne_zero` (no zero tile `η^top_a`, from `deg β = p`), the four-interval law and
   submultiplicativity of `‖muProd s ·‖₁`.
7. **Class-by-class bands** (`trap_class_bands`): the Laplace exchange law of closed chains
   (`exchange_orth`) splits the inflation volume into the slow class (arity `p - 1`, exactly slow
   chains, `exists_slow_class`) and the trap class (arity `1`, multiplier `s`):
   `trap_volume_split` factors `det (volMat m)` as slow volume times `Π_{r<m} μ_r s` up to fixed
   coboundaries, and the trap multiplier satisfies `β^m ≤ ‖Π_{r<m} μ_r s‖₁`.
8. **The realized trap band** (`trap_band_window`): the trap multiplier products have band at
   least `β`, and after the fixed coboundary factors of `quot_pow` at most `β`
   (`trap_realized_band_le`): bands above `β` are cancelled by the coboundary.
-/

namespace PisotSpec.WedgeRigidity

open Matrix Subst Polynomial PisotSpec PisotSpec.SplitSlow PisotSpec.SupportGeometry
open PisotSpec.SkewRigidity PisotSpec.HeightDerivative PisotSpec.ChainArity
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan ChainSpeed
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

/-! ## Section 1: Elementary Koszul / Wedge Algebra over `AddMonoidAlgebra ℤ (Fin d → ℤ)` -/

section KoszulAlgebra

/-- The standard basis binomial `t^{e_r} - 1` in `AddMonoidAlgebra ℤ (Fin d → ℤ)`. -/
noncomputable def stdBinom (d : ℕ) (r : Fin d) : AddMonoidAlgebra ℤ (Fin d → ℤ) :=
  AddMonoidAlgebra.single (Pi.single r (1 : ℤ)) (1 : ℤ) - 1

/-- Augmentation on `AddMonoidAlgebra ℤ (Fin d → ℤ)`, mapping every monomial to `1`. -/
noncomputable def stdAug (d : ℕ) : AddMonoidAlgebra ℤ (Fin d → ℤ) →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (Fin d → ℤ) 1).toRingHom

theorem stdAug_single (d : ℕ) (v : Fin d → ℤ) (c : ℤ) :
    stdAug d (AddMonoidAlgebra.single v c) = c := by
  simp [stdAug, AddMonoidAlgebra.lift_single]

theorem stdAug_stdBinom (d : ℕ) (r : Fin d) : stdAug d (stdBinom d r) = 0 := by
  simp [stdBinom, stdAug_single]

/-- Setting coordinate `r₀` to `0` on `Fin d → ℤ` induces a ring endomorphism on
`AddMonoidAlgebra ℤ (Fin d → ℤ)`. -/
noncomputable def zeroCoordHom {d : ℕ} (r₀ : Fin d) :
    AddMonoidAlgebra ℤ (Fin d → ℤ) →+* AddMonoidAlgebra ℤ (Fin d → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := fun v => Function.update v r₀ 0
      map_zero' := by ext i; by_cases h : i = r₀ <;> simp [Function.update, h]
      map_add' := fun u v => by ext i; by_cases h : i = r₀ <;> simp [Function.update, h] }

theorem zeroCoordHom_single {d : ℕ} (r₀ : Fin d) (v : Fin d → ℤ) (c : ℤ) :
    zeroCoordHom r₀ (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single (Function.update v r₀ 0) c := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single v c) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem zeroCoordHom_stdBinom_self {d : ℕ} (r₀ : Fin d) :
    zeroCoordHom r₀ (stdBinom d r₀) = 0 := by
  simp only [stdBinom, map_sub, map_one, zeroCoordHom_single]
  have h0 : Function.update (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) r₀ 0 = 0 := by
    ext i; by_cases h : i = r₀ <;> simp [Function.update, h]
  rw [h0, ← AddMonoidAlgebra.one_def, sub_self]

theorem zeroCoordHom_stdBinom_ne {d : ℕ} {r₀ r : Fin d} (hne : r ≠ r₀) :
    zeroCoordHom r₀ (stdBinom d r) = stdBinom d r := by
  simp only [stdBinom, map_sub, map_one, zeroCoordHom_single]
  have hfix : Function.update (Pi.single r (1 : ℤ) : Fin d → ℤ) r₀ 0 =
      (Pi.single r (1 : ℤ) : Fin d → ℤ) := by
    ext i; by_cases h : i = r₀
    · subst h; simp [Function.update, hne.symm]
    · simp [Function.update, h]
  rw [hfix]

theorem zeroCoordHom_idem {d : ℕ} (r₀ : Fin d) (f : AddMonoidAlgebra ℤ (Fin d → ℤ)) :
    zeroCoordHom r₀ (zeroCoordHom r₀ f) = zeroCoordHom r₀ f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of v =>
    rw [AddMonoidAlgebra.of_apply, zeroCoordHom_single, zeroCoordHom_single]
    congr 1; ext i; by_cases h : i = r₀ <;> simp [Function.update, h]
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul c f hf => simp only [map_zsmul, hf]

/-- Helper: `single (k • Pi.single r₀ 1) 1 - 1` is divisible by `stdBinom d r₀` for all `k : ℤ`. -/
theorem stdBinom_dvd_zsmul_single_sub_one {d : ℕ} (r₀ : Fin d) (k : ℤ) :
    stdBinom d r₀ ∣ AddMonoidAlgebra.single (k • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1 := by
  have hnat : ∀ n : ℕ,
      stdBinom d r₀ ∣ AddMonoidAlgebra.single ((n : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, ← AddMonoidAlgebra.one_def, sub_self]
      exact dvd_zero _
    | succ n ih =>
      have hsplit : AddMonoidAlgebra.single (((n + 1 : ℕ) : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1 =
          AddMonoidAlgebra.single ((n : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) * stdBinom d r₀ +
            (AddMonoidAlgebra.single ((n : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1) := by
        simp only [stdBinom, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single]
        have he : (n : ℤ) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) + (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) =
            ((n + 1 : ℕ) : ℤ) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) := by
          push_cast; rw [add_smul, one_smul]
        rw [he]; ring
      rw [hsplit]
      exact dvd_add (dvd_mul_left _ _) ih
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · obtain ⟨q, hq⟩ := hnat n
    refine ⟨-AddMonoidAlgebra.single ((-(n : ℤ)) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ)) (1 : ℤ) * q, ?_⟩
    have hmul : AddMonoidAlgebra.single ((-(n : ℤ)) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ)) (1 : ℤ) *
        AddMonoidAlgebra.single ((n : ℤ) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ)) (1 : ℤ) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← add_smul, neg_add_cancel, zero_smul,
        ← AddMonoidAlgebra.one_def]
    calc AddMonoidAlgebra.single (-(n : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1
        = -AddMonoidAlgebra.single ((-(n : ℤ)) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) *
            (AddMonoidAlgebra.single ((n : ℤ) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1) := by
          rw [neg_mul, mul_sub, mul_one, hmul]; simp [neg_smul]
      _ = stdBinom d r₀ * (-AddMonoidAlgebra.single ((-(n : ℤ)) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) * q) := by
          rw [hq]; ring

theorem stdBinom_dvd_sub_zeroCoordHom {d : ℕ} (r₀ : Fin d)
    (f : AddMonoidAlgebra ℤ (Fin d → ℤ)) :
    stdBinom d r₀ ∣ f - zeroCoordHom r₀ f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of v =>
    rw [AddMonoidAlgebra.of_apply, zeroCoordHom_single]
    change stdBinom d r₀ ∣ AddMonoidAlgebra.single v (1 : ℤ) -
      AddMonoidAlgebra.single (Function.update v r₀ 0) (1 : ℤ)
    have hv : v = Function.update v r₀ 0 + (v r₀) • (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) := by
      ext i; by_cases h : i = r₀
      · subst h; simp [Function.update]
      · simp [Function.update, h]
    have hfac : AddMonoidAlgebra.single v (1 : ℤ) -
          AddMonoidAlgebra.single (Function.update v r₀ 0) (1 : ℤ) =
        AddMonoidAlgebra.single (Function.update v r₀ 0) (1 : ℤ) *
          (AddMonoidAlgebra.single ((v r₀) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) - 1) := by
      rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul, ← hv]
    rw [hfac]
    exact dvd_mul_of_dvd_right (stdBinom_dvd_zsmul_single_sub_one r₀ (v r₀)) _
  | add f g hf hg =>
    rw [map_add, show f + g - (zeroCoordHom r₀ f + zeroCoordHom r₀ g) =
      (f - zeroCoordHom r₀ f) + (g - zeroCoordHom r₀ g) by ring]
    exact dvd_add hf hg
  | smul c f hf =>
    rw [map_zsmul, ← smul_sub]
    obtain ⟨q, hq⟩ := hf
    exact ⟨c • q, by rw [hq, mul_smul_comm]⟩

/-- **Exact kernel of `zeroCoordHom r₀`**: `zeroCoordHom r₀ f = 0 ↔ stdBinom d r₀ ∣ f`. -/
theorem zeroCoordHom_eq_zero_iff_dvd {d : ℕ} (r₀ : Fin d)
    (f : AddMonoidAlgebra ℤ (Fin d → ℤ)) :
    zeroCoordHom r₀ f = 0 ↔ stdBinom d r₀ ∣ f := by
  constructor
  · intro h0
    have hsub := stdBinom_dvd_sub_zeroCoordHom r₀ f
    rwa [h0, sub_zero] at hsub
  · rintro ⟨q, rfl⟩
    rw [map_mul, zeroCoordHom_stdBinom_self, zero_mul]

/-- The element `stdBinom d r₀` is prime in `AddMonoidAlgebra ℤ (Fin d → ℤ)`. -/
theorem prime_stdBinom {d : ℕ} (r₀ : Fin d) : Prime (stdBinom d r₀) := by
  have hne : stdBinom d r₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin d → ℤ) => f.coeff 0) h0
    have hne0 : (Pi.single r₀ (1 : ℤ) : Fin d → ℤ) ≠ 0 := by
      intro h; have := congrFun h r₀; simp at this
    simp [stdBinom, AddMonoidAlgebra.coeff_single, hne0] at hc
  have hnu : ¬ IsUnit (stdBinom d r₀) := by
    intro hu
    have h1 := hu.map (stdAug d)
    rw [stdAug_stdBinom] at h1
    exact not_isUnit_zero h1
  refine ⟨hne, hnu, fun a b hab => ?_⟩
  simp_rw [← zeroCoordHom_eq_zero_iff_dvd] at hab ⊢
  rw [map_mul] at hab
  exact mul_eq_zero.mp hab

/-- Distinct basis binomials `stdBinom d r` and `stdBinom d s` (`r ≠ s`) are coprime. -/
theorem isRelPrime_stdBinom {d : ℕ} {r s : Fin d} (hne : r ≠ s) :
    IsRelPrime (stdBinom d r) (stdBinom d s) := by
  have hpr : Prime (stdBinom d r) := prime_stdBinom r
  have hndvd : ¬ (stdBinom d r ∣ stdBinom d s) := by
    rw [← zeroCoordHom_eq_zero_iff_dvd, zeroCoordHom_stdBinom_ne hne.symm]
    exact (prime_stdBinom s).ne_zero
  intro z hzr hzs
  rcases hzr with ⟨q, hq⟩
  rcases hpr.irreducible.isUnit_or_isUnit hq with hu | hqu
  · exact hu
  · exfalso
    apply hndvd
    obtain ⟨u, rfl⟩ := hqu
    have hzd : stdBinom d r ∣ z := ⟨(u⁻¹ : _ˣ).val, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
    exact dvd_trans hzd hzs

/-- Direct Euclid-style divisibility for distinct prime basis binomials:
if `stdBinom d r ∣ stdBinom d s * a` with `r ≠ s`, then `stdBinom d r ∣ a`. -/
theorem stdBinom_dvd_of_dvd_mul_left {d : ℕ} {r s : Fin d} (hne : r ≠ s)
    {a : AddMonoidAlgebra ℤ (Fin d → ℤ)} (h : stdBinom d r ∣ stdBinom d s * a) :
    stdBinom d r ∣ a := by
  have hndvd : ¬ (stdBinom d r ∣ stdBinom d s) := by
    rw [← zeroCoordHom_eq_zero_iff_dvd, zeroCoordHom_stdBinom_ne hne.symm]
    exact (prime_stdBinom s).ne_zero
  exact ((prime_stdBinom r).dvd_or_dvd h).resolve_left hndvd

theorem exists_stdBinom_comb_sub_stdAug (d : ℕ) (f : AddMonoidAlgebra ℤ (Fin d → ℤ)) :
    ∃ c : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ),
      f - (stdAug d f : AddMonoidAlgebra ℤ (Fin d → ℤ)) = ∑ r : Fin d, c r * stdBinom d r := by
  have hsingle : ∀ v : Fin d → ℤ,
      ∃ c : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ),
        AddMonoidAlgebra.single v (1 : ℤ) - 1 = ∑ r : Fin d, c r * stdBinom d r := by
    intro v
    have hstep : ∀ k : ℕ, k ≤ d →
        ∃ c : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ),
          AddMonoidAlgebra.single (fun i : Fin d => if i.val < k then v i else 0) (1 : ℤ) - 1 =
            ∑ r : Fin d, c r * stdBinom d r := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨0, ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        have hz : (fun _ : Fin d => (0 : ℤ)) = (0 : Fin d → ℤ) := rfl
        rw [hz, ← AddMonoidAlgebra.one_def, sub_self]
      | succ k ih =>
        intro hk
        obtain ⟨c, hc⟩ := ih (by omega)
        let r₀ : Fin d := ⟨k, hk⟩
        let w : Fin d → ℤ := fun i => if i.val < k then v i else 0
        let w' : Fin d → ℤ := fun i => if i.val < k + 1 then v i else 0
        have hw' : w' = w + (v r₀) • Pi.single r₀ (1 : ℤ) := by
          ext i
          simp only [w', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases h1 : i.val < k
          · have h2 : i.val < k + 1 := by omega
            have hne : i ≠ r₀ := fun h => by subst h; simp [r₀] at h1
            simp [h1, h2, hne]
          · by_cases h2 : i.val = k
            · have heq : i = r₀ := Fin.ext h2
              subst heq; simp [r₀]
            · have h3 : ¬ i.val < k + 1 := by omega
              have hne : i ≠ r₀ := fun h => h2 (congrArg Fin.val h)
              simp [h1, h3, hne]
        obtain ⟨q, hq⟩ := stdBinom_dvd_zsmul_single_sub_one r₀ (v r₀)
        refine ⟨fun r => c r + if r = r₀ then AddMonoidAlgebra.single w (1 : ℤ) * q else 0, ?_⟩
        have hdiff : AddMonoidAlgebra.single w' (1 : ℤ) - 1 =
            (AddMonoidAlgebra.single w (1 : ℤ) - 1) +
              (AddMonoidAlgebra.single w (1 : ℤ) * q) * stdBinom d r₀ := by
          have hmul : AddMonoidAlgebra.single w' (1 : ℤ) =
              AddMonoidAlgebra.single w (1 : ℤ) *
                AddMonoidAlgebra.single ((v r₀) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) := by
            rw [AddMonoidAlgebra.single_mul_single, one_mul, ← hw']
          rw [hmul]
          have hq' : AddMonoidAlgebra.single ((v r₀) • Pi.single r₀ (1 : ℤ)) (1 : ℤ) =
              1 + stdBinom d r₀ * q := by linear_combination hq
          rw [hq']; ring
        rw [hdiff, hc]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨c, hc⟩ := hstep d le_rfl
    have heq : (fun i : Fin d => if i.val < d then v i else 0) = v := by
      ext i; simp [i.isLt]
    rw [heq] at hc
    exact ⟨c, hc⟩
  induction f using AddMonoidAlgebra.induction_on with
  | of v =>
    rw [AddMonoidAlgebra.of_apply, stdAug_single, Int.cast_one]
    exact hsingle v
  | add f g hf hg =>
    obtain ⟨cf, hcf⟩ := hf
    obtain ⟨cg, hcg⟩ := hg
    refine ⟨cf + cg, ?_⟩
    rw [map_add, Int.cast_add]
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hcf, ← hcg]
    ring
  | smul a f hf =>
    obtain ⟨cf, hcf⟩ := hf
    refine ⟨fun r => a • cf r, ?_⟩
    have hcast : ((stdAug d (a • f) : ℤ) : AddMonoidAlgebra ℤ (Fin d → ℤ)) =
        a • ((stdAug d f : ℤ) : AddMonoidAlgebra ℤ (Fin d → ℤ)) := by
      rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, zsmul_eq_mul, Int.cast_id]
    rw [hcast, ← smul_sub, hcf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [smul_mul_assoc]

/-- Every augmentation-zero element of `AddMonoidAlgebra ℤ (Fin d → ℤ)` lies in the ideal
generated by `{stdBinom d r | r : Fin d}`. -/
theorem exists_stdBinom_comb_of_stdAug_eq_zero (d : ℕ)
    (f : AddMonoidAlgebra ℤ (Fin d → ℤ)) (hf : stdAug d f = 0) :
    ∃ c : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ), f = ∑ r : Fin d, c r * stdBinom d r := by
  have hsub := exists_stdBinom_comb_sub_stdAug d f
  rwa [hf, Int.cast_zero, sub_zero] at hsub

/-- **Dimension-free Integral Koszul Wedge Lemma (`∀ d ≥ 2`)**:
Every skew-symmetric `d × d` matrix `Ψ` over `A = AddMonoidAlgebra ℤ (Fin d → ℤ)` with
`stdAug d (Ψ r s) = 0` satisfying the Plücker 3-term identity
`e_r Ψ_{s, t} + e_s Ψ_{t, r} + e_t Ψ_{r, s} = 0` factors integrally as
`Ψ r s = e_r ξ_s - e_s ξ_r` with zero denominators. -/
theorem addMonoidAlgebra_skew_wedge {d : ℕ} (hd : 2 ≤ d)
    (Ψ : Matrix (Fin d) (Fin d) (AddMonoidAlgebra ℤ (Fin d → ℤ)))
    (hskew : ∀ r s, Ψ s r = -Ψ r s) (hdiag : ∀ r, Ψ r r = 0)
    (haug : ∀ r s, stdAug d (Ψ r s) = 0)
    (hplucker : ∀ r s t, stdBinom d r * Ψ s t + stdBinom d s * Ψ t r + stdBinom d t * Ψ r s = 0) :
    ∃ ξ : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ),
      ∀ r s, Ψ r s = stdBinom d r * ξ s - stdBinom d s * ξ r := by
  classical
  let e : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ) := stdBinom d
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨c, hc⟩ := exists_stdBinom_comb_of_stdAug_eq_zero 2 (Ψ 0 1) (haug 0 1)
    refine ⟨fun r => if r = 0 then -c 1 else c 0, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s
    · simp [hdiag 0]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
      rw [hc, Fin.sum_univ_two]; ring
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
      rw [hskew 0 1, hc, Fin.sum_univ_two]; ring
    · simp [hdiag 1]
  · have hd3 : 3 ≤ d := by omega
    let r0 : Fin d := ⟨0, by omega⟩
    let r1 : Fin d := ⟨1, by omega⟩
    let r2 : Fin d := ⟨2, by omega⟩
    have hr01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
    have hr02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
    have hr12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
    have hrel0 : ∀ s t : Fin d, s ≠ r0 → t ≠ r0 →
        e s * zeroCoordHom r0 (Ψ r0 t) = e t * zeroCoordHom r0 (Ψ r0 s) := by
      intro s t hs ht
      have hp := congrArg (zeroCoordHom r0) (hplucker r0 s t)
      simp only [map_add, map_mul, map_zero, zeroCoordHom_stdBinom_self, zero_mul, zero_add,
        zeroCoordHom_stdBinom_ne hs, zeroCoordHom_stdBinom_ne ht] at hp
      have hts : Ψ t r0 = -Ψ r0 t := hskew r0 t
      rw [hts, map_neg] at hp
      linear_combination -hp
    have hdvd1 : e r1 ∣ zeroCoordHom r0 (Ψ r0 r1) := by
      have h := hrel0 r1 r2 hr01.symm hr02.symm
      exact stdBinom_dvd_of_dvd_mul_left hr12 ⟨zeroCoordHom r0 (Ψ r0 r2), h.symm⟩
    obtain ⟨q₀, hq₀⟩ := hdvd1
    let ξ₀ : AddMonoidAlgebra ℤ (Fin d → ℤ) := -zeroCoordHom r0 q₀
    have hξ₀_all : ∀ s : Fin d, s ≠ r0 → zeroCoordHom r0 (Ψ r0 s) = -(e s * ξ₀) := by
      intro s hs
      have h := hrel0 r1 s hr01.symm hs
      have hq₀' : zeroCoordHom r0 (Ψ r0 r1) = -(e r1 * ξ₀) := by
        have h1 := congrArg (zeroCoordHom r0) hq₀
        rw [zeroCoordHom_idem, map_mul, zeroCoordHom_stdBinom_ne hr01.symm] at h1
        simp only [ξ₀, mul_neg, neg_neg]
        exact h1
      rw [hq₀'] at h
      have hmul : e r1 * zeroCoordHom r0 (Ψ r0 s) = e r1 * (-(e s * ξ₀)) := by
        linear_combination h
      exact mul_left_cancel₀ (prime_stdBinom r1).ne_zero hmul
    have hdvd_s : ∀ s : Fin d, e r0 ∣ Ψ r0 s + e s * ξ₀ := by
      intro s
      rw [← zeroCoordHom_eq_zero_iff_dvd]
      by_cases hs : s = r0
      · subst hs; simp [e, hdiag r0, zeroCoordHom_stdBinom_self]
      · rw [map_add, map_mul, zeroCoordHom_stdBinom_ne hs, hξ₀_all s hs]
        have hfix : zeroCoordHom r0 ξ₀ = ξ₀ := by
          simp only [ξ₀, map_neg, zeroCoordHom_idem]
        rw [hfix, neg_add_cancel]
    choose ξ_rest hξ_rest using hdvd_s
    let ξ : Fin d → AddMonoidAlgebra ℤ (Fin d → ℤ) := fun s => if s = r0 then ξ₀ else ξ_rest s
    refine ⟨ξ, ?_⟩
    have hrow0 : ∀ s : Fin d, Ψ r0 s = e r0 * ξ s - e s * ξ r0 := by
      intro s
      by_cases hs : s = r0
      · subst hs; simp [hdiag r0]
      · simp only [ξ, if_neg hs, if_pos rfl]
        linear_combination hξ_rest s
    intro r s
    have h0ne : e r0 ≠ 0 := (prime_stdBinom r0).ne_zero
    have hmul : e r0 * Ψ r s = e r0 * (e r * ξ s - e s * ξ r) := by
      have hp := hplucker r0 r s
      have hsr0 : Ψ s r0 = -Ψ r0 s := hskew r0 s
      rw [hsr0, hrow0 r, hrow0 s] at hp
      linear_combination hp
    exact mul_left_cancel₀ h0ne hmul

end KoszulAlgebra

/-! ## Section 2: Field-Level Skew Plücker Identity and Integral Wedge Factorization -/

/-- Helper: extract `(G₀, ψZ)` from `SplitData` whenever `charpoly M = X * q` and `q(0) ≠ 0`. -/
theorem split_outer_pure {p : ℕ} {sigma : Subst (p + 1)} (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    ∃ G₀ ψZ : Fin (p + 1) → ℤ,
      1 - Dsp.P = Matrix.vecMulVec G₀ ψZ ∧
      ψZ ⬝ᵥ G₀ = 1 ∧ ψZ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G₀ = 0 := by
  have hdetM : sigma.mat.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hpq, Polynomial.coeff_X_mul_zero, mul_zero]
  let Mℝ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := sigma.mat.map (Int.castRingHom ℝ)
  have hdetMℝ : Mℝᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    have h := (RingHom.map_det (Int.castRingHom ℝ) sigma.mat).symm
    change Mℝ.det = (sigma.mat.det : ℝ) at h
    rw [h, hdetM, Int.cast_zero]
  obtain ⟨ψ, -, hMψ⟩ := exists_mulVec_eq_zero_of_det_eq_zero Mℝᵀ hdetMℝ
  have hperron : ∀ v : Fin (p + 1) → ℤ, observedLength ψ ((sigma.mat ^ (p + 1)) *ᵥ v) = 0 := by
    intro v
    have h1 : ∀ w : Fin (p + 1) → ℤ, observedLength ψ (sigma.mat *ᵥ w) = 0 := fun w => by
      have hdot : ψ ⬝ᵥ (Mℝ *ᵥ fun i => (w i : ℝ)) = 0 := by
        have h : (Mℝᵀ *ᵥ ψ) ⬝ᵥ (fun i => (w i : ℝ)) = 0 := by rw [hMψ, zero_dotProduct]
        rw [← h]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simpa only [observedLength, Matrix.mulVec, dotProduct, Mℝ, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul] using hdot
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact h1 _
  obtain ⟨G₀, ψZ, -, hQ, hψG, hψM, hMG, -⟩ := split_outer_of_k_eq_one Dsp hpq hq0 hdetM ψ hperron
  exact ⟨G₀, ψZ, hQ, hψG, hψM, hMG⟩

/-- **Skew-symmetric Plücker 3-term identity over any field of characteristic `0`**:
If `Φ` is an `m × m` skew-symmetric matrix whose kernel contains a subspace `W` of dimension
`≥ m - 2` that is orthogonal to `w`, then `w i * Φ j k + w j * Φ k i + w k * Φ i j = 0`. -/
theorem skew_plucker_of_ker_sub_orth {F : Type*} [Field F] [CharZero F] {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) F) (hskew : Φᵀ = -Φ) (w : Fin m → F)
    (W : Submodule F (Fin m → F))
    (hW_ker : W ≤ LinearMap.ker Φ.mulVecLin)
    (hW_orth : ∀ v ∈ W, w ⬝ᵥ v = 0)
    (hW_dim : m - 2 ≤ Module.finrank F W) :
    ∀ i j k : Fin m, w i * Φ j k + w j * Φ k i + w k * Φ i j = 0 := by
  classical
  have hΦ_skew : ∀ a b, Φ b a = -Φ a b := fun a b => by
    have h := congrFun (congrFun hskew a) b
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hΦ_diag : ∀ a, Φ a a = 0 := fun a => by
    have h := hΦ_skew a a
    have h2 : (2 : F) * Φ a a = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  by_cases hΦ0 : Φ = 0
  · subst hΦ0; intro i j k; simp
  by_cases hw0 : w = 0
  · subst hw0; intro i j k; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hker_ge : m - 2 ≤ Module.finrank F (LinearMap.ker Φ.mulVecLin) :=
    hW_dim.trans (Submodule.finrank_mono hW_ker)
  have hrank_le2 : Module.finrank F (LinearMap.range Φ.mulVecLin) ≤ 2 := by omega
  have hrank_ge2 : 2 ≤ Module.finrank F (LinearMap.range Φ.mulVecLin) := by
    by_contra hlt
    have hle1 : Module.finrank F (LinearMap.range Φ.mulVecLin) ≤ 1 := by omega
    have hex : ∃ i₀ j₀ : Fin m, Φ i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΦ0 (Matrix.ext hall)
    obtain ⟨i₀, j₀, hne⟩ := hex
    let u : Fin m → F := Φ.col j₀
    have hu_mem : u ∈ LinearMap.range Φ.mulVecLin :=
      ⟨Pi.single j₀ 1, by ext k; simp [u]⟩
    have hu_ne : u ≠ 0 := fun h => hne (congrFun h i₀)
    have hspan_le : Submodule.span F {u} ≤ LinearMap.range Φ.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
    have hspan_eq : Submodule.span F {u} = LinearMap.range Φ.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
      have h1 : Module.finrank F (Submodule.span F ({u} : Set (Fin m → F))) = 1 :=
        finrank_span_singleton hu_ne
      have h2 := Submodule.finrank_mono hspan_le
      omega
    have hcol_span : ∀ j : Fin m, ∃ c : F, Φ.col j = c • u := fun j => by
      have hm : Φ.col j ∈ Submodule.span F {u} := by
        rw [hspan_eq]
        exact ⟨Pi.single j 1, by ext k; simp⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨c, hc.symm⟩
    choose c hc using hcol_span
    have hΦ_ij : ∀ i j, Φ i j = c j * u i := fun i j => by
      have h := congrFun (hc j) i
      simpa [Pi.smul_apply, smul_eq_mul] using h
    have hci0 : c i₀ = 0 := by
      have h := hΦ_ij i₀ i₀
      rw [hΦ_diag i₀] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hne
    have hcj : ∀ j, c j = 0 := fun j => by
      have h1 := hΦ_skew i₀ j
      rw [hΦ_ij j i₀, hΦ_ij i₀ j, hci0, zero_mul] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1.symm)).resolve_right hne
    have h0 := hΦ_ij i₀ j₀
    rw [hcj j₀, zero_mul] at h0
    exact hne h0
  have hrank2 : Module.finrank F (LinearMap.range Φ.mulVecLin) = 2 := by omega
  have hm2 : 2 ≤ m := by omega
  have hW_le := Submodule.finrank_mono hW_ker
  have hker_eq : W = LinearMap.ker Φ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hW_ker ?_
    omega
  have hw_mem : w ∈ LinearMap.range Φ.mulVecLin := by
    let dotDual : (Fin m → F) →ₗ[F] Module.Dual F (Fin m → F) :=
      { toFun := fun y =>
          { toFun := fun v => y ⬝ᵥ v
            map_add' := fun v₁ v₂ => dotProduct_add y v₁ v₂
            map_smul' := fun c v => by simp [dotProduct_smul] }
        map_add' := fun y₁ y₂ => LinearMap.ext fun v => add_dotProduct y₁ y₂ v
        map_smul' := fun c y => LinearMap.ext fun v => by simp [smul_dotProduct] }
    have hdot_inj : Function.Injective dotDual := by
      intro y₁ y₂ h
      funext i
      have hi := LinearMap.congr_fun h (Pi.single i 1)
      simpa [dotDual, dotProduct_single] using hi
    let K : Submodule F (Fin m → F) := LinearMap.ker Φ.mulVecLin
    let R_img : Submodule F (Module.Dual F (Fin m → F)) :=
      Submodule.map dotDual (LinearMap.range Φ.mulVecLin)
    have hR_le : R_img ≤ K.dualAnnihilator := by
      rintro φ ⟨y, ⟨u, rfl⟩, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      change (Φ *ᵥ u) ⬝ᵥ v = 0
      have hv0 : Φ *ᵥ v = 0 := hv
      calc (Φ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Φᵀ *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = u ⬝ᵥ ((-Φ) *ᵥ v) := by rw [hskew]
        _ = -(u ⬝ᵥ (Φ *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
        _ = 0 := by rw [hv0, dotProduct_zero, neg_zero]
    have hR_eq : R_img = K.dualAnnihilator := by
      refine Submodule.eq_of_le_of_finrank_eq hR_le ?_
      have h1 : Module.finrank F R_img = Module.finrank F (LinearMap.range Φ.mulVecLin) := by
        let e : LinearMap.range Φ.mulVecLin ≃ₗ[F] R_img :=
          LinearEquiv.ofBijective
            ((dotDual.comp (LinearMap.range Φ.mulVecLin).subtype).codRestrict R_img
              fun x => ⟨x.1, x.2, rfl⟩)
            ⟨fun x y h => Subtype.ext (hdot_inj (congrArg Subtype.val h)),
             fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
        exact e.finrank_eq.symm
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq K
      have hK : Module.finrank F K = Module.finrank F (LinearMap.ker Φ.mulVecLin) := rfl
      rw [Module.finrank_fin_fun] at h2
      omega
    have hw_ann : dotDual w ∈ K.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      have hvW : v ∈ W := hker_eq.symm ▸ hv
      exact hW_orth v hvW
    rw [← hR_eq] at hw_ann
    obtain ⟨y, hy, hyw⟩ := hw_ann
    have : y = w := hdot_inj hyw
    rwa [← this]
  have hη_ex : ∃ η ∈ LinearMap.range Φ.mulVecLin, η ∉ Submodule.span F ({w} : Set (Fin m → F)) := by
    by_contra hall
    push Not at hall
    have hle : LinearMap.range Φ.mulVecLin ≤ Submodule.span F ({w} : Set (Fin m → F)) :=
      fun x hx => hall x hx
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank F (Submodule.span F ({w} : Set (Fin m → F))) = 1 :=
      finrank_span_singleton hw0
    omega
  obtain ⟨η, hη_mem, hη_not⟩ := hη_ex
  have hli : LinearIndependent F ![w, η] := by
    rw [linearIndependent_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun h => hη_not (by rw [h]; exact Submodule.zero_mem _), fun c hc => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_smul] at hc
      exact hw0 hc.symm
    · apply hη_not
      rw [Submodule.mem_span_singleton]
      refine ⟨c⁻¹, ?_⟩
      ext i
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul : c * (c⁻¹ * w i) = c * η i := by
        rw [show c * (c⁻¹ * w i) = (c * c⁻¹) * w i by ring, mul_inv_cancel₀ hc0, one_mul, hi]
      exact mul_left_cancel₀ hc0 hmul
  have hspan2 : Submodule.span F (Set.range ![w, η]) = LinearMap.range Φ.mulVecLin := by
    have hle : Submodule.span F (Set.range ![w, η]) ≤ LinearMap.range Φ.mulVecLin := by
      rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> assumption
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hrank2]
  have hdual_ex : ∃ v₁ v₂ : Fin m → F,
      w ⬝ᵥ v₁ = 1 ∧ η ⬝ᵥ v₁ = 0 ∧ w ⬝ᵥ v₂ = 0 ∧ η ⬝ᵥ v₂ = 1 := by
    let B : Module.Basis (Fin 2) F (Submodule.span F (Set.range ![w, η])) :=
      Module.Basis.span hli
    have hB0 : (B 0 : Fin m → F) = w := by simp [B]
    have hB1 : (B 1 : Fin m → F) = η := by simp [B]
    let f₀ : Module.Dual F (Submodule.span F (Set.range ![w, η])) := B.coord 0
    let f₁ : Module.Dual F (Submodule.span F (Set.range ![w, η])) := B.coord 1
    obtain ⟨g₀, hg₀⟩ := f₀.exists_extend
    obtain ⟨g₁, hg₁⟩ := f₁.exists_extend
    let v₁ : Fin m → F := fun i => g₀ (Pi.single i 1)
    let v₂ : Fin m → F := fun i => g₁ (Pi.single i 1)
    have hrep : ∀ (g : Module.Dual F (Fin m → F)) (y : Fin m → F),
        y ⬝ᵥ (fun i => g (Pi.single i 1)) = g y := fun g y => by
      conv_rhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (y i) : Fin m → F) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    refine ⟨v₁, v₂, ?_, ?_, ?_, ?_⟩
    · rw [hrep, ← hB0]
      change (g₀.comp (Submodule.subtype _)) (B 0) = 1
      rw [hg₀]; simp [f₀]
    · rw [hrep, ← hB1]
      change (g₀.comp (Submodule.subtype _)) (B 1) = 0
      rw [hg₀]; simp [f₀]
    · rw [hrep, ← hB0]
      change (g₁.comp (Submodule.subtype _)) (B 0) = 0
      rw [hg₁]; simp [f₁]
    · rw [hrep, ← hB1]
      change (g₁.comp (Submodule.subtype _)) (B 1) = 1
      rw [hg₁]; simp [f₁]
  obtain ⟨v₁, v₂, hw1, hη1, hw2, hη2⟩ := hdual_ex
  have hcol_ab : ∀ j : Fin m, ∃ a b : F, Φ.col j = a • w + b • η := fun j => by
    have hm : Φ.col j ∈ Submodule.span F (Set.range ![w, η]) := by
      rw [hspan2]
      exact ⟨Pi.single j 1, by ext k; simp⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Fin.sum_univ_two]; rfl
  choose a b hab using hcol_ab
  have hΦ_ab : ∀ i j, Φ i j = a j * w i + b j * η i := fun i j => by
    have h := congrFun (hab j) i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have ha_eq : a = -(Φ *ᵥ v₁) := by
    funext j
    have hdot : (Φ.col j) ⬝ᵥ v₁ = a j := by
      rw [hab j, add_dotProduct, smul_dotProduct, smul_dotProduct, hw1, hη1]
      simp
    rw [← hdot]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hΦ_skew j i]; ring
  have hb_eq : b = -(Φ *ᵥ v₂) := by
    funext j
    have hdot : (Φ.col j) ⬝ᵥ v₂ = b j := by
      rw [hab j, add_dotProduct, smul_dotProduct, smul_dotProduct, hw2, hη2]
      simp
    rw [← hdot]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hΦ_skew j i]; ring
  have ha_span : a ∈ Submodule.span F (Set.range ![w, η]) := by
    rw [ha_eq, hspan2]; exact ⟨-v₁, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]⟩
  have hb_span : b ∈ Submodule.span F (Set.range ![w, η]) := by
    rw [hb_eq, hspan2]; exact ⟨-v₂, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at ha_span hb_span
  obtain ⟨ca, hca⟩ := ha_span
  obtain ⟨cb, hcb⟩ := hb_span
  have hΦ_quad : ∀ i j, Φ i j =
      (ca 0) * (w i * w j) + (ca 1) * (w i * η j) + (cb 0) * (η i * w j) + (cb 1) * (η i * η j) := by
    intro i j
    have ha_j : a j = ca 0 * w j + ca 1 * η j := by
      have h := congrFun hca j; rw [Fin.sum_univ_two] at h; simpa using h.symm
    have hb_j : b j = cb 0 * w j + cb 1 * η j := by
      have h := congrFun hcb j; rw [Fin.sum_univ_two] at h; simpa using h.symm
    rw [hΦ_ab i j, ha_j, hb_j]; ring
  have hskew_bilin : ∀ x y : Fin m → F, x ⬝ᵥ (Φ *ᵥ y) + y ⬝ᵥ (Φ *ᵥ x) = 0 := fun x y => by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hswap : ∑ i : Fin m, ∑ j : Fin m, y i * (Φ i j * x j) =
        ∑ i : Fin m, ∑ j : Fin m, x i * (Φ j i * y j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hΦ_skew i j]; ring
  have hquad_eval : ∀ x y : Fin m → F, x ⬝ᵥ (Φ *ᵥ y) =
      ca 0 * ((x ⬝ᵥ w) * (y ⬝ᵥ w)) + ca 1 * ((x ⬝ᵥ w) * (y ⬝ᵥ η)) +
        cb 0 * ((x ⬝ᵥ η) * (y ⬝ᵥ w)) + cb 1 * ((x ⬝ᵥ η) * (y ⬝ᵥ η)) := fun x y => by
    have hterm : ∀ (c : F) (u v : Fin m → F),
        ∑ i : Fin m, ∑ j : Fin m, x i * (c * (u i * v j) * y j) =
          c * ((x ⬝ᵥ u) * (y ⬝ᵥ v)) := fun c u v => by
      conv_rhs => simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [Matrix.mulVec, dotProduct, hΦ_quad, Finset.mul_sum, add_mul, mul_add,
      Finset.sum_add_distrib, hterm]
  have hca0 : ca 0 = 0 := by
    have h := hskew_bilin v₁ v₁
    rw [hquad_eval v₁ v₁, dotProduct_comm v₁ w, dotProduct_comm v₁ η, hw1, hη1] at h
    have h2 : (2 : F) * ca 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcb1 : cb 1 = 0 := by
    have h := hskew_bilin v₂ v₂
    rw [hquad_eval v₂ v₂, dotProduct_comm v₂ w, dotProduct_comm v₂ η, hw2, hη2] at h
    have h2 : (2 : F) * cb 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcb0 : cb 0 = -ca 1 := by
    have h := hskew_bilin v₁ v₂
    rw [hquad_eval v₁ v₂, hquad_eval v₂ v₁,
      dotProduct_comm v₁ w, dotProduct_comm v₁ η, dotProduct_comm v₂ w, dotProduct_comm v₂ η,
      hw1, hη1, hw2, hη2] at h
    linear_combination h
  intro i j k
  rw [hΦ_quad j k, hΦ_quad k i, hΦ_quad i j, hca0, hcb1, hcb0]
  ring

/-- **Dimension-free Plücker 3-term identity for `AllPTrapData` (`∀ p ≥ 2`, `∀ q(0) ≠ 0`)**:
`bdRow Dsp i * D.Φhat j k + bdRow Dsp j * D.Φhat k i + bdRow Dsp k * D.Φhat i j = 0`. -/
theorem all_p_plucker_three_term {p : ℕ} (hp2 : 2 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∀ i j k : Fin (p + 1),
      bdRow Dsp i * D.Φhat j k + bdRow Dsp j * D.Φhat k i + bdRow Dsp k * D.Φhat i j = 0 := by
  classical
  have hrank : p ≤ ((sigma.mat ^ ((p + 1) + 1)).map (Int.castRingHom ℝ)).rank :=
    rank_mat_pow_ge_of_charpoly_X_mul_q sigma.mat hpq hq0 (by omega)
  obtain ⟨X_raw, hX_bd, hX_sl, rows, -, hminor_ne⟩ :=
    exists_slow_infl_minor pisot lengths Dsp
  generalize hd_eq : ((sigma.mat ^ ((p + 1) + 1)).map (Int.castRingHom ℝ)).rank - 1 = d at X_raw hX_bd hX_sl rows hminor_ne
  have hd_ge : p - 1 ≤ d := by omega
  let Z : Fin d → Fin (p + 1) → Lau (p + 1) := fun j => Dsp.projChain (infl sigma 1 (X_raw j))
  have hZ_bd : ∀ j, bd (infl sigma 1 (X_raw j)) = 0 := fun j => by
    rw [bd_infl, hX_bd j, map_zero]
  have hZ_slow : ∀ j, Slow sigma ell (infl sigma 1 (X_raw j)) := fun j => (hX_sl j).inflate 1
  have hZ_ker : ∀ j, D.Φhat *ᵥ Z j = 0 := fun j => D.kills_slow _ (hZ_bd j) (hZ_slow j)
  have hZ_orth : ∀ j, bdRow Dsp ⬝ᵥ Z j = 0 := fun j => by
    rw [← projLau_bd, hZ_bd j, map_zero]
  let F := FractionRing (Lau (p + 1))
  let ι : Lau (p + 1) →+* F := algebraMap (Lau (p + 1)) F
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Lau (p + 1)) F
  have : CharZero (Lau (p + 1)) := ⟨fun a b h => by
    have h1 := congrArg aug h
    simp only [map_natCast] at h1
    exact Int.ofNat.inj h1⟩
  have : CharZero F := charZero_of_injective_algebraMap hι_inj
  let ΦF : Matrix (Fin (p + 1)) (Fin (p + 1)) F := D.Φhat.map ι
  let wF : Fin (p + 1) → F := fun a => ι (bdRow Dsp a)
  let ZF : Fin d → Fin (p + 1) → F := fun j a => ι (Z j a)
  have hΦF_skew : ΦFᵀ = -ΦF := by
    ext a b
    have h := congrFun (congrFun D.skew a) b
    simp only [ΦF, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
    rw [h, map_neg]
  have hZF_li : LinearIndependent F ZF := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let Msub : Matrix (Fin d) (Fin d) F := Matrix.of fun i j => ZF j (rows i)
    have hMsub_det : Msub.det ≠ 0 := by
      have hm : Msub = RingHom.mapMatrix ι (Matrix.of fun i j : Fin d => Z j (rows i)) := by
        ext i j; rfl
      rw [hm, ← RingHom.map_det]
      exact fun h => hminor_ne (hι_inj (h.trans (map_zero ι).symm))
    have hMg : Msub *ᵥ g = 0 := by
      funext i
      have hi := congrFun hg (rows i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, Msub, Matrix.of_apply, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsmul : Msub.det • g = 0 := by
      calc Msub.det • g = (Msub.det • 1) *ᵥ g := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (Msub.adjugate * Msub) *ᵥ g := by rw [Matrix.adjugate_mul]
        _ = Msub.adjugate *ᵥ (Msub *ᵥ g) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMg, Matrix.mulVec_zero]
    intro j
    have hj := congrFun hsmul j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hMsub_det
  let WF : Submodule F (Fin (p + 1) → F) := Submodule.span F (Set.range ZF)
  have hWF_ker : WF ≤ LinearMap.ker ΦF.mulVecLin := by
    rw [Submodule.span_le]
    rintro v ⟨j, rfl⟩
    change ΦF *ᵥ ZF j = 0
    funext i
    have hi := congrArg ι (congrFun (hZ_ker j) i)
    rw [Pi.zero_apply, map_zero] at hi
    change ∑ k, ι (D.Φhat i k) * ι (Z j k) = 0
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hWF_orth : ∀ v ∈ WF, wF ⬝ᵥ v = 0 := by
    intro v hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have hdot_j : ∀ j, wF ⬝ᵥ ZF j = 0 := fun j => by
      have hj := congrArg ι (hZ_orth j)
      rw [map_zero] at hj
      change ∑ k, ι (bdRow Dsp k) * ι (Z j k) = 0
      rw [← hj]
      simp only [dotProduct, map_sum, map_mul]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmul_sum : ∑ i, wF i * ∑ j, c j * ZF j i = ∑ i, ∑ j, wF i * (c j * ZF j i) :=
      Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hmul_sum, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ i, wF i * (c j * ZF j i) = c j * (wF ⬝ᵥ ZF j) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hj, hdot_j j, mul_zero]
  have hWF_dim : (p + 1) - 2 ≤ Module.finrank F WF := by
    rw [finrank_span_eq_card hZF_li, Fintype.card_fin]; omega
  have hpl := skew_plucker_of_ker_sub_orth ΦF hΦF_skew wF WF hWF_ker hWF_orth hWF_dim
  intro i j k
  apply hι_inj
  simpa [ι, ΦF, wF, Matrix.map_apply] using hpl i j k

/-- Helper: `L = LinearMap.range Dsp.P.mulVecLin` has `ℤ`-rank `p` when `charpoly M = X * q`,
`q(0) ≠ 0`, `Dsp : SplitData sigma`. -/
theorem split_range_basis_card_eq {p : ℕ} {sigma : Subst (p + 1)} (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    Nonempty (Module.Basis (Fin p) ℤ (LinearMap.range Dsp.P.mulVecLin)) := by
  classical
  let L : Submodule ℤ (Fin (p + 1) → ℤ) := LinearMap.range Dsp.P.mulVecLin
  obtain ⟨d, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (p + 1))) L
  have hd_eq : d = p := by
    obtain ⟨G₀, ψZ, hQ, hψG, -, -⟩ := split_outer_pure Dsp hpq hq0
    let e : (Fin d ⊕ Unit) → (Fin (p + 1) → ℤ) :=
      Sum.elim (fun r => (B r).1) (fun _ => G₀)
    have he_li : LinearIndependent ℤ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hG : c (Sum.inr ()) = 0 := by
        have hdot : ψZ ⬝ᵥ (∑ x : Fin d ⊕ Unit, c x • e x) = 0 := by
          rw [hc, dotProduct_zero]
        have hsum_u : ∑ u : Unit, c (Sum.inr u) • e (Sum.inr u) = c (Sum.inr ()) • G₀ := by
          rw [Fintype.sum_unique]; rfl
        rw [Fintype.sum_sum_type, hsum_u, dotProduct_add, dotProduct_smul] at hdot
        have hL0 : ψZ ⬝ᵥ (∑ r : Fin d, c (Sum.inl r) • (B r).1) = 0 := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ => ?_
          obtain ⟨w, hw⟩ := (B r).2
          have hP : ψZ ᵥ* Dsp.P = 0 := by
            have h1 : Dsp.P = 1 - Matrix.vecMulVec G₀ ψZ := by
              have := congrArg (fun M => 1 - M) hQ; simp at this; exact this
            rw [h1, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, hψG, one_smul,
              sub_self]
          have h0 : ψZ ⬝ᵥ (B r).1 = 0 := by
            rw [← hw]; change ψZ ⬝ᵥ (Dsp.P *ᵥ w) = 0
            rw [Matrix.dotProduct_mulVec, hP, zero_dotProduct]
          have hr : ∑ i, ψZ i * (c (Sum.inl r) * (B r).1 i) = c (Sum.inl r) * (ψZ ⬝ᵥ (B r).1) := by
            simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hr, h0, mul_zero]
        have hL0' : ψZ ⬝ᵥ (∑ r : Fin d, c (Sum.inl r) • e (Sum.inl r)) = 0 := hL0
        rw [hL0', zero_add] at hdot
        change c (Sum.inr ()) * (ψZ ⬝ᵥ G₀) = 0 at hdot
        rw [hψG, mul_one] at hdot; exact hdot
      have hsum_u : ∑ u : Unit, c (Sum.inr u) • e (Sum.inr u) = c (Sum.inr ()) • G₀ := by
        rw [Fintype.sum_unique]; rfl
      rw [Fintype.sum_sum_type, hsum_u, hG, zero_smul, add_zero] at hc
      have hL_sum : (∑ r : Fin d, c (Sum.inl r) • B r : L) = 0 := by
        apply Subtype.ext
        simpa [e, AddSubmonoidClass.coe_finsetSum] using hc
      have hB_li := Fintype.linearIndependent_iff.mp B.linearIndependent (fun r => c (Sum.inl r)) hL_sum
      intro x; rcases x with r | u
      · exact hB_li r
      · cases u; exact hG
    have he_sp : ⊤ ≤ Submodule.span ℤ (Set.range e) := by
      intro v _
      have hv_split : v = Dsp.P *ᵥ v + (ψZ ⬝ᵥ v) • G₀ := by
        have h1 : (1 - Dsp.P) *ᵥ v = (ψZ ⬝ᵥ v) • G₀ := by
          rw [hQ]; ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
        ext i; have := congrFun h1 i; simp at this ⊢; linarith
      rw [hv_split]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
      have hPv : (⟨Dsp.P *ᵥ v, ⟨v, rfl⟩⟩ : L) ∈ Submodule.span ℤ (Set.range B) := by
        rw [B.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hPv
      obtain ⟨c, hc⟩ := hPv
      have hval : Dsp.P *ᵥ v = ∑ r : Fin d, c r • e (Sum.inl r) := by
        have h := congrArg Subtype.val hc
        simpa [e, AddSubmonoidClass.coe_finsetSum] using h.symm
      rw [hval]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl r, rfl⟩)
    let Bfull : Module.Basis (Fin d ⊕ Unit) ℤ (Fin (p + 1) → ℤ) :=
      Module.Basis.mk he_li he_sp
    have hcard := Module.finrank_eq_card_basis Bfull
    rw [Module.finrank_fin_fun] at hcard
    simp at hcard
    omega
  subst hd_eq
  exact ⟨B⟩

/-- Helper: Build the ring isomorphism `Dsp.projLau.range ≃+* AddMonoidAlgebra ℤ (Fin p → ℤ)`
plus the expressing matrix `Cmat` writing `stdBinom p r = ∑_a Cmat r a * wA a` and `stdAug`
compatibility. -/
theorem projLau_range_iso_std {p : ℕ} {sigma : Subst (p + 1)} (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    ∃ (eRA : Dsp.projLau.range ≃+* AddMonoidAlgebra ℤ (Fin p → ℤ))
      (Cmat : Fin p → Fin (p + 1) → AddMonoidAlgebra ℤ (Fin p → ℤ)),
      (∀ x : Dsp.projLau.range, stdAug p (eRA x) = aug x.1) ∧
      (∀ r : Fin p, stdBinom p r =
        ∑ a : Fin (p + 1), Cmat r a * eRA ⟨bdRow Dsp a, ⟨bdRow Dsp a, by
          simp only [bdRow, map_sub, map_one, projLau_idem]⟩⟩) := by
  classical
  let L : Submodule ℤ (Fin (p + 1) → ℤ) := LinearMap.range Dsp.P.mulVecLin
  obtain ⟨B⟩ := split_range_basis_card_eq Dsp hpq hq0
  let eL : L ≃+ (Fin p → ℤ) := B.equivFun.toAddEquiv
  let A := AddMonoidAlgebra ℤ (Fin p → ℤ)
  let R := Dsp.projLau.range
  have hmem_L : ∀ v : Fin (p + 1) → ℤ, v ∈ L ↔ Dsp.P *ᵥ v = v := fun v => by
    constructor
    · rintro ⟨w, rfl⟩; change Dsp.P *ᵥ (Dsp.P *ᵥ w) = Dsp.P *ᵥ w
      rw [Matrix.mulVec_mulVec, Dsp.idem]
    · intro hv; exact ⟨v, hv⟩
  let incl : AddMonoidAlgebra ℤ L →+* Lau (p + 1) :=
    AddMonoidAlgebra.mapDomainRingHom ℤ L.subtype.toAddMonoidHom
  have hincl_single : ∀ (w : L) (c : ℤ),
      incl (AddMonoidAlgebra.single w c) = AddMonoidAlgebra.single w.1 c := fun w c => by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single w c) = _
    exact AddMonoidAlgebra.mapDomain_single
  have hmem_R : ∀ f : Lau (p + 1), f ∈ R ↔ ∀ v ∈ f.coeff.support, v ∈ L := fun f => by
    constructor
    · rintro ⟨g, rfl⟩ v hv
      exact (hmem_L v).mpr (Dsp.projLau_support (Finsupp.mem_support_iff.mp hv))
    · intro h
      refine ⟨f, ?_⟩
      conv_lhs => rw [expand f]
      conv_rhs => rw [expand f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [SplitData.projLau_single, (hmem_L v).mp (h v hv)]
  have hincl_mem : ∀ f : AddMonoidAlgebra ℤ L, incl f ∈ R := fun f => by
    rw [hmem_R]; intro v hv
    have hv' := Finsupp.mapDomain_support hv
    rw [Finset.mem_image] at hv'
    obtain ⟨u, _, rfl⟩ := hv'; exact u.2
  let eRL : AddMonoidAlgebra ℤ L ≃+* R :=
    RingEquiv.ofBijective (incl.codRestrict R hincl_mem)
      ⟨fun f₁ f₂ h => AddMonoidAlgebra.mapDomain_injective Subtype.val_injective (congrArg Subtype.val h),
       fun f => by
         have hsupp := (hmem_R f.1).mp f.2
         let g : AddMonoidAlgebra ℤ L :=
           ∑ v ∈ f.1.coeff.support.attach, AddMonoidAlgebra.single ⟨v.1, hsupp v.1 v.2⟩ (f.1.coeff v.1)
         refine ⟨g, Subtype.ext ?_⟩
         change incl g = f.1
         simp only [g, map_sum, hincl_single]
         conv_rhs => rw [expand f.1]
         exact Finset.sum_attach f.1.coeff.support (fun v => AddMonoidAlgebra.single v (f.1.coeff v))⟩
  let eLA : AddMonoidAlgebra ℤ L ≃+* A := AddMonoidAlgebra.mapDomainRingEquiv ℤ eL
  let eRA : R ≃+* A := eRL.symm.trans eLA
  have haug_compat : ∀ x : R, stdAug p (eRA x) = aug x.1 := by
    intro x
    obtain ⟨g, rfl⟩ := eRL.surjective x
    have h1 : eRA (eRL g) = eLA g := by simp [eRA]
    rw [h1]; clear h1
    induction g using AddMonoidAlgebra.induction_on with
    | of w =>
      rw [AddMonoidAlgebra.of_apply]
      change stdAug p (eLA (AddMonoidAlgebra.single w 1)) = aug (eRL (AddMonoidAlgebra.single w 1)).1
      have h2 : eLA (AddMonoidAlgebra.single w (1 : ℤ)) = AddMonoidAlgebra.single (eL w) 1 := by
        change AddMonoidAlgebra.mapDomain eL (AddMonoidAlgebra.single w 1) = _
        exact AddMonoidAlgebra.mapDomain_single
      have h3 : (eRL (AddMonoidAlgebra.single w (1 : ℤ))).1 = AddMonoidAlgebra.single w.1 1 :=
        hincl_single w 1
      rw [h2, h3, stdAug_single]
      exact (aug_mon w.1).symm
    | add a b ha hb =>
      have hval : (eRL (a + b)).1 = (eRL a).1 + (eRL b).1 := by
        rw [map_add]; rfl
      rw [hval, map_add, map_add, map_add, ha, hb]
    | smul c a ha =>
      have hval : (eRL (c • a)).1 = c • (eRL a).1 := by
        rw [map_zsmul]; rfl
      rw [hval, map_zsmul, map_zsmul, map_zsmul, ha]
  have fw : ∀ a, Dsp.projLau (bdRow Dsp a) = bdRow Dsp a := fun a => by
    simp only [bdRow, map_sub, map_one, projLau_idem]
  let wA : Fin (p + 1) → A := fun a => eRA ⟨bdRow Dsp a, ⟨bdRow Dsp a, fw a⟩⟩
  have hbasis_comb : ∀ r : Fin p, ∃ C : Fin (p + 1) → A, stdBinom p r = ∑ a : Fin (p + 1), C a * wA a := by
    intro r
    obtain ⟨v, hv⟩ := (B r).2
    have hPe_eq : ∀ a : Fin (p + 1),
        wA a = AddMonoidAlgebra.single (eL ⟨Dsp.P *ᵥ Pi.single a 1, ⟨Pi.single a 1, rfl⟩⟩) 1 - 1 := by
      intro a
      have h1 : eRL (AddMonoidAlgebra.single ⟨Dsp.P *ᵥ Pi.single a 1, ⟨Pi.single a 1, rfl⟩⟩ (1 : ℤ) - 1) =
          ⟨bdRow Dsp a, ⟨bdRow Dsp a, fw a⟩⟩ := by
        apply Subtype.ext
        change incl (AddMonoidAlgebra.single _ 1 - 1) = bdRow Dsp a
        rw [map_sub, map_one, hincl_single]
        change AddMonoidAlgebra.single (Dsp.P *ᵥ Pi.single a 1) 1 - 1 =
          Dsp.projLau (mon (Pi.single a 1)) - 1
        rw [Dsp.projLau_mon]; rfl
      dsimp only [wA]
      rw [← h1]
      change eLA (eRL.symm (eRL _)) = _
      rw [eRL.symm_apply_apply, map_sub, map_one]
      change AddMonoidAlgebra.mapDomain eL (AddMonoidAlgebra.single _ 1) - 1 = _
      rw [AddMonoidAlgebra.mapDomain_single]
    have hBr_sum : eL (B r) = ∑ a : Fin (p + 1), (v a) • eL ⟨Dsp.P *ᵥ Pi.single a 1, ⟨Pi.single a 1, rfl⟩⟩ := by
      have hL_eq : B r = ∑ a : Fin (p + 1), (v a) • (⟨Dsp.P *ᵥ Pi.single a 1, ⟨Pi.single a 1, rfl⟩⟩ : L) := by
        apply Subtype.ext
        rw [← hv]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        change Dsp.P *ᵥ v = ∑ a : Fin (p + 1), v a • (Dsp.P *ᵥ Pi.single a 1)
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : (Pi.single a (v a) : Fin (p + 1) → ℤ) = v a • Pi.single a 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, Matrix.mulVec_smul]
      rw [hL_eq, map_sum]
      refine Finset.sum_congr rfl fun a _ => map_zsmul eL (v a) _
    have heL_Br : eL (B r) = Pi.single r (1 : ℤ) := by
      change B.equivFun (B r) = Pi.single r 1
      ext s; simp [B.equivFun_self, Pi.single_apply, eq_comm]
    have hzsmul_dvd : ∀ (u : Fin p → ℤ) (k : ℤ),
        ∃ q : A, AddMonoidAlgebra.single (k • u) (1 : ℤ) - 1 = q * (AddMonoidAlgebra.single u (1 : ℤ) - 1) := by
      intro u k
      have hnat : ∀ n : ℕ, ∃ q : A,
          AddMonoidAlgebra.single ((n : ℤ) • u) (1 : ℤ) - 1 = q * (AddMonoidAlgebra.single u (1 : ℤ) - 1) := by
        intro n; induction n with
        | zero =>
          exact ⟨0, by simp [← AddMonoidAlgebra.one_def]⟩
        | succ n ih =>
          obtain ⟨q, hq⟩ := ih
          refine ⟨q + AddMonoidAlgebra.single ((n : ℤ) • u) 1, ?_⟩
          rw [add_mul, ← hq, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul]
          have he : (n : ℤ) • u + u = ((n + 1 : ℕ) : ℤ) • u := by push_cast; rw [add_smul, one_smul]
          rw [he]; ring
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact hnat n
      · obtain ⟨q, hq⟩ := hnat n
        refine ⟨-AddMonoidAlgebra.single ((-(n : ℤ)) • u) 1 * q, ?_⟩
        have hmul : AddMonoidAlgebra.single ((-(n : ℤ)) • u) (1 : ℤ) *
            AddMonoidAlgebra.single ((n : ℤ) • u) (1 : ℤ) = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, one_mul, ← add_smul, neg_add_cancel, zero_smul,
            ← AddMonoidAlgebra.one_def]
        calc AddMonoidAlgebra.single (-(n : ℤ) • u) (1 : ℤ) - 1
            = -AddMonoidAlgebra.single ((-(n : ℤ)) • u) (1 : ℤ) *
                (AddMonoidAlgebra.single ((n : ℤ) • u) (1 : ℤ) - 1) := by
              rw [neg_mul, mul_sub, mul_one, hmul]; simp [neg_smul]
          _ = (-AddMonoidAlgebra.single ((-(n : ℤ)) • u) 1 * q) * (AddMonoidAlgebra.single u 1 - 1) := by
              rw [hq]; ring
    let u : Fin (p + 1) → (Fin p → ℤ) := fun a => eL ⟨Dsp.P *ᵥ Pi.single a 1, ⟨Pi.single a 1, rfl⟩⟩
    have htel : ∀ s : Finset (Fin (p + 1)), ∃ C : Fin (p + 1) → A,
        AddMonoidAlgebra.single (∑ a ∈ s, (v a) • u a) (1 : ℤ) - 1 =
          ∑ a ∈ s, C a * (AddMonoidAlgebra.single (u a) (1 : ℤ) - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨0, by simp [← AddMonoidAlgebra.one_def]⟩
      | insert a s ha ih =>
        obtain ⟨C, hC⟩ := ih
        obtain ⟨qa, hqa⟩ := hzsmul_dvd (u a) (v a)
        refine ⟨fun b => if b = a then AddMonoidAlgebra.single (∑ c ∈ s, (v c) • u c) 1 * qa else C b, ?_⟩
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [↓reduceIte]
        have hrest : ∑ b ∈ s, (if b = a then AddMonoidAlgebra.single (∑ c ∈ s, (v c) • u c) 1 * qa else C b) *
            (AddMonoidAlgebra.single (u b) 1 - 1) =
            ∑ b ∈ s, C b * (AddMonoidAlgebra.single (u b) 1 - 1) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : b ≠ a := fun h => ha (h ▸ hb)
            rw [if_neg hne]
        rw [hrest, ← hC]
        have hmul : AddMonoidAlgebra.single ((v a) • u a + ∑ c ∈ s, (v c) • u c) (1 : ℤ) =
            AddMonoidAlgebra.single (∑ c ∈ s, (v c) • u c) (1 : ℤ) *
              AddMonoidAlgebra.single ((v a) • u a) (1 : ℤ) := by
          rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
        rw [hmul]
        have hqa' : AddMonoidAlgebra.single ((v a) • u a) (1 : ℤ) =
            1 + qa * (AddMonoidAlgebra.single (u a) 1 - 1) := by linear_combination hqa
        rw [hqa']; ring
    obtain ⟨C, hC⟩ := htel Finset.univ
    refine ⟨C, ?_⟩
    change AddMonoidAlgebra.single (Pi.single r 1) 1 - 1 = _
    rw [← heL_Br, hBr_sum, hC]
    exact Finset.sum_congr rfl fun a _ => by rw [hPe_eq a]
  choose Cmat hCmat using hbasis_comb
  exact ⟨eRA, Cmat, haug_compat, hCmat⟩

/-- Helper: `mu sigma 1` restricted to `Dsp.projLau.range` is injective. -/
theorem projLau_range_mu_one_inj {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    (f : Lau n) (hf : Dsp.projLau f = f) (h0 : mu sigma 1 f = 0) : f = 0 := by
  have hM_inj : ∀ v₁ v₂ : Fin n → ℤ, Dsp.P *ᵥ v₁ = v₁ → Dsp.P *ᵥ v₂ = v₂ →
      sigma.mat *ᵥ v₁ = sigma.mat *ᵥ v₂ → v₁ = v₂ := by
    intro v₁ v₂ hP₁ hP₂ hM
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0; funext i; exact Fin.elim0 i
    let φM : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
      RingHom.mapMatrix (Int.castRingHom ℚ)
    let MQ : Matrix (Fin n) (Fin n) ℚ := φM sigma.mat
    let PQ : Matrix (Fin n) (Fin n) ℚ := φM Dsp.P
    let WQ : Matrix (Fin n) (Fin n) ℚ := φM Dsp.W
    have hPQ_comm : PQ * MQ = MQ * PQ := by
      have h := congrArg φM Dsp.comm
      simpa only [PQ, MQ, map_mul] using h
    have hPQ_ghost : MQ ^ n * (1 - PQ) = 0 := by
      have h := congrArg φM Dsp.ghost
      simpa only [PQ, MQ, map_mul, map_pow, map_sub, map_one, map_zero] using h
    have hPQ_perron : (Dsp.N : ℚ) • PQ = MQ ^ n * WQ := by
      have h := congrArg φM Dsp.perron
      rw [map_zsmul, map_mul, map_pow] at h
      have hsm : Dsp.N • PQ = (Dsp.N : ℚ) • PQ := by
        ext i j; simp [zsmul_eq_mul]
      rw [← hsm]; exact h
    let V : Submodule ℚ (Fin n → ℚ) := LinearMap.range PQ.mulVecLin
    let f : V →ₗ[ℚ] V :=
      (MQ.mulVecLin.comp V.subtype).codRestrict V fun ⟨v, x, hx⟩ => by
        refine ⟨MQ *ᵥ x, ?_⟩
        change PQ *ᵥ (MQ *ᵥ x) = MQ *ᵥ v
        rw [← hx]
        change PQ *ᵥ (MQ *ᵥ x) = MQ *ᵥ (PQ *ᵥ x)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPQ_comm]
    have hf_pow : ∀ (k : ℕ) (x : V), ((f ^ k) x).1 = (MQ ^ k) *ᵥ x.1 := fun k => by
      induction k with
      | zero => intro x; simp [pow_zero]
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply]
        change MQ *ᵥ ((f ^ k) x).1 = _
        rw [ih x, Matrix.mulVec_mulVec, ← pow_succ']
    have hfn_surj : Function.Surjective (f ^ n) := by
      rintro ⟨y, x, rfl⟩
      have hN0 : (Dsp.N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr Dsp.N0
      let u : V := ⟨(Dsp.N : ℚ)⁻¹ • (PQ *ᵥ (WQ *ᵥ x)),
        ⟨(Dsp.N : ℚ)⁻¹ • (WQ *ᵥ x), by
          change PQ *ᵥ ((Dsp.N : ℚ)⁻¹ • (WQ *ᵥ x)) = _
          rw [Matrix.mulVec_smul]⟩⟩
      refine ⟨u, Subtype.ext ?_⟩
      rw [hf_pow n u]
      have hMnP : MQ ^ n * PQ = MQ ^ n := by
        have h := hPQ_ghost
        rw [mul_sub, mul_one, sub_eq_zero] at h
        exact h.symm
      change (MQ ^ n) *ᵥ ((Dsp.N : ℚ)⁻¹ • (PQ *ᵥ (WQ *ᵥ x))) = PQ *ᵥ x
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMnP, Matrix.mulVec_mulVec, ← hPQ_perron,
        Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hN0, one_smul]
    have hfn_inj : Function.Injective (f ^ n) :=
      LinearMap.injective_iff_surjective.mpr hfn_surj
    have hsub : sigma.mat *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hM, sub_self]
    have hP : Dsp.P *ᵥ (v₁ - v₂) = v₁ - v₂ := by rw [Matrix.mulVec_sub, hP₁, hP₂]
    let wQ : Fin n → ℚ := fun i => ((v₁ i - v₂ i : ℤ) : ℚ)
    have hPQw : PQ *ᵥ wQ = wQ := by
      ext i
      have hi := congrFun hP i
      have hcast := congrArg (Int.castRingHom ℚ) hi
      simpa [PQ, φM, wQ, Matrix.mulVec, dotProduct, map_sum, map_mul] using hcast
    have hMQw : MQ *ᵥ wQ = 0 := by
      ext i
      have hi := congrFun hsub i
      have hcast := congrArg (Int.castRingHom ℚ) hi
      simpa [MQ, φM, wQ, Matrix.mulVec, dotProduct, map_sum, map_mul] using hcast
    let wV : V := ⟨wQ, ⟨wQ, hPQw⟩⟩
    have hfw0 : f wV = 0 := Subtype.ext hMQw
    have hfnw0 : (f ^ n) wV = 0 := by
      have hstep : ∀ k : ℕ, 0 < k → (f ^ k) wV = 0 := fun k hk => by
        cases k with
        | zero => omega
        | succ m => rw [pow_succ, Module.End.mul_apply, hfw0, map_zero]
      exact hstep n hnpos
    have hwV0 : wV = 0 := hfn_inj (hfnw0.trans (map_zero _).symm)
    ext i
    have hi : ((v₁ i - v₂ i : ℤ) : ℚ) = 0 := congrFun (congrArg Subtype.val hwV0) i
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp hi)
  apply AddMonoidAlgebra.ext; refine Finsupp.ext fun v => ?_
  by_cases hv : v ∈ f.coeff.support
  · have hPv : Dsp.P *ᵥ v = v := Dsp.projLau_support (by rw [hf]; exact Finsupp.mem_support_iff.mp hv)
    have hcoeff0 : (mu sigma 1 f).coeff (sigma.mat *ᵥ v) = 0 := by rw [h0]; rfl
    have hexp : mu sigma 1 f = ∑ w ∈ f.coeff.support, AddMonoidAlgebra.single (sigma.mat *ᵥ w) (f.coeff w) := by
      conv_lhs => rw [expand f, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mu_single, pow_one]
    rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v] at hcoeff0
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at hcoeff0
      exact hcoeff0
    · intro w hw hne
      have hPw : Dsp.P *ᵥ w = w := Dsp.projLau_support (by rw [hf]; exact Finsupp.mem_support_iff.mp hw)
      have hMw : sigma.mat *ᵥ w ≠ sigma.mat *ᵥ v := fun h => hne (hM_inj w v hPw hPv h)
      simp [AddMonoidAlgebra.coeff_single, hMw]
    · intro hnot; exact absurd hv hnot
  · exact Finsupp.notMem_support_iff.mp hv

/-- **Dimension-free Integral Wedge Decomposition (`ALL p ≥ 2`, `∀ q(0) ≠ 0`, ZERO denominators)**:
`D.Φhat i j = bdRow Dsp i * η j - η i * bdRow Dsp j` with `η a ∈ Dsp.projLau.range`. -/
theorem all_p_wedge_decomp {p : ℕ} (hp2 : 2 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ η : Fin (p + 1) → Lau (p + 1),
      (∀ a, Dsp.projLau (η a) = η a) ∧
      (∀ i j, D.Φhat i j = bdRow Dsp i * η j - η i * bdRow Dsp j) := by
  classical
  obtain ⟨-, -, -, -, -, hΦ_ev0, -⟩ :=
    all_p_r_ev_eq_q0_and_Φhat_ev_zero hp2 pisot lengths Dsp hpq hq0 D
  have hplucker := all_p_plucker_three_term hp2 pisot lengths Dsp hpq hq0 D
  obtain ⟨eRA, Cmat, haug_compat, hCmat⟩ := projLau_range_iso_std Dsp hpq hq0
  let A := AddMonoidAlgebra ℤ (Fin p → ℤ)
  let R := Dsp.projLau.range
  let toR : ∀ f : Lau (p + 1), Dsp.projLau f = f → R := fun f hf => ⟨f, ⟨f, hf⟩⟩
  have hfixR : ∀ x : R, Dsp.projLau x.1 = x.1 := fun x => by
    rcases x with ⟨f, g, hg⟩; dsimp only; rw [← hg, projLau_idem]
  have fw : ∀ a, Dsp.projLau (bdRow Dsp a) = bdRow Dsp a := fun a => by
    simp only [bdRow, map_sub, map_one, projLau_idem]
  let wA : Fin (p + 1) → A := fun a => eRA (toR (bdRow Dsp a) (fw a))
  let ΦA : Matrix (Fin (p + 1)) (Fin (p + 1)) A := fun i j => eRA (toR (D.Φhat i j) (D.fΦ i j))
  have hΦA_skew : ∀ a b, ΦA b a = -ΦA a b := fun a b => by
    have h := congrFun (congrFun D.skew a) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have hR : toR (D.Φhat b a) (D.fΦ b a) = -toR (D.Φhat a b) (D.fΦ a b) := Subtype.ext h
    simp only [ΦA, hR, map_neg]
  have h2neA : (2 : A) ≠ 0 := by
    intro h0
    have h := congrArg (stdAug p) h0
    rw [map_ofNat, map_zero] at h
    omega
  have hΦA_diag : ∀ a, ΦA a a = 0 := fun a => by
    have h := hΦA_skew a a
    have h2 : (2 : A) * ΦA a a = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left h2neA
  have hΦA_aug : ∀ a b, stdAug p (ΦA a b) = 0 := fun a b => by
    rw [haug_compat]
    have h0 := hΦ_ev0 a b
    have hev : ((aug (D.Φhat a b) : ℤ) : ℝ) = taylorCoeff ell 0 (D.Φhat a b) := by
      rw [taylorCoeff_zero_idx, ← ev_one_eq_aug]
    rw [h0] at hev
    exact_mod_cast hev
  have hΦA_plucker : ∀ i j k, wA i * ΦA j k + wA j * ΦA k i + wA k * ΦA i j = 0 := fun i j k => by
    have hR : toR (bdRow Dsp i) (fw i) * toR (D.Φhat j k) (D.fΦ j k) +
        toR (bdRow Dsp j) (fw j) * toR (D.Φhat k i) (D.fΦ k i) +
        toR (bdRow Dsp k) (fw k) * toR (D.Φhat i j) (D.fΦ i j) = 0 := Subtype.ext (hplucker i j k)
    simpa [wA, ΦA] using congrArg eRA hR
  let Vmat : Fin p → Fin (p + 1) → A := fun r j => ∑ a : Fin (p + 1), Cmat r a * ΦA a j
  let Ψ : Matrix (Fin p) (Fin p) A := fun r s => ∑ j : Fin (p + 1), Vmat r j * Cmat s j
  have hΨ_skew : ∀ r s, Ψ s r = -Ψ r s := fun r s => by
    change (∑ j : Fin (p + 1), (∑ a : Fin (p + 1), Cmat s a * ΦA a j) * Cmat r j) =
      -(∑ j : Fin (p + 1), (∑ a : Fin (p + 1), Cmat r a * ΦA a j) * Cmat s j)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hΦA_skew b a]; ring
  have hΨ_diag : ∀ r, Ψ r r = 0 := fun r => by
    have h := hΨ_skew r r
    have h2 : (2 : A) * Ψ r r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left h2neA
  have hΨ_aug : ∀ r s, stdAug p (Ψ r s) = 0 := fun r s => by
    simp only [Ψ, Vmat, map_sum, map_mul, hΦA_aug, mul_zero, zero_mul, Finset.sum_const_zero]
  have hV_rel : ∀ r s j, stdBinom p r * Vmat s j - stdBinom p s * Vmat r j = -(wA j * Ψ r s) := by
    intro r s j
    have hL1 : stdBinom p r * Vmat s j =
        ∑ a : Fin (p + 1), ∑ b : Fin (p + 1), Cmat r a * Cmat s b * (wA a * ΦA b j) := by
      rw [hCmat r]; dsimp only [Vmat]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hL2 : stdBinom p s * Vmat r j =
        ∑ a : Fin (p + 1), ∑ b : Fin (p + 1), Cmat r a * Cmat s b * (wA b * ΦA a j) := by
      rw [hCmat s]; dsimp only [Vmat]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hR1 : -(wA j * Ψ r s) =
        ∑ a : Fin (p + 1), ∑ b : Fin (p + 1), -(Cmat r a * Cmat s b * (wA j * ΦA a b)) := by
      change -(wA j * ∑ b : Fin (p + 1), (∑ a : Fin (p + 1), Cmat r a * ΦA a b) * Cmat s b) = _
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hL1, hL2, hR1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hp := hΦA_plucker a b j
    rw [hΦA_skew a j] at hp
    linear_combination Cmat r a * Cmat s b * hp
  have hΨ_plucker : ∀ r s t, stdBinom p r * Ψ s t + stdBinom p s * Ψ t r + stdBinom p t * Ψ r s = 0 := by
    intro r s t
    have hsum : ∑ j : Fin (p + 1), (stdBinom p r * Vmat s j - stdBinom p s * Vmat r j) * Cmat t j =
        ∑ j : Fin (p + 1), (-(wA j * Ψ r s)) * Cmat t j :=
      Finset.sum_congr rfl fun j _ => by rw [hV_rel r s j]
    have hLHS : ∑ j : Fin (p + 1), (stdBinom p r * Vmat s j - stdBinom p s * Vmat r j) * Cmat t j =
        stdBinom p r * Ψ s t - stdBinom p s * Ψ r t := by
      simp only [sub_mul, Finset.sum_sub_distrib, Ψ, Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_ <;>
        refine Finset.sum_congr rfl fun j _ => by ring
    have hRHS : ∑ j : Fin (p + 1), (-(wA j * Ψ r s)) * Cmat t j = -(stdBinom p t * Ψ r s) := by
      rw [hCmat t, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hLHS, hRHS] at hsum
    rw [hΨ_skew r t]
    linear_combination hsum
  obtain ⟨ξ, hξ⟩ := addMonoidAlgebra_skew_wedge hp2 Ψ hΨ_skew hΨ_diag hΨ_aug hΨ_plucker
  let r0 : Fin p := ⟨0, by omega⟩
  let r1 : Fin p := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have hV_prop : ∀ r s j, stdBinom p r * (Vmat s j + wA j * ξ s) =
      stdBinom p s * (Vmat r j + wA j * ξ r) := fun r s j => by
    have h := hV_rel r s j
    rw [hξ r s] at h
    linear_combination h
  have hdvd_η : ∀ j : Fin (p + 1), stdBinom p r0 ∣ Vmat r0 j + wA j * ξ r0 := fun j => by
    have h := hV_prop r0 r1 j
    exact stdBinom_dvd_of_dvd_mul_left hr01 ⟨Vmat r1 j + wA j * ξ r1, h.symm⟩
  choose ηA hηA using hdvd_η
  have hΦA_wedge : ∀ i j, ΦA i j = wA i * ηA j - ηA i * wA j := by
    intro i j
    have h0ne : stdBinom p r0 ≠ 0 := (prime_stdBinom r0).ne_zero
    have hmul : stdBinom p r0 * ΦA i j = stdBinom p r0 * (wA i * ηA j - ηA i * wA j) := by
      have hsum : ∑ a : Fin (p + 1), Cmat r0 a * (wA a * ΦA i j + wA i * ΦA j a + wA j * ΦA a i) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hΦA_plucker a i j, mul_zero]
      have hexp : ∑ a : Fin (p + 1), Cmat r0 a * (wA a * ΦA i j + wA i * ΦA j a + wA j * ΦA a i) =
          stdBinom p r0 * ΦA i j - wA i * Vmat r0 j + wA j * Vmat r0 i := by
        simp only [mul_add, Finset.sum_add_distrib, hCmat r0, Vmat, Finset.sum_mul]
        have h1 : ∑ a, Cmat r0 a * (wA a * ΦA i j) = ∑ a, Cmat r0 a * wA a * ΦA i j :=
          Finset.sum_congr rfl fun a _ => by ring
        have h2 : ∑ a, Cmat r0 a * (wA i * ΦA j a) = -(wA i * ∑ a, Cmat r0 a * ΦA a j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [hΦA_skew a j]; ring
        have h3 : ∑ a, Cmat r0 a * (wA j * ΦA a i) = wA j * ∑ a, Cmat r0 a * ΦA a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, h2, h3]; ring
      rw [hexp] at hsum
      linear_combination hsum + wA i * hηA j - wA j * hηA i
    exact mul_left_cancel₀ h0ne hmul
  let η : Fin (p + 1) → Lau (p + 1) := fun a => (eRA.symm (ηA a)).val
  refine ⟨η, fun a => hfixR (eRA.symm (ηA a)), fun i j => ?_⟩
  have hR : toR (D.Φhat i j) (D.fΦ i j) =
      toR (bdRow Dsp i) (fw i) * eRA.symm (ηA j) - eRA.symm (ηA i) * toR (bdRow Dsp j) (fw j) := by
    apply eRA.injective
    simpa [ΦA, wA] using hΦA_wedge i j
  exact congrArg Subtype.val hR

/-- **Dimension-free Integral Wedge Factorization & Height-Derivative Coupling (`ALL p ≥ 2`,
`k = 1`, `ALL q(0) ≠ 0`, ZERO denominators, ZERO unit/irreducibility/single-prime assumptions)**:
For any `D : AllPTrapData sigma beta ell Dsp q` (`2 ≤ p`):
- `D.Φhat i j = bdRow Dsp i * η j - η i * bdRow Dsp j`,
- `aug (η a) = m₀ * ψZ a` with `m₀ ≠ 0`,
- `(η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b))`,
- `(fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate = r • (η - γ • bdRow Dsp)`,
- `η ⬝ᵥ Dsp.projChain Y = 0` for every slow closed chain `Y`,
- `m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ) =
    (bdRow Dsp ᵥ* (Δ' - γ • 1)) ᵥ* projSubLau Dsp - D.s • (fun b => mu sigma 1 (η b))`. -/
theorem all_p_wedge_factorization {p : ℕ} (hp2 : 2 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ (G₀ ψZ : Fin (p + 1) → ℤ) (η : Fin (p + 1) → Lau (p + 1)) (γ r : Lau (p + 1))
      (m₀ : ℤ) (Δ' : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1))),
      1 - Dsp.P = Matrix.vecMulVec G₀ ψZ ∧
      ψZ ⬝ᵥ G₀ = 1 ∧ ψZ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G₀ = 0 ∧
      (∀ a, Dsp.projLau (η a) = η a) ∧
      Dsp.projLau γ = γ ∧
      Dsp.projLau r = r ∧
      r ≠ 0 ∧
      (projSubLau Dsp).det = r * D.s ∧
      taylorCoeff ell 0 r = (-1 : ℝ) ^ p * (q.coeff 0 : ℝ) ∧
      m₀ ≠ 0 ∧
      (∀ a, aug (η a) = m₀ * ψZ a) ∧
      (∀ i j, D.Φhat i j = bdRow Dsp i * η j - η i * bdRow Dsp j) ∧
      (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b)) ∧
      (fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate = r • (η - γ • bdRow Dsp) ∧
      (∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 → Slow sigma ell Y →
        η ⬝ᵥ Dsp.projChain Y = 0) ∧
      m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ) =
        (bdRow Dsp ᵥ* (Δ' - γ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1))))) ᵥ*
          projSubLau Dsp - D.s • (fun b => mu sigma 1 (η b)) := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil : GhostsDie sigma ell := ghostsDie_of_pisot pisot lengths
  obtain ⟨G₀, ψZ, hQ, hψG, hψM, hMG⟩ := split_outer_pure Dsp hpq hq0
  obtain ⟨r, fr, hr_ne, hfac, hr_ev0, -, hΦ_ev1⟩ :=
    all_p_r_ev_eq_q0_and_Φhat_ev_zero hp2 pisot lengths Dsp hpq hq0 D
  obtain ⟨η, fη, hΦ_wedge⟩ := all_p_wedge_decomp hp2 pisot lengths Dsp hpq hq0 D
  obtain ⟨eRA, Cmat, haug_compat, hCmat⟩ := projLau_range_iso_std Dsp hpq hq0
  let R := Dsp.projLau.range
  let toR : ∀ f : Lau (p + 1), Dsp.projLau f = f → R := fun f hf => ⟨f, ⟨f, hf⟩⟩
  have hfixR : ∀ x : R, Dsp.projLau x.1 = x.1 := fun x => by
    rcases x with ⟨f, g, hg⟩; dsimp only; rw [← hg, projLau_idem]
  have fw : ∀ a, Dsp.projLau (bdRow Dsp a) = bdRow Dsp a := fun a => by
    simp only [bdRow, map_sub, map_one, projLau_idem]
  -- Deduce `η ᵥ* A_P = D.s • μ₁(η) + γ • μ₁(w_P)` via `mu_isRelPrime_of_proj` on `(u₀, u₁)`:
  let δ : Fin (p + 1) → Lau (p + 1) :=
    fun b => (η ᵥ* projSubLau Dsp) b - D.s * mu sigma 1 (η b)
  have fδ : ∀ b, Dsp.projLau (δ b) = δ b := fun b => by
    simp only [δ, Matrix.vecMul, dotProduct, map_sub, map_sum, map_mul, fη, D.fs,
      projLau_mu_one_comm, projSubLau, projLau_idem]
  have hμw_δ : ∀ i j : Fin (p + 1),
      mu sigma 1 (bdRow Dsp i) * δ j = mu sigma 1 (bdRow Dsp j) * δ i := by
    intro i j
    have hcong := congrFun (congrFun D.congruence i) j
    have hwt_A : ∀ k : Fin (p + 1), (bdRow Dsp ᵥ* projSubLau Dsp) k = mu sigma 1 (bdRow Dsp k) :=
      fun k => by
        have h := projLau_bd_row_projSubLau Dsp k
        simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
    have hLHS : ((projSubLau Dsp)ᵀ * D.Φhat * projSubLau Dsp) i j =
        mu sigma 1 (bdRow Dsp i) * (η ᵥ* projSubLau Dsp) j -
          (η ᵥ* projSubLau Dsp) i * mu sigma 1 (bdRow Dsp j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hΦ_wedge, Finset.sum_mul,
        sub_mul, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ l, ∑ k, projSubLau Dsp k i * (bdRow Dsp k * η l) * projSubLau Dsp l j =
          (bdRow Dsp ᵥ* projSubLau Dsp) i * (η ᵥ* projSubLau Dsp) j := by
        conv_rhs => simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ l, ∑ k, projSubLau Dsp k i * (η k * bdRow Dsp l) * projSubLau Dsp l j =
          (η ᵥ* projSubLau Dsp) i * (bdRow Dsp ᵥ* projSubLau Dsp) j := by
        conv_rhs => simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, hwt_A i, hwt_A j]
    have hRHS : (D.s • D.Φhat.map (mu sigma 1)) i j =
        D.s * (mu sigma 1 (bdRow Dsp i) * mu sigma 1 (η j) -
          mu sigma 1 (η i) * mu sigma 1 (bdRow Dsp j)) := by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hΦ_wedge, map_sub, map_mul]
    rw [hLHS, hRHS] at hcong
    dsimp only [δ]
    linear_combination hcong
  have : UniqueFactorizationMonoid R := ufd_projLau_range Dsp
  let r0 : Fin p := ⟨0, by omega⟩
  let r1 : Fin p := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  let u0R : R := eRA.symm (stdBinom p r0)
  let u1R : R := eRA.symm (stdBinom p r1)
  have hu_cop : IsRelPrime u0R u1R := by
    have hcopA := isRelPrime_stdBinom hr01
    intro z hz0 hz1
    have h0 : eRA z ∣ stdBinom p r0 := by simpa [u0R] using map_dvd eRA hz0
    have h1 : eRA z ∣ stdBinom p r1 := by simpa [u1R] using map_dvd eRA hz1
    have hzu := hcopA h0 h1
    simpa using hzu.map eRA.symm
  have hpq1 : sigma.mat.charpoly = Polynomial.X ^ 1 * q := by rw [pow_one]; exact hpq
  let muR : R →+* R := (mu sigma 1).restrict R R fun x ⟨y, hy⟩ =>
    ⟨mu sigma 1 x, Dsp.projLau_fix_mu (by rw [← hy, projLau_idem]) 1⟩
  have hmu_cop : IsRelPrime (muR u0R) (muR u1R) :=
    mu_isRelPrime_of_proj hb nil lengths Dsp hpq1 hq0 u0R u1R hu_cop
  let C0R : Fin (p + 1) → R := fun a => eRA.symm (Cmat r0 a)
  let C1R : Fin (p + 1) → R := fun a => eRA.symm (Cmat r1 a)
  have hu0_eq : u0R = ∑ a : Fin (p + 1), C0R a * toR (bdRow Dsp a) (fw a) := by
    apply eRA.injective
    simpa [u0R, C0R, toR] using hCmat r0
  have hu1_eq : u1R = ∑ a : Fin (p + 1), C1R a * toR (bdRow Dsp a) (fw a) := by
    apply eRA.injective
    simpa [u1R, C1R, toR] using hCmat r1
  let D0R : R := ∑ a : Fin (p + 1), muR (C0R a) * toR (δ a) (fδ a)
  let D1R : R := ∑ a : Fin (p + 1), muR (C1R a) * toR (δ a) (fδ a)
  have hμw_δR : ∀ j : Fin (p + 1),
      muR u0R * toR (δ j) (fδ j) = muR (toR (bdRow Dsp j) (fw j)) * D0R := fun j => by
    apply Subtype.ext
    have hu0v : (muR u0R).val = ∑ a : Fin (p + 1), (muR (C0R a)).val * mu sigma 1 (bdRow Dsp a) := by
      have h := congrArg (fun x => (muR x).val) hu0_eq
      rw [map_sum] at h
      simp only [map_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul] at h
      exact h
    simp only [Subring.coe_mul, hu0v, D0R, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (muR (C0R a)).val * mu sigma 1 (bdRow Dsp a) * δ j =
      mu sigma 1 (bdRow Dsp j) * ((muR (C0R a)).val * δ a)
    linear_combination (muR (C0R a)).val * hμw_δ a j
  have hD_rel : muR u0R * D1R = muR u1R * D0R := by
    have h1 : muR u0R * D1R = ∑ a : Fin (p + 1), muR (C1R a) * (muR u0R * toR (δ a) (fδ a)) := by
      simp only [D1R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    simp_rw [hμw_δR]
    have h2 : muR u1R = ∑ a : Fin (p + 1), muR (C1R a) * muR (toR (bdRow Dsp a) (fw a)) := by
      simpa only [map_sum, map_mul] using congrArg muR hu1_eq
    rw [h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨γR, hγR⟩ := hmu_cop.dvd_of_dvd_mul_left ⟨D1R, hD_rel.symm⟩
  let γ : Lau (p + 1) := γR.val
  have fγ : Dsp.projLau γ = γ := hfixR γR
  have hmu_u0_ne : muR u0R ≠ 0 := by
    intro h0
    have hu0_ne : u0R ≠ 0 := fun hu => (prime_stdBinom r0).ne_zero (by
      have := congrArg eRA hu; simpa [u0R] using this)
    exact hu0_ne (Subtype.ext (projLau_range_mu_one_inj Dsp u0R.val (hfixR u0R) (congrArg Subtype.val h0)))
  have hδ_eq : ∀ j : Fin (p + 1), δ j = γ * mu sigma 1 (bdRow Dsp j) := fun j => by
    have hR : toR (δ j) (fδ j) = γR * muR (toR (bdRow Dsp j) (fw j)) := by
      apply mul_left_cancel₀ hmu_u0_ne
      rw [hμw_δR j, hγR]; ring
    exact congrArg Subtype.val hR
  have hη_eig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b)) := by
    funext b
    have hb_δ := hδ_eq b
    have hwt_b : (bdRow Dsp ᵥ* projSubLau Dsp) b = mu sigma 1 (bdRow Dsp b) := by
      have h := projLau_bd_row_projSubLau Dsp b
      simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt_b]
    dsimp only [δ] at hb_δ
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination hb_δ
  have hη_adj : (fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate = r • (η - γ • bdRow Dsp) := by
    have hmul : D.s • ((fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate) =
        D.s • (r • (η - γ • bdRow Dsp)) := by
      calc D.s • ((fun b => mu sigma 1 (η b)) ᵥ* (projSubLau Dsp).adjugate)
          = (D.s • (fun b => mu sigma 1 (η b))) ᵥ* (projSubLau Dsp).adjugate :=
            (Matrix.smul_vecMul _ _ _).symm
        _ = ((η - γ • bdRow Dsp) ᵥ* projSubLau Dsp) ᵥ* (projSubLau Dsp).adjugate := by
            rw [← hη_eig]
        _ = (η - γ • bdRow Dsp) ᵥ* (projSubLau Dsp * (projSubLau Dsp).adjugate) := by
            rw [Matrix.vecMul_vecMul]
        _ = (projSubLau Dsp).det • (η - γ • bdRow Dsp) := by
            rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
        _ = D.s • (r • (η - γ • bdRow Dsp)) := by
            rw [hfac, mul_comm r D.s, mul_smul]
    funext a
    have ha := congrFun hmul a
    simp only [Pi.smul_apply, smul_eq_mul] at ha
    exact mul_left_cancel₀ D.hs ha
  have haug_ηM : (fun a => aug (η a)) ᵥ* sigma.mat = 0 := by
    funext b
    have hs0 : aug D.s = 0 := by
      have h0 := all_p_s_ev_zero pisot lengths Dsp D
      have hev : ((aug D.s : ℤ) : ℝ) = taylorCoeff ell 0 D.s := by
        rw [taylorCoeff_zero_idx, ← ev_one_eq_aug]
      rw [h0] at hev; exact_mod_cast hev
    have hw0 : ∀ a, aug (bdRow Dsp a) = 0 := fun a => by
      simp [bdRow, SplitData.projLau_mon, aug_mon]
    have hA0 : ∀ a, aug (projSubLau Dsp a b) = sigma.mat a b := fun a => by
      have h1 : ((aug (projSubLau Dsp a b) : ℤ) : ℝ) = taylorCoeff ell 0 (projSubLau Dsp a b) := by
        rw [taylorCoeff_zero_idx, ← ev_one_eq_aug]
      rw [taylorCoeff_zero_projSubLau lengths hb Dsp a b] at h1
      exact_mod_cast h1
    have hb := congrArg aug (congrFun hη_eig b)
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_sub, hw0, mul_zero, sub_zero, hs0, zero_mul, hA0] at hb
    exact hb
  have hη_aug_eq := eq_smul_psiZ Dsp hQ haug_ηM
  let m₀ : ℤ := (fun a => aug (η a)) ⬝ᵥ G₀
  have haug_η : ∀ a, aug (η a) = m₀ * ψZ a := fun a => by
    have h := congrFun hη_aug_eq a
    simpa [m₀, Pi.smul_apply, smul_eq_mul] using h
  have hm₀_ne : m₀ ≠ 0 := by
    intro hm0
    obtain ⟨i₀, j₀, h1ne⟩ := hΦ_ev1
    apply h1ne
    rw [hΦ_wedge i₀ j₀, taylorCoeff_sub, taylorCoeff_mul, taylorCoeff_mul]
    have hzero : ∀ a, taylorCoeff ell 0 (η a) = 0 := fun a => by
      rw [taylorCoeff_zero_idx, ev_one_eq_aug, haug_η a, hm0, zero_mul, Int.cast_zero]
    have hw0 : ∀ a, taylorCoeff ell 0 (bdRow Dsp a) = 0 := fun a => by
      rw [taylorCoeff_zero_idx, ev_one_eq_aug]
      simp [bdRow, SplitData.projLau_mon, aug_mon]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.sub_zero, Nat.sub_self, hzero, hw0, mul_zero, zero_mul, add_zero, sub_self]
  have hη_kills_slow : ∀ Y : Fin (p + 1) → Lau (p + 1), bd Y = 0 → Slow sigma ell Y →
      η ⬝ᵥ Dsp.projChain Y = 0 := by
    intro Y hY_bd hY_slow
    have hΦY := D.kills_slow Y hY_bd hY_slow
    have hwY : bdRow Dsp ⬝ᵥ Dsp.projChain Y = 0 := by rw [← projLau_bd, hY_bd, map_zero]
    have ha0_ne : bdRow Dsp D.a₀ ≠ 0 := by
      intro h0
      have hc := congrArg (taylorCoeff ell 1) h0
      have h1 : taylorCoeff ell 1 (bdRow Dsp D.a₀) = ell D.a₀ := by
        have hproj := taylorCoeff_projLau lengths hb Dsp 1 (mon (Pi.single D.a₀ 1))
        rw [Dsp.projLau_mon] at hproj
        have h1_one : taylorCoeff ell 1 (1 : Lau (p + 1)) = 0 := by
          change taylorCoeff ell 1 (mon (0 : Fin (p + 1) → ℤ)) = 0
          rw [taylorCoeff_one_idx, ev_mon, obs_zero]
        simp only [bdRow, SplitData.projLau_mon, taylorCoeff_sub, hproj, h1_one, sub_zero,
          taylorCoeff_one_idx, ev_mon, obs_single]
      have h0_tc : taylorCoeff ell 1 (0 : Lau (p + 1)) = 0 := by
        rw [taylorCoeff_one_idx, ev_zero]
      rw [h1, h0_tc] at hc
      exact (lengths.1 D.a₀).ne' hc
    have hrow : (D.Φhat *ᵥ Dsp.projChain Y) D.a₀ = bdRow Dsp D.a₀ * (η ⬝ᵥ Dsp.projChain Y) := by
      simp only [Matrix.mulVec, dotProduct, hΦ_wedge, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ j, bdRow Dsp D.a₀ * η j * Dsp.projChain Y j =
          bdRow Dsp D.a₀ * ∑ j, η j * Dsp.projChain Y j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j, η D.a₀ * bdRow Dsp j * Dsp.projChain Y j =
          η D.a₀ * (bdRow Dsp ⬝ᵥ Dsp.projChain Y) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hwY, mul_zero, sub_zero]
    have h0 := congrFun hΦY D.a₀
    rw [hrow, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha0_ne
  have hη_minus_z0 : ∀ a : Fin (p + 1), ∃ col : Fin (p + 1) → Lau (p + 1),
      η a - m₀ • ghostRow Dsp ψZ a = ∑ i : Fin (p + 1), bdRow Dsp i * col i := by
    intro a
    have fz : Dsp.projLau (ghostRow Dsp ψZ a) = ghostRow Dsp ψZ a := by
      simp only [ghostRow, map_zsmul, projLau_idem]
    have fdiff : Dsp.projLau (η a - m₀ • ghostRow Dsp ψZ a) = η a - m₀ • ghostRow Dsp ψZ a := by
      rw [map_sub, map_zsmul, fη a, fz]
    have haug0 : stdAug p (eRA (toR (η a - m₀ • ghostRow Dsp ψZ a) fdiff)) = 0 := by
      rw [haug_compat]
      change aug (η a - m₀ • ghostRow Dsp ψZ a) = 0
      rw [map_sub, map_zsmul, haug_η a]
      have hz_aug : aug (ghostRow Dsp ψZ a) = ψZ a := by
        simp [ghostRow, SplitData.projLau_mon, aug_mon]
      rw [hz_aug, zsmul_eq_mul, Int.cast_id]; ring
    obtain ⟨cA, hcA⟩ := exists_stdBinom_comb_of_stdAug_eq_zero p _ haug0
    let col : Fin (p + 1) → Lau (p + 1) :=
      fun i => (eRA.symm (∑ r : Fin p, cA r * Cmat r i)).val
    refine ⟨col, ?_⟩
    have hR : toR (η a - m₀ • ghostRow Dsp ψZ a) fdiff =
        ∑ i : Fin (p + 1), toR (bdRow Dsp i) (fw i) * eRA.symm (∑ r : Fin p, cA r * Cmat r i) := by
      apply eRA.injective
      rw [hcA]
      simp_rw [hCmat]
      simp only [map_sum, map_mul, RingEquiv.apply_symm_apply, toR, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    have hval := congrArg Subtype.val hR
    simpa only [toR, col, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul] using hval
  choose Δcol hΔcol using hη_minus_z0
  let Δ' : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)) := fun i a => Δcol a i
  have hη_decomp : η = m₀ • ghostRow Dsp ψZ + bdRow Dsp ᵥ* Δ' := by
    funext a
    have ha := hΔcol a
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.vecMul, dotProduct, Δ']
    linear_combination ha
  have hcouple : m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ) =
      (bdRow Dsp ᵥ* (Δ' - γ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1))))) ᵥ*
        projSubLau Dsp - D.s • (fun b => mu sigma 1 (η b)) := by
    have hgh := ghostRow_vecMul_add Dsp hψM
    have hsub : η - γ • bdRow Dsp =
        m₀ • ghostRow Dsp ψZ +
          bdRow Dsp ᵥ* (Δ' - γ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1)))) := by
      rw [hη_decomp, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
      funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
    have h1 : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp =
        m₀ • (ghostRow Dsp ψZ ᵥ* projSubLau Dsp) +
          (bdRow Dsp ᵥ* (Δ' - γ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) (Lau (p + 1))))) ᵥ*
            projSubLau Dsp := by
      rw [hsub, Matrix.add_vecMul, Matrix.smul_vecMul]
    rw [hη_eig] at h1
    have h2 : m₀ • (ghostRow Dsp ψZ ᵥ* projSubLau Dsp) =
        -(m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ)) := by
      have := congrArg (fun v => m₀ • v) (eq_neg_of_add_eq_zero_left hgh)
      rw [smul_neg] at this
      exact this
    rw [h2] at h1
    funext b
    have hb := congrFun h1 b
    have hneg_smul : (-(m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ))) b =
        -((m₀ • (bdRow Dsp ᵥ* projHSubLau Dsp ψZ)) b) := rfl
    rw [Pi.add_apply, hneg_smul] at hb
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zsmul_eq_mul] at hb ⊢
    linear_combination hb
  exact ⟨G₀, ψZ, η, γ, r, m₀, Δ', hQ, hψG, hψM, hMG, fη, fγ, fr, hr_ne, hfac, hr_ev0, hm₀_ne,
    haug_η, hΦ_wedge, hη_eig, hη_adj, hη_kills_slow, hcouple⟩

/-! ## Section 3: Dual Canonical Gauges, 4-Disjoint-Interval Identity, and Exact `L¹`/`L²` Laws

For ALL `p ≥ 2`, ALL `q(0) ≠ 0`, ZERO unit assumptions, ZERO irreducibility assumptions,
ZERO single-prime restrictions. -/

private theorem observedLength_proj_eq {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    (v : Fin n → ℤ) :
    observedLength ell (Dsp.P *ᵥ v) = observedLength ell v := by
  have h := taylorCoeff_projLau lengths hb Dsp 1 (mon v)
  rw [Dsp.projLau_mon, taylorCoeff_one_idx, taylorCoeff_one_idx, ev_mon, ev_mon] at h
  exact h

/-- The `L¹` norm of a Laurent polynomial `f : Lau n`. -/
noncomputable def l1Norm {n : ℕ} (f : Lau n) : ℝ := wt (fun _ => (1 : ℝ)) f

/-- The squared `L²` norm of a Laurent polynomial `f : Lau n`. -/
noncomputable def l2Sq {n : ℕ} (f : Lau n) : ℝ :=
  ∑ v ∈ f.coeff.support, ((f.coeff v : ℝ) ^ 2)

theorem l1Norm_zero {n : ℕ} : l1Norm (0 : Lau n) = 0 := wt_zero _

theorem l1Norm_neg {n : ℕ} (f : Lau n) : l1Norm (-f) = l1Norm f := wt_neg _ f

theorem l1Norm_nonneg {n : ℕ} (f : Lau n) : 0 ≤ l1Norm f := wt_nonneg (fun _ => zero_le_one) f

theorem coeff_mon_mul {n : ℕ} (w : Fin n → ℤ) (f : Lau n) (v : Fin n → ℤ) :
    (mon w * f).coeff (w + v) = f.coeff v := by
  classical
  rw [mon, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · rw [Finsupp.sum, Finset.sum_eq_single v]
    · simp
    · intro u _ hne
      simp [show w + u ≠ w + v from fun h => hne (add_left_cancel h)]
    · intro hv
      simp [Finsupp.notMem_support_iff.mp hv]
  · simp

theorem l1Norm_pos_of_ne_zero {n : ℕ} {f : Lau n} (hf : f ≠ 0) : 0 < l1Norm f := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hf (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨v, hv⟩ := hne
  have hterm : 0 < |(f.coeff v : ℝ)| * 1 := by
    rw [mul_one, abs_pos]
    exact Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  unfold l1Norm wt
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun u => |(f.coeff u : ℝ)| * 1)
      (fun u _ => mul_nonneg (abs_nonneg _) zero_le_one) hv)

theorem l1Norm_add_disjoint {n : ℕ} {f g : Lau n} (hdisj : Disjoint f.coeff.support g.coeff.support) :
    l1Norm (f + g) = l1Norm f + l1Norm g := by
  classical
  have hsupp : (f + g).coeff.support = f.coeff.support ∪ g.coeff.support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finset.mem_union, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    by_cases hf : f.coeff v = 0
    · simp [hf]
    · have hg : g.coeff v = 0 := by
        by_contra h
        exact Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hf)
          (Finsupp.mem_support_iff.mpr h)
      simp [hf, hg]
  unfold l1Norm wt
  rw [hsupp, Finset.sum_union hdisj]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun v hv => ?_)
    (Finset.sum_congr rfl fun v hv => ?_)
  · have hg : g.coeff v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv)
    simp [AddMonoidAlgebra.coeff_add, hg]
  · have hf : f.coeff v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
    simp [AddMonoidAlgebra.coeff_add, hf]

theorem l1Norm_mon_mul {n : ℕ} (w : Fin n → ℤ) (f : Lau n) : l1Norm (mon w * f) = l1Norm f := by
  classical
  have hcoeff := coeff_mon_mul w f
  have hsupp : (mon w * f).coeff.support = f.coeff.support.image (fun v => w + v) := by
    ext u
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨u - w, ?_, add_sub_cancel _ _⟩
      have heq : (mon w * f).coeff u = f.coeff (u - w) := by
        simpa [add_sub_cancel] using hcoeff (u - w)
      rwa [← heq]
    · rintro ⟨v, hv, rfl⟩
      rwa [hcoeff v]
  unfold l1Norm wt
  rw [hsupp, Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
  exact Finset.sum_congr rfl fun v _ => by rw [hcoeff v]

theorem l1Norm_mul_le {n : ℕ} (f g : Lau n) : l1Norm (f * g) ≤ l1Norm f * l1Norm g :=
  wt_mul_le (fun _ => zero_le_one) (fun _ _ => (one_mul 1).symm) f g

theorem l2Sq_zero {n : ℕ} : l2Sq (0 : Lau n) = 0 := by simp [l2Sq]

theorem l2Sq_neg {n : ℕ} (f : Lau n) : l2Sq (-f) = l2Sq f := by
  unfold l2Sq
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem l2Sq_nonneg {n : ℕ} (f : Lau n) : 0 ≤ l2Sq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2Sq_pos_of_ne_zero {n : ℕ} {f : Lau n} (hf : f ≠ 0) : 0 < l2Sq f := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hf (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨v, hv⟩ := hne
  have hterm : 0 < (f.coeff v : ℝ) ^ 2 :=
    sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun u => (f.coeff u : ℝ) ^ 2) (fun _ _ => sq_nonneg _) hv)

theorem l2Sq_add_disjoint {n : ℕ} {f g : Lau n} (hdisj : Disjoint f.coeff.support g.coeff.support) :
    l2Sq (f + g) = l2Sq f + l2Sq g := by
  classical
  have hsupp : (f + g).coeff.support = f.coeff.support ∪ g.coeff.support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finset.mem_union, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    by_cases hf : f.coeff v = 0
    · simp [hf]
    · have hg : g.coeff v = 0 := by
        by_contra h
        exact Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hf)
          (Finsupp.mem_support_iff.mpr h)
      simp [hf, hg]
  unfold l2Sq
  rw [hsupp, Finset.sum_union hdisj]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun v hv => ?_)
    (Finset.sum_congr rfl fun v hv => ?_)
  · have hg : g.coeff v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv)
    simp [AddMonoidAlgebra.coeff_add, hg]
  · have hf : f.coeff v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
    simp [AddMonoidAlgebra.coeff_add, hf]

theorem l2Sq_mon_mul {n : ℕ} (w : Fin n → ℤ) (f : Lau n) : l2Sq (mon w * f) = l2Sq f := by
  classical
  have hcoeff := coeff_mon_mul w f
  have hsupp : (mon w * f).coeff.support = f.coeff.support.image (fun v => w + v) := by
    ext u
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨u - w, ?_, add_sub_cancel _ _⟩
      have heq : (mon w * f).coeff u = f.coeff (u - w) := by
        simpa [add_sub_cancel] using hcoeff (u - w)
      rwa [← heq]
    · rintro ⟨v, hv, rfl⟩
      rwa [hcoeff v]
  unfold l2Sq
  rw [hsupp, Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
  exact Finset.sum_congr rfl fun v _ => by rw [hcoeff v]

theorem support_mul_mem_add {n : ℕ} {f g : Lau n} {w : Fin n → ℤ} (hw : w ∈ (f * g).coeff.support) :
    ∃ u ∈ f.coeff.support, ∃ v ∈ g.coeff.support, u + v = w := by
  by_contra h
  push Not at h
  apply Finsupp.mem_support_iff.mp hw
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  simp [h u hu v hv]

theorem support_add_subset {n : ℕ} {f g : Lau n} :
    (f + g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := by
  rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add

theorem support_sub_subset {n : ℕ} {f g : Lau n} :
    (f - g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := by
  rw [sub_eq_add_neg]
  refine support_add_subset.trans ?_
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]

theorem support_neg_eq {n : ℕ} (f : Lau n) : (-f).coeff.support = f.coeff.support := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]

theorem support_finset_sum_exists {n : ℕ} {ι : Type*} {s : Finset ι} {f : ι → Lau n} {v : Fin n → ℤ}
    (hv : v ∈ (∑ i ∈ s, f i).coeff.support) : ∃ i ∈ s, v ∈ (f i).coeff.support := by
  by_contra h
  push Not at h
  apply Finsupp.mem_support_iff.mp hv
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi)

theorem mem_support_mu_exists {n : ℕ} {sigma : Subst n} {k : ℕ} {f : Lau n} {w : Fin n → ℤ}
    (hw : w ∈ (mu sigma k f).coeff.support) :
    ∃ v ∈ f.coeff.support, (sigma.mat ^ k) *ᵥ v = w := by
  have h1 : (mu sigma k f).coeff = Finsupp.mapDomain (fun v => (sigma.mat ^ k) *ᵥ v) f.coeff :=
    mu_coeff k f
  rw [h1] at hw
  have h2 := Finsupp.mapDomain_support hw
  rw [Finset.mem_image] at h2
  exact h2

/-- **Zero inter-tile overlap along any word `w`** for any row `η` with
`supp_ℓ(η a) ⊂ (α, ell a + α]`:
1. `supp_ℓ(∑ a, η a * projLau(chain w D a)) ⊂ (obs ell D + α, obs ell D + len ell w + α]`,
2. Exact `L¹` additivity `l1Norm = ∑ a, l1Norm (η a) * ab w a`,
3. Exact `L²` additivity `l2Sq = ∑ a, l2Sq (η a) * ab w a`. -/
theorem word_tiling_sum_disjoint_norms {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {η : Fin n → Lau n} {α : ℝ}
    (hη_supp : ∀ a v, v ∈ (η a).coeff.support →
      α < observedLength ell v ∧ observedLength ell v ≤ ell a + α)
    (w : List (Fin n)) (D : Fin n → ℤ) :
    let S := ∑ a : Fin n, η a * Dsp.projLau (chain w D a)
    (∀ v ∈ S.coeff.support,
      observedLength ell D + α < observedLength ell v ∧
        observedLength ell v ≤ observedLength ell D + len ell w + α) ∧
    l1Norm S = ∑ a : Fin n, l1Norm (η a) * (ab w a : ℝ) ∧
    l2Sq S = ∑ a : Fin n, l2Sq (η a) * (ab w a : ℝ) := by
  induction w generalizing D with
  | nil =>
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · simp [chain] at hv
    · simp [chain, ab, l1Norm_zero]
    · simp [chain, ab, l2Sq_zero]
  | cons c rest ih =>
    obtain ⟨hsupp_r, hl1_r, hl2_r⟩ := ih (D + Pi.single c 1)
    set H : Lau n := mon (Dsp.P *ᵥ D) * η c
    set T : Lau n := ∑ a : Fin n, η a * Dsp.projLau (chain rest (D + Pi.single c 1) a)
    have hsplit : (∑ a : Fin n, η a * Dsp.projLau (chain (c :: rest) D a)) = H + T := by
      have hterm : ∀ a : Fin n, η a * Dsp.projLau (chain (c :: rest) D a) =
          (if a = c then H else 0) + η a * Dsp.projLau (chain rest (D + Pi.single c 1) a) := by
        intro a
        simp only [chain, Pi.add_apply, map_add, mul_add]
        congr 1
        by_cases hac : a = c
        · subst hac
          simp only [Pi.single_eq_same, Dsp.projLau_mon, ↓reduceIte, H, mul_comm]
        · simp [hac]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPD : observedLength ell (Dsp.P *ᵥ D) = observedLength ell D :=
      observedLength_proj_eq hb lengths Dsp D
    have hH_supp : ∀ v ∈ H.coeff.support,
        observedLength ell D + α < observedLength ell v ∧
          observedLength ell v ≤ observedLength ell D + ell c + α := by
      intro v hv
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hv
      have hu1_eq : u₁ = Dsp.P *ᵥ D := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hu₁ (by simp [mon, AddMonoidAlgebra.coeff_single, hne])
      subst hu1_eq
      obtain ⟨hlo, hhi⟩ := hη_supp c u₂ hu₂
      rw [obsLen_add, hPD]
      exact ⟨by linarith, by linarith⟩
    have hT_supp : ∀ v ∈ T.coeff.support,
        observedLength ell D + ell c + α < observedLength ell v ∧
          observedLength ell v ≤ observedLength ell D + len ell (c :: rest) + α := by
      intro v hv
      obtain ⟨hlo, hhi⟩ := hsupp_r v hv
      rw [obsLen_add, obs_single] at hlo hhi
      have hlen : len ell (c :: rest) = ell c + len ell rest := by simp [len]
      exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint H.coeff.support T.coeff.support := by
      rw [Finset.disjoint_left]
      intro v hvH hvT
      linarith [(hH_supp v hvH).2, (hT_supp v hvT).1]
    have hS_supp : ∀ v ∈ (H + T).coeff.support,
        observedLength ell D + α < observedLength ell v ∧
          observedLength ell v ≤ observedLength ell D + len ell (c :: rest) + α := by
      intro v hv
      rcases Finset.mem_union.mp (support_add_subset hv) with hvH | hvT
      · obtain ⟨hlo, hhi⟩ := hH_supp v hvH
        have hlen_nn : 0 ≤ len ell rest := len_nonneg' lengths rest
        have hlen : len ell (c :: rest) = ell c + len ell rest := by simp [len]
        exact ⟨hlo, by linarith⟩
      · obtain ⟨hlo, hhi⟩ := hT_supp v hvT
        exact ⟨by linarith [lengths.1 c], hhi⟩
    have hab_cons : ∀ a : Fin n, (ab (c :: rest) a : ℝ) =
        (if a = c then (1 : ℝ) else 0) + (ab rest a : ℝ) := fun a => by
      simp only [ab, List.count_cons, beq_iff_eq]
      by_cases hac : a = c
      · subst hac; simp; ring
      · simp [hac, Ne.symm hac]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit]; exact hS_supp
    · rw [hsplit, l1Norm_add_disjoint hdisj, l1Norm_mon_mul, hl1_r]
      simp_rw [hab_cons, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hsplit, l2Sq_add_disjoint hdisj, l2Sq_mon_mul, hl2_r]
      simp_rw [hab_cons, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `muProd sigma s m` is `P`-fixed and nonzero when `s` is `P`-fixed and nonzero. -/
theorem muProd_projLau_and_ne_zero {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {s : Lau n} (fs : Dsp.projLau s = s) (hs : s ≠ 0) (m : ℕ) :
    Dsp.projLau (muProd sigma s m) = muProd sigma s m ∧ muProd sigma s m ≠ 0 := by
  have hmu_ne : ∀ k : ℕ, mu sigma k s ≠ 0 := fun k => by
    induction k with
    | zero => rw [mu_zero_level]; exact hs
    | succ k ih =>
      rw [show mu sigma (k + 1) s = mu sigma 1 (mu sigma k s) by rw [mu_comp]]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fs k) ih
  induction m with
  | zero => simp [muProd]
  | succ m ih =>
    rw [muProd_succ, map_mul, ih.1, Dsp.projLau_fix_mu fs m]
    exact ⟨rfl, mul_ne_zero ih.2 (hmu_ne m)⟩

/-- Support `ell`-bounds for `muProd sigma s m`: if `supp_ℓ(s) ⊂ [m_s, M_s]` and `1 < beta`,
then `supp_ℓ(muProd sigma s m) ⊂ [(1 - beta^m) * (-m_s/(beta-1)), (1 - beta^m) * (-M_s/(beta-1))]`. -/
theorem muProd_support_ell_bounds {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (expands : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {s : Lau n} {m_s M_s : ℝ}
    (hs_b : ∀ v ∈ s.coeff.support, m_s ≤ observedLength ell v ∧ observedLength ell v ≤ M_s)
    (m : ℕ) (v : Fin n → ℤ) (hv : v ∈ (muProd sigma s m).coeff.support) :
    m_s * (beta ^ m - 1) / (beta - 1) ≤ observedLength ell v ∧
      observedLength ell v ≤ M_s * (beta ^ m - 1) / (beta - 1) := by
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  induction m generalizing v with
  | zero =>
    simp only [muProd, Finset.range_zero, Finset.prod_empty] at hv
    have hv0 : v = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hv (by
        change (AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : ℤ)).coeff v = 0
        simp [AddMonoidAlgebra.coeff_single, Ne.symm hne])
    subst hv0; simp [obs_zero]
  | succ m ih =>
    rw [muProd_succ] at hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hv
    obtain ⟨hlo1, hhi1⟩ := ih u₁ hu₁
    obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
    obtain ⟨hlo2, hhi2⟩ := hs_b w hw
    rw [obsLen_add, ell_pow_hom lengths m w]
    have hpow : 0 ≤ beta ^ m := (pow_pos hb m).le
    have hlo_id : m_s * (beta ^ (m + 1) - 1) / (beta - 1) =
        m_s * (beta ^ m - 1) / (beta - 1) + beta ^ m * m_s := by
      field_simp [hbm1.ne']; rw [pow_succ]; ring
    have hhi_id : M_s * (beta ^ (m + 1) - 1) / (beta - 1) =
        M_s * (beta ^ m - 1) / (beta - 1) + beta ^ m * M_s := by
      field_simp [hbm1.ne']; rw [pow_succ]; ring
    rw [hlo_id, hhi_id]
    exact ⟨add_le_add hlo1 (mul_le_mul_of_nonneg_left hlo2 hpow),
           add_le_add hhi1 (mul_le_mul_of_nonneg_left hhi2 hpow)⟩

/-- Helper: `bdRow Dsp ᵥ* projSubLauIter Dsp m = fun b => mu sigma m (bdRow Dsp b)`. -/
theorem bdRow_vecMul_projSubLauIter {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma) (m : ℕ) :
    bdRow Dsp ᵥ* projSubLauIter Dsp m = fun b => mu sigma m (bdRow Dsp b) := by
  induction m with
  | zero =>
    rw [projSubLauIter_zero, Matrix.vecMul_one]
    funext b; simp [mu_zero_level]
  | succ m ih =>
    rw [projSubLauIter_succ, ← Matrix.vecMul_vecMul]
    have h1 : bdRow Dsp ᵥ* projSubLau Dsp = fun b => mu sigma 1 (bdRow Dsp b) := by
      funext b
      have h := projLau_bd_row_projSubLau Dsp b
      simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
    rw [h1]
    funext b
    have hmap : ((fun a => mu sigma 1 (bdRow Dsp a)) ᵥ* (projSubLauIter Dsp m).map (mu sigma 1)) b =
        mu sigma 1 ((bdRow Dsp ᵥ* projSubLauIter Dsp m) b) := by
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rw [hmap, ih, mu_comp]

/-- Helper: If `(η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b))`,
then shifting by `f • bdRow Dsp` gives the exact transformed eigen-equation with
`η' = η + f • bdRow Dsp` and `γ' = γ - s * mu sigma 1 f + f`. -/
theorem wedge_eigen_gauge_shift {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    {s : Lau n} {η : Fin n → Lau n} {γ : Lau n}
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    (f : Lau n) :
    ((η + f • bdRow Dsp) - (γ - s * mu sigma 1 f + f) • bdRow Dsp) ᵥ* projSubLau Dsp =
      s • (fun b => mu sigma 1 ((η + f • bdRow Dsp) b)) := by
  have hwt : bdRow Dsp ᵥ* projSubLau Dsp = fun b => mu sigma 1 (bdRow Dsp b) := by
    funext b
    have h := projLau_bd_row_projSubLau Dsp b
    simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
  have hdiff : (η + f • bdRow Dsp) - (γ - s * mu sigma 1 f + f) • bdRow Dsp =
      (η - γ • bdRow Dsp) + (s * mu sigma 1 f) • bdRow Dsp := by
    funext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff, Matrix.add_vecMul, Matrix.smul_vecMul, heig, hwt]
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  ring

/-- Helper: `m`-step iteration of `(η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • μ₁(η)`.
Setting `γ_m := ∑ j ∈ range m, muProd sigma s j * mu sigma j γ`, we have
`(η - γ_m • bdRow Dsp) ᵥ* projSubLauIter Dsp m = muProd sigma s m • (fun b => mu sigma m (η b))`. -/
theorem wedge_eigen_iter {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    {s : Lau n} {η : Fin n → Lau n} {γ : Lau n}
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b))) (m : ℕ) :
    let γ_m : Lau n := ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j γ
    (η - γ_m • bdRow Dsp) ᵥ* projSubLauIter Dsp m =
      muProd sigma s m • (fun b => mu sigma m (η b)) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_smul, sub_zero, projSubLauIter_zero,
      Matrix.vecMul_one, muProd, Finset.prod_empty, one_smul]
    funext b; simp [mu_zero_level]
  | succ m ih =>
    dsimp only at ih ⊢
    set γ_m : Lau n := ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j γ
    have hγ_succ : (∑ j ∈ Finset.range (m + 1), muProd sigma s j * mu sigma j γ) =
        γ + s * mu sigma 1 γ_m := by
      rw [Finset.sum_range_succ']
      have hmp0 : muProd sigma s 0 = 1 := by simp [muProd]
      rw [hmp0, mu_zero_level, one_mul, add_comm]
      congr 1
      simp only [γ_m, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hps : s * mu sigma 1 (muProd sigma s j) = muProd sigma s (j + 1) := by
        calc s * mu sigma 1 (muProd sigma s j)
            = mu sigma 0 s * ∏ i ∈ Finset.range j, mu sigma 1 (mu sigma i s) := by
              rw [mu_zero_level, muProd, map_prod]
          _ = mu sigma 0 s * ∏ i ∈ Finset.range j, mu sigma (i + 1) s :=
              congrArg (mu sigma 0 s * ·) (Finset.prod_congr rfl fun i _ => by rw [mu_comp])
          _ = (∏ i ∈ Finset.range j, mu sigma (i + 1) s) * mu sigma 0 s := mul_comm _ _
          _ = muProd sigma s (j + 1) := (Finset.prod_range_succ' (fun i => mu sigma i s) j).symm
      rw [mu_comp, ← mul_assoc, hps]
    have hps_m : s * mu sigma 1 (muProd sigma s m) = muProd sigma s (m + 1) := by
      calc s * mu sigma 1 (muProd sigma s m)
          = mu sigma 0 s * ∏ i ∈ Finset.range m, mu sigma 1 (mu sigma i s) := by
            rw [mu_zero_level, muProd, map_prod]
        _ = mu sigma 0 s * ∏ i ∈ Finset.range m, mu sigma (i + 1) s :=
            congrArg (mu sigma 0 s * ·) (Finset.prod_congr rfl fun i _ => by rw [mu_comp])
        _ = (∏ i ∈ Finset.range m, mu sigma (i + 1) s) * mu sigma 0 s := mul_comm _ _
        _ = muProd sigma s (m + 1) := (Finset.prod_range_succ' (fun i => mu sigma i s) m).symm
    rw [hγ_succ, projSubLauIter_succ, ← Matrix.vecMul_vecMul]
    have hstep1 : (η - (γ + s * mu sigma 1 γ_m) • bdRow Dsp) ᵥ* projSubLau Dsp =
        s • (fun a => mu sigma 1 ((η - γ_m • bdRow Dsp) a)) := by
      have hsub : η - (γ + s * mu sigma 1 γ_m) • bdRow Dsp =
          (η - γ • bdRow Dsp) - (s * mu sigma 1 γ_m) • bdRow Dsp := by
        funext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hwt : bdRow Dsp ᵥ* projSubLau Dsp = fun b => mu sigma 1 (bdRow Dsp b) := by
        funext b
        have h := projLau_bd_row_projSubLau Dsp b
        simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
      rw [hsub, Matrix.sub_vecMul, Matrix.smul_vecMul, heig, hwt]
      funext a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
      ring
    rw [hstep1, Matrix.smul_vecMul]
    funext b
    have hmap : ((fun a => mu sigma 1 ((η - γ_m • bdRow Dsp) a)) ᵥ*
          (projSubLauIter Dsp m).map (mu sigma 1)) b =
        mu sigma 1 (((η - γ_m • bdRow Dsp) ᵥ* projSubLauIter Dsp m) b) := by
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hmap, ih]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mu_comp]
    rw [← mul_assoc, hps_m]

/-- Helper: Top-gauge stripping (`Phase 1` of `η^top`).
For ANY `P`-fixed `(η, γ)` solving `(η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • μ₁(η)` with
`s ≠ 0` `P`-fixed, there exists `f ∈ Dsp.projLau.range` shifting `η' = η + f • bdRow Dsp`,
`γ' = γ - s * μ₁(f) + f` so that:
- `∀ a v ∈ supp(η' a), obs ell v ≤ ell a + α_top`,
- `∀ v ∈ supp(γ'), obs ell v ≤ α_top`,
where `α_top = -topVal (obs ell) s / (beta - 1)`. -/
theorem ell_strip_top {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {s : Lau (p + 1)} (fs : Dsp.projLau s = s) (hs : s ≠ 0)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (fη : ∀ a, Dsp.projLau (η a) = η a) (fγ : Dsp.projLau γ = γ)
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b))) :
    let M_s : ℝ := topVal (observedLength ell) s hs
    let α_top : ℝ := -M_s / (beta - 1)
    ∃ f : Lau (p + 1), Dsp.projLau f = f ∧
      (∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
        observedLength ell v ≤ ell a + α_top) ∧
      (∀ v, v ∈ (γ - s * mu sigma 1 f + f).coeff.support →
        observedLength ell v ≤ α_top) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  let M_s : ℝ := topVal (observedLength ell) s hs
  let α_top : ℝ := -M_s / (beta - 1)
  have hα_eq : M_s + beta * α_top = α_top := by
    dsimp only [α_top]; field_simp [hbm1.ne']; ring
  have hinj : ∀ u v : Fin (p + 1) → ℤ, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v →
      observedLength ell u = observedLength ell v → u = v :=
    fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths hu hv e
  have hP_of_fix : ∀ (g : Lau (p + 1)), Dsp.projLau g = g →
      ∀ v ∈ g.coeff.support, Dsp.P *ᵥ v = v := fun g fg v hv =>
    Dsp.projLau_support (by rw [fg]; exact Finsupp.mem_support_iff.mp hv)
  have hinj_fix : ∀ (g : Lau (p + 1)), Dsp.projLau g = g →
      ∀ u ∈ g.coeff.support, ∀ v ∈ g.coeff.support,
        observedLength ell u = observedLength ell v → u = v := fun g fg u hu v hv e =>
    hinj u v (hP_of_fix g fg u hu) (hP_of_fix g fg v hv) e
  have hℓ_min_pos : ∃ ℓ_min : ℝ, 0 < ℓ_min ∧ ∀ a : Fin (p + 1), ℓ_min ≤ ell a := by
    have hne : (Finset.univ : Finset (Fin (p + 1))).Nonempty := ⟨⟨0, Nat.succ_pos p⟩, Finset.mem_univ _⟩
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ ell hne
    exact ⟨ell a₀, lengths.1 a₀, fun a => ha₀ a (Finset.mem_univ a)⟩
  obtain ⟨ℓ_min, hℓ_min0, hℓ_min_le⟩ := hℓ_min_pos
  let score : (Fin (p + 1) → Lau (p + 1)) → ℕ := fun η' =>
    ∑ a : Fin (p + 1), ∑ v ∈ (η' a).coeff.support,
      if α_top < observedLength ell v - ell a
      then Nat.ceil ((observedLength ell v - ell a - α_top) / ℓ_min)
      else 0
  have hobs_mat : ∀ v : Fin (p + 1) → ℤ,
      observedLength ell (sigma.mat *ᵥ v) = beta * observedLength ell v := fun v => by
    have h := ell_pow_hom lengths 1 v; simpa using h
  have hprojSub_eq : ∀ a b : Fin (p + 1), projSubLau Dsp a b = projSubLauIter Dsp 1 a b := fun a b => by
    simp only [projSubLau, projSubLauIter, Matrix.of_apply, subLau, Subst.iter]
  -- First prove the clean γ-bound whenever η' already has score = 0:
  have hγ_of_η_bound : ∀ (η' : Fin (p + 1) → Lau (p + 1)) (γ' : Lau (p + 1)),
      (∀ a, Dsp.projLau (η' a) = η' a) → Dsp.projLau γ' = γ' →
      (η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η' b)) →
      (∀ a v, v ∈ (η' a).coeff.support → observedLength ell v ≤ ell a + α_top) →
      ∀ v, v ∈ γ'.coeff.support → observedLength ell v ≤ α_top := by
    intro η' γ' fη' fγ' heig' hη'_b
    by_contra hbad
    push Not at hbad
    obtain ⟨v₀, hv₀, hgt⟩ := hbad
    have hγ'_ne : γ' ≠ 0 := by
      intro h0; rw [h0] at hv₀; simp at hv₀
    set uγ := topArg (observedLength ell) γ' hγ'_ne
    obtain ⟨huγ_mem, huγ_val, huγ_c, huγ_nz⟩ := topArg_spec (phi := observedLength ell) hγ'_ne (hinj_fix γ' fγ')
    rw [huγ_c] at huγ_nz
    have hG_gt : α_top < observedLength ell uγ :=
      lt_of_lt_of_le hgt (by rw [huγ_val]; exact le_topVal (observedLength ell) hγ'_ne hv₀)
    let b₀ : Fin (p + 1) := ⟨0, Nat.succ_pos p⟩
    -- Look at coefficient of `uγ + M e_{b₀}` in `heig'` evaluated at `b₀`:
    let target : Fin (p + 1) → ℤ := uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)
    have hobs_target : observedLength ell target = observedLength ell uγ + beta * ell b₀ := by
      rw [obsLen_add, hobs_mat, observedLength_proj_eq hb lengths Dsp, obs_single]
    have hb_eq := congrArg (fun f : Lau (p + 1) => f.coeff target) (congrFun heig' b₀)
    have hwt_b0 : (bdRow Dsp ᵥ* projSubLau Dsp) b₀ = mu sigma 1 (bdRow Dsp b₀) := by
      have h := projLau_bd_row_projSubLau Dsp b₀
      simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
    have hLHS_split : ((η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp) b₀ =
        (η' ᵥ* projSubLau Dsp) b₀ - γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)) + γ' := by
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt_b0]
      have hmu_w : mu sigma 1 (bdRow Dsp b₀) = mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)) - 1 := by
        simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one]
      rw [hmu_w]; ring
    rw [hLHS_split] at hb_eq
    have hηA_zero : ((η' ᵥ* projSubLau Dsp) b₀).coeff target = 0 := by
      by_contra hne
      obtain ⟨a, _, ha⟩ := support_finset_sum_exists (Finsupp.mem_support_iff.mpr hne)
      obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add ha
      have h1 := hη'_b a u₁ hu₁
      beta_reduce at hu₂; rw [hprojSub_eq] at hu₂
      have h2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a b₀ u₂ hu₂).2
      rw [pow_one] at h2
      have hsum : observedLength ell target = observedLength ell u₁ + observedLength ell u₂ := by
        rw [← heq, obsLen_add]
      linarith
    have hγ_zero : γ'.coeff target = 0 := by
      by_contra hne
      have hle : observedLength ell target ≤ observedLength ell uγ := by
        rw [huγ_val]; exact le_topVal (observedLength ell) hγ'_ne (Finsupp.mem_support_iff.mpr hne)
      linarith [mul_pos hb (lengths.1 b₀)]
    have hRHS_zero : ((s • (fun b => mu sigma 1 (η' b))) b₀).coeff target = 0 := by
      by_contra hne
      simp only [Pi.smul_apply, smul_eq_mul] at hne
      obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add (Finsupp.mem_support_iff.mpr hne)
      obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
      have h1 : observedLength ell u₁ ≤ M_s := le_topVal (observedLength ell) hs hu₁
      have h2 : observedLength ell w ≤ ell b₀ + α_top := hη'_b b₀ w hw
      have hsum : observedLength ell target = observedLength ell u₁ + beta * observedLength ell w := by
        rw [← heq, obsLen_add, ell_pow_hom lengths 1 w, pow_one]
      have hbound : observedLength ell target ≤ M_s + beta * (ell b₀ + α_top) := by
        linear_combination h1 + hsum + mul_le_mul_of_nonneg_left h2 hb.le
      linarith
    have hshift_coeff : (γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1))).coeff target =
        γ'.coeff uγ := by
      rw [mul_comm, show target = sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1) + uγ by dsimp only [target]; abel]
      exact coeff_mon_mul _ γ' uγ
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, hηA_zero, hγ_zero, hRHS_zero, hshift_coeff, zero_sub, add_zero,
      neg_eq_zero] at hb_eq
    exact huγ_nz hb_eq
  -- Main strong induction on `score η'`:
  have hmain : ∀ k : ℕ, ∀ (η' : Fin (p + 1) → Lau (p + 1)) (γ' : Lau (p + 1)),
      score η' = k →
      (∀ a, Dsp.projLau (η' a) = η' a) → Dsp.projLau γ' = γ' →
      (η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η' b)) →
      ∃ f : Lau (p + 1), Dsp.projLau f = f ∧
        ∀ a v, v ∈ (η' a + f * bdRow Dsp a).coeff.support →
          observedLength ell v ≤ ell a + α_top := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro η' γ' hscore fη' fγ' heig'
      by_cases hall : ∀ a v, v ∈ (η' a).coeff.support → observedLength ell v ≤ ell a + α_top
      · refine ⟨0, map_zero _, fun a v hv => ?_⟩
        rw [zero_mul, add_zero] at hv
        exact hall a v hv
      · push Not at hall
        -- Find maximal excess `L = max_{a, v ∈ supp(η' a)} (obs ell v - ell a) > α_top`:
        let pairs : Finset (Fin (p + 1) × (Fin (p + 1) → ℤ)) :=
          Finset.univ.biUnion fun a => ((η' a).coeff.support).image fun v => (a, v)
        have hpairs_ne : pairs.Nonempty := by
          obtain ⟨a, v, hv, _⟩ := hall
          exact ⟨(a, v), Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩⟩
        obtain ⟨⟨a_max, v_max⟩, hmax_mem, hmax_ge⟩ :=
          Finset.exists_max_image pairs (fun x => observedLength ell x.2 - ell x.1) hpairs_ne
        have hvmax_supp : v_max ∈ (η' a_max).coeff.support := by
          obtain ⟨a', _, hmem⟩ := Finset.mem_biUnion.mp hmax_mem
          obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hmem
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hv'
        let L : ℝ := observedLength ell v_max - ell a_max
        have hL_gt : α_top < L := by
          obtain ⟨a, v, hv, hgt⟩ := hall
          have hmem : (a, v) ∈ pairs :=
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
          have hle := hmax_ge (a, v) hmem
          dsimp only [L]; linarith
        have hL_max : ∀ a v, v ∈ (η' a).coeff.support → observedLength ell v ≤ ell a + L := by
          intro a v hv
          have hmem : (a, v) ∈ pairs :=
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
          have hle := hmax_ge (a, v) hmem
          dsimp only [L]; linarith
        have hL_expand : L < M_s + beta * L := by
          have : 0 < (beta - 1) * (L - α_top) := mul_pos hbm1 (sub_pos.mpr hL_gt)
          linarith [hα_eq]
        -- Extract top term of `s`:
        set us := topArg (observedLength ell) s hs
        obtain ⟨hus_mem, hus_val, hus_c, hus_nz⟩ := topArg_spec (phi := observedLength ell) hs (hinj_fix s fs)
        rw [hus_c] at hus_nz
        have hus_obs : observedLength ell us = M_s := hus_val
        -- Show `topVal (obs ell) γ' = M_s + beta * L`:
        let target_max : Fin (p + 1) → ℤ := us + sigma.mat *ᵥ v_max
        have hobs_tmax : observedLength ell target_max = M_s + beta * (ell a_max + L) := by
          rw [obsLen_add, hus_obs, hobs_mat]; dsimp only [L]; ring
        -- Compute RHS coeff at `target_max` on column `a_max`:
        have hRHS_max : (s * mu sigma 1 (η' a_max)).coeff target_max =
            s.coeff us * (η' a_max).coeff v_max := by
          rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
          rw [Finset.sum_eq_single us]
          · rw [Finsupp.sum, Finset.sum_eq_single (sigma.mat *ᵥ v_max)]
            · simp only [target_max, ↓reduceIte]
              congr 1
              have hmu_c : (mu sigma 1 (η' a_max)).coeff (sigma.mat *ᵥ v_max) = (η' a_max).coeff v_max := by
                conv_lhs => rw [expand (η' a_max), map_sum]
                rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v_max]
                · rw [mu_single, pow_one]; simp [AddMonoidAlgebra.coeff_single]
                · intro w hw hne
                  rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
                  intro heq
                  apply hne
                  apply hinj w v_max (hP_of_fix _ (fη' a_max) w hw) (hP_of_fix _ (fη' a_max) v_max hvmax_supp)
                  have := congrArg (observedLength ell) heq
                  rw [hobs_mat, hobs_mat] at this
                  exact mul_left_cancel₀ hb.ne' this
                · intro h; exact absurd hvmax_supp h
              exact hmu_c
            · intro u hu hne
              rw [if_neg]
              intro heq
              apply hne
              exact add_left_cancel heq
            · intro hnot
              exfalso; apply hnot
              rw [Finsupp.mem_support_iff]
              have hmu_c : (mu sigma 1 (η' a_max)).coeff (sigma.mat *ᵥ v_max) = (η' a_max).coeff v_max := by
                conv_lhs => rw [expand (η' a_max), map_sum]
                rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v_max]
                · rw [mu_single, pow_one]; simp [AddMonoidAlgebra.coeff_single]
                · intro w hw hne
                  rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
                  intro heq
                  apply hne
                  apply hinj w v_max (hP_of_fix _ (fη' a_max) w hw) (hP_of_fix _ (fη' a_max) v_max hvmax_supp)
                  have := congrArg (observedLength ell) heq
                  rw [hobs_mat, hobs_mat] at this
                  exact mul_left_cancel₀ hb.ne' this
                · intro h; exact absurd hvmax_supp h
              rw [hmu_c]; exact Finsupp.mem_support_iff.mp hvmax_supp
          · intro u₁ hu₁ hne
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun u₂ hu₂ => ?_
            rw [if_neg]
            intro heq
            obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
            have hlt1 : observedLength ell u₁ < M_s := by
              have hle : observedLength ell u₁ ≤ M_s := le_topVal (observedLength ell) hs hu₁
              exact lt_of_le_of_ne hle fun h => hne (hinj_fix s fs u₁ hu₁ us hus_mem (h.trans hus_val.symm))
            have hle2 : observedLength ell w ≤ ell a_max + L := hL_max a_max w hw
            have hsum : observedLength ell target_max = observedLength ell u₁ + beta * observedLength ell w := by
              rw [← heq, obsLen_add, ell_pow_hom lengths 1 w, pow_one]
            exact lt_irrefl (0:ℝ) (by linear_combination hlt1 + mul_le_mul_of_nonneg_left hle2 hb.le + hsum - hobs_tmax)
          · intro h; exact absurd hus_mem h
        have hRHS_max_ne : (s * mu sigma 1 (η' a_max)).coeff target_max ≠ 0 := by
          rw [hRHS_max]
          exact mul_ne_zero hus_nz (Finsupp.mem_support_iff.mp hvmax_supp)
        -- First show `∀ u ∈ γ'.coeff.support, obs ell u ≤ M_s + beta * L`:
        have hγ'_le : ∀ u ∈ γ'.coeff.support, observedLength ell u ≤ M_s + beta * L := by
          by_contra hgt_γ
          push Not at hgt_γ
          obtain ⟨u₀, hu₀, hgt0⟩ := hgt_γ
          have hγ'_ne : γ' ≠ 0 := fun h0 => by rw [h0] at hu₀; simp at hu₀
          set uγ := topArg (observedLength ell) γ' hγ'_ne
          obtain ⟨huγ_mem, huγ_val, huγ_c, huγ_nz⟩ := topArg_spec (phi := observedLength ell) hγ'_ne (hinj_fix γ' fγ')
          rw [huγ_c] at huγ_nz
          have huγ_gt : M_s + beta * L < observedLength ell uγ :=
            lt_of_lt_of_le hgt0 (by rw [huγ_val]; exact le_topVal (observedLength ell) hγ'_ne hu₀)
          let b₀ : Fin (p + 1) := ⟨0, Nat.succ_pos p⟩
          let tgt : Fin (p + 1) → ℤ := uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)
          have hobs_tgt : observedLength ell tgt = observedLength ell uγ + beta * ell b₀ := by
            rw [obsLen_add, hobs_mat, observedLength_proj_eq hb lengths Dsp, obs_single]
          have hwt_b0 : (bdRow Dsp ᵥ* projSubLau Dsp) b₀ = mu sigma 1 (bdRow Dsp b₀) := by
            have h := projLau_bd_row_projSubLau Dsp b₀
            simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
          have hb_eq := congrArg (fun f : Lau (p + 1) => f.coeff tgt) (congrFun heig' b₀)
          have hLHS_split : ((η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp) b₀ =
              (η' ᵥ* projSubLau Dsp) b₀ - γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)) + γ' := by
            rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt_b0]
            have hmu_w : mu sigma 1 (bdRow Dsp b₀) = mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1)) - 1 := by
              simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one]
            rw [hmu_w]; ring
          rw [hLHS_split] at hb_eq
          have h1 : ((η' ᵥ* projSubLau Dsp) b₀).coeff tgt = 0 := by
            by_contra hne
            obtain ⟨a, _, ha⟩ := support_finset_sum_exists (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add ha
            have ha1 := hL_max a u₁ hu₁
            beta_reduce at hu₂; rw [hprojSub_eq] at hu₂
            have ha2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a b₀ u₂ hu₂).2
            rw [pow_one] at ha2
            have hs1 : observedLength ell tgt = observedLength ell u₁ + observedLength ell u₂ := by
              rw [← heq, obsLen_add]
            linarith
          have h2 : γ'.coeff tgt = 0 := by
            by_contra hne
            have hle : observedLength ell tgt ≤ observedLength ell uγ := by
              rw [huγ_val]; exact le_topVal (observedLength ell) hγ'_ne (Finsupp.mem_support_iff.mpr hne)
            linarith [mul_pos hb (lengths.1 b₀)]
          have h3 : ((s • (fun b => mu sigma 1 (η' b))) b₀).coeff tgt = 0 := by
            by_contra hne
            simp only [Pi.smul_apply, smul_eq_mul] at hne
            obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
            have ha1 : observedLength ell u₁ ≤ M_s := le_topVal (observedLength ell) hs hu₁
            have ha2 : observedLength ell w ≤ ell b₀ + L := hL_max b₀ w hw
            have hs1 : observedLength ell tgt = observedLength ell u₁ + beta * observedLength ell w := by
              rw [← heq, obsLen_add, ell_pow_hom lengths 1 w, pow_one]
            exact lt_irrefl (0:ℝ) (by linear_combination ha1 + mul_le_mul_of_nonneg_left ha2 hb.le + hs1 - hobs_tgt + huγ_gt)
          have h4 : (γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1))).coeff tgt = γ'.coeff uγ := by
            rw [mul_comm, show tgt = sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b₀ 1) + uγ by dsimp only [tgt]; abel]
            exact coeff_mon_mul _ γ' uγ
          simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
            Finsupp.sub_apply, h1, h2, h3, h4, zero_sub, add_zero, neg_eq_zero] at hb_eq
          exact huγ_nz hb_eq
        -- Now evaluate `heig'` at `a_max` and `target_max` to identify the exact shift `v₀, c₀`:
        let v₀ : Fin (p + 1) → ℤ := v_max - Dsp.P *ᵥ Pi.single a_max 1
        let c₀ : ℤ := (η' a_max).coeff v_max
        have hc₀_ne : c₀ ≠ 0 := Finsupp.mem_support_iff.mp hvmax_supp
        have hv₀_P : Dsp.P *ᵥ v₀ = v₀ := by
          rw [Matrix.mulVec_sub, hP_of_fix _ (fη' a_max) v_max hvmax_supp,
            Matrix.mulVec_mulVec, Dsp.idem]
        have hv₀_obs : observedLength ell v₀ = L := by
          dsimp only [v₀, L]
          rw [obsLen_sub, observedLength_proj_eq hb lengths Dsp, obs_single]
        let uγ : Fin (p + 1) → ℤ := us + sigma.mat *ᵥ v₀
        have huγ_obs : observedLength ell uγ = M_s + beta * L := by
          rw [obsLen_add, hus_obs, hobs_mat, hv₀_obs]
        have htarget_eq : ∀ b : Fin (p + 1),
            uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1) =
              us + sigma.mat *ᵥ (v₀ + Dsp.P *ᵥ Pi.single b 1) := fun b => by
          dsimp only [uγ]; rw [Matrix.mulVec_add]; abel
        -- Show `γ'.coeff uγ = -(s.coeff us * c₀)` from column `a_max`:
        have hγ_uγ : γ'.coeff uγ = -(s.coeff us * c₀) := by
          have hwt_a : (bdRow Dsp ᵥ* projSubLau Dsp) a_max = mu sigma 1 (bdRow Dsp a_max) := by
            have h := projLau_bd_row_projSubLau Dsp a_max
            simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
          have hb_eq := congrArg (fun f : Lau (p + 1) => f.coeff target_max) (congrFun heig' a_max)
          have hLHS_split : ((η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp) a_max =
              (η' ᵥ* projSubLau Dsp) a_max - γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single a_max 1)) + γ' := by
            rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt_a]
            have hmu_w : mu sigma 1 (bdRow Dsp a_max) = mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single a_max 1)) - 1 := by
              simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one]
            rw [hmu_w]; ring
          rw [hLHS_split] at hb_eq
          have h1 : ((η' ᵥ* projSubLau Dsp) a_max).coeff target_max = 0 := by
            by_contra hne
            obtain ⟨a, _, ha⟩ := support_finset_sum_exists (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add ha
            have ha1 := hL_max a u₁ hu₁
            beta_reduce at hu₂; rw [hprojSub_eq] at hu₂
            have ha2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a a_max u₂ hu₂).2
            rw [pow_one] at ha2
            have hs1 : observedLength ell target_max = observedLength ell u₁ + observedLength ell u₂ := by
              rw [← heq, obsLen_add]
            linarith
          have h2 : γ'.coeff target_max = 0 := by
            by_contra hne
            have hle := hγ'_le target_max (Finsupp.mem_support_iff.mpr hne)
            linarith [mul_pos hb (lengths.1 a_max)]
          have h4 : (γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single a_max 1))).coeff target_max = γ'.coeff uγ := by
            have htm : target_max = sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single a_max 1) + uγ := by
              dsimp only [target_max, uγ, v₀]; rw [Matrix.mulVec_sub]; abel
            rw [htm, mul_comm]
            exact coeff_mon_mul _ γ' uγ
          simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
            Finsupp.sub_apply, h1, h2, h4, zero_sub, add_zero, Pi.smul_apply, smul_eq_mul,
            hRHS_max] at hb_eq
          linarith
        -- Deduce for EVERY `b : Fin (p + 1)` that `(η' b).coeff (v₀ + P e_b) = c₀`!
        have hcoeff_all : ∀ b : Fin (p + 1), (η' b).coeff (v₀ + Dsp.P *ᵥ Pi.single b 1) = c₀ := by
          intro b
          let vb : Fin (p + 1) → ℤ := v₀ + Dsp.P *ᵥ Pi.single b 1
          let tb : Fin (p + 1) → ℤ := uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1)
          have hvb_P : Dsp.P *ᵥ vb = vb := by
            rw [Matrix.mulVec_add, hv₀_P, Matrix.mulVec_mulVec, Dsp.idem]
          have hvb_obs : observedLength ell vb = ell b + L := by
            rw [obsLen_add, hv₀_obs, observedLength_proj_eq hb lengths Dsp, obs_single]; ring
          have htb_obs : observedLength ell tb = M_s + beta * (ell b + L) := by
            rw [obsLen_add, huγ_obs, hobs_mat, observedLength_proj_eq hb lengths Dsp, obs_single]; ring
          have hwt_b : (bdRow Dsp ᵥ* projSubLau Dsp) b = mu sigma 1 (bdRow Dsp b) := by
            have h := projLau_bd_row_projSubLau Dsp b
            simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
          have hb_eq := congrArg (fun f : Lau (p + 1) => f.coeff tb) (congrFun heig' b)
          have hLHS_split : ((η' - γ' • bdRow Dsp) ᵥ* projSubLau Dsp) b =
              (η' ᵥ* projSubLau Dsp) b - γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1)) + γ' := by
            rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt_b]
            have hmu_w : mu sigma 1 (bdRow Dsp b) = mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1)) - 1 := by
              simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one]
            rw [hmu_w]; ring
          rw [hLHS_split] at hb_eq
          have h1 : ((η' ᵥ* projSubLau Dsp) b).coeff tb = 0 := by
            by_contra hne
            obtain ⟨a, _, ha⟩ := support_finset_sum_exists (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := support_mul_mem_add ha
            have ha1 := hL_max a u₁ hu₁
            beta_reduce at hu₂; rw [hprojSub_eq] at hu₂
            have ha2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a b u₂ hu₂).2
            rw [pow_one] at ha2
            have hs1 : observedLength ell tb = observedLength ell u₁ + observedLength ell u₂ := by
              rw [← heq, obsLen_add]
            linarith
          have h2 : γ'.coeff tb = 0 := by
            by_contra hne
            have hle := hγ'_le tb (Finsupp.mem_support_iff.mpr hne)
            linarith [mul_pos hb (lengths.1 b)]
          have h4 : (γ' * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1))).coeff tb = γ'.coeff uγ := by
            rw [mul_comm, show tb = sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1) + uγ by dsimp only [tb]; abel]
            exact coeff_mon_mul _ γ' uγ
          have hRHS_b : (s * mu sigma 1 (η' b)).coeff tb = s.coeff us * (η' b).coeff vb := by
            rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
            rw [Finset.sum_eq_single us]
            · rw [Finsupp.sum, Finset.sum_eq_single (sigma.mat *ᵥ vb)]
              · have htb_v : us + sigma.mat *ᵥ vb = tb := (htarget_eq b).symm
                simp only [htb_v, ↓reduceIte]
                congr 1
                conv_lhs => rw [expand (η' b), map_sum]
                rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
                by_cases hvb_mem : vb ∈ (η' b).coeff.support
                · rw [Finset.sum_eq_single vb]
                  · rw [mu_single, pow_one]; simp [AddMonoidAlgebra.coeff_single]
                  · intro w hw hne
                    rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
                    intro heq; apply hne
                    apply hinj w vb (hP_of_fix _ (fη' b) w hw) hvb_P
                    have := congrArg (observedLength ell) heq
                    rw [hobs_mat, hobs_mat] at this
                    exact mul_left_cancel₀ hb.ne' this
                  · intro h; exact absurd hvb_mem h
                · rw [Finsupp.notMem_support_iff.mp hvb_mem]
                  refine Finset.sum_eq_zero fun w hw => ?_
                  rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
                  intro heq
                  have hw_eq : w = vb := by
                    apply hinj w vb (hP_of_fix _ (fη' b) w hw) hvb_P
                    have := congrArg (observedLength ell) heq
                    rw [hobs_mat, hobs_mat] at this
                    exact mul_left_cancel₀ hb.ne' this
                  exact hvb_mem (hw_eq ▸ hw)
              · intro u hu hne
                rw [if_neg]
                intro heq
                apply hne
                exact add_left_cancel (heq.trans (htarget_eq b))
              · intro hnot
                simp [Finsupp.notMem_support_iff.mp hnot]
            · intro u₁ hu₁ hne
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun u₂ hu₂ => ?_
              rw [if_neg]
              intro heq
              obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
              have hlt1 : observedLength ell u₁ < M_s := by
                have hle : observedLength ell u₁ ≤ M_s := le_topVal (observedLength ell) hs hu₁
                exact lt_of_le_of_ne hle fun h => hne (hinj_fix s fs u₁ hu₁ us hus_mem (h.trans hus_val.symm))
              have hle2 : observedLength ell w ≤ ell b + L := hL_max b w hw
              have hsum : observedLength ell tb = observedLength ell u₁ + beta * observedLength ell w := by
                rw [← heq, obsLen_add, ell_pow_hom lengths 1 w, pow_one]
              exact lt_irrefl (0:ℝ) (by linear_combination hlt1 + mul_le_mul_of_nonneg_left hle2 hb.le + hsum - htb_obs)
            · intro h; exact absurd hus_mem h
          simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
            Finsupp.sub_apply, h1, h2, h4, zero_sub, add_zero, Pi.smul_apply, smul_eq_mul,
            hRHS_b, hγ_uγ, neg_neg] at hb_eq
          exact mul_left_cancel₀ hus_nz hb_eq.symm
        -- Perform one gauge step: `f_step := -(c₀ • mon v₀)`, shifting `η₁ = η' + f_step • bdRow Dsp`:
        let f_step : Lau (p + 1) := -(c₀ • mon v₀)
        have ff_step : Dsp.projLau f_step = f_step := by
          simp only [f_step, map_neg, map_zsmul, Dsp.projLau_mon, hv₀_P]
        let η₁ : Fin (p + 1) → Lau (p + 1) := η' + f_step • bdRow Dsp
        let γ₁ : Lau (p + 1) := γ' - s * mu sigma 1 f_step + f_step
        have fη₁ : ∀ a, Dsp.projLau (η₁ a) = η₁ a := fun a => by
          simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, fη' a, ff_step,
            bdRow, map_sub, map_one, projLau_idem]
        have fγ₁ : Dsp.projLau γ₁ = γ₁ := by
          simp only [γ₁, map_add, map_sub, map_mul, fγ', fs, Dsp.projLau_fix_mu ff_step 1, ff_step]
        have heig₁ := wedge_eigen_gauge_shift Dsp heig' f_step
        -- Show `score η₁ < score η'`:
        have hscore_lt : score η₁ < score η' := by
          let w_fn : Fin (p + 1) → (Fin (p + 1) → ℤ) → ℕ := fun b v =>
            if α_top < observedLength ell v - ell b
            then Nat.ceil ((observedLength ell v - ell b - α_top) / ℓ_min)
            else 0
          have hterm_lt : ∀ b : Fin (p + 1),
              ∑ v ∈ (η₁ b).coeff.support, w_fn b v < ∑ v ∈ (η' b).coeff.support, w_fn b v := by
            intro b
            let vb : Fin (p + 1) → ℤ := v₀ + Dsp.P *ᵥ Pi.single b 1
            have hvb_mem : vb ∈ (η' b).coeff.support := by
              rw [Finsupp.mem_support_iff, hcoeff_all b]; exact hc₀_ne
            have hvb_ne_v0 : vb ≠ v₀ := by
              intro h
              have := congrArg (observedLength ell) h
              rw [obsLen_add, observedLength_proj_eq hb lengths Dsp, obs_single] at this
              linarith [lengths.1 b]
            have hη₁_eq : η₁ b = η' b - AddMonoidAlgebra.single vb c₀ + AddMonoidAlgebra.single v₀ c₀ := by
              have h1 : f_step * bdRow Dsp b =
                  -(AddMonoidAlgebra.single vb c₀) + AddMonoidAlgebra.single v₀ c₀ := by
                show f_step * bdRow Dsp b =
                  -(AddMonoidAlgebra.single (v₀ + Dsp.P *ᵥ Pi.single b 1) c₀) +
                    AddMonoidAlgebra.single v₀ c₀
                have hm : mon v₀ * mon (Dsp.P *ᵥ Pi.single b 1) = mon (v₀ + Dsp.P *ᵥ Pi.single b 1) := by
                  simp only [mon, AddMonoidAlgebra.single_mul_single, mul_one]
                have hsm : ∀ v : Fin (p + 1) → ℤ, c₀ • mon v = AddMonoidAlgebra.single v c₀ := fun v => by
                  rw [mon, AddMonoidAlgebra.smul_single', mul_one]
                simp only [f_step, bdRow, Dsp.projLau_mon]
                rw [neg_mul, smul_mul_assoc, mul_sub, mul_one, hm, smul_sub, hsm, hsm]
                abel
              simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]; ring
            have hvb_not : vb ∉ (η₁ b).coeff.support := by
              rw [Finsupp.mem_support_iff, hη₁_eq, AddMonoidAlgebra.coeff_add,
                AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply,
                AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne hvb_ne_v0,
                hcoeff_all b, sub_self, add_zero]
              exact fun h => h rfl
            have hsub_supp : (η₁ b).coeff.support ⊆ ((η' b).coeff.support.erase vb) ∪ {v₀} := by
              intro v hv
              rw [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
              by_cases hvv0 : v = v₀
              · right; exact hvv0
              · left
                have hne_vb : v ≠ vb := fun h => hvb_not (h ▸ hv)
                refine ⟨hne_vb, ?_⟩
                by_contra hnot
                apply Finsupp.mem_support_iff.mp hv
                rw [hη₁_eq, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
                  Finsupp.add_apply, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
                  AddMonoidAlgebra.coeff_single, Finsupp.notMem_support_iff.mp hnot,
                  Finsupp.single_eq_of_ne hne_vb, Finsupp.single_eq_of_ne hvv0]
                all_goals ring
            have hvb_obs : observedLength ell vb - ell b = L := by
              dsimp only [vb]; rw [obsLen_add, hv₀_obs, observedLength_proj_eq hb lengths Dsp, obs_single]; ring
            have hw_lt : w_fn b v₀ < w_fn b vb := by
              have hwvb : w_fn b vb = Nat.ceil ((L - α_top) / ℓ_min) := by
                simp only [w_fn, hvb_obs, hL_gt, ↓reduceIte]
              have hwvb_pos : 0 < w_fn b vb := by
                rw [hwvb, Nat.ceil_pos]
                exact div_pos (sub_pos.mpr hL_gt) hℓ_min0
              rw [hwvb]
              rw [hwvb] at hwvb_pos
              by_cases hgt_v0 : α_top < observedLength ell v₀ - ell b
              · have hw0 : w_fn b v₀ = Nat.ceil ((observedLength ell v₀ - ell b - α_top) / ℓ_min) :=
                  if_pos hgt_v0
                rw [hw0]
                have hdiff_le : (observedLength ell v₀ - ell b - α_top) / ℓ_min + 1 ≤
                    (L - α_top) / ℓ_min := by
                  rw [hv₀_obs]
                  have h1 : (L - ell b - α_top) / ℓ_min + 1 = (L - α_top - (ell b - ℓ_min)) / ℓ_min := by
                    field_simp [hℓ_min0.ne']; ring
                  rw [h1]
                  exact div_le_div_of_nonneg_right (by linarith [hℓ_min_le b]) hℓ_min0.le
                have hceil_le : Nat.ceil ((observedLength ell v₀ - ell b - α_top) / ℓ_min) + 1 ≤
                    Nat.ceil ((L - α_top) / ℓ_min) := by
                  have hpos : 0 ≤ (observedLength ell v₀ - ell b - α_top) / ℓ_min :=
                    div_nonneg (sub_nonneg.mpr hgt_v0.le) hℓ_min0.le
                  calc Nat.ceil ((observedLength ell v₀ - ell b - α_top) / ℓ_min) + 1
                      = Nat.ceil ((observedLength ell v₀ - ell b - α_top) / ℓ_min + (1 : ℕ)) :=
                        (Nat.ceil_add_natCast hpos 1).symm
                    _ ≤ Nat.ceil ((L - α_top) / ℓ_min) := by
                        push_cast; exact Nat.ceil_mono hdiff_le
                omega
              · have hw0 : w_fn b v₀ = 0 := if_neg hgt_v0
                rw [hw0]; exact hwvb_pos
            have hle1 : ∑ v ∈ (η₁ b).coeff.support, w_fn b v ≤
                ∑ v ∈ ((η' b).coeff.support.erase vb) ∪ {v₀}, w_fn b v :=
              Finset.sum_le_sum_of_subset hsub_supp
            have hle2 : ∑ v ∈ ((η' b).coeff.support.erase vb) ∪ {v₀}, w_fn b v ≤
                (∑ v ∈ (η' b).coeff.support.erase vb, w_fn b v) + w_fn b v₀ := by
              by_cases hv0_in : v₀ ∈ (η' b).coeff.support.erase vb
              · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv0_in)]
                omega
              · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hv0_in), Finset.sum_singleton]
            have heq_orig : ∑ v ∈ (η' b).coeff.support, w_fn b v =
                (∑ v ∈ (η' b).coeff.support.erase vb, w_fn b v) + w_fn b vb := by
              exact (Finset.add_sum_erase _ _ hvb_mem).symm.trans (Nat.add_comm _ _)
            omega
          exact Finset.sum_lt_sum (fun b _ => (hterm_lt b).le)
            ⟨⟨0, Nat.succ_pos p⟩, Finset.mem_univ _, hterm_lt ⟨0, Nat.succ_pos p⟩⟩
        obtain ⟨f_rest, ff_rest, hrest_b⟩ := ih (score η₁) (hscore ▸ hscore_lt) η₁ γ₁ rfl fη₁ fγ₁ heig₁
        refine ⟨f_step + f_rest, by rw [map_add, ff_step, ff_rest], fun a v hv => ?_⟩
        have heq : η' a + (f_step + f_rest) * bdRow Dsp a = η₁ a + f_rest * bdRow Dsp a := by
          simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq] at hv
        exact hrest_b a v hv
  obtain ⟨f, ff, hη_b⟩ := hmain (score η) η γ rfl fη fγ heig
  refine ⟨f, ff, hη_b, ?_⟩
  have fη' : ∀ a, Dsp.projLau ((η + f • bdRow Dsp) a) = (η + f • bdRow Dsp) a := fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, fη a, ff,
      bdRow, map_sub, map_one, projLau_idem]
  have fγ' : Dsp.projLau (γ - s * mu sigma 1 f + f) = γ - s * mu sigma 1 f + f := by
    simp only [map_add, map_sub, map_mul, fγ, fs, Dsp.projLau_fix_mu ff 1, ff]
  exact hγ_of_η_bound (η + f • bdRow Dsp) (γ - s * mu sigma 1 f + f) fη' fγ'
    (wedge_eigen_gauge_shift Dsp heig f) hη_b

/-! ## Section 3, part 2: the bottom strip and the dual canonical gauges

The lowest terms of a solution of `(η - γ • w) ᵥ* A = s • μ₁ η` sit at one common exponent `u₀` in
every letter, so the gauge `c • mon u₀` lifts all of them by one tile. Run after `ell_strip_top`
it gives the two-sided top gauge `(α_top, ℓ_a + α_top]`; run once more it gives the bottom gauge
`[α_bot, ℓ_a + α_bot)`, and the two gauges differ by a defect `g` living strictly between
`α_top` and `α_bot`. -/

section BottomStrip

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

theorem obs_mat (lengths : sigma.LengthVec beta ell) (v : Fin (p + 1) → ℤ) :
    observedLength ell (sigma.mat *ᵥ v) = beta * observedLength ell v := by
  have h := ell_pow_hom lengths 1 v; simpa using h

theorem coeff_mul_mon {n : ℕ} (f : Lau n) (w v : Fin n → ℤ) :
    (f * mon w).coeff v = f.coeff (v - w) := by
  have h := coeff_mon_mul w f (v - w)
  rw [add_sub_cancel] at h
  rw [mul_comm]; exact h

/-- One column of the eigen-equation's left side. -/
theorem col_split (Dsp : SplitData sigma) (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (b : Fin (p + 1)) :
    ((η - γ • bdRow Dsp) ᵥ* projSubLau Dsp) b =
      (η ᵥ* projSubLau Dsp) b - γ * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1)) + γ := by
  have hwt : (bdRow Dsp ᵥ* projSubLau Dsp) b = mu sigma 1 (bdRow Dsp b) := by
    have h := projLau_bd_row_projSubLau Dsp b
    simpa [Matrix.vecMul, dotProduct, bdRow, projSubLau] using h
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt]
  have hmu_w : mu sigma 1 (bdRow Dsp b) = mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1)) - 1 := by
    simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon, pow_one]
  rw [hmu_w]; ring

theorem projSubLau_eq_iter_one (Dsp : SplitData sigma) (a b : Fin (p + 1)) :
    projSubLau Dsp a b = projSubLauIter Dsp 1 a b := by
  simp only [projSubLau, projSubLauIter, Matrix.of_apply, subLau, Subst.iter]

/-- Tiles start at height `≥ 0`. -/
theorem vecMul_projSubLau_low (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {η : Fin (p + 1) → Lau (p + 1)} {K : ℝ}
    (hK : ∀ a v, v ∈ (η a).coeff.support → K ≤ observedLength ell v) (b : Fin (p + 1))
    {u : Fin (p + 1) → ℤ} (hu : u ∈ ((η ᵥ* projSubLau Dsp) b).coeff.support) :
    K ≤ observedLength ell u := by
  obtain ⟨a, _, ha⟩ := support_finset_sum_exists hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add ha
  have h1 := hK a u₁ hu₁
  beta_reduce at hu₂
  rw [projSubLau_eq_iter_one] at hu₂
  have h2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a b u₂ hu₂).1
  rw [obsLen_add]; linarith

/-- Tiles of letter `a` in `σ(b)` end by `β ℓ_b`. -/
theorem vecMul_projSubLau_high (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {η : Fin (p + 1) → Lau (p + 1)} {L : ℝ}
    (hL : ∀ a v, v ∈ (η a).coeff.support → observedLength ell v ≤ ell a + L) (b : Fin (p + 1))
    {u : Fin (p + 1) → ℤ} (hu : u ∈ ((η ᵥ* projSubLau Dsp) b).coeff.support) :
    observedLength ell u ≤ beta * ell b + L := by
  obtain ⟨a, _, ha⟩ := support_finset_sum_exists hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add ha
  have h1 := hL a u₁ hu₁
  beta_reduce at hu₂
  rw [projSubLau_eq_iter_one] at hu₂
  have h2 := (projSubLauIter_support_ell_bounds hb lengths Dsp 1 a b u₂ hu₂).2
  rw [pow_one] at h2
  rw [obsLen_add]; linarith

theorem s_mul_mu_low (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) {s f : Lau (p + 1)}
    {m_s K : ℝ} (hs_lo : ∀ u ∈ s.coeff.support, m_s ≤ observedLength ell u)
    (hf_lo : ∀ v ∈ f.coeff.support, K ≤ observedLength ell v)
    {u : Fin (p + 1) → ℤ} (hu : u ∈ (s * mu sigma 1 f).coeff.support) :
    m_s + beta * K ≤ observedLength ell u := by
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hu
  obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
  rw [obsLen_add, ell_pow_hom lengths 1 w, pow_one]
  have h1 := hs_lo u₁ hu₁
  have h2 := mul_le_mul_of_nonneg_left (hf_lo w hw) hb.le
  linarith

theorem s_mul_mu_high (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) {s f : Lau (p + 1)}
    {M_s K : ℝ} (hs_hi : ∀ u ∈ s.coeff.support, observedLength ell u ≤ M_s)
    (hf_hi : ∀ v ∈ f.coeff.support, observedLength ell v ≤ K)
    {u : Fin (p + 1) → ℤ} (hu : u ∈ (s * mu sigma 1 f).coeff.support) :
    observedLength ell u ≤ M_s + beta * K := by
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hu
  obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
  rw [obsLen_add, ell_pow_hom lengths 1 w, pow_one]
  have h1 := hs_hi u₁ hu₁
  have h2 := mul_le_mul_of_nonneg_left (hf_hi w hw) hb.le
  linarith

/-- `μ₁` is injective on `P`-fixed exponents. -/
theorem mu_one_coeff_fix (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {f : Lau (p + 1)}
    (ff : Dsp.projLau f = f) {w : Fin (p + 1) → ℤ} (hw : Dsp.P *ᵥ w = w) :
    (mu sigma 1 f).coeff (sigma.mat *ᵥ w) = f.coeff w := by
  classical
  have key : ∀ v ∈ f.coeff.support, sigma.mat *ᵥ v = sigma.mat *ᵥ w → v = w := by
    intro v hv heq
    apply Dsp.ell_inj_on_proj hb nil lengths
      (Dsp.projLau_support (by rw [ff]; exact Finsupp.mem_support_iff.mp hv)) hw
    have := congrArg (observedLength ell) heq
    rw [obs_mat lengths, obs_mat lengths] at this
    exact mul_left_cancel₀ hb.ne' this
  conv_lhs => rw [expand f, map_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hwm : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single w]
    · rw [mu_single, pow_one]; simp [AddMonoidAlgebra.coeff_single]
    · intro v hv hne
      rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      exact fun heq => hne (key v hv heq)
    · intro h; exact absurd hwm h
  · rw [Finsupp.notMem_support_iff.mp hwm]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [mu_single, pow_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro heq
    exact hwm (by rw [← key v hv heq]; exact hv)

/-- The lowest coefficient of `s * μ₁ f`. -/
theorem s_mul_mu_coeff_low (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s f : Lau (p + 1)}
    (ff : Dsp.projLau f = f) {us w : Fin (p + 1) → ℤ} (hus : us ∈ s.coeff.support)
    (hus_low : ∀ u ∈ s.coeff.support, u ≠ us → observedLength ell us < observedLength ell u)
    (hw : Dsp.P *ᵥ w = w)
    (hw_low : ∀ v ∈ f.coeff.support, observedLength ell w ≤ observedLength ell v) :
    (s * mu sigma 1 f).coeff (us + sigma.mat *ᵥ w) = s.coeff us * f.coeff w := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single us]
  · rw [Finsupp.sum]
    by_cases hMw : sigma.mat *ᵥ w ∈ (mu sigma 1 f).coeff.support
    · rw [Finset.sum_eq_single (sigma.mat *ᵥ w)]
      · rw [if_pos rfl, mu_one_coeff_fix hb nil lengths Dsp ff hw]
      · intro u _ hne
        rw [if_neg]; exact fun h => hne (add_left_cancel h)
      · intro h; exact absurd hMw h
    · rw [Finset.sum_eq_zero]
      · rw [← mu_one_coeff_fix hb nil lengths Dsp ff hw, Finsupp.notMem_support_iff.mp hMw,
          mul_zero]
      · intro u hu
        rw [if_neg]
        intro h
        exact hMw (add_left_cancel h ▸ hu)
  · intro u₁ hu₁ hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun u₂ hu₂ => ?_
    rw [if_neg]
    intro heq
    obtain ⟨v, hv, rfl⟩ := mem_support_mu_exists hu₂
    rw [pow_one] at heq
    have h1 := hus_low u₁ hu₁ hne
    have h2 := mul_le_mul_of_nonneg_left (hw_low v hv) hb.le
    have h3 := congrArg (observedLength ell) heq
    rw [obsLen_add, obsLen_add, obs_mat lengths, obs_mat lengths] at h3
    linarith
  · intro h; exact absurd hus h

/-- **Bottom `γ`-bound.** If every `η a` lies at height `≥ K`, then `γ` lies at height
`≥ c` for every `c ≤ min K (m_s + β K)`. -/
theorem gamma_low_bound (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {s : Lau (p + 1)} {η : Fin (p + 1) → Lau (p + 1)} {γ : Lau (p + 1)}
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    {m_s K c : ℝ} (hs_lo : ∀ u ∈ s.coeff.support, m_s ≤ observedLength ell u)
    (hK : ∀ a v, v ∈ (η a).coeff.support → K ≤ observedLength ell v)
    (hc1 : c ≤ K) (hc2 : c ≤ m_s + beta * K) :
    ∀ u ∈ γ.coeff.support, c ≤ observedLength ell u := by
  classical
  by_contra hbad
  push Not at hbad
  obtain ⟨u₀, hu₀, hlt⟩ := hbad
  obtain ⟨uγ, huγ, huγ_min⟩ := γ.coeff.support.exists_min_image (observedLength ell) ⟨u₀, hu₀⟩
  have hlt' : observedLength ell uγ < c := lt_of_le_of_lt (huγ_min u₀ hu₀) hlt
  have hb_eq : (((η - γ • bdRow Dsp) ᵥ* projSubLau Dsp) 0).coeff uγ =
      ((s • fun b => mu sigma 1 (η b)) 0).coeff uγ := by rw [heig]
  rw [col_split, Pi.smul_apply, smul_eq_mul] at hb_eq
  have h1 : ((η ᵥ* projSubLau Dsp) 0).coeff uγ = 0 := by
    by_contra hne
    have := vecMul_projSubLau_low hb lengths Dsp hK 0 (Finsupp.mem_support_iff.mpr hne)
    linarith
  have h2 : (γ * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1))).coeff uγ = 0 := by
    rw [coeff_mul_mon]
    by_contra hne
    have hle := huγ_min _ (Finsupp.mem_support_iff.mpr hne)
    rw [obsLen_sub, obs_mat lengths, observedLength_proj_eq hb lengths Dsp, obs_single] at hle
    linarith [mul_pos hb (lengths.1 0)]
  have h3 : (s * mu sigma 1 (η 0)).coeff uγ = 0 := by
    by_contra hne
    have := s_mul_mu_low hb lengths hs_lo (hK 0) (Finsupp.mem_support_iff.mpr hne)
    linarith
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, h1, h2, h3, sub_zero, zero_add] at hb_eq
  exact Finsupp.mem_support_iff.mp huγ hb_eq

/-- **Top `γ`-bound.** If every `η a` lies at height `≤ ℓ_a + L`, then `γ` lies at height
`≤ c` for every `c ≥ max L (M_s + β L)`. -/
theorem gamma_high_bound (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {s : Lau (p + 1)} {η : Fin (p + 1) → Lau (p + 1)} {γ : Lau (p + 1)}
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    {M_s L c : ℝ} (hs_hi : ∀ u ∈ s.coeff.support, observedLength ell u ≤ M_s)
    (hL : ∀ a v, v ∈ (η a).coeff.support → observedLength ell v ≤ ell a + L)
    (hc1 : L ≤ c) (hc2 : M_s + beta * L ≤ c) :
    ∀ u ∈ γ.coeff.support, observedLength ell u ≤ c := by
  classical
  by_contra hbad
  push Not at hbad
  obtain ⟨u₀, hu₀, hlt⟩ := hbad
  obtain ⟨uγ, huγ, huγ_max⟩ := γ.coeff.support.exists_max_image (observedLength ell) ⟨u₀, hu₀⟩
  have hgt : c < observedLength ell uγ := lt_of_lt_of_le hlt (huγ_max u₀ hu₀)
  have hXobs : observedLength ell (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) = beta * ell 0 := by
    rw [obs_mat lengths, observedLength_proj_eq hb lengths Dsp, obs_single]
  have hT : observedLength ell (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) =
      observedLength ell uγ + beta * ell 0 := by rw [obsLen_add, hXobs]
  have hb_eq : (((η - γ • bdRow Dsp) ᵥ* projSubLau Dsp) 0).coeff
        (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) =
      ((s • fun b => mu sigma 1 (η b)) 0).coeff (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) := by
    rw [heig]
  rw [col_split, Pi.smul_apply, smul_eq_mul] at hb_eq
  have h1 : ((η ᵥ* projSubLau Dsp) 0).coeff (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) = 0 := by
    by_contra hne
    have := vecMul_projSubLau_high hb lengths Dsp hL 0 (Finsupp.mem_support_iff.mpr hne)
    linarith
  have h2 : (γ * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1))).coeff
      (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) = γ.coeff uγ := by
    rw [coeff_mul_mon, add_sub_cancel_right]
  have h3 : γ.coeff (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) = 0 := by
    by_contra hne
    have := huγ_max _ (Finsupp.mem_support_iff.mpr hne)
    linarith [mul_pos hb (lengths.1 0)]
  have h4 : (s * mu sigma 1 (η 0)).coeff (uγ + sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single 0 1)) = 0 := by
    by_contra hne
    have := s_mul_mu_high hb lengths hs_hi (fun v hv => hL 0 v hv) (Finsupp.mem_support_iff.mpr hne)
    rw [mul_add] at this
    linarith
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, h1, h2, h3, h4, zero_sub, add_zero, neg_eq_zero] at hb_eq
  exact Finsupp.mem_support_iff.mp huγ hb_eq

/-- **The bottom strip**, for any downward-closed set `bad` of heights below `α_bot` and any
condition `topOK` on top excesses that `bad` implies: a gauge `f` clears every `bad` height
from every `η a` while keeping `topOK`. -/
theorem ell_strip_bot (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s : Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0) (bad topOK : ℝ → Prop) (τ : ℝ)
    (hbad_lt : ∀ x, bad x → x < -minLen ell s hs / (beta - 1))
    (hbad_le : ∀ x, bad x → x ≤ τ)
    (hbad_down : ∀ x y, bad x → y ≤ x → bad y)
    (hbad_top : ∀ x, bad x → topOK x)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (fη : ∀ a, Dsp.projLau (η a) = η a) (fγ : Dsp.projLau γ = γ)
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    (htop : ∀ a v, v ∈ (η a).coeff.support → topOK (observedLength ell v - ell a)) :
    ∃ f : Lau (p + 1), Dsp.projLau f = f ∧
      ∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
        topOK (observedLength ell v - ell a) ∧ ¬ bad (observedLength ell v) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  have hs_lo : ∀ u ∈ s.coeff.support, minLen ell s hs ≤ observedLength ell u :=
    fun u hu => Finset.inf'_le _ hu
  obtain ⟨us, hus, hus_val⟩ : ∃ us ∈ s.coeff.support, observedLength ell us = minLen ell s hs := by
    obtain ⟨u, hu, e⟩ := Finset.exists_mem_eq_inf' (lau_support_nonempty hs) (observedLength ell)
    exact ⟨u, hu, e.symm⟩
  have hP_of_fix : ∀ g : Lau (p + 1), Dsp.projLau g = g → ∀ v ∈ g.coeff.support, Dsp.P *ᵥ v = v :=
    fun g fg v hv => Dsp.projLau_support (by rw [fg]; exact Finsupp.mem_support_iff.mp hv)
  have hus_low : ∀ u ∈ s.coeff.support, u ≠ us → observedLength ell us < observedLength ell u := by
    intro u hu hne
    refine lt_of_le_of_ne (hus_val ▸ hs_lo u hu) fun e => hne ?_
    exact Dsp.ell_inj_on_proj hb nil lengths (hP_of_fix s fs u hu) (hP_of_fix s fs us hus) e.symm
  have hus_nz : s.coeff us ≠ 0 := Finsupp.mem_support_iff.mp hus
  obtain ⟨ℓ_min, hℓ0, hℓle⟩ : ∃ ℓ_min : ℝ, 0 < ℓ_min ∧ ∀ a, ℓ_min ≤ ell a := by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ ell Finset.univ_nonempty
    exact ⟨ell a₀, lengths.1 a₀, fun a => ha₀ a (Finset.mem_univ a)⟩
  let wt : (Fin (p + 1) → ℤ) → ℕ := fun v =>
    if bad (observedLength ell v) then ⌈(τ - observedLength ell v) / ℓ_min⌉₊ + 1 else 0
  let score : (Fin (p + 1) → Lau (p + 1)) → ℕ := fun η' =>
    ∑ a, ∑ v ∈ (η' a).coeff.support, wt v
  have hmain : ∀ k : ℕ, ∀ (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1)), score η = k →
      (∀ a, Dsp.projLau (η a) = η a) → Dsp.projLau γ = γ →
      (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)) →
      (∀ a v, v ∈ (η a).coeff.support → topOK (observedLength ell v - ell a)) →
      ∃ f : Lau (p + 1), Dsp.projLau f = f ∧
        ∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
          topOK (observedLength ell v - ell a) ∧ ¬ bad (observedLength ell v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
    intro η γ hscore fη fγ heig htop
    by_cases hall : ∀ a v, v ∈ (η a).coeff.support → ¬ bad (observedLength ell v)
    · refine ⟨0, map_zero _, fun a v hv => ?_⟩
      rw [zero_mul, add_zero] at hv
      exact ⟨htop a v hv, hall a v hv⟩
    push Not at hall
    obtain ⟨a₁, v₁, hv₁, hbad₁⟩ := hall
    let pairs : Finset (Fin (p + 1) × (Fin (p + 1) → ℤ)) :=
      Finset.univ.biUnion fun a => ((η a).coeff.support).image fun v => (a, v)
    have hmem_pairs : ∀ a v, v ∈ (η a).coeff.support → (a, v) ∈ pairs := fun a v hv =>
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
    obtain ⟨⟨a₀, u₀⟩, hmem₀, hmin₀⟩ :=
      Finset.exists_min_image pairs (fun x => observedLength ell x.2) ⟨_, hmem_pairs a₁ v₁ hv₁⟩
    have hu₀ : u₀ ∈ (η a₀).coeff.support := by
      obtain ⟨a', _, hmem⟩ := Finset.mem_biUnion.mp hmem₀
      obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hmem
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hv'
    have hK : ∀ a v, v ∈ (η a).coeff.support → observedLength ell u₀ ≤ observedLength ell v :=
      fun a v hv => hmin₀ (a, v) (hmem_pairs a v hv)
    have hbadK : bad (observedLength ell u₀) := hbad_down _ _ hbad₁ (hK a₁ v₁ hv₁)
    have hKexp : minLen ell s hs + beta * observedLength ell u₀ < observedLength ell u₀ := by
      have h := hbad_lt _ hbadK
      rw [lt_div_iff₀ hbm1] at h
      linarith
    have hu₀P : Dsp.P *ᵥ u₀ = u₀ := hP_of_fix _ (fη a₀) u₀ hu₀
    have hγ_lo := gamma_low_bound hb lengths Dsp heig hs_lo hK hKexp.le le_rfl
    have hT : observedLength ell (us + sigma.mat *ᵥ u₀) =
        minLen ell s hs + beta * observedLength ell u₀ := by
      rw [obsLen_add, hus_val, obs_mat lengths]
    have hcol : ∀ b, γ.coeff (us + sigma.mat *ᵥ u₀) = s.coeff us * (η b).coeff u₀ := by
      intro b
      have hb_eq : (((η - γ • bdRow Dsp) ᵥ* projSubLau Dsp) b).coeff (us + sigma.mat *ᵥ u₀) =
          ((s • fun b => mu sigma 1 (η b)) b).coeff (us + sigma.mat *ᵥ u₀) := by rw [heig]
      rw [col_split, Pi.smul_apply, smul_eq_mul,
        s_mul_mu_coeff_low hb nil lengths Dsp (fη b) hus hus_low hu₀P (hK b)] at hb_eq
      have h1 : ((η ᵥ* projSubLau Dsp) b).coeff (us + sigma.mat *ᵥ u₀) = 0 := by
        by_contra hne
        have := vecMul_projSubLau_low hb lengths Dsp hK b (Finsupp.mem_support_iff.mpr hne)
        linarith
      have h2 : (γ * mon (sigma.mat *ᵥ (Dsp.P *ᵥ Pi.single b 1))).coeff
          (us + sigma.mat *ᵥ u₀) = 0 := by
        rw [coeff_mul_mon]
        by_contra hne
        have hle := hγ_lo _ (Finsupp.mem_support_iff.mpr hne)
        rw [obsLen_sub, hT, obs_mat lengths, observedLength_proj_eq hb lengths Dsp,
          obs_single] at hle
        linarith [mul_pos hb (lengths.1 b)]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
        Finsupp.sub_apply, h1, h2, sub_zero, zero_add] at hb_eq
      exact hb_eq
    have hc_ne : (η a₀).coeff u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
    have hcoeff : ∀ b, (η b).coeff u₀ = (η a₀).coeff u₀ := fun b =>
      mul_left_cancel₀ hus_nz ((hcol b).symm.trans (hcol a₀))
    let c : ℤ := (η a₀).coeff u₀
    let f_step : Lau (p + 1) := c • mon u₀
    have ff_step : Dsp.projLau f_step = f_step := by
      simp only [f_step, map_zsmul, Dsp.projLau_mon, hu₀P]
    let η₁ : Fin (p + 1) → Lau (p + 1) := η + f_step • bdRow Dsp
    let γ₁ : Lau (p + 1) := γ - s * mu sigma 1 f_step + f_step
    have fη₁ : ∀ a, Dsp.projLau (η₁ a) = η₁ a := fun a => by
      simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, fη a, ff_step,
        bdRow, map_sub, map_one, projLau_idem]
    have fγ₁ : Dsp.projLau γ₁ = γ₁ := by
      simp only [γ₁, map_add, map_sub, map_mul, fγ, fs, Dsp.projLau_fix_mu ff_step 1, ff_step]
    have heig₁ := wedge_eigen_gauge_shift Dsp heig f_step
    have hη₁ : ∀ b, η₁ b = η b + AddMonoidAlgebra.single (u₀ + Dsp.P *ᵥ Pi.single b 1) c -
        AddMonoidAlgebra.single u₀ c := by
      intro b
      have hm : mon u₀ * mon (Dsp.P *ᵥ Pi.single b 1) = mon (u₀ + Dsp.P *ᵥ Pi.single b 1) := by
        simp only [mon, AddMonoidAlgebra.single_mul_single, mul_one]
      have hsm : ∀ v : Fin (p + 1) → ℤ, c • mon v = AddMonoidAlgebra.single v c := fun v => by
        rw [mon, AddMonoidAlgebra.smul_single', mul_one]
      simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f_step, bdRow, Dsp.projLau_mon]
      rw [smul_mul_assoc, mul_sub, mul_one, hm, smul_sub, hsm, hsm]
      abel
    have hne_shift : ∀ b, u₀ + Dsp.P *ᵥ Pi.single b 1 ≠ u₀ := by
      intro b h
      have := congrArg (observedLength ell) h
      rw [obsLen_add, observedLength_proj_eq hb lengths Dsp, obs_single] at this
      linarith [lengths.1 b]
    have hcoeff₁ : ∀ b, (η₁ b).coeff u₀ = 0 := by
      intro b
      rw [hη₁ b, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm (hne_shift b)), Finsupp.single_eq_same, hcoeff b]
      ring
    have hsupp₁ : ∀ b, (η₁ b).coeff.support ⊆
        ((η b).coeff.support.erase u₀) ∪ {u₀ + Dsp.P *ᵥ Pi.single b 1} := by
      intro b v hv
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hv1 : v = u₀ + Dsp.P *ᵥ Pi.single b 1
      · exact Or.inr hv1
      · left
        have hvu : v ≠ u₀ := fun h => by
          rw [h] at hv; exact Finsupp.mem_support_iff.mp hv (hcoeff₁ b)
        refine ⟨hvu, ?_⟩
        rw [Finsupp.mem_support_iff] at hv ⊢
        rwa [hη₁ b, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
          Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hvu, add_zero, sub_zero] at hv
    have hwt_lt : ∀ b, wt (u₀ + Dsp.P *ᵥ Pi.single b 1) < wt u₀ := by
      intro b
      have hobs : observedLength ell (u₀ + Dsp.P *ᵥ Pi.single b 1) =
          observedLength ell u₀ + ell b := by
        rw [obsLen_add, observedLength_proj_eq hb lengths Dsp, obs_single]
      have hw0 : wt u₀ = ⌈(τ - observedLength ell u₀) / ℓ_min⌉₊ + 1 := if_pos hbadK
      rw [hw0]
      by_cases hbn : bad (observedLength ell (u₀ + Dsp.P *ᵥ Pi.single b 1))
      · have hw1 : wt (u₀ + Dsp.P *ᵥ Pi.single b 1) =
            ⌈(τ - observedLength ell (u₀ + Dsp.P *ᵥ Pi.single b 1)) / ℓ_min⌉₊ + 1 := if_pos hbn
        have hle := hbad_le _ hbn
        rw [hw1, hobs]
        rw [hobs] at hle
        have hx : 0 ≤ (τ - (observedLength ell u₀ + ell b)) / ℓ_min :=
          div_nonneg (by linarith) hℓ0.le
        have hstep : (τ - (observedLength ell u₀ + ell b)) / ℓ_min + 1 ≤
            (τ - observedLength ell u₀) / ℓ_min := by
          rw [div_add_one hℓ0.ne']
          exact div_le_div_of_nonneg_right (by linarith [hℓle b]) hℓ0.le
        have := Nat.ceil_mono hstep
        rw [Nat.ceil_add_one hx] at this
        omega
      · have hw1 : wt (u₀ + Dsp.P *ᵥ Pi.single b 1) = 0 := if_neg hbn
        rw [hw1]; omega
    have hterm_lt : ∀ b, ∑ v ∈ (η₁ b).coeff.support, wt v < ∑ v ∈ (η b).coeff.support, wt v := by
      intro b
      have hu₀b : u₀ ∈ (η b).coeff.support := by
        rw [Finsupp.mem_support_iff, hcoeff b]; exact hc_ne
      have hle1 : ∑ v ∈ (η₁ b).coeff.support, wt v ≤
          ∑ v ∈ ((η b).coeff.support.erase u₀) ∪ {u₀ + Dsp.P *ᵥ Pi.single b 1}, wt v :=
        Finset.sum_le_sum_of_subset (hsupp₁ b)
      have hle2 : ∑ v ∈ ((η b).coeff.support.erase u₀) ∪ {u₀ + Dsp.P *ᵥ Pi.single b 1}, wt v ≤
          ∑ v ∈ (η b).coeff.support.erase u₀, wt v + wt (u₀ + Dsp.P *ᵥ Pi.single b 1) := by
        by_cases hin : u₀ + Dsp.P *ᵥ Pi.single b 1 ∈ (η b).coeff.support.erase u₀
        · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hin)]; omega
        · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hin), Finset.sum_singleton]
      have heq := Finset.sum_erase_add _ wt hu₀b
      have := hwt_lt b
      omega
    have hscore_lt : score η₁ < score η :=
      Finset.sum_lt_sum (fun b _ => (hterm_lt b).le) ⟨0, Finset.mem_univ _, hterm_lt 0⟩
    have htop₁ : ∀ a v, v ∈ (η₁ a).coeff.support → topOK (observedLength ell v - ell a) := by
      intro a v hv
      rcases Finset.mem_union.mp (hsupp₁ a hv) with h | h
      · exact htop a v (Finset.mem_of_mem_erase h)
      · rw [Finset.mem_singleton.mp h, obsLen_add, observedLength_proj_eq hb lengths Dsp,
          obs_single, add_sub_cancel_right]
        exact hbad_top _ hbadK
    obtain ⟨f_rest, ff_rest, hrest⟩ :=
      ih (score η₁) (hscore ▸ hscore_lt) η₁ γ₁ rfl fη₁ fγ₁ heig₁ htop₁
    refine ⟨f_step + f_rest, by rw [map_add, ff_step, ff_rest], fun a v hv => ?_⟩
    have heq : η a + (f_step + f_rest) * bdRow Dsp a = η₁ a + f_rest * bdRow Dsp a := by
      simp only [η₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq] at hv
    exact hrest a v hv
  exact hmain _ η γ rfl fη fγ heig htop

/-- A nonzero `P`-fixed `s` with `aug s = 0` has positive `ℓ`-diameter. -/
theorem minLen_lt_topVal_of_aug (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s : Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0) (hs1 : aug s = 0) :
    minLen ell s hs < topVal (observedLength ell) s hs := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨u, hu, hu_val⟩ := exists_topVal (observedLength ell) hs
  have hP_of_fix : ∀ v ∈ s.coeff.support, Dsp.P *ᵥ v = v :=
    fun v hv => Dsp.projLau_support (by rw [fs]; exact Finsupp.mem_support_iff.mp hv)
  have hall : ∀ v ∈ s.coeff.support, v = u := by
    intro v hv
    have h1 : minLen ell s hs ≤ observedLength ell v := Finset.inf'_le _ hv
    have h2 : observedLength ell v ≤ topVal (observedLength ell) s hs := le_topVal _ hs hv
    exact Dsp.ell_inj_on_proj hb nil lengths (hP_of_fix v hv) (hP_of_fix u hu) (by linarith)
  have hsingle : s = AddMonoidAlgebra.single u (s.coeff u) := by
    conv_lhs => rw [expand s]
    exact Finset.sum_eq_single u (fun v hv hne => absurd (hall v hv) hne) (fun h => absurd hu h)
  have haug : aug (AddMonoidAlgebra.single u (s.coeff u) : Lau (p + 1)) = s.coeff u := by
    simp [aug, AddMonoidAlgebra.lift_single]
  rw [hsingle, haug] at hs1
  exact Finsupp.mem_support_iff.mp hu hs1

/-- A gauge difference `g * w_a` confined to `(lo, hi)` confines `g` to `(lo, hi - ℓ_a)`. -/
theorem gauge_diff_window (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {g : Lau (p + 1)} (a : Fin (p + 1)) {lo hi : ℝ}
    (h : ∀ v ∈ (g * bdRow Dsp a).coeff.support, lo < observedLength ell v ∧ observedLength ell v < hi) :
    ∀ v ∈ g.coeff.support, lo < observedLength ell v ∧ observedLength ell v + ell a < hi := by
  classical
  intro v hv
  have hw : g * bdRow Dsp a = g * mon (Dsp.P *ᵥ Pi.single a 1) - g := by
    simp only [bdRow, Dsp.projLau_mon, mul_sub, mul_one]
  have hPa : observedLength ell (Dsp.P *ᵥ Pi.single a 1) = ell a := by
    rw [observedLength_proj_eq hb lengths Dsp, obs_single]
  obtain ⟨vmax, hvmax, hmax⟩ := g.coeff.support.exists_max_image (observedLength ell) ⟨v, hv⟩
  obtain ⟨vmin, hvmin, hmin⟩ := g.coeff.support.exists_min_image (observedLength ell) ⟨v, hv⟩
  have htop : vmax + Dsp.P *ᵥ Pi.single a 1 ∈ (g * bdRow Dsp a).coeff.support := by
    rw [Finsupp.mem_support_iff, hw, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_mul_mon, add_sub_cancel_right]
    have h0 : g.coeff (vmax + Dsp.P *ᵥ Pi.single a 1) = 0 := by
      by_contra hne
      have := hmax _ (Finsupp.mem_support_iff.mpr hne)
      rw [obsLen_add, hPa] at this
      linarith [lengths.1 a]
    rw [h0, sub_zero]
    exact Finsupp.mem_support_iff.mp hvmax
  have hbot : vmin ∈ (g * bdRow Dsp a).coeff.support := by
    rw [Finsupp.mem_support_iff, hw, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_mul_mon]
    have h0 : g.coeff (vmin - Dsp.P *ᵥ Pi.single a 1) = 0 := by
      by_contra hne
      have := hmin _ (Finsupp.mem_support_iff.mpr hne)
      rw [obsLen_sub, hPa] at this
      linarith [lengths.1 a]
    rw [h0, zero_sub, neg_ne_zero]
    exact Finsupp.mem_support_iff.mp hvmin
  have h1 := (h _ htop).2
  have h2 := (h _ hbot).1
  rw [obsLen_add, hPa] at h1
  exact ⟨lt_of_lt_of_le h2 (hmin v hv), by linarith [hmax v hv]⟩

end BottomStrip

section DualGauges

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- **The dual canonical gauges** (all `p`, all `q(0) ≠ 0`, no unit or irreducibility
assumption). For any `P`-fixed solution of `(η - γ • w) ᵥ* A = s • μ₁ η` with `s ≠ 0`,
`aug s = 0`, there are `P`-fixed gauges `f` and `g` such that, with `α_top = -max_ℓ s / (β - 1)`
and `α_bot = -min_ℓ s / (β - 1)`:
* the top gauge `η + f • w` sits in `(α_top, ℓ_a + α_top]` and its `γ` below `α_top`;
* the bottom gauge `η + (f + g) • w` sits in `[α_bot, ℓ_a + α_bot)` and its `γ` above `α_bot`;
* the defect `g` sits strictly between `α_top` and `α_bot`. -/
theorem dual_gauges (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s : Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0) (hs1 : aug s = 0)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (fη : ∀ a, Dsp.projLau (η a) = η a) (fγ : Dsp.projLau γ = γ)
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b))) :
    ∃ f g : Lau (p + 1), Dsp.projLau f = f ∧ Dsp.projLau g = g ∧
      (∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
        -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
          observedLength ell v ≤ ell a + -topVal (observedLength ell) s hs / (beta - 1)) ∧
      (∀ v ∈ (γ - s * mu sigma 1 f + f).coeff.support,
        observedLength ell v ≤ -topVal (observedLength ell) s hs / (beta - 1)) ∧
      (∀ a v, v ∈ (η a + (f + g) * bdRow Dsp a).coeff.support →
        -minLen ell s hs / (beta - 1) ≤ observedLength ell v ∧
          observedLength ell v < ell a + -minLen ell s hs / (beta - 1)) ∧
      (∀ v ∈ (γ - s * mu sigma 1 (f + g) + (f + g)).coeff.support,
        -minLen ell s hs / (beta - 1) ≤ observedLength ell v) ∧
      (∀ v ∈ g.coeff.support,
        -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
          observedLength ell v < -minLen ell s hs / (beta - 1)) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  have hdiam := minLen_lt_topVal_of_aug hb nil lengths Dsp fs hs hs1
  have hαtb : -topVal (observedLength ell) s hs / (beta - 1) < -minLen ell s hs / (beta - 1) :=
    div_lt_div_of_pos_right (by linarith) hbm1
  have hαt_eq : topVal (observedLength ell) s hs +
      beta * (-topVal (observedLength ell) s hs / (beta - 1)) =
        -topVal (observedLength ell) s hs / (beta - 1) := by
    field_simp [hbm1.ne']; ring
  have hαb_eq : minLen ell s hs + beta * (-minLen ell s hs / (beta - 1)) =
      -minLen ell s hs / (beta - 1) := by
    field_simp [hbm1.ne']; ring
  have hs_hi : ∀ u ∈ s.coeff.support, observedLength ell u ≤ topVal (observedLength ell) s hs :=
    fun u hu => le_topVal _ hs hu
  have hs_lo : ∀ u ∈ s.coeff.support, minLen ell s hs ≤ observedLength ell u :=
    fun u hu => Finset.inf'_le _ hu
  have fix_of : ∀ f : Lau (p + 1), Dsp.projLau f = f →
      ∀ a, Dsp.projLau ((η + f • bdRow Dsp) a) = (η + f • bdRow Dsp) a := fun f ff a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, fη a, ff, bdRow,
      map_sub, map_one, projLau_idem]
  have fixγ_of : ∀ f : Lau (p + 1), Dsp.projLau f = f →
      Dsp.projLau (γ - s * mu sigma 1 f + f) = γ - s * mu sigma 1 f + f := fun f ff => by
    simp only [map_add, map_sub, map_mul, fγ, fs, Dsp.projLau_fix_mu ff 1, ff]
  -- Step 1: strip the top.
  obtain ⟨f₀, ff₀, hη₀, -⟩ := ell_strip_top expands nil lengths Dsp fs hs η γ fη fγ heig
  -- Step 2: strip the bottom up to `α_top`, keeping the top.
  obtain ⟨f₁, ff₁, hη₁⟩ := ell_strip_bot expands nil lengths Dsp fs hs
    (· ≤ -topVal (observedLength ell) s hs / (beta - 1))
    (· ≤ -topVal (observedLength ell) s hs / (beta - 1))
    (-topVal (observedLength ell) s hs / (beta - 1))
    (fun _ hx => lt_of_le_of_lt hx hαtb) (fun _ hx => hx) (fun _ _ hx hy => le_trans hy hx)
    (fun _ hx => hx) (η + f₀ • bdRow Dsp) (γ - s * mu sigma 1 f₀ + f₀) (fix_of f₀ ff₀)
    (fixγ_of f₀ ff₀) (wedge_eigen_gauge_shift Dsp heig f₀)
    (fun a v hv => sub_le_iff_le_add'.mpr (hη₀ a v hv))
  have ff01 : Dsp.projLau (f₀ + f₁) = f₀ + f₁ := by rw [map_add, ff₀, ff₁]
  have htopG : ∀ a v, v ∈ (η a + (f₀ + f₁) * bdRow Dsp a).coeff.support →
      -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
        observedLength ell v ≤ ell a + -topVal (observedLength ell) s hs / (beta - 1) := by
    intro a v hv
    have e : η a + (f₀ + f₁) * bdRow Dsp a = (η + f₀ • bdRow Dsp) a + f₁ * bdRow Dsp a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at hv
    obtain ⟨h1, h2⟩ := hη₁ a v hv
    have h1' : observedLength ell v - ell a ≤ -topVal (observedLength ell) s hs / (beta - 1) := h1
    have h2' : ¬ observedLength ell v ≤ -topVal (observedLength ell) s hs / (beta - 1) := h2
    exact ⟨not_le.mp h2', by linarith⟩
  have hγtop : ∀ v ∈ (γ - s * mu sigma 1 (f₀ + f₁) + (f₀ + f₁)).coeff.support,
      observedLength ell v ≤ -topVal (observedLength ell) s hs / (beta - 1) :=
    gamma_high_bound hb lengths Dsp (wedge_eigen_gauge_shift Dsp heig (f₀ + f₁)) hs_hi
      (fun a v hv => (htopG a v hv).2) le_rfl hαt_eq.le
  -- Step 3: strip the bottom up to `α_bot`, keeping the top below `α_bot`.
  obtain ⟨g, fg, hη₂⟩ := ell_strip_bot expands nil lengths Dsp fs hs
    (· < -minLen ell s hs / (beta - 1)) (· < -minLen ell s hs / (beta - 1))
    (-minLen ell s hs / (beta - 1))
    (fun _ hx => hx) (fun _ hx => le_of_lt hx) (fun _ _ hx hy => lt_of_le_of_lt hy hx)
    (fun _ hx => hx) (η + (f₀ + f₁) • bdRow Dsp) (γ - s * mu sigma 1 (f₀ + f₁) + (f₀ + f₁))
    (fix_of _ ff01) (fixγ_of _ ff01) (wedge_eigen_gauge_shift Dsp heig (f₀ + f₁))
    (fun a v hv => by
      have h := (htopG a v hv).2
      show observedLength ell v - ell a < -minLen ell s hs / (beta - 1)
      linarith)
  have hbotG : ∀ a v, v ∈ (η a + (f₀ + f₁ + g) * bdRow Dsp a).coeff.support →
      -minLen ell s hs / (beta - 1) ≤ observedLength ell v ∧
        observedLength ell v < ell a + -minLen ell s hs / (beta - 1) := by
    intro a v hv
    have e : η a + (f₀ + f₁ + g) * bdRow Dsp a =
        (η + (f₀ + f₁) • bdRow Dsp) a + g * bdRow Dsp a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at hv
    obtain ⟨h1, h2⟩ := hη₂ a v hv
    have h1' : observedLength ell v - ell a < -minLen ell s hs / (beta - 1) := h1
    have h2' : ¬ observedLength ell v < -minLen ell s hs / (beta - 1) := h2
    exact ⟨not_lt.mp h2', by linarith⟩
  have hγbot : ∀ v ∈ (γ - s * mu sigma 1 (f₀ + f₁ + g) + (f₀ + f₁ + g)).coeff.support,
      -minLen ell s hs / (beta - 1) ≤ observedLength ell v :=
    gamma_low_bound hb lengths Dsp (wedge_eigen_gauge_shift Dsp heig (f₀ + f₁ + g)) hs_lo
      (fun a v hv => (hbotG a v hv).1) le_rfl hαb_eq.ge
  have hgw : ∀ v ∈ (g * bdRow Dsp 0).coeff.support,
      -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
        observedLength ell v < ell 0 + -minLen ell s hs / (beta - 1) := by
    intro v hv
    have e : g * bdRow Dsp 0 =
        (η 0 + (f₀ + f₁ + g) * bdRow Dsp 0) - (η 0 + (f₀ + f₁) * bdRow Dsp 0) := by ring
    rw [e] at hv
    rcases Finset.mem_union.mp (support_sub_subset hv) with h | h
    · obtain ⟨h1, h2⟩ := hbotG 0 v h
      exact ⟨lt_of_lt_of_le hαtb h1, h2⟩
    · obtain ⟨h1, h2⟩ := htopG 0 v h
      exact ⟨h1, by linarith⟩
  have hg := gauge_diff_window hb lengths Dsp 0 hgw
  refine ⟨f₀ + f₁, g, ff01, fg, htopG, hγtop, hbotG, hγbot, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hg v hv
  exact ⟨h1, by linarith⟩

end DualGauges

/-! ## Section 3, part 3: the four-disjoint-interval identity and the exact `L¹`/`L²` laws

With `θ_b = η^top_b + t^{P e_b} g` and `P_m = muProd s m`,
`P_m μ_m(θ_b) = γ^top_m + (η^top ᵥ* A_m)_b + t^{M^m P e_b} g - t^{M^m P e_b} γ^bot_m`, the four
pieces living in `(-∞, α_top]`, `(α_top, β^m ℓ_b + α_top]`, `(β^m ℓ_b + α_top, β^m ℓ_b + α_bot)` and
`[β^m ℓ_b + α_bot, ∞)`. The middle piece is the tiling of `σ^m(b)` by the `η^top_a` without overlap,
so every norm additive on disjoint supports splits exactly. -/

section FourIntervals

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- Iterated gauge shift of `γ_m = ∑_{j<m} P_j μ_j γ`. -/
theorem gammaIter_gauge (s γ f : Lau (p + 1)) (m : ℕ) :
    ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j (γ - s * mu sigma 1 f + f) =
      ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j γ -
        muProd sigma s m * mu sigma m f + f := by
  induction m with
  | zero => simp [muProd, mu_zero_level]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, muProd_succ]
    have e : mu sigma m (mu sigma 1 f) = mu sigma (m + 1) f := by rw [mu_comp, Nat.add_comm 1 m]
    simp only [map_add, map_sub, map_mul, e]
    ring

/-- One column of the level-`m` eigen-equation's left side. -/
theorem col_split_iter (Dsp : SplitData sigma) (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (m : ℕ) (b : Fin (p + 1)) :
    ((η - γ • bdRow Dsp) ᵥ* projSubLauIter Dsp m) b =
      (η ᵥ* projSubLauIter Dsp m) b -
        γ * mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single b 1)) + γ := by
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    bdRow_vecMul_projSubLauIter]
  simp only [bdRow, Dsp.projLau_mon, map_sub, map_one, mu_mon]
  ring

theorem gammaIter_high (expands : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {s γ : Lau (p + 1)} {m_s M_s : ℝ}
    (hs_b : ∀ v ∈ s.coeff.support, m_s ≤ observedLength ell v ∧ observedLength ell v ≤ M_s)
    (hγ : ∀ u ∈ γ.coeff.support, observedLength ell u ≤ -M_s / (beta - 1)) (m : ℕ) :
    ∀ u ∈ (∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j γ).coeff.support,
      observedLength ell u ≤ -M_s / (beta - 1) := by
  intro u hu
  have hb : 0 < beta := zero_lt_one.trans expands
  obtain ⟨j, _, hj⟩ := support_finset_sum_exists hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hj
  obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
  have h1 := (muProd_support_ell_bounds expands lengths hs_b j u₁ hu₁).2
  have h2 := mul_le_mul_of_nonneg_left (hγ w hw) (pow_pos hb j).le
  rw [obsLen_add, ell_pow_hom lengths j w]
  have e : M_s * (beta ^ j - 1) / (beta - 1) + beta ^ j * (-M_s / (beta - 1)) =
      -M_s / (beta - 1) := by ring
  linarith

theorem gammaIter_low (expands : 1 < beta) (lengths : sigma.LengthVec beta ell)
    {s γ : Lau (p + 1)} {m_s M_s : ℝ}
    (hs_b : ∀ v ∈ s.coeff.support, m_s ≤ observedLength ell v ∧ observedLength ell v ≤ M_s)
    (hγ : ∀ u ∈ γ.coeff.support, -m_s / (beta - 1) ≤ observedLength ell u) (m : ℕ) :
    ∀ u ∈ (∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j γ).coeff.support,
      -m_s / (beta - 1) ≤ observedLength ell u := by
  intro u hu
  have hb : 0 < beta := zero_lt_one.trans expands
  obtain ⟨j, _, hj⟩ := support_finset_sum_exists hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hj
  obtain ⟨w, hw, rfl⟩ := mem_support_mu_exists hu₂
  have h1 := (muProd_support_ell_bounds expands lengths hs_b j u₁ hu₁).1
  have h2 := mul_le_mul_of_nonneg_left (hγ w hw) (pow_pos hb j).le
  rw [obsLen_add, ell_pow_hom lengths j w]
  have e : m_s * (beta ^ j - 1) / (beta - 1) + beta ^ j * (-m_s / (beta - 1)) =
      -m_s / (beta - 1) := by ring
  linarith

/-- The level-`m` tiling: support and exact `L¹`/`L²` norms of `(η ᵥ* A_m)_b`. -/
theorem tiling_iter (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {η : Fin (p + 1) → Lau (p + 1)} {α : ℝ}
    (hη : ∀ a v, v ∈ (η a).coeff.support →
      α < observedLength ell v ∧ observedLength ell v ≤ ell a + α) (m : ℕ) (b : Fin (p + 1)) :
    (∀ v ∈ ((η ᵥ* projSubLauIter Dsp m) b).coeff.support,
        α < observedLength ell v ∧ observedLength ell v ≤ beta ^ m * ell b + α) ∧
      l1Norm ((η ᵥ* projSubLauIter Dsp m) b) = ∑ a, l1Norm (η a) * (ab (sigma.iter m b) a : ℝ) ∧
      l2Sq ((η ᵥ* projSubLauIter Dsp m) b) = ∑ a, l2Sq (η a) * (ab (sigma.iter m b) a : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := word_tiling_sum_disjoint_norms hb lengths Dsp hη (sigma.iter m b) 0
  have e : (η ᵥ* projSubLauIter Dsp m) b =
      ∑ a, η a * Dsp.projLau (chain (sigma.iter m b) 0 a) := rfl
  have hlen : len ell (sigma.iter m b) = beta ^ m * ell b := sigma.len_iter lengths m b
  rw [e]
  refine ⟨fun v hv => ?_, h2, h3⟩
  obtain ⟨hlo, hhi⟩ := h1 v hv
  rw [obs_zero, zero_add] at hlo
  rw [obs_zero, zero_add, hlen] at hhi
  exact ⟨hlo, hhi⟩

theorem support_mon_mul {n : ℕ} {X : Fin n → ℤ} {f : Lau n} {v : Fin n → ℤ}
    (hv : v ∈ (mon X * f).coeff.support) : ∃ u ∈ f.coeff.support, v = X + u := by
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := support_mul_mem_add hv
  have hu1_eq : u₁ = X := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hu₁ (by simp [mon, AddMonoidAlgebra.coeff_single, hne])
  exact ⟨u₂, hu₂, by rw [hu1_eq]⟩

/-- Four pieces with increasing `ℓ`-supports split any norm additive on disjoint supports. -/
theorem norm_four {n : ℕ} (ell : Fin n → ℝ) (N : Lau n → ℝ)
    (hN : ∀ f g : Lau n, Disjoint f.coeff.support g.coeff.support → N (f + g) = N f + N g)
    {S₁ S₂ S₃ S₄ : Lau n} {c₁ c₂ c₃ : ℝ} (hc₁₂ : c₁ ≤ c₂) (hc₂₃ : c₂ < c₃)
    (h₁ : ∀ u ∈ S₁.coeff.support, observedLength ell u ≤ c₁)
    (h₂ : ∀ u ∈ S₂.coeff.support, c₁ < observedLength ell u ∧ observedLength ell u ≤ c₂)
    (h₃ : ∀ u ∈ S₃.coeff.support, c₂ < observedLength ell u ∧ observedLength ell u < c₃)
    (h₄ : ∀ u ∈ S₄.coeff.support, c₃ ≤ observedLength ell u) :
    N (S₁ + S₂ + (S₃ + S₄)) = N S₁ + N S₂ + N S₃ + N S₄ := by
  have d12 : Disjoint S₁.coeff.support S₂.coeff.support :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by linarith [h₁ u hu1, (h₂ u hu2).1]
  have d34 : Disjoint S₃.coeff.support S₄.coeff.support :=
    Finset.disjoint_left.mpr fun u hu3 hu4 => by linarith [(h₃ u hu3).2, h₄ u hu4]
  have d : Disjoint (S₁ + S₂).coeff.support (S₃ + S₄).coeff.support := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have hle : observedLength ell u ≤ c₂ := by
      rcases Finset.mem_union.mp (support_add_subset hu) with h | h
      · linarith [h₁ u h]
      · exact (h₂ u h).2
    have hgt : c₂ < observedLength ell u := by
      rcases Finset.mem_union.mp (support_add_subset hu') with h | h
      · exact (h₃ u h).1
      · linarith [h₄ u h]
    linarith
  rw [hN _ _ d, hN _ _ d12, hN _ _ d34]; ring

theorem norm_three {n : ℕ} (ell : Fin n → ℝ) (N : Lau n → ℝ)
    (hN : ∀ f g : Lau n, Disjoint f.coeff.support g.coeff.support → N (f + g) = N f + N g)
    {S₁ S₂ S₃ : Lau n} {c₁ c₂ : ℝ}
    (h₁ : ∀ u ∈ S₁.coeff.support, observedLength ell u ≤ c₁)
    (h₂ : ∀ u ∈ S₂.coeff.support, c₁ < observedLength ell u ∧ observedLength ell u < c₂)
    (h₃ : ∀ u ∈ S₃.coeff.support, c₂ ≤ observedLength ell u) (hc : c₁ < c₂) :
    N (S₁ + S₂ + S₃) = N S₁ + N S₂ + N S₃ := by
  have d12 : Disjoint S₁.coeff.support S₂.coeff.support :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by linarith [h₁ u hu1, (h₂ u hu2).1]
  have d : Disjoint (S₁ + S₂).coeff.support S₃.coeff.support := by
    refine Finset.disjoint_left.mpr fun u hu hu3 => ?_
    have hlt : observedLength ell u < c₂ := by
      rcases Finset.mem_union.mp (support_add_subset hu) with h | h
      · linarith [h₁ u h]
      · exact (h₂ u h).2
    linarith [h₃ u hu3]
  rw [hN _ _ d, hN _ _ d12]

/-- **The four-disjoint-interval identity and the exact `L¹`/`L²` laws** (all `p`, all `q(0) ≠ 0`,
every level `m`, every letter `b`, no unit or irreducibility assumption). In the top gauge
`η^top = η + f • w` and with the defect `g` of the dual gauges, `θ_b = η^top_b + t^{P e_b} g`
satisfies
`‖P_m μ_m θ_b‖ = ‖P_m μ_m g‖ + ∑_a ‖η^top_a‖ · |σ^m(b)|_a`
for the `L¹` norm and for the squared `L²` norm. -/
theorem four_interval_of_gauges (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s : Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0) (hs1 : aug s = 0)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    {f g : Lau (p + 1)}
    (htop : ∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
      -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
        observedLength ell v ≤ ell a + -topVal (observedLength ell) s hs / (beta - 1))
    (hγtop : ∀ v ∈ (γ - s * mu sigma 1 f + f).coeff.support,
      observedLength ell v ≤ -topVal (observedLength ell) s hs / (beta - 1))
    (hγbot : ∀ v ∈ (γ - s * mu sigma 1 (f + g) + (f + g)).coeff.support,
      -minLen ell s hs / (beta - 1) ≤ observedLength ell v)
    (hgw : ∀ v ∈ g.coeff.support, -topVal (observedLength ell) s hs / (beta - 1) <
      observedLength ell v ∧ observedLength ell v < -minLen ell s hs / (beta - 1))
    (m : ℕ) (b : Fin (p + 1)) :
        l1Norm (muProd sigma s m *
            mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) =
          l1Norm (muProd sigma s m * mu sigma m g) +
            ∑ a, l1Norm (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) ∧
        l2Sq (muProd sigma s m *
            mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) =
          l2Sq (muProd sigma s m * mu sigma m g) +
            ∑ a, l2Sq (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  have hbm1 : 0 < beta - 1 := sub_pos.mpr expands
  have hdiam := minLen_lt_topVal_of_aug hb nil lengths Dsp fs hs hs1
  have hαtb : -topVal (observedLength ell) s hs / (beta - 1) < -minLen ell s hs / (beta - 1) :=
    div_lt_div_of_pos_right (by linarith) hbm1
  have hs_b : ∀ v ∈ s.coeff.support, minLen ell s hs ≤ observedLength ell v ∧
      observedLength ell v ≤ topVal (observedLength ell) s hs :=
    fun v hv => ⟨Finset.inf'_le _ hv, le_topVal _ hs hv⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G : Lau (p + 1),
      G = ∑ j ∈ Finset.range m, muProd sigma s j * mu sigma j (γ - s * mu sigma 1 f + f) :=
    ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G : Lau (p + 1),
      G = ∑ j ∈ Finset.range m,
        muProd sigma s j * mu sigma j (γ - s * mu sigma 1 (f + g) + (f + g)) := ⟨_, rfl⟩
  have hG : G₂ = G₁ - muProd sigma s m * mu sigma m g + g := by
    have e : γ - s * mu sigma 1 (f + g) + (f + g) =
        (γ - s * mu sigma 1 f + f) - s * mu sigma 1 g + g := by
      rw [map_add]; ring
    rw [hG₂, e, gammaIter_gauge, ← hG₁]
  have hiter : ((η + f • bdRow Dsp) - G₁ • bdRow Dsp) ᵥ* projSubLauIter Dsp m =
      muProd sigma s m • (fun b => mu sigma m ((η + f • bdRow Dsp) b)) := by
    rw [hG₁]; exact wedge_eigen_iter Dsp (wedge_eigen_gauge_shift Dsp heig f) m
  have hcol := congrFun hiter b
  rw [col_split_iter, Pi.smul_apply, smul_eq_mul] at hcol
  set X : Fin (p + 1) → ℤ := (sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single b 1) with hX
  have hXobs : observedLength ell X = beta ^ m * ell b := by
    rw [hX, ell_pow_hom lengths m, observedLength_proj_eq hb lengths Dsp, obs_single]
  have hPg : muProd sigma s m * mu sigma m g = G₁ + g + -G₂ := by rw [hG]; ring
  have hθ : muProd sigma s m *
      mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g) =
        G₁ + ((η + f • bdRow Dsp) ᵥ* projSubLauIter Dsp m) b + (mon X * g + -(mon X * G₂)) := by
    have e1 : mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g) =
        mu sigma m ((η + f • bdRow Dsp) b) + mon X * mu sigma m g := by
      simp only [hX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, mu_mon]
    rw [e1, mul_add, ← hcol,
      show muProd sigma s m * (mon X * mu sigma m g) = mon X * (muProd sigma s m * mu sigma m g)
        by ring, hPg]
    ring
  -- the four supports
  have hS₁ : ∀ u ∈ G₁.coeff.support,
      observedLength ell u ≤ -topVal (observedLength ell) s hs / (beta - 1) := by
    rw [hG₁]; exact gammaIter_high expands lengths hs_b hγtop m
  obtain ⟨hS₂, hl1T, hl2T⟩ :=
    tiling_iter hb lengths Dsp (η := η + f • bdRow Dsp) (fun a v hv => htop a v hv) m b
  have hS₃ : ∀ u ∈ (mon X * g).coeff.support,
      beta ^ m * ell b + -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell u ∧
        observedLength ell u < beta ^ m * ell b + -minLen ell s hs / (beta - 1) := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := support_mon_mul hu
    obtain ⟨h1, h2⟩ := hgw w hw
    rw [obsLen_add, hXobs]
    exact ⟨by linarith, by linarith⟩
  have hG₂lo : ∀ u ∈ G₂.coeff.support, -minLen ell s hs / (beta - 1) ≤ observedLength ell u := by
    rw [hG₂]; exact gammaIter_low expands lengths hs_b hγbot m
  have hS₄ : ∀ u ∈ (-(mon X * G₂)).coeff.support,
      beta ^ m * ell b + -minLen ell s hs / (beta - 1) ≤ observedLength ell u := by
    intro u hu
    rw [support_neg_eq] at hu
    obtain ⟨w, hw, rfl⟩ := support_mon_mul hu
    have := hG₂lo w hw
    rw [obsLen_add, hXobs]
    linarith
  have hG₂neg : ∀ u ∈ (-G₂).coeff.support, -minLen ell s hs / (beta - 1) ≤ observedLength ell u :=
    fun u hu => hG₂lo u (by rwa [support_neg_eq] at hu)
  have hc₁₂ : -topVal (observedLength ell) s hs / (beta - 1) ≤
      beta ^ m * ell b + -topVal (observedLength ell) s hs / (beta - 1) := by
    have := mul_pos (pow_pos hb m) (lengths.1 b); linarith
  have hc₂₃ : beta ^ m * ell b + -topVal (observedLength ell) s hs / (beta - 1) <
      beta ^ m * ell b + -minLen ell s hs / (beta - 1) := by linarith
  rw [hθ, hPg]
  refine ⟨?_, ?_⟩
  · rw [norm_four ell l1Norm (fun _ _ d => l1Norm_add_disjoint d) hc₁₂ hc₂₃ hS₁ hS₂ hS₃ hS₄,
      norm_three ell l1Norm (fun _ _ d => l1Norm_add_disjoint d) hS₁ hgw hG₂neg hαtb,
      l1Norm_mon_mul, l1Norm_neg, l1Norm_mon_mul, l1Norm_neg, hl1T]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [norm_four ell l2Sq (fun _ _ d => l2Sq_add_disjoint d) hc₁₂ hc₂₃ hS₁ hS₂ hS₃ hS₄,
      norm_three ell l2Sq (fun _ _ d => l2Sq_add_disjoint d) hS₁ hgw hG₂neg hαtb,
      l2Sq_mon_mul, l2Sq_neg, l2Sq_mon_mul, l2Sq_neg, hl2T]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **The four-disjoint-interval identity and the exact `L¹`/`L²` laws** (all `p`, all `q(0) ≠ 0`,
every level `m`, every letter `b`, no unit or irreducibility assumption), with the gauges of
`dual_gauges`: `θ_b = η^top_b + t^{P e_b} g` satisfies
`‖P_m μ_m θ_b‖ = ‖P_m μ_m g‖ + ∑_a ‖η^top_a‖ · |σ^m(b)|_a`. -/
theorem four_interval_law (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {s : Lau (p + 1)}
    (fs : Dsp.projLau s = s) (hs : s ≠ 0) (hs1 : aug s = 0)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (fη : ∀ a, Dsp.projLau (η a) = η a) (fγ : Dsp.projLau γ = γ)
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b))) :
    ∃ f g : Lau (p + 1), Dsp.projLau f = f ∧ Dsp.projLau g = g ∧
      (∀ a v, v ∈ (η a + f * bdRow Dsp a).coeff.support →
        -topVal (observedLength ell) s hs / (beta - 1) < observedLength ell v ∧
          observedLength ell v ≤ ell a + -topVal (observedLength ell) s hs / (beta - 1)) ∧
      ∀ (m : ℕ) (b : Fin (p + 1)),
        l1Norm (muProd sigma s m *
            mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) =
          l1Norm (muProd sigma s m * mu sigma m g) +
            ∑ a, l1Norm (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) ∧
        l2Sq (muProd sigma s m *
            mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) =
          l2Sq (muProd sigma s m * mu sigma m g) +
            ∑ a, l2Sq (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) := by
  obtain ⟨f, g, ff, fg, htop, hγtop, -, hγbot, hgw⟩ :=
    dual_gauges expands nil lengths Dsp fs hs hs1 η γ fη fγ heig
  exact ⟨f, g, ff, fg, htop, fun m b =>
    four_interval_of_gauges expands nil lengths Dsp fs hs hs1 η γ heig htop hγtop hγbot hgw m b⟩

end FourIntervals

/-! ## Section 4, part 1: `β^k ≤ ‖Π_{r<k} μ_r s‖₁`

The four-interval law bounds `‖P_m‖₁ · ‖θ_b‖₁` below by `∑_a ‖η^top_a‖₁ |σ^m(b)|_a`. Every tile
`η^top_a` is nonzero (`tiles_ne_zero`): a zero tile `η^top_b` forces zero tiles on every letter of every
`σ^m(b)`, so the Krylov vectors `M^i e_b` (`i < p`) live on the zero tiles, and `deg β = p` makes
them independent; at most one letter `c` is left, `ψZ` is supported on `c`, `ψZ M = 0` says `c` occurs
in no image, and then `s · μ₁(η^top_c) = 0`. Hence `‖P_m‖₁ ≥ c β^m`, and the submultiplicativity
`‖P_{kN}‖₁ ≤ ‖P_k‖₁^N` upgrades this to `β^k ≤ ‖P_k‖₁` for every `k`. -/

section L1Growth

theorem ab_iter_single {d : ℕ} (sigma : Subst d) (m : ℕ) (b : Fin d) :
    ab (sigma.iter m b) = (sigma.mat ^ m) *ᵥ Pi.single b 1 := by
  have h := OrderedResidueSupport.ab_flatMap_iter sigma m [b]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil,
    add_zero] using h

theorem ab_iter_apply {d : ℕ} (sigma : Subst d) (m : ℕ) (b a : Fin d) :
    ab (sigma.iter m b) a = (sigma.mat ^ m) a b := by
  rw [ab_iter_single, Matrix.mulVec_single_one]; rfl

theorem obs_ab_iter {d : ℕ} {sigma : Subst d} {beta : ℝ} {ell : Fin d → ℝ}
    (lengths : sigma.LengthVec beta ell) (m : ℕ) (b : Fin d) :
    ∑ a, ell a * (ab (sigma.iter m b) a : ℝ) = beta ^ m * ell b := by
  have h := ell_pow_hom lengths m (Pi.single b 1)
  rw [obs_single, ← ab_iter_single] at h
  exact h

theorem one_le_l1Norm {d : ℕ} {f : Lau d} (hf : f ≠ 0) : 1 ≤ l1Norm f := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hf (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨v, hv⟩ := hne
  have hterm : 1 ≤ |(f.coeff v : ℝ)| * 1 := by
    rw [mul_one, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hv)
  unfold l1Norm wt
  exact le_trans hterm
    (Finset.single_le_sum (f := fun u => |(f.coeff u : ℝ)| * 1)
      (fun u _ => mul_nonneg (abs_nonneg _) zero_le_one) hv)

theorem eq_zero_of_l1Norm_eq_zero {d : ℕ} {f : Lau d} (h : l1Norm f = 0) : f = 0 := by
  by_contra hf; exact (l1Norm_pos_of_ne_zero hf).ne' h

theorem l1Norm_mu_le {d : ℕ} (sigma : Subst d) (k : ℕ) (f : Lau d) :
    l1Norm (mu sigma k f) ≤ l1Norm f :=
  wt_mu_le sigma k (fun _ => 1) (fun _ => zero_le_one) f

theorem l1Norm_one {d : ℕ} : l1Norm (1 : Lau d) = 1 := by
  unfold l1Norm
  rw [← mon_zero, mon, wt_single]; simp

theorem mon_ne_one {d : ℕ} {X : Fin d → ℤ} (hX : X ≠ 0) : (mon X : Lau d) ≠ 1 := by
  intro h
  have h1 := congrArg (fun F : Lau d => F.coeff X) h
  rw [← mon_zero] at h1
  simp [mon, AddMonoidAlgebra.coeff_single, hX] at h1

theorem muProd_add {d : ℕ} (sigma : Subst d) (s : Lau d) (m k : ℕ) :
    muProd sigma s (m + k) = muProd sigma s m * mu sigma m (muProd sigma s k) := by
  induction k with
  | zero => simp [muProd]
  | succ k ih =>
    rw [← Nat.add_assoc, muProd_succ, ih, muProd_succ, map_mul, mu_comp, Nat.add_comm k m,
      mul_assoc]

theorem l1Norm_muProd_pow_le {d : ℕ} (sigma : Subst d) (s : Lau d) (k N : ℕ) :
    l1Norm (muProd sigma s (k * N)) ≤ l1Norm (muProd sigma s k) ^ N := by
  induction N with
  | zero => simp [muProd, l1Norm_one]
  | succ N ih =>
    rw [Nat.mul_succ, muProd_add, pow_succ]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul ih (l1Norm_mu_le _ _ _) (l1Norm_nonneg _)
      (pow_nonneg (l1Norm_nonneg _) _))

/-- A sequence bounded below by `c β^m` (`c > 0`) with `a (k N) ≤ (a k)^N` is `≥ β^k` everywhere. -/
theorem pow_le_of_submul_lower {a : ℕ → ℝ} {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hlow : ∀ m, c * β ^ m ≤ a m) (hsub : ∀ k N, a (k * N) ≤ a k ^ N) (k : ℕ) :
    β ^ k ≤ a k := by
  by_contra hcon
  have hlt : a k < β ^ k := not_le.mp hcon
  have hβk : 0 < β ^ k := pow_pos hβ k
  have hρ1 : a k / β ^ k < 1 := (div_lt_one hβk).mpr hlt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hρ1
  have e : (a k / β ^ k) ^ N * β ^ (k * N) = a k ^ N := by
    rw [div_pow, pow_mul]; field_simp
  have h2 : a (k * N) ≤ (a k / β ^ k) ^ N * β ^ (k * N) := by rw [e]; exact hsub k N
  have h3 : (a k / β ^ k) ^ N * β ^ (k * N) < c * β ^ (k * N) :=
    mul_lt_mul_of_pos_right hN (pow_pos hβ _)
  linarith [hlow (k * N)]

/-- The Pisot factor `q` of `charpoly M = X q`: monic of degree `p`, irreducible over `ℚ`, `q(β) = 0`. -/
theorem pisot_q_data {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) :
    q.Monic ∧ q.natDegree = p ∧ Irreducible (q.map (Int.castRingHom ℚ)) ∧
      (q.map (Int.castRingHom ℝ)).eval beta = 0 := by
  have expands := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have hqne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have hdeg_q : q.natDegree = p := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_mul X_ne_zero hqne, natDegree_X] at h
    omega
  have hmon : q.Monic := by
    have hm := Matrix.charpoly_monic sigma.mat
    rw [hpq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
      one_mul] at hm
    exact hm
  have hqP : IsPisotPoly q beta := by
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
  exact ⟨hmon, hdeg_q, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmon.isPrimitive).1 (irreducible_of_pisot hqP hq0), pisot_real_root q beta hqP⟩

/-- **Krylov bound.** If every `M^i e_b` vanishes outside `Z`, then `p ≤ |Z|`: the vectors
`M^i e_b`, `i < p`, are `ℚ`-independent because their `ℓ`-values `β^i ℓ_b` are (`deg β = p`). -/
theorem krylov_card_le {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]} (hqm : q.Monic) (hqd : q.natDegree = p)
    (hqi : Irreducible (q.map (Int.castRingHom ℚ)))
    (hqβ : (q.map (Int.castRingHom ℝ)).eval beta = 0)
    (b : Fin (p + 1)) (Z : Finset (Fin (p + 1)))
    (hZ : ∀ (i : ℕ) (a : Fin (p + 1)), (sigma.mat ^ i) a b ≠ 0 → a ∈ Z) : p ≤ Z.card := by
  classical
  let B : Matrix Z (Fin p) ℚ := fun a i => ((sigma.mat ^ (i : ℕ)) (a : Fin (p + 1)) b : ℚ)
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hrow : ∀ a : Fin (p + 1), ∑ i : Fin p, ((sigma.mat ^ (i : ℕ)) a b : ℚ) * w i = 0 := by
      intro a
      by_cases ha : a ∈ Z
      · have := congrFun hw ⟨a, ha⟩
        change (B *ᵥ w) ⟨a, ha⟩ = 0 at this
        simpa [B, Matrix.mulVec, dotProduct] using this
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : (sigma.mat ^ (i : ℕ)) a b = 0 := by
          by_contra hne; exact ha (hZ i a hne)
        simp [h0]
    have hpow : ∀ i : ℕ, ∑ a, ell a * ((sigma.mat ^ i) a b : ℝ) = beta ^ i * ell b := by
      intro i
      have h := obs_ab_iter lengths i b
      simpa only [ab_iter_apply] using h
    have hreal : realVal w beta * ell b = 0 := by
      calc realVal w beta * ell b = ∑ i : Fin p, (w i : ℝ) * (beta ^ (i : ℕ) * ell b) := by
            rw [realVal, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin p, (w i : ℝ) * ∑ a, ell a * ((sigma.mat ^ (i : ℕ)) a b : ℝ) := by
            simp only [hpow]
        _ = ∑ a, ell a * ((∑ i : Fin p, ((sigma.mat ^ (i : ℕ)) a b : ℚ) * w i : ℚ) : ℝ) := by
            push_cast
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp only [hrow, Rat.cast_zero, mul_zero, Finset.sum_const_zero]
    have hr : realVal w beta = 0 :=
      (mul_eq_zero.mp hreal).resolve_right (lengths.1 b).ne'
    exact (realVal_eq_zero_iff q hqm hqd hqi beta hqβ w).1 hr
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using h

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- **No zero tiles** (all `p`, all `q(0) ≠ 0`, no unit, primitivity or irreducibility hypothesis
on `σ`). In a gauge `θ` obeying the eigen-equation and the exact `L¹` law, every tile is nonzero. -/
theorem tiles_ne_zero (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hqm : q.Monic) (hqd : q.natDegree = p) (hqi : Irreducible (q.map (Int.castRingHom ℚ)))
    (hqβ : (q.map (Int.castRingHom ℝ)).eval beta = 0)
    {s : Lau (p + 1)} (hs : s ≠ 0)
    {θ : Fin (p + 1) → Lau (p + 1)} {Γ g : Lau (p + 1)} {α : ℝ}
    (fθ : ∀ a, Dsp.projLau (θ a) = θ a)
    (htop : ∀ a v, v ∈ (θ a).coeff.support →
      α < observedLength ell v ∧ observedLength ell v ≤ ell a + α)
    (heig : (θ - Γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (θ b)))
    (hlaw : ∀ (m : ℕ) (b : Fin (p + 1)),
      l1Norm (muProd sigma s m * mu sigma m (θ b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) =
        l1Norm (muProd sigma s m * mu sigma m g) +
          ∑ a, l1Norm (θ a) * (ab (sigma.iter m b) a : ℝ))
    {ψZ : Fin (p + 1) → ℤ} (hψ : ψZ ≠ 0) (hψM : ψZ ᵥ* sigma.mat = 0) {m₀ : ℤ} (hm₀ : m₀ ≠ 0)
    (haug : ∀ a, aug (θ a) = m₀ * ψZ a) :
    ∀ a, θ a ≠ 0 := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  -- a zero tile has only zero-tile descendants
  have hdesc : ∀ b0, θ b0 = 0 → ∀ (m : ℕ) (a : Fin (p + 1)),
      (sigma.mat ^ m) a b0 ≠ 0 → θ a = 0 := by
    intro b0 hb0 m a hma
    have h := hlaw m b0
    rw [hb0, zero_add, map_mul, mu_mon,
      show muProd sigma s m * (mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single b0 1)) *
          mu sigma m g) = mon ((sigma.mat ^ m) *ᵥ (Dsp.P *ᵥ Pi.single b0 1)) *
          (muProd sigma s m * mu sigma m g) by ring,
      l1Norm_mon_mul] at h
    have hsum : ∑ a, l1Norm (θ a) * (ab (sigma.iter m b0) a : ℝ) = 0 := by linarith
    have hnn : ∀ a ∈ Finset.univ, 0 ≤ l1Norm (θ a) * (ab (sigma.iter m b0) a : ℝ) := fun a _ =>
      mul_nonneg (l1Norm_nonneg _) (by simp [ab])
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum a (Finset.mem_univ a)
    have hab : (ab (sigma.iter m b0) a : ℝ) ≠ 0 := by
      rw [ab_iter_apply]; exact_mod_cast hma
    by_contra hne
    exact mul_ne_zero (l1Norm_pos_of_ne_zero hne).ne' hab h0
  have e1 : projSubLauIter Dsp 1 = projSubLau Dsp := by
    funext i j; exact (projSubLau_eq_iter_one Dsp i j).symm
  have hT0 : ∀ b, (∀ a, sigma.mat a b ≠ 0 → θ a = 0) → (θ ᵥ* projSubLau Dsp) b = 0 := by
    intro b hb'
    obtain ⟨-, hl1, -⟩ := tiling_iter hb lengths Dsp htop 1 b
    rw [e1] at hl1
    apply eq_zero_of_l1Norm_eq_zero
    rw [hl1]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : sigma.mat a b = 0
    · rw [ab_iter_apply, pow_one, ha]; simp
    · rw [hb' a ha, l1Norm_zero, zero_mul]
  have hcol : ∀ b, (θ ᵥ* projSubLau Dsp) b -
      Γ * mon ((sigma.mat ^ 1) *ᵥ (Dsp.P *ᵥ Pi.single b 1)) + Γ = s * mu sigma 1 (θ b) := by
    intro b
    have h1 := col_split_iter Dsp θ Γ 1 b
    rw [e1, heig] at h1
    rw [← h1]; rfl
  have hXne : ∀ b, (sigma.mat ^ 1) *ᵥ (Dsp.P *ᵥ Pi.single b 1) ≠ 0 := by
    intro b h
    have h2 := congrArg (observedLength ell) h
    rw [ell_pow_hom lengths 1, observedLength_proj_eq hb lengths Dsp, obs_single, obs_zero] at h2
    have := mul_pos (pow_pos hb 1) (lengths.1 b); linarith
  intro b0 hb0
  set Z := Finset.univ.filter (fun a => θ a = 0) with hZ
  have hcard : p ≤ Z.card := krylov_card_le lengths hqm hqd hqi hqβ b0 Z
    (fun i a hia => by
      rw [hZ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hdesc b0 hb0 i a hia⟩)
  obtain ⟨c, hc⟩ : ∃ c, θ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hψ
    refine ⟨a, fun h0 => ha ?_⟩
    have := haug a
    rw [h0, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hm₀
  have hcZ : c ∉ Z := by rw [hZ, Finset.mem_filter]; exact fun h => hc h.2
  have hall : ∀ a, a ≠ c → θ a = 0 := by
    have hsub : Z ⊆ Finset.univ.erase c := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => hcZ (h ▸ ha), Finset.mem_univ _⟩
    have hcard' : (Finset.univ.erase c).card ≤ Z.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard'
    intro a hac
    have ha : a ∈ Z := by rw [heq]; exact Finset.mem_erase.mpr ⟨hac, Finset.mem_univ _⟩
    rw [hZ, Finset.mem_filter] at ha; exact ha.2
  have hψa : ∀ a, a ≠ c → ψZ a = 0 := by
    intro a hac
    have := haug a
    rw [hall a hac, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hm₀
  have hψc : ψZ c ≠ 0 := by
    intro h0; apply hψ; funext a
    by_cases hac : a = c
    · simp [hac, h0]
    · simpa using hψa a hac
  have hrow : ∀ b, sigma.mat c b = 0 := by
    intro b
    have h := congrFun hψM b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
    rw [Finset.sum_eq_single c (fun a _ hac => by rw [hψa a hac, zero_mul]) (by simp)] at h
    exact (mul_eq_zero.mp h).resolve_left hψc
  have hΓ : Γ = 0 := by
    have h := hcol b0
    rw [hT0 b0 (fun a ha => hdesc b0 hb0 1 a (by rwa [pow_one])), hb0, map_zero, mul_zero] at h
    have h' : Γ * (1 - mon ((sigma.mat ^ 1) *ᵥ (Dsp.P *ᵥ Pi.single b0 1))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.mp h1).symm (mon_ne_one (hXne b0))
  have hTc : (θ ᵥ* projSubLau Dsp) c = 0 := hT0 c (fun a ha => by
    by_cases hac : a = c
    · exact absurd (by rw [hac]; exact hrow c) ha
    · exact hall a hac)
  have h := hcol c
  rw [hTc, hΓ, zero_mul, sub_zero, add_zero] at h
  have hmu : mu sigma 1 (θ c) = 0 := (mul_eq_zero.mp h.symm).resolve_left hs
  exact Dsp.mu_one_ne_zero hb nil lengths (fθ c) hc hmu

/-- **Linear growth of `‖P_m‖₁` against `β^m`.** -/
theorem l1_muProd_lower_of_gauges (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hqm : q.Monic) (hqd : q.natDegree = p) (hqi : Irreducible (q.map (Int.castRingHom ℚ)))
    (hqβ : (q.map (Int.castRingHom ℝ)).eval beta = 0)
    {s : Lau (p + 1)} (fs : Dsp.projLau s = s) (hs : s ≠ 0) (hs1 : aug s = 0)
    (η : Fin (p + 1) → Lau (p + 1)) (γ : Lau (p + 1))
    (fη : ∀ a, Dsp.projLau (η a) = η a) (fγ : Dsp.projLau γ = γ)
    (heig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = s • (fun b => mu sigma 1 (η b)))
    {ψZ : Fin (p + 1) → ℤ} (hψ : ψZ ≠ 0) (hψM : ψZ ᵥ* sigma.mat = 0) {m₀ : ℤ} (hm₀ : m₀ ≠ 0)
    (haug : ∀ a, aug (η a) = m₀ * ψZ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c * beta ^ m ≤ l1Norm (muProd sigma s m) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  obtain ⟨f, g, ff, fg, htop, hγtop, -, hγbot, hgw⟩ :=
    dual_gauges expands nil lengths Dsp fs hs hs1 η γ fη fγ heig
  have fw : ∀ a, Dsp.projLau (bdRow Dsp a) = bdRow Dsp a := fun a => by
    simp only [bdRow, map_sub, map_one, projLau_idem]
  have fθ : ∀ a, Dsp.projLau (η a + f * bdRow Dsp a) = η a + f * bdRow Dsp a := fun a => by
    simp only [map_add, map_mul, fη, ff, fw]
  have heigθ : ((fun a => η a + f * bdRow Dsp a) - (γ - s * mu sigma 1 f + f) • bdRow Dsp) ᵥ*
      projSubLau Dsp = s • (fun b => mu sigma 1 (η b + f * bdRow Dsp b)) := by
    have h := wedge_eigen_gauge_shift Dsp heig f
    have e : η + f • bdRow Dsp = fun a => η a + f * bdRow Dsp a := by
      funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h; exact h
  have hlaw := fun m b => (four_interval_of_gauges expands nil lengths Dsp fs hs hs1 η γ heig
    htop hγtop hγbot hgw m b).1
  have hauθ : ∀ a, aug (η a + f * bdRow Dsp a) = m₀ * ψZ a := fun a => by
    simp [haug, bdRow, SplitData.projLau_mon, aug_mon]
  have hne := tiles_ne_zero expands nil lengths Dsp hqm hqd hqi hqβ hs fθ htop heigθ hlaw
    hψ hψM hm₀ hauθ
  have hx : ∀ a, 1 ≤ l1Norm (η a + f * bdRow Dsp a) := fun a => one_le_l1Norm (hne a)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ a, ell a := ⟨_, rfl⟩
  have hLpos : 0 < L := hL ▸ Finset.sum_pos (fun a _ => lengths.1 a) Finset.univ_nonempty
  have hellL : ∀ a, ell a ≤ L := fun a =>
    hL ▸ Finset.single_le_sum (fun a _ => (lengths.1 a).le) (Finset.mem_univ a)
  obtain ⟨b, -⟩ : ∃ b : Fin (p + 1), True := ⟨0, trivial⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = l1Norm (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g) + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have := l1Norm_nonneg (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)
    linarith
  refine ⟨ell b / (L * K), div_pos (lengths.1 b) (mul_pos hLpos hKpos), fun m => ?_⟩
  have h1 := hlaw m b
  have hup : l1Norm (muProd sigma s m *
      mu sigma m (η b + f * bdRow Dsp b + mon (Dsp.P *ᵥ Pi.single b 1) * g)) ≤
        l1Norm (muProd sigma s m) * K := by
    refine (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (l1Norm_nonneg _))
    exact (l1Norm_mu_le _ _ _).trans (by rw [hK]; linarith)
  have hlowsum : beta ^ m * ell b / L ≤
      ∑ a, l1Norm (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) := by
    rw [← obs_ab_iter lengths m b, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    have hab : (0 : ℝ) ≤ (ab (sigma.iter m b) a : ℝ) := by simp [ab]
    have hle : ell a / L ≤ l1Norm (η a + f * bdRow Dsp a) :=
      ((div_le_one hLpos).mpr (hellL a)).trans (hx a)
    calc ell a * (ab (sigma.iter m b) a : ℝ) / L = ell a / L * (ab (sigma.iter m b) a : ℝ) := by
          ring
      _ ≤ l1Norm (η a + f * bdRow Dsp a) * (ab (sigma.iter m b) a : ℝ) :=
          mul_le_mul_of_nonneg_right hle hab
  have hPg := l1Norm_nonneg (muProd sigma s m * mu sigma m g)
  have hmain : beta ^ m * ell b / L ≤ l1Norm (muProd sigma s m) * K := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hLpos hKpos)]
  have e : ell b * beta ^ m = beta ^ m * ell b / L * L := by field_simp
  rw [e]
  calc beta ^ m * ell b / L * L ≤ l1Norm (muProd sigma s m) * K * L :=
        mul_le_mul_of_nonneg_right hmain hLpos.le
    _ = l1Norm (muProd sigma s m) * (L * K) := by ring

end L1Growth

/-- **`β^k ≤ ‖Π_{r<k} μ_r s‖₁` for every `k`** (Section 4, part 1: every `p ≥ 2`, `k = 1`
`SplitData`, every `q(0) ≠ 0`, no unit, primitivity or irreducibility hypothesis on `σ`). The trap
multiplier `s` of any `AllPTrapData` has `L¹`-norm products growing at least as fast as `β^k`; in
particular `β ≤ ‖s‖₁`. -/
theorem all_p_s_l1_lower_bound {p : ℕ} (hp2 : 2 ≤ p)
    {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) (k : ℕ) :
    beta ^ k ≤ l1Norm (muProd sigma D.s k) := by
  classical
  have expands : 1 < beta := pisot.2.1
  have hb : 0 < beta := zero_lt_one.trans expands
  have nil : GhostsDie sigma ell := ghostsDie_of_pisot pisot lengths
  obtain ⟨hqm, hqd, hqi, hqβ⟩ := pisot_q_data pisot hpq hq0
  obtain ⟨G₀, ψZ, η, γ, r, m₀, Δ', -, hψG, hψM, -, fη, fγ, -, -, -, -, hm₀, haug, -, heig,
    -, -, -⟩ := all_p_wedge_factorization hp2 pisot lengths Dsp hpq hq0 D
  have hs0 : aug D.s = 0 := by
    have h0 := all_p_s_ev_zero pisot lengths Dsp D
    have hev : ((aug D.s : ℤ) : ℝ) = taylorCoeff ell 0 D.s := by
      rw [taylorCoeff_zero_idx, ← ev_one_eq_aug]
    rw [h0] at hev; exact_mod_cast hev
  have hψ : ψZ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hψG; exact zero_ne_one hψG
  obtain ⟨c, hc, hlow⟩ := l1_muProd_lower_of_gauges expands nil lengths Dsp hqm hqd hqi hqβ
    D.fs D.hs hs0 η γ fη fγ heig hψ hψM hm₀ haug
  exact pow_le_of_submul_lower hb hc hlow (l1Norm_muProd_pow_le sigma D.s) k

/-! ## Section 5. The per-class splitting of the closed volume

Every family of `p + 1` closed chains is orthogonal to the nonzero boundary row, hence dependent, and
its Laplace expansion against any functional is a two-slot exchange law. Against the trap row
`H(Y) = (Φ̂ P̂Y)_{a₀}` (the trap class: arity `1`, multiplier `s`) and against the volume of `p - 1`
slow closed chains (the slow class: arity `p - 1`), the exchange law splits the inflation volume of the
closed chains class by class (`trap_volume_split`). -/

section ClassSplitting

/-- **Laplace expansion of a dependent family**: `p + 1` vectors orthogonal to a nonzero `w`,
expanded against any functional `φ`. -/
theorem laplace_orth {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (v : Fin (p + 1) → Fin (p + 1) → R) (w : Fin (p + 1) → R)
    (hw : w ≠ 0) (hv : ∀ j, ∑ a, w a * v j a = 0) (φ : Fin (p + 1) → R) :
    ∑ j : Fin (p + 1), (-1) ^ (j : ℕ) * (∑ a, φ a * v j a) *
      (Matrix.of fun (i k : Fin p) => v (j.succAbove k) i.succ).det = 0 := by
  classical
  let V : Matrix (Fin (p + 1)) (Fin (p + 1)) R := Matrix.of fun a j => v j a
  have hV : V.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw, by
    funext j
    simp only [Matrix.vecMul, dotProduct, V, Matrix.of_apply, Pi.zero_apply]
    exact hv j⟩
  let E : Matrix (Fin (p + 1)) (Fin (p + 1)) R := Matrix.updateRow 1 0 φ
  have hEV : (E * V).det = 0 := by rw [Matrix.det_mul, hV, mul_zero]
  rw [Matrix.det_succ_row_zero] at hEV
  rw [← hEV]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : (E * V) 0 j = ∑ a, φ a * v j a := by
    simp only [E, V, Matrix.mul_apply, Matrix.updateRow_self, Matrix.of_apply]
  have h1 : (E * V).submatrix Fin.succ j.succAbove =
      Matrix.of fun (i k : Fin p) => v (j.succAbove k) i.succ := by
    ext i k
    simp only [E, V, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.updateRow_ne (Fin.succ_ne_zero i), Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h0, h1]

/-- **The two-slot exchange law**: for `d` vectors killed by a functional `φ` and two more vectors
`y, y'`, all orthogonal to a nonzero `w`, the volumes of the last `d + 1` coordinates satisfy
`φ y · vol (X, y') = φ y' · vol (X, y)`. -/
theorem exchange_orth {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (X : Fin d → Fin (d + 1 + 1) → R) (y y' : Fin (d + 1 + 1) → R)
    (w : Fin (d + 1 + 1) → R) (hw : w ≠ 0) (hX : ∀ j, ∑ a, w a * X j a = 0)
    (hy : ∑ a, w a * y a = 0) (hy' : ∑ a, w a * y' a = 0)
    (φ : (Fin (d + 1 + 1) → R) →ₗ[R] R) (hφ : ∀ j, φ (X j) = 0) :
    φ y * (Matrix.of fun (i k : Fin (d + 1)) =>
        ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y' k)) i.succ).det =
      φ y' * (Matrix.of fun (i k : Fin (d + 1)) =>
        ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y k)) i.succ).det := by
  classical
  let c : Fin (d + 1 + 1) → R := fun a => φ (Pi.single a 1)
  have hc : ∀ z, φ z = ∑ a, c a * z a := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (Pi.single a (z a) : Fin (d + 1 + 1) → R) = z a • Pi.single a 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  let v : Fin (d + 1 + 1) → Fin (d + 1 + 1) → R :=
    Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) (Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y) y'
  have hv : ∀ j, ∑ a, w a * v j a = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [v] using hy'
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [v] using hy
      · simpa [v] using hX j
  have hmid : ∀ k : Fin (d + 1), v ((Fin.last d).castSucc.succAbove k) =
      ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y' k)) := by
    intro k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.succAbove_castSucc_self, Fin.succ_last]
      simp [v]
    · rw [Fin.succAbove_of_castSucc_lt _ _
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last k))]
      simp [v]
  have hlast : ∀ k : Fin (d + 1), v ((Fin.last (d + 1)).succAbove k) =
      ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y k)) := by
    intro k
    rw [Fin.succAbove_last_apply]
    simp [v]
  have h := laplace_orth v w hw hv c
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  rw [Finset.sum_eq_zero (fun j _ => by
    simp only [v, Fin.snoc_castSucc]
    rw [← hc, hφ, mul_zero, zero_mul]), zero_add] at h
  simp_rw [hmid, hlast] at h
  simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last] at h
  rw [← hc, ← hc] at h
  have h2 : (-1 : R) ^ d * (φ y * (Matrix.of fun (i k : Fin (d + 1)) =>
        ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y' k)) i.succ).det -
      φ y' * (Matrix.of fun (i k : Fin (d + 1)) =>
        ((Fin.snoc (α := fun _ => Fin (d + 1 + 1) → R) X y k)) i.succ).det) = 0 := by
    rw [← h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact sub_eq_zero.mp h3

/-- **Orthogonal families with zero volume are dependent**: `d + 1` vectors orthogonal to `w` with
`w 0 ≠ 0`, whose last `d + 1` coordinates have zero determinant, satisfy a nonzero relation. -/
theorem dependent_of_vol_eq_zero {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (v : Fin (d + 1) → Fin (d + 1 + 1) → R) (w : Fin (d + 1 + 1) → R) (hw0 : w 0 ≠ 0)
    (hv : ∀ j, ∑ a, w a * v j a = 0)
    (hvol : (Matrix.of fun (i k : Fin (d + 1)) => v k i.succ).det = 0) :
    ∃ c : Fin (d + 1) → R, c ≠ 0 ∧ ∀ a, ∑ j, c j * v j a = 0 := by
  classical
  obtain ⟨c, hc, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hvol
  have hs : ∀ i : Fin (d + 1), ∑ j, c j * v j i.succ = 0 := by
    intro i
    have := congrFun hcv i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨c, hc, fun a => ?_⟩
  refine Fin.cases ?_ (fun i => hs i) a
  have key : ∑ a, w a * ∑ j, c j * v j a = 0 := by
    have e : ∑ a, w a * ∑ j, c j * v j a = ∑ j, c j * ∑ a, w a * v j a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    rw [e]; simp [hv]
  rw [Fin.sum_univ_succ] at key
  simp only [hs, mul_zero, Finset.sum_const_zero, add_zero] at key
  exact (mul_eq_zero.mp key).resolve_left hw0

/-- `‖∏ fᵢ‖₁ ≤ ∏ ‖fᵢ‖₁`. -/
theorem l1Norm_prod_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Lau n) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

/-- The permanent of a nonnegative matrix is at most the product of its column sums. -/
theorem sum_perm_prod_le {m : ℕ} (a : Fin m → Fin m → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    ∑ σ : Equiv.Perm (Fin m), ∏ i, a (σ i) i ≤ ∏ i, ∑ k, a k i := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have e : ∑ σ : Equiv.Perm (Fin m), ∏ i, a (σ i) i =
      ∑ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).map
        ⟨fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m), Equiv.coe_fn_injective⟩, ∏ i, a (x i) i := by
    rw [Finset.sum_map]; rfl
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => Finset.prod_nonneg fun i _ => ha _ _)

/-- **`‖det A‖₁` is at most the product of the column `L¹` sums.** -/
theorem l1Norm_det_le {n m : ℕ} (A : Matrix (Fin m) (Fin m) (Lau n)) :
    l1Norm A.det ≤ ∏ j, ∑ i, l1Norm (A i j) := by
  classical
  rw [Matrix.det_apply]
  calc l1Norm (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), l1Norm (Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
        wt_sum_le (fun _ => zero_le_one) _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ∏ i, l1Norm (A (σ i) i) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul]; exact l1Norm_prod_le _ _
        · rw [h, Units.neg_smul, one_smul, l1Norm_neg]; exact l1Norm_prod_le _ _
    _ ≤ ∏ j, ∑ i, l1Norm (A i j) :=
        sum_perm_prod_le (fun i j => l1Norm (A i j)) (fun _ _ => l1Norm_nonneg _)

/-- **The closed volume is bounded by the tile counts**: `‖closedVol Y‖₁ ≤ ∏ⱼ nrm (Yⱼ)`. -/
theorem l1Norm_closedVol_le {p : ℕ} (Y : Fin p → Fin (p + 1) → Lau (p + 1)) :
    l1Norm (closedVol Y) ≤ ∏ j, nrm (Y j) := by
  unfold closedVol
  refine (l1Norm_det_le _).trans (Finset.prod_le_prod
    (fun j _ => Finset.sum_nonneg fun i _ => l1Norm_nonneg _) fun j _ => ?_)
  simp only [Matrix.of_apply]
  unfold nrm
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (wt_nonneg one_pos' _)

/-- The Perron projection does not increase `‖·‖₁`. -/
theorem l1Norm_projLau_le {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma) (f : Lau n) :
    l1Norm (Dsp.projLau f) ≤ l1Norm f := by
  unfold l1Norm
  conv_lhs => rw [expand f, map_sum]
  refine (wt_sum_le (fun _ => zero_le_one) _ _).trans ?_
  unfold wt
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Dsp.projLau_single]
  have h := wt_single (fun _ => (1 : ℝ)) (Dsp.P *ᵥ v) (f.coeff v)
  unfold wt at h
  rw [h]

end ClassSplitting

section TrapClasses

/-- `d` chains followed by one more, on `d + 2` letters. -/
abbrev snocChain {d : ℕ} (X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1))
    (Y : Fin (d + 1 + 1) → Lau (d + 1 + 1)) : Fin (d + 1) → Fin (d + 1 + 1) → Lau (d + 1 + 1) :=
  Fin.snoc (α := fun _ => Fin (d + 1 + 1) → Lau (d + 1 + 1)) X Y

/-- The trap row of an `AllPTrapData`: `H(Y) = (Φ̂ P̂Y)_{a₀}`. -/
noncomputable def trapRow {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}
    {Dsp : SplitData sigma} {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q)
    (Y : Fin (p + 1) → Lau (p + 1)) : Lau (p + 1) :=
  (D.Φhat *ᵥ Dsp.projChain Y) D.a₀

theorem projLau_bdRow_ne {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Dsp : SplitData sigma) (a : Fin n) :
    Dsp.projLau (mon (Pi.single a 1) - 1) ≠ 0 := by
  intro h0
  have hev := congrArg (ev (observedLength ell)) h0
  rw [ev_zero, ← taylorCoeff_one_idx, taylorCoeff_projLau lengths hb Dsp, taylorCoeff_one_idx,
    ev_sub, ev_mon, obs_single, ← mon_zero, ev_mon, obs_zero, sub_zero] at hev
  exact (lengths.1 a).ne' hev

theorem projChain_bd_orth {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    (Y : Fin n → Lau n) (hY : bd Y = 0) :
    ∑ a, Dsp.projLau (mon (Pi.single a 1) - 1) * Dsp.projChain Y a = 0 := by
  have h := congrArg Dsp.projLau hY
  rw [map_zero] at h; unfold bd at h; rw [map_sum] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun a _ => by rw [Dsp.projLau_mul]; rfl

/-- **The Perron projection kills the ghost ideal.** -/
theorem projLau_eq_zero_of_mu_eq_zero {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (hf : mu sigma n f = 0) : Dsp.projLau f = 0 := by
  by_contra hne
  have fix := projLau_idem Dsp f
  have key : ∀ k, mu sigma k (Dsp.projLau f) ≠ 0 := by
    intro k
    induction k with
    | zero => rwa [SplitSlow.mu_zero_level]
    | succ k ih =>
      rw [← mu_comp]
      exact Dsp.mu_one_ne_zero hb nil lengths (Dsp.projLau_fix_mu fix k) ih
  have hP : sigma.mat ^ n * Dsp.P = sigma.mat ^ n := by
    have h := Dsp.ghost
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  exact key n (by rw [Dsp.mu_projLau hP, hf])

variable {d : ℕ} {sigma : Subst (d + 1 + 1)} {beta : ℝ} {ell : Fin (d + 1 + 1) → ℝ}

theorem projLau_closedVol_snoc (Dsp : SplitData sigma)
    (X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1)) (Y : Fin (d + 1 + 1) → Lau (d + 1 + 1)) :
    Dsp.projLau (closedVol (snocChain X Y)) =
      (Matrix.of fun (i k : Fin (d + 1)) =>
        snocChain (fun j => Dsp.projChain (X j)) (Dsp.projChain Y) k i.succ).det := by
  unfold closedVol
  rw [RingHom.map_det]
  congr 1
  ext i k
  refine Fin.lastCases ?_ (fun k => ?_) k <;>
    simp [RingHom.mapMatrix_apply, SplitData.projChain]

/-- **`p` slow closed chains have ghost volume under a trap.** -/
theorem trap_slow_vol_mu_eq_zero (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) (X : Fin (d + 1) → Fin (d + 1 + 1) → Lau (d + 1 + 1))
    (closed : ∀ j, bd (X j) = 0) (slow : ∀ j, Slow sigma ell (X j)) :
    mu sigma (d + 1 + 1) (closedVol X) = 0 := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  by_contra h
  exact D.Z_trap_notSlow
    (all_slow_of_det_ne_zero lengths hb (ghosts_die pisot lengths) X closed slow h D.Z_trap D.Z_trap_bd)

/-- **The trap-class exchange law**: on closed chains, the trap row is proportional to the volume
against any `p - 1` slow closed chains. -/
theorem trap_row_exchange (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {Dsp : SplitData sigma} {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q)
    (X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1)) (closed : ∀ j, bd (X j) = 0)
    (slow : ∀ j, Slow sigma ell (X j)) {Y Y' : Fin (d + 1 + 1) → Lau (d + 1 + 1)}
    (hY : bd Y = 0) (hY' : bd Y' = 0) :
    trapRow D Y * Dsp.projLau (closedVol (snocChain X Y')) =
      trapRow D Y' * Dsp.projLau (closedVol (snocChain X Y)) := by
  let φ : (Fin (d + 1 + 1) → Lau (d + 1 + 1)) →ₗ[Lau (d + 1 + 1)] Lau (d + 1 + 1) :=
    { toFun := fun z => ∑ a, D.Φhat D.a₀ a * z a
      map_add' := fun z z' => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  have hrow : ∀ Y₀, trapRow D Y₀ = φ (Dsp.projChain Y₀) := fun _ => rfl
  rw [projLau_closedVol_snoc, projLau_closedVol_snoc, hrow, hrow]
  exact exchange_orth (fun j => Dsp.projChain (X j)) (Dsp.projChain Y) (Dsp.projChain Y')
    (fun a => Dsp.projLau (mon (Pi.single a 1) - 1))
    (fun h => projLau_bdRow_ne lengths hb Dsp 0 (congrFun h 0))
    (fun j => projChain_bd_orth Dsp _ (closed j)) (projChain_bd_orth Dsp _ hY)
    (projChain_bd_orth Dsp _ hY') φ
    (fun j => congrFun (D.kills_slow (X j) (closed j) (slow j)) D.a₀)

/-- **The slow-class exchange law**: under a trap, the volumes against two families of `p - 1`
slow closed chains are proportional on closed chains. -/
theorem trap_slow_exchange (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q)
    (X X' : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1)) (closed : ∀ j, bd (X j) = 0)
    (closed' : ∀ j, bd (X' j) = 0) (slow : ∀ j, Slow sigma ell (X j))
    (slow' : ∀ j, Slow sigma ell (X' j)) {Y Y' : Fin (d + 1 + 1) → Lau (d + 1 + 1)}
    (hY : bd Y = 0) (hY' : bd Y' = 0) :
    Dsp.projLau (closedVol (snocChain X' Y)) * Dsp.projLau (closedVol (snocChain X Y')) =
      Dsp.projLau (closedVol (snocChain X' Y')) * Dsp.projLau (closedVol (snocChain X Y)) := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) (Lau (d + 1 + 1)) := Matrix.of fun i k =>
    snocChain (fun j => Dsp.projChain (X' j)) 0 k i.succ
  have hB : ∀ z : Fin (d + 1 + 1) → Lau (d + 1 + 1),
      (Matrix.of fun (i k : Fin (d + 1)) =>
        snocChain (fun j => Dsp.projChain (X' j)) z k i.succ) =
        B.updateCol (Fin.last d) (fun i => z i.succ) := by
    intro z
    ext i k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [B]
    · rw [Matrix.updateCol_ne (Fin.castSucc_lt_last k).ne]
      simp [B]
  let φ : (Fin (d + 1 + 1) → Lau (d + 1 + 1)) →ₗ[Lau (d + 1 + 1)] Lau (d + 1 + 1) :=
    { toFun := fun z => (B.updateCol (Fin.last d) (fun i => z i.succ)).det
      map_add' := fun z z' =>
        Matrix.det_updateCol_add B (Fin.last d) (fun i => z i.succ) (fun i => z' i.succ)
      map_smul' := fun c z =>
        Matrix.det_updateCol_smul B (Fin.last d) c (fun i => z i.succ) }
  have hφ : ∀ Y₀, Dsp.projLau (closedVol (snocChain X' Y₀)) = φ (Dsp.projChain Y₀) := by
    intro Y₀
    rw [projLau_closedVol_snoc, hB]; rfl
  rw [hφ, hφ, projLau_closedVol_snoc, projLau_closedVol_snoc]
  refine exchange_orth (fun j => Dsp.projChain (X j)) (Dsp.projChain Y) (Dsp.projChain Y')
    (fun a => Dsp.projLau (mon (Pi.single a 1) - 1))
    (fun h => projLau_bdRow_ne lengths hb Dsp 0 (congrFun h 0))
    (fun j => projChain_bd_orth Dsp _ (closed j)) (projChain_bd_orth Dsp _ hY)
    (projChain_bd_orth Dsp _ hY') φ (fun j => ?_)
  rw [← hφ]
  refine projLau_eq_zero_of_mu_eq_zero hb (ghosts_die pisot lengths) lengths Dsp ?_
  refine trap_slow_vol_mu_eq_zero pisot lengths D _ (fun k => ?_) (fun k => ?_)
  · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [closed, closed']
  · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [slow, slow']

end TrapClasses

section ClassBands

variable {d : ℕ} {sigma : Subst (d + 1 + 1)} {beta : ℝ} {ell : Fin (d + 1 + 1) → ℝ}

/-- **The trap class splits off the slow class**: for `p - 1` slow closed chains `X` whose volume
against the trap chain `Z` survives the projection, at every inflation level
`vol(X⁽ᵐ⁾, Z) · H(Z⁽ᵐ⁾) = vol(X⁽ᵐ⁾, Z⁽ᵐ⁾) · H(Z)`. -/
theorem trap_class_split (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q)
    (X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1)) (closed : ∀ j, bd (X j) = 0)
    (slow : ∀ j, Slow sigma ell (X j))
    (hV : Dsp.projLau (closedVol (snocChain X D.Z_trap)) ≠ 0) (m : ℕ) :
    Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) D.Z_trap)) *
        trapRow D (infl sigma m D.Z_trap) =
      Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) (infl sigma m D.Z_trap))) *
        trapRow D D.Z_trap := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  have hZm : bd (infl sigma m D.Z_trap) = 0 := by rw [bd_infl, D.Z_trap_bd, map_zero]
  have closedm : ∀ j, bd (infl sigma m (X j)) = 0 := fun j => by
    rw [bd_infl, closed j, map_zero]
  have slowm : ∀ j, Slow sigma ell (infl sigma m (X j)) := fun j => (slow j).inflate m
  have h1 := trap_row_exchange hb lengths D X closed slow D.Z_trap_bd hZm
  have h2 := trap_slow_exchange pisot lengths D X (fun j => infl sigma m (X j)) closed closedm
    slow slowm D.Z_trap_bd hZm
  apply mul_left_cancel₀ hV
  linear_combination
    (-(Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) D.Z_trap)))) * h1 +
      trapRow D D.Z_trap * h2

/-- **The per-class splitting of the inflation volume**: the closed-volume cocycle `det (volMat m)`
of `m` inflations factors, up to fixed coboundaries, as the slow-class volume `vol(X⁽ᵐ⁾, Z)` times
the trap-class multiplier `Π_{r<m} μ_r s`. -/
theorem trap_volume_split (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q)
    (X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1)) (closed : ∀ j, bd (X j) = 0)
    (slow : ∀ j, Slow sigma ell (X j))
    (hV : Dsp.projLau (closedVol (snocChain X D.Z_trap)) ≠ 0) (m : ℕ) :
    Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) D.Z_trap)) *
        (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1) * muProd sigma D.s m *
          mu sigma m (trapRow D D.Z_trap)) *
        mu sigma m (Dsp.projLau (mon (Pi.single 0 1) - 1)) ^ (d + 1) =
      Dsp.projLau (volMat sigma m).det *
          mu sigma m (Dsp.projLau (closedVol (snocChain X D.Z_trap))) *
        (mu sigma m (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)) * trapRow D D.Z_trap) := by
  have hsplit := trap_class_split pisot lengths D X closed slow hV m
  have hq : mu sigma m (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)) *
      trapRow D (infl sigma m D.Z_trap) =
        Dsp.projLau (mon (Pi.single D.a₀ 1) - 1) * muProd sigma D.s m *
          mu sigma m (trapRow D D.Z_trap) :=
    D.quot_pow D.Z_trap D.Z_trap_bd m
  have hc := closedVol_infl (sigma := sigma) m (snocChain X D.Z_trap) (fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [closed, D.Z_trap_bd])
  have hinfl : (fun j => infl sigma m (snocChain X D.Z_trap j)) =
      snocChain (fun j => infl sigma m (X j)) (infl sigma m D.Z_trap) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  rw [hinfl] at hc
  have hcp := congrArg Dsp.projLau hc
  simp only [map_mul, map_pow, Dsp.projLau_mu] at hcp
  set Vm0 := Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) D.Z_trap))
  set E := mu sigma m (Dsp.projLau (mon (Pi.single (0 : Fin (d + 1 + 1)) 1) - 1))
  set μw := mu sigma m (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1))
  linear_combination (-(Vm0 * E ^ (d + 1))) * hq + (μw * E ^ (d + 1)) * hsplit +
    (μw * trapRow D D.Z_trap) * hcp

end ClassBands

section SlowClassArity

variable {d : ℕ} {sigma : Subst (d + 1 + 1)} {beta : ℝ} {ell : Fin (d + 1 + 1) → ℝ}

/-- **The slow class has full arity `p - 1` against the trap**: there are
`p - 1` slow closed chains whose volume against the trap chain survives the Perron
projection. -/
theorem exists_slow_class (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1),
      (∀ j, bd (X j) = 0) ∧ (∀ j, Slow sigma ell (X j)) ∧
        Dsp.projLau (closedVol (snocChain X D.Z_trap)) ≠ 0 := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  obtain ⟨X_all, hX_bd, hX_sl, rows_all, hrows_inj, hminor_ne⟩ :=
    exists_slow_infl_minor pisot lengths Dsp
  have hrank : d + 1 ≤ ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).rank :=
    rank_mat_pow_ge_of_charpoly_X_mul_q sigma.mat hpq hq0 (by omega)
  have hdetM : sigma.mat.det = 0 := by
    have h0 : sigma.mat.charpoly.eval 0 = 0 := by rw [hpq]; simp
    have hev : sigma.mat.charpoly.eval 0 = (-sigma.mat).det := by
      have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) (Matrix.charmatrix sigma.mat)
      change sigma.mat.charpoly.eval 0 =
        ((Matrix.charmatrix sigma.mat).map (Polynomial.eval 0)).det at h
      rw [h]; congr 1; ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [hev, Matrix.det_neg, Fintype.card_fin] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
  have hrank_le : ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).rank ≤ d + 1 := by
    by_contra hgt
    have hfull : ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).rank = d + 1 + 1 := by
      have hle := Matrix.rank_le_width ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ))
      omega
    have hdet_pow : ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).det = 0 := by
      have h1 := (RingHom.map_det (Int.castRingHom ℝ) (sigma.mat ^ (d + 1 + 1 + 1))).symm
      change ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).det =
        ((sigma.mat ^ (d + 1 + 1 + 1)).det : ℝ) at h1
      rw [h1, Matrix.det_pow, hdetM, zero_pow (by omega), Int.cast_zero]
    have hker0 : LinearMap.ker
        ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hr : Module.finrank ℝ (LinearMap.range
          ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin) = d + 1 + 1 := hfull
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v0, hv0_ne, hv0_mul⟩ := exists_mulVec_eq_zero_of_det_eq_zero
      ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)) hdet_pow
    have hv0_mem : v0 ∈ LinearMap.ker
        ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).mulVecLin := hv0_mul
    rw [hker0, Submodule.mem_bot] at hv0_mem
    exact hv0_ne hv0_mem
  have hrank_eq : ((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1 = d := by
    omega
  let e_idx : Fin d ≃ Fin (((sigma.mat ^ (d + 1 + 1 + 1)).map (Int.castRingHom ℝ)).rank - 1) :=
    finCongr hrank_eq.symm
  let Xs : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1) := fun j => infl sigma 1 (X_all (e_idx j))
  let rows : Fin d → Fin (d + 1 + 1) := fun i => rows_all (e_idx i)
  have hminor : (Matrix.of fun i j => Dsp.projChain (Xs j) (rows i)).det ≠ 0 := by
    have hreidx : (Matrix.of fun i j => Dsp.projChain (Xs j) (rows i)) =
        Matrix.reindex e_idx.symm e_idx.symm
          (Matrix.of fun i j => Dsp.projChain (infl sigma 1 (X_all j)) (rows_all i)) := by
      ext i j; simp [Xs, rows]
    rw [hreidx, Matrix.det_reindex_self]; exact hminor_ne
  have closedX : ∀ j, bd (Xs j) = 0 := fun j => by
    show bd (infl sigma 1 (X_all (e_idx j))) = 0
    rw [bd_infl, hX_bd, map_zero]
  have slX : ∀ j, Slow sigma ell (Xs j) := fun j => (hX_sl _).inflate 1
  have hkill : ∀ j, ∑ a, D.Φhat D.a₀ a * Dsp.projChain (Xs j) a = 0 := fun j =>
    congrFun (D.kills_slow (Xs j) (closedX j) (slX j)) D.a₀
  refine ⟨Xs, closedX, slX, fun hV => ?_⟩
  rw [projLau_closedVol_snoc] at hV
  set v := snocChain (fun j => Dsp.projChain (Xs j)) (Dsp.projChain D.Z_trap) with hv_def
  obtain ⟨c, hc, hrel⟩ := dependent_of_vol_eq_zero v
    (fun a => Dsp.projLau (mon (Pi.single a 1) - 1)) (projLau_bdRow_ne lengths hb Dsp 0)
    (fun k => by
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa [v] using projChain_bd_orth Dsp _ D.Z_trap_bd
      · simpa [v] using projChain_bd_orth Dsp _ (closedX k)) hV
  have hsum : ∑ k, c k * ∑ a, D.Φhat D.a₀ a * v k a = 0 := by
    have e : ∑ k, c k * ∑ a, D.Φhat D.a₀ a * v k a =
        ∑ a, D.Φhat D.a₀ a * ∑ k, c k * v k a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]; simp [hrel]
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [v, snocChain, Fin.snoc_castSucc, Fin.snoc_last, hkill, mul_zero,
    Finset.sum_const_zero, zero_add] at hsum
  have hlast : c (Fin.last d) = 0 :=
    (mul_eq_zero.mp hsum).resolve_right D.detects_trap
  have hc' : (fun j => c (Fin.castSucc j)) ≠ 0 := by
    intro h0; apply hc; funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · exact hlast
    · exact congrFun h0 k
  apply hminor
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => c (Fin.castSucc j), hc', ?_⟩
  funext i
  have := hrel (rows i)
  rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
  simp only [v, snocChain, Fin.snoc_castSucc] at this
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Class-by-class growth bands of a trap** (every `p ≥ 2`, `k = 1` `SplitData`, every
`q(0) ≠ 0`): the closed chains split into the slow class (arity `p - 1`, exactly slow chains) and the
trap class (arity `1`, multiplier `s`), and at every inflation level `m`
* the inflation volume factors class by class (`trap_volume_split`);
* the trap-class multiplier grows at least like `β^m`: `β^m ≤ ‖Π_{r<m} μ_r s‖₁`. -/
theorem trap_class_bands (hp2 : 2 ≤ d + 1) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ X : Fin d → Fin (d + 1 + 1) → Lau (d + 1 + 1),
      (∀ j, bd (X j) = 0) ∧ (∀ j, Slow sigma ell (X j)) ∧
      Dsp.projLau (closedVol (snocChain X D.Z_trap)) ≠ 0 ∧
      (∀ m : ℕ,
        Dsp.projLau (closedVol (snocChain (fun j => infl sigma m (X j)) D.Z_trap)) *
            (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1) * muProd sigma D.s m *
              mu sigma m (trapRow D D.Z_trap)) *
            mu sigma m (Dsp.projLau (mon (Pi.single 0 1) - 1)) ^ (d + 1) =
          Dsp.projLau (volMat sigma m).det *
              mu sigma m (Dsp.projLau (closedVol (snocChain X D.Z_trap))) *
            (mu sigma m (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)) * trapRow D D.Z_trap)) ∧
      (∀ m : ℕ, beta ^ m ≤ l1Norm (muProd sigma D.s m)) := by
  obtain ⟨X, closed, slow, hV⟩ := exists_slow_class pisot lengths Dsp hpq hq0 D
  exact ⟨X, closed, slow, hV,
    fun m => trap_volume_split pisot lengths D X closed slow hV m,
    fun m => all_p_s_l1_lower_bound hp2 pisot lengths Dsp hpq hq0 D m⟩

end SlowClassArity


/-! ## Section 6. The realized trap band

The multiplier `s` of a trap is fixed only up to the coboundary factors of `quot_pow`, so the band
of `Π_{r<m} μ_r s` alone is not what obstructs. The trap chain itself is capped at `β`: whatever the
band of `Π_{r<m} μ_r s` (it is at least `β`, `all_p_s_l1_lower_bound`), multiplied by the fixed
coboundary factors it grows at most like `β^m` (`trap_realized_band_le`). Bands above `β` are
cancelled by the coboundary and never reach the trap chain. -/

section RealizedBand

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

theorem l1Norm_trapRow_le {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) (Y : Fin (p + 1) → Lau (p + 1)) :
    l1Norm (trapRow D Y) ≤ (∑ a, l1Norm (D.Φhat D.a₀ a)) * nrm Y := by
  unfold trapRow
  simp only [Matrix.mulVec, dotProduct]
  refine (wt_sum_le (fun _ => zero_le_one) _ _).trans ?_
  unfold nrm
  calc ∑ a, l1Norm (D.Φhat D.a₀ a * Dsp.projChain Y a)
      ≤ ∑ a, l1Norm (D.Φhat D.a₀ a) * l1Norm (Y a) := Finset.sum_le_sum fun a _ =>
        (l1Norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (l1Norm_projLau_le Dsp _) (l1Norm_nonneg _))
    _ ≤ ∑ a, (∑ b, l1Norm (D.Φhat D.a₀ b)) * l1Norm (Y a) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun b _ => l1Norm_nonneg _) (Finset.mem_univ a)) (l1Norm_nonneg _)
    _ = (∑ b, l1Norm (D.Φhat D.a₀ b)) * ∑ a, wt (fun _ => (1 : ℝ)) (Y a) := by
        rw [Finset.mul_sum]; rfl

/-- **The realized trap band is at most `β`** (every `p`, `k = 1` `SplitData`, every `q(0) ≠ 0`):
multiplied by the fixed coboundary factors of `quot_pow`, the trap multiplier products grow at
most like `β^m`, whatever their own band. -/
theorem trap_realized_band_le (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    {Dsp : SplitData sigma} {q : ℤ[X]} (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ C : ℝ, ∀ m : ℕ,
      l1Norm (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1) * muProd sigma D.s m *
        mu sigma m (trapRow D D.Z_trap)) ≤ C * beta ^ m := by
  obtain ⟨CZ, -, hZ⟩ := nrm_infl_le_C_mul_pow hb lengths D.Z_trap
  set w₀ := Dsp.projLau (mon (Pi.single D.a₀ 1) - 1)
  set K := ∑ a, l1Norm (D.Φhat D.a₀ a)
  refine ⟨l1Norm w₀ * (K * CZ), fun m => ?_⟩
  have hq : w₀ * muProd sigma D.s m * mu sigma m (trapRow D D.Z_trap) =
      mu sigma m w₀ * trapRow D (infl sigma m D.Z_trap) :=
    (D.quot_pow D.Z_trap D.Z_trap_bd m).symm
  rw [hq]
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => l1Norm_nonneg _
  calc l1Norm (mu sigma m w₀ * trapRow D (infl sigma m D.Z_trap))
      ≤ l1Norm (mu sigma m w₀) * l1Norm (trapRow D (infl sigma m D.Z_trap)) := l1Norm_mul_le _ _
    _ ≤ l1Norm w₀ * (K * (CZ * beta ^ m)) :=
        mul_le_mul (l1Norm_mu_le sigma m w₀)
          ((l1Norm_trapRow_le D _).trans (mul_le_mul_of_nonneg_left (hZ m) hK))
          (l1Norm_nonneg _) (l1Norm_nonneg _)
    _ = l1Norm w₀ * (K * CZ) * beta ^ m := by ring

/-- **The trap band window** (every `p ≥ 2`, `k = 1` `SplitData`, every `q(0) ≠ 0`): the trap
multiplier products have band at least `β`, and after the fixed coboundary factors at most `β`. -/
theorem trap_band_window {p : ℕ} (hp2 : 2 ≤ p) {sigma : Subst (p + 1)} {beta : ℝ}
    {ell : Fin (p + 1) → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    (∀ m : ℕ, beta ^ m ≤ l1Norm (muProd sigma D.s m)) ∧
      ∃ C : ℝ, ∀ m : ℕ,
        l1Norm (Dsp.projLau (mon (Pi.single D.a₀ 1) - 1) * muProd sigma D.s m *
          mu sigma m (trapRow D D.Z_trap)) ≤ C * beta ^ m :=
  ⟨fun m => all_p_s_l1_lower_bound hp2 pisot lengths Dsp hpq hq0 D m,
    trap_realized_band_le (zero_lt_one.trans pisot.2.1) lengths D⟩

end RealizedBand

end PisotSpec.WedgeRigidity

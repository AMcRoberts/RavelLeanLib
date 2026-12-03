import Foundations.Substitutions.Dynamics.SymmetricTrap
import Foundations.Substitutions.Dynamics.SymmetricPerronInvariance

/-!
# Symmetric traps glue the Perron lattice (hypotheses on σ only)

`π` is a letter permutation with `π^K = 1`, `K ≥ 2`, acting semiregularly (`π^j a ≠ a` for `0 < j < K`), and the
incidence matrix is `π`-invariant: `M (π i) (π j) = M i j` (this holds when `σ(π c) = π(σ c)` letterwise).
`Ψ = f(M)` with `f` irreducible over `ℚ` of multiplicity one (`dim ker f(M) = deg f`), so `L_P = ker Ψ`; `Φ` is any
integer matrix commuting with the permutation action whose kernel `L_rest` contains no nonzero `π`-invariant vector
(the class condition: the symmetry-fixed space carries only the Perron factor). `λ` is a `π`-invariant rational
functional nonzero on `ker f(M)` (a power-basis coordinate of the length functional).

`symmetric_glue`: `m • e_a ∈ L_P + L_rest ⇒ K ∣ m`; `symmetric_not_split`: the Perron lattice does not split
integrally (`GP ≠ 0`). With `symmetric_trap`, such σ always carry a trap, and only with `GP ≠ 0`.
-/

namespace Foundations.Substitutions.Dynamics.SymmetricGlue

open Matrix Foundations.FiniteAdelicCarrier.Paired Foundations.Substitutions.Dynamics.SymmetricPerron

variable {n : ℕ}

/-- The permutation matrix acting by `(P v) i = v (π i)`. -/
def permMat (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => if j = π i then 1 else 0

theorem permMat_mulVec (π : Equiv.Perm (Fin n)) (v : Fin n → ℚ) : permMat π *ᵥ v = fun i => v (π i) := by
  funext i
  simp [permMat, mulVec, dotProduct]

theorem permMat_comm (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, M (π i) (π j) = M i j) :
    permMat π * M = M * permMat π := by
  ext i j
  have hL : (permMat π * M) i j = M (π i) j := by
    simp only [permMat, mul_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have hR : (M * permMat π) i j = M i (π.symm j) := by
    simp only [permMat, mul_apply, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (π.symm j)]
    · simp
    · intro b _ hb
      rw [if_neg]; intro h; exact hb (by rw [h, Equiv.symm_apply_apply])
    · simp
  rw [hL, hR]
  have := hM i (π.symm j)
  rwa [Equiv.apply_symm_apply] at this

/-- **Symmetric glue.** -/
theorem symmetric_glue (π : Equiv.Perm (Fin n)) (K : ℕ) (hK2 : 2 ≤ K) (hK : (π ^ K) = 1)
    (hsemi : ∀ (j : ℕ) (b : Fin n), 0 < j → j < K → (π ^ j) b ≠ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, M (π i) (π j) = M i j)
    (f : Polynomial ℚ) (hf : Irreducible f)
    (hdim : Module.finrank ℚ (V (M.map (Int.cast : ℤ → ℚ)) f) = f.natDegree)
    {r : ℕ} (Ψ : Matrix (Fin r) (Fin n) ℤ)
    (hΨ : ∀ p : Fin n → ℤ, Ψ *ᵥ p = 0 → (fun i => (p i : ℚ)) ∈ V (M.map (Int.cast : ℤ → ℚ)) f)
    (lam : (Fin n → ℚ) →ₗ[ℚ] ℚ) (hlamP : ∀ v, lam (fun i => v (π i)) = lam v)
    (hlamV : ∃ v ∈ V (M.map (Int.cast : ℤ → ℚ)) f, lam v ≠ 0)
    {s : ℕ} (Φ : Matrix (Fin s) (Fin n) ℤ)
    (hΦπ : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → Φ *ᵥ (fun i => q (π i)) = 0)
    (hΦinv : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → (∀ b, q (π b) = q b) → q = 0)
    (a : Fin n) (m : ℤ) (hm : (m • Pi.single a 1 : Fin n → ℤ) ∈ glue Φ Ψ) : (K : ℤ) ∣ m := by
  obtain ⟨p, q, hpq, hp, hq⟩ := hm
  set Mq := M.map (Int.cast : ℤ → ℚ)
  -- Perron-lattice vectors are π-invariant
  have hPinv : ∀ v ∈ V Mq f, permMat π *ᵥ v = v :=
    perron_invariant Mq (permMat π) (permMat_comm π Mq (fun i j => by simp [Mq, hM])) hf hdim lam
      (fun v => by rw [permMat_mulVec]; exact hlamP v) hlamV
  have hpπ : ∀ b, p (π b) = p b := by
    intro b
    have := congrFun (hPinv _ (hΨ p hp)) b
    rw [permMat_mulVec] at this
    simp only at this
    exact_mod_cast this
  have hpπj : ∀ (j : ℕ) b, p ((π ^ j) b) = p b := by
    intro j
    induction j with
    | zero => intro b; rfl
    | succ j ih => intro b; rw [pow_succ', Equiv.Perm.mul_apply, hpπ, ih]
  -- averaging the other-factor part over the cyclic group gives an invariant vector of ker Φ, hence 0
  set A : Fin n → ℤ := fun b => ∑ j ∈ Finset.range K, q ((π ^ j) b) with hA
  have hqπj : ∀ j : ℕ, Φ *ᵥ (fun i => q ((π ^ j) i)) = 0 := by
    intro j
    induction j with
    | zero => simpa using hq
    | succ j ih =>
      have := hΦπ _ ih
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have hAker : Φ *ᵥ A = 0 := by
    have : A = ∑ j ∈ Finset.range K, (fun i => q ((π ^ j) i)) := by
      funext b; simp [hA, Finset.sum_apply]
    rw [this, mulVec_sum]
    exact Finset.sum_eq_zero fun j _ => hqπj j
  have hAinv : ∀ b, A (π b) = A b := by
    intro b
    simp only [hA]
    -- reindex j ↦ j + 1 modulo K using π^K = 1
    have hshift : ∀ j, q ((π ^ j) (π b)) = q ((π ^ (j + 1)) b) := by
      intro j; rw [pow_succ, Equiv.Perm.mul_apply]
    simp_rw [hshift]
    have key : ∀ g : ℕ → ℤ, g K = g 0 → ∑ x ∈ Finset.range K, g (x + 1) = ∑ j ∈ Finset.range K, g j := by
      intro g hg
      obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [hK'] at hg ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ' g, hg]
    exact key (fun j => q ((π ^ j) b)) (by simp [hK])
  have hA0 := congrFun (hΦinv A hAker hAinv) a
  -- the orbit functional ε(v) = Σ_{j<K} v(π^j a)
  have hε := congrArg (fun v : Fin n → ℤ => ∑ j ∈ Finset.range K, v ((π ^ j) a)) hpq
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hε
  have hl : ∑ j ∈ Finset.range K, (m • Pi.single a 1 : Fin n → ℤ) ((π ^ j) a) = m := by
    have hK0 : 0 < K := by omega
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have := hsemi j a (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj)
      simp [Pi.single_apply, this]
    · intro h; exact absurd (Finset.mem_range.2 hK0) h
  have hpc : ∑ j ∈ Finset.range K, p ((π ^ j) a) = K * p a := by
    simp [hpπj]
  have hqc : ∑ j ∈ Finset.range K, q ((π ^ j) a) = 0 := by simpa [hA] using hA0
  rw [hl, hpc, hqc, add_zero] at hε
  exact ⟨p a, hε⟩

/-- **A semiregular letter symmetry of order `K ≥ 2` prevents integral Perron splitting** (`GP ≠ 0`). -/
theorem symmetric_not_split (π : Equiv.Perm (Fin n)) (K : ℕ) (hK2 : 2 ≤ K) (hK : (π ^ K) = 1)
    (hsemi : ∀ (j : ℕ) (b : Fin n), 0 < j → j < K → (π ^ j) b ≠ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, M (π i) (π j) = M i j)
    (f : Polynomial ℚ) (hf : Irreducible f)
    (hdim : Module.finrank ℚ (V (M.map (Int.cast : ℤ → ℚ)) f) = f.natDegree)
    {r : ℕ} (Ψ : Matrix (Fin r) (Fin n) ℤ)
    (hΨ : ∀ p : Fin n → ℤ, Ψ *ᵥ p = 0 → (fun i => (p i : ℚ)) ∈ V (M.map (Int.cast : ℤ → ℚ)) f)
    (lam : (Fin n → ℚ) →ₗ[ℚ] ℚ) (hlamP : ∀ v, lam (fun i => v (π i)) = lam v)
    (hlamV : ∃ v ∈ V (M.map (Int.cast : ℤ → ℚ)) f, lam v ≠ 0)
    {s : ℕ} (Φ : Matrix (Fin s) (Fin n) ℤ)
    (hΦπ : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → Φ *ᵥ (fun i => q (π i)) = 0)
    (hΦinv : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → (∀ b, q (π b) = q b) → q = 0) (a : Fin n) :
    ¬ IntegralSplit Φ Ψ := by
  intro hs
  have := symmetric_glue π K hK2 hK hsemi M hM f hf hdim Ψ hΨ lam hlamP hlamV Φ hΦπ hΦinv a 1
    (by simpa using hs (Pi.single a 1))
  have h1 : (K : ℤ) ≤ 1 := Int.le_of_dvd one_pos this
  omega

/-- **Integer Perron eigenvalue: the Perron lattice never splits** (for at least two letters in the support of `r`).
If the Perron lattice is `ℤ r` and the integer length functional `ℓ` vanishes on the other factors' lattice, then
`e_a ∈ L_P + L_rest` would give `ℓ_a = c (ℓ · r)`; with `0 < ℓ_a < ℓ · r` that is impossible. So for integer `β`
the statement "GP trivial ⇒ no trap" is vacuous: GP is never trivial. -/
theorem integer_beta_not_split {r' s : ℕ} (Φ : Matrix (Fin s) (Fin n) ℤ) (Ψ : Matrix (Fin r') (Fin n) ℤ)
    (ℓ : Fin n → ℤ) (r : Fin n → ℤ) (hP : ∀ p : Fin n → ℤ, Ψ *ᵥ p = 0 → ∃ c : ℤ, p = c • r)
    (hR : ∀ q : Fin n → ℤ, Φ *ᵥ q = 0 → ∑ b, ℓ b * q b = 0) (a : Fin n) (ha : 0 < ℓ a)
    (hlt : ℓ a < ∑ b, ℓ b * r b) : ¬ IntegralSplit Φ Ψ := by
  intro hs
  obtain ⟨p, q, hpq, hp, hq⟩ := hs (Pi.single a 1)
  obtain ⟨c, rfl⟩ := hP p hp
  have hsum := congrArg (fun v : Fin n → ℤ => ∑ b, ℓ b * v b) hpq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hR q hq, add_zero] at hsum
  have hl : ∑ b, ℓ b * (Pi.single a (1 : ℤ) : Fin n → ℤ) b = ℓ a := by
    simp [Pi.single_apply]
  rw [hl] at hsum
  have hc : ∑ b, ℓ b * (c * r b) = c * ∑ b, ℓ b * r b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hc] at hsum
  -- ℓ a = c · (ℓ · r) with 0 < ℓ a < ℓ · r
  have hpos : 0 < ∑ b, ℓ b * r b := lt_trans ha hlt
  rcases lt_trichotomy c 1 with h | h | h
  · have : c ≤ 0 := by omega
    nlinarith
  · subst h; omega
  · have : 2 ≤ c := by omega
    nlinarith

/-- **A letterwise symmetry makes the incidence matrix invariant.** If `σ(π b) = π(σ b)` letterwise then
`M (π i) (π j) = M i j` (counts are preserved under the injective relabelling). This discharges the matrix
hypothesis of `symmetric_glue` from the substitution itself. -/
theorem mat_perm_invariant (σ : PisotSpec.Subst n) (π : Equiv.Perm (Fin n))
    (hcomm : ∀ b, σ.img (π b) = (σ.img b).map π) (i j : Fin n) : σ.mat (π i) (π j) = σ.mat i j := by
  simp only [PisotSpec.Subst.mat, hcomm]
  rw [List.count_map_of_injective _ _ π.injective]

/-- **Perron components have denominators dividing `|GP|`.** If the gluing group is finite, then for every integer
vector `v`, `|GP| · v` splits integrally as a Perron-lattice vector plus an other-factor vector; i.e. `|GP| · π_P` is
an integer matrix. (This is the integrality input of the cylinder-measure bound: a union `S` of letter cylinders of
rational measure `1/k` has Galois trace `d/k = Σ_{a∈S} (π_P)_{aa} ∈ (1/|GP|)ℤ`, so `k ∣ d · |GP|`.) -/
theorem card_smul_mem_glue {r' s : ℕ} (Φ : Matrix (Fin s) (Fin n) ℤ) (Ψ : Matrix (Fin r') (Fin n) ℤ)
    [Finite (GP Φ Ψ)] (v : Fin n → ℤ) :
    ∃ p q : Fin n → ℤ, (Nat.card (GP Φ Ψ) : ℤ) • v = p + q ∧ Ψ *ᵥ p = 0 ∧ Φ *ᵥ q = 0 := by
  have h : (Nat.card (GP Φ Ψ)) • ((v : GP Φ Ψ)) = 0 := card_nsmul_eq_zero'
  have hmem : (Nat.card (GP Φ Ψ)) • v ∈ glue Φ Ψ := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simpa using h
  obtain ⟨p, q, hpq, hp, hq⟩ := hmem
  exact ⟨p, q, by simpa [natCast_zsmul] using hpq, hp, hq⟩

end Foundations.Substitutions.Dynamics.SymmetricGlue

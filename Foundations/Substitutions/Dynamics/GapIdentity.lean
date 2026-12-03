import Mathlib

/-!
# The NC-sector defect as a leaked-mass fraction

States `S` (finite), NC transitions `A` and leaving (coincident) transitions `B`, overlap masses `h`.
Children tile their parent: `A h + B h = β h`. For a left eigenvector `μ` of `A` with eigenvalue `ρ`:

* `defect_identity`: `(β − ρ) (μ · h) = μ · (B h)` — the defect is exactly the `μ`-weighted leaked mass.
* `defect_ge`: if every leaking state `s ∈ L` leaks at least the fraction `κ` of its mass (`B h s ≥ κ β h s`)
  and leaks are nonnegative, then `(1 − ρ/β) (μ · h) ≥ κ Σ_{s ∈ L} μ s h s`.
-/

open Matrix

variable {S : Type*} [Fintype S]

theorem defect_identity (A B : Matrix S S ℝ) (h μ : S → ℝ) (β ρ : ℝ)
    (tile : A *ᵥ h + B *ᵥ h = β • h) (eig : μ ᵥ* A = ρ • μ) :
    (β - ρ) * (μ ⬝ᵥ h) = μ ⬝ᵥ (B *ᵥ h) := by
  have hB : B *ᵥ h = β • h - A *ᵥ h := by rw [← tile]; abel
  rw [hB, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, eig, smul_dotProduct]
  simp only [smul_eq_mul]; ring

theorem defect_ge (A B : Matrix S S ℝ) (h μ : S → ℝ) (β ρ κ : ℝ) (L : Finset S) (hβ : 0 < β)
    (tile : A *ᵥ h + B *ᵥ h = β • h) (eig : μ ᵥ* A = ρ • μ) (hμ : ∀ s, 0 ≤ μ s)
    (leak_nonneg : ∀ s, 0 ≤ (B *ᵥ h) s) (leak : ∀ s ∈ L, κ * β * h s ≤ (B *ᵥ h) s) :
    κ * ∑ s ∈ L, μ s * h s ≤ (1 - ρ / β) * (μ ⬝ᵥ h) := by
  have hid := defect_identity A B h μ β ρ tile eig
  have key : (1 - ρ / β) * (μ ⬝ᵥ h) = (μ ⬝ᵥ (B *ᵥ h)) / β := by
    rw [← hid]; field_simp
  rw [key, le_div_iff₀ hβ]
  have hsub : ∑ s ∈ L, μ s * (B *ᵥ h) s ≤ μ ⬝ᵥ (B *ᵥ h) := by
    unfold dotProduct
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
      (fun s _ _ => mul_nonneg (hμ s) (leak_nonneg s))
  calc κ * (∑ s ∈ L, μ s * h s) * β = ∑ s ∈ L, μ s * (κ * β * h s) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s ∈ L, μ s * (B *ᵥ h) s :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (leak s hs) (hμ s)
    _ ≤ _ := hsub

theorem mulVec_pow_nonneg [DecidableEq S] (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (v : S → ℝ)
    (hv : ∀ s, 0 ≤ v s) (k : ℕ) : ∀ s, 0 ≤ (A ^ k *ᵥ v) s := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    intro s
    rw [pow_succ', ← mulVec_mulVec]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hA s j) (ih j)

theorem vecMul_pow_eig [DecidableEq S] (A : Matrix S S ℝ) (μ : S → ℝ) (ρ : ℝ) (eig : μ ᵥ* A = ρ • μ)
    (k : ℕ) : μ ᵥ* A ^ k = ρ ^ k • μ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, eig, smul_smul, pow_succ]

/-- **No total concentration away from the leaks.** If every state reaches the leaking set `L` by a path
of weight `≥ 1` within `D` steps, a nonnegative left eigenvector with eigenvalue `ρ ≥ 1` puts at least
`ρ^{-D}/(D+1)` of its mass on `L`. -/
theorem leak_share_ge [DecidableEq S] (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (μ : S → ℝ) (ρ : ℝ)
    (hρ : 1 ≤ ρ) (eig : μ ᵥ* A = ρ • μ) (hμ : ∀ s, 0 ≤ μ s) (L : Finset S) (D : ℕ)
    (reach : ∀ s, ∃ k ≤ D, 1 ≤ (A ^ k *ᵥ (fun t => if t ∈ L then (1 : ℝ) else 0)) s) :
    (ρ ^ D)⁻¹ * ∑ s, μ s ≤ (D + 1) * ∑ s ∈ L, μ s := by
  set v : S → ℝ := fun t => if t ∈ L then 1 else 0
  have hv : ∀ s, 0 ≤ v s := fun s => by simp only [v]; split_ifs <;> norm_num
  have hρ0 : 0 < ρ := by linarith
  have pt : ∀ s, (ρ ^ D)⁻¹ ≤ ∑ k ∈ Finset.range (D + 1), (ρ ^ k)⁻¹ * (A ^ k *ᵥ v) s := by
    intro s
    obtain ⟨k, hk, h1⟩ := reach s
    have hterm : (ρ ^ D)⁻¹ ≤ (ρ ^ k)⁻¹ * (A ^ k *ᵥ v) s := by
      have : (ρ ^ D)⁻¹ ≤ (ρ ^ k)⁻¹ :=
        inv_anti₀ (pow_pos hρ0 k) (pow_le_pow_right₀ hρ hk)
      calc (ρ ^ D)⁻¹ ≤ (ρ ^ k)⁻¹ * 1 := by simpa using this
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hρ0.le k))
    exact hterm.trans (Finset.single_le_sum (f := fun k => (ρ ^ k)⁻¹ * (A ^ k *ᵥ v) s)
      (fun j _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ0.le j)) (mulVec_pow_nonneg A hA v hv j s))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have each : ∀ k, (ρ ^ k)⁻¹ * (μ ⬝ᵥ (A ^ k *ᵥ v)) = μ ⬝ᵥ v := by
    intro k
    rw [dotProduct_mulVec, vecMul_pow_eig A μ ρ eig k, smul_dotProduct, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero k hρ0.ne'), one_mul]
  have hvL : μ ⬝ᵥ v = ∑ s ∈ L, μ s := by
    simp only [dotProduct, v, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc (ρ ^ D)⁻¹ * ∑ s, μ s = ∑ s, μ s * (ρ ^ D)⁻¹ := by rw [Finset.mul_sum]; simp [mul_comm]
    _ ≤ ∑ s, μ s * ∑ k ∈ Finset.range (D + 1), (ρ ^ k)⁻¹ * (A ^ k *ᵥ v) s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (pt s) (hμ s)
    _ = ∑ k ∈ Finset.range (D + 1), (ρ ^ k)⁻¹ * (μ ⬝ᵥ (A ^ k *ᵥ v)) := by
        simp only [Finset.mul_sum, dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ _k ∈ Finset.range (D + 1), ∑ s ∈ L, μ s := by simp only [each, hvL]
    _ = (D + 1) * ∑ s ∈ L, μ s := by simp

/-- **Collatz–Wielandt (upper).** A positive supersolution `A w ≤ λ w` bounds every eigenvalue that has a
nonnegative left eigenvector with `μ · w > 0`. -/
theorem eig_le_of_super (A : Matrix S S ℝ) (μ w : S → ℝ) (ρ lam : ℝ) (eig : μ ᵥ* A = ρ • μ)
    (hμ : ∀ s, 0 ≤ μ s) (hpos : 0 < μ ⬝ᵥ w) (sup : ∀ s, (A *ᵥ w) s ≤ lam * w s) : ρ ≤ lam := by
  have h1 : ρ * (μ ⬝ᵥ w) = μ ⬝ᵥ (A *ᵥ w) := by
    rw [dotProduct_mulVec, eig, smul_dotProduct, smul_eq_mul]
  have h2 : μ ⬝ᵥ (A *ᵥ w) ≤ lam * (μ ⬝ᵥ w) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by nlinarith [hμ s, sup s]
  exact le_of_mul_le_mul_right (h1 ▸ h2) hpos

/-- **Gap from the dwell-time potential.** If `w ≥ 1`, `w ≤ T` and `A w = β (w − 1)` (so `w = Σ_k β^{-k} A^k 1`),
then `1 − ρ/β ≥ 1/T`: the NC defect is at least the reciprocal of the longest expected dwell time. -/
theorem defect_ge_inv_dwell (A : Matrix S S ℝ) (μ w : S → ℝ) (β ρ T : ℝ) (hβ : 0 < β)
    (eig : μ ᵥ* A = ρ • μ) (hμ : ∀ s, 0 ≤ μ s) (hμ0 : ∃ s, 0 < μ s) (hw1 : ∀ s, 1 ≤ w s)
    (hwT : ∀ s, w s ≤ T) (dwell : A *ᵥ w = β • (w - fun _ => 1)) : 1 / T ≤ 1 - ρ / β := by
  obtain ⟨s0, hs0⟩ := hμ0
  have hT : 0 < T := lt_of_lt_of_le one_pos ((hw1 s0).trans (hwT s0))
  have hpos : 0 < μ ⬝ᵥ w := by
    unfold dotProduct
    exact lt_of_lt_of_le (by nlinarith [hw1 s0]) (Finset.single_le_sum
      (f := fun s => μ s * w s) (fun s _ => mul_nonneg (hμ s) (by linarith [hw1 s])) (Finset.mem_univ s0))
  have sup : ∀ s, (A *ᵥ w) s ≤ (β * (1 - 1 / T)) * w s := by
    intro s
    have hs : (A *ᵥ w) s = β * (w s - 1) := by
      rw [dwell]; simp [Pi.smul_apply, smul_eq_mul]
    rw [hs]
    have : w s / T ≤ 1 := (div_le_one hT).mpr (hwT s)
    have e : β * (1 - 1 / T) * w s = β * (w s - w s / T) := by ring
    rw [e]; nlinarith
  have hρ := eig_le_of_super A μ w ρ _ eig hμ hpos sup
  have : ρ / β ≤ 1 - 1 / T := by rw [div_le_iff₀ hβ]; linarith
  linarith

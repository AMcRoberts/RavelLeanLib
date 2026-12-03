import Mathlib

/-!
# Letter symmetries act trivially on the Perron space

`M` is an `n × n` rational matrix, `f` an irreducible polynomial whose kernel space `V = ker f(M)` has dimension
`deg f` (the Perron factor with multiplicity one). `P` commutes with `M`.

* `cyclic_independent`: for `w ∈ V`, `w ≠ 0`, the vectors `w, M w, …, M^{d−1} w` are linearly independent
  (a polynomial `h` of degree `< d` with `h(M) w = 0` is coprime to `f`, so `w = a(M)h(M)w + b(M)f(M)w = 0`).
* `invariant_subspace_trivial`: an `M`-invariant subspace of `V` is `⊥` or `V`.
* `perron_invariant`: if a linear functional `λ` (the length functional, rationally represented on `V` by any
  functional with `λ ∘ P = λ` and `λ ∘ M = β λ`) is nonzero on `V`, then `P v = v` for every `v ∈ V`.

This removes the Perron-invariance hypothesis of `orbit_glue` for letter symmetries (`P` = permutation matrix of the
symmetry, `λ` = lengths): every Perron-lattice vector is constant on symmetry orbits.
-/

namespace Foundations.Substitutions.Dynamics.SymmetricPerron

open Polynomial Matrix Module

variable {n : ℕ}

/-- Polynomial action on vectors. -/
noncomputable def pact (M : Matrix (Fin n) (Fin n) ℚ) (h : ℚ[X]) (v : Fin n → ℚ) : Fin n → ℚ := (aeval M h) *ᵥ v

theorem pact_mul (M : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ[X]) (v : Fin n → ℚ) :
    pact M (a * b) v = pact M a (pact M b v) := by
  simp [pact, map_mul, mulVec_mulVec]

theorem pact_add (M : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ[X]) (v : Fin n → ℚ) :
    pact M (a + b) v = pact M a v + pact M b v := by
  simp [pact, map_add, add_mulVec]

theorem pact_one (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : pact M 1 v = v := by
  simp [pact]

theorem pact_zero_vec (M : Matrix (Fin n) (Fin n) ℚ) (a : ℚ[X]) : pact M a 0 = 0 := by
  simp [pact]

/-- `h(M) w = 0` with `w ∈ ker f(M)`, `w ≠ 0`, `f` irreducible forces `f ∣ h`. -/
theorem dvd_of_annihilates (M : Matrix (Fin n) (Fin n) ℚ) {f h : ℚ[X]} (hf : Irreducible f) {w : Fin n → ℚ}
    (hw : pact M f w = 0) (hw0 : w ≠ 0) (hh : pact M h w = 0) : f ∣ h := by
  by_contra hnd
  obtain ⟨a, b, hab⟩ := (hf.coprime_iff_not_dvd).2 hnd
  apply hw0
  have := congrArg (fun p => pact M p w) hab
  simp only [pact_add, pact_mul, hh, hw, pact_zero_vec, add_zero, pact_one] at this
  exact this.symm

/-- **Cyclic independence.** -/
theorem cyclic_independent (M : Matrix (Fin n) (Fin n) ℚ) {f : ℚ[X]} (hf : Irreducible f) {w : Fin n → ℚ}
    (hw : pact M f w = 0) (hw0 : w ≠ 0) :
    LinearIndependent ℚ (fun i : Fin f.natDegree => (M ^ (i : ℕ)) *ᵥ w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- h = Σ c_i X^i annihilates w
  set h : ℚ[X] := ∑ i : Fin f.natDegree, c i • X ^ (i : ℕ) with hdef
  have hh : pact M h w = 0 := by
    simp only [pact, hdef, map_sum, map_smul, aeval_X_pow, sum_mulVec]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hdvd := dvd_of_annihilates M hf hw hw0 hh
  have hdeg : h.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt ((degree_smul_le _ _).trans (degree_X_pow_le _)) ?_
    exact_mod_cast i.2
  have h0 : h = 0 := by
    by_contra hne
    exact absurd (degree_le_of_dvd hdvd hne) (not_le.2 hdeg)
  intro i
  have := congrArg (fun p => p.coeff i) h0
  simp only [hdef, finset_sum_coeff, coeff_smul, coeff_X_pow, coeff_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm)
    simp [this]
  · simp

/-- The kernel space `V = ker f(M)`. -/
noncomputable def V (M : Matrix (Fin n) (Fin n) ℚ) (f : ℚ[X]) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (Matrix.toLin' (aeval M f))

theorem mem_V {M : Matrix (Fin n) (Fin n) ℚ} {f : ℚ[X]} {v : Fin n → ℚ} : v ∈ V M f ↔ pact M f v = 0 := by
  simp [V, pact, Matrix.toLin'_apply]

/-- **An `M`-invariant subspace of `V` is `⊥` or `V`** (`V` of dimension `deg f`, `f` irreducible). -/
theorem invariant_subspace_trivial (M : Matrix (Fin n) (Fin n) ℚ) {f : ℚ[X]} (hf : Irreducible f)
    (hdim : finrank ℚ (V M f) = f.natDegree) (W : Submodule ℚ (Fin n → ℚ)) (hWV : W ≤ V M f)
    (hWM : ∀ w ∈ W, M *ᵥ w ∈ W) : W = ⊥ ∨ W = V M f := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hwV := hWV hwW
  have hind := cyclic_independent M hf (mem_V.1 hwV) hw0
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ w ∈ W := by
    intro k
    induction k with
    | zero => simpa using hwW
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hWM _ ih
  have hspan : Submodule.span ℚ (Set.range fun i : Fin f.natDegree => (M ^ (i : ℕ)) *ᵥ w) ≤ W :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hpow i)
  have hrank : finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin f.natDegree => (M ^ (i : ℕ)) *ᵥ w)) =
      f.natDegree := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  apply le_antisymm hWV
  have hle : Submodule.span ℚ (Set.range fun i : Fin f.natDegree => (M ^ (i : ℕ)) *ᵥ w) ≤ V M f :=
    hspan.trans hWV
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hdim])
  rw [← heq]; exact hspan

/-- **Letter symmetries act trivially on the Perron space.** `λ` is any rational-valued linear functional with
`λ ∘ P = λ` that is nonzero on `V` and satisfies `λ(M v) = β λ(v)` — only `λ ∘ P = λ` and nonvanishing on `V` are
used, together with `PM = MP`. -/
theorem perron_invariant (M P : Matrix (Fin n) (Fin n) ℚ) (hPM : P * M = M * P) {f : ℚ[X]} (hf : Irreducible f)
    (hdim : finrank ℚ (V M f) = f.natDegree) (lam : (Fin n → ℚ) →ₗ[ℚ] ℚ) (hlamP : ∀ v, lam (P *ᵥ v) = lam v)
    (hlamV : ∃ v ∈ V M f, lam v ≠ 0) : ∀ v ∈ V M f, P *ᵥ v = v := by
  -- W = (P − 1) V
  let W : Submodule ℚ (Fin n → ℚ) := (V M f).map (Matrix.toLin' (P - 1))
  have hcomm : ∀ Q : Matrix (Fin n) (Fin n) ℚ, Commute Q M → Commute Q (aeval M f) := by
    intro Q hQ
    rw [aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun k _ => (hQ.pow_right k).smul_right _
  have hcommf : P * aeval M f = aeval M f * P := (hcomm P hPM).eq
  have hcommM : M * aeval M f = aeval M f * M := (hcomm M (Commute.refl M)).eq
  have hWV : W ≤ V M f := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ V M f := hv
    rw [mem_V] at hv' ⊢
    simp only [pact, Matrix.toLin'_apply, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec] at hv' ⊢
    rw [← hcommf, ← mulVec_mulVec, hv', mulVec_zero, sub_self]
  have hWM : ∀ w ∈ W, M *ᵥ w ∈ W := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ V M f := hv
    refine ⟨M *ᵥ v, ?_, ?_⟩
    · show M *ᵥ v ∈ V M f
      rw [mem_V] at hv' ⊢
      simp only [pact, mulVec_mulVec] at hv' ⊢
      rw [← hcommM, ← mulVec_mulVec, hv', mulVec_zero]
    · simp only [Matrix.toLin'_apply, mulVec_mulVec]
      rw [sub_mul, mul_sub, one_mul, mul_one, hPM]
  have hlamW : ∀ w ∈ W, lam w = 0 := by
    rintro _ ⟨v, -, rfl⟩
    simp [Matrix.toLin'_apply, sub_mulVec, map_sub, hlamP]
  rcases invariant_subspace_trivial M hf hdim W hWV hWM with h | h
  · intro v hv
    have : Matrix.toLin' (P - 1) v ∈ W := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simpa [Matrix.toLin'_apply, sub_mulVec, sub_eq_zero] using this
  · exfalso
    obtain ⟨v, hv, hne⟩ := hlamV
    exact hne (hlamW v (h ▸ hv))

end Foundations.Substitutions.Dynamics.SymmetricPerron

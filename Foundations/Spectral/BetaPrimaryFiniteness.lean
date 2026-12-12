import Foundations.Spectral.BetaPrimaryDenominators

/-!
# S-integers in a box are finite

Number-theoretic ingredients for the bounded-slab finiteness lemma: a rational whose
`ℓ`-adic norm is at most `1` away from a finite set `S` of primes and at most `c ℓ` on `S`
has a common bounded denominator `D`.
-/

namespace Foundations.Spectral.BetaPrimary

/-- A rational all of whose `ℓ`-adic norms are `≤ 1` is an integer. -/
theorem isInt_of_forall_padicNorm_le_one {x : ℚ}
    (h : ∀ ℓ : ℕ, ℓ.Prime → padicNorm ℓ x ≤ 1) : ∃ z : ℤ, x = z := by
  by_contra hne
  have hden : x.den ≠ 1 := fun h1 => hne ⟨x.num, (Rat.den_eq_one_iff x).1 h1 |>.symm⟩
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hden
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hcop : ¬ (ℓ : ℤ) ∣ x.num := by
    intro hd
    have h1 : ℓ ∣ x.num.natAbs := Int.natCast_dvd.1 hd
    have h2 := Nat.eq_one_of_dvd_coprimes (x.reduced) h1 hℓd
    exact hℓ.one_lt.ne' h2
  have hn : padicNorm ℓ x.num = 1 := (padicNorm.int_eq_one_iff _).2 hcop
  have hd : padicNorm ℓ (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hℓd
  have hdpos : 0 < padicNorm ℓ (x.den : ℚ) := by
    refine lt_of_le_of_ne (padicNorm.nonneg _) fun h0 => ?_
    have := padicNorm.zero_of_padicNorm_eq_zero h0.symm
    exact x.den_nz (by exact_mod_cast this)
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have := h ℓ hℓ
  rw [hx, padicNorm.div, hn, div_le_one hdpos] at this
  linarith

/-- A common denominator for rationals with bounded `ℓ`-adic norms. -/
theorem exists_common_denominator (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (c : ℕ → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ q : ℚ,
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → padicNorm ℓ q ≤ 1) →
      (∀ ℓ ∈ S, padicNorm ℓ q ≤ c ℓ) → ∃ z : ℤ, (D : ℚ) * q = z := by
  have hE : ∀ ℓ : ℕ, ∃ e : ℕ, ℓ ∈ S → c ℓ ≤ (ℓ : ℚ) ^ e := by
    intro ℓ
    by_cases hl : ℓ ∈ S
    · have : (1 : ℚ) < ℓ := by exact_mod_cast (hS ℓ hl).one_lt
      obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (c ℓ) this
      exact ⟨e, fun _ => he.le⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose e he using hE
  refine ⟨∏ ℓ ∈ S, ℓ ^ e ℓ, Finset.prod_pos fun ℓ hl => pow_pos (hS ℓ hl).pos _, ?_⟩
  intro q hq1 hq2
  apply isInt_of_forall_padicNorm_le_one
  intro ℓ hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [padicNorm.mul]
  by_cases hl : ℓ ∈ S
  · have hdvd : ((ℓ ^ e ℓ : ℕ) : ℤ) ∣ ((∏ ℓ ∈ S, ℓ ^ e ℓ : ℕ) : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem (fun ℓ => ℓ ^ e ℓ) hl
    have hn := (padicNorm.dvd_iff_norm_le (p := ℓ)).1 hdvd
    have hn' : padicNorm ℓ ((∏ ℓ ∈ S, ℓ ^ e ℓ : ℕ) : ℚ) ≤ ((ℓ : ℚ) ^ e ℓ)⁻¹ := by
      simpa [_root_.zpow_neg] using hn
    have hpos : (0 : ℚ) < (ℓ : ℚ) ^ e ℓ := pow_pos (by exact_mod_cast hℓ.pos) _
    calc padicNorm ℓ ((∏ ℓ ∈ S, ℓ ^ e ℓ : ℕ) : ℚ) * padicNorm ℓ q
        ≤ ((ℓ : ℚ) ^ e ℓ)⁻¹ * c ℓ :=
          mul_le_mul hn' (hq2 ℓ hl) (padicNorm.nonneg _) (by positivity)
      _ ≤ ((ℓ : ℚ) ^ e ℓ)⁻¹ * (ℓ : ℚ) ^ e ℓ :=
          mul_le_mul_of_nonneg_left (he ℓ hl) (by positivity)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · calc padicNorm ℓ ((∏ ℓ ∈ S, ℓ ^ e ℓ : ℕ) : ℚ) * padicNorm ℓ q ≤ 1 * 1 :=
        mul_le_mul (padicNorm.of_nat _) (hq1 ℓ hℓ hl) (padicNorm.nonneg _) zero_le_one
      _ = 1 := one_mul 1

variable (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- Away from the primes of `det A`, the companion action is invertible over `ℤ_ℓ`: if `A x`
is integral then so is `x`. -/
theorem mem_lattice_of_act_mem_lattice (hℓ : ¬ (ℓ : ℤ) ∣ A.det) (x : Fin n → ℚ_[ℓ])
    (hx : act ℓ A x ∈ lattice ℓ (n := n)) : x ∈ lattice ℓ (n := n) := by
  have hdet : ‖((A.det : ℤ) : ℚ_[ℓ])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    by_contra h
    exact hℓ ((Padic.norm_intCast_lt_one_iff).1 (not_le.1 h))
  have hid : act ℓ A.adjugate (act ℓ A x) = ((A.det : ℤ) : ℚ_[ℓ]) • x := by
    have hm : (A.adjugate.map (Int.castRingHom ℚ_[ℓ])) * (A.map (Int.castRingHom ℚ_[ℓ]))
        = ((A.det : ℤ) : ℚ_[ℓ]) • (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) := by
      set f := Int.castRingHom ℚ_[ℓ]
      have h1 : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
      have h2 : (A.map f).det = f A.det := (RingHom.map_det f A).symm
      rw [h1, Matrix.adjugate_mul, h2]
      simp [f]
    simp only [act, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, hm, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : act ℓ A.adjugate (act ℓ A x) ∈ lattice ℓ (n := n) := act_mem_lattice ℓ _ hx
  rw [hid] at h1
  rw [lattice, mem_closedBall_zero_iff] at h1 ⊢
  rw [norm_smul, hdet, one_mul] at h1
  exact h1

theorem mem_lattice_of_iterate_mem_lattice (hℓ : ¬ (ℓ : ℤ) ∣ A.det) (m : ℕ) :
    ∀ x : Fin n → ℚ_[ℓ], (⇑(act ℓ A))^[m] x ∈ lattice ℓ (n := n) → x ∈ lattice ℓ (n := n) := by
  induction m with
  | zero => intro x hx; exact hx
  | succ m ih =>
    intro x hx
    apply mem_lattice_of_act_mem_lattice ℓ A hℓ
    apply ih
    rwa [← Function.iterate_succ_apply]

/-- The rational companion action. -/
def ratAct : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := (A.map (Int.castRingHom ℚ)).mulVecLin

theorem act_cast (q : Fin n → ℚ) :
    act ℓ A (fun i => ((q i : ℚ) : ℚ_[ℓ])) = fun i => (((ratAct A q) i : ℚ) : ℚ_[ℓ]) := by
  funext i
  simp [act, ratAct, Matrix.mulVec, dotProduct]

theorem act_iterate_cast (m : ℕ) (q : Fin n → ℚ) :
    (⇑(act ℓ A))^[m] (fun i => ((q i : ℚ) : ℚ_[ℓ])) =
      fun i => ((((⇑(ratAct A))^[m] q) i : ℚ) : ℚ_[ℓ]) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, act_cast, ih]

theorem cast_mem_lattice_of_int (z : Fin n → ℤ) :
    (fun i => (((z i : ℤ) : ℚ) : ℚ_[ℓ])) ∈ lattice ℓ (n := n) := by
  rw [lattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa using Padic.norm_int_le_one (p := ℓ) (z i)

/-- **Bounded slab**: rational vectors with some integral companion iterate, bounded real
coordinates and bounded β-primary images at the primes `S` (outside which `det A` is a unit)
form a finite set. -/
theorem finite_bounded_slab (hdet : A.det ≠ 0) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hout : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ¬ (ℓ : ℤ) ∣ A.det) (ρ B : ℝ) :
    Set.Finite {q : Fin n → ℚ |
      (∃ (m : ℕ) (z : Fin n → ℤ), (⇑(ratAct A))^[m] q = fun i => ((z i : ℤ) : ℚ)) ∧
      (∀ i, |(q i : ℝ)| ≤ B) ∧
      ∀ ℓ (hℓ : ℓ ∈ S), haveI : Fact ℓ.Prime := ⟨hS ℓ hℓ⟩;
        ‖mk ℓ A (fun i => ((q i : ℚ) : ℚ_[ℓ]))‖ ≤ ρ} := by
  classical
  -- local constants
  have hC : ∀ ℓ : ℕ, ∃ c : ℚ, ∀ (hℓ : ℓ ∈ S), haveI : Fact ℓ.Prime := ⟨hS ℓ hℓ⟩;
      ∀ (k : ℕ) (x : Fin n → ℚ_[ℓ]), (⇑(act ℓ A))^[k] x ∈ lattice ℓ (n := n) →
        ‖mk ℓ A x‖ ≤ ρ → ‖x‖ ≤ c := by
    intro ℓ
    by_cases hℓ : ℓ ∈ S
    · haveI : Fact ℓ.Prime := ⟨hS ℓ hℓ⟩
      obtain ⟨C, hC⟩ := denominator_bound ℓ A hdet ρ
      obtain ⟨c, hc⟩ := exists_rat_gt C
      exact ⟨c, fun _ k x h1 h2 => (hC k x h1 h2).trans hc.le⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose c hc using hC
  obtain ⟨D, hDpos, hD⟩ := exists_common_denominator S hS c
  -- the finite box of numerators
  obtain ⟨N, hN⟩ := exists_nat_ge ((D : ℝ) * B)
  have hfin : Set.Finite ((fun z : Fin n → ℤ => fun i => ((z i : ℤ) : ℚ) / (D : ℚ)) ''
      Set.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))) :=
    (Set.finite_Icc _ _).image _
  refine hfin.subset ?_
  rintro q ⟨⟨m, z, hz⟩, hB, hloc⟩
  have hDq : ∀ i, ∃ w : ℤ, (D : ℚ) * q i = w := by
    intro i
    apply hD (q i)
    · intro ℓ hℓ hnS
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      have hl : (⇑(act ℓ A))^[m] (fun j => ((q j : ℚ) : ℚ_[ℓ])) ∈ lattice ℓ (n := n) := by
        rw [act_iterate_cast, hz]
        exact cast_mem_lattice_of_int ℓ z
      have hq := mem_lattice_of_iterate_mem_lattice ℓ A (hout ℓ hℓ hnS) m _ hl
      rw [lattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hq
      have := hq i
      rw [Padic.eq_padicNorm] at this
      exact_mod_cast this
    · intro ℓ hℓ
      haveI : Fact ℓ.Prime := ⟨hS ℓ hℓ⟩
      have hl : (⇑(act ℓ A))^[m] (fun j => ((q j : ℚ) : ℚ_[ℓ])) ∈ lattice ℓ (n := n) := by
        rw [act_iterate_cast, hz]
        exact cast_mem_lattice_of_int ℓ z
      have hn := hc ℓ hℓ m _ hl (hloc ℓ hℓ)
      have hi : ‖((q i : ℚ) : ℚ_[ℓ])‖ ≤ ‖(fun j => ((q j : ℚ) : ℚ_[ℓ]))‖ :=
        norm_le_pi_norm (fun j => ((q j : ℚ) : ℚ_[ℓ])) i
      rw [Padic.eq_padicNorm] at hi
      exact_mod_cast hi.trans hn
  choose w hw using hDq
  refine ⟨w, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · have h1 : |(w i : ℝ)| ≤ N := by
      have : (w i : ℝ) = (D : ℝ) * (q i : ℝ) := by exact_mod_cast (hw i).symm
      rw [this, abs_mul, abs_of_pos (by exact_mod_cast hDpos)]
      calc (D : ℝ) * |(q i : ℝ)| ≤ D * B :=
            mul_le_mul_of_nonneg_left (hB i) (by positivity)
        _ ≤ N := hN
    have := (abs_le.1 h1).1
    exact_mod_cast this
  · have h1 : |(w i : ℝ)| ≤ N := by
      have : (w i : ℝ) = (D : ℝ) * (q i : ℝ) := by exact_mod_cast (hw i).symm
      rw [this, abs_mul, abs_of_pos (by exact_mod_cast hDpos)]
      calc (D : ℝ) * |(q i : ℝ)| ≤ D * B :=
            mul_le_mul_of_nonneg_left (hB i) (by positivity)
        _ ≤ N := hN
    have := (abs_le.1 h1).2
    exact_mod_cast this
  · funext i
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    show (w i : ℚ) / (D : ℚ) = q i
    rw [← hw i]
    field_simp

end Foundations.Spectral.BetaPrimary

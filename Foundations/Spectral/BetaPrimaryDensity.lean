import Foundations.Spectral.BetaPrimaryLocal
import Mathlib

/-!
# Joint approximation by integer vectors (CRT + a dense stable part)

Given distinct primes `ℓ i`, a target `v` in a real normed group `V` approximated by every
sublattice `N ℤⁿ` (the stable side), and integral targets `x i` in the local spaces, there is
one integer vector whose stable image is near `v` and whose β-primary image is near
`mk (x i)` at every prime.  The integer vector is built by the Chinese remainder theorem for
the local data and then corrected by a multiple of the modulus, which does not change the local
data to the working precision.
-/

namespace Foundations.Spectral.BetaPrimary

open Filter Topology Function

theorem exists_nat_near (ℓ : ℕ) [Fact ℓ.Prime] (x : ℚ_[ℓ]) (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, ‖x - (a : ℚ_[ℓ])‖ < ε := by
  let x' : ℤ_[ℓ] := ⟨x, hx⟩
  have hx' : (x' : ℚ_[ℓ]) = x := rfl
  obtain ⟨a, ha⟩ := PadicInt.denseRange_natCast.exists_dist_lt x' hε
  refine ⟨a, ?_⟩
  rw [dist_eq_norm, PadicInt.norm_def] at ha
  push_cast at ha
  rw [hx'] at ha
  exact ha

theorem crt_nat {ι : Type*} [Fintype ι] (ℓ : ι → ℕ) (hp : ∀ i, (ℓ i).Prime)
    (hinj : Function.Injective ℓ) (k : ℕ) (a : ι → ℕ) :
    ∃ z : ℕ, ∀ i, ((ℓ i : ℤ) ^ k) ∣ (a i : ℤ) - z := by
  classical
  have hs : ∀ i ∈ (Finset.univ : Finset ι), (ℓ i) ^ k ≠ 0 := fun i _ =>
    pow_ne_zero _ (hp i).ne_zero
  have pp : Set.Pairwise (Finset.univ : Finset ι) (Nat.Coprime on fun i => (ℓ i) ^ k) := by
    intro i _ j _ hij
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hij (hinj h))
  refine ⟨(Nat.chineseRemainderOfFinset a (fun i => (ℓ i) ^ k) Finset.univ hs pp).1, fun i => ?_⟩
  have h := (Nat.chineseRemainderOfFinset a (fun i => (ℓ i) ^ k) Finset.univ hs pp).2 i
    (Finset.mem_univ i)
  have := (Nat.modEq_iff_dvd.1 h)
  simpa using this

/-- Joint approximation. -/
theorem joint_approx {ι : Type*} [Fintype ι] (ℓ : ι → ℕ) [∀ i, Fact (ℓ i).Prime]
    (hinj : Function.Injective ℓ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {V : Type*} [NormedAddCommGroup V] (s : (Fin n → ℤ) →+ V) (P : V → Prop)
    (hP : ∀ a b, P a → P b → P (a - b)) (hsP : ∀ w, P (s w))
    (hs : ∀ N : ℕ, 0 < N → ∀ (v : V), P v → ∀ (ε : ℝ), 0 < ε →
      ∃ w : Fin n → ℤ, (∀ j, (N : ℤ) ∣ w j) ∧ ‖s w - v‖ < ε)
    (v : V) (hv : P v) (x : ∀ i, Fin n → ℚ_[ℓ i]) (hx : ∀ i, ‖x i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Fin n → ℤ, ‖s z - v‖ < ε ∧
      ∀ i, ‖mk (ℓ i) A (fun j => ((z j : ℤ) : ℚ_[ℓ i])) - mk (ℓ i) A (x i)‖ < ε := by
  classical
  have hp : ∀ i, (ℓ i).Prime := fun i => Fact.out
  have hε2 : 0 < ε / 2 := by positivity
  -- a common precision `k`
  have hk : ∀ i, ∃ k : ℕ, ∀ k' ≥ k, ((ℓ i : ℝ) ^ (-(k' : ℤ))) < ε / 2 := by
    intro i
    have h1 : (1 : ℝ) / ℓ i < 1 := by
      rw [div_lt_one (by exact_mod_cast (hp i).pos)]
      exact_mod_cast (hp i).one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε2 h1
    refine ⟨k, fun k' hk' => ?_⟩
    have h2 : ((1 : ℝ) / ℓ i) ^ k' ≤ ((1 : ℝ) / ℓ i) ^ k :=
      pow_le_pow_of_le_one (by positivity) h1.le hk'
    calc ((ℓ i : ℝ) ^ (-(k' : ℤ))) = ((1 : ℝ) / ℓ i) ^ k' := by
          rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow]
      _ < ε / 2 := lt_of_le_of_lt h2 hk
  choose kf hkf using hk
  set k : ℕ := Finset.univ.sup kf with hkdef
  have hkk : ∀ i, ((ℓ i : ℝ) ^ (-(k : ℤ))) < ε / 2 := fun i =>
    hkf i k (Finset.le_sup (Finset.mem_univ i))
  -- integer approximations of the local targets
  have hnat : ∀ i j, ∃ a : ℕ, ‖x i j - (a : ℚ_[ℓ i])‖ < ε / 2 := by
    intro i j
    refine exists_nat_near (ℓ i) (x i j) ?_ hε2
    exact (norm_le_pi_norm (x i) j).trans (hx i)
  choose a ha using hnat
  -- Chinese remainder, coordinatewise
  have hcrt : ∀ j, ∃ z : ℕ, ∀ i, ((ℓ i : ℤ) ^ k) ∣ (a i j : ℤ) - z := fun j =>
    crt_nat ℓ hp hinj k (fun i => a i j)
  choose z hz using hcrt
  have hzloc : ∀ i, ‖(fun j => ((z j : ℕ) : ℚ_[ℓ i])) - x i‖ < ε / 2 := by
    intro i
    rw [pi_norm_lt_iff hε2]
    intro j
    have h1 : ‖((a i j : ℤ) - (z j : ℤ) : ℤ) - (0 : ℚ_[ℓ i])‖ ≤ (ℓ i : ℝ) ^ (-(k : ℤ)) := by
      simpa using (Padic.norm_int_le_pow_iff_dvd _ _).2 (hz j i)
    have h2 : (z j : ℚ_[ℓ i]) - x i j = ((z j : ℚ_[ℓ i]) - (a i j : ℚ_[ℓ i])) +
        ((a i j : ℚ_[ℓ i]) - x i j) := by ring
    show ‖(z j : ℚ_[ℓ i]) - x i j‖ < ε / 2
    rw [h2]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · have : ((z j : ℚ_[ℓ i]) - (a i j : ℚ_[ℓ i])) =
          -(((a i j : ℤ) - (z j : ℤ) : ℤ) : ℚ_[ℓ i]) := by push_cast; ring
      rw [this, norm_neg]
      exact lt_of_le_of_lt (by simpa using h1) (hkk i)
    · rw [norm_sub_rev]; exact ha i j
  -- the stable correction by a multiple of the modulus
  set N : ℕ := ∏ i, (ℓ i) ^ k with hN
  have hNpos : 0 < N := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
  obtain ⟨w, hwN, hws⟩ := hs N hNpos (v - s (fun j => (z j : ℤ))) (hP _ _ hv (hsP _)) ε
    (by positivity)
  refine ⟨fun j => (z j : ℤ) + w j, ?_, fun i => ?_⟩
  · rw [show (fun j => (z j : ℤ) + w j) = (fun j => (z j : ℤ)) + w from rfl, map_add]
    have : s (fun j => (z j : ℤ)) + s w - v = s w - (v - s (fun j => (z j : ℤ))) := by abel
    rw [this]; exact hws
  · have hlin : (fun j => (((z j : ℤ) + w j : ℤ) : ℚ_[ℓ i])) =
        (fun j => ((z j : ℕ) : ℚ_[ℓ i])) + (fun j => ((w j : ℤ) : ℚ_[ℓ i])) := by
      funext j; simp [Pi.add_apply]
    rw [hlin, map_add]
    have h3 : ‖mk (ℓ i) A (fun j => ((w j : ℤ) : ℚ_[ℓ i]))‖ < ε / 2 := by
      refine lt_of_le_of_lt (norm_mk_le _ _ _) ?_
      refine lt_of_le_of_lt ?_ (hkk i)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hd : ((ℓ i : ℤ) ^ k) ∣ w j := by
        refine dvd_trans ?_ (hwN j)
        have : (ℓ i : ℤ) ^ k ∣ (N : ℤ) := by
          rw [hN]; push_cast
          exact Finset.dvd_prod_of_mem (fun i => (ℓ i : ℤ) ^ k) (Finset.mem_univ i)
        exact this
      simpa using (Padic.norm_int_le_pow_iff_dvd _ _).2 hd
    have h4 : ‖mk (ℓ i) A (fun j => ((z j : ℕ) : ℚ_[ℓ i])) - mk (ℓ i) A (x i)‖ < ε / 2 := by
      rw [← map_sub]
      exact lt_of_le_of_lt (norm_mk_le _ _ _) (hzloc i)
    have h5 : mk (ℓ i) A (fun j => ((z j : ℕ) : ℚ_[ℓ i])) + mk (ℓ i) A (fun j => ((w j : ℤ) : ℚ_[ℓ i]))
        - mk (ℓ i) A (x i) =
        (mk (ℓ i) A (fun j => ((z j : ℕ) : ℚ_[ℓ i])) - mk (ℓ i) A (x i)) +
          mk (ℓ i) A (fun j => ((w j : ℤ) : ℚ_[ℓ i])) := by abel
    rw [h5]
    calc _ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h4 h3
      _ = ε := by ring

/-- The image of the integral lattice is a neighbourhood of `0` in the β-primary space. -/
theorem mk_lattice_mem_nhds_zero (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    mk ℓ A '' lattice ℓ (n := n) ∈ 𝓝 (0 : Prim ℓ A) := by
  have hopen : IsOpen (lattice ℓ (n := n)) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hmap : IsOpenMap (mk ℓ A) :=
    (Submodule.isOpenQuotientMap_mkQ (unitPart ℓ A)).isOpenMap
  refine mem_of_superset ((hmap _ hopen).mem_nhds ?_) subset_rfl
  exact ⟨0, by simp [lattice], map_zero _⟩

end Foundations.Spectral.BetaPrimary


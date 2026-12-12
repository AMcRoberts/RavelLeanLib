import Foundations.Spectral.BetaPrimaryFiniteness

/-! Exact matrix-power certificates for absence of local beta-unit directions.
The carrier remains `Prim p A`; passing the check proves its unit part is zero.
Failure of this sufficient check says nothing against the internal law. -/

namespace Foundations.Spectral.BetaPrimary
open Metric Filter Topology
variable {n : ℕ}

def powerDivisible (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (K : ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide ((p : ℤ) ∣ (A^K) i j)

theorem powerDivisible_sound (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (K : ℕ)
    (h : powerDivisible p A K = true) : ∀ i j, (p : ℤ) ∣ (A^K) i j := by
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

theorem act_pow_iterate (p : ℕ) [Fact p.Prime] (A : Matrix (Fin n) (Fin n) ℤ)
    (K : ℕ) (y : Fin n → ℚ_[p]) : act p (A^K) y = (⇑(act p A))^[K] y := by
  induction K with
  | zero => simp [act]
  | succ K ih =>
    change ((A^(K+1)).map (Int.castRingHom ℚ_[p])).mulVec y = _
    rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec]
    change act p A (act p (A^K) y) = _
    rw [ih, Function.iterate_succ_apply']

theorem unitLattice_subset_unitLattice_pow (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ) (K : ℕ) : unitLattice p A ⊆ unitLattice p (A^K) := by
  intro x hx
  refine Set.mem_iInter.mpr fun m => ?_
  obtain ⟨y,hy,he⟩ := Set.mem_iInter.mp hx (K*m)
  refine ⟨y,hy,?_⟩
  have hf : (⇑(act p (A^K))) = (⇑(act p A))^[K] := funext (act_pow_iterate p A K)
  rw [hf, ← Function.iterate_mul]
  exact he

theorem unitPart_eq_bot_of_powerDivisible (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ) (K : ℕ) (h : powerDivisible p A K = true) :
    unitPart p A = ⊥ := by
  have hp0 : (0 : ℝ) ≤ ‖(p : ℚ_[p])‖ := norm_nonneg _
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ hp
  have hA : ∀ i j, ‖(((A^K) i j : ℤ) : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
    intro i j
    obtain ⟨z,hz⟩ := powerDivisible_sound p A K h i j
    rw [hz, Int.cast_mul, norm_mul]
    simpa using mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) z) hp0
  have hb := unitLattice_subset_zero p (A^K) hp0 hp1 hA
  apply le_antisymm _ bot_le
  refine Submodule.span_le.mpr fun x hx => ?_
  have hx0 := hb (unitLattice_subset_unitLattice_pow p A K hx)
  simp only [Set.mem_singleton_iff] at hx0
  simp [hx0]

theorem norm_mk_eq_of_unitPart_bot (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ) (h : unitPart p A = ⊥) (x : Fin n → ℚ_[p]) :
    ‖mk p A x‖ = ‖x‖ := by
  change ‖(QuotientAddGroup.mk x : (Fin n → ℚ_[p]) ⧸ (unitPart p A).toAddSubgroup)‖ = _
  rw [QuotientAddGroup.norm_mk]
  have hs : ((unitPart p A).toAddSubgroup : Set (Fin n → ℚ_[p])) = {0} := by simp [h]
  rw [hs, infDist_singleton]
  simp

theorem norm_sub_le_max_of_unitPart_bot (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ) (h : unitPart p A = ⊥) (x y : Prim p A) :
    ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  have hs : Function.Surjective (mk p A) := (unitPart p A).mkQ_surjective
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  rw [← map_sub, norm_mk_eq_of_unitPart_bot p A h,
    norm_mk_eq_of_unitPart_bot p A h, norm_mk_eq_of_unitPart_bot p A h]
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)

/-- Divisibility of a reduced denominator is an exact nonintegrality test. -/
theorem padicNorm_gt_one_of_den_dvd (p : ℕ) [Fact p.Prime] (x : ℚ)
    (hd : p ∣ x.den) : 1 < padicNorm p x := by
  have hp : p.Prime := Fact.out
  have hcop : ¬ (p : ℤ) ∣ x.num := by
    intro hnum
    have := Nat.eq_one_of_dvd_coprimes x.reduced (Int.natCast_dvd.mp hnum) hd
    exact hp.one_lt.ne' this
  have hn := (padicNorm.int_eq_one_iff _).mpr hcop
  have hdn := (padicNorm.nat_lt_one_iff _).mpr hd
  have hpos : 0 < padicNorm p (x.den : ℚ) := by
    refine lt_of_le_of_ne (padicNorm.nonneg _) fun he => ?_
    have hz := padicNorm.zero_of_padicNorm_eq_zero he.symm
    exact x.den_nz (by exact_mod_cast hz)
  rw [← Rat.num_div_den x, padicNorm.div, hn]
  exact (lt_div_iff₀ hpos).mpr (by simpa using hdn)

def primaryFractionOutside (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (K : ℕ) (q : Fin n → ℚ) : Bool :=
  powerDivisible p A K && (List.finRange n).any fun i => decide (p ∣ (q i).den)

theorem primaryFractionOutside_sound (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ) (K : ℕ) (q : Fin n → ℚ)
    (h : primaryFractionOutside p A K q = true) :
    1 < ‖mk p A (fun i => (q i : ℚ_[p]))‖ := by
  simp only [primaryFractionOutside, Bool.and_eq_true] at h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h.2
  have hn := padicNorm_gt_one_of_den_dvd p (q i) (of_decide_eq_true hi)
  rw [norm_mk_eq_of_unitPart_bot p A (unitPart_eq_bot_of_powerDivisible p A K h.1)]
  have hi' : 1 < ‖(q i : ℚ_[p])‖ := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast hn
  exact hi'.trans_le (norm_le_pi_norm (fun j : Fin n => (q j : ℚ_[p])) i)

end Foundations.Spectral.BetaPrimary

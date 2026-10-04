import Foundations.Spectral.BetaPrimaryLocal

/-!
# Bounded denominators in the β-primary setting

If `x ∈ ℚ_p^n` has `Aᵏ x` integral and its β-primary image has norm at most `ρ`, then
`‖x‖` is bounded by a constant depending only on `ρ`, `A`, `p`, not on `k`.  The unit part
contributes no growth because `A` maps the unit lattice onto itself, and the unit lattice
contains a neighbourhood of zero in its span `W`.
-/

namespace Foundations.Spectral.BetaPrimary

open Metric Filter Topology

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

theorem lattice_smul_mem {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) {x : Fin n → ℚ_[p]}
    (hx : x ∈ lattice p (n := n)) : c • x ∈ lattice p (n := n) := by
  rw [lattice, mem_closedBall_zero_iff] at hx ⊢
  rw [norm_smul]
  calc ‖c‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul hc hx (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem act_iterate_smul (c : ℚ_[p]) (k : ℕ) (x : Fin n → ℚ_[p]) :
    (⇑(act p A))^[k] (c • x) = c • (⇑(act p A))^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

theorem act_iterate_add (k : ℕ) (x y : Fin n → ℚ_[p]) :
    (⇑(act p A))^[k] (x + y) = (⇑(act p A))^[k] x + (⇑(act p A))^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem unitLattice_smul_mem {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) {x : Fin n → ℚ_[p]}
    (hx : x ∈ unitLattice p A) : c • x ∈ unitLattice p A := by
  refine Set.mem_iInter.2 fun k => ?_
  obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.1 hx k
  exact ⟨c • y, lattice_smul_mem p hc hy, act_iterate_smul p A c k y⟩

theorem unitLattice_add_mem {x y : Fin n → ℚ_[p]} (hx : x ∈ unitLattice p A)
    (hy : y ∈ unitLattice p A) : x + y ∈ unitLattice p A := by
  refine Set.mem_iInter.2 fun k => ?_
  obtain ⟨a, ha, rfl⟩ := Set.mem_iInter.1 hx k
  obtain ⟨b, hb, rfl⟩ := Set.mem_iInter.1 hy k
  refine ⟨a + b, ?_, act_iterate_add p A k a b⟩
  rw [lattice, mem_closedBall_zero_iff] at ha hb ⊢
  calc ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b
    _ ≤ 1 := max_le ha hb

/-- The unit lattice is carried onto itself by every iterate of `A`. -/
theorem act_iterate_image_unitLattice (hdet : A.det ≠ 0) (k : ℕ) :
    (⇑(act p A))^[k] '' unitLattice p A = unitLattice p A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Set.image_comp, act_image_unitLattice p A hdet, ih]

/-- Iterates of `A` keep the unit part invariant. -/
theorem act_iterate_mem_unitPart (hdet : A.det ≠ 0) (k : ℕ) {w : Fin n → ℚ_[p]}
    (hw : w ∈ unitPart p A) : (⇑(act p A))^[k] w ∈ unitPart p A := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have : act p A ((⇑(act p A))^[k] w) ∈ (unitPart p A).map (act p A) :=
      Submodule.mem_map_of_mem ih
    rwa [unitPart_map p A hdet] at this

theorem norm_act_le_self (y : Fin n → ℚ_[p]) : ‖act p A y‖ ≤ ‖y‖ := by
  have h := norm_act_le p A (c := 1) zero_le_one
    (fun i j => by simpa using Padic.norm_int_le_one (A i j)) y
  simpa using h

theorem norm_act_iterate_le (k : ℕ) (y : Fin n → ℚ_[p]) : ‖(⇑(act p A))^[k] y‖ ≤ ‖y‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_act_le_self p A _).trans ih

theorem act_iterate_sub (k : ℕ) (x y : Fin n → ℚ_[p]) :
    (⇑(act p A))^[k] (x - y) = (⇑(act p A))^[k] x - (⇑(act p A))^[k] y := by
  have := act_iterate_add p A k (x - y) y
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem unitLattice_sum_smul_mem {m : ℕ} (c : Fin m → ℚ_[p]) (hc : ∀ i, ‖c i‖ ≤ 1)
    (g : Fin m → Fin n → ℚ_[p]) (hg : ∀ i, g i ∈ unitLattice p A) :
    ∑ i, c i • g i ∈ unitLattice p A := by
  classical
  have h0 : (0 : Fin n → ℚ_[p]) ∈ unitLattice p A := zero_mem_unitLattice p A
  have : ∀ s : Finset (Fin m), ∑ i ∈ s, c i • g i ∈ unitLattice p A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact unitLattice_add_mem p A (unitLattice_smul_mem p A (hc a) (hg a)) ih
  exact this _

/-- The unit lattice contains a ball of its span. -/
theorem exists_ball_subset_unitLattice :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ w ∈ unitPart p A, ‖w‖ ≤ r0 → w ∈ unitLattice p A := by
  classical
  obtain ⟨f, hfmem, hfspan, hfli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ_[p] (unitLattice p A)
  generalize hm : Module.finrank ℚ_[p] ↥(Submodule.span ℚ_[p] (unitLattice p A)) = m at f hfmem hfspan hfli
  have hmW : Module.finrank ℚ_[p] (unitPart p A) = m := hm
  by_cases hm0 : m = 0
  · refine ⟨1, one_pos, fun w hw _ => ?_⟩
    have hbot : unitPart p A = ⊥ := Submodule.finrank_eq_zero.1 (hmW.trans hm0)
    rw [hbot, Submodule.mem_bot] at hw
    rw [hw]; exact zero_mem_unitLattice p A
  haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
  let b : Fin m → unitPart p A := fun i => ⟨f i, by
    rw [show unitPart p A = Submodule.span ℚ_[p] (unitLattice p A) from rfl]
    exact Submodule.subset_span (hfmem i)⟩
  have hcomp : (⇑(unitPart p A).subtype ∘ b) = f := rfl
  have hbli : LinearIndependent ℚ_[p] b :=
    LinearIndependent.of_comp (unitPart p A).subtype (by rw [hcomp]; exact hfli)
  let bas : Module.Basis (Fin m) ℚ_[p] (unitPart p A) :=
    basisOfLinearIndependentOfCardEqFinrank hbli (by simp [hmW])
  have hbas : ∀ i, bas i = b i := fun i => by simp [bas]
  -- coordinate functionals are bounded
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : unitPart p A) i, ‖bas.repr w i‖ ≤ C * ‖w‖ := by
    refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap (bas.coord i)‖,
      Finset.sum_nonneg (fun i _ => ContinuousLinearMap.opNorm_nonneg
        (LinearMap.toContinuousLinearMap (bas.coord i))),
      fun w i => ?_⟩
    have h1 := (LinearMap.toContinuousLinearMap (bas.coord i)).le_opNorm w
    have h2 : ‖LinearMap.toContinuousLinearMap (bas.coord i)‖ ≤
        ∑ i, ‖LinearMap.toContinuousLinearMap (bas.coord i)‖ :=
      Finset.single_le_sum (f := fun i => ‖LinearMap.toContinuousLinearMap (bas.coord i)‖)
        (fun i _ => ContinuousLinearMap.opNorm_nonneg
          (LinearMap.toContinuousLinearMap (bas.coord i))) (Finset.mem_univ i)
    calc ‖bas.repr w i‖ = ‖LinearMap.toContinuousLinearMap (bas.coord i) w‖ := by
          simp [Module.Basis.coord_apply]
      _ ≤ ‖LinearMap.toContinuousLinearMap (bas.coord i)‖ * ‖w‖ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  obtain ⟨C, hC0, hC⟩ := hbd
  refine ⟨1 / (C + 1), by positivity, fun w hw hwr => ?_⟩
  let w' : unitPart p A := ⟨w, hw⟩
  have hcoef : ∀ i, ‖bas.repr w' i‖ ≤ 1 := by
    intro i
    have h1 := hC w' i
    have h2 : ‖w'‖ ≤ 1 / (C + 1) := hwr
    calc ‖bas.repr w' i‖ ≤ C * ‖w'‖ := h1
      _ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left h2 hC0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hrepr : w = ∑ i, bas.repr w' i • f i := by
    have := congrArg (fun z : unitPart p A => (z : Fin n → ℚ_[p])) (bas.sum_repr w').symm
    simpa [hbas, b] using this
  rw [hrepr]
  exact unitLattice_sum_smul_mem p A (fun i => bas.repr w' i) hcoef f hfmem

/-- **Bounded denominators.**  If `Aᵏ x` is integral and the β-primary image of `x` has norm
at most `ρ`, then `‖x‖` is bounded by a constant independent of `k` and `x`. -/
theorem denominator_bound (hdet : A.det ≠ 0) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (k : ℕ) (x : Fin n → ℚ_[p]),
      (⇑(act p A))^[k] x ∈ lattice p (n := n) → ‖mk p A x‖ ≤ ρ → ‖x‖ ≤ C := by
  obtain ⟨r0, hr0, hball⟩ := exists_ball_subset_unitLattice p A
  have hinj : Function.Injective (act p A) := act_injective p A hdet
  -- R bounds the unit-part vector `Aᵏ w`
  set R : ℝ := max 1 (max ρ 0 + 1) with hR
  -- a power of `p` with `p^j ≥ R / r0`
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / r0) hp1
  refine ⟨max ((p : ℝ) ^ j) (max ρ 0 + 1), fun k x hxk hxq => ?_⟩
  -- split `x = w + m` with `w` in the unit part and `m` small
  obtain ⟨m, hm, hmn⟩ := Submodule.Quotient.norm_mk_lt (S := unitPart p A) (mk p A x)
    (ε := 1) one_pos
  have hmq : (Submodule.Quotient.mk m : Prim p A) = mk p A x := hm
  have hxw : x - m ∈ unitPart p A := by
    have := (Submodule.Quotient.eq (unitPart p A)).1 hmq.symm
    simpa using this
  have hmle : ‖m‖ ≤ max ρ 0 + 1 := by
    have : ‖mk p A x‖ ≤ max ρ 0 := hxq.trans (le_max_left _ _)
    linarith
  -- `Aᵏ (x - m)` lies in the unit part with controlled norm
  set w := x - m with hw
  have hAw : (⇑(act p A))^[k] w ∈ unitPart p A := act_iterate_mem_unitPart p A hdet k hxw
  have hAm : ‖(⇑(act p A))^[k] m‖ ≤ ‖m‖ := norm_act_iterate_le p A k m
  have hAx : ‖(⇑(act p A))^[k] x‖ ≤ 1 := by
    simpa [lattice] using hxk
  have hyeq : (⇑(act p A))^[k] w = (⇑(act p A))^[k] x - (⇑(act p A))^[k] m :=
    act_iterate_sub p A k x m
  have hy : ‖(⇑(act p A))^[k] w‖ ≤ R := by
    rw [hyeq]
    calc ‖(⇑(act p A))^[k] x - (⇑(act p A))^[k] m‖
        ≤ max ‖(⇑(act p A))^[k] x‖ ‖(⇑(act p A))^[k] m‖ := by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max _ (-(_ : Fin n → ℚ_[p]))
      _ ≤ R := max_le (hAx.trans (le_max_left _ _)) ((hAm.trans hmle).trans
            ((le_max_right _ _)))
  -- rescale into a ball of the unit lattice
  set s : ℚ_[p] := ((p : ℚ_[p]) ^ j)⁻¹ with hs
  have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnorms : ‖s‖ = (p : ℝ) ^ j := by
    rw [hs, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  have hs0 : s ≠ 0 := inv_ne_zero (pow_ne_zero _ hpne)
  have hy' : s⁻¹ • (⇑(act p A))^[k] w ∈ unitLattice p A := by
    apply hball
    · exact Submodule.smul_mem _ _ hAw
    · rw [norm_smul, norm_inv, hnorms]
      have : ‖(⇑(act p A))^[k] w‖ ≤ (p : ℝ) ^ j * r0 := by
        have := hj
        have hRr : R ≤ (p : ℝ) ^ j * r0 := by
          calc R = (R / r0) * r0 := by field_simp
            _ ≤ (p : ℝ) ^ j * r0 := mul_le_mul_of_nonneg_right hj.le hr0.le
        exact hy.trans hRr
      calc ((p : ℝ) ^ j)⁻¹ * ‖(⇑(act p A))^[k] w‖ ≤ ((p : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ j * r0) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = r0 := by field_simp
  -- pull back along `Aᵏ` inside the unit lattice
  obtain ⟨z', hz', hz'e⟩ : ∃ z' ∈ unitLattice p A,
      (⇑(act p A))^[k] z' = s⁻¹ • (⇑(act p A))^[k] w := by
    have := act_iterate_image_unitLattice p A hdet k
    have hmem : s⁻¹ • (⇑(act p A))^[k] w ∈ (⇑(act p A))^[k] '' unitLattice p A := by
      rw [this]; exact hy'
    exact hmem
  have hweq : w = s • z' := by
    apply (hinj.iterate k)
    rw [act_iterate_smul, hz'e, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hz'1 : ‖z'‖ ≤ 1 := by
    have := Set.mem_iInter.1 hz' 0
    obtain ⟨y, hy0, rfl⟩ := this
    simpa [lattice] using hy0
  have hwn : ‖w‖ ≤ (p : ℝ) ^ j := by
    rw [hweq, norm_smul, hnorms]
    calc (p : ℝ) ^ j * ‖z'‖ ≤ (p : ℝ) ^ j * 1 :=
        mul_le_mul_of_nonneg_left hz'1 (by positivity)
      _ = (p : ℝ) ^ j := mul_one _
  have hxeq : x = w + m := by rw [hw]; abel
  rw [hxeq]
  calc ‖w + m‖ ≤ max ‖w‖ ‖m‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max ((p : ℝ) ^ j) (max ρ 0 + 1) := max_le_max hwn hmle

/-- The β-primary action is non-expanding. -/
theorem norm_primAct_le (hdet : A.det ≠ 0) (z : Prim p A) : ‖primAct p A hdet z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt z hε
  have e1 : primAct p A hdet z = mk p A (act p A x) := by rw [← hx]; rfl
  have e2 : ‖(Submodule.Quotient.mk x : Prim p A)‖ = ‖z‖ := by rw [hx]
  rw [e1]
  calc ‖mk p A (act p A x)‖ ≤ ‖act p A x‖ := norm_mk_le p A _
    _ ≤ ‖x‖ := norm_act_le_self p A x
    _ ≤ ‖z‖ + ε := hxn.le

end Foundations.Spectral.BetaPrimary

import Foundations.Substitutions.Dynamics.EigenRow
import Foundations.Substitutions.Dynamics.GhostPrimitive

/-! Uniform removal of the terminal ghost factor and the balance transfer at zero. -/
open Matrix Polynomial
namespace PisotSpec.BalanceRigidity
open Subst PisotSpec SplitSlow SupportGeometry SkewRigidity HeightDerivative WedgeRigidity
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap
variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

private theorem terminal_coeff (sigma : Subst (p+1)) (m : ℕ) (P H : Lau (p+1))
    (v : Fin (p+1) → ℤ) :
    (P * mu sigma m H).coeff v =
      ∑ u ∈ H.coeff.support, H.coeff u * P.coeff (v - (sigma.mat ^ m) *ᵥ u) := by
  classical
  rw [mul_comm, AddMonoidAlgebra.coeff_mul, mu_coeff, Finsupp.sum_mapDomain_index
    (by simp) (by
      intro b m₁ m₂
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> ring), Finsupp.sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.sum, Finset.sum_eq_single (v - (sigma.mat ^ m) *ᵥ u)]
  · rw [if_pos (by abel)]
  · intro b _ ne
    rw [if_neg (fun h => ne (by rw [← h]; abel))]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

private theorem projLau_supp_fixed {n : ℕ} {sigma : Subst n} (Dsp : SplitData sigma)
    {f : Lau n} (ff : Dsp.projLau f = f) {v : Fin n → ℤ} (hv : v ∈ f.coeff.support) :
    Dsp.P *ᵥ v = v := by
  rw [← ff] at hv
  have hmap : (Dsp.projLau f).coeff = Finsupp.mapDomain (fun u => Dsp.P *ᵥ u) f.coeff := rfl
  rw [hmap] at hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  rw [Matrix.mulVec_mulVec, Dsp.idem]

/-- The least gap between two distinct observed lengths on the support of `H`; `1` when the
support carries at most one length. -/
noncomputable def lenGap (ell : Fin (p+1) → ℝ) (H : Lau (p+1)) : ℝ :=
  if h : (H.coeff.support.offDiag.filter
      fun x => observedLength ell x.1 < observedLength ell x.2).Nonempty then
    ((H.coeff.support.offDiag.filter fun x => observedLength ell x.1 < observedLength ell x.2).image
      fun x => observedLength ell x.2 - observedLength ell x.1).min' (h.image _)
  else 1

theorem lenGap_pos (ell : Fin (p+1) → ℝ) (H : Lau (p+1)) : 0 < lenGap ell H := by
  unfold lenGap
  split_ifs with h
  · refine (Finset.lt_min'_iff _ _).mpr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact sub_pos.mpr (Finset.mem_filter.mp hx).2
  · exact one_pos

theorem lenGap_le (ell : Fin (p+1) → ℝ) (H : Lau (p+1)) {v w : Fin (p+1) → ℤ}
    (hv : v ∈ H.coeff.support) (hw : w ∈ H.coeff.support)
    (lt : observedLength ell v < observedLength ell w) :
    lenGap ell H ≤ observedLength ell w - observedLength ell v := by
  have mem : (v, w) ∈ H.coeff.support.offDiag.filter
      fun x => observedLength ell x.1 < observedLength ell x.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv, hw, fun e => lt.ne (congrArg (observedLength ell) e)⟩, lt⟩
  unfold lenGap
  rw [dif_pos ⟨_, mem⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ mem)

/-- The layer sum `∑_{j<i} |H|₁ʲ`. -/
noncomputable def layerSum (H : Lau (p+1)) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, l1Norm H ^ j

theorem layerSum_nonneg (H : Lau (p+1)) (i : ℕ) : 0 ≤ layerSum H i :=
  Finset.sum_nonneg fun j _ => pow_nonneg (l1Norm_nonneg H) j

theorem layerSum_succ (H : Lau (p+1)) (i : ℕ) : layerSum H (i+1) = 1 + l1Norm H * layerSum H i := by
  unfold layerSum
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => pow_succ' _ _

theorem layerSum_mono (H : Lau (p+1)) {i j : ℕ} (h : i ≤ j) : layerSum H i ≤ layerSum H j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun k _ _ => pow_nonneg (l1Norm_nonneg H) k

private theorem erase_abs_le (H : Lau (p+1)) (u : Fin (p+1) → ℤ) :
    ∑ w ∈ H.coeff.support.erase u, |(H.coeff w : ℝ)| ≤ l1Norm H := by
  unfold l1Norm wt
  simp only [mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _

/-- The depth of the terminal layer system of `s` against `H`:
`⌊|topVal s - minLen s| / ((β - 1) lenGap H)⌋ + 1`. -/
noncomputable def termDepth (beta : ℝ) (ell : Fin (p+1) → ℝ) (s : Lau (p+1)) (hs : s ≠ 0)
    (H : Lau (p+1)) : ℕ :=
  ⌊|(topVal (observedLength ell) s hs - minLen ell s hs) / (beta - 1)| / lenGap ell H⌋₊ + 1

/-- The terminal layer constant `∑_{j ≤ termDepth} |H|₁ʲ`. -/
noncomputable def termConst (beta : ℝ) (ell : Fin (p+1) → ℝ) (s : Lau (p+1)) (hs : s ≠ 0)
    (H : Lau (p+1)) : ℝ :=
  layerSum H (termDepth beta ell s hs H + 1)

theorem termConst_pos (beta : ℝ) (ell : Fin (p+1) → ℝ) (s : Lau (p+1)) (hs : s ≠ 0)
    (H : Lau (p+1)) : 0 < termConst beta ell s hs H := by
  unfold termConst
  rw [layerSum_succ]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (l1Norm_nonneg H) (layerSum_nonneg H _))

private theorem termDepth_gt (beta : ℝ) (ell : Fin (p+1) → ℝ) (s : Lau (p+1)) (hs : s ≠ 0)
    (H : Lau (p+1)) :
    |(topVal (observedLength ell) s hs - minLen ell s hs) / (beta - 1)| / lenGap ell H <
      (termDepth beta ell s hs H : ℝ) := by
  unfold termDepth
  push_cast
  exact Nat.lt_floor_add_one _

/-- The terminal monomial of `H` sits `lenGap H` below every other monomial of `H`. -/
private theorem terminal_gap (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {H : Lau (p+1)} (fixH : Dsp.projLau H = H) (hn : H ≠ 0) :
    ∃ u ∈ H.coeff.support,
      ∀ w ∈ H.coeff.support.erase u, observedLength ell u + lenGap ell H ≤ observedLength ell w := by
  classical
  obtain ⟨u, hu, low⟩ := (exists_min_max_ell_of_ne_zero (ell := ell) hn).1
  refine ⟨u, hu, fun w hw => ?_⟩
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
  have lt : observedLength ell u < observedLength ell w :=
    (low w mem).lt_of_ne (fun h => ne (Dsp.ell_inj_on_proj hb nil lengths
      (projLau_supp_fixed Dsp fixH mem) (projLau_supp_fixed Dsp fixH hu) h.symm))
  linarith [lenGap_le ell H hu mem lt]

/-- The translated coefficients form a triangular system of depth `termDepth`, independent of the
inflation level because the gap and the support width scale together: a coefficient bound `M` on
`Pₘ μₘ(H)` gives `M · termConst` on `Pₘ`. -/
theorem remove_terminal_factor (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {s H : Lau (p+1)} (fs : Dsp.projLau s = s) (hs : s ≠ 0)
    (fixH : Dsp.projLau H = H) (hn : H ≠ 0) {M : ℝ}
    (bound : ∀ m v, |((muProd sigma s m * mu sigma m H).coeff v : ℝ)| ≤ M) :
    ∀ m v, |((muProd sigma s m).coeff v : ℝ)| ≤ M * termConst beta ell s hs H := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨u, hu, gap⟩ := terminal_gap hb nil lengths Dsp fixH hn
  set δ := lenGap ell H with hδd
  have hδ : 0 < δ := lenGap_pos ell H
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bound 0 0)
  let S := H.coeff.support.erase u
  have hu1 : 1 ≤ |(H.coeff u : ℝ)| := by
    have nz := Finsupp.mem_support_iff.mp hu
    have : (1:ℤ) ≤ |H.coeff u| := Int.add_one_le_of_lt (abs_pos.mpr nz)
    exact_mod_cast this
  let lo (m : ℕ) := minLen ell s hs * ((beta ^ m - 1) / (beta - 1))
  have layers (i : ℕ) : ∀ m v,
      observedLength ell v < lo m + i * (δ * beta^m) →
      |((muProd sigma s m).coeff v : ℝ)| ≤ M * layerSum H i := by
    induction i with
    | zero =>
      intro m v hv
      simp only [Nat.cast_zero, zero_mul, add_zero] at hv
      obtain ⟨a, _, ha, small⟩ := (muProd_exists_min_max expands nil lengths Dsp fs hs m).1
      have out : v ∉ (muProd sigma s m).coeff.support :=
        fun mem => hv.not_ge (by unfold lo; rw [← ha]; exact small v mem)
      simp [layerSum, Finsupp.notMem_support_iff.mp out]
    | succ i ih =>
      have step : M + ∑ w ∈ S, |(H.coeff w : ℝ)| * (M * layerSum H i) ≤ M * layerSum H (i+1) := by
        rw [← Finset.sum_mul, layerSum_succ, mul_add, mul_one]
        have le := mul_le_mul_of_nonneg_right (erase_abs_le H u) (mul_nonneg M0 (layerSum_nonneg H i))
        have e : M * (l1Norm H * layerSum H i) = l1Norm H * (M * layerSum H i) := by ring
        rw [e]
        linarith
      intro m v hv
      let P := muProd sigma s m
      let x := v + (sigma.mat ^ m) *ᵥ u
      have conv := terminal_coeff sigma m P H x
      rw [← Finset.add_sum_erase _ _ hu, show x - (sigma.mat ^ m) *ᵥ u = v by unfold x; abel] at conv
      have eq := congrArg (Int.cast : ℤ → ℝ) conv
      push_cast at eq
      have e := eq_sub_of_add_eq eq.symm
      refine (le_mul_of_one_le_left (abs_nonneg ((P.coeff v : ℝ))) hu1).trans ?_
      rw [← abs_mul, e]
      refine (abs_sub _ _).trans (le_trans (add_le_add (bound m x) ?_) step)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply ih
      unfold x
      rw [obsLen_sub, obsLen_add, ell_pow_hom lengths, ell_pow_hom lengths]
      push_cast at hv
      linarith [mul_le_mul_of_nonneg_left (gap w hw) (pow_pos hb m).le]
  let W := (topVal (observedLength ell) s hs - minLen ell s hs) / (beta - 1)
  have hi : |W| / δ < (termDepth beta ell s hs H : ℝ) := termDepth_gt beta ell s hs H
  intro m v
  by_cases mem : v ∈ (muProd sigma s m).coeff.support
  · obtain ⟨b, _, he, large⟩ := (muProd_exists_min_max expands nil lengths Dsp fs hs m).2
    refine (layers (termDepth beta ell s hs H) m v ?_).trans
      (mul_le_mul_of_nonneg_left (layerSum_mono H (Nat.le_succ _)) M0)
    refine (large v mem).trans_lt ?_
    rw [he, ← sub_lt_iff_lt_add']
    have hw : topVal (observedLength ell) s hs * ((beta ^ m - 1) / (beta - 1)) - lo m =
        W * (beta^m - 1) := by unfold W lo; ring
    rw [hw, ← mul_assoc]
    have le := one_le_pow₀ expands.le (n := m)
    exact (mul_le_mul_of_nonneg_right (le_abs_self W) (sub_nonneg.mpr le)).trans_lt
      ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (abs_nonneg W)).trans_lt
        (mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hi) (pow_pos hb m)))
  · rw [Finsupp.notMem_support_iff.mp mem, Int.cast_zero, abs_zero]
    exact mul_nonneg M0 (termConst_pos beta ell s hs H).le

theorem trap_coeff_bound (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m v, |((muProd sigma D.s m).coeff v : ℝ)| ≤ C := by
  obtain ⟨_, H, M₀, _, _, _, _, fixH, augH, bdH, _⟩ :=
    ghost_cycle_band hp pisot lengths Dsp hpq hq0 D
  have b := remove_terminal_factor pisot.2.1 (ghostsDie_of_pisot pisot lengths) lengths Dsp
    D.fs D.hs fixH (fun h => augH (by rw [h, map_zero])) bdH
  have M0 : 0 ≤ M₀ := (abs_nonneg _).trans (bdH 0 0)
  have T0 := termConst_pos beta ell D.s D.hs H
  exact ⟨M₀ * termConst beta ell D.s D.hs H + 1, by positivity, fun m v => (b m v).trans (by linarith)⟩

private theorem corr_bound {P : Lau (p+1)} {C : ℝ}
    (hc : ∀ v, |(P.coeff v : ℝ)| ≤ C) (v : Fin (p+1) → ℤ) :
    |((normSqLau P).coeff v : ℝ)| ≤ P.coeff.support.card * C^2 := by
  classical
  have e : (normSqLau P).coeff v =
      ∑ u ∈ P.coeff.support, P.coeff u * P.coeff (-(v-u)) := by
    rw [normSqLau, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finsupp.sum, Finset.sum_eq_single (v-u)]
    · rw [if_pos (by abel), coeff_conjLau]
    · intro b _ ne
      rw [if_neg (fun h => ne (by rw [← h]; abel))]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  rw [e, Int.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Int.cast_mul, abs_mul, sq]
  exact mul_le_mul (hc _) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hc 0))

/-- A bounded normalized orbit with a uniformly positive coordinate forces
the normalizing factor to be an eigenvalue, even for a signed matrix. -/
theorem balance_root {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ)
    (v : ℕ → ι → ℝ) (i : ι) (step : ∀ m, T *ᵥ v m = v (m+1))
    (hb : 0 < beta) {c C : ℝ} (hc : 0 < c)
    (low : ∀ m, c * beta^m ≤ v m i) (high : ∀ m a, |v m a| ≤ C * beta^m) :
    (beta • (1 : Matrix ι ι ℝ) - T).det = 0 := by
  classical
  let R := beta • (1 : Matrix ι ι ℝ) - T
  by_contra hn
  have inv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hn)
  let b := fun m => (R⁻¹ *ᵥ v m) i
  let K := ∑ a, |R⁻¹ i a| * C
  have bd (m : ℕ) : |b m| ≤ K * beta^m := by
    unfold b K
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (high m a) (abs_nonneg _)
  have recu (m : ℕ) : beta * b m - b (m+1) = v m i := by
    have e : R⁻¹ *ᵥ (R *ᵥ v m) = v m := by
      rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
    have e' : R *ᵥ v m = beta • v m - v (m+1) := by
      rw [show R = beta • (1 : Matrix ι ι ℝ) - T from rfl,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, step]
    rw [e', Matrix.mulVec_sub, Matrix.mulVec_smul] at e
    exact congrFun e i
  have decay (m : ℕ) : beta * b m ≤ (beta * b 0 - m * c) * beta^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      have h := (low m).trans_eq (recu m).symm
      linear_combination mul_le_mul_of_nonneg_left h hb.le + mul_le_mul_of_nonneg_left ih hb.le
  obtain ⟨m, hm⟩ := exists_nat_gt ((beta * b 0 + beta * K) / c)
  have h := (div_lt_iff₀ hc).mp hm
  have lt := mul_lt_mul_of_pos_right h (pow_pos hb m)
  exact lt_irrefl (0:ℝ) (by linear_combination decay m + mul_le_mul_of_nonneg_left (abs_le.mp (bd m)).1 hb.le + lt)

/-- Every exact balance box, including the box enlarged for any finite set
of terminal tests, must contain the Pisot root in its spectrum. -/
theorem trap_balance_spectrum (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q)
    (B : Finset (Fin (p+1) → ℤ)) (h0 : (0 : Fin (p+1) → ℤ) ∈ B)
    (T : Matrix B B ℤ)
    (exactT : ∀ (m : ℕ) (w : B),
      (normSqLau (muProd sigma D.s m)).coeff ((sigma.mat ^ m) *ᵥ w.1) = (T ^ m) w ⟨0, h0⟩) :
    (beta • (1 : Matrix B B ℝ) - T.map (Int.castRingHom ℝ)).det = 0 ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ,
      c * beta^m ≤ l2Sq (muProd sigma D.s m) ∧
      l2Sq (muProd sigma D.s m) ≤ C * beta^m := by
  obtain ⟨M, _, coeff⟩ := trap_coeff_bound hp pisot lengths Dsp hpq hq0 D
  obtain ⟨U, _, tube⟩ := card_support_muProd_le pisot lengths D.s
  obtain ⟨c, hc, low⟩ := all_p_s_l2_lower_bound hp pisot lengths Dsp hpq hq0 D
  let z : B := ⟨0, h0⟩
  let v := fun (m : ℕ) (a : B) => ((T^m) a z : ℝ)
  have step (m : ℕ) : T.map (Int.castRingHom ℝ) *ᵥ v m = v (m+1) := by
    funext a
    simp [v, pow_succ' T, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have zero (m : ℕ) : v m z = l2Sq (muProd sigma D.s m) := by
    unfold v z
    rw [← exactT, Matrix.mulVec_zero, normSqLau_coeff_zero]
  have high (m : ℕ) (a : B) : |v m a| ≤ (U*M^2) * beta^m := by
    unfold v z
    rw [← exactT]
    refine (corr_bound (coeff m) _).trans ?_
    rw [mul_right_comm U]
    exact mul_le_mul_of_nonneg_right (tube m) (sq_nonneg _)
  refine ⟨balance_root _ v z step (zero_lt_one.trans pisot.2.1) hc
    (fun m => (low m).trans_eq (zero m).symm) high, c, U*M^2, hc, fun m => ⟨low m, ?_⟩⟩
  rw [← zero]
  exact (le_abs_self _).trans (high m z)


/-- A rational combination of the first p shifts of a sequence comparable
to β^m cannot have a bounded normalized partial sum unless it is trivial. -/
theorem shift_rigidity {q : ℤ[X]} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (E : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (bounds : ∀ m : ℕ, c * beta^m ≤ E m ∧ E m ≤ C * beta^m)
    (w : Fin p → ℚ) (K : ℝ)
    (small : ∀ n, |∑ m ∈ Finset.range n,
      (∑ i : Fin p, (w i : ℝ) * E (m+i.val)) / beta^m| ≤ K) : w = 0 := by
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨qm, qd, qi, qb⟩ := pisot_q_data pisot hpq hq0
  apply (realVal_eq_zero_iff q qm qd qi beta qb w).mp
  let u (m : ℕ) := E m / beta^m
  let S (n : ℕ) := ∑ m ∈ Finset.range n, u m
  have hu (m : ℕ) : c ≤ u m ∧ u m ≤ C :=
    ⟨(le_div_iff₀ (pow_pos hb m)).mpr (bounds m).1,
      (div_le_iff₀ (pow_pos hb m)).mpr (bounds m).2⟩
  have seg (n i : ℕ) : |∑ m ∈ Finset.range i, u (n+m)| ≤ i * C := by
    have he : (i : ℝ)*C = ∑ _m ∈ Finset.range i, C := by simp
    rw [he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ =>
      (abs_of_pos (hc.trans_le (hu _).1)).le.trans (hu _).2)
  have edge (n i : ℕ) : |S n - ∑ m ∈ Finset.range n, u (m+i)| ≤ i*C + i*C := by
    have h : S n + ∑ m ∈ Finset.range i, u (n+m) =
        S i + ∑ m ∈ Finset.range n, u (m+i) := by
      unfold S
      rw [← Finset.sum_range_add]
      simpa only [Nat.add_comm i n, Nat.add_comm i] using Finset.sum_range_add u i n
    rw [show S n - ∑ m ∈ Finset.range n, u (m+i) =
        (∑ m ∈ Finset.range i, u (0+m)) - ∑ m ∈ Finset.range i, u (n+m) by
          simp only [zero_add]; unfold S at *; linarith]
    exact (abs_sub _ _).trans (add_le_add (seg 0 i) (seg n i))
  let a (i : Fin p) := (w i : ℝ) * beta^i.val
  let B := ∑ i : Fin p, |a i| * (i.val*C + i.val*C)
  have bd (n : ℕ) : |realVal w beta * S n| ≤ B + K := by
    let R := ∑ i : Fin p, a i * ∑ m ∈ Finset.range n, u (m+i.val)
    have hR : |R| ≤ K := by
      unfold R
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl fun m _ => ?_))) (small n)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold a u
      rw [pow_add]
      field_simp
    have diff : |realVal w beta * S n - R| ≤ B := by
      change |(∑ i, a i) * S n - R| ≤ B
      unfold R B
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (edge n i.val) (abs_nonneg _)
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp diff, abs_le.mp hR]))
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((B+K) / (|realVal w beta| * c))
  have h := (div_lt_iff₀ (mul_pos (abs_pos.mpr ne) hc)).mp hn
  have low : (n : ℝ) * c ≤ S n := by
    simpa using (Finset.sum_le_sum (s := Finset.range n) fun m _ => (hu m).1)
  have high := bd n
  rw [abs_mul] at high
  exact lt_irrefl (0:ℝ) (by linear_combination h + mul_le_mul_of_nonneg_left (low.trans (le_abs_self _)) (abs_nonneg (realVal w beta)) + high)

open ChainArity ChainSpeed

/-- No nonzero rational combination of the first p balance observations vanishes identically,
and the slow class completes the trap chain to a nonzero projected volume. -/
theorem balance_arity_separation {d : ℕ} {σ : Subst (d+1+1)} {ℓ : Fin (d+1+1) → ℝ}
    (hp : 2 ≤ d+1) (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (Dsp : SplitData σ) {q : ℤ[X]}
    (hpq : σ.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData σ beta ℓ Dsp q) :
    ∃ (B : Finset (Fin (d+1+1) → ℤ)) (h0 : (0 : Fin (d+1+1) → ℤ) ∈ B)
      (T : Matrix B B ℤ),
      (∀ a b : B, T a b = (normSqLau D.s).coeff (σ.mat *ᵥ a.1 - b.1)) ∧
      (∀ m : ℕ, ((T^m) ⟨0,h0⟩ ⟨0,h0⟩ : ℝ) = l2Sq (muProd σ D.s m)) ∧
      (beta • (1 : Matrix B B ℝ) - T.map (Int.castRingHom ℝ)).det = 0 ∧
      (∃ Y : Fin d → Fin (d+1+1) → Lau (d+1+1),
        (∀ a, bd (Y a) = 0) ∧ (∀ a, Slow σ ℓ (Y a)) ∧
        Dsp.projLau (closedVol (snocChain Y D.Z_trap)) ≠ 0) ∧
      ∀ w : Fin (d+1) → ℚ,
        (∀ m : ℕ, ∑ i, (w i : ℝ) * ((T^(m+i.val)) ⟨0,h0⟩ ⟨0,h0⟩ : ℝ) = 0) → w = 0 := by
  obtain ⟨B,h0,_,T,entries,exactT,_⟩ := exists_balance_transfer_matrix pisot lengths D.s ∅
  obtain ⟨root,c,C,hc,bounds⟩ := trap_balance_spectrum hp pisot lengths Dsp hpq hq0 D B h0 T exactT
  let z : B := ⟨0,h0⟩
  have energy (m : ℕ) : ((T^m) z z : ℝ) = l2Sq (muProd σ D.s m) := by
    unfold z
    rw [← exactT, Matrix.mulVec_zero, normSqLau_coeff_zero]
  refine ⟨B,h0,T,entries,energy,root,exists_slow_class pisot lengths Dsp hpq hq0 D,
    fun w h => ?_⟩
  have zero (m : ℕ) : ∑ i : Fin (d+1), (w i : ℝ) * l2Sq (muProd σ D.s (m+i.val)) = 0 := by
    simpa only [← energy] using h m
  exact shift_rigidity pisot hpq hq0 _ hc bounds w 0 fun n => by simp [zero]

private theorem sum_shift_le (P : Lau (p+1)) (s : Finset (Fin (p+1) → ℤ)) (z : Fin (p+1) → ℤ) :
    ∑ v ∈ s, |(P.coeff (v+z) : ℝ)| ≤ l1Norm P := by
  classical
  let V := s.image (fun v => v+z)
  have he : ∑ v ∈ s, |(P.coeff (v+z) : ℝ)| = ∑ v ∈ V, |(P.coeff v : ℝ)| := by
    unfold V
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  rw [he, l1Norm, wt_eq _ _ (V ∪ P.coeff.support) Finset.subset_union_right]
  simp only [mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => abs_nonneg _)

/-- Uniform inverse estimate on the inflation strip, in the sum norm:
`|Pₘ|₁ ≤ termConst · |Pₘ μₘ(H)|₁` at every level `m`. -/
theorem terminal_l1 (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {s H : Lau (p+1)} (fs : Dsp.projLau s = s) (hs : s ≠ 0)
    (fixH : Dsp.projLau H = H) (hn : H ≠ 0) :
    ∀ m, l1Norm (muProd sigma s m) ≤
      termConst beta ell s hs H * l1Norm (muProd sigma s m * mu sigma m H) := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨u, hu, gap⟩ := terminal_gap hb nil lengths Dsp fixH hn
  set δ := lenGap ell H with hδd
  have hδ : 0 < δ := lenGap_pos ell H
  let S := H.coeff.support.erase u
  have hu1 : 1 ≤ |(H.coeff u : ℝ)| := by
    have nz := Finsupp.mem_support_iff.mp hu
    have : (1:ℤ) ≤ |H.coeff u| := Int.add_one_le_of_lt (abs_pos.mpr nz)
    exact_mod_cast this
  let lo (m : ℕ) := minLen ell s hs * ((beta ^ m - 1) / (beta - 1))
  have layers (i : ℕ) : ∀ m (V : Finset (Fin (p+1) → ℤ)) z,
      (∀ v ∈ V, observedLength ell (v+z) < lo m + i * (δ * beta^m)) →
      ∑ v ∈ V, |((muProd sigma s m).coeff (v+z) : ℝ)| ≤
        layerSum H (i+1) * l1Norm (muProd sigma s m * mu sigma m H) := by
    induction i with
    | zero =>
      intro m V z hv
      obtain ⟨a, _, ha, small⟩ := (muProd_exists_min_max expands nil lengths Dsp fs hs m).1
      refine le_trans (le_of_eq (Finset.sum_eq_zero ?_))
        (mul_nonneg (layerSum_nonneg H _) (l1Norm_nonneg _))
      intro v h
      have out : v+z ∉ (muProd sigma s m).coeff.support := by
        intro mem
        have lt := hv v h
        simp only [Nat.cast_zero, zero_mul, add_zero] at lt
        exact lt.not_ge (by unfold lo; rw [← ha]; exact small _ mem)
      simp [Finsupp.notMem_support_iff.mp out]
    | succ i ih =>
      have step : 1 + ∑ w ∈ S, |(H.coeff w : ℝ)| * layerSum H (i+1) ≤ layerSum H (i+1+1) := by
        rw [layerSum_succ H (i+1), ← Finset.sum_mul]
        exact (add_le_add_iff_left 1).mpr
          (mul_le_mul_of_nonneg_right (erase_abs_le H u) (layerSum_nonneg _ _))
      intro m V z hv
      let P := muProd sigma s m
      let x := z + (sigma.mat ^ m) *ᵥ u
      let G := P * mu sigma m H
      have point (v : Fin (p+1) → ℤ) : |(P.coeff (v+z) : ℝ)| ≤
          |(G.coeff (v+x) : ℝ)| + ∑ w ∈ S,
            |(H.coeff w : ℝ)| * |(P.coeff (v+(x - (sigma.mat ^ m) *ᵥ w)) : ℝ)| := by
        have conv := terminal_coeff sigma m P H (v+x)
        rw [← Finset.add_sum_erase _ _ hu, show v+x - (sigma.mat ^ m) *ᵥ u = v+z by unfold x; abel] at conv
        have eq := congrArg (Int.cast : ℤ → ℝ) conv
        push_cast at eq
        refine (le_mul_of_one_le_left (abs_nonneg _) hu1).trans ?_
        rw [← abs_mul, eq_sub_of_add_eq eq.symm]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        rw [abs_mul, add_sub_assoc]
      refine (Finset.sum_le_sum (s := V) (fun v _ => point v)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right step (l1Norm_nonneg _))
      rw [Finset.sum_add_distrib, add_mul, one_mul, Finset.sum_mul, Finset.sum_comm (s := V)]
      refine add_le_add (sum_shift_le G V x) (Finset.sum_le_sum fun w hw => ?_)
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (ih m V _ ?_) (abs_nonneg _)
      intro v h
      have lt := hv v h
      unfold x
      rw [← add_sub_assoc, ← add_assoc, obsLen_sub, obsLen_add, ell_pow_hom lengths, ell_pow_hom lengths]
      push_cast at lt
      linarith [mul_le_mul_of_nonneg_left (gap w hw) (pow_pos hb m).le]
  let W := (topVal (observedLength ell) s hs - minLen ell s hs) / (beta - 1)
  have hi : |W| / δ < (termDepth beta ell s hs H : ℝ) := termDepth_gt beta ell s hs H
  intro m
  have aux := layers (termDepth beta ell s hs H) m (muProd sigma s m).coeff.support 0
  simp only [add_zero] at aux
  unfold termConst
  simp only [l1Norm, wt, mul_one] at aux ⊢
  apply aux
  intro v mem
  obtain ⟨b, _, he, large⟩ := (muProd_exists_min_max expands nil lengths Dsp fs hs m).2
  refine (large v mem).trans_lt ?_
  rw [he, ← sub_lt_iff_lt_add']
  have hw : topVal (observedLength ell) s hs * ((beta ^ m - 1) / (beta - 1)) - lo m =
      W * (beta^m - 1) := by unfold W lo; ring
  rw [hw, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self W) (sub_nonneg.mpr (one_le_pow₀ expands.le))).trans_lt
    ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (abs_nonneg W)).trans_lt
      (mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hi) (pow_pos hb m)))

/-- The actual terminal ghost observation has full energy growth and
admits no nonzero rational relation among its first p shifts. -/
theorem ghost_balance_arity (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) :
    ∃ H : Lau (p+1), Dsp.projLau H = H ∧ aug H ≠ 0 ∧
    ∃ (B : Finset (Fin (p+1) → ℤ)) (h0 : (0 : Fin (p+1) → ℤ) ∈ B)
      (T : Matrix B B ℤ),
      (∀ a b : B, T a b = (normSqLau D.s).coeff (sigma.mat *ᵥ a.1 - b.1)) ∧
      (beta • (1 : Matrix B B ℝ) - T.map (Int.castRingHom ℝ)).det = 0 ∧
      let E := fun m => ∑ a : B, ((normSqLau H).coeff a.1 : ℝ) * ((T^m) a ⟨0,h0⟩ : ℝ)
      (∀ m : ℕ, E m = l2Sq (muProd sigma D.s m * mu sigma m H)) ∧
      (∃ C : ℝ, ∀ m : ℕ, (termConst beta ell D.s D.hs H)⁻¹ * beta^m ≤ E m ∧ E m ≤ C * beta^m) ∧
      ∀ w : Fin p → ℚ, (∀ m : ℕ, ∑ i, (w i : ℝ) * E (m+i.val) = 0) → w = 0 := by
  obtain ⟨_,H,_,_,C,_,_,fixH,augH,_,_,high,_⟩ := ghost_cycle_band hp pisot lengths Dsp hpq hq0 D
  have Hne : H ≠ 0 := fun e => augH (by rw [e, map_zero])
  have inv := terminal_l1 pisot.2.1 (ghostsDie_of_pisot pisot lengths)
    lengths Dsp D.fs D.hs fixH Hne
  have hR := termConst_pos beta ell D.s D.hs H
  set R := termConst beta ell D.s D.hs H with hRd
  obtain ⟨B,h0,_,T,entries,exactT,obs⟩ := exists_balance_transfer_matrix pisot lengths D.s
    (normSqLau H).coeff.support
  have root := (trap_balance_spectrum hp pisot lengths Dsp hpq hq0 D B h0 T exactT).1
  refine ⟨H,fixH,augH,B,h0,T,entries,root,?_⟩
  intro E
  have eq (m : ℕ) : E m = l2Sq (muProd sigma D.s m * mu sigma m H) :=
    (obs H (Finset.Subset.refl _) m).symm
  have bounds (m : ℕ) : R⁻¹ * beta^m ≤ E m ∧ E m ≤ C * beta^m := by
    rw [eq]
    refine ⟨?_,high m⟩
    have le : ∀ f : Lau (p+1), l1Norm f ≤ l2Sq f := by
      intro f
      unfold l1Norm wt l2Sq
      refine Finset.sum_le_sum fun v hv => ?_
      have h : (1:ℤ) ≤ |f.coeff v| :=
        Int.add_one_le_of_lt (abs_pos.mpr (Finsupp.mem_support_iff.mp hv))
      have h' : 1 ≤ |(f.coeff v : ℝ)| := by exact_mod_cast h
      rw [mul_one, ← sq_abs]
      linear_combination mul_le_mul_of_nonneg_left h' (abs_nonneg _)
    rw [inv_mul_le_iff₀ hR]
    exact (all_p_s_l1_lower_bound hp pisot lengths Dsp hpq hq0 D m).trans
      ((inv m).trans (mul_le_mul_of_nonneg_left (le _) hR.le))
  refine ⟨eq,⟨C,bounds⟩,fun w zero => ?_⟩
  exact shift_rigidity pisot hpq hq0 E (inv_pos.mpr hR) bounds w 0 fun n => by simp [zero]

/-- **Exact detection.** A projected row obeying the eigen-row law that sees a closed chain makes
it non-slow. -/
theorem projected_detected_notSlow (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q) (Y : Fin (p+1) → Lau (p+1))
    {η : Fin (p+1) → Lau (p+1)} {γ : Lau (p+1)}
    (fixη : ∀ a, Dsp.projLau (η a) = η a)
    (eig : (η - γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b)))
    (closed : bd Y = 0) (hn : η ⬝ᵥ Dsp.projChain Y ≠ 0) : ¬ Slow sigma ell Y := fun slow =>
  hn (EigenRow.eig_row_kills_slow hp pisot lengths Dsp hpq hq0 D fixη eig Y closed slow)

/-- Detection in the single remaining row makes a closed chain non-slow. -/
theorem detected_notSlow {Dsp : SplitData sigma} {q : ℤ[X]}
    (D : AllPTrapData sigma beta ell Dsp q) (Y : Fin (p+1) → Lau (p+1))
    (closed : bd Y = 0) (live : trapRow D Y ≠ 0) : ¬ Slow sigma ell Y := fun slow =>
  live (congrFun (D.kills_slow Y closed slow) D.a₀)

-- The Cramer argument of `all_slow_of_det_ne_zero`: only the last column may be non-slow,
-- and its cofactor dies after projection.
open ExposedPairExclusion
private theorem cofactor_slow {d : ℕ} {σ : Subst (d+1+1)} {ℓ : Fin (d+1+1) → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly beta) (lengths : σ.LengthVec beta ℓ)
    (Dsp : SplitData σ)
    (U : Fin d → Fin (d+1+1) → Lau (d+1+1)) (Y Z : Fin (d+1+1) → Lau (d+1+1))
    (cu : ∀ j, bd (U j) = 0) (slow : ∀ j, Slow σ ℓ (U j))
    (cy : bd Y = 0) (hZ : bd Z = 0)
    (vol : Dsp.projLau (closedVol (snocChain U Y)) ≠ 0)
    (dead : Dsp.projLau (closedVol (snocChain U Z)) = 0) : Slow σ ℓ Z := by
  classical
  let X := snocChain U Y
  have closed : ∀ j, bd (X j) = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [X,cu,cy]
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghosts_die pisot lengths
  let K := d+1+1
  let A : Matrix (Fin (d+1)) (Fin (d+1)) (Lau ((d+1) + 1)) := Matrix.of fun i j => X j i.succ
  let w : Lau ((d+1) + 1) := mon (Pi.single 0 1) - 1
  let b : Fin (d+1) → Lau ((d+1) + 1) := fun i => Z i.succ
  let c : Fin (d+1) → Lau ((d+1) + 1) := A.cramer b
  have cram : A *ᵥ c = A.det • b := A.mulVec_cramer b
  have rows (i : Fin (d+1)) : A.det * Z i.succ = ∑ j, c j * X j i.succ := by
    have := congrFun cram i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have first : w * (A.det * Z 0) = w * ∑ j, c j * X j 0 := by
    have h₁ : bd (A.det • Z - ∑ j, c j • X j) = 0 := by
      rw [bd_sub, bd_smul, hZ, mul_zero, bd_sum, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [bd_smul, closed, mul_zero]
    unfold bd at h₁
    rw [Fin.sum_univ_succ] at h₁
    have z : ∑ i : Fin (d+1), (mon (Pi.single i.succ 1) - 1) * (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [rows, sub_self]
      rw [this, mul_zero]
    rw [z, add_zero] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h₁
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact h₁)
  have eq : (w * A.det) • Z = ∑ j, (w * c j) • X j := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    refine Fin.cases ?_ ?_ a
    · rw [mul_assoc, first, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro i
      rw [mul_assoc, rows, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have detK : mu σ K A.det ≠ 0 := fun e =>
    vol (projLau_eq_zero_of_mu_eq_zero hb (ghostsDie_of_pisot pisot lengths) lengths Dsp e)
  have hwK : mu σ K w ≠ 0 := by
    intro z
    have e := congrArg (ev (observedLength ℓ)) z
    rw [ev_zero, show w = mon (Pi.single 0 1) - 1 from rfl, map_sub, map_one, mu_mon,
      ev_sub, ev_mon, ← mon_zero, ev_mon, obs_zero, sub_zero, ell_pow_hom lengths, obs_single] at e
    exact (mul_pos (pow_pos hb K) (lengths.1 0)).ne' e
  have hprodK : mu σ K (w * A.det) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hwK detK
  refine Slow.of_smul lengths hb nil hprodK ?_
  rw [eq]
  refine Slow.sum lengths hb.le _ _ fun j _ => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have last : c (Fin.last d) = closedVol (snocChain U Z) := by
      unfold c closedVol
      rw [Matrix.cramer_apply]
      congr 1
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [A,X,b]
    have kill : mu σ K (c (Fin.last d)) = 0 := by
      rw [last]
      have hP : σ.mat ^ K * Dsp.P = σ.mat ^ K := by
        have e := Dsp.ghost
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at e
        exact e.symm
      rw [← Dsp.mu_projLau hP, dead, map_zero]
    apply Slow.of_infl lengths hb K
    rw [infl_smul,map_mul,kill,mul_zero,zero_smul]
    exact slow_zero
  · simpa only [show X (Fin.castSucc i) = U i by unfold X; simp [snocChain]] using
      (slow i).smul lengths hb.le (w * c (Fin.castSucc i))

/-- **Exact balance dichotomy.** A closed chain is slow exactly when the trap row vanishes on it. -/
theorem balance_dichotomy {d : ℕ} {σ : Subst (d+1+1)} {ℓ : Fin (d+1+1) → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (Dsp : SplitData σ) {q : ℤ[X]}
    (hpq : σ.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData σ beta ℓ Dsp q) :
    ∀ Z, bd Z = 0 →
      (trapRow D Z = 0 ∧ Slow σ ℓ Z) ∨ (trapRow D Z ≠ 0 ∧ ¬ Slow σ ℓ Z) := by
  obtain ⟨U,cu,sl,vol⟩ := exists_slow_class pisot lengths Dsp hpq hq0 D
  intro Z cz
  by_cases h : trapRow D Z = 0
  · left
    refine ⟨h,cofactor_slow pisot lengths Dsp U D.Z_trap Z cu sl D.Z_trap_bd cz vol ?_⟩
    have exch := trap_row_exchange (zero_lt_one.trans pisot.2.1) lengths D U cu sl cz D.Z_trap_bd
    rw [h, zero_mul] at exch
    exact (mul_eq_zero.mp exch.symm).resolve_left D.detects_trap
  · exact Or.inr ⟨h, detected_notSlow D Z cz h⟩

/-- A closed chain is slow if and only if the trap row vanishes on it. -/
theorem slow_iff_trapRow_eq_zero {d : ℕ} {σ : Subst (d+1+1)} {ℓ : Fin (d+1+1) → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (Dsp : SplitData σ) {q : ℤ[X]}
    (hpq : σ.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData σ beta ℓ Dsp q) (Z : Fin (d+1+1) → Lau (d+1+1)) (cz : bd Z = 0) :
    Slow σ ℓ Z ↔ trapRow D Z = 0 := by
  rcases balance_dichotomy pisot lengths Dsp hpq hq0 D Z cz with ⟨h, s⟩ | ⟨h, s⟩
  · exact ⟨fun _ => h, fun _ => s⟩
  · exact ⟨fun s' => absurd s' s, fun h' => absurd h' h⟩


/-! ## Constructing a fixed integral cycle -/

open ResetBranching OrderedResidueSupport ForkPersistence

noncomputable def ghostPair (u v : List (Fin (p+1))) :
    Fin (p+1) → Lau (p+1) := chain u 0 - chain v 0

theorem ghostPair_count (Dsp : SplitData sigma) (ψ : Fin (p+1) → ℤ)
    (u v : List (Fin (p+1))) :
    aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain (ghostPair u v)) = ψ ⬝ᵥ (ab u - ab v) := by
  apply Int.cast_injective (α := ℝ)
  rw [aug_ghostRow_dotProduct, dotProduct, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ghostPair, Pi.sub_apply, ev_sub, ev_chain_one, ev_chain_one, Pi.sub_apply,
    Int.cast_mul, Int.cast_sub]

theorem build_ghost_pair (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    ∃ G ψ : Fin (p+1) → ℤ, 1 - Dsp.P = Matrix.vecMulVec G ψ ∧
      ψ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G = 0 ∧ ψ ⬝ᵥ G = 1 ∧
      let u := wordOfVec (fun a => (G a).toNat)
      let v := wordOfVec (fun a => (-G a).toNat)
      ab u - ab v = G ∧
      bdRow Dsp ⬝ᵥ Dsp.projChain (ghostPair u v) = 0 ∧
      aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain (ghostPair u v)) = 1 ∧
      bd (infl sigma 1 (ghostPair u v)) = 0 := by
  have det : sigma.mat.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hpq, Polynomial.coeff_X_mul_zero, mul_zero]
  obtain ⟨G,ψ,_,outer,one,pm,mg,_⟩ := split_outer_of_k_eq_one Dsp hpq hq0 det 0
    (fun _ => by simp [observedLength])
  refine ⟨G,ψ,outer,pm,mg,one,?_⟩
  intro u v
  have diff : ab u - ab v = G := by
    funext a
    simp only [u,v,Pi.sub_apply,ab_wordOfVec]
    omega
  have pg : Dsp.P *ᵥ G = 0 := by
    have eq := congrArg (fun A => A *ᵥ G) outer
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, one, MulOpposite.op_one, one_smul] at eq
    exact sub_eq_self.mp eq
  have bal : Dsp.P *ᵥ ab u = Dsp.P *ᵥ ab v := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, diff, pg]
  refine ⟨diff,?_,by rw [ghostPair_count, diff, one],?_⟩
  · rw [← projLau_bd]
    simp only [ghostPair, bd_sub, bd_chain, zero_add, map_sub, Dsp.projLau_mon, bal, sub_self]
  · apply GhostMoment.bd_infl_ghost_edge
    rw [pow_one, ← sub_eq_zero, ← Matrix.mulVec_sub, diff, mg]

/-- One inflation aligns the second blocks of a balanced append exactly. -/
theorem infl_one_ghostPair_append {a b c d : List (Fin (p+1))}
    (bal : sigma.mat *ᵥ ab a = sigma.mat *ᵥ ab b) :
    infl sigma 1 (ghostPair (a++c) (b++d)) =
      infl sigma 1 (ghostPair a b) + mon (sigma.mat *ᵥ ab a) • infl sigma 1 (ghostPair c d) := by
  simp only [ghostPair, chain_append, zero_add, infl_sub, infl_add, infl_chain, pow_one,
    Matrix.mulVec_zero, smul_sub, mon_chain, add_zero]
  rw [← bal]
  abel

/-- Parse two words simultaneously. Identical pieces cost nothing.
The index counts the remaining copies of the original pair, in either order. -/
inductive PairParse (u v : List (Fin (p+1))) :
    List (Fin (p+1)) → List (Fin (p+1)) → ℕ → Prop where
  | same (w) : PairParse u v w w 0
  | forward : PairParse u v u v 1
  | reverse : PairParse u v v u 1
  | append {a b c d i j} : PairParse u v a b i → PairParse u v c d j →
      PairParse u v (a++c) (b++d) (i+j)

/-- A parse is an exact Laurent relation after one inflation: identical pieces cancel and each
copy of the pair contributes one signed monomial. -/
theorem PairParse.relation {u v a b : List (Fin (p+1))} {r : ℕ}
    (parse : PairParse u v a b r) (bal : sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v) :
    sigma.mat *ᵥ ab a = sigma.mat *ᵥ ab b ∧ ∃ f : Lau (p+1),
      infl sigma 1 (ghostPair a b) = f • infl sigma 1 (ghostPair u v) ∧
      wt (fun _ => 1) f ≤ r := by
  have w1 : wt (fun _ => (1 : ℝ)) (1 : Lau (p+1)) = 1 := by
    rw [AddMonoidAlgebra.one_def, wt_single]; simp
  induction parse with
  | same w =>
    exact ⟨rfl, 0, by rw [ghostPair, sub_self, infl_zero, zero_smul], by rw [wt_zero]; simp⟩
  | forward => exact ⟨bal, 1, (one_smul _ _).symm, by rw [w1]; simp⟩
  | reverse =>
    refine ⟨bal.symm, -1, ?_, by rw [wt_neg, w1]; simp⟩
    rw [show ghostPair v u = -ghostPair u v by rw [ghostPair, ghostPair, neg_sub], infl_neg,
      neg_one_smul]
  | @append a b c d i j _ _ l r =>
    obtain ⟨e₁, f₁, h₁, w₁⟩ := l
    obtain ⟨e₂, f₂, h₂, w₂⟩ := r
    refine ⟨by rw [ab_append, ab_append, Matrix.mulVec_add, Matrix.mulVec_add, e₁, e₂],
      f₁ + mon (sigma.mat *ᵥ ab a) * f₂, ?_, ?_⟩
    · rw [infl_one_ghostPair_append e₁, h₁, h₂, smul_smul, add_smul]
    · rw [Nat.cast_add]
      refine (wt_add_le (fun _ => zero_le_one) _ _).trans (add_le_add w₁ ?_)
      rw [wt_mon_mul (fun _ => one_pos) (fun _ _ => (one_mul 1).symm), one_mul]
      exact w₂

/-- **An exact return with fewer than `βᵏ` copies is slow.** After one inflation the parse is the
exact relation `inflᵏ Y₁ = f • Y₁` with `|f|₁ ≤ r`; iterating gives `inflᵏᵐ Y₁ = Fₘ • Y₁` with
`|Fₘ|₁ ≤ rᵐ`, while a non-slow `Y₁` forces `c βᵏᵐ ≤ |Fₘ|₁` (`capacity_wt`). -/
theorem slow_of_parse (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {u v : List (Fin (p+1))}
    {k r : ℕ} (bal : sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v)
    (parse : PairParse u v (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) r)
    (gap : (r : ℝ) < beta^k) : Slow sigma ell (ghostPair u v) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = infl sigma 1 (ghostPair u v) := ⟨_, rfl⟩
  obtain ⟨-, f, hf, wf⟩ := parse.relation bal
  have e : infl sigma k (ghostPair u v) =
      ghostPair (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) := by
    rw [ghostPair, ghostPair, infl_sub, infl_chain, infl_chain, Matrix.mulVec_zero]
  have step : infl sigma k Y = f • Y := by
    rw [hY, infl_comp, Nat.add_comm 1 k, ← infl_comp, e, hf]
  have tower (m : ℕ) : ∃ F : Lau (p+1), infl sigma (k*m) Y = F • Y ∧
      wt (fun _ => 1) F ≤ (r : ℝ)^m := by
    induction m with
    | zero =>
      refine ⟨1, by rw [Nat.mul_zero, infl_zero_level, one_smul], ?_⟩
      rw [AddMonoidAlgebra.one_def, wt_single]; simp
    | succ m ih =>
      obtain ⟨F, hF, wF⟩ := ih
      refine ⟨mu sigma k F * f, ?_, ?_⟩
      · rw [mul_add_one, ← infl_comp, hF, infl_smul, step, smul_smul]
      · rw [pow_succ]
        exact (wt_mul_le (fun _ => zero_le_one) (fun _ _ => (one_mul 1).symm) _ _).trans
          (mul_le_mul ((wt_mu_le sigma k _ (fun _ => zero_le_one) F).trans wF) wf
            (wt_nonneg (fun _ => zero_le_one) _) (pow_nonneg (Nat.cast_nonneg _) _))
  refine Slow.of_infl lengths hb 1 ?_
  rw [← hY]
  by_contra ns
  obtain ⟨k₀, W₀, p₀⟩ := not_slow_iff.mp (show ¬ Slow sigma ell ((1 : Lau (p+1)) • Y) by rwa [one_smul])
  have c0 := capConst_pos lengths hb Y k₀ W₀
  have cap := fun j H s => capacity_wt lengths hb p₀ j H s
  have hq1 : (r : ℝ) / beta^k < 1 := (div_lt_one (pow_pos hb k)).mpr gap
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one c0 hq1
  obtain ⟨F, hF, wF⟩ := tower m
  have lo := cap (k*m) F (by rw [map_one, one_smul, hF, sub_self]; exact slow_zero)
  have e₁ : ((r : ℝ) / beta^k)^m * beta^(k*m) = (r : ℝ)^m := by
    rw [div_pow, pow_mul, div_mul_cancel₀ _ (pow_ne_zero _ (pow_pos hb k).ne')]
  have lt := mul_lt_mul_of_pos_right hm (pow_pos hb (k*m))
  rw [e₁] at lt
  linarith

theorem ghost_pair_witness (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : ab u ≠ ab v)
    (bal : sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v) :
    ∃ ψ : Fin (p+1) → ℤ, ψ ᵥ* sigma.mat = 0 ∧
      bdRow Dsp ⬝ᵥ Dsp.projChain (ghostPair u v) = 0 ∧
      aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain (ghostPair u v)) ≠ 0 := by
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨G,ψ,outer,pm,mg,one,_⟩ := build_ghost_pair Dsp hpq hq0
  have e : observedLength ell (ab u - ab v) = 0 := by
    have h := ell_pow_hom lengths 1 (ab u - ab v)
    rw [pow_one, Matrix.mulVec_sub, bal, sub_self, obs_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hb _).ne'
  have eq := Dsp.ell_line hb (ghostsDie_of_pisot pisot lengths) lengths outer mg _ e
  have count : ψ ⬝ᵥ (ab u - ab v) ≠ 0 := by
    intro z
    rw [z,zero_smul] at eq
    exact ne (sub_eq_zero.mp eq)
  have pg : Dsp.P *ᵥ G = 0 := by
    have h := congrArg (fun A => A *ᵥ G) outer
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, one, MulOpposite.op_one, one_smul] at h
    exact sub_eq_self.mp h
  have same : Dsp.P *ᵥ ab u = Dsp.P *ᵥ ab v := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, eq, Matrix.mulVec_smul, pg, smul_zero]
  refine ⟨ψ,pm,?_,by rwa [ghostPair_count]⟩
  rw [← projLau_bd]
  simp only [ghostPair, bd_sub, bd_chain, zero_add, map_sub, Dsp.projLau_mon, same, sub_self]

theorem trapFree_of_ghost_parse (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : ab u ≠ ab v)
    (bal : sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v) (k r : ℕ)
    (parse : PairParse u v (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) r)
    (gap : (r : ℝ) < beta^k) : TrapFree sigma beta ell := by
  obtain ⟨ψ,pm,cycle,live⟩ := ghost_pair_witness pisot lengths Dsp hpq hq0 u v ne bal
  exact trapFree_of_slow_projected_cycle pisot lengths Dsp hpq hq0 pm _ cycle
    (slow_of_parse lengths (zero_lt_one.trans pisot.2.1) bal parse gap) live

theorem PairParse.length_budget {u v a b : List (Fin (p+1))} {r : ℕ}
    (parse : PairParse u v a b r) (pos : ∀ i, 0 < ell i) :
    (r:ℝ) * (len ell u + len ell v) ≤ len ell a + len ell b ∧
    |len ell a - len ell b| ≤ r * |len ell u - len ell v| := by
  induction parse with
  | same w =>
    have h := ForkItinerary.len_nonneg pos w
    simp only [Nat.cast_zero,zero_mul,sub_self,abs_zero]
    exact ⟨add_nonneg h h,le_rfl⟩
  | forward => simp
  | reverse => simp [abs_sub_comm (len ell v) (len ell u), add_comm]
  | append ha hb l r =>
    rw [ForkItinerary.len_append, ForkItinerary.len_append, Nat.cast_add, add_mul, add_mul]
    refine ⟨by linarith [l.1,r.1], ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add l.2 r.2)

private theorem factor_pisot (pisot : IsPisotPoly sigma.mat.charpoly beta)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    IsPisotPoly q beta := by
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have hmon := (pisot_q_data pisot hpq hq0).1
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

/-- A literal return to the same pair implies a strict contraction.
No balance or asymptotic estimate is required as an input. -/
theorem ghost_parse_gap (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : u ≠ v) {k r : ℕ} (hk : 0 < k)
    (parse : PairParse u v (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) r) :
    sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v ∧ (r:ℝ) < beta^k := by
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨s,d⟩ := parse.length_budget lengths.1
  rw [ForkItinerary.len_image lengths,ForkItinerary.len_image lengths,← mul_add] at s
  have pos (w : List (Fin (p+1))) (h : w ≠ []) : 0 < len ell w := by
    obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil h
    rw [ForkItinerary.len_cons]
    exact add_pos_of_pos_of_nonneg (lengths.1 a) (ForkItinerary.len_nonneg lengths.1 _)
  have total : 0 < len ell u + len ell v := by
    by_cases hu : u = []
    · have hv : v ≠ [] := by rintro rfl; exact ne (by rw [hu])
      exact add_pos_of_nonneg_of_pos (ForkItinerary.len_nonneg lengths.1 _) (pos _ hv)
    exact add_pos_of_pos_of_nonneg (pos _ hu) (ForkItinerary.len_nonneg lengths.1 _)
  have irrational := pisot_pow_irrational (factor_pisot pisot hpq hq0) hq0
    ((pisot_q_data pisot hpq hq0).2.1.symm ▸ hp : 2 ≤ q.natDegree) k hk (r:ℚ)
  have gap : (r:ℝ) < beta^k := (le_of_mul_le_mul_right s total).lt_of_ne
    (fun e => irrational (by simpa using e.symm))
  rw [ForkItinerary.len_image lengths,ForkItinerary.len_image lengths,← mul_sub,
    abs_mul,abs_of_pos (pow_pos hb k)] at d
  have eq : len ell u = len ell v := by
    by_contra h
    exact d.not_gt (mul_lt_mul_of_pos_right gap (abs_pos.mpr (sub_ne_zero.mpr h)))
  obtain ⟨G,ψ,outer,_,mg,_⟩ := build_ghost_pair Dsp hpq hq0
  have z : observedLength ell (ab u - ab v) = 0 := by
    rw [obsLen_sub, ← len_ab, ← len_ab, eq, sub_self]
  have line := Dsp.ell_line hb (ghostsDie_of_pisot pisot lengths) lengths outer mg _ z
  refine ⟨?_,gap⟩
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, line, Matrix.mulVec_smul, mg, smul_zero]

/-- Only finite word identities are required. The gap and balance follow
from the characteristic polynomial; the pair is exactly slow. -/
theorem cycle_of_word_return (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : ab u ≠ ab v) {k r : ℕ} (hk : 0 < k)
    (parse : PairParse u v (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) r) :
    Slow sigma ell (ghostPair u v) ∧ TrapFree sigma beta ell := by
  obtain ⟨bal,gap⟩ := ghost_parse_gap hp pisot lengths Dsp hpq hq0 u v (fun e => ne (congrArg ab e)) hk parse
  exact ⟨slow_of_parse lengths (zero_lt_one.trans pisot.2.1) bal parse gap,
    trapFree_of_ghost_parse pisot lengths Dsp hpq hq0 u v ne bal k r parse gap⟩

/-- Block exchange, with arbitrary common strings on the left, between
the exchanged blocks and on the right. -/
theorem cycle_of_exchange (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : ab u ≠ ab v) {k : ℕ} (hk : 0 < k)
    (L W R : List (Fin (p+1)))
    (left : u.flatMap (sigma.iter k) = L ++ u ++ W ++ v ++ R)
    (right : v.flatMap (sigma.iter k) = L ++ v ++ W ++ u ++ R) :
    Slow sigma ell (ghostPair u v) ∧ TrapFree sigma beta ell := by
  apply cycle_of_word_return hp pisot lengths Dsp hpq hq0 u v ne hk (r := 2)
  rw [left,right]
  exact ((((PairParse.same L).append .forward).append (.same W)).append .reverse).append (.same R)

/-- A finite derivation on literal words. A branch may be refined before
splitting and different branches may return at different depths. -/
inductive WordReturn (σ : Subst (p+1)) :
    List (Fin (p+1)) → List (Fin (p+1)) → Prop where
  | same (w) : WordReturn σ w w
  | recur {a b k r} (hk : 0 < k)
      (parse : PairParse a b (a.flatMap (σ.iter k)) (b.flatMap (σ.iter k)) r) :
      WordReturn σ a b
  | join {a b c d} : WordReturn σ a b → WordReturn σ c d → WordReturn σ (a++c) (b++d)
  | refine {a b} (k : ℕ) : WordReturn σ (a.flatMap (σ.iter k)) (b.flatMap (σ.iter k)) →
      WordReturn σ a b

theorem WordReturn.sound (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {u v : List (Fin (p+1))} (ret : WordReturn sigma u v) :
    sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v ∧ Slow sigma ell (ghostPair u v) := by
  have hb := zero_lt_one.trans pisot.2.1
  have self (w : List (Fin (p+1))) : Slow sigma ell (ghostPair w w) := by
    rw [ghostPair, sub_self]; exact slow_zero
  induction ret with
  | same w => exact ⟨rfl,self w⟩
  | @recur a b k r hk parse =>
    by_cases e : a = b
    · subst b; exact ⟨rfl,self a⟩
    obtain ⟨bal,gap⟩ := ghost_parse_gap hp pisot lengths Dsp hpq hq0 a b e hk parse
    exact ⟨bal,slow_of_parse lengths hb bal parse gap⟩
  | @join a b c d _ _ l r =>
    refine ⟨by rw [ab_append,ab_append,Matrix.mulVec_add,Matrix.mulVec_add,l.1,r.1],
      Slow.of_infl lengths hb 1 ?_⟩
    rw [infl_one_ghostPair_append l.1]
    exact Slow.add lengths hb.le (l.2.inflate 1) (Slow.mon_smul _ (r.2.inflate 1))
  | @refine a b k _ ih =>
    refine ⟨?_,Slow.of_infl lengths hb k ?_⟩
    · obtain ⟨G,ψ,outer,_,mg,_⟩ := build_ghost_pair Dsp hpq hq0
      have e := ih.1
      rw [ab_flatMap_iter, ab_flatMap_iter, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← pow_succ', ← sub_eq_zero, ← Matrix.mulVec_sub] at e
      have h := ell_pow_hom lengths (k+1) (ab a - ab b)
      rw [e,obs_zero] at h
      have line := Dsp.ell_line hb (ghostsDie_of_pisot pisot lengths) lengths outer mg _
        ((mul_eq_zero.mp h.symm).resolve_left (pow_pos hb _).ne')
      rw [← sub_eq_zero,← Matrix.mulVec_sub,line, Matrix.mulVec_smul,mg,smul_zero]
    · rw [ghostPair,infl_sub,infl_chain,infl_chain,Matrix.mulVec_zero]
      exact ih.2

/-- A return tree on words with different populations gives a specific
nonzero-count cycle. The same cycle works at every sufficiently large depth. -/
theorem close_word_return (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {u v : List (Fin (p+1))} (ne : ab u ≠ ab v) (ret : WordReturn sigma u v) :
    (∃ ψ : Fin (p+1) → ℤ, ψ ᵥ* sigma.mat = 0 ∧
      bdRow Dsp ⬝ᵥ Dsp.projChain (ghostPair u v) = 0 ∧
      aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain (ghostPair u v)) ≠ 0) ∧
    Slow sigma ell (ghostPair u v) ∧ TrapFree sigma beta ell := by
  obtain ⟨bal,slow⟩ := WordReturn.sound hp pisot lengths Dsp hpq hq0 ret
  have witness := ghost_pair_witness pisot lengths Dsp hpq hq0 u v ne bal
  refine ⟨witness,slow,?_⟩
  obtain ⟨ψ,pm,cycle,live⟩ := witness
  exact trapFree_of_slow_projected_cycle pisot lengths Dsp hpq hq0 pm _ cycle slow live

/-! ## Finite return states for arbitrary input words

The displacement is integral, so matching in a state means matching
the actual tile, including its full address. -/
section ReturnStates
variable {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ}

abbrev RelativePair (n : ℕ) := Fin n × Fin n × (Fin n → ℤ)

def relative (a b : Tile n) : RelativePair n := (a.1,b.1,b.2-a.2)

noncomputable def patch (w : List (Fin n)) : Finset (Tile n) :=
  Finset.univ.image fun i : Fin w.length => (w[i], cut w i)

def returns (σ : Subst n) (ℓ : Fin n → ℝ) (U V : Finset (Tile n)) : Set (RelativePair n) :=
  {z | ∃ k, ∃ a ∈ D σ k U, ∃ b ∈ D σ k V,
    lft ℓ a < rgt ℓ b ∧ lft ℓ b < rgt ℓ a ∧ relative a b = z}

theorem finite_returns (pisot : IsPisotPoly σ.mat.charpoly beta) (lengths : σ.LengthVec beta ℓ)
    (U V : Finset (Tile n)) : (returns σ ℓ U V).Finite := by
  classical
  by_cases hn : Nonempty (Fin n)
  swap
  · have no : returns σ ℓ U V = ∅ := by
      ext z
      exact (hn ⟨z.1⟩).elim
    rw [no]
    exact Set.finite_empty
  obtain ⟨a⟩ := hn
  obtain ⟨I,fI,H,B,hB,cutB,decay,proper,_,_⟩ := contracted_data σ a pisot lengths
  let L := ∑ i, ℓ i
  have cap (b : Fin n) : ℓ b ≤ L :=
    Finset.single_le_sum (fun i _ => (lengths.1 i).le) (Finset.mem_univ b)
  have all (t : Tile n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖H ((σ.mat^m) *ᵥ t.2)‖ ≤ C := by
    obtain ⟨N,hN⟩ := decay t.2
    let S := ∑ m ∈ Finset.range N, ‖H ((σ.mat^m) *ᵥ t.2)‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨S+1,by linarith,fun m => ?_⟩
    by_cases e : N ≤ m
    · exact (hN m e).trans (by linarith)
    exact (Finset.single_le_sum (f := fun j => ‖H ((σ.mat^j) *ᵥ t.2)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge e))).trans
      (le_add_of_nonneg_right zero_le_one)
  choose C hC bound using all
  have bd (W : Finset (Tile n)) (m : ℕ) (t : Tile n) (ht : t ∈ D σ m W) :
      ‖H t.2‖ ≤ (∑ r ∈ W, C r) + B := by
    obtain ⟨r,hr,i,_,rfl⟩ := mem_D.mp ht
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((bound r m).trans (Finset.single_le_sum (fun j _ => hC j) hr)) (cutB _ _ _))
  let R := ((∑ r ∈ V, C r)+B) + ((∑ r ∈ U, C r)+B)
  refine (Set.finite_univ.prod (Set.finite_univ.prod (proper L R))).subset ?_
  rintro _ ⟨m,u,hu,v,hv,x,y,rfl⟩
  refine ⟨trivial,trivial,?_,?_⟩
  · change |observedLength ℓ (v.2 - u.2)| ≤ L
    rw [obsLen_sub, abs_le]
    unfold lft rgt at x y
    constructor <;> linarith [cap u.1, cap v.1]
  · change ‖H (v.2 - u.2)‖ ≤ R
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (bd V m v hv) (bd U m u hu))

def Meets (σ : Subst n) (k : ℕ) (z : RelativePair n) : Prop :=
  ∃ t, Below σ k (z.1,0) t ∧ Below σ k (z.2.1,z.2.2) t

theorem meets_iff (k : ℕ) (a b : Tile n) :
    Meets σ k (relative a b) ↔ ∃ t, Below σ k a t ∧ Below σ k b t := by
  constructor
  · rintro ⟨t,l,r⟩
    refine ⟨shift ((σ.mat^k) *ᵥ a.2) t,?_,?_⟩
    · simpa [relative,shift] using below_shift a.2 l
    · simpa [relative, shift] using below_shift a.2 r
  · rintro ⟨t,l,r⟩
    exact ⟨_, by simpa [relative,shift] using below_shift (-a.2) l,
      by simpa [relative,shift, sub_eq_add_neg] using below_shift (-a.2) r⟩

/-- Every depth before the first match occurs as the first-match time
of another state in the same finite set. -/
private theorem predecessor_meet (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    {U V : Finset (Tile n)} {z : RelativePair n} (hz : z ∈ returns σ ℓ U V)
    {m : ℕ} (hit : Meets σ (m+1) z) (least : ∀ j < m+1, ¬ Meets σ j z) :
    ∃ w ∈ returns σ ℓ U V, Meets σ m w ∧ ∀ j < m, ¬ Meets σ j w := by
  obtain ⟨k,a,ha,b,hb',_,_,rfl⟩ := hz
  rw [meets_iff, Nat.add_comm] at hit
  obtain ⟨t,ta,tb⟩ := hit
  obtain ⟨a',aa,at'⟩ := below_split lengths hb ta
  obtain ⟨b',bb,bt⟩ := below_split lengths hb tb
  have next (W : Finset (Tile n)) (u v : Tile n) (hu : u ∈ D σ k W) (h : Below σ 1 u v) :
      v ∈ D σ (k+1) W := by
    obtain ⟨P,hP,l⟩ := mem_D.mp hu
    exact mem_D.mpr ⟨P,hP,below_trans l h⟩
  have ov (u v : Tile n) (l : Below σ m u t) (r : Below σ m v t) : lft ℓ u < rgt ℓ v :=
    lt_of_mul_lt_mul_left (((below_inside lengths l).1.trans_lt (lft_lt_rgt lengths t)).trans_le
      (below_inside lengths r).2) (pow_pos hb m).le
  refine ⟨relative a' b', ⟨k+1,a',next _ _ _ ha aa,b',next _ _ _ hb' bb,
    ov _ _ at' bt,ov _ _ bt at',rfl⟩,(meets_iff _ _ _).mpr ⟨t,at',bt⟩,?_⟩
  intro j hj h
  obtain ⟨x,l,r⟩ := (meets_iff _ _ _).mp h
  exact least (1+j) (by omega) ((meets_iff _ _ _).mpr ⟨x,below_trans aa l,below_trans bb r⟩)

theorem finite_return_depth (pisot : IsPisotPoly σ.mat.charpoly beta) (lengths : σ.LengthVec beta ℓ)
    (U V : Finset (Tile n)) :
    ∃ B : Finset (RelativePair n), (B : Set (RelativePair n)) = returns σ ℓ U V ∧
      ∀ z ∈ B, (∃ k, Meets σ k z) ↔ Meets σ B.card z := by
  classical
  let B := (finite_returns pisot lengths U V).toFinset
  have mem : ∀ z, z ∈ B ↔ z ∈ returns σ ℓ U V := fun z => Set.Finite.mem_toFinset _
  have hb := zero_lt_one.trans pisot.2.1
  let f := fun z => if h : ∃ k, Meets σ k z then Nat.find h else 0
  have first (z) (h : ∃ k, Meets σ k z) :
      Meets σ (f z) z ∧ ∀ j < f z, ¬ Meets σ j z := by
    unfold f
    rw [dif_pos h]
    exact ⟨Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩
  have all (m : ℕ) (z) (hz : z ∈ B) (hit : Meets σ m z) (least : ∀ j < m, ¬ Meets σ j z) :
      ∀ j ≤ m, j ∈ B.image f := by
    induction m generalizing z with
    | zero =>
      intro j hj
      refine Finset.mem_image.mpr ⟨z,hz,?_⟩
      have := (first z ⟨_,hit⟩).2
      by_contra h
      exact this 0 (by omega) hit
    | succ m ih =>
      intro j hj
      by_cases l : j ≤ m
      · obtain ⟨w,hw,h₁,h₂⟩ := predecessor_meet lengths hb ((mem z).mp hz) hit least
        exact ih w ((mem w).mpr hw) h₁ h₂ j l
      refine Finset.mem_image.mpr ⟨z,hz,?_⟩
      obtain ⟨a,b⟩ := first z ⟨_,hit⟩
      rcases lt_trichotomy (f z) (m+1) with lt|eq|gt
      · exact (least _ lt a).elim
      · omega
      · exact (b _ gt hit).elim
  refine ⟨B, Set.ext mem, fun z hz => ⟨fun h => ?_,fun e => ⟨_,e⟩⟩⟩
  obtain ⟨hit,least⟩ := first z h
  have sub : Finset.range (f z + 1) ⊆ B.image f := fun j hj =>
    all _ z hz hit least j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at le
  obtain ⟨t,l,r⟩ := hit
  obtain ⟨x,hx⟩ := below_some lengths hb (B.card - f z) t
  have a := below_trans l hx
  have b := below_trans r hx
  rw [Nat.add_sub_of_le (by omega : f z ≤ B.card)] at a b
  exact ⟨x,a,b⟩

private theorem patch_bounds (_lengths : σ.LengthVec beta ℓ) (w : List (Fin n))
    (i : Fin w.length) :
    lft ℓ (w[i], cut w i) = pos ℓ w i ∧ rgt ℓ (w[i], cut w i) = pos ℓ w (i.val+1) := by
  simp only [lft,rgt,← pos_cut,pos_succ ℓ w i i.isLt,Fin.getElem_fin,and_self]

private theorem patch_inflate (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    (w : List (Fin n)) (k : ℕ) :
    infl σ k (chain w 0) = chi (D σ k (patch w)) := by
  classical
  let t := fun i : Fin w.length => ((w[i],cut w i) : Tile n)
  have sep (i j : Fin w.length) (h : i < j) : rgt ℓ (t i) ≤ lft ℓ (t j) := by
    rw [show rgt ℓ (t i) = _ from (patch_bounds lengths w i).2,
      show lft ℓ (t j) = _ from (patch_bounds lengths w j).1]
    exact pos_mono ℓ lengths.1 w h
  have inj : Function.Injective t := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact ((lft_lt_rgt lengths (t j)).not_ge (eq ▸ sep i j lt)).elim
    · exact same
    · have e := sep j i gt
      rw [eq] at e
      exact ((lft_lt_rgt lengths _).not_ge e).elim
  have unique (i j : Fin w.length) (a : Tile n) (l : Below σ k (t i) a)
      (r : Below σ k (t j) a) : i = j := by
    have cmp (x y : Fin w.length) (u : Below σ k (t x) a) (v : Below σ k (t y) a) : ¬ x < y := by
      intro lt
      have bd := ((below_inside lengths u).2.trans
        (mul_le_mul_of_nonneg_left (sep x y lt) (pow_pos hb k).le)).trans (below_inside lengths v).1
      exact (lft_lt_rgt lengths a).not_ge bd
    exact le_antisymm (not_lt.mp (cmp j i r l)) (not_lt.mp (cmp i j l r))
  rw [chain_sum,infl_sum]
  simp only [zero_add]
  unfold chi D
  rw [Finset.sum_biUnion]
  · unfold patch
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl fun i _ => infl_tl lengths k (t i)
  · intro a ha b hb' ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb'
    rw [Function.onFun, Finset.disjoint_left]
    intro x l r
    exact ne (congrArg t (unique i j x ((mem_desc _ _ _).mp l) ((mem_desc _ _ _).mp r)))

private theorem patch_cover (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    {u v : List (Fin n)} (eq : len ℓ u = len ℓ v) {k : ℕ} {a : Tile n}
    (ha : a ∈ D σ k (patch u)) :
    ∃ b ∈ D σ k (patch v), lft ℓ a < rgt ℓ b ∧ lft ℓ b < rgt ℓ a := by
  obtain ⟨t,ht,l⟩ := mem_D.mp ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨low,high⟩ := below_inside lengths l
  rw [(patch_bounds lengths u i).1] at low
  rw [(patch_bounds lengths u i).2] at high
  have pk := pow_pos hb k
  have lo : pos ℓ v 0 ≤ lft ℓ a / beta^k := by
    rw [pos_zero,le_div_iff₀ pk,zero_mul]
    exact (mul_nonneg pk.le (pos_nonneg ℓ lengths.1 u _)).trans low
  have hi : lft ℓ a / beta^k < pos ℓ v v.length := by
    rw [pos_all,← eq,div_lt_iff₀ pk,mul_comm]
    exact ((lft_lt_rgt lengths a).trans_le high).trans_le
      (mul_le_mul_of_nonneg_left (pos_le_len ℓ lengths.1 u _) pk.le)
  obtain ⟨j,_,hj,h1,h2⟩ := exists_tile_of_mem ℓ lengths.1 v lo hi
  let t : Tile n := (v[j],cut v j)
  obtain ⟨l₀,r₀⟩ := patch_bounds lengths v ⟨j,hj⟩
  have left : beta^k * lft ℓ t ≤ lft ℓ a := by
    rw [show lft ℓ t = _ from l₀,mul_comm]
    exact (le_div_iff₀ pk).mp h1
  have right : lft ℓ a < beta^k * rgt ℓ t := by
    rw [show rgt ℓ t = _ from r₀,mul_comm]
    exact (div_lt_iff₀ pk).mp h2
  obtain ⟨b,hb',l',r'⟩ := below_exists lengths left right
  exact ⟨b,mem_D.mpr ⟨t,Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩,hb'⟩,
    r',l'.trans_lt (lft_lt_rgt lengths a)⟩

private theorem later_tile {U : Finset (Tile n)} {k j : ℕ} {a b : Tile n}
    (h : a ∈ D σ k U) (l : Below σ j a b) : b ∈ D σ (k+j) U := by
  obtain ⟨P,hP,ha⟩ := mem_D.mp h
  exact mem_D.mpr ⟨P,hP,below_trans ha l⟩

private theorem D_zero (U : Finset (Tile n)) : D σ 0 U = U := by
  classical
  ext A
  rw [mem_D]
  constructor
  · rintro ⟨Q, hQ, i, hi, rfl⟩
    have hi' : i = 0 := by simpa [Subst.iter] using hi
    subst hi'
    have e0 : ab ([] : List (Fin n)) = 0 := by funext a; simp [ab]
    simpa [Subst.iter, cut, e0] using hQ
  · intro h; exact ⟨A, h, below_refl σ A⟩

/-- **Exact slowness from finitely many meeting returns** (`UnmatchedDecay.slow_of_soon`). -/
theorem slow_from_returns (lengths : σ.LengthVec beta ℓ) (expands : 1 < beta)
    (u v : List (Fin n)) (eq : len ℓ u = len ℓ v) (K : ℕ)
    (hits : ∀ z ∈ returns σ ℓ (patch u) (patch v), Meets σ K z) :
    Slow σ ℓ (chain u 0 - chain v 0) := by
  classical
  have hb := zero_lt_one.trans expands
  let L₁ := patch u
  let L₂ := patch v
  have s₁ : ∀ k a, a ∈ D σ k L₁ → a ∉ D σ k L₂ →
      ∃ t, Below σ K a t ∧ t ∈ D σ (k+K) L₂ := by
    intro k a ha _
    obtain ⟨b,hb',l,r⟩ := patch_cover lengths hb eq ha
    obtain ⟨t,x,y⟩ := (meets_iff K a b).mp (hits _ ⟨k,a,ha,b,hb',l,r,rfl⟩)
    exact ⟨t,x,later_tile hb' y⟩
  have s₂ : ∀ k b, b ∈ D σ k L₂ → b ∉ D σ k L₁ →
      ∃ t, Below σ K b t ∧ t ∈ D σ (k+K) L₁ := by
    intro k b h _
    obtain ⟨a,ha,r,l⟩ := patch_cover lengths hb eq.symm h
    obtain ⟨t,x,y⟩ := (meets_iff K a b).mp (hits _ ⟨k,a,ha,b,h,l,r,rfl⟩)
    exact ⟨t,y,later_tile ha x⟩
  have hc (w : List (Fin n)) : chain w 0 = chi (patch w) := by
    have h := patch_inflate lengths hb w 0
    rwa [infl_zero_level, D_zero] at h
  have img (w : List (Fin n)) (k : ℕ) : infl σ k (chi (patch w)) = chi (D σ k (patch w)) := by
    rw [← hc w, patch_inflate lengths hb w k]
  rw [hc u, hc v]
  exact slow_of_soon lengths expands (img u) (img v) s₁ s₂

private theorem literal_member {w : List (Fin n)} {k : ℕ} {a : Tile n}
    (ha : a ∈ D σ k (patch w)) :
    ∃ i : Fin (w.flatMap (σ.iter k)).length,
      a = ((w.flatMap (σ.iter k))[i], (0 : Fin n → ℤ) + cut (w.flatMap (σ.iter k)) i) := by
  obtain ⟨t,ht,l⟩ := mem_D.mp ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  simpa only [Matrix.mulVec_zero,Fin.getElem_fin] using
    indexed_literal_descendant k w i 0 a (σ := σ) (by simpa using l)

theorem meet_of_slow (lengths : σ.LengthVec beta ℓ) (expands : 1 < beta)
    (u v : List (Fin n)) (slow : Slow σ ℓ (chain u 0 - chain v 0))
    (z : RelativePair n) (hz : z ∈ returns σ ℓ (patch u) (patch v)) :
    ∃ m, Meets σ m z := by
  classical
  obtain ⟨k,a,ha,b,hb,x,y,rfl⟩ := hz
  by_contra none
  have dis (m : ℕ) (s : Tile n) (l : Below σ m a s) (r : Below σ m b s) : False :=
    none ⟨m,(meets_iff _ _ _).mpr ⟨s,l,r⟩⟩
  have ne : a ≠ b := fun e => dis 0 a (below_refl σ a) (e ▸ below_refl σ a)
  let lo := max (lft ℓ a) (lft ℓ b)
  let hi := min (rgt ℓ a) (rgt ℓ b)
  have fam : Family σ beta ℓ (fun x y => x = y) lo hi {a,b} := by
    refine ⟨max_lt (lt_min (lft_lt_rgt lengths a) x) (lt_min y (lft_lt_rgt lengths b)),?_,?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact ⟨le_max_left _ _, min_le_left _ _⟩
      · exact ⟨le_max_right _ _, min_le_right _ _⟩
    · intro t ht r hr hne m s t' l h _ _ ep el
      have e : s = t' := Prod.ext el ep
      subst t'
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht hr
      rcases ht with rfl|rfl <;> rcases hr with rfl|rfl
      · exact hne rfl
      · exact dis m s l h
      · exact dis m s h l
      · exact hne rfl
  obtain ⟨i,ei⟩ := literal_member ha
  obtain ⟨j,ej⟩ := literal_member hb
  have h := slow.inflate k
  rw [infl_sub, infl_chain, infl_chain, Matrix.mulVec_zero] at h
  exact not_slow lengths expands ne fam i j ei ej h

def OccursAt (σ : Subst n) (ℓ : Fin n → ℝ) (U V : Finset (Tile n))
    (k : ℕ) (z : RelativePair n) : Prop :=
  ∃ a ∈ D σ k U, ∃ b ∈ D σ k V, lft ℓ a < rgt ℓ b ∧ lft ℓ b < rgt ℓ a ∧ relative a b = z

private theorem shift_relative {a b x y : Tile n} (h : relative a b = relative x y) :
    shift (x.2 - a.2) a = x ∧ shift (x.2 - a.2) b = y := by
  have e := congrArg (fun z => z.2.2) h
  change b.2 - a.2 = y.2 - x.2 at e
  refine ⟨Prod.ext (congrArg (fun z : RelativePair n => z.1) h) ?_,Prod.ext (congrArg (fun z : RelativePair n => z.2.1) h) ?_⟩
  · simp [shift]
  · change b.2 + (x.2 - a.2) = y.2
    rw [show b.2 + (x.2 - a.2) = b.2 - a.2 + x.2 by abel,e,sub_add_cancel]

/-- A transition can be replayed from every occurrence of its parent state. -/
theorem replay_return (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    {U V : Finset (Tile n)} {k : ℕ} {z : RelativePair n}
    (h : OccursAt σ ℓ U V (k+1) z) :
    ∃ w, OccursAt σ ℓ U V k w ∧
      ∀ j, OccursAt σ ℓ U V j w → OccursAt σ ℓ U V (j+1) z := by
  obtain ⟨a,ha,b,hb',ab',ba,rfl⟩ := h
  have prev (W : Finset (Tile n)) (t : Tile n) (ht : t ∈ D σ (k+1) W) :
      ∃ s ∈ D σ k W, Below σ 1 s t := by
    obtain ⟨P,hP,l⟩ := mem_D.mp ht
    obtain ⟨s,u,v⟩ := below_split lengths hb l
    exact ⟨s,mem_D.mpr ⟨P,hP,u⟩,v⟩
  obtain ⟨u,hu,l⟩ := prev U a ha
  obtain ⟨v,hv,r⟩ := prev V b hb'
  have ov (i j s t : Tile n) (x : Below σ 1 i s) (y : Below σ 1 j t) (lt : lft ℓ s < rgt ℓ t) :
      lft ℓ i < rgt ℓ j :=
    lt_of_mul_lt_mul_left (((below_inside lengths x).1.trans_lt lt).trans_le
      (below_inside lengths y).2) (pow_pos hb 1).le
  refine ⟨relative u v,⟨u,hu,v,hv,ov u v a b l r ab',ov v u b a r l ba,rfl⟩,?_⟩
  rintro j ⟨x,hx,y,hy,_,_,e⟩
  obtain ⟨ex,ey⟩ := shift_relative e.symm
  have l' := below_shift (x.2 - u.2) l
  have r' := below_shift (x.2 - u.2) r
  rw [ex] at l'
  rw [ey] at r'
  refine ⟨_,later_tile hx l',_,later_tile hy r',?_,?_,?_⟩
  · rw [lft_shift,rgt_shift]; exact add_lt_add_left ab' _
  · rw [lft_shift,rgt_shift]; exact add_lt_add_left ba _
  · simp [relative,shift]

/-- Every reachable state first occurs strictly before the state count. -/
theorem returns_bounded (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    {U V : Finset (Tile n)} {B : Finset (RelativePair n)}
    (eq : (B : Set (RelativePair n)) = returns σ ℓ U V) :
    ∀ z ∈ B, ∃ k < B.card, OccursAt σ ℓ U V k z := by
  classical
  have mem (z) : z ∈ B ↔ ∃ m, OccursAt σ ℓ U V m z := by
    change z ∈ (B : Set _) ↔ _
    rw [eq]; rfl
  let f := fun z => if h : ∃ m, OccursAt σ ℓ U V m z then Nat.find h else 0
  have fst (z) (h : z ∈ B) : OccursAt σ ℓ U V (f z) z ∧
      ∀ i, OccursAt σ ℓ U V i z → f z ≤ i := by
    unfold f
    rw [dif_pos ((mem z).mp h)]
    exact ⟨Nat.find_spec ((mem z).mp h),fun _ hi => Nat.find_min' ((mem z).mp h) hi⟩
  have all (m : ℕ) : ∀ z ∈ B, f z = m → ∀ i ≤ m, i ∈ B.image f := by
    induction m with
    | zero =>
      intro z hz he i hi
      exact Finset.mem_image.mpr ⟨z,hz,by omega⟩
    | succ m ih =>
      intro z hz he i hi
      by_cases lt : i ≤ m
      · have occ := (fst z hz).1
        rw [he] at occ
        obtain ⟨w,hw,next⟩ := replay_return lengths hb occ
        have wm := (mem w).mpr ⟨_,hw⟩
        have low := (fst z hz).2 _ (next _ (fst w wm).1)
        have high := (fst w wm).2 _ hw
        exact ih w wm (by omega) _ lt
      exact Finset.mem_image.mpr ⟨z,hz,by omega⟩
  intro z hz
  have sub : Finset.range (f z+1) ⊆ B.image f :=
    fun _ hi => all _ z hz rfl _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at le
  exact ⟨_,le,(fst z hz).1⟩

/-- Exact finite decomposition for any two equal-length words.
The same finite horizon bounds first occurrence and first match. -/
theorem finite_word_decomposition (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (u v : List (Fin n)) (eq : len ℓ u = len ℓ v) :
    ∃ B : Finset (RelativePair n),
      (∀ z, z ∈ B ↔ ∃ k < B.card, OccursAt σ ℓ (patch u) (patch v) k z) ∧
      (∀ k z, OccursAt σ ℓ (patch u) (patch v) k z → z ∈ B) ∧
      (∀ z ∈ B, (∃ k, Meets σ k z) ↔ Meets σ B.card z) ∧
      (Slow σ ℓ (chain u 0 - chain v 0) ↔ ∀ z ∈ B, Meets σ B.card z) := by
  obtain ⟨B,hB,hit⟩ := finite_return_depth pisot lengths (patch u) (patch v)
  have all (k z) (h : OccursAt σ ℓ (patch u) (patch v) k z) : z ∈ B := by
    change z ∈ (B : Set _)
    rw [hB]
    exact ⟨k,h⟩
  refine ⟨B, fun z => ⟨returns_bounded lengths (zero_lt_one.trans pisot.2.1) hB z,
    fun ⟨k,_,h⟩ => all k z h⟩, all, hit, ?_⟩
  constructor
  · intro slow z hz
    exact (hit z hz).mp (meet_of_slow lengths pisot.2.1 u v slow z (hB ▸
      (show z ∈ (B : Set _) from hz)))
  · intro h
    apply slow_from_returns lengths pisot.2.1 u v eq B.card
    intro z hz
    rw [← hB] at hz
    exact h z hz

end ReturnStates

section RemainingStates
variable {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ}

noncomputable def overlapOf (ℓ : Fin n → ℝ) (z : RelativePair n) : Overlap n :=
  (z.1,z.2.1,observedLength ℓ z.2.2)

theorem relative_overlap (a b : Tile n) :
    IsOverlap ℓ (overlapOf ℓ (relative a b)) ↔
      lft ℓ a < rgt ℓ b ∧ lft ℓ b < rgt ℓ a := by
  simp only [IsOverlap, overlapOf, relative, obsLen_sub, lft, rgt]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

private theorem meet_equal_address (lengths : σ.LengthVec beta ℓ)
    (pisot : IsPisotPoly σ.mat.charpoly beta)
    {z : RelativePair n} (h : coincident (overlapOf ℓ z)) : Meets σ n z := by
  obtain ⟨a,b,x⟩ := z
  change a = b ∧ observedLength ℓ x = 0 at h
  obtain ⟨rfl,he⟩ := h
  have nil := ghostsDie_of_pisot pisot lengths x he
  obtain ⟨t,ht⟩ := below_some lengths (zero_lt_one.trans pisot.2.1) n (a,0)
  refine ⟨t,ht,?_⟩
  obtain ⟨i,hi,h⟩ := ht
  refine ⟨i,hi,?_⟩
  simpa only [nil,Matrix.mulVec_zero] using h

private theorem replay_actual_child (lengths : σ.LengthVec beta ℓ)
    {a b : Tile n} {o : Overlap n}
    (h : σ.IsChild beta ℓ (overlapOf ℓ (relative a b)) o) :
    ∃ x y : Tile n, Below σ 1 a x ∧ Below σ 1 b y ∧
      overlapOf ℓ (relative x y) = o ∧ lft ℓ x < rgt ℓ y ∧ lft ℓ y < rgt ℓ x := by
  have h' := h
  unfold IsChild at h'
  simp only [overlapOf,relative] at h'
  obtain ⟨i,j,hi,hj,e,ov⟩ := h'
  let x : Tile n := ((σ.img a.1)[i], σ.mat *ᵥ a.2 + cut (σ.img a.1) i)
  let y : Tile n := ((σ.img b.1)[j], σ.mat *ᵥ b.2 + cut (σ.img b.1) j)
  have eq : overlapOf ℓ (relative x y) = o := by
    rw [e]
    simp only [overlapOf, relative, x, y, obsLen_sub, obsLen_add, ← pos_cut]
    have h1 := ell_pow_hom lengths 1 a.2
    have h2 := ell_pow_hom lengths 1 b.2
    rw [pow_one,pow_one] at h1 h2
    rw [h1,h2]
    congr 2
    ring
  refine ⟨x,y,?_,?_,eq,(relative_overlap x y).mp (eq.symm ▸ ov)⟩
  · unfold Below
    simp only [Subst.iter_one,pow_one]
    exact ⟨i,hi,rfl⟩
  · unfold Below
    simp only [Subst.iter_one,pow_one]
    exact ⟨j,hj,rfl⟩

/-- The states which miss the finite deadline are closed under every
child transition. Projecting the addresses loses no possible match. -/
theorem missed_states_closed (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (U V : Finset (Tile n))
    (B : Finset (RelativePair n)) (mem : (B : Set (RelativePair n)) = returns σ ℓ U V)
    (hit : ∀ z ∈ B, (∃ k, Meets σ k z) ↔ Meets σ B.card z) :
    ∃ T : Finset (Overlap n), σ.IsTrapSet beta ℓ T ∧
      ∀ o, o ∈ T ↔ ∃ z ∈ B, ¬ Meets σ B.card z ∧ overlapOf ℓ z = o := by
  classical
  let T := (B.filter (fun z => ¬ Meets σ B.card z)).image (overlapOf ℓ)
  have spec (o) : o ∈ T ↔ ∃ z ∈ B, ¬ Meets σ B.card z ∧ overlapOf ℓ z = o := by
    simp only [T,Finset.mem_image, Finset.mem_filter, and_assoc]
  refine ⟨T,⟨?_,?_,?_⟩,spec⟩
  · intro o ho
    obtain ⟨z,hz,miss,rfl⟩ := (spec o).mp ho
    have h : z ∈ returns σ ℓ U V := mem ▸ (show z ∈ (B : Set _) from hz)
    obtain ⟨k,a,_,b,_,l,r,rfl⟩ := h
    exact (relative_overlap a b).mpr ⟨l,r⟩
  · intro o ho same
    obtain ⟨z,hz,miss,rfl⟩ := (spec o).mp ho
    exact miss ((hit _ hz).mp ⟨_,meet_equal_address lengths pisot same⟩)
  · intro o ho c child
    obtain ⟨z,hz,miss,rfl⟩ := (spec o).mp ho
    have h : z ∈ returns σ ℓ U V := mem ▸ (show z ∈ (B : Set _) from hz)
    obtain ⟨k,a,ha,b,hb,_,_,rfl⟩ := h
    obtain ⟨x,y,l,r,eq,l',r'⟩ := replay_actual_child lengths child
    have hxy : relative x y ∈ returns σ ℓ U V :=
      ⟨k+1,x,later_tile ha l,y,later_tile hb r,l',r',rfl⟩
    rw [← mem] at hxy
    refine (spec c).mpr ⟨_,hxy,fun h => miss ((hit _ hz).mp ?_),eq⟩
    obtain ⟨t,tx,ty⟩ := (meets_iff _ x y).mp h
    exact ⟨1+B.card,(meets_iff _ a b).mpr ⟨t,below_trans l tx,below_trans r ty⟩⟩
end RemainingStates

/-- If no child shifts its left endpoint, unequal right endpoints are
possible only at the very end of the shorter supertile. -/
private theorem equal_or_end {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec beta ℓ) {T : Finset (Overlap n)}
    (tr : σ.IsTrapSet beta ℓ T) (aligned : ∀ o ∈ T, o.2.2 = 0)
    {o : Overlap n} (ho : o ∈ T) {i j : ℕ} (hi : i < (σ.img o.1).length)
    (hj : j < (σ.img o.2.1).length)
    (start : pos ℓ (σ.img o.1) i = pos ℓ (σ.img o.2.1) j)
    (ne : ℓ (σ.img o.1)[i] ≠ ℓ (σ.img o.2.1)[j]) :
    beta * min (ℓ o.1) (ℓ o.2.1) ≤ pos ℓ (σ.img o.1) i +
      min (ℓ (σ.img o.1)[i]) (ℓ (σ.img o.2.1)[j]) ∨ beta ≤ 0 := by
  have z := aligned o ho
  by_cases hp : 0 < beta
  swap
  · exact Or.inr (le_of_not_gt hp)
  left
  rw [mul_min_of_nonneg _ _ hp.le]
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le]
    by_cases h : i+1 < (σ.img o.1).length
    · have child : σ.IsChild beta ℓ o
          ((σ.img o.1)[i+1], (σ.img o.2.1)[j], -ℓ (σ.img o.1)[i]) := by
        refine ⟨i+1,j,h,hj,?_,?_,?_⟩
        · simp [z,pos_succ ℓ _ i hi,start]
        · exact (neg_neg_of_pos (lengths.1 _)).trans (lengths.1 _)
        · exact neg_lt_neg lt
      exact ((neg_ne_zero.mpr (lengths.1 _).ne') (aligned _ (tr.closed _ ho _ child))).elim
    rw [← pos_succ ℓ _ i hi,show i+1 = (σ.img o.1).length by omega,pos_all,σ.len_img lengths]
    exact min_le_left _ _
  · rw [min_eq_right gt.le]
    by_cases h : j+1 < (σ.img o.2.1).length
    · have child : σ.IsChild beta ℓ o
          ((σ.img o.1)[i], (σ.img o.2.1)[j+1], ℓ (σ.img o.2.1)[j]) := by
        refine ⟨i,j+1,hi,h,?_,?_,?_⟩
        · simp [z,pos_succ ℓ _ j hj,start]
        · exact gt
        · exact (neg_neg_of_pos (lengths.1 _)).trans (lengths.1 _)
      exact ((lengths.1 _).ne' (aligned _ (tr.closed _ ho _ child))).elim
    rw [start,← pos_succ ℓ _ j hj,show j+1 = (σ.img o.2.1).length by omega,pos_all,σ.len_img lengths]
    exact min_le_right _ _

theorem missed_offset (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {T : Finset (Overlap (p+1))} (hn : T.Nonempty) (tr : sigma.IsTrapSet beta ell T) :
    ∃ o ∈ T, o.2.2 ≠ 0 := by
  classical
  by_contra! aligned
  have hb := zero_lt_one.trans pisot.2.1
  let S := T.filter (fun o => ell o.1 = ell o.2.1)
  have pos (a) : 0 < (sigma.img a).length := by
    apply List.length_pos_iff.mpr
    intro h
    have l := sigma.len_img lengths a
    rw [h,ForkItinerary.len_nil] at l
    exact (mul_pos hb (lengths.1 _)).ne' l.symm
  have someS : S.Nonempty := by
    obtain ⟨o,ho,mx⟩ := T.exists_max_image (fun t => min (ell t.1) (ell t.2.1)) hn
    have child : sigma.IsChild beta ell o
        ((sigma.img o.1)[0]'(pos _), (sigma.img o.2.1)[0]'(pos _), 0) := by
      refine ⟨0,0,pos _,pos _,by simp [aligned _ ho,pos_zero],lengths.1 _,neg_lt_zero.mpr (lengths.1 _)⟩
    have hc := tr.closed _ ho _ child
    refine ⟨_,Finset.mem_filter.mpr ⟨hc,?_⟩⟩
    by_contra hne
    have h := (equal_or_end lengths tr aligned ho (pos _) (pos _)
      (by simp [pos_zero]) hne).resolve_right hb.not_ge
    rw [pos_zero,zero_add] at h
    exact (lt_mul_of_one_lt_left (lt_min (lengths.1 _) (lengths.1 _)) pisot.2.1).not_ge
      (h.trans (mx _ hc))
  have closed : ∀ o ∈ S, ∀ c, sigma.IsChild beta ell o c → c ∈ S := by
    intro o ho c h
    obtain ⟨ht,eq⟩ := Finset.mem_filter.mp ho
    have hc := tr.closed _ ht _ h
    refine Finset.mem_filter.mpr ⟨hc,?_⟩
    obtain ⟨i,j,hi,hj,rfl,_⟩ := h
    have start := aligned _ hc
    simp only [aligned _ ht,mul_zero,zero_add,sub_eq_zero] at start
    by_contra ne
    have e := (equal_or_end lengths tr aligned ht hi hj start.symm ne).resolve_right hb.not_ge
    rw [eq,min_self] at e
    have a := (sigma.img_tile_bounds lengths _ _ hi).2
    have b := (sigma.img_tile_bounds lengths _ _ hj).2
    rw [eq] at a
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [min_eq_left lt.le] at e
      linarith
    · rw [min_eq_right gt.le] at e
      linarith
  obtain ⟨o,ho,h⟩ := TileStates.trap_has_straddling_state hp pisot lengths hpq hq0 S someS
    (fun o ho => ⟨tr.overlap _ (Finset.mem_filter.mp ho).1,tr.noncoin _ (Finset.mem_filter.mp ho).1⟩) closed
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ho
  exact h.elim (fun h => h (aligned _ ht)) (fun h => h he)

/-- On a finite family of reachable states, it is enough to check the
ones with genuinely displaced starts. -/
theorem hit_of_displaced (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (U V : Finset (Tile (p+1))) (B : Finset (RelativePair (p+1)))
    (mem : (B : Set (RelativePair (p+1))) = returns sigma ell U V)
    (hit : ∀ z ∈ B, (∃ k, Meets sigma k z) ↔ Meets sigma B.card z)
    (cross : ∀ z ∈ B, observedLength ell z.2.2 ≠ 0 → Meets sigma B.card z) :
    ∀ z ∈ B, Meets sigma B.card z := by
  obtain ⟨T,tr,spec⟩ := missed_states_closed pisot lengths U V B mem hit
  intro z hz
  by_contra miss
  have hn : T.Nonempty := ⟨_,(spec _).mpr ⟨z,hz,miss,rfl⟩⟩
  obtain ⟨o,ho,off⟩ := missed_offset hp pisot lengths hpq hq0 hn tr
  obtain ⟨w,hw,none,rfl⟩ := (spec o).mp ho
  exact none (cross w hw off)

/-- The integral unit ghost and its exact finite return test, with no
hypothesis on the substitution words beyond the one-ghost split. -/
theorem one_ghost_decomposition (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0) :
    ∃ (G ψ : Fin (p+1) → ℤ) (B : Finset (RelativePair (p+1))),
      let u := wordOfVec (fun a => (G a).toNat)
      let v := wordOfVec (fun a => (-G a).toNat)
      ab u - ab v = G ∧ ψ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G = 0 ∧
      bdRow Dsp ⬝ᵥ Dsp.projChain (ghostPair u v) = 0 ∧
      aug (ghostRow Dsp ψ ⬝ᵥ Dsp.projChain (ghostPair u v)) = 1 ∧
      (∀ z, z ∈ B ↔ ∃ k < B.card, OccursAt sigma ell (patch u) (patch v) k z) ∧
      (∀ k z, OccursAt sigma ell (patch u) (patch v) k z → z ∈ B) ∧
      (∀ z ∈ B, (∃ k, Meets sigma k z) ↔ Meets sigma B.card z) ∧
      (Slow sigma ell (ghostPair u v) ↔
        ∀ z ∈ B, observedLength ell z.2.2 ≠ 0 → Meets sigma B.card z) ∧
      ((∀ z ∈ B, observedLength ell z.2.2 ≠ 0 → Meets sigma B.card z) → TrapFree sigma beta ell) := by
  obtain ⟨G,ψ,_,pm,mg,_,diff,cycle,count,_⟩ := build_ghost_pair Dsp hpq hq0
  let u := wordOfVec (fun a => (G a).toNat)
  let v := wordOfVec (fun a => (-G a).toNat)
  have hb := zero_lt_one.trans pisot.2.1
  have eq : len ell u = len ell v := by
    have h := ell_pow_hom lengths 1 G
    rw [pow_one,mg,obs_zero] at h
    rw [len_ab,len_ab,← sub_eq_zero,← obsLen_sub,show ab u - ab v = G from diff]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hb _).ne'
  obtain ⟨B,init,all,hit,iff⟩ := finite_word_decomposition pisot lengths u v eq
  have mem : (B : Set (RelativePair (p+1))) = returns sigma ell (patch u) (patch v) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,_,h⟩ := (init z).mp hz
      exact ⟨k,h⟩
    · rintro ⟨k,h⟩
      exact all k z h
  have cover := hit_of_displaced hp pisot lengths hpq hq0 _ _ B mem hit
  have slowIff : Slow sigma ell (ghostPair u v) ↔
      ∀ z ∈ B, observedLength ell z.2.2 ≠ 0 → Meets sigma B.card z :=
    ⟨fun h z hz _ => iff.mp h z hz, fun h => iff.mpr (cover h)⟩
  refine ⟨G,ψ,B,diff,pm,mg,cycle,count,init,all,hit,slowIff,fun h => ?_⟩
  exact trapFree_of_slow_projected_cycle pisot lengths Dsp hpq hq0 pm _
    cycle (slowIff.mpr h) (count ▸ one_ne_zero)



/-- A finite stopping rule. If the next level contains only states seen
earlier, then every subsequent level does too. -/
theorem return_stabilization {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ}
    (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    (U V : Finset (Tile n)) (B : Finset (RelativePair n)) (K : ℕ)
    (seen : ∀ z, z ∈ B ↔ ∃ k < K, OccursAt σ ℓ U V k z)
    (stop : ∀ z, OccursAt σ ℓ U V K z → z ∈ B) :
    (B : Set (RelativePair n)) = returns σ ℓ U V := by
  have reach (k : ℕ) : ∀ z, OccursAt σ ℓ U V k z → z ∈ B := by
    induction k with
    | zero =>
      intro z hz
      rcases Nat.eq_zero_or_pos K with e|lt
      · exact stop z (e.symm ▸ hz)
      · exact (seen z).mpr ⟨_,lt,hz⟩
    | succ k ih =>
      intro z hz
      obtain ⟨w, hw, play⟩ := replay_return lengths hb hz
      obtain ⟨j,hj,h⟩ := (seen w).mp (ih _ hw)
      rcases (Nat.succ_le_of_lt hj).lt_or_eq with lt|e
      · exact (seen z).mpr ⟨_,lt,play _ h⟩
      · exact stop z (e ▸ play _ h)
  ext z
  constructor
  · intro hz
    obtain ⟨k,_,occ⟩ := (seen z).mp hz
    exact ⟨k,occ⟩
  · rintro ⟨k,hk⟩
    exact reach k z hk

/-- The finite test can be applied to any two equal-length words with
different counts, even if they are not factors of a common supertile.
All tests concern levels at most max K B.card. -/
theorem trapFree_of_finite_returns (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (u v : List (Fin (p+1))) (ne : ab u ≠ ab v) (eq : len ell u = len ell v)
    (B : Finset (RelativePair (p+1))) (K : ℕ)
    (seen : ∀ z, z ∈ B ↔ ∃ k < K, OccursAt sigma ell (patch u) (patch v) k z)
    (stop : ∀ z, OccursAt sigma ell (patch u) (patch v) K z → z ∈ B)
    (check : ∀ z ∈ B, observedLength ell z.2.2 ≠ 0 → Meets sigma B.card z) :
    TrapFree sigma beta ell := by
  have hb := zero_lt_one.trans pisot.2.1
  have mem := return_stabilization lengths hb _ _ B K seen stop
  obtain ⟨B',mem',hit⟩ := finite_return_depth pisot lengths (patch u) (patch v)
  have e : B' = B := Finset.coe_injective (mem'.trans mem.symm)
  subst B'
  have done := hit_of_displaced hp pisot lengths hpq hq0 _ _ B mem hit check
  have slow := slow_from_returns lengths pisot.2.1 u v eq B.card
    (fun z hz => done z (by rw [← mem] at hz; exact hz))
  obtain ⟨G,ψ,outer,_,mg,_⟩ := build_ghost_pair Dsp hpq hq0
  have he : observedLength ell (ab u - ab v) = 0 := by
    rw [obsLen_sub, ← len_ab, ← len_ab, eq, sub_self]
  have line := Dsp.ell_line hb (ghostsDie_of_pisot pisot lengths) lengths outer mg _ he
  have bal : sigma.mat *ᵥ ab u = sigma.mat *ᵥ ab v := by
    rw [← sub_eq_zero,← Matrix.mulVec_sub,line,Matrix.mulVec_smul,mg,smul_zero]
  obtain ⟨ν,pm,cycle,count⟩ := ghost_pair_witness pisot lengths Dsp hpq hq0 u v ne bal
  exact trapFree_of_slow_projected_cycle pisot lengths Dsp hpq hq0 pm _ cycle slow count


/-! ## Integer area at exact overlap growth -/

section Area
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {σ : Subst n} {ℓ : Fin n → ℝ}

private theorem interval_vector (lengths : σ.LengthVec beta ℓ) (hb : 0 < beta)
    (Dsp : SplitData σ) (o : Overlap n) (ov : IsOverlap ℓ o)
    (addr : ∃ v, observedLength ℓ v = o.2.2) :
    ∃ D : Fin n → ℤ, Dsp.P *ᵥ D = D ∧ observedLength ℓ D = olen ℓ o := by
  obtain ⟨v,hv⟩ := addr
  let x : Fin n → ℤ := if ℓ o.1 ≤ o.2.2 + ℓ o.2.1 then Pi.single o.1 1 else v + Pi.single o.2.1 1
  let y : Fin n → ℤ := if 0 ≤ o.2.2 then v else 0
  have hx : observedLength ℓ x = min (ℓ o.1) (o.2.2 + ℓ o.2.1) := by
    unfold x
    split
    · rw [obs_single,min_eq_left (by assumption)]
    · rw [obsLen_add,hv,obs_single,min_eq_right (by linarith)]
  have hy : observedLength ℓ y = max 0 o.2.2 := by
    unfold y
    split
    · rw [hv,max_eq_right (by assumption)]
    · rw [obs_zero,max_eq_left (by linarith)]
  refine ⟨Dsp.P *ᵥ (x-y),by rw [Matrix.mulVec_mulVec,Dsp.idem],?_⟩
  have h := taylorCoeff_projLau lengths hb Dsp 1 (mon (x-y))
  rw [Dsp.projLau_mon,taylorCoeff_one_idx,taylorCoeff_one_idx,ev_mon,ev_mon] at h
  rw [h,obsLen_sub,hx,hy]
  have pos := olen_pos_of_isOverlap lengths.1 ov
  unfold olen ovl at *
  exact (max_eq_right (by exact le_of_not_gt fun e => by rw [max_eq_left e.le] at pos; exact lt_irrefl _ pos)).symm

omit [DecidableEq ι] in
private theorem length_sum_int (ℓ : Fin n → ℝ) (x : ι → Fin n → ℤ) (c : ι → ℤ) :
    observedLength ℓ (∑ i, c i • x i) = ∑ i, observedLength ℓ (x i) * (c i : ℝ) := by
  unfold observedLength
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Lift scalar conservation to the projected integer lattice, with multiplicities. -/
theorem balance_transport (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ℓ) (Dsp : SplitData σ)
    (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ)
    (fixed : ∀ i, Dsp.P *ᵥ x i = x i)
    (mass : ∀ i, ∑ j, observedLength ℓ (x j) * (A j i : ℝ) = beta * observedLength ℓ (x i))
    (m : ℕ) (i : ι) :
    ∑ j, (A^m) j i • x j = (σ.mat^m) *ᵥ x i := by
  have one (l : ι) : ∑ j, A j l • x j = σ.mat *ᵥ x l := by
    apply Dsp.ell_inj_on_proj (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot lengths) lengths
    · simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, fixed]
    · rw [Matrix.mulVec_mulVec,Dsp.comm,← Matrix.mulVec_mulVec,fixed]
    · rw [length_sum_int,mass]
      simpa using (ell_pow_hom lengths 1 (x l)).symm
  induction m with
  | zero => simp [Matrix.one_apply,ite_smul]
  | succ m ih =>
    rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,← ih,Matrix.mulVec_sum]
    simp only [Matrix.mul_apply,Finset.sum_smul,Matrix.mulVec_smul,← one,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm,mul_smul]

private theorem collinear_lengths {x y : Fin n → ℤ}
    (h : ∀ a b, x a * y b - x b * y a = 0) (a : Fin n) :
    (x a : ℝ) * observedLength ℓ y = (y a : ℝ) * observedLength ℓ x := by
  unfold observedLength
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have eq : (x a : ℝ) * y b = (x b : ℝ) * y a := by exact_mod_cast sub_eq_zero.mp (h a b)
  linear_combination ℓ b * eq

/-- At some common depth at most the number of states, a parent must
carry two descendant directions with at least one unit of integer area. -/
theorem area_in_finite_depth (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ)
    (hb : 0 < beta) (irr : ∀ k : ℕ, 1 ≤ k → ∀ r : ℚ, beta^k ≠ (r:ℝ))
    (l : Fin n → ℝ) (pos : ∀ a, 0 < observedLength l (x a)) (i : ι)
    (mass : ∀ m : ℕ, ∑ j, observedLength l (x j) * ((A^m) j i : ℝ) =
        beta^m * observedLength l (x i)) :
    ∃ m : ℕ, m ≤ Fintype.card ι ∧ ∃ j k, (A^m) j i ≠ 0 ∧ (A^m) k i ≠ 0 ∧
      ∃ a b, 1 ≤ |x j a * x k b - x j b * x k a| := by
  classical
  by_contra! no
  have ray (m : ℕ) (hm : m ≤ Fintype.card ι) :
      ∃ j : ι, ∃ c : ℚ, beta^m * observedLength l (x i) = (c:ℝ) * observedLength l (x j) := by
    obtain ⟨j,hj⟩ : ∃ j, (A^m) j i ≠ 0 := by
      by_contra! h
      have e := mass m
      simp only [h,Int.cast_zero,mul_zero,Finset.sum_const_zero] at e
      exact (mul_pos (pow_pos hb m) (pos i)).ne' e.symm
    obtain ⟨a,ha⟩ : ∃ a, x j a ≠ 0 := by
      by_contra! h
      have e := pos j
      simp [observedLength,h] at e
    have nz : (x j a : ℝ) ≠ 0 := by exact_mod_cast ha
    refine ⟨j,(∑ k, ((A^m) k i : ℚ) * x k a) / x j a,?_⟩
    rw [← mass]
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff nz, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (A^m) k i = 0
    · simp [hk]
    have line (b c) : x j b * x k c - x j c * x k b = 0 := by
      have e := no m hm j k hj hk b c
      exact by_contra fun ne => e.not_ge (Int.add_one_le_of_lt (abs_pos.mpr ne))
    have eq := collinear_lengths (ℓ := l) line a
    linear_combination ((A^m) k i : ℝ) * eq
  choose f c h using fun m : Fin (Fintype.card ι + 1) => ray m.val (Nat.le_of_lt_succ m.isLt)
  obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog lt : u < v generalizing u v
  · exact this v u ne.symm same.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  have cu : (c u : ℝ) ≠ 0 := by
    intro z
    have e := h u
    rw [z,zero_mul] at e
    exact (mul_pos (pow_pos hb _) (pos i)).ne' e
  apply irr (v.val - u.val) (by omega) (c v / c u)
  push_cast
  rw [eq_div_iff cu]
  apply mul_right_cancel₀ (pos (f u)).ne'
  rw [mul_assoc,← h u,← mul_assoc,← pow_add,Nat.sub_add_cancel lt.le,h v,same]

private theorem powers_nonneg (A : Matrix ι ι ℤ) (ha : ∀ i j, 0 ≤ A i j)
    (m : ℕ) (i j : ι) : 0 ≤ (A^m) i j := by
  induction m generalizing i with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (ha _ _) (ih r)

/-- All parents branch in arithmetic directions at the same depth. -/
theorem uniform_area (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hb : 0 < beta) (irr : ∀ k : ℕ, 1 ≤ k → ∀ r : ℚ, beta^k ≠ (r:ℝ))
    (l : Fin n → ℝ) (pos : ∀ a, 0 < observedLength l (x a))
    (mass : ∀ (m : ℕ) i, ∑ j, observedLength l (x j) * ((A^m) j i : ℝ) =
        beta^m * observedLength l (x i))
    (N : ℕ) (hN : Fintype.card ι ≤ N) (i : ι) :
    ∃ j k, 0 < (A^N) j i ∧ 0 < (A^N) k i ∧ ∃ a b,
      1 ≤ |x j a * x k b - x j b * x k a| := by
  classical
  have child (m : ℕ) : ∃ j, 0 < (A^m) j i := by
    by_contra! h
    have e := mass m i
    have z : ∀ j, (A^m) j i = 0 := fun j => le_antisymm (h j) (powers_nonneg A ha m j i)
    simp only [z,Int.cast_zero,mul_zero,Finset.sum_const_zero] at e
    exact (mul_pos (pow_pos hb m) (pos i)).ne' e.symm
  obtain ⟨j,hj⟩ := child N
  obtain ⟨a,ha'⟩ : ∃ a, x j a ≠ 0 := by
    by_contra! h
    have e := pos j
    simp [observedLength,h] at e
  have nz : (x j a : ℝ) ≠ 0 := by exact_mod_cast ha'
  by_contra! no
  have ray (m : ℕ) (hm : m ≤ Fintype.card ι) :
      ∃ w : ι, ∃ c : ℚ, beta^m * observedLength l (x w) = (c:ℝ) * observedLength l (x j) := by
    obtain ⟨w,hw⟩ := child (N-m)
    refine ⟨w,(∑ k, ((A^m) k w : ℚ) * x k a) / x j a,?_⟩
    rw [← mass]
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff nz, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (A^m) k w = 0
    · simp [hk]
    have reach : 0 < (A^N) k i := by
      have e : A^N = A^m * A^(N-m) := by rw [← pow_add,Nat.add_sub_of_le (hm.trans hN)]
      rw [e,Matrix.mul_apply]
      exact (mul_pos ((powers_nonneg A ha m k w).lt_of_ne (Ne.symm hk)) hw).trans_le
        (Finset.single_le_sum (f := fun r => (A^m) k r * (A^(N-m)) r i)
          (fun _ _ => mul_nonneg (powers_nonneg A ha _ _ _) (powers_nonneg A ha _ _ _))
          (Finset.mem_univ w))
    have line (b c) : x j b * x k c - x j c * x k b = 0 := by
      have e := no j k hj reach b c
      exact by_contra fun ne => e.not_ge (Int.add_one_le_of_lt (abs_pos.mpr ne))
    have eq := collinear_lengths (ℓ := l) line a
    linear_combination ((A^m) k w : ℝ) * eq
  choose f c h using fun m : Fin (Fintype.card ι + 1) => ray m.val (Nat.le_of_lt_succ m.isLt)
  obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog lt : u < v generalizing u v
  · exact this v u ne.symm same.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  have cu : (c u : ℝ) ≠ 0 := by
    intro z
    have e := h u
    rw [z,zero_mul] at e
    exact (mul_pos (pow_pos hb _) (pos _)).ne' e
  apply irr (v.val - u.val) (by omega) (c v / c u)
  push_cast
  rw [eq_div_iff cu]
  apply mul_right_cancel₀ (pos j).ne'
  rw [mul_assoc,← h u,← mul_assoc,← pow_add,Nat.sub_add_cancel lt.le,same,h v]

/-- The two vectors span at least one lattice unit in some coordinate plane. -/
def Apart (x y : Fin n → ℤ) : Prop :=
  ∃ a b, 1 ≤ |x a * y b - x b * y a|

private theorem apart_or {x y w : Fin n → ℤ} (ne : w ≠ 0) (area : Apart x y) :
    Apart w x ∨ Apart w y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change w i ≠ 0 at hi
  have col (z : Fin n → ℤ) (h : ¬ Apart w z) (a) : w i * z a = w a * z i := by
    by_contra c
    exact h ⟨i,a,Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr c))⟩
  by_contra! h
  obtain ⟨a,b,e⟩ := area
  have zero : x a * y b - x b * y a = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hi hi)
    rw [mul_zero]
    linear_combination
      w i * y b * col x h.1 a + w a * x i * col y h.2 b -
      w i * y a * col x h.1 b - w b * x i * col y h.2 a
  simp [zero] at e

open Classical in
/-- Uniform escape from every line. The lower bound is a fraction of
total length, with multiplicity, independent of the parent, depth or line. -/
theorem area_packing (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hb : 0 < beta) (irr : ∀ k : ℕ, 1 ≤ k → ∀ r : ℚ, beta^k ≠ (r:ℝ))
    (l : Fin n → ℝ) (pos : ∀ a, 0 < observedLength l (x a))
    (mass : ∀ (m : ℕ) i, ∑ j, observedLength l (x j) * ((A^m) j i : ℝ) =
        beta^m * observedLength l (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (i : ι) (w : Fin n → ℤ), w ≠ 0 →
      c * (beta^(Fintype.card ι + m) * observedLength l (x i)) ≤
        ∑ j ∈ Finset.univ.filter (fun j => Apart w (x j)),
          observedLength l (x j) * ((A^(Fintype.card ι + m)) j i : ℝ) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1,one_pos,fun _ i => isEmptyElim i⟩
  | inr h =>
    let N := Fintype.card ι
    let L := fun a => observedLength l (x a)
    obtain ⟨a,_,lo⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
    obtain ⟨b,_,hi⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
    let c := L a / (beta^N * L b)
    have hc : 0 < c := div_pos (pos a) (mul_pos (pow_pos hb N) (pos b))
    refine ⟨c,hc,?_⟩
    intro m i w hw
    let S := Finset.univ.filter fun j => Apart w (x j)
    have base (r : ι) : c * (beta^N * L r) ≤ ∑ j ∈ S, L j * ((A^N) j r : ℝ) := by
      obtain ⟨j,k,hj,hk,area⟩ := uniform_area A x ha hb irr l pos mass N le_rfl r
      obtain ⟨t,ht,ha'⟩ : ∃ t, 0 < (A^N) t r ∧ Apart w (x t) := by
        rcases apart_or hw area with e|e
        · exact ⟨j,hj,e⟩
        · exact ⟨k,hk,e⟩
      have ht1 : (1:ℝ) ≤ ((A^N) t r : ℝ) := by exact_mod_cast Int.add_one_le_of_lt ht
      have den := mul_pos (pow_pos hb N) (pos b)
      calc
        _ ≤ c * (beta^N * L b) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hi r (Finset.mem_univ _)) (pow_pos hb N).le) hc.le
        _ = L a := div_mul_cancel₀ _ den.ne'
        _ ≤ L t := lo t (Finset.mem_univ _)
        _ ≤ L t * ((A^N) t r : ℝ) := le_mul_of_one_le_right (pos t).le ht1
        _ ≤ _ := Finset.single_le_sum (f := fun j => L j * ((A^N) j r : ℝ))
          (fun j _ => mul_nonneg (pos j).le (by exact_mod_cast (powers_nonneg A ha N j r)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩)
    calc
      _ = ∑ r, c * (beta^N * L r) * ((A^m) r i : ℝ) := by
        rw [pow_add,mul_assoc (beta^N),← mass m i,Finset.mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by unfold L; ring
      _ ≤ ∑ r, (∑ j ∈ S, L j * ((A^N) j r : ℝ)) * ((A^m) r i : ℝ) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (base r)
          (by exact_mod_cast (powers_nonneg A ha m r i))
      _ = _ := by
        simp only [pow_add,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul,
          Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
end Area

open Classical in
/-- Arithmetic packing on the actual overlap matrix, including both sheets.
No parity or norm-one requirement on the constant coefficient of q. -/
theorem trap_area_packing (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (T : Finset (Overlap (p+1))) (tr : sigma.IsTrapSet beta ell T)
    (addr : ∀ o ∈ T, ∃ v, observedLength ell v = o.2.2) :
    let A := sigma.trapMat beta ell T
    let N := Fintype.card {o // o ∈ swapClose T}
    ∃ x : {o // o ∈ swapClose T} → Fin (p+1) → ℤ,
      (∀ i, Dsp.P *ᵥ x i = x i ∧ observedLength ell (x i) = olen ell i.1) ∧
      (∀ m : ℕ, ∀ i, ∑ j, (A^m) j i • x j = (sigma.mat^m) *ᵥ x i) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) i (w : Fin (p+1) → ℤ), w ≠ 0 →
        c * (beta^(N+m) * olen ell i.1) ≤
          ∑ j ∈ Finset.univ.filter (fun j => Apart w (x j)),
            olen ell j.1 * ((A^(N+m)) j i : ℝ) := by
  classical
  intro A N
  have hb := zero_lt_one.trans pisot.2.1
  have address (i : {o // o ∈ swapClose T}) : ∃ v, observedLength ell v = i.1.2.2 := by
    have hi := i.property
    simp only [swapClose,Finset.mem_union,Finset.mem_image] at hi
    rcases hi with h|⟨o,h,eq⟩
    · exact addr _ h
    obtain ⟨v,hv⟩ := addr o h
    refine ⟨0-v,?_⟩
    rw [obsLen_sub,obs_zero,hv,zero_sub,← eq]
    rfl
  choose x fixed obs using fun i : {o // o ∈ swapClose T} =>
    interval_vector lengths hb Dsp i.val (((tr.swapClose sigma).1 _ i.property).1) (address i)
  have pos (i) : 0 < observedLength ell (x i) := by
    rw [obs]
    exact olen_pos_of_isOverlap lengths.1 (((tr.swapClose sigma).1 _ i.property).1)
  have one (i) : ∑ j, observedLength ell (x j) * (A j i : ℝ) = beta * observedLength ell (x i) := by
    simp only [obs]
    exact sigma.trapMat_eigen lengths hb tr i
  have trans := balance_transport pisot lengths Dsp A x fixed one
  have mass (m : ℕ) (i) : ∑ j, observedLength ell (x j) * ((A^m) j i : ℝ) =
      beta^m * observedLength ell (x i) := by
    rw [← length_sum_int, trans,ell_pow_hom lengths]
  have nonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    unfold A trapMat
    exact Int.natCast_nonneg _
  have irr := pisot_pow_irrational (factor_pisot pisot hpq hq0) hq0
    ((pisot_q_data pisot hpq hq0).2.1.symm ▸ hp : 2 ≤ q.natDegree)
  obtain ⟨c,hc,pack⟩ := area_packing A x nonneg hb irr ell pos mass
  refine ⟨x,fun i => ⟨fixed i,obs i⟩,trans,c,hc,?_⟩
  simpa only [obs] using pack

open Classical in
/-- For the finite return test, failure at the deadline forces a positive
fraction of the product measure onto pairs spanning nonzero lattice area. -/
theorem missed_pair_packing (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (U V : Finset (Tile (p+1))) (B : Finset (RelativePair (p+1)))
    (mem : (B : Set (RelativePair (p+1))) = returns sigma ell U V)
    (hit : ∀ z ∈ B, (∃ k, Meets sigma k z) ↔ Meets sigma B.card z)
    (miss : ∃ z ∈ B, ¬ Meets sigma B.card z) :
    ∃ T : Finset (Overlap (p+1)), sigma.IsTrapSet beta ell T ∧
      (∃ o ∈ T, o.2.2 ≠ 0) ∧
      (∀ o, o ∈ T ↔ ∃ z ∈ B, ¬ Meets sigma B.card z ∧ overlapOf ell z = o) ∧
      let A := sigma.trapMat beta ell T
      let N := Fintype.card {o // o ∈ swapClose T}
      ∃ x : {o // o ∈ swapClose T} → Fin (p+1) → ℤ,
        (∀ i, Dsp.P *ᵥ x i = x i ∧ observedLength ell (x i) = olen ell i.1) ∧
        (∀ m : ℕ, ∀ i, ∑ j, (A^m) j i • x j = (sigma.mat^m) *ᵥ x i) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (i : {o // o ∈ swapClose T}),
          let W := fun j => olen ell j.1 * ((A^(N+m)) j i : ℝ)
          (∑ j, W j) = beta^(N+m) * olen ell i.1 ∧
          c * (∑ j, W j)^2 ≤ ∑ j, W j * ∑ k ∈ Finset.univ.filter
            (fun k => Apart (x j) (x k)), W k := by
  classical
  obtain ⟨T,tr,spec⟩ := missed_states_closed pisot lengths U V B mem hit
  obtain ⟨z,hz,bad⟩ := miss
  have hn : T.Nonempty := ⟨_,(spec _).mpr ⟨z,hz,bad,rfl⟩⟩
  have addr (o) (ho : o ∈ T) : ∃ v, observedLength ell v = o.2.2 := by
    obtain ⟨w,_,_,rfl⟩ := (spec o).mp ho
    exact ⟨w.2.2,rfl⟩
  obtain ⟨x,ox,trans,c,hc,pack⟩ := trap_area_packing hp pisot lengths Dsp hpq hq0 T tr addr
  refine ⟨T,tr,missed_offset hp pisot lengths hpq hq0 hn tr,spec,?_⟩
  intro A N
  refine ⟨x,ox,trans,c,hc,?_⟩
  intro m i W
  have exactMass : (∑ j, W j) = beta^(N+m) * olen ell i.1 := by
    have e := congrArg (observedLength ell) (trans (N+m) i)
    rw [length_sum_int,ell_pow_hom lengths] at e
    simpa only [fun a => (ox a).2] using e
  have pos (j : {o // o ∈ swapClose T}) : 0 < olen ell j.1 :=
    olen_pos_of_isOverlap lengths.1 (((tr.swapClose sigma).1 _ j.property).1)
  have nn (j k) : 0 ≤ A j k := by
    unfold A trapMat
    exact Int.natCast_nonneg _
  refine ⟨exactMass,?_⟩
  rw [sq,← mul_assoc,mul_comm (c * _),Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
  · have ne : x j ≠ 0 := by
      intro e
      have h := (ox j).2
      rw [e,obs_zero] at h
      exact (pos j).ne h
    rw [exactMass]
    exact pack m i (x j) ne
  · exact mul_nonneg (pos j).le (by exact_mod_cast powers_nonneg A nn (N+m) j i)


/-- Before projection a family of integral representatives differs from
its exact transport by a single explicitly counted ghost term. -/
theorem raw_transport {ι : Type} [Fintype ι] [DecidableEq ι]
    (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (A : Matrix ι ι ℤ) (y : ι → Fin (p+1) → ℤ)
    (trans : ∀ m : ℕ, ∀ i, ∑ j, (A^m) j i • (Dsp.P *ᵥ y j) =
      (sigma.mat^m) *ᵥ (Dsp.P *ᵥ y i)) :
    ∃ G ψ : Fin (p+1) → ℤ, ψ ⬝ᵥ G = 1 ∧ ψ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G = 0 ∧
      ∀ m : ℕ, ∀ i, (∑ j, (A^(m+1)) j i • y j) - (sigma.mat^(m+1)) *ᵥ y i =
        (∑ j, (A^(m+1)) j i * (ψ ⬝ᵥ y j)) • G := by
  obtain ⟨G,ψ,outer,one,pm,mg⟩ := split_outer_pure Dsp hpq hq0
  have dec (i) : y i - Dsp.P *ᵥ y i = (ψ ⬝ᵥ y i) • G := by
    have h := congrArg (fun M => M *ᵥ y i) outer
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,op_smul_eq_smul] at h
    exact h
  refine ⟨G,ψ,one,pm,mg,fun m i => ?_⟩
  have equal : (sigma.mat^(m+1)) *ᵥ y i = (sigma.mat^(m+1)) *ᵥ (Dsp.P *ᵥ y i) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, dec, Matrix.mulVec_smul, pow_succ,
      ← Matrix.mulVec_mulVec, mg, Matrix.mulVec_zero, smul_zero]
  rw [equal, ← trans, ← Finset.sum_sub_distrib,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub,dec,smul_smul]


/-! ## Moving lattice directions -/
section Moving
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def areaCoord (w v : Fin n → ℤ) (a b : Fin n) : ℤ := w a * v b - w b * v a

def colAt (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ) (i : ι) (m : ℕ) :=
  ∑ j, (A^m) j i • x j

theorem signed_at (A : Matrix ι ι ℤ) (x : ι → Fin n → ℤ) (i : ι) (m : ℕ)
    (w : Fin n → ℤ) (a b : Fin n) :
    ∑ j, (A^m) j i * areaCoord w (x j) a b = areaCoord w (colAt A x i m) a b := by
  simp only [areaCoord,colAt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem successive_apart (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (v : Fin (p+1) → ℤ) (pos : 0 < observedLength ell v) (m : ℕ) :
    Apart ((sigma.mat^(m+1)) *ᵥ v) ((sigma.mat^m) *ᵥ v) := by
  have hb := zero_lt_one.trans pisot.2.1
  let u := (sigma.mat^m) *ᵥ v
  let w := (sigma.mat^(m+1)) *ᵥ v
  have hu : 0 < observedLength ell u := by
    unfold u
    rw [ell_pow_hom lengths]
    exact mul_pos (pow_pos hb _) pos
  obtain ⟨a,ha⟩ : ∃ a, u a ≠ 0 := by
    by_contra! h
    simp [observedLength,h] at hu
  have irr := pisot_pow_irrational (factor_pisot pisot hpq hq0) hq0
    ((pisot_q_data pisot hpq hq0).2.1.symm ▸ hp : 2 ≤ q.natDegree) 1 le_rfl
    ((w a : ℚ) / u a)
  change Apart w u
  by_contra bad
  have zero (i j) : w i * u j - w j * u i = 0 := by
    by_contra ne
    exact bad ⟨i,j,Int.add_one_le_of_lt (abs_pos.mpr ne)⟩
  have h := collinear_lengths (ℓ := ell) zero a
  have ew : observedLength ell w = beta * observedLength ell u := by
    unfold u w
    rw [ell_pow_hom lengths,ell_pow_hom lengths,pow_succ',mul_assoc]
  rw [ew] at h
  apply irr
  push_cast
  rw [pow_one,eq_div_iff (by exact_mod_cast ha : (u a : ℝ) ≠ 0)]
  apply mul_right_cancel₀ hu.ne'
  linear_combination -h

/-- The actual nonzero ghost row is the scalar detector of the signed
area of an arbitrary moving integral reference against the transported
projected parent. Summing the minors against ψ removes the along-column
component exactly. -/
theorem ghost_area_contraction (ψ w v : Fin n → ℤ) (hv : ψ ⬝ᵥ v = 0) (b : Fin n) :
    ∑ a, ψ a * areaCoord w v a b = (ψ ⬝ᵥ w) * v b := by
  have e : (∑ a, ψ a * areaCoord w v a b) =
      (ψ ⬝ᵥ w) * v b - w b * (ψ ⬝ᵥ v) := by
    rw [dotProduct,dotProduct,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by unfold areaCoord; ring
  rw [e,hv,mul_zero,sub_zero]

/-- Integer quantization. A nonzero ghost charge forces full-size
signed area for any moving reference, with no bound on its size. -/
theorem moving_ghost_gap (lengths : sigma.LengthVec beta ell)
    (v : Fin (p+1) → ℤ) (m : ℕ) (ψ w : Fin (p+1) → ℤ)
    (hv : ψ ⬝ᵥ ((sigma.mat^m) *ᵥ v) = 0) (hw : ψ ⬝ᵥ w ≠ 0) :
    beta^m * observedLength ell v ≤
    |∑ b, ell b * ((∑ a, ψ a * areaCoord w ((sigma.mat^m) *ᵥ v) a b : ℤ) : ℝ)| := by
  simp only [ghost_area_contraction ψ w _ hv, Int.cast_mul]
  have h : (1:ℝ) ≤ |((ψ ⬝ᵥ w : ℤ) : ℝ)| := by
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr hw)
  rw [← ell_pow_hom lengths]
  have e (z : Fin (p+1) → ℤ) :
      (∑ b, ell b * ((↑(ψ ⬝ᵥ w) : ℝ) * z b)) =
        (↑(ψ ⬝ᵥ w) : ℝ) * observedLength ell z := by
    rw [observedLength,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,abs_mul]
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) h)

noncomputable def ghostArea (l : Fin n → ℝ) (ψ w v : Fin n → ℤ) : ℝ :=
  ∑ b, l b * ((∑ a, ψ a * areaCoord w v a b : ℤ) : ℝ)

private theorem ghostArea_value (l : Fin n → ℝ) (ψ w v : Fin n → ℤ)
    (hv : ψ ⬝ᵥ v = 0) :
    ghostArea l ψ w v = ((ψ ⬝ᵥ w : ℤ) : ℝ) * observedLength l v := by
  simp only [ghostArea,ghost_area_contraction ψ w v hv, Int.cast_mul,
    observedLength, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact moving threshold for every integral representative of the
next column. The integer multiple is computed before any projection. -/
theorem moving_lift_threshold (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma)
    {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (A : Matrix ι ι ℤ) (x : ι → Fin (p+1) → ℤ)
    (fixed : ∀ i, Dsp.P *ᵥ x i = x i)
    (pos : ∀ i, 0 < observedLength ell (x i))
    (trans : ∀ m : ℕ, ∀ i, ∑ j, (A^m) j i • x j = (sigma.mat^m) *ᵥ x i) :
    ∃ G ψ : Fin (p+1) → ℤ, ψ ⬝ᵥ G = 1 ∧ ψ ᵥ* sigma.mat = 0 ∧
    ∀ i m, ψ ⬝ᵥ colAt A x i m = 0 ∧
      ∀ w, observedLength ell w = beta^(m+1) * observedLength ell (x i) →
        w - colAt A x i (m+1) = (ψ ⬝ᵥ w) • G ∧
        ghostArea ell ψ w (colAt A x i m) / (beta^m * observedLength ell (x i)) =
          ((ψ ⬝ᵥ w : ℤ) : ℝ) ∧
        (|ghostArea ell ψ w (colAt A x i m)| < beta^m * observedLength ell (x i) ↔
          w = colAt A x i (m+1)) := by
  obtain ⟨G,ψ,outer,one,pm,mg⟩ := split_outer_pure Dsp hpq hq0
  have hb := zero_lt_one.trans pisot.2.1
  have zero (i) (m : ℕ) : ψ ⬝ᵥ colAt A x i m = 0 := by
    have h : (1-Dsp.P) *ᵥ colAt A x i m = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [colAt,Matrix.mulVec_sum, Matrix.mulVec_smul,fixed,sub_self]
    rw [outer,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at h
    have e := congrArg (fun y => ψ ⬝ᵥ y) h
    simpa only [dotProduct_smul,one,smul_eq_mul,mul_one,dotProduct_zero] using e
  have obs (i) (m : ℕ) : observedLength ell (colAt A x i m) =
      beta^m * observedLength ell (x i) := by rw [colAt, trans, ell_pow_hom lengths]
  refine ⟨G,ψ,one,pm,fun i m => ⟨zero i m,fun w hw => ?_⟩⟩
  have e := Dsp.ell_line hb (ghostsDie_of_pisot pisot lengths) lengths outer mg
    (w-colAt A x i (m+1)) (by rw [obsLen_sub,hw,obs,sub_self])
  rw [dotProduct_sub,zero,sub_zero] at e
  have mass := mul_pos (pow_pos hb m) (pos i)
  refine ⟨e,?_,?_⟩
  · rw [ghostArea_value _ _ _ _ (zero i m),obs,mul_div_cancel_right₀ _ mass.ne']
  · constructor
    · intro small
      have kill : ψ ⬝ᵥ w = 0 := by
        by_contra ne
        have lower := moving_ghost_gap lengths (x i) m ψ w
          (by rw [← trans]; exact zero i m) ne
        rw [← trans] at lower
        exact small.not_ge lower
      rw [kill,zero_smul] at e
      exact sub_eq_zero.mp e
    · rintro rfl
      rw [ghostArea_value _ _ _ _ (zero i m),zero, Int.cast_zero,zero_mul,abs_zero]
      exact mass

end Moving

/-- In a hypothetical failure the substitution is primitive: the ghost row separates
two cuts of images, so every letter reaches every letter. -/
theorem failure_primitive (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (fail : ¬ TrapFree sigma beta ell) : sigma.mat.IsPrimitive := by
  obtain ⟨G,ψ,_,one,pm,_⟩ := split_outer_pure Dsp hpq hq0
  have ne : ψ ≠ 0 := by intro e; rw [e, zero_dotProduct] at one; exact zero_ne_one one
  have det : (projSubLau Dsp).det ≠ 0 :=
    fun h => fail (no_real_trap_of_projSubLau_det_eq_zero (by omega) pisot lengths Dsp hpq hq0 h)
  obtain ⟨_,j,k,i,l,_,_,diff⟩ :=
    exists_distinct_psiZ_height_of_det_ne_zero (zero_lt_one.trans pisot.2.1) lengths Dsp ne pm det
  exact GhostPrimitive.primitive_of_ghost hp pisot lengths hpq hq0 pm ⟨j,k,i.1,l.1,diff⟩

/-- In a hypothetical failure every letter occurs in every supertile of depth
`m + primDepth σ` at least `ℓ_b β^m / ∑ ℓ` times. -/
theorem failure_letter_density (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (fail : ¬ TrapFree sigma beta ell) (m : ℕ) (a b : Fin (p+1)) :
    ell b * beta^m ≤
      (∑ c, ell c) * ((sigma.iter (m + GhostPrimitive.primDepth sigma) b).count a : ℝ) :=
  GhostPrimitive.letter_density lengths
    (GhostPrimitive.primDepth_mem (failure_primitive hp pisot lengths Dsp hpq hq0 fail)) m a b

section CutHeights
variable {n : ℕ} {σ : Subst n}

/-- Count starts of a specified letter at a specified integral height,
retaining each occurrence even when the projected type repeats. -/
def heightCount (ψ : Fin n → ℤ) (a : Fin n) (h : ℤ) (w : List (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin w.length)).filter
    (fun i : Fin w.length => w[i] = a ∧ ψ ⬝ᵥ cut w i = h)).card

theorem heightCount_append (ψ : Fin n → ℤ) (a : Fin n) (h : ℤ) (u v : List (Fin n))
    (zero : ψ ⬝ᵥ ab u = 0) :
    heightCount ψ a h (u++v) = heightCount ψ a h u + heightCount ψ a h v := by
  classical
  let f (w : List (Fin n)) (i : ℕ) := if w[i]? = some a ∧ ψ ⬝ᵥ cut w i = h then 1 else 0
  have sum (w : List (Fin n)) : heightCount ψ a h w =
      ∑ i ∈ Finset.range w.length, f w i := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold heightCount
    simp [f,Finset.sum_boole]
  rw [sum,sum,sum,List.length_append,Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    unfold f cut
    rw [List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold f cut
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.take_length_add_append,ab_append,dotProduct_add,zero,zero_add]

theorem heightCount_in_image (ψ : Fin n → ℤ) (pm : ψ ᵥ* σ.mat = 0)
    (a j : Fin n) (i : Fin (σ.img j).length) (letter : (σ.img j)[i] = a)
    (w : List (Fin n)) : w.count j ≤
    heightCount ψ a (ψ ⬝ᵥ cut (σ.img j) i) (w.flatMap σ.img) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have z : ψ ⬝ᵥ ab (σ.img c) = 0 := congrFun pm c
    rw [List.flatMap_cons,heightCount_append _ _ _ _ _ z]
    by_cases e : c = j
    · subst c
      have one : 0 < heightCount ψ a (ψ ⬝ᵥ cut (σ.img j) i) (σ.img j) :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,letter,rfl⟩⟩
      rw [List.count_cons_self]
      omega
    · simp only [List.count_cons,beq_eq_false_iff_ne.mpr e, Bool.false_eq_true,if_false,add_zero]
      exact ih.trans (Nat.le_add_left _ _)
end CutHeights

/-- A failure forces two distinct integral heights of the same letter. At depth
`m + primDepth σ + 1` each occurs at least `ℓ_b β^m / ∑ ℓ` times in every column. -/
theorem failure_height_density (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (fail : ¬ TrapFree sigma beta ell) :
    ∃ G ψ : Fin (p+1) → ℤ, 1 - Dsp.P = Matrix.vecMulVec G ψ ∧
      ψ ⬝ᵥ G = 1 ∧ ψ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G = 0 ∧
      ∃ a h h', h ≠ h' ∧ ∀ (m : ℕ) b,
        ell b * beta^m ≤ (∑ c, ell c) *
          (heightCount ψ a h (sigma.iter (m + GhostPrimitive.primDepth sigma + 1) b) : ℝ) ∧
        ell b * beta^m ≤ (∑ c, ell c) *
          (heightCount ψ a h' (sigma.iter (m + GhostPrimitive.primDepth sigma + 1) b) : ℝ) := by
  obtain ⟨G,ψ,outer,one,pm,mg⟩ := split_outer_pure Dsp hpq hq0
  have ne : ψ ≠ 0 := by intro e; rw [e, zero_dotProduct] at one; exact zero_ne_one one
  have det : (projSubLau Dsp).det ≠ 0 :=
    fun h => fail (no_real_trap_of_projSubLau_det_eq_zero (by omega) pisot lengths Dsp hpq hq0 h)
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨a,j,k,i,l,hi,hl,diff⟩ :=
    exists_distinct_psiZ_height_of_det_ne_zero hb lengths Dsp ne pm det
  refine ⟨G,ψ,outer,one,pm,mg,a,ψ ⬝ᵥ cut (sigma.img j) i,ψ ⬝ᵥ cut (sigma.img k) l,diff,
    fun m b => ?_⟩
  have sum : 0 ≤ ∑ c, ell c := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  rw [Subst.iter_succ]
  exact ⟨(failure_letter_density hp pisot lengths Dsp hpq hq0 fail m j b).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast heightCount_in_image ψ pm a j i hi _) sum),
    (failure_letter_density hp pisot lengths Dsp hpq hq0 fail m k b).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast heightCount_in_image ψ pm a k l hl _) sum)⟩


open Classical in
/-- Count literal cuts whose area against the parent crosses the
one-ghost threshold, relative to an arbitrary integral reference. -/
noncomputable def separatedCuts {n : ℕ} (l : Fin n → ℝ) (ψ : Fin n → ℤ)
    (a : Fin n) (W : List (Fin n)) (ref parent : Fin n → ℤ) : Finset (Fin W.length) :=
  Finset.univ.filter fun i : Fin W.length =>
    W[i] = a ∧ observedLength l parent ≤ |ghostArea l ψ (cut W i - ref) parent|

theorem height_separation {n : ℕ} (l : Fin n → ℝ) (ψ : Fin n → ℤ)
    (a : Fin n) (W : List (Fin n)) (ref parent : Fin n → ℤ)
    (zero : ψ ⬝ᵥ parent = 0) (h : ℤ) (ne : h ≠ ψ ⬝ᵥ ref) :
    heightCount ψ a h W ≤ (separatedCuts l ψ a W ref parent).card := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,letter,charge⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,letter,?_⟩
  have hn : (1 : ℝ) ≤ |((h - ψ ⬝ᵥ ref : ℤ) : ℝ)| := by
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr ne))
  rw [ghostArea_value _ _ _ _ zero,dotProduct_sub,charge,abs_mul]
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hn)

/-- Failure forces separated indexed occurrences against every reference, chosen afresh
at each depth: at depth `m + primDepth σ + 1` at least `ℓ_b β^m / ∑ ℓ` of them. -/
theorem failure_moving_separation (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (fail : ¬ TrapFree sigma beta ell) :
    ∃ G ψ : Fin (p+1) → ℤ, 1 - Dsp.P = Matrix.vecMulVec G ψ ∧ ψ ⬝ᵥ G = 1 ∧
      ψ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G = 0 ∧
      ∃ a, ∀ (m : ℕ) b,
        let W := sigma.iter (m + GhostPrimitive.primDepth sigma + 1) b
        observedLength ell (ab W) = beta^(m + GhostPrimitive.primDepth sigma + 1) * ell b ∧
        ∀ ref : Fin (p+1) → ℤ, ell b * beta^m ≤
          (∑ c, ell c) * ((separatedCuts ell ψ a W ref (ab W)).card : ℝ) := by
  obtain ⟨G,ψ,outer,one,pm,mg,a,h,g,ne,density⟩ :=
    failure_height_density hp pisot lengths Dsp hpq hq0 fail
  have sum : 0 ≤ ∑ c, ell c := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  refine ⟨G,ψ,outer,one,pm,mg,a,fun m b => ?_⟩
  intro W
  have zero : ψ ⬝ᵥ ab W = 0 := by
    unfold W
    rw [ab_iter_single,pow_succ',← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,pm,zero_dotProduct]
  refine ⟨obs_ab_iter lengths _ b,fun ref => ?_⟩
  by_cases e : h = ψ ⬝ᵥ ref
  · have hn : g ≠ ψ ⬝ᵥ ref := fun h' => ne (e.trans h'.symm)
    exact (density m b).2.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (height_separation ell ψ a W ref _ zero g hn)) sum)
  · exact (density m b).1.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (height_separation ell ψ a W ref _ zero h e)) sum)

#print axioms moving_lift_threshold
#print axioms failure_primitive
#print axioms failure_height_density
#print axioms failure_moving_separation
end PisotSpec.BalanceRigidity

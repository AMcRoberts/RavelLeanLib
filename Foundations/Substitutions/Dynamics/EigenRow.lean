import Foundations.Substitutions.Dynamics.BalanceRigidity

/-!
# Exact uniqueness of the trap eigen-row (`EigenRow.lean`)

For `AllPTrapData` (`n = p + 1`, `p ≥ 2`, `charpoly M = X * q`, `q(0) ≠ 0`), every projected row `η`
with the eigen-row law `(η - Γ • w) A = s • μ₁ η` (`w = bdRow`, `A = projSubLau`) kills every slow closed
chain, exactly.

The proof is order bookkeeping along `ell`. If `η`, the wedge row `η_D` and `w` were independent,
complete them by standard rows to a square `Ξ` with `det Ξ ≠ 0`. The iterated eigen-row law gives
`det Ξ · det A_m = (Π_{j<m} μ_j s)² · Q_m`, while `det A_m = (Π_{j<m} μ_j r)(Π_{j<m} μ_j s)`. After one
cancellation the left side keeps the Taylor order of `det Ξ` at every level (`taylorCoeff 0 r = ±q(0)`),
and the right side vanishes to order `m` (`taylorCoeff 0 s = 0`). So `η`, `η_D`, `w` are dependent, and
`η` vanishes wherever `η_D` and `w` do.
-/

open Matrix Polynomial

namespace PisotSpec.EigenRow

open Subst PisotSpec PisotSpec.SplitSlow PisotSpec.SupportGeometry
open PisotSpec.SkewRigidity PisotSpec.HeightDerivative PisotSpec.WedgeRigidity PisotSpec.BalanceRigidity
open NonunitReturnSeparation OrderedSourceRefinement TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

/-! ### Taylor orders along `ell` -/

section Orders

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- `f` vanishes to `ell`-Taylor order at least `m`. -/
def Vanish (ell : Fin n → ℝ) (m : ℕ) (f : Lau n) : Prop := ∀ k < m, taylorCoeff ell k f = 0

theorem vanish_zero (f : Lau n) : Vanish ell 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanish_mul {a b : ℕ} {f g : Lau n} (hf : Vanish ell a f) (hg : Vanish ell b g) :
    Vanish ell (a + b) (f * g) := by
  intro k hk
  rw [taylorCoeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases h : i < a
  · rw [hf i h, zero_mul]
  · rw [hg (k - i) (by omega), mul_zero]

/-- The leading Taylor coefficient of a product is the product of the leading coefficients. -/
theorem lead_mul {a b : ℕ} {f g : Lau n} (hf : Vanish ell a f) (hg : Vanish ell b g) :
    taylorCoeff ell (a + b) (f * g) = taylorCoeff ell a f * taylorCoeff ell b g := by
  rw [taylorCoeff_mul, Finset.sum_eq_single a]
  · rw [Nat.add_sub_cancel_left]
  · intro i hi hia
    have hi' := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hia with h | h
    · rw [hf i h, zero_mul]
    · rw [hg (a + b - i) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem taylorCoeff_mu (lengths : sigma.LengthVec beta ell) (m k : ℕ) (f : Lau n) :
    taylorCoeff ell k (mu sigma m f) = (beta ^ k) ^ m * taylorCoeff ell k f := by
  induction m with
  | zero => rw [mu_zero_level, pow_zero, one_mul]
  | succ m ih =>
    rw [← mu_comp sigma m 1 f, taylorCoeff_mu_one lengths, ih, pow_succ]
    ring

/-- `Π_{j<m} μ_j s` vanishes to order `m` when `s` has zero constant Taylor coefficient. -/
theorem vanish_muProd (lengths : sigma.LengthVec beta ell) {s : Lau n}
    (s0 : taylorCoeff ell 0 s = 0) (m : ℕ) : Vanish ell m (muProd sigma s m) := by
  induction m with
  | zero => exact vanish_zero _
  | succ m ih =>
    rw [muProd_succ]
    refine vanish_mul ih fun k hk => ?_
    have : k = 0 := by omega
    rw [this, taylorCoeff_mu lengths, s0, mul_zero]

theorem taylorCoeff_zero_muProd (lengths : sigma.LengthVec beta ell) (r : Lau n) (m : ℕ) :
    taylorCoeff ell 0 (muProd sigma r m) = taylorCoeff ell 0 r ^ m := by
  induction m with
  | zero =>
    rw [muProd, Finset.prod_range_zero, pow_zero, taylorCoeff_zero_idx, ev_one_eq_aug, map_one,
      Int.cast_one]
  | succ m ih =>
    rw [muProd_succ, ← zero_add 0, lead_mul (vanish_zero _) (vanish_zero _), zero_add, ih,
      taylorCoeff_mu lengths, pow_zero, one_pow, one_mul, pow_succ]

/-- A nonzero `P`-fixed Laurent polynomial has an exact Taylor order. -/
theorem exists_order (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) (hf : f ≠ 0) :
    ∃ a, Vanish ell a f ∧ taylorCoeff ell a f ≠ 0 := by
  classical
  have h := exists_taylorCoeff_ne_zero hb nil lengths Dsp ff hf
  refine ⟨Nat.find h, fun k hk => ?_, Nat.find_spec h⟩
  by_contra ne
  exact Nat.find_min h hk ne

end Orders

/-! ### Nonzero maximal minors over a field -/

theorem exists_rows_det_ne_zero_field {K : Type*} [Field K] {d m : ℕ} (v : Fin d → Fin m → K)
    (hv : LinearIndependent K v) :
    ∃ rows : Fin d → Fin m, Function.Injective rows ∧
      (Matrix.of fun i j => v j (rows i)).det ≠ 0 := by
  classical
  let A : Matrix (Fin d) (Fin m) K := Matrix.of v
  have hrank : A.rank = d := by
    rw [Matrix.rank_eq_finrank_span_row]
    have e : Set.range A.row = Set.range v := rfl
    rw [e, finrank_span_eq_card hv, Fintype.card_fin]
  obtain ⟨b, bsub, bspan, bind⟩ := exists_linearIndependent K (Set.range A.col)
  have hfin : b.Finite := bind.setFinite
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = d := by
    have h1 := finrank_span_eq_card bind
    rw [Subtype.range_coe, bspan, ← Matrix.rank_eq_finrank_span_cols, hrank] at h1
    exact h1.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ a, A.col a = (e i : Fin d → K) := fun i => bsub (e i).2
  choose rows hrows using hmem
  refine ⟨rows, fun i i' h => e.injective (Subtype.ext ?_), ?_⟩
  · rw [← hrows i, ← hrows i', h]
  · have hS : (Matrix.of fun i j => v j (rows i)) = Matrix.of fun i => (e i : Fin d → K) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← hrows i]
      rfl
    rw [hS]
    have hli : LinearIndependent K (fun i => (Matrix.of fun i => (e i : Fin d → K)) i) :=
      bind.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero

/-! ### The eigen-row kills every slow closed chain -/

variable {p : ℕ} {sigma : Subst (p + 1)} {beta : ℝ} {ell : Fin (p + 1) → ℝ}

/-- **Exact eigen-row rigidity.** Every `P`-fixed row `η` with `(η - Γ • bdRow) A_P = s • μ₁ η` vanishes
on the projection of every slow closed chain. -/
theorem eig_row_kills_slow (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma beta ell Dsp q)
    {η : Fin (p + 1) → Lau (p + 1)} {Γ : Lau (p + 1)} (fixη : ∀ a, Dsp.projLau (η a) = η a)
    (eig : (η - Γ • bdRow Dsp) ᵥ* projSubLau Dsp = D.s • (fun b => mu sigma 1 (η b)))
    (Y : Fin (p + 1) → Lau (p + 1)) (closed : bd Y = 0) (slow : Slow sigma ell Y) :
    η ⬝ᵥ Dsp.projChain Y = 0 := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot lengths
  obtain ⟨-, -, ηD, γ, -, -, -, -, -, -, -, fixD, -, -, -, -, -, -, -, wedge, eigD, -, killsD, -⟩ :=
    all_p_wedge_factorization hp pisot lengths Dsp hpq hq0 D
  obtain ⟨r, -, -, hdet, r0, -, -⟩ := all_p_r_ev_eq_q0_and_Φhat_ev_zero hp pisot lengths Dsp hpq hq0 D
  have s0 := all_p_s_ev_zero pisot lengths Dsp D
  have r0' : taylorCoeff ell 0 r ≠ 0 := by
    rw [r0]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hq0)
  by_contra hY
  have fixw : ∀ a, Dsp.projLau (bdRow Dsp a) = bdRow Dsp a := fun a => by
    simp only [bdRow, map_sub, map_one, projLau_idem]
  have w0 : bdRow Dsp 0 ≠ 0 := by
    have h := projLau_bdRow_ne lengths hb Dsp 0
    rwa [map_sub, map_one] at h
  have cyc : ∀ Z : Fin (p + 1) → Lau (p + 1), bd Z = 0 → bdRow Dsp ⬝ᵥ Dsp.projChain Z = 0 :=
    fun Z hZ => by rw [← projLau_bd, hZ, map_zero]
  -- the wedge row detects the trap chain
  have hZ : ηD ⬝ᵥ Dsp.projChain D.Z_trap ≠ 0 := by
    intro h0
    apply D.detects_trap
    have row : D.Φhat D.a₀ = bdRow Dsp D.a₀ • ηD - ηD D.a₀ • bdRow Dsp := funext fun j => wedge _ j
    change D.Φhat D.a₀ ⬝ᵥ Dsp.projChain D.Z_trap = 0
    rw [row, sub_dotProduct, smul_dotProduct, smul_dotProduct, h0, cyc _ D.Z_trap_bd, smul_zero,
      smul_zero, sub_zero]
  -- `η`, `ηD`, `bdRow` are independent
  let Ξ₀ : Fin 3 → Fin (p + 1) → Lau (p + 1) := ![η, ηD, bdRow Dsp]
  let K := FractionRing (Lau (p + 1))
  let ι : Lau (p + 1) →+* K := algebraMap (Lau (p + 1)) K
  have hι : Function.Injective ι := IsFractionRing.injective (Lau (p + 1)) K
  let v : Fin 3 → Fin (p + 1) → K := fun t a => ι (Ξ₀ t a)
  have hv : LinearIndependent K v := by
    rw [← LinearIndependent.iff_fractionRing (Lau (p + 1)) K]
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have rel : ∀ a, ∑ t, c t * Ξ₀ t a = 0 := fun a => by
      have h := congrFun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v] at h
      simp only [Algebra.smul_def] at h
      apply hι
      rw [map_sum, map_zero]
      simpa only [map_mul] using h
    have dot : ∀ Z : Fin (p + 1) → Lau (p + 1),
        c 0 * (η ⬝ᵥ Z) + c 1 * (ηD ⬝ᵥ Z) + c 2 * (bdRow Dsp ⬝ᵥ Z) = 0 := fun Z => by
      have e : ∑ a, (∑ t, c t * Ξ₀ t a) * Z a = 0 := by
        simp only [rel, zero_mul, Finset.sum_const_zero]
      rw [← e]
      simp only [dotProduct, Fin.sum_univ_three, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Ξ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have c0 : c 0 = 0 := by
      have h := dot (Dsp.projChain Y)
      rw [killsD Y closed slow, cyc Y closed, mul_zero, mul_zero, add_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hY
    have c1 : c 1 = 0 := by
      have h := dot (Dsp.projChain D.Z_trap)
      rw [c0, cyc _ D.Z_trap_bd, zero_mul, zero_add, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hZ
    have c2 : c 2 = 0 := by
      have h := rel 0
      simp only [Fin.sum_univ_three, c0, c1, zero_mul, zero_add, Ξ₀, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h
      exact (mul_eq_zero.mp h).resolve_right w0
    intro t
    fin_cases t
    · exact c0
    · exact c1
    · exact c2
  obtain ⟨rows, hinj, hminor⟩ := exists_rows_det_ne_zero_field v hv
  -- the square completion `Ξ`
  let S : Set (Fin (p + 1)) := Set.range rows
  let I := Fin 3 ⊕ (Sᶜ : Set (Fin (p + 1)))
  let e : I ≃ Fin (p + 1) :=
    (Equiv.sumCongr (Equiv.ofInjective rows hinj) (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  let row : I → Fin (p + 1) → Lau (p + 1) := Sum.elim Ξ₀ fun x => Pi.single x.val 1
  let Ξ : Matrix I I (Lau (p + 1)) := Matrix.of fun a b => row a (e b)
  have hΞ : Ξ = Matrix.fromBlocks (Matrix.of fun t u => Ξ₀ t (rows u))
      (Matrix.of fun t x => Ξ₀ t x.val) 0 1 := by
    refine Matrix.ext fun a b => ?_
    rcases a with t | x <;> rcases b with u | y
    · rfl
    · rfl
    · have hx : rows u ≠ x.val := fun h => x.2 ⟨u, h⟩
      show (Pi.single x.val (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) (rows u) = 0
      exact Pi.single_eq_of_ne hx 1
    · show (Pi.single x.val (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) y.val = (1 : Matrix (Sᶜ : Set (Fin (p + 1))) _ _) x y
      rw [Matrix.one_apply]
      by_cases h : x = y
      · subst h; rw [if_pos rfl, Pi.single_eq_same]
      · rw [if_neg h, Pi.single_eq_of_ne (fun e => h (Subtype.ext e.symm))]
  have hdetΞ : Ξ.det ≠ 0 := by
    rw [hΞ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    intro h0
    apply hminor
    have h := congrArg ι h0
    rw [map_zero, RingHom.map_det] at h
    rw [← Matrix.det_transpose]
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) h
    rfl
  have fixΞ : Dsp.projLau Ξ.det = Ξ.det := by
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun a b => ?_
    rcases a with t | x
    · show Dsp.projLau (Ξ₀ t (e b)) = Ξ₀ t (e b)
      fin_cases t
      · exact fixη _
      · exact fixD _
      · exact fixw _
    · show Dsp.projLau ((Pi.single x.val (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) (e b)) =
        (Pi.single x.val (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) (e b)
      rcases eq_or_ne (e b) x.val with h | h
      · rw [h, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne h, map_zero]
  obtain ⟨a₀, va, la⟩ := exists_order hb nil lengths Dsp fixΞ hdetΞ
  -- level `m = a₀ + 1`
  obtain ⟨m, hm⟩ : ∃ m, m = a₀ + 1 := ⟨_, rfl⟩
  have Pm_ne : muProd sigma D.s m ≠ 0 := by
    intro h0
    have h := all_p_s_l1_lower_bound hp pisot lengths Dsp hpq hq0 D m
    rw [h0, l1Norm_zero] at h
    exact absurd h (not_le.mpr (pow_pos hb m))
  have iterη := wedge_eigen_iter Dsp eig m
  have iterD := wedge_eigen_iter Dsp eigD m
  dsimp only at iterη iterD
  obtain ⟨γη, hγη⟩ : ∃ g, g = ∑ j ∈ Finset.range m, muProd sigma D.s j * mu sigma j Γ := ⟨_, rfl⟩
  obtain ⟨γD, hγD⟩ : ∃ g, g = ∑ j ∈ Finset.range m, muProd sigma D.s j * mu sigma j γ := ⟨_, rfl⟩
  rw [← hγη] at iterη
  rw [← hγD] at iterD
  let rowm : I → Fin (p + 1) → Lau (p + 1) :=
    Sum.elim ![η - γη • bdRow Dsp, ηD - γD • bdRow Dsp, bdRow Dsp] fun x => Pi.single x.val 1
  let Ξm : Matrix I I (Lau (p + 1)) := Matrix.of fun a b => rowm a (e b)
  have hΞm : Ξm.det = Ξ.det := by
    have row0 : Ξm (Sum.inl 0) = Ξ (Sum.inl 0) + (-γη) • Ξ (Sum.inl 2) := by
      funext b
      show (η - γη • bdRow Dsp) (e b) = η (e b) + -γη * bdRow Dsp (e b)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have row1 : Ξm (Sum.inl 1) = Ξ (Sum.inl 1) + (-γD) • Ξ (Sum.inl 2) := by
      funext b
      show (ηD - γD • bdRow Dsp) (e b) = ηD (e b) + -γD * bdRow Dsp (e b)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have rowo : ∀ a, a ≠ Sum.inl 0 → a ≠ Sum.inl 1 → Ξm a = Ξ a := by
      intro a h0 h1
      rcases a with t | x
      · fin_cases t
        · exact absurd rfl h0
        · exact absurd rfl h1
        · rfl
      · rfl
    have n01 : (Sum.inl 1 : I) ≠ Sum.inl 0 := by simp
    have n12 : (Sum.inl 1 : I) ≠ Sum.inl 2 := by simp
    have n02 : (Sum.inl 0 : I) ≠ Sum.inl 2 := by simp
    let A₁ := Ξ.updateRow (Sum.inl 0) (Ξ (Sum.inl 0) + (-γη) • Ξ (Sum.inl 2))
    have e1 : Ξm = A₁.updateRow (Sum.inl 1) (A₁ (Sum.inl 1) + (-γD) • A₁ (Sum.inl 2)) := by
      have r1 : A₁ (Sum.inl 1) = Ξ (Sum.inl 1) := Matrix.updateRow_ne n01
      have r2 : A₁ (Sum.inl 2) = Ξ (Sum.inl 2) := Matrix.updateRow_ne n02.symm
      rw [r1, r2]
      funext a
      by_cases h1 : a = Sum.inl 1
      · subst h1; rw [Matrix.updateRow_self, row1]
      · rw [Matrix.updateRow_ne h1]
        by_cases h0 : a = Sum.inl 0
        · subst h0
          show _ = Ξ.updateRow (Sum.inl 0) (Ξ (Sum.inl 0) + (-γη) • Ξ (Sum.inl 2)) (Sum.inl 0)
          rw [Matrix.updateRow_self, row0]
        · show _ = Ξ.updateRow (Sum.inl 0) (Ξ (Sum.inl 0) + (-γη) • Ξ (Sum.inl 2)) a
          rw [Matrix.updateRow_ne h0, rowo a h0 h1]
    rw [e1, Matrix.det_updateRow_add_smul_self _ n12, Matrix.det_updateRow_add_smul_self _ n02]
  -- the product with `A_m`
  let Am := projSubLauIter Dsp m
  let Q : Matrix I I (Lau (p + 1)) := Matrix.of fun a b =>
    Sum.elim ![mu sigma m (η (e b)), mu sigma m (ηD (e b)), (bdRow Dsp ᵥ* Am) (e b)]
      (fun x => Am x.val (e b)) a
  let sc : I → Lau (p + 1) := Sum.elim ![muProd sigma D.s m, muProd sigma D.s m, 1] fun _ => 1
  have prod : Ξm * Am.submatrix e e = Matrix.of fun a b => sc a * Q a b := by
    refine Matrix.ext fun a b => ?_
    have hsum : (Ξm * Am.submatrix e e) a b = (rowm a ᵥ* Am) (e b) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Ξm, Matrix.of_apply, Matrix.vecMul,
        dotProduct]
      exact Fintype.sum_equiv e _ _ fun y => rfl
    rw [hsum]
    rcases a with t | x
    · fin_cases t
      · show ((η - γη • bdRow Dsp) ᵥ* Am) (e b) = muProd sigma D.s m * mu sigma m (η (e b))
        exact congrFun iterη (e b)
      · show ((ηD - γD • bdRow Dsp) ᵥ* Am) (e b) = muProd sigma D.s m * mu sigma m (ηD (e b))
        exact congrFun iterD (e b)
      · exact (one_mul _).symm
    · show ((Pi.single x.val (1 : Lau (p + 1)) : Fin (p + 1) → Lau (p + 1)) ᵥ* Am) (e b) =
        1 * Am x.val (e b)
      rw [Matrix.single_one_vecMul, one_mul]
      rfl
  have hprod : ∏ a, sc a = muProd sigma D.s m * muProd sigma D.s m := by
    rw [Fintype.prod_sum_type, Fin.prod_univ_three]
    show muProd sigma D.s m * muProd sigma D.s m * 1 *
      ∏ _x : (Sᶜ : Set (Fin (p + 1))), (1 : Lau (p + 1)) = _
    rw [Finset.prod_const_one, mul_one, mul_one]
  have key : Ξ.det * (muProd sigma r m * muProd sigma D.s m) =
      muProd sigma D.s m * muProd sigma D.s m * Q.det := by
    have h1 := congrArg Matrix.det prod
    rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, hΞm, Matrix.det_mul_column, hprod] at h1
    rw [← det_projSubLauIter_eq_mul Dsp hdet m]
    exact h1
  have key' : Ξ.det * muProd sigma r m = muProd sigma D.s m * Q.det := by
    apply mul_right_cancel₀ Pm_ne
    calc Ξ.det * muProd sigma r m * muProd sigma D.s m
        = Ξ.det * (muProd sigma r m * muProd sigma D.s m) := by ring
      _ = muProd sigma D.s m * muProd sigma D.s m * Q.det := key
      _ = muProd sigma D.s m * Q.det * muProd sigma D.s m := by ring
  -- Taylor order `a₀`: nonzero on the left, zero on the right
  have lhs : taylorCoeff ell a₀ (Ξ.det * muProd sigma r m) ≠ 0 := by
    rw [← add_zero a₀, lead_mul va (vanish_zero _), taylorCoeff_zero_muProd lengths]
    exact mul_ne_zero la (pow_ne_zero _ r0')
  have rhs : taylorCoeff ell a₀ (muProd sigma D.s m * Q.det) = 0 :=
    vanish_mul (vanish_muProd lengths s0 m) (vanish_zero (ell := ell) Q.det) a₀ (by omega)
  rw [key'] at lhs
  exact lhs rhs

end PisotSpec.EigenRow

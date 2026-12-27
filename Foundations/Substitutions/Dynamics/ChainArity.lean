import Foundations.Substitutions.Dynamics.ChainSpeed

/-! # Chain arity: the exact rank window of closed chains

* `ghost sigma = ker (mu sigma n)`: the Laurent polynomials killed by the coefficient map of `n`
  inflations; every ghost chain dies after `n` inflations (`infl_eq_zero_of_ghost`).
* The rank window, for every letter count and singular order: `rank (M ^ n) - 1` slow closed
  chains carry a minor that survives inflation (`exists_slow_minor`, no trap needed), while a trap
  puts the last-`p` minor of any `p` slow closed chains in the ghost ideal
  (`SupportGeometry.trap_slow_det_mem_ghost`).
* The closed volume `closedVol`: the determinant of the last `p` coordinates of `p` chains on
  `p + 1` letters, and its inflation law (`closedVol_infl`). -/


namespace PisotSpec.ChainArity

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary
open TileChains SlowSpan UnmatchedDecay RecurrentLoops LongLoops NoRealTrap SplitSlow ChainSpeed
open BigOperators

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
/-! ## The ghost ideal -/

/-- The ghost ideal: Laurent polynomials killed by the coefficient map of `n` inflations. -/
noncomputable def ghost (sigma : Subst n) : Ideal (Lau n) := RingHom.ker (mu sigma n)

instance ghost_isPrime (sigma : Subst n) : (ghost sigma).IsPrime := RingHom.ker_isPrime _

theorem infl_eq_zero_of_ghost {X : Fin n → Lau n} (h : ∀ a, X a ∈ ghost sigma) :
    infl sigma n X = 0 := by
  have h' : ∀ a, mu sigma n (X a) = 0 := fun a => RingHom.mem_ker.mp (h a)
  simp [infl, h']

/-! ## Small chains vanish -/

theorem eq_zero_of_wt_lt_one {f : Lau n} (h : wt (fun _ => 1) f < 1) : f = 0 := by
  rw [expand f]
  refine Finset.sum_eq_zero fun v hv => ?_
  exfalso
  have hc : f.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have h1 : (1 : ℝ) ≤ |(f.coeff v : ℝ)| * 1 := by
    rw [mul_one]; exact_mod_cast Int.one_le_abs hc
  have h2 : |(f.coeff v : ℝ)| * 1 ≤ wt (fun _ => 1) f := by
    unfold wt
    exact Finset.single_le_sum (f := fun w => |(f.coeff w : ℝ)| * 1)
      (fun w _ => by positivity) hv
  linarith

theorem eq_zero_of_nrm_lt_one {Y : Fin n → Lau n} (h : nrm Y < 1) : Y = 0 := by
  funext a
  rw [Pi.zero_apply]
  refine eq_zero_of_wt_lt_one (lt_of_le_of_lt ?_ h)
  unfold nrm
  exact Finset.single_le_sum (f := fun b => wt (fun _ => 1) (Y b))
    (fun b _ => wt_nonneg one_pos' _) (Finset.mem_univ a)

/-! ## Letter widths and chain norms -/

/-- The longest letter image. -/
def width (sigma : Subst n) : ℕ := Finset.univ.sup fun b => (sigma.img b).length

theorem iter_length_le (k : ℕ) (a : Fin n) :
    (sigma.iter k a).length ≤ (width sigma + 1) ^ k := by
  induction k with
  | zero => simp [Subst.iter]
  | succ k ih =>
    simp only [Subst.iter]
    rw [List.length_flatMap]
    have h : ((sigma.iter k a).map fun c => (sigma.img c).length).sum ≤
        ((sigma.iter k a).map fun c => (sigma.img c).length).length • (width sigma + 1) :=
      List.sum_le_card_nsmul _ _ fun x hx => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact (Finset.le_sup (f := fun b => (sigma.img b).length) (Finset.mem_univ c)).trans
          (Nat.le_succ _)
    rw [List.length_map, smul_eq_mul] at h
    calc _ ≤ (sigma.iter k a).length * (width sigma + 1) := h
      _ ≤ (width sigma + 1) ^ k * (width sigma + 1) := Nat.mul_le_mul_right _ ih
      _ = (width sigma + 1) ^ (k + 1) := (pow_succ _ _).symm

theorem nrm_tile (a : Fin n) (D : Fin n → ℤ) :
    nrm (Pi.single a (mon D) : Fin n → Lau n) = 1 := by
  classical
  unfold nrm
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, wt_zero])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, mon, wt_single]
  simp

theorem nrm_chain_le (u : List (Fin n)) (D : Fin n → ℤ) : nrm (chain u D) ≤ u.length := by
  induction u generalizing D with
  | nil => simp [chain, nrm, wt_zero]
  | cons a u ih =>
    rw [chain, List.length_cons, Nat.cast_succ]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_tile]
    linarith [ih (D + Pi.single a (1 : ℤ))]

/-! ## The slow floor of the rank window -/

/-- Independent real vectors have a nonzero square minor on some choice of coordinates. -/
theorem exists_rows_det_ne_zero {d m : ℕ} (v : Fin d → Fin m → ℝ) (hv : LinearIndependent ℝ v) :
    ∃ rows : Fin d → Fin m, Function.Injective rows ∧
      (Matrix.of fun i j => v j (rows i)).det ≠ 0 := by
  classical
  let A : Matrix (Fin d) (Fin m) ℝ := Matrix.of v
  have hrank : A.rank = d := by
    rw [Matrix.rank_eq_finrank_span_row]
    have e : Set.range A.row = Set.range v := rfl
    rw [e, finrank_span_eq_card hv, Fintype.card_fin]
  obtain ⟨b, bsub, bspan, bind⟩ := exists_linearIndependent ℝ (Set.range A.col)
  have hfin : b.Finite := bind.setFinite
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = d := by
    have h1 := finrank_span_eq_card bind
    rw [Subtype.range_coe, bspan, ← Matrix.rank_eq_finrank_span_cols, hrank] at h1
    exact h1.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ a, A.col a = (e i : Fin d → ℝ) := fun i => bsub (e i).2
  choose rows hrows using hmem
  refine ⟨rows, fun i i' h => e.injective (Subtype.ext ?_), ?_⟩
  · rw [← hrows i, ← hrows i', h]
  · have hS : (Matrix.of fun i j => v j (rows i)) = Matrix.of fun i => (e i : Fin d → ℝ) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← hrows i]
      rfl
    rw [hS]
    have hli : LinearIndependent ℝ (fun i => (Matrix.of fun i => (e i : Fin d → ℝ)) i) :=
      bind.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero

/-- **The slow floor of the rank window**, for every letter count and every singular order, and
with no trap: `rank (M ^ n) - 1` slow closed chains, with as many letters, whose minor survives
`n` inflations. -/
theorem exists_slow_minor (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) :
    ∃ X : Fin (((sigma.mat ^ n).map (Int.castRingHom ℝ)).rank - 1) → Fin n → Lau n,
      (∀ j, bd (X j) = 0) ∧ (∀ j, Slow sigma ell (X j)) ∧
      ∃ rows : Fin (((sigma.mat ^ n).map (Int.castRingHom ℝ)).rank - 1) → Fin n,
        Function.Injective rows ∧ mu sigma n (Matrix.of fun i j => X j (rows i)).det ≠ 0 := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  have hall : ∀ φ : Fin n → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat ^ n) *ᵥ D) = 0 := fun φ kill => by
    rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨a⟩⟩
    · exact ⟨0, fun D => by simp [observedLength]⟩
    · exact ⟨_, slow_only_length_sub pisot lengths φ kill a⟩
  set Mr : Matrix (Fin n) (Fin n) ℝ := (sigma.mat ^ n).map (Int.castRingHom ℝ) with hMr
  set d := Mr.rank - 1 with hd
  let S : Set (Fin n → ℝ) := {y | ∃ X, bd X = 0 ∧ Slow sigma ell X ∧ moment ell X = y}
  let V := Submodule.span ℝ S
  let W := LinearMap.range Mr.mulVecLin
  let L : Module.Dual ℝ (Fin n → ℝ) := Fintype.linearCombination ℝ (fun a => ell a)
  have rep : ∀ (ψ : Module.Dual ℝ (Fin n → ℝ)) (y : Fin n → ℝ),
      ψ y = ∑ a, ψ (Pi.single a 1) * y a := by
    intro ψ y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (Pi.single a (y a) : Fin n → ℝ) = y a • Pi.single a 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have le : V.dualAnnihilator ≤ W.dualAnnihilator ⊔ Submodule.span ℝ {L} := by
    intro ψ hψ
    rw [Submodule.mem_dualAnnihilator] at hψ
    obtain ⟨c, hc⟩ := hall (fun a => ψ (Pi.single a 1)) fun X h₁ h₂ => by
      rw [← rep]
      exact hψ _ (Submodule.subset_span ⟨X, h₁, h₂, rfl⟩)
    have key : ∀ b, ∑ a, (ψ (Pi.single a 1) - c * ell a) * Mr a b = 0 := by
      intro b
      have h := hc (Pi.single b 1)
      simp only [observedLength, Matrix.mulVec_single, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hMr, Matrix.map_apply, Int.coe_castRingHom]
      simp [Matrix.col]
    have expand : ∀ y : Fin n → ℝ, (ψ - c • L) y = ∑ a, (ψ (Pi.single a 1) - c * ell a) * y a := by
      intro y
      rw [LinearMap.sub_apply, LinearMap.smul_apply, rep ψ y]
      simp only [L, Fintype.linearCombination_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hW : ψ - c • L ∈ W.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      rintro w ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, expand]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc ∑ a, (ψ (Pi.single a 1) - c * ell a) * (Mr a b * z b)
          = z b * ∑ a, (ψ (Pi.single a 1) - c * ell a) * Mr a b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [key b, mul_zero]
    have e : ψ = (ψ - c • L) + c • L := by abel
    rw [e]
    exact Submodule.add_mem_sup hW (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have annV := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have annW := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at annV annW
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.dualAnnihilator (Submodule.span ℝ {L})
  have hL : Module.finrank ℝ (Submodule.span ℝ ({L} : Set (Module.Dual ℝ (Fin n → ℝ)))) ≤ 1 := by
    have card := finrank_span_le_card (R := ℝ) ({L} : Set (Module.Dual ℝ (Fin n → ℝ)))
    simpa using card
  have hmono := Submodule.finrank_mono le
  have hrankW : Mr.rank = Module.finrank ℝ W := rfl
  have dim : d ≤ Module.finrank ℝ V := by omega
  obtain ⟨b, bS, spanb, indep⟩ := exists_linearIndependent ℝ S
  have fin : b.Finite := indep.setFinite
  have card : Module.finrank ℝ (Submodule.span ℝ b) = fin.toFinset.card := by
    have : Fintype b := fin.fintype
    rw [finrank_span_set_eq_card indep, Set.Finite.toFinset_eq_toFinset fin]
  rw [spanb] at card
  rw [card] at dim
  obtain ⟨t, tb, tc⟩ := Finset.exists_subset_card_eq dim
  let e : Fin d ≃ t := (t.equivFinOfCardEq tc).symm
  have mem (j : Fin d) : ((e j : t) : Fin n → ℝ) ∈ b :=
    (Set.Finite.mem_toFinset fin).mp (tb (e j).2)
  choose X h₁ h₂ h₃ using fun j => bS (mem j)
  have hindep : LinearIndependent ℝ (fun j => moment ell (X j)) := by
    have heq : (fun j => moment ell (X j)) = fun j => ((⟨_, mem j⟩ : b) : Fin n → ℝ) := by
      funext j; exact h₃ j
    rw [heq]
    exact indep.comp (fun j => ⟨_, mem j⟩) fun j₁ j₂ h => by
      have h' : ((e j₁ : t) : Fin n → ℝ) = ((e j₂ : t) : Fin n → ℝ) :=
        congrArg (fun x : b => (x : Fin n → ℝ)) h
      exact e.injective (Subtype.ext h')
  obtain ⟨rows, hrows, hdet⟩ := exists_rows_det_ne_zero _ hindep
  refine ⟨X, h₁, h₂, rows, hrows, ?_⟩
  rw [RingHom.map_det]
  refine det_ne_zero ell _ (fun i j => ?_) ?_
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [ev_mu_one]
    exact aug_zero (h₁ j) (rows i)
  · have eA : (Matrix.of fun i j => ev (observedLength ell)
        (((mu sigma n).mapMatrix (Matrix.of fun i j => X j (rows i))) i j)) =
        beta ^ n • Matrix.of fun i j => moment ell (X j) (rows i) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact ev_mu_len lengths n _
    rw [eA, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_pos hb n).ne') hdet

/-! ## The closed volume: the cross product for every letter count -/

/-- The inflation matrix: entry `(b, a)` collects the letter-`b` tiles of `σ^k(a)`. -/
noncomputable def inflMat (sigma : Subst n) (k : ℕ) : Matrix (Fin n) (Fin n) (Lau n) :=
  Matrix.of fun b a => chain (sigma.iter k a) 0 b

theorem infl_apply_inflMat (k : ℕ) (X : Fin n → Lau n) (b : Fin n) :
    infl sigma k X b = ∑ a, inflMat sigma k b a * mu sigma k (X a) := by
  simp only [infl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inflMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The closed volume of `p` chains on `p + 1` letters: the determinant of their last `p`
coordinates. For three letters, with one chain fixed, it is the cross product's first entry. -/
noncomputable def closedVol {p : ℕ} (Y : Fin p → Fin (p + 1) → Lau (p + 1)) : Lau (p + 1) :=
  (Matrix.of fun (i j : Fin p) => Y j i.succ).det

/-- The volume matrix of `k` inflations, on the last `p` letters. -/
noncomputable def volMat {p : ℕ} (sigma : Subst (p + 1)) (k : ℕ) :
    Matrix (Fin p) (Fin p) (Lau (p + 1)) :=
  Matrix.of fun i i' => mu sigma k (mon (Pi.single 0 1) - 1) * inflMat sigma k i.succ i'.succ -
    inflMat sigma k i.succ 0 * mu sigma k (mon (Pi.single i'.succ 1) - 1)

/-- **Inflation scales the closed volume**, for every letter count, every singular order and
every number of inflations, with no split, trap or eigenchain: for `p` closed chains `Y`,
`μ_k (x₀ - 1) ^ p * closedVol (infl_k Y) = det (volMat sigma k) * μ_k (closedVol Y)`. Taking
`Y = (X₁, …, X_{p-1}, Z)` gives the all-letter form of the cross-product recursion. -/
theorem closedVol_infl {p : ℕ} {sigma : Subst (p + 1)} (k : ℕ)
    (Y : Fin p → Fin (p + 1) → Lau (p + 1)) (closed : ∀ j, bd (Y j) = 0) :
    mu sigma k (mon (Pi.single 0 1) - 1) ^ p * closedVol (fun j => infl sigma k (Y j)) =
      (volMat sigma k).det * mu sigma k (closedVol Y) := by
  classical
  have entry : ∀ (i j : Fin p),
      mu sigma k (mon (Pi.single (0 : Fin (p + 1)) 1) - 1) * infl sigma k (Y j) i.succ =
        ∑ i', volMat sigma k i i' * mu sigma k (Y j i'.succ) := by
    intro i j
    have hc := congrArg (mu sigma k) (closed j)
    simp only [bd, Fin.sum_univ_succ, map_add, map_sum, map_mul, map_zero] at hc
    have hsum : ∑ i' : Fin p, mu sigma k (mon (Pi.single i'.succ 1) - 1) * mu sigma k (Y j i'.succ) =
        -(mu sigma k (mon (Pi.single (0 : Fin (p + 1)) 1) - 1) * mu sigma k (Y j 0)) := by
      linear_combination hc
    have rhs : ∑ i' : Fin p, volMat sigma k i i' * mu sigma k (Y j i'.succ) =
        mu sigma k (mon (Pi.single (0 : Fin (p + 1)) 1) - 1) *
            ∑ i' : Fin p, inflMat sigma k i.succ i'.succ * mu sigma k (Y j i'.succ) -
          inflMat sigma k i.succ 0 *
            ∑ i' : Fin p, mu sigma k (mon (Pi.single i'.succ 1) - 1) * mu sigma k (Y j i'.succ) := by
      simp only [volMat, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i' _ => by ring
    rw [rhs, hsum, infl_apply_inflMat, Fin.sum_univ_succ]
    ring
  have hmat : mu sigma k (mon (Pi.single (0 : Fin (p + 1)) 1) - 1) •
      (Matrix.of fun (i j : Fin p) => infl sigma k (Y j) i.succ) =
        volMat sigma k * (mu sigma k).mapMatrix (Matrix.of fun (i j : Fin p) => Y j i.succ) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, entry, Matrix.mul_apply]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, ← RingHom.map_det] at hdet
  unfold closedVol
  exact hdet

end PisotSpec.ChainArity

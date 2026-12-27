import Foundations.Substitutions.Dynamics.NoRealTrap
import Foundations.Substitutions.Dynamics.RootArithmetic

/-! # Trap freedom without irreducibility

The division step (`TileChains.Slow.of_smul`), the Cramer step (`SlowSpan.all_slow`,
`SlowSpan.all_slow_of_annihilator`) and the moment criterion (`NoRealTrap.only_length`,
`NoRealTrap.OnlyLength`) are stated with dying ghosts in place of a faithful length: a vector of
length zero is killed by a fixed power `M^K`. Here:

* `no_real_trap_of_slow`: no real trap once every closed chain is slow (no Pisot or
  irreducibility hypothesis).
* `no_real_trap_of_annihilator`: no real trap from dying ghosts and the annihilator
  property of the slow moments.
-/

namespace PisotSpec.SplitSlow

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

section Trap

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem no_real_trap_of_slow (expands : 1 < beta)
    (lengths : sigma.LengthVec beta ell)
    (every : ∀ Z : Fin n → Lau n, bd Z = 0 → Slow sigma ell Z)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,_,hP,hQ,ne,F⟩ := return_family (R := fun a b : Fin n => a = b) lengths hb
    (fun _ => rfl) (fun _ _ h => h.symm) trap (fun a ha z l => trap.noncoin a ha ⟨l,z⟩) o ho real
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter d root = W := ⟨_,rfl⟩
  revert i j r s
  rw [hW]
  intro i j r s _ hP hQ
  simp only [List.get_eq_getElem] at hP hQ
  have word (a b : ℕ) (h : a ≤ b) : cut W b - cut W a = ab ((W.take b).drop a) := by
    have e : W.take b = W.take a ++ (W.take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a (W.take b)]
      rw [List.take_take, min_eq_left h]
    unfold cut
    conv_lhs => rw [e]
    rw [ab_append]; abel
  rcases le_total r.1 s.1 with rs | rs
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take s).drop r := ⟨_,rfl⟩
    have δ : cut W s - cut W r = ab y := by rw [hy]; exact word _ _ rs
    have closed : bd (chain (W++y) 0 - chain (y++W) 0) = 0 := by
      rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    refine not_slow lengths expands ne F (u₁ := W++y) (u₂ := y++W) (D₀ := 0)
      ⟨i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨y.length+j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      (every _ closed)
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append_of_le_length i.2.le]
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+j.1) (by omega), show y.length+j.1-y.length = j.1 by omega, ab_append, add_comm]
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take r).drop s := ⟨_,rfl⟩
    have δ : cut W s - cut W r = -ab y := by rw [hy, ← word _ _ rs]; abel
    have closed : bd (chain (y++W) (-ab y) - chain (W++y) (-ab y)) = 0 := by
      rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    refine not_slow lengths expands ne F (u₁ := y++W) (u₂ := W++y) (D₀ := -ab y)
      ⟨y.length+i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      (every _ closed)
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+i.1) (by omega), show y.length+i.1-y.length = i.1 by omega, ab_append]
        abel
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append_of_le_length j.2.le, add_comm]


/-- No real trap from dying ghosts and the annihilator property of the slow moments. -/
theorem no_real_trap_of_annihilator {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (expands : 1 < beta) (lengths : sigma.LengthVec beta ell) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat^K) *ᵥ D = 0)
    (only : ∀ φ : Fin (p+1) → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, φ = c • ell)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False :=
  no_real_trap_of_slow expands lengths
    (fun Z hZ => all_slow_of_annihilator lengths (zero_lt_one.trans expands) nil only Z hZ) trap o ho real

end Trap


section Ghosts

/-- **Ghosts die**, as a hypothesis: every integer vector of length zero is killed by `Mⁿ`. This is
the only consequence of the Pisot hypothesis used by the split machinery (`ghosts_die` proves it
for a Pisot characteristic polynomial, `ghostsDie_of_irreducible` for `χ = Xᵏ q` with `q`
irreducible over `ℚ` and any positive length vector). -/
def GhostsDie {n : ℕ} (sigma : Subst n) (ell : Fin n → ℝ) : Prop :=
  ∀ D : Fin n → ℤ, observedLength ell D = 0 → (sigma.mat^n) *ᵥ D = 0

theorem ghostsDie_of_pisot {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell) :
    GhostsDie sigma ell :=
  ghosts_die pisot lengths

/-- **No real trap from the slow moments alone.** For a Pisot characteristic polynomial (no
irreducibility and no determinant hypothesis) there is no real trap as soon as no functional
besides the length kills the moments of all slow closed chains. -/
theorem no_real_trap_of_moments {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (only : ∀ φ : Fin (p+1) → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, φ = c • ell)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False :=
  no_real_trap_of_annihilator pisot.2.1 lengths (ghosts_die pisot lengths) only trap o ho real

end Ghosts





section Forks

/-- **Every Pisot substitution, both forks, under one unified proof.**
Both the nonsingular fork (`det ≠ 0`: all `n ≥ 1`, no `2 ≤ n` case split, no legacy
`NoRealTrap.pisot_conjecture` fallback) and the singular fork (`det = 0`: `χ = Xᵏ · q`, `k ≥ 1`)
flow directly through `no_real_trap_of_moments` and `NoRealTrap.onlyLength_of_det`. -/
theorem no_real_trap_all {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (only_singular : sigma.mat.det = 0 → ∀ φ : Fin n → ℝ,
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) → ∃ c : ℝ, φ = c • ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  cases n with
  | zero => exact Fin.elim0 o.1
  | succ p =>
    refine no_real_trap_of_moments pisot lengths ?_ trap o ho real
    by_cases det : sigma.mat.det = 0
    · exact only_singular det
    · exact onlyLength_of_det pisot lengths det

end Forks


section GhostParallelogram

/-- **Ghost parallelogram.** A slow path `Γ` from `0` to a ghost `z` (`Mᴷ z = 0`), translated one
step along a letter `b`, closes into a slow closed chain whose `ψ`-moment is `ℓ_b · ψ(z)`. So the
ghost directions of the moment property come from slow ghost paths. -/
theorem ghost_parallelogram {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) {K : ℕ} {z : Fin n → ℤ}
    (ghost : (sigma.mat^K) *ᵥ z = 0) (b : Fin n) {Γ : Fin n → Lau n}
    (path : bd Γ = mon z - 1) (slow : Slow sigma ell Γ) :
    ∃ X, bd X = 0 ∧ Slow sigma ell X ∧
      ∀ ψ : Fin n → ℝ, ∑ a, ψ a * moment ell X a = ell b * observedLength ψ z := by
  classical
  have lz : observedLength ell z = 0 := by
    have h := length_pow lengths K z
    rw [ghost, obs_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hb K).ne'
  have one : (1 : Lau n) = mon 0 := by simp [mon, AddMonoidAlgebra.one_def]
  let P : Fin n → Lau n := Pi.single b 1
  refine ⟨(1 - mon z) • P + (mon (Pi.single b 1) - 1) • Γ, ?_, ?_, fun ψ => ?_⟩
  · rw [bd_add, bd_smul, bd_smul, path]
    have e : bd P = mon (Pi.single b 1) - 1 := by
      simp only [bd, P]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ ne; simp [ne]
      · simp
    rw [e]; ring
  · refine Slow.add lengths hb.le (Slow.of_infl lengths hb K ?_) (slow.smul lengths hb.le _)
    have e : mu sigma K (1 - mon z) = 0 := by
      rw [map_sub, map_one, mu_mon, ghost, one, sub_self]
    rw [infl_smul, e, zero_smul]
    exact slow_zero
  · have f1 : ev (observedLength ell) (1 - mon z) = 0 := by
      rw [ev_sub, one, ev_mon, ev_mon, obs_zero, lz, sub_zero]
    have f2 : SlowSpan.ev (fun _ => (1:ℝ)) (1 - mon z) = 0 := by
      rw [ev_sub, one, ev_mon, ev_mon, sub_self]
    have g1 : ev (observedLength ell) (mon (Pi.single b 1) - 1) = ell b := by
      rw [ev_sub, one, ev_mon, ev_mon, length_single, obs_zero, sub_zero]
    have g2 : SlowSpan.ev (fun _ => (1:ℝ)) (mon (Pi.single b 1) - 1) = 0 := by
      rw [ev_sub, one, ev_mon, ev_mon, sub_self]
    have mom (a : Fin n) : moment ell ((1 - mon z) • P + (mon (Pi.single b 1) - 1) • Γ) a =
        ell b * SlowSpan.ev (fun _ => (1:ℝ)) (Γ a) := by
      simp only [moment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev_add, ev_mul_len, ev_mul_len, f1, f2, g1, g2]
      ring
    have add (u v : Fin n → ℤ) : observedLength ψ (u + v) = observedLength ψ u + observedLength ψ v := by
      simp [observedLength, mul_add, Finset.sum_add_distrib]
    have zero0 (f : Lau n) : SlowSpan.ev (fun _ => (0:ℝ)) f = 0 := by simp [SlowSpan.ev]
    have net : ∑ a, ψ a * SlowSpan.ev (fun _ => (1:ℝ)) (Γ a) = observedLength ψ z := by
      have h := ev_bd (observedLength ψ) Γ
      rw [path, ev_sub, one, ev_mon, ev_mon, obs_zero, sub_zero] at h
      rw [h]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : (fun v => observedLength ψ (Pi.single a 1 + v) - observedLength ψ v) =
          fun v => ψ a * (fun _ => (1:ℝ)) v + (fun _ => (0:ℝ)) v := by
        funext v; rw [add, length_single]; ring
      rw [e, ev_linear, zero0, add_zero]
    simp only [mom]
    rw [← net, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- A slow ghost path kills its ghost: any `ψ` that kills the moments of the slow closed chains
vanishes on a ghost `z` that some slow path from `0` reaches. -/
theorem ghost_killed {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell) (letter : Fin n) {K : ℕ} {z : Fin n → ℤ}
    (ghost : (sigma.mat^K) *ᵥ z = 0) {Γ : Fin n → Lau n}
    (path : bd Γ = mon z - 1) (slow : Slow sigma ell Γ) (ψ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    observedLength ψ z = 0 := by
  obtain ⟨X,c,s,m⟩ := ghost_parallelogram hb lengths ghost letter path slow
  have h := kill X c s
  rw [m ψ] at h
  exact (mul_eq_zero.mp h).resolve_left (lengths.1 letter).ne'

end GhostParallelogram

section Symmetry

/-! ## The Thue–Morse mechanism is excluded when the Perron lattice splits

`PerronSplit`: every integer vector is an integral Perron part (a rational multiple of an
`Mⁿ`-image) plus an integral ghost (killed by `Mⁿ`); that is, the gluing group
`ℤⁿ / (L_P ⊕ L₀)` is trivial. Under it, no permutation of the letters commuting with the
incidence matrix has all its cycles of length divisible by some `r ≥ 2`
(`no_symmetry_of_split`). The letter exchange of Thue–Morse (`r = 2`) is such a symmetry;
Thue–Morse has `χ = X (X - 2)` and gluing group `ℤ/2`.

Proof: the length averaged over the powers of the symmetry is again a length vector, and it is
invariant, so `D ∘ θ - D` has length zero and dies under `Mⁿ` (`ghosts_die`). Hence every
`Mⁿ`-image is invariant and the columns of `Mⁿ` are constant on cycles. A split vector is
`E + G` with `E` invariant and `Mⁿ G = 0`, so `Mⁿ D = Σₐ E a • Mⁿ eₐ` sums a function constant
on cycles: it lies in `r • Mⁿℤⁿ`. Iterating, every coordinate of `Mⁿ e_c` is divisible by all
powers of `r`, while `Mⁿ e_c` has length `βⁿ ℓ_c > 0`. -/

variable {n : ℕ}

/-- The Perron lattice splits off over `ℤ` (trivial gluing group). -/
def PerronSplit (sigma : Subst n) : Prop :=
  ∀ D : Fin n → ℤ, ∃ E G : Fin n → ℤ, D = E + G ∧ (sigma.mat^n) *ᵥ G = 0 ∧
    ∃ (N : ℤ) (w : Fin n → ℤ), N ≠ 0 ∧ N • E = (sigma.mat^n) *ᵥ w

theorem comm_pow {M : Matrix (Fin n) (Fin n) ℤ} {θ : Equiv.Perm (Fin n)}
    (comm : ∀ a b, M (θ a) (θ b) = M a b) (j : ℕ) (a b : Fin n) :
    M ((θ^j) a) ((θ^j) b) = M a b := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, comm, ih]

theorem pow_perm {M : Matrix (Fin n) (Fin n) ℤ} (θ : Equiv.Perm (Fin n))
    (comm : ∀ a b, M (θ a) (θ b) = M a b) (k : ℕ) (a b : Fin n) :
    (M^k) (θ a) (θ b) = (M^k) a b := by
  induction k generalizing a b with
  | zero => simp [Matrix.one_apply, θ.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ c, (M^k) (θ a) c * M c (θ b) = ∑ c, (M^k) (θ a) (θ c) * M (θ c) (θ b) :=
          (Equiv.sum_comp θ (fun c => (M^k) (θ a) c * M c (θ b))).symm
      _ = ∑ c, (M^k) a c * M c b := Finset.sum_congr rfl fun c _ => by rw [ih, comm]

theorem mulVec_perm {M : Matrix (Fin n) (Fin n) ℤ} (θ : Equiv.Perm (Fin n))
    (comm : ∀ a b, M (θ a) (θ b) = M a b) (D : Fin n → ℤ) (a : Fin n) :
    (M *ᵥ (D ∘ θ)) a = (M *ᵥ D) (θ a) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp]
  calc ∑ b, M a b * D (θ b) = ∑ b, M (θ a) (θ b) * D (θ b) :=
        Finset.sum_congr rfl fun b _ => by rw [comm]
    _ = ∑ c, M (θ a) c * D c := Equiv.sum_comp θ (fun c => M (θ a) c * D c)

/-- The length averaged over the powers of a permutation. -/
noncomputable def avgLen (θ : Equiv.Perm (Fin n)) (ell : Fin n → ℝ) : Fin n → ℝ :=
  fun a => ∑ j ∈ Finset.range (orderOf θ), ell ((θ^j) a)

theorem avgLen_inv (θ : Equiv.Perm (Fin n)) (ell : Fin n → ℝ) (a : Fin n) :
    avgLen θ ell (θ a) = avgLen θ ell a := by
  unfold avgLen
  have e (j : ℕ) : (θ^j) (θ a) = (θ^(j+1)) a := by rw [pow_succ, Equiv.Perm.mul_apply]
  simp only [e]
  have h1 := Finset.sum_range_succ' (fun j => ell ((θ^j) a)) (orderOf θ)
  have h2 := Finset.sum_range_succ (fun j => ell ((θ^j) a)) (orderOf θ)
  rw [pow_orderOf_eq_one] at h2
  simp only [pow_zero, Equiv.Perm.one_apply] at h1 h2
  linarith

theorem avgLen_lengthVec {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (θ : Equiv.Perm (Fin n))
    (comm : ∀ a b, sigma.mat (θ a) (θ b) = sigma.mat a b) :
    sigma.LengthVec beta (avgLen θ ell) := by
  refine ⟨fun a => Finset.sum_pos (fun j _ => lengths.1 _) ?_, fun b => ?_⟩
  · exact ⟨0, Finset.mem_range.mpr (orderOf_pos θ)⟩
  · simp only [avgLen, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lengths.2]
    calc ∑ a, ell a * (sigma.mat a ((θ^j) b) : ℝ)
        = ∑ a, ell ((θ^j) a) * (sigma.mat ((θ^j) a) ((θ^j) b) : ℝ) :=
          (Equiv.sum_comp (θ^j) (fun a => ell a * (sigma.mat a ((θ^j) b) : ℝ))).symm
      _ = ∑ a, ell ((θ^j) a) * (sigma.mat a b : ℝ) :=
          Finset.sum_congr rfl fun a _ => by rw [comm_pow comm]

/-- A symmetry of the incidence matrix does not move `Mⁿ`-images: `Mⁿ (D ∘ θ) = Mⁿ D`. -/
theorem image_comp {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (θ : Equiv.Perm (Fin n)) (comm : ∀ a b, sigma.mat (θ a) (θ b) = sigma.mat a b)
    (D : Fin n → ℤ) : (sigma.mat^n) *ᵥ (D ∘ θ) = (sigma.mat^n) *ᵥ D := by
  have zero : observedLength (avgLen θ ell) (D ∘ θ - D) = 0 := by
    rw [length_sub, sub_eq_zero]
    simp only [observedLength, Function.comp]
    calc ∑ b, avgLen θ ell b * (D (θ b) : ℝ) = ∑ b, avgLen θ ell (θ b) * (D (θ b) : ℝ) :=
          Finset.sum_congr rfl fun b _ => by rw [avgLen_inv]
      _ = ∑ b, avgLen θ ell b * (D b : ℝ) := Equiv.sum_comp θ (fun b => avgLen θ ell b * (D b : ℝ))
  have k := ghosts_die pisot (avgLen_lengthVec lengths θ comm) _ zero
  rwa [Matrix.mulVec_sub, sub_eq_zero] at k

/-- Every `Mⁿ`-image is invariant under a symmetry of the incidence matrix. -/
theorem image_symm {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (θ : Equiv.Perm (Fin n)) (comm : ∀ a b, sigma.mat (θ a) (θ b) = sigma.mat a b)
    (D : Fin n → ℤ) (a : Fin n) : ((sigma.mat^n) *ᵥ D) (θ a) = ((sigma.mat^n) *ᵥ D) a := by
  rw [← mulVec_perm θ (pow_perm θ comm n) D a, image_comp pisot lengths θ comm D]

/-- A function constant on the cycles of a permutation whose cycles all have length divisible
by `r` sums to `r` times an element of any subgroup containing its values. -/
theorem sum_dvd_of_orbits {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]
    (θ : Equiv.Perm α) {r : ℕ} (orbits : ∀ a, r ∣ (Finset.univ.filter fun b => θ.SameCycle a b).card)
    (S : AddSubgroup G) (f : α → G) (inv : ∀ a, f (θ a) = f a) (mem : ∀ a, f a ∈ S) :
    ∃ y ∈ S, ∑ a, f a = r • y := by
  have pw (a : α) (i : ℕ) : f ((θ^i) a) = f a := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, inv, ih]
  have cyc (a b : α) (h : θ.SameCycle a b) : f b = f a := by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact pw a i
  suffices h : ∀ s : Finset α, (∀ a ∈ s, ∀ b, θ.SameCycle a b → b ∈ s) →
      ∃ y ∈ S, ∑ a ∈ s, f a = r • y from h Finset.univ (fun _ _ b _ => Finset.mem_univ b)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro closed
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, S.zero_mem, by simp⟩
    · let O := Finset.univ.filter fun b => θ.SameCycle a b
      have sub : O ⊆ s := fun b hb => closed a ha b (Finset.mem_filter.mp hb).2
      have aO : a ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
      have closed' : ∀ x ∈ s \ O, ∀ b, θ.SameCycle x b → b ∈ s \ O := by
        intro x hx b hxb
        obtain ⟨hxs, hxO⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨closed x hxs b hxb, fun hbO => hxO ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hbO).2).trans hxb.symm⟩
      obtain ⟨y, hy, e⟩ := ih (s \ O) (Finset.sdiff_ssubset sub ⟨a, aO⟩) closed'
      obtain ⟨t, ht⟩ := orbits a
      refine ⟨y + t • f a, S.add_mem hy (S.nsmul_mem (mem a) t), ?_⟩
      rw [← Finset.sum_sdiff sub, e, Finset.sum_congr rfl (fun b hb => cyc a b (Finset.mem_filter.mp hb).2),
        Finset.sum_const]
      change r • y + O.card • f a = _
      rw [ht, smul_add, mul_smul]

/-- **No symmetry under a split Perron lattice.** If the Perron lattice splits off over `ℤ`,
no permutation of the letters commuting with the incidence matrix has all its cycles of
length divisible by some `r ≥ 2`. In particular no fixed-point-free involution (the letter
exchange of Thue–Morse) commutes with `M`. -/
theorem no_symmetry_of_split (letter : Fin n) {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) (θ : Equiv.Perm (Fin n))
    (comm : ∀ a b, sigma.mat (θ a) (θ b) = sigma.mat a b) {r : ℕ} (hr : 2 ≤ r)
    (orbits : ∀ a, r ∣ (Finset.univ.filter fun b => θ.SameCycle a b).card) : False := by
  classical
  set P := sigma.mat^n with hP
  let Z : AddSubgroup (Fin n → ℤ) :=
    { carrier := {z | ∃ D, P *ᵥ D = z}
      add_mem' := by
        rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
        exact ⟨D + E, Matrix.mulVec_add _ _ _⟩
      zero_mem' := ⟨0, Matrix.mulVec_zero _⟩
      neg_mem' := by
        rintro _ ⟨D, rfl⟩
        exact ⟨-D, Matrix.mulVec_neg _ _⟩ }
  have inv (D : Fin n → ℤ) (a : Fin n) : (P *ᵥ D) (θ a) = (P *ᵥ D) a :=
    image_symm pisot lengths θ comm D a
  have col (a : Fin n) : P *ᵥ Pi.single (θ a) 1 = P *ᵥ Pi.single a 1 := by
    have h := image_comp pisot lengths θ comm (Pi.single (θ a) 1)
    have e : (Pi.single (θ a) (1:ℤ)) ∘ θ = Pi.single a 1 := by
      funext b
      simp only [Function.comp, Pi.single_apply, θ.injective.eq_iff]
    rw [e] at h
    exact h.symm
  have perron {E w : Fin n → ℤ} {N : ℤ} (hN : N ≠ 0) (hE : N • E = P *ᵥ w) (a : Fin n) :
      E (θ a) = E a := by
    have h1 := congrFun hE (θ a)
    have h2 := congrFun hE a
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [inv w a] at h1
    exact mul_left_cancel₀ hN (h1.trans h2.symm)
  have expand (E : Fin n → ℤ) : P *ᵥ E = ∑ a, E a • P *ᵥ Pi.single a 1 := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have shrink (z : Fin n → ℤ) (hz : z ∈ Z) : ∃ y ∈ Z, z = r • y := by
    obtain ⟨D, rfl⟩ : ∃ D, P *ᵥ D = z := hz
    obtain ⟨E, G, rfl, hG, N, w, hN, hE⟩ := split D
    obtain ⟨y, hy, hs⟩ := sum_dvd_of_orbits θ orbits Z (fun a => E a • P *ᵥ Pi.single a 1)
      (fun a => by rw [perron hN hE, col])
      (fun a => ⟨E a • Pi.single a 1, Matrix.mulVec_smul _ _ _⟩)
    refine ⟨y, hy, ?_⟩
    rw [Matrix.mulVec_add, hG, add_zero, expand]
    exact hs
  have deep (k : ℕ) (z : Fin n → ℤ) (hz : z ∈ Z) : ∃ y ∈ Z, z = (r^k) • y := by
    induction k generalizing z with
    | zero => exact ⟨z, hz, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, rfl⟩ := ih z hz
      obtain ⟨y', hy', rfl⟩ := shrink y hy
      exact ⟨y', hy', by rw [pow_succ, mul_smul]⟩
  have ne : P *ᵥ Pi.single letter 1 ≠ 0 := by
    intro h
    have e := length_pow lengths n (Pi.single letter 1)
    rw [← hP, h, obs_zero, length_single] at e
    have h1 := lengths.1 letter
    have h2 := pow_pos (zero_lt_one.trans pisot.2.1) n
    exact (mul_pos h2 h1).ne e
  apply ne
  funext a
  set x := (P *ᵥ Pi.single letter 1) a
  obtain ⟨y, -, hy⟩ := deep x.natAbs _ ⟨Pi.single letter 1, rfl⟩
  have dvd : ((r:ℤ)^x.natAbs) ∣ x := ⟨y a, by
    change (P *ᵥ Pi.single letter 1) a = _
    rw [hy]
    simp⟩
  refine Int.eq_zero_of_abs_lt_dvd dvd ?_
  have lt : x.natAbs < r^x.natAbs := Nat.lt_pow_self (by omega)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast lt

end Symmetry

section ScaledSplit

/-! ## The Bézout projector splits the Perron lattice for every `Q(0) ≠ 0`

With `χ = Xᵏ Q` and `Q = Q(0) + X R`, the Bézout identity `A Q = Q(0)ᵏ - Xᵏ (-R)ᵏ` holds over
`ℤ` for ALL `Q : ℤ[X]` (no unit assumption). At `M`, `P_s = Mᵏ (-R(M))ᵏ` satisfies
`P_s² = Q(0)ᵏ P_s`, `Mⁿ (Q(0)ᵏ I - P_s) = 0`, `Q(0)ⁿ P_s = Mⁿ (P_s (-R(M))ⁿ)`, and `P_s M = M P_s`.
Whenever `Q(0)ᵏ • P = P_s` for an integer matrix `P` (in particular, in the `Q(0)² = 1` corner
with `P = Q(0)ᵏ • P_s`), `P` gives an exact `SplitData sigma`. -/

variable {n : ℕ}

/-- **The Perron split as an integer idempotent**: `π_P = P`, `π_0 = 1 - P`, with `P² = P`,
`Mⁿ(1 - P) = 0`, `N P = Mⁿ W` (`N ≠ 0`) and `P M = M P`. -/
structure SplitData (sigma : Subst n) where
  P : Matrix (Fin n) (Fin n) ℤ
  idem : P * P = P
  ghost : sigma.mat^n * (1 - P) = 0
  N : ℤ
  W : Matrix (Fin n) (Fin n) ℤ
  N0 : N ≠ 0
  perron : N • P = sigma.mat^n * W
  comm : P * sigma.mat = sigma.mat * P

theorem SplitData.perronSplit {sigma : Subst n} (D : SplitData sigma) : PerronSplit sigma := fun x =>
  ⟨D.P *ᵥ x, (1 - D.P) *ᵥ x, by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel,
    by rw [Matrix.mulVec_mulVec, D.ghost, Matrix.zero_mulVec],
    D.N, D.W *ᵥ x, D.N0, by rw [← Matrix.smul_mulVec, D.perron, ← Matrix.mulVec_mulVec]⟩

open Polynomial

/-- The universal Bézout projector of `Q = c + X R`: `Xᵏ (-R)ᵏ` (valid for ALL `Q : ℤ[X]`). -/
noncomputable def scaledProj (k : ℕ) (Q : ℤ[X]) : ℤ[X] := X^k * (-Q.divX)^k

/-- Its universal Bézout cofactor `Σ_{i<k} cⁱ (-X R)^{k-1-i}`. -/
noncomputable def scaledCofactor (k : ℕ) (Q : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range k, C (Q.coeff 0) ^ i * (-(X * Q.divX)) ^ (k - 1 - i)

/-- **The universal Bézout identity (all `Q : ℤ[X]`, no unit assumption)**:
`scaledCofactor k Q * Q = C (Q(0)ᵏ) - Xᵏ (-R)ᵏ`. -/
theorem scaled_bezout (k : ℕ) (Q : ℤ[X]) :
    scaledCofactor k Q * Q = C (Q.coeff 0 ^ k) - scaledProj k Q := by
  have sub : C (Q.coeff 0) - -(X * Q.divX) = Q := by
    rw [sub_neg_eq_add, add_comm]; exact X_mul_divX_add Q
  have geom := geom_sum₂_mul (C (Q.coeff 0)) (-(X * Q.divX)) k
  rw [sub] at geom
  unfold scaledCofactor scaledProj
  rw [geom, map_pow]
  have h1 : (-(X * Q.divX)) ^ k = X ^ k * (-Q.divX) ^ k := by
    rw [show -(X * Q.divX) = X * (-Q.divX) by ring, mul_pow]
  rw [h1]

/-- **The universal matrix identities of the Bézout projector**, all from `Mᵏ Q(M) = 0` for any
`Q(0) ≠ 0` (no unit assumption). -/
theorem scaled_split {sigma : Subst n} {k : ℕ} {Q : ℤ[X]} (hpq : sigma.mat.charpoly = X^k * Q)
    (hQ0 : Q.coeff 0 ≠ 0) :
    aeval sigma.mat (scaledProj k Q) * aeval sigma.mat (scaledProj k Q) =
      Q.coeff 0 ^ k • aeval sigma.mat (scaledProj k Q) ∧
    sigma.mat^n * (Q.coeff 0 ^ k • (1 : Matrix (Fin n) (Fin n) ℤ) - aeval sigma.mat (scaledProj k Q)) = 0 ∧
    Q.coeff 0 ^ n • aeval sigma.mat (scaledProj k Q) =
      sigma.mat^n * aeval sigma.mat (scaledProj k Q * (-Q.divX)^n) ∧
    aeval sigma.mat (scaledProj k Q) * sigma.mat = sigma.mat * aeval sigma.mat (scaledProj k Q) := by
  have Qne : Q ≠ 0 := fun h => hQ0 (by rw [h, coeff_zero])
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) Qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  have ch : aeval sigma.mat (X^k * Q) = 0 := by rw [← hpq]; exact Matrix.aeval_self_charpoly _
  have kq (t : ℤ[X]) : aeval sigma.mat (X^k * Q * t) = 0 := by rw [map_mul, ch, zero_mul]
  have hc (m : ℕ) : aeval sigma.mat (C (Q.coeff 0 ^ m) - scaledProj m Q) =
      Q.coeff 0 ^ m • (1 : Matrix (Fin n) (Fin n) ℤ) - aeval sigma.mat (scaledProj m Q) := by
    rw [map_sub, aeval_C, Algebra.algebraMap_eq_smul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : aeval sigma.mat (scaledProj k Q * (C (Q.coeff 0 ^ k) - scaledProj k Q)) = 0 := by
      rw [← scaled_bezout k Q, show scaledProj k Q * (scaledCofactor k Q * Q) =
        X^k * Q * ((-Q.divX)^k * scaledCofactor k Q) by unfold scaledProj; ring]
      exact kq _
    rw [map_mul, hc k, mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero] at h
    exact h.symm
  · have h : aeval sigma.mat (X^n * (C (Q.coeff 0 ^ k) - scaledProj k Q)) = 0 := by
      rw [← scaled_bezout k Q, show (X : ℤ[X])^n = X^(n-k) * X^k by rw [← pow_add, Nat.sub_add_cancel kn],
        show X^(n-k) * X^k * (scaledCofactor k Q * Q) = X^k * Q * (X^(n-k) * scaledCofactor k Q) by ring]
      exact kq _
    rwa [map_mul, map_pow, aeval_X, hc k] at h
  · have h : aeval sigma.mat (scaledProj k Q * (C (Q.coeff 0 ^ n) - scaledProj n Q)) = 0 := by
      rw [← scaled_bezout n Q, show scaledProj k Q * (scaledCofactor n Q * Q) =
        X^k * Q * ((-Q.divX)^k * scaledCofactor n Q) by unfold scaledProj; ring]
      exact kq _
    rw [map_mul, hc n, mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero] at h
    rw [h]
    have hmul : scaledProj k Q * scaledProj n Q = X^n * (scaledProj k Q * (-Q.divX)^n) := by
      unfold scaledProj; ring
    rw [← map_mul, hmul, map_mul, map_pow, aeval_X]
  · calc aeval sigma.mat (scaledProj k Q) * sigma.mat = aeval sigma.mat (scaledProj k Q * X) := by
          rw [map_mul, aeval_X]
      _ = aeval sigma.mat (X * scaledProj k Q) := by rw [mul_comm]
      _ = sigma.mat * aeval sigma.mat (scaledProj k Q) := by rw [map_mul, aeval_X]

/-- **Constructive `SplitData` whenever `Q(0)ᵏ` divides the universal Bézout projector**
(works for ALL `Q(0) ≠ 0`, with the `Q(0)² = 1` unit case as a 2-line corner!). -/
noncomputable def SplitData.of_scaled_dvd {sigma : Subst n} {k : ℕ} {Q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * Q) (hQ0 : Q.coeff 0 ≠ 0)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : Q.coeff 0 ^ k • P = aeval sigma.mat (scaledProj k Q)) :
    SplitData sigma := by
  have hck : Q.coeff 0 ^ k ≠ 0 := pow_ne_zero k hQ0
  have hcancel : ∀ A B : Matrix (Fin n) (Fin n) ℤ, Q.coeff 0 ^ k • A = Q.coeff 0 ^ k • B → A = B := by
    intro A B h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hck hij
  obtain ⟨hid, hgh, hper, hcm⟩ := scaled_split hpq hQ0
  refine
    { P := P
      idem := hcancel _ _ (hcancel _ _ (by
        calc Q.coeff 0 ^ k • (Q.coeff 0 ^ k • (P * P))
            = (Q.coeff 0 ^ k • P) * (Q.coeff 0 ^ k • P) := by rw [Matrix.smul_mul, Matrix.mul_smul]
          _ = Q.coeff 0 ^ k • (Q.coeff 0 ^ k • P) := by rw [hP, hid]))
      ghost := hcancel _ _ (by
        rw [smul_zero, ← Matrix.mul_smul, smul_sub, hP, hgh])
      N := Q.coeff 0 ^ (n + k)
      W := aeval sigma.mat (scaledProj k Q * (-Q.divX)^n)
      N0 := pow_ne_zero (n + k) hQ0
      perron := by rw [pow_add, mul_smul, hP, hper]
      comm := hcancel _ _ (by rw [← Matrix.smul_mul, ← Matrix.mul_smul, hP, hcm]) }

/-- The `Q(0)² = 1` corner of `SplitData.of_scaled_dvd` (no `IsUnit` needed). -/
noncomputable def SplitData.of_unit_corner {sigma : Subst n} {k : ℕ} {Q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * Q) (hsq : Q.coeff 0 ^ 2 = 1) : SplitData sigma :=
  have hQ0 : Q.coeff 0 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hsq; norm_num at hsq
  SplitData.of_scaled_dvd hpq hQ0 (Q.coeff 0 ^ k • aeval sigma.mat (scaledProj k Q)) (by
    rw [smul_smul, ← mul_pow, ← sq, hsq, one_pow, one_smul])

/-- **No Thue–Morse symmetry whenever `Q(0)ᵏ` divides the Bézout projector** (all `Q(0) ≠ 0`). -/
theorem no_symmetry_of_scaled_dvd (letter : Fin n) {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {k : ℕ} {Q : Polynomial ℤ} (hpq : sigma.mat.charpoly = Polynomial.X^k * Q)
    (hQ0 : Q.coeff 0 ≠ 0) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : Q.coeff 0 ^ k • P = aeval sigma.mat (scaledProj k Q))
    (θ : Equiv.Perm (Fin n)) (comm : ∀ a b, sigma.mat (θ a) (θ b) = sigma.mat a b)
    {r : ℕ} (hr : 2 ≤ r) (orbits : ∀ a, r ∣ (Finset.univ.filter fun b => θ.SameCycle a b).card) :
    False :=
  no_symmetry_of_split letter pisot lengths (SplitData.of_scaled_dvd hpq hQ0 P hP).perronSplit
    θ comm hr orbits

end ScaledSplit

section Cyclic

/-! ## The Perron part is cyclic, and a trap's extra charge is neutral

`NoRealTrap.krylov_spans`: with `χ = Xᵏ q`, `q` irreducible over `ℚ`, `q(0) ≠ 0`, the `M`-orbit of any
nonzero `u` with `q(M) u = 0` spans `ker q(M)` (the Krylov map on polynomials of degree
`< deg q` is injective, and `ker q(M)` has dimension at most `deg q`, being disjoint from the
generalized `0`-eigenspace of dimension `k`).

`NoRealTrap.orbit_kills_perron`: a real functional vanishing on the `M`-orbit of a vector of positive
length vanishes on every `Mⁿ`-image (the Perron part).

`neutral_charge`: if a functional kills the moments of all slow closed chains and is not a
multiple of the length, then a nonzero `ψ` with `ψ M = 0` (every image `σ(b)` has total charge
zero) vanishing on the Perron part kills them too. `trap_neutral_charge`: every real trap of
a Pisot substitution forces such a charge. Thue–Morse carries `ψ = (1, -1)`. -/

variable {n : ℕ}


/-- **The last nonzero term before a zero**, by structural recursion on `m`: a sequence nonzero at
`0` and zero at `m` has `j < m` with `f j ≠ 0` and `f (j+1) = 0`. -/
theorem last_nonzero {α : Type*} [Zero α] (f : ℕ → α) (h0 : f 0 ≠ 0) :
    ∀ m, f m = 0 → ∃ j, j < m ∧ f j ≠ 0 ∧ f (j+1) = 0
  | 0, hm => absurd hm h0
  | m+1, hm => by
    by_cases h : f m = 0
    · obtain ⟨j, hj, a, b⟩ := last_nonzero f h0 m h
      exact ⟨j, by omega, a, b⟩
    · exact ⟨m, by omega, h, hm⟩

/-- **A slow-moment annihilator other than the length gives a neutral charge.** -/
theorem neutral_charge {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0)
    (other : ∀ c : ℝ, φ ≠ c • ell) :
    ∃ ψ : Fin n → ℝ, ψ ≠ 0 ∧ (∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) ∧
      (∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0) ∧
      ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0 := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨c, perron⟩ := only_length pisot lengths φ kill
  set φ' := φ - c • ell with hφ'
  let ψ : ℕ → Fin n → ℝ := fun j a => observedLength φ' ((sigma.mat^j) *ᵥ Pi.single a 1)
  have ψobs (j : ℕ) (E : Fin n → ℤ) :
      observedLength (ψ j) E = observedLength φ' ((sigma.mat^j) *ᵥ E) := obs_expand φ' _ E
  have kill' (X : Fin n → Lau n) (h₁ : bd X = 0) (h₂ : Slow sigma ell X) :
      ∑ a, φ' a * moment ell X a = 0 := by
    have e : ∑ a, φ' a * moment ell X a = ∑ a, φ a * moment ell X a - c * ∑ a, ell a * moment ell X a := by
      simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, kill X h₁ h₂, moment_len ell h₁, mul_zero, sub_zero]
  have killψ (j : ℕ) (X : Fin n → Lau n) (h₁ : bd X = 0) (h₂ : Slow sigma ell X) :
      ∑ a, ψ j a * moment ell X a = 0 := by
    have h := kill' (infl sigma j X) (by rw [bd_infl, h₁, map_zero]) (h₂.inflate j)
    rw [moment_infl lengths j h₁ φ'] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_pos hb j).ne'
  have zero_n : ψ n = 0 := funext fun a => perron (Pi.single a 1)
  have ne0 : ψ 0 ≠ 0 := by
    intro h
    apply other c
    have e : ψ 0 = φ' := by
      funext a
      simp only [ψ, pow_zero, Matrix.one_mulVec, length_single]
    rw [e, hφ', sub_eq_zero] at h
    exact h
  obtain ⟨j, -, hjne, hj1⟩ := last_nonzero ψ ne0 n zero_n
  refine ⟨ψ j, hjne, fun b => ?_, fun D => ?_, killψ j⟩
  · have e : ψ (j+1) b = ∑ a, ψ j a * (sigma.mat a b : ℝ) := by
      change observedLength φ' ((sigma.mat^(j+1)) *ᵥ Pi.single b 1) = _
      rw [pow_succ, ← Matrix.mulVec_mulVec, ← ψobs]
      simp only [observedLength, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← e, hj1]
    rfl
  · rw [ψobs, Matrix.mulVec_mulVec, ← pow_add, add_comm, pow_add, ← Matrix.mulVec_mulVec]
    exact perron _

/-- **Every real trap carries a neutral charge.** A real trap of a Pisot substitution forces a
nonzero `ψ` with `ψ M = 0`, vanishing on the Perron part, that kills the moments of all slow
closed chains (`no_real_trap_of_moments` and `neutral_charge`). -/
theorem trap_neutral_charge {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ ψ : Fin (p+1) → ℝ, ψ ≠ 0 ∧ (∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) ∧
      (∀ D, observedLength ψ ((sigma.mat^(p+1)) *ᵥ D) = 0) ∧
      ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0 := by
  by_contra absent
  refine no_real_trap_of_moments pisot lengths (fun φ kill => ?_) trap o ho real
  by_contra no
  push_neg at no
  exact absent (neutral_charge pisot lengths φ kill no)

end Cyclic

section GhostReduction

/-! ## Reduction of the singular fork to slow ghost paths

`gluing_killed`: for `χ = Xᵏ Q` with `Q(0) ≠ 0`, `Q(0)ᵏ D` is an integral ghost plus an integral
vector whose `Q(0)ⁿ`-multiple is an `Mⁿ`-image (the Bezout identity of `split_of_unit`, without
dividing). `no_real_trap_of_ghost_paths`: if every integral ghost is joined to `0` by a slow
chain, there is no real trap. The neutral charge of `trap_neutral_charge` vanishes on the
Perron part by construction and on every slowly reached ghost by `ghost_killed`, so it is zero. -/

variable {n : ℕ}

open Polynomial in
/-- **The gluing group is killed by `Q(0)ᵏ`.** -/
theorem gluing_killed {sigma : Subst n} {k : ℕ} {Q : ℤ[X]} (hpq : sigma.mat.charpoly = X^k * Q)
    (hc0 : Q.coeff 0 ≠ 0) (D : Fin n → ℤ) :
    ∃ E G w : Fin n → ℤ, (Q.coeff 0)^k • D = E + G ∧ (sigma.mat^n) *ᵥ G = 0 ∧
      (Q.coeff 0)^n • E = (sigma.mat^n) *ᵥ w := by
  classical
  set c := Q.coeff 0 with hc
  set R := Q.divX
  have hQ : Q = C c + X * R := by rw [add_comm]; exact (X_mul_divX_add Q).symm
  have Qne : Q ≠ 0 := by
    rintro h
    rw [h, coeff_zero] at hc
    exact hc0 hc
  have ch : aeval sigma.mat (X^k * Q) = 0 := by rw [← hpq]; exact Matrix.aeval_self_charpoly _
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) Qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  obtain ⟨A, hA⟩ := sub_dvd_pow_sub_pow (C c) (-(X*R)) k
  obtain ⟨A₂, hA₂⟩ := sub_dvd_pow_sub_pow (C c) (-(X*R)) n
  have hsub : C c - -(X*R) = Q := by rw [hQ]; ring
  rw [hsub] at hA hA₂
  have id1 : C (c^k) = Q * A + X^k * (-R)^k := by
    rw [C_pow]
    linear_combination hA
  have id2 : C (c^n) * (X^k * (-R)^k) =
      X^n * ((-R)^n * (X^k * (-R)^k)) + (X^k * Q) * (A₂ * (-R)^k) := by
    rw [C_pow]
    linear_combination (X^k * (-R)^k) * hA₂
  have ev (D : Fin n → ℤ) (p : ℤ[X]) (r : ℤ) :
      aeval sigma.mat (C r * p) *ᵥ D = r • (aeval sigma.mat p *ᵥ D) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec]
  have big : sigma.mat^n * aeval sigma.mat (Q * A) = 0 := by
    have e : (X:ℤ[X])^n * (Q * A) = X^(n-k) * (X^k * Q) * A := by
      rw [show (X:ℤ[X])^n = X^(n-k) * X^k by rw [← pow_add, Nat.sub_add_cancel kn]]
      ring
    rw [← aeval_X_pow (R := ℤ), ← map_mul, e, map_mul, map_mul, ch, mul_zero, zero_mul]
  set G' := aeval sigma.mat (Q * A) *ᵥ D
  set E' := aeval sigma.mat (X^k * (-R)^k) *ᵥ D
  set w' := aeval sigma.mat ((-R)^n * (X^k * (-R)^k)) *ᵥ D
  have split' : c^k • D = G' + E' := by
    have h : aeval sigma.mat (C (c^k)) *ᵥ D = aeval sigma.mat (Q * A + X^k * (-R)^k) *ᵥ D := by
      rw [id1]
    rw [show (C (c^k) : ℤ[X]) = C (c^k) * 1 by rw [mul_one], ev, map_one, Matrix.one_mulVec, map_add,
      Matrix.add_mulVec] at h
    exact h
  have perron : c^n • E' = sigma.mat^n *ᵥ w' := by
    have h : aeval sigma.mat (C (c^n) * (X^k * (-R)^k)) *ᵥ D =
        aeval sigma.mat (X^n * ((-R)^n * (X^k * (-R)^k)) + (X^k * Q) * (A₂ * (-R)^k)) *ᵥ D := by
      rw [id2]
    rw [ev] at h
    have z : aeval sigma.mat ((X^k * Q) * (A₂ * (-R)^k)) = 0 := by rw [map_mul, ch, zero_mul]
    have s : aeval sigma.mat (X^n * ((-R)^n * (X^k * (-R)^k))) =
        sigma.mat^n * aeval sigma.mat ((-R)^n * (X^k * (-R)^k)) := by
      rw [map_mul, aeval_X_pow]
    rw [map_add, z, add_zero, s, ← Matrix.mulVec_mulVec] at h
    exact h
  refine ⟨E', G', w', ?_, ?_, perron⟩
  · rw [split', add_comm]
  · rw [Matrix.mulVec_mulVec, big, Matrix.zero_mulVec]

/-- **No real trap once every ghost is reached slowly.** For a Pisot characteristic polynomial
(no determinant or splitting hypothesis): if every integral ghost `G` (`Mⁿ G = 0`) is joined
to `0` by a slow chain, there is no real trap. -/
theorem no_real_trap_of_ghost_paths {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (paths : ∀ G : Fin (p+1) → ℤ, (sigma.mat^(p+1)) *ᵥ G = 0 →
      ∃ Γ : Fin (p+1) → Lau (p+1), bd Γ = mon G - 1 ∧ Slow sigma ell Γ)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨ψ, ne, -, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
  obtain ⟨k, Q, hpq, hc, -⟩ := pisot_split pisot
  have smulL (m : ℤ) (E : Fin (p+1) → ℤ) : observedLength ψ (m • E) = (m : ℝ) * observedLength ψ E := by
    simp only [observedLength, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have cast_ne (j : ℕ) : ((Q.coeff 0 ^ j : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pow_ne_zero _ hc)
  apply ne
  funext a
  obtain ⟨E, G, w, hD, hG, hE⟩ := gluing_killed hpq hc (Pi.single a 1)
  obtain ⟨Γ, path, slow⟩ := paths G hG
  have g0 := ghost_killed hb lengths 0 hG path slow ψ kill
  have e0 : observedLength ψ E = 0 := by
    have h := perron w
    rw [← hE, smulL] at h
    exact (mul_eq_zero.mp h).resolve_left (cast_ne _)
  have h : observedLength ψ ((Q.coeff 0)^k • Pi.single a 1) = 0 := by
    rw [hD, length_add, e0, g0, add_zero]
  rw [smulL, length_single] at h
  exact (mul_eq_zero.mp h).resolve_left (cast_ne _)

end GhostReduction

section TopGhosts

/-! ## Only top ghosts matter, up to multiples and images

The neutral charge of a trap satisfies `ψ M = 0`, so it vanishes on every `M`-image. Hence it
suffices that, for every integral ghost `G`, some nonzero multiple `N G` is joined slowly to `0`
modulo an `M`-image: `N G - M y` (itself a ghost) is the endpoint of a slow chain. -/

variable {n : ℕ}

/-- A neutral charge vanishes on `M`-images. -/
theorem neutral_image {sigma : Subst n} (ψ : Fin n → ℝ)
    (neutral : ∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) (y : Fin n → ℤ) :
    observedLength ψ (sigma.mat *ᵥ y) = 0 := by
  have e : observedLength ψ (sigma.mat *ᵥ y) = ∑ b, (y b : ℝ) * ∑ a, ψ a * (sigma.mat a b : ℝ) := by
    simp only [observedLength, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  exact Finset.sum_eq_zero fun b _ => by rw [neutral b, mul_zero]

/-- **No real trap once every top ghost is reached slowly, up to a multiple and an image.** -/
theorem no_real_trap_of_top_ghost_paths {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (paths : ∀ G : Fin (p+1) → ℤ, (sigma.mat^(p+1)) *ᵥ G = 0 →
      ∃ (N : ℤ) (y : Fin (p+1) → ℤ) (K : ℕ) (Γ : Fin (p+1) → Lau (p+1)), N ≠ 0 ∧
        (sigma.mat^K) *ᵥ (N • G - sigma.mat *ᵥ y) = 0 ∧
        bd Γ = mon (N • G - sigma.mat *ᵥ y) - 1 ∧ Slow sigma ell Γ)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨ψ, ne, neutral, perron, kill⟩ := trap_neutral_charge pisot lengths trap o ho real
  obtain ⟨k, Q, hpq, hc, -⟩ := pisot_split pisot
  have smulL (m : ℤ) (E : Fin (p+1) → ℤ) : observedLength ψ (m • E) = (m : ℝ) * observedLength ψ E := by
    simp only [observedLength, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have ghost0 (G : Fin (p+1) → ℤ) (hG : (sigma.mat^(p+1)) *ᵥ G = 0) : observedLength ψ G = 0 := by
    obtain ⟨N, y, K, Γ, hN, hK, path, slow⟩ := paths G hG
    have g := ghost_killed hb lengths 0 hK path slow ψ kill
    rw [length_sub, neutral_image ψ neutral, sub_zero, smulL] at g
    exact (mul_eq_zero.mp g).resolve_left (Int.cast_ne_zero.mpr hN)
  have cast_ne (j : ℕ) : ((Q.coeff 0 ^ j : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pow_ne_zero _ hc)
  apply ne
  funext a
  obtain ⟨E, G, w, hD, hG, hE⟩ := gluing_killed hpq hc (Pi.single a 1)
  have g0 := ghost0 G hG
  have e0 : observedLength ψ E = 0 := by
    have h := perron w
    rw [← hE, smulL] at h
    exact (mul_eq_zero.mp h).resolve_left (cast_ne _)
  have h : observedLength ψ ((Q.coeff 0)^k • Pi.single a 1) = 0 := by
    rw [hD, length_add, e0, g0, add_zero]
  rw [smulL, length_single] at h
  exact (mul_eq_zero.mp h).resolve_left (cast_ne _)

/-- **Exactly coinciding inflations reach their ghost slowly.** If `σᴷ(u) = σᴷ(w)` as words,
the difference of the two word chains started at `-ab w` is a path from `0` to `ab u - ab w`
whose `K`-th inflation vanishes. -/
theorem coincident_words_path {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ}
    (u w : List (Fin n)) (same : u.flatMap (sigma.iter K) = w.flatMap (sigma.iter K)) :
    bd (chain u (-ab w) - chain w (-ab w)) = mon (ab u - ab w) - 1 ∧
      Slow sigma ell (chain u (-ab w) - chain w (-ab w)) := by
  refine ⟨?_, ?_⟩
  · rw [bd_sub, bd_chain, bd_chain, neg_add_cancel, mon_zero,
      show -ab w + ab u = ab u - ab w by abel]
    ring
  · apply Slow.of_infl lengths hb K
    rw [infl_sub, infl_chain, infl_chain, same, sub_self]
    exact slow_zero

/-- **No real trap from exact coincidences.** If every integral ghost has a nonzero multiple
that, modulo an `M`-image, is the abelianised difference of two words with equal `K`-th
images, there is no real trap. -/
theorem no_real_trap_of_coincident_words {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (words : ∀ G : Fin (p+1) → ℤ, (sigma.mat^(p+1)) *ᵥ G = 0 →
      ∃ (N : ℤ) (y : Fin (p+1) → ℤ) (K : ℕ) (u w : List (Fin (p+1))), N ≠ 0 ∧
        u.flatMap (sigma.iter K) = w.flatMap (sigma.iter K) ∧ ab u - ab w = N • G - sigma.mat *ᵥ y)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  have hb := zero_lt_one.trans pisot.2.1
  refine no_real_trap_of_top_ghost_paths pisot lengths (fun G hG => ?_) trap o ho real
  obtain ⟨N, y, K, u, w, hN, same, hab⟩ := words G hG
  obtain ⟨b, s⟩ := coincident_words_path lengths hb u w same
  refine ⟨N, y, K, _, hN, ?_, hab ▸ b, s⟩
  rw [← hab, Matrix.mulVec_sub, ← ab_flatMap_iter, ← ab_flatMap_iter, same, sub_self]

end TopGhosts

section OpenMoments

/-! ## Ghost mismatches of a slow chain are neutral

`ghost_parallelogram` closes a slow ghost path with one parallelogram. The same closure works for
any slow chain `X` whose boundary dies under `Mᴷ`: `Y = (mon e_b - 1) • X - (bd X) • e_b` is closed,
slow (its second term inflates to `0`), and its moment against `ψ` is `ℓ_b` times the
`ψ`-moment of `bd X`. For a boundary of ghost mismatches `∑ (mon q - mon (q + g))` this is
`-ℓ_b ψ(∑ g)` (`ghost_defect_kill`), and `comp_ghost_kill` feeds in the slowness of a compared
pair of copies from `slow_comp`. -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- **The boundary of a slow chain killed by `Mᴷ` is neutral for every slow-moment annihilator.** -/
theorem dead_boundary_kill (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (b : Fin n) {K : ℕ}
    {X : Fin n → Lau n} (slow : Slow sigma ell X) (dead : mu sigma K (bd X) = 0)
    (ψ : Fin n → ℝ) (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ev (observedLength ψ) (bd X) = 0 := by
  classical
  have one : (1 : Lau n) = mon 0 := by simp [mon, AddMonoidAlgebra.one_def]
  let P : Fin n → Lau n := Pi.single b 1
  have bdP : bd P = mon (Pi.single b 1) - 1 := by
    simp only [bd, P]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ne; simp [ne]
    · simp
  let Y : Fin n → Lau n := (mon (Pi.single b 1) - 1) • X + (-bd X) • P
  have closed : bd Y = 0 := by
    simp only [Y]
    rw [bd_add, bd_smul, bd_smul, bdP]
    ring
  have slowY : Slow sigma ell Y := by
    refine Slow.add lengths hb.le (slow.smul lengths hb.le _) ?_
    apply Slow.of_infl lengths hb K
    rw [infl_smul, map_neg, dead, neg_zero, zero_smul]
    exact slow_zero
  have lenB : ev (observedLength ell) (bd X) = 0 := by
    have h := ev_mu_len lengths K (bd X)
    rw [dead, ev_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hb K).ne'
  have oneB : SlowSpan.ev (fun _ => (1:ℝ)) (bd X) = 0 := by
    rw [ev_bd]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [SlowSpan.ev]
  have g1 : ev (observedLength ell) (mon (Pi.single b 1) - 1) = ell b := by
    rw [ev_sub, one, ev_mon, ev_mon, length_single, obs_zero, sub_zero]
  have g2 : SlowSpan.ev (fun _ => (1:ℝ)) (mon (Pi.single b 1) - 1) = 0 := by
    rw [ev_sub, one, ev_mon, ev_mon, sub_self]
  have mom (a : Fin n) : moment ell Y a = ell b * SlowSpan.ev (fun _ => (1:ℝ)) (X a) := by
    simp only [Y, moment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ev_add, ev_mul_len, ev_mul_len, g1, g2, ev_neg, SlowSpan.ev, ev_neg, lenB, oneB]
    simp [SlowSpan.ev]
  have add (u v : Fin n → ℤ) : observedLength ψ (u + v) = observedLength ψ u + observedLength ψ v := by
    simp [observedLength, mul_add, Finset.sum_add_distrib]
  have zero0 (f : Lau n) : SlowSpan.ev (fun _ => (0:ℝ)) f = 0 := by simp [SlowSpan.ev]
  have net : ∑ a, ψ a * SlowSpan.ev (fun _ => (1:ℝ)) (X a) = ev (observedLength ψ) (bd X) := by
    rw [ev_bd]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun v => observedLength ψ (Pi.single a 1 + v) - observedLength ψ v) =
        fun v => ψ a * (fun _ => (1:ℝ)) v + (fun _ => (0:ℝ)) v := by
      funext v; rw [add, length_single]; ring
    rw [e, ev_linear, zero0, add_zero]
  have h := kill Y closed slowY
  simp only [mom] at h
  have h' : ell b * ev (observedLength ψ) (bd X) = 0 := by
    rw [← net, Finset.mul_sum, ← h]
    exact Finset.sum_congr rfl fun a _ => by ring
  exact (mul_eq_zero.mp h').resolve_left (lengths.1 b).ne'

/-- **A slow chain with ghost mismatches has neutral total mismatch.** If `X` is slow and
`bd X = ∑ (mon q - mon (q + g))` with every `g` killed by `Mᴷ`, any `ψ` killing the slow moments
vanishes on `∑ g`. -/
theorem ghost_defect_kill (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (b : Fin n) {K : ℕ}
    {ι : Type*} (s : Finset ι) (q g : ι → Fin n → ℤ)
    (killed : ∀ j ∈ s, (sigma.mat^K) *ᵥ g j = 0) {X : Fin n → Lau n}
    (defect : bd X = ∑ j ∈ s, (mon (q j) - mon (q j + g j))) (slow : Slow sigma ell X)
    (ψ : Fin n → ℝ) (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    observedLength ψ (∑ j ∈ s, g j) = 0 := by
  classical
  have dead : mu sigma K (bd X) = 0 := by
    rw [defect, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_sub, mu_mon, mu_mon, Matrix.mulVec_add, killed j hj, add_zero, sub_self]
  have h := dead_boundary_kill lengths hb b slow dead ψ kill
  have add (u v : Fin n → ℤ) : observedLength ψ (u + v) = observedLength ψ u + observedLength ψ v := by
    simp [observedLength, mul_add, Finset.sum_add_distrib]
  have sum : observedLength ψ (∑ j ∈ s, g j) = ∑ j ∈ s, observedLength ψ (g j) := by
    simp only [observedLength, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [defect, ev_sum] at h
  simp only [ev_sub, ev_mon, add, sub_add_cancel_left, Finset.sum_neg_distrib, neg_eq_zero] at h
  rw [sum]
  exact h

/-- **Ghost mismatches of a compared pair of copies are neutral.** The slowness of
`chi L₁ - chi L₂` comes from `slow_comp` exactly as in the loop argument (both `Comp`
comparisons and both `fine` window conditions of a largest family). -/
theorem comp_ghost_kill (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ}
    {S : Finset (Tile n)} (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {M : ℕ} {w₁ w₂ : Fin n → ℤ} {L₁ L₂ : Finset (Tile n)}
    (c₁ : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂) (c₂ : Comp sigma beta ell lo hi S M w₂ w₁ L₂ L₁)
    (f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₂ - (sigma.mat^k) *ᵥ w₁) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (b : Fin n) {K : ℕ} {ι : Type*} (s : Finset ι) (q g : ι → Fin n → ℤ)
    (killed : ∀ j ∈ s, (sigma.mat^K) *ᵥ g j = 0)
    (defect : bd (chi L₁ - chi L₂) = ∑ j ∈ s, (mon (q j) - mon (q j + g j)))
    (ψ : Fin n → ℝ) (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    observedLength ψ (∑ j ∈ s, g j) = 0 :=
  ghost_defect_kill lengths (zero_lt_one.trans expands) b s q g killed defect
    (slow_comp lengths expands F largest c₁ c₂ f₁ f₂) ψ kill

end OpenMoments

section GhostLoops

/-! ## Loops modulo ghosts

Configurations of the two frames `w₁`, `w₂` that agree at `a₀` and `a₁` only modulo `ker Mᴷ`
(`GAgree`). The straddling tiles of the two frames then have the same `K`-descendants, so the
`K`-descendant sets of the two depth-`M` copies compare exactly at depth `M+K` (`ghost_comp`), and
the depth-`M` difference of copies is slow (`ghost_slow`, through `slow_comp` at depth `M+K`). Its
boundary is the second difference of the configuration sums (`bd_copy`). That boundary dies under
`Mᴷ` because a configuration of a family is injective modulo `ker Mᴷ` (`Family.free`,
`ghost_cfg_sum`), so `dead_boundary_kill` makes the second difference neutral
(`ghost_loop_kill`, `ghost_second_difference`). -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {lo hi : ℝ} {S : Finset (Tile n)}

/-- Agreement modulo `ker Mᴷ` at `a`: each row tile of the frame `w₁` over `a` has a row tile of
the frame `w₂` with the same letter and the same image under `Mᴷ`. -/
def GAgree (sigma : Subst n) (ell : Fin n → ℝ) (S : Finset (Tile n)) (M K : ℕ) (w₁ w₂ : Fin n → ℤ)
    (a : ℝ) : Prop :=
  ∀ C : Tile n, lft ell C ≤ a → a < rgt ell C → Row sigma M S w₁ C →
    ∃ C' : Tile n, C'.1 = C.1 ∧ (sigma.mat^K) *ᵥ C'.2 = (sigma.mat^K) *ᵥ C.2 ∧ Row sigma M S w₂ C'

theorem below_ghost {K : ℕ} {B B' C : Tile n} (e₁ : B'.1 = B.1)
    (e₂ : (sigma.mat^K) *ᵥ B'.2 = (sigma.mat^K) *ᵥ B.2) (h : Below sigma K B C) : Below sigma K B' C := by
  obtain ⟨x,p⟩ := B
  obtain ⟨x',p'⟩ := B'
  simp only at e₁ e₂
  subst e₁
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,by simp only [e₂]⟩

theorem ghost_obs (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ} {p p' : Fin n → ℤ}
    (e : (sigma.mat^K) *ᵥ p' = (sigma.mat^K) *ᵥ p) : observedLength ell p' = observedLength ell p := by
  have h₁ := length_pow lengths K p'
  have h₂ := length_pow lengths K p
  rw [e] at h₁
  exact mul_left_cancel₀ (pow_pos hb K).ne' (h₁.symm.trans h₂)

theorem ghost_rgt (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ} {C C' : Tile n}
    (e₁ : C'.1 = C.1) (e₂ : (sigma.mat^K) *ᵥ C'.2 = (sigma.mat^K) *ᵥ C.2) : rgt ell C' = rgt ell C := by
  unfold rgt; rw [ghost_obs lengths hb e₂, e₁]

theorem row_desc {M K : ℕ} {w : Fin n → ℤ} {A Q : Tile n} (hA : Row sigma M S w A) (h : Below sigma K A Q) :
    Row sigma (M+K) S ((sigma.mat^K) *ᵥ w) Q := by
  obtain ⟨P,hP,p⟩ := hA
  exact ⟨P,hP,below_trans p (below_shift w h)⟩

theorem row_split (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {M K : ℕ} {w : Fin n → ℤ} {C : Tile n}
    (h : Row sigma (M+K) S ((sigma.mat^K) *ᵥ w) C) : ∃ B, Row sigma M S w B ∧ Below sigma K B C := by
  obtain ⟨P,hP,p⟩ := h
  obtain ⟨B,b₁,b₂⟩ := below_split lengths hb p
  refine ⟨shift (-w) B,⟨P,hP,by rw [shift_back]; exact b₁⟩,below_unshift w ?_⟩
  rw [shift_back]; exact b₂

theorem desc_window (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {M K : ℕ} {roof a₀ a₁ : ℝ}
    (cap : ∀ a, ell a ≤ roof) {w : Fin n → ℤ}
    (l : beta^M*lo + roof < a₀ + observedLength ell w) (h : a₁ + observedLength ell w < beta^M*hi)
    {A Q : Tile n} (r₀ : a₀ < rgt ell A) (r₁ : rgt ell A ≤ a₁) (b : Below sigma K A Q) :
    beta^(M+K)*lo < lft ell Q + observedLength ell ((sigma.mat^K) *ᵥ w) ∧
      rgt ell Q + observedLength ell ((sigma.mat^K) *ᵥ w) ≤ beta^(M+K)*hi := by
  obtain ⟨i₁,i₂⟩ := below_inside lengths b
  have pK := pow_pos hb K
  have lenA : rgt ell A = lft ell A + ell A.1 := rfl
  have c := cap A.1
  rw [length_pow lengths, pow_add]
  have e₁ : beta^M*lo < lft ell A + observedLength ell w := by linarith
  have e₂ : rgt ell A + observedLength ell w < beta^M*hi := by linarith
  have m₁ := mul_lt_mul_of_pos_left e₁ pK
  have m₂ := mul_lt_mul_of_pos_left e₂ pK
  rw [mul_add] at m₁ m₂
  have x₁ : beta^M * beta^K * lo = beta^K * (beta^M * lo) := by ring
  have x₂ : beta^M * beta^K * hi = beta^K * (beta^M * hi) := by ring
  rw [x₁, x₂]
  constructor <;> linarith

/-- The `K`-descendant sets of two copies whose configurations agree modulo `ker Mᴷ` at both ends
compare exactly at depth `M+K`. -/
theorem ghost_comp (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M K : ℕ} {a₀ a₁ roof : ℝ}
    (cap : ∀ a, ell a ≤ roof) {w₁ w₂ : Fin n → ℤ}
    (l₁ : beta^M*lo + roof < a₀ + observedLength ell w₁) (h₁ : a₁ + observedLength ell w₁ < beta^M*hi)
    (l₂ : beta^M*lo + roof < a₀ + observedLength ell w₂) (h₂ : a₁ + observedLength ell w₂ < beta^M*hi)
    (g₀ : GAgree sigma ell S M K w₁ w₂ a₀) (g₁ : GAgree sigma ell S M K w₂ w₁ a₁) :
    Comp sigma beta ell lo hi S (M+K) ((sigma.mat^K) *ᵥ w₁) ((sigma.mat^K) *ᵥ w₂)
      (D sigma K (copy sigma ell M S w₁ a₀ a₁)) (D sigma K (copy sigma ell M S w₂ a₀ a₁)) := by
  have pK := pow_pos hb K
  have anc (Q : Tile n) (hQ : Q ∈ D sigma K (copy sigma ell M S w₁ a₀ a₁)) :
      ∃ A, Row sigma M S w₁ A ∧ a₀ < rgt ell A ∧ rgt ell A ≤ a₁ ∧ Below sigma K A Q := by
    obtain ⟨A,hA,b⟩ := mem_D.mp hQ
    obtain ⟨r,c₁,c₂⟩ := mem_copy.mp hA
    exact ⟨A,r,c₁,c₂,b⟩
  refine ⟨fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_,?_⟩
  · obtain ⟨A,r,_,_,b⟩ := anc Q hQ; exact row_desc r b
  · obtain ⟨A,_,c₁,c₂,b⟩ := anc Q hQ; exact (desc_window lengths hb cap l₁ h₁ c₁ c₂ b).1
  · obtain ⟨A,_,c₁,c₂,b⟩ := anc Q hQ; exact (desc_window lengths hb cap l₁ h₁ c₁ c₂ b).2
  · obtain ⟨A,_,c₁,c₂,b⟩ := anc Q hQ; exact (desc_window lengths hb cap l₂ h₂ c₁ c₂ b).1
  · obtain ⟨A,_,c₁,c₂,b⟩ := anc Q hQ; exact (desc_window lengths hb cap l₂ h₂ c₁ c₂ b).2
  · intro Q hQ no C hC t c₁ c₂ q₁ q₂
    obtain ⟨A,rA,r₀,r₁,bA⟩ := anc Q hQ
    obtain ⟨i₁,i₂⟩ := below_inside lengths bA
    have start : a₀ < lft ell A := by
      by_contra! ge
      obtain ⟨A',e₁,e₂,rA'⟩ := g₀ A ge r₀ rA
      apply no
      refine mem_D.mpr ⟨A',mem_copy.mpr ⟨rA',?_,?_⟩,below_ghost e₁ e₂ bA⟩
      · rw [ghost_rgt lengths hb e₁ e₂]; exact r₀
      · rw [ghost_rgt lengths hb e₁ e₂]; exact r₁
    obtain ⟨B,rB,bB⟩ := row_split lengths hb hC
    obtain ⟨j₁,j₂⟩ := below_inside lengths bB
    have up : beta^K * a₀ < beta^K * rgt ell B := by
      have := mul_lt_mul_of_pos_left start pK
      linarith
    have rB₀ : a₀ < rgt ell B := lt_of_mul_lt_mul_left up pK.le
    by_cases inside : rgt ell B ≤ a₁
    · exact Or.inl (mem_D.mpr ⟨B,mem_copy.mpr ⟨rB,rB₀,inside⟩,bB⟩)
    · rw [not_le] at inside
      have dn : beta^K * lft ell B < beta^K * a₁ := by
        have := mul_le_mul_of_nonneg_left r₁ pK.le
        linarith
      have lB : lft ell B ≤ a₁ := (lt_of_mul_lt_mul_left dn pK.le).le
      obtain ⟨B',e₁,e₂,rB'⟩ := g₁ B lB inside rB
      have bB' := below_ghost e₁ e₂ bB
      refine Or.inr ⟨row_desc rB' bB',fun e => ?_⟩
      rw [e] at bB'
      have ne : A ≠ B' := fun h => by
        rw [h, ghost_rgt lengths hb e₁ e₂] at r₁
        linarith
      have c := cap A.1
      have lenA : rgt ell A = lft ell A + ell A.1 := rfl
      exact clash lengths hb F rA rB' ne bA bB' (by linarith) (by linarith)

theorem infl_chi_copy (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    {w : Fin n → ℤ} (l : beta^M*lo + roof < a₀ + observedLength ell w) (h : a₁ + observedLength ell w < beta^M*hi)
    (k : ℕ) : infl sigma k (chi (copy sigma ell M S w a₀ a₁)) = chi (D sigma k (copy sigma ell M S w a₀ a₁)) := by
  classical
  unfold chi D
  rw [infl_sum, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun Q _ => infl_tl lengths k Q
  · intro Q hQ C hC ne
    rw [Function.onFun, Finset.disjoint_left]
    intro A a b
    obtain ⟨rQ,q₁,q₂⟩ := mem_copy.mp hQ
    have c := cap Q.1
    have lr : rgt ell Q = lft ell Q + ell Q.1 := rfl
    exact clash lengths hb F rQ (mem_copy.mp hC).1 ne ((mem_desc _ _ _).mp a) ((mem_desc _ _ _).mp b)
      (by linarith) (by linarith)

/-- **A difference of copies agreeing modulo `ker Mᴷ` at both ends is slow**: its `K`-th
inflation is the difference of the descendant sets, which compare exactly at depth `M+K`. -/
theorem ghost_slow (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {M K : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof) {w₁ w₂ : Fin n → ℤ}
    (l₁ : beta^M*lo + roof < a₀ + observedLength ell w₁) (h₁ : a₁ + observedLength ell w₁ < beta^M*hi)
    (l₂ : beta^M*lo + roof < a₀ + observedLength ell w₂) (h₂ : a₁ + observedLength ell w₂ < beta^M*hi)
    (g₀ : GAgree sigma ell S M K w₁ w₂ a₀) (g₀' : GAgree sigma ell S M K w₂ w₁ a₀)
    (g₁ : GAgree sigma ell S M K w₁ w₂ a₁) (g₁' : GAgree sigma ell S M K w₂ w₁ a₁)
    (f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₂ - (sigma.mat^k) *ᵥ w₁) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U) :
    Slow sigma ell (chi (copy sigma ell M S w₁ a₀ a₁) - chi (copy sigma ell M S w₂ a₀ a₁)) := by
  have hb := zero_lt_one.trans expands
  have deep (w w' : Fin n → ℤ) (k : ℕ) : (sigma.mat^k) *ᵥ ((sigma.mat^K) *ᵥ w) - (sigma.mat^k) *ᵥ ((sigma.mat^K) *ᵥ w') =
      (sigma.mat^(K+k)) *ᵥ w - (sigma.mat^(K+k)) *ᵥ w' := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, add_comm k K]
  have dep (k : ℕ) : M + K + k = M + (K + k) := by omega
  apply Slow.of_infl lengths hb K
  rw [infl_sub, infl_chi_copy lengths hb F cap l₁ h₁, infl_chi_copy lengths hb F cap l₂ h₂]
  refine slow_comp lengths expands F largest (U := U) (ghost_comp lengths hb F cap l₁ h₁ l₂ h₂ g₀ g₁')
    (ghost_comp lengths hb F cap l₂ h₂ l₁ h₁ g₀' g₁) ?_ ?_
  · intro k T₂ C r rC c₁ c₂
    rw [deep, dep] at r
    rw [dep] at rC
    exact f₁ (K+k) T₂ C r rC c₁ c₂
  · intro k T₂ C r rC c₁ c₂
    rw [deep, dep] at r
    rw [dep] at rC
    exact f₂ (K+k) T₂ C r rC c₁ c₂

/-- The boundary of a copy telescopes to its end configurations. -/
theorem bd_copy (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (le : a₀ ≤ a₁) {w : Fin n → ℤ}
    (l : beta^M*lo + roof < a₀ + observedLength ell w) (h : a₁ + observedLength ell w < beta^M*hi) :
    bd (chi (copy sigma ell M S w a₀ a₁)) =
      ∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell w), mon (Q.2 - w) -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell w), mon (Q.2 - w) := by
  classical
  rw [bd_chi, sum_copy]
  have e : ∀ Q ∈ seg sigma ell M S (a₀ + observedLength ell w) (a₁ + observedLength ell w),
      mon ((shift (-w) Q).2 + Pi.single (shift (-w) Q).1 1) - mon (shift (-w) Q).2 =
        (fun E => mon (E - w)) (Q.2 + Pi.single Q.1 1) - (fun E => mon (E - w)) Q.2 := by
    intro Q _
    simp only [shift]
    rw [← sub_eq_add_neg, sub_add_eq_add_sub]
  rw [Finset.sum_congr rfl e]
  exact seg_tel lengths expands F cap roof0 (by linarith) l h (fun E => mon (E - w))

/-- **Configurations agreeing modulo `ker Mᴷ` have the same `Mᴷ`-image sums.** A configuration of
a family is injective modulo `ker Mᴷ`: two of its tiles with the same letter and the same
`Mᴷ`-image would have a common descendant, which `Family.free` forbids. -/
theorem ghost_cfg_sum (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M K : ℕ} {a roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) {w₁ w₂ : Fin n → ℤ}
    (l₁ : beta^M*lo + roof < a + observedLength ell w₁) (h₁ : a + observedLength ell w₁ < beta^M*hi)
    (l₂ : beta^M*lo + roof < a + observedLength ell w₂) (h₂ : a + observedLength ell w₂ < beta^M*hi)
    (g : GAgree sigma ell S M K w₁ w₂ a) (g' : GAgree sigma ell S M K w₂ w₁ a)
    {G : Type*} [AddCommMonoid G] (f : (Fin n → ℤ) → G) :
    ∑ Q ∈ cfg sigma ell S M (a + observedLength ell w₁), f ((sigma.mat^K) *ᵥ (Q.2 - w₁)) =
      ∑ Q ∈ cfg sigma ell S M (a + observedLength ell w₂), f ((sigma.mat^K) *ᵥ (Q.2 - w₂)) := by
  classical
  have pK := pow_pos hb K
  have ng (w : Fin n → ℤ) : observedLength ell (-w) = -observedLength ell w := by
    simp [observedLength]
  let κ (w : Fin n → ℤ) (Q : Tile n) : Fin n × (Fin n → ℤ) := (Q.1, (sigma.mat^K) *ᵥ (Q.2 - w))
  have sub (w w' : Fin n → ℤ)
      (l : beta^M*lo + roof < a + observedLength ell w) (h : a + observedLength ell w < beta^M*hi)
      (l' : beta^M*lo + roof < a + observedLength ell w') (h' : a + observedLength ell w' < beta^M*hi)
      (g : GAgree sigma ell S M K w w' a) :
      (cfg sigma ell S M (a + observedLength ell w)).image (κ w) ⊆
        (cfg sigma ell S M (a + observedLength ell w')).image (κ w') := by
    intro y hy
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨P,hP,bR,r₁,r₂⟩ := (mem_cfg lengths hb F (by linarith) h R).mp hR
    obtain ⟨C',e₁,e₂,P',hP',bC'⟩ := g (shift (-w) R) (by rw [lft_shift, ng]; linarith)
      (by rw [rgt_shift, ng]; linarith) ⟨P,hP,by rw [shift_back]; exact bR⟩
    refine Finset.mem_image.mpr ⟨shift w' C',(mem_cfg lengths hb F (by linarith) h' _).mpr ⟨P',hP',bC',?_,?_⟩,?_⟩
    · rw [lft_shift]
      have : lft ell C' = lft ell (shift (-w) R) := ghost_obs lengths hb e₂
      rw [this, lft_shift, ng]; linarith
    · rw [rgt_shift, ghost_rgt lengths hb e₁ e₂, rgt_shift, ng]; linarith
    · simp only [κ, shift] at e₁ e₂ ⊢
      rw [add_sub_cancel_right, e₂, e₁, sub_eq_add_neg]
  have inj (w : Fin n → ℤ)
      (l : beta^M*lo + roof < a + observedLength ell w) (h : a + observedLength ell w < beta^M*hi) :
      Set.InjOn (κ w) (cfg sigma ell S M (a + observedLength ell w)) := by
    intro R hR R' hR' e
    simp only [κ, Prod.mk.injEq] at e
    obtain ⟨e₁,e₂⟩ := e
    have e₃ : (sigma.mat^K) *ᵥ R'.2 = (sigma.mat^K) *ᵥ R.2 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_left_inj] at e₂; exact e₂.symm
    obtain ⟨P,hP,bR,r₁,r₂⟩ := (mem_cfg lengths hb F (by linarith) h R).mp (Finset.mem_coe.mp hR)
    obtain ⟨P',hP',bR',r₁',r₂'⟩ := (mem_cfg lengths hb F (by linarith) h R').mp (Finset.mem_coe.mp hR')
    by_cases pp : P = P'
    · subst pp
      exact below_unique lengths bR bR' r₁ r₂ r₁' r₂'
    · exfalso
      obtain ⟨y,hy⟩ := first_below lengths hb K R
      have hy' := below_ghost e₁.symm e₃ hy
      have c := cap R.1
      have lenR : rgt ell R = lft ell R + ell R.1 := rfl
      have L : lft ell (y, (sigma.mat^K) *ᵥ R.2) = beta^K * lft ell R := length_pow lengths K R.2
      have x₁ : beta^(M+K) * lo = beta^K * (beta^M * lo) := by rw [pow_add]; ring
      have x₂ : beta^(M+K) * hi = beta^K * (beta^M * hi) := by rw [pow_add]; ring
      have m₁ : beta^K * (beta^M * lo) < beta^K * lft ell R := mul_lt_mul_of_pos_left (by linarith) pK
      have m₂ : beta^K * lft ell R < beta^K * (beta^M * hi) := mul_lt_mul_of_pos_left (by linarith) pK
      exact F.free P hP P' hP' pp (M+K) _ _ (below_trans bR hy) (below_trans bR' hy')
        (by rw [L, x₁]; exact m₁) (by rw [L, x₂]; exact m₂) rfl rfl
  have e₁ := Finset.sum_image (f := fun y : Fin n × (Fin n → ℤ) => f y.2) (inj w₁ l₁ h₁)
  have e₂ := Finset.sum_image (f := fun y : Fin n × (Fin n → ℤ) => f y.2) (inj w₂ l₂ h₂)
  have same : (cfg sigma ell S M (a + observedLength ell w₁)).image (κ w₁) =
      (cfg sigma ell S M (a + observedLength ell w₂)).image (κ w₂) :=
    Finset.Subset.antisymm (sub w₁ w₂ l₁ h₁ l₂ h₂ g) (sub w₂ w₁ l₂ h₂ l₁ h₁ g')
  rw [same] at e₁
  exact e₁.symm.trans e₂

/-- **The second difference of a loop modulo ghosts is neutral.** For copies in the frames
`w₁`, `w₂` whose configurations agree modulo `ker Mᴷ` at `a₀` and `a₁`, every `ψ` killing the
slow moments takes the same value on the end-to-end change of the two configuration sums. -/
theorem ghost_loop_kill (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {M K : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof) (roof0 : 0 ≤ roof)
    (le : a₀ ≤ a₁) {w₁ w₂ : Fin n → ℤ}
    (l₁ : beta^M*lo + roof < a₀ + observedLength ell w₁) (h₁ : a₁ + observedLength ell w₁ < beta^M*hi)
    (l₂ : beta^M*lo + roof < a₀ + observedLength ell w₂) (h₂ : a₁ + observedLength ell w₂ < beta^M*hi)
    (g₀ : GAgree sigma ell S M K w₁ w₂ a₀) (g₀' : GAgree sigma ell S M K w₂ w₁ a₀)
    (g₁ : GAgree sigma ell S M K w₁ w₂ a₁) (g₁' : GAgree sigma ell S M K w₂ w₁ a₁)
    (f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₂ - (sigma.mat^k) *ᵥ w₁) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (b : Fin n) (ψ : Fin n → ℝ) (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell w₁), observedLength ψ (Q.2 - w₁) -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell w₁), observedLength ψ (Q.2 - w₁) =
      ∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell w₂), observedLength ψ (Q.2 - w₂) -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell w₂), observedLength ψ (Q.2 - w₂) := by
  have hb := zero_lt_one.trans expands
  have slow := ghost_slow lengths expands F largest (U := U) cap l₁ h₁ l₂ h₂ g₀ g₀' g₁ g₁' f₁ f₂
  have bX : bd (chi (copy sigma ell M S w₁ a₀ a₁) - chi (copy sigma ell M S w₂ a₀ a₁)) =
      (∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell w₁), mon (Q.2 - w₁) -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell w₁), mon (Q.2 - w₁)) -
      (∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell w₂), mon (Q.2 - w₂) -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell w₂), mon (Q.2 - w₂)) := by
    rw [bd_sub, bd_copy lengths expands F cap roof0 le l₁ h₁, bd_copy lengths expands F cap roof0 le l₂ h₂]
  have dead : mu sigma K (bd (chi (copy sigma ell M S w₁ a₀ a₁) - chi (copy sigma ell M S w₂ a₀ a₁))) = 0 := by
    rw [bX]
    simp only [map_sub, map_sum, mu_mon]
    rw [ghost_cfg_sum lengths hb F cap roof0 (a := a₁) (by linarith) h₁ (by linarith) h₂ g₁ g₁' mon,
      ghost_cfg_sum lengths hb F cap roof0 (a := a₀) l₁ (by linarith) l₂ (by linarith) g₀ g₀' mon]
    exact sub_self _
  have h := dead_boundary_kill lengths hb b slow dead ψ kill
  rw [bX] at h
  simp only [ev_sub, ev_sum, ev_mon] at h
  linarith

/-- **Every loop modulo ghosts of a largest family is ghost-balanced against `ψ`**: with the
frames `0` and `v`, the change of the configuration sum `Σ(t) = ∑_{Q ∈ cfg t} Q.2` from `a₀` to
`a₁` has the same `ψ`-value as its change from `a₀ + ℓ v` to `a₁ + ℓ v`. -/
theorem ghost_second_difference (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {M K : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof) (roof0 : 0 ≤ roof)
    (le : a₀ ≤ a₁) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (low : beta^M*lo + roof < a₀) (high : a₁ + observedLength ell v < beta^M*hi)
    (g₀ : GAgree sigma ell S M K 0 v a₀) (g₀' : GAgree sigma ell S M K v 0 a₀)
    (g₁ : GAgree sigma ell S M K 0 v a₁) (g₁' : GAgree sigma ell S M K v 0 a₁)
    (f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ 0 - (sigma.mat^k) *ᵥ v) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ v - (sigma.mat^k) *ᵥ 0) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (b : Fin n) (ψ : Fin n → ℝ) (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    observedLength ψ (∑ Q ∈ cfg sigma ell S M (a₁ + observedLength ell v), Q.2 -
        ∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell v), Q.2) =
      observedLength ψ (∑ Q ∈ cfg sigma ell S M a₁, Q.2 - ∑ Q ∈ cfg sigma ell S M a₀, Q.2) := by
  classical
  have hb := zero_lt_one.trans expands
  have z := obs_zero ell (n := n)
  have h := ghost_loop_kill lengths expands F largest (U := U) cap roof0 le (w₁ := 0) (w₂ := v)
    (by rw [z]; linarith) (by rw [z]; linarith) (by linarith) high g₀ g₀' g₁ g₁' f₁ f₂ b ψ kill
  have card (t : ℝ) (t₁ : beta^M*lo ≤ t) (t₂ : t < beta^M*hi) :
      (cfg sigma ell S M t).card = S.card := cfg_card lengths expands (fun _ => rfl) F t₁ t₂
  have sumψ (s : Finset (Tile n)) : observedLength ψ (∑ Q ∈ s, Q.2) = ∑ Q ∈ s, observedLength ψ Q.2 := by
    simp only [observedLength, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have shiftψ (s : Finset (Tile n)) : ∑ Q ∈ s, observedLength ψ (Q.2 - v) =
      ∑ Q ∈ s, observedLength ψ Q.2 - s.card * observedLength ψ v := by
    simp only [length_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [z, add_zero, add_zero] at h
  simp only [sub_zero] at h
  rw [shiftψ, shiftψ, card _ (by linarith) (by linarith), card _ (by linarith) (by linarith)] at h
  rw [length_sub, length_sub, sumψ, sumψ, sumψ, sumψ]
  linarith

end GhostLoops

section IntegerSplit

/-! ## The split case with an integer Perron root (`deg q = 1`)

With `β = z ∈ ℤ`, `My - zy` is a ghost, so every `Mⁿ`-image is a `z`-eigenvector
(`image_eigen`), and the functionals `u_y e_x* - u_x e_y*` vanish on the orbit of `u = Mⁿ e_c`,
so all `Mⁿ`-images are proportional to `u` (`rank_one_image`, through `orbit_kills_perron`). For
the shortest letter `c`, the Perron part `E` of `e_c` (from `PerronSplit`) is a nonnegative
multiple of `u` with `ℓ(E) = ℓ_c = ∑_b E_b ℓ_b ≥ (∑_b E_b) ℓ_c`, so `E` is a unit vector `e_j`
and every `Mⁿ`-image lives on the letter `j` (`single_letter_image`). Two words whose
abelianizations differ by a ghost then have the same `n`-th image `j^m`, and
`no_real_trap_of_coincident_words` excludes the trap (`no_real_trap_of_integer_root`). -/

open Matrix Subst Polynomial

variable {n : ℕ}

theorem obs_zsmul (φ : Fin n → ℝ) (m : ℤ) (E : Fin n → ℤ) :
    observedLength φ (m • E) = (m : ℝ) * observedLength φ E := by
  simp only [observedLength, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem obs_minor (x y : Fin n) (a b : ℝ) (E : Fin n → ℤ) :
    observedLength (fun c => a * (if c = x then 1 else 0) - b * (if c = y then 1 else 0)) E =
      a * (E x : ℝ) - b * (E y : ℝ) := by
  simp only [observedLength, sub_mul, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mat_pow_nonneg (sigma : Subst n) (k : ℕ) (a b : Fin n) : 0 ≤ (sigma.mat^k) a b := by
  induction k generalizing a b with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (by simp [Subst.mat])

/-- **With an integer Perron root every `Mⁿ`-image is an eigenvector.** -/
theorem image_eigen {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (z : ℤ) (hz : beta = z) (y : Fin n → ℤ) :
    sigma.mat *ᵥ ((sigma.mat^n) *ᵥ y) = z • ((sigma.mat^n) *ᵥ y) := by
  have one := length_pow lengths 1 y
  rw [pow_one, pow_one] at one
  have g := nil (sigma.mat *ᵥ y - z • y) (by
    rw [length_sub, one, obs_zsmul, hz, sub_self])
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at g
  rw [Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec]
  exact g

theorem pow_image {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (z : ℤ) (hz : beta = z) (y : Fin n → ℤ) (i : ℕ) :
    (sigma.mat^i) *ᵥ ((sigma.mat^n) *ᵥ y) = z^i • ((sigma.mat^n) *ᵥ y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, image_eigen nil lengths z hz y,
      smul_smul, pow_succ]

/-- **With an integer Perron root the `Mⁿ`-images span one line**: all `2 × 2` minors of
`[u | Mⁿ D]` vanish for `u = Mⁿ u₀` of positive length. -/
theorem rank_one_image {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (z : ℤ) (hz : beta = z) (u₀ : Fin n → ℤ) (pos : 0 < observedLength ell ((sigma.mat^n) *ᵥ u₀))
    (D : Fin n → ℤ) (x y : Fin n) :
    ((sigma.mat^n) *ᵥ u₀) y * ((sigma.mat^n) *ᵥ D) x = ((sigma.mat^n) *ᵥ u₀) x * ((sigma.mat^n) *ᵥ D) y := by
  set u := (sigma.mat^n) *ᵥ u₀ with hu
  let φ : Fin n → ℝ := fun c => (u y : ℝ) * (if c = x then 1 else 0) - (u x : ℝ) * (if c = y then 1 else 0)
  have h := orbit_kills_perron pisot lengths φ u pos (fun i => by
    rw [hu, pow_image (ghosts_die pisot lengths) lengths z hz u₀ i, obs_zsmul, obs_minor]; ring) D
  rw [obs_minor] at h
  exact_mod_cast sub_eq_zero.mp h

/-- **A split substitution with an integer Perron root has all `Mⁿ`-images on one letter.** -/
theorem single_letter_image {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) (z : ℤ) (hz : beta = z) (letter : Fin n) :
    ∃ j : Fin n, ∀ (D : Fin n → ℤ) (x : Fin n), x ≠ j → ((sigma.mat^n) *ᵥ D) x = 0 := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ ell ⟨letter, Finset.mem_univ _⟩
  set u := (sigma.mat^n) *ᵥ Pi.single c 1 with hu
  have ℓu : observedLength ell u = beta^n * ell c := by rw [hu, length_pow lengths, length_single]
  have pos : 0 < observedLength ell u := by rw [ℓu]; exact mul_pos (pow_pos hb n) (lengths.1 c)
  have minor := rank_one_image pisot lengths z hz (Pi.single c 1) pos
  have unn (x : Fin n) : 0 ≤ u x := by
    have e : u x = (sigma.mat^n) x c := by simp [hu, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e]; exact mat_pow_nonneg sigma n x c
  obtain ⟨E, G, hD, hG, N, w, hN, hE⟩ := split (Pi.single c 1)
  have ℓG : observedLength ell G = 0 := by
    have h := length_pow lengths n G
    rw [hG, obs_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hb n).ne'
  have ℓE : observedLength ell E = ell c := by
    have h := congrArg (observedLength ell) hD
    rw [length_add, ℓG, add_zero, length_single] at h
    exact h.symm
  have minorE (x y : Fin n) : u y * E x = u x * E y := by
    have h := minor w x y
    rw [← hE] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have h' : N * (u y * E x) = N * (u x * E y) := by linarith [h]
    exact mul_left_cancel₀ hN h'
  have formula (x : Fin n) : (E x : ℝ) * observedLength ell u = (u x : ℝ) * observedLength ell E := by
    simp only [observedLength, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : ((u y * E x : ℤ) : ℝ) = ((u x * E y : ℤ) : ℝ) := by rw [minorE]
    push_cast at h
    linear_combination ell y * h
  have Enn (x : Fin n) : 0 ≤ E x := by
    have h := formula x
    have : (0 : ℝ) ≤ (E x : ℝ) * observedLength ell u := by
      rw [h, ℓE]; exact mul_nonneg (by exact_mod_cast unn x) (lengths.1 c).le
    exact_mod_cast nonneg_of_mul_nonneg_left this pos
  have total : (∑ b, (E b : ℝ)) ≤ 1 := by
    have h : ell c = ∑ b, ell b * (E b : ℝ) := by rw [← ℓE]; rfl
    have h' : (∑ b, (E b : ℝ)) * ell c ≤ ell c := by
      rw [Finset.sum_mul]
      calc ∑ b, (E b : ℝ) * ell c ≤ ∑ b, ell b * (E b : ℝ) :=
            Finset.sum_le_sum fun b _ => by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hc b (Finset.mem_univ _)) (by exact_mod_cast Enn b)
        _ = ell c := h.symm
    have := lengths.1 c
    exact le_of_mul_le_mul_right (by linear_combination h') this
  obtain ⟨j, hj⟩ : ∃ j, E j ≠ 0 := by
    by_contra! all
    have : E = 0 := funext all
    rw [this, obs_zero] at ℓE
    exact (lengths.1 c).ne' ℓE.symm
  have Ej : 1 ≤ E j := lt_of_le_of_ne (Enn j) (Ne.symm hj)
  have off (x : Fin n) (hx : x ≠ j) : E x = 0 := by
    have pair : (E j : ℝ) + E x ≤ ∑ b, (E b : ℝ) := by
      rw [← Finset.sum_pair (f := fun b => (E b : ℝ)) (Ne.symm hx)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun b _ _ => by exact_mod_cast Enn b
    have : (1 : ℝ) ≤ E j := by exact_mod_cast Ej
    have : (E x : ℝ) ≤ 0 := by linarith
    exact le_antisymm (by exact_mod_cast this) (Enn x)
  have uoff (x : Fin n) (hx : x ≠ j) : u x = 0 := by
    have h := formula x
    rw [off x hx, Int.cast_zero, zero_mul, ℓE] at h
    exact_mod_cast (mul_eq_zero.mp h.symm).resolve_right (lengths.1 c).ne'
  have uj : u j ≠ 0 := by
    intro h0
    have : u = 0 := funext fun x => by
      by_cases hx : x = j
      · rw [hx]; exact h0
      · exact uoff x hx
    rw [this, obs_zero] at pos
    exact lt_irrefl _ pos
  refine ⟨j, fun D x hx => ?_⟩
  have h := minor D x j
  rw [← hu] at h
  rw [uoff x hx, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left uj

/-- Every nonnegative letter count is the abelianization of a word. -/
theorem exists_word (f : Fin n → ℕ) : ∃ u : List (Fin n), ∀ x, ab u x = f x := by
  classical
  have rep (m : ℕ) (a : Fin n) : ab (List.replicate m a) = m • Pi.single a 1 := by
    induction m with
    | zero => simp [ab_nil]
    | succ m ih => rw [List.replicate_succ, ab_cons, ih, succ_nsmul, add_comm]
  have ind (s : Finset (Fin n)) : ∃ u : List (Fin n), ab u = ∑ a ∈ s, f a • Pi.single a 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [ab_nil]⟩
    | insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨List.replicate (f a) a ++ u, by rw [ab_append, rep, hu, Finset.sum_insert ha]⟩
  obtain ⟨u, hu⟩ := ind Finset.univ
  refine ⟨u, fun x => ?_⟩
  rw [hu, Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro b _ ne; simp [Pi.single_apply, Ne.symm ne]
  · simp

/-- Two words on one letter with the same count are equal. -/
theorem word_of_support {j : Fin n} {W W' : List (Fin n)} (s : ∀ x, x ≠ j → ab W x = 0)
    (s' : ∀ x, x ≠ j → ab W' x = 0) (e : ab W j = ab W' j) : W = W' := by
  have mem (V : List (Fin n)) (h : ∀ x, x ≠ j → ab V x = 0) : ∀ b ∈ V, b = j := by
    intro b hb
    by_contra ne
    have := h b ne
    simp only [ab, Nat.cast_eq_zero, List.count_eq_zero] at this
    exact this hb
  have len (V : List (Fin n)) (h : ∀ x, x ≠ j → ab V x = 0) : ab V j = V.length := by
    simp only [ab]
    exact_mod_cast List.count_eq_length.mpr fun b hb => (mem V h b hb).symm
  have L : W.length = W'.length := by
    have := (len W s).symm.trans (e.trans (len W' s'))
    exact_mod_cast this
  rw [List.eq_replicate_iff.mpr ⟨rfl, mem W s⟩, List.eq_replicate_iff.mpr ⟨rfl, mem W' s'⟩, L]

/-- **No real trap for a split substitution with an integer Perron root.** -/
theorem no_real_trap_of_integer_root {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) (z : ℤ) (hz : beta = z)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  obtain ⟨j, hj⟩ := single_letter_image pisot lengths split z hz 0
  refine no_real_trap_of_coincident_words pisot lengths (fun G hG => ?_) trap o ho real
  obtain ⟨u, hu⟩ := exists_word (fun x => (G x).toNat)
  obtain ⟨w, hw⟩ := exists_word (fun x => (-G x).toNat)
  have abG : ab u - ab w = G := by
    funext x
    rw [Pi.sub_apply, hu, hw]
    exact Int.toNat_sub_toNat_neg (G x)
  refine ⟨1, 0, p+1, u, w, one_ne_zero, ?_, by rw [abG, one_smul, Matrix.mulVec_zero, sub_zero]⟩
  apply word_of_support (j := j)
  · intro x hx; rw [ab_flatMap_iter]; exact hj _ x hx
  · intro x hx; rw [ab_flatMap_iter]; exact hj _ x hx
  · rw [ab_flatMap_iter, ab_flatMap_iter]
    have : (sigma.mat^(p+1)) *ᵥ ab u = (sigma.mat^(p+1)) *ᵥ ab w := by
      rw [← sub_eq_zero, ← Matrix.mulVec_sub, abG, hG]
    rw [this]

/-- A Pisot factor of degree one has an integer root. -/
theorem integer_root_of_degree_one {q : ℤ[X]} {beta : ℝ} (hqP : IsPisotPoly q beta)
    (hdeg : q.natDegree = 1) : ∃ z : ℤ, beta = z := by
  have hq := hqP.1.eq_X_add_C hdeg
  have ne : q.map (Int.castRingHom ℂ) ≠ 0 := (hqP.1.map (Int.castRingHom ℂ)).ne_zero
  have root : IsRoot (q.map (Int.castRingHom ℂ)) (beta : ℂ) := by
    have := hqP.2.2.1
    exact (rootMultiplicity_pos ne).mp (by omega)
  rw [hq, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] at root
  simp only [IsRoot, eval_add, eval_X, eval_C, eq_intCast] at root
  refine ⟨-q.coeff 0, ?_⟩
  have : ((beta : ℂ)) = ((-q.coeff 0 : ℤ) : ℂ) := by push_cast; linear_combination root
  exact_mod_cast this

/-- **No real trap in the split case with `deg q = 1`.** -/
theorem no_real_trap_split_degree_one {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) {k : ℕ} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X^k * q)
    (hqP : IsPisotPoly q beta) (hdeg : q.natDegree = 1)
    {T : Finset (Overlap (p+1))} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap (p+1)) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  obtain ⟨z, hz⟩ := integer_root_of_degree_one hqP hdeg
  exact no_real_trap_of_integer_root pisot lengths split z hz trap o ho real

end IntegerSplit

section SplitChain

/-! ## The split chain

`no_real_trap_split_chain` (section `SplitChainProof`) is the one split no-trap chain: `det ≠ 0` goes through
`no_real_trap_all`; `det = 0` with `deg q = 1` is `no_real_trap_split_degree_one`; `det = 0` with
`deg q ≥ 2` reduces through `trap_neutral_charge` to excluding a nonzero neutral charge that kills
the slow moments (`higher`). `higher` receives the split as an integer idempotent (`SplitData`), one
loop data object `L` (one largest family, one loop translation `v = ab u ≥ 0`) with the charges
of `ψ` on it (`charge_along_loops`), at least two sheets in `L.S` (`trap_two_sheets`), and for `k = 1`
the exact loop sums on the same `L` (`loop_sums_of_k_eq_one`) and the ghost projection as the
outer product `1 - P = G₀ ψZᵀ` with `ψ = c ψZ` (`split_outer_of_k_eq_one`), and the explicit trap chain
`Z` (closed, not slow) whose `inflⁿ Z` has its moment killed by every killing functional
(`trap_chain`, `infl_moment_killed`).

The tools for that last case:
- `split_charge_ghost` / `split_ghost_charge_ne`: PerronSplit makes a charge vanishing on the
  Perron part take all its values on ghosts.
- `seg_charge`: the jumps of `ψ(Σ(t))`, summed over a segment of a largest family, telescope.
- `row_charge`: a neutral charge of a deep row tile is the charge of its prefix in its parent's
  image. -/

open Matrix Subst Polynomial

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {lo hi : ℝ} {S : Finset (Tile n)}

/-- **PerronSplit as a charge statement.** A functional vanishing on the Perron part takes on
ghosts every value it takes on `ℤⁿ`. -/
theorem split_charge_ghost (split : PerronSplit sigma) (ψ : Fin n → ℝ)
    (perron : ∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0) (D : Fin n → ℤ) :
    ∃ G : Fin n → ℤ, (sigma.mat^n) *ᵥ G = 0 ∧ observedLength ψ G = observedLength ψ D := by
  obtain ⟨E, G, hD, hG, N, w, hN, hE⟩ := split D
  refine ⟨G, hG, ?_⟩
  have h := perron w
  rw [← hE, obs_zsmul] at h
  have hE0 : observedLength ψ E = 0 := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hN)
  rw [hD, length_add, hE0, zero_add]

/-- A nonzero charge of a split substitution vanishing on the Perron part is nonzero on a ghost. -/
theorem split_ghost_charge_ne (split : PerronSplit sigma) (ψ : Fin n → ℝ) (ne : ψ ≠ 0)
    (perron : ∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0) :
    ∃ G : Fin n → ℤ, (sigma.mat^n) *ᵥ G = 0 ∧ observedLength ψ G ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨G, hG, e⟩ := split_charge_ghost split ψ perron (Pi.single a 1)
  exact ⟨G, hG, by rw [e, length_single]; exact ha⟩

/-- **The charge jumps telescope**: the letter charges of the tiles of a largest family ending in
`(x, y]` add up to the change of `ψ(Σ(t))`, `Σ(t) = ∑_{Q ∈ cfg t} Q.2`. -/
theorem seg_charge (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {x y roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (xy : x ≤ y) (low : beta^M*lo + roof < x) (high : y < beta^M*hi) (ψ : Fin n → ℝ) :
    ∑ Q ∈ seg sigma ell M S x y, ψ Q.1 =
      ∑ Q ∈ cfg sigma ell S M y, observedLength ψ Q.2 - ∑ Q ∈ cfg sigma ell S M x, observedLength ψ Q.2 := by
  rw [← seg_tel lengths expands F cap roof0 xy low high (observedLength ψ)]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [length_add, length_single]; ring

/-- **Local form of a neutral charge**: a row tile one level below `B` carries the charge of its
prefix in `σ(B.1)`. -/
theorem row_charge (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {ψ : Fin n → ℝ}
    (neutral : ∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0) {M : ℕ} {P A : Tile n}
    (h : Below sigma (M+1) P A) :
    ∃ (B : Tile n) (i : ℕ) (hi : i < (sigma.iter 1 B.1).length), Below sigma M P B ∧
      A = ((sigma.iter 1 B.1)[i], (sigma.mat^1) *ᵥ B.2 + cut (sigma.iter 1 B.1) i) ∧
      observedLength ψ A.2 = observedLength ψ (cut (sigma.iter 1 B.1) i) := by
  obtain ⟨B, b₁, b₂⟩ := below_split lengths hb h
  obtain ⟨i, hi, e⟩ := b₂
  refine ⟨B, i, hi, b₁, e, ?_⟩
  rw [e, length_add, pow_one, neutral_image ψ neutral, zero_add]

end SplitChain

section SplitCharges

/-! ## The integral content of PerronSplit

`perron_ghost_zero`: `L_P ∩ L₀ = 0`. `integral_neutral_charge`: for `det = 0` and a split lattice
there is an integral `ψ` with `ψ M = 0` and a ghost `G` with `ψ(G) = 1`, so `ψ(L₀) = ℤ` (in
Thue–Morse the primitive neutral charge has `ψ(L₀) = 2ℤ`). `split_column`: the column form of
`no_symmetry_of_split`. `m` distinct letters with one `Mⁿ`-image whose sum lies in the Perron
part force `m ≤ 1`, since the sum is then `m` times the common integral Perron part, while it is
a `0/1` vector. -/

open Matrix Subst

variable {n : ℕ}

/-- A Perron vector that is a ghost vanishes. -/
theorem perron_ghost_zero {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    {E w : Fin n → ℤ} {N : ℤ} (hN : N ≠ 0) (hE : N • E = (sigma.mat^n) *ᵥ w)
    (hG : (sigma.mat^n) *ᵥ E = 0) : E = 0 := by
  have two : (sigma.mat^(n+n)) *ᵥ w = 0 := by
    rw [pow_add, ← Matrix.mulVec_mulVec, ← hE, Matrix.mulVec_smul, hG, smul_zero]
  have l := length_pow lengths (n+n) w
  rw [two, obs_zero] at l
  have lw : observedLength ell w = 0 := (mul_eq_zero.mp l.symm).resolve_left (pow_pos hb _).ne'
  have g := nil w lw
  rw [← hE] at g
  exact (smul_eq_zero.mp g).resolve_left hN

/-- **An integral primitive neutral charge takes the value `1` on a ghost when the lattice
splits.** -/
theorem integral_neutral_charge {sigma : Subst n} (det : sigma.mat.det = 0) (split : PerronSplit sigma) :
    ∃ ψ : Fin n → ℤ, ψ ᵥ* sigma.mat = 0 ∧ ∃ G : Fin n → ℤ, (sigma.mat^n) *ᵥ G = 0 ∧ ψ ⬝ᵥ G = 1 := by
  classical
  obtain ⟨ψ₀, ne, hψ₀⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  let f : (Fin n → ℤ) →+ ℤ := AddMonoidHom.mk' (fun D => ψ₀ ⬝ᵥ D) (fun D E => dotProduct_add ψ₀ D E)
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic f.range
  have mem (D : Fin n → ℤ) : ∃ c : ℤ, c • d = ψ₀ ⬝ᵥ D := by
    have : ψ₀ ⬝ᵥ D ∈ f.range := ⟨D, rfl⟩
    rw [hd] at this
    exact AddSubgroup.mem_closure_singleton.mp this
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, ψ₀ ⬝ᵥ D₀ = d := by
    have : d ∈ f.range := by rw [hd]; exact AddSubgroup.subset_closure rfl
    obtain ⟨D₀, h⟩ := this
    exact ⟨D₀, h⟩
  choose c hc using fun a : Fin n => mem (Pi.single a 1)
  have ψeq : ψ₀ = d • c := by
    funext a
    have := hc a
    rw [dotProduct_single, mul_one] at this
    rw [Pi.smul_apply, smul_eq_mul, ← this, smul_eq_mul, mul_comm]
  have d0 : d ≠ 0 := by
    rintro rfl
    apply ne
    rw [ψeq, zero_smul]
  have one : c ⬝ᵥ D₀ = 1 := by
    have h : ψ₀ ⬝ᵥ D₀ = d * (c ⬝ᵥ D₀) := by rw [ψeq, smul_dotProduct, smul_eq_mul]
    have : d * (c ⬝ᵥ D₀) = d * 1 := by rw [← h, hD₀, mul_one]
    exact mul_left_cancel₀ d0 this
  have neutral : c ᵥ* sigma.mat = 0 := by
    have : d • (c ᵥ* sigma.mat) = d • 0 := by
      rw [smul_zero, ← Matrix.smul_vecMul, ← ψeq, hψ₀]
    exact smul_right_injective _ d0 this
  refine ⟨c, neutral, ?_⟩
  obtain ⟨E, G, hD, hG, N, w, hN, hE⟩ := split D₀
  have pos : n ≠ 0 := by
    rintro rfl
    simp [dotProduct] at one
  have gen (k : ℕ) : c ᵥ* (sigma.mat^(k+1)) = 0 := by
    rw [pow_succ', ← Matrix.vecMul_vecMul, neutral, Matrix.zero_vecMul]
  have cP : c ᵥ* (sigma.mat^n) = 0 := by
    have := gen (n-1)
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero pos)] at this
  have cE : c ⬝ᵥ E = 0 := by
    have h : c ⬝ᵥ (N • E) = 0 := by
      rw [hE, Matrix.dotProduct_mulVec, cP, zero_dotProduct]
    rw [dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hN
  refine ⟨G, hG, ?_⟩
  rw [hD, dotProduct_add, cE, zero_add] at one
  exact one

/-- **The column form of `no_symmetry_of_split`.** Distinct letters with one `Mⁿ`-image whose
sum lies in the Perron part: there is at most one when the lattice splits. -/
theorem split_column {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) {m : ℕ} (x : Fin m → Fin n) (inj : Function.Injective x)
    (ghost : ∀ i j, (sigma.mat^n) *ᵥ Pi.single (x i) 1 = (sigma.mat^n) *ᵥ Pi.single (x j) 1)
    {N : ℤ} {w : Fin n → ℤ} (hN : N ≠ 0)
    (perron : N • (∑ i, Pi.single (x i) (1 : ℤ)) = (sigma.mat^n) *ᵥ w) : m ≤ 1 := by
  classical
  by_contra! hm
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨E, G, hD, hG, N₀, w₀, hN₀, hE⟩ := split (Pi.single (x i₀) 1)
  set χ : Fin n → ℤ := ∑ i, Pi.single (x i) 1 with hχ
  have PE : (sigma.mat^n) *ᵥ E = (sigma.mat^n) *ᵥ Pi.single (x i₀) 1 := by
    rw [hD, Matrix.mulVec_add, hG, add_zero]
  have key : χ - (m : ℤ) • E = 0 := by
    refine perron_ghost_zero hb nil lengths (N := N * N₀) (w := N₀ • w - (N * m) • w₀)
      (mul_ne_zero hN hN₀) ?_ ?_
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, ← perron, ← hE]
      funext a
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, PE, hχ, Matrix.mulVec_sum]
      simp only [ghost _ i₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [natCast_zsmul, sub_self]
  have at₀ : χ (x i₀) = 1 := by
    rw [hχ, Finset.sum_apply]
    simp [Pi.single_apply, inj.eq_iff]
  have e := congrFun key (x i₀)
  rw [Pi.sub_apply, at₀, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at e
  have := Int.eq_one_of_mul_eq_one_right (by positivity) e.symm
  omega


open Polynomial Module in
/-- **For `χ = X q` the ghosts lie on one rational line**: the generalized `0`-eigenspace has
dimension `rootMultiplicity 0 (X q) = 1`. -/
theorem ghost_line {sigma : Subst n} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {G₀ G : Fin n → ℤ} (hG₀ : (sigma.mat^n) *ᵥ G₀ = 0) (ne : G₀ ≠ 0) (hG : (sigma.mat^n) *ᵥ G = 0) :
    ∃ c : ℚ, ∀ a, (G a : ℚ) = c * (G₀ a : ℚ) := by
  classical
  set MQ := sigma.mat.map (Int.castRingHom ℚ) with hMQ
  set Q := q.map (Int.castRingHom ℚ) with hQ
  set f : Module.End ℚ (Fin n → ℚ) := Matrix.toLin' MQ with hf
  have hchar : f.charpoly = X * Q := by
    rw [hf, Matrix.charpoly_toLin', hMQ, Matrix.charpoly_map, hpq, Polynomial.map_mul, map_X]
  have Q0 : Q.coeff 0 ≠ 0 := by simpa [hQ, coeff_map] using hq0
  have Qne : Q ≠ 0 := fun h => Q0 (by rw [h, coeff_zero])
  have fin1 : finrank ℚ (f.maxGenEigenspace 0) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, hchar, rootMultiplicity_mul (mul_ne_zero X_ne_zero Qne)]
    have h1 : rootMultiplicity (0 : ℚ) (X : ℚ[X]) = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℚ))
    have h2 : rootMultiplicity (0 : ℚ) Q = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hr
      exfalso
      exact Q0 (by rw [coeff_zero_eq_eval_zero]; exact hr)
    rw [h1, h2]
  let cast : (Fin n → ℤ) → (Fin n → ℚ) := fun E a => (E a : ℚ)
  have castMul (A : Matrix (Fin n) (Fin n) ℤ) (E : Fin n → ℤ) :
      cast (A *ᵥ E) = (A.map (Int.castRingHom ℚ)) *ᵥ cast E := by
    funext a; simp [cast, Matrix.mulVec, dotProduct]
  have castPow : (sigma.mat^n).map (Int.castRingHom ℚ) = MQ^n := by
    rw [hMQ]; exact (Int.castRingHom ℚ).mapMatrix.map_pow sigma.mat n
  have mem (E : Fin n → ℤ) (h : (sigma.mat^n) *ᵥ E = 0) : cast E ∈ f.maxGenEigenspace 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨n, ?_⟩
    rw [zero_smul, sub_zero]
    have e : (f^n) (cast E) = (MQ^n) *ᵥ cast E := by
      rw [hf, ← Matrix.toLin'_pow, Matrix.toLin'_apply]
    rw [e, ← castPow, ← castMul, h]
    funext a; simp [cast]
  have ne' : (⟨cast G₀, mem G₀ hG₀⟩ : f.maxGenEigenspace 0) ≠ 0 := by
    intro h
    apply ne
    funext a
    have := congrFun (congrArg Subtype.val h) a
    simpa [cast] using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ ne').mp fin1 ⟨cast G, mem G hG⟩
  refine ⟨c, fun a => ?_⟩
  have := congrFun (congrArg Subtype.val hc) a
  simpa [cast] using this.symm

open Polynomial in
/-- **For `χ = X q` every ghost is an integral multiple of a ghost of charge `1`**: `G = ψZ(G) G₀`. -/
theorem ghost_on_line {sigma : Subst n} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q) (hq0 : q.coeff 0 ≠ 0)
    {ψZ G₀ : Fin n → ℤ} (hG₀ : (sigma.mat^n) *ᵥ G₀ = 0) (one : ψZ ⬝ᵥ G₀ = 1)
    (G : Fin n → ℤ) (hG : (sigma.mat^n) *ᵥ G = 0) : G = (ψZ ⬝ᵥ G) • G₀ := by
  have ne : G₀ ≠ 0 := by
    rintro rfl
    simp at one
  obtain ⟨c, hc⟩ := ghost_line hpq hq0 hG₀ ne hG
  have hcz : c = ((ψZ ⬝ᵥ G : ℤ) : ℚ) := by
    have h : ((ψZ ⬝ᵥ G : ℤ) : ℚ) = c * ((ψZ ⬝ᵥ G₀ : ℤ) : ℚ) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [one, Int.cast_one, mul_one] at h
    exact h.symm
  funext a
  have h := hc a
  rw [hcz] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact_mod_cast h

open Polynomial in
/-- **For `k = 1` the killing charge is integral.** With `χ = X q` and a split lattice, every
`ψ` vanishing on the Perron part is a real multiple of the integral primitive neutral charge
`ψZ`, which takes the value `1` on a ghost and whose integral kernel is exactly `L_P`. -/
theorem kill_charge_integral_of_k_eq_one {sigma : Subst n} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) (det : sigma.mat.det = 0) (split : PerronSplit sigma) (ψ : Fin n → ℝ)
    (perron : ∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0) :
    ∃ (ψZ : Fin n → ℤ) (c : ℝ), ψZ ᵥ* sigma.mat = 0 ∧
      (∃ G₀ : Fin n → ℤ, (sigma.mat^n) *ᵥ G₀ = 0 ∧ ψZ ⬝ᵥ G₀ = 1) ∧
      ψ = c • (fun a => (ψZ a : ℝ)) ∧
      ∀ D : Fin n → ℤ, ψZ ⬝ᵥ D = 0 → ∃ (N : ℤ) (w : Fin n → ℤ), N ≠ 0 ∧ N • D = (sigma.mat^n) *ᵥ w := by
  classical
  obtain ⟨ψZ, neutral, G₀, hG₀, one⟩ := integral_neutral_charge det split
  have pos : n ≠ 0 := by
    rintro rfl
    simp [dotProduct] at one
  have ZP : ψZ ᵥ* (sigma.mat^n) = 0 := by
    have gen (k : ℕ) : ψZ ᵥ* (sigma.mat^(k+1)) = 0 := by
      rw [pow_succ', ← Matrix.vecMul_vecMul, neutral, Matrix.zero_vecMul]
    have := gen (n-1)
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero pos)] at this
  have line := ghost_on_line hpq hq0 hG₀ one
  have perZ (E w : Fin n → ℤ) (N : ℤ) (hN : N ≠ 0) (hE : N • E = (sigma.mat^n) *ᵥ w) : ψZ ⬝ᵥ E = 0 := by
    have h : ψZ ⬝ᵥ (N • E) = 0 := by rw [hE, Matrix.dotProduct_mulVec, ZP, zero_dotProduct]
    rw [dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hN
  have perR (E w : Fin n → ℤ) (N : ℤ) (hN : N ≠ 0) (hE : N • E = (sigma.mat^n) *ᵥ w) :
      observedLength ψ E = 0 := by
    have h := perron w
    rw [← hE, obs_zsmul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hN)
  refine ⟨ψZ, observedLength ψ G₀, neutral, ⟨G₀, hG₀, one⟩, ?_, fun D hD => ?_⟩
  · funext a
    obtain ⟨E, G, hDe, hG, N, w, hN, hE⟩ := split (Pi.single a 1)
    have e1 : observedLength ψ (Pi.single a 1) = observedLength ψ G := by
      rw [hDe, length_add, perR E w N hN hE, zero_add]
    have e2 : ψZ ⬝ᵥ Pi.single a 1 = ψZ ⬝ᵥ G := by
      rw [hDe, dotProduct_add, perZ E w N hN hE, zero_add]
    rw [length_single] at e1
    rw [dotProduct_single, mul_one] at e2
    rw [Pi.smul_apply, smul_eq_mul, e1, line G hG, obs_zsmul, ← e2]
    ring
  · obtain ⟨E, G, hDe, hG, N, w, hN, hE⟩ := split D
    have hGz : ψZ ⬝ᵥ G = 0 := by
      rw [hDe, dotProduct_add, perZ E w N hN hE, zero_add] at hD
      exact hD
    have G0 : G = 0 := by rw [line G hG, hGz, zero_smul]
    refine ⟨N, w, hN, ?_⟩
    rw [hDe, G0, add_zero]
    exact hE

open Polynomial in
/-- **For `k = 1` the killing charge cuts out exactly the Perron lattice**: an integer vector
on which a nonzero `ψ` vanishing on the Perron part vanishes lies in `L_P`. -/
theorem kill_charge_kernel_of_k_eq_one {sigma : Subst n} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) (det : sigma.mat.det = 0) (split : PerronSplit sigma) (ψ : Fin n → ℝ)
    (perron : ∀ D, observedLength ψ ((sigma.mat^n) *ᵥ D) = 0) (ne : ψ ≠ 0) (D : Fin n → ℤ)
    (h : observedLength ψ D = 0) : ∃ (N : ℤ) (w : Fin n → ℤ), N ≠ 0 ∧ N • D = (sigma.mat^n) *ᵥ w := by
  obtain ⟨ψZ, c, -, -, hψ, ker⟩ := kill_charge_integral_of_k_eq_one hpq hq0 det split ψ perron
  have c0 : c ≠ 0 := by
    rintro rfl
    exact ne (by rw [hψ, zero_smul])
  refine ker D ?_
  have e : observedLength ψ D = c * ((ψZ ⬝ᵥ D : ℤ) : ℝ) := by
    rw [hψ]
    simp only [observedLength, Pi.smul_apply, smul_eq_mul, dotProduct, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_left c0

end SplitCharges

section SplitMatrix

/-! ## The Perron split as an integer idempotent

`SplitData` is the split in explicit form: an integer matrix `P` with `P² = P`, `PM = MP`,
`Mⁿ(1 - P) = 0` and `N P = Mⁿ W`, so `π_P = P`, `π_0 = 1 - P`. `SplitData.perronSplit` reads off
`PerronSplit`; `split_data_of_perron` builds `P` column by column from the unique decomposition
(`perron_ghost_zero`). For `χ = X q` the ghost projection is an explicit outer product
`1 - P = G₀ ψZᵀ` with `ψZ ⬝ᵥ G₀ = 1`, `ψZ M = 0`, `M G₀ = 0`, and the killing charge is a real
multiple of `ψZ` (`split_outer_of_k_eq_one`). -/

open Matrix Subst Polynomial

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem mat_ext_mulVec {A B : Matrix (Fin n) (Fin n) ℤ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i a
  have := congrFun (h (Pi.single a 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- **The split lattice gives its integer idempotent.** -/
theorem split_data_of_perron (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (split : PerronSplit sigma) : Nonempty (SplitData sigma) := by
  classical
  let Sat : (Fin n → ℤ) → Prop := fun E => ∃ (N : ℤ) (w : Fin n → ℤ), N ≠ 0 ∧ N • E = (sigma.mat^n) *ᵥ w
  let Gh : (Fin n → ℤ) → Prop := fun E => (sigma.mat^n) *ᵥ E = 0
  have sat_add (E E' : Fin n → ℤ) (h : Sat E) (h' : Sat E') : Sat (E + E') := by
    obtain ⟨N, w, hN, hE⟩ := h
    obtain ⟨N', w', hN', hE'⟩ := h'
    refine ⟨N * N', N' • w + N • w', mul_ne_zero hN hN', ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hE, ← hE']
    funext a; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have sat_smul (c : ℤ) (E : Fin n → ℤ) (h : Sat E) : Sat (c • E) := by
    obtain ⟨N, w, hN, hE⟩ := h
    exact ⟨N, c • w, hN, by rw [Matrix.mulVec_smul, ← hE, smul_comm]⟩
  have sat_zero : Sat 0 := ⟨1, 0, one_ne_zero, by simp⟩
  have gh_add (E E' : Fin n → ℤ) (h : Gh E) (h' : Gh E') : Gh (E + E') := by
    show (sigma.mat^n) *ᵥ (E + E') = 0
    rw [Matrix.mulVec_add, h, h', add_zero]
  have gh_smul (c : ℤ) (E : Fin n → ℤ) (h : Gh E) : Gh (c • E) := by
    show (sigma.mat^n) *ᵥ (c • E) = 0
    rw [Matrix.mulVec_smul, h, smul_zero]
  have gh_zero : Gh 0 := Matrix.mulVec_zero _
  have uniq (E₁ G₁ E₂ G₂ : Fin n → ℤ) (h : E₁ + G₁ = E₂ + G₂) (s₁ : Sat E₁) (s₂ : Sat E₂)
      (g₁ : Gh G₁) (g₂ : Gh G₂) : E₁ = E₂ := by
    have s : Sat (E₁ - E₂) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℤ E₂]; exact sat_add _ _ s₁ (sat_smul _ _ s₂)
    have g : Gh (E₁ - E₂) := by
      have e : E₁ - E₂ = G₂ + (-1 : ℤ) • G₁ := by
        rw [neg_one_smul]; rw [← sub_eq_add_neg]
        have := congrArg (· - G₁ - E₂) h
        rw [show E₁ + G₁ - G₁ - E₂ = E₁ - E₂ by abel, show E₂ + G₂ - G₁ - E₂ = G₂ - G₁ by abel] at this
        exact this
      rw [e]; exact gh_add _ _ g₂ (gh_smul _ _ g₁)
    obtain ⟨N, w, hN, hE⟩ := s
    exact sub_eq_zero.mp (perron_ghost_zero hb nil lengths hN hE g)
  choose E G hD hG N w hN hE using split
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) ℤ, P = Matrix.of fun i a => E (Pi.single a 1) i := ⟨_, rfl⟩
  have Pv (x : Fin n → ℤ) : P *ᵥ x = ∑ a, x a • E (Pi.single a 1) := by
    funext i
    simp [hP, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have decomp (x : Fin n → ℤ) : x = P *ᵥ x + ∑ a, x a • G (Pi.single a 1) := by
    rw [Pv, ← Finset.sum_add_distrib]
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← smul_add, ← hD, ← Pi.single_smul, smul_eq_mul, mul_one]
  have satP (x : Fin n → ℤ) : Sat (P *ᵥ x) := by
    rw [Pv]
    exact Finset.sum_induction _ Sat sat_add sat_zero fun a _ =>
      sat_smul _ _ ⟨N _, w _, hN _, hE _⟩
  have ghG (x : Fin n → ℤ) : Gh (∑ a, x a • G (Pi.single a 1)) :=
    Finset.sum_induction _ Gh gh_add gh_zero fun a _ => gh_smul _ _ (hG _)
  have proj (x E' g : Fin n → ℤ) (h : x = E' + g) (s : Sat E') (gg : Gh g) : P *ᵥ x = E' :=
    uniq _ _ _ _ (by rw [← decomp x, h]) (satP x) s (ghG x) gg
  have idem : P * P = P := mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec]
    exact proj _ _ 0 (by rw [add_zero]) (satP x) gh_zero
  have ghost : sigma.mat^n * (1 - P) = 0 := mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    have e : x - P *ᵥ x = ∑ a, x a • G (Pi.single a 1) := by
      rw [sub_eq_iff_eq_add, add_comm]; exact decomp x
    rw [e]
    exact ghG x
  have commM : sigma.mat^n * sigma.mat = sigma.mat * sigma.mat^n := (pow_succ _ n).symm.trans (pow_succ' _ n)
  have comm : P * sigma.mat = sigma.mat * P := mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine proj _ _ (sigma.mat *ᵥ ∑ a, x a • G (Pi.single a 1)) ?_ ?_ ?_
    · conv_lhs => rw [decomp x]
      rw [Matrix.mulVec_add]
    · obtain ⟨N', w', hN', hE'⟩ := satP x
      refine ⟨N', sigma.mat *ᵥ w', hN', ?_⟩
      rw [← Matrix.mulVec_smul, hE', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commM]
    · show (sigma.mat^n) *ᵥ (sigma.mat *ᵥ _) = 0
      rw [Matrix.mulVec_mulVec, commM, ← Matrix.mulVec_mulVec, ghG x, Matrix.mulVec_zero]
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin n) ℤ, W = Matrix.of fun i a =>
      ((∏ b ∈ Finset.univ.erase a, N (Pi.single b 1)) • w (Pi.single a 1)) i := ⟨_, rfl⟩
  have N0 : (∏ b, N (Pi.single b 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hN _
  have perron : (∏ b, N (Pi.single b 1)) • P = sigma.mat^n * W := by
    ext i a
    have pe := Finset.mul_prod_erase Finset.univ (fun b => N (Pi.single b 1)) (Finset.mem_univ a)
    have hE' : N (Pi.single a 1) * E (Pi.single a 1) i = ∑ j, (sigma.mat^n) i j * w (Pi.single a 1) j := by
      have := congrFun (hE (Pi.single a 1)) i
      simpa [Matrix.mulVec, dotProduct] using this
    simp only [Matrix.smul_apply, Matrix.mul_apply, hP, hW, Matrix.of_apply, smul_eq_mul, Pi.smul_apply]
    calc (∏ b, N (Pi.single b 1)) * E (Pi.single a 1) i
        = (∏ b ∈ Finset.univ.erase a, N (Pi.single b 1)) * (N (Pi.single a 1) * E (Pi.single a 1) i) := by
          rw [← pe]; ring
      _ = (∏ b ∈ Finset.univ.erase a, N (Pi.single b 1)) * ∑ j, (sigma.mat^n) i j * w (Pi.single a 1) j := by
          rw [hE']
      _ = ∑ j, (sigma.mat^n) i j * ((∏ b ∈ Finset.univ.erase a, N (Pi.single b 1)) * w (Pi.single a 1) j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  exact ⟨⟨P, idem, ghost, _, W, N0, perron, comm⟩⟩

theorem col_apply (A : Matrix (Fin n) (Fin n) ℤ) (j i : Fin n) : (A *ᵥ Pi.single j 1) i = A i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Bezout over a finite set**: the gcd of finitely many integers is an integer combination. -/
theorem finset_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * f i = s.gcd f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Function.update (fun i => Int.gcdB (f a) (s.gcd f) * c i) a (Int.gcdA (f a) (s.gcd f)), ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert, Function.update_self]
    have e : ∑ i ∈ s, Function.update (fun i => Int.gcdB (f a) (s.gcd f) * c i) a
        (Int.gcdA (f a) (s.gcd f)) i * f i = Int.gcdB (f a) (s.gcd f) * ∑ i ∈ s, c i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
      ring
    rw [e, hc, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
    ring

/-- **For `k = 1` the ghost projection is an explicit outer product** `Q = 1 - P = G₀ ψZᵀ`, built
from `Q` alone: `G₀` is a nonzero column of `Q` divided by its gcd, `u` a Bezout vector with
`u ⬝ᵥ G₀ = 1`, and `ψZ = uᵀ Q`. The killing charge is `ψ = ψ(G₀) ψZ`. -/
theorem split_outer_of_k_eq_one {q : ℤ[X]} (D : SplitData sigma) (hpq : sigma.mat.charpoly = X * q)
    (hq0 : q.coeff 0 ≠ 0) (det : sigma.mat.det = 0) (ψ : Fin n → ℝ)
    (perron : ∀ x, observedLength ψ ((sigma.mat^n) *ᵥ x) = 0) :
    ∃ (G₀ ψZ : Fin n → ℤ) (c : ℝ), 1 - D.P = Matrix.vecMulVec G₀ ψZ ∧ ψZ ⬝ᵥ G₀ = 1 ∧
      ψZ ᵥ* sigma.mat = 0 ∧ sigma.mat *ᵥ G₀ = 0 ∧ ψ = c • (fun a => (ψZ a : ℝ)) := by
  have pos : n ≠ 0 := by
    rintro rfl
    simp at det
  set Q := 1 - D.P with hQ
  have QQ : Q * Q = Q := by rw [hQ, sub_mul, one_mul, mul_sub, mul_one, D.idem, sub_self, sub_zero]
  have ghostQ (x : Fin n → ℤ) : (sigma.mat^n) *ᵥ (Q *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, D.ghost, Matrix.zero_mulVec]
  have Qne : Q ≠ 0 := by
    intro h0
    have P1 : D.P = 1 := by rw [hQ, sub_eq_zero] at h0; exact h0.symm
    have e := congrArg Matrix.det D.perron
    rw [P1, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_mul, Matrix.det_pow, det, zero_pow pos,
      zero_mul, Fintype.card_fin] at e
    exact D.N0 ((pow_eq_zero_iff pos).mp e)
  have cols : ¬ ∀ j, Q *ᵥ Pi.single j 1 = 0 := fun h => Qne (Matrix.ext fun i j => by
    have := congrFun (h j) i
    rwa [col_apply] at this)
  push_neg at cols
  obtain ⟨j, hj⟩ := cols
  set g := Q *ᵥ Pi.single j 1 with hg
  set d := Finset.univ.gcd g with hd
  have gi : ∃ i, g i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  obtain ⟨i₀, hi₀⟩ := gi
  have d0 : d ≠ 0 := fun h => hi₀ ((Finset.gcd_eq_zero_iff.mp h) i₀ (Finset.mem_univ _))
  let G₀ : Fin n → ℤ := fun i => g i / d
  have gd : g = d • G₀ := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, G₀]
    exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have prim : Finset.univ.gcd G₀ = 1 := Finset.gcd_div_eq_one (Finset.mem_univ i₀) hi₀
  obtain ⟨u, hu⟩ := finset_bezout Finset.univ G₀
  rw [prim] at hu
  have uG : u ⬝ᵥ G₀ = 1 := hu
  have hG₀ : (sigma.mat^n) *ᵥ G₀ = 0 := by
    have h : d • ((sigma.mat^n) *ᵥ G₀) = 0 := by
      rw [← Matrix.mulVec_smul, ← gd, hg]; exact ghostQ _
    exact (smul_eq_zero.mp h).resolve_left d0
  have QG : Q *ᵥ G₀ = G₀ := by
    have h : d • (Q *ᵥ G₀) = d • G₀ := by
      rw [← Matrix.mulVec_smul, ← gd, hg, Matrix.mulVec_mulVec, QQ]
    exact smul_right_injective _ d0 h
  have G0 : G₀ ≠ 0 := by
    rintro h
    rw [h, dotProduct_zero] at uG
    exact zero_ne_one uG
  have line := ghost_on_line hpq hq0 hG₀ uG
  have Qx (x : Fin n → ℤ) : Q *ᵥ x = (u ⬝ᵥ (Q *ᵥ x)) • G₀ := line _ (ghostQ x)
  have MG : sigma.mat *ᵥ G₀ = 0 := by
    have g' : (sigma.mat^n) *ᵥ (sigma.mat *ᵥ G₀) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec, hG₀, Matrix.mulVec_zero]
    set lam := u ⬝ᵥ (sigma.mat *ᵥ G₀) with hlam
    have hM : sigma.mat *ᵥ G₀ = lam • G₀ := line _ g'
    have powG (m : ℕ) : (sigma.mat^m) *ᵥ G₀ = (lam^m) • G₀ := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ sigma.mat m, ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have h := powG n
    rw [hG₀] at h
    have l0 : lam ^ n = 0 := (smul_eq_zero.mp h.symm).resolve_right G0
    rw [hM, (pow_eq_zero_iff pos).mp l0, zero_smul]
  have MQ : sigma.mat * Q = 0 := mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, Qx, Matrix.mulVec_smul, MG, smul_zero, Matrix.zero_mulVec]
  have QM : Q * sigma.mat = 0 := by
    rw [← MQ, hQ, sub_mul, one_mul, mul_sub, mul_one, D.comm]
  set ψZ := u ᵥ* Q with hψZ
  have colQ (a : Fin n) : Q *ᵥ Pi.single a 1 = ψZ a • G₀ := by
    rw [Qx, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
  have Pz (x : Fin n → ℤ) : observedLength ψ (D.P *ᵥ x) = 0 := by
    have h := perron (D.W *ᵥ x)
    rw [Matrix.mulVec_mulVec, ← D.perron, Matrix.smul_mulVec, obs_zsmul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast D.N0)
  refine ⟨G₀, ψZ, observedLength ψ G₀, ?_, ?_, ?_, MG, ?_⟩
  · ext i a
    have h := congrFun (colQ a) i
    rw [col_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h, Matrix.vecMulVec_apply, mul_comm]
  · rw [hψZ, ← Matrix.dotProduct_mulVec, QG, uG]
  · rw [hψZ, Matrix.vecMul_vecMul, QM, Matrix.vecMul_zero]
  · funext a
    have e : (Pi.single a 1 : Fin n → ℤ) = D.P *ᵥ Pi.single a 1 + Q *ᵥ Pi.single a 1 := by
      rw [hQ, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have h := congrArg (observedLength ψ) e
    rw [length_single, length_add, Pz, zero_add, colQ, obs_zsmul] at h
    rw [Pi.smul_apply, smul_eq_mul, h, mul_comm]

/-- Linearity of the observed length over finite sums. -/
theorem obs_finset_sum {ι : Type*} (φ : Fin n → ℝ) (s : Finset ι) (f : ι → Fin n → ℤ) :
    observedLength φ (∑ i ∈ s, f i) = ∑ i ∈ s, observedLength φ (f i) := by
  simp only [observedLength, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- A charge `ψ = c ψZ` evaluates as `c (ψZ ⬝ᵥ x)`. -/
theorem obs_outer {ψ : Fin n → ℝ} {ψZ : Fin n → ℤ} {c : ℝ} (hψ : ψ = c • (fun a => (ψZ a : ℝ)))
    (x : Fin n → ℤ) : observedLength ψ x = c * ((ψZ ⬝ᵥ x : ℤ) : ℝ) := by
  rw [hψ]
  simp only [observedLength, Pi.smul_apply, smul_eq_mul, dotProduct, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The ghost projection of an outer-product split: `(1 - P) x = (ψZ ⬝ᵥ x) G₀`. -/
theorem SplitData.ghost_apply (D : SplitData sigma) {G₀ ψZ : Fin n → ℤ}
    (hQ : 1 - D.P = Matrix.vecMulVec G₀ ψZ) (x : Fin n → ℤ) : (1 - D.P) *ᵥ x = (ψZ ⬝ᵥ x) • G₀ := by
  rw [hQ, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- **Charge-free vectors are Perron vectors** on an outer-product split: from `ψ = c ψZ`, `c ≠ 0`
and `ψ(x) = 0`, `(1 - P) x = 0`, so `x = P x` and `N x = Mⁿ (W x)`. -/
theorem SplitData.kernel (D : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {ψ : Fin n → ℝ} {c : ℝ}
    (hQ : 1 - D.P = Matrix.vecMulVec G₀ ψZ) (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0)
    (x : Fin n → ℤ) (h : observedLength ψ x = 0) : D.N • x = (sigma.mat^n) *ᵥ (D.W *ᵥ x) := by
  rw [obs_outer hψ] at h
  have z : ψZ ⬝ᵥ x = 0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_left c0
  have g := D.ghost_apply hQ x
  rw [z, zero_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at g
  rw [Matrix.mulVec_mulVec, ← D.perron, Matrix.smul_mulVec, ← g]

/-- **Length-free vectors lie on the ghost line** of an outer-product split:
`ℓ(x) = 0` gives `x = (ψZ ⬝ᵥ x) G₀`, since the Perron part `P x` has length `0` and so vanishes. -/
theorem SplitData.ell_line (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (D : SplitData sigma) {G₀ ψZ : Fin n → ℤ} (hQ : 1 - D.P = Matrix.vecMulVec G₀ ψZ)
    (MG : sigma.mat *ᵥ G₀ = 0) (x : Fin n → ℤ) (hx : observedLength ell x = 0) :
    x = (ψZ ⬝ᵥ x) • G₀ := by
  have lG : observedLength ell G₀ = 0 := by
    have h := length_pow lengths 1 G₀
    rw [pow_one, MG, obs_zero, pow_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hb.ne'
  have g := D.ghost_apply hQ x
  have split : x = D.P *ᵥ x + (ψZ ⬝ᵥ x) • G₀ := by
    rw [← g, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have lP : observedLength ell (D.P *ᵥ x) = 0 := by
    have h := congrArg (observedLength ell) split
    rw [length_add, obs_zsmul, lG, mul_zero, add_zero, hx] at h
    exact h.symm
  have P0 : D.P *ᵥ x = 0 := perron_ghost_zero hb nil lengths D.N0
    (by rw [← Matrix.smul_mulVec, D.perron, ← Matrix.mulVec_mulVec]) (nil _ lP)
  rw [P0, zero_add] at split
  exact split

/-- **The dual split has no ghost peaks.** `Pᵀ` is an integer idempotent commuting with `Mᵀ`, with
`(1 - Pᵀ)(Mᵀ)ⁿ = 0` and `N Pᵀ = Wᵀ (Mᵀ)ⁿ`. A real peak `κ` (`κ ∘ P = κ`) vanishes on every ghost,
and is integral up to `N` once `κ ∘ Mⁿ` is: `N κ = zᵀ W`. -/
theorem SplitData.dual_no_gp_peaks (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (D : SplitData sigma) :
    D.P.transpose * D.P.transpose = D.P.transpose ∧
    D.P.transpose * sigma.mat.transpose = sigma.mat.transpose * D.P.transpose ∧
    (1 - D.P.transpose) * sigma.mat.transpose^n = 0 ∧
    D.N • D.P.transpose = D.W.transpose * sigma.mat.transpose^n ∧
    ∀ κ : Fin n → ℝ, (∀ x, observedLength κ (D.P *ᵥ x) = observedLength κ x) →
      (∀ G, (sigma.mat^n) *ᵥ G = 0 → observedLength κ G = 0) ∧
      ∀ z : Fin n → ℤ, (∀ x, observedLength κ ((sigma.mat^n) *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
        (D.N : ℝ) • κ = fun a => (((z ᵥ* D.W) a : ℤ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, fun κ peak => ⟨fun G hG => ?_, fun z hz => ?_⟩⟩
  · have h := congrArg Matrix.transpose D.idem
    rwa [Matrix.transpose_mul] at h
  · have h := congrArg Matrix.transpose D.comm
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
    exact h.symm
  · have h := congrArg Matrix.transpose D.ghost
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_pow,
      Matrix.transpose_zero] at h
  · have h := congrArg Matrix.transpose D.perron
    rwa [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_pow] at h
  · have cn : D.P * sigma.mat^n = sigma.mat^n * D.P := (Commute.pow_right D.comm n).eq
    have g : (sigma.mat^n) *ᵥ (D.P *ᵥ G) = 0 := by
      rw [Matrix.mulVec_mulVec, ← cn, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_zero]
    have P0 : D.P *ᵥ G = 0 := perron_ghost_zero hb nil lengths D.N0
      (by rw [← Matrix.smul_mulVec, D.perron, ← Matrix.mulVec_mulVec]) g
    rw [← peak, P0, obs_zero]
  · funext a
    have h := hz (D.W *ᵥ Pi.single a 1)
    rw [Matrix.mulVec_mulVec, ← D.perron, Matrix.smul_mulVec, obs_zsmul, peak, length_single,
      Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h
    rw [Pi.smul_apply, smul_eq_mul]
    exact h

/-- **Unified peak integrality for every `q(0) ≠ 0` (no unit assumption).** For `χ = Xᵏ q` with
`q(0) ≠ 0`: `q(M) P = 0`, so `q(0) • P = M (-R(M) P)` with `R = q.divX`. Hence any real peak `κ`
(`κ ∘ P = κ`) with `κ ∘ M` integral (`κ(M x) = z · x`) satisfies `q(0) • κ = z ᵥ* ((-R(M)) P)`.
The unit case `q(0)² = 1` is literally the `q0_peaks_unit_corner` specialization below. -/
theorem SplitData.q0_peaks (D : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hq0 : q.coeff 0 ≠ 0) :
    aeval sigma.mat q * D.P = 0 ∧
    q.coeff 0 • D.P = sigma.mat * (aeval sigma.mat (-q.divX) * D.P) ∧
    q.coeff 0 • D.P.transpose = (aeval sigma.mat (-q.divX) * D.P).transpose * sigma.mat.transpose ∧
    ∀ κ : Fin n → ℝ, (∀ x, observedLength κ (D.P *ᵥ x) = observedLength κ x) →
      ∀ z : Fin n → ℤ, (∀ x, observedLength κ (sigma.mat *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) →
        (q.coeff 0 : ℝ) • κ = fun a => (((z ᵥ* (aeval sigma.mat (-q.divX) * D.P)) a : ℤ) : ℝ) := by
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  have ch : aeval sigma.mat (X^k * q) = 0 := by rw [← hpq]; exact Matrix.aeval_self_charpoly _
  have qMn : aeval sigma.mat q * sigma.mat^n = 0 := by
    have e : q * X^n = X^k * q * X^(n-k) := by
      rw [show (X : ℤ[X])^n = X^k * X^(n-k) by rw [← pow_add, Nat.add_sub_cancel' kn]]; ring
    calc aeval sigma.mat q * sigma.mat^n = aeval sigma.mat (q * X^n) := by rw [map_mul, map_pow, aeval_X]
      _ = aeval sigma.mat (X^k * q * X^(n-k)) := by rw [e]
      _ = 0 := by rw [map_mul, ch, zero_mul]
  have qP : aeval sigma.mat q * D.P = 0 := by
    have h : D.N • (aeval sigma.mat q * D.P) = 0 := by
      rw [← Matrix.mul_smul, D.perron, ← mul_assoc, qMn, zero_mul]
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
    exact (mul_eq_zero.mp this).resolve_left D.N0
  have qM : aeval sigma.mat q = sigma.mat * aeval sigma.mat q.divX + q.coeff 0 • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    conv_lhs => rw [← X_mul_divX_add q]
    rw [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have cP : q.coeff 0 • D.P = sigma.mat * (aeval sigma.mat (-q.divX) * D.P) := by
    have h := qP
    rw [qM, add_mul, Matrix.smul_mul, Matrix.one_mul, add_comm, add_eq_zero_iff_eq_neg] at h
    rw [h, map_neg, neg_mul, Matrix.mul_neg, mul_assoc]
  refine ⟨qP, cP, ?_, fun κ peak z hz => ?_⟩
  · rw [← Matrix.transpose_smul, cP, Matrix.transpose_mul]
  · funext a
    have h := hz ((aeval sigma.mat (-q.divX) * D.P) *ᵥ Pi.single a 1)
    rw [Matrix.mulVec_mulVec, ← cP, Matrix.smul_mulVec, obs_zsmul, peak, length_single,
      Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h
    rw [Pi.smul_apply, smul_eq_mul]
    exact h

/-- The `q(0)² = 1` corner of `SplitData.q0_peaks` (no `IsUnit` needed). -/
theorem SplitData.q0_peaks_unit_corner (D : SplitData sigma) {k : ℕ} {q : ℤ[X]}
    (hpq : sigma.mat.charpoly = X^k * q) (hsq : q.coeff 0 ^ 2 = 1)
    (κ : Fin n → ℝ) (peak : ∀ x, observedLength κ (D.P *ᵥ x) = observedLength κ x)
    (z : Fin n → ℤ) (hz : ∀ x, observedLength κ (sigma.mat *ᵥ x) = ((z ⬝ᵥ x : ℤ) : ℝ)) :
    κ = fun a => (((z ᵥ* (q.coeff 0 • (aeval sigma.mat (-q.divX) * D.P))) a : ℤ) : ℝ) := by
  have hq0 : q.coeff 0 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hsq; norm_num at hsq
  have hsqR : (q.coeff 0 : ℝ) * (q.coeff 0 : ℝ) = 1 := by
    have : ((q.coeff 0 ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hsq
    simpa [sq] using this
  have hall := (D.q0_peaks hpq hq0).2.2.2 κ peak z hz
  funext a
  have ha := congrFun hall a
  simp only [Pi.smul_apply, smul_eq_mul] at ha
  have hmul := congrArg (fun t : ℝ => (q.coeff 0 : ℝ) * t) ha
  rw [← mul_assoc, hsqR, one_mul] at hmul
  rw [hmul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

end SplitMatrix

section LoopCharges

/-! ## Charges along loops modulo ghosts

`charge_along_loops`: a neutral slow-moment annihilator `ψ` of a Pisot substitution comes with a
largest family `S`, a loop translation `v` of charge `ψ v = 0`, and arbitrarily long exact loops at
some depth `M ≥ 1`. At every
point `a` of the window where the configuration agrees with its `v`-translate modulo `ker Mᴷ`
(`GAgree`, in either direction) the configuration charge jumps exactly as at the exact loop end:
`ψ(Σ(a + ℓ v)) - ψ(Σ(a)) = |S| ψ(v)`. This is `ghost_second_difference` paired with the exact
agreement at `a₀` (`agree_gagree`, `agree_sum`), with the window conditions of `slow_comp`
supplied as in `NoRealTrap.only_length_orbit`. So on any surviving trap the charge `ψ(Σ)` is determined by
the Perron state along `v`. -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {lo hi : ℝ} {S : Finset (Tile n)}

/-- An exact agreement is an agreement modulo ghosts in both directions. -/
theorem agree_gagree (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M K : ℕ} {v : Fin n → ℤ} {a : ℝ}
    (h : Agree sigma ell S M v a) (l₁ : beta^M*lo ≤ a) (l₂ : a < beta^M*hi)
    (r₁ : beta^M*lo ≤ a + observedLength ell v) (r₂ : a + observedLength ell v < beta^M*hi) :
    GAgree sigma ell S M K 0 v a ∧ GAgree sigma ell S M K v 0 a :=
  ⟨fun C c₁ c₂ r => ⟨C, rfl, rfl, (agree_row lengths hb F h l₁ l₂ r₁ r₂ c₁ c₂).mp r⟩,
    fun C c₁ c₂ r => ⟨C, rfl, rfl, (agree_row lengths hb F h l₁ l₂ r₁ r₂ c₁ c₂).mpr r⟩⟩

/-- At an exact agreement the configuration sum moves by `|S| v`. -/
theorem agree_sum (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {v : Fin n → ℤ} {a : ℝ}
    (h : Agree sigma ell S M v a) (l₁ : beta^M*lo ≤ a) (l₂ : a < beta^M*hi) :
    ∑ Q ∈ cfg sigma ell S M (a + observedLength ell v), Q.2 =
      ∑ Q ∈ cfg sigma ell S M a, Q.2 + S.card • v := by
  classical
  rw [h, Finset.sum_image fun x _ y _ e => shift_inj v e]
  simp only [shift, Finset.sum_add_distrib, Finset.sum_const,
    cfg_card lengths expands (fun _ => rfl) F l₁ l₂]

/-- **The loop data**: one largest family `S` on `[lo, hi]` and one loop translation `v`, the
abelianization `cut W j - cut W i` (`i ≤ j`) of a subword of an iterate `W = σᵐ(x)`. -/
structure LoopData (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) where
  lo : ℝ
  hi : ℝ
  S : Finset (Tile n)
  F : Family sigma beta ell (fun a b => a = b) lo hi S
  some : S.Nonempty
  largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card
  v : Fin n → ℤ
  roof : ℝ
  v0 : 0 < observedLength ell v
  word : ∃ (m : ℕ) (x : Fin n) (i j : ℕ), i ≤ j ∧ v = cut (sigma.iter m x) j - cut (sigma.iter m x) i
  roof0 : 0 < roof
  cap : ∀ a, ell a ≤ roof

/-- The loop translation counts the letters of a subword: `v ≥ 0` entrywise. -/
theorem LoopData.v_nonneg (L : LoopData sigma beta ell) (a : Fin n) : 0 ≤ L.v a := by
  obtain ⟨m, x, i, j, ij, e⟩ := L.word
  rw [e, Pi.sub_apply, sub_nonneg]
  simp only [cut, ab]
  exact_mod_cast (List.take_sublist_take_left ij).count_le a

/-- **The loops of level `M` are slow**: every loop between two agreements `b₀ ≤ b₁` in the window. -/
def LoopData.SlowAt (L : LoopData sigma beta ell) (M : ℕ) : Prop :=
  ∀ b₀ b₁ : ℝ, beta^M*L.lo + L.roof < b₀ → b₀ ≤ b₁ → b₁ + observedLength ell L.v < beta^M*L.hi →
    Agree sigma ell L.S M L.v b₀ → Agree sigma ell L.S M L.v b₁ → Slow sigma ell (loop sigma ell M L.S L.v b₀ b₁)

/-- The loop charges of `ψ` on the loop data: `ψ v = 0`, arbitrarily long exact loops at levels whose
loops are all slow (`SlowAt`), and the charge jump `|S| ψ(v)` along `v` at every agreement modulo ghosts. -/
def LoopData.Charges (L : LoopData sigma beta ell) (ψ : Fin n → ℝ) : Prop :=
  observedLength ψ L.v = 0 ∧
  ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), R ≤ a₁ - a₀ ∧ beta^M*L.lo + L.roof < a₀ ∧
    a₁ + observedLength ell L.v < beta^M*L.hi ∧ Agree sigma ell L.S M L.v a₀ ∧ Agree sigma ell L.S M L.v a₁ ∧
    L.SlowAt M ∧
    ∀ (K : ℕ) (a : ℝ), beta^M*L.lo + L.roof < a → a + observedLength ell L.v < beta^M*L.hi →
      GAgree sigma ell L.S M K 0 L.v a → GAgree sigma ell L.S M K L.v 0 a →
      observedLength ψ (∑ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v), Q.2) -
        observedLength ψ (∑ Q ∈ cfg sigma ell L.S M a, Q.2) = L.S.card * observedLength ψ L.v

/-- **Every neutral slow-moment annihilator has its loop-charge data.** The loop translation has
charge `0`: the loops are slow and closed (`slow_comp`), a neutral charge is bounded on row tiles
of depth `≥ 1` by its prefix charges (`row_charge`), and `loop_area` bounds `|ψ v|` by a constant
over the loop length. -/
theorem charge_along_loops (letter : Fin n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (ψ : Fin n → ℝ)
    (neutral : ∀ b, ∑ a, ψ a * (sigma.mat a b : ℝ) = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ L : LoopData sigma beta ell, L.Charges ψ := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma letter pisot lengths
  obtain ⟨lo,hi,S,F,some,largest⟩ := largest_family letter pisot lengths
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
  obtain ⟨v,v0,word,Hv,loops⟩ := loops_exist_word lengths expands H Bc cutB decay fin F some cap roof0 1
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (4*(1+Bc))).toFinset
  have zshift : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
  have rowShift (m : ℕ) (w : Fin n → ℤ) (T : Tile n) : Row sigma m S w T ↔ Row sigma m S 0 (shift w T) := by
    unfold Row; simp only [zshift]
  have zobs := obs_zero ell (n := n)
  have hpos : 0 ≤ observedLength ell v := v0.le
  have nsm (m : ℕ) (E : Fin n → ℤ) : observedLength ψ (m • E) = (m : ℝ) * observedLength ψ E := by
    rw [← natCast_zsmul, obs_zsmul]; push_cast; ring
  have Hneg : ∀ k, ‖H ((sigma.mat^k) *ᵥ (-v))‖ ≤ 2*(1+Bc) := fun k => by
    rw [Matrix.mulVec_neg, map_neg, norm_neg]; exact Hv k
  have per (R : ℝ) : ∃ (M : ℕ) (a₀ a₁ : ℝ), 1 ≤ M ∧ R ≤ a₁ - a₀ ∧ beta^M*lo + roof < a₀ ∧
      a₁ + observedLength ell v < beta^M*hi ∧ Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁ ∧
      (∀ b₀ b₁ : ℝ, beta^M*lo + roof < b₀ → b₀ ≤ b₁ → b₁ + observedLength ell v < beta^M*hi →
        Agree sigma ell S M v b₀ → Agree sigma ell S M v b₁ → Slow sigma ell (loop sigma ell M S v b₀ b₁)) ∧
      ∀ (K : ℕ) (a : ℝ), beta^M*lo + roof < a → a + observedLength ell v < beta^M*hi →
        GAgree sigma ell S M K 0 v a → GAgree sigma ell S M K v 0 a →
        observedLength ψ (∑ Q ∈ cfg sigma ell S M (a + observedLength ell v), Q.2) -
          observedLength ψ (∑ Q ∈ cfg sigma ell S M a, Q.2) = S.card * observedLength ψ v := by
    obtain ⟨M,a₀,a₁,M1,rowH,far,low,high,A₀,A₁⟩ := loops (max R 0)
    have le01 : a₀ ≤ a₁ := by have := le_max_right R 0; linarith
    have fine (w : Fin n → ℤ) (hw : ∀ k, ‖H ((sigma.mat^k) *ᵥ w)‖ ≤ 2*(1+Bc)) (k : ℕ) (T₂ C : Tile n)
        (r : Row sigma (M+k) S ((sigma.mat^k) *ᵥ w) T₂) (rC : Row sigma (M+k) S 0 C)
        (h₁ : lft ell C ≤ lft ell T₂) (h₂ : lft ell T₂ < rgt ell C) : shift (-T₂.2) C ∈ U := by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,(Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩⟩
      · simp only [shift]
        rw [← sub_eq_add_neg, length_sub]
        have h₂' : lft ell T₂ < lft ell C + ell C.1 := h₂
        unfold lft at h₁ h₂'
        rw [abs_le]
        constructor <;> linarith [cap C.1]
      · simp only [shift]
        rw [← sub_eq_add_neg, map_sub]
        have n₁ := rowH k C rC
        have n₂ := rowH k _ ((rowShift _ _ _).mp r)
        simp only [shift, map_add] at n₂
        have n₃ := hw k
        have n₄ : ‖H T₂.2‖ ≤ (1+Bc) + 2*(1+Bc) := by
          have := norm_sub_le (H T₂.2 + H ((sigma.mat^k) *ᵥ w)) (H ((sigma.mat^k) *ᵥ w))
          rw [add_sub_cancel_right] at this
          linarith
        linarith [norm_sub_le (H C.2) (H T₂.2)]
    have f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ 0 - (sigma.mat^k) *ᵥ v) T₂ →
        Row sigma (M+k) S 0 C → lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U := by
      intro k T₂ C r rC h₁ h₂
      refine fine (-v) Hneg k T₂ C ?_ rC h₁ h₂
      rw [Matrix.mulVec_zero, zero_sub] at r
      rw [Matrix.mulVec_neg]; exact r
    have f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ v - (sigma.mat^k) *ᵥ 0) T₂ →
        Row sigma (M+k) S 0 C → lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U := by
      intro k T₂ C r rC h₁ h₂
      refine fine v Hv k T₂ C ?_ rC h₁ h₂
      rw [Matrix.mulVec_zero, sub_zero] at r
      exact r
    have slowAt : ∀ b₀ b₁ : ℝ, beta^M*lo + roof < b₀ → b₀ ≤ b₁ → b₁ + observedLength ell v < beta^M*hi →
        Agree sigma ell S M v b₀ → Agree sigma ell S M v b₁ → Slow sigma ell (loop sigma ell M S v b₀ b₁) := by
      intro b₀ b₁ l₀ hle h₁ B₀ B₁
      have ag₀ : ∀ C, lft ell C ≤ b₀ → b₀ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) :=
        fun C c₁ c₂ => agree_row lengths hb F B₀ (by linarith) (by linarith) (by linarith) (by linarith) c₁ c₂
      have ag₁ : ∀ C, lft ell C ≤ b₁ → b₁ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) :=
        fun C c₁ c₂ => agree_row lengths hb F B₁ (by linarith) (by linarith) (by linarith) (by linarith) c₁ c₂
      unfold loop
      refine slow_comp lengths expands F largest (U := U) (M := M) (w₁ := 0) (w₂ := v) ?_ ?_ f₁ f₂
      · exact copy_comp cap (by rw [zobs]; linarith) (by rw [zobs]; linarith) (by linarith) h₁ ag₀ ag₁
      · exact copy_comp cap (by linarith) h₁ (by rw [zobs]; linarith) (by rw [zobs]; linarith)
          (fun C c₁ c₂ => (ag₀ C c₁ c₂).symm) (fun C c₁ c₂ => (ag₁ C c₁ c₂).symm)
    refine ⟨M,a₀,a₁,M1,(le_max_left R 0).trans far,low,high,A₀,A₁,slowAt,fun K a la ha g g' => ?_⟩
    obtain ⟨gA, gA'⟩ := agree_gagree (K := K) lengths hb F A₀ (by linarith) (by linarith) (by linarith)
      (by linarith)
    have sum₀ := agree_sum lengths expands F A₀ (by linarith) (by linarith)
    have jump₀ : observedLength ψ (∑ Q ∈ cfg sigma ell S M (a₀ + observedLength ell v), Q.2) -
        observedLength ψ (∑ Q ∈ cfg sigma ell S M a₀, Q.2) = S.card * observedLength ψ v := by
      rw [sum₀, length_add, nsm]; ring
    rcases le_total a₀ a with h | h
    · have e := ghost_second_difference lengths expands F largest (U := U) cap roof0.le h hpos low ha
        gA gA' g g' f₁ f₂ letter ψ kill
      rw [length_sub, length_sub] at e
      linarith
    · have e := ghost_second_difference lengths expands F largest (U := U) cap roof0.le h hpos la
        (by linarith) g g' gA gA' f₁ f₂ letter ψ kill
      rw [length_sub, length_sub] at e
      linarith
  have zeroV : observedLength ψ v = 0 := by
    by_contra hne
    have p0 := abs_pos.mpr hne
    set b₀ : ℝ := ∑ x : Fin n, ∑ i ∈ Finset.range (sigma.iter 1 x).length,
      |observedLength ψ (cut (sigma.iter 1 x) i)| with hb₀
    have b0 : 0 ≤ b₀ := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    set X : ℝ := 2*(b₀*(observedLength ell v + roof)) + 1 with hXd
    have X0 : 0 < X := by have := mul_nonneg b0 (add_nonneg hpos roof0.le); linarith
    have q0 : 0 < X / |observedLength ψ v| := div_pos X0 p0
    obtain ⟨M,a₀,a₁,M1,far,low,high,A₀,A₁,slowAt,-⟩ := per (roof + observedLength ell v + X / |observedLength ψ v|)
    have le : a₀ ≤ a₁ := by linarith
    have gap : a₀ + observedLength ell v ≤ a₁ := by linarith
    have slow := slowAt a₀ a₁ low le high A₀ A₁
    have zero := kill _ (loop_closed lengths expands F cap roof0.le le hpos low high A₀ A₁) slow
    have bound : ∀ Q, Row sigma M S 0 Q → |observedLength ψ Q.2| ≤ b₀ := by
      intro Q r
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      obtain ⟨P, -, h⟩ := r
      rw [zshift] at h
      obtain ⟨B, i, hi, -, -, e⟩ := row_charge lengths hb neutral h
      rw [e]
      exact (Finset.single_le_sum (f := fun i => |observedLength ψ (cut (sigma.iter 1 B.1) i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)).trans
        (Finset.single_le_sum (f := fun x => ∑ i ∈ Finset.range (sigma.iter 1 x).length,
          |observedLength ψ (cut (sigma.iter 1 x) i)|)
          (fun x _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ B.1))
    have area := loop_area lengths expands F cap roof0.le le hpos gap low high A₀ A₁ ψ bound zero
    have card : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr some
    have e : |observedLength ψ v| * (X / |observedLength ψ v|) = X := by field_simp
    have q := mul_le_mul_of_nonneg_left (show X / |observedLength ψ v| ≤ a₁ - a₀ - roof by linarith) p0.le
    have q2 := mul_le_mul_of_nonneg_left (show X ≤ |observedLength ψ v| * (a₁ - a₀ - roof) by linarith)
      (show (0:ℝ) ≤ S.card by linarith)
    exact absurd (by linear_combination q2 + area - (S.card:ℝ) * hXd + card : (1:ℝ) ≤ 0) (not_le.mpr one_pos)
  refine ⟨⟨lo,hi,S,F,some,largest,v,roof,v0,word,roof0,cap⟩, ?_⟩
  unfold LoopData.Charges
  refine ⟨zeroV, fun R => ?_⟩
  obtain ⟨M,a₀,a₁,-,far,low,high,A₀,A₁,slowAt,jump⟩ := per R
  exact ⟨M,a₀,a₁,far,low,high,A₀,A₁,slowAt,jump⟩

end LoopCharges

section LoopSums

/-! ## Exact loop sums for `k = 1`

Agreement modulo ghosts is geometric: since `ℓ D = 0` forces `Mⁿ D = 0` (`ghosts_die`), two
configurations whose letters sit at the same places relative to `a` and `a + ℓ v` agree modulo
`ker Mᴷ` for every `K ≥ n` (`gagree_of_letters`). At such a point the defect
`Σ(a + ℓ v) - |S| v - Σ(a)` is a ghost (`loop_defect_ghost`) of charge `0` (`LoopData.Charges`). For
`k = 1` the killing charge cuts out `L_P`, and `L_P` meets the ghosts only in `0`
(`ghost_charge_zero`), so the configuration sums match exactly (`loop_sums_of_k_eq_one`); the loop
translation itself lies in the saturated Perron lattice. A real trap makes every largest family have
at least two sheets (`trap_two_sheets`). -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {lo hi : ℝ} {S : Finset (Tile n)}

/-- A configuration consists of the row tiles covering the point. -/
theorem cfg_row (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {t : ℝ}
    (l₁ : beta^M*lo ≤ t) (l₂ : t < beta^M*hi) (C : Tile n) :
    C ∈ cfg sigma ell S M t ↔ Row sigma M S 0 C ∧ lft ell C ≤ t ∧ t < rgt ell C := by
  rw [mem_cfg lengths hb F l₁ l₂]
  unfold Row
  have : shift 0 C = C := by simp [shift]
  rw [this]
  constructor
  · rintro ⟨P,hP,h,c₁,c₂⟩; exact ⟨⟨P,hP,h⟩,c₁,c₂⟩
  · rintro ⟨⟨P,hP,h⟩,c₁,c₂⟩; exact ⟨P,hP,h,c₁,c₂⟩

/-- **Agreement modulo ghosts is agreement of letters and places.** -/
theorem gagree_of_letters (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M K : ℕ} (hK : n ≤ K) {v : Fin n → ℤ} {a : ℝ}
    (l₁ : beta^M*lo ≤ a) (l₂ : a < beta^M*hi)
    (r₁ : beta^M*lo ≤ a + observedLength ell v) (r₂ : a + observedLength ell v < beta^M*hi)
    (fwd : ∀ C ∈ cfg sigma ell S M a, ∃ Q ∈ cfg sigma ell S M (a + observedLength ell v),
      Q.1 = C.1 ∧ lft ell Q = lft ell C + observedLength ell v)
    (bwd : ∀ Q ∈ cfg sigma ell S M (a + observedLength ell v), ∃ C ∈ cfg sigma ell S M a,
      C.1 = Q.1 ∧ lft ell Q = lft ell C + observedLength ell v) :
    GAgree sigma ell S M K 0 v a ∧ GAgree sigma ell S M K v 0 a := by
  have ghost (p p' : Fin n → ℤ) (e : observedLength ell p' = observedLength ell p) :
      (sigma.mat^K) *ᵥ p' = (sigma.mat^K) *ᵥ p := by
    have d := nil (p' - p) (by rw [length_sub, e, sub_self])
    have h : (sigma.mat^K) *ᵥ (p' - p) = 0 := by
      rw [← Nat.sub_add_cancel hK, pow_add, ← Matrix.mulVec_mulVec, d, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_sub, sub_eq_zero] at h
  have zshift : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
  have rowShift (w : Fin n → ℤ) (T : Tile n) : Row sigma M S w T ↔ Row sigma M S 0 (shift w T) := by
    unfold Row; simp only [zshift]
  refine ⟨fun C c₁ c₂ r => ?_, fun C c₁ c₂ r => ?_⟩
  · obtain ⟨Q, hQ, e₁, e₂⟩ := fwd C ((cfg_row lengths hb F l₁ l₂ C).mpr ⟨r, c₁, c₂⟩)
    refine ⟨shift (-v) Q, e₁, ghost _ _ ?_, (rowShift v _).mpr ?_⟩
    · unfold lft at e₂
      simp only [shift]
      rw [← sub_eq_add_neg, length_sub]
      linarith
    · rw [shift_back]
      exact ((cfg_row lengths hb F r₁ r₂ Q).mp hQ).1
  · have hQ : shift v C ∈ cfg sigma ell S M (a + observedLength ell v) :=
      (cfg_row lengths hb F r₁ r₂ _).mpr ⟨(rowShift v C).mp r, by rw [lft_shift]; linarith,
        by rw [rgt_shift]; linarith⟩
    obtain ⟨C₀, hC₀, e₁, e₂⟩ := bwd _ hQ
    refine ⟨C₀, e₁, ghost _ _ ?_, ((cfg_row lengths hb F l₁ l₂ C₀).mp hC₀).1⟩
    rw [lft_shift] at e₂
    unfold lft at e₂
    linarith

/-- At an agreement modulo ghosts the defect of the configuration sums is a ghost. -/
theorem loop_defect_ghost (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M K : ℕ} {a roof : ℝ}
    (cap : ∀ a, ell a ≤ roof) (roof0 : 0 ≤ roof) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (la : beta^M*lo + roof < a) (ha : a + observedLength ell v < beta^M*hi)
    (g : GAgree sigma ell S M K 0 v a) (g' : GAgree sigma ell S M K v 0 a) :
    (sigma.mat^n) *ᵥ (∑ Q ∈ cfg sigma ell S M (a + observedLength ell v), Q.2 - S.card • v -
      ∑ Q ∈ cfg sigma ell S M a, Q.2) = 0 := by
  classical
  have hb := (zero_lt_one.trans expands)
  have z := obs_zero ell (n := n)
  have e := ghost_cfg_sum lengths hb F cap roof0 (w₁ := 0) (w₂ := v) (by rw [z, add_zero]; exact la)
    (by rw [z, add_zero]; linarith) (by linarith) ha g g' (fun x : Fin n → ℤ => x)
  rw [z, add_zero] at e
  simp only [sub_zero] at e
  have card := cfg_card lengths expands (fun _ => rfl) F (m := M) (t := a + observedLength ell v)
    (by linarith) ha
  have e' : (sigma.mat^K) *ᵥ (∑ Q ∈ cfg sigma ell S M (a + observedLength ell v), Q.2 - S.card • v) =
      (sigma.mat^K) *ᵥ ∑ Q ∈ cfg sigma ell S M a, Q.2 := by
    rw [← card, ← Finset.sum_const, ← Finset.sum_sub_distrib, Matrix.mulVec_sum, Matrix.mulVec_sum, e]
  refine nil _ ?_
  rw [length_sub, ghost_obs lengths hb e', sub_self]

/-- **For `k = 1` a ghost of charge `0` is `0`**, from the outer-product split: a charge-free
vector is a Perron vector (`SplitData.kernel`), and a Perron ghost vanishes (`perron_ghost_zero`). -/
theorem ghost_charge_zero (hb : 0 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {c : ℝ} (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ)
    {ψ : Fin n → ℝ} (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0) (D : Fin n → ℤ)
    (ghost : (sigma.mat^n) *ᵥ D = 0) (charge : observedLength ψ D = 0) : D = 0 :=
  perron_ghost_zero hb nil lengths Dsp.N0 (Dsp.kernel hQ hψ c0 D charge) ghost

/-- The exact loop sums on the loop data: `v` lies in the saturated Perron lattice, and at every
point whose letters agree with its `ℓ v`-translate the configuration sums match exactly,
equivalently `|S| v` letters across the segment. -/
def LoopData.Sums (L : LoopData sigma beta ell) : Prop :=
  (∃ (N : ℤ) (w : Fin n → ℤ), N ≠ 0 ∧ N • L.v = (sigma.mat^n) *ᵥ w) ∧
  ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), R ≤ a₁ - a₀ ∧ beta^M*L.lo + L.roof < a₀ ∧
    a₁ + observedLength ell L.v < beta^M*L.hi ∧ Agree sigma ell L.S M L.v a₀ ∧ Agree sigma ell L.S M L.v a₁ ∧
    ∀ a : ℝ, beta^M*L.lo + L.roof < a → a + observedLength ell L.v < beta^M*L.hi →
      (∀ C ∈ cfg sigma ell L.S M a, ∃ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v),
        Q.1 = C.1 ∧ lft ell Q = lft ell C + observedLength ell L.v) →
      (∀ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v), ∃ C ∈ cfg sigma ell L.S M a,
        C.1 = Q.1 ∧ lft ell Q = lft ell C + observedLength ell L.v) →
      ∑ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v), Q.2 =
        ∑ Q ∈ cfg sigma ell L.S M a, Q.2 + L.S.card • L.v ∧
      ∑ Q ∈ seg sigma ell M L.S a (a + observedLength ell L.v), (Pi.single Q.1 1 : Fin n → ℤ) =
        L.S.card • L.v

/-- **For `k = 1` the loop charges are exact loop sums**, on the same loop data, through the
outer-product split `1 - P = G₀ ψZᵀ`, `ψ = c ψZ`: `N v = Mⁿ (W v)` and the charge-free ghost
defects vanish. -/
theorem loop_sums_of_k_eq_one (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {c : ℝ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) {ψ : Fin n → ℝ} (hψ : ψ = c • (fun a => (ψZ a : ℝ)))
    (c0 : c ≠ 0) (L : LoopData sigma beta ell) (charges : L.Charges ψ) : L.Sums := by
  classical
  obtain ⟨ψv, loops⟩ := charges
  unfold LoopData.Sums
  refine ⟨⟨Dsp.N, Dsp.W *ᵥ L.v, Dsp.N0, Dsp.kernel hQ hψ c0 L.v ψv⟩, fun R => ?_⟩
  obtain ⟨M,a₀,a₁,far,low,high,A₀,A₁,-,jump⟩ := loops R
  refine ⟨M,a₀,a₁,far,low,high,A₀,A₁,fun a la ha fwd bwd => ?_⟩
  have v0 := L.v0
  have roof0 := L.roof0
  obtain ⟨g, g'⟩ := gagree_of_letters (K := n) (zero_lt_one.trans expands) nil lengths L.F le_rfl (by linarith) (by linarith)
    (by linarith) ha fwd bwd
  have j := jump n a la ha g g'
  have dead := loop_defect_ghost expands nil lengths L.F L.cap roof0.le v0.le la ha g g'
  have nsm (m : ℕ) (E : Fin n → ℤ) : observedLength ψ (m • E) = (m : ℝ) * observedLength ψ E := by
    rw [← natCast_zsmul, obs_zsmul]; push_cast; ring
  have charge : observedLength ψ (∑ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v), Q.2 -
      L.S.card • L.v - ∑ Q ∈ cfg sigma ell L.S M a, Q.2) = 0 := by
    rw [length_sub, length_sub, nsm]
    linarith
  have h := ghost_charge_zero (zero_lt_one.trans expands) nil lengths Dsp hQ hψ c0 _ dead charge
  rw [sub_sub, sub_eq_zero] at h
  have sums : ∑ Q ∈ cfg sigma ell L.S M (a + observedLength ell L.v), Q.2 =
      ∑ Q ∈ cfg sigma ell L.S M a, Q.2 + L.S.card • L.v := by rw [h, add_comm]
  have tel := seg_tel lengths expands L.F L.cap roof0.le (M := M) (x := a)
    (y := a + observedLength ell L.v) (by linarith) la ha (fun x : Fin n → ℤ => x)
  simp only [add_sub_cancel_left] at tel
  exact ⟨sums, by rw [tel, sums, add_sub_cancel_left]⟩

/-- **The weighted window sum is constant along agreements** at a level where the loops are slow:
`loop_area_eq` with `ψ(v) = 0`. -/
theorem charge_window_const (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (L : LoopData sigma beta ell) {ψ : Fin n → ℝ} (ψv : observedLength ψ L.v = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0)
    {M : ℕ} (slowAt : L.SlowAt M) {a₀ a₁ : ℝ} (low : beta^M*L.lo + L.roof < a₀)
    (gap : a₀ + observedLength ell L.v ≤ a₁) (high : a₁ + observedLength ell L.v < beta^M*L.hi)
    (A₀ : Agree sigma ell L.S M L.v a₀) (A₁ : Agree sigma ell L.S M L.v a₁) :
    ∑ Q ∈ seg sigma ell M L.S a₁ (a₁ + observedLength ell L.v), ell Q.1 * observedLength ψ Q.2 =
      ∑ Q ∈ seg sigma ell M L.S a₀ (a₀ + observedLength ell L.v), ell Q.1 * observedLength ψ Q.2 := by
  have v0 := L.v0
  have le : a₀ ≤ a₁ := by linarith
  have zero := kill _ (loop_closed lengths expands L.F L.cap L.roof0.le le v0.le low high A₀ A₁)
    (slowAt a₀ a₁ low le high A₀ A₁)
  have e := loop_area_eq lengths expands L.F L.cap L.roof0.le le v0.le gap low high A₀ A₁ ψ zero
  rw [ψv, zero_mul] at e
  linarith

/-- The integer charge vector of the window `[a, a + ℓ v]`: `Σ_{Q ∈ seg} ψZ(Q.2) e_{Q.1}`. -/
noncomputable def LoopData.chargeVec (L : LoopData sigma beta ell) (M : ℕ) (ψZ : Fin n → ℤ) (a : ℝ) :
    Fin n → ℤ :=
  ∑ Q ∈ seg sigma ell M L.S a (a + observedLength ell L.v), (ψZ ⬝ᵥ Q.2) • (Pi.single Q.1 1 : Fin n → ℤ)

/-- **For `k = 1` the charge vectors of two agreements differ by a multiple of the ghost**:
`ℓ(chargeVec a₁ - chargeVec a₀) = 0` (`charge_window_const`, `ψ = c ψZ`), so the difference lies on
the ghost line `ℤ G₀` (`SplitData.ell_line`). -/
theorem charge_vec_line (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (L : LoopData sigma beta ell) (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {c : ℝ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0) {ψ : Fin n → ℝ}
    (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0) (ψv : observedLength ψ L.v = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0)
    {M : ℕ} (slowAt : L.SlowAt M) {a₀ a₁ : ℝ} (low : beta^M*L.lo + L.roof < a₀)
    (gap : a₀ + observedLength ell L.v ≤ a₁) (high : a₁ + observedLength ell L.v < beta^M*L.hi)
    (A₀ : Agree sigma ell L.S M L.v a₀) (A₁ : Agree sigma ell L.S M L.v a₁) :
    observedLength ell (L.chargeVec M ψZ a₁ - L.chargeVec M ψZ a₀) = 0 ∧
      L.chargeVec M ψZ a₁ - L.chargeVec M ψZ a₀ =
        (ψZ ⬝ᵥ (L.chargeVec M ψZ a₁ - L.chargeVec M ψZ a₀)) • G₀ := by
  have w (a : ℝ) : observedLength ell (L.chargeVec M ψZ a) * c =
      ∑ Q ∈ seg sigma ell M L.S a (a + observedLength ell L.v), ell Q.1 * observedLength ψ Q.2 := by
    unfold LoopData.chargeVec
    rw [obs_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [obs_zsmul, length_single, obs_outer hψ]
    ring
  have e := charge_window_const lengths expands L ψv kill slowAt low gap high A₀ A₁
  have l0 : observedLength ell (L.chargeVec M ψZ a₁ - L.chargeVec M ψZ a₀) = 0 := by
    have h : (observedLength ell (L.chargeVec M ψZ a₁) - observedLength ell (L.chargeVec M ψZ a₀)) * c = 0 := by
      rw [sub_mul, w, w, e, sub_self]
    rw [length_sub]
    exact (mul_eq_zero.mp h).resolve_right c0
  exact ⟨l0, Dsp.ell_line (zero_lt_one.trans expands) nil lengths hQ MG _ l0⟩

/-- **The ghost cycle.** For `k = 1` the ghost is `G₀ = ab u⁺ - ab u⁻` for words `u⁺`, `u⁻`
(`exists_word` on the positive and negative parts). The chain `C₀ = chain u⁺ 0 - chain u⁻ 0` has
closed inflation (`M G₀ = 0`), and neither `C₀` nor `infl 1 C₀` is slow: the shift
`Γ = mon(-ab u⁻) C₀` has `bd Γ = mon G₀ - 1`, so a slow `C₀` would give `ψ(G₀) = 0`
(`ghost_killed`), while `ψ(G₀) = c ≠ 0`. -/
theorem ghost_cycle (letter : Fin n) (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell) {G₀ ψZ : Fin n → ℤ} {ψ : Fin n → ℝ} {c : ℝ}
    (MG : sigma.mat *ᵥ G₀ = 0) (one : ψZ ⬝ᵥ G₀ = 1) (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0) :
    ∃ up um : List (Fin n), ab up - ab um = G₀ ∧
      bd (infl sigma 1 (chain up 0 - chain um 0)) = 0 ∧
      ¬ Slow sigma ell (chain up 0 - chain um 0) ∧
      ¬ Slow sigma ell (infl sigma 1 (chain up 0 - chain um 0)) := by
  obtain ⟨up, hup⟩ := exists_word (fun a => (G₀ a).toNat)
  obtain ⟨um, hum⟩ := exists_word (fun a => (-G₀ a).toNat)
  have diff : ab up - ab um = G₀ := funext fun a => by
    rw [Pi.sub_apply, hup, hum]
    exact Int.toNat_sub_toNat_neg (G₀ a)
  have bdC : bd (chain up 0 - chain um 0) = mon (ab up) - mon (ab um) := by
    rw [bd_sub, bd_chain, bd_chain, zero_add, zero_add]
    abel
  have notSlow : ¬ Slow sigma ell (chain up 0 - chain um 0) := by
    intro slow
    have path : bd (mon (-ab um) • (chain up 0 - chain um 0)) = mon G₀ - 1 := by
      rw [bd_smul, bdC, mul_sub, mon_mul, mon_mul, neg_add_cancel, mon_zero, neg_add_eq_sub, diff]
    have z := ghost_killed hb lengths letter (K := 1) (by rw [pow_one]; exact MG) path
      (slow.smul lengths hb.le _) ψ kill
    rw [obs_outer hψ, one, Int.cast_one, mul_one] at z
    exact c0 z
  have eq : (sigma.mat^1) *ᵥ ab up = (sigma.mat^1) *ᵥ ab um := by
    rw [pow_one, ← sub_eq_zero, ← Matrix.mulVec_sub, diff, MG]
  refine ⟨up, um, diff, ?_, notSlow, fun s => notSlow (Slow.of_infl lengths hb 1 s)⟩
  rw [bd_infl, bdC, map_sub, mu_mon, mu_mon, eq, sub_self]

/-- Every largest family has at least two sheets. -/
def TwoSheets (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) : Prop :=
  ∀ (lo hi : ℝ) (S : Finset (Tile n)), Family sigma beta ell (fun a b => a = b) lo hi S →
    (∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card) → 2 ≤ S.card

/-- **A real trap leaves no one-sheet largest family**: it carries a two-sheet family
(`return_family`). -/
theorem trap_two_sheets (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    TwoSheets sigma beta ell := by
  classical
  intro lo hi S _ largest
  obtain ⟨d,root,i,j,r,s,P,Q,lo',hi',_,_,_,ne,F⟩ := return_family (R := fun a b : Fin n => a = b) lengths hb
    (fun _ => rfl) (fun _ _ h => h.symm) trap (fun a ha z l => trap.noncoin a ha ⟨l,z⟩) o ho real
  have h := largest _ _ _ F
  rwa [Finset.card_pair ne] at h

end LoopSums

section SplitMoments

/-! ## Integer ψ-moments, the Perron projection of chains, and exact charge vectors

`psiMoment ψZ X`: the integer vector `a ↦ Σ_v X_a(v) (ψZ ⬝ᵥ v)`, whose real cast is
`ev (ψZ ⬝ᵥ ·) (X a)`. On closed chains `ℓ(psiMoment) = -Σ ψZ(a) moment_a` and
`ψZ ⬝ᵥ psiMoment = 0` (`ev_bd`, `aug_zero`); for `k = 1` it vanishes on slow closed chains
(`SplitData.ell_line`), and on a loop it is `chargeVec a₀ - chargeVec a₁`, so the charge vectors
of two agreements agree exactly. `SplitData.projLau` maps `mon v ↦ mon (P v)`; `inflⁿ` and, for
`k = 1`, `infl¹` do not see it, so it preserves slowness. `psiMoment_exchange`: the exact
ψ-moment of `chain (W ++ y) D₀ - chain (y ++ W) D₀`. -/

open Matrix Subst

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- The integer ψ-moment of a chain. -/
noncomputable def psiMoment (ψZ : Fin n → ℤ) (X : Fin n → Lau n) : Fin n → ℤ :=
  fun a => ∑ v ∈ (X a).coeff.support, (X a).coeff v * (ψZ ⬝ᵥ v)

theorem psiMoment_cast (ψZ : Fin n → ℤ) (X : Fin n → Lau n) (a : Fin n) :
    ((psiMoment ψZ X a : ℤ) : ℝ) = ev (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ)) (X a) := by
  unfold psiMoment SlowSpan.ev
  simp only [Int.cast_sum, Int.cast_mul]

theorem psiMoment_sub (ψZ : Fin n → ℤ) (X Y : Fin n → Lau n) :
    psiMoment ψZ (X - Y) = psiMoment ψZ X - psiMoment ψZ Y := by
  funext a
  apply Int.cast_injective (α := ℝ)
  simp only [Pi.sub_apply, Int.cast_sub, psiMoment_cast, ev_sub]

/-- **The length of the ψ-moment of a closed chain** (`ev_bd` on `(ψZ ⬝ᵥ v) ℓ(v)`). -/
theorem psiMoment_len (ψZ : Fin n → ℤ) {X : Fin n → Lau n} (ell : Fin n → ℝ) (closed : bd X = 0) :
    observedLength ell (psiMoment ψZ X) = - ∑ a, (ψZ a : ℝ) * moment ell X a := by
  have h := ev_bd (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ) * observedLength ell v) X
  rw [closed, ev_zero] at h
  have e (a : Fin n) : ev (fun v => ((ψZ ⬝ᵥ (Pi.single a 1 + v) : ℤ) : ℝ) * observedLength ell (Pi.single a 1 + v) -
      ((ψZ ⬝ᵥ v : ℤ) : ℝ) * observedLength ell v) (X a) =
      ell a * ((psiMoment ψZ X a : ℤ) : ℝ) + (ψZ a : ℝ) * moment ell X a := by
    have : (fun v : Fin n → ℤ => ((ψZ ⬝ᵥ (Pi.single a 1 + v) : ℤ) : ℝ) * observedLength ell (Pi.single a 1 + v) -
        ((ψZ ⬝ᵥ v : ℤ) : ℝ) * observedLength ell v) =
        fun v => ell a * ((ψZ ⬝ᵥ v : ℤ) : ℝ) + ((ψZ a : ℝ) * observedLength ell v + ((ψZ a : ℝ) * ell a) * 1) := by
      funext v
      simp only [length_add, length_single, dotProduct_add, dotProduct_single]
      push_cast
      ring
    rw [this, ev_linear, ev_linear, ← psiMoment_cast]
    have z : ev (fun _ : Fin n → ℤ => ((ψZ a : ℝ) * ell a) * 1) (X a) = 0 := by
      have := ev_linear (fun _ => 1) (fun _ => 0) ((ψZ a : ℝ) * ell a) (X a)
      simp only [add_zero] at this
      rw [this, aug_zero closed]
      simp [SlowSpan.ev]
    rw [z]
    unfold moment
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib] at h
  unfold observedLength
  linarith

/-- **The ψ-moment of a closed chain is ψZ-neutral** (`ev_bd` on `(ψZ ⬝ᵥ v)²`). -/
theorem psiMoment_dot (ψZ : Fin n → ℤ) {X : Fin n → Lau n} (closed : bd X = 0) :
    ψZ ⬝ᵥ psiMoment ψZ X = 0 := by
  have h := ev_bd (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ)^2) X
  rw [closed, ev_zero] at h
  have e (a : Fin n) : ev (fun v => ((ψZ ⬝ᵥ (Pi.single a 1 + v) : ℤ) : ℝ)^2 - ((ψZ ⬝ᵥ v : ℤ) : ℝ)^2) (X a) =
      2 * ((ψZ a : ℝ) * ((psiMoment ψZ X a : ℤ) : ℝ)) := by
    have : (fun v : Fin n → ℤ => ((ψZ ⬝ᵥ (Pi.single a 1 + v) : ℤ) : ℝ)^2 - ((ψZ ⬝ᵥ v : ℤ) : ℝ)^2) =
        fun v => (2 * (ψZ a : ℝ)) * ((ψZ ⬝ᵥ v : ℤ) : ℝ) + ((ψZ a : ℝ)^2) * 1 := by
      funext v
      simp only [dotProduct_add, dotProduct_single]
      push_cast
      ring
    rw [this, ev_linear, ← psiMoment_cast]
    have z : ev (fun _ : Fin n → ℤ => (ψZ a : ℝ)^2 * 1) (X a) = 0 := by
      have := ev_linear (fun _ => 1) (fun _ => 0) ((ψZ a : ℝ)^2) (X a)
      simp only [add_zero] at this
      rw [this, aug_zero closed]
      simp [SlowSpan.ev]
    rw [z]
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum] at h
  have h' : ((ψZ ⬝ᵥ psiMoment ψZ X : ℤ) : ℝ) = 0 := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    linarith
  exact_mod_cast h'

/-- **For `k = 1` the ψ-moment of a slow closed chain is `0`**: its length is `0` since `ψ = c ψZ`
kills the slow moments, so it lies on `ℤ G₀` (`SplitData.ell_line`), and it is ψZ-neutral. -/
theorem psiMoment_zero_of_slow (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {ψ : Fin n → ℝ} {c : ℝ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0)
    (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0)
    {X : Fin n → Lau n} (closed : bd X = 0) (slow : Slow sigma ell X) : psiMoment ψZ X = 0 := by
  have k := kill X closed slow
  have e : ∑ a, ψ a * moment ell X a = c * ∑ a, (ψZ a : ℝ) * moment ell X a := by
    rw [hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e] at k
  have l0 : observedLength ell (psiMoment ψZ X) = 0 := by
    rw [psiMoment_len ψZ ell closed, (mul_eq_zero.mp k).resolve_left c0, neg_zero]
  rw [Dsp.ell_line hb nil lengths hQ MG _ l0, psiMoment_dot ψZ closed, zero_smul]

/-- The ψ-moment of a tile set. -/
theorem psiMoment_chi (ψZ : Fin n → ℤ) (F : Finset (Tile n)) :
    psiMoment ψZ (chi F) = ∑ Q ∈ F, (ψZ ⬝ᵥ Q.2) • (Pi.single Q.1 1 : Fin n → ℤ) := by
  funext b
  apply Int.cast_injective (α := ℝ)
  rw [psiMoment_cast]
  unfold chi
  simp only [Finset.sum_apply, ev_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  unfold tl
  by_cases h : b = Q.1
  · subst h
    rw [Pi.single_eq_same, ev_mon]
    simp
  · rw [Pi.single_eq_of_ne h, ev_zero]
    simp [h]

/-- Segments split at an intermediate point. -/
theorem seg_sum_split {G : Type*} [AddCommMonoid G] {M : ℕ} {S : Finset (Tile n)} {x y z : ℝ}
    (xy : x ≤ y) (yz : y ≤ z) (f : Tile n → G) :
    ∑ Q ∈ seg sigma ell M S x z, f Q = ∑ Q ∈ seg sigma ell M S x y, f Q + ∑ Q ∈ seg sigma ell M S y z, f Q := by
  classical
  rw [← Finset.sum_union]
  · congr 1
    ext Q
    simp only [Finset.mem_union, mem_seg]
    constructor
    · rintro ⟨r,p,q⟩
      by_cases h : rgt ell Q ≤ y
      · exact Or.inl ⟨r,p,h⟩
      · exact Or.inr ⟨r,not_le.mp h,q⟩
    · rintro (⟨r,p,q⟩ | ⟨r,p,q⟩)
      · exact ⟨r,p,by linarith⟩
      · exact ⟨r,by linarith,q⟩
  · rw [Finset.disjoint_left]
    intro Q p q
    have := (mem_seg.mp p).2.2
    have := (mem_seg.mp q).2.1
    linarith

/-- **The ψ-moment of a loop is the drop of the charge vector**, when `ψZ ⬝ᵥ v = 0`. -/
theorem psiMoment_loop (L : LoopData sigma beta ell) (M : ℕ) (ψZ : Fin n → ℤ) (hv : ψZ ⬝ᵥ L.v = 0)
    {a₀ a₁ : ℝ} (gap : a₀ + observedLength ell L.v ≤ a₁) :
    psiMoment ψZ (loop sigma ell M L.S L.v a₀ a₁) = L.chargeVec M ψZ a₀ - L.chargeVec M ψZ a₁ := by
  have v0 := L.v0
  set f : Tile n → Fin n → ℤ := fun Q => (ψZ ⬝ᵥ Q.2) • (Pi.single Q.1 1 : Fin n → ℤ) with hf
  have c₀ : ∑ Q ∈ copy sigma ell M L.S 0 a₀ a₁, f Q = ∑ Q ∈ seg sigma ell M L.S a₀ a₁, f Q := by
    rw [sum_copy, obs_zero, add_zero, add_zero]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp [shift]
  have c₁ : ∑ Q ∈ copy sigma ell M L.S L.v a₀ a₁, f Q =
      ∑ Q ∈ seg sigma ell M L.S (a₀ + observedLength ell L.v) (a₁ + observedLength ell L.v), f Q := by
    rw [sum_copy]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp [hf, shift, dotProduct_add, hv]
  have s₀ := seg_sum_split (sigma := sigma) (ell := ell) (M := M) (S := L.S) (x := a₀)
    (y := a₀ + observedLength ell L.v) (z := a₁) (by linarith) gap f
  have s₁ := seg_sum_split (sigma := sigma) (ell := ell) (M := M) (S := L.S) (x := a₀ + observedLength ell L.v)
    (y := a₁) (z := a₁ + observedLength ell L.v) gap (by linarith) f
  unfold loop LoopData.chargeVec
  rw [psiMoment_sub, psiMoment_chi, psiMoment_chi]
  change ∑ Q ∈ copy sigma ell M L.S 0 a₀ a₁, f Q - ∑ Q ∈ copy sigma ell M L.S L.v a₀ a₁, f Q =
    ∑ Q ∈ seg sigma ell M L.S a₀ (a₀ + observedLength ell L.v), f Q -
      ∑ Q ∈ seg sigma ell M L.S a₁ (a₁ + observedLength ell L.v), f Q
  rw [c₀, c₁, s₀, s₁]
  abel

/-- **For `k = 1` the charge vectors of two agreements agree exactly**: the loop between them is
slow and closed, so its ψ-moment `chargeVec a₀ - chargeVec a₁` is `0`. -/
theorem charge_vec_eq (expands : 1 < beta) (nil : GhostsDie sigma ell) (lengths : sigma.LengthVec beta ell)
    (L : LoopData sigma beta ell) (Dsp : SplitData sigma) {G₀ ψZ : Fin n → ℤ} {c : ℝ}
    (hQ : 1 - Dsp.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0) {ψ : Fin n → ℝ}
    (hψ : ψ = c • (fun a => (ψZ a : ℝ))) (c0 : c ≠ 0) (ψv : observedLength ψ L.v = 0)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ψ a * moment ell X a = 0)
    {M : ℕ} (slowAt : L.SlowAt M) {a₀ a₁ : ℝ} (low : beta^M*L.lo + L.roof < a₀)
    (gap : a₀ + observedLength ell L.v ≤ a₁) (high : a₁ + observedLength ell L.v < beta^M*L.hi)
    (A₀ : Agree sigma ell L.S M L.v a₀) (A₁ : Agree sigma ell L.S M L.v a₁) :
    psiMoment ψZ (loop sigma ell M L.S L.v a₀ a₁) = L.chargeVec M ψZ a₀ - L.chargeVec M ψZ a₁ ∧
      L.chargeVec M ψZ a₁ = L.chargeVec M ψZ a₀ := by
  have hv : ψZ ⬝ᵥ L.v = 0 := by
    rw [obs_outer hψ] at ψv
    exact_mod_cast (mul_eq_zero.mp ψv).resolve_left c0
  have pl := psiMoment_loop L M ψZ hv gap
  have v0 := L.v0
  have le : a₀ ≤ a₁ := by linarith
  have z := psiMoment_zero_of_slow (zero_lt_one.trans expands) nil lengths Dsp hQ MG hψ c0 kill
    (loop_closed lengths expands L.F L.cap L.roof0.le le v0.le low high A₀ A₁) (slowAt a₀ a₁ low le high A₀ A₁)
  refine ⟨pl, ?_⟩
  rw [z, eq_comm, sub_eq_zero] at pl
  exact pl.symm

/-- **The Perron projection of Laurent polynomials**: `mon v ↦ mon (P v)`. -/
noncomputable def SplitData.projLau (D : SplitData sigma) : Lau n →+* Lau n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (D.P.mulVecLin.toAddMonoidHom)

theorem SplitData.projLau_mon (D : SplitData sigma) (v : Fin n → ℤ) : D.projLau (mon v) = mon (D.P *ᵥ v) := by
  simp [SplitData.projLau, mon]

theorem SplitData.projLau_single (D : SplitData sigma) (v : Fin n → ℤ) (c : ℤ) :
    D.projLau (AddMonoidAlgebra.single v c) = AddMonoidAlgebra.single (D.P *ᵥ v) c := by
  simp [SplitData.projLau]

/-- The Perron projection of a chain. -/
noncomputable def SplitData.projChain (D : SplitData sigma) (X : Fin n → Lau n) : Fin n → Lau n :=
  fun a => D.projLau (X a)

/-- `μ_k` does not see the projection once `Mᵏ P = Mᵏ`. -/
theorem SplitData.mu_projLau (D : SplitData sigma) {k : ℕ} (h : sigma.mat^k * D.P = sigma.mat^k)
    (f : Lau n) : mu sigma k (D.projLau f) = mu sigma k f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [map_sum, SplitData.projLau_single, mu_single]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_mulVec, h]

theorem SplitData.infl_projChain_of (D : SplitData sigma) {k : ℕ} (h : sigma.mat^k * D.P = sigma.mat^k)
    (X : Fin n → Lau n) : infl sigma k (D.projChain X) = infl sigma k X := by
  simp only [infl, SplitData.projChain, D.mu_projLau h]

/-- **`inflⁿ` does not see the Perron projection**: `Mⁿ (1 - P) = 0`. -/
theorem SplitData.infl_projChain (D : SplitData sigma) (X : Fin n → Lau n) :
    infl sigma n (D.projChain X) = infl sigma n X := by
  refine D.infl_projChain_of ?_ X
  have g := D.ghost
  rw [mul_sub, mul_one, sub_eq_zero] at g
  exact g.symm

/-- **The Perron projection preserves slowness**, both ways. -/
theorem SplitData.slow_projChain_iff (D : SplitData sigma) (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n) :
    Slow sigma ell (D.projChain X) ↔ Slow sigma ell X :=
  ⟨fun s => Slow.of_infl lengths hb n (by rw [← D.infl_projChain X]; exact s.inflate n),
    fun s => Slow.of_infl lengths hb n (by rw [D.infl_projChain X]; exact s.inflate n)⟩

/-- **For `k = 1`, `infl¹` does not see the Perron projection**: `M (1 - P) = (M G₀) ψZᵀ = 0`. -/
theorem SplitData.infl_projChain_one (D : SplitData sigma) {G₀ ψZ : Fin n → ℤ}
    (hQ : 1 - D.P = Matrix.vecMulVec G₀ ψZ) (MG : sigma.mat *ᵥ G₀ = 0) (X : Fin n → Lau n) :
    infl sigma 1 (D.projChain X) = infl sigma 1 X := by
  refine D.infl_projChain_of ?_ X
  rw [pow_one]
  refine mat_ext_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec]
  have g := D.ghost_apply hQ x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at g
  have e : D.P *ᵥ x = x - (ψZ ⬝ᵥ x) • G₀ := by rw [← g]; abel
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, MG, smul_zero, sub_zero]

/-- **The Perron projection kills the boundary of the ghost cycle**: `P G₀ = 0`. -/
theorem SplitData.projLau_bd_ghost_cycle (D : SplitData sigma) {G₀ ψZ : Fin n → ℤ}
    (hQ : 1 - D.P = Matrix.vecMulVec G₀ ψZ) (one : ψZ ⬝ᵥ G₀ = 1) {up um : List (Fin n)}
    (diff : ab up - ab um = G₀) : D.projLau (bd (chain up 0 - chain um 0)) = 0 := by
  have bdC : bd (chain up 0 - chain um 0) = mon (ab up) - mon (ab um) := by
    rw [bd_sub, bd_chain, bd_chain, zero_add, zero_add]
    abel
  have PG : D.P *ᵥ G₀ = 0 := by
    have g := D.ghost_apply hQ G₀
    rw [one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at g
    exact g
  have eq : D.P *ᵥ ab up = D.P *ᵥ ab um := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, diff, PG]
  rw [bdC, map_sub, D.projLau_mon, D.projLau_mon, eq, sub_self]

/-- Shifting the start of a chain by `E` adds `(ψZ ⬝ᵥ E)` per letter. -/
theorem ev_psi_chain_shift (ψZ : Fin n → ℤ) (u : List (Fin n)) (D E : Fin n → ℤ) (b : Fin n) :
    ev (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ)) (chain u (D + E) b) =
      ev (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ)) (chain u D b) + ((ψZ ⬝ᵥ E : ℤ) : ℝ) * (ab u b : ℝ) := by
  rw [add_comm D E, ← mon_chain, Pi.smul_apply, smul_eq_mul, ev_mon_mul]
  have e : (fun v : Fin n → ℤ => (((ψZ ⬝ᵥ (E + v)) : ℤ) : ℝ)) =
      fun v => ((ψZ ⬝ᵥ E : ℤ) : ℝ) * (fun _ : Fin n → ℤ => (1 : ℝ)) v + ((ψZ ⬝ᵥ v : ℤ) : ℝ) := by
    funext v
    simp [dotProduct_add]
  rw [e, ev_linear (fun _ => (1 : ℝ)) (fun v => ((ψZ ⬝ᵥ v : ℤ) : ℝ)), ev_chain_one]
  ring

/-- **The exact ψ-moment of the exchange chain** `chain (W ++ y) D₀ - chain (y ++ W) D₀`. -/
theorem psiMoment_exchange (ψZ : Fin n → ℤ) (W y : List (Fin n)) (D₀ : Fin n → ℤ) :
    psiMoment ψZ (chain (W ++ y) D₀ - chain (y ++ W) D₀) = (ψZ ⬝ᵥ ab W) • ab y - (ψZ ⬝ᵥ ab y) • ab W := by
  funext b
  apply Int.cast_injective (α := ℝ)
  rw [psiMoment_cast, chain_append, chain_append]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [ev_sub, ev_add, ev_add, ev_psi_chain_shift, ev_psi_chain_shift]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
  ring

end SplitMoments

section TrapFreedom

/-- **Trap freedom**: no real overlap lies in a trap set. This is the acceptance criterion
consumed by the coincidence, decay and mass-gap layers; each fork (`trapFree_of_moments`,
`no_real_trap_of_det_ne_zero`, `no_real_trap_of_deg_one`) produces it. -/
def TrapFree {n : ℕ} (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) : Prop :=
  ∀ T : Finset (Overlap n), sigma.IsTrapSet beta ell T → ∀ o ∈ T, ¬ sigma.RealOverlap beta ell o

/-- **Trap freedom for every Pisot substitution** whose singular case satisfies the moment
criterion: the full generality of `no_real_trap_all` (any determinant, any factorisation). -/
theorem trapFree_of_moments {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (only_singular : sigma.mat.det = 0 → ∀ φ : Fin n → ℝ,
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) → ∃ c : ℝ, φ = c • ell) :
    TrapFree sigma beta ell :=
  fun _T trap o ho real => no_real_trap_all pisot lengths only_singular trap o ho real

/-- **No real trap for an invertible Pisot substitution** (the `det ≠ 0` fork of
`trapFree_of_moments`; no irreducibility). -/
theorem no_real_trap_of_det_ne_zero {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (det : sigma.mat.det ≠ 0) : TrapFree sigma beta ell :=
  trapFree_of_moments pisot lengths (fun h => absurd h det)

end TrapFreedom

end PisotSpec.SplitSlow

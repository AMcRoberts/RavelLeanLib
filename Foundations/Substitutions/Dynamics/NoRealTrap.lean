import Foundations.Substitutions.Dynamics.LongLoops
import Foundations.Substitutions.Dynamics.RootArithmetic

/-! No real trap.

The moments of the long loops span every direction that the length allows, so every
closed chain is slow. The balanced pair that contains the two tiles of a real trap is
closed and not slow. -/

namespace PisotSpec.NoRealTrap

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem ev_mul_len (f g : Lau n) : ev (observedLength ell) (f*g) =
    ev (observedLength ell) f * ev (fun _ => 1) g + ev (fun _ => 1) f * ev (observedLength ell) g := by
  conv_lhs => rw [expand f, expand g, Finset.sum_mul_sum]
  rw [ev_sum]
  simp only [ev_sum, AddMonoidAlgebra.single_mul_single, ev_single]
  simp only [SlowSpan.ev]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [length_add]
  push_cast
  ring


theorem ev_chain_one (u : List (Fin n)) (D : Fin n → ℤ) (b : Fin n) : ev (fun _ => 1) (chain u D b) = ab u b := by
  induction u generalizing D with
  | nil => simp [chain, ev_zero, ab_nil]
  | cons a u ih =>
    simp only [chain, Pi.add_apply]
    rw [ev_add, ih, ab_cons, Pi.add_apply]
    by_cases h : b = a
    · subst h; rw [Pi.single_eq_same, ev_mon]; simp
    · rw [Pi.single_eq_of_ne h, ev_zero]; simp [h]

theorem obs_expand (φ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (E : Fin n → ℤ) :
    observedLength (fun a => observedLength φ (M *ᵥ Pi.single a 1)) E = observedLength φ (M *ᵥ E) := by
  simp only [observedLength, Matrix.mulVec, dotProduct]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro c _ ne; simp [ne]
  · simp

/-- Moment of an inflated closed chain. -/
theorem moment_infl (lengths : sigma.LengthVec beta ell) (k : ℕ) {X : Fin n → Lau n} (closed : bd X = 0) (φ : Fin n → ℝ) :
    ∑ b, φ b * moment ell (infl sigma k X) b =
      beta^k * ∑ a, observedLength φ ((sigma.mat^k) *ᵥ Pi.single a 1) * moment ell X a := by
  have each (b : Fin n) : moment ell (infl sigma k X) b =
      ∑ a, beta^k * moment ell X a * (ab (sigma.iter k a) b : ℝ) := by
    unfold moment infl
    rw [Finset.sum_apply, ev_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ev_mul_len, ev_mu_len lengths, ev_mu_one, aug_zero closed, zero_mul, add_zero,
      ev_chain_one]
  have col (a : Fin n) : (sigma.mat^k) *ᵥ Pi.single a 1 = ab (sigma.iter k a) := by
    have := ab_flatMap_iter sigma k [a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
    exact this.symm
  simp only [each, Finset.mul_sum, col, observedLength, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A largest nonempty family without a common labelled tile. -/
theorem largest_family (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) :
    ∃ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S ∧ S.Nonempty ∧
      ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card := by
  classical
  obtain ⟨K,bound⟩ := family_bound (R := fun a b : Fin n => a = b) letter pisot lengths (fun _ => rfl)
  let Is : ℕ → Prop := fun k => ∃ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S ∧ S.card = k
  have one : Is 1 := by
    refine ⟨0,ell letter,{(letter,0)},⟨lengths.1 letter,?_,?_⟩,Finset.card_singleton _⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      simp [lft, rgt, observedLength]
    · intro P hP Q hQ ne
      rw [Finset.mem_singleton] at hP hQ
      exact absurd (hP.trans hQ.symm) ne
  have le₁ : 1 ≤ K := by
    obtain ⟨lo,hi,S,F,c⟩ := one
    rw [← c]; exact bound lo hi S F
  obtain ⟨lo,hi,S,F,c⟩ : Is (Nat.findGreatest Is K) := Nat.findGreatest_spec (P := Is) le₁ one
  have ge : 1 ≤ Nat.findGreatest Is K := Nat.le_findGreatest le₁ one
  refine ⟨lo,hi,S,F,Finset.card_pos.mp (by omega),fun lo' hi' S' F' => ?_⟩
  rw [c]
  exact Nat.le_findGreatest (bound _ _ _ F') ⟨lo',hi',S',F',rfl⟩

open Polynomial Module in
/-- **Krylov spanning** on the Perron part (specialized from `RootArithmetic.krylov_spans_of_coprime`). -/
theorem krylov_spans (M : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} {q : ℤ[X]} (hpq : M.charpoly = X ^ k * q)
    (hq0 : q.coeff 0 ≠ 0) (hqirr : Irreducible (q.map (Int.castRingHom ℚ)))
    (u : Fin n → ℚ) (hu0 : u ≠ 0)
    (huQ : (aeval (M.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ))) *ᵥ u = 0)
    (y : Fin n → ℚ)
    (hy : (aeval (M.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ))) *ᵥ y = 0) :
    ∃ g : ℚ[X], y = (aeval (M.map (Int.castRingHom ℚ)) g) *ᵥ u := by
  set MQ := M.map (Int.castRingHom ℚ)
  set Q := q.map (Int.castRingHom ℚ)
  have hchar : MQ.charpoly = X ^ k * Q := by
    rw [Matrix.charpoly_map, hpq, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hQX : IsCoprime (X ^ k) Q := by
    have h1 : IsCoprime (X : ℚ[X]) Q := by
      refine (irreducible_X.coprime_iff_not_dvd.2 ?_)
      intro hd
      apply hq0
      have := X_dvd_iff.1 hd
      simpa [Q, coeff_map] using this
    exact h1.pow_left
  exact PisotSpec.RootArithmetic.krylov_spans_of_coprime MQ hchar hQX hqirr hu0 huQ hy

open Polynomial in
/-- **The orbit of a positive-length vector spans the Perron part**, for every irreducible Perron
factor: `χ = Xᵏ q` with `q(0) ≠ 0`, `q` irreducible over `ℚ`, `β > 0` (no Pisot hypothesis). -/
theorem orbit_kills_perron_of_irreducible {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    {k : ℕ} {q : ℤ[X]} (hpq : sigma.mat.charpoly = X ^ k * q) (hq0 : q.coeff 0 ≠ 0)
    (hqirr : Irreducible (q.map (Int.castRingHom ℚ))) (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell)
    (φ : Fin n → ℝ) (v : Fin n → ℤ) (v0 : 0 < observedLength ell v)
    (van : ∀ i, observedLength φ ((sigma.mat^i) *ᵥ v) = 0) (D : Fin n → ℤ) :
    observedLength φ ((sigma.mat^n) *ᵥ D) = 0 := by
  classical
  have qne : q ≠ 0 := fun h => hq0 (by rw [h, coeff_zero])
  set MQ := sigma.mat.map (Int.castRingHom ℚ) with hMQ
  set Q := q.map (Int.castRingHom ℚ) with hQ
  let cast : (Fin n → ℤ) → (Fin n → ℚ) := fun E a => (E a : ℚ)
  have castMul (A : Matrix (Fin n) (Fin n) ℤ) (E : Fin n → ℤ) :
      cast (A *ᵥ E) = (A.map (Int.castRingHom ℚ)) *ᵥ cast E := by
    funext a
    simp [cast, Matrix.mulVec, dotProduct]
  have castPow (i : ℕ) : (sigma.mat^i).map (Int.castRingHom ℚ) = MQ^i := by
    rw [hMQ]
    exact (Int.castRingHom ℚ).mapMatrix.map_pow sigma.mat i
  have hCH : aeval MQ (X ^ k * Q) = 0 := by
    have : MQ.charpoly = X ^ k * Q := by
      rw [hMQ, Matrix.charpoly_map, hpq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    rw [← this]; exact Matrix.aeval_self_charpoly MQ
  have kn : k ≤ n := by
    have h := congrArg natDegree hpq
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) qne,
      natDegree_X_pow, Fintype.card_fin] at h
    omega
  have hQn : aeval MQ Q * MQ ^ n = 0 := by
    have hpoly : Q * X ^ n = X ^ (n - k) * (X ^ k * Q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel kn, mul_comm]
    have hmat : aeval MQ Q * MQ ^ n =
        aeval MQ ((X : ℚ[X]) ^ (n - k)) * aeval MQ ((X : ℚ[X]) ^ k * Q) := by
      rw [← map_mul, ← hpoly, map_mul, map_pow, aeval_X]
    rw [hmat, hCH, mul_zero]
  let Φ : (Fin n → ℚ) → ℝ := fun x => ∑ a, φ a * (x a : ℝ)
  have Φcast (E : Fin n → ℤ) : Φ (cast E) = observedLength φ E := by
    simp [Φ, cast, observedLength]
  have Φadd (x y : Fin n → ℚ) : Φ (x + y) = Φ x + Φ y := by
    simp only [Φ, Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]
  have Φsmul (c : ℚ) (x : Fin n → ℚ) : Φ (c • x) = (c : ℝ) * Φ x := by
    simp only [Φ, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  set u := MQ^n *ᵥ cast v with hu
  have hu' : u = cast ((sigma.mat^n) *ᵥ v) := by rw [castMul, castPow]
  have huQ : aeval MQ Q *ᵥ u = 0 := by rw [hu, Matrix.mulVec_mulVec, hQn, Matrix.zero_mulVec]
  have hu0 : u ≠ 0 := by
    intro h
    have e := length_pow lengths n v
    have z : (sigma.mat^n) *ᵥ v = 0 := by
      funext a
      have := congrFun (hu'.symm.trans h) a
      simpa [cast] using this
    rw [z, obs_zero] at e
    have := pow_pos hb n
    exact (mul_pos this v0).ne e
  set y := MQ^n *ᵥ cast D with hy
  have hyQ : aeval MQ Q *ᵥ y = 0 := by rw [hy, Matrix.mulVec_mulVec, hQn, Matrix.zero_mulVec]
  obtain ⟨g, hg⟩ := krylov_spans sigma.mat hpq hq0 hqirr u hu0 huQ y hyQ
  have hy' : y = cast ((sigma.mat^n) *ᵥ D) := by rw [hy, castMul, castPow]
  rw [← Φcast, ← hy', hg]
  clear hg
  induction g using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, Matrix.add_mulVec, Φadd, hp, hr, add_zero]
  | monomial i c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
      Φsmul, hu, Matrix.mulVec_mulVec, ← pow_add, ← castPow, ← castMul, Φcast, van, mul_zero]

open Polynomial in
/-- **The orbit of a positive-length vector spans the Perron part** (Pisot form). -/
theorem orbit_kills_perron {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (φ : Fin n → ℝ) (v : Fin n → ℤ) (v0 : 0 < observedLength ell v)
    (van : ∀ i, observedLength φ ((sigma.mat^i) *ᵥ v) = 0) (D : Fin n → ℤ) :
    observedLength φ ((sigma.mat^n) *ᵥ D) = 0 := by
  obtain ⟨k, q, hpq, hq0, hqP⟩ := pisot_split pisot
  exact orbit_kills_perron_of_irreducible hpq hq0
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hqP.1.isPrimitive).1
      (irreducible_of_pisot hqP hq0)) (zero_lt_one.trans pisot.2.1) lengths φ v v0 van D

/-- **A contracted coordinate whose zeros are exactly the ghosts.** For a Pisot matrix with
irrational dominant root there is a contracted eigencoordinate `H` (eigenvalue `0 < ‖λ‖ < 1`) that
vanishes exactly on the vectors of length zero. No irreducibility: the orbit of a vector of
positive length spans the Perron part (`orbit_kills_perron`). Irrationality is needed: for an
integral `β` (Thue–Morse) every other root of `χ_M` is `0`. -/
theorem _root_.PisotSpec.OrderedShiftTurns.contracted_coordinate (sigma : Subst n) {beta : ℝ}
    {ell : Fin n → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta) (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell) :
    ∃ (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ), (∀ D, H (sigma.mat *ᵥ D) = lam * H D) ∧
      ‖lam‖ < 1 ∧ lam ≠ 0 ∧ ∀ D, H D = 0 ↔ observedLength ell D = 0 := by
  classical
  let C := sigma.mat.map (Int.castRingHom ℂ)
  have poly : sigma.mat.charpoly.map (Int.castRingHom ℂ) = C.charpoly :=
    (Matrix.charpoly_map _ _).symm
  obtain ⟨_,_,simple,inner⟩ := id pisot
  rw [poly] at simple inner
  rw [← Polynomial.count_roots] at simple
  -- a contracted root other than `0`: otherwise the trace would be `β`
  obtain ⟨z,hz,ne,z0⟩ : ∃ z ∈ C.charpoly.roots, z ≠ (beta : ℂ) ∧ z ≠ 0 := by
    by_contra! all
    have sum : C.charpoly.roots.sum = beta := by
      rw [← Multiset.filter_add_not (· = (beta : ℂ)) C.charpoly.roots, Multiset.sum_add,
        Multiset.filter_eq', simple, Multiset.replicate_one, Multiset.sum_singleton,
        Multiset.sum_eq_zero fun x hx =>
          all x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2, add_zero]
    have tr := Matrix.trace_eq_sum_roots_charpoly C
    rw [sum] at tr
    have e : C.trace = ((sigma.mat.trace : ℤ) : ℂ) := by
      simp [C, Matrix.trace, Matrix.map_apply]
    rw [e] at tr
    exact irr.ne_int sigma.mat.trace (by exact_mod_cast tr.symm)
  have det : (Matrix.scalar (Fin n) z - C).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots'.mp hz).2
  obtain ⟨η,nonzero,kernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  have left : η ᵥ* C = z • η := by
    rw [Matrix.vecMul_sub, sub_eq_zero] at kernel
    rw [← kernel, Matrix.scalar_apply, Matrix.vecMul_diagonal_const]
    ext i; simp [mul_comm]
  let H : (Fin n → ℤ) →+ ℂ :=
    { toFun := fun D => η ⬝ᵥ (fun i => (D i : ℂ))
      map_zero' := by simp [dotProduct]
      map_add' := fun D E => by simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  have cast (D : Fin n → ℤ) : (fun i => ((sigma.mat *ᵥ D) i : ℂ)) = C *ᵥ fun i => (D i : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct, C]
  have eig (D : Fin n → ℤ) : H (sigma.mat *ᵥ D) = z * H D := by
    change η ⬝ᵥ (fun i => ((sigma.mat *ᵥ D) i : ℂ)) = z * (η ⬝ᵥ fun i => (D i : ℂ))
    rw [cast, Matrix.dotProduct_mulVec, left, smul_dotProduct, smul_eq_mul]
  -- the zeros of `H` contain the ghosts
  have ghostH (D : Fin n → ℤ) (hD : observedLength ell D = 0) : H D = 0 := by
    have h := inflate_pow sigma H z eig n D
    rw [ghosts_die pisot lengths D hD, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n z0)
  -- the real and imaginary parts of `H` are real functionals
  let φr : Fin n → ℝ := fun a => (η a).re
  let φi : Fin n → ℝ := fun a => (η a).im
  have reH (E : Fin n → ℤ) : observedLength φr E = (H E).re := by
    change _ = (η ⬝ᵥ fun i => (E i : ℂ)).re
    simp [observedLength, dotProduct, Complex.re_sum, φr]
  have imH (E : Fin n → ℤ) : observedLength φi E = (H E).im := by
    change _ = (η ⬝ᵥ fun i => (E i : ℂ)).im
    simp [observedLength, dotProduct, Complex.im_sum, φi]
  refine ⟨H,z,eig,inner z hz ne,z0,fun D => ⟨fun hD => ?_,ghostH D⟩⟩
  by_contra hne
  obtain ⟨v,v0,hv⟩ : ∃ v : Fin n → ℤ, 0 < observedLength ell v ∧ H v = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨-D,?_,by rw [map_neg, hD, neg_zero]⟩
      have : observedLength ell (-D) = -observedLength ell D := by
        simp [observedLength, Finset.sum_neg_distrib]
      linarith
    · exact ⟨D,h,hD⟩
  have orbit (i : ℕ) : H ((sigma.mat^i) *ᵥ v) = 0 := by
    rw [inflate_pow sigma H z eig, hv, mul_zero]
  have kr := orbit_kills_perron pisot lengths φr v v0 (fun i => by rw [reH, orbit, Complex.zero_re])
  have ki := orbit_kills_perron pisot lengths φi v v0 (fun i => by rw [imH, orbit, Complex.zero_im])
  apply nonzero
  funext a
  have e : H ((sigma.mat^n) *ᵥ Pi.single a 1) = 0 :=
    Complex.ext (by rw [← reH, kr, Complex.zero_re]) (by rw [← imH, ki, Complex.zero_im])
  rw [inflate_pow sigma H z eig] at e
  have e' := (mul_eq_zero.mp e).resolve_left (pow_ne_zero n z0)
  change (η ⬝ᵥ fun i => ((Pi.single a (1:ℤ) : Fin n → ℤ) i : ℂ)) = 0 at e'
  simpa [dotProduct, Pi.single_apply] using e'

set_option maxHeartbeats 2000000 in
/-- A functional killing the moments of all slow closed chains agrees with a multiple of the
length on the whole `M`-orbit of a loop translation `v` of positive length. -/
theorem only_length_orbit (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) :
    ∃ (c : ℝ) (v : Fin n → ℤ), 0 < observedLength ell v ∧
      ∀ i, observedLength (φ - c • ell) ((sigma.mat^i) *ᵥ v) = 0 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma letter pisot lengths
  obtain ⟨J,fJ,H₁,θ,θ0,θ1,shrink,split⟩ := full_split sigma letter pisot lengths
  let B₁ := cutRadius sigma H₁ θ
  obtain ⟨⟨B₁0,hB₁⟩,contract₁⟩ := contraction_data sigma H₁ θ θ0 θ1 shrink
  obtain ⟨lo,hi,S,F,some,largest⟩ := largest_family letter pisot lengths
  choose c W ψ W0 hψ rep using fun a : Fin n => split (Pi.single a 1)
  have coord (a : Fin n) (E : Fin n → ℤ) : (E a : ℝ) = c a * observedLength ell E + ψ a E := by
    rw [← rep a E]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne; simp [ne]
    · simp
  let c₀ := ∑ a, φ a * c a
  let φ' : Fin n → ℝ := φ - c₀ • ell
  let Wt := ∑ a, |φ a| * W a
  have Wt0 : 0 ≤ Wt := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (W0 a)
  have small (E : Fin n → ℤ) : |observedLength φ' E| ≤ Wt * ‖H₁ E‖ := by
    have e : observedLength φ' E = ∑ a, φ a * ψ a E := by
      have h₁ : observedLength φ' E = ∑ a, φ a * (E a : ℝ) - c₀ * observedLength ell E := by
        simp only [observedLength, φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h₁]
      simp only [coord _ E, mul_add, Finset.sum_add_distrib, c₀, Finset.sum_mul]
      have : ∑ a, φ a * (c a * observedLength ell E) = ∑ a, φ a * c a * observedLength ell E :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Wt, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hψ a E) (abs_nonneg _)
  have kill' (X : Fin n → Lau n) (h₁ : bd X = 0) (h₂ : Slow sigma ell X) : ∑ a, φ' a * moment ell X a = 0 := by
    have e : ∑ a, φ' a * moment ell X a = ∑ a, φ a * moment ell X a - c₀ * ∑ a, ell a * moment ell X a := by
      simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, kill X h₁ h₂, moment_len ell h₁, mul_zero, sub_zero]
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
  obtain ⟨M₁,rows₁⟩ := row_bound S H₁ B₁ (fun m r i => by simpa using hB₁ 0 m r i) (fun N => ⟨_, fun _ hm => contract_le_one sigma H₁ θ0 θ1 contract₁ N hm⟩)
  obtain ⟨v,v0,Hv,loops⟩ := loops_exist lengths expands H Bc cutB decay fin F some cap roof0 M₁
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (4*(1+Bc))).toFinset
  have zshift : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
  have vanish (i : ℕ) : observedLength φ' ((sigma.mat^i) *ᵥ v) = 0 := by
    by_contra ne
    have p0 := abs_pos.mpr ne
    let φi : Fin n → ℝ := fun a => observedLength φ' ((sigma.mat^i) *ᵥ Pi.single a 1)
    have hφi (E : Fin n → ℤ) : observedLength φi E = observedLength φ' ((sigma.mat^i) *ᵥ E) := obs_expand φ' _ E
    obtain ⟨b,hb'⟩ : ∃ b, b = Wt * (1+B₁) := ⟨_,rfl⟩
    have b0 : 0 ≤ b := by rw [hb']; exact mul_nonneg Wt0 (by linarith)
    obtain ⟨q,hq⟩ : ∃ q, q = (2*(b*(observedLength ell v + roof))+1)/|observedLength φ' ((sigma.mat^i) *ᵥ v)| := ⟨_,rfl⟩
    have qe : |observedLength φ' ((sigma.mat^i) *ᵥ v)| * q = 2*(b*(observedLength ell v + roof))+1 := by
      rw [hq]; field_simp
    obtain ⟨M,a₀,a₁,hM,rowH,far,low,high,A₀,A₁⟩ := loops (roof + q + observedLength ell v)
    have q0 : 0 < q := by
      rw [hq]
      refine div_pos ?_ p0
      have := mul_nonneg b0 (add_nonneg v0.le roof0.le)
      linarith
    have le : a₀ ≤ a₁ := by linarith
    have gap : a₀ + observedLength ell v ≤ a₁ := by linarith
    obtain ⟨X,hX⟩ : ∃ X, X = loop sigma ell M S v a₀ a₁ := ⟨_,rfl⟩
    have closed : bd X = 0 := by rw [hX]; exact loop_closed lengths expands F cap roof0.le le v0.le low high A₀ A₁
    have rowShift (m : ℕ) (w : Fin n → ℤ) (T : Tile n) : Row sigma m S w T ↔ Row sigma m S 0 (shift w T) := by
      unfold Row; simp only [zshift]
    have zobs := obs_zero ell (n := n)
    have agree₀ : ∀ C, lft ell C ≤ a₀ → a₀ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₀ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
    have agree₁ : ∀ C, lft ell C ≤ a₁ → a₁ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₁ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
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
    have Hneg : ∀ k, ‖H ((sigma.mat^k) *ᵥ (-v))‖ ≤ 2*(1+Bc) := fun k => by
      rw [Matrix.mulVec_neg, map_neg, norm_neg]; exact Hv k
    have slow : Slow sigma ell X := by
      rw [hX]
      unfold loop
      refine slow_comp lengths expands F largest (U := U) (M := M) (w₁ := 0) (w₂ := v) ?_ ?_ ?_ ?_
      · exact copy_comp cap (by rw [zobs]; linarith) (by rw [zobs]; linarith) (by linarith) high agree₀ agree₁
      · exact copy_comp cap (by linarith) high (by rw [zobs]; linarith) (by rw [zobs]; linarith)
          (fun C h₁ h₂ => (agree₀ C h₁ h₂).symm) (fun C h₁ h₂ => (agree₁ C h₁ h₂).symm)
      · intro k T₂ C r rC h₁ h₂
        refine fine (-v) Hneg k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, zero_sub] at r
        rw [Matrix.mulVec_neg]; exact r
      · intro k T₂ C r rC h₁ h₂
        refine fine v Hv k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, sub_zero] at r
        exact r
    have zero : ∑ a, φi a * moment ell X a = 0 := by
      have h := kill' (infl sigma i X) (by rw [bd_infl, closed, map_zero]) (slow.inflate i)
      rw [moment_infl lengths i closed φ'] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_pos hb i).ne'
    rw [hX] at zero
    have area := loop_area lengths expands F cap roof0.le le v0.le gap low high A₀ A₁ φi (b := b)
      (by
        intro Q hQ
        rw [hφi]
        refine (small _).trans ?_
        rw [hb']
        refine mul_le_mul_of_nonneg_left ?_ Wt0
        obtain ⟨P,hP,p⟩ := hQ
        obtain ⟨y,hy⟩ := first_below lengths hb i Q
        rw [zshift] at p
        exact rows₁ (M+i) (hM.trans (Nat.le_add_right _ _)) (y,(sigma.mat^i) *ᵥ Q.2)
          ⟨P,hP,by rw [zshift]; exact below_trans p hy⟩)
      zero
    rw [hφi] at area
    have card : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr some
    have long : q ≤ a₁ - a₀ - roof := by linarith
    have up := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left long (show (0:ℝ) ≤ S.card by linarith)) p0.le
    have e : |observedLength φ' ((sigma.mat^i) *ᵥ v)| * (S.card * q) = S.card * (2*(b*(observedLength ell v + roof))+1) := by
      rw [← qe]; ring
    rw [e] at up
    exact absurd (by linear_combination up + area + card : (1:ℝ) ≤ 0) (not_le.mpr one_pos)
  exact ⟨c₀,v,v0,vanish⟩

/-- **Only the length kills the slow moments, up to ghosts**, for every Pisot substitution
(`χ = Xᵏ q`, any `k`, any `n`): a functional killing the moments of all slow closed chains agrees
with a multiple of the length on every `Mⁿ`-image. -/
theorem only_length (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) :
    ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat^n) *ᵥ D) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨letter⟩⟩
  · exact ⟨0, fun D => by simp [observedLength]⟩
  · obtain ⟨c, v, v0, vanish⟩ := only_length_orbit letter pisot lengths φ kill
    exact ⟨c, orbit_kills_perron pisot lengths _ v v0 vanish⟩

/-- **The moment criterion**: only multiples of the length kill the moments of all slow closed
chains. It is exactly what makes every closed chain slow (`every_closed_slow`); it holds for every
invertible Pisot substitution (`onlyLength_of_det`), and on a singular factor `Xᵏ` it is a genuine
condition (Thue–Morse fails it, with the neutral charge `(1, -1)`). -/
def OnlyLength (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) : Prop :=
  ∀ φ : Fin n → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
    ∃ c : ℝ, φ = c • ell

/-- The moment criterion for every invertible Pisot substitution: `only_length` and `Mⁿ`
invertible. -/
theorem onlyLength_of_det (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (det : sigma.mat.det ≠ 0) : OnlyLength sigma beta ell := by
  intro φ kill
  obtain ⟨c, hc⟩ := only_length pisot lengths φ kill
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let A : Matrix (Fin n) (Fin n) ℝ := (sigma.mat^n).map (Int.castRingHom ℝ)
  have detA : A.det ≠ 0 := by
    have : A.det = Int.castRingHom ℝ (sigma.mat^n).det := ((Int.castRingHom ℝ).map_det _).symm
    rw [this, Matrix.det_pow]
    simpa using pow_ne_zero n det
  refine Matrix.eq_zero_of_vecMul_eq_zero detA (funext fun j => ?_)
  have h := hc (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  simpa [Matrix.vecMul, dotProduct, A, observedLength] using h

/-- The moment criterion under a faithful length (which forces `det M ≠ 0`). -/
theorem onlyLength_of_faithful (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (faithful : ∀ D, observedLength ell D = 0 → D = 0) :
    OnlyLength sigma beta ell :=
  onlyLength_of_det pisot lengths (det_ne_zero_of_faithful (zero_lt_one.trans pisot.2.1) lengths faithful)

/-- Primitivity of every invertible Pisot substitution. -/
theorem primitive_of_det (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0) :
    sigma.mat.IsPrimitive :=
  sigma.invertiblePisot_isPrimitive ⟨det, beta, pisot⟩

/-- Primitivity under a faithful length (which forces `det M ≠ 0`). -/
theorem primitive_of_faithful (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (faithful : ∀ D, observedLength ell D = 0 → D = 0) :
    sigma.mat.IsPrimitive :=
  primitive_of_det pisot (det_ne_zero_of_faithful (zero_lt_one.trans pisot.2.1) lengths faithful)

/-- **Every closed chain is slow** under the moment criterion, for every Pisot substitution: any
`n`, any determinant; the ghosts of the singular factor die after `n` steps (`ghosts_die`). -/
theorem every_closed_slow (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell) (Z : Fin n → Lau n) (hZ : bd Z = 0) : Slow sigma ell Z := by
  cases n with
  | zero =>
    have : Z = 0 := funext fun a => Fin.elim0 a
    rw [this]; exact slow_zero
  | succ p => exact all_slow_of_annihilator lengths (zero_lt_one.trans pisot.2.1) (ghosts_die pisot lengths) only Z hZ


/-- Signed multiplicity of one tile. -/
noncomputable def co (A : Tile n) (X : Fin n → Lau n) : ℝ := ((X A.1).coeff A.2 : ℝ)

theorem co_add (A : Tile n) (X Y : Fin n → Lau n) : co A (X+Y) = co A X + co A Y := by
  unfold co
  rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  push_cast; ring

theorem co_sub (A : Tile n) (X Y : Fin n → Lau n) : co A (X-Y) = co A X - co A Y := by
  unfold co
  rw [Pi.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  push_cast; ring

theorem co_sum {ι : Type*} (A : Tile n) (s : Finset ι) (f : ι → Fin n → Lau n) : co A (∑ i ∈ s, f i) = ∑ i ∈ s, co A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [co]
  | insert a s hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, co_add, ih]

theorem co_tl (A Q : Tile n) : co A (tl Q) = open Classical in if Q = A then 1 else 0 := by
  classical
  unfold co tl
  by_cases h : A.1 = Q.1
  · rw [h, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases e : Q.2 = A.2
    · have : Q = A := Prod.ext h.symm e
      simp [this]
    · have : Q ≠ A := fun q => e (by rw [q])
      simp [e, this]
  · rw [Pi.single_eq_of_ne h]
    have : Q ≠ A := fun q => h (by rw [q])
    simp [this]

theorem co_chi (A : Tile n) (G : Finset (Tile n)) : co A (chi G) = open Classical in if A ∈ G then 1 else 0 := by
  classical
  unfold chi
  rw [co_sum]
  simp only [co_tl]
  rw [Finset.sum_ite_eq']

theorem card_le_nrm (X : Fin n → Lau n) (G : Finset (Tile n)) (h : ∀ A ∈ G, 1 ≤ co A X) : (G.card : ℝ) ≤ nrm X := by
  classical
  let s : Finset (Fin n → ℤ) := (Finset.univ.biUnion fun b => (X b).coeff.support) ∪ G.image Prod.snd
  have e : nrm X = ∑ A ∈ Finset.univ ×ˢ s, |co A X| := by
    unfold nrm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wt_eq _ _ s]
    · exact Finset.sum_congr rfl fun v _ => by simp [co]
    · exact (Finset.subset_biUnion_of_mem (fun b => (X b).coeff.support) (Finset.mem_univ b)).trans Finset.subset_union_left
  rw [e]
  have sub : G ⊆ Finset.univ ×ˢ s := fun A hA =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA)⟩
  calc (G.card : ℝ) = ∑ A ∈ G, 1 := by simp
    _ ≤ ∑ A ∈ G, |co A X| := Finset.sum_le_sum fun A hA => (h A hA).trans (le_abs_self _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _

/-- An indexed descendant of a specified occurrence is an occurrence
of the literal refinement, including the inflated basepoint. -/
theorem indexed_literal_descendant {σ : Subst n} (k : ℕ) (w : List (Fin n))
    (a : Fin w.length) (base : Fin n → ℤ) (P : Tile n)
    (descendant : Below σ k (w[a.val],base+cut w a.val) P) :
    ∃ b : Fin (w.flatMap (σ.iter k)).length,
      P = ((w.flatMap (σ.iter k))[b.val],σ.mat^k *ᵥ base + cut (w.flatMap (σ.iter k)) b.val) := by
  obtain ⟨b,hb,placed⟩ := descendant
  have bound : st σ k w a.val + b < (w.flatMap (σ.iter k)).length := by
    have e := st_mono σ k w (show a.val+1 ≤ w.length from a.isLt)
    rw [st_step σ k w a.val a.isLt, show st σ k w w.length =
      (w.flatMap (σ.iter k)).length by simp [st]] at e
    exact (Nat.add_lt_add_left hb _).trans_le e
  let idx : Fin (w.flatMap (σ.iter k)).length := ⟨st σ k w a.val+b,bound⟩
  have take := takeAt σ k w a.val a.isLt b hb.le
  have next := takeAt σ k w a.val a.isLt (b+1) hb
  have letter : (w.flatMap (σ.iter k))[st σ k w a.val+b] = (σ.iter k w[a.val])[b] := by
    rw [← add_assoc,List.take_succ_eq_append_getElem bound,List.take_succ_eq_append_getElem hb,
      take,List.append_assoc] at next
    have e := List.append_cancel_left (List.append_cancel_left next)
    simpa using e
  rw [placed]
  refine ⟨idx,Prod.ext letter.symm ?_⟩
  change σ.mat^k *ᵥ (base+cut w a.val) + cut (σ.iter k w[a.val]) b =
    σ.mat^k *ᵥ base + ab ((w.flatMap (σ.iter k)).take (st σ k w a.val+b))
  rw [take,ab_append,ab_flatMap_iter,mulVec_add]
  simp only [cut]
  abel


/-- Unique parent in a window: a tile inside the inflated window of the `i₀`-th tile of a word
has no ancestor at another index of that word. -/
private theorem indexed_window_parent (lengths : sigma.LengthVec beta ell) {D₀ : Fin n → ℤ} {k : ℕ}
    {lo hi : ℝ} (pk : 0 < beta^k) (u : List (Fin n)) (i₀ : Fin u.length)
      (lP : beta^k * lft ell (u[i₀],D₀ + cut u i₀) ≤ beta^k*lo)
      (rP : beta^k*hi ≤ beta^k * rgt ell (u[i₀],D₀ + cut u i₀)) (A : Tile n)
      (b : beta^k*lo < lft ell A) (c : lft ell A < beta^k*hi) (r : Fin u.length)
      (h : A ∈ desc sigma k (u[r],D₀ + cut u r)) : r = i₀ := by
    rw [mem_desc] at h
    obtain ⟨i₁,i₂⟩ := below_inside lengths h
    have lr := lft_lt_rgt lengths A
    have ll (r : Fin u.length) : lft ell (u[r],D₀ + cut u r) = observedLength ell D₀ + pos ell u r := by
      simp only [lft, length_add, pos_cut]
    have rr (r : Fin u.length) : rgt ell (u[r],D₀ + cut u r) = observedLength ell D₀ + pos ell u (r+1) := by
      have := ll r
      rw [pos_succ ell u r r.2]
      unfold rgt lft at *
      simp only [Fin.getElem_fin] at *
      linarith
    rw [ll] at i₁ lP
    rw [rr] at i₂ rP
    have g₁ : observedLength ell D₀ + pos ell u r < observedLength ell D₀ + pos ell u (i₀+1) :=
      lt_of_mul_lt_mul_left (by linarith) pk.le
    have g₂ : observedLength ell D₀ + pos ell u i₀ < observedLength ell D₀ + pos ell u (r+1) :=
      lt_of_mul_lt_mul_left (by linarith) pk.le
    rcases lt_trichotomy r.1 i₀.1 with lt | eq | lt
    · have := pos_mono ell lengths.1 u (Nat.succ_le_of_lt lt)
      rw [Nat.succ_eq_add_one] at this
      linarith
    · exact Fin.ext eq
    · have := pos_mono ell lengths.1 u (Nat.succ_le_of_lt lt)
      rw [Nat.succ_eq_add_one] at this
      linarith

/-- A common descendant `R` of `P` and `Q` at depth `K`, strictly inside the inflated window. -/
def Shared (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (lo hi : ℝ) (K : ℕ) (P Q R : Tile n) : Prop :=
  Below sigma K P R ∧ Below sigma K Q R ∧ beta^K*lo < lft ell R ∧ rgt ell R ≤ beta^K*hi

/-- A slow difference of two words has a common descendant of the two window tiles inside the
window: below a descendant of `P` in the window the difference clears, so the descendant of `P`
there is cancelled, and inside the window only `Q` can cancel it. -/
theorem shared_of_slow (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {lo hi : ℝ} {P Q : Tile n} (room : lo < hi)
    (inP : lft ell P ≤ lo ∧ hi ≤ rgt ell P)
    (inQ : lft ell Q ≤ lo ∧ hi ≤ rgt ell Q)
    {u₁ u₂ : List (Fin n)} {D₀ : Fin n → ℤ}
    (i : Fin u₁.length) (j : Fin u₂.length) (hP : P = (u₁[i],D₀ + cut u₁ i))
    (hQ : Q = (u₂[j],D₀ + cut u₂ j))
    (slow : Slow sigma ell (chain u₁ D₀ - chain u₂ D₀)) :
    ∃ K R, Shared sigma beta ell lo hi K P Q R := by
  classical
  have hb := zero_lt_one.trans expands
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 P.1).trans_le (cap _)
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (3*roof/(hi-lo)) expands
  rw [div_lt_iff₀ (by linarith)] at hk₀
  have p₀ := pow_pos hb k₀
  obtain ⟨Q₀, l₀, x₀, y₀⟩ := below_within lengths (m := k₀) (Q := P) (a := beta^k₀*lo + roof)
    (b := beta^k₀*hi) (by linear_combination mul_le_mul_of_nonneg_left inP.1 p₀.le + roof0)
    (mul_le_mul_of_nonneg_left inP.2 p₀.le) (by linarith)
  obtain ⟨j₀, R, l₁, clear⟩ := slow k₀ Q₀
  have pj := pow_pos hb j₀
  have pK := pow_pos hb (k₀+j₀)
  obtain ⟨i₁, i₂⟩ := below_inside lengths l₁
  have lP : Below sigma (k₀+j₀) P R := below_trans l₀ l₁
  have low : beta^(k₀+j₀)*lo < lft ell R :=
    calc beta^(k₀+j₀)*lo = beta^j₀ * (beta^k₀*lo) := by ring
      _ < beta^j₀ * lft ell Q₀ := mul_lt_mul_of_pos_left (by linarith) pj
      _ ≤ lft ell R := i₁
  have high : rgt ell R ≤ beta^(k₀+j₀)*hi :=
    calc rgt ell R ≤ beta^j₀ * rgt ell Q₀ := i₂
      _ ≤ beta^j₀ * (beta^k₀*hi) := mul_le_mul_of_nonneg_left y₀ pj.le
      _ = beta^(k₀+j₀)*hi := by ring
  have lr := lft_lt_rgt lengths R
  have zero : coef (infl sigma (k₀+j₀) (chain u₁ D₀ - chain u₂ D₀)) R = 0 := by
    by_contra h
    rcases clear R h with c | c <;> linarith
  have coword (u : List (Fin n)) : coef (infl sigma (k₀+j₀) (chain u D₀)) R =
      ∑ r : Fin u.length, if R ∈ desc sigma (k₀+j₀) (u[r],D₀ + cut u r) then 1 else 0 := by
    rw [chain_sum, infl_sum, coef_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [infl_tl lengths, coef_chi]
  rw [infl_sub, sub_eq_add_neg, coef_add, coef_neg, coword, coword] at zero
  refine ⟨k₀+j₀, R, lP, ?_, low, high⟩
  by_contra miss
  have none : ∑ r : Fin u₂.length,
      (if R ∈ desc sigma (k₀+j₀) (u₂[r],D₀ + cut u₂ r) then (1:ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h
    have e : r = j := indexed_window_parent (lo := lo) (hi := hi) lengths pK u₂ j
      (by rw [← hQ]; exact mul_le_mul_of_nonneg_left inQ.1 pK.le)
      (by rw [← hQ]; exact mul_le_mul_of_nonneg_left inQ.2 pK.le) R low (by linarith) r h
    subst e
    rw [← hQ, mem_desc] at h
    exact miss h
  have one : (1:ℤ) ≤ ∑ r : Fin u₁.length,
      if R ∈ desc sigma (k₀+j₀) (u₁[r],D₀ + cut u₁ r) then (1:ℤ) else 0 := by
    have h : (if R ∈ desc sigma (k₀+j₀) (u₁[i],D₀ + cut u₁ i) then (1:ℤ) else 0) = 1 := by
      rw [if_pos]; rw [mem_desc, ← hP]; exact lP
    refine h.symm.le.trans ?_
    exact Finset.single_le_sum
      (f := fun r : Fin u₁.length => if R ∈ desc sigma (k₀+j₀) (u₁[r],D₀ + cut u₁ r) then (1:ℤ) else 0)
      (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  rw [none] at zero
  linarith

/-- The indexed form of `shared_of_slow`: from the depth `K` of one shared window tile `R` on, the
shared tiles are all the descendants of `R`. They come with injective indexed occurrence maps into
both refined words, their absolute placements, and the one-parent facts: in either word the only
parent index whose descendants meet a shared tile is the fixed index (`i` in `u₁`, `j` in `u₂`). -/
theorem indexed_shared (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {lo hi : ℝ} {P Q : Tile n} (room : lo < hi)
    (inP : lft ell P ≤ lo ∧ hi ≤ rgt ell P)
    (inQ : lft ell Q ≤ lo ∧ hi ≤ rgt ell Q)
    {u₁ u₂ : List (Fin n)} {D₀ : Fin n → ℤ}
    (i : Fin u₁.length) (j : Fin u₂.length) (hP : P = (u₁[i],D₀ + cut u₁ i))
    (hQ : Q = (u₂[j],D₀ + cut u₂ j))
    (slow : Slow sigma ell (chain u₁ D₀ - chain u₂ D₀)) :
    ∃ K R, Shared sigma beta ell lo hi K P Q R ∧ ∀ k ≥ K,
      let U := u₁.flatMap (sigma.iter k)
      let V := u₂.flatMap (sigma.iter k)
      ∃ (S : Finset (Tile n)) (a : ↥S → Fin U.length) (b : ↥S → Fin V.length),
        Function.Injective a ∧ Function.Injective b ∧ S = desc sigma (k-K) R ∧
        ∀ t : ↥S,
          Below sigma k P t.val ∧ Below sigma k Q t.val ∧
          beta^k*lo < lft ell t.val ∧ lft ell t.val < beta^k*hi ∧
          t.val = (U[(a t).val],sigma.mat^k *ᵥ D₀ + cut U (a t).val) ∧
          t.val = (V[(b t).val],sigma.mat^k *ᵥ D₀ + cut V (b t).val) ∧
          (∀ r : Fin u₁.length, t.val ∈ desc sigma k (u₁[r],D₀ + cut u₁ r) → r = i) ∧
          (∀ r : Fin u₂.length, t.val ∈ desc sigma k (u₂[r],D₀ + cut u₂ r) → r = j) := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨K, R, sh⟩ := shared_of_slow lengths expands room inP inQ i j hP hQ slow
  obtain ⟨sP, sQ, sl, sr⟩ := sh
  refine ⟨K, R, ⟨sP, sQ, sl, sr⟩, fun k hk => ?_⟩
  intro U V
  have pk := pow_pos hb k
  have p₁ := mul_le_mul_of_nonneg_left inP.1 pk.le
  have p₂ := mul_le_mul_of_nonneg_left inP.2 pk.le
  have q₁ := mul_le_mul_of_nonneg_left inQ.1 pk.le
  have q₂ := mul_le_mul_of_nonneg_left inQ.2 pk.le
  have common (A : Tile n) (ha : A ∈ desc sigma (k-K) R) : Below sigma k P A ∧ Below sigma k Q A ∧
      beta^k*lo < lft ell A ∧ lft ell A < beta^k*hi := by
    have l := (mem_desc _ _ _).mp ha
    have e : K + (k-K) = k := by omega
    obtain ⟨o₁, o₂⟩ := below_inside lengths l
    have pd := pow_pos hb (k-K)
    have split : beta^k = beta^(k-K) * beta^K := by rw [← pow_add, Nat.sub_add_cancel hk]
    have bP := below_trans sP l
    have bQ := below_trans sQ l
    rw [e] at bP bQ
    refine ⟨bP, bQ, ?_, ?_⟩
    · calc beta^k*lo = beta^(k-K) * (beta^K*lo) := by rw [split]; ring
        _ < beta^(k-K) * lft ell R := mul_lt_mul_of_pos_left sl pd
        _ ≤ lft ell A := o₁
    · calc lft ell A < rgt ell A := lft_lt_rgt lengths A
        _ ≤ beta^(k-K) * rgt ell R := o₂
        _ ≤ beta^(k-K) * (beta^K*hi) := mul_le_mul_of_nonneg_left sr pd.le
        _ = beta^k*hi := by rw [split]; ring
  let S := desc sigma (k-K) R
  choose a ha using fun t : ↥S => indexed_literal_descendant (σ := sigma) k u₁ i D₀ t.val
    (by have h := (common t.val t.property).1; rw [hP] at h; exact h)
  choose b hb using fun t : ↥S => indexed_literal_descendant (σ := sigma) k u₂ j D₀ t.val
    (by have h := (common t.val t.property).2.1; rw [hQ] at h; exact h)
  refine ⟨S,a,b,?_,?_,rfl,fun t => ?_⟩
  · intro x y e
    exact Subtype.ext ((ha x).trans (by rw [e]; exact (ha y).symm))
  · intro x y e
    exact Subtype.ext ((hb x).trans (by rw [e]; exact (hb y).symm))
  · obtain ⟨l,r,low,high⟩ := common t.val t.property
    exact ⟨l,r,low,high,ha t,hb t,
      fun r' h => indexed_window_parent lengths pk u₁ i (by rw [← hP]; exact p₁) (by rw [← hP]; exact p₂) t.val low high r' h,
      fun r' h => indexed_window_parent lengths pk u₂ j (by rw [← hQ]; exact q₁) (by rw [← hQ]; exact q₂) t.val low high r' h⟩


/-- Both literal reconstructions of every shared tile retain their parent
indices, absolute position and the two cuts. Distinct tiles remain distinct
in each word, even after repeated letters. -/
theorem indexed_closed_reconstruction (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell)
    (u v : List (Fin n)) (base : Fin n → ℤ) (balance : ab u = ab v)
    (i : Fin u.length) (j : Fin v.length) {lo hi : ℝ} (room : lo < hi)
    (inP : lft ell (u[i],base + cut u i) ≤ lo ∧ hi ≤ rgt ell (u[i],base + cut u i))
    (inQ : lft ell (v[j],base + cut v j) ≤ lo ∧ hi ≤ rgt ell (v[j],base + cut v j)) :
    ∃ K R, Shared sigma beta ell lo hi K (u[i],base + cut u i) (v[j],base + cut v j) R ∧ ∀ k ≥ K,
      let U := u.flatMap (sigma.iter k)
      let V := v.flatMap (sigma.iter k)
      ∃ (S : Finset (Tile n)) (a : ↥S → Fin U.length) (b : ↥S → Fin V.length),
        Function.Injective a ∧ Function.Injective b ∧
        S = desc sigma (k-K) R ∧
        ∀ t : ↥S,
          Below sigma k (u[i],base + cut u i) t.val ∧
          Below sigma k (v[j],base + cut v j) t.val ∧
          beta^k*lo < lft ell t.val ∧ lft ell t.val < beta^k*hi ∧
          t.val = (U[(a t).val],sigma.mat^k *ᵥ base + cut U (a t).val) ∧
          t.val = (V[(b t).val],sigma.mat^k *ᵥ base + cut V (b t).val) ∧
          U[(a t).val] = V[(b t).val] ∧ cut U (a t).val = cut V (b t).val ∧
          cut U ((a t).val+1) = cut V ((b t).val+1) ∧
          (∀ r : Fin u.length, t.val ∈ desc sigma k (u[r],base + cut u r) → r = i) ∧
          (∀ r : Fin v.length, t.val ∈ desc sigma k (v[r],base + cut v r) → r = j) := by
  classical
  have closed : bd (chain u base - chain v base) = 0 := by
    rw [bd_sub,bd_chain,bd_chain,balance,sub_self]
  have slow := every_closed_slow pisot only lengths _ closed
  obtain ⟨K,R,sh,hK⟩ := indexed_shared lengths pisot.2.1 room inP inQ i j rfl rfl slow
  refine ⟨K,R,sh,fun k hk => ?_⟩
  intro U V
  -- the indexed witnesses come from the one widened shared-mass construction
  obtain ⟨S,a,b,ia,ib,mass,hS⟩ := hK k hk
  refine ⟨S,a,b,ia,ib,mass,fun t => ?_⟩
  obtain ⟨l,r,low,high,ea,eb,pu,pv⟩ := hS t
  have eq := ea.symm.trans eb
  have lab : U[(a t).val] = V[(b t).val] := congrArg Prod.fst eq
  have pos : cut U (a t).val = cut V (b t).val := add_left_cancel (congrArg Prod.snd eq)
  refine ⟨l,r,low,high,ea,eb,lab,pos,?_,pu,pv⟩
  unfold cut at pos ⊢
  rw [List.take_succ_eq_append_getElem (a t).isLt,List.take_succ_eq_append_getElem (b t).isLt,
    ab_append,ab_append,lab,pos]


namespace IndexedScalar
/- Ravel Project, various models. Matrix convention and ordered evaluation
from Scalar/BettiDomain and Scalar/PrimitiveRectangleFrame. -/
abbrev Index := Fin 2 ⊕ Fin 2
abbrev Four (R : Type) := Matrix Index Index R
def orderedLinear (D : Fin n → Four ℤ) (w : List (Fin n)) : Four ℤ :=
  (w.map D).sum

def placedLinear (D : Fin n → Four ℤ) (z : Fin n → ℤ) : Four ℤ :=
  ∑ a, z a • D a

theorem placedLinear_add (D : Fin n → Four ℤ) (x y : Fin n → ℤ) :
    placedLinear D (x+y) = placedLinear D x + placedLinear D y := by
  simp only [placedLinear, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem placedLinear_single (D : Fin n → Four ℤ) (a : Fin n) :
    placedLinear D (Pi.single a 1) = D a := by
  classical
  unfold placedLinear
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem placedLinear_ab (D : Fin n → Four ℤ) (w : List (Fin n)) :
    placedLinear D (ab w) = orderedLinear D w := by
  induction w with
  | nil => simp [placedLinear, orderedLinear, ab_nil]
  | cons a w ih => rw [ab_cons,placedLinear_add,placedLinear_single,ih]; rfl

def orderedQuadratic (D : Fin n → Four ℤ) : List (Fin n) → Four ℤ
  | [] => 0
  | a::w => D a * orderedLinear D w + orderedQuadratic D w

theorem orderedLinear_append (D : Fin n → Four ℤ) (u v : List (Fin n)) :
    orderedLinear D (u++v) = orderedLinear D u + orderedLinear D v := by
  simp [orderedLinear, List.sum_append]

theorem orderedQuadratic_append (D : Fin n → Four ℤ) (u v : List (Fin n)) :
    orderedQuadratic D (u++v) = orderedQuadratic D u + orderedQuadratic D v +
      orderedLinear D u * orderedLinear D v := by
  induction u with
  | nil => simp [orderedQuadratic,orderedLinear]
  | cons a u ih =>
    simp only [List.cons_append,orderedQuadratic,orderedLinear_append,ih]
    change _ = _ + (D a + orderedLinear D u) * orderedLinear D v
    simp only [mul_add,add_mul]
    abel

/-- The linear transport of a refined word is the linear transport of the
unrefined word for the refined letter weights `a ↦ orderedLinear D (g a)`. -/
theorem orderedLinear_flatMap (D : Fin n → Four ℤ) (g : Fin n → List (Fin n))
    (w : List (Fin n)) :
    orderedLinear D (w.flatMap g) = orderedLinear (fun a => orderedLinear D (g a)) w := by
  induction w with
  | nil => simp [orderedLinear]
  | cons a w ih =>
    rw [List.flatMap_cons, orderedLinear_append, ih]
    simp only [orderedLinear, List.map_cons, List.sum_cons]

/-- The ordered transport of a refined word: the transports of the blocks, plus
the ordered transport of the unrefined word for the refined letter weights. The
blocks keep their own internal order; only their linear terms meet across blocks. -/
theorem orderedQuadratic_flatMap (D : Fin n → Four ℤ) (g : Fin n → List (Fin n))
    (w : List (Fin n)) :
    orderedQuadratic D (w.flatMap g) =
      (w.map fun a => orderedQuadratic D (g a)).sum +
        orderedQuadratic (fun a => orderedLinear D (g a)) w := by
  induction w with
  | nil => simp [orderedQuadratic]
  | cons a w ih =>
    rw [List.flatMap_cons, orderedQuadratic_append, ih, orderedLinear_flatMap]
    simp only [orderedQuadratic, List.map_cons, List.sum_cons]
    abel

/-- The ordered quadratic coefficient as an additive evaluation of the
signed Laurent chain on the actual placed tiles. -/
noncomputable def orderedPlacedCoefficient (D : Fin n → Four ℤ) :
    (Fin n → Lau n) →+ Four ℤ where
  toFun X := ∑ a, Finsupp.linearCombination ℤ (fun z => placedLinear D z * D a) (X a).coeff
  map_zero' := by simp
  map_add' x y := by simp [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finset.sum_add_distrib]

theorem orderedPlacedCoefficient_tile (D : Fin n → Four ℤ) (a : Fin n) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (Pi.single a (mon z)) = placedLinear D z * D a := by
  classical
  unfold orderedPlacedCoefficient
  change (∑ b, Finsupp.linearCombination ℤ (fun z => placedLinear D z * D b)
    ((Pi.single a (mon z) : Fin n → Lau n) b).coeff) = _
  rw [Finset.sum_eq_single a]
  · simp [mon, AddMonoidAlgebra.coeff_single]
  · intro b _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem orderedPlacedCoefficient_chain (D : Fin n → Four ℤ)
    (w : List (Fin n)) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain w z) =
      orderedQuadratic D w + placedLinear D z * orderedLinear D w := by
  induction w generalizing z with
  | nil => simp [chain,orderedQuadratic,orderedLinear]
  | cons a w ih =>
    rw [chain, map_add, orderedPlacedCoefficient_tile, ih, placedLinear_add, placedLinear_single]
    change _ = _ + placedLinear D z * (D a + orderedLinear D w)
    rw [add_mul,mul_add,orderedQuadratic]
    abel

/-- The order exchange uses signed Laurent multiplicities at a common
basepoint. It retains the ordered term in characteristic two. -/
theorem orderedPlacedCoefficient_exchange (D : Fin n → Four ℤ)
    (W y : List (Fin n)) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain (W++y) z - chain (y++W) z) =
      placedLinear D (ab W) * placedLinear D (ab y) -
        placedLinear D (ab y) * placedLinear D (ab W) := by
  simp only [map_sub,orderedPlacedCoefficient_chain,orderedQuadratic_append,
    orderedLinear_append,placedLinear_ab,mul_add]
  abel

/-- Refinement reads the same letter rule on the same signed support.
The two transported Parikh columns enter in their original order. -/
theorem orderedPlacedCoefficient_refine_exchange (D : Fin n → Four ℤ)
    (σ : Subst n) (k : ℕ) (W y : List (Fin n)) (base : Fin n → ℤ) :
    orderedPlacedCoefficient D (infl σ k (chain (W++y) base - chain (y++W) base)) =
      placedLinear D (σ.mat^k *ᵥ ab W) * placedLinear D (σ.mat^k *ᵥ ab y) -
        placedLinear D (σ.mat^k *ᵥ ab y) * placedLinear D (σ.mat^k *ᵥ ab W) := by
  rw [infl_sub,infl_chain,infl_chain,List.flatMap_append,List.flatMap_append,
    orderedPlacedCoefficient_exchange,ab_flatMap_iter,ab_flatMap_iter]

/-- Base translation of one signed reading: moving the basepoint by `Δ` adds only
the linear term `placedLinear D Δ * orderedLinear D w`. -/
theorem orderedPlacedCoefficient_chain_translate (D : Fin n → Four ℤ)
    (w : List (Fin n)) (z Δ : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain w (z + Δ)) =
      orderedPlacedCoefficient D (chain w z) + placedLinear D Δ * orderedLinear D w := by
  rw [orderedPlacedCoefficient_chain, orderedPlacedCoefficient_chain, placedLinear_add, add_mul]
  abel

/-- The second order of `no_real_trap`: reversed subtraction at any basepoint
(for instance `-ab y`) reads the negative of the first order at any other basepoint. -/
theorem orderedPlacedCoefficient_exchange_reversed (D : Fin n → Four ℤ)
    (W y : List (Fin n)) (z z' : Fin n → ℤ) :
    orderedPlacedCoefficient D (chain (y++W) z' - chain (W++y) z') =
      -orderedPlacedCoefficient D (chain (W++y) z - chain (y++W) z) := by
  rw [orderedPlacedCoefficient_exchange, orderedPlacedCoefficient_exchange, neg_sub]

/-- The same after `k` refinements, before any projection. -/
theorem orderedPlacedCoefficient_refine_exchange_reversed (D : Fin n → Four ℤ)
    (σ : Subst n) (k : ℕ) (W y : List (Fin n)) (base base' : Fin n → ℤ) :
    orderedPlacedCoefficient D (infl σ k (chain (y++W) base' - chain (W++y) base')) =
      -orderedPlacedCoefficient D (infl σ k (chain (W++y) base - chain (y++W) base)) := by
  rw [orderedPlacedCoefficient_refine_exchange, orderedPlacedCoefficient_refine_exchange, neg_sub]

/-- The four signed readings of both orders on the refined words, before projecting:
`chain U z₀`, `chain V z₀` (first order, basepoint `z₀ = M^k base`) and
`chain V (z₀+z)`, `chain U (z₀+z)` (second order, translated by `z = M^k (-ab y)`;
for `base = 0` this is the `-ab y` basepoint of `no_real_trap`).
- Each second-order reading is the first-order one plus its translation term.
- The translation terms agree, because both words carry the same letters.
- So the reversed difference is exactly the negative of the first. -/
theorem four_readings_transport (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ)
    (W y : List (Fin n)) (base : Fin n → ℤ) :
    let U := (W++y).flatMap (σ.iter k)
    let V := (y++W).flatMap (σ.iter k)
    let z₀ := σ.mat^k *ᵥ base
    let z := σ.mat^k *ᵥ (-ab y)
    orderedPlacedCoefficient D (chain U (z₀ + z)) =
        orderedPlacedCoefficient D (chain U z₀) + placedLinear D z * orderedLinear D U ∧
      orderedPlacedCoefficient D (chain V (z₀ + z)) =
        orderedPlacedCoefficient D (chain V z₀) + placedLinear D z * orderedLinear D V ∧
      orderedLinear D U = orderedLinear D V ∧
      orderedPlacedCoefficient D (chain V (z₀ + z) - chain U (z₀ + z)) =
        -orderedPlacedCoefficient D (chain U z₀ - chain V z₀) := by
  intro U V z₀ z
  have tU := orderedPlacedCoefficient_chain_translate D U z₀ z
  have tV := orderedPlacedCoefficient_chain_translate D V z₀ z
  have hlin : orderedLinear D U = orderedLinear D V := by
    rw [← placedLinear_ab, ← placedLinear_ab]
    change placedLinear D (ab ((W++y).flatMap (σ.iter k))) =
      placedLinear D (ab ((y++W).flatMap (σ.iter k)))
    rw [ab_flatMap_iter, ab_flatMap_iter, ab_append, ab_append, add_comm]
  refine ⟨tU, tV, hlin, ?_⟩
  rw [map_sub, map_sub, tU, tV, hlin]
  abel


/-- Keep the original index set. Only the image of the displayed injection
is removed. Coincidence at another occurrence cannot delete it twice. -/
noncomputable def remaining (u : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin u.length) : Fin n → Lau n :=
  ∑ i ∈ Finset.univ \ Finset.univ.image a, tl (u[i],z + cut u i)

theorem restore (u : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin u.length) (inj : Function.Injective a)
    (atTile : ∀ t : ↥S, t.val = (u[(a t).val],z + cut u (a t).val)) :
    remaining u z a + (∑ t : ↥S, tl t.val) = chain u z := by
  classical
  have iden : (∑ t : ↥S, tl t.val) =
      ∑ i ∈ Finset.univ.image a, tl (u[i],z + cut u i) := by
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl fun t _ => congrArg tl (atTile t)
  rw [iden,chain_sum]
  exact Finset.sum_sdiff (Finset.subset_univ _)

/-- The same removal at any basepoint: what remains plus exactly the removed
indexed occurrences (with multiplicity one each) is the whole chain. -/
theorem remaining_add_image (u : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin u.length) :
    remaining u z a + ∑ i ∈ Finset.univ.image a, tl (u[i],z + cut u i) = chain u z := by
  classical
  rw [chain_sum]
  exact Finset.sum_sdiff (Finset.subset_univ _)

/-- Descendants are carried by base translation: translating a parent by `Δ`
translates every depth `k` descendant by `M^k Δ`. -/
theorem mem_desc_translate (k : ℕ) (P A : Tile n) (Δ : Fin n → ℤ) :
    (A.1, sigma.mat^k *ᵥ Δ + A.2) ∈ desc sigma k (P.1, Δ + P.2) ↔ A ∈ desc sigma k P := by
  classical
  unfold desc
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ι, hι⟩
    have h1 := congrArg Prod.fst hι
    refine ⟨ι, Prod.ext h1 ?_⟩
    have h2 := congrArg Prod.snd hι
    simp only [Matrix.mulVec_add, add_assoc] at h2
    exact add_left_cancel h2
  · rintro ⟨ι, rfl⟩
    exact ⟨ι, Prod.ext rfl (by simp only [Matrix.mulVec_add, add_assoc])⟩

/-- Two different words of the same length have a first difference: a common
prefix followed by different letters. -/
theorem first_difference {α : Type*} (l₁ l₂ : List α) (hl : l₁.length = l₂.length)
    (ne : l₁ ≠ l₂) :
    ∃ (a₀ : ℕ) (h₁ : a₀ < l₁.length) (h₂ : a₀ < l₂.length),
      l₁.take a₀ = l₂.take a₀ ∧ l₁[a₀] ≠ l₂[a₀] := by
  classical
  have ex : ∃ a₀, ∃ (h₁ : a₀ < l₁.length) (h₂ : a₀ < l₂.length), l₁[a₀] ≠ l₂[a₀] := by
    by_contra hno
    push Not at hno
    exact ne (List.ext_getElem hl fun b h₁ h₂ => hno b h₁ h₂)
  obtain ⟨a₀, ⟨h₁, h₂, hne⟩, hmin⟩ : ∃ a₀, (∃ (h₁ : a₀ < l₁.length) (h₂ : a₀ < l₂.length),
      l₁[a₀] ≠ l₂[a₀]) ∧ ∀ b < a₀, ¬ ∃ (h₁ : b < l₁.length) (h₂ : b < l₂.length),
        l₁[b] ≠ l₂[b] :=
    ⟨Nat.find ex, Nat.find_spec ex, fun b hb => Nat.find_min ex hb⟩
  refine ⟨a₀, h₁, h₂, List.ext_getElem (by simp only [List.length_take, hl]) ?_, hne⟩
  intro b hb₁ hb₂
  have hb : b < a₀ := by
    rw [List.length_take] at hb₁
    exact lt_of_lt_of_le hb₁ (min_le_left _ _)
  have same := hmin b hb
  push Not at same
  rw [List.getElem_take, List.getElem_take]
  exact same (by omega) (by omega)

/-- The first difference of the ordered transport: after a common prefix the two
ordered quadratics first differ by the prefix linear term times the letter difference. -/
theorem ordered_transport_first_difference (D : Fin n → Four ℤ) (u v : List (Fin n)) (a : ℕ)
    (ha : a < u.length) (hb : a < v.length) (pre : u.take a = v.take a) :
    orderedQuadratic D (u.take (a+1)) - orderedQuadratic D (v.take (a+1)) =
      orderedLinear D (u.take a) * (D u[a] - D v[a]) := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb,
    orderedQuadratic_append, orderedQuadratic_append, ← pre]
  simp only [orderedQuadratic, orderedLinear, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mul_zero, add_zero, mul_sub]
  abel

/-- Across one common occurrence (same letter at the same cut) the difference of
the ordered transports of the two words is the same before and after. The ordered
histories themselves are not assumed equal. -/
theorem ordered_transport_common (D : Fin n → Four ℤ) (U V : List (Fin n)) (a b : ℕ)
    (ha : a < U.length) (hb : b < V.length) (lab : U[a] = V[b]) (pos : cut U a = cut V b) :
    orderedQuadratic D (U.take (a+1)) - orderedQuadratic D (V.take (b+1)) =
      orderedQuadratic D (U.take a) - orderedQuadratic D (V.take b) := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb,
    orderedQuadratic_append, orderedQuadratic_append, lab]
  have e : orderedLinear D (U.take a) = orderedLinear D (V.take b) := by
    rw [← placedLinear_ab, ← placedLinear_ab]
    exact congrArg (placedLinear D) pos
  rw [e]
  abel

/-- The unprojected matrix readings of the ordered prefixes across one common
occurrence: their difference is carried on by the common letter. -/
theorem matrix_transport_common (s : ℤ) (D : Fin n → Four ℤ) (U V : List (Fin n)) (a b : ℕ)
    (ha : a < U.length) (hb : b < V.length) (lab : U[a] = V[b]) :
    ((U.take (a+1)).map fun c => 1 + s • D c).prod -
        ((V.take (b+1)).map fun c => 1 + s • D c).prod =
      (((U.take a).map fun c => 1 + s • D c).prod -
          ((V.take b).map fun c => 1 + s • D c).prod) * (1 + s • D V[b]) := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb,
    List.map_append, List.map_append, List.prod_append, List.prod_append, lab, sub_mul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- The same placed chain, with its left and right endpoint corrections,
feeds both matrix orders. The residual acts on the whole original frame. -/
theorem indexed_exchange (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell)
    (W y : List (Fin n)) (base : Fin n → ℤ)
    (i : Fin (W++y).length) (j : Fin (y++W).length) {lo hi : ℝ} (room : lo < hi)
    (inP : lft ell ((W++y)[i],base + cut (W++y) i) ≤ lo ∧
      hi ≤ rgt ell ((W++y)[i],base + cut (W++y) i))
    (inQ : lft ell ((y++W)[j],base + cut (y++W) j) ≤ lo ∧
      hi ≤ rgt ell ((y++W)[j],base + cut (y++W) j)) :
    ∃ K R, Shared sigma beta ell lo hi K ((W++y)[i],base + cut (W++y) i) ((y++W)[j],base + cut (y++W) j) R ∧
      ∀ k ≥ K,
      let U := (W++y).flatMap (sigma.iter k)
      let V := (y++W).flatMap (sigma.iter k)
      let z := sigma.mat^k *ᵥ base
      let e := sigma.mat^k *ᵥ (-ab y)
      let z' := sigma.mat^k *ᵥ (base + -ab y)
      ∃ (S : Finset (Tile n)) (a : ↥S → Fin U.length) (b : ↥S → Fin V.length),
        Function.Injective a ∧ Function.Injective b ∧
        S = desc sigma (k-K) R ∧
        (∀ t : ↥S, t.val = (U[(a t).val],z + cut U (a t).val) ∧
          t.val = (V[(b t).val],z + cut V (b t).val) ∧
          cut U ((a t).val+1) = cut V ((b t).val+1) ∧
          (∀ ρ : Fin (W++y).length, t.val ∈ desc sigma k ((W++y)[ρ],base + cut (W++y) ρ) → ρ = i) ∧
          (∀ ρ : Fin (y++W).length, t.val ∈ desc sigma k ((y++W)[ρ],base + cut (y++W) ρ) → ρ = j)) ∧
        remaining U z a - remaining V z b =
          infl sigma k (chain (W++y) base - chain (y++W) base) ∧
        (∀ D : Fin n → Four ℤ,
          orderedPlacedCoefficient D (remaining U z a - remaining V z b) =
            placedLinear D (sigma.mat^k *ᵥ ab W) * placedLinear D (sigma.mat^k *ᵥ ab y) -
            placedLinear D (sigma.mat^k *ᵥ ab y) * placedLinear D (sigma.mat^k *ᵥ ab W)) ∧
        -- the second order of `no_real_trap` on the very same `S`: the injections are
        -- swapped, the basepoint is translated by `e = M^k (-ab y)`, the subtraction reversed
        (∀ t : ↥S, (t.val.1, e + t.val.2) = (V[(b t).val],z' + cut V (b t).val) ∧
          (t.val.1, e + t.val.2) = (U[(a t).val],z' + cut U (a t).val) ∧
          z' + cut V ((b t).val+1) = z' + cut U ((a t).val+1) ∧
          (∀ ρ : Fin (y++W).length, (t.val.1, e + t.val.2) ∈
            desc sigma k ((y++W)[ρ],-ab y + (base + cut (y++W) ρ)) → ρ = j) ∧
          (∀ ρ : Fin (W++y).length, (t.val.1, e + t.val.2) ∈
            desc sigma k ((W++y)[ρ],-ab y + (base + cut (W++y) ρ)) → ρ = i)) ∧
        remaining V z' b - remaining U z' a =
          infl sigma k (chain (y++W) (base + -ab y) - chain (W++y) (base + -ab y)) ∧
        ∀ D : Fin n → Four ℤ,
          orderedPlacedCoefficient D (remaining V z' b - remaining U z' a) =
            -orderedPlacedCoefficient D (remaining U z a - remaining V z b) := by
  have balance : ab (W++y) = ab (y++W) := by rw [ab_append,ab_append,add_comm]
  obtain ⟨K,R,sh,hK⟩ := indexed_closed_reconstruction hn pisot only lengths
    (W++y) (y++W) base balance i j room inP inQ
  refine ⟨K,R,sh,fun k hk => ?_⟩
  intro U V z e z'
  obtain ⟨S,a,b,ia,ib,mass,h⟩ := hK k hk
  have left := restore U z a ia (fun t => (h t).2.2.2.2.1)
  have right := restore V z b ib (fun t => (h t).2.2.2.2.2.1)
  have eq : remaining U z a - remaining V z b =
      infl sigma k (chain (W++y) base - chain (y++W) base) := by
    rw [infl_sub,infl_chain,infl_chain]
    change _ = chain U z - chain V z
    rw [← left,← right,add_sub_add_right_eq_sub]
  -- base translation of the same occurrences
  have ze : z' = z + e := by
    show sigma.mat^k *ᵥ (base + -ab y) = sigma.mat^k *ᵥ base + sigma.mat^k *ᵥ (-ab y)
    exact Matrix.mulVec_add _ _ _
  have tr (A : Tile n) (lab : Fin n) (c : Fin n → ℤ) (hA : A = (lab, z + c)) :
      (A.1, e + A.2) = (lab, z' + c) := by
    subst hA
    show (lab, e + (z + c)) = (lab, z' + c)
    rw [ze, show e + (z + c) = z + e + c by abel]
  -- the removed occurrences carry the same letter at the same cut in both words
  have same (w : Fin n → ℤ) (t : ↥S) :
      tl (U[(a t).val], w + cut U (a t).val) = tl (V[(b t).val], w + cut V (b t).val) := by
    obtain ⟨_,_,_,_,_,_,lab,pos,_⟩ := h t
    exact congrArg tl (Prod.ext lab (congrArg (w + ·) pos))
  have img (u : List (Fin n)) (g : ↥S → Fin u.length) (ig : Function.Injective g) :
      ∑ ι ∈ Finset.univ.image g, tl (u[ι], z' + cut u ι) =
        ∑ t : ↥S, tl (u[(g t).val], z' + cut u (g t).val) :=
    (Finset.sum_image ig.injOn).trans (Finset.sum_congr rfl fun _ _ => rfl)
  -- remove exactly the same indexed occurrences at the translated basepoint
  have rev : remaining V z' b - remaining U z' a =
      infl sigma k (chain (y++W) (base + -ab y) - chain (W++y) (base + -ab y)) := by
    have lU := remaining_add_image U z' a
    have lV := remaining_add_image V z' b
    rw [img U a ia] at lU
    rw [img V b ib] at lV
    rw [infl_sub,infl_chain,infl_chain]
    change _ = chain V z' - chain U z'
    rw [← lU, ← lV, Finset.sum_congr rfl fun t _ => same z' t, add_sub_add_right_eq_sub]
  refine ⟨S,a,b,ia,ib,mass,?_,eq,fun D => ?_,fun t => ?_,rev,fun D => ?_⟩
  · intro t
    obtain ⟨_,_,_,_,l,r,_,_,nx,pu,pv⟩ := h t
    exact ⟨l,r,nx,pu,pv⟩
  · rw [eq,orderedPlacedCoefficient_refine_exchange]
  · obtain ⟨_,_,_,_,ea,eb,_,_,nx,pu,pv⟩ := h t
    exact ⟨tr _ _ _ eb, tr _ _ _ ea, congrArg (z' + ·) nx.symm,
      fun ρ hρ => pv ρ
        ((mem_desc_translate k ((y++W)[ρ],base + cut (y++W) ρ) t.val (-ab y)).mp hρ),
      fun ρ hρ => pu ρ
        ((mem_desc_translate k ((W++y)[ρ],base + cut (W++y) ρ) t.val (-ab y)).mp hρ)⟩
  · -- the four signed readings, transported before any projection
    rw [rev, eq, infl_sub, infl_sub, infl_chain, infl_chain, infl_chain, infl_chain,
      Matrix.mulVec_add]
    exact (four_readings_transport D sigma k W y base).2.2.2

theorem orderedLinear_fin (D : Fin n → Four ℤ) (u : List (Fin n)) :
    ∑ i : Fin u.length, D u[i] = orderedLinear D u := by
  unfold orderedLinear
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- The coefficient of the remainder at the actual indexed tiles. The
inherited basepoint term and the cut term are kept separate. -/
theorem remaining_coefficient (D : Fin n → Four ℤ) (u : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin u.length) :
    orderedPlacedCoefficient D (remaining u z a) =
      placedLinear D z * ∑ i ∈ Finset.univ \ Finset.univ.image a, D u[i] +
      ∑ i ∈ Finset.univ \ Finset.univ.image a, placedLinear D (cut u i) * D u[i] := by
  classical
  unfold remaining
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tl, orderedPlacedCoefficient_tile, placedLinear_add, add_mul]

/-- The removed letters are the letters of the displayed tiles. -/
theorem removed_letters (D : Fin n → Four ℤ) (u : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin u.length) (inj : Function.Injective a)
    (atTile : ∀ t : ↥S, t.val = (u[(a t).val],z + cut u (a t).val)) :
    ∑ i ∈ Finset.univ \ Finset.univ.image a, D u[i] + ∑ t : ↥S, D t.val.1 = orderedLinear D u := by
  classical
  have iden : ∑ t : ↥S, D t.val.1 = ∑ i ∈ Finset.univ.image a, D u[i] := by
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl fun t _ => congrArg (fun x : Tile n => D x.1) (atTile t)
  rw [iden, Finset.sum_sdiff (Finset.subset_univ _), orderedLinear_fin]

/-- Inherited basepoint cancellation: both reconstructions remove the same
letters and have the same count, so the basepoint terms agree. -/
theorem remaining_basepoint (D : Fin n → Four ℤ) (U V : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin U.length) (b : ↥S → Fin V.length)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (atU : ∀ t : ↥S, t.val = (U[(a t).val],z + cut U (a t).val))
    (atV : ∀ t : ↥S, t.val = (V[(b t).val],z + cut V (b t).val))
    (balance : ab U = ab V) :
    ∑ i ∈ Finset.univ \ Finset.univ.image a, D U[i] =
      ∑ j ∈ Finset.univ \ Finset.univ.image b, D V[j] := by
  have l := removed_letters D U z a ia atU
  have r := removed_letters D V z b ib atV
  rw [← placedLinear_ab, balance, placedLinear_ab] at l
  exact add_right_cancel (l.trans r.symm)

/-- The four terms of the two remainders: the two basepoint terms cancel,
the two cut terms remain. -/
theorem remaining_residual (D : Fin n → Four ℤ) (U V : List (Fin n)) (z : Fin n → ℤ)
    {S : Finset (Tile n)} (a : ↥S → Fin U.length) (b : ↥S → Fin V.length)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (atU : ∀ t : ↥S, t.val = (U[(a t).val],z + cut U (a t).val))
    (atV : ∀ t : ↥S, t.val = (V[(b t).val],z + cut V (b t).val))
    (balance : ab U = ab V) :
    orderedPlacedCoefficient D (remaining U z a - remaining V z b) =
      ∑ i ∈ Finset.univ \ Finset.univ.image a, placedLinear D (cut U i) * D U[i] -
        ∑ j ∈ Finset.univ \ Finset.univ.image b, placedLinear D (cut V j) * D V[j] := by
  rw [map_sub, remaining_coefficient, remaining_coefficient,
    remaining_basepoint D U V z a b ia ib atU atV balance]
  abel

/-- The indexed exchange read on the residual cut sums at the original
injections. The basepoint has left the formula. -/
theorem indexed_residual_exchange (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell)
    (W y : List (Fin n)) (base : Fin n → ℤ)
    (i : Fin (W++y).length) (j : Fin (y++W).length) {lo hi : ℝ} (room : lo < hi)
    (inP : lft ell ((W++y)[i],base + cut (W++y) i) ≤ lo ∧
      hi ≤ rgt ell ((W++y)[i],base + cut (W++y) i))
    (inQ : lft ell ((y++W)[j],base + cut (y++W) j) ≤ lo ∧
      hi ≤ rgt ell ((y++W)[j],base + cut (y++W) j)) :
    ∃ K R, Shared sigma beta ell lo hi K ((W++y)[i],base + cut (W++y) i) ((y++W)[j],base + cut (y++W) j) R ∧
      ∀ k ≥ K,
      let U := (W++y).flatMap (sigma.iter k)
      let V := (y++W).flatMap (sigma.iter k)
      let z := sigma.mat^k *ᵥ base
      ∃ (S : Finset (Tile n)) (a : ↥S → Fin U.length) (b : ↥S → Fin V.length),
        Function.Injective a ∧ Function.Injective b ∧
        S = desc sigma (k-K) R ∧
        (∀ t : ↥S, t.val = (U[(a t).val],z + cut U (a t).val) ∧
          t.val = (V[(b t).val],z + cut V (b t).val) ∧
          cut U ((a t).val+1) = cut V ((b t).val+1) ∧
          (∀ ρ : Fin (W++y).length, t.val ∈ desc sigma k ((W++y)[ρ],base + cut (W++y) ρ) → ρ = i) ∧
          (∀ ρ : Fin (y++W).length, t.val ∈ desc sigma k ((y++W)[ρ],base + cut (y++W) ρ) → ρ = j)) ∧
        ∀ D : Fin n → Four ℤ,
          ∑ i ∈ Finset.univ \ Finset.univ.image a, placedLinear D (cut U i) * D U[i] -
            ∑ j ∈ Finset.univ \ Finset.univ.image b, placedLinear D (cut V j) * D V[j] =
          placedLinear D (sigma.mat^k *ᵥ ab W) * placedLinear D (sigma.mat^k *ᵥ ab y) -
            placedLinear D (sigma.mat^k *ᵥ ab y) * placedLinear D (sigma.mat^k *ᵥ ab W) := by
  obtain ⟨K,R,sh,hK⟩ := indexed_exchange hn pisot only lengths W y base i j room inP inQ
  refine ⟨K,R,sh,fun k hk => ?_⟩
  intro U V z
  obtain ⟨S,a,b,ia,ib,mass,h,_,coeff,-⟩ := hK k hk
  have balance : ab U = ab V := by
    change ab ((W++y).flatMap (sigma.iter k)) = ab ((y++W).flatMap (sigma.iter k))
    rw [ab_flatMap_iter,ab_flatMap_iter,ab_append,ab_append,add_comm]
  refine ⟨S,a,b,ia,ib,mass,h,fun D => ?_⟩
  rw [← remaining_residual D U V z a b ia ib (fun t => (h t).1) (fun t => (h t).2.1) balance]
  exact coeff D


/-- The letter rule transported by `k` refinements: the inherited
coefficient of a child address `M^k z + ρ` reads `z` through this rule. -/
def transported (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ) (b : Fin n) : Four ℤ :=
  placedLinear D (σ.mat^k *ᵥ Pi.single b 1)

theorem placedLinear_mulVec (D : Fin n → Four ℤ) (M : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    placedLinear D (M *ᵥ z) = placedLinear (fun b => placedLinear D (M *ᵥ Pi.single b 1)) z := by
  have col (b : Fin n) : M *ᵥ Pi.single b 1 = fun a => M a b := by
    funext a
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [col]
  unfold placedLinear
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

theorem placedLinear_transported (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ) (z : Fin n → ℤ) :
    placedLinear D (σ.mat^k *ᵥ z) = placedLinear (transported D σ k) z :=
  placedLinear_mulVec D _ z

theorem iter_column (σ : Subst n) (k : ℕ) (a : Fin n) :
    σ.mat^k *ᵥ Pi.single a 1 = ab (σ.iter k a) := by
  have := ab_flatMap_iter σ k [a]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
  exact this.symm

theorem orderedLinear_iter (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ) (a : Fin n) :
    orderedLinear D (σ.iter k a) = transported D σ k a := by
  unfold transported
  rw [← placedLinear_ab, iter_column]

/-- Triangular recurrence on a placed chain. Each child address `M^k z + ρ`
splits into the inherited term, read by the transported rule at the parent,
and the digit term, the unweighted response of the refined letter. -/
theorem orderedPlacedCoefficient_infl_chain (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ)
    (w : List (Fin n)) (z : Fin n → ℤ) :
    orderedPlacedCoefficient D (infl σ k (chain w z)) =
      orderedPlacedCoefficient (transported D σ k) (chain w z) +
        (w.map fun c => orderedQuadratic D (σ.iter k c)).sum := by
  induction w generalizing z with
  | nil => simp [chain, infl_zero]
  | cons a w ih =>
    rw [chain, infl_add, infl_tile, map_add, map_add, ih,
      orderedPlacedCoefficient_chain D (σ.iter k a) (σ.mat^k *ᵥ z),
      orderedPlacedCoefficient_tile (transported D σ k) a z, orderedLinear_iter,
      placedLinear_transported]
    simp only [List.map_cons, List.sum_cons]
    abel

/-- On the balanced exchange pair the digit terms cancel; only the
inherited coefficient survives. -/
theorem orderedPlacedCoefficient_infl_exchange (D : Fin n → Four ℤ) (σ : Subst n) (k : ℕ)
    (W y : List (Fin n)) (base : Fin n → ℤ) :
    orderedPlacedCoefficient D (infl σ k (chain (W++y) base - chain (y++W) base)) =
      orderedPlacedCoefficient (transported D σ k) (chain (W++y) base - chain (y++W) base) := by
  rw [infl_sub, map_sub, map_sub, orderedPlacedCoefficient_infl_chain,
    orderedPlacedCoefficient_infl_chain, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  abel

/-- The transported rules form the stationary recurrence of the substitution. -/
theorem transported_comp (D : Fin n → Four ℤ) (σ : Subst n) (k l : ℕ) :
    transported (transported D σ k) σ l = transported D σ (k+l) := by
  funext b
  show placedLinear (transported D σ k) (σ.mat^l *ᵥ Pi.single b 1) =
    placedLinear D (σ.mat^(k+l) *ᵥ Pi.single b 1)
  rw [← placedLinear_transported, Matrix.mulVec_mulVec, ← pow_add]

/-- One stationary step in letter coordinates: the transposed incidence. -/
theorem transported_one (D : Fin n → Four ℤ) (σ : Subst n) (b : Fin n) :
    transported D σ 1 b = ∑ a, σ.mat a b • D a := by
  unfold transported placedLinear
  rw [pow_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- The residual cut sums at the original injections equal the inherited
coefficient of the original exchange pair under the transported rule, and the
two digit sums of the reconstructions agree. -/
theorem indexed_inherited_exchange (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell)
    (W y : List (Fin n)) (base : Fin n → ℤ)
    (i : Fin (W++y).length) (j : Fin (y++W).length) {lo hi : ℝ} (room : lo < hi)
    (inP : lft ell ((W++y)[i],base + cut (W++y) i) ≤ lo ∧
      hi ≤ rgt ell ((W++y)[i],base + cut (W++y) i))
    (inQ : lft ell ((y++W)[j],base + cut (y++W) j) ≤ lo ∧
      hi ≤ rgt ell ((y++W)[j],base + cut (y++W) j)) :
    ∃ K R, Shared sigma beta ell lo hi K ((W++y)[i],base + cut (W++y) i) ((y++W)[j],base + cut (y++W) j) R ∧
      ∀ k ≥ K,
      let U := (W++y).flatMap (sigma.iter k)
      let V := (y++W).flatMap (sigma.iter k)
      let z := sigma.mat^k *ᵥ base
      ∃ (S : Finset (Tile n)) (a : ↥S → Fin U.length) (b : ↥S → Fin V.length),
        Function.Injective a ∧ Function.Injective b ∧
        S = desc sigma (k-K) R ∧
        (∀ t : ↥S, t.val = (U[(a t).val],z + cut U (a t).val) ∧
          t.val = (V[(b t).val],z + cut V (b t).val) ∧
          cut U ((a t).val+1) = cut V ((b t).val+1) ∧
          (∀ ρ : Fin (W++y).length, t.val ∈ desc sigma k ((W++y)[ρ],base + cut (W++y) ρ) → ρ = i) ∧
          (∀ ρ : Fin (y++W).length, t.val ∈ desc sigma k ((y++W)[ρ],base + cut (y++W) ρ) → ρ = j)) ∧
        ∀ D : Fin n → Four ℤ,
          (∑ i ∈ Finset.univ \ Finset.univ.image a, placedLinear D (cut U i) * D U[i] -
            ∑ j ∈ Finset.univ \ Finset.univ.image b, placedLinear D (cut V j) * D V[j] =
            orderedPlacedCoefficient (transported D sigma k) (chain (W++y) base - chain (y++W) base)) ∧
          ((W++y).map fun c => orderedQuadratic D (sigma.iter k c)).sum =
            ((y++W).map fun c => orderedQuadratic D (sigma.iter k c)).sum := by
  obtain ⟨K,R,sh,hK⟩ := indexed_exchange hn pisot only lengths W y base i j room inP inQ
  refine ⟨K,R,sh,fun k hk => ?_⟩
  intro U V z
  obtain ⟨S,a,b,ia,ib,mass,h,eq,_⟩ := hK k hk
  have balance : ab U = ab V := by
    change ab ((W++y).flatMap (sigma.iter k)) = ab ((y++W).flatMap (sigma.iter k))
    rw [ab_flatMap_iter,ab_flatMap_iter,ab_append,ab_append,add_comm]
  refine ⟨S,a,b,ia,ib,mass,h,fun D => ⟨?_,?_⟩⟩
  · rw [← remaining_residual D U V z a b ia ib (fun t => (h t).1) (fun t => (h t).2.1) balance, eq,
      orderedPlacedCoefficient_infl_exchange]
  · rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_comm]

section Stationary
variable {r d : ℕ}

/-- Supplied statement: the cleared stationary numerator. -/
theorem reconstructed_stationary_numerator {k : ℕ}
    (originalLift : Matrix (Fin n) (Fin k) ℤ)
    (tiles : Matrix (Fin k) (Fin n) ℤ)
    (Rmap : Matrix (Fin n) (Fin d) ℤ) (H : Matrix (Fin n) (Fin r) ℤ)
    (U : Matrix (Fin r) (Fin n) ℤ) (P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (chart : originalLift*tiles=1+H*U) :
    q • (originalLift*tiles*Rmap)+H*(P-q • (U*Rmap))=q • Rmap+H*P := by
  rw [chart, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
    smul_add]
  abel

/-- Supplied statement: the denominator residue of a stationary chart
intertwines the two transfers. -/
theorem denominator_residue_intertwines {F : Type*} [Field F]
    (C : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin d) (Fin d) ℤ)
    (E P : Matrix (Fin r) (Fin d) ℤ) (q : ℤ)
    (stationary : C*P+q • E=P*B) (vanishes : (q : F)=0) :
    C.map (Int.castRingHom F)*P.map (Int.castRingHom F) =
      P.map (Int.castRingHom F)*B.map (Int.castRingHom F) := by
  ext i j
  have h := congrFun (congrFun stationary i) j
  have e : (((C*P) i j : ℤ) : F) = (((P*B) i j : ℤ) : F) := by
    rw [← h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      vanishes, zero_mul, add_zero]
  simpa [Matrix.mul_apply] using e

end Stationary


/-- Both cuts of a composed index, from the two original `takeAt` identities
at `j` and `j+1`. -/
theorem composed_cuts (σ : Subst n) (k : ℕ) (V : List (Fin n)) {i : ℕ} (hi : i < V.length)
    {j : ℕ} (hj : j < (σ.iter k V[i]).length) :
    cut (V.flatMap (σ.iter k)) (st σ k V i + j) = σ.mat^k *ᵥ cut V i + cut (σ.iter k V[i]) j ∧
    cut (V.flatMap (σ.iter k)) (st σ k V i + (j+1)) =
      σ.mat^k *ᵥ cut V i + cut (σ.iter k V[i]) (j+1) := by
  constructor
  · unfold cut
    rw [takeAt σ k V i hi j hj.le, ab_append, ab_flatMap_iter]
  · unfold cut
    rw [takeAt σ k V i hi (j+1) hj, ab_append, ab_flatMap_iter]

/-- The composed left and right addresses: inherited parent address plus the
child cut, at `j` and at `j+1`. -/
theorem composed_address (σ : Subst n) (m k : ℕ) (P : Tile n) {i : ℕ}
    (hi : i < (σ.iter m P.1).length) {j : ℕ} (hj : j < (σ.iter k (σ.iter m P.1)[i]).length) :
    σ.mat^(m+k) *ᵥ P.2 + cut ((σ.iter m P.1).flatMap (σ.iter k)) (st σ k (σ.iter m P.1) i + j) =
      σ.mat^k *ᵥ (σ.mat^m *ᵥ P.2 + cut (σ.iter m P.1) i) + cut (σ.iter k (σ.iter m P.1)[i]) j ∧
    σ.mat^(m+k) *ᵥ P.2 +
        cut ((σ.iter m P.1).flatMap (σ.iter k)) (st σ k (σ.iter m P.1) i + (j+1)) =
      σ.mat^k *ᵥ (σ.mat^m *ᵥ P.2 + cut (σ.iter m P.1) i) +
        cut (σ.iter k (σ.iter m P.1)[i]) (j+1) := by
  obtain ⟨c,c'⟩ := composed_cuts σ k (σ.iter m P.1) hi hj
  have mv : σ.mat^(m+k) *ᵥ P.2 = σ.mat^k *ᵥ (σ.mat^m *ᵥ P.2) := by
    rw [pow_add, (Commute.pow_pow_self σ.mat m k).eq, ← Matrix.mulVec_mulVec]
  constructor
  · rw [c, mv, Matrix.mulVec_add]; abel
  · rw [c', mv, Matrix.mulVec_add]; abel

/-- `tileAt_spec` read at the index of the tile: its left cut lies at or before
`t` and its right cut after `t`. -/
theorem tileAt_cuts {R : Fin n → Fin n → Prop} {lo hi : ℝ} {S : Finset (Tile n)}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) {P : Tile n} (hP : P ∈ S) :
    ∃ (i : ℕ) (h : i < (sigma.iter m P.1).length),
      tileAt sigma ell m t P =
        ((sigma.iter m P.1)[i], sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ∧
      observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ≤ t ∧
      t < observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) (i+1)) := by
  obtain ⟨⟨i,h,e⟩,l,r⟩ := tileAt_spec lengths hb F h₁ h₂ hP
  refine ⟨i,h,e,?_,?_⟩
  · rw [e] at l
    exact l
  · rw [e] at r
    rw [cut_succ _ i h, ← add_assoc, length_add, length_single]
    exact r

/-- `mem_cfg` read at the index of each current tile, with both cuts. -/
theorem cfg_cuts {R : Fin n → Fin n → Prop} {lo hi : ℝ} {S : Finset (Tile n)}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell R lo hi S) {m : ℕ} {t : ℝ}
    (h₁ : beta^m*lo ≤ t) (h₂ : t < beta^m*hi) {Q : Tile n} (hQ : Q ∈ cfg sigma ell S m t) :
    ∃ P ∈ S, ∃ (i : ℕ) (h : i < (sigma.iter m P.1).length),
      Q = ((sigma.iter m P.1)[i], sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ∧
      observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ≤ t ∧
      t < observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) (i+1)) := by
  obtain ⟨P,hP,⟨i,h,e⟩,l,r⟩ := (mem_cfg lengths hb F h₁ h₂ Q).mp hQ
  refine ⟨P,hP,i,h,e,?_,?_⟩
  · rw [e] at l
    exact l
  · rw [e] at r
    rw [cut_succ _ i h, ← add_assoc, length_add, length_single]
    exact r


/-- `forced_branch` read at the index of its branching tile: the tile whose
right end is the branch point `e` is the `i`-th letter of the depth `m` image of
a member `P`, its left cut lies at or before `t`, and its right cut at `i+1`
reads exactly `e`. -/
theorem forced_branch_cuts {R : Fin n → Fin n → Prop} {lo hi : ℝ} {S : Finset (Tile n)}
    (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta)
    (lengths : sigma.LengthVec beta ell)
    (F : Family sigma beta ell R lo hi S) (some : S.Nonempty) :
    ∃ M, ∀ m, M ≤ m → ∃ (t t' e : ℝ) (v : Fin n → ℤ),
      beta^m*lo < t ∧ t < e ∧ e < beta^m*hi ∧
      (∀ Q, Q ∈ cfg sigma ell S m t ↔ shift v Q ∈ cfg sigma ell S m t') ∧
      (∃ P ∈ S, ∃ (i : ℕ) (h : i < (sigma.iter m P.1).length),
        ((sigma.iter m P.1)[i], sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ∈
          cfg sigma ell S m t ∧
        observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) i) ≤ t ∧
        observedLength ell (sigma.mat^m *ᵥ P.2 + cut (sigma.iter m P.1) (i+1)) = e) ∧
      ¬ ∀ Q, Q ∈ cfg sigma ell S m e ↔ shift v Q ∈ cfg sigma ell S m (e + observedLength ell v) := by
  obtain ⟨M, hM⟩ := forced_branch letter hn pisot irr lengths F some
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨t,t',e,v,a,b,c,_,_,_,sh,_,⟨Q,hQ,hr⟩,nb⟩ := hM m hm
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨P,hP,i,h,eQ,l,_⟩ := cfg_cuts lengths hb F a.le (b.trans c) hQ
  refine ⟨t,t',e,v,a,b,c,sh,⟨P,hP,i,h,by rwa [eQ] at hQ,l,?_⟩,nb⟩
  rw [eQ] at hr
  rw [cut_succ _ i h, ← add_assoc, length_add, length_single]
  exact hr

end IndexedScalar

/-- Two free tiles inside two words of equal count make the difference not slow. -/
theorem not_slow (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ} {P Q : Tile n} (ne : P ≠ Q)
    (F : Family sigma beta ell (fun a b => a = b) lo hi (open Classical in {P,Q})) {u₁ u₂ : List (Fin n)} {D₀ : Fin n → ℤ}
    (i : Fin u₁.length) (j : Fin u₂.length) (hP : P = (u₁[i],D₀ + cut u₁ i)) (hQ : Q = (u₂[j],D₀ + cut u₂ j)) :
    ¬ Slow sigma ell (chain u₁ D₀ - chain u₂ D₀) := by
  classical
  intro slow
  obtain ⟨K, R, a, h, b, c⟩ := shared_of_slow lengths expands F.room
    (F.inside P (Finset.mem_insert_self _ _))
    (F.inside Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) i j hP hQ slow
  exact F.free P (Finset.mem_insert_self _ _) Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne K R R
    a h b (by linarith [lft_lt_rgt lengths R]) rfl rfl

/-- There is no real trap: no finite closed set of noncoincident overlaps contains
an overlap realised by a return in the source. All alphabets of size at least two,
units and nonunits. -/
theorem no_real_trap (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (only : OnlyLength sigma beta ell)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have expands := pisot.2.1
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
      (every_closed_slow pisot only lengths _ closed)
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
      (every_closed_slow pisot only lengths _ closed)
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

/-- The statement of the Pisot conjecture in trap form, for every alphabet. -/
theorem pisot_conjecture : PisotConjectureTrap := by
  classical
  rintro n σ ⟨det,_⟩ ⟨β,ℓ,pisot,lengths,T,⟨o,ho,real⟩,noncoin,closed⟩
  have trap : σ.IsTrapSet β ℓ T := ⟨fun o ho => (noncoin o ho).1,fun o ho => (noncoin o ho).2,closed⟩
  by_cases hn : 2 ≤ n
  · exact no_real_trap hn pisot (onlyLength_of_det pisot lengths det) lengths trap o ho real
  · -- with at most one letter every offset of a real overlap is zero
    obtain ⟨k,a,i,j,r,s,hi,hj,hr,hs,_,_,_,off,ov⟩ := real
    have n1 : n = 1 := by have := a.2; omega
    subst n1
    have one (x : Fin 1) : x = 0 := Subsingleton.elim _ _
    have len (w : List (Fin 1)) (q : ℕ) (hq : q ≤ w.length) : pos ℓ w q = q * ℓ 0 := by
      induction q with
      | zero => simp [pos]
      | succ q ih =>
        rw [pos_succ ℓ w q (by omega), ih (by omega), one w[q]]
        push_cast; ring
    rw [len _ _ hj.le, len _ _ hr.le, len _ _ hs.le, len _ _ hi.le] at off
    have l0 := lengths.1 0
    obtain ⟨o₁,o₂⟩ := ov
    rw [one o.1, off] at o₁
    rw [one o.2.1, off] at o₂
    have e : ((j:ℝ) * ℓ 0 - (r * ℓ 0 - s * ℓ 0) - i * ℓ 0) = (((j:ℤ) - (r - s) - i : ℤ) : ℝ) * ℓ 0 := by push_cast; ring
    rw [e] at o₁ o₂ off
    have u₁ : (((j:ℤ) - (r - s) - i : ℤ) : ℝ) < 1 := by
      by_contra! ge
      have := mul_le_mul_of_nonneg_right ge l0.le
      linarith
    have u₂ : (-1:ℝ) < (((j:ℤ) - (r - s) - i : ℤ) : ℝ) := by
      by_contra! le
      have := mul_le_mul_of_nonneg_right le l0.le
      linarith
    have z : ((j:ℤ) - (r - s) - i : ℤ) = 0 := by
      have a₁ : ((j:ℤ) - (r - s) - i : ℤ) < 1 := by exact_mod_cast u₁
      have a₂ : (-1:ℤ) < ((j:ℤ) - (r - s) - i : ℤ) := by exact_mod_cast u₂
      omega
    refine (noncoin o ho).2 ⟨by rw [one o.1, one o.2.1],?_⟩
    rw [off, z]; simp

end PisotSpec.NoRealTrap

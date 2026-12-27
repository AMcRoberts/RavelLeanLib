import Foundations.Substitutions.Dynamics.ChainArity

/-! # Ghost moments

For a Pisot substitution of any letter count and any singular order, the slow closed chains
already detect every moment direction that survives `M ^ n`
(`ChainSpeed.slow_length_multiple`). What is left for trap freedom is the ghost
directions: the functionals `ν` that vanish on `M ^ n`. This file isolates that remainder and
gives the moment calculus that feeds it.

* `moment_infl_any`: the moment of the inflation of an arbitrary chain (closed or not). Besides the
  term `β ^ k · ν (M ^ k ·)` of `NoRealTrap.moment_infl`, the net tile count of the chain
  contributes through the moments of the supertiles.
* `moment_commutator`: the commutator chain `[u, v] = chain (u ++ v) - chain (v ++ u)` is closed,
  and its `φ`-moment is the area form `ℓ(u) φ(v) - ℓ(v) φ(u)`.
* `trapFree_of_ghost_moments`: trap freedom follows once every ghost functional that kills
  the slow moments is a multiple of the length. No unit, no irreducibility, no split, any
  number of letters and any singular order.
* `trapFree_of_collisions`: word collisions `σ ^ k (u) = σ ^ k (v)` give dead commutators, so
  trap freedom holds whenever the collisions see the ghost functionals.
* `trapFree_of_slow_ghost_paths`: the general form. Any slow chain whose boundary lies in the
  ghost ideal closes up by a dead filling into a slow closed chain whose moment is `-ℓ(a)` times
  the ghost functional of its net tile count; trap freedom holds once these net counts see every
  ghost functional.
* `trapFree_of_slow_ghost_pairs`: the common form. A pair of words whose abelianizations agree
  after some `M ^ j` and whose edge `chain u - chain v` is slow has a slow commutator
  (`slow_commutatorChain_of_ghost_pair`), whose moment is the area form; trap freedom holds once
  these area forms see every ghost functional.
* `trapFree_of_ghost_edges`: a slow pair of words whose abelianizations agree after `M ^ j`
  inflates to a slow closed chain; its moment is the pulled moment plus the count-weighted
  supertile moment (`ghost_edge_moment`). -/

namespace PisotSpec.GhostMoment

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary
open TileChains SlowSpan UnmatchedDecay RecurrentLoops LongLoops NoRealTrap SplitSlow ChainSpeed
open BigOperators

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem moment_apply (X : Fin n → Lau n) (b : Fin n) :
    moment ell X b = ev (observedLength ell) (X b) := rfl

theorem moment_sub (X Y : Fin n → Lau n) (b : Fin n) :
    moment ell (X - Y) b = moment ell X b - moment ell Y b := by
  simp only [moment_apply, Pi.sub_apply, ev_sub]

theorem moment_add (X Y : Fin n → Lau n) (b : Fin n) :
    moment ell (X + Y) b = moment ell X b + moment ell Y b := by
  simp only [moment_apply, Pi.add_apply, ev_add]

/-- Translating a chain shifts its moment by its tile count times the translation length. -/
theorem moment_mon_smul (w : Fin n → ℤ) (C : Fin n → Lau n) (b : Fin n) :
    moment ell (mon w • C) b = observedLength ell w * ev (fun _ => 1) (C b) + moment ell C b := by
  rw [moment_apply, moment_apply, Pi.smul_apply, smul_eq_mul, ev_mul_len, ev_mon, ev_mon, one_mul]

theorem col_iter (k : ℕ) (a : Fin n) : (sigma.mat ^ k) *ᵥ Pi.single a 1 = ab (sigma.iter k a) := by
  have := ab_flatMap_iter sigma k [a]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
  exact this.symm

/-- **Moment of an inflated chain, closed or not.** -/
theorem moment_infl_any (lengths : sigma.LengthVec beta ell) (k : ℕ) (X : Fin n → Lau n)
    (φ : Fin n → ℝ) :
    ∑ b, φ b * moment ell (infl sigma k X) b =
      beta ^ k * ∑ a, observedLength φ ((sigma.mat ^ k) *ᵥ Pi.single a 1) * moment ell X a +
        ∑ a, ev (fun _ => 1) (X a) * ∑ b, φ b * moment ell (chain (sigma.iter k a) 0) b := by
  have each (b : Fin n) : moment ell (infl sigma k X) b =
      ∑ a, (beta ^ k * moment ell X a * (ab (sigma.iter k a) b : ℝ) +
        ev (fun _ => 1) (X a) * moment ell (chain (sigma.iter k a) 0) b) := by
    rw [moment_apply]
    unfold infl
    rw [Finset.sum_apply, ev_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ev_mul_len, ev_mu_len lengths, ev_mu_one, ev_chain_one,
      moment_apply, moment_apply]
  simp only [each, col_iter, observedLength, Finset.mul_sum, Finset.sum_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The commutator chain of two words. -/
noncomputable def commutatorChain (u v : List (Fin n)) : Fin n → Lau n :=
  chain (u ++ v) 0 - chain (v ++ u) 0

theorem bd_commutatorChain (u v : List (Fin n)) : bd (commutatorChain u v) = 0 := by
  rw [commutatorChain, bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab u)]
  simp

theorem infl_commutatorChain (k : ℕ) (u v : List (Fin n)) :
    infl sigma k (commutatorChain u v) =
      commutatorChain (u.flatMap (sigma.iter k)) (v.flatMap (sigma.iter k)) := by
  rw [commutatorChain, commutatorChain, infl_sub, infl_chain, infl_chain, List.flatMap_append,
    List.flatMap_append, Matrix.mulVec_zero]

/-- **The moment of a commutator is the area form** `ℓ(u) φ(v) - ℓ(v) φ(u)`. -/
theorem moment_commutator (u v : List (Fin n)) (φ : Fin n → ℝ) :
    ∑ b, φ b * moment ell (commutatorChain u v) b =
      observedLength ell (ab u) * observedLength φ (ab v) -
        observedLength ell (ab v) * observedLength φ (ab u) := by
  have split (x y : List (Fin n)) : chain (x ++ y) 0 = chain x 0 + mon (ab x) • chain y 0 := by
    rw [chain_append, mon_chain, add_zero, zero_add]
  have each (b : Fin n) : moment ell (commutatorChain u v) b =
      observedLength ell (ab u) * (ab v b : ℝ) - observedLength ell (ab v) * (ab u b : ℝ) := by
    rw [commutatorChain, moment_sub, split, split, moment_add, moment_add, moment_mon_smul,
      moment_mon_smul, ev_chain_one, ev_chain_one]
    ring
  simp only [each, observedLength, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => by ring
  · exact Finset.sum_congr rfl fun b _ => by ring

/-- A chain with a vanishing inflation is slow. -/
theorem slow_of_infl_eq_zero (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (k : ℕ)
    {X : Fin n → Lau n} (h : infl sigma k X = 0) : Slow sigma ell X :=
  Slow.of_infl lengths hb k (by rw [h]; exact slow_zero)

/-- **Trap freedom from the ghost moments**, for every letter count and every singular order:
the slow closed chains see every direction that survives `M ^ n`, so it suffices that every
functional vanishing on `M ^ n` and killing the slow moments is a multiple of the length. -/
theorem trapFree_of_ghost_moments (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, ν a * moment ell X a = 0) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  refine trapFree_of_moments pisot lengths fun _ φ kill => ?_
  obtain ⟨c, hc⟩ := only_length pisot lengths φ kill
  obtain ⟨c', hc'⟩ := seen (φ - c • ell) hc fun X hX hs => by
    have h1 := kill X hX hs
    have h2 := moment_len ell hX
    have e : ∑ a, (φ - c • ell) a * moment ell X a =
        ∑ a, φ a * moment ell X a - c * ∑ a, ell a * moment ell X a := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [e, h1, h2, mul_zero, sub_zero]
  refine ⟨c + c', ?_⟩
  rw [add_smul, ← hc']
  abel

/-- **Trap freedom from word collisions.** A collision `σ ^ k (u) = σ ^ k (v)` makes the commutator
`[u, v]` dead, hence slow, with moment the area form of `(ab u, ab v)`; so trap freedom holds as
soon as the collisions see every ghost functional. Any letter count, any singular order. -/
theorem trapFree_of_collisions (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ (k : ℕ) (u v : List (Fin n)), u.flatMap (sigma.iter k) = v.flatMap (sigma.iter k) →
        observedLength ell (ab u) * observedLength ν (ab v) =
          observedLength ell (ab v) * observedLength ν (ab u)) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  refine trapFree_of_ghost_moments pisot lengths fun ν hν kill => seen ν hν fun k u v hcol => ?_
  have dead : infl sigma k (commutatorChain u v) = 0 := by
    rw [infl_commutatorChain, hcol, commutatorChain, sub_self]
  have h := kill _ (bd_commutatorChain u v) (slow_of_infl_eq_zero lengths hb k dead)
  rw [moment_commutator] at h
  linarith

/-- The supertile moment weight of a letter. -/
noncomputable def tileMoment (sigma : Subst n) (ell : Fin n → ℝ) (k : ℕ) (ν : Fin n → ℝ)
    (a : Fin n) : ℝ :=
  ∑ b, ν b * moment ell (chain (sigma.iter k a) 0) b

/-- **Ghost edges.** Two words whose abelianizations agree after `M ^ j` span a chain whose
`j`-th inflation is closed; its moment is the `M ^ j`-pulled moment plus the count-weighted
supertile moment. -/
theorem ghost_edge_moment (lengths : sigma.LengthVec beta ell) (j : ℕ) (ν : Fin n → ℝ)
    (u v : List (Fin n)) :
    ∑ b, ν b * moment ell (infl sigma j (chain u 0 - chain v 0)) b =
      beta ^ j * ∑ a, observedLength ν ((sigma.mat ^ j) *ᵥ Pi.single a 1) *
          moment ell (chain u 0 - chain v 0) a +
        ∑ a, ((ab u a - ab v a : ℤ) : ℝ) * tileMoment sigma ell j ν a := by
  rw [moment_infl_any lengths]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.sub_apply, ev_sub, ev_chain_one, ev_chain_one, tileMoment]
  push_cast
  ring

theorem bd_infl_ghost_edge (j : ℕ) (u v : List (Fin n))
    (h : (sigma.mat ^ j) *ᵥ ab u = (sigma.mat ^ j) *ᵥ ab v) :
    bd (infl sigma j (chain u 0 - chain v 0)) = 0 := by
  rw [bd_infl, bd_sub, bd_chain, bd_chain]
  simp only [zero_add, map_sub, mu_mon, h, sub_self]

/-- **Trap freedom from slow ghost edges.** Any letter count, any singular order, any level. -/
theorem trapFree_of_ghost_edges (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ (j : ℕ) (u v : List (Fin n)), (sigma.mat ^ j) *ᵥ ab u = (sigma.mat ^ j) *ᵥ ab v →
        Slow sigma ell (chain u 0 - chain v 0) →
        beta ^ j * ∑ a, observedLength ν ((sigma.mat ^ j) *ᵥ Pi.single a 1) *
            moment ell (chain u 0 - chain v 0) a +
          ∑ a, ((ab u a - ab v a : ℤ) : ℝ) * tileMoment sigma ell j ν a = 0) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  refine trapFree_of_ghost_moments pisot lengths fun ν hν kill => seen ν hν fun j u v h slow => ?_
  rw [← ghost_edge_moment lengths j ν u v]
  exact kill _ (bd_infl_ghost_edge j u v h) (slow.inflate j)

theorem commutatorChain_eq_of_ab_eq (u v : List (Fin n)) (h : ab u = ab v) :
    commutatorChain u v = (1 - mon (ab u)) • (chain u 0 - chain v 0) := by
  have split (x y : List (Fin n)) : chain (x ++ y) 0 = chain x 0 + mon (ab x) • chain y 0 := by
    rw [chain_append, mon_chain, add_zero, zero_add]
  rw [commutatorChain, split, split, ← h, sub_smul, one_smul, smul_sub]
  abel

/-- **A slow ghost pair has a slow commutator.** If the abelianizations of `u` and `v` agree after
`M ^ j`, the `j`-th inflation of `[u, v]` is the bigon of `σ ^ j (u)` and `σ ^ j (v)` times a
monomial binomial, so `[u, v]` is as slow as the edge `chain u - chain v`. -/
theorem slow_commutatorChain_of_ghost_pair (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (j : ℕ) {u v : List (Fin n)}
    (h : (sigma.mat ^ j) *ᵥ ab u = (sigma.mat ^ j) *ᵥ ab v)
    (slow : Slow sigma ell (chain u 0 - chain v 0)) :
    Slow sigma ell (commutatorChain u v) := by
  refine Slow.of_infl lengths hb j ?_
  have hab : ab (u.flatMap (sigma.iter j)) = ab (v.flatMap (sigma.iter j)) := by
    rw [ab_flatMap_iter, ab_flatMap_iter, h]
  have e : chain (u.flatMap (sigma.iter j)) 0 - chain (v.flatMap (sigma.iter j)) 0 =
      infl sigma j (chain u 0 - chain v 0) := by
    rw [infl_sub, infl_chain, infl_chain, Matrix.mulVec_zero]
  rw [infl_commutatorChain, commutatorChain_eq_of_ab_eq _ _ hab, e]
  exact (slow.inflate j).smul lengths hb.le _

/-- **Trap freedom from slow ghost pairs**, the common form of `trapFree_of_collisions` and
`trapFree_of_ghost_edges`: every ghost functional must be seen by the area form of some pair of
words whose abelianizations agree after some `M ^ j` and whose edge is slow. Any letter count,
any singular order, no unit, irreducibility or split assumption. -/
theorem trapFree_of_slow_ghost_pairs (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ (j : ℕ) (u v : List (Fin n)), (sigma.mat ^ j) *ᵥ ab u = (sigma.mat ^ j) *ᵥ ab v →
        Slow sigma ell (chain u 0 - chain v 0) →
        observedLength ell (ab u) * observedLength ν (ab v) =
          observedLength ell (ab v) * observedLength ν (ab u)) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell := by
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  refine trapFree_of_ghost_moments pisot lengths fun ν hν kill => seen ν hν fun j u v h slow => ?_
  have k := kill _ (bd_commutatorChain u v) (slow_commutatorChain_of_ghost_pair lengths hb j h slow)
  rw [moment_commutator] at k
  linarith

theorem moment_lau_smul (f : Lau n) (X : Fin n → Lau n) (b : Fin n) :
    moment ell (f • X) b =
      ev (observedLength ell) f * ev (fun _ => 1) (X b) + ev (fun _ => 1) f * moment ell X b := by
  rw [moment_apply, moment_apply, Pi.smul_apply, smul_eq_mul, ev_mul_len]

theorem moment_finset_sum {ι : Type*} (s : Finset ι) (X : ι → Fin n → Lau n) (b : Fin n) :
    moment ell (∑ i ∈ s, X i) b = ∑ i ∈ s, moment ell (X i) b := by
  rw [moment_apply, Finset.sum_apply, ev_sum]
  rfl

theorem bd_single (a : Fin n) (f : Lau n) :
    bd (Pi.single a f : Fin n → Lau n) = (mon (Pi.single a 1) - 1) * f := by
  unfold bd
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ h; rw [Pi.single_eq_of_ne h, mul_zero]
  · simp

/-- **Trap freedom from slow ghost paths**, the general form: a slow chain whose boundary lies in
the ghost ideal (a combination of binomials `mon g - 1` with `M ^ n g = 0`) is closed up by a
dead filling, and the resulting slow closed chain has moment `-ℓ(a) · ν (net tile count)`. So
trap freedom holds once the net tile counts of the slow ghost paths see every ghost functional.
Any letter count, any singular order, no unit, irreducibility or split assumption. -/
theorem trapFree_of_slow_ghost_paths (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell)
    (seen : ∀ ν : Fin n → ℝ, (∀ D, observedLength ν ((sigma.mat ^ n) *ᵥ D) = 0) →
      (∀ (Γ : Fin n → Lau n) (s : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → Lau n),
        (∀ g ∈ s, (sigma.mat ^ n) *ᵥ g = 0) → bd Γ = ∑ g ∈ s, (mon g - 1) * h g →
        Slow sigma ell Γ → ∑ b, ν b * ev (fun _ => 1) (Γ b) = 0) →
      ∃ c : ℝ, ν = c • ell) :
    TrapFree sigma beta ell := by
  classical
  have hb : 0 < beta := zero_lt_one.trans pisot.2.1
  refine trapFree_of_ghost_moments pisot lengths fun ν hν kill => seen ν hν fun Γ s h hs hbd slow => ?_
  rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨a⟩⟩
  · simp
  let w : Lau n := mon (Pi.single a 1)
  let C : Fin n → Lau n := (1 - w) • Γ + ∑ g ∈ s, (mon g - 1) • (Pi.single a (h g) : Fin n → Lau n)
  have closed : bd C = 0 := by
    simp only [C, bd_add, bd_smul, bd_sum, bd_single, hbd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun g _ => by simp only [w]; ring
  have dead (g : Fin n → ℤ) (hg : g ∈ s) :
      Slow sigma ell ((mon g - 1) • (Pi.single a (h g) : Fin n → Lau n)) := by
    refine slow_of_infl_eq_zero lengths hb n ?_
    rw [infl_smul, map_sub, mu_mon, hs g hg, map_one, mon_zero, sub_self, zero_smul]
  have slowC : Slow sigma ell C := (slow.smul lengths hb.le _).add lengths hb.le (Slow.sum lengths hb.le s _ dead)
  have len0 (g : Fin n → ℤ) (hg : g ∈ s) : observedLength ell g = 0 := by
    have h1 := length_pow lengths n g
    rw [hs g hg] at h1
    have h2 : observedLength ell (0 : Fin n → ℤ) = 0 := by simp [observedLength]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_pos hb n).ne'
  have ev1_one : ev (fun _ => 1) (1 : Lau n) = 1 := by rw [← mon_zero, ev_mon]
  have evl_one : ev (observedLength ell) (1 : Lau n) = 0 := by
    rw [← mon_zero, ev_mon]; simp [observedLength]
  have l1 : observedLength ell (Pi.single a 1 : Fin n → ℤ) = ell a := by
    simp [observedLength, Pi.single_apply]
  have mC (b : Fin n) : moment ell C b = -ell a * ev (fun _ => 1) (Γ b) := by
    simp only [C, moment_add, moment_finset_sum, moment_lau_smul, ev_sub, ev1_one, evl_one, w,
      ev_mon, l1]
    rw [Finset.sum_eq_zero fun g hg => by rw [len0 g hg]; ring]
    ring
  have k := kill C closed slowC
  simp only [mC] at k
  have e : ∑ b, ν b * (-ell a * ev (fun _ => 1) (Γ b)) = -ell a * ∑ b, ν b * ev (fun _ => 1) (Γ b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e] at k
  exact (mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr (lengths.1 a).ne')

end PisotSpec.GhostMoment

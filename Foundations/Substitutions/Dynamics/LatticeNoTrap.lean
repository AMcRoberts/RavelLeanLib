import Foundations.Substitutions.Dynamics.NoRealTrap

/-! # No lattice trap: the PC closure for arbitrary integer offsets

`NoRealTrap.no_real_trap` uses the realized return only to place the two tiles of the trap at
the ends of two words with equal abelianization (`W ++ y` and `y ++ W`), which makes their
chain difference closed. For an arbitrary integer offset `z = Q.2 - P.2` the same placement is
available from words with prescribed letter counts: with `z = z⁺ - z⁻`,

  `u₁ = w(z⁻) · P.1 · w(z⁺) · Q.1`,  `u₂ = w(z⁺) · Q.1 · w(z⁻) · P.1`,  `D₀ = P.2 - z⁻`,

so `ab u₁ = ab u₂` and the chains from `D₀` place `P` and `Q`. `every_closed_slow` makes the
difference slow and `not_slow` forbids it. So no free family of two distinct tiles exists at
any lattice offset, realized or not. -/

namespace PisotSpec.LatticeNoTrap

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- A word with prescribed letter counts. -/
def countWord (c : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun a => List.replicate (c a) a

theorem ab_countWord (c : Fin n → ℕ) : ab (countWord c) = fun a => (c a : ℤ) := by
  have key : ∀ L : List (Fin n), ab (L.flatMap fun a => List.replicate (c a) a) =
      (L.map fun a => (Pi.single a (c a : ℤ) : Fin n → ℤ)).sum := by
    intro L
    induction L with
    | nil => simp [ab_nil]
    | cons a L ih =>
      rw [List.flatMap_cons, ab_append, ih, List.map_cons, List.sum_cons]
      congr 1
      induction (c a) with
      | zero => simp [ab_nil]
      | succ k ihk =>
        rw [List.replicate_succ, ab_cons, ihk]
        funext b
        by_cases h : b = a <;> simp [Pi.single_apply, h] <;> ring
  rw [countWord, key]
  funext b
  rw [← Fin.sum_univ_def (fun a => (Pi.single a (c a : ℤ) : Fin n → ℤ))]
  simp [Finset.sum_apply, Pi.single_apply]

/-- **No lattice trap**: a free family of two distinct tiles at any integer offset is impossible
for an irreducible Pisot substitution on at least two letters. -/
theorem no_pair_family (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {lo hi : ℝ} {P Q : Tile n} (ne : P ≠ Q)
    (F : Family sigma beta ell (fun a b => a = b) lo hi (open Classical in {P, Q})) : False := by
  classical
  set z : Fin n → ℤ := Q.2 - P.2 with hz
  set zp : Fin n → ℕ := fun a => (z a).toNat
  set zm : Fin n → ℕ := fun a => (-z a).toNat
  set p₁ := countWord zm
  set p₂ := countWord zp
  set u₁ : List (Fin n) := p₁ ++ P.1 :: (countWord zp ++ [Q.1])
  set u₂ : List (Fin n) := p₂ ++ Q.1 :: (countWord zm ++ [P.1])
  set D₀ : Fin n → ℤ := P.2 - ab p₁
  have hpm : (fun a => (zp a : ℤ)) - (fun a => (zm a : ℤ)) = z := by
    funext a; simp only [Pi.sub_apply, zp, zm]; exact Int.toNat_sub_toNat_neg (z a)
  have hab : ab u₁ = ab u₂ := by
    simp only [u₁, u₂, p₁, p₂, ab_append, ab_cons, ab_nil, ab_countWord]
    abel
  have closed : bd (chain u₁ D₀ - chain u₂ D₀) = 0 := by
    rw [bd_sub, bd_chain, bd_chain, hab, sub_self]
  have hl₁ : p₁.length < u₁.length := by simp [u₁]
  have hl₂ : p₂.length < u₂.length := by simp [u₂]
  have hP : P = (u₁[(⟨p₁.length, hl₁⟩ : Fin u₁.length)], D₀ + cut u₁ (⟨p₁.length, hl₁⟩ : Fin u₁.length)) := by
    refine Prod.ext ?_ ?_
    · simp [u₁]
    · simp only [cut, u₁, D₀, List.take_left']
      abel
  have hQ : Q = (u₂[(⟨p₂.length, hl₂⟩ : Fin u₂.length)], D₀ + cut u₂ (⟨p₂.length, hl₂⟩ : Fin u₂.length)) := by
    refine Prod.ext ?_ ?_
    · simp [u₂]
    · simp only [cut, u₂, D₀, List.take_left', p₁, p₂, ab_countWord]
      have : Q.2 = P.2 + z := by rw [hz]; abel
      rw [this, ← hpm]
      abel
  exact not_slow lengths pisot.2.1 ne F _ _ hP hQ (every_closed_slow hn pisot irreducible lengths _ closed)

end PisotSpec.LatticeNoTrap

import Foundations.Substitutions.Dynamics.RecurrenceLattice

/-!
# The return lattice is everything when the right-neighbour hypergraph is connected

Let `w = σ^d(root)` be one iterate word.  If every letter has a right neighbour in `w`
and the letters are connected under "share a left neighbour" (the hyperedges
`R(a) = {b : ab occurs in w}`), then `returnLattice σ = ⊤`.

Proof (a coboundary argument).  Let `π : ℤ^A → ℤ^A / L` and
`Φ i = π (Parikh of the first i letters of w)`.  Two equal letters of `w` differ by a
legal return vector, which lies in `L`, so `Φ` agrees on them.  Along an adjacent pair
`ab` at position `i`, `Φ (i+1) = Φ i + π e_a`.  Hence `Φ` is constant on every
`R(a)`; connectivity makes it constant on all letters; then `π e_a = 0` for each `a`.
-/

namespace Foundations.Substitutions.Dynamics.SubstitutionRecurrence

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.CoincidenceWitness

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `a` is immediately followed by `b` somewhere in `w`. -/
def Adjacent (w : List A) (a b : A) : Prop :=
  ∃ (i : ℕ) (h : i + 1 < w.length),
    w[i]'(Nat.lt_of_succ_lt h) = a ∧ w[i + 1]'h = b

/-- The letters are linked by sharing a left neighbour. -/
def SharedLeftNeighbour (w : List A) (b b' : A) : Prop :=
  ∃ c, Adjacent w c b ∧ Adjacent w c b'

theorem returnLattice_eq_top_of_connected (σ : Substitution A) (root : A) (d : ℕ)
    (hright : ∀ a, ∃ b, Adjacent (substituteIterate σ d root) a b)
    (hconn : ∀ a b, Relation.EqvGen (SharedLeftNeighbour (substituteIterate σ d root)) a b) :
    returnLattice σ = ⊤ := by
  set w := substituteIterate σ d root with hw
  set L := returnLattice σ with hL
  let π : (A → ℤ) →+ (A → ℤ) ⧸ L := QuotientAddGroup.mk' L
  let Φ : ℕ → (A → ℤ) ⧸ L := fun i => π ((wordStrand w).vertex i)
  -- equal letters have equal `Φ`
  have hsame : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), w[i] = w[j] → Φ i = Φ j := by
    intro i j hi hj hij
    have hmem : (wordStrand w).vertex j - (wordStrand w).vertex i ∈ L :=
      witness_mem_returnLattice
        { root := root, depth := d, left := i, right := j, left_lt := hi, right_lt := hj,
          sameLabel := hij, vector := rfl }
    have h0 : π ((wordStrand w).vertex j - (wordStrand w).vertex i) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 hmem
    have : Φ j - Φ i = 0 := by simpa [Φ, map_sub] using h0
    exact (sub_eq_zero.1 this).symm
  -- one step along an adjacent pair
  have hstep : ∀ (i : ℕ) (h : i + 1 < w.length),
      Φ (i + 1) = Φ i + π (basisVector (w[i]'(Nat.lt_of_succ_lt h))) := by
    intro i h
    have := (wordStrand w).vertex_succ_sub_vertex i (Nat.lt_of_succ_lt h)
    have h2 : (wordStrand w).vertex (i + 1) =
        (wordStrand w).vertex i + basisVector (w[i]'(Nat.lt_of_succ_lt h)) :=
      sub_eq_iff_eq_add'.1 this
    simp only [Φ, h2, map_add]
  -- every letter occurs
  have hocc : ∀ a, ∃ (i : ℕ) (hi : i < w.length), w[i] = a := by
    intro a
    obtain ⟨b, i, h, ha, _⟩ := hright a
    exact ⟨i, Nat.lt_of_succ_lt h, ha⟩
  -- connected letters have equal `Φ` at all occurrences
  have hP : ∀ b b', Relation.EqvGen (SharedLeftNeighbour w) b b' →
      ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), w[i] = b → w[j] = b' → Φ i = Φ j := by
    intro b b' hbb'
    induction hbb' with
    | rel x y hxy =>
        intro i j hi hj hix hjy
        obtain ⟨c, ⟨p, hp, hpc, hpx⟩, ⟨q, hq, hqc, hqy⟩⟩ := hxy
        have e1 : Φ i = Φ (p + 1) := hsame i (p + 1) hi hp (by rw [hix, hpx])
        have e2 : Φ j = Φ (q + 1) := hsame j (q + 1) hj hq (by rw [hjy, hqy])
        have e3 : Φ p = Φ q :=
          hsame p q (Nat.lt_of_succ_lt hp) (Nat.lt_of_succ_lt hq) (by rw [hpc, hqc])
        rw [e1, e2, hstep p hp, hstep q hq, e3]
        simp [hpc, hqc]
    | refl x =>
        intro i j hi hj hix hjx
        exact hsame i j hi hj (by rw [hix, hjx])
    | symm x y _ ih =>
        intro i j hi hj hix hjy
        exact (ih j i hj hi hjy hix).symm
    | trans x y z _ _ ih1 ih2 =>
        intro i j hi hj hix hjz
        obtain ⟨k, hk, hky⟩ := hocc y
        exact (ih1 i k hi hk hix hky).trans (ih2 k j hk hj hky hjz)
  -- hence `π e_a = 0` for every letter `a`
  have hunit : ∀ a, basisVector a ∈ L := by
    intro a
    obtain ⟨b, i, h, ha, hb⟩ := hright a
    have e := hP a b (by
      by_cases hab : a = b
      · subst hab; exact Relation.EqvGen.refl _
      · exact hconn a b) i (i + 1) (Nat.lt_of_succ_lt h) h ha hb
    have hs := hstep i h
    rw [← e, ha] at hs
    have : π (basisVector a) = 0 := by
      have h' : Φ i = Φ i + π (basisVector a) := by simpa [ha] using hs
      simpa using h'.symm
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  -- the unit vectors generate everything
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ c, v c • basisVector c := by
    funext b
    simp [basisVector, Finset.sum_apply, Pi.smul_apply]
  rw [hv]
  exact AddSubgroup.sum_mem _ fun c _ => AddSubgroup.zsmul_mem _ (hunit c) _

end Foundations.Substitutions.Dynamics.SubstitutionRecurrence

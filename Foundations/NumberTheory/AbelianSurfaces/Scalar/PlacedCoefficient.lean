/- Ravel Project, various models
Use NoRealTrap.not_slow's occurrence sum at an individual child.
For one word it is always zero or one. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnPrefixes
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.UnmatchedDecay
open PisotSpec.ResetBranching PisotSpec.ExposedPairExclusion PisotSpec.NonunitReturnSeparation
open PisotSpec.OrderedResidueSupport PisotSpec.NoRealTrap Matrix
noncomputable section
variable {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
local notation "Pos" => Fin n → ℤ

def placedWord (u : List (Fin n)) (D : Pos) : Finset (Tile n) :=
  open Classical in Finset.univ.image (fun r : Fin u.length => (u[r], D + cut u r))

theorem placed_chain (len : sigma.LengthVec beta ell) (u : List (Fin n)) (D : Pos) :
    chain u D = chi (placedWord u D) := by
  classical
  have inj : Function.Injective (fun r : Fin u.length => ((u[r],D + cut u r) : Tile n)) := by
    intro i j h
    have e := congrArg (fun t : Tile n => observedLength ell t.2) h
    simp only [length_add,add_right_inj] at e
    rw [← pos_cut,← pos_cut] at e
    rcases lt_trichotomy i.val j.val with l|z|l
    · exact (ne_of_lt (pos_strictMono ell len.1 u l j.isLt.le) e).elim
    · exact Fin.ext z
    · exact (ne_of_lt (pos_strictMono ell len.1 u l i.isLt.le) e.symm).elim
  rw [chain_sum,chi,placedWord,Finset.sum_image (fun i _ j _ h => inj h)]

theorem placed_co (len : sigma.LengthVec beta ell) (u : List (Fin n)) (D : Pos) (A : Tile n) :
    co A (chain u D) = (open Classical in if A ∈ placedWord u D then 1 else 0) := by
  rw [placed_chain len,co_chi]

theorem source_sum (len : sigma.LengthVec beta ell) (k : ℕ) (u : List (Fin n))
    (D : Pos) (A : Tile n) :
    co A (infl sigma k (chain u D)) =
      ∑ r : Fin u.length, (open Classical in
        if A ∈ desc sigma k (u[r],D + cut u r) then (1:ℝ) else 0) := by
  classical
  rw [chain_sum,infl_sum,co_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [infl_tl len,co_chi]

theorem occupied_one (len : sigma.LengthVec beta ell) (k : ℕ) (u : List (Fin n))
    (D : Pos) (A P : Tile n) (parent : 0 < co P (chain u D))
    (child : A ∈ desc sigma k P) :
    co A (infl sigma k (chain u D)) = 1 := by
  classical
  rw [placed_co len] at parent
  split at parent
  · rename_i h
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp h
    have low : 1 ≤ co A (infl sigma k (chain u D)) := by
      rw [source_sum len]
      have e : (if A ∈ desc sigma k (u[r],D + cut u r) then (1:ℝ) else 0) = 1 :=
        if_pos (by rw [show (u[r],D + cut u r) = P from hr]; exact child)
      exact e.symm.le.trans (Finset.single_le_sum
        (f := fun i : Fin u.length => if A ∈ desc sigma k (u[i],D + cut u i) then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ r))
    apply le_antisymm _ low
    rw [infl_chain,placed_co len]
    split <;> norm_num
  · exact (lt_irrefl _ parent).elim

theorem signed_parent_one (len : sigma.LengthVec beta ell) (k : ℕ) (u v : List (Fin n))
    (D : Pos) (i : Fin n) (s : Pos) (c : Fin n) (w : Pos)
    (h : 0 < contribution sigma (chain u D - chain v D) k i s c w) :
    co (c,w) (infl sigma k (chain u D)) = 1 := by
  classical
  change 0 < co (i,s) (chain u D - chain v D) *
    co (c,w) (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ s)) at h
  have child : co (c,w) (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ s)) =
      (if (c,w) ∈ desc sigma k (i,s) then (1:ℝ) else 0) := by
    have t := congrArg (co (c,w)) (infl_tl len k (i,s))
    rw [tl,infl_tile,co_chi] at t
    exact t
  rw [co_sub,child] at h
  split at h
  · rename_i he
    apply occupied_one len k u D (c,w) (i,s) _ he
    rw [placed_co len v] at h
    split at h <;> linarith
  · simp at h

theorem collision_coefficient (len : sigma.LengthVec beta ell) (k : ℕ) (u v : List (Fin n))
    (D : Pos) (i j c : Fin n) (s t w : Pos)
    (pos : 0 < contribution sigma (chain u D - chain v D) k i s c w)
    (neg : contribution sigma (chain u D - chain v D) k j t c w < 0) :
    co (c,w) (infl sigma k (chain u D - chain v D)) = 0 := by
  have rev : 0 < contribution sigma (chain v D - chain u D) k j t c w := by
    change 0 < co (j,t) (chain v D - chain u D) * co (c,w) (chain (sigma.iter k j) ((sigma.mat^k) *ᵥ t))
    change co (j,t) (chain u D - chain v D) * co (c,w)
      (chain (sigma.iter k j) ((sigma.mat^k) *ᵥ t)) < 0 at neg
    rw [co_sub] at neg ⊢
    linarith
  rw [infl_sub,co_sub,signed_parent_one len k u v D i s c w pos,
    signed_parent_one len k v u D j t c w rev,sub_self]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

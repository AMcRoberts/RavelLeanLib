/- Ravel Project, various models
A sign-sensitive separation argument on the complete refinement.
A conflicting child must receive actual terms of opposite signs. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnExpansion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan Matrix
noncomputable section
variable {n : ℕ} (sigma : Subst n) {ell : Fin n → ℝ} {beta : ℝ}
local notation "Pos" => Fin n → ℤ

def contribution (X : Fin n → Lau n) (k : ℕ) (i : Fin n) (v : Pos) (c : Fin n) (w : Pos) : ℝ :=
  ((X i).coeff v : ℝ) *
    ((chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c).coeff w : ℝ)

def oppositeTags (X : Fin n → Lau n) (k : ℕ) (tag : (Pos) → ℝ) : Prop :=
  ∃ (c : Fin n) (w : Pos) (i : Fin n) (v : Pos) (j : Fin n) (u : Pos),
    0 < contribution sigma X k i v c w ∧ tag v = 1 ∧
    contribution sigma X k j u c w < 0 ∧ tag u = 0

theorem collision_of_gap (len : sigma.LengthVec beta ell) (X : Fin n → Lau n)
    (k : ℕ) (tag : (Pos) → ℝ) (bin : ∀ v, tag v = 0 ∨ tag v = 1)
    (gap : (∑ c, ell c) * nrm (infl sigma k X) <
      expansionRead sigma ell X k (fun _ v _ _ => tag v)) :
    oppositeTags sigma X k tag := by
  classical
  by_contra no
  let pos (c : Fin n) (w : Pos) := ∃ (i : Fin n) (v : Pos),
    0 < contribution sigma X k i v c w ∧ tag v = 1
  let h (c : Fin n) (w : Pos) : ℝ := if pos c w then 1 else 0
  have cap (c w) : |h c w| ≤ 1 := by unfold h; split <;> simp
  have point (i v c w) : contribution sigma X k i v c w * tag v ≤
      contribution sigma X k i v c w * h c w := by
    unfold h
    rcases bin v with hv|hv
    · rw [hv,mul_zero]
      split
      · rename_i t
        obtain ⟨j,u,p,hu⟩ := t
        rw [mul_one]
        exact le_of_not_gt fun neg => no ⟨c,w,j,u,i,v,p,hu,neg,hv⟩
      · rw [mul_zero]
    · rw [hv,mul_one]
      split
      · rw [mul_one]
      · rename_i t
        rw [mul_zero]
        exact le_of_not_gt fun p => t ⟨i,v,p,hv⟩
  apply gap.not_ge
  apply le_trans _ ((le_abs_self _).trans (child_cap sigma len X k h cap))
  unfold expansionRead ev
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have t := mul_le_mul_of_nonneg_left (point i v c w) (len.1 c).le
  unfold contribution at t
  linarith only [t]

theorem phase_gap (len : sigma.LengthVec beta ell) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (a b : Fin n) (ne : a ≠ b) (y : List (Fin n)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (G : Type) [AddCommGroup G] (z : G), y.count b • z ≠ 0 →
      let X := returnPair a y
      let tag := returnPhase b y z
      expansionRead sigma ell X k (fun _ v _ _ => tag v) = beta^k * ell a ∧
      (∑ c, ell c) * nrm (infl sigma k X) ≤ beta^k * ell a / 2 ∧
      oppositeTags sigma X k tag := by
  let roof := ∑ c, ell c
  have pos : 0 < roof := (len.1 a).trans_le
    (Finset.single_le_sum (f := ell) (fun i _ => (len.1 i).le) (Finset.mem_univ a))
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨K,hK⟩ := pair_slow sigma a hn pisot det len y
    (ell a / (2 * roof)) (div_pos (len.1 a) (by positivity))
  refine ⟨K,fun k hk G _ z live => ?_⟩
  intro X tag
  have fast : expansionRead sigma ell X k (fun _ v _ _ => tag v) = beta^k * ell a := by
    rw [expansion_parent sigma len]
    unfold X tag
    simp [phase_selects a b ne y z live]
  have slow : roof * nrm (infl sigma k X) ≤ beta^k * ell a / 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (hK k hk) pos.le)
    field_simp
    exact le_rfl
  refine ⟨fast,slow,collision_of_gap sigma len X k tag ?_ ?_⟩
  · intro v
    unfold tag returnPhase
    split <;> simp
  · rw [fast]
    exact slow.trans_lt (half_lt_self (mul_pos (pow_pos hb _) (len.1 a)))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

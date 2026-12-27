/- Ravel Project, various models
A sign-sensitive separation argument on the complete refinement.
A conflicting child must receive actual terms of opposite signs.
The tagged part of the slow return pair has length `ell a`; the slow pair
cancels one of its positive children exactly at every deep level. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnExpansion
import Foundations.Substitutions.Dynamics.SlowLength
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan PisotSpec.SlowLength Matrix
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

/-- A child coefficient read through its parents. -/
theorem coef_infl_parents (Z : Fin n → Lau n) (k : ℕ) (c : Fin n) (w : Pos) :
    (coef (infl sigma k Z) (c, w) : ℝ) =
      ∑ i, ev (fun v => ((chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c).coeff w : ℝ)) (Z i) := by
  have δ (g : Lau n) : ev (fun u => if u = w then 1 else 0) g = (g.coeff w : ℝ) := by
    unfold ev
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  change ((infl sigma k Z c).coeff w : ℝ) = _
  rw [← δ (infl sigma k Z c), infl, Finset.sum_apply, ev_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [child_term]
  simp only [δ]

/-- The part of `X` whose parent positions lie in `S`. -/
def part (X : Fin n → Lau n) (S : Finset (Pos)) : Fin n → Lau n :=
  fun i => ∑ v ∈ (X i).coeff.support with v ∈ S, AddMonoidAlgebra.single v ((X i).coeff v)

theorem ev_part (X : Fin n → Lau n) (S : Finset (Pos)) (i : Fin n) (h : (Pos) → ℝ) :
    ev h (part X S i) = ∑ v ∈ (X i).coeff.support with v ∈ S, ((X i).coeff v : ℝ) * h v := by
  unfold part
  rw [ev_sum]
  simp only [ev_single]

theorem phase_gap (len : sigma.LengthVec beta ell)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (a b : Fin n) (ne : a ≠ b) (y : List (Fin n)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (G : Type) [AddCommGroup G] (z : G), y.count b • z ≠ 0 →
      let X := returnPair a y
      let tag := returnPhase b y z
      expansionRead sigma ell X k (fun _ v _ _ => tag v) = beta^k * ell a ∧
      oppositeTags sigma X k tag := by
  classical
  let X := returnPair a y
  have slow : Slow sigma ell X := pair_slow sigma a pisot det len y
  let V : Finset (Pos) := Finset.univ.biUnion fun i => (X i).coeff.support
  have each : ∀ S ∈ V.powerset, ∀ᶠ k in Filter.atTop, 0 < totalLength ell (part X S) →
      ∃ T : ResetBranching.Tile n, 0 < coef (infl sigma k (part X S)) T ∧
        coef (infl sigma k X) T = 0 := by
    intro S _
    by_cases h : 0 < totalLength ell (part X S)
    · obtain ⟨K, hK⟩ := slow_cancels len pisot.2.1 slow h
      exact Filter.eventually_atTop.mpr ⟨K, fun k hk _ => hK k hk⟩
    · exact Filter.Eventually.of_forall fun k h' => absurd h' h
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset _).mpr each)
  refine ⟨K, fun k hk G _ z live => ?_⟩
  show expansionRead sigma ell X k (fun _ v _ _ => returnPhase b y z v) = beta^k * ell a ∧
    oppositeTags sigma X k (returnPhase b y z)
  set tag := returnPhase b y z with htag
  have fast : expansionRead sigma ell X k (fun _ v _ _ => tag v) = beta^k * ell a := by
    rw [expansion_parent sigma len]
    simp [X, htag, phase_selects a b ne y z live]
  refine ⟨fast, ?_⟩
  have bin (v : Pos) : tag v = 0 ∨ tag v = 1 := by rw [htag]; unfold returnPhase; split <;> simp
  let S := V.filter fun v => tag v = 1
  have inS (i : Fin n) (v : Pos) (hv : v ∈ (X i).coeff.support) : v ∈ S ↔ tag v = 1 := by
    simp only [S, Finset.mem_filter, V, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨i, hv⟩, h⟩⟩
  have length : totalLength ell (part X S) = ell a := by
    have row (c : Fin n) : ev (fun _ => 1) (part X S c) = ev tag (X c) := by
      rw [ev_part, Finset.sum_filter]
      unfold ev
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases bin v with h | h
      · have : v ∉ S := fun m => by rw [inS c v hv, h] at m; exact zero_ne_one m
        simp [this, h]
      · simp [(inS c v hv).mpr h, h]
    unfold totalLength
    simp only [row, X, htag, phase_selects a b ne y z live, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨⟨c, w⟩, pos, zero⟩ := hK k hk S (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    (by rw [length]; exact len.1 a)
  have hY := coef_infl_parents sigma (part X S) k c w
  have hX := coef_infl_parents sigma X k c w
  simp only [ev_part] at hY
  have split (i : Fin n) : ev (fun v => ((chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c).coeff w : ℝ))
      (X i) = (∑ v ∈ (X i).coeff.support with v ∈ S, contribution sigma X k i v c w) +
        ∑ v ∈ (X i).coeff.support with v ∉ S, contribution sigma X k i v c w := by
    rw [Finset.sum_filter_add_sum_filter_not]
    rfl
  simp only [split, Finset.sum_add_distrib] at hX
  have pY : (0 : ℝ) < ∑ i, ∑ v ∈ (X i).coeff.support with v ∈ S, contribution sigma X k i v c w := by
    unfold contribution
    rw [← hY]
    exact_mod_cast pos
  rw [zero, Int.cast_zero] at hX
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using pY)
  obtain ⟨v, hv, pv⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hi)
  have nN : ∑ i, ∑ v ∈ (X i).coeff.support with v ∉ S, contribution sigma X k i v c w < 0 := by
    linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => (0 : ℝ)) (by simpa using nN)
  obtain ⟨u, hu, nu⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => (0 : ℝ)) (by simpa using hj)
  rw [Finset.mem_filter] at hv hu
  refine ⟨c, w, i, v, j, u, pv, (inS i v hv.1).mp hv.2, nu, ?_⟩
  rcases bin u with h | h
  · exact h
  · exact absurd ((inS j u hu.1).mpr h) hu.2
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

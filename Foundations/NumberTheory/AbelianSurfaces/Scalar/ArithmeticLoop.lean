/- Ravel Project, various models
A width-w arithmetic observation produces a signed Laurent strip.
Compute its two components before applying the Pisot annihilator. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AxialCollar
import Foundations.Substitutions.Dynamics.NoRealTrap
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open PisotSpec.ExposedPairExclusion PisotSpec.ResetBranching
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (a b : Fin n)

def squareAt (v : Fin n → ℤ) : Fin n → Lau n :=
  (Pi.single a (mon v) + Pi.single b (mon (v + Pi.single a 1))) -
  (Pi.single b (mon v) + Pi.single a (mon (v + Pi.single b 1)))

theorem square_closed (v : Fin n → ℤ) : bd (squareAt a b v) = 0 := by
  rw [squareAt,bd_sub,bd_add,bd_add,bd_tile,bd_tile,bd_tile,bd_tile,
    add_right_comm v (Pi.single a 1) (Pi.single b 1)]
  abel

theorem square_read (ne : a ≠ b) (ell : Fin n → ℝ) (v : Fin n → ℤ) :
    moment ell (squareAt a b v) b = ell a := by
  simp only [moment,squareAt,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne ne.symm,zero_add,add_zero,ev_sub,ev_mon,length_add,length_single]
  ring

theorem square_flip (v : Fin n → ℤ) :
    squareAt a b v = -squareAt b a v := by rw [squareAt,squareAt,neg_sub]

def timeStrip (read : ℕ → ℝ) (w : ℕ) : Fin n → Lau n :=
  ∑ i ∈ Finset.range w,
    if read i = 1 then squareAt a b (Pi.single a (i : ℤ)) else 0

theorem strip_closed (read : ℕ → ℝ) (w : ℕ) : bd (timeStrip a b read w) = 0 := by
  rw [timeStrip,bd_sum]
  apply Finset.sum_eq_zero
  intro i _
  split
  · exact square_closed a b _
  · simp [bd]

theorem strip_read (ne : a ≠ b) (ell : Fin n → ℝ) (read : ℕ → ℝ)
    (binary : ∀ i, read i = 0 ∨ read i = 1) (w : ℕ) :
    moment ell (timeStrip a b read w) b = ell a * (∑ i ∈ Finset.range w, read i) ∧
    moment ell (timeStrip a b read w) a = -(ell b * (∑ i ∈ Finset.range w, read i)) := by
  constructor
  · rw [moment,timeStrip,Finset.sum_apply,ev_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i with h|h
    · simp [h,ev_zero]
    · rw [if_pos h,h,mul_one]
      exact square_read a b ne ell _
  · rw [moment,timeStrip,Finset.sum_apply,ev_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases binary i with h|h
    · simp [h,ev_zero]
    · rw [if_pos h,h,mul_one,square_flip,Pi.neg_apply,ev_neg]
      exact congrArg Neg.neg (square_read b a ne.symm ell _)

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem strip_slow (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (len : sigma.LengthVec beta ell) (read : ℕ → ℝ) (w : ℕ) :
    Slow sigma beta (timeStrip a b read w) :=
  NoRealTrap.every_closed_slow hn pisot irr len _ (strip_closed a b read w)

theorem transverse_not_annihilator (ne : a ≠ b) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (len : sigma.LengthVec beta ell) :
    ¬ ∀ X : Fin n → Lau n, bd X = 0 → Slow sigma beta X → moment ell X b = 0 := by
  intro kill
  have z := kill _ (square_closed a b 0)
    (NoRealTrap.every_closed_slow hn pisot irr len _ (square_closed a b 0))
  rw [square_read a b ne] at z
  exact (len.1 a).ne z.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

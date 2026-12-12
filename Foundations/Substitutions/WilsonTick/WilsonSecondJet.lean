import Foundations.Substitutions.WilsonTick.HolonomyAnchor

/-! The second-order Wilson plaquette calculation in a common frame.

Each of the four transported infinitesimal insertions is pure imaginary.
The formal second derivative separates the covariant curl square from the
signed commutator term. The latter can be negative even at zero curl.
-/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion

noncomputable section

set_option autoImplicit false

def bracket (a b : ℍ[ℝ]) : ℍ[ℝ] := a * b - b * a

def orderedBrackets (a b c d : ℍ[ℝ]) : ℍ[ℝ] :=
  bracket a b + bracket a c + bracket a d + bracket b c + bracket b d + bracket c d

/-- Twice the formal quadratic coefficient of the ordered product of the four exponential jets. -/
def secondJet (a b c d : ℍ[ℝ]) : ℍ[ℝ] :=
  a * a + b * b + c * c + d * d + (2 : ℝ) • (a * b + a * c + a * d + b * c + b * d + c * d)

theorem jet_split (a b c d : ℍ[ℝ]) :
    secondJet a b c d = (a + b + c + d) * (a + b + c + d) + orderedBrackets a b c d := by
  simp only [secondJet, orderedBrackets, bracket, two_smul, add_mul, mul_add]
  abel

lemma pure_square (a : ℍ[ℝ]) (ha : a.re = 0) : a * a = ⟨-imSq a, 0, 0, 0⟩ := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, imSq, ha] <;> ring

lemma orderedBrackets_re (a b c d : ℍ[ℝ]) : (orderedBrackets a b c d).re = 0 := by
  simp only [orderedBrackets, bracket, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_mul]
  ring

/-- The two terms in the Wilson second jet, with the curvature term retaining its sign. -/
theorem deficit_second (q a b c d : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0)
    (hc : c.re = 0) (hd : d.re = 0) :
    -(secondJet a b c d * q).re =
      q.re * imSq (a + b + c + d) + imDot (orderedBrackets a b c d) q := by
  have hs : (a + b + c + d).re = 0 := by simp [Quaternion.re_add, ha, hb, hc, hd]
  let s : ℍ[ℝ] := ⟨-imSq (a + b + c + d), 0, 0, 0⟩
  have hp : (a + b + c + d) * (a + b + c + d) = s := pure_square _ hs
  rw [jet_split, hp, add_mul, Quaternion.re_add]
  simp only [Quaternion.re_mul, orderedBrackets_re, imDot]
  simp [s]; ring

/-- For frame matching the curvature term contains the signed frame difference itself. -/
theorem frame_match_second (q a b : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0) :
    -(secondJet (-b) a 0 0 * q).re =
      q.re * imSq (a - b) + imDot (bracket (a - b) b) q := by
  have hs : -b + a + 0 + 0 = a - b := by abel
  have hj : orderedBrackets (-b) a 0 0 = bracket (a - b) b := by
    simp [orderedBrackets, bracket, sub_mul, mul_sub]
    abel
  rw [deficit_second q (-b) a 0 0 (by simp [hb]) ha (by simp) (by simp), hs, hj]

theorem frame_match_at_coincidence (a b : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0) :
    -(secondJet (-b) a 0 0 * 1).re = imSq (a - b) := by
  rw [frame_match_second 1 a b ha hb]
  simp [imDot]

/-- An oriented pair and its negatives have zero curl and a signed curvature cost. -/
theorem zero_curl_curvature (q : ℍ[ℝ]) :
    let a : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    a + b + (-a) + (-b) = 0 ∧ -(secondJet a b (-a) (-b) * q).re = 4 * q.imK := by
  let a : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  change a + b + (-a) + (-b) = 0 ∧ -(secondJet a b (-a) (-b) * q).re = _
  have h : a + b + (-a) + (-b) = 0 := by abel
  have hb4 : orderedBrackets a b (-a) (-b) = (⟨0, 0, 0, 4⟩ : ℍ[ℝ]) := by
    ext <;> simp only [orderedBrackets, bracket, Quaternion.re_add, Quaternion.re_sub,
      Quaternion.imI_add, Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub,
      Quaternion.imK_add, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg,
      Quaternion.imJ_neg, Quaternion.imK_neg] <;> norm_num [a, b]
  refine ⟨h, ?_⟩
  have ha0 : a.re = 0 := rfl
  have hb0 : b.re = 0 := rfl
  have ha : (-a).re = 0 := by rw [Quaternion.re_neg, ha0, neg_zero]
  have hb : (-b).re = 0 := by rw [Quaternion.re_neg, hb0, neg_zero]
  rw [deficit_second q a b (-a) (-b) (by rfl) (by rfl) ha hb, h]
  rw [hb4]
  norm_num [imSq, imDot]

end

end Foundations.Substitutions.WilsonTick.SU2

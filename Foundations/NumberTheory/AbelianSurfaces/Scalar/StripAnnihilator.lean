/- Ravel Project, various models
Reconstruct the slow-chain annihilator from one fixed base letter and
the actual strip directions. Apply the length subtraction on both rows. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ErrorAnnihilator
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Foundations.Spectral.UnifiedCarrierGap
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "V" => Fin n → ℝ
local notation "F" => Module.Dual ℝ (V)

theorem anchored_square (a b : Fin n) (ne : a ≠ b) (ell : V) :
    moment ell (squareAt a b 0) =
      ell a • (Pi.single b 1 : V) - ell b • (Pi.single a 1 : V) := by
  funext i
  by_cases hb : i = b
  · subst i
    rw [square_read a b ne]
    simp [ne.symm]
  by_cases ha : i = a
  · subst i
    rw [square_flip,moment,Pi.neg_apply,ev_neg]
    change -moment ell (squareAt b a 0) a = _
    rw [square_read b a ne.symm]
    simp [ne]
  simp [moment,squareAt,Pi.single_eq_of_ne ha,ev_zero,Pi.single_eq_of_ne hb]

theorem anchored_span (a : Fin n) (ell : V) (X : Fin n → Lau n) (cl : bd X = 0) :
    ell a • moment ell X =
    ∑ b, moment ell X b • moment ell (squareAt a b 0) := by
  have s (b : Fin n) : moment ell (squareAt a b 0) =
      ell a • (Pi.single b 1 : V) - ell b • (Pi.single a 1 : V) := by
    by_cases e : a = b
    · subst b; ext; simp [moment,squareAt,ev_zero]
    exact anchored_square a b e ell
  simp only [s,smul_sub,smul_smul,Finset.sum_sub_distrib]
  have hz : ∑ b, moment ell X b * ell b = 0 := by
    simp_rw [mul_comm _ (ell _)]
    exact moment_len ell cl
  rw [← Finset.sum_smul,hz,zero_smul,sub_zero]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem anchored_annihilator (a : Fin n) (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (f : F) :
    (∀ b, a ≠ b → f (inflationOp sigma beta (moment ell (squareAt a b 0)) -
      moment ell (squareAt a b 0)) = 0) ↔ ∃ c : ℝ, f = c • physicalForm ell := by
  constructor
  · intro h
    apply (error_annihilator hn pisot det len f).mp
    intro X cl _
    rw [inflation_moment len 1 cl,pow_one,pow_one]
    let g := pullDifference (inflationOp sigma beta) f
    change g (moment ell X) = 0
    have e := congrArg g (anchored_span a ell X cl)
    rw [map_smul,smul_eq_mul,map_sum] at e
    apply (mul_eq_zero.mp (e.trans (Finset.sum_eq_zero ?_))).resolve_left (len.1 a).ne'
    intro b _
    rw [map_smul]
    by_cases t : a = b
    · subst b; simp [squareAt,show moment ell (0 : Fin n → Lau n) = 0 by ext; simp [moment,ev_zero]]
    exact (congrArg (fun z : ℝ => moment ell X b • z) (show g _ = 0 from h b t)).trans (smul_zero _)
  · rintro ⟨c,rfl⟩ b _
    change (pullDifference (inflationOp sigma beta) (c • physicalForm ell)) _ = _
    rw [map_smul,length_drift len,LinearMap.smul_apply,LinearMap.smul_apply,
      form_eval,moment_len ell (square_closed a b 0),smul_zero,smul_zero]

theorem adjusted_pairing (ell : V) (X Y : Fin n → Lau n) (cx : bd X = 0) (cy : bd Y = 0)
    (f : F) (t : ℝ) :
    (f - t • physicalForm ell) (moment ell X - moment ell Y) =
      f (moment ell X - moment ell Y) := by
  rw [map_sub,length_subtraction ell X cx,length_subtraction ell Y cy,map_sub]

theorem collar_linear (c e : ℝ) (h : ∃ B : ℝ, ∀ q : ℝ, ∃ k : ℕ, q ≤ k ∧
    |(k:ℝ) * c - e| ≤ B) : c = 0 := by
  obtain ⟨B,hB⟩ := h
  apply abs_eq_zero.mp
  apply collar_vanish_of_unbounded_length (r₀ := 0) (C := B + |e|) (abs_nonneg c)
  intro q
  obtain ⟨k,hk,v⟩ := hB q
  refine ⟨k,by simpa using hk,?_⟩
  rw [sub_zero,mul_comm,← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),← abs_mul]
  simpa only [sub_zero] using (abs_sub_le ((k:ℝ)*c) e 0).trans (by rw [sub_zero]; exact add_le_add_left v |e|)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Which probes cancel the changing-width error on the arithmetic strips?
Allow a separate length correction at every position and every width. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StripAnnihilator
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "F" => Module.Dual ℝ (Fin n → ℝ)
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (a : Fin n)

def pairedError (sigma : Subst n) (ell : Fin n → ℝ) (f : F)
    (x : Index → Integral A p) (b : Fin n) (k : ℕ) :=
  let X := growingStrip a b A d hm x
  f (moment ell (infl sigma 1 (X k)) - moment ell (X (k+1)))

theorem adjusted_error (sigma : Subst n) (ell : Fin n → ℝ) (f : F) (t : ℝ)
    (x : Index → Integral A p) (b : Fin n) (k : ℕ) :
    pairedError A d hm a sigma ell (f - t • physicalForm ell) x b k =
      pairedError A d hm a sigma ell f x b k := by
  unfold pairedError
  apply adjusted_pairing
  · rw [bd_infl]
    unfold growingStrip
    rw [strip_closed,map_zero]
  · exact strip_closed _ _ _ _

theorem paired_formula (len : sigma.LengthVec beta ell) (f : F)
    (x : Index → Integral A p) (b : Fin n) (ne : a ≠ b) (k : ℕ) :
    let v := moment ell (squareAt a b 0)
    pairedError A d hm a sigma ell f x b k =
      movingArea A d hm x k * f (inflationOp sigma beta v - v) -
        exposed A d x (k+1) * f v := by
  intro v
  let X := growingStrip a b A d hm x
  have cl : bd (X k) = 0 := strip_closed _ _ _ _
  have u : moment ell (infl sigma 1 (X k)) = inflationOp sigma beta (moment ell (X k)) := by
    rw [inflation_moment len 1 cl,pow_one,pow_one]; rfl
  change f (moment ell (infl sigma 1 (X k)) - moment ell (X (k+1))) = _
  rw [u]
  unfold X v
  rw [growing_vector a b A d hm x ne,growing_vector a b A d hm x ne,moving_step]
  simp only [map_sub,map_smul,smul_eq_mul]
  ring

theorem arithmetic_cancellation (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (f : F) :
    (∀ x : Index → Integral A p, ∀ b, a ≠ b → ∃ B : ℝ, ∀ q : ℝ, ∃ k : ℕ,
        q ≤ k ∧ |pairedError A d hm a sigma ell f x b k| ≤ B) ↔
      uniformFrames A d.basis ∨ ∃ c : ℝ, f = c • physicalForm ell := by
  constructor
  · intro h
    by_cases fr : uniformFrames A d.basis
    · exact Or.inl fr
    obtain ⟨x,t⟩ := moving_witness A d hm fr
    right
    apply (anchored_annihilator a hn pisot det len f).mp
    intro b ne
    apply collar_linear _ (f (moment ell (squareAt a b 0)))
    obtain ⟨B,w⟩ := h x b ne
    refine ⟨B,fun q => ?_⟩
    obtain ⟨k,ge,v⟩ := w q
    have e := moving_step A d hm x k
    rw [t,t,Nat.cast_add,Nat.cast_one] at e
    have one : exposed A d x (k+1) = 1 := by linarith
    rw [paired_formula A d hm a len f x b ne,t,one,one_mul] at v
    exact ⟨k,ge,v⟩
  · intro h x b ne
    refine ⟨0,fun q => ?_⟩
    obtain ⟨k,ge⟩ := exists_nat_gt q
    refine ⟨k,ge.le,?_⟩
    rcases h with fr|⟨c,rfl⟩
    · have z (i) : movingArea A d hm x i = 0 := returning_cut A d hm _ _ le_rfl fr _
      have e := moving_step A d hm x k
      rw [z,z,add_zero] at e
      rw [paired_formula A d hm a len f x b ne,z,← e,zero_mul,zero_mul,sub_zero,abs_zero]
    · have e := adjusted_error A d hm a sigma ell (c • physicalForm ell) c x b k
      rw [sub_self] at e
      rw [← e]
      simp [pairedError]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

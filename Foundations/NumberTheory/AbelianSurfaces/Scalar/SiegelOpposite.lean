import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSheetDepth

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram SpinSheets
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "U₀" => loc v.val
local notation "P" => πv v.val
local notation "pi₀" => localUniformizer ℚ v.val

def opposite (d : ℕ) : FinitePart ℚ :=
  let a := pi₀ ^ depth v.val d
  diagonalSimilitude (Sum.elim (fun _ => a) (fun _ => 1)) a (by intro i; simp)

theorem opp_mat (d : ℕ) (w : RatPlace) :
    mat w (opposite v d) = Matrix.diagonal (fun i : Index =>
      ((pi₀).val w)^(topFlag i * depth v.val d)) := by
  let a := pi₀ ^ depth v.val d
  let f : Index → Rˣ := Sum.elim (fun _ => a) (fun _ => 1)
  change (Matrix.diagonal (fun i => (f i).val)).map (Deck.ev w) = _
  rw [diagonal_map (map_zero _)]
  congr 1
  funext i
  cases i <;> simp [topFlag,f,a,Units.val_pow_eq_pow_val,map_pow]
  rfl

def exponents (m : Bool) : Index → ℕ :=
  if m then Sum.elim ![0,1] ![2,1] else botFlag

theorem symbol_mat (m : Bool) (w : RatPlace) :
    mat w (symbol v m) = Matrix.diagonal (fun i : Index => ((pi₀).val w)^(exponents m i)) := by
  cases m
  · let f : Index → Rˣ := Sum.elim (fun _ => 1) (fun _ => pi₀)
    change (Matrix.diagonal (fun i => (f i).val)).map (Deck.ev w) = _
    rw [diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i <;> simp [exponents,botFlag,f]
    rfl
  · let f : Index → Rˣ := Sum.elim ![1,pi₀] ![pi₀^2,pi₀]
    change (Matrix.diagonal (fun i => (f i).val)).map (Deck.ev w) = _
    rw [diagonal_map (map_zero _)]
    congr 1
    funext i
    rcases i with i|i <;> fin_cases i <;> simp [exponents,f,Units.val_pow_eq_pow_val,map_pow]
    <;> rfl

theorem ext_of_places {a b : FinitePart ℚ}
    (mu : multiplier R a = multiplier R b) (matrix : ∀ w, mat w a = mat w b) : a = b := by
  apply Subtype.ext
  exact Prod.ext (Units.ext (Deck.four_places matrix)) mu

theorem opp_comm (d : ℕ) (m : Bool) :
    symbol v m * opposite v d = opposite v d * symbol v m := by
  apply ext_of_places (by rw [map_mul,map_mul,mul_comm])
  intro w
  rw [mat_mul,mat_mul,symbol_mat,opp_mat,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

def swapAll (hp : 2 < prime v) : principalFour :=
  ⟨turn U₀ (fun _ => true),turn_mem (off_support v hp) _⟩

theorem exchanged (hp : 2 < prime v) (d : ℕ) :
    (swapAll v hp).val * tower v d = opposite v d * (swapAll v hp).val := by
  apply ext_of_places
  · rw [map_mul,map_mul,tower,map_pow,mul_comm]
    rfl
  intro w
  rw [mat_mul,mat_mul,opp_mat,tower_mat]
  have e : mat w (swapAll v hp).val =
      if w = U₀ then rot (Deck.Loc w) (fun _ => true) else 1 := localRot_read _ _ _
  rw [e]
  by_cases same : w = U₀
  · rw [if_pos same]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rcases i with i|i <;> rcases j with j|j <;>
      simp [rot,topFlag,botFlag,mul_comm]
  have unw : (pi₀).val w = 1 := RestrictedProduct.mulSingle_eq_of_ne _ _ same
  simp [unw]

def powerAt (n : ℕ) (m : Bool) (i : Index) : ℕ := exponents m i + topFlag i * n

theorem spread {n : ℕ} (positive : 0 < n) (m : Bool) (i j : Index) :
    powerAt n m i ≤ n + powerAt n m j := by
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> cases m <;>
    simp [powerAt,exponents,topFlag,botFlag] <;> omega

theorem total_mat (d : ℕ) (m : Bool) (w : RatPlace) :
    mat w (symbol v m * opposite v d) =
      Matrix.diagonal (fun i : Index => ((pi₀).val w)^powerAt (depth v.val d) m i) := by
  rw [mat_mul,opp_mat,symbol_mat,diagonal_mul_diagonal]
  simp only [powerAt,pow_add]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest

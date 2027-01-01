import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCut
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke PointCounts.CuspidalSurvival Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (w : LocalHecke.Prime) {n : ℕ} [NeZero n]

local notation "O" => (LocalInt w)
local notation "K" => LocalField w
local notation "π" => localPiInt w
local notation "ι" => algebraMap O K
local notation "Mat" => Matrix (Fin n) (Fin n) O

theorem uniform_prime : _root_.Prime π := by
  have nz : π ≠ 0 := fun h => (localPi w).ne_zero (congrArg Subtype.val h)
  exact (Ideal.span_singleton_prime nz).mp (resIdeal_isMaximal w).isPrime

theorem scale_entry {x : O} (h : ¬ π^2 ∣ x) : ∃ c : O, c*x = π := by
  have hp := uniform_prime w
  rcases ValuationRing.dvd_total x π with ⟨c,e⟩|⟨y,e⟩
  · exact ⟨c,(mul_comm _ _).trans e.symm⟩
  have no : ¬ π ∣ y := fun div => h (by rw [e,pow_two]; exact mul_dvd_mul_left _ div)
  obtain ⟨z,hz⟩ := (ValuationRing.dvd_total π y).resolve_left no
  have hy : IsUnit y := by
    rcases hp.irreducible.isUnit_or_isUnit hz with a|a
    · exact a
    apply False.elim
    apply no
    refine ⟨↑a.unit⁻¹,?_⟩
    rw [hz,mul_assoc,a.mul_val_inv,mul_one]
  obtain ⟨u,rfl⟩ := hy
  exact ⟨↑u⁻¹,by rw [e,mul_left_comm,Units.inv_mul,mul_one]⟩

/-- The dual of a single crossing entry is the opposite elementary
matrix. The same cyclic matrix detects all proper cuts. -/
theorem cross_trace (g : Matˣ) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ i j : Fin n, ∃ c : O, k ≤ i.val ∧ j.val < k ∧
      trace (shift (n := n) π * (g.inv * Matrix.single j i c * g.val)) = π := by
  obtain ⟨i,j,li,lj,hit⟩ := detects π (uniform_prime w) g k lo hi
  obtain ⟨c,eq⟩ := scale_entry w hit
  refine ⟨i,j,c,li,lj,?_⟩
  rw [trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm,trace_single_mul]
  exact eq

open private localPhase_int localPhase_piInv_ne_one from Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival
theorem additive (x y : K) : localPhase w (x+y) = localPhase w x * localPhase w y := by
  unfold localPhase
  rw [map_add,ATG.Phase.phase_add]

def pairing (X : Mat) := trace (shift (n := n) π * X)
def sign (X : Mat) : ℂ := localPhase w (ι (pairing w X) / (localPi w).val ^ 2)

theorem sign_mul (X Y : Mat) :
    sign w (X + Y + π^2 • (X*Y)) = sign w X * sign w Y := by
  have nz := (localPi w).ne_zero
  have e : pairing w (X + Y + π^2 • (X*Y)) =
      pairing w X + pairing w Y + π^2 * pairing w (X*Y) := by
    rw [pairing,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_add,trace_smul]
    rfl
  rw [sign,sign,sign,e,map_add,map_add,map_mul,map_pow,show ι π = (localPi w).val from rfl,
    add_div,add_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 nz),additive,additive,
    localPhase_int w (show ι (pairing w (X*Y)) ∈ LocalInt w from (pairing w (X*Y)).property),
    mul_one]

theorem visible (X : Mat) (h : pairing w X = π) : sign w X ≠ 1 := by
  have nz := (localPi w).ne_zero
  rw [sign,h,show ι π = (localPi w).val from rfl,pow_two,div_mul_eq_div_div,
    div_self nz,one_div,← Units.val_inv_eq_inv_val]
  exact localPhase_piInv_ne_one w

theorem crossing (g : Matˣ) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ i j : Fin n, ∃ c : O, k ≤ i.val ∧ j.val < k ∧
      sign w (g.inv * Matrix.single j i c * g.val) ≠ 1 := by
  obtain ⟨i,j,c,li,lj,e⟩ := cross_trace w g k lo hi
  exact ⟨i,j,c,li,lj,visible w _ e⟩

#print axioms crossing
#print axioms sign_mul
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

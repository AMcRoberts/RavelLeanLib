import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGSupport

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "O" => LocalInt w
local notation "L" => LocalField w
local notation "π" => localPiInt w
local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)
local notation "B" => (Fin n → Fin n → LocalInt w)

local notation "Ad" => 𝔸[ℚ]
local notation "Params" => Fin n → Fin n → Ad
local notation "Z" => Fin n → Fin n → ℤ
open Scalar.Cusp (ratInfRingEquiv)

omit [NeZero n] in
theorem digit_exact (x : O) (k : ℕ) :
    ∃ a : ℤ, (x.val - a) / (localPi w).val ^ k ∈ O := by
  induction k generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := liftDigit w (resMk w x)
    have eq : resMk w x = resMk w (a : O) := by rw [map_intCast,ha]
    have div := (resMk_eq_iff w _ _).mp eq
    have dz : (natGenerator w : L) ≠ 0 := by
      intro h
      have bad := gen_val w
      rw [h,map_zero] at bad
      exact WithZero.exp_ne_zero bad.symm
    have unit : (localPi w).val / (natGenerator w : L) ∈ O := by
      change Valued.v ((localPi w).val / (natGenerator w : L)) ≤ 1
      rw [map_div₀,val_localPi,gen_val,div_self WithZero.exp_ne_zero]
    have inv : (natGenerator w : L) / (localPi w).val ∈ O := by
      change Valued.v ((natGenerator w : L) / (localPi w).val) ≤ 1
      rw [map_div₀,gen_val,val_localPi,div_self WithZero.exp_ne_zero]
    have h : (x.val - a) / (natGenerator w : L) ∈ O := by
      have t := mul_mem div unit
      rw [← mul_div_assoc,div_mul_cancel₀ _ (localPi w).ne_zero] at t
      simpa using t
    let y : O := ⟨_,h⟩
    obtain ⟨b,hb⟩ := ih y
    refine ⟨a + (natGenerator w : ℤ) * b,?_⟩
    have e : (x.val - ((a + (natGenerator w : ℤ) * b : ℤ) : L)) =
        (y.val - b) * (natGenerator w : L) := by
      rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← sub_sub,sub_mul,
        show y.val * (natGenerator w : L) = x.val - a from div_mul_cancel₀ _ dz,mul_comm (b : L)]
    rw [e,pow_succ,mul_div_mul_comm]
    exact mul_mem hb inv

omit [NeZero n] in
theorem deep_parameters (k : ℕ) (z : Params)
    (real : ∀ i j, (z i j).1 = 0) (int : ∀ q : P, ∀ i j, (z i j).2 q ∈ LocalInt q)
    (ram : ∀ i j, (z i j).2 w / (localPi w).val ^ 4 ∈ O) :
    arch n (unipotent k z) = 1 ∧ levelFour w (finite n (unipotent k z)) := by
  have atq (q : P) : pr q (unipotent k z) =
      unipotent k (fun i j => (z i j).2 q) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((unipotent k z).val i j).2 q = _
    by_cases hit : i.val < k ∧ k ≤ j.val <;>
      simp only [unipotent,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,hit] <;>
      split <;> rfl
  refine ⟨?_,?_,?_⟩
  · apply Units.ext
    apply Matrix.ext
    intro i j
    change ratInfRingEquiv ((unipotent k z).val i j).1 = _
    simp only [unipotent,Matrix.add_apply,Matrix.of_apply,Units.val_one,Matrix.one_apply]
    split <;> split <;> simp [real]
    · change (1 : InfiniteAdeleRing ℚ) + (z i j).1 = 1
      rw [real,add_zero]
    · rfl
    · rfl
  · intro q
    change pr q (unipotent k z) ∈ _
    rw [atq,← compact_eq]
    exact ⟨unipotent k (fun i j => (⟨_,int q i j⟩ : LocalInt q)),unip_map _ _ _⟩
  let X : Matrix (Fin n) (Fin n) O := of fun i j =>
    if i.val < k ∧ k ≤ j.val then ⟨_,ram i j⟩ else 0
  refine ⟨X,?_⟩
  change (pr w (unipotent k z)).val = _
  rw [atq]
  apply Matrix.ext
  intro i j
  change (1 : Matrix (Fin n) (Fin n) L) i j +
    (if i.val < k ∧ k ≤ j.val then (z i j).2 w else 0) =
    (1 : Matrix (Fin n) (Fin n) L) i j + (localPi w).val ^ 4 * (X i j).val
  apply congrArg (_ + ·)
  by_cases hit : i.val < k ∧ k ≤ j.val
  · simp only [X,Matrix.of_apply,if_pos hit,mul_div_cancel₀ _ (pow_ne_zero 4 (localPi w).ne_zero)]
  simp [X,hit]

#print axioms digit_exact
#print axioms deep_parameters
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepeatedLaws

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} (p : LocalHecke.Prime)
local notation "K" => (glK p n)
local notation "R" => (ResField p)
local notation "O" => (LocalInt p)
local notation "L" => (LocalField p)
local notation "Γ" => GL (Fin n) ℤ


namespace Individual
open Rat.HeightOneSpectrum Scalar.Betti.Central
variable [NeZero n]

/-- Only the final column enters the complementary-sheet overlap test. -/
theorem last_whole (k : K)
    (h : ∀ i, i ≠ last n → (reduceK p n k).val i (last n) = 0) :
    whole p ((glHecke p n (n-1))⁻¹ * k.val * glHecke p n (n-1)) := by
  intro i l
  let d := fun i : Fin n => if i.val < n-1 then localPi p else 1
  change ((diagonal (fun a => (d a).inv) * k.val.val) * diagonal (fun a => (d a).val)) i l ∈ O
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  have a := k.property.1 i l
  unfold d
  split
  · rename_i hi
    split
    · rw [mul_comm _ (k.val.val i l),mul_assoc,(localPi p).inv_val,mul_one]
      exact a
    rename_i hl
    have el : l = last n := Fin.ext (show l.val = n-1 by omega)
    have ei : i ≠ last n := fun eq => (Nat.ne_of_lt hi) (congrArg Fin.val eq)
    have off : (reduceK p n k).val i l = 0 := el.symm ▸ h i ei
    have e : resMk p ((integral p k).val i l) = resMk p 0 := off.trans (map_zero _).symm
    have m := (resMk_eq_iff p _ _).mp e
    rw [Units.val_one,mul_one,show (localPi p).inv = _ from Units.val_inv_eq_inv_val (localPi p),
      mul_comm,← div_eq_mul_inv]
    rw [show (0:O).val = 0 from rfl,sub_zero] at m
    exact m
  rw [show (1 : Lˣ).inv = 1 from rfl,one_mul]
  split
  · exact mul_mem a (localPi_mem_int p)
  rw [Units.val_one,mul_one]
  exact a

omit [NeZero n] in
theorem col_entry (A B : Matrix (Fin n) (Fin n) R) (i j l : Fin n)
    (h : ∀ k, k ≠ j → B k l = 0) :
    (A*B) i l = A i j * B j l := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by rw [h k hk,mul_zero])

theorem col_nonzero (A : GL (Fin n) R) (j : Fin n)
    (h : ∀ k, k ≠ j → A.val k (last n) = 0) : A.val j (last n) ≠ 0 := by
  have e := congrFun (congrFun A.inv_val (last n)) (last n)
  rw [col_entry p _ _ _ j _ h,Matrix.one_apply_eq] at e
  exact right_ne_zero_of_mul (e.trans_ne one_ne_zero)

theorem col_inverse (A : GL (Fin n) R) (j : Fin n)
    (h : ∀ k, k ≠ j → A.val k (last n) = 0) (i : Fin n) (ne : i ≠ last n) :
    A.inv i j = 0 := by
  have e := congrFun (congrFun A.inv_val i) (last n)
  rw [col_entry p _ _ _ j _ h,Matrix.one_apply_ne ne] at e
  exact (mul_eq_zero.mp e).resolve_right (col_nonzero p A j h)

theorem col_overlap (a b : K) (j : Fin n)
    (ha : ∀ i, i ≠ j → (reduceK p n a).val i (last n) = 0)
    (hb : ∀ i, i ≠ j → (reduceK p n b).val i (last n) = 0) :
    a⁻¹ * b ∈ overlap K (glHecke p n (n-1)) := by
  have forward (u v : K)
      (hu : ∀ i, i ≠ j → (reduceK p n u).val i (last n) = 0)
      (hv : ∀ i, i ≠ j → (reduceK p n v).val i (last n) = 0) :
      whole p ((glHecke p n (n-1))⁻¹ * (u⁻¹*v).val * glHecke p n (n-1)) := by
    apply last_whole
    intro i hi
    rw [map_mul,map_inv,Units.val_mul,col_entry p _ _ _ j _ hv]
    change (reduceK p n u).inv i j * _ = 0
    rw [col_inverse p _ j hu _ hi,zero_mul]
  rw [mem_overlap]
  refine ⟨forward a b ha hb,?_⟩
  let Y := glHecke p n (n-1)
  change whole p (Y⁻¹ * (a⁻¹*b).val * Y)⁻¹
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,
    ← Subgroup.coe_inv,_root_.mul_inv_rev,inv_inv]
  exact forward b a hb ha

#print axioms col_overlap
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicNonreturn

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
variable (w : LocalHecke.Prime) (F : Finset LocalHecke.Prime)
local notation "Z" => ZMod (natGenerator w ^ 4)
local notation "X" => glHecke p n 1

def stabilizes (l : K) : Prop :=
  ∃ g : Γ, Fixes F g ∧ deep w g ∧ (intAt p n g).val * X = X * l.val

omit [NeZero n] in
theorem stable_one : stabilizes p w F (1 : K) := by
  refine ⟨1,fun _ _ => map_one _,map_one _,?_⟩
  rw [map_one,Subgroup.coe_one,one_mul,mul_one]

omit [NeZero n] in
theorem stable_mul {l m : K} (a : stabilizes p w F l) (b : stabilizes p w F m) :
    stabilizes p w F (l*m) := by
  obtain ⟨g,hg,dg,eg⟩ := a
  obtain ⟨h,hh,dh,eh⟩ := b
  refine ⟨g*h,fun q hq => by rw [map_mul,hg q hq,hh q hq,one_mul],?_,?_⟩
  · unfold deep at *
    rw [map_mul,dg,dh,one_mul]
  rw [map_mul,Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc,eh,← mul_assoc,eg,mul_assoc]

omit [NeZero n] in
theorem stable_inv {l : K} (a : stabilizes p w F l) : stabilizes p w F l⁻¹ := by
  obtain ⟨g,hg,dg,eg⟩ := a
  refine ⟨g⁻¹,fun q hq => by rw [map_inv,hg q hq,inv_one],?_,?_⟩
  · unfold deep at *
    rw [map_inv,dg,inv_one]
  rw [map_inv,Subgroup.coe_inv,Subgroup.coe_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,eg,
    mul_inv_cancel_right]

omit [NeZero n] in
theorem coefficient (hp : p ∉ F) (ne : p ≠ w) (frontRow : Prop) [Decidable frontRow] (a : R) :
    ∃ (z : ℤ) (b : O), (∀ q ∈ F, (z : ResField q) = 0) ∧ (z : Z) = 0 ∧
      resMk p b = a ∧ (z : L) = (if frontRow then localPi p else 1).val * b.val := by
  by_cases h : frontRow
  · let c : O := ⟨(natGenerator p : L) / (localPi p).val,by
      change Valued.v ((natGenerator p : L) / (localPi p).val) ≤ 1
      rw [map_div₀,gen_val,val_localPi,div_self WithZero.exp_ne_zero]⟩
    have nz : resMk p c ≠ 0 := by
      rw [Ne,resMk_eq_zero_iff]
      change ¬ Valued.v ((natGenerator p : L) / (localPi p).val) < 1
      rw [map_div₀,gen_val,val_localPi,div_self WithZero.exp_ne_zero]
      exact lt_irrefl _
    obtain ⟨d,hd,away,dw⟩ := digit p w F hp ne (a / resMk p c)
    refine ⟨(natGenerator p : ℤ)*d,c * (d : O),fun q hq => by rw [Int.cast_mul,away q hq,mul_zero],
      by rw [Int.cast_mul,dw,mul_zero],?_,?_⟩
    · rw [map_mul,map_intCast,hd,mul_div_cancel₀ _ nz]
    rw [if_pos h,Int.cast_mul,Int.cast_natCast]
    change _ = (localPi p).val * ((natGenerator p : L) / (localPi p).val * ((d : O) : L))
    rw [← mul_assoc,mul_div_cancel₀ _ (localPi p).ne_zero]
    simp
  obtain ⟨d,hd,away,dw⟩ := digit p w F hp ne a
  exact ⟨d,(d : O),away,dw,by rw [map_intCast,hd],by rw [if_neg h,Units.val_one,one_mul]; simp⟩

theorem lift_transvection (hp : p ∉ F) (ne : p ≠ w)
    (i j : Fin n) (hij : i ≠ j) (hj : j ≠ 0) (a : R) :
    ∃ l : K, stabilizes p w F l ∧ (reduceK p n l).val = transvection i j a := by
  obtain ⟨z,b,away,dw,red,entry⟩ := coefficient p w F hp ne (i.val < 1) a
  let t : TransvectionStruct (Fin n) ℤ := ⟨i,j,hij,z⟩
  let g : Γ := ⟨t.toMatrix,t.inv.toMatrix,t.mul_inv,t.inv_mul⟩
  let s : TransvectionStruct (Fin n) O := ⟨i,j,hij,b⟩
  let m : GL (Fin n) O := ⟨s.toMatrix,s.inv.toMatrix,s.mul_inv,s.inv_mul⟩
  let l : K := ⟨GeneralLinearGroup.map (algebraMap O L) m,
    fun x y => (m.val x y).property,fun x y => (m.inv x y).property⟩
  have trivial {B : Type} [CommRing B] (hz : (z : B) = 0) :
      GeneralLinearGroup.map (algebraMap ℤ B) g = 1 := by
    apply Units.ext
    ext x y
    change algebraMap ℤ B (transvection i j z x y) = (1 : Matrix _ _ _) x y
    simp only [transvection,Matrix.add_apply,map_add,Matrix.single_apply,Matrix.one_apply,
      apply_ite (algebraMap ℤ B),map_one,map_zero,show algebraMap ℤ B z = 0 from hz,ite_self,add_zero]
  refine ⟨l,⟨g,fun q hq => trivial (away q hq),trivial dw,?_⟩,?_⟩
  · apply Units.ext
    apply Matrix.ext
    intro x y
    let d := fun x : Fin n => (if x.val < 1 then localPi p else 1).val
    change ((intAt p n g).val.val * diagonal d) x y = (diagonal d * l.val.val) x y
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change algebraMap ℤ L (transvection i j z x y) * d y =
      d x * algebraMap O L (transvection i j b x y)
    by_cases eq : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := eq
      have last : ¬ y.val < 1 := fun h => hj (Fin.ext (by simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)))
      simp only [transvection,Matrix.add_apply,Matrix.one_apply_ne hij,Matrix.single_apply_same,
        zero_add,d,if_neg last,Units.val_one,mul_one]
      simpa using entry
    have h : ¬ (i = x ∧ j = y) := fun u => eq ⟨u.1.symm,u.2.symm⟩
    simp only [transvection,Matrix.add_apply,Matrix.single_apply,h,if_false,add_zero,
      Matrix.one_apply,apply_ite (algebraMap ℤ L),apply_ite (algebraMap O L),map_one,map_zero]
    by_cases ex : x = y
    · subst x; simp
    simp [ex]
  apply Matrix.ext
  intro x y
  have eq : (integral p l).val x y = m.val x y := Subtype.ext rfl
  change resMk p ((integral p l).val x y) = _
  rw [eq]
  change resMk p (transvection i j b x y) = _
  simp only [transvection,Matrix.add_apply,map_add,Matrix.single_apply,Matrix.one_apply,
    apply_ite (resMk p),map_one,map_zero,red]

#print axioms lift_transvection
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

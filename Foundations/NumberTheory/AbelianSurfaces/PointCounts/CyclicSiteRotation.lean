import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteContrast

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
variable (w : LocalHecke.Prime)
local notation "Z" => ZMod (natGenerator w ^ 4)

def deep (g : Γ) : Prop := GeneralLinearGroup.map (algebraMap ℤ Z) g = 1

theorem digit (F : Finset LocalHecke.Prime) (hp : p ∉ F) (ne : p ≠ w) (x : R) :
    ∃ a : ℤ, (a : R) = x ∧ (∀ q ∈ F, (a : ResField q) = 0) ∧ (a : Z) = 0 := by
  let b := natGenerator w ^ 4
  have nz : (b : R) ≠ 0 := by
    rw [show b = natGenerator w ^ 4 from rfl,Nat.cast_pow]
    exact pow_ne_zero _ (fun e => ne ((prime_digit p w).mp e))
  obtain ⟨a,ha,away⟩ := separateDigit p F hp (x / (b : R))
  refine ⟨a * (b : ℤ),?_,fun q hq => ?_,?_⟩
  · rw [Int.cast_mul,Int.cast_natCast,ha,div_mul_cancel₀ _ nz]
  · rw [Int.cast_mul,away q hq,zero_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mpr (dvd_mul_left _ _)

theorem deep_frame (F : Finset LocalHecke.Prime) (hp : p ∉ F) (ne : p ≠ w) (M : Matrix (Fin n) (Fin n) R) (nz : M.det ≠ 0) :
    ∃ g : Γ, (Fixes F g ∧ deep w g) ∧ ∃ d : Fin n → R,
      M = (GeneralLinearGroup.map (algebraMap ℤ R) g).val * diagonal d := by
  let reduce := GeneralLinearGroup.map (n:=Fin n) (algebraMap ℤ R)
  let P (A : Matrix (Fin n) (Fin n) R) :=
    ∀ e : Fin n → R, (∀ i, e i ≠ 0) → ∃ g : Γ, (Fixes F g ∧ deep w g) ∧ ∃ d : Fin n → R,
      (∀ i, d i ≠ 0) ∧ diagonal e * A = (reduce g).val * diagonal d
  have h : P M := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P M nz
    · intro D hD e he
      rw [det_diagonal] at hD
      refine ⟨1,⟨fun _ _ => map_one _,map_one _⟩,fun i => e i * D i,fun i => mul_ne_zero (he i) ?_,?_⟩
      · exact fun zero => hD (Finset.prod_eq_zero (Finset.mem_univ i) zero)
      rw [map_one,Units.val_one,Matrix.one_mul,diagonal_mul_diagonal]
    · intro t e he
      obtain ⟨a,ha,away,dz⟩ := digit p w F hp ne (e t.i * t.c / e t.j)
      let z : TransvectionStruct (Fin n) ℤ := ⟨t.i,t.j,t.hij,a⟩
      let g : Γ := ⟨z.toMatrix,z.inv.toMatrix,z.mul_inv,z.inv_mul⟩
      have red : (reduce g).val = transvection t.i t.j (e t.i * t.c / e t.j) := by
        ext i j
        change algebraMap ℤ R (transvection t.i t.j a i j) = _
        simp only [transvection,Matrix.add_apply,map_add,Matrix.single_apply,Matrix.one_apply,
          apply_ite (algebraMap ℤ R),map_one,map_zero,show algebraMap ℤ R a = _ from ha]
      have fixed : Fixes F g := by
        intro q hq
        apply Units.ext
        ext i j
        change algebraMap ℤ (ResField q) (transvection t.i t.j a i j) = (1 : Matrix _ _ _) i j
        simp only [transvection,Matrix.add_apply,map_add,Matrix.single_apply,Matrix.one_apply,
          apply_ite (algebraMap ℤ (ResField q)),map_one,map_zero,
          show algebraMap ℤ (ResField q) a = 0 from away q hq,ite_self,add_zero]
      have dg : deep w g := by
        apply Units.ext
        ext i j
        change algebraMap ℤ Z (transvection t.i t.j a i j) = (1 : Matrix _ _ _) i j
        simp only [transvection,Matrix.add_apply,map_add,Matrix.single_apply,Matrix.one_apply,
          apply_ite (algebraMap ℤ Z),map_one,map_zero,
          show algebraMap ℤ Z a = 0 from dz,ite_self,add_zero]
      refine ⟨g,⟨fixed,dg⟩,e,he,?_⟩
      rw [red]
      ext i j
      rw [Matrix.diagonal_mul,TransvectionStruct.toMatrix,Matrix.mul_diagonal]
      by_cases hi : i = t.i
      · subst i
        by_cases hj : j = t.j
        · subst j
          simp [transvection,t.hij,div_mul_cancel₀ _ (he t.j)]
        simp only [transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,Ne.symm hj, and_false, if_false,add_zero]
        split
        · rename_i eq; subst j; simp
        · simp
      simp only [transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,Ne.symm hi, false_and, if_false,add_zero]
      split
      · rename_i eq; subst j; simp
      · simp
    · intro A B _ _ hA hB e he
      obtain ⟨a,sa,f,hf,af⟩ := hA e he
      obtain ⟨b,sb,d,hd,bd⟩ := hB f hf
      exact ⟨a*b,⟨fun q hq => by rw [map_mul,sa.1 q hq,sb.1 q hq,one_mul],
        by unfold deep; rw [map_mul,show GeneralLinearGroup.map (algebraMap ℤ Z) a = 1 from sa.2,
          show GeneralLinearGroup.map (algebraMap ℤ Z) b = 1 from sb.2,one_mul]⟩,d,hd,by rw [← Matrix.mul_assoc,af,Matrix.mul_assoc,bd,
        map_mul,Units.val_mul,Matrix.mul_assoc]⟩
  obtain ⟨g,fix,d,_,eq⟩ := h (fun _ => 1) (fun _ => one_ne_zero)
  rw [diagonal_one,Matrix.one_mul] at eq
  exact ⟨g,fix,d,eq⟩


theorem deep_reach (F : Finset LocalHecke.Prime) (hp : p ∉ F) (ne : p ≠ w) (j : ℕ) (s : Sheets K (glHecke p n j)) :
    ∃ g : Γ, (Fixes F g ∧ deep w g) ∧ (QuotientGroup.mk (intAt p n g) : Sheets K (glHecke p n j)) = s := by
  let k := s.out
  obtain ⟨g,fix,d,eq⟩ := deep_frame p w F hp ne (reduceK p n k).val (reduceK p n k).det_ne_zero
  refine ⟨g,fix,Eq.trans ?_ (Quotient.out_eq' s)⟩
  apply QuotientGroup.eq.mpr
  apply diagonal_overlap p _ _ d
  change (reduceK p n ((intAt p n g)⁻¹ * k)).val = _
  rw [map_mul,map_inv,Units.val_mul,eq,reduce_int,← Matrix.mul_assoc]
  rw [show (GeneralLinearGroup.map (algebraMap ℤ R) g)⁻¹.val *
    (GeneralLinearGroup.map (algebraMap ℤ R) g).val = 1 from
      (GeneralLinearGroup.map (algebraMap ℤ R) g).inv_val,Matrix.one_mul]


variable {S : Finset LocalHecke.Prime}
theorem deep_move (r : HeckeConstraint n S) (ne : r.p ≠ w)
    (F : Finset LocalHecke.Prime) (hp : r.p ∉ F) (s t : r.Sheet) :
    ∃ g : Γ, Fixes F g ∧ deep w g ∧ perm r g s = t := by
  obtain ⟨a,⟨ha,da⟩,ea⟩ := deep_reach r.p w F hp ne r.j s
  obtain ⟨b,⟨hb,db⟩,eb⟩ := deep_reach r.p w F hp ne r.j t
  refine ⟨b*a⁻¹,fun q hq => by rw [map_mul,map_inv,hb q hq,ha q hq,inv_one,one_mul],?_,?_⟩
  · unfold deep at *
    rw [map_mul,map_inv,db,da,inv_one,one_mul]
  rw [← ea,← eb]
  change (QuotientGroup.mk (intAt r.p n (b*a⁻¹) * intAt r.p n a) : r.Sheet) = QuotientGroup.mk (intAt r.p n b)
  rw [map_mul,map_inv,inv_mul_cancel_right]

theorem deep_level (g : Γ) (h : deep w g) :
    levelFour w (ratFinite n (toRat n g)) := by
  refine ⟨int_level g,?_⟩
  rw [intAt_spec]
  let π := (localPi w).val
  let E := (intAt w n g).val.val
  have unit : (natGenerator w : LocalField w) / π ∈ LocalInt w := by
    change Valued.v ((natGenerator w : LocalField w) / (localPi w).val) ≤ 1
    rw [map_div₀,gen_val,val_localPi,div_self WithZero.exp_ne_zero]
  have ent (i j : Fin n) : (E i j - (1 : Matrix (Fin n) (Fin n) (LocalField w)) i j) / π^4 ∈ LocalInt w := by
    let d := g.val i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j
    have hd : (d : Z) = 0 := by
      have e := congrArg (fun a : GL (Fin n) Z => a.val i j) h
      change algebraMap ℤ Z (g.val i j) = (1 : Matrix _ _ Z) i j at e
      rw [show d = _ from rfl,Int.cast_sub,sub_eq_zero]
      change ((g.val i j : ℤ) : Z) = (1 : Matrix (Fin n) (Fin n) Z) i j at e
      simpa only [Matrix.one_apply,Int.cast_ite,Int.cast_zero,Int.cast_one] using e
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
    have eq : E i j - (1 : Matrix (Fin n) (Fin n) (LocalField w)) i j = (d : LocalField w) := by
      change algebraMap ℤ (LocalField w) (g.val i j) - _ = _
      simp [d,Matrix.one_apply]
    rw [eq,hb,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,mul_div_right_comm,← div_pow]
    exact mul_mem (pow_mem unit 4) (by simp)
  let X : Matrix (Fin n) (Fin n) (LocalInt w) :=
    of fun i j => ⟨_,ent i j⟩
  refine ⟨X,?_⟩
  apply Matrix.ext
  intro i j
  change E i j = (1 : Matrix (Fin n) (Fin n) (LocalField w)) i j + π^4 *
    ((E i j - (1 : Matrix (Fin n) (Fin n) (LocalField w)) i j) / π^4)
  rw [mul_div_cancel₀ _ (pow_ne_zero 4 (localPi w).ne_zero),add_sub_cancel]

#print axioms deep_move
#print axioms deep_level
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

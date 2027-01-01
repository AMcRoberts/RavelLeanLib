import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicField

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

def intAt (n : ℕ) : GL (Fin n) ℤ →* glK p n where
  toFun g := ⟨GeneralLinearGroup.map (algebraMap ℤ L) g,by
    constructor
    · intro i j
      change algebraMap ℤ L (g.val i j) ∈ O
      simp
    intro i j
    change algebraMap ℤ L (g.inv i j) ∈ O
    simp⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

def toRat (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℚ := GeneralLinearGroup.map (algebraMap ℤ ℚ)

theorem intAt_spec (g : Γ) :
    projGLAt n p (ratFinite n (toRat n g)) = (intAt p n g).val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change algebraMap ℚ L (algebraMap ℤ ℚ (g.val i j)) = algebraMap ℤ L (g.val i j)
  simp

theorem int_level (g : Γ) : ratFinite n (toRat n g) ∈ integralLevelGL n := by
  intro q
  rw [intAt_spec]
  exact (intAt q n g).property

theorem liftDigit (z : R) : ∃ a : ℤ, (a : R) = z := by
  obtain ⟨b,rfl⟩ := (resEquiv p).surjective z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a,rfl⟩ := Rat.int_algebraMap_surjective (𝓞 ℚ) x
  exact ⟨a,by simp⟩

open Rat.HeightOneSpectrum Scalar.Betti.Central

theorem prime_digit (q : LocalHecke.Prime) :
    (natGenerator q : ResField p) = 0 ↔ p = q := by
  have e : resMk p (natGenerator q : O) = (natGenerator q : R) := map_natCast _ _
  rw [← e,resMk_eq_zero_iff,show ((natGenerator q : O) : L) = (natGenerator q : L) by simp]
  by_cases h : p = q
  · subst q
    rw [gen_val,← WithZero.exp_zero,WithZero.exp_lt_exp]
    exact iff_of_true (by decide) rfl
  rw [gen_else q p h]
  exact iff_of_false (lt_irrefl _) h

def Fixes (F : Finset LocalHecke.Prime) (g : Γ) : Prop :=
  ∀ q ∈ F, GeneralLinearGroup.map (algebraMap ℤ (ResField q)) g = 1

theorem separateDigit (F : Finset LocalHecke.Prime) (hp : p ∉ F) (x : R) :
    ∃ a : ℤ, (a : R) = x ∧ ∀ q ∈ F, (a : ResField q) = 0 := by
  let b := ∏ q ∈ F, natGenerator q
  have nz : (b : R) ≠ 0 := by
    unfold b
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq =>
      fun e => hp (((prime_digit p q).mp e).symm ▸ hq)
  obtain ⟨a,ha⟩ := liftDigit p (x / (b : R))
  refine ⟨a * (b : ℤ),?_,fun q hq => ?_⟩
  · rw [Int.cast_mul,Int.cast_natCast,ha,div_mul_cancel₀ _ nz]
  rw [Int.cast_mul,Int.cast_natCast]
  unfold b
  rw [Nat.cast_prod,Finset.prod_eq_zero hq ((prime_digit q q).mpr rfl),mul_zero]

/-- Keep an arbitrary invertible diagonal on the left through elimination.
It is moved to the right, where it stabilizes the Hecke column. -/
theorem residue_frame_away (F : Finset LocalHecke.Prime) (hp : p ∉ F) (M : Matrix (Fin n) (Fin n) R) (nz : M.det ≠ 0) :
    ∃ g : Γ, Fixes F g ∧ ∃ d : Fin n → R,
      M = (GeneralLinearGroup.map (algebraMap ℤ R) g).val * diagonal d := by
  let reduce := GeneralLinearGroup.map (n:=Fin n) (algebraMap ℤ R)
  let P (A : Matrix (Fin n) (Fin n) R) :=
    ∀ e : Fin n → R, (∀ i, e i ≠ 0) → ∃ g : Γ, Fixes F g ∧ ∃ d : Fin n → R,
      (∀ i, d i ≠ 0) ∧ diagonal e * A = (reduce g).val * diagonal d
  have h : P M := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P M nz
    · intro D hD e he
      rw [det_diagonal] at hD
      refine ⟨1,fun _ _ => map_one _,fun i => e i * D i,fun i => mul_ne_zero (he i) ?_,?_⟩
      · exact fun zero => hD (Finset.prod_eq_zero (Finset.mem_univ i) zero)
      rw [map_one,Units.val_one,Matrix.one_mul,diagonal_mul_diagonal]
    · intro t e he
      obtain ⟨a,ha,away⟩ := separateDigit p F hp (e t.i * t.c / e t.j)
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
      refine ⟨g,fixed,e,he,?_⟩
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
      exact ⟨a*b,fun q hq => by rw [map_mul,sa q hq,sb q hq,one_mul],d,hd,by rw [← Matrix.mul_assoc,af,Matrix.mul_assoc,bd,
        map_mul,Units.val_mul,Matrix.mul_assoc]⟩
  obtain ⟨g,fix,d,_,eq⟩ := h (fun _ => 1) (fun _ => one_ne_zero)
  rw [diagonal_one,Matrix.one_mul] at eq
  exact ⟨g,fix,d,eq⟩


def reduceK (n : ℕ) : glK p n →* GL (Fin n) R :=
  let inc : glK p n →* GL (Fin n) O :=
    { toFun := integral p
      map_one' := Units.ext (lift_inj p (by rw [Units.val_one,map_one]; rfl))
      map_mul' := fun a b => Units.ext (lift_inj p (by rw [Units.val_mul,map_mul]; rfl)) }
  (GeneralLinearGroup.map (resMk p)).comp inc

theorem reduce_int (g : Γ) : reduceK p n (intAt p n g) =
    GeneralLinearGroup.map (algebraMap ℤ R) g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have entry : (integral p (intAt p n g)).val i j = (g.val i j : O) := by
    apply Subtype.ext
    change algebraMap ℤ L (g.val i j) = _
    simp
  change resMk p ((integral p (intAt p n g)).val i j) = algebraMap ℤ R (g.val i j)
  rw [entry]
  simp

theorem conjugate_whole (k : K) (j : ℕ)
    (off : ∀ i l : Fin n, i ≠ l → (reduceK p n k).val i l = 0) :
    whole p ((glHecke p n j)⁻¹ * k.val * glHecke p n j) := by
  intro i l
  let d := fun i : Fin n => if i.val < j then localPi p else 1
  change ((diagonal (fun a => (d a).inv) * k.val.val) * diagonal (fun a => (d a).val)) i l ∈ O
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  have h := k.property.1 i l
  unfold d
  split
  · rename_i hi
    split
    · rw [mul_comm _ (k.val.val i l),mul_assoc,(localPi p).inv_val,mul_one]
      exact h
    rename_i hl
    have e : resMk p ((integral p k).val i l) = resMk p 0 :=
      (off i l (by omega)).trans (map_zero _).symm
    have m := (resMk_eq_iff p _ _).mp e
    rw [Units.val_one,mul_one,show (localPi p).inv = _ from Units.val_inv_eq_inv_val (localPi p),mul_comm,← div_eq_mul_inv]
    rw [show (0:O).val = 0 from rfl,sub_zero] at m
    exact m
  rw [show (1 : Lˣ).inv = 1 from rfl,one_mul]
  split
  · exact mul_mem h (localPi_mem_int p)
  rw [Units.val_one,mul_one]
  exact h

theorem diagonal_overlap (k : K) (j : ℕ) (d : Fin n → R)
    (eq : (reduceK p n k).val = diagonal d) :
    k ∈ overlap K (glHecke p n j) := by
  rw [mem_overlap]
  refine ⟨conjugate_whole p k j (fun i l h => by rw [eq,diagonal_apply_ne _ h]),?_⟩
  have inv : ∀ i l : Fin n, i ≠ l → (reduceK p n k⁻¹).val i l = 0 := by
    intro i l ne
    have a := (reduceK p n k).val_inv
    rw [eq] at a
    have nz : d i ≠ 0 := by
      have b := congrFun (congrFun a i) i
      rw [Matrix.diagonal_mul,one_apply_eq] at b
      exact left_ne_zero_of_mul (b.trans_ne one_ne_zero)
    have b := congrFun (congrFun a i) l
    rw [Matrix.diagonal_mul,one_apply_ne ne] at b
    rw [map_inv]
    exact (mul_eq_zero.mp b).resolve_left nz
  have h := conjugate_whole p k⁻¹ j inv
  change whole p ((glHecke p n j)⁻¹ * k.val * glHecke p n j)⁻¹
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc]
  exact h

theorem reach_away (F : Finset LocalHecke.Prime) (hp : p ∉ F) (j : ℕ) (s : Sheets K (glHecke p n j)) :
    ∃ g : Γ, Fixes F g ∧ (QuotientGroup.mk (intAt p n g) : Sheets K (glHecke p n j)) = s := by
  let k := s.out
  obtain ⟨g,fix,d,eq⟩ := residue_frame_away p F hp (reduceK p n k).val (reduceK p n k).det_ne_zero
  refine ⟨g,fix,Eq.trans ?_ (Quotient.out_eq' s)⟩
  apply QuotientGroup.eq.mpr
  apply diagonal_overlap p _ _ d
  change (reduceK p n ((intAt p n g)⁻¹ * k)).val = _
  rw [map_mul,map_inv,Units.val_mul,eq,reduce_int,← Matrix.mul_assoc]
  rw [show (GeneralLinearGroup.map (algebraMap ℤ R) g)⁻¹.val *
    (GeneralLinearGroup.map (algebraMap ℤ R) g).val = 1 from
      (GeneralLinearGroup.map (algebraMap ℤ R) g).inv_val,Matrix.one_mul]

theorem reach_sheet (j : ℕ) (s : Sheets K (glHecke p n j)) :
    ∃ g : Γ, (QuotientGroup.mk (intAt p n g) : Sheets K (glHecke p n j)) = s := by
  obtain ⟨g,_,e⟩ := reach_away p ∅ (Finset.notMem_empty _) j s
  exact ⟨g,e⟩

#print axioms reach_away
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

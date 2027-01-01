import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSheetAction

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "Γ" => GL (Fin n) ℤ
local notation "G" => GL (Fin n) 𝔸[ℚ]

def point (r : Rows) (s : r.Sheet) := matrixAt r.p (s.out.val * glHecke r.p n r.j)
def perm (r : Rows) : Γ →* Equiv.Perm r.Sheet :=
  (MulAction.toPermHom (glK r.p n) r.Sheet).comp (intAt r.p n)

theorem transitive (r : Rows) (s t : r.Sheet) : ∃ g : Γ, perm r g s = t := by
  obtain ⟨a,ea⟩ := reach_sheet r.p r.j s
  obtain ⟨b,eb⟩ := reach_sheet r.p r.j t
  refine ⟨b*a⁻¹,?_⟩
  rw [← ea,← eb]
  change QuotientGroup.mk (intAt r.p n (b*a⁻¹) * intAt r.p n a) =
    (QuotientGroup.mk (intAt r.p n b) : r.Sheet)
  rw [map_mul,map_inv,inv_mul_cancel_right]

def shiftBy (g : Γ) : G := ratAdele n (toRat n g)⁻¹

theorem shift_integral (g : Γ) : finite n (shiftBy g) ∈ integralLevelGL n := by
  rw [shiftBy,finite_ratAdele,map_inv]
  exact (integralLevelGL n).inv_mem (int_level g)

theorem slide (p : LocalHecke.Prime) (g : Γ) (x : LocalGL p n) :
    matrixAt p x * shiftBy g =
    shiftBy g * matrixAt p ((intAt p n g).val * x * (intAt p n g).val⁻¹) := by
  apply joint
  · rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
  rw [map_mul,map_mul,matrix_at,matrix_at]
  apply finite_slide
  rw [shiftBy,finite_ratAdele,map_inv,map_inv,intAt_spec,← mul_assoc _ _ (intAt p n g).val⁻¹,
    inv_mul_cancel_left]

theorem by_coset (r : Rows) (φ : space n) (u : IsUnramified r.p φ.val)
    (k : glK r.p n) :
    φ.val (point r (QuotientGroup.mk k)) = φ.val (matrixAt r.p (k.val * glHecke r.p n r.j)) := by
  have e := QuotientGroup.eq.mp (column_eq (glK r.p n) (glHecke r.p n r.j) k)
  let a := (QuotientGroup.mk k : r.Sheet).out.val * glHecke r.p n r.j
  let b := k.val * glHecke r.p n r.j
  have h : a⁻¹ * b ∈ maximalCompact n r.p := by rw [compact_eq]; exact e
  have eq := u _ h (matrixAt r.p a)
  rw [← map_mul,mul_inv_cancel_left] at eq
  exact eq.symm

theorem moved (r : Rows) (φ : space n) (u : IsUnramified r.p φ.val)
    (g : Γ) (s : r.Sheet) :
    φ.val (point r s * shiftBy g) = φ.val (point r (perm r g s)) := by
  have h : (intAt r.p n g).val⁻¹ ∈ maximalCompact n r.p := by
    rw [compact_eq]
    exact (glK r.p n).inv_mem (intAt r.p n g).property
  have eq : perm r g s = QuotientGroup.mk (intAt r.p n g * s.out) := by
    change (intAt r.p n g) • s = (intAt r.p n g) • (QuotientGroup.mk s.out : r.Sheet)
    exact congrArg (fun t : r.Sheet => intAt r.p n g • t) (Quotient.out_eq' s).symm
  rw [eq,by_coset r φ u]
  unfold point
  rw [slide,shiftBy,φ.property.2.2.1,map_mul (matrixAt r.p),u _ h,Subgroup.coe_mul,mul_assoc]

variable {I : Type} [Fintype I] (R : I → HeckeConstraint n S)

def rotations : Γ →* (∀ i, Equiv.Perm (R i).Sheet) where
  toFun g i := perm (R i) g
  map_one' := funext fun i => map_one (perm (R i))
  map_mul' a b := funext fun i => map_mul (perm (R i)) a b

abbrev GroupImage := (rotations R).range

instance imageFinite : Finite (GroupImage R) := by
  let _ : ∀ i, Fintype (R i).Sheet :=
    fun i => localSheetsGLFintype (R i).p n (R i).j (R i).hj
  infer_instance

local instance imageFintype : Fintype (GroupImage R) := Fintype.ofFinite _

def rep (a : GroupImage R) : Γ := a.property.choose

omit [Fintype I] in
theorem rep_eq (a : GroupImage R) (i : I) : perm (R i) (rep R a) = a.val i :=
  congrFun a.property.choose_spec i

/- The common rotation in the average preserves and reflects the ATG
test on the two actual sheet labels, even when the incoming pair changes. -/
omit [Fintype I] in
theorem rotation_exits_iff (a : GroupImage R) (i : I) (s t : (R i).Sheet)
    (b c : Fin (R i).degree × Fin (R i).degree) :
    let _ := localSheetsGLFintype (R i).p n (R i).j (R i).hj
    let idx := Fintype.equivFin (R i).Sheet
    (idx (perm (R i) (rep R a) s),idx (perm (R i) (rep R a) t)) ∈
      PointCounts.HeckeCoincidence.exits (R i).degree_pos b ↔
    (idx s,idx t) ∈ PointCounts.HeckeCoincidence.exits (R i).degree_pos c := by
  let _ := localSheetsGLFintype (R i).p n (R i).j (R i).hj
  let idx := Fintype.equivFin (R i).Sheet
  let π := perm (R i) (rep R a)
  exact (PointCounts.HeckeCoincidence.exits_iff (R i).degree_pos b (idx (π s)) (idx (π t))).trans
    (idx.apply_eq_iff_eq.trans (π.apply_eq_iff_eq.trans
      (idx.apply_eq_iff_eq.symm.trans
        (PointCounts.HeckeCoincidence.exits_iff (R i).degree_pos c (idx s) (idx t)).symm)))

def total : Module.End ℂ ↥(space n) :=
  ∑ a : GroupImage R, transport (shiftBy (rep R a))

theorem total_at (φ : space n) (x : G) :
    (total R φ).val x = ∑ a : GroupImage R, φ.val (x * shiftBy (rep R a)) := by
  simp only [total,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  rfl

theorem total_point (i : I) (φ : space n) (u : IsUnramified (R i).p φ.val)
    (s : (R i).Sheet) :
    (total R φ).val (point (R i) s) =
      ∑ a : GroupImage R, φ.val (point (R i) ((a.val i) s)) := by
  rw [total_at]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [moved _ _ u,rep_eq]

theorem constant_on_sheets (i : I) (φ : space n) (u : IsUnramified (R i).p φ.val)
    (s t : (R i).Sheet) :
    (total R φ).val (point (R i) s) = (total R φ).val (point (R i) t) := by
  obtain ⟨g,h⟩ := transitive (R i) s t
  let b : GroupImage R := ⟨rotations R g,g,rfl⟩
  rw [total_point R i φ u s,total_point R i φ u t,← h]
  exact (Equiv.sum_comp (Equiv.mulRight b)
    (fun a : GroupImage R => φ.val (point (R i) ((a.val i) s)))).symm

def meanOp : Module.End ℂ ↥(space n) :=
  (Fintype.card (GroupImage R) : ℂ)⁻¹ • total R

theorem mean_eval (φ : space n) (g : G) :
    (meanOp R φ).val g =
      (Fintype.card (GroupImage R) : ℂ)⁻¹ * ∑ a : GroupImage R, φ.val (g * shiftBy (rep R a)) := by
  rw [← total_at]
  rfl

theorem mean_one (φ : space n) : (meanOp R φ).val 1 = φ.val 1 := by
  have e (a : GroupImage R) : φ.val (1 * shiftBy (rep R a)) = φ.val 1 := by
    rw [one_mul,shiftBy]
    exact (congrArg φ.val (mul_one _).symm).trans (φ.property.2.2.1 _ _)
  rw [mean_eval]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _

theorem mean_good (φ : space n) (p : LocalHecke.Prime) (h : IsUnramified p φ.val) :
    IsUnramified p (meanOp R φ).val := by
  intro k hk g
  rw [mean_eval,mean_eval]
  apply congrArg
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (integral_shift (S:=S) _ (shift_integral (rep R a)) p φ h).1 k hk g

theorem mean_central (φ : space n)
    (h : ∀ p g, φ.val (g * centralStep n p) = φ.val g)
    (p : LocalHecke.Prime) (g : G) :
    (meanOp R φ).val (g * centralStep n p) = (meanOp R φ).val g := by
  rw [mean_eval,mean_eval]
  apply congrArg
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc,centre_comm,← mul_assoc,h]

theorem mean_comm (φ : space n) (r : Rows) (h : IsUnramified r.p φ.val) :
    sheets r (meanOp R φ) = meanOp R (sheets r φ) := by
  simp only [meanOp,total,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  apply congrArg
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (integral_shift _ (shift_integral (rep R a)) r.p φ h).2 r rfl

theorem mean_word (φ : space n) (hu : ∀ p ∉ S, IsUnramified p φ.val) (rs : List Rows) :
    word rs (meanOp R φ) = meanOp R (word rs φ) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply,ih]
    exact mean_comm R _ _ (homogeneous_word φ hu rs r.p r.hp)

/-- A single average resolves every individual sheet for all rows of R.
The same operator works when the input is an arbitrary Hecke word. -/
theorem sheet_read (i : I) (φ : space n) (hu : ∀ p ∉ S, IsUnramified p φ.val)
    (rs : List Rows) (s : (R i).Sheet) :
    (word rs (meanOp R φ)).val (point (R i) s) =
      (word (R i :: rs) φ).val 1 / (R i).degree := by
  let r := R i
  let _ := localSheetsGLFintype r.p n r.j r.hj
  have u := homogeneous_word φ hu rs r.p r.hp
  have each (t : r.Sheet) :
      (meanOp R (word rs φ)).val (1 * matrixAt r.p (t.out.val * glHecke r.p n r.j)) =
      (meanOp R (word rs φ)).val (point r s) := by
    rw [one_mul]
    exact congrArg ((Fintype.card (GroupImage R) : ℂ)⁻¹ * ·)
      (constant_on_sheets R i (word rs φ) u t s)
  have eq := read_sheets r (meanOp R (word rs φ)) 1
  dsimp only at eq
  simp_rw [each] at eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mean_comm R _ r u,mean_one] at eq
  rw [mean_word R φ hu rs]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (R i).degree_pos.ne')).mpr
  exact (mul_comm _ _).trans eq.symm
#print axioms sheet_read
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

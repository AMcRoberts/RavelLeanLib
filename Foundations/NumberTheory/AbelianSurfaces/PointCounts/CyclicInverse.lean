import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCentral

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
abbrev CentralStep (n : ℕ) (S : Finset LocalHecke.Prime) :=
  {r : HeckeConstraint n S // r.j = n}
local notation "Steps" => List (CentralStep n S)

def move (r : CentralStep n S) := matrixAt r.val.p (glHecke r.val.p n n)
def travel (a : Steps) : G := (a.map move).prod
def weight (α : LocalHecke.Prime → Fin n → ℂ) (a : Steps) :=
  profile α (a.map Subtype.val)

theorem move_central (r : CentralStep n S) (g : G) : move r * g = g * move r := by
  unfold move
  have ea : arch n (matrixAt r.val.p (glHecke r.val.p n n) * g) =
      arch n (g * matrixAt r.val.p (glHecke r.val.p n n)) := by
    rw [map_mul,map_mul,arch_one,one_mul,mul_one]
  have ef : finite n (matrixAt r.val.p (glHecke r.val.p n n) * g) =
      finite n (g * matrixAt r.val.p (glHecke r.val.p n n)) := by
    rw [map_mul,map_mul,matrix_at]
    apply finite_slide
    exact (Subgroup.mem_center_iff.mp (central_matrix r.val.p n) _).symm
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Prod.ext (Scalar.Cusp.ratInfRingEquiv.injective
    (congrFun (congrFun (congrArg (fun a => a.val) ea) i) j))
    (congrFun (congrFun (congrArg (fun a => a.val) ef) i) j)

theorem travel_central (a : Steps) (g : G) : travel a * g = g * travel a := by
  induction a with
  | nil => exact (one_mul g).trans (mul_one g).symm
  | cons r rs ih =>
    change move r * travel rs * g = g * (move r * travel rs)
    rw [mul_assoc,ih,← mul_assoc,move_central,mul_assoc]

theorem transport_word (a : Steps) (rs : List Rows) (φ : space n) :
    word rs (transport (travel a) φ) = transport (travel a) (word rs φ) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply,ih]
    apply Subtype.ext
    funext g
    change (sheets r _).val g = (sheets r _).val (g * travel a)
    rw [read_sheets,read_sheets]
    let _ := localSheetsGLFintype r.p n r.j r.hj
    apply Finset.sum_congr rfl
    intro s _
    let b := matrixAt r.p (s.out.val * glHecke r.p n r.j)
    change (word rs φ).val (g*b*travel a) = (word rs φ).val (g*travel a*b)
    rw [mul_assoc,← travel_central,← mul_assoc]

theorem forward_travel (a : Steps) (φ : space n) (good : ∀ p ∉ S, IsUnramified p φ.val)
    (g : G) : (word (a.map Subtype.val) φ).val g = φ.val (g*travel a) := by
  induction a generalizing g with
  | nil => exact congrArg φ.val (mul_one g).symm
  | cons r rs ih =>
    rw [List.map_cons,word,LinearMap.comp_apply,central_action _ r.property _
      (homogeneous_word φ good _ _ r.val.hp),ih,mul_assoc]
    rfl

theorem common_shift (α : LocalHecke.Prime → Fin n → ℂ) (A : Finset Steps) :
    ∃ d : Steps, ∀ a ∈ A, ∃ b : Steps, travel d = travel a * travel b ∧
      weight α d = weight α a * weight α b := by
  refine ⟨A.toList.flatten,fun a ha => ?_⟩
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (Finset.mem_toList.mpr ha)
  refine ⟨l.flatten ++ r.flatten,?_,?_⟩
  · rw [eq,List.flatten_append,List.flatten_cons]
    simp only [travel,List.map_append,List.prod_append]
    rw [← mul_assoc,show (l.flatten.map move).prod * (a.map move).prod =
      (a.map move).prod * (l.flatten.map move).prod from travel_central _ _,mul_assoc]
  rw [eq,List.flatten_append,List.flatten_cons]
  simp only [weight,profile,List.map_append,List.prod_append]
  exact mul_left_comm _ _ _

theorem encoded (a : Steps) (rs : List Rows) (φ : space n)
    (good : ∀ p ∉ S, IsUnramified p φ.val) :
    (word (a.map Subtype.val ++ rs) φ).val 1 = (word rs φ).val (travel a) := by
  have comp (ts : List Rows) : word (ts ++ rs) φ = word ts (word rs φ) := by
    induction ts with
    | nil => rfl
    | cons r ts ih => exact congrArg (sheets r) ih
  rw [comp,forward_travel _ _ (homogeneous_word φ good rs),one_mul]

variable (α : LocalHecke.Prime → Fin n → ℂ)

theorem weight_ne (nz : ∀ r : Rows, r.j = n → r.expected α ≠ 0)
    (a : Steps) : weight α a ≠ 0 := by
  induction a with
  | nil => exact one_ne_zero
  | cons r rs ih => exact mul_ne_zero (nz r.val r.property) ih

theorem sampled_inverse (nz : ∀ r : Rows, r.j = n → r.expected α ≠ 0)
    (x : compatible n S) (norm : (x.val 0).val.val 1 = 1)
    (law : ∀ r : Rows, hecke r x = r.expected α • x)
    (A : Finset Steps) (F : Finset (List Rows)) :
    ∃ φ : space n, IsCuspForm φ.val ∧ φ.val 1 = 1 ∧
      (∀ p ∉ S, IsUnramified p φ.val) ∧
      ∀ a ∈ A, ∀ rs ∈ F, (word rs φ).val (travel a)⁻¹ = profile α rs / weight α a := by
  let E := insert [] A
  let W := insert [] F
  obtain ⟨d,hd⟩ := common_shift α E
  choose b moveEq wtEq using fun i : ↥E => hd i.val i.property
  let test (z : ↥E × ↥W) := (b z.1).map Subtype.val ++ z.2.val
  choose k ts mem same _ using fun z => captures (test z)
  let m := Finset.univ.sup k
  let ψ := (x.val m).val
  have good : ∀ p ∉ S, IsUnramified p ψ.val := (x.val m).property
  let φ := (weight α d)⁻¹ • transport (travel d) ψ
  have read (a : Steps) (ha : a ∈ E) (rs : List Rows) (hr : rs ∈ W) :
      (word rs φ).val (travel a)⁻¹ = profile α rs / weight α a := by
    let i : ↥E := ⟨a,ha⟩
    let z : ↥E × ↥W := (i,⟨rs,hr⟩)
    have valid : ts z ∈ blocks n S m := grows (Finset.le_sup (Finset.mem_univ z)) (mem z)
    have v := forced_value α x norm law (test z) m (ts z) valid (same z)
    change (word ((b i).map Subtype.val ++ rs) ψ).val 1 =
      profile α ((b i).map Subtype.val ++ rs) at v
    rw [encoded _ _ ψ good] at v
    have prod : profile α ((b i).map Subtype.val ++ rs) = weight α (b i) * profile α rs := by
      simp only [profile,weight,List.map_append,List.prod_append]
    rw [prod] at v
    unfold φ
    rw [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,transport_word]
    change (weight α d)⁻¹ * (word rs ψ).val ((travel i.val)⁻¹ * travel d) = _
    rw [moveEq i,inv_mul_cancel_left,v,wtEq i,mul_inv,← mul_assoc,
      mul_assoc _ (weight α (b i))⁻¹,inv_mul_cancel₀ (weight_ne α nz _),mul_one]
    exact (div_eq_inv_mul _ _).symm
  have one : φ.val 1 = 1 := by
    have v := read [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _)
    change φ.val (1:G)⁻¹ = (1:ℂ) / 1 at v
    rwa [inv_one,div_one] at v
  obtain ⟨cont,bd,left,cusp⟩ := φ.property
  refine ⟨φ,⟨fun dead => one_ne_zero (one.symm.trans (congrFun dead 1)),cont,bd,left,cusp⟩,
    one,?_,fun a ha rs hr => read a (Finset.mem_insert_of_mem ha) rs (Finset.mem_insert_of_mem hr)⟩
  intro p hp l hl g
  change (weight α d)⁻¹ * ψ.val (g * matrixAt p l * travel d) =
    (weight α d)⁻¹ * ψ.val (g * travel d)
  rw [mul_assoc,← travel_central,← mul_assoc,good p hp l hl]

theorem signed_samples [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ, (∀ r : Rows, r.j = n → r.expected β ≠ 0) ∧
      ∀ (A : Finset Steps) (F : Finset (List Rows)),
        ∃ φ : space n, IsCuspForm φ.val ∧ φ.val 1 = 1 ∧
          (∀ p ∉ S, IsUnramified p φ.val) ∧
          ∀ a ∈ A, ∀ rs ∈ F, (word rs φ).val (travel a)⁻¹ = profile β rs / weight β a := by
  obtain ⟨β,nz,x,⟨norm,_,_,law⟩,_⟩ := unique_eigen_thread (n:=n) w hw
  have unit (r : Rows) (h : r.j = n) := (nz r h).trans_ne one_ne_zero
  exact ⟨β,unit,sampled_inverse β unit x norm law⟩

/-- An inverse centre reading recovers an arbitrary reading before
the central move, including when all positive tests lost that reading. -/
theorem undo (r : CentralStep n S) (φ : spherical n S) (rs : List Rows) (g : G) :
    (word rs (onForms r.val φ).val).val (g * (move r)⁻¹) = (word rs φ.val).val g := by
  have step : (onForms r.val φ).val = transport (travel [r]) φ.val := by
    apply Subtype.ext
    funext z
    change (sheets r.val φ.val).val z = φ.val.val (z * (move r * 1))
    rw [mul_one,central_action r.val r.property _ (φ.property _ r.val.hp)]
    rfl
  rw [step,transport_word]
  change (word rs φ.val).val (g * (move r)⁻¹ * (move r * 1)) = _
  rw [mul_one,inv_mul_cancel_right]

#print axioms signed_samples
#print axioms undo
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLift
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open Foundations.Logic.Survival NumberField RamanujanBound.Statement PointCounts.CuspidalSurvival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime

/-- Finite survival on the actual iterates of a right translation. -/
theorem bounded_move (φ : G → ℂ) (hc : IsCuspForm φ)
    (a : G) (c : ℂ) (step : ∀ g, φ (g*a) = c * φ g) : ‖c‖ ≤ 1 := by
  by_contra! h
  obtain ⟨C,hC⟩ := hc.bounded
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hc.ne_zero
  have pos : 0 < ‖φ g‖ := norm_pos_iff.mpr hg
  have powers (m : ℕ) : φ (g*a^m) = c^m * φ g := by
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
    | succ m ih => rw [pow_succ,← mul_assoc,step,ih,pow_succ',mul_assoc]
  have live (m : ℕ) : Nonempty (BoundedEigenLevel (C / ‖φ g‖) ‖c‖ m) := by
    have b := hC (g*a^m)
    rw [powers,norm_mul,norm_pow] at b
    exact ⟨⟨(),(le_div_iff₀ pos).mpr b⟩⟩
  obtain ⟨cs,⟨m,dead,_⟩,_⟩ := bounded_eigen_survival_empty (C / ‖φ g‖) ‖c‖ h
  obtain ⟨t⟩ := cs.existence.mpr live
  exact (dead.2 m le_rfl).false (t.val m)

theorem modulus_one (φ : G → ℂ) (hc : IsCuspForm φ) (a : G) (c : ℂ)
    (step : ∀ g, φ (g*a) = c * φ g) : ‖c‖ = 1 := by
  have back (g : G) : φ g = c * φ (g*a⁻¹) := by
    have e := step (g*a⁻¹)
    rwa [inv_mul_cancel_right] at e
  have nz : c ≠ 0 := by
    intro h
    apply hc.ne_zero
    funext g
    rw [back g,h,zero_mul]
    rfl
  have inv (g : G) : φ (g*a⁻¹) = c⁻¹ * φ g := by
    rw [back g,inv_mul_cancel_left₀ nz]
  have lower := bounded_move φ hc _ _ inv
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at lower
  exact le_antisymm (bounded_move φ hc _ _ step) lower

theorem required_centre (φ : G → ℂ) (hc : IsCuspForm φ)
    (α : P → Fin n → ℂ) (r : Rows) (top : r.j = n)
    (hs : HasSatake r.p φ (α r.p)) : ‖r.expected α‖ = 1 := by
  let f : space n := ⟨φ,hc.continuous,hc.bounded,hc.left,hc.cuspidal⟩
  apply modulus_one φ hc (matrixAt r.p (glHecke r.p n n)) (r.expected α)
  intro g
  exact (central_action r top f hs.unramified g).symm.trans
    ((as_sum r f hs.unramified g).symm.trans (hs.hecke r.ϖ r.hϖ r.j r.lo r.hj g))

/-- Unique survival with all inverse readings does not imply the
existence of an adelic eigenform realizing those parameters. -/
theorem inverse_without_lift [NeZero n] (w : P) (hw : w ∈ S) (p : P) (hp : p ∉ S) :
    ∃ β : P → Fin n → ℂ,
      (∀ r : Rows, r.j = n → r.expected β = 2) ∧
      (∀ q ∉ S, ∀ i, β q i ≠ 0) ∧
      CompleteSurvival.{0,0} (L:=Reversible β S) (retreat β S) ∧
      (∃! t : Thread (L:=Reversible β S) (retreat β S),
        (∀ m, IsCuspForm (t.val m).val.val.val) ∧
        (∀ m, ∀ y : Stage β S m, projectForm n S m (t.val m).val = y.val) ∧
        ∀ (a : List (CentralStep n S)) (rs : List Rows), ∃ k, ∀ m ≥ k,
          (word rs (t.val m).val.val).val (travel a)⁻¹ = profile β rs / weight β a) ∧
      ¬ ∃ φ : G → ℂ, IsCuspForm φ ∧ ∀ q ∉ S, HasSatake q φ (β q) := by
  obtain ⟨β,top,cs,live⟩ := prescribed_survival (n:=n) w hw
    (fun _ => Units.mk0 (2:ℂ) two_ne_zero)
  have c (r : Rows) (hr : r.j = n) : r.expected β = 2 := top r hr
  refine ⟨β,c,?_,cs,live,?_⟩
  · intro q hq i zero
    let r : Rows := ⟨q,hq,localPi q,val_localPi q,n,NeZero.pos n,le_rfl,1⟩
    exact two_ne_zero ((c r rfl).symm.trans
      ((top_product r rfl β).trans (Finset.prod_eq_zero (Finset.mem_univ i) zero)))
  rintro ⟨φ,hc,law⟩
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
  have bad := required_centre φ hc β r rfl (law p hp)
  rw [c r rfl] at bad
  norm_num at bad


local instance bndSpace : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance bndSph : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

/-- For a fixed finite inverse window, a translated seed can change the
reading at a new inverse point while vanishing on every earlier word. -/
theorem new_point [NeZero n] (w : P) (hw : w ∈ S) (p : P) (hp : p ∉ S)
    (m : ℕ) :
    ∃ (e : List (CentralStep n S)) (y : spherical n S),
      y.val.val (travel e)⁻¹ = 1 ∧
      ∀ a ∈ returns n S m, ∀ rs : List Rows, (word rs y.val).val (travel a)⁻¹ = 0 := by
  let r : CentralStep n S :=
    ⟨⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩,rfl⟩
  obtain ⟨d,hd⟩ := common_shift 0 (returns n S m)
  let e := d ++ [r]
  let φ := (base (n:=n) w hw).val
  have good : ∀ q ∉ S, IsUnramified q φ.val := (base w hw).property
  have inv : ∀ q ∉ S, IsUnramified q (transport (travel e) φ).val := by
    intro q hq l hl g
    change φ.val (g * matrixAt q l * travel e) = φ.val (g * travel e)
    rw [mul_assoc,← travel_central,← mul_assoc,good q hq l hl]
  refine ⟨e,⟨transport (travel e) φ,inv⟩,?_,?_⟩
  · change φ.val ((travel e)⁻¹ * travel e) = 1
    rw [inv_mul_cancel]
    exact form_one w
  intro a ha rs
  obtain ⟨b,hb,_⟩ := hd a ha
  have split : travel e = travel a * travel (r::b) := by
    change travel (d ++ [r]) = travel a * (move r * travel b)
    have join : travel (d ++ [r]) = travel d * move r := by
      simp only [travel,List.map_append,List.map_cons,List.map_nil,
        List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    rw [join,hb,mul_assoc,travel_central b]
  change (word rs (transport (travel e) φ)).val (travel a)⁻¹ = 0
  rw [transport_word]
  change (word rs φ).val ((travel a)⁻¹ * travel e) = 0
  rw [split,inv_mul_cancel_left,← encoded _ _ φ good]
  exact seed_zero w r.val (b.map Subtype.val ++ rs)

/-- Without the projection fixed-point condition, even the corrected
normalized data at any level admit all complex values at a further point. -/
theorem inverse_fibres [NeZero n] (w : P) (hw : w ∈ S) (p : P) (hp : p ∉ S)
    (β : P → Fin n → ℂ) (m : ℕ) (x : Reversible β S m) :
    ∃ e : List (CentralStep n S), ∀ c : ℂ, ∃ φ : spherical n S,
      IsCuspForm φ.val.val ∧ φ.val.val 1 = 1 ∧ φ.val.val (travel e)⁻¹ = c ∧
      recut n S m φ = x.val ∧
      ∀ a ∈ returns n S m, ∀ rs : List Rows,
        (word rs φ.val).val (travel a)⁻¹ = (word rs x.val.val).val (travel a)⁻¹ := by
  obtain ⟨e,y,at_e,van⟩ := new_point (n:=n) w hw p hp m
  have zero : recut n S m y = 0 :=
    Sections.kill (centralSpace n S) (unseen n S) unseen_anti m y (fun a ha rs _ => van a ha rs)
  refine ⟨e,fun c => ?_⟩
  let d := c - x.val.val.val (travel e)⁻¹
  let φ := x.val + d • y
  have eq (a) (ha : a ∈ returns n S m) (rs : List Rows) :
      (word rs φ.val).val (travel a)⁻¹ = (word rs x.val.val).val (travel a)⁻¹ := by
    unfold φ
    rw [Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul,Submodule.coe_add,
      Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,van a ha rs,smul_zero,add_zero]
  have one := (eq [] (Finset.mem_insert_self _ _) []).trans
    (x.property.2 [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _))
  change φ.val.val (1:G)⁻¹ = (1:ℂ) / 1 at one
  rw [inv_one,div_one] at one
  obtain ⟨cont,bd,left,cusp⟩ := φ.val.property
  refine ⟨φ,⟨fun dead => one_ne_zero (one.symm.trans (congrFun dead 1)),cont,bd,left,cusp⟩,
    one,?_,?_,eq⟩
  · change x.val.val.val (travel e)⁻¹ + d * y.val.val (travel e)⁻¹ = c
    rw [at_e,mul_one,add_comm,sub_add_cancel]
  unfold φ
  rw [map_add,map_smul,zero,smul_zero,add_zero,x.property.1]

#print axioms required_centre
#print axioms inverse_without_lift
#print axioms inverse_fibres
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

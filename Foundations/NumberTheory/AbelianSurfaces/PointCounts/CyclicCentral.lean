import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicThread

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]

def integralEntries (b : FiniteGL n) := ∀ p, whole p (projGLAt n p b)

theorem entries_mul {a b : FiniteGL n} (ha : integralEntries a) (hb : integralEntries b) :
    integralEntries (a*b) := by
  intro p
  rw [map_mul]
  exact whole_mul p (ha p) (hb p)

theorem entries_of_level {a : FiniteGL n} (h : a ∈ integralLevelGL n) :
    integralEntries a := fun p => (h p).1

theorem entries_cancel {a b : FiniteGL n} (ha : integralEntries a) (hb : integralEntries b)
    (h : a*b ∈ integralLevelGL n) : b ∈ integralLevelGL n := by
  have e := entries_mul (entries_of_level ((integralLevelGL n).inv_mem h)) ha
  rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel, mul_one] at e
  intro p
  have v := e p
  rw [map_inv] at v
  exact ⟨hb p,v⟩

theorem small_inverse (γ : GL (Fin n) ℚ) (good : integralEntries (ratFinite n γ))
    (hit : ratArch n γ ∈ window n) : γ = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let z := γ.val i j - (1 : Matrix (Fin n) (Fin n) ℚ) i j
  have int : algebraMap ℚ 𝔸ᶠ[ℚ] z ∈ intSubring ℚ := by
    rw [show z = _ - _ from rfl,map_sub]
    apply sub_mem
    · exact fun w => good w i j
    rw [Matrix.one_apply]
    split <;> simp [one_mem,zero_mem]
  have close : |(z : ℝ)| < 1 := by
    have h := hit i j
    change |(γ.val i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j| < 1 at h
    simpa only [z,Rat.cast_sub,Matrix.one_apply,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero] using h
  have zero := Scalar.Cusp.rat_discrete_in_box (q := z)
    (by rw [Scalar.Cusp.ratInfRingEquiv_algebraMap]; exact close) int
  exact sub_eq_zero.mp zero


theorem support_integral [NeZero n] (w : LocalHecke.Prime) (g : G)
    (a : arch n g = 1) (h : integralEntries (finite n g)) (nz : form w g ≠ 0) :
    finite n g ∈ integralLevelGL n := by
  let γ := intFactor (finite n g)
  have hit : ∃ δ, fits (ratArch n γ) δ := by
    by_contra none
    apply nz
    rw [form,glAdelicExtend,a,mul_one,chart,dif_neg none]
  obtain ⟨δ,hd⟩ := hit
  have lev : ratFinite n (δ*γ) * finite n g ∈ integralLevelGL n := by
    rw [map_mul,mul_assoc]
    exact (integralLevelGL n).mul_mem hd.1 (intFactor_spec _)
  have inv := entries_mul h (entries_of_level ((integralLevelGL n).inv_mem lev))
  rw [_root_.mul_inv_rev,mul_inv_cancel_left,← map_inv] at inv
  have inside := (patch n).split _ (patch n).one_large _ hd.2
  rw [one_mul,← map_mul,← map_inv] at inside
  have one := inv_eq_one.mp (small_inverse _ inv inside)
  rwa [one,map_one,one_mul] at lev

open private val_det_glK val_det_glHecke from Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival

theorem enters (r : Rows) (s : r.Sheet) :
    let b := embedGLAt n r.p (s.out.val * glHecke r.p n r.j)
    integralEntries b ∧ b ∉ integralLevelGL n := by
  constructor
  · intro p
    by_cases eq : p = r.p
    · subst p
      rw [projGLAt_embedGLAt_same]
      exact whole_mul _ s.out.property.1 (fundamental_whole _ _ _)
    rw [projGLAt_embedGLAt_ne n eq]
    exact ((glK p n).one_mem).1
  intro h
  have e := h r.p
  rw [projGLAt_embedGLAt_same] at e
  have v := val_det_glK (w:=r.p) ⟨_,e⟩
  change Valued.v (s.out.val * glHecke r.p n r.j).val.det = 1 at v
  rw [Units.val_mul,Matrix.det_mul,map_mul,val_det_glK s.out,one_mul,
      val_det_glHecke r.j r.hj,← WithZero.exp_zero,WithZero.exp_inj] at v
  have lo := r.lo
  omega

theorem forward_zero [NeZero n] (w : LocalHecke.Prime) (rs : List Rows) (g : G)
    (a : arch n g = 1) (h : integralEntries (finite n g))
    (out : finite n g ∉ integralLevelGL n) : (word rs (seed w)).val g = 0 := by
  induction rs generalizing g with
  | nil =>
    change form w g = 0
    exact by_contra fun nz => out (support_integral w g a h nz)
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [word,LinearMap.comp_apply,read_sheets]
    apply Finset.sum_eq_zero
    intro s _
    have b := (enters r s).1
    apply ih
    · rw [map_mul,a,arch_one,one_mul]
    · rw [map_mul,matrix_at]
      exact entries_mul h b
    rw [map_mul,matrix_at]
    exact fun l => (enters r s).2 (entries_cancel h b l)

theorem seed_zero [NeZero n] (w : LocalHecke.Prime) (r : Rows) (rs : List Rows) :
    (word (r::rs) (seed w)).val 1 = 0 := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  rw [word,LinearMap.comp_apply,read_sheets]
  apply Finset.sum_eq_zero
  intro s _
  rw [one_mul]
  apply forward_zero w rs _ (arch_one _ _)
  · rw [matrix_at]; exact (enters r s).1
  rw [matrix_at]; exact (enters r s).2


theorem central_injective (r : Rows) (h : r.j = n) : Function.Injective (onForms r) := by
  intro x y eq
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let z := matrixAt r.p (glHecke r.p n n)
  have e : (sheets r x.val).val (g*z⁻¹) = (sheets r y.val).val (g*z⁻¹) :=
    congrArg (fun a : spherical n S => a.val.val (g*z⁻¹)) eq
  rw [central_action r h _ (x.property _ r.hp),central_action r h _ (y.property _ r.hp)] at e
  change x.val.val (g*z⁻¹*z) = y.val.val (g*z⁻¹*z) at e
  rwa [inv_mul_cancel_right] at e

variable [NeZero n] (w : LocalHecke.Prime)

def base (hw : w ∈ S) : spherical n S :=
  ⟨seed w,fun p hp => (form_laws w (n:=n)).2.2.2.2 p (fun h => hp (h.symm ▸ hw))⟩

local instance cenSpace : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance cenSph : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

theorem lost (hw : w ∈ S) (r : Rows) : embedForm (onForms r (base w hw)) = 0 := by
  apply Subtype.ext
  funext m
  change projectForm n S m (onForms r (base w hw)) = 0
  apply Sections.kill (centralSpace n S) (invisible n S) (decreases (n:=n) (S:=S)) m (onForms r (base w hw))
  intro rs _
  change (word rs (sheets r (seed w))).val 1 = 0
  rw [← word_snoc]
  cases rs with
  | nil => exact seed_zero w r []
  | cons t ts => exact seed_zero w t (ts ++ [r])

theorem live_base (hw : w ∈ S) (m : ℕ) :
    ((embedForm (base (n:=n) w hw)).val m).val.val 1 = 1 := by
  have e := preserve m (base (n:=n) w hw) [] (Finset.mem_insert_self _ _)
  exact e.trans (form_one w)

omit [NeZero n] in
theorem zero_expected (r : Rows) : r.expected 0 = 0 := by
  unfold HeckeConstraint.expected
  rw [Finset.sum_eq_zero,mul_zero]
  intro s hs
  have pos : 0 < s.card := (Finset.mem_powersetCard.mp hs).2.symm ▸ r.lo
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  exact Finset.prod_eq_zero hi rfl

theorem unique_zero (hw : w ∈ S) :
    ∃! x : compatible n S, (x.val 0).val.val 1 = 1 ∧
      (∀ m, IsCuspForm (x.val m).val.val) ∧
      ∀ r : Rows, hecke r x = r.expected 0 • x := by
  let x := embedForm (base (n:=n) w hw)
  have law (r : Rows) : hecke r x = r.expected 0 • x := by
    rw [zero_expected,zero_smul]
    exact (on_original r _).trans (lost w hw r)
  refine ⟨x,⟨live_base w hw 0,fun m => ?_,law⟩,?_⟩
  · obtain ⟨cont,bd,left,z⟩ := (x.val m).val.property
    exact ⟨fun dead => one_ne_zero ((live_base (n:=n) w hw m).symm.trans
      (congrFun dead 1)),cont,bd,left,z⟩
  rintro y ⟨yn,_,yl⟩
  apply Subtype.ext
  funext m
  have eq := project_agree m (x:=y.val m) (y:=x.val m) (fun rs hr =>
    (forced_value 0 y yn yl rs m rs hr rfl).trans
      (forced_value 0 x (live_base w hw 0) law rs m rs hr rfl).symm)
  rw [y.property m m le_rfl,x.property m m le_rfl] at eq
  exact eq

theorem central_nonzero (p : LocalHecke.Prime) (hp : p ∉ S)
    (φ : space n) (hc : IsCuspForm φ.val) (u : ∀ q ∉ S, IsUnramified q φ.val)
    (α : LocalHecke.Prime → Fin n → ℂ) (h : HasSatake p φ.val (α p)) :
    (HeckeConstraint.expected α
      (⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩ : Rows)) ≠ 0 := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
  let x : spherical n S := ⟨φ,u⟩
  intro eq
  have kill : onForms r x = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (sheets r φ).val g = 0
    rw [← as_sum r φ (u p hp)]
    have he := h.hecke (localPi p) (val_localPi p) n (NeZero.pos n) le_rfl g
    exact he.trans ((congrArg (· * φ.val g) eq).trans (zero_mul _))
  have zero := central_injective r rfl (kill.trans (map_zero (onForms r)).symm)
  exact hc.ne_zero (congrArg (fun a : spherical n S => a.val.val) zero)

/-- The same normalized thread is represented by a cusp form, but has
no simultaneous eigenfunction representative with those parameters. -/
theorem forward_thread (hw : w ∈ S) (p : LocalHecke.Prime) (hp : p ∉ S) :
    (∃! x : compatible n S, (x.val 0).val.val 1 = 1 ∧
      (∀ m, IsCuspForm (x.val m).val.val) ∧
      ∀ r : Rows, hecke r x = r.expected 0 • x) ∧
    (¬ ∃ φ : space n, IsCuspForm φ.val ∧ ∀ q ∉ S, HasSatake q φ.val 0) ∧
    ¬ Function.Injective (embedForm (n:=n) (S:=S)) := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
  refine ⟨unique_zero w hw,?_,?_⟩
  · rintro ⟨φ,hφ,h⟩
    exact central_nonzero p hp φ hφ (fun q hq => (h q hq).unramified) 0 (h p hp)
      (zero_expected r)
  intro inj
  have hz := inj ((lost w hw r).trans (map_zero embedForm).symm)
  have bad := central_injective r rfl (hz.trans (map_zero (onForms r)).symm)
  exact (cusp_form w (n:=n)).ne_zero (congrArg (fun a : spherical n S => a.val.val) bad)

/-- Keeping the entire preimage of each projection gives infinitely
many choices even after fixing the complete sequence of readings. -/
theorem representatives (hw : w ∈ S) (p : LocalHecke.Prime) (hp : p ∉ S)
    (x : spherical n S) :
    ∃ f : ℂ ↪ ↥(spherical n S), f 0 = x ∧
      ∀ c, embedForm (f c) = embedForm x ∧
        (f c).val.val 1 = x.val.val 1 := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
  let a := onForms r (base w hw)
  have nz : a ≠ 0 := by
    intro eq
    have bad := central_injective r rfl (eq.trans (map_zero (onForms r)).symm)
    exact (cusp_form w (n:=n)).ne_zero (congrArg (fun b : spherical n S => b.val.val) bad)
  have z : embedForm a = 0 := lost w hw r
  have h1 : a.val.val 1 = 0 := seed_zero w r []
  let f : ℂ ↪ ↥(spherical n S) := ⟨fun c => x + c • a,by
    intro c d eq
    have h : c • a = d • a := add_left_cancel eq
    exact smul_left_injective ℂ nz h⟩
  refine ⟨f,?_,fun c => ⟨?_,?_⟩⟩
  · change x + (0:ℂ) • a = x
    rw [zero_smul,add_zero]
  · change embedForm (x + c • a) = _
    rw [map_add,map_smul,z,smul_zero,add_zero]
  change x.val.val 1 + c * a.val.val 1 = _
  rw [h1,mul_zero,add_zero]

omit [NeZero n] in
theorem top_product (r : Rows) (h : r.j = n) (α : LocalHecke.Prime → Fin n → ℂ) :
    r.expected α = ∏ i, α r.p i := by
  have card : (Finset.univ : Finset (Fin n)).powersetCard n =
      {(Finset.univ : Finset (Fin n))} := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.powersetCard_self (Finset.univ : Finset (Fin n)))
  rw [HeckeConstraint.expected,h,Nat.sub_self,Nat.mul_zero,pow_zero,one_mul,card,
    Finset.sum_singleton]

theorem nonvanishing_thread (hw : w ∈ S) :
    ∃ α : LocalHecke.Prime → Fin n → ℂ,
      (∀ p ∉ S, ∀ i, α p i ≠ 0) ∧
      ∃! x : compatible n S, (x.val 0).val.val 1 = 1 ∧
        (∀ m, IsCuspForm (x.val m).val.val) ∧
        (∀ m, x.val m ∈ centralSpace n S) ∧
        ∀ r : Rows, hecke r x = r.expected α • x := by
  obtain ⟨α,nz,unique⟩ := unique_eigen_thread (n:=n) w hw
  refine ⟨α,fun p hp i hi => ?_,unique⟩
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
  exact (nz r rfl).trans_ne one_ne_zero ((top_product r rfl α).trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))

#print axioms representatives
#print axioms nonvanishing_thread
#print axioms forward_thread
#print axioms central_nonzero
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSheetCorrection

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
local notation "O" => LocalInt w
local notation "π" => localPiInt w
local notation "Mat" => Matrix (Fin n) (Fin n) O
local notation "Dig" => ResField w × ResField w

def liftPair (a : Dig) : O := resLift w a.1 + resLift w a.2 * π

theorem pair_digit (x : O) : ∃ a : Dig, π^2 ∣ x - liftPair w a := by
  obtain ⟨s,t,h⟩ := exists_resLift2_mod w x
  refine ⟨(s,t),⟨_,h⟩,?_⟩
  apply Subtype.ext
  change x.val - ((resLift w s).val + (resLift w t).val * (localPi w).val) =
    (localPi w).val ^ 2 * ((_ - _) * (localPi w)⁻¹.val ^ 2)
  rw [Units.val_inv_eq_inv_val,inv_pow,mul_left_comm,mul_inv_cancel₀
    (pow_ne_zero 2 (localPi w).ne_zero),mul_one]

def liftFour (a : (Dig) × (Dig)) : O := liftPair w a.1 + π^2 * liftPair w a.2

theorem four_digit (x : O) : ∃ a : (Dig) × (Dig), π^4 ∣ x - liftFour w a := by
  obtain ⟨a,d,eq⟩ := pair_digit w x
  obtain ⟨b,h⟩ := pair_digit w d
  refine ⟨(a,b),?_⟩
  change π^4 ∣ x - (liftPair w a + π^2 * liftPair w b)
  rw [← sub_sub,eq,← mul_sub,show π^4 = π^2*π^2 by rw [← pow_add]]
  exact mul_dvd_mul_left _ h

def localTranslate (u : glK w n) (g : G) := form w (g * matrixAt w u.val)

theorem same_local (u v : glK w n)
    (h : ∀ i j, π^4 ∣ (integral w u).val i j - (integral w v).val i j) :
    localTranslate w u = localTranslate w v := by
  choose z hz using h
  let X : Mat := Matrix.of z
  have diff : (integral w u).val - (integral w v).val = π^4 • X := Matrix.ext hz
  let Y := π^2 • ((integral w v).inv * X)
  have eq : (v⁻¹*u).val.val = liftMat w (1 + π^2 • Y) := by
    have rel : (integral w v).inv * (integral w u).val = 1 + π^2 • Y := by
      unfold Y
      rw [smul_smul,← pow_add,← Matrix.mul_smul,← diff,Matrix.mul_sub,
        (integral w v).inv_val,add_sub_cancel]
    rw [← rel,map_mul]
    rfl
  funext g
  have act := form_right w (g * matrixAt w v.val) (v⁻¹*u) Y eq
  rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,mul_assoc g,
    ← mul_assoc (matrixAt w v.val),mul_inv_cancel,one_mul,deep,mul_one] at act
  exact act

theorem finite_local (n : ℕ) [NeZero n] : (Set.range (localTranslate w (n:=n))).Finite := by
  choose digit spec using four_digit w
  let code (u : glK w n) := fun i j => digit ((integral w u).val i j)
  let f := fun x : Set.range (localTranslate w (n:=n)) => code x.property.choose
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro a b h
  let u := a.property.choose
  let v := b.property.choose
  have same : code u = code v := h
  refine Subtype.ext (a.property.choose_spec.symm.trans ((same_local w u v ?_).trans b.property.choose_spec))
  intro i j
  have e := spec ((integral w u).val i j)
  rw [show digit ((integral w u).val i j) = digit ((integral w v).val i j) from
    congrFun (congrFun same i) j] at e
  have div := dvd_sub e (spec ((integral w v).val i j))
  rw [sub_sub_sub_cancel_right] at div
  exact div

abbrev LocalTypes (w : LocalHecke.Prime) (n : ℕ) [NeZero n] :=
  ↥(Set.range (localTranslate w (n:=n)))

theorem uniform_shift (g : G) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (x : Fin n → Fin n → 𝔸[ℚ]) (s : ℂ), s ≠ 1 ∧
      (∃ y : LocalGL w n, unipotent k x = matrixAt w y) ∧
      ∀ h : G, pr w h = pr w g → ∀ z : Fin n → Fin n → 𝔸[ℚ],
      form w (unipotent k z * unipotent k x * h) = form w (unipotent k z * h) * s := by
  obtain ⟨x,y,Y,e,nz,slide⟩ := local_move w (pr w g) k lo hi
  refine ⟨fun i j => adeleAt w (x i j),sign w Y,nz,⟨_,lift_unip w k x⟩,fun h he z => ?_⟩
  have eq : matrixAt w (unipotent k x) * h = h * matrixAt w y.val := by
    apply joint
    · rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
    rw [map_mul,map_mul,matrix_at,matrix_at]
    apply finite_slide
    rw [← he] at slide
    exact slide
  rw [lift_unip,mul_assoc,eq,← mul_assoc,form_right w _ _ Y e]

theorem uniform_types (g : G) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (x : LocalTypes w n → Fin n → Fin n → 𝔸[ℚ]) (s : LocalTypes w n → ℂ),
    (∀ i, s i ≠ 1) ∧ (∀ i, ∃ y : LocalGL w n, unipotent k (x i) = matrixAt w y) ∧
    ∀ t : G, pr w t ∈ glK w n →
      ∃ i, ∀ z : Fin n → Fin n → 𝔸[ℚ],
      form w (unipotent k z * unipotent k (x i) * g * t) =
        form w (unipotent k z * g * t) * s i := by
  let a (i : LocalTypes w n) := i.property.choose
  choose x s ne supported law using fun i => uniform_shift w (g * matrixAt w (a i).val) k lo hi
  refine ⟨x,s,ne,supported,fun t ht => ?_⟩
  let u : glK w n := ⟨_,ht⟩
  let i : LocalTypes w n := ⟨localTranslate w u,u,rfl⟩
  let d := t * (matrixAt w u.val)⁻¹
  have rep (z : G) : form w (z * t) = form w (z * (d * matrixAt w (a i).val)) := by
    have eq : localTranslate w (a i) = localTranslate w u := i.property.choose_spec
    have h := congrFun eq (z*d)
    unfold localTranslate at h
    rw [mul_assoc z, mul_assoc z,show d * matrixAt w u.val = t from inv_mul_cancel_right _ _] at h
    exact h.symm
  have proj : pr w (g * (d * matrixAt w (a i).val)) = pr w (g * matrixAt w (a i).val) := by
    have dp : pr w d = 1 := by
      unfold pr d
      rw [map_mul (finite n),map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
      exact mul_inv_cancel _
    have pm (b c : G) : pr w (b*c) = pr w b * pr w c := by unfold pr; rw [map_mul,map_mul]
    rw [pm g,pm d,dp,one_mul,pm g]
  refine ⟨i,fun z => ?_⟩
  rw [rep,rep (unipotent k z * g),mul_assoc (unipotent k z * unipotent k (x i)) g,mul_assoc (unipotent k z) g]
  exact law i _ proj z

#print axioms uniform_types
#print axioms finite_local
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

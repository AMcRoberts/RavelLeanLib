import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGHistory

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

local notation "O" => LocalInt w
local notation "π" => localPiInt w
local notation "Mat" => Matrix (Fin n) (Fin n) (LocalInt w)
local notation "D" => ResField w × ResField w

def digits (u : K) : Fin n → Fin n → D × D :=
  let a : glK w n := ⟨projGLAt n w u.val,u.property w⟩
  fun i j => (four_digit w ((integral w a).val i j)).choose

omit [NeZero n] in
theorem same_digits (u v : K) (eq : digits w u = digits w v) :
    levelFour w (v.val⁻¹ * u.val) := by
  let a : glK w n := ⟨projGLAt n w u.val,u.property w⟩
  let b : glK w n := ⟨projGLAt n w v.val,v.property w⟩
  have div (i j) : π^4 ∣ (integral w a).val i j - (integral w b).val i j := by
    have h : π^4 ∣ (integral w a).val i j - liftFour w (digits w u i j) :=
      (four_digit w _).choose_spec
    rw [eq] at h
    have t : π^4 ∣ (integral w b).val i j - liftFour w (digits w v i j) :=
      (four_digit w _).choose_spec
    have d := dvd_sub h t
    rwa [sub_sub_sub_cancel_right] at d
  choose z hz using div
  let X : Mat := Matrix.of z
  have diff : (integral w a).val - (integral w b).val = π^4 • X := Matrix.ext hz
  refine ⟨(integralLevelGL n).mul_mem ((integralLevelGL n).inv_mem v.property) u.property,
    (integral w b).inv * X,?_⟩
  have rel : (integral w b).inv * (integral w a).val =
      1 + π^4 • ((integral w b).inv * X) := by
    rw [← Matrix.mul_smul,← diff,Matrix.mul_sub,(integral w b).inv_val,add_sub_cancel]
  have lifted := congrArg (liftMat w) rel
  rw [map_mul,map_add,map_one,lift_smul, map_pow] at lifted
  rw [map_mul,map_inv]
  exact lifted

omit [NeZero n] in
theorem digit_reps (n : ℕ) : ∃ R : Finset (integralLevelGL n),
    ∀ u : integralLevelGL n, ∃ v ∈ R, levelFour w (v.val⁻¹ * u.val) := by
  let code := digits (n:=n) w
  let I := ↥(Set.range code)
  let _ : Fintype I := Fintype.ofFinite _
  let rep := fun i : I => i.property.choose
  refine ⟨Finset.univ.image rep,fun u => ?_⟩
  let i : I := ⟨code u,u,rfl⟩
  exact ⟨rep i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
    same_digits w u _ i.property.choose_spec.symm⟩

omit [NeZero n] in
theorem frame_walk (ts : List Rows) (a : A) (u v : K) (eq : levelFour w (v.val⁻¹*u.val))
    (t : ℝˣ) (ht : 0 < t.val) (γ : GL (Fin n) ℚ) :
    ∃ σ : Equiv.Perm (Route ts), ∀ b : Route ts, ∀ φ : spherical n S,
      φ.val ∈ smooth w n → φ.val ∈ scaleFixed n →
      φ.val.val (ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u * walk ts b) =
        φ.val.val (framePoint a v * walk ts (σ b)) := by
  let k := finiteEmbed (v.val⁻¹ * u.val)
  have h : levelFour w (finite n k) := by unfold k; rwa [finite_finiteEmbed]
  obtain ⟨σ,move⟩ := carry_route ts k h.1
  refine ⟨σ,?_⟩
  intro b φ fix scale
  obtain ⟨l,_,hit,act⟩ := move b
  have e : framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u =
      framePoint a v * k * dilation n t := by
    apply joint
    · rw [frame_arch,map_mul,map_mul,frame_arch,show arch n k = 1 from arch_finiteEmbed _,
        mul_one,dilation,arch_archEmbed]
    rw [frame_finite,map_mul,map_mul,frame_finite,dilation,finite_archEmbed,mul_one,
      show finite n k = _ from finite_finiteEmbed _,mul_inv_cancel_left]
  rw [mul_assoc,φ.val.property.2.2.1,e,mul_assoc _ (dilation n t),dilation_central,
    ← mul_assoc,scale t ht,mul_assoc,hit,← mul_assoc]
  have keep := congrFun (congrArg Subtype.val (act φ)) (framePoint a v * walk ts (σ b))
  exact keep.trans (fix k (arch_finiteEmbed _) h _)

#print axioms frame_walk
#print axioms digit_reps
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

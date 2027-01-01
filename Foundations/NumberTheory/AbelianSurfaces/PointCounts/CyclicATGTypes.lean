import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicIndividual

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
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "O" => LocalInt w
local notation "L" => LocalField w
local notation "π" => localPiInt w
local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)
local notation "B" => (Fin n → Fin n → LocalInt w)
local notation "I" => LocalTypes w n

def placeData (b : B) : Fin n → Fin n → 𝔸[ℚ] := fun i j => adeleAt w (b i j).val
def localClass (b : B) := classOf (placeData w b)

omit [NeZero n] in
theorem localClass_add (b c : B) :
    localClass w (b+c) = localClass w b + localClass w c := by
  funext i j
  change (QuotientAddGroup.mk (adeleAt w ((b i j).val + (c i j).val)) : AdeleClass ℚ) = _
  rw [map_add,QuotientAddGroup.mk_add]
  rfl

omit [NeZero n] in
theorem localClass_zero : localClass (n:=n) w 0 = 0 := by
  funext i j
  change (QuotientAddGroup.mk (adeleAt w 0) : AdeleClass ℚ) = 0
  rw [map_zero,QuotientAddGroup.mk_zero]

/-- At the identity the local move has an integral representative. Only
the active rectangular block contributes to the unipotent matrix. -/
theorem type_move (k : ℕ) (lo : 0 < k) (hi : k < n) (u : glK w n) :
    ∃ (b : B) (s : ℂ), s ≠ 1 ∧ ∀ h : G, pr w h = u.val →
      ∀ z : Fin n → Fin n → 𝔸[ℚ],
      form w (unipotent k z * unipotent k (placeData w b) * h) =
        form w (unipotent k z * h) * s := by
  obtain ⟨x,y,Y₀,e,nz,slide⟩ := local_move w u.val k lo hi
  have mem : unipotent k x ∈ glK w n := by
    rw [show unipotent k x = u.val * y.val * u.val⁻¹ from
      (eq_mul_inv_iff_mul_eq.mpr slide)]
    exact (glK w n).mul_mem ((glK w n).mul_mem u.property y.property)
      ((glK w n).inv_mem u.property)
  let b : B := fun i j => ⟨(unipotent k x).val i j,mem.1 i j⟩
  have same : unipotent k (fun i j => (b i j).val) = unipotent k x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    by_cases hit : i.val < k ∧ k ≤ j.val
    · have ne : i ≠ j := fun h => by subst j; exact hit.1.not_ge hit.2
      simp only [b,unipotent,Matrix.add_apply,Matrix.of_apply,if_pos hit,
        Matrix.one_apply_ne ne,zero_add]
    simp only [unipotent,Matrix.add_apply,Matrix.of_apply,if_neg hit]
  refine ⟨b,sign w Y₀,nz,fun h he z => ?_⟩
  have eq : matrixAt w (unipotent k x) * h = h * matrixAt w y.val := by
    apply joint
    · rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
    rw [map_mul,map_mul,matrix_at,matrix_at]
    apply finite_slide
    rw [← he] at slide
    exact slide
  unfold placeData
  rw [lift_unip,same,mul_assoc,eq,← mul_assoc,form_right w _ _ Y₀ e]

theorem type_product (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (a : I → B) (s : I → ℂ) (l : List I), (∀ i, s i ≠ 1) ∧
      seed w ∈ killed w k (1 : G) (Cancellation.product (fun i => localClass w (a i)) s l) := by
  let _ := (finite_local w n).fintype
  let rep (i : I) := i.property.choose
  choose a s ne law using fun i => type_move w k lo hi (rep i)
  refine ⟨a,s,Finset.univ.toList,ne,fun t ht => ?_⟩
  rw [one_mul]
  let u : glK w n := ⟨_,ht⟩
  let i : I := ⟨localTranslate w u,u,rfl⟩
  let d := t * (matrixAt w u.val)⁻¹
  have read (z : G) : form w (z * t) = form w (z * (d * matrixAt w (rep i).val)) := by
    have eq : localTranslate w (rep i) = localTranslate w u := i.property.choose_spec
    have h := congrFun eq (z*d)
    unfold localTranslate at h
    rw [mul_assoc z,mul_assoc z,show d * matrixAt w u.val = t from inv_mul_cancel_right _ _] at h
    exact h.symm
  have proj : pr w (d * matrixAt w (rep i).val) = (rep i).val := by
    have dp : pr w d = 1 := by
      unfold pr d
      rw [map_mul (finite n),map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
      exact mul_inv_cancel _
    unfold pr at *
    rw [map_mul (finite n),matrix_at,map_mul,dp,one_mul,projGLAt_embedGLAt_same]
  apply Cancellation.zero _ _ i _ _ _ (Finset.mem_toList.mpr (Finset.mem_univ i))
  intro z
  change sectionAt k t (form w) (classOf (placeData w (a i)) + z) =
    sectionAt k t (form w) z * s i
  rw [add_section]
  let y := fun i j => ((z i j).out)
  change form w (unipotent k y * unipotent k (placeData w (a i)) * t) = form w (unipotent k y * t) * s i
  rw [read,read (unipotent k y)]
  exact law i _ proj y

#print axioms type_product
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

/- Ravel Project, various models
A marked vector is an equivariant family indexed by an actual geometric
orbit. Evaluation at the initial marking recovers the congruence level. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateTranslations
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface
open scoped CategoryTheory.MonObj Classical
noncomputable section
local instance markDecidable (A : Variety) [GrpObj A] : DecidableEq (Index → Points A) := Classical.typeDecidableEq _
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Galois →* Module.End ℂ M)

def marks (n : ℕ) : Submodule ℂ (Stage A b n → M) where
  carrier := {u | ∀ g i, u (stageAction A b n g i) = ρ g (u i)}
  zero_mem' := by intro g i; simp
  add_mem' := by
    intro x y ex ey g i
    simp only [Pi.add_apply,ex g i,ey g i,map_add]
  smul_mem' := by
    intro c x hx g i
    simp only [Pi.smul_apply,hx g i,map_smul]

abbrev slice (n : ℕ) := fixed ρ (stageAction A b n).ker

def base (n : ℕ) : marks A b ρ n →ₗ[ℂ] slice A b ρ n where
  toFun u := ⟨u.val (mark A b n 1),fun g hg => by
    rw [← u.property,show stageAction A b n g = 1 from hg]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem from_base (n : ℕ) (u : marks A b ρ n) (g : Galois) :
    u.val (mark A b n g) = ρ g (base A b ρ n u).val := by
  have e := mark_mul A b n g 1
  rw [mul_one] at e
  rw [e,u.property]
  rfl

theorem base_bijective (n : ℕ) : Function.Bijective (base A b ρ n) := by
  constructor
  · intro x y h
    apply Subtype.ext; funext i
    obtain ⟨g,rfl⟩ := mark_surj A b _ i
    rw [from_base,from_base,h]
  · intro y
    choose r hr using mark_surj A b n
    have eq (g h : Galois) (same : mark A b n g = mark A b n h) : ρ g y.val = ρ h y.val := by
      have ker : h⁻¹*g ∈ (stageAction A b n).ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,(mark_faithful A b _ _ _).mp same,inv_mul_cancel]
      have e := congrArg (fun z => ρ h z) (y.property _ ker)
      simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] using e
    refine ⟨⟨fun i => ρ (r i) y.val,?_⟩,?_⟩
    · intro g i
      change ρ (r _) y.val = ρ g (ρ (r i) y.val)
      rw [← Module.End.mul_apply,← map_mul]
      exact eq _ _ (by rw [hr,mark_mul,hr])
    · apply Subtype.ext
      exact (eq _ 1 (hr _)).trans (by rw [map_one]; rfl)

def identify (n : ℕ) := LinearEquiv.ofBijective (base A b ρ n) (base_bijective A b ρ n)

def pull (n : ℕ) : marks A b ρ n →ₗ[ℂ] marks A b ρ (n+1) where
  toFun u := ⟨fun i => u.val (Surface.down A b n i),by
    intro g i; dsimp only; rw [equivariant_down,u.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_base (n : ℕ) (x : marks A b ρ n) :
    (base A b ρ (n+1) (pull A b ρ n x)).val = (base A b ρ n x).val :=
  congrArg x.val (mark_down A b n 1)

theorem descent_iff (n : ℕ) (u : marks A b ρ (n+1)) :
    (∃ v, pull A b ρ n v = u) ↔ (base A b ρ (n+1) u).val ∈ slice A b ρ n := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [pull_base]; exact (base A b ρ n v).property
  · intro h
    obtain ⟨v,hv⟩ := (base_bijective A b ρ n).2 ⟨_,h⟩
    exact ⟨v,(base_bijective A b ρ (n+1)).1
      (Subtype.ext ((pull_base A b ρ n v).trans (congrArg Subtype.val hv)))⟩

def send (n : ℕ) (u : marks A b ρ n) : (Stage A b n → ℂ) →ₗ[ℂ] M where
  toFun y := ∑ i, y i • u.val i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]

theorem send_point (n : ℕ) (u : marks A b ρ n) (i : Stage A b n) :
    send A b ρ n u (Pi.single i 1) = u.val i := by
  simp [send,Pi.single_apply,ite_smul]

theorem send_action (n : ℕ) (u : marks A b ρ n) (g : Galois) (y : Stage A b n → ℂ) :
    send A b ρ n u (((stageAction A b n g)⁻¹.permMatrix ℂ) *ᵥ y) =
      ρ g (send A b ρ n u y) := by
  let e := stageAction A b n g
  rw [permMatrix_mulVec]
  change (∑ i, y (e.symm i) • u.val i) = ρ g (∑ i, y i • u.val i)
  rw [map_sum,← Equiv.sum_comp e (fun i => y (e.symm i) • u.val i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply,map_smul]
  exact congrArg (fun z => y i • z) (u.property g i)

theorem send_down (n : ℕ) (u : marks A b ρ n) (y : Stage A b (n+1) → ℂ) :
    send A b ρ (n+1) (pull A b ρ n u) y =
      send A b ρ n u (projOp A b n ℂ *ᵥ y) := by
  change (∑ i, y i • u.val (Surface.down A b n i)) =
    ∑ j, (projOp A b n ℂ *ᵥ y) j • u.val j
  simp only [mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [projOp,projectionMatrix,apply_ite,ite_mul,ite_smul]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck

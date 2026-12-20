/- Ravel Project, various models
Direct twisting on equivariant Betti cochains, smooth boundaries,
and their quotient in all positive degrees. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory Simplicial
noncomputable section
variable {Γ A B V : Type} [Group Γ] [Group A] [Group B]
    [AddCommGroup V] [Module ℂ V] (α : Γ →* A) (β : Γ →* B)
    (τ : Γ →* Module.End ℂ V) (X : Type) [TopologicalSpace X]
    [MulAction A X] [ContinuousConstSMul A X]
    (χ : B →* ℂ) (rat : ∀ g, χ (β g) = 1)

def multiply (rat : ∀ g, χ (β g) = 1) (n : SimplexCategory) :
    Module.End ℂ (cochains α β τ ⊥ X n) where
  toFun x := ⟨fun s b => χ b • x.val s b,by
    constructor
    · intro g s b
      simp only [map_mul,rat,one_mul,x.property.1,map_smul]
    · intro s b k hk; rw [show k = 1 from hk,mul_one]⟩
  map_add' := by
    intro x y; apply Subtype.ext; funext s b
    exact smul_add _ _ _
  map_smul' := by
    intro c x; apply Subtype.ext; funext s b
    exact smul_comm _ _ _

def multiplyFaces (rat : ∀ g, χ (β g) = 1) : geometric α β τ ⊥ X ⟶ geometric α β τ ⊥ X where
  app n := ModuleCat.ofHom (multiply α β τ X χ rat n)
  naturality _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro; rfl

include rat in
theorem multiply_d (n : ℕ) (x : raw α β τ X n) :
    differential α β τ X ⊥ n (multiply α β τ X χ rat _ x) =
      multiply α β τ X χ rat _ (differential α β τ X ⊥ n x) :=
  natural _ _ _ _ (multiplyFaces α β τ X χ rat) _ _

theorem multiply_shift (n : SimplexCategory) (b : B) (x : cochains α β τ ⊥ X n) :
    shift α β τ X n b (multiply α β τ X χ rat n x) =
      χ b • multiply α β τ X χ rat n (shift α β τ X n b x) := by
  apply Subtype.ext; funext s t
  change χ (t*b) • x.val s (t*b) = χ b • χ t • x.val s (t*b)
  rw [map_mul,mul_comm,mul_smul]

variable [TopologicalSpace B] [IsTopologicalGroup B]
    (L : Subgroup B) (op : IsOpen (L : Set B)) (tr : ∀ b ∈ L, χ b = 1)

omit [IsTopologicalGroup B] in
include op tr in
theorem multiply_smooth (n : SimplexCategory) (x : cochains α β τ ⊥ X n)
    (hx : x ∈ smooth (shift α β τ X n)) :
    multiply α β τ X χ rat n x ∈ smooth (shift α β τ X n) := by
  obtain ⟨K,hK,fix⟩ := hx
  refine ⟨L ⊓ K,op.inter hK,?_⟩
  intro b hb
  rw [multiply_shift,fix b hb.2,tr b hb.1,one_smul]

def twist (rat : ∀ g, χ (β g) = 1) (op : IsOpen (L : Set B)) (tr : ∀ b ∈ L, χ b = 1)
    (n : ℕ) : Module.End ℂ (Tower α β τ X n) :=
  let D := boundaries (shift α β τ X ⦋n⦌) (differential α β τ X ⊥ n)
  let T := D.mapQ D (multiply α β τ X χ rat ⦋n+1⦌) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,multiply_smooth α β τ X χ rat L op tr _ x hx,multiply_d α β τ X χ rat n x⟩)
  T.restrict (p := globalClasses (shift α β τ X ⦋n⦌) (shift α β τ X ⦋n+1⦌)
    (differential α β τ X ⊥ n) (differential α β τ X ⊥ (n+1))) (by
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    refine ⟨_,⟨multiply_smooth α β τ X χ rat L op tr _ x hx,?_⟩,rfl⟩
    change differential α β τ X ⊥ (n+1) (multiply α β τ X χ rat _ x) = 0
    change differential α β τ X ⊥ (n+1) x = 0 at he
    rw [multiply_d,he,map_zero])

theorem twist_shift (n : ℕ) (b : B) (z : Tower α β τ X n) :
    towerAction α β τ X n b (twist α β τ X χ L rat op tr n z) =
      χ b • twist α β τ X χ L rat op tr n (towerAction α β τ X n b z) := by
  rcases z with ⟨_,x,hx,rfl⟩
  apply Subtype.ext
  let D := boundaries (shift α β τ X ⦋n⦌) (differential α β τ X ⊥ n)
  change D.mkQ (shift α β τ X _ b (multiply α β τ X χ rat _ x)) =
    χ b • D.mkQ (multiply α β τ X χ rat _ (shift α β τ X _ b x))
  rw [multiply_shift,map_smul]

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem reverse_trivial {b : B} (h : χ b = 1) : χ b⁻¹ = 1 := by
  have e := map_mul χ b b⁻¹
  rwa [h,mul_inv_cancel,map_one,one_mul,eq_comm] at e

def reverseChar : B →* ℂ where
  toFun b := χ b⁻¹
  map_one' := by simp
  map_mul' _ _ := by rw [_root_.mul_inv_rev,map_mul,mul_comm]

omit [IsTopologicalGroup B] in
theorem twist_left (n : ℕ) (z : Tower α β τ X n) :
    twist α β τ X (reverseChar χ) L (fun g => reverse_trivial χ (rat g)) op
      (fun b hb => reverse_trivial χ (tr b hb)) n (twist α β τ X χ L rat op tr n z) = z := by
  rcases z with ⟨_,x,hx,rfl⟩
  apply Subtype.ext
  let D := boundaries (shift α β τ X ⦋n⦌) (differential α β τ X ⊥ n)
  apply congrArg (fun y => D.mkQ y)
  apply Subtype.ext; funext s b
  change χ b⁻¹ • χ b • x.val s b = x.val s b
  rw [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]

omit [IsTopologicalGroup B] in
theorem twist_live (n : ℕ) {z : Tower α β τ X n} (nz : z ≠ 0) :
    twist α β τ X χ L rat op tr n z ≠ 0 := by
  intro h
  have e := twist_left α β τ X χ rat L op tr n z
  rw [h,map_zero] at e
  exact nz e.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

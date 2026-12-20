/- Ravel Project, various models
Character correction in prop:scalar-two-solvable-descent. Work after
transport of the restricted actions to a common frame. The argument
only uses normality, not cyclicity of a particular descent step. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Pairing
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix TraceComparison
variable {G K n I : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I]

abbrev Mat (n K : Type) := Matrix n n K
variable (ρ σ : G →* Mat n K) (o : n)

def ratio (g : G) : K := (σ g * ρ g⁻¹) o o

theorem ratio_eq (H : Subgroup G) [H.Normal] (same : ∀ h ∈ H, σ h = ρ h)
    (a : I → H) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (gram (fun i => ρ (a i))).det ≠ 0) (g : G) :
    σ g = ratio ρ σ o g • ρ g := by
  have comm (i : I) : ρ (a i) * (σ g * ρ g⁻¹) = (σ g * ρ g⁻¹) * ρ (a i) := by
    let h : G := a i
    have he : ρ h * σ g = σ g * ρ (g⁻¹*h*g) := by
      have con : g⁻¹*h*g ∈ H := by simpa using (inferInstance : H.Normal).conj_mem h (a i).property g⁻¹
      rw [← same h (a i).property,← same _ con,← map_mul,← map_mul]
      group
    change ρ h * _ = _ * ρ h
    rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc,← map_mul ρ,← map_mul ρ]
    group
  obtain ⟨c,hc⟩ := centralizer _ size full _ comm
  have co : ratio ρ σ o g = c := by rw [ratio,hc]; simp [Matrix.scalar_apply]
  calc
    σ g = (σ g * ρ g⁻¹) * ρ g := by rw [Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    _ = _ := by rw [hc,co,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]

include o in
theorem scale_unique (g : G) (x y : K) (eq : x • ρ g = y • ρ g) : x = y := by
  have e := congrArg (fun M : Mat n K => (M * ρ g⁻¹) o o) eq
  simpa only [smul_mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.smul_apply,
    one_apply_eq,smul_eq_mul,mul_one] using e

def correction (law : ∀ g, σ g = ratio ρ σ o g • ρ g) : G →* K where
  toFun := ratio ρ σ o
  map_one' := by simp [ratio]
  map_mul' g h := by
    apply scale_unique ρ o (g*h)
    rw [← law,map_mul,law g,law h,smul_mul_assoc,mul_smul_comm,← mul_smul,map_mul]

theorem correction_trivial (law : ∀ g, σ g = ratio ρ σ o g • ρ g)
    (g : G) (same : σ g = ρ g) : correction ρ σ o law g = 1 :=
  scale_unique ρ o g _ _ ((law g).symm.trans (same.trans (one_smul _ _).symm))

theorem corrected (law : ∀ g, σ g = ratio ρ σ o g • ρ g) (g : G) :
    (correction ρ σ o law g)⁻¹ • σ g = ρ g := by
  have nz := ((Group.isUnit g).map (correction ρ σ o law)).ne_zero
  rw [law g]
  exact inv_smul_smul₀ nz _

/-- A relative multiplier is forced to be the square of the
correcting character, including when the two forms initially differ. -/
theorem square_multiplier [Nonempty n] (H : Subgroup G)
    (same : ∀ h ∈ H, σ h = ρ h) (a : I → H)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (gram (fun i => ρ (a i))).det ≠ 0)
    (law : ∀ g, σ g = ratio ρ σ o g • ρ g)
    (S T : (Mat n K)ˣ) (μ ν : G → K) (matchH : ∀ h ∈ H, μ h = ν h)
    (left : ∀ g, (ρ g)ᵀ * S.val * ρ g = μ g • S.val)
    (right : ∀ g, (σ g)ᵀ * T.val * σ g = ν g • T.val) (g : G) :
    ν g = (correction ρ σ o law g)^2 * μ g := by
  have overH (i : I) : (ρ (a i))ᵀ * T.val * ρ (a i) = μ (a i) • T.val := by
    rw [← same _ (a i).property,matchH _ (a i).property,right]
  obtain ⟨c,nz,eq⟩ := form_unique _ size full (fun i => (Group.isUnit _).map ρ)
    S.val T.val S.isUnit T.isUnit (fun i => μ (a i)) (fun i => left _) overH
  have t : (ρ g)ᵀ * T.val * ρ g = μ g • T.val := by
    rw [eq,mul_smul_comm,smul_mul_assoc,left,smul_comm c]
  apply smul_left_injective K T.ne_zero
  dsimp only
  rw [← right,law g,transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,t,
    sq,mul_smul,mul_smul]
  rfl

theorem no_self_twist [Nonempty n] (H : Subgroup G) (a : I → H)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (gram (fun i => ρ (a i))).det ≠ 0)
    (χ : G →* K) (triv : ∀ h ∈ H, χ h = 1)
    (P : (Mat n K)ˣ) (inter : ∀ g, ρ g * P.val = χ g • (P.val * ρ g)) :
    χ = 1 := by
  obtain ⟨c,hc⟩ := centralizer _ size full P.val (fun i => by
    rw [inter,triv _ (a i).property,one_smul])
  apply MonoidHom.ext
  intro g
  have h : ρ g * P.val = P.val * ρ g := by
    rw [hc]; exact (Matrix.scalar_commute c (Commute.all c) (ρ g)).symm
  have nz := (P.isUnit.mul ((Group.isUnit g).map ρ)).ne_zero
  apply smul_left_injective K nz
  dsimp only
  rw [← inter,h,MonoidHom.one_apply,one_smul]
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin

/- Ravel Project, various models
Finite-adelic GL4 acting on the equivariant singular cohomology tower
for GL4(ℝ)/GO(4). All coefficients and positive degrees are allowed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitProjector
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open NumberField CategoryTheory AlgebraicGeometry Matrix Betti Surface Simplicial
open scoped CategoryTheory.MonObj Classical NumberField.AdeleRing
noncomputable section

abbrev RatGL := (Four ℚ)ˣ
abbrev RealGL := (Four (InfiniteAdeleRing ℚ))ˣ

def simOrthogonal (R : Type) [CommRing R] : Subgroup (Four R)ˣ where
  carrier := {x | ∃ u : Rˣ, x.valᵀ * x.val = u.val • (1 : Four R)}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    rw [Units.val_mul,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc x.valᵀ,
      ha,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hb,smul_smul,Units.val_mul]
  inv_mem' := by
    rintro x ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    have e := congrArg (fun z : Four R => (x⁻¹).valᵀ * z * (x⁻¹).val) ha
    change (x⁻¹).valᵀ * (x.valᵀ * x.val) * (x⁻¹).val =
      (x⁻¹).valᵀ * (a.val • (1 : Four R)) * (x⁻¹).val at e
    rw [← Matrix.mul_assoc,← transpose_mul,Units.mul_inv,transpose_one,
      Matrix.one_mul,Units.mul_inv,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at e
    conv_rhs => rw [e,smul_smul,Units.inv_mul,one_smul]

abbrev Space := RealGL ⧸ simOrthogonal (InfiniteAdeleRing ℚ)
def archGL : RatGL →* RealGL := Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).mapMatrix.toMonoidHom
def finiteGL : RatGL →* FiniteGL := Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).mapMatrix.toMonoidHom

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : RatGL →* Module.End ℂ V) (d : ℕ)

abbrev Classes := Tower archGL finiteGL τ Space d
abbrev rightAction : FiniteGL →* Module.End ℂ (Classes τ d) :=
  towerAction archGL finiteGL τ Space d

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

def onClasses : Galois →* Module.End ℂ (Classes τ d) :=
  (rightAction τ d).comp (act A b)

abbrev Marked (n : ℕ) := marks A b (onClasses τ d A b) n
abbrev Filtration (n : ℕ) := slice A b (onClasses τ d A b) n

theorem before_boundary (g : Galois) (z : raw archGL finiteGL τ Space d) :
    differential archGL finiteGL τ Space ⊥ d (shift archGL finiteGL τ Space ⦋d⦌ (act A b g) z) =
      shift archGL finiteGL τ Space ⦋d+1⦌ (act A b g)
        (differential archGL finiteGL τ Space ⊥ d z) :=
  shift_d _ _ _ _ _ _ _

theorem exhaustive (z : Classes τ d) : ∃ n, z ∈ Filtration τ d A b n := by
  obtain ⟨K,op,h⟩ := tower_smooth archGL finiteGL τ Space d z
  obtain ⟨n,hn⟩ := stage_in_open A b K op
  exact ⟨n,fun g hg => h _ (hn g hg)⟩

theorem at_level {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Galois →* Module.End ℂ M) (z : M) (h : ∃ n, z ∈ slice A b ρ n) :
    ∃ n, ∃ u : marks A b ρ n, (base A b ρ n u).val = z := by
  obtain ⟨n,h⟩ := h
  obtain ⟨u,hu⟩ := (base_bijective A b ρ n).2 ⟨z,h⟩
  exact ⟨n,u,congrArg Subtype.val hu⟩

set_option maxHeartbeats 1000000 in
theorem every_class_marked (z : Classes τ d) :
    ∃ n, ∃ u : Marked τ d A b n, (base A b (onClasses τ d A b) n u).val = z :=
  at_level A b (onClasses τ d A b) z (exhaustive τ d A b z)

theorem increasing : Monotone (Filtration τ d A b) := by
  apply monotone_nat_of_le_succ
  intro n z hz g hg
  exact hz _ (down_trivial A b n g hg)

theorem finite_detection {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Galois →* Module.End ℂ M) (z : M)
    (exists_level : ∃ n, z ∈ slice A b ρ n) (nonfixed : ∃ g, ρ g z ≠ z) :
    ∃ n, ∃ u : marks A b ρ (n+1),
      (base A b _ (n+1) u).val = z ∧
      ∃ y, projOp A b n ℂ *ᵥ y = 0 ∧ H A b n *ᵥ y = 0 ∧
        send A b _ (n+1) u y ≠ 0 := by
  have fin := exists_level
  let k := Nat.find fin
  have live : z ∈ slice A b ρ k := Nat.find_spec fin
  have nk : k ≠ 0 := by
    intro zero
    rw [zero] at live
    obtain ⟨g,hg⟩ := nonfixed
    apply hg
    apply live
    rw [MonoidHom.mem_ker,← map_one (stageAction A b 0),← mark_faithful]
    apply Subtype.ext; funext i
    change action A g ((b i).val 0) = action A 1 ((b i).val 0)
    rw [(b i).property.1,map_zero,map_zero]
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero nk
  rw [en] at live
  obtain ⟨u,e⟩ := (base_bijective A b (ρ) (n+1)).2 ⟨z,live⟩
  have eq : (base A b _ (n+1) u).val = z := congrArg Subtype.val e
  refine ⟨n,u,eq,(survives_iff A b _ n u).mpr ?_⟩
  rw [eq]
  exact Nat.find_min fin (show n < k by omega)

theorem away_general {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : FiniteGL →* Module.End ℂ M) (t : FiniteGL) (ht : t.val.map (ev (here p)) = 1)
    (g : Galois) (z : M) : ρ t (ρ (act A b g) z) = ρ (act A b g) (ρ t z) := by
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,act_commute A b g t ht]

theorem away_commutes (t : FiniteGL) (ht : t.val.map (ev (here p)) = 1)
    (g : Galois) (z : Classes τ d) :
    rightAction τ d t (onClasses τ d A b g z) =
      onClasses τ d A b g (rightAction τ d t z) :=
  away_general A b (rightAction τ d) t ht g z

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck

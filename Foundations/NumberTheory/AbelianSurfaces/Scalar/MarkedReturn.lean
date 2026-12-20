/- Ravel Project, various models
One pair of markings realizes a split return on the entire earlier
level. The translate law records the twist before the final recovery. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StageDetector
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiCharacter
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {M : Type} [AddCommGroup M] [Module ℂ M] (π : FiniteGL →* Module.End ℂ M)
    (χ : FiniteGL →* ℂ) (T : Module.End ℂ M)
    (eq : ∀ t z, π t (T z) = χ t • T (π t z))

abbrev readAt := π.comp (act A b)
abbrev earlier (N : ℕ) := slice A b (readAt A b π) N

def raise (N n : ℕ) (le : N ≤ n) (triv : trivialAt A b χ (n+1))
    (tw : ∀ t z, π t (T z) = χ t • T (π t z)) :
    earlier A b π N →ₗ[ℂ] marks A b (readAt A b π) (n+1) :=
  (identify A b (readAt A b π) (n+1)).symm.toLinearMap.comp
    ((T.comp (earlier A b π N).subtype).codRestrict _ (by
      intro z g hg
      have e := kernel_le A b (le.trans (Nat.le_succ _)) g hg
      have f : π (act A b g) z.val = z.val := z.property g e
      change π (act A b g) (T z.val) = T z.val
      rw [tw,f,triv g hg,one_smul]))

theorem raise_base (N n : ℕ) (le : N ≤ n) (triv : trivialAt A b χ (n+1))
    (z : earlier A b π N) :
    (base A b (readAt A b π) (n+1) (raise A b π χ T N n le triv eq z)).val = T z.val :=
  congrArg Subtype.val ((identify A b (readAt A b π) (n+1)).apply_symm_apply _)

theorem read_raised (N n : ℕ) (le : N ≤ n) (triv : trivialAt A b χ (n+1))
    (h : Galois) (fix : stageAction A b n h = 1) (ne : χ (act A b h) ≠ 1)
    (z : earlier A b π N) :
    send A b (readAt A b π) (n+1) (raise A b π χ T N n le triv eq z)
      (pairVector A b n h (χ (act A b h))) = T z.val := by
  have hz : π (act A b h) z.val = z.val := z.property h (kernel_le A b le h fix)
  refine (pair_read A b _ _ _ _ ne _ ?_).trans (raise_base A b π χ T eq N n le triv z)
  rw [raise_base]
  change π (act A b h) (T z.val) = _
  rw [eq,hz]

include eq in
theorem eigen_sum_twist {J : Type} [Fintype J] (t : J → FiniteGL)
    (z : M) (c a : ℂ) (same : ∀ j, χ (t j) = a) (e : ∑ j, π (t j) z = c • z) :
    ∑ j, π (t j) (T z) = (a*c) • T z := by
  simp_rw [eq,same]
  rw [← Finset.smul_sum,← map_sum,e,map_smul,mul_smul]

def SplitStage (N n : ℕ) (y : Stage A b (n+1) → ℂ) : Prop :=
  ∃ (T U : Module.End ℂ M)
    (j : earlier A b π N →ₗ[ℂ] marks A b (readAt A b π) (n+1)),
    (∀ t z, π t (T z) = χ t • T (π t z)) ∧
    (∀ z, U (T z) = z) ∧
    ∀ z : earlier A b π N,
      send A b (readAt A b π) (n+1) (j z) y = T z.val ∧
      U (send A b (readAt A b π) (n+1) (j z) y) = z.val

include eq in
theorem split_of_motion (U : Module.End ℂ M) (left : ∀ z, U (T z) = z)
    (N n : ℕ) (le : N ≤ n) (triv : trivialAt A b χ (n+1))
    (h : Galois) (fix : stageAction A b n h = 1) (ne : χ (act A b h) ≠ 1) :
    SplitStage A b π χ N n (pairVector A b n h (χ (act A b h))) := by
  refine ⟨T,U,raise A b π χ T N n le triv eq,eq,left,fun z => ?_⟩
  have e := read_raised A b π χ T eq N n le triv h fix ne z
  exact ⟨e,by rw [e,left]⟩

theorem betti_split (L : Subgroup FiniteGL) (op : IsOpen (L : Set FiniteGL))
    (rat : ∀ a, χ (finiteGL a) = 1) (tr : ∀ t ∈ L, χ t = 1)
    (N n : ℕ) (le : N ≤ n) (triv : trivialAt A b χ (n+1))
    (h : Galois) (fix : stageAction A b n h = 1) (ne : χ (act A b h) ≠ 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : RatGL →* Module.End ℂ V) (d : ℕ) :
    SplitStage A b (rightAction τ d) χ N n (pairVector A b n h (χ (act A b h))) :=
  split_of_motion A b (rightAction τ d) χ
    (twist archGL finiteGL τ Space χ L rat op tr d)
    (twist_shift archGL finiteGL τ Space χ rat L op tr d)
    _ (twist_left archGL finiteGL τ Space χ rat L op tr d)
    N n le triv h fix ne
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck

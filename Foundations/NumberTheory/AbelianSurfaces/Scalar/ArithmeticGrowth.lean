/- Ravel Project, various models
Minimum kernel over the arithmetic field and the sharp first threshold. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticBack
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
section
variable (J : Subgroup Galois)
local notation "Y" => closedOrbit A d J
def pointRead {n m : ℕ} (f : (Y) n ⟶ (Y) m) [IsMonHom f] :
    orbitQuotient A d.basis J n →+ orbitQuotient A d.basis J m :=
  let u : closedPointsOf ((Y) n) →+ closedPointsOf ((Y) m) := {
    toFun x := Additive.ofMul (x.toMul ≫ f)
    map_zero' := congrArg Additive.ofMul (MonObj.one_comp f)
    map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f) }
  (geometricGroupEquiv A d J m).symm.toAddMonoidHom.comp
    (u.comp (geometricGroupEquiv A d J n).toAddMonoidHom)

def omitted (m k : ℕ) :=
  (torsionQuad (p := p) A k).map (projectOrbit A d.basis J (m+k))

theorem read_minimal (eq : J = principalFrame A d.basis) (m k : ℕ)
    (v : (Y) (m+k) ⟶ (Y) m) [IsMonHom v]
    (fac : forwardOver A d J (m+k) ≫ v = (forwardOver A d J m)^(p^k)) :
    (pointRead A d J v).ker = omitted A d J m k := by
  subst J
  have hv : v = backward A d m k :=
    (cancel_epi (forwardOver A d (principalFrame A d.basis) (m+k))).mp
      (fac.trans (backward_eval A d m k).symm)
  subst v
  exact exact_loss A d m k

theorem read_contains (eq : J = principalFrame A d.basis) (sc : scalarEndomorphisms A)
    (m k : ℕ) (v : (Y) (m+k) ⟶ (Y) m) [IsMonHom v] :
    omitted A d J m k ≤ (pointRead A d J v).ker := by
  subst J
  exact fun x hx => (common_loss A d sc m k x).mpr hx v
end

local notation "D" => arithObject A d L
local notation "H" => L.fixingSubgroup
def arithRead {n m : ℕ} (f : (D) n ⟶ (D) m) [IsMonHom f] :=
  pointRead A d (H) (compareMap A d L f)

theorem arithmetic_minimum (eq : H = principalFrame A d.basis) (m k : ℕ) :
    ∃ f : (D) (m+k) ⟶ (D) m, ∃ _ : IsMonHom f,
      (arithRead A d L f).ker = omitted A d (H) m k := by
  obtain ⟨f,i,e⟩ := arithmetic_back A d L m k eq
  exact ⟨f,i,read_minimal A d (H) eq m k _ e⟩

theorem arithmetic_growth (eq : H = principalFrame A d.basis) (sc : scalarEndomorphisms A) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      ∀ m ≥ M, ∀ k, Nat.card {x : orbitQuotient A d.basis (H) (m+k) //
        ∀ f : (D) (m+k) ⟶ (D) m, ∀ [IsMonHom f], arithRead A d L f x = 0} = p^(r*k) := by
  obtain ⟨M,r,hr,c⟩ := exact_growth A d
  refine ⟨M,r,hr,fun m hm k => ?_⟩
  trans Nat.card (omitted A d (H) m k)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    constructor
    · intro h
      obtain ⟨f,i,e⟩ := arithmetic_minimum A d L eq m k
      rw [← e]
      exact h f
    · intro hx f _
      exact read_contains A d (H) eq sc m k (compareMap A d L f) hx
  · rw [eq]
    exact c m hm k

theorem loss_floor (h : ¬ uniformFrames A d.basis) (m k : ℕ) :
    p^k ≤ lossCount A d m k := by
  induction k with
  | zero => rw [loss_nil,pow_zero]
  | succ k ih =>
    rw [loss_step,pow_succ]
    apply Nat.mul_le_mul ih
    obtain ⟨r,hr⟩ := loss_power A d (m+k)
    rw [hr]
    cases r with
    | zero => exact (h (loss_one_forces A d _ (by simpa using hr))).elim
    | succ r => exact Nat.le_self_pow (by omega) p

theorem small_kernel_iff (eq : H = principalFrame A d.basis) (sc : scalarEndomorphisms A)
    (k : ℕ) (hk : 0 < k) :
    uniformFrames A d.basis ↔ ∃ m : ℕ, ∃ f : (D) (m+k) ⟶ (D) m, ∃ _ : IsMonHom f,
      Finite (arithRead A d L f).ker ∧ Nat.card (arithRead A d L f).ker < p^k := by
  constructor
  · intro h
    obtain ⟨M,r,hr,c⟩ := exact_growth A d
    obtain ⟨f,i,e⟩ := arithmetic_minimum A d L eq M k
    refine ⟨M,f,i,?_⟩
    rw [e,eq]
    refine ⟨lost_finite A d M k,?_⟩
    change lossCount A d M k < _
    rw [c M le_rfl k,hr.mpr h,zero_mul,pow_zero]
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  · rintro ⟨m,f,i,fin,lt⟩
    by_contra h
    have sub : omitted A d (H) m k ≤ (arithRead A d L f).ker :=
      read_contains A d (H) eq sc m k (compareMap A d L f)
    have small := lt_of_le_of_lt (Nat.card_le_card_of_injective
      (Set.inclusion sub) (Set.inclusion_injective sub)) lt
    change Nat.card (omitted A d (H) m k) < p^k at small
    rw [eq] at small
    exact (loss_floor A d h m k).not_gt small
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Standard rational isotropic line and plane and their adelic unipotent
radicals. Coordinates use e1,e2,f1,f2 in that order. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicContinuity
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti MeasureTheory
noncomputable section

inductive Parabolic | siegel | klingen
  deriving DecidableEq

def grade : Parabolic → Index → ℕ
  | .siegel, .inl _ => 0
  | .siegel, .inr _ => 1
  | .klingen, .inl i => if i = 0 then 0 else 1
  | .klingen, .inr i => if i = 0 then 2 else 1

variable {R : Type} [CommRing R]
def lowers (p : Parabolic) (M : Four R) : Prop :=
  ∀ i j, grade p j ≤ grade p i → M i j = 0

theorem mul_lowers (p : Parabolic) (A B : Four R)
    (h : lowers p (A-1)) (k : lowers p (B-1)) : lowers p (A*B-1) := by
  have e : A*B-1 = (A-1)*(B-1) + (A-1) + (B-1) := by noncomm_ring
  rw [e]
  intro i j ge
  rw [Matrix.add_apply,Matrix.add_apply,h _ _ ge,k _ _ ge,add_zero,add_zero,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases le : grade p l ≤ grade p i
  · rw [h _ _ le,zero_mul]
  · rw [k _ _ (by omega),mul_zero]

/-- Identity on the graded pieces of the self-dual flag. Requiring
the condition for both directions makes the subgroup explicit. -/
def unipotent (p : Parabolic) (R : Type) [CommRing R] : Subgroup (GSp R) where
  carrier := {g | multiplier R g = 1 ∧ lowers p ((standard R g).val-1) ∧
    lowers p ((standard R g⁻¹).val-1)}
  one_mem' := by simp [lowers]
  mul_mem' := by
    rintro a b ⟨ha,ia,ja⟩ ⟨hb,ib,jb⟩
    refine ⟨by rw [map_mul,ha,hb,one_mul],?_,?_⟩
    · rw [map_mul,Units.val_mul]; exact mul_lowers _ _ _ ia ib
    · rw [ _root_.mul_inv_rev,map_mul,Units.val_mul]; exact mul_lowers _ _ _ jb ja
  inv_mem' := by
    rintro a ⟨ha,ia,ja⟩
    exact ⟨by rw [map_inv,ha,inv_one],ja,by rw [inv_inv]; exact ia⟩

variable (F : Type) [Field F] [NumberField F]
def radical (p : Parabolic) : Subgroup (Global F) :=
  (unipotent p _).prod (unipotent p _)

def principal : Subgroup (Global F) :=
  (Betti.diagonal (archMap F) (finiteMap F)).range

abbrev Ambient := Global F ⧸ Discrete.rationalCenter F
abbrev Orbit (p : Parabolic) := radical F p ⧸ (principal F).subgroupOf (radical F p)

def embed (p : Parabolic) : Orbit F p → Ambient F :=
  Quotient.map' (fun u : radical F p => u.val) (by
    intro x y rel
    rw [QuotientGroup.leftRel_eq] at rel ⊢
    exact (show principal F ≤ Discrete.rationalCenter F from le_sup_left) rel)

theorem embed_continuous (p : Parabolic) : Continuous (embed F p) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp continuous_subtype_val

/-- Translation by an element of the unipotent group acts on both
quotients through the same orbit map. -/
theorem embed_action (p : Parabolic) (u : radical F p) (x : Orbit F p) :
    embed F p (u • x) = u.val • embed F p x := by
  induction x using QuotientGroup.induction_on with
  | _ y => rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp

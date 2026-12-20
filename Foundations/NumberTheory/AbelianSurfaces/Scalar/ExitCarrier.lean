/- Ravel Project, various models
The lifted length kernel and its actual first-entry witnesses. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open PisotSpec.ExposedPairExclusion PisotSpec.ResetBranching PisotSpec.NonunitReturnSeparation
open PisotSpec.OrderedResidueSupport Foundations.Substitutions.Model PisotMassGap
open PairedOccurrenceEnumeration
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι)
local notation "V" => Fin n → ℤ

def physicalHistory (l : ℕ) : ((V) × (V)) →ₗ[ℤ] (V) where
  toFun x := F.mat^l *ᵥ x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,mulVec_add]; abel
  map_smul' r x := by change F.mat^l *ᵥ (r • x.1) + r • x.2 = r • (F.mat^l *ᵥ x.1 + x.2); rw [mulVec_smul,smul_add]

abbrev ExitSpace (l : ℕ) := LinearMap.ker (physicalHistory F l)

def exitEquiv (l : ℕ) : (V) ≃ₗ[ℤ] ExitSpace F l where
  toFun v := ⟨(v,-(F.mat^l *ᵥ v)),by
    change F.mat^l *ᵥ v + -(F.mat^l *ᵥ v) = 0
    exact add_neg_cancel _⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (eq_neg_of_add_eq_zero_right (show F.mat^l *ᵥ x.val.1 + x.val.2 = 0 from x.property)).symm
  map_add' x y := by apply Subtype.ext; simp [mulVec_add,add_comm]
  map_smul' r x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -(F.mat^l *ᵥ (r • x)) = r • -(F.mat^l *ᵥ x)
    rw [mulVec_smul,smul_neg]

include a in
theorem exit_space_exact (l : ℕ) (v u : V) :
    observedLength (historyLength F.ell F.beta l) (Fin.append v u) = 0 ↔
      (v,u) ∈ ExitSpace F l := by
  rw [history_projection (F.lengths a),combineHistory,F.same_mat]
  change observedLength F.ell (F.mat^l *ᵥ v + u) = 0 ↔ F.mat^l *ᵥ v + u = 0
  exact ⟨length_faithful F a,fun e => by rw [e]; simp [observedLength]⟩

include a in
theorem placed_inside (i : Fin n) (w : List F.ι) (pair : matchingIndices ((F.block w).img i))
    (v : V) (e : cut ((F.block w).img i) pair.val.1.val -
      cut ((F.block w).img i) pair.val.2.val = F.mat^w.length *ᵥ v) :
    IsOverlap F.ell (i,i,observedLength F.ell v) := by
  let W := (F.block w).img i
  have scale := length_pow (F.lengths a) w.length v
  rw [F.same_mat,← e,length_sub,← pos_cut,← pos_cut] at scale
  have pos := (F.lengths a).1
  have bound (j : Fin W.length) :
      0 ≤ PisotSpec.Subst.pos F.ell W j.val ∧ PisotSpec.Subst.pos F.ell W j.val < F.beta^w.length * F.ell i := by
    have h := pos_strictMono F.ell pos W j.isLt le_rfl
    rw [Subst.pos_length,show len F.ell W = _ from (F.block w).len_img (F.block_length w) i] at h
    exact ⟨pos_nonneg _ pos _ _,h⟩
  have hp := pow_pos (zero_lt_one.trans F.pisot.2.1) w.length
  have left := bound pair.val.1
  have right := bound pair.val.2
  change PisotSpec.Subst.pos F.ell W pair.val.1.val - PisotSpec.Subst.pos F.ell W pair.val.2.val =
    F.beta^w.length * observedLength F.ell v at scale
  constructor
  · apply (mul_lt_mul_iff_right₀ hp).mp
    change F.beta^w.length * observedLength F.ell v < F.beta^w.length * F.ell i
    linarith
  · apply (mul_lt_mul_iff_right₀ hp).mp
    change F.beta^w.length * -F.ell i < F.beta^w.length * observedLength F.ell v
    rw [mul_neg]; linarith

namespace LatticePool
variable {F} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "E" => (ℕ × ℕ) × PairState (Fin n) ℝ

/-- All intermediate states must be noncoincident. The final parameter
is the accumulated plus-minus prefix difference in child coordinates. -/
inductive FirstExit : (C).NC → ℕ → (V) → Prop
  | exit (i : (C).NC) (e : E) (he : e ∈ (C).children i.val)
      (hit : (C).coincidence ((C).target i.val e.1) = true) :
      FirstExit i 1 (P.prefixDifference a i.val e.1)
  | step (i j : (C).NC) (e : E) (he : e ∈ (C).children i.val)
      (move : (C).target i.val e.1 = j.val) {l : ℕ} {u : V} (tail : FirstExit j l u) :
      FirstExit i (l+1) (F.mat^l *ᵥ P.prefixDifference a i.val e.1 + u)

theorem has_exit (hn : 2 ≤ n) (i : (C).NC) : ∃ l u, P.FirstExit a i l u := by
  have path := P.access a hn i
  induction path with
  | exit i e he hit => exact ⟨_,_,.exit i e he hit⟩
  | step i j e he move _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.step i j e he move tail⟩

theorem exit_identity {i : (C).NC} {l : ℕ} {u : V} (path : P.FirstExit a i l u) :
    u = F.mat^l *ᵥ P.offset i.val := by
  induction path with
  | exit i e he hit => rw [pow_one]; exact P.at_exit a i.val e he hit
  | step i j e he move _ ih =>
    have law := P.indexed_offset a i.val e he
    rw [move] at law
    rw [pow_succ,← mulVec_mulVec,← law,mulVec_add,ih,add_comm]

theorem exit_carrier {i : (C).NC} {l : ℕ} {u : V} (path : P.FirstExit a i l u)
    (ne : P.offset i.val ≠ 0) :
    HasCarrier (historyLength F.ell F.beta l) ∧
    (exitEquiv F l (P.offset i.val)).val = (P.offset i.val,-u) ∧
    ¬ HasCarrier F.ell := by
  have e := P.exit_identity a path
  refine ⟨witnessed_history_carrier (F.lengths a) l (P.offset i.val) (-u) ne ?_,?_,
    original_exclusion (sigma:=F.subst a) (by rw [F.same_mat];exact F.pisot)
      (by rw [F.same_mat]; exact F.nonsingular) (F.lengths a)⟩
  · rw [combineHistory,F.same_mat,e,add_neg_cancel]
  · rw [e]; rfl
end LatticePool
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

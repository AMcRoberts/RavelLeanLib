import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! The conserved charges of defects in a forming tiling.

A word of tiles has at each level a charge: its letter counts modulo those of the supertiles of that
level. Exchanging tiles does not change it and joining words adds it. A word made only of supertiles
has charge zero, so a word with nonzero charge always keeps a defect. When the determinant is one or
minus one there are no charges at all. -/

namespace Foundations.Substitutions.Evolution

open PisotSpec PisotSpec.Subst Matrix

variable {n : ℕ} (σ : Subst n)

/-- Letter counts of a word. -/
def counts (w : List (Fin n)) : Fin n → ℤ := fun a => w.count a

theorem counts_append (u v : List (Fin n)) : counts (u ++ v) = counts u + counts v := by
  funext a
  simp [counts]

/-- The letter counts of the supertiles of level `k`. -/
def supercounts (k : ℕ) : AddSubgroup (Fin n → ℤ) := (Matrix.mulVecLin (σ.mat^k)).toAddMonoidHom.range

/-- The charge of a word at level `k`. -/
def charge' (k : ℕ) (w : List (Fin n)) : (Fin n → ℤ) ⧸ supercounts σ k := QuotientAddGroup.mk (counts w)

/-- Joining words adds charges. -/
theorem charge_join (k : ℕ) (u v : List (Fin n)) : charge' σ k (u ++ v) = charge' σ k u + charge' σ k v := by
  simp [charge',counts_append]

/-- Exchanging tiles keeps the charge. -/
theorem charge_exchange (k : ℕ) {u v : List (Fin n)} (h : u.Perm v) : charge' σ k u = charge' σ k v := by
  have : counts u = counts v := funext fun a => by simp [counts,h.count_eq a]
  simp [charge',this]

theorem counts_inflate (k : ℕ) (u : List (Fin n)) : counts (u.flatMap (σ.iter k)) = (σ.mat^k) *ᵥ counts u := by
  induction u with
  | nil =>
    funext a
    simp [counts,Matrix.mulVec,dotProduct]
  | cons b u ih =>
    have e : counts (b :: u) = Pi.single b 1 + counts u := by
      funext a
      simp only [counts,List.count_cons,Pi.add_apply,Pi.single_apply]
      by_cases h : b = a
      · simp [h,add_comm]
      · simp [h,Ne.symm h]
    rw [List.flatMap_cons,counts_append,ih,e,Matrix.mulVec_add]
    congr 1
    funext a
    rw [Matrix.mulVec_single_one]
    exact (σ.mat_pow_apply k a b).symm

/-- A word made of supertiles has no charge. -/
theorem charge_tiled (k : ℕ) (u : List (Fin n)) : charge' σ k (u.flatMap (σ.iter k)) = 0 := by
  rw [charge',QuotientAddGroup.eq_zero_iff,counts_inflate]
  exact ⟨counts u,rfl⟩

/-- A charged word never becomes a word of supertiles by exchanging tiles. -/
theorem charged_stays (k : ℕ) {w : List (Fin n)} (h : charge' σ k w ≠ 0) (v : List (Fin n)) (p : w.Perm v) (u : List (Fin n)) :
    v ≠ u.flatMap (σ.iter k) := by
  rintro rfl
  exact h ((charge_exchange σ k p).trans (charge_tiled σ k u))

/-- Inserting a word of supertiles does not change the charge: a charge can move through the tiling. -/
theorem charge_moves (k : ℕ) (p q u : List (Fin n)) : charge' σ k (p ++ (u.flatMap (σ.iter k) ++ q)) = charge' σ k (p ++ q) := by
  rw [charge_join,charge_join,charge_join,charge_tiled,zero_add]

/-- No charges for determinant one or minus one. -/
theorem no_charge (h : IsUnit σ.mat.det) (k : ℕ) (w : List (Fin n)) : charge' σ k w = 0 := by
  rw [charge',QuotientAddGroup.eq_zero_iff]
  have u : IsUnit (σ.mat^k).det := by rw [Matrix.det_pow]; exact h.pow k
  refine ⟨(σ.mat^k)⁻¹ *ᵥ counts w,?_⟩
  change (σ.mat^k) *ᵥ ((σ.mat^k)⁻¹ *ᵥ counts w) = counts w
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]

/-- If every letter count is a supertile count then the determinant is a unit: otherwise charges exist. -/
theorem charge_exists (h : ¬ IsUnit σ.mat.det) : ∃ v : Fin n → ℤ, v ∉ supercounts σ 1 := by
  by_contra! all
  apply h
  have sur : Function.Surjective (σ.mat.mulVec) := by
    intro v
    obtain ⟨x,hx⟩ := all v
    refine ⟨x,?_⟩
    rw [pow_one] at hx
    exact hx
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)

end Foundations.Substitutions.Evolution

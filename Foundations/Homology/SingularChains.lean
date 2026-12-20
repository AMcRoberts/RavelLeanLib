import Mathlib

namespace Foundations.Homology.SingularChains

/-!
# Singular chains

The free abelian group of singular `n`-simplices, the boundary operator, and the proof that
`∂² = 0`.  This is the algebraic starting point for the singular-homology development used by
`Sources.JordanCurveTheorem`; see that file's header for full source attribution and the
overall dependency map across the split-out files.

Naming policy: concrete mathematical objects use descriptive names (`SingularSimplex`,
`SingularChain`, `chainBoundary`); this module contains no `sorry`.
-/
open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

/-! Set-level singular chains: the free abelian group on continuous singular
simplices.  No categorical singular-homology object is used here. -/

abbrev SingularSimplex (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

abbrev SingularChain (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  SingularSimplex n X →₀ ℤ

noncomputable def face {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

noncomputable def simplexBoundary (n : ℕ) (σ : SingularSimplex (n + 1) X) : SingularChain n X :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.single (σ.comp (face i)) 1

noncomputable def chainBoundary (n : ℕ) : SingularChain (n + 1) X →ₗ[ℤ] SingularChain n X :=
  Finsupp.linearCombination ℤ (simplexBoundary n)

@[simp] lemma chainBoundary_single (n : ℕ) (σ : SingularSimplex (n + 1) X) :
    chainBoundary n (Finsupp.single σ 1) = simplexBoundary n σ := by
  simp [chainBoundary]

noncomputable def cycles : (n : ℕ) → Submodule ℤ (SingularChain n X)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (chainBoundary (X := X) n)

noncomputable def boundaries (n : ℕ) : Submodule ℤ (SingularChain n X) :=
  LinearMap.range (chainBoundary (X := X) n)

abbrev Homology (n : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  (cycles (X := X) n : Submodule ℤ (SingularChain n X)) ⧸
    (boundaries (X := X) n).comap (cycles (X := X) n).subtype

noncomputable instance (n : ℕ) (X : Type*) [TopologicalSpace X] :
    AddCommGroup (Homology n X) := inferInstance

noncomputable instance (n : ℕ) (X : Type*) [TopologicalSpace X] : Module ℤ (Homology n X) :=
  inferInstance

noncomputable def augmentation : SingularChain 0 X →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

@[simp] lemma augmentation_single (σ : SingularSimplex 0 X) :
    augmentation (Finsupp.single σ 1) = 1 := by
  simp [augmentation]


noncomputable def homologyClass (n : ℕ) (c : SingularChain n X)
    (hc : c ∈ cycles (X := X) n) : Homology n X :=
  Submodule.Quotient.mk ⟨c, hc⟩


/-! ## JCT-0 — Singular chains and the chain complex

/-! **Plain-language purpose of this block.**
A singular n-simplex is a continuous map from the standard geometric n-simplex into X. A singular
chain is a finite integer-weighted sum of those maps. Its boundary is the alternating sum of the
faces. The decisive algebraic fact is ∂² = 0: each codimension-two face occurs twice, once with
each sign. This makes it meaningful to call ker ∂ the cycles, im ∂ the boundaries, and to define
homology as cycles modulo boundaries.
-/

Foundational face algebra, augmentation, and the proof that successive singular boundaries cancel.
-/

/-! ## JCT-0 — `∂² = 0` -/
 
noncomputable def doubleBoundaryTerm {n : ℕ} (σ : SingularSimplex (n + 2) X)
    (p : Fin (n + 3) × Fin (n + 2)) : SingularChain n X :=
  (-1 : ℤ) ^ (p.1.val + p.2.val) •
    Finsupp.single (σ.comp ((face p.1).comp (face p.2))) 1

/-- swap the two "successive face" indices across the codimension-two diagonal -/
def swapSuccessiveFaces {n : ℕ} (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
  if h : Fin.castSucc p.2 < p.1 then
    (Fin.castSucc p.2, Fin.pred p.1 (lt_of_le_of_lt (Fin.zero_le _) h).ne')
  else
    (Fin.succ p.2, p.1.castLT (by
      have : p.1 ≤ Fin.castSucc p.2 := not_lt.mp h
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp this) p.2.isLt))

@[simp] lemma swapSuccessiveFaces_involutive {n : ℕ} (p : Fin (n + 3) × Fin (n + 2)) : swapSuccessiveFaces (swapSuccessiveFaces p) = p := by
  rcases p with ⟨a, b⟩
  unfold swapSuccessiveFaces
  by_cases h : Fin.castSucc b < a
  · have hab : (b : ℕ) < a := by simpa [Fin.lt_def] using h
    rw [dif_pos h]
    have hne : ¬ Fin.castSucc (Fin.pred a (lt_of_le_of_lt (Fin.zero_le _) h).ne')
        < Fin.castSucc b := by
      simp only [not_lt, Fin.le_def, Fin.coe_castSucc, Fin.coe_pred]; omega
    rw [dif_neg hne]
    refine Prod.ext ?_ ?_ <;> apply Fin.ext <;>
      simp only [Fin.val_succ, Fin.coe_castLT, Fin.coe_castSucc, Fin.coe_pred] <;> omega
  · have hab : (a : ℕ) ≤ b := by
      have : a ≤ Fin.castSucc b := not_lt.mp h
      simpa [Fin.le_def] using this
    rw [dif_neg h]
    have hlt : Fin.castSucc (a.castLT (by
        have : a ≤ Fin.castSucc b := not_lt.mp h
        exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp this) b.isLt))
        < Fin.succ b := by
      simp only [Fin.lt_def, Fin.coe_castSucc, Fin.coe_castLT, Fin.val_succ]; omega
    rw [dif_pos hlt]
    refine Prod.ext ?_ ?_ <;> apply Fin.ext <;>
      simp only [Fin.coe_castSucc, Fin.coe_pred, Fin.coe_castLT, Fin.val_succ] <;> omega


/-! The elementary relation between two successive faces. -/
lemma face_comp_face_of_lt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (h : Fin.castSucc j < i) :
    (face i).comp (face j) =
      (face (Fin.castSucc j)).comp (face (i.pred h.ne_zero)) := by
  apply ContinuousMap.ext
  intro x
  change stdSimplex.map i.succAbove (stdSimplex.map j.succAbove x) =
    stdSimplex.map (Fin.castSucc j).succAbove
      (stdSimplex.map (i.pred h.ne_zero).succAbove x)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  funext k
  simp only [Function.comp_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  change j + 1 ≤ i at h
  have h' : j + 1 ≤ i := h
  dsimp [Fin.succAbove]
  split_ifs <;> simp [Fin.pred, Fin.subNat] at * <;> omega

lemma doubleBoundaryTerm_swapSuccessiveFaces {n : ℕ} (σ : SingularSimplex (n + 2) X) (p : Fin (n + 3) × Fin (n + 2)) :
    doubleBoundaryTerm σ (swapSuccessiveFaces p) = - doubleBoundaryTerm σ p := by
  rcases p with ⟨a, b⟩
  unfold swapSuccessiveFaces doubleBoundaryTerm
  by_cases h : Fin.castSucc b < a
  · have hab : (b : ℕ) < a := by simpa [Fin.lt_def] using h
    rw [dif_pos h]
    have hfc := face_comp_face_of_lt (n := n) h
    have hT : (face (Fin.castSucc b)).comp (face (Fin.pred a (lt_of_le_of_lt (Fin.zero_le _) h).ne'))
        = (face a).comp (face b) := by
      rw [hfc]
    simp only [Fin.coe_castSucc, Fin.coe_pred]
    rw [hT]
    rw [show (b : ℕ) + (a - 1) = (a + b) - 1 by omega]
    rw [show (a : ℕ) + b = ((a + b) - 1) + 1 by omega, pow_succ]
    ring_nf
    simp [neg_smul]
  · have hab : (a : ℕ) ≤ b := by
      have : a ≤ Fin.castSucc b := not_lt.mp h; simpa [Fin.le_def] using this
    rw [dif_neg h]
    have ha2 : (a : ℕ) < n + 2 := by
      have : a ≤ Fin.castSucc b := not_lt.mp h
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp this) b.isLt
    have hlt : Fin.castSucc (a.castLT ha2) < Fin.succ b := by
      simp only [Fin.lt_def, Fin.coe_castSucc, Fin.coe_castLT, Fin.val_succ]; omega
    have hfc := face_comp_face_of_lt (n := n) hlt
    have hcs : Fin.castSucc (a.castLT ha2) = a := Fin.castSucc_castLT a ha2
    have hpr : (Fin.succ b).pred hlt.ne_zero = b := Fin.pred_succ b
    have hT : (face (Fin.succ b)).comp (face (a.castLT ha2))
        = (face a).comp (face b) := by
      rw [hfc, hpr, hcs]
    simp only [Fin.val_succ, Fin.coe_castLT]
    rw [hT]
    rw [show (b : ℕ) + 1 + a = (a + b) + 1 by omega, pow_succ]
    ring_nf
    simp [neg_smul]

lemma chainBoundary_comp_chainBoundary (n : ℕ) :
    (chainBoundary (X := X) n).comp (chainBoundary (X := X) (n + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext; intro σ a
  change chainBoundary n (chainBoundary (n + 1) (Finsupp.single σ a)) = 0
  have hσ : chainBoundary n (chainBoundary (n + 1) (Finsupp.single σ (1:ℤ))) = 0 := by
    rw [chainBoundary_single]
    simp only [simplexBoundary, map_sum, map_smul, chainBoundary_single]
    -- ∑ i, (-1)^i • simplexBoundary n (σ ∘ face i) = 0
    have expand : ∀ i : Fin (n + 3),
        ((-1 : ℤ) ^ (i : ℕ)) • simplexBoundary n (σ.comp (face i))
          = ∑ j : Fin (n + 2), doubleBoundaryTerm σ (i, j) := by
      intro i
      rw [simplexBoundary, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul, ← pow_add, ContinuousMap.comp_assoc]
      rfl
    calc ∑ i : Fin (n + 3), ((-1:ℤ) ^ (i : ℕ)) • simplexBoundary n (σ.comp (face i))
        = ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), doubleBoundaryTerm σ (i, j) := by
          exact Finset.sum_congr rfl (fun i _ => expand i)
      _ = ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p := by
          rw [← Finset.sum_product', Finset.univ_product_univ]
      _ = 0 := by
          have hbij : ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p
              = ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ (swapSuccessiveFaces p) :=
            (Equiv.sum_comp
              ⟨swapSuccessiveFaces, swapSuccessiveFaces, swapSuccessiveFaces_involutive, swapSuccessiveFaces_involutive⟩ (doubleBoundaryTerm σ)).symm
          have hneg : ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ (swapSuccessiveFaces p)
              = - ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun p _ => doubleBoundaryTerm_swapSuccessiveFaces σ p)
          have hself : (∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p)
              = - ∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p := hbij.trans hneg
          have : (2 : ℤ) • (∑ p : Fin (n + 3) × Fin (n + 2), doubleBoundaryTerm σ p) = 0 := by
            rw [two_smul]; nth_rewrite 2 [hself]; simp
          have h2 : (2 : ℤ) ≠ 0 := by norm_num
          exact (smul_eq_zero.mp this).resolve_left h2
  calc chainBoundary n (chainBoundary (n + 1) (Finsupp.single σ a))
      = chainBoundary n (chainBoundary (n + 1) (a • Finsupp.single σ (1:ℤ))) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    _ = a • chainBoundary n (chainBoundary (n + 1) (Finsupp.single σ (1:ℤ))) := by
        rw [map_smul, map_smul]
    _ = a • (0 : SingularChain n X) := by rw [hσ]
    _ = 0 := smul_zero a

lemma boundaries_le_cycles (n : ℕ) :
    boundaries (X := X) (n + 1) ≤ cycles (X := X) (n + 1) := by
  rintro c ⟨d, rfl⟩
  simp only [cycles, LinearMap.mem_ker]
  have := chainBoundary_comp_chainBoundary (X := X) n
  exact congrArg (fun L => L d) this


open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]



end Foundations.Homology.SingularChains

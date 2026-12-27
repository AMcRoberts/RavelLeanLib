import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance

namespace Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-3 — Barycentric subdivision and the small-simplices theorem

/-! **Plain-language purpose of this block.**
Barycentric subdivision replaces a simplex by a signed sum of smaller simplices. It preserves
homology but shrinks geometric diameter. Those two properties let us subdivide any finite chain
until every simplex lies inside one member of a chosen open cover. The length of this section
comes from proving both sides honestly: exact chain identities and quantitative metric shrinkage.
-/

Historical attribution: barycentric subdivision and the small-simplices/excision argument are
classical simplicial and singular-homology tools.  This file follows the standard modern treatment
used in Hatcher; no priority claim is made for the auxiliary metric and support lemmas.

Linear subdivision, affine realization, support flags, quantitative mesh control, iteration, and open-cover smallness.
-/

/-! ## JCT-3 — Linear chains and cone operators

Barycentric subdivision is easiest to organize first on finite vertex tuples.
No topology enters in this layer: a linear `n`-simplex is simply an ordered
`(n+1)`-tuple of vertices, with the usual alternating deletion boundary.
Later these tuples will be realized as affine singular simplices in a convex
standard simplex and transported to arbitrary singular simplices by naturality.
-/

abbrev LinSimplex (n : ℕ) (Y : Type*) := Fin (n + 1) → Y

abbrev LinChain (n : ℕ) (Y : Type*) := LinSimplex n Y →₀ ℤ

noncomputable def linFace {Y : Type*} {n : ℕ} (i : Fin (n + 2))
    (v : LinSimplex (n + 1) Y) : LinSimplex n Y :=
  fun k => v (i.succAbove k)

noncomputable def linBoundaryFun {Y : Type*} (n : ℕ)
    (v : LinSimplex (n + 1) Y) : LinChain n Y :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (linFace i v) 1

noncomputable def linPartial {Y : Type*} (n : ℕ) :
    LinChain (n + 1) Y →ₗ[ℤ] LinChain n Y :=
  Finsupp.linearCombination ℤ (linBoundaryFun n)

@[simp] lemma linPartial_single {Y : Type*} (n : ℕ) (v : LinSimplex (n + 1) Y) :
    linPartial n (Finsupp.single v 1) = linBoundaryFun n v := by
  simp [linPartial]

noncomputable def linConeSimplex {Y : Type*} {n : ℕ} (b : Y)
    (v : LinSimplex n Y) : LinSimplex (n + 1) Y :=
  Fin.cons b v

noncomputable def linCone {Y : Type*} (b : Y) (n : ℕ) :
    LinChain n Y →ₗ[ℤ] LinChain (n + 1) Y :=
  Finsupp.lmapDomain ℤ ℤ (linConeSimplex b)

@[simp] lemma linCone_single {Y : Type*} (b : Y) (n : ℕ) (v : LinSimplex n Y) :
    linCone b n (Finsupp.single v 1) = Finsupp.single (linConeSimplex b v) 1 := by
  simp [linCone]

@[simp] lemma linFace_zero_cone {Y : Type*} {n : ℕ} (b : Y)
    (v : LinSimplex n Y) :
    linFace (0 : Fin (n + 2)) (linConeSimplex b v) = v := by
  funext j
  simp [linFace, linConeSimplex]

@[simp] lemma linFace_succ_cone {Y : Type*} {n : ℕ} (b : Y)
    (v : LinSimplex (n + 1) Y) (i : Fin (n + 2)) :
    linFace i.succ (linConeSimplex b v) =
      linConeSimplex b (linFace i v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [linFace, linConeSimplex, Fin.succ_succAbove_zero, Fin.cons_zero]
  · simp [linFace, linConeSimplex, Fin.succ_succAbove_succ, Fin.cons_succ]

private lemma linBoundaryFun_cone_succ {Y : Type*} {n : ℕ} (b : Y)
    (v : LinSimplex (n + 1) Y) :
    linBoundaryFun (n + 1) (linConeSimplex b v) =
      Finsupp.single v 1 - linCone b n (linBoundaryFun n v) := by
  classical
  rw [linBoundaryFun, Fin.sum_univ_succ, linBoundaryFun]
  simp only [Fin.val_zero, pow_zero, one_smul, linFace_zero_cone,
    map_sum, map_smul, linCone_single, linFace_succ_cone, Fin.val_succ]
  simp_rw [pow_succ]
  simp only [smul_eq_mul, mul_one, mul_neg, neg_smul]
  rw [Finset.sum_neg_distrib]
  abel

private lemma linCone_boundary_succ_linear {Y : Type*} (b : Y) (n : ℕ) :
    (linPartial (Y := Y) (n + 1)).comp (linCone b (n + 1)) =
      LinearMap.id - (linCone b n).comp (linPartial (Y := Y) n) := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show (fun₀ | v => a) = a • Finsupp.single v 1 by simp]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
    linCone_single, linPartial_single]
  rw [linBoundaryFun_cone_succ] <;> module

lemma linCone_boundary_succ {Y : Type*} (b : Y) (n : ℕ)
    (c : LinChain (n + 1) Y) :
    linPartial (Y := Y) (n + 1) (linCone b (n + 1) c) =
      c - linCone b n (linPartial (Y := Y) n c) := by
  exact LinearMap.congr_fun (linCone_boundary_succ_linear b n) c

/-! The zero-dimensional vertex and augmentation are separated out because the
cone boundary in degree zero has the extra augmentation term.  Keeping these
named now avoids an artificial `n = -1` convention in the subdivision recursion. -/

noncomputable def linVertex {Y : Type*} (b : Y) : LinSimplex 0 Y :=
  fun _ => b

noncomputable def linAugmentation {Y : Type*} : LinChain 0 Y →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

@[simp] lemma linAugmentation_single {Y : Type*} (v : LinSimplex 0 Y) :
    linAugmentation (Finsupp.single v 1) = 1 := by
  simp [linAugmentation]

@[simp] lemma linFace_one_cone_zero {Y : Type*} (b : Y) (v : LinSimplex 0 Y) :
    linFace (1 : Fin 2) (linConeSimplex b v) = linVertex b := by
  funext j
  fin_cases j
  simp [linFace, linConeSimplex, linVertex]

private lemma linBoundaryFun_cone_zero {Y : Type*} (b : Y) (v : LinSimplex 0 Y) :
    linBoundaryFun 0 (linConeSimplex b v) =
      Finsupp.single v 1 - Finsupp.single (linVertex b) 1 := by
  rw [linBoundaryFun, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    linFace_zero_cone, linFace_one_cone_zero]
  abel

noncomputable def linAugmentationAt {Y : Type*} (b : Y) :
    LinChain 0 Y →ₗ[ℤ] LinChain 0 Y where
  toFun c := linAugmentation c • Finsupp.single (linVertex b) 1
  map_add' c d := by
    rw [map_add, add_smul]
  map_smul' a c := by
    simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

@[simp] lemma linAugmentationAt_apply {Y : Type*} (b : Y) (c : LinChain 0 Y) :
    linAugmentationAt b c =
      linAugmentation c • Finsupp.single (linVertex b) 1 := rfl

private lemma linCone_boundary_zero_linear {Y : Type*} (b : Y) :
    (linPartial (Y := Y) 0).comp (linCone b 0) =
      LinearMap.id - linAugmentationAt b := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show (fun₀ | v => a) = a • Finsupp.single v 1 by simp]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, linCone_single, linPartial_single, linAugmentationAt_apply,
    linAugmentation_single, smul_eq_mul, mul_one]
  rw [linBoundaryFun_cone_zero]
  abel

lemma linCone_boundary_zero {Y : Type*} (b : Y) (c : LinChain 0 Y) :
    linPartial (Y := Y) 0 (linCone b 0 c) =
      c - linAugmentation c • Finsupp.single (linVertex b) 1 := by
  exact LinearMap.congr_fun (linCone_boundary_zero_linear b) c

/-! ## §3b: affine realization and barycenters in a standard simplex

The subdivision recursion is first defined on vertex tuples whose vertices lie in a
standard simplex.  `linRealizePoint` evaluates the corresponding affine simplex by
barycentric coordinates, while `linBarycenter` is its value at the standard barycenter.
These definitions isolate the convexity/topology needed by the later subdivision
operator from the purely combinatorial cone identities above. -/

noncomputable def linRealizePoint {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun j => ∑ i, t i * v i j,
    fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg (stdSimplex.zero_le t i) (stdSimplex.zero_le (v i) j),
    by
      calc
        (∑ j, ∑ i, t i * v i j) = ∑ i, ∑ j, t i * v i j := Finset.sum_comm
        _ = ∑ i, t i * 1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, stdSimplex.sum_eq_one]
        _ = 1 := by simp [stdSimplex.sum_eq_one]⟩

@[simp] lemma linRealizePoint_apply {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) :
    (linRealizePoint v t : Fin (m + 1) → ℝ) j = ∑ x, t x * (v x) j := rfl


noncomputable def linRealize {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    SingularSimplex n (stdSimplex ℝ (Fin (m + 1))) :=
  ⟨linRealizePoint v, by
    apply Continuous.subtype_mk
    refine continuous_pi fun j => ?_
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

@[simp] lemma linRealize_apply {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    linRealize v t = linRealizePoint v t := rfl

noncomputable def linBarycenter {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  linRealizePoint v (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))

@[simp] lemma linBarycenter_apply {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) (j : Fin (m + 1)) :
    linBarycenter v j =
      ∑ i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) * v i j := by
  change (∑ i : Fin (n + 1),
    (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).val i * v i j) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [stdSimplex.barycenter_apply, Fintype.card_fin]
  push_cast
  ring

/-! ## §3c: barycentric subdivision on linear chains

The recursion is the standard Hatcher recursion: degree zero is the identity; in
positive degree the subdivision of a simplex is the cone, from its barycenter, on
the already-subdivided boundary.  Defining the operator directly as a linear map
makes later naturality and chain-homotopy statements generator reductions. -/

noncomputable def linSubdivide {m : ℕ} :
    (n : ℕ) → LinChain n (stdSimplex ℝ (Fin (m + 1))) →ₗ[ℤ]
      LinChain n (stdSimplex ℝ (Fin (m + 1)))
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ (fun v =>
      linCone (linBarycenter v) n (linSubdivide n (linBoundaryFun n v)))

@[simp] lemma linSubdivide_zero {m : ℕ} :
    linSubdivide (m := m) 0 = LinearMap.id := rfl

@[simp] lemma linSubdivide_zero_apply {m : ℕ}
    (c : LinChain 0 (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivide (m := m) 0 c = c := by
  rfl

@[simp] lemma linSubdivide_succ_single {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivide (m := m) (n + 1) (Finsupp.single v 1) =
      linCone (linBarycenter v) n
        (linSubdivide (m := m) n (linBoundaryFun n v)) := by
  simp [linSubdivide]

@[simp] lemma linSubdivide_smul_single {m n : ℕ}
    (a : ℤ) (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivide (m := m) n (a • Finsupp.single v 1) =
      a • linSubdivide (m := m) n (Finsupp.single v 1) := by
  exact map_smul (linSubdivide (m := m) n) a (Finsupp.single v 1)

/-! The canonical affine simplex in `Δⁿ` is its ordered vertex tuple.  Realizing
a linear chain gives an ordinary singular chain in the same ambient standard simplex. -/

noncomputable def linStdVertices (n : ℕ) :
    LinSimplex n (stdSimplex ℝ (Fin (n + 1))) :=
  fun i => stdSimplex.vertex i

noncomputable def linRealizeChain {m n : ℕ} :
    LinChain n (stdSimplex ℝ (Fin (m + 1))) →ₗ[ℤ]
      SingularChain n (stdSimplex ℝ (Fin (m + 1))) :=
  Finsupp.lmapDomain ℤ ℤ linRealize

@[simp] lemma linRealizeChain_single {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linRealizeChain (Finsupp.single v 1) = Finsupp.single (linRealize v) 1 := by
  simp [linRealizeChain]

noncomputable def universalSubdivision (n : ℕ) :
    SingularChain n (stdSimplex ℝ (Fin (n + 1))) :=
  linRealizeChain
    (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1))

noncomputable def subdivideSimplex {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex n X) : SingularChain n X :=
  chainMap n σ (universalSubdivision n)

noncomputable def subdivide {X : Type*} [TopologicalSpace X] (n : ℕ) :
    SingularChain n X →ₗ[ℤ] SingularChain n X :=
  Finsupp.linearCombination ℤ (subdivideSimplex n)

@[simp] lemma subdivide_single {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : SingularSimplex n X) :
    subdivide n (Finsupp.single σ 1) = subdivideSimplex n σ := by
  simp [subdivide]

/-! ## §3d: boundary algebra for linear subdivision

Before transporting subdivision to singular chains, we prove the linear-chain boundary
squares to zero and that `linSubdivide` is a chain map.  This keeps the recursive cone
calculation entirely inside the free chain groups on vertex tuples. -/

lemma linFace_comp_face {Y : Type*} {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (h : Fin.castSucc j < i) (v : LinSimplex (n + 2) Y) :
    linFace j (linFace i v) =
      linFace (i.pred h.ne_zero) (linFace (Fin.castSucc j) v) := by
  funext k
  change v (i.succAbove (j.succAbove k)) =
    v ((Fin.castSucc j).succAbove ((i.pred h.ne_zero).succAbove k))
  congr 1
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  change j + 1 ≤ i at h
  dsimp [Fin.succAbove]
  split_ifs at * <;> simp [Fin.pred, Fin.subNat] at * <;> omega

noncomputable def linDbl {Y : Type*} {n : ℕ} (v : LinSimplex (n + 2) Y)
    (p : Fin (n + 3) × Fin (n + 2)) : LinChain n Y :=
  (-1 : ℤ) ^ (p.1.val + p.2.val) •
    Finsupp.single (linFace p.2 (linFace p.1 v)) 1

lemma linDbl_flp {Y : Type*} {n : ℕ} (v : LinSimplex (n + 2) Y)
    (p : Fin (n + 3) × Fin (n + 2)) :
    linDbl v (swapSuccessiveFaces p) = - linDbl v p := by
  rcases p with ⟨a, b⟩
  unfold swapSuccessiveFaces linDbl
  by_cases h : Fin.castSucc b < a
  · have hab : (b : ℕ) < a := by simpa [Fin.lt_def] using h
    rw [dif_pos h]
    have hT := linFace_comp_face (Y := Y) (n := n) h v
    simp only [Fin.coe_castSucc, Fin.coe_pred]
    rw [hT]
    rw [show (b : ℕ) + (a - 1) = (a + b) - 1 by omega]
    rw [show (a : ℕ) + b = ((a + b) - 1) + 1 by omega, pow_succ]
    ring_nf
    simp [neg_smul]
  · have hab : (a : ℕ) ≤ b := by
      have : a ≤ Fin.castSucc b := not_lt.mp h
      simpa [Fin.le_def] using this
    rw [dif_neg h]
    have ha2 : (a : ℕ) < n + 2 := by
      have : a ≤ Fin.castSucc b := not_lt.mp h
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp this) b.isLt
    have hlt : Fin.castSucc (a.castLT ha2) < Fin.succ b := by
      simp only [Fin.lt_def, Fin.coe_castSucc, Fin.coe_castLT, Fin.val_succ]
      omega
    have hT := linFace_comp_face (Y := Y) (n := n) hlt v
    have hcs : Fin.castSucc (a.castLT ha2) = a := Fin.castSucc_castLT a ha2
    have hpr : (Fin.succ b).pred hlt.ne_zero = b := Fin.pred_succ b
    simp only [Fin.val_succ, Fin.coe_castLT]
    rw [hT, hpr, hcs]
    rw [show (b : ℕ) + 1 + a = (a + b) + 1 by omega, pow_succ]
    ring_nf
    simp [neg_smul]

lemma linBoundary_boundary {Y : Type*} (n : ℕ) :
    (linPartial (Y := Y) n).comp (linPartial (Y := Y) (n + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  change linPartial n (linPartial (n + 1) (Finsupp.single v a)) = 0
  have hv : linPartial n (linPartial (n + 1) (Finsupp.single v (1 : ℤ))) = 0 := by
    rw [linPartial_single]
    simp only [linBoundaryFun, map_sum, map_smul, linPartial_single]
    have expand : ∀ i : Fin (n + 3),
        ((-1 : ℤ) ^ (i : ℕ)) • linBoundaryFun n (linFace i v) =
          ∑ j : Fin (n + 2), linDbl v (i, j) := by
      intro i
      rw [linBoundaryFun, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul, ← pow_add]
      rfl
    calc
      ∑ i : Fin (n + 3), ((-1 : ℤ) ^ (i : ℕ)) • linBoundaryFun n (linFace i v)
          = ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), linDbl v (i, j) := by
              exact Finset.sum_congr rfl (fun i _ => expand i)
      _ = ∑ p : Fin (n + 3) × Fin (n + 2), linDbl v p := by
            rw [← Finset.sum_product', Finset.univ_product_univ]
      _ = 0 := by
        have hbij : ∑ p : Fin (n + 3) × Fin (n + 2), linDbl v p =
            ∑ p : Fin (n + 3) × Fin (n + 2), linDbl v (swapSuccessiveFaces p) :=
          (Equiv.sum_comp ⟨swapSuccessiveFaces, swapSuccessiveFaces, swapSuccessiveFaces_involutive, swapSuccessiveFaces_involutive⟩ (linDbl v)).symm
        have hneg : ∑ p : Fin (n + 3) × Fin (n + 2), linDbl v (swapSuccessiveFaces p) =
            - ∑ p : Fin (n + 3) × Fin (n + 2), linDbl v p := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => linDbl_flp v p)
        have hself := hbij.trans hneg
        have htwo : (2 : ℤ) • (∑ p : Fin (n + 3) × Fin (n + 2), linDbl v p) = 0 := by
          rw [two_smul]
          nth_rewrite 2 [hself]
          simp
        exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  calc
    linPartial n (linPartial (n + 1) (Finsupp.single v a))
        = linPartial n (linPartial (n + 1) (a • Finsupp.single v (1 : ℤ))) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    _ = a • linPartial n (linPartial (n + 1) (Finsupp.single v (1 : ℤ))) := by
          rw [map_smul, map_smul]
    _ = 0 := by rw [hv, smul_zero]

lemma linAugmentation_boundary_zero {Y : Type*} :
    linAugmentation (Y := Y) ∘ₗ linPartial (Y := Y) 0 = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show Finsupp.single v a = a • Finsupp.single v 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, linPartial_single, linBoundaryFun,
    map_sum, map_smul, linAugmentation_single, smul_eq_mul, mul_one]
  rw [show (∑ x : Fin 2, (-1 : ℤ) ^ (x : ℕ)) = 0 from by decide]
  simp

lemma linSubdivide_boundary {m n : ℕ} :
    (linSubdivide (m := m) n).comp (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) n) =
      (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) n).comp
        (linSubdivide (m := m) (n + 1)) := by
  induction n with
  | zero =>
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single, smul_eq_mul]]
      simp only [LinearMap.comp_apply, map_smul]
      apply congrArg (fun z => a • z)
      rw [linSubdivide_zero_apply, linPartial_single, linSubdivide_succ_single,
        linCone_boundary_zero]
      have haug := LinearMap.congr_fun
        (linAugmentation_boundary_zero (Y := stdSimplex ℝ (Fin (m + 1))))
        (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, linPartial_single] at haug
      simp only [linSubdivide_zero_apply]
      rw [haug, zero_smul, sub_zero]
  | succ n ih =>
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single, smul_eq_mul]]
      simp only [LinearMap.comp_apply, map_smul, linPartial_single,
        linSubdivide_succ_single]
      rw [linCone_boundary_succ]
      have hih := congrArg (fun L => L (linBoundaryFun (n + 1) v)) ih
      simp only [LinearMap.comp_apply] at hih
      rw [← hih]
      have hsq := congrArg (fun L => L (Finsupp.single v 1))
        (linBoundary_boundary (Y := stdSimplex ℝ (Fin (m + 1))) n)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, linPartial_single] at hsq
      rw [hsq]
      simp


/-! ## §3e: affine realization respects faces and boundary

These lemmas are the bridge from the linear barycentric subdivision calculation to
ordinary singular chains.  The pointwise face lemma is intentionally isolated: once it
is available, boundary compatibility is a free-chain generator computation and the
singular subdivision chain-map identity follows from functoriality. -/

private lemma linRealizePoint_face {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    linRealizePoint (linFace i v) t =
      linRealizePoint v (stdSimplex.map i.succAbove t) := by
  apply Subtype.ext
  funext j
  simp only [linRealizePoint, linFace, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply]
  classical
  let f : Fin (n + 1) → Fin (n + 2) := i.succAbove
  change (∑ k : Fin (n + 1), t k * v (f k) j) =
    ∑ l : Fin (n + 2), (∑ k with f k = l, t k) * v l j
  symm
  calc
    (∑ l : Fin (n + 2), (∑ k with f k = l, t k) * v l j) =
        ∑ l : Fin (n + 2), ∑ k with f k = l, t k * v l j := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_mul]
    _ = ∑ l : Fin (n + 2), ∑ k with f k = l, t k * v (f k) j := by
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_filter] at hk
          rw [hk.2]
    _ = ∑ k : Fin (n + 1), t k * v (f k) j := by
          exact Finset.sum_fiberwise Finset.univ f (fun k => t k * v (f k) j)

lemma linRealize_face {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2)) :
    linRealize (linFace i v) = (linRealize v).comp (face i) := by
  ext t j
  exact congrArg (fun u => u j) (linRealizePoint_face v i t)

lemma linRealizeChain_boundary {m n : ℕ} :
    (linRealizeChain (m := m) (n := n)).comp
        (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) n) =
      (chainBoundary (X := stdSimplex ℝ (Fin (m + 1))) n).comp
        (linRealizeChain (m := m) (n := n + 1)) := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show Finsupp.single v a = a • Finsupp.single v 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, linPartial_single,
    linRealizeChain_single, chainBoundary_single]
  unfold linBoundaryFun simplexBoundary
  simp only [map_sum, map_smul, linRealizeChain_single]
  refine congrArg (fun z => a • z) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [linRealize_face]


/-! ### Naturality of linear subdivision under standard-simplex coordinate maps

This is the missing transport layer needed for `subdivide_boundary`.  We make the
ambient affine map explicit on vertex tuples/chains, prove that barycenters, cones,
and boundaries commute with it, and then prove subdivision naturality by induction.
-/

noncomputable def linStdMapSimplex {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    LinSimplex n (stdSimplex ℝ (Fin (p + 1))) :=
  fun k => stdSimplex.map g (v k)

noncomputable def linStdMap {m p : ℕ} (g : Fin (m + 1) → Fin (p + 1)) (n : ℕ) :
    LinChain n (stdSimplex ℝ (Fin (m + 1))) →ₗ[ℤ]
      LinChain n (stdSimplex ℝ (Fin (p + 1))) :=
  Finsupp.lmapDomain ℤ ℤ (linStdMapSimplex g)

@[simp] lemma linStdMap_single {m p n : ℕ} (g : Fin (m + 1) → Fin (p + 1))
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linStdMap g n (Finsupp.single v 1) =
      Finsupp.single (linStdMapSimplex g v) 1 := by
  simp [linStdMap]

private lemma linStdMapSimplex_face {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (i : Fin (n + 2))
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) :
    linStdMapSimplex g (linFace i v) =
      linFace i (linStdMapSimplex g v) := by
  rfl

private lemma linStdMap_boundaryFun {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) :
    linStdMap g n (linBoundaryFun n v) =
      linBoundaryFun n (linStdMapSimplex g v) := by
  classical
  unfold linBoundaryFun
  simp only [map_sum, map_smul, linStdMap_single, linStdMapSimplex_face]

private lemma linStdMapSimplex_cone {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (b : stdSimplex ℝ (Fin (m + 1)))
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linStdMapSimplex g (linConeSimplex b v) =
      linConeSimplex (stdSimplex.map g b) (linStdMapSimplex g v) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> rfl

private lemma linStdMap_cone {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (b : stdSimplex ℝ (Fin (m + 1)))
    (c : LinChain n (stdSimplex ℝ (Fin (m + 1)))) :
    linStdMap g (n + 1) (linCone b n c) =
      linCone (stdSimplex.map g b) n (linStdMap g n c) := by
  classical
  have hmap :
      (linStdMap g (n + 1)).comp (linCone b n) =
        (linCone (stdSimplex.map g b) n).comp (linStdMap g n) := by
    apply Finsupp.lhom_ext
    intro v a
    rw [show Finsupp.single v a = a • Finsupp.single v 1 by
      simp [Finsupp.smul_single, smul_eq_mul]]
    simp only [LinearMap.comp_apply, map_smul, linCone_single, linStdMap_single]
    rw [linStdMapSimplex_cone]
  exact LinearMap.congr_fun hmap c

private lemma linBarycenter_stdMap {m p n : ℕ}
    (g : Fin (m + 1) → Fin (p + 1))
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linBarycenter (linStdMapSimplex g v) =
      stdSimplex.map g (linBarycenter v) := by
  ext j
  simp only [linBarycenter_apply, linStdMapSimplex, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma linSubdivide_stdMap {m p : ℕ}
    (g : Fin (m + 1) → Fin (p + 1)) :
    ∀ n : ℕ,
      (linStdMap g n).comp (linSubdivide (m := m) n) =
        (linSubdivide (m := p) n).comp (linStdMap g n)
  | 0 => by
      ext c v
      rfl
  | n + 1 => by
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single, smul_eq_mul]]
      simp only [LinearMap.comp_apply, map_smul, linSubdivide_succ_single,
        linStdMap_single]
      apply congrArg (fun z => a • z)
      rw [linStdMap_cone, linBarycenter_stdMap]
      have ih := LinearMap.congr_fun (linSubdivide_stdMap g n) (linBoundaryFun n v)
      simp only [LinearMap.comp_apply] at ih
      rw [ih, linStdMap_boundaryFun]

private lemma linRealizePoint_stdMap_succAbove {m n : ℕ}
    (i : Fin (m + 2))
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    linRealizePoint (linStdMapSimplex i.succAbove v) t =
      stdSimplex.map i.succAbove (linRealizePoint v t) := by
  apply Subtype.ext
  funext j
  show (∑ x, t x *
          (FunOnFinite.linearMap ℝ ℝ i.succAbove (v x).val) j) =
      (FunOnFinite.linearMap ℝ ℝ i.succAbove
        (fun y => ∑ x, t x * (v x).val y)) j
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma linRealize_stdMap_succAbove {n r : ℕ}
    (i : Fin (r + 2))
    (v : LinSimplex n (stdSimplex ℝ (Fin (r + 1)))) :
    linRealize (linStdMapSimplex i.succAbove v) =
      (face i).comp (linRealize v) := by
  ext t j
  exact congrArg (fun u => u j) (linRealizePoint_stdMap_succAbove i v t)

private lemma linRealizeChain_stdMap_succAbove {n r : ℕ}
    (i : Fin (r + 2)) :
    (linRealizeChain (m := r + 1) (n := n)).comp
        (linStdMap i.succAbove n) =
      (chainMap n (face i)).comp
        (linRealizeChain (m := r) (n := n)) := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show Finsupp.single v a = a • Finsupp.single v 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, linStdMap_single,
    linRealizeChain_single, chainMap_single]
  rw [linRealize_stdMap_succAbove]

private lemma linStdMap_stdVertices_succAbove (n : ℕ) (i : Fin (n + 2)) :
    linStdMapSimplex i.succAbove (linStdVertices n) =
      linFace i (linStdVertices (n + 1)) := by
  funext k
  apply Subtype.ext
  funext j
  simp [linStdMapSimplex, linStdVertices, linFace, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply, stdSimplex.vertex_coe, Pi.single_apply]

private lemma universalSubdivision_face (n : ℕ) (i : Fin (n + 2)) :
    chainMap n (face i) (universalSubdivision n) =
      linRealizeChain
        (linSubdivide (m := n + 1) n
          (Finsupp.single (linFace i (linStdVertices (n + 1))) 1)) := by
  unfold universalSubdivision
  have hreal := LinearMap.congr_fun
    (linRealizeChain_stdMap_succAbove (n := n) (r := n) i)
    (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1))
  simp only [LinearMap.comp_apply] at hreal
  rw [← hreal]
  have hsub := LinearMap.congr_fun (linSubdivide_stdMap i.succAbove n)
    (Finsupp.single (linStdVertices n) 1)
  simp only [LinearMap.comp_apply, linStdMap_single] at hsub
  rw [hsub, linStdMap_stdVertices_succAbove]

private lemma linStdVertices_realize (n : ℕ) :
    linRealize (linStdVertices n) = ContinuousMap.id _ := by
  ext t j
  change (∑ i : Fin (n + 1), t i * (stdSimplex.vertex i : stdSimplex ℝ (Fin (n + 1))) j) = t j
  classical
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma universalSubdivision_boundary (n : ℕ) :
    chainBoundary (X := stdSimplex ℝ (Fin (n + 2))) n (universalSubdivision (n + 1)) =
      linRealizeChain
        (linSubdivide (m := n + 1) n
          (linBoundaryFun n (linStdVertices (n + 1)))) := by
  unfold universalSubdivision
  have hreal := congrArg (fun L => L
      (linSubdivide (m := n + 1) (n + 1)
        (Finsupp.single (linStdVertices (n + 1)) 1)))
    (linRealizeChain_boundary (m := n + 1) (n := n))
  simp only [LinearMap.comp_apply] at hreal
  rw [← hreal]
  have hsub := LinearMap.congr_fun
    (linSubdivide_boundary (m := n + 1) (n := n))
    (Finsupp.single (linStdVertices (n + 1)) 1)
  simp only [LinearMap.comp_apply, linPartial_single] at hsub
  rw [← hsub]

lemma subdivide_boundary {X : Type*} [TopologicalSpace X] (n : ℕ) :
    (subdivide (X := X) n).comp (chainBoundary (X := X) n) =
      (chainBoundary (X := X) n).comp (subdivide (X := X) (n + 1)) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, chainBoundary_single, subdivide_single,
    subdivideSimplex]
  apply congrArg (fun z => a • z)
  have hcb := LinearMap.congr_fun
    (chainMap_boundary (X := stdSimplex ℝ (Fin (n + 2))) n σ)
    (universalSubdivision (n + 1))
  simp only [LinearMap.comp_apply] at hcb
  rw [← hcb, universalSubdivision_boundary]
  conv_lhs => rw [simplexBoundary]
  simp only [map_sum, map_smul, subdivide_single, subdivideSimplex, linBoundaryFun,
    linRealizeChain_single, chainMap_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [chainMap_comp, LinearMap.comp_apply, universalSubdivision_face]

-- ==== END earlier development APPEND ====

/-! ## §3 parallel lane A: naturality and iteration

This lane depends only on the already-defined singular subdivision operator.  It does
not use `subdivide_boundary`, so it can be checked independently of the chain-map
transport proof.
-/

lemma subdivide_natural {Y : Type*} [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) :
    (chainMap n f).comp (subdivide (X := X) n) =
      (subdivide (X := Y) n).comp (chainMap n f) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, subdivide_single, chainMap_single,
    subdivideSimplex]
  have hcomp := congrArg (fun L => L (universalSubdivision n))
    (chainMap_comp (X := stdSimplex ℝ (Fin (n + 1))) n σ f)
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]

noncomputable def iterateSubdivide {X : Type*} [TopologicalSpace X] (n : ℕ) :
    ℕ → SingularChain n X →ₗ[ℤ] SingularChain n X
  | 0 => LinearMap.id
  | k + 1 => (subdivide (X := X) n).comp (iterateSubdivide n k)

@[simp] lemma iterateSubdivide_zero {X : Type*} [TopologicalSpace X] (n : ℕ) :
    iterateSubdivide (X := X) n 0 = LinearMap.id := rfl

@[simp] lemma iterateSubdivide_succ {X : Type*} [TopologicalSpace X]
    (n k : ℕ) :
    iterateSubdivide (X := X) n (k + 1) =
      (subdivide (X := X) n).comp (iterateSubdivide n k) := rfl

@[simp] lemma iterateSubdivide_zero_apply {X : Type*} [TopologicalSpace X]
    (n : ℕ) (c : SingularChain n X) :
    iterateSubdivide (X := X) n 0 c = c := rfl

@[simp] lemma iterateSubdivide_succ_apply {X : Type*} [TopologicalSpace X]
    (n k : ℕ) (c : SingularChain n X) :
    iterateSubdivide (X := X) n (k + 1) c =
      subdivide n (iterateSubdivide n k c) := rfl

lemma iterateSubdivide_natural {Y : Type*} [TopologicalSpace Y]
    (n k : ℕ) (f : C(X, Y)) :
    (chainMap n f).comp (iterateSubdivide (X := X) n k) =
      (iterateSubdivide (X := Y) n k).comp (chainMap n f) := by
  induction k with
  | zero =>
      simp only [iterateSubdivide_zero, LinearMap.comp_id, LinearMap.id_comp]
  | succ k ih =>
      apply LinearMap.ext
      intro c
      simp only [LinearMap.comp_apply, iterateSubdivide_succ_apply]
      have hs := congrArg (fun L => L (iterateSubdivide (X := X) n k c))
        (subdivide_natural (X := X) n f)
      simp only [LinearMap.comp_apply] at hs
      rw [hs]
      have hih := congrArg (fun L => L c) ih
      simp only [LinearMap.comp_apply] at hih
      rw [hih]

/-! ## §3 parallel lane B: subdivision-homotopy operator scaffold

This lane defines the recursive operator that will witness `S ~ id`.  Its hard boundary
identity is intentionally separated from the definition and generator formulas, so the
operator can elaborate independently while `subdivide_boundary` is being checked.
-/

noncomputable def linSubdivideHomotopy {m : ℕ} :
    (n : ℕ) → LinChain n (stdSimplex ℝ (Fin (m + 1))) →ₗ[ℤ]
      LinChain (n + 1) (stdSimplex ℝ (Fin (m + 1)))
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ (fun v =>
      linCone (linBarycenter v) (n + 1)
        (linSubdivide (m := m) (n + 1) (Finsupp.single v 1) -
          Finsupp.single v 1 -
          linSubdivideHomotopy n (linBoundaryFun n v)))

@[simp] lemma linSubdivideHomotopy_zero {m : ℕ} :
    linSubdivideHomotopy (m := m) 0 = 0 := rfl

@[simp] lemma linSubdivideHomotopy_zero_apply {m : ℕ}
    (c : LinChain 0 (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivideHomotopy (m := m) 0 c = 0 := rfl

@[simp] lemma linSubdivideHomotopy_succ_single {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivideHomotopy (m := m) (n + 1) (Finsupp.single v 1) =
      linCone (linBarycenter v) (n + 1)
        (linSubdivide (m := m) (n + 1) (Finsupp.single v 1) -
          Finsupp.single v 1 -
          linSubdivideHomotopy (m := m) n (linBoundaryFun n v)) := by
  simp [linSubdivideHomotopy]

@[simp] lemma linSubdivideHomotopy_smul_single {m n : ℕ}
    (a : ℤ) (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    linSubdivideHomotopy (m := m) n (a • Finsupp.single v 1) =
      a • linSubdivideHomotopy (m := m) n (Finsupp.single v 1) := by
  exact map_smul (linSubdivideHomotopy (m := m) n) a (Finsupp.single v 1)

noncomputable def universalSubdivisionHomotopy (n : ℕ) :
    SingularChain (n + 1) (stdSimplex ℝ (Fin (n + 1))) :=
  linRealizeChain
    (linSubdivideHomotopy (m := n) n
      (Finsupp.single (linStdVertices n) 1))

noncomputable def subdivideHomotopySimplex {X : Type*} [TopologicalSpace X]
    (n : ℕ) (σ : SingularSimplex n X) : SingularChain (n + 1) X :=
  chainMap (n + 1) σ (universalSubdivisionHomotopy n)

noncomputable def subdivideHomotopy {X : Type*} [TopologicalSpace X] (n : ℕ) :
    SingularChain n X →ₗ[ℤ] SingularChain (n + 1) X :=
  Finsupp.linearCombination ℤ (subdivideHomotopySimplex n)

@[simp] lemma subdivideHomotopy_single {X : Type*} [TopologicalSpace X]
    (n : ℕ) (σ : SingularSimplex n X) :
    subdivideHomotopy n (Finsupp.single σ 1) =
      subdivideHomotopySimplex n σ := by
  simp [subdivideHomotopy]

/-! ## §3 parallel lane C: small chains and metric bookkeeping

The open-cover subcomplex can be defined before the diameter-decay theorem.  This lane
sets up the generators and proves closure of a small simplex under taking faces; the
metric definitions are kept independent of the later contraction estimate.
-/

def SmallSimplex {X : Type*} [TopologicalSpace X] (U : Set (Set X))
    {n : ℕ} (σ : SingularSimplex n X) : Prop :=
  ∃ V ∈ U, Set.range σ ⊆ V

def smallChainGenerators {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : Set (SingularChain n X) :=
  {c | ∃ σ : SingularSimplex n X, SmallSimplex U σ ∧ c = Finsupp.single σ 1}

noncomputable def smallChains {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : Submodule ℤ (SingularChain n X) :=
  Submodule.span ℤ (smallChainGenerators U n)

lemma smallChainGenerators_mono {X : Type*} [TopologicalSpace X]
    {U V : Set (Set X)} {n : ℕ}
    (hUV : ∀ A ∈ U, ∃ B ∈ V, A ⊆ B) :
    smallChainGenerators U n ⊆ smallChainGenerators V n := by
  rintro c ⟨σ, hσ, rfl⟩
  rcases hσ with ⟨A, hAU, hσA⟩
  rcases hUV A hAU with ⟨B, hBV, hAB⟩
  exact ⟨σ, ⟨B, hBV, hσA.trans hAB⟩, rfl⟩


lemma small_simplex_face {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) {n : ℕ} {σ : SingularSimplex (n + 1) X}
    (hσ : SmallSimplex U σ) (i : Fin (n + 2)) :
    SmallSimplex U (σ.comp (face i)) := by
  rcases hσ with ⟨V, hVU, hsub⟩
  refine ⟨V, hVU, ?_⟩
  rintro x ⟨t, rfl⟩
  exact hsub ⟨face i t, rfl⟩
lemma small_single_mem {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) {n : ℕ} {σ : SingularSimplex n X}
    (hσ : SmallSimplex U σ) :
    Finsupp.single σ 1 ∈ smallChains U n := by
  apply Submodule.subset_span
  exact ⟨σ, hσ, rfl⟩

lemma boundaryFun_mem_smallChains {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) {n : ℕ} {σ : SingularSimplex (n + 1) X}
    (hσ : SmallSimplex U σ) :
    simplexBoundary n σ ∈ smallChains U n := by
  classical
  unfold simplexBoundary
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact small_single_mem U (small_simplex_face U hσ i)

lemma smallChains_le_partial_comap {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) :
    smallChains U (n + 1) ≤
      Submodule.comap (chainBoundary (X := X) n) (smallChains U n) := by
  apply Submodule.span_le.2
  rintro c ⟨σ, hσ, rfl⟩
  change chainBoundary (X := X) n (Finsupp.single σ 1) ∈ smallChains U n
  rw [chainBoundary_single]
  exact boundaryFun_mem_smallChains U hσ


lemma simplexRange_isBounded {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (σ : SingularSimplex n X) : Bornology.IsBounded (Set.range σ) := by
  exact (isCompact_range σ.continuous).isBounded
lemma smallChains_mono {X : Type*} [TopologicalSpace X]
    {U V : Set (Set X)} {n : ℕ}
    (hUV : ∀ A ∈ U, ∃ B ∈ V, A ⊆ B) :
    smallChains U n ≤ smallChains V n := by
  exact Submodule.span_mono (smallChainGenerators_mono hUV)
lemma partial_mem_smallChains {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) {n : ℕ} {c : SingularChain (n + 1) X}
    (hc : c ∈ smallChains U (n + 1)) :
    chainBoundary (X := X) n c ∈ smallChains U n := by
  exact (smallChains_le_partial_comap U n) hc


noncomputable def simplexDiam {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (σ : SingularSimplex n X) : ℝ :=
  Metric.diam (Set.range σ)

noncomputable def linSimplexDiam {Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (v : LinSimplex n Y) : ℝ :=
  Metric.diam (Set.range v)

lemma simplexDiam_nonneg {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (σ : SingularSimplex n X) : 0 ≤ simplexDiam σ :=
  Metric.diam_nonneg

lemma linSimplexDiam_nonneg {Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (v : LinSimplex n Y) : 0 ≤ linSimplexDiam v :=
  Metric.diam_nonneg

lemma simplexImage_face_subset {X : Type*} [TopologicalSpace X]
    {n : ℕ} (σ : SingularSimplex (n + 1) X) (i : Fin (n + 2)) :
    Set.range (σ.comp (face i)) ⊆ Set.range σ := by
  rintro x ⟨t, rfl⟩
  exact ⟨face i t, rfl⟩

/-! ## §3g: operator identities and additional parallel consequences

The easy consequences are kept independent of the operator-hard induction below: iterated
subdivision is a chain map, and the already-defined subdivision homotopy is natural under
continuous maps. -/

lemma iterateSubdivide_boundary {X : Type*} [TopologicalSpace X]
    (n k : ℕ) :
    (iterateSubdivide (X := X) n k).comp (chainBoundary (X := X) n) =
      (chainBoundary (X := X) n).comp (iterateSubdivide (X := X) (n + 1) k) := by
  induction k with
  | zero =>
      simp only [iterateSubdivide_zero, LinearMap.id_comp, LinearMap.comp_id]
  | succ k ih =>
      apply LinearMap.ext
      intro c
      simp only [LinearMap.comp_apply, iterateSubdivide_succ_apply]
      have hs := LinearMap.congr_fun (subdivide_boundary (X := X) n)
        (iterateSubdivide (X := X) (n + 1) k c)
      simp only [LinearMap.comp_apply] at hs
      rw [← hs]
      have hih := LinearMap.congr_fun ih c
      simp only [LinearMap.comp_apply] at hih
      rw [hih]

lemma subdivideHomotopy_natural {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) :
    (chainMap (n + 1) f).comp (subdivideHomotopy (X := X) n) =
      (subdivideHomotopy (X := Y) n).comp (chainMap n f) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.comp_apply, map_smul, subdivideHomotopy_single,
    chainMap_single, subdivideHomotopySimplex]
  have hcomp := congrArg (fun L => L (universalSubdivisionHomotopy n))
    (chainMap_comp (X := stdSimplex ℝ (Fin (n + 1))) (n + 1) σ f)
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]

private lemma linSubdivideHomotopy_cycle_zero {m : ℕ}
    (v : LinSimplex 1 (stdSimplex ℝ (Fin (m + 1)))) :
    linPartial (Y := stdSimplex ℝ (Fin (m + 1))) 0
      (linSubdivide (m := m) 1 (Finsupp.single v 1) -
        Finsupp.single v 1) = 0 := by
  have hs := LinearMap.congr_fun (linSubdivide_boundary (m := m) (n := 0))
    (Finsupp.single v 1)
  simp only [LinearMap.comp_apply, linPartial_single, linSubdivide_zero_apply] at hs
  rw [map_sub, ← hs, linPartial_single]
  abel

private lemma linSubdivideHomotopy_identity_one {m : ℕ} :
    (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) 1).comp
        (linSubdivideHomotopy (m := m) 1) +
      (linSubdivideHomotopy (m := m) 0).comp
        (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) 0) =
      linSubdivide (m := m) 1 - LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show Finsupp.single v a = a • Finsupp.single v 1 by
    simp [Finsupp.smul_single, smul_eq_mul]]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_smul, linSubdivideHomotopy_succ_single,
    linSubdivideHomotopy_zero_apply, zero_add, sub_zero]
  apply congrArg (fun z => a • z)
  rw [linCone_boundary_succ, linSubdivideHomotopy_cycle_zero, map_zero]
  simp

private lemma linSubdivideHomotopy_identity_succ {m : ℕ} :
    ∀ n : ℕ,
      (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) (n + 1)).comp
          (linSubdivideHomotopy (m := m) (n + 1)) +
        (linSubdivideHomotopy (m := m) n).comp
          (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) n) =
        linSubdivide (m := m) (n + 1) - LinearMap.id
  | 0 => linSubdivideHomotopy_identity_one (m := m)
  | n + 1 => by
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single, smul_eq_mul]]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, linSubdivideHomotopy_succ_single,
        linPartial_single]
      apply congrArg (fun z => a • z)
      rw [linCone_boundary_succ]
      have hs := LinearMap.congr_fun (linSubdivide_boundary (m := m) (n := n + 1))
        (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, linPartial_single] at hs
      have hih := LinearMap.congr_fun
        (linSubdivideHomotopy_identity_succ (m := m) n)
        (linBoundaryFun (n + 1) v)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hih
      have hsq := LinearMap.congr_fun
        (linBoundary_boundary (Y := stdSimplex ℝ (Fin (m + 1))) n)
        (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, linPartial_single] at hsq
      have hcycle : linPartial (Y := stdSimplex ℝ (Fin (m + 1))) (n + 1)
          (linSubdivide (m := m) (n + 2) (Finsupp.single v 1) -
            Finsupp.single v 1 -
            linSubdivideHomotopy (m := m) (n + 1) (linBoundaryFun (n + 1) v)) = 0 := by
        simp only [map_sub]
        rw [← hs]
        have hih' := hih
        rw [hsq, map_zero] at hih'
        rw [add_zero] at hih'
        rw [hih', ← linPartial_single]
        abel
      rw [hcycle, map_zero]
      simp only [sub_zero]
      abel

lemma linSubdivideHomotopy_id {m n : ℕ} :
    (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) (n + 1)).comp
        (linSubdivideHomotopy (m := m) (n + 1)) +
      (linSubdivideHomotopy (m := m) n).comp
        (linPartial (Y := stdSimplex ℝ (Fin (m + 1))) n) =
      linSubdivide (m := m) (n + 1) - LinearMap.id :=
  linSubdivideHomotopy_identity_succ (m := m) n


/-! ##  transport the subdivision homotopy identity -/

private lemma universalSubdivisionHomotopy_identity (n : ℕ) :
    chainBoundary (X := stdSimplex ℝ (Fin (n + 2))) (n + 1)
        (universalSubdivisionHomotopy (n + 1)) +
      linRealizeChain
        (linSubdivideHomotopy (m := n + 1) n
          (linBoundaryFun n (linStdVertices (n + 1)))) =
      universalSubdivision (n + 1) -
        Finsupp.single (ContinuousMap.id (stdSimplex ℝ (Fin (n + 2)))) 1 := by
  have hid := LinearMap.congr_fun
    (linSubdivideHomotopy_id (m := n + 1) (n := n))
    (Finsupp.single (linStdVertices (n + 1)) 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, linPartial_single] at hid
  have hreal := LinearMap.congr_fun
    (linRealizeChain_boundary (m := n + 1) (n := n + 1))
    (linSubdivideHomotopy (m := n + 1) (n + 1)
      (Finsupp.single (linStdVertices (n + 1)) 1))
  simp only [LinearMap.comp_apply] at hreal
  unfold universalSubdivisionHomotopy universalSubdivision
  rw [← hreal, ← map_add, hid, map_sub]
  simp only [linRealizeChain_single, linStdVertices_realize]



private lemma linSubdivideHomotopy_stdMap {m p : ℕ}
    (g : Fin (m + 1) → Fin (p + 1)) :
    ∀ n : ℕ,
      (linStdMap g (n + 1)).comp (linSubdivideHomotopy (m := m) n) =
        (linSubdivideHomotopy (m := p) n).comp (linStdMap g n)
  | 0 => by
      ext c v
      rfl
  | n + 1 => by
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single, smul_eq_mul]]
      simp only [LinearMap.comp_apply, map_smul, linSubdivideHomotopy_succ_single,
        linStdMap_single]
      apply congrArg (fun z => a • z)
      rw [linStdMap_cone, linBarycenter_stdMap]
      congr 1
      have hs := LinearMap.congr_fun (linSubdivide_stdMap g (n + 1))
        (Finsupp.single v 1)
      have ht := LinearMap.congr_fun (linSubdivideHomotopy_stdMap g n)
        (linBoundaryFun n v)
      simp only [LinearMap.comp_apply, linStdMap_single] at hs
      simp only [LinearMap.comp_apply] at ht
      simp only [map_sub, linStdMap_single]
      rw [hs, ht, linStdMap_boundaryFun]

private lemma universalSubdivisionHomotopy_face {n : ℕ} (i : Fin (n + 2)) :
    chainMap (n + 1) (face i) (universalSubdivisionHomotopy n) =
      linRealizeChain
        (linSubdivideHomotopy (m := n + 1) n
          (Finsupp.single (linFace i (linStdVertices (n + 1))) 1)) := by
  unfold universalSubdivisionHomotopy
  have hreal := LinearMap.congr_fun
    (linRealizeChain_stdMap_succAbove (n := n + 1) i)
    (linSubdivideHomotopy (m := n) n (Finsupp.single (linStdVertices n) 1))
  simp only [LinearMap.comp_apply] at hreal
  rw [← hreal]
  have hT := LinearMap.congr_fun
    (linSubdivideHomotopy_stdMap i.succAbove n)
    (Finsupp.single (linStdVertices n) 1)
  simp only [LinearMap.comp_apply, linStdMap_single] at hT
  rw [hT, linStdMap_stdVertices_succAbove]

lemma subdivideHomotopy_id {X : Type*} [TopologicalSpace X] (n : ℕ) :
    (chainBoundary (X := X) (n + 1)).comp (subdivideHomotopy (X := X) (n + 1)) +
      (subdivideHomotopy (X := X) n).comp (chainBoundary (X := X) n) =
      subdivide (X := X) (n + 1) - LinearMap.id  := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_smul]
  apply congrArg (fun z => a • z)
  rw [subdivideHomotopy_single, subdivideHomotopySimplex]
  have hcb := LinearMap.congr_fun
    (chainMap_boundary (X := stdSimplex ℝ (Fin (n + 2))) (n + 1) σ)
    (universalSubdivisionHomotopy (n + 1))
  simp only [LinearMap.comp_apply] at hcb
  rw [← hcb]
  rw [chainBoundary_single, simplexBoundary]
  rw [map_sum (subdivideHomotopy (X := X) n)]
  simp only [map_smul]
  have hface :
      (∑ i, (-1 : ℤ) ^ i.val • subdivideHomotopy (X := X) n
          (Finsupp.single (σ.comp (face i)) 1)) =
        chainMap (n + 1) σ (linRealizeChain
          (linSubdivideHomotopy n
            (linBoundaryFun n (linStdVertices (n + 1))))) := by
    rw [linBoundaryFun]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivideHomotopy_single, subdivideHomotopySimplex,
      chainMap_comp, LinearMap.comp_apply, universalSubdivisionHomotopy_face]
  rw [hface, ← map_add, universalSubdivisionHomotopy_identity n,
    map_sub, chainMap_single, ContinuousMap.comp_id, subdivide_single,
    subdivideSimplex]

lemma subdivide_preserves_cycles_succ {X : Type*} [TopologicalSpace X]
    (n : ℕ) (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c = 0) :
    chainBoundary (X := X) n (subdivide (X := X) (n + 1) c) = 0 := by
  have h := LinearMap.congr_fun (subdivide_boundary (X := X) n) c
  simp only [LinearMap.comp_apply] at h
  rw [← h, hc, map_zero]

lemma subdivide_cycle_difference_mem_boundaries_succ
    {X : Type*} [TopologicalSpace X] (n : ℕ) (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c = 0) :
    subdivide (X := X) (n + 1) c - c ∈ boundaries (X := X) (n + 1) := by
  refine ⟨subdivideHomotopy (X := X) (n + 1) c, ?_⟩
  have h := LinearMap.congr_fun (subdivideHomotopy_id (X := X) n) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at h
  rw [hc, map_zero, add_zero] at h
  exact h


lemma iterateSubdivide_preserves_cycles_succ {X : Type*} [TopologicalSpace X]
    (m n : ℕ) (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c = 0) :
    chainBoundary (X := X) n (iterateSubdivide (X := X) (n + 1) m c) = 0 := by
  induction m with
  | zero => simpa [iterateSubdivide_zero] using hc
  | succ m ih =>
      rw [iterateSubdivide_succ_apply]
      exact subdivide_preserves_cycles_succ n _ ih

lemma iterateSubdivide_cycle_difference_mem_boundaries_succ
    {X : Type*} [TopologicalSpace X] (m n : ℕ) (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c = 0) :
    iterateSubdivide (X := X) (n + 1) m c - c ∈ boundaries (X := X) (n + 1) := by
  induction m with
  | zero =>
      simp [iterateSubdivide_zero]
  | succ m ih =>
      rw [iterateSubdivide_succ_apply]
      have hcyc := iterateSubdivide_preserves_cycles_succ (X := X) m n c hc
      have hstep := subdivide_cycle_difference_mem_boundaries_succ
        (X := X) n (iterateSubdivide (X := X) (n + 1) m c) hcyc
      have hsum :
          (subdivide (X := X) (n + 1) (iterateSubdivide (X := X) (n + 1) m c) -
              iterateSubdivide (X := X) (n + 1) m c) +
            (iterateSubdivide (X := X) (n + 1) m c - c) ∈
              boundaries (X := X) (n + 1) :=
        (boundaries (X := X) (n + 1)).add_mem hstep ih
      convert hsum using 1 <;> abel


/-! ##  §3 universal metric bookkeeping

These facts deliberately stop short of pretending that an arbitrary singular simplex is
Lipschitz.  The mesh estimate belongs to the affine *domain* subdivision; uniform
continuity of each singular simplex is applied only afterwards.
-/

noncomputable def DomainSubsetDiam {n : ℕ} (s : Set (stdSimplex ℝ (Fin (n + 1)))) : ℝ :=
  Metric.diam s

lemma domainSubsetDiam_mono {n : ℕ}
    {s t : Set (stdSimplex ℝ (Fin (n + 1)))} (hst : s ⊆ t) :
    DomainSubsetDiam s ≤ DomainSubsetDiam t := by
  unfold DomainSubsetDiam
  exact Metric.diam_mono hst (isCompact_univ.isBounded.subset (Set.subset_univ _))

lemma stdSimplex_range_isBounded {n : ℕ}
    (f : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1))) :
    Bornology.IsBounded (Set.range f) := by
  exact (isCompact_univ.isBounded).subset (Set.subset_univ _)

/-!
Auxiliary estimate (§3 metric/flag lane): if the next proof of the affine child-mesh bound
stalls, extend `Scratch/WitnessDump.lean` over ℚ as follows.  For n = 2,3,4, enumerate
EVERY complete flag S₀ ⊋ S₁ ⊋ ... ⊋ Sₙ of nonempty vertex subsets generated by
`linSubdivide`.  For each pair i<j, print the exact squared distance between bary(Sᵢ) and
bary(Sⱼ), together with |Sᵢ|, |Sⱼ|, and |Sᵢ \ Sⱼ|.  We already know consecutive flags
remove exactly one vertex; this dump should expose which non-consecutive pair maximizes
child diameter and the elementary rational inequality needed for the loose n/(n+1)
bound.  The formal real proof should then use that inequality, not a numerical maximum.
-/


/-! ##  stable quantitative constants for §3

The hard geometric estimate will eventually show that every affine child of an
`n`-simplex has mesh at most `n/(n+1)` times the parent mesh.  These arithmetic
lemmas isolate the only scalar facts needed by the later iteration argument.
-/

noncomputable def barycentricContractionFactor (n : ℕ) : ℝ :=
  (n : ℝ) / (n + 1 : ℝ)

lemma barycentricContractionFactor_nonneg (n : ℕ) :
    0 ≤ barycentricContractionFactor n := by
  unfold barycentricContractionFactor
  positivity

lemma barycentricContractionFactor_lt_one (n : ℕ) :
    barycentricContractionFactor n < 1 := by
  unfold barycentricContractionFactor
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [div_lt_one h]
  norm_num

lemma barycentricContractionFactor_le_one (n : ℕ) :
    barycentricContractionFactor n ≤ 1 :=
  le_of_lt (barycentricContractionFactor_lt_one n)

lemma barycentricContractionFactor_zero :
    barycentricContractionFactor 0 = 0 := by
  norm_num [barycentricContractionFactor]

lemma barycentricContractionFactor_succ_pos (n : ℕ) :
    0 < barycentricContractionFactor (n + 1) := by
  unfold barycentricContractionFactor
  positivity

/-!
Auxiliary estimate (§3 affine-mesh lane): the exhaustive flag sweep now says the maximum
pair in every child is the whole-simplex barycenter versus one original vertex.  If the
formal estimate stalls on the barycenter identity, instantiate the standard simplex over
ℚ and dump the exact coordinate vector of
  bary(all vertices) - e_i
for n = 1,2,3,4, together with the scalar coefficients of `e_i` and every `e_j, j≠i`.
The desired symbolic pattern is `-n/(n+1)` at coordinate i and `1/(n+1)` elsewhere.
Do not search all child pairs again; that combinatorial question is already resolved.
-/


/-! ##  §3 closed-form scalar bookkeeping

The explicit rational sweep has completely determined the extremal affine pattern.
These lemmas isolate identities that the eventual barycenter-distance proof can rewrite
to without mixing finite-sum algebra with the topological small-simplex argument.
-/

lemma barycentric_denominator_pos (n : ℕ) : (0 : ℝ) < n + 1 := by
  positivity

lemma barycentric_denominator_ne_zero (n : ℕ) : (n + 1 : ℝ) ≠ 0 := by
  positivity

lemma barycentric_vertex_coeff_identity (n : ℕ) :
    (1 : ℝ) / (n + 1) - 1 = -((n : ℝ) / (n + 1)) := by
  field_simp [barycentric_denominator_ne_zero n]
  try ring

lemma barycentric_other_coeff_identity (n : ℕ) :
    (1 : ℝ) / (n + 1) - 0 = 1 / (n + 1) := by
  ring

lemma barycentric_coeff_sum_zero (n : ℕ) :
    -((n : ℝ) / (n + 1)) + (n : ℝ) * (1 / (n + 1)) = 0 := by
  field_simp [barycentric_denominator_ne_zero n]
  try ring

lemma barycentric_coeff_sq_sum (n : ℕ) :
    ((n : ℝ) / (n + 1)) ^ 2 + (n : ℝ) * (1 / (n + 1)) ^ 2 =
      (n : ℝ) / (n + 1) := by
  field_simp [barycentric_denominator_ne_zero n]
  try ring

/-!
The remaining §3 hard lemma should *not* assert a Lipschitz estimate for a singular
simplex.  Prove the affine-domain child mesh estimate first, then use uniform continuity
of the continuous singular simplex on compact `stdSimplex`.  The witness search is
finished: the coordinate pattern is exactly `-n/(n+1)` at the distinguished vertex and
`1/(n+1)` elsewhere, and the extremal child pair is whole-face barycenter versus an
original vertex.
-/


/-! ##  §3 contraction-factor arithmetic -/

noncomputable def barycentricContraction (n : ℕ) : ℝ :=
  (n : ℝ) / (n + 1)

lemma barycentricContraction_nonneg (n : ℕ) :
    0 ≤ barycentricContraction n := by
  unfold barycentricContraction
  positivity

lemma barycentricContraction_lt_one (n : ℕ) :
    barycentricContraction n < 1 := by
  unfold barycentricContraction
  have hden : (0 : ℝ) < n + 1 := barycentric_denominator_pos n
  have hn : (n : ℝ) < n + 1 := by
    norm_num
  exact (div_lt_one hden).2 hn

lemma barycentricContraction_mem_Ico (n : ℕ) :
    barycentricContraction n ∈ Set.Ico (0 : ℝ) 1 := by
  exact ⟨barycentricContraction_nonneg n, barycentricContraction_lt_one n⟩

/-!
The remaining geometric lemma should identify every affine child of the universal
subdivision with a complete flag of faces and prove its diameter is bounded by
`barycentricContraction n` times the parent diameter.  The finite witness computation work has
already reduced the extremal calculation to whole-simplex barycenter versus one original
vertex, whose coordinate coefficients are captured by the scalar identities immediately
above.
-/


/-! ##  §3 contraction arithmetic for iteration -/

lemma barycentricContraction_sq_le (n : ℕ) :
    barycentricContraction n ^ 2 ≤ barycentricContraction n := by
  have h0 := barycentricContraction_nonneg n
  have h1 : barycentricContraction n ≤ 1 :=
    le_of_lt (barycentricContraction_lt_one n)
  nlinarith

lemma barycentricContraction_pow_nonneg (n m : ℕ) :
    0 ≤ barycentricContraction n ^ m := by
  exact pow_nonneg (barycentricContraction_nonneg n) m

lemma barycentricContraction_pow_antitone (n m : ℕ) :
    barycentricContraction n ^ (m + 1) ≤ barycentricContraction n ^ m := by
  have h0 := barycentricContraction_nonneg n
  have h1 : barycentricContraction n ≤ 1 :=
    le_of_lt (barycentricContraction_lt_one n)
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h0 m) h1

lemma barycentricContraction_succ_formula (n : ℕ) :
    barycentricContraction (n + 1) =
      (n + 1 : ℝ) / (n + 2) := by
  unfold barycentricContraction
  push_cast
  ring

/-!
The affine mesh target remains the next geometric lemma.  The witness work has removed
all finite search: a child is a complete flag and its extremal pair is the full-simplex
barycenter and one original vertex.  The proof should therefore reduce the norm/distance
calculation to `barycentric_coeff_sq_sum` and then compare with the parent vertex diameter.
-/


/-! ##  §3 contraction arithmetic in closed form -/

lemma one_sub_barycentricContraction (n : ℕ) :
    1 - barycentricContraction n = 1 / (n + 1 : ℝ) := by
  unfold barycentricContraction
  field_simp [barycentric_denominator_ne_zero n]
  ring

lemma barycentricContraction_pos {n : ℕ} (hn : 0 < n) :
    0 < barycentricContraction n := by
  unfold barycentricContraction
  positivity

lemma barycentricContraction_pow_succ (n m : ℕ) :
    barycentricContraction n ^ (m + 1) =
      barycentricContraction n ^ m * barycentricContraction n := by
  exact pow_succ _ _

/-!
The affine child-mesh theorem itself is intentionally the only missing statement in this
lane.  Its finite combinatorics are no longer unknown: every child is a complete flag and
the extremal pair is whole-simplex barycenter versus one vertex.  The next proof should
connect that flag description to `Metric.diam` without introducing any Lipschitz claim
for the singular simplex.
-/


/-! ##  §3 affine extremal coefficient package -/

lemma barycentric_extremal_sq_eq_contraction (n : ℕ) :
    ((n : ℝ) / (n + 1)) ^ 2 +
        (n : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 = barycentricContraction n := by
  rw [barycentric_coeff_sq_sum]
  rfl

lemma barycentric_extremal_sq_lt_one {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / (n + 1)) ^ 2 +
        (n : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 < 1 := by
  rw [barycentric_extremal_sq_eq_contraction]
  exact barycentricContraction_lt_one n

/-!
The remaining mesh theorem now has no unknown scalar algebra.  The next mathematical connection is to relate
an actual generator in `linSubdivide n (Finsupp.single (linStdVertices n) 1)` to its
complete-flag vertices and then bound every pair by the extremal whole-barycenter/vertex
pair.  Do not state a metric contraction for an arbitrary singular simplex here; uniform
continuity is the later transport step.
-/


/-! ##  §3 affine mesh target interface -/

lemma barycentricContraction_le_one (n : ℕ) :
    barycentricContraction n ≤ 1 :=
  le_of_lt (barycentricContraction_lt_one n)

lemma barycentricContraction_pow_le_one (n m : ℕ) :
    barycentricContraction n ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      have h0 := barycentricContraction_pow_nonneg n m
      have h1 := barycentricContraction_le_one n
      nlinarith

lemma barycentricContraction_pow_mul_le (n m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    barycentricContraction n ^ m * r ≤ r := by
  have hp := barycentricContraction_pow_le_one n m
  nlinarith [barycentricContraction_pow_nonneg n m]

/-!
The actual child-mesh theorem should be stated on the **affine standard-domain child**,
not on an arbitrary singular simplex.  The scalar end is finished; the missing formal
bridge is only the flag-support theorem identifying every child vertex with a face
barycenter.  Once that theorem is in hand, `barycentric_extremal_sq_eq_contraction`
provides the extremal squared-distance calculation directly.
-/


/-! ##  §3 standard barycenter coordinates -/

/-- Coordinate formula for the barycenter of the standard vertex simplex.  This is the
first concrete bridge from the abstract `linBarycenter` recursion to the coefficient
calculation already proved for the mesh constant. -/
lemma linBarycenter_stdVertices_apply (n : ℕ) (j : Fin (n + 1)) :
    linBarycenter (linStdVertices n) j = (1 : ℝ) / (n + 1) := by
  rw [linBarycenter_apply]
  simp only [linStdVertices, stdSimplex.vertex_coe, ← Finset.mul_sum]
  rw [Fintype.sum_pi_single]
  ring

lemma linBarycenter_stdVertices_vertex_coord (n : ℕ) (i j : Fin (n + 1)) :
    linBarycenter (linStdVertices n) j - (stdSimplex.vertex i :
        stdSimplex ℝ (Fin (n + 1))) j =
      if i = j then -barycentricContraction n else (1 : ℝ) / (n + 1) := by
  rw [linBarycenter_stdVertices_apply]
  by_cases hij : i = j
  · subst j
    simp only [if_true, eq_self_iff_true, stdSimplex.vertex_coe,
      Pi.single_eq_same]
    exact barycentric_vertex_coeff_identity n
  · simp [hij, barycentricContraction]

/-!
The next §3 theorem should package the recursion-generated child as a complete flag of
faces.  Once each child vertex is rewritten to a face barycenter, the coordinate lemma
above plus `barycentric_extremal_sq_eq_contraction` supplies the extremal estimate.
No singular-simplex Lipschitz assumption is introduced here.
-/


/-! ## §3 face-barycenter support vocabulary -/

/-- A point is the barycenter of a nonempty ordered face of the linear simplex `v` if it
is obtained by restricting `v` along an injective finite vertex map and taking the
resulting barycenter.  This is the support predicate used by the complete-flag mesh
proof, avoiding any dependence on a particular `Finset` enumeration. -/
def IsLinFaceBarycenter {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∃ k : ℕ, ∃ f : Fin (k + 1) → Fin (n + 1), Function.Injective f ∧
    b = linBarycenter (fun i => v (f i))

/-- The barycenter of the whole simplex is, tautologically, a face barycenter. -/
lemma isLinFaceBarycenter_barycenter {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    IsLinFaceBarycenter v (linBarycenter v) := by
  refine ⟨n, fun i => i, ?_, ?_⟩
  · intro i j h
    exact h
  · rfl

/-!
The inductive child-support theorem can now state its geometric content without choosing
an encoding of finite subsets: every vertex occurring in a subdivision child satisfies
`IsLinFaceBarycenter (linStdVertices (n+1))`, and along each child these witnesses can be
chosen with strictly nested images.  The finite witness computation has already confirmed that the
image cardinalities are exactly `n+2, n+1, ..., 1`.
-/


/-! ##  support induction primitives for subdivision flags -/

/-- Every vertex of a linear simplex is a face barycenter of a fixed ambient simplex. -/
def AllVerticesFaceBarycenters {m n k : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))) : Prop :=
  ∀ i, IsLinFaceBarycenter base (child i)

lemma allVerticesFaceBarycenters_vertex {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (h : AllVerticesFaceBarycenters base child) (i : Fin (k + 1)) :
    IsLinFaceBarycenter base (child i) := h i

/-- Coning preserves all previously established face-barycenter vertices and adds the
apex as the new zeroth vertex.  This is the local induction step used by `linSubdivide`.
-/
lemma allVerticesFaceBarycenters_cone {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (hb : IsLinFaceBarycenter base b)
    (hc : AllVerticesFaceBarycenters base child) :
    AllVerticesFaceBarycenters base (linConeSimplex b child) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [linConeSimplex] using hb
  · simpa [linConeSimplex] using hc j

/-- Restricting a child simplex to a face cannot introduce a new vertex, hence preserves
its face-barycenter support property. -/
lemma allVerticesFaceBarycenters_face {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {child : LinSimplex (k + 1) (stdSimplex ℝ (Fin (m + 1)))}
    (hc : AllVerticesFaceBarycenters base child) (i : Fin (k + 2)) :
    AllVerticesFaceBarycenters base (linFace i child) := by
  intro j
  exact hc (i.succAbove j)

/-!
The remaining §3 bridge is now sharply localized: prove that every simplex generator in
`linSubdivide n (single (linStdVertices (n+1)) 1)` satisfies
`AllVerticesFaceBarycenters (linStdVertices (n+1))`.  The cone and face preservation
steps above are the structural induction rules; the only nontrivial induction datum is
showing each newly introduced `linBarycenter` is the barycenter of the next larger face
in the nested flag.
-/


/-! ##  chain-level support packaging for subdivision -/

/-- Every simplex occurring with nonzero coefficient in a linear chain has only
face-barycenter vertices relative to `base`.  Packaging the pointwise predicate at the
chain level is the induction interface for `linSubdivide`. -/
def ChainAllVerticesFaceBarycenters {m n k : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (c : LinChain k (stdSimplex ℝ (Fin (m + 1)))) : Prop :=
  ∀ child, child ∈ c.support → AllVerticesFaceBarycenters base child

lemma chainAllVerticesFaceBarycenters_zero {m n k : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    ChainAllVerticesFaceBarycenters base
      (0 : LinChain k (stdSimplex ℝ (Fin (m + 1)))) := by
  intro child h
  simpa using h

lemma chainAllVerticesFaceBarycenters_single {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (hchild : AllVerticesFaceBarycenters base child) :
    ChainAllVerticesFaceBarycenters base (Finsupp.single child 1) := by
  intro v hv
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hv
  by_cases hvc : v = child
  · simpa [hvc] using hchild
  · simp [hvc] at hv
    exact absurd hv.symm hvc

/-- The cone over a single supported generator has supported vertices. -/
lemma chainAllVerticesFaceBarycenters_cone_single {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (hb : IsLinFaceBarycenter base b)
    (hc : AllVerticesFaceBarycenters base child) :
    ChainAllVerticesFaceBarycenters base
      (linCone b k (Finsupp.single child 1)) := by
  rw [linCone_single]
  exact chainAllVerticesFaceBarycenters_single
    (allVerticesFaceBarycenters_cone hb hc)

/-- The chain-support predicate is closed under addition. -/
lemma chainAllVerticesFaceBarycenters_add {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {c d : LinChain k (stdSimplex ℝ (Fin (m + 1)))}
    (hc : ChainAllVerticesFaceBarycenters base c)
    (hd : ChainAllVerticesFaceBarycenters base d) :
    ChainAllVerticesFaceBarycenters base (c + d) := by
  intro child hchild
  by_cases hcc : child ∈ c.support
  · exact hc child hcc
  · by_cases hdd : child ∈ d.support
    · exact hd child hdd
    · rw [Finsupp.mem_support_iff] at hchild hcc hdd
      push_neg at hcc hdd
      simp [hcc, hdd] at hchild

/-- Integer scaling does not introduce a new simplex generator. -/
lemma chainAllVerticesFaceBarycenters_smul {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {c : LinChain k (stdSimplex ℝ (Fin (m + 1)))}
    (hc : ChainAllVerticesFaceBarycenters base c) (a : ℤ) :
    ChainAllVerticesFaceBarycenters base (a • c) := by
  intro child hchild
  by_cases hcc : child ∈ c.support
  · exact hc child hcc
  · rw [Finsupp.mem_support_iff] at hchild hcc
    push_neg at hcc
    simp [hcc] at hchild

/-!
The next §3 proof is the induction on `linSubdivide`: boundary generators are faces of the
parent, hence retain face-barycenter support; the recursive subdivision has the property;
and `chainAllVerticesFaceBarycenters_cone_single` handles each coned generator.  The
additive/scalar closure lemmas above let the proof expand the finite boundary/subdivision
sums without depending on a fragile `Finsupp.lmapDomain` support API.
-/


/-! ##  face-barycenter transport through subdivision -/

/-- A face barycenter of a codimension-one face is also a face barycenter of the
ambient simplex.  The witness injection is obtained by composing with `succAbove`. -/
lemma isLinFaceBarycenter_of_face {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2)) {b : stdSimplex ℝ (Fin (m + 1))}
    (hb : IsLinFaceBarycenter (linFace i v) b) :
    IsLinFaceBarycenter v b := by
  rcases hb with ⟨k, f, hf, rfl⟩
  refine ⟨k, fun j => i.succAbove (f j), ?_, ?_⟩
  · exact Fin.succAbove_right_injective.comp hf
  · rfl

/-- In particular, the barycenter of every codimension-one face is a face barycenter
of the ambient simplex. -/
lemma isLinFaceBarycenter_face_barycenter {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2)) :
    IsLinFaceBarycenter v (linBarycenter (linFace i v)) := by
  exact isLinFaceBarycenter_of_face v i
    (isLinFaceBarycenter_barycenter (linFace i v))

/-- Transport the all-vertices support predicate from a codimension-one face back to
its ambient simplex. -/
lemma allVerticesFaceBarycenters_of_face {m n k : ℕ}
    {v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (i : Fin (n + 2))
    (h : AllVerticesFaceBarycenters (linFace i v) child) :
    AllVerticesFaceBarycenters v child := by
  intro j
  exact isLinFaceBarycenter_of_face v i (h j)

/-- SingularChain-level version of `allVerticesFaceBarycenters_of_face`. -/
lemma chainAllVerticesFaceBarycenters_of_face {m n k : ℕ}
    {v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))}
    {c : LinChain k (stdSimplex ℝ (Fin (m + 1)))}
    (i : Fin (n + 2))
    (h : ChainAllVerticesFaceBarycenters (linFace i v) c) :
    ChainAllVerticesFaceBarycenters v c := by
  intro child hchild
  exact allVerticesFaceBarycenters_of_face i (h child hchild)

/-!
The remaining induction theorem is now reduced to one recurrence: expand
`linBoundaryFun n v` into its signed face generators, apply the induction hypothesis to
each `linFace i v`, transport those support witnesses back to `v` with
`chainAllVerticesFaceBarycenters_of_face`, sum them, then cone from
`linBarycenter v`.  No new geometric witness is required for this step.
-/


/-! ##  support induction over finite subdivision sums -/

/-- Finite sums preserve the chain-level face-barycenter support predicate. -/
lemma chainAllVerticesFaceBarycenters_finset_sum {ι : Type*} [DecidableEq ι]
    {m n k : ℕ} {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    (s : Finset ι) (f : ι → LinChain k (stdSimplex ℝ (Fin (m + 1))))
    (hf : ∀ i ∈ s, ChainAllVerticesFaceBarycenters base (f i)) :
    ChainAllVerticesFaceBarycenters base (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using chainAllVerticesFaceBarycenters_zero (base := base) (k := k)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact chainAllVerticesFaceBarycenters_add (hf a (by simp))
        (ih (fun i hi => hf i (by simp [hi])))

/-- Every vertex of a linear simplex is trivially the barycenter of its own
singleton (zero-dimensional) face. -/
lemma isLinFaceBarycenter_self_vertex {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) (j : Fin (n + 1)) :
    IsLinFaceBarycenter v (v j) := by
  refine ⟨0, fun _ => j, fun a b _ => Fin.ext (by omega), ?_⟩
  ext j'
  simp [linBarycenter]

/-- Each signed face generator in the linear boundary has face-barycenter vertices
relative to the ambient simplex. -/
lemma chainAllVerticesFaceBarycenters_boundary_term {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) (i : Fin (n + 2)) :
    ChainAllVerticesFaceBarycenters v
      (((-1 : ℤ) ^ i.val) • Finsupp.single (linFace i v) 1) := by
  apply chainAllVerticesFaceBarycenters_smul
  exact chainAllVerticesFaceBarycenters_single
    (fun j => isLinFaceBarycenter_of_face v i
      (isLinFaceBarycenter_self_vertex (linFace i v) j))

/-- The whole linear boundary of a simplex has only face-barycenter vertices of the
ambient simplex.  This is the boundary half of the subdivision-support induction. -/
lemma chainAllVerticesFaceBarycenters_boundary {m n : ℕ}
    (v : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1)))) :
    ChainAllVerticesFaceBarycenters v (linBoundaryFun n v) := by
  classical
  unfold linBoundaryFun
  exact chainAllVerticesFaceBarycenters_finset_sum Finset.univ
    (fun i : Fin (n + 2) => ((-1 : ℤ) ^ i.val) • Finsupp.single (linFace i v) 1)
    (by
      intro i hi
      exact chainAllVerticesFaceBarycenters_boundary_term v i)

/-!
The remaining support induction now has only one algebraic bridge left: `linCone` on an
arbitrary supported chain must preserve support when its apex is a face barycenter.
Once that lemma is available, `linSubdivide_succ_single` and the preceding boundary
lemma close the recursion directly.
-/


/-! ##  arbitrary cone support and subdivision recursion -/

/-- Coning an arbitrary supported linear chain from a face-barycenter apex preserves
face-barycenter support.  This is the last algebraic closure rule needed by the recursive
`linSubdivide` support proof. -/
lemma chainAllVerticesFaceBarycenters_cone {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    {c : LinChain k (stdSimplex ℝ (Fin (m + 1)))}
    (hb : IsLinFaceBarycenter base b)
    (hc : ChainAllVerticesFaceBarycenters base c) :
    ChainAllVerticesFaceBarycenters base (linCone b k c)  := by
  classical
  induction c using Finsupp.induction with
  | zero =>
      simp only [map_zero]
      exact chainAllVerticesFaceBarycenters_zero base
  | @single_add child coeff rest hnotmem hcoeff ih =>
      have hsingle : Finsupp.single child coeff =
          coeff • Finsupp.single child (1 : ℤ) := by
        simp [Finsupp.smul_single']
      rw [hsingle, map_add, map_smul, linCone_single]
      apply chainAllVerticesFaceBarycenters_add
      · apply chainAllVerticesFaceBarycenters_smul
        exact chainAllVerticesFaceBarycenters_single
          (allVerticesFaceBarycenters_cone hb (hc child (by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply,
              Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp hnotmem, add_zero]
            exact hcoeff)))
      · exact ih (by
          intro v hv
          exact hc v (by
            have hvne : v ≠ child := by
              intro heq
              subst heq
              exact hnotmem hv
            rw [Finsupp.mem_support_iff, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hvne, zero_add]
            exact Finsupp.mem_support_iff.mp hv))

lemma linSubdivide_single_allVerticesFaceBarycenters {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    ChainAllVerticesFaceBarycenters v
      (linSubdivide (m := m) n (Finsupp.single v 1)) := by
  induction n with
  | zero =>
      rw [linSubdivide_zero_apply]
      exact chainAllVerticesFaceBarycenters_single
        (fun j => isLinFaceBarycenter_self_vertex v j)
  | succ n ih =>
      rw [linSubdivide_succ_single]
      apply chainAllVerticesFaceBarycenters_cone
      · exact isLinFaceBarycenter_barycenter v
      · -- The recursive boundary pieces are subdivisions of codimension-one faces.
        -- Transport their face-barycenter witnesses back to the ambient simplex.
        unfold linBoundaryFun
        simp only [map_sum, map_smul]
        apply chainAllVerticesFaceBarycenters_finset_sum Finset.univ
          (fun i : Fin (n + 2) =>
            (-1 : ℤ) ^ i.val •
              linSubdivide (m := m) n (Finsupp.single (linFace i v) 1))
        intro i hi
        apply chainAllVerticesFaceBarycenters_smul
        exact chainAllVerticesFaceBarycenters_of_face i (ih (linFace i v))



/-- Every generator occurring in the subdivision of the standard simplex has only
face-barycenter vertices. This is the support theorem needed for the mesh bound. -/
lemma universalSubdivision_allVerticesFaceBarycenters (n : ℕ) :
    ChainAllVerticesFaceBarycenters (linStdVertices n)
      (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1)) :=
  linSubdivide_single_allVerticesFaceBarycenters (linStdVertices n)


/-! #### §3: realization transport for subdivision support -/

/-- Affine realization sends a standard-domain vertex to the corresponding vertex of
its linear simplex.  This is the basic bridge from the pre-realization support theorem
to the realized singular simplices appearing in `universalSubdivision`. -/
lemma linRealizePoint_vertex {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 1)) :
    linRealizePoint v (stdSimplex.vertex i) = v i := by
  ext j
  change (∑ x : Fin (n + 1),
    (stdSimplex.vertex i : stdSimplex ℝ (Fin (n + 1))) x * v x j) = v i j
  classical
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

@[simp] lemma linRealize_vertex {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 1)) :
    linRealize v (stdSimplex.vertex i) = v i := by
  exact linRealizePoint_vertex v i

/-- Every vertex of a realized child whose linear vertices are face barycenters is
itself a face barycenter of the fixed ambient linear simplex.  This packages the exact
transport needed before converting the flag-support theorem into a metric mesh bound. -/
lemma linRealize_vertex_isFaceBarycenter {m n k : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {child : LinSimplex k (stdSimplex ℝ (Fin (m + 1)))}
    (h : AllVerticesFaceBarycenters base child) (i : Fin (k + 1)) :
    IsLinFaceBarycenter base (linRealize child (stdSimplex.vertex i)) := by
  rw [linRealize_vertex]
  exact h i

/-!
The remaining mesh estimate is now entirely metric: each generator of the pre-realized
subdivision has face-barycenter vertices, and `linRealize_vertex_isFaceBarycenter`
identifies the actual vertices of its realized singular simplex with those same points.
The next step is to bound pairwise distances between the nested face barycenters by
`barycentricContraction`.
-/

/-! #### §3: support information on realized subdivision generators -/

/-- Every vertex of every *linear* child occurring in the universal subdivision,
when realized as a point of the standard simplex, is a face barycenter of the original
standard simplex.  This is the generatorwise realized form of the support induction. -/
lemma universalSubdivision_linear_child_vertex_isFaceBarycenter (n : ℕ)
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈
      (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1)).support)
    (i : Fin (n + 1)) :
    IsLinFaceBarycenter (linStdVertices n)
      (linRealize child (stdSimplex.vertex i)) := by
  apply linRealize_vertex_isFaceBarycenter
  exact linSubdivide_single_allVerticesFaceBarycenters (linStdVertices n) child hchild

/-- The same generatorwise statement before realization.  Kept as a named bridge for
metric arguments that want to choose the face-barycenter witness first and only then
rewrite the realized vertex. -/
lemma universalSubdivision_linear_child_vertex_isFaceBarycenter_raw (n : ℕ)
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈
      (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1)).support)
    (i : Fin (n + 1)) :
    IsLinFaceBarycenter (linStdVertices n) (child i) := by
  exact (linSubdivide_single_allVerticesFaceBarycenters (linStdVertices n) child hchild) i

/-!
The remaining §3 estimate is now a metric statement about two witnesses of
`IsLinFaceBarycenter (linStdVertices n)` lying in the same subdivision child.  The
support/realization bookkeeping is no longer part of that proof.
-/


/-! ### §3: nested-face data, the missing mathematical bridge for the mesh estimate -/

/-- A concrete witness that `b` is the barycenter of a face of `base`. -/
structure LinFaceBarycenterData {m n : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (m + 1))) where
  k : ℕ
  f : Fin (k + 1) → Fin (n + 1)
  inj : Function.Injective f
  eq_barycenter : b = linBarycenter (fun i => base (f i))

lemma isLinFaceBarycenter_iff_nonempty_data {m n : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (m + 1))) :
    IsLinFaceBarycenter base b ↔ Nonempty (LinFaceBarycenterData base b) := by
  constructor
  · rintro ⟨k, f, hf, hb⟩
    exact ⟨⟨k, f, hf, hb⟩⟩
  · rintro ⟨d⟩
    exact ⟨d.k, d.f, d.inj, d.eq_barycenter⟩

/-- Inclusion of one face-barycenter witness into another. -/
def LinFaceBarycenterData.LE {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b c : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData base b) (dc : LinFaceBarycenterData base c) : Prop :=
  ∀ i, ∃ j, db.f i = dc.f j

lemma linFaceBarycenterData_le_refl {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData base b) : db.LE db := by
  intro i
  exact ⟨i, rfl⟩

/-- The complete-flag property actually needed for contraction: not merely that every
child vertex is some face barycenter, but that the chosen face supports are pairwise
nested. -/
def ChildVerticesFormFaceFlag {m n : ℕ}
    (base child : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) : Prop :=
  ∃ data : ∀ i : Fin (n + 1), LinFaceBarycenterData base (child i),
    ∀ i j : Fin (n + 1), (data i).LE (data j) ∨ (data j).LE (data i)

lemma childFaceFlag_allVertices {m n : ℕ}
    {base child : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    (h : ChildVerticesFormFaceFlag base child) :
    AllVerticesFaceBarycenters base child := by
  rcases h with ⟨data, _⟩
  intro i
  exact (isLinFaceBarycenter_iff_nonempty_data base (child i)).2 ⟨data i⟩


/-- Transport explicit face-barycenter data through a simplicial face inclusion. -/
noncomputable def linFaceBarycenterData_of_face {m n : ℕ}
    (base : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2)) {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData (linFace i base) b) :
    LinFaceBarycenterData base b where
  k := d.k
  f := fun j => i.succAbove (d.f j)
  inj := Fin.succAbove_right_injective.comp d.inj
  eq_barycenter := d.eq_barycenter.trans rfl

lemma linFaceBarycenterData_of_face_le {m n : ℕ}
    (base : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2))
    {b c : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData (linFace i base) b)
    (dc : LinFaceBarycenterData (linFace i base) c)
    (h : db.LE dc) :
    (linFaceBarycenterData_of_face base i db).LE
      (linFaceBarycenterData_of_face base i dc) := by
  intro a
  rcases h a with ⟨j, hj⟩
  exact ⟨j, congrArg i.succAbove hj⟩

/-- Explicit data for the barycenter of the whole simplex. -/
noncomputable def linFaceBarycenterData_whole {m n : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    LinFaceBarycenterData base (linBarycenter base) where
  k := n
  f := id
  inj := Function.injective_id
  eq_barycenter := by rfl

lemma linFaceBarycenterData_le_whole {m n : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) :
    d.LE (linFaceBarycenterData_whole base) := by
  intro a
  exact ⟨d.f a, rfl⟩

/-- Coning a flagged child of one boundary face by the barycenter of the parent
produces a flagged child of the parent.  This is the mathematical content of the
successor case of the subdivision-support induction; support extraction from the
finite sum is a separate Finsupp bookkeeping step. -/
lemma childFaceFlag_cone_of_face {m n : ℕ}
    (base : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (i : Fin (n + 2))
    (tail : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (hflag : ChildVerticesFormFaceFlag (linFace i base) tail) :
    ChildVerticesFormFaceFlag base (linConeSimplex (linBarycenter base) tail) := by
  classical
  rcases hflag with ⟨data, hnest⟩
  let whole := linFaceBarycenterData_whole base
  let lifted : ∀ j : Fin (n + 1),
      LinFaceBarycenterData base (tail j) :=
    fun j => linFaceBarycenterData_of_face base i (data j)
  refine ⟨Fin.cases whole lifted, ?_⟩
  intro a b
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · exact Or.inl (linFaceBarycenterData_le_refl whole)
  · exact Or.inr (linFaceBarycenterData_le_whole base (lifted b'))
  · exact Or.inl (linFaceBarycenterData_le_whole base (lifted a'))
  · rcases hnest a' b' with hab | hba
    · exact Or.inl (linFaceBarycenterData_of_face_le base i (data a') (data b') hab)
    · exact Or.inr (linFaceBarycenterData_of_face_le base i (data b') (data a') hba)


/-- Support extraction for the cone operator.  Since `linConeSimplex b` is injective,
a nonzero coned coefficient comes from a unique tail simplex. -/
lemma linConeSimplex_injective {Y : Type*} {n : ℕ} (b : Y) :
    Function.Injective (linConeSimplex (n := n) b) := by
  intro u v h
  funext k
  exact congrFun h k.succ

/-- Support extraction for the cone operator. Since `linConeSimplex b` is injective,
a nonzero coned coefficient comes from a unique tail simplex. -/
lemma linCone_support_exists {Y : Type*} {n : ℕ} (b : Y)
    (c : LinChain n Y) (child : LinSimplex (n + 1) Y)
    (hchild : child ∈ (linCone b n c).support) :
    ∃ tail : LinSimplex n Y, tail ∈ c.support ∧ child = linConeSimplex b tail := by
  classical
  have hne : linCone b n c child ≠ 0 := Finsupp.mem_support_iff.mp hchild
  unfold linCone at hne
  rw [Finsupp.lmapDomain_apply] at hne
  by_contra h
  push_neg at h
  have hnot : child ∉ Set.range (linConeSimplex (n := n) b) := by
    intro hr
    rcases hr with ⟨tail, rfl⟩
    exact h tail (by
      by_contra ht
      have hz := Finsupp.notMem_support_iff.mp ht
      rw [Finsupp.mapDomain_apply (linConeSimplex_injective b), hz] at hne
      exact hne rfl) rfl
  exact hne (Finsupp.mapDomain_notin_range c child hnot)

/-- A supported generator of the subdivided boundary comes from at least one face term.
This is only finite-sum noncancellation: if every face coefficient vanished at the
chosen generator then so would their signed sum. -/
lemma linSubdivide_boundary_support_exists_face {m n : ℕ}
    (base : LinSimplex (n + 1) (stdSimplex ℝ (Fin (m + 1))))
    (tail : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (htail : tail ∈
      (linSubdivide (m := m) n (linBoundaryFun n base)).support) :
    ∃ i : Fin (n + 2), tail ∈
      (linSubdivide (m := m) n (Finsupp.single (linFace i base) 1)).support := by
  classical
  have hne : linSubdivide (m := m) n (linBoundaryFun n base) tail ≠ 0 :=
    Finsupp.mem_support_iff.mp htail
  rw [linBoundaryFun, map_sum] at hne
  by_contra h
  push_neg at h
  apply hne
  simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hzero : linSubdivide (m := m) n
      (Finsupp.single (linFace i base) 1) tail = 0 := by
    apply Finsupp.notMem_support_iff.mp
    exact h i
  simp [hzero]



lemma linSubdivide_single_child_faceFlag {m n : ℕ}
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (child : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (hchild : child ∈ (linSubdivide (m := m) n (Finsupp.single base 1)).support) :
    ChildVerticesFormFaceFlag base child := by
  classical
  induction n with
  | zero =>
      have hEq : child = base := by
        rw [linSubdivide_zero_apply] at hchild
        simpa [Finsupp.mem_support_iff] using hchild
      subst child
      let d : LinFaceBarycenterData base (base 0) :=
        ⟨0, fun _ => 0, fun a b _ => Fin.ext (by omega), by
          ext j'
          simp [linBarycenter]⟩
      refine ⟨fun i => Fin.eq_zero i ▸ d, ?_⟩
      intro i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact Or.inl (linFaceBarycenterData_le_refl d)
  | succ n ih =>
      rw [linSubdivide_succ_single] at hchild
      rcases linCone_support_exists (linBarycenter base)
          (linSubdivide (m := m) n (linBoundaryFun n base)) child hchild with
        ⟨tail, htail, rfl⟩
      rcases linSubdivide_boundary_support_exists_face base tail htail with ⟨i, hi⟩
      exact childFaceFlag_cone_of_face base i tail (ih (linFace i base) tail hi)

/-- Nested face witnesses have monotone cardinality. -/
lemma linFaceBarycenterData_card_le {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b c : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData base b) (dc : LinFaceBarycenterData base c)
    (h : db.LE dc) : db.k + 1 ≤ dc.k + 1 := by
  classical
  let g : Fin (db.k + 1) → Fin (dc.k + 1) := fun i => Classical.choose (h i)
  have hg : Function.Injective g := by
    intro a b hab
    apply db.inj
    have ha := Classical.choose_spec (h a)
    have hb := Classical.choose_spec (h b)
    rw [ha, hb]
    exact congrArg dc.f hab
  simpa using Fintype.card_le_of_injective g hg

lemma linFaceBarycenterData_k_le_dimension {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) : d.k ≤ n := by
  have hcard : d.k + 1 ≤ n + 1 := by
    simpa using Fintype.card_le_of_injective d.f d.inj
  omega

/-- Structural assembly of the child-mesh estimate from the one remaining coordinate
lemma.  This theorem is intentionally conditional so the unresolved metric calculation
is exposed rather than hidden behind a vacuous `diam` estimate. -/
lemma linSubdivide_child_mesh_le_of_nested_estimate {n : ℕ}
    (hmetric : ∀ {b c : stdSimplex ℝ (Fin (n + 1))}
      (db : LinFaceBarycenterData (linStdVertices n) b)
      (dc : LinFaceBarycenterData (linStdVertices n) c),
      db.LE dc ∨ dc.LE db →
        dist b c ≤ barycentricContraction n *
          Metric.diam (Set.range (linStdVertices n)))
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈
      (linSubdivide (m := n) n (Finsupp.single (linStdVertices n) 1)).support) :
    Metric.diam (Set.range child) ≤
      barycentricContraction n * Metric.diam (Set.range (linStdVertices n)) := by
  classical
  have hflag := linSubdivide_single_child_faceFlag (linStdVertices n) child hchild
  rcases hflag with ⟨data, hnest⟩
  apply Metric.diam_le_of_forall_dist_le
    (mul_nonneg (barycentricContraction_nonneg n) Metric.diam_nonneg)
  intro x hx y hy
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  exact hmetric (data i) (data j) (hnest i j)


/-! ### §3 metric core: explicit coordinates of selected standard-face barycenters -/

lemma linBarycenter_selected_stdVertices_apply (n k : ℕ)
    (f : Fin (k + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    linBarycenter (fun i => linStdVertices n (f i)) j =
      ∑ i : Fin (k + 1), ((k + 1 : ℝ)⁻¹) *
        (stdSimplex.vertex (f i) : stdSimplex ℝ (Fin (n + 1))) j := by
  rw [linBarycenter_apply]
  rfl

lemma linFaceBarycenterData_std_apply {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) (j : Fin (n + 1)) :
    b j = ∑ i : Fin (d.k + 1), ((d.k + 1 : ℝ)⁻¹) *
      (stdSimplex.vertex (d.f i) : stdSimplex ℝ (Fin (n + 1))) j := by
  have h := congrArg (fun x => x j) d.eq_barycenter
  exact h.trans (linBarycenter_selected_stdVertices_apply n d.k d.f j)

lemma linFaceBarycenterData_std_apply_of_mem {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b)
    (j : Fin (n + 1)) (a : Fin (d.k + 1)) (ha : d.f a = j) :
    b j = (d.k + 1 : ℝ)⁻¹ := by
  rw [linFaceBarycenterData_std_apply d j]
  classical
  have hsum : (∑ i : Fin (d.k + 1), ((d.k + 1 : ℝ)⁻¹) *
      (stdSimplex.vertex (d.f i) : stdSimplex ℝ (Fin (n + 1))) j) =
      ((d.k + 1 : ℝ)⁻¹) * (stdSimplex.vertex (d.f a) : stdSimplex ℝ (Fin (n + 1))) j := by
    apply Finset.sum_eq_single a
    · intro x _ hxa
      have hne : d.f x ≠ j := by
        intro h
        apply hxa
        exact d.inj (h.trans ha.symm)
      simp [hne]
    · intro hauniv
      exact False.elim (hauniv (Finset.mem_univ a))
  rw [hsum, ha]
  simp

lemma linFaceBarycenterData_std_apply_of_not_mem {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b)
    (j : Fin (n + 1)) (hj : ∀ a : Fin (d.k + 1), d.f a ≠ j) :
    b j = 0 := by
  rw [linFaceBarycenterData_std_apply d j]
  apply Finset.sum_eq_zero
  intro a ha
  simp [hj a]

lemma linFaceBarycenterData_std_coord_cases {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) (j : Fin (n + 1)) :
    b j = 0 ∨ b j = (d.k + 1 : ℝ)⁻¹ := by
  classical
  by_cases h : ∃ a : Fin (d.k + 1), d.f a = j
  · rcases h with ⟨a, ha⟩
    exact Or.inr (linFaceBarycenterData_std_apply_of_mem d j a ha)
  · left
    apply linFaceBarycenterData_std_apply_of_not_mem d j
    simpa only [not_exists] using h

lemma linFaceBarycenterData_LE_coord_support {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc) (j : Fin (n + 1))
    (hbj : b j ≠ 0) : c j ≠ 0 := by
  classical
  rcases linFaceBarycenterData_std_coord_cases db j with hb0 | hbval
  · exact False.elim (hbj hb0)
  · have hex : ∃ a : Fin (db.k + 1), db.f a = j := by
      by_contra hn
      have hz := linFaceBarycenterData_std_apply_of_not_mem db j
        (by simpa only [not_exists] using hn)
      exact hbj hz
    rcases hex with ⟨a, ha⟩
    rcases h a with ⟨u, hu⟩
    intro hc0
    have hcval := linFaceBarycenterData_std_apply_of_mem dc j u (hu.symm.trans ha)
    have hpos : (0 : ℝ) < (dc.k + 1 : ℝ)⁻¹ := by positivity
    linarith


/-! ### §3: nested-face cardinality and pointwise coefficient control -/

/-- Inclusion of the selected vertex sets forces monotonicity of the face cardinalities. -/
lemma linFaceBarycenterData_card_mono {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc) : db.k + 1 ≤ dc.k + 1 := by
  classical
  let g : Fin (db.k + 1) → Fin (dc.k + 1) := fun a => Classical.choose (h a)
  have hg : ∀ a, dc.f (g a) = db.f a := fun a => (Classical.choose_spec (h a)).symm
  have hginj : Function.Injective g := by
    intro a a' haa'
    apply db.inj
    rw [← hg a, ← hg a', haa']
  simpa using Fintype.card_le_of_injective g hginj

lemma linFaceBarycenterData_card_pos {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) : 0 < d.k + 1 := by
  omega

/-- Scalar estimate used coordinatewise for two nested face barycenters. -/
lemma nested_barycentric_new_coord_le_contraction (n r s : ℕ)
    (hn : 0 < n) (hr : 1 ≤ r) (hrs : r < s) (hs : s ≤ n + 1) :
    (s : ℝ)⁻¹ ≤ barycentricContraction n := by
  have hs2 : 2 ≤ s := by omega
  have htwo : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hinv : (s : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hspos (by norm_num)).mpr htwo
  have hn1 : 1 ≤ n := hn
  have hhalf : (2 : ℝ)⁻¹ ≤ barycentricContraction n := by
    unfold barycentricContraction
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    push_cast
    field_simp
    nlinarith
  exact hinv.trans hhalf

/-- On a coordinate already present in the smaller face, the coefficient drop is also
bounded by the barycentric contraction factor.  The proof uses both endpoint bounds:
`1/r ≤ 1` and `1/(n+1) ≤ 1/s`. -/
lemma nested_barycentric_old_coord_diff_le_contraction (n r s : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ n + 1) :
    (r : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ barycentricContraction n := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsR : (s : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hs
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hir : (r : ℝ)⁻¹ ≤ (1 : ℝ)⁻¹ :=
    (inv_le_inv₀ hrpos (by norm_num)).mpr hrR
  have hn1pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have his : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (s : ℝ)⁻¹ :=
    (inv_le_inv₀ hn1pos hspos).mpr hsR
  have hid : (1 : ℝ) - (((n + 1 : ℕ) : ℝ))⁻¹ = barycentricContraction n := by
    unfold barycentricContraction
    push_cast
    have hden : (0 : ℝ) < n + 1 := by positivity
    field_simp
    ring
  linarith

/-- A genuinely new coordinate forces the larger selected face to have strictly larger
cardinality.  This is the finite-support bridge needed by the corrected new-coordinate
estimate above. -/
lemma linFaceBarycenterData_card_strict_of_new_coord {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc) (j : Fin (n + 1))
    (hb0 : b j = 0) (hcne : c j ≠ 0) : db.k + 1 < dc.k + 1 := by
  have hle := linFaceBarycenterData_card_mono db dc h
  apply lt_of_le_of_ne hle
  intro heq
  have hcard : db.k + 1 = dc.k + 1 := heq
  -- Proof note (§3 finite support): close the equal-cardinality contradiction by
  -- upgrading the injective inclusion `h` to a bijection.  Then every `dc.f`-vertex is
  -- some `db.f`-vertex, so `hcne` contradicts `hb0` via the explicit coordinate
  -- formulas `linFaceBarycenterData_std_apply_of_mem`.  This is purely finite `Fin`
  -- bookkeeping; do not weaken the strict-cardinality statement.
  classical
  let g : Fin (db.k + 1) → Fin (dc.k + 1) := fun a => Classical.choose (h a)
  have hg : ∀ a, dc.f (g a) = db.f a := fun a => (Classical.choose_spec (h a)).symm
  have hginj : Function.Injective g := by
    intro a a' haa'
    apply db.inj
    rw [← hg a, ← hg a', haa']
  have hsurj : Function.Surjective g := by
    have hc : Fintype.card (Fin (db.k + 1)) = Fintype.card (Fin (dc.k + 1)) := by
      simpa using hcard
    exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hc⟩).2
  have hjmem : ∃ a, dc.f a = j := by
    by_contra hnot
    have hz := linFaceBarycenterData_std_apply_of_not_mem dc j (by simpa using hnot)
    exact hcne hz
  rcases hjmem with ⟨a, ha⟩
  rcases hsurj a with ⟨u, hu⟩
  have hbj : db.f u = j := by rw [← hg u, hu, ha]
  have hbval := linFaceBarycenterData_std_apply_of_mem db j u hbj
  rw [hb0] at hbval
  have : (0 : ℝ) < (db.k + 1 : ℝ)⁻¹ := by positivity
  linarith

/-- Coordinatewise form of the nested-face contraction estimate.  This contains all
finite-support/cardinality arithmetic; only the standard finite-Pi metric comparison is
left to turn it into a `dist` bound. -/
lemma linFaceBarycenterData_coord_sub_abs_le_contraction {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc) (j : Fin (n + 1)) :
    |b j - c j| ≤ barycentricContraction n := by
  classical
  by_cases hn0 : n = 0
  · subst n
    have hj : j = 0 := Fin.eq_zero j
    subst j
    have hbk : db.k = 0 := by
      have := linFaceBarycenterData_k_le_dimension db
      omega
    have hck : dc.k = 0 := by
      have := linFaceBarycenterData_k_le_dimension dc
      omega
    have hbf : db.f 0 = 0 := by apply Fin.ext; omega
    have hcf : dc.f 0 = 0 := by apply Fin.ext; omega
    have hb1 := linFaceBarycenterData_std_apply_of_mem db 0 0 hbf
    have hc1 := linFaceBarycenterData_std_apply_of_mem dc 0 0 hcf
    simp [hbk, hck, hb1, hc1, barycentricContraction]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hcard := linFaceBarycenterData_card_mono db dc h
    have hccard : dc.k + 1 ≤ n + 1 := by
      have := linFaceBarycenterData_k_le_dimension dc
      omega
    rcases linFaceBarycenterData_std_coord_cases db j with hb0 | hbv
    · rw [hb0, zero_sub, abs_neg]
      rcases linFaceBarycenterData_std_coord_cases dc j with hc0 | hcv
      · simp [hc0, barycentricContraction_nonneg]
      · rw [hcv, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        have hstrict := linFaceBarycenterData_card_strict_of_new_coord db dc h j hb0 (by
          rw [hcv]
          positivity)
        exact_mod_cast nested_barycentric_new_coord_le_contraction n (db.k + 1) (dc.k + 1)
          hn (by omega) hstrict hccard
    · have hcne : c j ≠ 0 := linFaceBarycenterData_LE_coord_support db dc h j (by
        rw [hbv]
        positivity)
      rcases linFaceBarycenterData_std_coord_cases dc j with hc0 | hcv
      · exact False.elim (hcne hc0)
      · rw [hbv, hcv]
        have hinv : (dc.k + 1 : ℝ)⁻¹ ≤ (db.k + 1 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hcard)
        rw [abs_of_nonneg (sub_nonneg.mpr hinv)]
        exact_mod_cast nested_barycentric_old_coord_diff_le_contraction n
          (db.k + 1) (dc.k + 1) (by omega) hcard hccard

/-- Symmetric coordinatewise bound for comparable face barycenters. -/
lemma linFaceBarycenterData_coord_abs_le_contraction_of_comparable {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc ∨ dc.LE db) (j : Fin (n + 1)) :
    |b j - c j| ≤ barycentricContraction n := by
  rcases h with h | h
  · exact linFaceBarycenterData_coord_sub_abs_le_contraction db dc h j
  · simpa [abs_sub_comm] using linFaceBarycenterData_coord_sub_abs_le_contraction dc db h j


/-! ### §3h: the last metric bridge and the actual child mesh estimate -/

/-- Coordinatewise control of distance in the finite function metric inherited by the
standard simplex.  The standard simplex is a subtype of the finite Pi type, so this is
the exact metric API bridge needed by the completed coordinate calculation. -/
lemma stdSimplex_dist_le_of_coord_abs_le {n : ℕ}
    (b c : stdSimplex ℝ (Fin (n + 1))) (d : ℝ) (hd : 0 ≤ d)
    (hcoord : ∀ j, |b j - c j| ≤ d) : dist b c ≤ d := by
  -- Proof note (§3 finite-Pi metric API): unfold only the inherited metric/coercion
  -- layer and use the real Mathlib finite-Pi distance lemma.  The mathematical content
  -- is exactly `∀ j, dist (b j) (c j) ≤ d -> dist b c ≤ d`.
  change dist (fun j => b j) (fun j => c j) ≤ d
  exact (dist_pi_le_iff hd).mpr (fun j => by simpa [Real.dist_eq] using hcoord j)

lemma nested_face_barycenter_dist_le_contraction {n : ℕ}
    {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc ∨ dc.LE db) :
    dist b c ≤ barycentricContraction n := by
  apply stdSimplex_dist_le_of_coord_abs_le b c (barycentricContraction n)
  · exact barycentricContraction_nonneg n
  · exact linFaceBarycenterData_coord_abs_le_contraction_of_comparable db dc h

/-- Distinct standard vertices have distance one in the inherited finite-Pi metric. -/
lemma linStdVertices_dist_eq_one {n : ℕ} (hn : 0 < n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    dist (linStdVertices n i) (linStdVertices n j) = 1 := by
  -- Proof note (§3 finite-Pi metric API): this is coordinatewise immediate:
  -- at coordinate `i`, the two vertices differ by exactly one; every coordinate differs
  -- by at most one.  Reuse `stdSimplex_dist_le_of_coord_abs_le` for `≤`, and the
  -- coordinate projection's 1-Lipschitz inequality for `≥`.
  apply le_antisymm
  · apply stdSimplex_dist_le_of_coord_abs_le _ _ 1 (by norm_num)
    intro k
    simp only [linStdVertices, stdSimplex.vertex_coe]
    have h1 : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k = 0 ∨
        (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k = 1 := by
      by_cases hki : k = i <;> simp [Pi.single_apply, hki]
    have h2 : (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) k = 0 ∨
        (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) k = 1 := by
      by_cases hkj : k = j <;> simp [Pi.single_apply, hkj]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · have hi : |(linStdVertices n i) i - (linStdVertices n j) i| = 1 := by
      simp [linStdVertices, stdSimplex.vertex_coe, Pi.single_apply, hij]
    have hproj : |(linStdVertices n i) i - (linStdVertices n j) i| ≤
        dist (linStdVertices n i) (linStdVertices n j) := by
      change |(linStdVertices n i) i - (linStdVertices n j) i| ≤
        dist (fun k => linStdVertices n i k) (fun k => linStdVertices n j k)
      rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ i
    linarith

lemma linStdVertices_diam_eq_one {n : ℕ} (hn : 0 < n) :
    Metric.diam (Set.range (linStdVertices n)) = 1 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    by_cases hij : i = j
    · subst j; simp
    · rw [linStdVertices_dist_eq_one hn i j hij]
  · let i : Fin (n + 1) := 0
    let j : Fin (n + 1) := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hv : i.val = j.val := congrArg Fin.val h
      simp only [i, j, Fin.val_zero] at hv
      omega
    have hmemi : linStdVertices n i ∈ Set.range (linStdVertices n) := ⟨i, rfl⟩
    have hmemj : linStdVertices n j ∈ Set.range (linStdVertices n) := ⟨j, rfl⟩
    have hle := Metric.dist_le_diam_of_mem
      (Set.finite_range (linStdVertices n)).isCompact.isBounded hmemi hmemj
    rw [linStdVertices_dist_eq_one hn i j hij] at hle
    exact hle

/-- The actual mesh estimate for every linear child of the universal barycentric
subdivision. -/
lemma universalSubdivision_linear_child_mesh_le {n : ℕ}
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈ (linSubdivide (m := n) n
      (Finsupp.single (linStdVertices n) 1)).support) :
    Metric.diam (Set.range child) ≤
      barycentricContraction n * Metric.diam (Set.range (linStdVertices n)) := by
  apply linSubdivide_child_mesh_le_of_nested_estimate (child := child) (hchild := hchild)
  intro b c db dc hcomp
  by_cases hn : n = 0
  · subst n
    have hb : b = c := by
      apply Subtype.ext
      funext j
      rw [Fin.eq_zero j]
      have hbsum := b.property.2
      have hcsum := c.property.2
      simpa using hbsum.trans hcsum.symm
    subst c
    simp [barycentricContraction]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hdist := nested_face_barycenter_dist_le_contraction db dc hcomp
    rw [linStdVertices_diam_eq_one hnpos, mul_one]
    exact hdist


/-! ### §3i: affine realization does not enlarge a vertex-pair mesh -/

/-- A coordinatewise version of the elementary fact that the convex hull of a finite
set has no larger diameter than the set itself.  We keep it stated at the exact level
used by `linRealizePoint`; this avoids relying on a guessed convex-hull diameter API. -/
lemma linRealizePoint_coord_sub_abs_le_of_vertex_pairs {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (s t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) (d : ℝ)
    (hd : 0 ≤ d)
    (hpairs : ∀ a b : Fin (n + 1), |v a j - v b j| ≤ d) :
    |linRealizePoint v s j - linRealizePoint v t j| ≤ d := by
  have hsnonneg : ∀ i : Fin (n + 1), 0 ≤ s i := fun i => stdSimplex.zero_le s i
  have htnonneg : ∀ i : Fin (n + 1), 0 ≤ t i := fun i => stdSimplex.zero_le t i
  have hsumS : ∑ i : Fin (n + 1), s i = 1 := stdSimplex.sum_eq_one s
  have hsumT : ∑ i : Fin (n + 1), t i = 1 := stdSimplex.sum_eq_one t
  rw [linRealizePoint_apply, linRealizePoint_apply]
  have hinner : ∀ i : Fin (n + 1),
      ∑ k : Fin (n + 1), (s i * t k) * (v i j - v k j) =
        s i * v i j - s i * (∑ k, t k * v k j) := by
    intro i
    have hterm : ∀ k : Fin (n + 1),
        (s i * t k) * (v i j - v k j) = s i * v i j * t k - s i * (t k * v k j) := by
      intro k; ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumT, mul_one]
  have hid :
      (∑ i : Fin (n + 1), s i * v i j) - (∑ k : Fin (n + 1), t k * v k j) =
        ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
          (s i * t k) * (v i j - v k j) := by
    simp only [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS, one_mul]
  rw [hid]
  calc
    |∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
        (s i * t k) * (v i j - v k j)|
        ≤ ∑ i : Fin (n + 1), |∑ k : Fin (n + 1), (s i * t k) * (v i j - v k j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
            |(s i * t k) * (v i j - v k j)| := by
              apply Finset.sum_le_sum
              intro i _
              exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), (s i * t k) * d := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hsnonneg i) (htnonneg k))]
      exact mul_le_mul_of_nonneg_left (hpairs i k)
        (mul_nonneg (hsnonneg i) (htnonneg k))
    _ = d := by
      have hstep : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), (s i * t k) * d) =
          (∑ i, s i) * (∑ k, t k) * d := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hstep, hsumS, hsumT]
      ring

/-- Pairwise vertex control propagates to the whole affine realization. -/
lemma linRealize_dist_le_of_vertex_pairs {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) (d : ℝ) (hd : 0 ≤ d)
    (hpairs : ∀ a b : Fin (n + 1), dist (v a) (v b) ≤ d)
    (s t : stdSimplex ℝ (Fin (n + 1))) :
    dist (linRealize v s) (linRealize v t) ≤ d := by
  apply stdSimplex_dist_le_of_coord_abs_le _ _ d hd
  intro j
  apply linRealizePoint_coord_sub_abs_le_of_vertex_pairs v s t j d hd
  intro a b
  have hab := hpairs a b
  have hcoord : |v a j - v b j| ≤ dist (v a) (v b) := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist (fun k => (v a : Fin (m + 1) → ℝ) k)
      (fun k => (v b : Fin (m + 1) → ℝ) k) j
  exact hcoord.trans hab

/-- The singular simplex obtained by affine realization has diameter bounded by the
mesh of its finite vertex set. -/
lemma simplexDiam_linRealize_le_of_vertex_pairs {m n : ℕ}
    (v : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) (d : ℝ) (hd : 0 ≤ d)
    (hpairs : ∀ a b : Fin (n + 1), dist (v a) (v b) ≤ d) :
    simplexDiam (linRealize v) ≤ d := by
  unfold simplexDiam
  apply Metric.diam_le_of_forall_dist_le hd
  intro x hx y hy
  rcases hx with ⟨s, rfl⟩
  rcases hy with ⟨t, rfl⟩
  exact linRealize_dist_le_of_vertex_pairs v d hd hpairs s t

/-- Every realized generator in the universal subdivision has mesh at most the standard
barycentric contraction factor. -/
lemma universalSubdivision_realized_child_mesh_le {n : ℕ}
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈ (linSubdivide (m := n) n
      (Finsupp.single (linStdVertices n) 1)).support) :
    simplexDiam (linRealize child) ≤
      barycentricContraction n * Metric.diam (Set.range (linStdVertices n)) := by
  have hmesh := universalSubdivision_linear_child_mesh_le child hchild
  apply simplexDiam_linRealize_le_of_vertex_pairs child
    (barycentricContraction n * Metric.diam (Set.range (linStdVertices n)))
  · exact mul_nonneg (barycentricContraction_nonneg n) Metric.diam_nonneg
  · intro a b
    exact Metric.dist_le_diam_of_mem
      (Set.finite_range child).isCompact.isBounded ⟨a, rfl⟩ ⟨b, rfl⟩ |>.trans hmesh

/-- `linRealize` recovers the vertex tuple from the values at the domain's own vertices,
so it is injective. -/
lemma linRealize_injective {m n : ℕ} :
    Function.Injective (@linRealize m n) := by
  intro v w h
  funext i
  have hh := DFunLike.congr_fun h (stdSimplex.vertex i)
  have hv : linRealizePoint v (stdSimplex.vertex i) = v i := by
    rw [← linRealize_apply]; exact linRealize_vertex v i
  have hw : linRealizePoint w (stdSimplex.vertex i) = w i := by
    rw [← linRealize_apply]; exact linRealize_vertex w i
  rw [← hv, ← hw]; exact hh

/-- Support of `linRealizeChain` comes from support of the input linear chain. -/
lemma linRealizeChain_support_exists {m n : ℕ}
    (c : LinChain n (stdSimplex ℝ (Fin (m + 1))))
    (σ : SingularSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (hσ : σ ∈ (linRealizeChain c).support) :
    ∃ child, child ∈ c.support ∧ σ = linRealize child := by
  have hne : linRealizeChain c σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
  unfold linRealizeChain at hne
  rw [Finsupp.lmapDomain_apply] at hne
  have hrange : σ ∈ Set.range (@linRealize m n) := by
    by_contra hnr
    exact hne (Finsupp.mapDomain_notin_range c σ hnr)
  obtain ⟨child, hchild⟩ := hrange
  refine ⟨child, ?_, hchild.symm⟩
  apply Finsupp.mem_support_iff.mpr
  intro hzero
  apply hne
  rw [← hchild, Finsupp.mapDomain_apply linRealize_injective c child, hzero]

/-- Consequently every singular generator occurring in the universal subdivision is the
realization of a controlled linear child. -/
lemma universalSubdivision_support_mesh_le {n : ℕ}
    (σ : SingularSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hσ : σ ∈ (universalSubdivision n).support) :
    simplexDiam σ ≤
      barycentricContraction n * Metric.diam (Set.range (linStdVertices n)) := by
  unfold universalSubdivision at hσ
  rcases linRealizeChain_support_exists _ σ hσ with ⟨child, hchild, rfl⟩
  exact universalSubdivision_realized_child_mesh_le child hchild


/-! ### §3j: homology of the general small-chain subcomplex and inclusion into full chains -/

noncomputable def smallBoundary {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : smallChains U (n + 1) →ₗ[ℤ] smallChains U n :=
  (((chainBoundary (X := X) n).comp (smallChains U (n + 1)).subtype).codRestrict
    (smallChains U n) (fun c => partial_mem_smallChains U c.property))

@[simp] lemma smallBoundary_coe {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (c : smallChains U (n + 1)) :
    ((smallBoundary U n c : smallChains U n) : SingularChain n X) = chainBoundary n c := rfl

lemma smallBoundary_boundary {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) :
    (smallBoundary U n).comp (smallBoundary U (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) (c : SingularChain (n + 2) X)
  simpa [LinearMap.comp_apply, smallBoundary] using hbb

noncomputable def smallCycles {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) : (n : ℕ) → Submodule ℤ (smallChains U n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (smallBoundary U n)

noncomputable def smallBoundaries {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : Submodule ℤ (smallChains U n) :=
  LinearMap.range (smallBoundary U n)

abbrev SmallHomology {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : Type _ :=
  (smallCycles U n : Submodule ℤ (smallChains U n)) ⧸
    (smallBoundaries U n).comap (smallCycles U n).subtype

lemma smallBoundary_mem_cycles {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (c : smallChains U (n + 1)) :
    smallBoundary U n c ∈ smallCycles U n := by
  cases n with
  | zero => trivial
  | succ n =>
      change smallBoundary U n (smallBoundary U (n + 1) c) = 0
      exact LinearMap.congr_fun (smallBoundary_boundary U n) c

/-- Inclusion of small cycles into ordinary cycles. -/
noncomputable def smallCycleInclusion {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : smallCycles U n →ₗ[ℤ] cycles (X := X) n := by
  cases n with
  | zero =>
      exact ((smallChains U 0).subtype.comp (smallCycles U 0).subtype).codRestrict
        (cycles (X := X) 0) (fun _ => by trivial)
  | succ n =>
      exact ((smallChains U (n + 1)).subtype.comp (smallCycles U (n + 1)).subtype).codRestrict
        (cycles (X := X) (n + 1)) (fun c => by
          change chainBoundary (X := X) n (c : SingularChain (n + 1) X) = 0
          have hc : (smallBoundary U n (c : smallChains U (n + 1)) : SingularChain n X) = 0 :=
            congrArg Subtype.val c.property
          rwa [smallBoundary_coe] at hc)

lemma smallCycleInclusion_boundary {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ)
    (c : (smallBoundaries U n).comap (smallCycles U n).subtype) :
    smallCycleInclusion U n c ∈
      (boundaries (X := X) n).comap (cycles (X := X) n).subtype := by
  cases n with
  | zero =>
      rcases c.property with ⟨d, hd⟩
      refine ⟨(d : SingularChain 1 X), ?_⟩
      change chainBoundary (X := X) 0 (d : SingularChain 1 X) = (c : SingularChain 0 X)
      have hd' : (smallBoundary U 0 d : SingularChain 0 X) = (c : SingularChain 0 X) :=
        congrArg Subtype.val hd
      rwa [smallBoundary_coe] at hd'
  | succ n =>
      rcases c.property with ⟨d, hd⟩
      refine ⟨(d : SingularChain (n + 2) X), ?_⟩
      change chainBoundary (X := X) (n + 1) (d : SingularChain (n + 2) X) = (c : SingularChain (n + 1) X)
      have hd' : (smallBoundary U (n + 1) d : SingularChain (n + 1) X) = (c : SingularChain (n + 1) X) :=
        congrArg Subtype.val hd
      rwa [smallBoundary_coe] at hd'

/-- The canonical homology map induced by inclusion of the small-chain subcomplex. -/
noncomputable def smallHomologyInclusion {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) : SmallHomology U n →ₗ[ℤ] Homology n X :=
  ((smallBoundaries U n).comap (smallCycles U n).subtype).liftQ
    (((boundaries (X := X) n).comap (cycles (X := X) n).subtype).mkQ.comp
      (smallCycleInclusion U n))
    (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact smallCycleInclusion_boundary U n ⟨c, hc⟩)


/-! ### §3k: strict universal mesh consequences and the eventual-smallness target -/

/-- In positive dimension the universal subdivision mesh is bounded by the named
barycentric contraction factor itself, because the standard vertex simplex has diameter
one. -/
lemma universalSubdivision_support_mesh_le_contraction {n : ℕ} (hn : 0 < n)
    (σ : SingularSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hσ : σ ∈ (universalSubdivision n).support) :
    simplexDiam σ ≤ barycentricContraction n := by
  have h := universalSubdivision_support_mesh_le σ hσ
  rw [linStdVertices_diam_eq_one hn, mul_one] at h
  exact h

/-- Every positive-dimensional generator in one universal subdivision has strictly
smaller diameter than the full standard simplex. -/
lemma universalSubdivision_support_mesh_lt_one {n : ℕ} (hn : 0 < n)
    (σ : SingularSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hσ : σ ∈ (universalSubdivision n).support) :
    simplexDiam σ < 1 := by
  exact lt_of_le_of_lt
    (universalSubdivision_support_mesh_le_contraction hn σ hσ)
    (barycentricContraction_lt_one n)

/-- The exact geometric statement still needed from uniform continuity: every singular
simplex eventually subdivides into simplices subordinate to a prescribed cover. -/
def IteratedSubdivisionEventuallySmall {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) : Prop :=
  ∀ (n : ℕ) (σ : SingularSimplex n X), ∃ m : ℕ,
    ∀ τ ∈ (iterateSubdivide (X := X) n m (Finsupp.single σ 1)).support,
      SmallSimplex U τ

lemma iteratedSubdivisionEventuallySmall_single
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmall U) (n : ℕ) (σ : SingularSimplex n X) :
    ∃ m : ℕ,
      ∀ τ ∈ (iterateSubdivide (X := X) n m (Finsupp.single σ 1)).support,
        SmallSimplex U τ :=
  h n σ

/-- A supportwise-small chain belongs to the span defining `smallChains`.  This is the
algebraic bridge needed after the metric argument supplies supportwise smallness. -/
lemma chain_mem_smallChains_of_support_small
    {X : Type*} [TopologicalSpace X] (U : Set (Set X)) (n : ℕ)
    (c : SingularChain n X) (hc : ∀ σ ∈ c.support, SmallSimplex U σ) :
    c ∈ smallChains U n := by
  classical
  rw [show c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) by
    calc c = c.sum Finsupp.single := (Finsupp.sum_single c).symm
      _ = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finsupp.smul_single', mul_one]]
  apply Submodule.sum_mem
  intro σ hσ
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨σ, hc σ hσ, rfl⟩

lemma iterateSubdivide_single_mem_smallChains_of_eventuallySmall
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmall U) (n : ℕ) (σ : SingularSimplex n X) :
    ∃ m : ℕ,
      iterateSubdivide (X := X) n m (Finsupp.single σ 1) ∈ smallChains U n := by
  rcases h n σ with ⟨m, hm⟩
  exact ⟨m, chain_mem_smallChains_of_support_small U n _ hm⟩

/-- The chain-level form of the small-simplices theorem that remains after the one-simplex
uniform-continuity estimate: one common subdivision depth works for every generator in a
finite singular chain. -/
def EveryChainEventuallySmall {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) : Prop :=
  ∀ (n : ℕ) (c : SingularChain n X), ∃ m : ℕ,
    iterateSubdivide (X := X) n m c ∈ smallChains U n


/-! ### §3l: homological interface of the small-simplices theorem -/

/-- The exact output needed from §3 to transport all later homology calculations from
small chains to ordinary singular chains. -/
def SmallChainsComputeHomology {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) : Prop :=
  ∀ n, Function.Bijective (smallHomologyInclusion (X := X) U n)

lemma smallChainsComputeHomology_injective {X : Type*} [TopologicalSpace X]
    {U : Set (Set X)} (h : SmallChainsComputeHomology U) (n : ℕ) :
    Function.Injective (smallHomologyInclusion (X := X) U n) :=
  (h n).1

lemma smallChainsComputeHomology_surjective {X : Type*} [TopologicalSpace X]
    {U : Set (Set X)} (h : SmallChainsComputeHomology U) (n : ℕ) :
    Function.Surjective (smallHomologyInclusion (X := X) U n) :=
  (h n).2


/-- The two-set cover used by the Mayer--Vietoris lane. -/
def pairCover (U V : Set X) : Set (Set X) := {U, V}
lemma mem_pairCover_left (U V : Set X) : U ∈ pairCover U V := by
  simp [pairCover]
lemma mem_pairCover_right (U V : Set X) : V ∈ pairCover U V := by
  simp [pairCover]
/-- A singular simplex small for the pair cover lies entirely in one of the two sets. -/
lemma smallSimplex_pairCover_iff {n : ℕ} {U V : Set X} {σ : SingularSimplex n X} :
    SmallSimplex (pairCover U V) σ ↔ Set.range σ ⊆ U ∨ Set.range σ ⊆ V := by
  constructor
  · rintro ⟨W, hW, hσ⟩
    simp only [pairCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact Or.inl hσ
    · exact Or.inr hσ
  · rintro (hU | hV)
    · exact ⟨U, mem_pairCover_left U V, hU⟩
    · exact ⟨V, mem_pairCover_right U V, hV⟩
/-- SingularChain submodule on which the elementary two-open-set Mayer--Vietoris decomposition
will be constructed.  The small-simplices theorem will later identify this subcomplex
with the full singular complex when `U ∪ V = univ`. -/
noncomputable def mvSmallChains (U V : Set X) (n : ℕ) : Submodule ℤ (SingularChain n X) :=
  smallChains (pairCover U V) n
/-- Singular chains whose generators all lie in a fixed subset.  This is deliberately
phrased as a submodule of ambient chains so the Mayer--Vietoris sum/difference maps can
be formed without changing simplex types. -/
noncomputable def chainsInSet (U : Set X) (n : ℕ) : Submodule ℤ (SingularChain n X) :=
  smallChains ({U} : Set (Set X)) n
lemma chainsInSet_le_mvSmallChains_left (U V : Set X) (n : ℕ) :
    chainsInSet U n ≤ mvSmallChains U V n := by
  intro c hc
  exact smallChains_mono (by
    intro W hW
    simp only [Set.mem_singleton_iff] at hW
    subst W
    exact ⟨U, mem_pairCover_left U V, le_refl U⟩) hc
lemma chainsInSet_le_mvSmallChains_right (U V : Set X) (n : ℕ) :
    chainsInSet V n ≤ mvSmallChains U V n := by
  intro c hc
  exact smallChains_mono (by
    intro W hW
    simp only [Set.mem_singleton_iff] at hW
    subst W
    exact ⟨V, mem_pairCover_right U V, le_refl V⟩) hc
/-- The two-set small-chain complex is generated by the two one-set subcomplexes. -/
lemma mvSmallChains_eq_sup_chainsInSet {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvSmallChains U V n = chainsInSet U n ⊔ chainsInSet V n := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro c ⟨σ, hσ, rfl⟩
    rw [smallSimplex_pairCover_iff] at hσ
    rcases hσ with hU | hV
    · exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨σ, ⟨U, rfl, hU⟩, rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨σ, ⟨V, rfl, hV⟩, rfl⟩)
  · exact sup_le
      (chainsInSet_le_mvSmallChains_left U V n)
      (chainsInSet_le_mvSmallChains_right U V n)

/-- For a two-set cover, these are exactly the four small-chain complexes appearing in
Mayer--Vietoris whose inclusion maps must compute ordinary homology. -/
def PairCoverComputesHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) : Prop :=
  SmallChainsComputeHomology ({U} : Set (Set X)) ∧
  SmallChainsComputeHomology ({V} : Set (Set X)) ∧
  SmallChainsComputeHomology ({U ∩ V} : Set (Set X)) ∧
  SmallChainsComputeHomology (pairCover U V)

lemma pairCoverComputesHomology_left {X : Type*} [TopologicalSpace X]
    {U V : Set X} (h : PairCoverComputesHomology U V) :
    SmallChainsComputeHomology ({U} : Set (Set X)) := h.1

lemma pairCoverComputesHomology_right {X : Type*} [TopologicalSpace X]
    {U V : Set X} (h : PairCoverComputesHomology U V) :
    SmallChainsComputeHomology ({V} : Set (Set X)) := h.2.1

lemma pairCoverComputesHomology_inter {X : Type*} [TopologicalSpace X]
    {U V : Set X} (h : PairCoverComputesHomology U V) :
    SmallChainsComputeHomology ({U ∩ V} : Set (Set X)) := h.2.2.1

lemma pairCoverComputesHomology_unionCover {X : Type*} [TopologicalSpace X]
    {U V : Set X} (h : PairCoverComputesHomology U V) :
    SmallChainsComputeHomology (pairCover U V) := h.2.2.2

/-! ### §3m: stable eventual smallness and the finite-chain common-depth reduction -/

/-- A strengthened one-simplex eventual-smallness statement: after one threshold depth,
every further barycentric subdivision remains subordinate to the cover.  This is the
form naturally produced by uniform continuity plus geometric mesh decay. -/
def IteratedSubdivisionEventuallySmallStable {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) : Prop :=
  ∀ (n : ℕ) (σ : SingularSimplex n X), ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
    ∀ τ ∈ (iterateSubdivide (X := X) n k (Finsupp.single σ 1)).support,
      SmallSimplex U τ

lemma iteratedSubdivisionEventuallySmall_of_stable
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmallStable U) :
    IteratedSubdivisionEventuallySmall U := by
  intro n σ
  rcases h n σ with ⟨m, hm⟩
  exact ⟨m, hm m le_rfl⟩

/-- A common-depth formulation over the finite support of one chain. -/
def ChainHasCommonSmallSubdivisionDepth {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (c : SingularChain n X) : Prop :=
  ∃ m : ℕ, ∀ σ ∈ c.support, ∀ τ ∈
      (iterateSubdivide (X := X) n m (Finsupp.single σ 1)).support,
    SmallSimplex U τ

/-- Once every generator in a finite chain is small at one common depth, linearity of
`iterateSubdivide` puts the whole chain in the small-chain subcomplex. -/
lemma iterateSubdivide_mem_smallChains_of_commonDepth
    {X : Type*} [TopologicalSpace X] (U : Set (Set X)) (n m : ℕ)
    (c : SingularChain n X)
    (hc : ∀ σ ∈ c.support, ∀ τ ∈
      (iterateSubdivide (X := X) n m (Finsupp.single σ 1)).support,
      SmallSimplex U τ) :
    iterateSubdivide (X := X) n m c ∈ smallChains U n := by
  classical
  rw [show c = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) by
    calc
      c = c.sum Finsupp.single := (Finsupp.sum_single c).symm
      _ = ∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finsupp.smul_single', mul_one]]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro σ hσ
  apply Submodule.smul_mem
  exact chain_mem_smallChains_of_support_small U n _ (hc σ hσ)

lemma everyChainEventuallySmall_of_commonDepth
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : ∀ (n : ℕ) (c : SingularChain n X), ChainHasCommonSmallSubdivisionDepth U n c) :
    EveryChainEventuallySmall U := by
  intro n c
  rcases h n c with ⟨m, hm⟩
  exact ⟨m, iterateSubdivide_mem_smallChains_of_commonDepth U n m c hm⟩


/-! ### §3n: canonical linear equivalence once small chains compute homology -/

/-- Promote the already-defined inclusion on homology to a linear equivalence whenever
§3's small-simplices theorem supplies bijectivity. -/
noncomputable def smallHomologyEquiv {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (h : SmallChainsComputeHomology U) :
    SmallHomology U n ≃ₗ[ℤ] Homology n X :=
  LinearEquiv.ofBijective (smallHomologyInclusion (X := X) U n) (h n)

@[simp] lemma smallHomologyEquiv_apply {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (h : SmallChainsComputeHomology U)
    (x : SmallHomology U n) :
    smallHomologyEquiv U n h x = smallHomologyInclusion (X := X) U n x := by
  rfl

lemma smallHomologyEquiv_symm_apply_inclusion {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (n : ℕ) (h : SmallChainsComputeHomology U)
    (x : SmallHomology U n) :
    (smallHomologyEquiv U n h).symm (smallHomologyInclusion (X := X) U n x) = x := by
  exact (smallHomologyEquiv U n h).symm_apply_apply x

/-! ### §3o: finite-support common subdivision depth from stable one-simplex smallness -/

/-- A finite set of singular simplices admits one common stable smallness threshold. -/
lemma finite_common_stable_subdivision_depth
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmallStable U) (n : ℕ)
    (s : Finset (SingularSimplex n X)) :
    ∃ m : ℕ, ∀ σ ∈ s, ∀ k : ℕ, m ≤ k →
      ∀ τ ∈ (iterateSubdivide (X := X) n k (Finsupp.single σ 1)).support,
        SmallSimplex U τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert σ s hσ ih =>
      rcases h n σ with ⟨mσ, hmσ⟩
      rcases ih with ⟨ms, hms⟩
      refine ⟨max mσ ms, ?_⟩
      intro ρ hρ k hk τ hτ
      rw [Finset.mem_insert] at hρ
      rcases hρ with rfl | hρ
      · exact hmσ k ((Nat.le_max_left _ _).trans hk) τ hτ
      · exact hms ρ hρ k ((Nat.le_max_right _ _).trans hk) τ hτ

/-- Stable eventual smallness for individual simplices supplies the common depth required
for every finite singular chain. -/
lemma chainHasCommonSmallSubdivisionDepth_of_stable
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmallStable U) (n : ℕ) (c : SingularChain n X) :
    ChainHasCommonSmallSubdivisionDepth U n c := by
  classical
  rcases finite_common_stable_subdivision_depth h n c.support with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro σ hσ τ hτ
  exact hm σ hσ m le_rfl τ hτ

/-- The finite-support maximum argument upgrades stable simplex-wise smallness to the
chain-level eventual-smallness statement needed for the small-simplices theorem. -/
lemma everyChainEventuallySmall_of_stable
    {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : IteratedSubdivisionEventuallySmallStable U) :
    EveryChainEventuallySmall U := by
  apply everyChainEventuallySmall_of_commonDepth
  intro n c
  exact chainHasCommonSmallSubdivisionDepth_of_stable h n c


/-! ### §3p: isolate the only analytic input left in the small-simplices theorem -/

/-- A quantitative domain-mesh statement strong enough to drive the compact-uniform-
continuity argument for singular simplices.  The chosen `δ` is an ambient metric radius
in the standard simplex domain, and the conclusion is stable under all later subdivision
iterates. -/
def UniversalSubdivisionMeshEventuallyBelow : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ →
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
      ∀ τ ∈ (iterateSubdivide
        (X := stdSimplex ℝ (Fin (n + 1))) n k
        (Finsupp.single (ContinuousMap.id _) 1)).support,
        simplexDiam τ < δ




/-! ### §3q: close the finite-chain side completely once the two analytic inputs are supplied -/






/-! ### §3r: split the remaining analytic closeout into independent power-decay and
support-iteration interfaces -/

/-- A quantitative all-iterate universal mesh estimate.  This is the exact statement that
the combinatorial subdivision layer should prove from the one-step child estimate. -/
def UniversalSubdivisionMeshPowerBound : Prop :=
  ∀ (n k : ℕ) (τ : SingularSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    τ ∈ (iterateSubdivide
      (X := stdSimplex ℝ (Fin (n + 1))) n k
      (Finsupp.single (ContinuousMap.id _) 1)).support →
    simplexDiam τ ≤ (barycentricContraction n) ^ k

/-- The scalar analytic fact needed after the universal mesh estimate has been iterated. -/
def BarycentricContractionPowersTendToZero : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, ∀ k : ℕ, m ≤ k → (barycentricContraction n) ^ k < δ

/-- In positive dimension, the power bound plus geometric decay gives stable universal
mesh decay immediately. -/
lemma universalSubdivisionMeshEventuallyBelow_pos
    (hpow : UniversalSubdivisionMeshPowerBound)
    (hdecay : BarycentricContractionPowersTendToZero)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
      ∀ τ ∈ (iterateSubdivide
        (X := stdSimplex ℝ (Fin (n + 1))) n k
        (Finsupp.single (ContinuousMap.id _) 1)).support,
        simplexDiam τ < δ := by
  rcases hdecay n hn δ hδ with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro k hk τ hτ
  exact lt_of_le_of_lt (hpow n k τ hτ) (hm k hk)

/-- Degree zero is isolated explicitly: every singular 0-simplex in the universal iterate
has diameter zero, so no contraction-factor arithmetic is needed there. -/
def UniversalSubdivisionZeroMesh : Prop :=
  ∀ (k : ℕ)
    (τ : SingularSimplex 0 (stdSimplex ℝ (Fin 1))),
    τ ∈ (iterateSubdivide
      (X := stdSimplex ℝ (Fin 1)) 0 k
      (Finsupp.single (ContinuousMap.id _) 1)).support →
    simplexDiam τ = 0

lemma universalSubdivisionMeshEventuallyBelow_zero
    (hzero : UniversalSubdivisionZeroMesh) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
      ∀ τ ∈ (iterateSubdivide
        (X := stdSimplex ℝ (Fin 1)) 0 k
        (Finsupp.single (ContinuousMap.id _) 1)).support,
        simplexDiam τ < δ := by
  refine ⟨0, ?_⟩
  intro k hk τ hτ
  rw [hzero k τ hτ]
  exact hδ

/-- The full stable mesh statement is now reduced to three independent facts:
iteration of the one-step estimate, scalar geometric decay, and the trivial degree-zero
mesh calculation. -/
lemma universalSubdivisionMeshEventuallyBelow_of_powerDecay
    (hpow : UniversalSubdivisionMeshPowerBound)
    (hdecay : BarycentricContractionPowersTendToZero)
    (hzero : UniversalSubdivisionZeroMesh) :
    UniversalSubdivisionMeshEventuallyBelow := by
  intro n δ hδ
  cases n with
  | zero =>
      exact universalSubdivisionMeshEventuallyBelow_zero hzero δ hδ
  | succ n =>
      exact universalSubdivisionMeshEventuallyBelow_pos hpow hdecay (n + 1)
        (Nat.succ_pos n) δ hδ

/-- Bundle the exact three independent universal-domain facts required by the remaining
small-simplices analytic proof. -/
def UniversalSubdivisionDecayCore : Prop :=
  UniversalSubdivisionMeshPowerBound ∧
    BarycentricContractionPowersTendToZero ∧
    UniversalSubdivisionZeroMesh

lemma universalSubdivisionMeshEventuallyBelow_of_decayCore
    (h : UniversalSubdivisionDecayCore) :
    UniversalSubdivisionMeshEventuallyBelow :=
  universalSubdivisionMeshEventuallyBelow_of_powerDecay h.1 h.2.1 h.2.2





/-! ### §3s: isolate the actual homological closeout once every chain subdivides small -/

/-- Surjectivity of the small-homology inclusion is the easy half of the homological
small-simplices theorem.  We isolate it as a named target so the quotient proof can proceed
independently of injectivity. -/
def SmallHomologyInclusionSurjectiveFromSubdivision.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Set (Set X)),
    EveryChainEventuallySmall U →
    ∀ n, Function.Surjective (smallHomologyInclusion (X := X) U n)

/-- Injectivity is the second quotient argument: if a small cycle bounds in the full
complex, subdivide a chosen bounding chain until that chain is small and use
`iterateSubdivide_cycle_difference_mem_boundaries_succ` to compare classes. -/
def SmallHomologyInclusionInjectiveFromSubdivision.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Set (Set X)),
    EveryChainEventuallySmall U →
    ∀ n, Function.Injective (smallHomologyInclusion (X := X) U n)

lemma smallChainsComputeHomology_of_subdivision_closeout.{u}
    (hsurj : SmallHomologyInclusionSurjectiveFromSubdivision.{u})
    (hinj : SmallHomologyInclusionInjectiveFromSubdivision.{u})
    {X : Type u} [TopologicalSpace X] (U : Set (Set X))
    (hsmall : EveryChainEventuallySmall U) :
    SmallChainsComputeHomology U := by
  intro n
  exact ⟨hinj U hsmall n, hsurj U hsmall n⟩


/-! ### §3t: make the closeout DAG explicit so solved lanes compose without serialization -/





/-! ### §3: attack the actual analytic stubs before asking for diagnostics -/

/-- Actual proof attempt for the scalar geometric-decay stub. -/
lemma barycentricContractionPowersTendToZero_holds :
    BarycentricContractionPowersTendToZero := by
  intro n hn δ hδ
  have hnonneg : 0 ≤ barycentricContraction n :=
    barycentricContraction_nonneg n
  have hlt : barycentricContraction n < 1 :=
    barycentricContraction_lt_one n
  have ht :
      Filter.Tendsto (fun k : ℕ => (barycentricContraction n) ^ k)
        Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      (barycentricContraction n) ^ k < δ := by
    have hIio : Set.Iio δ ∈ nhds (0 : ℝ) := Iio_mem_nhds hδ
    exact ht.eventually hIio
  rcases (Filter.eventually_atTop.1 hev) with ⟨m, hm⟩
  exact ⟨m, fun k hk => hm k hk⟩


/-- Actual proof attempt for the degree-zero universal-mesh stub.  The domain simplex
`stdSimplex ℝ (Fin 1)` is a subsingleton, hence every singular 0-simplex has singleton
range and diameter zero; the support hypothesis is irrelevant. -/
lemma universalSubdivisionZeroMesh_holds :
    UniversalSubdivisionZeroMesh := by
  intro k τ hτ
  unfold simplexDiam
  have hrange : Set.range τ = {τ default} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      simp only [Set.mem_singleton_iff]
      congr 1
      exact Subsingleton.elim s default
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨default, rfl⟩
  rw [hrange]
  simp


/-- Two of the three universal-domain decay lanes are now discharged by actual proofs;
only the iterated support power estimate remains combinatorial. -/
lemma universalSubdivisionMeshEventuallyBelow_of_powerBound
    (hpow : UniversalSubdivisionMeshPowerBound) :
    UniversalSubdivisionMeshEventuallyBelow := by
  exact universalSubdivisionMeshEventuallyBelow_of_powerDecay hpow
    barycentricContractionPowersTendToZero_holds
    universalSubdivisionZeroMesh_holds

/-! ### §3: attack the actual power-bound induction rather than introducing another stub -/


/-!
Proof note (§3 power-bound, formalization-removed a doomed proof): the earlier development
`universalSubdivisionMeshPowerBound_of_parent` attempt was removed.  Extracting a singular
parent `σ` and asking `simplexDiam τ ≤ barycentricContraction n * simplexDiam σ` is false
for a general continuous `σ` (image diameter does not contract under one `subdivide`),
so that induction cannot close at its `hlocal` step.  Prove `UniversalSubdivisionMeshPowerBound`
entirely in the affine world instead: every generator of `iterateSubdivide n k (single id 1)`
is `linRealize` of a `k`-fold `linSubdivide` child; induct on `k` at the `linSubdivide`
level using `universalSubdivision_linear_child_mesh_le` (mesh contracts by
`barycentricContraction n` per linear step), then realize.  `SubdivideSupportHasParent`
above is kept as a possibly-useful support-extraction interface.
-/

/-! ### §3: close the two already-attacked analytic stubs into the named core -/

/-- The scalar and degree-zero pieces of the universal decay core are no longer
interfaces: they have concrete proofs. -/
lemma universalSubdivisionDecayCore_of_powerBound
    (hpow : UniversalSubdivisionMeshPowerBound) :
    UniversalSubdivisionDecayCore := by
  exact ⟨hpow, barycentricContractionPowersTendToZero_holds,
    universalSubdivisionZeroMesh_holds⟩

/-- Consequently the only remaining universal-domain analytic obligation is the actual
iterated affine mesh power bound. -/
lemma universalSubdivisionMeshEventuallyBelow_of_powerBound'
    (hpow : UniversalSubdivisionMeshPowerBound) :
    UniversalSubdivisionMeshEventuallyBelow :=
  universalSubdivisionMeshEventuallyBelow_of_decayCore
    (universalSubdivisionDecayCore_of_powerBound hpow)

/-! ### §3: attack the iteration at the affine-chain support level -/

/-- Exact affine iteration used to avoid the false claim that subdivision contracts the
image diameter of an arbitrary continuous singular simplex. -/
noncomputable def iterateLinSubdivide {m n : ℕ}
    (k : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (m + 1)))) :
    LinChain n (stdSimplex ℝ (Fin (m + 1))) :=
  (linSubdivide (m := m) n)^[k] c

@[simp] lemma iterateLinSubdivide_zero {m n : ℕ}
    (c : LinChain n (stdSimplex ℝ (Fin (m + 1)))) :
    iterateLinSubdivide 0 c = c := by
  rfl

@[simp] lemma iterateLinSubdivide_succ {m n k : ℕ}
    (c : LinChain n (stdSimplex ℝ (Fin (m + 1)))) :
    iterateLinSubdivide (k + 1) c =
      linSubdivide (m := m) n (iterateLinSubdivide k c) := by
  unfold iterateLinSubdivide
  exact Function.iterate_succ_apply' _ k c

/-- The genuine affine induction target: every generator after `k` linear subdivision
steps has mesh at most `q^k` in the universal standard simplex. -/
def UniversalLinearSubdivisionMeshPowerBound : Prop :=
  ∀ (n k : ℕ)
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    child ∈ (iterateLinSubdivide k
      (Finsupp.single (linStdVertices n) 1)).support →
    Metric.diam (Set.range child) ≤ (barycentricContraction n) ^ k


/-! ### §3-A: expose the exact affine-natural one-step theorem needed by iteration -/

/-- This is the true affine-natural strengthening of the already-proved universal
one-step estimate.  Unlike the discarded singular-simplex contraction claim, this
statement is affine and is mathematically valid: barycentric subdivision contracts the
mesh of any affine simplex by the same dimension-dependent factor. -/
def AffineNaturalSubdivisionChildMeshBound : Prop :=
  ∀ (n : ℕ)
    (parent child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    child ∈ (linSubdivide (m := n) n (Finsupp.single parent 1)).support →
    Metric.diam (Set.range child) ≤
      barycentricContraction n * Metric.diam (Set.range parent)

/-- The universal one-step theorem is the standard-simplex specialization of the
affine-natural target. -/
lemma universal_oneStep_of_affineNatural
    (h : AffineNaturalSubdivisionChildMeshBound) {n : ℕ}
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (hchild : child ∈ (linSubdivide (m := n) n
      (Finsupp.single (linStdVertices n) 1)).support) :
    Metric.diam (Set.range child) ≤
      barycentricContraction n * Metric.diam (Set.range (linStdVertices n)) :=
  h n (linStdVertices n) child hchild

/-! A support-parent extraction statement for one linear subdivision step. -/
def LinSubdivideSupportHasParent : Prop :=
  ∀ (n : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1))))
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    child ∈ (linSubdivide (m := n) n c).support →
    ∃ parent ∈ c.support,
      child ∈ (linSubdivide (m := n) n (Finsupp.single parent 1)).support


/-! ### §3-B: the induction theorem once the two genuine one-step ingredients exist -/

/-- The affine iteration closes formally from parent extraction plus the affine-natural
one-step estimate.  This theorem is intentionally stated as the next proof operation,
rather than pretending the support parent is definitionally visible. -/
def AffineIterationFromOneStep : Prop :=
  AffineNaturalSubdivisionChildMeshBound →
  LinSubdivideSupportHasParent →
  UniversalLinearSubdivisionMeshPowerBound


/-! ### §3: isolate affine naturality as an explicit map, then reuse the standard proof -/

/-!
Proof note (§3 affine naturality): the earlier development `linSimplexAffineEval` helper was
removed -- it multiplied a `LinearMap` by a scalar and applied `LinearMap.proj i` to a
single index.  Do the affine-natural one-step bound coefficientwise on the existing
coordinate-valued `LinSimplex` representation instead of via a library affine-map API.
-/

/-- Zero-sum coefficient combinations of parent vertices are controlled by the parent's
diameter once their positive/negative mass is normalized.  This is the metric algebra
needed to generalize the standard-simplex nested-barycenter estimate. -/
def ParentVertexZeroSumDiameterBound : Prop :=
  ∀ (n : ℕ) (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : Fin (n + 1) → ℝ),
    (∑ i, a i) = 0 →
    (∑ i, |a i|) ≤ 2 →
    ‖∑ i, a i • (parent i : Fin (n + 1) → ℝ)‖ ≤ Metric.diam (Set.range parent)

/-! Support extraction can be consumed independently of the metric proof. -/
def UniversalLinearSubdivisionMeshPowerBoundFrom
    (hone : AffineNaturalSubdivisionChildMeshBound)
    (hparent : LinSubdivideSupportHasParent) : Prop :=
  UniversalLinearSubdivisionMeshPowerBound


/-! ### §3 support extraction: contrapositive evaluation statement -/
def LinSubdivideAbsentFromAllParents : Prop :=
  ∀ (n : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1))))
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    (∀ parent ∈ c.support,
      child ∉ (linSubdivide (m := n) n (Finsupp.single parent 1)).support) →
    child ∉ (linSubdivide (m := n) n c).support

lemma linSubdivideSupportHasParent_of_absence
    (habs : LinSubdivideAbsentFromAllParents) :
    LinSubdivideSupportHasParent := by
  intro n c child hchild
  by_contra h
  push_neg at h
  exact habs n c child h hchild

/-! ### §3 scalar contraction: exact arithmetic targets -/
def NestedUniformCoefficientScalarBound : Prop :=
  ∀ (n r s : ℕ), 0 < n → 1 ≤ r → r ≤ s → s ≤ n + 1 →
    ((s : ℝ) - r) / s ≤ barycentricContraction n

def NestedUniformCoefficientsL1Bound : Prop :=
  ∀ (n r s : ℕ), 1 ≤ r → r ≤ s → s ≤ n + 1 →
    2 * ((s : ℝ) - r) / s ≤ 2 * barycentricContraction n

/-! ### §3-A1: support extraction — reduce the desired existential to evaluation-zero -/

/-- The exact contrapositive evaluation fact behind support-parent extraction. -/
def LinSubdivideAbsentEvaluation : Prop :=
  ∀ (n : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1))))
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    (∀ parent ∈ c.support,
      (linSubdivide (m := n) n (Finsupp.single parent 1)) child = 0) →
    (linSubdivide (m := n) n c) child = 0

lemma linSubdivideAbsentFromAllParents_of_evaluation
    (heval : LinSubdivideAbsentEvaluation) :
    LinSubdivideAbsentFromAllParents := by
  intro n c child hparents
  rw [Finsupp.mem_support_iff, not_ne_iff]
  apply heval n c child
  intro parent hparent
  rw [← not_ne_iff, ← Finsupp.mem_support_iff]
  exact hparents parent hparent

lemma linSubdivideSupportHasParent_of_evaluation
    (heval : LinSubdivideAbsentEvaluation) :
    LinSubdivideSupportHasParent :=
  linSubdivideSupportHasParent_of_absence
    (linSubdivideAbsentFromAllParents_of_evaluation heval)


/-! ### §3-A2: scalar coefficient estimate — independent arithmetic lane -/

/-- Cross-multiplied arithmetic form of the nested-face coefficient estimate. -/
def NestedCoefficientCrossMulBound : Prop :=
  ∀ (n r s : ℕ), 1 ≤ r → r ≤ s → s ≤ n + 1 →
    (s - r) * (n + 1) ≤ n * s

lemma nestedCoefficientCrossMulBound_holds :
    NestedCoefficientCrossMulBound := by
  intro n r s hr hrs hs
  have hd : s - r ≤ n * r :=
    (show s - r ≤ n by omega).trans (Nat.le_mul_of_pos_right n (by omega))
  have hs' : r + (s - r) = s := by omega
  calc (s - r) * (n + 1)
      = (s - r) * n + (s - r) := by ring
    _ ≤ (s - r) * n + n * r := by omega
    _ = n * (r + (s - r)) := by ring
    _ = n * s := by rw [hs']


/-! ### §3-A3: package the metric bottleneck in coefficient form -/

/-- A normalized zero-sum affine coefficient vector controls a parent-vertex combination
by the parent diameter.  This is deliberately exactly the earlier development metric target. -/
def ParentVertexDiameterEstimate : Prop :=
  ParentVertexZeroSumDiameterBound

/-- Once the coefficient estimate and parent-diameter estimate are available, the only
remaining §3 geometric step is extraction of the two nested face coefficient vectors. -/
-- Proof note: Need uniform coefficients for arbitrary parent face data and their nested L1 bound before this declaration.
def NestedFaceCoefficientPackage : Prop :=
  ∀ (n : ℕ)
    (parent child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    child ∈ (linSubdivide (m := n) n (Finsupp.single parent 1)).support →
    ∀ p ∈ Set.range child, ∀ q ∈ Set.range child,
      ∃ a : Fin (n + 1) → ℝ,
        (∑ i, a i) = 0 ∧
        (∑ i, |a i|) ≤ 2 * barycentricContraction n ∧
        p - q = ∑ i, a i • (parent i : Fin (n + 1) → ℝ)


/-! ### §3-A4: iteration is a separate Finsupp/support induction job -/



/-! ### §3-A2: close the scalar lane rather than leaving it as a request -/

lemma nestedUniformCoefficientScalarBound_holds :
    NestedUniformCoefficientScalarBound := by
  intro n r s hn hr hrs hs
  have hsposN : 0 < s := by omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast hsposN
  have hn1pos : (0 : ℝ) < n + 1 := by positivity
  unfold barycentricContraction
  rw [div_le_div_iff₀ hspos hn1pos]
  have hnat := nestedCoefficientCrossMulBound_holds n r s hr hrs hs
  exact_mod_cast hnat

lemma nestedUniformCoefficientsL1Bound_holds :
    NestedUniformCoefficientsL1Bound := by
  intro n r s hr hrs hs
  by_cases hn : n = 0
  · subst n
    have hrs1 : r = 1 := by omega
    have hss1 : s = 1 := by omega
    subst r
    subst s
    norm_num [barycentricContraction]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have h := nestedUniformCoefficientScalarBound_holds n r s hnpos hr hrs hs
    rw [mul_div_assoc]
    linarith

/-! ### §3-A1: expose a coefficient-wise linearity lemma as the only support target -/

def LinSubdivideSingleCoefficientScaling : Prop :=
  ∀ (n : ℕ)
    (parent child : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : ℤ),
    (linSubdivide (m := n) n (Finsupp.single parent a)) child =
      a * (linSubdivide (m := n) n (Finsupp.single parent 1)) child

def LinSubdivideFiniteExpansion : Prop :=
  ∀ (n : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1))))
    (child : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    (linSubdivide (m := n) n c) child =
      ∑ parent ∈ c.support,
        c parent * (linSubdivide (m := n) n (Finsupp.single parent 1)) child

lemma linSubdivideAbsentEvaluation_of_finiteExpansion
    (hexpand : LinSubdivideFiniteExpansion) :
    LinSubdivideAbsentEvaluation := by
  intro n c child hzero
  rw [hexpand n c child]
  apply Finset.sum_eq_zero
  intro parent hparent
  simp [hzero parent hparent]


/-! ### §3-A3: split the metric lemma into a standard convex-hull diameter fact -/


def ConvexHullRangeDiameterNoIncrease : Prop :=
  ∀ (n : ℕ) (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    Metric.diam (convexHull ℝ (Set.range (fun i => (parent i : Fin (n + 1) → ℝ)))) ≤
      Metric.diam (Set.range (fun i => (parent i : Fin (n + 1) → ℝ)))

/-- Mathlib proves the stronger equality that taking a real convex hull preserves diameter. -/
lemma convexHullRangeDiameterNoIncrease_holds :
    ConvexHullRangeDiameterNoIncrease := by
  intro n parent
  exact le_of_eq (convexHull_diam
    (Set.range (fun i => (parent i : Fin (n + 1) → ℝ))))


/-! ### §3-A1: finite linear expansion of `linSubdivide` -/

lemma linSubdivideSingleCoefficientScaling_holds :
    LinSubdivideSingleCoefficientScaling := by
  intro n parent child a
  have hsingle :
      Finsupp.single parent a =
        a • Finsupp.single parent (1 : ℤ) := by
    simp [Finsupp.smul_single']
  rw [hsingle, map_smul]
  rfl

lemma linSubdivideFiniteExpansion_holds :
    LinSubdivideFiniteExpansion := by
  intro n c child
  classical
  calc
    (linSubdivide (m := n) n c) child
        = (linSubdivide (m := n) n
            (∑ parent ∈ c.support, Finsupp.single parent (c parent))) child := by
            congr 2
            exact (Finsupp.sum_single c).symm
    _ = ∑ parent ∈ c.support,
          (linSubdivide (m := n) n (Finsupp.single parent (c parent))) child := by
          simp only [map_sum, Finsupp.finsetSum_apply]
    _ = ∑ parent ∈ c.support,
          c parent * (linSubdivide (m := n) n
            (Finsupp.single parent 1)) child := by
          apply Finset.sum_congr rfl
          intro parent hparent
          have hs := linSubdivideSingleCoefficientScaling_holds
            n parent child (c parent)
          simpa [smul_eq_mul] using hs

lemma linSubdivideAbsentEvaluation_holds :
    LinSubdivideAbsentEvaluation :=
  linSubdivideAbsentEvaluation_of_finiteExpansion
    linSubdivideFiniteExpansion_holds

lemma linSubdivideAbsentFromAllParents_holds :
    LinSubdivideAbsentFromAllParents :=
  linSubdivideAbsentFromAllParents_of_evaluation
    linSubdivideAbsentEvaluation_holds

lemma linSubdivideSupportHasParent_holds :
    LinSubdivideSupportHasParent :=
  linSubdivideSupportHasParent_of_evaluation
    linSubdivideAbsentEvaluation_holds


/-! ### §3-A3 and §9-B: keep the hard geometric fronts live -/


/-! ### §3: consume completed support + scalar lanes, leaving only two genuine metric facts -/

/-- Support extraction is now a theorem, a proved theorem. -/
lemma linSubdivideSupportHasParent_ready :
    LinSubdivideSupportHasParent :=
  linSubdivideSupportHasParent_holds

/-- The scalar nested-face contraction is now a theorem, a proved theorem. -/
lemma nestedUniformCoefficientScalarBound_ready :
    NestedUniformCoefficientScalarBound :=
  nestedUniformCoefficientScalarBound_holds

lemma nestedUniformCoefficientsL1Bound_ready :
    NestedUniformCoefficientsL1Bound :=
  nestedUniformCoefficientsL1Bound_holds



/-! ### §3 metric-A: construct normalized positive/negative masses explicitly -/

/-- Positive and negative parts of a real coefficient. -/
def coeffPos (x : ℝ) : ℝ := max x 0
def coeffNeg (x : ℝ) : ℝ := max (-x) 0

lemma coeff_eq_pos_sub_neg (x : ℝ) :
    x = coeffPos x - coeffNeg x := by
  unfold coeffPos coeffNeg
  rcases le_total 0 x with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · have hx' : x ≤ 0 := hx
    simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]

lemma coeff_abs_eq_pos_add_neg (x : ℝ) :
    |x| = coeffPos x + coeffNeg x := by
  unfold coeffPos coeffNeg
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · rw [abs_of_nonpos hx]
    simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

/-- Zero total sum forces equal positive and negative masses. -/
lemma coeffPos_sum_eq_coeffNeg_sum
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hzero : ∑ i, a i = 0) :
    (∑ i, coeffPos (a i)) = ∑ i, coeffNeg (a i) := by
  have hrepr :
      (∑ i, a i) =
        (∑ i, coeffPos (a i)) - (∑ i, coeffNeg (a i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => coeff_eq_pos_sub_neg (a i))
  linarith

/-- L1 mass at most two forces each one-sided mass at most one. -/
lemma coeffPos_sum_le_one
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hzero : ∑ i, a i = 0)
    (hl1 : (∑ i, |a i|) ≤ 2) :
    (∑ i, coeffPos (a i)) ≤ 1 := by
  have heq := coeffPos_sum_eq_coeffNeg_sum a hzero
  have habs :
      (∑ i, |a i|) =
        (∑ i, coeffPos (a i)) + (∑ i, coeffNeg (a i)) := by
    simp_rw [coeff_abs_eq_pos_add_neg]
    rw [Finset.sum_add_distrib]
  linarith


/-! ### §3 metric-B: make face coefficient vectors explicit -/

/-- Uniform coefficient vector on the selected face encoded by `LinFaceBarycenterData`. -/
noncomputable def faceBarycenterCoeff {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) :
    Fin (n + 1) → ℝ :=
  fun j => if j ∈ Set.range d.f then ((d.k + 1 : ℕ) : ℝ)⁻¹ else 0

lemma faceBarycenterCoeff_nonneg {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) (j : Fin (n + 1)) :
    0 ≤ faceBarycenterCoeff d j := by
  unfold faceBarycenterCoeff
  split_ifs
  · positivity
  · exact le_rfl


/-! ### §3 metric-A: normalize the positive and negative masses -/

lemma coeffNeg_sum_le_one
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hzero : ∑ i, a i = 0)
    (hl1 : (∑ i, |a i|) ≤ 2) :
    (∑ i, coeffNeg (a i)) ≤ 1 := by
  rw [← coeffPos_sum_eq_coeffNeg_sum a hzero]
  exact coeffPos_sum_le_one a hzero hl1

lemma coeffPos_nonneg (x : ℝ) : 0 ≤ coeffPos x := by
  simp [coeffPos]

lemma coeffNeg_nonneg (x : ℝ) : 0 ≤ coeffNeg x := by
  simp [coeffNeg]

lemma coeffPos_sum_nonneg
    {n : ℕ} (a : Fin (n + 1) → ℝ) :
    0 ≤ ∑ i, coeffPos (a i) := by
  exact Finset.sum_nonneg fun _ _ => coeffPos_nonneg _

/-- When the common positive/negative mass is nonzero, positive normalization sums to 1. -/
lemma normalizedCoeffPos_sum_one
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hm : 0 < ∑ i, coeffPos (a i)) :
    ∑ i, coeffPos (a i) / (∑ j, coeffPos (a j)) = 1 := by
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hm)

/-- The corresponding negative normalization has the same denominator and also sums to 1. -/
lemma normalizedCoeffNeg_sum_one
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hzero : ∑ i, a i = 0)
    (hm : 0 < ∑ i, coeffPos (a i)) :
    ∑ i, coeffNeg (a i) / (∑ j, coeffPos (a j)) = 1 := by
  rw [← Finset.sum_div, ← coeffPos_sum_eq_coeffNeg_sum a hzero]
  exact div_self (ne_of_gt hm)

lemma normalizedCoeffPos_nonneg
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hm : 0 < ∑ i, coeffPos (a i)) (i : Fin (n + 1)) :
    0 ≤ coeffPos (a i) / (∑ j, coeffPos (a j)) := by
  exact div_nonneg (coeffPos_nonneg _) (le_of_lt hm)

lemma normalizedCoeffNeg_nonneg
    {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hm : 0 < ∑ i, coeffPos (a i)) (i : Fin (n + 1)) :
    0 ≤ coeffNeg (a i) / (∑ j, coeffPos (a j)) := by
  exact div_nonneg (coeffNeg_nonneg _) (le_of_lt hm)


/-! ### §3 metric-B: coefficient-vector elementary facts -/

lemma faceBarycenterCoeff_sum_one
    {n : ℕ} {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) :
    ∑ j, faceBarycenterCoeff d j = 1 := by
  classical
  have hcard : (Finset.univ.filter fun j : Fin (n + 1) => j ∈ Set.range d.f).card
      = d.k + 1 := by
    have himg : (Finset.univ.filter fun j : Fin (n + 1) => j ∈ Set.range d.f)
        = Finset.image d.f Finset.univ := by
      ext j
      simp [Set.mem_range, Finset.mem_image, eq_comm]
    rw [himg, Finset.card_image_of_injective _ d.inj, Finset.card_univ,
      Fintype.card_fin]
  unfold faceBarycenterCoeff
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero d.k)]


/-! ### §3 metric-A: explicit normalized convex-combination points -/

noncomputable def coeffPosPoint {n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) :=
  ∑ i, (coeffPos (a i) / (∑ j, coeffPos (a j))) •
    (parent i : Fin (n + 1) → ℝ)

noncomputable def coeffNegPoint {n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) :=
  ∑ i, (coeffNeg (a i) / (∑ j, coeffPos (a j))) •
    (parent i : Fin (n + 1) → ℝ)


/-- The original affine combination is common mass times the difference of normalized
positive and negative convex combinations. -/
lemma coeffCombination_eq_mass_smul_difference
    {n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : Fin (n + 1) → ℝ)
    (hzero : ∑ i, a i = 0)
    (hm : 0 < ∑ i, coeffPos (a i)) :
    (∑ i, a i • (parent i : Fin (n + 1) → ℝ)) =
      (∑ i, coeffPos (a i)) •
        (coeffPosPoint parent a - coeffNegPoint parent a) := by
  classical
  have hm0 : (∑ i, coeffPos (a i)) ≠ 0 := ne_of_gt hm
  have hmass := coeffPos_sum_eq_coeffNeg_sum a hzero
  simp only [coeffPosPoint, coeffNegPoint, smul_sub]
  rw [Finset.smul_sum, Finset.smul_sum]
  simp_rw [smul_smul]
  simp only [mul_div_cancel₀ _ hm0]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sub_smul]
  congr 1
  exact coeff_eq_pos_sub_neg (a i)


/-! ### §3 metric-B: expose coordinate equality and nested coefficient L1 as exact targets -/

/-- Face-barycenter coordinates agree with the explicit uniform coefficient vector. -/
def FaceBarycenterCoeffCoordinates : Prop :=
  ∀ (n : ℕ) (b : stdSimplex ℝ (Fin (n + 1)))
    (d : LinFaceBarycenterData (linStdVertices n) b)
    (j : Fin (n + 1)),
    b.1 j = faceBarycenterCoeff d j

private lemma nestedUniformFiniteSetL1_aux
    (n : ℕ) (S T : Finset (Fin (n + 1)))
    (hST : S ⊆ T) (hS : S.Nonempty) :
    (∑ j : Fin (n + 1),
      |(if j ∈ S then ((S.card : ℝ)⁻¹) else 0) -
       (if j ∈ T then ((T.card : ℝ)⁻¹) else 0)|) =
      2 * ((T.card : ℝ) - S.card) / T.card := by
  classical
  have hr : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hrs : (S.card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card hST
  have ht : (0 : ℝ) < T.card := lt_of_lt_of_le hr hrs
  have hinv : (T.card : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ :=
    (inv_le_inv₀ ht hr).2 hrs
  have hpoint : ∀ j : Fin (n + 1),
      |(if j ∈ S then ((S.card : ℝ)⁻¹) else 0) -
       (if j ∈ T then ((T.card : ℝ)⁻¹) else 0)| =
      (if j ∈ S then (S.card : ℝ)⁻¹ - 2 * (T.card : ℝ)⁻¹ else 0) +
      (if j ∈ T then (T.card : ℝ)⁻¹ else 0) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [if_pos hj, if_pos (hST hj)]
      rw [abs_of_nonneg (sub_nonneg.mpr hinv)]
      ring
    · by_cases hk : j ∈ T
      · simp [hj, hk, abs_of_nonneg (le_of_lt (inv_pos.mpr ht))]
      · simp [hj, hk]
  have hSf : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
  have hTf : Finset.univ.filter (fun j => j ∈ T) = T := by ext j; simp
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    hSf, hTf]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp [ne_of_gt hr, ne_of_gt ht]
  <;> ring

/-- The exact coefficient estimate for two nested face barycenters. -/
def NestedFaceBarycenterCoeffL1 : Prop :=
  ∀ (n : ℕ)
    (b₁ b₂ : stdSimplex ℝ (Fin (n + 1)))
    (d₁ : LinFaceBarycenterData (linStdVertices n) b₁)
    (d₂ : LinFaceBarycenterData (linStdVertices n) b₂),
    Set.range d₁.f ⊆ Set.range d₂.f →
    (∑ j, |faceBarycenterCoeff d₁ j - faceBarycenterCoeff d₂ j|) ≤
      2 * barycentricContraction n

lemma nestedFaceBarycenterCoeffL1_holds : NestedFaceBarycenterCoeffL1 := by
  intro n b₁ b₂ d₁ d₂ hsub
  classical
  let S := Finset.univ.filter (fun j => j ∈ Set.range d₁.f)
  let T := Finset.univ.filter (fun j => j ∈ Set.range d₂.f)
  have hST : S ⊆ T := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsub (Finset.mem_filter.mp hj).2⟩
  have hS : S.Nonempty := ⟨d₁.f 0, by simp [S]⟩
  have card_face : ∀ {b : stdSimplex ℝ (Fin (n + 1))}
      (d : LinFaceBarycenterData (linStdVertices n) b),
      (Finset.univ.filter (fun j => j ∈ Set.range d.f)).card = d.k + 1 := by
    intro b d
    have heq : (Finset.univ.filter (fun j => j ∈ Set.range d.f)) =
        Finset.image d.f Finset.univ := by
      ext j
      simp [Set.mem_range, eq_comm]
    rw [heq, Finset.card_image_of_injective _ d.inj,
      Finset.card_univ, Fintype.card_fin]
  have hcS : S.card = d₁.k + 1 := card_face d₁
  have hcT : T.card = d₂.k + 1 := card_face d₂
  have heq := nestedUniformFiniteSetL1_aux n S T hST hS
  have hcoeff : (∑ j, |faceBarycenterCoeff d₁ j - faceBarycenterCoeff d₂ j|) =
      2 * ((T.card : ℝ) - S.card) / T.card := by
    convert heq using 1
    apply Finset.sum_congr rfl
    intro j hj
    have e1 : faceBarycenterCoeff d₁ j
        = if j ∈ S then ((S.card : ℝ)⁻¹) else 0 := by
      simp only [faceBarycenterCoeff, hcS, S, Finset.mem_filter, Finset.mem_univ, true_and]
    have e2 : faceBarycenterCoeff d₂ j
        = if j ∈ T then ((T.card : ℝ)⁻¹) else 0 := by
      simp only [faceBarycenterCoeff, hcT, T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e1, e2]
  rw [hcoeff]
  exact nestedUniformCoefficientsL1Bound_ready n S.card T.card
    (Finset.card_pos.mpr hS) (Finset.card_le_card hST)
    (by simpa using Finset.card_le_card (Finset.subset_univ T))


/-! ### §3 metric closeout: isolate exact two composition lemmas after both true stubs -/

/-!
Proof note (§3 metric closeout): the earlier development
`affineNaturalSubdivisionChildMeshBound_of_closeout` attempt was removed.  Its final step
`dist p q ≤ diam (range parent) ≤ barycentricContraction n * diam (range parent)` needs
`1 ≤ barycentricContraction n`, which is false: `ParentVertexDiameterEstimate` (=
`ParentVertexZeroSumDiameterBound`, bound `≤ diam`) loses the contraction factor.
Strengthen `ParentVertexDiameterEstimate` to the homogeneous form
  ‖Σ aᵢ • parentᵢ‖ ≤ (Σ |aᵢ| / 2) * diam (range parent)   under  Σ aᵢ = 0,
which the positive/negative-mass proof already supplies, and then this composition closes
via `hl1 : Σ |aᵢ| ≤ 2 * barycentricContraction n`.  Also fix `hcoeff` application order
(`hcoeff n parent child hchild p hp q hq`, not `... p q hp q hq`) and use
`Metric.diam_le_of_forall_dist_le (mul_nonneg …)`.
-/


/-! ### §3: replace the lossy parent-diameter target by the correct homogeneous theorem -/

/-- Correct homogeneous zero-sum diameter estimate.  This retains the coefficient mass
needed for barycentric contraction. -/
def HomogeneousParentVertexDiameterEstimate : Prop :=
  ∀ (n : ℕ)
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a : Fin (n + 1) → ℝ),
    (∑ i, a i) = 0 →
    ‖∑ i, a i • (parent i : Fin (n + 1) → ℝ)‖ ≤
      ((∑ i, |a i|) / 2) * Metric.diam (Set.range parent)

/-- The corrected homogeneous theorem implies the older coarse interface. -/
lemma parentVertexDiameterEstimate_of_homogeneous
    (hhom : HomogeneousParentVertexDiameterEstimate) :
    ParentVertexDiameterEstimate := by
  intro n parent a hzero hl1
  have hdiam : 0 ≤ Metric.diam (Set.range parent) := Metric.diam_nonneg
  calc
    ‖∑ i, a i • (parent i : Fin (n + 1) → ℝ)‖
        ≤ ((∑ i, |a i|) / 2) * Metric.diam (Set.range parent) :=
          hhom n parent a hzero
    _ ≤ 1 * Metric.diam (Set.range parent) := by
      apply mul_le_mul_of_nonneg_right _ hdiam
      linarith
    _ = Metric.diam (Set.range parent) := one_mul _

/-- With the homogeneous estimate, the affine child-mesh contraction is now a direct
composition with the coefficient package. -/
lemma affineNaturalSubdivisionChildMeshBound_of_homogeneous
    (hcoeff : NestedFaceCoefficientPackage)
    (hhom : HomogeneousParentVertexDiameterEstimate) :
    AffineNaturalSubdivisionChildMeshBound := by
  intro n parent child hchild
  have hbound :
      0 ≤ barycentricContraction n * Metric.diam (Set.range parent) :=
    mul_nonneg (barycentricContraction_nonneg n) Metric.diam_nonneg
  apply Metric.diam_le_of_forall_dist_le hbound
  intro p hp q hq
  rcases hcoeff n parent child hchild p hp q hq with
    ⟨a, hsum, hl1, hpq⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  refine le_trans (le_of_eq (congrArg norm hpq)) ?_
  calc
    ‖∑ i, a i • (parent i : Fin (n + 1) → ℝ)‖
        ≤ ((∑ i, |a i|) / 2) * Metric.diam (Set.range parent) :=
          hhom n parent a hsum
    _ ≤ barycentricContraction n * Metric.diam (Set.range parent) := by
      apply mul_le_mul_of_nonneg_right _ Metric.diam_nonneg
      linarith

/-! The corrected one-step theorem plus already-green support extraction is exactly what
the affine iteration theorem consumes. -/
lemma universalLinearSubdivisionMeshPowerBound_of_homogeneous
    (hcoeff : NestedFaceCoefficientPackage)
    (hhom : HomogeneousParentVertexDiameterEstimate)
    (hiter : AffineIterationFromOneStep) :
    UniversalLinearSubdivisionMeshPowerBound :=
  hiter
    (affineNaturalSubdivisionChildMeshBound_of_homogeneous hcoeff hhom)
    linSubdivideSupportHasParent_holds


/-! ### §3 metric-B: close the coordinate identification concretely -/

lemma faceBarycenterCoeffCoordinates_holds :
    FaceBarycenterCoeffCoordinates := by
  intro n b d j
  classical
  unfold faceBarycenterCoeff
  by_cases hmem : j ∈ Set.range d.f
  · rw [if_pos hmem]
    rcases hmem with ⟨a, ha⟩
    have h := linFaceBarycenterData_std_apply_of_mem d j a ha
    push_cast at h ⊢
    exact h
  · rw [if_neg hmem]
    apply linFaceBarycenterData_std_apply_of_not_mem d j
    intro a ha
    exact hmem ⟨a, ha⟩

/-- Cardinality of a face-barycenter support is exactly its indexing cardinality. -/
lemma faceBarycenterCoeff_support_card
    {n : ℕ} {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) :
    (Finset.univ.filter fun j : Fin (n + 1) => j ∈ Set.range d.f).card =
      d.k + 1 := by
  classical
  have himg :
      (Finset.univ.filter fun j : Fin (n + 1) => j ∈ Set.range d.f) =
        Finset.image d.f Finset.univ := by
    ext j
    simp [Set.mem_range, Finset.mem_image, eq_comm]
  rw [himg, Finset.card_image_of_injective _ d.inj, Finset.card_univ,
    Fintype.card_fin]


/-! ### §3 metric-A: expose the exact convex-combination diameter sublemma -/

/-- Any two finite convex combinations of the same finite vertex set are no farther
apart than the diameter of that vertex set. -/
def FiniteConvexCombinationDiameterBound : Prop :=
  ∀ (n : ℕ)
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a b : Fin (n + 1) → ℝ),
    (∀ i, 0 ≤ a i) →
    (∀ i, 0 ≤ b i) →
    (∑ i, a i) = 1 →
    (∑ i, b i) = 1 →
    ‖(∑ i, a i • (parent i : Fin (n + 1) → ℝ)) -
      (∑ i, b i • (parent i : Fin (n + 1) → ℝ))‖ ≤
      Metric.diam (Set.range parent)

/-- The convex-combination bound is exactly sufficient for the homogeneous theorem. -/
lemma homogeneousParentVertexDiameterEstimate_of_convex
    (hconv : FiniteConvexCombinationDiameterBound) :
    HomogeneousParentVertexDiameterEstimate := by
  intro n parent a hzero
  let m : ℝ := ∑ i, coeffPos (a i)
  have hmnonneg : 0 ≤ m := by
    dsimp [m]
    exact coeffPos_sum_nonneg a
  have hmassneg :
      (∑ i, coeffNeg (a i)) = m := by
    dsimp [m]
    exact (coeffPos_sum_eq_coeffNeg_sum a hzero).symm
  have habs :
      (∑ i, |a i|) = 2 * m := by
    have h :=
      calc
        (∑ i, |a i|)
            = (∑ i, coeffPos (a i)) + (∑ i, coeffNeg (a i)) := by
                simp_rw [coeff_abs_eq_pos_add_neg]
                rw [Finset.sum_add_distrib]
        _ = m + m := by simp [m, hmassneg]
        _ = 2 * m := by ring
    exact h
  by_cases hm0 : m = 0
  · have hposzero : ∀ i, coeffPos (a i) = 0 := by
      intro i
      have hle : coeffPos (a i) ≤ m := by
        dsimp [m]
        exact Finset.single_le_sum
          (fun j _ => coeffPos_nonneg (a j)) (Finset.mem_univ i)
      linarith [coeffPos_nonneg (a i)]
    have hnegzero : ∀ i, coeffNeg (a i) = 0 := by
      intro i
      have hsum : ∑ j, coeffNeg (a j) = 0 := by simpa [hm0] using hmassneg
      have hle : coeffNeg (a i) ≤ ∑ j, coeffNeg (a j) :=
        Finset.single_le_sum
          (fun j _ => coeffNeg_nonneg (a j)) (Finset.mem_univ i)
      linarith [coeffNeg_nonneg (a i)]
    have hazero : ∀ i, a i = 0 := by
      intro i
      rw [coeff_eq_pos_sub_neg (a i), hposzero i, hnegzero i]
      ring
    simp [hazero]
  · have hmpos : 0 < m := lt_of_le_of_ne hmnonneg (Ne.symm hm0)
    let ap : Fin (n + 1) → ℝ := fun i => coeffPos (a i) / m
    let an : Fin (n + 1) → ℝ := fun i => coeffNeg (a i) / m
    have hapnonneg : ∀ i, 0 ≤ ap i := by
      intro i
      exact div_nonneg (coeffPos_nonneg _) (le_of_lt hmpos)
    have hannnonneg : ∀ i, 0 ≤ an i := by
      intro i
      exact div_nonneg (coeffNeg_nonneg _) (le_of_lt hmpos)
    have hapsum : ∑ i, ap i = 1 := by
      dsimp [ap, m]
      rw [← Finset.sum_div]
      exact div_self hm0
    have hansum : ∑ i, an i = 1 := by
      dsimp [an]
      rw [← Finset.sum_div, hmassneg]
      exact div_self hm0
    have hdiam := hconv n parent ap an hapnonneg hannnonneg hapsum hansum
    have hreconstruct :
        (∑ i, a i • (parent i : Fin (n + 1) → ℝ)) =
          m •
            ((∑ i, ap i • (parent i : Fin (n + 1) → ℝ)) -
             (∑ i, an i • (parent i : Fin (n + 1) → ℝ))) := by
      dsimp [ap, an]
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
      simp_rw [smul_smul]
      simp only [mul_div_cancel₀ _ hm0]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← sub_smul]
      congr 1
      exact coeff_eq_pos_sub_neg (a i)
    rw [hreconstruct, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmnonneg, habs]
    have : (2 * m) / 2 = m := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hdiam hmnonneg


/-! ### §3 metric-A: reduce the remaining finite-convex theorem to two earlier honest facts -/



/-! ### §3 metric-B: isolate the exact finite-sum identity for nested uniform supports -/

/-- Pure finite-set form of the L1 identity for two nested uniform distributions. -/
def NestedUniformFiniteSetL1Exact : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin (n + 1))),
    S ⊆ T →
    S.Nonempty →
    (∑ j : Fin (n + 1),
      |(if j ∈ S then ((S.card : ℝ)⁻¹) else 0) -
       (if j ∈ T then ((T.card : ℝ)⁻¹) else 0)|) =
      2 * ((T.card : ℝ) - S.card) / T.card

lemma nestedUniformFiniteSetL1Exact_holds : NestedUniformFiniteSetL1Exact := by
  exact nestedUniformFiniteSetL1_aux


/-! ### §3 metric-B: finite nested-uniform arithmetic, with the support split explicit -/

/-- On the smaller support the absolute difference of the two uniform weights has the
expected nonnegative value. -/
lemma nestedUniform_abs_on_small
    {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    |((r : ℝ)⁻¹) - (s : ℝ)⁻¹| =
      (r : ℝ)⁻¹ - (s : ℝ)⁻¹ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le hr hrs
  have hle : (s : ℝ)⁻¹ ≤ (r : ℝ)⁻¹ := by
    rw [inv_le_inv₀ hs' hr']
    exact_mod_cast hrs
  rw [abs_of_nonneg (by linarith)]

/-- On the larger-only support the absolute difference is just the larger uniform
weight. -/
lemma nestedUniform_abs_on_large_only
    {s : ℕ} (hs : 0 < s) :
    |(0 : ℝ) - (s : ℝ)⁻¹| = (s : ℝ)⁻¹ := by
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ)⁻¹)]


/-! ### §3 metric-A: avoid convex-hull API by an explicit double-sum estimate -/

/-- Algebraic identity expressing the difference of two affine combinations as the
double weighted sum of pairwise vertex differences. -/
def ConvexCombinationDifferenceDoubleSum : Prop :=
  ∀ (n : ℕ)
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a b : Fin (n + 1) → ℝ),
    (∑ i, a i) = 1 →
    (∑ i, b i) = 1 →
    (∑ i, a i • (parent i : Fin (n + 1) → ℝ)) -
      (∑ j, b j • (parent j : Fin (n + 1) → ℝ)) =
      ∑ i, ∑ j, (a i * b j) •
        ((parent i : Fin (n + 1) → ℝ) -
         (parent j : Fin (n + 1) → ℝ))

/-- Pairwise parent differences are bounded by the parent diameter. -/
lemma parent_pair_norm_le_diam
    {n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (i j : Fin (n + 1)) :
    ‖(parent i : Fin (n + 1) → ℝ) -
      (parent j : Fin (n + 1) → ℝ)‖ ≤
      Metric.diam (Set.range parent) := by
  rw [← dist_eq_norm,
    show dist ((parent i : Fin (n + 1) → ℝ)) ((parent j : Fin (n + 1) → ℝ))
      = dist (parent i) (parent j) from rfl]
  exact Metric.dist_le_diam_of_mem
    (Set.finite_range parent).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩


/-! ### §3 metric-A: prove the double-sum identity before touching norm estimates -/

lemma convexCombinationDifferenceDoubleSum_holds :
    ConvexCombinationDifferenceDoubleSum := by
  intro n parent a b ha hb
  classical
  calc
    (∑ i, a i • (parent i : Fin (n + 1) → ℝ)) -
        (∑ j, b j • (parent j : Fin (n + 1) → ℝ))
        =
      (∑ i, a i • (parent i : Fin (n + 1) → ℝ)) -
        (∑ i, a i •
          (∑ j, b j • (parent j : Fin (n + 1) → ℝ))) := by
            congr 1
            rw [← Finset.sum_smul, ha, one_smul]
    _ =
      ∑ i, a i •
        ((parent i : Fin (n + 1) → ℝ) -
          (∑ j, b j • (parent j : Fin (n + 1) → ℝ))) := by
            simp_rw [smul_sub]
            rw [Finset.sum_sub_distrib]
    _ =
      ∑ i, a i •
        (∑ j, b j •
          ((parent i : Fin (n + 1) → ℝ) -
           (parent j : Fin (n + 1) → ℝ))) := by
            apply Finset.sum_congr rfl
            intro i hi
            congr 1
            have hconst :
                ∑ j, b j • (parent i : Fin (n + 1) → ℝ) =
                  (parent i : Fin (n + 1) → ℝ) := by
              rw [← Finset.sum_smul, hb, one_smul]
            simp_rw [smul_sub]
            rw [Finset.sum_sub_distrib, hconst]
    _ =
      ∑ i, ∑ j, (a i * b j) •
        ((parent i : Fin (n + 1) → ℝ) -
         (parent j : Fin (n + 1) → ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [smul_smul]


/-- Direct weighted double-sum norm estimate. -/
def ConvexCombinationDoubleSumNormBound : Prop :=
  ∀ (n : ℕ)
    (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1))))
    (a b : Fin (n + 1) → ℝ),
    (∀ i, 0 ≤ a i) →
    (∀ i, 0 ≤ b i) →
    (∑ i, a i) = 1 →
    (∑ i, b i) = 1 →
    ‖∑ i, ∑ j, (a i * b j) •
        ((parent i : Fin (n + 1) → ℝ) -
         (parent j : Fin (n + 1) → ℝ))‖ ≤
      Metric.diam (Set.range parent)

lemma finiteConvexCombinationDiameterBound_of_doubleSum
    (hdouble : ConvexCombinationDoubleSumNormBound) :
    FiniteConvexCombinationDiameterBound := by
  intro n parent a b ha hb hasa hasb
  rw [convexCombinationDifferenceDoubleSum_holds n parent a b hasa hasb]
  exact hdouble n parent a b ha hb hasa hasb


/-! ### §3 metric-B: package the support Finsets used by face barycenters -/

noncomputable def faceBarycenterSupportFinset {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => j ∈ Set.range d.f

lemma faceBarycenterSupportFinset_card {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b) :
    (faceBarycenterSupportFinset d).card = d.k + 1 :=
  faceBarycenterCoeff_support_card d

lemma faceBarycenterCoeff_eq_supportIndicator {n : ℕ}
    {b : stdSimplex ℝ (Fin (n + 1))}
    (d : LinFaceBarycenterData (linStdVertices n) b)
    (j : Fin (n + 1)) :
    faceBarycenterCoeff d j =
      if j ∈ faceBarycenterSupportFinset d
      then (((faceBarycenterSupportFinset d).card : ℝ)⁻¹)
      else 0 := by
  classical
  unfold faceBarycenterCoeff faceBarycenterSupportFinset
  rw [faceBarycenterCoeff_support_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]


/-! ### §3 metric-A: direct weighted norm estimate -/

lemma convexCombinationDoubleSumNormBound_holds :
    ConvexCombinationDoubleSumNormBound := by
  intro n parent a b ha hb hasa hasb
  classical
  calc
    ‖∑ i, ∑ j, (a i * b j) •
        ((parent i : Fin (n + 1) → ℝ) -
         (parent j : Fin (n + 1) → ℝ))‖
        ≤ ∑ i, ‖∑ j, (a i * b j) •
            ((parent i : Fin (n + 1) → ℝ) -
             (parent j : Fin (n + 1) → ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖(a i * b j) •
            ((parent i : Fin (n + 1) → ℝ) -
             (parent j : Fin (n + 1) → ℝ))‖ := by
          apply Finset.sum_le_sum
          intro i hi
          exact norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (a i * b j) * Metric.diam (Set.range parent) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha i) (hb j))]
          exact mul_le_mul_of_nonneg_left (parent_pair_norm_le_diam parent i j)
            (mul_nonneg (ha i) (hb j))
    _ = Metric.diam (Set.range parent) := by
          have hfac :
              ∑ i, ∑ j, (a i * b j) * Metric.diam (Set.range parent)
                = (∑ i, ∑ j, a i * b j) * Metric.diam (Set.range parent) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
          rw [hfac]
          have hsum : (∑ i, ∑ j, a i * b j) = 1 := by
            simp_rw [← Finset.mul_sum, hasb, mul_one]
            exact hasa
          rw [hsum, one_mul]

lemma finiteConvexCombinationDiameterBound_holds :
    FiniteConvexCombinationDiameterBound :=
  finiteConvexCombinationDiameterBound_of_doubleSum
    convexCombinationDoubleSumNormBound_holds

lemma homogeneousParentVertexDiameterEstimate_holds :
    HomogeneousParentVertexDiameterEstimate :=
  homogeneousParentVertexDiameterEstimate_of_convex
    finiteConvexCombinationDiameterBound_holds

lemma parentVertexDiameterEstimate_holds : ParentVertexDiameterEstimate :=
  parentVertexDiameterEstimate_of_homogeneous
    homogeneousParentVertexDiameterEstimate_holds

/-- The earlier earlier development target is definitionally the proved parent-vertex estimate. -/
lemma parentVertexZeroSumDiameterBound_holds :
    ParentVertexZeroSumDiameterBound := by
  exact parentVertexDiameterEstimate_holds


/-! ### §3 metric-B: support inclusion from nested face data -/

lemma faceBarycenterSupportFinset_mono
    {n : ℕ} {b c : stdSimplex ℝ (Fin (n + 1))}
    (db : LinFaceBarycenterData (linStdVertices n) b)
    (dc : LinFaceBarycenterData (linStdVertices n) c)
    (h : db.LE dc) :
    faceBarycenterSupportFinset db ⊆ faceBarycenterSupportFinset dc := by
  intro j hj
  simp only [faceBarycenterSupportFinset, Finset.mem_filter,
    Finset.mem_univ, true_and] at hj ⊢
  rcases hj with ⟨a, rfl⟩
  rcases h a with ⟨u, hu⟩
  exact ⟨u, hu.symm⟩


/-! ### §3 metric-A is closed; expose the ready affine one-step theorem -/

lemma affineNaturalSubdivisionChildMeshBound_ready
    (hcoeff : NestedFaceCoefficientPackage) :
    AffineNaturalSubdivisionChildMeshBound :=
  affineNaturalSubdivisionChildMeshBound_of_homogeneous
    hcoeff homogeneousParentVertexDiameterEstimate_holds

/-!
Metric-A is no longer a separate obligation.  The only remaining one-step affine input is
`NestedFaceCoefficientPackage`; once that lands, use the theorem above immediately.
-/

/-! ### §3 metric-B: generic coefficient vectors for arbitrary parent face data -/

/-- Uniform coefficient vector on the vertex-index support of arbitrary face data. -/
noncomputable def parentFaceCoeff {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) :
    Fin (n + 1) → ℝ :=
  fun j => if j ∈ Set.range d.f then ((d.k + 1 : ℕ) : ℝ)⁻¹ else 0

lemma parentFaceCoeff_sum_one {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) :
    ∑ j, parentFaceCoeff d j = 1 := by
  classical
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j => j ∈ Set.range d.f
  have hcard : S.card = d.k + 1 := by
    have himg : S = Finset.image d.f Finset.univ := by
      ext j
      simp [S, Set.mem_range, Finset.mem_image, eq_comm]
    rw [himg, Finset.card_image_of_injective _ d.inj,
      Finset.card_univ, Fintype.card_fin]
  unfold parentFaceCoeff
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero d.k)

/-- Difference coefficients of nested face barycenters have zero total mass. -/
lemma parentFaceCoeff_sub_sum_zero {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b c : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData base b)
    (dc : LinFaceBarycenterData base c) :
    ∑ j, (parentFaceCoeff db j - parentFaceCoeff dc j) = 0 := by
  rw [Finset.sum_sub_distrib, parentFaceCoeff_sum_one, parentFaceCoeff_sum_one]
  ring

/-- Exact affine reconstruction of a face barycenter from its parent-vertex coefficient
vector. -/
def ParentFaceCoeffReconstruction : Prop :=
  ∀ (m n : ℕ)
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (m + 1)))
    (d : LinFaceBarycenterData base b),
    (b : Fin (m + 1) → ℝ) =
      ∑ j, parentFaceCoeff d j •
        (base j : Fin (m + 1) → ℝ)

/-- Nested arbitrary-parent face data have the same uniform-support L1 estimate as the
standard-simplex coordinate vectors. -/
def ParentFaceCoeffNestedL1 : Prop :=
  ∀ (m n : ℕ)
    (base : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b c : stdSimplex ℝ (Fin (m + 1)))
    (db : LinFaceBarycenterData base b)
    (dc : LinFaceBarycenterData base c),
    db.LE dc →
    (∑ j, |parentFaceCoeff db j - parentFaceCoeff dc j|) ≤
      2 * barycentricContraction n

lemma nestedFaceCoefficientPackage_of_parentCoeffs
    (hrecon : ParentFaceCoeffReconstruction)
    (hl1 : ParentFaceCoeffNestedL1) :
    NestedFaceCoefficientPackage := by
  intro n parent child hchild p hp q hq
  rcases hp with ⟨ip, rfl⟩
  rcases hq with ⟨iq, rfl⟩
  rcases linSubdivide_single_child_faceFlag parent child hchild with ⟨data, hnest⟩
  let a : Fin (n + 1) → ℝ :=
    fun j => parentFaceCoeff (data ip) j - parentFaceCoeff (data iq) j
  refine ⟨a, ?_, ?_, ?_⟩
  · exact parentFaceCoeff_sub_sum_zero (data ip) (data iq)
  · rcases hnest ip iq with hij | hji
    · exact hl1 n n parent (child ip) (child iq) (data ip) (data iq) hij
    · have h :=
        hl1 n n parent (child iq) (child ip) (data iq) (data ip) hji
      simpa [a, abs_sub_comm] using h
  · have hip := hrecon n n parent (child ip) (data ip)
    have hiq := hrecon n n parent (child iq) (data iq)
    rw [hip, hiq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [a, sub_smul]


/-! ### §3 metric-B: close arbitrary-parent coefficient reconstruction and nested L1 -/

noncomputable def parentFaceSupportFinset {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => j ∈ Set.range d.f

lemma parentFaceSupportFinset_card {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) :
    (parentFaceSupportFinset d).card = d.k + 1 := by
  classical
  have himg : parentFaceSupportFinset d = Finset.image d.f Finset.univ := by
    ext j
    simp [parentFaceSupportFinset, Set.mem_range, Finset.mem_image, eq_comm]
  rw [himg, Finset.card_image_of_injective _ d.inj,
    Finset.card_univ, Fintype.card_fin]

lemma parentFaceCoeff_eq_supportIndicator {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b : stdSimplex ℝ (Fin (m + 1))}
    (d : LinFaceBarycenterData base b) (j : Fin (n + 1)) :
    parentFaceCoeff d j =
      if j ∈ parentFaceSupportFinset d
      then (((parentFaceSupportFinset d).card : ℝ)⁻¹)
      else 0 := by
  classical
  rw [parentFaceSupportFinset_card]
  unfold parentFaceCoeff parentFaceSupportFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma parentFaceCoeffReconstruction_holds :
    ParentFaceCoeffReconstruction := by
  intro m n base b d
  classical
  have hb : (b : Fin (m + 1) → ℝ)
      = ((linBarycenter (fun i => base (d.f i)) :
            stdSimplex ℝ (Fin (m + 1))) : Fin (m + 1) → ℝ) :=
    congrArg Subtype.val d.eq_barycenter
  rw [hb]
  ext r
  rw [linBarycenter_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold parentFaceCoeff
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himg :
      (Finset.univ.filter fun j : Fin (n + 1) => j ∈ Set.range d.f) =
        Finset.image d.f Finset.univ := by
    ext j
    simp [Set.mem_range, Finset.mem_image, eq_comm]
  rw [himg, Finset.sum_image (fun i _ j _ hij => d.inj hij)]
  norm_cast

lemma parentFaceSupportFinset_mono {m n : ℕ}
    {base : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))}
    {b c : stdSimplex ℝ (Fin (m + 1))}
    (db : LinFaceBarycenterData base b)
    (dc : LinFaceBarycenterData base c)
    (h : db.LE dc) :
    parentFaceSupportFinset db ⊆ parentFaceSupportFinset dc := by
  intro j hj
  simp only [parentFaceSupportFinset, Finset.mem_filter,
    Finset.mem_univ, true_and] at hj ⊢
  rcases hj with ⟨a, rfl⟩
  rcases h a with ⟨u, hu⟩
  exact ⟨u, hu.symm⟩

lemma parentFaceCoeffNestedL1_holds : ParentFaceCoeffNestedL1 := by
  intro m n base b c db dc hle
  classical
  let S := parentFaceSupportFinset db
  let T := parentFaceSupportFinset dc
  have hST : S ⊆ T := parentFaceSupportFinset_mono db dc hle
  have hS : S.Nonempty := by
    refine ⟨db.f 0, ?_⟩
    simp [S, parentFaceSupportFinset]
  have heq := nestedUniformFiniteSetL1Exact_holds n S T hST hS
  have hcoeff :
      (∑ j, |parentFaceCoeff db j - parentFaceCoeff dc j|) =
        2 * ((T.card : ℝ) - S.card) / T.card := by
    convert heq using 1
    apply Finset.sum_congr rfl
    intro j hj
    have e1 : parentFaceCoeff db j =
        if j ∈ S then ((S.card : ℝ)⁻¹) else 0 := by
      simpa [S] using parentFaceCoeff_eq_supportIndicator db j
    have e2 : parentFaceCoeff dc j =
        if j ∈ T then ((T.card : ℝ)⁻¹) else 0 := by
      simpa [T] using parentFaceCoeff_eq_supportIndicator dc j
    rw [e1, e2]
  rw [hcoeff]
  exact nestedUniformCoefficientsL1Bound_ready n S.card T.card
    (Finset.card_pos.mpr hS) (Finset.card_le_card hST)
    (by simpa using Finset.card_le_card (Finset.subset_univ T))

lemma nestedFaceCoefficientPackage_holds : NestedFaceCoefficientPackage :=
  nestedFaceCoefficientPackage_of_parentCoeffs
    parentFaceCoeffReconstruction_holds parentFaceCoeffNestedL1_holds

lemma affineNaturalSubdivisionChildMeshBound_holds :
    AffineNaturalSubdivisionChildMeshBound :=
  affineNaturalSubdivisionChildMeshBound_ready nestedFaceCoefficientPackage_holds


/-! ## affine iteration, endpoint preservation, and complement corestriction -/

lemma affineIterationFromOneStep_holds : AffineIterationFromOneStep := by
  classical
  intro hone hparent n k
  induction k with
  | zero =>
      intro child hchild
      have heq : child = linStdVertices n := by
        simpa using hchild
      subst child
      simp only [pow_zero]
      by_cases hn : 0 < n
      · exact le_of_eq (linStdVertices_diam_eq_one hn)
      · have hn0 : n = 0 := by omega
        subst n
        have hr : Set.range (linStdVertices 0) = {linStdVertices 0 0} := by
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            have hi : i = 0 := by omega
            simpa only [hi] using
              (Set.mem_singleton (linStdVertices 0 0))
          · intro hx
            exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
        rw [hr, Metric.diam_singleton]
        norm_num
  | succ k ih =>
      intro child hchild
      rw [iterateLinSubdivide_succ] at hchild
      obtain ⟨parent, hp, hc⟩ := hparent n _ child hchild
      calc
        Metric.diam (Set.range child)
            ≤ barycentricContraction n * Metric.diam (Set.range parent) :=
              hone n parent child hc
        _ ≤ barycentricContraction n * barycentricContraction n ^ k :=
              mul_le_mul_of_nonneg_left (ih parent hp)
                (barycentricContraction_nonneg n)
        _ = barycentricContraction n ^ (k + 1) := by
              rw [pow_succ, mul_comm]

lemma universalLinearSubdivisionMeshPowerBound_holds :
    UniversalLinearSubdivisionMeshPowerBound :=
  affineIterationFromOneStep_holds
    affineNaturalSubdivisionChildMeshBound_holds
    linSubdivideSupportHasParent_holds


/-! ## affine/singular subdivision transport infrastructure

earlier development isolated the remaining §3 analytic obstruction to a single functoriality seam:
realization must commute with one barycentric subdivision step.  The lemmas below make that
seam explicit and push it all the way through iteration and the universal mesh estimate.
Only the generator-level intertwining statement remains geometric/algebraic content.
-/

/-- Public version of the canonical-simplex realization identity used internally above. -/
lemma linStdVertices_realize_holds (n : ℕ) :
    linRealize (linStdVertices n) = ContinuousMap.id _ := by
  ext t j
  change (∑ i : Fin (n + 1), t i *
      (stdSimplex.vertex i : stdSimplex ℝ (Fin (n + 1))) j) = t j
  classical
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Exact chain-level affine/singular subdivision naturality target. -/
def LinRealizeSubdivisionIntertwining : Prop :=
  ∀ (n : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1)))),
    subdivide n (linRealizeChain c) =
      linRealizeChain (linSubdivide (m := n) n c)

/-- Generator-only form of `LinRealizeSubdivisionIntertwining`. -/
def LinRealizeSubdivisionIntertwiningSingle : Prop :=
  ∀ (n : ℕ) (parent : LinSimplex n (stdSimplex ℝ (Fin (n + 1)))),
    subdivide n (Finsupp.single (linRealize parent) 1) =
      linRealizeChain
        (linSubdivide (m := n) n (Finsupp.single parent 1))

/-- Linearity reduces the full affine/singular bridge to generators. -/
lemma linRealizeSubdivisionIntertwining_of_single
    (hs : LinRealizeSubdivisionIntertwiningSingle) :
    LinRealizeSubdivisionIntertwining := by
  intro n c
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | @single_add parent a c hparent ha ih =>
      have hsingle : Finsupp.single parent a =
          a • Finsupp.single parent (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hgen : subdivide n (linRealizeChain (Finsupp.single parent a))
          = linRealizeChain (linSubdivide (m := n) n (Finsupp.single parent a)) := by
        rw [hsingle]
        simp only [map_smul, linRealizeChain_single]
        rw [hs n parent]
      simp only [map_add]
      rw [ih, hgen]

/-- One-step realization/subdivision compatibility automatically iterates. -/
lemma iterateRealizeIntertwining_of_step
    (hstep : LinRealizeSubdivisionIntertwining)
    (n k : ℕ) (c : LinChain n (stdSimplex ℝ (Fin (n + 1)))) :
    iterateSubdivide n k (linRealizeChain c) =
      linRealizeChain (iterateLinSubdivide k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterateSubdivide_succ_apply, iterateLinSubdivide_succ, ih]
      exact hstep n (iterateLinSubdivide k c)

/-- The already-proved affine power estimate yields the singular power estimate as soon as
realization commutes with subdivision. -/
lemma universalSubdivisionMeshPowerBound_of_intertwining
    (hstep : LinRealizeSubdivisionIntertwining) :
    UniversalSubdivisionMeshPowerBound := by
  intro n k τ hτ
  have hiter := iterateRealizeIntertwining_of_step hstep n k
      (Finsupp.single (linStdVertices n) 1)
  have hstart : linRealizeChain (Finsupp.single (linStdVertices n) 1) =
      Finsupp.single (ContinuousMap.id _) 1 := by
    rw [linRealizeChain_single, linStdVertices_realize_holds]
  rw [hstart] at hiter
  rw [hiter] at hτ
  rcases linRealizeChain_support_exists _ τ hτ with ⟨child, hchild, rfl⟩
  have hlin := universalLinearSubdivisionMeshPowerBound_holds n k child hchild
  exact (simplexDiam_linRealize_le_of_vertex_pairs child
      (Metric.diam (Set.range child)) Metric.diam_nonneg (by
        intro a b
        exact Metric.dist_le_diam_of_mem
          (Set.finite_range child).isCompact.isBounded
          ⟨a, rfl⟩ ⟨b, rfl⟩)).trans hlin

/-- Generator compatibility is therefore the only remaining §3 transport input. -/
lemma universalSubdivisionMeshPowerBound_of_single_intertwining
    (hs : LinRealizeSubdivisionIntertwiningSingle) :
    UniversalSubdivisionMeshPowerBound :=
  universalSubdivisionMeshPowerBound_of_intertwining
    (linRealizeSubdivisionIntertwining_of_single hs)



/-! ## corrected analytic cover interface

The historical `SingularSimplexUniformCoverControl` quantified over arbitrary families
`U`, hence in particular over the empty family.  The analytic statement actually needed
by the small-simplices argument is the open-cover version below.  We retain the older
interface for compatibility with earlier assembly lemmas, but new development should use
this corrected theorem shape.
-/

/-- Correct compact-domain uniform-control interface for an open cover of the target. -/
def SingularSimplexUniformOpenCoverControl.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Set (Set X)),
    (∀ V ∈ U, IsOpen V) → (Set.univ ⊆ ⋃₀ U) →
    ∀ (n : ℕ) (σ : SingularSimplex n X),
      ∃ δ : ℝ, 0 < δ ∧
        ∀ τ : SingularSimplex n (stdSimplex ℝ (Fin (n + 1))), simplexDiam τ < δ →
          SmallSimplex U (σ.comp τ)

/-- The corrected open-cover control combines with universal mesh decay exactly as the
older abstract interface did. -/
lemma iteratedSubdivisionEventuallySmallStable_of_mesh_and_openCoverControl.{u}
    {X : Type u} [TopologicalSpace X]
    (hmesh : UniversalSubdivisionMeshEventuallyBelow)
    (hcontrol : SingularSimplexUniformOpenCoverControl.{u})
    (U : Set (Set X)) (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) :
    IteratedSubdivisionEventuallySmallStable U := by
  intro n σ
  rcases hcontrol U hopen hcover n σ with ⟨δ, hδ, hσ⟩
  rcases hmesh n δ hδ with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro k hk τ hτ
  classical
  have hnat := iterateSubdivide_natural
    (X := stdSimplex ℝ (Fin (n + 1))) n k σ
  have hchain :
      iterateSubdivide (X := X) n k (Finsupp.single σ 1)
        = chainMap n σ
            (iterateSubdivide (X := stdSimplex ℝ (Fin (n + 1))) n k
              (Finsupp.single (ContinuousMap.id _) 1)) := by
    have h2 := congrArg
      (fun L : SingularChain n (stdSimplex ℝ (Fin (n + 1))) →ₗ[ℤ] SingularChain n X =>
        L (Finsupp.single
          (ContinuousMap.id (stdSimplex ℝ (Fin (n + 1)))) 1)) hnat
    simpa only [LinearMap.comp_apply, chainMap_single, ContinuousMap.comp_id] using h2.symm
  rw [hchain] at hτ
  simp only [chainMap, Finsupp.lmapDomain_apply] at hτ
  have hmem := Finsupp.mapDomain_support hτ
  rw [Finset.mem_image] at hmem
  obtain ⟨ρ, hρ, rfl⟩ := hmem
  exact hσ ρ (hm k hk ρ hρ)

/-- Corrected analytic core: power/mesh decay plus open-cover uniform control. -/
def OpenCoverSmallSimplicesAnalyticCore.{u} : Prop :=
  UniversalSubdivisionMeshEventuallyBelow ∧
  SingularSimplexUniformOpenCoverControl.{u}

/-! earlier development observer facts used in the surrounding construction:
* `Metric.dist_le_diam_of_mem` is the usable bounded-set diameter lemma; there is no
  `Metric.dist_le_diam` or `Metric.diam_ne_top` in this Mathlib snapshot.
* the chain differential is `chainBoundary`, not `boundary`.
* complement corestriction should use `σ.continuous.subtype_mk`.
* quotient-map names guessed in earlier development were absent; build quotient maps from the local
  relative-chain definitions instead of relying on those guessed APIs.
-/


/-! ## direct Lebesgue control and erase-index arithmetic

Historical attribution: the compact-metric open-cover statement used here is Lebesgue's number
lemma, named for Henri Lebesgue.  The surrounding pullback and erase-index lemmas are local
formalization steps rather than separately attributed classical results.

earlier development isolated the corrected open-cover analytic interface.  Mathlib already provides
`lebesgue_number_lemma_of_metric`, so the compact finite-subcover detour is unnecessary:
pull the target cover back along the singular simplex and apply the metric Lebesgue lemma
directly on the compact standard simplex.
-/

/-- The corrected singular-simplex open-cover control follows directly from Mathlib's
metric Lebesgue-number lemma applied to the pullback cover of the standard simplex. -/
lemma singularSimplexUniformOpenCoverControl_holds.{u} :
    SingularSimplexUniformOpenCoverControl.{u} := by
  intro X _ U hopen hcover n σ
  let ι := {V : Set X // V ∈ U}
  let W : ι → Set (stdSimplex ℝ (Fin (n + 1))) := fun V => σ ⁻¹' V.1
  have hWo : ∀ i, IsOpen (W i) := by
    intro i
    exact (hopen i.1 i.2).preimage σ.continuous
  have hWc : Set.univ ⊆ ⋃ i, W i := by
    intro x hx
    have hsx : σ x ∈ ⋃₀ U := hcover (Set.mem_univ _)
    rcases Set.mem_sUnion.mp hsx with ⟨V, hVU, hxV⟩
    exact Set.mem_iUnion.mpr ⟨⟨V, hVU⟩, hxV⟩
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric
      (s := (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))))
      isCompact_univ hWo hWc
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ
  let p : stdSimplex ℝ (Fin (n + 1)) :=
    stdSimplex.vertex (0 : Fin (n + 1))
  obtain ⟨i, hi⟩ := hball (τ p) (Set.mem_univ _)
  refine ⟨i.1, i.2, ?_⟩
  intro x hx
  rcases hx with ⟨t, rfl⟩
  apply hi
  rw [Metric.mem_ball]
  exact (Metric.dist_le_diam_of_mem (simplexRange_isBounded τ)
      ⟨t, rfl⟩ ⟨p, rfl⟩).trans_lt hτ

/-- Once universal mesh decay is known, no further analytic cover theorem is needed. -/
lemma iteratedSubdivisionEventuallySmallStable_of_mesh.{u}
    {X : Type u} [TopologicalSpace X]
    (hmesh : UniversalSubdivisionMeshEventuallyBelow)
    (U : Set (Set X)) (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) :
    IteratedSubdivisionEventuallySmallStable U :=
  iteratedSubdivisionEventuallySmallStable_of_mesh_and_openCoverControl
    hmesh singularSimplexUniformOpenCoverControl_holds U hopen hcover

/-- The corrected analytic core is therefore equivalent, for construction purposes, to
universal subdivision mesh decay alone. -/
lemma openCoverSmallSimplicesAnalyticCore_of_mesh.{u}
    (hmesh : UniversalSubdivisionMeshEventuallyBelow) :
    OpenCoverSmallSimplicesAnalyticCore.{u} :=
  ⟨hmesh, singularSimplexUniformOpenCoverControl_holds⟩



/-! These Nat lemmas deliberately stop before cyclic `Fin` wraparound.  They isolate the
only remaining §9-D work to endpoint normalization and adjacency resolution. -/


/-! ## promoted affine transport and complement-corestriction infrastructure

The earlier development observer certified all affine pushforward helpers below except barycenter
transport.  The latter is now proved by evaluating the already-established realization
composition identity at the standard barycenter, avoiding a second finite-sum proof.
The subdivision proof is then attempted with explicit composition normalization.
-/



end Foundations.Homology.BarycentricSubdivision

import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality

namespace Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-2 — Prism operator and homotopy invariance

/-! **Plain-language purpose of this block.**
If f and g are homotopic, they should induce the same homology map. The prism operator is the
explicit chain-level witness. A homotopy sweeps each simplex through a prism; triangulating that
prism gives P with ∂P + P∂ = g# − f#. Consequently f# and g# differ by a boundary on cycles and
therefore define the same map in homology.
-/

Historical attribution: the prism-chain proof of homotopy invariance is standard singular-homology
machinery in the Eilenberg--Steenrod tradition; the organization here follows the modern Hatcher-style
chain proof.  Local face/sign lemmas below are formalization details of that construction.

Cylinder triangulation, prism identities, and the chain-homotopy proof of ordinary homotopy invariance.
-/

/-! ## JCT-2 — The prism operator

The map on the first factor is written using `stdSimplex.map`.  Its indexing
map identifies the two vertices on the diagonal; unfolding `stdSimplex.map`
gives exactly the two summands in the coordinate formula in the construction
of the prism.  This presentation lets the library discharge the simplex
condition by the finite-fibre sum lemma.
-/

private noncomputable def prismCollapse (n : ℕ) (i : Fin (n + 1)) :
    Fin (n + 2) → Fin (n + 1) := fun k =>
  if h : k.val ≤ i.val then k.castLT (by have hi := i.isLt; omega)
  else k.pred (by intro hk; subst k; simp at h)

private lemma prismCollapse_eq_castSucc {n : ℕ} {i : Fin (n + 1)}
    {k : Fin (n + 2)} (h : k.val ≤ i.val) :
    prismCollapse n i k = k.castLT (by have hi := i.isLt; omega) := by
  simp [prismCollapse, h]

private lemma prismCollapse_eq_pred {n : ℕ} {i : Fin (n + 1)}
    {k : Fin (n + 2)} (h : i.val < k.val) :
    prismCollapse n i k = k.pred (by intro hk; subst k; simp at h) := by
  have hn : ¬ k.val ≤ i.val := by omega
  have hk : k ≠ 0 := by intro hk; subst k; simp at h
  simp [prismCollapse, hn, hk]

private noncomputable def prismHeight (n : ℕ) (i : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), ℝ) :=
  ⟨fun t => Finset.sum (Finset.filter (fun k : Fin (n + 2) => i.val < k.val) Finset.univ)
      (fun k => t k),
    by fun_prop⟩

private lemma prismHeight_nonneg {n : ℕ} {i : Fin (n + 1)}
    (t : stdSimplex ℝ (Fin (n + 2))) : 0 ≤ prismHeight n i t := by
  dsimp [prismHeight]
  exact Finset.sum_nonneg (fun k _ => t.2.1 k)

private lemma prismHeight_le_one {n : ℕ} {i : Fin (n + 1)}
    (t : stdSimplex ℝ (Fin (n + 2))) : prismHeight n i t ≤ 1 := by
  dsimp [prismHeight]
  calc
    Finset.sum (Finset.filter (fun k : Fin (n + 2) => i.val < k.val) Finset.univ)
      (fun k => t k) ≤
        ∑ k : Fin (n + 2), t k := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun k _ _ => t.2.1 k)
    _ = 1 := stdSimplex.sum_eq_one t

abbrev PrismI := {x : ℝ // x ∈ unitInterval}

noncomputable def prism (n : ℕ) (i : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 1)) × PrismI) :=
  ⟨fun t =>
    (stdSimplex.map (prismCollapse n i) t,
      ⟨prismHeight n i t, prismHeight_nonneg t, prismHeight_le_one t⟩), by
    apply Continuous.prodMk
    · exact stdSimplex.continuous_map (prismCollapse n i)
    · exact Continuous.subtype_mk (prismHeight n i).continuous _⟩

lemma prism_continuous (n : ℕ) (i : Fin (n + 1)) :
    Continuous (prism n i) := by
  exact (prism n i).continuous

noncomputable def prismSimplex {n : ℕ} (i : Fin (n + 1))
    (σ : SingularSimplex n X) : SingularSimplex (n + 1) (X × PrismI) :=
  (ContinuousMap.prodMap σ (ContinuousMap.id PrismI)).comp (prism n i)

noncomputable def prismOp (n : ℕ) : SingularChain n X →ₗ[ℤ] SingularChain (n + 1) (X × PrismI) :=
  Finsupp.linearCombination ℤ (fun σ =>
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
      Finsupp.single (prismSimplex i σ) 1)

@[simp] lemma prismOp_single (n : ℕ) (σ : SingularSimplex n X) :
    prismOp (X := X) n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        Finsupp.single (prismSimplex i σ) 1 := by
  simp [prismOp]


variable {X : Type*} [TopologicalSpace X]

/-! ## §2: the cylinder endpoints -/


noncomputable def incl₀ : C(X, X × I) :=
  ⟨fun x => (x, ⟨0, by constructor <;> norm_num⟩),
    continuous_id.prodMk continuous_const⟩

noncomputable def incl₁ : C(X, X × I) :=
  ⟨fun x => (x, ⟨1, by constructor <;> norm_num⟩),
    continuous_id.prodMk continuous_const⟩

noncomputable def endpointChainMap (ε : Bool) (n : ℕ) :
    SingularChain n X →ₗ[ℤ] SingularChain n (X × I) :=
  chainMap n (if ε then incl₁ else incl₀)

lemma endpointChainMap_zero (n : ℕ) :
    endpointChainMap (X := X) false n = chainMap n incl₀ := by
  simp [endpointChainMap]

lemma endpointChainMap_one (n : ℕ) :
    endpointChainMap (X := X) true n = chainMap n incl₁ := by
  simp [endpointChainMap]

lemma endpointChainMap_boundary (ε : Bool) (n : ℕ) :
    (endpointChainMap (X := X) ε n).comp (chainBoundary (X := X) n) =
      (chainBoundary (X := X × I) n).comp
        (endpointChainMap (X := X) ε (n + 1)) := by
  cases ε <;> simp [endpointChainMap, chainMap_boundary]


variable {X : Type*} [TopologicalSpace X]

/-! The endpoint maps descend to the quotient defining homology. -/

noncomputable def endpointHomologyMap (ε : Bool) (n : ℕ) :
    Homology n X →ₗ[ℤ] Homology n (X × I) :=
  homologyMap n (if ε then incl₁ else incl₀)

lemma endpointHomologyMap_zero (n : ℕ) :
    endpointHomologyMap (X := X) false n = homologyMap n incl₀ := by
  simp [endpointHomologyMap]

lemma endpointHomologyMap_one (n : ℕ) :
    endpointHomologyMap (X := X) true n = homologyMap n incl₁ := by
  simp [endpointHomologyMap]


open Set Metric Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! The endpoint inclusions are compatible with postcomposition. -/

lemma endpointChainMap_comp (ε : Bool) (n : ℕ) (H : C(X × I, Y)) :
    chainMap n H ∘ₗ endpointChainMap (X := X) ε n =
      chainMap n (H.comp (if ε then incl₁ else incl₀)) := by
  rw [endpointChainMap]
  ext c σ
  simp [chainMap, Finsupp.lmapDomain_apply]

lemma endpointHomologyMap_comp (ε : Bool) (n : ℕ) (H : C(X × I, Y)) :
    (homologyMap n H).comp (endpointHomologyMap (X := X) ε n) =
      homologyMap n (H.comp (if ε then incl₁ else incl₀)) := by
  rw [endpointHomologyMap]
  symm
  exact homologyMap_comp n (if ε then incl₁ else incl₀) H

lemma endpointChainMap_zero_comp (n : ℕ) (H : C(X × I, Y)) :
    chainMap n H ∘ₗ endpointChainMap (X := X) false n =
      chainMap n (H.comp incl₀) := by
  simpa [endpointChainMap_zero] using endpointChainMap_comp (X := X) false n H

lemma endpointChainMap_one_comp (n : ℕ) (H : C(X × I, Y)) :
    chainMap n H ∘ₗ endpointChainMap (X := X) true n =
      chainMap n (H.comp incl₁) := by
  simpa [endpointChainMap_one] using endpointChainMap_comp (X := X) true n H

lemma endpointHomologyMap_zero_comp (n : ℕ) (H : C(X × I, Y)) :
    (homologyMap n H).comp (endpointHomologyMap (X := X) false n) =
      homologyMap n (H.comp incl₀) := by
  simpa [endpointHomologyMap_zero] using endpointHomologyMap_comp (X := X) false n H

lemma endpointHomologyMap_one_comp (n : ℕ) (H : C(X × I, Y)) :
    (homologyMap n H).comp (endpointHomologyMap (X := X) true n) =
      homologyMap n (H.comp incl₁) := by
  simpa [endpointHomologyMap_one] using endpointHomologyMap_comp (X := X) true n H

lemma endpointChainMap_subtract (n : ℕ) (c : SingularChain n X) :
    endpointChainMap (X := X) true n c - endpointChainMap (X := X) false n c =
      chainMap n incl₁ c - chainMap n incl₀ c := by
  rw [endpointChainMap_one, endpointChainMap_zero]

lemma endpointHomologyMap_subtract (n : ℕ) (z : Homology n X) :
    endpointHomologyMap (X := X) true n z - endpointHomologyMap (X := X) false n z =
      homologyMap n incl₁ z - homologyMap n incl₀ z := by
  rw [endpointHomologyMap_one, endpointHomologyMap_zero]

/-! A convenient name for the signed two ends of a cylinder. -/

noncomputable def cylinderEndpointDifference (n : ℕ) :
    SingularChain n X →ₗ[ℤ] SingularChain n (X × I) :=
  endpointChainMap (X := X) true n - endpointChainMap (X := X) false n

lemma cylinderEndpointDifference_apply (n : ℕ) (c : SingularChain n X) :
    cylinderEndpointDifference (X := X) n c =
      endpointChainMap (X := X) true n c - endpointChainMap (X := X) false n c := by
  rfl

lemma chainMap_cylinderEndpointDifference (n : ℕ) (H : C(X × I, Y)) :
    (chainMap n H).comp (cylinderEndpointDifference (X := X) n) =
      chainMap n (H.comp incl₁) - chainMap n (H.comp incl₀) := by
  rw [cylinderEndpointDifference]
  rw [LinearMap.comp_sub, endpointChainMap_one_comp, endpointChainMap_zero_comp]

lemma homologyMap_cylinderEndpointDifference (n : ℕ) (H : C(X × I, Y)) :
    (homologyMap n H).comp
        ((endpointHomologyMap (X := X) true n) -
          (endpointHomologyMap (X := X) false n)) =
      homologyMap n (H.comp incl₁) - homologyMap n (H.comp incl₀) := by
  rw [LinearMap.comp_sub, endpointHomologyMap_one_comp,
    endpointHomologyMap_zero_comp]

lemma homologyMap_endpointDifference_eq_zero
    (n : ℕ) (H : C(X × I, Y))
    (hends : H.comp incl₁ = H.comp incl₀) :
    homologyMap n (H.comp incl₁) - homologyMap n (H.comp incl₀) = 0 := by
  rw [hends]
  exact sub_self _

lemma chainMap_endpointDifference_eq_zero
    (n : ℕ) (H : C(X × I, Y))
    (hends : H.comp incl₁ = H.comp incl₀) :
    chainMap n (H.comp incl₁) - chainMap n (H.comp incl₀) = 0 := by
  rw [hends]
  exact sub_self _


open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

/-! ## §2a: faces of the prism triangulation

The height coordinate is itself a simplex-coordinate after mapping to the
one-simplex.  Writing it this way turns every face-reindexing statement for
the height into a `Fin.succAbove` identity, parallel to the first factor.
-/

private noncomputable def prismHeightIndex (n : ℕ) (i : Fin (n + 1)) :
    Fin (n + 2) → Fin 2 := fun k =>
  if i.val < k.val then 1 else 0

private lemma prismHeight_eq_map_one {n : ℕ} (i : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 2))) :
    prismHeight n i t = stdSimplex.map (prismHeightIndex n i) t (1 : Fin 2) := by
  classical
  dsimp [prismHeight]
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_congr
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.val < k.val
    · simp [prismHeightIndex, h]
    · simp [prismHeightIndex, h]
  · intro k hk
    rfl

/- Keep all `Fin.succAbove` arithmetic at the level of natural-number values.
This avoids leaving `castSucc`/`succ` conditionals for `omega`. -/
private lemma succAbove_val {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    (p.succAbove j).val = if j.val < p.val then j.val else j.val + 1 := by
  by_cases h : j.val < p.val
  · have h' : j.castSucc < p := by
      exact Fin.lt_iff_val_lt_val.mpr h
    rw [Fin.succAbove_of_castSucc_lt p j h']
    simp [h]
  · have h' : p ≤ j.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      change p.val ≤ j.val
      omega
    rw [Fin.succAbove_of_le_castSucc p j h']
    simp [h]

private lemma prismCollapse_val {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (prismCollapse n i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  by_cases h : k.val ≤ i.val
  · rw [prismCollapse_eq_castSucc h]
    simp [h]
  · have h' : i.val < k.val := by omega
    rw [prismCollapse_eq_pred h']
    simp [h, Fin.val_pred]

private lemma prismCollapse_comp_succAbove_v {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hki : k.val < i.val) :
    prismCollapse (n + 1) i ∘ k.succAbove =
      (k.castLT (by omega)).succAbove ∘
        prismCollapse n (i.pred (by intro hi; subst i; simp at hki)) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  have hi := i.isLt
  simp only [Function.comp_apply, prismCollapse_val, succAbove_val,
    Fin.val_castLT, Fin.val_pred, Fin.val_castSucc, Fin.val_succ]
  split_ifs at * <;> omega

private lemma prismHeightIndex_comp_succAbove_v {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hki : k.val < i.val) :
    prismHeightIndex (n + 1) i ∘ k.succAbove =
      prismHeightIndex n (i.pred (by intro hi; subst i; simp at hki)) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  have hi := i.isLt
  simp [Function.comp_apply, prismHeightIndex, succAbove_val,
    Fin.val_pred, Fin.val_castSucc, Fin.val_succ]
  split_ifs at * <;> omega

private lemma prismCollapse_comp_succAbove_w {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hik : i.val + 1 < k.val) :
    prismCollapse (n + 1) i ∘ k.succAbove =
      (k.pred (by intro hk; subst k; simp at hik)).succAbove ∘
        prismCollapse n (i.castLT (by omega)) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  have hi := i.isLt
  have hk := k.isLt
  simp only [Function.comp_apply, prismCollapse_val, succAbove_val,
    Fin.val_pred, Fin.val_castLT, Fin.val_castSucc, Fin.val_succ]
  split_ifs at * <;> omega

private lemma prismHeightIndex_comp_succAbove_w {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hik : i.val + 1 < k.val) :
    prismHeightIndex (n + 1) i ∘ k.succAbove =
      prismHeightIndex n (i.castLT (by omega)) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  have hi := i.isLt
  have hk := k.isLt
  simp [Function.comp_apply, prismHeightIndex, succAbove_val,
    Fin.val_pred, Fin.val_castLT, Fin.val_castSucc, Fin.val_succ]
  split_ifs at * <;> omega

private def prismPrevIndex {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    Fin (n + 2) := ⟨i.val - 1, by omega⟩

@[simp] private lemma prismPrevIndex_val {n : ℕ} (i : Fin (n + 2))
    (hi : 0 < i.val) : (prismPrevIndex i hi).val = i.val - 1 := rfl

private lemma fin_ne_zero_of_val_pos {m : ℕ} (i : Fin (m + 1))
    (hi : 0 < i.val) : i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_zero] at hv
  omega

/- Diagonal cancellation uses the SAME face index on adjacent prism pieces:
`P_i | d_i = P_{i-1} | d_i`.  This is the face obtained by deleting `v_i`
from `P_i` and `w_{i-1}` from `P_{i-1}`. -/
private lemma prismCollapse_comp_succAbove_diag {n : ℕ}
    (i : Fin (n + 2)) (hi : 0 < i.val) :
    prismCollapse (n + 1) i ∘ (Fin.castSucc i).succAbove =
      prismCollapse (n + 1) (prismPrevIndex i hi) ∘
        (Fin.castSucc i).succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, prismCollapse_val, succAbove_val,
    prismPrevIndex_val, Fin.val_castSucc]
  split_ifs <;> omega

private lemma prismHeightIndex_comp_succAbove_diag {n : ℕ}
    (i : Fin (n + 2)) (hi : 0 < i.val) :
    prismHeightIndex (n + 1) i ∘ (Fin.castSucc i).succAbove =
      prismHeightIndex (n + 1) (prismPrevIndex i hi) ∘
        (Fin.castSucc i).succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, prismHeightIndex, succAbove_val,
    prismPrevIndex_val, Fin.ext_iff, Fin.val_zero, Fin.val_one,
    Fin.val_castSucc]
  split_ifs <;> omega

private lemma prism_comp_face_v_raw {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hki : k.val < i.val) :
    (prism (n + 1) i).comp (face k) =
      (ContinuousMap.prodMap
        (face (k.castLT (by omega))) (ContinuousMap.id PrismI)).comp
        (prism n (i.pred (by intro hi; subst i; simp at hki))) := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change stdSimplex.map (prismCollapse (n + 1) i)
        (stdSimplex.map k.succAbove t) =
      stdSimplex.map (k.castLT (by omega)).succAbove
        (stdSimplex.map (prismCollapse n
          (i.pred (by intro hi; subst i; simp at hki))) t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    rw [prismCollapse_comp_succAbove_v i k hki]
  · apply Subtype.ext
    change prismHeight (n + 1) i (stdSimplex.map k.succAbove t) =
      prismHeight n (i.pred (by intro hi; subst i; simp at hki)) t
    rw [prismHeight_eq_map_one, prismHeight_eq_map_one,
      stdSimplex.map_comp_apply]
    rw [prismHeightIndex_comp_succAbove_v i k hki]

private lemma prism_comp_face_w_raw {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hik : i.val + 1 < k.val) :
    (prism (n + 1) i).comp (face k) =
      (ContinuousMap.prodMap
        (face (k.pred (by intro hk; subst k; simp at hik)))
        (ContinuousMap.id PrismI)).comp
        (prism n (i.castLT (by omega))) := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change stdSimplex.map (prismCollapse (n + 1) i)
        (stdSimplex.map k.succAbove t) =
      stdSimplex.map (k.pred (by intro hk; subst k; simp at hik)).succAbove
        (stdSimplex.map (prismCollapse n (i.castLT (by omega))) t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    rw [prismCollapse_comp_succAbove_w i k hik]
  · apply Subtype.ext
    change prismHeight (n + 1) i (stdSimplex.map k.succAbove t) =
      prismHeight n (i.castLT (by omega)) t
    rw [prismHeight_eq_map_one, prismHeight_eq_map_one,
      stdSimplex.map_comp_apply]
    rw [prismHeightIndex_comp_succAbove_w i k hik]

private lemma prism_diag_raw {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    (prism (n + 1) i).comp (face (Fin.castSucc i)) =
      (prism (n + 1) (prismPrevIndex i hi)).comp
        (face (Fin.castSucc i)) := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change stdSimplex.map (prismCollapse (n + 1) i)
        (stdSimplex.map (Fin.castSucc i).succAbove t) =
      stdSimplex.map (prismCollapse (n + 1) (prismPrevIndex i hi))
        (stdSimplex.map (Fin.castSucc i).succAbove t)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    rw [prismCollapse_comp_succAbove_diag i hi]
  · apply Subtype.ext
    change prismHeight (n + 1) i
        (stdSimplex.map (Fin.castSucc i).succAbove t) =
      prismHeight (n + 1) (prismPrevIndex i hi)
        (stdSimplex.map (Fin.castSucc i).succAbove t)
    rw [prismHeight_eq_map_one, prismHeight_eq_map_one,
      stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    rw [prismHeightIndex_comp_succAbove_diag i hi]

lemma prism_comp_face_v {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hki : k.val < i.val) :
    (prismSimplex i σ).comp (face k) =
      prismSimplex (i.pred (by intro hi; subst i; simp at hki))
        (σ.comp (face (k.castLT (by omega)))) := by
  rw [prismSimplex, ContinuousMap.comp_assoc, prism_comp_face_v_raw i k hki]
  rfl

lemma prism_comp_face_w {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (k : Fin (n + 3)) (hik : i.val + 1 < k.val) :
    (prismSimplex i σ).comp (face k) =
      prismSimplex (i.castLT (by omega))
        (σ.comp (face (k.pred (by intro hk; subst k; simp at hik)))) := by
  rw [prismSimplex, ContinuousMap.comp_assoc, prism_comp_face_w_raw i k hik]
  rfl

lemma prism_diag {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (hi : 0 < i.val) :
    (prismSimplex i σ).comp (face (Fin.castSucc i)) =
      (prismSimplex (prismPrevIndex i hi) σ).comp
        (face (Fin.castSucc i)) := by
  rw [prismSimplex, prismSimplex, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc, prism_diag_raw i hi]

private lemma prismCollapse_zero_comp_zero_succAbove {n : ℕ} :
    prismCollapse n (0 : Fin (n + 1)) ∘ (0 : Fin (n + 2)).succAbove = id := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  simp [Function.comp_apply, prismCollapse_val, succAbove_val]

private lemma prismHeightIndex_zero_comp_zero_succAbove {n : ℕ} :
    prismHeightIndex n (0 : Fin (n + 1)) ∘ (0 : Fin (n + 2)).succAbove =
      fun _ => (1 : Fin 2) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  simp [Function.comp_apply, prismHeightIndex, succAbove_val]

lemma prism_face_bot {n : ℕ} (σ : SingularSimplex n X) :
    (prismSimplex (0 : Fin (n + 1)) σ).comp (face (0 : Fin (n + 2))) =
      incl₁.comp σ := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change σ (stdSimplex.map (prismCollapse n 0)
        (stdSimplex.map (0 : Fin (n + 2)).succAbove t)) = σ t
    rw [stdSimplex.map_comp_apply, prismCollapse_zero_comp_zero_succAbove]
    simp
  · apply Subtype.ext
    change prismHeight n 0 (stdSimplex.map (0 : Fin (n + 2)).succAbove t) = 1
    rw [prismHeight_eq_map_one, stdSimplex.map_comp_apply,
      prismHeightIndex_zero_comp_zero_succAbove]
    change (stdSimplex.map (fun _ => (1 : Fin 2)) t) 1 = 1
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [stdSimplex.sum_eq_one]

private lemma prismCollapse_last_comp_last_succAbove {n : ℕ} :
    prismCollapse n (Fin.last n) ∘ (Fin.last (n + 1)).succAbove = id := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  simp only [Function.comp_apply, prismCollapse_val, succAbove_val,
    Fin.val_last, id_eq]
  split_ifs at * <;> omega

private lemma prismHeightIndex_last_comp_last_succAbove {n : ℕ} :
    prismHeightIndex n (Fin.last n) ∘ (Fin.last (n + 1)).succAbove =
      fun _ => (0 : Fin 2) := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  simp [Function.comp_apply, prismHeightIndex, succAbove_val, Fin.val_last]
  omega

lemma prism_face_top {n : ℕ} (σ : SingularSimplex n X) :
    (prismSimplex (Fin.last n) σ).comp (face (Fin.last (n + 1))) =
      incl₀.comp σ := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change σ (stdSimplex.map (prismCollapse n (Fin.last n))
        (stdSimplex.map (Fin.last (n + 1)).succAbove t)) = σ t
    rw [stdSimplex.map_comp_apply, prismCollapse_last_comp_last_succAbove]
    simp
  · apply Subtype.ext
    change prismHeight n (Fin.last n)
        (stdSimplex.map (Fin.last (n + 1)).succAbove t) = 0
    rw [prismHeight_eq_map_one, stdSimplex.map_comp_apply,
      prismHeightIndex_last_comp_last_succAbove]
    change (stdSimplex.map (fun _ => (0 : Fin 2)) t) 1 = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp


open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

/-! ## §2b: expansion of the prism identity

For `c : C_{n+1}(X)`, the chain-homotopy identity is
`∂_{n+1} P_{n+1} c + P_n ∂_n c = (incl₁)_# c - (incl₀)_# c`.
The occurrence of `∂_{n+1}` in the second summand in the prose recipe is a
dimensional typo: `P_n` accepts an `n`-chain, hence that boundary is `∂_n`.
-/

private noncomputable def prismBoundaryTerm {n : ℕ}
    (σ : SingularSimplex (n + 1) X) (p : Fin (n + 2) × Fin (n + 3)) :
    SingularChain (n + 1) (X × PrismI) :=
  (-1 : ℤ) ^ (p.1.val + p.2.val) •
    Finsupp.single ((prismSimplex p.1 σ).comp (face p.2)) 1

private noncomputable def prismInputBoundaryTerm {n : ℕ}
    (σ : SingularSimplex (n + 1) X) (p : Fin (n + 2) × Fin (n + 1)) :
    SingularChain (n + 1) (X × PrismI) :=
  (-1 : ℤ) ^ (p.1.val + p.2.val) •
    Finsupp.single (prismSimplex p.2 (σ.comp (face p.1))) 1

private lemma prism_face_cases {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3)) :
    k.val < i.val ∨ k.val = i.val ∨ k.val = i.val + 1 ∨ i.val + 1 < k.val := by
  omega

private lemma prism_sign_v {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3))
    (hki : k.val < i.val) :
    (-1 : ℤ) ^ (i.val + k.val) =
      -((-1 : ℤ) ^ (k.val + (i.val - 1))) := by
  have hi : 0 < i.val := by omega
  rw [show i.val + k.val = (k.val + (i.val - 1)) + 1 by omega, pow_succ]
  ring

private lemma prism_sign_w {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3))
    (hik : i.val + 1 < k.val) :
    (-1 : ℤ) ^ (i.val + k.val) =
      -((-1 : ℤ) ^ ((k.val - 1) + i.val)) := by
  rw [show i.val + k.val = ((k.val - 1) + i.val) + 1 by omega, pow_succ]
  ring

private lemma prism_sign_diag {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    (-1 : ℤ) ^ (i.val + i.val) =
      -((-1 : ℤ) ^ ((i.val - 1) + i.val)) := by
  rw [show i.val + i.val = ((i.val - 1) + i.val) + 1 by omega, pow_succ]
  ring

private lemma partial_prismOp_single_expand {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    chainBoundary (X := X × PrismI) (n + 1)
        (prismOp (X := X) (n + 1) (Finsupp.single σ 1)) =
      ∑ i : Fin (n + 2), ∑ k : Fin (n + 3), prismBoundaryTerm σ (i, k) := by
  classical
  rw [prismOp_single]
  simp only [map_sum, map_smul, chainBoundary_single]
  apply Finset.sum_congr rfl
  intro i hi
  rw [simplexBoundary, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_smul, ← pow_add]
  rfl

private lemma prismOp_partial_single_expand {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    prismOp (X := X) n (chainBoundary (X := X) n (Finsupp.single σ 1)) =
      ∑ k : Fin (n + 2), ∑ i : Fin (n + 1), prismInputBoundaryTerm σ (k, i) := by
  classical
  rw [chainBoundary_single, simplexBoundary]
  simp only [map_sum, map_smul, prismOp_single]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul, ← pow_add]
  rfl

private lemma endpointChainMap_single_one {n : ℕ} (σ : SingularSimplex n X) :
    endpointChainMap (X := X) true n (Finsupp.single σ 1) =
      Finsupp.single (incl₁.comp σ) 1 := by
  rw [endpointChainMap_one]
  exact chainMap_single n incl₁ σ

private lemma endpointChainMap_single_zero {n : ℕ} (σ : SingularSimplex n X) :
    endpointChainMap (X := X) false n (Finsupp.single σ 1) =
      Finsupp.single (incl₀.comp σ) 1 := by
  rw [endpointChainMap_zero]
  exact chainMap_single n incl₀ σ

/- Package every summand in the prism identity into one finite type.  The
involution below pairs v/w faces with the corresponding input-boundary term,
pairs the two presentations of each internal diagonal face, and pairs the two
extreme faces with the signed endpoint terms. -/
private abbrev PrismCancelIndex (n : ℕ) :=
  (Fin (n + 2) × Fin (n + 3)) ⊕ ((Fin (n + 2) × Fin (n + 1)) ⊕ Bool)

private noncomputable def prismCancelTerm {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    PrismCancelIndex n → SingularChain (n + 1) (X × PrismI)
  | Sum.inl p => prismBoundaryTerm σ p
  | Sum.inr (Sum.inl p) => prismInputBoundaryTerm σ p
  | Sum.inr (Sum.inr true) => -Finsupp.single (incl₁.comp σ) 1
  | Sum.inr (Sum.inr false) => Finsupp.single (incl₀.comp σ) 1

private def prismCancelFlip {n : ℕ} : PrismCancelIndex n → PrismCancelIndex n
  | Sum.inl (i, k) =>
      if hki : k.val < i.val then
        Sum.inr (Sum.inl
          (k.castLT (by omega), i.pred (fin_ne_zero_of_val_pos i (by omega))))
      else if hdiag0 : k.val = i.val then
        if hi0 : i.val = 0 then
          Sum.inr (Sum.inr true)
        else
          Sum.inl (prismPrevIndex i (by omega), k)
      else if hdiag1 : k.val = i.val + 1 then
        if hilast : i.val + 1 = n + 2 then
          Sum.inr (Sum.inr false)
        else
          Sum.inl (⟨i.val + 1, by have := i.isLt; omega⟩, k)
      else
        Sum.inr (Sum.inl
          (k.pred (fin_ne_zero_of_val_pos k (by omega)), i.castLT (by
            have := i.isLt
            have := k.isLt
            omega)))
  | Sum.inr (Sum.inl (k, i)) =>
      if hki : k.val ≤ i.val then
        Sum.inl (i.succ, k.castSucc)
      else
        Sum.inl (i.castSucc, k.succ)
  | Sum.inr (Sum.inr true) =>
      Sum.inl ((0 : Fin (n + 2)), (0 : Fin (n + 3)))
  | Sum.inr (Sum.inr false) =>
      Sum.inl (Fin.last (n + 1), Fin.last (n + 2))

private lemma prismCancelFlip_inl_lt {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (h : k.val < i.val) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inr (Sum.inl
        (k.castLT (by omega), i.pred (fin_ne_zero_of_val_pos i (by omega)))) := by
  simp only [prismCancelFlip, dif_pos h]

private lemma prismCancelFlip_inl_eq_zero {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3))
    (hnot : ¬ k.val < i.val) (heq : k.val = i.val) (hi0 : i.val = 0) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inr (Sum.inr true) := by
  simp only [prismCancelFlip, dif_neg hnot, dif_pos heq, dif_pos hi0]

private lemma prismCancelFlip_inl_eq_pos {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3))
    (hnot : ¬ k.val < i.val) (heq : k.val = i.val) (hi0 : ¬ i.val = 0) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inl (prismPrevIndex i (by omega), k) := by
  simp only [prismCancelFlip, dif_neg hnot, dif_pos heq, dif_neg hi0]

private lemma prismCancelFlip_inl_succ_last {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3))
    (hdiag : k.val = i.val + 1) (hlast : i.val + 1 = n + 2) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inr (Sum.inr false) := by
  have hnot : ¬ k.val < i.val := by omega
  have hneq : ¬ k.val = i.val := by omega
  simp only [prismCancelFlip, dif_neg hnot, dif_neg hneq,
    dif_pos hdiag, dif_pos hlast]

private lemma prismCancelFlip_inl_succ_mid {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3))
    (hdiag : k.val = i.val + 1) (hlast : ¬ i.val + 1 = n + 2) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inl (⟨i.val + 1, by have := i.isLt; omega⟩, k) := by
  have hnot : ¬ k.val < i.val := by omega
  have hneq : ¬ k.val = i.val := by omega
  simp only [prismCancelFlip, dif_neg hnot, dif_neg hneq,
    dif_pos hdiag, dif_neg hlast]

private lemma prismCancelFlip_inl_gt {n : ℕ}
    (i : Fin (n + 2)) (k : Fin (n + 3)) (h : i.val + 1 < k.val) :
    prismCancelFlip (Sum.inl (i, k) : PrismCancelIndex n) =
      Sum.inr (Sum.inl
        (k.pred (fin_ne_zero_of_val_pos k (by omega)), i.castLT (by
          have := i.isLt
          have := k.isLt
          omega))) := by
  have hnot : ¬ k.val < i.val := by omega
  have hneq0 : ¬ k.val = i.val := by omega
  have hneq1 : ¬ k.val = i.val + 1 := by omega
  simp only [prismCancelFlip, dif_neg hnot, dif_neg hneq0, dif_neg hneq1]

private lemma prismCancelFlip_inr_inl_le {n : ℕ}
    (k : Fin (n + 2)) (i : Fin (n + 1)) (h : k.val ≤ i.val) :
    prismCancelFlip (Sum.inr (Sum.inl (k, i)) : PrismCancelIndex n) =
      Sum.inl (i.succ, k.castSucc) := by
  simp only [prismCancelFlip, dif_pos h]

private lemma prismCancelFlip_inr_inl_gt {n : ℕ}
    (k : Fin (n + 2)) (i : Fin (n + 1)) (h : i.val < k.val) :
    prismCancelFlip (Sum.inr (Sum.inl (k, i)) : PrismCancelIndex n) =
      Sum.inl (i.castSucc, k.succ) := by
  have hnot : ¬ k.val ≤ i.val := by omega
  simp only [prismCancelFlip, dif_neg hnot]

private lemma prismCancelFlip_involutive {n : ℕ} (q : PrismCancelIndex n) :
    prismCancelFlip (prismCancelFlip q) = q := by
  obtain (⟨i, k⟩ | ⟨k, i⟩ | ε) := q
  · rcases lt_trichotomy k.val i.val with hlt | heq | hgt
    · rw [prismCancelFlip_inl_lt i k hlt]
      have hle :
          (k.castLT (by omega) : Fin (n + 2)).val ≤
            (i.pred (fin_ne_zero_of_val_pos i (by omega)) : Fin (n + 1)).val := by
        simp only [Fin.val_castLT, Fin.val_pred]
        omega
      rw [prismCancelFlip_inr_inl_le _ _ hle]
      simp only [Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩ <;>
        first
          | trivial
          | (apply Fin.ext <;>
             simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
               Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
             omega)
    · by_cases hi0 : i.val = 0
      · have hnot : ¬ k.val < i.val := by omega
        rw [prismCancelFlip_inl_eq_zero i k hnot heq hi0]
        change Sum.inl ((0 : Fin (n + 2)), (0 : Fin (n + 3))) = Sum.inl (i, k)
        simp only [Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩ <;>
          first
            | trivial
            | (apply Fin.ext <;>
               simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
                 Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
               omega)
      · have hipos : 0 < i.val := by omega
        have hnot : ¬ k.val < i.val := by omega
        rw [prismCancelFlip_inl_eq_pos i k hnot heq hi0]
        let j : Fin (n + 2) := prismPrevIndex i hipos
        have hjdiag : k.val = j.val + 1 := by
          simp only [j, prismPrevIndex_val]
          omega
        have hjlast : ¬ j.val + 1 = n + 2 := by
          simp only [j, prismPrevIndex_val]
          have := i.isLt
          omega
        rw [prismCancelFlip_inl_succ_mid j k hjdiag hjlast]
        simp only [Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩ <;>
          first
            | trivial
            | (apply Fin.ext <;>
               simp only [j, Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
                 Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
               omega)
    · by_cases hdiag : k.val = i.val + 1
      · by_cases hlast : i.val + 1 = n + 2
        · rw [prismCancelFlip_inl_succ_last i k hdiag hlast]
          change Sum.inl (Fin.last (n + 1), Fin.last (n + 2)) = Sum.inl (i, k)
          simp only [Sum.inl.injEq, Prod.mk.injEq]
          refine ⟨?_, ?_⟩ <;>
            first
              | trivial
              | (apply Fin.ext <;>
                 simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
                   Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
                 omega)
        · rw [prismCancelFlip_inl_succ_mid i k hdiag hlast]
          let j : Fin (n + 2) := ⟨i.val + 1, by have := i.isLt; omega⟩
          have hnot : ¬ k.val < j.val := by
            simp only [j]
            omega
          have heqj : k.val = j.val := by
            simp only [j]
            omega
          have hj0 : ¬ j.val = 0 := by
            simp only [j]
            omega
          rw [prismCancelFlip_inl_eq_pos j k hnot heqj hj0]
          simp only [Sum.inl.injEq, Prod.mk.injEq]
          refine ⟨?_, ?_⟩ <;>
            first
              | trivial
              | (apply Fin.ext <;>
                 simp only [j, Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
                   Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
                 omega)
      · have hfar : i.val + 1 < k.val := by omega
        rw [prismCancelFlip_inl_gt i k hfar]
        have hback :
            (i.castLT (by
              have := i.isLt
              have := k.isLt
              omega) : Fin (n + 1)).val <
              (k.pred (fin_ne_zero_of_val_pos k (by omega)) : Fin (n + 2)).val := by
          simp only [Fin.val_castLT, Fin.val_pred]
          omega
        rw [prismCancelFlip_inr_inl_gt _ _ hback]
        simp only [Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩ <;>
          first
            | trivial
            | (apply Fin.ext <;>
               simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
                 Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
               omega)
  · by_cases hle : k.val ≤ i.val
    · rw [prismCancelFlip_inr_inl_le k i hle]
      have hlt : (k.castSucc : Fin (n + 3)).val < (i.succ : Fin (n + 2)).val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [prismCancelFlip_inl_lt _ _ hlt]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩ <;>
        first
          | trivial
          | (apply Fin.ext <;>
             simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
               Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
             omega)
    · have hgt : i.val < k.val := by omega
      rw [prismCancelFlip_inr_inl_gt k i hgt]
      have hfar :
          (i.castSucc : Fin (n + 2)).val + 1 < (k.succ : Fin (n + 3)).val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [prismCancelFlip_inl_gt _ _ hfar]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩ <;>
        first
          | trivial
          | (apply Fin.ext <;>
             simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred, Fin.val_castLT,
               Fin.val_zero, Fin.val_last, prismPrevIndex_val] <;>
             omega)
  · cases ε <;> simp [prismCancelFlip]

private lemma prismCancelFlip_ne {n : ℕ} (q : PrismCancelIndex n) :
    prismCancelFlip q ≠ q := by
  obtain (⟨i, k⟩ | ⟨k, i⟩ | ε) := q
  · have hi := i.isLt
    have hk := k.isLt
    simp only [prismCancelFlip]
    split_ifs <;>
      (try simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_pred, Fin.val_castLT, Fin.val_castSucc,
        Fin.val_succ, Fin.val_zero, Fin.val_last, prismPrevIndex_val,
        reduceCtorEq, not_false_eq_true, not_lt, not_le]) <;>
      (first | rfl | omega | (exfalso; omega))
  · have hi := i.isLt
    have hk := k.isLt
    simp only [prismCancelFlip]
    split_ifs <;>
      (try simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_pred, Fin.val_castLT, Fin.val_castSucc,
        Fin.val_succ, Fin.val_zero, Fin.val_last, prismPrevIndex_val,
        reduceCtorEq, not_false_eq_true, not_lt, not_le]) <;>
      (first | rfl | omega | (exfalso; omega))
  · cases ε <;> simp [prismCancelFlip, Fin.ext_iff]

private lemma prism_sign_diag_next {n : ℕ} (i : Fin (n + 2))
    (hi : i.val + 1 < n + 2) :
    (-1 : ℤ) ^ (i.val + (i.val + 1)) =
      -((-1 : ℤ) ^ ((i.val + 1) + (i.val + 1))) := by
  rw [show (i.val + 1) + (i.val + 1) = (i.val + (i.val + 1)) + 1 by omega,
    pow_succ]
  ring

private lemma prism_sign_last (n : ℕ) :
    (-1 : ℤ) ^ ((Fin.last (n + 1)).val + (Fin.last (n + 2)).val) = -1 := by
  simp only [Fin.val_last]
  rw [show n + 1 + (n + 2) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]
  norm_num

private lemma prism_diag_next {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (hi : i.val + 1 < n + 2) :
    (prismSimplex i σ).comp
        (face (Fin.castSucc (⟨i.val + 1, hi⟩ : Fin (n + 2)))) =
      (prismSimplex (⟨i.val + 1, hi⟩ : Fin (n + 2)) σ).comp
        (face (Fin.castSucc (⟨i.val + 1, hi⟩ : Fin (n + 2)))) := by
  let j : Fin (n + 2) := ⟨i.val + 1, hi⟩
  have hj : 0 < j.val := by simp [j]
  have hp : prismPrevIndex j hj = i := by
    apply Fin.ext
    simp [j, prismPrevIndex]
  simpa [j, hp] using (prism_diag (X := X) σ j hj).symm

private lemma prismCancel_boundary_pair {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (k : Fin (n + 3)) :
    prismCancelTerm σ (Sum.inl (i, k)) +
        prismCancelTerm σ (prismCancelFlip (Sum.inl (i, k))) = 0 := by
  classical
  rcases prism_face_cases i k with hki | hrest
  · simp only [prismCancelTerm, prismCancelFlip, dif_pos hki,
      prismBoundaryTerm, prismInputBoundaryTerm]
    rw [prism_comp_face_v σ i k hki, prism_sign_v i k hki]
    simp [Fin.val_castLT, Fin.val_pred]
  · rcases hrest with hdiag0 | hrest
    · have hnot : ¬ k.val < i.val := by omega
      have hk : k = Fin.castSucc i := by
        apply Fin.ext
        simpa using hdiag0
      subst k
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := by apply Fin.ext; simpa using hi0
        subst i
        simp only [prismCancelTerm, prismCancelFlip]
        simp [prismBoundaryTerm, prism_face_bot]
      · have hi : 0 < i.val := by omega
        simp only [prismCancelTerm, prismCancelFlip, dif_neg hnot,
          dif_pos hdiag0, dif_neg hi0, prismBoundaryTerm]
        simp only [Fin.val_castSucc]
        rw [prism_diag σ i hi, prism_sign_diag i hi]
        simp [prismPrevIndex, Fin.val_castSucc]
    · rcases hrest with hdiag1 | hik
      · have hnot0 : ¬ k.val < i.val := by omega
        have hnotdiag0 : ¬ k.val = i.val := by omega
        by_cases hilast : i.val + 1 = n + 2
        · have hi : i = Fin.last (n + 1) := by
            apply Fin.ext
            simp [Fin.val_last]
            omega
          have hk : k = Fin.last (n + 2) := by
            apply Fin.ext
            simp [Fin.val_last]
            omega
          subst i
          subst k
          simp only [prismCancelTerm, prismCancelFlip]
          rw [show prismBoundaryTerm σ (Fin.last (n + 1), Fin.last (n + 2)) =
              (-1 : ℤ) ^ ((Fin.last (n + 1)).val + (Fin.last (n + 2)).val) •
                Finsupp.single ((prismSimplex (Fin.last (n + 1)) σ).comp
                  (face (Fin.last (n + 2)))) 1 by rfl]
          rw [prism_sign_last]
          simp [prism_face_top]
        · have hinext : i.val + 1 < n + 2 := by
            have hi := i.isLt
            omega
          let j : Fin (n + 2) := ⟨i.val + 1, hinext⟩
          have hk : k = Fin.castSucc j := by
            apply Fin.ext
            simp [j]
            omega
          subst k
          simp only [prismCancelTerm, prismCancelFlip, dif_neg hnot0,
            dif_neg hnotdiag0, dif_pos hdiag1, dif_neg hilast,
            prismBoundaryTerm]
          simp only [Fin.val_castSucc]
          rw [prism_diag_next σ i hinext, prism_sign_diag_next i hinext]
          simp [j]
      · have hnot0 : ¬ k.val < i.val := by omega
        have hnotdiag0 : ¬ k.val = i.val := by omega
        have hnotdiag1 : ¬ k.val = i.val + 1 := by omega
        simp only [prismCancelTerm, prismCancelFlip, dif_neg hnot0,
          dif_neg hnotdiag0, dif_neg hnotdiag1,
          prismBoundaryTerm, prismInputBoundaryTerm]
        rw [prism_comp_face_w σ i k hik, prism_sign_w i k hik]
        simp [Fin.val_pred, Fin.val_castLT]

private lemma prismCancel_pair {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (q : PrismCancelIndex n) :
    prismCancelTerm σ q + prismCancelTerm σ (prismCancelFlip q) = 0 := by
  rcases q with p | q
  · exact prismCancel_boundary_pair σ p.1 p.2
  · rcases q with p | ε
    · rcases p with ⟨k, i⟩
      have hInv := prismCancelFlip_involutive
        (Sum.inr (Sum.inl (k, i)) : PrismCancelIndex n)
      by_cases hki : k.val ≤ i.val
      · let b : Fin (n + 2) × Fin (n + 3) := (i.succ, k.castSucc)
        have hflip : prismCancelFlip
            (Sum.inr (Sum.inl (k, i)) : PrismCancelIndex n) = Sum.inl b := by
          simp [prismCancelFlip, hki, b]
        have hb := prismCancel_boundary_pair σ b.1 b.2
        rw [hflip] at hInv ⊢
        rw [hInv] at hb
        simpa [add_comm] using hb
      · have hik : i.val < k.val := by omega
        let b : Fin (n + 2) × Fin (n + 3) := (i.castSucc, k.succ)
        have hflip : prismCancelFlip
            (Sum.inr (Sum.inl (k, i)) : PrismCancelIndex n) = Sum.inl b := by
          simp [prismCancelFlip, hki, b]
        have hb := prismCancel_boundary_pair σ b.1 b.2
        rw [hflip] at hInv ⊢
        rw [hInv] at hb
        simpa [add_comm] using hb
    · cases ε
      · have hInv := prismCancelFlip_involutive
          (Sum.inr (Sum.inr false) : PrismCancelIndex n)
        let b : Fin (n + 2) × Fin (n + 3) :=
          (Fin.last (n + 1), Fin.last (n + 2))
        have hflip : prismCancelFlip
            (Sum.inr (Sum.inr false) : PrismCancelIndex n) = Sum.inl b := by
          rfl
        have hb := prismCancel_boundary_pair σ b.1 b.2
        rw [hflip] at hInv ⊢
        rw [hInv] at hb
        simpa [add_comm] using hb
      · have hInv := prismCancelFlip_involutive
          (Sum.inr (Sum.inr true) : PrismCancelIndex n)
        let b : Fin (n + 2) × Fin (n + 3) :=
          ((0 : Fin (n + 2)), (0 : Fin (n + 3)))
        have hflip : prismCancelFlip
            (Sum.inr (Sum.inr true) : PrismCancelIndex n) = Sum.inl b := by
          rfl
        have hb := prismCancel_boundary_pair σ b.1 b.2
        rw [hflip] at hInv ⊢
        rw [hInv] at hb
        simpa [add_comm] using hb

private lemma prismCancel_sum {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    ∑ q : PrismCancelIndex n, prismCancelTerm σ q = 0 := by
  classical
  simpa using (Finset.sum_ninvolution
      (s := (Finset.univ : Finset (PrismCancelIndex n)))
      (f := prismCancelTerm σ) prismCancelFlip
      (prismCancel_pair σ)
      (fun q _ => prismCancelFlip_ne q)
      (fun _ => Finset.mem_univ _)
      (fun q => prismCancelFlip_involutive q))

private lemma prismCancel_sum_expand {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    (∑ q : PrismCancelIndex n, prismCancelTerm σ q) =
      (∑ i : Fin (n + 2), ∑ k : Fin (n + 3), prismBoundaryTerm σ (i, k)) +
      (∑ k : Fin (n + 2), ∑ i : Fin (n + 1), prismInputBoundaryTerm σ (k, i)) -
      Finsupp.single (incl₁.comp σ) 1 + Finsupp.single (incl₀.comp σ) 1 := by
  classical
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp [prismCancelTerm]
  abel

private lemma prism_identity_single_expanded {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    (∑ i : Fin (n + 2), ∑ k : Fin (n + 3), prismBoundaryTerm σ (i, k)) +
        (∑ k : Fin (n + 2), ∑ i : Fin (n + 1), prismInputBoundaryTerm σ (k, i)) =
      Finsupp.single (incl₁.comp σ) 1 - Finsupp.single (incl₀.comp σ) 1 := by
  have hzero := prismCancel_sum (X := X) σ
  rw [prismCancel_sum_expand] at hzero
  apply eq_sub_iff_add_eq.mpr
  apply eq_of_sub_eq_zero
  abel_nf at hzero ⊢
  exact hzero

private lemma prism_identity_single {n : ℕ} (σ : SingularSimplex (n + 1) X) :
    chainBoundary (X := X × PrismI) (n + 1)
        (prismOp (X := X) (n + 1) (Finsupp.single σ 1)) +
      prismOp (X := X) n (chainBoundary (X := X) n (Finsupp.single σ 1)) =
        endpointChainMap (X := X) true (n + 1) (Finsupp.single σ 1) -
        endpointChainMap (X := X) false (n + 1) (Finsupp.single σ 1) := by
  rw [partial_prismOp_single_expand, prismOp_partial_single_expand,
    prism_identity_single_expanded, endpointChainMap_single_one,
    endpointChainMap_single_zero]

private lemma prism_identity_linear (n : ℕ) :
    (chainBoundary (X := X × PrismI) (n + 1)).comp (prismOp (X := X) (n + 1)) +
        (prismOp (X := X) n).comp (chainBoundary (X := X) n) =
      endpointChainMap (X := X) true (n + 1) -
        endpointChainMap (X := X) false (n + 1) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show (fun₀ | σ => a) = a • Finsupp.single σ 1 by simp]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul]
  rw [prism_identity_single]

lemma prism_identity (n : ℕ) (c : SingularChain (n + 1) X) :
    chainBoundary (X := X × PrismI) (n + 1) (prismOp (X := X) (n + 1) c) +
        prismOp (X := X) n (chainBoundary (X := X) n c) =
      endpointChainMap (X := X) true (n + 1) c -
        endpointChainMap (X := X) false (n + 1) c := by
  exact LinearMap.congr_fun (prism_identity_linear (X := X) n) c

/-! ## §2c: turn an ordinary homotopy into the cylinder map used above. -/

noncomputable def homotopyCylinder {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) : C(X × I, Y) :=
  F.toContinuousMap.comp
    ((ContinuousMap.snd : C(X × I, I)).prodMk
      (ContinuousMap.fst : C(X × I, X)))

@[simp] lemma homotopyCylinder_comp_incl₀ {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) :
    (homotopyCylinder F).comp incl₀ = f := by
  ext x
  change F (0, x) = f x
  exact F.apply_zero x

@[simp] lemma homotopyCylinder_comp_incl₁ {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) :
    (homotopyCylinder F).comp incl₁ = g := by
  ext x
  change F (1, x) = g x
  exact F.apply_one x


/-! The positive-degree chain-level consequence needed for homotopy invariance.
This is deliberately added before quotient bookkeeping so the next dependency tests
forward §2c work as well as the finite involution cleanup. -/

lemma homotopy_chain_difference_succ {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (n : ℕ)
    (c : SingularChain (n + 1) X) (hc : c ∈ cycles (X := X) (n + 1)) :
    chainMap (n + 1) g c - chainMap (n + 1) f c ∈ boundaries (X := Y) (n + 1) := by
  let H : C(X × I, Y) := homotopyCylinder F
  have hc0 : chainBoundary (X := X) n c = 0 := hc
  have hp := prism_identity (X := X) n c
  rw [hc0, map_zero, add_zero] at hp
  refine ⟨chainMap (n + 2) H (prismOp (X := X) (n + 1) c), ?_⟩
  have hnat := congrArg
    (fun L => L (prismOp (X := X) (n + 1) c))
    (chainMap_boundary (X := X × I) (Y := Y) (n + 1) H)
  have hends := congrArg (chainMap (n + 1) H) hp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hnat
  rw [← hnat]
  have hcomp1 : H.comp incl₁ = g := by
    simpa [H] using homotopyCylinder_comp_incl₁ (X := X) F
  have hcomp0 : H.comp incl₀ = f := by
    simpa [H] using homotopyCylinder_comp_incl₀ (X := X) F
  have hdiff := congrArg
    (fun L => L c)
    (chainMap_cylinderEndpointDifference (X := X) (Y := Y) (n + 1) H)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hdiff
  rw [cylinderEndpointDifference_apply] at hdiff
  rw [hcomp1, hcomp0] at hdiff
  rw [← hdiff]
  exact hends

lemma homotopy_invariance_succ {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (n : ℕ) :
    homologyMap (X := X) (n + 1) f = homologyMap (X := X) (n + 1) g := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  rintro ⟨c, hc⟩
  rw [homologyMap_mk, homologyMap_mk]
  apply (Submodule.Quotient.eq _).2
  change chainMap (n + 1) f c - chainMap (n + 1) g c ∈ boundaries (X := Y) (n + 1)
  have h := homotopy_chain_difference_succ (X := X) F n c hc
  have hn := (boundaries (X := Y) (n + 1)).neg_mem h
  simpa only [neg_sub] using hn


/-! Degree zero is the remaining case of homotopy invariance.  Here there is no
lower boundary term: the unique prism over a singular 0-simplex has exactly its
two endpoint faces. -/

private lemma prism_identity_zero_single (σ : SingularSimplex 0 X) :
    chainBoundary (X := X × PrismI) 0
        (prismOp (X := X) 0 (Finsupp.single σ 1)) =
      endpointChainMap (X := X) true 0 (Finsupp.single σ 1) -
        endpointChainMap (X := X) false 0 (Finsupp.single σ 1) := by
  rw [prismOp_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    chainBoundary_single, simplexBoundary, Fin.sum_univ_two,
    endpointChainMap_single_one, endpointChainMap_single_zero]
  have hbot :
      (prismSimplex (0 : Fin 1) σ).comp (face (0 : Fin 2)) = incl₁.comp σ :=
    prism_face_bot σ
  have htop :
      (prismSimplex (0 : Fin 1) σ).comp (face (1 : Fin 2)) = incl₀.comp σ :=
    prism_face_top σ
  rw [hbot, htop]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  abel

private lemma prism_identity_zero_linear :
    (chainBoundary (X := X × PrismI) 0).comp (prismOp (X := X) 0) =
      endpointChainMap (X := X) true 0 - endpointChainMap (X := X) false 0 := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  rw [show (fun₀ | σ => a) = a • Finsupp.single σ 1 by simp]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_smul]
  rw [prism_identity_zero_single]

lemma prism_identity_zero (c : SingularChain 0 X) :
    chainBoundary (X := X × PrismI) 0 (prismOp (X := X) 0 c) =
      endpointChainMap (X := X) true 0 c - endpointChainMap (X := X) false 0 c := by
  exact LinearMap.congr_fun (prism_identity_zero_linear (X := X)) c

lemma homotopy_chain_difference_zero {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (c : SingularChain 0 X) :
    chainMap 0 g c - chainMap 0 f c ∈ boundaries (X := Y) 0 := by
  let H : C(X × I, Y) := homotopyCylinder F
  have hp := prism_identity_zero (X := X) c
  refine ⟨chainMap 1 H (prismOp (X := X) 0 c), ?_⟩
  have hnat := congrArg
    (fun L => L (prismOp (X := X) 0 c))
    (chainMap_boundary (X := X × I) (Y := Y) 0 H)
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat]
  have hends := congrArg (chainMap 0 H) hp
  have hcomp1 : H.comp incl₁ = g := by
    simpa [H] using homotopyCylinder_comp_incl₁ (X := X) F
  have hcomp0 : H.comp incl₀ = f := by
    simpa [H] using homotopyCylinder_comp_incl₀ (X := X) F
  have hdiff := congrArg
    (fun L => L c)
    (chainMap_cylinderEndpointDifference (X := X) (Y := Y) 0 H)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hdiff
  rw [cylinderEndpointDifference_apply] at hdiff
  rw [hcomp1, hcomp0] at hdiff
  rw [← hdiff]
  exact hends

lemma homotopy_invariance_zero {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) :
    homologyMap (X := X) 0 f = homologyMap (X := X) 0 g := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  rintro ⟨c, hc⟩
  rw [homologyMap_mk, homologyMap_mk]
  apply (Submodule.Quotient.eq _).2
  change chainMap 0 f c - chainMap 0 g c ∈ boundaries (X := Y) 0
  have h := homotopy_chain_difference_zero (X := X) F c
  have hn := (boundaries (X := Y) 0).neg_mem h
  simpa only [neg_sub] using hn

lemma homotopy_invariance {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (n : ℕ) :
    homologyMap (X := X) n f = homologyMap (X := X) n g := by
  cases n with
  | zero => exact homotopy_invariance_zero (X := X) F
  | succ n => exact homotopy_invariance_succ (X := X) F n


end Foundations.Homology.PrismHomotopyInvariance

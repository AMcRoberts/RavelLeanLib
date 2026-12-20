import Mathlib
import Foundations.Homology.SingularChains

namespace Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.SingularChains

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-1 — Functoriality, homology, and degree zero

/-! **Plain-language purpose of this block.**
A continuous map f : X → Y acts on singular simplices by composition, hence on chains by linear
extension. Because this action commutes with ∂, it descends to homology. H₀ is then unpacked
concretely: it records path components. The file constructs the comparison with the free abelian
group on path components in both directions and verifies the composites.
-/

SingularChain maps, induced maps on homology, reduced degree-zero homology, and path-component comparison.
-/

/-! ## JCT-1 — Functoriality of the free chain groups

The following definition is deliberately kept at the level of finsupps.  In
particular, no categorical singular-chain construction is hidden here.
-/

noncomputable def chainMap {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) : SingularChain n X →ₗ[ℤ] SingularChain n Y :=
  Finsupp.lmapDomain ℤ ℤ (fun σ => f.comp σ)

@[simp] lemma chainMap_single {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (σ : SingularSimplex n X) :
    chainMap n f (Finsupp.single σ 1) = Finsupp.single (f.comp σ) 1 := by
  simp [chainMap]

lemma chainMap_id (n : ℕ) :
    chainMap n (ContinuousMap.id X) = LinearMap.id := by
  ext c σ
  simp [chainMap]

lemma chainMap_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap n (g.comp f) = (chainMap n g).comp (chainMap n f) := by
  ext c σ
  simp [chainMap, Finsupp.lmapDomain_apply]

lemma augmentation_chain_boundary :
    augmentation (X := X) ∘ₗ chainBoundary 0 = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  change augmentation (X := X) (chainBoundary 0 (fun₀ | σ => a)) = 0
  rw [show (fun₀ | σ => a) = a • Finsupp.single σ 1 by simp]
  rw [map_smul, chainBoundary_single]
  simp [simplexBoundary, augmentation]

lemma chainMap_boundary {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) :
    (chainMap n f).comp (chainBoundary (X := X) n) =
      (chainBoundary (X := Y) n).comp (chainMap (n + 1) f) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  change chainMap n f (chainBoundary n (fun₀ | σ => a)) =
    chainBoundary n (chainMap (n + 1) f (fun₀ | σ => a))
  rw [show (fun₀ | σ => a) = a • Finsupp.single σ 1 by simp]
  simp only [map_smul, chainBoundary_single, chainMap_single]
  simp [simplexBoundary, chainMap]

@[simp] lemma chainMap_zero {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) : chainMap n f 0 = 0 := by
  simp

@[simp] lemma chainMap_add {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (c d : SingularChain n X) :
    chainMap n f (c + d) = chainMap n f c + chainMap n f d := by
  simp

@[simp] lemma chainMap_smul {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (a : ℤ) (c : SingularChain n X) :
    chainMap n f (a • c) = a • chainMap n f c := by
  simp



/-! ## §1 (continued): maps on homology

The quotient is taken after restricting chains to cycles.  This keeps the
construction entirely in the category of `ℤ`-modules and makes the one fact
needed for descent quite explicit: a chain map takes boundaries to
boundaries.
-/

noncomputable def cycleMap {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) : cycles (X := X) n →ₗ[ℤ] cycles (X := Y) n :=
  ((chainMap n f).domRestrict (cycles (X := X) n)).codRestrict (cycles (X := Y) n) (by
    intro c
    cases n with
    | zero => simp [cycles]
    | succ n =>
      change chainBoundary n (chainMap (n + 1) f c) = 0
      have hb := congrArg (fun L => L (c : SingularChain (n + 1) X))
        (chainMap_boundary (X := X) n f)
      calc
        chainBoundary n (chainMap (n + 1) f c) =
            chainMap n f (chainBoundary n c) := hb.symm
        _ = 0 := by rw [c.property]; simp)

lemma cycleMap_boundary {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) :
    (boundaries (X := X) n).comap (cycles (X := X) n).subtype ≤
      ((boundaries (X := Y) n).comap (cycles (X := Y) n).subtype).comap
        (cycleMap n f) := by
  intro c hc
  rcases hc with ⟨d, hd⟩
  refine ⟨chainMap (n + 1) f d, ?_⟩
  change chainBoundary n (chainMap (n + 1) f d) =
    (cycleMap n f c : SingularChain n Y)
  have hb := congrArg (fun L => L d) (chainMap_boundary (X := X) n f)
  calc
    chainBoundary n (chainMap (n + 1) f d) = chainMap n f (chainBoundary n d) := hb.symm
    _ = chainMap n f ((cycles (X := X) n).subtype c) := congrArg (chainMap n f) hd
    _ = (cycleMap n f c : SingularChain n Y) := rfl

noncomputable def homologyMap {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) : Homology n X →ₗ[ℤ] Homology n Y :=
  Submodule.mapQ
    ((boundaries (X := X) n).comap (cycles (X := X) n).subtype)
    ((boundaries (X := Y) n).comap (cycles (X := Y) n).subtype)
    (cycleMap n f) (cycleMap_boundary n f)

@[simp] lemma homologyMap_mk {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (c : SingularChain n X) (hc : c ∈ cycles (X := X) n) :
    homologyMap n f (Submodule.Quotient.mk ⟨c, hc⟩) =
      Submodule.Quotient.mk ⟨chainMap n f c,
        (cycleMap n f ⟨c, hc⟩).property⟩ := by
  rfl

@[simp] lemma homologyMap_homologyClass {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingularChain n X) (hc : c ∈ cycles (X := X) n) :
    homologyMap n f (homologyClass n c hc) =
      homologyClass n (chainMap n f c)
        (show chainMap n f c ∈ cycles (X := Y) n from
          (cycleMap n f ⟨c, hc⟩).property) := by
  rfl

lemma homologyMap_id (n : ℕ) :
    homologyMap (X := X) n (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rcases c with ⟨c, hc⟩
  change Submodule.Quotient.mk (cycleMap (X := X) n (ContinuousMap.id X) ⟨c, hc⟩) =
    Submodule.Quotient.mk ⟨c, hc⟩
  have he : cycleMap (X := X) n (ContinuousMap.id X) ⟨c, hc⟩ = ⟨c, hc⟩ := by
    apply Subtype.ext
    simp [cycleMap, chainMap_id]
  exact congrArg Submodule.Quotient.mk he

lemma homologyMap_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    homologyMap n (g.comp f) =
      (homologyMap n g).comp (homologyMap n f) := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rcases c with ⟨c, hc⟩
  change Submodule.Quotient.mk (cycleMap n (g.comp f) ⟨c, hc⟩) =
    Submodule.Quotient.mk (cycleMap n g (cycleMap n f ⟨c, hc⟩))
  have he : cycleMap n (g.comp f) ⟨c, hc⟩ =
      cycleMap n g (cycleMap n f ⟨c, hc⟩) := by
    apply Subtype.ext
    simp [cycleMap, chainMap_comp]
  exact congrArg Submodule.Quotient.mk he

noncomputable def descendedAugmentation : Homology 0 X →ₗ[ℤ] ℤ :=
  ((boundaries (X := X) 0).comap (cycles (X := X) 0).subtype).liftQ
    (augmentation (X := X) ∘ₗ (cycles (X := X) 0).subtype) (by
      intro c hc
      rcases hc with ⟨d, hd⟩
      change augmentation (X := X) ((cycles (X := X) 0).subtype c) = 0
      rw [← hd]
      exact LinearMap.congr_fun (augmentation_chain_boundary (X := X)) d)

noncomputable def reducedZero (X : Type*) [TopologicalSpace X] :
    Submodule ℤ (Homology 0 X) := LinearMap.ker (descendedAugmentation (X := X))

lemma mem_reducedZero_iff (z : Homology 0 X) :
    z ∈ reducedZero X ↔ descendedAugmentation z = 0 :=
  Iff.rfl

lemma descendedAugmentation_mk (c : SingularChain 0 X) (hc : c ∈ cycles (X := X) 0) :
    descendedAugmentation (X := X) (Submodule.Quotient.mk ⟨c, hc⟩) = augmentation c := by
  rfl


variable {X : Type*} [TopologicalSpace X]

/-! ## §1 (continued): reduced functoriality -/

lemma augmentation_chainMap {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) :
    (augmentation (X := Y)).comp (chainMap 0 f) = augmentation (X := X) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  change augmentation (X := Y) (chainMap 0 f (Finsupp.single σ a)) =
    augmentation (X := X) (Finsupp.single σ a)
  have hs : Finsupp.single σ a = a • Finsupp.single σ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, chainMap_single]
  simp [augmentation]

lemma descendedAugmentation_homologyMap {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) (z : Homology 0 X) :
    descendedAugmentation (X := Y) (homologyMap 0 f z) =
      descendedAugmentation (X := X) z := by
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rcases c with ⟨c, hc⟩
  change augmentation (X := Y) (chainMap 0 f c) = augmentation (X := X) c
  exact LinearMap.congr_fun (augmentation_chainMap f) c

noncomputable def reducedMapZero {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) : reducedZero X →ₗ[ℤ] reducedZero Y :=
  ((homologyMap 0 f).domRestrict (reducedZero X)).codRestrict (reducedZero Y) (by
    intro z
    change descendedAugmentation (X := Y) (homologyMap 0 f z) = 0
    calc
      descendedAugmentation (X := Y) (homologyMap 0 f z) =
          descendedAugmentation (X := X) z := descendedAugmentation_homologyMap f z
      _ = 0 := z.property)


open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-1 — Degree-zero homology and path components -/

/-- The point represented by a singular 0-simplex.  The domain `Δ⁰` is unique. -/
noncomputable def simplexZeroPoint (σ : SingularSimplex 0 X) : X :=
  σ default

/-- The singular 0-simplex concentrated at a point. -/
noncomputable def pointSimplexZero (x : X) : SingularSimplex 0 X :=
  ContinuousMap.const _ x

@[simp] lemma simplexZeroPoint_pointSimplexZero (x : X) :
    simplexZeroPoint (pointSimplexZero x) = x := by
  rfl

lemma pointSimplexZero_simplexZeroPoint (σ : SingularSimplex 0 X) :
    pointSimplexZero (simplexZeroPoint σ) = σ := by
  apply ContinuousMap.ext
  intro t
  have ht : t = (default : stdSimplex ℝ (Fin 1)) := Subsingleton.elim _ _
  subst t
  rfl

/-- Send each singular vertex to its path component. -/
noncomputable def pi0ChainMap : SingularChain 0 X →ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun σ => ZerothHomotopy.mk (simplexZeroPoint σ))

@[simp] lemma pi0ChainMap_single (σ : SingularSimplex 0 X) (a : ℤ) :
    pi0ChainMap (X := X) (Finsupp.single σ a) =
      Finsupp.single (ZerothHomotopy.mk (simplexZeroPoint σ)) a := by
  simp [pi0ChainMap]


abbrev I := unitInterval

/-- The second barycentric coordinate identifies `Δ¹` with the unit interval. -/
noncomputable def simplexOneToInterval : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨fun t => ⟨t 1, by
      constructor
      · exact stdSimplex.zero_le t 1
      · have h0 := stdSimplex.zero_le t 0
        have hs := stdSimplex.sum_eq_one t
        rw [Fin.sum_univ_two] at hs
        linarith⟩,
    by
      apply Continuous.subtype_mk
      exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val⟩

/-- The inverse affine parametrization `s ↦ (1-s,s)` of the standard 1-simplex. -/
noncomputable def intervalToSimplexOne : C(I, stdSimplex ℝ (Fin 2)) :=
  ⟨fun s => ⟨![1 - (s : ℝ), (s : ℝ)], by
      intro j
      fin_cases j
      · exact sub_nonneg.mpr s.property.2
      · exact s.property.1, by
      rw [Fin.sum_univ_two]
      simp⟩,
    by
      apply Continuous.subtype_mk
      refine continuous_pi (fun j => ?_)
      fin_cases j
      · exact continuous_const.sub continuous_subtype_val
      · exact continuous_subtype_val⟩

/-- A singular 1-simplex, read through the explicit affine parametrization of `Δ¹`,
gives the path between its two vertices. -/
noncomputable def simplexOnePath (σ : SingularSimplex 1 X) :
    Path (σ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 1)) where
  toContinuousMap := σ.comp intervalToSimplexOne
  source' := by
    apply congrArg σ
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [intervalToSimplexOne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, stdSimplex.vertex_coe, stdSimplex.vertex, Pi.single_apply]
  target' := by
    apply congrArg σ
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [intervalToSimplexOne, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, stdSimplex.vertex_coe, stdSimplex.vertex, Pi.single_apply]

private lemma stdSimplex_map_default {m : ℕ} (g : Fin 1 → Fin (m + 1)) :
    stdSimplex.map g (default : stdSimplex ℝ (Fin 1)) =
      stdSimplex.vertex (g 0) := by
  have hd : (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 :=
    Subsingleton.elim _ _
  rw [hd]
  apply Subtype.ext
  funext j
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Fin.sum_univ_one, stdSimplex.vertex_coe, Pi.single_apply, eq_comm]

lemma face_one_zero_point (σ : SingularSimplex 1 X) :
    simplexZeroPoint (σ.comp (face (0 : Fin 2))) = σ (stdSimplex.vertex 1) := by
  unfold simplexZeroPoint
  apply congrArg σ
  change stdSimplex.map (Fin.succAbove (0 : Fin 2))
      (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 1
  rw [stdSimplex_map_default,
    show Fin.succAbove (0 : Fin 2) 0 = 1 from by decide]

lemma face_one_one_point (σ : SingularSimplex 1 X) :
    simplexZeroPoint (σ.comp (face (1 : Fin 2))) = σ (stdSimplex.vertex 0) := by
  unfold simplexZeroPoint
  apply congrArg σ
  change stdSimplex.map (Fin.succAbove (1 : Fin 2))
      (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0
  rw [stdSimplex_map_default,
    show Fin.succAbove (1 : Fin 2) 0 = 0 from by decide]

lemma pi0ChainMap_boundary_single (σ : SingularSimplex 1 X) :
    pi0ChainMap (X := X) (chainBoundary 0 (Finsupp.single σ 1)) = 0 := by
  rw [chainBoundary_single]
  simp only [simplexBoundary, map_sum, map_smul, pi0ChainMap_single]
  rw [Fin.sum_univ_two, face_one_zero_point, face_one_one_point]
  have hp : ZerothHomotopy.mk (σ (stdSimplex.vertex 0)) =
      ZerothHomotopy.mk (σ (stdSimplex.vertex 1)) :=
    ZerothHomotopy.sound (simplexOnePath σ)
  rw [hp]
  simp

lemma pi0ChainMap_boundary :
    (pi0ChainMap (X := X)).comp (chainBoundary (X := X) 0) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  change pi0ChainMap (X := X) (chainBoundary 0 (Finsupp.single σ a)) = 0
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
  simp only [map_smul, pi0ChainMap_boundary_single, smul_zero]

/-- The component-count map descends from 0-cycles to `H₀`. -/
noncomputable def H0ToPi0 : Homology 0 X →ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) :=
  ((boundaries (X := X) 0).comap (cycles (X := X) 0).subtype).liftQ
    ((pi0ChainMap (X := X)).comp (cycles (X := X) 0).subtype) (by
      intro c hc
      rcases hc with ⟨d, hd⟩
      change pi0ChainMap (X := X) ((cycles (X := X) 0).subtype c) = 0
      rw [← hd]
      exact LinearMap.congr_fun (pi0ChainMap_boundary (X := X)) d)

lemma H0ToPi0_mk (c : SingularChain 0 X) :
    H0ToPi0 (X := X) (Submodule.Quotient.mk ⟨c, by simp [cycles]⟩) =
      pi0ChainMap (X := X) c := by
  rfl


/-! ## §1 parallel lane: inverse map from path components to `H₀` -/

noncomputable def pointH0 (x : X) : Homology 0 X :=
  homologyClass 0 (Finsupp.single (pointSimplexZero x) 1) (by simp [cycles])

noncomputable def pathSimplexZero {x y : X} (p : Path x y) : SingularSimplex 1 X :=
  p.toContinuousMap.comp simplexOneToInterval

lemma pathSimplexZero_source {x y : X} (p : Path x y) :
    simplexZeroPoint ((pathSimplexZero p).comp (face (1 : Fin 2))) = x := by
  rw [face_one_one_point]
  change p (simplexOneToInterval (stdSimplex.vertex 0)) = x
  have h : simplexOneToInterval (stdSimplex.vertex 0) = (0 : I) := by
    apply Subtype.ext
    simp [simplexOneToInterval, stdSimplex.vertex_coe, Pi.single_apply]
  rw [h]
  exact p.source

lemma pathSimplexZero_target {x y : X} (p : Path x y) :
    simplexZeroPoint ((pathSimplexZero p).comp (face (0 : Fin 2))) = y := by
  rw [face_one_zero_point]
  change p (simplexOneToInterval (stdSimplex.vertex 1)) = y
  have h : simplexOneToInterval (stdSimplex.vertex 1) = (1 : I) := by
    apply Subtype.ext
    simp [simplexOneToInterval, stdSimplex.vertex_coe, Pi.single_apply]
  rw [h]
  exact p.target

lemma pointH0_eq_of_path {x y : X} (p : Path x y) : pointH0 x = pointH0 y := by
  apply (Submodule.Quotient.eq _).2
  change Finsupp.single (pointSimplexZero x) 1 -
      Finsupp.single (pointSimplexZero y) 1 ∈ boundaries (X := X) 0
  have hb : chainBoundary (X := X) 0 (Finsupp.single (pathSimplexZero p) 1) =
      Finsupp.single (pointSimplexZero y) 1 -
        Finsupp.single (pointSimplexZero x) 1 := by
    rw [chainBoundary_single, simplexBoundary, Fin.sum_univ_two]
    have h0 : (pathSimplexZero p).comp (face (0 : Fin 2)) = pointSimplexZero y := by
      rw [← pointSimplexZero_simplexZeroPoint
        ((pathSimplexZero p).comp (face (0 : Fin 2))), pathSimplexZero_target]
    have h1 : (pathSimplexZero p).comp (face (1 : Fin 2)) = pointSimplexZero x := by
      rw [← pointSimplexZero_simplexZeroPoint
        ((pathSimplexZero p).comp (face (1 : Fin 2))), pathSimplexZero_source]
    rw [h0, h1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
    abel
  have hm : Finsupp.single (pointSimplexZero y) 1 -
      Finsupp.single (pointSimplexZero x) 1 ∈ boundaries (X := X) 0 :=
    ⟨Finsupp.single (pathSimplexZero p) 1, hb⟩
  have hn := (boundaries (X := X) 0).neg_mem hm
  simpa only [neg_sub] using hn

noncomputable def componentH0 : ZerothHomotopy X → Homology 0 X :=
  ZerothHomotopy.lift (pointH0 (X := X))
    (fun {_ _} p => pointH0_eq_of_path (X := X) p)

@[simp] lemma componentH0_mk (x : X) :
    componentH0 (X := X) (ZerothHomotopy.mk x) = pointH0 x := rfl

noncomputable def Pi0ToH0 : (ZerothHomotopy X →₀ ℤ) →ₗ[ℤ] Homology 0 X :=
  Finsupp.linearCombination ℤ (componentH0 (X := X))

@[simp] lemma Pi0ToH0_single (q : ZerothHomotopy X) (a : ℤ) :
    Pi0ToH0 (X := X) (Finsupp.single q a) = a • componentH0 (X := X) q := by
  simp [Pi0ToH0]


/-! ##  concrete H₀ inverse calculations -/

@[simp] lemma H0ToPi0_pointH0 (x : X) :
    H0ToPi0 (X := X) (pointH0 x) =
      Finsupp.single (ZerothHomotopy.mk x) 1 := by
  unfold pointH0 homologyClass
  rw [H0ToPi0_mk, pi0ChainMap_single]
  simp

lemma Pi0ToH0_pi0ChainMap_single (σ : SingularSimplex 0 X) (a : ℤ) :
    Pi0ToH0 (X := X) (pi0ChainMap (X := X) (Finsupp.single σ a)) =
      a • homologyClass 0 (Finsupp.single σ 1) (by simp [cycles]) := by
  rw [pi0ChainMap_single, Pi0ToH0_single]
  change a • pointH0 (simplexZeroPoint σ) = _
  unfold pointH0
  rw [pointSimplexZero_simplexZeroPoint]


lemma H0ToPi0_componentH0 (q : ZerothHomotopy X) :
    H0ToPi0 (X := X) (componentH0 (X := X) q) = Finsupp.single q 1 := by
  refine Quotient.inductionOn q ?_
  intro x
  show H0ToPi0 (X := X) (componentH0 (X := X) (ZerothHomotopy.mk x)) =
    Finsupp.single (ZerothHomotopy.mk x) 1
  rw [componentH0_mk, H0ToPi0_pointH0]

lemma H0ToPi0_comp_Pi0ToH0 :
    (H0ToPi0 (X := X)).comp (Pi0ToH0 (X := X)) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro q a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi0ToH0_single, map_smul,
    H0ToPi0_componentH0, Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ## parallel lane: finish the second `H₀ ↔ ℤ[π₀]` composite

The quotient map from all 0-chains to `H₀` is linear because every 0-chain is a cycle.
Writing it explicitly lets the remaining composite be proved first on chain generators and
then by quotient induction. -/

noncomputable def chainZeroToCycles : SingularChain 0 X →ₗ[ℤ] cycles (X := X) 0 where
  toFun c := ⟨c, by simp [cycles]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def chainZeroToH0 : SingularChain 0 X →ₗ[ℤ] Homology 0 X :=
  ((boundaries (X := X) 0).comap (cycles (X := X) 0).subtype).mkQ.comp
    (chainZeroToCycles (X := X))

@[simp] lemma chainZeroToH0_apply (c : SingularChain 0 X) :
    chainZeroToH0 (X := X) c = homologyClass 0 c (by simp [cycles]) := by
  rfl

lemma Pi0ToH0_comp_pi0ChainMap :
    (Pi0ToH0 (X := X)).comp (pi0ChainMap (X := X)) = chainZeroToH0 (X := X) := by
  classical
  apply Finsupp.lhom_ext
  intro σ a
  simp only [LinearMap.comp_apply]
  rw [show Finsupp.single σ a = a • Finsupp.single σ 1 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
  simp only [map_smul, Pi0ToH0_pi0ChainMap_single, chainZeroToH0_apply, one_smul]

lemma Pi0ToH0_comp_H0ToPi0 :
    (Pi0ToH0 (X := X)).comp (H0ToPi0 (X := X)) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  rintro ⟨c, hc⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, H0ToPi0_mk]
  have h := LinearMap.congr_fun (Pi0ToH0_comp_pi0ChainMap (X := X)) c
  simpa only [LinearMap.comp_apply, chainZeroToH0_apply, homologyClass] using h

lemma Pi0ToH0_leftInverse_H0ToPi0 :
    Function.LeftInverse (Pi0ToH0 (X := X)) (H0ToPi0 (X := X)) := by
  intro z
  exact LinearMap.congr_fun (Pi0ToH0_comp_H0ToPi0 (X := X)) z

lemma H0ToPi0_injective : Function.Injective (H0ToPi0 (X := X)) :=
  (Pi0ToH0_leftInverse_H0ToPi0 (X := X)).injective

lemma Pi0ToH0_surjective : Function.Surjective (Pi0ToH0 (X := X)) :=
  (Pi0ToH0_leftInverse_H0ToPi0 (X := X)).surjective

noncomputable def H0EquivPi0 : Homology 0 X ≃ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) :=
  LinearEquiv.ofLinear (H0ToPi0 (X := X)) (Pi0ToH0 (X := X))
    (H0ToPi0_comp_Pi0ToH0 (X := X)) (Pi0ToH0_comp_H0ToPi0 (X := X))




end Foundations.Homology.SingularHomologyFunctoriality

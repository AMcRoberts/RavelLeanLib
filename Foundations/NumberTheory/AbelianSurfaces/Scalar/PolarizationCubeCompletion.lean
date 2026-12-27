/- Ravel Project, various models
Degree-one product Čech splitting and square-zero frame correction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizationLocalFrames

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

section ProductCochains

variable {k : Type*} [Field k]
variable {G H : Type*} [AddCommGroup G] [Module k G] [AddCommGroup H] [Module k H]
variable {A₀ A₁ B₀ B₁ : Type*}
  [AddCommGroup A₀] [Module k A₀] [AddCommGroup A₁] [Module k A₁]
  [AddCommGroup B₀] [Module k B₀] [AddCommGroup B₁] [Module k B₁]

/-- Split the first differential on the kernel of evaluation. The
hypothesis on its kernel expresses that compatible sections are constants. -/
theorem exists_normalized_differential_split (d : A₀ →ₗ[k] A₁)
    (u : G →ₗ[k] A₀) (o : A₀ →ₗ[k] G)
    (hu : o.comp u = LinearMap.id) (hk : d.ker = u.range) :
    ∃ s : A₁ →ₗ[k] A₀,
      s.comp d = LinearMap.id - u.comp o ∧ o.comp s = 0 ∧ d.comp u = 0 := by
  have du (a : G) : d (u a) = 0 := by
    change u a ∈ d.ker
    rw [hk]
    exact ⟨a,rfl⟩
  have ou (a : G) : o (u a) = a := LinearMap.congr_fun hu a
  let e := d.comp o.ker.subtype
  have inj : e.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro a ha
    have hd : a.val ∈ d.ker := ha
    rw [hk] at hd
    obtain ⟨v,hv⟩ := hd
    have hzero : v = 0 := (ou v).symm.trans (by rw [hv]; exact a.property)
    apply Subtype.ext
    rw [← hv, hzero, map_zero]; rfl
  obtain ⟨s, hs⟩ := e.exists_leftInverse_of_injective inj
  refine ⟨o.ker.subtype.comp s, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro a
    let b : o.ker := ⟨a - u (o a), by
      change o (a - u (o a)) = 0
      rw [map_sub, ou, sub_self]⟩
    have he : e b = d a := by
      change d (a - u (o a)) = d a
      rw [map_sub, du, sub_zero]
    have hb := LinearMap.congr_fun hs b
    change s (e b) = b at hb
    rw [he] at hb
    exact congrArg Subtype.val hb
  · apply LinearMap.ext; intro a
    exact (s a).property
  · apply LinearMap.ext; intro a
    exact du a

private theorem tensor_map_sum_left (i : G →ₗ[k] A₀) (r : A₀ →ₗ[k] G)
    (d : A₀ →ₗ[k] A₁) (s : A₁ →ₗ[k] A₀)
    (hs : s.comp d = LinearMap.id - i.comp r) (v : A₀ ⊗[k] B₀) :
    TensorProduct.map s (LinearMap.id : B₀ →ₗ[k] B₀) (TensorProduct.map d LinearMap.id v) +
      TensorProduct.map i LinearMap.id (TensorProduct.map r LinearMap.id v) = v := by
  simp only [TensorProduct.map_map, LinearMap.id_comp]
  rw [← LinearMap.add_apply, ← TensorProduct.map_add_left, hs, sub_add_cancel, TensorProduct.map_id]
  rfl

private theorem tensor_map_sum_right (j : H →ₗ[k] B₀) (q : B₀ →ₗ[k] H)
    (e : B₀ →ₗ[k] B₁) (s : B₁ →ₗ[k] B₀)
    (hs : s.comp e = LinearMap.id - j.comp q) (v : A₀ ⊗[k] B₀) :
    TensorProduct.map (LinearMap.id : A₀ →ₗ[k] A₀) s (TensorProduct.map LinearMap.id e v) +
      TensorProduct.map LinearMap.id j (TensorProduct.map LinearMap.id q v) = v := by
  simp only [TensorProduct.map_map, LinearMap.id_comp]
  rw [← LinearMap.add_apply, ← TensorProduct.map_add_right, hs, sub_add_cancel, TensorProduct.map_id]
  rfl

/-- The row and column parts of an additive product cocycle are a
coboundary if their axis restrictions are coboundaries. The mixed equation
is the compatibility of the two possible corrections on a rectangle. -/
theorem product_degreeOne_axes_exact
    (d : A₀ →ₗ[k] A₁) (e : B₀ →ₗ[k] B₁)
    (i : G →ₗ[k] A₀) (j : H →ₗ[k] B₀) (r : A₀ →ₗ[k] G) (q : B₀ →ₗ[k] H)
    (ri : r.comp i = LinearMap.id) (qj : q.comp j = LinearMap.id)
    (kd : d.ker = i.range) (ke : e.ker = j.range)
    (a : A₁ ⊗[k] B₀) (b : A₀ ⊗[k] B₁)
    (mixed : TensorProduct.map LinearMap.id e a = TensorProduct.map d LinearMap.id b)
    (x : A₀ ⊗[k] H) (y : G ⊗[k] B₀)
    (ax : TensorProduct.map LinearMap.id q a = TensorProduct.map d LinearMap.id x)
    (by' : TensorProduct.map r LinearMap.id b = TensorProduct.map LinearMap.id e y) :
    ∃ w : A₀ ⊗[k] B₀, TensorProduct.map d LinearMap.id w = a ∧
      TensorProduct.map LinearMap.id e w = b := by
  obtain ⟨s,hs,_,_⟩ := exists_normalized_differential_split d i r ri kd
  obtain ⟨t,ht,_,ej⟩ := exists_normalized_differential_split e j q qj ke
  let v : A₀ ⊗[k] B₀ := TensorProduct.map s (LinearMap.id : B₀ →ₗ[k] B₀) a + TensorProduct.map i LinearMap.id y
  have ev : TensorProduct.map LinearMap.id e v = b := by
    unfold v
    simp only [map_add, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    have l : TensorProduct.map s e a = TensorProduct.map s LinearMap.id (TensorProduct.map d LinearMap.id b) := by
      rw [← mixed, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    have h : TensorProduct.map i e y = TensorProduct.map i LinearMap.id (TensorProduct.map r LinearMap.id b) := by
      rw [by', TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    rw [l,h]
    exact tensor_map_sum_left i r d s hs b
  have ete : e.comp (t.comp e) = e := by
    rw [ht, LinearMap.comp_sub, ← LinearMap.comp_assoc, ej, LinearMap.zero_comp,
      LinearMap.comp_id, sub_zero]
  refine ⟨TensorProduct.map LinearMap.id t b + TensorProduct.map LinearMap.id j x, ?_, ?_⟩
  · simp only [map_add, TensorProduct.map_map, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp]
    have h₁ : TensorProduct.map d t b = TensorProduct.map LinearMap.id t (TensorProduct.map LinearMap.id e a) := by
      rw [mixed, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    have h₂ : TensorProduct.map d j x = TensorProduct.map LinearMap.id j (TensorProduct.map LinearMap.id q a) := by
      rw [ax, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    rw [h₁,h₂]
    exact tensor_map_sum_right j q e t ht a
  · rw [map_add, TensorProduct.map_map, TensorProduct.map_map, ej, TensorProduct.map_zero_right,
      LinearMap.zero_apply, add_zero, LinearMap.id_comp]
    simp only [← ev, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_assoc, ete]

/-- When the axial errors are zero, the correcting cochain may itself be
chosen zero on both axes. This is the relative square-zero calculation. -/
theorem product_degreeOne_axes_zero
    (d : A₀ →ₗ[k] A₁) (e : B₀ →ₗ[k] B₁)
    (i : G →ₗ[k] A₀) (j : H →ₗ[k] B₀) (r : A₀ →ₗ[k] G) (q : B₀ →ₗ[k] H)
    (ri : r.comp i = LinearMap.id) (qj : q.comp j = LinearMap.id)
    (kd : d.ker = i.range) (ke : e.ker = j.range)
    (a : A₁ ⊗[k] B₀) (b : A₀ ⊗[k] B₁)
    (mixed : TensorProduct.map LinearMap.id e a = TensorProduct.map d LinearMap.id b)
    (ax : TensorProduct.map LinearMap.id q a = 0)
    (by' : TensorProduct.map r LinearMap.id b = 0) :
    ∃ w : A₀ ⊗[k] B₀,
      TensorProduct.map d LinearMap.id w = a ∧ TensorProduct.map LinearMap.id e w = b ∧
      TensorProduct.map LinearMap.id q w = 0 ∧ TensorProduct.map r LinearMap.id w = 0 := by
  obtain ⟨s,hs,_,_⟩ := exists_normalized_differential_split d i r ri kd
  obtain ⟨t,ht,qt,ej⟩ := exists_normalized_differential_split e j q qj ke
  have ev : TensorProduct.map LinearMap.id e (TensorProduct.map s LinearMap.id a) = b := by
    have h := tensor_map_sum_left i r d s hs b
    rw [by', map_zero, add_zero, ← mixed, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at h
    rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    exact h
  refine ⟨TensorProduct.map LinearMap.id t b, ?_, ?_, ?_, ?_⟩
  · have h := tensor_map_sum_right j q e t ht a
    rw [ax, map_zero, add_zero, mixed, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] at h
    rwa [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  · have ete : e.comp (t.comp e) = e := by
      rw [ht, LinearMap.comp_sub, ← LinearMap.comp_assoc, ej, LinearMap.zero_comp,
        LinearMap.comp_id, sub_zero]
    rw [← ev]
    simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, ete]
  · rw [TensorProduct.map_map, qt, TensorProduct.map_zero_right, LinearMap.zero_apply]
  · rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
      ← show TensorProduct.map LinearMap.id t (TensorProduct.map r LinearMap.id b) =
        TensorProduct.map r t b by rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id],
      by', map_zero]

private theorem split_kernel_after_tensor {M : Type*} [AddCommGroup M] [Module k M]
    (e : B₀ →ₗ[k] B₁) (j : H →ₗ[k] B₀) (q : B₀ →ₗ[k] H)
    (qj : q.comp j = LinearMap.id) (ke : e.ker = j.range) :
    (TensorProduct.map e (LinearMap.id : M →ₗ[k] M)).ker =
      (TensorProduct.map j (LinearMap.id : M →ₗ[k] M)).range := by
  obtain ⟨s,hs,_,ej⟩ := exists_normalized_differential_split e j q qj ke
  ext v
  constructor
  · intro hv
    have eq := tensor_map_sum_left j q e s hs v
    rw [show TensorProduct.map e LinearMap.id v = 0 from hv, map_zero, zero_add] at eq
    exact ⟨_,eq⟩
  · rintro ⟨w,rfl⟩
    change TensorProduct.map e LinearMap.id (TensorProduct.map j LinearMap.id w) = 0
    rw [TensorProduct.map_map, ej, TensorProduct.map_zero_left, LinearMap.zero_apply]

/-- The same relative splitting with a coefficient module, in particular
a graded piece of the maximal-ideal filtration. -/
theorem product_degreeOne_coefficients_axes_zero {M : Type*} [AddCommGroup M] [Module k M]
    (d : A₀ →ₗ[k] A₁) (e : B₀ →ₗ[k] B₁)
    (i : G →ₗ[k] A₀) (j : H →ₗ[k] B₀) (r : A₀ →ₗ[k] G) (q : B₀ →ₗ[k] H)
    (ri : r.comp i = LinearMap.id) (qj : q.comp j = LinearMap.id)
    (kd : d.ker = i.range) (ke : e.ker = j.range)
    (a : A₁ ⊗[k] (B₀ ⊗[k] M)) (b : A₀ ⊗[k] (B₁ ⊗[k] M))
    (mixed : TensorProduct.map LinearMap.id (TensorProduct.map e LinearMap.id) a =
      TensorProduct.map d LinearMap.id b)
    (ax : TensorProduct.map LinearMap.id (TensorProduct.map q LinearMap.id) a = 0)
    (by' : TensorProduct.map r LinearMap.id b = 0) :
    ∃ w : A₀ ⊗[k] (B₀ ⊗[k] M),
      TensorProduct.map d LinearMap.id w = a ∧
      TensorProduct.map LinearMap.id (TensorProduct.map e LinearMap.id) w = b ∧
      TensorProduct.map LinearMap.id (TensorProduct.map q LinearMap.id) w = 0 ∧
      TensorProduct.map r LinearMap.id w = 0 := by
  have h : (TensorProduct.map q (LinearMap.id : M →ₗ[k] M)).comp
      (TensorProduct.map j LinearMap.id) = LinearMap.id := by
    rw [← TensorProduct.map_comp, qj, LinearMap.id_comp, TensorProduct.map_id]
  exact product_degreeOne_axes_zero d (TensorProduct.map e LinearMap.id) i
    (TensorProduct.map j LinearMap.id) r (TensorProduct.map q LinearMap.id) ri h kd
    (split_kernel_after_tensor e j q qj ke) a b mixed ax by'

end ProductCochains


section ActualCochains
open Opposite

variable {k : Type} [Field k] {X : Scheme}

/-- Sections on a chart, with scalars from the specified field morphism. -/
def FieldSections (_π : X ⟶ Spec (.of k)) (U : X.Opens) := Γ(X,U)

instance {π : X ⟶ Spec (.of k)} {U : X.Opens} : CommRing (FieldSections π U) :=
  inferInstanceAs (CommRing Γ(X,U))

private def fieldScalars (π : X ⟶ Spec (.of k)) (U : X.Opens) : k →+* FieldSections π U :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom

instance {π : X ⟶ Spec (.of k)} {U : X.Opens} : Algebra k (FieldSections π U) :=
  (fieldScalars π U).toAlgebra

/-- Chart restriction is linear over the ground field. -/
def fieldRestriction (π : X ⟶ Spec (.of k)) {U V : X.Opens} (h : V ≤ U) :
    FieldSections π U →ₐ[k] FieldSections π V where
  toRingHom := (X.presheaf.map (homOfLE h).op).hom
  commutes' a := by
    let c := (Scheme.ΓSpecIso (.of k)).inv a
    change (π.appLE ⊤ U _ ≫ X.presheaf.map (homOfLE h).op) c = π.appLE ⊤ V _ c
    rw [Scheme.Hom.appLE_map]

private theorem fieldRestriction_comp (π : X ⟶ Spec (.of k)) {U V W : X.Opens}
    (h : V ≤ U) (r : W ≤ V) (v : FieldSections π U) :
    fieldRestriction π r (fieldRestriction π h v) = fieldRestriction π (r.trans h) v := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE r).op) v =
    X.presheaf.map (homOfLE (r.trans h)).op v
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- Evaluation of chart sections at an actual field point. -/
def fieldEvaluate (π : X ⟶ Spec (.of k)) (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _)
    {U : X.Opens} (h : ⊤ ≤ o ⁻¹ᵁ U) : FieldSections π U →ₐ[k] k where
  toRingHom := (o.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
  commutes' a := by
    let c := (Scheme.ΓSpecIso (.of k)).inv a
    change (π.appLE ⊤ U _ ≫ o.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of k)).hom) c = a
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE, ho]
    have id_top : (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).appLE ⊤ ⊤ le_rfl =
        𝟙 _ := (Scheme.Hom.appLE_eq_app _).trans (Scheme.Hom.id_app _)
    rw [id_top, Category.id_comp]
    exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.apply_symm_apply a

variable {I : Type}

/-- Degree zero and degree one of the ordered Čech cover. -/
abbrev CoverSections₀ (π : X ⟶ Spec (.of k)) (U : I → X.Opens) :=
  ∀ i, FieldSections π (U i)

abbrev CoverSections₁ (π : X ⟶ Spec (.of k)) (U : I → X.Opens) :=
  ∀ ij : I × I, FieldSections π (U ij.1 ⊓ U ij.2)

/-- The degree-zero differential, taken with the row convention
(second restriction minus first restriction). -/
def coverDifferential (π : X ⟶ Spec (.of k)) (U : I → X.Opens) :
    CoverSections₀ π U →ₗ[k] CoverSections₁ π U :=
  LinearMap.pi fun ij =>
    (fieldRestriction π (inf_le_right : U ij.1 ⊓ U ij.2 ≤ U ij.2)).toLinearMap.comp
      (LinearMap.proj ij.2) -
    (fieldRestriction π (inf_le_left : U ij.1 ⊓ U ij.2 ≤ U ij.1)).toLinearMap.comp
      (LinearMap.proj ij.1)

def coverConstants (π : X ⟶ Spec (.of k)) (U : I → X.Opens) :
    k →ₗ[k] CoverSections₀ π U :=
  LinearMap.pi (fun i => Algebra.linearMap k (FieldSections π (U i)))

def coverEvaluate (π : X ⟶ Spec (.of k)) (U : I → X.Opens)
    (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _) (i : I) (hi : ⊤ ≤ o ⁻¹ᵁ U i) :
    CoverSections₀ π U →ₗ[k] k :=
  (fieldEvaluate π o ho hi).toLinearMap.comp (LinearMap.proj i)

theorem coverEvaluate_constants (π : X ⟶ Spec (.of k)) (U : I → X.Opens)
    (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _) (i : I) (hi : ⊤ ≤ o ⁻¹ᵁ U i) :
    (coverEvaluate π U o ho i hi).comp (coverConstants π U) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  exact (fieldEvaluate π o ho hi).commutes a

/-- On a proper integral scheme with a field point, compatible chart
sections are precisely the constant scalars on the actual cover. -/
theorem coverDifferential_ker (π : X ⟶ Spec (.of k)) [IsProper π] [IsIntegral X]
    (U : I → X.Opens) (co : ⊤ ≤ iSup U) (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _) :
    (coverDifferential π U).ker = (coverConstants π U).range := by
  ext c
  constructor
  · intro hc
    have compat (i j : I) :
        fieldRestriction π (inf_le_left : U i ⊓ U j ≤ U i) (c i) =
          fieldRestriction π (inf_le_right : U i ⊓ U j ≤ U j) (c j) := by
      have e := congrFun (show coverDifferential π U c = 0 from hc) (i,j)
      exact (sub_eq_zero.mp e).symm
    let c' (i : I) : Γ(X,U i) := c i
    have compatible : TopCat.Presheaf.IsCompatible X.sheaf.obj U c' := fun i j => compat i j
    obtain ⟨z,hz,_⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) co c' compatible
    let eval := fieldEvaluate π o ho (U := ⊤) (by rw [Scheme.Hom.preimage_top])
    let f := (fieldScalars π ⊤)
    let := (isField_of_universallyClosed k π).toField
    let e : Γ(X,⊤) →+* k := eval.toRingHom
    have inj : Function.Injective eval := fun _ _ h => e.injective h
    have eq : f (eval z) = z := inj (eval.commutes _)
    refine ⟨eval z, ?_⟩
    funext i
    change fieldScalars π (U i) (eval z) = c i
    exact ((fieldRestriction π (show U i ≤ (⊤ : X.Opens) from le_top)).commutes _).symm.trans
      ((congrArg (fieldRestriction π (show U i ≤ (⊤ : X.Opens) from le_top)) eq).trans (hz i))
  · rintro ⟨a,rfl⟩
    change coverDifferential π U (coverConstants π U a) = 0
    funext ij
    change fieldRestriction π inf_le_right (fieldScalars π (U ij.2) a) -
      fieldRestriction π inf_le_left (fieldScalars π (U ij.1) a) = 0
    exact sub_eq_zero.mpr ((fieldRestriction π _).commutes a |>.trans
      ((fieldRestriction π _).commutes a).symm)

end ActualCochains


section FrameErrors
open Opposite

variable {X : Scheme} {I : Type} {U : I → X.Opens}

/-- Restrict a section of the structure sheaf. -/
private abbrev sectionRestrict {U V : X.Opens} (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem unitRestrict_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (u : Γ(X,U)ˣ) :
    restrict g (restrict h u) = restrict (g.trans h) u := by
  apply Units.ext
  change ((X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE g).op) u.val) =
    (X.presheaf.map (homOfLE (g.trans h)).op) u.val
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- The residual transition of a candidate trivialization. Its value is
one precisely when the two local frame coordinates agree. -/
def Cocycle.frameDefect (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ) (i j : I) : Γ(X,U i ⊓ U j)ˣ :=
  restrict inf_le_left (a i) / (restrict inf_le_right (a j) * C.transition i j)

/-- Subtracting one identifies the defect with an additive correction in a
square-zero step. -/
def Cocycle.frameError (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ) (i j : I) : Γ(X,U i ⊓ U j) :=
  (C.frameDefect a i j).val - 1

private theorem multiply_defects {G : Type*} [CommGroup G] (a b c s t u : G)
    (h : s*t = u) : (a / (b*s)) * (b / (c*t)) = a / (c*u) := by
  rw [← mul_div_mul_comm, ← h]
  apply div_eq_div_iff_mul_eq_mul.mpr
  ac_rfl

/-- The actual defect of the local frames satisfies the multiplicative
cocycle law on all intersections. -/
theorem Cocycle.frameDefect_cocycle (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ) (i j k : I) :
    let V := U i ⊓ U j ⊓ U k
    let hi : V ≤ U i := inf_le_left.trans inf_le_left
    let hj : V ≤ U j := inf_le_left.trans inf_le_right
    let hk : V ≤ U k := inf_le_right
    restrict (le_inf hi hj) (C.frameDefect a i j) * restrict (le_inf hj hk) (C.frameDefect a j k) =
      restrict (le_inf hi hk) (C.frameDefect a i k) := by
  simp only [Cocycle.frameDefect, map_div, map_mul, unitRestrict_comp]
  exact multiply_defects _ _ _ _ _ _ (C.cocycle i j k)

/-- If the errors lie in a square-zero layer, the actual frame errors are
an additive Čech cocycle. -/
theorem Cocycle.frameError_cocycle (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ) (i j k : I)
    (sq :
      let V := U i ⊓ U j ⊓ U k
      let hi : V ≤ U i := inf_le_left.trans inf_le_left
      let hj : V ≤ U j := inf_le_left.trans inf_le_right
      let hk : V ≤ U k := inf_le_right
      sectionRestrict (le_inf hi hj) (C.frameError a i j) *
        sectionRestrict (le_inf hj hk) (C.frameError a j k) = 0) :
    let V := U i ⊓ U j ⊓ U k
    let hi : V ≤ U i := inf_le_left.trans inf_le_left
    let hj : V ≤ U j := inf_le_left.trans inf_le_right
    let hk : V ≤ U k := inf_le_right
    sectionRestrict (le_inf hi hj) (C.frameError a i j) +
      sectionRestrict (le_inf hj hk) (C.frameError a j k) =
        sectionRestrict (le_inf hi hk) (C.frameError a i k) := by
  dsimp only at sq ⊢
  have e := congrArg Units.val (C.frameDefect_cocycle a i j k)
  simp only [Units.val_mul] at e
  simp only [Cocycle.frameError, map_sub, map_one] at sq ⊢
  change (sectionRestrict _ (C.frameDefect a i j).val) *
    (sectionRestrict _ (C.frameDefect a j k).val) = sectionRestrict _ (C.frameDefect a i k).val at e
  linear_combination e - sq

/-- The unit used to correct a lift, with explicit inverse in the
square-zero layer. -/
def squareZeroCorrection {R : Type*} [CommRing R] (w : R) (hw : w * w = 0) : Rˣ :=
  ⟨1+w, 1-w, by linear_combination -hw, by linear_combination -hw⟩

private theorem correction_eq {R : Type*} [CommRing R]
    (a b t : Rˣ) (x y : R) (h : (a / (b*t)).val - 1 = y-x) (hxy : x * (y-x) = 0) :
    (1+x)*a.val = (1+y)*b.val*t.val := by
  have h₁ : a.val = (1+(y-x))*(b*t).val := by
    calc
      a.val = ((a/(b*t))*(b*t)).val := by rw [div_mul_cancel]
      _ = (1+(y-x))*(b*t).val := by rw [Units.val_mul, ← h]; ring
  rw [h₁, ← mul_assoc, show (1+x)*(1+(y-x)) = 1+y by linear_combination hxy]
  simp only [Units.val_mul, mul_assoc]

/-- An additive Čech primitive corrects the original local units and gives
an actual frame isomorphism, preserving the lift modulo the layer. -/
def Cocycle.correctFrame (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ)
    (w : ∀ i, Γ(X,U i)) (zero : ∀ i, w i*w i = 0)
    (primitive : ∀ i j,
      C.frameError a i j = sectionRestrict inf_le_right (w j) - sectionRestrict inf_le_left (w i))
    (annihilate : ∀ i j, sectionRestrict inf_le_left (w i) * C.frameError a i j = 0) :
    FrameIso (C.pow 0) C := by
  refine ⟨fun i => squareZeroCorrection (w i) (zero i) * a i, ?_⟩
  intro i j
  apply Units.ext
  change sectionRestrict inf_le_left ((1+w i)*(a i).val) * (C.transition i j).val^0 =
    sectionRestrict inf_le_right ((1+w j)*(a j).val) * (C.transition i j).val
  rw [pow_zero, mul_one]
  simp only [map_mul, map_add, map_one]
  exact correction_eq (restrict inf_le_left (a i)) (restrict inf_le_right (a j)) (C.transition i j)
    (sectionRestrict inf_le_left (w i)) (sectionRestrict inf_le_right (w j)) (primitive i j)
    (by rw [← primitive i j]; exact annihilate i j)

/-- A chart correction supported in the reduction kernel leaves the
original reduced unit unchanged. This also applies to restriction to a face. -/
theorem Cocycle.correctFrame_unit_reduction (C : Cocycle U)
    (a : ∀ i, Γ(X,U i)ˣ) (w : ∀ i, Γ(X,U i)) (zero : ∀ i, w i*w i = 0)
    (primitive : ∀ i j,
      C.frameError a i j = sectionRestrict inf_le_right (w j) - sectionRestrict inf_le_left (w i))
    (annihilate : ∀ i j, sectionRestrict inf_le_left (w i) * C.frameError a i j = 0)
    (i : I) {B : Type} [CommRing B] (r : Γ(X,U i) →+* B) (ker : r (w i) = 0) :
    Units.map r.toMonoidHom ((C.correctFrame a w zero primitive annihilate).unit i) =
      Units.map r.toMonoidHom (a i) := by
  apply Units.ext
  change r ((1+w i)*(a i).val) = r (a i).val
  rw [map_mul, map_add, map_one, ker, add_zero, one_mul]

end FrameErrors


section CoverRectangles

variable {k : Type} [Field k]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Read a finite tensor of chart-section products on each pair of charts. -/
def tensorGrid (M : I → Type) (N : J → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module k (N j)] :
    ((∀ i, M i) ⊗[k] (∀ j, N j)) ≃ₗ[k] (∀ i j, M i ⊗[k] N j) := by
  classical
  exact (TensorProduct.piLeft k (∀ j, N j) M).trans
    (LinearEquiv.piCongrRight fun i => TensorProduct.piRight k k (M i) N)

@[simp]
theorem tensorGrid_tmul (M : I → Type) (N : J → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module k (N j)] (x : ∀ i, M i) (y : ∀ j, N j)
    (i : I) (j : J) :
    tensorGrid (k := k) M N (x ⊗ₜ[k] y) i j = x i ⊗ₜ[k] y j := by
  simp [tensorGrid, TensorProduct.piLeft]

variable {X Y : Scheme} (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))
variable (U : I → X.Opens) (V : J → Y.Opens)

private abbrev rectangleGrid :=
  tensorGrid (k := k) (fun i => FieldSections π (U i)) (fun j => FieldSections ρ (V j))

private abbrev rectangleRow :=
  tensorGrid (k := k) (fun ij : I × I => FieldSections π (U ij.1 ⊓ U ij.2))
    (fun j => FieldSections ρ (V j))

private abbrev rectangleColumn :=
  tensorGrid (k := k) (fun i => FieldSections π (U i))
    (fun ij : J × J => FieldSections ρ (V ij.1 ⊓ V ij.2))

/-- On a rectangle, the tensor differential in the first factor is
the difference of the two actual chart restrictions in that factor. -/
theorem rectangle_row_read (w : CoverSections₀ π U ⊗[k] CoverSections₀ ρ V)
    (i i' : I) (j : J) :
    rectangleRow π ρ U V (TensorProduct.map (coverDifferential π U) LinearMap.id w) (i,i') j =
      TensorProduct.map (fieldRestriction π inf_le_right).toLinearMap LinearMap.id
          (rectangleGrid π ρ U V w i' j) -
      TensorProduct.map (fieldRestriction π inf_le_left).toLinearMap LinearMap.id
          (rectangleGrid π ρ U V w i j) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, tensorGrid_tmul]
    change ((fieldRestriction π inf_le_right (a i') - fieldRestriction π inf_le_left (a i)) ⊗ₜ[k] b j) = _
    rw [TensorProduct.sub_tmul]; rfl
  | add u v hu hv =>
    simp only [map_add, Pi.add_apply, hu, hv]
    abel

theorem rectangle_column_read (w : CoverSections₀ π U ⊗[k] CoverSections₀ ρ V)
    (i : I) (j j' : J) :
    rectangleColumn π ρ U V (TensorProduct.map LinearMap.id (coverDifferential ρ V) w) i (j,j') =
      TensorProduct.map LinearMap.id (fieldRestriction ρ inf_le_right).toLinearMap
          (rectangleGrid π ρ U V w i j') -
      TensorProduct.map LinearMap.id (fieldRestriction ρ inf_le_left).toLinearMap
          (rectangleGrid π ρ U V w i j) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, tensorGrid_tmul]
    change (a i ⊗ₜ[k] (fieldRestriction ρ inf_le_right (b j') - fieldRestriction ρ inf_le_left (b j))) = _
    rw [TensorProduct.tmul_sub]; rfl
  | add u v hu hv =>
    simp only [map_add, Pi.add_apply, hu, hv]
    abel

omit [Fintype I] [Fintype J] in
/-- The normalized degree-one splitting on the Čech section modules of two
actual proper integral schemes over the ground field. -/
theorem coverProduct_axes_zero [IsProper π] [IsProper ρ] [IsIntegral X] [IsIntegral Y]
    (coU : ⊤ ≤ iSup U) (coV : ⊤ ≤ iSup V)
    (o : Spec (.of k) ⟶ X) (z : Spec (.of k) ⟶ Y)
    (ho : o ≫ π = 𝟙 _) (hz : z ≫ ρ = 𝟙 _)
    (i : I) (j : J) (hi : ⊤ ≤ o ⁻¹ᵁ U i) (hj : ⊤ ≤ z ⁻¹ᵁ V j)
    (a : CoverSections₁ π U ⊗[k] CoverSections₀ ρ V)
    (b : CoverSections₀ π U ⊗[k] CoverSections₁ ρ V)
    (mixed : TensorProduct.map LinearMap.id (coverDifferential ρ V) a =
      TensorProduct.map (coverDifferential π U) LinearMap.id b)
    (ax : TensorProduct.map LinearMap.id (coverEvaluate ρ V z hz j hj) a = 0)
    (by' : TensorProduct.map (coverEvaluate π U o ho i hi) LinearMap.id b = 0) :
    ∃ w : CoverSections₀ π U ⊗[k] CoverSections₀ ρ V,
      TensorProduct.map (coverDifferential π U) LinearMap.id w = a ∧
      TensorProduct.map LinearMap.id (coverDifferential ρ V) w = b ∧
      TensorProduct.map LinearMap.id (coverEvaluate ρ V z hz j hj) w = 0 ∧
      TensorProduct.map (coverEvaluate π U o ho i hi) LinearMap.id w = 0 :=
  product_degreeOne_axes_zero (coverDifferential π U) (coverDifferential ρ V)
    (coverConstants π U) (coverConstants ρ V)
    (coverEvaluate π U o ho i hi) (coverEvaluate ρ V z hz j hj)
    (coverEvaluate_constants π U o ho i hi) (coverEvaluate_constants ρ V z hz j hj)
    (coverDifferential_ker π U coU o ho) (coverDifferential_ker ρ V coV z hz) a b mixed ax by'

end CoverRectangles

section CoverRectanglesWithCoefficients

variable {k : Type} [Field k] {X Y : Scheme} {I J : Type}
  (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))
  (U : I → X.Opens) (V : J → Y.Opens)
  {M : Type} [AddCommGroup M] [Module k M]

/-- The two axis restrictions detect degree-one classes on the product
section diagram with coefficients in the square-zero layer. -/
theorem coverProduct_coefficients_axes_zero [IsProper π] [IsProper ρ]
    [IsIntegral X] [IsIntegral Y]
    (coU : ⊤ ≤ iSup U) (coV : ⊤ ≤ iSup V)
    (o : Spec (.of k) ⟶ X) (z : Spec (.of k) ⟶ Y)
    (ho : o ≫ π = 𝟙 _) (hz : z ≫ ρ = 𝟙 _)
    (i : I) (j : J) (hi : ⊤ ≤ o ⁻¹ᵁ U i) (hj : ⊤ ≤ z ⁻¹ᵁ V j)
    (a : CoverSections₁ π U ⊗[k] (CoverSections₀ ρ V ⊗[k] M))
    (b : CoverSections₀ π U ⊗[k] (CoverSections₁ ρ V ⊗[k] M))
    (mixed : TensorProduct.map LinearMap.id
      (TensorProduct.map (coverDifferential ρ V) LinearMap.id) a =
        TensorProduct.map (coverDifferential π U) LinearMap.id b)
    (ax : TensorProduct.map LinearMap.id
      (TensorProduct.map (coverEvaluate ρ V z hz j hj) LinearMap.id) a = 0)
    (ay : TensorProduct.map (coverEvaluate π U o ho i hi) LinearMap.id b = 0) :
    ∃ w : CoverSections₀ π U ⊗[k] (CoverSections₀ ρ V ⊗[k] M),
      TensorProduct.map (coverDifferential π U) LinearMap.id w = a ∧
      TensorProduct.map LinearMap.id
        (TensorProduct.map (coverDifferential ρ V) LinearMap.id) w = b ∧
      TensorProduct.map LinearMap.id
        (TensorProduct.map (coverEvaluate ρ V z hz j hj) LinearMap.id) w = 0 ∧
      TensorProduct.map (coverEvaluate π U o ho i hi) LinearMap.id w = 0 :=
  product_degreeOne_coefficients_axes_zero (coverDifferential π U) (coverDifferential ρ V)
    (coverConstants π U) (coverConstants ρ V)
    (coverEvaluate π U o ho i hi) (coverEvaluate ρ V z hz j hj)
    (coverEvaluate_constants π U o ho i hi) (coverEvaluate_constants ρ V z hz j hj)
    (coverDifferential_ker π U coU o ho) (coverDifferential_ker ρ V coV z hz)
    a b mixed ax ay

end CoverRectanglesWithCoefficients


section AffineProductCoordinates

open CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Scheme} [IsAffine X] [IsAffine Y]
variable (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))

private abbrev productBase : pullback π ρ ⟶ Spec (.of k) := pullback.fst π ρ ≫ π

omit [IsAffine X] in
private theorem fieldScalars_top : CommRingCat.ofHom (fieldScalars π ⊤) =
    (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop := by
  have etop : π.appTop = π.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) := Scheme.Hom.app_eq_appLE _
  unfold fieldScalars
  rw [etop]
  rfl

private theorem affineProduct_pushout :
    IsPushout (CommRingCat.ofHom (fieldScalars π ⊤)) (CommRingCat.ofHom (fieldScalars ρ ⊤))
      (pullback.fst π ρ).appTop (pullback.snd π ρ).appTop := by
  let e := Scheme.ΓSpecIso (.of k)
  have sq := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback π ρ)
  apply sq.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [fieldScalars_top, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [fieldScalars_top, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · simp
  · simp

private def affineProductRingIso :
    CommRingCat.of (FieldSections π ⊤ ⊗[k] FieldSections ρ ⊤) ≅
      CommRingCat.of (FieldSections (productBase π ρ) ⊤) :=
  (CommRingCat.isPushout_tensorProduct k (FieldSections π ⊤) (FieldSections ρ ⊤)).isoIsPushout
    _ _ (affineProduct_pushout π ρ)

private theorem affineProduct_left (a : FieldSections π ⊤) :
    (affineProductRingIso π ρ).hom (a ⊗ₜ[k] (1 : FieldSections ρ ⊤)) =
      (pullback.fst π ρ).appTop a := by
  exact congrArg (fun q : Γ(X, ⊤) ⟶ Γ(pullback π ρ, ⊤) => q a)
    (IsPushout.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k (FieldSections π ⊤) (FieldSections ρ ⊤)) (affineProduct_pushout π ρ))

private theorem affineProduct_right (b : FieldSections ρ ⊤) :
    (affineProductRingIso π ρ).hom ((1 : FieldSections π ⊤) ⊗ₜ[k] b) =
      (pullback.snd π ρ).appTop b := by
  exact congrArg (fun q : Γ(Y, ⊤) ⟶ Γ(pullback π ρ, ⊤) => q b)
    (IsPushout.inr_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k (FieldSections π ⊤) (FieldSections ρ ⊤)) (affineProduct_pushout π ρ))

/-- The genuine affine product has the tensor product of the two coordinate
rings, with its scalar action from the common field. -/
def affineProductSections :
    (FieldSections π ⊤ ⊗[k] FieldSections ρ ⊤) ≃ₐ[k] FieldSections (productBase π ρ) ⊤ where
  __ := (affineProductRingIso π ρ).commRingCatIsoToRingEquiv
  commutes' a := by
    change (affineProductRingIso π ρ).hom (fieldScalars π ⊤ a ⊗ₜ[k] (1 : FieldSections ρ ⊤)) =
      fieldScalars (productBase π ρ) ⊤ a
    rw [affineProduct_left]
    have e : CommRingCat.ofHom (fieldScalars π ⊤) ≫ (pullback.fst π ρ).appTop =
        CommRingCat.ofHom (fieldScalars (productBase π ρ) ⊤) := by
      rw [fieldScalars_top, fieldScalars_top]
      change ((_ ≫ π.appTop) ≫ (pullback.fst π ρ).appTop) =
        _ ≫ ((pullback.fst π ρ) ≫ π).appTop
      rw [Category.assoc, Scheme.Hom.comp_appTop]
    exact congrArg (fun q : CommRingCat.of k ⟶ Γ(pullback π ρ,⊤) => q a) e

/-- On pure tensors the affine product comparison is multiplication of
the two pulled-back chart sections. -/
theorem affineProductSections_tmul (a : FieldSections π ⊤) (b : FieldSections ρ ⊤) :
    affineProductSections π ρ (a ⊗ₜ[k] b) =
      (pullback.fst π ρ).appTop a * (pullback.snd π ρ).appTop b := by
  have pure : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : FieldSections ρ ⊤)) * ((1 : FieldSections π ⊤) ⊗ₜ[k] b) := by
    simp
  rw [pure, map_mul]
  exact congrArg₂ (· * ·) (affineProduct_left π ρ a) (affineProduct_right π ρ b)

omit [IsAffine X] [IsAffine Y] in
/-- Pullback of sections of a full chart is a map of ground-field algebras. -/
def fieldAppTop {A B : Scheme} {r : A ⟶ Spec (.of k)} {s : B ⟶ Spec (.of k)}
    (g : A ⟶ B) (triangle : g ≫ s = r) : FieldSections s ⊤ →ₐ[k] FieldSections r ⊤ where
  toRingHom := g.appTop.hom
  commutes' a := by
    let c : Γ(Spec (.of k),⊤) := (Scheme.ΓSpecIso (.of k)).inv a
    change (s.appLE ⊤ ⊤ _ ≫ g.appTop) c = r.appLE ⊤ ⊤ _ c
    have es : s.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = s.appTop :=
      Scheme.Hom.appLE_eq_app _
    have er : r.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = r.appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [es, er, ← Scheme.Hom.comp_appTop, triangle]

/-- The affine tensor comparison respects chart maps, hence the actual
restriction along row and column inclusions. -/
theorem affineProductSections_natural
    {X' Y' : Scheme} [IsAffine X'] [IsAffine Y']
    (π' : X' ⟶ Spec (.of k)) (ρ' : Y' ⟶ Spec (.of k))
    (g : X' ⟶ X) (h : Y' ⟶ Y) (hg : g ≫ π = π') (hh : h ≫ ρ = ρ') :
    let F := pullback.map π' ρ' π ρ g h (𝟙 _) (by rw [hg, Category.comp_id]) (by rw [hh, Category.comp_id])
    let eq : F ≫ productBase π ρ = productBase π' ρ' := by
      dsimp [F, productBase, pullback.map]
      rw [pullback.lift_fst_assoc, Category.assoc, hg]
    (fieldAppTop F eq).toLinearMap.comp (affineProductSections π ρ).toLinearMap =
      (affineProductSections π' ρ').toLinearMap.comp
        (TensorProduct.map (fieldAppTop g hg).toLinearMap (fieldAppTop h hh).toLinearMap) := by
  dsimp only
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply, affineProductSections_tmul]
  let F := pullback.map π' ρ' π ρ g h (𝟙 _) (by rw [hg, Category.comp_id]) (by rw [hh, Category.comp_id])
  change F.appTop.hom ((pullback.fst π ρ).appTop a * (pullback.snd π ρ).appTop b) =
    (pullback.fst π' ρ').appTop (g.appTop a) * (pullback.snd π' ρ').appTop (h.appTop b)
  rw [map_mul]
  congr 1
  · change ((pullback.fst π ρ).appTop ≫ _ ) a = (g.appTop ≫ (pullback.fst π' ρ').appTop) a
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    simp only [F, pullback.map, pullback.lift_fst]
  · change ((pullback.snd π ρ).appTop ≫ _ ) b = (h.appTop ≫ (pullback.snd π' ρ').appTop) b
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    simp only [F, pullback.map, pullback.lift_snd]

end AffineProductCoordinates


section AdicStep

variable {R : Type*} [CommRing R]

/-- The actual reduction map between consecutive ideal-power quotients. -/
def adicStep (I : Ideal R) (n : ℕ) : R ⧸ I^(n+1) →+* R ⧸ I^n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))

theorem adicStep_surjective (I : Ideal R) (n : ℕ) : Function.Surjective (adicStep I n) :=
  Ideal.Quotient.factor_surjective _

/-- In a positive adic step the product of two elements in the kernel is
zero in the actual quotient ring. -/
theorem adicStep_kernel_mul (I : Ideal R) (n : ℕ) (hn : 0 < n)
    (a b : R ⧸ I^(n+1)) (ha : adicStep I n a = 0) (hb : adicStep I n b = 0) :
    a*b = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (I^n) a = 0 at ha
  change Ideal.Quotient.mk (I^n) b = 0 at hb
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.pow_le_pow_right (show n+1 ≤ n+n by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha) (Ideal.Quotient.eq_zero_iff_mem.mp hb)

/-- The ideal itself annihilates this successive graded layer. -/
theorem adicStep_annihilated (I : Ideal R) (n : ℕ) (a : R)
    (ha : a ∈ I) (b : R ⧸ I^(n+1)) (hb : adicStep I n b = 0) :
    Ideal.Quotient.mk (I^(n+1)) a * b = 0 := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (I^n) b = 0 at hb
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ']
  exact Ideal.mul_mem_mul ha (Ideal.Quotient.eq_zero_iff_mem.mp hb)

/-- Lift a unit along a surjective ring map with square-zero kernel. -/
theorem liftUnit_of_squareZero {S : Type*} [CommRing S] (f : R →+* S)
    (surj : Function.Surjective f)
    (sq : ∀ a b, f a = 0 → f b = 0 → a*b = 0) (u : Sˣ) :
    ∃ v : Rˣ, Units.map f.toMonoidHom v = u := by
  obtain ⟨a,ha⟩ := surj u.val
  obtain ⟨b,hb⟩ := surj u.inv
  let t := a*b-1
  have ht : f t = 0 := by dsimp [t]; rw [map_sub, map_mul, ha, hb, map_one, u.val_inv, sub_self]
  have hsq := sq t t ht ht
  have inv : a*(b*(1-t)) = 1 := by
    change (a*b-1)*(a*b-1) = 0 at hsq
    dsimp [t]
    linear_combination -hsq
  exact ⟨⟨a,b*(1-t),inv,(mul_comm _ _).trans inv⟩, Units.ext ha⟩

theorem adicStep_liftUnit (I : Ideal R) (n : ℕ) (hn : 0 < n) (u : (R ⧸ I^n)ˣ) :
    ∃ v : (R ⧸ I^(n+1))ˣ, Units.map (adicStep I n).toMonoidHom v = u :=
  liftUnit_of_squareZero (adicStep I n) (adicStep_surjective I n) (adicStep_kernel_mul I n hn) u

/-- The completed local ring of a locally Noetherian scheme at the chosen
point is faithfully flat over the actual stalk. -/
theorem faithfullyFlat_stalkCompletion (X : Scheme) [IsLocallyNoetherian X] (x : X) :
    Module.FaithfullyFlat (X.presheaf.stalk x)
      (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

end AdicStep


section ActualThickening

open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits

variable {k : Type} [Field k]

/-- The scheme of the n-th maximal-ideal truncation at an actual point. -/
abbrev localThickening (X : Scheme) (x : X) (n : ℕ) : Scheme :=
  Spec (.of ((X.presheaf.stalk x) ⧸ (IsLocalRing.maximalIdeal (X.presheaf.stalk x))^n))

def localThickeningMap (X : Scheme) (x : X) (n : ℕ) : localThickening X x n ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ X.fromSpecStalk x

def localThickeningInclusion (X : Scheme) (x : X) (n : ℕ) :
    localThickening X x n ⟶ localThickening X x (n+1) :=
  Spec.map (CommRingCat.ofHom (adicStep (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) n))

theorem localThickeningInclusion_map (X : Scheme) (x : X) (n : ℕ) :
    localThickeningInclusion X x n ≫ localThickeningMap X x (n+1) =
      localThickeningMap X x n := by
  unfold localThickeningInclusion localThickeningMap
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2

variable (A : Over (Spec (.of k))) [CategoryTheory.GrpObj A]

/-- The closed point corresponding to the identity section. -/
def identityClosedPoint : A.left := (η[A]).left (IsLocalRing.closedPoint k)

private abbrev originStage (n : ℕ) : Over (Spec (.of k)) :=
  Over.mk (localThickeningMap A.left (identityClosedPoint A) n ≫ A.hom)

private def originStageMap (n : ℕ) : originStage A n ⟶ A :=
  Over.homMk (localThickeningMap A.left (identityClosedPoint A) n) rfl

/-- The domain of the normalized cube with its last coordinate on the
n-th origin thickening. -/
abbrev cubeOriginStage (n : ℕ) : Over (Spec (.of k)) :=
  (A ⊗ A) ⊗ originStage A n

private abbrev stageFirst (n : ℕ) : cubeOriginStage A n ⟶ A := fst _ _ ≫ fst _ _
private abbrev stageSecond (n : ℕ) : cubeOriginStage A n ⟶ A := fst _ _ ≫ snd _ _
private abbrev stageThird (n : ℕ) : cubeOriginStage A n ⟶ A :=
  snd _ _ ≫ originStageMap A n

variable {I : Type} {U : I → A.left.Opens}

/-- The actual restriction of the normalized cube to the stage. -/
def Cocycle.cubeOnOriginStage (C : Cocycle U) (n : ℕ) :
    Cocycle (cubeRefinement (R := U) (stageFirst A n) (stageSecond A n) (stageThird A n)) :=
  C.normalizedCubeOnRefinement (stageFirst A n) (stageSecond A n) (stageThird A n)

def originStageInclusion (n : ℕ) : originStage A n ⟶ originStage A (n+1) :=
  Over.homMk (localThickeningInclusion A.left (identityClosedPoint A) n) (by
    change _ ≫ _ ≫ A.hom = _
    rw [← Category.assoc, localThickeningInclusion_map]
    rfl)

def cubeStageInclusion (n : ℕ) : cubeOriginStage A n ⟶ cubeOriginStage A (n+1) :=
  (𝟙 (A ⊗ A)) ⊗ₘ originStageInclusion A n

theorem cubeStageInclusion_first (n : ℕ) :
    cubeStageInclusion A n ≫ stageFirst A (n+1) = stageFirst A n := by
  simp [cubeStageInclusion, stageFirst]

theorem cubeStageInclusion_second (n : ℕ) :
    cubeStageInclusion A n ≫ stageSecond A (n+1) = stageSecond A n := by
  simp [cubeStageInclusion, stageSecond]

theorem cubeStageInclusion_third (n : ℕ) :
    cubeStageInclusion A n ≫ stageThird A (n+1) = stageThird A n := by
  have h : originStageInclusion A n ≫ originStageMap A (n+1) = originStageMap A n :=
    Over.OverMorphism.ext (localThickeningInclusion_map _ _ _)
  unfold cubeStageInclusion stageThird
  rw [tensorHom_snd_assoc, h]

private theorem originStage_one_map :
    originStageMap A 1 = 1 := by
  let x := identityClosedPoint A
  let o : Spec (.of k) ⟶ A.left := (η[A]).left
  let q := A.left.descResidueField (Scheme.stalkClosedPointTo o)
  let m := Spec.map q
  have fac : m ≫ A.left.fromSpecResidueField x = o :=
    A.left.descResidueField_stalkClosedPointTo_fromSpecResidueField k o
  have overEta : o ≫ A.hom = 𝟙 (Spec (.of k)) := (η[A]).w
  have : Flat m := inferInstanceAs (Flat (Spec.map q))
  have : Surjective m := ⟨Function.surjective_to_subsingleton m⟩
  have : QuasiCompact m := inferInstanceAs (QuasiCompact (Spec.map q))
  have : EffectiveEpi m := inferInstance
  have residue : A.left.fromSpecResidueField x = (A.left.fromSpecResidueField x ≫ A.hom) ≫ o := by
    apply (cancel_epi m).mp
    calc
      m ≫ A.left.fromSpecResidueField x = o := fac
      _ = (o ≫ A.hom) ≫ o := ((congrArg (· ≫ o) overEta).trans (Category.id_comp o)).symm
      _ = ((m ≫ A.left.fromSpecResidueField x) ≫ A.hom) ≫ o :=
        congrArg (fun t => (t ≫ A.hom) ≫ o) fac.symm
      _ = (m ≫ A.left.fromSpecResidueField x) ≫ A.hom ≫ o := Category.assoc _ _ _
      _ = m ≫ A.left.fromSpecResidueField x ≫ A.hom ≫ o := Category.assoc _ _ _
      _ = _ := congrArg (m ≫ ·) (Category.assoc _ _ _).symm
  let I := IsLocalRing.maximalIdeal (A.left.presheaf.stalk x)
  let e : A.left.residueField x ⟶ CommRingCat.of ((A.left.presheaf.stalk x) ⧸ I^1) :=
    CommRingCat.ofHom (Ideal.quotEquivOfEq (pow_one I)).symm.toRingHom
  let i := Spec.map e
  have em : A.left.residue x ≫ e = CommRingCat.ofHom (Ideal.Quotient.mk (I^1)) := by
    ext a
    rfl
  have oneMap : localThickeningMap A.left x 1 = i ≫ A.left.fromSpecResidueField x := by
    calc
      _ = Spec.map (A.left.residue x ≫ e) ≫ A.left.fromSpecStalk x :=
        congrArg (fun z => Spec.map z ≫ A.left.fromSpecStalk x) em.symm
      _ = _ := by rw [Spec.map_comp, Category.assoc]; rfl
  apply Over.OverMorphism.ext
  change localThickeningMap A.left x 1 = (localThickeningMap A.left x 1 ≫ A.hom) ≫ o
  calc
    _ = i ≫ A.left.fromSpecResidueField x := oneMap
    _ = i ≫ (A.left.fromSpecResidueField x ≫ A.hom) ≫ o :=
      congrArg (i ≫ ·) residue
    _ = (i ≫ A.left.fromSpecResidueField x) ≫ A.hom ≫ o := (Category.assoc i (A.left.fromSpecResidueField x) (A.hom ≫ o)).symm
    _ = ((i ≫ A.left.fromSpecResidueField x) ≫ A.hom) ≫ o := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun t => (t ≫ A.hom) ≫ o) oneMap.symm

/-- The zero stage of the actual local cube has the frame of its rigidified
zero face. -/
def Cocycle.cubeOnOriginStage_zeroFrame (C : Cocycle U) :
    FrameIso (C.cubeOnOriginStage A 1) ((C.cubeOnOriginStage A 1).pow 0) :=
  C.normalizedCubeOnRefinement_face _ _ _ (Or.inr (Or.inr (by
    rw [stageThird, originStage_one_map, MonObj.comp_one])))

abbrev cubeStageCharts (A : Over (Spec (.of k))) [GrpObj A] (U : I → A.left.Opens) (n : ℕ) :=
  cubeRefinement (R := U) (stageFirst A n) (stageSecond A n) (stageThird A n)

theorem cubeStageCharts_cover (cover : ⊤ ≤ iSup U) (n : ℕ) : ⊤ ≤ iSup (cubeStageCharts A U n) :=
  cubeRefinement_cover _ _ _ cover

theorem cubeStageCharts_preimage (n : ℕ) (j : (Bool × Bool × Bool) → I) :
    cubeStageCharts A U n j = (cubeStageInclusion A n).left ⁻¹ᵁ cubeStageCharts A U (n+1) j := by
  have h := cubeRefinement_precomp (R := U) (cubeStageInclusion A n)
    (stageFirst A (n+1)) (stageSecond A (n+1)) (stageThird A (n+1)) j
  rw [cubeStageInclusion_first, cubeStageInclusion_second, cubeStageInclusion_third] at h
  exact h

private theorem cubePullback_congr {B T X : Over (Spec (.of k))} [GrpObj X]
    {R : I → X.left.Opens} (C : Cocycle R) (a b c : T ⟶ X) (f : B ⟶ T) (a' b' c' : B ⟶ X)
    (ea : f ≫ a = a') (eb : f ≫ b = b') (ec : f ≫ c = c')
    (h : ∀ j, cubeRefinement (R := R) a' b' c' j ≤ f.left ⁻¹ᵁ cubeRefinement (R := R) a b c j) :
    (C.normalizedCubeOnRefinement a b c).pullAcross f.left h = C.normalizedCubeOnRefinement a' b' c' := by
  subst a'; subst b'; subst c'
  exact C.normalizedCube_pullback a b c f

/-- Reduction between consecutive local stages pulls back the actual
normalized cube, including its zero-vertex normalization. -/
theorem Cocycle.cubeOnOriginStage_reduction (C : Cocycle U) (n : ℕ) :
    (C.cubeOnOriginStage A (n+1)).pullAcross (cubeStageInclusion A n).left
      (fun j => (cubeStageCharts_preimage (U := U) A n j).le) = C.cubeOnOriginStage A n :=
  cubePullback_congr C _ _ _ (cubeStageInclusion A n) _ _ _
    (cubeStageInclusion_first A n) (cubeStageInclusion_second A n) (cubeStageInclusion_third A n) _

end ActualThickening


section RectangularCorrection

variable {X : Scheme} {I J : Type} {U : I × J → X.Opens}

private theorem sectionRestrict_comp {V W Z : X.Opens} (h : W ≤ V) (g : Z ≤ W)
    (v : Γ(X,V)) :
    sectionRestrict g (sectionRestrict h v) = sectionRestrict (g.trans h) v := by
  change ((X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE g).op) v) =
    X.presheaf.map (homOfLE (g.trans h)).op v
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- On a rectangular cover, row and column primitives correct every
transition. The diagonal transition is the sum along two edges on the
same intersection, with no assumption of a direct diagonal lift law. -/
def Cocycle.correctRectangularFrame (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ)
    (w : ∀ i, Γ(X,U i)) (zero : ∀ i, w i*w i = 0)
    (row : ∀ i i' j, C.frameError a (i,j) (i',j) =
      sectionRestrict inf_le_right (w (i',j)) - sectionRestrict inf_le_left (w (i,j)))
    (column : ∀ i j j', C.frameError a (i,j) (i,j') =
      sectionRestrict inf_le_right (w (i,j')) - sectionRestrict inf_le_left (w (i,j)))
    (rectangular : ∀ i i' j j', U (i,j) ⊓ U (i',j') ≤ U (i',j))
    (sq : ∀ i j k, sectionRestrict
        (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left) (C.frameError a i j) *
      sectionRestrict
        (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (C.frameError a j k) = 0)
    (annihilate : ∀ i j, sectionRestrict inf_le_left (w i) * C.frameError a i j = 0) :
    FrameIso (C.pow 0) C := by
  apply C.correctFrame a w zero ?_ annihilate
  rintro ⟨i,j⟩ ⟨i',j'⟩
  let x : I × J := (i,j)
  let y : I × J := (i',j)
  let z : I × J := (i',j')
  let V := U x ⊓ U z
  have vx : V ≤ U x := inf_le_left
  have vy : V ≤ U y := rectangular i i' j j'
  have vz : V ≤ U z := inf_le_right
  have incl : V ≤ U x ⊓ U y ⊓ U z := le_inf (le_inf vx vy) vz
  have step := congrArg (sectionRestrict incl) (C.frameError_cocycle a x y z (sq x y z))
  change sectionRestrict incl
      (sectionRestrict _ (C.frameError a x y) + sectionRestrict _ (C.frameError a y z)) =
    sectionRestrict incl (sectionRestrict _ (C.frameError a x z)) at step
  have e : sectionRestrict (le_inf vx vy) (C.frameError a x y) +
      sectionRestrict (le_inf vy vz) (C.frameError a y z) = C.frameError a x z := by
    have tmp : sectionRestrict (le_rfl : V ≤ U x ⊓ U z) (C.frameError a x z) =
        C.frameError a x z := by
      change ((X.presheaf.map (𝟙 (Opposite.op V))) (C.frameError a x z)) = _
      exact congrArg (fun f : Γ(X,V) ⟶ Γ(X,V) => f (C.frameError a x z)) (CategoryTheory.Functor.map_id _ _)
    exact (by simpa only [map_add, sectionRestrict_comp] using step :
      sectionRestrict (le_inf vx vy) (C.frameError a x y) +
        sectionRestrict (le_inf vy vz) (C.frameError a y z) =
          sectionRestrict (le_rfl : V ≤ U x ⊓ U z) (C.frameError a x z)).trans tmp
  have r : sectionRestrict (le_inf vx vy) (C.frameError a x y) =
      sectionRestrict vy (w y) - sectionRestrict vx (w x) := by
    simpa only [sectionRestrict_comp, map_sub] using congrArg (sectionRestrict (le_inf vx vy)) (row i i' j)
  have c : sectionRestrict (le_inf vy vz) (C.frameError a y z) =
      sectionRestrict vz (w z) - sectionRestrict vy (w y) := by
    simpa only [sectionRestrict_comp, map_sub] using congrArg (sectionRestrict (le_inf vy vz)) (column i' j j')
  change C.frameError a x z = sectionRestrict vz (w z) - sectionRestrict vx (w x)
  rw [← e, r, c]
  abel

end RectangularCorrection


section TensorAdic

variable {k B R : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

/-- The adic reduction as a map of ground-field algebras. -/
abbrev adicStepAlg (I : Ideal R) (n : ℕ) : R ⧸ I^(n+1) →ₐ[k] R ⧸ I^n :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- Reduction on the coordinate algebra of the product of an affine chart
and the local thickening. -/
abbrev affineAdicStep (I : Ideal R) (n : ℕ) :
    B ⊗[k] (R ⧸ I^(n+1)) →ₐ[k] B ⊗[k] (R ⧸ I^n) :=
  Algebra.TensorProduct.map (AlgHom.id k B) (adicStepAlg I n)

theorem affineAdicStep_surjective (I : Ideal R) (n : ℕ) :
    Function.Surjective (affineAdicStep (B := B) (k := k) I n) :=
  Algebra.TensorProduct.map_surjective _ _ Function.surjective_id (adicStep_surjective I n)

/-- Square-zero really persists on the product chart. Its kernel is the
extension of the adic kernel in the coordinate algebra of the product. -/
theorem affineAdicStep_kernel_sq (I : Ideal R) (n : ℕ) (hn : 0 < n) :
    RingHom.ker (affineAdicStep (B := B) (k := k) I n) ^ 2 = ⊥ := by
  have sq : RingHom.ker (adicStepAlg (k := k) I n) ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    exact Ideal.mem_bot.mpr (adicStep_kernel_mul I n hn x y (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hy))
  rw [Algebra.TensorProduct.lTensor_ker _ (adicStep_surjective I n), ← Ideal.map_pow, sq, Ideal.map_bot]

theorem affineAdicStep_liftUnit (I : Ideal R) (n : ℕ) (hn : 0 < n) (u : (B ⊗[k] (R ⧸ I^n))ˣ) :
    ∃ v : (B ⊗[k] (R ⧸ I^(n+1)))ˣ,
      Units.map (affineAdicStep (B := B) (k := k) I n).toRingHom.toMonoidHom v = u := by
  apply liftUnit_of_squareZero _ (affineAdicStep_surjective I n) _ u
  intro a b ha hb
  have h : a*b ∈ RingHom.ker (affineAdicStep (B := B) (k := k) I n)^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha) (RingHom.mem_ker.mpr hb)
  rwa [affineAdicStep_kernel_sq I n hn, Ideal.mem_bot] at h

end TensorAdic


section ActualRectangles
open TopologicalSpace

open CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Scheme}
variable (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))

/-- An actual rectangular open of a scheme product. -/
def rectangleOpen (U : X.Opens) (V : Y.Opens) : (pullback π ρ).Opens :=
  (pullback.fst π ρ) ⁻¹ᵁ U ⊓ (pullback.snd π ρ) ⁻¹ᵁ V

theorem rectangleOpen_cover {I J : Type} (U : I → X.Opens) (V : J → Y.Opens)
    (coU : ⊤ ≤ iSup U) (coV : ⊤ ≤ iSup V) :
    ⊤ ≤ iSup (fun q : I × J => rectangleOpen π ρ (U q.1) (V q.2)) := by
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (coU (show (pullback.fst π ρ) x ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (coV (show (pullback.snd π ρ) x ∈ (⊤ : Y.Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩

theorem rectangleOpen_overlap (U U' : X.Opens) (V V' : Y.Opens) :
    rectangleOpen π ρ U V ⊓ rectangleOpen π ρ U' V' = rectangleOpen π ρ (U ⊓ U') (V ⊓ V') := by
  ext p
  change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

private abbrev rectangleTile (U : X.Opens) (V : Y.Opens) :=
  pullback (U.ι ≫ π) (V.ι ≫ ρ)

private def tileMap (U : X.Opens) (V : Y.Opens) : rectangleTile π ρ U V ⟶ pullback π ρ :=
  pullback.map (U.ι ≫ π) (V.ι ≫ ρ) π ρ U.ι V.ι (𝟙 _) (by simp) (by simp)

private instance tileMap_openImmersion (U : X.Opens) (V : Y.Opens) :
    IsOpenImmersion (tileMap π ρ U V) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) (inferInstanceAs (IsOpenImmersion U.ι))
    (inferInstanceAs (IsOpenImmersion V.ι)) rfl rfl

/-- The rectangle in the product is the pullback of the constituent opens.
This also identifies the affine tile used for tensor coordinates. -/
def rectangleTileIso (U : X.Opens) (V : Y.Opens) :
    rectangleTile π ρ U V ≅ (rectangleOpen π ρ U V).toScheme :=
  IsOpenImmersion.isoOfRangeEq (tileMap π ρ U V) (rectangleOpen π ρ U V).ι (by
    rw [Scheme.Opens.range_ι]
    change Set.range (tileMap π ρ U V) =
      (pullback.fst π ρ) ⁻¹' (U : Set X) ∩ (pullback.snd π ρ) ⁻¹' (V : Set Y)
    unfold tileMap
    rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι])

theorem rectangleOpen_affine (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (rectangleOpen π ρ U V) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : IsAffine (rectangleTile π ρ U V) := inferInstanceAs (IsAffine (pullback (U.ι ≫ π) (V.ι ≫ ρ)))
  exact IsAffine.of_isIso (rectangleTileIso π ρ U V).inv

end ActualRectangles


section AffineLifting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem endomorphism_sq_of_range (I : Ideal R) (sq : I*I = ⊥)
    (D : M →ₗ[R] M) (range : ∀ z, D z ∈ I • (⊤ : Submodule R M)) :
    D.comp D = 0 := by
  apply LinearMap.ext
  intro z
  have m : D (D z) ∈ (I*I) • (⊤ : Submodule R M) := by
    have mem : D (D z) ∈ (I • (⊤ : Submodule R M)).map D := ⟨D z, range z, rfl⟩
    rw [Submodule.map_smul'', Submodule.map_top] at mem
    have hle : LinearMap.range D ≤ I • (⊤ : Submodule R M) := by
      rintro _ ⟨x,rfl⟩
      exact range x
    exact (mul_smul I I (⊤ : Submodule R M)).symm ▸ smul_le_smul_left I hle mem
  rw [sq] at m
  change D (D z) ∈ (0 : Ideal R) • (⊤ : Submodule R M) at m
  rw [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] at m
  exact m

private def onePlusEndEquiv (D : M →ₗ[R] M) (sq : D.comp D = 0) : M ≃ₗ[R] M := by
  let id : M →ₗ[R] M := LinearMap.id
  refine LinearEquiv.ofLinearMap (id + D) (id - D) ?_ ?_
  · rw [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_sub, LinearMap.comp_id, sq, sub_zero]
    abel
  · rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_add, LinearMap.comp_id, sq, add_zero]
    abel

/-- A free rank-one reduction of a projective module lifts through a
square-zero ideal. The lift induces the specified trivialization after
reduction. -/
theorem lift_free_rankOne_squareZero [Module.Projective R M] (I : Ideal R) (sq : I*I = ⊥)
    (e : (R ⧸ (I • (⊤ : Submodule R R))) ≃ₗ[R] (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∃ u : R ≃ₗ[R] M,
      (I • (⊤ : Submodule R M)).mkQ.comp u.toLinearMap =
        e.toLinearMap.comp (I • (⊤ : Submodule R R)).mkQ := by
  let A := I • (⊤ : Submodule R R)
  let B := I • (⊤ : Submodule R M)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property B.mkQ (e.toLinearMap.comp A.mkQ) B.mkQ_surjective
  obtain ⟨g,hg⟩ := Module.projective_lifting_property A.mkQ (e.symm.toLinearMap.comp B.mkQ) A.mkQ_surjective
  have r₁ (z : R) : (g (f z) - z) ∈ A := by
    rw [← Submodule.ker_mkQ A]
    change A.mkQ (g (f z) - z) = 0
    have h₁ : A.mkQ (g (f z)) = e.symm (B.mkQ (f z)) := LinearMap.congr_fun hg _
    have h₂ : B.mkQ (f z) = e (A.mkQ z) := LinearMap.congr_fun hf _
    rw [map_sub, h₁, h₂, LinearEquiv.symm_apply_apply, sub_self]
  have r₂ (z : M) : (f (g z) - z) ∈ B := by
    rw [← Submodule.ker_mkQ B]
    change B.mkQ (f (g z) - z) = 0
    have h₁ : B.mkQ (f (g z)) = e (A.mkQ (g z)) := LinearMap.congr_fun hf _
    have h₂ : A.mkQ (g z) = e.symm (B.mkQ z) := LinearMap.congr_fun hg _
    rw [map_sub, h₁, h₂, LinearEquiv.apply_symm_apply, sub_self]
  have gf : LinearMap.id + (g.comp f - LinearMap.id) = g.comp f := by abel
  have fg : LinearMap.id + (f.comp g - LinearMap.id) = f.comp g := by abel
  have injGF : Function.Injective (g.comp f) := by
    rw [← gf]
    let E := onePlusEndEquiv _ (endomorphism_sq_of_range I sq (g.comp f - LinearMap.id) r₁)
    change Function.Injective (fun x => E x)
    exact E.injective
  have surjFG : Function.Surjective (f.comp g) := by
    rw [← fg]
    let E := onePlusEndEquiv _ (endomorphism_sq_of_range I sq (f.comp g - LinearMap.id) r₂)
    change Function.Surjective (fun x => E x)
    exact E.surjective
  have inj : Function.Injective f := fun a b e => injGF (congrArg g e)
  have surj : Function.Surjective f := fun z => by
    obtain ⟨w,e⟩ := surjFG z
    exact ⟨g w,e⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,surj⟩, hf⟩

end AffineLifting


section ActualAxes

open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

variable {k : Type} [Field k] (A : Over (Spec (.of k))) [CategoryTheory.GrpObj A]
variable {I : Type} {U : I → A.left.Opens}

private abbrev cubeAxisStage (n : ℕ) := A ⊗ originStage A n

private abbrev axisFirst (n : ℕ) (left : Bool) : cubeAxisStage A n ⟶ A :=
  if left then (1 : cubeAxisStage A n ⟶ A) else fst _ _

private abbrev axisSecond (n : ℕ) (left : Bool) : cubeAxisStage A n ⟶ A :=
  if left then fst _ _ else (1 : cubeAxisStage A n ⟶ A)

private abbrev axisThird (n : ℕ) : cubeAxisStage A n ⟶ A :=
  snd _ _ ≫ originStageMap A n

/-- Inclusion of either zero face at every stage of the origin completion. -/
def cubeAxisMap (n : ℕ) (left : Bool) : cubeAxisStage A n ⟶ cubeOriginStage A n :=
  lift (lift (axisFirst A n left) (axisSecond A n left)) (snd _ _)

theorem cubeAxisMap_first (n : ℕ) (left : Bool) :
    cubeAxisMap A n left ≫ stageFirst A n = axisFirst A n left := by
  simp [cubeAxisMap, stageFirst, ← Category.assoc]

theorem cubeAxisMap_second (n : ℕ) (left : Bool) :
    cubeAxisMap A n left ≫ stageSecond A n = axisSecond A n left := by
  simp [cubeAxisMap, stageSecond, ← Category.assoc]

theorem cubeAxisMap_third (n : ℕ) (left : Bool) :
    cubeAxisMap A n left ≫ stageThird A n = axisThird A n := by
  simp [cubeAxisMap, stageThird, ← Category.assoc]

def Cocycle.cubeOnOriginAxis (C : Cocycle U) (n : ℕ) (left : Bool) :
    Cocycle (cubeRefinement (R := U) (axisFirst A n left) (axisSecond A n left) (axisThird A n)) :=
  C.normalizedCubeOnRefinement (axisFirst A n left) (axisSecond A n left) (axisThird A n)

private theorem cubeAxisCharts_preimage (n : ℕ) (left : Bool) (j : (Bool × Bool × Bool) → I) :
    cubeRefinement (R := U) (axisFirst A n left) (axisSecond A n left) (axisThird A n) j =
      (cubeAxisMap A n left).left ⁻¹ᵁ cubeStageCharts A U n j := by
  have h := cubeRefinement_precomp (R := U) (cubeAxisMap A n left)
    (stageFirst A n) (stageSecond A n) (stageThird A n) j
  rwa [cubeAxisMap_first, cubeAxisMap_second, cubeAxisMap_third] at h

/-- The trivialized axis is a restriction of the actual cube, rather than
an auxiliary cocycle with the same face values. -/
theorem Cocycle.cubeOnOriginAxis_restrict (C : Cocycle U) (n : ℕ) (left : Bool) :
    (C.cubeOnOriginStage A n).pullAcross (cubeAxisMap A n left).left
      (fun j => (cubeAxisCharts_preimage (U := U) A n left j).le) = C.cubeOnOriginAxis A n left :=
  cubePullback_congr C _ _ _ (cubeAxisMap A n left) _ _ _
    (cubeAxisMap_first A n left) (cubeAxisMap_second A n left) (cubeAxisMap_third A n left) _

/-- Both rigidified axes have frames at every actual origin stage. -/
def Cocycle.cubeOnOriginAxis_frame (C : Cocycle U) (n : ℕ) (left : Bool) :
    FrameIso (C.cubeOnOriginAxis A n left) ((C.cubeOnOriginAxis A n left).pow 0) :=
  C.normalizedCubeOnRefinement_face _ _ _ (by
    cases left
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl)

end ActualAxes

section FiniteAffineCover

open TopologicalSpace

/-- Properness over the field supplies a finite affine atlas, including a
chart through the specified point for the axis evaluation. -/
theorem exists_finite_affine_cover_at {k : Type} [Field k] {X : Scheme}
    (π : X ⟶ Spec (.of k)) [IsProper π] (x : X) :
    ∃ (I : Type) (_ : Fintype I) (U : I → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (⊤ ≤ iSup U) ∧ ∃ i, x ∈ U i := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let c := X.affineCover.finiteSubcover
  let U (i : c.I₀) := (c.f i).opensRange
  have cover : ⊤ ≤ iSup U := c.iSup_opensRange.ge
  have aff (i : c.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (c.f i)
  exact ⟨c.I₀,inferInstance,U,aff,cover,Opens.mem_iSup.mp (cover (show x ∈ (⊤ : X.Opens) from trivial))⟩

end FiniteAffineCover


section RelativeAxes

variable {k : Type*} [Field k] {A B G H : Type*}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup G] [Module k G] [AddCommGroup H] [Module k H]

/-- Inclusion-exclusion extends compatible corrections on the two faces
of a rectangle, also when one factor includes the graded coefficient
module of the square-zero layer. -/
theorem extend_compatible_axis_corrections
    (i : G →ₗ[k] A) (j : H →ₗ[k] B) (r : A →ₗ[k] G) (q : B →ₗ[k] H)
    (ri : r.comp i = LinearMap.id) (qj : q.comp j = LinearMap.id)
    (a : A ⊗[k] H) (b : G ⊗[k] B)
    (same : TensorProduct.map r LinearMap.id a = TensorProduct.map LinearMap.id q b) :
    ∃ c : A ⊗[k] B, TensorProduct.map LinearMap.id q c = a ∧ TensorProduct.map r LinearMap.id c = b := by
  refine ⟨TensorProduct.map LinearMap.id j a + TensorProduct.map i LinearMap.id b -
    TensorProduct.map i j (TensorProduct.map r LinearMap.id a), ?_, ?_⟩
  · simp only [map_add, map_sub, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
      qj, TensorProduct.map_id, LinearMap.id_apply]
    have e := congrArg (TensorProduct.map i (LinearMap.id : H →ₗ[k] H)) same
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at e
    rw [e, add_sub_cancel_right]
  · simp only [map_add, map_sub, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
      ri, TensorProduct.map_id, LinearMap.id_apply]
    rw [← LinearMap.comp_assoc, ri, LinearMap.id_comp, add_sub_cancel_left]

/-- A normalized potential is determined by its row differential once
its restriction to the first axis is zero. -/
theorem normalized_potential_unique {A' : Type*} [AddCommGroup A'] [Module k A']
    (d : A →ₗ[k] A') (i : G →ₗ[k] A) (r : A →ₗ[k] G)
    (ri : r.comp i = LinearMap.id) (kd : d.ker = i.range)
    (a b : A ⊗[k] B) (rows : TensorProduct.map d LinearMap.id a = TensorProduct.map d LinearMap.id b)
    (axes : TensorProduct.map r LinearMap.id a = TensorProduct.map r LinearMap.id b) : a = b := by
  obtain ⟨s,hs,_,_⟩ := exists_normalized_differential_split d i r ri kd
  have ha := tensor_map_sum_left i r d s hs a
  rw [rows, axes, tensor_map_sum_left i r d s hs b] at ha
  exact ha.symm

end RelativeAxes


section FrameReduction
open Opposite

variable {I : Type} {X Y : Scheme} {U : I → Y.Opens} {V : I → X.Opens}

private abbrev pullChartUnit (f : X ⟶ Y) {P : Y.Opens} {Q : X.Opens}
    (h : Q ≤ f ⁻¹ᵁ P) : Γ(Y,P)ˣ →* Γ(X,Q)ˣ :=
  Units.map (f.appLE P Q h).hom.toMonoidHom

private theorem pullChartUnit_restrict (f : X ⟶ Y)
    {P P' : Y.Opens} {Q Q' : X.Opens} (hp : P' ≤ P) (hq : Q' ≤ Q)
    (h : Q ≤ f ⁻¹ᵁ P) (h' : Q' ≤ f ⁻¹ᵁ P') (u : Γ(Y,P)ˣ) :
    pullChartUnit f h' (restrict hp u) = restrict hq (pullChartUnit f h u) := by
  apply Units.ext
  change (Y.presheaf.map (homOfLE hp).op ≫ f.appLE P' Q' h') u.val =
    (f.appLE P Q h ≫ X.presheaf.map (homOfLE hq).op) u.val
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem Cocycle.frameDefect_pullAcross (C : Cocycle U) (f : X ⟶ Y)
    (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) (a : ∀ i, Γ(Y,U i)ˣ) (i j : I) :
    let p : V i ⊓ V j ≤ f ⁻¹ᵁ (U i ⊓ U j) := fun _ z => ⟨h i z.1,h j z.2⟩
    pullChartUnit f p (C.frameDefect a i j) =
      (C.pullAcross f h).frameDefect (fun i => pullChartUnit f (h i) (a i)) i j := by
  let p : V i ⊓ V j ≤ f ⁻¹ᵁ (U i ⊓ U j) := fun _ z => ⟨h i z.1,h j z.2⟩
  change pullChartUnit f p (restrict inf_le_left (a i) /
    (restrict inf_le_right (a j) * C.transition i j)) =
      restrict inf_le_left (pullChartUnit f (h i) (a i)) /
        (restrict inf_le_right (pullChartUnit f (h j) (a j)) * pullChartUnit f p (C.transition i j))
  rw [map_div, map_mul, pullChartUnit_restrict, pullChartUnit_restrict]

theorem FrameIso.frameDefect_eq_one {C : Cocycle U} (b : FrameIso (C.pow 0) C) (i j : I) :
    C.frameDefect b.unit i j = 1 := by
  have h := b.overlap i j
  change restrict inf_le_left (b.unit i) * C.transition i j ^0 =
    restrict inf_le_right (b.unit j) * C.transition i j at h
  rw [pow_zero, mul_one] at h
  exact div_eq_one.mpr h

end FrameReduction

section OriginReduction
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

variable {k : Type} [Field k] {I : Type}
variable (A : Over (Spec (.of k))) [GrpObj A] {U : I → A.left.Opens}

/-- For the actual consecutive origin stages of the cube, defects of
candidate lifts of a frame vanish under reduction on every overlap. -/
theorem Cocycle.originStage_lift_error_mem_ker (C : Cocycle U) (n : ℕ)
    (b : FrameIso ((C.cubeOnOriginStage A n).pow 0) (C.cubeOnOriginStage A n))
    (a : ∀ i, Γ((cubeOriginStage A (n+1)).left,cubeStageCharts A U (n+1) i)ˣ)
    (lifted : ∀ i, pullChartUnit (cubeStageInclusion A n).left
      (cubeStageCharts_preimage (U := U) A n i).le (a i) = b.unit i) (i j) :
    let f := (cubeStageInclusion A n).left
    let p : cubeStageCharts A U n i ⊓ cubeStageCharts A U n j ≤
        f ⁻¹ᵁ (cubeStageCharts A U (n+1) i ⊓ cubeStageCharts A U (n+1) j) :=
      fun _ z => ⟨(cubeStageCharts_preimage (U := U) A n i).le z.1,
        (cubeStageCharts_preimage (U := U) A n j).le z.2⟩
    (C.cubeOnOriginStage A (n+1)).frameError a i j ∈ RingHom.ker (f.appLE _ _ p).hom := by
  let f := (cubeStageInclusion A n).left
  let h (i : _) := (cubeStageCharts_preimage (U := U) A n i).le
  let C' := C.cubeOnOriginStage A (n+1)
  let C₀ := C.cubeOnOriginStage A n
  have e : C'.pullAcross f h = C₀ := C.cubeOnOriginStage_reduction A n
  have step := C'.frameDefect_pullAcross f h a i j
  have unitEq : (fun i => pullChartUnit f (h i) (a i)) = b.unit := funext lifted
  have prod : pullChartUnit f _ (C'.frameDefect a i j) = 1 :=
    step.trans ((congrArg₂ (fun B v => B.frameDefect v i j) e unitEq).trans (b.frameDefect_eq_one i j))
  apply RingHom.mem_ker.mpr
  change (f.appLE _ _ _).hom ((C'.frameDefect a i j).val - 1) = 0
  rw [map_sub, map_one]
  exact sub_eq_zero.mpr (congrArg Units.val prod)

end OriginReduction


section AffineSquareZeroBaseChange
open CategoryTheory.Limits

variable {k : Type} [Field k] {X Y Y' : Scheme}
  [IsAffine X] [IsAffine Y] [IsAffine Y']
variable (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k)) (g : Y' ⟶ Y)

/-- The base change of the reduction morphism to an actual affine chart. -/
abbrev affineReductionMap : pullback π (g ≫ ρ) ⟶ pullback π ρ :=
  pullback.map π (g ≫ ρ) π ρ (𝟙 X) g (𝟙 _) (by simp) (by simp)

omit [IsAffine X] [IsAffine Y] [IsAffine Y'] in
omit [IsAffine X] [IsAffine Y] [IsAffine Y'] in
private theorem affineReduction_over :
    affineReductionMap π ρ g ≫ productBase π ρ = productBase π (g ≫ ρ) := by
  dsimp [affineReductionMap, productBase, pullback.map]
  rw [pullback.lift_fst_assoc, Category.comp_id]

/-- Over an affine tile the square-zero property is preserved by the
actual product morphism, with the identification coming from pullback
of affine schemes rather than a chosen presentation. -/
theorem affineReduction_squareZero
    (surj : Function.Surjective g.appTop)
    (zero : ∀ a b, g.appTop a = 0 → g.appTop b = 0 → a*b = 0) :
    let q := affineReductionMap π ρ g
    Function.Surjective q.appTop ∧ ∀ a b, q.appTop a = 0 → q.appTop b = 0 → a*b = 0 := by
  let A := affineProductSections π ρ
  let B := affineProductSections π (g ≫ ρ)
  let F := affineReductionMap π ρ g
  let u := fieldAppTop F (affineReduction_over π ρ g)
  let v : FieldSections ρ ⊤ →ₐ[k] FieldSections (g ≫ ρ) ⊤ := fieldAppTop g rfl
  let w := Algebra.TensorProduct.map (AlgHom.id k (FieldSections π ⊤)) v
  have hv : Function.Surjective v := surj
  have comm : ∀ a, u (A a) = B (w a) := by
    intro a
    have nat := affineProductSections_natural π ρ π (g ≫ ρ) (𝟙 X) g (Category.id_comp _) rfl
    have e : fieldAppTop (𝟙 X) (Category.id_comp π) = AlgHom.id k (FieldSections π ⊤) := by
      ext b
      change (𝟙 X : X ⟶ X).appTop b = b
      exact congrArg (fun q : Γ(X, ⊤) ⟶ Γ(X, ⊤) => q b) Scheme.Hom.id_appTop
    rw [e] at nat
    exact LinearMap.congr_fun nat a
  have hw : Function.Surjective w := Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hv
  have square : RingHom.ker w ^ 2 = ⊥ := by
    have basic : RingHom.ker v ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      exact Ideal.mem_bot.mpr (zero a b (RingHom.mem_ker.mp ha) (RingHom.mem_ker.mp hb))
    change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k (FieldSections π ⊤)) v)^2 = ⊥
    rw [Algebra.TensorProduct.lTensor_ker _ hv, ← Ideal.map_pow, basic, Ideal.map_bot]
  change Function.Surjective u ∧ ∀ a b, u a = 0 → u b = 0 → a*b = 0
  constructor
  · intro v'
    obtain ⟨b,rfl⟩ := B.surjective v'
    obtain ⟨a,rfl⟩ := hw b
    exact ⟨A a, comm a⟩
  · intro a b ha hb
    obtain ⟨a,rfl⟩ := A.surjective a
    obtain ⟨b,rfl⟩ := A.surjective b
    have za : w a = 0 := B.injective ((comm a).symm.trans (ha.trans (map_zero B).symm))
    have zb : w b = 0 := B.injective ((comm b).symm.trans (hb.trans (map_zero B).symm))
    have m : a*b ∈ RingHom.ker w ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr za) (RingHom.mem_ker.mpr zb)
    rw [square, Ideal.mem_bot] at m
    rw [← map_mul, m, map_zero]

end AffineSquareZeroBaseChange


section ActualAffineThickening

open CategoryTheory.Limits

private theorem specMap_squareZero {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (surj : Function.Surjective f)
    (sq : ∀ a b, f a = 0 → f b = 0 → a*b = 0) :
    let g := Spec.map (CommRingCat.ofHom f)
    Function.Surjective g.appTop ∧ ∀ a b, g.appTop a = 0 → g.appTop b = 0 → a*b = 0 := by
  let g := Spec.map (CommRingCat.ofHom f)
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let t := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  have tri (x : Γ(Spec (.of R),⊤)) : t (g.appTop x) = f (e x) :=
    congrArg (fun q : Γ(Spec (.of R),⊤) ⟶ CommRingCat.of S => q x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
  change Function.Surjective g.appTop ∧ _
  constructor
  · intro y
    obtain ⟨v,hv⟩ := surj (t y)
    obtain ⟨w,hw⟩ := e.surjective v
    exact ⟨w,t.injective ((tri w).trans (hw ▸ hv))⟩
  · intro a b ha hb
    have a' : f (e a) = 0 := (tri a).symm.trans (ha ▸ map_zero t)
    have b' : f (e b) = 0 := (tri b).symm.trans (hb ▸ map_zero t)
    apply e.injective
    rw [map_mul, map_zero, sq _ _ a' b']

private theorem affineReduction_squareZero_of_over {k : Type} [Field k] {X Y Y' : Scheme}
    [IsAffine X] [IsAffine Y] [IsAffine Y'] (π : X ⟶ Spec (.of k))
    (ρ : Y ⟶ Spec (.of k)) (ρ' : Y' ⟶ Spec (.of k))
    (g : Y' ⟶ Y) (triangle : g ≫ ρ = ρ')
    (surj : Function.Surjective g.appTop)
    (zero : ∀ a b, g.appTop a = 0 → g.appTop b = 0 → a*b = 0) :
    let f := pullback.map π ρ' π ρ (𝟙 X) g (𝟙 _) (by simp) (by rw [triangle, Category.comp_id])
    Function.Surjective f.appTop ∧ ∀ a b, f.appTop a = 0 → f.appTop b = 0 → a*b = 0 := by
  subst ρ'
  exact affineReduction_squareZero π ρ g surj zero

variable {k : Type} [Field k] (A : Over (Spec (.of k))) [GrpObj A]
variable {X : Scheme} [IsAffine X] (π : X ⟶ Spec (.of k))

/-- The multiplication-base reduction on the product of an affine tile
and the actual origin thickening. -/
def localCubeTileReduction (n : ℕ) :
    pullback π (originStage A n).hom ⟶ pullback π (originStage A (n+1)).hom :=
  pullback.map π (originStage A n).hom π (originStage A (n+1)).hom
    (𝟙 X) (localThickeningInclusion A.left (identityClosedPoint A) n) (𝟙 _)
    (by simp) (by
      change _ ≫ 𝟙 _ = _ ≫ _ ≫ A.hom
      rw [Category.comp_id, ← Category.assoc, localThickeningInclusion_map]
      rfl)

/-- For any affine tile in the first two coordinates, the genuine origin
stage reduction is surjective on sections and has square-zero kernel. -/
theorem localCubeTileReduction_squareZero (n : ℕ) (hn : 0 < n) :
    let f := localCubeTileReduction A π n
    Function.Surjective f.appTop ∧ ∀ a b, f.appTop a = 0 → f.appTop b = 0 → a*b = 0 := by
  let I := IsLocalRing.maximalIdeal (A.left.presheaf.stalk (identityClosedPoint A))
  have sq := specMap_squareZero (adicStep I n) (adicStep_surjective I n) (adicStep_kernel_mul I n hn)
  have triangle : localThickeningInclusion A.left (identityClosedPoint A) n ≫
      (originStage A (n+1)).hom = (originStage A n).hom := by
    change _ ≫ _ ≫ A.hom = _
    rw [← Category.assoc, localThickeningInclusion_map]
    rfl
  have : IsAffine (originStage A (n+1)).left := inferInstanceAs (IsAffine (localThickening A.left (identityClosedPoint A) (n+1)))
  have : IsAffine (originStage A n).left := inferInstanceAs (IsAffine (localThickening A.left (identityClosedPoint A) n))
  exact affineReduction_squareZero_of_over π (originStage A (n+1)).hom (originStage A n).hom
    (localThickeningInclusion A.left (identityClosedPoint A) n) triangle sq.1 sq.2

/-- A unit on the lower affine tile lifts along the actual scheme reduction. -/
theorem localCubeTileReduction_liftUnit (n : ℕ) (hn : 0 < n)
    (u : Γ(pullback π (originStage A n).hom,⊤)ˣ) :
    ∃ v : Γ(pullback π (originStage A (n+1)).hom,⊤)ˣ,
      Units.map (localCubeTileReduction A π n).appTop.hom.toMonoidHom v = u := by
  have h := localCubeTileReduction_squareZero A π n hn
  exact liftUnit_of_squareZero (localCubeTileReduction A π n).appTop.hom h.1 h.2 u

end ActualAffineThickening


section CoefficientLayer
open LinearMap

variable {k : Type*} [Field k] {M N P : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P]

/-- Taking the kernel of a reduction commutes with tensoring a chart
coordinate module over the ground field. In particular the product uses
the same additive coefficient layer as the base reduction. -/
def tensorReductionLayer (q : N →ₗ[k] P) (surj : Function.Surjective q) :
    M ⊗[k] q.ker ≃ₗ[k] (TensorProduct.map (LinearMap.id : M →ₗ[k] M) q).ker := by
  let u := TensorProduct.map (LinearMap.id : M →ₗ[k] M) q.ker.subtype
  have range : (TensorProduct.map (LinearMap.id : M →ₗ[k] M) q).ker = u.range :=
    (lTensor_exact M q.exact_subtype_ker_map surj).linearMap_ker_eq
  let s := q.ker.subtype.leftInverse
  have hs := q.ker.subtype.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have left : Function.LeftInverse (TensorProduct.map (LinearMap.id : M →ₗ[k] M) s) u := by
    intro x
    change TensorProduct.map LinearMap.id s (TensorProduct.map LinearMap.id q.ker.subtype x) = x
    rw [TensorProduct.map_map, LinearMap.id_comp, hs, TensorProduct.map_id]
    rfl
  exact LinearEquiv.ofBijective (u.codRestrict _ (fun z => range ▸ ⟨z,rfl⟩)) ⟨
    fun _ _ e => left.injective (congrArg Subtype.val e),
    fun z => by
      have hz : z.val ∈ u.range := by rw [← range]; exact z.property
      obtain ⟨x,hx⟩ := hz
      exact ⟨x,Subtype.ext hx⟩⟩

end CoefficientLayer

section AffineCoefficientLayer

open CategoryTheory.Limits

variable {k : Type} [Field k] {X Y Y' : Scheme}
  [IsAffine X] [IsAffine Y] [IsAffine Y']

/-- The kernel on affine product charts is the chart module tensored with
the kernel on the thickened base. The identification uses the restriction
map of the product scheme. -/
def affineReductionLayer (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k)) (g : Y' ⟶ Y)
    (surj : Function.Surjective g.appTop) :
    let v := (fieldAppTop g (rfl : g ≫ ρ = g ≫ ρ)).toLinearMap
    let u := (fieldAppTop (affineReductionMap π ρ g) (affineReduction_over π ρ g)).toLinearMap
    (FieldSections π ⊤ ⊗[k] v.ker) ≃ₗ[k] u.ker := by
  let v := (fieldAppTop g (rfl : g ≫ ρ = g ≫ ρ)).toLinearMap
  let u := (fieldAppTop (affineReductionMap π ρ g) (affineReduction_over π ρ g)).toLinearMap
  let w := TensorProduct.map (LinearMap.id : FieldSections π ⊤ →ₗ[k] FieldSections π ⊤) v
  let A := (affineProductSections π ρ).toLinearEquiv
  let B := (affineProductSections π (g ≫ ρ)).toLinearEquiv
  have comm (a : FieldSections π ⊤ ⊗[k] FieldSections ρ ⊤) : u (A a) = B (w a) := by
    have nat := affineProductSections_natural π ρ π (g ≫ ρ) (𝟙 X) g (Category.id_comp _) rfl
    have id : fieldAppTop (𝟙 X) (Category.id_comp π) = AlgHom.id k (FieldSections π ⊤) := by
      ext b
      change (𝟙 X : X ⟶ X).appTop b = b
      exact congrArg (fun q : Γ(X, ⊤) ⟶ Γ(X, ⊤) => q b) Scheme.Hom.id_appTop
    rw [id] at nat
    exact LinearMap.congr_fun nat a
  let map := A.toLinearMap.comp w.ker.subtype
  have into (a : w.ker) : map a ∈ u.ker := by
    change u (A a.val) = 0
    exact (comm a.val).trans ((congrArg B a.property).trans (map_zero B))
  let f := map.codRestrict u.ker into
  have injective : Function.Injective f :=
    fun _ _ e => Subtype.ext (A.injective (congrArg Subtype.val e))
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := A.surjective b.val
    have zero : w a = 0 := B.injective ((comm a).symm.trans
      ((congrArg u ha).trans (b.property.trans (map_zero B).symm)))
    exact ⟨⟨a,zero⟩, Subtype.ext ha⟩
  exact (tensorReductionLayer v surj).trans (LinearEquiv.ofBijective f ⟨injective, onto⟩)

end AffineCoefficientLayer

section AlgebraizationInput
open scoped CategoryTheory.MonObj

/-- Completion of the actual local ring at the group identity is
faithfully flat. This is the base map for descent after algebraization. -/
theorem faithfullyFlat_originCompletion {k : Type} [Field k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsProper A.hom] :
    Module.FaithfullyFlat (A.left.presheaf.stalk (identityClosedPoint A))
      (AdicCompletion (IsLocalRing.maximalIdeal (A.left.presheaf.stalk (identityClosedPoint A)))
        (A.left.presheaf.stalk (identityClosedPoint A))) := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  exact faithfullyFlat_stalkCompletion A.left (identityClosedPoint A)

end AlgebraizationInput


section MixedCompatibility

variable {X : Scheme} {I : Type} {U : I → X.Opens}

/-- Read the error from a pair of frames on a smaller open. -/
def Cocycle.frameErrorOn (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ)
    {W : X.Opens} (i j : I) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(X,W) :=
  sectionRestrict (le_inf hi hj) (C.frameError a i j)

theorem Cocycle.frameErrorOn_add (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ)
    {W : X.Opens} (i j k : I) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k)
    (square : C.frameErrorOn a i j hi hj * C.frameErrorOn a j k hj hk = 0) :
    C.frameErrorOn a i j hi hj + C.frameErrorOn a j k hj hk = C.frameErrorOn a i k hi hk := by
  let r : W ≤ U i ⊓ U j ⊓ U k := le_inf (le_inf hi hj) hk
  have e := congrArg Units.val (C.frameDefect_cocycle a i j k)
  have p := congrArg (sectionRestrict r) e
  simp only [Units.val_mul, map_mul] at p
  change sectionRestrict r
      (sectionRestrict _ (C.frameDefect a i j).val) *
    sectionRestrict r (sectionRestrict _ (C.frameDefect a j k).val) =
      sectionRestrict r (sectionRestrict _ (C.frameDefect a i k).val) at p
  simp only [sectionRestrict_comp] at p
  simp only [Cocycle.frameErrorOn, Cocycle.frameError, map_sub, map_one] at square ⊢
  linear_combination p - square

/-- The mixed row and column equation follows from the two paths across
a rectangle of actual frames. Both paths are compared on the same open. -/
theorem Cocycle.frameErrorOn_rectangle (C : Cocycle U) (a : ∀ i, Γ(X,U i)ˣ)
    {W : X.Opens} (i j l m : I) (hi : W ≤ U i) (hj : W ≤ U j) (hl : W ≤ U l) (hm : W ≤ U m)
    (sq₁ : C.frameErrorOn a i j hi hj * C.frameErrorOn a j m hj hm = 0)
    (sq₂ : C.frameErrorOn a i l hi hl * C.frameErrorOn a l m hl hm = 0) :
    C.frameErrorOn a i j hi hj + C.frameErrorOn a j m hj hm =
      C.frameErrorOn a i l hi hl + C.frameErrorOn a l m hl hm :=
  (C.frameErrorOn_add a i j m hi hj hm sq₁).trans (C.frameErrorOn_add a i l m hi hl hm sq₂).symm

end MixedCompatibility

section VerticalCancellation

variable {X Y : Scheme} {I J : Type} {U : I → X.Opens} {V : J → Y.Opens}

/-- A common-refinement isomorphism over the identity is effective on
the original common chart family. -/
theorem Cocycle.frames_of_commonFrames {B D : Cocycle U}
    (e : B.commonFrames D (𝟙 X) (𝟙 X)) : Nonempty (FrameIso B D) := by
  obtain ⟨J₀,W,co,i,j,hi,hj,⟨e⟩⟩ := e
  let c := D.compareAtlasPullbacks (V := W) (𝟙 X) j i hj hi
  exact ⟨FrameIso.descendRefinement i hi co (e.comp c)⟩

/-- Once a bundle is pulled back from the base, its trivialization on the
section suffices. This is the cancellation of the base line in a vertical
divisor argument. -/
theorem Cocycle.trivial_of_basePullback {B : Cocycle U} {D : Cocycle V}
    (π : X ⟶ Y) (o : Y ⟶ X) (section_eq : o ≫ π = 𝟙 _)
    (descended : B.commonFrames D (𝟙 X) π)
    (rigidified : B.commonFrames (B.pow 0) (π ≫ o) (𝟙 X)) :
    Nonempty (FrameIso B (B.pow 0)) := by
  have p := Cocycle.commonFrames_precomp descended (π ≫ o)
  rw [Category.comp_id, Category.assoc, section_eq, Category.comp_id] at p
  exact Cocycle.frames_of_commonFrames (Cocycle.commonFrames_trans
    (Cocycle.commonFrames_trans descended (Cocycle.commonFrames_symm p)) rigidified)

end VerticalCancellation


section CompletionComparison

variable {R M N : Type} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- For a finite module diagram, the kernel of its completed
differential is the scalar extension of its original kernel. In applying
this to coherent sections a finite model of the section diagram is needed. -/
def completedFiniteKernel (I : Ideal R) (d : M →ₗ[R] N) :
    (AdicCompletion I R ⊗[R] d.ker) ≃ₗ[AdicCompletion I R]
      (AdicCompletion.map I d).ker := by
  let g := d.rangeRestrict
  have hg : Function.Surjective g := d.surjective_rangeRestrict
  have he : Function.Exact d.ker.subtype g := by
    intro m
    have h : g m = 0 ↔ m ∈ d.ker :=
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [h]
    exact ⟨fun h => ⟨⟨m,h⟩,rfl⟩, by rintro ⟨v,rfl⟩; exact v.property⟩
  have hex := AdicCompletion.map_exact (I := I) Subtype.val_injective he hg
  have eq : (AdicCompletion.map I d).ker = (AdicCompletion.map I d.ker.subtype).range := by
    have inj := AdicCompletion.map_injective I (f := d.range.subtype) Subtype.val_injective
    have decomp : d = d.range.subtype.comp g := rfl
    conv_lhs => rw [decomp, ← AdicCompletion.map_comp]
    rw [LinearMap.ker_comp_of_ker_eq_bot (AdicCompletion.map I g)
      (LinearMap.ker_eq_bot.mpr inj)]
    exact hex.linearMap_ker_eq
  have : Module.Finite R d.ker := inferInstance
  let iso := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I d.ker
  let lift := AdicCompletion.map I d.ker.subtype
  have il : Function.Injective lift := AdicCompletion.map_injective I Subtype.val_injective
  have hl (a : AdicCompletion I d.ker) : lift a ∈ (AdicCompletion.map I d).ker := by
    rw [eq]
    exact ⟨a,rfl⟩
  let lifted := lift.codRestrict _ hl
  have inj : Function.Injective lifted := fun _ _ e => il (congrArg Subtype.val e)
  have onto : Function.Surjective lifted := by
    intro b
    have hb : b.val ∈ lift.range := by rw [← eq]; exact b.property
    obtain ⟨a,ha⟩ := hb
    exact ⟨a,Subtype.ext ha⟩
  exact iso.trans (LinearEquiv.ofBijective lifted ⟨inj,onto⟩)

end CompletionComparison

section AffineFrameDescent

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- Equal pullbacks of a unit descend through the actual faithfully flat
tensor equalizer. Apply this to compatible algebraized frame coordinates. -/
theorem descend_unit_of_equal_tensor (u : Sˣ)
    (h : (u.val ⊗ₜ[R] (1 : S)) = ((1 : S) ⊗ₜ[R] u.val)) :
    ∃! a : Rˣ, Units.map (algebraMap R S).toMonoidHom a = u := by
  have read := Algebra.codRestrictEqLocusPushoutCocone.bijective_of_faithfullyFlat R S
  have element (x : S) (hx : x ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] x) :
      ∃ a : R, algebraMap R S a = x := by
    let p := CommRingCat.pushoutCocone R S S
    let z : (CommRingCat.equalizerFork p.inl p.inr).pt := ⟨x,hx⟩
    obtain ⟨a,ha⟩ := read.2 z
    exact ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨a,ha⟩ := element u.val h
  have hinv : ((u⁻¹ : Sˣ).val ⊗ₜ[R] (1 : S)) = ((1 : S) ⊗ₜ[R] (u⁻¹ : Sˣ).val) := by
    let l : S →+* S ⊗[R] S := Algebra.TensorProduct.includeLeftRingHom
    let r : S →+* S ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
    have ue : Units.map l.toMonoidHom u = Units.map r.toMonoidHom u := Units.ext h
    exact congrArg Units.val ((map_inv _ _).trans ((congrArg Inv.inv ue).trans (map_inv _ _).symm))
  obtain ⟨b,hb⟩ := element (u⁻¹ : Sˣ).val hinv
  have inj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have inv : a*b = 1 := inj (by rw [map_mul, ha, hb, map_one]; exact u.val_inv)
  refine ⟨⟨a,b,inv,(mul_comm b a).trans inv⟩, Units.ext ha, fun v hv => ?_⟩
  exact Units.ext (inj ((congrArg Units.val hv).trans ha.symm))

end AffineFrameDescent

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames

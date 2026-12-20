/- Ravel Project, various models
Effective scalar descent for a semilinear algebra spanned by fixed
elements. No finite-dimensional restriction on the coordinate ring. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Module TensorProduct IntermediateField CategoryTheory AlgebraicGeometry
noncomputable section
attribute [local instance] absoluteGalois
variable (L : IntermediateField ℚ Closure)
  (B : Type) [CommRing B] [Algebra Closure B] [MulSemiringAction L.fixingSubgroup B]
  (sem : ∀ (g : L.fixingSubgroup) (a : Closure),
    g • (algebraMap Closure B a) = algebraMap Closure B (g.val a))

abbrev invRing := FixedPoints.subring B L.fixingSubgroup

include sem in
theorem fixed_scalars (a : L) : algebraMap Closure B a.val ∈ invRing L B :=
  fun g => (sem g a.val).trans (congrArg _ ((mem_fixingSubgroup_iff _ _).mp g.property _ a.property))

def fixedBase (sem : ∀ (g : L.fixingSubgroup) (a : Closure),
    g • (algebraMap Closure B a) = algebraMap Closure B (g.val a)) : L →+* invRing L B :=
  ((algebraMap Closure B).comp L.val.toRingHom).codRestrict _ (fixed_scalars L B sem)

theorem choose_fixed_basis (span : Submodule.span Closure (invRing L B : Set B) = ⊤) :
    ∃ (s : Set B) (b : Basis s Closure B), ∀ i, b i ∈ invRing L B := by
  let S : Set B := invRing L B
  have h : LinearIndepOn Closure id (∅ : Set B) := linearIndepOn_empty _ _
  let s := h.extend (Set.empty_subset S)
  have lin : LinearIndependent Closure (fun i : s => i.val) :=
    (h.linearIndepOn_extend (Set.empty_subset S)).linearIndependent_restrict
  have full : ⊤ ≤ Submodule.span Closure (Set.range (fun i : s => i.val)) := by
    rw [Subtype.range_coe]
    exact (h.span_extend_eq_span (Set.empty_subset S)).trans span |>.ge
  refine ⟨s,Basis.mk lin full,fun i => ?_⟩
  rw [Basis.mk_apply]
  exact h.extend_subset (Set.empty_subset S) i.property

include sem in
theorem fixed_coeff {I : Type} (b : Basis I Closure B) (fixed : ∀ i, b i ∈ invRing L B)
    (x : invRing L B) (i : I) : b.repr x.val i ∈ L := by
  apply (show fixedField L.fixingSubgroup ≤ L from (InfiniteGalois.fixedField_fixingSubgroup L).le)
  intro σ
  let g := σ.val
  have eq (y : B) : b.repr (σ • y) i = g (b.repr y i) := by
    classical
    have h : y ∈ Submodule.span Closure (Set.range b) := by rw [b.span_eq]; trivial
    induction h using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp [smul_add,hx,hy]
    | mem y h =>
      obtain ⟨j,rfl⟩ := h
      rw [show σ • b j = b j from fixed j σ]
      by_cases e : j = i <;> simp [e]
    | smul a y _ ih =>
      have e : σ • (a • y) = g a • (σ • y) := by
        rw [Algebra.smul_def,smul_mul',sem σ a]
        exact (Algebra.smul_def _ _).symm
      rw [e,map_smul b.repr (g a),map_smul b.repr a,Finsupp.smul_apply,Finsupp.smul_apply,ih,smul_eq_mul,smul_eq_mul,map_mul]
  exact (eq x.val).symm.trans (by rw [show σ • x.val = x.val from x.property σ])

theorem basis_pushout {K E R T I : Type} [Field K] [Field E] [CommRing R] [CommRing T]
    [Algebra K E] [Algebra K R] [Algebra E T] [Algebra R T] [Algebra K T]
    [IsScalarTower K R T] [IsScalarTower K E T]
    (a : Basis I K R) (b : Basis I E T) (h : ∀ i, algebraMap R T (a i) = b i) :
    CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap K E))
      (CommRingCat.ofHom (algebraMap K R)) (CommRingCat.ofHom (algebraMap E T))
      (CommRingCat.ofHom (algebraMap R T)) := by
  apply CommRingCat.isPushout_iff_isPushout.mpr
  let e := (a.baseChange E).equiv b (Equiv.refl _)
  constructor
  apply IsBaseChange.of_equiv e
  have eq : e.toLinearMap.restrictScalars K ∘ₗ TensorProduct.mk K E R 1 =
      (IsScalarTower.toAlgHom K R T).toLinearMap := by
    apply a.ext
    intro i
    change e (1 ⊗ₜ[K] a i) = algebraMap R T (a i)
    rw [← Basis.baseChange_apply,h]
    exact Basis.equiv_apply _ _ _ _
  exact fun x => LinearMap.congr_fun eq x

theorem fixed_pushout (sem : ∀ (g : L.fixingSubgroup) (a : Closure),
    g • (algebraMap Closure B a) = algebraMap Closure B (g.val a))
    (span : Submodule.span Closure (invRing L B : Set B) = ⊤) :
    CategoryTheory.IsPushout (CommRingCat.ofHom L.val.toRingHom)
      (CommRingCat.ofHom (fixedBase L B sem)) (CommRingCat.ofHom (algebraMap Closure B))
      (CommRingCat.ofHom (invRing L B).subtype) := by
  classical
  let := (fixedBase L B sem).toAlgebra
  let := ((algebraMap Closure B).comp L.val.toRingHom).toAlgebra
  let : IsScalarTower L Closure B := ⟨fun a b x => mul_smul a.val b x⟩
  let : IsScalarTower L (invRing L B) B := ⟨fun a b x => show (algebraMap Closure B a.val * b.val)*x = a.val • (b.val*x) by rw [mul_assoc,Algebra.smul_def]⟩
  obtain ⟨I,b,fixed⟩ := choose_fixed_basis L B span
  let v : I → invRing L B := fun i => ⟨b i,fixed i⟩
  have li : LinearIndependent L v := by
    let f := Algebra.linearMap (invRing L B) B
    exact LinearIndependent.of_comp (f.restrictScalars L) (b.linearIndependent.restrict_scalars' L)
  have sp : ⊤ ≤ Submodule.span L (Set.range v) := by
    intro x _
    let c (i : I) : L := ⟨b.repr x.val i,fixed_coeff L B sem b fixed x i⟩
    have e : x = ∑ i ∈ (b.repr x.val).support, c i • v i := by
      apply Subtype.ext
      change x.val = (invRing L B).subtype (∑ i ∈ (b.repr x.val).support, c i • v i)
      rw [map_sum]
      change x.val = ∑ i ∈ (b.repr x.val).support, algebraMap Closure B (b.repr x.val i) * b i
      simp_rw [← Algebra.smul_def]
      exact (b.linearCombination_repr x.val).symm
    rw [e]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  let a := Basis.mk li sp
  exact @basis_pushout L Closure (invRing L B) B I _ _ _ _ _ _ _ _ _
    (@IsScalarTower.of_algebraMap_eq L (invRing L B) B _ _ _ _ _ _ (fun _ => rfl))
    (@IsScalarTower.of_algebraMap_eq L Closure B _ _ _ _ _ _ (fun _ => rfl))
    a b (fun i => by unfold a; rw [Basis.mk_apply]; rfl)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

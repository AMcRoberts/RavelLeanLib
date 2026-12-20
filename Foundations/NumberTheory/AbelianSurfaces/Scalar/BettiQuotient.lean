/- Ravel Project, various models
The arithmetic orbit space, including all finite adelic components.
At covering levels, the trivial-coefficient model is identified with
ordinary scalar singular cochains on that space. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiAdelization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open CategoryTheory Simplicial
noncomputable section

variable {Γ A B : Type} [Group Γ] [Group A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B]
    (α : Γ →* A) (β : Γ →* B) (K : Subgroup B)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]

def orbits : Setoid (X × (B ⧸ K)) where
  r x y := ∃ g : Γ, α g • x.1 = y.1 ∧ β g • x.2 = y.2
  iseqv := {
    refl := fun x => ⟨1,by simp⟩
    symm := by
      rintro x y ⟨g,h,e⟩
      exact ⟨g⁻¹,by rw [map_inv,← h,inv_smul_smul],by rw [map_inv,← e,inv_smul_smul]⟩
    trans := by
      rintro x y z ⟨g,h,e⟩ ⟨u,s,t⟩
      exact ⟨u*g,by rw [map_mul,mul_smul,h,s],by rw [map_mul,mul_smul,e,t]⟩ }

abbrev Space := Quotient (orbits α β K X)
def project : X × (B ⧸ K) → Space α β K X := Quotient.mk _

omit [IsTopologicalGroup B] [ContinuousConstSMul A X] in
theorem project_continuous : Continuous (project α β K X) := continuous_quot_mk

def descendCell {n : SimplexCategory} (s : Cell X n) (b : B) : Cell (Space α β K X) n :=
  ⟨fun t => project α β K X (s t,QuotientGroup.mk b),
    (project_continuous α β K X).comp (s.continuous.prodMk continuous_const)⟩

omit [IsTopologicalGroup B] in
theorem descend_rational {n : SimplexCategory} (s : Cell X n) (b : B) (γ : Γ) :
    descendCell α β K X (α γ • s) (β γ*b) = descendCell α β K X s b := by
  symm
  apply ContinuousMap.ext
  intro t
  apply Quotient.sound
  exact ⟨γ,rfl,rfl⟩

omit [IsTopologicalGroup B] [ContinuousConstSMul A X] in
theorem descend_level {n : SimplexCategory} (s : Cell X n) (b k : B) (h : k ∈ K) :
    descendCell α β K X s (b*k) = descendCell α β K X s b := by
  apply ContinuousMap.ext
  intro t
  change project α β K X (s t,QuotientGroup.mk (b*k)) = project α β K X (s t,QuotientGroup.mk b)
  rw [QuotientGroup.mk_mul_of_mem _ h]

variable {n : SimplexCategory}
omit [ContinuousConstSMul A X] in
theorem cell_lift (op : IsOpen (K : Set B)) (cov : IsCoveringMap (project α β K X))
    (s : Cell (Space α β K X) n) : ∃ v b, descendCell α β K X v b = s := by
  have : DiscreteTopology (B ⧸ K) := QuotientGroup.discreteTopology op
  have : ContractibleSpace (SimplexCategory.toTop₀.obj n) :=
    (convex_stdSimplex ℝ (Fin (n.len+1))).contractibleSpace
      ⟨_,single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (SimplexCategory.toTop₀.obj n) :=
    (convex_stdSimplex ℝ (Fin (n.len+1))).locallyPathConnectedSpace
  let t : SimplexCategory.toTop₀.obj n := ⟨_,single_mem_stdSimplex ℝ 0⟩
  obtain ⟨x,hx⟩ := Quotient.exists_rep (s t)
  obtain ⟨v,⟨_,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts s t x hx
  have loc := (IsLocallyConstant.iff_continuous (fun i => (v i).2)).mpr v.continuous.snd
  obtain ⟨b,hb⟩ := QuotientGroup.mk_surjective (v t).2
  refine ⟨⟨fun i => (v i).1,v.continuous.fst⟩,b,?_⟩
  apply ContinuousMap.ext
  intro i
  change project α β K X ((v i).1,QuotientGroup.mk b) = s i
  rw [hb,loc.apply_eq_of_preconnectedSpace t i]
  exact congrFun he i

omit [IsTopologicalGroup B] in
theorem cell_unique (cov : IsCoveringMap (project α β K X))
    (s t : Cell X n) (a b : B) (eq : descendCell α β K X s a = descendCell α β K X t b) :
    ∃ γ : Γ, α γ • s = t ∧ ∃ k ∈ K, β γ * a * k = b := by
  let i : SimplexCategory.toTop₀.obj n := ⟨_,single_mem_stdSimplex ℝ 0⟩
  have same : project α β K X (s i,QuotientGroup.mk a) =
      project α β K X (t i,QuotientGroup.mk b) := ContinuousMap.congr_fun eq i
  obtain ⟨γ,hx,hb⟩ := Quotient.exact same
  change α γ • s i = t i at hx
  change (QuotientGroup.mk (β γ * a) : B ⧸ K) = QuotientGroup.mk b at hb
  refine ⟨γ,?_,(β γ*a)⁻¹*b,QuotientGroup.eq.mp hb,mul_inv_cancel_left _ _⟩
  let p : SimplexCategory.toTop₀.obj n → X × (B ⧸ K) := fun j =>
    ((α γ • s) j,QuotientGroup.mk (β γ*a))
  let q : SimplexCategory.toTop₀.obj n → X × (B ⧸ K) := fun j => (t j,QuotientGroup.mk b)
  have ep : project α β K X ∘ p = project α β K X ∘ q :=
    congrArg DFunLike.coe ((descend_rational α β K X s a γ).trans eq)
  have e := cov.eq_of_comp_eq (g₁ := p) (g₂ := q)
    ((α γ • s).continuous.prodMk continuous_const)
    (t.continuous.prodMk continuous_const) ep i (Prod.ext hx hb)
  exact ContinuousMap.ext (fun j => congrArg Prod.fst (congrFun e j))

variable (R : Type) [Field R]
def pullScalar (n : SimplexCategory) : (Cell (Space α β K X) n → R) →ₗ[R]
    cochains α β (1 : Γ →* Module.End R R) K X n where
  toFun f := ⟨fun s b => f (descendCell α β K X s b),by
    constructor
    · intro γ s b; exact congrArg f (descend_rational α β K X s b γ)
    · intro s b k h; exact congrArg f (descend_level α β K X s b k h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_bijective (op : IsOpen (K : Set B)) (cov : IsCoveringMap (project α β K X))
    (n : SimplexCategory) : Function.Bijective (pullScalar α β K X R n) := by
  constructor
  · intro f g h
    funext s
    obtain ⟨v,b,rfl⟩ := cell_lift α β K X op cov s
    exact congrArg (fun z => z.val v b) h
  · intro f
    choose v b hv using fun s : Cell (Space α β K X) n => cell_lift α β K X op cov s
    refine ⟨fun s => f.val (v s) (b s),?_⟩
    apply Subtype.ext
    funext t a
    let s := descendCell α β K X t a
    obtain ⟨γ,ht,k,hk,ha⟩ := cell_unique α β K X cov (v s) t (b s) a (hv s)
    change f.val (v s) (b s) = f.val t a
    exact (show f.val (α γ • v s) (β γ * b s * k) = f.val (v s) (b s) by
      rw [f.property.2 _ _ _ hk,f.property.1]; rfl).symm.trans (by rw [ht,ha])

omit [IsTopologicalGroup B] in
theorem pull_face {m n : SimplexCategory} (i : m ⟶ n) (f : Cell (Space α β K X) m → R) :
    pullFace α β (1 : Γ →* Module.End R R) K X i (pullScalar α β K X R m f) =
    pullScalar α β K X R n (fun s => f (restrictCell _ i s)) := rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

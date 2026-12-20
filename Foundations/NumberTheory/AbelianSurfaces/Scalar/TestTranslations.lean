/- Ravel Project, various models
A criterion on arbitrary test schemes, including nonreduced ones.
Two morphisms into a free chart have the same quotient map precisely
when they are locally related by deck translations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeckPartition
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem unit_on_basic (T : Scheme.{0}) (x : Γ(T,⊤)) :
    IsUnit ((T.basicOpen x).ι.appTop x) := by
  apply (T.basicOpen x).toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤
  intro y _
  apply ((T.basicOpen x).toScheme.mem_basicOpen_top _ y).mp
  rw [← Scheme.preimage_basicOpen_top,Scheme.Opens.ι_preimage_self]
  trivial

theorem sum_open {T : Scheme.{0}} {I : Type} [Fintype I]
    (c : I → Γ(T,⊤)) (h : ∑ i, c i = 1) (t : T) : ∃ i, t ∈ T.basicOpen (c i) := by
  let r := (T.presheaf.germ ⊤ t trivial).hom
  have u : IsUnit (∑ i, r (c i)) := by rw [← map_sum,h,map_one]; exact isUnit_one
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum u
  exact ⟨i,(T.mem_basicOpen_top _ _).mpr hi⟩

theorem invariant_eq {T X : Scheme.{0}} (a b : T ⟶ X) {R : CommRingCat}
    (φ : R ⟶ Γ(X,⊤)) (same : a ≫ X.toSpecΓ ≫ Spec.map φ = b ≫ X.toSpecΓ ≫ Spec.map φ) :
    φ ≫ a.appTop = φ ≫ b.appTop := by
  rw [← Category.assoc,← Category.assoc,Scheme.toSpecΓ_naturality,
    Scheme.toSpecΓ_naturality,Category.assoc,Category.assoc,← Spec.map_comp,← Spec.map_comp] at same
  have h := congrArg (fun f : T ⟶ Spec R => (Scheme.ΓSpecIso R).inv ≫ f.appTop) same
  exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (φ ≫ a.appTop)).symm.trans
    (h.trans (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (φ ≫ b.appTop)))

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
  {T : Scheme.{0}}

theorem local_translates (U : Box A) (a b : T ⟶ upstairs (p := p) A n U)
    (same : a ≫ localForward A d H n U = b ≫ localForward A d H n U) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (g : orbitKernel A d.basis H n),
      W.ι ≫ a = W.ι ≫ b ≫ (onFour A d.basis H n (pre_stable (p := p) A n U.val) g).left := by
  classical
  let u := pre_stable (p := p) A n U.val
  let := deckAction A d.basis H n u
  have : Finite (orbitKernel A d.basis H n) := kernel_finite A d.basis H n
  let := Fintype.ofFinite (deckGroup A d.basis H n)
  have aff := upstairs_affine A d n U
  have eq := invariant_eq a b (CommRingCat.ofHom (chartInvariants A d.basis H n u).subtype) same
  obtain ⟨c,one,rel⟩ := partition_weights (chart_free A d H n U) a.appTop.hom b.appTop.hom
    (fun x => congrArg (fun f => f.hom x) eq)
  obtain ⟨g,hg⟩ := sum_open c one t
  refine ⟨_,hg,g.toAdd,?_⟩
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply (unit_on_basic T (c g)).mul_right_inj.mp
  let φ := (T.basicOpen (c g)).ι.appTop.hom
  exact ((map_mul φ _ _).symm.trans (congrArg φ (rel g x))).trans (map_mul φ _ _)

theorem global_translates (a b : T ⟶ totalSpace A)
    (same : a ≫ globalForward A d H n = b ≫ globalForward A d H n) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (g : orbitKernel A d.basis H n),
      W.ι ≫ a = W.ι ≫ b ≫ totalMove A d.basis H n g := by
  obtain ⟨U,z,hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (quotientDiagram A d H n)
    ((a ≫ globalForward A d H n) t)
  let q := globalForward A d H n
  let j := boxMap A d H n U
  let V := (a ≫ q) ⁻¹ᵁ j.opensRange
  have tv : t ∈ V := ⟨z,hz⟩
  let i := V.ι
  have range : Set.range (i ≫ a ≫ q) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let w := IsOpenImmersion.lift j _ range
  have e : w ≫ j = (i ≫ a) ≫ q :=
    (IsOpenImmersion.lift_fac _ _ range).trans (Category.assoc _ _ _).symm
  have f : w ≫ j = (i ≫ b) ≫ q := by
    rw [e,Category.assoc,Category.assoc]; exact congrArg (i ≫ ·) same
  let pb := chart_cartesian A d H n U
  let x := pb.lift w _ e
  let y := pb.lift w _ f
  have s : x ≫ localForward A d H n U = y ≫ localForward A d H n U :=
    (pb.lift_fst _ _ e).trans (pb.lift_fst _ _ f).symm
  obtain ⟨L,hL,g,tr⟩ := local_translates A d H n U x y s ⟨t,tv⟩
  have hx : x ≫ enter A (p^n) U = i ≫ a := pb.lift_snd _ _ e
  have hy : y ≫ enter A (p^n) U = i ≫ b := pb.lift_snd _ _ f
  let r := L.ι ≫ i
  have eq : r ≫ a = r ≫ b ≫ totalMove A d.basis H n g := by
    rw [show r = L.ι ≫ i from rfl,Category.assoc,← hx,← Category.assoc,tr,Category.assoc,
      Category.assoc,translate_enter,← Category.assoc y,hy,Category.assoc,Category.assoc]
  refine ⟨r.opensRange,⟨⟨⟨t,tv⟩,hL⟩,rfl⟩,g,?_⟩
  rw [← cancel_epi r.isoOpensRange.hom,← Category.assoc,← Category.assoc,
    Scheme.Hom.isoOpensRange_hom_ι,eq]

theorem descend_invariant {Y : Scheme} (f : totalSpace A ⟶ Y)
    (h : ∀ g, totalMove A d.basis H n g ≫ f = f) :
    ∃! r : orbitScheme A d H n ⟶ Y, globalForward A d H n ≫ r = f := by
  have := quotient_effective A d H n
  have compat {Z : Scheme} (a b : Z ⟶ totalSpace A)
      (e : a ≫ globalForward A d H n = b ≫ globalForward A d H n) : a ≫ f = b ≫ f := by
    apply Scheme.hom_ext_of_forall
    intro t
    obtain ⟨U,hu,g,hg⟩ := global_translates A d H n a b e t
    exact ⟨U,hu,by rw [← Category.assoc,hg,Category.assoc,Category.assoc,h]⟩
  exact ⟨_,EffectiveEpi.fac (globalForward A d H n) f compat,
    fun r hr => (cancel_epi (globalForward A d H n)).mp
      (hr.trans (EffectiveEpi.fac _ _ compat).symm)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

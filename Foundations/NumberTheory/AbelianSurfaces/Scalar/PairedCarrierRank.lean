/- Ravel Project, various models
The codimension of a paired action algebra, tested on the invariant
subspaces supplied by the absolute dichotomy. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AbsoluteSplit
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

noncomputable section

section Space
open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private def testRestriction {S P : Type*} [AddCommGroup S] [Module K S]
    [AddCommGroup P] [Module K P] (i : S →ₗ[K] V) (a : V →ₗ[K] P) :
    Module.End K V →ₗ[K] (S →ₗ[K] P) where
  toFun f := a.comp (f.comp i)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- The linear space of operators preserving a subspace. -/
def preservingSpace (U : Submodule K V) : Submodule K (Module.End K V) :=
  LinearMap.ker (testRestriction U.subtype U.mkQ)

omit [FiniteDimensional K V] in
@[simp]
theorem mem_preservingSpace (U : Submodule K V) (f : Module.End K V) :
    f ∈ preservingSpace U ↔ ∀ x ∈ U, f x ∈ U := by
  change U.mkQ.comp (f.comp U.subtype) = 0 ↔ _
  constructor
  · intro h x hx
    rw [← U.ker_mkQ, LinearMap.mem_ker]
    exact LinearMap.congr_fun h ⟨x,hx⟩
  · intro h
    apply LinearMap.ext
    intro x
    change U.mkQ (f x) = 0
    rw [← LinearMap.mem_ker, U.ker_mkQ]
    exact h x x.property

omit [FiniteDimensional K V] in
private theorem restriction_onto
    {S T P Q : Type*} [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (i : S →ₗ[K] V) (j : T →ₗ[K] V) (a : V →ₗ[K] P) (b : V →ₗ[K] Q)
    (hi : Function.Injective (i.coprod j)) (ha : Function.Surjective a)
    (hb : Function.Surjective b) :
    Function.Surjective (fun f : Module.End K V => (a.comp (f.comp i),b.comp (f.comp j))) := by
  obtain ⟨r,hr⟩ := (i.coprod j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  obtain ⟨t,ht⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  rintro ⟨f,g⟩
  refine ⟨((s.comp f).coprod (t.comp g)).comp r,Prod.ext ?_ ?_⟩
  · ext x
    have e : r (i x) = (x,0) := by
      simpa using LinearMap.congr_fun hr (x,0)
    simp [e, show a (s (f x)) = f x from LinearMap.congr_fun hs (f x)]
  · ext x
    have e : r (j x) = (0,x) := by
      simpa using LinearMap.congr_fun hr (0,x)
    simp [e, show b (t (g x)) = g x from LinearMap.congr_fun ht (g x)]

private theorem dimension_of_restrictions
    {S T : Type*} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (i : S →ₗ[K] V) (j : T →ₗ[K] V) (P Q : Submodule K V)
    (hi : Function.Injective (i.coprod j)) (D : Submodule K (Module.End K V))
    (one : ∀ f ∈ D, ∀ x, f (i x) ∈ P) (two : ∀ f ∈ D, ∀ y, f (j y) ∈ Q) :
    finrank K D + (finrank K S * finrank K (V ⧸ P) +
      finrank K T * finrank K (V ⧸ Q)) ≤ finrank K V * finrank K V := by
  let L := (testRestriction i P.mkQ).prod (testRestriction j Q.mkQ)
  have hL : Function.Surjective L := restriction_onto i j P.mkQ Q.mkQ hi
    P.mkQ_surjective Q.mkQ_surjective
  have hD : D ≤ L.ker := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · ext x
      change P.mkQ (f (i x)) = 0
      exact LinearMap.mem_ker.mp (P.ker_mkQ.symm ▸ one f hf x)
    · ext x
      change Q.mkQ (f (j x)) = 0
      exact LinearMap.mem_ker.mp (Q.ker_mkQ.symm ▸ two f hf x)
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_prod,
    Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_linearMap] at rk
  have dim := Submodule.finrank_mono hD
  omega

/-- The independent off-diagonal conditions for a nested flag. -/
theorem preserving_flag_dimension (U W : Submodule K V) (le : U ≤ W)
    (D : Submodule K (Module.End K V)) (hU : D ≤ preservingSpace U)
    (hW : D ≤ preservingSpace W) :
    finrank K D + (finrank K U * (finrank K V - finrank K U) +
      (finrank K W - finrank K U) * (finrank K V - finrank K W)) ≤
      finrank K V * finrank K V := by
  let P := U.comap W.subtype
  obtain ⟨L,hL⟩ := P.exists_isCompl
  let e := Submodule.comapSubtypeEquivOfLe le
  let i : U →ₗ[K] V := U.subtype
  let j : L →ₗ[K] V := W.subtype.comp L.subtype
  have hi : Function.Injective (i.coprod j) := by
    have he : i.coprod j = W.subtype.comp ((P.prodEquivOfIsCompl L hL).toLinearMap.comp
        (e.symm.prodCongr (LinearEquiv.refl K L)).toLinearMap) := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change (x : V) + ↑(↑y : W) = ↑((e.symm x : W) + (y : W))
      rfl
    rw [he]
    exact W.subtype_injective.comp ((P.prodEquivOfIsCompl L hL).injective.comp
      (e.symm.prodCongr (LinearEquiv.refl K L)).injective)
  have rk := dimension_of_restrictions i j U W hi D
    (fun f hf x => (mem_preservingSpace U f).mp (hU hf) x x.property)
    (fun f hf x => (mem_preservingSpace W f).mp (hW hf) (j x) (x.val.property))
  have ec : finrank K L = finrank K W - finrank K U := by
    have eL := Submodule.finrank_add_eq_of_isCompl hL
    rw [e.finrank_eq] at eL
    omega
  have eU := U.finrank_quotient_add_finrank
  have eW := W.finrank_quotient_add_finrank
  rwa [ec, show finrank K (V ⧸ U) = finrank K V - finrank K U by omega,
    show finrank K (V ⧸ W) = finrank K V - finrank K W by omega] at rk

/-- Preserving both sides of a direct sum imposes the two off-diagonal
blocks independently. -/
theorem preserving_complement_dimension (U W : Submodule K V) (hc : IsCompl U W)
    (D : Submodule K (Module.End K V)) (hU : D ≤ preservingSpace U)
    (hW : D ≤ preservingSpace W) :
    finrank K D + (finrank K U * (finrank K V - finrank K U) +
      finrank K W * (finrank K V - finrank K W)) ≤ finrank K V * finrank K V := by
  have rk := dimension_of_restrictions U.subtype W.subtype U W
    (U.prodEquivOfIsCompl W hc).injective D
    (fun f hf x => (mem_preservingSpace U f).mp (hU hf) x x.property)
    (fun f hf x => (mem_preservingSpace W f).mp (hW hf) x x.property)
  have eU := U.finrank_quotient_add_finrank
  have eW := W.finrank_quotient_add_finrank
  rwa [show finrank K (V ⧸ U) = finrank K V - finrank K U by omega,
    show finrank K (V ⧸ W) = finrank K V - finrank K W by omega] at rk

/-- In dimension four, an operator without eigenvectors can commute
with at most an eight-dimensional space of operators. Two evaluations
suffice, using two independent vectors and their images. -/
theorem commuting_space_dimension_four (dim : finrank K V = 4)
    (E : Module.End K V) (D : Submodule K (Module.End K V))
    (comm : ∀ f ∈ D, ∀ x, f (E x) = E (f x))
    (noEigen : ∀ (a : K) (x : V), E x = a • x → x = 0) :
    finrank K D ≤ 8 := by
  have : Nontrivial V := (Module.finrank_pos_iff (R := K) (M := V)).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let ev (x : V) : D →ₗ[K] V := (LinearMap.applyₗ (R := K) x).comp D.subtype
  by_cases injective : Function.Injective (ev v)
  · have h := LinearMap.finrank_le_finrank_of_injective injective
    omega
  have nk : (ev v).ker ≠ ⊥ := fun h => injective (LinearMap.ker_eq_bot.mp h)
  obtain ⟨f,hf,hf0⟩ := (ev v).ker.exists_mem_ne_zero_of_ne_bot nk
  have fv : (f : Module.End K V) v = 0 := LinearMap.mem_ker.mp hf
  obtain ⟨w,fw⟩ : ∃ w, (f : Module.End K V) w ≠ 0 := by
    by_contra! e
    exact hf0 (Subtype.ext (LinearMap.ext e))
  have pair (x : V) (hx : x ≠ 0) (a b : K) (h : a • x + b • E x = 0) : a = 0 ∧ b = 0 := by
    have zb : b = 0 := by
      by_contra nb
      have e := congrArg (fun y : V => b⁻¹ • y) (eq_neg_of_add_eq_zero_right h)
      rw [smul_smul, smul_neg, smul_smul, inv_mul_cancel₀ nb, one_smul, ← neg_smul] at e
      exact hx (noEigen _ _ e)
    subst b
    rw [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right hx, rfl⟩
  let P := K × K
  let cols (x : V) : P →ₗ[K] V :=
    ((LinearMap.fst K K K).smulRight x) + ((LinearMap.snd K K K).smulRight (E x))
  let L := (cols v).coprod (cols w)
  have pick (y : P × P) : L y =
      (y.1.1 • v + y.1.2 • E v) + (y.2.1 • w + y.2.2 • E w) := rfl
  have iL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ h
    have h' := LinearMap.mem_ker.mp h
    rw [pick] at h'
    have e' := congrArg (f : Module.End K V) h'
    simp only [map_add,map_smul,comm f f.property,fv,map_zero,smul_zero,zero_add] at e'
    obtain ⟨rfl,rfl⟩ := pair _ fw c e e'
    simp only [zero_smul,add_zero] at h'
    obtain ⟨rfl,rfl⟩ := pair v hv a b h'
    rfl
  let iso := LinearEquiv.ofInjectiveOfFinrankEq L iL (by simp [P,dim])
  let test := (ev v).prod (ev w)
  have it : Function.Injective test := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro g hg
    have h := LinearMap.mem_ker.mp hg
    have gv : (g : Module.End K V) v = 0 := congrArg Prod.fst h
    have gw : (g : Module.End K V) w = 0 := congrArg Prod.snd h
    change g = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := iso.surjective x
    change (g : Module.End K V) (L y) = 0
    simp only [pick,map_add,map_smul,comm g g.property,gv,gw,map_zero,smul_zero,add_zero]
  have bound := LinearMap.finrank_le_finrank_of_injective it
  simpa [dim] using bound

end Space

section FieldExtension
open Module

variable {K F I : Type*} [Field K] [Field F] [Algebra K F] [Fintype I] [DecidableEq I]

/-- Extension of the matrix coefficients preserves the dimension of
the spanned matrix space. -/
theorem matrix_span_extension_finrank (S : Submodule K (Matrix I I K)) :
    finrank F (Submodule.span F
      ((algebraMap K F).mapMatrix '' (S : Set (Matrix I I K)))) = finrank K S := by
  classical
  let entryCast : Matrix I I K →+* Matrix I I F := (algebraMap K F).mapMatrix
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let bS := Module.finBasis K S
  let bT := Module.finBasis K T
  let b := (bS.prod bT).map (S.prodEquivOfIsCompl T hT)
  let cast : Matrix I I K →ₗ[K] Matrix I I F :=
    ((Algebra.linearMap K F).compLeft I).compLeft I
  have bc : IsBaseChange F cast :=
    ((IsBaseChange.linearMap K F).finitePow I).finitePow I
  let B := bc.basis b
  have e (i : Fin (finrank K S)) : B (Sum.inl i) = entryCast (bS i : Matrix I I K) := by
    rw [show B (Sum.inl i) = cast (b (Sum.inl i)) from bc.basis_apply b _]
    simp [b, cast, Submodule.coe_prodEquivOfIsCompl']
    rfl
  have spanS : Submodule.span K (Set.range fun i => (bS i : Matrix I I K)) = S := by
    rw [show (fun i => (bS i : Matrix I I K)) = S.subtype ∘ bS from rfl,
      Set.range_comp, ← Submodule.map_span, bS.span_eq, Submodule.map_top, S.range_subtype]
  have eq : (Submodule.span F (Set.range fun i : Fin (finrank K S) => B (Sum.inl i))) =
      Submodule.span F (entryCast '' (S : Set (Matrix I I K))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨bS i, (bS i).property, (e i).symm⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [← spanS] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        rw [← e]
        exact Submodule.subset_span ⟨i,rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x hx ih =>
        change (cast (c • x)) ∈ _
        rw [map_smul, ← IsScalarTower.algebraMap_smul F c]
        exact Submodule.smul_mem _ _ ih
  have indep := B.linearIndependent.comp (Sum.inl : Fin (finrank K S) → _) Sum.inl_injective
  rw [← eq]
  simpa only [Function.comp_def, Fintype.card_fin] using finrank_span_eq_card indep

end FieldExtension

section CarrierDimension
open Module
attribute [local instance] absoluteGalois

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) (H)

/-- The saturated integral lattice contributes the full rank of the
rational action algebra. The stable quotient measures its codimension. -/
theorem carrierRank_add_action_dimension :
    carrierRank A d + finrank K (D) = 16 := by
  let S := (inside (D)).toSubmodule
  let f : S →ₗ[O] (D) := (((integralCast p).toLinearMap.comp S.subtype).codRestrict
    ((D).toSubmodule.restrictScalars O) (fun x => x.property))
  let L := LinearMap.range f
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i j
    exact FaithfulSMul.algebraMap_injective O K
      (congrArg (fun z : (D) => (z : Four K) i j) h)
  have : Submodule.IsLattice K L := by
    have fg : L.FG := by
      change (LinearMap.range f).FG
      rw [← Submodule.map_top]
      exact (Module.Finite.fg_top (R := O) (M := S)).map f
    refine ⟨fg,eq_top_iff.mpr ?_⟩
    intro x _
    have hx : (x : Four K) ∈ spinSpan A d.basis (H) := by
      rw [← action_span]
      exact x.property
    obtain ⟨m,Y,hY,e⟩ := clear_span A d.basis (H) x hx
    have hY' : Y ∈ S := by
      change integralCast p Y ∈ (D).toSubmodule
      rw [e]
      exact Submodule.smul_mem (D).toSubmodule _ x.property
    have hit : (p : K)^m • x ∈ L := ⟨⟨Y,hY'⟩,Subtype.ext e⟩
    have nz : (p : K)^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    simpa only [inv_smul_smul₀ nz] using
      (Submodule.span K (L : Set (D))).smul_mem (((p : K)^m)⁻¹)
        (Submodule.subset_span hit)
  have hR : finrank O L = finrank K (D) :=
    congrArg Cardinal.toNat (Submodule.IsLattice.rank' K L)
  have hS : finrank O S = finrank K (D) :=
    (LinearEquiv.ofInjective f hf).finrank_eq.trans hR
  have hQ : finrank O (Four O ⧸ S) = carrierRank A d := (carrierQuotient A d).finrank_eq
  have e := S.finrank_quotient_add_finrank
  rw [hQ,hS,Module.finrank_matrix] at e
  simpa [Index] using e

private theorem principal_frames_of_gram {I : Type} [Fintype I] [DecidableEq I]
    (a : I → H) (size : Fintype.card I = Fintype.card Index * Fintype.card Index)
    (good : (gram (restrictAction A d.basis (H) ∘ a)).det ≠ 0) :
    uniformFrames A d.basis := by
  apply (uniform_iff_principal A d.basis).mpr
  change Submodule.span K (Set.range (restrictAction A d.basis (H))) = ⊤
  apply eq_top_iff.mpr
  intro M _
  obtain ⟨c,rfl⟩ := (full (restrictAction A d.basis (H) ∘ a) size good).2 M
  change (∑ i, c i • restrictAction A d.basis (H) (a i)) ∈ _
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self (a i)))

/-- In the small positive codimensions the actual principal action
has an invariant subspace over the original coefficient field. The
commutant alternative cannot account for dimension greater than eight
without a rational invariant subspace. -/
theorem principal_rational_invariant_of_small_rank
    (pos : carrierRank A d ≠ 0) (small : carrierRank A d < 8) :
    ∃ U : Submodule K (Index → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∀ g : H, ∀ x ∈ U, restrictAction A d.basis (H) g *ᵥ x ∈ U := by
  have bad : ¬ uniformFrames A d.basis :=
    fun frames => pos ((carrierRank_spec A d).1.mpr frames)
  rcases frame_trichotomy A d.basis (H) with ⟨a,ha⟩ | existent | ⟨X,comm,ns⟩
  · exact (bad (principal_frames_of_gram A d a (by simp [Index]) ha)).elim
  · exact existent
  · by_contra absent
    let E : Module.End K (Index → K) := Matrix.toLin' X
    have noEigen (a : K) (w : Index → K) (e : E w = a • w) : w = 0 := by
      by_contra ne
      apply absent
      let U := Module.End.eigenspace E a
      have mem (x : Index → K) : x ∈ U ↔ X *ᵥ x = a • x := Module.End.mem_eigenspace_iff
      refine ⟨U,?_,fun h => ns a ?_,fun g x hx => ?_⟩
      · intro h
        have hw := (mem w).mpr e
        rw [h] at hw
        exact ne (by simpa using hw)
      · apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro x
        have hX := (mem x).mp (h ▸ Submodule.mem_top (x := x))
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hX, Matrix.scalar_apply,
          ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
      · rw [mem] at hx ⊢
        rw [mulVec_mulVec,comm,← mulVec_mulVec,hx,mulVec_smul]
    let S := (D).toSubmodule.map (Matrix.toLin' : Four K ≃ₗ[K] Module.End K (Index → K)).toLinearMap
    have commS : ∀ f ∈ S, ∀ x, f (E x) = E (f x) := by
      rintro _ ⟨M,hM,rfl⟩ x
      change M *ᵥ (X *ᵥ x) = X *ᵥ (M *ᵥ x)
      rw [mulVec_mulVec, mulVec_mulVec]
      congr 1
      rw [action_span] at hM
      induction hM using Submodule.span_induction with
      | mem M hM =>
        obtain ⟨g,rfl⟩ := hM
        exact (comm g).symm
      | zero => simp
      | add M N _ _ hm hn => rw [add_mul,mul_add,hm,hn]
      | smul c M _ hm => rw [smul_mul_assoc,mul_smul_comm,hm]
    have vd : finrank K (Index → K) = 4 := by simp [Index]
    have h := commuting_space_dimension_four vd E S commS noEigen
    change finrank K ((D).toSubmodule.map
      (Matrix.toLin' : Four K ≃ₗ[K] Module.End K (Index → K)).toLinearMap) ≤ 8 at h
    rw [LinearEquiv.finrank_map_eq] at h
    change finrank K (D) ≤ 8 at h
    have tot := carrierRank_add_action_dimension A d
    omega

/-- A single scalar clears the saturation of the integral action
span. The bound is fixed before taking any torsion depth. -/
theorem principal_integral_saturation_delay :
    ∃ M : ℕ, ∀ X ∈ inside (D), (p : O)^M • X ∈ integralWords A d.basis (H) := by
  classical
  let S := (inside (D)).toSubmodule
  let I := integralWords A d.basis (H)
  let b := Module.finBasis O S
  have clear (i : Fin (finrank O S)) :
      ∃ m : ℕ, (p : O)^m • (b i : Four O) ∈ I := by
    obtain ⟨m,Y,hY,e⟩ := clear_span A d.basis (H) (integralCast p (b i)) (by
      rw [← action_span]
      exact (b i).property)
    refine ⟨m, ?_⟩
    have eq : Y = (p : O)^m • (b i : Four O) := by
      have h : integralCast p Y = integralCast p ((p : O)^m • (b i : Four O)) := by
        rw [e,map_smul,← IsScalarTower.algebraMap_smul K ((p : O)^m),map_pow,map_natCast]
      ext j k
      exact FaithfulSMul.algebraMap_injective O K (congrFun (congrFun h j) k)
    rwa [← eq]
  choose m hm using clear
  let M := Finset.univ.sup m
  refine ⟨M,fun X hX => ?_⟩
  let P := I.comap (((p : O)^M) • LinearMap.id)
  have hP : (⊤ : Submodule O S) ≤ P.comap S.subtype := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (p : O)^M • (b i : Four O) ∈ I
    have le : m i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have e : M = (M-m i)+m i := by omega
    rw [e,pow_add,mul_smul]
    exact I.smul_mem _ (hm i)
  exact hP (show (⟨X,hX⟩ : S) ∈ (⊤ : Submodule O S) from trivial)

end CarrierDimension

section AbsoluteCarrier
open Module LinearMap Submodule
attribute [local instance] absoluteGalois

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "F" => AlgebraicClosure ℚ_[p]
local notation "V" => Index → F
local notation "H" => principalFrame A d.basis
local notation "rho" => absoluteAction A d.basis (H)

/-- The algebra after scalar extension, read as a linear space of
endomorphisms in the original ordered coordinates. -/
def pairedAbsoluteAlgebra : Submodule F (Module.End F V) :=
  (Submodule.span F (Set.range (rho))).map
    (Matrix.toLin' : Four F ≃ₗ[F] Module.End F V).toLinearMap

theorem pairedAbsoluteAlgebra_dimension :
    carrierRank A d + finrank F (pairedAbsoluteAlgebra A d) = 16 := by
  let D := deepAlgebra (integralDual d.basis (action A)) (H)
  let f : Four ℚ_[p] →+* Four F := (algebraMap ℚ_[p] F).mapMatrix
  have eq : Submodule.span F (Set.range (rho)) =
      Submodule.span F (f '' (D.toSubmodule : Set (Four ℚ_[p]))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      have h : restrictAction A d.basis (H) g ∈ D.toSubmodule := by
        rw [action_span]
        exact Submodule.subset_span ⟨g,rfl⟩
      exact Submodule.subset_span ⟨_,h,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [action_span] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g,rfl⟩ := hx
        exact Submodule.subset_span ⟨g,rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [Algebra.smul_def, map_mul, show f (algebraMap ℚ_[p] (Four ℚ_[p]) c) =
          algebraMap F (Four F) (algebraMap ℚ_[p] F c) from by
            ext i j
            by_cases h : i = j <;> simp [f,Algebra.algebraMap_eq_smul_one,h],
          ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
  rw [pairedAbsoluteAlgebra, LinearEquiv.finrank_map_eq, eq]
  change carrierRank A d + finrank F (Submodule.span F
    ((algebraMap ℚ_[p] F).mapMatrix '' (D.toSubmodule : Set (Four ℚ_[p])))) = 16
  rw [matrix_span_extension_finrank D.toSubmodule]
  exact carrierRank_add_action_dimension A d

private theorem absolute_preserves (W : Submodule F V)
    (inv : ∀ g : H, ∀ x ∈ W, (rho) g *ᵥ x ∈ W) :
    pairedAbsoluteAlgebra A d ≤ preservingSpace W := by
  unfold pairedAbsoluteAlgebra
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  apply (mem_preservingSpace W _).mpr
  exact inv g

variable (B : LinearMap.BilinForm (AlgebraicClosure ℚ_[p]) (Index → AlgebraicClosure ℚ_[p]))

/-- A similitude identity for the actual principal action after scalar
extension, with its multiplier allowed to depend on the group element. -/
def pairedAbsoluteSimilitudes : Prop := ∀ g : H, ∃ c : F, ∀ x y : V,
  B ((rho) g *ᵥ x) ((rho) g *ᵥ y) = c * B x y

private theorem orthogonal_absolute_invariant (sim : pairedAbsoluteSimilitudes A d B)
    (U : Submodule F V)
    (inv : ∀ g : H, ∀ x ∈ U, (rho) g *ᵥ x ∈ U) :
    ∀ g : H, ∀ x ∈ B.orthogonal U, (rho) g *ᵥ x ∈ B.orthogonal U := by
  intro g x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
  intro y hy
  obtain ⟨c,hc⟩ := sim g
  have e : (rho) g *ᵥ ((rho) g⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  rw [← e, hc, hx _ (inv g⁻¹ y hy), mul_zero]

private theorem line_le_orthogonal (alt : B.IsAlt) (U : Submodule F V)
    (dim : finrank F U = 1) : U ≤ B.orthogonal U := by
  obtain ⟨u,hu,ne⟩ := U.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h,finrank_bot] at dim; omega)
  rw [eq_span_singleton_of_mem_of_finrank_eq_one dim hu ne]
  apply Submodule.span_le.mpr
  intro x hx
  have ex : x = u := Set.mem_singleton_iff.mp hx
  subst x
  change u ∈ B.orthogonal (F ∙ u)
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul,LinearMap.smul_apply,alt u,smul_zero]

private theorem paired_line_dimension (alt : B.IsAlt) (nd : B.Nondegenerate)
    (sim : pairedAbsoluteSimilitudes A d B) (U : Submodule F V) (dim : finrank F U = 1)
    (inv : ∀ g : H, ∀ x ∈ U, (rho) g *ᵥ x ∈ U) :
    finrank F (pairedAbsoluteAlgebra A d) ≤ 11 := by
  have vdim : finrank F V = 4 := by simp [Index]
  have edim : finrank F (B.orthogonal U) = 3 := by
    rw [LinearMap.BilinForm.finrank_orthogonal nd,vdim,dim]
  have h := preserving_flag_dimension U (B.orthogonal U)
    (line_le_orthogonal B alt U dim) (pairedAbsoluteAlgebra A d)
    (absolute_preserves A d U inv)
    (absolute_preserves A d _ (orthogonal_absolute_invariant A d B sim U inv))
  rw [vdim,dim,edim] at h
  omega

private theorem principal_absolute_invariant (zero : carrierRank A d ≠ 0) :
    ∃ U : Submodule F V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ g : H, ∀ x ∈ U, (rho) g *ᵥ x ∈ U := by
  have bad : ¬ uniformFrames A d.basis :=
    fun frames => zero ((carrierRank_spec A d).1.mpr frames)
  have none (a : Fin (Fintype.card Index * Fintype.card Index) → H) :
      (gram (restrictAction A d.basis (H) ∘ a)).det = 0 := by
    by_contra good
    exact bad (principal_frames_of_gram A d a (by simp) good)
  have noFrame : ¬ ∃ a : Fin (Fintype.card Index * Fintype.card Index) → H,
      (gram (restrictAction A d.basis (H) ∘ a)).det ≠ 0 := by
    rintro ⟨a,ha⟩
    exact ha (none a)
  exact (absolute_dichotomy (algebraMap ℚ_[p] F)
    (restrictAction A d.basis (H))).resolve_left noFrame

/-- Rank three is impossible for the paired action. All dimensions
here refer to the principal action algebra, even after base change. -/
theorem carrierRank_paired_ge_four (alt : B.IsAlt) (nd : B.Nondegenerate)
    (sim : pairedAbsoluteSimilitudes A d B) : carrierRank A d = 0 ∨ 4 ≤ carrierRank A d := by
  by_cases zero : carrierRank A d = 0
  · exact Or.inl zero
  right
  obtain ⟨U,bot,top,inv⟩ := principal_absolute_invariant A d zero
  have vd : finrank F V = 4 := by simp [Index]
  have up : finrank F U < 4 := by
    rw [← vd, ← finrank_top (R := F) (M := V)]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr top)
  have lo : 0 < finrank F U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr bot)
  have total := pairedAbsoluteAlgebra_dimension A d
  if h1 : finrank F U = 1 then
    have h := paired_line_dimension A d B alt nd sim U h1 inv
    omega
  else if h3 : finrank F U = 3 then
    have h := paired_line_dimension A d B alt nd sim (B.orthogonal U)
      (by rw [LinearMap.BilinForm.finrank_orthogonal nd,vd,h3])
      (orthogonal_absolute_invariant A d B sim U inv)
    omega
  else
    have h2 : finrank F U = 2 := by omega
    have h := preserving_flag_dimension U U le_rfl (pairedAbsoluteAlgebra A d)
      (absolute_preserves A d U inv) (absolute_preserves A d U inv)
    rw [vd,h2] at h
    omega

/-- At codimension four the action space is the full stabilizer of a
Lagrangian plane. A nondegenerate invariant plane would impose both
off-diagonal blocks, and a radical line would impose an invariant flag. -/
theorem carrierRank_four_lagrangian (alt : B.IsAlt) (nd : B.Nondegenerate)
    (sim : pairedAbsoluteSimilitudes A d B) (rk : carrierRank A d = 4) :
    ∃ U : Submodule F V, finrank F U = 2 ∧ B.orthogonal U = U ∧
      pairedAbsoluteAlgebra A d = preservingSpace U := by
  obtain ⟨U,bot,top,inv⟩ := principal_absolute_invariant A d (by omega)
  have vd : finrank F V = 4 := by simp [Index]
  have up : finrank F U < 4 := by
    rw [← vd, ← finrank_top (R := F) (M := V)]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr top)
  have lo : 0 < finrank F U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr bot)
  have tot := pairedAbsoluteAlgebra_dimension A d
  have hU := absolute_preserves A d U inv
  have invO := orthogonal_absolute_invariant A d B sim U inv
  have hO := absolute_preserves A d _ invO
  have dim : finrank F U = 2 := by
    by_contra ne
    rcases (show finrank F U = 1 ∨ finrank F U = 3 by omega) with h | h
    · have e := paired_line_dimension A d B alt nd sim U h inv
      omega
    · have e := paired_line_dimension A d B alt nd sim (B.orthogonal U)
        (by rw [LinearMap.BilinForm.finrank_orthogonal nd,vd,h]) invO
      omega
  have dimO : finrank F (B.orthogonal U) = 2 := by
    rw [LinearMap.BilinForm.finrank_orthogonal nd,vd,dim]
  have lag : B.orthogonal U = U := by
    by_contra ne
    let R := U ⊓ B.orthogonal U
    have hRU : R < U := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro e
      have le : U ≤ B.orthogonal U := e.symm.le.trans (show R ≤ B.orthogonal U from inf_le_right)
      exact ne (Submodule.eq_of_le_of_finrank_le le (dimO.trans dim.symm).le).symm
    have upR := Submodule.finrank_lt_finrank_of_lt hRU
    by_cases zero : R = ⊥
    · have cU := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint alt.isRefl).mpr
        (disjoint_iff.mpr zero)
      have e := preserving_complement_dimension U (B.orthogonal U) cU
        (pairedAbsoluteAlgebra A d) hU hO
      rw [vd,dim,dimO] at e
      omega
    · have pos : 0 < finrank F R :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr zero)
      have e := paired_line_dimension A d B alt nd sim R (by omega)
        (fun g x hx => ⟨inv g x hx.1, invO g x hx.2⟩)
      omega
  refine ⟨U,dim,lag,Submodule.eq_of_le_of_finrank_le hU ?_⟩
  have e := preserving_flag_dimension U U le_rfl (preservingSpace U) le_rfl le_rfl
  rw [vd,dim] at e
  omega

/-- A nondegenerate skew matrix over the original coefficient field
gives the alternating form used in the absolute calculation. -/
theorem pairedAbsolute_of_rational_matrix (J : Four ℚ_[p])
    (nd : J.det ≠ 0) (alt : Jᵀ = -J)
    (law : ∀ g : H, ∃ c : ℚ_[p], (restrictAction A d.basis (H) g)ᵀ * J *
      restrictAction A d.basis (H) g = c • J) :
    ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ B.Nondegenerate ∧
      pairedAbsoluteSimilitudes A d B := by
  let f := algebraMap ℚ_[p] F
  let JF := J.map f
  have altF : JFᵀ = -JF := by
    have h := congrArg (fun M : Four ℚ_[p] => M.map f) alt
    rwa [Matrix.transpose_map,Matrix.map_neg f (map_neg f)] at h
  have ndF : JF.det ≠ 0 := by
    rw [show JF.det = f J.det from (RingHom.map_det f J).symm]
    exact (map_ne_zero_iff f f.injective).mpr nd
  refine ⟨JF.toBilin', ?_, (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero).mpr ndF, ?_⟩
  · intro x
    have e : JFᵀ.toBilin' x x = JF.toBilin' x x := by
      rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_transpose_mulVec]
    rw [altF, map_neg, LinearMap.neg_apply,LinearMap.neg_apply] at e
    have h := eq_neg_iff_add_eq_zero.mp e.symm
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · intro g
    obtain ⟨c,hc⟩ := law g
    have h := congrArg (fun M : Four ℚ_[p] => M.map f) hc
    have hg : ((rho) g)ᵀ * JF * (rho) g = f c • JF := by
      change ((restrictAction A d.basis (H) g).map f)ᵀ * JF *
        (restrictAction A d.basis (H) g).map f = _
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
      have es : (c • J).map f = f c • JF := by
        ext i j
        exact map_mul f c (J i j)
      exact h.trans es
    refine ⟨f c,fun x y => ?_⟩
    have e := Matrix.toBilin'_comp JF ((rho) g) ((rho) g)
    rw [hg,map_smul] at e
    exact congrArg (fun B : LinearMap.BilinForm F V => B x y) e

end AbsoluteCarrier

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

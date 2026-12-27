/- Ravel Project, various models
Restrict framed translation calculations to invariant open refinements. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationCommutator

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section

/-- Combine global sections to prescribe their fibre readings at finitely many
pairwise comaximal points of an affine chart. -/
theorem exists_section_with_fibreValues
    {R M J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype J]
    (I : J → Ideal R) (coprime : Pairwise (fun i j => IsCoprime (I i) (I j)))
    (N : J → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (read : ∀ i, M →ₗ[R] N i)
    (annihilated : ∀ i r, r ∈ I i → ∀ v : N i, r • v = 0) (v : J → M) :
    ∃ s : M, ∀ i, read i s = read i (v i) := by
  classical
  choose c hc using fun i => Ideal.pi_quotient_surjective coprime
    (fun j => if j = i then (1 : R ⧸ I j) else 0)
  refine ⟨∑ i, c i • v i, fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul]
    have h : c j - 1 ∈ I j := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, hc j j, if_pos rfl, sub_self])
    have e := annihilated j (c j - 1) h (read j (v j))
    rwa [sub_smul, one_smul, sub_eq_zero] at e
  · intro i _ hij
    rw [map_smul]
    apply annihilated
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hc i j, if_neg hij.symm])
  · simp

namespace LineBundleFrames

variable {X : Scheme} {I J : Type} {U : I → X.Opens}

def Cocycle.reindex (C : Cocycle U) (j : J → I) : Cocycle (U ∘ j) where
  transition a b := C.transition (j a) (j b)
  cocycle a b c := C.cocycle (j a) (j b) (j c)

def FrameIso.reindex {C D : Cocycle U} (f : FrameIso C D) (j : J → I) :
    FrameIso (C.reindex j) (D.reindex j) where
  unit i := f.unit (j i)
  overlap i k := f.overlap (j i) (j k)

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {V : I → (baseExt A).Opens} {K : AddSubgroup (Points A)}
variable {L : Cocycle V} {stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i}

def TranslationLift.reindex (j : J → I) {x : K} (f : TranslationLift L x stable) :
    TranslationLift (L.reindex j) x (fun t i => stable t (j i)) :=
  FrameIso.reindex f j

theorem commutatorScalar_reindex (j : J → I) (cover : ⊤ ≤ iSup V)
    (cover' : ⊤ ≤ iSup (V ∘ j)) {x y : K}
    (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover' (TranslationLift.reindex j f) (TranslationLift.reindex j g) =
      commutatorScalar cover f g :=
  (translation_commutator_scalar cover' (TranslationLift.reindex j f)
    (TranslationLift.reindex j g)).unique
      (commutatorScalar_spec cover' _ _) (fun i => commutatorScalar_spec cover f g (j i))

/-- Restrict to a smaller invariant open in each chart. -/
def TranslationLift.refine {W : I → (baseExt A).Opens} (h : ∀ i, W i ≤ V i)
    {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    {x : K} (f : TranslationLift L x stable) :
    TranslationLift (L.pull (𝟙 (baseExt A)) h) x stable' :=
  f.pullback h (by rw [Category.id_comp, Category.comp_id])

theorem commutatorScalar_refine (cover : ⊤ ≤ iSup V)
    {W : I → (baseExt A).Opens} (cover' : ⊤ ≤ iSup W) (h : ∀ i, W i ≤ V i)
    {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover' (TranslationLift.refine h (stable' := stable') f)
      (TranslationLift.refine h (stable' := stable') g) = commutatorScalar cover f g := by
  unfold TranslationLift.refine
  have e : (𝟙 (baseExt A)) ≫ projection A = projection A ≫ (𝟙 (Spec (.of Closure))) := by simp
  rw [commutatorScalar_pullback (F := 𝟙 (baseExt A)) cover cover' h e, Scheme.Hom.id_appTop]
  rfl

/-- Two framed descriptions of the same bundle give the same scalar when
their pulled-back frames are isomorphic on an invariant common refinement. -/
theorem commutatorScalar_commonRefinement {S : Type}
    {V' : J → (baseExt A).Opens} {L' : Cocycle V'}
    {stable₁ : ∀ (t : K) i, V' i ≤ (translateG A t) ⁻¹ᵁ V' i}
    (cover : ⊤ ≤ iSup V) (cover₁ : ⊤ ≤ iSup V')
    {W : S → (baseExt A).Opens} (cover₂ : ⊤ ≤ iSup W)
    (stable₂ : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i)
    (i : S → I) (j : S → J) (h : ∀ k, W k ≤ V (i k)) (h' : ∀ k, W k ≤ V' (j k))
    (iso : FrameIso ((L.reindex i).pull (𝟙 (baseExt A)) h)
      ((L'.reindex j).pull (𝟙 (baseExt A)) h'))
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable)
    (f' : TranslationLift L' x stable₁) (g' : TranslationLift L' y stable₁) :
    commutatorScalar cover f g = commutatorScalar cover₁ f' g' := by
  have s : ⊤ ≤ iSup (V ∘ i) := cover₂.trans (iSup_mono h)
  have t : ⊤ ≤ iSup (V' ∘ j) := cover₂.trans (iSup_mono h')
  let r₁ := TranslationLift.refine h (stable' := stable₂) (TranslationLift.reindex i f)
  let r₂ := TranslationLift.refine h (stable' := stable₂) (TranslationLift.reindex i g)
  let s₁ := TranslationLift.refine h' (stable' := stable₂) (TranslationLift.reindex j f')
  let s₂ := TranslationLift.refine h' (stable' := stable₂) (TranslationLift.reindex j g')
  calc
    _ = commutatorScalar cover₂ r₁ r₂ :=
      ((commutatorScalar_refine s cover₂ h _ _).trans (commutatorScalar_reindex i cover s f g)).symm
    _ = commutatorScalar cover₂ (r₁.changeFrames iso) (r₂.changeFrames iso) :=
      (commutatorScalar_changeFrames cover₂ iso r₁ r₂).symm
    _ = commutatorScalar cover₂ s₁ s₂ := commutatorScalar_lift_independent cover₂ _ _ _ _
    _ = _ := (commutatorScalar_refine t cover₂ h' _ _).trans
      (commutatorScalar_reindex j cover₁ t f' g')

/-- Multiply the transition units of two framed line bundles. -/
def Cocycle.tensor (C D : Cocycle U) : Cocycle U where
  transition i j := C.transition i j * D.transition i j
  cocycle i j k := by
    simp only [map_mul]
    calc
      _ = (restrict _ (C.transition i j) * restrict _ (C.transition j k)) *
          (restrict _ (D.transition i j) * restrict _ (D.transition j k)) := by ac_rfl
      _ = _ := by rw [C.cocycle, D.cocycle]

/-- Tensor the two lifts over the same translation. -/
def TranslationLift.tensor {L' : Cocycle V} {x : K} (f : TranslationLift L x stable)
    (g : TranslationLift L' x stable) : TranslationLift (L.tensor L') x stable where
  unit i := f.unit i * g.unit i
  overlap i j := by
    simp only [map_mul, Cocycle.tensor, Cocycle.pull]
    have hf := f.overlap i j
    have hg := g.overlap i j
    simp only [Cocycle.pull] at hf hg
    calc
      _ = (restrict inf_le_left (f.unit i) * L.transition i j) *
          (restrict inf_le_left (g.unit i) * L'.transition i j) := by ac_rfl
      _ = _ := by rw [hf, hg]; ac_rfl

theorem commutatorScalar_tensor (cover : ⊤ ≤ iSup V)
    {L' : Cocycle V} {x y : K}
    (f : TranslationLift L x stable) (g : TranslationLift L y stable)
    (f' : TranslationLift L' x stable) (g' : TranslationLift L' y stable) :
    commutatorScalar cover (TranslationLift.tensor f f') (TranslationLift.tensor g g') =
      commutatorScalar cover f g * commutatorScalar cover f' g' := by
  apply (translation_commutator_scalar cover (TranslationLift.tensor f f')
    (TranslationLift.tensor g g')).unique (commutatorScalar_spec cover _ _)
  intro i
  rw [map_mul, commutatorScalar_spec cover f g i, commutatorScalar_spec cover f' g' i,
    ← mul_div_mul_comm]
  congr 1 <;> simp only [TranslationLift.comp, TranslationLift.tensor, map_mul] <;> ac_rfl

/-- Divisibility among liftable translations kills the commutator with a point
killed by the same integer. -/
theorem commutatorScalar_of_divisible_right (cover : ⊤ ≤ iSup V)
    {m : ℕ} {x y z : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable)
    (h : TranslationLift L z stable) (hx : m • x = 0) (hy : m • z = y) :
    commutatorScalar cover f g = 1 := by
  let a : liftableTranslations (L := L) (stable := stable) := ⟨x, ⟨f⟩⟩
  let b : liftableTranslations (L := L) (stable := stable) := ⟨y, ⟨g⟩⟩
  let c : liftableTranslations (L := L) (stable := stable) := ⟨z, ⟨h⟩⟩
  have hz : m • c = b := Subtype.ext hy
  have left : (liftablePairing cover a b).toMul = commutatorScalar cover f g :=
    commutatorScalar_lift_independent cover _ f _ g
  have right : (liftablePairing cover a c).toMul = commutatorScalar cover f h :=
    commutatorScalar_lift_independent cover _ f _ h
  calc
    _ = (liftablePairing cover a b).toMul := left.symm
    _ = ((m • liftablePairing cover a c).toMul) := by rw [← hz, map_nsmul]
    _ = commutatorScalar cover f h ^ m := congrArg (· ^ m) right
    _ = 1 := commutatorScalar_pow_eq_one cover f h hx

/-- The multiplication comparison is unchanged by a discrepancy bundle whose
second translation lifts through division on a group also carrying the first lift. -/
theorem commutatorScalar_division_of_discrepancy (cover : ⊤ ≤ iSup V)
    {W : I → (baseExt A).Opens} {upper D : Cocycle W} (m : ℕ)
    (cover' : ⊤ ≤ iSup W) {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    (hm : ∀ i, W i ≤ (affineMap A m 0) ⁻¹ᵁ V i)
    (iso : FrameIso (L.pull (affineMap A m 0) hm) ((upper.pow m).tensor D))
    {x y z : K} (lowerX : TranslationLift L (m • x) stable)
    (lowerY : TranslationLift L (m • y) stable)
    (upperX : TranslationLift upper x stable') (upperY : TranslationLift upper y stable')
    (dx : TranslationLift D x stable') (dy : TranslationLift D y stable')
    (dz : TranslationLift D z stable') {k : ℕ} (hx : k • x = 0) (hy : k • z = y) :
    commutatorScalar cover' upperX upperY ^ m = commutatorScalar cover lowerX lowerY := by
  let f := lowerX.pullback (stable' := stable') hm (x' := x) (translate_multiplication A m x)
  let g := lowerY.pullback (stable' := stable') hm (x' := y) (translate_multiplication A m y)
  have e := commutatorScalar_tensor cover' (upperX.tensorPower m) (upperY.tensorPower m) dx dy
  rw [commutatorScalar_tensorPower, commutatorScalar_of_divisible_right cover' dx dy dz hx hy,
    mul_one] at e
  calc
    _ = commutatorScalar cover' (TranslationLift.tensor (upperX.tensorPower m) dx)
        (TranslationLift.tensor (upperY.tensorPower m) dy) := e.symm
    _ = commutatorScalar cover' (f.changeFrames iso) (g.changeFrames iso) :=
      commutatorScalar_lift_independent cover' _ _ _ _
    _ = commutatorScalar cover' f g := commutatorScalar_changeFrames cover' iso f g
    _ = _ := commutatorScalar_multiplication cover m cover' hm lowerX lowerY

/-- The tensor discrepancy calculation is also the transition on the actual
roots of unity, after reading the scalar in the closure. -/
theorem commutatorRoot_division_of_discrepancy (cover : ⊤ ≤ iSup V)
    {W : I → (baseExt A).Opens} {upper D : Cocycle W} (m : ℕ)
    (cover' : ⊤ ≤ iSup W) {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    (hm : ∀ i, W i ≤ (affineMap A m 0) ⁻¹ᵁ V i)
    (iso : FrameIso (L.pull (affineMap A m 0) hm) ((upper.pow m).tensor D))
    {x y z : K} (lowerX : TranslationLift L (m • x) stable)
    (lowerY : TranslationLift L (m • y) stable)
    (upperX : TranslationLift upper x stable') (upperY : TranslationLift upper y stable')
    (dx : TranslationLift D x stable') (dy : TranslationLift D y stable')
    (dz : TranslationLift D z stable') {k l : ℕ} (hx : k • x = 0) (hy : k • z = y)
    (hl : l • (m • x) = 0) :
    (commutatorRoot cover' upperX upperY hx).val ^ m =
      (commutatorRoot cover lowerX lowerY hl).val := by
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  change read (commutatorScalar cover' upperX upperY) ^ m =
    read (commutatorScalar cover lowerX lowerY)
  rw [← map_pow, commutatorScalar_division_of_discrepancy cover m cover' hm iso
    lowerX lowerY upperX upperY dx dy dz hx hy]

section FiniteOrbit

variable (K) [Fintype K]

/-- The invariant open inside a given open consists of the orbits contained in it. -/
def invariantCore (U : (baseExt A).Opens) : (baseExt A).Opens :=
  Finset.univ.inf fun t : K => (translateG A t) ⁻¹ᵁ U

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem mem_invariantCore (U : (baseExt A).Opens) (z : baseExt A) :
    z ∈ invariantCore K U ↔ ∀ t : K, translateG A t z ∈ U := by
  classical
  have h (s : Finset K) : z ∈ (s.inf fun t : K => (translateG A t) ⁻¹ᵁ U) ↔
      ∀ t ∈ s, translateG A t z ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.inf_insert]
      change (translateG A a z ∈ U ∧ z ∈ (s.inf fun t : K => (translateG A t) ⁻¹ᵁ U)) ↔ _
      rw [ih, Finset.forall_mem_insert]
  simpa only [invariantCore, Finset.mem_univ, true_implies] using h Finset.univ

theorem invariantCore_le (U : (baseExt A).Opens) : invariantCore K U ≤ U := by
  intro z hz
  have h := (mem_invariantCore K U z).mp hz 0
  change translateG A (0 : Points A) z ∈ U at h
  rw [translate_zero] at h
  exact h

theorem invariantCore_stable (U : (baseExt A).Opens) (t : K) :
    invariantCore K U ≤ (translateG A t) ⁻¹ᵁ invariantCore K U := by
  intro z hz
  change translateG A t z ∈ invariantCore K U
  apply (mem_invariantCore K U _).mpr
  intro s
  have h := (mem_invariantCore K U z).mp hz (t + s)
  change translateG A ((t : Points A) + s) z ∈ U at h
  rw [← translate_add, Scheme.Hom.comp_apply] at h
  exact h

theorem invariantCore_galois (U : (baseExt A).Opens) (σ : Galois)
    (closed : ∀ t : K, action A σ (t : Points A) ∈ K)
    (h : U ≤ (baseExtOnSpec A σ) ⁻¹ᵁ U) :
    invariantCore K U ≤ (baseExtOnSpec A σ) ⁻¹ᵁ invariantCore K U := by
  intro z hz
  apply (mem_invariantCore K U _).mpr
  intro t
  have eq := translate_baseExtOnSpec A σ t
  have pointEq := congrArg (fun f : baseExt A ⟶ baseExt A => f z) eq
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at pointEq
  rw [pointEq]
  apply h
  exact (mem_invariantCore K U z).mp hz ⟨action A σ t, closed t⟩

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem invariantCore_cover (orbit : ∀ z : baseExt A, ∃ i, ∀ t : K, translateG A t z ∈ V i) :
    ⊤ ≤ iSup (fun i => invariantCore K (V i)) := by
  intro z _
  obtain ⟨i, hi⟩ := orbit z
  exact Opens.mem_iSup.mpr ⟨i, (mem_invariantCore K (V i) z).mpr hi⟩

end FiniteOrbit

/-- Every orbit of the finite level torsion lies in one invariant affine chart
obtained from multiplication at that level. -/
theorem exists_affine_torsionOrbit {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (z : baseExt A) :
    ∃ U : (baseExt A).Opens, IsAffineOpen U ∧
      z ∈ U ∧ ∀ x : Points A, p ^ n • x = 0 → translateG A x z ∈ U := by
  obtain ⟨U, affine, hz, stable⟩ := stable_chart A d n z
  refine ⟨U, affine, hz, fun x hx => ?_⟩
  change z ∈ (translateG A x) ⁻¹ᵁ U
  rw [stable x hx]
  exact hz

section RationalFrames

open Opposite CategoryTheory.Limits

private def pullAcrossUnit {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens} {W : X.Opens}
    (h : W ≤ f ⁻¹ᵁ U) : Γ(Y, U)ˣ →* Γ(X, W)ˣ :=
  Units.map (f.appLE U W h).hom.toMonoidHom

private theorem pullAcrossUnit_restrict {X Y : Scheme} (f : X ⟶ Y)
    {U U' : Y.Opens} {W W' : X.Opens} (hu : U' ≤ U) (hw : W' ≤ W)
    (h : W ≤ f ⁻¹ᵁ U) (h' : W' ≤ f ⁻¹ᵁ U') (u : Γ(Y, U)ˣ) :
    restrict hw (pullAcrossUnit f h u) = pullAcrossUnit f h' (restrict hu u) := by
  apply Units.ext
  change (f.appLE U W h ≫ X.presheaf.map (homOfLE hw).op) u.val =
    (Y.presheaf.map (homOfLE hu).op ≫ f.appLE U' W' h') u.val
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Pull local frames across a map of schemes onto opens in its source. -/
def Cocycle.pullAcross {X Y : Scheme} {U : I → Y.Opens} {W : I → X.Opens}
    (C : Cocycle U) (f : X ⟶ Y) (h : ∀ i, W i ≤ f ⁻¹ᵁ U i) : Cocycle W where
  transition i j := pullAcrossUnit f
    (show W i ⊓ W j ≤ f ⁻¹ᵁ (U i ⊓ U j) from fun _ hx => ⟨h i hx.1, h j hx.2⟩)
    (C.transition i j)
  cocycle i j k := by
    let e : W i ⊓ W j ⊓ W k ≤ f ⁻¹ᵁ (U i ⊓ U j ⊓ U k) :=
      fun _ hx => ⟨⟨h i hx.1.1, h j hx.1.2⟩, h k hx.2⟩
    rw [pullAcrossUnit_restrict f (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) _ _ e,
      pullAcrossUnit_restrict f
        (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right) _ _ e,
      pullAcrossUnit_restrict f
        (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right) _ _ e, ← map_mul, C.cocycle]

private theorem pullAcrossUnit_comp {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hf : W ≤ f ⁻¹ᵁ V) (hg : V ≤ g ⁻¹ᵁ U) (h : W ≤ (f ≫ g) ⁻¹ᵁ U)
    (u : Γ(Z, U)ˣ) :
    pullAcrossUnit f hf (pullAcrossUnit g hg u) = pullAcrossUnit (f ≫ g) h u := by
  apply Units.ext
  change (g.appLE U V hg ≫ f.appLE V W hf) u.val = (f ≫ g).appLE U W h u.val
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem pullAcrossUnit_congr {X Y : Scheme} {f g : X ⟶ Y}
    (e : f = g) {U : Y.Opens} {W : X.Opens} (hf : W ≤ f ⁻¹ᵁ U)
    (hg : W ≤ g ⁻¹ᵁ U) (u : Γ(Y, U)ˣ) :
    pullAcrossUnit f hf u = pullAcrossUnit g hg u := by subst g; rfl

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
/-- Frames pulled back from the rational variety descend through the Galois base map. -/
theorem Cocycle.rationalDescent {U : I → A.left.Opens} (C : Cocycle U)
    {W W' : I → (baseExt A).Opens}
    (h : ∀ i, W i ≤ (forgetBase A) ⁻¹ᵁ U i) (h' : ∀ i, W' i ≤ (forgetBase A) ⁻¹ᵁ U i)
    (σ : Galois) (hσ : ∀ i, W' i ≤ (baseExtOnSpec A σ) ⁻¹ᵁ W i) :
    (C.pullAcross (forgetBase A) h).pull (baseExtOnSpec A σ) hσ =
      C.pullAcross (forgetBase A) h' := by
  unfold Cocycle.pull Cocycle.pullAcross
  congr 1
  funext i j
  let e : baseExtOnSpec A σ ≫ forgetBase A = forgetBase A := pullback.lift_fst _ _ _
  let hcomp : W' i ⊓ W' j ≤ (baseExtOnSpec A σ ≫ forgetBase A) ⁻¹ᵁ (U i ⊓ U j) :=
    fun _ hx => ⟨h i (hσ i hx.1), h j (hσ j hx.2)⟩
  exact (pullAcrossUnit_comp (baseExtOnSpec A σ) (forgetBase A) _ _ hcomp _).trans
    (pullAcrossUnit_congr e hcomp _ _)

end RationalFrames

/-- The identity framed isomorphism along equality of the transition units. -/
def FrameIso.ofEq {C D : Cocycle U} (e : C = D) : FrameIso C D where
  unit _ := 1
  overlap i j := by rw [map_one, map_one, one_mul, one_mul, e]

section GaloisDescent

variable {U₀ : I → A.left.Opens} (C : Cocycle U₀)
variable {W : I → (baseExt A).Opens} (cover : ⊤ ≤ iSup V) (cover' : ⊤ ≤ iSup W)
variable (h : ∀ i, V i ≤ (forgetBase A) ⁻¹ᵁ U₀ i)
variable (h' : ∀ i, W i ≤ (forgetBase A) ⁻¹ᵁ U₀ i)
variable (σ : Galois) (hσ : ∀ i, W i ≤ (baseExtOnSpec A σ) ⁻¹ᵁ V i)
variable (closed : ∀ x : K, action A σ (x : Points A) ∈ K)
variable {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
include hσ

/-- Compare any two lifts on the rationally descended bundle. -/
theorem commutatorScalar_rationalDescent {x y : K}
    (f : TranslationLift (C.pullAcross (forgetBase A) h) x stable)
    (g : TranslationLift (C.pullAcross (forgetBase A) h) y stable)
    (f' : TranslationLift (C.pullAcross (forgetBase A) h') ⟨action A σ x, closed x⟩ stable')
    (g' : TranslationLift (C.pullAcross (forgetBase A) h') ⟨action A σ y, closed y⟩ stable') :
    commutatorScalar cover' f' g' =
      Units.map (closureOnSpec σ).appTop.hom.toMonoidHom (commutatorScalar cover f g) := by
  let iso := FrameIso.ofEq (C.rationalDescent h h' σ hσ)
  let fx := f.pullback (stable' := stable') hσ (x' := ⟨action A σ x, closed x⟩)
    (translate_baseExtOnSpec A σ x)
  let gy := g.pullback (stable' := stable') hσ (x' := ⟨action A σ y, closed y⟩)
    (translate_baseExtOnSpec A σ y)
  calc
    _ = commutatorScalar cover' (fx.changeFrames iso) (gy.changeFrames iso) :=
      commutatorScalar_lift_independent cover' _ _ _ _
    _ = commutatorScalar cover' fx gy := commutatorScalar_changeFrames cover' iso fx gy
    _ = _ := commutatorScalar_galois cover σ cover' hσ closed f g

theorem commutatorRoot_rationalDescent {m : ℕ} {x y : K}
    (f : TranslationLift (C.pullAcross (forgetBase A) h) x stable)
    (g : TranslationLift (C.pullAcross (forgetBase A) h) y stable)
    (f' : TranslationLift (C.pullAcross (forgetBase A) h') ⟨action A σ x, closed x⟩ stable')
    (g' : TranslationLift (C.pullAcross (forgetBase A) h') ⟨action A σ y, closed y⟩ stable')
    (killed : m • x = 0) (killed' : m • (⟨action A σ x, closed x⟩ : K) = 0) :
    (commutatorRoot cover' f' g' killed').val =
      Units.map σ.toRingEquiv.toMonoidHom (commutatorRoot cover f g killed).val := by
  let c := commutatorScalar cover f g
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  change read (commutatorScalar cover' f' g') = Units.map σ.toRingEquiv.toMonoidHom (read c)
  rw [commutatorScalar_rationalDescent C cover cover' h h' σ hσ closed f g f' g']
  apply Units.ext
  change ((closureOnSpec σ).appTop ≫ (Scheme.ΓSpecIso (.of Closure)).hom) c.val =
    ((Scheme.ΓSpecIso (.of Closure)).hom ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom) c.val
  exact congrArg (fun q : Γ(Spec (.of Closure), ⊤) ⟶ CommRingCat.of Closure => q c.val)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ.toRingEquiv.toRingHom))

end GaloisDescent

/-- A trivial commutator root makes the two translation lifts commute in every frame. -/
theorem commute_of_commutatorRoot_eq_one (cover : ⊤ ≤ iSup V)
    {m : ℕ} {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable)
    (killed : m • x = 0) (trivial : commutatorRoot cover f g killed = 1) (i : I) :
    (TranslationLift.comp f g).unit i = (TranslationLift.comp g f).unit i := by
  let e := (Scheme.ΓSpecIso (.of Closure)).commRingCatIsoToRingEquiv
  let read := Units.map e.toRingHom.toMonoidHom
  have h : read (commutatorScalar cover f g) = 1 := congrArg Subtype.val trivial
  have hi : Function.Injective read := Units.map_injective e.injective
  have hc : commutatorScalar cover f g = 1 := hi (h.trans (map_one read).symm)
  have spec := commutatorScalar_spec cover f g i
  rw [hc, map_one] at spec
  exact div_eq_one.mp spec.symm

/-- A fibre-character calculation that puts a p-torsion point in the
degree-killed subgroup forces it to vanish at a prime away from that degree. -/
theorem eq_zero_of_coprime_killed {p degree : ℕ} (coprime : p.Coprime degree)
    (x : Points A) (hp : p • x = 0) (hd : degree • x = 0) : x = 0 := by
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← coprime.gcd_eq_one]
  exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hd)

section TranslationDifference

private theorem Cocycle.ext_transition {C D : Cocycle U}
    (e : ∀ i j, C.transition i j = D.transition i j) : C = D := by
  cases C
  cases D
  congr 1
  exact funext fun i => funext (e i)

def Cocycle.dual (C : Cocycle U) : Cocycle U where
  transition i j := (C.transition i j)⁻¹
  cocycle i j k := by simp only [map_inv, ← mul_inv, C.cocycle]

/-- The translated bundle tensored with the dual of the original bundle. -/
def Cocycle.translationDifference (L : Cocycle V)
    (stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i) (x : K) : Cocycle V :=
  (L.pull (translateG A x) (stable x)).tensor L.dual

/-- The difference for a sum is the tensor product of the first difference
and the pullback of the second difference along the first translation. -/
theorem Cocycle.translationDifference_add (x y : K) :
    L.translationDifference stable (x + y) =
      (L.translationDifference stable x).tensor
        ((L.translationDifference stable y).pull (translateG A x) (stable x)) := by
  apply Cocycle.ext_transition
  intro i j
  let ht (t : K) : V i ⊓ V j ≤ (translateG A t) ⁻¹ᵁ (V i ⊓ V j) :=
    fun _ h => ⟨stable t i h.1, stable t j h.2⟩
  let T (t : K) := pullUnit (translateG A t) (ht t)
  let c := L.transition i j
  have comp : T x (T y c) = T (x + y) c := by
    let f : baseExt A ⟶ baseExt A := translateG A x
    let g : baseExt A ⟶ baseExt A := translateG A y
    let t : baseExt A ⟶ baseExt A := translateG A (x + y : K)
    have e : f ≫ g = t := translate_add A x y
    let W := V i ⊓ V j
    let h : W ≤ (f ≫ g) ⁻¹ᵁ W := e.symm ▸ ht (x + y)
    change pullAcrossUnit f (ht x) (pullAcrossUnit g (ht y) c) = pullAcrossUnit t (ht (x + y)) c
    calc
      _ = pullAcrossUnit (f ≫ g) h c := pullAcrossUnit_comp f g (ht x) (ht y) h c
      _ = _ := pullAcrossUnit_congr e h (ht (x + y)) c
  change T (x + y) c * c⁻¹ = (T x c * c⁻¹) * T x (T y c * c⁻¹)
  rw [map_mul, map_inv, comp]
  calc
    _ = (T x c * (T x c)⁻¹) * (T (x + y) c * c⁻¹) := by rw [mul_inv_cancel, one_mul]
    _ = (T x c * T (x + y) c) * ((T x c)⁻¹ * c⁻¹) := mul_mul_mul_comm _ _ _ _
    _ = (T x c * T (x + y) c) * (c⁻¹ * (T x c)⁻¹) := by rw [mul_comm (T x c)⁻¹ c⁻¹]
    _ = _ := (mul_mul_mul_comm _ _ _ _).symm

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
/-- Taking powers commutes with forming the translation difference. -/
theorem Cocycle.translationDifference_pow (x : K) (m : ℕ) :
    (L.pow m).translationDifference stable x = (L.translationDifference stable x).pow m := by
  apply Cocycle.ext_transition
  intro i j
  simp only [Cocycle.translationDifference, Cocycle.tensor, Cocycle.dual, Cocycle.pow,
    Cocycle.pull, map_pow, mul_pow, inv_pow]

/-- Tensor two isomorphisms between framed bundles on the same cover. -/
def FrameIso.tensor {C D E F : Cocycle U} (a : FrameIso C D) (b : FrameIso E F) :
    FrameIso (C.tensor E) (D.tensor F) where
  unit i := a.unit i * b.unit i
  overlap i j := by
    simp only [Cocycle.tensor, map_mul]
    rw [mul_mul_mul_comm, a.overlap, b.overlap, ← mul_mul_mul_comm]

private theorem Cocycle.translationDifference_zero :
    L.translationDifference stable (0 : K) = L.pow 0 := by
  apply Cocycle.ext_transition
  intro i j
  let W := V i ⊓ V j
  let t := translateG A (↑(0 : K) : Points A)
  let h : W ≤ t ⁻¹ᵁ W := fun _ hz => ⟨stable 0 i hz.1, stable 0 j hz.2⟩
  have e : t = 𝟙 (baseExt A) := translate_zero A
  have id : pullAcrossUnit (𝟙 (baseExt A)) (W := W) (U := W) le_rfl (L.transition i j) =
      L.transition i j := by
    apply Units.ext
    change ((𝟙 (baseExt A) : baseExt A ⟶ baseExt A).appLE W W le_rfl)
      (L.transition i j).val = (L.transition i j).val
    have he := (Scheme.Hom.app_eq_appLE (𝟙 (baseExt A)) (U := W)).symm.trans
      (Scheme.Hom.id_app W)
    exact congrArg (fun q : Γ(baseExt A, W) ⟶ Γ(baseExt A, W) => q (L.transition i j).val) he
  change pullAcrossUnit t h (L.transition i j) * (L.transition i j)⁻¹ =
    L.transition i j ^ 0
  rw [pullAcrossUnit_congr e h le_rfl, id, mul_inv_cancel, pow_zero]

private theorem Cocycle.tensor_pow_succ (C : Cocycle U) (n : ℕ) :
    (C.pow n).tensor C = C.pow (n + 1) :=
  ext_transition fun _ _ => (pow_succ _ _).symm

/-- Once the translation difference is invariant, its pullback factors telescope
to the corresponding tensor power along the multiples of a point. -/
def Cocycle.translationDifference_multiples (L : Cocycle V) (x : K)
    (invariant : ∀ y : K, FrameIso
      ((L.translationDifference stable x).pull (translateG A y) (stable y))
      (L.translationDifference stable x)) :
    ∀ n : ℕ, FrameIso (L.translationDifference stable (n • x))
      ((L.translationDifference stable x).pow n)
  | 0 => FrameIso.ofEq (by
    have e := L.translationDifference_zero (stable := stable)
    apply Cocycle.ext_transition
    intro i j
    rw [show (0 : ℕ) • x = 0 from zero_nsmul x, e]
    simp only [Cocycle.pow, pow_zero])
  | n + 1 =>
    let add := FrameIso.ofEq ((congrArg (L.translationDifference stable)
      (succ_nsmul x n)).trans (L.translationDifference_add (stable := stable) (n • x) x))
    let norm := FrameIso.tensor (L.translationDifference_multiples x invariant n)
      (invariant (n • x))
    FrameIso.comp (FrameIso.comp add norm)
      (FrameIso.ofEq (Cocycle.tensor_pow_succ (L.translationDifference stable x) n))

/-- A torsion translation lifts to the corresponding power of the bundle
when its translation difference is invariant. -/
def TranslationLift.of_invariant_difference {m : ℕ} {x : K} (killed : m • x = 0)
    (invariant : ∀ y : K, FrameIso
      ((L.translationDifference stable x).pull (translateG A y) (stable y))
      (L.translationDifference stable x)) : TranslationLift (L.pow m) x stable := by
  let eq₀ := (congrArg (L.translationDifference stable) killed).trans
    (L.translationDifference_zero (stable := stable))
  let trivial := FrameIso.comp
    (FrameIso.comp (FrameIso.ofEq eq₀.symm) (L.translationDifference_multiples (stable := stable) x invariant m))
    (FrameIso.ofEq (L.translationDifference_pow (stable := stable) x m).symm)
  refine { unit := trivial.unit, overlap := ?_ }
  intro i j
  have e := trivial.overlap i j
  simp only [Cocycle.translationDifference, Cocycle.tensor, Cocycle.dual, Cocycle.pow, pow_zero,
    mul_one] at e
  exact (eq_mul_inv_iff_mul_eq.mp (by rwa [← mul_assoc] at e))

end TranslationDifference
end LineBundleFrames
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Local frames of a rational cocycle and nonvanishing on finite sets. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FinitePolarizationAssembly

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators CategoryTheory.MonObj

noncomputable section

variable {X : Scheme} {I : Type} {U : I → X.Opens}

private def pullSection {V W : X.Opens} (h : W ≤ V) : Γ(X,V) →+* Γ(X,W) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem pullSection_comp {O V W : X.Opens} (h : V ≤ O) (e : W ≤ V)
    (u : Γ(X,O)) : pullSection e (pullSection h u) = pullSection (e.trans h) u := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE e).op) u =
    (X.presheaf.map (homOfLE (e.trans h)).op) u
  rw [← CategoryTheory.Functor.map_comp]
  rfl

private theorem pullSection_unit {V W : X.Opens} (h : W ≤ V) (u : Γ(X,V)ˣ) :
    pullSection h u.val = (restrict h u).val := rfl

/-- A global section of a cocycle in its original local coordinates. -/
structure BundleSection (C : Cocycle U) where
  value (i : I) : Γ(X,U i)
  overlap (i j : I) : pullSection inf_le_left (value i) * (C.transition i j).val =
    pullSection inf_le_right (value j)

private def scalarOn {k : Type} [Field k] (f : X ⟶ Spec (.of k)) (V : X.Opens) :
    k →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom

private theorem scalarOn_restrict {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    {V W : X.Opens} (h : W ≤ V) (a : k) :
    pullSection h (scalarOn f V a) = scalarOn f W a := by
  let v := (Scheme.ΓSpecIso (.of k)).inv a
  change (f.appLE ⊤ V _ ≫ X.presheaf.map (homOfLE h).op) v = f.appLE ⊤ W _ v
  rw [Scheme.Hom.appLE_map]

/-- Form a linear combination with coefficients in the ground field,
including at charts whose points have larger residue fields. -/
def BundleSection.linearCombination {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    {J : Type} [Fintype J] {C : Cocycle U} (s : J → BundleSection C) (a : J → k) :
    BundleSection C where
  value i := ∑ j, scalarOn f (U i) (a j) * (s j).value i
  overlap i j := by
    simp only [map_sum, map_mul, scalarOn_restrict, Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro t _
    rw [(s t).overlap i j]

private def residueEval (i : I) (x : U i) : Γ(X,U i) →+* IsLocalRing.ResidueField (X.presheaf.stalk x) :=
  (IsLocalRing.residue _).comp (X.presheaf.germ _ x x.2).hom

private theorem residueEval_ne_zero (i : I) (x : U i) (u : Γ(X,U i)) :
    residueEval i x u ≠ 0 ↔ (x : X) ∈ X.basicOpen u :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).trans (X.mem_basicOpen' u x).symm

private theorem exists_avoiding_evaluations {k : Type} [Field k] [Infinite k]
    {J B : Type} [Fintype J] [Finite B] (L : B → Type) [∀ b, Field (L b)]
    (sc : ∀ b, k →+* L b) (v : ∀ b, J → L b)
    (generates : ∀ b, ∃ j, v b j ≠ 0) :
    ∃ a : J → k, ∀ b, (∑ j, sc b (a j) * v b j) ≠ 0 := by
  classical
  let P (b : B) : Submodule k (J → k) :=
    { carrier := {a | ∑ j, sc b (a j) * v b j = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a c ha hc
        change (∑ j, sc b (a j + c j) * v b j) = 0
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        rw [show (∑ j, sc b (a j) * v b j) = 0 from ha,
          show (∑ j, sc b (c j) * v b j) = 0 from hc, add_zero]
      smul_mem' := by
        intro a c hc
        change (∑ j, sc b (a * c j) * v b j) = 0
        simp only [map_mul, mul_assoc, ← Finset.mul_sum]
        rw [show (∑ j, sc b (c j) * v b j) = 0 from hc, mul_zero] }
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P (fun b => by
    obtain ⟨j, hj⟩ := generates b
    intro bad
    let a : J → k := Pi.single j 1
    have h : a ∈ P b := bad ▸ Submodule.mem_top
    change (∑ i, sc b (a i) * v b i) = 0 at h
    rw [Finset.sum_eq_single j] at h
    · exact hj (by simpa [a] using h)
    · intro i _ hi
      simp [a, Pi.single_eq_of_ne hi]
    · simp)
  exact ⟨a, ha⟩

/-- At any finite set of scheme points, a generating family has a rational
linear combination that is nonvanishing at all the chosen points. -/
theorem BundleSection.exists_nonvanishing {k : Type} [Field k] [Infinite k]
    (f : X ⟶ Spec (.of k)) {J B : Type} [Fintype J] [Finite B]
    {C : Cocycle U} (s : J → BundleSection C) (i : B → I) (x : ∀ b, U (i b))
    (generates : ∀ b, ∃ j, (x b : X) ∈ X.basicOpen ((s j).value (i b))) :
    ∃ a : J → k, ∀ b, (x b : X) ∈ X.basicOpen ((BundleSection.linearCombination f s a).value (i b)) := by
  let L (b : B) := IsLocalRing.ResidueField (X.presheaf.stalk (x b))
  let eval (b : B) := residueEval (i b) (x b)
  let v (b : B) (j : J) := eval b ((s j).value (i b))
  let sc (b : B) : k →+* L b := (eval b).comp (scalarOn f (U (i b)))
  have nz (b : B) : ∃ j, v b j ≠ 0 := by
    obtain ⟨j, hj⟩ := generates b
    exact ⟨j, (residueEval_ne_zero _ _ _).mpr hj⟩
  obtain ⟨a, ha⟩ := exists_avoiding_evaluations L sc v nz
  refine ⟨a, fun b => (residueEval_ne_zero _ _ _).mp ?_⟩
  change eval b (∑ j, scalarOn f (U (i b)) (a j) * (s j).value (i b)) ≠ 0
  simpa only [map_sum, map_mul, sc, v, RingHom.comp_apply] using ha b


private theorem restrict_comp {O V W : X.Opens} (h : V ≤ O) (e : W ≤ V) (u : Γ(X,O)ˣ) :
    restrict e (restrict h u) = restrict (e.trans h) u := by
  apply Units.ext
  exact pullSection_comp h e u.val

private theorem transition_on (C : Cocycle U) {W : X.Opens} (i j k : I)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    restrict (le_inf hi hj) (C.transition i j) * restrict (le_inf hj hk) (C.transition j k) =
      restrict (le_inf hi hk) (C.transition i k) := by
  let r := restrict (le_inf (le_inf hi hj) hk)
  simpa only [r, map_mul, restrict_comp] using congrArg r (C.cocycle i j k)

/-- A trivializing frame of the given bundle on one open, expressed in
the original atlas. The chart can be chosen separately for each finite set. -/
structure LocalFrame (C : Cocycle U) where
  chart : X.Opens
  unit (i : I) : Γ(X,chart ⊓ U i)ˣ
  overlap (i j : I) {W : X.Opens} (hw : W ≤ chart) (hi : W ≤ U i) (hj : W ≤ U j) :
    restrict (le_inf hw hi) (unit i) * restrict (le_inf hi hj) (C.transition i j) =
      restrict (le_inf hw hj) (unit j)

/-- Each original frame itself occurs in the atlas of local frames. -/
def Cocycle.localFrame (C : Cocycle U) (i : I) : LocalFrame C where
  chart := U i
  unit j := C.transition i j
  overlap j k _W h hi hj := transition_on C i j k h hi hj

/-- The open on which a section generates the rank-one bundle. -/
def BundleSection.nonvanishing {C : Cocycle U} (s : BundleSection C) : X.Opens :=
  ⨆ i, X.basicOpen (s.value i)

theorem BundleSection.nonvanishing_inf {C : Cocycle U} (s : BundleSection C) (i : I) :
    s.nonvanishing ⊓ U i = X.basicOpen (s.value i) := by
  have agree (j : I) : (U j ⊓ U i) ⊓ X.basicOpen (s.value j) =
      (U j ⊓ U i) ⊓ X.basicOpen (s.value i) := by
    let b := (C.transition j i).val
    have e := congrArg X.basicOpen (s.overlap j i)
    rw [X.basicOpen_mul, X.basicOpen_of_isUnit (Units.isUnit _)] at e
    change X.basicOpen (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (s.value j)) ⊓
      (U j ⊓ U i) = X.basicOpen (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op (s.value i)) at e
    rw [X.basicOpen_res, X.basicOpen_res, inf_assoc, inf_comm (X.basicOpen (s.value j)), ← inf_assoc, inf_idem] at e
    exact e
  apply le_antisymm
  · intro z hz
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hz.1
    have hjU := X.basicOpen_le (s.value j) hj
    exact (show z ∈ (U j ⊓ U i) ⊓ X.basicOpen (s.value i) from
      (agree j) ▸ ⟨⟨hjU,hz.2⟩,hj⟩).2
  · intro z hz
    exact ⟨Opens.mem_iSup.mpr ⟨i,hz⟩, X.basicOpen_le _ hz⟩

/-- A section is a frame on its nonvanishing open. -/
def BundleSection.asLocalFrame {C : Cocycle U} (s : BundleSection C) : LocalFrame C := by
  let W := s.nonvanishing
  have h (i : I) : IsUnit (pullSection (inf_le_right : W ⊓ U i ≤ U i) (s.value i)) := by
    let r : W ⊓ U i ≤ X.basicOpen (s.value i) := (s.nonvanishing_inf i).le
    have h := (X.toRingedSpace.isUnit_res_basicOpen (s.value i)).map (pullSection r)
    change IsUnit (pullSection r (pullSection (X.basicOpen_le _) (s.value i))) at h
    rwa [pullSection_comp] at h
  refine ⟨W, fun i => (h i).unit, fun i j V hv vi vj => ?_⟩
  apply Units.ext
  change pullSection (le_inf hv vi) (h i).unit.val *
      pullSection (le_inf vi vj) (C.transition i j).val =
    pullSection (le_inf hv vj) (h j).unit.val
  rw [IsUnit.unit_spec, IsUnit.unit_spec, pullSection_comp, pullSection_comp]
  simpa only [map_mul, pullSection_comp] using
    congrArg (pullSection (le_inf vi vj)) (s.overlap i j)

private theorem consecutive_ratio {G : Type*} [CommGroup G] (a b c a' b' : G) (n : ℕ)
    (ha : a * c^(n+1) = a') (hb : b * c^n = b') : a / b * c = a' / b' := by
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, ← ha, ← hb, pow_succ']
  ac_rfl

/-- Divide frames of two consecutive tensor powers on their common
nonvanishing open. The output is a frame of the original bundle. -/
def LocalFrame.divideConsecutive {C : Cocycle U} {m : ℕ}
    (a : LocalFrame (C.pow (m+1))) (b : LocalFrame (C.pow m)) : LocalFrame C where
  chart := a.chart ⊓ b.chart
  unit i :=
    restrict (inf_le_inf_right (U i) inf_le_left) (a.unit i) /
      restrict (inf_le_inf_right (U i) inf_le_right) (b.unit i)
  overlap i j W w hi hj := by
    have ha := a.overlap i j (w.trans inf_le_left) hi hj
    have hb := b.overlap i j (w.trans inf_le_right) hi hj
    simp only [Cocycle.pow, map_pow] at ha hb
    simpa only [map_div, restrict_comp] using consecutive_ratio _ _ _ _ _ m ha hb


section Atlas

variable (C : Cocycle U) (cover : ⊤ ≤ iSup U)

include cover in
private theorem cover_inter (V : X.Opens) : V ≤ iSup (fun i => V ⊓ U i) := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover (show x ∈ (⊤ : X.Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

include cover in
private theorem units_ext_on {V : X.Opens} {x y : Γ(X,V)ˣ}
    (e : ∀ i, restrict (inf_le_left : V ⊓ U i ≤ V) x =
      restrict (inf_le_left : V ⊓ U i ≤ V) y) : x = y := by
  apply Units.ext
  have h (i : I) : pullSection (inf_le_left : V ⊓ U i ≤ V) x.val =
      pullSection (inf_le_left : V ⊓ U i ≤ V) y.val := congrArg Units.val (e i)
  exact X.sheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
    (cover_inter cover V) x.val y.val h

private theorem glueUnitsOn {P : Type} {V : X.Opens} (V' : P → X.Opens)
    (le : ∀ i, V' i ≤ V) (co : V ≤ iSup V') (s : ∀ i, Γ(X,V' i)ˣ)
    (e : ∀ i j, restrict inf_le_left (s i) = restrict inf_le_right (s j)) :
    ∃ u : Γ(X,V)ˣ, ∀ i, restrict (le i) u = s i := by
  have glue (u : ∀ i, Γ(X,V' i)ˣ)
      (hu : ∀ i j, restrict inf_le_left (u i) = restrict inf_le_right (u j)) :=
    X.sheaf.existsUnique_gluing' V' V (fun i => homOfLE (le i)) co
      (fun i => (u i).val) (fun i j => congrArg Units.val (hu i j))
  obtain ⟨a₀,ha,_⟩ := glue s e
  let a : Γ(X,V) := a₀
  obtain ⟨b₀,hb,_⟩ := glue (fun i => (s i)⁻¹) (fun i j => by rw [map_inv, map_inv, e])
  let b : Γ(X,V) := b₀
  have h (i : P) : pullSection (le i) (a*b) = pullSection (le i) 1 := by
    change ∀ i, pullSection (le i) a = _ at ha
    change ∀ i, pullSection (le i) b = _ at hb
    rw [map_mul, ha i, hb i, map_one]
    exact (s i).val_inv
  have hinv : a*b = 1 :=
    X.sheaf.eq_of_locally_eq' V' V (fun i => homOfLE (le i)) co (a*b) 1 h
  exact ⟨⟨a,b,hinv,(mul_comm _ _).trans hinv⟩, fun i => Units.ext (ha i)⟩

private def LocalFrame.ratioOn {C : Cocycle U} (a b : LocalFrame C)
    (i : I) {V : X.Opens} (ha : V ≤ a.chart) (hb : V ≤ b.chart) (h : V ≤ U i) :
    Γ(X,V)ˣ :=
  restrict (le_inf ha h) (a.unit i) / restrict (le_inf hb h) (b.unit i)

private theorem LocalFrame.ratioOn_eq {C : Cocycle U} (a b : LocalFrame C)
    (i j : I) {V : X.Opens} (ha : V ≤ a.chart) (hb : V ≤ b.chart)
    (hi : V ≤ U i) (hj : V ≤ U j) :
    a.ratioOn b i ha hb hi = a.ratioOn b j ha hb hj := by
  unfold LocalFrame.ratioOn
  rw [← (a.overlap i j ha hi hj), ← (b.overlap i j hb hi hj), mul_div_mul_right_eq_div]

private theorem LocalFrame.ratioOn_restrict {C : Cocycle U} (a b : LocalFrame C)
    (i : I) {V W : X.Opens} (r : W ≤ V) (ha : V ≤ a.chart) (hb : V ≤ b.chart) (h : V ≤ U i) :
    restrict r (a.ratioOn b i ha hb h) = a.ratioOn b i (r.trans ha) (r.trans hb) (r.trans h) := by
  simp only [LocalFrame.ratioOn, map_div, restrict_comp]

include cover in
private theorem LocalFrame.exists_transition (a b : LocalFrame C) :
    ∃ u : Γ(X,a.chart ⊓ b.chart)ˣ, ∀ i,
      restrict (inf_le_left : (a.chart ⊓ b.chart) ⊓ U i ≤ _) u =
        a.ratioOn b i (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right := by
  apply glueUnitsOn (fun i => (a.chart ⊓ b.chart) ⊓ U i) (fun _ => inf_le_left)
    (cover_inter cover _) _
  intro i j
  rw [LocalFrame.ratioOn_restrict, LocalFrame.ratioOn_restrict]
  exact a.ratioOn_eq b i j _ _ _ _

/-- Glue ratios against the original atlas to get a single transition on
the overlap of two arbitrary frames of the same bundle. -/
def LocalFrame.transition (a b : LocalFrame C) : Γ(X,a.chart ⊓ b.chart)ˣ :=
  (LocalFrame.exists_transition C cover a b).choose

theorem LocalFrame.transition_on (a b : LocalFrame C) (i : I)
    {V : X.Opens} (ha : V ≤ a.chart) (hb : V ≤ b.chart) (h : V ≤ U i) :
    restrict (le_inf ha hb) (a.transition C cover b) = a.ratioOn b i ha hb h := by
  let r : V ≤ (a.chart ⊓ b.chart) ⊓ U i := le_inf (le_inf ha hb) h
  have e := (LocalFrame.exists_transition C cover a b).choose_spec i
  exact ((restrict_comp inf_le_left r _).symm.trans (congrArg (restrict r) e)).trans
    (LocalFrame.ratioOn_restrict a b i r _ _ _)

/-- All local trivializing frames of the same bundle form an atlas. -/
def Cocycle.allFrames : Cocycle (LocalFrame.chart (C := C)) where
  transition := fun a b => a.transition C cover b
  cocycle a b c := by
    apply units_ext_on cover
    intro i
    simp only [map_mul, restrict_comp]
    let hab : a.chart ⊓ b.chart ⊓ c.chart ⊓ U i ≤ a.chart := inf_le_left.trans (inf_le_left.trans inf_le_left)
    let hbb : a.chart ⊓ b.chart ⊓ c.chart ⊓ U i ≤ b.chart := inf_le_left.trans (inf_le_left.trans inf_le_right)
    let hcb : a.chart ⊓ b.chart ⊓ c.chart ⊓ U i ≤ c.chart := inf_le_left.trans inf_le_right
    let hi : a.chart ⊓ b.chart ⊓ c.chart ⊓ U i ≤ U i := inf_le_right
    rw [LocalFrame.transition_on _ _ a b i hab hbb hi, LocalFrame.transition_on _ _ b c i hbb hcb hi,
      LocalFrame.transition_on _ _ a c i hab hcb hi]
    simp [LocalFrame.ratioOn, div_eq_mul_inv, mul_assoc]

private theorem cocycle_ext {C D : Cocycle U}
    (h : ∀ i j, C.transition i j = D.transition i j) : C = D := by
  cases C
  cases D
  congr 1
  exact funext fun i => funext (h i)

/-- The original atlas is included in the all-frames atlas with unchanged
transition functions. -/
theorem Cocycle.allFrames_reindex :
    (C.allFrames cover).reindex C.localFrame = C := by
  apply cocycle_ext
  intro i j
  apply units_ext_on cover
  intro k
  change restrict (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ _) ((LocalFrame.transition _ cover
      (C.localFrame i) (C.localFrame j))) = restrict inf_le_left (C.transition i j)
  have e := LocalFrame.transition_on C cover (C.localFrame i) (C.localFrame j) k
    (inf_le_left.trans inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i)
    (inf_le_left.trans inf_le_right) inf_le_right
  refine e.trans ?_
  change restrict _ (C.transition i k) / restrict _ (C.transition j k) = restrict inf_le_left (C.transition i j)
  exact div_eq_iff_eq_mul.mpr (transition_on C i j k
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right).symm

end Atlas



section WindowCover

variable {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {R : I → A.left.Opens} {C : Cocycle R}

omit [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
/-- Actual generating sections of consecutive powers give a local frame
of the input bundle around any finite set of points. -/
theorem Cocycle.exists_frame_containing_finite (C : Cocycle R) (m : ℕ)
    {J K P : Type} [Fintype J] [Fintype K] [Finite P]
    (s : J → BundleSection (C.pow (m+1))) (t : K → BundleSection (C.pow m))
    (generateS : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((s j).value i))
    (generateT : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((t j).value i))
    (x : P → A.left) :
    ∃ F : LocalFrame C, ∀ b, x b ∈ F.chart := by
  choose i j h using fun b => generateS (x b)
  choose i' j' h' using fun b => generateT (x b)
  let y (b : P) : R (i b) := ⟨x b, A.left.basicOpen_le _ (h b)⟩
  let y' (b : P) : R (i' b) := ⟨x b, A.left.basicOpen_le _ (h' b)⟩
  obtain ⟨a, ha⟩ := BundleSection.exists_nonvanishing A.hom s i y (fun b => ⟨j b, h b⟩)
  obtain ⟨b, hb⟩ := BundleSection.exists_nonvanishing A.hom t i' y' (fun j => ⟨j' j, h' j⟩)
  let fa := (BundleSection.linearCombination A.hom s a).asLocalFrame
  let fb := (BundleSection.linearCombination A.hom t b).asLocalFrame
  exact ⟨fa.divideConsecutive fb, fun j => ⟨Opens.mem_iSup.mpr ⟨i j, ha j⟩,
    Opens.mem_iSup.mpr ⟨i' j, hb j⟩⟩⟩

omit [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
/-- The original atlas compares to the newly glued atlas on the cover
formed by pullbacks of its original charts. -/
theorem Cocycle.commonFrames_allFrames (C : Cocycle R) (cover : ⊤ ≤ iSup R) :
    C.commonFrames (C.allFrames cover) (forgetBase A) (forgetBase A) := by
  let f := forgetBase A
  let V (i : I) := f ⁻¹ᵁ R i
  have h : ⊤ ≤ iSup V := (f.iSup_preimage_eq_top (top_unique cover)).ge
  refine ⟨I, V, h, id, C.localFrame, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  have eq := C.allFrames_reindex cover
  refine ⟨FrameIso.ofEq ?_⟩
  exact (congrArg (fun D : Cocycle R => D.pullAcross f (fun i => (le_rfl : V i ≤ f ⁻¹ᵁ R i))) eq).symm

omit [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem Cocycle.allFrames_cover (C : Cocycle R) (cover : ⊤ ≤ iSup R) :
    ⊤ ≤ iSup (LocalFrame.chart (C := C)) := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover hx)
  exact Opens.mem_iSup.mpr ⟨C.localFrame i, hi⟩

theorem Cocycle.allFrames_translationStabilizer (C : Cocycle R) (cover : ⊤ ≤ iSup R) :
    (C.allFrames cover).translationStabilizer (C.allFrames_cover cover) =
      C.translationStabilizer cover :=
  (C.translationStabilizer_eq_of_commonFrames cover _ (C.allFrames_cover cover)
    (C.commonFrames_allFrames cover)).symm

/-- Every rational window of the all-frames atlas covers, using the finite
orbit of each geometric test point. The indices may depend on the orbit
and on the level. -/
theorem Cocycle.allFrames_windowCover {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (C : Cocycle R) (m : ℕ) {J K : Type} [Fintype J] [Fintype K]
    (s : J → BundleSection (C.pow (m+1))) (t : K → BundleSection (C.pow m))
    (generateS : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((s j).value i))
    (generateT : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((t j).value i))
    (n : ℕ) : ⊤ ≤ iSup (rationalWindowChart d (LocalFrame.chart (C := C)) n) := by
  apply rationalWindowChart_cover
  intro z
  have finite := torsion_levels A d (n*4)
  rw [pow_mul] at finite
  have : Finite (deckWindow A (p^n)) := finite.to_subtype
  obtain ⟨F,hF⟩ := C.exists_frame_containing_finite m s t generateS generateT
    (fun u : deckWindow A (p^n) => forgetBase A (translateG A u z))
  exact ⟨F, hF⟩

/-- Trivialize both finite rational fibres before shrinking. The resulting
chart and its entire multiplication preimage have separately chosen frames
of the original bundle. -/
theorem Cocycle.exists_framed_affine_window {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (C : Cocycle R) (m : ℕ) {J K : Type} [Fintype J] [Fintype K]
    (s : J → BundleSection (C.pow (m+1))) (t : K → BundleSection (C.pow m))
    (generateS : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((s j).value i))
    (generateT : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((t j).value i))
    (n : ℕ) (z : baseExt A) :
    ∃ (lo hi : LocalFrame C) (O : A.left.Opens),
      let W := ratPatch A O
      z ∈ W ∧ IsAffineOpen W ∧ Nonempty W ∧
      (∀ x : Points A, (p^n)^4 • x = 0 → translateG A x ⁻¹ᵁ W = W) ∧
      W ≤ (forgetBase A) ⁻¹ᵁ lo.chart ∧ multiplicationChart p W ≤ (forgetBase A) ⁻¹ᵁ hi.chart := by
  let N := n*4
  let q := rationalPower A (p^N) (forgetBase A z)
  obtain ⟨f₁,f₂⟩ := finite_rationalWindow_fibres d N q
  let L := {x : A.left | rationalPower A (p^N) x = q}
  let H := {x : A.left | rationalPower A (p^N) (rationalPower A p x) = q}
  have : Finite L := f₁.to_subtype
  have : Finite H := f₂.to_subtype
  obtain ⟨lo,hlo⟩ := C.exists_frame_containing_finite m s t generateS generateT (fun x : L => x.val)
  obtain ⟨hi,hhi⟩ := C.exists_frame_containing_finite m s t generateS generateT (fun x : H => x.val)
  obtain ⟨O,hz,hA,hN,stable,leLo,leHi,pre⟩ := exists_stable_rational_fibre_shrink d N z hi.chart lo.chart
    (fun y hy => hlo ⟨y,hy⟩) (fun x hx => hhi ⟨x,hx⟩)
  refine ⟨lo,hi,O,hz,hA,hN,?_,(forgetBase A).preimage_mono leLo, pre ▸ (forgetBase A).preimage_mono leHi⟩
  intro x hx
  exact stable x (by simpa only [N, pow_mul] using hx)

end WindowCover


section GeneratingSectionCaller

open Betti
variable {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {R : I → A.left.Opens}
variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable (C : Cocycle R) (cover : ⊤ ≤ iSup R)

/-- Read the polarized Frobenius using the atlas constructed from actual
generating sections of two consecutive powers of the input bundle. -/
def _root_.Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfGeneratingSections
    (m : ℕ) {J K : Type} [Fintype J] [Fintype K]
    (s : J → BundleSection (C.pow (m+1))) (t : K → BundleSection (C.pow m))
    (generateS : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((s j).value i))
    (generateT : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((t j).value i))
    (invariant : ∀ n (x y : deckWindow A (p^n)), FrameIso
      (((rationalWindowBundle d LocalFrame.chart (C.allFrames cover) n).translationDifference
        (rationalWindowChart_stable d LocalFrame.chart n) x).pull (translateG A y)
        (rationalWindowChart_stable d LocalFrame.chart n y))
      ((rationalWindowBundle d LocalFrame.chart (C.allFrames cover) n).translationDifference
        (rationalWindowChart_stable d LocalFrame.chart n) x))
    (coprime : p.Coprime (Nat.card (C.translationStabilizer cover)))
    (adjacentDifference : ∀ n (x : deckWindow A (p^(n+1))), FrameIso
      (((adjacentWindowLower d (C.allFrames cover) n).translationDifference
        (adjacentWindowLower_stable (R := LocalFrame.chart) d n) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := LocalFrame.chart) d n))
      (((adjacentWindowUpper d (C.allFrames cover) n).translationDifference
        (adjacentWindowChart_stable d LocalFrame.chart n) x).pow p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v : Away F p bad) := by
  let covers := C.allFrames_windowCover d m s t generateS generateT
  have h : p.Coprime (Nat.card ((C.allFrames cover).translationStabilizer
      (rationalAtlas_cover_of_window d 1 (covers 1)))) := by
    change p.Coprime (Nat.card ((C.allFrames cover).translationStabilizer (C.allFrames_cover cover)))
    rw [C.allFrames_translationStabilizer cover]
    exact coprime
  exact d.frobeniusDeckOfDegreeZeroFrames (C.allFrames cover) covers invariant h adjacentDifference bad v

end GeneratingSectionCaller


section DegreeGeometry

/-- A proper integral family mapping to an affine scheme is constant if
the source has a rational point. This is the affine rigidity calculation
for a represented action. -/
theorem affine_rigidity_at_point {k : Type} [Field k] {X Y : Scheme}
    (π : X ⟶ Spec (.of k)) [IsProper π] [IsIntegral X] [IsAffine Y]
    (x : Spec (.of k) ⟶ X) (hx : x ≫ π = 𝟙 _) (f : X ⟶ Y) :
    f = π ≫ x ≫ f := by
  let := (isField_of_universallyClosed k π).toField
  have inj : Function.Injective x.appTop := x.appTop.hom.injective
  have e : x ≫ f = x ≫ π ≫ x ≫ f := by rw [← Category.assoc x π, hx, Category.id_comp]
  have ev := congrArg Scheme.Hom.appTop e
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at ev
  apply ext_of_isAffine
  ext a
  exact inj (congrArg (fun g : Γ(Y, ⊤) ⟶ Γ(Spec (.of k), ⊤) => g a) ev)

/-- A proper scheme over an algebraically closed field that admits a
monomorphism to an affine scheme has only finitely many geometric points. -/
theorem finite_points_of_proper_affine_mono {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme}
    (π : X ⟶ Spec (.of k)) [IsProper π] (q : Y ⟶ Spec (.of k)) [IsSeparated q] [IsAffine Y]
    (f : X ⟶ Y) [Mono f] (triangle : f ≫ q = π) :
    Finite {x : Spec (.of k) ⟶ X // x ≫ π = 𝟙 _} := by
  have : IsProper (f ≫ q) := triangle.symm ▸ (inferInstance : IsProper π)
  have : IsProper f := IsProper.of_comp f q
  have : IsClosedImmersion f := (IsClosedImmersion.iff_isProper_and_mono (f := f)).mpr ⟨‹_›,‹_›⟩
  have : IsAffine X := isAffine_of_isAffineHom f
  have : IsAffineHom π := inferInstance
  have : IsFinite π := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨‹_›,‹_›⟩
  have h := π.finite_preimage_singleton (IsLocalRing.closedPoint k)
  have hX : (Set.univ : Set X).Finite := h.subset (fun x _ => Subsingleton.elim _ _)
  have : Finite X := Set.finite_univ_iff.mp hX
  exact Finite.of_equiv _ (pointEquivClosedPoint π).symm

/-- Once the actual stabilizer is represented and its projective action is
realized by a faithful morphism to an affine group, properness forces
finiteness of the geometric stabilizer. -/
theorem Cocycle.finite_translationStabilizer_of_affine_action
    {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {R : I → A.left.Opens} (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    {X Y : Scheme} (π : X ⟶ Spec (.of Closure)) [IsProper π]
    (q : Y ⟶ Spec (.of Closure)) [IsSeparated q] [IsAffine Y]
    (f : X ⟶ Y) [Mono f] (triangle : f ≫ q = π)
    (represents : C.translationStabilizer cover ≃ {x : Spec (.of Closure) ⟶ X // x ≫ π = 𝟙 _}) :
    Finite (C.translationStabilizer cover) := by
  have := finite_points_of_proper_affine_mono π q f triangle
  exact Finite.of_equiv _ represents.symm

/-- An actual finite stabilizer admits a prime away from its order, beyond
any prescribed bound. -/
theorem Cocycle.exists_prime_away_translationStabilizer
    {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {R : I → A.left.Opens} (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (finite : Finite (C.translationStabilizer cover)) (bound : ℕ) :
    ∃ p, bound < p ∧ p.Prime ∧ p.Coprime (Nat.card (C.translationStabilizer cover)) := by
  let N := Nat.card (C.translationStabilizer cover)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max bound N + 1)
  have hbound : bound < p := (Nat.lt_succ_of_le (le_max_left _ _)).trans_le hp
  have hn : N < p := (Nat.lt_succ_of_le (le_max_right _ _)).trans_le hp
  have hpos : 0 < N := Nat.card_pos
  exact ⟨p,hbound,prime, prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hn)⟩

end DegreeGeometry


section ProjectiveMatrixChart

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The determinant in the homogeneous coordinates of projective matrix space. -/
def projectiveMatrixDet (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) k :=
  Matrix.det (fun i j => MvPolynomial.X (i,j) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))

theorem projectiveMatrixDet_homogeneous (k : Type) [Field k] (n : ℕ) :
    (projectiveMatrixDet k n).IsHomogeneous n := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) := fun i j => MvPolynomial.X (i,j)
  change M.det.IsHomogeneous n
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (MvPolynomial.X (σ i,i) : MvPolynomial (Fin n × Fin n) k))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X k (σ i,i))
  have h' : (∏ i : Fin n, (MvPolynomial.X (σ i,i) : MvPolynomial (Fin n × Fin n) k)).IsHomogeneous n := by
    simpa using h
  exact (by simpa using h'.C_mul ((Equiv.Perm.sign σ : ℤ) : k))

/-- The scheme of projective matrices with nonzero determinant is the
determinant basic open of projective matrix space. -/
def projectiveMatrixOpen (k : Type) [Field k] (n : ℕ) : Scheme :=
  (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) k) (projectiveMatrixDet k n)).toScheme

theorem projectiveMatrixOpen_affine (k : Type) [Field k] {n : ℕ} (hn : 0 < n) :
    IsAffine (projectiveMatrixOpen k n) :=
  Proj.isAffineOpen_basicOpen _ _ (projectiveMatrixDet_homogeneous k n) hn

private abbrev matrixGrade (k : Type) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n × Fin n) k

/-- The ground-field morphism of the projective invertible-matrix locus. -/
def projectiveMatrixBase (k : Type) [Field k] (n : ℕ) :
    projectiveMatrixOpen k n ⟶ Spec (.of k) :=
  (Proj.basicOpen (matrixGrade k n) (projectiveMatrixDet k n)).ι ≫
    Proj.toSpecZero (matrixGrade k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k ((matrixGrade k n) 0)))

/-- A represented stabilizer with a faithful morphism to the actual
determinant open has finite geometric order. -/
theorem Cocycle.finite_translationStabilizer_of_projective_matrix_action
    {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {R : I → A.left.Opens} (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    {X : Scheme} (π : X ⟶ Spec (.of Closure)) [IsProper π]
    (n : ℕ) (hn : 0 < n) (f : X ⟶ projectiveMatrixOpen Closure n) [Mono f]
    (triangle : f ≫ projectiveMatrixBase Closure n = π)
    (represents : C.translationStabilizer cover ≃ {x : Spec (.of Closure) ⟶ X // x ≫ π = 𝟙 _}) :
    Finite (C.translationStabilizer cover) := by
  have : IsAffine (projectiveMatrixOpen Closure n) := projectiveMatrixOpen_affine Closure hn
  exact C.finite_translationStabilizer_of_affine_action cover π (projectiveMatrixBase Closure n) f triangle represents

end ProjectiveMatrixChart


section CubeBaseChange
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory

private def pullAcrossUnit {X Y : Scheme} (f : X ⟶ Y)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) : Γ(Y,U)ˣ →* Γ(X,V)ˣ :=
  Units.map (f.appLE U V h).hom.toMonoidHom

private theorem pullAcrossUnit_restrict {X Y : Scheme} (f : X ⟶ Y)
    {U U' : Y.Opens} {V V' : X.Opens} (hu : U' ≤ U) (hv : V' ≤ V)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V' ≤ f ⁻¹ᵁ U') (u : Γ(Y,U)ˣ) :
    restrict hv (pullAcrossUnit f h u) = pullAcrossUnit f h' (restrict hu u) := by
  apply Units.ext
  change (f.appLE U V h ≫ X.presheaf.map (homOfLE hv).op) u.val =
    (Y.presheaf.map (homOfLE hu).op ≫ f.appLE U' V' h') u.val
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Pull back a frame comparison along a map between different schemes. -/
def FrameIso.pullAcross {X Y : Scheme} {U : I → Y.Opens} {V : I → X.Opens}
    {B C : Cocycle U} (e : FrameIso B C) (f : X ⟶ Y) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) :
    FrameIso (B.pullAcross f h) (C.pullAcross f h) where
  unit i := pullAcrossUnit f (h i) (e.unit i)
  overlap i j := by
    let k : V i ⊓ V j ≤ f ⁻¹ᵁ (U i ⊓ U j) := fun _ hx => ⟨h i hx.1, h j hx.2⟩
    change restrict inf_le_left (pullAcrossUnit f (h i) (e.unit i)) *
        pullAcrossUnit f k (B.transition i j) =
      restrict inf_le_right (pullAcrossUnit f (h j) (e.unit j)) * pullAcrossUnit f k (C.transition i j)
    rw [pullAcrossUnit_restrict f inf_le_left inf_le_left (h i) k,
      pullAcrossUnit_restrict f inf_le_right inf_le_right (h j) k, ← map_mul, ← map_mul, e.overlap]

private theorem pullAcross_comp {X Y Z : Scheme} {P : Type} {U : P → Z.Opens}
    {V : P → Y.Opens} {W : P → X.Opens} (B : Cocycle U)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ i, V i ≤ g ⁻¹ᵁ U i)
    (k : ∀ i, W i ≤ f ⁻¹ᵁ V i) (r : ∀ i, W i ≤ (f ≫ g) ⁻¹ᵁ U i) :
    (B.pullAcross g h).pullAcross f k = B.pullAcross (f ≫ g) r := by
  apply cocycle_ext
  intro i j
  apply Units.ext
  let a : V i ⊓ V j ≤ g ⁻¹ᵁ (U i ⊓ U j) := fun _ hx => ⟨h i hx.1, h j hx.2⟩
  let b : W i ⊓ W j ≤ f ⁻¹ᵁ (V i ⊓ V j) := fun _ hx => ⟨k i hx.1, k j hx.2⟩
  let c : W i ⊓ W j ≤ (f ≫ g) ⁻¹ᵁ (U i ⊓ U j) := fun _ hx => ⟨r i hx.1, r j hx.2⟩
  change (g.appLE _ _ a ≫ f.appLE _ _ b) (B.transition i j).val =
    ((f ≫ g).appLE _ _ c) (B.transition i j).val
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem pullAcross_congr {X Y : Scheme} {P : Type} {U : P → Y.Opens} {V : P → X.Opens}
    (B : Cocycle U) {f g : X ⟶ Y} (e : f = g)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ U i) (hg : ∀ i, V i ≤ g ⁻¹ᵁ U i) :
    B.pullAcross f hf = B.pullAcross g hg := by cases e; rfl

private theorem pullAcross_pow {X Y : Scheme} {P : Type} {U : P → Y.Opens} {V : P → X.Opens}
    (B : Cocycle U) (f : X ⟶ Y) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) (m : ℕ) :
    (B.pow m).pullAcross f h = (B.pullAcross f h).pow m := by
  apply cocycle_ext
  intro i j
  exact map_pow _ _ _

private theorem pullAcross_tensor {X Y : Scheme} {P : Type} {U : P → Y.Opens} {V : P → X.Opens}
    (B C : Cocycle U) (f : X ⟶ Y) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) :
    (B.tensor C).pullAcross f h = (B.pullAcross f h).tensor (C.pullAcross f h) := by
  apply cocycle_ext
  intro i j
  exact map_mul _ _ _

private theorem pullAcross_dual {X Y : Scheme} {P : Type} {U : P → Y.Opens} {V : P → X.Opens}
    (B : Cocycle U) (f : X ⟶ Y) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) :
    B.dual.pullAcross f h = (B.pullAcross f h).dual := by
  apply cocycle_ext
  intro i j
  exact map_inv _ _

variable {S : Scheme} {T W X : Over S} [CategoryTheory.GrpObj X]
variable {R : I → X.left.Opens}

theorem cubeVertex_precomp (f : W ⟶ T) (a b c : T ⟶ X) (v : Bool × Bool × Bool) :
    f ≫ cubeVertex a b c v = cubeVertex (f ≫ a) (f ≫ b) (f ≫ c) v := by
  obtain ⟨i,j,k⟩ := v
  cases i <;> cases j <;> cases k <;> simp [cubeVertex, MonObj.comp_mul]

private theorem mem_open_inf {Y : Scheme} {P : Type} [DecidableEq P]
    (s : Finset P) (U : P → Y.Opens) (y : Y) :
    y ∈ s.inf U ↔ ∀ i ∈ s, y ∈ U i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert]
    change (y ∈ U i ∧ y ∈ s.inf U) ↔ _
    rw [ih, Finset.forall_mem_insert]

/-- The independent-vertex atlas pulls back to the corresponding atlas of
the sliced cube. -/
theorem cubeRefinement_precomp (f : W ⟶ T) (a b c : T ⟶ X) (j : (Bool × Bool × Bool) → I) :
    cubeRefinement (R := R) (f ≫ a) (f ≫ b) (f ≫ c) j = f.left ⁻¹ᵁ cubeRefinement (R := R) a b c j := by
  ext w
  change w ∈ (Finset.univ.inf fun s => (cubeVertex (f ≫ a) (f ≫ b) (f ≫ c) s).left ⁻¹ᵁ R (j s)) ↔
    f.left w ∈ (Finset.univ.inf fun s => (cubeVertex a b c s).left ⁻¹ᵁ R (j s))
  rw [mem_open_inf, mem_open_inf]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr'
  intro s
  have e := congrArg (fun q : W ⟶ X => q.left) (cubeVertex_precomp f a b c s)
  change (cubeVertex (f ≫ a) (f ≫ b) (f ≫ c) s).left w ∈ R (j s) ↔
    (cubeVertex a b c s).left (f.left w) ∈ R (j s)
  rw [← e, Over.comp_left, Scheme.Hom.comp_apply]

/-- Pulling back the eight transitions gives exactly the normalized cube
of the composed maps, including the constant term at the origin. -/
theorem Cocycle.normalizedCube_pullback (C : Cocycle R) (a b c : T ⟶ X) (f : W ⟶ T) :
    (C.normalizedCubeOnRefinement a b c).pullAcross f.left
      (fun j => (cubeRefinement_precomp f a b c j).le) =
      C.normalizedCubeOnRefinement (f ≫ a) (f ≫ b) (f ≫ c) := by
  let h (j : (Bool × Bool × Bool) → I) := (cubeRefinement_precomp (R := R) f a b c j).le
  have term (s : Bool × Bool × Bool) :
      (cubeRefinement_term C a b c s).pullAcross f.left h =
        cubeRefinement_term C (f ≫ a) (f ≫ b) (f ≫ c) s := by
    let e := congrArg (fun g : W ⟶ X => g.left) (cubeVertex_precomp f a b c s)
    have eq : f.left ≫ (cubeVertex a b c s).left = (cubeVertex (f ≫ a) (f ≫ b) (f ≫ c) s).left :=
      e
    let r (j : (Bool × Bool × Bool) → I) := cubeRefinement_le (R := R) (f ≫ a) (f ≫ b) (f ≫ c) j s
    let l (j : (Bool × Bool × Bool) → I) :
        cubeRefinement (R := R) (f ≫ a) (f ≫ b) (f ≫ c) j ≤
          (f.left ≫ (cubeVertex a b c s).left) ⁻¹ᵁ R (j s) := eq.symm ▸ r j
    let index (j : (Bool × Bool × Bool) → I) := j s
    let C' := C.reindex index
    exact (pullAcross_comp C' f.left (cubeVertex a b c s).left
      (fun j => cubeRefinement_le (R := R) a b c j s) h l).trans
      (pullAcross_congr C' eq l r)
  simp only [Cocycle.normalizedCubeOnRefinement, pullAcross_tensor, pullAcross_dual, term]


/-- A global cube trivialization pulls back to the independent-index atlas
of any slice, using the actual morphisms forming that slice. -/
def Cocycle.pullCubeTrivialization (C : Cocycle R) (a b c : T ⟶ X) (f : W ⟶ T)
    (e : FrameIso (C.normalizedCubeOnRefinement a b c) ((C.normalizedCubeOnRefinement a b c).pow 0)) :
    FrameIso (C.normalizedCubeOnRefinement (f ≫ a) (f ≫ b) (f ≫ c))
      ((C.normalizedCubeOnRefinement (f ≫ a) (f ≫ b) (f ≫ c)).pow 0) := by
  let B := C.normalizedCubeOnRefinement a b c
  let h (j : (Bool × Bool × Bool) → I) := (cubeRefinement_precomp (R := R) f a b c j).le
  let p := C.normalizedCube_pullback a b c f
  let last := (pullAcross_pow B f.left h 0).trans (congrArg (fun E => E.pow 0) p)
  exact ((FrameIso.ofEq p.symm).comp (e.pullAcross f.left h)).comp (FrameIso.ofEq last)

/-- Restrict the cube on the triple product along the three specified maps. -/
def Cocycle.sliceCubeTrivialization (C : Cocycle R) (a b c : T ⟶ X)
    (e : FrameIso (C.normalizedCubeOnTripleRefinement)
      (C.normalizedCubeOnTripleRefinement.pow 0)) :
    FrameIso (C.normalizedCubeOnRefinement a b c) ((C.normalizedCubeOnRefinement a b c).pow 0) := by
  let f := lift (lift a b) c
  let a' := fst (X ⊗ X) X ≫ fst X X
  let b' := fst (X ⊗ X) X ≫ snd X X
  let c' := snd (X ⊗ X) X
  have ea : f ≫ a' = a := by simp [f,a',← Category.assoc]
  have eb : f ≫ b' = b := by simp [f,b',← Category.assoc]
  have ec : f ≫ c' = c := by simp [f,c']
  have h := C.pullCubeTrivialization a' b' c' f e
  rwa [ea, eb, ec] at h

/-- A constant vertex is trivial on the very same sliced cube atlas,
even when its index varies from chart to chart. -/
def cubeRefinement_constantTerm (C : Cocycle R) (cover : ⊤ ≤ iSup R) (a b c : T ⟶ X)
    (s : Bool × Bool × Bool) {k : Type} [Field k] (o : Spec (.of k) ⟶ X.left)
    (f : T.left ⟶ Spec (.of k)) (e : (cubeVertex a b c s).left = f ≫ o) :
    FrameIso (cubeRefinement_term C a b c s) ((cubeRefinement_term C a b c s).pow 0) := by
  let j (i : (Bool × Bool × Bool) → I) := i s
  let h (i : (Bool × Bool × Bool) → I) := cubeRefinement_le (R := R) a b c i s
  let h' (i : (Bool × Bool × Bool) → I) :
      cubeRefinement (R := R) a b c i ≤ (f ≫ o) ⁻¹ᵁ R (j i) := e ▸ h i
  let eq := pullAcross_congr (C.reindex j) e h h'
  exact ((FrameIso.ofEq eq).comp (C.trivialize_constant_pullback cover o f j h')).comp
    (FrameIso.ofEq (congrArg (fun B => B.pow 0) eq.symm))


/-- At the indicated sum of the two variables, take the difference between
adding the fixed third coordinate and leaving it out. -/
def cubeSliceDifference (C : Cocycle R) (a b c : T ⟶ X) (i j : Bool) :
    Cocycle (cubeRefinement (R := R) a b c) :=
  (cubeRefinement_term C a b c (i,j,true)).tensor
    (cubeRefinement_term C a b c (i,j,false)).dual

private theorem cube_ratio {G : Type*} [CommGroup G] (u v P Q e f s s' t t' : G)
    (h : u * (P * (e / f) * Q⁻¹) = v) (he : s*e = s') (hf : t*f = t') :
    (u * (t/s)) * P = (v * (t'/s')) * Q := by
  rw [← h, ← he, ← hf]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  calc
    _ = (((u * (t * s⁻¹)) * P) * (e * e⁻¹)) * ((f⁻¹ * f) * (Q⁻¹ * Q)) := by
      rw [mul_inv_cancel, inv_mul_cancel, inv_mul_cancel, one_mul, mul_one, mul_one]
      simp only [mul_left_comm, mul_comm]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem cube_rearrange {G : Type*} [CommGroup G] (a b c d e f g h : G) :
    (a*b*c*d)* (e*f*g*h)⁻¹ = (a/e)* (d/h) * ((f/b)*(g/c))⁻¹ := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]

private abbrev cubeProduct {Y : Scheme} {P : Type} {U : P → Y.Opens}
    (F : (Bool × Bool × Bool) → Cocycle U) : Cocycle U :=
  ((((F (true,true,true)).tensor (F (true,false,false))).tensor (F (false,true,false))).tensor
    (F (false,false,true))).tensor
      (((((F (true,true,false)).tensor (F (true,false,true))).tensor (F (false,true,true))).tensor
        (F (false,false,false))).dual)

private abbrev cubeDifference {Y : Scheme} {P : Type} {U : P → Y.Opens}
    (F : (Bool × Bool × Bool) → Cocycle U) (i j : Bool) : Cocycle U :=
  (F (i,j,true)).tensor (F (i,j,false)).dual

private def multiplyDifferenceFrames {Y : Scheme} {J : Type} {U : J → Y.Opens}
    (F : (Bool × Bool × Bool) → Cocycle U)
    (K : FrameIso (cubeProduct F) ((cubeProduct F).pow 0))
    (E : FrameIso (F (false,false,true)) ((F (false,false,true)).pow 0))
    (O : FrameIso (F (false,false,false)) ((F (false,false,false)).pow 0)) :
    FrameIso (cubeDifference F true true) ((cubeDifference F true false).tensor (cubeDifference F false true)) := by
  refine ⟨fun i => K.unit i * (O.unit i / E.unit i), fun i j => ?_⟩
  let P := cubeDifference F true true
  let Q := (cubeDifference F true false).tensor (cubeDifference F false true)
  let ct := (F (false,false,true)).transition i j
  let co := (F (false,false,false)).transition i j
  have h := K.overlap i j
  have he := E.overlap i j
  have ho := O.overlap i j
  simp only [Cocycle.pow, pow_zero, mul_one] at h he ho
  have re : (cubeProduct F).transition i j =
      P.transition i j * (ct / co) * (Q.transition i j)⁻¹ := by
    simpa only [cubeProduct, P, Q, ct, co, cubeDifference, Cocycle.tensor, Cocycle.dual, div_eq_mul_inv]
      using cube_rearrange ((F (true,true,true)).transition i j) ((F (true,false,false)).transition i j)
        ((F (false,true,false)).transition i j) ct ((F (true,true,false)).transition i j)
        ((F (true,false,true)).transition i j) ((F (false,true,true)).transition i j) co
  rw [re] at h
  simp only [map_mul, map_div]
  exact cube_ratio _ _ (P.transition i j) (Q.transition i j) ct co _ _ _ _ h he ho

/-- On the actual slice with fixed third coordinate, a trivialization of
the cube yields multiplicativity of the difference bundle. Both constant
lines are removed using their own local frames at the given points. -/
def Cocycle.cubeSlice_multiplicative (C : Cocycle R) (cover : ⊤ ≤ iSup R) (a b c : T ⟶ X)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    {k : Type} [Field k] (o x : Spec (.of k) ⟶ X.left) (f : T.left ⟶ Spec (.of k))
    (ho : (1 : T ⟶ X).left = f ≫ o) (hx : c.left = f ≫ x) :
    FrameIso (cubeSliceDifference C a b c true true)
      ((cubeSliceDifference C a b c true false).tensor (cubeSliceDifference C a b c false true)) := by
  let F := cubeRefinement_term C a b c
  let K : FrameIso (cubeProduct F) ((cubeProduct F).pow 0) := C.sliceCubeTrivialization a b c cube
  let E : FrameIso (F (false,false,true)) ((F (false,false,true)).pow 0) :=
    cubeRefinement_constantTerm C cover a b c (false,false,true) x f (by simpa [cubeVertex] using hx)
  let O : FrameIso (F (false,false,false)) ((F (false,false,false)).pow 0) :=
    cubeRefinement_constantTerm C cover a b c (false,false,false) o f (by simpa [cubeVertex] using ho)
  exact multiplyDifferenceFrames F K E O

section GeometricSlices

variable {A : Variety} [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {U : I → A.left.Opens}

/-- Restrict the same cube to two geometric test maps and one lifted
point. The resulting frame comparison is the addition law for its
translation-difference bundle. -/
def Cocycle.geometricDifference_add (C : Cocycle U) (cover : ⊤ ≤ iSup U)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (a b : baseObject A ⟶ A) (x : Points A) :
    FrameIso (cubeSliceDifference C a b (baseMap A ≫ x.toMul) true true)
      ((cubeSliceDifference C a b (baseMap A ≫ x.toMul) true false).tensor
        (cubeSliceDifference C a b (baseMap A ≫ x.toMul) false true)) := by
  have h : baseMap A ≫ (1 : geometricPoint ⟶ A) = (1 : baseObject A ⟶ A) := MonObj.comp_one _
  exact C.cubeSlice_multiplicative cover a b (baseMap A ≫ x.toMul) cube
    ((1 : geometricPoint ⟶ A).left) x.toMul.left (projection A)
    (congrArg (fun g : baseObject A ⟶ A => g.left) h.symm) rfl


/-- The actual mixed translation vertices on the geometric base. -/
theorem geometricTranslation_cubeVertex (x y : Points A) (i j k : Bool) :
    (cubeVertex (universal A) (baseMap A ≫ y.toMul) (baseMap A ≫ x.toMul) (i,j,k)).left =
      if i then
        translateG A ((if j then y else 0) + (if k then x else 0)) ≫ forgetBase A
      else
        projection A ≫ ((if j then y else 0) + (if k then x else 0) : Points A).toMul.left := by
  have sum_left (z : Points A) :
      translateG A z ≫ forgetBase A = (universal A * (baseMap A ≫ z.toMul)).left := by
    change affineMap A 1 z ≫ forgetBase A = _
    rw [show affineMap A 1 z ≫ forgetBase A = (affinePoint A 1 z).left from
      CategoryTheory.Limits.pullback.lift_fst _ _ _]
    rw [affinePoint, pow_one]
  have left_mul (u v : geometricPoint ⟶ A) :
      (baseMap A ≫ u) * (baseMap A ≫ v) = baseMap A ≫ (u*v) :=
    (MonObj.comp_mul (baseMap A) u v).symm
  have left_const (u : geometricPoint ⟶ A) :
      (baseMap A ≫ u).left = projection A ≫ u.left := rfl
  have left_unit : (1 : baseObject A ⟶ A).left = projection A ≫ (1 : geometricPoint ⟶ A).left :=
    (congrArg (fun g : baseObject A ⟶ A => g.left) (MonObj.comp_one (baseMap A))).symm.trans (left_const _)
  cases i <;> cases j <;> cases k <;>
    simp [cubeVertex, sum_left, mul_assoc, left_mul, left_const, left_unit]


/-- The vertices in the repeated-addition slice are the actual
multiplication maps and their translates by the fixed point. -/
theorem geometricPower_cubeVertex (m : ℕ) (x : Points A) (i j k : Bool) :
    cubeVertex (affinePoint A m 0) (universal A) (baseMap A ≫ x.toMul) (i,j,k) =
      affinePoint A ((if i then m else 0) + (if j then 1 else 0)) (if k then x else 0) := by
  cases i <;> cases j <;> cases k <;>
    simp [cubeVertex, affinePoint, pow_add, MonObj.comp_one, mul_assoc]

end GeometricSlices

end CubeBaseChange


section RefinementGluing

private theorem pullAcrossUnit_id {X : Scheme} {U V : X.Opens} (h : V ≤ U) (u : Γ(X,U)ˣ) :
    pullAcrossUnit (𝟙 X) h u = restrict h u := by
  apply Units.ext
  change ((𝟙 X : X ⟶ X).appLE U V h) u.val = (X.presheaf.map (homOfLE h).op) u.val
  have e : (𝟙 X : X ⟶ X).appLE U V h =
      (X.presheaf.map (homOfLE h).op) := by
    unfold Scheme.Hom.appLE
    rw [Scheme.Hom.id_app]
    exact Category.id_comp _
  exact congrArg (fun g : Γ(X,U) ⟶ Γ(X,V) => g u.val) e

private def transOn (C : Cocycle U) (i j : I) {O : X.Opens}
    (hi : O ≤ U i) (hj : O ≤ U j) : Γ(X,O)ˣ :=
  restrict (le_inf hi hj) (C.transition i j)

private theorem transOn_mul (C : Cocycle U) (i j k : I) {O : X.Opens}
    (hi : O ≤ U i) (hj : O ≤ U j) (hk : O ≤ U k) :
    transOn C i j hi hj * transOn C j k hj hk = transOn C i k hi hk :=
  transition_on C i j k hi hj hk

private theorem merge_coordinate {G : Type*} [CommGroup G] (ea eb ca cb cab da db dab : G)
    (hc : ca*cab = cb) (hd : da*dab = db) (he : ea*cab = eb*dab) :
    ea*da/ca = eb*db/cb := by
  rw [← hc, ← hd, div_eq_div_iff_mul_eq_mul]
  calc
    _ = (ea*cab)*(da*ca) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl


private theorem refinement_overlap {J : Type} {W : J → X.Opens} {C D : Cocycle U}
    (j : J → I) (h : ∀ a, W a ≤ (𝟙 X) ⁻¹ᵁ (U ∘ j) a)
    (e : FrameIso ((C.reindex j).pullAcross (𝟙 X) h) ((D.reindex j).pullAcross (𝟙 X) h))
    (a b : J) {T : X.Opens} (ta : T ≤ W a) (tb : T ≤ W b) :
    restrict ta (e.unit a) * transOn C (j a) (j b) (ta.trans (h a)) (tb.trans (h b)) =
      restrict tb (e.unit b) * transOn D (j a) (j b) (ta.trans (h a)) (tb.trans (h b)) := by
  let r : W a ⊓ W b ≤ U (j a) ⊓ U (j b) := inf_le_inf (h a) (h b)
  let l := restrict (inf_le_left : W a ⊓ W b ≤ W a) (e.unit a)
  let t := restrict (inf_le_right : W a ⊓ W b ≤ W b) (e.unit b)
  have eq : l * pullAcrossUnit (𝟙 X) r (C.transition (j a) (j b)) =
      t * pullAcrossUnit (𝟙 X) r (D.transition (j a) (j b)) := e.overlap a b
  have e' : l * restrict r (C.transition (j a) (j b)) = t * restrict r (D.transition (j a) (j b)) :=
    (congrArg (l * ·) (pullAcrossUnit_id r _)).symm.trans
      (eq.trans (congrArg (t * ·) (pullAcrossUnit_id r _)))
  simpa only [l, t, map_mul, restrict_comp, transOn] using congrArg (restrict (le_inf ta tb)) e'

/-- Glue a frame comparison given on a covering refinement to the original
charts. The local units are transported using the original mixed transitions. -/
def FrameIso.descendRefinement {J : Type} {W : J → X.Opens} {C D : Cocycle U}
    (j : J → I) (h : ∀ a, W a ≤ (𝟙 X) ⁻¹ᵁ (U ∘ j) a) (cover : ⊤ ≤ iSup W)
    (e : FrameIso ((C.reindex j).pullAcross (𝟙 X) h) ((D.reindex j).pullAcross (𝟙 X) h)) :
    FrameIso C D := by
  let coord (i : I) (a : J) {T : X.Opens} (ti : T ≤ U i) (ta : T ≤ W a) :=
    restrict ta (e.unit a) * transOn D i (j a) ti (ta.trans (h a)) /
      transOn C i (j a) ti (ta.trans (h a))
  have coord_res (i : I) (a : J) {T L : X.Opens} (r : L ≤ T) (ti : T ≤ U i) (ta : T ≤ W a) :
      restrict r (coord i a ti ta) = coord i a (r.trans ti) (r.trans ta) := by
    simp only [coord, transOn, map_div, map_mul, restrict_comp]
  have glue (i : I) : ∃ u : Γ(X,U i)ˣ, ∀ a,
      restrict (inf_le_left : U i ⊓ W a ≤ U i) u = coord i a inf_le_left inf_le_right := by
    apply glueUnitsOn (fun a => U i ⊓ W a) (fun _ => inf_le_left) (cover_inter cover _) _
    intro a b
    rw [coord_res, coord_res]
    let T := (U i ⊓ W a) ⊓ (U i ⊓ W b)
    let ti : T ≤ U i := inf_le_left.trans inf_le_left
    let ta : T ≤ W a := inf_le_left.trans inf_le_right
    let tb : T ≤ W b := inf_le_right.trans inf_le_right
    exact merge_coordinate _ _ _ _ _ _ _ _
      (transOn_mul C i (j a) (j b) ti (ta.trans (h a)) (tb.trans (h b)))
      (transOn_mul D i (j a) (j b) ti (ta.trans (h a)) (tb.trans (h b)))
      (refinement_overlap j h e a b ta tb)
  let unit (i : I) := (glue i).choose
  have spec (i : I) (a : J) {T : X.Opens} (ti : T ≤ U i) (ta : T ≤ W a) :
      restrict ti (unit i) = coord i a ti ta := by
    let r : T ≤ U i ⊓ W a := le_inf ti ta
    exact ((restrict_comp inf_le_left r _).symm.trans (congrArg (restrict r) ((glue i).choose_spec a))).trans
      (coord_res i a r _ _)
  refine ⟨unit, fun i k => ?_⟩
  apply units_ext_on (U := W) cover
  intro a
  let T := (U i ⊓ U k) ⊓ W a
  let ti : T ≤ U i := inf_le_left.trans inf_le_left
  let tk : T ≤ U k := inf_le_left.trans inf_le_right
  let ta : T ≤ W a := inf_le_right
  simp only [map_mul, restrict_comp]
  rw [show restrict ti (unit i) = coord i a ti ta from spec i a ti ta,
    show restrict tk (unit k) = coord k a tk ta from spec k a tk ta]
  change (restrict ta (e.unit a) * transOn D i (j a) ti (ta.trans (h a)) /
    transOn C i (j a) ti (ta.trans (h a))) * transOn C i k ti tk =
      (restrict ta (e.unit a) * transOn D k (j a) tk (ta.trans (h a)) /
        transOn C k (j a) tk (ta.trans (h a))) * transOn D i k ti tk
  rw [← transOn_mul C i k (j a) ti tk (ta.trans (h a)),
    ← transOn_mul D i k (j a) ti tk (ta.trans (h a))]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  ac_rfl

end RefinementGluing


section LabeledCube

open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory

private abbrev Vertex := Bool × Bool × Bool

variable {S : Scheme} {T X : Over S} [GrpObj X]
variable {R : I → X.left.Opens} {J : Type} {V : J → T.left.Opens}

private def labeledTerm (C : Cocycle R) (a b c : T ⟶ X) (j : J → Vertex → I)
    (h : ∀ s i, V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j i s)) (s : Vertex) : Cocycle V :=
  (C.reindex fun i => j i s).pullAcross (cubeVertex a b c s).left (h s)

private theorem cubeProduct_pullAcross {Y Z : Scheme} {P : Type} {U : P → Y.Opens} {W : P → Z.Opens}
    (B : Vertex → Cocycle U) (f : Z ⟶ Y) (h : ∀ i, W i ≤ f ⁻¹ᵁ U i) :
    (cubeProduct B).pullAcross f h = cubeProduct (fun s => (B s).pullAcross f h) := by
  simp only [cubeProduct, pullAcross_tensor, pullAcross_dual]

private theorem labeledCube_le (a b c : T ⟶ X) (j : J → Vertex → I)
    (h : ∀ s i, V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j i s)) (i : J) :
    V i ≤ (𝟙 T.left) ⁻¹ᵁ (cubeRefinement (R := R) a b c ∘ j) i := by
  change V i ≤ Finset.univ.inf (fun s => (cubeVertex a b c s).left ⁻¹ᵁ R (j i s))
  exact Finset.le_inf (fun s _ => h s i)

private theorem labeledCube_pullback (C : Cocycle R) (a b c : T ⟶ X) (j : J → Vertex → I)
    (h : ∀ s i, V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j i s)) :
    ((C.normalizedCubeOnRefinement a b c).reindex j).pullAcross (𝟙 T.left) (labeledCube_le a b c j h) =
      cubeProduct (labeledTerm C a b c j h) := by
  let idT : T.left ⟶ T.left := 𝟙 _
  let hv := labeledCube_le a b c j h
  have term (s : Vertex) :
      ((cubeRefinement_term C a b c s).reindex j).pullAcross idT hv = labeledTerm C a b c j h s := by
    let B := C.reindex (fun i => j i s)
    let m := (cubeVertex a b c s).left
    exact (pullAcross_comp B idT m (fun i => cubeRefinement_le (R := R) a b c (j i) s) hv (h s)).trans
      (pullAcross_congr B (Category.id_comp m) (h s) (h s))
  let P (s : Vertex) := (cubeRefinement_term C a b c s).reindex j
  exact (cubeProduct_pullAcross P idT hv).trans (congrArg cubeProduct (funext term))

private def labeledCubeFrame (C : Cocycle R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (a b c : T ⟶ X) (j : J → Vertex → I)
    (h : ∀ s i, V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j i s)) :
    FrameIso (cubeProduct (labeledTerm C a b c j h)) ((cubeProduct (labeledTerm C a b c j h)).pow 0) := by
  let idT : T.left ⟶ T.left := 𝟙 _
  let hv := labeledCube_le a b c j h
  let K₀ := (C.normalizedCubeOnRefinement a b c).reindex j
  have eq := labeledCube_pullback C a b c j h
  let e : FrameIso (K₀.pullAcross idT hv) ((K₀.pow 0).pullAcross idT hv) :=
    ((C.sliceCubeTrivialization a b c cube).reindex j).pullAcross idT hv
  exact ((FrameIso.ofEq eq.symm).comp e).comp (FrameIso.ofEq
    ((pullAcross_pow K₀ idT hv 0).trans (congrArg (fun B => B.pow 0) eq)))

private def labeledConstantFrame (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (a b c : T ⟶ X) (j : J → Vertex → I)
    (h : ∀ s i, V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j i s)) (s : Vertex)
    {k : Type} [Field k] (o : Spec (.of k) ⟶ X.left) (f : T.left ⟶ Spec (.of k))
    (e : (cubeVertex a b c s).left = f ≫ o) :
    FrameIso (labeledTerm C a b c j h s) ((labeledTerm C a b c j h s).pow 0) := by
  let l (i : J) := j i s
  let h' (i : J) : V i ≤ (f ≫ o) ⁻¹ᵁ R (l i) := e ▸ h s i
  let eq := pullAcross_congr (C.reindex l) e (h s) h'
  exact ((FrameIso.ofEq eq).comp (C.trivialize_constant_pullback cover o f l h')).comp
    (FrameIso.ofEq (congrArg (fun B => B.pow 0) eq.symm))

end LabeledCube


section CubeInvariance

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {R : I → A.left.Opens} {J : Type} {V : J → (baseExt A).Opens}
variable {K : AddSubgroup (Points A)}

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem pullAcross_id (D : Cocycle V) :
    D.pullAcross (𝟙 (baseExt A)) (fun _ => le_rfl) = D := by
  apply cocycle_ext
  intro i j
  exact pullAcrossUnit_id le_rfl _ |>.trans (by
    apply Units.ext
    change (((baseExt A).presheaf.map (𝟙 (Opposite.op (V i ⊓ V j))))) (D.transition i j).val = _
    exact congrArg (fun g : Γ(baseExt A,V i ⊓ V j) ⟶ Γ(baseExt A,V i ⊓ V j) =>
      g (D.transition i j).val) (CategoryTheory.Functor.map_id _ _))

private theorem translated_difference_as_tensor (B : Cocycle V)
    (stable : ∀ (x : K) i, V i ≤ (translateG A x) ⁻¹ᵁ V i) (x y : K) :
    (B.translationDifference stable x).pull (translateG A y) (stable y) =
      (B.pull (translateG A (y+x : K)) (stable (y+x))).tensor
        (B.pull (translateG A y) (stable y)).dual := by
  apply cocycle_ext
  intro i j
  simp only [Cocycle.translationDifference, Cocycle.tensor, Cocycle.dual, Cocycle.pull, map_mul, map_inv]
  congr 1
  let u := B.transition i j
  let q := translateG A (y+x : K)
  let hq : V i ⊓ V j ≤ q ⁻¹ᵁ (V i ⊓ V j) :=
    fun _ h => ⟨stable (y+x) i h.1, stable (y+x) j h.2⟩
  have e : translateG A y ≫ translateG A x = 𝟙 _ ≫ q :=
    (translate_add A y x).trans (Category.id_comp q).symm
  exact (pullUnit_comp_eq e _ _ le_rfl hq u).trans
    ((pullAcrossUnit_id le_rfl (pullUnit q hq u)).trans (by
      apply Units.ext
      let O := V i ⊓ V j
      let v := pullUnit q hq u
      change ((baseExt A).presheaf.map (𝟙 (Opposite.op O))) v.val = v.val
      exact congrArg (fun g : Γ(baseExt A,O) ⟶ Γ(baseExt A,O) => g v.val)
        (CategoryTheory.Functor.map_id _ _)))

private theorem invariant_from_labeledTerms (B : Cocycle V)
    (stable : ∀ (x : K) i, V i ≤ (translateG A x) ⁻¹ᵁ V i) (x y : K)
    (F : Vertex → Cocycle V)
    (e : FrameIso (cubeDifference F true true)
      ((cubeDifference F true false).tensor (cubeDifference F false true)))
    (moving : ∀ j k : Bool, F (true,j,k) =
      B.pull (translateG A ((if j then y else 0) + (if k then x else 0) : K))
        (stable ((if j then y else 0) + (if k then x else 0))))
    (still : ∀ (j k : Bool) (i l : J), (F (false,j,k)).transition i l = 1) :
    Nonempty (FrameIso ((B.translationDifference stable x).pull (translateG A y) (stable y))
      (B.translationDifference stable x)) := by
  let z (j k : Bool) : K := (if j then y else 0) + (if k then x else 0)
  let move (t : K) : Cocycle V := B.pull (translateG A t) (stable t)
  have mt : move 0 = B :=
    (pullAcross_congr B (translate_zero A) (stable 0) (fun _ => le_rfl)).trans (pullAcross_id B)
  have sum_eq : F (true,true,true) = move (y+x) :=
    (moving true true).trans (congrArg move (show z true true = y+x by simp [z]))
  have y_eq : F (true,true,false) = move y :=
    (moving true false).trans (congrArg move (show z true false = y by simp [z]))
  have x_eq : F (true,false,true) = move x :=
    (moving false true).trans (congrArg move (show z false true = x by simp [z]))
  have zero_eq : F (true,false,false) = B :=
    (moving false false).trans ((congrArg move (show z false false = 0 by simp [z])).trans mt)
  have src : (B.translationDifference stable x).pull (translateG A y) (stable y) = cubeDifference F true true :=
    (translated_difference_as_tensor B stable x y).trans
      (congrArg₂ Cocycle.tensor sum_eq.symm (congrArg Cocycle.dual y_eq.symm))
  have dst : (cubeDifference F true false).tensor (cubeDifference F false true) =
      B.translationDifference stable x := by
    apply cocycle_ext
    intro i j
    change ((F (true,false,true)).transition i j * ((F (true,false,false)).transition i j)⁻¹) *
      ((F (false,true,true)).transition i j * ((F (false,true,false)).transition i j)⁻¹) =
      (move x).transition i j * (B.transition i j)⁻¹
    rw [x_eq, zero_eq, still, still, inv_one, mul_one, mul_one]
  refine ⟨⟨e.unit, fun i j => ?_⟩⟩
  have leftEq := congrArg (fun D : Cocycle V => D.transition i j) src
  have rightEq := congrArg (fun D : Cocycle V => D.transition i j) dst
  exact (congrArg (restrict inf_le_left (e.unit i) * ·) leftEq).trans
    ((e.overlap i j).trans (congrArg (restrict inf_le_right (e.unit j) * ·) rightEq))

/-- The two-translation slice yields the invariance isomorphism on the
specified stable charts of the original bundle. -/
theorem Cocycle.translationInvariant_fromCube (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (r : J → I) (h : ∀ i, V i ≤ (forgetBase A) ⁻¹ᵁ R (r i))
    (stable : ∀ (x : K) i, V i ≤ (translateG A x) ⁻¹ᵁ V i) (x y : K) :
    let B := (C.reindex r).pullAcross (forgetBase A) h
    Nonempty (FrameIso ((B.translationDifference stable x).pull (translateG A y) (stable y))
      (B.translationDifference stable x)) := by
  let a := universal A
  let b := baseMap A ≫ (y : Points A).toMul
  let c := baseMap A ≫ (x : Points A).toMul
  let B := (C.reindex r).pullAcross (forgetBase A) h
  let z (j k : Bool) : K := (if j then y else 0) + (if k then x else 0)
  have zval (i j : Bool) : (z i j : Points A) =
      (if i then (y : Points A) else 0) + (if j then (x : Points A) else 0) := by
    cases i <;> cases j <;> rfl
  let o : Spec (.of Closure) := default
  have atPoint (j k : Bool) : ∃ l, (z j k : Points A).toMul.left o ∈ R l :=
    Opens.mem_iSup.mp (cover (show (z j k : Points A).toMul.left o ∈ (⊤ : A.left.Opens) from trivial))
  choose label memLabel using atPoint
  let tags (i : J) (s : Vertex) : I := if s.1 then r i else label s.2.1 s.2.2
  have constant (j k : Bool) :
      (cubeVertex a b c (false,j,k)).left = projection A ≫ (z j k : Points A).toMul.left := by
    simpa only [a,b,c,zval,Bool.false_eq_true,if_false]
      using geometricTranslation_cubeVertex (x : Points A) y false j k
  have variableMap (j k : Bool) :
      (cubeVertex a b c (true,j,k)).left = translateG A (z j k) ≫ forgetBase A := by
    simpa only [a,b,c,zval,if_true,Bool.coe_true]
      using geometricTranslation_cubeVertex (x : Points A) y true j k
  have full (s : Vertex) (i : J) : V i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (tags i s) := by
    obtain ⟨l,j,k⟩ := s
    cases l
    · intro q _
      change (cubeVertex a b c (false,j,k)).left q ∈ R (label j k)
      rw [constant]
      change (z j k : Points A).toMul.left (projection A q) ∈ R (label j k)
      rw [Subsingleton.elim (projection A q) o]
      exact memLabel j k
    · change V i ≤ (cubeVertex a b c (true,j,k)).left ⁻¹ᵁ R (r i)
      rw [variableMap, Scheme.Hom.comp_preimage]
      exact (stable (z j k) i).trans ((translateG A (z j k)).preimage_mono (h i))
  let F : Vertex → Cocycle V := labeledTerm C a b c tags full
  let cr := labeledCubeFrame C cube a b c tags full
  let ce := labeledConstantFrame C cover a b c tags full (false,false,true)
    (z false true : Points A).toMul.left (projection A) (constant false true)
  let co := labeledConstantFrame C cover a b c tags full (false,false,false)
    (z false false : Points A).toMul.left (projection A) (constant false false)
  let e : FrameIso (cubeDifference F true true)
      ((cubeDifference F true false).tensor (cubeDifference F false true)) := multiplyDifferenceFrames F cr ce co
  have moving (j k : Bool) : F (true,j,k) = B.pull (translateG A (z j k : K)) (stable (z j k)) := by
    let M := translateG A (z j k : K)
    let q (i : J) : V i ≤ (M ≫ forgetBase A) ⁻¹ᵁ R (r i) := (stable (z j k) i).trans (M.preimage_mono (h i))
    exact (pullAcross_congr (C.reindex r) (variableMap j k) (full (true,j,k)) q).trans
      (pullAcross_comp (C.reindex r) M (forgetBase A) h (stable (z j k)) q).symm
  have still (j k : Bool) (i l : J) : (F (false,j,k)).transition i l = 1 := by
    change pullAcrossUnit _ _ (C.transition (label j k) (label j k)) = 1
    rw [C.transition_self, map_one]
  exact invariant_from_labeledTerms (V := V) B stable x y F e moving still

end CubeInvariance


section CubeMultiplication

private def FrameIso.dualFromFrames {B D : Cocycle U} (f : FrameIso B D) :
    FrameIso B.dual D.dual where
  unit i := (f.unit i)⁻¹
  overlap i j := by
    simp only [Cocycle.dual, map_inv]
    simpa only [mul_inv_rev, mul_comm] using congrArg Inv.inv (f.overlap i j)

private def FrameIso.powFrames {B D : Cocycle U} (f : FrameIso B D) (n : ℕ) :
    FrameIso (B.pow n) (D.pow n) where
  unit i := f.unit i ^ n
  overlap i j := by
    simpa only [Cocycle.pow, map_pow, ← mul_pow] using
      congrArg (fun v : Γ(X,U i ⊓ U j)ˣ => v ^ n) (f.overlap i j)

private theorem tensorPowSucc (D : Cocycle U) (n : ℕ) :
    (D.pow n).tensor D = D.pow (n+1) := by
  apply cocycle_ext
  intro i j
  exact (pow_succ _ n).symm

private abbrev PowerVertex (m : ℕ) := Fin (m+1) × Bool

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {R : I → A.left.Opens} {J : Type} {V : J → (baseExt A).Opens}

private abbrev powerVertexMap {m : ℕ} (x : Points A) (v : PowerVertex m) :
    baseExt A ⟶ A.left :=
  (affinePoint A v.1.val (if v.2 then x else 0)).left

private def powerChart (m : ℕ) (x : Points A) (q : J × (PowerVertex m → I)) : (baseExt A).Opens :=
  V q.1 ⊓ (Finset.univ.inf fun v => powerVertexMap x v ⁻¹ᵁ R (q.2 v))

private theorem powerChart_le (m : ℕ) (x : Points A) (q : J × (PowerVertex m → I)) (v : PowerVertex m) :
    powerChart (V := V) (R := R) m x q ≤ powerVertexMap x v ⁻¹ᵁ R (q.2 v) :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ v))

private theorem powerChart_cover (m : ℕ) (x : Points A) (c₁ : ⊤ ≤ iSup V) (c₂ : ⊤ ≤ iSup R) :
    ⊤ ≤ iSup (powerChart (V := V) (R := R) m x) := by
  intro q hq
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (c₁ hq)
  have ex (v : PowerVertex m) : ∃ l, powerVertexMap x v q ∈ R l :=
    Opens.mem_iSup.mp (c₂ (show powerVertexMap x v q ∈ (⊤ : A.left.Opens) from trivial))
  choose j hj using ex
  exact Opens.mem_iSup.mpr ⟨(i,j),hi,(mem_open_inf _ _ _).mpr (fun v _ => hj v)⟩

private def powerTerm (C : Cocycle R) (m : ℕ) (x : Points A) (v : PowerVertex m) :
    Cocycle (powerChart (V := V) (R := R) m x) :=
  (C.reindex fun q => q.2 v).pullAcross (powerVertexMap x v) (fun q => powerChart_le m x q v)

private abbrev powerDifference (C : Cocycle R) (m : ℕ) (x : Points A) (k : Fin (m+1)) :
    Cocycle (powerChart (V := V) (R := R) m x) :=
  (powerTerm C m x (k,true)).tensor (powerTerm C m x (k,false)).dual

private def powerVertexStep {m k : ℕ} (hk : k+1 ≤ m) (s : Vertex) : PowerVertex m :=
  (⟨(if s.1 then k else 0) + (if s.2.1 then 1 else 0), by
    have hi : (if s.1 then k else 0) ≤ k := by split <;> omega
    have hj : (if s.2.1 then 1 else 0) ≤ 1 := by split <;> omega
    omega⟩, s.2.2)

private theorem powerTerm_map {m k : ℕ} (hk : k+1 ≤ m) (x : Points A) (s : Vertex) :
    (cubeVertex (affinePoint A k 0) (universal A) (baseMap A ≫ x.toMul) s).left =
      powerVertexMap x (powerVertexStep hk s) := by
  obtain ⟨a,b,c⟩ := s
  exact congrArg (fun f : baseObject A ⟶ A => f.left) (geometricPower_cubeVertex k x a b c)

private def constantPowerTerm (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (m : ℕ) (x : Points A) (b : Bool) :
    FrameIso (powerTerm (V := V) C m x (0,b)) ((powerTerm (V := V) C m x (0,b)).pow 0) := by
  let v : PowerVertex m := (0,b)
  let j (q : J × (PowerVertex m → I)) := q.2 v
  let u := (if b then x else 0 : Points A).toMul.left
  have eq : powerVertexMap x v = projection A ≫ u := by
    have h : affinePoint A 0 (if b then x else 0) = baseMap A ≫ (if b then x else 0 : Points A).toMul := by
      simp only [affinePoint, pow_zero, one_mul]
    exact congrArg (fun q : baseObject A ⟶ A => q.left) h
  let e := pullAcross_congr (C.reindex j) eq (fun q => powerChart_le (V := V) m x q v)
    (fun q => eq ▸ powerChart_le (V := V) m x q v)
  exact ((FrameIso.ofEq e).comp (C.trivialize_constant_pullback cover u (projection A) j _)).comp
    (FrameIso.ofEq (congrArg (fun D => D.pow 0) e.symm))

private def cubePowerStep (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (m k : ℕ) (hk : k+1 ≤ m) (x : Points A) :
    FrameIso (powerDifference (V := V) C m x ⟨k+1, by omega⟩)
      ((powerDifference (V := V) C m x ⟨k, by omega⟩).tensor (powerDifference (V := V) C m x ⟨1, by omega⟩)) := by
  let a := affinePoint A k 0
  let b := universal A
  let c := baseMap A ≫ x.toMul
  let j (q : J × (PowerVertex m → I)) (s : Vertex) := q.2 (powerVertexStep hk s)
  let h (s : Vertex) (q : J × (PowerVertex m → I)) :
      powerChart (V := V) (R := R) m x q ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j q s) :=
    (powerTerm_map hk x s).symm ▸ powerChart_le m x q (powerVertexStep hk s)
  let F := labeledTerm C a b c j h
  let G (s : Vertex) := powerTerm (V := V) C m x (powerVertexStep hk s)
  have term (s : Vertex) : F s = G s :=
    pullAcross_congr (C.reindex fun q => j q s) (powerTerm_map hk x s) (h s)
      (fun q => powerChart_le m x q (powerVertexStep hk s))
  let e := labeledCubeFrame C cube a b c j h
  have eq := congrArg cubeProduct (funext term)
  let e' := ((FrameIso.ofEq eq.symm).comp e).comp (FrameIso.ofEq (congrArg (fun B => B.pow 0) eq))
  exact multiplyDifferenceFrames G e' (constantPowerTerm C cover m x true) (constantPowerTerm C cover m x false)

private def cubePowerIterate (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (m : ℕ) (hm : 0 < m) (x : Points A) :
    ∀ (k : ℕ) (hk : k ≤ m),
      FrameIso (powerDifference (V := V) C m x ⟨k, by omega⟩)
        ((powerDifference (V := V) C m x ⟨1, by omega⟩).pow k)
  | 0, _ => by
    let e := (constantPowerTerm (V := V) C cover m x true).tensor
      (constantPowerTerm (V := V) C cover m x false).dualFromFrames
    refine e.comp (FrameIso.ofEq ?_)
    apply cocycle_ext
    intro i j
    simp only [Cocycle.pow, Cocycle.tensor, Cocycle.dual, pow_zero, inv_one, mul_one]
  | k+1, hk =>
    let e := cubePowerStep (V := V) C cover cube m k hk x
    let ih := cubePowerIterate C cover cube m hm x k (Nat.le_of_succ_le hk)
    (e.comp (ih.tensor (FrameIso.ofEq rfl))).comp (FrameIso.ofEq (tensorPowSucc _ k))


private theorem powerVertexMap_with_translation (k : ℕ) (x : Points A) :
    (affinePoint A k x).left = (affineMap A k 0 ≫ translateG A x) ≫ forgetBase A := by
  have e : affineMap A k 0 ≫ translateG A x = affineMap A k x := by
    apply ext_points A
    · rw [Category.assoc, affine_over, affine_over]
    · exact affine_over A k x
    · intro y
      rw [Scheme.Hom.comp_apply, affine_on_point, add_zero]
      simp only [translateG, affine_on_point, one_smul]
  rw [e]
  exact (CategoryTheory.Limits.pullback.lift_fst _ _ _).symm

private def compare_powerDifference (C : Cocycle R) (m : ℕ) (x : Points A)
    (k : Fin (m+1)) {O : J → (baseExt A).Opens} (l : J → I)
    (h : ∀ i, O i ≤ (forgetBase A) ⁻¹ᵁ R (l i))
    {K : AddSubgroup (Points A)} (xx : K) (co : (xx : Points A) = x)
    (s : ∀ (z : K) i, O i ≤ (translateG A z) ⁻¹ᵁ O i)
    (hf : ∀ i, V i ≤ (affineMap A k.val 0) ⁻¹ᵁ O i) :
    let B := (C.reindex l).pullAcross (forgetBase A) h
    let D := (B.translationDifference s xx).pull (affineMap A k.val 0) hf
    FrameIso ((D.reindex Prod.fst).pullAcross (𝟙 (baseExt A))
      (fun _ => inf_le_left)) (powerDifference (V := V) C m x k) := by
  let f := affineMap A k.val 0
  let tx := translateG A (xx : Points A)
  let Cr := C.reindex l
  let B := Cr.pullAcross (forgetBase A) h
  let W := powerChart (V := V) (R := R) m x
  let r (i : J × (PowerVertex m → I)) : W i ≤ V i.1 := inf_le_left
  let st (i : J) : O i ≤ (tx ≫ forgetBase A) ⁻¹ᵁ R (l i) :=
    (s xx i).trans (tx.preimage_mono (h i))
  have e₁ : B.pull tx (s xx) = Cr.pullAcross (tx ≫ forgetBase A) st :=
    pullAcross_comp Cr tx (forgetBase A) h (s xx) st
  let neg (i : J) : V i ≤ (f ≫ forgetBase A) ⁻¹ᵁ R (l i) :=
    (hf i).trans (f.preimage_mono (h i))
  let pos (i : J) : V i ≤ (f ≫ (tx ≫ forgetBase A)) ⁻¹ᵁ R (l i) :=
    (hf i).trans (f.preimage_mono (st i))
  let N := Cr.pullAcross (f ≫ forgetBase A) neg
  let P := Cr.pullAcross (f ≫ (tx ≫ forgetBase A)) pos
  have eqN : B.pull f hf = N := pullAcross_comp Cr f (forgetBase A) h hf neg
  have eqP : (B.pull tx (s xx)).pull f hf = P :=
    (congrArg (fun D : Cocycle O => D.pull f hf) e₁).trans
      (pullAcross_comp Cr f (tx ≫ forgetBase A) st hf pos)
  let D := (B.translationDifference s xx).pull f hf
  have eqD : D = P.tensor N.dual :=
    (pullAcross_tensor (B.pull tx (s xx)) B.dual f hf).trans
      (congrArg₂ Cocycle.tensor eqP ((pullAcross_dual B f hf).trans (congrArg Cocycle.dual eqN)))
  let idA : baseExt A ⟶ baseExt A := 𝟙 _
  let C' := C.reindex (l ∘ (Prod.fst : J × (PowerVertex m → I) → J))
  let mP := f ≫ (tx ≫ forgetBase A)
  let mN := f ≫ forgetBase A
  let hP (i : J × (PowerVertex m → I)) : W i ≤ mP ⁻¹ᵁ R (l i.1) := (r i).trans (pos i.1)
  let hN (i : J × (PowerVertex m → I)) : W i ≤ mN ⁻¹ᵁ R (l i.1) := (r i).trans (neg i.1)
  have rp : (P.reindex Prod.fst).pullAcross idA r = C'.pullAcross mP hP :=
    (pullAcross_comp C' idA mP (fun i => pos i.1) r hP).trans
      (pullAcross_congr C' (Category.id_comp mP) hP hP)
  have rn : (N.reindex Prod.fst).pullAcross idA r = C'.pullAcross mN hN :=
    (pullAcross_comp C' idA mN (fun i => neg i.1) r hN).trans
      (pullAcross_congr C' (Category.id_comp mN) hN hN)
  have rD : (D.reindex Prod.fst).pullAcross idA r =
      (C'.pullAcross mP hP).tensor (C'.pullAcross mN hN).dual := by
    refine (congrArg (fun E : Cocycle V => (E.reindex Prod.fst).pullAcross idA r) eqD).trans ?_
    change ((P.reindex Prod.fst).tensor (N.reindex Prod.fst).dual).pullAcross idA r = _
    exact (pullAcross_tensor _ _ idA r).trans
      (congrArg₂ Cocycle.tensor rp ((pullAcross_dual _ idA r).trans (congrArg Cocycle.dual rn)))
  have ep : powerVertexMap x (k,true) = mP := by
    change (affinePoint A k.val x).left = _
    exact (powerVertexMap_with_translation k.val x).trans (by rw [← co, Category.assoc])
  have en : powerVertexMap x (k,false) = mN := by
    exact (CategoryTheory.Limits.pullback.lift_fst _ _ _).symm
  let hp (q : J × (PowerVertex m → I)) : W q ≤ mP ⁻¹ᵁ R (q.2 (k,true)) :=
    ep ▸ powerChart_le m x q (k,true)
  let hn (q : J × (PowerVertex m → I)) : W q ≤ mN ⁻¹ᵁ R (q.2 (k,false)) :=
    en ▸ powerChart_le m x q (k,false)
  let cp := (C.compareAtlasPullbacks mP (l ∘ Prod.fst) (fun q : J × (PowerVertex m → I) => q.2 (k,true)) hP hp).comp
    (FrameIso.ofEq (pullAcross_congr (C.reindex fun q : J × (PowerVertex m → I) => q.2 (k,true)) ep.symm hp (fun q => powerChart_le m x q (k,true))))
  let cn := (C.compareAtlasPullbacks mN (l ∘ Prod.fst) (fun q : J × (PowerVertex m → I) => q.2 (k,false)) hN hn).comp
    (FrameIso.ofEq (pullAcross_congr (C.reindex fun q : J × (PowerVertex m → I) => q.2 (k,false)) en.symm hn (fun q => powerChart_le m x q (k,false))))
  exact (FrameIso.ofEq rD).comp (cp.tensor cn.dualFromFrames)

/-- The cube supplies the multiplication comparison on the exact charts.
We iterate its additive slices on a finite common refinement and glue
the resulting isomorphism back to the original multiplication charts. -/
def Cocycle.pullDifference_fromCube (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (m : ℕ) (hm : 0 < m) {O : J → (baseExt A).Opens}
    (l r : J → I) (h : ∀ i, O i ≤ (forgetBase A) ⁻¹ᵁ R (l i))
    (h' : ∀ i, V i ≤ (forgetBase A) ⁻¹ᵁ R (r i))
    (co : ⊤ ≤ iSup V) {K : AddSubgroup (Points A)} (x : K)
    (s : ∀ (z : K) i, O i ≤ (translateG A z) ⁻¹ᵁ O i)
    (t : ∀ (z : K) i, V i ≤ (translateG A z) ⁻¹ᵁ V i)
    (hf : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ O i) :
    let B := (C.reindex l).pullAcross (forgetBase A) h
    let D := (C.reindex r).pullAcross (forgetBase A) h'
    FrameIso ((B.translationDifference s x).pull (affineMap A m 0) hf)
      ((D.translationDifference t x).pow m) := by
  let W := powerChart (V := V) (R := R) m (x : Points A)
  let le (q : J × (PowerVertex m → I)) : W q ≤ (𝟙 (baseExt A)) ⁻¹ᵁ (V ∘ Prod.fst) q := inf_le_left
  let e := compare_powerDifference C m (x : Points A) ⟨m, Nat.lt_succ_self m⟩
    l h x rfl s hf
  let D := (C.reindex r).pullAcross (forgetBase A) h'
  let E := D.translationDifference t x
  let h₁ (i : J) : V i ≤ (affineMap A (⟨1, by omega⟩ : Fin (m+1)).val 0) ⁻¹ᵁ V i := by
    change V i ≤ (translateG A 0) ⁻¹ᵁ V i
    rw [translate_zero]
    exact le_rfl
  let q := compare_powerDifference C m (x : Points A) ⟨1, by omega⟩ r h' x rfl t h₁
  have idE : E.pull (affineMap A 1 0) h₁ = E :=
    (pullAcross_congr E (translate_zero A) h₁ (fun _ => le_rfl)).trans (pullAcross_id E)
  let eq := congrArg (fun B : Cocycle V => (B.reindex Prod.fst).pullAcross (𝟙 (baseExt A)) le) idE
  let q' := (FrameIso.ofEq eq.symm).comp q
  let power := cubePowerIterate (V := V) C cover cube m hm (x : Points A) m le_rfl
  let e' := ((e.comp power).comp (q'.powFrames m).symm).comp
    (FrameIso.ofEq (pullAcross_pow (E.reindex Prod.fst) (𝟙 (baseExt A)) le m).symm)
  exact FrameIso.descendRefinement Prod.fst le (powerChart_cover m (x : Points A) co cover) e'

end CubeMultiplication


section CubeFrobenius

open Betti

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable {R : I → A.left.Opens} {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable (C : Cocycle R) (cover : ⊤ ≤ iSup R)

private def adjacentDifference_fromCube
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (covers : ∀ n, ⊤ ≤ iSup (rationalWindowChart d R n))
    (n : ℕ) (x : deckWindow A (p^(n+1))) :
    FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow p) := by
  let V := adjacentWindowChart d R n
  let q (i : I × I) : V i ≤ rationalWindowChart d R (n+1) i.1 := inf_le_left
  let r (i : I × I) := rationalWindowChart_le d R (n+1) i.1
  let up (i : I × I) := (q i).trans (r i)
  let C' := C.reindex (Prod.fst : I × I → I)
  have upEq : adjacentWindowUpper d C n = C'.pullAcross (forgetBase A) up :=
    (pullAcross_comp C' (𝟙 (baseExt A)) (forgetBase A) r q up).trans
      (pullAcross_congr C' (Category.id_comp _) up up)
  let e := C.pullDifference_fromCube cover cube p (Fact.out : Nat.Prime p).pos
    Prod.snd Prod.fst (fun i => rationalWindowChart_le d R (n+1) i.2) up
    (adjacentWindowChart_cover d R n (covers (n+1))) x
    (adjacentWindowLower_stable (R := R) d n) (adjacentWindowChart_stable d R n)
    (adjacentWindow_preimage (R := R) d n)
  let endEq := congrArg (fun B : Cocycle V => (B.translationDifference (adjacentWindowChart_stable d R n) x).pow p)
    upEq.symm
  exact e.comp (FrameIso.ofEq endEq)

open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory

private def cubeProducts_compare {Y : Scheme} {J : Type} {V : J → Y.Opens}
    {B E : Vertex → Cocycle V} (f : ∀ s, FrameIso (B s) (E s)) :
    FrameIso (cubeProduct B) (cubeProduct E) :=
  ((((f (true,true,true)).tensor (f (true,false,false))).tensor (f (false,true,false))).tensor
    (f (false,false,true))).tensor
      (((((f (true,true,false)).tensor (f (true,false,true))).tensor (f (false,true,true))).tensor
        (f (false,false,false))).dualFromFrames)

/-- Transport a cube frame on the input atlas to the cube on the atlas of
all frames, by gluing the comparisons of each of the eight pullbacks. -/
def Cocycle.cubeFrame_allFrames (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0)) :
    let E := C.allFrames cover
    FrameIso E.normalizedCubeOnTripleRefinement (E.normalizedCubeOnTripleRefinement.pow 0) := by
  let E := C.allFrames cover
  let T := (A ⊗ A) ⊗ A
  let a : T ⟶ A := fst _ _ ≫ fst A A
  let b : T ⟶ A := fst _ _ ≫ snd A A
  let c : T ⟶ A := snd _ _
  let W₁ := cubeRefinement (R := R) a b c
  let W₂ := cubeRefinement (R := LocalFrame.chart (C := C)) a b c
  let P := (Vertex → I) × (Vertex → LocalFrame C)
  let W (i : P) := W₁ i.1 ⊓ W₂ i.2
  let j₁ : P → Vertex → I := Prod.fst
  let j₂ : P → Vertex → LocalFrame C := Prod.snd
  have co₁ := cubeRefinement_cover a b c cover
  have co₂ := cubeRefinement_cover a b c (C.allFrames_cover cover)
  have co : ⊤ ≤ iSup W := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (co₁ hx)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (co₂ hx)
    exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩
  let h₁ (s : Vertex) (i : P) : W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j₁ i s) :=
    inf_le_left.trans (cubeRefinement_le a b c i.1 s)
  let h₂ (s : Vertex) (i : P) : W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ (j₂ i s).chart :=
    inf_le_right.trans (cubeRefinement_le a b c i.2 s)
  let K := labeledCubeFrame C cube a b c j₁ h₁
  let K₁ := labeledTerm C a b c j₁ h₁
  let K₂ := labeledTerm E a b c j₂ h₂
  have term (s : Vertex) : FrameIso (K₁ s) (K₂ s) := by
    let m := (cubeVertex a b c s).left
    let indices (i : P) := j₁ i s
    let f (i : P) := C.localFrame (indices i)
    have eq : C.reindex indices = E.reindex f :=
      (congrArg (fun D : Cocycle R => D.reindex indices) (C.allFrames_reindex cover)).symm
    have start : K₁ s = (E.reindex f).pullAcross m (h₁ s) :=
      congrArg (fun D : Cocycle (R ∘ indices) => D.pullAcross m (h₁ s)) eq
    exact (FrameIso.ofEq start).comp (E.compareAtlasPullbacks m f (fun i => j₂ i s) (h₁ s) (h₂ s))
  let cmp := cubeProducts_compare term
  let top : FrameIso (cubeProduct K₂) ((cubeProduct K₂).pow 0) :=
    (cmp.symm.comp K).comp (FrameIso.ofEq (by
      apply cocycle_ext
      intro i j
      simp only [Cocycle.pow, pow_zero]))
  let raw := (E.normalizedCubeOnTripleRefinement).reindex j₂
  let hv := labeledCube_le a b c j₂ h₂
  have eq : raw.pullAcross (𝟙 T.left) hv = cubeProduct K₂ :=
    labeledCube_pullback E a b c j₂ h₂
  let fin := ((FrameIso.ofEq eq).comp top).comp (FrameIso.ofEq
    (((pullAcross_pow raw (𝟙 T.left) hv 0).trans (congrArg (fun B => B.pow 0) eq)).symm))
  exact FrameIso.descendRefinement j₂ hv co fin

/-- Conditional assembly from a global rigidified cube frame. The two
difference comparisons are constructed by the slice and gluing proofs. -/
def _root_.Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfGeneratingSectionsFromCube
    (m : ℕ) {J K : Type} [Fintype J] [Fintype K]
    (s : J → BundleSection (C.pow (m+1))) (t : K → BundleSection (C.pow m))
    (generateS : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((s j).value i))
    (generateT : ∀ x : A.left, ∃ i j, x ∈ A.left.basicOpen ((t j).value i))
    (cube : FrameIso C.normalizedCubeOnTripleRefinement (C.normalizedCubeOnTripleRefinement.pow 0))
    (coprime : p.Coprime (Nat.card (C.translationStabilizer cover)))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v : Away F p bad) := by
  let B := C.allFrames cover
  let cube' := C.cubeFrame_allFrames cover cube
  let charts := LocalFrame.chart (C := C)
  let co := C.allFrames_cover cover
  let covers := C.allFrames_windowCover d m s t generateS generateT
  let inv (n : ℕ) (x y : deckWindow A (p^n)) :=
    Classical.choice (B.translationInvariant_fromCube co cube' id (rationalWindowChart_le d charts n)
      (rationalWindowChart_stable d charts n) x y)
  let adj := adjacentDifference_fromCube d B co cube' covers
  exact d.frobeniusDeckOfGeneratingSections C cover m s t generateS generateT inv coprime adj bad v

end CubeFrobenius


section SeeSawRigidity
open CategoryTheory.Limits

private def schemeSlice {k : Type} [Field k] {X Y : Scheme}
    (π : X ⟶ Spec (.of k)) (ρ : Y ⟶ Spec (.of k))
    (u : Spec (.of k) ⟶ Y) (hu : u ≫ ρ = 𝟙 _) : X ⟶ pullback π ρ :=
  pullback.lift (𝟙 X) (π ≫ u) (by rw [Category.assoc, hu, Category.comp_id, Category.id_comp])

/-- Rigidity of a scheme-valued family near a constant proper fibre. Remove
the closed image of the complement of an affine neighbourhood of the value
of the fibre. Over the remaining open, every rational slice is constant by
the affine rigidity calculation. -/
theorem exists_constant_slices_near_fibre {k : Type} [Field k] {X Y Z : Scheme}
    (π : X ⟶ Spec (.of k)) [IsProper π] [IsIntegral X] (ρ : Y ⟶ Spec (.of k))
    (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _)
    (f : pullback π ρ ⟶ Z) (y : Y) (z : Z)
    (onFibre : ∀ w : ↥(pullback π ρ : Scheme), pullback.snd π ρ w = y → f w = z) :
    ∃ U : Y.Opens, y ∈ U ∧
      ∀ (u : Spec (.of k) ⟶ Y) (hu : u ≫ ρ = 𝟙 _) (_mem : u (IsLocalRing.closedPoint k) ∈ U),
      schemeSlice π ρ u hu ≫ f = π ≫ o ≫ schemeSlice π ρ u hu ≫ f := by
  let P := pullback π ρ
  let proj : P ⟶ Y := pullback.snd π ρ
  have : IsProper proj := inferInstanceAs (IsProper (pullback.snd π ρ))
  obtain ⟨V,aff,memV,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.Opens) from trivial)
  let U := fibreContainedOpen proj proj.isClosedMap (f ⁻¹ᵁ V)
  have hy : y ∈ U := (mem_fibreContainedOpen proj proj.isClosedMap _ _).mpr
    (fun w hw => by change f w ∈ V; rw [onFibre w hw]; exact memV)
  refine ⟨U,hy,fun u hu mem => ?_⟩
  let g := schemeSlice π ρ u hu
  have into : Set.range (fun w : X => (g ≫ f) w) ⊆ Set.range V.ι := by
    rintro _ ⟨w,rfl⟩
    have e : proj (g w) = u (IsLocalRing.closedPoint k) := by
      rw [← Scheme.Hom.comp_apply, show g ≫ proj = π ≫ u from pullback.lift_snd _ _ _,
        Scheme.Hom.comp_apply, Subsingleton.elim (π w) (IsLocalRing.closedPoint k)]
    have hh : g w ∈ f ⁻¹ᵁ V :=
      (mem_fibreContainedOpen proj proj.isClosedMap _ _).mp mem _ e
    rw [Scheme.Opens.range_ι]
    change (g ≫ f) w ∈ V
    rw [Scheme.Hom.comp_apply]
    exact hh
  let q := IsOpenImmersion.lift V.ι (g ≫ f) into
  have hq : q ≫ V.ι = g ≫ f := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine V.toScheme := aff
  have eq := affine_rigidity_at_point π o ho q
  calc
    g ≫ f = q ≫ V.ι := hq.symm
    _ = (π ≫ o ≫ q) ≫ V.ι := congrArg (fun v => v ≫ V.ι) eq
    _ = π ≫ o ≫ q ≫ V.ι := by simp only [Category.assoc]
    _ = _ := by rw [hq]


/-- Rigidity for a scheme-valued family on a product. A constant fibre
forces the entire family to factor through the parameter scheme. -/
theorem factor_of_constant_fibre {k : Type} [Field k] [IsAlgClosed k] {X Y Z : Scheme}
    (π : X ⟶ Spec (.of k)) [IsProper π] [IsIntegral X]
    (ρ : Y ⟶ Spec (.of k)) [LocallyOfFiniteType ρ] [IsIntegral (pullback π ρ)]
    (σ : Z ⟶ Spec (.of k)) [IsSeparated σ] [LocallyOfFiniteType σ]
    (o : Spec (.of k) ⟶ X) (ho : o ≫ π = 𝟙 _)
    (f : pullback π ρ ⟶ Z) (overBase : f ≫ σ = pullback.snd π ρ ≫ ρ) (y : Y) (z : Z)
    (onFibre : ∀ w : ↥(pullback π ρ), pullback.snd π ρ w = y → f w = z) :
    ∃ g : Y ⟶ Z, f = pullback.snd π ρ ≫ g := by
  let P := pullback π ρ
  let pr₁ : P ⟶ X := pullback.fst π ρ
  let pr₂ : P ⟶ Y := pullback.snd π ρ
  let base := pr₂ ≫ ρ
  have : IsProper pr₂ := inferInstanceAs (IsProper (pullback.snd π ρ))
  have : LocallyOfFiniteType base := inferInstanceAs (LocallyOfFiniteType (pr₂ ≫ ρ))
  have gf : LocallyOfFiniteType (f ≫ σ) := overBase.symm ▸ ‹LocallyOfFiniteType base›
  let i := pullback.lift (ρ ≫ o) (𝟙 Y) (by rw [Category.assoc, ho, Category.comp_id, Category.id_comp])
  have isec : i ≫ pr₂ = 𝟙 _ := pullback.lift_snd _ _ _
  have isec₁ : i ≫ pr₁ = ρ ≫ o := pullback.lift_fst _ _ _
  obtain ⟨U, hy, slices⟩ := exists_constant_slices_near_fibre π ρ o ho f y z onFibre
  let V := pr₂ ⁻¹ᵁ U
  have mem : i y ∈ V := by
    change pr₂ (i y) ∈ U
    rw [← Scheme.Hom.comp_apply, isec]
    exact hy
  have dense : Dense (V : Set P) := V.isOpen.dense ⟨i y,mem⟩
  refine ⟨i ≫ f, ext_of_apply_eq σ V V.isOpen.isLocallyClosed dense ?_ ?_⟩
  · intro w hw closed
    have cy : IsClosed {pr₂ w} := by
      rw [← Set.image_singleton]; exact pr₂.isClosedMap _ closed
    let v := pointOfClosedPoint base w closed
    have hv : v ≫ base = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    let u := v ≫ pr₂
    have hu : u ≫ ρ = 𝟙 _ := (Category.assoc _ _ _).trans hv
    let a := v ≫ pr₁
    have ha : a ≫ π = 𝟙 _ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]; exact hu
    have vm : v (IsLocalRing.closedPoint k) = w := pointOfClosedPoint_apply _ _ _ _
    have um : u (IsLocalRing.closedPoint k) ∈ U := by
      change pr₂ (v (IsLocalRing.closedPoint k)) ∈ U
      rw [vm]; exact hw
    let j := schemeSlice π ρ u hu
    have j₁ : j ≫ pr₁ = 𝟙 _ := pullback.lift_fst _ _ _
    have j₂ : j ≫ pr₂ = π ≫ u := pullback.lift_snd _ _ _
    have av : a ≫ j = v := by
      apply pullback.hom_ext
      · rw [Category.assoc, j₁, Category.comp_id]
      · rw [Category.assoc, j₂, ← Category.assoc, ha, Category.id_comp]
    have ub : o ≫ j = u ≫ i := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, j₁, isec₁, ← Category.assoc u, hu,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, Category.assoc, j₂, isec, ← Category.assoc o, ho,
          Category.comp_id, Category.id_comp]
    have equal : v ≫ f = v ≫ pr₂ ≫ i ≫ f := by
      calc
        v ≫ f = a ≫ j ≫ f := by rw [← Category.assoc, av]
        _ = a ≫ π ≫ o ≫ j ≫ f := congrArg (a ≫ ·) (slices u hu um)
        _ = u ≫ i ≫ f := by rw [← Category.assoc, ha, Category.id_comp, ← Category.assoc, ub, Category.assoc]
        _ = _ := by simp only [u, Category.assoc]
    have ev := congrArg (fun q : Spec (.of k) ⟶ Z => q (IsLocalRing.closedPoint k)) equal
    change f (v (IsLocalRing.closedPoint k)) = f (i (pr₂ (v (IsLocalRing.closedPoint k)))) at ev
    rw [vm] at ev
    change f w = f (i (pr₂ w))
    exact ev
  · rw [overBase, Category.assoc, Category.assoc, overBase, ← Category.assoc i, isec, Category.id_comp]

end SeeSawRigidity

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames

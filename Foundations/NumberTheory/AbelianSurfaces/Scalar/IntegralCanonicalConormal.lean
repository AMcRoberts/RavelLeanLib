/- Ravel Project, various models
The integral conormal factorization on the integral canonical step kernels.

* `intCanFixed_delta_one`: an integer multiple `c · δ₁` of the indicator of `1 ∈ G_n` is the kernel
  evaluation of an `HG`-invariant `y ∈ intCanFixed (n+2) (n+1)` (separators + constant-term trick).
* `stepOpen_le_stepOriginPreimage`: `stepOpen n ⊆ step⁻¹(originOpen (n+2))` (integral chart
  surjectivity), `appLE_comp_injective` / `boxChartPull_injective` (abstract, then instantiated),
  and `stepDescend_germ_eq_step`: step pullbacks of origin sections are descended chart germs.
* `relTrace_deriv`: via the Galois-descent basis (`choose_fixed_basis`, `fixed_coeff`) the descended
  differential extends to a `Closure`-linear Leibniz functional on `K_{n+1}`-fixed chart functions
  (`basis_constr_leibniz`, `basis_constr_eq`); hence the coset trace `relTrace (y x)` over
  `G_n = K_{n+2}/K_{n+1}` (no `|K_{n+1}|` factor) has differential `y(0) · dx` when `x` vanishes
  on `G_n` and `y` vanishes off the identity coset.
* `intConormal_mul`: `∃ c ≠ 0` with `c · ldiff(stepDescend x) ∈ L_{n+2}^{germ,*}` for every
  `HG`-invariant `x ∈ intCanFixed (n+2) (n+1)` vanishing on `G_n`;
  `intConormal_of_coprime`: if `p ∤ c` the differential itself lies in `L_{n+2}^{germ,*}`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalJoin
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DescendedStepTrace
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

/-- A nonzero element integral over `ℤ` in a domain is a root of an integer polynomial with
nonzero constant term. -/
theorem exists_int_poly_root_of_isIntegral {K : Type*} [CommRing K] [IsDomain K] {v : K}
    (hv : v ≠ 0) (hi : IsIntegral ℤ v) :
    ∃ P : Polynomial ℤ, Polynomial.aeval v P = 0 ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨P, hmon, hP⟩ := hi
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hmon.ne_zero 0
  refine ⟨Q, ?_, fun h0 => hQ (by rw [map_zero, sub_zero]; exact Polynomial.X_dvd_iff.mpr h0)⟩
  rw [← Polynomial.aeval_def, hPQ, map_mul, map_pow, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, map_zero, sub_zero] at hP
  exact (mul_eq_zero.mp hP).resolve_left (pow_ne_zero _ hv)

/-- Every nonzero algebraic number is a root of an integer polynomial with nonzero constant term. -/
theorem exists_int_poly_root_closure {v : Closure} (hv : v ≠ 0) :
    ∃ P : Polynomial ℤ, Polynomial.aeval v P = 0 ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨m, hm, hint⟩ := closure_int_mul_integral v
  obtain ⟨P, hPv, hP0⟩ := exists_int_poly_root_of_isIntegral
    (mul_ne_zero (Int.cast_ne_zero.mpr hm) hv) hint
  refine ⟨P.comp (Polynomial.C m * Polynomial.X), ?_, ?_⟩
  · rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      show (algebraMap ℤ Closure) m = (m : Closure) from eq_intCast _ m]
    rw [Polynomial.aeval_def] at hPv ⊢
    exact hPv
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact hP0

section BasisDerivation
variable {K B J : Type*} [Field K] [CommRing B] [Algebra K B] (b : Module.Basis J K B)
  (ev : B →ₐ[K] K) (D : B → K)

/-- **Leibniz extension along a basis.** If `D` is Leibniz on products of basis vectors, then its
`K`-linear extension along `b` is Leibniz on all of `B`. -/
theorem basis_constr_leibniz (hD : ∀ i j, D (b i * b j) = ev (b i) * D (b j) + ev (b j) * D (b i))
    (hb : ∀ i j, b.constr K (fun k => D (b k)) (b i * b j) = D (b i * b j)) (x y : B) :
    b.constr K (fun k => D (b k)) (x * y) =
      ev x * b.constr K (fun k => D (b k)) y + ev y * b.constr K (fun k => D (b k)) x := by
  set Φ := b.constr K (fun k => D (b k))
  have hspan : ∀ z : B, z ∈ Submodule.span K (Set.range b) := fun z => by
    rw [b.span_eq]; trivial
  have hbase : ∀ i, ∀ y, Φ (b i * y) = ev (b i) * Φ y + ev y * Φ (b i) := by
    intro i y
    induction hspan y using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [hb, hD, Module.Basis.constr_basis, Module.Basis.constr_basis]
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, map_add, map_add]; ring
    | smul c u _ hu =>
      rw [mul_smul_comm, map_smul, hu, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  induction hspan x using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hbase i y
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul, map_add, hu, hv, map_add, map_add]; ring
  | smul c u _ hu =>
    rw [smul_mul_assoc, map_smul, hu, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- **The basis extension agrees with `D`** on elements with coordinates in a subfield `F` on which
`D` is `F`-linear. -/
theorem basis_constr_eq (P : B → Prop) (F : Subfield K) (hP0 : P 0)
    (hPadd : ∀ x y, P x → P y → P (x + y)) (hPsmul : ∀ c ∈ F, ∀ x, P x → P (c • x))
    (hPb : ∀ i, P (b i))
    (hDadd : ∀ x y, P x → P y → D (x + y) = D x + D y)
    (hDsmul : ∀ c ∈ F, ∀ x, P x → D (c • x) = c * D x) (hD0 : D 0 = 0)
    (x : B) (hx : ∀ i, b.repr x i ∈ F) :
    b.constr K (fun k => D (b k)) x = D x := by
  classical
  have hsum : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hP : ∀ S : Finset J, P (∑ i ∈ S, b.repr x i • b i) ∧
      D (∑ i ∈ S, b.repr x i • b i) = ∑ i ∈ S, b.repr x i * D (b i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hP0, hD0]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine ⟨hPadd _ _ (hPsmul _ (hx j) _ (hPb j)) ih.1, ?_⟩
      rw [hDadd _ _ (hPsmul _ (hx j) _ (hPb j)) ih.1, hDsmul _ (hx j) _ (hPb j), ih.2]
  conv_rhs => rw [hsum]
  rw [(hP _).2, Module.Basis.constr_apply, Finsupp.sum]
  rfl

end BasisDerivation

section DeltaOne
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- **An integral multiple of the indicator of `1 ∈ G_n`** is the kernel evaluation of an
`HG`-invariant element of `intCanFixed (n+2) (n+1)`. -/
theorem intCanFixed_delta_one (n : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ (y : levelRing A (originBox A) (p := p) (n + 2))
      (hy : y ∈ intCanFixed A d L (n + 2) (n + 1)),
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom y = y) ∧
      kerEvalFun A d L n y (fun t ht => hy.2 t ht) 1 = c ∧
      ∀ q ≠ 1, kerEvalFun A d L n y (fun t ht => hy.2 t ht) q = 0 := by
  classical
  let S := intCanFixed A d L (n + 2) (n + 1)
  let G := stepDeckGroup A d L n
  let := Fintype.ofFinite G
  let ev : S →+* (G → Closure) := kerEval A d L n (intCanRing A d L (n + 2))
  have hev : ∀ (s : S) q, ev s q = kerEvalFun A d L n s.1 (fun t ht => s.2.2 t ht) q :=
    fun _ _ => rfl
  -- separators
  choose xs hxs hHs h1s hqs using fun q : {q : G // q ≠ 1} =>
    intCanFixed_aug_separates A d L n q.2
  let x : {q : G // q ≠ 1} → S := fun q => ⟨xs q, hxs q⟩
  -- polynomials killing the nonzero values
  choose P hP hP0 using fun (qq : {q : G // q ≠ 1} × G) (h : ev (x qq.1) qq.2 ≠ 0) =>
    exists_int_poly_root_closure h
  let g : {q : G // q ≠ 1} → Polynomial ℤ := fun q =>
    ∏ q' : {q' : G // ev (x q) q' ≠ 0}, P (q, q'.1) q'.2
  let yS : S := ∏ q, Polynomial.aeval (x q) (g q)
  let c : ℤ := ∏ q, (g q).coeff 0
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by
    simp only [g, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q' _ => by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hP0 _ _
  have hevy : ∀ q'', ev yS q'' = ∏ q, Polynomial.aeval (ev (x q) q'') (g q) := by
    intro q''
    let f : S →ₐ[ℤ] Closure := ((Pi.evalRingHom (fun _ => Closure) q'').comp ev).toIntAlgHom
    change f yS = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun q _ => (Polynomial.aeval_algHom_apply f (x q) (g q)).symm
  refine ⟨c, hc, yS.1, yS.2, fun gg => ?_, ?_, fun q'' hq'' => ?_⟩
  · let φ := (fieldChart A (originBox A) (p ^ (n + 2)) gg.val).appTop.hom
    have hx : ∀ q, φ (x q).1 = (x q).1 := fun q => hHs q gg
    change φ (S.subtype yS) = S.subtype yS
    simp only [yS, map_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    have e : S.subtype (Polynomial.aeval (x q) (g q)) = Polynomial.aeval (x q).1 (g q) :=
      (Polynomial.aeval_algHom_apply S.subtype.toIntAlgHom (x q) (g q)).symm
    rw [e]
    have h := Polynomial.aeval_algHom_apply φ.toIntAlgHom (x q).1 (g q)
    change Polynomial.aeval (φ (x q).1) (g q) = φ (Polynomial.aeval (x q).1 (g q)) at h
    rw [hx q] at h
    exact h.symm
  · change ev yS 1 = _
    rw [hevy]
    simp only [c, Int.cast_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    have h0 : ev (x q) 1 = 0 := h1s q
    rw [h0, ← Polynomial.coeff_zero_eq_aeval_zero', algebraMap_int_eq, eq_intCast]
  · change ev yS q'' = 0
    rw [hevy]
    let qq : {q : G // q ≠ 1} := ⟨q'', hq''⟩
    have hne : ev (x qq) q'' ≠ 0 := hqs qq
    refine Finset.prod_eq_zero (Finset.mem_univ qq) ?_
    change Polynomial.aeval _ (∏ q' : {q' : G // ev (x qq) q' ≠ 0}, P (qq, q'.1) q'.2) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨q'', hne⟩ : {q' : G // ev (x qq) q' ≠ 0}))
      (hP (qq, q'') hne)

end DeltaOne

section StepOpenInclusion
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **Every point of the step open is a level-`(n+2)` origin-chart point.** -/
theorem stepOpen_chart_point (n : ℕ) {y : (arithObject A d L (n + 1)).left}
    (hy : y ∈ stepOpen A d L n) :
    ∃ x, chartMap A d L (originBox A) (n + 2) (n + 1) x = y := by
  obtain ⟨z, -, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := (arithProjection A d L (n + 1) (stepBox A d)).surjective z
  have hsur := (local_spectrum A d.basis L.fixingSubgroup (n + 1)
    (pre_stable (p := p) A (n + 1) (extendBox A (stepBox A d)).val)).2.1.surjective
  obtain ⟨u, hu⟩ := hsur w
  have : IsAffine (rationalSpace A (stepBox A d) (p ^ (n + 1))) :=
    upstairs_affine (p := p) A d (n + 1) (extendBox A (stepBox A d))
  obtain ⟨x, rfl⟩ := (rationalSpace A (stepBox A d) (p ^ (n + 1))).isoSpec.hom.surjective u
  refine ⟨boxIncl' A (originBox A) (stepBox A d) n (stepBox_eq A d n) x, ?_⟩
  rw [chartMap_boxIncl A d L (originBox A) (stepBox A d) n (stepBox_eq A d n),
    ← Scheme.Hom.comp_apply, ← Category.assoc, boxIncl_inv', Category.id_comp, chartMap_self]
  simp only [Scheme.Hom.comp_apply]
  rw [← hu]
  rfl

/-- **The step open lies in `step⁻¹(originOpen (n+2))`.** -/
theorem stepOpen_le_stepOriginPreimage (n : ℕ) :
    stepOpen A d L n ≤ stepOriginPreimage A d L n := by
  intro y hy
  obtain ⟨x, rfl⟩ := stepOpen_chart_point A d L n hy
  change (stepIsogeny A d L (n + 1)).left (chartMap A d L (originBox A) (n + 2) (n + 1) x) ∈
    originOpen A d L (n + 2)
  rw [← Scheme.Hom.comp_apply, ← chartMap_step]
  exact chartMap_le A d L (n + 2) trivial


end StepOpenInclusion

/-- **Injectivity of a pullback through a split chart identification**, on abstract schemes. -/
theorem appLE_comp_injective {X Y Z : Scheme} (i : X ⟶ Y) (j : Y ⟶ X) (hji : j ≫ i = 𝟙 Y)
    (g : Y ⟶ Z) (W : Z.Opens) (e : (⊤ : X.Opens) ≤ (i ≫ g) ⁻¹ᵁ W)
    (e' : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ W) (hg : Function.Injective (g.appLE W ⊤ e').hom) :
    Function.Injective ((i ≫ g).appLE W ⊤ e).hom := by
  have key : ∀ s, (g.appLE W ⊤ e').hom s = j.appTop.hom (((i ≫ g).appLE W ⊤ e).hom s) := by
    intro s
    rw [← Scheme.Hom.appLE_comp_appLE i g W ⊤ ⊤ e' le_top, ← CommRingCat.comp_apply,
      Category.assoc, ← appTop_eq_appLE, ← Scheme.Hom.comp_appTop, hji]
    simp
  intro s₁ s₂ h
  apply hg
  rw [key, key, h]

section BoxChartPull
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (U V : QBox A) (n : ℕ) (hUV : rationalBox A U (p ^ (n + 2)) = rationalBox A V (p ^ (n + 1)))

theorem boxToLevel_injective : Function.Injective (boxToLevel A d L V n) := by
  intro a b hab
  have hab' : (boxSections A d L V n).hom.hom a = (boxSections A d L V n).hom.hom b :=
    Subtype.val_injective (Subtype.val_injective hab)
  have := congrArg (boxSections A d L V n).inv.hom hab'
  rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id] at this

/-- **The `U`-chart pullback is injective on sections over `qboxOpen V n`.** -/
theorem boxChartPull_injective :
    Function.Injective ((chartMap A d L U (n + 2) (n + 1)).appLE (qboxOpen A d L V n) ⊤
      (boxChart_le_U A d L U V n hUV)).hom := by
  have he : (⊤ : (rationalSpace A U (p ^ (n + 2))).Opens) ≤
      (boxIncl A U V n hUV ≫ chartMap A d L V (n + 1) (n + 1)) ⁻¹ᵁ qboxOpen A d L V n := by
    rw [← chartMap_boxIncl]
    exact boxChart_le_U A d L U V n hUV
  have hg : Function.Injective ((chartMap A d L V (n + 1) (n + 1)).appLE (qboxOpen A d L V n) ⊤
      (boxChart_le A d L V n)).hom := fun a b h =>
    boxToLevel_injective A d L V n (by rwa [boxToLevel_eq_appLE, boxToLevel_eq_appLE])
  intro s₁ s₂ h
  rw [appLE_eq_of_eq (chartMap_boxIncl A d L U V n hUV) _ _ _ he] at h
  exact appLE_comp_injective _ _ (boxIncl_inv' A U V n hUV) _ _ he _ hg h

end BoxChartPull

section StepGerm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

theorem stepChartPull_injective (n : ℕ) :
    Function.Injective ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE (stepOpen A d L n) ⊤
      (stepChart_le_origin A d L n)).hom :=
  boxChartPull_injective A d L (originBox A) (stepBox A d) n (stepBox_eq A d n)

/-- **Step pullbacks of origin sections are the descended chart germs.** -/
theorem stepDescend_germ_eq_step (n : ℕ)
    (t : Γ((arithObject A d L (n + 2)).left, originOpen A d L (n + 2)))
    (R : levelRing A (originBox A) (p := p) (n + 2)) (hR : originToLevel A d L (n + 2) t = R)
    (hK : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • R = R)
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom R = R) :
    (identityStalkMap L (stepIsogeny A d L (n + 1))).hom
        (((arithObject A d L (n + 2)).left.presheaf.germ (originOpen A d L (n + 2)) _
          (identity_mem_originOpen A d L (n + 2))).hom t) =
      ((arithObject A d L (n + 1)).left.presheaf.germ (stepOpen A d L n) _
        (identity_mem_stepOpen A d L n)).hom (stepDescend A d L n R hK hH) := by
  have hle := stepOpen_le_stepOriginPreimage A d L n
  have hsec : (arithObject A d L (n + 1)).left.presheaf.map (homOfLE hle).op
      (((stepIsogeny A d L (n + 1)).left.app (originOpen A d L (n + 2))).hom t) =
        stepDescend A d L n R hK hH := by
    apply stepChartPull_injective A d L n
    rw [chartPull_stepDescend, ← hR, originToLevel_eq_appLE,
      chartPull_step A d L (originBox A) (n + 2) (n + 1) (originOpen A d L (n + 2))
        (chartMap_le A d L (n + 2)) t, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rfl
  rw [identityStalkMap_germ, ← hsec,
    (arithObject A d L (n + 1)).left.presheaf.germ_res_apply (homOfLE hle)]
  rfl

/-- The chart pullback of an `L`-constant on the step open is the constant chart function. -/
theorem chartPull_stepBaseMap (n : ℕ) (l : L) :
    ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE (stepOpen A d L n) ⊤
      (stepChart_le_origin A d L n)).hom (chartBaseMap L (stepOpen A d L n) l) =
      coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure) := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
      (arithObject A d L (n + 1)).hom.appLE ⊤ (stepOpen A d L n) le_top ≫
      (chartMap A d L (originBox A) (n + 2) (n + 1)).appLE (stepOpen A d L n) ⊤
        (stepChart_le_origin A d L n)) =
      CommRingCat.ofHom L.val.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).inv ≫
        (rationalBase A (originBox A) (p ^ (n + 2))).appTop := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.ΓSpecIso_inv_naturality_assoc]
    rw [← Scheme.Hom.comp_appTop]
    rw [← chartMap_base A d L (originBox A) (n + 2) (n + 1)]
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  exact congrArg (fun φ => φ.hom l) key

/-- `L`-constants descend to the structure constants. -/
theorem stepDescend_coeff (n : ℕ) (l : L)
    (hK : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1),
      k • coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure) =
        coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure))
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom
      (coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure)) =
        coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure)) :
    stepDescend A d L n _ hK hH = chartBaseMap L (stepOpen A d L n) l := by
  apply stepChartPull_injective A d L n
  rw [chartPull_stepDescend, chartPull_stepBaseMap]

theorem stepDescend_add (n : ℕ) (x y : levelRing A (originBox A) (p := p) (n + 2))
    (hKx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • x = x)
    (hHx : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x)
    (hKy : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • y = y)
    (hHy : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom y = y)
    (hK : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • (x + y) = x + y)
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom (x + y) = x + y) :
    stepDescend A d L n (x + y) hK hH = stepDescend A d L n x hKx hHx + stepDescend A d L n y hKy hHy := by
  apply stepChartPull_injective A d L n
  rw [map_add, chartPull_stepDescend, chartPull_stepDescend, chartPull_stepDescend]

theorem stepDescend_mul (n : ℕ) (x y : levelRing A (originBox A) (p := p) (n + 2))
    (hKx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • x = x)
    (hHx : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x)
    (hKy : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • y = y)
    (hHy : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom y = y)
    (hK : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • (x * y) = x * y)
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom (x * y) = x * y) :
    stepDescend A d L n (x * y) hK hH = stepDescend A d L n x hKx hHx * stepDescend A d L n y hKy hHy := by
  apply stepChartPull_injective A d L n
  rw [map_mul, chartPull_stepDescend, chartPull_stepDescend, chartPull_stepDescend]

/-- The descended germ of an invariant level-`(n+2)` chart function. -/
abbrev descGerm (n : ℕ) (z : levelRing A (originBox A) (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • z = z)
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom z = z) :
    identityStalk L (arithObject A d L (n + 1)) :=
  ((arithObject A d L (n + 1)).left.presheaf.germ (stepOpen A d L n) _
    (identity_mem_stepOpen A d L n)).hom (stepDescend A d L n z hK hH)

/-- **Derivative of a descended relative trace.** For `K_{n+1}`-fixed, `HG`-invariant `x, y` with
`x` vanishing on every deck translate of `0` and `y` vanishing off the identity coset, the
descended relative trace `relTrace (y x)` over `K_{n+2}/K_{n+1}` has derivative `y(0) · dx`. -/
theorem relTrace_deriv (n : ℕ) (w : Additive (tangent (closedPoint L) (arithObject A d L (n + 1))))
    (x y : levelRing A (originBox A) (p := p) (n + 2))
    (hKx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • x = x)
    (hHx : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x)
    (hKy : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • y = y)
    (hx0 : ∀ k : deckGroup A d.basis (HG) (n + 2), evalZero A (p := p) (n + 2) (k • x) = 0)
    (hy0 : ∀ k : deckGroup A d.basis (HG) (n + 2), k ∉ levelSubgroup A d.basis (HG) (n + 2) (n + 1) →
      evalZero A (p := p) (n + 2) (k • y) = 0)
    (hKyx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • (y * x) = y * x)
    (hKR : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1),
      k • relTrace (levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))) (y * x) hKyx =
        relTrace (levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))) (y * x) hKyx)
    (hHR : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom
      (relTrace (levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))) (y * x) hKyx) =
        relTrace (levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))) (y * x) hKyx) :
    ((stalkDeriv L _ w (descGerm A d L n _ hKR hHR) : L) : Closure) =
      evalZero A (p := p) (n + 2) y * ((stalkDeriv L _ w (descGerm A d L n x hKx hHx) : L) : Closure) := by
  classical
  let B := levelRing A (originBox A) (p := p) (n + 2)
  let T := levelSubgroup A d.basis (HG) (n + 2) (n + 1)
  -- the descended derivative on invariant functions
  let Inv : B → Prop := fun z =>
    (∀ k ∈ T, k • z = z) ∧ ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom z = z
  let D : B → Closure := fun z => if h : Inv z then
    ((stalkDeriv L _ w (descGerm A d L n z h.1 h.2) : L) : Closure) else 0
  have D_of : ∀ z (h1 : ∀ k ∈ T, k • z = z) h2,
      D z = ((stalkDeriv L _ w (descGerm A d L n z h1 h2) : L) : Closure) :=
    fun z h1 h2 => dif_pos ⟨h1, h2⟩
  have Inv_add : ∀ a b, Inv a → Inv b → Inv (a + b) := fun a b ha hb =>
    ⟨fun k hk => by rw [smul_add, ha.1 k hk, hb.1 k hk],
      fun g => by rw [map_add, ha.2 g, hb.2 g]⟩
  have Inv_mul : ∀ a b, Inv a → Inv b → Inv (a * b) := fun a b ha hb =>
    ⟨fun k hk => by rw [smul_mul', ha.1 k hk, hb.1 k hk],
      fun g => by rw [map_mul, ha.2 g, hb.2 g]⟩
  have Inv_coeff : ∀ l : L, Inv (coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure)) := fun l =>
    ⟨fun k _ => smul_coeffMap A d L (n + 2) k _, fun g => by
      rw [field_scalar]
      exact congrArg _ ((mem_fixingSubgroup_iff _ _).mp g.property _ l.property)⟩
  have D_add : ∀ a b, Inv a → Inv b → D (a + b) = D a + D b := by
    intro a b ha hb
    rw [D_of _ (Inv_add a b ha hb).1 (Inv_add a b ha hb).2, D_of _ ha.1 ha.2, D_of _ hb.1 hb.2,
      descGerm, stepDescend_add A d L n a b ha.1 ha.2 hb.1 hb.2, map_add, stalkDeriv_add_right,
      IntermediateField.coe_add]
  have eval_desc : ∀ z (h : Inv z),
      ((stalkEval L _ (descGerm A d L n z h.1 h.2) : L) : Closure) = evalZero A (p := p) (n + 2) z :=
    fun z h => stepDescend_eval A d L n z h.1 h.2
  have D_mul : ∀ a b, Inv a → Inv b →
      D (a * b) = evalZero A (p := p) (n + 2) a * D b + evalZero A (p := p) (n + 2) b * D a := by
    intro a b ha hb
    rw [D_of _ (Inv_mul a b ha hb).1 (Inv_mul a b ha hb).2, D_of _ ha.1 ha.2, D_of _ hb.1 hb.2,
      descGerm, stepDescend_mul A d L n a b ha.1 ha.2 hb.1 hb.2, map_mul, stalkDeriv_mul,
      IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
      eval_desc a ha, eval_desc b hb]
  have D_coeff : ∀ l : L, D (coeffMap A (originBox A) (p ^ (n + 2)) (l : Closure)) = 0 := by
    intro l
    rw [D_of _ (Inv_coeff l).1 (Inv_coeff l).2, descGerm, stepDescend_coeff, germ_chartBaseMap,
      stalkDeriv_baseScalar, IntermediateField.coe_zero]
  -- Galois-descent basis of the `K_{n+1}`-fixed ring
  let := (coeffMap A (originBox A) (p ^ (n + 2))).toAlgebra
  let := fieldOnRing A L (originBox A) (p ^ (n + 2))
  have : Finite T := inferInstance
  have conj : ∀ g : HG, ∃ e : T ≃ T, ∀ k : T, ∀ z : B, g • k • z = e k • g • z := by
    intro g
    refine ⟨⟨fun k => ⟨deckConj A d L (n + 2) g k.1,
        deckConj_mem_levelSubgroup A d L (n + 2) (n + 1) g k.2⟩,
      fun k => ⟨deckConj A d L (n + 2) g⁻¹ k.1,
        deckConj_mem_levelSubgroup A d L (n + 2) (n + 1) g⁻¹ k.2⟩,
      fun k => Subtype.ext (by simpa using deckConj_inv_cancel A d L (n + 2) g⁻¹ k.1),
      fun k => Subtype.ext (deckConj_inv_cancel A d L (n + 2) g k.1)⟩, fun k z => ?_⟩
    have hc := congrArg (fun u => u.appTop.hom z)
      (chart_conjugacy A d L (n + 2) (originBox A) g k.1.toAdd)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
    exact hc
  have sc : ∀ k : T, ∀ c : Closure, k • algebraMap Closure B c = algebraMap Closure B c :=
    fun k c => deck_coeff A d L (n + 2) (originBox A) k.1 c
  have sp := trace_span L B T conj sc (source_fixed_span A d L (n + 2) (originBox A))
  let Bf := FixedPoints.subring B T
  let := (deckCoeff B T sc).toAlgebra
  let := onInvariants L B T conj
  obtain ⟨J, b, hfix⟩ := choose_fixed_basis L Bf sp
  have sem : ∀ (g : HG) (a : Closure), g • (algebraMap Closure Bf a) = algebraMap Closure Bf (g.val a) :=
    fun g a => Subtype.ext (field_scalar A (originBox A) (p ^ (n + 2)) g.val a)
  let ev : Bf →ₐ[Closure] Closure :=
    { toRingHom := (evalZero A (p := p) (n + 2)).comp Bf.subtype
      commutes' := fun c => evalZero_coeffMap A (n + 2) c }
  let DB : Bf → Closure := fun z => D z.1
  let P : Bf → Prop := fun z => ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom z.1 = z.1
  have InvOf : ∀ z : Bf, P z → Inv z.1 := fun z hz => ⟨fun k hk => z.2 ⟨k, hk⟩, hz⟩
  have hPmem : ∀ z : Bf, P z → z ∈ invRing L Bf := fun z hz g => Subtype.ext (hz g)
  have hPb : ∀ i, P (b i) := fun i g => congrArg Subtype.val (hfix i g)
  have hPsmul : ∀ c ∈ L.toSubfield, ∀ z : Bf, P z → P (c • z) := by
    intro c hc z hz g
    change (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom
      (coeffMap A (originBox A) (p ^ (n + 2)) c * z.1) = coeffMap A (originBox A) (p ^ (n + 2)) c * z.1
    rw [map_mul, field_scalar, hz g, (mem_fixingSubgroup_iff _ _).mp g.property c hc]
  have DB_smul : ∀ c ∈ L.toSubfield, ∀ z : Bf, P z → DB (c • z) = c * DB z := by
    intro c hc z hz
    change D (coeffMap A (originBox A) (p ^ (n + 2)) (((⟨c, hc⟩ : L) : Closure)) * z.1) = c * D z.1
    rw [D_mul _ _ (Inv_coeff ⟨c, hc⟩) (InvOf z hz), D_coeff, mul_zero, add_zero,
      evalZero_coeffMap]
  have hconstr : ∀ z : Bf, P z → b.constr Closure (fun k => DB (b k)) z = DB z := fun z hz =>
    basis_constr_eq b DB P L.toSubfield (fun g => map_zero _)
      (fun u v hu hv g => by
        change (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom (u.1 + v.1) = u.1 + v.1
        rw [map_add, hu g, hv g])
      hPsmul hPb (fun u v hu hv => D_add u.1 v.1 (InvOf u hu) (InvOf v hv)) DB_smul
      (by change D 0 = 0
          have h := D_coeff 0
          rwa [ZeroMemClass.coe_zero, map_zero] at h)
      z (fun i => fixed_coeff L Bf sem b hfix ⟨z, hPmem z hz⟩ i)
  have hP_mul : ∀ u v : Bf, P u → P v → P (u * v) := fun u v hu hv g => by
    change (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom (u.1 * v.1) = u.1 * v.1
    rw [map_mul, hu g, hv g]
  have hleib := basis_constr_leibniz b ev DB
    (fun i j => D_mul (b i).1 (b j).1 (InvOf _ (hPb i)) (InvOf _ (hPb j)))
    (fun i j => hconstr _ (hP_mul _ _ (hPb i) (hPb j)))
  -- expand the relative trace over cosets
  set Φ := b.constr Closure (fun k => DB (b k))
  have hle := levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))
  have hRT : relTrace hle (y * x) hKyx ∈ Bf := fun t => hKR t.1 t.2
  have hxT : x ∈ Bf := fun t => hKx t.1 t.2
  rw [← D_of _ hKR hHR, ← D_of _ hKx hHx]
  change DB ⟨_, hRT⟩ = evalZero A (p := p) (n + 2) y * DB ⟨x, hxT⟩
  rw [← hconstr _ hHR, ← hconstr _ hHx]
  let K := levelSubgroup A d.basis (HG) (n + 2) (n + 2)
  let := Fintype.ofFinite (K ⧸ T.subgroupOf K)
  have hfix : ∀ (k : deckGroup A d.basis (HG) (n + 2)) (z : B), z ∈ Bf → k • z ∈ Bf :=
    fun k z hz t => by
      change t.1 • (k • z) = k • z
      rw [← mul_smul, mul_comm, mul_smul, show t.1 • z = z from hz t]
  have hmem : ∀ q : K ⧸ T.subgroupOf K, cosetMove hle (y * x) hKyx q ∈ Bf := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k => exact hfix k.1 _ (Bf.mul_mem (fun t => hKy t.1 t.2) hxT)
  have hsum : (⟨_, hRT⟩ : Bf) = ∑ q : K ⧸ T.subgroupOf K, ⟨cosetMove hle (y * x) hKyx q, hmem q⟩ :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact relTrace_eq hle (y * x) hKyx)
  have hterm : ∀ q : K ⧸ T.subgroupOf K, Φ ⟨cosetMove hle (y * x) hKyx q, hmem q⟩ =
      if q = 1 then evalZero A (p := p) (n + 2) y * Φ ⟨x, hxT⟩ else 0 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      have hky := hfix k.1 y (fun t => hKy t.1 t.2)
      have hkx := hfix k.1 x hxT
      have e : (⟨cosetMove hle (y * x) hKyx (QuotientGroup.mk k), hmem _⟩ : Bf) =
          ⟨k.1 • y, hky⟩ * ⟨k.1 • x, hkx⟩ := Subtype.ext (smul_mul' _ _ _)
      rw [e, hleib]
      have ex : ev ⟨k.1 • x, hkx⟩ = 0 := hx0 k.1
      rw [ex, zero_mul, add_zero]
      by_cases hk : k.1 ∈ T
      · have hq : (QuotientGroup.mk k : K ⧸ T.subgroupOf K) = 1 :=
          (QuotientGroup.eq_one_iff k).mpr (Subgroup.mem_subgroupOf.mpr hk)
        rw [if_pos hq]
        have e1 : (⟨k.1 • y, hky⟩ : Bf) = ⟨y, fun t => hKy t.1 t.2⟩ := Subtype.ext (hKy _ hk)
        have e2 : (⟨k.1 • x, hkx⟩ : Bf) = ⟨x, hxT⟩ := Subtype.ext (hKx _ hk)
        rw [e1, e2]
        rfl
      · have hq : (QuotientGroup.mk k : K ⧸ T.subgroupOf K) ≠ 1 := fun h =>
          hk (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff k).mp h))
        rw [if_neg hq]
        have ey : ev ⟨k.1 • y, hky⟩ = 0 := hy0 k.1 hk
        rw [ey, zero_mul]
  rw [hsum, map_sum, Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_ite_eq' Finset.univ 1,
    if_pos (Finset.mem_univ _)]

end StepGerm

section ConormalFactor
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction tangentModule

/-- **The integral conormal factorization (`c`-multiple form).** There is a nonzero integer `c`
(the integral multiple of the indicator of `1 ∈ G_n` from `intCanFixed_delta_one`) such that for
every `HG`-invariant `x ∈ intCanFixed (n+2) (n+1)` vanishing on `G_n`, the `c`-multiple of the
differential of its descended germ lies in `L_{n+2}^{germ,*}`. -/
theorem intConormal_mul (n : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (x : levelRing A (originBox A) (p := p) (n + 2))
      (hx : x ∈ intCanFixed A d L (n + 2) (n + 1))
      (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x),
      (∀ q, kerEvalFun A d L n x (fun t ht => hx.2 t ht) q = 0) →
        c • ldiff A d L eq (n + 1) (descGerm A d L n x (fun k hk => hx.2 k hk) hH) ∈
          intGermLDual A d L eq (n + 1 + 1) := by
  obtain ⟨c, hc, y, hy, hyH, hy1, hyq⟩ := intCanFixed_delta_one A d L n
  refine ⟨c, hc, fun x hx hH hx0 => ?_⟩
  have hKx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • x = x := fun k hk => hx.2 k hk
  have hKy : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • y = y := fun k hk => hy.2 k hk
  have hKyx : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), k • (y * x) = y * x :=
    fun k hk => by rw [smul_mul', hKy k hk, hKx k hk]
  have hle := levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))
  have hKR : ∀ k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1),
      k • relTrace hle (y * x) hKyx = relTrace hle (y * x) hKyx :=
    fun k hk => relTrace_smul hle _ hKyx ⟨k, hle hk⟩
  have hHyx : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom (y * x) = y * x :=
    fun g => by rw [map_mul, hyH g, hH g]
  have hHR : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom
      (relTrace hle (y * x) hKyx) = relTrace hle (y * x) hKyx := by
    intro g
    let := fieldOnRing A L (originBox A) (p ^ (n + 2))
    change g • relTrace hle (y * x) hKyx = relTrace hle (y * x) hKyx
    have htr := galois_relTrace A d L (originBox A) (n + 2) (n + 1) (n + 2) (Nat.le_succ (n + 1)) g
      (y * x) hKyx
    rw [htr]
    have hgx : g • (y * x) = y * x := hHyx g
    simp_rw [hgx]
  -- vanishing data
  have hmemK : ∀ k : deckGroup A d.basis (HG) (n + 2), k ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 2) :=
    fun k => (Multiplicative.toAdd k).property
  have hx0' : ∀ k : deckGroup A d.basis (HG) (n + 2), evalZero A (p := p) (n + 2) (k • x) = 0 := by
    intro k
    have h := hx0 (QuotientGroup.mk ⟨k, hmemK k⟩)
    rwa [kerEvalFun_mk] at h
  have hy0' : ∀ k : deckGroup A d.basis (HG) (n + 2),
      k ∉ levelSubgroup A d.basis (HG) (n + 2) (n + 1) → evalZero A (p := p) (n + 2) (k • y) = 0 := by
    intro k hk
    have h := hyq (QuotientGroup.mk ⟨k, hmemK k⟩) (fun h1 =>
      hk (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)))
    rwa [kerEvalFun_mk] at h
  have hyc : evalZero A (p := p) (n + 2) y = c := by
    have h := hy1
    change kerEvalFun A d L n y _ (QuotientGroup.mk 1) = _ at h
    rwa [kerEvalFun_mk, OneMemClass.coe_one, one_smul] at h
  -- the derivative identity
  have hderiv : ldiff A d L eq (n + 1) (descGerm A d L n _ hKR hHR) =
      c • ldiff A d L eq (n + 1) (descGerm A d L n x hKx hH) := by
    refine LinearMap.ext fun v => Subtype.val_injective ?_
    have h := relTrace_deriv A d L n (tangentLinearMap L (canMap A d L eq (n + 1)) v) x y hKx hH hKy
      hx0' hy0' hKyx hKR hHR
    rw [hyc] at h
    change ((ldiffFun A d L eq (n + 1) _ v : L) : Closure) =
      ((c • ldiffFun A d L eq (n + 1) _ v : L) : Closure)
    rw [ldiffFun_apply, ldiffFun_apply, h, zsmul_eq_mul, IntermediateField.coe_mul,
      SubringClass.coe_intCast]
  -- the trace descends to an integral canonical germ of `D_{n+2}`
  let t := (originSections A d L (n + 2)).inv.hom
    (descendedTraceArith A d L n (y * x) (fun k hk => hKyx k hk) hHyx)
  have hR : originToLevel A d L (n + 2) t = relTrace hle (y * x) hKyx := by
    unfold originToLevel
    change ((geoRing A d L (n + 2) (originBox A)).subtype
      ((arithRing A d L (n + 2) (originBox A)).subtype
        (((originSections A d L (n + 2)).inv ≫ (originSections A d L (n + 2)).hom).hom _))) = _
    rw [Iso.inv_hom_id]
    rfl
  have hgerm : ((arithObject A d L (n + 2)).left.presheaf.germ (originOpen A d L (n + 2)) _
      (identity_mem_originOpen A d L (n + 2))).hom t ∈ intCanGerms A d L (n + 2) :=
    ⟨n + 2, originOpen A d L (n + 2), identity_mem_originOpen A d L (n + 2), chartMap_le A d L (n + 2),
      t, by
        rw [← originToLevel_eq_appLE, hR]
        exact relTrace_mem (fun g z hz => intCanRing_smul A d L (n + 2) g hz) hle
          ((intCanRing A d L (n + 2)).mul_mem hy.1 hx.1) hKyx, rfl⟩
  rw [← hderiv, descGerm, ← stepDescend_germ_eq_step A d L n t _ hR hKR hHR, ldiff_step]
  exact fun v hv => hv _ hgerm

/-- **Bézout upgrade.** If `p ∤ c` and `c · ldiff s ∈ L_{n+2}^{germ,*}` for an integral canonical
germ `s` of `D_{n+1}`, then `ldiff s ∈ L_{n+2}^{germ,*}` (since `p · L_{n+1}^{germ,*} ⊆
L_{n+2}^{germ,*}`). -/
theorem intConormal_of_coprime (n : ℕ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {s : identityStalk L (arithObject A d L (n + 1))} (hs : s ∈ intCanGerms A d L (n + 1))
    (hcs : c • ldiff A d L eq (n + 1) s ∈ intGermLDual A d L eq (n + 1 + 1)) :
    ldiff A d L eq (n + 1) s ∈ intGermLDual A d L eq (n + 1 + 1) := by
  have hp : (p : ℤ) • ldiff A d L eq (n + 1) s ∈ intGermLDual A d L eq (n + 1 + 1) := by
    intro v hv
    have hpv : p • v ∈ intGermTowerLattice A d L eq (n + 1) :=
      intGermTower_p A d L eq (n + 1) ((mem_smulSubgroup p _ _).mpr ⟨v, hv, rfl⟩)
    have h := hpv s hs
    change ((p : ℤ) • ldiff A d L eq (n + 1) s) v ∈ integralClosure ℤ L
    rw [LinearMap.smul_apply, natCast_zsmul, ← map_nsmul]
    exact h
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  obtain ⟨a, b, hab⟩ := (hprime.irreducible.coprime_iff_not_dvd).mpr hc
  have : ldiff A d L eq (n + 1) s =
      a • ((p : ℤ) • ldiff A d L eq (n + 1) s) + b • (c • ldiff A d L eq (n + 1) s) := by
    rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]
  rw [this]
  exact add_mem (zsmul_mem hp a) (zsmul_mem hcs b)

end ConormalFactor

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

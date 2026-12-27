/- Ravel Project, various models
Reductions of the inputs of cuspidal_spectrum with no degree. The Hecke
places are the standard local double cosets. The arithmetic matrices and
their jets are replaced by properness of the face rows, and the graded
correction by vanishing of long products on closed columns. The descent to
the quotient is constructed. The frame-reading inputs are equivalent to a
nonzero analytic simultaneous eigen-section. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspidalSpectrum
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti MeasureTheory Discrete Cusp AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj RestrictedProduct
noncomputable section

section Standard
variable (F : Type) [Field F] [NumberField F]

/-- A maximal ideal of the ring of integers as a finite place. -/
def placeSpectrum (v : Surface.Place F) : HeightOneSpectrum (NumberField.RingOfIntegers F) :=
  haveI := v.property
  ⟨v.val, v.property.isPrime,
    (Ideal.bot_lt_of_maximal v.val (NumberField.RingOfIntegers.not_isField F)).ne'⟩

def uniformizer (v : Surface.Place F) : NumberField.RingOfIntegers F :=
  (placeSpectrum F v).intValuation_exists_uniformizer.choose

theorem uniformizer_valuation (v : Surface.Place F) :
    (placeSpectrum F v).intValuation (uniformizer F v) = WithZero.exp (-1 : ℤ) :=
  (placeSpectrum F v).intValuation_exists_uniformizer.choose_spec

theorem uniformizer_ne_zero (v : Surface.Place F) : uniformizer F v ≠ 0 := by
  intro h
  have e := uniformizer_valuation F v
  rw [h, map_zero] at e
  exact WithZero.zero_ne_coe e

open scoped Classical in
/-- The uniformizer at its own place, one at every other place. -/
def localUniformizer (v : Surface.Place F) :
    (FiniteAdeleRing (NumberField.RingOfIntegers F) F)ˣ :=
  let w := placeSpectrum F v
  let x : (w.adicCompletion F)ˣ := Units.mk0
    (algebraMap F (w.adicCompletion F) (algebraMap (NumberField.RingOfIntegers F) F (uniformizer F v)))
    ((map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr
      (uniformizer_ne_zero F v)))
  { val := RestrictedProduct.mulSingle (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        w.adicCompletionIntegers F) w x.val
    inv := RestrictedProduct.mulSingle (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        w.adicCompletionIntegers F) w x⁻¹.val
    val_inv := by
      have e := (RestrictedProduct.mulSingle_mul (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        w.adicCompletionIntegers F) w x.val x⁻¹.val).symm
      rw [Units.mul_inv,RestrictedProduct.mulSingle_one] at e
      exact e
    inv_val := by
      have e := (RestrictedProduct.mulSingle_mul (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        w.adicCompletionIntegers F) w x⁻¹.val x.val).symm
      rw [Units.inv_mul,RestrictedProduct.mulSingle_one] at e
      exact e }
end Standard

section Diagonal
variable {R : Type} [CommRing R]

def diagonalUnit (d : Index → Rˣ) : (Four R)ˣ where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => ((d i)⁻¹ : Rˣ)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

/-- A diagonal similitude in the coordinates e1,e2,f1,f2. -/
def diagonalSimilitude (d : Index → Rˣ) (ν : Rˣ)
    (h : ∀ i, (d (.inl i) : R) * d (.inr i) = ν) : GSp R :=
  ⟨(diagonalUnit d,ν),by
    show (Matrix.diagonal fun i => (d i : R))ᵀ * Matrix.J (Fin 2) R *
      Matrix.diagonal (fun i => (d i : R)) = (ν : R) • Matrix.J (Fin 2) R
    rw [Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    rcases i with a | a <;> rcases j with b | b <;>
      simp only [Matrix.J,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.neg_apply,
        Matrix.one_apply,mul_zero,zero_mul]
    · by_cases hab : a = b
      · subst hab; rw [if_pos rfl,← h a]; ring
      · simp [hab]
    · by_cases hab : a = b
      · subst hab; rw [if_pos rfl,← h a]; ring
      · simp [hab]⟩

theorem diagonalSimilitude_matrix (d : Index → Rˣ) (ν : Rˣ)
    (h : ∀ i, (d (.inl i) : R) * d (.inr i) = ν) :
    (standard R (diagonalSimilitude d ν h)).val = Matrix.diagonal fun i => (d i : R) := rfl

theorem diagonalSimilitude_multiplier (d : Index → Rˣ) (ν : Rˣ)
    (h : ∀ i, (d (.inl i) : R) * d (.inr i) = ν) :
    multiplier R (diagonalSimilitude d ν h) = ν := rfl
end Diagonal

section Hecke
variable (F : Type) [Field F] [NumberField F] (p : ℕ) (bad : Finset (Surface.Place F))

/-- The standard local Hecke elements at a good place v with uniformizer ϖ,
in the order of the readings: the central element diag(ϖ,ϖ,ϖ,ϖ), the spin
element diag(1,1,ϖ,ϖ) and the middle element diag(1,ϖ,ϖ²,ϖ). -/
def heckeElement (i : Surface.Away F p bad × Fin 3) : FinitePart F :=
  let ϖ := localUniformizer F i.1.val
  ![diagonalSimilitude (fun _ => ϖ) (ϖ^2) (fun _ => by simp [pow_two]),
    diagonalSimilitude (Sum.elim (fun _ => 1) (fun _ => ϖ)) ϖ (fun _ => by simp),
    diagonalSimilitude (Sum.elim ![1,ϖ] ![ϖ^2,ϖ]) (ϖ^2)
      (by intro j; fin_cases j <;> simp [pow_two])] i.2
end Hecke

section Closed
variable {Q L Z : Type} [Fintype Q]

/-- A nonzero closed column exists exactly when the face rows are proper. -/
theorem closed_iff (e : L → Matrix Z Q ℂ) :
    (∃ x : Q → ℂ, x ≠ 0 ∧ faces e x = 0) ↔ Submodule.span ℂ (faceRows e) ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨x,nx,hx⟩ top
    apply nx
    funext j
    have mem : (Pi.single j 1 : Q → ℂ) ∈ Submodule.span ℂ (faceRows e) := by rw [top]; trivial
    simpa using annihilate e hx mem
  · intro ne
    obtain ⟨f,nf,le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
    let x : Q → ℂ := fun j => f (Pi.single j 1)
    have eval (r : Q → ℂ) : f r = r ⬝ᵥ x := by
      conv_lhs => rw [show r = ∑ j, r j • (Pi.single j 1 : Q → ℂ) by
        ext k; simp [Finset.sum_apply,Pi.single_apply]]
      simp [map_sum,map_smul,dotProduct,x]
    refine ⟨x,fun hx => nf (LinearMap.ext fun r => by rw [eval,hx,dotProduct_zero]; rfl),?_⟩
    funext l z
    change e l z ⬝ᵥ x = 0
    rw [← eval]
    exact LinearMap.mem_ker.mp (le (Submodule.subset_span ⟨(l,z),rfl⟩))

/-- The arithmetic matrices and all their jets only produce proper face rows. -/
theorem arithmetic_closed {R K T V W : Type} [CommRing R] [Field K] [Fintype T] [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq Q] [Fintype Z]
    [IsDomain R] [IsNoetherianRing R] (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R) (h : L → Matrix V V R) (o : Matrix Q V R)
    (e : L → Matrix Z Q ℂ)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e)) :
    Submodule.span ℂ (faceRows e) ≠ ⊤ :=
  (closed_iff e).mp (finite_return π onto a s h o e points arrows)
end Closed

section Products
variable {Q L Z S : Type} [Fintype Q] [DecidableEq Q]

/-- Every product of enough corrections vanishes on closed columns.
No grading of the columns is involved. -/
def longVanishing (N : S → Matrix Q Q ℂ) (e : L → Matrix Z Q ℂ) : Prop :=
  ∃ k, ∀ w : List S, w.length = k → ∀ x, faces e x = 0 → (w.map N).prod *ᵥ x = 0

/-- A longest surviving product of corrections applied to a closed column is
a closed column killed by every correction. -/
theorem common_kernel (N : S → Matrix Q Q ℂ) (e : L → Matrix Z Q ℂ)
    (stab : ∀ s l z, e l z ᵥ* N s ∈ Submodule.span ℂ (faceRows e))
    (nil : longVanishing N e) (x : Q → ℂ) (nx : x ≠ 0) (hx : faces e x = 0) :
    ∃ y : Q → ℂ, y ≠ 0 ∧ faces e y = 0 ∧ ∀ s, N s *ᵥ y = 0 := by
  classical
  have word (w : List S) : faces e ((w.map N).prod *ᵥ x) = 0 := by
    induction w with
    | nil => simpa using hx
    | cons s w ih =>
      rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec]
      exact preserves N e stab s _ ih
  have ex : ∃ m, ∀ w : List S, w.length = m → (w.map N).prod *ᵥ x = 0 := by
    obtain ⟨k,hk⟩ := nil
    exact ⟨k,fun w hw => hk w hw x hx⟩
  have pos : Nat.find ex ≠ 0 := by
    intro h0
    have spec := Nat.find_spec ex
    rw [h0] at spec
    exact nx (by simpa using spec [] rfl)
  obtain ⟨w,hw,nw⟩ : ∃ w : List S, w.length = Nat.find ex - 1 ∧ (w.map N).prod *ᵥ x ≠ 0 := by
    have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    simpa using this
  refine ⟨(w.map N).prod *ᵥ x,nw,word w,fun s => ?_⟩
  have zero := Nat.find_spec ex (s :: w) (by simp only [List.length_cons,hw]; omega)
  rwa [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec] at zero

/-- A correction strictly lowering some height has vanishing long products. -/
theorem long_of_height (N : S → Matrix Q Q ℂ) (e : L → Matrix Z Q ℂ) (height : Q → ℕ)
    (lower : ∀ s i j, N s i j ≠ 0 → height i < height j) : longVanishing N e := by
  classical
  have key (w : List S) : ∀ i j, (w.map N).prod i j ≠ 0 → height i + w.length ≤ height j := by
    induction w with
    | nil =>
      intro i j h
      simp only [List.map_nil,List.prod_nil,Matrix.one_apply] at h
      split_ifs at h with hij
      · subst hij; simp
      · exact absurd rfl h
    | cons s w ih =>
      intro i j h
      rw [List.map_cons,List.prod_cons,Matrix.mul_apply] at h
      obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hl
      have a1 := lower s i l h1
      have a2 := ih l j h2
      simp only [List.length_cons]
      omega
  refine ⟨Finset.univ.sup height + 1,fun w hw x _ => ?_⟩
  have zero : (w.map N).prod = 0 := by
    ext i j
    by_contra h
    have a1 := key w i j h
    have a2 := Finset.le_sup (f := height) (Finset.mem_univ j)
    omega
  rw [zero,Matrix.zero_mulVec]
end Products

section Descent
variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ) (normalizer : Global F →* ℂ)

/-- The normalized columns read at a chosen representative of each class. -/
def descent (x : Ambient F) : Q → ℂ :=
  let g := (Quotient.out x)⁻¹
  (normalizer g)⁻¹ • u (point g.1) g.2

omit [Fintype Q] in
/-- The descent satisfies the lifting law once the normalizer is trivial on
rational points and the columns are central covariants modulo the face rows. -/
theorem descent_lift
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (rat : ∀ q, normalizer (Betti.diagonal (archMap F) (finiteMap F) q) = 1)
    (cen : ∀ c ∈ Subgroup.center (Global F), ∀ g : Global F,
      u (point (c*g).1) (c*g).2 - normalizer c • u (point g.1) g.2 ∈ Submodule.span ℂ (faceRows e)) :
    ∀ g : Global F, descent u normalizer (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e) := by
  intro g
  have hq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g⁻¹ : Ambient F)) : Ambient F) =
      QuotientGroup.mk g⁻¹ := Quotient.out_eq' _
  rw [QuotientGroup.eq] at hq
  set g₀ := (Quotient.out (QuotientGroup.mk g⁻¹ : Ambient F))⁻¹ with hg₀
  change g₀ * g⁻¹ ∈ Discrete.rationalCenter F at hq
  rw [← SetLike.mem_coe,Discrete.rationalCenter,Subgroup.mul_normal,Set.mem_mul] at hq
  obtain ⟨r,hr,c,hc,hrc⟩ := hq
  obtain ⟨q,rfl⟩ := MonoidHom.mem_range.mp hr
  have hg0 : g₀ = Betti.diagonal (archMap F) (finiteMap F) q * (c * g) := by
    rw [← mul_assoc,hrc,inv_mul_cancel_right]
  change (normalizer g₀)⁻¹ • u (point g₀.1) g₀.2 - _ ∈ _
  rw [hg0]
  have h1 := covers _ (Defect.rational q (c*g).1 (c*g).2)
  have h2 := cen c hc g
  have nc : normalizer c ≠ 0 := ((Group.isUnit c).map normalizer).ne_zero
  have ng : normalizer g ≠ 0 := ((Group.isUnit g).map normalizer).ne_zero
  have hn : normalizer (Betti.diagonal (archMap F) (finiteMap F) q * (c * g)) =
      normalizer c * normalizer g := by rw [map_mul,map_mul,rat,one_mul]
  have key := (Submodule.span ℂ (faceRows e)).smul_mem (normalizer c * normalizer g)⁻¹
    ((Submodule.span ℂ (faceRows e)).add_mem h1 h2)
  have hc' : (normalizer c * normalizer g)⁻¹ * normalizer c = (normalizer g)⁻¹ := by
    field_simp
  convert key using 1
  rw [hn,sub_add_sub_cancel,smul_sub,smul_smul,hc']
  rfl
end Descent

section Frames
variable {F : Type} [Field F] [NumberField F] (level : Subgroup (FinitePart F))

/-- The frame-reading inputs, for an arbitrary finite column space, arbitrary
face rows and arbitrary corrections with vanishing long products, hold for some
choice exactly when there is a nonzero analytic section that is a simultaneous
eigenvector with the same eigenvalues. -/
theorem frame_inputs_iff {S : Type} (t : S → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (c : S → ℂ) :
    (∃ (Q L Z : Type) (_ : Fintype Q) (_ : DecidableEq Q) (e : L → Matrix Z Q ℂ)
        (u : FrameOrbit F → FinitePart F → Q → ℂ) (N : S → Matrix Q Q ℂ),
        (∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e)) ∧
        (∀ b j, (fun z => u z b j) ∈ analyticReadings F) ∧
        Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
          u i.1 i.2)) = ⊤ ∧
        longVanishing N e ∧
        (∀ s l z, e l z ᵥ* N s ∈ Submodule.span ℂ (faceRows e)) ∧
        (∀ s z b, (∑ j, u z (b*(sheetRep level t s j).val*t s)) - c s • u z b - u z b ᵥ* N s ∈
          Submodule.span ℂ (faceRows e)) ∧
        Submodule.span ℂ (faceRows e) ≠ ⊤) ↔
    ∃ f : analyticSections level, f ≠ 0 ∧ ∀ s, sectionHecke level (t s) f.val = c s • f.val := by
  constructor
  · rintro ⟨Q,L,Z,_,_,e,u,N,covers,analytic,separate,nil,stab,localEq,closed⟩
    obtain ⟨x,nx,hx⟩ := (closed_iff e).mpr closed
    obtain ⟨y,ny,hy,ker⟩ := common_kernel N e stab nil x nx hx
    have live := glue_live level u e covers analytic y hy ny separate
    refine ⟨glue level u e covers analytic y hy,fun z => live (by simp [z]),fun s => ?_⟩
    exact lift_eigen level u e covers analytic y hy (N s) (ker s) (t s) (sheetRep level t s)
      (sheet_full level t s) (c s) (localEq s)
  · rintro ⟨f,nf,eig⟩
    let e : PEmpty → Matrix PEmpty (Fin 1) ℂ := fun l => l.elim
    let u : FrameOrbit F → FinitePart F → Fin 1 → ℂ := fun z b _ => f.val.val z b
    have hS : Submodule.span ℂ (faceRows e) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      rintro _ ⟨i,_⟩
      exact i.1.elim
    obtain ⟨z₀,b₀,hne⟩ : ∃ z b, f.val.val z b ≠ 0 := by
      by_contra! h
      exact nf (Subtype.ext (Subtype.ext (funext fun z => funext fun b => h z b)))
    refine ⟨Fin 1,PEmpty,PEmpty,inferInstance,inferInstance,e,u,0,?_,?_,?_,?_,?_,?_,?_⟩
    · intro r hr
      rw [hS,Submodule.mem_bot]
      cases hr with
      | rational q a b =>
        funext j
        exact sub_eq_zero.mpr (f.val.property.1 q a b)
      | level x b k hk =>
        funext j
        exact sub_eq_zero.mpr (f.val.property.2.1 x b k hk)
      | change x y D m frame scale b =>
        funext j
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,u]
        exact sub_eq_zero.mpr (f.val.property.2.2 x y D m frame scale b)
    · intro b j
      exact f.property b
    · apply eq_top_iff.mpr
      intro v _
      have ev : v = (v 0 / f.val.val z₀ b₀) • u z₀ b₀ := by
        funext k
        fin_cases k
        simp [u,div_mul_cancel₀ _ hne]
      rw [ev]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(z₀,b₀),rfl⟩))
    · refine ⟨1,fun w hw x _ => ?_⟩
      cases w with
      | nil => simp at hw
      | cons s w => simp
    · intro s l
      exact l.elim
    · intro s z b
      rw [hS,Submodule.mem_bot]
      have h1 := congrArg (fun g : sections level => g.val z b) (eig s)
      change sumAt level (t s) (f.val.val z) (f.val.property.2.1 z) b = c s * f.val.val z b at h1
      rw [sumAt_representatives level (t s) (sheetRep level t s) (sheet_full level t s)] at h1
      funext k
      simp only [Pi.zero_apply,Matrix.vecMul_zero,sub_zero,Pi.sub_apply,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,u]
      exact sub_eq_zero.mpr h1
    · rw [hS]
      exact bot_ne_top
end Frames

section Spectrum
variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ) (w : Ambient F → Q → ℂ)

variable [MeasurableSpace (Ambient F)] [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ p, MeasurableSpace (Orbit F p)]
    [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    (measureU : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (measureU p)]

variable [DecidableEq Q]

set_option maxHeartbeats 2000000 in
omit [DecidableEq Q] in
/-- The analytic conclusion from one eigen-section read through closed columns. -/
theorem cuspidal_of_eigensection [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal)
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)]
    (f : analyticSections level) (y : closedColumns e) (read : f.val.val = assembled u y.val)
    (nz : adelic level f.val ≠ 0)
    (eig : ∀ i, sectionHecke level (t i) f.val = (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • f.val) :
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 := by
  obtain ⟨⟨z,hz,nz',irr,sub⟩,_,_⟩ := direct_discrete e level u normalizer w m measureU t
    (sheetCount level t) (sheetRep level t) (sheet_full level t)
    (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p))
    covers analytic op cont triv lift integral f y read nz eig
  have vr := read_vector e level u normalizer w lift f.val y.val y.property read
  have law (g : Global F) : closedFunction e w y (QuotientGroup.mk g) =
      adelic level f.val g⁻¹ / normalizer g⁻¹ := by
    have eq := vr g⁻¹
    rw [inv_inv] at eq
    exact eq
  have hf : MemLp (closedFunction e w y) 2 m := vector_mem w m integral _
  have zero (r : Parabolic) (g : Global F) : constantTerm measureU (closedFunction e w y) r g = 0 :=
    analytic_cuspidal realPlace m measureU r f op _ hf normalizer cont law g
  dsimp only
  rw [Surface.readings_recovered]
  exact ⟨Radial.system_unit _,Surface.spectrum_spin A torsion.basis bad,
    Surface.spectrum_complex A torsion.basis bad,Surface.simultaneous_spin F A torsion bad polarized,
    f,y,nz,read,eig,section_constituent level _ (fun h => nz (by rw [h,map_zero])),
    ⟨z,hz,nz',irr,sub zero⟩,zero⟩

set_option maxHeartbeats 2000000 in
/-- cuspidal_spectrum with no arithmetic matrices, no jets and no grading:
proper face rows and corrections with vanishing long products. -/
theorem cuspidal_spectrum_products [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal)
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (closed : Submodule.span ℂ (faceRows e) ≠ ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (nil : longVanishing N e)
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level t i j).val*t i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0 := by
  obtain ⟨x,nx,hx⟩ := (closed_iff e).mpr closed
  obtain ⟨y,ny,hy,ker⟩ := common_kernel N e stab nil x nx hx
  exact cuspidal_of_eigensection e level u normalizer w m measureU realPlace A torsion bad polarized
    covers analytic t op cont triv lift integral (glue level u e covers analytic y hy) ⟨y,hy⟩ rfl
    (glue_live level u e covers analytic y hy ny separate)
    (fun i => lift_eigen level u e covers analytic y hy (N i) (ker i) (t i) (sheetRep level t i)
      (sheet_full level t i) _ (localEq i))

set_option maxHeartbeats 2000000 in
/-- The standard Hecke elements, the canonical descent, and no degree. -/
theorem cuspidal_spectrum_standard [BorelSpace (Ambient F)]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal)
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v = (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (closed : Submodule.span ℂ (faceRows e) ≠ ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (nil : longVanishing N e)
    [∀ i, Fintype (Sheets level (heckeElement F p bad i))]
    (localEq : ∀ i z b, (∑ j, u z (b*(sheetRep level (heckeElement F p bad) i j).val*heckeElement F p bad i)) - (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b - u z b ᵥ* N i ∈
      Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1,k.val) = 1)
    (rat : ∀ q, normalizer (Betti.diagonal (archMap F) (finiteMap F) q) = 1)
    (cen : ∀ c ∈ Subgroup.center (Global F), ∀ g : Global F,
      u (point (c*g).1) (c*g).2 - normalizer c • u (point g.1) g.2 ∈ Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => descent u normalizer x i) 2 m)
    [FiniteDimensional ℂ (system level (heckeElement F p bad) (sheetCount level (heckeElement F p bad)) (sheetRep level (heckeElement F p bad)) (Surface.readings A torsion.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1:ℂ)^r * (P v).coeff (4-r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level) (y : closedColumns e),
      adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
      (∀ i, sectionHecke level (heckeElement F p bad i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level (heckeElement F p bad) (sheetCount level (heckeElement F p bad))
          (sheetRep level (heckeElement F p bad)) (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU (closedFunction e (descent u normalizer) y) r g = 0 :=
  cuspidal_spectrum_products e level u normalizer (descent u normalizer) m measureU realPlace A
    torsion bad polarized covers analytic separate closed N stab nil
    (heckeElement F p bad) localEq op cont triv (descent_lift e level u normalizer covers rat cen)
    integral
end Spectrum
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram

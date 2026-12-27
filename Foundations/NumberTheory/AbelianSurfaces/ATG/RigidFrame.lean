import Foundations.NumberTheory.AbelianSurfaces.ATG.Rational
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

/-- The two real entries of the chosen symmetric translation have no
rational linear relation together with 1. -/
def IndependentPair (x y : ℝ) : Prop :=
  ∀ a b c : ℚ, (a:ℝ)*x + (b:ℝ)*y = c → a = 0 ∧ b = 0 ∧ c = 0

theorem exists_pair : ∃ x y, IndependentPair x y := by
  have avoid (S : Set ℝ) (h : S.Countable) : ∃ z, z ∉ S := by
    by_contra! all
    exact Cardinal.not_countable_real (h.mono (fun z _ => all z))
  obtain ⟨x,hx⟩ := avoid _ (Set.countable_range (fun a : ℚ => (a:ℝ)))
  obtain ⟨y,hy⟩ := avoid _ (Set.countable_range
    (fun r : ℚ × ℚ => (r.1:ℝ)*x + (r.2:ℝ)))
  refine ⟨x,y,?_⟩
  intro a b c eq
  by_cases bz : b = 0
  · subst b
    simp only [Rat.cast_zero,zero_mul,add_zero] at eq
    by_cases az : a = 0
    · subst a
      simp only [Rat.cast_zero,zero_mul] at eq
      exact ⟨rfl,rfl,by exact_mod_cast eq.symm⟩
    · apply (hx ⟨c/a,?_⟩).elim
      push_cast
      exact (div_eq_iff (by exact_mod_cast az : (a:ℝ) ≠ 0)).mpr (by rw [mul_comm];exact eq.symm)
  · apply (hy ⟨(-a/b,c/b),?_⟩).elim
    have nz : (b:ℝ) ≠ 0 := by exact_mod_cast bz
    dsimp
    push_cast
    field_simp
    linarith

abbrev Small := Matrix (Fin 2) (Fin 2) ℚ

def Z (x y : ℝ) : Plane := Complex.I • (1 : Plane) + upperPlane (x:ℂ) (y:ℂ)

def castSmall (M : Small) : Plane := M.map (Rat.castHom ℂ)

/-- Imaginary parts of the four entries, before imposing the real equations. -/
theorem imaginary {x y : ℝ} (A B C D : Small)
    (fix : castSmall A * Z x y + castSmall B =
        Z x y * (castSmall C * Z x y + castSmall D)) (i j : Fin 2) :
    (A i j : ℝ) - D i j =
      (C i 0:ℝ) * upperPlane x y 0 j + (C i 1:ℝ) * upperPlane x y 1 j +
      (upperPlane x y i 0 * (C 0 j:ℝ) + upperPlane x y i 1 * (C 1 j:ℝ)) := by
  have h := congrArg Complex.im (congrFun (congrFun fix i) j)
  fin_cases i <;> fin_cases j <;>
    simp [castSmall,Z,upperPlane,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_im,
      Complex.mul_re,Matrix.one_apply] at h ⊢ <;> linarith only [h]

theorem lower_zero {x y : ℝ} (indep : IndependentPair x y) (A B C D : Small)
    (fix : castSmall A * Z x y + castSmall B =
        Z x y * (castSmall C * Z x y + castSmall D)) :
    C = 0 ∧ A = D := by
  have h00 := imaginary A B C D fix 0 0
  have h01 := imaginary A B C D fix 0 1
  have h10 := imaginary A B C D fix 1 0
  simp [upperPlane] at h00 h01 h10
  have e₀ := indep (2*C 0 0) (C 0 1 + C 1 0) (A 0 0 - D 0 0) (by push_cast; linarith only [h00])
  have e₁ := indep (C 0 1) (C 0 0+C 1 1) (A 0 1 - D 0 1) (by push_cast; linarith only [h01])
  have e₂ := indep (C 1 0) (C 0 0+C 1 1) (A 1 0 - D 1 0) (by push_cast; linarith only [h10])
  have c0 : C = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith only [e₀.1,e₁.1,e₂.1,e₁.2.1]
  refine ⟨c0,?_⟩
  ext i j
  have h := imaginary A B C D fix i j
  rw [c0] at h
  simp [sub_eq_zero] at h
  exact h

theorem real_eq {x y : ℝ} (A B : Small)
    (fix : castSmall A * Z x y + castSmall B = Z x y * castSmall A)
    (i j : Fin 2) :
    (A i 0:ℝ) * upperPlane x y 0 j + (A i 1:ℝ) * upperPlane x y 1 j + B i j =
      upperPlane x y i 0 * (A 0 j:ℝ) + upperPlane x y i 1 * (A 1 j:ℝ) := by
  have h := congrArg Complex.re (congrFun (congrFun fix i) j)
  fin_cases i <;> fin_cases j <;>
    simp [castSmall,Z,upperPlane,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,
      Matrix.one_apply] at h ⊢ <;> linarith only [h]

theorem blocks_scalar {x y : ℝ} (indep : IndependentPair x y) (A B C D : Small)
    (fix : castSmall A * Z x y + castSmall B =
        Z x y * (castSmall C * Z x y + castSmall D)) :
    ∃ r : ℚ, A = r • (1 : Small) ∧ B = 0 ∧ C = 0 ∧ D = r • (1 : Small) := by
  obtain ⟨cz,ad⟩ := lower_zero indep A B C D fix
  subst D C
  have z : castSmall 0 = 0 := by ext i j; simp [castSmall]
  rw [z,zero_mul,zero_add] at fix
  have h01 := real_eq A B fix 0 1
  have h10 := real_eq A B fix 1 0
  simp [upperPlane] at h01 h10
  have e₁ := indep (A 0 1) (A 1 1-A 0 0) (B 0 1) (by push_cast; linarith only [h01])
  have e₂ := indep (A 1 0) (A 1 1-A 0 0) (-B 1 0) (by push_cast; linarith only [h10])
  have a : A = A 0 0 • (1 : Small) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      linarith only [e₁.1,e₂.1,e₁.2.1]
  refine ⟨A 0 0,a,?_,rfl,a⟩
  ext i j
  have h := real_eq A B fix i j
  rw [a] at h
  change B i j = 0
  fin_cases i <;> fin_cases j <;> simpa [mul_comm] using h


abbrev infinity : InfinitePlace ℚ := Rat.infinitePlace
def rationalMat (g : Rational ℚ) : Four ℂ :=
  (standard ℚ g).val.map (Rat.castHom ℂ)

def baseFrame (x y : ℝ) : Frame := Matrix.fromRows (Z x y) 1

theorem matrix_rigid {x y : ℝ} (h : IndependentPair x y) (M : Four ℚ) (P : Plane)
    (fixed : M.map (Rat.castHom ℂ) * baseFrame x y = baseFrame x y * P) :
    ∃ r : ℚ, M = r • (1 : Four ℚ) := by
  rw [← Matrix.fromBlocks_toBlocks M,Matrix.fromBlocks_map,baseFrame,
      Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,mul_one,mul_one,one_mul] at fixed
  obtain ⟨top,bot⟩ := Matrix.fromRows_inj fixed
  rw [← bot] at top
  obtain ⟨r,a,b,c,d⟩ := blocks_scalar h M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ top
  refine ⟨r,?_⟩
  rw [← Matrix.fromBlocks_toBlocks M,a,b,c,d]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem rational_read (g : Rational ℚ) :
    atPlace (infiniteRead infinity) (archMap ℚ g) = rationalMat g := by
  ext i j
  change infiniteRead infinity (algebraMap ℚ (InfiniteAdeleRing ℚ) ((standard ℚ g).val i j)) =
    (Rat.castHom ℂ) ((standard ℚ g).val i j)
  simp

theorem rational_mul (g h : Rational ℚ) :
    rationalMat (g*h) = rationalMat g * rationalMat h := by
  rw [← rational_read,← rational_read,← rational_read,map_mul,atPlace_mul]

theorem rational_one : rationalMat 1 = 1 := by
  unfold rationalMat
  rw [map_one,Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)]

theorem rational_scalar (g : Rational ℚ) (r : ℚ)
    (h : (standard ℚ g).val = r • (1 : Four ℚ)) :
    rationalMat g = (r:ℂ) • (1 : Four ℂ) := by
  unfold rationalMat
  rw [h]
  ext i j
  by_cases equal : i = j
  · simp [equal]
  · simp [equal]

theorem scalar_multiplier (g : Rational ℚ) (r : ℚ)
    (h : (standard ℚ g).val = r • (1 : Four ℚ)) :
    (multiplier ℚ g).val = r^2 := by
  have law : (standard ℚ g).valᵀ * Matrix.J (Fin 2) ℚ * (standard ℚ g).val =
      (multiplier ℚ g).val • Matrix.J (Fin 2) ℚ := g.property
  rw [h,Matrix.transpose_smul,transpose_one,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,mul_one,smul_smul,← sq] at law
  have e := congrFun (congrFun law (Sum.inl 0)) (Sum.inr 0)
  simpa [Matrix.J] using e.symm

def origin (x y : ℝ) : Arch ℚ :=
  upper (localized Rat.isReal_infinitePlace x) (localized Rat.isReal_infinitePlace y)

theorem origin_frame (x y : ℝ) :
    movingFrame (origin x y) infinity = baseFrame x y := by
  change (upperMatrix (localized Rat.isReal_infinitePlace x)
    (localized Rat.isReal_infinitePlace y)).map (infiniteRead Rat.infinitePlace) *
    basisFrame = _
  have eq : (upperPlane (localized Rat.isReal_infinitePlace x)
      (localized Rat.isReal_infinitePlace y)).map (infiniteRead Rat.infinitePlace) =
      upperPlane (x:ℂ) (y:ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperPlane,read_localized]
  rw [upperMatrix,fromBlocks_map,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _),eq,basisFrame,fromBlocks_mul_fromRows,
    one_mul,mul_one,Matrix.zero_mul,zero_add,one_mul]
  rfl

theorem origin_mult (x y : ℝ) : normMultiplier ℚ (origin x y) = 1 := by
  change (∏ v : InfinitePlace ℚ, infiniteRead v (1 : InfiniteAdeleRing ℚ)) = 1
  simp

theorem frame_left (g : Rational ℚ) (a : Arch ℚ) :
    (point (archMap ℚ g * a)).val.1 infinity = rationalMat g * (point a).val.1 infinity := by
  change movingFrame (archMap ℚ g * a) infinity = rationalMat g * movingFrame a infinity
  rw [movingFrame,atPlace_mul,rational_read,Matrix.mul_assoc]
  rfl

theorem mult_left (g : Rational ℚ) (a : Arch ℚ) :
    (point (archMap ℚ g * a)).val.2 = ((multiplier ℚ g).val:ℂ) * (point a).val.2 := by
  change normMultiplier ℚ (archMap ℚ g * a) = _ * normMultiplier ℚ a
  rw [map_mul]
  congr 1
  change (∏ v : InfinitePlace ℚ, infiniteRead v
    (algebraMap ℚ (InfiniteAdeleRing ℚ) (multiplier ℚ g).val)) = _
  rw [Fintype.prod_unique]
  simp


theorem rational_cancel (g : Rational ℚ) (W : Frame) :
    rationalMat g⁻¹ * (rationalMat g * W) = W := by
  rw [← Matrix.mul_assoc,← rational_mul,inv_mul_cancel,rational_one,Matrix.one_mul]

theorem bottom_base (x y : ℝ) (D : Plane) : bottom (baseFrame x y * D) = D := by
  rw [baseFrame,fromRows_mul,Matrix.one_mul]
  rfl

theorem frame_factor_unit (a b : FrameOrbit ℚ) (D : Plane)
    (h : b.val.1 infinity = a.val.1 infinity * D) : IsUnit D.det := by
  obtain ⟨_,g,rfl⟩ := a
  obtain ⟨_,l,rfl⟩ := b
  change atPlace (infiniteRead infinity) l * basisFrame =
    (atPlace (infiniteRead infinity) g * basisFrame) * D at h
  have p : atPlace (infiniteRead infinity) l⁻¹ * atPlace (infiniteRead infinity) l = 1 := by
    rw [← atPlace_mul,inv_mul_cancel,atPlace,map_one,Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have eq := congrArg (fun x : Frame => atPlace (infiniteRead infinity) l⁻¹ * x) h
  rw [← Matrix.mul_assoc,p,Matrix.one_mul,← Matrix.mul_assoc] at eq
  have mul (W : Frame) : bottom (W * D) = bottom W * D := rfl
  have right := congrArg bottom eq
  rw [mul] at right
  have e := congrArg Matrix.det right
  rw [show bottom basisFrame = (1:Plane) from rfl,det_one,det_mul] at e
  exact isUnit_of_mul_isUnit_right (e ▸ isUnit_one)

theorem rigid {x y : ℝ} (indep : IndependentPair x y) (g : Rational ℚ) (P : Plane)
    (fix : rationalMat g * baseFrame x y = baseFrame x y * P) :
    ∃ r : ℚ, r ≠ 0 ∧ (standard ℚ g).val = r • (1 : Four ℚ) ∧ P = (r:ℂ) • (1 : Plane) := by
  obtain ⟨r,m⟩ := matrix_rigid indep (standard ℚ g).val P fix
  have nz : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at m
    exact (standard ℚ g).ne_zero m
  rw [rational_scalar g r m,Matrix.smul_mul,Matrix.one_mul] at fix
  refine ⟨r,nz,m,?_⟩
  calc
    P = bottom (baseFrame x y * P) := (bottom_base x y P).symm
    _ = bottom (baseFrame x y * ((r:ℂ) • (1 : Plane))) := by rw [← fix,Matrix.mul_smul,Matrix.mul_one]
    _ = _ := bottom_base _ _ _


/-- The finite function has exactly the covariance forced by the rational
scalars. No assumptions about the noncentral correspondences enter here. -/
def CentralLaw (h : FinitePart ℚ → ℂ) : Prop :=
  ∀ (g : Rational ℚ) (r : ℚ), (standard ℚ g).val = r • (1 : Four ℚ) →
    ∀ b, h b = (r:ℂ)^2 * h (finiteMap ℚ g * b)

theorem scalar_action {K : Subgroup (FinitePart ℚ)} (f : sections K)
    (a : Arch ℚ) : CentralLaw (f.val (point a)) := by
  intro g r scalar b
  have nz : (r:ℂ) ≠ 0 := by
    have rne : r ≠ 0 := by
      intro zero
      rw [zero,zero_smul] at scalar
      exact (standard ℚ g).ne_zero scalar
    exact_mod_cast rne
  have frame (v : InfinitePlace ℚ) :
      (point (archMap ℚ g * a)).val.1 v = (point a).val.1 v * ((r:ℂ) • (1 : Plane)) := by
    rw [Subsingleton.elim v infinity,frame_left,rational_scalar _ _ scalar,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  have m : (point (archMap ℚ g * a)).val.2 = (point a).val.2 * (r:ℂ)^2 := by
    rw [mult_left,scalar_multiplier _ _ scalar,Rat.cast_pow,mul_comm]
  have e := f.property.2.2 (point a) (point (archMap ℚ g*a))
    (fun _ => (r:ℂ) • (1 : Plane)) _ frame m (finiteMap ℚ g * b)
  rw [f.property.1,Fintype.prod_unique,det_smul,det_one,Fintype.card_fin,mul_one] at e
  rw [e]
  field_simp

def mu (g : Rational ℚ) : ℂ := ((multiplier ℚ g).val : ℂ)

theorem mu_mul (g h : Rational ℚ) : mu (g*h) = mu g * mu h := by
  simp only [mu,map_mul,Units.val_mul,Rat.cast_mul]

theorem mu_ne (g : Rational ℚ) : mu g ≠ 0 := by
  unfold mu
  exact_mod_cast (multiplier ℚ g).ne_zero

/-- The archimedean components in a presentation of a marked frame. -/
structure Lift (x y : ℝ) (z : FrameOrbit ℚ) where
  g : Rational ℚ
  D : Plane
  eq : z.val.1 infinity = rationalMat g * baseFrame x y * D

variable {x y : ℝ} {z : FrameOrbit ℚ}

theorem Lift.det_ne (l : Lift x y z) : l.D.det ≠ 0 := by
  refine (frame_factor_unit (point (archMap ℚ l.g * origin x y)) z l.D ?_).ne_zero
  rw [frame_left]
  change _ = rationalMat _ * movingFrame (origin x y) infinity * _
  rw [origin_frame,l.eq]

theorem compare_lifts (indep : IndependentPair x y) (l k : Lift x y z) :
    ∃ r : ℚ, r ≠ 0 ∧ (standard ℚ (k.g⁻¹*l.g)).val = r • (1 : Four ℚ) ∧
      k.D = (r:ℂ) • l.D ∧ mu l.g = mu k.g * (r:ℂ)^2 := by
  have same := congrArg (fun M : Frame => rationalMat k.g⁻¹ * M) (l.eq.symm.trans k.eq)
  change rationalMat k.g⁻¹ * (rationalMat l.g * baseFrame x y * l.D) =
    rationalMat k.g⁻¹ * (rationalMat k.g * baseFrame x y * k.D) at same
  have eq : rationalMat (k.g⁻¹*l.g) * baseFrame x y * l.D = baseFrame x y * k.D := by
    rw [rational_mul]
    simp only [Matrix.mul_assoc] at same ⊢
    rw [same,rational_cancel]
  have fix : rationalMat (k.g⁻¹*l.g) * baseFrame x y = baseFrame x y * (k.D * l.D⁻¹) := by
    rw [← Matrix.mul_assoc,← eq,Matrix.mul_assoc _ l.D,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr l.det_ne),Matrix.mul_one]
  obtain ⟨r,nz,sc,_⟩ := rigid indep _ _ fix
  rw [rational_scalar _ _ sc,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    ← Matrix.mul_smul] at eq
  have e : (r:ℂ) • l.D = k.D := by
    simpa only [bottom_base] using congrArg bottom eq
  refine ⟨r,nz,sc,e.symm,?_⟩
  have m : mu (k.g⁻¹*l.g) = (r:ℂ)^2 := by rw [mu,scalar_multiplier _ _ sc,Rat.cast_pow]
  rw [← m,← mu_mul,mul_inv_cancel_left]

def Lift.eval (l : Lift x y z) (h : FinitePart ℚ → ℂ) (b : FinitePart ℚ) : ℂ :=
  (z.val.2 / mu l.g)^3 / l.D.det^2 * h ((finiteMap ℚ l.g)⁻¹ * b)

theorem Lift.independent (indep : IndependentPair x y) {h : FinitePart ℚ → ℂ}
    (law : CentralLaw h) (l k : Lift x y z) (b : FinitePart ℚ) : l.eval h b = k.eval h b := by
  obtain ⟨r,nz,sc,eq,m⟩ := compare_lifts indep l k
  have e := law _ _ sc ((finiteMap ℚ l.g)⁻¹ * b)
  rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left] at e
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast nz
  rw [Lift.eval,Lift.eval,eq,m,det_smul,Fintype.card_fin,e]
  field_simp [mu_ne k.g,l.det_ne]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


import Foundations.Substitutions.Dynamics.SignedBlockBudget

/-! Explicit physical gaps from the orbit determinant, and typed packing.

The determinant of the orbit of a bounded difference factors over its length
and all contracted coordinates. This bounds the physical gap below, with the
exact finite-place gain `|det M|^k`. Separation is only ever applied to the
difference of two competing vectors, never to a witness `c` of `Near`. -/

namespace PisotSpec.NormGapPacking

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget

variable {n : ℕ}

/-- The gap estimate, on the full contracted space. -/
theorem norm_gap (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ g : ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 < g ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ k E, E ≠ 0 → Cong sigma k E →
        g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖ := by
  classical
  let C := sigma.mat.map (Int.castRingHom ℂ)
  have poly : sigma.mat.charpoly.map (Int.castRingHom ℂ) = C.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have qpoly : (sigma.mat.map (Int.castRingHom ℚ)).charpoly.map (algebraMap ℚ ℂ) = C.charpoly := by
    rw [Matrix.charpoly_map, Polynomial.map_map, ← poly]
    congr 1
  have sep : C.charpoly.Separable := by rw [← qpoly]; exact irreducible.separable.map
  obtain ⟨_,_,_,inner⟩ := pisot
  rw [poly] at inner
  have card : C.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let Z := C.charpoly.roots.toFinset
  have cardZ : Z.card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep), card]
  have exi (z : ℂ) (hz : z ∈ Z) : ∃ η : Fin n → ℂ, η ≠ 0 ∧ η ᵥ* C = z • η := by
    have det : (Matrix.scalar (Fin n) z - C).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hz)).2
    obtain ⟨η,nonzero,kernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
    refine ⟨η,nonzero,?_⟩
    rw [Matrix.vecMul_sub, sub_eq_zero] at kernel
    rw [← kernel, Matrix.scalar_apply, Matrix.vecMul_diagonal_const]
    ext i; simp [mul_comm]
  choose η₀ η₀ne η₀eig using exi
  let lv : Fin n → ℂ := fun i => (ell i : ℂ)
  have lvne : lv ≠ 0 := by
    intro h
    have := congrFun h letter
    simp only [lv, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (lengths.1 letter).ne' this
  have lveig : lv ᵥ* C = (beta:ℂ) • lv := by
    ext b
    have h := congrArg (fun x : ℝ => (x : ℂ)) (lengths.2 b)
    push_cast at h
    simp only [Matrix.vecMul, dotProduct, lv, C, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Int.coe_castRingHom]
    rw [mul_comm, h]
  have bZ : (beta:ℂ) ∈ Z := by
    have det : (Matrix.scalar (Fin n) (beta:ℂ) - C).det = 0 := by
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨lv,lvne,?_⟩
      rw [Matrix.vecMul_sub, sub_eq_zero, lveig, Matrix.scalar_apply, Matrix.vecMul_diagonal_const]
      ext i; simp [mul_comm]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero,
      Polynomial.IsRoot, Matrix.eval_charpoly]
    exact det
  let b : Z := ⟨beta,bZ⟩
  let η (z : Z) : Fin n → ℂ := if z = b then lv else η₀ z.1 z.2
  have ηne (z : Z) : η z ≠ 0 := by simp only [η]; split_ifs; exacts [lvne, η₀ne _ _]
  have ηeig (z : Z) : η z ᵥ* C = z.1 • η z := by
    simp only [η]; split_ifs with h
    · rw [h]; exact lveig
    · exact η₀eig _ _
  have indep : LinearIndependent ℂ η := by
    apply Module.End.eigenvectors_linearIndependent' (Matrix.vecMulLinear C) (fun z : Z => z.1)
      Subtype.val_injective η
    intro z
    exact ⟨Module.End.mem_eigenspace_iff.mpr (ηeig z), ηne z⟩
  let e : Fin n ≃ Z := (Fintype.equivFinOfCardEq (by simp [cardZ])).symm
  let P : Matrix (Fin n) (Fin n) ℂ := fun i => η (e i)
  have detP : P.det ≠ 0 := by
    have rows : LinearIndependent ℂ P.row := indep.comp e e.injective
    have := (Matrix.linearIndependent_rows_iff_isUnit).mp rows
    exact ((Matrix.isUnit_iff_isUnit_det P).mp this).ne_zero
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde fun i => (e i).1
  have detV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    (Subtype.val_injective.comp e.injective)
  let cst (D : Fin n → ℤ) : Fin n → ℂ := fun i => (D i : ℂ)
  have cast (D : Fin n → ℤ) : cst (sigma.mat *ᵥ D) = C *ᵥ cst D := by
    ext i; simp [Matrix.mulVec, dotProduct, C, cst]
  have step (z : Z) (D : Fin n → ℤ) : η z ⬝ᵥ cst (sigma.mat *ᵥ D) = z.1 * (η z ⬝ᵥ cst D) := by
    rw [cast, Matrix.dotProduct_mulVec, ηeig, smul_dotProduct, smul_eq_mul]
  have steps (z : Z) (D : Fin n → ℤ) (j : ℕ) :
      η z ⬝ᵥ cst ((sigma.mat^j) *ᵥ D) = z.1^j * (η z ⬝ᵥ cst D) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, step, ih, pow_succ']; ring
  have factor (D : Fin n → ℤ) : P.det * ((orbitMatrix sigma.mat D).det : ℂ) =
      (∏ z : Z, η z ⬝ᵥ cst D) * V.det := by
    have m : P * (orbitMatrix sigma.mat D).map (Int.castRingHom ℂ) =
        Matrix.diagonal (fun i => η (e i) ⬝ᵥ cst D) * V := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_apply]
      change η (e i) ⬝ᵥ cst ((sigma.mat^(j:ℕ)) *ᵥ D) = _
      rw [steps]
      change _ = _ * (e i).1^(j:ℕ)
      ring
    have d := congrArg Matrix.det m
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at d
    have c : ((orbitMatrix sigma.mat D).map (Int.castRingHom ℂ)).det =
        ((orbitMatrix sigma.mat D).det : ℂ) := ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at d
    rw [d]
    congr 1
    exact e.prod_comp fun z => η z ⬝ᵥ cst D
  let I := {z : Z // z ≠ b}
  let H : (Fin n → ℤ) →+ (I → ℂ) :=
    { toFun := fun D z => η z.1 ⬝ᵥ cst D
      map_zero' := by ext; simp [dotProduct, cst]
      map_add' := fun D E => by ext; simp [dotProduct, cst, mul_add, Finset.sum_add_distrib] }
  have small (z : I) : ‖z.1.1‖₊ < 1 := inner _ (Multiset.mem_toFinset.mp z.1.2)
    fun h => z.2 (Subtype.ext h)
  let θ : NNReal := Finset.univ.sup fun z : I => ‖z.1.1‖₊
  have θ1 : θ < 1 := (Finset.sup_lt_iff (by simp)).mpr fun z _ => small z
  refine ⟨I,inferInstance,H,θ,‖P.det‖/‖V.det‖,θ.2,by exact_mod_cast θ1,
    div_pos (norm_pos_iff.mpr detP) (norm_pos_iff.mpr detV),fun D => ?_,fun k E hE hk => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg θ.2 (norm_nonneg _))).mpr
    intro z
    change ‖η z.1 ⬝ᵥ cst (sigma.mat *ᵥ D)‖ ≤ _
    rw [step, norm_mul]
    have h : ‖z.1.1‖₊ ≤ θ := Finset.le_sup (f := fun z : I => ‖z.1.1‖₊) (Finset.mem_univ z)
    exact mul_le_mul (by exact_mod_cast h) (norm_le_pi_norm (H D) z) (norm_nonneg _) θ.2
  · obtain ⟨u,rfl⟩ := hk
    have u0 : u ≠ 0 := by rintro rfl; exact hE (Matrix.mulVec_zero _)
    have orb : orbitMatrix sigma.mat ((sigma.mat^k) *ᵥ u) =
        sigma.mat^k * orbitMatrix sigma.mat u := by
      ext i j
      change ((sigma.mat^(j:ℕ)) *ᵥ ((sigma.mat^k) *ᵥ u)) i = ((sigma.mat^k) *ᵥ ((sigma.mat^(j:ℕ)) *ᵥ u)) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add, add_comm]
    have one : (1:ℝ) ≤ |((orbitMatrix sigma.mat u).det : ℝ)| := by
      exact_mod_cast Int.one_le_abs (orbit_det_ne_zero sigma.mat irreducible u u0)
    have f := congrArg norm (factor ((sigma.mat^k) *ᵥ u))
    rw [norm_mul, norm_mul, orb, Matrix.det_mul, Matrix.det_pow, norm_prod,
      Fintype.prod_eq_mul_prod_subtype_ne _ b] at f
    have lead : ‖η b ⬝ᵥ cst ((sigma.mat^k) *ᵥ u)‖ =
        |observedLength ell ((sigma.mat^k) *ᵥ u)| := by
      have e : η b ⬝ᵥ cst ((sigma.mat^k) *ᵥ u) =
          ((observedLength ell ((sigma.mat^k) *ᵥ u) : ℝ) : ℂ) := by
        simp [η, lv, cst, dotProduct, observedLength]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
    rw [lead] at f
    have size : ‖((sigma.mat.det^k * (orbitMatrix sigma.mat u).det : ℤ) : ℂ)‖ =
        |(sigma.mat.det : ℝ)|^k * |((orbitMatrix sigma.mat u).det : ℝ)| := by
      rw [Complex.norm_intCast]
      push_cast
      rw [abs_mul, abs_pow]
    rw [size] at f
    have vp := norm_pos_iff.mpr detV
    rw [div_mul_eq_mul_div, div_le_iff₀ vp]
    change _ ≤ |observedLength ell ((sigma.mat^k) *ᵥ u)| *
      (∏ z : I, ‖η z.1 ⬝ᵥ cst ((sigma.mat^k) *ᵥ u)‖) * ‖V.det‖
    rw [← f]
    have q : 0 ≤ ‖P.det‖ * |(sigma.mat.det : ℝ)|^k :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_left one q]

/-- Typed gap: contracted bounds for a pair of types give a physical gap. -/
theorem typed_gap {sigma : Subst n} {ell : Fin n → ℝ} {I : Type} [Fintype I]
    (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k : ℕ) (E : Fin n → ℤ) (ne : E ≠ 0) (hk : Cong sigma k E) (r : I → ℝ)
    (inside : ∀ z, ‖H E z‖ ≤ r z) (pos : 0 < ∏ z, r z) :
    g * |(sigma.mat.det : ℝ)|^k / ∏ z, r z ≤ |observedLength ell E| := by
  rw [div_le_iff₀ pos]
  refine (gap k E ne hk).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact Finset.prod_le_prod (fun z _ => norm_nonneg _) fun z _ => inside z

/-- Three points of a segment of length `u`. -/
theorem segment_triple (x y z a u : ℝ) (xy : x ≤ y) (yz : y ≤ z) (lo : a ≤ x) (hi : z ≤ a+u) :
    |y-x| * |z-y| * |z-x| ≤ u^3/4 := by
  rw [abs_of_nonneg (sub_nonneg.mpr xy), abs_of_nonneg (sub_nonneg.mpr yz),
    abs_of_nonneg (sub_nonneg.mpr (xy.trans yz))]
  have s0 : 0 ≤ z-x := sub_nonneg.mpr (xy.trans yz)
  have am : (y-x)*(z-y) ≤ (z-x)^2/4 := by nlinarith [sq_nonneg ((y-x)-(z-y))]
  have c : (z-x)^3 ≤ u^3 := pow_le_pow_left₀ s0 (by linarith) 3
  nlinarith [mul_le_mul_of_nonneg_right am s0]

/-- Three competing vectors together: the span of a triple is larger than two
separate gap bounds whenever the contracted triple product is small. -/
theorem three_mark_span {sigma : Subst n} {ell : Fin n → ℝ} {I : Type} [Fintype I]
    (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ) (hg : 0 ≤ g)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k : ℕ) (E₀ E₁ E₂ : Fin n → ℤ) (ne₀ : E₁-E₀ ≠ 0) (ne₁ : E₂-E₁ ≠ 0) (ne₂ : E₂-E₀ ≠ 0)
    (c₀ : Cong sigma k (E₁-E₀)) (c₁ : Cong sigma k (E₂-E₁))
    (le₀ : observedLength ell E₀ ≤ observedLength ell E₁)
    (le₁ : observedLength ell E₁ ≤ observedLength ell E₂) (Q s₀ : ℝ)
    (triple : ∏ z, (‖H (E₁-E₀) z‖ * ‖H (E₂-E₁) z‖ * ‖H (E₂-E₀) z‖) ≤ Q) (hQ : 0 < Q)
    (size : s₀^3 * Q ≤ 4 * (g * |(sigma.mat.det : ℝ)|^k)^3) :
    s₀ ≤ observedLength ell E₂ - observedLength ell E₀ := by
  have c₂ : Cong sigma k (E₂-E₀) := by
    have e : E₂-E₀ = (E₂-E₁)+(E₁-E₀) := by abel
    rw [e]; exact c₁.add c₀
  let G := g * |(sigma.mat.det : ℝ)|^k
  have G0 : 0 ≤ G := mul_nonneg hg (pow_nonneg (abs_nonneg _) _)
  have h₀ := gap k _ ne₀ c₀
  have h₁ := gap k _ ne₁ c₁
  have h₂ := gap k _ ne₂ c₂
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr le₀)] at h₀
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr le₁)] at h₁
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr (le₀.trans le₁))] at h₂
  set x := observedLength ell E₁ - observedLength ell E₀ with hx
  set y := observedLength ell E₂ - observedLength ell E₁ with hy
  have hs : observedLength ell E₂ - observedLength ell E₀ = x+y := by rw [hx, hy]; ring
  rw [hs] at h₂ ⊢
  have x0 : 0 ≤ x := sub_nonneg.mpr le₀
  have y0 : 0 ≤ y := sub_nonneg.mpr le₁
  let p := ∏ z, ‖H (E₁-E₀) z‖
  let q := ∏ z, ‖H (E₂-E₁) z‖
  let t := ∏ z, ‖H (E₂-E₀) z‖
  have p0 : 0 ≤ p := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have q0 : 0 ≤ q := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have t0 : 0 ≤ t := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have pqt : p*q*t ≤ Q := by
    simp only [p, q, t, ← Finset.prod_mul_distrib]; exact triple
  have all : G^3 ≤ (x*p)*(y*q)*((x+y)*t) := by
    have a : G*G ≤ (x*p)*(y*q) := mul_le_mul h₀ h₁ G0 (mul_nonneg x0 p0)
    calc
      G^3 = G*G*G := by ring
      _ ≤ _ := mul_le_mul a h₂ G0 (mul_nonneg (mul_nonneg x0 p0) (mul_nonneg y0 q0))
  have am : x*y*(x+y) ≤ (x+y)^3/4 := by
    nlinarith [mul_nonneg (add_nonneg x0 y0) (sq_nonneg (x-y))]
  have xy0 : 0 ≤ x*y*(x+y) := mul_nonneg (mul_nonneg x0 y0) (add_nonneg x0 y0)
  have cube : s₀^3 * Q ≤ (x+y)^3 * Q := by
    calc
      _ ≤ 4*G^3 := size
      _ ≤ 4*((x*y*(x+y))*(p*q*t)) := by
        have e : (x*p)*(y*q)*((x+y)*t) = (x*y*(x+y))*(p*q*t) := by ring
        rw [e] at all; linarith
      _ ≤ 4*((x*y*(x+y))*Q) := by
        have := mul_le_mul_of_nonneg_left pqt xy0; linarith
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right am hQ.le; linarith
  have : s₀^3 ≤ (x+y)^3 := le_of_mul_le_mul_right cube hQ
  by_contra! lt
  have := pow_lt_pow_left₀ lt (add_nonneg x0 y0) (by norm_num : 3 ≠ 0)
  linarith

/-! ### Packing with ordered types -/

/-- Ordered typed packing: gaps depend on both types. -/
theorem typed_packing {α : Type*} (s : Finset α) (f w : α → ℝ) (a b Wm : ℝ) (hab : a ≤ b)
    (hW : 0 ≤ Wm) (wpos : ∀ x ∈ s, 0 < w x) (wle : ∀ x ∈ s, w x ≤ Wm)
    (inside : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b)
    (apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → (w x + w y)/2 ≤ f y - f x) :
    ∑ x ∈ s, w x ≤ (b-a) + Wm := by
  classical
  have key : (∀ x ∈ s, 0 < w x) → (∀ x ∈ s, w x ≤ Wm) → (∀ x ∈ s, a ≤ f x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → (w x + w y)/2 ≤ f y - f x) →
      ∀ x ∈ s, (∀ y ∈ s, f y ≤ f x) → ∑ y ∈ s, w y ≤ f x - a + w x/2 + Wm/2 := by
    clear wpos wle inside apart
    induction s using Finset.induction_on_max_value f with
    | empty => intro _ _ _ _ x hx; simp at hx
    | insert c s hc top ih =>
      intro wp wl lo ap x hx mx
      have xc : x = c := by
        by_contra ne
        have h := ap c (Finset.mem_insert_self _ _) x hx (Ne.symm ne)
          (mx c (Finset.mem_insert_self _ _))
        rcases Finset.mem_insert.mp hx with h' | h'
        · exact ne h'
        · have := top x h'
          linarith [wp x hx, wp c (Finset.mem_insert_self _ _)]
      subst xc
      rw [Finset.sum_insert hc]
      have wc := wl x (Finset.mem_insert_self _ _)
      have lc := lo x (Finset.mem_insert_self _ _)
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simp; linarith
      · obtain ⟨y,hy,my⟩ := Finset.exists_max_image s f ne
        have h := ih (fun z hz => wp z (Finset.mem_insert_of_mem hz))
          (fun z hz => wl z (Finset.mem_insert_of_mem hz))
          (fun z hz => lo z (Finset.mem_insert_of_mem hz))
          (fun z hz z' hz' => ap z (Finset.mem_insert_of_mem hz) z' (Finset.mem_insert_of_mem hz'))
          y hy my
        have yx : y ≠ x := by rintro rfl; exact hc hy
        have g := ap y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self _ _) yx (top y hy)
        linarith
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp; linarith
  · obtain ⟨x,hx,mx⟩ := Finset.exists_max_image s f ne
    have h := key wpos wle (fun x hx => (inside x hx).1) apart x hx mx
    linarith [wle x hx, (inside x hx).2]

/-- If any three points span at least `s₀`, the average gap is `s₀/2`. -/
theorem triple_packing {α : Type*} (s : Finset α) (f : α → ℝ) (a b s₀ : ℝ) (hs : 0 < s₀) (hab : a ≤ b)
    (inside : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b)
    (span : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → x ≠ z → f x ≤ f y → f y ≤ f z →
      s₀ ≤ f z - f x) : (s.card : ℝ) * (s₀/2) ≤ (b-a) + s₀ := by
  classical
  let bin (x : α) : ℕ := ⌊(f x - a)/s₀⌋₊
  have fiber (t : ℕ) : (s.filter fun x => bin x = t).card ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp big
    have close {x y : α} (hx : x ∈ s.filter fun x => bin x = t)
        (hy : y ∈ s.filter fun x => bin x = t) : f y - f x < s₀ := by
      obtain ⟨xs,xb⟩ := Finset.mem_filter.mp hx
      obtain ⟨ys,yb⟩ := Finset.mem_filter.mp hy
      have nx : 0 ≤ (f x - a)/s₀ := div_nonneg (by linarith [(inside x xs).1]) hs.le
      have l := Nat.floor_le nx
      have u := Nat.lt_floor_add_one ((f y - a)/s₀)
      change (bin x : ℝ) ≤ _ at l
      change _ < (bin y : ℝ) + 1 at u
      rw [xb] at l
      rw [yb] at u
      have : (f y - a)/s₀ - (f x - a)/s₀ < 1 := by linarith
      rw [← sub_div, div_lt_one hs] at this
      linarith
    have ms {x : α} (h : x ∈ s.filter fun x => bin x = t) : x ∈ s := (Finset.mem_filter.mp h).1
    have no {x y z : α} (hx : x ∈ s.filter fun x => bin x = t)
        (hy : y ∈ s.filter fun x => bin x = t) (hz : z ∈ s.filter fun x => bin x = t)
        (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (l₁ : f x ≤ f y) (l₂ : f y ≤ f z) : False :=
      absurd (span x (ms hx) y (ms hy) z (ms hz) xy yz xz l₁ l₂) (not_le_of_gt (close hx hz))
    rcases le_total (f x) (f y) with h₁ | h₁ <;> rcases le_total (f y) (f z) with h₂ | h₂ <;>
      rcases le_total (f x) (f z) with h₃ | h₃
    · exact no hx hy hz xy yz xz h₁ h₂
    · exact no hx hy hz xy yz xz h₁ h₂
    · exact no hx hz hy xz yz.symm xy h₃ h₂
    · exact no hz hx hy xz.symm xy yz.symm h₃ h₁
    · exact no hy hx hz xy.symm xz yz h₁ h₃
    · exact no hy hz hx yz xz.symm xy.symm h₂ h₃
    · exact no hz hy hx yz.symm xy.symm xz.symm h₂ h₁
    · exact no hz hy hx yz.symm xy.symm xz.symm h₂ h₁
  have c := Finset.card_le_mul_card_image_of_maps_to (s := s)
    (t := Finset.range (⌊(b-a)/s₀⌋₊+1)) (f := bin) (by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(inside x hx).2]) hs.le)))) 2
      (fun t _ => fiber t)
  rw [Finset.card_range] at c
  have fl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hs.le)
  have c' : (s.card : ℝ) ≤ 2*((⌊(b-a)/s₀⌋₊ : ℝ)+1) := by exact_mod_cast c
  have : (s.card : ℝ) ≤ 2*((b-a)/s₀+1) := by linarith
  calc
    _ ≤ 2*((b-a)/s₀+1)*(s₀/2) := mul_le_mul_of_nonneg_right this (half_pos hs).le
    _ = _ := by field_simp

/-! ### The estimate on actual rows -/

/-- A long interior interval of one prescribed return row. The two sheets and
their exact anchor are retained; no cut of one sheet equals a placed cut of
the other. -/
theorem two_sheet_window (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {F : Type*} [NormedAddCommGroup F]
    (H : (Fin n → ℤ) →+ F) (k : ℕ) (δ : ℝ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    (X : ℝ) (D₀ : ℕ)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (m : ℕ) (root : Fin n) (t₁ t₂ : ℝ) (A : Fin n → ℤ), D₀ ≤ m ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      t₁+X ≤ len ell (sigma.iter m root) ∧ t₂+X ≤ len ell (sigma.iter m root) ∧
      Cong sigma k A ∧ ‖H A‖ ≤ δ ∧ observedLength ell A = t₁-t₂ ∧
      ∀ i j, i < (sigma.iter m root).length → j < (sigma.iter m root).length →
        t₁ ≤ pos ell (sigma.iter m root) i → pos ell (sigma.iter m root) i ≤ t₁+X →
        t₂ ≤ pos ell (sigma.iter m root) j → pos ell (sigma.iter m root) j ≤ t₂+X →
        cut (sigma.iter m root) i ≠ cut (sigma.iter m root) j + A := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell
    ⟨o.1,Finset.mem_univ _⟩
  let μ := ell a₀
  have μpos : 0 < μ := lengths.1 _
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (X/μ)
  obtain ⟨d,root,N,rows⟩ := native_row sigma lengths hb o (trap.overlap o ho) real
  obtain ⟨M₁,cover⟩ := deep_row_covers sigma lengths expands o (trap.overlap o ho) (L₀+1)
  obtain ⟨M₂,tiny⟩ := decay N
  let m := max (max M₁ M₂) (max D₀ k)
  obtain ⟨r,t,same,anchor,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem⟩ := rows m
  let W := sigma.iter (d+m) root
  let z := pos ell W t.val - pos ell W r.val
  have state (x : Pair W W) (hx : x ∈ pairs) : OrderedSourceRefinement.read ell z x ∈ T := by
    have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
      induction l with
      | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
      | succ l ih =>
        intro c hc
        obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
        exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
    apply inside m
    rw [← labels]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨i,fits,covered⟩ := cover m (by omega) W z pairs ordered labels i₀ i₁ j₀ j₁ mem
  obtain ⟨p,hp,pi⟩ := covered i le_rfl (by omega)
  obtain ⟨q,hq,qi⟩ := covered (i+(L₀+1)) (by omega) le_rfl
  obtain ⟨p0,p1,p2,p3,po⟩ := (mem p).mp hp
  obtain ⟨q0,q1,q2,q3,qo⟩ := (mem q).mp hq
  let x₀ := pos ell W (i+1)
  have iW : i+(L₀+1) < W.length := by rw [← qi]; exact q.1.isLt
  have pyx : z + pos ell W p.2.val < x₀ := by
    have h := po.1
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sp := pos_succ ell W p.1.val p.1.isLt
    simp only [pi] at h sp
    change _ < pos ell W (i+1)
    rw [sp]; linarith
  have qyx : pos ell W (i+(L₀+1)) < z + pos ell W (q.2.val+1) := by
    have h := qo.2
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sq := pos_succ ell W q.2.val q.2.isLt
    rw [sq]
    simp only [qi] at h
    linarith
  have long : x₀ + X < pos ell W (i+(L₀+1)) := by
    have gain (j : ℕ) (h : i+1+j ≤ W.length) : pos ell W (i+1) + j*μ ≤ pos ell W (i+1+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : i+1+j < W.length := by omega
        have f : μ ≤ ell W[i+1+j] := least _ (Finset.mem_univ _)
        rw [← add_assoc, pos_succ ell W _ hj]
        push_cast
        linarith [ih hj.le]
    have := gain L₀ (by omega)
    have e : i+1+L₀ = i+(L₀+1) := by omega
    rw [e] at this
    have := (div_lt_iff₀ μpos).mp hL₀
    change pos ell W (i+1) + X < _
    linarith
  have Wlen : len ell W = pos ell W W.length := (pos_length ell W).symm
  have endX := pos_mono ell lengths.1 W iW.le
  have endY := pos_mono ell lengths.1 W (Nat.succ_le_of_lt q.2.isLt)
  rw [Nat.succ_eq_add_one] at endY
  let A := cut W t.val - cut W r.val
  have zA : z = observedLength ell A := by simp only [z, A, length_sub, pos_cut]
  have anchor' : A = (sigma.mat^m) *ᵥ N := anchor
  refine ⟨d+m,root,x₀,x₀-z,A,by omega,pos_nonneg ell lengths.1 W _,
    by have := pos_nonneg ell lengths.1 W p.2.val; linarith,
    by change _ ≤ len ell W; rw [Wlen]; linarith,
    by change _ ≤ len ell W; rw [Wlen]; linarith,
    by rw [anchor']; exact Cong.of_deeper (by omega) _,
    by rw [anchor']; exact tiny m (by omega),by rw [← zA]; ring,?_⟩
  intro i' j' iL jL ilo ihi jlo jhi e
  change i' < W.length at iL
  change j' < W.length at jL
  change x₀ ≤ pos ell W i' at ilo
  change pos ell W i' ≤ x₀+X at ihi
  change x₀-z ≤ pos ell W j' at jlo
  change pos ell W j' ≤ x₀-z+X at jhi
  change cut W i' = cut W j' + A at e
  have touch : z + pos ell W j' - pos ell W i' = 0 := by
    have := congrArg (observedLength ell) e
    rw [length_add, ← pos_cut, ← pos_cut, ← zA] at this
    linarith
  let c : Pair W W := (⟨i',iL⟩,⟨j',jL⟩)
  have flat : (OrderedSourceRefinement.read ell z c).2.2 = 0 := touch
  have lo₁ : i₀ ≤ i' := by
    by_contra! h
    have st := pos_strictMono ell lengths.1 W (show i' < i+1 by omega) (by omega)
    change pos ell W i' < x₀ at st
    linarith
  have hi₁ : i' < i₁ := by
    by_contra! h
    have st := pos_strictMono ell lengths.1 W (show q.1.val < i' by omega) iL.le
    rw [qi] at st
    linarith
  have lo₂ : j₀ ≤ j' := by
    by_contra! h
    have := pos_mono ell lengths.1 W (show j' ≤ p.2.val by omega)
    linarith
  have hi₂ : j' < j₁ := by
    by_contra! h
    have := pos_mono ell lengths.1 W (show q.2.val+1 ≤ j' by omega)
    linarith
  have inRow : c ∈ pairs := (mem c).mpr ⟨lo₁,hi₁,lo₂,hi₂,by
    constructor
    · change (OrderedSourceRefinement.read ell z c).2.2 < _
      rw [flat]; exact lengths.1 _
    · change _ < (OrderedSourceRefinement.read ell z c).2.2
      rw [flat]; exact neg_neg_of_pos (lengths.1 _)⟩
  exact noSeam _ (state c inRow) flat

theorem blockSum_sum (sigma : Subst n) {ι : Type*} (s : Finset ι) (b : ι → Fin n → ℝ) (w : ι → ℝ)
    (r : ℕ) (c : Fin n) :
    blockSum sigma (fun a => ∑ i ∈ s, w i * b i a) r c = ∑ i ∈ s, w i * blockSum sigma (b i) r c := by
  simp only [blockSum]
  generalize sigma.iter r c = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]

/-- Weighted count in one interval, all types in the same source blocks. -/
theorem weighted_lower (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {ι : Type*} [Fintype ι]
    (Mk : ι → (Fin n → ℤ) → Prop) (t : ℕ) (Dg : ι → Fin n → Finset ℕ)
    (rel : ∀ i, Reliable sigma (Mk i) t (Dg i)) (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i)
    (κ C : ℝ) (hκ : 0 ≤ κ) (hC : ∀ a, beta^t * ell a ≤ C)
    (digits : ∀ a, κ * (beta^t * ell a) ≤ ∑ i, w i * ((Dg i a).card : ℝ))
    (m : ℕ) (root : Fin n) (a b : ℝ) (ha : 0 ≤ a)
    (hab : b ≤ len ell (sigma.iter (m+t) root)) :
    κ*(b-a-2*C) ≤ ∑ i, w i * ((cuts ell (Mk i) (sigma.iter (m+t) root) a b).card : ℝ) := by
  classical
  let V := sigma.iter m root
  let W := sigma.iter (m+t) root
  have whole : W = V.flatMap (sigma.iter t) := sigma.iter_add m t root
  have posAt (q : ℕ) (hq : q < V.length) (j : ℕ) (hj : j ≤ (sigma.iter t V[q]).length) :
      pos ell W (st sigma t V q + j) = pos ell W (st sigma t V q) + pos ell (sigma.iter t V[q]) j := by
    have e := takeAt sigma t V q hq 0 (Nat.zero_le _)
    simp only [add_zero, List.take_zero, List.append_nil] at e
    unfold pos
    rw [whole, takeAt sigma t V q hq j hj, e, List.map_append, List.sum_append]
  have posStep (q : ℕ) (hq : q < V.length) :
      pos ell W (st sigma t V (q+1)) = pos ell W (st sigma t V q) + beta^t * ell V[q] := by
    have e := sigma.len_iter lengths t V[q]
    unfold len at e
    rw [st_step sigma t V q hq, posAt q hq _ le_rfl, pos_length, e]
  let good := (Finset.range V.length).filter fun q =>
    a ≤ pos ell W (st sigma t V q) ∧ pos ell W (st sigma t V (q+1)) ≤ b
  have open' {i : ι} {q j : ℕ}
      (h : (⟨q,j⟩ : (_ : ℕ) × ℕ) ∈ good.sigma fun q => Dg i (V.getD q root)) :
      ∃ hq : q < V.length, a ≤ pos ell W (st sigma t V q) ∧
        pos ell W (st sigma t V (q+1)) ≤ b ∧ j ∈ Dg i V[q] := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp h
    obtain ⟨hq,lo,hi⟩ := Finset.mem_filter.mp h₁
    have hq : q < V.length := Finset.mem_range.mp hq
    refine ⟨hq,lo,hi,?_⟩
    rwa [List.getD_eq_getElem _ _ hq] at h₂
  have card (i : ι) : ∑ q ∈ good, (Dg i (V.getD q root)).card ≤ (cuts ell (Mk i) W a b).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun x : (_ : ℕ) × ℕ => st sigma t V x.1 + x.2)
    · rintro ⟨q,j⟩ hx
      obtain ⟨hq,lo,hi,hj⟩ := open' hx
      obtain ⟨hjL,mk⟩ := rel i m root q hq j hj
      have hjL : j < (sigma.iter t V[q]).length := hjL
      have pj := pos_nonneg ell lengths.1 (sigma.iter t V[q]) j
      have below := pos_mono ell lengths.1 W
        (show st sigma t V q + j ≤ st sigma t V (q+1) by rw [st_step sigma t V q hq]; omega)
      apply Finset.mem_coe.mpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,below.trans hi,mk⟩
      · have up := st_mono sigma t V (Nat.succ_le_of_lt hq)
        rw [Nat.succ_eq_add_one, st_step sigma t V q hq] at up
        have e : st sigma t V V.length = W.length := by rw [st, List.take_length, whole]
        rw [e] at up
        dsimp only
        omega
      · dsimp only; rw [posAt q hq j hjL.le]; linarith
    · rintro ⟨q,j⟩ hx ⟨q',j'⟩ hy eq
      obtain ⟨hq,_,_,hj⟩ := open' hx
      obtain ⟨hq',_,_,hj'⟩ := open' hy
      obtain ⟨rfl,rfl⟩ := st_inj sigma t V hq hq' (rel i m root q hq j hj).1
        (rel i m root q' hq' j' hj').1 eq
      rfl
  let clip (x : ℝ) : ℝ := max (a+C) (min x (b-C))
  have blocks : clip (len ell W) - clip 0 ≤ ∑ q ∈ good, beta^t * ell (V.getD q root) := by
    have tele : clip (len ell W) - clip 0 = ∑ q ∈ Finset.range V.length,
        (clip (pos ell W (st sigma t V (q+1))) - clip (pos ell W (st sigma t V q))) := by
      rw [Finset.sum_range_sub (fun q => clip (pos ell W (st sigma t V q)))]
      have e : st sigma t V V.length = W.length := by rw [st, List.take_length, whole]
      have z : st sigma t V 0 = 0 := by simp [st]
      rw [e, z, pos_length, pos_zero]
      rfl
    rw [tele, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    have hq := Finset.mem_range.mp hq
    have ps := posStep q hq
    have cap := hC V[q]
    have lp : 0 < beta^t*ell V[q] := mul_pos (pow_pos hb _) (lengths.1 _)
    rw [List.getD_eq_getElem _ _ hq]
    split_ifs with g
    · simp only [clip]
      rcases max_cases (a+C) (min (pos ell W (st sigma t V (q+1))) (b-C)) with h | h <;>
      rcases max_cases (a+C) (min (pos ell W (st sigma t V q)) (b-C)) with h' | h' <;>
      rcases min_cases (pos ell W (st sigma t V (q+1))) (b-C) with u | u <;>
      rcases min_cases (pos ell W (st sigma t V q)) (b-C) with u' | u' <;>
        linarith [h.1,h.2,h'.1,h'.2,u.1,u.2,u'.1,u'.2]
    · rw [not_and_or, not_le, not_le] at g
      simp only [clip]
      rcases g with g | g
      · have x : min (pos ell W (st sigma t V (q+1))) (b-C) ≤ a+C :=
          (min_le_left _ _).trans (by linarith)
        have u : min (pos ell W (st sigma t V q)) (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
        rw [max_eq_left x, max_eq_left u, sub_self]
      · rw [min_eq_right (by linarith : b-C ≤ pos ell W (st sigma t V (q+1))),
          min_eq_right (by linarith : b-C ≤ pos ell W (st sigma t V q)), sub_self]
  have edge : b-a-2*C ≤ clip (len ell W) - clip 0 := by
    have C0 : 0 ≤ C := (mul_nonneg (pow_nonneg hb.le t) (lengths.1 root).le).trans (hC root)
    simp only [clip]
    have top : b-C ≤ min (len ell W) (b-C) :=
      le_min (by change _ ≤ len ell (sigma.iter (m+t) root); linarith) le_rfl
    have bottom : min 0 (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
    rw [max_eq_left bottom]
    linarith [le_max_right (a+C) (min (len ell W) (b-C))]
  calc
    κ*(b-a-2*C) ≤ κ*∑ q ∈ good, beta^t * ell (V.getD q root) :=
      mul_le_mul_of_nonneg_left (edge.trans blocks) hκ
    _ = ∑ q ∈ good, κ*(beta^t * ell (V.getD q root)) := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ good, ∑ i, w i * ((Dg i (V.getD q root)).card : ℝ) := Finset.sum_le_sum fun q _ => digits _
    _ = ∑ i, w i * ((∑ q ∈ good, (Dg i (V.getD q root)).card : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card i) (w0 i)

/-- General closing step. `pack` bounds the total weight of distinct competing
vectors in an interval; `average` is the exact signed source budget. -/
theorem pack_closes (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (ω : Fin n → ℝ) (ωpos : ∀ a, 0 < ω a)
    (right : ∀ a, ∑ c, (sigma.mat a c : ℝ) * ω c = beta * ω a)
    (p : ℕ) (prim : ∀ a c, a ∈ sigma.iter p c)
    {F : Type*} [NormedAddCommGroup F] (H : (Fin n → ℤ) →+ F) (k s : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    {ι : Type*} [Fintype ι] (Mk : ι → (Fin n → ℤ) → Prop)
    (unique : ∀ i j c, Mk i c → Mk j c → i = j)
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (Wm : ℝ)
    (pack : ∀ X, 0 ≤ X → ∀ t, ∀ P : Finset (ι × (Fin n → ℤ)),
      (∀ x ∈ P, t ≤ observedLength ell x.2 ∧ observedLength ell x.2 ≤ t+X ∧
        Near sigma H k δ (Mk x.1) x.2) →
      (∀ x ∈ P, ∀ y ∈ P, x.2 = y.2 → x = y) → ∑ x ∈ P, w x.1 ≤ X + Wm)
    (Dg : ι → Fin n → Finset ℕ) (rel : ∀ i, Reliable sigma (Mk i) s (Dg i))
    (reach : ∀ i a, ∀ j ∈ Dg i a, j < (sigma.iter s a).length)
    (average : 0 < ∑ a, ω a * ((∑ i, w i * ((Dg i a).card : ℝ)) - beta^s/2 * ell a))
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨r,hr⟩ := mixing sigma lengths expands ω ωpos right p prim _ average
  choose Dg' rel' _ card' using fun i => group_reliable sigma (Mk i) s r (Dg i) (rel i) (reach i)
  let tot (c : Fin n) : ℝ := ∑ i, w i * ((Dg' i c).card : ℝ)
  have budget (c : Fin n) : beta^s/2 * (beta^r * ell c) < tot c := by
    have h := hr c
    have e := blockSum_budget sigma lengths (fun a => ∑ i, w i * ((Dg i a).card : ℝ)) 1 (beta^s/2) r c
    simp only [one_mul] at e
    rw [e, blockSum_sum sigma Finset.univ (fun i a => ((Dg i a).card : ℝ)) w] at h
    simp only [tot, card']
    linarith
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  let C := beta^(r+s)*roof
  have hC (a : Fin n) : beta^(r+s)*ell a ≤ C :=
    mul_le_mul_of_nonneg_left (cap a) (pow_nonneg hb.le _)
  have lp (a : Fin n) : 0 < beta^(r+s)*ell a := mul_pos (pow_pos hb _) (lengths.1 a)
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun a => tot a/(beta^(r+s)*ell a)) ⟨o.1,Finset.mem_univ _⟩
  let κ := tot a₀/(beta^(r+s)*ell a₀)
  have digits (a : Fin n) : κ*(beta^(r+s)*ell a) ≤ tot a :=
    (le_div_iff₀ (lp a)).mp (least a (Finset.mem_univ _))
  have κhalf : 1/2 < κ := by
    rw [lt_div_iff₀ (lp a₀), pow_add]
    linarith [budget a₀]
  obtain ⟨X,hX0,hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ X + Wm < 2*(κ*(X-2*C)) := by
    have g : 0 < 2*κ-1 := by linarith
    refine ⟨(|Wm+4*κ*C|+1)/(2*κ-1),by positivity,?_⟩
    set X := (|Wm+4*κ*C|+1)/(2*κ-1) with hX
    have e : X*(2*κ-1) = |Wm+4*κ*C|+1 := by rw [hX]; exact div_mul_cancel₀ _ g.ne'
    nlinarith [le_abs_self (Wm+4*κ*C)]
  obtain ⟨m,root,t₁,t₂,A,hm,ht₁,ht₂,fit₁,fit₂,Ac,As,Al,apart⟩ :=
    two_sheet_window sigma lengths expands H k δ decay X (r+s) trap noSeam o ho real
  let W := sigma.iter m root
  obtain ⟨m',hm'⟩ : ∃ m', m = m'+(r+s) := ⟨m-(r+s),by omega⟩
  have low (t : ℝ) (ht : 0 ≤ t) (fit : t+X ≤ len ell W) :
      κ*(X-2*C) ≤ ∑ i, w i * ((cuts ell (Mk i) W t (t+X)).card : ℝ) := by
    have h := weighted_lower sigma lengths hb Mk (r+s) Dg' rel' w w0 κ C (by linarith) hC digits
      m' root t (t+X) ht (by rw [← hm']; exact fit)
    rw [← hm', add_sub_cancel_left] at h
    exact h
  have memC {i : ι} {a b : ℝ} {q : ℕ} (h : q ∈ cuts ell (Mk i) W a b) :
      q < W.length ∧ a ≤ pos ell W q ∧ pos ell W q ≤ b ∧ Mk i (cut W q) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp h₁,h₂⟩
  have strict {i j : ℕ} (hi : i < W.length) (hj : j < W.length) (e : cut W i = cut W j) : i = j := by
    have e : pos ell W i = pos ell W j := by rw [pos_cut, pos_cut, e]
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (pos_strictMono ell lengths.1 W h hj.le).ne
    · exact h
    · exact absurd e (pos_strictMono ell lengths.1 W h hi.le).ne'
  let idx (t : ℝ) : Finset ((_ : ι) × ℕ) := Finset.univ.sigma fun i => cuts ell (Mk i) W t (t+X)
  let P := (idx t₁).image fun x => (x.1, cut W x.2)
  let Q := (idx t₂).image fun x => (x.1, cut W x.2 + A)
  have mi {t : ℝ} {x : (_ : ι) × ℕ} (h : x ∈ idx t) : x.2 ∈ cuts ell (Mk x.1) W t (t+X) :=
    (Finset.mem_sigma.mp h).2
  have sumP : ∑ x ∈ P, w x.1 = ∑ i, w i * ((cuts ell (Mk i) W t₁ (t₁+X)).card : ℝ) := by
    rw [Finset.sum_image, Finset.sum_sigma]
    · exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    · rintro ⟨i,q⟩ hx ⟨i',q'⟩ hy e
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      have qq : q = q' := strict (memC (mi hx)).1 (memC (mi hy)).1 e
      subst qq
      rfl
  have sumQ : ∑ x ∈ Q, w x.1 = ∑ i, w i * ((cuts ell (Mk i) W t₂ (t₂+X)).card : ℝ) := by
    rw [Finset.sum_image, Finset.sum_sigma]
    · exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    · rintro ⟨i,q⟩ hx ⟨i',q'⟩ hy e
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      have qq : q = q' := strict (memC (mi hx)).1 (memC (mi hy)).1 (add_right_cancel e)
      subst qq
      rfl
  have crossNe : ∀ x ∈ P, ∀ y ∈ Q, x.2 ≠ y.2 := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a₁,a₂,a₃,_⟩ := memC (mi hx')
    obtain ⟨b₁,b₂,b₃,_⟩ := memC (mi hy')
    exact apart x'.2 y'.2 a₁ b₁ a₂ a₃ b₂ b₃
  have disjoint : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact crossNe x hx x hy rfl
  have total := pack X hX0 t₁ (P ∪ Q) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,a₂,a₃,mk⟩ := memC (mi hx')
      refine ⟨by rw [← pos_cut]; exact a₂,by rw [← pos_cut]; exact a₃,_,mk,?_,?_⟩
      · rw [sub_self]; exact ⟨0,Matrix.mulVec_zero _⟩
      · rw [sub_self, map_zero, norm_zero]; exact hδ.le
    · obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,a₂,a₃,mk⟩ := memC (mi hx')
      refine ⟨by rw [length_add, ← pos_cut, Al]; linarith,
        by rw [length_add, ← pos_cut, Al]; linarith,_,mk,?_,?_⟩
      · rw [add_sub_cancel_left]; exact Ac
      · rw [add_sub_cancel_left]; exact As) (by
    intro x hx y hy e
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
    · obtain ⟨⟨i,q⟩,hx',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨⟨i',q'⟩,hy',rfl⟩ := Finset.mem_image.mp h'
      have a := memC (mi hx')
      have b := memC (mi hy')
      have qq : q = q' := strict a.1 b.1 e
      subst qq
      have ii : i = i' := unique _ _ _ a.2.2.2 b.2.2.2
      rw [ii]
    · exact absurd e (crossNe x h y h')
    · exact absurd e.symm (crossNe y h' x h)
    · obtain ⟨⟨i,q⟩,hx',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨⟨i',q'⟩,hy',rfl⟩ := Finset.mem_image.mp h'
      have a := memC (mi hx')
      have b := memC (mi hy')
      have qq : q = q' := strict a.1 b.1 (add_right_cancel e)
      subst qq
      have ii : i = i' := unique _ _ _ a.2.2.2 b.2.2.2
      rw [ii])
  rw [Finset.sum_union disjoint, sumP, sumQ] at total
  linarith [low t₁ ht₁ fit₁, low t₂ ht₂ fit₂]

/-- Near vectors of two types with congruent residues. -/
theorem near_cong {sigma : Subst n} {F : Type*} [NormedAddCommGroup F] {H : (Fin n → ℤ) →+ F}
    {k : ℕ} {δ : ℝ} {Mk Mk' : (Fin n → ℤ) → Prop} {kk : ℕ} (le : kk ≤ k)
    (res : ∀ c c', Mk c → Mk' c' → Cong sigma kk (c'-c)) {E E' : Fin n → ℤ}
    (hE : Near sigma H k δ Mk E) (hE' : Near sigma H k δ Mk' E') : Cong sigma kk (E'-E) := by
  obtain ⟨c,mk,a,_⟩ := hE
  obtain ⟨c',mk',a',_⟩ := hE'
  have lift {D : Fin n → ℤ} (h : Cong sigma k D) : Cong sigma kk D := by
    obtain ⟨u,rfl⟩ := h
    exact Cong.of_deeper le u
  have e : E'-E = (E'-c') + ((c'-c) - (E-c)) := by abel
  rw [e]
  exact (lift a').add ((res c c' mk mk').sub (lift a))

/-- Typed ordered budget with explicit gaps. The gap between types `i` and `j`
is `g*|det M|^(K i j)` over the product of their contracted difference bounds.
A rare type with a small gap gets a small weight and nothing else pays. -/
theorem typed_norm_budget_closes (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (ω : Fin n → ℝ) (ωpos : ∀ a, 0 < ω a)
    (right : ∀ a, ∑ c, (sigma.mat a c : ℝ) * ω c = beta * ω a)
    (p : ℕ) (prim : ∀ a c, a ∈ sigma.iter p c)
    {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k s : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    {ι : Type*} [Fintype ι] (Mk : ι → (Fin n → ℤ) → Prop)
    (unique : ∀ i j c, Mk i c → Mk j c → i = j)
    (K : ι → ι → ℕ) (Kle : ∀ i j, K i j ≤ k)
    (residue : ∀ i j c c', Mk i c → Mk j c' → Cong sigma (K i j) (c'-c))
    (r : ι → ι → I → ℝ) (rpos : ∀ i j, 0 < ∏ z, r i j z)
    (contracted : ∀ i j E E', Near sigma H k δ (Mk i) E → Near sigma H k δ (Mk j) E' →
      ∀ z, ‖H (E'-E) z‖ ≤ r i j z)
    (w : ι → ℝ) (wpos : ∀ i, 0 < w i)
    (weights : ∀ i j, (w i + w j)/2 ≤ g * |(sigma.mat.det : ℝ)|^(K i j) / ∏ z, r i j z)
    (Dg : ι → Fin n → Finset ℕ) (rel : ∀ i, Reliable sigma (Mk i) s (Dg i))
    (reach : ∀ i a, ∀ j ∈ Dg i a, j < (sigma.iter s a).length)
    (average : 0 < ∑ a, ω a * ((∑ i, w i * ((Dg i a).card : ℝ)) - beta^s/2 * ell a))
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  apply pack_closes sigma lengths expands ω ωpos right p prim H k s δ hδ decay Mk unique w
    (fun i => (wpos i).le) (∑ i, w i) ?_ Dg rel reach average trap noSeam o ho real
  intro X hX t P hP distinct
  have h := typed_packing P (fun x => observedLength ell x.2) (fun x => w x.1) t (t+X) (∑ i, w i)
    (by linarith) (Finset.sum_nonneg fun i _ => (wpos i).le) (fun x _ => wpos _)
    (fun x _ => Finset.single_le_sum (fun i _ => (wpos i).le) (Finset.mem_univ _))
    (fun x hx => ⟨(hP x hx).1,(hP x hx).2.1⟩) (by
      intro x hx y hy ne le
      have nz : y.2-x.2 ≠ 0 := fun h => ne (distinct x hx y hy (sub_eq_zero.mp h).symm)
      have b := typed_gap H g gap (K x.1 y.1) (y.2-x.2) nz
        (near_cong (Kle _ _) (residue x.1 y.1) (hP x hx).2.2 (hP y hy).2.2) (r x.1 y.1)
        (contracted x.1 y.1 x.2 y.2 (hP x hx).2.2 (hP y hy).2.2) (rpos _ _)
      rw [length_sub, abs_of_nonneg (sub_nonneg.mpr le)] at b
      exact (weights x.1 y.1).trans b)
  rw [add_sub_cancel_left] at h
  exact h

/-- Repaired uniform rule: triples instead of single gaps. -/
theorem triple_norm_budget_closes (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (ω : Fin n → ℝ) (ωpos : ∀ a, 0 < ω a)
    (right : ∀ a, ∑ c, (sigma.mat a c : ℝ) * ω c = beta * ω a)
    (p : ℕ) (prim : ∀ a c, a ∈ sigma.iter p c)
    {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ) (hg : 0 ≤ g)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k s : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    (Mk : (Fin n → ℤ) → Prop)
    (residue : ∀ c c', Mk c → Mk c' → Cong sigma k (c'-c))
    (Q s₀ : ℝ) (hQ : 0 < Q) (hs : 0 < s₀)
    (triple : ∀ E₀ E₁ E₂, Near sigma H k δ Mk E₀ → Near sigma H k δ Mk E₁ →
      Near sigma H k δ Mk E₂ →
      ∏ z, (‖H (E₁-E₀) z‖ * ‖H (E₂-E₁) z‖ * ‖H (E₂-E₀) z‖) ≤ Q)
    (size : s₀^3 * Q ≤ 4 * (g * |(sigma.mat.det : ℝ)|^k)^3)
    (Dg : Fin n → Finset ℕ) (rel : Reliable sigma Mk s Dg)
    (reach : ∀ a, ∀ j ∈ Dg a, j < (sigma.iter s a).length)
    (average : 0 < ∑ a, ω a * (s₀/2 * ((Dg a).card : ℝ) - beta^s/2 * ell a))
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  apply pack_closes sigma lengths expands ω ωpos right p prim H k s δ hδ decay
    (fun _ : Unit => Mk) (fun _ _ _ _ _ => rfl) (fun _ => s₀/2) (fun _ => (half_pos hs).le) s₀ ?_
    (fun _ => Dg) (fun _ => rel) (fun _ => reach) (by simpa using average) trap noSeam o ho real
  intro X hX t P hP distinct
  have h := triple_packing P (fun x => observedLength ell x.2) t (t+X) s₀ hs (by linarith)
    (fun x hx => ⟨(hP x hx).1,(hP x hx).2.1⟩) (by
      intro x hx y hy z hz xy yz xz l₁ l₂
      have nz {x y : Unit × (Fin n → ℤ)} (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) : y.2-x.2 ≠ 0 :=
        fun h => ne (distinct x hx y hy (sub_eq_zero.mp h).symm)
      have nx := (hP x hx).2.2
      have ny := (hP y hy).2.2
      have nz' := (hP z hz).2.2
      exact three_mark_span H g hg gap k x.2 y.2 z.2 (nz hx hy xy) (nz hy hz yz) (nz hx hz xz)
        (near_cong le_rfl residue nx ny) (near_cong le_rfl residue ny nz') l₁ l₂ Q s₀
        (triple x.2 y.2 z.2 nx ny nz') hQ size)
  rw [add_sub_cancel_left] at h
  rw [Finset.sum_const, nsmul_eq_mul]
  exact h

end PisotSpec.NormGapPacking

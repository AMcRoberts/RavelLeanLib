import Foundations.Substitutions.Dynamics.NormGapPacking

/-! Pairing two return-placed sheets by tile count.

Each sheet has exactly one cut at each level. The paired difference has total
zero and changes by `e_b - e_a` at each level. Any integer letter count of it
moves by at most one and turns in every long window, so it vanishes. Two
letters then force a seam, for units and nonunits. -/

namespace PisotSpec.LevelBalance

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking

variable {n : ℕ}

/-- Every integer row is a multiple of length plus a contracted functional. -/
theorem full_split (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ q : Fin n → ℤ, ∃ (c W : ℝ) (φ : (Fin n → ℤ) →+ ℝ), 0 ≤ W ∧
        (∀ E, |φ E| ≤ W * ‖H E‖) ∧
        ∀ E, ((∑ a, q a * E a : ℤ) : ℝ) = c * observedLength ell E + φ E := by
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
  have ηb : η b = lv := by simp [η]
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
  have span : Submodule.span ℂ (Set.range η) = ⊤ := by
    have : Nonempty Z := ⟨b⟩
    apply indep.span_eq_top_of_card_eq_finrank
    simp [cardZ]
  let I := {z : Z // z ≠ b}
  let cst (D : Fin n → ℤ) : Fin n → ℂ := fun i => (D i : ℂ)
  let H : (Fin n → ℤ) →+ (I → ℂ) :=
    { toFun := fun D z => η z.1 ⬝ᵥ cst D
      map_zero' := by ext; simp [dotProduct, cst]
      map_add' := fun D E => by ext; simp [dotProduct, cst, mul_add, Finset.sum_add_distrib] }
  have cast (D : Fin n → ℤ) : cst (sigma.mat *ᵥ D) = C *ᵥ cst D := by
    ext i; simp [Matrix.mulVec, dotProduct, C, cst]
  have step (z : Z) (D : Fin n → ℤ) : η z ⬝ᵥ cst (sigma.mat *ᵥ D) = z.1 * (η z ⬝ᵥ cst D) := by
    rw [cast, Matrix.dotProduct_mulVec, ηeig, smul_dotProduct, smul_eq_mul]
  have small (z : I) : ‖z.1.1‖₊ < 1 := inner _ (Multiset.mem_toFinset.mp z.1.2)
    fun h => z.2 (Subtype.ext h)
  let θ : NNReal := Finset.univ.sup fun z : I => ‖z.1.1‖₊
  have θ1 : θ < 1 := (Finset.sup_lt_iff (by simp)).mpr fun z _ => small z
  refine ⟨I,inferInstance,H,θ,θ.2,by exact_mod_cast θ1,fun D => ?_,fun q => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg θ.2 (norm_nonneg _))).mpr
    intro z
    change ‖η z.1 ⬝ᵥ cst (sigma.mat *ᵥ D)‖ ≤ _
    rw [step, norm_mul]
    have h : ‖z.1.1‖₊ ≤ θ := Finset.le_sup (f := fun z : I => ‖z.1.1‖₊) (Finset.mem_univ z)
    exact mul_le_mul (by exact_mod_cast h) (norm_le_pi_norm (H D) z) (norm_nonneg _) θ.2
  · have mem : (cst q) ∈ Submodule.span ℂ (Set.range η) := by rw [span]; trivial
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
    let φ : (Fin n → ℤ) →+ ℝ :=
      { toFun := fun E => (∑ z : I, c z.1 * H E z).re
        map_zero' := by simp
        map_add' := fun D E => by simp [mul_add, Finset.sum_add_distrib] }
    refine ⟨(c b).re,∑ z : I, ‖c z.1‖,φ,Finset.sum_nonneg fun _ _ => norm_nonneg _,
      fun E => ?_,fun E => ?_⟩
    · refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (H E) z) (norm_nonneg _)
    · have whole : ((∑ a, q a * E a : ℤ) : ℂ) = ∑ z, c z * (η z ⬝ᵥ cst E) := by
        have e : ((∑ a, q a * E a : ℤ) : ℂ) = cst q ⬝ᵥ cst E := by simp [dotProduct, cst]
        rw [e, ← hc, sum_dotProduct]
        simp [smul_dotProduct]
      have lead : η b ⬝ᵥ cst E = ((observedLength ell E : ℝ) : ℂ) := by
        rw [ηb]; simp [lv, cst, dotProduct, observedLength]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b, lead] at whole
      have re := congrArg Complex.re whole
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.intCast_re] at re
      exact re

/-- Windows of one length come within `ε` of the top of a contracted
functional, in every deep enough source word. -/
theorem window_top (sigma : Subst n) (φ : (Fin n → ℤ) →+ ℝ) (Cb : ℝ)
    (bound : ∀ m r i, |φ (cut (sigma.iter m r) i)| ≤ Cb)
    (tiny : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k, K ≤ k → ∀ m r i,
      |φ ((sigma.mat^k) *ᵥ cut (sigma.iter m r) i)| ≤ ε)
    (ρ : ℕ) (prim : ∀ a b, b ∈ sigma.iter ρ a) (root : Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∃ L M, ∀ m, M ≤ m → ∀ r i, i+L ≤ (sigma.iter m r).length →
      ∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ m', M ≤ m' → ∀ r' j',
        φ (cut (sigma.iter m' r') j') ≤ φ (cut (sigma.iter m r) j) + ε := by
  classical
  obtain ⟨K,hK⟩ := tiny (ε/4) (by positivity)
  have near : ∃ m₀ r₀ i₀, K ≤ m₀ ∧ ∃ M, ∀ m, M ≤ m → ∀ r i,
      φ (cut (sigma.iter m r) i) ≤ φ (cut (sigma.iter m₀ r₀) i₀) + ε/2 := by
    by_contra! fail
    have climb (t : ℕ) : ∃ m r i, K ≤ m ∧
        φ (cut (sigma.iter K root) 0) + t*(ε/2) ≤ φ (cut (sigma.iter m r) i) := by
      induction t with
      | zero => exact ⟨K,root,0,le_rfl,by simp⟩
      | succ t ih =>
        obtain ⟨m,r,i,hm,hi⟩ := ih
        obtain ⟨m',hm',r',i',up⟩ := fail m r i hm K
        refine ⟨m',r',i',hm',?_⟩
        push_cast
        linarith
    obtain ⟨t,ht⟩ := exists_nat_gt (2*Cb/(ε/2))
    obtain ⟨m,r,i,_,hi⟩ := climb t
    have a := abs_le.mp (bound m r i)
    have b := abs_le.mp (bound K root 0)
    have c := (div_lt_iff₀ (half_pos hε)).mp ht
    linarith [a.2,b.1]
  obtain ⟨m₀,r₀,i₀,hm₀,M,top⟩ := near
  let e := ρ+m₀
  let c := (∑ a : Fin n, (sigma.iter e a).length) + 1
  have cap (a : Fin n) : (sigma.iter e a).length ≤ c :=
    (Finset.single_le_sum (f := fun a => (sigma.iter e a).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)).trans (Nat.le_succ _)
  refine ⟨2*c, max M e, fun m hm r i fits => ?_⟩
  have he : e ≤ m := (le_max_right _ _).trans hm
  let V := sigma.iter (m-e) r
  have whole : sigma.iter m r = V.flatMap (sigma.iter e) := by
    rw [← sigma.iter_add, Nat.sub_add_cancel he]
  rw [whole] at fits
  obtain ⟨q,hq,lower,upper⟩ := window_contains_block (sigma.iter e) V c i
    (Nat.succ_pos _) cap fits
  obtain ⟨x,y,parts⟩ := List.append_of_mem (prim V[q] r₀)
  have block : sigma.iter e V[q] =
      x.flatMap (sigma.iter m₀) ++ (sigma.iter m₀ r₀ ++ y.flatMap (sigma.iter m₀)) := by
    rw [sigma.iter_add, parts, List.flatMap_append, List.flatMap_cons]
  let t := (sigma.iter m₀ r₀).take i₀
  let pre := (V.take q).flatMap (sigma.iter e) ++ (x.flatMap (sigma.iter m₀) ++ t)
  have start : sigma.iter m r = pre ++ ((sigma.iter m₀ r₀).drop i₀ ++
      (y.flatMap (sigma.iter m₀) ++ (V.drop (q+1)).flatMap (sigma.iter e))) := by
    have cutV : V = V.take q ++ V[q] :: V.drop (q+1) := by
      rw [← List.drop_eq_getElem_cons hq, List.take_append_drop]
    rw [whole]
    conv_lhs => rw [cutV]
    rw [List.flatMap_append, List.flatMap_cons, block]
    conv_lhs => rw [← List.take_append_drop i₀ (sigma.iter m₀ r₀)]
    simp only [pre, t, List.append_assoc]
  have tlen : t.length ≤ (sigma.iter m₀ r₀).length := by simp [t]
  have bl := congrArg List.length block
  simp only [List.length_append] at bl
  have pl : pre.length = ((V.take q).flatMap (sigma.iter e)).length +
      ((x.flatMap (sigma.iter m₀)).length + t.length) := by simp [pre]
  refine ⟨pre.length, by omega, by omega, fun m' hm' r' j' => ?_⟩
  have value : cut (sigma.iter m r) pre.length =
      (sigma.mat^e) *ᵥ ab (V.take q) + ((sigma.mat^m₀) *ᵥ ab x + cut (sigma.iter m₀ r₀) i₀) := by
    change ab ((sigma.iter m r).take pre.length) = _
    rw [start, List.take_left, ab_append, ab_append, ab_flatMap_iter, ab_flatMap_iter]
    rfl
  have xcut : ab x = cut (sigma.iter ρ V[q]) x.length := by
    change _ = ab ((sigma.iter ρ V[q]).take x.length)
    rw [parts, List.take_left]
  have one := (abs_le.mp (hK e (hm₀.trans (Nat.le_add_left _ _)) (m-e) r q)).1
  have two := (abs_le.mp (hK m₀ hm₀ ρ V[q] x.length)).1
  rw [← xcut] at two
  have tt := top m' ((le_max_left _ _).trans hm') r' j'
  rw [value, map_add, map_add]
  change -(ε/4) ≤ φ ((sigma.mat^e) *ᵥ ab (V.take q)) at one
  linarith

/-- A path of steps at most one that is nonpositive somewhere and nonnegative
somewhere passes through zero. -/
theorem passes_zero (g : ℕ → ℤ) (L : ℕ) (step : ∀ s, s < L → |g (s+1) - g s| ≤ 1)
    (x y : ℕ) (hx : x ≤ L) (hy : y ≤ L) (low : g x ≤ 0) (high : 0 ≤ g y) :
    ∃ s, s ≤ L ∧ g s = 0 := by
  have up (g : ℕ → ℤ) (step : ∀ s, s < L → |g (s+1) - g s| ≤ 1) (x : ℕ) (low : g x ≤ 0) :
      ∀ d, x+d ≤ L → 0 ≤ g (x+d) → ∃ s, s ≤ L ∧ g s = 0 := by
    intro d
    induction d with
    | zero => intro h p; exact ⟨x,h,le_antisymm low p⟩
    | succ d ih =>
      intro h p
      by_cases c : 0 ≤ g (x+d)
      · exact ih (by omega) c
      · have := abs_le.mp (step (x+d) (by omega))
        exact ⟨x+d+1,h,by have : 0 ≤ g (x+d+1) := p; omega⟩
  rcases le_total x y with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact up g step x low d hy high
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨s,hs,e⟩ := up (fun s => -g s) (fun s hs => by
      have := step s hs; rw [abs_le] at this ⊢; constructor <;> omega) y
      (by simpa using high) d hx (by simpa using low)
    exact ⟨s,hs,by simpa using e⟩

theorem cut_succ (W : List (Fin n)) (i : ℕ) (h : i < W.length) :
    cut W (i+1) = cut W i + Pi.single W[i] 1 := by
  unfold cut
  rw [List.take_succ_eq_append_getElem h, ab_append, ab_cons, ab_nil, add_zero]

theorem row_single (q : Fin n → ℤ) (x : Fin n) : ∑ a, q a * (Pi.single x (1:ℤ) : Fin n → ℤ) a = q x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ h; simp [h]
  · simp

theorem row_add (q D E : Fin n → ℤ) : ∑ a, q a * (D+E) a = ∑ a, q a * D a + ∑ a, q a * E a := by
  simp [mul_add, Finset.sum_add_distrib]

theorem row_sub (q D E : Fin n → ℤ) : ∑ a, q a * (D-E) a = ∑ a, q a * D a - ∑ a, q a * E a := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem total_cut (W : List (Fin n)) (i : ℕ) (h : i ≤ W.length) :
    ∑ a, (1 : Fin n → ℤ) a * cut W i a = i := by
  induction i with
  | zero => simp [cut, ab_nil]
  | succ i ih =>
    rw [cut_succ W i h, row_add, ih (by omega), row_single]
    simp

/-- Data of one integer row `q`: a functional bounded on the full contracted
space, equal to `q` on differences of total zero, with its extremal windows. -/
theorem slice_data (sigma : Subst n) {ell : Fin n → ℝ}
    {F : Type*} [NormedAddCommGroup F] (H : (Fin n → ℤ) →+ F) (θ B : ℝ) (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (B0 : 0 ≤ B) (hB : ∀ s m r i, ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ θ^s * B)
    (ρ : ℕ) (mem : ∀ a b, b ∈ sigma.iter ρ a) (root : Fin n)
    (lam W₁ : ℝ) (φ₁ : (Fin n → ℤ) →+ ℝ) (lam0 : 0 < lam) (W₁0 : 0 ≤ W₁)
    (hφ₁ : ∀ E, |φ₁ E| ≤ W₁ * ‖H E‖)
    (split₁ : ∀ E, ((∑ a, (1 : Fin n → ℤ) a * E a : ℤ) : ℝ) = lam * observedLength ell E + φ₁ E)
    (q : Fin n → ℤ) (c W₂ : ℝ) (φ₂ : (Fin n → ℤ) →+ ℝ) (W₂0 : 0 ≤ W₂)
    (hφ₂ : ∀ E, |φ₂ E| ≤ W₂ * ‖H E‖)
    (split₂ : ∀ E, ((∑ a, q a * E a : ℤ) : ℝ) = c * observedLength ell E + φ₂ E) :
    ∃ (ψ : (Fin n → ℤ) →+ ℝ) (Wc : ℝ) (L M : ℕ), 0 ≤ Wc ∧ (∀ E, |ψ E| ≤ Wc * ‖H E‖) ∧
      (∀ E, ∑ a, (1 : Fin n → ℤ) a * E a = 0 → ((∑ a, q a * E a : ℤ) : ℝ) = ψ E) ∧
      ∀ m, M ≤ m → ∀ r i, i+L ≤ (sigma.iter m r).length →
        (∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ j', ψ (cut (sigma.iter m r) j') ≤ ψ (cut (sigma.iter m r) j) + 1/4) ∧
        (∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ j', ψ (cut (sigma.iter m r) j) ≤ ψ (cut (sigma.iter m r) j') + 1/4) := by
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  let ψ : (Fin n → ℤ) →+ ℝ :=
    { toFun := fun E => φ₂ E - c/lam * φ₁ E
      map_zero' := by simp
      map_add' := fun D E => by simp only [map_add]; ring }
  let Wc := W₂ + |c/lam| * W₁
  have Wc0 : 0 ≤ Wc := by positivity
  have ψle (E) : |ψ E| ≤ Wc * ‖H E‖ := by
    change |φ₂ E - c/lam * φ₁ E| ≤ _
    calc
      _ ≤ |φ₂ E| + |c/lam * φ₁ E| := abs_sub _ _
      _ ≤ W₂*‖H E‖ + |c/lam| * (W₁*‖H E‖) := by
        rw [abs_mul]
        exact add_le_add (hφ₂ E) (mul_le_mul_of_nonneg_left (hφ₁ E) (abs_nonneg _))
      _ = _ := by simp only [Wc]; ring
  have onZero (E) (z : ∑ a, (1 : Fin n → ℤ) a * E a = 0) : ((∑ a, q a * E a : ℤ) : ℝ) = ψ E := by
    have s₁ := split₁ E
    rw [z] at s₁
    rw [split₂ E]
    change _ = φ₂ E - c/lam * φ₁ E
    have : observedLength ell E = -(φ₁ E)/lam := by
      rw [eq_div_iff lam0.ne']; push_cast at s₁; linarith
    rw [this]; ring
  have tops (φ : (Fin n → ℤ) →+ ℝ) (h : ∀ E, |φ E| ≤ Wc*‖H E‖) :
      ∃ L M, ∀ m, M ≤ m → ∀ r i, i+L ≤ (sigma.iter m r).length →
      ∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ m', M ≤ m' → ∀ r' j',
        φ (cut (sigma.iter m' r') j') ≤ φ (cut (sigma.iter m r) j) + 1/4 := by
    apply window_top sigma φ (Wc*B)
      (fun m r i => (h _).trans (mul_le_mul_of_nonneg_left (cutB m r i) Wc0)) ?_ ρ mem root (1/4)
      (by norm_num)
    intro ε hε
    obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(Wc*B+1) by positivity) θ1
    refine ⟨K,fun k hk m r i => (h _).trans ?_⟩
    have p := (pow_le_pow_of_le_one θ0 θ1.le hk).trans hK.le
    calc
      _ ≤ Wc*(θ^k*B) := mul_le_mul_of_nonneg_left (hB k m r i) Wc0
      _ = θ^k*(Wc*B) := by ring
      _ ≤ ε/(Wc*B+1)*(Wc*B) := mul_le_mul_of_nonneg_right p (by positivity)
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg Wc0 B0]
  obtain ⟨L₁,M₁,top⟩ := tops ψ ψle
  obtain ⟨L₂,M₂,bottom⟩ := tops (-ψ) (fun E => by
    change |-(ψ E)| ≤ _; rw [abs_neg]; exact ψle E)
  refine ⟨ψ,Wc,max L₁ L₂,max M₁ M₂,Wc0,ψle,onZero,fun m hm r i fit => ⟨?_,?_⟩⟩
  · obtain ⟨j,lo,hi,h⟩ := top m (by omega) r i (by omega)
    exact ⟨j,lo,by omega,fun j' => h m (by omega) r j'⟩
  · obtain ⟨j,lo,hi,h⟩ := bottom m (by omega) r i (by omega)
    refine ⟨j,lo,by omega,fun j' => ?_⟩
    have := h m (by omega) r j'
    change -ψ (cut (sigma.iter m r) j') ≤ -ψ (cut (sigma.iter m r) j) + 1/4 at this
    linarith

set_option maxHeartbeats 2000000 in
/-- The ordered joint path of one prescribed return row, for every alphabet.
The rank correction `j₀ = i₀ - total A` is exact and constant along the row.
Every entry is a nonzero difference of cuts lying in the same placed row, and
each of finitely many subset counts vanishes in every window of length `L`. -/
theorem level_path (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    (Q : Finset (Fin n → ℤ)) (hq : ∀ q ∈ Q, ∀ a b, |q a - q b| ≤ 1) :
    ∃ (L : ℕ) (Rl : ℝ), ∀ Λ : ℕ, ∃ (m : ℕ) (root : Fin n) (i₀ j₀ : ℕ) (A : Fin n → ℤ),
      let W := sigma.iter m root
      let E := fun s => cut W (j₀+s) + A - cut W (i₀+s)
      (j₀ : ℤ) = i₀ - ∑ x, (1 : Fin n → ℤ) x * A x ∧
      (∀ s ≤ Λ, i₀+s < W.length ∧ j₀+s < W.length ∧ E s ≠ 0 ∧
        ∑ x, (1 : Fin n → ℤ) x * E s x = 0 ∧ |observedLength ell (E s)| ≤ Rl) ∧
      ∀ q ∈ Q, ∀ s₀, s₀+L ≤ Λ → ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ ∑ x, q x * E s x = 0 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma o.1 pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,decay⟩ := contraction_data sigma H θ θ0 θ1 shrink
  obtain ⟨ρ,mem⟩ := sigma.iter_mem_of_isPrimitive primitive
  obtain ⟨lam,W₁,φ₁,W₁0,hφ₁,split₁⟩ := split 1
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 o.1).trans_le (cap _)
  have gain (W : List (Fin n)) (i j : ℕ) (h : i+j ≤ W.length) :
      pos ell W (i+j) ≤ pos ell W i + j*roof := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pos_succ ell W _ (by omega : i+j < W.length)]
      have := ih (by omega)
      have := cap W[i+j]
      push_cast
      linarith
  have lam0 : 0 < lam := by
    by_contra! le
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₁*B+1)*roof/ell o.1) expands
    let W := sigma.iter m o.1
    have s := split₁ (cut W W.length)
    rw [total_cut W _ le_rfl, ← pos_cut] at s
    have a := (abs_le.mp ((hφ₁ (cut W W.length)).trans
      (mul_le_mul_of_nonneg_left (cutB m o.1 W.length) W₁0))).2
    have p := pos_nonneg ell lengths.1 W W.length
    have up := gain W 0 W.length (by omega)
    rw [zero_add, pos_zero, zero_add] at up
    have lw : pos ell W W.length = beta^m*ell o.1 := by
      rw [pos_length]; exact sigma.len_iter lengths m o.1
    have := (div_lt_iff₀ (lengths.1 o.1)).mp hm
    rw [← lw] at this
    have len : (W.length : ℝ) ≤ W₁*B := by
      have : lam * pos ell W W.length ≤ 0 := mul_nonpos_of_nonpos_of_nonneg le p
      push_cast at s
      linarith
    nlinarith
  choose c W₂ φ₂ W₂0 hφ₂ split₂ using split
  have data (q : Fin n → ℤ) := slice_data sigma (ell := ell) H θ B θ0 θ1 B0 hB ρ
    (fun a b => mem b a) o.1 lam W₁ φ₁ lam0 W₁0 hφ₁ split₁ q (c q) (W₂ q) (φ₂ q) (W₂0 q)
    (hφ₂ q) (split₂ q)
  choose ψ Wc Lq Mq Wc0 ψle onZero ends using data
  let L := Q.sup Lq
  let Wt := ∑ q ∈ Q, Wc q
  have Wt0 : 0 ≤ Wt := Finset.sum_nonneg fun q _ => Wc0 q
  let δ : ℝ := 1/(4*(Wt+1))
  have δ0 : 0 < δ := by positivity
  have Wδ (q) (hq : q ∈ Q) : Wc q*δ ≤ 1/4 := by
    have : Wc q ≤ Wt := Finset.single_le_sum (fun q _ => Wc0 q) hq
    simp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let C₀ := W₁*(B+δ)
  have C₀0 : 0 ≤ C₀ := by positivity
  have nearLevel (E) (h : ‖H E‖ ≤ B+δ) :
      |((∑ a, (1 : Fin n → ℤ) a * E a : ℤ) : ℝ) - lam*observedLength ell E| ≤ C₀ := by
    rw [split₁ E, add_sub_cancel_left]
    exact (hφ₁ E).trans (mul_le_mul_of_nonneg_left h W₁0)
  let R := roof + 2*C₀/lam
  have R0 : 0 < R := by positivity
  have lamR : lam*R = lam*roof + 2*C₀ := by simp only [R]; field_simp
  refine ⟨L,W₁*(2*B+δ)/lam,fun Λ => ?_⟩
  let X := 2*R + (Λ+4)*roof
  obtain ⟨m,root,t₁,t₂,A,hm,ht₁,ht₂,fit₁,fit₂,_,As,Al,apart⟩ :=
    two_sheet_window sigma lengths expands H 0 δ (decay δ δ0) X (Q.sup Mq) trap noSeam o ho real
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter m root = W := ⟨_,rfl⟩
  rw [hW] at fit₁ fit₂ apart
  have Wlen : len ell W = pos ell W W.length := (pos_length ell W).symm
  rw [Wlen] at fit₁ fit₂
  have cutW (i) : ‖H (cut W i)‖ ≤ B := by rw [← hW]; exact cutB m root i
  have first (t : ℝ) (ht : 0 ≤ t) (fit : t+roof < pos ell W W.length) :
      ∃ i, i < W.length ∧ t ≤ pos ell W i ∧ pos ell W i ≤ t+roof := by
    have ex : ∃ i, t ≤ pos ell W i := ⟨W.length,by linarith⟩
    let i := Nat.find ex
    have hi : t ≤ pos ell W i := Nat.find_spec ex
    have il : i ≤ W.length := Nat.find_le (by linarith : t ≤ pos ell W W.length)
    have up : pos ell W i ≤ t+roof := by
      rcases Nat.eq_zero_or_pos i with z | z
      · rw [z, pos_zero]; linarith
      · have before := Nat.find_min ex (Nat.sub_lt z Nat.one_pos)
        rw [not_le] at before
        have e := pos_succ ell W (i-1) (by omega)
        rw [Nat.sub_add_cancel z] at e
        have := cap W[i-1]
        change pos ell W (i-1) < t at before
        linarith
    refine ⟨i,?_,hi,up⟩
    by_contra! h
    have : i = W.length := by omega
    rw [this] at up
    linarith
  have LR : 0 ≤ (Λ:ℝ)*roof := mul_nonneg (Nat.cast_nonneg _) roof0.le
  have Xe : X = 2*R + Λ*roof + 4*roof := by simp only [X]; ring
  obtain ⟨i₀,i₀W,i₀lo,i₀hi⟩ := first (t₁+R) (by linarith) (by linarith)
  obtain ⟨jl,jlW,jllo,jlhi⟩ := first t₂ ht₂ (by linarith)
  obtain ⟨jr,jrW,jrlo,jrhi⟩ := first (t₂+X-2*roof) (by linarith) (by linarith)
  obtain ⟨a,ha⟩ : ∃ a : ℤ, ∑ x, (1 : Fin n → ℤ) x * A x = a := ⟨_,rfl⟩
  have levelCut (j : ℕ) (hj : j ≤ W.length) :
      |((j:ℝ) + (a:ℝ)) - lam*(pos ell W j + (t₁-t₂))| ≤ C₀ := by
    have h := nearLevel (cut W j + A) (by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (cutW j) As))
    rw [row_add, total_cut W j hj, ha, length_add, ← pos_cut, Al] at h
    push_cast at h
    exact h
  have levelOwn (i : ℕ) (hi : i ≤ W.length) : |(i:ℝ) - lam*pos ell W i| ≤ C₀ := by
    have h := nearLevel (cut W i) ((cutW i).trans (by linarith))
    rw [total_cut W i hi, ← pos_cut] at h
    push_cast at h
    exact h
  have inside (s : ℕ) (hs : s ≤ Λ) : i₀+s < W.length ∧ pos ell W (i₀+s) ≤ t₁+R+roof+Λ*roof := by
    have bound (hl : i₀+s ≤ W.length) : pos ell W (i₀+s) ≤ t₁+R+roof+Λ*roof := by
      have := gain W i₀ s hl
      have : (s:ℝ)*roof ≤ Λ*roof := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) roof0.le
      linarith
    have lt : i₀+s < W.length := by
      by_contra! h
      have e : W.length = i₀+(W.length-i₀) := by omega
      have g := gain W i₀ (W.length-i₀) (by omega)
      rw [← e] at g
      have : ((W.length-i₀ : ℕ):ℝ)*roof ≤ Λ*roof :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : W.length-i₀ ≤ Λ)) roof0.le
      linarith
    exact ⟨lt,bound lt.le⟩
  have i₀lev := abs_le.mp (levelOwn i₀ i₀W.le)
  have jllev := abs_le.mp (levelCut jl jlW.le)
  have jrlev := abs_le.mp (levelCut jr jrW.le)
  have lowIdx : (jl:ℤ) ≤ (i₀:ℤ) - a := by
    have r₁ : lam*(t₁+R) ≤ lam*pos ell W i₀ := mul_le_mul_of_nonneg_left i₀lo lam0.le
    have r₂ : lam*(pos ell W jl + (t₁-t₂)) ≤ lam*(t₁+roof) :=
      mul_le_mul_of_nonneg_left (by linarith) lam0.le
    have : (jl:ℝ) + a ≤ i₀ := by nlinarith [jllev.2, i₀lev.1]
    have : (jl:ℤ) + a ≤ i₀ := by exact_mod_cast this
    omega
  have highIdx (s : ℕ) (hs : s ≤ Λ) : (i₀:ℤ) + s - a ≤ jr := by
    obtain ⟨lt,ub⟩ := inside s hs
    have lev := abs_le.mp (levelOwn (i₀+s) lt.le)
    have r₁ : lam*pos ell W (i₀+s) ≤ lam*(t₁+R+roof+Λ*roof) :=
      mul_le_mul_of_nonneg_left ub lam0.le
    have r₂ : lam*(t₁+X-2*roof) ≤ lam*(pos ell W jr + (t₁-t₂)) :=
      mul_le_mul_of_nonneg_left (by linarith) lam0.le
    have r₃ : lam*(t₁+R+roof+Λ*roof) + 2*C₀ ≤ lam*(t₁+X-2*roof) := by
      rw [Xe]
      have : 0 ≤ lam*roof := (mul_pos lam0 roof0).le
      nlinarith [lamR]
    have : ((i₀+s : ℕ):ℝ) ≤ jr + a := by linarith [lev.2, jrlev.1]
    have : ((i₀+s : ℕ):ℤ) ≤ jr + a := by exact_mod_cast this
    push_cast at this
    omega
  obtain ⟨j₀,j₀e⟩ : ∃ j₀ : ℕ, (j₀:ℤ) = (i₀:ℤ)-a :=
    ⟨((i₀:ℤ)-a).toNat,Int.toNat_of_nonneg (by omega)⟩
  have jW (s : ℕ) (hs : s ≤ Λ) : jl ≤ j₀+s ∧ j₀+s ≤ jr := by
    have := highIdx s hs
    constructor <;> omega
  have jlt (s : ℕ) (hs : s ≤ Λ) : j₀+s < W.length := (jW s hs).2.trans_lt jrW
  let E (s : ℕ) : Fin n → ℤ := cut W (j₀+s) + A - cut W (i₀+s)
  have total (s : ℕ) (hs : s ≤ Λ) : ∑ x, (1 : Fin n → ℤ) x * E s x = 0 := by
    simp only [E]
    rw [row_sub, row_add, total_cut W _ (jlt s hs).le, total_cut W _ (inside s hs).1.le, ha]
    push_cast
    omega
  refine ⟨m,root,i₀,j₀,A,?_⟩
  rw [hW]
  refine ⟨by rw [ha]; exact j₀e,fun s hs => ⟨(inside s hs).1,jlt s hs,?_,total s hs,?_⟩,?_⟩
  · intro e
    obtain ⟨jlo,jhi⟩ := jW s hs
    obtain ⟨iW,ihi⟩ := inside s hs
    have p₁ := pos_mono ell lengths.1 W (show i₀ ≤ i₀+s by omega)
    have p₂ := pos_mono ell lengths.1 W jlo
    have p₃ := pos_mono ell lengths.1 W jhi
    exact apart (i₀+s) (j₀+s) iW (jlt s hs) (by linarith) (by linarith) (by linarith)
      (by linarith) (sub_eq_zero.mp e).symm
  · have t := split₁ (E s)
    rw [total s hs] at t
    have hE : ‖H (E s)‖ ≤ 2*B+δ := by
      simp only [E, map_sub, map_add]
      have h₁ := norm_sub_le (H (cut W (j₀+s)) + H A) (H (cut W (i₀+s)))
      have h₂ := norm_add_le (H (cut W (j₀+s))) (H A)
      linarith [cutW (j₀+s), cutW (i₀+s)]
    have h := (hφ₁ (E s)).trans (mul_le_mul_of_nonneg_left hE W₁0)
    have : observedLength ell (E s) = -(φ₁ (E s))/lam := by
      rw [eq_div_iff lam0.ne']; push_cast at t; linarith
    rw [this, abs_div, abs_neg, abs_of_pos lam0]
    exact div_le_div_of_nonneg_right h lam0.le
  · intro q hqQ s₀ hs₀
    have lL : Lq q ≤ L := Finset.le_sup (f := Lq) hqQ
    have mM : Mq q ≤ m := (Finset.le_sup (f := Mq) hqQ).trans hm
    have Aψ : |ψ q A| ≤ 1/4 :=
      ((ψle q A).trans (mul_le_mul_of_nonneg_left As (Wc0 q))).trans (Wδ q hqQ)
    have value (s : ℕ) (hs : s ≤ Λ) : ((∑ x, q x * E s x : ℤ) : ℝ) =
        ψ q (cut W (j₀+s)) + ψ q A - ψ q (cut W (i₀+s)) := by
      rw [onZero q _ (total s hs)]
      simp only [E, map_sub, map_add]
    have fit : (i₀+s₀)+Lq q ≤ (sigma.iter m root).length := by
      rw [hW]; have := (inside (s₀+L) hs₀).1; omega
    obtain ⟨⟨x,xlo,xhi,xtop⟩,⟨y,ylo,yhi,ytop⟩⟩ := ends q m mM root (i₀+s₀) fit
    rw [hW] at xtop ytop
    obtain ⟨sx,rfl⟩ := Nat.exists_eq_add_of_le xlo
    obtain ⟨sy,rfl⟩ := Nat.exists_eq_add_of_le ylo
    obtain ⟨s,hs,zero⟩ := passes_zero (fun d => ∑ x, q x * E (s₀+d) x) L (by
        intro d hd
        have jl' := jlt (s₀+d) (by omega)
        have il' := (inside (s₀+d) (by omega)).1
        have e : E (s₀+(d+1)) = E (s₀+d) +
            (Pi.single W[j₀+(s₀+d)] 1 - Pi.single W[i₀+(s₀+d)] 1) := by
          simp only [E]
          rw [← add_assoc s₀ d 1, ← add_assoc j₀, ← add_assoc i₀ (s₀+d) 1,
            cut_succ W _ jl', cut_succ W _ il']
          abel
        rw [e, row_add, add_sub_cancel_left, row_sub, row_single, row_single]
        exact hq q hqQ _ _) sx sy (by omega) (by omega) (by
        have v := value (s₀+sx) (by omega)
        have h := xtop (j₀+(s₀+sx))
        rw [add_assoc] at h
        have : ((∑ x, q x * E (s₀+sx) x : ℤ) : ℝ) < 1 := by linarith [(abs_le.mp Aψ).2]
        have : ∑ x, q x * E (s₀+sx) x < 1 := by exact_mod_cast this
        omega) (by
        have v := value (s₀+sy) (by omega)
        have h := ytop (j₀+(s₀+sy))
        rw [add_assoc] at h
        have : (-1:ℝ) < ((∑ x, q x * E (s₀+sy) x : ℤ) : ℝ) := by linarith [(abs_le.mp Aψ).1]
        have : (-1:ℤ) < ∑ x, q x * E (s₀+sy) x := by exact_mod_cast this
        omega)
    exact ⟨s₀+s,by omega,by omega,zero⟩

/-- Exact evolution between two levels of the same path: the change is the
difference of two literal words of equal length read from the same source. -/
theorem block_evolution (W : List (Fin n)) (A : Fin n → ℤ) (i j d : ℕ) :
    (cut W (j+d) + A - cut W (i+d)) =
      (cut W j + A - cut W i) + (ab ((W.drop j).take d) - ab ((W.drop i).take d)) := by
  have e (i : ℕ) : cut W (i+d) = cut W i + ab ((W.drop i).take d) := by
    unfold cut
    rw [List.take_add, ab_append]
  rw [e, e]
  abel

/-- Between two zeros of a subset count, the two return blocks have the same
length and the same subset count, so the slice path keeps rank `n-2`. -/
theorem slice_block (W : List (Fin n)) (A q : Fin n → ℤ) (i j d : ℕ)
    (zero : ∑ x, q x * (cut W j + A - cut W i) x = 0)
    (zero' : ∑ x, q x * (cut W (j+d) + A - cut W (i+d)) x = 0) :
    ∑ x, q x * ab ((W.drop j).take d) x = ∑ x, q x * ab ((W.drop i).take d) x := by
  rw [block_evolution, row_add, zero, row_sub] at zero'
  omega

end PisotSpec.LevelBalance

import research.ChallengeInterface
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLnModularity
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.AnalyticSurface

namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.Challenge
open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG LocalHecke
open NumberField Matrix RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option maxHeartbeats 2000000
set_option autoImplicit false

variable (w : LocalHecke.Prime) (n : ℕ)

def finite : GL (Fin n) 𝔸[ℚ] →* FiniteGL n :=
  GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ])

theorem compact_eq : maximalCompact n w = glK w n := by
  ext k
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun i j => (x.val i j).property,fun i j => (x.inv i j).property⟩
  intro mem
  let M : Matrix (Fin n) (Fin n) (LocalInt w) := Matrix.of fun i j => ⟨k.val i j,mem.1 i j⟩
  let N : Matrix (Fin n) (Fin n) (LocalInt w) := Matrix.of fun i j => ⟨k.inv i j,mem.2 i j⟩
  let inc := algebraMap (LocalInt w) (LocalField w)
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext h
  have detect : Function.Injective (RingHom.mapMatrix (m := Fin n) inc) := by
    intro x y h
    exact Matrix.ext fun i j => inj (congrFun (congrFun h i) j)
  have mn : M*N = 1 := by
    apply detect
    rw [map_mul,map_one]
    exact k.val_inv
  have nm : N*M = 1 := by
    apply detect
    rw [map_mul,map_one]
    exact k.inv_val
  exact ⟨⟨M,N,mn,nm⟩,Units.ext rfl⟩

theorem matrix_at (x : LocalGL w n) :
    finite n (matrixAt w x) = embedGLAt n w x := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext u
  change ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j +
    adeleAt w ((x.val - 1) i j)).2 u = embedGLMatAt w x.val i j u
  have single (r : LocalField w) :
      (adeleAt w r).2 u = (RestrictedProduct.single
        (fun z : LocalHecke.Prime => LocalInt z) w r) u := by
    unfold adeleAt
    rfl
  change ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j).2 u +
     (adeleAt w ((x.val - 1) i j)).2 u = _
  have one : ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j).2 u =
      (1 : Matrix (Fin n) (Fin n) (LocalField u)) i j := by
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> rfl
  rw [single,one]
  by_cases h : u = w
  · subst u
    rw [RestrictedProduct.single_eq_same]
    change _ = (if h : w = w then h ▸ x.val i j else (1 : Matrix (Fin n) (Fin n) (LocalField w)) i j)
    rw [dif_pos rfl,Matrix.sub_apply,add_sub_cancel]
  · rw [RestrictedProduct.single_eq_of_ne _ _ h,add_zero]
    change _ = (if h : u = w then h ▸ x.val i j else (1 : Matrix (Fin n) (Fin n) (LocalField u)) i j)
    rw [dif_neg h]

theorem orbit_sum {G : Type} [Group G] (K : Subgroup G) (a : G)
    [Fintype (Sheets K a)] (f : G → ℂ) (right : ∀ x k, k ∈ K → f (x*k) = f x) :
    ∑ᶠ x ∈ MulAction.orbit K (QuotientGroup.mk a : G ⧸ K), f x.out =
      ∑ s : Sheets K a, f (s.out.val * a) := by
  have setEq : MulAction.orbit K (QuotientGroup.mk a : G ⧸ K) =
      (↑(Finset.univ.image (column K a)) : Set (G ⧸ K)) := by
    ext x
    rw [MulAction.mem_orbit_iff,Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨QuotientGroup.mk k,Finset.mem_univ _,column_eq K a k⟩
    rintro ⟨s,_,rfl⟩
    exact ⟨s.out,rfl⟩
  simp only [setEq,Finset.mem_coe,finsum_mem_finset_eq_sum]
  rw [Finset.sum_image (column_injective K a).injOn]
  apply Finset.sum_congr rfl
  intro s _
  let y := s.out.val * a
  have mem : y⁻¹ * (column K a s).out ∈ K :=
    QuotientGroup.eq.mp (Quotient.out_eq' (column K a s)).symm
  simpa only [mul_inv_cancel_left] using right y _ mem


theorem uniformizer_eq (π : (LocalField w)ˣ)
    (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ)) (j : ℕ) :
    (QuotientGroup.mk (heckeMatrix (n := n) π j) : LocalGL w n ⧸ glK w n) =
      QuotientGroup.mk (glHecke w n j) := by
  let u := π⁻¹ * localPi w
  have unit : u.val ∈ LocalInt w ∧ u.inv ∈ LocalInt w := by
    apply (unit_mem_int_iff w).mpr
    rw [← val_eq_one_iff_ord_zero w u.ne_zero]
    rw [show u.val = π.val⁻¹ * (localPi w).val by unfold u; rw [Units.val_mul,Units.val_inv_eq_inv_val], map_mul,map_inv₀,hπ,val_localPi,inv_mul_cancel₀ (WithZero.exp_ne_zero)]
  let a (i : Fin n) := if i.val < j then π else 1
  let b (i : Fin n) := if i.val < j then localPi w else 1
  have eq : (heckeMatrix (n := n) π j)⁻¹ * glHecke w n j =
      glDiag w (fun i : Fin n => if i.val < j then u else 1) := by
    apply Units.ext
    change (Matrix.diagonal fun i => (a i).inv) * (Matrix.diagonal fun i => (b i).val) = _
    rw [Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1
    funext i
    by_cases hi : i.val < j <;> simp [a,b,u,hi]
  rw [QuotientGroup.eq,eq]
  constructor <;> intro i k <;> by_cases h : i = k
  · subst k
    change Matrix.diagonal _ _ _ ∈ LocalInt w
    rw [Matrix.diagonal_apply_eq]
    dsimp only
    split <;> [exact unit.1; exact one_mem _]
  · change Matrix.diagonal _ _ _ ∈ LocalInt w
    rw [Matrix.diagonal_apply_ne _ h]
    exact zero_mem _
  · subst k
    change Matrix.diagonal _ _ _ ∈ LocalInt w
    rw [Matrix.diagonal_apply_eq]
    dsimp only
    split <;> [exact unit.2; exact one_mem _]
  · change Matrix.diagonal _ _ _ ∈ LocalInt w
    rw [Matrix.diagonal_apply_ne _ h]
    exact zero_mem _

variable {n : ℕ} {bad : Finset Place} (P : LocalPolyFamily n bad)
def root (w : LocalHecke.Prime) (i : Fin n) : ℂ :=
  (qNorm w : ℂ) ^ (n-1-i.val) * (glPlaceParams P w i : ℂ)
def param (w : LocalHecke.Prime) (i : Fin n) : ℂ :=
  root P w i / (Real.sqrt (qNorm w : ℝ) : ℂ) ^ (n-1)

theorem normalization (v : Site bad) (j : ℕ) (lo : 1 ≤ j) (hj : j ≤ n) :
    let w := placeSpectrum ℚ v.val
    glTarget P v j = (Real.sqrt (w.asIdeal.absNorm : ℝ) : ℂ) ^ (j*(n-j)) *
      (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, param P w i) := by
  intro w
  let r := (Real.sqrt (qNorm w : ℝ) : ℂ)
  have pos : 0 < (qNorm w : ℝ) := Nat.cast_pos.mpr (qNorm_pos w)
  have nz : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne'
  have sq : r^2 = (qNorm w : ℂ) := by
    rw [← Complex.ofReal_natCast,← Real.sq_sqrt pos.le,Complex.ofReal_pow]
  have exp : j * (n-1) = j * (n-j) + 2 * j.choose 2 := by
    have hc : 2 * j.choose 2 = j * (j-1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    rw [hc,← Nat.mul_add,show n-j+(j-1) = n-1 by omega]
  have poly : P.poly v = ∏ i, (Polynomial.X - Polynomial.C (root P w i)) :=
    (glPlaceParams_good P v).2.symm
  have sumEq : (∑ I : SubsetCard n j, ∏ i ∈ I.val, root P w i) =
      ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, root P w i := by
    let e : SubsetCard n j ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard j) :=
      ⟨fun I => ⟨I.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩⟩,
       fun I => ⟨I.val,(Finset.mem_powersetCard.mp I.property).2⟩,fun _ => rfl,fun _ => rfl⟩
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard j)]
    exact Equiv.sum_comp e (fun I => ∏ i ∈ I.val, root P w i)
  have coeff := vieta_prod_X_sub_C (root P w) j hj
  rw [glTarget,poly,coeff,← mul_assoc ((-1:ℂ)^j),← mul_pow,neg_one_mul,neg_neg,
    one_pow,one_mul,sumEq]
  change ((qNorm w : ℂ) ^ j.choose 2)⁻¹ * _ = r ^ (j*(n-j)) * _
  rw [← sq,← pow_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [param,Finset.prod_div_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  change _ = r ^ (j*(n-j)) * (_ / (r ^ (n-1)) ^ j)
  rw [← pow_mul,mul_comm (n-1) j,exp,pow_add,div_eq_mul_inv,_root_.mul_inv_rev]
  field_simp

def full (g : GL (Fin n) 𝔸[ℚ]) : ℂ := glGlobalProfile P (finite n g)

theorem local_right (g : GL (Fin n) 𝔸[ℚ]) (y : LocalGL w n) (hy : y ∈ glK w n) :
    full P (g * matrixAt w y) = full P g := by
  rw [full,full,map_mul,matrix_at]
  exact glGlobalProfile_right_K P _ ((embedGLAt_mem_integralLevelGL _ _ _).mpr hy)

theorem hasSatake (v : Site bad) :
    HasSatake (placeSpectrum ℚ v.val) (full P) (param P (placeSpectrum ℚ v.val)) := by
  let u := placeSpectrum ℚ v.val
  constructor
  · intro k hk g
    rw [compact_eq] at hk
    exact local_right u P g k hk
  intro π hπ j lo hj g
  let := localSheetsGLFintype u n j hj
  let f := fun x : LocalGL u n => full P (g * matrixAt u x)
  have right (x k : LocalGL u n) (hk : k ∈ glK u n) : f (x*k) = f x := by
    dsimp only [f]
    rw [map_mul,← mul_assoc,local_right u P _ k hk]
  have eq := orbit_sum (glK u n) (glHecke u n j) f right
  rw [compact_eq,uniformizer_eq _ n π hπ j,eq,← normalization P v j lo hj]
  let a := finite n g
  let tailF := ∏ᶠ (z : LocalHecke.Prime) (_ : z ≠ u),
    phiGL z (glPlaceParams P z) (projGLAt n z a)
  have factor (x : LocalGL u n) :
      f x = phiGL u (glPlaceParams P u) (projGLAt n u a * x) * tailF := by
    dsimp only [f,full]
    rw [map_mul,matrix_at]
    unfold glGlobalProfile
    rw [← mul_finprod_cond_ne u (glGlobalProfile_finSupp P _)]
    congr 1
    · rw [map_mul,projGLAt_embedGLAt_same]
    · exact finprod_congr fun z => finprod_congr fun hz => by
        rw [map_mul,projGLAt_embedGLAt_ne n hz,mul_one]
  have base : full P g = phiGL u (glPlaceParams P u) (projGLAt n u a) * tailF :=
    (mul_finprod_cond_ne u (glGlobalProfile_finSupp P a)).symm
  simp_rw [factor,← mul_assoc]
  rw [← Finset.sum_mul,(glPlaceParams_good P v).1 j hj (projGLAt n u a),base,mul_assoc]

theorem continuous_full : Continuous (full P) := by
  have near (g : GL (Fin n) 𝔸[ℚ]) :
      ∀ᶠ x in nhds g, finite n (g⁻¹ * x) ∈ integralLevelGL n := by
    have entries (a : GL (Fin n) 𝔸[ℚ] → GL (Fin n) 𝔸[ℚ])
        (c : Continuous a) (e : a g = 1) :
        ∀ᶠ x in nhds g, ∀ i j, (finite n (a x)).val i j ∈ intSubring ℚ := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      have cont : Continuous (fun x => (finite n (a x)).val i j) :=
        ((Units.continuous_val.comp c).matrix_elem i j).snd
      apply cont.continuousAt.eventually
      apply (intSubring_isOpen ℚ).eventually_mem
      change (finite n (a g)).val i j ∈ intSubring ℚ
      rw [e,map_one,Units.val_one,Matrix.one_apply]
      split <;> [exact one_mem _; exact zero_mem _]
    filter_upwards [entries (fun x => g⁻¹ * x) (continuous_const.mul continuous_id)
      (inv_mul_cancel g),entries (fun x => (g⁻¹ * x)⁻¹)
      (continuous_const.mul continuous_id).inv (by rw [inv_mul_cancel,inv_one])] with x hv hi
    rw [map_inv] at hi
    exact fun z => ⟨fun i j => hv i j z, fun i j => hi i j z⟩
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [near g] with x hx
  have h := glGlobalProfile_right_K P (finite n g) hx
  rw [← map_mul,mul_inv_cancel_left] at h
  exact h

def excluded (bad : Finset Place) := bad.image (placeSpectrum ℚ)

theorem at_good (u : LocalHecke.Prime) (hu : u ∉ excluded bad) :
    HasSatake u (full P) (param P u) := by
  let x : Place := ⟨u.asIdeal,u.isMaximal⟩
  have hx : x ∉ bad := fun h => hu (Finset.mem_image.mpr ⟨x,h,rfl⟩)
  exact hasSatake P (site x hx)

theorem realize :
    ∃ φ : GL (Fin n) 𝔸[ℚ] → ℂ,
      φ 1 = 1 ∧ (∀ g, φ g ≠ 0) ∧ Continuous φ ∧
      (∀ u ∉ excluded bad, HasSatake u φ (param P u)) ∧
      ∀ v : Site bad, let u := placeSpectrum ℚ v.val
        ∏ i, (Polynomial.X - Polynomial.C (param P u i *
          (Real.sqrt (qNorm u : ℝ) : ℂ)^(n-1))) = P.poly v := by
  refine ⟨full P,?_,fun _ => glGlobalProfile_ne_zero P _,continuous_full P,at_good P,?_⟩
  · rw [full,map_one,glGlobalProfile_one]
  intro v u
  have nz : (Real.sqrt (qNorm u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (qNorm_pos u))).ne'
  simp only [param,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
  exact (glPlaceParams_good P v).2

/-- Multiply the roots by the norm before computing the normalized parameters. -/
def twist : LocalPolyFamily n bad where
  poly v := (P.poly v).scaleRoots (qNorm (placeSpectrum ℚ v.val) : ℂ)
  natDegree v := (Polynomial.natDegree_scaleRoots _ _).trans (P.natDegree v)
  monic v := (Polynomial.monic_scaleRoots_iff _).mpr (P.monic v)
  eval_zero_ne v := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_scaleRoots]
    exact mul_ne_zero (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact P.eval_zero_ne v)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (qNorm_pos _).ne'))

theorem twist_target (v : Site bad) (j : ℕ) (hj : j ≤ n) :
    glTarget (twist P) v j = glTarget P v j * (qNorm (placeSpectrum ℚ v.val) : ℂ)^j := by
  simp only [glTarget,twist,Polynomial.coeff_scaleRoots,P.natDegree,Nat.sub_sub_self hj,mul_assoc]

variable {A : Surface.Variety} (M : Model A)

theorem central_one (v : Site bad) :
    glTarget (twist (surfacePolyFamily M bad)) v 4 = 1 := by
  rw [twist_target _ v _ le_rfl]
  let q : ℂ := qNorm (placeSpectrum ℚ v.val)
  have nz : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos _).ne'
  have c : (surfaceEulerPoly M v).coeff 0 = q^2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [surfaceEulerPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    rfl
  change (q ^ 6)⁻¹ * ((-1 : ℂ)^4 * (surfaceEulerPoly M v).coeff 0) * q^4 = 1
  rw [c,show (-1:ℂ)^4 = 1 by norm_num,one_mul,mul_assoc,← pow_add]
  exact inv_mul_cancel₀ (pow_ne_zero 6 nz)

theorem recover_quartic (v : Site bad) :
    let u := placeSpectrum ℚ v.val
    let α := param (twist (surfacePolyFamily M bad)) u
    ∏ i, (Polynomial.X - Polynomial.C (α i * (Real.sqrt (qNorm u : ℝ) : ℂ))) =
      surfaceEulerPoly M v := by
  intro u α
  let q : ℂ := qNorm u
  let r : ℂ := Real.sqrt (qNorm u : ℝ)
  have qnz : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos _).ne'
  have sq : r^2 = q := by
    unfold r q
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have inv (i : Fin 4) : α i * r =
      root (twist (surfacePolyFamily M bad)) u i * q⁻¹ := by
    change _ / r ^ 3 * r = _
    rw [show r^3 = q*r by rw [← sq]; ring]
    have rn : r ≠ 0 := fun h => qnz (by rw [← sq,h,zero_pow (by decide : 2 ≠ 0)])
    field_simp
  let R := root (twist (surfacePolyFamily M bad)) u
  have prod (s : Finset (Fin 4)) :
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (R i * q⁻¹)) =
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (R i))).scaleRoots q⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,← Polynomial.X_sub_C_scaleRoots]
      symm
      apply Polynomial.mul_scaleRoots'
      apply mul_ne_zero
      · exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.X_sub_C_ne_zero _)
      · exact Polynomial.leadingCoeff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
  have factor : ∏ i, (Polynomial.X - Polynomial.C (R i)) =
      (surfaceEulerPoly M v).scaleRoots q :=
    (glPlaceParams_good (twist (surfacePolyFamily M bad)) v).2
  change ∏ i, (Polynomial.X - Polynomial.C (α i * r)) = _
  simp_rw [inv]
  rw [prod,factor,← Polynomial.scaleRoots_mul,mul_inv_cancel₀ qnz,Polynomial.scaleRoots_one]

theorem central_product (v : Site bad) :
    ∏ i, (glPlaceParams (twist (surfacePolyFamily M bad)) (placeSpectrum ℚ v.val) i : ℂ) = 1 := by
  let u := placeSpectrum ℚ v.val
  let Q := twist (surfacePolyFamily M bad)
  let q : ℂ := qNorm u
  have nz : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos u).ne'
  have poly := congrArg (fun R : Polynomial ℂ => R.eval 0) (glPlaceParams_good Q v).2
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    zero_sub,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib] at poly
  have powers : (∏ i : Fin 4, q ^ (4-1-i.val)) = q^6 := by
    simp [Fin.prod_univ_succ]
    ring
  have coeff := central_one M v
  change (q^6)⁻¹ * ((-1 : ℂ)^4 * (Q.poly v).coeff 0) = 1 at coeff
  change (-1:ℂ)^4 * ((∏ i : Fin 4, q ^ (4-1-i.val)) *
    (∏ i, (glPlaceParams Q u i : ℂ))) = (Q.poly v).eval 0 at poly
  rw [powers] at poly
  rw [Polynomial.coeff_zero_eq_eval_zero,← poly,show (-1:ℂ)^4 = 1 by norm_num,
    one_mul,one_mul,inv_mul_cancel_left₀ (pow_ne_zero 6 nz)] at coeff
  exact coeff

theorem central_all (r : (𝔸ᶠ[ℚ])ˣ) :
    glCentralChar (twist (surfacePolyFamily M bad)) r = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro u
  unfold glCentralCharAt
  by_cases hv : ∃ v : Site bad, placeSpectrum ℚ v.val = u
  · obtain ⟨v,rfl⟩ := hv
    rw [central_product,_root_.one_zpow]
  simp [glPlaceParams,hv]

def scalarAdele (z : (𝔸[ℚ])ˣ) : GL (Fin 4) 𝔸[ℚ] where
  val := z.val • (1 : Matrix (Fin 4) (Fin 4) 𝔸[ℚ])
  inv := z.inv • (1 : Matrix (Fin 4) (Fin 4) 𝔸[ℚ])
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, z.val_inv, one_smul]
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, z.inv_val, one_smul]

theorem scalar_invariant (z : (𝔸[ℚ])ˣ) (g : GL (Fin 4) 𝔸[ℚ]) :
    full (twist (surfacePolyFamily M bad)) (scalarAdele z * g) =
    full (twist (surfacePolyFamily M bad)) g := by
  let r := Units.map (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).toMonoidHom z
  have eq : finite 4 (scalarAdele z) = scalarGL 4 r := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (z.val * (1 : Matrix (Fin 4) (Fin 4) 𝔸[ℚ]) i j).2 =
      r.val * (1 : Matrix (Fin 4) (Fin 4) 𝔸ᶠ[ℚ]) i j
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> rfl
  rw [full,full,map_mul,eq,glGlobalProfile_central,central_all,one_mul]

open AlgebraicGeometry CategoryTheory ContinuousMark Foundations.Logic.Survival
open scoped CategoryTheory.MonObj

def decoded (u : LocalHecke.Prime) (α : Fin 4 → ℂ) :=
  ∏ i, (Polynomial.X - Polynomial.C (α i * (Real.sqrt (qNorm u : ℝ) : ℂ)))

/-- The challenge Satake equation and the analytic symplectic family use
one model, one exceptional set and the same two point counts. -/
theorem surface_satake (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place), M.Pointed ∧
      CompleteSurvival.{0,0} (allDown M bad) ∧
      ∃ (h : Thread (allDown M bad)) (x y : ℝ) (f : ContinuousMark.Space)
        (φ : GL (Fin 4) 𝔸[ℚ] → ℂ) (α : LocalHecke.Prime → Fin 4 → ℂ),
      IndependentPair x y ∧ atMark x y f = 1 ∧
      Continuous (adelic principalFour f.val) ∧ adelic principalFour f.val ≠ 0 ∧
      (∀ t k, BasisAt M bad h x y f t k) ∧
      φ 1 = 1 ∧ (∀ g, φ g ≠ 0) ∧ Continuous φ ∧
      (∀ z g, φ (scalarAdele z * g) = φ g) ∧
      (∀ u ∉ excluded bad, HasSatake u φ (α u)) ∧
      ∀ v : Site bad,
        let u := placeSpectrum ℚ v.val
        let R := decoded u (α u)
        R = surfaceEulerPoly M v ∧
        R.eval 1 = ((fibre M v.val).one : ℂ) ∧
        R.eval 1 * R.eval (-1) = ((fibre M v.val).two : ℂ) ∧
        -R.coeff 3 = readings M bad h (v,1) ∧
        R.coeff 2 = (fibre M v.val).middle (fun j => readings M bad h (v,j)) := by
  obtain ⟨M,bad,pt,_,survival,h,x,y,f,read,indep,family⟩ := surface_charts A
  obtain ⟨one,cont,live,_,bases,_⟩ := family 0
  rw [Submodule.coe_zero,add_zero] at one cont live bases
  let Q := twist (surfacePolyFamily M bad)
  refine ⟨M,bad,pt,survival,h,x,y,f,full Q,param Q,indep,one,cont,live,bases,
    ?_,fun _ => glGlobalProfile_ne_zero Q _,continuous_full Q,scalar_invariant M,at_good Q,?_⟩
  · rw [full,map_one,glGlobalProfile_one]
  intro v u R
  have eq : R = surfaceEulerPoly M v := recover_quartic M v
  rw [eq,read]
  obtain ⟨c1,c2⟩ := surfaceEulerPoly_pointCounts M v
  refine ⟨rfl,c1,c2,?_,?_⟩ <;>
    simp only [surfaceEulerPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Polynomial.coeff_C,target] <;> norm_num [Polynomial.coeff_X]

#print axioms hasSatake
#print axioms continuous_full
#print axioms realize
#print axioms central_one
#print axioms recover_quartic
#print axioms central_all
#print axioms surface_satake
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.Challenge

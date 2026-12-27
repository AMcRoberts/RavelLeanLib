import Foundations.NumberTheory.AbelianSurfaces.ATG.Escape
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

abbrev Good (p : ℕ) (bad : Finset (Surface.Place ℚ)) := Surface.Away ℚ p bad
abbrev FiniteG := FinitePart ℚ

def placeOf (v : Good p bad) := placeSpectrum ℚ v.val

def orderAt (w : Prime) (b : FiniteG) : ℤ :=
  WithZero.log (Valued.v ((multiplier _ b).val w))

def modulus (w : Prime) (b : FiniteG) := ‖(multiplier _ b).val w‖

theorem order_mul (w : Prime) (a b : FiniteG) :
    orderAt w (a*b) = orderAt w a + orderAt w b := by
  have nz (z : FiniteG) : Valued.v ((multiplier _ z).val w) ≠ 0 :=
    left_ne_zero_of_mul ((adelic_inv w (multiplier _ z)).trans_ne one_ne_zero)
  rw [orderAt,map_mul]
  change WithZero.log (Valued.v (((multiplier _ a).val w) * ((multiplier _ b).val w))) = _
  rw [map_mul,WithZero.log_mul (nz a) (nz b)]
  rfl

theorem modulus_mul (w : Prime) (a b : FiniteG) :
    modulus w (a*b) = modulus w a * modulus w b := by
  rw [modulus,map_mul]
  exact norm_mul _ _

theorem order_norm (w : Prime) (b : FiniteG) :
    (qNorm w : ℝ) ^ orderAt w b = modulus w b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow,Complex.ofReal_natCast]
  exact local_value w (multiplier _ b)

theorem order_unit (w : Prime) (b : FiniteG) (h : modulus w b = 1) : orderAt w b = 0 := by
  have hl : 1 < (qNorm w : ℝ) := by
    exact_mod_cast (show 1 < qNorm w from Surface.cardinal_gt_one ℚ ⟨w.asIdeal,w.isMaximal⟩)
  apply (zpow_right_strictMono₀ hl).injective
  change (qNorm w : ℝ) ^ orderAt w b = (qNorm w : ℝ) ^ (0 : ℤ)
  rw [order_norm,h,zpow_zero]

theorem place_inj : Function.Injective (@placeOf p bad) := by
  intro a b eq
  exact Subtype.ext (Subtype.ext (congrArg HeightOneSpectrum.asIdeal eq))

/-- At this one prime, a scalar acts by the same factor on every column. -/
def LocalScalar (w : Prime) (z : FiniteG) : Prop :=
  ∃ r : w.adicCompletion ℚ, r ≠ 0 ∧
    (∀ a : FiniteG, (standard _ (a*z)).val (.inl 0) (.inl 0) w =
       (standard _ a).val (.inl 0) (.inl 0) w * r) ∧
    (multiplier _ z).val w = r^2

theorem local_central (v : Good p bad) (w : Prime) :
    LocalScalar w (heckeElement ℚ p bad (v,0)) := by
  let z := localUniformizer ℚ v.val
  have nz : Valued.v (z.val w) ≠ 0 := left_ne_zero_of_mul ((adelic_inv w z).trans_ne one_ne_zero)
  refine ⟨z.val w,fun h => nz (by rw [h,map_zero]),?_,?_⟩
  · intro a
    rw [map_mul,Units.val_mul]
    simp only [heckeElement,Matrix.cons_val_zero,diagonalSimilitude_matrix,Matrix.mul_diagonal]
    rfl
  · simp only [heckeElement,Matrix.cons_val_zero,diagonalSimilitude_multiplier,pow_two]
    rfl

theorem local_rat (g : Rational ℚ) (r : ℚ) (sc : (standard ℚ g).val = r • (1 : Four ℚ))
    (w : Prime) : LocalScalar w (finiteMap ℚ g) := by
  let a := algebraMap ℚ (𝔸ᶠ[ℚ]) r
  have m : (multiplier _ (finiteMap ℚ g)).val w = (a w)^2 := by
    change (algebraMap ℚ (𝔸ᶠ[ℚ]) (multiplier ℚ g).val) w = _
    rw [scalar_multiplier g r sc,map_pow,pow_two,pow_two]
    rfl
  have nz : Valued.v ((multiplier _ (finiteMap ℚ g)).val w) ≠ 0 :=
    left_ne_zero_of_mul ((adelic_inv w _).trans_ne one_ne_zero)
  refine ⟨a w,fun h => nz (by rw [m,h,zero_pow (by decide : (2:ℕ) ≠ 0),map_zero]),?_,m⟩
  intro b
  have e : (standard _ (finiteMap ℚ g)).val = a • (1 : Four (𝔸ᶠ[ℚ])) := by
    change (standard ℚ g).val.map (algebraMap ℚ (𝔸ᶠ[ℚ])) = _
    rw [sc]
    ext i j
    by_cases eq : i = j <;> simp [eq,a]
  rw [map_mul,Units.val_mul,e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,
    mul_comm (a := a)]
  rfl

variable (K : Subgroup FiniteG) (compact : IsCompact (K : Set FiniteG))
def spike (v : Good p bad) (b : FiniteG) :=
  ∃ l r : K, ∀ k : K, modulus (placeOf v) b * (probe 1 v k.val)^2 <
    (probe 1 v (l.val * b * r.val))^2

def mode (v : Good p bad) (b : FiniteG) : Fin 3 :=
  if orderAt (placeOf v) b % 2 = 1 then 1 else if spike K v b then 2 else 0

theorem scalar_mode (v : Good p bad) (z : FiniteG) (cent : z ∈ Subgroup.center FiniteG)
    (sc : LocalScalar (placeOf v) z) (b : FiniteG) :
    mode K v (z*b) = mode K v b := by
  obtain ⟨a,nz,col,mu⟩ := sc
  have e : orderAt (placeOf v) z = 2 * WithZero.log (Valued.v a) := by
    have vn : Valued.v a ≠ 0 := by
      have h := left_ne_zero_of_mul ((adelic_inv (placeOf v) (multiplier _ z)).trans_ne one_ne_zero)
      rw [mu,pow_two,map_mul] at h
      exact left_ne_zero_of_mul h
    rw [orderAt,mu,pow_two,map_mul,WithZero.log_mul vn vn,two_mul]
  have mo : modulus (placeOf v) z = ‖a‖^2 := by rw [modulus,mu,norm_pow]
  have col' (g : FiniteG) : probe 1 v (g*z) = probe 1 v g * ‖a‖ := by
    simp only [probe,inv_one,one_mul]
    change ‖(standard _ (g*z)).val (.inl 0) (.inl 0) (placeOf v)‖ = _
    rw [col,norm_mul]
    rfl
  have same : spike K v (z*b) ↔ spike K v b := by
    apply exists_congr
    intro l
    apply exists_congr
    intro r
    apply forall_congr'
    intro k
    have shift : l.val*(z*b)*r.val = (l.val*b*r.val)*z := by
      have h := Subgroup.mem_center_iff.mp cent
      rw [mul_assoc,mul_assoc,← h,mul_assoc,mul_assoc,mul_assoc]
    rw [modulus_mul,mo,shift,col',mul_pow,mul_assoc (‖a‖^2),mul_comm _ (‖a‖^2)]
    exact mul_lt_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr nz) 2)
  have par : (orderAt (placeOf v) (z*b) % 2 = 1) ↔ (orderAt (placeOf v) b % 2 = 1) := by
    rw [order_mul,e]; omega
  simp only [mode,par,same]

include compact in
theorem mode_level (v : Good p bad) (b : FiniteG) (l r : K) :
    mode K v (l.val*b*r.val) = mode K v b := by
  have mo (k : K) : modulus (placeOf v) k.val = 1 :=
    compact_component K compact (placeOf v) k.val k.property
  have eq : modulus (placeOf v) (l.val*b*r.val) = modulus (placeOf v) b := by
    rw [modulus_mul,modulus_mul,mo,mo,one_mul,mul_one]
  have ord : orderAt (placeOf v) (l.val*b*r.val) = orderAt (placeOf v) b := by
    rw [order_mul,order_mul,order_unit _ _ (mo l),order_unit _ _ (mo r),zero_add,add_zero]
  have same : spike K v (l.val*b*r.val) ↔ spike K v b := by
    unfold spike
    rw [eq]
    constructor
    · rintro ⟨i,j,h⟩
      refine ⟨i*l,r*j,?_⟩
      simpa only [Subgroup.coe_mul,mul_assoc] using h
    · rintro ⟨i,j,h⟩
      refine ⟨i*l⁻¹,r⁻¹*j,?_⟩
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left,
        mul_inv_cancel_left] using h
  simp only [mode,ord,same]

theorem mode_identity (v : Good p bad) : mode K v 1 = 0 := by
  have mo : modulus (placeOf v) 1 = 1 := by
    rw [modulus,map_one]; exact norm_one
  have no : ¬ spike K v 1 := by
    rintro ⟨l,r,h⟩
    have e := h (l*r)
    rw [mo,one_mul,mul_one,Subgroup.coe_mul] at e
    exact lt_irrefl _ e
  simp [mode,order_unit _ _ mo,no]

theorem mode_spin (v : Good p bad) : mode K v (heckeElement ℚ p bad (v,1)) = 1 := by
  let w := placeOf v
  have e : (localUniformizer ℚ v.val).val w =
      algebraMap ℚ (w.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ (uniformizer ℚ v.val)) :=
    RestrictedProduct.mulSingle_eq_same (fun u : Prime => u.adicCompletionIntegers ℚ) _ _
  have ord : orderAt (placeOf v) (heckeElement ℚ p bad (v,1)) = -1 := by
    change WithZero.log (Valued.v ((localUniformizer ℚ v.val).val w)) = _
    rw [e,Places.val_global,valuation_of_algebraMap]
    unfold w placeOf
    rw [uniformizer_valuation,WithZero.log_exp]
  rw [mode,ord,if_pos (by decide)]

include compact in
theorem mode_middle (v : Good p bad) : mode K v (heckeElement ℚ p bad (v,2)) = 2 := by
  let y := heckeElement ℚ p bad (v,2)
  let z := heckeElement ℚ p bad (v,0)
  have sc := local_central v (placeOf v)
  have ord : orderAt (placeOf v) y % 2 = 0 := by
    obtain ⟨a,_,_,mu⟩ := sc
    change WithZero.log (Valued.v ((multiplier _ z).val (placeOf v))) % 2 = 0
    have h := left_ne_zero_of_mul ((adelic_inv (placeOf v) (multiplier _ z)).trans_ne one_ne_zero)
    change (multiplier _ z).val (placeOf v) = _ at mu
    rw [mu,pow_two,map_mul] at h ⊢
    rw [WithZero.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    omega
  obtain ⟨a,ha,top⟩ := compact.exists_isMaxOn ⟨1,K.one_mem⟩ (probe_continuous 1 v).continuousOn
  have pos : 0 < probe 1 v a := zero_lt_one.trans_le
    ((probe_self 1 v).symm.le.trans (top K.one_mem))
  have sm : modulus (placeOf v) y < 1 := by
    simp only [modulus,y,heckeElement,Matrix.cons_val_two,pow_two]
    change ‖(localUniformizer ℚ v.val).val (placeOf v) *
      (localUniformizer ℚ v.val).val (placeOf v)‖ < 1
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (uniformizer_small v.val)
      (uniformizer_small v.val).le
  have hit : spike K v y := by
    refine ⟨⟨a,ha⟩,1,fun k => ?_⟩
    change modulus (placeOf v) y * (probe 1 v k.val)^2 < (probe 1 v (a*y*1))^2
    rw [mul_one,probe_middle]
    have low : 0 ≤ probe 1 v k.val := norm_nonneg _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low (top k.property) 2)
      (show 0 ≤ modulus (placeOf v) y from norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos pos 2) sm)
  change mode K v y = 2
  rw [mode,ord,if_neg (by decide : (0:ℤ) ≠ 1),if_pos hit]

def evAt (w : Prime) : 𝔸ᶠ[ℚ] →+* w.adicCompletion ℚ :=
  RestrictedProduct.evalRingHom (fun u : Prime => u.adicCompletion ℚ) w

def coordinates (w : Prime) (b : FiniteG) :=
  ((standard _ b).val.map (evAt w),evAt w (multiplier _ b).val)

theorem coordinates_mul (w : Prime) (a b : FiniteG) :
    coordinates w (a*b) = coordinates w a * coordinates w b := by
  unfold coordinates
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul,map_mul]
  exact Prod.ext (map_mul (evAt w).mapMatrix _ _) rfl

theorem mode_local (v : Good p bad) {a b : FiniteG}
    (eq : coordinates (placeOf v) a = coordinates (placeOf v) b) :
    mode K v a = mode K v b := by
  have m : (multiplier _ a).val (placeOf v) = (multiplier _ b).val (placeOf v) :=
    congrArg Prod.snd eq
  have sp : spike K v a ↔ spike K v b := by
    apply exists_congr
    intro l
    apply exists_congr
    intro r
    have e : coordinates (placeOf v) (l.val*a*r.val) =
        coordinates (placeOf v) (l.val*b*r.val) := by simp only [coordinates_mul,eq]
    have entry : (standard _ (l.val*a*r.val)).val (.inl 0) (.inl 0) (placeOf v) =
        (standard _ (l.val*b*r.val)).val (.inl 0) (.inl 0) (placeOf v) :=
      congrFun (congrFun (congrArg Prod.fst e) (.inl 0)) (.inl 0)
    simp only [modulus,m,probe,inv_one,one_mul,placeOf] at *
    rw [entry]
  simp only [mode,sp,orderAt,m]
  congr 1

theorem coordinates_one (w : Prime) : coordinates w 1 = 1 := by
  simp [coordinates,Matrix.map_one]

theorem off_place (v u : Good p bad) (ne : u ≠ v) (j : Fin 3) :
    coordinates (placeOf u) (heckeElement ℚ p bad (v,j)) = 1 := by
  let w := placeOf u
  have eq : evAt w (localUniformizer ℚ v.val).val = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne (fun a : Prime => a.adicCompletionIntegers ℚ)
      _ (fun h => ne (place_inj h))
  change coordinates w _ = _
  apply Prod.ext
  · ext i l
    by_cases same : i = l
    · subst l
      rcases i with a | a <;> fin_cases a <;> fin_cases j <;>
        simp [coordinates,heckeElement,diagonalSimilitude_matrix,pow_two,eq]
    · fin_cases j <;>
        simp [coordinates,heckeElement,diagonalSimilitude_matrix,same]
  · fin_cases j <;>
      simp [coordinates,heckeElement,diagonalSimilitude_multiplier,pow_two,eq]

include compact in
theorem mode_own (v : Good p bad) (j : Fin 3) :
    mode K v (heckeElement ℚ p bad (v,j)) = j := by
  fin_cases j
  · have h := scalar_mode K v _ (central_commutes p bad v)
      (local_central v (placeOf v)) 1
    rw [mul_one,mode_identity] at h
    exact h
  · exact mode_spin K v
  · exact mode_middle K compact v

def Unused (v : Good p bad) (b : FiniteG) :=
  ∃ k : K, coordinates (placeOf v) b = coordinates (placeOf v) k.val

theorem unused_one (v : Good p bad) : Unused K v 1 := ⟨1,rfl⟩

include compact in
theorem unused_zero (v : Good p bad) (b : FiniteG) (h : Unused K v b) :
    mode K v b = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [mode_local K v hk]
  simpa only [Subgroup.coe_one,mul_one,mode_identity] using mode_level K compact v 1 k 1

theorem unused_away (v u : Good p bad) (ne : u ≠ v) (j : Fin 3) (b : FiniteG) (k : K)
    (h : Unused K u b) :
    Unused K u (b * (k.val * heckeElement ℚ p bad (v,j))) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l*k,by rw [Subgroup.coe_mul,coordinates_mul,coordinates_mul,off_place v u ne,
    mul_one,hl,coordinates_mul]⟩

include compact in
theorem mode_away (v u : Good p bad) (ne : u ≠ v) (j : Fin 3) (b : FiniteG) (k : K) :
    mode K u (b * (k.val * heckeElement ℚ p bad (v,j))) = mode K u b := by
  apply (mode_local K u (b := b * k.val) (by
    rw [coordinates_mul,coordinates_mul,off_place v u ne,mul_one,coordinates_mul])).trans
  simpa only [Subgroup.coe_one,one_mul] using mode_level K compact u b 1 k

include compact in
theorem mode_here (v : Good p bad) (j : Fin 3) (b : FiniteG) (k : K)
    (h : Unused K v b) :
    mode K v (b * (k.val * heckeElement ℚ p bad (v,j))) = j := by
  obtain ⟨l,hl⟩ := h
  apply (mode_local K v (b := (l*k).val * heckeElement ℚ p bad (v,j)) (by
    rw [Subgroup.coe_mul,← mul_assoc,coordinates_mul,coordinates_mul,hl,
      coordinates_mul _ (l.val * k.val),coordinates_mul _ l.val])).trans
  simpa only [Subgroup.coe_one,mul_one,mode_own K compact] using
    mode_level K compact (v := v) (heckeElement ℚ p bad (v,j)) (l*k) 1
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


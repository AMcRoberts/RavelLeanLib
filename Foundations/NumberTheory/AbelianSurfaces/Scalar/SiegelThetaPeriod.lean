import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelMovedReadings

/-! A period test on the same theta function that generates the lifted sheets. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix Complex
open scoped Classical
noncomputable section

def delta (x : ℂ) : Plane := !![x,0;0,0]
def base : Plane := I • (1 : Plane)
def shifted (x : ℝ) := base + delta x

private theorem strict_pair {J : Type} [DecidableEq J] (f : J → ℂ)
    (sf : Summable (fun i => ‖f i‖)) (a b : J) (ne : a ≠ b)
    (diff : (f a).arg ≠ (f b).arg) (ha : f a ≠ 0) (hb : f b ≠ 0) :
    ‖∑' i, f i‖ < ∑' i, ‖f i‖ := by
  let t := ({a,b} : Finset J)
  have small : ‖∑ i ∈ t, f i‖ < ∑ i ∈ t, ‖f i‖ := by
    simp only [t,Finset.sum_insert (show a ∉ ({b} : Finset J) from by simpa using ne),
      Finset.sum_singleton]
    apply lt_of_le_of_ne (norm_add_le _ _)
    intro eq
    exact diff (((Complex.norm_add_eq_iff.mp eq).resolve_left ha).resolve_left hb)
  rw [← sf.of_norm.sum_add_tsum_subtype_compl t,← sf.sum_add_tsum_subtype_compl t]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le small
    (norm_tsum_le_tsum_norm (sf.subtype _)))

theorem phase_ne {x : ℝ} (lo : 0 < x) (hi : x < 2) :
    Complex.exp ((Real.pi : ℂ) * I * x) ≠ 1 := by
  intro eq
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp eq
  have same : (x:ℂ) = n * 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
    rw [e]
    ring
  have val : x = (n:ℝ)*2 := by exact_mod_cast same
  rw [val] at lo hi
  have np : 0 < n := by
    have z := pos_of_mul_pos_left lo (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast z
  have bound : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n from np)
  exact hi.not_ge (by simpa using mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 2))

theorem theta_shift_ne {x : ℝ} (lo : 0 < x) (hi : x < 2) :
    siegelTheta4 (shifted x) ≠ siegelTheta4 base := by
  let f := siegelThetaTerm (shifted x)
  let e : Fin 2 → ℤ := ![1,0]
  have eq (n : Fin 2 → ℤ) : f n = ((Real.exp (-Real.pi * intNormSq n) : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℂ) * I * ((x:ℂ)*(n 0 : ℂ)^2)) := by
    unfold f shifted base siegelThetaTerm quadForm intNormSq
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_two,delta,Matrix.one_apply]
    ring_nf
    simp [Complex.I_sq]
    ring
  have norm (n : Fin 2 → ℤ) : ‖f n‖ = Real.exp (-Real.pi * intNormSq n) := by
    rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im, sq]
  have f0 : f 0 = 1 := by simp [eq,intNormSq]
  have fe : f e = ((Real.exp (-Real.pi) : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * I * x) := by
    simp [eq,e,intNormSq]
  have diff : (f 0).arg ≠ (f e).arg := by
    rw [f0,fe,Complex.arg_one,Complex.arg_real_mul _ (Real.exp_pos _)]
    intro same
    apply phase_ne lo hi
    exact Complex.ext_norm_arg_iff.mpr ⟨by simp [Complex.norm_exp,mul_re,mul_im],
      same.symm.trans Complex.arg_one.symm⟩
  have sm : Summable (fun n => ‖f n‖) := by
    simp_rw [norm]
    exact summable_exp_neg_intNormSq Real.pi_pos
  have strict := strict_pair f sm 0 e (fun bad =>
    zero_ne_one (congrFun bad 0 : (0:ℤ) = 1)) diff (f0.symm ▸ one_ne_zero)
    (Complex.exp_ne_zero _)
  have positive (n : Fin 2 → ℤ) : siegelThetaTerm base n = (‖f n‖ : ℂ) := by
    have at0 : siegelThetaTerm base n = siegelThetaTerm (shifted x) n /
        Complex.exp ((Real.pi : ℂ)*I*((x:ℂ)*(n 0 : ℂ)^2)) := by
      apply (eq_div_iff (Complex.exp_ne_zero _)).mpr
      rw [shifted,siegelThetaTerm,siegelThetaTerm,← Complex.exp_add,quadForm_add,mul_add]
      simp [quadForm,Fin.sum_univ_two,delta]
      congr 1
      ring
    rw [norm,at0,← show f n = siegelThetaTerm (shifted x) n from rfl,eq,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have bound : ‖siegelTheta (shifted x)‖ < ‖siegelTheta base‖ := by
    have h : siegelTheta base = ((∑' n, ‖f n‖ : ℝ) : ℂ) := by
      rw [siegelTheta,Complex.ofReal_tsum]
      exact tsum_congr positive
    rw [h,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    exact strict
  intro same
  have h := congrArg (fun z : ℂ => ‖z‖) same
  simp only [siegelTheta4,norm_pow] at h
  exact (pow_lt_pow_left₀ bound (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)).ne h

section Upper
variable {B : Type} [CommRing B]
def upper (a : B) : Four B :=
  fromBlocks 1 (!![a,0;0,0] : Matrix (Fin 2) (Fin 2) B) 0 1

theorem upper_mul (a b : B) : upper a * upper b = upper (a+b) := by
  simp [upper,fromBlocks_multiply,add_comm]

theorem upper_zero : upper (0:B) = 1 := by
  have z : (!![0,0;0,0] : Matrix (Fin 2) (Fin 2) B) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [upper,z,fromBlocks_one]

def unip (a : B) : GSp B :=
  ⟨(⟨upper a, upper (-a), by rw [upper_mul,add_neg_cancel,upper_zero],
       by rw [upper_mul,neg_add_cancel,upper_zero]⟩,1),by
    change (upper a)ᵀ * Matrix.J (Fin 2) B * upper a = (1:B) • Matrix.J (Fin 2) B
    rw [one_smul,← SymplecticGroup.mem_iff',upper,SymplecticGroup.fromBlocks_mem_iff]
    simp
    ext i j
    fin_cases i <;> fin_cases j <;> rfl⟩

theorem map_upper {C : Type} [CommRing C] (f : B →+* C) (a : B) :
    (upper a).map f = upper (f a) := by
  rw [upper,upper,fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
end Upper

open NumberField
theorem theta_at_arch (a : Arch ℚ) :
    adelic principalFour thetaBase.val (a,1) = archLift siegelTheta4 a := by
  let mu := fun (γ : Rational ℚ) (h : finiteMap ℚ γ ∈ principalFour) => principalFour_multiplier h
  let action := fun (γ : Rational ℚ) (h : finiteMap ℚ γ ∈ principalFour) => principalFour_theta h
  change (classicalSection principalFour mu siegelTheta4 action).val (point a) 1 = _
  rw [classicalSection_apply]
  simpa using rawLift_indep principalFour mu siegelTheta4 action a 1 1 principalFour.one_mem

theorem theta_unip (a : ℚ) :
    adelic principalFour thetaBase.val (archMap ℚ (unip a),1) =
    siegelTheta4 (shifted a) := by
  let v : InfinitePlace ℚ := default
  let A := archMap ℚ (unip a)
  have mu : multiplier _ A = 1 := map_one (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom)
  have rm : realMultiplier (rat_infinitePlace_isReal v) A = 1 := by
    unfold realMultiplier
    rw [mu,Units.val_one,map_one]
  have nm : normMultiplier ℚ A = 1 := by
    change ∏ w : InfinitePlace ℚ, infiniteRead w (multiplier _ A).val = 1
    rw [mu]
    simp
  have mat : atPlace (infiniteRead v) A = upper (a:ℂ) := by
    change ((upper a).map (algebraMap ℚ (InfiniteAdeleRing ℚ))).map (infiniteRead v) = _
    rw [map_upper,map_upper,← RingHom.comp_apply]
    congr 1
    exact map_ratCast (RingHom.comp (infiniteRead v) (algebraMap ℚ (InfiniteAdeleRing ℚ))) a
  have frame : movingFrame A v = fromRows (shifted a) (1:Plane) := by
    rw [movingFrame,mat,basisFrame,upper,fromBlocks_mul_fromRows]
    simp [shifted,base,delta]
  have bot : bottom (movingFrame A v) = 1 := by rw [frame]; rfl
  have period : siegelCoord (movingFrame A v) = shifted a := by
    rw [siegelCoord,bot,frame]
    change shifted a * (1 : Plane)⁻¹ = _
    simp
  rw [theta_at_arch,archLift]
  rw [if_pos (show 0 < realMultiplier (rat_infinitePlace_isReal v) A from rm.symm ▸ zero_lt_one), nm, bot, Matrix.det_one, inv_one, one_pow, one_pow, mul_one, one_mul, period]

#print axioms theta_shift_ne
#print axioms theta_unip

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest

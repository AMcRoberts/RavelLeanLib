import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaPeriod

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram Central Rat.HeightOneSpectrum
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

theorem unip_integral {a : R} (ha : a ∈ intSubring ℚ) (i j : Index) :
    upper a i j ∈ intSubring ℚ := by
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [upper,ha]

theorem unip_four (a : R) (ha : a ∈ intSubring ℚ) : unip (4*a) ∈ principalFour := by
  have b : (4:R)*a ∈ intSubring ℚ := (intSubring ℚ).mul_mem (by simp) ha
  refine ⟨⟨unip_integral b,unip_integral ((intSubring ℚ).neg_mem b),
    (intSubring ℚ).one_mem,(intSubring ℚ).one_mem⟩,?_⟩
  intro w hw
  constructor
  · intro i j
    have cap : Valued.v (((4:R)*a) w) ≤ WithZero.exp (-(fourDepth w : ℤ)) := by
      have eq : (4:R) w = (4:w.adicCompletion ℚ) := by
        change RestrictedProduct.evalRingHom (fun v : RatPlace => v.adicCompletion ℚ)
          (B := fun v => v.adicCompletionIntegers ℚ) (𝓕 := Filter.cofinite) w 4 = 4
        exact map_ofNat _ _
      change Valued.v ((4:R) w * a w) ≤ _
      rw [eq,map_mul,← four_value hw]
      exact mul_le_of_le_one_right zero_le (ha w)
    change Valued.v (upper (4*a) i j w - (1 : Four (w.adicCompletion ℚ)) i j) ≤ _
    have z : (0:R) w = 0 := rfl
    have o : (1:R) w = 1 := rfl
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [upper,z,o] ; exact cap
  change Valued.v ((1 : w.adicCompletion ℚ)-1) ≤ _
  simp

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

def prime := natGenerator (placeSpectrum ℚ v.val)
def offset : ℚ := 4 / (prime v : ℚ)

theorem offset_entry :
    algebraMap ℚ R (offset v) * (localUniformizer ℚ v.val).val = 4 * (residueUnit v.val).val := by
  unfold offset prime residueUnit scalarMap
  rw [div_eq_mul_inv,map_mul,map_ofNat,Units.val_mul,← map_inv]
  change 4 * algebraMap ℚ R _ * _ = 4 * (_ * algebraMap ℚ R (↑(globalPrime _)⁻¹ : ℚ))
  rw [Units.val_inv_eq_inv_val]
  unfold globalPrime
  simp only [Units.val_mk0]
  ring

theorem integral_u (w : Surface.Place ℚ) : (localUniformizer ℚ w).val ∈ intSubring ℚ := by
  intro u
  by_cases atV : u = SpinSheets.loc w
  · subst u
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v (SpinSheets.πv w) ≤ 1
    have h := SpinSheets.val_pow w 1
    rw [pow_one] at h
    rw [h,← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  rw [show (localUniformizer ℚ w).val u = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ atV]
  exact one_mem _

def symbol (middle : Bool) := heckeElement ℚ p bad (v,if middle then 2 else 1)
def shiftedUnit (middle : Bool) : R :=
  (residueUnit v.val).val * (if middle then (localUniformizer ℚ v.val).val else 1)

theorem translated_entry (middle : Bool) :
    finiteMap ℚ (unip (offset v)) * symbol v middle =
      symbol v middle * unip (4 * shiftedUnit v middle) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((upper (offset v)).map (algebraMap ℚ R)) * (standard R (symbol v middle)).val =
      (standard R (symbol v middle)).val * upper (4 * shiftedUnit v middle)
    rw [map_upper]
    let pi := localUniformizer ℚ v.val
    have h := offset_entry v
    change algebraMap ℚ R (offset v) * pi.val = _ at h
    cases middle
    · let d : Index → Rˣ := Sum.elim (fun _ => 1) (fun _ => pi)
      change _ * Matrix.diagonal (fun i => (d i).val) = Matrix.diagonal (fun i => (d i).val) * _
      ext i j
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
        simp [d,upper,shiftedUnit,h]
    · let d : Index → Rˣ := Sum.elim ![1,pi] ![pi^2,pi]
      change _ * Matrix.diagonal (fun i => (d i).val) = Matrix.diagonal (fun i => (d i).val) * _
      ext i j
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
        simp [d,upper,shiftedUnit,sq,← mul_assoc,h,pi]
  change Units.map (algebraMap ℚ R).toMonoidHom 1 * multiplier R (symbol v middle) =
    multiplier R (symbol v middle) * 1
  rw [map_one,one_mul,mul_one]

theorem shift_mem (m : Bool) : unip (4 * shiftedUnit v m) ∈ principalFour := by
  apply unip_four
  have unit : (residueUnit v.val).val ∈ intSubring ℚ := by
    intro u
    exact (unit_val v.val u).le
  exact (intSubring ℚ).mul_mem unit (by split; exact integral_u _; exact one_mem _)

def probes (m : Bool) : Fin 3 → Global ℚ :=
  let γ := unip (offset v)
  ![((1 : Arch ℚ),symbol v m)⁻¹, (archMap ℚ γ,finiteMap ℚ γ), (archMap ℚ γ,1)]

theorem probe_failure (hp : 2 < prime v) (m : Bool) (c : ℂ) :
    ∃ i, adelic principalFour thetaBase.val (probes v m i * (1,symbol v m)) ≠
      c * adelic principalFour thetaBase.val (probes v m i) := by
  by_contra! eig
  let F := adelic principalFour thetaBase.val
  let t : Global ℚ := (1,symbol v m)
  let γ := unip (offset v)
  let a := archMap ℚ γ
  let b := finiteMap ℚ γ
  have e₀ : F (t⁻¹*t) = c * F t⁻¹ := eig 0
  have e₁ : F ((a,b)*t) = c * F (a,b) := eig 1
  have e₂ : F ((a,1)*t) = c * F (a,1) := eig 2
  have nz : c ≠ 0 := by
    intro zero
    rw [inv_mul_cancel,zero,zero_mul] at e₀
    exact siegelTheta4_I_ne_zero ((thetaSection_one le_rfl).symm.trans e₀)
  have eq : (a,b) * t = (a,1) * t * (1,unip (4 * shiftedUnit v m)) := by
    apply Prod.ext
    · change a*1 = a*1*1
      rw [mul_one,mul_one]
    change b * symbol v m = 1 * symbol v m * _
    rw [one_mul]
    exact translated_entry v m
  obtain ⟨left,right,_⟩ := adelic_laws principalFour thetaBase.val
  have val : F (a,b) = F 1 := by
    have e := left γ 1
    rw [mul_one] at e
    exact e
  have same : F (a,1) = F 1 := by
    apply mul_left_cancel₀ nz
    rw [← val,← e₁,← e₂,eq]
    exact (right ((a,1)*t) _ (shift_mem v m)).symm
  have gt : (2:ℝ) < (prime v : ℝ) := by exact_mod_cast hp
  have pos : 0 < (prime v : ℝ) := lt_trans (by norm_num : (0:ℝ) < 2) gt
  have lo : 0 < (offset v : ℝ) := by rw [offset,Rat.cast_div,Rat.cast_natCast]; positivity
  have hi : (offset v : ℝ) < 2 := by
    rw [offset,Rat.cast_div,Rat.cast_natCast,div_lt_iff₀ pos]
    exact lt_of_eq_of_lt (by norm_num : ((4:ℚ) : ℝ) = 2*2)
      (mul_lt_mul_of_pos_left gt (by norm_num))
  apply theta_shift_ne lo hi
  exact (theta_unip (offset v)).symm.trans (same.trans (thetaSection_one le_rfl))

theorem no_right_eigen (hp : 2 < prime v) (m : Bool) (c : ℂ) :
    ¬ ∀ g : Global ℚ, adelic principalFour thetaBase.val (g * (1,symbol v m)) =
      c * adelic principalFour thetaBase.val g := by
  obtain ⟨i,fail⟩ := probe_failure v hp m c
  exact fun eq => fail (eq _)

#print axioms probe_failure
#print axioms no_right_eigen
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest

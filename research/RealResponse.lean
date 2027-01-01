import research.UpperResponse
namespace Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Matrix NumberField Filter Topology
open scoped Classical NumberField.AdeleRing Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Replace the rows strictly above the cut by the corresponding unit rows. -/
def corner (a : Mat n ℝ) (j : Edge n) : Mat n ℝ :=
  Matrix.of fun i k => if i < j.val then (1 : Mat n ℝ) i k else a i k

theorem corner_mul (u a : Mat n ℝ) (hu : Upper u) (j : Edge n) :
    corner (u*a) j = corner u j * corner a j := by
  ext i l
  by_cases hi : i < j.val
  · rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [corner,hi]
    · intro k _ ne
      simp [corner,hi,Matrix.one_apply_ne ne.symm]
    exact fun h => (h (Finset.mem_univ _)).elim
  simp only [corner,Matrix.of_apply,if_neg hi,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < j.val
  · rw [hu.1 i k (hk.trans_le (le_of_not_gt hi)),zero_mul,zero_mul]
  rw [if_neg hk]

theorem corner_unit (u : Mat n ℝ) (hu : Upper u) (j : Edge n) :
    (corner u j).det = 1 := by
  have up : (corner u j).IsUpperTriangular := by
    intro i k h
    change k < i at h
    simp [corner,hu.1 i k h,Matrix.one_apply_ne (ne_of_gt h)]
  rw [Matrix.det_of_isUpperTriangular up]
  exact Finset.prod_eq_one fun i _ => by simp [corner,hu.2]

theorem fixed_column (u : Mat n ℝ) (hu : Upper u) (j : Edge n) (b : Mat n ℝ)
    (i : Fin n) : (b * (corner u j).adjugate) i j.val = b i j.val := by
  have col (k : Fin n) : corner u j k j.val = (1 : Mat n ℝ) k j.val := by
    rcases lt_trichotomy k j.val with h|h|h
    · simp [corner,h]
    · subst k; simp [corner,hu.2]
    simp [corner,hu.1 _ _ h,Matrix.one_apply_ne (ne_of_gt h)]
  have same (c : Mat n ℝ) : (c * corner u j) i j.val = c i j.val := by
    conv_rhs => rw [← Matrix.mul_one c]
    simp only [Matrix.mul_apply,col]
  rw [← same (b * (corner u j).adjugate),Matrix.mul_assoc,Matrix.adjugate_mul,corner_unit _ hu,one_smul,Matrix.mul_one]

def numerator (a : Mat n ℝ) (j : Edge n) :=
  (a * (corner a j).adjugate) (prev j) j.val

theorem numerator_mul (u a : Mat n ℝ) (hu : Upper u) (j : Edge n) :
    numerator (u*a) j = numerator a j + u (prev j) j.val * (corner a j).det := by
  rw [numerator,corner_mul _ _ hu,Matrix.adjugate_mul_distrib,← Matrix.mul_assoc,
    fixed_column _ hu,Matrix.mul_assoc,Matrix.mul_apply]
  have low (k : Fin n) (hk : j.val ≤ k) :
      (a * (corner a j).adjugate) k j.val = (corner a j).det * (1 : Mat n ℝ) k j.val := by
    have same : (a * (corner a j).adjugate) k j.val =
        (corner a j * (corner a j).adjugate) k j.val := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by
        rw [show corner a j k l = a k l from if_neg (not_lt.mpr hk)]
    rw [same,Matrix.mul_adjugate,Matrix.smul_apply,smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (prev j)),
    Finset.sum_eq_single j.val]
  · rw [hu.2,one_mul,low _ le_rfl,Matrix.one_apply_eq,mul_one]
    rfl
  · intro k mem ne
    have kp := (Finset.mem_erase.mp mem).1
    rcases kp.lt_or_gt with h|h
    · rw [hu.1 _ _ h,zero_mul]
    have ge : j.val ≤ k := by
      change j.val.val - 1 < k.val at h
      omega
    rw [low k ge,Matrix.one_apply_ne ne,mul_zero,mul_zero]
  exact fun no => (no (Finset.mem_erase.mpr ⟨(lt_edge j).ne',Finset.mem_univ _⟩)).elim

def coord (a : Mat n ℝ) (j : Edge n) := numerator a j / (corner a j).det
def weight (a : Mat n ℝ) := min 1 |∏ j : Edge n, (corner a j).det|
def realWave (a : Mat n ℝ) : ℂ :=
  (weight a : ℂ) * wave (∑ j : Edge n,coord a j)

theorem real_left (u a : Mat n ℝ) (hu : Upper u) :
    realWave (u*a) = wave (traceU u) * realWave a := by
  have det (j : Edge n) : (corner (u*a) j).det = (corner a j).det := by
    rw [corner_mul _ _ hu,det_mul,corner_unit _ hu,one_mul]
  have same : weight (u*a) = weight a := by simp only [weight,det]
  rw [realWave,realWave,same]
  by_cases h : ∏ j : Edge n, (corner a j).det = 0
  · simp [weight,h]
  have plus (j : Edge n) : coord (u*a) j = coord a j + u (prev j) j.val := by
    rw [coord,coord,det,numerator_mul _ _ hu,add_div,mul_div_cancel_right₀ _
      (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))]
  simp_rw [plus]
  rw [Finset.sum_add_distrib,wave_add,traceU]
  ring

theorem real_one : realWave (1 : Mat n ℝ) = 1 := by
  have eq (j : Edge n) : corner 1 j = 1 := by ext; simp [corner]
  simp only [realWave,weight,coord,numerator,eq,Matrix.adjugate_one,Matrix.mul_one,
    Matrix.det_one,Finset.prod_const_one,abs_one,min_self]
  have off (j : Edge n) : (1 : Mat n ℝ) (prev j) j.val = 0 :=
    Matrix.one_apply_ne (lt_edge j).ne
  simp [off,wave]


theorem norm_wave (a : Mat n ℝ) : ‖realWave a‖ = weight a := by
  rw [realWave,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (le_min zero_le_one (abs_nonneg _))

theorem real_cont : Continuous (realWave (n := n)) := by
  have cc (j : Edge n) : Continuous (fun a : Mat n ℝ => corner a j) := by
    apply continuous_matrix
    intro i l
    by_cases h : i < j.val
    · simp only [corner,Matrix.of_apply,if_pos h]; exact continuous_const
    simp only [corner,Matrix.of_apply,if_neg h]
    exact continuous_id.matrix_elem i l
  have dd (j : Edge n) := (cc j).matrix_det
  have wc : Continuous (weight (n := n)) :=
    continuous_const.min (continuous_finsetProd _ (fun j _ => dd j)).abs
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases zero : weight a = 0
  · have e := (norm_eq_zero.mp ((norm_wave a).trans zero))
    rw [ContinuousAt,e,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_wave]
    exact zero ▸ wc.continuousAt (x := a)
  have live (j : Edge n) : (corner a j).det ≠ 0 := by
    intro e
    have h : (∏ i : Edge n, (corner a i).det) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) e
    apply zero
    rw [weight,h,abs_zero,min_eq_right zero_le_one]
  have num (j : Edge n) : Continuous (fun a : Mat n ℝ => numerator a j) :=
    (continuous_id.matrix_mul (cc j).matrix_adjugate).matrix_elem _ _
  have coords : ContinuousAt (fun b => ∑ j : Edge n, coord b j) a := by
    apply tendsto_finsetSum
    intro j _
    exact (num j).continuousAt.div (dd j).continuousAt (live j)
  exact (Complex.continuous_ofReal.comp wc).continuousAt.mul
    (wave_cont.continuousAt.comp coords)

#print axioms real_left
#print axioms real_cont
end
end Foundations.NumberTheory.AbelianSurfaces.ATG.Phase

import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingBound

/-! # Matching the two physical losses on the terminal spectral probability

Both losses use the same probability, before normalizing either loss by
its own mass. Pairing two separately normalized laws would erase the
quantity charged to the waiting budget.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Transport
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
variable {ρ : Measure ℝ} {i n : ℕ}

/-- The unspent part of the physical loss and the unspent part of the
geometric loss are read on the same terminal probability. -/
def fast (i n : ℕ) (E : ℝ) := max 0 (clockMass i n - common n i E)
def slow (i n : ℕ) (E : ℝ) := max 0 (common n i E - clockMass i n)

def supply (ρ : Measure ℝ) (i n : ℕ) := ∫ E, fast i n E ∂prob ρ n
def demand (ρ : Measure ℝ) (i n : ℕ) := ∫ E, slow i n E ∂prob ρ n

theorem common_integrable (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n) :
    Integrable (common n i) (prob ρ n) := by
  let _ := probability cut nz n
  apply (integrable_const (μ := prob ρ n) (1:ℝ)).mono'
    (by unfold common; fun_prop)
  exact Eventually.of_forall fun E => by
    rw [Real.norm_eq_abs,common,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (radius_anti le)) (le_max_right _ _))

theorem marginals (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n) :
    Integrable (fast i n) (prob ρ n) ∧ Integrable (slow i n) (prob ρ n) := by
  let _ := probability cut nz n
  have h := common_integrable cut nz le
  have c := integrable_const (μ := prob ρ n) (clockMass i n)
  have z := integrable_const (μ := prob ρ n) (0:ℝ)
  exact ⟨z.sup (c.sub h),z.sup (h.sub c)⟩

theorem balance (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n) :
    demand ρ i n - supply ρ i n = retainedMass ρ i n - clockMass i n := by
  let _ := probability cut nz n
  obtain ⟨f,s⟩ := marginals cut nz le
  have e (E : ℝ) : slow i n E - fast i n E = common n i E - clockMass i n := by
    unfold slow fast
    rcases le_total (clockMass i n) (common n i E) with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),sub_zero]
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
  rw [demand,supply,← integral_sub s f]
  simp_rw [e]
  rw [integral_sub (common_integrable cut nz le) (integrable_const _)]
  simp [retainedMass]

/-- A pair consumes one unit on each side. Its admissibility is local
in the two separate energy coordinates. -/
structure Pairing (ρ : Measure ℝ) (i n : ℕ) where
  density : ℝ → ℝ → ℝ
  nn : ∀ E F, 0 ≤ density E F
  first : ∀ E, (∫ F, density E F ∂prob ρ n) ≤ slow i n E
  second : ∀ F, (∫ E, density E F ∂prob ρ n) ≤ fast i n F
  first_int : Integrable (fun E => ∫ F, density E F ∂prob ρ n) (prob ρ n)
  second_int : Integrable (fun F => ∫ E, density E F ∂prob ρ n) (prob ρ n)
  same : (∫ E, ∫ F, density E F ∂prob ρ n ∂prob ρ n) =
    ∫ F, ∫ E, density E F ∂prob ρ n ∂prob ρ n

def Pairing.mass (P : Pairing ρ i n) :=
  ∫ E, ∫ F, P.density E F ∂prob ρ n ∂prob ρ n

theorem capacity (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n)
    (P : Pairing ρ i n) : P.mass ≤ min (demand ρ i n) (supply ρ i n) := by
  obtain ⟨f,s⟩ := marginals cut nz le
  unfold Pairing.mass
  refine le_min (integral_mono P.first_int s P.first) ?_
  rw [P.same]
  exact integral_mono P.second_int f P.second

/-- The maximizing density is constructed without knowing whether the
clock was paid. Division by zero gives the empty pairing. -/
theorem realize_capacity (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n) :
    ∃ P : Pairing ρ i n, P.mass = min (demand ρ i n) (supply ρ i n) ∧
      ∀ E F, 0 < P.density E F →
        common n i F < clockMass i n ∧ clockMass i n < common n i E := by
  let D := demand ρ i n
  let S := supply ρ i n
  let b := max D S
  have sn (E) : 0 ≤ slow i n E := le_max_left _ _
  have fn (E) : 0 ≤ fast i n E := le_max_left _ _
  have dn : 0 ≤ D := integral_nonneg sn
  have sp : 0 ≤ S := integral_nonneg fn
  have db : D ≤ b := le_max_left _ _
  have sb : S ≤ b := le_max_right _ _
  have bn := dn.trans db
  have ratio {x : ℝ} (h : x ≤ b) : x / b ≤ 1 := by
    rcases bn.eq_or_lt with z|p
    · simp [← z]
    exact (div_le_one p).mpr h
  let r := fun E F => slow i n E * fast i n F / b
  have row (E) : (∫ F, r E F ∂prob ρ n) = slow i n E * (S/b) := by
    unfold r
    rw [integral_div,integral_const_mul,mul_div_assoc]
    rfl
  have col (F) : (∫ E, r E F ∂prob ρ n) = fast i n F * (D/b) := by
    unfold r
    rw [integral_div,integral_mul_const,mul_comm,mul_div_assoc]
    rfl
  obtain ⟨f,s⟩ := marginals cut nz le
  have total : (∫ E, ∫ F, r E F ∂prob ρ n ∂prob ρ n) = D*S/b := by
    simp_rw [row]
    rw [integral_mul_const,← mul_div_assoc]
    rfl
  have rev : (∫ F, ∫ E, r E F ∂prob ρ n ∂prob ρ n) = D*S/b := by
    simp_rw [col]
    rw [integral_mul_const,← mul_div_assoc,mul_comm D S]
    rfl
  let P : Pairing ρ i n := {
    density := r
    nn := fun E F => div_nonneg (mul_nonneg (sn E) (fn F)) bn
    first := fun E => (row E).le.trans (mul_le_of_le_one_right (sn E) (ratio sb))
    second := fun F => (col F).le.trans (mul_le_of_le_one_right (fn F) (ratio db))
    first_int := by simp_rw [row]; exact s.mul_const _
    second_int := by simp_rw [col]; exact f.mul_const _
    same := total.trans rev.symm }
  refine ⟨P,total.trans ?_,?_⟩
  · change D*S/b = min D S
    rcases bn.eq_or_lt with z|p
    · have hz := le_antisymm (db.trans z.ge) dn
      simp [← z,hz,min_eq_left sp]
    rw [div_eq_iff p.ne']
    unfold b
    rcases le_total D S with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  · intro E F h
    change 0 < slow i n E * fast i n F / b at h
    constructor
    · by_contra! bad
      have z : fast i n F = 0 := max_eq_left (sub_nonpos.mpr bad)
      simp [z] at h
    · by_contra! bad
      have z : slow i n E = 0 := max_eq_left (sub_nonpos.mpr bad)
      simp [z] at h

theorem residual (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) (le : i ≤ n) :
    ∃ P : Pairing ρ i n, (∀ Q : Pairing ρ i n, Q.mass ≤ P.mass) ∧
      demand ρ i n - P.mass = max 0 (retainedMass ρ i n - clockMass i n) := by
  obtain ⟨P,eq,_⟩ := realize_capacity cut nz le
  refine ⟨P,fun Q => (capacity cut nz le Q).trans_eq eq.symm,?_⟩
  rw [eq,← balance cut nz le]
  rcases le_total (demand ρ i n) (supply ρ i n) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Transport

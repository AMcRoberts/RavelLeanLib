import Foundations.Substitutions.WilsonTick.RavelCloverNativeFaithful

/-! # Conservation and the exact kernel of time-difference observations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open scoped InnerProductSpace
variable {ρ : Measure ℝ} (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
  {u a : ℝ}

/-- A difference probe loses exactly the component fixed by propagation. -/
def increment (ha : 0 < a) (hu : 0 < u) (n : ℕ) :=
  let v := traceState cut (show 0 < (n:ℝ)+1+a by positivity)
  v - evolve hn hu.le v

theorem fixed_support (hu : 0 < u) (x : TraceSpace ρ) :
    evolve hn hu.le x = x ↔ ∀ᵐ E ∂ρ, E ≠ 0 → x E = 0 := by
  constructor
  · intro h
    have e := evolve_ae hn hu.le x
    rw [h] at e
    filter_upwards [e] with E he hE
    have ne : timeFactor u E ≠ 1 := by
      unfold timeFactor
      rw [Ne,Complex.ofReal_eq_one,Real.exp_eq_one_iff]
      exact mul_ne_zero (neg_ne_zero.mpr hu.ne') hE
    by_contra nz
    exact ne (mul_right_cancel₀ nz (he.symm.trans (one_mul _).symm))
  · intro h
    apply Lp.ext
    filter_upwards [h,evolve_ae hn hu.le x] with E he eq
    rw [eq]
    by_cases z : E = 0
    · simp [timeFactor,z]
    · rw [he z,mul_zero]

theorem fixed_all (hu : 0 < u) {x : TraceSpace ρ} (h : evolve hn hu.le x = x) :
    ∀ v : ℝ, ∀ hv : 0 ≤ v, evolve hn hv x = x := by
  intro v hv
  rcases hv.eq_or_lt with e|p
  · subst v
    apply Lp.ext
    filter_upwards [evolve_ae hn le_rfl x] with E he
    rw [he]
    simp [timeFactor]
  exact (fixed_support hn p x).mpr ((fixed_support hn hu x).mp h)

theorem invisible_iff (ha : 0 < a) (hu : 0 < u) (x : TraceSpace ρ) :
    (∀ n : ℕ, inner ℂ (increment hn cut ha hu n) x = 0) ↔
    (∀ v : ℝ, ∀ hv : 0 ≤ v, evolve hn hv x = x) := by
  constructor
  · intro h
    apply fixed_all hn hu
    apply probe_separates hn cut ha
    intro n
    have e := h n
    simp only [increment,inner_sub_left,evolve_symm hn hu.le] at e
    exact (sub_eq_zero.mp e).symm
  · intro h n
    simp only [increment,inner_sub_left,evolve_symm hn hu.le,h u hu.le,sub_self]

theorem mobile_probes (ha : 0 < a) (hu : 0 < u) {x y : TraceSpace ρ}
    (hx : x ∈ mobile hn) (hy : y ∈ mobile hn)
    (eq : ∀ n : ℕ, inner ℂ (increment hn cut ha hu n) x =
      inner ℂ (increment hn cut ha hu n) y) : x = y := by
  have zero := (invisible_iff hn cut ha hu (x-y)).mp
    (fun n => by rw [inner_sub_right,eq n,sub_self])
  have mem : x-y ∈ mobile hn := (mobile hn).sub_mem hx hy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (mem (x-y) zero))

/-- The entire fixed sector is determined by one scalar read of a fixed
vector. All differences together with this single read separate all states. -/
theorem one_read (ha : 0 < a) (hu : 0 < u) {x y : TraceSpace ρ}
    (eq : ∀ n : ℕ, inner ℂ (increment hn cut ha hu n) x =
      inner ℂ (increment hn cut ha hu n) y)
    (base : inner ℂ (traceState cut ha) x = inner ℂ (traceState cut ha) y) : x = y := by
  have fixed := (invisible_iff hn cut ha hu (x-y)).mp
    (fun n => by rw [inner_sub_right,eq n,sub_self])
  apply sub_eq_zero.mp
  apply probe_zero hn cut ha
  intro n
  have p : 0 ≤ (n:ℝ)+1 := by positivity
  rw [← evolve_trace hn cut ha p,evolve_symm,fixed _ p,inner_sub_right,base,sub_self]

/-- Exact preservation of the norm for one positive time forces stationarity. -/
theorem conserved_iff (hu : 0 < u) (x : TraceSpace ρ) :
    ‖evolve hn hu.le x‖ = ‖x‖ ↔ evolve hn hu.le x = x := by
  refine ⟨fun h => ?_,fun e => congrArg norm e⟩
  have p : 0 ≤ u/2 := (half_pos hu).le
  let y := evolve hn p x
  have ne : ‖y‖ = ‖x‖ := by
    have l : ‖evolve hn hu.le x‖ ≤ ‖y‖ := by
      rw [evolve_half hn hu.le x]
      simpa only [one_mul] using! evolve_bound hn p y
    exact le_antisymm (by simpa only [one_mul] using! evolve_bound hn p x) (h ▸ l)
  have eq : inner ℂ (evolve hn hu.le x) x = inner ℂ y y := by
    rw [evolve_half hn hu.le x,evolve_symm]
  have z : ‖evolve hn hu.le x - x‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),eq,inner_self_eq_norm_sq,ne,h]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))

theorem strict_mobile (hu : 0 < u) {x : TraceSpace ρ} (hx : x ∈ mobile hn) (nz : x ≠ 0) :
    0 < ‖evolve hn hu.le x‖ ∧ ‖evolve hn hu.le x‖ < ‖x‖ := by
  refine ⟨norm_pos_iff.mpr (fun h => nz (evolve_injective hn hu.le (h.trans (map_zero _).symm))),
    lt_of_le_of_ne (by simpa only [one_mul] using! evolve_bound hn hu.le x) ?_⟩
  intro eq
  exact nz (inner_self_eq_zero.mp (hx x (fixed_all hn hu ((conserved_iff hn hu x).mp eq))))

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.invisible_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.strict_mobile
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.one_read

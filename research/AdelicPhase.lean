import research.ChallengeInterface
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicOrbits
import Foundations.NumberTheory.AbelianSurfaces.ATG.NormAssembly

namespace Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Scalar Scalar.Cusp Scalar.Places NumberField RamanujanBound.Statement
open MeasureTheory Topology Filter
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def wave (r : ℝ) := Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I))
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem wave_int (z : ℤ) : wave z = 1 := by
  rw [wave,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]
theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave,← mul_assoc,Complex.norm_exp]
  simp [Complex.mul_re]
theorem wave_cont : Continuous wave := by unfold wave; fun_prop

def frac (x : 𝔸ᶠ[ℚ]) := (exists_rat_sub_mem_intSubring x).choose
def phase (x : 𝔸[ℚ]) := wave (ratInfRingEquiv x.1 - frac x.2)

theorem at_offset (x : 𝔸[ℚ]) (r : ℚ)
    (h : x.2 - algebraMap ℚ 𝔸ᶠ[ℚ] r ∈ intSubring ℚ) :
    phase x = wave (ratInfRingEquiv x.1 - r) := by
  have mem : algebraMap ℚ 𝔸ᶠ[ℚ] (r - frac x.2) ∈ intSubring ℚ := by
    have hh := (intSubring ℚ).sub_mem (exists_rat_sub_mem_intSubring x.2).choose_spec h
    rw [show (exists_rat_sub_mem_intSubring x.2).choose = frac x.2 from rfl] at hh
    rw [map_sub]
    convert hh using 1
    abel
  obtain ⟨z,eq⟩ := (rat_mem_intSubring_iff _).mp mem
  have step : (r:ℝ) - (frac x.2 : ℝ) = z := by exact_mod_cast eq
  unfold phase
  rw [show ratInfRingEquiv x.1 - ↑(frac x.2) =
    (ratInfRingEquiv x.1 - r) + (z:ℝ) by rw [← step]; abel,wave_add,wave_int,mul_one]

theorem phase_add (x y : 𝔸[ℚ]) : phase (x+y) = phase x * phase y := by
  have mem : (x+y).2 - algebraMap ℚ 𝔸ᶠ[ℚ] (frac x.2 + frac y.2) ∈ intSubring ℚ := by
    rw [map_add,show (x+y).2 = x.2 + y.2 from rfl,add_sub_add_comm]
    exact add_mem (exists_rat_sub_mem_intSubring _).choose_spec
      (exists_rat_sub_mem_intSubring _).choose_spec
  rw [at_offset _ _ mem,show (x+y).1 = x.1 + y.1 from rfl,map_add,Rat.cast_add,add_sub_add_comm,wave_add]
  rfl

theorem integral_phase (x : 𝔸ᶠ[ℚ]) (h : x ∈ intSubring ℚ) : phase (0,x) = 1 := by
  rw [at_offset (0,x) 0 (by rw [map_zero,sub_zero]; exact h)]
  simp [wave]

theorem phase_rat (q : ℚ) : phase (algebraMap ℚ 𝔸[ℚ] q) = 1 := by
  change phase (ratDiag q) = _
  rw [at_offset _ q (by rw [ratDiag_snd,sub_self]; exact zero_mem _),
    ratDiag_fst,ratInfRingEquiv_algebraMap,sub_self]
  simp [wave]

theorem phase_mk {x y : 𝔸[ℚ]}
    (h : (QuotientAddGroup.mk x : AdeleClass ℚ) = QuotientAddGroup.mk y) :
    phase x = phase y := by
  obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp h
  have eq : x + algebraMap ℚ 𝔸[ℚ] q = y := by
    rw [hq,add_neg_cancel_left]
  exact (congrArg phase eq).symm ▸ (by rw [phase_add,phase_rat,mul_one])

def half : 𝔸[ℚ] := (ratInfRingEquiv.symm (1/2),0)
theorem half_phase : phase half = -1 := by
  rw [at_offset _ 0 (by rw [map_zero,sub_zero]; exact zero_mem _)]
  simp only [half,RingEquiv.apply_symm_apply,Rat.cast_zero,sub_zero,wave,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (1:ℂ)/2 * (2 * Real.pi * Complex.I) = Real.pi * Complex.I by ring,Complex.exp_pi_mul_I]

def χ (x : AdeleClass ℚ) := phase x.out
theorem shift (x : AdeleClass ℚ) :
    χ (QuotientAddGroup.mk half + x) = -χ x := by
  have eq : phase (QuotientAddGroup.mk half + x : AdeleClass ℚ).out = phase (half + x.out) := by
    apply phase_mk
    have rep (a : AdeleClass ℚ) : (QuotientAddGroup.mk a.out : AdeleClass ℚ) = a := Quotient.out_eq' a
    rw [rep,QuotientAddGroup.mk_add,rep]
  rw [χ,eq,phase_add,half_phase,neg_one_mul]
  rfl

theorem cont : Continuous phase := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let q := frac x.2
  have c : Continuous (fun y : 𝔸[ℚ] => wave (ratInfRingEquiv y.1 - (q:ℝ))) :=
    wave_cont.comp ((ratInfRingEquiv_continuous.comp continuous_fst).sub continuous_const)
  apply c.continuousAt.congr
  have near : ∀ᶠ y : 𝔸[ℚ] in 𝓝 x, y.2 - algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ :=
    (continuous_snd.sub continuous_const).continuousAt.eventually
      ((intSubring_isOpen ℚ).eventually_mem (exists_rat_sub_mem_intSubring x.2).choose_spec)
  exact near.mono fun y h => (at_offset y q h).symm

#print axioms shift
end
end Foundations.NumberTheory.AbelianSurfaces.ATG.Phase

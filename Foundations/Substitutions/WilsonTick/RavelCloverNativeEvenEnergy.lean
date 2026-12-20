import Foundations.Substitutions.WilsonTick.RavelCloverNativeCrossTime

/-! # The even integer step separates spectral vectors on a common axis

Energy is pushed forward under multiplication by two before using the
project's separation theorem. This step does not require a second
lattice sequence or any divisibility of the original mesh schedule.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace CrossTime
open Repoint
variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

open scoped ENNReal

def twiceEnergy : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ 2 (by norm_num)
def doubleLaw (ρ : Measure ℝ) := ρ.map twiceEnergy

theorem double_support (hn : ρ (Iio 0) = 0) : doubleLaw ρ (Iio 0) = 0 := by
  rw [doubleLaw,Measure.map_apply twiceEnergy.measurable measurableSet_Iio]
  have e : twiceEnergy ⁻¹' Iio 0 = Iio 0 := by
    ext x
    change (2:ℝ)*x < 0 ↔ x < 0
    constructor <;> intro h <;> linarith
  rw [e,hn]

theorem double_cut (cut : HasEnergyCutoffs ρ) : HasEnergyCutoffs (doubleLaw ρ) := by
  intro t tp
  rw [doubleLaw,lintegral_map (by fun_prop) twiceEnergy.measurable]
  have e (E : ℝ) : -t*twiceEnergy E = -(2*t)*E := by
    change -t*(2*E) = _
    ring
  simp_rw [e]
  exact cut _ (by positivity)

theorem recover_even (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (x : TraceSpace ρ)
    (orth : ∀ n : ℕ, ⟪traceState cut (show 0 < 2*((n:ℝ)+1)+1 by positivity),x⟫_ℂ = 0) :
    x = 0 := by
  have back : MeasurePreserving twiceEnergy.symm (doubleLaw ρ) ρ := by
    refine ⟨twiceEnergy.symm.measurable,?_⟩
    rw [doubleLaw,Measure.map_map twiceEnergy.symm.measurable twiceEnergy.measurable]
    simp
  let y : TraceSpace (doubleLaw ρ) := Lp.compMeasurePreserving twiceEnergy.symm back x
  have a : ∀ᵐ E ∂ρ, y (twiceEnergy E) = x E := by
    have map := Lp.coeFn_compMeasurePreserving x back
    have front : MeasurePreserving twiceEnergy ρ (doubleLaw ρ) :=
      ⟨twiceEnergy.measurable,rfl⟩
    filter_upwards [front.quasiMeasurePreserving.ae map] with E h
    change y (twiceEnergy E) = (⇑x ∘ twiceEnergy.symm) (twiceEnergy E) at h
    simpa only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] using h
  have z : y = 0 := by
    apply probe_zero (double_support hn) (double_cut cut) (by norm_num : (0:ℝ) < 1/2)
    intro n
    rw [← orth n,L2.inner_def,L2.inner_def]
    have front : MeasurePreserving twiceEnergy ρ (doubleLaw ρ) :=
      ⟨twiceEnergy.measurable,rfl⟩
    have h : 0 < (n:ℝ)+1+1/2 := by positivity
    have k : 0 < 2*((n:ℝ)+1)+1 := by positivity
    refine (front.integral_comp' _).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [a,front.quasiMeasurePreserving.ae (traceState_ae (double_cut cut) h),
        traceState_ae cut k] with E e f g
    have u : timeFactor ((n:ℝ)+1+1/2) (twiceEnergy E) = timeFactor (2*((n:ℝ)+1)+1) E := by
      change timeFactor _ (2*E) = _
      unfold timeFactor
      ring_nf
    rw [e,f,g,u]
  have norm : ‖y‖ = ‖x‖ := Lp.norm_compMeasurePreserving _ _
  rw [z,norm_zero] at norm
  exact norm_eq_zero.mp norm.symm

theorem step_power (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j n : ℕ) :
    ⟪atOrigin P a (probe P.E.cut (i+2*n)),atOrigin P b (probe P.E.cut j)⟫_ℂ =
      ⟪atOrigin P a (probe P.E.cut i),atOrigin P b (probe P.E.cut (j+2*n))⟫_ℂ := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,mixed_step hs,ih]
    rw [show j+2+2*n=j+(2*n+2) by omega]

def transfer (P : Action D A C) (a b : Γ) (x : TraceSpace S.spectrum) :=
  ContinuousLinearMap.adjoint (atOrigin P a).toContinuousLinearMap (atOrigin P b x)

theorem transfer_right (P : Action D A C) (a b : Γ) (x y : TraceSpace S.spectrum) :
    ⟪x,transfer P a b y⟫_ℂ = ⟪atOrigin P a x,atOrigin P b y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem transfer_left (P : Action D A C) (a b : Γ) (x y : TraceSpace S.spectrum) :
    ⟪transfer P b a x,y⟫_ℂ = ⟪atOrigin P a x,atOrigin P b y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

def weighted (hn : ρ (Iio 0) = 0) (i : ℕ) (x : TraceSpace ρ) :=
  evolve hn (by positivity : 0 ≤ (i:ℝ)+1) x

theorem weighted_pair (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (i n : ℕ) (x : TraceSpace ρ) :
    let r := traceState cut (show 0 < 2*((n:ℝ)+1)+1 by positivity)
    ⟪r,weighted hn i x⟫_ℂ = ⟪probe cut (i+2*(n+1)),x⟫_ℂ ∧
    ⟪r,star (weighted hn i x)⟫_ℂ = ⟪x,probe cut (i+2*(n+1))⟫_ℂ := by
  intro r
  have p : evolve hn (by positivity : 0 ≤ (i:ℝ)+1) r = probe cut (i+2*(n+1)) := by
    unfold r probe
    rw [evolve_trace]
    have eq : (i:ℝ)+1+(2*((n:ℝ)+1)+1) = ((i+2*(n+1):ℕ):ℝ)+1+1 := by push_cast; ring
    exact congrArg (fun a : Times => traceState cut (t := a.val) a.property)
      (show (⟨(i:ℝ)+1+(2*((n:ℝ)+1)+1),by simp only [Times,mem_Ioi]; positivity⟩ : Times) =
        ⟨((i+2*(n+1):ℕ):ℝ)+1+1,by simp only [Times,mem_Ioi]; positivity⟩ from Subtype.ext eq)
  constructor
  · rw [weighted,← evolve_symm,p]
  have sym (v : TraceSpace ρ) : ⟪r,star v⟫_ℂ = ⟪v,r⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    unfold r
    filter_upwards [Lp.coeFn_star v,traceState_ae cut
      (show 0 < 2*((n:ℝ)+1)+1 by positivity)] with E a b
    rw [a,b,RCLike.inner_apply,RCLike.inner_apply,Pi.star_apply]
    rw [mul_comm]
    exact congrArg (fun z : ℂ => z * star (v E)) (Complex.conj_ofReal _)
  rw [sym,weighted,evolve_symm,p]

theorem spectral_balance (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) :
    weighted P.E.hn i (transfer P a b (probe P.E.cut j)) =
      star (weighted P.E.hn j (transfer P b a (probe P.E.cut i))) := by
  apply sub_eq_zero.mp
  apply recover_even P.E.hn P.E.cut
  intro n
  rw [inner_sub_right,(weighted_pair P.E.hn P.E.cut i n _).1,
    (weighted_pair P.E.hn P.E.cut j n _).2,transfer_right,transfer_left,
    step_power hs P a b i j (n+1),sub_self]

end CrossTime
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.spectral_balance


import Foundations.Substitutions.WilsonTick.RavelBoundaryAmplitude
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordSmearing

/-! # A full Wilson word on each side of a fixed plane -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


def field (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (U : Configuration g (ravelLattice g slope N p)) :=
  ∏ i, scale g slope N p * (cloverEnergy (x i) U - sliceMean (law g slope N p))

theorem field_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :
    Continuous (field g slope N p x) :=
  continuous_finsetProd _ fun _ _ => ((clover_cont _).sub continuous_const).const_mul _

theorem field_integral (hz : 0 < traceNormalization g slope N) (x : Sites g slope N p n) :
    moment g slope N p x = ((∫ U, field g slope N p x U ∂law g slope N p : ℝ) : ℂ) := by
  unfold moment WilsonFamily.finiteMoment
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  unfold field
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => insertion_exact hz (x i) U

theorem moment_shift (hz : 0 < traceNormalization g slope N) (x : Sites g slope N p n)
    (k : ℕ) : moment g slope N p (advance x k) = moment g slope N p x := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  rw [field_integral hz,field_integral hz]
  apply congrArg Complex.ofReal
  have h := wilsonLaw_integral_shift (tsite (ravelLattice g slope N p) k) (W.beta N p)
    W.haar (field g slope N p x)
  simp only [field,clover_shift] at h
  exact h

def Inside (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  ∀ i, 2 ≤ siteTime (x i) ∧ siteTime (x i) < (p+1)*(N+2)

theorem Fits.next_inside {y : Sites g slope N p b} (fy : Fits g slope N p y) :
    Inside g slope N p (advance y 1) := by
  intro i
  obtain ⟨lo,hi⟩ := fy i
  let l := ravelLattice g slope N p
  have lim : siteTime (y i)+1 < l.val := by
    rw [show l.val = _ from ravel_lattice_even (g := g) slope N p]
    omega
  have eq : siteTime (advance y 1 i) = siteTime (y i)+1 := by
    change ((y i timeAxis + (Pi.single timeAxis ((1:ℕ) : ZMod l.val) : Site l) timeAxis)
      : ZMod l.val).val = _
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (y i timeAxis),← Nat.cast_add]
    exact ZMod.val_natCast_of_lt lim
  rw [eq]
  omega

theorem Padded.inside {x : Sites g slope N p n} {m : ℕ} (pad : Padded g slope N p m x)
    (hm : 1 ≤ m) : Inside g slope N p x := by
  intro i
  have h := pad i
  omega

theorem reflect_tick {l : ℕ+} (x : Site l) : reflS (x + tsite l 1) = reflSite x := by
  funext i
  by_cases e : i = timeAxis
  · subst i
    simp only [reflS,Function.update_self,reflSite_time,Pi.add_apply,tsite,Pi.single_eq_same]
    push_cast
    ring
  · rw [reflSite_space _ e]
    simp only [reflS,Function.update_of_ne e,Pi.add_apply,tsite,Pi.single_eq_of_ne e,add_zero]

theorem field_local {x : Sites g slope N p n} (big : 3 ≤ (p+1)*(N+2))
    (hx : Inside g slope N p x) (U V : Configuration g (ravelLattice g slope N p))
    (same : ∀ e, PZ ((p+1)*(N+2)) e → U e = V e) :
    field g slope N p x U = field g slope N p x V := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq := (site_local (ravel_lattice_even (g := g) slope N p) big
    (hx i).1 (hx i).2 U).1 V same
  rw [eq]

theorem field_join (big : 3 ≤ (p+1)*(N+2)) (x : Sites g slope N p n)
    {y : Sites g slope N p b} (fy : Fits g slope N p y)
    (U : Configuration g (ravelLattice g slope N p)) :
    field g slope N p (join x y) U =
      field g slope N p x U * field g slope N p (advance y 1) (reflConf U) := by
  unfold field join
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq := (site_local (ravel_lattice_even (g := g) slope N p) big
    (fy.next_inside i).1 (fy.next_inside i).2 U).2
  rw [eq,advance,reflect_tick]

end
end Foundations.Substitutions.WilsonTick.CloverNative

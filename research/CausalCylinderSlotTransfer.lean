import research.CausalCylinderSlotQuadrature
import Foundations.Substitutions.WilsonTick.RavelPlaquetteEnergyScale
import Foundations.Substitutions.Dynamics.SurvivalMass

namespace NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {s : ℝ} {N p M q : ℕ}

instance full_prior (g : GaugeGroup) (s : ℝ) : Measure.IsOpenPosMeasure (prior g s) where
  open_pos B op ne := by
    let W := ravelWilsonFamily g s
    let : IsProbabilityMeasure W.haar := W.probability
    let : W.haar.IsHaarMeasure := W.invariantHaar
    obtain ⟨x,hx⟩ := ne
    obtain ⟨I,u,live,sub⟩ := isOpen_pi_iff.mp op x hx
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    unfold prior
    rw [Measure.infinitePi_pi _ (fun i hi => (live i hi).1.measurableSet)]
    exact pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => (live i hi).1.measure_ne_zero W.haar ⟨x i,(live i hi).2⟩)

theorem unit_mass (g : GaugeGroup) (s : ℝ) (N p : ℕ) :
    (∫ V, density g s N p V ∂prior g s) = 1 := by
  have h := pull g s N p (fun _ => 1) continuous_const
  simp only [integral_const,probReal_univ,one_smul,mul_one,integral_complex_ofReal] at h
  exact_mod_cast h.symm

private theorem rigidity (h : density g s N p ≤ᵐ[prior g s] density g s M q) :
    density g s N p = density g s M q := by
  have a := integrable_of_integral_eq_one (unit_mass g s N p)
  have b := integrable_of_integral_eq_one (unit_mass g s M q)
  have z : (fun V => density g s M q V - density g s N p V) =ᵐ[prior g s] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ (b.sub a)).mp
    · simp only [Pi.sub_apply,integral_sub b a,unit_mass,unit_mass,sub_self]
    exact h.mono fun _ hv => sub_nonneg.mpr hv
  exact Measure.eq_of_ae_eq (z.mono fun _ hv => (sub_eq_zero.mp hv).symm)
    (density_cont g s N p) (density_cont g s M q)

private theorem live_face (hg : g.IsSimple) (hs : 0 < s) :
    ∃ u : g.image, 0 < holonomyEnergy u := by
  obtain ⟨c,cp,_,_,big⟩ := ravelWilson_running_inverse_action hg hs
  obtain ⟨k,hk⟩ := big.exists
  let W := ravelWilsonFamily g s
  let l := W.period 0 * W.denominator k
  have pos := lt_of_lt_of_le (mul_pos cp (pow_pos (Nat.cast_pos.mpr l.pos) 4)) (hk 0).1
  by_contra! no
  have all (U : Configuration g l) : wilsonEnergy U = 0 := by
    refine le_antisymm (Finset.sum_nonpos fun i _ => ?_) (wilsonEnergy_nonneg U)
    exact no (plaquette U i.1 i.2.val.1 i.2.val.2)
  change 0 < W.beta k 0 * ∫ U, wilsonEnergy U ∂wilsonLaw g l (W.beta k 0) W.haar at pos
  simp [all] at pos

private theorem fresh (g : GaugeGroup) (s : ℝ)
    (grow : (ravelLattice g s N p).val < (ravelLattice g s M q).val) :
    ∃ x : Site (ravelLattice g s M q), ∀ y : Site (ravelLattice g s N p),
      addr g s M q (x,0) ≠ addr g s N p (y,0) := by
  by_contra! cover
  choose f hf using cover
  have inj : Function.Injective f := by
    intro x y h
    exact congrArg Prod.fst (unique g s M q ((hf x).trans ((congrArg
      (fun z => addr g s N p (z,0)) h).trans (hf y).symm)))
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,ZMod.card] at size
  exact (Nat.pow_lt_pow_left grow Fintype.card_ne_zero).not_ge size

#print axioms rigidity
#print axioms fresh
#print axioms live_face

private theorem positive_sum {l : ℕ+} (U : Configuration g l) (j : Site l × Directions)
    (hit : 0 < plaqEnergy j.1 j.2 U) : 0 < wilsonEnergy U := by
  rw [wilsonEnergy_eq_sum]
  exact Finset.sum_pos' (fun i _ => plaqEnergy_nonneg i.1 i.2 U) ⟨j,Finset.mem_univ _,hit⟩

private theorem positive_of_face {l : ℕ+} (x : Site l) (d : Directions)
    (U : Configuration g l) (u : g.image) (hu : 0 < holonomyEnergy u)
    (eq : plaquette U x d.val.1 d.val.2 = u) : 0 < wilsonEnergy U := by
  apply positive_sum U (x,d)
  simp only [plaqEnergy,eq]
  exact hu

private theorem spike {l : ℕ+} (hl : 1 < l.val) (x : Site l) (u : g.image)
    (hu : 0 < holonomyEnergy u) :
    0 < wilsonEnergy (g := g) (l := l) (fun e => if e = (x,0) then u else 1) := by
  refine positive_of_face x ⟨(0,1),by decide⟩ _ u hu ?_
  have shift : x + Pi.single (1 : Axis) 1 ≠ x := by
    intro h
    have z := add_left_cancel (h.trans (add_zero x).symm)
    have e := congrFun z (1 : Axis)
    rw [Pi.single_eq_same, Pi.zero_apply] at e
    have bad := congrArg ZMod.val e
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hl,ZMod.val_zero] at bad
    exact Nat.one_ne_zero bad
  simp [plaquette,shift,show (1 : Axis) ≠ 0 by decide]

private theorem zero_action (g : GaugeGroup) (l : ℕ+) :
    wilsonEnergy (g := g) (l := l) 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have e : plaquette (g := g) 1 i.1 i.2.val.1 i.2.val.2 = 1 := by simp [plaquette]
  rw [e]
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _ = 0
  simp only [Matrix.trace_one,Fintype.card_fin,Complex.natCast_re]
  rw [div_self (by positivity),sub_self]

set_option maxHeartbeats 700000 in
theorem change (hg : g.IsSimple) (hs : 0 < s)
    (grow : (ravelLattice g s N p).val < (ravelLattice g s M q).val) :
    density g s N p ≠ density g s M q := by
  obtain ⟨u,hu⟩ := live_face hg hs
  obtain ⟨x,hx⟩ := fresh g s grow
  let V : Field g := Function.update 1 (addr g s M q (x,0)) u
  have old : restrict g s N p V = 1 := by
    funext e
    have ne : addr g s N p e ≠ addr g s M q (x,0) := by
      rintro h
      have he : e.2 = 0 := congrArg (fun w : Address => w.2) h
      exact hx e.1 (h.symm.trans (congrArg (addr g s N p) (Prod.ext rfl he)))
    exact Function.update_of_ne ne _ _
  have new : restrict g s M q V = (fun e => if e = (x,0) then u else 1) := by
    funext e
    simp [restrict,V,Function.update_apply,(unique g s M q).eq_iff]
  have small : 1 < (ravelLattice g s M q).val :=
    lt_of_le_of_lt (ravelLattice g s N p).pos grow
  have bp : 0 < (ravelWilsonFamily g s).beta M q :=
    mul_pos hs (Real.log_pos (by exact lt_add_of_nonneg_of_lt (Nat.cast_nonneg M) (by norm_num : (1:ℝ) < 2)))
  have diff : density g s M q V < density g s M q 1 := by
    let : IsProbabilityMeasure (ravelWilsonFamily g s).haar := (ravelWilsonFamily g s).probability
    unfold density
    apply div_lt_div_of_pos_right _ (wilsonPartition_pos _ _ _)
    rw [Real.exp_lt_exp,new,show restrict g s M q 1 = 1 from rfl,zero_action,mul_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos bp) (spike small x u hu)
  have same : density g s N p V = density g s N p 1 := by unfold density; rw [old]; rfl
  intro eq
  rw [eq] at same
  exact diff.ne same
#print axioms change

theorem both_directions (hg : g.IsSimple) (hs : 0 < s)
    (grow : (ravelLattice g s N p).val < (ravelLattice g s M q).val) :
    (∃ᶠ V in ae (prior g s), 1 < step g s N p M q V) ∧
    (∃ᶠ V in ae (prior g s), step g s N p M q V < 1) := by
  have ne := change hg hs grow
  constructor
  · intro h
    apply ne.symm
    apply rigidity
    filter_upwards [h] with V hv
    exact (div_le_one (density_pos g s N p V)).mp (le_of_not_gt hv)
  · intro h
    apply ne
    apply rigidity
    filter_upwards [h] with V hv
    exact (one_le_div (density_pos g s N p V)).mp (le_of_not_gt hv)

open Foundations.Substitutions.Dynamics.SurvivalMass
theorem no_survival_row (hg : g.IsSimple) (hs : 0 < s)
    (grow : (ravelLattice g s N p).val < (ravelLattice g s M q).val)
    {Node Edge : Type*} [Fintype Edge] (K : Kernel Node Unit Edge)
    (row : Field g → Node) (depth : Field g → ℕ) :
    ∃ᶠ V in ae (prior g s), K.survival () (depth V) (row V) < step g s N p M q V :=
  (both_directions hg hs grow).1.mono fun V gt =>
    lt_of_le_of_lt (K.survival_le_one () (depth V) (row V)) gt

#print axioms both_directions
#print axioms no_survival_row
end
end NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement

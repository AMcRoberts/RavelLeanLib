import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceRecut

/-! Positive coverage of an ordered return by local Wilson draws.
The native Haar step energies telescope along the full return. The
initial positive mass is supplied by an actual thermal cap. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

private theorem bm_square {X : Type*} [MeasurableSpace X] [Nonempty X] {f : X → ℝ} (h : BM f) :
    BM (fun x => (f x)^2) := by
  simpa only [pow_two] using h.mul h

/-- Squared change of a read under a right translation in the native
Wilson link Haar measure. -/
def wilsonReturnStepEnergy (f : SUtwo.El → ℝ) (u : SUtwo.El) : ℝ :=
  ∫ x,(f (x*u)-f x)^2 ∂SUtwo.probHaar

theorem wilson_return_step_energy_bm (f : SUtwo.El → ℝ) (fb : BM f) :
    BM (wilsonReturnStepEnergy f) := by
  obtain ⟨B,hB⟩ := fb.2
  let integrand (u x : SUtwo.El) := (f (x*u)-f x)^2
  have bm (u : SUtwo.El) : BM (integrand u) := by
    exact bm_square ((Replica.bm_comp fb (measurable_id.mul measurable_const)).sub fb)
  have g (p : SUtwo.El × SUtwo.El) : integrand p.1 p.2 = (f (p.2*p.1)-f p.2)^2 := rfl
  have gm : Measurable (fun p : SUtwo.El × SUtwo.El => integrand p.1 p.2) := by
    simp_rw [g]
    exact ((fb.1.comp (measurable_snd.mul measurable_fst)).sub (fb.1.comp measurable_snd)).pow_const 2
  refine ⟨gm.stronglyMeasurable.integral_prod_right'.measurable, (2*B)^2, fun u => ?_⟩
  have pos : 0 ≤ wilsonReturnStepEnergy f u := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg pos]
  have point (x : SUtwo.El) : integrand u x ≤ (2*B)^2 := by
    have h := (abs_sub _ _).trans (add_le_add (hB (x*u)) (hB x))
    exact (sq_abs (f (x*u)-f x)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (h.trans_eq (by ring)) 2)
  have h := integral_mono (μ := SUtwo.probHaar) (bm u).int (integrable_const _) point
  simpa only [wilsonReturnStepEnergy,integrand,integral_const,probReal_univ,one_smul] using h

/-- Telescope the complete ordered read along the same chain.
The price is a sum of native step energies, with a single length
factor. Left endpoint changes are absorbed by the original Haar law. -/
theorem wilson_return_energy_le_ordered_steps (f : SUtwo.El → ℝ) (fb : BM f)
    (p : ℕ → SUtwo.El) (M : ℕ) (start : p 0 = 1) :
    wilsonReturnStepEnergy f (p M) ≤
      (M:ℝ)*∑ j ∈ Finset.range M,wilsonReturnStepEnergy f ((p j)⁻¹*p (j+1)) := by
  let μ := SUtwo.probHaar
  let A (j : ℕ) (x : SUtwo.El) := (f (x*p (j+1))-f (x*p j))^2
  have read (u : SUtwo.El) : BM (fun x => f (x*u)) :=
    Replica.bm_comp fb (measurable_id.mul measurable_const)
  have stepI (j : ℕ) : Integrable (A j) μ := (bm_square ((read (p (j+1))).sub (read (p j)))).int
  have pt (x : SUtwo.El) : (f (x*p M)-f x)^2 ≤ (M:ℝ)*∑ j ∈ Finset.range M,A j x := by
    let v (j : ℕ) := f (x*p j)
    have sum : (∑ j ∈ Finset.range M,(v (j+1)-v j)) = f (x*p M)-f x := by
      simpa only [v,start,mul_one] using Finset.sum_range_sub v M
    rw [← sum]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
      (fun _ => (1:ℝ)) (fun j => v (j+1)-v j)
    simpa [A,v] using h
  have hh := integral_mono (μ := μ) (bm_square ((read (p M)).sub fb)).int
    ((integrable_finsetSum _ (fun j _ => stepI j)).const_mul (M:ℝ)) pt
  change _ ≤ ∫ x,(M:ℝ)*∑ j ∈ Finset.range M,A j x ∂μ at hh
  rw [integral_const_mul,integral_finsetSum _ fun j _ => stepI j] at hh
  have changeRead (j : ℕ) : (∫ x,A j x ∂μ) = wilsonReturnStepEnergy f ((p j)⁻¹*p (j+1)) := by
    let G := fun x => (f (x*((p j)⁻¹*p (j+1)))-f x)^2
    have eq (x : SUtwo.El) : (x*p j)*((p j)⁻¹*p (j+1)) = x*p (j+1) := by group
    have point (x : SUtwo.El) : A j x = G (x*p j) := by simp only [A,G,eq]
    simp_rw [point]
    exact (measurePreserving_mul_right μ (p j)).integral_comp
      (Homeomorph.mulRight (p j)).measurableEmbedding G
  simpa only [changeRead,wilsonReturnStepEnergy,μ] using hh

/-- The length-two comparison used when the two local steps are
averaged over a common Haar neighborhood. -/
theorem wilson_return_energy_two_steps (f : SUtwo.El → ℝ) (fb : BM f)
    (u v : SUtwo.El) :
    wilsonReturnStepEnergy f (u*v) ≤ 2*(wilsonReturnStepEnergy f u+wilsonReturnStepEnergy f v) := by
  let p (j : ℕ) := if j = 0 then 1 else if j = 1 then u else u*v
  have h := wilson_return_energy_le_ordered_steps f fb p 2 (by simp [p])
  simpa [Finset.sum_range_succ,p,mul_assoc] using h

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

/-- Chord cap in the actual SU(2) Haar group. -/
def wilsonHaarCap (r : ℝ) : Set SUtwo.El := {x | returnChord x 1 ≤ r}

theorem wilson_haar_cap_measurable (r : ℝ) : MeasurableSet (wilsonHaarCap r) := by
  apply measurableSet_le _ measurable_const
  unfold returnChord
  exact (((continuous_subtype_val.comp Orient.lift_cont).measurable).sub measurable_const).norm

private theorem wilson_haar_cap_price (x : SUtwo.El) :
    returnChord x 1 ^ 2 = 2*SUtwo.price x := by
  simpa [returnChord,norm_sub_rev] using lift_chord_sq_eq_price x 1

private def wilsonHaarCapHeat (s : ℝ) (u : SUtwo.El) : ℝ := Real.exp (-s*SUtwo.price u)

private theorem haar_cap_heat_integral_radial (s : ℝ) :
    (∫ u,wilsonHaarCapHeat s u ∂SUtwo.probHaar) = (2/Real.pi)*Radial.A s := by
  unfold wilsonHaarCapHeat
  rw [Bridge.haar_integral]
  simp_rw [Bridge.price_Φ,show ∀ t : ℝ, Real.exp (-s*(1-t)) =
    Real.exp (-s)*Real.exp (s*t) by intro t; rw [← Real.exp_add]; congr 1; ring]
  rw [integral_const_mul]
  have h : (∫ x, Real.exp (s*(x : ℍ[ℝ]).re) ∂Sphere.σ) =
      (Sphere.σ Set.univ).toReal * (2/Real.pi) * (Real.exp s * Radial.A s) := by
    have h := Orient.cond_norm 1 (by simp) s
    simpa [Quaternion.inner_def] using h
  rw [h]
  have ne := Bridge.σ_univ_pos.ne'
  have e : Real.exp (-s)*Real.exp s = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = ((Sphere.σ Set.univ).toReal⁻¹*(Sphere.σ Set.univ).toReal) *
        (Real.exp (-s)*Real.exp s) * ((2/Real.pi)*Radial.A s) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ne,e,one_mul,one_mul]

private theorem wilson_heat_cap_ratio {s : ℝ} (s1 : 1 ≤ s) :
    (∫ u,wilsonHaarCapHeat (s/2) u ∂SUtwo.probHaar) ≤
      Radial.K*(∫ u,wilsonHaarCapHeat s u ∂SUtwo.probHaar) := by
  have h := Radial.moment_bound s1
  have combine :
      (∫ v in (0:ℝ)..2,Real.exp (s*v/2)*Radial.rad s v) = Radial.A (s/2) := by
    unfold Radial.A
    apply intervalIntegral.integral_congr fun v _ => ?_
    unfold Radial.rad
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [combine,div_le_iff₀ (Radial.A_pos s1)] at h
  rw [haar_cap_heat_integral_radial,haar_cap_heat_integral_radial]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/Real.pi)).trans_eq (by ring)

private theorem wilson_heat_cap_integrable (s : ℝ) :
    Integrable (wilsonHaarCapHeat s) SUtwo.probHaar :=
  (Real.continuous_exp.comp (continuous_const.mul SUtwo.continuous_price)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A genuine Haar cap has polynomial mass. The proof uses the native
thermal normalizer and its concentration bound on the same group. -/
theorem wilson_haar_cap_cubic_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      c*r^3 ≤ SUtwo.probHaar.real (wilsonHaarCap r) := by
  let C := 4*(2*Radial.K+1)
  have K0 : 0 ≤ Radial.K := by unfold Radial.K; positivity
  have C1 : 1 ≤ C := by unfold C; linarith only [K0]
  refine ⟨(2/Real.pi)*(Real.exp (-1)*(1/(2*C))*Real.sqrt (1/(2*C)))/2,
    by positivity,?_⟩
  intro r r0 r1
  let s := C/r^2
  let μ := SUtwo.probHaar
  let B := wilsonHaarCap r
  have rsq : r^2 ≤ 1 := by nlinarith only [r1,r0,mul_nonneg r0.le (sub_nonneg.mpr r1)]
  have s1 : 1 ≤ s := by
    apply (le_div_iff₀ (sq_pos_of_pos r0)).mpr
    simpa only [one_mul] using rsq.trans C1
  have hm := wilson_haar_cap_measurable r
  have ht (u : SUtwo.El) : 0 ≤ wilsonHaarCapHeat s u := Real.exp_nonneg _
  have within :
      (∫ u in B,wilsonHaarCapHeat s u ∂μ) ≤ μ.real B := by
    calc
      _ ≤ ∫ _u in B,(1:ℝ) ∂μ :=
        setIntegral_mono_on (wilson_heat_cap_integrable s).integrableOn
          (integrable_const _).integrableOn hm (fun u _ =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (zero_le_one.trans s1)) (SUtwo.price_range u).1))
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  have outside (u : SUtwo.El) (hu : u ∈ Bᶜ) :
      wilsonHaarCapHeat s u ≤ Real.exp (-(2*Radial.K+1))*wilsonHaarCapHeat (s/2) u := by
    have h : r < returnChord u 1 := lt_of_not_ge hu
    have p : r^2/2 ≤ SUtwo.price u := by
      have sq := pow_le_pow_left₀ r0.le h.le 2
      rw [wilson_haar_cap_price] at sq
      linarith only [sq]
    have e : (s/2)*(r^2/2) = 2*Radial.K+1 := by
      dsimp [s,C]
      field_simp [r0.ne']
      ring
    have bound := mul_le_mul_of_nonneg_left p (show 0 ≤ s/2 by positivity)
    rw [e] at bound
    unfold wilsonHaarCapHeat
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [bound])
  have tail : (∫ u in Bᶜ,wilsonHaarCapHeat s u ∂μ) ≤
      Real.exp (-(2*Radial.K+1))*(∫ u,wilsonHaarCapHeat (s/2) u ∂μ) := by
    rw [← integral_const_mul]
    have i := (wilson_heat_cap_integrable (s/2)).const_mul (Real.exp (-(2*Radial.K+1)))
    exact (setIntegral_mono_on (wilson_heat_cap_integrable s).integrableOn
      i.integrableOn hm.compl (fun x hx => outside x hx)).trans
      (setIntegral_le_integral i (Eventually.of_forall fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
  have half : Real.exp (-(2*Radial.K+1))*Radial.K ≤ 1/2 := by
    have h : 2*Radial.K ≤ Real.exp (2*Radial.K+1) := by
      linarith only [Real.add_one_le_exp (2*Radial.K+1)]
    have e := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(2*Radial.K+1)))
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    nlinarith only [e]
  have tail' : (∫ u in Bᶜ,wilsonHaarCapHeat s u ∂μ) ≤
      (1/2)*(∫ u,wilsonHaarCapHeat s u ∂μ) := by
    refine tail.trans ((mul_le_mul_of_nonneg_left (wilson_heat_cap_ratio s1)
      (Real.exp_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right half (integral_nonneg ht)
  have split := integral_add_compl (μ := μ) hm (wilson_heat_cap_integrable s)
  have lower : ((∫ u,wilsonHaarCapHeat s u ∂μ)/2) ≤ μ.real B := by
    linarith only [split,tail',within]
  refine le_trans ?_ lower
  rw [haar_cap_heat_integral_radial]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Radial.A_lower s1) (by positivity : 0 ≤ 2/Real.pi)) (by norm_num : (0:ℝ) ≤ 2))
  have form : 1/(2*s) = r^2*(1/(2*C)) := by
    dsimp [s]
    field_simp [r0.ne',show C ≠ 0 by linarith]
  rw [form,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r0.le]
  exact le_of_eq (by ring)

/-- Even at growing coupling, a centered Wilson one-link conditional
assigns a fixed density on a cap of radius of order one over coupling. -/
theorem wilson_centered_heat_density_on_cap {K β : ℝ}
    (K0 : 0 ≤ K) (β0 : 0 ≤ β) (u : SUtwo.El)
    (hu : u ∈ wilsonHaarCap (1/(1+K*β))) :
    Real.exp (-1) ≤ wilsonHaarCapHeat (K*β) u /
      (∫ v,wilsonHaarCapHeat (K*β) v ∂SUtwo.probHaar) := by
  let s := K*β
  let Z := ∫ v,wilsonHaarCapHeat s v ∂SUtwo.probHaar
  have s0 : 0 ≤ s := mul_nonneg K0 β0
  have den : 0 < 1+s := by positivity
  have Z0 : 0 < Z := by
    rw [show Z = ∫ v,wilsonHaarCapHeat s v ∂SUtwo.probHaar from rfl,
      integral_pos_iff_support_of_nonneg (f := wilsonHaarCapHeat s) (fun _ => Real.exp_nonneg _) (wilson_heat_cap_integrable s)]
    have full : Function.support (wilsonHaarCapHeat s) = Set.univ :=
      Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne')
    rw [full,measure_univ]
    exact zero_lt_one
  have Z1 : Z ≤ 1 := by
    have v := integral_mono (μ := SUtwo.probHaar) (wilson_heat_cap_integrable s)
      (integrable_const (1:ℝ)) (fun x => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s0) (SUtwo.price_range x).1))
    simpa only [Z,integral_const,probReal_univ,one_smul] using v
  have square := pow_le_pow_left₀ (show 0 ≤ returnChord u 1 from norm_nonneg _)
    (show returnChord u 1 ≤ 1/(1+s) from hu) 2
  rw [wilson_haar_cap_price] at square
  have p : s*SUtwo.price u ≤ 1 := by
    have recip : (1/(1+s))^2 ≤ 1/(1+s) := by
      have h : 1/(1+s) ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(1+s))
    have h : s*(1/(1+s)) ≤ 1 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ den).mpr (by linarith)
    have product := mul_le_mul_of_nonneg_left (square.trans recip) s0
    nlinarith only [product,h, mul_nonneg s0 (SUtwo.price_range u).1]
  change Real.exp (-1) ≤ wilsonHaarCapHeat s u/Z
  apply (le_div_iff₀ Z0).mpr
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) Z1).trans
    (Real.exp_le_exp.mpr (by linarith only [p]))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

private theorem capChordsUnderMultiplication (x y : SUtwo.El) :
    returnChord (x*y) 1 ≤ returnChord x 1+returnChord y 1 := by
  have h := returnChord_triangle (x*y) x 1
  rw [show returnChord (x*y) x = returnChord y 1 from
      by simpa only [mul_one] using returnChord_left x y 1] at h
  exact h.trans_eq (add_comm ..)

private theorem capChordInversion (x : SUtwo.El) : returnChord x⁻¹ 1 = returnChord x 1 := by
  unfold returnChord
  rw [Orient.lift_inv,Orient.lift_one,← star_one (R := ℍ[ℝ]),← star_sub,norm_star,star_one]

/-- A local displacement is compared with two reads in the same
wider cap. Its energy is paid by averaging over intermediate
native values on the original Haar measure. -/
theorem wilson_local_step_paid_by_cap (f : SUtwo.El → ℝ) (fb : BM f)
    (r : ℝ) (g : SUtwo.El) (hg : g ∈ wilsonHaarCap (r/2)) :
    SUtwo.probHaar.real (wilsonHaarCap (r/2))*wilsonReturnStepEnergy f g ≤
      4*∫ x in wilsonHaarCap r,wilsonReturnStepEnergy f x ∂SUtwo.probHaar := by
  let μ := SUtwo.probHaar
  let D := wilsonReturnStepEnergy f
  let B := wilsonHaarCap (r/2)
  let C := wilsonHaarCap r
  let T := fun x : SUtwo.El => x⁻¹*g
  have mB := wilson_haar_cap_measurable (r/2)
  have mC := wilson_haar_cap_measurable r
  have d0 (x) : 0 ≤ D x := integral_nonneg fun _ => sq_nonneg _
  have dB : BM D := wilson_return_step_energy_bm f fb
  have di : Integrable D μ := dB.int
  have sub : B ⊆ C := by
    intro x hx
    change returnChord x 1 ≤ r
    have t : returnChord x 1 ≤ r/2 := hx
    have pos : 0 ≤ returnChord x 1 := norm_nonneg _
    linarith only [pos,t]
  have move (x) (hx : x ∈ B) : T x ∈ C := by
    change returnChord (x⁻¹*g) 1 ≤ r
    have h := capChordsUnderMultiplication x⁻¹ g
    rw [capChordInversion] at h
    exact h.trans ((add_le_add (show returnChord x 1 ≤ r/2 from hx)
      (show returnChord g 1 ≤ r/2 from hg)).trans_eq (by ring))
  have transport : MeasurePreserving T μ μ :=
    (measurePreserving_mul_right μ g).comp (Measure.measurePreserving_inv μ)
  have tri (x : SUtwo.El) : D g ≤ 2*(D x+D (T x)) := by
    have q := wilson_return_energy_two_steps f fb x (x⁻¹*g)
    rwa [show x*(x⁻¹*g) = g by group] at q
  have en : Integrable (fun x => D (T x)) μ := (Replica.bm_comp dB transport.measurable).int
  have inner₁ : (∫ x in B,D x ∂μ) ≤ ∫ x in C,D x ∂μ :=
    setIntegral_mono_set dB.int.integrableOn (Eventually.of_forall d0) (Eventually.of_forall sub)
  have inner₂ : (∫ x in B,D (T x) ∂μ) ≤ ∫ x in C,D x ∂μ := by
    have intF : Integrable (fun x => C.indicator D (T x)) μ := by
      have integ : Integrable (C.indicator D) (μ.map T) := by
        rw [transport.map_eq]
        exact di.indicator mC
      exact integ.comp_measurable transport.measurable
    calc
      _ = ∫ x in B,C.indicator D (T x) ∂μ := by
        apply setIntegral_congr_fun mB
        intro x hx
        change D (T x) = C.indicator D (T x)
        rw [Set.indicator_of_mem (move x hx)]
      _ ≤ ∫ x,C.indicator D (T x) ∂μ :=
        setIntegral_le_integral intF (Eventually.of_forall fun _ => Set.indicator_nonneg (fun x _ => d0 x) _)
      _ = _ := by
        rw [← integral_map (μ := μ) transport.measurable.aemeasurable
          (dB.1.indicator mC).aestronglyMeasurable,transport.map_eq,integral_indicator mC]
  have h := setIntegral_mono_on (integrable_const (D g)).integrableOn
    ((di.add en).const_mul 2).integrableOn mB (fun x _ => tri x)
  change (∫ _x in B,D g ∂μ) ≤ ∫ x in B,2*(D x+D (T x)) ∂μ at h
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add di.integrableOn en.integrableOn] at h
  linarith only [h,inner₁,inner₂]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin Orient
open scoped BigOperators Quaternion ENNReal

noncomputable section

private theorem quaternion_unit_real_bounds (q : ℍ[ℝ]) (h : ‖q‖ = 1) :
    -1 ≤ q.re ∧ q.re ≤ 1 := by
  have inner : inner ℝ q (1 : ℍ[ℝ]) = q.re := by simp [Quaternion.inner_def]
  have b := abs_real_inner_le_norm q (1 : ℍ[ℝ])
  rw [inner,h,norm_one,mul_one,abs_le] at b
  exact b

private theorem quaternion_unit_norm_sq (q : ℍ[ℝ]) (h : ‖q‖ = 1) : Quaternion.normSq q = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self,h,mul_one]

/-- The square root on the real hemisphere, including the antipodal
element. It is used to construct a chain of local Haar steps. -/
theorem wilson_half_step (g : SUtwo.El) :
    ∃ h : SUtwo.El, h*h = g ∧ 2*(returnChord h 1)^2 ≤ (returnChord g 1)^2 := by
  let q : ℍ[ℝ] := lift g
  have qn : ‖q‖ = 1 := lift_norm _
  have rbound := quaternion_unit_real_bounds q qn
  have sqQ := quaternion_unit_norm_sq q qn
  suffices ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ 0 ≤ w.re ∧ w*w = q by
    obtain ⟨w,wn,w0,ww⟩ := this
    let h := Bridge.Φ ⟨w,by rw [Metric.mem_sphere,dist_zero_right,wn]⟩
    have lh : (lift h : ℍ[ℝ]) = w := by simp [h,lift_Φ]
    refine ⟨h,?_⟩
    have ge : h*h = g := by
      apply lift_inj
      rw [lift_mul,lh,ww]
    refine ⟨ge,?_⟩
    unfold returnChord
    rw [lh,lift_one,norm_sub_one_sq w wn,norm_sub_one_sq q qn]
    have sqW := quaternion_unit_norm_sq w wn
    have w1 := (quaternion_unit_real_bounds w wn).2
    have qre := congrArg (fun x : ℍ[ℝ] => x.re) ww
    simp only [Quaternion.re_mul,Quaternion.normSq_def'] at qre sqW
    nlinarith only [qre,sqW,mul_nonneg w0 (sub_nonneg.mpr w1)]
  by_cases anti : q = -1
  · let w : ℍ[ℝ] := ⟨0,1,0,0⟩
    have wq : Quaternion.normSq w = 1 := by
      rw [Quaternion.normSq_def']
      change (0:ℝ)^2+1^2+0^2+0^2 = 1
      norm_num
    rw [Quaternion.normSq_eq_norm_mul_self] at wq
    have wn : ‖w‖ = 1 := by nlinarith only [wq,norm_nonneg w]
    refine ⟨w,wn,by simp [w],?_⟩
    rw [anti]
    let v : ℍ[ℝ,-1,-1] := ⟨0,1,0,0⟩
    have square : v*v = -1 := by
      unfold v
      rw [QuaternionAlgebra.mk_mul_mk]
      apply QuaternionAlgebra.ext <;> norm_num
    exact square
  · let z : ℍ[ℝ] := 1+q
    let r := ‖z‖
    have zne : z ≠ 0 := by
      intro h
      exact anti (eq_neg_of_add_eq_zero_right h)
    have r0 : 0 < r := norm_pos_iff.mpr zne
    let w : ℍ[ℝ] := r⁻¹ • z
    have wn : ‖w‖ = 1 := by
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr r0.le)]
      exact inv_mul_cancel₀ r0.ne'
    have zs : r^2 = 2+2*q.re := by
      have e := Quaternion.normSq_eq_norm_mul_self z
      rw [← pow_two] at e
      simp only [Quaternion.normSq_def',z,Quaternion.re_add,Quaternion.imI_add,
        Quaternion.imJ_add,Quaternion.imK_add,Quaternion.re_one,Quaternion.imI_one,Quaternion.imJ_one,
        Quaternion.imK_one,zero_add] at e
      rw [Quaternion.normSq_def'] at sqQ
      change r^2 = 2+2*q.re
      nlinarith only [e,sqQ]
    have inv : star q*q = 1 := by rw [Quaternion.star_mul_self,sqQ]; norm_num
    have center : ((2*q.re:ℝ):ℍ[ℝ]) = q+star q := by
      ext <;> simp <;> ring
    have w0 : 0 ≤ w.re := by
      simp only [w,z,Quaternion.re_smul,Quaternion.re_add,Quaternion.re_one,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr r0.le) (by linarith only [rbound.1])
    refine ⟨w,wn,w0,?_⟩
    have z2 : z*z = (r^2) • q := by
      rw [zs,← Quaternion.coe_mul_eq_smul,Quaternion.coe_add,center]
      dsimp [z]
      rw [show (1+q)*(1+q) = (2+(q+star q))*q+(1-star q*q) by noncomm_ring,
        inv,sub_self,add_zero]
      rw [show ((2:ℝ):ℍ[ℝ]) = (2:ℍ[ℝ]) from rfl]
    dsimp only [w]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,z2,smul_smul,← pow_two,
      ← mul_pow,inv_mul_cancel₀ r0.ne',one_pow,one_smul]

/-- At depth j, every SU(2) value is a product of 2^j equal steps
with squared chord at most 4/2^j. This is a uniform chain across
the whole Haar group, including the antipode. -/
private theorem wilson_dyadic_return_coverage_from (g : SUtwo.El) (j : ℕ) :
    ∃ h : SUtwo.El, h^((2:ℕ)^j) = g ∧ ((2:ℝ)^j)*(returnChord h 1)^2 ≤ (returnChord g 1)^2 := by
  induction j generalizing g with
  | zero =>
    exact ⟨g,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨s,ss,hs⟩ := wilson_half_step g
    obtain ⟨h,he,hb⟩ := ih s
    refine ⟨h,by rw [pow_succ,pow_mul,he,pow_two,ss],?_⟩
    calc
      _ = 2*((2:ℝ)^j*(returnChord h 1)^2) := by rw [pow_succ]; ring
      _ ≤ 2*(returnChord s 1)^2 := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ ≤ _ := hs

/-- At depth j, every unit quaternion is a product of 2^j equal
local steps whose squared chord is at most 4/2^j. -/
theorem wilson_dyadic_return_coverage (g : SUtwo.El) (j : ℕ) :
    ∃ h : SUtwo.El, h^((2:ℕ)^j) = g ∧ ((2:ℝ)^j)*(returnChord h 1)^2 ≤ 4 := by
  obtain ⟨h,he,cap⟩ := wilson_dyadic_return_coverage_from g j
  refine ⟨h,he,cap.trans ?_⟩
  have b : returnChord g 1 ≤ 2 := by
    unfold returnChord
    simpa only [lift_one,lift_norm,norm_one,one_add_one_eq_two] using
      norm_sub_le (lift g : ℍ[ℝ]) 1
  exact (pow_le_pow_left₀ (show 0 ≤ returnChord g 1 from norm_nonneg _) b 2).trans_eq (by norm_num)

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

private theorem centered_integral_square_difference {X : Type*}
    [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (fb : BM f) (zero : (∫ x,f x ∂μ) = 0) (t : ℝ) :
    (∫ x,(f x-t)^2 ∂μ) = (∫ x,(f x)^2 ∂μ)+t^2 := by
  let A := fun x => (f x)^2
  let B := fun x => (-2*t)*f x
  let C := fun _ : X => t^2
  have a : Integrable A μ := (bm_square fb).int
  have b : Integrable B μ := fb.int.const_mul _
  have c : Integrable C μ := integrable_const _
  have point (x : X) : (f x-t)^2 = (A x+B x)+C x := by dsimp [A,B,C]; ring
  have e1 : (∫ x,(A x+B x)+C x ∂μ) = (∫ x,A x+B x ∂μ)+(∫ x,C x ∂μ) :=
    integral_add (a.add b) c
  have e2 : (∫ x,A x+B x ∂μ) = (∫ x,A x ∂μ)+(∫ x,B x ∂μ) := integral_add a b
  have e3 : (∫ x,B x ∂μ) = 0 := by unfold B; rw [integral_const_mul,zero,mul_zero]
  have e4 : (∫ x,C x ∂μ) = t^2 := by unfold C; simp
  simp_rw [point]
  rw [e1,e2,e3,e4,add_zero]

set_option maxHeartbeats 600000 in
private theorem mean_return_energy_of_centered_read
    (f : SUtwo.El → ℝ) (fb : BM f) (zero : (∫ x,f x ∂SUtwo.probHaar) = 0) :
    (∫ u,wilsonReturnStepEnergy f u ∂SUtwo.probHaar) =
      2*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  let μ := SUtwo.probHaar
  let F (u x : SUtwo.El) := (f (x*u)-f x)^2
  have Fm : BM (fun p : SUtwo.El × SUtwo.El => F p.1 p.2) :=
    bm_square ((Replica.bm_comp fb (measurable_snd.mul measurable_fst)).sub
      (Replica.bm_comp fb measurable_snd))
  have read (x : SUtwo.El) : (∫ u,F u x ∂μ) = (∫ u,(f u)^2 ∂μ)+(f x)^2 := by
    let G := fun u => (f u-f x)^2
    have e := (measurePreserving_mul_left μ x).integral_comp
      (Homeomorph.mulLeft x).measurableEmbedding G
    exact e.trans (centered_integral_square_difference fb zero (f x))
  change (∫ u,(∫ x,F u x ∂μ) ∂μ) = _
  rw [integral_integral_swap (f := F) Fm.int]
  simp_rw [read]
  rw [integral_add (integrable_const _) (bm_square fb).int,integral_const,probReal_univ,one_smul,two_mul]

/-- Every Haar terminal direction is paid by a single covered chain.
The whole-group variance receives a polynomial fraction of its local
cap energy, uniformly over the Wilson link read. -/
theorem wilson_cap_coverage_fast_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (f : SUtwo.El → ℝ), BM f → (∫ x,f x ∂SUtwo.probHaar) = 0 →
        c*r^7*(∫ x,(f x)^2 ∂SUtwo.probHaar) ≤
          ∫ u in wilsonHaarCap r,wilsonReturnStepEnergy f u ∂SUtwo.probHaar := by
  obtain ⟨c,c0,cap⟩ := wilson_haar_cap_cubic_lower
  refine ⟨c/20000,by positivity,?_⟩
  intro r r0 r1 f fb zero
  let μ := SUtwo.probHaar
  let D := wilsonReturnStepEnergy f
  let Q := ∫ x in wilsonHaarCap r,D x ∂μ
  let B := wilsonHaarCap (r/2)
  let m := μ.real B
  let n := ⌈16/r^2⌉₊
  let k := Nat.clog 2 n
  let M := (2:ℕ)^k
  have r2 : 0 < r^2 := sq_pos_of_pos r0
  have r2le : r^2 ≤ 1 := by nlinarith only [r1,r0,mul_nonneg r0.le (sub_nonneg.mpr r1)]
  have n1 : 1 < n := by
    have h : (1:ℝ) < 16/r^2 := (lt_div_iff₀ r2).mpr (by nlinarith only [r2le])
    exact_mod_cast h.trans_le (Nat.le_ceil _)
  have size : 16/r^2 ≤ (M:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
  have upper : (M:ℝ) ≤ 34/r^2 := by
    have kc : 0 < k := by
      have e := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (x := n) (y := 0)
      exact e.mpr (by simpa only [pow_zero] using n1)
    have h : M < 2*n := by
      have b := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) n1
      change 2^(k-1) < n at b
      calc
        M = 2^(k-1)*2 := by unfold M; rw [← pow_succ]; congr; omega
        _ < 2*n := (Nat.mul_lt_mul_of_pos_right b (by decide : 0 < 2)).trans_eq (Nat.mul_comm _ _)
    have ncap : (n:ℝ) ≤ 16/r^2+1 := (Nat.ceil_lt_add_one (div_nonneg (by norm_num) r2.le)).le
    have a : (M:ℝ) ≤ 2*((n:ℝ)) := by exact_mod_cast h.le
    apply (le_div_iff₀ r2).mpr
    have h := mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_left ncap (by norm_num))) r2.le
    have norm : 2*(16/r^2+1)*r^2 = 32+2*r^2 := by field_simp [r0.ne']; ring
    rw [norm] at h
    linarith only [h,r2le]
  have mLower : c*(r/2)^3 ≤ m := cap _ (by positivity) (by linarith only [r1])
  have d0 (x) : 0 ≤ D x := integral_nonneg fun _ => sq_nonneg _
  have dB := wilson_return_step_energy_bm f fb
  have Q0 : 0 ≤ Q := setIntegral_nonneg (wilson_haar_cap_measurable _) fun x _ => d0 x
  have part (g : SUtwo.El) : m*D g ≤ 4*(M:ℝ)^2*Q := by
    obtain ⟨h,he,hs⟩ := wilson_dyadic_return_coverage g k
    have hs' : (M:ℝ)*(returnChord h 1)^2 ≤ 4 := by
      simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using hs
    have hs0 : 0 ≤ returnChord h 1 := norm_nonneg _
    have small : h ∈ wilsonHaarCap (r/2) := by
      change returnChord h 1 ≤ r/2
      have M0 : 0 < (M:ℝ) := by unfold M; positivity
      have h1 := (div_le_iff₀ r2).mp size
      by_contra! large
      have h2 := pow_lt_pow_left₀ large (by positivity : 0 ≤ r/2) (by decide : (2:ℕ) ≠ 0)
      have h3 := mul_lt_mul_of_pos_left h2 M0
      nlinarith only [h1,h3,hs']
    have cost := wilson_return_energy_le_ordered_steps f fb (fun i => h^i) M (by simp)
    simp only [pow_succ,inv_mul_cancel_left,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at cost
    rw [show h^M = g from he] at cost
    have step := wilson_local_step_paid_by_cap f fb r h small
    calc
      m*D g ≤ m*((M:ℝ)*((M:ℝ)*D h)) :=
        mul_le_mul_of_nonneg_left cost ENNReal.toReal_nonneg
      _ = (M:ℝ)^2*(m*D h) := by ring
      _ ≤ (M:ℝ)^2*(4*Q) := mul_le_mul_of_nonneg_left step (sq_nonneg _)
      _ = _ := by ring
  have integralBound := integral_mono (μ := μ) (dB.int.const_mul m)
    (integrable_const (4*(M:ℝ)^2*Q)) part
  rw [integral_const_mul,integral_const,probReal_univ,one_smul,
    mean_return_energy_of_centered_read f fb zero] at integralBound
  let V := ∫ x,(f x)^2 ∂μ
  have V0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have M2 : (M:ℝ)^2 ≤ (34/r^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) upper 2
  have left := mul_le_mul_of_nonneg_right mLower (show 0 ≤ 2*V by positivity)
  have right := mul_le_mul_of_nonneg_right M2 (show 0 ≤ 4*Q by positivity)
  have eq : (34/r^2)^2*(4*Q)*r^4 = 4624*Q := by field_simp [r0.ne']; ring
  have pay : c*(r/2)^3*(2*V) ≤ (34/r^2)^2*(4*Q) :=
    left.trans (integralBound.trans (le_of_eq (by ring) |>.trans right))
  have pay' := mul_le_mul_of_nonneg_right pay (show 0 ≤ r^4 by positivity)
  rw [eq] at pay'
  change (c/20000)*r^7*V ≤ Q
  nlinarith only [pay',Q0]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin Orient
open Bridge (S3)
open scoped BigOperators Quaternion ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem exists_wilson_staple_center (s : ℍ[ℝ]) :
    ∃ c : SUtwo.El, s = ‖s‖ • (lift c : ℍ[ℝ]) := by
  by_cases sn : s = 0
  · exact ⟨1,by simp [sn]⟩
  let q := ‖s‖⁻¹ • s
  have norm : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr sn)]
  let c := Bridge.Φ ⟨q,by rw [Metric.mem_sphere,dist_zero_right,norm]⟩
  have eq : (lift c : ℍ[ℝ]) = q := by simp [c,lift_Φ]
  refine ⟨c,?_⟩
  rw [eq]
  unfold q
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr sn),one_smul]

/-- Each actual interior Wilson draw, centered in its recorded
staple frame, gives an absolute density lower bound on the cap.
All six incident native plaquettes may contribute to the strength. -/
theorem wilson_native_middle_link_cap_lower
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B : SUtwo.El) :
    ∃ c : SUtwo.El, ∀ u ∈ wilsonHaarCap (1/(1+6*β)),
      Real.exp (-1) ≤ middleLinkFrameDensity β p q j e A B (c*u) := by
  let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
  let W := wilsonMiddleWindow X (q j) (q (nextHistoryRow j room))
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let s := middleLinkTransportedStaple β W l A B
  let κ := ‖s‖
  obtain ⟨c,hc⟩ := exists_wilson_staple_center s
  have k0 : 0 ≤ κ := norm_nonneg _
  have kb : κ ≤ 6*β := by
    have card : ((Orient.through l).card:ℝ) ≤ 6 := by
      exact_mod_cast Orient.wilson_through_card_six l
    unfold κ s middleLinkTransportedStaple
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ,norm_mul,norm_star,lift_norm,one_mul,mul_one]
    exact (mul_le_mul_of_nonneg_left ((Orient.sq_norm_le W l).trans card) hβ).trans_eq (mul_comm _ _)
  refine ⟨c,fun u hu => ?_⟩
  let Z := ∫ y : S3,Real.exp (inner ℝ (y : ℍ[ℝ]) s) ∂Sphere.σ
  have Z0 : 0 < Z := by
    unfold Z
    have ci : Continuous (fun y : S3 => Real.exp (inner ℝ (y : ℍ[ℝ]) s)) :=
      Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)
    have int := ci.integrable_of_hasCompactSupport (μ := Sphere.σ)
      (HasCompactSupport.of_compactSpace _)
    rw [integral_pos_iff_support_of_nonneg (fun _ => Real.exp_nonneg _) int,
      show Function.support (fun y : S3 => Real.exp (inner ℝ (y : ℍ[ℝ]) s)) = Set.univ from
        Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne')]
    exact ENNReal.toReal_pos_iff.mp Bridge.σ_univ_pos |>.1
  have Zcap : Z ≤ (Sphere.σ Set.univ).toReal*Real.exp κ := by
    have ci : Continuous (fun y : S3 => Real.exp (inner ℝ (y : ℍ[ℝ]) s)) :=
      Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)
    have int := ci.integrable_of_hasCompactSupport (μ := Sphere.σ)
      (HasCompactSupport.of_compactSpace _)
    have h := integral_mono int (integrable_const (Real.exp κ)) (fun y => by
      apply Real.exp_le_exp.mpr
      have h := abs_real_inner_le_norm (y : ℍ[ℝ]) s
      have yn : ‖(y:ℍ[ℝ])‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using y.2
      rw [yn,one_mul] at h
      exact (le_abs_self _).trans h)
    simpa only [Z,integral_const,Measure.real,smul_eq_mul] using h
  have innerEq : inner ℝ (lift (c*u) : ℍ[ℝ]) s = κ*(lift u : ℍ[ℝ]).re := by
    rw [hc,real_inner_smul_right,lift_mul,Quaternion.inner_def,re_conj _ _ (lift_norm c)]
  have exactLaw := wilson_middle_link_frame_density_eq hn hβ p q j room e A B (lift (c*u))
  have same : Bridge.Φ (lift (c*u)) = c*u := Φ_lift _
  change middleLinkFrameDensity β p q j e A B (Bridge.Φ (lift (c*u))) =
    (Sphere.σ Set.univ).toReal*(Real.exp (inner ℝ (lift (c*u) : ℍ[ℝ]) s)/Z) at exactLaw
  rw [same,innerEq] at exactLaw
  have radius : returnChord u 1 ≤ 1/(1+κ) :=
    (show returnChord u 1 ≤ 1/(1+6*β) from hu).trans
      (one_div_le_one_div_of_le (by positivity) (add_le_add_right kb 1))
  have square := pow_le_pow_left₀ (show 0 ≤ returnChord u 1 from norm_nonneg _) radius 2
  have check : returnChord u 1^2 = 2*SUtwo.price u := by
    simpa [returnChord,norm_sub_rev] using lift_chord_sq_eq_price u 1
  rw [check] at square
  have reciprocal : (1/(1+κ))^2 ≤ 1/(1+κ) := by
    have h : 1/(1+κ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+κ)).mpr (by linarith)
    have o : 0 ≤ 1/(1+κ) := by positivity
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left h o
  have pcap : κ*SUtwo.price u ≤ 1 := by
    have m := mul_le_mul_of_nonneg_left (square.trans reciprocal) k0
    have t : κ*(1/(1+κ)) ≤ 1 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ (by positivity : 0 < 1+κ)).mpr (by linarith)
    linarith only [m,t]
  have price : SUtwo.price u = 1-(lift u : ℍ[ℝ]).re := by simpa only [Φ_lift] using Bridge.price_Φ (lift u)
  have ex : Real.exp (-1)*Real.exp κ ≤ Real.exp (κ*(lift u : ℍ[ℝ]).re) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [price] at pcap
    linarith only [pcap]
  rw [exactLaw,← mul_div_assoc]
  apply (le_div_iff₀ Z0).mpr
  refine (mul_le_mul_of_nonneg_left Zcap (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ex ENNReal.toReal_nonneg

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal Topology

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Native centered staple draws pay a common polynomial fraction
of the variance of the entire centered endpoint read. This cost
uses the original Wilson conditional for each actual pivot. -/
theorem wilson_native_staple_fast_payment :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
      (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
      (room : j.val+1 < N) (e : Tile a n) (A B : SUtwo.El),
      ∃ c : SUtwo.El, ∀ (f : SUtwo.El → ℝ), BM f →
        (∫ x,f x ∂SUtwo.probHaar) = 0 →
        (δ*(1/(1+6*β))^7)*(∫ x,(f x)^2 ∂SUtwo.probHaar) ≤
          ∫ u,middleLinkFrameDensity β p q j e A B (c*u)*wilsonReturnStepEnergy f u ∂SUtwo.probHaar := by
  obtain ⟨δ,d0,coverage⟩ := wilson_cap_coverage_fast_floor
  refine ⟨Real.exp (-1)*δ,by positivity,?_⟩
  intro hn β hβ p q j room e A B
  obtain ⟨c,localCap⟩ := wilson_native_middle_link_cap_lower hn hβ p q j room e A B
  refine ⟨c,fun f fb zero => ?_⟩
  let μ := SUtwo.probHaar
  let r := 1/(1+6*β)
  let w := middleLinkFrameWeight β p q j e A B
  let Z := ∫ u,w u ∂μ
  let D := wilsonReturnStepEnergy f
  let g := fun u => middleLinkFrameDensity β p q j e A B (c*u)
  have r0 : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+6*β)).mpr (by linarith)
  have wB := middle_link_frame_weight_bm hβ p q j e A B
  have Z0 : 0 ≤ Z := integral_nonneg fun u => (middle_link_frame_weight_pos hβ p q j e A B u).le
  have wNormalized : BM (fun u => w u/Z) := by
    simpa only [div_eq_mul_inv] using wB.mul (BM.const Z⁻¹)
  have gB : BM g := Replica.bm_comp wNormalized (measurable_const.mul measurable_id)
  have g0 (u : SUtwo.El) : 0 ≤ g u :=
    div_nonneg (middle_link_frame_weight_pos hβ p q j e A B _).le Z0
  have d0 (u : SUtwo.El) : 0 ≤ D u := integral_nonneg fun _ => sq_nonneg _
  have DB := wilson_return_step_energy_bm f fb
  have step : (∫ u in wilsonHaarCap r, Real.exp (-1)*D u ∂μ) ≤ ∫ u,g u*D u ∂μ := by
    have int := (gB.mul DB).int (μ := μ)
    exact (setIntegral_mono_on ((DB.int (μ := μ)).const_mul _).integrableOn
      int.integrableOn (wilson_haar_cap_measurable r)
      (fun u hu => mul_le_mul_of_nonneg_right (localCap u hu) (d0 u))).trans
      (setIntegral_le_integral int (Eventually.of_forall fun u => mul_nonneg (g0 u) (d0 u)))
  rw [integral_const_mul] at step
  have high := mul_le_mul_of_nonneg_left (coverage r r0 r1 f fb zero) (Real.exp_nonneg (-1))
  simpa only [mul_assoc,r,g,D,μ] using high.trans step

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators

noncomputable section

variable {X : Type*} {N : ℕ}

/-- An edit at a recorded time replaces only its chosen row. -/
def returnTimeEdit (D : Finset (Fin (N+1))) (u v : Fin (N+1) → X) : Fin (N+1) → X :=
  fun j => if j ∈ D then v j else u j

private def returnPathDensity (K : X → X → ℝ) (u : Fin (N+1) → X) : ℝ :=
  ∏ j : Fin N,K (u j.castSucc) (u j.succ)

private theorem return_path_density_pos (K : X → X → ℝ) (kpos : ∀ x y, 0 < K x y)
    (u : Fin (N+1) → X) : 0 < returnPathDensity K u :=
  Finset.prod_pos fun j _ => kpos (u j.castSucc) (u j.succ)

private theorem return_path_disjoint_staples
    (K : X → X → ℝ) (u v : Fin (N+1) → X) (D E : Finset (Fin (N+1)))
    (apart : ∀ j : Fin N, ¬ ((j.castSucc ∈ D ∨ j.succ ∈ D) ∧ (j.castSucc ∈ E ∨ j.succ ∈ E))) :
    returnPathDensity K (returnTimeEdit (D∪E) u v)*returnPathDensity K u =
      returnPathDensity K (returnTimeEdit D u v)*returnPathDensity K (returnTimeEdit E u v) := by
  unfold returnPathDensity
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j.castSucc ∈ D ∨ j.succ ∈ D
  · have miss₁ : j.castSucc ∉ E := fun e => apart j ⟨h,Or.inl e⟩
    have miss₂ : j.succ ∉ E := fun e => apart j ⟨h,Or.inr e⟩
    simp only [returnTimeEdit,Finset.mem_union,miss₁,miss₂,or_false,if_false]
  · have miss₁ : j.castSucc ∉ D := fun e => h (Or.inl e)
    have miss₂ : j.succ ∉ D := fun e => h (Or.inr e)
    simp only [returnTimeEdit,Finset.mem_union,miss₁,miss₂,false_or,if_false,mul_comm]

/-- Spaced physical pivots have no common temporal transition.
Their entire likelihood ratio is the product of the actual
one-pivot ratios, conditioned on all the other recorded rows. -/
theorem return_path_spaced_likelihood_factorization
    (K : X → X → ℝ) (kpos : ∀ x y, 0 < K x y)
    (u v : Fin (N+1) → X) (P : Finset (Fin (N+1)))
    (space : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x.val+1 < y.val ∨ y.val+1 < x.val) :
    returnPathDensity K (returnTimeEdit P u v) / returnPathDensity K u =
      ∏ j ∈ P,returnPathDensity K (returnTimeEdit {j} u v) / returnPathDensity K u := by
  classical
  have base := (return_path_density_pos K kpos u).ne'
  induction P using Finset.induction_on with
  | empty =>
    have same : returnTimeEdit (∅ : Finset (Fin (N+1))) u v = u := by
      funext i
      exact if_neg (Finset.notMem_empty i)
    rw [same,div_self base,Finset.prod_empty]
  | insert j P hj ih =>
    have sub : P ⊆ insert j P := Finset.subset_insert _ _
    have smaller (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) :=
      space x (sub hx) y (sub hy) ne
    have one : P ∪ ({j} : Finset (Fin (N+1))) = insert j P := by
      rw [Finset.union_comm,Finset.singleton_union]
    have apart (k : Fin N) :
        ¬ ((k.castSucc ∈ P ∨ k.succ ∈ P) ∧
          (k.castSucc ∈ ({j} : Finset (Fin (N+1))) ∨ k.succ ∈ ({j} : Finset (Fin (N+1))))) := by
      rintro ⟨h,l⟩
      rw [Finset.mem_singleton,Finset.mem_singleton] at l
      have ne (x : Fin (N+1)) (hx : x ∈ P) : x ≠ j := fun e => hj (e ▸ hx)
      have h' (x : Fin (N+1)) (hx : x ∈ P) := space x (sub hx) j (Finset.mem_insert_self _ _) (ne x hx)
      rcases h with hp|hp <;> rcases l with eq|eq
      · exact ne _ hp eq
      · have outer := h' _ hp
        rw [← eq] at outer
        simp only [Fin.val_castSucc,Fin.val_succ] at outer
        omega
      · have outer := h' _ hp
        rw [← eq] at outer
        simp only [Fin.val_castSucc,Fin.val_succ] at outer
        omega
      · exact ne _ hp eq
    have both := return_path_disjoint_staples K u v P {j} apart
    rw [one] at both
    rw [Finset.prod_insert hj,← ih smaller]
    field_simp [base]
    linear_combination both

variable {a : Axis} {n : Side}

/-- Spacing the actual Wilson history addresses factorizes the
native likelihood. The transition factors and the terminal ground
state factors remain those of the original Wilson law. -/
theorem wilson_spaced_rows_offered_likelihood
    {β : ℝ} (hβ : 0 ≤ β) (p : Leaf SUtwo a n)
    (q v : Fin N → Leaf SUtwo a n) (P : Finset (Fin N))
    (space : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x.val+1 < y.val ∨ y.val+1 < x.val) :
    let update (D : Finset (Fin N)) (i : Fin N) := if i ∈ D then v i else q i
    let dens := wilsonHistoryDensity (temporalRow β) p
    dens (update P)/dens q = ∏ j ∈ P,dens (update {j})/dens q := by
  intro update dens
  classical
  let u := Fin.cons (α := fun _ => Leaf SUtwo a n) p q
  let z := Fin.cons (α := fun _ => Leaf SUtwo a n) p v
  let new (D : Finset (Fin N)) := D.image Fin.succ
  have rows (D : Finset (Fin N)) :
      returnTimeEdit (new D) u z = Fin.cons (α := fun _ => Leaf SUtwo a n) p (update D) := by
    funext j
    induction j using Fin.cases with
    | zero =>
      have out : (0 : Fin (N+1)) ∉ new D := by
        intro h
        obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
        exact Fin.succ_ne_zero i eq
      simp [returnTimeEdit,out,u]
    | succ j =>
      have on : j.succ ∈ new D ↔ j ∈ D := by
        constructor
        · intro h
          obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
          exact (Fin.succ_inj.mp eq) ▸ hi
        · intro h
          exact Finset.mem_image_of_mem _ h
      by_cases h : j ∈ D
      · simp [returnTimeEdit,on,h,u,z,update]
      · simp [returnTimeEdit,on,h,u,z,update]
  have order (x : Fin (N+1)) (hx : x ∈ new P)
      (y : Fin (N+1)) (hy : y ∈ new P) (ne : x ≠ y) : x.val+1 < y.val ∨ y.val+1 < x.val := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have ith := space i hi j hj (fun e => ne (congrArg Fin.succ e))
    simp only [Fin.val_succ]
    omega
  have positive (x y : Leaf SUtwo a n) : 0 < temporalRow β x y := by
    rw [temporal_row_ground_density]
    have kk := temporal_kernel_bounds (a := a) (n := n) hβ
    have G := temporal_kernel_ground (a := a) (n := n) hβ
    unfold rowDensity
    rw [G.eigen]
    exact div_pos (mul_pos (kk.pos.trans_le (kk.low x y)) (G.weight.pos y))
      (mul_pos G.lam_pos (G.weight.pos x))
  have law := return_path_spaced_likelihood_factorization (temporalRow β) positive u z (new P) order
  have density (D : Finset (Fin N)) : returnPathDensity (temporalRow β) (returnTimeEdit (new D) u z) =
      dens (update D) := by rw [rows]; rfl
  rw [density] at law
  have inject : Function.Injective (@Fin.succ N) := fun _ _ e => Fin.succ_inj.mp e
  unfold new at law
  rw [Finset.prod_image inject.injOn] at law
  have base : returnPathDensity (temporalRow β) u = dens q := rfl
  rw [base] at law
  rw [law]
  apply Finset.prod_congr rfl
  intro j _
  rw [show ({j.succ} : Finset (Fin (N+1))) = new {j} by simp [new],density]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Free draws on recorded times separated by an intervening step
have the product of their exact one-link Wilson densities when
conditioned on the remaining history. -/
theorem wilson_spaced_native_fibre_is_product
    {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (e : P → Tile a n)
    (space : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) :
    let update (draw : P → SUtwo.El) (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (e ⟨j,h⟩) (draw ⟨j,h⟩) else q j
    let dens (draw : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (update draw)
    let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
    ∀ draw : P → SUtwo.El, dens draw / (∫ d,dens d ∂μ) =
      ∏ j : P,middleLinkFrameDensity β p q j.val (e j) 1 1 (draw j) := by
  classical
  intro update dens μ draw
  let w (j : P) := middleLinkFrameWeight β p q j.val (e j) 1 1
  let base := wilsonHistoryDensity (temporalRow β) p q
  have basePos : 0 < base := by
    unfold base wilsonHistoryDensity
    apply Finset.prod_pos
    intro i _
    rw [temporal_row_ground_density]
    let K := temporal_kernel_bounds (a := a) (n := n) hβ
    let G := temporal_kernel_ground (a := a) (n := n) hβ
    exact div_pos (mul_pos (K.pos.trans_le (K.low _ _)) (G.weight.pos _)) (K.op_pos G.weight _)
  let coeff := base/(∏ _j : P,base)
  have coeffPos : 0 < coeff :=
    div_pos basePos (Finset.prod_pos fun _ _ => basePos)
  have point (d : P → SUtwo.El) : dens d = coeff*(∏ j : P,w j (d j)) := by
    have raw := wilson_spaced_rows_offered_likelihood hβ p q (update d) P space
    have merge : (fun j => if j ∈ P then update d j else q j) = update d := by
      funext j
      by_cases h : j ∈ P <;> simp [update,h]
    dsimp only at raw
    rw [merge] at raw
    change dens d/base = _ at raw
    have each (j : P) :
        (fun i => if i ∈ ({j.val} : Finset (Fin N)) then update d i else q i) =
          Function.update q j.val (Function.update (q j.val) (e j) (d j)) := by
      funext i
      by_cases eq : i = j.val
      · subst i
        simp [update,j.property]
      · simp [eq]
    have pow : (∏ j ∈ P, wilsonHistoryDensity (temporalRow β) p
        (fun i => if i ∈ ({j} : Finset (Fin N)) then update d i else q i) / base) =
        ∏ j : P,w j (d j)/base := by
      rw [← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro j _
      rw [each j]
      simp only [w,middleLinkFrameWeight,inv_one,one_mul,mul_one]
    rw [pow,Finset.prod_div_distrib] at raw
    unfold coeff
    exact (div_eq_iff basePos.ne').mp raw |>.trans (by ring)
  have mass : (∫ d,dens d ∂μ) = coeff*(∏ j : P,∫ z,w j z ∂SUtwo.probHaar) := by
    simp_rw [point]
    rw [integral_const_mul,integral_fintype_prod_eq_prod]
  rw [point,mass,mul_div_mul_left _ _ coeffPos.ne',← Finset.prod_div_distrib]
  rfl

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Topology

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The fast clock dominates the thermal scale even when each date
reads a different surviving endpoint signal. A positive variance
at every covered date forces arbitrarily large total native
Dirichlet payment over one Perron block. -/
theorem wilson_covered_fast_return_payment
    {lambda B b η T : ℝ} (expands : 1 < lambda)
    (B0 : 0 < B) (b0 : 0 < b) (η0 : 0 < η) (T0 : 0 < T) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ {β : ℝ}, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ (hn : 3 ≤ n.val) (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
        (P : Finset (Fin N)), b*lambda^m ≤ (P.card:ℝ) →
      ∀ (room : ∀ j : P, j.val.val+1 < N) (e : P → Tile a n)
        (f : P → SUtwo.El → ℝ), (∀ j, BM (f j)) →
        (∀ j, (∫ x,f j x ∂SUtwo.probHaar) = 0) →
        (∀ j, η ≤ ∫ x,(f j x)^2 ∂SUtwo.probHaar) →
        ∃ c : P → SUtwo.El, T ≤ ∑ j : P,
          ∫ u,middleLinkFrameDensity β p q j.val (e j) 1 1 (c j*u)*
            wilsonReturnStepEnergy (f j) u ∂SUtwo.probHaar := by
  classical
  obtain ⟨δ,δ0,slot⟩ := wilson_native_staple_fast_payment
  let C := (1+6*B)^7
  have C0 : 0 < C := by unfold C; positivity
  let ε := b*δ*η/(T*C)
  have ε0 : 0 < ε := by unfold ε; positivity
  have tends : Tendsto (fun m : ℕ => ((m:ℝ)+1)^7/lambda^m) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 7 expands).comp
      (tendsto_add_atTop_nat 1)).const_mul lambda
    convert h using 1
    · funext m
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp [(pow_pos (zero_lt_one.trans expands) m).ne',(zero_lt_one.trans expands).ne']
    · simp
  obtain ⟨depth,small⟩ := Filter.eventually_atTop.1 (tends.eventually (gt_mem_nhds ε0))
  refine ⟨depth,?_⟩
  intro m hm β hβ upper hn p q P many room e f fb zero signal
  choose c pay using fun j : P => slot hn hβ p q j.val (room j) (e j) 1 1
  refine ⟨c,?_⟩
  have den : 0 < (1+6*β)^7 := by positivity
  have sz : (1+6*β)^7 ≤ C*((m:ℝ)+1)^7 := by
    unfold C
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [upper,Nat.cast_nonneg (α := ℝ) m]
  have growth := (div_lt_iff₀ (pow_pos (zero_lt_one.trans expands) m)).mp (small m hm)
  have grow' := mul_lt_mul_of_pos_left growth (mul_pos T0 C0)
  have repay : T*C*(ε*lambda^m) = b*δ*η*lambda^m := by
    unfold ε
    field_simp [(mul_pos T0 C0).ne']
  rw [repay] at grow'
  have enough : T ≤ (P.card:ℝ)*(δ*(1/(1+6*β))^7)*η := by
    have cap : T*(1+6*β)^7 ≤ (P.card:ℝ)*δ*η := by
      calc
        _ ≤ T*(C*((m:ℝ)+1)^7) := mul_le_mul_of_nonneg_left sz T0.le
        _ ≤ b*δ*η*lambda^m := by linarith only [grow']
        _ = (b*lambda^m)*(δ*η) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right many (mul_nonneg δ0.le η0.le)).trans_eq (by ring)
    rw [div_pow,one_pow,show (P.card:ℝ)*(δ*(1/(1+6*β)^7))*η =
      (P.card:ℝ)*δ*η/(1+6*β)^7 by ring]
    exact (le_div_iff₀ den).mpr cap
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset P)) (fun j _ =>
    (mul_le_mul_of_nonneg_left (signal j) (by positivity : 0 ≤ δ*(1/(1+6*β))^7)).trans
      (pay j (f j) (fb j) (zero j)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sum
  exact enough.trans ((le_of_eq (by ring)).trans sum)

end
end Foundations.Substitutions.WilsonTick

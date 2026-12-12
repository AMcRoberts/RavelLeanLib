import Foundations.Substitutions.WilsonTick.FieldContinuumReturnCoverage

/-! Local Wilson draws contract exact ordered readouts on the Perron clock. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

private theorem bm_square {X : Type*} [MeasurableSpace X] [Nonempty X] {f : X → ℝ}
    (b : BM f) : BM (fun x => (f x)^2) := by
  simpa only [pow_two] using b.mul b

private theorem capChordsUnderMultiplication (x y : SUtwo.El) :
    returnChord (x*y) 1 ≤ returnChord x 1+returnChord y 1 := by
  have h := returnChord_triangle (x*y) x 1
  rw [show returnChord (x*y) x = returnChord y 1 from
      by simpa only [mul_one] using returnChord_left x y 1] at h
  exact h.trans_eq (add_comm ..)

/-- One conditional Wilson draw acts on the complete endpoint read
by right multiplication. -/
def wilsonReturnRefresh (p f : SUtwo.El → ℝ) (x : SUtwo.El) : ℝ :=
  ∫ u,p u*f (x*u) ∂SUtwo.probHaar

private theorem wilson_return_refresh_bm (p f : SUtwo.El → ℝ) (pb : BM p) (fb : BM f) :
    BM (wilsonReturnRefresh p f) := by
  obtain ⟨C0,hC⟩ := pb.2
  obtain ⟨B,hB⟩ := fb.2
  have hm : Measurable (fun q : SUtwo.El × SUtwo.El => p q.2*f (q.1*q.2)) :=
    (pb.1.comp measurable_snd).mul (fb.1.comp (measurable_fst.mul measurable_snd))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,C0*B,fun x => ?_⟩
  have h : |∫ u,p u*f (x*u) ∂SUtwo.probHaar| ≤
      ∫ u,|p u*f (x*u)| ∂SUtwo.probHaar := abs_integral_le_integral_abs
  have cmp (u) : |p u*f (x*u)| ≤ C0*B := by
    rw [abs_mul]
    exact mul_le_mul (hC u) (hB (x*u)) (abs_nonneg _) ((abs_nonneg _).trans (hC u))
  have read : BM (fun u : SUtwo.El => f (x*u)) :=
    Replica.bm_comp fb (measurable_const.mul measurable_id)
  have int := (pb.mul read).int (μ := SUtwo.probHaar)
  exact h.trans ((integral_mono int.abs (integrable_const _) cmp).trans_eq
    (by simp only [integral_const,probReal_univ,one_smul]))

/-- Exact two-draw variance in a product reference. The calculation
is made before specializing to the Wilson link group. -/
private theorem product_draw_variance {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (p f : X → ℝ)
    (pb : BM p) (fb : BM f) (mass : (∫ x,p x ∂μ) = 1) :
    (∫ z : X × X,(p z.1*p z.2)*(f z.1-f z.2)^2 ∂μ.prod μ) =
      2*((∫ x,p x*(f x)^2 ∂μ)-(∫ x,p x*f x ∂μ)^2) := by
  let a (z : X × X) := (p z.1*(f z.1)^2)*p z.2
  let b (z : X × X) := p z.1*(p z.2*(f z.2)^2)
  let c (z : X × X) := (p z.1*f z.1)*(p z.2*f z.2)
  have aI : Integrable a (μ.prod μ) :=
    ((Replica.bm_comp (pb.mul (bm_square fb)) measurable_fst).mul
      (Replica.bm_comp pb measurable_snd)).int
  have bI : Integrable b (μ.prod μ) :=
    ((Replica.bm_comp pb measurable_fst).mul
      (Replica.bm_comp (pb.mul (bm_square fb)) measurable_snd)).int
  have cI : Integrable c (μ.prod μ) :=
    ((Replica.bm_comp (pb.mul fb) measurable_fst).mul
      (Replica.bm_comp (pb.mul fb) measurable_snd)).int
  have eq (z : X × X) : (p z.1*p z.2)*(f z.1-f z.2)^2 = a z+b z-2*c z := by
    unfold a b c
    ring
  simp_rw [eq]
  have split : (∫ z,a z+b z-2*c z ∂μ.prod μ) =
      ((∫ z,a z ∂μ.prod μ)+(∫ z,b z ∂μ.prod μ)) - 2*(∫ z,c z ∂μ.prod μ) := by
    rw [integral_sub (f := fun z => a z+b z) (g := fun z => 2*c z) (aI.add bI) (cI.const_mul 2),
      integral_add aI bI,integral_const_mul]
  rw [split]
  have ea : (∫ z,a z ∂μ.prod μ) = (∫ x,p x*(f x)^2 ∂μ)*(∫ x,p x ∂μ) :=
    integral_prod_mul (μ := μ) (ν := μ) (fun x => p x*(f x)^2) p
  have eb : (∫ z,b z ∂μ.prod μ) = (∫ x,p x ∂μ)*(∫ x,p x*(f x)^2 ∂μ) :=
    integral_prod_mul (μ := μ) (ν := μ) p (fun x => p x*(f x)^2)
  have ec : (∫ z,c z ∂μ.prod μ) = (∫ x,p x*f x ∂μ)*(∫ x,p x*f x ∂μ) :=
    integral_prod_mul (μ := μ) (ν := μ) (fun x => p x*f x) (fun x => p x*f x)
  rw [ea,eb,ec,mass,one_mul,mul_one]
  ring

set_option maxHeartbeats 900000 in
private theorem wilson_return_refresh_square_loss
    (p f : SUtwo.El → ℝ) (pb : BM p) (fb : BM f)
    (mass : (∫ x,p x ∂SUtwo.probHaar) = 1) :
    2*((∫ x,(f x)^2 ∂SUtwo.probHaar)-
        (∫ x,(wilsonReturnRefresh p f x)^2 ∂SUtwo.probHaar)) =
      ∫ v,p v*(∫ u,p u*wilsonReturnStepEnergy f (v⁻¹*u) ∂SUtwo.probHaar) ∂SUtwo.probHaar := by
  let μ := SUtwo.probHaar
  let R := wilsonReturnRefresh p f
  let D := wilsonReturnStepEnergy f
  let F (x : SUtwo.El) (q : SUtwo.El × SUtwo.El) :=
    (p q.1*p q.2)*(f (x*q.1)-f (x*q.2))^2
  let P (x : SUtwo.El) := ∫ u,p u*(f (x*u))^2 ∂μ
  have fb1 (x : SUtwo.El) : BM (fun u => f (x*u)) :=
    Replica.bm_comp fb (measurable_const.mul measurable_id)
  have pb1 : BM P := wilson_return_refresh_bm p (fun u => (f u)^2) pb (bm_square fb)
  have rb : BM R := wilson_return_refresh_bm p f pb fb
  have fP : BM (fun q : SUtwo.El × SUtwo.El => p q.2*(f (q.1*q.2))^2) :=
    (Replica.bm_comp pb measurable_snd).mul
      (bm_square (Replica.bm_comp fb (measurable_fst.mul measurable_snd)))
  have fb3 : BM (fun w : SUtwo.El × (SUtwo.El × SUtwo.El) => F w.1 w.2) := by
    have p1 := Replica.bm_comp pb (measurable_fst.comp measurable_snd :
      Measurable (fun w : SUtwo.El × (SUtwo.El × SUtwo.El) => w.2.1))
    have p2 := Replica.bm_comp pb (measurable_snd.comp measurable_snd :
      Measurable (fun w : SUtwo.El × (SUtwo.El × SUtwo.El) => w.2.2))
    have r1 := Replica.bm_comp fb (measurable_fst.mul measurable_snd.fst :
      Measurable (fun w : SUtwo.El × (SUtwo.El × SUtwo.El) => w.1*w.2.1))
    have r2 := Replica.bm_comp fb (measurable_fst.mul measurable_snd.snd :
      Measurable (fun w : SUtwo.El × (SUtwo.El × SUtwo.El) => w.1*w.2.2))
    exact (p1.mul p2).mul (bm_square (r1.sub r2))
  have meanP : (∫ x,P x ∂μ) = ∫ u,(f u)^2 ∂μ := by
    change (∫ x,(∫ u,p u*(f (x*u))^2 ∂μ) ∂μ) = _
    rw [integral_integral_swap (f := fun x u => p u*(f (x*u))^2) fP.int]
    have integralStep (u : SUtwo.El) : (∫ x,p u*(f (x*u))^2 ∂μ) = p u*(∫ x,(f x)^2 ∂μ) := by
      rw [integral_const_mul]
      exact congrArg (p u*·) ((measurePreserving_mul_right μ u).integral_comp
        (Homeomorph.mulRight u).measurableEmbedding (fun x => (f x)^2))
    simp_rw [integralStep]
    rw [integral_mul_const,mass,one_mul]
  have pairInt (x : SUtwo.El) : (∫ q,F x q ∂μ.prod μ) = 2*(P x-(R x)^2) :=
    product_draw_variance μ p (fun u => f (x*u)) pb (fb1 x) mass
  have exactPair (q : SUtwo.El × SUtwo.El) : (∫ x,F x q ∂μ) = (p q.1*p q.2)*D (q.1⁻¹*q.2) := by
    unfold F
    rw [integral_const_mul]
    apply congrArg ((p q.1*p q.2)*·)
    let g := q.1⁻¹*q.2
    let Z := fun x => (f (x*g)-f x)^2
    have move (x : SUtwo.El) : (f (x*q.1)-f (x*q.2))^2 = Z (x*q.1) := by
      unfold Z
      rw [show (x*q.1)*g = x*q.2 by unfold g; group]
      ring
    simp_rw [move]
    exact (measurePreserving_mul_right μ q.1).integral_comp
      (Homeomorph.mulRight q.1).measurableEmbedding Z
  have order := integral_integral_swap (f := F) fb3.int (μ := μ) (ν := μ.prod μ)
  simp_rw [pairInt,exactPair] at order
  have ip : (∫ x,P x-(R x)^2 ∂μ) = (∫ x,P x ∂μ)-(∫ x,(R x)^2 ∂μ) :=
    integral_sub pb1.int (bm_square rb).int
  rw [integral_const_mul,ip,meanP] at order
  have pairB : BM (fun q : SUtwo.El × SUtwo.El => p q.1*p q.2*D (q.1⁻¹*q.2)) :=
    ((Replica.bm_comp pb measurable_fst).mul (Replica.bm_comp pb measurable_snd)).mul
      (Replica.bm_comp (wilson_return_step_energy_bm f fb) (measurable_fst.inv.mul measurable_snd))
  change 2*((∫ x,(f x)^2 ∂μ)-(∫ x,(R x)^2 ∂μ)) =
    ∫ v,p v*(∫ u,p u*D (v⁻¹*u) ∂μ) ∂μ
  rw [order,integral_prod _ pairB.int]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change (∫ u,p v*p u*D (v⁻¹*u) ∂μ) = p v*∫ u,p u*D (v⁻¹*u) ∂μ
  simp only [mul_assoc,integral_const_mul]

/-- The full endpoint read loses variance at a polynomial rate when
each local draw has genuine Wilson cap mass. The pair of draws is
compared on their common Haar section before using the group cover. -/
theorem wilson_return_refresh_cap_contraction :
    ∃ c : ℝ, 0 < c ∧ ∀ (p f : SUtwo.El → ℝ), BM p → BM f →
      (∀ u, 0 ≤ p u) → (∫ u,p u ∂SUtwo.probHaar) = 1 →
      (∫ x,f x ∂SUtwo.probHaar) = 0 →
      ∀ r d : ℝ, 0 < r → r ≤ 1 → 0 ≤ d → (∀ u ∈ wilsonHaarCap r,d ≤ p u) →
      (∫ x,(wilsonReturnRefresh p f x)^2 ∂SUtwo.probHaar) ≤
        (1-c*d^2*r^10)*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  obtain ⟨c₁,c₁0,cap₁⟩ := wilson_haar_cap_cubic_lower
  obtain ⟨c₂,c₂0,cap₂⟩ := wilson_cap_coverage_fast_floor
  refine ⟨c₁*c₂/2048,by positivity,?_⟩
  intro p f pb fb p0 pm zero r d r0 r1 d0 capP
  let μ := SUtwo.probHaar
  let C := wilsonHaarCap (r/2)
  let D := wilsonReturnStepEnergy f
  let V := ∫ x,(f x)^2 ∂μ
  let Q := ∫ g in C,D g ∂μ
  have bm := wilson_return_step_energy_bm f fb
  have e0 (g : SUtwo.El) : 0 ≤ D g := integral_nonneg fun _ => sq_nonneg _
  have Cmeas := wilson_haar_cap_measurable (r/2)
  have room (x y : SUtwo.El) (hx : x ∈ C) (hy : y ∈ C) : x*y ∈ wilsonHaarCap r := by
    change returnChord (x*y) 1 ≤ r
    exact (capChordsUnderMultiplication x y).trans
      ((add_le_add (show returnChord x 1 ≤ r/2 from hx) hy).trans_eq (by ring))
  have each (v : SUtwo.El) (hv : v ∈ C) : d*Q ≤ ∫ u,p u*D (v⁻¹*u) ∂μ := by
    let F := fun u => p u*D (v⁻¹*u)
    have Fint : Integrable F μ := (pb.mul (Replica.bm_comp bm (measurable_const.mul measurable_id))).int
    have move := (measurePreserving_mul_left μ v).integral_comp
      (Homeomorph.mulLeft v).measurableEmbedding F
    change (∫ w,F (v*w) ∂μ) = ∫ u,F u ∂μ at move
    have eq (w : SUtwo.El) : F (v*w) = p (v*w)*D w := by simp [F]
    rw [← move]
    simp_rw [eq]
    have int := ((Replica.bm_comp pb (measurable_const.mul measurable_id :
      Measurable (fun w : SUtwo.El => v*w))).mul bm).int (μ := μ)
    have step : ∫ w in C,d*D w ∂μ ≤ ∫ w in C,p (v*w)*D w ∂μ :=
      setIntegral_mono_on (bm.int.const_mul d).integrableOn int.integrableOn Cmeas
        (fun w hw => mul_le_mul_of_nonneg_right (capP _ (room v w hv hw)) (e0 w))
    rw [integral_const_mul] at step
    exact step.trans (setIntegral_le_integral int (Eventually.of_forall fun w => mul_nonneg (p0 _) (e0 w)))
  let M (v : SUtwo.El) := ∫ u,p u*D (v⁻¹*u) ∂μ
  have Mb : BM M := by
    obtain ⟨B,hB⟩ := bm.2
    have mm : Measurable (fun q : SUtwo.El × SUtwo.El => p q.2*D (q.1⁻¹*q.2)) :=
      (pb.1.comp measurable_snd).mul (bm.1.comp (measurable_fst.inv.mul measurable_snd))
    refine ⟨mm.stronglyMeasurable.integral_prod_right'.measurable, B, fun v => ?_⟩
    have z : 0 ≤ M v := integral_nonneg fun u => mul_nonneg (p0 u) (e0 _)
    rw [abs_of_nonneg z]
    have b (u : SUtwo.El) : p u*D (v⁻¹*u) ≤ p u*B :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _)) (p0 u)
    have compare := integral_mono (μ := μ)
      ((pb.mul (Replica.bm_comp bm (measurable_const.mul measurable_id))).int)
      (pb.int.mul_const B) b
    rwa [integral_mul_const,pm,one_mul] at compare
  have q0 : 0 ≤ Q := setIntegral_nonneg Cmeas fun g _ => e0 g
  have pair : μ.real C*(d^2*Q) ≤ ∫ v,p v*M v ∂μ := by
    have m0 (v : SUtwo.El) : 0 ≤ M v := integral_nonneg fun u => mul_nonneg (p0 u) (e0 _)
    have point (v : SUtwo.El) (hv : v ∈ C) : d^2*Q ≤ p v*M v := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul (capP v ((show C ⊆ wilsonHaarCap r by
        intro u hu
        have h : returnChord u 1 ≤ r/2 := hu
        exact h.trans (by linarith only [r0])) hv))
        (each v hv) (mul_nonneg d0 q0) (p0 v)
    have ii : Integrable (fun v : SUtwo.El => p v*M v) μ := (pb.mul Mb).int
    have m := setIntegral_mono_on (μ := μ) (integrable_const (d^2*Q)).integrableOn
      ii.integrableOn Cmeas point
    rw [setIntegral_const,smul_eq_mul] at m
    exact m.trans (setIntegral_le_integral ii
      (Eventually.of_forall fun v => mul_nonneg (p0 v) (m0 v)))
  have loss := wilson_return_refresh_square_loss p f pb fb pm
  change _ = ∫ v,p v*M v ∂μ at loss
  have c1b := cap₁ (r/2) (by positivity) (by linarith only [r1])
  have c2b := cap₂ (r/2) (by positivity) (by linarith only [r1]) f fb zero
  have v0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have floor : c₁*(r/2)^3*(d^2*(c₂*(r/2)^7*V)) ≤ ∫ v,p v*M v ∂μ := by
    exact (mul_le_mul c1b (mul_le_mul_of_nonneg_left c2b (sq_nonneg _))
      (by positivity) ENNReal.toReal_nonneg).trans pair
  rw [← loss] at floor
  change _ ≤ (1-c₁*c₂/2048*d^2*r^10)*V
  nlinarith only [floor]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion ENNReal Topology

noncomputable section

/-- The successive native draws of an ordered return. The common
frame at each site is incorporated before applying that step. -/
def wilsonReturnRefreshSteps (p : ℕ → SUtwo.El → ℝ) (f : SUtwo.El → ℝ) :
    ℕ → SUtwo.El → ℝ
  | 0 => f
  | k+1 => wilsonReturnRefresh (p k) (wilsonReturnRefreshSteps p f k)

private theorem wilson_return_refresh_mean (p f : SUtwo.El → ℝ) (pb : BM p) (fb : BM f)
    (mass : (∫ u,p u ∂SUtwo.probHaar) = 1) :
    (∫ x,wilsonReturnRefresh p f x ∂SUtwo.probHaar) = ∫ x,f x ∂SUtwo.probHaar := by
  let μ := SUtwo.probHaar
  have b : BM (fun w : SUtwo.El × SUtwo.El => p w.2*f (w.1*w.2)) :=
    (Replica.bm_comp pb measurable_snd).mul
      (Replica.bm_comp fb (measurable_fst.mul measurable_snd))
  unfold wilsonReturnRefresh
  rw [integral_integral_swap (f := fun x u => p u*f (x*u)) b.int]
  have move (u : SUtwo.El) : (∫ x,p u*f (x*u) ∂μ) = p u*(∫ x,f x ∂μ) := by
    rw [integral_const_mul]
    exact congrArg (p u*·) ((measurePreserving_mul_right μ u).integral_comp
      (Homeomorph.mulRight u).measurableEmbedding f)
  change (∫ u,(∫ x,p u*f (x*u) ∂μ) ∂μ) = _
  simp_rw [move]
  rw [integral_mul_const,mass,one_mul]

/-- A capped conditional refresh contracts a complete centered read.
Different times can have different staple laws. -/
theorem wilson_return_refresh_block_contracts :
    ∃ c : ℝ, 0 < c ∧ ∀ (r d : ℝ), 0 < r → r ≤ 1 → 0 ≤ d →
      ∀ (p : ℕ → SUtwo.El → ℝ) (M : ℕ) (f : SUtwo.El → ℝ), BM f →
        (∫ x,f x ∂SUtwo.probHaar) = 0 →
        (∀ j < M, BM (p j) ∧ (∀ u, 0 ≤ p j u) ∧
          (∫ u,p j u ∂SUtwo.probHaar) = 1 ∧ (∀ u ∈ wilsonHaarCap r,d ≤ p j u)) →
        (∫ x,(wilsonReturnRefreshSteps p f M x)^2 ∂SUtwo.probHaar) ≤
          Real.exp (-(M:ℝ)*c*d^2*r^10)*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  obtain ⟨c,c0,one⟩ := wilson_return_refresh_cap_contraction
  refine ⟨c,c0,?_⟩
  intro r d r0 r1 d0 p M f fb fzero law
  let F := wilsonReturnRefreshSteps p f
  have stats (j : ℕ) (hj : j ≤ M) : BM (F j) ∧ (∫ x,F j x ∂SUtwo.probHaar) = 0 := by
    induction j with
    | zero => exact ⟨fb,fzero⟩
    | succ j ih =>
      obtain ⟨b,_,mass,_⟩ := law j hj
      obtain ⟨b',zero⟩ := ih (Nat.le_of_succ_le hj)
      exact ⟨wilson_return_refresh_bm (p j) (F j) b b',
        (wilson_return_refresh_mean (p j) (F j) b b' mass).trans zero⟩
  let δ := c*d^2*r^10
  have bound (j : ℕ) (hj : j ≤ M) :
      (∫ x,(F j x)^2 ∂SUtwo.probHaar) ≤
        Real.exp (-(j:ℝ)*δ)*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
    induction j with
    | zero => simp [F,wilsonReturnRefreshSteps]
    | succ j ih =>
      obtain ⟨b,p0,norm,cap⟩ := law j hj
      obtain ⟨fB,z⟩ := stats j (Nat.le_of_succ_le hj)
      have small := one (p j) (F j) b fB p0 norm z r d r0 r1 d0 cap
      have β : 1-δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have n0 : 0 ≤ (∫ x,(F j x)^2 ∂SUtwo.probHaar) := integral_nonneg fun _ => sq_nonneg _
      calc
        _ ≤ (1-δ)*(∫ x,(F j x)^2 ∂SUtwo.probHaar) := small
        _ ≤ Real.exp (-δ)*(∫ x,(F j x)^2 ∂SUtwo.probHaar) := mul_le_mul_of_nonneg_right β n0
        _ ≤ Real.exp (-δ)*(Real.exp (-(j:ℝ)*δ)*(∫ x,(f x)^2 ∂SUtwo.probHaar)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]
          congr 2
          ring
  exact (bound M le_rfl).trans_eq (by unfold δ; congr 2; ring)

/-- Perron-many polynomially priced native draws make the endpoint
variance decay at any prescribed exponential rate in the depth. -/
theorem wilson_return_refresh_on_perron_clock
    {lambda b B K cRate : ℝ} (expands : 1 < lambda) (cRate0 : 0 < cRate)
    (b0 : 0 < b) (B0 : 0 < B) (K0 : 0 ≤ K) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
        ∀ (p : ℕ → SUtwo.El → ℝ) (f : SUtwo.El → ℝ), BM f →
          (∫ x,f x ∂SUtwo.probHaar) = 0 →
          (∀ j < M, BM (p j) ∧ (∀ u, 0 ≤ p j u) ∧
            (∫ u,p j u ∂SUtwo.probHaar) = 1 ∧
            (∀ u ∈ wilsonHaarCap (1/(1+K*β)),Real.exp (-1) ≤ p j u)) →
          (∫ x,(wilsonReturnRefreshSteps p f M x)^2 ∂SUtwo.probHaar) ≤
            Real.exp (-cRate*((m:ℝ)+1))*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  obtain ⟨c,c0,block⟩ := wilson_return_refresh_block_contracts
  let Q := c*(Real.exp (-1))^2
  let R := (1+K*B)^10
  have Q0 : 0 < Q := by unfold Q; positivity
  have R0 : 0 < R := by unfold R; positivity
  let ε := b*Q/(cRate*R)
  have ε0 : 0 < ε := by unfold ε; positivity
  have tends : Tendsto (fun m : ℕ => ((m:ℝ)+1)^11/lambda^m) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 11 expands).comp
      (tendsto_add_atTop_nat 1)).const_mul lambda
    convert h using 1
    · funext m
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp [(pow_pos (zero_lt_one.trans expands) m).ne',(zero_lt_one.trans expands).ne']
    · simp
  obtain ⟨depth,small⟩ := Filter.eventually_atTop.1 (tends.eventually (gt_mem_nhds ε0))
  refine ⟨depth,?_⟩
  intro m hm β β0 upper M count p f fb zero law
  have lambdaPos : 0 < lambda^m := pow_pos (zero_lt_one.trans expands) _
  let r := 1/(1+K*β)
  have den0 : 0 < 1+K*β := by positivity
  have r0 : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_iff₀ den0).mpr (by linarith only [mul_nonneg K0 β0])
  have upper' : (1+K*β)^10 ≤ R*((m:ℝ)+1)^10 := by
    unfold R
    rw [← mul_pow]
    apply pow_le_pow_left₀ den0.le
    have h := mul_le_mul_of_nonneg_left upper K0
    nlinarith only [h,Nat.cast_nonneg (α := ℝ) m]
  have h := (div_lt_iff₀ lambdaPos).mp (small m hm)
  have h' := mul_lt_mul_of_pos_left h (mul_pos cRate0 R0)
  have norm : cRate*R*(ε*lambda^m) = b*Q*lambda^m := by
    unfold ε
    field_simp [(mul_pos cRate0 R0).ne']
  rw [norm] at h'
  have pay : (cRate*((m:ℝ)+1))*(1+K*β)^10 ≤ (M:ℝ)*Q := by
    calc
      _ ≤ (cRate*((m:ℝ)+1))*(R*((m:ℝ)+1)^10) :=
        mul_le_mul_of_nonneg_left upper' (by positivity)
      _ = cRate*R*((m:ℝ)+1)^11 := by
        rw [show (11:ℕ) = 10+1 by decide,pow_add,pow_one]
        ring
      _ ≤ b*Q*lambda^m := by linarith only [h']
      _ = (b*lambda^m)*Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right count Q0.le
  have rate : cRate*((m:ℝ)+1) ≤ (M:ℝ)*c*(Real.exp (-1))^2*r^10 := by
    have shape : (M:ℝ)*c*(Real.exp (-1))^2*r^10 =
        ((M:ℝ)*Q)/(1+K*β)^10 := by
      unfold Q r
      rw [div_pow,one_pow]
      ring
    rw [shape]
    exact (le_div_iff₀ (pow_pos den0 10)).mpr pay
  have paid := block r (Real.exp (-1)) r0 r1 (Real.exp_nonneg _) p M f fb zero law
  refine paid.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  exact Real.exp_le_exp.mpr (by linarith only [rate])

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Topology

noncomputable section

private theorem wilson_return_refresh_sub_one (p f : SUtwo.El → ℝ) (pb : BM p) (fb : BM f)
    (mass : (∫ u,p u ∂SUtwo.probHaar) = 1) (x : SUtwo.El) :
    wilsonReturnRefresh p (fun u => f u-1) x = wilsonReturnRefresh p f x-1 := by
  have b : BM (fun u : SUtwo.El => f (x*u)) :=
    Replica.bm_comp fb (measurable_const.mul measurable_id)
  unfold wilsonReturnRefresh
  simp_rw [mul_sub,mul_one]
  rw [integral_sub (f := fun u => p u*f (x*u)) (g := p) (pb.mul b).int pb.int,mass]

private theorem wilson_return_refresh_density_steps
    (p : ℕ → SUtwo.El → ℝ) (g : SUtwo.El → ℝ) (M : ℕ)
    (gB : BM g) (g0 : ∀ x, 0 ≤ g x) (g1 : (∫ x,g x ∂SUtwo.probHaar) = 1)
    (law : ∀ j < M, BM (p j) ∧ (∀ x, 0 ≤ p j x) ∧ (∫ x,p j x ∂SUtwo.probHaar) = 1) :
    let F := wilsonReturnRefreshSteps p g
    let G := wilsonReturnRefreshSteps p (fun x => g x-1)
    BM (F M) ∧ (∀ x, 0 ≤ F M x) ∧ (∫ x,F M x ∂SUtwo.probHaar) = 1 ∧
      (∀ x, G M x = F M x-1) := by
  intro F G
  have stats (j : ℕ) (hj : j ≤ M) :
      BM (F j) ∧ (∀ x, 0 ≤ F j x) ∧ (∫ x,F j x ∂SUtwo.probHaar) = 1 ∧
        (∀ x, G j x = F j x-1) := by
    induction j with
    | zero => exact ⟨gB,g0,g1,fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨pB,p0,p1⟩ := law j hj
      obtain ⟨b,f0,f1,center⟩ := ih (Nat.le_of_succ_le hj)
      refine ⟨wilson_return_refresh_bm (p j) (F j) pB b,fun x =>
        integral_nonneg fun u => mul_nonneg (p0 u) (f0 _),
        (wilson_return_refresh_mean (p j) (F j) pB b p1).trans f1,?_⟩
      intro x
      change wilsonReturnRefresh (p j) (G j) x = wilsonReturnRefresh (p j) (F j) x-1
      rw [funext center]
      exact wilson_return_refresh_sub_one (p j) (F j) pB b p1 x
  exact stats M le_rfl

private theorem unit_densities_common_from_square_bound (u v : SUtwo.El → ℝ)
    (ub : BM u) (vb : BM v)
    (u1 : (∫ x,u x ∂SUtwo.probHaar) = 1) (v1 : (∫ x,v x ∂SUtwo.probHaar) = 1)
    (u2 : (∫ x,(u x-1)^2 ∂SUtwo.probHaar) ≤ 1/4)
    (v2 : (∫ x,(v x-1)^2 ∂SUtwo.probHaar) ≤ 1/4) :
    (1/2:ℝ) ≤ ∫ x,min (u x) (v x) ∂SUtwo.probHaar := by
  let μ := SUtwo.probHaar
  have ab {f : SUtwo.El → ℝ} (fb : BM f) :
      Integrable (fun x => |f x|) μ := fb.int.abs
  have absSub (g : SUtwo.El → ℝ) (gb : BM g) (cap : (∫ x,(g x-1)^2 ∂μ) ≤ 1/4) :
      (∫ x,|g x-1| ∂μ) ≤ 1/2 := by
    have int := (bm_square (gb.sub (BM.const 1))).int (μ := μ)
    have pt (x : SUtwo.El) : |g x-1| ≤ (g x-1)^2+1/4 := by
      nlinarith only [sq_nonneg (|g x-1|-(1/2:ℝ)),sq_abs (g x-1)]
    have h := integral_mono (ab (gb.sub (BM.const 1))) (int.add (integrable_const (1/4:ℝ))) pt
    change _ ≤ ∫ x,(g x-1)^2+(1/4:ℝ) ∂μ at h
    rw [integral_add int (integrable_const _),integral_const,probReal_univ,one_smul] at h
    linarith only [cap,h]
  have a := absSub u ub u2
  have b := absSub v vb v2
  have h : (∫ x,|u x-v x| ∂μ) ≤ 1 := by
    have l := integral_mono (ab (ub.sub vb))
      ((ab (ub.sub (BM.const 1))).add (ab (vb.sub (BM.const 1)))) (fun x => by
        have e : u x-v x = (u x-1)-(v x-1) := by ring
        rw [e]
        exact abs_sub _ _)
    change _ ≤ ∫ x,|u x-1|+|v x-1| ∂μ at l
    rw [integral_add (ab (ub.sub (BM.const 1))) (ab (vb.sub (BM.const 1)))] at l
    linarith only [a,b,l]
  have eq (x : SUtwo.El) : min (u x) (v x) = ((u x+v x)-|u x-v x|)/2 := by
    rcases le_total (u x) (v x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [eq]
  rw [integral_div,integral_sub (μ := μ) (f := fun x => u x+v x)
    (g := fun x => |u x-v x|) (ub.int.add vb.int) (ab (ub.sub vb)),
    integral_add ub.int vb.int,u1,v1]
  linarith only [h]

/-- Both native return laws have a positive common mass after one
covered Perron block, even for starting squared deviations that
grow exponentially with the refinement depth. -/
theorem wilson_return_common_mass_on_perron_clock
    {lambda b B K C : ℝ} (expands : 1 < lambda)
    (b0 : 0 < b) (B0 : 0 < B) (K0 : 0 ≤ K) (C0 : 0 ≤ C) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
        ∀ (p q : ℕ → SUtwo.El → ℝ) (g₁ g₂ : SUtwo.El → ℝ),
          BM g₁ → BM g₂ → (∀ x, 0 ≤ g₁ x ∧ 0 ≤ g₂ x) →
          (∫ x,g₁ x ∂SUtwo.probHaar) = 1 → (∫ x,g₂ x ∂SUtwo.probHaar) = 1 →
          (∫ x,(g₁ x-1)^2 ∂SUtwo.probHaar) ≤ Real.exp (C*((m:ℝ)+1)) →
          (∫ x,(g₂ x-1)^2 ∂SUtwo.probHaar) ≤ Real.exp (C*((m:ℝ)+1)) →
          (∀ (a : ℕ → SUtwo.El → ℝ), a = p ∨ a = q → ∀ j < M,
            BM (a j) ∧ (∀ u, 0 ≤ a j u) ∧ (∫ u,a j u ∂SUtwo.probHaar) = 1 ∧
            (∀ u ∈ wilsonHaarCap (1/(1+K*β)),Real.exp (-1) ≤ a j u)) →
          (1/2:ℝ) ≤ ∫ x,min (wilsonReturnRefreshSteps p g₁ M x)
            (wilsonReturnRefreshSteps q g₂ M x) ∂SUtwo.probHaar := by
  have log0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨depth,clock⟩ := wilson_return_refresh_on_perron_clock (cRate := C+Real.log 4)
    expands (add_pos_of_nonneg_of_pos C0 log0) b0 B0 K0
  refine ⟨depth,?_⟩
  intro m hm β β0 slope M count p q g₁ g₂ g₁B g₂B g0 g₁1 g₂1 g₁2 g₂2 localCap
  have bound (p' : ℕ → SUtwo.El → ℝ) (hp' : p' = p ∨ p' = q)
      (g : SUtwo.El → ℝ) (gb : BM g) (g0 : ∀ x, 0 ≤ g x)
      (g1 : (∫ x,g x ∂SUtwo.probHaar) = 1)
      (g2 : (∫ x,(g x-1)^2 ∂SUtwo.probHaar) ≤ Real.exp (C*((m:ℝ)+1))) :
      let F := wilsonReturnRefreshSteps p' g M
      BM F ∧ (∫ x,F x ∂SUtwo.probHaar) = 1 ∧
        (∫ x,(F x-1)^2 ∂SUtwo.probHaar) ≤ 1/4 := by
    intro F
    have actual := localCap p' hp'
    obtain ⟨b,_,norm,center⟩ := wilson_return_refresh_density_steps p' g M gb g0 g1
      (fun j hj => ⟨(actual j hj).1,(actual j hj).2.1,(actual j hj).2.2.1⟩)
    refine ⟨b,norm,?_⟩
    have zero : (∫ x,g x-1 ∂SUtwo.probHaar) = 0 := by
      rw [integral_sub gb.int (integrable_const _),g1,integral_const,probReal_univ,one_smul,sub_self]
    have paid := clock m hm β β0 slope M count p' (fun x => g x-1)
      (gb.sub (BM.const 1)) zero actual
    simp_rw [center] at paid
    refine paid.trans ((mul_le_mul_of_nonneg_left g2 (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add,show -(C+Real.log 4)*((m:ℝ)+1)+C*((m:ℝ)+1) =
      -Real.log 4*((m:ℝ)+1) by ring]
    have exp := Real.exp_le_exp.mpr (show -Real.log 4*((m:ℝ)+1) ≤ -Real.log 4 by
      nlinarith only [log0,Nat.cast_nonneg (α := ℝ) m])
    exact exp.trans_eq (by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num)
  obtain ⟨pB,p1,p2⟩ := bound p (Or.inl rfl) g₁ g₁B (fun x => (g0 x).1) g₁1 g₁2
  obtain ⟨qB,q1,q2⟩ := bound q (Or.inr rfl) g₂ g₂B (fun x => (g0 x).2) g₂1 g₂2
  exact unit_densities_common_from_square_bound _ _ pB qB p1 q1 p2 q2

end
end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumReturnRefresh
import Foundations.Substitutions.WilsonTick.FieldContinuumCompleteCut

/-! Ordered Wilson return laws on the original buffered history fibres. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped Quaternion ENNReal Topology BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

private theorem return_integral_mul_left (u : SUtwo.El) (f : SUtwo.El → ℝ) :
    (∫ x,f (u*x) ∂SUtwo.probHaar) = ∫ x,f x ∂SUtwo.probHaar :=
  (measurePreserving_mul_left SUtwo.probHaar u).integral_comp
    (Homeomorph.mulLeft u).measurableEmbedding f

private theorem return_integral_mul_right (u : SUtwo.El) (f : SUtwo.El → ℝ) :
    (∫ x,f (x*u) ∂SUtwo.probHaar) = ∫ x,f x ∂SUtwo.probHaar :=
  (measurePreserving_mul_right SUtwo.probHaar u).integral_comp
    (Homeomorph.mulRight u).measurableEmbedding f

/-- A draw with the two actual ordered factors adjacent to it.
Those factors belong to the frozen portions of the return word. -/
def placedReturnDraw (l r : SUtwo.El) (p f : SUtwo.El → ℝ) (x : SUtwo.El) : ℝ :=
  wilsonReturnRefresh p (fun v => f (v*r)) (x*l)

/-- The outside draw is at index `M-1`. This recursion retains the
order of multiplication and all intervening factors. -/
def placedReturnExpectation (l r : ℕ → SUtwo.El) (p : ℕ → SUtwo.El → ℝ)
    (f : SUtwo.El → ℝ) : ℕ → SUtwo.El → ℝ
  | 0 => f
  | j+1 => placedReturnDraw (l j) (r j) (p j) (placedReturnExpectation l r p f j)

private theorem placed_return_draw_bm (l r : SUtwo.El) (p f : SUtwo.El → ℝ)
    (pb : BM p) (fb : BM f) : BM (placedReturnDraw l r p f) := by
  obtain ⟨C,hC⟩ := pb.2
  obtain ⟨B,hB⟩ := fb.2
  let F (w : SUtwo.El × SUtwo.El) := p w.2*f ((w.1*l*w.2)*r)
  have fm : Measurable F :=
    (pb.1.comp measurable_snd).mul (fb.1.comp
      (((measurable_fst.mul measurable_const).mul measurable_snd).mul measurable_const))
  refine ⟨fm.stronglyMeasurable.integral_prod_right'.measurable,C*B,fun x => ?_⟩
  have read := Replica.bm_comp fb (show Measurable (fun u : SUtwo.El => ((x*l)*u)*r) from
    (measurable_const.mul measurable_id).mul measurable_const)
  change |∫ u,p u*f ((x*l*u)*r) ∂SUtwo.probHaar| ≤ C*B
  refine abs_integral_le_integral_abs.trans ((integral_mono ((pb.mul read).int (μ := SUtwo.probHaar)).abs
    (integrable_const (C*B)) fun u => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (hC u) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hC u))

private theorem placed_return_draw_change_coordinates (l r c : SUtwo.El)
    (p f : SUtwo.El → ℝ) (x : SUtwo.El) :
    placedReturnDraw l r p f x =
      wilsonReturnRefresh (fun u => p (c*u)) (fun u => f (u*r)) (x*(l*c)) := by
  unfold placedReturnDraw wilsonReturnRefresh
  conv_lhs => rw [← return_integral_mul_left c (fun u => p u*f (x*l*u*r))]
  simp only [mul_assoc]

private theorem placed_return_draw_mean (l r : SUtwo.El) (p f : SUtwo.El → ℝ)
    (pb : BM p) (fb : BM f) (p1 : (∫ u,p u ∂SUtwo.probHaar) = 1) :
    (∫ x,placedReturnDraw l r p f x ∂SUtwo.probHaar) = ∫ x,f x ∂SUtwo.probHaar := by
  let F (x u : SUtwo.El) := p u*f ((x*l*u)*r)
  have b : BM (fun y : SUtwo.El × SUtwo.El => F y.1 y.2) :=
    (Replica.bm_comp pb measurable_snd).mul (Replica.bm_comp fb
      (((measurable_fst.mul measurable_const).mul measurable_snd).mul measurable_const))
  change (∫ x,(∫ u,F x u ∂SUtwo.probHaar) ∂SUtwo.probHaar) = _
  rw [integral_integral_swap (f := F) b.int]
  have eq (u : SUtwo.El) : (∫ x,F x u ∂SUtwo.probHaar) = p u*(∫ x,f x ∂SUtwo.probHaar) := by
    unfold F
    rw [integral_const_mul]
    simp only [mul_assoc,return_integral_mul_right]
  simp_rw [eq]
  rw [integral_mul_const,p1,one_mul]

/-- The native variance estimate survives physical multiplication on
both sides of each draw. The staple maxima may vary across every
site and every frozen history. -/
theorem placed_return_block_contracts :
    ∃ c : ℝ, 0 < c ∧ ∀ (r d : ℝ), 0 < r → r ≤ 1 → 0 ≤ d →
      ∀ (left right : ℕ → SUtwo.El) (p : ℕ → SUtwo.El → ℝ)
        (M : ℕ) (f : SUtwo.El → ℝ), BM f →
        (∫ x,f x ∂SUtwo.probHaar) = 0 →
        (∀ j < M, BM (p j) ∧ (∀ u, 0 ≤ p j u) ∧
          (∫ u,p j u ∂SUtwo.probHaar) = 1 ∧
          (∃ c : SUtwo.El, ∀ u ∈ wilsonHaarCap r,d ≤ p j (c*u))) →
        let F := placedReturnExpectation left right p f M
        BM F ∧ (∫ x,F x ∂SUtwo.probHaar) = 0 ∧
          (∫ x,(F x)^2 ∂SUtwo.probHaar) ≤
            Real.exp (-(M:ℝ)*c*d^2*r^10)*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  obtain ⟨c,c0,one⟩ := wilson_return_refresh_cap_contraction
  refine ⟨c,c0,fun r d r0 r1 d0 left right p M f fb fzero law => ?_⟩
  let F := placedReturnExpectation left right p f
  let δ := c*d^2*r^10
  have bd (j : ℕ) (hj : j ≤ M) :
      BM (F j) ∧ (∫ x,F j x ∂SUtwo.probHaar) = 0 ∧
        (∫ x,(F j x)^2 ∂SUtwo.probHaar) ≤
          Real.exp (-(j:ℝ)*δ)*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
    induction j with
    | zero => exact ⟨fb,fzero,by simp [F,placedReturnExpectation]⟩
    | succ j ih =>
      obtain ⟨pb,p0,p1,center,cap⟩ := law j hj
      obtain ⟨fB,zero,old⟩ := ih (Nat.le_of_succ_le hj)
      let P := fun u => p j (center*u)
      let g := fun u => F j (u*right j)
      have gB : BM g := Replica.bm_comp fB (measurable_id.mul measurable_const)
      have Pbm : BM P := Replica.bm_comp pb (measurable_const.mul measurable_id)
      have g0 : (∫ u,g u ∂SUtwo.probHaar) = 0 := (return_integral_mul_right _ _).trans zero
      have P1 : (∫ u,P u ∂SUtwo.probHaar) = 1 := (return_integral_mul_left _ _).trans p1
      refine ⟨placed_return_draw_bm (left j) (right j) (p j) (F j) pb fB,
        (placed_return_draw_mean (left j) (right j) (p j) (F j) pb fB p1).trans zero,?_⟩
      have shift (x : SUtwo.El) : F (j+1) x =
          wilsonReturnRefresh P g (x*(left j*center)) :=
        placed_return_draw_change_coordinates (left j) (right j) center (p j) (F j) x
      have gnorm : (∫ x,(g x)^2 ∂SUtwo.probHaar) = ∫ x,(F j x)^2 ∂SUtwo.probHaar :=
        return_integral_mul_right (right j) (fun x => (F j x)^2)
      have small := one P g Pbm gB (fun u => p0 (center*u)) P1 g0 r d r0 r1 d0 cap
      simp_rw [shift]
      rw [return_integral_mul_right (left j*center) (fun x => (wilsonReturnRefresh P g x)^2)]
      rw [gnorm] at small
      have exp : 1-δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      refine small.trans ((mul_le_mul_of_nonneg_right exp (integral_nonneg fun _ => sq_nonneg _)).trans ?_)
      refine (mul_le_mul_of_nonneg_left old (Real.exp_nonneg _)).trans_eq ?_
      rw [← mul_assoc,← Real.exp_add,Nat.cast_succ]
      congr 2
      ring
  obtain ⟨h,z,e⟩ := bd M le_rfl
  exact ⟨h,z,e.trans_eq (by unfold δ; congr 2; ring)⟩

/-- The recorded first draw turns the square-integral bound on
the ordered continuation into a uniform bound at every fixed
starting holonomy. -/
theorem placed_return_draw_square_le {P : ℝ}
    (l r : SUtwo.El) (p f : SUtwo.El → ℝ) (pb : BM p) (fb : BM f)
    (p0 : ∀ u, 0 ≤ p u) (p1 : (∫ u,p u ∂SUtwo.probHaar) = 1)
    (pCap : ∀ u, p u ≤ P) (x : SUtwo.El) :
    (placedReturnDraw l r p f x)^2 ≤ P*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
  let g := fun u => f (x*l*u*r)
  have gb : BM g := Replica.bm_comp fb (show Measurable (fun u : SUtwo.El => x*l*u*r) from
    (measurable_const.mul measurable_id).mul measurable_const)
  have gs : BM (fun u => (g u)^2) := by simpa only [pow_two] using gb.mul gb
  let y := ∫ u,p u*g u ∂SUtwo.probHaar
  have expand (u : SUtwo.El) : p u*(g u-y)^2 =
      p u*(g u)^2-(2*y)*(p u*g u)+p u*y^2 := by ring
  have variance : y^2 ≤ ∫ u,p u*(g u)^2 ∂SUtwo.probHaar := by
    have h : 0 ≤ ∫ u,p u*(g u-y)^2 ∂SUtwo.probHaar :=
      integral_nonneg fun u => mul_nonneg (p0 u) (sq_nonneg _)
    simp_rw [expand] at h
    rw [integral_add (f := fun u => p u*(g u)^2-(2*y)*(p u*g u)) (g := fun u => p u*y^2)
      (((pb.mul gs).int).sub (((pb.mul gb).int).const_mul (2*y))) (pb.int.mul_const (y^2)),
      integral_sub (f := fun u => p u*(g u)^2) (g := fun u => (2*y)*(p u*g u))
      (pb.mul gs).int ((pb.mul gb).int.const_mul (2*y)),
      integral_const_mul,integral_mul_const,p1] at h
    change 0 ≤ (∫ u,p u*(g u)^2 ∂SUtwo.probHaar)-(2*y)*y+1*y^2 at h
    nlinarith only [h]
  change y^2 ≤ _
  refine variance.trans ((integral_mono (μ := SUtwo.probHaar) (pb.mul gs).int
    (gs.int.const_mul P) fun u => mul_le_mul_of_nonneg_right (pCap u) (sq_nonneg _)).trans_eq ?_)
  rw [integral_const_mul]
  congr 1
  change (∫ u,(f ((x*l*u)*r))^2 ∂SUtwo.probHaar) = _
  rw [return_integral_mul_left (x*l) (fun u => (f (u*r))^2),
    return_integral_mul_right r (fun u => (f u)^2)]

/-- Absolute upper density, normalization and the native cap for a
buffered Wilson draw. The exponential bound uses the actual six
incident plaquettes. -/
theorem native_buffered_return_draw_law (hn : 3 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) (j : Fin N)
    (room : j.val+1 < N) (e : Tile a n) (A B : SUtwo.El) :
    let density := middleLinkFrameDensity β p q j e A B
    BM density ∧ (∀ u, 0 ≤ density u) ∧ (∫ u,density u ∂SUtwo.probHaar) = 1 ∧
      (∀ u,density u ≤ Real.exp (12*β)) ∧
      ∃ c : SUtwo.El, ∀ u ∈ wilsonHaarCap (1/(1+6*β)),Real.exp (-1) ≤ density (c*u) := by
  intro density
  let w := middleLinkFrameWeight β p q j e A B
  let Z := ∫ u,w u ∂SUtwo.probHaar
  have wb : BM w := middle_link_frame_weight_bm β0 p q j e A B
  have w0 (u) : 0 < w u := middle_link_frame_weight_pos β0 p q j e A B u
  have Z0 : 0 < Z := by
    unfold Z
    rw [integral_pos_iff_support_of_nonneg (fun u => (w0 u).le) wb.int,
      show Function.support w = Set.univ from Set.eq_univ_of_forall fun u => (w0 u).ne']
    simp
  let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
  let W := wilsonMiddleWindow X (q j) (q (nextHistoryRow j room))
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let s := middleLinkTransportedStaple β W l A B
  have score : ‖s‖ ≤ 6*β := by
    have bound : ((Orient.through l).card:ℝ) ≤ 6 := by
      exact_mod_cast Orient.wilson_through_card_six l
    unfold s middleLinkTransportedStaple
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg β0,norm_mul,norm_star,Orient.lift_norm,one_mul,mul_one]
    exact (mul_le_mul_of_nonneg_left ((Orient.sq_norm_le W l).trans bound) β0).trans_eq (mul_comm _ _)
  let sphereZ := ∫ y : Bridge.S3,Real.exp (inner ℝ (y : ℍ[ℝ]) s) ∂Sphere.σ
  have sphereZ0 : 0 ≤ sphereZ := integral_nonneg fun _ => (Real.exp_pos _).le
  have eq (u : SUtwo.El) : density u =
      (Sphere.σ Set.univ).toReal *
        (Real.exp (inner ℝ (Orient.lift u : ℍ[ℝ]) s)/sphereZ) := by
    have thm := wilson_middle_link_frame_density_eq hn β0 p q j room e A B (Orient.lift u)
    dsimp only at thm
    rw [Orient.Φ_lift] at thm
    exact thm
  have cap (u v : SUtwo.El) : density u ≤ Real.exp (12*β)*density v := by
    have h (x : SUtwo.El) : |inner ℝ (Orient.lift x : ℍ[ℝ]) s| ≤ 6*β := by
      have z := abs_real_inner_le_norm (Orient.lift x : ℍ[ℝ]) s
      rw [Orient.lift_norm,one_mul] at z
      exact z.trans score
    have h1 : inner ℝ (Orient.lift u : ℍ[ℝ]) s ≤ 12*β+inner ℝ (Orient.lift v : ℍ[ℝ]) s := by
      linarith only [(abs_le.mp (h u)).2,(abs_le.mp (h v)).1]
    rw [eq u,eq v]
    calc
      _ ≤ (Sphere.σ Set.univ).toReal *
          (Real.exp (12*β+inner ℝ (Orient.lift v : ℍ[ℝ]) s)/sphereZ) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) sphereZ0) ENNReal.toReal_nonneg
      _ = _ := by rw [Real.exp_add]; ring
  have b : BM density := by
    obtain ⟨C,cp⟩ := wb.2
    exact ⟨wb.1.div_const Z,C/Z,fun u => by
      change |w u/Z| ≤ _
      rw [abs_div,abs_of_pos Z0]
      exact div_le_div_of_nonneg_right (cp u) Z0.le⟩
  have norm : (∫ u,density u ∂SUtwo.probHaar) = 1 := by
    change (∫ u,w u/Z ∂SUtwo.probHaar) = 1
    rw [integral_div,div_self Z0.ne']
  have upp (u : SUtwo.El) : density u ≤ Real.exp (12*β) := by
    have h := integral_mono (μ := SUtwo.probHaar) (integrable_const (density u))
      (b.int.const_mul (Real.exp (12*β))) (cap u)
    simpa only [integral_const,probReal_univ,one_smul,integral_const_mul,norm,mul_one] using h
  exact ⟨b,fun u => (div_pos (w0 u) Z0).le,norm,upp,
    wilson_native_middle_link_cap_lower hn β0 p q j room e A B⟩

/-- The whole ordered return now has a uniform conditional estimate
at every fixed starting group value. The extra recorded draw is
used to pass from the Haar square integral to point evaluation. -/
theorem placed_return_perron_pointwise {lambda b B R : ℝ}
    (expand : 1 < lambda) (b0 : 0 < b) (B0 : 0 < B) (R0 : 0 < R) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
        ∀ (left right : ℕ → SUtwo.El) (p : ℕ → SUtwo.El → ℝ)
          (f : SUtwo.El → ℝ), BM f →
          (∫ x,f x ∂SUtwo.probHaar) = 0 →
          (∀ j ≤ M, BM (p j) ∧ (∀ u, 0 ≤ p j u) ∧
            (∫ u,p j u ∂SUtwo.probHaar) = 1 ∧
            (∀ u,p j u ≤ Real.exp (12*β)) ∧
            (∃ c : SUtwo.El, ∀ u ∈ wilsonHaarCap (1/(1+6*β)),Real.exp (-1) ≤ p j (c*u))) →
          ∀ x : SUtwo.El, (placedReturnExpectation left right p f (M+1) x)^2 ≤
            Real.exp (-R*((m:ℝ)+1))*(∫ x,(f x)^2 ∂SUtwo.probHaar) := by
  obtain ⟨c,c0,block⟩ := placed_return_block_contracts
  let C := c*(Real.exp (-1))^2
  let H := (1+6*B)^10
  have C0 : 0 < C := by unfold C; positivity
  have H0 : 0 < H := by unfold H; positivity
  let ε := b*C/((R+12*B)*H)
  have ε0 : 0 < ε := by unfold ε; positivity
  have grows : Tendsto (fun m : ℕ => ((m:ℝ)+1)^11/lambda^m) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 11 expand).comp (tendsto_add_atTop_nat 1)).const_mul lambda
    convert h using 1
    · funext m
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp [(pow_pos (zero_lt_one.trans expand) m).ne',(zero_lt_one.trans expand).ne']
    · simp
  obtain ⟨depth,small⟩ := Filter.eventually_atTop.1 (grows.eventually (gt_mem_nhds ε0))
  refine ⟨depth,fun m hm β β0 slope M many left right p f fb fzero law x => ?_⟩
  let r := 1/(1+6*β)
  have den0 : 0 < 1+6*β := by positivity
  have r0 : 0 < r := div_pos one_pos den0
  have r1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) den0.le
  obtain ⟨retB,_,energy⟩ := block r (Real.exp (-1)) r0 r1 (Real.exp_nonneg _)
    left right p M f fb fzero (fun j hj =>
      ⟨(law j hj.le).1,(law j hj.le).2.1,(law j hj.le).2.2.1,(law j hj.le).2.2.2.2⟩)
  obtain ⟨pb,p0,p1,upper,_⟩ := law M le_rfl
  have point := placed_return_draw_square_le (left M) (right M) (p M)
    (placedReturnExpectation left right p f M) pb retB p0 p1 upper x
  have fine : (1+6*β)^10 ≤ H*((m:ℝ)+1)^10 := by
    unfold H
    rw [← mul_pow]
    apply pow_le_pow_left₀ den0.le
    nlinarith only [slope,Nat.cast_nonneg (α := ℝ) m]
  have lambdaPower : 0 < lambda^m := pow_pos (zero_lt_one.trans expand) _
  have rate : (R+12*B)*((m:ℝ)+1) ≤ (M:ℝ)*c*(Real.exp (-1))^2*r^10 := by
    have h := (div_lt_iff₀ lambdaPower).mp (small m hm)
    have g : 0 < (R+12*B)*H := by positivity
    have bnd := mul_lt_mul_of_pos_left h g
    have norm : (R+12*B)*H*(ε*lambda^m) = b*C*lambda^m := by
      unfold ε
      field_simp [g.ne']
    rw [norm] at bnd
    have paid : (R+12*B)*((m:ℝ)+1)*(1+6*β)^10 ≤ (M:ℝ)*C := by
      calc
        _ ≤ (R+12*B)*((m:ℝ)+1)*(H*((m:ℝ)+1)^10) :=
          mul_le_mul_of_nonneg_left fine (by positivity)
        _ = ((R+12*B)*H)*((m:ℝ)+1)^11 := by ring
        _ ≤ b*C*lambda^m := bnd.le
        _ = (b*lambda^m)*C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right many C0.le
    rw [show (M:ℝ)*c*(Real.exp (-1))^2*r^10 =
      (M:ℝ)*C/(1+6*β)^10 by unfold C r; rw [div_pow,one_pow]; ring]
    exact (le_div_iff₀ (pow_pos den0 _)).mpr paid
  change (placedReturnExpectation left right p f (M+1) x)^2 ≤ _ at point
  refine point.trans ((mul_le_mul_of_nonneg_left energy (Real.exp_nonneg _)).trans ?_)
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have minus : -(M:ℝ)*c*(Real.exp (-1))^2*r^10 = -((M:ℝ)*c*(Real.exp (-1))^2*r^10) := by ring
  rw [minus]
  linarith only [rate,slope]


/-- The physical ordered product with its registered free positions.
Read the outside factor first and retain every frozen piece. -/
def placedReturnWord (left right : ℕ → SUtwo.El) :
    (M : ℕ) → (Fin M → SUtwo.El) → SUtwo.El → SUtwo.El
  | 0, _, x => x
  | j+1, v, x => placedReturnWord left right j (fun i => v i.castSucc)
      (x*left j*v (Fin.last j)*right j)

private theorem placed_return_word_measurable (left right : ℕ → SUtwo.El) (M : ℕ) :
    Measurable (fun q : SUtwo.El × (Fin M → SUtwo.El) =>
      placedReturnWord left right M q.2 q.1) := by
  induction M with
  | zero => exact measurable_fst
  | succ M ih =>
    exact ih.comp ((((measurable_fst.mul measurable_const).mul
      ((measurable_pi_apply (Fin.last M)).comp measurable_snd)).mul measurable_const).prodMk
        (measurable_pi_lambda _ fun i => (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd))

private theorem ordered_product_integrand_bm (left right : ℕ → SUtwo.El)
    (p : ℕ → SUtwo.El → ℝ) (M : ℕ) (f : SUtwo.El → ℝ) (fb : BM f)
    (pb : ∀ j < M, BM (p j)) (x : SUtwo.El) :
    BM (fun v : Fin M → SUtwo.El =>
      (∏ j : Fin M,p j (v j))*f (placedReturnWord left right M v x)) := by
  classical
  choose bound h using fun j : Fin M => (pb j j.isLt).2
  have prodB : BM (fun v : Fin M → SUtwo.El => ∏ j : Fin M,p j (v j)) := by
    refine ⟨Finset.measurable_prod _ (fun j _ => (pb j j.isLt).1.comp (measurable_pi_apply j)),
      ∏ j,bound j,fun v => ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => h j (v j))
  exact prodB.mul (Replica.bm_comp fb ((placed_return_word_measurable left right M).comp
    (measurable_const.prodMk measurable_id)))

set_option maxHeartbeats 1500000 in
/-- Fubini in the order of the actual return word. The reference
product has one Haar factor per physical draw. -/
theorem placed_return_word_expectation (left right : ℕ → SUtwo.El)
    (p : ℕ → SUtwo.El → ℝ) (M : ℕ) (f : SUtwo.El → ℝ) (fb : BM f)
    (pb : ∀ j < M, BM (p j)) (x : SUtwo.El) :
    (∫ v : Fin M → SUtwo.El, (∏ j : Fin M,p j (v j))*f (placedReturnWord left right M v x)
      ∂Measure.pi (fun _ : Fin M => SUtwo.probHaar)) =
      placedReturnExpectation left right p f M x := by
  induction M generalizing x with
  | zero => simp [placedReturnWord,placedReturnExpectation]
  | succ M ih =>
    let μ := SUtwo.probHaar
    let ν := Measure.pi (fun _ : Fin M => μ)
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => SUtwo.El) (Fin.last M)).symm
    have mp : MeasurePreserving E (μ.prod ν) (Measure.pi (fun _ : Fin (M+1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M+1) => μ) (Fin.last M)).symm E.symm
    let G (v : Fin (M+1) → SUtwo.El) :=
      (∏ j : Fin (M+1),p j (v j))*f (placedReturnWord left right (M+1) v x)
    have Gb := ordered_product_integrand_bm left right p (M+1) f fb pb x
    have Fi : Integrable (fun z : SUtwo.El × (Fin M → SUtwo.El) => G (E z)) (μ.prod ν) :=
      (Replica.bm_comp Gb E.measurable).int
    change (∫ v,G v ∂Measure.pi (fun _ : Fin (M+1) => μ)) = _
    rw [← mp.integral_comp' G,integral_prod _ Fi]
    change (∫ u, (∫ v,G (E (u,v)) ∂ν) ∂μ) = _
    have exactLaw (u : SUtwo.El) (v : Fin M → SUtwo.El) :
        G (E (u,v)) =
          p M u*((∏ j : Fin M,p j (v j))*f (placedReturnWord left right M v (x*left M*u*right M))) := by
      have coord : E (u,v) = Fin.snoc v u := by
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => SUtwo.El)
          (Fin.last M)).symm (u,v) = _
        simp [Fin.snocEquiv]
      unfold G
      rw [coord,Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,placedReturnWord]
      ring
    simp_rw [exactLaw,integral_const_mul]
    have eq (u : SUtwo.El) := ih (fun j hj => pb j (Nat.lt_succ_of_lt hj)) (x*left M*u*right M)
    apply integral_congr_ae
    filter_upwards with u
    rw [eq u]

/-- Integrate an ordered return on the true Wilson history fibre.
The enumeration is the occurrence order of the path, which need
not be the order used for conditional independence. -/
theorem native_ordered_fibre_expectation_eq
    {β : ℝ} (β0 : 0 ≤ β) (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n)
    (space : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val)
    (M : ℕ) (occ : Fin M ≃ P)
    (left right : ℕ → SUtwo.El) (x : SUtwo.El) (f : SUtwo.El → ℝ) (fb : BM f) :
    let update (draw : P → SUtwo.El) (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
    let dens (draw : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (update draw)
    let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
    let law (k : ℕ) := if hk : k < M then
      let j := occ ⟨k,hk⟩
      middleLinkFrameDensity β p q j.val (edge j) 1 1 else fun _ => 1
    (∫ draw, (dens draw/(∫ d,dens d ∂μ))*
      f (placedReturnWord left right M (draw ∘ occ) x) ∂μ) =
      placedReturnExpectation left right law f M x := by
  classical
  intro update dens μ law
  have eq (d : P → SUtwo.El) :
      dens d/(∫ w,dens w ∂μ) =
        ∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j) :=
    wilson_spaced_native_fibre_is_product β0 p q P edge space d
  simp_rw [eq]
  let G (v : Fin M → SUtwo.El) :=
    (∏ i : Fin M,law i (v i))*f (placedReturnWord left right M v x)
  have native (d : P → SUtwo.El) :
      (∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j))*
        f (placedReturnWord left right M (d ∘ occ) x) = G (d ∘ occ) := by
    unfold G
    congr 1
    rw [← occ.prod_comp (fun j => middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j))]
    apply Finset.prod_congr rfl
    intro i _
    simp [law,i.isLt]
  simp_rw [native]
  have eqv := measurePreserving_piCongrLeft (fun _ : P => SUtwo.probHaar) occ
  have pres := eqv.symm (MeasurableEquiv.piCongrLeft (fun _ : P => SUtwo.El) occ)
  have change := pres.integral_comp' G
  change (∫ d : P → SUtwo.El,G (d ∘ occ) ∂μ) =
      ∫ v : Fin M → SUtwo.El,G v ∂Measure.pi (fun _ : Fin M => SUtwo.probHaar) at change
  rw [change]
  apply placed_return_word_expectation left right law M f fb
  intro j hj
  let v := occ ⟨j,hj⟩
  have b := middle_link_frame_weight_bm β0 p q v.val (edge v) 1 1
  obtain ⟨C,hC⟩ := b.2
  let Z := ∫ u,middleLinkFrameWeight β p q v.val (edge v) 1 1 u ∂SUtwo.probHaar
  have lawAt : law j = fun u => middleLinkFrameWeight β p q v.val (edge v) 1 1 u/Z := by
    simp only [law,dif_pos hj]
    rfl
  rw [lawAt]
  refine ⟨b.1.div_const Z,C/|Z|,fun u => ?_⟩
  rw [abs_div]
  exact div_le_div_of_nonneg_right (hC u) (abs_nonneg _)

/-- A normalized fibre of the actual stationary history contracts
the centered full ordered read at the Perron rate. The held pieces
can contain arbitrary exterior native links and have arbitrary
holonomy. The estimate is pointwise in that frozen history. -/
theorem native_ordered_fibre_perron_bound {lambda b B R : ℝ}
    (expands : 1 < lambda) (b0 : 0 < b) (B0 : 0 < B) (R0 : 0 < R) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ {a : Axis} {n : Side} {N : ℕ}, 3 ≤ n.val →
        ∀ (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
          (P : Finset (Fin N)) (edge : P → Tile a n),
          (∀ j : P, j.val.val+1 < N) →
          (∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) →
          ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
          ∀ (occ : Fin (M+1) ≃ P) (left right : ℕ → SUtwo.El)
            (x : SUtwo.El) (f : SUtwo.El → ℝ), BM f →
            (∫ u,f u ∂SUtwo.probHaar) = 0 →
            let update (draw : P → SUtwo.El) (j : Fin N) :=
              if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
            let dens (draw : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (update draw)
            let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
            (∫ draw,(dens draw/(∫ d,dens d ∂μ))*
              f (placedReturnWord left right (M+1) (draw ∘ occ) x) ∂μ)^2 ≤
              Real.exp (-R*((m:ℝ)+1))*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
  obtain ⟨depth,block⟩ := placed_return_perron_pointwise expands b0 B0 R0
  refine ⟨depth,fun m hm β β0 slope a n N hn p q P edge room space M many occ left right x f fb zero => ?_⟩
  intro update dens μ
  have read := native_ordered_fibre_expectation_eq β0 p q P edge space (M+1) occ left right x f fb
  rw [read]
  apply block m hm β β0 slope M many left right _ f fb zero _ x
  intro k hk
  let j := occ ⟨k,Nat.lt_succ_of_le hk⟩
  have native := native_buffered_return_draw_law hn β0 p q j.val (room j) (edge j) 1 1
  simpa only [dif_pos (Nat.lt_succ_of_le hk)] using native

private theorem travel_eq_on_frozen_reads {U V : Config SUtwo n}
    (base : Site n) (word : Walk) (hold : ∀ e ∈ returnReadLinks base word, U e = V e) :
    travel U base word = travel V base word := by
  induction word generalizing base with
  | nil => rfl
  | cons d w ih =>
    have eq := hold (d.used base) (List.mem_cons_self ..)
    have tail := ih (base+d.vec) (fun e h => hold e (List.mem_cons_of_mem _ h))
    simp only [travel,tail,Step.read]
    split <;> rw [eq]

/-- Split the literal walk immediately before each licensed positive
pivot. Held words keep their actual directions and their values. -/
def returnWalkWithPivots (pieces : ℕ → Walk) (dir : ℕ → Axis) : ℕ → Walk
  | 0 => []
  | j+1 => pieces j ++ posDir (dir j) :: returnWalkWithPivots pieces dir j

/-- Starting points of the actual held pieces in the same ordering
as the native fibre expectation. -/
def returnPieceBase (pieces : ℕ → Walk) (dir : ℕ → Axis) :
    (M : ℕ) → Site n → Fin M → Site n
  | 0, _, j => Fin.elim0 j
  | j+1, x, i =>
      Fin.lastCases x
        (fun k => returnPieceBase pieces dir j (stop x (pieces j) + step (dir j)) k) i

/-- Passing through the complete walk agrees with the ordered
conditional product, including every frozen gap between pivots. -/
theorem return_walk_with_pivots_eq_product
    (pieces : ℕ → Walk) (dir : ℕ → Axis) (M : ℕ) (base : Site n)
    (U V : Config SUtwo n) (left : ℕ → SUtwo.El) (draw : Fin M → SUtwo.El)
    (retained : ∀ i : Fin M, ∀ e ∈ returnReadLinks (returnPieceBase pieces dir M base i) (pieces i),
      V e = U e)
    (gapEq : ∀ i : Fin M, left i = travel U (returnPieceBase pieces dir M base i) (pieces i))
    (drawEq : ∀ i : Fin M,
      V (stop (returnPieceBase pieces dir M base i) (pieces i),dir i) = draw i) :
    travel V base (returnWalkWithPivots pieces dir M) =
      placedReturnWord left (fun _ => 1) M draw 1 := by
  have carry (M : ℕ) (base : Site n) (draw : Fin M → SUtwo.El) (x : SUtwo.El)
      (hold : ∀ i : Fin M, ∀ e ∈ returnReadLinks (returnPieceBase pieces dir M base i) (pieces i),
        V e = U e)
      (gapEq : ∀ i : Fin M, left i = travel U (returnPieceBase pieces dir M base i) (pieces i))
      (drawEq : ∀ i : Fin M,
        V (stop (returnPieceBase pieces dir M base i) (pieces i),dir i) = draw i) :
      x*travel V base (returnWalkWithPivots pieces dir M) =
        placedReturnWord left (fun _ => 1) M draw x := by
    induction M generalizing base x with
    | zero => simp [returnWalkWithPivots,placedReturnWord,travel]
    | succ M ih =>
      let b := stop base (pieces M)
      let next := b+step (dir M)
      have held := travel_eq_on_frozen_reads (U := V) (V := U) base (pieces M)
        (by simpa only [Fin.val_last,returnPieceBase,Fin.lastCases_last] using hold (Fin.last M))
      have gap := gapEq (Fin.last M)
      have head := drawEq (Fin.last M)
      simp only [Fin.val_last,returnPieceBase,Fin.lastCases_last] at gap head
      have inner := ih next (fun i => draw i.castSucc) (x*left M*draw (Fin.last M))
        (fun i => by simpa only [Fin.val_castSucc,returnPieceBase,Fin.lastCases_castSucc,b,next] using hold i.castSucc)
        (fun i => by simpa only [Fin.val_castSucc,returnPieceBase,Fin.lastCases_castSucc,b,next] using gapEq i.castSucc)
        (fun i => by simpa only [Fin.val_castSucc,returnPieceBase,Fin.lastCases_castSucc,b,next] using drawEq i.castSucc)
      simp only [returnWalkWithPivots,travel_append,travel,Step.vec_pos,placedReturnWord,mul_one,
        held,← gap]
      rw [← inner]
      change x*(left M*((posDir (dir M)).read V b*travel V next
        (returnWalkWithPivots pieces dir M))) = _
      have value : (posDir (dir M)).read V b = draw (Fin.last M) := head
      rw [value]
      simp only [b,next,mul_assoc]
  simpa only [one_mul] using carry M base draw 1 retained gapEq drawEq

private def nativeFibrePivotAddress {P : Finset (Fin N)} (edge : P → Tile a n) (i : P) :
    Edge (Site n) :=
  (plane a ((i.val.val+1:ℕ):Per n) (edge i).1,(edge i).2.val)

private theorem native_fibre_field_at_pivot
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n) (i : P)
    (inside : i.val.val+1 < n.val) (draw : P → SUtwo.El) :
    let update (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
    stationaryHistoryTorusField p update (nativeFibrePivotAddress edge i) = draw i := by
  classical
  intro update
  unfold nativeFibrePivotAddress stationaryHistoryTorusField
  rw [chain_space,ZMod.val_natCast_of_lt inside]
  have bound : i.val.val+1 < N+1 := Nat.succ_lt_succ i.val.isLt
  simp only [dif_pos bound]
  change (update i.val) (edge i) = draw i
  simp [update,i.property]

private theorem native_fibre_field_retains_other_links
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n)
    (draw : P → SUtwo.El) (l : Edge (Site n))
    (outside : ∀ i : P, l ≠ nativeFibrePivotAddress edge i) :
    let update (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
    stationaryHistoryTorusField p update l = stationaryHistoryTorusField p q l := by
  classical
  intro update
  rcases l with ⟨x,d⟩
  by_cases dir : d = a
  · simp [stationaryHistoryTorusField,chain,dir]
  · simp only [stationaryHistoryTorusField,chain,dif_neg dir]
    by_cases t : (x a).val < N+1
    · simp only [dif_pos t]
      obtain ⟨i,hi⟩ : ∃ i : Fin (N+1), i.val = (x a).val := ⟨⟨_,t⟩,rfl⟩
      have ie : (⟨(x a).val,t⟩ : Fin (N+1)) = i := Fin.ext hi.symm
      rw [ie]
      induction i using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ]
        change (update j) (drop a x,⟨d,dir⟩) = q j (drop a x,⟨d,dir⟩)
        by_cases on : j ∈ P
        · let i : P := ⟨j,on⟩
          have spatial : (drop a x,⟨d,dir⟩) ≠ edge i := by
            intro eq
            apply outside i
            have time : x a = ((j.val+1:ℕ):Per n) := by
              rw [← ZMod.natCast_zmod_val (x a), ← hi]
              rfl
            have hx : drop a x = (edge i).1 := congrArg Prod.fst eq
            have hd : d = (edge i).2.val := congrArg (fun e : Tile a n => e.2.val) eq
            unfold nativeFibrePivotAddress
            exact Prod.ext (by rw [← plane_from a x,time,hx]) hd
          rw [show update j = Function.update (q j) (edge i) (draw i) by simp [update,on,i]]
          exact Function.update_of_ne spatial _ _
        · simp [update,on]
    · simp [t]

set_option maxHeartbeats 1300000 in
/-- The native Perron estimate for a literal Wilson walk. The
frozen pieces may read the entire exterior. Only their avoidance
of the selected pivot addresses is required. -/
theorem native_ordered_walk_conditional_decay {lambda b B R : ℝ}
    (expands : 1 < lambda) (b0 : 0 < b) (B0 : 0 < B) (R0 : 0 < R) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ {a : Axis} {n : Side} {N : ℕ}, 3 ≤ n.val →
        ∀ (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
          (P : Finset (Fin N)) (edge : P → Tile a n),
          (∀ j : P, j.val.val+1 < N ∧ j.val.val+1 < n.val) →
          (∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) →
          ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
          ∀ (occ : Fin (M+1) ≃ P) (pieces : ℕ → Walk) (dir : ℕ → Axis) (base : Site n),
            (∀ i : Fin (M+1),
              (stop (returnPieceBase pieces dir (M+1) base i) (pieces i),dir i) =
                nativeFibrePivotAddress edge (occ i)) →
            (∀ i : Fin (M+1), ∀ l ∈ returnReadLinks (returnPieceBase pieces dir (M+1) base i) (pieces i),
              ∀ j : P, l ≠ nativeFibrePivotAddress edge j) →
            ∀ (f : SUtwo.El → ℝ), BM f →
              (∫ u,f u ∂SUtwo.probHaar) = 0 →
              let update (draw : P → SUtwo.El) (j : Fin N) :=
                if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
              let dens (draw : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (update draw)
              let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
              (∫ draw,(dens draw/(∫ d,dens d ∂μ))*
                f (travel (stationaryHistoryTorusField p (update draw)) base
                  (returnWalkWithPivots pieces dir (M+1))) ∂μ)^2 ≤
                Real.exp (-R*((m:ℝ)+1))*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
  classical
  obtain ⟨depth,block⟩ := native_ordered_fibre_perron_bound expands b0 B0 R0
  refine ⟨depth,fun m hm β β0 slope a n N hn p q P edge room space M many occ pieces dir base
    licensed frozen f fb centered => ?_⟩
  intro update dens μ
  let left (i : ℕ) := if hi : i < M+1 then
    travel (stationaryHistoryTorusField p q) (returnPieceBase pieces dir (M+1) base ⟨i,hi⟩) (pieces i) else 1
  have word (draw : P → SUtwo.El) :
      travel (stationaryHistoryTorusField p (update draw)) base (returnWalkWithPivots pieces dir (M+1)) =
        placedReturnWord left (fun _ => 1) (M+1) (draw ∘ occ) 1 := by
    apply return_walk_with_pivots_eq_product pieces dir (M+1) base (stationaryHistoryTorusField p q)
    · intro i l hl
      exact native_fibre_field_retains_other_links p q P edge draw l (frozen i l hl)
    · intro i
      simp only [left,dif_pos i.isLt]
    · intro i
      rw [licensed i]
      exact native_fibre_field_at_pivot p q P edge (occ i) (room (occ i)).2 draw
  simp_rw [word]
  exact block m hm β β0 slope hn p q P edge (fun j => (room j).1)
    space M many occ left (fun _ => 1) 1 f fb centered


private theorem product_density_read_difference {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d e f g : X → ℝ)
    (db : BM d) (eb : BM e) (fb : BM f) (gb : BM g)
    (dm : ∫ u,d u ∂μ = 1) (em : ∫ u,e u ∂μ = 1) :
    (∫ z : X × X,d z.1*e z.2*(f z.1-g z.2) ∂μ.prod μ) =
      (∫ u,d u*f u ∂μ)-(∫ u,e u*g u ∂μ) := by
  have I : Integrable (fun z : X × X => (d z.1*f z.1)*e z.2) (μ.prod μ) :=
    ((Replica.bm_comp (db.mul fb) measurable_fst).mul
      (Replica.bm_comp eb measurable_snd)).int
  have J : Integrable (fun z : X × X => d z.1*(e z.2*g z.2)) (μ.prod μ) :=
    ((Replica.bm_comp db measurable_fst).mul
      (Replica.bm_comp (eb.mul gb) measurable_snd)).int
  simp_rw [show ∀ z : X × X,d z.1*e z.2*(f z.1-g z.2) =
    (d z.1*f z.1)*e z.2-d z.1*(e z.2*g z.2) by intro z; ring]
  rw [integral_sub I J,integral_prod_mul (fun u => d u*f u) e,
    integral_prod_mul d (fun u => e u*g u),dm,em,one_mul,mul_one]

/-- The signed pair read on the original surviving Wilson fibre.
Every intervening ordered factor is kept in the return coordinate.
The earlier survivor is the weight of the actual native sweep. -/
theorem native_surviving_return_fibre_signed_decay {lambda b B R : ℝ}
    (expands : 1 < lambda) (b0 : 0 < b) (B0 : 0 < B) (R0 : 0 < R) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ {a : Axis} {n : Side} {N : ℕ}, 3 ≤ n.val →
        ∀ (held seed : Finset (PinnedLink N a n))
          (U : ShellInteriorField held → Thread SUtwo a n) (k : ℕ)
          (z : PairedHistory N a n) (P : Finset (Fin N)) (edge : P → Tile a n),
          (∀ j : P, j.val.val+1 < N) →
          (∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) →
          (∀ j : P, (j.val.succ,edge j) ∉ held ∪ pinnedContourLayers seed k) →
          0 < nativeRepairSurvivor β held seed U (fun _ => 1) k z →
          ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
          ∀ (occ : Fin (M+1) ≃ P) (l₁ r₁ l₂ r₂ : ℕ → SUtwo.El)
            (x₁ x₂ : SUtwo.El) (f : SUtwo.El → ℝ), BM f →
            (∫ u,f u ∂SUtwo.probHaar) = 0 →
            let update (q : Fin N → Leaf SUtwo a n) (draw : P → SUtwo.El) (j : Fin N) :=
              if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
            let q₁ (j : Fin N) := (z.2 j).1
            let q₂ (j : Fin N) := (z.2 j).2
            let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
            let history (x : (P → SUtwo.El) × (P → SUtwo.El)) : PairedHistory N a n :=
              (z.1,fun j => (update q₁ x.1 j,update q₂ x.2 j))
            let dens (x : (P → SUtwo.El) × (P → SUtwo.El)) :=
              nativeRepairSurvivor β held seed U (fun _ => 1) k (history x)*
                wilsonHistoryDensity (wilsonDirectPairRow β) z.1 (history x).2
            let H₁ (v : P → SUtwo.El) := f (placedReturnWord l₁ r₁ (M+1) (v ∘ occ) x₁)
            let H₂ (v : P → SUtwo.El) := f (placedReturnWord l₂ r₂ (M+1) (v ∘ occ) x₂)
            (∫ draw,(dens draw/(∫ d,dens d ∂μ.prod μ))*(H₁ draw.1-H₂ draw.2) ∂μ.prod μ)^2 ≤
              4*Real.exp (-R*((m:ℝ)+1))*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
  obtain ⟨depth,block⟩ := native_ordered_fibre_perron_bound expands b0 B0 R0
  refine ⟨depth,fun m hm β β0 slope a n N hn held seed U k z P edge room space fresh live
    M many occ l₁ r₁ l₂ r₂ x₁ x₂ f fb centered => ?_⟩
  classical
  intro update q₁ q₂ μ history dens H₁ H₂
  let p₁ (j : P) := middleLinkFrameDensity β z.1.1 q₁ j.val (edge j) 1 1
  let p₂ (j : P) := middleLinkFrameDensity β z.1.2 q₂ j.val (edge j) 1 1
  let D₁ (v : P → SUtwo.El) := ∏ j : P,p₁ j (v j)
  let D₂ (v : P → SUtwo.El) := ∏ j : P,p₂ j (v j)
  have factor (x : (P → SUtwo.El) × (P → SUtwo.El)) :
      dens x/(∫ d,dens d ∂μ.prod μ) = D₁ x.1*D₂ x.2 :=
    native_fresh_survivor_fibre_is_product β0 held seed U k z P edge fresh space live x
  have law₁ (j : P) := native_buffered_return_draw_law hn β0 z.1.1 q₁ j.val (room j) (edge j) 1 1
  have law₂ (j : P) := native_buffered_return_draw_law hn β0 z.1.2 q₂ j.val (room j) (edge j) 1 1
  have prodBM (p : P → SUtwo.El → ℝ) (given : ∀ j, BM (p j)) :
      BM (fun v : P → SUtwo.El => ∏ j,p j (v j)) := by
    choose cap hc using fun j => (given j).2
    refine ⟨Finset.measurable_prod _ (fun j _ => (given j).1.comp (measurable_pi_apply j)),
      ∏ j,cap j,fun v => ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hc j (v j))
  have prodMass (p : P → SUtwo.El → ℝ) (given : ∀ j, (∫ u,p j u ∂SUtwo.probHaar) = 1) :
      (∫ v : P → SUtwo.El, ∏ j,p j (v j) ∂μ) = 1 := by
    simp_rw [μ,integral_fintype_prod_eq_prod,given,Finset.prod_const_one]
  have readBM (l r : ℕ → SUtwo.El) (x : SUtwo.El) :
      BM (fun v : P → SUtwo.El => f (placedReturnWord l r (M+1) (v ∘ occ) x)) := by
    have pair : Measurable (fun v : P → SUtwo.El => (x,v ∘ occ)) :=
      measurable_const.prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (occ j))
    exact Replica.bm_comp fb ((placed_return_word_measurable l r (M+1)).comp pair)
  have d₁B := prodBM p₁ (fun j => (law₁ j).1)
  have d₂B := prodBM p₂ (fun j => (law₂ j).1)
  have d₁mass := prodMass p₁ (fun j => (law₁ j).2.2.1)
  have d₂mass := prodMass p₂ (fun j => (law₂ j).2.2.1)
  have realQuant := product_density_read_difference μ D₁ D₂ H₁ H₂ d₁B d₂B
    (readBM l₁ r₁ x₁) (readBM l₂ r₂ x₂) d₁mass d₂mass
  have single (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
      (l r : ℕ → SUtwo.El) (x : SUtwo.El) :
      (∫ draw : P → SUtwo.El,(∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (draw j))*
        f (placedReturnWord l r (M+1) (draw ∘ occ) x) ∂μ)^2 ≤
        Real.exp (-R*((m:ℝ)+1))*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
    have bound := block m hm β β0 slope hn p q P edge room space M many occ l r x f fb centered
    simp_rw [wilson_spaced_native_fibre_is_product β0 p q P edge space] at bound
    exact bound
  simp_rw [factor,realQuant]
  have t₁ := single z.1.1 q₁ l₁ r₁ x₁
  have t₂ := single z.1.2 q₂ l₂ r₂ x₂
  change (∫ u,D₁ u*H₁ u ∂μ)^2 ≤ _ at t₁
  change (∫ u,D₂ u*H₂ u ∂μ)^2 ≤ _ at t₂
  nlinarith only [t₁,t₂,sq_nonneg ((∫ u,D₁ u*H₁ u ∂μ)+(∫ u,D₂ u*H₂ u ∂μ))]


/-- A bound for every centered read of two returned laws gives a
common submeasure of the returned laws themselves. -/
theorem returned_common_of_centered_tests
    (μ ν : Measure SUtwo.El) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {err : ℝ} (e0 : 0 ≤ err)
    (test : ∀ (α : Measure SUtwo.El), α = μ ∨ α = ν →
      ∀ f : SUtwo.El → ℝ, BM f → (∫ u,f u ∂SUtwo.probHaar) = 0 →
        (∫ u,f u ∂α)^2 ≤ err^2*(∫ u,(f u)^2 ∂SUtwo.probHaar)) :
    ENNReal.ofReal (1-2*err) ≤ (μ ⊓ ν) Set.univ := by
  let η := SUtwo.probHaar
  have lower (α : Measure SUtwo.El) [IsProbabilityMeasure α] (alt : α = μ ∨ α = ν)
      (s : Set SUtwo.El) : η.real s-err ≤ α.real s := by
    let t := toMeasurable α s
    have tm : MeasurableSet t := measurableSet_toMeasurable ..
    have tEq : α.real t = α.real s := by
      unfold Measure.real t
      rw [measure_toMeasurable]
    let f (u : SUtwo.El) : ℝ := t.indicator (fun _ => 1) u-η.real t
    have η0 : 0 ≤ η.real t := ENNReal.toReal_nonneg
    have η1 : η.real t ≤ 1 := (measureReal_mono (μ := η) (subset_univ t)).trans_eq probReal_univ
    have cap (u : SUtwo.El) : |f u| ≤ 1 := by
      by_cases mem : u ∈ t
      · rw [show f u = 1-η.real t by simp [f,mem],abs_of_nonneg (sub_nonneg.mpr η1)]
        linarith only [η0]
      · rw [show f u = -η.real t by simp [f,mem],abs_neg,abs_of_nonneg η0]
        exact η1
    have fb : BM f := ⟨(measurable_const.indicator tm).sub measurable_const,1,cap⟩
    have mean (ν₀ : Measure SUtwo.El) [IsProbabilityMeasure ν₀] :
        (∫ u,f u ∂ν₀) = ν₀.real t-η.real t := by
      unfold f
      rw [integral_sub ((integrable_const _).indicator tm) (integrable_const _),
        integral_indicator tm,setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one]
    have f0 : (∫ u,f u ∂η) = 0 := by rw [mean,sub_self]
    have norm : (∫ u,(f u)^2 ∂η) ≤ 1 := by
      have sqB : BM (fun u => (f u)^2) := by simpa only [pow_two] using fb.mul fb
      have raw := integral_mono (μ := η) sqB.int (integrable_const (1:ℝ)) fun u => by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (cap u) 2
      simpa only [integral_const,probReal_univ,one_smul] using raw
    have compare := (test α alt f fb f0).trans (mul_le_of_le_one_right (sq_nonneg err) norm)
    rw [mean] at compare
    have low : η.real t-err ≤ α.real t := by
      by_contra! h
      have ps := mul_pos (show 0 < η.real t-α.real t-err by linarith)
        (show 0 < η.real t-α.real t+err by linarith)
      nlinarith only [ps,compare]
    exact (sub_le_sub_right (measureReal_mono (μ := η) (subset_toMeasurable α s)) _).trans (tEq ▸ low)
  rw [Measure.inf_apply MeasurableSet.univ]
  apply le_sInf
  rintro _ ⟨t,rfl⟩
  rw [Set.inter_univ,Set.inter_univ]
  have whole : 1 ≤ η.real t+η.real tᶜ := by
    have u := measureReal_union_le (μ := η) t tᶜ
    rwa [Set.union_compl_self,probReal_univ] at u
  have h : 1-2*err ≤ μ.real t+ν.real tᶜ := by
    linarith only [whole,lower μ (Or.inl rfl) t,lower ν (Or.inr rfl) tᶜ]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (by rw [ENNReal.ofReal_add (measureReal_nonneg (μ := μ)) (measureReal_nonneg (μ := ν)),
      ofReal_measureReal,ofReal_measureReal])

/-- Push the actual normalized native factor law to its ordered
return value. The separated-fibre identity identifies the factors
with the original history likelihood. -/
def nativeOrderedReturnLaw (β : ℝ) (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n) (M : ℕ) (occ : Fin M ≃ P)
    (l r : ℕ → SUtwo.El) (x : SUtwo.El) : Measure SUtwo.El :=
  ((Measure.pi (fun _ : P => SUtwo.probHaar)).withDensity (fun d =>
    ENNReal.ofReal (∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j)))).map
      (fun d => placedReturnWord l r M (d ∘ occ) x)

private theorem native_ordered_return_law_stats (hn : 3 ≤ n.val) {β : ℝ} (β0 : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n) (room : ∀ j : P, j.val.val+1 < N)
    (M : ℕ) (occ : Fin M ≃ P) (l r : ℕ → SUtwo.El) (x : SUtwo.El) :
    let μ := nativeOrderedReturnLaw β p q P edge M occ l r x
    IsProbabilityMeasure μ ∧
      ∀ f : SUtwo.El → ℝ, BM f →
        (∫ u,f u ∂μ) = ∫ d : P → SUtwo.El,
          (∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j))*
            f (placedReturnWord l r M (d ∘ occ) x) ∂Measure.pi (fun _ : P => SUtwo.probHaar) := by
  classical
  intro μ
  let ref := Measure.pi (fun _ : P => SUtwo.probHaar)
  let den (j : P) := middleLinkFrameDensity β p q j.val (edge j) 1 1
  let w (d : P → SUtwo.El) := ∏ j,den j (d j)
  let read (d : P → SUtwo.El) := placedReturnWord l r M (d ∘ occ) x
  have pair : Measurable (fun d : P → SUtwo.El => (x,d ∘ occ)) :=
    measurable_const.prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (occ j))
  have readM : Measurable read := (placed_return_word_measurable l r M).comp pair
  have facts (j : P) := native_buffered_return_draw_law hn β0 p q j.val (room j) (edge j) 1 1
  have wb : BM w := by
    choose cap hc using fun j => (facts j).1.2
    refine ⟨Finset.measurable_prod _ (fun j _ => (facts j).1.1.comp (measurable_pi_apply j)),
      ∏ j,cap j,fun v => ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hc j (v j))
  have w0 (d : P → SUtwo.El) : 0 ≤ w d :=
    Finset.prod_nonneg fun j _ => (facts j).2.1 (d j)
  have mass : (∫ v,w v ∂ref) = 1 := by
    unfold w ref
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun j _ => (facts j).2.2.1
  let weighted := ref.withDensity fun d => ENNReal.ofReal (w d)
  have prob : IsProbabilityMeasure weighted := by
    constructor
    change (ref.withDensity fun d => ENNReal.ofReal (w d)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal wb.int (Eventually.of_forall w0),mass,ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure weighted := prob
  have same : μ = weighted.map read := rfl
  refine ⟨by rw [same]; exact Measure.isProbabilityMeasure_map readM.aemeasurable,fun f fb => ?_⟩
  rw [same,integral_map readM.aemeasurable fb.1.aestronglyMeasurable]
  change (∫ d,f (read d) ∂ref.withDensity (fun d => ENNReal.ofReal (w d))) = _
  rw [integral_withDensity_eq_integral_toReal_smul wb.1.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w0 _),smul_eq_mul]
  rfl

/-- The accepted common mass on the returned holonomy persists
through the entire ordered word. All frozen pieces and both
initial holonomies can be different. -/
theorem native_ordered_returns_common_on_perron_clock {lambda b B R : ℝ}
    (expands : 1 < lambda) (b0 : 0 < b) (B0 : 0 < B) (R0 : 0 < R) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 0 ≤ β → β ≤ B*((m:ℝ)+1) →
      ∀ {a : Axis} {n : Side} {N : ℕ}, 3 ≤ n.val →
      ∀ (P : Finset (Fin N)) (edge : P → Tile a n),
        (∀ j : P, j.val.val+1 < N) →
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val) →
        ∀ M : ℕ, b*lambda^m ≤ (M:ℝ) →
        ∀ (occ : Fin (M+1) ≃ P)
          (p₁ p₂ : Leaf SUtwo a n) (q₁ q₂ : Fin N → Leaf SUtwo a n)
          (l₁ r₁ l₂ r₂ : ℕ → SUtwo.El) (x₁ x₂ : SUtwo.El),
        let μ := nativeOrderedReturnLaw β p₁ q₁ P edge (M+1) occ l₁ r₁ x₁
        let ν := nativeOrderedReturnLaw β p₂ q₂ P edge (M+1) occ l₂ r₂ x₂
        ENNReal.ofReal (1-2*Real.exp (-(R*((m:ℝ)+1))/2)) ≤ (μ ⊓ ν) Set.univ := by
  obtain ⟨depth,block⟩ := native_ordered_fibre_perron_bound expands b0 B0 R0
  refine ⟨depth,fun m hm β β0 slope a n N hn P edge room space M many
    occ p₁ p₂ q₁ q₂ l₁ r₁ l₂ r₂ x₁ x₂ => ?_⟩
  intro μ ν
  obtain ⟨prob₁,read₁⟩ := native_ordered_return_law_stats hn β0 p₁ q₁ P edge room (M+1) occ l₁ r₁ x₁
  obtain ⟨prob₂,read₂⟩ := native_ordered_return_law_stats hn β0 p₂ q₂ P edge room (M+1) occ l₂ r₂ x₂
  let _ : IsProbabilityMeasure μ := prob₁
  let _ : IsProbabilityMeasure ν := prob₂
  apply returned_common_of_centered_tests μ ν (Real.exp_nonneg _)
  intro α alt f fb centered
  rw [← Real.exp_nat_mul]
  have scalar : ((2:ℕ):ℝ)*(-(R*((m:ℝ)+1))/2) = -R*((m:ℝ)+1) := by push_cast; ring
  rw [scalar]
  have each (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
      (l r : ℕ → SUtwo.El) (x : SUtwo.El) :
      (∫ u,f u ∂nativeOrderedReturnLaw β p q P edge (M+1) occ l r x)^2 ≤
        Real.exp (-R*((m:ℝ)+1))*(∫ u,(f u)^2 ∂SUtwo.probHaar) := by
    have h := block m hm β β0 slope hn p q P edge room space M many occ l r x f fb centered
    have out := (native_ordered_return_law_stats hn β0 p q P edge room (M+1) occ l r x).2 f fb
    rw [out]
    simp_rw [wilson_spaced_native_fibre_is_product β0 p q P edge space] at h
    exact h
  rcases alt with rfl|rfl
  · exact each p₁ q₁ l₁ r₁ x₁
  · exact each p₂ q₂ l₂ r₂ x₂

/-- The common-mass law is the pushforward of the original
normalized fibre by the literal Wilson walk. Every omitted pivot
slot is a held piece of that walk. -/
theorem native_ordered_return_law_eq_recorded_walk {β : ℝ} (β0 : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (P : Finset (Fin N)) (edge : P → Tile a n) (inside : ∀ j : P, j.val.val+1 < n.val)
    (space : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.val+1 < j.val ∨ j.val+1 < i.val)
    (M : ℕ) (occ : Fin M ≃ P) (pieces : ℕ → Walk) (dir : ℕ → Axis) (base : Site n)
    (licensed : ∀ i : Fin M,
      (stop (returnPieceBase pieces dir M base i) (pieces i),dir i) =
        nativeFibrePivotAddress edge (occ i))
    (frozen : ∀ i : Fin M, ∀ l ∈ returnReadLinks (returnPieceBase pieces dir M base i) (pieces i),
      ∀ j : P, l ≠ nativeFibrePivotAddress edge j) :
    let left (i : ℕ) := if hi : i < M then
      travel (stationaryHistoryTorusField p q) (returnPieceBase pieces dir M base ⟨i,hi⟩) (pieces i) else 1
    let update (draw : P → SUtwo.El) (j : Fin N) :=
      if h : j ∈ P then Function.update (q j) (edge ⟨j,h⟩) (draw ⟨j,h⟩) else q j
    let dens (draw : P → SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (update draw)
    let μ := Measure.pi (fun _ : P => SUtwo.probHaar)
    nativeOrderedReturnLaw β p q P edge M occ left (fun _ => 1) 1 =
      (μ.withDensity (fun draw => ENNReal.ofReal (dens draw/(∫ d,dens d ∂μ)))).map
        (fun draw => travel (stationaryHistoryTorusField p (update draw)) base
          (returnWalkWithPivots pieces dir M)) := by
  classical
  intro left update dens μ
  have exactLaw (d : P → SUtwo.El) :
      dens d/(∫ w,dens w ∂μ) =
        ∏ j : P,middleLinkFrameDensity β p q j.val (edge j) 1 1 (d j) :=
    wilson_spaced_native_fibre_is_product β0 p q P edge space d
  have exactRead (draw : P → SUtwo.El) :
      travel (stationaryHistoryTorusField p (update draw)) base (returnWalkWithPivots pieces dir M) =
        placedReturnWord left (fun _ => 1) M (draw ∘ occ) 1 := by
    apply return_walk_with_pivots_eq_product pieces dir M base (stationaryHistoryTorusField p q)
    · intro i l hl
      exact native_fibre_field_retains_other_links p q P edge draw l (frozen i l hl)
    · intro i
      simp only [left,dif_pos i.isLt]
    · intro i
      rw [licensed i]
      exact native_fibre_field_at_pivot p q P edge (occ i) (inside (occ i)) draw
  simp_rw [exactLaw,exactRead]
  rfl

end
end Foundations.Substitutions.WilsonTick

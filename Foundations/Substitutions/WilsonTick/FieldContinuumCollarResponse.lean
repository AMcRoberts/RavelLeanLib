import Foundations.Substitutions.WilsonTick.FieldContinuumCollarSweep

/-!
A signed read on a shared Wilson collar. The two likelihoods are
subtracted on the same draw history before the square is taken.
The conditional entropies pay for the comparison against a single
variance of the whole readout.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin
open scoped ENNReal

noncomputable section

private theorem Doeblin.BM.integrable_finite {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : BM f) : Integrable f μ := by
  obtain ⟨hm,K,hK⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable K
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hK x)

private theorem add_bm {X : Type*} [MeasurableSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨F, hF⟩ := hf.2
  obtain ⟨G, hG⟩ := hg.2
  exact ⟨hf.1.add hg.1, F+G, fun x => (abs_add_le _ _).trans (add_le_add (hF x) (hG x))⟩

private theorem sq_bm {X : Type*} [MeasurableSpace X] [Nonempty X] {f : X → ℝ}
    (hf : BM f) : BM (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

private theorem sqrt_bm {X : Type*} [MeasurableSpace X] [Nonempty X] {f : X → ℝ} (hf : BM f) :
    BM (fun x => Real.sqrt (f x)) := by
  obtain ⟨F, hF⟩ := hf.2
  exact ⟨hf.1.sqrt, Real.sqrt F, fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hF x))⟩

private theorem integral_mul_sq_le {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {u v : X → ℝ} (hu : BM u) (hv : BM v) :
    (∫ x, u x * v x ∂μ)^2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  let A := ∫ x, u x ^ 2 ∂μ
  let B := ∫ x, u x * v x ∂μ
  let C := ∫ x, v x ^ 2 ∂μ
  have quad (t : ℝ) : 0 ≤ A * (t * t) + (2*B)*t + C := by
    have point (x : X) : (t*u x+v x)^2 =
        t^2*(u x)^2 + (2*t)*(u x*v x) + (v x)^2 := by ring
    have e : 0 ≤ ∫ x, (t*u x+v x)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (t*u x+v x))
    simp_rw [point] at e
    rw [integral_add (f := fun x => t^2*u x^2+(2*t)*(u x*v x))
      (((sq_bm hu).integrable_finite.const_mul (t^2)).add ((hu.mul hv).integrable_finite.const_mul (2*t)))
      (sq_bm hv).integrable_finite,
      integral_add ((sq_bm hu).integrable_finite.const_mul (t^2)) ((hu.mul hv).integrable_finite.const_mul (2*t)),
      integral_const_mul, integral_const_mul] at e
    change 0 ≤ t^2*A + (2*t)*B + C at e
    linarith only [e]
  have h := discrim_le_zero quad
  unfold discrim at h
  change B^2 ≤ A*C
  nlinarith only [h]

private theorem hellinger_sq_le_log (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt p-Real.sqrt q)^2 ≤ p*Real.log (p/q)-p+q := by
  let u := Real.sqrt p
  let v := Real.sqrt q
  have u0 : 0 < u := Real.sqrt_pos_of_pos hp
  have v0 : 0 < v := Real.sqrt_pos_of_pos hq
  have up : u^2 = p := Real.sq_sqrt hp.le
  have vq : v^2 = q := Real.sq_sqrt hq.le
  have ratio : Real.log (p/q) = -2*Real.log (v/u) := by
    rw [← up,← vq,Real.log_div (pow_ne_zero _ u0.ne') (pow_ne_zero _ v0.ne'),
      Real.log_pow,Real.log_pow,Real.log_div v0.ne' u0.ne']
    ring
  have log := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos v0 u0)) (show 0 ≤ 2*p by positivity)
  have e : (2*p)*(v/u-1) = 2*u*v-2*p := by
    field_simp [u0.ne']
    rw [← up]
    ring
  rw [e] at log
  change (u-v)^2 ≤ p*Real.log (p/q)-p+q
  rw [ratio]
  nlinarith only [log,up,vq]

/-- Equal masses let the common part of the two histories cancel.
The remaining signed read is paid once by the full readout square
and the one-sided log likelihood of the first history. -/
theorem signed_collar_read_square_le_entropy {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {p q f : X → ℝ}
    (hp : BM p) (hq : BM q) (hf : BM f)
    (hlog : BM (fun x => Real.log (p x/q x)))
    (pp : ∀ x, 0 < p x) (qp : ∀ x, 0 < q x)
    (mass : (∫ x, p x ∂μ) = ∫ x, q x ∂μ) (c : ℝ) :
    ((∫ x,p x*f x ∂μ) - ∫ x,q x*f x ∂μ)^2 ≤
      2*(∫ x,p x*Real.log (p x/q x) ∂μ) *
        ∫ x,(p x+q x)*(f x-c)^2 ∂μ := by
  let g := fun x => f x-c
  let u := fun x => Real.sqrt (p x)-Real.sqrt (q x)
  let v := fun x => (Real.sqrt (p x)+Real.sqrt (q x))*g x
  let D := ∫ x,p x*Real.log (p x/q x) ∂μ
  let V := ∫ x,(p x+q x)*(f x-c)^2 ∂μ
  have gb : BM g := hf.sub (BM.const c)
  have ub : BM u := (sqrt_bm hp).sub (sqrt_bm hq)
  have vb : BM v := (add_bm (sqrt_bm hp) (sqrt_bm hq)).mul gb
  have eq (x : X) : u x*v x = p x*f x - q x*f x - (p x-q x)*c := by
    calc
      _ = ((Real.sqrt (p x))^2-(Real.sqrt (q x))^2)*g x := by dsimp [u,v]; ring
      _ = _ := by rw [Real.sq_sqrt (pp x).le,Real.sq_sqrt (qp x).le]; dsimp [g]; ring
  have collapse : (∫ x,u x*v x ∂μ) = (∫ x,p x*f x ∂μ) - ∫ x,q x*f x ∂μ := by
    simp_rw [eq]
    rw [integral_sub (f := fun x => p x*f x-q x*f x)
      ((hp.mul hf).integrable_finite.sub (hq.mul hf).integrable_finite) ((hp.sub hq).integrable_finite.mul_const _),
      integral_sub (hp.mul hf).integrable_finite (hq.mul hf).integrable_finite,
      integral_mul_const,integral_sub hp.integrable_finite hq.integrable_finite,mass,sub_self,zero_mul,sub_zero]
  have hU : (∫ x,u x ^ 2 ∂μ) ≤ D := by
    have h := integral_mono (μ := μ) (sq_bm ub).integrable_finite (((hp.mul hlog).integrable_finite.sub hp.integrable_finite).add hq.integrable_finite)
      (fun x => hellinger_sq_le_log (p x) (q x) (pp x) (qp x))
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_add (f := fun x => p x*Real.log (p x/q x)-p x)
      ((hp.mul hlog).integrable_finite.sub hp.integrable_finite) hq.integrable_finite,
      integral_sub (hp.mul hlog).integrable_finite hp.integrable_finite,mass,sub_add_cancel] at h
    exact h
  have hV : (∫ x,v x ^ 2 ∂μ) ≤ 2*V := by
    have h := integral_mono (μ := μ) (sq_bm vb).integrable_finite (((add_bm hp hq).mul (sq_bm gb)).integrable_finite.const_mul 2)
      (fun x => by
        have s := sq_nonneg (Real.sqrt (p x)-Real.sqrt (q x))
        have a := Real.sq_sqrt (pp x).le
        have b := Real.sq_sqrt (qp x).le
        have le : (Real.sqrt (p x)+Real.sqrt (q x))^2 ≤ 2*(p x+q x) :=
          by nlinarith only [s,a,b]
        have e := mul_le_mul_of_nonneg_right le (sq_nonneg (g x))
        change v x ^ 2 ≤ 2*((p x+q x)*(g x)^2)
        simpa only [v,mul_pow,mul_assoc] using e)
    rw [integral_const_mul] at h
    exact h
  have v0 : 0 ≤ ∫ x,v x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg (v x))
  have d0 : 0 ≤ D := (integral_nonneg (fun x => sq_nonneg (u x))).trans hU
  have prod := mul_le_mul hU hV v0 d0
  have cs := integral_mul_sq_le (μ := μ) ub vb
  rw [collapse] at cs
  exact cs.trans (prod.trans_eq (by change D*(2*V) = 2*D*V; ring))

section Native

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations

variable {a : Axis} {n : Side} {N : ℕ}

attribute [local irreducible] wilsonExteriorFibreDensity wilsonSingleShellExteriorLaw

universe u

private theorem draw_history_nonempty {Z A : Type u} [Nonempty Z] [Nonempty A] (k : ℕ) :
    Nonempty (CollarDrawHistory Z A k) := by
  induction k with
  | zero => exact ‹Nonempty Z›
  | succ k ih =>
    obtain ⟨h⟩ := ih
    obtain ⟨u⟩ := ‹Nonempty A›
    exact ⟨(h,u)⟩

private theorem real_draw_bounds {Z A : Type u} [MeasurableSpace Z] [MeasurableSpace A]
    (edit : ℕ → Z × A → Z) (p : ℕ → Z × A → ℝ≥0∞) {lo hi : ℝ}
    (lo0 : 0 < lo)
    (bounds : ∀ j z, lo ≤ (p j z).toReal ∧ (p j z).toReal ≤ hi)
    (k : ℕ) (h : CollarDrawHistory Z A k) :
    lo^k ≤ (collarDrawDensity edit p k h).toReal ∧
      (collarDrawDensity edit p k h).toReal ≤ hi^k := by
  induction k with
  | zero => simp [collarDrawDensity]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih h.1
    obtain ⟨c,d⟩ := bounds k (collarDrawState edit k h.1,h.2)
    simp only [collarDrawDensity, ENNReal.toReal_mul, pow_succ]
    exact ⟨mul_le_mul a c lo0.le ENNReal.toReal_nonneg,
      mul_le_mul b d ENNReal.toReal_nonneg ((pow_nonneg lo0.le _).trans a |>.trans b)⟩

set_option maxHeartbeats 1200000 in
/-- The whole native collar carries one signed read. Its squared
change is paid by the sum of actual conditional entropy means and
one second moment on the two native draw laws. -/
theorem wilson_collar_signed_read_from_conditional_entropy {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v})
    (seed : Measure (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R))
    [IsFiniteMeasure seed] (M : ℕ)
    {F : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El M → ℝ}
    (fb : BM F) (c : ℝ) :
    let edit := wilsonCollarDrawEdit R order
    let p := fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).1) (order j) z.1.1 z.2
    let q := fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2
    let ν₁ := fun k => (collarDrawReference seed SUtwo.probHaar k).withDensity (collarDrawDensity edit p k)
    let ν₂ := (collarDrawReference seed SUtwo.probHaar M).withDensity (collarDrawDensity edit q M)
    let D := ∑ j : Fin M, ∫ h,wilsonCollarConditionalEntropy β R x order j
      (collarDrawState edit j h) ∂ν₁ j
    ((∫ h,F h ∂ν₁ M)-(∫ h,F h ∂ν₂))^2 ≤
      2*D*((∫ h,(F h-c)^2 ∂ν₁ M) + (∫ h,(F h-c)^2 ∂ν₂)) := by
  intro edit p q ν₁ ν₂ D
  let Z := WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R
  let Ω := CollarDrawHistory Z SUtwo.El M
  let μ := collarDrawReference seed SUtwo.probHaar M
  let P := collarDrawDensity edit p M
  let Q := collarDrawDensity edit q M
  let _ : Nonempty Ω := draw_history_nonempty M
  have em (j : ℕ) : Measurable (edit j) := by
    let m := measurable_wilson_exterior_edit R (order j)
    exact (m.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (m.comp (measurable_fst.snd.prodMk measurable_snd))
  have pm (j : ℕ) : Measurable (p j) :=
    (measurable_wilson_exterior_fibre_density hβ R _ (order j)).comp
      (measurable_fst.fst.prodMk measurable_snd)
  have qm (j : ℕ) : Measurable (q j) :=
    (measurable_wilson_exterior_fibre_density hβ R _ (order j)).comp
      (measurable_fst.snd.prodMk measurable_snd)
  have Pm : Measurable P := measurable_collar_draw_density edit em p pm M
  have Qm : Measurable Q := measurable_collar_draw_density edit em q qm M
  have Pf (h : Ω) : P h ≠ ∞ :=
    collar_draw_density_ne_top edit p (fun j z => wilson_exterior_fibre_ne_top hβ R _ _ _ _) M h
  have Qf (h : Ω) : Q h ≠ ∞ :=
    collar_draw_density_ne_top edit q (fun j z => wilson_exterior_fibre_ne_top hβ R _ _ _ _) M h
  obtain ⟨lo,hi,lo0,hi0,cap⟩ :=
    wilson_exterior_fibre_toReal_bounds (a := a) (n := n) (N := N) hβ
  have Pcap (h : Ω) : lo^M ≤ (P h).toReal ∧ (P h).toReal ≤ hi^M :=
    real_draw_bounds edit p lo0 (fun j z => cap R _ (order j) z.1.1 z.2) M h
  have Qcap (h : Ω) : lo^M ≤ (Q h).toReal ∧ (Q h).toReal ≤ hi^M :=
    real_draw_bounds edit q lo0 (fun j z => cap R _ (order j) z.1.2 z.2) M h
  have Ppos (h : Ω) : 0 < (P h).toReal := (pow_pos lo0 _).trans_le (Pcap h).1
  have Qpos (h : Ω) : 0 < (Q h).toReal := (pow_pos lo0 _).trans_le (Qcap h).1
  have pb : BM (fun h => (P h).toReal) := ⟨Pm.ennreal_toReal,hi^M,fun h => by
    rw [abs_of_pos (Ppos h)]; exact (Pcap h).2⟩
  have qb : BM (fun h => (Q h).toReal) := ⟨Qm.ennreal_toReal,hi^M,fun h => by
    rw [abs_of_pos (Qpos h)]; exact (Qcap h).2⟩
  have logb : BM (fun h => Real.log ((P h).toReal/(Q h).toReal)) := by
    refine ⟨(Pm.ennreal_toReal.div Qm.ennreal_toReal).log, Real.log (hi^M)-Real.log (lo^M),fun h => ?_⟩
    change |Real.log ((P h).toReal/(Q h).toReal)| ≤ Real.log (hi^M)-Real.log (lo^M)
    rw [Real.log_div (Ppos h).ne' (Qpos h).ne',abs_le]
    have pl := Real.log_le_log (pow_pos lo0 M) (Pcap h).1
    have ph := Real.log_le_log (Ppos h) (Pcap h).2
    have ql := Real.log_le_log (pow_pos lo0 M) (Qcap h).1
    have qh := Real.log_le_log (Qpos h) (Qcap h).2
    exact ⟨by linarith only [pl,qh],by linarith only [ph,ql]⟩
  have massP : (∫⁻ h,P h ∂μ) = seed Set.univ :=
    collar_draw_density_mass seed SUtwo.probHaar edit em p pm
      (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).1) (order j) z.1) M
  have massQ : (∫⁻ h,Q h ∂μ) = seed Set.univ :=
    collar_draw_density_mass seed SUtwo.probHaar edit em q qm
      (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) (order j) z.2) M
  have mass : (∫ h,(P h).toReal ∂μ) = ∫ h,(Q h).toReal ∂μ := by
    rw [integral_toReal Pm.aemeasurable (Eventually.of_forall (fun x => (Pf x).lt_top)),
      integral_toReal Qm.aemeasurable (Eventually.of_forall (fun x => (Qf x).lt_top)),massP,massQ]
  have first (g : Ω → ℝ) : (∫ h,g h ∂ν₁ M) = ∫ h,(P h).toReal*g h ∂μ := by
    change (∫ h,g h ∂μ.withDensity P) = _
    simpa only [smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul (μ := μ) Pm (Eventually.of_forall (fun x => (Pf x).lt_top)) g
  have second (g : Ω → ℝ) : (∫ h,g h ∂ν₂) = ∫ h,(Q h).toReal*g h ∂μ := by
    change (∫ h,g h ∂μ.withDensity Q) = _
    simpa only [smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul (μ := μ) Qm (Eventually.of_forall (fun x => (Qf x).lt_top)) g
  have chain := (wilson_collar_log_ratio_mean_eq_conditional_sum hβ R x order seed M).2
  change (∫ h,Real.log ((P h).toReal/(Q h).toReal) ∂ν₁ M) = D at chain
  rw [first] at chain
  rw [first F,second F,first (fun h => (F h-c)^2),second (fun h => (F h-c)^2),← chain]
  have variance :
      (∫ h,((P h).toReal+(Q h).toReal)*(F h-c)^2 ∂μ) =
        (∫ h,(P h).toReal*(F h-c)^2 ∂μ)+(∫ h,(Q h).toReal*(F h-c)^2 ∂μ) := by
    simp_rw [add_mul]
    exact integral_add (pb.mul (sq_bm (fb.sub (BM.const c)))).integrable_finite
      (qb.mul (sq_bm (fb.sub (BM.const c)))).integrable_finite
  have paid := signed_collar_read_square_le_entropy pb qb fb logb Ppos Qpos mass c
  rwa [variance] at paid

private theorem collar_terminal_read_agrees
    (R : Finset (PinnedLink N a n)) (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (noParent : ∀ e : Tile a n, (0,e) ∉ pinnedExteriorCollar R)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    (h : CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El M) :
    let z := collarDrawState (wilsonCollarDrawEdit R order) M h
    readWilsonExteriorCollar R z.1 = readWilsonExteriorCollar R z.2 := by
  intro z
  funext v
  obtain ⟨⟨t,e⟩,he⟩ := v
  induction t using Fin.cases with
  | zero => exact (noParent e he).elim
  | succ j =>
    obtain ⟨k,hk⟩ := cover j e he
    have free : ¬ wilsonShellInterior R (j,e) := (Finset.mem_sdiff.mp he).2
    let v : {v // ¬ wilsonShellInterior R v} := ⟨(j,e),free⟩
    have hit : ∃ k : Fin M, order k = v := ⟨k,Subtype.ext hk⟩
    have same := wilson_collar_draw_member_from_seed R order M h v
    change z.1.2 v = z.2.2 v
    simpa only [if_pos hit] using same

private theorem wilson_collar_second_draw_marginal {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ) :
    let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
    let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
    let edit := wilsonCollarDrawEdit R order
    let q := fun j z => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2
    let ν₂ := (collarDrawReference (L.prod Q) SUtwo.probHaar M).withDensity (collarDrawDensity edit q M)
    ν₂.map (Prod.snd ∘ collarDrawState edit M) = Q := by
  intro L Q edit q ν₂
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R _
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R _
  let u := fun j => wilsonExteriorEdit R (order j)
  have um (j : ℕ) : Measurable (u j) := measurable_wilson_exterior_edit R (order j)
  have em (j : ℕ) : Measurable (edit j) :=
    ((um j).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      ((um j).comp (measurable_fst.snd.prodMk measurable_snd))
  let r := fun j => wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j)
  have rm (j : ℕ) : Measurable (Function.uncurry (r j)) :=
    measurable_wilson_exterior_fibre_density hβ R _ (order j)
  have qm (j : ℕ) : Measurable (q j) := (rm j).comp (measurable_fst.snd.prodMk measurable_snd)
  have start : (L.prod Q).map Prod.snd = Q := (measurePreserving_snd (μ := L) (ν := Q)).map_eq
  have le := collar_draw_marginal (L.prod Q) SUtwo.probHaar edit em Prod.snd measurable_snd
    u um (fun _ _ _ => rfl) r rm Q start.le
    (fun j => wilson_exterior_refresh_stationary hβ R (fun v => (x v).2) (order j)) M
  have total := collar_draw_density_mass (L.prod Q) SUtwo.probHaar edit em q qm
    (fun j z => wilson_exterior_fibre_normalized hβ R (fun v => (x v).2) (order j) z.2) M
  have mapM : Measurable (Prod.snd ∘ collarDrawState edit M) :=
    measurable_snd.comp (measurable_collar_draw_state edit em M)
  have mass : (ν₂.map (Prod.snd ∘ collarDrawState edit M)) Set.univ = Q Set.univ := by
    rw [Measure.map_apply mapM MeasurableSet.univ, Set.preimage_univ]
    dsimp only [ν₂]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, total, measure_univ,
      measure_univ]
  let _ : IsProbabilityMeasure (ν₂.map (Prod.snd ∘ collarDrawState edit M)) :=
    ⟨mass.trans measure_univ⟩
  exact Measure.eq_of_le_of_measure_univ_eq le mass

set_option maxHeartbeats 1400000 in
/-- The completed physical collar has the same read in both draw
coordinates. Its signed response between the two original exterior
laws pays the variance of that one whole collar read. -/
theorem wilson_exterior_collar_signed_read {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (order : ℕ → {v // ¬ wilsonShellInterior R v}) (M : ℕ)
    (noParent : ∀ e : Tile a n, (0,e) ∉ pinnedExteriorCollar R)
    (cover : ∀ (j : Fin N) (e : Tile a n), (j.succ,e) ∈ pinnedExteriorCollar R →
      ∃ k : Fin M, (order k).1 = (j,e))
    {f : WilsonExteriorCollar R → ℝ} (hf : BM f) (c : ℝ) :
    let L := wilsonSingleShellExteriorLaw β R (fun v => (x v).1)
    let Q := wilsonSingleShellExteriorLaw β R (fun v => (x v).2)
    let g := f ∘ readWilsonExteriorCollar R
    let edit := wilsonCollarDrawEdit R order
    let D := ∑ j : Fin M, ∫ h,wilsonCollarConditionalEntropy β R x order j
      (collarDrawState edit j h) ∂wilsonCollarFirstDrawLaw β R x order j
    ((∫ y,g y ∂L)-(∫ y,g y ∂Q))^2 ≤
      2*D*((∫ y,(g y-c)^2 ∂L) + (∫ y,(g y-c)^2 ∂Q)) := by
  intro L Q g edit D
  let _ : IsProbabilityMeasure L := wilson_single_shell_exterior_probability hβ R _
  let _ : IsProbabilityMeasure Q := wilson_single_shell_exterior_probability hβ R _
  let Ω := CollarDrawHistory (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) SUtwo.El M
  let _ : Nonempty Ω := draw_history_nonempty M
  let ν₁ := wilsonCollarFirstDrawLaw β R x order M
  let q := fun j (z : (WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) × SUtwo.El) =>
    wilsonExteriorFibreDensity β R (fun v => (x v).2) (order j) z.1.2 z.2
  let ν₂ := (collarDrawReference (L.prod Q) SUtwo.probHaar M).withDensity (collarDrawDensity edit q M)
  let state := collarDrawState edit M
  let F : Ω → ℝ := g ∘ Prod.fst ∘ state
  have gm : Measurable g := hf.1.comp (measurable_read_wilson_exterior_collar R)
  have em (j : ℕ) : Measurable (edit j) :=
    ((measurable_wilson_exterior_edit R (order j)).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      ((measurable_wilson_exterior_edit R (order j)).comp (measurable_fst.snd.prodMk measurable_snd))
  have sm : Measurable state := measurable_collar_draw_state edit em M
  have Fb : BM F := by
    obtain ⟨K,hK⟩ := hf.2
    exact ⟨gm.comp (measurable_fst.comp sm),K,fun h => hK _⟩
  have firstLaw : ν₁.map (Prod.fst ∘ state) = L :=
    wilson_collar_first_draw_marginal hβ R x order M
  have secondLaw : ν₂.map (Prod.snd ∘ state) = Q :=
    wilson_collar_second_draw_marginal hβ R x order M
  have agree (h : Ω) : F h = g (state h).2 := by
    exact congrArg f (collar_terminal_read_agrees R order M noParent cover h)
  have first (u : ℝ → ℝ) (um : Measurable u) :
      (∫ h,u (F h) ∂ν₁) = (∫ y,u (g y) ∂L) := by
    rw [← firstLaw]
    exact (integral_map (μ := ν₁) (measurable_fst.comp sm).aemeasurable
      (um.comp gm).aestronglyMeasurable).symm
  have second (u : ℝ → ℝ) (um : Measurable u) :
      (∫ h,u (F h) ∂ν₂) = (∫ y,u (g y) ∂Q) := by
    rw [← secondLaw]
    have map := integral_map (μ := ν₂) (measurable_snd.comp sm).aemeasurable (um.comp gm).aestronglyMeasurable
    change (∫ y,u (g y) ∂ν₂.map (Prod.snd ∘ state)) = ∫ h,u (g (state h).2) ∂ν₂ at map
    rw [map]
    exact integral_congr_ae (Eventually.of_forall fun h => congrArg u (agree h))
  have payment := wilson_collar_signed_read_from_conditional_entropy hβ R x order (L.prod Q) M Fb c
  change ((∫ h,F h ∂ν₁)-(∫ h,F h ∂ν₂))^2 ≤
    2*D*((∫ h,(F h-c)^2 ∂ν₁)+(∫ h,(F h-c)^2 ∂ν₂)) at payment
  have sqM : Measurable (fun s : ℝ => (s-c)^2) := (measurable_id.sub_const _).pow_const _
  have eq₁ := first (fun s : ℝ => s) measurable_id
  have eq₂ := second (fun s : ℝ => s) measurable_id
  have eq₃ := first (fun s : ℝ => (s-c)^2) sqM
  have eq₄ := second (fun s : ℝ => (s-c)^2) sqM
  rw [← eq₁,← eq₂,← eq₃,← eq₄]
  exact payment

section Recut

open scoped symmDiff

private theorem exchange_pinned_symm_diff (R S : Finset (PinnedLink N a n))
    (q : Fin N → WilsonSlicePair a n) :
    exchangePinnedHistory (R ∆ S) (exchangePinnedHistory R q) = exchangePinnedHistory S q := by
  funext j
  apply Prod.ext <;> funext e <;>
    by_cases hR : (j.succ,e) ∈ R <;> by_cases hS : (j.succ,e) ∈ S <;>
    simp [exchangePinnedHistory, Replica.exch, Finset.mem_symmDiff, hR, hS]

/-- The signed action comparing two recut densities is carried by
only the links where their choices differ. Both copies may include
an arbitrarily long common interior. -/
theorem pinned_relative_recut_log {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R S : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (hS : Disjoint S (pinnedDisagreement N p)) :
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    Real.log (d (exchangePinnedHistory R q)/d (exchangePinnedHistory S q)) =
      pinnedContourLogAction β p (exchangePinnedHistory R q) (R ∆ S) := by
  intro d
  have safe : Disjoint (R ∆ S) (pinnedDisagreement N p) := by
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases Finset.mem_symmDiff.mp hv with hr | hs
    · exact Finset.disjoint_left.mp hR hr.1
    · exact Finset.disjoint_left.mp hS hs.1
  let qR := exchangePinnedHistory R q
  let qS := exchangePinnedHistory S q
  let A := pinnedContourLogAction β p qR (R ∆ S)
  have law := pinned_contour_log_density hβ p qR (R ∆ S) safe
  change d (exchangePinnedHistory (R ∆ S) (exchangePinnedHistory R q)) =
    Real.exp (-A)*d qR at law
  rw [exchange_pinned_symm_diff] at law
  have pos : 0 < d qR := pinned_direct_history_density_pos hβ p qR
  change Real.log (d qR/d qS) = A
  change d qS = _ at law
  rw [law, Real.exp_neg, inv_mul_eq_div, div_div_eq_mul_div, mul_div_cancel_left₀ _ pos.ne',
    Real.log_exp]

/-- If the contour placements agree away from the two collars, then
each paid native interaction touches one of the collars. -/
theorem pinned_relative_recut_interactions
    (R S E : Finset (PinnedLink N a n))
    (agree : ∀ v, v ∉ E → (v ∈ R ↔ v ∈ S))
    {i : PinnedInteraction N a n} (hi : i ∈ pinnedCutInteractions (R ∆ S)) :
    ∃ v ∈ pinnedInteractionSupport i, v ∈ E := by
  classical
  unfold pinnedCutInteractions at hi
  obtain ⟨v,hv,hm⟩ := (Finset.mem_filter.mp hi).2.1
  refine ⟨v,hv,?_⟩
  by_contra h
  rcases Finset.mem_symmDiff.mp hm with hR | hS
  · exact hR.2 ((agree v h).1 hR.1)
  · exact hS.2 ((agree v h).2 hS.1)

private theorem pinned_recut_integral (R : Finset (PinnedLink N a n))
    {g : (Fin N → WilsonSlicePair a n) → ℝ} (gm : Measurable g) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    (∫ q,g (exchangePinnedHistory R q) ∂μ) = ∫ q,g q ∂μ := by
  intro μ
  have pres : MeasurePreserving (exchangePinnedHistory R) μ μ := exchangePinnedHistory_preserving R
  rw [← integral_map pres.measurable.aemeasurable gm.aestronglyMeasurable,pres.map_eq]

attribute [local irreducible] wilsonHistoryDensity pinnedContourLogAction

set_option maxHeartbeats 950000 in
/-- The response of the two recut laws is paid by the original Wilson
mean of the difference contour and one whole-read second moment.
A common interior uses the original law with no new action charge. -/
theorem pinned_relative_recut_read_square {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R S : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (hS : Disjoint S (pinnedDisagreement N p))
    {F : (Fin N → WilsonSlicePair a n) → ℝ} (fb : BM F) (c : ℝ) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let dR := d ∘ exchangePinnedHistory R
    let dS := d ∘ exchangePinnedHistory S
    let action := fun q => pinnedContourLogAction β p q (R ∆ S)
    ((∫ q,dR q*F q ∂μ)-(∫ q,dS q*F q ∂μ))^2 ≤
      2*(∫ q,d q*action q ∂μ)*(∫ q,(dR q+dS q)*(F q-c)^2 ∂μ) := by
  intro μ d dR dS action
  have presR := exchangePinnedHistory_preserving R
  have presS := exchangePinnedHistory_preserving S
  have db : BM d := by
    simpa only [mul_one] using
      history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
        (fun _ => 1) (BM.const 1) (N := N)
  have dRb : BM dR := Replica.bm_comp db presR.measurable
  have dSb : BM dS := Replica.bm_comp db presS.measurable
  have mass : (∫ q,dR q ∂μ) = ∫ q,dS q ∂μ :=
    (pinned_recut_integral R db.1).trans (pinned_recut_integral S db.1).symm
  have pos (q) : 0 < d q := pinned_direct_history_density_pos hβ p q
  have rel (q) : Real.log (dR q/dS q) = action (exchangePinnedHistory R q) :=
    pinned_relative_recut_log hβ p q R S hR hS
  have ac : Continuous action := pinned_contour_log_action_continuous hβ p (R ∆ S)
  have ab : BM action := by
    obtain ⟨D,hD⟩ := (isCompact_univ.image ac.abs).bddAbove
    exact ⟨ac.measurable,D,fun q => hD ⟨q,Set.mem_univ _,rfl⟩⟩
  have logb : BM (fun q => Real.log (dR q/dS q)) := by
    simp_rw [rel]
    exact Replica.bm_comp ab presR.measurable
  have entropy : (∫ q,dR q*Real.log (dR q/dS q) ∂μ) = ∫ q,d q*action q ∂μ := by
    simp_rw [rel]
    exact pinned_recut_integral R (db.1.mul ac.measurable)
  have paid := signed_collar_read_square_le_entropy (μ := μ) dRb dSb fb logb
    (fun q => pos (exchangePinnedHistory R q)) (fun q => pos (exchangePinnedHistory S q))
    mass c
  rwa [entropy] at paid

/-- Both ends are read in the first recut. The translated recut
reads the far end in the opposite orientation to its anchor.
This choice makes the common interior contribute to the response. -/
theorem pinned_relative_recut_anchor_square {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R S : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (hS : Disjoint S (pinnedDisagreement N p))
    {F : (Fin N → WilsonSlicePair a n) → ℝ} (fb : BM F)
    (first : ∀ q, F (exchangePinnedHistory R q) = F q)
    (second : ∀ q, F (exchangePinnedHistory S q) = -F q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let action := fun q => pinnedContourLogAction β p q (R ∆ S)
    (∫ q,d q*F q ∂μ)^2 ≤
      (∫ q,d q*action q ∂μ)*(∫ q,d q*(F q)^2 ∂μ) := by
  intro μ d action
  let dR := d ∘ exchangePinnedHistory R
  let dS := d ∘ exchangePinnedHistory S
  have presR := exchangePinnedHistory_preserving R
  have presS := exchangePinnedHistory_preserving S
  have db : BM d := by
    simpa only [one_mul,mul_one] using
      history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
        (fun _ => 1) (BM.const 1) (N := N)
  have dRb : BM dR := Replica.bm_comp db presR.measurable
  have dSb : BM dS := Replica.bm_comp db presS.measurable
  have eqR : (∫ q,dR q*F q ∂μ) = ∫ q,d q*F q ∂μ := by
    have e := pinned_recut_integral R (db.1.mul fb.1)
    change (∫ q,dR q*F (exchangePinnedHistory R q) ∂μ) = ∫ q,d q*(F q) ∂μ at e
    simpa only [first] using e
  have eqS : (∫ q,dS q*F q ∂μ) = -(∫ q,d q*F q ∂μ) := by
    have e := pinned_recut_integral S (db.1.mul fb.1)
    change (∫ q,dS q*F (exchangePinnedHistory S q) ∂μ) = ∫ q,d q*(F q) ∂μ at e
    simp_rw [second,mul_neg,integral_neg] at e
    linarith only [e]
  have sqR : (∫ q,dR q*(F q)^2 ∂μ) = ∫ q,d q*(F q)^2 ∂μ := by
    have e := pinned_recut_integral R (db.1.mul (fb.1.pow_const 2))
    change (∫ q,dR q*(F (exchangePinnedHistory R q))^2 ∂μ) = ∫ q,d q*(F q)^2 ∂μ at e
    simpa only [first] using e
  have sqS : (∫ q,dS q*(F q)^2 ∂μ) = ∫ q,d q*(F q)^2 ∂μ := by
    have e := pinned_recut_integral S (db.1.mul (fb.1.pow_const 2))
    change (∫ q,dS q*(F (exchangePinnedHistory S q))^2 ∂μ) = ∫ q,d q*(F q)^2 ∂μ at e
    simpa only [second,neg_sq] using e
  have paid := pinned_relative_recut_read_square hβ p R S hR hS fb 0
  change ((∫ q,dR q*F q ∂μ)-(∫ q,dS q*F q ∂μ))^2 ≤
    2*(∫ q,d q*action q ∂μ)*(∫ q,(dR q+dS q)*(F q-0)^2 ∂μ) at paid
  simp only [sub_zero,add_mul] at paid
  rw [integral_add (dRb.mul (sq_bm fb)).integrable_finite
    (dSb.mul (sq_bm fb)).integrable_finite,eqR,eqS,sqR,sqS] at paid
  nlinarith only [paid]

/-- The literal local spatial stencil over the time interval (s,t]. -/
def pinnedStencilStrip (S : Finset (Tile a n)) (s t : ℕ) : Finset (PinnedLink N a n) :=
  (Finset.univ.filter fun j : Fin (N+1) => s < j.val ∧ j.val ≤ t) ×ˢ S

theorem mem_pinned_stencil_strip {S : Finset (Tile a n)} {s t : ℕ}
    {j : Fin (N+1)} {e : Tile a n} :
    (j,e) ∈ pinnedStencilStrip S s t ↔ (s < j.val ∧ j.val ≤ t) ∧ e ∈ S := by
  simp [pinnedStencilStrip]

theorem pinned_stencil_strip_difference (S : Finset (Tile a n))
    {s t w : ℕ} (overlap : s+w ≤ t) :
    (pinnedStencilStrip S s t : Finset (PinnedLink N a n)) ∆ (pinnedStencilStrip S (s+w) (t+w)) =
      (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w)) := by
  ext ⟨j,e⟩
  simp only [Finset.mem_symmDiff,Finset.mem_union, mem_pinned_stencil_strip]
  by_cases h : e ∈ S
  · simp only [h,and_true]
    omega
  · simp [h]

/-- The anchored covariance of all reads in the overlap of the
actual translated stencil strips is paid by just their two ends. -/
theorem pinned_stencil_strip_anchored_square {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (S : Finset (Tile a n))
    {s t w : ℕ} (overlap : s+w ≤ t)
    (anchor : Fin N) (anchorLeft : s < anchor.succ.val)
    (anchorRight : anchor.succ.val ≤ s+w)
    (J : Finset (Fin N)) (interior : ∀ j ∈ J, s+w < j.succ.val ∧ j.succ.val ≤ t)
    {f : Leaf SUtwo a n → ℝ} (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    let F := fun q : Fin N → WilsonSlicePair a n =>
      (f (q anchor).1-f (q anchor).2)*(∑ j ∈ J, (f (q j).1-f (q j).2))
    let E := (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w))
    (∫ q,d q*F q ∂μ)^2 ≤
      (∫ q,d q*pinnedContourLogAction β p q E ∂μ)*(∫ q,d q*(F q)^2 ∂μ) := by
  intro μ d F E
  classical
  let R : Finset (PinnedLink N a n) := pinnedStencilStrip S s t
  let T : Finset (PinnedLink N a n) := pinnedStencilStrip S (s+w) (t+w)
  have safe (lo hi : ℕ) : Disjoint (pinnedStencilStrip S lo hi) (pinnedDisagreement N p) := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    have hd0 := ((Finset.mem_filter.mp hd).2).1
    obtain ⟨j,e⟩ := v
    have hv0 := (mem_pinned_stencil_strip.mp hv).1.1
    change j = 0 at hd0
    subst j
    exact Nat.not_lt_zero _ hv0
  let read (j : Fin N) (q : Fin N → WilsonSlicePair a n) := f (q j).1-f (q j).2
  have readb (j : Fin N) : BM (read j) :=
    (Replica.bm_comp fb ((measurable_pi_apply j).fst)).sub
      (Replica.bm_comp fb ((measurable_pi_apply j).snd))
  have sumB (V : Finset (Fin N)) : BM (fun q => ∑ j ∈ V, read j q) := by
    induction V using Finset.induction_on with
    | empty => simpa using (BM.const (X := Fin N → WilsonSlicePair a n) 0)
    | @insert j V hj ih =>
      simp only [Finset.sum_insert hj]
      exact add_bm (readb j) ih
  have Fbm : BM F := (readb anchor).mul (sumB J)
  have flip (lo hi : ℕ) (j : Fin N) (hl : lo < j.succ.val) (hh : j.succ.val ≤ hi)
      (q : Fin N → WilsonSlicePair a n) :
      read j (exchangePinnedHistory (pinnedStencilStrip S lo hi) q) = -read j q :=
    pinnedSliceRead_exchange p q _ (safe lo hi) j.succ S
      (fun e he => mem_pinned_stencil_strip.mpr ⟨⟨hl,hh⟩,he⟩) f localRead
  have keep (q : Fin N → WilsonSlicePair a n) :
      read anchor (exchangePinnedHistory T q) = read anchor q := by
    have same (e : Tile a n) (he : e ∈ S) :
        (exchangePinnedHistory T q anchor).1 e = (q anchor).1 e ∧
        (exchangePinnedHistory T q anchor).2 e = (q anchor).2 e := by
      have hn : (anchor.succ,e) ∉ T := fun h =>
        (Nat.not_lt_of_ge anchorRight) (mem_pinned_stencil_strip.mp h).1.1
      simp [exchangePinnedHistory,Replica.exch,hn]
    unfold read
    rw [localRead _ _ (fun e he => (same e he).1), localRead _ _ (fun e he => (same e he).2)]
  have left (q : Fin N → WilsonSlicePair a n) : F (exchangePinnedHistory R q) = F q := by
    change read anchor (exchangePinnedHistory R q) * (∑ j ∈ J, read j (exchangePinnedHistory R q)) = _
    rw [flip s t anchor anchorLeft (anchorRight.trans overlap) q]
    have h : (∑ j ∈ J, read j (exchangePinnedHistory R q)) = ∑ j ∈ J, -read j q := by
      apply Finset.sum_congr rfl
      intro j hj
      exact flip s t j (lt_of_le_of_lt (Nat.le_add_right _ _) (interior j hj).1) (interior j hj).2 q
    rw [h,Finset.sum_neg_distrib,neg_mul_neg]
  have right (q : Fin N → WilsonSlicePair a n) : F (exchangePinnedHistory T q) = -F q := by
    change read anchor (exchangePinnedHistory T q) * (∑ j ∈ J, read j (exchangePinnedHistory T q)) = _
    rw [keep]
    have h : (∑ j ∈ J, read j (exchangePinnedHistory T q)) = ∑ j ∈ J, -read j q := by
      apply Finset.sum_congr rfl
      intro j hj
      exact flip (s+w) (t+w) j (interior j hj).1 ((interior j hj).2.trans (Nat.le_add_right _ _)) q
    rw [h,Finset.sum_neg_distrib,mul_neg]
  have paid := pinned_relative_recut_anchor_square hβ p R T (safe s t) (safe (s+w) (t+w)) Fbm left right
  change (∫ q,d q*F q ∂μ)^2 ≤
    (∫ q,d q*pinnedContourLogAction β p q (R ∆ T) ∂μ)*(∫ q,d q*(F q)^2 ∂μ) at paid
  have ends : R ∆ T = E := pinned_stencil_strip_difference S overlap
  exact ends ▸ paid

private theorem bounded_probability_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {g : X × Y → ℝ} (gb : BM g) : BM (fun x => ∫ y,g (x,y) ∂μ) := by
  obtain ⟨m,B,cap⟩ := gb
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,B,fun x => ?_⟩
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => g (x,y)) (C := B)
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using cap (x,y))

private theorem square_integral_of_pointwise_mul {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {g A B : X → ℝ}
    (gb : BM g) (ab : BM A) (bb : BM B) (a0 : ∀ x, 0 ≤ A x) (b0 : ∀ x, 0 ≤ B x)
    (point : ∀ x, (g x)^2 ≤ A x*B x) :
    (∫ x,g x ∂μ)^2 ≤ (∫ x,A x ∂μ)*(∫ x,B x ∂μ) := by
  let u := fun x => Real.sqrt (A x)
  let v := fun x => Real.sqrt (B x)
  have ub : BM u := sqrt_bm ab
  have vb : BM v := sqrt_bm bb
  have cos (x : X) : |g x| ≤ u x*v x := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [u,v,mul_pow,sq_abs,Real.sq_sqrt (a0 x),Real.sq_sqrt (b0 x)] using point x
  have ast : |∫ x,g x ∂μ| ≤ ∫ x,|g x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) g
  have est := integral_mono (μ := μ) gb.integrable_finite.abs (ub.mul vb).integrable_finite cos
  have sq := pow_le_pow_left₀ (abs_nonneg _) (ast.trans est) 2
  rw [sq_abs] at sq
  have cs := integral_mul_sq_le (μ := μ) ub vb
  dsimp only [u,v] at cs
  simp_rw [Real.sq_sqrt (a0 _),Real.sq_sqrt (b0 _)] at cs
  exact sq.trans cs

private theorem pinned_relative_recut_action_mean_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (R S : Finset (PinnedLink N a n))
    (hR : Disjoint R (pinnedDisagreement N p)) (hS : Disjoint S (pinnedDisagreement N p)) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let d := wilsonHistoryDensity (wilsonDirectPairRow β) p
    0 ≤ ∫ q,d q*pinnedContourLogAction β p q (R ∆ S) ∂μ := by
  intro μ d
  have db : BM d := by
    simpa only [mul_one] using
      history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
        (fun _ => 1) (BM.const 1) (N := N)
  have normal : (∫ q,d q ∂μ) = 1 := wilson_direct_history_mass hβ N p
  have mass (V : Finset (PinnedLink N a n)) :
      (∫ q,d (exchangePinnedHistory V q) ∂μ) = 1 :=
    (pinned_recut_integral V db.1).trans normal
  have bm (V : Finset (PinnedLink N a n)) :
      BM (fun q => d (exchangePinnedHistory V q)) :=
    Replica.bm_comp db (exchangePinnedHistory_preserving V).measurable
  have h := pinned_relative_recut_read_square hβ p R S hR hS (BM.const 1) 0
  change ((∫ q,d (exchangePinnedHistory R q)*1 ∂μ)-
    (∫ q,d (exchangePinnedHistory S q)*1 ∂μ))^2 ≤
    2*(∫ q,d q*pinnedContourLogAction β p q (R ∆ S) ∂μ)*
      (∫ q,(d (exchangePinnedHistory R q)+d (exchangePinnedHistory S q))*(1-0)^2 ∂μ) at h
  simp only [mul_one,sub_zero,one_pow] at h
  rw [integral_add (bm R).integrable_finite (bm S).integrable_finite] at h
  simp only [mass] at h
  linarith only [h]

set_option maxHeartbeats 950000 in
/-- The anchored comparison survives averaging over the original
vacuum parents. The complete stationary path law pays only the
two end masks, with their common interior read unaltered. -/
theorem wilson_stationary_anchored_stencil_square {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (overlap : s+w ≤ t)
    (anchor : Fin N) (anchorLeft : s < anchor.succ.val) (anchorRight : anchor.succ.val ≤ s+w)
    (J : Finset (Fin N)) (interior : ∀ j ∈ J, s+w < j.succ.val ∧ j.succ.val ≤ t)
    {f : Leaf SUtwo a n → ℝ} (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let F := fun W : PairedHistory N a n =>
      (f (W.2 anchor).1-f (W.2 anchor).2)*(∑ j ∈ J, (f (W.2 j).1-f (W.2 j).2))
    let E := (pinnedStencilStrip S s (s+w)) ∪ (pinnedStencilStrip S t (t+w))
    let A := fun W : PairedHistory N a n => pinnedContourLogAction β W.1 W.2 E
    let μ := wilsonStationaryPairPathLaw β N
    (∫ W,F W ∂μ)^2 ≤ (∫ W,A W ∂μ)*(∫ W,(F W)^2 ∂μ) := by
  intro F E A μ
  classical
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let d (W : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) W.1 W.2
  let read (j : Fin N) (W : PairedHistory N a n) := f (W.2 j).1-f (W.2 j).2
  have readb (j : Fin N) : BM (read j) :=
    (Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd).fst).sub
      (Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd).snd)
  have sumB (U : Finset (Fin N)) : BM (fun W => ∑ j ∈ U, read j W) := by
    induction U using Finset.induction_on with
    | empty => simpa using (BM.const (X := PairedHistory N a n) 0)
    | @insert j U hj ih =>
      simp only [Finset.sum_insert hj]
      exact add_bm (readb j) ih
  have Fb : BM F := (readb anchor).mul (sumB J)
  have Ab : BM A := by
    have c : Continuous A := pinned_contour_joint_log_action_continuous hβ E
    obtain ⟨K,hK⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable,K,fun W => hK ⟨W,Set.mem_univ _,rfl⟩⟩
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  rw [wilson_stationary_pair_path_integral hβ Fb,
    wilson_stationary_pair_path_integral hβ Ab,wilson_stationary_pair_path_integral hβ (sq_bm Fb)]
  apply square_integral_of_pointwise_mul
    (bounded_probability_integral (db.mul Fb)) (bounded_probability_integral (db.mul Ab))
    (bounded_probability_integral (db.mul (sq_bm Fb)))
  · intro p
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S s t
    let T : Finset (PinnedLink N a n) := pinnedStencilStrip S (s+w) (t+w)
    have safe (lo hi : ℕ) : Disjoint (pinnedStencilStrip S lo hi) (pinnedDisagreement N p) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨j,e⟩ hj hd
      have h0 : j = 0 := ((Finset.mem_filter.mp hd).2).1
      exact (Nat.not_lt_zero _) (h0 ▸ (mem_pinned_stencil_strip.mp hj).1.1)
    have ends : R ∆ T = E := pinned_stencil_strip_difference S overlap
    change 0 ≤ ∫ q,d (p,q)*pinnedContourLogAction β p q E
      ∂Measure.pi (fun _ : Fin N => ν.prod ν)
    rw [← ends]
    exact pinned_relative_recut_action_mean_nonneg hβ p R T (safe s t) (safe (s+w) (t+w))
  · intro p
    exact integral_nonneg (fun q => mul_nonneg (direct_path_nonneg hβ p q) (sq_nonneg _))
  · intro p
    exact pinned_stencil_strip_anchored_square hβ p S overlap anchor anchorLeft anchorRight J
      interior fb localRead

end Recut

end Native

end

end Foundations.Substitutions.WilsonTick

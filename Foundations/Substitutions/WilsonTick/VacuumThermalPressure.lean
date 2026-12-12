import Mathlib.MeasureTheory.Integral.Pi
import Foundations.Substitutions.WilsonTick.Conditional
import Foundations.Substitutions.WilsonTick.FieldContinuumThermalParentMatch
import Foundations.Substitutions.WilsonTick.Equipart
import Foundations.Substitutions.WilsonTick.FieldContinuumHistoryLoss

/-! Thermal pressure of the actual stationary transfer, evaluated
under its ground-state two-slice law. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open Foundations.Substitutions.WilsonTick
noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- The positive Perron vector bounds the symmetric quadratic form.
This comparison uses the actual kernel and its exact eigenvalue. -/
theorem Ground.symmetric_rayleigh_upper {k : X → X → ℝ} {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (kb : BM (Function.uncurry k))
    (k0 : ∀ x y, 0 ≤ k x y) (symm : ∀ x y, k x y = k y x)
    {f : X → ℝ} (fb : BM f) :
    (∫ p : X × X, f p.1*f p.2*k p.1 p.2 ∂μ.prod μ) ≤ l * ∫ x, f x^2 ∂μ := by
  have hi : BM (fun x => (h x)⁻¹) := by
    obtain ⟨c,c0,cl⟩ := G.low
    refine ⟨G.bm.1.inv,c⁻¹,fun x => ?_⟩
    rw [abs_of_nonneg (inv_nonneg.mpr (G.weight.pos x).le)]
    simpa only [one_div] using one_div_le_one_div_of_le c0 (cl x)
  let v := fun x => f x^2*(h x)⁻¹
  have vb : BM v := by
    simpa only [v,pow_two] using (fb.mul fb).mul hi
  let a := fun p : X × X => f p.1*f p.2*k p.1 p.2
  let b := fun p : X × X => v p.1*(k p.1 p.2*h p.2)
  let c := fun p : X × X => b p.swap
  have ab : BM a := ((Replica.bm_comp fb measurable_fst).mul
    (Replica.bm_comp fb measurable_snd)).mul kb
  have bb : BM b := (Replica.bm_comp vb measurable_fst).mul
    (kb.mul (Replica.bm_comp G.bm measurable_snd))
  have cb : BM c := Replica.bm_comp bb measurable_swap
  have bm : BM (fun p => (b p+c p)/2) := by
    have sum := bb.sub ((BM.const (-1:ℝ)).mul cb)
    simpa only [div_eq_mul_inv,neg_one_mul,sub_neg_eq_add] using sum.mul (BM.const (2:ℝ)⁻¹)
  have point (p : X × X) : a p ≤ (b p+c p)/2 := by
    have positive := mul_nonneg (mul_nonneg (k0 p.1 p.2)
      (mul_nonneg (G.weight.pos p.1).le (G.weight.pos p.2).le))
      (sq_nonneg (f p.1 / h p.1 - f p.2 / h p.2))
    have eq : k p.1 p.2 * (h p.1*h p.2) *
        (f p.1 / h p.1 - f p.2 / h p.2)^2 = b p+c p-2*a p := by
      unfold c b a v
      dsimp only [Prod.swap,Prod.fst,Prod.snd]
      rw [symm p.2 p.1]
      field_simp [(G.weight.pos p.1).ne',(G.weight.pos p.2).ne']
      ring
    rw [eq] at positive
    linarith only [positive]
  have integral := integral_mono (μ := μ.prod μ) ab.int bm.int point
  change (∫ p, a p ∂μ.prod μ) ≤ ∫ p, (b p+c p)/2 ∂μ.prod μ at integral
  rw [integral_div,integral_add (f := b) (g := c) bb.int cb.int] at integral
  have flip : (∫ p, c p ∂μ.prod μ) = ∫ p, b p ∂μ.prod μ := by
    change (∫ p : X × X, b p.swap ∂μ.prod μ) = ∫ p, b p ∂μ.prod μ
    exact integral_prod_swap b
  have mass : (∫ p, b p ∂μ.prod μ) = l * ∫ x, f x^2 ∂μ := by
    rw [integral_prod _ bb.int]
    have e (x : X) : (∫ y, b (x,y) ∂μ) = l*f x^2 := by
      change (∫ y, v x*(k x y*h y) ∂μ) = _
      rw [integral_const_mul]
      change v x * op μ k h x = _
      rw [G.eigen]
      unfold v
      field_simp [(G.weight.pos x).ne']
    simp_rw [e,integral_const_mul]
  rw [flip,mass] at integral
  unfold a at integral
  linarith only [integral]

/-- The stationary two-slice density formed from the original
ground-state transform, rather than from a periodic Gibbs circle. -/
def groundTwoSliceDensity (μ : Measure X) (k : X → X → ℝ) (l : ℝ) (h : X → ℝ)
    (p : X × X) : ℝ :=
  (h p.1 * k p.1 p.2 * h p.2)/(l*(∫ x, h x^2 ∂μ))

omit [IsProbabilityMeasure μ] in
theorem Ground.two_slice_density_bm {k : X → X → ℝ} {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (kb : BM (Function.uncurry k)) :
    BM (groundTwoSliceDensity μ k l h) := by
  unfold groundTwoSliceDensity
  simpa only [div_eq_mul_inv,Function.uncurry_def] using
    (((Replica.bm_comp G.bm measurable_fst).mul kb).mul
      (Replica.bm_comp G.bm measurable_snd)).mul (BM.const (l*(∫ x, h x^2 ∂μ))⁻¹)

theorem Ground.two_slice_density_one {k : X → X → ℝ} {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (kb : BM (Function.uncurry k)) :
    ∫ p, groundTwoSliceDensity μ k l h p ∂μ.prod μ = 1 := by
  unfold groundTwoSliceDensity
  rw [integral_div]
  have b : BM (fun p : X × X => h p.1*k p.1 p.2*h p.2) :=
    ((Replica.bm_comp G.bm measurable_fst).mul kb).mul (Replica.bm_comp G.bm measurable_snd)
  rw [integral_prod _ b.int]
  have row (x : X) : (∫ y, h x*k x y*h y ∂μ) = l*h x^2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change h x*op μ k h x = _
    rw [G.eigen]
    ring
  simp_rw [row,integral_const_mul]
  exact div_self (mul_pos G.lam_pos G.sq_int_pos).ne'

/-- A true vacuum energy moment is bounded by the change in Perron
pressure between the original and half-strength kernels. -/
theorem Ground.vacuum_thermal_pressure_bound
    {β : ℝ} {A : X → X → ℝ} (ab : BM (Function.uncurry A))
    {k k' : X → X → ℝ} {l lHalf : ℝ} {h h' : X → ℝ}
    (G : Ground μ k l h) (G' : Ground μ k' lHalf h')
    (kb : BM (Function.uncurry k)) (kb' : BM (Function.uncurry k'))
    (same : ∀ x y, k x y = Real.exp (-β*A x y))
    (half : ∀ x y, k' x y = Real.exp (-(β/2)*A x y))
    (symm : ∀ x y, k' x y = k' y x) :
    β/2 * (∫ p, groundTwoSliceDensity μ k l h p * A p.1 p.2 ∂μ.prod μ) ≤
      Real.log (lHalf/l) := by
  let d := groundTwoSliceDensity μ k l h
  let Z := ∫ x, h x^2 ∂μ
  let v := fun p : X × X => -(β/2)*A p.1 p.2
  have db : BM d := G.two_slice_density_bm kb
  have vb : BM v := (BM.const (-(β/2))).mul ab
  have d0 (p) : 0 ≤ d p := by
    unfold d groundTwoSliceDensity
    rw [same]
    exact div_nonneg (mul_nonneg (mul_nonneg (G.weight.pos _).le (Real.exp_pos _).le)
      (G.weight.pos _).le) (mul_pos G.lam_pos G.sq_int_pos).le
  have eq (p : X × X) : d p*Real.exp (-v p) = (h p.1*h p.2*k' p.1 p.2)/(l*Z) := by
    unfold d groundTwoSliceDensity v Z
    rw [same,half,show -(-(β/2)*A p.1 p.2) = (β/2)*A p.1 p.2 by ring]
    rw [div_mul_eq_mul_div,
      show h p.1*Real.exp (-β*A p.1 p.2)*h p.2*Real.exp (β/2*A p.1 p.2) =
        h p.1*h p.2*(Real.exp (-β*A p.1 p.2)*Real.exp (β/2*A p.1 p.2)) by ring,
      ← Real.exp_add,show -β*A p.1 p.2+β/2*A p.1 p.2 = -(β/2)*A p.1 p.2 by ring]
  have base := ((Replica.bm_comp G.bm measurable_fst).mul
    (Replica.bm_comp G.bm measurable_snd)).mul kb'
  have int : Integrable (fun p => d p*Real.exp (-v p)) (μ.prod μ) := by
    simp_rw [eq]
    exact base.int.div_const _
  have J := nonneg_density_exp_mean d0 db.int (db.mul vb).int int (G.two_slice_density_one kb)
  have energy : (∫ p, d p*v p ∂μ.prod μ) = -(β/2) * ∫ p, d p*A p.1 p.2 ∂μ.prod μ := by
    have e (p) : d p*v p = -(β/2)*(d p*A p.1 p.2) := by unfold v; ring
    simp_rw [e,integral_const_mul]
  rw [energy,neg_mul,neg_neg] at J
  simp_rw [eq,integral_div] at J
  have R := G'.symmetric_rayleigh_upper kb' (fun x y => by rw [half]; exact (Real.exp_pos _).le) symm G.bm
  change (∫ p, h p.1*h p.2*k' p.1 p.2 ∂μ.prod μ) ≤ lHalf*Z at R
  have z : 0 < l*Z := mul_pos G.lam_pos G.sq_int_pos
  have e := J.trans (div_le_div_of_nonneg_right R z.le)
  have z₀ : Z ≠ 0 := G.sq_int_pos.ne'
  rw [show lHalf*Z/(l*Z) = lHalf/l by field_simp [G.lam_pos.ne',z₀]] at e
  exact (Real.le_log_iff_exp_le (div_pos G'.lam_pos G.lam_pos)).mpr e


/-- A cap on which all transfer weights have a common lower bound
supplies a lower Perron bound by the mass of that same cap. -/
theorem Ground.mass_box_le_eigenvalue {k : X → X → ℝ} {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (kb : BM (Function.uncurry k))
    (k0 : ∀ x y, 0 ≤ k x y) {S : Set X} (Sm : MeasurableSet S) (Sp : 0 < μ.real S)
    {a : ℝ} (lower : ∀ x ∈ S, ∀ y ∈ S, a ≤ k x y) :
    a * μ.real S ≤ l := by
  let m := ∫ y in S, h y ∂μ
  have mi : IntegrableOn h S μ := G.bm.int.integrableOn
  have mp : 0 < m := by
    obtain ⟨c,c0,cl⟩ := G.low
    have h := setIntegral_mono_on (μ := μ) (integrable_const c).integrableOn mi Sm
      (fun y _ => cl y)
    rw [setIntegral_const,smul_eq_mul] at h
    exact (mul_pos Sp c0).trans_le h
  have step (x) (hx : x ∈ S) : a*m ≤ l*h x := by
    have H : Integrable (fun y => k x y*h y) μ :=
      ((Replica.bm_comp kb (measurable_const.prodMk measurable_id)).mul G.bm).int
    have b := setIntegral_mono_on (μ := μ) (mi.const_mul a) H.integrableOn Sm
      (fun y hy => mul_le_mul_of_nonneg_right (lower x hx y hy) (G.weight.pos y).le)
    rw [integral_const_mul] at b
    refine b.trans ?_
    have hi := setIntegral_le_integral (s := S) H
      (Eventually.of_forall fun y => mul_nonneg (k0 x y) (G.weight.pos y).le)
    exact hi.trans_eq (G.eigen x)
  have h := setIntegral_mono_on (μ := μ) (integrable_const (a*m)).integrableOn
    (mi.const_mul l) Sm step
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at h
  exact (le_of_mul_le_mul_right (show (a*μ.real S)*m ≤ l*m by
    calc
      _ = μ.real S*(a*m) := by ring
      _ ≤ _ := h) mp)


/-- The normalized vacuum path has exactly the stationary two-slice
law at any selected collar. Both the pref and the padding use the
original ground-state transformed rows. -/
theorem Ground.vacuum_history_collar_mean {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (hk : Bounds k δ) (symm : ∀ x y, k x y = k y x)
    {F : X × X → ℝ} (Fb : BM F) (N M : ℕ) :
    let L := rowDensity μ k h
    let ρ := wilsonVacuumLaw μ h
    let pref : Fin (N+1) → Fin (N+1+M) := Fin.castLE (Nat.le_add_right (N+1) M)
    (∫ x, ∫ q : Fin (N+1+M) → X, wilsonHistoryDensity L x q *
      F (wilsonHistoryFinalPair x (q ∘ pref)) ∂Measure.pi (fun _ => μ) ∂ρ) =
        ∫ p, groundTwoSliceDensity μ k l h p * F p ∂μ.prod μ := by
  intro L ρ pref
  have Lb : BM (Function.uncurry L) := G.row_joint_bm hk
  let φ := fun x => ∫ y, L x y * F (x,y) ∂μ
  have φb : BM φ := by
    have fb := Lb.mul Fb
    obtain ⟨C,hC⟩ := fb.2
    refine ⟨fb.1.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
    have bound : ∀ᵐ y ∂μ, ‖L x y * F (x,y)‖ ≤ C :=
      Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs,Function.uncurry_apply_pair] using hC (x,y)
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const bound
  let P := ratio μ k h
  have recur : ∀ j, BM ((P^[j]) φ) ∧ (∫ x, (P^[j]) φ x ∂ρ) = ∫ x, φ x ∂ρ := by
    intro j
    induction j with
    | zero => exact ⟨φb,rfl⟩
    | succ j ih =>
      have gb := hk.ratio_bm (μ := μ) G.weight ih.1
      rw [Function.iterate_succ_apply']
      refine ⟨gb,?_⟩
      have e : (∫ x, P ((P^[j]) φ) x ∂ρ) = ∫ x, (P^[j]) φ x ∂ρ := by
        rw [G.wilson_vacuum_integral gb,G.wilson_vacuum_integral ih.1]
        unfold vac
        rw [G.stationary hk symm ih.1]
      exact e.trans ih.2
  have collapse (x : X) :
      (∫ q : Fin (N+1+M) → X, wilsonHistoryDensity L x q *
        F (wilsonHistoryFinalPair x (q ∘ pref)) ∂Measure.pi (fun _ => μ)) = (P^[N]) φ x := by
    let read := fun q : Fin (N+1) → X => F (wilsonHistoryFinalPair x q)
    have node (j : Fin (N+2)) : Measurable
        (fun q : Fin (N+1) → X => Fin.cons (α := fun _ => X) x q j) := by
      induction j using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    have finalM : Measurable (wilsonHistoryFinalPair (N := N) x) :=
      (node (Fin.last N).castSucc).prodMk (node (Fin.last (N+1)))
    have readB : BM read := Replica.bm_comp Fb finalM
    have pref := wilson_history_prefix_integral μ L Lb (hk.rowDensity_one G.weight) (N+1) M x read readB
    have last := wilson_history_final_collar_integral μ L Lb F Fb N x
    have e : (fun (g : X → ℝ) z => ∫ y, L z y*g y ∂μ) = P := by
      funext g z
      exact integral_rowDensity_mul h g z
    rw [e] at last
    exact pref.trans last
  simp_rw [collapse]
  rw [(recur N).2,G.wilson_vacuum_integral φb]
  unfold vac φ
  let Z := ∫ x, h x^2 ∂μ
  let D := groundTwoSliceDensity μ k l h
  have db : BM D := G.two_slice_density_bm ⟨hk.meas.measurable,1,fun p =>
    (abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hk.pos.trans_le (hk.low _ _)).le,hk.high _ _⟩)⟩
  rw [← integral_div,integral_prod _ ((db.mul Fb).int (μ := μ.prod μ))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (h x^2 * ∫ y, L x y * F (x,y) ∂μ)/Z = ∫ y, D (x,y)*F (x,y) ∂μ
  rw [← integral_const_mul,← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change h x^2*(L x y*F (x,y))/Z = D (x,y)*F (x,y)
  unfold L rowDensity D groundTwoSliceDensity Z
  rw [G.eigen]
  field_simp [(G.weight.pos x).ne',G.lam_pos.ne',G.sq_int_pos.ne']
  <;> ring

end
end Foundations.Substitutions.WilsonTick.Doeblin


namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient Doeblin
open scoped ENNReal Quaternion BigOperators
noncomputable section

variable {n : Side} {a : Axis}

def openWilsonSlabAction (X Y : Leaf SUtwo a n) : ℝ :=
  Slice.transition a X Y 1 + (Slice.potential a X + Slice.potential a Y)/2

theorem open_wilson_slab_weight (β : ℝ) (X Y : Leaf SUtwo a n) :
    Slice.weight a β X Y 1 = Real.exp (-β * openWilsonSlabAction X Y) := by
  unfold Slice.weight Slice.evenPart openWilsonSlabAction
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring


private theorem open_wilson_slab_action_continuous :
    Continuous (Function.uncurry (openWilsonSlabAction (a := a) (n := n))) := by
  unfold Function.uncurry openWilsonSlabAction Slice.transition Slice.potential connect
  fun_prop

private theorem open_wilson_slab_kernel_bm {β : ℝ} (hβ : 0 ≤ β) :
    BM (Function.uncurry (fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1)) := by
  have h := temporal_kernel_bounds (a := a) (n := n) hβ
  refine ⟨h.meas.measurable,1,fun p => ?_⟩
  exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (h.pos.trans_le (h.low _ _)).le,
    h.high _ _⟩

/-- Positivity of the native vacuum controls its own thermal
plaquette sum by a pressure difference at the same cutoff. -/
theorem wilson_vacuum_slab_thermal_pressure {β : ℝ} (hβ : 0 ≤ β) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let kHalf := heatR (G := SUtwo) (n := n) a (β/2)
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    β/2 * (∫ x, d x*openWilsonSlabAction x.1 x.2 ∂μ.prod μ) ≤
      Real.log (lam μ kHalf / lam μ k) := by
  intro μ k kHalf d
  have ab : BM (Function.uncurry (openWilsonSlabAction (a := a) (n := n))) := by
    have c := open_wilson_slab_action_continuous (a := a) (n := n)
    obtain ⟨C,hC⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable,C,fun p => hC ⟨p,Set.mem_univ _,rfl⟩⟩
  exact (temporal_kernel_ground (a := a) (n := n) hβ).vacuum_thermal_pressure_bound ab
    (temporal_kernel_ground (a := a) (n := n) (div_nonneg hβ (by norm_num)))
    (open_wilson_slab_kernel_bm hβ)
    (open_wilson_slab_kernel_bm (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2)))
    (open_wilson_slab_weight β) (open_wilson_slab_weight (β/2))
    (fun X Y => by simpa only [inv_one] using (Slice.weight_reflect a (β/2) X Y 1).symm)

private theorem open_wilson_slab_action_on_caps (hn : 2 ≤ n.val) {r : ℝ} (r0 : 0 ≤ r)
    (X Y : Leaf SUtwo a n) (x : ∀ e, SUtwo.price (X e) ≤ r) (y : ∀ e, SUtwo.price (Y e) ≤ r) :
    openWilsonSlabAction X Y ≤
      16*r*((Fintype.card (SmallFace a n) : ℝ) + (Fintype.card (Tile a n) : ℝ)) := by
  let F : Circle SUtwo a n := fun t => if t = 1 then (Y,1) else (X,1)
  have nz : (1 : Per n) ≠ 0 := by
    intro h
    have a := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < n.val), ZMod.val_zero] at a
    omega
  have F0 : F 0 = (X,1) := by simp [F,nz.symm]
  have F1 : F 1 = (Y,1) := by simp [F]
  let W := chain a F
  have cap (e : Edge (Site n)) : SUtwo.price (W e) ≤ r := by
    unfold W chain
    split_ifs with h
    · by_cases ht : e.1 a = 1 <;> simp [F,ht,SUtwo.price_one,r0]
    · by_cases ht : e.1 a = 1
      · simp only [F,if_pos ht]
        exact y _
      · simp only [F,if_neg ht]
        exact x _
  have pot (t : Per n) : Slice.potential a (F t).1 ≤
      16*r*(Fintype.card (SmallFace a n) : ℝ) := by
    unfold Slice.potential
    calc
      _ ≤ ∑ f : SmallFace a n, 16*r := Finset.sum_le_sum fun f _ => by
        rw [← raw_cost a F t f]
        exact face_le W _ r0 cap
      _ = _ := by simp [nsmul_eq_mul]; ring
  have tr : Slice.transition a X Y 1 ≤ 16*r*(Fintype.card (Tile a n) : ℝ) := by
    unfold Slice.transition
    calc
      _ ≤ ∑ e : Tile a n, 16*r := Finset.sum_le_sum fun e _ => by
        have h := recurring a F 0 e
        rw [zero_add,F0,F1] at h
        rw [← h]
        exact face_le W _ r0 cap
      _ = _ := by simp [nsmul_eq_mul]; ring
  have a0 := pot 0
  have a1 := pot 1
  rw [F0] at a0
  rw [F1] at a1
  unfold openWilsonSlabAction
  linarith only [a0,a1,tr]

/-- A thermal cap with explicit Haar mass pays for the actual
Perron eigenvalue of the open Wilson slab. -/
theorem wilson_open_slab_eigenvalue_cap_lower (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let L := Fintype.card (Tile a n)
    Real.exp (-β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)))) *
      (r*Real.sqrt r/(8*Real.pi))^L ≤ lam μ k := by
  intro μ k L
  let B := {u : SUtwo.El | SUtwo.price u ≤ r}
  let C := Set.univ.pi (fun _ : Tile a n => B)
  let b := r*Real.sqrt r/(8*Real.pi)
  have Bm : MeasurableSet B := measurableSet_le SUtwo.continuous_price.measurable measurable_const
  have Cm : MeasurableSet C := by
    change MeasurableSet (Set.univ.pi (fun _ : Tile a n => B))
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => Bm)
  have cap : b ≤ SUtwo.probHaar.real B := by
    have h : (∫ u, bump r u ∂SUtwo.probHaar) ≤ ∫ u, B.indicator (fun _ => (1:ℝ)) u ∂SUtwo.probHaar := by
      apply integral_mono
      · exact (bump_cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (integrable_const _).indicator Bm
      intro u
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu]
        exact bump_le_one r0 u
      · rw [Set.indicator_of_notMem hu, bump_zero r0 _ (le_of_lt (lt_of_not_ge hu))]
    rw [integral_indicator Bm, setIntegral_const,smul_eq_mul,mul_one] at h
    exact (bump_mean r0 r1).trans h
  have cEq : μ.real C = (SUtwo.probHaar.real B)^L := by
    change ((Measure.pi (fun _ : Tile a n => SUtwo.probHaar))
      (Set.univ.pi (fun _ : Tile a n => B))).toReal = _
    rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow]
    rfl
  have bp : 0 < b := by positivity
  have cL : b^L ≤ μ.real C := by rw [cEq]; exact pow_le_pow_left₀ bp.le cap _
  have cp : 0 < μ.real C := (pow_pos bp _).trans_le cL
  let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  have kb : BM (Function.uncurry K) := open_wilson_slab_kernel_bm hβ
  have lower (X : Leaf SUtwo a n) (hx : X ∈ C) (Y : Leaf SUtwo a n) (hy : Y ∈ C) :
      Real.exp (-β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)))) ≤ K X Y := by
    unfold K
    rw [open_wilson_slab_weight]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (open_wilson_slab_action_on_caps hn r0.le X Y
      (fun e => hx e (Set.mem_univ _)) (fun e => hy e (Set.mem_univ _))) (neg_nonpos.mpr hβ)
  have box := G.mass_box_le_eigenvalue kb (fun X Y => (weight_pos _ _ _ _ _).le) Cm cp lower
  exact (mul_le_mul_of_nonneg_left cL (Real.exp_pos _).le).trans box

/-- The real vacuum path law has an extensive thermal budget at
each spatial cutoff. This bound uses neither periodic-time
normalization nor a mixing estimate for the ground state. -/
theorem wilson_vacuum_slab_thermal_cap_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    let L := Fintype.card (Tile a n)
    let r := β⁻¹
    β/2 * (∫ x, d x*openWilsonSlabAction x.1 x.2 ∂μ.prod μ) ≤
      16*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)) -
        (L:ℝ)*Real.log (r*Real.sqrt r/(8*Real.pi)) := by
  intro μ k d L r
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have r0 : 0 < r := inv_pos.mpr β0
  have r1 : r ≤ 1 := inv_le_one_of_one_le₀ hβ
  have l0 : 0 < lam μ k := (temporal_kernel_ground (a := a) (n := n) β0.le).lam_pos
  let kHalf := heatR (G := SUtwo) (n := n) a (β/2)
  have hHalf := (temporal_kernel_ground (a := a) (n := n) (div_nonneg β0.le (by norm_num : 0 ≤ (2:ℝ)))).lam_pos
  have upperHalf : lam μ kHalf ≤ 1 :=
    (slab_bounds (G := SUtwo) (a := a) (n := n) (div_nonneg β0.le (by norm_num : 0 ≤ (2:ℝ)))).lam_unit.2
  have pressure := wilson_vacuum_slab_thermal_pressure (a := a) (n := n) β0.le
  change β/2 * (∫ x, d x*openWilsonSlabAction x.1 x.2 ∂μ.prod μ) ≤ Real.log (lam μ kHalf/lam μ k) at pressure
  let A := 16*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ))
  let b := r*Real.sqrt r/(8*Real.pi)
  have bp : 0 < b := by positivity
  have cap := wilson_open_slab_eigenvalue_cap_lower (a := a) hn β0.le r0 r1
  have cap' : Real.exp (-A)*b^L ≤ lam μ k := by
    dsimp only at cap
    change Real.exp (-β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)))) * b^L ≤ _ at cap
    have e : -β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ))) = -A := by
      unfold r A
      field_simp
    rwa [e] at cap
  have logCap := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos bp _)) cap'
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ bp.ne'),Real.log_exp,Real.log_pow] at logCap
  have logHalf := Real.log_le_log hHalf upperHalf
  rw [Real.log_one] at logHalf
  rw [Real.log_div hHalf.ne' l0.ne'] at pressure
  change _ ≤ A-(L:ℝ)*Real.log b
  linarith only [pressure,logCap,logHalf]


private def wilsonLeafTranslation (v : Row a n) : Leaf SUtwo a n ≃ᵐ Leaf SUtwo a n :=
  MeasurableEquiv.piCongrLeft (fun _ : Tile a n => SUtwo.El)
    (((Equiv.addRight v).prodCongr (Equiv.refl (Flat a))).symm)

private def wilsonThreadTranslation (v : Row a n) : Thread SUtwo a n ≃ᵐ Thread SUtwo a n :=
  MeasurableEquiv.piCongrLeft (fun _ : Row a n => SUtwo.El) (Equiv.addRight v).symm

private theorem wilson_leaf_translation_apply (v : Row a n) (X : Leaf SUtwo a n) (e : Tile a n) :
    wilsonLeafTranslation v X e = X (e.1+v,e.2) := by
  let E := (Equiv.addRight v).prodCongr (Equiv.refl (Flat a))
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => SUtwo.El) X (E e)
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem wilson_thread_translation_apply (v : Row a n) (X : Thread SUtwo a n) (e : Row a n) :
    wilsonThreadTranslation v X e = X (e+v) := by
  let E := Equiv.addRight v
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => SUtwo.El) X (E e)
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem wilson_leaf_translation_preserving (v : Row a n) :
    MeasurePreserving (wilsonLeafTranslation v) (trans n SUtwo a) (trans n SUtwo a) :=
  measurePreserving_piCongrLeft (fun _ : Tile a n => SUtwo.probHaar) _

private theorem wilson_thread_translation_preserving (v : Row a n) :
    MeasurePreserving (wilsonThreadTranslation v) (threads n SUtwo a) (threads n SUtwo a) :=
  measurePreserving_piCongrLeft (fun _ : Row a n => SUtwo.probHaar) _

private theorem wilson_spatial_loop_translate (v : Row a n) (X : Leaf SUtwo a n)
    (f : SmallFace a n) :
    smallLoop a (wilsonLeafTranslation v X) f = smallLoop a X (f.1+v,f.2) := by
  simp [smallLoop,wilson_leaf_translation_apply,forward,add_left_comm,add_comm]

private theorem wilson_temporal_loop_translate (v : Row a n) (X Y : Leaf SUtwo a n)
    (T : Thread SUtwo a n) (e : Tile a n) :
    connect a (wilsonLeafTranslation v X) (wilsonLeafTranslation v Y)
      (wilsonThreadTranslation v T) e = connect a X Y T (e.1+v,e.2) := by
  have h : forward a e.1 e.2+v = forward a (e.1+v) e.2 := by unfold forward; abel
  simp only [connect,wilson_leaf_translation_apply,wilson_thread_translation_apply,h]

private theorem wilson_weight_translate (β : ℝ) (v : Row a n) (X Y : Leaf SUtwo a n)
    (T : Thread SUtwo a n) :
    Slice.weight a β (wilsonLeafTranslation v X) (wilsonLeafTranslation v Y)
        (wilsonThreadTranslation v T) = Slice.weight a β X Y T := by
  have spatial (X : Leaf SUtwo a n) : Slice.potential a (wilsonLeafTranslation v X) =
      Slice.potential a X := by
    unfold Slice.potential
    simp_rw [wilson_spatial_loop_translate]
    exact Equiv.sum_comp ((Equiv.addRight v).prodCongr (Equiv.refl (Pair a)))
      (fun f : SmallFace a n => SUtwo.price (smallLoop a X f))
  have time : Slice.transition a (wilsonLeafTranslation v X) (wilsonLeafTranslation v Y)
      (wilsonThreadTranslation v T) = Slice.transition a X Y T := by
    unfold Slice.transition
    simp_rw [wilson_temporal_loop_translate]
    exact Equiv.sum_comp ((Equiv.addRight v).prodCongr (Equiv.refl (Flat a)))
      (fun e : Tile a n => SUtwo.price (connect a X Y T e))
  unfold Slice.weight evenPart
  rw [spatial X,spatial Y,time]

private theorem wilson_heat_translate (β : ℝ) (v : Row a n) (X Y : Leaf SUtwo a n) :
    heatR a β (wilsonLeafTranslation v X) (wilsonLeafTranslation v Y) = heatR a β X Y := by
  unfold heatR
  rw [← (wilson_thread_translation_preserving v).integral_comp']
  simp_rw [wilson_weight_translate]

private theorem wilson_vacuum_two_slice_translation {β : ℝ} (hβ : 0 ≤ β)
    (v : Row a n) (X Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    d (wilsonLeafTranslation v X,wilsonLeafTranslation v Y) = d (X,Y) := by
  intro μ k d
  have h (X : Leaf SUtwo a n) : top μ k (wilsonLeafTranslation v X) = top μ k X :=
    (slab_bounds (G := SUtwo) (a := a) (n := n) hβ).top_invariant (wilsonLeafTranslation v)
      (wilson_leaf_translation_preserving v) (wilson_heat_translate β v) X
  have W := wilson_weight_translate β v X Y 1
  have t : wilsonThreadTranslation v (1 : Thread SUtwo a n) = 1 := by
    funext e
    rw [wilson_thread_translation_apply]
    rfl
  rw [t] at W
  unfold d groundTwoSliceDensity
  dsimp only [Prod.fst,Prod.snd]
  rw [h X,h Y,W]


private theorem wilson_haar_heat_radial (s : ℝ) :
    (∫ u, Real.exp (-s*SUtwo.price u) ∂SUtwo.probHaar) = (2/Real.pi)*Radial.A s := by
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


private theorem wilson_haar_heat_half_upper {β : ℝ} (β0 : 0 < β) :
    (∫ u, Real.exp (-(β/2)*SUtwo.price u) ∂SUtwo.probHaar) ≤
      16/(Real.pi*β*Real.sqrt β) := by
  rw [wilson_haar_heat_radial]
  have r := Radial.A_upper (show 0 < β/2 by positivity)
  have sq : Real.sqrt (β/2) = Real.sqrt β/Real.sqrt 2 := by
    rw [Real.sqrt_div β0.le]
  rw [sq] at r
  have ex : Real.exp (-(1/2:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2/Real.pi)
  refine h.trans ?_
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have βs := Real.sqrt_pos.mpr β0
  have pi := Real.pi_pos
  have t : (2/Real.pi)*(2*Real.sqrt 2*Real.exp (-(1/2:ℝ))/(β/2*(Real.sqrt β/Real.sqrt 2))) =
      16/(Real.pi*β*Real.sqrt β)*Real.exp (-(1/2:ℝ)) := by
    have ne2 : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [pi.ne',β0.ne',βs.ne',ne2]
    nlinarith only [s2]
  rw [t]
  exact (mul_le_mul_of_nonneg_left ex (by positivity)).trans_eq (mul_one _)

private theorem wilson_open_slab_eigenvalue_kinetic_upper {s : ℝ} (hs : 0 ≤ s) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a s
    lam μ k ≤ (∫ u, Real.exp (-s*SUtwo.price u) ∂SUtwo.probHaar)^(Fintype.card (Tile a n)) := by
  intro μ k
  let K := fun X Y : Leaf SUtwo a n => Slice.weight a s X Y 1
  let h := top μ k
  let G := temporal_kernel_ground (a := a) (n := n) hs
  let C := (∫ u, Real.exp (-s*SUtwo.price u) ∂SUtwo.probHaar)^(Fintype.card (Tile a n))
  have hb : BM (Function.uncurry K) := open_wilson_slab_kernel_bm hs
  have row (X : Leaf SUtwo a n) : (∫ Y, K X Y ∂μ) ≤ C := by
    have kin (Y : Leaf SUtwo a n) : K X Y ≤ ∏ e : Tile a n, Real.exp (-s*SUtwo.price (X e*(Y e)⁻¹)) := by
      rw [show K X Y = Slice.weight a s X Y 1 from rfl,weight_one,kin_prod]
      have even (Z : Leaf SUtwo a n) : evenPart a s Z ≤ 1 := by
        unfold evenPart
        have pos := mul_nonneg hs (potential_nonneg a Z)
        exact Real.exp_le_one_iff.mpr (by linarith only [pos])
      have p0 : 0 ≤ ∏ e : Tile a n, Real.exp (-s*SUtwo.price (X e*(Y e)⁻¹)) :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have m := mul_le_mul (even X) (le_refl (∏ e : Tile a n, Real.exp (-s*SUtwo.price (X e*(Y e)⁻¹))))
        p0 (by norm_num : (0:ℝ) ≤ 1)
      simpa only [one_mul,mul_one] using
        mul_le_mul m (even Y) (Real.exp_pos _).le (mul_nonneg zero_le_one p0)
    have c : Continuous (fun Y : Leaf SUtwo a n =>
      ∏ e : Tile a n, Real.exp (-s*SUtwo.price (X e*(Y e)⁻¹))) := by
      apply continuous_finsetProd
      intro e _
      exact Real.continuous_exp.comp (continuous_const.mul
        (SUtwo.continuous_price.comp (continuous_const.mul (continuous_apply e).inv)))
    have hkin := integral_mono (μ := μ)
      (Replica.bm_comp hb (measurable_const.prodMk measurable_id)).int
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) kin
    refine hkin.trans_eq ?_
    unfold C μ Slice.trans
    rw [integral_fintype_prod_eq_prod (f := fun e u => Real.exp (-s*SUtwo.price (X e*u⁻¹)))]
    have eq (e : Tile a n) :
        (∫ u, Real.exp (-s*SUtwo.price (X e*u⁻¹)) ∂SUtwo.probHaar) =
          ∫ u, Real.exp (-s*SUtwo.price u) ∂SUtwo.probHaar := by
      have H := (SUtwo.preserve_two_sided (X e) 1).comp SUtwo.preserve_inv
      have cm : Measurable (fun u => Real.exp (-s*SUtwo.price u)) :=
        (measurable_const.mul SUtwo.continuous_price.measurable).exp
      have e := integral_map (μ := SUtwo.probHaar) H.measurable.aemeasurable cm.aestronglyMeasurable
      rw [H.map_eq] at e
      simpa only [Function.comp_apply,mul_one] using e.symm
    simp_rw [eq,Finset.prod_const,Finset.card_univ]
  have hb2 : BM (fun z : Leaf SUtwo a n × Leaf SUtwo a n => K z.1 z.2*h z.2) :=
    hb.mul (Replica.bm_comp G.bm measurable_snd)
  have swapped := integral_integral_swap (μ := μ) (ν := μ) (f := fun X Y => K X Y*h Y)
    (hb2.int (μ := μ.prod μ))
  have eigen : (∫ X, ∫ Y, K X Y*h Y ∂μ ∂μ) = lam μ k*(∫ X,h X ∂μ) := by
    change (∫ X, op μ K h X ∂μ) = _
    have he (X) : op μ K h X = lam μ k*h X := G.eigen X
    simp_rw [he,integral_const_mul]
  rw [eigen] at swapped
  have rhs (Y : Leaf SUtwo a n) : (∫ X, K X Y*h Y ∂μ) ≤ C*h Y := by
    rw [integral_mul_const]
    have sym (X : Leaf SUtwo a n) : K X Y = K Y X := by
      unfold K
      rw [weight_one,weight_one,kin_prod,kin_prod]
      have hk : (∏ e : Tile a n, Real.exp (-s*SUtwo.price (X e*(Y e)⁻¹))) =
          ∏ e : Tile a n, Real.exp (-s*SUtwo.price (Y e*(X e)⁻¹)) := by
        apply Finset.prod_congr rfl
        intro e _
        rw [← SUtwo.price_inv (X e*(Y e)⁻¹),mul_inv_rev,inv_inv]
      rw [hk]
      ring
    simp_rw [sym]
    exact mul_le_mul_of_nonneg_right (row Y) (G.weight.pos Y).le
  have e := integral_mono (μ := μ) (hb2.int (μ := μ.prod μ)).integral_prod_right (G.bm.int.const_mul C) rhs
  rw [integral_const_mul,← swapped] at e
  have p : 0 < ∫ y,h y ∂μ := by
    obtain ⟨c,c0,hc⟩ := G.low
    exact c0.trans_le (by simpa using integral_mono (μ := μ) (integrable_const c) G.bm.int hc)
  exact le_of_mul_le_mul_right e p

/-- In the vacuum pressure comparison the same thermal Haar power occurs
in the lower cap at full coupling and the upper kinetic bound at half
coupling. Cancelling those powers gives an extensive constant uniform
in both the side length and the coupling. -/
theorem wilson_vacuum_slab_uniform_thermal_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    let L := Fintype.card (Tile a n)
    β/2*(∫ x,d x*openWilsonSlabAction x.1 x.2 ∂μ.prod μ) ≤
      16*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)) + (L:ℝ)*Real.log 128 := by
  intro μ k d L
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  let r := β⁻¹
  let A := 16*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ))
  let b := r*Real.sqrt r/(8*Real.pi)
  let kHalf := heatR (G := SUtwo) (n := n) a (β/2)
  have bp : 0 < b := by dsimp [b,r]; positivity
  have cap := wilson_open_slab_eigenvalue_cap_lower (a := a) hn β0.le (inv_pos.mpr β0)
    (inv_le_one_of_one_le₀ hβ)
  have cap' : Real.exp (-A)*b^L ≤ lam μ k := by
    change Real.exp (-β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ)))) * b^L ≤ _ at cap
    have e : -β*(16*r*((Fintype.card (SmallFace a n):ℝ)+(L:ℝ))) = -A := by
      unfold r A
      field_simp
    rwa [e] at cap
  have kinEq : 16/(Real.pi*β*Real.sqrt β) = 128*b := by
    unfold b r
    rw [Real.sqrt_inv]
    have ps := (Real.sqrt_pos.mpr β0).ne'
    field_simp [(Real.pi_pos).ne',β0.ne',ps]
    <;> ring
  have upper := wilson_open_slab_eigenvalue_kinetic_upper (a := a) (n := n)
    (div_nonneg β0.le two_pos.le)
  have ub : lam μ kHalf ≤ (128*b)^L := by
    exact upper.trans (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
      (kinEq ▸ wilson_haar_heat_half_upper β0) _)
  have lo := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos bp _)) cap'
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ bp.ne'),Real.log_exp,Real.log_pow] at lo
  have l0 : 0 < lam μ k := (temporal_kernel_ground (a := a) (n := n) β0.le).lam_pos
  have lH : 0 < lam μ kHalf :=
    (temporal_kernel_ground (a := a) (n := n) (div_nonneg β0.le two_pos.le)).lam_pos
  have hi := Real.log_le_log lH ub
  rw [Real.log_pow,Real.log_mul (by norm_num : (128:ℝ) ≠ 0) bp.ne'] at hi
  have pressure := wilson_vacuum_slab_thermal_pressure (a := a) (n := n) β0.le
  change β/2*(∫ x,d x*openWilsonSlabAction x.1 x.2 ∂μ.prod μ) ≤ Real.log (lam μ kHalf / lam μ k) at pressure
  rw [Real.log_div lH.ne' l0.ne'] at pressure
  change _ ≤ A+(L:ℝ)*Real.log 128
  linarith only [lo,hi,pressure]

private theorem wilson_vacuum_local_orbit_thermal_mean {β C : ℝ} (β0 : 0 ≤ β)
    (price : Row a n → (Leaf SUtwo a n × Leaf SUtwo a n) → ℝ)
    (pb : ∀ v, BM (price v))
    (shift : ∀ r v p, price v (wilsonLeafTranslation r p.1,wilsonLeafTranslation r p.2) =
      price (v+r) p)
    (sumBudget : ∀ p, (∑ v, price v p) ≤ openWilsonSlabAction p.1 p.2) (v : Row a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    (β/2*(∫ p, d p*openWilsonSlabAction p.1 p.2 ∂μ.prod μ) ≤
      (Fintype.card (Row a n):ℝ)*C) →
    β/2*(∫ p, d p * price v p ∂μ.prod μ) ≤ C := by
  intro μ k d budget
  let J := fun v => ∫ p, d p * price v p ∂μ.prod μ
  have db : BM d := (temporal_kernel_ground (a := a) (n := n) β0).two_slice_density_bm
    (open_wilson_slab_kernel_bm β0)
  have translate (w : Row a n) : J (v+w) = J v := by
    let T := (wilsonLeafTranslation w).prodCongr (wilsonLeafTranslation w)
    have pres : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
      (wilson_leaf_translation_preserving w).prod (wilson_leaf_translation_preserving w)
    let g : Leaf SUtwo a n × Leaf SUtwo a n → ℝ := fun p => d p*price v p
    have flip (p) : g (T p) = d p * price (v+w) p := by
      change d (wilsonLeafTranslation w p.1,wilsonLeafTranslation w p.2) *
        price v (wilsonLeafTranslation w p.1,wilsonLeafTranslation w p.2) = _
      have de : d (wilsonLeafTranslation w p.1,wilsonLeafTranslation w p.2) = d p :=
        wilson_vacuum_two_slice_translation β0 w p.1 p.2
      rw [de,shift]
    have h := pres.integral_comp T.measurableEmbedding g
    simp_rw [flip] at h
    exact h
  have all (w : Row a n) : J w = J v := by
    have h := translate (w-v)
    simpa [add_sub_cancel] using h
  let energyMean := ∫ p, d p*openWilsonSlabAction p.1 p.2 ∂μ.prod μ
  have avg : (Fintype.card (Row a n):ℝ)*J v ≤ energyMean := by
    have H : (∑ w : Row a n, J w) ≤ energyMean := by
      unfold J energyMean
      rw [← integral_finsetSum Finset.univ (fun w _ => ((db.mul (pb w)).int (μ := μ.prod μ)))]
      have b : BM (Function.uncurry (openWilsonSlabAction (a := a) (n := n))) := by
        have c := open_wilson_slab_action_continuous (a := a) (n := n)
        obtain ⟨M,hM⟩ := (isCompact_univ.image c.abs).bddAbove
        exact ⟨c.measurable,M,fun x => hM ⟨x,Set.mem_univ _,rfl⟩⟩
      refine integral_mono (μ := μ.prod μ)
        (integrable_finsetSum _ (fun w _ => (db.mul (pb w)).int)) (db.mul b).int (fun p => ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sumBudget p) ?_
      have G := temporal_kernel_ground (a := a) (n := n) β0
      exact div_nonneg (mul_nonneg (mul_nonneg (G.weight.pos _).le (Slice.weight_pos _ _ _ _ _).le)
        (G.weight.pos _).le) (mul_pos G.lam_pos G.sq_int_pos).le
    simpa only [all,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using H
  have cPos : 0 < (Fintype.card (Row a n):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ cPos
  have lin := (mul_le_mul_of_nonneg_left avg (div_nonneg β0 (by norm_num : (0:ℝ) ≤ 2))).trans budget
  change (Fintype.card (Row a n):ℝ)*(β/2*J v) ≤ _
  exact (show (Fintype.card (Row a n):ℝ)*(β/2*J v) =
    β/2*((Fintype.card (Row a n):ℝ)*J v) by ring).le.trans lin

private theorem wilson_vacuum_temporal_link_thermal_mean_from_slab {β C : ℝ} (hβ : 0 ≤ β) (e : Tile a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    (β/2*(∫ p, d p*openWilsonSlabAction p.1 p.2 ∂μ.prod μ) ≤
      (Fintype.card (Row a n):ℝ)*C) →
    β/2*(∫ p, d p*SUtwo.price (connect a p.1 p.2 1 e) ∂μ.prod μ) ≤ C := by
  intro μ k d budget
  let price := fun v (p : Leaf SUtwo a n × Leaf SUtwo a n) =>
    SUtwo.price (connect a p.1 p.2 1 (v,e.2))
  have c (v) : Continuous (price v) := by unfold price connect; fun_prop
  have pb (v) : BM (price v) := by
    refine ⟨(c v).measurable,2,fun p => ?_⟩
    rw [abs_of_nonneg (SUtwo.price_range _).1]
    exact (SUtwo.price_range _).2
  have translate (r v) (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      price v (wilsonLeafTranslation r p.1,wilsonLeafTranslation r p.2) = price (v+r) p := by
    unfold price
    have E : (wilsonThreadTranslation r) (1 : Thread SUtwo a n) = 1 := by
      funext e
      rw [wilson_thread_translation_apply]
      rfl
    have h := wilson_temporal_loop_translate r p.1 p.2 (1 : Thread SUtwo a n) (v,e.2)
    rw [E] at h
    rw [h]
  have sumBudget (p) : (∑ v, price v p) ≤ openWilsonSlabAction p.1 p.2 := by
    let F := fun e : Tile a n => SUtwo.price (connect a p.1 p.2 1 e)
    let I := (Finset.univ : Finset (Row a n)).image (fun v => (v,e.2))
    have eq : (∑ e ∈ I, F e) = ∑ v : Row a n, F (v,e.2) :=
      Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)
    change (∑ v : Row a n, F (v,e.2)) ≤ _
    rw [← eq]
    have h : (∑ e ∈ I, F e) ≤ Slice.transition a p.1 p.2 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => (SUtwo.price_range _).1)
    exact h.trans (le_add_of_nonneg_right
      (div_nonneg (add_nonneg (potential_nonneg a p.1) (potential_nonneg a p.2)) (by norm_num)))
  exact wilson_vacuum_local_orbit_thermal_mean hβ price pb translate sumBudget e.1 budget


private theorem wilson_vacuum_spatial_face_thermal_mean_from_slab {β C : ℝ} (hβ : 0 ≤ β) (f : SmallFace a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    (β/2*(∫ p, d p*openWilsonSlabAction p.1 p.2 ∂μ.prod μ) ≤
      (Fintype.card (Row a n):ℝ)*C) →
    β/4*(∫ p, d p*SUtwo.price (smallLoop a p.1 f) ∂μ.prod μ) ≤ C := by
  intro μ k d budget
  let price := fun v (p : Leaf SUtwo a n × Leaf SUtwo a n) =>
    SUtwo.price (smallLoop a p.1 (v,f.2))/2
  have c (v) : Continuous (price v) :=
    ((SUtwo.continuous_price.comp (small_con a (v,f.2))).comp continuous_fst).div_const 2
  have pb (v) : BM (price v) := by
    refine ⟨(c v).measurable,1,fun p => ?_⟩
    unfold price
    rw [abs_of_nonneg (div_nonneg (SUtwo.price_range _).1 (by norm_num)),div_le_one (by norm_num)]
    exact (SUtwo.price_range _).2
  have translate (r v) (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      price v (wilsonLeafTranslation r p.1,wilsonLeafTranslation r p.2) = price (v+r) p := by
    unfold price
    rw [wilson_spatial_loop_translate]
  have sumBudget (p) : (∑ v, price v p) ≤ openWilsonSlabAction p.1 p.2 := by
    let F := fun v : SmallFace a n => SUtwo.price (smallLoop a p.1 v)
    let I := (Finset.univ : Finset (Row a n)).image (fun v => (v,f.2))
    have eq : (∑ e ∈ I, F e) = ∑ v : Row a n, F (v,f.2) :=
      Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)
    change (∑ v : Row a n, F (v,f.2)/2) ≤ _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← eq]
    have h : (∑ e ∈ I, F e) ≤ Slice.potential a p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => (SUtwo.price_range _).1)
    have p₀ := potential_nonneg (a := a) p.2
    have t₀ := transition_nonneg a p.1 p.2 1
    unfold openWilsonSlabAction
    linarith only [h,p₀,t₀]
  have h := wilson_vacuum_local_orbit_thermal_mean hβ price pb translate sumBudget f.1 budget
  change β/2*(∫ p, d p*(SUtwo.price (smallLoop a p.1 f)/2) ∂μ.prod μ) ≤ _ at h
  have e (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      d p*(SUtwo.price (smallLoop a p.1 f)/2) = (d p*SUtwo.price (smallLoop a p.1 f))/2 := by ring
  simp_rw [e,integral_div] at h
  linarith only [h]
/-- The per-orbit thermal budget in the stationary vacuum transfer.
It is independent of both the cutoff side and the coupling. -/
def wilsonVacuumLocalThermalConstant (a : Axis) : ℝ :=
  16*((Fintype.card (Pair a):ℝ)+(Fintype.card (Flat a):ℝ)) +
    (Fintype.card (Flat a):ℝ)*Real.log 128

theorem wilson_vacuum_temporal_link_thermal_mean (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (e : Tile a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    let r := β⁻¹
    β/2 * (∫ p, d p * SUtwo.price (connect a p.1 p.2 1 e) ∂μ.prod μ) ≤
      16*((Fintype.card (Pair a):ℝ)+(Fintype.card (Flat a):ℝ)) -
        (Fintype.card (Flat a):ℝ)*Real.log (r*Real.sqrt r/(8*Real.pi)) := by
  intro μ k d r
  apply wilson_vacuum_temporal_link_thermal_mean_from_slab (zero_le_one.trans hβ) e
  have cap := wilson_vacuum_slab_thermal_cap_mean (a := a) (n := n) hn hβ
  dsimp only at cap
  rw [show (Fintype.card (SmallFace a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Pair a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Pair a),
      show (Fintype.card (Tile a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Flat a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Flat a)] at cap
  exact cap.trans_eq (by ring)


theorem wilson_vacuum_spatial_face_thermal_mean (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (f : SmallFace a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    let r := β⁻¹
    β/4 * (∫ p, d p * SUtwo.price (smallLoop a p.1 f) ∂μ.prod μ) ≤
      16*((Fintype.card (Pair a):ℝ)+(Fintype.card (Flat a):ℝ)) -
        (Fintype.card (Flat a):ℝ)*Real.log (r*Real.sqrt r/(8*Real.pi)) := by
  intro μ k d r
  apply wilson_vacuum_spatial_face_thermal_mean_from_slab (zero_le_one.trans hβ) f
  have cap := wilson_vacuum_slab_thermal_cap_mean (a := a) (n := n) hn hβ
  dsimp only at cap
  rw [show (Fintype.card (SmallFace a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Pair a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Pair a),
      show (Fintype.card (Tile a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Flat a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Flat a)] at cap
  exact cap.trans_eq (by ring)


theorem wilson_vacuum_temporal_link_uniform_thermal_mean (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (e : Tile a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    β/2 * (∫ p, d p * SUtwo.price (connect a p.1 p.2 1 e) ∂μ.prod μ) ≤ wilsonVacuumLocalThermalConstant a := by
  intro μ k d
  apply wilson_vacuum_temporal_link_thermal_mean_from_slab (zero_le_one.trans hβ) e
  have cap := wilson_vacuum_slab_uniform_thermal_mean (a := a) (n := n) hn hβ
  dsimp only at cap
  unfold wilsonVacuumLocalThermalConstant
  rw [show (Fintype.card (SmallFace a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Pair a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Pair a),
      show (Fintype.card (Tile a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Flat a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Flat a)] at cap
  exact cap.trans_eq (by ring)


theorem wilson_vacuum_spatial_face_uniform_thermal_mean (hn : 2 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (f : SmallFace a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let d := groundTwoSliceDensity μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) (top μ k)
    β/4 * (∫ p, d p * SUtwo.price (smallLoop a p.1 f) ∂μ.prod μ) ≤ wilsonVacuumLocalThermalConstant a := by
  intro μ k d
  apply wilson_vacuum_spatial_face_thermal_mean_from_slab (zero_le_one.trans hβ) f
  have cap := wilson_vacuum_slab_uniform_thermal_mean (a := a) (n := n) hn hβ
  dsimp only at cap
  unfold wilsonVacuumLocalThermalConstant
  rw [show (Fintype.card (SmallFace a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Pair a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Pair a),
      show (Fintype.card (Tile a n):ℝ) =
      (Fintype.card (Row a n):ℝ)*(Fintype.card (Flat a):ℝ) by
        exact_mod_cast Fintype.card_prod (Row a n) (Flat a)] at cap
  exact cap.trans_eq (by ring)



end
end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumBridgeVariance

/-! Finite conditional coverage of general Wilson readouts. Each coordinate
is charged at its elimination in the actual conditional product law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Slice YM.Wilson YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion

noncomputable section

section Product

variable {I U : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U] [LocallyCompactSpace U]
  [MeasurableSpace U] [BorelSpace U]

private def spliceLinks (S : Finset I) (x y : I → U) : I → U :=
  fun i => if i ∈ S then y i else x i

omit [Fintype I] [CompactSpace U] [SecondCountableTopology U]
  [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U] in
private theorem spliceLinks_cont (S : Finset I) :
    Continuous (fun p : (I → U) × (I → U) => spliceLinks S p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [spliceLinks, hi, Function.comp_def] using (continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : (I → U) × (I → U) → (I → U)))
  · simpa [spliceLinks, hi, Function.comp_def] using (continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : (I → U) × (I → U) → (I → U)))

variable (ν : I → Measure U) [∀ i, IsProbabilityMeasure (ν i)]

omit [CompactSpace U] [LocallyCompactSpace U] in
private theorem spliceLinks_preserving (S : Finset I) :
    MeasurePreserving (fun p : (I → U) × (I → U) => spliceLinks S p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  have hm := (spliceLinks_cont (U := U) S).measurable
  refine ⟨hm, (Measure.pi_eq (μ := ν) fun A hA => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  have pre :
      (fun p : (I → U) × (I → U) => spliceLinks S p.1 p.2) ⁻¹' (Set.univ.pi A) =
      (Set.univ.pi fun i => if i ∈ S then Set.univ else A i) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then A i else Set.univ) := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, spliceLinks]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        by_cases hi : i ∈ S <;> simp [hi] <;> simpa [hi] using h i
    · rintro ⟨hx,hy⟩ i
      by_cases hi : i ∈ S
      · simpa [hi] using hy i
      · simpa [hi] using hx i
  rw [pre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]

private def linkAverage (S : Finset I) (f : (I → U) → ℝ) (x : I → U) : ℝ :=
  ∫ y, f (spliceLinks S x y) ∂Measure.pi ν

private theorem linkAverage_cont (S : Finset I) {f : (I → U) → ℝ} (cf : Continuous f) :
    Continuous (linkAverage ν S f) := by
  unfold linkAverage
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := Measure.pi ν)
      (f := fun x y => f (spliceLinks S x y)) (cf.comp (spliceLinks_cont S)) isCompact_univ)

omit [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U]
  [LocallyCompactSpace U] [BorelSpace U] [∀ i, IsProbabilityMeasure (ν i)] in
private theorem linkAverage_eq_of_agree (S : Finset I) (f : (I → U) → ℝ)
    {x z : I → U} (agree : ∀ i ∉ S, x i = z i) :
    linkAverage ν S f x = linkAverage ν S f z := by
  unfold linkAverage
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  apply congrArg f
  funext i
  by_cases hi : i ∈ S <;> simp [spliceLinks, hi, agree]

omit [LocallyCompactSpace U] in
private theorem spliceLinks_integral (S : Finset I) {f : (I → U) → ℝ} (cf : Continuous f) :
    (∫ x, ∫ y, f (spliceLinks S x y) ∂Measure.pi ν ∂Measure.pi ν) =
      ∫ x, f x ∂Measure.pi ν := by
  let j := fun p : (I → U) × (I → U) => spliceLinks S p.1 p.2
  let μ := Measure.pi ν
  have J := spliceLinks_preserving ν S
  have int : Integrable (f ∘ j) (μ.prod μ) :=
    (cf.comp (spliceLinks_cont S)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have aes : AEStronglyMeasurable f ((μ.prod μ).map j) := by
    rw [show (μ.prod μ).map j = μ from J.map_eq]
    exact cf.aestronglyMeasurable
  calc
    _ = ∫ p, (f ∘ j) p ∂μ.prod μ := (integral_prod _ int).symm
    _ = ∫ x, f x ∂(μ.prod μ).map j := (integral_map J.measurable.aemeasurable aes).symm
    _ = _ := by rw [show (μ.prod μ).map j = μ from J.map_eq]

omit [LocallyCompactSpace U] in
private theorem linkAverage_union (S T : Finset I) {f : (I → U) → ℝ} (cf : Continuous f) :
    linkAverage ν T (linkAverage ν S f) = linkAverage ν (S ∪ T) f := by
  funext x
  let g := fun y => f (spliceLinks (S ∪ T) x y)
  have cg : Continuous g :=
    cf.comp ((spliceLinks_cont _).comp (continuous_const.prodMk continuous_id))
  have h (z y : I → U) : spliceLinks S (spliceLinks T x z) y =
      spliceLinks (S ∪ T) x (spliceLinks S z y) := by
    funext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [spliceLinks, hs, ht]
  simpa only [linkAverage, h, g] using spliceLinks_integral ν S cg

private def pairLoss (S : Finset I) (f : (I → U) → ℝ) : ℝ :=
  (∫ x, ∫ y, (f x - f (spliceLinks S x y))^2 ∂Measure.pi ν ∂Measure.pi ν) / 2

private theorem pairLoss_energy (S : Finset I) {f : (I → U) → ℝ} (cf : Continuous f) :
    pairLoss ν S f = (∫ x, f x^2 ∂Measure.pi ν) -
      ∫ x, (linkAverage ν S f x)^2 ∂Measure.pi ν := by
  let μ := Measure.pi ν
  let g := linkAverage ν S f
  have gc : Continuous g := linkAverage_cont ν S cf
  have int (h : (I → U) → ℝ) (ch : Continuous h) : Integrable h μ :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have slice (x : I → U) : Continuous (fun y => f (spliceLinks S x y)) :=
    cf.comp ((spliceLinks_cont _).comp (continuous_const.prodMk continuous_id))
  have mixpoint (x : I → U) :
      (∫ y, (f*g) (spliceLinks S x y) ∂μ) = (g*g) x := by
    have same (y : I → U) : g (spliceLinks S x y) = g x :=
      linkAverage_eq_of_agree ν S f (fun i hi => by simp [spliceLinks, hi])
    change (∫ y, f (spliceLinks S x y) * g (spliceLinks S x y) ∂μ) = _
    simp_rw [same, integral_mul_const]
    rfl
  have mix : (∫ x, f x * g x ∂μ) = ∫ x, g x * g x ∂μ := by
    calc
      _ = ∫ x, ∫ y, (f*g) (spliceLinks S x y) ∂μ ∂μ :=
        (spliceLinks_integral ν S (cf.mul gc)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall mixpoint)
  let L := linkAverage ν S (fun x => f x^2)
  have lc : Continuous L := linkAverage_cont ν S (cf.pow 2)
  have expand (x : I → U) :
      (∫ y, (f x - f (spliceLinks S x y))^2 ∂μ) =
        f x^2 + L x - 2*(f x*g x) := by
    have eq (y : I → U) : (f x - f (spliceLinks S x y))^2 =
        (f x^2 + (f (spliceLinks S x y))^2) - (2*f x)*f (spliceLinks S x y) := by ring
    simp_rw [eq]
    rw [integral_sub (f := fun y => f x^2 + (f (spliceLinks S x y))^2)
      (g := fun y => (2*f x)*f (spliceLinks S x y))
      ((integrable_const _).add (int _ ((slice x).pow 2)))
      (int _ ((slice x).const_mul _)),
      integral_add (f := fun _ => f x^2) (g := fun y => (f (spliceLinks S x y))^2)
        (integrable_const _) (int _ ((slice x).pow 2)), integral_const, integral_const_mul]
    simp only [probReal_univ,smul_eq_mul,one_mul]
    change f x^2 + L x - (2*f x)*g x = _
    ring
  have normL : (∫ x, L x ∂μ) = ∫ x, f x^2 ∂μ := spliceLinks_integral ν S (cf.pow 2)
  change (∫ x, ∫ y, (f x - f (spliceLinks S x y))^2 ∂μ ∂μ) / 2 = _
  rw [integral_congr_ae (Eventually.of_forall expand)]
  have A := int _ (cf.pow 2)
  have B := int _ lc
  have M := int _ (cf.mul gc)
  rw [integral_sub (f := fun x => f x^2 + L x) (g := fun x => 2*(f x*g x)) (A.add B) (M.const_mul _),
    integral_add (f := fun x => f x^2) (g := L) A B, integral_const_mul, normL, mix]
  simp only [pow_two]
  ring

omit [DecidableEq I] [CompactSpace U] [SecondCountableTopology U] [LocallyCompactSpace U] in
private theorem eval_link_integral (i : I) {f : U → ℝ} (cf : Continuous f) :
    (∫ y, f (y i) ∂Measure.pi ν) = ∫ u, f u ∂ν i := by
  have h := measurePreserving_eval ν i
  have em : AEStronglyMeasurable f ((Measure.pi ν).map (Function.eval i)) := by
    rw [h.map_eq]
    exact cf.aestronglyMeasurable
  calc
    _ = ∫ u, f u ∂(Measure.pi ν).map (Function.eval i) :=
      (integral_map h.measurable.aemeasurable em).symm
    _ = _ := by rw [h.map_eq]

omit [Fintype I] [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U]
  [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U] in
private theorem spliceLinks_singleton (i : I) (x y : I → U) :
    spliceLinks {i} x y = Function.update x i (y i) := by
  funext d
  by_cases h : d = i <;> simp [spliceLinks, h, Function.update_of_ne]

private def linkMean (i : I) (f : (I → U) → ℝ) (x : I → U) : ℝ :=
  ∫ u, f (Function.update x i u) ∂ν i

private def linkPairLoss (i : I) (f : (I → U) → ℝ) : ℝ :=
  (∫ x, ∫ u, (f x - f (Function.update x i u))^2 ∂ν i ∂Measure.pi ν) / 2

omit [CompactSpace U] [SecondCountableTopology U] [LocallyCompactSpace U] in
private theorem linkMean_eq (i : I) {f : (I → U) → ℝ} (cf : Continuous f) :
    linkMean ν i f = linkAverage ν {i} f := by
  funext x
  unfold linkMean linkAverage
  simp_rw [spliceLinks_singleton]
  exact (eval_link_integral ν i (cf.comp (continuous_const.update i continuous_id))).symm

omit [CompactSpace U] [SecondCountableTopology U] [LocallyCompactSpace U] in
private theorem linkPairLoss_eq (i : I) {f : (I → U) → ℝ} (cf : Continuous f) :
    linkPairLoss ν i f = pairLoss ν {i} f := by
  unfold linkPairLoss pairLoss
  simp_rw [spliceLinks_singleton]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact (eval_link_integral ν i
    ((continuous_const.sub (cf.comp (continuous_const.update i continuous_id))).pow 2)).symm

private def linkSweep (f : (I → U) → ℝ) : List I → ℝ
  | [] => 0
  | i :: is => linkPairLoss ν i f + linkSweep (linkMean ν i f) is

private theorem linkSweep_eq (is : List I) {f : (I → U) → ℝ} (cf : Continuous f) :
    linkSweep ν f is = pairLoss ν is.toFinset f := by
  induction is generalizing f with
  | nil =>
    have h (x y : I → U) : spliceLinks ∅ x y = x := by funext i; simp [spliceLinks]
    simp [linkSweep, pairLoss, h]
  | cons i is ih =>
    simp only [linkSweep, List.toFinset_cons]
    rw [linkPairLoss_eq ν i cf, linkMean_eq ν i cf, ih (linkAverage_cont ν {i} cf),
      pairLoss_energy ν {i} cf,
      pairLoss_energy ν is.toFinset (linkAverage_cont ν {i} cf),
      linkAverage_union ν {i} is.toFinset cf, pairLoss_energy ν (insert i is.toFinset) cf,
      Finset.singleton_union]
    ring

private theorem linkSweep_covers_variance (is : List I) {f : (I → U) → ℝ}
    (cf : Continuous f) (reads : ∀ x y, f (spliceLinks is.toFinset x y) = f y) :
    let μ := Measure.pi ν
    let m := ∫ x, f x ∂μ
    linkSweep ν f is = ∫ x, (f x-m)^2 ∂μ := by
  intro μ m
  have e (x : I → U) : linkAverage ν is.toFinset f x = m := by
    unfold linkAverage
    exact integral_congr_ae (Eventually.of_forall (reads x))
  rw [linkSweep_eq ν is cf, pairLoss_energy ν _ cf]
  simp_rw [e, integral_const, probReal_univ, smul_eq_mul, one_mul]
  symm
  have ep (x : I → U) : (f x - m)^2 = (f x^2 + m^2) - (2*m)*f x := by ring
  simp_rw [ep]
  have int (g : (I → U) → ℝ) (cg : Continuous g) : Integrable g μ :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have A := int _ (cf.pow 2)
  rw [integral_sub (f := fun x => f x^2+m^2) (g := fun x => (2*m)*f x)
      (A.add (integrable_const _)) (int _ (cf.const_mul _)),
    integral_add (f := fun x => f x^2) (g := fun _ => m^2) A (integrable_const _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change _ + m^2 - 2*m*m = _
  ring

private theorem link_update_integral (i : I) {f : (I → U) → ℝ} (cf : Continuous f) :
    (∫ x, ∫ u, f (Function.update x i u) ∂ν i ∂Measure.pi ν) =
      ∫ x, f x ∂Measure.pi ν := by
  calc
    _ = ∫ x, linkMean ν i f x ∂Measure.pi ν := rfl
    _ = _ := by rw [linkMean_eq ν i cf]; exact spliceLinks_integral ν {i} cf

private theorem mean_square_min {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (cf : Continuous f) (b : ℝ) :
    (∫ t, f t ^ 2 ∂μ) - (∫ t, f t ∂μ)^2 ≤ ∫ t, (f t - b)^2 ∂μ := by
  let m := ∫ t, f t ∂μ
  have int (g : X → ℝ) (cg : Continuous g) : Integrable g μ :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (x : X) : (f x - b)^2 = (f x^2 + b^2) - (2*b)*f x := by ring
  simp_rw [e]
  rw [integral_sub (f := fun x => f x^2 + b^2) (g := fun x => (2*b)*f x)
      ((int _ (cf.pow 2)).add (integrable_const _)) (int _ (cf.const_mul _)),
    integral_add (f := fun x => f x^2) (g := fun _ => b^2)
      (int _ (cf.pow 2)) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change _ - m^2 ≤ _ + b^2 - (2*b)*m
  nlinarith only [sq_nonneg (b-m)]

private theorem linkPairLoss_fixed_anchor (i : I) {f : (I → U) → ℝ} (cf : Continuous f) (u : U) :
    linkPairLoss ν i f ≤ ∫ x, (f x - f (Function.update x i u))^2 ∂Measure.pi ν := by
  let μ := Measure.pi ν
  let g := fun x => (f x - f (Function.update x i u))^2
  have gc : Continuous g := (cf.sub (cf.comp (continuous_id.update i continuous_const))).pow 2
  let A := fun x => linkMean ν i (fun y => f y^2) x
  let M := linkMean ν i f
  have Ac : Continuous A := by
    change Continuous (linkMean ν i (fun y => f y^2))
    rw [linkMean_eq ν i (f := fun y => f y^2) (cf.pow 2)]
    exact linkAverage_cont ν {i} (cf.pow 2)
  have Mc : Continuous M := by
    rw [show M = linkMean ν i f from rfl, linkMean_eq ν i cf]
    exact linkAverage_cont ν {i} cf
  have Kc : Continuous (fun x => linkMean ν i g x) := by
    rw [linkMean_eq ν i gc]
    exact linkAverage_cont ν {i} gc
  have point (x : I → U) : A x - (M x)^2 ≤ linkMean ν i g x := by
    have c : Continuous (fun t => f (Function.update x i t)) :=
      cf.comp (continuous_const.update i continuous_id)
    have e (t : U) : g (Function.update x i t) =
        (f (Function.update x i t) - f (Function.update x i u))^2 := by
      simp [g, Function.update_idem]
    unfold A M linkMean
    simp_rw [e]
    exact mean_square_min (ν i) c _
  have int (h : (I → U) → ℝ) (ch : Continuous h) : Integrable h μ :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have le := integral_mono (int _ (Ac.sub (Mc.pow 2))) (int _ Kc) point
  have hA : (∫ x, A x ∂μ) = ∫ x, f x^2 ∂μ := link_update_integral ν i (cf.pow 2)
  have hG : (∫ x, linkMean ν i g x ∂μ) = ∫ x, g x ∂μ := link_update_integral ν i gc
  change (∫ x, A x - (M x)^2 ∂μ) ≤ ∫ x, linkMean ν i g x ∂μ at le
  rw [integral_sub (f := A) (g := fun x => (M x)^2) (int _ Ac) (int _ (Mc.pow 2)), hA, hG] at le
  rw [linkPairLoss_eq ν i cf, pairLoss_energy ν {i} cf, ← linkMean_eq ν i cf]
  exact le

private def linkReplacementLoss (η : I → Measure U) (i : I) (f : (I → U) → ℝ) : ℝ :=
  (∫ x, ∫ u, (f x - f (Function.update x i u))^2 ∂η i ∂Measure.pi ν) / 2

private theorem replacement_pays_link (η : I → Measure U) [∀ i, IsFiniteMeasure (η i)]
    (i : I) {f : (I → U) → ℝ} (cf : Continuous f)
    {α : ℝ} (mass : α ≤ ((η i) Set.univ).toReal) :
    (α/2) * linkPairLoss ν i f ≤ linkReplacementLoss ν η i f := by
  let μ := Measure.pi ν
  let F := fun p : (I → U) × U => (f p.1 - f (Function.update p.1 i p.2))^2
  have cont : Continuous F := ((cf.comp continuous_fst).sub
    (cf.comp (continuous_fst.update i continuous_snd))).pow 2
  have fi : Integrable F (μ.prod (η i)) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lossNonneg : 0 ≤ linkPairLoss ν i f := by
    unfold linkPairLoss
    exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have bound : (η i).real Set.univ * linkPairLoss ν i f ≤ ∫ u, ∫ x, F (x,u) ∂μ ∂η i := by
    rw [← smul_eq_mul (α := ℝ), ← integral_const]
    exact integral_mono (integrable_const _) fi.integral_prod_right
      (linkPairLoss_fixed_anchor ν i cf)
  unfold linkReplacementLoss
  rw [integral_integral_swap (f := fun x u => F (x,u)) fi]
  calc
    _ = (α * linkPairLoss ν i f) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right mass lossNonneg).trans bound) (by norm_num)

private def linkReplacementSweep (η : I → Measure U) (f : (I → U) → ℝ) : List I → ℝ
  | [] => 0
  | i :: is => linkReplacementLoss ν η i f + linkReplacementSweep η (linkMean ν i f) is

private theorem replacement_pays_sweep (η : I → Measure U) [∀ i, IsFiniteMeasure (η i)]
    (is : List I) {f : (I → U) → ℝ}
    (cf : Continuous f) {α : ℝ} (mass : ∀ i ∈ is, α ≤ ((η i) Set.univ).toReal) :
    (α/2) * linkSweep ν f is ≤ linkReplacementSweep ν η f is := by
  induction is generalizing f with
  | nil => simp [linkSweep, linkReplacementSweep]
  | cons i is ih =>
    simp only [linkSweep, linkReplacementSweep, mul_add]
    exact add_le_add (replacement_pays_link ν η i cf (mass i (by simp)))
      (ih ((linkMean_eq ν i cf).symm ▸ linkAverage_cont ν {i} cf)
        (fun d hd => mass d (List.mem_cons_of_mem i hd)))

private theorem pairLoss_split (B S : Finset I) {f : (I → U) → ℝ} (cf : Continuous f)
    (sub : S ⊆ B) :
    pairLoss ν B f = pairLoss ν S f + pairLoss ν (B \ S) (linkAverage ν S f) := by
  have u : S ∪ (B \ S) = B := Finset.union_sdiff_of_subset sub
  rw [pairLoss_energy ν B cf, pairLoss_energy ν S cf,
    pairLoss_energy ν (B \ S) (linkAverage_cont ν S cf), linkAverage_union ν _ _ cf, u]
  ring

private theorem linkAverage_preserves_update_bound (S : Finset I) {f : (I → U) → ℝ}
    (cf : Continuous f) (w : I → ℝ)
    (hw : ∀ i x u, |f x - f (Function.update x i u)| ≤ w i) :
    ∀ i x u, |linkAverage ν S f x - linkAverage ν S f (Function.update x i u)| ≤ w i := by
  intro i x u
  by_cases hi : i ∈ S
  · have eq : linkAverage ν S f x = linkAverage ν S f (Function.update x i u) :=
      linkAverage_eq_of_agree ν S f (fun j hj => by
        have ne : j ≠ i := by rintro rfl; exact hj hi
        rw [Function.update_of_ne ne])
    rw [eq, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hw i x u)
  · let μ := Measure.pi ν
    let z := Function.update x i u
    have edit (y : I → U) : spliceLinks S z y = Function.update (spliceLinks S x y) i u := by
      funext j
      by_cases h : j = i
      · subst j
        simp [spliceLinks,hi,z]
      · simp [spliceLinks,z,Function.update_of_ne h]
    have int (x : I → U) : Integrable (fun y => f (spliceLinks S x y)) μ :=
      Continuous.integrable_of_hasCompactSupport
        (cf.comp ((spliceLinks_cont S).comp (continuous_const.prodMk continuous_id)))
        (HasCompactSupport.of_compactSpace _)
    have hi' := (int x).sub (int z)
    change |(∫ y, f (spliceLinks S x y) ∂μ) - (∫ y, f (spliceLinks S z y) ∂μ)| ≤ _
    rw [← integral_sub (int x) (int z)]
    refine (abs_integral_le_integral_abs (μ := μ)
      (f := fun y => f (spliceLinks S x y) - f (spliceLinks S z y))).trans ?_
    have h := integral_mono hi'.abs (integrable_const (w i))
      (fun y => show |f (spliceLinks S x y)-f (spliceLinks S z y)| ≤ w i by
        rw [edit]
        exact hw i _ u)
    rw [integral_const, probReal_univ, smul_eq_mul,one_mul] at h
    exact h

private theorem pairLoss_le_update_budget (S : Finset I) {f : (I → U) → ℝ}
    (cf : Continuous f) (w : I → ℝ)
    (hw : ∀ i x u, |f x - f (Function.update x i u)| ≤ w i) :
    pairLoss ν S f ≤ ∑ i ∈ S, (w i)^2/2 := by
  induction S using Finset.induction generalizing f with
  | empty =>
    rw [← show linkSweep ν f ([] : List I) = pairLoss ν ∅ f from linkSweep_eq ν [] cf]
    simp [linkSweep]
  | insert i S hi ih =>
    have sub : ({i} : Finset I) ⊆ insert i S := by simp
    have e : insert i S \ {i} = S := by
      ext j
      by_cases h : j=i
      · subst j; simp [hi]
      · simp [h]
    rw [pairLoss_split ν _ {i} cf sub, e, ← linkPairLoss_eq ν i cf, Finset.sum_insert hi]
    have singleLoss : linkPairLoss ν i f ≤ (w i)^2/2 := by
      unfold linkPairLoss
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have bound (x : I → U) (u : U) : (f x - f (Function.update x i u))^2 ≤ (w i)^2 := by
        rw [← sq_abs (f x - f (Function.update x i u))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw i x u) 2
      let F := fun p : (I → U) × U => (f p.1 - f (Function.update p.1 i p.2))^2
      have Fc : Continuous F := ((cf.comp continuous_fst).sub
        (cf.comp (continuous_fst.update i continuous_snd))).pow 2
      have Fi : Integrable F ((Measure.pi ν).prod (ν i)) :=
        Fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have b (x : I → U) : (∫ u, F (x,u) ∂ν i) ≤ (w i)^2 := by
        have ic : Integrable (fun u => F (x,u)) (ν i) :=
          (Fc.curry_right (x := x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa only [integral_const, probReal_univ, smul_eq_mul,one_mul] using
          integral_mono ic (integrable_const ((w i)^2)) (bound x)
      simpa only [integral_const, probReal_univ,smul_eq_mul,one_mul] using
        integral_mono Fi.integral_prod_left (integrable_const ((w i)^2)) b
    exact add_le_add singleLoss (ih (linkAverage_cont ν {i} cf)
      (linkAverage_preserves_update_bound ν {i} cf w hw))

end Product

variable {a : Axis} {n : Side}

open Classical in
/-- The native one-link charges along a complete pass. Each successor
has already averaged the preceding links in the same bridge law. -/
def bridgeClassSweepLoss (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) : ℝ :=
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  linkSweep (bridgeClassCoordinateLaw β s c Y) (fun V => f (joinAt B V Y)) B.toList

/-- Exact coverage in each pass for the original bridge, including
high-order interactions in the readout. -/
theorem bridge_class_sweep_loss_eq (hn : 2 ≤ n.val) (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (f : Leaf SUtwo a n → ℝ)
    (cf : Continuous f) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let ρ := middleCellLaw β s B Y
    let F := fun V => f (joinAt B V Y)
    let m := ∫ V, ρ V * F V ∂Slice.trans n SUtwo a
    bridgeClassSweepLoss β s c Y f =
      ∫ V, ρ V * (F V-m)^2 ∂Slice.trans n SUtwo a := by
  classical
  intro B ρ F m
  let ν := bridgeClassCoordinateLaw β s c Y
  let μ := Slice.trans n SUtwo a
  have cf' : Continuous F :=
    cf.comp ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))
  have freeze (V W : Leaf SUtwo a n) : F (spliceLinks B.toList.toFinset V W) = F W := by
    unfold F
    apply congrArg f
    funext e
    by_cases he : e ∈ B <;> simp [joinAt, spliceLinks, he]
  have w (g : Leaf SUtwo a n → ℝ) :
      (∫ V, g V ∂Measure.pi ν) = ∫ V, ρ V * g V ∂μ := by
    rw [← bridge_class_product_law hn β s c Y]
    have rc := middle_cell_law_continuous β s B Y
    rw [integral_withDensity_eq_integral_toReal_smul rc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun V => by
      change (ENNReal.ofReal (ρ V)).toReal • g V = ρ V * g V
      rw [ENNReal.toReal_ofReal (middle_cell_law_nonneg β s B Y V), smul_eq_mul])
  change linkSweep ν F B.toList = _
  rw [linkSweep_covers_variance ν B.toList cf' freeze]
  rw [w F]
  exact w _

open Classical in
/-- At each stage of the native conditional sweep, retain only
replacement draws in the prescribed anchor set. -/
def bridgeClassAnchorSweepLoss (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cap : Tile a n → Set SUtwo.El) : ℝ :=
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  let ν := bridgeClassCoordinateLaw β s c Y
  linkReplacementSweep ν (fun e => (ν e).restrict (cap e)) (fun V => f (joinAt B V Y)) B.toList

/-- Uniform anchor mass in the native coordinate laws retains a fixed
fraction of the whole conditional variance. The factor has no dependence
on the number of links or on the order in which they are exposed. -/
theorem bridge_class_anchors_pay_variance (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) (cap : Tile a n → Set SUtwo.El)
    {α : ℝ} (mass : ∀ e, bridgeCellClass e = c →
      α ≤ ((bridgeClassCoordinateLaw β s c Y e) (cap e)).toReal) :
    (α/2) * bridgeClassSweepLoss β s c Y f ≤ bridgeClassAnchorSweepLoss β s c Y f cap := by
  classical
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  let ν := bridgeClassCoordinateLaw β s c Y
  refine replacement_pays_sweep ν (fun e => (ν e).restrict (cap e)) B.toList
    (cf.comp ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))) ?_
  intro e he
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact mass e ((Finset.mem_filter.mp (Finset.mem_toList.mp he)).2)

open Classical in
/-- Conditional variance still held by the unselected links, after
averaging the links already exposed by the selected sweep. -/
def bridgeClassResidualLoss (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (S : Finset (Tile a n)) : ℝ :=
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  let ν := bridgeClassCoordinateLaw β s c Y
  pairLoss ν (B \ S) (linkAverage ν S (fun V => f (joinAt B V Y)))

open Classical in
/-- Replace the selected links using submeasures of their reference
laws, while retaining the full native averaging of each preceding link. -/
def bridgeClassReplacementSweep (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (S : Finset (Tile a n)) (η : Tile a n → Measure SUtwo.El) : ℝ :=
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  linkReplacementSweep (bridgeClassCoordinateLaw β s c Y) η
    (fun V => f (joinAt B V Y)) S.toList

/-- The selected native sweep pays a fixed fraction of the exact loss
between the original class and its residual. This tracks the residual
even when some links cannot be matched. -/
theorem bridge_class_replacements_pay_selected (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) (S : Finset (Tile a n))
    (sub : ∀ e ∈ S, bridgeCellClass e = c)
    (η : Tile a n → Measure SUtwo.El) [∀ e, IsFiniteMeasure (η e)]
    {α : ℝ} (mass : ∀ e ∈ S, α ≤ ((η e) Set.univ).toReal) :
    (α/2) * (bridgeClassSweepLoss β s c Y f - bridgeClassResidualLoss β s c Y f S) ≤
      bridgeClassReplacementSweep β s c Y f S η := by
  classical
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  let ν := bridgeClassCoordinateLaw β s c Y
  let F := fun V => f (joinAt B V Y)
  have cf' : Continuous F :=
    cf.comp ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))
  have hsub : S ⊆ B := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub e he⟩
  have eq : linkSweep ν F B.toList - pairLoss ν (B \ S) (linkAverage ν S F) =
      linkSweep ν F S.toList := by
    simp only [linkSweep_eq ν _ cf', Finset.toList_toFinset]
    rw [pairLoss_split ν B S cf' hsub, add_sub_cancel_right]
  change (α/2) * (linkSweep ν F B.toList - pairLoss ν (B \ S) (linkAverage ν S F)) ≤ _
  rw [eq]
  exact replacement_pays_sweep ν η S.toList cf' (fun e he => mass e (Finset.mem_toList.mp he))

/-- The residual is bounded by the squared readout influences of
just the missing links. The summation uses each missing link once. -/
theorem bridge_class_residual_le_influence (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) (S : Finset (Tile a n))
    (w : Tile a n → ℝ)
    (hw : ∀ e V u, |f V - f (Function.update V e u)| ≤ w e) :
    bridgeClassResidualLoss β s c Y f S ≤
      ∑ e ∈ (Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)) \ S,
        (w e)^2/2 := by
  classical
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  let ν := bridgeClassCoordinateLaw β s c Y
  let F := fun V => f (joinAt B V Y)
  have cf' : Continuous F :=
    cf.comp ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))
  have h (e : Tile a n) (V : Leaf SUtwo a n) (u : SUtwo.El) :
      |F V - F (Function.update V e u)| ≤ w e := by
    by_cases he : e ∈ B
    · have eq : joinAt B (Function.update V e u) Y = Function.update (joinAt B V Y) e u := by
        funext d
        by_cases hd : d=e
        · subst d; simp [joinAt, he]
        · simp [joinAt,Function.update_of_ne hd]
      exact (by simpa only [F, eq] using hw e (joinAt B V Y) u)
    · have eq : joinAt B (Function.update V e u) Y = joinAt B V Y := by
        funext d
        by_cases hd : d=e
        · subst d; simp [joinAt,he]
        · simp [joinAt,Function.update_of_ne hd]
      change |f (joinAt B V Y) - f (joinAt B (Function.update V e u) Y)| ≤ _
      rw [eq,sub_self,abs_zero]
      exact (abs_nonneg _).trans (hw e V u)
  exact pairLoss_le_update_budget ν (B \ S) (linkAverage_cont ν S cf') w
    (linkAverage_preserves_update_bound ν S cf' w h)

open Classical in
/-- Average the exact finite sum of matched-link losses with the
original proposal and exterior masses. -/
def wilsonMatchedSweepCharge (β : ℝ) (c : Flat a × (Flat a → Fin 3))
    (x : Leaf SUtwo a n) (f : Leaf SUtwo a n → ℝ) : ℝ :=
  let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
  ∫ q, ∫ Y, eliminateMiddle B (wilsonBridgeJoint β x q) Y *
      bridgeClassSweepLoss β (endSignal x q.1 q.2.1 q.2.2) c Y f
    ∂Slice.trans n SUtwo a ∂wilsonBridgeAuxHaar a n

theorem wilson_matched_sweep_charge_eq {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n.val)
    (c : Flat a × (Flat a → Fin 3)) (x : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    wilsonMatchedSweepCharge β c x f = bridgeCellPredictionLoss β B x f := by
  classical
  intro B
  unfold wilsonMatchedSweepCharge bridgeCellPredictionLoss
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  apply integral_congr_ae
  apply Eventually.of_forall
  intro Y
  let Z := eliminateMiddle B (wilsonBridgeJoint β x q) Y
  let s := endSignal x q.1 q.2.1 q.2.2
  let F := fun V => f (joinAt B V Y)
  let ρ := middleCellLaw β s B Y
  let M := bridgeCellPrediction β B x q Y f
  change Z * bridgeClassSweepLoss β s c Y f =
    ∫ V, wilsonBridgeJoint β x q (joinAt B V Y) * (F V-M)^2 ∂Slice.trans n SUtwo a
  rw [bridge_class_sweep_loss_eq hn β s c Y f cf]
  have m : M = ∫ V, ρ V * F V ∂Slice.trans n SUtwo a :=
    wilson_bridge_cell_prediction_eq hβ B x q Y f
  rw [m]
  simp_rw [wilson_bridge_cell_factor hβ B x q Y, mul_assoc, integral_const_mul]
  rfl

/-- The full block pays the conditional sweep of each pass with the
same constant as the original block loss. -/
theorem wilson_matched_sweep_block {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n.val)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) (j : ℕ) :
    let μ := Slice.trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let T := ratio μ k h
    let energy := fun φ => vac μ h (fun x => φ x^2)
    (∑ i ∈ Finset.range j, vac μ h (fun x =>
      ∑ c : Flat a × (Flat a → Fin 3), wilsonMatchedSweepCharge β c x (T^[i] f))) ≤
      81 * (energy f - energy (T^[j] f)) := by
  classical
  intro μ k h T energy
  have cont (i : ℕ) : Continuous (T^[i] f) := by
    induction i with
    | zero => exact cf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact heat_ratio_continuous hβ _ ih
  have e (i : ℕ) (x : Leaf SUtwo a n) (c : Flat a × (Flat a → Fin 3)) :
      wilsonMatchedSweepCharge β c x (T^[i] f) = bridgeCellPredictionLoss β
        (Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)) x (T^[i] f) :=
    wilson_matched_sweep_charge_eq hβ hn c x _ (cont i)
  simp_rw [e]
  exact wilson_block_passes_charge hβ f cf j


end
end Foundations.Substitutions.WilsonTick

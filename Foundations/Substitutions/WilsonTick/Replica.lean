import Foundations.Substitutions.WilsonTick.Covariance

/-! Matched boundary data: exchanging a block between two independent replicas.

For a finite set `D` of coordinates, `exch D (Y, Y') = (Y_D Y'_{Dᶜ}, Y'_D Y_{Dᶜ})` swaps the
outside data of two replicas. It preserves the product measure (`exch_preserving`).

For a positive density `d` (here the next-slice density `kin X · w` of the actual Wilson
transfer), `f` depending only on `Dᶜ` and `g` only on `D` (`replica_cov`):

`(∫ d) (∫ d f g) - (∫ d f) (∫ d g) = ∫∫ f(Y') g(Y') (d Y d Y' - d(Y_D Y'_{Dᶜ}) d(Y'_D Y_{Dᶜ}))`.

So `Cov_q (f, g) = E_{q⊗q} [f(Y') g(Y') (1 - ρ_D)]` with the exchange ratio
`ρ_D = d(Y_D Y'_{Dᶜ}) d(Y'_D Y_{Dᶜ}) / (d Y d Y')`, which has mean exactly one (`exch_mean`).
For the Wilson next-slice law, `exchange_ratio` identifies `ρ_D`: it is the squared half-weight term
over the small faces that cross the cut, times the next-step covariance term. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice Doeblin Classical

noncomputable section

set_option autoImplicit false

namespace Replica

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν]

lemma bm_comp {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {f : Y → ℝ} (hf : BM f)
    {φ : Z → Y} (hφ : Measurable φ) : BM (fun z => f (φ z)) :=
  ⟨hf.1.comp hφ, let ⟨C, hC⟩ := hf.2; ⟨C, fun _ => hC _⟩⟩

/-- Exchange the data outside `D` between two replicas. -/
def exch (D : Finset ι) (q : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  (fun p => if p ∈ D then q.1 p else q.2 p, fun p => if p ∈ D then q.2 p else q.1 p)

omit [Nonempty E] in
/-- The exchange preserves the product of the two replica measures. -/
theorem exch_preserving (D : Finset ι) :
    MeasurePreserving (exch D) ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν))
      ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  have he := measurePreserving_arrowProdEquivProdArrow E E ι (fun _ => ν) (fun _ => ν)
  have hΦ : MeasurePreserving
      (fun (z : ι → E × E) p => (if p ∈ D then (id : E × E → E × E) else Prod.swap) (z p))
      (Measure.pi fun _ : ι => ν.prod ν) (Measure.pi fun _ : ι => ν.prod ν) :=
    measurePreserving_pi _ _ fun p => by
      split_ifs
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
  have heq : exch D = e ∘ (fun (z : ι → E × E) p =>
      (if p ∈ D then (id : E × E → E × E) else Prod.swap) (z p)) ∘ e.symm := by
    funext q
    simp only [exch, Function.comp, e, MeasurableEquiv.arrowProdEquivProdArrow,
      MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk, Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    ext p <;> by_cases hp : p ∈ D <;> simp [hp]
  rw [heq]
  exact he.comp (hΦ.comp he.symm)

variable {ν}

omit [Nonempty E] in
/-- Integrals over two replicas are unchanged by the exchange. -/
lemma integral_exch (D : Finset ι) {F : (ι → E) × (ι → E) → ℝ} (hF : Measurable F) :
    ∫ q, F (exch D q) ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) =
      ∫ q, F q ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) := by
  have h := exch_preserving ν D
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]

omit [Nonempty E] in
/-- Exchange ratio has mean one: `∫∫ d(first) d(second)` after the exchange equals `(∫ d)²`. -/
theorem exch_mean (D : Finset ι) {d : (ι → E) → ℝ} (hd : Measurable d) :
    ∫ q, d (exch D q).1 * d (exch D q).2 ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) =
      (∫ Y, d Y ∂(Measure.pi fun _ : ι => ν)) ^ 2 := by
  rw [integral_exch D (F := fun q => d q.1 * d q.2) ((hd.comp measurable_fst).mul (hd.comp measurable_snd)),
    integral_prod_mul (fun Y => d Y) (fun Y => d Y), sq]

/-- Replica form of the covariance across the cut of `D`. -/
theorem replica_cov (D : Finset ι) {d f g : (ι → E) → ℝ} (hd : BM d) (hf : BM f) (hg : BM g)
    (hf_out : ∀ Y Y' : ι → E, (∀ p, p ∉ D → Y p = Y' p) → f Y = f Y')
    (hg_in : ∀ Y Y' : ι → E, (∀ p, p ∈ D → Y p = Y' p) → g Y = g Y') :
    (∫ Y, d Y ∂(Measure.pi fun _ : ι => ν)) * (∫ Y, d Y * f Y * g Y ∂(Measure.pi fun _ : ι => ν)) -
        (∫ Y, d Y * f Y ∂(Measure.pi fun _ : ι => ν)) * (∫ Y, d Y * g Y ∂(Measure.pi fun _ : ι => ν)) =
      ∫ q, f q.2 * g q.2 * (d q.1 * d q.2 - d (exch D q).1 * d (exch D q).2)
        ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) := by
  set μ := Measure.pi fun _ : ι => ν
  have e1 : (∫ Y, d Y ∂μ) * (∫ Y, d Y * f Y * g Y ∂μ) =
      ∫ q, d q.1 * (d q.2 * f q.2 * g q.2) ∂(μ.prod μ) :=
    (integral_prod_mul (fun Y => d Y) (fun Y => d Y * f Y * g Y)).symm
  have hF : Measurable fun q : (ι → E) × (ι → E) => d q.1 * f q.1 * (d q.2 * g q.2) :=
    ((hd.1.comp measurable_fst).mul (hf.1.comp measurable_fst)).mul
      ((hd.1.comp measurable_snd).mul (hg.1.comp measurable_snd))
  have e2 : (∫ Y, d Y * f Y ∂μ) * (∫ Y, d Y * g Y ∂μ) =
      ∫ q, d (exch D q).1 * d (exch D q).2 * (f q.2 * g q.2) ∂(μ.prod μ) := by
    rw [← integral_prod_mul (fun Y => d Y * f Y) (fun Y => d Y * g Y),
      ← integral_exch D (F := fun q => d q.1 * f q.1 * (d q.2 * g q.2)) hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have hf' : f (exch D q).1 = f q.2 := hf_out _ _ fun p hp => by simp [exch, hp]
    have hg' : g (exch D q).2 = g q.2 := hg_in _ _ fun p hp => by simp [exch, hp]
    simp only [hf', hg']
    ring
  have hmT : Measurable (exch (ι := ι) (E := E) D) := (exch_preserving ν D).measurable
  have i1 : Integrable (fun q : (ι → E) × (ι → E) => d q.1 * (d q.2 * f q.2 * g q.2)) (μ.prod μ) :=
    ((bm_comp hd measurable_fst).mul (((bm_comp hd measurable_snd).mul (bm_comp hf measurable_snd)).mul (bm_comp hg measurable_snd))).int
  have i2 : Integrable (fun q : (ι → E) × (ι → E) =>
      d (exch D q).1 * d (exch D q).2 * (f q.2 * g q.2)) (μ.prod μ) :=
    (((bm_comp hd (measurable_fst.comp hmT)).mul (bm_comp hd (measurable_snd.comp hmT))).mul
      ((bm_comp hf measurable_snd).mul (bm_comp hg measurable_snd))).int
  rw [e1, e2, ← integral_sub i1 i2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)

end Replica


variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

/-- For the actual Wilson next-slice density `d = kin X · w`, the exchange ratio across the cut of `D`
is `exp (-β Σ_{faces crossing the cut} mixed)` times the next-step covariance term under `q` at the
exchanged configuration. Faces that do not cross the cut, and all kinetic factors, drop out. -/
theorem exchange_ratio (hβ : 0 ≤ β) (X : Leaf G a n) (D : Finset (Tile a n)) (Y Y' : Leaf G a n) :
    let d : Leaf G a n → ℝ := fun Z => kin a β X Z * wv G n a β Z
    let q := Replica.exch D (Y, Y')
    d q.1 * d q.2 / (d Y * d Y') =
      Real.exp (-β * ∑ f ∈ Finset.univ.filter (fun f => touches a D f ∧ touches a Dᶜ f),
          faceMixed D q.1 Y' Y f) *
        (1 + qC G n a β q.1 (rat a β q.1 Y') (rat a β q.1 Y) /
          (qE G n a β q.1 (rat a β q.1 Y') * qE G n a β q.1 (rat a β q.1 Y))) := by
  intro d q
  have hB : ∀ p, p ∉ D → Y' p = q.1 p := fun p hp => by simp [q, Replica.exch, hp]
  have hC : ∀ p, p ∈ D → Y p = q.1 p := fun p hp => by simp [q, Replica.exch, hp]
  have hC' : ∀ p, p ∉ Dᶜ → Y p = q.1 p := fun p hp => hC p (by simpa using hp)
  have hj : joinAt D Y' Y = q.2 := by
    funext p; simp [joinAt, q, Replica.exch]
  have hm := density_mixed (G := G) hβ X hB hC
  have hh := half_mixed (G := G) (n := n) (a := a) β hB hC'
  rw [hj] at hm hh
  have e : d q.1 * d q.2 / (d Y * d Y') =
      kin a β X q.2 * wv G n a β q.2 * (kin a β X q.1 * wv G n a β q.1) /
        (kin a β X Y' * wv G n a β Y' * (kin a β X Y * wv G n a β Y)) := by
    simp only [d]; ring_nf
  rw [e, hm, hh, sq, ← Real.exp_add]
  congr 2
  ring


lemma kin_cont (β : ℝ) (X : Leaf G a n) : Continuous fun Y : Leaf G a n => kin a β X Y := by
  simp only [kin_prod]
  have hp := G.continuous_price
  fun_prop

lemma evenPart_cont (β : ℝ) : Continuous fun Y : Leaf G a n => evenPart a β Y := by
  unfold evenPart potential
  have hp := G.continuous_price
  fun_prop

lemma kin_le_one (hβ : 0 ≤ β) (X Y : Leaf G a n) : kin a β X Y ≤ 1 := by
  rw [kin_prod]
  refine Finset.prod_le_one (fun p _ => (Real.exp_pos _).le) fun p _ => ?_
  rw [Real.exp_le_one_iff]
  have := (G.price_range (X p * (Y p)⁻¹)).1
  nlinarith

lemma evenPart_le_one (hβ : 0 ≤ β) (Y : Leaf G a n) : evenPart a β Y ≤ 1 := by
  unfold evenPart
  rw [Real.exp_le_one_iff]
  have : 0 ≤ potential a Y := Finset.sum_nonneg fun f _ => (G.price_range _).1
  nlinarith

/-- The next-slice density `kin X · w` is bounded and measurable. -/
lemma density_bm (hβ : 0 ≤ β) (X : Leaf G a n) :
    BM fun Y : Leaf G a n => kin a β X Y * wv G n a β Y := by
  have hp := heat_perron (a := a) (G := G) (n := n) hβ
  refine ⟨(kin_cont β X).measurable.mul ((evenPart_cont β).measurable.mul hp.1),
    1 / Real.exp (-β * slabRange a n), fun Y => ?_⟩
  have k0 := (kin_pos (a := a) β X Y).le
  have m0 := (evenPart_pos (G := G) (n := n) (a := a) β Y).le
  have v0 := (vh_pos (G := G) (n := n) (a := a) hβ Y).le
  show |kin a β X Y * (evenPart a β Y * vh G n a β Y)| ≤ _
  rw [abs_of_nonneg (mul_nonneg k0 (mul_nonneg m0 v0))]
  calc kin a β X Y * (evenPart a β Y * vh G n a β Y) ≤ 1 * (1 * vh G n a β Y) :=
        mul_le_mul (kin_le_one hβ X Y) (mul_le_mul_of_nonneg_right (evenPart_le_one hβ Y) v0)
          (mul_nonneg m0 v0) zero_le_one
    _ ≤ _ := by simpa using (hp.2.1 Y).2

/-- Replica form of the covariance of the actual next-slice law across the cut of `D`:
`Cov_{q_X}(f, g) = I(X)⁻² ∫∫ f(Y') g(Y') (d Y d Y' - d(Y_D Y'_{Dᶜ}) d(Y'_D Y_{Dᶜ}))`, for `f` reading
only links outside `D` and `g` only links in `D`. -/
theorem wilson_replica (hβ : 0 ≤ β) (X : Leaf G a n) (D : Finset (Tile a n)) {f g : Leaf G a n → ℝ}
    (hf : BM f) (hg : BM g)
    (hf_out : ∀ Y Y' : Leaf G a n, (∀ p, p ∉ D → Y p = Y' p) → f Y = f Y')
    (hg_in : ∀ Y Y' : Leaf G a n, (∀ p, p ∈ D → Y p = Y' p) → g Y = g Y') :
    let d : Leaf G a n → ℝ := fun Z => kin a β X Z * wv G n a β Z
    qC G n a β X f g =
      (∫ q, f q.2 * g q.2 * (d q.1 * d q.2 - d (Replica.exch D q).1 * d (Replica.exch D q).2)
        ∂((trans n G a).prod (trans n G a))) / nI G n a β X ^ 2 := by
  intro d
  have hI := (nI_pos (G := G) hβ X).ne'
  have h := Replica.replica_cov (ν := G.probHaar) D (density_bm hβ X) hf hg hf_out hg_in
  have et : trans n G a = Measure.pi fun _ : Tile a n => G.probHaar := rfl
  rw [← et] at h
  rw [← h]
  simp only [qC, Tilt.cov, Tilt.ex, nI, Tilt.norm]
  have e1 : ∀ φ : Leaf G a n → ℝ, (∫ Y, kin a β X Y * wv G n a β Y * φ Y ∂(trans n G a)) =
      ∫ Y, d Y * φ Y ∂(trans n G a) := fun φ => rfl
  rw [e1, e1, e1]
  have e2 : (∫ Y, d Y * (fun y => f y * g y) Y ∂(trans n G a)) = ∫ Y, d Y * f Y * g Y ∂(trans n G a) :=
    integral_congr_ae (Filter.Eventually.of_forall fun Y => by simp only; ring)
  rw [e2]
  have hI' : (∫ Y, kin a β X Y * wv G n a β Y ∂(trans n G a)) ≠ 0 := hI
  change (∫ Y, d Y * f Y * g Y ∂(trans n G a)) / (∫ Y, d Y ∂(trans n G a)) -
      (∫ Y, d Y * f Y ∂(trans n G a)) / (∫ Y, d Y ∂(trans n G a)) *
        ((∫ Y, d Y * g Y ∂(trans n G a)) / (∫ Y, d Y ∂(trans n G a))) = _
  have hI'' : (∫ Y, d Y ∂(trans n G a)) ≠ 0 := hI'
  field_simp
  ring


/-- Across a buffer (no small face touches both changes), the only interaction of the next-slice
density between the two changes is the next-step covariance term: kinetic and half-weight factors
cancel exactly. -/
theorem density_mixed_sep (hβ : 0 ≤ β) (X : Leaf G a n) {B C : Finset (Tile a n)}
    {Y YB YC : Leaf G a n} (hB : ∀ p, p ∉ B → YB p = Y p) (hC : ∀ p, p ∈ B → YC p = Y p)
    (hC' : ∀ p, p ∉ C → YC p = Y p) (hno : ∀ f, ¬ (touches a B f ∧ touches a C f)) :
    kin a β X (joinAt B YB YC) * wv G n a β (joinAt B YB YC) * (kin a β X Y * wv G n a β Y) /
        (kin a β X YB * wv G n a β YB * (kin a β X YC * wv G n a β YC)) =
      1 + qC G n a β Y (rat a β Y YB) (rat a β Y YC) /
          (qE G n a β Y (rat a β Y YB) * qE G n a β Y (rat a β Y YC)) := by
  rw [density_mixed hβ X hB hC, half_one β hB hC' hno, one_pow, one_mul]

end

end Foundations.Substitutions.WilsonTick

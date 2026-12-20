import Foundations.Substitutions.WilsonTick.RavelTraceCompactness

/-!
# Exact boundary reduction for the Wilson trace

The time cuts leave two spatial planes. Integrating the two open
interiors gives two conditional reads on the same exterior law.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set Function Topology Filter YangMills

noncomputable section

section ProductPrior

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Y] [CompactSpace Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (haar : Measure Y) [IsProbabilityMeasure haar]

/-- Real integration of a function with a specified set of coordinates
replaced and all other coordinates held fixed. -/
def integrateLinks (A : Finset ι) (f : (ι → Y) → ℝ) (x : ι → Y) : ℝ :=
  ∫ y : (A → Y), f (updateFinset x A y) ∂(Measure.pi fun _ : A => haar)

omit [Fintype ι] [CompactSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
private theorem continuous_replaceLinks (A : Finset ι) :
    Continuous (fun xy : (ι → Y) × (A → Y) => updateFinset xy.1 A xy.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ A
  · simp only [updateFinset, dif_pos hi]
    exact (continuous_apply (⟨i, hi⟩ : A)).comp continuous_snd
  · simp only [updateFinset, dif_neg hi]
    exact (continuous_apply i).comp continuous_fst

theorem integrateLinks_continuous {f : (ι → Y) → ℝ} (hf : Continuous f) (A : Finset ι) :
    Continuous (integrateLinks haar A f) := by
  have h := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : A => haar)
    (f := fun x (y : A → Y) => f (updateFinset x A y))
    (hf.comp (continuous_replaceLinks (Y := Y) A)) (isCompact_univ (X := A → Y))
  rw [Measure.restrict_univ] at h
  exact h

omit [LocallyCompactSpace Y] in
private theorem integrateLinks_integrable {f : (ι → Y) → ℝ} (hf : Continuous f)
    (A : Finset ι) (x : ι → Y) :
    Integrable (fun y : A → Y => f (updateFinset x A y)) (Measure.pi fun _ : A => haar) :=
  ((hf.comp (continuous_replaceLinks (Y := Y) A)).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [Fintype ι] [TopologicalSpace Y] [CompactSpace Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] [IsProbabilityMeasure haar] in
theorem integrateLinks_congr {A : Finset ι} {x z : ι → Y} (f : (ι → Y) → ℝ)
    (same : ∀ i ∉ A, x i = z i) :
    integrateLinks haar A f x = integrateLinks haar A f z := by
  apply integral_congr_ae
  exact Eventually.of_forall fun y => congrArg f (by
    funext i
    by_cases hi : i ∈ A
    · simp [updateFinset, hi]
    · simp [updateFinset, hi, same i hi])

omit [CompactSpace Y] [LocallyCompactSpace Y] [BorelSpace Y] in
private theorem integrateLinks_univ (f : (ι → Y) → ℝ) (x : ι → Y) :
    integrateLinks haar Finset.univ f x = ∫ y, f y ∂(Measure.pi fun _ : ι => haar) := by
  classical
  let e : {j // j ∈ (Finset.univ : Finset ι)} ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hpres := measurePreserving_piCongrLeft (fun _ : ι => haar) e
  unfold integrateLinks
  rw [← hpres.integral_comp' f]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => congrArg f (by
    funext i
    simp [updateFinset, e]
    rfl)

omit [LocallyCompactSpace Y] in
private theorem integrateLinks_union (A B : Finset ι) (hAB : Disjoint A B)
    {f : (ι → Y) → ℝ} (hf : Continuous f) (x : ι → Y) :
    integrateLinks haar (A ∪ B) f x = integrateLinks haar A (integrateLinks haar B f) x := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ι => Y) hAB
  let μA := Measure.pi fun _ : A => haar
  let μB := Measure.pi fun _ : B => haar
  let F (yz : (A → Y) × (B → Y)) := f (updateFinset (updateFinset x A yz.1) B yz.2)
  have hc : Continuous F := hf.comp ((continuous_replaceLinks (Y := Y) B).comp
    (((continuous_replaceLinks (Y := Y) A).comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_snd))
  have hint : Integrable F (μA.prod μB) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpres := measurePreserving_piFinsetUnion hAB (fun _ : ι => haar)
  calc
    _ = ∫ yz, f (updateFinset x (A ∪ B) (e yz)) ∂(μA.prod μB) := by
      exact (hpres.integral_comp' (fun y => f (updateFinset x (A ∪ B) y))).symm
    _ = ∫ yz, F yz ∂(μA.prod μB) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun yz => congrArg f
        (Function.updateFinset_updateFinset hAB).symm
    _ = _ := integral_prod F hint

omit [LocallyCompactSpace Y] in
/-- A two-block factorization of the exact product-prior integral.
The common exterior weight is retained in each block read. -/
theorem integrateLinks_two_blocks (A B : Finset ι) (hAB : Disjoint A B)
    {w F G : (ι → Y) → ℝ} (hw : Continuous w) (hF : Continuous F) (hG : Continuous G)
    (x : ι → Y) (hx : 0 < w x)
    (split : ∀ (a : A → Y) (b : B → Y),
      w (updateFinset (updateFinset x A a) B b) * w x =
        w (updateFinset x A a) * w (updateFinset x B b))
    (localF : ∀ U (b : B → Y), F (updateFinset U B b) = F U)
    (localG : ∀ U (a : A → Y), G (updateFinset U A a) = G U) :
    integrateLinks haar (A ∪ B) (fun y => w y * F y * G y) x =
      (integrateLinks haar A (fun y => w y * F y) x *
        integrateLinks haar B (fun y => w y * G y) x) / w x := by
  have hprod : Continuous (fun y => w y * F y * G y) := (hw.mul hF).mul hG
  rw [integrateLinks_union haar A B hAB hprod]
  have commute (a : A → Y) (b : B → Y) :
      updateFinset (updateFinset x A a) B b = updateFinset (updateFinset x B b) A a := by
    funext i
    by_cases hi : i ∈ A <;> by_cases hi' : i ∈ B
    · exact (Finset.disjoint_left.mp hAB hi hi').elim
    · simp [updateFinset, hi, hi']
    · simp [updateFinset, hi, hi']
    · simp [updateFinset, hi, hi']
  have factor (a : A → Y) (b : B → Y) :
      w (updateFinset (updateFinset x A a) B b) * F (updateFinset (updateFinset x A a) B b) *
        G (updateFinset (updateFinset x A a) B b) =
      (w (updateFinset x A a) * F (updateFinset x A a) / w x) *
        (w (updateFinset x B b) * G (updateFinset x B b)) := by
    rw [localF]
    have eg := congrArg G (commute a b)
    rw [localG] at eg
    rw [eg]
    field_simp
    linear_combination F (updateFinset x A a) * G (updateFinset x B b) * split a b
  unfold integrateLinks
  simp_rw [factor, integral_const_mul]
  rw [show (fun a : A → Y => w (updateFinset x A a) * F (updateFinset x A a) / w x *
        (∫ b : B → Y, w (updateFinset x B b) * G (updateFinset x B b)
          ∂(Measure.pi fun _ : B => haar))) =
      fun a => (w (updateFinset x A a) * F (updateFinset x A a)) *
        ((∫ b : B → Y, w (updateFinset x B b) * G (updateFinset x B b)
          ∂(Measure.pi fun _ : B => haar)) / w x) from funext fun a => by ring,
    integral_mul_const]
  ring

end ProductPrior

section Lattice

variable {g : GaugeGroup} {l : ℕ+}

/-- The four actual links read by a plaquette. -/
def tracePlaquetteLinks (q : Site l × Directions) : Finset (Site l × Axis) :=
  {(q.1, q.2.val.1), (q.1 + Pi.single q.2.val.1 1, q.2.val.2),
    (q.1 + Pi.single q.2.val.2 1, q.2.val.1), (q.1, q.2.val.2)}

theorem plaqEnergy_depends_on_links (q : Site l × Directions) :
    DependsOn (fun U : Configuration g l => plaqEnergy q.1 q.2 U)
      (↑(tracePlaquetteLinks q) : Set (Site l × Axis)) := by
  intro U V eq
  apply plaqEnergy_congr
  unfold plaquette
  rw [eq _ (by simp [tracePlaquetteLinks]), eq _ (by simp [tracePlaquetteLinks]),
    eq _ (by simp [tracePlaquetteLinks]), eq _ (by simp [tracePlaquetteLinks])]

/-- A plaquette reads at most one interior. -/
def TraceSlabsSeparated (A B : Finset (Site l × Axis)) : Prop :=
  ∀ q : Site l × Directions, Disjoint (tracePlaquetteLinks q) A ∨ Disjoint (tracePlaquetteLinks q) B

private theorem wilsonEnergy_separated_replace {A B : Finset (Site l × Axis)}
    (h : TraceSlabsSeparated A B) (U : Configuration g l)
    (a : A → g.image) (b : B → g.image) :
    wilsonEnergy (updateFinset (updateFinset U A a) B b) + wilsonEnergy U =
      wilsonEnergy (updateFinset U A a) + wilsonEnergy (updateFinset U B b) := by
  simp only [wilsonEnergy_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have hq := plaqEnergy_depends_on_links (g := g) q
  rcases h q with ha | hb
  · have h1 : plaqEnergy q.1 q.2 (updateFinset (updateFinset U A a) B b) =
        plaqEnergy q.1 q.2 (updateFinset U B b) := hq fun e he => by
      by_cases ht : e ∈ B
      · simp [updateFinset, ht]
      · have hs : e ∉ A := fun hmem => Finset.disjoint_left.mp ha he hmem
        simp [updateFinset, ht, hs]
    have h2 : plaqEnergy q.1 q.2 (updateFinset U A a) = plaqEnergy q.1 q.2 U :=
      hq fun e he => by
        have hs : e ∉ A := fun hm => Finset.disjoint_left.mp ha he hm
        simp [updateFinset, hs]
    rw [h1, h2, add_comm]
  · have h1 : plaqEnergy q.1 q.2 (updateFinset (updateFinset U A a) B b) =
        plaqEnergy q.1 q.2 (updateFinset U A a) := hq fun e he => by
      have hs : e ∉ B := fun hm => Finset.disjoint_left.mp hb he hm
      simp [updateFinset, hs]
    have h2 : plaqEnergy q.1 q.2 (updateFinset U B b) = plaqEnergy q.1 q.2 U :=
      hq fun e he => by
        have ht : e ∉ B := fun hm => Finset.disjoint_left.mp hb he hm
        simp [updateFinset, ht]
    rw [h1, h2]

def traceWilsonWeight (β : ℝ) (U : Configuration g l) : ℝ :=
  Real.exp (-β * wilsonEnergy U)

private theorem traceWilsonWeight_continuous (β : ℝ) :
    Continuous (traceWilsonWeight (g := g) (l := l) β) :=
  Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)

private theorem traceWilsonWeight_split (β : ℝ) {A B : Finset (Site l × Axis)}
    (hsep : TraceSlabsSeparated A B) (W : Configuration g l)
    (a : A → g.image) (b : B → g.image) :
    traceWilsonWeight β (updateFinset (updateFinset W A a) B b) * traceWilsonWeight β W =
      traceWilsonWeight β (updateFinset W A a) * traceWilsonWeight β (updateFinset W B b) := by
  unfold traceWilsonWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination (-β) * wilsonEnergy_separated_replace hsep W a b

private theorem dependsOn_compl_update {I : Finset (Site l × Axis)}
    {F : Configuration g l → ℝ} (hF : DependsOn F (↑I : Set (Site l × Axis))ᶜ)
    (W : Configuration g l) (u : I → g.image) : F (updateFinset W I u) = F W :=
  hF fun i hi => by
    have h : i ∉ I := hi
    simp [updateFinset, h]

private theorem traceWilsonWeight_marginal_pos (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (A : Finset (Site l × Axis)) (x : Configuration g l) :
    0 < integrateLinks haar A (traceWilsonWeight β) x := by
  unfold integrateLinks
  have hi := integrateLinks_integrable haar (traceWilsonWeight_continuous (g := g) (l := l) β) A x
  have supp : Function.support (fun a : A → g.image => traceWilsonWeight β (updateFinset x A a)) = univ :=
    eq_univ_of_forall fun a => (Real.exp_pos _).ne'
  apply (integral_pos_iff_support_of_nonneg
    (show 0 ≤ (fun a : A → g.image => traceWilsonWeight β (updateFinset x A a)) from
      fun _ => (Real.exp_pos _).le) hi).mpr
  rw [supp, measure_univ]; exact zero_lt_one

/-- The trace read after integrating one open interior. -/
def wilsonSlabRead (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (A : Finset (Site l × Axis)) (F : Configuration g l → ℝ) (U : Configuration g l) : ℝ :=
  integrateLinks haar A (fun W => traceWilsonWeight β W * F W) U /
    integrateLinks haar A (traceWilsonWeight β) U

theorem wilsonSlabRead_continuous (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (A : Finset (Site l × Axis)) {F : Configuration g l → ℝ} (hF : Continuous F) :
    Continuous (wilsonSlabRead haar β A F) :=
  (integrateLinks_continuous haar ((traceWilsonWeight_continuous β).mul hF) A).div
    (integrateLinks_continuous haar (traceWilsonWeight_continuous β) A)
    (fun W => (traceWilsonWeight_marginal_pos haar β A W).ne')

/-- A read on one slab already depends solely on the common exterior.
Integrating the opposite interior rescales numerator and denominator alike. -/
theorem wilsonSlabRead_dependsOn_exterior (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) {A B : Finset (Site l × Axis)} (hAB : Disjoint A B)
    (hsep : TraceSlabsSeparated A B) {F : Configuration g l → ℝ}
    (hF : Continuous F) (fext : DependsOn F (↑B : Set (Site l × Axis))ᶜ) :
    DependsOn (wilsonSlabRead haar β A F) (↑(A ∪ B) : Set (Site l × Axis))ᶜ := by
  let w := traceWilsonWeight (g := g) (l := l) β
  have hw : Continuous w := traceWilsonWeight_continuous β
  have allInterior (W : Configuration g l) :
      wilsonSlabRead haar β A F W = wilsonSlabRead haar β (A ∪ B) F W := by
    have num := integrateLinks_two_blocks haar A B hAB (G := fun _ => 1) hw hF
      continuous_const W (Real.exp_pos _) (traceWilsonWeight_split β hsep W)
      (dependsOn_compl_update fext) (fun _ _ => rfl)
    have den := integrateLinks_two_blocks haar A B hAB (F := fun _ => 1) (G := fun _ => 1)
      hw continuous_const continuous_const W (Real.exp_pos _) (traceWilsonWeight_split β hsep W)
      (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [mul_one] at num den
    have ha : integrateLinks haar A w W ≠ 0 := (traceWilsonWeight_marginal_pos haar β A W).ne'
    have hb : integrateLinks haar B w W ≠ 0 := (traceWilsonWeight_marginal_pos haar β B W).ne'
    have hx : w W ≠ 0 := (Real.exp_pos _).ne'
    change integrateLinks haar A (fun U => w U * F U) W / integrateLinks haar A w W =
      integrateLinks haar (A ∪ B) (fun U => w U * F U) W / integrateLinks haar (A ∪ B) w W
    rw [num, den]
    field_simp
  intro W W' same
  rw [allInterior, allInterior]
  unfold wilsonSlabRead
  rw [integrateLinks_congr haar _ same, integrateLinks_congr haar _ same]

/-- Expectation under the shared exterior law, keeping the original
Wilson partition function as its normalization. -/
def wilsonExteriorAverage (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (I : Finset (Site l × Axis)) (H : Configuration g l → ℝ) : ℝ :=
  integrateLinks haar (Finset.univ \ I)
    (fun W => integrateLinks haar I (traceWilsonWeight β) W * H W) (fun _ => 1) /
      wilsonPartition l β haar

private theorem wilsonSlabRead_one (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (A : Finset (Site l × Axis)) (W : Configuration g l) :
    wilsonSlabRead haar β A (fun _ => 1) W = 1 := by
  unfold wilsonSlabRead
  simp only [mul_one]
  exact div_self (traceWilsonWeight_marginal_pos haar β A W).ne'

/-- An exact mixed moment obtained by eliminating the two interiors.
Only the common exterior law appears in the final integral. -/
theorem wilson_moment_on_exterior (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) {A B : Finset (Site l × Axis)} (hAB : Disjoint A B)
    (hsep : TraceSlabsSeparated A B) {F G : Configuration g l → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (fext : DependsOn F (↑B : Set (Site l × Axis))ᶜ)
    (gext : DependsOn G (↑A : Set (Site l × Axis))ᶜ) :
    (∫ U, F U * G U ∂wilsonLaw g l β haar) =
      wilsonExteriorAverage haar β (A ∪ B)
        (fun W => wilsonSlabRead haar β A F W * wilsonSlabRead haar β B G W) := by
  let w := traceWilsonWeight (g := g) (l := l) β
  have hw : Continuous w := traceWilsonWeight_continuous β
  have fact := traceWilsonWeight_split (g := g) β hsep
  have remove (W : Configuration g l) :
      integrateLinks haar (A ∪ B) (fun U => w U * F U * G U) W =
        integrateLinks haar (A ∪ B) w W *
          (wilsonSlabRead haar β A F W * wilsonSlabRead haar β B G W) := by
    have form := integrateLinks_two_blocks haar A B hAB hw hF hG W (Real.exp_pos _) (fact W)
      (dependsOn_compl_update fext) (dependsOn_compl_update gext)
    have weight := integrateLinks_two_blocks haar A B hAB
      (F := fun _ => 1) (G := fun _ => 1) hw continuous_const continuous_const
      W (Real.exp_pos _) (fact W) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [mul_one] at weight
    rw [form, weight]
    have ha : integrateLinks haar A w W ≠ 0 := (traceWilsonWeight_marginal_pos haar β A W).ne'
    have hb : integrateLinks haar B w W ≠ 0 := (traceWilsonWeight_marginal_pos haar β B W).ne'
    simp only [wilsonSlabRead]
    change _ = _ * ((integrateLinks haar A (fun U => w U * F U) W / integrateLinks haar A w W) *
      (integrateLinks haar B (fun U => w U * G U) W / integrateLinks haar B w W))
    field_simp
  have huniv : (Finset.univ : Finset (Site l × Axis)) =
      (Finset.univ \ (A ∪ B)) ∪ (A ∪ B) := by
    rw [Finset.union_comm, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  let base : Configuration g l := fun _ => 1
  rw [integral_wilsonLaw]
  have e (U : Configuration g l) :
      Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * (F U * G U) =
        (w U * F U * G U) / wilsonPartition l β haar := by dsimp [w, traceWilsonWeight]; ring
  simp_rw [e]
  rw [integral_div, ← integrateLinks_univ haar _ base, huniv,
    integrateLinks_union haar _ _ Finset.disjoint_sdiff.symm
      (show Continuous (fun U => w U * F U * G U) from (hw.mul hF).mul hG)]
  change integrateLinks haar _ (integrateLinks haar (A ∪ B) (fun U => w U * F U * G U)) base /
    wilsonPartition l β haar = _
  rw [funext remove]
  rfl

/-- Both one-point subtractions use the same exterior law as the mixed
moment. The formula retains the covariance of the two conditional reads. -/
theorem wilson_covariance_on_exterior (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) {A B : Finset (Site l × Axis)} (hAB : Disjoint A B)
    (hsep : TraceSlabsSeparated A B) {F G : Configuration g l → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (fext : DependsOn F (↑B : Set (Site l × Axis))ᶜ)
    (gext : DependsOn G (↑A : Set (Site l × Axis))ᶜ) :
    (∫ U, F U * G U ∂wilsonLaw g l β haar) -
      (∫ U, F U ∂wilsonLaw g l β haar) * (∫ U, G U ∂wilsonLaw g l β haar) =
      (wilsonExteriorAverage haar β (A ∪ B)
        (fun W => wilsonSlabRead haar β A F W * wilsonSlabRead haar β B G W)) -
      (wilsonExteriorAverage haar β (A ∪ B) (wilsonSlabRead haar β A F)) *
      (wilsonExteriorAverage haar β (A ∪ B) (wilsonSlabRead haar β B G)) := by
  have hh := wilson_moment_on_exterior haar β hAB hsep hF hG fext gext
  have h₁ := wilson_moment_on_exterior haar β hAB hsep hF continuous_const fext
    (show DependsOn (fun _ : Configuration g l => (1 : ℝ)) (↑A : Set (Site l × Axis))ᶜ from
      fun {_ _} _ => rfl)
  have h₂ := wilson_moment_on_exterior haar β hAB hsep continuous_const hG
    (show DependsOn (fun _ : Configuration g l => (1 : ℝ)) (↑B : Set (Site l × Axis))ᶜ from
      fun {_ _} _ => rfl) gext
  simp only [wilsonSlabRead_one, mul_one] at h₁
  simp only [wilsonSlabRead_one, one_mul] at h₂
  rw [hh, h₁, h₂]

/-- The displayed exterior weight really is the Wilson marginal. In
particular a shared-boundary function is integrated against its original law. -/
theorem wilsonExteriorAverage_eq_integral (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (I : Finset (Site l × Axis)) {H : Configuration g l → ℝ}
    (hH : Continuous H) (extH : DependsOn H (↑I : Set (Site l × Axis))ᶜ) :
    wilsonExteriorAverage haar β I H = ∫ U, H U ∂wilsonLaw g l β haar := by
  have empty (W : Configuration g l) :
      wilsonSlabRead haar β ∅ H W = H W := by
    unfold wilsonSlabRead integrateLinks
    have e (a : (∅ : Finset (Site l × Axis)) → g.image) : updateFinset W ∅ a = W := by
      funext i
      simp [updateFinset]
    simp_rw [e, integral_const, MeasureTheory.Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact mul_div_cancel_left₀ _ (Real.exp_pos (-β * wilsonEnergy W)).ne'
  have h := wilson_moment_on_exterior haar β (A := I) (B := ∅)
    (F := fun _ => 1) (G := H) (by simp)
    (fun _ => Or.inr (by simp)) continuous_const hH
    (fun {_ _} _ => rfl) extH
  simpa only [one_mul, Finset.union_empty, wilsonSlabRead_one, empty] using h.symm

/-- Time-normal links belong to the slab of their base. Tangential links on
the two cut planes belong to the common exterior. -/
def traceSlabBefore (l : ℕ+) (h : ℕ) : Finset (Site l × Axis) :=
  Finset.univ.filter fun e =>
    if e.2 = timeAxis then siteTime e.1 < h else 0 < siteTime e.1 ∧ siteTime e.1 < h

def traceSlabAfter (l : ℕ+) (h : ℕ) : Finset (Site l × Axis) :=
  Finset.univ.filter fun e =>
    if e.2 = timeAxis then h ≤ siteTime e.1 else h < siteTime e.1

def tracePlaneLinks (l : ℕ+) (h : ℕ) : Finset (Site l × Axis) :=
  Finset.univ.filter fun e => e.2 ≠ timeAxis ∧ (siteTime e.1 = 0 ∨ siteTime e.1 = h)

theorem traceSlabs_disjoint (h : ℕ) :
    Disjoint (traceSlabBefore l h) (traceSlabAfter l h) := by
  apply Finset.disjoint_left.mpr
  intro e ea eb
  by_cases he : e.2 = timeAxis <;>
    simp [traceSlabBefore, traceSlabAfter, he] at ea eb <;> omega

theorem traceSlabs_exterior (h : ℕ) :
    Finset.univ \ (traceSlabBefore l h ∪ traceSlabAfter l h) = tracePlaneLinks l h := by
  ext e
  by_cases he : e.2 = timeAxis <;>
    simp [traceSlabBefore, traceSlabAfter, tracePlaneLinks, he]
  omega

private theorem plaq_before_avoids_after {h : ℕ} (hh : h < l)
    {x : Site l} (ht : siteTime x < h) (d : Directions) :
    Disjoint (tracePlaquetteLinks (x, d)) (traceSlabAfter l h) := by
  have hnext : siteTime (x + Pi.single timeAxis 1) ≤ h := by
    rw [siteTime_add_time, Nat.mod_eq_of_lt (by omega)]
    omega
  have hd := directions_fst_ne d
  apply Finset.disjoint_left.mpr
  intro e he hafter
  simp only [tracePlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp [traceSlabAfter, hd] at hafter
    omega
  · by_cases hj : d.val.2 = timeAxis
    all_goals simp [traceSlabAfter, hj, siteTime_add_space x hd] at hafter
    all_goals omega
  · by_cases hj : d.val.2 = timeAxis
    · simp [traceSlabAfter, hd, hj] at hafter
      omega
    · simp [traceSlabAfter, hd, siteTime_add_space x hj] at hafter
      omega
  · by_cases hj : d.val.2 = timeAxis
    all_goals simp [traceSlabAfter, hj] at hafter
    all_goals omega

private theorem plaq_after_avoids_before {h : ℕ}
    {x : Site l} (ht : h ≤ siteTime x) (d : Directions) :
    Disjoint (tracePlaquetteLinks (x, d)) (traceSlabBefore l h) := by
  have hx := siteTime_lt x
  have hnext : siteTime (x + Pi.single timeAxis 1) = 0 ∨
      h < siteTime (x + Pi.single timeAxis 1) := by
    rw [siteTime_add_time]
    by_cases hlt : siteTime x + 1 < l
    · right
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · left
      rw [show siteTime x + 1 = (l : ℕ) by omega, Nat.mod_self]
  have hd := directions_fst_ne d
  apply Finset.disjoint_left.mpr
  intro e he hbefore
  simp only [tracePlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp [traceSlabBefore, hd] at hbefore
    omega
  · by_cases hj : d.val.2 = timeAxis
    all_goals simp [traceSlabBefore, hj, siteTime_add_space x hd] at hbefore
    all_goals omega
  · by_cases hj : d.val.2 = timeAxis
    · simp [traceSlabBefore, hd, hj] at hbefore
      omega
    · simp [traceSlabBefore, hd, siteTime_add_space x hj] at hbefore
      omega
  · by_cases hj : d.val.2 = timeAxis
    all_goals simp [traceSlabBefore, hj] at hbefore
    all_goals omega

theorem traceSlabs_separated {h : ℕ} (hh : h < l) :
    TraceSlabsSeparated (traceSlabBefore l h) (traceSlabAfter l h) := by
  rintro ⟨x,d⟩
  by_cases ht : siteTime x < h
  · exact Or.inr (plaq_before_avoids_after hh ht d)
  · exact Or.inl (plaq_after_avoids_before (Nat.le_of_not_gt ht) d)

private theorem trace_time_prev {x : Site l} (ht : 0 < siteTime x) :
    siteTime (x - eT l) = siteTime x - 1 := by
  have hl := siteTime_lt x
  rw [siteTime_sub_time x (by omega),
    show siteTime x + ((l : ℕ) - 1) = siteTime x - 1 + l by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem symE_depends_on_two_plaquette_rows (x : Site l)
    (I : Finset (Site l × Axis))
    (hx : ∀ d, Disjoint (tracePlaquetteLinks (x, d)) I)
    (hp : ∀ d, Disjoint (tracePlaquetteLinks (x - eT l, d)) I) :
    DependsOn (symE (g := g) x) (↑I : Set (Site l × Axis))ᶜ := by
  intro U V eq
  have now (d : Directions) : plaqEnergy x d U = plaqEnergy x d V :=
    plaqEnergy_depends_on_links (x, d) fun e he =>
      eq e fun hm => Finset.disjoint_left.mp (hx d) he hm
  have prev (d : Directions) : plaqEnergy (x - eT l) d U = plaqEnergy (x - eT l) d V :=
    plaqEnergy_depends_on_links (x - eT l, d) fun e he =>
      eq e fun hm => Finset.disjoint_left.mp (hp d) he hm
  simp only [symE, spatialE, temporalE, now, prev]

theorem traceBefore_dependsOn {h : ℕ} (hh : h < l) {x : Site l}
    (hx : 0 < siteTime x) (ht : siteTime x < h) :
    DependsOn (symE (g := g) x) (↑(traceSlabAfter l h) : Set (Site l × Axis))ᶜ := by
  refine symE_depends_on_two_plaquette_rows x _ (plaq_before_avoids_after hh ht)
    (plaq_before_avoids_after hh ?_)
  rw [trace_time_prev hx]
  omega

theorem traceAfter_dependsOn {h : ℕ} {y : Site l} (ht : h < siteTime y) :
    DependsOn (symE (g := g) y) (↑(traceSlabBefore l h) : Set (Site l × Axis))ᶜ := by
  refine symE_depends_on_two_plaquette_rows y _ (plaq_after_avoids_before ht.le)
    (plaq_after_avoids_before ?_)
  rw [trace_time_prev (by omega)]
  omega

/-- The slice read after all interior links on its side have been integrated. -/
def centeredTraceSlabRead (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (A : Finset (Site l × Axis)) (x : Site l) : Configuration g l → ℝ :=
  wilsonSlabRead haar β A (fun U => symE x U - sliceMean (wilsonLaw g l β haar))

theorem centeredTraceSlabReads_dependOn_planes (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℝ) {h : ℕ} {x y : Site l}
    (hx : 0 < siteTime x) (hxh : siteTime x < h) (hyh : h < siteTime y) :
    DependsOn (centeredTraceSlabRead haar β (traceSlabBefore l h) x)
        (↑(tracePlaneLinks l h) : Set (Site l × Axis)) ∧
      DependsOn (centeredTraceSlabRead haar β (traceSlabAfter l h) y)
        (↑(tracePlaneLinks l h) : Set (Site l × Axis)) := by
  let c := sliceMean (wilsonLaw g l β haar)
  have hh := lt_trans hyh (siteTime_lt y)
  have exterior : (↑(tracePlaneLinks l h) : Set (Site l × Axis)) =
      (↑(traceSlabBefore l h ∪ traceSlabAfter l h) : Set (Site l × Axis))ᶜ := by
    rw [← traceSlabs_exterior]
    ext e
    simp
  have before (U V : Configuration g l) (eq : EqOn U V (↑(traceSlabAfter l h) : Set _)ᶜ) :
      symE x U - c = symE x V - c :=
    congrArg (· - c) (traceBefore_dependsOn hh hx hxh eq)
  have after (U V : Configuration g l) (eq : EqOn U V (↑(traceSlabBefore l h) : Set _)ᶜ) :
      symE y U - c = symE y V - c :=
    congrArg (· - c) (traceAfter_dependsOn hyh eq)
  have sep := traceSlabs_separated hh
  rw [exterior]
  constructor
  · exact wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h)
      sep ((symE_continuous x).sub continuous_const) (fun {_ _} => before _ _)
  · rw [Finset.union_comm]
    exact wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h).symm
      (fun q => (sep q).symm) ((symE_continuous y).sub continuous_const)
      (fun {_ _} => after _ _)

/-- The shared-boundary reads reproduce the connected two-point function
when sampled under the original Wilson law. -/
theorem sliceTwo_eq_integral_boundary_reads (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℝ) {h : ℕ} {x y : Site l}
    (hx : 0 < siteTime x) (hxh : siteTime x < h) (hyh : h < siteTime y) :
    sliceTwo (wilsonLaw g l β haar) x y =
      ∫ W, centeredTraceSlabRead haar β (traceSlabBefore l h) x W *
        centeredTraceSlabRead haar β (traceSlabAfter l h) y W ∂wilsonLaw g l β haar := by
  let A := traceSlabBefore l h
  let B := traceSlabAfter l h
  let c := sliceMean (wilsonLaw g l β haar)
  let F (U : Configuration g l) := symE x U - c
  let G (U : Configuration g l) := symE y U - c
  have hF : Continuous F := (symE_continuous x).sub continuous_const
  have hG : Continuous G := (symE_continuous y).sub continuous_const
  have hh := lt_trans hyh (siteTime_lt y)
  have fext : DependsOn F (↑B : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => congrArg (· - c) (traceBefore_dependsOn hh hx hxh eq)
  have gext : DependsOn G (↑A : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => congrArg (· - c) (traceAfter_dependsOn hyh eq)
  change (∫ W, F W * G W ∂wilsonLaw g l β haar) =
    ∫ W, wilsonSlabRead haar β A F W * wilsonSlabRead haar β B G W ∂wilsonLaw g l β haar
  rw [wilson_moment_on_exterior haar β (traceSlabs_disjoint h) (traceSlabs_separated hh)
    hF hG fext gext]
  apply wilsonExteriorAverage_eq_integral haar β (A ∪ B)
    ((wilsonSlabRead_continuous haar β A hF).mul (wilsonSlabRead_continuous haar β B hG))
  intro U V eq
  have pa := wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h)
    (traceSlabs_separated hh) hF fext eq
  have pb := wilsonSlabRead_dependsOn_exterior haar β (traceSlabs_disjoint h).symm
    (fun q => ((traceSlabs_separated hh) q).symm) hG gext
    (show EqOn U V (↑(B ∪ A) : Set (Site l × Axis))ᶜ by rwa [Finset.union_comm])
  exact congrArg₂ (· * ·) pa pb

/-- Exact periodic trace identity. The integral runs over the tangential links
on just the two cut planes, under their original Wilson marginal. -/
theorem sliceTwo_on_trace_planes (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) {h : ℕ} {x y : Site l}
    (hx : 0 < siteTime x) (hxh : siteTime x < h) (hyh : h < siteTime y) :
    sliceTwo (wilsonLaw g l β haar) x y =
    integrateLinks haar (tracePlaneLinks l h)
      (fun W => integrateLinks haar (traceSlabBefore l h ∪ traceSlabAfter l h)
          (traceWilsonWeight β) W *
        (centeredTraceSlabRead haar β (traceSlabBefore l h) x W *
         centeredTraceSlabRead haar β (traceSlabAfter l h) y W)) (fun _ => 1) /
        wilsonPartition l β haar := by
  have hh := lt_trans hyh (siteTime_lt y)
  let c := sliceMean (wilsonLaw g l β haar)
  have fext : DependsOn (fun U : Configuration g l => symE x U - c)
      (↑(traceSlabAfter l h) : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => congrArg (· - c) (traceBefore_dependsOn hh hx hxh eq)
  have gext : DependsOn (fun U : Configuration g l => symE y U - c)
      (↑(traceSlabBefore l h) : Set (Site l × Axis))ᶜ :=
    fun {_ _} eq => congrArg (· - c) (traceAfter_dependsOn hyh eq)
  unfold sliceTwo
  rw [wilson_moment_on_exterior haar β (traceSlabs_disjoint h)
    (F := fun U => symE x U - c) (G := fun U => symE y U - c)
    (traceSlabs_separated hh) ((symE_continuous x).sub continuous_const)
    ((symE_continuous y).sub continuous_const) fext gext]
  rw [wilsonExteriorAverage, traceSlabs_exterior]
  rfl

/-- The same plane identity for the native periodic time correlation.
The cut is any integral plane strictly between the two translated samples. -/
theorem sliceF_on_trace_planes (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) {n h : ℕ} (hn : n + 1 < l) (h₁ : 1 < h) (h₂ : h < n + 1) :
    sliceF (wilsonLaw g l β haar) n =
    integrateLinks haar (tracePlaneLinks l h)
      (fun W => integrateLinks haar (traceSlabBefore l h ∪ traceSlabAfter l h)
          (traceWilsonWeight β) W *
        (centeredTraceSlabRead haar β (traceSlabBefore l h) (tsite l 1) W *
         centeredTraceSlabRead haar β (traceSlabAfter l h) (tsite l (n + 1)) W)) (fun _ => 1) /
        wilsonPartition l β haar := by
  have hone : 1 < (l : ℕ) := by omega
  have ht₁ := siteTime_tsite (l := l) hone
  have ht₂ := siteTime_tsite (l := l) hn
  have ht : sliceTwo (wilsonLaw g l β haar) (tsite l 1) (tsite l (n+1)) =
      sliceF (wilsonLaw g l β haar) n := by
    unfold sliceF
    rw [sliceTwo_time]
    congr 1
    simp [Nat.cast_add]
  rw [← ht]
  exact sliceTwo_on_trace_planes haar β (by simp [ht₁]) (by rwa [ht₁]) (by rwa [ht₂])

/-- For an odd native sample the two cuts are exactly at (0) and (k+1).
The two centered reads are at (1) and (2k+2). -/
theorem ravelTraceSample_on_planes {slope : ℝ} (Z : ℕ → ℝ)
    {R : ℝ} (hR : 0 < R) {p : ℕ} (hRp : R < (p : ℝ) + 1) :
    let C := ravelWilsonFamily g slope
    ∀ᶠ N in atTop,
      let l := ravelLattice g slope N p
      let β := C.beta N p
      let k := oddScale R N
      let h := k + 1
      ravelTraceSample g slope Z N p R =
        Z N ^ 2 *
          (integrateLinks C.haar (tracePlaneLinks l h)
            (fun W => integrateLinks C.haar (traceSlabBefore l h ∪ traceSlabAfter l h)
                (traceWilsonWeight β) W *
              (@centeredTraceSlabRead g l C.haar C.probability β
                (traceSlabBefore l h) (tsite l 1) W *
               @centeredTraceSlabRead g l C.haar C.probability β
                (traceSlabAfter l h) (tsite l (2 * k + 2)) W))
            (fun _ => 1) / wilsonPartition l β C.haar) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  filter_upwards [oddScale_eventually hR hRp] with N hN
  have hl : (ravelLattice g slope N p : ℕ) = 2 * ((p + 1) * (N + 2)) :=
    ravel_lattice_even slope N p
  have hlen : 2 * oddScale R N + 1 + 1 < (ravelLattice g slope N p : ℕ) := by
    have hhalf : 2 ≤ (p + 1) * (N + 2) := ravel_h_ge N p
    omega
  exact congrArg (Z N ^ 2 * ·) (sliceF_on_trace_planes C.haar (C.beta N p)
    (h := oddScale R N + 1) hlen (by omega) (by omega))

end Lattice


end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.centeredTraceSlabReads_dependOn_planes
#print axioms Foundations.Substitutions.WilsonTick.sliceTwo_eq_integral_boundary_reads
#print axioms Foundations.Substitutions.WilsonTick.ravelTraceSample_on_planes

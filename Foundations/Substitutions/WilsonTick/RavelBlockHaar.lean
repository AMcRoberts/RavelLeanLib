import Foundations.Substitutions.WilsonTick.RavelSolenoidPositivity

/-!
# The block-spin step preserves Haar measure (first piece of the finite carrier)

The YM counterpart of `realized_finite` lives on the block-spin tower. Its first, exact
ingredient: coarsening (`dyadicStepDown`, a coarse link = ordered product of its two fine links)
sends the fine product Haar measure to the coarse product Haar measure, because distinct coarse
links read disjoint pairs of fine links and the product of two independent Haar elements is Haar.

So every effective law of the tower is absolutely continuous with respect to Haar
(`readAt_ac`), and the effective action at every level is defined.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

section General

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- **Reading coordinates through an injective index preserves product measure.** -/
theorem pi_comp_injective {ι : α → β} (hι : Function.Injective ι) :
    MeasurePreserving (fun U : β → G => fun a => U (ι a))
      (Measure.pi fun _ : β => μ) (Measure.pi fun _ : α => μ) := by
  classical
  have hmeas : Measurable (fun U : β → G => fun a => U (ι a)) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (ι a)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  set t : β → Set G := Function.extend ι s (fun _ => Set.univ) with ht
  have hpre : (fun U : β → G => fun a => U (ι a)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h b
      by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        rw [ht, hι.extend_apply]; exact h a
      · rw [ht, Function.extend_apply' _ _ _ hb]; trivial
    · intro h a
      have := h (ι a)
      rwa [ht, hι.extend_apply] at this
  have htm : ∀ b, MeasurableSet (t b) := fun b => by
    by_cases hb : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [ht, hι.extend_apply]; exact hs a
    · rw [ht, Function.extend_apply' _ _ _ hb]; exact MeasurableSet.univ
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) (fun b _ hb => by
      have : ¬ ∃ a, ι a = b := fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      rw [ht, Function.extend_apply' _ _ _ this, measure_univ]),
    Finset.prod_image (fun a _ a' _ h => hι h)]
  exact Finset.prod_congr rfl fun a _ => by rw [ht, hι.extend_apply]

end General

section Mult

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
variable {γ : Type*} [Fintype γ]

/-- The product of two independent Haar elements is Haar. -/
theorem map_mul_haar : (μ.prod μ).map (fun p : G × G => p.1 * p.2) = μ := by
  have h := (measurePreserving_prod_mul μ μ).map_eq
  have hs : (fun p : G × G => p.1 * p.2) = Prod.snd ∘ (fun p : G × G => (p.1, p.1 * p.2)) := rfl
  rw [hs, ← Measure.map_map measurable_snd (measurePreserving_prod_mul μ μ).measurable, h,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- **Pointwise products of two independent Haar configurations are Haar.** -/
theorem pi_mul_pair :
    MeasurePreserving (fun q : (γ → G) × (γ → G) => fun c => q.1 c * q.2 c)
      ((Measure.pi fun _ : γ => μ).prod (Measure.pi fun _ : γ => μ)) (Measure.pi fun _ : γ => μ) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow G G γ (fun _ => μ) (fun _ => μ)).symm
  have h2 : MeasurePreserving (fun w : γ → G × G => fun c => (w c).1 * (w c).2)
      (Measure.pi fun _ : γ => μ.prod μ) (Measure.pi fun _ : γ => μ) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨measurable_fst.mul measurable_snd, map_mul_haar μ⟩
  exact h2.comp h1

end Mult

section Block

variable {g : GaugeGroup} {L₀ : ℕ+} {m : ℕ}

theorem dyadicLiftSite_injective : Function.Injective (dyadicLiftSite (L₀ := L₀) (m := m)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [dyadicLiftSite] at hi
  have hx := ZMod.val_lt (x i)
  have hy := ZMod.val_lt (y i)
  have hs := dyadicLen_succ L₀ m
  apply ZMod.val_injective
  have := congrArg ZMod.val hi
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The two fine links read by each coarse link, indexed by two copies of the coarse links. -/
def blockIndex (L₀ : ℕ+) (m : ℕ) :
    (Site (dyadicLen L₀ m) × Axis) ⊕ (Site (dyadicLen L₀ m) × Axis) →
      Site (dyadicLen L₀ (m + 1)) × Axis
  | .inl e => (dyadicLiftSite L₀ m e.1, e.2)
  | .inr e => (dyadicLiftSite L₀ m e.1 + Pi.single e.2 1, e.2)

theorem blockIndex_injective (hL : 1 < ((dyadicLen L₀ m : ℕ+) : ℕ)) :
    Function.Injective (blockIndex L₀ m) := by
  have hs := dyadicLen_succ L₀ m
  have parity : ∀ (x y : Site (dyadicLen L₀ m)) (a : Axis),
      dyadicLiftSite L₀ m x ≠ dyadicLiftSite L₀ m y + Pi.single a 1 := by
    intro x y a h
    have ha := congrFun h a
    simp only [dyadicLiftSite, Pi.add_apply, Pi.single_eq_same] at ha
    have hx := ZMod.val_lt (x a)
    have hy := ZMod.val_lt (y a)
    have this := congrArg ZMod.val ha
    have e1 : (((2 * (x a).val : ℕ) : ZMod (dyadicLen L₀ (m + 1)).val)).val = 2 * (x a).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have e2 : ((((2 * (y a).val : ℕ) : ZMod (dyadicLen L₀ (m + 1)).val)) + 1).val =
        2 * (y a).val + 1 := by
      rw [ZMod.val_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2 * (y a).val < ((dyadicLen L₀ (m + 1) : ℕ+) : ℕ) by omega),
        ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (show 1 < ((dyadicLen L₀ (m + 1) : ℕ+) : ℕ) by omega),
        Nat.mod_eq_of_lt (show 2 * (y a).val + 1 < ((dyadicLen L₀ (m + 1) : ℕ+) : ℕ) by omega)]
    rw [e1, e2] at this
    omega
  rintro (⟨x, a⟩ | ⟨x, a⟩) (⟨y, b⟩ | ⟨y, b⟩) h <;> simp only [blockIndex, Prod.mk.injEq] at h
  · obtain ⟨h1, rfl⟩ := h; rw [dyadicLiftSite_injective h1]
  · obtain ⟨h1, rfl⟩ := h; exact absurd h1 (parity x y a)
  · obtain ⟨h1, rfl⟩ := h; exact absurd h1.symm (parity y x a)
  · obtain ⟨h1, rfl⟩ := h; rw [dyadicLiftSite_injective (add_right_cancel h1)]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]

/-- **The block-spin step preserves product Haar measure.** -/
theorem dyadicStepDown_haar (hL : 1 < ((dyadicLen L₀ m : ℕ+) : ℕ)) :
    MeasurePreserving (dyadicStepDown (g := g) L₀ m)
      (Measure.pi fun _ : Site (dyadicLen L₀ (m + 1)) × Axis => haar)
      (Measure.pi fun _ : Site (dyadicLen L₀ m) × Axis => haar) := by
  have h1 := pi_comp_injective haar (blockIndex_injective (L₀ := L₀) (m := m) hL)
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Site (dyadicLen L₀ m) × Axis) ⊕ (Site (dyadicLen L₀ m) × Axis) => haar)
  have h3 := pi_mul_pair haar (γ := Site (dyadicLen L₀ m) × Axis)
  have hc := h3.comp (h2.comp h1)
  convert hc using 1
  funext U
  funext ⟨x, a⟩
  rfl

/-- **Multi-step coarsening preserves product Haar measure.** -/
theorem dyadicDown_haar (hL : ∀ k, 1 < ((dyadicLen L₀ k : ℕ+) : ℕ)) (m : ℕ) :
    ∀ M, m ≤ M → MeasurePreserving (dyadicDown (g := g) L₀ m M)
      (Measure.pi fun _ : Site (dyadicLen L₀ M) × Axis => haar)
      (Measure.pi fun _ : Site (dyadicLen L₀ m) × Axis => haar) := by
  intro M
  induction M with
  | zero =>
    intro hle
    have hm : m = 0 := Nat.eq_zero_of_le_zero hle
    subst hm
    rw [dyadicDown_self]; exact MeasurePreserving.id _
  | succ M ih =>
    intro hle
    by_cases heq : m = M + 1
    · subst heq; rw [dyadicDown_self]; exact MeasurePreserving.id _
    · have hne : m ≠ M + 1 := heq
      have e : dyadicDown (g := g) L₀ m (M + 1) = dyadicDown L₀ m M ∘ dyadicStepDown L₀ M := by
        funext U; simp only [dyadicDown, dif_neg hne, Function.comp_apply]
      rw [e]
      exact (ih (by omega)).comp (dyadicStepDown_haar haar (hL M))

/-- **Every effective law is absolutely continuous with respect to Haar.** -/
theorem readAt_ac (β : ℕ → ℝ) (hL : ∀ k, 1 < ((dyadicLen L₀ k : ℕ+) : ℕ)) {m M : ℕ} (h : m ≤ M) :
    ((dyadicWilsonTower g L₀ β).readAt haar M m).toMeasure ≪
      Measure.pi fun _ : Site (dyadicLen L₀ m) × Axis => haar := by
  have hmap : ((dyadicWilsonTower g L₀ β).readAt haar M m).toMeasure =
      (wilsonLaw g (dyadicLen L₀ M) (β M) haar).map (dyadicDown L₀ m M) :=
    ProbabilityMeasure.toMeasure_map ((dyadicWilsonTower g L₀ β).law haar M)
      (dyadicDown_continuous L₀ m M).measurable.aemeasurable
  have h1 : (wilsonLaw g (dyadicLen L₀ M) (β M) haar).map (dyadicDown L₀ m M) ≪
      (Measure.pi fun _ : Site (dyadicLen L₀ M) × Axis => haar).map (dyadicDown (g := g) L₀ m M) :=
    (withDensity_absolutelyContinuous _ _).map (dyadicDown_continuous L₀ m M).measurable
  have h2 : (Measure.pi fun _ : Site (dyadicLen L₀ M) × Axis => haar).map (dyadicDown (g := g) L₀ m M) ≪
      Measure.pi fun _ : Site (dyadicLen L₀ m) × Axis => haar :=
    Measure.absolutelyContinuous_of_le (le_of_eq (dyadicDown_haar haar hL m M h).map_eq)
  exact hmap ▸ h1.trans h2

end Block

/-- **The one-block recursion (weak form)**, for any refinement tower: integrals against the
level-`m` effective law are integrals of the block pullback against the level-`m+1` law. -/
theorem readAt_one_block {g : GaugeGroup} (T : WilsonTower g) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {m M : ℕ} (h : m < M) (F : Configuration g (T.L m) →ᵇ ℝ) :
    ∫ V, F V ∂(T.readAt haar M m).toMeasure =
      ∫ U, F (T.down m (m + 1) U) ∂(T.readAt haar M (m + 1)).toMeasure := by
  rw [T.readAt_step haar h, ProbabilityMeasure.toMeasure_map]
  exact integral_map (T.down_cont m (m + 1)).measurable.aemeasurable F.continuous.aestronglyMeasurable

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.readAt_ac
#print axioms Foundations.Substitutions.WilsonTick.readAt_one_block

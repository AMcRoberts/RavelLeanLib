import ChallengeSpec
import Foundations.Substitutions.WilsonTick.RavelExpChart

/-!
# The key lemma for a gauge group

The matrices of `g.image` form a closed set closed under powers and inverses, so limit directions
of logarithms of group elements near the identity lie in `g.lieAlgebra` (via `generates`).
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable (g : GaugeGroup)

/-- The matrices of the gauge group. -/
def groupMats : Set (MatC g.n) := Set.range fun u : g.image => (u.1 : MatC g.n)

theorem groupMats_closed : IsClosed (groupMats g) := by
  have h1 : IsClosed (Matrix.unitaryGroup (Fin (g.n + 1)) ℂ : Set (MatC g.n)) := isClosed_unitary
  have e1 := h1.isClosedEmbedding_subtypeVal
  have e2 := g.imageClosed.isClosedEmbedding_subtypeVal
  have := (e1.comp e2).isClosed_range
  exact this

theorem groupMats_pow : ∀ U ∈ groupMats g, ∀ n : ℕ, U ^ n ∈ groupMats g := by
  rintro _ ⟨u, rfl⟩ n
  exact ⟨u ^ n, by simp⟩

theorem groupMats_inv : ∀ U ∈ groupMats g, U⁻¹ ∈ groupMats g := by
  rintro _ ⟨u, rfl⟩
  refine ⟨u⁻¹, ?_⟩
  symm
  apply Matrix.inv_eq_left_inv
  have := congrArg (fun v : g.image => (v.1 : MatC g.n)) (inv_mul_cancel u)
  simpa using this

/-- **Limit directions of group logarithms lie in the Lie algebra.** -/
theorem mem_lieAlgebra_of_limit_direction {Xs : ℕ → MatC g.n}
    (hmem : ∀ k, NormedSpace.exp (Xs k) ∈ groupMats g) (hne : ∀ k, Xs k ≠ 0)
    (h0 : Filter.Tendsto Xs Filter.atTop (nhds 0)) {X : MatC g.n}
    (hdir : Filter.Tendsto (fun k => ‖Xs k‖⁻¹ • Xs k) Filter.atTop (nhds X)) :
    X ∈ g.lieAlgebra :=
  (g.generates X).mpr fun t =>
    exp_mem_of_limit_direction_all (groupMats_closed g) (groupMats_pow g) (groupMats_inv g)
      hmem hne h0 hdir t


/-- **No transverse directions.** For a subspace `V` meeting the Lie algebra only in `0`, there is no
sequence of nonzero `Y_k ∈ V`, `Y_k → 0`, with `exp Y_k` in the group. -/
theorem no_transverse (V : Submodule ℝ (MatC g.n)) (hV : g.lieAlgebra ⊓ V = ⊥)
    {Ys : ℕ → V} (hmem : ∀ k, NormedSpace.exp ((Ys k : MatC g.n)) ∈ groupMats g)
    (hne : ∀ k, Ys k ≠ 0) (h0 : Filter.Tendsto Ys Filter.atTop (nhds 0)) : False := by
  set Zs : ℕ → V := fun k => ‖Ys k‖⁻¹ • Ys k
  have hZ : ∀ k, Zs k ∈ Metric.sphere (0 : V) 1 := fun k => by
    simp only [Zs, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k))
  obtain ⟨Y, hY, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hZ
  have hYV : (Y : MatC g.n) ∈ g.lieAlgebra := by
    refine mem_lieAlgebra_of_limit_direction g (Xs := fun k => (Ys (φ k) : MatC g.n))
      (fun k => hmem (φ k)) (fun k => by simpa using hne (φ k)) ?_ ?_
    · have := (continuous_subtype_val.tendsto (0 : V)).comp (h0.comp hφ.tendsto_atTop)
      exact this
    · have := (continuous_subtype_val.tendsto Y).comp hlim
      refine this.congr fun k => ?_
      simp [Zs, Submodule.coe_norm]
  have h0Y : (Y : MatC g.n) ∈ g.lieAlgebra ⊓ V := ⟨hYV, Y.2⟩
  rw [hV, Submodule.mem_bot] at h0Y
  have : Y = 0 := Subtype.ext h0Y
  rw [this, mem_sphere_iff_norm, sub_zero, norm_zero] at hY
  exact zero_ne_one hY

/-! ## The split exponential chart -/

section Chart

variable (V : Submodule ℝ (MatC g.n)) (hV : IsCompl g.lieAlgebra V)

/-- `(X, Y) ↦ exp X · exp Y` on `lieAlgebra × V`. -/
def splitExp (p : g.lieAlgebra × V) : MatC g.n :=
  NormedSpace.exp (p.1 : MatC g.n) * NormedSpace.exp (p.2 : MatC g.n)

/-- `(X, Y) ↦ X + Y` as a continuous linear equivalence. -/
def splitEquiv : (g.lieAlgebra × V) ≃L[ℝ] MatC g.n :=
  (Submodule.prodEquivOfIsCompl _ _ hV).toContinuousLinearEquiv

theorem exp_comp_strict (L : (g.lieAlgebra × V) →L[ℝ] MatC g.n) :
    HasStrictFDerivAt (fun p => NormedSpace.exp (L p)) L 0 := by
  have he := exp_strict g.n
  rw [← map_zero L] at he
  have := he.comp (0 : g.lieAlgebra × V) L.hasStrictFDerivAt
  convert this using 1 <;> first | rfl | exact ContinuousLinearMap.ext fun _ => rfl

theorem splitExp_strict :
    HasStrictFDerivAt (splitExp g V)
      ((splitEquiv g V hV : (g.lieAlgebra × V) ≃L[ℝ] MatC g.n) :
        (g.lieAlgebra × V) →L[ℝ] MatC g.n) 0 := by
  set L1 : (g.lieAlgebra × V) →L[ℝ] MatC g.n :=
    g.lieAlgebra.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  set L2 : (g.lieAlgebra × V) →L[ℝ] MatC g.n := V.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have h := (exp_comp_strict g V L1).mul' (exp_comp_strict g V L2)
  have hfun : ((fun p => NormedSpace.exp (L1 p)) * fun p => NormedSpace.exp (L2 p)) =
      splitExp g V := rfl
  rw [hfun] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  change NormedSpace.exp (L1 0) * L2 p + L1 p * NormedSpace.exp (L2 0) =
    (p.1 : MatC g.n) + (p.2 : MatC g.n)
  rw [map_zero, map_zero, NormedSpace.exp_zero, one_mul, mul_one]
  exact add_comm _ _

/-- The split chart: a local homeomorphism from a neighbourhood of `0` onto a neighbourhood of `1`. -/
def splitChart : OpenPartialHomeomorph (g.lieAlgebra × V) (MatC g.n) :=
  (splitExp_strict g V hV).toOpenPartialHomeomorph _

theorem splitChart_coe : ⇑(splitChart g V hV) = splitExp g V :=
  (splitExp_strict g V hV).toOpenPartialHomeomorph_coe

theorem zero_mem_splitChart_source : (0 : g.lieAlgebra × V) ∈ (splitChart g V hV).source :=
  (splitExp_strict g V hV).mem_toOpenPartialHomeomorph_source

theorem splitExp_zero : splitExp g V 0 = 1 := by
  simp [splitExp, NormedSpace.exp_zero]

theorem groupMats_mul : ∀ A ∈ groupMats g, ∀ B ∈ groupMats g, A * B ∈ groupMats g := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact ⟨u * v, by simp⟩

theorem exp_mem_groupMats {X : MatC g.n} (hX : X ∈ g.lieAlgebra) : NormedSpace.exp X ∈ groupMats g := by
  have := (g.generates X).mp hX 1
  rw [one_smul] at this
  exact this

end Chart

/-- **Closed-subgroup theorem, local form.** Near the identity every group matrix is the
exponential of a Lie-algebra element. -/
theorem group_near_one : ∃ U ∈ nhds (1 : MatC g.n), ∀ A ∈ groupMats g, A ∈ U →
    ∃ X ∈ g.lieAlgebra, NormedSpace.exp X = A := by
  obtain ⟨V, hV⟩ : ∃ W : Submodule ℝ (MatC g.n), IsCompl g.lieAlgebra W :=
    Submodule.exists_isCompl g.lieAlgebra
  set C := splitChart g V hV
  have h0s := zero_mem_splitChart_source g V hV
  have hC0 : C 0 = 1 := by rw [splitChart_coe, splitExp_zero]
  have h1t : (1 : MatC g.n) ∈ C.target := by rw [← hC0]; exact C.map_source h0s
  have hsymm1 : C.symm 1 = 0 := by rw [← hC0]; exact C.left_inv h0s
  by_contra hcon
  push_neg at hcon
  haveI : (nhds (1 : MatC g.n)).IsCountablyGenerated :=
    (Metric.nhds_basis_ball_inv_nat_succ (x := (1 : MatC g.n))).isCountablyGenerated
  have hbasis := Filter.exists_antitone_basis (nhds (1 : MatC g.n))
  obtain ⟨s, hs⟩ := hbasis
  have hbad : ∀ k, ∃ A ∈ groupMats g, A ∈ s k ∩ C.target ∧ ∀ X ∈ g.lieAlgebra, NormedSpace.exp X ≠ A :=
    fun k => by
      obtain ⟨A, hA, hAU, hAX⟩ := hcon (s k ∩ C.target)
        (Filter.inter_mem (hs.mem k) (C.open_target.mem_nhds h1t))
      exact ⟨A, hA, hAU, hAX⟩
  choose A hAg hAs hAX using hbad
  have hA1 : Filter.Tendsto A Filter.atTop (nhds 1) := hs.tendsto fun k => (hAs k).1
  set q : ℕ → g.lieAlgebra × V := fun k => C.symm (A k)
  have hq0 : Filter.Tendsto q Filter.atTop (nhds 0) := by
    have := (C.continuousAt_symm h1t).tendsto.comp hA1
    rwa [hsymm1] at this
  have hCq : ∀ k, splitExp g V (q k) = A k := fun k => by
    rw [← splitChart_coe g V hV]; exact C.right_inv (hAs k).2
  have hY : ∀ k, (q k).2 ≠ 0 := fun k hk => by
    apply hAX k ((q k).1 : MatC g.n) (q k).1.2
    rw [← hCq k, splitExp, hk]
    simp [NormedSpace.exp_zero]
  have hYmem : ∀ k, NormedSpace.exp (((q k).2 : V) : MatC g.n) ∈ groupMats g := fun k => by
    have e : NormedSpace.exp (((q k).2 : V) : MatC g.n) =
        NormedSpace.exp (-((q k).1 : MatC g.n)) * A k := by
      have hc : NormedSpace.exp (-((q k).1 : MatC g.n)) * NormedSpace.exp ((q k).1 : MatC g.n) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl ((q k).1 : MatC g.n))), neg_add_cancel,
          NormedSpace.exp_zero]
      rw [← hCq k, splitExp, ← mul_assoc, hc, one_mul]
    rw [e]
    exact groupMats_mul g _ (exp_mem_groupMats g (g.lieAlgebra.neg_mem (q k).1.2)) _ (hAg k)
  have hY0 : Filter.Tendsto (fun k => (q k).2) Filter.atTop (nhds 0) := by
    have := (continuous_snd.tendsto (0 : g.lieAlgebra × V)).comp hq0
    exact this
  exact no_transverse g V hV.inf_eq_bot hYmem hY hY0

/-- **Closed-subgroup theorem with small logarithms.** For every `ρ > 0`, near the identity every
group matrix is `exp X` with `X` in the Lie algebra and `‖X‖ < ρ`. -/
theorem group_near_one_small {ρ : ℝ} (hρ : 0 < ρ) : ∃ U ∈ nhds (1 : MatC g.n),
    ∀ A ∈ groupMats g, A ∈ U → ∃ X ∈ g.lieAlgebra, ‖X‖ < ρ ∧ NormedSpace.exp X = A := by
  obtain ⟨V, hV⟩ : ∃ W : Submodule ℝ (MatC g.n), IsCompl g.lieAlgebra W :=
    Submodule.exists_isCompl g.lieAlgebra
  set C := splitChart g V hV
  have h0s := zero_mem_splitChart_source g V hV
  have hC0 : C 0 = 1 := by rw [splitChart_coe, splitExp_zero]
  have h1t : (1 : MatC g.n) ∈ C.target := by rw [← hC0]; exact C.map_source h0s
  have hsymm1 : C.symm 1 = 0 := by rw [← hC0]; exact C.left_inv h0s
  by_contra hcon
  push Not at hcon
  haveI : (nhds (1 : MatC g.n)).IsCountablyGenerated :=
    (Metric.nhds_basis_ball_inv_nat_succ (x := (1 : MatC g.n))).isCountablyGenerated
  obtain ⟨s, hs⟩ := Filter.exists_antitone_basis (nhds (1 : MatC g.n))
  have hbad : ∀ k, ∃ A ∈ groupMats g, A ∈ s k ∩ C.target ∧
      ∀ X ∈ g.lieAlgebra, ‖X‖ < ρ → NormedSpace.exp X ≠ A := fun k => by
    obtain ⟨A, hA, hAU, hAX⟩ := hcon (s k ∩ C.target)
      (Filter.inter_mem (hs.mem k) (C.open_target.mem_nhds h1t))
    exact ⟨A, hA, hAU, hAX⟩
  choose A hAg hAs hAX using hbad
  have hA1 : Filter.Tendsto A Filter.atTop (nhds 1) := hs.tendsto fun k => (hAs k).1
  set q : ℕ → g.lieAlgebra × V := fun k => C.symm (A k)
  have hq0 : Filter.Tendsto q Filter.atTop (nhds 0) := by
    have := (C.continuousAt_symm h1t).tendsto.comp hA1
    rwa [hsymm1] at this
  have hCq : ∀ k, splitExp g V (q k) = A k := fun k => by
    rw [← splitChart_coe g V hV]; exact C.right_inv (hAs k).2
  have hX0 : Filter.Tendsto (fun k => ‖((q k).1 : MatC g.n)‖) Filter.atTop (nhds 0) := by
    have h := ((continuous_subtype_val.comp continuous_fst).tendsto (0 : g.lieAlgebra × V)).comp hq0
    have h' := h.norm
    simpa using h'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hX0.eventually (gt_mem_nhds hρ))
  have hY : ∀ j, (q (j + N)).2 ≠ 0 := fun j hk => by
    apply hAX (j + N) ((q (j + N)).1 : MatC g.n) (q (j + N)).1.2 (hN (j + N) (by omega))
    rw [← hCq (j + N), splitExp, hk]
    simp [NormedSpace.exp_zero]
  have hYmem : ∀ j, NormedSpace.exp (((q (j + N)).2 : V) : MatC g.n) ∈ groupMats g := fun j => by
    have e : NormedSpace.exp (((q (j + N)).2 : V) : MatC g.n) =
        NormedSpace.exp (-((q (j + N)).1 : MatC g.n)) * A (j + N) := by
      have hc : NormedSpace.exp (-((q (j + N)).1 : MatC g.n)) *
          NormedSpace.exp ((q (j + N)).1 : MatC g.n) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _
          (Commute.neg_left (Commute.refl ((q (j + N)).1 : MatC g.n))), neg_add_cancel,
          NormedSpace.exp_zero]
      rw [← hCq (j + N), splitExp, ← mul_assoc, hc, one_mul]
    rw [e]
    exact groupMats_mul g _ (exp_mem_groupMats g (g.lieAlgebra.neg_mem (q (j + N)).1.2)) _
      (hAg (j + N))
  have hY0 : Filter.Tendsto (fun j => (q (j + N)).2) Filter.atTop (nhds 0) := by
    have := ((continuous_snd.tendsto (0 : g.lieAlgebra × V)).comp hq0).comp
      (Filter.tendsto_add_atTop_nat N)
    exact this
  exact no_transverse g V hV.inf_eq_bot hYmem hY hY0

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.group_near_one
#print axioms Foundations.Substitutions.WilsonTick.group_near_one_small

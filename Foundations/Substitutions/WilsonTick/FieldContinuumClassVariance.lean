import Foundations.Substitutions.WilsonTick.BridgeCellCover

/-! Orthogonal source-link probes in one conditional Wilson class.
All coordinates are evaluated under the actual normalized bridge law. -/

namespace Foundations.Substitutions.WilsonTick

open Finset MeasureTheory YM YM.Lattice YM.Slice YM.Wilson YM.Next.Foundations
open scoped Quaternion BigOperators

noncomputable section

variable {a : Axis} {n : Side}

open Classical in
/-- A link not in the current pass retains the unused Haar coordinate. -/
def bridgeClassLinkDensity (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (e : Tile a n) (u : SUtwo.El) : ℝ :=
  if bridgeCellClass e = c then middleCellLaw β s {e} Y (Function.update Y e u) else 1

private theorem bridge_class_link_density_one (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) :
    ∫ u, bridgeClassLinkDensity β s c Y e u ∂SUtwo.probHaar = 1 := by
  classical
  by_cases he : bridgeCellClass e = c
  · simp only [bridgeClassLinkDensity,if_pos he]
    let f := fun u => middleCellLaw β s {e} Y (Function.update Y e u)
    have cf : Continuous f :=
      (middle_cell_law_continuous β s {e} Y).comp (continuous_const.update e continuous_id)
    have h := measurePreserving_eval (fun _ : Tile a n => SUtwo.probHaar) e
    have ee : (∫ V, f (V e) ∂Slice.trans n SUtwo a) = ∫ u, f u ∂SUtwo.probHaar := by
      have em : AEStronglyMeasurable f ((Slice.trans n SUtwo a).map (Function.eval e)) := by
        change AEStronglyMeasurable f ((Measure.pi _).map _)
        rw [h.map_eq]
        exact cf.aestronglyMeasurable
      have eq := integral_map h.measurable.aemeasurable em
      rw [show (Slice.trans n SUtwo a).map (Function.eval e) = SUtwo.probHaar from
        h.map_eq] at eq
      exact eq.symm
    change (∫ u, f u ∂SUtwo.probHaar) = _
    rw [← ee]
    have factor (V : Leaf SUtwo a n) : f (V e) = middleCellLaw β s {e} Y V := by
      apply middle_cell_law_same_input
      intro d hd
      rw [Finset.mem_singleton.mp hd,Function.update_self]
    simp_rw [factor]
    exact middle_cell_law_mass_one β s {e} Y
  · simp [bridgeClassLinkDensity,he]

/-- Exact product moments of one plaquette-disjoint class. The
density and normalization here are those of the Wilson bridge. -/
theorem bridge_class_product_moment (hn : 2 ≤ n.val) (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (f : Tile a n → SUtwo.El → ℝ) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    (∫ V, middleCellLaw β s B Y V * (∏ e, f e (V e)) ∂Slice.trans n SUtwo a) =
      ∏ e, ∫ u, bridgeClassLinkDensity β s c Y e u * f e u ∂SUtwo.probHaar := by
  classical
  intro B
  have factor (V : Leaf SUtwo a n) : middleCellLaw β s B Y V =
      ∏ e, bridgeClassLinkDensity β s c Y e (V e) := by
    rw [bridge_cell_class_law hn]
    unfold bridgeClassLinkDensity
    rw [← Finset.prod_filter]
    exact Finset.prod_congr rfl fun e _ => middle_cell_law_same_input β s {e} Y V
      (Function.update Y e (V e)) (fun d hd => by
        rw [Finset.mem_singleton.mp hd,Function.update_self])
  simp_rw [factor,← Finset.prod_mul_distrib]
  unfold Slice.trans
  exact integral_fintype_prod_eq_prod (E := fun _ : Tile a n => SUtwo.El)
    (fun e u => bridgeClassLinkDensity β s c Y e u * f e u)
    (μ := fun _ => SUtwo.probHaar)

private theorem bridge_class_coord_continuous (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) :
    Continuous (bridgeClassLinkDensity β s c Y e) := by
  classical
  by_cases he : bridgeCellClass e = c
  · have eq : bridgeClassLinkDensity β s c Y e = fun u =>
        middleCellLaw β s {e} Y (Function.update Y e u) := by
      funext u
      simp [bridgeClassLinkDensity, he]
    rw [eq]
    exact (middle_cell_law_continuous β s {e} Y).comp (continuous_const.update e continuous_id)
  · have eq : bridgeClassLinkDensity β s c Y e = fun _ => 1 := by
      funext u
      simp [bridgeClassLinkDensity, he]
    rw [eq]
    exact continuous_const

theorem middle_cell_law_nonneg (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (B : Finset (Tile a n)) (Y V : Leaf SUtwo a n) :
    0 ≤ middleCellLaw β s B Y V := by
  unfold middleCellLaw Foundations.Spectral.MatchedExchange.normalized
  exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)

private theorem bridge_class_coord_nonneg (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) (u : SUtwo.El) :
    0 ≤ bridgeClassLinkDensity β s c Y e u := by
  classical
  by_cases he : bridgeCellClass e = c
  · simpa [bridgeClassLinkDensity, he] using
      middle_cell_law_nonneg β s {e} Y (Function.update Y e u)
  · simp [bridgeClassLinkDensity, he]

/-- Site marginals with their true Wilson densities, to be sampled
independently on a plaquette-disjoint spatial pass. -/
def bridgeClassCoordinateLaw (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) : Measure SUtwo.El :=
  SUtwo.probHaar.withDensity (fun u => ENNReal.ofReal (bridgeClassLinkDensity β s c Y e u))

instance bridgeClassCoordinateLaw_probability (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) :
    IsProbabilityMeasure (bridgeClassCoordinateLaw β s c Y e) := by
  constructor
  rw [bridgeClassCoordinateLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := bridge_class_coord_continuous β s c Y e
  rw [← ofReal_integral_eq_lintegral_ofReal
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall (bridge_class_coord_nonneg β s c Y e)),
    bridge_class_link_density_one]
  simp

/-- Full conditional disintegration on a spatial pass. The equality
of measures permits resampling any subset while retaining the
complement, including arbitrary readouts that mix link coordinates. -/
theorem bridge_class_product_law (hn : 2 ≤ n.val) (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    (Slice.trans n SUtwo a).withDensity (fun V => ENNReal.ofReal (middleCellLaw β s B Y V)) =
      Measure.pi (bridgeClassCoordinateLaw β s c Y) := by
  classical
  intro B
  symm
  refine Measure.pi_eq (μ := bridgeClassCoordinateLaw β s c Y) fun S hS => ?_
  let f := fun e => (S e).indicator (fun _ : SUtwo.El => (1 : ℝ))
  let ρ := middleCellLaw β s B Y
  have prodInd (V : Leaf SUtwo a n) :
      (∏ e, f e (V e)) = (Set.univ.pi S).indicator (fun _ => (1 : ℝ)) V := by
    by_cases h : ∀ e, V e ∈ S e
    · simp [f, h]
    · push Not at h
      obtain ⟨e, he⟩ := h
      have out : V ∉ Set.univ.pi S := fun h => he (Set.mem_univ_pi.mp h e)
      rw [Set.indicator_of_notMem out]
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [f, he]
  have iρ : Integrable ρ (Slice.trans n SUtwo a) :=
    (middle_cell_law_continuous β s B Y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have rect : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  rw [withDensity_apply _ rect, ← ofReal_integral_eq_lintegral_ofReal iρ.integrableOn
    (Filter.Eventually.of_forall (middle_cell_law_nonneg β s B Y))]
  have localMass (e : Tile a n) :
      bridgeClassCoordinateLaw β s c Y e (S e) =
      ENNReal.ofReal (∫ u, bridgeClassLinkDensity β s c Y e u * f e u ∂SUtwo.probHaar) := by
    have h := bridge_class_coord_continuous β s c Y e
    rw [bridgeClassCoordinateLaw, withDensity_apply _ (hS e),
      ← ofReal_integral_eq_lintegral_ofReal
        (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
        (Filter.Eventually.of_forall (bridge_class_coord_nonneg β s c Y e)),
      ← integral_indicator (hS e)]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    by_cases hu : u ∈ S e <;> simp [f, hu]
  simp_rw [localMass]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    rw [← bridge_class_product_moment hn β s c Y f, ← integral_indicator rect]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro V
    change (Set.univ.pi S).indicator ρ V = ρ V * (∏ e, f e (V e))
    rw [prodInd]
    by_cases hv : V ∈ Set.univ.pi S <;> simp [hv]
  · intro e _
    apply integral_nonneg
    intro u
    exact mul_nonneg (bridge_class_coord_nonneg β s c Y e u)
      (by by_cases hu : u ∈ S e <;> simp [f, hu])

private theorem bridge_class_single_moment (hn : 2 ≤ n.val) (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e : Tile a n) (φ : SUtwo.El → ℝ) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    (∫ V, middleCellLaw β s B Y V * φ (V e) ∂Slice.trans n SUtwo a) =
      ∫ u, bridgeClassLinkDensity β s c Y e u * φ u ∂SUtwo.probHaar := by
  classical
  intro B
  let f := Function.update (fun _ : Tile a n => fun _ : SUtwo.El => (1:ℝ)) e φ
  have prod (V : Leaf SUtwo a n) : (∏ i, f i (V i)) = φ (V e) := by
    rw [Finset.prod_eq_single e]
    · simp [f]
    · intro i _ ne
      simp [f,Function.update_of_ne ne]
    · simp
  have h := bridge_class_product_moment hn β s c Y f
  simp_rw [prod] at h
  rw [h,Finset.prod_eq_single e]
  · simp [f]
  · intro i _ ne
    simp [f,Function.update_of_ne ne,bridge_class_link_density_one]
  · simp

private theorem bridge_class_pair_moment (hn : 2 ≤ n.val) (β : ℝ) (s : Tile a n → ℍ[ℝ])
    (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n) (e d : Tile a n) (ne : e ≠ d)
    (φ ψ : SUtwo.El → ℝ) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    (∫ V, middleCellLaw β s B Y V * (φ (V e) * ψ (V d)) ∂Slice.trans n SUtwo a) =
      (∫ u, bridgeClassLinkDensity β s c Y e u * φ u ∂SUtwo.probHaar) *
      (∫ u, bridgeClassLinkDensity β s c Y d u * ψ u ∂SUtwo.probHaar) := by
  classical
  intro B
  let f := Function.update (Function.update (fun _ : Tile a n => fun _ : SUtwo.El => (1:ℝ)) d ψ) e φ
  have prod (V : Leaf SUtwo a n) : (∏ i, f i (V i)) = φ (V e) * ψ (V d) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (V i)) (Finset.mem_univ e),
      Finset.prod_eq_single d]
    · simp [f,Function.update_of_ne ne.symm]
    · intro i hi nd
      have ne' := (Finset.mem_erase.mp hi).1
      simp [f,Function.update_of_ne ne',Function.update_of_ne nd]
    · simp [ne.symm]
  have h := bridge_class_product_moment hn β s c Y f
  simp_rw [prod] at h
  rw [h,← Finset.mul_prod_erase Finset.univ
    (fun i => ∫ u, bridgeClassLinkDensity β s c Y i u * f i u ∂SUtwo.probHaar) (Finset.mem_univ e),
    Finset.prod_eq_single d]
  · simp [f,Function.update_of_ne ne.symm]
  · intro i hi nd
    have ne' := (Finset.mem_erase.mp hi).1
    simp [f,Function.update_of_ne ne',Function.update_of_ne nd,bridge_class_link_density_one]
  · simp [ne.symm]

/-- A whole conditional class can pay the orthogonal source probes
simultaneously. The number of cells in a class does not divide the
quadratic bound. -/
theorem bridge_class_centered_probes (hn : 2 ≤ n.val) (β : ℝ)
    (s : Tile a n → ℍ[ℝ]) (c : Flat a × (Flat a → Fin 3)) (Y : Leaf SUtwo a n)
    (F : Leaf SUtwo a n → ℝ) (hF : Continuous F)
    (probe : Tile a n → SUtwo.El → ℝ) (cont : ∀ e, Continuous (probe e))
    (centered : ∀ e, ∫ u, bridgeClassLinkDensity β s c Y e u * probe e u ∂SUtwo.probHaar = 0) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let ρ := middleCellLaw β s B Y
    (2 * ∑ e ∈ B, ∫ V, ρ V * (F V * probe e (V e)) ∂Slice.trans n SUtwo a) -
      (∑ e ∈ B, ∫ u, bridgeClassLinkDensity β s c Y e u * (probe e u)^2 ∂SUtwo.probHaar) ≤
      ∫ V, ρ V * (F V)^2 ∂Slice.trans n SUtwo a := by
  classical
  intro B ρ
  let μ := Slice.trans n SUtwo a
  let tr := fun e (V : Leaf SUtwo a n) => probe e (V e)
  let G := fun V => ∑ e ∈ B, tr e V
  let norm := fun e => ∫ u, bridgeClassLinkDensity β s c Y e u * (probe e u)^2 ∂SUtwo.probHaar
  have ρc := middle_cell_law_continuous β s B Y
  have tc (e) : Continuous (tr e) := (cont e).comp (continuous_apply e)
  have gc : Continuous G := continuous_finsetSum _ fun e _ => tc e
  have int (f : Leaf SUtwo a n → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gram (e d : Tile a n) :
      (∫ V, ρ V * (tr e V*tr d V) ∂μ) = if e = d then norm e else 0 := by
    by_cases h : e=d
    · subst d
      rw [if_pos rfl]
      simp_rw [← pow_two]
      exact bridge_class_single_moment hn β s c Y e (fun u => (probe e u)^2)
    · rw [if_neg h]
      change (∫ V, ρ V * (probe e (V e)*probe d (V d)) ∂μ) = 0
      rw [bridge_class_pair_moment hn β s c Y e d h (probe e) (probe d),
        centered e,zero_mul]
  have Gsquare : (∫ V, ρ V * (G V)^2 ∂μ) = ∑ e ∈ B, norm e := by
    unfold G
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro e he
      rw [integral_finsetSum]
      · simp_rw [gram]
        rw [Finset.sum_eq_single e]
        · simp
        · intro d _ hd
          simp [Ne.symm hd]
        · simp [he]
      · intro d _
        exact int _ (ρc.mul ((tc e).mul (tc d)))
    · intro e _
      exact int _ (continuous_finsetSum _ fun d _ => ρc.mul ((tc e).mul (tc d)))
  have mixed : (∫ V, ρ V * (F V*G V) ∂μ) =
    ∑ e ∈ B, ∫ V, ρ V * (F V*tr e V) ∂μ := by
    unfold G
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun e _ => int _ (ρc.mul (hF.mul (tc e))))
  have pos : 0 ≤ ∫ V, ρ V * (F V-G V)^2 ∂μ := by
    apply integral_nonneg
    intro V
    apply mul_nonneg _ (sq_nonneg _)
    unfold ρ middleCellLaw Foundations.Spectral.MatchedExchange.normalized
    exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have e (V) : ρ V * (F V-G V)^2 =
      (ρ V*(F V)^2 + ρ V*(G V)^2) - 2*(ρ V*(F V*G V)) := by ring
  simp_rw [e] at pos
  have A := int _ (ρc.mul (hF.pow 2))
  have Q := int _ (ρc.mul (gc.pow 2))
  have M := int _ (ρc.mul (hF.mul gc))
  rw [integral_sub (f := fun V => ρ V*(F V)^2+ρ V*(G V)^2)
      (g := fun V => 2*(ρ V*(F V*G V))) (A.add Q) (M.const_mul _),
    integral_add (f := fun V => ρ V*(F V)^2) (g := fun V => ρ V*(G V)^2) A Q,
    integral_const_mul,Gsquare,mixed] at pos
  change 2 * (∑ e ∈ B, ∫ V, ρ V*(F V*tr e V) ∂μ) - (∑ e ∈ B, norm e) ≤ _
  linarith only [pos]

end
end Foundations.Substitutions.WilsonTick

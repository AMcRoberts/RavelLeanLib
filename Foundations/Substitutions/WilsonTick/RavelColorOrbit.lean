import Foundations.Substitutions.WilsonTick.RavelParallelSector

/-! # Quantitative anti-concentration for parallel colors -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section

variable {G : YM.Gauge}

private theorem exists_moving_color (hg : G.Simple) (v : G.Color) (hv : ‖v‖ = 1) :
    ∃ x : G.Color, 0 < dist (G.adjoint (G.lieExp x) v) v := by
  by_contra! h
  have eq (x : G.Color) : (fun t : ℝ => G.adjoint (G.lieExp (t • x)) v) = fun _ => v :=
    funext fun t => dist_le_zero.mp (h _)
  have comm (x : G.Color) : G.ad x v = 0 := by
    have ha := YM.UVNext.FreeStress.adjoint_derivative x v
    rw [eq] at ha
    exact ha.unique (hasDerivAt_const _ _)
  rw [central_zero hg comm,norm_zero] at hv
  exact zero_ne_one hv

/-- The interval of accessible displacements is uniform over the unit
color sphere, including for gauge groups with several components. -/
theorem uniform_orbit_interval (hg : G.Simple) :
    ∃ δ > 0, ∀ v : G.Color, ‖v‖ = 1 → ∀ r ∈ Set.Icc (0:ℝ) δ,
      ∃ a : G.El, dist (G.adjoint a v) v = r := by
  let U (δ : Set.Ioi (0:ℝ)) := {v : G.Color | ∃ x, δ.val < dist (G.adjoint (G.lieExp x) v) v}
  have ho (δ) : IsOpen (U δ) := by
    unfold U
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun x => isOpen_lt continuous_const
      ((G.adjoint (G.lieExp x)).continuous_of_finiteDimensional.dist continuous_id)
  have cover : Metric.sphere (0 : G.Color) 1 ⊆ ⋃ δ, U δ := by
    intro v hv
    rw [Metric.mem_sphere,dist_zero_right] at hv
    obtain ⟨x,hx⟩ := exists_moving_color hg v hv
    exact Set.mem_iUnion.mpr ⟨⟨_,half_pos hx⟩,x,half_lt_self hx⟩
  have hd : Directed (· ⊆ ·) U := by
    intro a b
    refine ⟨⟨min a.val b.val,show 0 < min a.val b.val from lt_min (Set.mem_Ioi.mp a.property) (Set.mem_Ioi.mp b.property)⟩,?_,?_⟩
    · rintro v ⟨x,hx⟩
      exact ⟨x,lt_of_le_of_lt (min_le_left _ _) hx⟩
    · rintro v ⟨x,hx⟩
      exact ⟨x,lt_of_le_of_lt (min_le_right _ _) hx⟩
  obtain ⟨δ,hδ⟩ := (isCompact_sphere (0 : G.Color) 1).elim_directed_cover U ho cover hd
  refine ⟨δ.val,δ.property,fun v hv r hr => ?_⟩
  obtain ⟨x,hx⟩ := hδ (show v ∈ Metric.sphere 0 1 by simpa using hv)
  let f (t : ℝ) := dist (G.adjoint (G.lieExp (t • x)) v) v
  have cf : Continuous f := ((colorAction_continuous G).comp
    ((G.lieExp_cont.comp (continuous_id.smul continuous_const)).prodMk continuous_const)).dist
      continuous_const
  have one : G.lieExp 0 = 1 := G.mat_injective (by simp)
  have f0 : f 0 = 0 := by simp [f,one]
  have f1 : δ.val < f 1 := by simpa only [f,one_smul] using hx
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
    (show r ∈ Set.Icc (f 0) (f 1) from ⟨f0.trans_le hr.1,hr.2.trans f1.le⟩)
  exact ⟨G.lieExp (t • x),ht⟩

section Packing
variable {K E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orbit_pack (act : K → E →ₗ[ℝ] E) (ν : Measure K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (mul : ∀ a b v, act (a*b) v = act a (act b v))
    (iso : ∀ a v, ‖act a v‖ = ‖v‖)
    (v : E) (hc : Continuous (fun a => act a v)) {δ : ℝ} (_hδ : 0 < δ)
    (move : ∀ r ∈ Set.Icc (0 : ℝ) δ, ∃ a, dist (act a v) v = r)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) (fit : 2*ε*N ≤ δ) :
    (N : ℝ) * (ν {a | dist (act a v) v < ε}).toReal ≤ 1 := by
  classical
  let S := {a | dist (act a v) v < ε}
  have hm : MeasurableSet S := (isOpen_lt (hc.dist continuous_const) continuous_const).measurableSet
  have choose (i : Fin N) : ∃ a, dist (act a v) v = 2*ε*i.val := by
    apply move
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
      (by positivity : 0 ≤ 2*ε)).trans fit⟩
  choose a ha using choose
  let B (i : Fin N) := (fun u => (a i)⁻¹ * u) ⁻¹' S
  have hB (i : Fin N) : MeasurableSet (B i) := hm.preimage (measurable_const_mul _)
  have distB (i : Fin N) (u : K) (hu : u ∈ B i) : dist (act u v) (act (a i) v) < ε := by
    change dist (act ((a i)⁻¹ * u) v) v < ε at hu
    rw [dist_eq_norm,← iso (a i),map_sub,← mul,mul_inv_cancel_left] at hu
    rwa [dist_eq_norm]
  have sep : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) B := by
    intro i _ j _ h
    refine Set.disjoint_left.mpr fun u hui huj => ?_
    have d := (dist_triangle_left (act (a i) v) (act (a j) v) (act u v)).trans_lt
      (add_lt_add (distB i u hui) (distB j u huj))
    have b := (abs_dist_sub_le (act (a i) v) (act (a j) v) v).trans_lt d
    rw [ha,ha,abs_lt] at b
    rcases lt_or_gt_of_ne h with lt|lt
    · have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast lt
      nlinarith
    · have h₁ : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast lt
      nlinarith
  have eq (i) : ν (B i) = ν S := measure_preimage_mul ν _ _
  have bound : ν (⋃ i ∈ (Finset.univ : Finset (Fin N)), B i) ≤ 1 := prob_le_one
  rw [measure_biUnion_finset sep (fun i _ => hB i)] at bound
  simp_rw [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have b := ENNReal.toReal_mono ENNReal.one_ne_top bound
  rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at b

theorem uniform_packing (act : K → E →ₗ[ℝ] E)
    (mul : ∀ a b v, act (a*b) v = act a (act b v))
    (iso : ∀ a v, ‖act a v‖ = ‖v‖)
    (hc : Continuous (fun p : K × E => act p.1 p.2))
    (move : ∃ δ > 0, ∀ v : E, ‖v‖ = 1 → ∀ r ∈ Set.Icc (0:ℝ) δ,
      ∃ a : K, dist (act a v) v = r) :
    ∃ δ > 0, ∀ (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant],
      ∀ (v : E), ‖v‖ = 1 → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 2*ε*N ≤ δ →
        (N : ℝ) * (ν {a | dist (act a v) v < ε}).toReal ≤ 1 := by
  obtain ⟨δ,hδ,hmove⟩ := move
  exact ⟨δ,hδ,fun ν _ _ v hv _ hε N hN => orbit_pack act ν mul iso v
    (hc.comp (continuous_id.prodMk continuous_const)) hδ (hmove v hv) hε N hN⟩

end Packing

set_option maxHeartbeats 850000 in
theorem haar_color_packing (hg : G.Simple) :
    ∃ δ > 0, ∀ (ν : Measure G.El) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant],
      ∀ (v : G.Color), ‖v‖ = 1 → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 2*ε*N ≤ δ →
        (N : ℝ) * (ν {a | dist (G.adjoint a v) v < ε}).toReal ≤ 1 := by
  exact uniform_packing G.adjoint G.adjoint_mul (fun a v => G.norm_adjoint a v)
    (colorAction_continuous G) (uniform_orbit_interval hg)

/-- Linear Haar bound, uniform in the unit vector. -/
theorem haar_color_small_ball (hg : G.Simple) :
    ∃ C > 0, ∀ (ν : Measure G.El) [IsProbabilityMeasure ν] [ν.IsHaarMeasure],
      ∀ (v : G.Color), ‖v‖ = 1 → ∀ ε > 0,
        (ν {a | dist (G.adjoint a v) v < ε}).toReal ≤ C * ε := by
  obtain ⟨δ,hδ,h⟩ := haar_color_packing hg
  refine ⟨4/δ,by positivity,fun ν _ _ v hv ε hε => ?_⟩
  let p := (ν {a | dist (G.adjoint a v) v < ε}).toReal
  let n := ⌊δ/(2*ε)⌋₊
  have hn : 2 * ε * (n:ℝ) ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0 ≤ δ/(2*ε)))
  have h1 : δ < ((n:ℝ)+1)*(2*ε) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (δ/(2*ε)))
  have h2 : (n:ℝ)*p ≤ 1 := h ν v hv ε hε n hn
  have hp : p ≤ 1 := by
    have e := ENNReal.toReal_mono ENNReal.one_ne_top
      (show ν {a | dist (G.adjoint a v) v < ε} ≤ 1 from prob_le_one)
    simpa only [ENNReal.toReal_one,p] using e
  change p ≤ 4/δ * ε
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  calc
    _ ≤ p * (((n:ℝ)+1)*(2*ε)) := mul_le_mul_of_nonneg_left h1.le ENNReal.toReal_nonneg
    _ = ((n:ℝ)*p+p)*(2*ε) := by ring
    _ ≤ 2*(2*ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.haar_color_small_ball

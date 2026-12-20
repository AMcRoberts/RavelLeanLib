import Foundations.PlanarDiskConstruction.DiskUnionSeparation

/-!
# The Jordan curve theorem

For a continuous injective `h : S¹ → ℝ²` with image `J`, the complement `ℝ² ∖ J` is the
disjoint union of two open path-connected sets, and `J` is the frontier of each.

* Separation (exactly two path components) is `planarJordanCurveComplementReducedH0RankOne`
  read through the augmentation bridge.
* The common frontier uses that the complement of an arc is path-connected
  (`embeddedCellComplementAcyclic 1`, moved from `Ω = S²` to the plane by deleting the pole),
  together with the punctured circle chart: a path joining the two components while avoiding
  the arc `J ∖ (small arc around h t)` must cross `J` near `h t`.
-/

namespace Foundations.PlanarDiskConstruction.JordanCurve
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.ReducedHomologyComponents
open Foundations.Homology.SphereHomology
open Foundations.PlanarDiskConstruction.SchoenfliesDiskGluing
open Sources.DiskUnionSeparation
open NormSphereTransport
open Set Topology Filter OnePoint

/-- Removing a point `p` from a preconnected set `W` keeps it preconnected, provided `p` has an
open neighbourhood `N ⊆ W` whose puncture `N ∖ {p}` is preconnected. -/
theorem isPreconnected_diff_point {X : Type*} [TopologicalSpace X] [T1Space X] {W N : Set X} {p : X}
    (hW : IsPreconnected W) (hpW : p ∈ W) (hN : IsOpen N) (hpN : p ∈ N)
    (hNp : IsPreconnected (N \ {p})) (hNW : N ⊆ W) : IsPreconnected (W \ {p}) := by
  rw [isPreconnected_iff_subset_of_disjoint] at hW hNp ⊢
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → W \ {p} ⊆ u ∪ v →
      (W \ {p}) ∩ (u ∩ v) = ∅ → N \ {p} ⊆ u → W \ {p} ⊆ u := by
    intro u v hu hv hcov hdis hNu
    have hbad : ∀ x, x ∈ W → x ∉ ({p} : Set X) → x ∈ u → x ∈ v → False := by
      intro x hxW hxp hxu hxv
      have hx : x ∈ (W \ {p}) ∩ (u ∩ v) := ⟨⟨hxW, hxp⟩, hxu, hxv⟩
      rw [hdis] at hx
      exact hx
    rcases hW (u ∪ N) (v ∩ {p}ᶜ) (hu.union hN) (hv.inter isOpen_compl_singleton)
        (fun x hx => by
          by_cases hxp : x = p
          · exact Or.inl (Or.inr (hxp ▸ hpN))
          · rcases hcov ⟨hx, hxp⟩ with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hxp⟩)
        (by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hxW, hxuN, hxv, hxp⟩
          rcases hxuN with hxu | hxN
          · exact hbad x hxW hxp hxu hxv
          · exact hbad x hxW hxp (hNu ⟨hxN, hxp⟩) hxv) with h | h
    · intro x hx
      rcases h hx.1 with hxu | hxN
      · exact hxu
      · exact hNu ⟨hxN, hx.2⟩
    · exact absurd rfl (h hpW).2
  intro u v hu hv hcov hdis
  have hNcov : N \ {p} ⊆ u ∪ v := fun x hx => hcov ⟨hNW hx.1, hx.2⟩
  have hNdis : (N \ {p}) ∩ (u ∩ v) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxN, hxu, hxv⟩
    have hx : x ∈ (W \ {p}) ∩ (u ∩ v) := ⟨⟨hNW hxN.1, hxN.2⟩, hxu, hxv⟩
    rw [hdis] at hx
    exact hx
  rcases hNp u v hu hv hNcov hNdis with h | h
  · exact Or.inl (key u v hu hv hcov hdis h)
  · refine Or.inr (key v u hv hu (by rw [union_comm]; exact hcov) ?_ h)
    rw [inter_comm v u]
    exact hdis

/-- The plane embeds in `Ω = S²` away from the north pole. -/
noncomputable def toSphere (z : ℝ × ℝ) : Ω :=
  ((sphereMinusPointHomeo 2 (northPole 2)).symm (planeCoordinates.symm z) : Ω)

theorem toSphere_continuous : Continuous toSphere :=
  continuous_subtype_val.comp
    ((sphereMinusPointHomeo 2 (northPole 2)).symm.continuous.comp
      planeCoordinates.symm.continuous)

theorem toSphere_injective : Function.Injective toSphere := fun _ _ hzw =>
  planeCoordinates.symm.injective
    ((sphereMinusPointHomeo 2 (northPole 2)).symm.injective (Subtype.ext hzw))

theorem toSphere_ne_pole (z : ℝ × ℝ) : toSphere z ≠ northPole 2 :=
  ((sphereMinusPointHomeo 2 (northPole 2)).symm (planeCoordinates.symm z)).property

/-- Every point of `Ω` other than the pole comes from the plane. -/
theorem exists_toSphere {x : Ω} (hx : x ≠ northPole 2) : ∃ z, toSphere z = x :=
  ⟨planeCoordinates (sphereMinusPointHomeo 2 (northPole 2) ⟨x, hx⟩), by
    simp only [toSphere, ContinuousLinearEquiv.symm_apply_apply, Homeomorph.symm_apply_apply]⟩

/-- **The complement of an arc in the plane is path-connected.** -/
theorem arc_compl_isPathConnected (a : unitInterval → ℝ × ℝ) (ha : Continuous a)
    (hai : Function.Injective a) : IsPathConnected (range a)ᶜ := by
  classical
  set infty : Ω := northPole 2
  let g : Cell 1 :=
    { toFun := fun c => toSphere (a (c 0))
      cont := toSphere_continuous.comp (ha.comp (continuous_apply 0))
      inj := fun c d hcd => by
        have h0 : c 0 = d 0 := hai (toSphere_injective hcd)
        funext i
        rwa [Subsingleton.elim i 0] }
  set K : Set Ω := range g.toFun with hKdef
  have hmemK : ∀ z, toSphere z ∈ K ↔ z ∈ range a := by
    intro z
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c 0, toSphere_injective hc⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun _ => u, rfl⟩
  have hKc : IsCompact K := isCompact_range g.cont
  have hiK : infty ∉ K := by
    rintro ⟨c, hc⟩
    exact toSphere_ne_pole _ hc
  have hWconn : IsConnected Kᶜ :=
    isConnected_of_isAcyclic ⟨infty, hiK⟩ (embeddedCellComplementAcyclic 1 g)
  have hne : (range a)ᶜ.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    exact noncompact_univ (ℝ × ℝ) (hempty ▸ isCompact_range ha)
  obtain ⟨z₀, hz₀⟩ := hne
  have hqK : toSphere z₀ ∉ K := fun h => hz₀ ((hmemK z₀).mp h)
  obtain ⟨N, hNo, hNv, hNK, hNpunc, -⟩ :=
    sphere_exists_punctured_pathConnected_nbhd_avoiding infty (toSphere z₀)
      (toSphere_ne_pole z₀).symm K hKc hiK hqK
  have hNsub : N ⊆ Kᶜ := fun x hx hxK => by
    have hmem : x ∈ N ∩ K := ⟨hx, hxK⟩
    rw [hNK] at hmem
    exact hmem
  have hpre : IsPreconnected (Kᶜ \ {infty}) :=
    isPreconnected_diff_point hWconn.isPreconnected hiK hNo hNv
      hNpunc.isConnected.isPreconnected hNsub
  have hopen : IsOpen (Kᶜ \ {infty}) := hKc.isClosed.isOpen_compl.sdiff isClosed_singleton
  have : LocallyPathConnectedSpace Ω := sphere_locallyPathConnected
  have hpc : IsPathConnected (Kᶜ \ {infty}) :=
    hopen.isConnected_iff_isPathConnected.mp
      ⟨⟨toSphere z₀, hqK, toSphere_ne_pole z₀⟩, hpre⟩
  -- read the path-connected set back in the plane through the inverse chart
  set e := sphereMinusPointHomeo 2 infty
  set ψ : ↥(({infty}ᶜ : Set Ω)) → ℝ × ℝ := fun y => planeCoordinates (e y)
  have hψ : Continuous ψ := planeCoordinates.continuous.comp e.continuous
  have hS : IsPathConnected (((↑) : ↥(({infty}ᶜ : Set Ω)) → Ω) ⁻¹' (Kᶜ \ {infty})) :=
    hpc.preimage_coe (fun x hx => hx.2)
  have himg : ψ '' (((↑) : ↥(({infty}ᶜ : Set Ω)) → Ω) ⁻¹' (Kᶜ \ {infty})) = (range a)ᶜ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩ hz
      have hyz : toSphere (ψ y) = y.val := by
        show (((sphereMinusPointHomeo 2 infty).symm
          (planeCoordinates.symm (planeCoordinates (e y)))) : Ω) = y.val
        rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hy.1 (hyz ▸ (hmemK (ψ y)).mpr hz)
    · intro hz
      refine ⟨⟨toSphere z, toSphere_ne_pole z⟩,
        ⟨fun h => hz ((hmemK z).mp h), toSphere_ne_pole z⟩, ?_⟩
      have hsub : (⟨toSphere z, toSphere_ne_pole z⟩ : ↥(({infty}ᶜ : Set Ω))) =
          e.symm (planeCoordinates.symm z) := rfl
      simp only [ψ, hsub, Homeomorph.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [← himg]
  exact hS.image hψ

/-- Around any point `t` of the circle, the rest of the circle outside a prescribed
neighbourhood of `t` lies on an embedded arc of `J`. -/
theorem exists_arc_avoiding (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h)
    (t : ↥(Sph 1)) {N : Set ↥(Sph 1)} (hN : N ∈ 𝓝 t) :
    ∃ a : unitInterval → ℝ × ℝ, Continuous a ∧ Function.Injective a ∧
      range a ⊆ range h ∧ ∀ σ, h σ ∉ range a → σ ∈ N := by
  set c := ExplicitCircleChart.chart t
  have htend : Tendsto (fun s : ℝ => c.symm (s : OnePoint ℝ)) (cocompact ℝ) (𝓝 t) := by
    have h1 : Tendsto (fun s : ℝ => (s : OnePoint ℝ)) (cocompact ℝ) (𝓝 (∞ : OnePoint ℝ)) := by
      have := OnePoint.tendsto_coe_infty (X := ℝ)
      rwa [coclosedCompact_eq_cocompact] at this
    have h2 := (c.symm.continuous.tendsto ∞).comp h1
    rwa [ExplicitCircleChart.chart_infty] at h2
  obtain ⟨K, hK, hKN⟩ := mem_cocompact.mp (htend hN)
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set param : unitInterval → ℝ := fun u => -R + 2 * R * (u : ℝ) with hparam
  refine ⟨fun u => h (c.symm (param u)), ?_, ?_, ?_, ?_⟩
  · exact h.continuous.comp (c.symm.continuous.comp (OnePoint.continuous_coe.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))))
  · intro u v huv
    have h1 := OnePoint.coe_injective (c.symm.injective (hinj huv))
    have h2 : (2 * R) * (u : ℝ) = (2 * R) * v := by
      simp only [hparam] at h1
      linarith
    exact Subtype.ext (mul_left_cancel₀ (by positivity) h2)
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  · intro σ hσ
    have hσ' : c.symm (c σ) = σ := c.symm_apply_apply σ
    induction hx : c σ using OnePoint.rec with
    | infty =>
      rw [hx, ExplicitCircleChart.chart_infty] at hσ'
      rw [← hσ']
      exact mem_of_mem_nhds hN
    | coe s =>
      rw [hx] at hσ'
      have hs : R < |s| := by
        by_contra hle
        push Not at hle
        obtain ⟨hl, hr⟩ := abs_le.mp hle
        apply hσ
        refine ⟨⟨(s + R) / (2 * R), ?_, ?_⟩, ?_⟩
        · exact div_nonneg (by linarith) (by positivity)
        · rw [div_le_one (by positivity)]
          linarith
        · show h (c.symm ((-R + 2 * R * ((s + R) / (2 * R)) : ℝ) : OnePoint ℝ)) = h σ
          rw [← hσ']
          congr 3
          field_simp
          ring
      have hsK : s ∉ K := fun hsK => by
        have hb := hR0 hsK
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
        linarith [le_max_left R0 1]
      have hmem := hKN hsK
      rw [← hσ']
      exact hmem

/-- **Each complementary component of a Jordan curve has the whole curve as frontier.** -/
theorem frontier_eq_curve (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h)
    {U V : Set (ℝ × ℝ)} (hUo : IsOpen U) (hVo : IsOpen V) (hd : Disjoint U V)
    (hc : U ∪ V = (range h)ᶜ) (hUn : U.Nonempty) (hVn : V.Nonempty) :
    frontier U = range h := by
  rw [hUo.frontier_eq]
  apply Subset.antisymm
  · rintro y ⟨hcl, hnot⟩
    by_contra hyJ
    have hy : y ∈ U ∪ V := hc ▸ hyJ
    rcases hy with hu | hv
    · exact hnot hu
    · obtain ⟨w, hwV, hwU⟩ := mem_closure_iff_nhds.mp hcl V (hVo.mem_nhds hv)
      exact disjoint_left.mp hd hwU hwV
  · rintro _ ⟨t, rfl⟩
    refine ⟨?_, fun hu => ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      by_contra hno
      push Not at hno
      have hN : h ⁻¹' Metric.ball (h t) ε ∈ 𝓝 t :=
        (Metric.isOpen_ball.preimage h.continuous).mem_nhds (Metric.mem_ball_self hε)
      obtain ⟨a, ha, hai, haJ, haN⟩ := exists_arc_avoiding h hinj t hN
      obtain ⟨p, hp⟩ := hUn
      obtain ⟨q, hq⟩ := hVn
      have hJc : ∀ x, x ∈ U ∪ V → x ∉ range a := fun x hx hxa => by
        rw [hc] at hx
        exact hx (haJ hxa)
      obtain ⟨γ, hγ⟩ := (arc_compl_isPathConnected a ha hai).joinedIn p
        (hJc p (Or.inl hp)) q (hJc q (Or.inr hq))
      have hconn : IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
      rw [isPreconnected_iff_subset_of_disjoint] at hconn
      rcases hconn (γ ⁻¹' U) (γ ⁻¹' (V ∪ Metric.ball (h t) ε))
          (hUo.preimage γ.continuous) ((hVo.union Metric.isOpen_ball).preimage γ.continuous)
          (fun s _ => by
            by_cases hsJ : γ s ∈ range h
            · obtain ⟨σ, hσ⟩ := hsJ
              have hσa : h σ ∉ range a := hσ ▸ hγ s
              exact Or.inr (Or.inr (hσ ▸ haN σ hσa))
            · have hs : γ s ∈ U ∪ V := hc ▸ hsJ
              rcases hs with hs | hs
              · exact Or.inl hs
              · exact Or.inr (Or.inl hs))
          (by
            ext s
            simp only [mem_inter_iff, mem_preimage, mem_univ, true_and,
              mem_empty_iff_false, iff_false, not_and]
            intro hsU hsVB
            rcases hsVB with hsV | hsB
            · exact disjoint_left.mp hd hsU hsV
            · have := hno (γ s) hsU
              rw [Metric.mem_ball, dist_comm] at hsB
              linarith) with h0 | h1
      · have : γ 1 ∈ U := h0 (mem_univ 1)
        rw [γ.target] at this
        exact disjoint_left.mp hd this hq
      · have : γ 0 ∈ V ∪ Metric.ball (h t) ε := h1 (mem_univ 0)
        rw [γ.source] at this
        rcases this with hpV | hpB
        · exact disjoint_left.mp hd hp hpV
        · have := hno p hp
          rw [Metric.mem_ball, dist_comm] at hpB
          linarith
    · have : h t ∈ U ∪ V := Or.inl hu
      rw [hc] at this
      exact this ⟨t, rfl⟩

/-- **Jordan curve theorem.** The complement of a Jordan curve `J ⊂ ℝ²` is the disjoint union of
two open path-connected sets, and `J` is the frontier of each of them. -/
theorem jordan_curve (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      Disjoint U V ∧ U ∪ V = (range h)ᶜ ∧ frontier U = range h ∧ frontier V = range h := by
  classical
  have hJc : IsOpen (range h)ᶜ := (isCompact_range h.continuous).isClosed.isOpen_compl
  set Y := ↥((range h)ᶜ)
  have : LocallyPathConnectedSpace Y := hJc.locallyPathConnectedSpace
  obtain ⟨A, B, hAB, hall⟩ : HasExactlyTwoZerothHomotopyClasses Y :=
    exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z
      (planarJordanCurveComplementReducedH0RankOne h hinj)
  obtain ⟨y₀, rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨y₁, rfl⟩ := ZerothHomotopy.mk_surjective B
  have hmk : ∀ y y' : Y, ZerothHomotopy.mk y = ZerothHomotopy.mk y' ↔ Joined y y' :=
    fun y y' => ⟨fun e => Quotient.exact e, fun j => Quotient.sound j⟩
  set U : Set (ℝ × ℝ) := (↑) '' pathComponent y₀
  set V : Set (ℝ × ℝ) := (↑) '' pathComponent y₁
  have hUo : IsOpen U := hJc.isOpenMap_subtype_val _ (IsOpen.pathComponent y₀)
  have hVo : IsOpen V := hJc.isOpenMap_subtype_val _ (IsOpen.pathComponent y₁)
  have hd : Disjoint U V := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
    rw [Subtype.ext hyy'] at hy'
    exact hAB ((hmk y₀ y₁).mpr ((mem_pathComponent_iff.mp hy).trans
      (mem_pathComponent_iff.mp hy').symm))
  have hc : U ∪ V = (range h)ᶜ := by
    apply Subset.antisymm
    · rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact y.property
    · intro z hz
      rcases hall (ZerothHomotopy.mk ⟨z, hz⟩) with e | e
      · exact Or.inl ⟨⟨z, hz⟩, mem_pathComponent_iff.mpr ((hmk _ _).mp e).symm, rfl⟩
      · exact Or.inr ⟨⟨z, hz⟩, mem_pathComponent_iff.mpr ((hmk _ _).mp e).symm, rfl⟩
  have hUn : U.Nonempty := ⟨y₀, y₀, mem_pathComponent_self y₀, rfl⟩
  have hVn : V.Nonempty := ⟨y₁, y₁, mem_pathComponent_self y₁, rfl⟩
  refine ⟨U, V, hUo, hVo, isPathConnected_pathComponent.image continuous_subtype_val,
    isPathConnected_pathComponent.image continuous_subtype_val, hd, hc,
    frontier_eq_curve h hinj hUo hVo hd hc hUn hVn,
    frontier_eq_curve h hinj hVo hUo hd.symm (by rw [union_comm]; exact hc) hVn hUn⟩

/-- The exterior `{w | R < ‖w‖}` of a ball in a real normed space of rank `> 1` is
path-connected. -/
theorem isPathConnected_norm_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) : IsPathConnected {w : E | R < ‖w‖} := by
  have hc := isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : E)
  set f : E → E := fun z => ((R + ‖z‖) / ‖z‖) • z
  have hf : ContinuousOn f ({0}ᶜ : Set E) := by
    refine ContinuousOn.smul ?_ continuousOn_id
    exact (continuous_const.add continuous_norm).continuousOn.div continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr hz)
  have himg : f '' ({0}ᶜ : Set E) = {w : E | R < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      show R < ‖((R + ‖z‖) / ‖z‖) • z‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hz0.ne']
      linarith
    · intro hw
      have hw' : R < ‖w‖ := hw
      have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hR hw'
      have hd : 0 < ‖w‖ - R := sub_pos.mpr hw'
      refine ⟨((‖w‖ - R) / ‖w‖) • w, ?_, ?_⟩
      · intro h0
        rw [mem_singleton_iff, smul_eq_zero] at h0
        rcases h0 with h0 | h0
        · exact (div_pos hd hw0).ne' h0
        · exact hw0.ne' (by rw [h0, norm_zero])
      · have hn : ‖((‖w‖ - R) / ‖w‖) • w‖ = ‖w‖ - R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hd hw0),
            div_mul_cancel₀ _ hw0.ne']
        show ((R + ‖((‖w‖ - R) / ‖w‖) • w‖) / ‖((‖w‖ - R) / ‖w‖) • w‖) •
          (((‖w‖ - R) / ‖w‖) • w) = w
        rw [hn, smul_smul]
        have : (R + (‖w‖ - R)) / (‖w‖ - R) * ((‖w‖ - R) / ‖w‖) = 1 := by
          field_simp
          ring
        rw [this, one_smul]
  rw [← himg]
  exact hc.image' hf

theorem one_lt_rank_plane : 1 < Module.rank ℝ (ℝ × ℝ) := by
  rw [rank_prod', Module.rank_self, one_add_one_eq_two]
  exact Cardinal.one_lt_two

/-- **Jordan curve theorem, with the inside and the outside.** The complement of a Jordan curve
is the disjoint union of a bounded and an unbounded open path-connected set, each having the
curve as its frontier. -/
theorem jordan_curve_bounded (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      Disjoint U V ∧ U ∪ V = (range h)ᶜ ∧ frontier U = range h ∧ frontier V = range h ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hd, hc, hUf, hVf⟩ := jordan_curve h hinj
  obtain ⟨R0, hR0⟩ := (isCompact_range h.continuous).isBounded.subset_closedBall 0
  set R : ℝ := max R0 0
  have hR : 0 ≤ R := le_max_right _ _
  set B : Set (ℝ × ℝ) := {w | R < ‖w‖}
  have hBJ : B ⊆ U ∪ V := by
    intro w hw
    rw [hc]
    intro hwJ
    have hb := hR0 hwJ
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hw' : R < ‖w‖ := hw
    linarith [le_max_left R0 0]
  have hBunb : ¬ Bornology.IsBounded B := by
    intro hb
    obtain ⟨S, hS⟩ := hb.subset_closedBall 0
    set r : ℝ := max R S + 1
    have hmem : ((r, 0) : ℝ × ℝ) ∈ B := by
      show R < ‖((r, 0) : ℝ × ℝ)‖
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < r)]
      simp only [r, max_eq_left (by positivity : (0 : ℝ) ≤ max R S + 1)]
      linarith [le_max_left R S]
    have hb := hS hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < r)] at hb
    simp only [r, max_eq_left (by positivity : (0 : ℝ) ≤ max R S + 1)] at hb
    linarith [le_max_right R S]
  have hbdd : ∀ {W : Set (ℝ × ℝ)}, Disjoint W B → Bornology.IsBounded W := by
    intro W hW
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    exact disjoint_left.mp hW hw (lt_of_not_ge hlt)
  rcases (isPathConnected_norm_gt one_lt_rank_plane hR).isConnected.isPreconnected.subset_or_subset
      hUo hVo hd hBJ with hBU | hBV
  · refine ⟨V, U, hVo, hUo, hVc, hUc, hd.symm, by rw [union_comm]; exact hc, hVf, hUf,
      hbdd (hd.symm.mono_right hBU), fun hU => hBunb (hU.subset hBU)⟩
  · exact ⟨U, V, hUo, hVo, hUc, hVc, hd, hc, hUf, hVf,
      hbdd (hd.mono_right hBV), fun hV => hBunb (hV.subset hBV)⟩

open Sources.SiegelDiskData in
/-- The separation data of a Jordan curve: its bounded inside and unbounded outside. -/
noncomputable def jordanSeparationData (h : C(↥(Sph 1), ℝ × ℝ))
    (hinj : Function.Injective h) : JordanSeparationData (range h) :=
  have hJ := jordan_curve_bounded h hinj
  have s := hJ.choose_spec.choose_spec
  { boundedRegion := hJ.choose
    unboundedRegion := hJ.choose_spec.choose
    bounded_connected := s.2.2.1.isConnected
    unbounded_connected := s.2.2.2.1.isConnected
    bounded_nonempty := s.2.2.1.nonempty
    unbounded_nonempty := s.2.2.2.1.nonempty
    disjoint := s.2.2.2.2.1
    complement_cover := s.2.2.2.2.2.1
    common_boundary := ⟨s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1⟩
    bounded_open := s.1
    unbounded_open := s.2.1
    bounded_isBounded := s.2.2.2.2.2.2.2.2.1
    unbounded_not_bounded := s.2.2.2.2.2.2.2.2.2 }

open Sources.SiegelDiskData in
/-- A Jordan curve given as a homeomorphic image of the square circle, read on the round one. -/
noncomputable def _root_.Sources.SiegelDiskData.JordanCurveInput.curve (J : JordanCurveInput) : C(↥(Sph 1), ℝ × ℝ) :=
  ⟨fun t => (J.parametrization (circleSquare t)).val,
    continuous_subtype_val.comp (J.parametrization.continuous.comp circleSquare.continuous)⟩

open Sources.SiegelDiskData in
theorem _root_.Sources.SiegelDiskData.JordanCurveInput.curve_injective (J : JordanCurveInput) :
    Function.Injective J.curve := fun _ _ hst =>
  circleSquare.injective (J.parametrization.injective (Subtype.ext hst))

open Sources.SiegelDiskData in
theorem _root_.Sources.SiegelDiskData.JordanCurveInput.range_curve (J : JordanCurveInput) : range J.curve = J.carrier := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (J.parametrization (circleSquare t)).property
  · intro hx
    obtain ⟨u, hu⟩ := J.parametrization.surjective ⟨x, hx⟩
    exact ⟨circleSquare.symm u, by
      show (J.parametrization (circleSquare (circleSquare.symm u))).val = x
      rw [Homeomorph.apply_symm_apply, hu]⟩

open Sources.SiegelDiskData in
/-- Every `JordanCurveInput` has its separation data. -/
noncomputable def _root_.Sources.SiegelDiskData.JordanCurveInput.separation (J : JordanCurveInput) :
    JordanSeparationData J.carrier :=
  J.range_curve ▸ jordanSeparationData J.curve J.curve_injective

/-- The two complementary regions of a Jordan curve share the curve as common frontier. -/
theorem jordan_common_boundary (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h) :
    JordanCommonBoundary (range h) := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hd, hc, hUf, hVf⟩ := jordan_curve h hinj
  exact ⟨U, V, hUo, hVo, hUc.isConnected, hVc.isConnected, hd, hc, hUf, hVf⟩

open Sources.SiegelDiskData in
/-- A Jordan curve has rank-one reduced `H₀` complement. -/
theorem _root_.Sources.SiegelDiskData.JordanCurveInput.reduced_h0 (J : JordanCurveInput) :
    Nonempty (reducedZero (planarComplement J.carrier) ≃ₗ[ℤ] ℤ) :=
  J.range_curve ▸ planarJordanCurveComplementReducedH0RankOne J.curve J.curve_injective

open Sources.SiegelDiskData in
/-- The Alexander-duality input of a Jordan curve is available for every Jordan curve. -/
theorem _root_.Sources.SiegelDiskData.JordanCurveInput.dualityInput (J : JordanCurveInput) :
    JordanCurveAlexanderDualityInput J :=
  ⟨J.reduced_h0⟩

/-- A space with exactly two path classes has `H₀ ≅ ℤ × ℤ`. -/
theorem homology_zero_equiv_prod_of_two {Y : Type} [TopologicalSpace Y]
    (h2 : HasExactlyTwoZerothHomotopyClasses Y) : Nonempty (Homology 0 Y ≃ₗ[ℤ] (ℤ × ℤ)) := by
  classical
  obtain ⟨a, b, hab, hall⟩ := h2
  let e : ZerothHomotopy Y ≃ Fin 2 :=
    { toFun := fun c => if c = a then 0 else 1
      invFun := fun i => if i = 0 then a else b
      left_inv := fun c => by
        rcases hall c with rfl | rfl
        · simp
        · simp [Ne.symm hab]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [Ne.symm hab] }
  exact ⟨H0EquivPi0.trans ((Finsupp.domLCongr e).trans
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).trans (LinearEquiv.piFinTwo ℤ fun _ => ℤ)))⟩

/-- The planar homology input of a Jordan curve: nonempty complement with `H₀ ≅ ℤ × ℤ`. -/
theorem planarComplementHomologyInput (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h) :
    Nonempty (PlanarComplementHomologyInput (range h)) := by
  have h2 := exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z
    (planarJordanCurveComplementReducedH0RankOne h hinj)
  obtain ⟨A, -, -, -⟩ := id h2
  obtain ⟨y, -⟩ := ZerothHomotopy.mk_surjective A
  exact ⟨⟨⟨y.val, y.property⟩, homology_zero_equiv_prod_of_two h2⟩⟩

end Foundations.PlanarDiskConstruction.JordanCurve

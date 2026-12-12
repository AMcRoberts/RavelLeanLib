import Foundations.Substitutions.WilsonTick.FieldContinuumWindowMatch
import Foundations.Substitutions.WilsonTick.FieldContinuumContactPaths
import Foundations.Substitutions.WilsonTick.BridgeCellCover

/-! Spatially separate Wilson matches may run at the same time.
The exact exclusion is shared action plaquettes, including the
temporal plaquettes on a collar. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient Doeblin
open scoped BigOperators Quaternion ENNReal

noncomputable section

variable {a : Axis} {n : Side}

def circleLinkRotation (R : WilsonLeafHistory a n) (e : Edge (Site n)) : SUtwo.El :=
  if h : e.2 = a then 1 else R (e.1 a) (drop a e.1,⟨e.2,h⟩)

theorem chain_circle_rotation (R : WilsonLeafHistory a n) (F : Circle SUtwo a n)
    (e : Edge (Site n)) :
    chain a (circleRotate R F) e = circleLinkRotation R e * chain a F e := by
  by_cases h : e.2 = a <;> simp [chain,circleLinkRotation,circleRotate,bridgeRotateLeaf,h]

/-- All edits outside this fixed set of physical links are identity. -/
def circleRotationSupportedOn (r : WilsonThreadHistory a n → WilsonLeafHistory a n)
    (B : Finset (Edge (Site n))) : Prop :=
  ∀ U e, e ∉ B → circleLinkRotation (r U) e = 1

private theorem rotation_support_inv
    {r : WilsonThreadHistory a n → WilsonLeafHistory a n} {B : Finset (Edge (Site n))}
    (h : circleRotationSupportedOn r B) : circleRotationSupportedOn (fun U => (r U)⁻¹) B := by
  intro U e he
  have e0 := h U e he
  by_cases t : e.2 = a
  · simp [circleLinkRotation,t]
  · simp only [circleLinkRotation,dif_neg t] at e0 ⊢
    simp only [Pi.inv_apply,e0,inv_one]

private theorem rotation_support_mul
    {r s : WilsonThreadHistory a n → WilsonLeafHistory a n} {B : Finset (Edge (Site n))}
    (hr : circleRotationSupportedOn r B) (hs : circleRotationSupportedOn s B) :
    circleRotationSupportedOn (fun U => r U * s U) B := by
  intro U e he
  have h₁ := hr U e he
  have h₂ := hs U e he
  by_cases t : e.2 = a
  · simp [circleLinkRotation,t]
  · simp only [circleLinkRotation,dif_neg t] at h₁ h₂ ⊢
    simp only [Pi.mul_apply,h₁,h₂,mul_one]

theorem mem_patch_faces_iff (B : Finset (Edge (Site n))) (p : Face (Per n)) :
    p ∈ patchFaces B ↔ ∃ e ∈ B, e ∈ plaquetteSupport p := by
  unfold patchFaces
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨e,he,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩⟩
  · rintro ⟨e,he,hp⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hp
    exact ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩⟩

/-- The relative action of a rotation is unchanged by a second edit
that shares no Wilson plaquette with it. -/
theorem circle_rotation_cost_remote_of_plaquettes
    (r s : WilsonThreadHistory a n → WilsonLeafHistory a n)
    {B C : Finset (Edge (Site n))}
    (hr : circleRotationSupportedOn r B) (hs : circleRotationSupportedOn s C)
    (apart : Disjoint (patchFaces B) (patchFaces C))
    (F : Circle SUtwo a n) :
    energy (chain a (circleRotateByThread r (circleRotateByThread s F))) -
        energy (chain a (circleRotateByThread s F)) =
      energy (chain a (circleRotateByThread r F)) - energy (chain a F) := by
  let U := fun t => (F t).2
  let T := circleRotateByThread r
  let S := circleRotateByThread s
  have rLink (K : Circle SUtwo a n) (e) :
      chain a (T K) e = circleLinkRotation (r fun t => (K t).2) e * chain a K e :=
    chain_circle_rotation _ _ _
  have sLink (e) : chain a (S F) e = circleLinkRotation (s U) e * chain a F e :=
    chain_circle_rotation _ _ _
  have sharedThreads : (fun t => (S F t).2) = U := rfl
  unfold energy
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hit : p ∈ patchFaces B
  · have off : p ∉ patchFaces C := fun h => Finset.disjoint_left.mp apart hit h
    have same (e) (he : e ∈ plaquetteSupport p) : chain a (S F) e = chain a F e := by
      have ne : e ∉ C := fun ec => off ((mem_patch_faces_iff C p).mpr ⟨e,ec,he⟩)
      rw [sLink,hs U e ne,one_mul]
    have rotated : faceValue (chain a (T (S F))) p = faceValue (chain a (T F)) p := by
      apply faceValue_of_agree
      intro e he
      rw [rLink,rLink,sharedThreads,same e he]
    rw [rotated,faceValue_of_agree p same]
  · have outside (e) (he : e ∈ plaquetteSupport p) : e ∉ B := fun eb =>
      hit ((mem_patch_faces_iff B p).mpr ⟨e,eb,he⟩)
    have one (K : Circle SUtwo a n) : faceValue (chain a (T K)) p = faceValue (chain a K) p := by
      apply faceValue_of_agree
      intro e he
      rw [rLink,hr _ e (outside e he),one_mul]
    rw [one,one]
    simp

theorem circle_match_acceptance_remote_of_plaquettes (β : ℝ)
    (r s : WilsonThreadHistory a n → WilsonLeafHistory a n)
    {B C : Finset (Edge (Site n))}
    (hr : circleRotationSupportedOn r B) (hs : circleRotationSupportedOn s C)
    (apart : Disjoint (patchFaces B) (patchFaces C))
    (F : Circle SUtwo a n) :
    circleMatchAcceptance β r (circleRotateByThread s F) = circleMatchAcceptance β r F := by
  let inv := fun U => (r U)⁻¹
  let sq := fun U => inv U * inv U
  have invSupp : circleRotationSupportedOn inv B := rotation_support_inv hr
  have sqSupp : circleRotationSupportedOn sq B := rotation_support_mul invSupp invSupp
  have eq (H : Circle SUtwo a n) : circleMatchAcceptance β r H =
      min 1 (Real.exp (-(β*(energy (chain a (circleRotateByThread sq H)) -
        energy (chain a H))))) := by
    unfold circleMatchAcceptance
    change min 1 (Real.exp (-(β*(energy (chain a (circleRotateByThread inv (circleRotateByThread inv H))) -
      energy (chain a H))))) = _
    rw [circle_rotate_thread_comp]
  rw [eq,eq,circle_rotation_cost_remote_of_plaquettes sq s sqSupp hs apart F]

/-- Exact product accounting for rotations whose Wilson plaquette
footprints are disjoint. Their time intervals may overlap. -/
theorem circle_spacetime_failure_product {ι : Type*} {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (B : ι → Finset (Edge (Site n)))
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i)) (support : ∀ i, circleRotationSupportedOn (r i) (B i))
    (apart : ∀ i j, i ≠ j → Disjoint (patchFaces (B i)) (patchFaces (B j)))
    (D : ι → ℝ)
    (cells : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ i (F : Circle SUtwo a n), circleSymmetricBudget (r i (fun t => (F t).2)) F ≤ D i) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂μ) ≤
      (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F ∂μ := by
  apply circle_retained_match_failure_product hβ s r hc
  · intro i j ne F
    exact circle_match_acceptance_remote_of_plaquettes β (r j) (r i)
      (support j) (support i) (apart j i ne.symm) F
  · intro i j ne F
    exact circle_match_acceptance_remote_of_plaquettes β (r j) (fun U => (r i U)⁻¹)
      (support j) (rotation_support_inv (support i)) (apart j i ne.symm) F
  · exact cells
  · exact budget


def spatialColumnLink (t : Per n) (e : Tile a n) : Edge (Site n) :=
  (plane a t e.1,e.2.val)

def spatialColumn (e : Tile a n) : Finset (Edge (Site n)) :=
  Finset.univ.image fun t : Per n => spatialColumnLink t e

private theorem tile_eq_of_column_link_eq {t z : Per n} {e d : Tile a n}
    (h : spatialColumnLink t e = spatialColumnLink z d) : e = d := by
  apply Prod.ext
  · have e₁ := congrArg (fun g : Edge (Site n) => drop a g.1) h
    simpa only [spatialColumnLink,dropped] using e₁
  · exact Subtype.ext (congrArg Prod.snd h)

private theorem column_read_in_spatial_face (z t : Per n) (f : SmallFace a n) (e : Tile a n)
    (read : spatialColumnLink t e ∈ plaquetteSupport (spatialFace a z f)) :
    touches a ({e} : Finset (Tile a n)) f := by
  let p := spatialFace a z f
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp read
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  let b := f.2.val.1
  let c := f.2.val.2
  have e₀ : flink p 0 = spatialColumnLink z (f.1,b) := h₀
  have e₁ : flink p 1 = spatialColumnLink z (forward a f.1 b,c) := by
    rw [h₁]
    change (plane a z f.1 + step b.val,c.val) = (plane a z (forward a f.1 b),c.val)
    rw [shift]
  have e₂ : flink p 2 = spatialColumnLink z (forward a f.1 c,b) := by
    rw [h₂]
    change (plane a z f.1 + step c.val,b.val) = (plane a z (forward a f.1 c),b.val)
    rw [shift]
  have e₃ : flink p 3 = spatialColumnLink z (f.1,c) := h₃
  unfold touches
  simp only [Finset.mem_singleton]
  fin_cases j
  · exact Or.inl (tile_eq_of_column_link_eq (e₀.symm.trans hj))
  · exact Or.inr (Or.inl (tile_eq_of_column_link_eq (e₁.symm.trans hj)))
  · exact Or.inr (Or.inr (Or.inl (tile_eq_of_column_link_eq (e₂.symm.trans hj))))
  · exact Or.inr (Or.inr (Or.inr (tile_eq_of_column_link_eq (e₃.symm.trans hj))))

private theorem column_read_in_temporal_face (z t : Per n) (d e : Tile a n)
    (read : spatialColumnLink t e ∈ plaquetteSupport (timely a z d)) : e = d := by
  let p := timely a z d
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp read
  change flink p j = spatialColumnLink t e at hj
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  rcases lt_or_gt_of_ne d.2.property with h | h
  · have axes : p.2.val = (d.2.val,a) := by
      simp [p,timely,PlaqAxes.ordered,min_eq_left h.le,max_eq_right h.le]
    rw [axes] at h₀ h₁ h₂ h₃
    have e₀ : flink p 0 = spatialColumnLink z d := h₀
    have e₂ : flink p 2 = spatialColumnLink (z+1) d := by
      rw [h₂]
      change (plane a z d.1+step a,d.2.val) = (plane a (z+1) d.1,d.2.val)
      rw [lift_time]
    fin_cases j
    · exact tile_eq_of_column_link_eq (hj.symm.trans e₀)
    · exact (e.2.property (congrArg Prod.snd (hj.symm.trans h₁))).elim
    · exact tile_eq_of_column_link_eq (hj.symm.trans e₂)
    · exact (e.2.property (congrArg Prod.snd (hj.symm.trans h₃))).elim
  · have axes : p.2.val = (a,d.2.val) := by
      simp [p,timely,PlaqAxes.ordered,min_eq_right h.le,max_eq_left h.le]
    rw [axes] at h₀ h₁ h₂ h₃
    have e₁ : flink p 1 = spatialColumnLink (z+1) d := by
      rw [h₁]
      change (plane a z d.1+step a,d.2.val) = (plane a (z+1) d.1,d.2.val)
      rw [lift_time]
    have e₃ : flink p 3 = spatialColumnLink z d := h₃
    fin_cases j
    · exact (e.2.property (congrArg Prod.snd (hj.symm.trans h₀))).elim
    · exact tile_eq_of_column_link_eq (hj.symm.trans e₁)
    · exact (e.2.property (congrArg Prod.snd (hj.symm.trans h₂))).elim
    · exact tile_eq_of_column_link_eq (hj.symm.trans e₃)

/-- Columns of distinct links in one cell class share no action
plaquettes, even when both are edited throughout the time circle. -/
theorem same_class_spatial_columns_disjoint (hn : 2 ≤ n.val)
    {e d : Tile a n} (ne : e ≠ d) (cls : bridgeCellClass e = bridgeCellClass d) :
    Disjoint (patchFaces (spatialColumn e)) (patchFaces (spatialColumn d)) := by
  apply Finset.disjoint_left.mpr
  intro p ep dp
  obtain ⟨E,hE,hpE⟩ := (mem_patch_faces_iff _ _).mp ep
  obtain ⟨D,hD,hpD⟩ := (mem_patch_faces_iff _ _).mp dp
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨f,hf⟩ := (calendar (n := n) a).surjective p
  cases f with
  | inl z =>
    change spatialFace a z.1 z.2 = p at hf
    subst p
    exact ne (bridge_cells_separated hn z.2 e d
      (column_read_in_spatial_face z.1 t z.2 e hpE)
      (column_read_in_spatial_face z.1 u z.2 d hpD) cls)
  | inr z =>
    change timely a z.1 z.2 = p at hf
    subst p
    exact ne ((column_read_in_temporal_face z.1 t z.2 e hpE).trans
      (column_read_in_temporal_face z.1 u z.2 d hpD).symm)


open Classical in
def singleLinkEdit (e : Tile a n) (g : SUtwo.El) : Leaf SUtwo a n :=
  Function.update 1 e g

private theorem single_link_edit_close (e : Tile a n) (g : SUtwo.El)
    (h : ‖(lift g : ℍ[ℝ])-1‖ ≤ 1/2) (d : Tile a n) :
    ‖(lift (singleLinkEdit e g d * ((1 : Leaf SUtwo a n) d)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2 := by
  classical
  by_cases hd : d = e
  · subst d
    simpa [singleLinkEdit] using h
  · simp [singleLinkEdit,Function.update_of_ne hd,lift_one]

private theorem collar_unchanged_link_is_identity
    (x w : Leaf SUtwo a n) (mark : Per n) (τ : Per n → Set.Icc (0 : ℝ) 1)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (U : WilsonThreadHistory a n) (t : Per n) (e : Tile a n) (unchanged : x e = w e) :
    circleCollarRotation x w mark τ close U t e = 1 := by
  have seed : circleCollarSeed x w mark U e = 1 := by
    unfold circleCollarSeed
    rw [unchanged]
    group
  have prof : circleCollarProfile x w mark τ close U t e = 1 := by
    apply lift_inj
    unfold circleCollarProfile
    rw [lift_chord_rotation,seed,lift_one]
    simp [quaternionChord,lift_one]
  unfold circleCollarRotation circleTransportRotation
  rw [prof]
  simp only [mul_one,mul_inv_cancel]

theorem single_link_tent_supported_on_column (e : Tile a n) (g : SUtwo.El)
    (near : ‖(lift g : ℍ[ℝ])-1‖ ≤ 1/2) (mark : Per n) (width : ℕ) (h : 0 < width) :
    circleRotationSupportedOn
      (circleCollarRotation 1 (singleLinkEdit e g) mark (circleTentProfile mark width h)
        (single_link_edit_close e g near)) (spatialColumn e) := by
  classical
  intro U l off
  by_cases time : l.2 = a
  · simp only [circleLinkRotation,dif_pos time]
  · let d : Tile a n := (drop a l.1,⟨l.2,time⟩)
    have ne : d ≠ e := by
      intro de
      apply off
      have eq : spatialColumnLink (l.1 a) d = l := by
        unfold spatialColumnLink d
        rw [plane_from]
      exact Finset.mem_image.mpr ⟨l.1 a,Finset.mem_univ _,de ▸ eq⟩
    rw [circleLinkRotation,dif_neg time]
    change circleCollarRotation 1 (singleLinkEdit e g) mark _ _ U (l.1 a) d = 1
    apply collar_unchanged_link_is_identity
    simp [singleLinkEdit,Function.update_of_ne ne]


/-- From any finite family of candidate spatial links, one pass of
the 81 geometric classes carries at least a fixed fraction of the
total matching weight. That pass may use one common time collar. -/
theorem circle_spatial_class_failure_from_action (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) (r : Tile a n → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (D : Tile a n → ℝ) (Dnonneg : ∀ e, 0 ≤ D e) (hc : ∀ e, Continuous (r e))
    (supp : ∀ e, circleRotationSupportedOn (r e) (spatialColumn e))
    (action : ∀ e (F : Circle SUtwo a n), let R := r e (fun t => (F t).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ D e) :
    ∃ cls : Flat a × (Flat a → Fin 3),
      (∫ F, ∏ e ∈ S.filter (fun e => bridgeCellClass e = cls),
        (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
        Real.exp (-(∑ e ∈ S, Real.exp (-(β*D e))/2) / 81) := by
  classical
  let w := fun e => Real.exp (-(β*D e))/2
  obtain ⟨cls,maxPass⟩ := bridge_cell_cover_weight S w
  let P := S.filter (fun e => bridgeCellClass e = cls)
  let μ := spread n SUtwo a
  let p := circleGibbsDensity (a := a) (n := n) β
  -- Restrict the family before passing to the product theorem. Every
  -- pair of distinct indices now shares the same spatial color.
  let rP := fun e : P => r e.val
  let DP := fun e : P => D e.val
  have apart (e d : P) (ne : e ≠ d) :
      Disjoint (patchFaces (spatialColumn e.val)) (patchFaces (spatialColumn d.val)) :=
    same_class_spatial_columns_disjoint hn (fun eq => ne (Subtype.ext eq))
      ((Finset.mem_filter.mp e.property).2.trans (Finset.mem_filter.mp d.property).2.symm)
  have prod := circle_retained_match_failure_from_action hβ (Finset.univ : Finset P) rP
    (fun e => hc e.val)
    (fun i j hij F => circle_match_acceptance_remote_of_plaquettes β (rP j) (rP i) (supp j.val)
      (supp i.val) (apart j i hij.symm) F)
    (fun i j hij F => circle_match_acceptance_remote_of_plaquettes β (rP j) (fun U => (rP i U)⁻¹)
      (supp j.val) (rotation_support_inv (supp i.val)) (apart j i hij.symm) F)
    DP (fun i => Dnonneg i.val) (fun i F => action i.val F)
  change (∫ F, p F * ∏ e : P, (1-circleMatchAcceptance β (r e.val) F) ∂μ) ≤
    (∏ e : P, (1-w e.val)) * ∫ F, p F ∂μ at prod
  rw [show (∫ F, p F ∂μ) = 1 from circle_gibbs_density_mass β,mul_one] at prod
  have e₁ (F : Circle SUtwo a n) :
      (∏ e : P, (1-circleMatchAcceptance β (r e.val) F)) =
        ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F) :=
    Finset.prod_coe_sort (s := P) (f := fun e => 1-circleMatchAcceptance β (r e) F)
  have e₂ : (∏ e : P, (1-w e.val)) = ∏ e ∈ P, (1-w e) :=
    Finset.prod_coe_sort (s := P) (f := fun e => 1-w e)
  simp_rw [e₁,e₂] at prod
  refine ⟨cls,?_⟩
  change (∫ F, ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
    Real.exp (-(∑ e ∈ S,w e)/81)
  have pc : Continuous p := ((bare_cont β).comp (chain_cont a)).div_const _
  have p0 (F) : 0 ≤ p F := div_nonneg (bare_pos β _).le (partition_pos β).le
  unfold circleGibbsLaw
  rw [integral_withDensity_eq_integral_toReal_smul pc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have weight (F) : (ENNReal.ofReal (p F)).toReal •
      (∏ e ∈ P, (1-circleMatchAcceptance β (r e) F)) =
        p F * ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F) := by
    rw [ENNReal.toReal_ofReal (p0 F),smul_eq_mul]
  simp_rw [weight]
  refine prod.trans ?_
  calc
    _ ≤ ∏ e ∈ P, Real.exp (-w e) := by
      apply Finset.prod_le_prod
      · intro e _
        have D0 : 0 ≤ D e := Dnonneg e
        have exp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ D0))
        unfold w
        linarith
      · intro e _
        linarith only [Real.add_one_le_exp (-w e)]
    _ ≤ _ := by
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      apply Real.exp_le_exp.mpr
      have h : (∑ e ∈ S, w e)/81 ≤ ∑ e ∈ P,w e :=
        (div_le_iff₀ (show (0:ℝ)<81 by norm_num)).mpr (by
          rw [mul_comm]
          exact maxPass)
      rw [neg_div]
      exact neg_le_neg h
/-- From any finite family of candidate spatial links, one pass of
the 81 geometric classes carries at least a fixed fraction of the
total matching weight. That pass may use one common time collar. -/
theorem circle_spatial_pass_match_rate (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) (g : Tile a n → SUtwo.El)
    (near : ∀ e, ‖(lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val) :
    let r := fun e => circleCollarRotation 1 (singleLinkEdit e (g e)) mark
      (circleTentProfile mark width h) (single_link_edit_close e (g e) (near e))
    let D := fun e => circleTentEditBudget 1 (singleLinkEdit e (g e)) mark width h
    ∃ cls : Flat a × (Flat a → Fin 3),
      (∫ F, ∏ e ∈ S.filter (fun e => bridgeCellClass e = cls),
        (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
        Real.exp (-(∑ e ∈ S, Real.exp (-(β*D e))/2) / 81) := by
  intro r D
  apply circle_spatial_class_failure_from_action hn hβ S r D
  · intro e
    unfold D circleTentEditBudget
    positivity
  · intro e
    exact circle_collar_rotation_continuous 1 (singleLinkEdit e (g e)) mark _
      (single_link_edit_close e (g e) (near e))
  · intro e
    exact single_link_tent_supported_on_column e (g e) (near e) mark width h
  · intro e F
    have c := circle_tent_temporal_commutation hn 1 (singleLinkEdit e (g e)) mark width h lo hi
      (single_link_edit_close _ _ (near e)) (fun t => (F t).2)
    exact (circle_symmetric_action_bound _ F c).trans
      (circle_tent_budget_le hn 1 (singleLinkEdit e (g e)) mark width h lo hi
        (single_link_edit_close _ _ (near e)) F)


open Classical in
def singleSliceRotation (mark : Per n) (e : Tile a n) (g : SUtwo.El) : WilsonLeafHistory a n :=
  fun t => if t = mark then singleLinkEdit e g else 1

private theorem single_slice_rotation_inv (mark : Per n) (e : Tile a n) (g : SUtwo.El) :
    (singleSliceRotation mark e g)⁻¹ = singleSliceRotation mark e g⁻¹ := by
  classical
  funext t d
  by_cases ht : t = mark <;> by_cases hd : d = e <;>
    simp [singleSliceRotation,singleLinkEdit,Function.update_of_ne,ht,hd]

private theorem single_slice_chain_update (mark : Per n) (e : Tile a n) (g : SUtwo.El)
    (F : Circle SUtwo a n) :
    chain a (circleRotate (singleSliceRotation mark e g) F) =
      Function.update (chain a F) (spatialColumnLink mark e) (g * chain a F (spatialColumnLink mark e)) := by
  classical
  funext l
  rw [chain_circle_rotation]
  by_cases he : l = spatialColumnLink mark e
  · subst l
    simp [circleLinkRotation,spatialColumnLink,singleSliceRotation,singleLinkEdit,e.2.property]
  · rw [Function.update_of_ne he]
    by_cases ht : l.2 = a
    · simp [circleLinkRotation,ht]
    · let d : Tile a n := (drop a l.1,⟨l.2,ht⟩)
      have no : l.1 a ≠ mark ∨ d ≠ e := by
        by_contra h
        push Not at h
        apply he
        calc
          l = spatialColumnLink (l.1 a) d := by unfold spatialColumnLink d; rw [plane_from]
          _ = _ := by rw [h.1,h.2]
      change circleLinkRotation (singleSliceRotation mark e g) l * chain a F l = _
      rw [circleLinkRotation,dif_neg ht]
      change singleSliceRotation mark e g (l.1 a) d * chain a F l = _
      rcases no with h | h
      · simp [singleSliceRotation,h]
      · by_cases hh : l.1 a = mark <;> simp [singleSliceRotation,singleLinkEdit,hh,h]

theorem single_slice_rotation_supported (mark : Per n) (e : Tile a n) (g : SUtwo.El) :
    circleRotationSupportedOn (fun _ => singleSliceRotation mark e g) (spatialColumn e) := by
  classical
  intro U l off
  by_cases t : l.2 = a
  · simp [circleLinkRotation,t]
  · let d : Tile a n := (drop a l.1,⟨l.2,t⟩)
    have ne : d ≠ e := by
      intro de
      apply off
      exact Finset.mem_image.mpr ⟨l.1 a,Finset.mem_univ _,by
        rw [← de]
        unfold spatialColumnLink d
        rw [plane_from]⟩
    rw [circleLinkRotation,dif_neg t]
    change singleSliceRotation mark e g (l.1 a) d = 1
    by_cases h : l.1 a = mark <;> simp [singleSliceRotation,singleLinkEdit,h,ne]

private theorem energy_update_quaternion (hn : 2 ≤ n.val) (U : Config SUtwo n)
    (e : Edge (Site n)) (g : SUtwo.El) :
    energy (Function.update U e g) =
      Eout U e + ((through e).card : ℝ) - inner ℝ (lift g : ℍ[ℝ]) (star (sq U e)) := by
  rw [energy_update hn]
  have eq := pairing_Φ (lift g) (sq U e) _ (stapleSum_q U e)
  rw [Φ_lift] at eq
  rw [eq]

/-- A single spatial-link edit pays at most six times its squared
chord in the symmetric action. Six is the full spacetime incidence
bound, with no dependence on the spatial volume. -/
theorem single_slice_symmetric_action (hn : 2 ≤ n.val) (mark : Per n) (e : Tile a n)
    (g : SUtwo.El) (F : Circle SUtwo a n) :
    let R := singleSliceRotation mark e g
    energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
      2*energy (chain a F) ≤ 6*‖(lift g : ℍ[ℝ])-1‖^2 := by
  classical
  intro R
  let U := chain a F
  let l := spatialColumnLink mark e
  let q := U l
  have old : Function.update U l q = U := Function.update_eq_self _ _
  have base := energy_update_quaternion hn U l q
  rw [old] at base
  rw [show R⁻¹ = singleSliceRotation mark e g⁻¹ from single_slice_rotation_inv mark e g,
    show R = singleSliceRotation mark e g from rfl,single_slice_chain_update,single_slice_chain_update]
  change energy (Function.update U l (g*q)) + energy (Function.update U l (g⁻¹*q)) -
    2*energy U ≤ 6*‖(lift g : ℍ[ℝ])-1‖^2
  rw [energy_update_quaternion hn,energy_update_quaternion hn,base]
  let v : ℍ[ℝ] := (lift (g*q) : ℍ[ℝ]) + (lift (g⁻¹*q) : ℍ[ℝ]) -
    (lift q : ℍ[ℝ]) - (lift q : ℍ[ℝ])
  have price : (Eout U l + ((through l).card : ℝ) - inner ℝ (lift (g*q) : ℍ[ℝ]) (star (sq U l))) +
      (Eout U l + ((through l).card : ℝ) - inner ℝ (lift (g⁻¹*q) : ℍ[ℝ]) (star (sq U l))) -
      2*(Eout U l + ((through l).card : ℝ) - inner ℝ (lift q : ℍ[ℝ]) (star (sq U l))) =
      -inner ℝ v (star (sq U l)) := by
    unfold v
    simp only [inner_sub_left,inner_add_left]
    ring
  rw [price]
  have h := abs_real_inner_le_norm v (star (sq U l))
  rw [norm_star] at h
  have hs : ‖sq U l‖ ≤ 6 := (sq_norm_le U l).trans (by exact_mod_cast wilson_through_card_six l)
  calc
    _ ≤ |inner ℝ v (star (sq U l))| := neg_le_abs _
    _ ≤ ‖v‖ * ‖sq U l‖ := h
    _ ≤ ‖(lift g : ℍ[ℝ])-1‖^2 * 6 :=
      mul_le_mul (symmetric_link_chord q g) hs (norm_nonneg _) (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- Thermal-size edits of any finite spatial family give a definite
matching rate in one spatial pass, independent of torus volume and
coupling. The exact six-plaquette action budget pays for the edits. -/
theorem circle_spatial_thermal_pass (hn : 2 ≤ n.val) {β R : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) (g : Tile a n → SUtwo.El) (mark : Per n)
    (thermal : ∀ e ∈ S, β * ‖(lift (g e) : ℍ[ℝ])-1‖^2 ≤ R) :
    let r := fun e (_ : WilsonThreadHistory a n) => singleSliceRotation mark e (g e)
    ∃ cls : Flat a × (Flat a → Fin 3),
      (∫ F, ∏ e ∈ S.filter (fun e => bridgeCellClass e = cls),
        (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
        Real.exp (-((S.card : ℝ)/81)*(Real.exp (-(6*R))/2)) := by
  intro r
  let D := fun e : Tile a n => 6*‖(lift (g e) : ℍ[ℝ])-1‖^2
  obtain ⟨cls,rate⟩ := circle_spatial_class_failure_from_action hn hβ S r D
    (fun _ => by unfold D; positivity)
    (fun _ => continuous_const)
    (fun e => single_slice_rotation_supported mark e (g e))
    (fun e F => single_slice_symmetric_action hn mark e (g e) F)
  refine ⟨cls,rate.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have h : (S.card : ℝ) * (Real.exp (-(6*R))/2) ≤
      ∑ e ∈ S, Real.exp (-(β*D e))/2 := by
    calc
      _ = ∑ _ ∈ S, Real.exp (-(6*R))/2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun e he =>
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
          unfold D
          nlinarith only [thermal e he])) (by norm_num)
  linarith only [div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 81)]


private theorem bm_integrable_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : BM f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _)

/-- A matched physical descendant pays for a source distinction in
the squared prediction error. This bridges the submeasure of common
histories to the Dirichlet estimate on actual readouts. -/
theorem matched_descendant_prediction_loss {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (Γ : Measure (X × X))
    (left : Γ.map Prod.fst ≤ μ) (right : Γ.map Prod.snd ≤ μ)
    {f g : X → ℝ} (hf : BM f) (hg : BM g)
    (matched : ∀ᵐ p ∂Γ, g p.1 = g p.2) :
    (∫ p, (f p.1-f p.2)^2 ∂Γ) ≤ 4*∫ x, (f x-g x)^2 ∂μ := by
  let d := fun x => (f x-g x)^2
  have df := hf.sub hg
  have dBM : BM d := by simpa only [d,pow_two] using df.mul df
  have dI : Integrable d μ := bm_integrable_finite dBM
  have finite : IsFiniteMeasure Γ := ⟨by
    have h : Γ.map Prod.fst Set.univ ≤ μ Set.univ := left Set.univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans_lt (measure_lt_top _ _)⟩
  have p1 : BM (fun p : X × X => d p.1) := Replica.bm_comp dBM measurable_fst
  have p2 : BM (fun p : X × X => d p.2) := Replica.bm_comp dBM measurable_snd
  have f' := (Replica.bm_comp hf (measurable_fst : Measurable (Prod.fst : X × X → X))).sub
    (Replica.bm_comp hf measurable_snd)
  have i : Integrable (fun p : X × X => (f p.1-f p.2)^2) Γ := by
    simpa only [pow_two] using bm_integrable_finite (μ := Γ) (f'.mul f')
  have il : Integrable (fun p : X × X => d p.1) Γ := bm_integrable_finite p1
  have ir : Integrable (fun p : X × X => d p.2) Γ := bm_integrable_finite p2
  have bound := integral_mono_ae i ((il.add ir).const_mul 2) (by
    filter_upwards [matched] with p eq
    change (f p.1-f p.2)^2 ≤ 2*(d p.1+d p.2)
    unfold d
    rw [← eq]
    nlinarith only [sq_nonneg (f p.1 + f p.2 - 2*g p.1)])
  have pl : (∫ p : X × X, d p.1 ∂Γ) ≤ ∫ x, d x ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable dBM.1.aestronglyMeasurable]
    exact integral_mono_measure left (Eventually.of_forall fun _ => sq_nonneg _) dI
  have pr : (∫ p : X × X, d p.2 ∂Γ) ≤ ∫ x, d x ∂μ := by
    rw [← integral_map measurable_snd.aemeasurable dBM.1.aestronglyMeasurable]
    exact integral_mono_measure right (Eventually.of_forall fun _ => sq_nonneg _) dI
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul,integral_add il ir] at bound
  change _ ≤ 4*∫ x, d x ∂μ
  linarith only [bound,pl,pr]


/-- Every prediction from the exterior pays the squared distinction
of the accepted Gibbs pair at the marked layer. -/
theorem single_slice_matched_prediction_loss
    (β : ℝ) (mark : Per n) (e : Tile a n) (g : SUtwo.El)
    {f future : Circle SUtwo a n → ℝ} (hf : BM f) (hg : BM future)
    (reads : ∀ F G : Circle SUtwo a n, (∀ t, t ≠ mark → F t = G t) → future F = future G) :
    let r := fun _ : WilsonThreadHistory a n => singleSliceRotation mark e g
    let μ := circleGibbsLaw a n β
    (∫ p, (f p.1 - f p.2)^2 ∂circlePairedRotationMass β r) ≤
      4 * ∫ F, (f F - future F)^2 ∂μ := by
  intro r μ
  have prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h := congrArg (fun ν : Measure (Config SUtwo n) => ν Set.univ)
      (circle_gibbs_law_is_original (a := a) (n := n) β)
    rw [Measure.map_apply (chain_cont a).measurable MeasurableSet.univ, Set.preimage_univ,
      show (YM.Wilson.law SUtwo n β) Set.univ = 1 from measure_univ] at h
    exact h
  have hr : Continuous r := continuous_const
  have pair := circle_paired_rotation_marginals β r hr
  refine matched_descendant_prediction_loss μ _ pair.1 pair.2 hf hg ?_
  let fwd := circleRotateByThread r
  let inv := circleRotateByThread (fun U => (r U)⁻¹)
  let map := fun F => (fwd F,inv F)
  have hm : Measurable map :=
    ((circle_rotate_by_thread_continuous r hr).prodMk
      (circle_rotate_by_thread_continuous _ hr.inv)).measurable
  have eq : MeasurableSet {p : Circle SUtwo a n × Circle SUtwo a n | future p.1 = future p.2} :=
    measurableSet_eq_fun (hg.1.comp measurable_fst) (hg.1.comp measurable_snd)
  unfold circlePairedRotationMass
  apply (ae_map_iff hm.aemeasurable eq).mpr
  apply Eventually.of_forall
  intro F
  change future (fwd F) = future (inv F)
  apply reads
  intro t ht
  have one : singleSliceRotation mark e g t = 1 := by
    classical
    simp [singleSliceRotation,ht]
  change
    (bridgeRotateLeaf (singleSliceRotation mark e g t) (F t).1,(F t).2) =
      (bridgeRotateLeaf ((singleSliceRotation mark e g)⁻¹ t) (F t).1,(F t).2)
  simp [Pi.inv_apply,one]

/-- Retain every spacetime link other than the edited link. -/
def singleLinkExterior (l : Edge (Site n)) (U : Config SUtwo n) :
    {d : Edge (Site n) // d ≠ l} → SUtwo.El := fun d => U d.1

/-- A local Wilson edit has a paid common continuation on the
entire complementary field, with the same fraction on every
measurable set of exteriors. The cost uses just six plaquettes. -/
theorem single_slice_common_whole_exterior (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (mark : Per n) (e : Tile a n) (g : SUtwo.El) :
    let r := fun _ : WilsonThreadHistory a n => singleSliceRotation mark e g
    let read := singleLinkExterior (spatialColumnLink mark e) ∘ chain a
    let Γ := circlePairedRotationMass β r
    let paid := Γ.map (read ∘ Prod.fst)
    let law := (circleGibbsLaw a n β).map read
    let c := ENNReal.ofReal (Real.exp (-(β*(6*‖(lift g : ℍ[ℝ])-1‖^2)))/2)
    c • law ≤ paid ∧ paid = Γ.map (read ∘ Prod.snd) ∧ paid ≤ law := by
  intro r read Γ paid law c
  have rm : Measurable read := by
    apply measurable_pi_lambda
    intro d
    exact (measurable_pi_apply d.1).comp (chain_cont a).measurable
  have unchanged (h : SUtwo.El) (F : Circle SUtwo a n) :
      read (circleRotate (singleSliceRotation mark e h) F) = read F := by
    funext d
    change chain a (circleRotate (singleSliceRotation mark e h) F) d.1 = chain a F d.1
    rw [single_slice_chain_update, Function.update_of_ne d.2]
  have lo := circle_exterior_common_minorization hβ r continuous_const read rm
    (fun F => unchanged g F)
    (fun F => by
      change read (circleRotate ((singleSliceRotation mark e g)⁻¹) F) = read F
      rw [single_slice_rotation_inv]
      exact unchanged g⁻¹ F)
    (single_slice_symmetric_action hn mark e g)
  refine ⟨lo.1, lo.2, ?_⟩
  have upper := (circle_paired_rotation_marginals β r continuous_const).1
  unfold paid law
  rw [← Measure.map_map rm measurable_fst]
  exact Measure.map_mono upper rm


/-- Removing the selected shared descendants removes the same
fraction over every set of unmatched exterior types. -/
theorem single_slice_unmatched_whole_exterior (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (mark : Per n) (e : Tile a n) (g : SUtwo.El) :
    let r := fun _ : WilsonThreadHistory a n => singleSliceRotation mark e g
    let read := singleLinkExterior (spatialColumnLink mark e) ∘ chain a
    let paid := (circlePairedRotationMass β r).map (read ∘ Prod.fst)
    let law := (circleGibbsLaw a n β).map read
    let c := ENNReal.ofReal (Real.exp (-(β*(6*‖(lift g : ℍ[ℝ])-1‖^2)))/2)
    law - paid ≤ (1-c) • law := by
  intro r read paid law c
  obtain ⟨lower, _, upper⟩ := single_slice_common_whole_exterior hn hβ mark e g
  have lawMass : circleGibbsLaw a n β Set.univ = 1 := by
    have e := congrArg (fun μ : Measure (Config SUtwo n) => μ Set.univ)
      (circle_gibbs_law_is_original (a := a) (n := n) β)
    rw [Measure.map_apply (chain_cont a).measurable MeasurableSet.univ, Set.preimage_univ,
      show (YM.Wilson.law SUtwo n β) Set.univ = 1 from measure_univ] at e
    exact e
  let : IsProbabilityMeasure (circleGibbsLaw a n β) := ⟨lawMass⟩
  have finite : IsFiniteMeasure law := Measure.isFiniteMeasure_map (circleGibbsLaw a n β) read
  let : IsFiniteMeasure paid := isFiniteMeasure_of_le _ upper
  apply Measure.le_iff.mpr
  intro A hA
  have lc : c * law A ≤ paid A := by
    simpa only [Measure.smul_apply, smul_eq_mul] using lower A
  rw [Measure.sub_apply hA upper, Measure.smul_apply, smul_eq_mul,
    ENNReal.sub_mul (fun _ _ => measure_ne_top law A), one_mul]
  exact tsub_le_tsub_left lc (law A)


set_option maxHeartbeats 1200000 in
/-- Charge every selected link in one native pass. Every event read
off the complementary spacetime field retains the same decay
factor. -/
theorem circle_spatial_thermal_exterior_pass (hn : 2 ≤ n.val) {β R : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Tile a n)) (g : Tile a n → SUtwo.El) (mark : Per n)
    (thermal : ∀ e ∈ S, β * ‖(lift (g e) : ℍ[ℝ])-1‖^2 ≤ R)
    (E : Set (Circle SUtwo a n)) (hE : MeasurableSet E)
    (ext : ∀ F G : Circle SUtwo a n,
      (∀ l ∉ S.image (spatialColumnLink mark), chain a F l = chain a G l) →
      (F ∈ E ↔ G ∈ E)) :
    ∃ cls : Flat a × (Flat a → Fin 3),
      let r := fun e (_ : WilsonThreadHistory a n) => singleSliceRotation mark e (g e)
      (∫ F in E, ∏ e ∈ S.filter (fun e => bridgeCellClass e = cls),
        (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
        Real.exp (-((S.card : ℝ)/81)*(Real.exp (-(6*R))/2)) *
          (∫ _F in E, (1 : ℝ) ∂circleGibbsLaw a n β) := by
  classical
  let r := fun e (_ : WilsonThreadHistory a n) => singleSliceRotation mark e (g e)
  let D := fun e => 6*‖(lift (g e) : ℍ[ℝ])-1‖^2
  let w := E.indicator (fun _ : Circle SUtwo a n => (1 : ℝ))
  let μ := spread n SUtwo a
  let p := circleGibbsDensity (a := a) (n := n) β
  obtain ⟨cls, hc⟩ := bridge_cell_cover_weight S (fun _ => (1 : ℝ))
  let P := S.filter (fun e => bridgeCellClass e = cls)
  have card : (S.card : ℝ)/81 ≤ P.card := by
    have h : (S.card : ℝ) ≤ 81 * (P.card : ℝ) := by simpa [P,nsmul_eq_mul] using hc
    linarith only [h]
  refine ⟨cls, ?_⟩
  change (∫ F in E, ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F) ∂circleGibbsLaw a n β) ≤
    Real.exp (-((S.card : ℝ)/81)*(Real.exp (-(6*R))/2)) *
      ∫ _F in E, (1 : ℝ) ∂circleGibbsLaw a n β
  have wb : BM w := by
    refine ⟨measurable_const.indicator hE, 1, fun F => ?_⟩
    by_cases h : F ∈ E <;> simp [w,h,Set.indicator_of_mem,Set.indicator_of_notMem]
  have wn (F) : 0 ≤ w F := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have fixed (e : ↑P) (u : SUtwo.El) (F : Circle SUtwo a n) :
      w (circleRotate (singleSliceRotation mark e.val u) F) = w F := by
    have eq := ext (circleRotate (singleSliceRotation mark e.val u) F) F (fun l hl => by
      have ne : l ≠ spatialColumnLink mark e.val := fun eq => hl
        (Finset.mem_image.mpr ⟨e.val,(Finset.mem_filter.mp e.property).1,eq.symm⟩)
      rw [single_slice_chain_update, Function.update_of_ne ne])
    simp only [w, Set.indicator, eq]
  have apart (e d : ↑P) (ne : e ≠ d) :
      Disjoint (patchFaces (spatialColumn e.val)) (patchFaces (spatialColumn d.val)) :=
    same_class_spatial_columns_disjoint hn (fun eq => ne (Subtype.ext eq))
      ((Finset.mem_filter.mp e.property).2.trans (Finset.mem_filter.mp d.property).2.symm)
  have H := circle_retained_weighted_failure_from_action hβ (Finset.univ : Finset ↑P)
    (fun e => r e.val) (fun _ => continuous_const)
    (fun i j ne F => circle_match_acceptance_remote_of_plaquettes β _ _
      (single_slice_rotation_supported mark j.val (g j.val))
      (single_slice_rotation_supported mark i.val (g i.val)) (apart j i ne.symm) F)
    (fun i j ne F => circle_match_acceptance_remote_of_plaquettes β _ _
      (single_slice_rotation_supported mark j.val (g j.val))
      (rotation_support_inv (single_slice_rotation_supported mark i.val (g i.val)))
      (apart j i ne.symm) F)
    (fun e => D e.val) (fun _ => by unfold D; positivity)
    (fun e F => single_slice_symmetric_action hn mark e.val (g e.val) F) w wb wn
    (fun e _ F => fixed e (g e.val) F)
    (fun e _ F => by
      change w (circleRotate ((singleSliceRotation mark e.val (g e.val))⁻¹) F) = w F
      rw [single_slice_rotation_inv]
      exact fixed e (g e.val)⁻¹ F)
  let L (F : Circle SUtwo a n) := ∏ e : ↑P, (1-circleMatchAcceptance β (r e.val) F)
  let c := ∏ e : ↑P, (1-Real.exp (-(β*D e.val))/2)
  have eq (F) (v : ℝ) : p F * w F * v = E.indicator (fun F => p F * v) F := by
    by_cases h : F ∈ E <;> simp [w,h,Set.indicator_of_mem,Set.indicator_of_notMem]
  have H' : (∫ F in E, p F*L F ∂μ) ≤ c * (∫ F in E, p F ∂μ) := by
    change (∫ F, p F*w F*L F ∂μ) ≤ c * (∫ F, p F*w F ∂μ) at H
    have a (F) : p F * w F * L F = E.indicator (fun F => p F * L F) F := by
      by_cases h : F ∈ E <;> simp [w,h,Set.indicator_of_mem,Set.indicator_of_notMem]
    have b (F) : p F * w F = E.indicator p F := by simpa using eq F 1
    simp_rw [a,b] at H
    rwa [integral_indicator hE, integral_indicator hE] at H
  have p0 (F) : 0 ≤ p F := (div_pos (bare_pos β _) (partition_pos β)).le
  have pm : Measurable p := (((bare_cont β).comp (chain_cont a)).div_const _).measurable
  have rate : c ≤ Real.exp (-((S.card : ℝ)/81)*(Real.exp (-(6*R))/2)) := by
    have cut (e : ↑P) : Real.exp (-(6*R))/2 ≤ Real.exp (-(β*D e.val))/2 := by
      have h := thermal e.val (Finset.mem_filter.mp e.property).1
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by unfold D; nlinarith only [h])) (by norm_num)
    have total : (S.card : ℝ)/81 * (Real.exp (-(6*R))/2) ≤
        ∑ e : ↑P, Real.exp (-(β*D e.val))/2 := by
      calc
        _ ≤ (P.card : ℝ) * (Real.exp (-(6*R))/2) :=
          mul_le_mul_of_nonneg_right card (by positivity)
        _ = ∑ _ : ↑P, Real.exp (-(6*R))/2 := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun e _ => cut e
    refine le_trans (b := Real.exp (-(∑ e : ↑P, Real.exp (-(β*D e.val))/2)))
      ?_ (Real.exp_le_exp.mpr ?_)
    · unfold c
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro e _
        have b0 : 0 ≤ β*D e.val := by unfold D; positivity
        have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr b0)
        linarith
      · intro e _
        linarith only [Real.add_one_le_exp (-(Real.exp (-(β*D e.val))/2))]
    · simpa only [neg_mul] using neg_le_neg total
  have weighted := H'.trans (mul_le_mul_of_nonneg_right rate
    (setIntegral_nonneg hE fun F _ => p0 F))
  have liftLaw (v : Circle SUtwo a n → ℝ) :
      (∫ F in E, v F ∂circleGibbsLaw a n β) = ∫ F in E, p F*v F ∂μ := by
    unfold circleGibbsLaw
    rw [← integral_indicator hE, ← integral_indicator hE,
      integral_withDensity_eq_integral_toReal_smul pm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun F => by
      change (ENNReal.ofReal (p F)).toReal • E.indicator v F = E.indicator (fun F => p F * v F) F
      rw [ENNReal.toReal_ofReal (p0 F), smul_eq_mul]
      by_cases h : F ∈ E <;> simp [h,Set.indicator_of_mem,Set.indicator_of_notMem]
  rw [liftLaw (fun F => ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F)),
    liftLaw (fun _ => (1 : ℝ))]
  simp only [mul_one]
  have lp (F : Circle SUtwo a n) :
      L F = ∏ e ∈ P, (1-circleMatchAcceptance β (r e) F) :=
    Finset.prod_coe_sort (s := P) (f := fun e => 1-circleMatchAcceptance β (r e) F)
  simp_rw [lp] at weighted
  exact weighted


end
end Foundations.Substitutions.WilsonTick

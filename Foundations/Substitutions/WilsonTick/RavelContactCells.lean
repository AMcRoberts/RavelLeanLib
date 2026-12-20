import Foundations.Substitutions.WilsonTick.RavelContactChannels

/-! # Two-sided transfer of Wilson cells to local response channels -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def headLink (x : Site l) (d : Directions) (b : Corner) : Site l × Axis :=
  (x + cellOffset d b,d.val.1)

def apartCells (x y : Site l) : Prop :=
  ∀ d b d' b', Disjoint (incidentFaces (headLink x d b)) (incidentFaces (headLink y d' b'))

theorem head_mem (x : Site l) (d : Directions) :
    (x,d) ∈ incidentFaces (x,d.val.1) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [tracePlaquetteLinks]⟩

theorem head_away {x y : Site l} (h : apartCells x y) (d : Directions) (b : Corner) :
    headLink x d b ∉ cellLinks y := by
  intro m
  obtain ⟨d',_,m⟩ := Finset.mem_biUnion.mp m
  obtain ⟨b',_,m⟩ := Finset.mem_biUnion.mp m
  exact Finset.disjoint_left.mp (h d b d' b')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩) (head_mem _ _)

private theorem change_away {e f : Site l × Axis} (h : Disjoint (incidentFaces e) (incidentFaces f))
    (u v : g.image) (U : Configuration g l) :
    linkActionChange f v (editLink e u U) = linkActionChange f v U := by
  have z := sharedFaceChange_eq e f u⁻¹ v U
  rw [inv_inv,sharedFaceChange,Finset.disjoint_iff_inter_eq_empty.mp h,Finset.sum_empty] at z
  exact sub_eq_zero.mp z.symm

theorem force_away {e f : Site l × Axis} (h : Disjoint (incidentFaces e) (incidentFaces f))
    (u : g.image) (v : WilsonColor g) (U : Configuration g l) :
    wilsonForce f v (editLink e u U) = wilsonForce f v U := by
  let w : ℝ → g.image := fun t => (gaugeCore g).lieExp (t • v)
  have hd (V : Configuration g l) : HasDerivAt
      (fun t : ℝ => linkActionChange f (w t) V) (wilsonForce f v V) 0 := by
    simp_rw [linkActionChange_eq]
    have a := ((wilsonForce_derivative f v).along V 0).sub_const (wilsonEnergy V)
    rw [linkFlow_zero] at a
    exact a
  have a := hd (editLink e u U)
  simp_rw [change_away h] at a
  exact a.unique (hd U)

variable (S : ContactSplit (gaugeCore g)) (β : ℝ)

theorem transferred_away {e : Site l × Axis} (x : Site l) (d : Directions)
    (h : Disjoint (incidentFaces e) (incidentFaces (x,d.val.1)))
    (u : g.image) (U : Configuration g l) :
    transferredPrice S x d β (editLink e u U) = transferredPrice S x d β U := by
  have fixed (i : Site l × Axis) (hi : i ∈ tracePlaquetteLinks (x,d)) :
      editLink e u U i = U i := by
    apply Function.update_of_ne
    rintro rfl
    exact Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) (head_mem x d)
  have eq : plaquette (editLink e u U) x d.val.1 d.val.2 = plaquette U x d.val.1 d.val.2 := by
    unfold plaquette
    rw [fixed _ (by simp [tracePlaquetteLinks]),fixed _ (by simp [tracePlaquetteLinks]),
      fixed _ (by simp [tracePlaquetteLinks]),fixed _ (by simp [tracePlaquetteLinks])]
  have fac (i : S.Index) : channelFactor S x d β i (editLink e u U) = channelFactor S x d β i U := by
    cases i with
    | inl i => simp only [channelFactor,force_away h]
    | inr j => simp only [channelFactor,linkScore,linkRatio,change_away h]
  have paid (i : S.Index) : paidRate S x d β i (editLink e u U) = paidRate S x d β i U := by
    cases i with
    | inl i => simp only [paidRate,channelRead,fac,eq]
    | inr j => simp only [paidRate,channelRate,eq]
  simp only [transferredPrice,paid]

def responseCell (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, transferredPrice S (x + cellOffset d b) d β U) / 16

theorem responseCell_continuous (x : Site l) :
    Continuous (responseCell S β x) :=
  continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun b _ =>
    transferredPrice_continuous S (x + cellOffset d b) d β).div_const _

theorem responseCell_away {x y : Site l} (h : apartCells x y) (d : Directions) (b : Corner)
    (u : g.image) (U : Configuration g l) :
    responseCell S β y (editLink (headLink x d b) u U) = responseCell S β y U :=
  Finset.sum_congr rfl fun d' _ => congrArg (· / 16) (Finset.sum_congr rfl fun b' _ =>
    transferred_away S β _ d' (h d b d' b') u U)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem cell_transfer (hl : 2 ≤ l.val) (x : Site l) {F : Configuration g l → ℝ}
    (hf : Continuous F) (away : ∀ d b u U, F (editLink (headLink x d b) u U) = F U) :
    let μ := wilsonLaw g l β haar
    (∫ U, cellEnergy x U * F U ∂μ) = ∫ U, responseCell S β x U * F U ∂μ := by
  intro μ
  let a (d : Directions) (b : Corner) (U : Configuration g l) :=
    plaqEnergy (x+cellOffset d b) d U * F U
  let c (d : Directions) (b : Corner) (U : Configuration g l) :=
    transferredPrice S (x+cellOffset d b) d β U * F U
  have ha (d b) : Integrable (a d b) μ := ((plaqEnergy_continuous _ _).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hc (d b) : Integrable (c d b) μ := ((transferredPrice_continuous S _ _ β).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp only [cellEnergy,responseCell,Finset.sum_mul,div_mul_eq_mul_div]
  change (∫ U, ∑ d, (∑ b, a d b U) / 16 ∂μ) = (∫ U, ∑ d, (∑ b, c d b U) / 16 ∂μ)
  rw [integral_finsetSum _ fun d _ => (integrable_finsetSum _ fun b _ => ha d b).div_const _,
    integral_finsetSum _ fun d _ => (integrable_finsetSum _ fun b _ => hc d b).div_const _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_div,integral_div,integral_finsetSum _ fun b _ => ha d b,
    integral_finsetSum _ fun b _ => hc d b]
  exact congrArg (· / 16) (Finset.sum_congr rfl fun b _ =>
    price_transfer S _ d haar hl β hf (away d b))

def centeredResponse (μ : Measure (Configuration g l)) (x : Site l) (U : Configuration g l) :=
  responseCell S β x U - ∫ V, responseCell S β x V ∂μ

private theorem centered_transfer (hl : 2 ≤ l.val) (x : Site l) {F : Configuration g l → ℝ}
    (hf : Continuous F) (away : ∀ d b u U, F (editLink (headLink x d b) u U) = F U) :
    let μ := wilsonLaw g l β haar
    (∫ U, centeredCell μ x U * F U ∂μ) = ∫ U, centeredResponse S β μ x U * F U ∂μ := by
  intro μ
  have eq : (∫ U, cellEnergy x U ∂μ) = ∫ U, responseCell S β x U ∂μ := by
    simpa only [mul_one] using cell_transfer S β haar hl x (F := fun _ => 1)
      continuous_const (fun _ _ _ _ => rfl)
  have hi {f : Configuration g l → ℝ} (h : Continuous f) :
      Integrable (fun U => f U * F U) μ :=
    (h.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [centeredCell,centeredResponse,sub_mul,eq]
  rw [integral_sub (hi (cellEnergy_continuous x)) (hi continuous_const),
    integral_sub (hi (responseCell_continuous S β x)) (hi continuous_const),
    cell_transfer S β haar hl x hf away]

theorem pair_transfer (hl : 2 ≤ l.val) {x y : Site l} (h : apartCells x y) :
    let μ := wilsonLaw g l β haar
    cellPair μ x y =
      ∫ U, centeredResponse S β μ x U * centeredResponse S β μ y U ∂μ := by
  intro μ
  have h₁ (d b u U) : centeredCell μ y (editLink (headLink x d b) u U) = centeredCell μ y U := by
    unfold centeredCell
    rw [cellEnergy_edit_away (head_away h d b)]
  have sym : apartCells y x := fun d b d' b' => (h d' b' d b).symm
  have h₂ (d b u U) : centeredResponse S β μ x (editLink (headLink y d b) u U) =
      centeredResponse S β μ x U := by
    unfold centeredResponse
    rw [responseCell_away S β sym]
  have hc : Continuous (centeredResponse S β μ x) :=
    (responseCell_continuous S β x).sub continuous_const
  unfold cellPair
  rw [centered_transfer S β haar hl x (centeredCell_continuous μ y) h₁]
  simp_rw [mul_comm (centeredResponse S β _ x _)]
  exact centered_transfer S β haar hl y hc h₂

private theorem link_band {z : Site l × Axis} {p : Site l × Directions}
    (h : p ∈ incidentFaces z) :
    ∃ a : ℕ, a ≤ 1 ∧ z.1 timeAxis = p.1 timeAxis + a := by
  have h' := (Finset.mem_filter.mp h).2
  simp only [tracePlaquetteLinks,Finset.mem_insert,Finset.mem_singleton] at h'
  have step (i : Axis) : ∃ a : ℕ, a ≤ 1 ∧
      (p.1 + Pi.single i 1 : Site l) timeAxis = p.1 timeAxis + a := by
    by_cases e : timeAxis = i
    · subst i; exact ⟨1,le_rfl,by simp⟩
    · exact ⟨0,by decide,by simp [e]⟩
  rcases h' with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by simp⟩
  · exact step _
  · exact step _
  · exact ⟨0,by decide,by simp⟩

private theorem corner_band (d : Directions) (b : Corner) :
    ∃ a : ℕ, a ≤ 1 ∧ cellOffset (l := l) d b timeAxis = (a : ZMod l.val) := by
  unfold cellOffset
  split_ifs
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨1,by decide,by simp⟩
  · exact ⟨0,by decide,by simp⟩

theorem axial_apart {n : ℕ} (hn : 3 ≤ n) (hl : n+2 < l.val) :
    apartCells (tsite l n) 0 := by
  intro d b f c
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨i,hi,ei⟩ := link_band h₁
  obtain ⟨j,hj,ej⟩ := link_band h₂
  obtain ⟨r,hr,er⟩ := corner_band (l := l) d b
  obtain ⟨s,hs,es⟩ := corner_band (l := l) f c
  simp only [headLink,tsite,Pi.add_apply,Pi.single_eq_same,er,es,zero_add] at ei ej
  have eq : ((n+r+j:ℕ) : ZMod l.val) = ((s+i:ℕ) : ZMod l.val) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,ei,ej,add_right_comm]
  have z := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (by omega : n+r+j < l.val),
    ZMod.val_natCast_of_lt (by omega : s+i < l.val)] at z
  omega

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.pair_transfer
#print axioms Foundations.Substitutions.WilsonTick.axial_apart

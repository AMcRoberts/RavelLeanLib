import Foundations.Substitutions.WilsonTick.TorusPlaquetteOrder
import Foundations.Substitutions.WilsonTick.ClusterExchange
import Foundations.Substitutions.WilsonTick.ReturnCutLoss

/-! Temporal gauge on the open strip leaves the periodic seam intact.
Across a temporal plaquette in the strip only the two spatial link
records can carry a disagreement. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open YM YM.Lattice YM.Wilson YM.Next.Foundations Finset
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Quaternion
open TorusPlaquetteOrder

noncomputable section

variable {n : Side} {G : Gauge}

/-- The forest fixes the nonwrapping time links on every spatial line. -/
def continuumTemporalForest (a : Axis) (hn : 2 ≤ n.val) : Forest n where
  depth x := (x a).val
  up x := (x-step a,a)
  head _ := true
  up_end x _ := ⟨fun _ => sub_add_cancel _ _, fun h => by contradiction⟩
  parent_lt x h := by
    have ha : 0 < (x a).val := Nat.pos_of_ne_zero h
    change ((x - step (S := Per n) a) a).val < (x a).val
    rw [prev_val hn x ha]
    omega

theorem continuum_temporal_forest_mem (a : Axis) (hn : 2 ≤ n.val) (e : Edge (Site n)) :
    e ∈ (continuumTemporalForest a hn).T ↔ e.2 = a ∧ (e.1 a).val + 1 < n.val := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    have ht : (x a).val ≠ 0 := (Finset.mem_filter.mp hx).2
    change (x - step a,a) = e at eq
    rw [← eq]
    refine ⟨rfl,?_⟩
    change ((x - step (S := Per n) a) a).val + 1 < n.val
    rw [prev_val hn x (Nat.pos_of_ne_zero ht)]
    have hv := (x a).val_lt
    omega
  · rintro ⟨ha,hw⟩
    let x := e.1 + step a
    have ht : (x a).val ≠ 0 := by
      change ((e.1 + step a : Site n) a).val ≠ 0
      rw [next_val hn, Nat.mod_eq_of_lt hw]
      omega
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,?_⟩
    change (e.1 + step a - step a,a) = e
    exact Prod.ext (add_sub_cancel_right _ _) ha.symm

/-- Every time link read by a plaquette off the temporal seam is
fixed to the identity on both copies. -/
theorem continuum_temporal_face_time_matched
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n)) (openFace : (p.1 a).val + 1 < n.val)
    (U V : Config G n) (e : Edge (Site n)) (he : e ∈ plaquetteSupport p) (time : e.2 = a) :
    fixT (continuumTemporalForest a hn).T U e = fixT (continuumTemporalForest a hn).T V e := by
  have atBase : e.1 a = p.1 a := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
    have ne : p.2.val.1 ≠ p.2.val.2 := p.2.property.ne
    fin_cases j
    · exact congrArg (fun e : Edge (Site n) => e.1 a) h₀
    · change (flink p (1 : Fin 4)).2 = a at time
      rw [h₁] at time
      change p.2.val.2 = a at time
      change (flink p (1 : Fin 4)).1 a = _
      rw [h₁]
      exact next_other _ (by rw [← time]; exact ne.symm)
    · change (flink p (2 : Fin 4)).2 = a at time
      rw [h₂] at time
      change p.2.val.1 = a at time
      change (flink p (2 : Fin 4)).1 a = _
      rw [h₂]
      exact next_other _ (by rw [← time]; exact ne)
    · exact congrArg (fun e : Edge (Site n) => e.1 a) h₃
  have hT : e ∈ (continuumTemporalForest a hn).T :=
    (continuum_temporal_forest_mem a hn e).mpr ⟨time, by rwa [atBase]⟩
  simp [fixT, hT]

/-- Time transport in an interior temporal plaquette has only two
possible active records, at the same spatial link on successive
slices. The forest does not charge any of the time links. -/
theorem continuum_temporal_face_support
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n)) (openFace : (p.1 a).val + 1 < n.val)
    (U V : Config G n) (temporal : p.2.val.1 = a ∨ p.2.val.2 = a) :
    let i := if p.2.val.1 = a then p.2.val.2 else p.2.val.1
    unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p ⊆
      {(p.1,i),(p.1 + step a,i)} := by
  classical
  intro i e he
  have h := (Finset.mem_filter.mp he).1
  have ne : e.2 ≠ a := fun eq => (Finset.mem_filter.mp he).2
    (continuum_temporal_face_time_matched a hn p openFace U V e h eq)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  rcases temporal with ha | ha
  · fin_cases j
    · change (flink p (0 : Fin 4)).2 ≠ a at ne
      rw [h₀] at ne
      exact (ne ha).elim
    · change flink p (1 : Fin 4) ∈ _
      rw [h₁,ha]
      simp [i,ha]
    · change (flink p (2 : Fin 4)).2 ≠ a at ne
      rw [h₂] at ne
      exact (ne ha).elim
    · change flink p (3 : Fin 4) ∈ _
      rw [h₃]
      simp [i,ha]
  · have not : p.2.val.1 ≠ a := ha ▸ p.2.property.ne
    fin_cases j
    · change flink p (0 : Fin 4) ∈ _
      rw [h₀]
      simp [i,not]
    · change (flink p (1 : Fin 4)).2 ≠ a at ne
      rw [h₁] at ne
      exact (ne ha).elim
    · change flink p (2 : Fin 4) ∈ _
      rw [h₂,ha]
      simp [i,not]
    · change (flink p (3 : Fin 4)).2 ≠ a at ne
      rw [h₃] at ne
      exact (ne ha).elim

/-- The spatial direction in a plaquette containing the time axis. -/
def temporalSpatialAxis (a : Axis) (p : Face (Per n)) : Axis :=
  if p.2.val.1 = a then p.2.val.2 else p.2.val.1

/-- The active temporal interaction in axial gauge is precisely the
one-link transition between two successive spatial slices. -/
theorem continuum_temporal_plaquette_price
    (a : Axis) (p : Face (Per n)) (U : Config G n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a)
    (unit : ∀ e ∈ plaquetteSupport p, e.2 = a → U e = 1) :
    let i := temporalSpatialAxis a p
    G.price (faceValue U p) = G.price (U (p.1,i) * (U (p.1 + step a,i))⁻¹) := by
  intro i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
  have read (j : Fin 4) : flink p j ∈ plaquetteSupport p :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold faceValue
  rw [YM.Slice.square_val]
  rcases temporal with h | h
  · have u₀ := unit _ (read 0) (by rw [h₀]; exact h)
    have u₂ := unit _ (read 2) (by rw [h₂]; exact h)
    rw [h₀] at u₀
    rw [h₂] at u₂
    have hi : i = p.2.val.2 := by simp [i, temporalSpatialAxis, h]
    rw [u₀,u₂,hi,← h]
    simp only [one_mul, inv_one, mul_one]
    rw [← G.price_inv (U (p.1, p.2.val.2) * (U (p.1 + step p.2.val.1, p.2.val.2))⁻¹)]
    simp
  · have u₁ := unit _ (read 1) (by rw [h₁]; exact h)
    have u₃ := unit _ (read 3) (by rw [h₃]; exact h)
    rw [h₁] at u₁
    rw [h₃] at u₃
    have ne : p.2.val.1 ≠ a := h ▸ p.2.property.ne
    have hi : i = p.2.val.1 := by simp [i, temporalSpatialAxis, ne]
    rw [u₁,u₃,hi,← h]
    simp

/-- Both colors on the time links are identical after the forest
fix. The two possibilities below are exactly the direct and crossed
pair weights, evaluated on the spatial link of this face. -/
theorem continuum_temporal_plaquette_two_weights
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val + 1 < n.val) (U V : Config G n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a) (β : ℝ)
    (η : Edge (Site n) → Bool) :
    let X := fixT (continuumTemporalForest a hn).T U
    let W := fixT (continuumTemporalForest a hn).T V
    let e := (p.1, temporalSpatialAxis a p)
    let d := (p.1 + step a, temporalSpatialAxis a p)
    pairedPlaquetteWeight β X W p η =
      if η e = η d then
        Real.exp (-β * (G.price (X e * (X d)⁻¹) + G.price (W e * (W d)⁻¹)))
      else Real.exp (-β * (G.price (X e * (W d)⁻¹) + G.price (W e * (X d)⁻¹))) := by
  intro X W e d
  have fixed (c : Edge (Site n) → Bool) (g : Edge (Site n))
      (hg : g ∈ plaquetteSupport p) (time : g.2 = a) : pickReplica X W c g = 1 := by
    have atBase : g.1 a = p.1 a := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨h₀,h₁,h₂,h₃⟩ := flink_vals p
      have ne : p.2.val.1 ≠ p.2.val.2 := p.2.property.ne
      fin_cases j
      · exact congrArg (fun e : Edge (Site n) => e.1 a) h₀
      · change (flink p (1 : Fin 4)).2 = a at time
        rw [h₁] at time
        change p.2.val.2 = a at time
        change (flink p (1 : Fin 4)).1 a = _
        rw [h₁]
        exact next_other _ (by rw [← time]; exact ne.symm)
      · change (flink p (2 : Fin 4)).2 = a at time
        rw [h₂] at time
        change p.2.val.1 = a at time
        change (flink p (2 : Fin 4)).1 a = _
        rw [h₂]
        exact next_other _ (by rw [← time]; exact ne)
      · exact congrArg (fun e : Edge (Site n) => e.1 a) h₃
    have hT : g ∈ (continuumTemporalForest a hn).T :=
      (continuum_temporal_forest_mem a hn g).mpr ⟨time, by rwa [atBase]⟩
    simp [X,W,pickReplica,fixT,hT]
  unfold pairedPlaquetteWeight
  rw [continuum_temporal_plaquette_price a p _ temporal (fixed η),
    continuum_temporal_plaquette_price a p _ temporal (fixed (fun e => !η e))]
  change Real.exp (-β * (G.price (pickReplica X W η e * (pickReplica X W η d)⁻¹) +
    G.price (pickReplica X W (fun e => !η e) e * (pickReplica X W (fun e => !η e) d)⁻¹))) = _
  cases h : η e <;> cases h' : η d <;> simp [pickReplica, h,h',add_comm]


/-- The common weight of an interior temporal plaquette is exactly
the minimum of its two spatial-link transition weights. Thus its
common part is computed locally, with no full-slice action in the
minimum. -/
theorem continuum_temporal_plaquette_common_local
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val + 1 < n.val) (U V : Config G n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a) (β : ℝ) :
    let X := fixT (continuumTemporalForest a hn).T U
    let W := fixT (continuumTemporalForest a hn).T V
    let e := (p.1, temporalSpatialAxis a p)
    let d := (p.1 + step a, temporalSpatialAxis a p)
    pairedPlaquetteCommon β X W p =
      min (Real.exp (-β * (G.price (X e * (X d)⁻¹) + G.price (W e * (W d)⁻¹))))
          (Real.exp (-β * (G.price (X e * (W d)⁻¹) + G.price (W e * (X d)⁻¹)))) := by
  classical
  intro X W e d
  have dist : e ≠ d := by
    intro h
    have he : p.1 = p.1 + step a := congrArg Prod.fst h
    have hzero : (step a : Site n) = 0 := by
      have he' : p.1 + step a = p.1 + 0 := by simpa using he.symm
      exact add_left_cancel he'
    exact step_ne_zero hn a hzero
  let direct := Real.exp (-β * (G.price (X e * (X d)⁻¹) + G.price (W e * (W d)⁻¹)))
  let crossed := Real.exp (-β * (G.price (X e * (W d)⁻¹) + G.price (W e * (X d)⁻¹)))
  have row (η : Edge (Site n) → Bool) :
      pairedPlaquetteWeight β X W p η = if η e = η d then direct else crossed :=
    continuum_temporal_plaquette_two_weights a hn p openFace U V temporal β η
  change pairedPlaquetteCommon β X W p = min direct crossed
  apply le_antisymm
  · apply le_min
    · have h := paired_common_le β X W p (fun _ => false)
      rw [row, if_pos rfl] at h
      exact h
    · let η := fun g : Edge (Site n) => decide (g = e)
      have h := paired_common_le β X W p η
      have ne : η e ≠ η d := by simp [η,dist.symm]
      rw [row, if_neg ne] at h
      exact h
  · unfold pairedPlaquetteCommon
    apply Finset.le_inf'
    intro η _
    rw [row]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _


private theorem local_transition_price (u v : SUtwo.El) :
    SUtwo.price (u * v⁻¹) = 1 - inner ℝ (lift u : ℍ[ℝ]) (lift v : ℍ[ℝ]) := by
  have h := price_Φ (lift (u * v⁻¹))
  rw [Φ_lift, lift_mul, lift_inv] at h
  rw [Quaternion.inner_def]
  exact h

/-- The difference between crossed and direct temporal plaquette
actions is the inner product of just two spatial-link discrepancies.
This is the per-link term of the full-slice seam identity. -/
theorem continuum_temporal_local_contact (x w y z : SUtwo.El) :
    SUtwo.price (x*z⁻¹) + SUtwo.price (w*y⁻¹) -
      (SUtwo.price (x*y⁻¹) + SUtwo.price (w*z⁻¹)) =
    inner ℝ ((lift x : ℍ[ℝ]) - (lift w : ℍ[ℝ]))
      ((lift y : ℍ[ℝ]) - (lift z : ℍ[ℝ])) := by
  rw [local_transition_price, local_transition_price, local_transition_price, local_transition_price]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- In the direct orientation an interior temporal plaquette has the
exact local retention fraction. Agreement of either spatial link
makes this plaquette inactive, regardless of the rest of the slice. -/
theorem continuum_temporal_plaquette_retained_local
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val + 1 < n.val) (U V : Config SUtwo n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a) (β : ℝ) :
    let X := fixT (continuumTemporalForest a hn).T U
    let W := fixT (continuumTemporalForest a hn).T V
    let e := (p.1, temporalSpatialAxis a p)
    let d := (p.1 + step a, temporalSpatialAxis a p)
    let direct := pairedPlaquetteWeight β X W p (fun _ => false)
    (direct - pairedPlaquetteCommon β X W p) / direct =
      cutRetained (β * inner ℝ ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
        ((lift (X d) : ℍ[ℝ]) - (lift (W d) : ℍ[ℝ]))) := by
  intro X W e d direct
  let r := SUtwo.price (X e * (X d)⁻¹) + SUtwo.price (W e * (W d)⁻¹)
  let s := SUtwo.price (X e * (W d)⁻¹) + SUtwo.price (W e * (X d)⁻¹)
  have hdir : direct = Real.exp (-β*r) := by
    unfold direct
    rw [continuum_temporal_plaquette_two_weights a hn p openFace U V temporal β, if_pos rfl]
  rw [hdir, continuum_temporal_plaquette_common_local a hn p openFace U V temporal β,
    ← continuum_temporal_local_contact]
  change (Real.exp (-β*r) - min (Real.exp (-β*r)) (Real.exp (-β*s))) /
    Real.exp (-β*r) = cutRetained (β*(s-r))
  have fact : Real.exp (-β*s) = Real.exp (-(β*(s-r))) * Real.exp (-β*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [fact]
  rcases le_total 0 (β*(s-r)) with h | h
  · have e := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))
    rw [min_eq_right ((mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans_eq (one_mul _)),
      cutRetained, max_eq_right h]
    field_simp [(Real.exp_pos (-β*r)).ne']
  · have e := Real.one_le_exp_iff.mpr (neg_nonneg.mpr h)
    rw [min_eq_left ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)),
      sub_self, zero_div, cutRetained, max_eq_left h, neg_zero, Real.exp_zero, sub_self]


/-- An axial temporal crossing pays the product of two local
discrepancies. There is no factor from the volume of either slice. -/
theorem continuum_temporal_plaquette_activation_le_local
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val + 1 < n.val) (U V : Config SUtwo n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a) {β : ℝ} (hβ : 0 ≤ β) :
    let X := fixT (continuumTemporalForest a hn).T U
    let W := fixT (continuumTemporalForest a hn).T V
    let e := (p.1, temporalSpatialAxis a p)
    let d := (p.1 + step a, temporalSpatialAxis a p)
    let direct := pairedPlaquetteWeight β X W p (fun _ => false)
    (direct - pairedPlaquetteCommon β X W p) / direct ≤
      β * (‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ *
        ‖(lift (X d) : ℍ[ℝ]) - (lift (W d) : ℍ[ℝ])‖) := by
  intro X W e d direct
  rw [continuum_temporal_plaquette_retained_local a hn p openFace U V temporal β]
  let x : ℍ[ℝ] := (lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])
  let y : ℍ[ℝ] := (lift (X d) : ℍ[ℝ]) - (lift (W d) : ℍ[ℝ])
  change cutRetained (β * inner ℝ x y) ≤ β * (‖x‖ * ‖y‖)
  unfold cutRetained
  have h := Real.add_one_le_exp (-(max 0 (β * inner ℝ x y)))
  refine (show 1 - Real.exp (-(max 0 (β * inner ℝ x y))) ≤ max 0 (β * inner ℝ x y) by
    linarith only [h]).trans ?_
  exact max_le (by positivity)
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hβ)


/-- Away from the time seam, an active step that advances time stays
on the same spatial link column. Branching comes from spatial
contacts, not from the forward temporal successor. -/
theorem continuum_temporal_forward_unique
    (a : Axis) (hn : 2 ≤ n.val) (p : Face (Per n))
    (openFace : (p.1 a).val + 1 < n.val) (U V : Config G n)
    (temporal : p.2.val.1 = a ∨ p.2.val.2 = a)
    (e d : Edge (Site n))
    (he : e ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (hd : d ∈ unmatchedPlaquetteSupport (fixT (continuumTemporalForest a hn).T U)
      (fixT (continuumTemporalForest a hn).T V) p)
    (forward : (e.1 a).val < (d.1 a).val) :
    d = (e.1 + step a,e.2) := by
  let i := temporalSpatialAxis a p
  have su := continuum_temporal_face_support a hn p openFace U V temporal
  have he' : e ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := su he
  have hd' : d ∈ ({(p.1,i),(p.1+step a,i)} : Finset (Edge (Site n))) := su hd
  have stepVal : ((p.1 + step a : Site n) a).val = (p.1 a).val + 1 := by
    rw [next_val hn, Nat.mod_eq_of_lt openFace]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he' hd'
  rcases he' with re | re <;> rcases hd' with rd | rd <;> subst e <;> subst d
  · exact (Nat.lt_irrefl _ forward).elim
  · rfl
  · change ((p.1 + step a : Site n) a).val < (p.1 a).val at forward
    rw [stepVal] at forward
    omega
  · exact (Nat.lt_irrefl _ forward).elim


end
end Foundations.Substitutions.WilsonTick.Orient

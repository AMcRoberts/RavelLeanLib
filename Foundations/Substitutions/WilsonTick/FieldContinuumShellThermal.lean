import Foundations.Substitutions.WilsonTick.FieldContinuumShellConditional
import Foundations.Substitutions.WilsonTick.FrontierMatch
import Foundations.Substitutions.WilsonTick.GaugeSweep

/-! The conditional thermal law on a free interior slice of the open
Wilson history. The two temporal neighbors remain fixed. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

def nextHistoryRow {N : ℕ} (j : Fin N) (room : j.val+1 < N) : Fin N := ⟨j.val+1,room⟩

private theorem history_node_update {X : Type*} {N : ℕ} (p : X)
    (q : Fin N → X) (j : Fin N) (y : X) (i : Fin (N+1)) :
    Fin.cons (α := fun _ => X) p (Function.update q j y) i =
      if i = j.succ then y else Fin.cons (α := fun _ => X) p q i := by
  induction i using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
  | succ i => simp [Function.update_apply]

/-- The recorded spatial links of the native Wilson history in its
temporal frame. Unrecorded slices are filled only outside the history
window. -/
def stationaryHistoryTorusField (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n) : Config SUtwo n :=
  chain a (fun t => ((if h : t.val < N+1 then
    Fin.cons (α := fun _ => Leaf SUtwo a n) p q ⟨t.val,h⟩ else 1),1))

/-- The native history coordinate is the same Wilson link in the
recorded torus window. A refresh changes that one address. -/
theorem stationary_history_torus_field_update (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (inside : j.val+1 < n.val) (e : Tile a n) (u : SUtwo.El) :
    stationaryHistoryTorusField p (Function.update q j (Function.update (q j) e u)) =
      Function.update (stationaryHistoryTorusField p q)
        (plane a ((j.val+1 : ℕ) : Per n) e.1,e.2.val) u := by
  classical
  let t : Per n := (j.val+1 : ℕ)
  have ht : t.val = j.val+1 := ZMod.val_natCast_of_lt inside
  funext l
  obtain ⟨x,d⟩ := l
  by_cases hd : d = a
  · have ne : (x,d) ≠ (plane a t e.1,e.2.val) := fun h =>
      e.2.property ((congrArg Prod.snd h).symm.trans hd)
    subst d
    simp [stationaryHistoryTorusField,chain,Function.update_of_ne ne,t]
  · let z : Tile a n := (drop a x,⟨d,hd⟩)
    have loc : (x,d) = (plane a t e.1,e.2.val) ↔ (x a).val = j.val+1 ∧ z = e := by
      constructor
      · intro h
        have pos : x = plane a t e.1 := congrArg Prod.fst h
        have dir : d = e.2.val := congrArg Prod.snd h
        refine ⟨by rw [pos,plane_pos,ht], Prod.ext ?_ (Subtype.ext dir)⟩
        change drop a x = e.1
        rw [pos,dropped]
      · rintro ⟨v,vz⟩
        have pos : x a = t := by rw [← ZMod.natCast_zmod_val (x a),v]
        have base : drop a x = e.1 := congrArg Prod.fst vz
        have dir : d = e.2.val := congrArg (fun e : Tile a n => e.2.val) vz
        exact Prod.ext (by rw [← plane_from a x,pos,base]) dir
    by_cases hq : (x a).val < N+1
    · let i : Fin (N+1) := ⟨(x a).val,hq⟩
      have read (Q : Fin N → Leaf SUtwo a n) :
          stationaryHistoryTorusField p Q (x,d) =
            Fin.cons (α := fun _ => Leaf SUtwo a n) p Q i z := by
        simp only [stationaryHistoryTorusField,chain,dif_neg hd,dif_pos hq,i,z]
      have recut := history_node_update p q j (Function.update (q j) e u) i
      change _ = Function.update (stationaryHistoryTorusField p q) (plane a t e.1,e.2.val) u (x,d)
      rw [read,recut]
      by_cases hs : i = j.succ
      · rw [if_pos hs]
        have val : (x a).val = j.val+1 := congrArg Fin.val hs
        by_cases he : z = e
        · have eq : (x,d) = (plane a t e.1,e.2.val) := loc.mpr ⟨val,he⟩
          rw [he,Function.update_self,eq,Function.update_self]
        · have ne : (x,d) ≠ (plane a t e.1,e.2.val) := fun h => he (loc.mp h).2
          rw [Function.update_of_ne he,Function.update_of_ne ne,read,hs,Fin.cons_succ]
      · have ne : (x,d) ≠ (plane a t e.1,e.2.val) := fun h => hs (Fin.ext (loc.mp h).1)
        rw [if_neg hs,Function.update_of_ne ne,read]
    · have ne : (x,d) ≠ (plane a t e.1,e.2.val) := fun h => hq (by rw [(loc.mp h).1]; omega)
      change _ = Function.update (stationaryHistoryTorusField p q) (plane a t e.1,e.2.val) u (x,d)
      rw [Function.update_of_ne ne]
      simp only [stationaryHistoryTorusField,chain,dif_neg hd,dif_neg hq]

theorem continuous_stationary_history_torus_field :
    Continuous (fun w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
      stationaryHistoryTorusField w.1 w.2) := by
  apply continuous_pi
  rintro ⟨x,d⟩
  by_cases time : d = a
  · subst d
    simp only [stationaryHistoryTorusField,chain,Pi.one_apply]
    exact continuous_const
  · simp only [stationaryHistoryTorusField,chain,dif_neg time]
    split_ifs with room
    · let i : Fin (N+1) := ⟨(x a).val,room⟩
      have c : Continuous (fun w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) =>
          Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 i) := by
        induction i using Fin.cases with
        | zero => exact continuous_fst
        | succ j => exact (continuous_apply j).comp continuous_snd
      exact (continuous_apply (drop a x,⟨d,time⟩)).comp c
    · exact continuous_const

/-- Editing one nonterminal slice changes just its incoming and
outgoing row weights. The statement also applies to kernels which
can vanish, since no likelihood ratio is taken. -/
private theorem history_replace_middle_slice {X : Type*} {N : ℕ}
    (K : X → X → ℝ) (p : X) (q : Fin N → X) (j : Fin N) (room : j.val+1 < N) (y : X) :
    let prior := Fin.cons (α := fun _ => X) p q j.castSucc
    let next := q (nextHistoryRow j room)
    wilsonHistoryDensity K p (Function.update q j y) * (K prior (q j)*K (q j) next) =
      wilsonHistoryDensity K p q * (K prior y*K y next) := by
  classical
  intro prior next
  let j' := nextHistoryRow j room
  let rest : Finset (Fin N) := (Finset.univ.erase j).erase j'
  let w := fun k : Fin N => K (Fin.cons (α := fun _ => X) p q k.castSucc)
    (Fin.cons (α := fun _ => X) p q k.succ)
  let w' := fun k : Fin N => K (Fin.cons (α := fun _ => X) p (Function.update q j y) k.castSucc)
    (Fin.cons (α := fun _ => X) p (Function.update q j y) k.succ)
  have ne : j' ≠ j := by
    intro e
    have z := congrArg Fin.val e
    dsimp [j',nextHistoryRow] at z
    omega
  have adj : j'.castSucc = j.succ := Fin.ext rfl
  have e (k : Fin N) (hk : k ∈ rest) : w' k = w k := by
    have ne₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have ne₁ := Finset.ne_of_mem_erase hk
    have t₀ : k.castSucc ≠ j.succ := fun z => ne₁ (Fin.ext (congrArg (fun f : Fin (N+1) => f.val) z))
    have t₁ : k.succ ≠ j.succ := fun z => ne₀ (Fin.ext (by
      have v := congrArg Fin.val z
      simp only [Fin.val_succ] at v
      omega))
    unfold w' w
    rw [history_node_update,history_node_update,if_neg t₀,if_neg t₁]
  have r : (∏ k ∈ rest, w' k) = ∏ k ∈ rest, w k := Finset.prod_congr rfl e
  have split (f : Fin N → ℝ) :
      (∏ k : Fin N, f k) = (∏ k ∈ rest, f k)*(f j*f j') := by
    have a := Finset.prod_erase_mul (Finset.univ : Finset (Fin N)) f (Finset.mem_univ j)
    have b := Finset.prod_erase_mul ((Finset.univ : Finset (Fin N)).erase j) f
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j'⟩)
    rw [← a,← b]
    unfold rest
    ring
  have atj : w j = K prior (q j) := rfl
  have atj' : w j' = K (q j) next := by unfold w next; rw [adj]; rfl
  have atupd : w' j = K prior y := by
    have ne₀ : j.castSucc ≠ j.succ := by
      intro e
      have h := congrArg Fin.val e
      simp only [Fin.val_castSucc,Fin.val_succ] at h
      omega
    unfold w' prior
    rw [history_node_update,history_node_update,if_neg ne₀,if_pos rfl]
  have atupd' : w' j' = K y next := by
    have ne₁ : j'.succ ≠ j.succ := fun h => ne (Fin.succ_inj.mp h)
    unfold w' next
    rw [history_node_update,history_node_update,if_neg ne₁,if_pos adj]
    rfl
  change (∏ k, w' k) * _ = (∏ k, w k) * _
  rw [split w',split w,r,atj,atj',atupd,atupd']
  ring

private def middleWilsonAction (X Y Z : Leaf SUtwo a n) : ℝ :=
  potential a Y + transition a X Y 1 + transition a Y Z 1

private theorem temporal_rows_middle_factor {β : ℝ} (hβ : 0 ≤ β)
    (X Y Z : Leaf SUtwo a n) :
    let ν := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top ν k
    temporalRow β X Y * temporalRow β Y Z =
      (h Z * Real.exp (-β*((potential a X+potential a Z)/2)) /
        ((lam ν k)^2*h X)) * Real.exp (-β*middleWilsonAction X Y Z) := by
  intro ν k h
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  rw [temporal_row_ground_density,temporal_row_ground_density]
  unfold rowDensity
  rw [G.eigen X,G.eigen Y]
  dsimp only
  rw [open_wilson_slab_weight,open_wilson_slab_weight]
  let b := Real.exp (-β * openWilsonSlabAction X Y)
  let c := Real.exp (-β * openWilsonSlabAction Y Z)
  have expo : b*c = Real.exp (-β*((potential a X+potential a Z)/2)) *
      Real.exp (-β*middleWilsonAction X Y Z) := by
    unfold b c
    rw [← Real.exp_add,← Real.exp_add]
    unfold openWilsonSlabAction middleWilsonAction
    congr 1
    ring
  change (b*h Y/(lam ν k*h X))*(c*h Z/(lam ν k*h Y)) = _
  calc
    _ = (h Z/((lam ν k)^2*h X))*(b*c) := by
      have hy : h Y ≠ 0 := (G.weight.pos Y).ne'
      simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
      calc
        _ = h Y*(h Y)⁻¹ * (h Z*((lam ν k)⁻¹*(lam ν k)⁻¹*(h X)⁻¹))*(b*c) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hy,one_mul]; ring
    _ = _ := by rw [expo]; ring

/-- The native history density on a free nonterminal slice has the
true Wilson two-neighbor Gibbs weight. The vacuum eigenfunction
factors telescope through the updated slice. -/
theorem wilson_middle_slice_gibbs_density {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (y : Leaf SUtwo a n) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    wilsonHistoryDensity (temporalRow β) p (Function.update q j y) =
      wilsonHistoryDensity (temporalRow β) p q *
        Real.exp (-β*(middleWilsonAction X y Z-middleWilsonAction X (q j) Z)) := by
  intro X Z
  let d := wilsonHistoryDensity (N := N) (temporalRow β) p
  let ν := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top ν k
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let C := h Z * Real.exp (-β*((potential a X+potential a Z)/2)) / ((lam ν k)^2*h X)
  let A := middleWilsonAction X (q j) Z
  let B := middleWilsonAction X y Z
  have fact := history_replace_middle_slice (temporalRow β) p q j room y
  change d (Function.update q j y)*(temporalRow β X (q j)*temporalRow β (q j) Z) =
    d q*(temporalRow β X y*temporalRow β y Z) at fact
  rw [temporal_rows_middle_factor hβ,temporal_rows_middle_factor hβ] at fact
  change d (Function.update q j y)*(C*Real.exp (-β*A)) = d q*(C*Real.exp (-β*B)) at fact
  have cp : 0 < C := div_pos (mul_pos (G.weight.pos _) (Real.exp_pos _))
    (mul_pos (sq_pos_of_pos G.lam_pos) (G.weight.pos _))
  have nz := (mul_pos cp (Real.exp_pos (-β*A))).ne'
  change d (Function.update q j y) = d q*Real.exp (-β*(B-A))
  apply mul_right_cancel₀ nz
  rw [fact,show -β*(B-A) = -β*B - (-β*A) by ring,Real.exp_sub]
  field_simp

/-- A three-slice realization of the local action, used solely to
read the incident plaquettes of a link in the middle slice. -/
def wilsonMiddleWindow (X Y Z : Leaf SUtwo a n) : Config SUtwo n :=
  chain a (fun t => ((if t = 0 then X else if t = 1 then Y else if t = 2 then Z else 1),1))

private theorem wilson_middle_window_energy_difference (hn : 3 ≤ n.val)
    (X Y Z Y' : Leaf SUtwo a n) :
    energy (wilsonMiddleWindow X Y' Z) - energy (wilsonMiddleWindow X Y Z) =
      middleWilsonAction X Y' Z - middleWilsonAction X Y Z := by
  have v0 : (0 : Per n).val = 0 := ZMod.val_zero
  have v1 : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have v2 : (2 : Per n).val = 2 := by
    have e : (2 : Per n) = ((2:ℕ) : Per n) := rfl
    rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have ne₁ : (1 : Per n) ≠ 0 := fun h => by
    have e := congrArg ZMod.val h
    rw [v1,v0] at e
    omega
  have ne₂ : (2 : Per n) ≠ 0 := fun h => by
    have e := congrArg ZMod.val h
    rw [v2,v0] at e
    omega
  have ne₂₁ : (2 : Per n) ≠ 1 := fun h => by
    have e := congrArg ZMod.val h
    rw [v2,v1] at e
    omega
  let leaf (V : Leaf SUtwo a n) (t : Per n) :=
    if t = 0 then X else if t = 1 then V else if t = 2 then Z else 1
  let layer (V : Leaf SUtwo a n) (t : Per n) := potential a (leaf V t) +
    transition a (leaf V t) (leaf V (t+1)) 1
  let D := fun t => layer Y' t - layer Y t
  have at₀ : D 0 = transition a X Y' 1 - transition a X Y 1 := by
    simp only [D,layer,leaf,if_true,zero_add,if_neg ne₁]
    ring
  have at₁ : D 1 = potential a Y' + transition a Y' Z 1 -
      (potential a Y + transition a Y Z 1) := by
    simp only [D,layer,leaf,if_neg ne₁,if_true,one_add_one_eq_two,if_neg ne₂,if_neg ne₂₁]
  have off (t : Per n) (h0 : t ≠ 0) (h1 : t ≠ 1) : D t = 0 := by
    have next : t+1 ≠ 1 := fun h => h0 (add_right_cancel (h.trans (zero_add _).symm))
    simp only [D,layer,leaf,if_neg h0,if_neg h1,if_neg next,sub_self]
  unfold wilsonMiddleWindow
  rw [Slice.total,Slice.total,← Finset.sum_sub_distrib]
  change (∑ t : Per n, D t) = _
  have h : (∑ t : Per n, D t) = D 0 + D 1 := by
    have hs : ({0,1} : Finset (Per n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hs (fun t _ ht => by
      have hs := Finset.mem_insert.not.mp ht
      exact off t (fun h => hs (.inl h)) (fun e => hs (.inr (Finset.mem_singleton.mpr e))))]
    rw [Finset.sum_insert (fun h => ne₁ ((Finset.mem_singleton.mp h).symm)),Finset.sum_singleton]
  rw [h,at₀,at₁]
  unfold middleWilsonAction
  ring

private theorem wilson_middle_window_link_update (one_ne_zero : (1 : Per n) ≠ 0) (X Y Z : Leaf SUtwo a n)
    (e : Tile a n) (u : SUtwo.El) :
    wilsonMiddleWindow X (Function.update Y e u) Z =
      Function.update (wilsonMiddleWindow X Y Z) (plane a 1 e.1,e.2.val) u := by
  classical
  funext l
  rcases l with ⟨x,i⟩
  by_cases hi : i = a
  · have ne : (x,i) ≠ (plane a 1 e.1,e.2.val) := fun h =>
      e.2.property ((congrArg Prod.snd h).symm.trans hi)
    subst i
    simp [wilsonMiddleWindow,chain,ne]
  · have iff_ : (x,i) = (plane a 1 e.1,e.2.val) ↔ x a = 1 ∧ (drop a x, (⟨i,hi⟩ : Flat a)) = e := by
      constructor
      · intro eq
        have ex : x = plane a 1 e.1 := congrArg Prod.fst eq
        refine ⟨by rw [ex,plane_pos],?_⟩
        apply Prod.ext
        · rw [ex,dropped]
        · exact Subtype.ext (congrArg Prod.snd eq)
      · rintro ⟨hp,hd⟩
        apply Prod.ext
        · rw [← hp,← congrArg Prod.fst hd,plane_from]
        · exact congrArg (fun t : Tile a n => t.2.val) hd
    unfold wilsonMiddleWindow
    simp only [chain,dif_neg hi,Function.update_apply,iff_]
    by_cases h : x a = 1 <;> by_cases k : (drop a x,(⟨i,hi⟩ : Flat a)) = e
    all_goals simp [h,k,one_ne_zero]

/-- A free nonterminal link of the original history has the same
conditional density ratio as its actual local Wilson window. -/
theorem wilson_middle_link_gibbs_ratio (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (u : SUtwo.El) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    wilsonHistoryDensity (temporalRow β) p (Function.update q j (Function.update (q j) e u)) *
      bare β W =
    wilsonHistoryDensity (temporalRow β) p q * bare β (Function.update W l u) := by
  intro X Z W l
  rw [wilson_middle_slice_gibbs_density hβ p q j room]
  unfold bare
  rw [show Function.update W l u = wilsonMiddleWindow X (Function.update (q j) e u) Z from
      (wilson_middle_window_link_update (by
        intro h
        have e := congrArg ZMod.val h
        rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)] at e
        omega) X (q j) Z e u).symm]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  have diff := wilson_middle_window_energy_difference hn X (q j) Z (Function.update (q j) e u)
  change energy (wilsonMiddleWindow X (Function.update (q j) e u) Z) - energy W = _ at diff
  rw [← diff]
  ring


/-- Resampling a single free interior link has a uniform conditional
bound on its incident energy above the exact staple minimum. The
bound is pointwise in all other history data. -/
theorem wilson_middle_link_conditional_excess (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
    let Z := q (nextHistoryRow j room)
    let W := wilsonMiddleWindow X (q j) Z
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let d := fun u => wilsonHistoryDensity (temporalRow β) p
      (Function.update q j (Function.update (q j) e u))
    (∫ u, Orient.linkExcess l (Function.update W l u)*d u ∂SUtwo.probHaar) ≤
      (max (2*Radial.K) 2/β) * (∫ u,d u ∂SUtwo.probHaar) := by
  intro X Z W l d
  let B := fun u => bare β (Function.update W l u)
  let g := fun u => Orient.linkExcess l (Function.update W l u)
  let c := wilsonHistoryDensity (temporalRow β) p q / bare β W
  have bW : 0 < bare β W := Real.exp_pos _
  have fact (u) : d u = c*B u := by
    have hh := wilson_middle_link_gibbs_ratio hn hβ.le p q j room e u
    change d u*bare β W = wilsonHistoryDensity (temporalRow β) p q*B u at hh
    apply mul_right_cancel₀ bW.ne'
    rw [hh]
    unfold c
    field_simp [bW.ne']
  have c0 : 0 ≤ c := by
    apply div_nonneg _ bW.le
    unfold wilsonHistoryDensity
    refine Finset.prod_nonneg fun k _ => ?_
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ.le).rowDensity_nonneg
      (temporal_kernel_ground hβ.le).weight _ _
  have gb : Continuous B := (bare_cont β).comp (continuous_const.update l continuous_id)
  have gc : Continuous g := (Orient.link_excess_continuous l).comp
    (continuous_const.update l continuous_id)
  have Zp : 0 < ∫ u, B u ∂SUtwo.probHaar := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (gb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    change 0 < SUtwo.probHaar (Function.support B)
    rw [show Function.support B = Set.univ from
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne',measure_univ]
    exact zero_lt_one
  have cap := Orient.link_excess_mean (show 2 ≤ n.val by omega) hβ l W
  unfold Orient.blockMean at cap
  have num : (∫ V, Orient.linkExcess l (Orient.merge {l} W V)*bare β (Orient.merge {l} W V)
      ∂prior SUtwo n) = ∫ u,g u*B u ∂SUtwo.probHaar := by
    simp_rw [Orient.merge_single]
    exact Orient.link_int l (gc.mul gb)
  have den : Orient.ZB β {l} W = ∫ u,B u ∂SUtwo.probHaar := by
    unfold Orient.ZB
    simp_rw [Orient.merge_single]
    exact Orient.link_int l gb
  rw [num,den] at cap
  have weighted := mul_le_mul_of_nonneg_left ((div_le_iff₀ Zp).mp cap) c0
  change (∫ u,g u*d u ∂SUtwo.probHaar) ≤ _
  simp_rw [fact,show ∀ u, g u*(c*B u) = c*(g u*B u) by intro u; ring,integral_const_mul]
  linarith only [weighted]


/-- The density in a paired history is the product of its original
one-sheet densities. Freezing one sheet leaves the same one-link
Gibbs ratio on the other. -/
theorem paired_history_density_product (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) :
    wilsonHistoryDensity (wilsonDirectPairRow β) p q =
      wilsonHistoryDensity (temporalRow β) p.1 (fun j => (q j).1) *
      wilsonHistoryDensity (temporalRow β) p.2 (fun j => (q j).2) := by
  have node (i : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q i =
        (Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun j => (q j).1) i,
         Fin.cons (α := fun _ => Leaf SUtwo a n) p.2 (fun j => (q j).2) i) := by
    induction i using Fin.cases <;> rfl
  unfold wilsonHistoryDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [node,node]
  rfl

def updateFirstHistoryLink (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (u : SUtwo.El) : Fin N → WilsonSlicePair a n :=
  Function.update q j (Function.update (q j).1 e u, (q j).2)

private theorem update_first_history_link_projections (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (u : SUtwo.El) :
    (fun i => (updateFirstHistoryLink q j e u i).1) =
      Function.update (fun i => (q i).1) j (Function.update (q j).1 e u) ∧
    (fun i => (updateFirstHistoryLink q j e u i).2) = fun i => (q i).2 := by
  constructor <;> funext i <;> by_cases h : i = j <;> simp [updateFirstHistoryLink,h]

private theorem history_link_update_elsewhere (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (j : Fin N) (e : Tile a n) (u : SUtwo.El)
    (v : PinnedLink N a n) (ne : v ≠ (j.succ,e)) :
    pinnedHistoryLink p (updateFirstHistoryLink q j e u) v = pinnedHistoryLink p q v := by
  rcases v with ⟨t,l⟩
  induction t using Fin.cases with
  | zero => rfl
  | succ k =>
    by_cases h : k = j
    · subst k
      have hl : l ≠ e := fun h => ne (by rw [h])
      simp [pinnedHistoryLink,updateFirstHistoryLink,hl]
    · simp [pinnedHistoryLink,updateFirstHistoryLink,h]

private theorem singleton_shell_first_draw (j : Fin N) (e : Tile a n)
    (y : WilsonSlicePair a n × ({v // ¬ wilsonShellInterior ({(j.succ,e)} : Finset
      (PinnedLink N a n)) v} → WilsonPairedLink))
    (u v : SUtwo.El) :
    let R : Finset (PinnedLink N a n) := {(j.succ,e)}
    let w := joinStationaryShell R (fun _ => (1,v),y)
    joinStationaryShell R (fun _ => (u,v),y) = (w.1, updateFirstHistoryLink w.2 j e u) := by
  classical
  intro R w
  let E := Equiv.piEquivPiSubtypeProd (wilsonShellInterior R)
    (fun _ : WilsonFreeHistoryLink N a n => WilsonPairedLink)
  let Q := fun b => (joinStationaryShell R (fun _ => (b,v),y)).2
  have read (b : SUtwo.El) (k : Fin N) (l : Tile a n) :
      ((Q b k).1 l,(Q b k).2 l) = E.symm ((fun _ => (b,v)),y.2) (k,l) := rfl
  have atSite (b : SUtwo.El) : ((Q b j).1 e,(Q b j).2 e) = (b,v) := by
    rw [read]
    have hm : wilsonShellInterior R (j,e) := Finset.mem_singleton_self _
    simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos hm]
  have off (k : Fin N) (l : Tile a n) (ne : (k,l) ≠ (j,e)) :
      ((Q u k).1 l,(Q u k).2 l) = ((Q 1 k).1 l,(Q 1 k).2 l) := by
    have hm : ¬ wilsonShellInterior R (k,l) := fun h => by
      have eq := Finset.mem_singleton.mp h
      have he : l = e := congrArg Prod.snd eq
      exact ne (Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst eq)) he)
    rw [read,read]
    simp only [E,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg hm]
  apply Prod.ext
  · rfl
  · change Q u = updateFirstHistoryLink (Q 1) j e u
    funext k
    by_cases hk : k = j
    · subst k
      simp only [updateFirstHistoryLink,Function.update_self]
      apply Prod.ext
      · funext l
        change (Q u j).1 l = Function.update (Q 1 j).1 e u l
        by_cases hl : l = e
        · subst l
          rw [Function.update_self]
          exact congrArg Prod.fst (atSite u)
        · rw [Function.update_of_ne hl]
          exact congrArg Prod.fst (off j l (fun h => hl (congrArg Prod.snd h)))
      · funext l
        by_cases hl : l = e
        · subst l
          exact (congrArg Prod.snd (atSite u)).trans (congrArg Prod.snd (atSite 1)).symm
        · exact congrArg Prod.snd (off j l (fun h => hl (congrArg Prod.snd h)))
    · simp only [updateFirstHistoryLink,Function.update_of_ne hk]
      apply Prod.ext <;> funext l
      · exact congrArg Prod.fst (off k l (fun h => hk (congrArg Prod.fst h)))
      · exact congrArg Prod.snd (off k l (fun h => hk (congrArg Prod.fst h)))

set_option maxHeartbeats 1300000 in
/-- A pointwise conditional inequality along a genuine free link
holds on the full stationary path. The other replica, both parents,
and all other coordinates retain their original integration weights. -/
theorem wilson_stationary_pair_first_link_fibre_le {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (e : Tile a n) {f g : PairedHistory N a n → ℝ}
    (fb : BM f) (gb : BM g)
    (le : ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n),
      (∫ u, let q' := updateFirstHistoryLink q j e u
        f (p,q')*wilsonHistoryDensity (wilsonDirectPairRow β) p q' ∂SUtwo.probHaar) ≤
      (∫ u, let q' := updateFirstHistoryLink q j e u
        g (p,q')*wilsonHistoryDensity (wilsonDirectPairRow β) p q' ∂SUtwo.probHaar)) :
    (∫ w,f w ∂wilsonStationaryPairPathLaw β N) ≤ ∫ w,g w ∂wilsonStationaryPairPathLaw β N := by
  classical
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let θ := SUtwo.probHaar.prod SUtwo.probHaar
  let R : Finset (PinnedLink N a n) := {(j.succ,e)}
  let _ : DecidablePred (wilsonShellInterior R) := fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))
  let exterior := (ρ.prod ρ).prod (Measure.pi fun _ : {v // ¬ wilsonShellInterior R v} => θ)
  let prior := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : Unique {v // wilsonShellInterior R v} :=
    ⟨⟨(j,e),Finset.mem_singleton_self _⟩,fun v => Subtype.ext (by
      obtain ⟨⟨i,l⟩,hm⟩ := v
      have eq := Finset.mem_singleton.mp hm
      have he : l = e := congrArg Prod.snd eq
      change (i,l) = (j,e)
      exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst eq)) he)⟩
  let _ : Fintype {v // wilsonShellInterior R v} := Subtype.fintype _
  let E := (MeasurableEquiv.funUnique {v // wilsonShellInterior R v} WilsonPairedLink).symm
  let join := fun y (x : WilsonPairedLink) => joinStationaryShell R (E x,y)
  have fetch : MeasurePreserving E.symm (Measure.pi fun _ : {v // wilsonShellInterior R v} => θ) θ :=
    measurePreserving_eval (fun _ : {v // wilsonShellInterior R v} => θ) default
  have split : MeasurePreserving (Function.uncurry join) (exterior.prod θ) prior :=
    (join_stationary_shell_preserving R (ρ.prod ρ)).comp
      ((fetch.symm.prod
        (MeasurePreserving.id exterior)).comp Measure.measurePreserving_swap)
  let d := fun w : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have convertLaw {h : PairedHistory N a n → ℝ} (hb : BM h) :
      (∫ w,h w ∂wilsonStationaryPairPathLaw β N) =
        ∫ y, ∫ v, ∫ u, h (join y (u,v))*d (join y (u,v)) ∂SUtwo.probHaar ∂SUtwo.probHaar ∂exterior := by
    have hb' := db.mul hb
    rw [wilson_stationary_pair_path_integral hβ hb]
    change (∫ p, ∫ q,d (p,q)*h (p,q) ∂Measure.pi (fun _ : Fin N => ν.prod ν) ∂ρ.prod ρ) = _
    have sm : AEStronglyMeasurable (fun w => d w*h w) ((exterior.prod θ).map (Function.uncurry join)) :=
      hb'.1.aestronglyMeasurable
    have eq : (∫ y, d (Function.uncurry join y)*h (Function.uncurry join y) ∂exterior.prod θ) =
        ∫ w,d w*h w ∂prior := by
      rw [← integral_map split.measurable.aemeasurable sm,split.map_eq]
    rw [← integral_prod _ (hb'.int (μ := prior)), ← eq]
    rw [integral_prod _ (Replica.bm_comp hb' split.measurable).int]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have b : BM (fun x => d (join y x)*h (join y x)) :=
      Replica.bm_comp hb' (split.measurable.comp (measurable_const.prodMk measurable_id))
    change (∫ x,d (join y x)*h (join y x) ∂θ) = _
    rw [integral_prod_symm _ b.int]
    simp_rw [mul_comm (d (join y _))]
  rw [convertLaw fb,convertLaw gb]
  have outerInt {h : PairedHistory N a n → ℝ} (hb : BM h) :
      Integrable (fun y => ∫ v, ∫ u, h (join y (u,v))*d (join y (u,v))
        ∂SUtwo.probHaar ∂SUtwo.probHaar) exterior := by
    have hI : Integrable (fun y => ∫ x,h (join y x)*d (join y x) ∂θ) exterior :=
      (Replica.bm_comp (hb.mul db) split.measurable).int.integral_prod_left
    refine hI.congr (Eventually.of_forall fun y => ?_)
    have b : BM (fun x => h (join y x)*d (join y x)) :=
      Replica.bm_comp (hb.mul db) (split.measurable.comp (measurable_const.prodMk measurable_id))
    exact integral_prod_symm _ b.int
  refine integral_mono (outerInt fb) (outerInt gb) fun y => ?_
  have innerInt {h : PairedHistory N a n → ℝ} (hb : BM h) :
      Integrable (fun v => ∫ u,h (join y (u,v))*d (join y (u,v)) ∂SUtwo.probHaar) SUtwo.probHaar :=
    ((Replica.bm_comp (hb.mul db) (split.measurable.comp (measurable_const.prodMk measurable_id))).int
      (μ := θ)).integral_prod_right
  refine integral_mono (innerInt fb) (innerInt gb) fun v => ?_
  let w := join y (1,v)
  have read (u) : join y (u,v) = (w.1,updateFirstHistoryLink w.2 j e u) :=
    singleton_shell_first_draw j e y u v
  simp_rw [read]
  exact le w.1 w.2

/-- The genuine three-slice configuration around a free link of the
first sheet. It uses the original two neighboring rows. -/
def firstHistoryMiddleWindow (j : Fin N) (room : j.val+1 < N)
    (w : PairedHistory N a n) : Config SUtwo n :=
  wilsonMiddleWindow (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 j.castSucc).1
    (w.2 j).1 (w.2 (nextHistoryRow j room)).1

private theorem continuous_firstHistoryMiddleWindow (j : Fin N) (room : j.val+1 < N) :
    Continuous (firstHistoryMiddleWindow (a := a) (n := n) j room) := by
  have node (i : Fin (N+1)) : Continuous (fun w : PairedHistory N a n =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i) := by
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  apply continuous_pi
  rintro ⟨x,d⟩
  by_cases h : d = a
  · simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_pos h,Pi.one_apply]
    exact continuous_const
  · simp only [firstHistoryMiddleWindow,wilsonMiddleWindow,chain,dif_neg h]
    split_ifs
    · exact (continuous_apply _).comp (node j.castSucc).fst
    · exact (continuous_apply _).comp (node j.succ).fst
    · exact (continuous_apply _).comp (node (nextHistoryRow j room).succ).fst
    · exact continuous_const

theorem first_history_middle_window_continuous (j : Fin N) (room : j.val+1 < N) :
    Continuous (firstHistoryMiddleWindow (a := a) (n := n) j room) :=
  continuous_firstHistoryMiddleWindow j room

theorem first_history_middle_window_link (hn : 2 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (w : PairedHistory N a n) :
    firstHistoryMiddleWindow j room w (plane a 1 e.1,e.2.val) = (w.2 j).1 e := by
  have ne : (1 : Per n) ≠ 0 := by
    intro h
    have z := congrArg ZMod.val h
    rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)] at z
    omega
  unfold firstHistoryMiddleWindow wilsonMiddleWindow
  rw [chain_space]
  simp only [if_neg ne,if_true,Prod.eta]

private theorem first_history_middle_window_update (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (u : SUtwo.El)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    firstHistoryMiddleWindow j room (p,updateFirstHistoryLink q j e u) =
      Function.update (firstHistoryMiddleWindow j room (p,q)) (plane a 1 e.1,e.2.val) u := by
  classical
  let q₁ := fun k => (q k).1
  let edit := Function.update q₁ j (Function.update (q j).1 e u)
  have node (q' : Fin N → WilsonSlicePair a n) (i : Fin (N+1)) :
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q' i).1 =
        Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun k => (q' k).1) i := by
    induction i using Fin.cases <;> rfl
  have proj := (update_first_history_link_projections q j e u).1
  have earlier : j.castSucc ≠ j.succ := fun h => by
    have z := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at z
    omega
  have later : nextHistoryRow j room ≠ j := fun h => by
    have z := congrArg Fin.val h
    dsimp [nextHistoryRow] at z
    omega
  unfold firstHistoryMiddleWindow
  rw [node,node,proj,history_node_update,if_neg earlier]
  have pair (k : Fin N) : (updateFirstHistoryLink q j e u k).1 = edit k := congrFun proj k
  rw [pair,pair]
  simp only [edit,Function.update_self,Function.update_of_ne later]
  exact wilson_middle_window_link_update (by
    intro h
    have z := congrArg ZMod.val h
    rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)] at z
    omega) _ _ _ e u

/-- The three-slice window changes only at the refreshed middle link. -/
theorem first_history_middle_window_pivot_update (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (u : SUtwo.El)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    firstHistoryMiddleWindow j room (p,updateFirstHistoryLink q j e u) =
      Function.update (firstHistoryMiddleWindow j room (p,q)) (plane a 1 e.1,e.2.val) u :=
  first_history_middle_window_update hn j room e u p q

set_option maxHeartbeats 1000000 in
/-- The fast link excess is charged to the mass of the retained law.
The bound is uniform at weak or zero staple strength. The selector
may depend on all history coordinates except the one refreshed. -/
theorem wilson_stationary_retained_link_excess (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    {W : PairedHistory N a n → ℝ} (wb : BM W) (W0 : ∀ w, 0 ≤ W w)
    (frozen : ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) u,
      W (p,updateFirstHistoryLink q j e u) = W (p,q)) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let K := max (2*Radial.K) 2
    (∫ w, W w * Orient.linkExcess l (firstHistoryMiddleWindow j room w) ∂μ) ≤
      (K/β)*(∫ w,W w ∂μ) := by
  intro l μ K
  let E := fun w : PairedHistory N a n => Orient.linkExcess l (firstHistoryMiddleWindow j room w)
  have ec : Continuous E := (Orient.link_excess_continuous l).comp (continuous_firstHistoryMiddleWindow j room)
  obtain ⟨M,hM⟩ := (isCompact_univ.image ec.abs).bddAbove
  have eb : BM E := ⟨ec.measurable,M,fun w => hM ⟨w,Set.mem_univ _,rfl⟩⟩
  rw [← integral_const_mul]
  apply wilson_stationary_pair_first_link_fibre_le hβ.le j e (wb.mul eb) ((BM.const (K/β)).mul wb)
  intro p q
  let d := fun u => wilsonHistoryDensity (temporalRow β) p.1
    (Function.update (fun k => (q k).1) j (Function.update (q j).1 e u))
  let m := wilsonHistoryDensity (temporalRow β) p.2 (fun k => (q k).2)
  let c := W (p,q)*m
  have m0 : 0 ≤ m := by
    unfold m wilsonHistoryDensity
    refine Finset.prod_nonneg fun k _ => ?_
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ.le).rowDensity_nonneg (temporal_kernel_ground hβ.le).weight _ _
  have fact (u) : wilsonHistoryDensity (wilsonDirectPairRow β) p (updateFirstHistoryLink q j e u) =
      d u*m := by
    rw [paired_history_density_product,(update_first_history_link_projections q j e u).1,
      (update_first_history_link_projections q j e u).2]
  have cost (u) : E (p,updateFirstHistoryLink q j e u) =
      Orient.linkExcess l (Function.update (firstHistoryMiddleWindow j room (p,q)) l u) := by
    unfold E
    rw [first_history_middle_window_update hn]
  have source := wilson_middle_link_conditional_excess hn hβ p.1 (fun k => (q k).1) j room e
  have node (i : Fin (N+1)) : Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun k => (q k).1) i =
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q i).1 := by
    induction i using Fin.cases <;> rfl
  simp only [node] at source
  change (∫ u, Orient.linkExcess l (Function.update (firstHistoryMiddleWindow j room (p,q)) l u)*d u
    ∂SUtwo.probHaar) ≤ (K/β)*(∫ u,d u ∂SUtwo.probHaar) at source
  dsimp only
  simp_rw [fact,cost,frozen]
  simp_rw [show ∀ y z : ℝ, W (p,q)*y*(z*m) = c*(y*z) by intro y z; unfold c; ring,
    show ∀ z : ℝ, K/β*W (p,q)*(z*m) = (c*(K/β))*z by intro z; unfold c; ring,
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left source (mul_nonneg (W0 _) m0)).trans_eq (by ring)

/-- The incident plaquette sum splits into the resampling excess and
the minimum fixed by the other links. After weighting by surviving
mass the bound for the excess is still proportional to that mass. -/
theorem wilson_stationary_retained_incident_energy (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    {W : PairedHistory N a n → ℝ} (wb : BM W) (W0 : ∀ w, 0 ≤ W w)
    (frozen : ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) u,
      W (p,updateFirstHistoryLink q j e u) = W (p,q)) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let K := max (2*Radial.K) 2
    let Y := firstHistoryMiddleWindow j room
    β*(∫ w,W w*Orient.fe l (Y w) ∂μ) ≤
      K*(∫ w,W w ∂μ) + β*(∫ w,W w*((Orient.through l).card-‖Orient.sq (Y w) l‖) ∂μ) := by
  intro l μ K Y
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  let excess := fun w : PairedHistory N a n => Orient.linkExcess l (Y w)
  let minimum := fun w : PairedHistory N a n => (Orient.through l).card-‖Orient.sq (Y w) l‖
  have yc : Continuous Y := continuous_firstHistoryMiddleWindow j room
  have ec : Continuous excess := (Orient.link_excess_continuous l).comp yc
  have mc : Continuous minimum := continuous_const.sub (((Orient.sq_cont l).comp yc).norm)
  have bounded {f : PairedHistory N a n → ℝ} (fc : Continuous f) : BM f := by
    obtain ⟨U,hU⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,U,fun w => hU ⟨w,Set.mem_univ _,rfl⟩⟩
  have eq (w : PairedHistory N a n) :
      W w*Orient.fe l (Y w) = W w*excess w+W w*minimum w := by
    dsimp [excess,minimum,Orient.linkExcess]
    ring
  simp_rw [eq]
  rw [integral_add (wb.mul (bounded ec)).int (wb.mul (bounded mc)).int,mul_add]
  have paid := wilson_stationary_retained_link_excess hn hβ j room e wb W0 frozen
  change (∫ w,W w*excess w ∂μ) ≤ (K/β)*(∫ w,W w ∂μ) at paid
  have scaled := mul_le_mul_of_nonneg_left paid hβ.le
  rw [← mul_assoc,mul_div_cancel₀ _ hβ.ne'] at scaled
  exact add_le_add scaled le_rfl

/-- The remaining incident minimum depends on the relative values of
the oriented three-link staples. Each pair of complementary arcs is
read before choosing the refreshed link. -/
theorem wilson_incident_minimum_eq_staple_dispersion (l : Edge (Site n)) (Y : Config SUtwo n) :
    let P := Orient.through l
    let u := fun p => Orient.squat Y p (Orient.pos l p)
    (P.card : ℝ)-‖Orient.sq Y l‖ =
      (∑ p ∈ P, ∑ q ∈ P, ‖u p-u q‖^2) / (2*((P.card : ℝ)+‖Orient.sq Y l‖)) := by
  intro P u
  have pos : 0 < (P.card : ℝ) := by exact_mod_cast (Orient.through_nonempty l).card_pos
  have denom : 0 < 2*((P.card : ℝ)+‖Orient.sq Y l‖) := by positivity
  apply (eq_div_iff denom.ne').2
  have d (p q) : ‖u p-u q‖^2 = 2-2*inner ℝ (u p) (u q) := by
    rw [norm_sub_sq_real,Orient.squat_norm,Orient.squat_norm]
    ring
  have cross : (∑ p ∈ P,∑ q ∈ P, inner ℝ (u p) (u q)) = ‖Orient.sq Y l‖^2 := by
    simp_rw [← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
    rfl
  calc
    _ = 2*(P.card : ℝ)^2-2*‖Orient.sq Y l‖^2 := by ring
    _ = _ := by
      simp_rw [d,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      rw [cross]
      ring

/-- The one-sheet minimum is exactly the sum of Wilson prices of
the closed complementary returns, with the original incident pairs
and their multiplicities. -/
theorem wilson_incident_minimum_eq_complementary_returns (l : Edge (Site n)) (Y : Config SUtwo n) :
    let P := Orient.through l
    let w := fun p q => Orient.complementaryFaceArc p (Orient.pos l p) ++
      reverse (Orient.complementaryFaceArc q (Orient.pos l q))
    (P.card : ℝ)-‖Orient.sq Y l‖ =
      (∑ p ∈ P, ∑ q ∈ P, SUtwo.price (travel Y l.1 (w p q))) / ((P.card : ℝ)+‖Orient.sq Y l‖) := by
  intro P w
  let E := fun p q => SUtwo.price (travel Y l.1 (w p q))
  have sums : (∑ p ∈ P,∑ q ∈ P, ‖Orient.squat Y p (Orient.pos l p)-
      Orient.squat Y q (Orient.pos l q)‖^2) = 2*(∑ p ∈ P,∑ q ∈ P,E p q) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
      Orient.complementary_faces_return_price Y l p q hp hq
  have main := wilson_incident_minimum_eq_staple_dispersion l Y
  change _ = _ / (2*((P.card:ℝ)+‖Orient.sq Y l‖)) at main
  rw [sums] at main
  exact main.trans (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0))

/-- Compare the ordered complementary arcs of the same incident
plaquette in the endpoint frames of the two sheets. -/
def framedStapleArcGap (W V : Config SUtwo n) (l : Edge (Site n))
    (A B C D : SUtwo.El) : ℝ :=
  ∑ p ∈ Orient.through l,
    ‖(Orient.lift A : ℍ[ℝ])*star (Orient.squat W p (Orient.pos l p))*star (Orient.lift B : ℍ[ℝ]) -
      (Orient.lift C : ℍ[ℝ])*star (Orient.squat V p (Orient.pos l p))*star (Orient.lift D : ℍ[ℝ])‖^2

theorem continuous_framed_staple_arc_gap (l : Edge (Site n)) :
    Continuous (fun z : (Config SUtwo n × Config SUtwo n) × (WilsonPairedLink × WilsonPairedLink) =>
      framedStapleArcGap z.1.1 z.1.2 l z.2.1.1 z.2.2.1 z.2.1.2 z.2.2.2) := by
  unfold framedStapleArcGap
  apply continuous_finsetSum
  intro p _
  have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
    continuous_subtype_val.comp Orient.lift_cont
  have starLift : Continuous (fun u : SUtwo.El => star (Orient.lift u : ℍ[ℝ])) := lift.star
  have st := (Orient.squat_cont p (Orient.pos l p)).star
  let T := (Config SUtwo n × Config SUtwo n) × (WilsonPairedLink × WilsonPairedLink)
  have left : Continuous (fun z : T => (Orient.lift z.2.1.1 : ℍ[ℝ]) *
      star (Orient.squat z.1.1 p (Orient.pos l p)) * star (Orient.lift z.2.2.1 : ℍ[ℝ])) :=
    ((lift.comp continuous_snd.fst.fst).mul (st.comp continuous_fst.fst)).mul
      (starLift.comp continuous_snd.snd.fst)
  have right : Continuous (fun z : T => (Orient.lift z.2.1.2 : ℍ[ℝ]) *
      star (Orient.squat z.1.2 p (Orient.pos l p)) * star (Orient.lift z.2.2.2 : ℍ[ℝ])) :=
    ((lift.comp continuous_snd.fst.snd).mul (st.comp continuous_fst.snd)).mul
      (starLift.comp continuous_snd.snd.snd)
  exact (left.sub right).norm.pow 2

private theorem wilson_link_to_staple_arc_sq (W : Config SUtwo n) (l : Edge (Site n))
    (p : Face (Per n)) (hp : p ∈ Orient.through l) :
    ‖(Orient.lift (W l) : ℍ[ℝ])-star (Orient.squat W p (Orient.pos l p))‖^2 =
      2*SUtwo.price (faceValue W p) := by
  have tr := Orient.staple_trace W p (Orient.pos l p)
  rw [Orient.pos_spec l p hp] at tr
  have pair := Orient.pairing_Φ (Orient.lift (W l)) (Orient.squat W p (Orient.pos l p))
    (Orient.staple W p (Orient.pos l p)) (Orient.staple_q W p (Orient.pos l p))
  rw [Orient.Φ_lift,← tr] at pair
  rw [norm_sub_sq_real,Orient.lift_norm,norm_star,Orient.squat_norm,← pair,Orient.price_ntr,Orient.ntr]
  ring

/-- Every complementary arc gives a comparison of the two framed
links. Summing over actual incidences pays the discrepancy by the
two incident energies and the difference of the three-link arcs.
The denominator is the incidence count, valid at zero staple strength. -/
theorem wilson_framed_link_chord_le_incident_arcs (W V : Config SUtwo n)
    (l : Edge (Site n)) (A B C D : SUtwo.El) :
    (Orient.through l).card * (returnChord (A*W l*B⁻¹) (C*V l*D⁻¹))^2 ≤
      6*(Orient.fe l W+Orient.fe l V)+3*framedStapleArcGap W V l A B C D := by
  let x := (Orient.lift (A*W l*B⁻¹) : ℍ[ℝ])
  let y := (Orient.lift (C*V l*D⁻¹) : ℍ[ℝ])
  let first := fun p => (Orient.lift A : ℍ[ℝ])*star (Orient.squat W p (Orient.pos l p))*star (Orient.lift B : ℍ[ℝ])
  let second := fun p => (Orient.lift C : ℍ[ℝ])*star (Orient.squat V p (Orient.pos l p))*star (Orient.lift D : ℍ[ℝ])
  have inFrame (U : Config SUtwo n) (a' b' : SUtwo.El) (p : Face (Per n)) (hp : p ∈ Orient.through l) :
      ‖(Orient.lift (a'*U l*b'⁻¹) : ℍ[ℝ])-
          (Orient.lift a' : ℍ[ℝ])*star (Orient.squat U p (Orient.pos l p))*star (Orient.lift b' : ℍ[ℝ])‖^2 =
        2*SUtwo.price (faceValue U p) := by
    rw [Orient.lift_mul,Orient.lift_mul,Orient.lift_inv,← sub_mul,← mul_sub]
    simpa only [norm_mul,Orient.lift_norm,norm_star,one_mul,mul_one] using wilson_link_to_staple_arc_sq U l p hp
  have bound (p : Face (Per n)) (hp : p ∈ Orient.through l) :
      ‖x-y‖^2 ≤ 6*SUtwo.price (faceValue W p)+6*SUtwo.price (faceValue V p)+3*‖first p-second p‖^2 := by
    have t := (dist_triangle x (first p) y).trans (add_le_add le_rfl (dist_triangle (first p) (second p) y))
    simp only [dist_eq_norm,norm_sub_rev (second p) y] at t
    have sq := pow_le_pow_left₀ (norm_nonneg _) t 2
    have l1 : ‖x-first p‖^2 = 2*SUtwo.price (faceValue W p) := inFrame W A B p hp
    have l2 : ‖y-second p‖^2 = 2*SUtwo.price (faceValue V p) := inFrame V C D p hp
    nlinarith only [sq,l1,l2,sq_nonneg (‖x-first p‖-‖first p-second p‖),
      sq_nonneg (‖x-first p‖-‖y-second p‖),sq_nonneg (‖first p-second p‖-‖y-second p‖)]
  change (Orient.through l).card*‖x-y‖^2 ≤ _
  calc
    _ = ∑ p ∈ Orient.through l, ‖x-y‖^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum (fun p hp => bound p hp)).trans_eq (by
      unfold Orient.fe framedStapleArcGap
      simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
      ring)

/-- Exchange the two actual replicas at every slice, including both
original parents. -/
def swapPairedHistory (w : PairedHistory N a n) : PairedHistory N a n :=
  (w.1.swap,fun j => (w.2 j).swap)

private theorem swap_paired_history_involutive :
    Function.Involutive (swapPairedHistory (a := a) (n := n) (N := N)) := by
  intro w
  cases w
  rfl

private theorem swap_paired_history_measurable :
    Measurable (swapPairedHistory (a := a) (n := n) (N := N)) :=
  (measurable_swap.comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun j => measurable_swap.comp ((measurable_pi_apply j).comp measurable_snd))

private theorem wilson_stationary_pair_swap_integral {β : ℝ} (hβ : 0 ≤ β)
    {F : PairedHistory N a n → ℝ} (Fb : BM F) :
    (∫ w,F (swapPairedHistory w) ∂wilsonStationaryPairPathLaw β N) =
      ∫ w,F w ∂wilsonStationaryPairPathLaw β N := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let prior := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let d := fun w : PairedHistory N a n => wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have pres : MeasurePreserving (swapPairedHistory (a := a) (n := n) (N := N)) prior prior :=
    (Measure.measurePreserving_swap (μ := ρ) (ν := ρ)).prod
      (measurePreserving_pi _ _ fun _ => Measure.measurePreserving_swap (μ := ν) (ν := ν))
  have fix (w : PairedHistory N a n) : d (swapPairedHistory w) = d w := by
    dsimp only [d,swapPairedHistory,Prod.swap]
    rw [paired_history_density_product,paired_history_density_product,mul_comm]
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have Fb' := Replica.bm_comp Fb (swap_paired_history_measurable (a := a) (n := n) (N := N))
  rw [wilson_stationary_pair_path_integral hβ Fb',wilson_stationary_pair_path_integral hβ Fb]
  change (∫ p,∫ q,d (p,q)*F (swapPairedHistory (p,q)) ∂Measure.pi (fun _ : Fin N => ν.prod ν) ∂ρ.prod ρ) =
    ∫ p,∫ q,d (p,q)*F (p,q) ∂Measure.pi (fun _ : Fin N => ν.prod ν) ∂ρ.prod ρ
  rw [← integral_prod _ ((db.mul Fb').int (μ := prior)),← integral_prod _ ((db.mul Fb).int (μ := prior))]
  have eq (w : PairedHistory N a n) : d w*F (swapPairedHistory w) =
      d (swapPairedHistory w)*F (swapPairedHistory w) := by rw [fix]
  simp_rw [eq]
  have hh : AEStronglyMeasurable (fun w => d w*F w) (prior.map swapPairedHistory) :=
    (db.mul Fb).1.aestronglyMeasurable
  rw [← integral_map pres.measurable.aemeasurable hh,pres.map_eq]

theorem wilson_stationary_pair_swap_mean {β : ℝ} (hβ : 0 ≤ β)
    {F : PairedHistory N a n → ℝ} (Fb : BM F) :
    (∫ w,F (swapPairedHistory w) ∂wilsonStationaryPairPathLaw β N) =
      ∫ w,F w ∂wilsonStationaryPairPathLaw β N :=
  wilson_stationary_pair_swap_integral hβ Fb

/-- Both incident energies have the same retained-mass normalization.
The slow term is the sum of the two exact conditional minima. -/
theorem wilson_stationary_retained_pair_incident_energy (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    {W : PairedHistory N a n → ℝ} (wb : BM W) (W0 : ∀ w, 0 ≤ W w)
    (left : ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) u,
      W (p,updateFirstHistoryLink q j e u) = W (p,q))
    (right : ∀ (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) u,
      W (swapPairedHistory (p,updateFirstHistoryLink q j e u)) = W (swapPairedHistory (p,q))) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let K := max (2*Radial.K) 2
    let Y := firstHistoryMiddleWindow j room
    let E := fun w => Orient.fe l (Y w) + Orient.fe l (Y (swapPairedHistory w))
    let D := fun w => ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
      ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
    β*(∫ w,W w*E w ∂μ) ≤ 2*K*(∫ w,W w ∂μ)+β*(∫ w,W w*D w ∂μ) := by
  intro l μ K Y E D
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  let d := fun w : PairedHistory N a n => (Orient.through l).card - ‖Orient.sq (Y w) l‖
  let f := fun w : PairedHistory N a n => Orient.fe l (Y w)
  have yc : Continuous Y := continuous_firstHistoryMiddleWindow j room
  have fc : Continuous f := (continuous_finsetSum _ (fun _ _ => Orient.face_cont _)).comp yc
  have dc : Continuous d := continuous_const.sub (((Orient.sq_cont l).comp yc).norm)
  have bounded {g : PairedHistory N a n → ℝ} (gc : Continuous g) : BM g := by
    obtain ⟨U,hU⟩ := (isCompact_univ.image gc.abs).bddAbove
    exact ⟨gc.measurable,U,fun w => hU ⟨w,Set.mem_univ _,rfl⟩⟩
  have fb := bounded fc
  have db := bounded dc
  let T := swapPairedHistory (a := a) (n := n) (N := N)
  have tm : Measurable T := swap_paired_history_measurable
  have leftPaid := wilson_stationary_retained_incident_energy hn hβ j room e wb W0 left
  have b := wilson_stationary_retained_incident_energy hn hβ j room e (Replica.bm_comp wb tm)
    (fun w => W0 (T w)) right
  change β*(∫ w,W (T w)*f w ∂μ) ≤ K*(∫ w,W (T w) ∂μ)+β*(∫ w,W (T w)*d w ∂μ) at b
  have transfer {g : PairedHistory N a n → ℝ} (gb : BM g) :
      (∫ w,W (T w)*g w ∂μ) = ∫ w,W w*g (T w) ∂μ := by
    have h := wilson_stationary_pair_swap_integral hβ.le (wb.mul (Replica.bm_comp gb tm))
    change (∫ w,W (T w)*g (T (T w)) ∂μ) = _ at h
    simp_rw [show ∀ w,T (T w) = w from swap_paired_history_involutive] at h
    exact h
  rw [transfer fb,transfer db,wilson_stationary_pair_swap_integral hβ.le wb] at b
  change β*(∫ w,W w*(f w+f (T w)) ∂μ) ≤ _+β*(∫ w,W w*(d w+d (T w)) ∂μ)
  simp_rw [mul_add,integral_add (wb.mul fb).int (wb.mul (Replica.bm_comp fb tm)).int,
    integral_add (wb.mul db).int (wb.mul (Replica.bm_comp db tm)).int,mul_add]
  linarith only [leftPaid,b]

private theorem pinned_link_swap_paired_history (w : PairedHistory N a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (swapPairedHistory w).1 (swapPairedHistory w).2 v =
      (pinnedHistoryLink w.1 w.2 v).swap := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases <;> rfl

/-- A link outside the earlier recorded cut data is refreshed under
the genuine surviving odds weight, including when the current frame
holds that link. -/
theorem wilson_ordered_exchange_fresh_link_incident_energy (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 0 < β) (R : ℕ → Finset (PinnedLink N a n))
    (U : ∀ r, ShellInteriorField (R r) → Thread SUtwo a n) (Um : ∀ r, Measurable (U r))
    (k : ℕ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (fresh : ∀ r < k, (j.succ,e) ∉ pinnedContourGrow (R r)) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (U r) w)|
    let Y := firstHistoryMiddleWindow j room
    let E := fun w => Orient.fe l (Y w) + Orient.fe l (Y (swapPairedHistory w))
    let D := fun w => ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
      ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
    β*(∫ w,W w*E w ∂μ) ≤ 2*max (2*Radial.K) 2*(∫ w,W w ∂μ)+β*(∫ w,W w*D w ∂μ) := by
  classical
  intro l μ W Y E D
  let Q := fun r (w : PairedHistory N a n) => |contourOdds (selectedShellLogAction β (R r) (U r) w)|
  have q0 (r w) : 0 ≤ Q r w := abs_nonneg _
  have q1 (r w) : Q r w ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
  have w0 (w) : 0 ≤ W w := Finset.prod_nonneg fun r _ => q0 r w
  have wb : BM W := by
    refine ⟨Finset.measurable_prod _ (fun r _ => (continuous_contourOdds.measurable.comp
      (selected_shell_log_action_bm hβ.le _ _ (Um r)).1).abs),1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one (fun r _ => q0 r w) (fun r _ => q1 r w)
  have same (w w' : PairedHistory N a n)
      (agree : ∀ v, v ≠ (j.succ,e) → pinnedHistoryLink w.1 w.2 v = pinnedHistoryLink w'.1 w'.2 v) :
      W w = W w' := by
    apply Finset.prod_congr rfl
    intro r hr
    have missing := fresh r (Finset.mem_range.mp hr)
    have eq := selected_shell_log_action_congr β (R r) (U r) w w'
      (fun v hv => agree v (fun h => missing (h ▸ Finset.mem_union_left _ hv))) (by
        intro h hh v hv
        obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hh
        exact agree v (fun e => missing (e ▸ Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,hv,u,hu,inside⟩))))
    rw [eq]
  refine wilson_stationary_retained_pair_incident_energy hn hβ j room e wb w0 ?_ ?_
  · intro p q u
    exact same _ _ (fun v hv => history_link_update_elsewhere p q j e u v hv)
  · intro p q u
    apply same
    intro v hv
    rw [pinned_link_swap_paired_history,pinned_link_swap_paired_history]
    exact congrArg Prod.swap (history_link_update_elsewhere p q j e u v hv)

/-- For ordered exchanges, every free exterior link lies outside all
earlier recorded cut data. Its fast thermal cost therefore pays against
the actual odds product that has survived the earlier exchanges. -/
theorem wilson_ordered_exchange_survivor_incident_energy (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 0 < β) (R : ℕ → Finset (PinnedLink N a n))
    (U : ∀ r, ShellInteriorField (R r) → Thread SUtwo a n) (Um : ∀ r, Measurable (U r))
    (k : ℕ) (past : ∀ r < k, pinnedContourGrow (R r) ⊆ R k)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (free : (j.succ,e) ∉ R k) :
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (U r) w)|
    let Y := firstHistoryMiddleWindow j room
    let E := fun w => Orient.fe l (Y w) + Orient.fe l (Y (swapPairedHistory w))
    let D := fun w => ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
      ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
    β*(∫ w,W w*E w ∂μ) ≤ 2*max (2*Radial.K) 2*(∫ w,W w ∂μ)+β*(∫ w,W w*D w ∂μ)
    :=
  wilson_ordered_exchange_fresh_link_incident_energy hn hβ R U Um k j room e
    (fun r hr inGrow => free (past r hr inGrow))

/-- Read the two copies of each complementary arc in the actual
held forest frames at the endpoints of the compared link. -/
def heldLinkStapleArcGap {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (w : PairedHistory N a n) : ℝ :=
  let x := ((joinStationaryShell R).symm w).1
  let t₀ := F.transport x e.1
  let t₁ := F.transport x (forward a e.1 e.2)
  let Y := firstHistoryMiddleWindow (a := a) (n := n) j room
  framedStapleArcGap (Y w) (Y (swapPairedHistory w)) (plane a 1 e.1,e.2.val)
    t₀.1 t₁.1 t₀.2 t₁.2

set_option maxHeartbeats 800000 in
theorem held_link_staple_arc_gap_bm {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (j : Fin N) (room : j.val+1 < N) (e : Tile a n) :
    BM (heldLinkStapleArcGap F j room e) := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let Y := firstHistoryMiddleWindow (a := a) (n := n) j room
  let x := fun w : PairedHistory N a n => ((joinStationaryShell R).symm w).1
  let map := fun w : PairedHistory N a n => ((Y w,Y (swapPairedHistory w)),
    (F.transport (x w) e.1,F.transport (x w) (forward a e.1 e.2)))
  have yM : Measurable Y := (continuous_firstHistoryMiddleWindow j room).measurable
  have xM : Measurable x := measurable_fst.comp (joinStationaryShell R).symm.measurable
  have mapM : Measurable map := (yM.prodMk (yM.comp swap_paired_history_measurable)).prodMk
    (((F.continuous_transport _).measurable.comp xM).prodMk ((F.continuous_transport _).measurable.comp xM))
  let g := fun z : (Config SUtwo n × Config SUtwo n) × (WilsonPairedLink × WilsonPairedLink) =>
    framedStapleArcGap z.1.1 z.1.2 l z.2.1.1 z.2.2.1 z.2.1.2 z.2.2.2
  have gc : Continuous g := continuous_framed_staple_arc_gap l
  obtain ⟨C,hC⟩ := (isCompact_univ.image gc.abs).bddAbove
  have gb : BM g := ⟨gc.measurable,C,fun z => hC ⟨z,Set.mem_univ _,rfl⟩⟩
  change BM (g ∘ map)
  exact Replica.bm_comp gb mapM

theorem wilson_held_link_chord_le_incident_arcs {R : Finset (PinnedLink N a n)}
    (hn : 2 ≤ n.val) (F : HeldShellForest R) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (held : (j.succ,e) ∈ R) (w : PairedHistory N a n) :
    let x := ((joinStationaryShell R).symm w).1
    let h := F.basedLink x ⟨(j,e),held⟩
    let Y := firstHistoryMiddleWindow j room
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    (Orient.through l).card*(returnChord h.1 h.2)^2 ≤
      6*(Orient.fe l (Y w)+Orient.fe l (Y (swapPairedHistory w))) +
        3*heldLinkStapleArcGap F j room e w := by
  intro x h Y l
  have link : ((Y w) l,(Y (swapPairedHistory w)) l) = x ⟨(j,e),held⟩ := by
    simp only [Y,l,first_history_middle_window_link hn]
    rfl
  let u := F.transport x e.1
  let v := F.transport x (forward a e.1 e.2)
  have h₁ : h.1 = u.1*((Y w) l)*v.1⁻¹ := by
    change u.1*(x ⟨(j,e),held⟩).1*v.1⁻¹ = _
    rw [← link]
  have h₂ : h.2 = u.2*((Y (swapPairedHistory w)) l)*v.2⁻¹ := by
    change u.2*(x ⟨(j,e),held⟩).2*v.2⁻¹ = _
    rw [← link]
  rw [h₁,h₂]
  exact wilson_framed_link_chord_le_incident_arcs (Y w) (Y (swapPairedHistory w)) l u.1 v.1 u.2 v.2

set_option maxHeartbeats 1250000 in
/-- The fast part of the actual framed held return is paid per unit
of surviving mass. The remaining reads use the two conditional
minima and the ordered complementary arcs in the same forest. -/
theorem wilson_ordered_exchange_survivor_held_link_chord (hn : 3 ≤ n.val) {β : ℝ}
    (hβ : 0 < β) (R : ℕ → Finset (PinnedLink N a n)) (F : ∀ r, HeldShellForest (R r))
    (k : ℕ) (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (held : (j.succ,e) ∈ R k)
    (fresh : ∀ r < k, (j.succ,e) ∉ pinnedContourGrow (R r)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (F r).frame w)|
    let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let Y := firstHistoryMiddleWindow j room
    let B := fun w => (F k).basedLink (((joinStationaryShell (R k)).symm w).1) ⟨(j,e),held⟩
    let D := fun w => ((Orient.through l).card-‖Orient.sq (Y w) l‖) +
      ((Orient.through l).card-‖Orient.sq (Y (swapPairedHistory w)) l‖)
    let G := heldLinkStapleArcGap (F k) j room e
    (Orient.through l).card*β*(∫ w,W w*(returnChord (B w).1 (B w).2)^2 ∂μ) ≤
      12*max (2*Radial.K) 2*(∫ w,W w ∂μ) +
        6*β*(∫ w,W w*D w ∂μ) + 3*β*(∫ w,W w*G w ∂μ) := by
  classical
  intro μ W l Y B D G
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  let T := swapPairedHistory (a := a) (n := n) (N := N)
  let d := ((Orient.through l).card : ℝ)
  let H := fun w => (returnChord (B w).1 (B w).2)^2
  let E := fun w => Orient.fe l (Y w) + Orient.fe l (Y (T w))
  have w0 (w : PairedHistory N a n) : 0 ≤ W w := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have wb : BM W := by
    refine ⟨Finset.measurable_prod _ (fun r _ => (continuous_contourOdds.measurable.comp
      (selected_shell_log_action_bm hβ.le _ _ (F r).continuous_frame.measurable).1).abs),1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))
  have bounded {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      {f : X → ℝ} (fc : Continuous f) : BM f := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,C,fun w => hC ⟨w,Set.mem_univ _,rfl⟩⟩
  have hb : BM H := by
    let b := fun x : ShellInteriorField (R k) => (F k).basedLink x ⟨(j,e),held⟩
    have bc : Continuous b := by
      unfold b HeldShellForest.basedLink
      exact (((F k).continuous_transport e.1).mul (continuous_apply _)).mul
        ((F k).continuous_transport (forward a e.1 e.2)).inv
    have lift : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    exact Replica.bm_comp (bounded (((lift.comp bc.fst).sub (lift.comp bc.snd)).norm.pow 2))
      (measurable_fst.comp (joinStationaryShell (R k)).symm.measurable)
  have yc := continuous_firstHistoryMiddleWindow (a := a) (n := n) j room
  have ec : Continuous (fun w => Orient.fe l (Y w)) :=
    (continuous_finsetSum _ (fun _ _ => Orient.face_cont _)).comp yc
  have eb : BM (fun w => Orient.fe l (Y w)) := bounded ec
  have tm : Measurable T := swap_paired_history_measurable
  have eI : Integrable (fun w => W w*E w) μ := by
    refine (((wb.mul eb).int (μ := μ)).add (wb.mul (Replica.bm_comp eb tm)).int).congr
      (Eventually.of_forall fun w => ?_)
    change W w*Orient.fe l (Y w) + W w*Orient.fe l (Y (T w)) = W w*E w
    simp [E,mul_add]
  have gI : Integrable (fun w => W w*G w) μ := (wb.mul (held_link_staple_arc_gap_bm (F k) j room e)).int
  have hI := (wb.mul hb).int (μ := μ)
  have point (w : PairedHistory N a n) : d*(W w*H w) ≤ 6*(W w*E w)+3*(W w*G w) := by
    have h := mul_le_mul_of_nonneg_left (wilson_held_link_chord_le_incident_arcs (by omega : 2 ≤ n.val)
      (F k) j room e held w) (w0 w)
    change W w*(d*H w) ≤ W w*(6*E w+3*G w) at h
    linarith only [h]
  have charge := integral_mono (hI.const_mul d) ((eI.const_mul (6:ℝ)).add (gI.const_mul (3:ℝ))) point
  change (∫ w,d*(W w*H w) ∂μ) ≤ ∫ w,6*(W w*E w)+3*(W w*G w) ∂μ at charge
  rw [integral_const_mul,integral_add (eI.const_mul (6:ℝ)) (gI.const_mul (3:ℝ)),integral_const_mul,integral_const_mul] at charge
  have heat := wilson_ordered_exchange_fresh_link_incident_energy hn hβ R
    (fun r => (F r).frame) (fun r => (F r).continuous_frame.measurable) k j room e fresh
  change β*(∫ w,W w*E w ∂μ) ≤ 2*max (2*Radial.K) 2*(∫ w,W w ∂μ)+β*(∫ w,W w*D w ∂μ) at heat
  have pay := mul_le_mul_of_nonneg_left charge hβ.le
  change d*β*(∫ w,W w*H w ∂μ) ≤ _
  linarith only [pay,heat]

private theorem middle_spatial_face_through_slot (f : SmallFace a n) (i : Fin 4) :
    spatialFace a 1 f ∈ Orient.through
      (plane a 1 (smallFaceMember f i).1,(smallFaceMember f i).2.val) := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := Orient.flink_vals (spatialFace a 1 f)
  fin_cases i
  · simpa [spatialFace,smallFaceMember] using h0
  · simpa [spatialFace,smallFaceMember] using h1
  · simpa [spatialFace,smallFaceMember] using h2
  · simpa [spatialFace,smallFaceMember] using h3

private theorem middle_temporal_faces_through (e : Tile a n) :
    timely a 0 e ∈ Orient.through (plane a 1 e.1,e.2.val) ∧
    timely a 1 e ∈ Orient.through (plane a 1 e.1,e.2.val) := by
  classical
  obtain ⟨h0,_,h2,_⟩ := Orient.flink_vals (timely a 0 e)
  obtain ⟨g0,g1,_,g3⟩ := Orient.flink_vals (timely a 1 e)
  have h1 := (Orient.flink_vals (timely a 0 e)).2.1
  rcases lt_or_gt_of_ne e.2.property with h|h
  · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,2,?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,?_⟩⟩
    · simpa [timely,PlaqAxes.ordered,min_eq_left h.le,max_eq_right h.le] using h2
    · simpa [timely,PlaqAxes.ordered,min_eq_left h.le,max_eq_right h.le] using g0
  · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,3,?_⟩⟩
    · simpa [timely,PlaqAxes.ordered,min_eq_right h.le,max_eq_left h.le] using h1
    · simpa [timely,PlaqAxes.ordered,min_eq_right h.le,max_eq_left h.le] using g3

private theorem middle_window_three_prices (hn : 3 ≤ n.val) (X Y Z : Leaf SUtwo a n) :
    (∀ f, SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) (spatialFace a 1 f)) =
      SUtwo.price (smallLoop a Y f)) ∧
    (∀ e, SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) (timely a 0 e)) =
      SUtwo.price (connect a X Y 1 e)) ∧
    (∀ e, SUtwo.price (faceValue (wilsonMiddleWindow X Y Z) (timely a 1 e)) =
      SUtwo.price (connect a Y Z 1 e)) := by
  have v0 : (0 : Per n).val = 0 := ZMod.val_zero
  have v1 : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have v2 : (2 : Per n).val = 2 := by
    change ((2:ℕ) : Per n).val = 2
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Per n) ≠ 0 := fun h => by
    have t := congrArg ZMod.val h
    rw [v1,v0] at t
    omega
  have h20 : (2 : Per n) ≠ 0 := fun h => by
    have t := congrArg ZMod.val h
    rw [v2,v0] at t
    omega
  have h21 : (2 : Per n) ≠ 1 := fun h => by
    have t := congrArg ZMod.val h
    rw [v2,v1] at t
    omega
  refine ⟨fun f => ?_,fun e => ?_,fun e => ?_⟩
  · rw [wilsonMiddleWindow,raw_cost]
    simp only [if_neg h10,if_true]
  · rw [wilsonMiddleWindow,recurring]
    simp only [zero_add,if_neg h10,if_true]
  · rw [wilsonMiddleWindow,recurring]
    simp only [one_add_one_eq_two,if_neg h10,if_neg h20,if_neg h21,if_true]

/-- A cut occurrence incident to a free interior link is read as the
same plaquette in the link's three-slice Wilson configuration. Both
temporal orientations and both spatial half-weights are included. -/
theorem wilson_cut_price_read_at_interior_link (hn : 3 ≤ n.val)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (i : PinnedInteraction N a n) (hi : (j.succ,e) ∈ pinnedInteractionSupport i) :
    ∃ f ∈ Orient.through (plane a 1 e.1,e.2.val), ∀ w : PairedHistory N a n,
      pinnedPairPlaquettePrice w.1 w.2 i =
        SUtwo.price (faceValue (firstHistoryMiddleWindow j room w) f) +
          SUtwo.price (faceValue (firstHistoryMiddleWindow j room (swapPairedHistory w)) f) := by
  classical
  let node (w : PairedHistory N a n) (s : Fin (N+1)) :=
    Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s
  let X := fun w => (node w j.castSucc).1
  let Y := fun w => (node w j.succ).1
  let Z := fun w => (node w (nextHistoryRow j room).succ).1
  have swap (w : PairedHistory N a n) (s : Fin (N+1)) :
      (node (swapPairedHistory w) s).1 = (node w s).2 := by
    induction s using Fin.cases <;> rfl
  have readS (w : PairedHistory N a n) (f : SmallFace a n) :
      SUtwo.price (faceValue (firstHistoryMiddleWindow j room w) (spatialFace a 1 f)) =
        SUtwo.price (smallLoop a (Y w) f) :=
    (middle_window_three_prices hn (X w) (Y w) (Z w)).1 f
  have readL (w : PairedHistory N a n) :
      SUtwo.price (faceValue (firstHistoryMiddleWindow j room w) (timely a 0 e)) =
        SUtwo.price (connect a (X w) (Y w) 1 e) :=
    (middle_window_three_prices hn (X w) (Y w) (Z w)).2.1 e
  have readR (w : PairedHistory N a n) :
      SUtwo.price (faceValue (firstHistoryMiddleWindow j room w) (timely a 1 e)) =
        SUtwo.price (connect a (Y w) (Z w) 1 e) :=
    (middle_window_three_prices hn (X w) (Y w) (Z w)).2.2 e
  have spatial (s : Fin (N+1)) (f : SmallFace a n)
      (h : (j.succ,e) ∈ ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),
        (forward a f.1 f.2.val.2,f.2.val.1),(f.1,f.2.val.2)} : Finset (Tile a n)).image (fun u => (s,u))) :
      spatialFace a 1 f ∈ Orient.through (plane a 1 e.1,e.2.val) ∧ s = j.succ := by
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    have he : u = e := congrArg Prod.snd eq
    have hs : s = j.succ := congrArg Prod.fst eq
    refine ⟨?_,hs⟩
    rw [← he]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact middle_spatial_face_through_slot f 0
    · exact middle_spatial_face_through_slot f 1
    · exact middle_spatial_face_through_slot f 2
    · exact middle_spatial_face_through_slot f 3
  rcases i with _ | ⟨r,u|f|f⟩
  · obtain ⟨l,_,eq⟩ := Finset.mem_image.mp hi
    have h := congrArg Fin.val (congrArg Prod.fst eq)
    simp only [Fin.val_last,Fin.val_succ] at h
    omega
  · have hv : (r.castSucc,u) = (j.succ,e) ∨ (r.succ,u) = (j.succ,e) := by
      simpa only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton,eq_comm] using hi
    rcases hv with hl|hr
    · have he : u = e := congrArg Prod.snd hl
      have rNext : r = nextHistoryRow j room := by
        apply Fin.ext
        have h : r.castSucc.val = j.succ.val := congrArg Fin.val (congrArg Prod.fst hl)
        exact h
      subst u
      subst r
      refine ⟨timely a 1 e,(middle_temporal_faces_through e).2,fun w => ?_⟩
      rw [readR,readR]
      have t : (nextHistoryRow j room).castSucc = j.succ := Fin.ext rfl
      change SUtwo.price ((node w (nextHistoryRow j room).castSucc).1 e * (Z w e)⁻¹) +
        SUtwo.price ((node w (nextHistoryRow j room).castSucc).2 e *
          ((node w (nextHistoryRow j room).succ).2 e)⁻¹) = _
      simp only [t,connect,Pi.one_apply,inv_one,mul_one,Y,Z,swap]
    · have he : u = e := congrArg Prod.snd hr
      have rNow : r = j := Fin.succ_inj.mp (congrArg Prod.fst hr)
      subst u
      subst r
      refine ⟨timely a 0 e,(middle_temporal_faces_through e).1,fun w => ?_⟩
      rw [readL,readL]
      change SUtwo.price ((X w e) * (Y w e)⁻¹) + SUtwo.price ((node w j.castSucc).2 e *
        ((node w j.succ).2 e)⁻¹) = _
      simp only [connect,Pi.one_apply,inv_one,mul_one,X,Y,swap]
  · obtain ⟨hm,hs⟩ := spatial r.castSucc f hi
    refine ⟨spatialFace a 1 f,hm,fun w => ?_⟩
    rw [readS,readS]
    change SUtwo.price (smallLoop a (node w r.castSucc).1 f) +
      SUtwo.price (smallLoop a (node w r.castSucc).2 f) = _
    simp only [hs,Y,swap]
  · obtain ⟨hm,hs⟩ := spatial r.succ f hi
    refine ⟨spatialFace a 1 f,hm,fun w => ?_⟩
    rw [readS,readS]
    change SUtwo.price (smallLoop a (node w r.succ).1 f) +
      SUtwo.price (smallLoop a (node w r.succ).2 f) = _
    simp only [hs,Y,swap]

set_option maxHeartbeats 1350000 in
/-- A single straddler is paid at its own exterior link. The same
frozen history weight applies to each original incidence. -/
theorem wilson_ordered_exchange_survivor_crossing_curvature (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 0 < β) (R : ℕ → Finset (PinnedLink N a n))
    (U : ∀ r, ShellInteriorField (R r) → Thread SUtwo a n) (Um : ∀ r, Measurable (U r))
    (k : ℕ) (past : ∀ r < k, pinnedContourGrow (R r) ⊆ R k)
    (buffer : ∀ i ∈ pinnedCutInteractions (R k), ∀ v ∈ pinnedInteractionSupport i,
      v ∉ R k → 0 < v.1.val ∧ v.1.val < N) :
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (U r) w)|
    ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
      (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
      let l := fun i => (plane a 1 (e i).1,(e i).2.val)
      let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
      let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
        ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
      ∀ i : cut, β*(∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.val ∂μ) ≤
        2*max (2*Radial.K) 2*(∫ w,W w ∂μ)+β*(∫ w,W w*D i w ∂μ) := by
  classical
  intro cut μ W
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ.le N
  have address (i : cut) : ∃ (j : Fin N) (room : j.val+1 < N) (e : Tile a n),
      (j.succ,e) ∉ R k ∧ (j.succ,e) ∈ pinnedInteractionSupport i.val := by
    obtain ⟨⟨t,e⟩,ht,free⟩ := (Finset.mem_filter.mp i.2).2.2
    obtain ⟨lower,upper⟩ := buffer i.1 i.2 (t,e) ht free
    induction t using Fin.cases with
    | zero => exact (Nat.lt_irrefl _ lower).elim
    | succ j => exact ⟨j,upper,e,free,ht⟩
  choose j room e loc using address
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D
  let T := swapPairedHistory (a := a) (n := n) (N := N)
  have tm : Measurable T := swap_paired_history_measurable
  have w0 (w : PairedHistory N a n) : 0 ≤ W w := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have wb : BM W := by
    refine ⟨Finset.measurable_prod _ (fun r _ => (continuous_contourOdds.measurable.comp
      (selected_shell_log_action_bm hβ.le _ _ (Um r)).1).abs),1,fun w => ?_⟩
    rw [abs_of_nonneg (w0 w)]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
      (fun _ _ => (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le))
  have bounded {f : PairedHistory N a n → ℝ} (fc : Continuous f) : BM f := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,C,fun w => hC ⟨w,Set.mem_univ _,rfl⟩⟩
  intro i
  obtain ⟨f,hf,eq⟩ := wilson_cut_price_read_at_interior_link hn (j i) (room i) (e i) i.val (loc i).2
  let p := fun w => SUtwo.price (faceValue (Y i w) f)
  let E := fun w => Orient.fe (l i) (Y i w)
  have yc := continuous_firstHistoryMiddleWindow (a := a) (n := n) (j i) (room i)
  have pb : BM p := bounded ((Orient.face_cont f).comp yc)
  have eb : BM E := bounded ((continuous_finsetSum _ (fun _ _ => Orient.face_cont _)).comp yc)
  have point (w : PairedHistory N a n) : p w ≤ E w := by
    apply Finset.single_le_sum (f := fun f => SUtwo.price (faceValue (Y i w) f)) _ hf
    exact fun g _ => (SUtwo.price_range _).1
  have pI : Integrable (fun w => W w*(p w+p (T w))) μ := by
    refine (((wb.mul pb).int (μ := μ)).add (wb.mul (Replica.bm_comp pb tm)).int).congr
      (Eventually.of_forall fun w => ?_)
    change W w*p w+W w*p (T w) = W w*(p w+p (T w))
    ring
  have eI : Integrable (fun w => W w*(E w+E (T w))) μ := by
    refine (((wb.mul eb).int (μ := μ)).add (wb.mul (Replica.bm_comp eb tm)).int).congr
      (Eventually.of_forall fun w => ?_)
    change W w*E w+W w*E (T w) = W w*(E w+E (T w))
    ring
  have comp := integral_mono (μ := μ) pI eI fun w =>
      mul_le_mul_of_nonneg_left (add_le_add (point w) (point (T w))) (w0 w)
  have step := wilson_ordered_exchange_survivor_incident_energy hn hβ R U Um k past
    (j i) (room i) (e i) (loc i).1
  simp_rw [eq]
  exact (mul_le_mul_of_nonneg_left comp hβ.le).trans step

set_option maxHeartbeats 1350000 in
/-- The original cut prices are paid along their own free exterior
occurrences. Actual survival normalizes the fast loss by its mass.
The remaining sum reads conditional staple minima on the same
exterior addresses, including multiplicities across plaquettes. -/
theorem wilson_ordered_exchange_survivor_cut_curvature (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 0 < β) (R : ℕ → Finset (PinnedLink N a n))
    (U : ∀ r, ShellInteriorField (R r) → Thread SUtwo a n) (Um : ∀ r, Measurable (U r))
    (k : ℕ) (past : ∀ r < k, pinnedContourGrow (R r) ⊆ R k)
    (buffer : ∀ i ∈ pinnedCutInteractions (R k), ∀ v ∈ pinnedInteractionSupport i,
      v ∉ R k → 0 < v.1.val ∧ v.1.val < N) :
    let cut := pinnedCutInteractions (R k)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let W := fun w => ∏ r ∈ Finset.range k, |contourOdds (selectedShellLogAction β (R r) (U r) w)|
    ∃ (j : cut → Fin N) (room : ∀ i, (j i).val+1 < N) (e : cut → Tile a n),
      (∀ i, ((j i).succ,e i) ∉ R k ∧ ((j i).succ,e i) ∈ pinnedInteractionSupport i.val) ∧
      let l := fun i => (plane a 1 (e i).1,(e i).2.val)
      let Y := fun i => firstHistoryMiddleWindow (j i) (room i)
      let D := fun i w => ((Orient.through (l i)).card-‖Orient.sq (Y i w) (l i)‖) +
        ((Orient.through (l i)).card-‖Orient.sq (Y i (swapPairedHistory w)) (l i)‖)
      β*(∑ i : cut, ∫ w,W w*pinnedPairPlaquettePrice w.1 w.2 i.val ∂μ) ≤
        2*max (2*Radial.K) 2*(cut.card:ℝ)*(∫ w,W w ∂μ) +
          β*(∑ i : cut, ∫ w,W w*D i w ∂μ) := by
  intro cut μ W
  obtain ⟨j,room,e,loc,pay⟩ :=
    wilson_ordered_exchange_survivor_crossing_curvature hn hβ R U Um k past buffer
  refine ⟨j,room,e,loc,?_⟩
  intro l Y D
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => pay i).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,Finset.mul_sum]
  ring

/-- Past survival factors are frozen during a refresh on any later
straddler separated by one shell. The same statement holds for
measurably chosen frames without assuming that they are constant. -/
theorem buffered_shell_preserves_survival_of_one_link (β : ℝ)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r) (l : PinnedInteraction N a n)
    (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l)
    (same : ∀ v, v ≠ (j.succ,e) → pinnedHistoryLink p q' v = pinnedHistoryLink p q v) :
    contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,q') =
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,q) := by
  by_cases empty : k = 0
  · subst k
    simp [contourSurvival]
  have earlier (j' : ℕ) (hj' : j' < k) : radius j'+1 ≤ r-1 := by
    have b := buffer j' hj'
    omega
  refine selected_stencil_schedule_survival_congr_inside β i S U radius k (r-1) earlier _ _
    (fun v hv => same v fun h => ?_)
  have rp : r - 1 < r := by
    have b := buffer 0 (Nat.pos_of_ne_zero empty)
    omega
  exact (pinned_stencil_shell_support_between i S cut he).2 (r-1) rp (h ▸ hv)

theorem buffered_shell_update_preserves_survival (β : ℝ)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r) (l : PinnedInteraction N a n)
    (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l) (u : SUtwo.El) :
    contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,updateFirstHistoryLink q j e u) =
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,q) := by
  exact buffered_shell_preserves_survival_of_one_link β i S U radius k r buffer l cut p q
    (updateFirstHistoryLink q j e u) j e he (fun v hv => history_link_update_elsewhere p q j e u v hv)

/-- The genuine conditional excess bound applies after exact earlier
survival weighting on a buffered straddler. Only the updated link
is resampled. The fixed sheet and all earlier frame data stay fixed. -/
theorem buffered_shell_survival_conditional_excess
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r) (l : PinnedInteraction N a n)
    (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l) :
    let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).1
    let Y := (q j).1
    let Z := (q (nextHistoryRow j room)).1
    let W := wilsonMiddleWindow X Y Z
    let edge : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let df := fun u => let w := updateFirstHistoryLink q j e u
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,w) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p w
    (∫ u, Orient.linkExcess edge (Function.update W edge u)*df u ∂SUtwo.probHaar) ≤
      (max (2*Radial.K) 2/β)*(∫ u, df u ∂SUtwo.probHaar) := by
  intro X Y Z W edge df
  let D := fun u => wilsonHistoryDensity (temporalRow β) p.1
    (Function.update (fun i => (q i).1) j (Function.update (q j).1 e u))
  let W0 := contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,q)
  let m := wilsonHistoryDensity (temporalRow β) p.2 (fun i => (q i).2)
  have fr (u) : df u = (W0*m)*D u := by
    have proj := update_first_history_link_projections q j e u
    simp only [df,buffered_shell_update_preserves_survival β i S U radius k r buffer l cut p q j e he,
      paired_history_density_product,proj.1,proj.2]
    change W0*(D u*m) = _
    ring
  have Wp : 0 ≤ W0 := by
    unfold W0 contourSurvival
    apply Finset.prod_nonneg
    intro j _
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (selected_stencil_charge_nonneg β i S U (radius j) (p,q))))
  have mp : 0 ≤ m := by
    unfold m wilsonHistoryDensity
    refine Finset.prod_nonneg fun j _ => ?_
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ.le).rowDensity_nonneg
      (temporal_kernel_ground hβ.le).weight _ _
  have base := wilson_middle_link_conditional_excess hn hβ p.1 (fun i => (q i).1) j room e
  let g := fun u => Orient.linkExcess edge (Function.update W edge u)
  have b : (∫ u,g u*D u ∂SUtwo.probHaar) ≤
      (max (2*Radial.K) 2/β)*(∫ u,D u ∂SUtwo.probHaar) := by
    have eq (t : Fin (N+1)) : Fin.cons (α := fun _ => Leaf SUtwo a n) p.1 (fun i => (q i).1) t =
      (Fin.cons (α := fun _ => WilsonSlicePair a n) p q t).1 := by
      induction t using Fin.cases <;> rfl
    simpa only [g,D,W,edge,X,Y,Z,eq] using base
  have h := mul_le_mul_of_nonneg_left b (mul_nonneg Wp mp)
  simp_rw [fr,show ∀ u, Orient.linkExcess edge (Function.update W edge u)*((W0*m)*D u) =
      (W0*m)*(g u*D u) by intro u; unfold g; ring,integral_const_mul]
  exact h.trans_eq (by ring)


/-- The quaternion at the minimum of the frozen-exterior staple
action. When the staple vanishes every quaternion minimizes it. -/
def wilsonConditionalStapleCenter (W : Config SUtwo n) (l : Edge (Site n)) : ℍ[ℝ] := by
  classical
  exact if Orient.sq W l = 0 then 1 else Orient.cq l W

private theorem wilson_link_excess_eq_staple_chord (hn : 2 ≤ n.val)
    (W : Config SUtwo n) (l : Edge (Site n)) (u : SUtwo.El) :
    ‖Orient.sq W l‖ *
      ‖(Orient.lift u : ℍ[ℝ])-wilsonConditionalStapleCenter W l‖^2 =
      2*Orient.linkExcess l (Function.update W l u) := by
  classical
  have fe := Orient.fe_update hn W l (Orient.lift u)
  rw [Orient.Φ_lift] at fe
  unfold Orient.linkExcess
  rw [Orient.sq_update hn W l u,fe]
  by_cases flat : Orient.sq W l = 0
  · simp [flat]
  · rw [wilsonConditionalStapleCenter,if_neg flat, Orient.star_eq l W flat,real_inner_smul_right]
    have eq := Radial.dist_center (Orient.lift u : ℍ[ℝ]) (Orient.cq l W)
      (Orient.lift_norm _) (Orient.cq_norm l W flat)
    rw [eq]
    ring

/-- In the frame of its conditional minimum, the exact pivot excess
is half the staple strength times its squared chord. -/
theorem wilson_link_excess_eq_center_chord (hn : 2 ≤ n.val)
    (W : Config SUtwo n) (l : Edge (Site n)) (u : SUtwo.El) :
    ‖Orient.sq W l‖ *
      ‖(Orient.lift u : ℍ[ℝ])-wilsonConditionalStapleCenter W l‖^2 =
      2*Orient.linkExcess l (Function.update W l u) :=
  wilson_link_excess_eq_staple_chord hn W l u

/-- The fast part of a buffered held link is the chord to its actual
conditional staple center. The stationary surviving weight can be
included without changing the constant. The strength is left as a
factor, so weak and zero staples are covered as well. -/
theorem buffered_shell_survival_staple_chord
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r) (l : PinnedInteraction N a n)
    (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l) :
    let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).1
    let Y := (q j).1
    let Z := (q (nextHistoryRow j room)).1
    let W := wilsonMiddleWindow X Y Z
    let edge : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let df := fun u => let w := updateFirstHistoryLink q j e u
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,w) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p w
    (∫ u, (‖Orient.sq W edge‖ *
      ‖(Orient.lift u : ℍ[ℝ])-wilsonConditionalStapleCenter W edge‖^2)*df u ∂SUtwo.probHaar) ≤
      (2*max (2*Radial.K) 2/β)*(∫ u,df u ∂SUtwo.probHaar) := by
  intro X Y Z W edge df
  simp_rw [wilson_link_excess_eq_staple_chord (show 2 ≤ n.val by omega),mul_assoc,integral_const_mul]
  have bound := buffered_shell_survival_conditional_excess hn hβ i S U radius k r buffer l cut p q j room e he
  change (∫ u,Orient.linkExcess edge (Function.update W edge u)*df u ∂SUtwo.probHaar) ≤
    (max (2*Radial.K) 2/β)*(∫ u,df u ∂SUtwo.probHaar) at bound
  have h := mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)
  exact h.trans_eq (by ring)

private theorem forest_transport_congr_parents {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (x y : ShellInteriorField R)
    (same : ∀ v (h : F.depth v ≠ 0), x ⟨F.link v,F.held v h⟩ = y ⟨F.link v,F.held v h⟩)
    (v : Row a n) : F.transport x v = F.transport y v := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hz : F.depth v = 0
    · rw [HeldShellForest.transport,dif_pos hz,HeldShellForest.transport,dif_pos hz]
    · rw [F.transport_parent x v hz,F.transport_parent y v hz,same v hz,
        ih _ (hd ▸ F.parent_lt v hz) _ rfl]

private theorem swapped_middle_window_fixed (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (u : SUtwo.El) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) :
    firstHistoryMiddleWindow j room (swapPairedHistory (p,updateFirstHistoryLink q j e u)) =
      firstHistoryMiddleWindow j room (swapPairedHistory (p,q)) := by
  have node (w : PairedHistory N a n) (i : Fin (N+1)) :
      (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 i).1 =
        Fin.cons (α := fun _ => Leaf SUtwo a n) w.1.1 (fun k => (w.2 k).1) i := by
    induction i using Fin.cases <;> rfl
  unfold firstHistoryMiddleWindow
  rw [node,node]
  let g := fun k : Fin N => (updateFirstHistoryLink q j e u k).2
  let h := fun k : Fin N => (q k).2
  change wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) p.2 g j.castSucc)
    (g j) (g (nextHistoryRow j room)) =
    wilsonMiddleWindow (Fin.cons (α := fun _ => Leaf SUtwo a n) p.2 h j.castSucc)
      (h j) (h (nextHistoryRow j room))
  rw [show g = h from (update_first_history_link_projections q j e u).2]

/-- On a cycle member of the held forest, all three-link arcs and
both endpoint frames are fixed before the link is drawn. Thus the
slow arc discrepancy is a law of the other history coordinates. -/
theorem held_link_staple_arc_gap_invariant_of_nonparent {R : Finset (PinnedLink N a n)}
    (hn : 3 ≤ n.val) (F : HeldShellForest R) (j : Fin N) (room : j.val+1 < N)
    (e : Tile a n) (notParent : ∀ v, F.depth v ≠ 0 → F.link v ≠ (j,e))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n) (u : SUtwo.El) :
    heldLinkStapleArcGap F j room e (p,updateFirstHistoryLink q j e u) =
      heldLinkStapleArcGap F j room e (p,q) := by
  let w : PairedHistory N a n := (p,q)
  let w' : PairedHistory N a n := (p,updateFirstHistoryLink q j e u)
  let x := ((joinStationaryShell R).symm w).1
  let y := ((joinStationaryShell R).symm w').1
  have transport (v : Row a n) : F.transport y v = F.transport x v := by
    apply forest_transport_congr_parents
    intro z hz
    let l := F.link z
    change pinnedHistoryLink w'.1 w'.2 (l.1.succ,l.2) = pinnedHistoryLink w.1 w.2 (l.1.succ,l.2)
    apply history_link_update_elsewhere
    intro h
    have t : l.1 = j := Fin.succ_inj.mp (congrArg Prod.fst h)
    have s : l.2 = e := congrArg Prod.snd h
    exact notParent z hz (Prod.ext t s)
  unfold heldLinkStapleArcGap
  dsimp only
  change framedStapleArcGap _ _ _ (F.transport y e.1).1 (F.transport y (forward a e.1 e.2)).1
    (F.transport y e.1).2 (F.transport y (forward a e.1 e.2)).2 =
    framedStapleArcGap _ _ _ (F.transport x e.1).1 (F.transport x (forward a e.1 e.2)).1
      (F.transport x e.1).2 (F.transport x (forward a e.1 e.2)).2
  rw [transport,transport,first_history_middle_window_update hn,swapped_middle_window_fixed]
  unfold framedStapleArcGap
  apply Finset.sum_congr rfl
  intro f hf
  rw [Orient.squat_update (by omega : 2 ≤ n.val) _ _ _ _ _ (Orient.pos_spec _ _ hf)]

private theorem wilson_conditional_staple_center_unit (W : Config SUtwo n) (l : Edge (Site n)) :
    ‖wilsonConditionalStapleCenter W l‖ = 1 := by
  classical
  unfold wilsonConditionalStapleCenter
  split_ifs with h
  · exact norm_one
  · exact Orient.cq_norm l W h

/-- For a held return whose final link is outside the forest, the
fast fluctuation is exactly the fluctuation about the transported
staple center. Both tree transports and the earlier survival factors
stay fixed on this conditional fibre. -/
theorem buffered_shell_based_return_staple_chord
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 < β)
    (i : Fin (N+1)) (S : Finset (Tile a n))
    (U : ∀ r : ℕ, ShellInteriorField (pinnedStencilShell i S r) → Thread SUtwo a n)
    (radius : ℕ → ℕ) (k r : ℕ) (buffer : ∀ j < k, radius j+1 < r)
    (l : PinnedInteraction N a n) (cut : l ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (he : (j.succ,e) ∈ pinnedInteractionSupport l)
    (held : (j.succ,e) ∈ pinnedStencilShell i S r)
    (F : HeldShellForest (pinnedStencilShell i S r))
    (notParent : ∀ v, F.depth v ≠ 0 → F.link v ≠ (j,e)) :
    let R := pinnedStencilShell i S r
    let X := (Fin.cons (α := fun _ => WilsonSlicePair a n) p q j.castSucc).1
    let Y := (q j).1
    let Z := (q (nextHistoryRow j room)).1
    let W := wilsonMiddleWindow X Y Z
    let edge : Edge (Site n) := (plane a 1 e.1,e.2.val)
    let c : SUtwo.El := Bridge.Φ ⟨wilsonConditionalStapleCenter W edge,by
      simpa only [Bridge.S3,Metric.mem_sphere,dist_zero_right] using
        wilson_conditional_staple_center_unit W edge⟩
    let x := ((joinStationaryShell R).symm (p,q)).1
    let mode := (F.transport x e.1).1*c*(F.transport x (forward a e.1 e.2)).1⁻¹
    let df := fun u => let w := updateFirstHistoryLink q j e u
      contourSurvival (selectedStencilCharge β i S U ∘ radius) k (p,w) *
        wilsonHistoryDensity (wilsonDirectPairRow β) p w
    (∫ u, let y := ((joinStationaryShell R).symm (p,updateFirstHistoryLink q j e u)).1
      let loop := (F.basedLink y ⟨(j,e),held⟩).1
      (‖Orient.sq W edge‖*(returnChord loop mode)^2)*df u ∂SUtwo.probHaar) ≤
      (2*max (2*Radial.K) 2/β)*(∫ u,df u ∂SUtwo.probHaar) := by
  intro R X Y Z W edge c x mode df
  let y := fun u => ((joinStationaryShell R).symm (p,updateFirstHistoryLink q j e u)).1
  have transp (u) (v : Row a n) : F.transport (y u) v = F.transport x v := by
    apply forest_transport_congr_parents F
    intro z hz
    let d := F.link z
    have ne : (d.1.succ,d.2) ≠ (j.succ,e) := by
      intro h
      have a := congrArg (fun x : PinnedLink N a n => x.1.val) h
      have b := congrArg Prod.snd h
      have aa : d.1 = j := by
        apply Fin.ext
        simp only [Fin.val_succ] at a
        omega
      exact notParent z hz (Prod.ext aa b)
    exact history_link_update_elsewhere p q j e u (d.1.succ,d.2) ne
  have center : (Orient.lift c : ℍ[ℝ]) = wilsonConditionalStapleCenter W edge := by
    unfold c
    rw [Orient.lift_Φ]
  have piece (u) :
      returnChord (F.basedLink (y u) ⟨(j,e),held⟩).1 mode =
        ‖(Orient.lift u : ℍ[ℝ])-wilsonConditionalStapleCenter W edge‖ := by
    unfold HeldShellForest.basedLink mode
    change returnChord ((F.transport (y u) e.1).1 * ((y u) ⟨(j,e),held⟩).1 *
      (F.transport (y u) (forward a e.1 e.2)).1⁻¹) _ = _
    rw [transp,transp]
    have val : ((y u) ⟨(j,e),held⟩).1 = u := by
      change (updateFirstHistoryLink q j e u j).1 e = u
      simp [updateFirstHistoryLink]
    rw [val,returnChord_right,returnChord_left,returnChord,center]
  change (∫ u, (‖Orient.sq W edge‖*(returnChord (F.basedLink (y u) ⟨(j,e),held⟩).1 mode)^2)*df u
    ∂SUtwo.probHaar) ≤ _
  simp_rw [piece]
  exact buffered_shell_survival_staple_chord hn hβ i S U radius k r buffer l cut p q j room e he

private theorem normalized_staple_difference {r s : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (a b : ℍ[ℝ]) (na : ‖a‖ = 1) (nb : ‖b‖ = 1) :
    min r s * ‖a-b‖ ≤ 2*‖r • a-s • b‖ := by
  have ha : ‖r • a‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,na,mul_one]
  have hb : ‖s • b‖ = s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s0,nb,mul_one]
  rcases le_total r s with h|h
  · rw [min_eq_left h]
    have step : ‖r • a-r • b‖ ≤ ‖r • a-s • b‖ + ‖(s-r) • b‖ := by
      rw [show r • a-r • b = (r • a-s • b)+(s-r) • b by rw [sub_smul]; abel]
      exact norm_add_le _ _
    have distance := norm_sub_norm_le (s • b) (r • a)
    rw [ha,hb,norm_sub_rev] at distance
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),nb,mul_one] at step
    linarith only [step,distance]
  · rw [min_eq_right h]
    have step : ‖s • a-s • b‖ ≤ ‖r • a-s • b‖ + ‖(r-s) • a‖ := by
      rw [show s • a-s • b = (r • a-s • b)-(r-s) • a by rw [sub_smul]; abel]
      exact norm_sub_le _ _
    have distance := norm_sub_norm_le (r • a) (s • b)
    rw [ha,hb] at distance
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg s0,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),na,mul_one] at step
    linarith only [step,distance]

/-- The slow part of the based return is the staple center transported
along the held forest. Its strength-weighted discrepancy is bounded
by the difference of the actual transported staple sums. This holds
even if one of the staples vanishes. -/
theorem transported_staple_centers_le_staple_sums
    (W V : Config SUtwo n) (l : Edge (Site n)) (A B C D : SUtwo.El) :
    min ‖Orient.sq W l‖ ‖Orient.sq V l‖ *
      ‖(Orient.lift A : ℍ[ℝ]) * wilsonConditionalStapleCenter W l * star (Orient.lift B : ℍ[ℝ]) -
        (Orient.lift C : ℍ[ℝ]) * wilsonConditionalStapleCenter V l * star (Orient.lift D : ℍ[ℝ])‖ ≤
      2*‖(Orient.lift A : ℍ[ℝ]) * star (Orient.sq W l) * star (Orient.lift B : ℍ[ℝ]) -
        (Orient.lift C : ℍ[ℝ]) * star (Orient.sq V l) * star (Orient.lift D : ℍ[ℝ])‖ := by
  have term (Z : Config SUtwo n) (P Q : SUtwo.El) :
      ‖(Orient.lift P : ℍ[ℝ]) * wilsonConditionalStapleCenter Z l * star (Orient.lift Q : ℍ[ℝ])‖ = 1 := by
    rw [norm_mul,norm_mul,_root_.norm_star,Orient.lift_norm,Orient.lift_norm,
      wilson_conditional_staple_center_unit,one_mul,mul_one]
  have scaled (Z : Config SUtwo n) (P Q : SUtwo.El) :
      ‖Orient.sq Z l‖ •
        ((Orient.lift P : ℍ[ℝ]) * wilsonConditionalStapleCenter Z l * star (Orient.lift Q : ℍ[ℝ])) =
      (Orient.lift P : ℍ[ℝ]) * star (Orient.sq Z l) * star (Orient.lift Q : ℍ[ℝ]) := by
    classical
    have core : ‖Orient.sq Z l‖ • wilsonConditionalStapleCenter Z l =
        star (Orient.sq Z l) := by
      by_cases h : Orient.sq Z l = 0
      · simp [h]
      · rw [wilsonConditionalStapleCenter,if_neg h,← Orient.star_eq l Z h]
    rw [← smul_mul_assoc, ← mul_smul_comm,core]
  have bound := normalized_staple_difference (norm_nonneg (Orient.sq W l))
    (norm_nonneg (Orient.sq V l)) _ _ (term W A B) (term V C D)
  rwa [scaled W A B,scaled V C D] at bound


/-- The slow comparison is paid by the actual three-link staples of
the incident plaquettes. Their endpoints are transported in the
same forest frames used for the based return. -/
theorem transported_staple_centers_le_incident_paths
    (W V : Config SUtwo n) (l : Edge (Site n)) (A B C D : SUtwo.El) :
    let a := (Orient.lift A : ℍ[ℝ])
    let b := star (Orient.lift B : ℍ[ℝ])
    let c := (Orient.lift C : ℍ[ℝ])
    let d := star (Orient.lift D : ℍ[ℝ])
    min ‖Orient.sq W l‖ ‖Orient.sq V l‖ *
      ‖a * wilsonConditionalStapleCenter W l * b -
        c * wilsonConditionalStapleCenter V l * d‖ ≤
      2*∑ p ∈ Orient.through l,
        ‖a * star (Orient.squat W p (Orient.pos l p)) * b -
          c * star (Orient.squat V p (Orient.pos l p)) * d‖ := by
  intro a b c d
  refine (transported_staple_centers_le_staple_sums W V l A B C D).trans ?_
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  change ‖a*star (Orient.sq W l)*b-c*star (Orient.sq V l)*d‖ ≤ _
  unfold Orient.sq
  simp_rw [star_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact norm_sum_le _ _


end
end Foundations.Substitutions.WilsonTick

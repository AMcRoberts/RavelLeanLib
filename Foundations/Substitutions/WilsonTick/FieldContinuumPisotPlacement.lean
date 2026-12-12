import Foundations.Substitutions.Dynamics.LongLoops
import Foundations.Substitutions.WilsonTick.ReturnRefinement

/-! The Pisot placement applied verbatim to the Wilson refined chart.
A coarse chart edge `l = (position, axis)` is the Pisot tile
`(l.2, l.1)`; its refined Wilson route is the descendant row
`positiveWalk (σ.iter m l.2)` from `σ.mat^m *ᵥ l.1`. Family, the
contracted data, `loops_exist`, `Agree` and `copy_tel` are the Pisot
objects and theorems themselves. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Next.Foundations
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation PisotSpec.ResetBranching
  PisotSpec.UnmatchedDecay PisotSpec.RecurrentLoops PisotSpec.LongLoops

noncomputable section

/-- The Pisot tile of a coarse Wilson chart edge. -/
def chartEdgeTile (l : Edge Cover) : PisotSpec.ResetBranching.Tile 4 := (l.2,l.1)

/-- The refined Wilson read of a chart edge is the Pisot descendant row:
its `j`-th fine address is the `j`-th `Below` tile, letter and position. -/
theorem chart_edge_refined_reads_are_below (sigma : PisotSpec.Subst 4) (m : ℕ) (l : Edge Cover)
    (j : Fin (sigma.iter m l.2).length) :
    PisotSpec.ResetBranching.Below sigma m (chartEdgeTile l)
      ((sigma.iter m l.2).get j,
        stop ((sigma.mat^m).mulVec l.1) (positiveWalk ((sigma.iter m l.2).take j.val))) :=
  substitution_occurrence_anchor sigma m (chartEdgeTile l) j

/-- A placed chart edge is a one-member Pisot family over its own
length interval, exactly as in `NoRealTrap.largest_family`. -/
theorem chart_edge_family (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (lengths : sigma.LengthVec beta ell) (l : Edge Cover) :
    Family sigma beta ell (fun a b => a = b)
      (lft ell (chartEdgeTile l)) (rgt ell (chartEdgeTile l)) {chartEdgeTile l} := by
  refine ⟨?_,?_,?_⟩
  · unfold lft rgt
    linarith [lengths.1 (chartEdgeTile l).1]
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    exact ⟨le_rfl,le_rfl⟩
  · intro P hP Q hQ ne
    rw [Finset.mem_singleton] at hP hQ
    exact absurd (hP.trans hQ.symm) ne

set_option maxHeartbeats 2000000 in
/-- The Pisot placement for any placed Wilson family: the contracted
data of `ResetBranching.contracted_data` and `LongLoops.loops_exist`
give one fixed displacement and arbitrarily long pairs of cuts with
the same complete cross-section, inside the inflated family interval.
`RecurrentLoops.copy_tel` then telescopes the two copies to the same
boundary for every additive potential. -/
theorem wilson_family_pisot_placement (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {lo hi : ℝ} {S : Finset (PisotSpec.ResetBranching.Tile 4)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) (some : S.Nonempty) (Mmin : ℕ) :
    let roof := ∑ a : Fin 4, ell a
    ∃ v : Fin 4 → ℤ, 0 < observedLength ell v ∧
      ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), Mmin ≤ M ∧ R ≤ a₁ - a₀ ∧
        beta^M*lo + roof < a₀ ∧ a₁ + observedLength ell v < beta^M*hi ∧
        Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁ ∧
        ∀ {G : Type} [AddCommGroup G] (g : (Fin 4 → ℤ) → G),
          ∑ Q ∈ copy sigma ell M S 0 a₀ a₁, (g (Q.2 + Pi.single Q.1 1) - g Q.2) =
            ∑ Q ∈ copy sigma ell M S v a₀ a₁, (g (Q.2 + Pi.single Q.1 1) - g Q.2) := by
  intro roof
  have expands := pisot.2.1
  obtain ⟨I,fI,H,Bc,_,cutB,decay,fin,_,_⟩ :=
    contracted_data sigma (0 : Fin 4) (by norm_num) pisot irreducible lengths
  have cap (a : Fin 4) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 0).trans_le (cap _)
  obtain ⟨v,v0,_,loops⟩ := loops_exist lengths expands H Bc cutB decay fin F some cap roof0 Mmin
  refine ⟨v,v0,fun R => ?_⟩
  obtain ⟨M,a₀,a₁,hM,_,hR,low,high,A₀,A₁⟩ := loops (max R 0)
  have le : a₀ ≤ a₁ := by linarith [le_max_right R 0]
  refine ⟨M,a₀,a₁,hM,(le_max_left R 0).trans hR,low,high,A₀,A₁,fun g => ?_⟩
  exact copy_tel lengths expands F cap roof0.le le v0.le low high A₀ A₁ g

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open Matrix PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation PisotSpec.OrderedSourceRefinement
  PisotSpec.StaggeredReturnFamily PisotSpec.OrderedResidueSupport PisotSpec.OrderedShiftTurns
  PisotSpec.ExposedPairExclusion PisotSpec.DigitOccupancy PisotSpec.SignedBlockBudget
  PisotSpec.NormGapPacking PisotSpec.LevelBalance PisotSpec.RareJointZero PisotSpec.ResetBranching
  PisotSpec.ForkPersistence PisotSpec.ForkItinerary PisotSpec.TileChains PisotSpec.SlowSpan
  PisotSpec.UnmatchedDecay PisotSpec.RecurrentLoops PisotSpec.LongLoops PisotSpec.NoRealTrap

set_option maxHeartbeats 4000000 in
/-- The Pisot path of `NoRealTrap.only_length` on the Wilson chart tiles:
the largest free family, its long recurring cuts, and the loop between
the two copies, which is closed (`loop_closed`) and slow (`slow_comp`).
Every step is the Pisot step on the same tiles. -/
theorem wilson_largest_family_slow_loop (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (Mmin : ℕ) :
    let roof := ∑ a : Fin 4, ell a
    ∃ (lo hi : ℝ) (S : Finset (Tile 4)), Family sigma beta ell (fun a b => a = b) lo hi S ∧ S.Nonempty ∧
      (∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card) ∧
      ∃ v : Fin 4 → ℤ, 0 < observedLength ell v ∧
        ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), Mmin ≤ M ∧ R ≤ a₁ - a₀ ∧ a₀ + observedLength ell v ≤ a₁ ∧
          beta^M*lo + roof < a₀ ∧ a₁ + observedLength ell v < beta^M*hi ∧
          Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁ ∧
          bd (loop sigma ell M S v a₀ a₁) = 0 ∧ Slow sigma beta (loop sigma ell M S v a₀ a₁) := by
  classical
  intro roof
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ :=
    contracted_data sigma (0 : Fin 4) (by norm_num) pisot irreducible lengths
  obtain ⟨lo,hi,S,F,some,largest⟩ := largest_family (0 : Fin 4) (by norm_num) pisot irreducible lengths
  have cap (a : Fin 4) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 0).trans_le (cap _)
  obtain ⟨v,v0,Hv,loops⟩ := loops_exist lengths expands H Bc cutB decay fin F some cap roof0 Mmin
  refine ⟨lo,hi,S,F,some,largest,v,v0,fun R => ?_⟩
  let U : Finset (Tile 4) := Finset.univ ×ˢ (fin roof (4*(1+Bc))).toFinset
  have zshift : ∀ A : Tile 4, shift 0 A = A := fun A => by simp [shift]
  obtain ⟨M,a₀,a₁,hM,rowH,far,low,high,A₀,A₁⟩ := loops (roof + max R 0 + observedLength ell v)
  have le : a₀ ≤ a₁ := by linarith [le_max_right R 0]
  have gap : a₀ + observedLength ell v ≤ a₁ := by linarith [le_max_right R 0]
  have closed : bd (loop sigma ell M S v a₀ a₁) = 0 :=
    loop_closed lengths expands F cap roof0.le le v0.le low high A₀ A₁
  have rowShift (m : ℕ) (w : Fin 4 → ℤ) (T : Tile 4) : Row sigma m S w T ↔ Row sigma m S 0 (shift w T) := by
    unfold Row; simp only [zshift]
  have zobs := obs_zero ell (n := 4)
  have agree₀ : ∀ C, lft ell C ≤ a₀ → a₀ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
    agree_row lengths hb F A₀ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
  have agree₁ : ∀ C, lft ell C ≤ a₁ → a₁ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
    agree_row lengths hb F A₁ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
  have fine (w : Fin 4 → ℤ) (hw : ∀ k, ‖H ((sigma.mat^k) *ᵥ w)‖ ≤ 2*(1+Bc)) (k : ℕ) (T₂ C : Tile 4)
      (r : Row sigma (M+k) S ((sigma.mat^k) *ᵥ w) T₂) (rC : Row sigma (M+k) S 0 C)
      (h₁ : lft ell C ≤ lft ell T₂) (h₂ : lft ell T₂ < rgt ell C) : shift (-T₂.2) C ∈ U := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,(Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩⟩
    · simp only [shift]
      rw [← sub_eq_add_neg, length_sub]
      have h₂' : lft ell T₂ < lft ell C + ell C.1 := h₂
      unfold lft at h₁ h₂'
      rw [abs_le]
      constructor <;> linarith [cap C.1]
    · simp only [shift]
      rw [← sub_eq_add_neg, map_sub]
      have n₁ := rowH k C rC
      have n₂ := rowH k _ ((rowShift _ _ _).mp r)
      simp only [shift, map_add] at n₂
      have n₃ := Hv k
      have n₃' := hw k
      have n₄ : ‖H T₂.2‖ ≤ (1+Bc) + 2*(1+Bc) := by
        have := norm_sub_le (H T₂.2 + H ((sigma.mat^k) *ᵥ w)) (H ((sigma.mat^k) *ᵥ w))
        rw [add_sub_cancel_right] at this
        linarith
      linarith [norm_sub_le (H C.2) (H T₂.2)]
  have Hneg : ∀ k, ‖H ((sigma.mat^k) *ᵥ (-v))‖ ≤ 2*(1+Bc) := fun k => by
    rw [Matrix.mulVec_neg, map_neg, norm_neg]; exact Hv k
  have slow : Slow sigma beta (loop sigma ell M S v a₀ a₁) := by
    unfold loop
    refine slow_comp lengths expands F largest (U := U) (M := M) (w₁ := 0) (w₂ := v) ?_ ?_ ?_ ?_
    · exact copy_comp cap (by rw [zobs]; linarith) (by rw [zobs]; linarith) (by linarith) high agree₀ agree₁
    · exact copy_comp cap (by linarith) high (by rw [zobs]; linarith) (by rw [zobs]; linarith)
        (fun C h₁ h₂ => (agree₀ C h₁ h₂).symm) (fun C h₁ h₂ => (agree₁ C h₁ h₂).symm)
    · intro k T₂ C r rC h₁ h₂
      refine fine (-v) Hneg k T₂ C ?_ rC h₁ h₂
      rw [Matrix.mulVec_zero, zero_sub] at r
      rw [Matrix.mulVec_neg]; exact r
    · intro k T₂ C r rC h₁ h₂
      refine fine v Hv k T₂ C ?_ rC h₁ h₂
      rw [Matrix.mulVec_zero, sub_zero] at r
      exact r
  exact ⟨M,a₀,a₁,hM,(le_max_left R 0).trans (by linarith [le_max_right R 0]),gap,low,high,A₀,A₁,
    closed,slow⟩


/-- A one-tile Pisot family over its own length interval. -/
theorem single_tile_family (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (lengths : sigma.LengthVec beta ell) (P : Tile 4) :
    Family sigma beta ell (fun a b => a = b) (lft ell P) (rgt ell P) {P} := by
  refine ⟨?_,?_,?_⟩
  · unfold lft rgt
    linarith [lengths.1 P.1]
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨le_rfl,le_rfl⟩
  · intro A hA B hB ne
    rw [Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) ne

theorem word_segment_ab (W : List (Fin 4)) {i j : ℕ} (h : i ≤ j) :
    ab ((W.take j).drop i) = cut W j - cut W i := by
  have e : W.take j = W.take i ++ (W.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (W.take j)]
    rw [List.take_take, min_eq_left h]
  unfold cut
  conv_rhs => rw [e]
  rw [ab_append]
  abel

set_option maxHeartbeats 4000000 in
/-- `copy_tel` on the Wilson routes. The `Agree` cuts of `loops_exist`
for a placed tile give two segments of one inflated word whose end
tiles are translates by the same `v`: a balanced pair. Codex's
`pisot_refined_exchange_local_gauge_receipts` then compares the two
copies link by link in one rail gauge: shared occurrences carry no
cell, each differing occurrence carries at most `D` plaquette cells
(the exterior faces between the copies), and the differing
occurrences are sub-Perron in number. -/
theorem wilson_agree_cuts_copy_tel (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (P : Tile 4) (Mmin : ℕ) :
    let roof := ∑ a : Fin 4, ell a
    ∃ v : Fin 4 → ℤ, 0 < observedLength ell v ∧
      ∀ R : ℝ, ∃ (M i₀ i₁ j₀ j₁ : ℕ), Mmin ≤ M ∧
        let W := sigma.iter M P.1
        i₀ ≤ i₁ ∧ j₀ ≤ j₁ ∧ i₁ < W.length ∧ j₁ < W.length ∧
        R < pos ell W i₁ - pos ell W i₀ + roof ∧
        cut W j₀ = cut W i₀ + v ∧ cut W j₁ = cut W i₁ + v ∧
        ab ((W.take i₁).drop i₀) = ab ((W.take j₁).drop j₀) := by
  classical
  intro roof
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have F := single_tile_family sigma lengths P
  obtain ⟨v,v0,loops⟩ := wilson_family_pisot_placement sigma pisot irreducible lengths F
    (Finset.singleton_nonempty P) Mmin
  refine ⟨v,v0,fun R => ?_⟩
  obtain ⟨M,a₀,a₁,hM,far,low,high,A₀,A₁,_⟩ := loops (max R 0)
  have cap (a : Fin 4) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 0).trans_le (cap _)
  have le : a₀ ≤ a₁ := by linarith [le_max_right R 0]
  let W := sigma.iter M P.1
  have pM := pow_pos hb M
  -- the tile over each cut point is an indexed tile of W
  have atCut (t : ℝ) (h₁ : beta^M*lft ell P ≤ t) (h₂ : t < beta^M*rgt ell P) :
      ∃ i, ∃ hi : i < W.length, tileAt sigma ell M t P =
        (W[i], (sigma.mat^M) *ᵥ P.2 + cut W i) ∧
        beta^M*lft ell P + pos ell W i ≤ t ∧ t < beta^M*lft ell P + pos ell W i + ell W[i] := by
    obtain ⟨⟨i,hi,eq⟩,l,r⟩ := tileAt_spec lengths hb F h₁ h₂ (Finset.mem_singleton_self P)
    refine ⟨i,hi,eq,?_,?_⟩
    · rw [eq,lft_index lengths M P i] at l
      exact l
    · rw [eq] at r
      have hl := lft_index lengths M P i (W[i])
      change observedLength ell ((sigma.mat^M) *ᵥ P.2 + cut W i) = _ at hl
      change t < observedLength ell ((sigma.mat^M) *ᵥ P.2 + cut W i) + ell W[i] at r
      rw [hl] at r
      exact r
  have win (t : ℝ) (h₁ : beta^M*lft ell P + roof < t) (h₂ : t < beta^M*rgt ell P) :
      beta^M*lft ell P ≤ t := by linarith
  have vpos := v0
  obtain ⟨i₀,hi₀,t₀,l₀,r₀⟩ := atCut a₀ (win a₀ low (by linarith)) (by linarith)
  obtain ⟨j₀,hj₀,s₀,m₀,q₀⟩ := atCut (a₀ + observedLength ell v) (by linarith) (by linarith)
  obtain ⟨i₁,hi₁,t₁,l₁,r₁⟩ := atCut a₁ (by linarith) (by linarith)
  obtain ⟨j₁,hj₁,s₁,m₁,q₁⟩ := atCut (a₁ + observedLength ell v) (by linarith) (by linarith)
  -- Agree on a one-tile family: the tile over `a + |v|` is the `v`-shift of the tile over `a`
  have agree (a : ℝ) (A : Agree sigma ell {P} M v a) :
      tileAt sigma ell M (a + observedLength ell v) P = shift v (tileAt sigma ell M a P) := by
    unfold Agree cfg at A
    simp only [Finset.image_singleton] at A
    exact Finset.singleton_inj.mp A
  have shifted (i j : ℕ) (hi : i < W.length) (hj : j < W.length)
      (e : (W[j], (sigma.mat^M) *ᵥ P.2 + cut W j) = shift v (W[i], (sigma.mat^M) *ᵥ P.2 + cut W i)) :
      cut W j = cut W i + v := by
    have e2 := congrArg Prod.snd e
    simp only [shift] at e2
    have := congrArg (fun x => x - (sigma.mat^M) *ᵥ P.2) e2
    simp only [add_sub_cancel_left] at this
    rw [this]
    abel
  have c₀ : cut W j₀ = cut W i₀ + v := shifted i₀ j₀ hi₀ hj₀ (by rw [← s₀,← t₀]; exact agree a₀ A₀)
  have c₁ : cut W j₁ = cut W i₁ + v := shifted i₁ j₁ hi₁ hj₁ (by rw [← s₁,← t₁]; exact agree a₁ A₁)
  -- indices are ordered as the points are
  have i01 : i₀ ≤ i₁ := by
    by_contra! c
    have m := pos_mono ell lengths.1 W (Nat.succ_le_of_lt c)
    rw [Subst.pos_succ ell W i₁ hi₁] at m
    linarith
  have j01 : j₀ ≤ j₁ := by
    by_contra! c
    have m := pos_mono ell lengths.1 W (Nat.succ_le_of_lt c)
    rw [Subst.pos_succ ell W j₁ hj₁] at m
    linarith
  refine ⟨M,i₀,i₁,j₀,j₁,hM,i01,j01,hi₁,hj₁,?_,c₀,c₁,?_⟩
  · have := cap W[i₁]
    linarith [le_max_left R 0]
  · rw [word_segment_ab W i01,word_segment_ab W j01,c₀,c₁]
    abel


open YM YM.Lattice YM.Wilson YM.Next.Foundations in
set_option maxHeartbeats 4000000 in
/-- The whole Wilson `copy_tel`: the two copies of the placed route strip
between the `Agree` cuts, compared in one rail gauge after refinement.
Every copy-0 link is gauge-trivial; every copy-`v` link is paid by its
local plaquette cells (the exterior faces between the copies), at most
`D` of them, none where the copies share the occurrence; and the
differing occurrences are sub-Perron in number. -/
theorem wilson_agree_cuts_copy_tel_receipts (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (P : Tile 4) (Mmin : ℕ) :
    let roof := ∑ a : Fin 4, ell a
    ∃ v : Fin 4 → ℤ, 0 < observedLength ell v ∧
      ∀ R : ℝ, ∃ (M i₀ i₁ j₀ j₁ : ℕ), Mmin ≤ M ∧
        let W := sigma.iter M P.1
        let u := (W.take i₁).drop i₀
        let z₀ := (W.take j₁).drop j₀
        let b : Cover := (sigma.mat^M) *ᵥ P.2 + cut W i₀
        i₀ ≤ i₁ ∧ j₀ ≤ j₁ ∧ R < pos ell W i₁ - pos ell W i₀ + roof ∧
        cut W j₀ = cut W i₀ + v ∧ cut W j₁ = cut W i₁ + v ∧
        ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
          let w := u.flatMap (sigma.iter m)
          let z := z₀.flatMap (sigma.iter m)
          let c := (sigma.mat^m).mulVec b
          ∃ cells : Fin w.length → List (Cover × Step × Step),
            ((Finset.univ.filter fun i : Fin w.length =>
              exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card : ℝ) ≤ ε*beta^m ∧
            (∀ i, (cells i).length ≤
              if exchangeOccurrence c w i ≠ exchangeOccurrence c z i then D else 0) ∧
            ∀ U : CoverConfig SUtwo, let q := wilsonStripFrame U c w
              ∀ i : Fin w.length,
                Lattice.gauge q U ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) = 1 ∧
                returnChord (Lattice.gauge q U ((exchangeOccurrence c z i).2,(exchangeOccurrence c z i).1)) 1 ≤
                  ((cells i).map fun p => returnChord (travel U p.1 (signedReturnPlaquette p.2.1 p.2.2)) 1).sum := by
  intro roof
  obtain ⟨v,v0,cuts⟩ := wilson_agree_cuts_copy_tel sigma pisot irreducible lengths P Mmin
  refine ⟨v,v0,fun R => ?_⟩
  obtain ⟨M,i₀,i₁,j₀,j₁,hM,i01,j01,_,_,far,c₀,c₁,balanced⟩ := cuts R
  exact ⟨M,i₀,i₁,j₀,j₁,hM,i01,j01,far,c₀,c₁,
    pisot_refined_exchange_local_gauge_receipts sigma pisot irreducible lengths _ _ _ balanced⟩


theorem cut_coord_mono (W : List (Fin 4)) (d : Fin 4) {i j : ℕ} (h : i ≤ j) :
    cut W i d ≤ cut W j d := by
  have e := word_segment_ab W h
  have pos : 0 ≤ ab ((W.take j).drop i) d := by simp [ab]
  have := congrFun e d
  simp only [Pi.sub_apply] at this
  linarith

set_option maxHeartbeats 4000000 in
/-- The `Agree` cuts as Wilson dates. Copy `v` is the later window of the
same strip (`sum_copy`), so the two shared windows are `(s,t]` and
`(u,v']`, ordered `s ≤ u ≤ t ≤ v'`, and the two end bands have the same
length, the clock component of the common displacement. -/
theorem wilson_agree_cut_dates (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (P : Tile 4) (clock : Fin 4) (Mmin : ℕ) :
    let roof := ∑ a : Fin 4, ell a
    ∃ v : Fin 4 → ℤ, 0 < observedLength ell v ∧
      ∀ R : ℝ, observedLength ell v + roof ≤ R → ∃ (M i₀ i₁ j₀ j₁ : ℕ), Mmin ≤ M ∧
        let W := sigma.iter M P.1
        let date := fun k : ℕ => ((sigma.mat^M) *ᵥ P.2 + cut W k) clock
        i₀ ≤ j₀ ∧ j₀ ≤ i₁ ∧ i₁ ≤ j₁ ∧ i₁ < W.length ∧ j₁ < W.length ∧
        date i₀ ≤ date j₀ ∧ date j₀ ≤ date i₁ ∧ date i₁ ≤ date j₁ ∧
        date j₀ - date i₀ = v clock ∧ date j₁ - date i₁ = v clock ∧
        R < pos ell W i₁ - pos ell W i₀ + roof ∧
        ab ((W.take i₁).drop i₀) = ab ((W.take j₁).drop j₀) := by
  intro roof
  obtain ⟨v,v0,cuts⟩ := wilson_agree_cuts_copy_tel sigma pisot irreducible lengths P Mmin
  refine ⟨v,v0,fun R big => ?_⟩
  obtain ⟨M,i₀,i₁,j₀,j₁,hM,i01,j01,hi₁,hj₁,far,c₀,c₁,balanced⟩ := cuts R
  let W := sigma.iter M P.1
  have posCut (k : ℕ) : pos ell W k = observedLength ell (cut W k) := pos_cut ell W k
  have pj₀ : pos ell W j₀ = pos ell W i₀ + observedLength ell v := by
    rw [posCut,posCut,c₀,length_add]
  have ij₀ : i₀ ≤ j₀ := by
    by_contra! c
    have := Subst.pos_mono ell lengths.1 W c.le
    linarith
  have ji₁ : j₀ ≤ i₁ := by
    by_contra! c
    have := Subst.pos_mono ell lengths.1 W c.le
    linarith
  have pj₁ : pos ell W j₁ = pos ell W i₁ + observedLength ell v := by
    rw [posCut,posCut,c₁,length_add]
  have ij₁ : i₁ ≤ j₁ := by
    by_contra! c
    have := Subst.pos_mono ell lengths.1 W c.le
    linarith
  refine ⟨M,i₀,i₁,j₀,j₁,hM,ij₀,ji₁,ij₁,hi₁,hj₁,?_,?_,?_,?_,?_,far,balanced⟩
  · simp only [Pi.add_apply]; linarith [cut_coord_mono W clock ij₀]
  · simp only [Pi.add_apply]; linarith [cut_coord_mono W clock ji₁]
  · simp only [Pi.add_apply]; linarith [cut_coord_mono W clock ij₁]
  · simp only [Pi.add_apply,c₀]; ring
  · simp only [Pi.add_apply,c₁]; ring


/-- The two end bands of the shared windows are returns of one common
displacement: both segments have abelianization `v`. This is the
equality of the two boundary terms in `RecurrentLoops.copy_tel`. -/
theorem wilson_agree_end_bands_balanced (W : List (Fin 4)) (v : Fin 4 → ℤ) {i₀ j₀ i₁ j₁ : ℕ}
    (ij₀ : i₀ ≤ j₀) (ij₁ : i₁ ≤ j₁)
    (c₀ : cut W j₀ = cut W i₀ + v) (c₁ : cut W j₁ = cut W i₁ + v) :
    ab ((W.take j₀).drop i₀) = v ∧ ab ((W.take j₁).drop i₁) = v := by
  constructor
  · rw [word_segment_ab W ij₀,c₀]; abel
  · rw [word_segment_ab W ij₁,c₁]; abel

open YM YM.Lattice YM.Wilson YM.Next.Foundations in
/-- The boundary terms of the Wilson `copy_tel`: the two end bands, as a
balanced pair, agree link by link in one rail gauge after refinement,
except at sub-Perron many occurrences, each paid by at most `D` local
plaquette cells. -/
theorem wilson_agree_end_bands_receipts (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (W : List (Fin 4)) (v : Fin 4 → ℤ) {i₀ j₀ i₁ j₁ : ℕ}
    (ij₀ : i₀ ≤ j₀) (ij₁ : i₁ ≤ j₁)
    (c₀ : cut W j₀ = cut W i₀ + v) (c₁ : cut W j₁ = cut W i₁ + v) (b : Cover) :
    let x := (W.take j₀).drop i₀
    let y := (W.take j₁).drop i₁
    ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := x.flatMap (sigma.iter m)
      let z := y.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ cells : Fin w.length → List (Cover × Step × Step),
        ((Finset.univ.filter fun i : Fin w.length =>
          exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card : ℝ) ≤ ε*beta^m ∧
        (∀ i, (cells i).length ≤
          if exchangeOccurrence c w i ≠ exchangeOccurrence c z i then D else 0) ∧
        ∀ U : CoverConfig SUtwo, let q := wilsonStripFrame U c w
          ∀ i : Fin w.length,
            Lattice.gauge q U ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) = 1 ∧
            returnChord (Lattice.gauge q U ((exchangeOccurrence c z i).2,(exchangeOccurrence c z i).1)) 1 ≤
              ((cells i).map fun p => returnChord (travel U p.1 (signedReturnPlaquette p.2.1 p.2.2)) 1).sum := by
  intro x y
  obtain ⟨hx,hy⟩ := wilson_agree_end_bands_balanced W v ij₀ ij₁ c₀ c₁
  exact pisot_refined_exchange_local_gauge_receipts sigma pisot irreducible lengths x y b (hx.trans hy.symm)

end Foundations.Substitutions.WilsonTick

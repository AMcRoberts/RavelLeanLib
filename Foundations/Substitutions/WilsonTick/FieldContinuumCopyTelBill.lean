import Foundations.Substitutions.WilsonTick.FieldContinuumPlacedCopy
import Foundations.Substitutions.WilsonTick.FieldContinuumPisotPlacement

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side}

/-- The history address of one refined occurrence, through the chart:
empty for a clock step, one link otherwise. -/
def occurrenceAddress (L : ℕ) (t : Cover) (Q : PisotSpec.ResetBranching.Tile 4) :
    Finset (PinnedLink L a n) :=
  nativeRailAddresses a n L t {(Q.2,Q.1)}

theorem occurrence_address_card (L : ℕ) (t : Cover) (Q : PisotSpec.ResetBranching.Tile 4) :
    (occurrenceAddress (a := a) (n := n) L t Q).card ≤ 1 :=
  (native_rail_addresses_card_le a n L t _).trans (by simp)

/-- The history addresses of the refined occurrences of a word placed at `c`. -/
def wordAddresses (L : ℕ) (t c : Cover) (w : List Axis) : Finset (PinnedLink L a n) :=
  (Finset.univ : Finset (Fin w.length)).biUnion fun i => occurrenceAddress L t (exchangeOccurrence c w i)

set_option maxHeartbeats 4000000 in
/-- The two copies between the `Agree` cuts, read as history addresses
after refinement, differ in at most `2εβ^m` addresses: twice the
sub-Perron count of differing occurrences from the copy receipts. -/
theorem wilson_agree_copies_address_symmDiff (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u z₀ : List Axis) (b : Cover)
    (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab z₀) (L : ℕ) (t : Cover) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := z₀.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      (((wordAddresses (a := a) (n := n) L t c w) ∆
          ((Finset.univ : Finset (Fin w.length)).biUnion fun i =>
            occurrenceAddress L t (exchangeOccurrence c z i))).card : ℝ) ≤ 2*(ε*beta^m) := by
  obtain ⟨D,receipts⟩ := pisot_refined_exchange_local_gauge_receipts sigma pisot irreducible lengths u z₀ b balanced
  intro ε ε0
  obtain ⟨K,hK⟩ := receipts ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w z c
  obtain ⟨_,count,_,_⟩ := hK m hm
  have card := occurrence_addresses_symmDiff_card (Finset.univ : Finset (Fin w.length))
    (fun i => exchangeOccurrence c w i) (fun i => exchangeOccurrence c z i) (occurrenceAddress (a := a) (n := n) L t)
    (occurrence_address_card L t)
  have cardR : ((((wordAddresses (a := a) (n := n) L t c w) ∆
      ((Finset.univ : Finset (Fin w.length)).biUnion fun i =>
        occurrenceAddress L t (exchangeOccurrence c z i))).card : ℕ) : ℝ) ≤
      2*((Finset.univ.filter fun i : Fin w.length =>
        exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card : ℝ) := by
    exact_mod_cast card
  exact cardR.trans (by linarith [count])


set_option maxHeartbeats 4000000 in
/-- The Wilson `copy_tel`, complete. For a balanced pair of copies
(the two segments between the `Agree` cuts), refined to depth `m` and
placed anywhere in space and time with the carried frame, the mean
held-framed actions of copy `v` and copy `0` differ by at most
`48β·cap·εβ^m`: a sub-Perron bill, uniform in the placements, the
ambient volume and the history length. -/
theorem wilson_agree_copy_tel_bill (hn : 2 ≤ n.val) (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u z₀ : List Axis) (b : Cover)
    (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab z₀) (L : ℕ) (t : Cover) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := z₀.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      let E := wordAddresses (a := a) (n := n) L t c w
      let B := (Finset.univ : Finset (Fin w.length)).biUnion fun i =>
        occurrenceAddress (a := a) (n := n) L t (exchangeOccurrence c z i)
      ∀ (S₁ M₁ S₂ M₂ : ℕ) (r₁ r₂ : Row a n) (H : Finset (PinnedLink L a n))
        (U : ShellInteriorField H → Thread SUtwo a n), Measurable U →
        (∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) → (∀ x ∈ B, 0 < x.1.val ∧ x.1.val < L) →
        Disjoint E H → Disjoint B H →
        |(∫ x, heldFramedMaskAction β (placedCut L S₂ M₂ r₂ H) (placedFrame L S₂ M₂ r₂ H U)
              (placedCut L S₂ M₂ r₂ B) x ∂wilsonStationaryPairPathLaw β (L+S₂+M₂)) -
            ∫ x, heldFramedMaskAction β (placedCut L S₁ M₁ r₁ H) (placedFrame L S₁ M₁ r₁ H U)
              (placedCut L S₁ M₁ r₁ E) x ∂wilsonStationaryPairPathLaw β (L+S₁+M₁)| ≤
          24*β*(2*(ε*beta^m))*(pinnedIncidentCapacity a:ℝ) := by
  intro ε ε0
  obtain ⟨K,hK⟩ := wilson_agree_copies_address_symmDiff (a := a) (n := n) sigma pisot irreducible lengths
    u z₀ b balanced L t ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w z c E B S₁ M₁ S₂ M₂ r₁ r₂ H U Um eIn bIn eH bH
  have mean := wilson_copy_tel_placed_mean hn hβ L S₁ M₁ S₂ M₂ r₁ r₂ H U Um E B eIn bIn eH bH
  refine mean.trans ?_
  have count := hK m hm
  have cap : (0:ℝ) ≤ pinnedIncidentCapacity a := Nat.cast_nonneg _
  have b24 : 0 ≤ 24*β := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count b24) cap

end

end Foundations.Substitutions.WilsonTick

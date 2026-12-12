import Foundations.Spectral.RationalSlabCoercivity
import Foundations.Substitutions.GreedyOrbitFinite
import Foundations.RootIsolationSign

/-!
# Exact lattice-region enumeration, not an enclosing-box horizon

An implementation window supplies finitely many candidates. Only points
passing the region's exact Boolean predicate are retained or counted. The
global completeness theorem requires the certificate-derived coverage
proof; a window is never substituted for the region.

The sample instantiates the existing executable Tarski observation. Its
general semantic specification is still pending in `RootIsolationSign`;
the enumeration theorems do not silently assume that specification.
-/

namespace Foundations.Spectral.RationalLyapunov

open Foundations.Substitutions Foundations.RootIsolation

private def latticeCandidates (n radius : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => (greedyCoordinateValues (radius : ℤ)).toFinset)

def exactRegionPoints (n radius : ℕ) (inside : (Fin n → ℤ) → Bool) : Finset (Fin n → ℤ) :=
  (latticeCandidates n radius).filter (fun v => inside v = true)

def exactRegionCount (n radius : ℕ) (inside : (Fin n → ℤ) → Bool) : ℕ :=
  (exactRegionPoints n radius inside).card

/-- The initial vector is outside the strict principal slab; the region
contains the tail, so the exact region count plus one is the horizon. -/
def exactRegionHorizon (n radius : ℕ) (inside : (Fin n → ℤ) → Bool) : ℕ :=
  exactRegionCount n radius inside+1

theorem mem_exactRegionPoints {n radius : ℕ} {inside : (Fin n → ℤ) → Bool} (v : Fin n → ℤ) :
    v ∈ exactRegionPoints n radius inside ↔ inside v = true ∧ ∀ i, |v i| ≤ (radius : ℤ) := by
  simp only [exactRegionPoints,Finset.mem_filter,latticeCandidates,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨hv,fun i => (mem_greedyCoordinateValues _ _).mp (List.mem_toFinset.mp (h i))⟩
  · rintro ⟨hv,h⟩
    exact ⟨fun i => List.mem_toFinset.mpr ((mem_greedyCoordinateValues _ _).mpr (h i)),hv⟩

/-- With certified coverage, this is exactly the region's lattice-point
set, not an approximant. The computational definition receives no proof. -/
theorem exactRegionPoints_complete {n radius : ℕ} {inside : (Fin n → ℤ) → Bool}
    (hcover : ∀ v, inside v = true → ∀ i, |v i| ≤ (radius : ℤ)) (v : Fin n → ℤ) :
    v ∈ exactRegionPoints n radius inside ↔ inside v = true := by
  rw [mem_exactRegionPoints]
  exact ⟨And.left,fun hv => ⟨hv,hcover v hv⟩⟩

/-- Counting on the actual, exactly filtered carrier. No cardinality of
the enumeration window enters this statement or proof. -/
theorem exactRegion_tail_repeat {n radius : ℕ} {inside : (Fin n → ℤ) → Bool}
    (hcover : ∀ v, inside v = true → ∀ i, |v i| ≤ (radius : ℤ))
    (v : ℕ → Fin n → ℤ) (hmem : ∀ k, inside (v (k+1)) = true) :
    ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ exactRegionHorizon n radius inside ∧ v a = v b := by
  let s := exactRegionPoints n radius inside
  have hmaps : ∀ k ∈ Finset.range (s.card+1), v (k+1) ∈ s := by
    intro k hk
    exact (exactRegionPoints_complete hcover _).mpr (hmem k)
  obtain ⟨a,ha,b,hb,hab,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show s.card < (Finset.range (s.card+1)).card by simp) hmaps
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a+1,b+1,by omega,by omega,by change b+1 ≤ s.card+1;omega,he⟩
  · exact ⟨b+1,a+1,by omega,by omega,by change a+1 ≤ s.card+1;omega,he.symm⟩

def steinSlabMembership {n : ℕ} (p : PolyQ) (root : RationalInterval)
    (H : Matrix (Fin n) (Fin n) ℚ) (tau cap : ℚ) (v : Fin n → ℤ) : Bool :=
  let q := PolyQ.fromIntegerCoeffs ((List.finRange n).map v)
  let s0 := tarskiSignObservation p q root
  let s1 := tarskiSignObservation p (q.sub (PolyQ.fromIntegerCoeffs [1])) root
  if s0 < 0 || !(s1 < 0) then false
  else
    -- The energy is the actual algebraic positive form H + tau*l*lᵀ,
    -- not its value at a rational approximation to the principal root.
    let gap := (PolyQ.fromIntegerCoeffs [1]).scale
        (cap-energy H (fun i => (v i : ℚ))) |>.sub ((q.mul q).scale tau)
    let se := tarskiSignObservation p gap root
    decide (0 ≤ se)

private def floorRootGo (p q : PolyQ) (root : RationalInterval) : ℕ → ℤ → ℤ → ℤ
  | 0,l,_ => l
  | fuel+1,l,u =>
      if l+1 < u then
        let m := (l+u)/2
        let gap := q.sub ((PolyQ.fromIntegerCoeffs [1]).scale (m : ℚ))
        if tarskiSignObservation p gap root < 0 then floorRootGo p q root fuel l m
        else floorRootGo p q root fuel m u
      else l

/-- Whole-number interval search, not polynomial precision refinement. The
internal iteration bound is the integer interval's width. Semantic floor
correctness depends on the same pending Tarski specification. -/
def floorAtRootObservation (p q : PolyQ) (root : RationalInterval) : ℤ :=
  let R : ℚ := 1+max |root.lower| |root.upper|
  let size := (List.range q.coeffs.length).foldl
    (fun a i => a + |q.coeffs.getD i 0| * R^i) 0
  let B := ⌈size⌉₊+1
  floorRootGo p q root (2*B+1) (-(B : ℤ)) (B : ℤ)

private def latticeTupleLists : ℕ → ℕ → List (List ℤ)
  | 0,_ => [[]]
  | n+1,radius => (greedyCoordinateValues (radius : ℤ)).flatMap
      (fun a => (latticeTupleLists n radius).map (fun tail => a :: tail))

private def vectorOfList (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun i => v.getD i.val 0

/-- Enumerate actual strip representatives: each tail has the unique head
`-floor(sum tail_i*beta^i)`. This avoids enumerating a full-dimensional cube.
Only the actual energy/slab predicate determines membership and cardinality.
The observation suffix records that root-sign/floor semantics are pending. -/
def steinRegionPointListsObservation (n radius : ℕ) (p : PolyQ) (root : RationalInterval)
    (H : Matrix (Fin n) (Fin n) ℚ) (tau cap : ℚ) : List (List ℤ) :=
  if n = 0 then [] else
    (latticeTupleLists (n-1) radius).filterMap fun tail =>
      let q := PolyQ.fromIntegerCoeffs (0 :: tail)
      let head := -floorAtRootObservation p q root
      let v := head :: tail
      if |head| ≤ (radius : ℤ) && steinSlabMembership p root H tau cap (vectorOfList n v)
        then some v else none

def steinRegionPointsObservation (n radius : ℕ) (p : PolyQ) (root : RationalInterval)
    (H : Matrix (Fin n) (Fin n) ℚ) (tau cap : ℚ) : Finset (Fin n → ℤ) :=
  ((steinRegionPointListsObservation n radius p root H tau cap).map (vectorOfList n)).toFinset

def steinRegionCountObservation (n radius : ℕ) (p : PolyQ) (root : RationalInterval)
    (H : Matrix (Fin n) (Fin n) ℚ) (tau cap : ℚ) : ℕ :=
  (steinRegionPointsObservation n radius p root H tau cap).card

def steinRegionHorizonObservation (n radius : ℕ) (p : PolyQ) (root : RationalInterval)
    (H : Matrix (Fin n) (Fin n) ℚ) (tau cap : ℚ) : ℕ :=
  steinRegionCountObservation n radius p root H tau cap+1

/-- Exact native computation for the reciprocal-unit example. This is an
observation until the general Tarski bridge supplies its root semantics. -/
def reciprocalUnitRegion : (Fin 2 → ℤ) → Bool :=
  steinSlabMembership (PolyQ.fromIntegerCoeffs [1,-3,1])
    ⟨2618/1000,2619/1000⟩ reciprocalUnitStein.form 1
    (reciprocalUnitStein.augmentedCap reciprocalUnitCompanion ![1,0] ![1,0] 4 1)

-- #eval
--   let cap := reciprocalUnitStein.augmentedCap reciprocalUnitCompanion ![1,0] ![1,0] 4 1
--   let radius := integerNormRadius (cap/(1/10))
--   let points := exactRegionPoints 2 radius reciprocalUnitRegion
--   (points.card,points.card+1)
-- 
-- #eval exactRegionCount 1 2
--   (steinSlabMembership (PolyQ.fromIntegerCoeffs [-2,1]) ⟨2,2⟩ (!![-1]) 2 111)
-- 
-- #eval
--   let cap := reciprocalUnitStein.augmentedCap reciprocalUnitCompanion ![1,0] ![1,0] 4 1
--   let points := steinRegionPointsObservation 2 (integerNormRadius (cap/(1/10)))
--     (PolyQ.fromIntegerCoeffs [1,-3,1]) ⟨2618/1000,2619/1000⟩ reciprocalUnitStein.form 1 cap
--   (points.card,points.card+1,
--     steinRegionPointListsObservation 2 (integerNormRadius (cap/(1/10)))
--       (PolyQ.fromIntegerCoeffs [1,-3,1]) ⟨2618/1000,2619/1000⟩ reciprocalUnitStein.form 1 cap)
-- 
end Foundations.Spectral.RationalLyapunov

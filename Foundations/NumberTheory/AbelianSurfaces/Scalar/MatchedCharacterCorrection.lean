/- Ravel Project, various models
Normalized transfer of a fixed stable trace on actual forward fibres. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterFibre
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterReturn

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "V" => orbitQuotient A d.basis H
local notation "Y" => principalOrbit A d
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false


variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (l k : ℕ) (le : M ≤ l)


def correctedTraceTransfer (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (x : stableTraceDomain A d (n+j) k) : ℂ :=
  let z := traceForwardDomain A d (n+j) k k x
  letI := traceCommonFibre_finite A d n j k z.val
  letI := Fintype.ofFinite (traceCommonFibre A d n j k z.val)
  (∑ y : traceCommonFibre A d n j k z.val,
    traceDomainCharacter A d hm l k le W ann embed n
      (traceCorrectedPoint A d n j k x (traceCommonBranch A d n j k k z y))) /
    Nat.card (traceCommonFibre A d n j k z.val)

set_option maxHeartbeats 420000 in
/-- The normalized transfer of the corrected phase gives the original
stable character on the entire domain. -/
theorem correctedTraceTransfer_value (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (x : stableTraceDomain A d (n+j) k) :
    correctedTraceTransfer A d hm l k le W ann embed n j x =
      traceDomainCharacter A d hm l k le W ann embed (n+j) x := by
  let z := traceForwardDomain A d (n+j) k k x
  let S := traceCommonFibre A d n j k z.val
  let := traceCommonFibre_finite A d n j k z.val
  let := Fintype.ofFinite S
  have : Nonempty S := traceCommonFibre_onto A d n j k z.val
  let c := traceDomainCharacter A d hm l k le W ann embed (n+j) x
  let g (y : S) := traceDomainCharacter A d hm l k le W ann embed n
    (traceCorrectedPoint A d n j k x (traceCommonBranch A d n j k k z y))
  have each (y : S) : g y = c := by
    have ev : traceDomainProjection A d (n+j+k) k z = traceDomainProjection A d (n+j) k x := by
      apply Subtype.ext
      change stableProjection A d (n+j+k) z.val = stableProjection A d (n+j) x.val
      rw [traceForwardDomain_val, stableProjection_forward]
    have proj := (traceCommonBranch_projection A d n j k k z y).trans ev
    exact congrArg (fun w => matchedPhase k embed (traceStableResidue A d hm l k le W ann w))
      (traceCorrectedProjection A d n j k x (traceCommonBranch A d n j k k z y) proj)
  change (∑ y : S, g y) / (Nat.card S : ℂ) = c
  have hn : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Finset.sum_congr rfl (fun y _ => each y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ hn]

set_option maxHeartbeats 430000 in
/-- On the arithmetic cut, the corrected phase is the phase of the actual
matched point with the original target trace. -/
theorem correctedTraceTransfer_cut (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (j : ℕ)
    (x : (C) (l+k+j) k) :
    correctedTraceTransfer A d hm l k le W ann embed (l+k) j
      (fullCutTraceInclusion A d (l+k+j) k x) =
        matchedPhase k embed (matchedCutTrace A d hm l k le W ann
          (matchCut A d hm (l+k) j k (Nat.add_le_add_right le k) x)) := by
  let z := fullCutTraceInclusion A d (l+k+j) k x
  obtain ⟨t, ht, eq⟩ := matched_common_depth_lift A d hm (l+k) j k
    (Nat.add_le_add_right le k) x
  let u := matchCut A d hm (l+k) j k (Nat.add_le_add_right le k) x
  have proj : stableProjection A d (l+k) t.val = stableProjection A d (l+k+j) x.val :=
    (stableProjection_common_forward A d (l+k) j k t.val).symm.trans
      ((congrArg (stableProjection A d (l+k+j+k)) ht).trans
        (stableProjection_forward A d (l+k+j) k x.val))
  have h : stableProjection A d (l+k) u.val = stableProjection A d (l+k+j) x.val := by
    let P := stableProjection A d (l+k)
    let v := stableProjection A d (l+k+j) x.val
    have back : P (backRead A d (l+k) j x.val) = p^j • v :=
      stableProjection_back_read A d (l+k) j x.val
    calc
      P u.val = P (backRead A d (l+k) j x.val + (t.val - p^j • t.val)) := congrArg P eq
      _ = p^j • v + (v - p^j • v) := by rw [map_add, map_sub, map_nsmul, back, proj]
      _ = v := by abel
  have stableEq : traceDomainProjection A d (l+k) k (fullCutTraceInclusion A d (l+k) k u) =
      traceDomainProjection A d (l+k+j) k z := Subtype.ext h
  calc
    _ = traceDomainCharacter A d hm l k le W ann embed (l+k+j) z :=
      correctedTraceTransfer_value A d hm l k le W ann embed (l+k) j z
    _ = matchedPhase k embed (traceDomainResidue A d hm l k le W ann (l+k)
        (fullCutTraceInclusion A d (l+k) k u)) :=
      congrArg (fun v => matchedPhase k embed (traceStableResidue A d hm l k le W ann v)) stableEq.symm
    _ = _ := congrArg (matchedPhase k embed) (traceDomainResidue_cut A d hm l k le W ann u)
theorem correctedTraceTransfer_direction (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ)
    (n j : ℕ) (b : Module.Basis Index O (Integral A p)) (i : Fin 4 × Fin 4)
    (x : stableTraceDomain A d (n+j) k) :
    correctedTraceTransfer A d hm l k le W ann embed n j
      (x + traceDomainDirection A d (n+j) k b i) =
    correctedTraceTransfer A d hm l k le W ann embed n j x *
      traceDomainCharacter A d hm l k le W ann embed n (traceDomainDirection A d n k b i) := by
  rw [correctedTraceTransfer_value, correctedTraceTransfer_value]
  unfold traceDomainCharacter
  change matchedPhase k embed (traceDomainResidue A d hm l k le W ann (n+j)
    (x + traceDomainDirection A d (n+j) k b i)) = _
  rw [map_add, matchedPhase_mul, ← traceForwardDomain_direction A d n j k b i,
    traceDomainResidue_forward]
  rfl

set_option maxHeartbeats 360000 in
/-- The normalized transfer has exactly the matched-cut energy along ANY direction family
`u : J → T k` (including non-`p` place Frobenius directions and arbitrary spanning bases). -/
theorem correctedTraceTransfer_cut_energy_of {J : Type*} [Fintype J] [Nonempty J]
    (W : Four O) (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (embed : Closure →ₐ[ℚ] ℂ) (j : ℕ) (u : J → T k) (x : T k) :
    cyclicTraceEnergy (N := p^k)
      (fun v : T k => correctedTraceTransfer A d hm l k le W ann embed (l+k) j
        (fullCutTraceInclusion A d (l+k+j) k (torsionIntoCut A d (l+k+j) k v)))
      u x =
    cyclicTraceEnergy (N := p^k)
      (fun v : T k => matchedPhase k embed (matchedCutTrace A d hm l k le W ann
        (matchCut A d hm (l+k) j k (Nat.add_le_add_right le k)
          (torsionIntoCut A d (l+k+j) k v))))
      u x :=
  congrArg (fun f : (T k) → ℂ => cyclicTraceEnergy (N := p^k) f u x)
    (funext (fun v : T k => correctedTraceTransfer_cut A d hm l k le W ann embed j
      (torsionIntoCut A d (l+k+j) k v)))

theorem correctedTraceTransfer_cut_energy (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (j : ℕ)
    (b : Module.Basis Index O (Integral A p)) (x : T k) :
    cyclicTraceEnergy (N := p^k)
      (fun v : T k => correctedTraceTransfer A d hm l k le W ann embed (l+k) j
        (fullCutTraceInclusion A d (l+k+j) k (torsionIntoCut A d (l+k+j) k v)))
      (traceDirection A d b k) x =
    cyclicTraceEnergy (N := p^k)
      (fun v : T k => matchedPhase k embed (matchedCutTrace A d hm l k le W ann
        (matchCut A d hm (l+k) j k (Nat.add_le_add_right le k)
          (torsionIntoCut A d (l+k+j) k v))))
      (traceDirection A d b k) x :=
  correctedTraceTransfer_cut_energy_of A d hm l k le W ann embed j (traceDirection A d b k) x

/-- Taking the ratio against an actual backward read gives exactly the
already checked discrepancy character, on the same arithmetic input. -/
theorem correctedTraceTransfer_ratio (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (embed : Closure →ₐ[ℚ] ℂ) (j : ℕ) (f : (Y) (l+k+j) ⟶ (Y) (l+k))
    [IsMonHom f] (x : (C) (l+k+j) k) :
    correctedTraceTransfer A d hm l k le W ann embed (l+k) j
        (fullCutTraceInclusion A d (l+k+j) k x) /
      matchedPhase k embed (matchedCutTrace A d hm l k le W ann (backwardOnFullCut A d (l+k) j k f x)) =
    matchedPhase k embed (matchedTraceDifference A d hm l j k le W ann f x) := by
  let q := matchedCutTrace A d hm l k le W ann
  let u := matchCut A d hm (l+k) j k (Nat.add_le_add_right le k) x
  let v := backwardOnFullCut A d (l+k) j k f x
  rw [correctedTraceTransfer_cut]
  have hz : matchedPhase k embed (q v) ≠ 0 := by
    change embed ((((finiteRootLog ((primitiveRootTower p).primitive k)).symm
      (q v)).toMul.val : Closure)) ≠ 0
    exact (map_ne_zero embed).mpr (Units.ne_zero _)
  change matchedPhase k embed (q u) / matchedPhase k embed (q v) =
    matchedPhase k embed (q (u-v))
  apply (div_eq_iff hz).mpr
  rw [map_sub, ← matchedPhase_mul, sub_add_cancel]

/-- Pulling the corrected transfer back along an actual return lowers
its conductor by that return's gap. -/
theorem correctedTraceTransfer_return_pullback (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (embed : Closure →ₐ[ℚ] ℂ) (n j a : ℕ) (x : stableTraceDomain A d (n+j+a) k) :
    correctedTraceTransfer A d hm l k le W ann embed n j
      (traceBackwardDomain A d (n+j) a k x) =
    traceDomainCharacter A d hm l k le W ann embed (n+j+a) x ^ (p^a) := by
  rw [correctedTraceTransfer_value, traceBackwardDomain_character]

/-- Although its own branches all give the matched phase, averaging that
phase over the actual return fibre cancels the primitive character. -/
theorem correctedTraceTransfer_return_average_zero (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (sc : scalarEndomorphisms A) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (hj : 0 < j) (hk : 0 < k) (X : Four O) (hit : (W * X).trace = 1)
    (z : (V) n) :
    letI := backRead_traceDomain_fibre_finite A d n j k z
    traceFibreAverage (fun x : stableTraceDomain A d (n+j) k => backRead A d n j x.val) z
      (correctedTraceTransfer A d hm l k le W ann embed n j) = 0 := by
  rw [show correctedTraceTransfer A d hm l k le W ann embed n j =
    traceDomainCharacter A d hm l k le W ann embed (n+j) from
    funext (correctedTraceTransfer_value A d hm l k le W ann embed n j)]
  exact traceCanonicalBackward_pushforward_zero A d hm l k le W ann sc embed n j hj hk X hit z

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

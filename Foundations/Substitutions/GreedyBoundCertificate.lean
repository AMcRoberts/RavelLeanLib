import Foundations.Spectral.GeneralHNF
import Foundations.Spectral.RationalSlabCoercivity
import Foundations.Spectral.ExactSteinRegion

/-!
# Relation-indexed, executable greedy bound certificates

This is the arithmetic part of a dominant-contracting certificate, not a dominant-contracting admission
test. Acceptance checks the Stein defect and uniform slab coercivity for
the actual power-basis companion matrix. Producing such data for every
internal method relation remains a separate completeness obligation.
Neither the unproved Tarski observation nor a root-count observation is
used to assert semantic root isolation in this checker.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.RootIsolation

/-- Reuse the library's power-basis companion, with the relation's sign
convention converted once. This is not the reversed-row companion. -/
def greedyBoundMatrix (rel : List ℤ) : Matrix (Fin rel.length) (Fin rel.length) ℚ :=
  fun i j => (betaCompanionMatrix ⟨rel.length, rel.map Neg.neg⟩ i j : ℚ)

def greedyBoundUnit (rel : List ℤ) : Fin rel.length → ℚ :=
  fun i => if i.val = 0 then 1 else 0

structure GreedyBoundCertificate (rel : List ℤ) where
  stein : SteinCertificate rel.length
  slab : SlabCoercivityCertificate rel.length

def GreedyBoundCertificate.geometryCheck {rel : List ℤ} (C : GreedyBoundCertificate rel) : Bool :=
  decide (0 < rel.length ∧ 1 < C.slab.lower ∧
    C.stein.check (greedyBoundMatrix rel) = true ∧ C.slab.check C.stein.form = true)

/-- Exact endpoint signs; on the dominant-contracting existence set the only real root
above one is the principal root, so this brackets that root. -/
def GreedyBoundCertificate.rootBracketCheck {rel : List ℤ} (C : GreedyBoundCertificate rel) : Bool :=
  decide ((quotientRelationPolynomial rel).eval C.slab.lower < 0 ∧
    0 < (quotientRelationPolynomial rel).eval C.slab.upper)

def GreedyBoundCertificate.check {rel : List ℤ} (C : GreedyBoundCertificate rel) : Bool :=
  C.geometryCheck && C.rootBracketCheck

/-- A digit ceiling, not a state-space approximation. The principal root
is at most the checked bracket's upper endpoint. -/
def GreedyBoundCertificate.digitBound {rel : List ℤ} (C : GreedyBoundCertificate rel) : ℚ :=
  (⌈C.slab.upper⌉₊ : ℚ)

def GreedyBoundCertificate.cap {rel : List ℤ} (C : GreedyBoundCertificate rel) : ℚ :=
  C.stein.augmentedCap (greedyBoundMatrix rel) (greedyBoundUnit rel)
    (greedyBoundUnit rel) C.digitBound C.slab.tau

/-- An enumeration window only. The horizon must count the filtered
ellipsoid-slab lattice points, never this window's cardinality. -/
def GreedyBoundCertificate.radius {rel : List ℤ} (C : GreedyBoundCertificate rel) : ℕ :=
  integerNormRadius (C.cap / C.slab.margin)

theorem GreedyBoundCertificate.checked {rel : List ℤ} (C : GreedyBoundCertificate rel)
    (hc : C.check = true) :
    0 < rel.length ∧ 1 < C.slab.lower ∧
      C.stein.check (greedyBoundMatrix rel) = true ∧ C.slab.check C.stein.form = true :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1

theorem GreedyBoundCertificate.bracket_checked {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) :
    (quotientRelationPolynomial rel).eval C.slab.lower < 0 ∧
      0 < (quotientRelationPolynomial rel).eval C.slab.upper :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2

/-- Q-native soundness of the accepted bound data. The scalar slab witness
is rational; this theorem makes no assertion that a midpoint is a root.
The separate real bridge supplies the actual-root version. -/
theorem GreedyBoundCertificate.bounds_point {rel : List ℤ} (C : GreedyBoundCertificate rel)
    (hc : C.check = true) (v : Fin rel.length → ℤ) (t : ℚ)
    (ht : C.slab.lower ≤ t ∧ t ≤ C.slab.upper)
    (he : energy C.stein.form (fun i => (v i : ℚ)) +
      C.slab.tau * (powerEvaluation t (fun i => (v i : ℚ)))^2 ≤ C.cap) :
    ∀ i, |v i| ≤ (C.radius : ℤ) := by
  have hs := C.checked hc
  have hb := C.slab.coercivity C.stein.form hs.2.2.2 t ht (fun i => (v i : ℚ))
  have hm : 0 < C.slab.margin := (of_decide_eq_true hs.2.2.2).2.2.1
  apply integerNormRadius_bound
  apply (le_div_iff₀ hm).mpr
  nlinarith

/-- Uniform Q-native energy bound for the integer driven orbit. No root
or sign oracle is needed for this arithmetic assertion. -/
theorem GreedyBoundCertificate.driven_orbit_bound {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (v : ℕ → Fin rel.length → ℤ) (d : ℕ → ℚ)
    (hinit : (fun i => (v 0 i : ℚ)) = greedyBoundUnit rel)
    (hd : ∀ k, |d k| ≤ C.digitBound)
    (hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      (greedyBoundMatrix rel).mulVec (fun i => (v k i : ℚ)) - d k • greedyBoundUnit rel) :
    ∀ k, energy C.stein.form (fun i => (v k i : ℚ)) + C.slab.tau ≤ C.cap := by
  have hs := C.checked hc
  have hD : 0 ≤ C.digitBound := by unfold digitBound; positivity
  have htau : 0 ≤ C.slab.tau := (of_decide_eq_true hs.2.2.2).2.1
  obtain ⟨ha,hi,hcap⟩ := C.stein.augmented_cap_rule (greedyBoundMatrix rel)
    hs.2.2.1 (greedyBoundUnit rel) (greedyBoundUnit rel) C.digitBound C.slab.tau
  intro k
  induction k with
  | zero => rw [hinit]; exact hi
  | succ k ih =>
    have hr := C.stein.driven_recurrence (greedyBoundMatrix rel) hs.2.2.1
      (greedyBoundUnit rel) (fun i => (v k i : ℚ)) C.digitBound (d k) hD (hd k)
    rw [← hstep k] at hr
    have hmono := mul_le_mul_of_nonneg_left ih ha
    have hprev := mul_le_mul_of_nonneg_left
      (show energy C.stein.form (fun i => (v k i : ℚ)) ≤
        energy C.stein.form (fun i => (v k i : ℚ)) + C.slab.tau by linarith) ha
    change (1-C.stein.margin/(2*C.stein.upperFactor))*C.cap +
      C.stein.driftBudget (greedyBoundMatrix rel) (greedyBoundUnit rel) C.digitBound +
      C.slab.tau ≤ C.cap at hcap
    linarith

def reciprocalGreedyBound : GreedyBoundCertificate [-1, 3] where
  stein := reciprocalUnitStein
  slab := reciprocalUnitSlab

/-! Small exact LDL proposals used only for executable regression fixtures.
The checker, rather than any unproved property of LDL, validates them. -/
private def slabProposalTwo (H : Matrix (Fin 2) (Fin 2) ℚ) (lo hi : ℚ) :
    SlabCoercivityCertificate 2 :=
  let J := H + powerGram 2 ((lo+hi)/2) - (1/5 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  let a := J 0 0
  let b := J 0 1
  { lower := lo, upper := hi, tau := 1, margin := 1/10,
    factor := !![1,b/a;0,1], weights := ![a,J 1 1-b^2/a] }

private def slabProposalThree (H : Matrix (Fin 3) (Fin 3) ℚ) (lo hi : ℚ) :
    SlabCoercivityCertificate 3 :=
  let J := H + powerGram 3 ((lo+hi)/2) - (1/5 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  let a := J 0 0
  let b := J 0 1 / a
  let c := J 0 2 / a
  let e := J 1 1 - a*b^2
  let f := (J 1 2-a*b*c)/e
  { lower := lo, upper := hi, tau := 1, margin := 1/10,
    factor := !![1,b,c;0,1,f;0,0,1], weights := ![a,e,J 2 2-a*c^2-e*f^2] }

def fibonacciGreedyBound : GreedyBoundCertificate [1,1] :=
  let H : Matrix (Fin 2) (Fin 2) ℚ := !![1,-1;-1,0]
  { stein := { form := H, factor := 1, weights := ![1/2,1/2], margin := 1/2 },
    slab := slabProposalTwo H (1618033/1000000) (1618034/1000000) }

def plasticGreedyBound : GreedyBoundCertificate [1,1,0] :=
  let H : Matrix (Fin 3) (Fin 3) ℚ := !![4,-3,0;-3,3,-3;0,-3,2]
  { stein := { form := H, factor := 1, weights := ![1/2,1/2,1/2], margin := 1/2 },
    slab := slabProposalThree H (1324717/1000000) (1324718/1000000) }

def spectreGreedyBound : GreedyBoundCertificate [-1,8] :=
  let H : Matrix (Fin 2) (Fin 2) ℚ := !![1,1/8;1/8,0]
  { stein := { form := H, factor := !![1,1/2;0,1], weights := ![1/2,3/8], margin := 1/2 },
    slab := slabProposalTwo H (7872983/1000000) (7872984/1000000) }

-- #eval (fibonacciGreedyBound.check, plasticGreedyBound.check, spectreGreedyBound.check)
-- #eval ((fibonacciGreedyBound.cap, fibonacciGreedyBound.radius),
--   (plasticGreedyBound.cap, plasticGreedyBound.radius),
--   (spectreGreedyBound.cap, spectreGreedyBound.radius))
-- 
-- #eval (reciprocalGreedyBound.check, reciprocalGreedyBound.digitBound,
--   reciprocalGreedyBound.cap, reciprocalGreedyBound.radius)
-- #eval ([([1,1] : List ℤ), [1,1,0], [-1,3], [-1,8]]).map fun rel =>
--   (rel, (List.finRange rel.length).map fun i =>
--     (List.finRange rel.length).map fun j => greedyBoundMatrix rel i j)
-- 
/-! Regression exposing why the current observation cannot have an
unrestricted isolated-root specification: the unique root is the lower
endpoint, and the raw variation difference reports zero for q = 1.
Our certificate's strict endpoint signs exclude this case, but the general
sign API must handle it explicitly, not assume the discrepancy away. -/
-- #eval
--   let p := PolyQ.fromIntegerCoeffs [-1,1]
--   let q := PolyQ.fromIntegerCoeffs [1]
--   (rootCountIncludingEndpoints p 1 2,
--     tarskiSignObservation p q ⟨1,2⟩, rationalSign (q.eval 1))
-- 
end Foundations.Substitutions

/- Ravel Project, various models
The fixed origin trace and its distinct phases on growing orbit cosets. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterCorrection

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
local notation "T" => torsionQuad (p := p) A

/-- Fix the precision before taking any of the geometric quotients. -/
def originTraceDomain (k : ℕ) : AddSubgroup (Quad A) :=
  (stableLayer A d k).comap (stableRead A d)

def originTraceProjection (k : ℕ) : originTraceDomain A d k →+ stableLayer A d k :=
  ((stableRead A d).comp (originTraceDomain A d k).subtype).codRestrict _
    (fun x => x.property)

theorem originTraceDomain_contains (n k : ℕ) {u v : Quad A}
    (hu : u ∈ (K) n) (hv : p^k • v = 0) : u+v ∈ originTraceDomain A d k := by
  change stableRead A d (u+v) ∈ stableLayer A d k
  rw [map_add, (stable_zero A d u).mpr ⟨n,hu⟩, zero_add]
  exact ⟨v,hv,rfl⟩

def originTorsion (k : ℕ) : T k →+ originTraceDomain A d k :=
  (T k).subtype.codRestrict _ (fun x => ⟨x.val,x.property,rfl⟩)

def originOrbitKernel (n k : ℕ) : (K) n →+ originTraceDomain A d k :=
  ((K) n).subtype.codRestrict _ (fun x => by
    have e := (stable_zero A d x.val).mpr ⟨n,x.property⟩
    change stableRead A d x.val ∈ stableLayer A d k
    rw [e]
    exact (stableLayer A d k).zero_mem)

theorem originTraceProjection_kernel (n k : ℕ) (x : (K) n) :
    originTraceProjection A d k (originOrbitKernel A d n k x) = 0 := by
  apply Subtype.ext
  exact (stable_zero A d x.val).mpr ⟨n,x.property⟩

variable {M : ℕ}

def originTraceResidue (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0) :
    originTraceDomain A d k →+ ZMod (p^k) :=
  (traceStableResidue A d hm l k le W ann).comp (originTraceProjection A d k)

theorem originTraceResidue_on_torsion (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0) (x : T k) :
    originTraceResidue A d hm l k le W ann (originTorsion A d k x) =
      traceOnTorsion A d W k x := by
  exact traceDomainResidue_torsion A d hm l k le W ann (l+k) x

/-- All points in the coset of a cyclic representative carry the same
residue, independently of the depth of the orbit kernel. -/
theorem originTrace_cyclic_coset (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (n : ℕ) (a : ZMod (p^k)) (u : (K) n) :
    originTraceResidue A d hm l k le W ann
      (a.val • originTorsion A d k (traceTuple A d k X) + originOrbitKernel A d n k u) = a := by
  let r := originTraceResidue A d hm l k le W ann
  have zero : r (originOrbitKernel A d n k u) = 0 := by
    change traceStableResidue A d hm l k le W ann
      (originTraceProjection A d k (originOrbitKernel A d n k u)) = 0
    rw [originTraceProjection_kernel, map_zero]
  have one : r (originTorsion A d k (traceTuple A d k X)) = 1 := by
    change traceDomainResidue A d hm l k le W ann (l+k)
      (traceTorsionDomain A d (l+k) k (traceTuple A d k X)) = 1
    rw [traceDomainResidue_tensor,hit,map_one]
  change r (_ + _) = _
  rw [map_add, map_nsmul, zero, add_zero, one, nsmul_one, ZMod.natCast_zmod_val]

/-- In the original geometric tuple space the translated subsets are
disjoint for distinct phases, even after projecting by the moving kernel. -/
theorem originTrace_cyclic_distinct_quotient (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (n k : ℕ) (a b : ZMod (p^k)) (u v : (K) n)
    (eq : (Q) n (a.val • matrixPoints A d.basis k X + u.val) =
      (Q) n (b.val • matrixPoints A d.basis k X + v.val)) : a = b := by
  let x := (Q) n (matrixPoints A d.basis k X)
  have hu := (project_zero A d.basis H n _).mpr u.property
  have hv := (project_zero A d.basis H n _).mpr v.property
  have h : a.val • x = b.val • x := by
    simpa only [map_add, map_nsmul, hu, hv, add_zero, x] using eq
  have order : addOrderOf x = p^k := primitive_trace_point_order A d W X hit ann n k
  have modEq : (a.val : ℤ) % (addOrderOf x : ℕ) = (b.val : ℤ) % (addOrderOf x : ℕ) :=
    (zsmul_eq_zsmul_iff_modEq).mp (by simpa only [natCast_zsmul] using h)
  have e : (a.val : ℤ) % (p^k : ℕ) = (b.val : ℤ) % (p^k : ℕ) :=
    congrArg (fun N : ℕ => (a.val : ℤ) % N = (b.val : ℤ) % N) order ▸ modEq
  have am : (a.val : ℤ) < (p^k : ℕ) := by exact_mod_cast a.val_lt
  have bm : (b.val : ℤ) < (p^k : ℕ) := by exact_mod_cast b.val_lt
  have ev : a.val = b.val := by
    rw [Int.emod_eq_of_lt (by positivity) am, Int.emod_eq_of_lt (by positivity) bm] at e
    exact_mod_cast e
  exact ZMod.val_injective (p^k) ev

theorem originTrace_distinct_phases (embed : Closure →ₐ[ℚ] ℂ) (k : ℕ) :
    Function.Injective (matchedPhase (p := p) k embed) := by
  intro a b eq
  let L := finiteRootLog ((primitiveRootTower p).primitive k)
  apply L.symm.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact embed.injective eq

/-- The two origin cosets at precision one already have different phase,
for every kernel depth and for every representative of either coset. -/
theorem originTrace_first_cosets_distinct (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l : ℕ) (le : M ≤ l) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (embed : Closure →ₐ[ℚ] ℂ) (n : ℕ) (u v : (K) n) :
    matchedPhase 1 embed (originTraceResidue A d hm l 1 le W ann
      (0 + originOrbitKernel A d n 1 u)) ≠
    matchedPhase 1 embed (originTraceResidue A d hm l 1 le W ann
      (originTorsion A d 1 (traceTuple A d 1 X) + originOrbitKernel A d n 1 v)) := by
  have e₀ := originTrace_cyclic_coset A d hm l 1 le W X hit ann n 0 u
  have e₁ := originTrace_cyclic_coset A d hm l 1 le W X hit ann n 1 v
  simp only [ZMod.val_zero, zero_nsmul] at e₀
  have hp : 1 < p^1 := by simpa using (Fact.out : p.Prime).one_lt
  have : Fact (1 < p^1) := ⟨hp⟩
  simp only [ZMod.val_one, one_nsmul] at e₁
  rw [e₀,e₁]
  exact (originTrace_distinct_phases (p := p) embed 1).ne zero_ne_one

/-- The quotient of the common-depth leg on the original fourfold
identifies two tuples exactly when their difference lies in the later kernel. -/
theorem origin_commonForward_fibre (m j k : ℕ) (a b : Quad A) :
    quotientReading A d (matchedCommonForward A d m j k) ((Q) m a) =
      quotientReading A d (matchedCommonForward A d m j k) ((Q) m b) ↔
        b-a ∈ (K) (m+j+k) := by
  rw [matchedCommonForward_read, matchedCommonForward_read, project_eq_iff]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

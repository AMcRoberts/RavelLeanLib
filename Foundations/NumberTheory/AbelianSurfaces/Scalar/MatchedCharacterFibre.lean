/- Ravel Project, various models
Normalized transfer of a fixed stable trace on actual forward fibres. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterTransfer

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
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false


theorem traceCommon_geometric_ker (n j s : ℕ) :
    (quotientReading A d (matchedCommonForward A d n j s)).ker =
      ((K) (n+j+s)).map ((Q) n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) n) x
    have ex : (Q) n v = x := e
    have zero := AddMonoidHom.mem_ker.mp hx
    rw [← ex, matchedCommonForward_read] at zero
    exact ⟨v,(project_zero A d.basis H _ _).mp zero,ex⟩
  · rintro ⟨v,hv,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [matchedCommonForward_read]
    exact (project_zero A d.basis H _ _).mpr hv

/-- The denominator for any nonempty common-depth fibre is the size of
the actual image of the later orbit kernel. -/
theorem traceCommon_geometric_fibre_card (n j s : ℕ) (y : (V) n) :
    let f := quotientReading A d (matchedCommonForward A d n j s)
    Nat.card {x : (V) n // f x = f y} = Nat.card (((K) (n+j+s)).map ((Q) n)) := by
  let f := quotientReading A d (matchedCommonForward A d n j s)
  let e : f.ker ≃ {x : (V) n // f x = f y} :=
    { toFun := fun x => ⟨y+x.val,by rw [map_add, AddMonoidHom.mem_ker.mp x.property, add_zero]⟩
      invFun := fun x => ⟨x.val-y,AddMonoidHom.mem_ker.mpr (by rw [map_sub,x.property,sub_self])⟩
      left_inv := fun x => Subtype.ext (by change y+x.val-y = _; abel)
      right_inv := fun x => Subtype.ext (by change y+(x.val-y) = _; abel) }
  exact (Nat.card_congr e).symm.trans (congrArg (fun B : AddSubgroup ((V) n) => Nat.card B)
    (traceCommon_geometric_ker A d n j s))

/-- The actual geometric fibre over the specified stable target. -/
abbrev traceCommonFibre (n j s : ℕ) (z : (V) (n+j+s)) :=
  {x : (V) n // quotientReading A d (matchedCommonForward A d n j s) x = z}

theorem traceCommonFibre_onto (n j s : ℕ) (z : (V) (n+j+s)) :
    Nonempty (traceCommonFibre A d n j s z) := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) (n+j+s)) z
  exact ⟨⟨(Q) n v,(matchedCommonForward_read A d n j s v).trans e⟩⟩

theorem traceCommonFibre_finite (n j s : ℕ) (z : (V) (n+j+s)) :
    Finite (traceCommonFibre A d n j s z) := by
  let f := quotientReading A d (matchedCommonForward A d n j s)
  let y := (traceCommonFibre_onto A d n j s z).some
  have : Finite f.ker := Set.finite_coe_iff.mpr (by
    change ((quotientReading A d (matchedCommonForward A d n j s)).ker : Set ((V) n)).Finite
    rw [traceCommon_geometric_ker]
    exact (kernel_finite A d.basis H (n+j+s)).image ((Q) n))
  let g (x : traceCommonFibre A d n j s z) : f.ker :=
    ⟨x.val-y.val,AddMonoidHom.mem_ker.mpr (by rw [map_sub,x.property,y.property,sub_self])⟩
  exact Finite.of_injective g (fun _ _ h => Subtype.ext
    (sub_left_inj.mp (congrArg (fun a : f.ker => a.val) h)))

/-- Every point of the genuine fibre lies in the preimage of the same
stable layer, regardless of its order in the source quotient. -/
def traceCommonBranch (n j s k : ℕ) (z : stableTraceDomain A d (n+j+s) k)
    (y : traceCommonFibre A d n j s z.val) : stableTraceDomain A d n k :=
  ⟨y.val, by
    change stableProjection A d n y.val ∈ stableLayer A d k
    exact ((stableProjection_common_forward A d n j s y.val).symm.trans
      (congrArg (stableProjection A d (n+j+s)) y.property)).symm ▸ z.property⟩

theorem traceCommonBranch_projection (n j s k : ℕ) (z : stableTraceDomain A d (n+j+s) k)
    (y : traceCommonFibre A d n j s z.val) :
    traceDomainProjection A d n k (traceCommonBranch A d n j s k z y) =
      traceDomainProjection A d (n+j+s) k z := by
  apply Subtype.ext
  change stableProjection A d n y.val = stableProjection A d (n+j+s) z.val
  exact (stableProjection_common_forward A d n j s y.val).symm.trans
    (congrArg (stableProjection A d (n+j+s)) y.property)

def traceCorrectedPoint (n j k : ℕ) (x : stableTraceDomain A d (n+j) k)
    (y : stableTraceDomain A d n k) : stableTraceDomain A d n k :=
  traceBackwardDomain A d n j k x + (y - p^j • y)

theorem traceCorrectedProjection (n j k : ℕ) (x : stableTraceDomain A d (n+j) k)
    (y : stableTraceDomain A d n k)
    (branch : traceDomainProjection A d n k y = traceDomainProjection A d (n+j) k x) :
    traceDomainProjection A d n k (traceCorrectedPoint A d n j k x y) =
      traceDomainProjection A d (n+j) k x := by
  let P := traceDomainProjection A d n k
  let v := traceDomainProjection A d (n+j) k x
  let u := traceBackwardDomain A d n j k x
  change P (u+(y-p^j • y)) = v
  calc
    P (u+(y-p^j • y)) = P u + (P y - p^j • P y) := by
      rw [map_add, map_sub, map_nsmul]
    _ = p^j • v + (v - p^j • v) :=
      congrArg₂ (· + ·) (traceDomainProjection_backward A d n j k x)
        (congrArg (fun w => w - p^j • w) branch)
    _ = v := by abel

/-- A fixed tensor direction `B : Four O` acts by the same geometric point on every
quotient of the tower. -/
def traceDomainDirection_of (n k : ℕ) (B : Four O) : stableTraceDomain A d n k :=
  traceTorsionDomain A d n k (traceMatrixDirection A d k B)

/-- Specialization of `traceDomainDirection_of` to the coordinate basis direction `i`. -/
def traceDomainDirection (n k : ℕ) (b : Module.Basis Index O (Integral A p))
    (i : Fin 4 × Fin 4) : stableTraceDomain A d n k :=
  traceDomainDirection_of A d n k (traceDirectionBasis A d b i)

theorem traceForwardDomain_direction_of (n j k : ℕ) (B : Four O) :
    traceForwardDomain A d n j k (traceDomainDirection_of A d n k B) =
      traceDomainDirection_of A d (n+j) k B := by
  apply Subtype.ext
  rw [traceForwardDomain_val]
  unfold traceDomainDirection_of
  rw [traceTorsionDomain_val, traceTorsionDomain_val, traceForwardRead, matchedForward_read, ptStepK_mk]

theorem traceForwardDomain_direction (n j k : ℕ) (b : Module.Basis Index O (Integral A p))
    (i : Fin 4 × Fin 4) :
    traceForwardDomain A d n j k (traceDomainDirection A d n k b i) =
      traceDomainDirection A d (n+j) k b i := by
  unfold traceDomainDirection
  exact traceForwardDomain_direction_of A d n j k (traceDirectionBasis A d b i)

theorem traceBackwardDomain_direction_of (n j k : ℕ) (B : Four O) :
    traceBackwardDomain A d n j k (traceDomainDirection_of A d (n+j) k B) =
      p^j • traceDomainDirection_of A d n k B := by
  apply Subtype.ext
  change backRead A d n j ((Q) (n+j) (traceMatrixDirection A d k B).val) =
    p^j • (Q) n (traceMatrixDirection A d k B).val
  rw [back_read, map_nsmul]

theorem traceBackwardDomain_direction (n j k : ℕ) (b : Module.Basis Index O (Integral A p))
    (i : Fin 4 × Fin 4) :
    traceBackwardDomain A d n j k (traceDomainDirection A d (n+j) k b i) =
      p^j • traceDomainDirection A d n k b i :=
  traceBackwardDomain_direction_of A d n j k (traceDirectionBasis A d b i)

private def translateTraceFibre {G L : Type} [AddCommGroup G] [AddCommGroup L]
    (f : G →+ L) (x v : L) (u : G) (e : f u = v) :
    {y // f y = x} ≃ {y // f y = x+v} where
  toFun y := ⟨y.val+u, (map_add f _ _).trans (congrArg₂ (· + ·) y.property e)⟩
  invFun y := ⟨y.val-u, (map_sub f _ _).trans
    ((congrArg₂ (· - ·) y.property e).trans (add_sub_cancel_right _ _))⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

set_option maxHeartbeats 360000 in
/-- Translation by any matrix direction `B : Four O` permutes the genuine branches over the
translated point. Its inverse is translation by the negative direction. -/
def traceCommonDirectionEquiv_of (n j k : ℕ) (B : Four O) (x : (V) (n+j+k)) :
    traceCommonFibre A d n j k x ≃
      traceCommonFibre A d n j k (x + (Q) (n+j+k) (traceMatrixDirection A d k B).val) := by
  let F := quotientReading A d (matchedCommonForward A d n j k)
  let u := (Q) n (traceMatrixDirection A d k B).val
  let v := (Q) (n+j+k) (traceMatrixDirection A d k B).val
  have e : F u = v := matchedCommonForward_read A d n j k _
  exact translateTraceFibre F x v u e

/-- Translation by a coordinate basis direction permutes the genuine branches over the
translated point. Its inverse is translation by the negative direction. -/
def traceCommonDirectionEquiv (n j k : ℕ) (b : Module.Basis Index O (Integral A p))
    (i : Fin 4 × Fin 4) (x : (V) (n+j+k)) :
    traceCommonFibre A d n j k x ≃
      traceCommonFibre A d n j k (x + (Q) (n+j+k) (traceDirection A d b k i).val) :=
  traceCommonDirectionEquiv_of A d n j k (traceDirectionBasis A d b i) x

/-- Under directional translation by any `B : Four O`, the corrected output is
translated by the original target direction, before applying the trace. -/
theorem traceCorrectedPoint_direction_of (n j k : ℕ) (B : Four O)
    (x : stableTraceDomain A d (n+j) k) (y : stableTraceDomain A d n k) :
    traceCorrectedPoint A d n j k (x + traceDomainDirection_of A d (n+j) k B)
      (y + traceDomainDirection_of A d n k B) =
        traceCorrectedPoint A d n j k x y + traceDomainDirection_of A d n k B := by
  unfold traceCorrectedPoint
  rw [map_add, traceBackwardDomain_direction_of, nsmul_add]
  abel

/-- Under the same directional translation the corrected output is
translated by the original target direction, before applying the trace. -/
theorem traceCorrectedPoint_direction (n j k : ℕ) (b : Module.Basis Index O (Integral A p))
    (i : Fin 4 × Fin 4) (x : stableTraceDomain A d (n+j) k) (y : stableTraceDomain A d n k) :
    traceCorrectedPoint A d n j k (x + traceDomainDirection A d (n+j) k b i)
      (y + traceDomainDirection A d n k b i) =
        traceCorrectedPoint A d n j k x y + traceDomainDirection A d n k b i :=
  traceCorrectedPoint_direction_of A d n j k (traceDirectionBasis A d b i) x y


end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

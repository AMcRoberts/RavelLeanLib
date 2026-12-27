/- Ravel Project, various models
Separate shifts of the three tensor inputs along one indexed itinerary. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceCarries

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix
open Foundations.Substitutions.Model PairedOccurrenceEnumeration
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section

namespace LatticePool

variable {n : ℕ} {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "V" => Fin n → ℤ
local notation "E" => (ℕ × ℕ) × PairState (Fin n) ℝ

/-- Shift only the initial correction. The proof reuses the child at
each step, so the transported shift is on the same indexed itinerary. -/
theorem indexedLivePath_shift_correction {h : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a h i c j z) (u : V) :
    P.indexedLivePath a h i (c+u) j (z + F.mat^h *ᵥ u) := by
  induction h generalizing i c u with
  | zero =>
    obtain ⟨eq,rfl⟩ := path
    exact ⟨eq,by simp⟩
  | succ h ih =>
    obtain ⟨e,he,l,hl,rest⟩ := path
    have tail := ih rest (F.mat *ᵥ u)
    refine ⟨e,he,l,hl,?_⟩
    rw [mulVec_add, add_right_comm (F.mat *ᵥ c), pow_succ, ← mulVec_mulVec]
    exact tail

section Laurent

variable {R J : Type*} [CommRing R] [Fintype J]
local notation "Lau₃" => AddMonoidAlgebra R (Fin 3 → ℤ)

/-- Three independent cuts can have different starts and use different
indexed paths. On a shared terminal state their Laurent shifts have
one common transported monomial. The remaining exponents only use the
finite endpoint displacements. -/
theorem indexedHistory_laurent_support (h : ℕ)
    (start : Fin 3 → (C).NC) (initial : Fin 3 → V)
    (endpoint : J → (C).NC) (correction : J → Fin 3 → V)
    (path : ∀ j r, P.indexedLivePath a h (start r) (initial r) (endpoint j) (correction j r))
    (θ : Fin 3 → V →+ ℤ) (coeff : J → R) :
    let transported : Fin 3 → ℤ := fun r =>
      θ r (F.mat^h *ᵥ (P.offset (start r).val + initial r))
    let exponent : (C).NC → Fin 3 → ℤ := fun q r => - θ r (P.offset q.val)
    ∃ H : Lau₃, H.coeff.support.card ≤ Fintype.card (C).NC ∧
      (∀ x ∈ H.coeff.support, ∃ q : (C).NC, x = exponent q) ∧
      (∑ j, AddMonoidAlgebra.single (fun r => θ r (correction j r)) (coeff j)) =
        AddMonoidAlgebra.single transported (1 : R) * H := by
  classical
  dsimp only
  let transported : Fin 3 → ℤ := fun r =>
    θ r (F.mat^h *ᵥ (P.offset (start r).val + initial r))
  let exponent : (C).NC → Fin 3 → ℤ := fun q r => - θ r (P.offset q.val)
  let H : Lau₃ := ∑ j, AddMonoidAlgebra.single (exponent (endpoint j)) (coeff j)
  have support (x : Fin 3 → ℤ) (hx : x ∈ H.coeff.support) :
      ∃ q : (C).NC, x = exponent q := by
    by_contra! hn
    apply (Finsupp.mem_support_iff.mp hx)
    change ((∑ j, AddMonoidAlgebra.single (exponent (endpoint j)) (coeff j)).coeff) x = 0
    rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne (hn (endpoint j))]
  refine ⟨H,?_,support,?_⟩
  · have le : H.coeff.support ⊆ Finset.univ.image exponent := by
      intro x hx
      obtain ⟨q,rfl⟩ := support x hx
      exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card le).trans (Finset.card_image_le.trans_eq (Finset.card_univ))
  · change (∑ j, AddMonoidAlgebra.single (fun r => θ r (correction j r)) (coeff j)) =
      AddMonoidAlgebra.single transported (1 : R) * H
    rw [show H = ∑ j, AddMonoidAlgebra.single (exponent (endpoint j)) (coeff j) from rfl,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [AddMonoidAlgebra.single_mul_single,one_mul]
    congr 1
    funext r
    have eq := congrArg (θ r) (P.indexedLivePath_total a (path j r))
    rw [map_add] at eq
    change θ r (correction j r) = transported r + exponent (endpoint j) r
    dsimp [transported,exponent]
    rw [← eq]
    abel

end Laurent

section Trace

variable {R I : Type*} [CommRing R] [Fintype I]
local notation "Mat" => Matrix I I R

/-- The signed evaluations are evaluations of the whole tensor on
three separate slots. -/
def traceShiftCorners (A₀ A₁ B₀ B₁ C₀ C₁ : Mat) : R :=
  (A₁ * B₁ * C₁).trace - (A₀ * B₁ * C₁).trace -
    (A₁ * B₀ * C₁).trace - (A₁ * B₁ * C₀).trace +
    (A₀ * B₀ * C₁).trace + (A₀ * B₁ * C₀).trace +
    (A₁ * B₀ * C₀).trace - (A₀ * B₀ * C₀).trace

theorem traceShiftCorners_eq (A₀ A₁ B₀ B₁ C₀ C₁ : Mat) :
    traceShiftCorners A₀ A₁ B₀ B₁ C₀ C₁ = ((A₁-A₀) * (B₁-B₀) * (C₁-C₀)).trace := by
  simp only [traceShiftCorners, sub_mul, mul_sub, Matrix.trace_sub]
  ring

/-- The three independently shifted terminal corrections on one actual
first-entry itinerary. The boundary expression keeps all eight signs
and isolates the three transported shifts before any trace is read. -/
theorem indexedExit_trace_shifts {h : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a h i c j z)
    (e : E) (he : e ∈ (C).children j.val)
    (coin : (C).coincidence ((C).target j.val e.1) = true)
    (L₁ L₂ L₃ : V →+ (Mat →ₗ[R] Mat))
    (u v w : V) (U X Z : Mat) :
    let endCorrection (s : V) :=
      F.mat *ᵥ (z + F.mat^h *ᵥ s) + P.prefixDifference a j.val e.1
    (P.indexedLivePath a h i (c+u) j (z + F.mat^h *ᵥ u)) ∧
    (P.indexedLivePath a h i (c+v) j (z + F.mat^h *ᵥ v)) ∧
    (P.indexedLivePath a h i (c+w) j (z + F.mat^h *ᵥ w)) ∧
    (∀ s : V, endCorrection s = F.mat^(h+1) *ᵥ (P.offset i.val + (c+s))) ∧
    traceShiftCorners (L₁ (endCorrection 0) U) (L₁ (endCorrection u) U)
      (L₂ (endCorrection 0) X) (L₂ (endCorrection v) X)
      (L₃ (endCorrection 0) Z) (L₃ (endCorrection w) Z) =
        (L₁ (F.mat^(h+1) *ᵥ u) U * L₂ (F.mat^(h+1) *ᵥ v) X *
          L₃ (F.mat^(h+1) *ᵥ w) Z).trace := by
  dsimp only
  have pathOf (s : V) := P.indexedLivePath_shift_correction a path s
  have terminal (s : V) :
      F.mat *ᵥ (z + F.mat^h *ᵥ s) + P.prefixDifference a j.val e.1 =
        F.mat^(h+1) *ᵥ (P.offset i.val + (c+s)) := by
    obtain ⟨_,eq⟩ := P.split_displacement_exit a j.val e he coin (z + F.mat^h *ᵥ s)
    rw [eq, P.indexedLivePath_total a (pathOf s), mulVec_mulVec, ← pow_succ']
  refine ⟨pathOf u,pathOf v,pathOf w,terminal,?_⟩
  rw [terminal 0, terminal u,terminal v,terminal w,add_zero,traceShiftCorners_eq]
  have readShift (L : V →+ (Mat →ₗ[R] Mat)) (s : V) (M : Mat) :
      L (F.mat^(h+1) *ᵥ (P.offset i.val + (c+s))) M -
        L (F.mat^(h+1) *ᵥ (P.offset i.val + c)) M =
          L (F.mat^(h+1) *ᵥ s) M := by
    rw [← add_assoc,mulVec_add,map_add,LinearMap.add_apply,add_sub_cancel_left]
  rw [readShift L₁ u U,readShift L₂ v X,readShift L₃ w Z]

/-- Scalar calibrations on the transported shifts reconstruct an
arbitrary three-slot trace using eight evaluations on the whole block.
The multiplier is carried integrally before passing to a residue. -/
theorem indexedExit_calibrated_trace {h : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a h i c j z)
    (e : E) (he : e ∈ (C).children j.val)
    (coin : (C).coincidence ((C).target j.val e.1) = true)
    (θ₁ θ₂ θ₃ : V →+ R) (u v w : V) (U X Z : Mat) :
    let endpoint (s : V) := F.mat *ᵥ (z + F.mat^h *ᵥ s) + P.prefixDifference a j.val e.1
    traceShiftCorners (θ₁ (endpoint 0) • U) (θ₁ (endpoint u) • U)
      (θ₂ (endpoint 0) • X) (θ₂ (endpoint v) • X)
      (θ₃ (endpoint 0) • Z) (θ₃ (endpoint w) • Z) =
      (θ₁ (F.mat^(h+1) *ᵥ u) * θ₂ (F.mat^(h+1) *ᵥ v) * θ₃ (F.mat^(h+1) *ᵥ w)) *
        (U * X * Z).trace := by
  let L (θ : V →+ R) : V →+ (Mat →ₗ[R] Mat) :=
    { toFun := fun s => θ s • LinearMap.id
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add,add_smul] }
  have eq := (P.indexedExit_trace_shifts a path e he coin (L θ₁) (L θ₂) (L θ₃)
    u v w U X Z).2.2.2.2
  dsimp [L] at eq ⊢
  rw [eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

end Trace

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

/-- A coordinate of an actual transported shift gives a nonzero common
multiplier, even when no such coordinate is a residue unit. -/
theorem transported_shift_has_calibration (h : ℕ) (i : Fin n) :
    ∃ θ : V →+ ℤ_[p], θ (F.mat^h *ᵥ Pi.single i 1) ≠ 0 := by
  have det : (F.mat^h).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ F.nonsingular
  let u : V := Pi.single i 1
  have nz : F.mat^h *ᵥ u ≠ 0 := by
    have inj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero det)
    intro zero
    have e : u = 0 := inj (zero.trans (Matrix.mulVec_zero _).symm)
    have v := congrFun e i
    simp [u] at v
  obtain ⟨l,hl⟩ : ∃ l : Fin n, (F.mat^h *ᵥ u) l ≠ 0 := by
    by_contra! none
    exact nz (funext none)
  let θ : V →+ ℤ_[p] := (Int.castAddHom ℤ_[p]).comp (Pi.evalAddMonoidHom (fun _ => ℤ) l)
  exact ⟨θ,Int.cast_ne_zero.mpr hl⟩

/-- The exact signed combination over Z_p determines a unique divided
trace once the transported scalar multiplier is nonzero. -/
theorem indexedExit_divided_trace {h : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a h i c j z)
    (e : E) (he : e ∈ (C).children j.val)
    (coin : (C).coincidence ((C).target j.val e.1) = true)
    (θ₁ θ₂ θ₃ : V →+ ℤ_[p]) (u v w : V) (U X Z : Matrix I I ℤ_[p])
    (nonzero :
      θ₁ (F.mat^(h+1) *ᵥ u) * θ₂ (F.mat^(h+1) *ᵥ v) * θ₃ (F.mat^(h+1) *ᵥ w) ≠ 0) :
    let endpoint (s : V) := F.mat *ᵥ (z + F.mat^h *ᵥ s) + P.prefixDifference a j.val e.1
    let m := θ₁ (F.mat^(h+1) *ᵥ u) * θ₂ (F.mat^(h+1) *ᵥ v) * θ₃ (F.mat^(h+1) *ᵥ w)
    ∀ q : ℤ_[p], m * q = traceShiftCorners (θ₁ (endpoint 0) • U) (θ₁ (endpoint u) • U)
      (θ₂ (endpoint 0) • X) (θ₂ (endpoint v) • X)
      (θ₃ (endpoint 0) • Z) (θ₃ (endpoint w) • Z) →
      residueMap p q = residueMap p ((U * X * Z).trace) := by
  dsimp only
  intro q eq
  have hq := mul_left_cancel₀ nonzero
    (eq.trans (P.indexedExit_calibrated_trace a path e he coin θ₁ θ₂ θ₃ u v w U X Z))
  exact congrArg (residueMap p) hq

end LatticePool

/-- Independently chosen stable inputs supply a full residue trace
minor. The integral probes annihilate the saturated action algebra,
and the determinant of the first residue minor is a unit. -/
theorem primitive_trace_moment_minor {p : ℕ} [Fact p.Prime]
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (d : FirstLevel A p) :
    ∃ (W X : Fin (carrierRank A d) → Four ℤ_[p]),
      (∀ i, ∀ B : Four ℤ_[p], B ∈ (inside (deepAlgebra
        (integralDual d.basis (action A)) (principalFrame A d.basis))).toSubmodule →
        (W i * B).trace = 0) ∧
      (Matrix.of (fun i j => residueMap p (W i * X j).trace) :
        Matrix (Fin (carrierRank A d)) (Fin (carrierRank A d)) (ZMod p)) = 1 := by
  classical
  let S := residueTraceAlgebra A d
  let Q := Four (ZMod p) ⧸ S.toSubmodule
  let b : Module.Basis (Fin (carrierRank A d)) (ZMod p) Q :=
    (Module.finBasis (ZMod p) Q).reindex (finCongr (residue_carrier_dimensions A d).1)
  choose X hX using fun j => S.toSubmodule.mkQ_surjective (b j)
  let f (i : Fin (carrierRank A d)) := (b.coord i).comp S.toSubmodule.mkQ
  let w (i : Fin (carrierRank A d)) : Four (ZMod p) :=
    Matrix.of fun a b => f i (Matrix.single b a 1)
  have pair (i : Fin (carrierRank A d)) (Q : Four (ZMod p)) :
      (w i * Q).trace = f i Q := by
    let read := (Matrix.traceLinearMap Index (ZMod p) (ZMod p)).comp
      (LinearMap.mulLeft (ZMod p) (w i))
    have eq : read = f i := by
      apply (Matrix.stdBasis (ZMod p) Index Index).ext
      rintro ⟨a,b⟩
      rw [Matrix.stdBasis_eq_single]
      change (w i * Matrix.single a b 1).trace = f i (Matrix.single a b 1)
      simp [Matrix.trace_mul_single,w]
    exact LinearMap.congr_fun eq Q
  have orth (i : Fin (carrierRank A d)) : w i ∈ matrixTraceAnnihilator S := by
    intro B hB
    rw [pair]
    change b.coord i (S.toSubmodule.mkQ B) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hB,map_zero]
  choose W hW ann using fun i => (traceProbe_residue_lifts A d (w i)).mp (orth i)
  refine ⟨W,fun j => liftDigit (X j),ann,?_⟩
  ext i j
  have eq : residueMap p (W i * liftDigit (X j)).trace = (w i * X j).trace := by
    rw [AddMonoidHom.map_trace (residueMap p)]
    change ((residueMap p).mapMatrix (W i * liftDigit (X j))).trace = _
    rw [map_mul,hW,reduce_lift]
  change residueMap p (W i * liftDigit (X j)).trace = (1 : Matrix _ _ _ ) i j
  rw [eq,pair]
  change b.coord i (S.toSubmodule.mkQ (X j)) = _
  rw [hX,Module.Basis.coord_apply]
  simp [Matrix.one_apply,Module.Basis.repr_self,Finsupp.single_apply,eq_comm]

section Geometric

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Q" => projectOrbit A d.basis H
local notation "Y" => principalOrbit A d

/-- One prescribed pair of geometric legs realizes the input columns of
the unit trace minor at a common precision. The output matrices are
the geometric point tuples after removing the indicated gap power. -/
theorem prescribed_geometric_moment_minor (a b : ℕ) :
    ∃ e : ℕ, ∀ t ≥ e+1,
    ∃ (f : (Y) (t+a) ⟶ (Y) t) (g : (Y) (t+a+b) ⟶ (Y) (t+a))
      (_ : IsMonHom f) (_ : IsMonHom g)
      (W X : Fin (carrierRank A d) → Four O),
      (∀ i, ∀ B : Four O, B ∈ (inside D).toSubmodule → (W i * B).trace = 0) ∧
      (∀ j, quotientReading A d (g ≫ f)
          ((Q) (t+a+b) (matrixPoints A d.basis (e+1) (X j))) =
          p^e • (Q) t (matrixPoints A d.basis (e+1) (X j))) ∧
      (Matrix.of (fun i j => residueMap p (W i * X j).trace) :
        Matrix (Fin (carrierRank A d)) (Fin (carrierRank A d)) (ZMod p)) = 1 := by
  obtain ⟨M,choosePair⟩ := prescribed_saturated_composition A d
  obtain ⟨W,X,ann,minor⟩ := primitive_trace_moment_minor A d
  refine ⟨a+b+2*M,fun t le => ?_⟩
  obtain ⟨f,g,hf,hg,_,_,rows⟩ := choosePair t a b 1 1 (inside D).one_mem (inside D).one_mem
  let := hf
  let := hg
  refine ⟨f,g,hf,hg,W,X,ann,fun j => ?_,minor⟩
  simpa only [one_mul] using rows (a+b+2*M+1) le (X j)

end Geometric
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

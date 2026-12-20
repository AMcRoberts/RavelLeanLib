/- Ravel Project, various models
The two Pisot tuples in one stabilized cut. Their difference is the
axial tuple alone. Cut transport kills its inherited part, matched cuts
preserve it, and every signed Galois source column already vanishes in
the same cut. Hence the axial class is exactly the remaining test. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CutTransport
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FibreImage
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StableWindow
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d

theorem points_torsion (k : ℕ) (X : Four O) : p^k • matrixPoints A d.basis k X = 0 :=
  funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k

/-- The class of a depth-`k` tuple in the cut at stage `m`. -/
def tupleCut (m k : ℕ) (X : Four O) : (C) m k :=
  ⟨(Q) m (matrixPoints A d.basis k X),by
    change p^k • (Q) m _ = 0
    rw [← map_nsmul,points_torsion,map_zero]⟩

theorem tupleCut_add (m k : ℕ) (X Y : Four O) :
    tupleCut A d m k (X+Y) = tupleCut A d m k X + tupleCut A d m k Y := by
  apply Subtype.ext
  change (Q) m (pointsHom A d.basis k (X+Y)) = (Q) m (pointsHom A d.basis k X) +
    (Q) m (pointsHom A d.basis k Y)
  rw [map_add,map_add]

/-- **The Pisot word drops out.** In one cut the two target tuples differ
by the axial tuple alone. -/
theorem pisot_difference (m k : ℕ) (T E : Four O) :
    tupleCut A d m k (T+E) - tupleCut A d m k T = tupleCut A d m k E := by
  rw [tupleCut_add,add_sub_cancel_left]

/-- A tuple class vanishes in the cut exactly when it is an orbit boundary;
then it is congruent to an element of the saturated action lattice. -/
theorem tuple_zero (m k : ℕ) (X : Four O) (h : tupleCut A d (m+k) k X = 0) :
    ∃ Y : Four O, Y ∈ inside (deepAlgebra (integralDual d.basis (action A)) (H)) ∧
      (PadicInt.toZModPow k).mapMatrix Y = (PadicInt.toZModPow k).mapMatrix X := by
  have z : (Q) (m+k) (matrixPoints A d.basis k X) = 0 := congrArg Subtype.val h
  exact mem_of_hit A d.basis (H) X ((project_zero A d.basis (H) _ _).mp z)

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

/-- Depth-`k` points only see the residue modulo `pᵏ`. -/
theorem points_congr (k : ℕ) {X Y : Four O}
    (e : (PadicInt.toZModPow k).mapMatrix Y = (PadicInt.toZModPow k).mapMatrix X) :
    matrixPoints A d.basis k X = matrixPoints A d.basis k Y := by
  have dv (i j : Index) : (p : O)^k ∣ (X - Y) i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      Matrix.sub_apply,map_sub,sub_eq_zero]
    exact (congrFun (congrFun e i) j).symm
  choose Z hZ using dv
  have eq : X = Y + (p : O)^k • Matrix.of Z := by
    ext i j; rw [Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,← hZ i j,Matrix.sub_apply]; ring
  have zero : matrixPoints A d.basis 0 (Matrix.of Z) = 0 :=
    funext fun i => (Tate.synth d.basis (Matrix.of Z i)).property.1
  have s := shift_points A d.basis (Matrix.of Z) 0 k
  rw [add_zero,zero] at s
  change pointsHom A d.basis k X = pointsHom A d.basis k Y
  rw [eq,map_add]
  change _ + matrixPoints A d.basis k ((p : O)^k • Matrix.of Z) = _
  rw [s,add_zero]

include hm in
/-- **Fixed-stage test.** At the maximal absorbed stage the tuple class
vanishes exactly when the tuple is congruent to the saturated lattice. -/
theorem tuple_zero_iff (k : ℕ) (X : Four O) :
    tupleCut A d (M+k) k X = 0 ↔
      ∃ Y : Four O, Y ∈ inside (deepAlgebra (integralDual d.basis (action A)) (H)) ∧
        (PadicInt.toZModPow k).mapMatrix Y = (PadicInt.toZModPow k).mapMatrix X := by
  constructor
  · exact tuple_zero A d M k X
  · rintro ⟨Y,hY,e⟩
    change integralCast p Y ∈ (deepAlgebra (integralDual d.basis (action A)) (H)).toSubmodule at hY
    rw [action_span] at hY
    obtain ⟨m₀,hit⟩ := hits_of_mem A d.basis (H) Y hY
    have w : matrixPoints A d.basis k X ∈ (W) := by
      rw [points_congr A d k e]; exact ⟨_,hit k⟩
    apply Subtype.ext
    exact (project_zero A d.basis (H) _ _).mpr
      (enter_all A d M hm k _ (points_torsion A d k X) w)

/-- **Augmented axial column, without a Gram input.** A matrix unit lies
in a subspace exactly when the subspace contains a nonzero element
supported on that single entry, i.e. exactly when deleting that
coordinate fails to be injective on the subspace. -/
theorem axial_mem_iff {L : Type} [Field L] (S : Submodule L (Four L)) (i j : Index) :
    Matrix.single i j (1 : L) ∈ S ↔
      ∃ X ∈ S, X ≠ 0 ∧ ∀ a b, (a,b) ≠ (i,j) → X a b = 0 := by
  constructor
  · intro h
    refine ⟨_,h,fun e => ?_,fun a b ne => ?_⟩
    · have := congrFun (congrFun e i) j
      simp at this
    · rw [Matrix.single_apply]
      split_ifs with h1
      · obtain ⟨rfl,rfl⟩ := h1; exact absurd rfl ne
      · rfl
  · rintro ⟨X,hX,ne,supp⟩
    have hij : X i j ≠ 0 := by
      intro z; apply ne; ext a b
      by_cases e : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact z
      · exact supp a b e
    have eq : Matrix.single i j (1 : L) = (X i j)⁻¹ • X := by
      ext a b
      rw [Matrix.smul_apply,Matrix.single_apply,smul_eq_mul]
      split_ifs with h1
      · obtain ⟨rfl,rfl⟩ := h1; exact (inv_mul_cancel₀ hij).symm
      · rw [supp a b (fun e => h1 ⟨(Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩),mul_zero]
    rw [eq]; exact S.smul_mem _ hX

variable (m k : ℕ) (le : M+k ≤ m)

/-- **Tuple classes are purely killed by transport.** -/
theorem tuple_inherited (X : Four O) : cutTransport A d hm m k le k (tupleCut A d m k X) = 0 :=
  (transport_kernel A d hm m k le _).mpr ⟨_,points_torsion A d k X,rfl⟩

theorem tuple_transport (X : Four O) (j : ℕ) :
    cutTransport A d hm m k le j (tupleCut A d m k X) = p^j • tupleCut A d m k X := by
  rw [transport_split A d hm m k le j,tuple_inherited A d hm m k le,sub_zero,zero_add]

/-- **Matched cuts carry the same tuple class.** -/
theorem tuple_match (X : Four O) (j : ℕ) :
    matchCut A d hm m j k le (tupleCut A d (m+j) k X) = tupleCut A d m k X := by
  apply Subtype.ext
  rw [match_formula A d hm m j k le _ (u := 0) (W).zero_mem (points_torsion A d k X)
    (by rw [zero_add]; rfl),smul_zero,zero_add]
  rfl

/-- **Signed source columns are boundaries in the stable cut.** A word
combination cancelling the old rows to depth `n` has its normalized
depth-one class zero at every stage `m ≥ n+1`. -/
theorem column_vanishes (n : ℕ) {l : ℕ} (w : Fin l → H) (c : Fin l → ℤ) (Z : Four O)
    (cancel : ∑ i, c i • integralDual d.basis (action A) (w i) = (p : O)^n • Z)
    (m : ℕ) (hm1 : n+1 ≤ m) : tupleCut A d m 1 Z = 0 := by
  obtain ⟨-,mem⟩ := signed_column A d.basis (H) n w c Z cancel
  apply Subtype.ext
  exact (project_zero A d.basis (H) _ _).mpr (kernel_mono A d.basis (H) hm1 mem)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pisot_difference
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tuple_transport
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tuple_match
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.column_vanishes
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tuple_zero_iff
#print axioms Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.axial_mem_iff

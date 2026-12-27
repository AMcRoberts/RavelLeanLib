/- Ravel Project, various models
Read one primitive trace on both maps of the same stabilized arithmetic cut. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceEnergy
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchLeftover

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Betti
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Y" => principalOrbit A d
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false

/-- Map geometric torsion into the full cut at the specified quotient depth. -/
def torsionIntoCut (n k : ℕ) : T k →+ (C) n k :=
  (((Q) n).comp (T k).subtype).codRestrict _ (fun x => by
    change p^k • (Q) n x.val = 0
    rw [← map_nsmul, show p^k • x.val = 0 from x.property, map_zero])

private theorem torsionIntoCut_val (n k : ℕ) (x : T k) :
    (torsionIntoCut A d n k x).val = (Q) n x.val := rfl

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

/-- Matching preserves the geometric torsion representative on the stabilized window. -/
theorem matchCut_torsion (m j k : ℕ) (le : M+k ≤ m) (x : T k) :
    (matchCut A d hm m j k le (torsionIntoCut A d (m+j) k x)).val =
      (torsionIntoCut A d m k x).val := by
  rw [match_formula A d hm m j k le _ (u := 0) (eventualKernel A d).zero_mem x.property
    (by rw [zero_add]; rfl), smul_zero, zero_add]
  rfl

/-- Read only the eventual torsion quotient of a full cut. The frame part
of a cut representative lies in the eventual kernel. -/
def stableCutProjection (n k : ℕ) : (C) n k →+ stableLayer A d k :=
  ((stableProjection A d n).comp ((C) n k).subtype).codRestrict _
    (fun x => by
      obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d n k x.val).mp x.property
      have ev : stableRead A d (u+v) = stableRead A d v := by
        rw [map_add, (stable_zero A d u).mpr ⟨_,hu⟩, zero_add]
      refine ⟨v,hv,?_⟩
      change stableRead A d v = stableProjection A d n x.val
      rw [← e]
      exact ev.symm)

/-- Fixed precision is chosen first. At any sufficiently deep target the
loss is the same stable layer, with both maps retaining the actual points. -/
def lossStableEquiv (m k : ℕ) (le : M ≤ m) : lost A d m k ≃+ stableLayer A d k :=
  AddEquiv.ofBijective ((stableProjection A d (m+k)).comp (lost A d m k).subtype |>.codRestrict _
    (fun x => by
      obtain ⟨v,hv,e⟩ := x.property
      exact ⟨v,hv,congrArg (stableProjection A d (m+k)) e⟩)) (by
        constructor
        · rintro ⟨x,v,hv,rfl⟩ ⟨y,w,hw,rfl⟩ same
          have h : stableRead A d v = stableRead A d w := congrArg Subtype.val same
          have e : v-w ∈ eventualKernel A d := (stable_zero A d _).mp
            (by rw [map_sub,h,sub_self])
          have enter := enter_all A d M hm k (v-w)
            (by rw [smul_sub, show p^k • v = 0 from hv, show p^k • w = 0 from hw, sub_self]) e
          apply Subtype.ext
          apply sub_eq_zero.mp
          rw [← map_sub]
          exact (project_zero A d.basis H _ _).mpr
            (kernel_mono A d.basis H (Nat.add_le_add_right le k) enter)
        · rintro ⟨x,v,hv,rfl⟩
          exact ⟨traceTorsionToLoss A d m k ⟨v,hv⟩,rfl⟩)

/-- Extend the loss read to the full cut via the same stable layer. -/
def matchedCutTrace (m k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) :
    (C) (m+k) k →+ ZMod (p^k) :=
  (traceOnLoss A d W ann m k).comp ((lossStableEquiv A d hm m k le).symm.toAddMonoidHom.comp
    (stableCutProjection A d (m+k) k))

theorem matchedCutTrace_torsion (m k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (x : T k) :
    matchedCutTrace A d hm m k le W ann (torsionIntoCut A d (m+k) k x) =
      traceOnTorsion A d W k x := by
  have e : (lossStableEquiv A d hm m k le) (traceTorsionToLoss A d m k x) =
      stableCutProjection A d (m+k) k (torsionIntoCut A d (m+k) k x) := rfl
  change traceOnLoss A d W ann m k
    ((lossStableEquiv A d hm m k le).symm (stableCutProjection A d (m+k) k
      (torsionIntoCut A d (m+k) k x))) = _
  rw [← e, AddEquiv.symm_apply_apply, traceOnTorsion_eq_loss]

/-- Restrict an actual geometric backward homomorphism to the same full cuts. -/
def backwardOnFullCut (m j k : ℕ) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    (C) (m+j) k →+ (C) m k :=
  ((quotientReading A d f).comp ((C) (m+j) k).subtype).codRestrict _
    (fun x => by
      change p^k • quotientReading A d f x.val = 0
      rw [← map_nsmul, show p^k • x.val = 0 from x.property, map_zero])

private theorem backwardOnFullCut_val (m j k : ℕ) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f]
    (x : (C) (m+j) k) :
    (backwardOnFullCut A d m j k f x).val = quotientReading A d f x.val := rfl

/-- Difference of the two reads on one cut, with identical precision and target trace. -/
def matchedTraceDifference (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] : (C) (m+k+j) k →+ ZMod (p^k) :=
  (matchedCutTrace A d hm m k le W ann).comp
    ((matchCut A d hm (m+k) j k (Nat.add_le_add_right le k)).toAddMonoidHom -
      backwardOnFullCut A d (m+k) j k f)

def traceTuple (k : ℕ) (X : Four O) : T k :=
  ⟨matrixPoints A d.basis k X, funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k⟩

private theorem traceOnTorsion_traceTuple (W X : Four O) (k : ℕ) (m : ℕ)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) :
    traceOnTorsion A d W k (traceTuple A d k X) = PadicInt.toZModPow k (W * X).trace := by
  rw [← traceOnTorsion_eq_loss A d W ann m k]
  exact traceOnLoss_apply_matrix A d W ann m k X

set_option maxHeartbeats 600000 in
/-- The actual order of matrix multiplication is (E X). The factor (p^j)
operates on the same level (k) representative before the target trace. -/
theorem matchedTraceDifference_matrix (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] :
    ∃ E : Four ℤ, ∀ X : Four O,
      matchedTraceDifference A d hm m j k le W ann f
        (torsionIntoCut A d (m+k+j) k (traceTuple A d k X)) =
        PadicInt.toZModPow k ((W * X).trace -
          (p : O)^j * (W * (E.map (Int.castRingHom O) * X)).trace) := by
  obtain ⟨E, law⟩ := backward_return_normalized_matrix A d sc (m+k) j f
  refine ⟨E,fun X => ?_⟩
  let x := traceTuple A d k X
  let z := traceTuple A d k (E.map (Int.castRingHom O) * X)
  let y := torsionIntoCut A d (m+k+j) k x
  have mh : matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) y =
      torsionIntoCut A d (m+k) k x :=
    Subtype.ext (matchCut_torsion A d hm (m+k) j k (Nat.add_le_add_right le k) x)
  have fh : backwardOnFullCut A d (m+k) j k f y =
      p^j • torsionIntoCut A d (m+k) k z := by
    apply Subtype.ext
    rw [backwardOnFullCut_val, show y.val = (Q) (m+k+j) x.val from rfl]
    have e : (p^j • torsionIntoCut A d (m+k) k z).val = p^j • (Q) (m+k) z.val := rfl
    rw [e, law, show integerTupleMap A E x.val = z.val from integerTupleMap_matrixPoints A d E X k,
      map_nsmul]
  change matchedCutTrace A d hm m k le W ann
    (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) y -
      backwardOnFullCut A d (m+k) j k f y) = _
  rw [mh, fh, map_sub, map_nsmul, matchedCutTrace_torsion, matchedCutTrace_torsion,
    traceOnTorsion_traceTuple A d _ _ _ m ann, traceOnTorsion_traceTuple A d _ _ _ m ann,
    map_sub, map_mul, map_pow, map_natCast, nsmul_eq_mul, Nat.cast_pow]

/-- When `deepAlgebra` is all of `Four ℚ_[p]`, every annihilating trace witness `W` vanishes on
all integral matrices `Four O`, so `matchedCutTrace` and `matchedTraceDifference` vanish on EVERY
full cut `y : (C) (m+k+j) k` and `carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis`. -/
theorem matchedTraceDifference_eq_zero_of_deep_eq_top
    (htop : D = ⊤) (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (y : (C) (m+k+j) k) :
    matchedTraceDifference A d hm m j k le W ann f y = 0 ∧
      carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis := by
  have hall : ∀ B : Four O, (W * B).trace = 0 := fun B => ann B (by
    show integralCast p B ∈ D; rw [htop]; trivial)
  have hloss : ∀ z : lost A d m k, traceOnLoss A d W ann m k z = 0 := by
    intro z
    obtain ⟨X, rfl⟩ := lossMatrix_onto A d m k z
    rw [traceOnLoss_apply_matrix, hall X, map_zero]
  exact ⟨hloss _, carrier_rank_zero_of_deep_eq_top A d d.basis htop⟩

/-- **Non-`p` good-place discharge of `matchedTraceDifference`**:
two good places `v₁, v₂ : Away F p bad` (`vᵢ ∤ p`) generating disjoint irreducible `ℚ_p`-fields at
`H.index.factorial` force `matchedTraceDifference` to vanish on every cut and yield
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem matchedTraceDifference_eq_zero_of_nonP_places
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v₁ v₂ : Away F p bad)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1)
    (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (y : (C) (m+k+j) k) :
    matchedTraceDifference A d hm m j k le W ann f y = 0 ∧
      carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  matchedTraceDifference_eq_zero_of_deep_eq_top A d hm
    (Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_disjoint_fields D
      (pow_factorial_matrixAction_mem_deepAlgebra A d (placesFrob F p bad v₁))
      (pow_factorial_matrixAction_mem_deepAlgebra A d (placesFrob F p bad v₂))
      irr₁ irr₂ hdisj)
    m j k le W ann f y

/-- **Non-`p` place + toric rank-one discharge of `matchedTraceDifference`**:
one good non-`p` place `v : Away F p bad` with irreducible Frobenius power in `H` plus one rank-one
element `vecMulVec w φ ∈ D` forces `matchedTraceDifference` to vanish on every cut and yields
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem matchedTraceDifference_eq_zero_of_nonP_place_and_rank_one
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v : Away F p bad) (r : ℕ) (hr : placesFrob F p bad v ^ r ∈ H)
    (irr : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v) ^ r).charpoly)
    {w φ : Index → ℚ_[p]} (hN : Matrix.vecMulVec w φ ∈ D) (hw : w ≠ 0) (hφ : φ ≠ 0)
    (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (y : (C) (m+k+j) k) :
    matchedTraceDifference A d hm m j k le W ann f y = 0 ∧
      carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  matchedTraceDifference_eq_zero_of_deep_eq_top A d hm
    (Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_irred_and_rank_one D
      ((map_pow (matrixAction d.basis (action A)) _ r).symm ▸ matrixAction_mem_deepAlgebra A d hr)
      irr hN hw hφ)
    m j k le W ann f y

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Read one primitive trace on both maps of the same stabilized arithmetic cut. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedTraceReturn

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

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

private theorem sub_power_isUnit (j : ℕ) (hj : 0 < j) (a b : O) (unit : IsUnit a) :
    IsUnit (a - (p : O)^j * b) := by
  let I := IsLocalRing.maximalIdeal O
  have fac : (p : O)^j * b ∈ I := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have pin : (p : O) ∈ I := by
      change (p : O) ∈ IsLocalRing.maximalIdeal O
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span rfl
    rw [pow_succ, mul_assoc]
    exact I.mul_mem_left _ (I.mul_mem_right _ pin)
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro h
  exact IsLocalRing.notMem_maximalIdeal.mpr unit
    (by simpa only [sub_add_cancel] using I.add_mem h fac)

abbrev cyclicCutPoint (m j k : ℕ) (X : Four O) (a : ZMod (p^k)) : (C) (m+k+j) k :=
  a.val • torsionIntoCut A d (m+k+j) k (traceTuple A d k X)

set_option maxHeartbeats 600000 in
/-- The discrepancy on the fixed primitive cyclic input is multiplication by
a unit at every precision and every positive gap. -/
theorem matchedTraceDifference_cyclic (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] :
    ∃ c : (ZMod (p^k))ˣ, ∀ a : ZMod (p^k),
      matchedTraceDifference A d hm m j k le W ann f (cyclicCutPoint A d m j k X a) =
        a * (c : ZMod (p^k)) := by
  obtain ⟨E,hE⟩ := matchedTraceDifference_matrix A d hm sc m j k le W ann f
  let b := (W * (E.map (Int.castRingHom O) * X)).trace
  let q := PadicInt.toZModPow (p := p) k
  let u := (sub_power_isUnit j hj 1 b isUnit_one).map q
  refine ⟨u.unit,fun a => ?_⟩
  let read := matchedTraceDifference A d hm m j k le W ann f
  let x := torsionIntoCut A d (m+k+j) k (traceTuple A d k X)
  have atOne : read x = u.unit.val := by
    calc
      read x = q ((W * X).trace - (p : O)^j * b) := hE X
      _ = q (1 - (p : O)^j * b) := congrArg (fun a : O => q (a - (p : O)^j * b)) hit
      _ = u.unit.val := u.unit_spec.symm
  calc
    read (a.val • x) = a.val • read x := map_nsmul read _ _
    _ = a * (u.unit.val : ZMod (p^k)) := by
      rw [atOne, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Exactly one parameter agrees with any prescribed constant translate. -/
theorem matchedTraceDifference_cyclic_unique (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (v : ZMod (p^k)) :
    ∃! a : ZMod (p^k),
      matchedTraceDifference A d hm m j k le W ann f (cyclicCutPoint A d m j k X a) = v := by
  obtain ⟨c,hc⟩ := matchedTraceDifference_cyclic A d hm sc m j k le hj W X hit ann f
  refine ⟨v * (↑c⁻¹ : ZMod (p^k)),?_,?_⟩
  · dsimp only
    rw [hc, mul_assoc, Units.inv_mul, mul_one]
  · intro a ha
    have eq := congrArg (fun x : ZMod (p^k) => x * (↑c⁻¹ : ZMod (p^k))) ((hc a).symm.trans ha)
    rwa [mul_assoc, Units.mul_inv, mul_one] at eq

/-- A finite list of translated geometric maps covers at most one
parameter per entry on the fixed primitive cyclic fibre. -/
theorem matchedTrace_affine_cover_lower {J : Type} [Finite J] (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : J → ((Y) (m+k+j) ⟶ (Y) (m+k))) [∀ i, IsMonHom (f i)]
    (v : J → ZMod (p^k))
    (cover : ∀ a : ZMod (p^k), ∃ i, matchedTraceDifference A d hm m j k le W ann (f i)
      (cyclicCutPoint A d m j k X a) = v i) : p^k ≤ Nat.card J := by
  choose i hi using cover
  have inj : Function.Injective i := by
    intro a b h
    have hb : matchedTraceDifference A d hm m j k le W ann (f (i a))
        (cyclicCutPoint A d m j k X b) = v (i a) := by simpa only [h] using hi b
    obtain ⟨c,hc,unique⟩ := matchedTraceDifference_cyclic_unique A d hm sc m j k le
      hj W X hit ann (f (i a)) (v (i a))
    exact (unique _ (hi a)).trans (unique _ hb).symm
  simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective i inj

set_option maxHeartbeats 600000 in
/-- **Generalized primitive direction detection on matched trace differences**:
for ANY finite family `B : J → Four O` whose `O`-span contains `X`, at least one direction
`traceMatrixDirection A d k (B i)` produces a unit in `ZMod (p^k)`. -/
theorem matchedTrace_primitive_direction_of {J : Type*} [Fintype J]
    (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (B : J → Four O) (hspan : X ∈ Submodule.span O (Set.range B)) :
    ∃ i : J, IsUnit (matchedTraceDifference A d hm m j k le W ann f
      (torsionIntoCut A d (m+k+j) k (traceMatrixDirection A d k (B i)))) := by
  let F : Four O →ₗ[O] O := (Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O W)
  have primitive : ∃ i : J, IsUnit (F (B i)) := by
    by_contra! nonunit
    let I := IsLocalRing.maximalIdeal O
    have h : F X ∈ I := by
      clear hit
      induction hspan using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        by_contra h'
        exact nonunit i (IsLocalRing.notMem_maximalIdeal.mp h')
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact I.add_mem hy hz
      | smul c y _ hy => rw [map_smul, smul_eq_mul]; exact I.mul_mem_left c hy
    change (W * X).trace ∈ IsLocalRing.maximalIdeal O at h
    rw [hit] at h
    exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_one : IsUnit (1 : O)) h
  obtain ⟨i,hi⟩ := primitive
  obtain ⟨E,hE⟩ := matchedTraceDifference_matrix A d hm sc m j k le W ann f
  refine ⟨i,?_⟩
  change IsUnit (matchedTraceDifference A d hm m j k le W ann f
    (torsionIntoCut A d (m+k+j) k (traceTuple A d k (B i))))
  rw [hE]
  exact (sub_power_isUnit j hj _ _ hi).map (PadicInt.toZModPow k)

theorem matchedTrace_primitive_direction (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (b : Module.Basis Index O (Integral A p)) :
    ∃ i, IsUnit (matchedTraceDifference A d hm m j k le W ann f
      (torsionIntoCut A d (m+k+j) k (traceDirection A d b k i))) := by
  simpa only [traceDirection] using
    matchedTrace_primitive_direction_of A d hm sc m j k le hj W X hit ann f
      (traceDirectionBasis A d b) (by rw [Module.Basis.span_eq]; trivial)

private theorem rootOfUnit_order {n : ℕ} [NeZero n] {ζ : Closureˣ}
    (primitive : IsPrimitiveRoot ζ n) (a : ZMod n) (unit : IsUnit a) (l : ℕ) :
    ((finiteRootLog primitive).symm a).toMul ^ l = 1 ↔ n ∣ l := by
  let L := finiteRootLog primitive
  have read : L (l • L.symm a) = (l : ZMod n) * a := by
    rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul]
  have log : (L.symm a).toMul ^ l = 1 ↔ (l : ZMod n) * a = 0 := by
    constructor
    · intro h
      have z : l • L.symm a = 0 := Additive.toMul.injective h
      rw [← read, z, map_zero]
    · intro h
      have z : l • L.symm a = 0 := L.injective (by rw [read, h, map_zero])
      exact congrArg Additive.toMul z
  have eq := Units.mul_left_eq_zero unit.unit (a := (l : ZMod n))
  rw [unit.unit_spec] at eq
  exact log.trans (eq.trans (ZMod.natCast_eq_zero_iff l n))

/-- The detected direction has exact root order across any spanning family `B : J → Four O`. -/
theorem matchedTrace_direction_root_order_of {J : Type*} [Fintype J]
    (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (B : J → Four O) (hspan : X ∈ Submodule.span O (Set.range B)) :
    ∃ i : J, ∀ l : ℕ,
      let a := matchedTraceDifference A d hm m j k le W ann f
        (torsionIntoCut A d (m+k+j) k (traceMatrixDirection A d k (B i)))
      (((finiteRootLog ((primitiveRootTower p).primitive k)).symm a).toMul)^l = 1 ↔ p^k ∣ l := by
  obtain ⟨i,hi⟩ := matchedTrace_primitive_direction_of A d hm sc m j k le hj W X hit ann f B hspan
  exact ⟨i,fun l => rootOfUnit_order ((primitiveRootTower p).primitive k) _ hi l⟩

/-- The detected direction has exact root order, including at the prime two. -/
theorem matchedTrace_direction_root_order (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (b : Module.Basis Index O (Integral A p)) :
    ∃ i, ∀ l : ℕ,
      let a := matchedTraceDifference A d hm m j k le W ann f
        (torsionIntoCut A d (m+k+j) k (traceDirection A d b k i))
      (((finiteRootLog ((primitiveRootTower p).primitive k)).symm a).toMul)^l = 1 ↔ p^k ∣ l := by
  simpa only [traceDirection] using
    matchedTrace_direction_root_order_of A d hm sc m j k le hj W X hit ann f
      (traceDirectionBasis A d b) (by rw [Module.Basis.span_eq]; trivial)


end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

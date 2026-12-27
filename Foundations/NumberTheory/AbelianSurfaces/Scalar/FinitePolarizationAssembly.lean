/- Ravel Project, various models
Finite torsion coordinates for the polarization deck-character comparison. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizationDeckCharacter
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
import Mathlib.RingTheory.Etale.Field

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- Iterate the given geometric p-division operation. -/
def FirstLevel.dividePower {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ) :
    Points A → Points A :=
  d.divide^[n]

theorem FirstLevel.dividePower_right {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (u : Points A) : p ^ n • d.dividePower n u = u := by
  induction n with
  | zero => simp [FirstLevel.dividePower]
  | succ n ih =>
    unfold FirstLevel.dividePower at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ, mul_smul, d.right, ih]

private theorem smul_zero_of_dvd {G : Type*} [AddMonoid G] {m n : ℕ} {x : G}
    (dvd : m ∣ n) (hx : m • x = 0) : n • x = 0 := by
  obtain ⟨l, rfl⟩ := dvd
  rw [Nat.mul_comm, mul_smul, hx, smul_zero]

/-- The four finite torsion levels needed by the deck-character calculation. -/
abbrev deckWindow (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (m : ℕ) := torsionPoints A (m^4)

/-- A point killed by a divisor of the window exponent is a point of the window. -/
def intoDeckWindow {m q : ℕ} (u : torsionPoints A q) (dvd : q ∣ m^4) : deckWindow A m :=
  ⟨u.val, smul_zero_of_dvd dvd u.property⟩

/-- A point killed by the first power and its three successive divisions.
The first and second divisions and the fourth-level division give the exact
three coordinates used in the lower commutator comparison. -/
theorem FirstLevel.deckWindow_divisions {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (u : torsionPoints A (p^n)) :
    ∃ x z z' : deckWindow A (p^n),
      (p^n)^2 • x = 0 ∧
      p^n • x = intoDeckWindow u (by simpa only [pow_one] using
        (pow_dvd_pow (p^n) (show 1 ≤ 4 by decide))) ∧
      p^n • z = x ∧ (p^n)^2 • z' = x := by
  let m := p^n
  let x := d.dividePower n u.val
  let z := d.dividePower n x
  let w := d.dividePower n z
  have hu : m • u.val = 0 := u.property
  have hx : m • x = u.val := d.dividePower_right n u.val
  have hz : m • z = x := d.dividePower_right n x
  have hw : m • w = z := d.dividePower_right n z
  have x₂ : m^2 • x = 0 := by rw [pow_succ, pow_one, mul_smul, hx, hu]
  have z₃ : m^3 • z = 0 := by rw [pow_succ, mul_smul, hz, x₂]
  have w₄ : m^4 • w = 0 := by rw [pow_succ, mul_smul, hw, z₃]
  refine ⟨⟨x, smul_zero_of_dvd (pow_dvd_pow m (show 2 ≤ 4 by decide)) x₂⟩,
    ⟨z, smul_zero_of_dvd (pow_dvd_pow m (show 3 ≤ 4 by decide)) z₃⟩, ⟨w,w₄⟩,
    Subtype.ext x₂, Subtype.ext hx, Subtype.ext hz, Subtype.ext ?_⟩
  change m^2 • w = x
  rw [pow_succ, pow_one, mul_smul, hw, hz]

/-- Every first-level deck point has a multiplication preimage in the finite
window, and every deck point is included in that window. -/
theorem FirstLevel.deckWindow_deck_preimage {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (y : deckWindow A (p^n)) (hy : p^n • y = 0) :
    ∃ z : deckWindow A (p^n), p^n • z = y := by
  let m := p^n
  let z := d.dividePower n y.val
  have hz : m • z = y.val := d.dividePower_right n y.val
  have h₂ : m^2 • z = 0 := by
    rw [pow_succ, pow_one, mul_smul, hz]
    exact congrArg Subtype.val hy
  exact ⟨⟨z, smul_zero_of_dvd (pow_dvd_pow m (show 2 ≤ 4 by decide)) h₂⟩, Subtype.ext hz⟩

namespace LineBundleFrames

variable {I : Type} {U V : I → (baseExt A).Opens}

/-- The exact discrepancy for a framed multiplication pullback and a
framed tensor power on the same upstairs cover. -/
def Cocycle.multiplicationDiscrepancy (B : Cocycle U) (upstairs : Cocycle V) (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) : Cocycle V :=
  (B.pull (affineMap A m 0) h).tensor (upstairs.pow (m^2)).dual

/-- The comparison is obtained by cancelling the power against its dual
in each transition function. -/
def Cocycle.compare_multiplicationDiscrepancy (B : Cocycle U) (upstairs : Cocycle V) (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) :
    FrameIso (B.pull (affineMap A m 0) h)
      ((upstairs.pow (m^2)).tensor (B.multiplicationDiscrepancy upstairs m h)) where
  unit _ := 1
  overlap i j := by
    simp only [Cocycle.multiplicationDiscrepancy, Cocycle.tensor, Cocycle.dual, map_one, one_mul]
    let a := (upstairs.pow (m^2)).transition i j
    let b := (B.pull (affineMap A m 0) h).transition i j
    change b = a * (b * a⁻¹)
    rw [mul_comm b, ← mul_assoc, mul_inv_cancel, one_mul]

variable {K : AddSubgroup (Points A)}
variable {s : ∀ (y : K) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
variable {t : ∀ (y : K) i, V i ≤ (translateG A y) ⁻¹ᵁ V i}

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
/-- Translation difference commutes with tensoring against a dual. -/
theorem Cocycle.translationDifference_tensor_dual (B C : Cocycle U) (x : K) :
    (B.tensor C.dual).translationDifference s x =
      (B.translationDifference s x).tensor (C.translationDifference s x).dual := by
  unfold Cocycle.translationDifference Cocycle.tensor Cocycle.dual Cocycle.pull
  congr 1
  funext i j
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- The translation difference of the actual multiplication discrepancy. -/
theorem Cocycle.translationDifference_multiplicationDiscrepancy (B : Cocycle U)
    (upstairs : Cocycle V) (m : ℕ) (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) (x : K) :
    (B.multiplicationDiscrepancy upstairs m h).translationDifference t x =
      ((B.translationDifference s (m • x)).pull (affineMap A m 0) h).tensor
        (((upstairs.translationDifference t x).pow (m^2)).dual) := by
  unfold Cocycle.multiplicationDiscrepancy
  rw [Cocycle.translationDifference_tensor_dual, ← B.multiplication_pull_difference m h x,
    Cocycle.translationDifference_pow]

/-- A comparison of the two degree-zero differences gives the lift of the
discrepancy by cancellation in each local frame. -/
def TranslationLift.multiplicationDiscrepancy {B : Cocycle U} {upstairs : Cocycle V}
    (m : ℕ) (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) (x : K)
    (eq : FrameIso ((B.translationDifference s (m • x)).pull (affineMap A m 0) h)
      ((upstairs.translationDifference t x).pow (m^2))) :
    TranslationLift (B.multiplicationDiscrepancy upstairs m h) x t where
  unit i := (eq.unit i)⁻¹
  overlap i j := by
    let E := B.multiplicationDiscrepancy upstairs m h
    let P := (B.translationDifference s (m • x)).pull (affineMap A m 0) h
    let Q := (upstairs.translationDifference t x).pow (m^2)
    let ht : V i ⊓ V j ≤ (translateG A x) ⁻¹ᵁ (V i ⊓ V j) :=
      fun _ h => ⟨t x i h.1, t x j h.2⟩
    have e := congrArg (fun D : Cocycle V => D.transition i j)
      (B.translationDifference_multiplicationDiscrepancy (s := s) (t := t) upstairs m h x)
    change pullUnit (translateG A x) ht (E.transition i j) * (E.transition i j)⁻¹ =
      P.transition i j * (Q.transition i j)⁻¹ at e
    have e' := eq.overlap i j
    change restrict inf_le_left (eq.unit i)⁻¹ * E.transition i j =
      restrict inf_le_right (eq.unit j)⁻¹ * pullUnit (translateG A x) ht (E.transition i j)
    let a := restrict (inf_le_left : V i ⊓ V j ≤ V i) (eq.unit i)
    let b := restrict (inf_le_right : V i ⊓ V j ≤ V j) (eq.unit j)
    let c := E.transition i j
    let v := pullUnit (translateG A x) ht c
    change a * P.transition i j = b * Q.transition i j at e'
    rw [map_inv, map_inv]
    change a⁻¹ * c = b⁻¹ * v
    have h : a * v = b * c := by
      calc
        a * v = a * (v * c⁻¹) * c := by rw [mul_assoc a, mul_assoc, inv_mul_cancel, mul_one]
        _ = _ := by rw [show v * c⁻¹ = P.transition i j * (Q.transition i j)⁻¹ from e, ← mul_assoc a, e', mul_assoc b, mul_inv_cancel, mul_one]
    calc
      a⁻¹ * c = a⁻¹ * (b⁻¹ * (b * c)) := by rw [← mul_assoc b⁻¹, inv_mul_cancel, one_mul]
      _ = b⁻¹ * v := by rw [← h, mul_left_comm a⁻¹ b⁻¹, ← mul_assoc a⁻¹, inv_mul_cancel, one_mul]

/-- Multiplication preimages of a cover still cover. -/
theorem multiplicationChart_cover (m : ℕ) (cover : ⊤ ≤ iSup U) :
    ⊤ ≤ iSup (multiplicationChart m ∘ U) := by
  intro z _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover (show affineMap A m 0 z ∈ (⊤ : (baseExt A).Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

/-- Stability of a cover pulls back using the multiplication-translation square. -/
theorem multiplicationChart_stable
    {s : ∀ (y : K) i, U i ≤ (translateG A y) ⁻¹ᵁ U i} (m : ℕ) (y : K) (i : I) :
    multiplicationChart m (U i) ≤ (translateG A y) ⁻¹ᵁ multiplicationChart m (U i) := by
  let F := affineMap A m 0
  let T := translateG A (y : Points A)
  let Tm := translateG A ((m • y : K) : Points A)
  have comm : F ≫ Tm = T ≫ F := translate_multiplication A m (y : Points A)
  exact (F.preimage_mono (s (m • y) i)).trans (le_of_eq
    ((Scheme.Hom.comp_preimage F Tm (U i)).symm.trans
      ((congrArg (fun g : baseExt A ⟶ baseExt A => g ⁻¹ᵁ U i) comm).trans
        (Scheme.Hom.comp_preimage T F (U i)))))

private theorem dvd_window (m : ℕ) : m ∣ m^4 := by
  simpa only [pow_one] using (pow_dvd_pow m (show 1 ≤ 4 by decide))

/-- The finite deck-character radical implication on `A[m^4]`, on the literal
multiplication preimages of the downstairs charts and with the actual discrepancy. -/
theorem downstairs_difference_on_deckWindow {p : ℕ} [Fact p.Prime]
    (d : FirstLevel A p) (n : ℕ) (cover : ⊤ ≤ iSup U)
    
    {s : ∀ (y : deckWindow A (p^n)) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
    (B : Cocycle U) (upstairs : Cocycle (multiplicationChart (p^n) ∘ U))
    (low : ∀ (y : deckWindow A (p^n)), (p^n) • y = 0 → TranslationLift (B.pow (p^n)) y s)
    (upper : ∀ (y : deckWindow A (p^n)), (p^n)^2 • y = 0 →
      TranslationLift (upstairs.pow ((p^n)^2)) y (multiplicationChart_stable (s := s) (p^n)))
    (difference : ∀ x : deckWindow A (p^n),
      FrameIso ((B.translationDifference s ((p^n) • x)).pull (affineMap A (p^n) 0) (fun _ => le_rfl))
        (((upstairs.translationDifference (multiplicationChart_stable (s := s) (p^n)) x).pow ((p^n)^2))))
    (u : torsionPoints A (p^n))
    (trivial : ∀ (y : deckWindow A (p^n)) (hy : (p^n) • y = 0),
      commutatorScalar cover (low y hy) (low (intoDeckWindow u (dvd_window _))
        (Subtype.ext u.property)) = 1) :
    Nonempty (FrameIso ((B.translationDifference s (intoDeckWindow u (dvd_window _))).pow 0)
      (B.translationDifference s (intoDeckWindow u (dvd_window _)))) := by
  obtain ⟨x, z, w, hx, hu, hz, hw⟩ := d.deckWindow_divisions n u
  have eq := downstairs_difference_of_trivial_commutators d n cover
    (multiplicationChart_cover (p^n) cover)
    (B.compare_multiplicationDiscrepancy upstairs (p^n) (fun _ => le_rfl))
    (fun y hy => smul_zero_of_dvd (dvd_window _) hy)
    (d.deckWindow_deck_preimage n) hx hz hw low upper
    (fun x => TranslationLift.multiplicationDiscrepancy (p^n) (fun _ => le_rfl) x (difference x))
    (by
      intro y hy
      have aux : ∀ (v : deckWindow A (p^n)) (hv : (p^n) • v = 0),
          v = intoDeckWindow u (dvd_window _) → commutatorScalar cover (low y hy) (low v hv) = 1 := by
        rintro v hv rfl
        exact trivial y hy
      exact aux _ _ hu)
  simpa only [hu] using eq


/-- The two degree-zero identities combine with the multiple-translation identity
to give the square exponent required by the discrepancy lift. -/
def Cocycle.compare_power_differences (B : Cocycle U) (upstairs : Cocycle V)
    (m : ℕ) (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) (x : K)
    (invariant : ∀ y : K, FrameIso
      ((B.translationDifference s x).pull (translateG A y) (s y)) (B.translationDifference s x))
    (multiplication : FrameIso ((B.translationDifference s x).pull (affineMap A m 0) h)
      ((upstairs.translationDifference t x).pow m)) :
    FrameIso ((B.translationDifference s (m • x)).pull (affineMap A m 0) h)
      ((upstairs.translationDifference t x).pow (m^2)) := by
  let F := affineMap A m 0
  let P := B.translationDifference s x
  let Q := upstairs.translationDifference t x
  let first := (B.translationDifference_multiples x invariant m).pull F h
  refine first.comp ?_
  have e : (P.pow m).pull F h = (P.pull F h).pow m := by
    unfold Cocycle.pow Cocycle.pull
    congr 1
    funext i j
    exact map_pow _ _ _
  let middle : FrameIso ((P.pull F h).pow m) ((Q.pow m).pow m) :=
    { unit i := multiplication.unit i ^ m
      overlap i j := by
        simpa only [Cocycle.pow, map_pow, ← mul_pow] using
          congrArg (fun z : Γ(baseExt A, V i ⊓ V j)ˣ => z ^ m) (multiplication.overlap i j) }
  exact ((FrameIso.ofEq e).comp middle).comp (FrameIso.ofEq (by
    unfold Cocycle.pow
    congr 1
    funext i j
    rw [← pow_mul, pow_two]))


section WindowLevel
variable {m : ℕ}
variable (cover : ⊤ ≤ iSup U)
variable {s : ∀ (y : deckWindow A m) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
variable (B : Cocycle U)

/-- The finite commutator level on the given frame cover, with translations
restricted from the deck window to the subgroup killed by `m`. -/
def deckWindowLevel : FramedTorsionLevel A m where
  Index := I
  chart := U
  cover := cover
  bundle := B.pow m
  stable u := s (intoDeckWindow u (dvd_window m))

/-- The lifts on the finite commutator level are the same local units. -/
def deckWindowLevelLifts
    (low : ∀ (y : deckWindow A m), m • y = 0 → TranslationLift (B.pow m) y s) :
    (deckWindowLevel cover (s := s) B).Lifts :=
  fun u => low (intoDeckWindow u (dvd_window m)) (Subtype.ext u.property)

theorem deckWindowLevel_scalar
    (low : ∀ (y : deckWindow A m), m • y = 0 → TranslationLift (B.pow m) y s)
    (x y : torsionPoints A m) :
    (deckWindowLevel cover B).scalar (deckWindowLevelLifts cover B low) x y =
      commutatorScalar cover (low (intoDeckWindow x (dvd_window m)) (Subtype.ext x.property))
        (low (intoDeckWindow y (dvd_window m)) (Subtype.ext y.property)) := by
  apply (translation_commutator_scalar cover
    (low (intoDeckWindow x (dvd_window m)) (Subtype.ext x.property))
    (low (intoDeckWindow y (dvd_window m)) (Subtype.ext y.property))).unique
  · exact commutatorScalar_spec (deckWindowLevel cover B).cover
      (deckWindowLevelLifts cover B low x) (deckWindowLevelLifts cover B low y)
  · exact commutatorScalar_spec cover _ _

end WindowLevel

/-- The radical test for the finite commutator used by the Tate caller.
The degree argument is applied only after descent of the actual difference bundle. -/
theorem deckWindowLevel_radical {p degree : ℕ} [Fact p.Prime]
    (d : FirstLevel A p) (cover : ⊤ ≤ iSup U)
    (coprime : p.Coprime degree)
    {s : ∀ (y : deckWindow A (p^1)) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
    (B : Cocycle U) (upstairs : Cocycle (multiplicationChart (p^1) ∘ U))
    (low : ∀ (y : deckWindow A (p^1)), (p^1) • y = 0 → TranslationLift (B.pow (p^1)) y s)
    (upper : ∀ (y : deckWindow A (p^1)), (p^1)^2 • y = 0 →
      TranslationLift (upstairs.pow ((p^1)^2)) y (multiplicationChart_stable (s := s) (p^1)))
    (difference : ∀ x : deckWindow A (p^1),
      FrameIso ((B.translationDifference s ((p^1) • x)).pull (affineMap A (p^1) 0) (fun _ => le_rfl))
        ((upstairs.translationDifference (multiplicationChart_stable (s := s) (p^1)) x).pow ((p^1)^2)))
    (kernel_degree : ∀ x : torsionPoints A (p^1),
      let D := B.translationDifference s (intoDeckWindow x (dvd_window _))
      Nonempty (FrameIso (D.pow 0) D) → degree • x.val = 0)
    (x : torsionPoints A (p^1))
    (trivial : ∀ y, (deckWindowLevel cover B).root (deckWindowLevelLifts cover B low) x y = 1) :
    x = 0 := by
  apply Subtype.ext
  apply eq_zero_of_coprime_killed coprime x.val (by simpa only [pow_one] using (show (p^1) • x.val = 0 from x.property))
  apply kernel_degree x
  apply downstairs_difference_on_deckWindow d 1 cover B upstairs low upper difference x
  intro y hy
  let yy : torsionPoints A (p^1) := ⟨y.val, congrArg Subtype.val hy⟩
  have e : intoDeckWindow yy (dvd_window _) = y := Subtype.ext rfl
  have r := congrArg Subtype.val (trivial yy)
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  change read ((deckWindowLevel cover B).scalar (deckWindowLevelLifts cover B low) x yy) = 1 at r
  have scalar : (deckWindowLevel cover B).scalar (deckWindowLevelLifts cover B low) x yy = 1 :=
    Units.map_injective (Scheme.ΓSpecIso (.of Closure)).commRingCatIsoToRingEquiv.injective
      (r.trans (map_one read).symm)
  rw [deckWindowLevel_scalar] at scalar
  have reverse := (commutatorScalar_swap cover
    (low (intoDeckWindow x (dvd_window _)) (Subtype.ext x.property))
    (low (intoDeckWindow yy (dvd_window _)) (Subtype.ext yy.property))).trans (congrArg Inv.inv scalar)
  rw [inv_one] at reverse
  have carry : ∀ v (hv : (p^1) • v = 0), v = intoDeckWindow yy (dvd_window _) →
      commutatorScalar cover (low v hv)
        (low (intoDeckWindow x (dvd_window _)) (Subtype.ext x.property)) = 1 := by
    rintro v hv rfl
    exact reverse
  exact carry y hy e.symm


section DegreeZeroFrames
variable {p degree : ℕ} [Fact p.Prime]
variable {s : ∀ (y : deckWindow A (p^1)) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
variable (B : Cocycle U) (P : Cocycle (multiplicationChart (p^1) ∘ U))


variable (lowerInvariant : ∀ x y : deckWindow A (p^1), FrameIso
  ((B.translationDifference s x).pull (translateG A y) (s y)) (B.translationDifference s x))
variable (upperInvariant : ∀ x y : deckWindow A (p^1), FrameIso
  ((P.translationDifference (multiplicationChart_stable (s := s) (p^1)) x).pull (translateG A y) (multiplicationChart_stable (s := s) (p^1) y)) (P.translationDifference (multiplicationChart_stable (s := s) (p^1)) x))
variable (pullDifference : ∀ x : deckWindow A (p^1), FrameIso
  ((B.translationDifference s x).pull (affineMap A (p^1) 0) (fun _ => le_rfl))
  ((P.translationDifference (multiplicationChart_stable (s := s) (p^1)) x).pow (p^1)))

include upperInvariant pullDifference in
/-- The finite radical on the first deck window from degree-zero frame
comparisons, with the three lift families constructed by tensoring local units. -/
theorem deckWindowLevel_radical_of_degreeZeroFrames (d : FirstLevel A p) (cover : ⊤ ≤ iSup U)
     (coprime : p.Coprime degree)
    (kernel_degree : ∀ x : torsionPoints A (p^1),
      let D := B.translationDifference s (intoDeckWindow x (dvd_window _))
      Nonempty (FrameIso (D.pow 0) D) → degree • x.val = 0)
    (x : torsionPoints A (p^1))
    (trivial : ∀ y, (deckWindowLevel cover B).root
      (deckWindowLevelLifts cover B fun z hz => TranslationLift.of_invariant_difference hz (lowerInvariant z))
        x y = 1) : x = 0 :=
  deckWindowLevel_radical (s := s) d cover coprime B P
    (fun z hz => TranslationLift.of_invariant_difference hz (lowerInvariant z))
    (fun z hz => TranslationLift.of_invariant_difference hz (upperInvariant z))
    (fun z => B.compare_power_differences (s := s) (t := multiplicationChart_stable (s := s) (p^1)) P (p^1) (fun _ => le_rfl) z (lowerInvariant z) (pullDifference z))
    kernel_degree x trivial

open Betti
/-- Changing both local lifts leaves the root read from their commutator unchanged. -/
theorem _root_.Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FramedTorsionLevel.root_lift_independent {m : ℕ} (L : FramedTorsionLevel A m)
    (f g : L.Lifts) (x y : torsionPoints A m) : L.root f x y = L.root g x y := by
  apply Subtype.ext
  exact congrArg (Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom)
    (commutatorScalar_lift_independent L.cover (f x) (g x) (f y) (g y))

end DegreeZeroFrames


section RationalTower

open CategoryTheory.Limits
variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)

@[instance_reducible]
private def windowFintype (n : ℕ) : Fintype (deckWindow A (p^n)) := by
  classical
  have finite := torsion_levels A d (n*4)
  rw [pow_mul] at finite
  exact finite.fintype


variable (R : I → A.left.Opens)

/-- Take the (p^n) level on the actual invariant cores of the rational frame
opens. The window also contains the divided points needed by character descent. -/
def rationalWindowChart (n : ℕ) (i : I) : (baseExt A).Opens := by
  letI := windowFintype d n
  exact
    invariantCore (deckWindow A (p^n)) ((forgetBase A) ⁻¹ᵁ R i)

theorem rationalWindowChart_le (n : ℕ) (i : I) :
    rationalWindowChart d R n i ≤ (forgetBase A) ⁻¹ᵁ R i := by
  let := windowFintype d n
  exact
    invariantCore_le _ _

theorem rationalWindowChart_stable (n : ℕ) (y : deckWindow A (p^n)) (i : I) :
    rationalWindowChart d R n i ≤ (translateG A y) ⁻¹ᵁ rationalWindowChart d R n i := by
  let := windowFintype d n
  exact
    invariantCore_stable _ _ y

theorem rationalWindowChart_cover (n : ℕ)
    (orbit : ∀ z : baseExt A, ∃ i, ∀ y : deckWindow A (p^n),
      translateG A y z ∈ (forgetBase A) ⁻¹ᵁ R i) :
    ⊤ ≤ iSup (rationalWindowChart d R n) := by
  let := windowFintype d n
  exact
    invariantCore_cover _ orbit

omit [Fact p.Prime] in
private theorem window_action (n : ℕ) (g : Galois) (y : deckWindow A (p^n)) :
    action A g y.val ∈ deckWindow A (p^n) :=
  (torsionAction g y).property

theorem rationalWindowChart_galois (n : ℕ) (g : Galois) (i : I) :
    rationalWindowChart d R n i ≤ (baseExtOnSpec A g) ⁻¹ᵁ rationalWindowChart d R n i := by
  let := windowFintype d n
  apply invariantCore_galois _ _ _ (window_action n g)
  let F := baseExtOnSpec A g
  have e : F ≫ forgetBase A = forgetBase A := pullback.lift_fst _ _ _
  exact le_of_eq ((congrArg (fun f : baseExt A ⟶ A.left => f ⁻¹ᵁ R i) e).symm.trans
    (Scheme.Hom.comp_preimage F (forgetBase A) (R i)))

variable (C : Cocycle R)

/-- The same rational transition functions, pulled onto each window. -/
def rationalWindowBundle (n : ℕ) : Cocycle (rationalWindowChart d R n) :=
  C.pullAcross (forgetBase A) (rationalWindowChart_le d R n)

private theorem pullAcross_pow {X Y : Scheme} {U : I → Y.Opens} {V : I → X.Opens}
    (C : Cocycle U) (f : X ⟶ Y) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) (m : ℕ) :
    (C.pow m).pullAcross f h = (C.pullAcross f h).pow m := by
  unfold Cocycle.pow Cocycle.pullAcross
  congr 1
  funext i j
  exact map_pow _ _ _

/-- Galois equivariance of the commutators for the window family of one rational
bundle. The rational power is formed downstairs before pulling the frames back. -/
theorem rationalWindow_root_galois (n : ℕ) (cover : ⊤ ≤ iSup (rationalWindowChart d R n))
    (low : ∀ (y : deckWindow A (p^n)), (p^n) • y = 0 →
      TranslationLift ((rationalWindowBundle d R C n).pow (p^n)) y
        (rationalWindowChart_stable d R n))
    (g : Galois) (x y : torsionPoints A (p^n)) :
    let L := deckWindowLevel cover (rationalWindowBundle d R C n)
    let lift := deckWindowLevelLifts cover (rationalWindowBundle d R C n) low
    (L.root lift (torsionAction g x) (torsionAction g y)).val =
      Units.map g.toRingEquiv.toMonoidHom (L.root lift x y).val := by
  let m := p^n
  let B := rationalWindowBundle d R C n
  let h := rationalWindowChart_le d R n
  let e : FrameIso ((C.pow m).pullAcross (forgetBase A) h) (B.pow m) :=
    FrameIso.ofEq (pullAcross_pow C (forgetBase A) h m)
  let xx := intoDeckWindow x (dvd_window m)
  let yy := intoDeckWindow y (dvd_window m)
  let xg := intoDeckWindow (torsionAction g x) (dvd_window m)
  let yg := intoDeckWindow (torsionAction g y) (dvd_window m)
  let fx := low xx (Subtype.ext x.property)
  let fy := low yy (Subtype.ext y.property)
  let gx := low xg (Subtype.ext (torsionAction g x).property)
  let gy := low yg (Subtype.ext (torsionAction g y).property)
  have hx : m • xx = 0 := Subtype.ext x.property
  have hg : m • xg = 0 := Subtype.ext (torsionAction g x).property
  have hcomm := commutatorRoot_rationalDescent (C.pow m) cover cover h h g
    (rationalWindowChart_galois d R n g) (window_action n g)
    (fx.changeFrames e.symm) (fy.changeFrames e.symm) (gx.changeFrames e.symm) (gy.changeFrames e.symm)
    hx hg
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  change read (commutatorScalar cover (gx.changeFrames e.symm) (gy.changeFrames e.symm)) =
    Units.map g.toRingEquiv.toMonoidHom
      (read (commutatorScalar cover (fx.changeFrames e.symm) (fy.changeFrames e.symm))) at hcomm
  change read ((deckWindowLevel cover B).scalar (deckWindowLevelLifts cover B low)
    (torsionAction g x) (torsionAction g y)) =
      Units.map g.toRingEquiv.toMonoidHom
        (read ((deckWindowLevel cover B).scalar (deckWindowLevelLifts cover B low) x y))
  rw [deckWindowLevel_scalar, deckWindowLevel_scalar]
  exact (congrArg read (commutatorScalar_changeFrames cover e.symm gx gy)).symm.trans
    (hcomm.trans (congrArg (fun c => Units.map g.toRingEquiv.toMonoidHom (read c))
      (commutatorScalar_changeFrames cover e.symm fx fy)))

end RationalTower


section AdjacentPowers
variable {U V : I → (baseExt A).Opens}

/-- At every adjacent level the correction is the corresponding tensor power
of the one unpowered multiplication discrepancy. -/
def Cocycle.compare_adjacent_powers (B : Cocycle U) (P : Cocycle V)
    (p n : ℕ) (h : ∀ i, V i ≤ (affineMap A p 0) ⁻¹ᵁ U i) :
    FrameIso ((B.pow (p^n)).pull (affineMap A p 0) h)
      (((P.pow (p^(n+1))).pow p).tensor ((B.multiplicationDiscrepancy P p h).pow (p^n))) := by
  let F := affineMap A p 0
  let L := B.pull F h
  let D := B.multiplicationDiscrepancy P p h
  let m := p^n
  have source : (B.pow m).pull F h = L.pow m := by
    unfold L Cocycle.pow Cocycle.pull
    congr 1
    funext i j
    exact map_pow _ _ _
  let e := B.compare_multiplicationDiscrepancy P p h
  let power : FrameIso (L.pow m) (((P.pow (p^2)).tensor D).pow m) :=
    { unit i := e.unit i ^ m
      overlap i j := by
        simpa only [Cocycle.pow, map_pow, ← mul_pow] using
          congrArg (fun z : Γ(baseExt A, V i ⊓ V j)ˣ => z ^ m) (e.overlap i j) }
  have target : ((P.pow (p^2)).tensor D).pow m =
      ((P.pow (p^(n+1))).pow p).tensor (D.pow m) := by
    unfold Cocycle.pow Cocycle.tensor
    congr 1
    funext i j
    change ((P.transition i j ^ (p^2)) * D.transition i j)^m =
      (P.transition i j ^ (p^(n+1)))^p * D.transition i j ^ m
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ p n, pow_two]
    congr 2
    dsimp [m]
    ac_rfl
  exact ((FrameIso.ofEq source).comp power).comp (FrameIso.ofEq target)

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ)
variable (B : Cocycle U) (P : Cocycle V)
variable {s : ∀ (y : deckWindow A (p^(n+1))) i, U i ≤ (translateG A y) ⁻¹ᵁ U i}
variable {t : ∀ (y : deckWindow A (p^(n+1))) i, V i ≤ (translateG A y) ⁻¹ᵁ V i}

include d in
/-- Compare adjacent commutators on stable comparison charts using the
unpowered discrepancy lifts. The divided correction point comes from the
finite deck window. -/
theorem adjacent_root_on_comparison_charts
    (cover : ⊤ ≤ iSup U) (cover' : ⊤ ≤ iSup V)
    (h : ∀ i, V i ≤ (affineMap A p 0) ⁻¹ᵁ U i)
    (correction : ∀ x : deckWindow A (p^(n+1)), TranslationLift (B.multiplicationDiscrepancy P p h) x t)
    (x y : deckWindow A (p^(n+1))) (hx : p^(n+1) • x = 0) (hy : p^(n+1) • y = 0)
    (lowerX : TranslationLift (B.pow (p^n)) (p • x) s)
    (lowerY : TranslationLift (B.pow (p^n)) (p • y) s)
    (upperX : TranslationLift (P.pow (p^(n+1))) x t)
    (upperY : TranslationLift (P.pow (p^(n+1))) y t)
    (hl : p^n • (p • x) = 0) :
    (commutatorRoot cover' upperX upperY hx).val ^ p =
      (commutatorRoot cover lowerX lowerY hl).val := by
  obtain ⟨z, hz⟩ := d.deckWindow_deck_preimage (n+1) y hy
  exact commutatorRoot_division_of_discrepancy cover p cover' h
    (B.compare_adjacent_powers P p n h) lowerX lowerY upperX upperY
    ((correction x).tensorPower (p^n)) ((correction y).tensorPower (p^n))
    ((correction z).tensorPower (p^n)) hx hz hl

end AdjacentPowers


section RationalCaller
variable {p degree : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable {R : I → A.left.Opens} (C : Cocycle R)
variable (covers : ∀ n, ⊤ ≤ iSup (rationalWindowChart d R n))
variable (invariant : ∀ n (x y : deckWindow A (p^n)), FrameIso
  (((rationalWindowBundle d R C n).translationDifference (rationalWindowChart_stable d R n) x).pull
    (translateG A y) (rationalWindowChart_stable d R n y))
  ((rationalWindowBundle d R C n).translationDifference (rationalWindowChart_stable d R n) x))

/-- All finite levels use the indicated powers of the same rational bundle. -/
def rationalWindowLevel (n : ℕ) : FramedTorsionLevel A (p^n) :=
  deckWindowLevel (covers n) (s := rationalWindowChart_stable d R n) (rationalWindowBundle d R C n)

/-- Liftability on the window follows from the degree-zero comparison
of the original bundle. -/
def rationalWindowLevelLift (n : ℕ) : (rationalWindowLevel d C covers n).Lifts :=
  deckWindowLevelLifts (covers n) (rationalWindowBundle d R C n)
    (fun x hx => TranslationLift.of_invariant_difference hx (invariant n x))

/-- The finite cardinal of a polarization kernel kills each of its points. -/
theorem polarization_kernel_card_kills (ker : AddSubgroup (Points A)) {x : Points A}
    (hx : x ∈ ker) : Nat.card ker • x = 0 := by
  let y : ker := ⟨x, hx⟩
  exact congrArg Subtype.val (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard y))

/-- The upstairs frames of the same rational bundle on the multiplication cover. -/
def rationalWindowUpperBundle (j : I → I)
    (h : ∀ i, multiplicationChart (p^1) (rationalWindowChart d R 1 i) ≤
      (forgetBase A) ⁻¹ᵁ R (j i)) : Cocycle (multiplicationChart (p^1) ∘ rationalWindowChart d R 1) :=
  (C.reindex j).pullAcross (forgetBase A) h

end RationalCaller


section RationalRefinement

/-- The comparison chart refines the upper frame and the multiplication
preimage of the lower frame simultaneously. -/
abbrev adjacentWindowChart {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (R : I → A.left.Opens) (n : ℕ) (ij : I × I) : (baseExt A).Opens :=
  rationalWindowChart d R (n+1) ij.1 ⊓
    multiplicationChart p (rationalWindowChart d R (n+1) ij.2)

theorem adjacentWindowChart_cover {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (R : I → A.left.Opens) (n : ℕ) (cover : ⊤ ≤ iSup (rationalWindowChart d R (n+1))) :
    ⊤ ≤ iSup (adjacentWindowChart d R n) := by
  intro z hz
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover hz)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (multiplicationChart_cover p cover hz)
  exact Opens.mem_iSup.mpr ⟨(i,j), hi,hj⟩

private theorem inf_stable {X : Scheme} (T : X ⟶ X) {V W : X.Opens}
    (hv : V ≤ T ⁻¹ᵁ V) (hw : W ≤ T ⁻¹ᵁ W) : V ⊓ W ≤ T ⁻¹ᵁ (V ⊓ W) :=
  (inf_le_inf hv hw).trans (le_of_eq (T.preimage_inf (U := V) (V := W)).symm)

theorem adjacentWindowChart_stable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (R : I → A.left.Opens) (n : ℕ) (x : deckWindow A (p^(n+1))) (ij : I × I) :
    adjacentWindowChart d R n ij ≤ (translateG A x) ⁻¹ᵁ adjacentWindowChart d R n ij := by
  let T := translateG A (x : Points A)
  let V := rationalWindowChart d R (n+1) ij.1
  let W := multiplicationChart p (rationalWindowChart d R (n+1) ij.2)
  have hv : V ≤ T ⁻¹ᵁ V := rationalWindowChart_stable d R (n+1) x ij.1
  have hw : W ≤ T ⁻¹ᵁ W :=
    multiplicationChart_stable (A := A) (U := rationalWindowChart d R (n+1))
      (K := deckWindow A (p^(n+1))) (s := rationalWindowChart_stable d R (n+1)) p x ij.2
  exact inf_stable T hv hw

/-- The power of the same rational bundle on the upstairs comparison cover,
with the frame chosen by the upstairs index. -/
def adjacentWindowUpper {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    {R : I → A.left.Opens} (C : Cocycle R) (n : ℕ) :
    Cocycle (adjacentWindowChart d R n) :=
  (rationalWindowBundle d R C (n+1)).reindex Prod.fst |>.pull (𝟙 _) (fun _ => inf_le_left)


private theorem windowExponent_dvd (p n : ℕ) : (p^n)^4 ∣ (p^(n+1))^4 := by
  rw [← pow_mul, ← pow_mul]
  exact pow_dvd_pow p (Nat.mul_le_mul_right _ (Nat.le_succ n))

/-- A larger finite window cuts smaller opens from the same rational chart. -/
theorem rationalWindowChart_succ_le {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (R : I → A.left.Opens) (n : ℕ) (i : I) :
    rationalWindowChart d R (n+1) i ≤ rationalWindowChart d R n i := by
  intro z hz
  let U := (forgetBase A) ⁻¹ᵁ R i
  have e := (@mem_invariantCore _ _ _ (windowFintype d (n+1)) U z).mp hz
  apply (@mem_invariantCore _ _ _ (windowFintype d n) U z).mpr
  intro t
  exact e ⟨t.val, smul_zero_of_dvd (windowExponent_dvd p n) t.property⟩

/-- A lift computed after changing the indexing subgroup keeps its scalar
when the two translations have the same geometric representatives. -/
private theorem commutatorScalar_same_points
    {K H : AddSubgroup (Points A)} {C : Cocycle U}
    {s : ∀ (x : K) i, U i ≤ (translateG A x) ⁻¹ᵁ U i}
    {t : ∀ (x : H) i, U i ≤ (translateG A x) ⁻¹ᵁ U i}
    (cover : ⊤ ≤ iSup U) {x y : Points A} (xk : x ∈ K) (yk : y ∈ K)
    (xh : x ∈ H) (yh : y ∈ H)
    (f : TranslationLift C (⟨x,xk⟩ : K) s) (g : TranslationLift C (⟨y,yk⟩ : K) s) :
    commutatorScalar cover f g =
      commutatorScalar (K := H) cover (x := ⟨x,xh⟩) (y := ⟨y,yh⟩) (stable := t) f g :=
  (translation_commutator_scalar cover f g).unique
    (commutatorScalar_spec cover f g)
    (commutatorScalar_spec (K := H) cover (stable := t) (x := ⟨x,xh⟩) (y := ⟨y,yh⟩) f g)


variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable {R : I → A.left.Opens} (C : Cocycle R) (n : ℕ)

abbrev adjacentWindowLowerChart (ij : I × I) :=
  rationalWindowChart d R (n+1) ij.2

/-- Lower frames are pulled from the same rational cocycle and reindexed
by the downstairs coordinate of the comparison cover. -/
def adjacentWindowLower : Cocycle (adjacentWindowLowerChart (R := R) d n) :=
  (rationalWindowBundle d R C (n+1)).reindex Prod.snd

theorem adjacentWindowLower_cover (cover : ⊤ ≤ iSup (rationalWindowChart d R (n+1))) :
    ⊤ ≤ iSup (adjacentWindowLowerChart (R := R) d n) := by
  intro z hz
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover hz)
  exact Opens.mem_iSup.mpr ⟨(i,i), hi⟩

theorem adjacentWindowLower_stable (x : deckWindow A (p^(n+1))) (ij : I × I) :
    adjacentWindowLowerChart (R := R) d n ij ≤
      (translateG A x) ⁻¹ᵁ adjacentWindowLowerChart (R := R) d n ij :=
  rationalWindowChart_stable d R (n+1) x ij.2

theorem adjacentWindow_preimage (ij : I × I) :
    adjacentWindowChart d R n ij ≤ (affineMap A p 0) ⁻¹ᵁ adjacentWindowLowerChart (R := R) d n ij :=
  inf_le_right

/-- The frame comparison for the original bundle supplies the adjacent
commutator identity on the joint rational charts. -/
theorem adjacentWindow_root_of_difference
    (cover : ⊤ ≤ iSup (rationalWindowChart d R (n+1)))
    (difference : ∀ x : deckWindow A (p^(n+1)), FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n)
        (p • x)).pull (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow (p^2)))
    (x y : deckWindow A (p^(n+1))) (hx : p^(n+1) • x = 0) (hy : p^(n+1) • y = 0)
    (f : TranslationLift ((adjacentWindowLower d C n).pow (p^n)) (p • x)
      (adjacentWindowLower_stable (R := R) d n))
    (g : TranslationLift ((adjacentWindowLower d C n).pow (p^n)) (p • y)
      (adjacentWindowLower_stable (R := R) d n))
    (u : TranslationLift ((adjacentWindowUpper d C n).pow (p^(n+1))) x (adjacentWindowChart_stable d R n))
    (v : TranslationLift ((adjacentWindowUpper d C n).pow (p^(n+1))) y (adjacentWindowChart_stable d R n))
    (hl : p^n • (p • x) = 0) :
    (commutatorRoot (adjacentWindowChart_cover d R n cover) u v hx).val ^ p =
      (commutatorRoot (adjacentWindowLower_cover d n cover) f g hl).val :=
  adjacent_root_on_comparison_charts d n (adjacentWindowLower d C n) (adjacentWindowUpper d C n)
    (adjacentWindowLower_cover d n cover) (adjacentWindowChart_cover d R n cover)
    (adjacentWindow_preimage (R := R) d n)
    (fun z => TranslationLift.multiplicationDiscrepancy p (adjacentWindow_preimage (R := R) d n) z (difference z))
    x y hx hy f g u v hl


omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem rationalPull_refine {R : I → A.left.Opens} {U V : I → (baseExt A).Opens}
    (C : Cocycle R) (h : ∀ i, U i ≤ (forgetBase A) ⁻¹ᵁ R i)
    (r : ∀ i, V i ≤ U i) :
    (C.pullAcross (forgetBase A) h).pull (𝟙 (baseExt A)) r =
      C.pullAcross (forgetBase A) (fun i => (r i).trans (h i)) := by
  unfold Cocycle.pullAcross Cocycle.pull
  congr 1
  funext i j
  let F := forgetBase A
  let R₀ := R i ⊓ R j
  let U₀ := U i ⊓ U j
  let V₀ := V i ⊓ V j
  let b : U₀ ≤ F ⁻¹ᵁ R₀ := fun _ e => ⟨h i e.1, h j e.2⟩
  let a : V₀ ≤ U₀ := inf_le_inf (r i) (r j)
  apply Units.ext
  change (F.appLE R₀ U₀ b ≫ (𝟙 (baseExt A) : baseExt A ⟶ baseExt A).appLE U₀ V₀ a) (C.transition i j).val =
    (F.appLE R₀ V₀ (a.trans b)) (C.transition i j).val
  have idLE : (𝟙 (baseExt A) : baseExt A ⟶ baseExt A).appLE U₀ V₀ a =
      (baseExt A).presheaf.map (homOfLE a).op := by
    unfold Scheme.Hom.appLE
    rw [Scheme.Hom.id_app]
    exact Category.id_comp ((baseExt A).presheaf.map (homOfLE a).op)
  rw [idLE, Scheme.Hom.appLE_map]


private theorem pull_pow_for_refine {X : Scheme} {J : Type} {U V : J → X.Opens}
    (C : Cocycle U) (f : X ⟶ X) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) (k : ℕ) :
    (C.pow k).pull f h = (C.pull f h).pow k := by
  unfold Cocycle.pow Cocycle.pull
  congr 1
  funext i j
  exact map_pow _ _ _

/-- Pass the adjacent comparison on joint charts back to the two canonical
rational framed levels. Both refinements use the original rational cocycle. -/
theorem rationalWindow_division
    (covers : ∀ k, ⊤ ≤ iSup (rationalWindowChart d R k))
    (invariant : ∀ k (x y : deckWindow A (p^k)), FrameIso
      (((rationalWindowBundle d R C k).translationDifference (rationalWindowChart_stable d R k) x).pull
        (translateG A y) (rationalWindowChart_stable d R k y))
      ((rationalWindowBundle d R C k).translationDifference (rationalWindowChart_stable d R k) x))
    (difference : ∀ x : deckWindow A (p^(n+1)), FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n)
        (p • x)).pull (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow (p^2)))
    (x y : torsionPoints A (p^(n+1))) :
    ((rationalWindowLevel d C covers (n+1)).root
      (rationalWindowLevelLift d C covers invariant (n+1)) x y).val ^ p =
        ((rationalWindowLevel d C covers n).root (rationalWindowLevelLift d C covers invariant n)
          (torsionDivision n x) (torsionDivision n y)).val := by
  let K := deckWindow A (p^(n+1))
  let xx : K := intoDeckWindow x (dvd_window _)
  let yy : K := intoDeckWindow y (dvd_window _)
  let xl := intoDeckWindow (torsionDivision n x) (dvd_window _)
  let yl := intoDeckWindow (torsionDivision n y) (dvd_window _)
  let B := rationalWindowBundle d R C n
  let P := rationalWindowBundle d R C (n+1)
  let low (a : deckWindow A (p^n)) (ha : p^n • a = 0) :=
    TranslationLift.of_invariant_difference ha (invariant n a)
  let high (a : K) (ha : p^(n+1) • a = 0) :=
    TranslationLift.of_invariant_difference ha (invariant (n+1) a)
  let f := low xl (Subtype.ext (torsionDivision n x).property)
  let g := low yl (Subtype.ext (torsionDivision n y).property)
  let u := high xx (Subtype.ext x.property)
  let v := high yy (Subtype.ext y.property)
  let upCover := adjacentWindowChart_cover d R n (covers (n+1))
  let loCover := adjacentWindowLower_cover d n (covers (n+1))
  have loReindex : ⊤ ≤ iSup (rationalWindowChart d R n ∘ Prod.snd : I × I → _) := by
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (covers n hz)
    exact Opens.mem_iSup.mpr ⟨(i,i), hi⟩
  have upReindex : ⊤ ≤ iSup (rationalWindowChart d R (n+1) ∘ Prod.fst : I × I → _) := by
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (covers (n+1) hz)
    exact Opens.mem_iSup.mpr ⟨(i,i), hi⟩
  let r (ij : I × I) := rationalWindowChart_succ_le d R n ij.2
  let r' (ij : I × I) : adjacentWindowChart d R n ij ≤ rationalWindowChart d R (n+1) ij.1 :=
    inf_le_left
  let lowStable (a : deckWindow A (p^n)) (ij : I × I) :=
    adjacentWindowLower_stable (R := R) d n
      ⟨a.val, smul_zero_of_dvd (windowExponent_dvd p n) a.property⟩ ij
  let isoLow : FrameIso (((B.pow (p^n)).reindex Prod.snd).pull (𝟙 _) r)
      ((adjacentWindowLower d C n).pow (p^n)) := FrameIso.ofEq
    ((pull_pow_for_refine (B.reindex Prod.snd) (𝟙 _) r (p^n)).trans (by
      exact congrArg (fun Q : Cocycle (adjacentWindowLowerChart (R := R) d n) => Q.pow (p^n))
        (rationalPull_refine (C.reindex Prod.snd) (fun ij => rationalWindowChart_le d R n ij.2) r)))
  let isoUp : FrameIso (((P.pow (p^(n+1))).reindex Prod.fst).pull (𝟙 _) r')
      ((adjacentWindowUpper d C n).pow (p^(n+1))) := FrameIso.ofEq
    (pull_pow_for_refine (P.reindex Prod.fst) (𝟙 _) r' (p^(n+1)))
  let f' := (TranslationLift.refine r (stable' := lowStable) (f.reindex Prod.snd)).changeFrames isoLow
  let g' := (TranslationLift.refine r (stable' := lowStable) (g.reindex Prod.snd)).changeFrames isoLow
  let u' := (TranslationLift.refine r' (stable' := adjacentWindowChart_stable d R n)
    (u.reindex Prod.fst)).changeFrames isoUp
  let v' := (TranslationLift.refine r' (stable' := adjacentWindowChart_stable d R n)
    (v.reindex Prod.fst)).changeFrames isoUp
  have readLow : commutatorScalar (K := K) loCover (x := p • xx) (y := p • yy)
      (stable := adjacentWindowLower_stable (R := R) d n) f' g' = commutatorScalar (covers n) f g :=
    (commutatorScalar_same_points loCover _ _ _ _ f' g').symm.trans
      ((commutatorScalar_changeFrames loCover isoLow _ _).trans
        ((commutatorScalar_refine loReindex loCover r _ _).trans
          (commutatorScalar_reindex Prod.snd (covers n) loReindex f g)))
  have readUp : commutatorScalar upCover u' v' = commutatorScalar (covers (n+1)) u v :=
    (commutatorScalar_changeFrames upCover isoUp _ _).trans
      ((commutatorScalar_refine upReindex upCover r' _ _).trans
        (commutatorScalar_reindex Prod.fst (covers (n+1)) upReindex u v))
  have h := adjacentWindow_root_of_difference d C n (covers (n+1)) difference xx yy
    (Subtype.ext x.property) (Subtype.ext y.property) f' g' u' v'
    (Subtype.ext (torsionDivision n x).property)
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  change read (commutatorScalar upCover u' v') ^ p =
    read (commutatorScalar (K := K) loCover (x := p • xx) (y := p • yy)
      (stable := adjacentWindowLower_stable (R := R) d n) f' g') at h
  change read ((deckWindowLevel (covers (n+1)) P).scalar (deckWindowLevelLifts (covers (n+1)) P high) x y) ^ p =
    read ((deckWindowLevel (covers n) B).scalar (deckWindowLevelLifts (covers n) B low)
      (torsionDivision n x) (torsionDivision n y))
  rw [deckWindowLevel_scalar, deckWindowLevel_scalar]
  exact (congrArg (fun c => read c ^ p) readUp).symm.trans
    (h.trans (congrArg read readLow))

private def adjacentWindow_powerComparison
    (invariant : ∀ x y : deckWindow A (p^(n+1)), FrameIso
      (((rationalWindowBundle d R C (n+1)).translationDifference (rationalWindowChart_stable d R (n+1)) x).pull
        (translateG A y) (rationalWindowChart_stable d R (n+1) y))
      ((rationalWindowBundle d R C (n+1)).translationDifference (rationalWindowChart_stable d R (n+1)) x))
    (x : deckWindow A (p^(n+1)))
    (h : FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow p)) :
    FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n)
        (p • x)).pull (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow (p^2)) :=
  Cocycle.compare_power_differences (adjacentWindowLower d C n) (adjacentWindowUpper d C n)
    p (adjacentWindow_preimage (R := R) d n) x (fun y => (invariant x y).reindex Prod.snd) h

end RationalRefinement



section CubeFaces

variable {S : Scheme} {T X : Over S} [GrpObj X]
variable {R : I → X.left.Opens} {W : I → T.left.Opens}

/-- Partial sums at the eight vertices of the cube. -/
def cubeVertex (a b c : T ⟶ X) (s : Bool × Bool × Bool) : T ⟶ X :=
  (if s.1 then a else 1) * (if s.2.1 then b else 1) * (if s.2.2 then c else 1)

/-- Pull the frames along one partial sum of the cube. -/
def cubePull (C : Cocycle R) (a b c : T ⟶ X)
    (h : ∀ s i, W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R i) (s : Bool × Bool × Bool) : Cocycle W :=
  C.pullAcross (cubeVertex a b c s).left (h s)

/-- The rigidified cube in local frames, including the pullback at the
zero vertex. The eight vertices use the group law of the actual scheme. -/
def Cocycle.normalizedCube (C : Cocycle R) (a b c : T ⟶ X)
    (h : ∀ s i, W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R i) : Cocycle W :=
  let P := cubePull C a b c h
  let positive := (((P (true,true,true)).tensor (P (true,false,false))).tensor
      (P (false,true,false))).tensor (P (false,false,true))
  let negative := (((P (true,true,false)).tensor (P (true,false,true))).tensor
      (P (false,true,true))).tensor (P (false,false,false))
  positive.tensor negative.dual

private theorem cubePull_congr (C : Cocycle R) (a b c : T ⟶ X)
    (h : ∀ s i, W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R i)
    {s t : Bool × Bool × Bool} (e : cubeVertex a b c s = cubeVertex a b c t) :
    cubePull C a b c h s = cubePull C a b c h t := by
  have same {f g : T.left ⟶ X.left} (q : f = g)
      (hf : ∀ i, W i ≤ f ⁻¹ᵁ R i) (hg : ∀ i, W i ≤ g ⁻¹ᵁ R i) :
      C.pullAcross f hf = C.pullAcross g hg := by cases q; rfl
  let ee : (cubeVertex a b c s).left = (cubeVertex a b c t).left :=
    congrArg (fun f : T ⟶ X => f.left) e
  exact same ee (h s) (h t)

private theorem cubeCocycle_ext {P Q : Cocycle W}
    (h : ∀ i j, P.transition i j = Q.transition i j) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext fun i => funext (h i)

/-- The three coordinate-zero faces of the rigidified cube cancel in the
transition functions. This applies to the face morphisms of the triple product
and to their pullbacks to any test scheme. -/
theorem Cocycle.normalizedCube_face (C : Cocycle R) (a b c : T ⟶ X)
    (h : ∀ s i, W i ≤ (cubeVertex a b c s).left ⁻¹ᵁ R i)
    (face : a = 1 ∨ b = 1 ∨ c = 1) :
    C.normalizedCube a b c h = (cubePull C a b c h (false,false,false)).pow 0 := by
  let P := cubePull C a b c h
  have cancel {D E : Cocycle W} (e : D = E) : D.tensor E.dual = (P (false,false,false)).pow 0 := by
    subst E
    unfold Cocycle.tensor Cocycle.dual Cocycle.pow
    congr 1
    funext i j
    exact (mul_inv_cancel _).trans (pow_zero _).symm
  apply cancel
  change (((P (true,true,true)).tensor (P (true,false,false))).tensor
      (P (false,true,false))).tensor (P (false,false,true)) =
    (((P (true,true,false)).tensor (P (true,false,true))).tensor
      (P (false,true,true))).tensor (P (false,false,false))
  rcases face with ha | hb | hc
  · have pair (j k : Bool) : P (true,j,k) = P (false,j,k) :=
      cubePull_congr C a b c h (by simp [cubeVertex, ha])
    rw [pair true true, pair false false, pair true false, pair false true]
    apply cubeCocycle_ext
    intro i j
    simp only [Cocycle.tensor]
    ac_rfl
  · have pair (j k : Bool) : P (j,true,k) = P (j,false,k) :=
      cubePull_congr C a b c h (by simp [cubeVertex, hb])
    rw [pair true true, pair false false, pair true false, pair false true]
    apply cubeCocycle_ext
    intro i j
    simp only [Cocycle.tensor]
    ac_rfl
  · have pair (j k : Bool) : P (j,k,true) = P (j,k,false) :=
      cubePull_congr C a b c h (by simp [cubeVertex, hc])
    rw [pair true true, pair false false, pair true false, pair false true]

open CartesianMonoidalCategory
open scoped MonoidalCategory

/-- The normalized cube on the actual triple product, with the partial sums
formed from its three projections. -/
def Cocycle.normalizedCubeOnTriple (C : Cocycle R)
    {V : I → ((X ⊗ X) ⊗ X).left.Opens}
    (h : ∀ s i, V i ≤ (cubeVertex (fst (X ⊗ X) X ≫ fst X X)
        (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X) s).left ⁻¹ᵁ R i) : Cocycle V :=
  C.normalizedCube (fst (X ⊗ X) X ≫ fst X X) (fst (X ⊗ X) X ≫ snd X X)
    (snd (X ⊗ X) X) h

end CubeFaces


section AtlasComparison
open Opposite

private theorem restrict_restrict {X : Scheme} {D E F : X.Opens}
    (he : E ≤ D) (hf : F ≤ E) (u : Γ(X,D)ˣ) :
    restrict hf (restrict he u) = restrict (hf.trans he) u := by
  apply Units.ext
  change ((X.presheaf.map (homOfLE he).op) ≫ X.presheaf.map (homOfLE hf).op) u.val =
    (X.presheaf.map (homOfLE (hf.trans he)).op) u.val
  rw [← Functor.map_comp]
  rfl

private theorem Cocycle.transition_on {X : Scheme} {U : I → X.Opens}
    (C : Cocycle U) {D : X.Opens} (i j k : I)
    (hi : D ≤ U i) (hj : D ≤ U j) (hk : D ≤ U k) :
    restrict (le_inf hi hj) (C.transition i j) *
      restrict (le_inf hj hk) (C.transition j k) = restrict (le_inf hi hk) (C.transition i k) := by
  let r := restrict (le_inf (le_inf hi hj) hk)
  simpa only [r, map_mul, restrict_restrict] using congrArg r (C.cocycle i j k)

/-- Compare two choices of frame from the same atlas on a common cover.
The comparison uses the original mixed transition functions. -/
def Cocycle.compareAtlasPullbacks {X Y : Scheme} {U : I → Y.Opens} {J : Type}
    {V : J → X.Opens} (C : Cocycle U) (f : X ⟶ Y) (s t : J → I)
    (hs : ∀ i, V i ≤ f ⁻¹ᵁ U (s i)) (ht : ∀ i, V i ≤ f ⁻¹ᵁ U (t i)) :
    FrameIso ((C.reindex s).pullAcross f hs) ((C.reindex t).pullAcross f ht) := by
  let W : Bool × J → X.Opens := fun i => V i.2
  let a : Bool × J → I := fun i => if i.1 then s i.2 else t i.2
  let H : ∀ i, W i ≤ f ⁻¹ᵁ U (a i) := fun ⟨b,i⟩ => by cases b; exact ht i; exact hs i
  let D := (C.reindex a).pullAcross f H
  let unit (i : J) : Γ(X,V i)ˣ := restrict (le_inf le_rfl le_rfl) (D.transition (false,i) (true,i))
  refine ⟨unit, fun i j => ?_⟩
  let hi : V i ⊓ V j ≤ V i := inf_le_left
  let hj : V i ⊓ V j ≤ V j := inf_le_right
  have e₁ := D.transition_on (false,i) (true,i) (true,j) hi hi hj
  have e₂ := D.transition_on (false,i) (false,j) (true,j) hi hj hj
  have idRestrict (u : Γ(X,V i ⊓ V j)ˣ) : restrict le_rfl u = u := by
    apply Units.ext
    change (X.presheaf.map (𝟙 (op (V i ⊓ V j)))) u.val = u.val
    exact congrArg (fun k : Γ(X,V i ⊓ V j) ⟶ Γ(X,V i ⊓ V j) => k u.val) (CategoryTheory.Functor.map_id _ _)
  change restrict hi (unit i) * D.transition (true,i) (true,j) =
    restrict hj (unit j) * D.transition (false,i) (false,j)
  unfold unit
  rw [restrict_restrict, restrict_restrict]
  have e₁' : restrict (le_inf hi hi) (D.transition (false,i) (true,i)) *
        D.transition (true,i) (true,j) = D.transition (false,i) (true,j) :=
    (congrArg (fun u => restrict (le_inf hi hi) (D.transition (false,i) (true,i)) * u)
      (idRestrict _).symm).trans (e₁.trans (idRestrict _))
  have e₂' : D.transition (false,i) (false,j) *
        restrict (le_inf hj hj) (D.transition (false,j) (true,j)) = D.transition (false,i) (true,j) :=
    (congrArg (fun u => u * restrict (le_inf hj hj) (D.transition (false,j) (true,j)))
      (idRestrict _).symm).trans (e₂.trans (idRestrict _))
  exact e₁'.trans (e₂'.symm.trans (mul_comm _ _))

end AtlasComparison


section CommonFrames

variable {X Y Z S : Scheme} {U : I → Y.Opens} {J K₀ : Type}
variable {V : J → Z.Opens} {W : K₀ → S.Opens}

/-- Two pulled bundles have isomorphic local frames on some covering common
refinement. The frame labels on the two sides are independent. -/
def Cocycle.commonFrames (C : Cocycle U) (D : Cocycle V) (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  ∃ (P : Type) (O : P → X.Opens), (⊤ ≤ iSup O) ∧
    ∃ (s : P → I) (t : P → J) (hs : ∀ i, O i ≤ f ⁻¹ᵁ U (s i)) (ht : ∀ i, O i ≤ g ⁻¹ᵁ V (t i)),
      Nonempty (FrameIso ((C.reindex s).pullAcross f hs) ((D.reindex t).pullAcross g ht))

theorem Cocycle.commonFrames_refl (C : Cocycle U) (f : X ⟶ Y) (cover : ⊤ ≤ iSup U) :
    C.commonFrames C f f :=
  ⟨I, fun i => f ⁻¹ᵁ U i, (f.iSup_preimage_eq_top (top_unique cover)).ge, id, id,
    fun _ => le_rfl, fun _ => le_rfl, ⟨FrameIso.ofEq rfl⟩⟩

theorem Cocycle.commonFrames_symm {C : Cocycle U} {D : Cocycle V} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : C.commonFrames D f g) : D.commonFrames C g f := by
  obtain ⟨P, O, cover, s, t, hs, ht, ⟨e⟩⟩ := h
  exact ⟨P, O, cover, t, s, ht, hs, ⟨e.symm⟩⟩

private theorem pullAcross_pull {C : Cocycle U} {O Q : I → X.Opens}
    (f : X ⟶ X) (g : X ⟶ Y) (hg : ∀ i, O i ≤ g ⁻¹ᵁ U i)
    (hf : ∀ i, Q i ≤ f ⁻¹ᵁ O i) (hfg : ∀ i, Q i ≤ (f ≫ g) ⁻¹ᵁ U i) :
    (C.pullAcross g hg).pull f hf = C.pullAcross (f ≫ g) hfg := by
  unfold Cocycle.pullAcross Cocycle.pull
  congr 1
  funext i j
  let hi : O i ⊓ O j ≤ g ⁻¹ᵁ (U i ⊓ U j) := fun _ e => ⟨hg i e.1, hg j e.2⟩
  let hj : Q i ⊓ Q j ≤ f ⁻¹ᵁ (O i ⊓ O j) := fun _ e => ⟨hf i e.1, hf j e.2⟩
  let hk : Q i ⊓ Q j ≤ (f ≫ g) ⁻¹ᵁ (U i ⊓ U j) := fun _ e => ⟨hfg i e.1, hfg j e.2⟩
  apply Units.ext
  change (g.appLE _ _ hi ≫ f.appLE _ _ hj) (C.transition i j).val =
    ((f ≫ g).appLE _ _ hk) (C.transition i j).val
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem pullAcross_changeMap {C : Cocycle U} {O : I → X.Opens}
    {f g : X ⟶ Y} (e : f = g) (hf : ∀ i, O i ≤ f ⁻¹ᵁ U i) (hg : ∀ i, O i ≤ g ⁻¹ᵁ U i) :
    C.pullAcross f hf = C.pullAcross g hg := by cases e; rfl

private def FrameIso.pullAcross_refine {P : Type} {O Q : P → X.Opens}
    {C : Cocycle U} {D : Cocycle V} {f : X ⟶ Y} {g : X ⟶ Z}
    {s : P → I} {t : P → J} {hs : ∀ i, O i ≤ f ⁻¹ᵁ U (s i)}
    {ht : ∀ i, O i ≤ g ⁻¹ᵁ V (t i)}
    (e : FrameIso ((C.reindex s).pullAcross f hs) ((D.reindex t).pullAcross g ht)) (r : ∀ i, Q i ≤ O i) :
    FrameIso ((C.reindex s).pullAcross f (fun i => (r i).trans (hs i)))
      ((D.reindex t).pullAcross g (fun i => (r i).trans (ht i))) := by
  let F : X ⟶ X := 𝟙 X
  have cf := pullAcross_pull (C := C.reindex s) F f hs r (fun i => (r i).trans (hs i))
  have cg := pullAcross_pull (C := D.reindex t) F g ht r (fun i => (r i).trans (ht i))
  have cf' := cf.trans (pullAcross_changeMap (C := C.reindex s) (Category.id_comp f) (fun i => (r i).trans (hs i)) (fun i => (r i).trans (hs i)))
  have cg' := cg.trans (pullAcross_changeMap (C := D.reindex t) (Category.id_comp g) (fun i => (r i).trans (ht i)) (fun i => (r i).trans (ht i)))
  exact ((FrameIso.ofEq cf'.symm).comp (e.pull F r)).comp (FrameIso.ofEq cg')

/-- Compatibility of bundle presentations is transitive, even when the
middle bundle uses different frame indices on the two input covers. -/
theorem Cocycle.commonFrames_trans {C : Cocycle U} {D : Cocycle V} {E : Cocycle W}
    {f : X ⟶ Y} {g : X ⟶ Z} {h : X ⟶ S}
    (e : C.commonFrames D f g) (q : D.commonFrames E g h) :
    C.commonFrames E f h := by
  obtain ⟨P, O, co, s, t, hs, ht, ⟨e⟩⟩ := e
  obtain ⟨Q, N, cn, u, v, hu, hv, ⟨q⟩⟩ := q
  let M : P × Q → X.Opens := fun a => O a.1 ⊓ N a.2
  have cover : ⊤ ≤ iSup M := by
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (co hz)
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (cn hz)
    exact Opens.mem_iSup.mpr ⟨(i,j), hi,hj⟩
  let r (a : P × Q) : M a ≤ O a.1 := inf_le_left
  let l (a : P × Q) : M a ≤ N a.2 := inf_le_right
  refine ⟨P × Q, M, cover, s ∘ Prod.fst, v ∘ Prod.snd,
    fun a => (r a).trans (hs a.1), fun a => (l a).trans (hv a.2), ?_⟩
  let e₀ : FrameIso ((C.reindex (s ∘ Prod.fst : P × Q → I)).pullAcross f (W := O ∘ Prod.fst) (fun a => hs a.1))
      ((D.reindex (t ∘ Prod.fst : P × Q → J)).pullAcross g (W := O ∘ Prod.fst) (fun a => ht a.1)) :=
    e.reindex Prod.fst
  let q₀ : FrameIso ((D.reindex (u ∘ Prod.snd : P × Q → J)).pullAcross g (W := N ∘ Prod.snd) (fun a => hu a.2))
      ((E.reindex (v ∘ Prod.snd : P × Q → K₀)).pullAcross h (W := N ∘ Prod.snd) (fun a => hv a.2)) :=
    q.reindex Prod.snd
  let e' := e₀.pullAcross_refine (s := s ∘ Prod.fst) (t := t ∘ Prod.fst)
    (hs := fun a => hs a.1) (ht := fun a => ht a.1) r
  let q' := q₀.pullAcross_refine (s := u ∘ Prod.snd) (t := v ∘ Prod.snd)
    (hs := fun a => hu a.2) (ht := fun a => hv a.2) l
  let mid := D.compareAtlasPullbacks (V := M) g (t ∘ Prod.fst) (u ∘ Prod.snd)
    (fun a => (r a).trans (ht a.1)) (fun a => (l a).trans (hu a.2))
  exact ⟨(e'.comp mid).comp q'⟩

/-- Pull both sides of a common-refinement isomorphism along a further
scheme morphism. -/
theorem Cocycle.commonFrames_precomp {C : Cocycle U} {D : Cocycle V} {f : X ⟶ Y} {g : X ⟶ Z}
    (e : C.commonFrames D f g) (a : X ⟶ X) :
    C.commonFrames D (a ≫ f) (a ≫ g) := by
  obtain ⟨P, O, co, s, t, hs, ht, ⟨e⟩⟩ := e
  let M (i : P) := a ⁻¹ᵁ O i
  let ls (i : P) : M i ≤ (a ≫ f) ⁻¹ᵁ U (s i) := a.preimage_mono (hs i)
  let lt (i : P) : M i ≤ (a ≫ g) ⁻¹ᵁ V (t i) := a.preimage_mono (ht i)
  refine ⟨P, M, (a.iSup_preimage_eq_top (top_unique co)).ge, s, t, ls, lt, ?_⟩
  let es := pullAcross_pull (C := C.reindex s) a f hs (fun _ => le_rfl) ls
  let et := pullAcross_pull (C := D.reindex t) a g ht (fun _ => le_rfl) lt
  exact ⟨((FrameIso.ofEq es.symm).comp (e.pull a (fun _ => le_rfl))).comp (FrameIso.ofEq et)⟩

end CommonFrames


section Stabilizer

variable {R : I → A.left.Opens} (C : Cocycle R)
variable (coverR : ⊤ ≤ iSup R)

/-- The intrinsic geometric stabilizer of the rational framed bundle. -/
def Cocycle.translationStabilizer : AddSubgroup (Points A) where
  carrier := {x | C.commonFrames C (forgetBase A) (translateG A x ≫ forgetBase A)}
  zero_mem' := by
    change C.commonFrames C (forgetBase A) (translateG A 0 ≫ forgetBase A)
    rw [translate_zero, Category.id_comp]
    exact C.commonFrames_refl _ coverR
  add_mem' := by
    intro x y hx hy
    change C.commonFrames C (forgetBase A) (translateG A x ≫ forgetBase A) at hx
    change C.commonFrames C (forgetBase A) (translateG A y ≫ forgetBase A) at hy
    change C.commonFrames C (forgetBase A) (translateG A (x+y) ≫ forgetBase A)
    have step := Cocycle.commonFrames_precomp hy (translateG A x)
    rw [← Category.assoc, translate_add] at step
    exact Cocycle.commonFrames_trans hx step
  neg_mem' := by
    intro x hx
    change C.commonFrames C (forgetBase A) (translateG A x ≫ forgetBase A) at hx
    change C.commonFrames C (forgetBase A) (translateG A (-x) ≫ forgetBase A)
    have step := Cocycle.commonFrames_precomp hx (translateG A (-x))
    rw [← Category.assoc, translate_add, neg_add_cancel, translate_zero, Category.id_comp] at step
    exact Cocycle.commonFrames_symm step

/-- A change of rational atlas by a common-refinement isomorphism preserves
the subgroup, tested entirely by geometric translations. -/
theorem Cocycle.translationStabilizer_eq_of_commonFrames {J : Type} {S : J → A.left.Opens}
    (D : Cocycle S) (coverS : ⊤ ≤ iSup S)
    (e : C.commonFrames D (forgetBase A) (forgetBase A)) :
    C.translationStabilizer coverR = D.translationStabilizer coverS := by
  ext x
  change C.commonFrames C (forgetBase A) (translateG A x ≫ forgetBase A) ↔
    D.commonFrames D (forgetBase A) (translateG A x ≫ forgetBase A)
  have moved := Cocycle.commonFrames_precomp e (translateG A x)
  exact ⟨fun h => Cocycle.commonFrames_trans (Cocycle.commonFrames_trans (Cocycle.commonFrames_symm e) h) moved,
    fun h => Cocycle.commonFrames_trans (Cocycle.commonFrames_trans e h) (Cocycle.commonFrames_symm moved)⟩

set_option maxHeartbeats 400000 in
/-- A trivial difference on the actual deck charts gives membership in the
intrinsic stabilizer. -/
theorem Cocycle.mem_translationStabilizer_of_trivializedDifference
    {J : Type} {V : J → (baseExt A).Opens} {K : AddSubgroup (Points A)}
    (cover : ⊤ ≤ iSup V) (j : J → I) (h : ∀ i, V i ≤ (forgetBase A) ⁻¹ᵁ R (j i))
    {stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i} (x : K)
    (triv : Nonempty (FrameIso ((((C.reindex j).pullAcross (forgetBase A) h).translationDifference stable x).pow 0)
      (((C.reindex j).pullAcross (forgetBase A) h).translationDifference stable x))) :
    (x : Points A) ∈ C.translationStabilizer coverR := by
  obtain ⟨t⟩ := triv
  let f := translateG A (x : Points A)
  let ht (i : J) : V i ≤ (f ≫ forgetBase A) ⁻¹ᵁ R (j i) :=
    (stable x i).trans (f.preimage_mono (h i))
  let e : ((C.reindex j).pullAcross (forgetBase A) h).pull f (stable x) = (C.reindex j).pullAcross (f ≫ forgetBase A) ht :=
    pullAcross_pull (C := C.reindex j) (O := V) (Q := V) f (forgetBase A) h (stable x) ht
  change C.commonFrames C (forgetBase A) (f ≫ forgetBase A)
  refine ⟨J, V, cover, j, j, h, ht, ?_⟩
  let B := (C.reindex j).pullAcross (forgetBase A) h
  have pow0 : B.pow 0 = (B.translationDifference stable x).pow 0 := by
    unfold Cocycle.pow
    congr 1
    funext i j
    simp only [pow_zero]
  let l : TranslationLift B x stable :=
    TranslationLift.ofTrivializedDifference ((FrameIso.ofEq pow0).comp t)
  exact ⟨FrameIso.comp l (FrameIso.ofEq e)⟩

/-- The original rational atlas covers once any of its invariant pullback
windows covers. This introduces no atlas-cover premise into the caller. -/
theorem rationalAtlas_cover_of_window {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (cover : ⊤ ≤ iSup (rationalWindowChart d R n)) : ⊤ ≤ iSup R := by
  intro x _
  obtain ⟨z, rfl⟩ := (forgetBase A).surjective x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover (show z ∈ (⊤ : (baseExt A).Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨i, rationalWindowChart_le d R n i hi⟩

end Stabilizer


section IndependentCube

open CartesianMonoidalCategory
open scoped MonoidalCategory

variable {S : Scheme} {T X : Over S} [GrpObj X]
variable {R : I → X.left.Opens}

/-- A cube chart chooses its rational frame separately at all eight vertices. -/
def cubeRefinement (a b c : T ⟶ X) (j : (Bool × Bool × Bool) → I) : T.left.Opens :=
  Finset.univ.inf fun s => (cubeVertex a b c s).left ⁻¹ᵁ R (j s)

theorem cubeRefinement_le (a b c : T ⟶ X) (j : (Bool × Bool × Bool) → I) (s : Bool × Bool × Bool) :
    cubeRefinement (R := R) a b c j ≤ (cubeVertex a b c s).left ⁻¹ᵁ R (j s) :=
  Finset.inf_le (Finset.mem_univ s)

private theorem mem_finset_inf_open {X : Scheme} {B : Type} [DecidableEq B] (s : Finset B)
    (U : B → X.Opens) (x : X) :
    x ∈ s.inf U ↔ ∀ b ∈ s, x ∈ U b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.inf_insert]
    change (x ∈ U b ∧ x ∈ s.inf U) ↔ _
    rw [ih, Finset.forall_mem_insert]

/-- The independent-index construction covers over every test scheme,
in particular the whole triple product. -/
theorem cubeRefinement_cover (a b c : T ⟶ X) (cover : ⊤ ≤ iSup R) :
    ⊤ ≤ iSup (cubeRefinement (R := R) a b c) := by
  intro x _
  have ex (s : Bool × Bool × Bool) : ∃ i, (cubeVertex a b c s).left x ∈ R i :=
    Opens.mem_iSup.mp (cover (show (cubeVertex a b c s).left x ∈ (⊤ : X.left.Opens) from trivial))
  choose j hj using ex
  exact Opens.mem_iSup.mpr ⟨j, (mem_finset_inf_open _ _ _).mpr (fun s _ => hj s)⟩

/-- Pullback of the same term at each vertex to the independent-index cover. -/
def cubeRefinement_term (C : Cocycle R) (a b c : T ⟶ X) (s : Bool × Bool × Bool) :
    Cocycle (cubeRefinement (R := R) a b c) :=
  (C.reindex fun j => j s).pullAcross (cubeVertex a b c s).left
    (fun j => cubeRefinement_le a b c j s)

/-- The normalized cube of the input cocycle on the covering joint atlas. -/
def Cocycle.normalizedCubeOnRefinement (C : Cocycle R) (a b c : T ⟶ X) :
    Cocycle (cubeRefinement (R := R) a b c) :=
  let P := cubeRefinement_term C a b c
  let positive := (((P (true,true,true)).tensor (P (true,false,false))).tensor
      (P (false,true,false))).tensor (P (false,false,true))
  let negative := (((P (true,true,false)).tensor (P (true,false,true))).tensor
      (P (false,true,true))).tensor (P (false,false,false))
  positive.tensor negative.dual

/-- The pullbacks at coinciding vertices are isomorphic even if they use
different frame labels, as happens on coordinate-zero faces. -/
def cubeRefinement_compareVertices (C : Cocycle R) (a b c : T ⟶ X)
    (s t : Bool × Bool × Bool) (e : cubeVertex a b c s = cubeVertex a b c t) :
    FrameIso (cubeRefinement_term C a b c s) (cubeRefinement_term C a b c t) := by
  let f := (cubeVertex a b c s).left
  let g := (cubeVertex a b c t).left
  let eq : f = g := congrArg (fun q : T ⟶ X => q.left) e
  let ht (j : (Bool × Bool × Bool) → I) : cubeRefinement (R := R) a b c j ≤ f ⁻¹ᵁ R (j t) :=
    eq.symm ▸ cubeRefinement_le a b c j t
  let i := C.compareAtlasPullbacks f (fun j => j s) (fun j => j t)
    (fun j => cubeRefinement_le a b c j s) ht
  exact i.comp (FrameIso.ofEq (pullAcross_changeMap eq ht (fun j => cubeRefinement_le a b c j t)))

/-- The covering cube atlas on the actual triple product of the group scheme. -/
abbrev cubeTripleRefinement (X : Over S) [GrpObj X] (R : I → X.left.Opens) :=
  cubeRefinement (R := R) (fst (X ⊗ X) X ≫ fst X X)
    (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)

theorem cubeTripleRefinement_cover (X : Over S) [GrpObj X] (R : I → X.left.Opens)
    (cover : ⊤ ≤ iSup R) : ⊤ ≤ iSup (cubeTripleRefinement X R) :=
  cubeRefinement_cover _ _ _ cover

/-- The normalized cube of the given bundle on the independent-index atlas. -/
def Cocycle.normalizedCubeOnTripleRefinement (C : Cocycle R) : Cocycle (cubeTripleRefinement X R) :=
  C.normalizedCubeOnRefinement (fst (X ⊗ X) X ≫ fst X X)
    (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)

end IndependentCube


section MultiplicationShrinking

/-- Remove the closed image of the complement. The resulting open contains
exactly the points whose full fibre lies in the chosen upstairs open. -/
def fibreContainedOpen {X Y : Scheme} (f : X ⟶ Y) (hf : IsClosedMap f)
    (U : X.Opens) : Y.Opens :=
  ⟨(f '' (U : Set X)ᶜ)ᶜ, (hf _ U.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_fibreContainedOpen {X Y : Scheme} (f : X ⟶ Y) (hf : IsClosedMap f)
    (U : X.Opens) (y : Y) :
    y ∈ fibreContainedOpen f hf U ↔ ∀ x : X, f x = y → x ∈ U := by
  constructor
  · intro hy x hx
    by_contra h
    exact hy ⟨x, h, hx⟩
  · intro hy h
    obtain ⟨x, hx, eq⟩ := h
    exact hx (hy x eq)

theorem preimage_fibreContainedOpen_le {X Y : Scheme} (f : X ⟶ Y) (hf : IsClosedMap f)
    (U : X.Opens) :
    f ⁻¹ᵁ fibreContainedOpen f hf U ≤ U :=
  fun x hx => (mem_fibreContainedOpen f hf U (f x)).mp hx x rfl

/-- Simultaneous affine shrinking for a fibre and its full inverse image
under a second finite morphism. The affine opens are nonempty whenever the
designated point has the indicated preimages. -/
theorem exists_affine_fibre_shrink {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [IsFinite g] (U : X.Opens) (V : Y.Opens) (z : Z)
    (inV : ∀ y : Y, g y = z → y ∈ V) (inU : ∀ x : X, g (f x) = z → x ∈ U) :
    ∃ O : Z.Opens, IsAffineOpen O ∧ z ∈ O ∧
      IsAffineOpen (g ⁻¹ᵁ O) ∧ IsAffineOpen (f ⁻¹ᵁ (g ⁻¹ᵁ O)) ∧
      g ⁻¹ᵁ O ≤ V ∧ f ⁻¹ᵁ (g ⁻¹ᵁ O) ≤ U := by
  let good := fibreContainedOpen f f.isClosedMap U
  let middle := V ⊓ good
  let below := fibreContainedOpen g g.isClosedMap middle
  have hz : z ∈ below := (mem_fibreContainedOpen g g.isClosedMap middle z).mpr (fun y hy =>
    ⟨inV y hy, (mem_fibreContainedOpen f f.isClosedMap U y).mpr (fun x hx => inU x (by rw [hx,hy]))⟩)
  obtain ⟨O, affine, mem, le⟩ := exists_isAffineOpen_mem_and_subset hz
  have : IsAffineHom f := IsFinite.toIsAffineHom (f := f)
  have : IsAffineHom g := IsFinite.toIsAffineHom (f := g)
  have le' : g ⁻¹ᵁ O ≤ middle := (g.preimage_mono le).trans
    (preimage_fibreContainedOpen_le g g.isClosedMap middle)
  exact ⟨O, affine, mem, affine.preimage g, (affine.preimage g).preimage f,
    le'.trans inf_le_left,
    (f.preimage_mono (le'.trans inf_le_right)).trans (preimage_fibreContainedOpen_le f f.isClosedMap U)⟩

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)

include d in
/-- Both rational point sets that must be trivialized for the deck chart
are finite, including above nonclosed points. -/
theorem finite_rationalWindow_fibres (n : ℕ) (z : A.left) :
    Set.Finite {y : A.left | rationalPower A (p^n) y = z} ∧
      Set.Finite {x : A.left | rationalPower A (p^n) (rationalPower A p x) = z} := by
  have : IsFinite (rationalPower A (p^n)) := rational_finite A d n
  have : IsFinite (rationalPower A p) := by simpa only [pow_one] using rational_finite A d 1
  exact ⟨(rationalPower A (p^n)).finite_preimage_singleton z,
    ((rationalPower A p) ≫ (rationalPower A (p^n))).finite_preimage_singleton z⟩

include d in
/-- Rational simultaneous shrinking yields genuine affine geometric charts,
stable under every translation killed by the downstairs multiplication. -/
theorem exists_stable_rational_fibre_shrink (n : ℕ) (z : baseExt A)
    (U V : A.left.Opens)
    (inV : ∀ y : A.left, rationalPower A (p^n) y = rationalPower A (p^n) (forgetBase A z) → y ∈ V)
    (inU : ∀ x : A.left, rationalPower A (p^n) (rationalPower A p x) =
      rationalPower A (p^n) (forgetBase A z) → x ∈ U) :
    ∃ O : A.left.Opens,
      let W := ratPatch A O
      z ∈ W ∧ IsAffineOpen W ∧ Nonempty W ∧
      (∀ x : Points A, p^n • x = 0 → translateG A x ⁻¹ᵁ W = W) ∧
      O ≤ V ∧ rationalPower A p ⁻¹ᵁ O ≤ U ∧
      multiplicationChart p W = ratPatch A (rationalPower A p ⁻¹ᵁ O) := by
  let f := rationalPower A p
  let g := rationalPower A (p^n)
  have : IsFinite f := by simpa only [f, pow_one] using rational_finite A d 1
  have : IsFinite g := rational_finite A d n
  obtain ⟨B, _, mem, aff, _, leV, leU⟩ := exists_affine_fibre_shrink f g U V
    (g (forgetBase A z)) inV inU
  let O := g ⁻¹ᵁ B
  have mem' : z ∈ ratPatch A O := mem
  refine ⟨O, mem', rat_affine A aff, ⟨⟨z, mem'⟩⟩, ?_, leV, leU, rat_pre A O p⟩
  intro x hx
  let F := affineMap A (p^n) 0
  let T := translateG A x
  have e : T ≫ F = F := translate_power A x hx
  have e' : ratPatch A O = F ⁻¹ᵁ ratPatch A B := (rat_pre A B (p^n)).symm
  calc
    T ⁻¹ᵁ ratPatch A O = T ⁻¹ᵁ (F ⁻¹ᵁ ratPatch A B) :=
      congrArg (fun V : (baseExt A).Opens => T ⁻¹ᵁ V) e'
    _ = (T ≫ F) ⁻¹ᵁ ratPatch A B := (Scheme.Hom.comp_preimage T F _).symm
    _ = ratPatch A O := (congrArg (fun a : baseExt A ⟶ baseExt A => a ⁻¹ᵁ ratPatch A B) e).trans e'.symm

end MultiplicationShrinking


section ConstantFrames

private theorem restrict_refl {X : Scheme} {V : X.Opens} (u : Γ(X,V)ˣ) :
    restrict le_rfl u = u := by
  apply Units.ext
  change (X.presheaf.map (𝟙 (Opposite.op V))) u.val = u.val
  exact congrArg (fun f : Γ(X,V) ⟶ Γ(X,V) => f u.val) (CategoryTheory.Functor.map_id _ _)

theorem Cocycle.transition_self {X : Scheme} {U : I → X.Opens} (C : Cocycle U) (i : I) :
    C.transition i i = 1 := by
  have h := C.transition_on (D := U i ⊓ U i) i i i inf_le_left inf_le_left inf_le_left
  change restrict le_rfl (C.transition i i) * restrict le_rfl (C.transition i i) =
    restrict le_rfl (C.transition i i) at h
  rw [restrict_refl] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- A cocycle pulled through a field point has a trivializing frame on any
cover on which its coordinate pullbacks are given. The common frame is read
at that point, and the original mixed transition units effect the change. -/
def Cocycle.trivialize_constant_pullback {X Y : Scheme} {R : I → Y.Opens} {J : Type}
    {W : J → X.Opens} {k : Type} [Field k] (C : Cocycle R) (cover : ⊤ ≤ iSup R)
    (p : Spec (.of k) ⟶ Y) (f : X ⟶ Spec (.of k)) (s : J → I)
    (hs : ∀ i, W i ≤ (f ≫ p) ⁻¹ᵁ R (s i)) :
    FrameIso ((C.reindex s).pullAcross (f ≫ p) hs)
      (((C.reindex s).pullAcross (f ≫ p) hs).pow 0) := by
  let o : Spec (.of k) := default
  let or := Opens.mem_iSup.mp (cover (show p o ∈ (⊤ : Y.Opens) from trivial))
  let i := Classical.choose or
  have hi : p o ∈ R i := Classical.choose_spec or
  let ht (j : J) : W j ≤ (f ≫ p) ⁻¹ᵁ R i := fun z _ => by
    change p (f z) ∈ R i
    rw [Subsingleton.elim (f z) o]
    exact hi
  let e := C.compareAtlasPullbacks (f ≫ p) s (fun _ => i) hs ht
  have zero : ((C.reindex (fun _ : J => i)).pullAcross (f ≫ p) ht) =
      ((C.reindex s).pullAcross (f ≫ p) hs).pow 0 := by
    unfold Cocycle.pullAcross Cocycle.reindex Cocycle.pow
    congr 1
    funext a b
    rw [C.transition_self, map_one, pow_zero]
  exact e.comp (FrameIso.ofEq zero)

end ConstantFrames

section KernelDegree

/-- For a represented finite étale fibre over the geometric field, its
geometric point count is its rank. This is the degree comparison used
after identifying the fibre with the intrinsic stabilizer. -/
theorem finiteEtale_geometric_card {B : Type} [CommRing B] [Algebra Closure B]
    [Module.Finite Closure B] [Algebra.Etale Closure B] :
    Nat.card (B →ₐ[Closure] Closure) = Module.finrank Closure B := by
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Closure B
  let p := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Closure B
  have : IsArtinianRing B := isArtinian_of_tower Closure inferInstance
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  rw [Nat.card_congr p, Nat.card_eq_fintype_card, e.toLinearEquiv.finrank_eq, Module.finrank_pi]

/-- Counting a represented geometric kernel gives the coprimality needed by
the deck argument. The equivalence must identify the actual geometric fibre. -/
theorem Cocycle.coprime_stabilizer_of_etaleFibre {R : I → A.left.Opens}
    (C : Cocycle R) (cover : ⊤ ≤ iSup R) {B : Type} [CommRing B] [Algebra Closure B]
    [Module.Finite Closure B] [Algebra.Etale Closure B]
    (fibre : C.translationStabilizer cover ≃ (B →ₐ[Closure] Closure))
    {p : ℕ} (h : p.Coprime (Module.finrank Closure B)) :
    p.Coprime (Nat.card (C.translationStabilizer cover)) := by
  rw [Nat.card_congr fibre, finiteEtale_geometric_card]
  exact h

end KernelDegree



section Rigidification

/-- On a proper integral scheme over the geometric field, a frame
isomorphism is determined by its value on one fibre. -/
theorem FrameIso.eq_of_rigidified {X : Scheme} [IsIntegral X]
    (π : X ⟶ Spec (.of Closure)) [IsProper π]
    (o : Spec (.of Closure) ⟶ X) {U : I → X.Opens} (cover : ⊤ ≤ iSup U)
    {C D : Cocycle U} (f g : FrameIso C D) (i : I) (hi : ⊤ ≤ o ⁻¹ᵁ U i)
    (agree : Units.map (o.appLE (U i) ⊤ hi).hom.toMonoidHom (f.unit i) =
      Units.map (o.appLE (U i) ⊤ hi).hom.toMonoidHom (g.unit i)) :
    f = g := by
  obtain ⟨r, hr, _⟩ := existsUnique_frameRatio cover f g
  let read := Units.map (o.appLE (U i) ⊤ hi).hom.toMonoidHom
  have h₁ : read (restrict le_top r) = 1 := by
    rw [hr i, map_div, show read (f.unit i) = read (g.unit i) from agree, div_self']
  have comp :
      (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op) ≫ o.appLE (U i) ⊤ hi = o.appTop := by
    rw [Scheme.Hom.map_appLE]
    rfl
  have eval : Units.map o.appTop.hom.toMonoidHom r = 1 := by
    apply Units.ext
    have h := congrArg Units.val h₁
    change ((X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op) ≫ o.appLE (U i) ⊤ hi) r.val = 1 at h
    rwa [comp] at h
  let := (isField_of_universallyClosed Closure π).toField
  have r₁ : r = 1 :=
    Units.map_injective o.appTop.hom.injective (eval.trans (map_one _).symm)
  have units (j : I) : f.unit j = g.unit j := by
    apply div_eq_one.mp
    exact (hr j).symm.trans (r₁ ▸ map_one _)
  cases f
  cases g
  congr 1
  exact funext units

end Rigidification


section IndependentCubeFaces

variable {S : Scheme} {T X : Over S} [GrpObj X]
variable {R : I → X.left.Opens}

/-- Trivialize the actual normalized cube on any of the three zero faces,
with independent frame indices at all vertices. -/
def Cocycle.normalizedCubeOnRefinement_face (C : Cocycle R) (a b c : T ⟶ X)
    (face : a = 1 ∨ b = 1 ∨ c = 1) :
    FrameIso (C.normalizedCubeOnRefinement a b c)
      ((C.normalizedCubeOnRefinement a b c).pow 0) := by
  let P := cubeRefinement_term C a b c
  let Pos := (((P (true,true,true)).tensor (P (true,false,false))).tensor
      (P (false,true,false))).tensor (P (false,false,true))
  let Neg := (((P (true,true,false)).tensor (P (true,false,true))).tensor
      (P (false,true,true))).tensor (P (false,false,false))
  have finish (e : FrameIso Pos Neg) : FrameIso (Pos.tensor Neg.dual) ((Pos.tensor Neg.dual).pow 0) := by
    have cancels : Neg.tensor Neg.dual = (Pos.tensor Neg.dual).pow 0 := by
      unfold Cocycle.tensor Cocycle.dual Cocycle.pow
      congr 1
      funext i j
      exact (mul_inv_cancel _).trans (pow_zero _).symm
    exact (e.tensor (FrameIso.ofEq rfl)).comp (FrameIso.ofEq cancels)
  refine Classical.choice ?_
  rcases face with ha | hb | hc
  · let e := cubeRefinement_compareVertices C a b c
    let i₁ := e (true,true,true) (false,true,true) (by simp [cubeVertex,ha])
    let i₂ := e (true,false,false) (false,false,false) (by simp [cubeVertex,ha])
    let i₃ := e (false,true,false) (true,true,false) (by simp [cubeVertex,ha])
    let i₄ := e (false,false,true) (true,false,true) (by simp [cubeVertex,ha])
    refine ⟨finish ((((i₁.tensor i₂).tensor i₃).tensor i₄).comp (FrameIso.ofEq ?_))⟩
    apply cubeCocycle_ext
    intro i j
    simp only [Neg, Cocycle.tensor]
    ac_rfl
  · let e := cubeRefinement_compareVertices C a b c
    let i₁ := e (true,true,true) (true,false,true) (by simp [cubeVertex,hb])
    let i₂ := e (true,false,false) (true,true,false) (by simp [cubeVertex,hb])
    let i₃ := e (false,true,false) (false,false,false) (by simp [cubeVertex,hb])
    let i₄ := e (false,false,true) (false,true,true) (by simp [cubeVertex,hb])
    refine ⟨finish ((((i₁.tensor i₂).tensor i₃).tensor i₄).comp (FrameIso.ofEq ?_))⟩
    apply cubeCocycle_ext
    intro i j
    simp only [Neg, Cocycle.tensor]
    ac_rfl
  · let e := cubeRefinement_compareVertices C a b c
    let i₁ := e (true,true,true) (true,true,false) (by simp [cubeVertex,hc])
    let i₂ := e (true,false,false) (true,false,true) (by simp [cubeVertex,hc])
    let i₃ := e (false,true,false) (false,true,true) (by simp [cubeVertex,hc])
    let i₄ := e (false,false,true) (false,false,false) (by simp [cubeVertex,hc])
    exact ⟨finish (((i₁.tensor i₂).tensor i₃).tensor i₄)⟩

end IndependentCubeFaces


section DeckRefinement

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (R : I → A.left.Opens)

include d in
private theorem closed_power_fibre_translate (n : ℕ) (a : Points A) (z : baseExt A)
    (h : affineMap A (p^n) 0 z = affineMap A (p^n) 0 (evaluate A a)) :
    ∃ u : Points A, p^n • u = 0 ∧ z = evaluate A (a+u) := by
  have : IsProper (projection A) := projection_proper A
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  let F := affineMap A (p^n) 0
  let S := (fun u => evaluate A (a+u)) '' {u : Points A | p^n • u = 0}
  have fin : S.Finite := (torsion_levels A d n).image _
  have cl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact fin.isClosed_biUnion fun x hx => by
      obtain ⟨u, _, rfl⟩ := hx
      exact closed_eval A _
  suffices hz : z ∈ S by
    obtain ⟨u, hu, he⟩ := hz
    exact ⟨u,hu,he.symm⟩
  by_contra miss
  have closed : IsClosed (F ⁻¹' {evaluate A (p^n • a)}) := (closed_eval A _).preimage F.continuous
  have h' : F z = evaluate A (p^n • a) := h.trans (by simp only [affine_on_point, add_zero])
  obtain ⟨v, ⟨hv,notin⟩, cv⟩ := nonempty_inter_closedPoints
    (Z := F ⁻¹' {evaluate A (p^n • a)} ∩ Sᶜ) ⟨z,h',miss⟩
    (closed.isLocallyClosed.inter cl.isOpen_compl.isLocallyClosed)
  obtain ⟨x,rfl⟩ := realize_closed A v cv
  change F (evaluate A x) = evaluate A (p^n • a) at hv
  rw [show F (evaluate A x) = evaluate A (p^n • x) by simp only [F, affine_on_point, add_zero]] at hv
  exact notin ⟨x-a, show p^n • (x-a) = 0 by rw [smul_sub, eval_inj A hv, sub_self], by simp⟩

include d in
private theorem deck_closedMap : IsClosedMap (affineMap A (p^1) 0) := by
  have : IsFinite (affineMap A (p^1) 0) := multiplication_finite A d 1
  exact (affineMap A (p^1) 0).isClosedMap

/-- The downstairs chart uses separate labels for the downstairs frame
and the frame on its full multiplication preimage. -/
def deckRefinementChart (ij : I × I) : (baseExt A).Opens := by
  letI := windowFintype d 1
  exact invariantCore (deckWindow A (p^1))
    (rationalWindowChart d R 1 ij.1 ⊓
      fibreContainedOpen (affineMap A (p^1) 0) (deck_closedMap d)
        (rationalWindowChart d R 1 ij.2))

private theorem deckRefinementChart_le (ij : I × I) :
    deckRefinementChart d R ij ≤ rationalWindowChart d R 1 ij.1 := by
  let := windowFintype d 1
  exact (invariantCore_le _ _).trans inf_le_left

private theorem deckRefinementChart_stable (x : deckWindow A (p^1)) (ij : I × I) :
    deckRefinementChart d R ij ≤ (translateG A x) ⁻¹ᵁ deckRefinementChart d R ij := by
  let := windowFintype d 1
  exact invariantCore_stable _ _ x

private theorem deckRefinementChart_up (ij : I × I) :
    multiplicationChart (p^1) (deckRefinementChart d R ij) ≤ rationalWindowChart d R 1 ij.2 := by
  let := windowFintype d 1
  let F := affineMap A (p^1) 0
  let G := fibreContainedOpen F (deck_closedMap d)
    (rationalWindowChart d R 1 ij.2)
  have h : deckRefinementChart d R ij ≤ G := (invariantCore_le _ _).trans inf_le_right
  exact (F.preimage_mono h).trans (preimage_fibreContainedOpen_le F _ _)

/-- Level one and level two windows supply the two frame indices for every
downstairs point after shrinking by the closed image of the complement. -/
theorem deckRefinementChart_cover
    (low : ⊤ ≤ iSup (rationalWindowChart d R 1))
    (high : ⊤ ≤ iSup (rationalWindowChart d R 2)) :
    ⊤ ≤ iSup (deckRefinementChart d R) := by
  have : IsProper (projection A) := projection_proper A
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  let F := affineMap A (p^1) 0
  have closedCover (z : baseExt A) (hz : IsClosed {z}) :
      z ∈ iSup (deckRefinementChart d R) := by
    obtain ⟨a, rfl⟩ := realize_closed A z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (low (show evaluate A a ∈ (⊤ : (baseExt A).Opens) from trivial))
    let b := d.divide a
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (high (show evaluate A b ∈ (⊤ : (baseExt A).Opens) from trivial))
    refine Opens.mem_iSup.mpr ⟨(i,j), ?_⟩
    let := windowFintype d 1
    apply (mem_invariantCore _ _ _).mpr
    intro t
    have ht := rationalWindowChart_stable d R 1 t i hi
    refine ⟨ht, (mem_fibreContainedOpen F _ _ _).mpr ?_⟩
    intro w hw
    let u := d.divide (t : Points A)
    have go : F (evaluate A (b+u)) = translateG A t (evaluate A a) := by
      simp only [F, pow_one, translateG, affine_on_point, add_zero, one_smul, smul_add, b, u, d.right]
    obtain ⟨v, hv, rfl⟩ := closed_power_fibre_translate d 1 (b+u) w (hw.trans go.symm)
    have killU : (p^1)^4 • (p • u) = 0 := by
      dsimp [u]
      rw [d.right]
      exact t.property
    have killV : p • v = 0 := by simpa only [pow_one] using hv
    have kills : (p^2)^4 • (u+v) = 0 := by
      have hu : (p^5) • u = 0 := by simpa only [pow_one, pow_succ p 4, mul_smul] using killU
      have hv' : (p^5) • v = 0 := by rw [pow_succ, mul_smul, killV, smul_zero]
      have hsum : (p^5) • (u+v) = 0 := by rw [smul_add, hu, hv', add_zero]
      exact smul_zero_of_dvd (by
        rw [← pow_mul]
        exact pow_dvd_pow _ (show 5 ≤ 2*4 by decide)) hsum
    let w' : deckWindow A (p^2) := ⟨u+v,kills⟩
    have v' := rationalWindowChart_stable d R 2 w' j hj
    apply rationalWindowChart_succ_le d R 1 j
    change translateG A w' (evaluate A b) ∈ rationalWindowChart d R 2 j at v'
    rw [translateG, affine_on_point, one_smul, ← add_assoc] at v'
    exact v'
  intro z _
  by_contra h
  have ex : ((iSup (deckRefinementChart d R) : (baseExt A).Opens)ᶜ : Set (baseExt A)).Nonempty :=
    ⟨z, h⟩
  obtain ⟨x, hx, closed⟩ := nonempty_inter_closedPoints ex
    (iSup (deckRefinementChart d R) : (baseExt A).Opens).isOpen.isClosed_compl.isLocallyClosed
  exact hx (closedCover x closed)

end DeckRefinement


section DifferenceRefinement

private theorem Cocycle.pull_pull_eq {X : Scheme} {J : Type}
    {O V W Q : J → X.Opens} (B : Cocycle O)
    {f g f' g' : X ⟶ X} (e : f ≫ g = f' ≫ g')
    (hf : ∀ i, Q i ≤ f ⁻¹ᵁ V i) (hg : ∀ i, V i ≤ g ⁻¹ᵁ O i)
    (hf' : ∀ i, Q i ≤ f' ⁻¹ᵁ W i) (hg' : ∀ i, W i ≤ g' ⁻¹ᵁ O i) :
    (B.pull g hg).pull f hf = (B.pull g' hg').pull f' hf' := by
  unfold Cocycle.pull
  congr 1
  funext i j
  exact pullUnit_comp_eq e _ _ _ _ _

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem Cocycle.difference_refine {J : Type}
    {K : AddSubgroup (Points A)} {O Q : J → (baseExt A).Opens} (B : Cocycle O)
    (s : ∀ (x : K) i, O i ≤ (translateG A x) ⁻¹ᵁ O i)
    (t : ∀ (x : K) i, Q i ≤ (translateG A x) ⁻¹ᵁ Q i) (r : ∀ i, Q i ≤ O i) (x : K) :
    (B.translationDifference s x).pull (𝟙 _) r =
      (B.pull (𝟙 _) r).translationDifference t x := by
  unfold Cocycle.translationDifference Cocycle.tensor Cocycle.dual Cocycle.pull
  congr 1
  funext i j
  rw [map_mul, map_inv]
  congr 1
  exact pullUnit_comp_eq ((Category.id_comp (translateG A x)).trans (Category.comp_id _).symm) _ _ _ _ _

private def Cocycle.differenceInvariant_refine {J : Type}
    {K : AddSubgroup (Points A)} {O Q : J → (baseExt A).Opens} (B : Cocycle O)
    (s : ∀ (x : K) i, O i ≤ (translateG A x) ⁻¹ᵁ O i)
    (t : ∀ (x : K) i, Q i ≤ (translateG A x) ⁻¹ᵁ Q i) (r : ∀ i, Q i ≤ O i) (x y : K)
    (e : FrameIso ((B.translationDifference s x).pull (translateG A y) (s y))
      (B.translationDifference s x)) :
    FrameIso (((B.pull (𝟙 _) r).translationDifference t x).pull (translateG A y) (t y))
      ((B.pull (𝟙 _) r).translationDifference t x) := by
  let D := B.translationDifference s x
  let h := B.difference_refine s t r x
  let F := translateG A (y : Points A)
  have e' : (D.pull (𝟙 _) r).pull F (t y) = (D.pull F (s y)).pull (𝟙 _) r :=
    D.pull_pull_eq ((Category.comp_id F).trans (Category.id_comp F).symm) (t y) r r (s y)
  let start := (FrameIso.ofEq h.symm).pull F (t y)
  exact ((start.comp (FrameIso.ofEq e')).comp (e.pull (𝟙 _) r)).comp (FrameIso.ofEq h)

end DifferenceRefinement


section RefinedRadical

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable {R : I → A.left.Opens} (C : Cocycle R)

private theorem deckRefinement_stableUp (x : deckWindow A (p^1)) (i : I × I) :
    multiplicationChart (p^1) (deckRefinementChart d R i) ≤
      (translateG A x) ⁻¹ᵁ multiplicationChart (p^1) (deckRefinementChart d R i) :=
  multiplicationChart_stable (s := deckRefinementChart_stable d R) (p^1) x i

private def deckRefinement_downstairs : Cocycle (deckRefinementChart d R) :=
  ((rationalWindowBundle d R C 1).reindex Prod.fst).pull (𝟙 _) (deckRefinementChart_le d R)

private abbrev deckRefinement_insideAdjacent (i : I × I) :
    multiplicationChart (p^1) (deckRefinementChart d R i) ≤ adjacentWindowChart d R 0 i.swap :=
  le_inf (deckRefinementChart_up d R i) (by
    change multiplicationChart (p^1) (deckRefinementChart d R i) ≤
      multiplicationChart p (rationalWindowChart d R 1 i.1)
    simpa only [multiplicationChart, pow_one] using
      ((affineMap A p 0).preimage_mono (deckRefinementChart_le d R i)))

private def deckRefinement_upstairs : Cocycle (multiplicationChart (p^1) ∘ deckRefinementChart d R) :=
  ((adjacentWindowUpper d C 0).reindex Prod.swap).pull (𝟙 _) (deckRefinement_insideAdjacent (R := R) d)

private def deckRefinement_pullDifference (x : deckWindow A (p^1))
    (e : FrameIso
      (((adjacentWindowLower d C 0).translationDifference (adjacentWindowLower_stable (R := R) d 0) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := R) d 0))
      (((adjacentWindowUpper d C 0).translationDifference (adjacentWindowChart_stable d R 0) x).pow p)) :
    FrameIso
      (((deckRefinement_downstairs d C).translationDifference (deckRefinementChart_stable d R) x).pull
        (affineMap A (p^1) 0) (fun _ => le_rfl))
      (((deckRefinement_upstairs d C).translationDifference (deckRefinement_stableUp (R := R) d) x).pow (p^1)) := by
  let F := affineMap A (p^1) 0
  let B := (rationalWindowBundle d R C 1).reindex (Prod.fst : I × I → I)
  let P := (adjacentWindowUpper d C 0).reindex Prod.swap
  let s (x : deckWindow A (p^1)) (i : I × I) := rationalWindowChart_stable d R 1 x i.1
  let t (x : deckWindow A (p^1)) (i : I × I) := adjacentWindowChart_stable d R 0 x i.swap
  let r := deckRefinementChart_le d R
  let h : ∀ i, F ⁻¹ᵁ deckRefinementChart d R i ≤ (𝟙 (baseExt A)) ⁻¹ᵁ
      (adjacentWindowChart d R 0 ∘ Prod.swap) i := deckRefinement_insideAdjacent (R := R) d
  let e' := (e.reindex Prod.swap).pull (𝟙 _) h
  have lower : (((deckRefinement_downstairs d C).translationDifference (deckRefinementChart_stable d R) x).pull
        F (fun _ => le_rfl)) =
      ((B.translationDifference s x).pull (affineMap A p 0) (fun i => adjacentWindow_preimage (R := R) d 0 i.swap)).pull (𝟙 _) h := by
    rw [show (deckRefinement_downstairs d C).translationDifference (deckRefinementChart_stable d R) x =
        (B.translationDifference s x).pull (𝟙 _) r from
      (B.difference_refine s (deckRefinementChart_stable d R) r x).symm]
    exact (B.translationDifference s x).pull_pull_eq (show F ≫ 𝟙 _ = 𝟙 _ ≫ affineMap A p 0 by simp [F, pow_one]) 
      (fun _ => le_rfl) r h (fun i => adjacentWindow_preimage (R := R) d 0 i.swap)
  have upper : ((P.translationDifference t x).pow p).pull (𝟙 _) h =
      ((deckRefinement_upstairs d C).translationDifference (deckRefinement_stableUp (R := R) d) x).pow (p^1) := by
    exact (pull_pow_for_refine (P.translationDifference t x) (𝟙 _) h p).trans
      ((congrArg (fun D : Cocycle (multiplicationChart (p^1) ∘ deckRefinementChart d R) => D.pow p)
        (P.difference_refine t (deckRefinement_stableUp (R := R) d) h x)).trans
        (congrArg (fun m => ((deckRefinement_upstairs d C).translationDifference
          (deckRefinement_stableUp (R := R) d) x).pow m) (pow_one p).symm))
  exact ((FrameIso.ofEq lower).comp e').comp (FrameIso.ofEq upper)


theorem rationalWindow_radical
    (covers : ∀ n, ⊤ ≤ iSup (rationalWindowChart d R n))
    (invariant : ∀ x y : deckWindow A (p^1), FrameIso
      (((rationalWindowBundle d R C 1).translationDifference (rationalWindowChart_stable d R 1) x).pull
        (translateG A y) (rationalWindowChart_stable d R 1 y))
      ((rationalWindowBundle d R C 1).translationDifference (rationalWindowChart_stable d R 1) x))
    (comparison : ∀ x : deckWindow A (p^1), FrameIso
      (((adjacentWindowLower d C 0).translationDifference (adjacentWindowLower_stable (R := R) d 0) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := R) d 0))
      (((adjacentWindowUpper d C 0).translationDifference (adjacentWindowChart_stable d R 0) x).pow p))
    (coprime : p.Coprime (Nat.card (C.translationStabilizer (rationalAtlas_cover_of_window d 1 (covers 1)))))
    (x : torsionPoints A (p^1))
    (radical : ∀ y, (deckWindowLevel (covers 1) (rationalWindowBundle d R C 1)).root
      (deckWindowLevelLifts (covers 1) (rationalWindowBundle d R C 1)
        (fun z hz => TranslationLift.of_invariant_difference hz (invariant z))) x y = 1) :
    x = 0 := by
  let K := deckWindow A (p^1)
  let B := rationalWindowBundle d R C 1
  let D := deckRefinement_downstairs d C
  let U := deckRefinement_upstairs d C
  let r := deckRefinementChart_le d R
  let co := deckRefinementChart_cover d R (covers 1) (covers 2)
  let lo := deckRefinementChart_stable d R
  let up := deckRefinement_stableUp (R := R) d
  let baseLo (x : K) (i : I × I) := rationalWindowChart_stable d R 1 x i.1
  let baseUp (x : K) (i : I × I) := rationalWindowChart_stable d R 1 x i.2
  let adj (x : K) (i : I × I) := adjacentWindowChart_stable d R 0 x i.swap
  let adjR (i : I × I) : adjacentWindowChart d R 0 i.swap ≤ rationalWindowChart d R 1 i.2 := inf_le_left
  let invLo (x y : K) :=
    (B.reindex Prod.fst).differenceInvariant_refine baseLo lo r x y ((invariant x y).reindex Prod.fst)
  let invUp (x y : K) := ((adjacentWindowUpper d C 0).reindex Prod.swap).differenceInvariant_refine adj up
    (deckRefinement_insideAdjacent (R := R) d) x y
    ((B.reindex Prod.snd).differenceInvariant_refine baseUp adj adjR x y ((invariant x y).reindex Prod.snd))
  let h (i : I × I) := (r i).trans (rationalWindowChart_le d R 1 i.1)
  have eqD : D = (C.reindex Prod.fst).pullAcross (forgetBase A) h :=
    rationalPull_refine (C.reindex Prod.fst) (fun i => rationalWindowChart_le d R 1 i.1) r
  let coR := rationalAtlas_cover_of_window d 1 (covers 1)
  have kd (u : torsionPoints A (p^1)) :
      let E := D.translationDifference lo (intoDeckWindow u (dvd_window _))
      Nonempty (FrameIso (E.pow 0) E) →
        Nat.card (C.translationStabilizer coR) • u.val = 0 := by
    intro E hE
    apply polarization_kernel_card_kills (C.translationStabilizer coR)
    apply C.mem_translationStabilizer_of_trivializedDifference coR co Prod.fst h
      (stable := lo) (intoDeckWindow u (dvd_window _))
    exact eqD ▸ hE
  apply deckWindowLevel_radical_of_degreeZeroFrames D U invLo invUp
    (fun z => deckRefinement_pullDifference d C z (comparison z))
    d co coprime kd x
  intro y
  let low (z : K) (hz : (p^1) • z = 0) := TranslationLift.of_invariant_difference hz (invariant z)
  let low' (z : K) (hz : (p^1) • z = 0) : TranslationLift (D.pow (p^1)) z lo :=
    TranslationLift.of_invariant_difference hz (invLo z)
  let xx := intoDeckWindow x (dvd_window (p^1))
  let yy := intoDeckWindow y (dvd_window (p^1))
  let f := low xx (Subtype.ext x.property)
  let g := low yy (Subtype.ext y.property)
  let f' := low' xx (Subtype.ext x.property)
  let g' := low' yy (Subtype.ext y.property)
  let iso : FrameIso (((B.pow (p^1)).reindex Prod.fst).pull (𝟙 _) r) (D.pow (p^1)) :=
    FrameIso.ofEq (pull_pow_for_refine (B.reindex Prod.fst) (𝟙 _) r (p^1))
  let ff := (TranslationLift.refine r (stable' := lo) (f.reindex Prod.fst)).changeFrames iso
  let gg := (TranslationLift.refine r (stable' := lo) (g.reindex Prod.fst)).changeFrames iso
  have co' : ⊤ ≤ iSup (rationalWindowChart d R 1 ∘ Prod.fst : I × I → _) :=
    co.trans (iSup_mono r)
  have eq : commutatorScalar co f' g' = commutatorScalar (covers 1) f g :=
    (commutatorScalar_lift_independent co f' ff g' gg).trans
      ((commutatorScalar_changeFrames co iso _ _).trans
        ((commutatorScalar_refine co' co r _ _).trans
          (commutatorScalar_reindex Prod.fst (covers 1) co' f g)))
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  have orig := congrArg Subtype.val (radical y)
  change read ((deckWindowLevel (covers 1) B).scalar (deckWindowLevelLifts (covers 1) B low) x y) = 1 at orig
  rw [deckWindowLevel_scalar] at orig
  apply Subtype.ext
  change read ((deckWindowLevel co D).scalar (deckWindowLevelLifts co D low') x y) = 1
  rw [deckWindowLevel_scalar]
  exact (congrArg read eq).trans orig

end RefinedRadical

section RationalFrobenius
variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
variable {R : I → A.left.Opens} (C : Cocycle R)
variable (covers : ∀ n, ⊤ ≤ iSup (rationalWindowChart d R n))
variable (invariant : ∀ n (x y : deckWindow A (p^n)), FrameIso
  (((rationalWindowBundle d R C n).translationDifference (rationalWindowChart_stable d R n) x).pull
    (translateG A y) (rationalWindowChart_stable d R n y))
  ((rationalWindowBundle d R C n).translationDifference (rationalWindowChart_stable d R n) x))
/-- The one-bundle caller has a fixed first level and its own lifts, primitive
roots and Galois law. Its radical uses the multiplication cover of that level. -/
def _root_.Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfDegreeZeroFrames
    (coprime : p.Coprime (Nat.card (C.translationStabilizer (rationalAtlas_cover_of_window d 1 (covers 1)))))
    (adjacentDifference : ∀ n (x : deckWindow A (p^(n+1))), FrameIso
      (((adjacentWindowLower d C n).translationDifference (adjacentWindowLower_stable (R := R) d n) x).pull
        (affineMap A p 0) (adjacentWindow_preimage (R := R) d n))
      (((adjacentWindowUpper d C n).translationDifference (adjacentWindowChart_stable d R n) x).pow p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v : Away F p bad) :=
  d.frobeniusDeckOfTranslationCommutators (rationalWindowLevel d C covers)
    (rationalWindowLevelLift d C covers invariant) (primitiveRootTower p)
    (fun n => rationalWindow_division d C n covers invariant
      (fun x => adjacentWindow_powerComparison d C n (invariant (n+1)) x (adjacentDifference n x)))
    (rationalWindow_radical d C covers (invariant 1) (adjacentDifference 0) coprime)
    (fun n => rationalWindow_root_galois d R C n (covers n)
      (fun x hx => TranslationLift.of_invariant_difference hx (invariant n x))) bad v

end RationalFrobenius

end LineBundleFrames
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

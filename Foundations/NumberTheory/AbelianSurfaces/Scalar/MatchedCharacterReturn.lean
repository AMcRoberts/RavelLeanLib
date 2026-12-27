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
local notation "Y" => principalOrbit A d
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (l k : ℕ) (le : M ≤ l)


theorem traceBackwardDomain_val (n j k : ℕ) (x : stableTraceDomain A d (n+j) k) :
    (traceBackwardDomain A d n j k x).val = backRead A d n j x.val := rfl

/-- On actual quotient points the two geometric composites are
multiplication by the gap's prime power. -/
theorem traceBackward_forward (n j : ℕ) (x : (V) n) :
    backRead A d n j (traceForwardRead A d n j x) = p^j • x := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) n) x
  change (Q) n v = x at e
  rw [← e, traceForwardRead, matchedForward_read, ptStepK_mk, back_read, map_nsmul]

theorem traceForward_backward (n j : ℕ) (x : (V) (n+j)) :
    traceForwardRead A d n j (backRead A d n j x) = p^j • x := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) (n+j)) x
  change (Q) (n+j) v = x at e
  rw [← e, back_read, traceForwardRead, matchedForward_read, ptStepK_mk, map_nsmul]

theorem traceBackwardDomain_residue (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n j : ℕ) (x : stableTraceDomain A d (n+j) k) :
    traceDomainResidue A d hm l k le W ann n (traceBackwardDomain A d n j k x) =
      p^j • traceDomainResidue A d hm l k le W ann (n+j) x := by
  change traceStableResidue A d hm l k le W ann
    (traceDomainProjection A d n k (traceBackwardDomain A d n j k x)) =
      p^j • traceStableResidue A d hm l k le W ann (traceDomainProjection A d (n+j) k x)
  rw [traceDomainProjection_backward, map_nsmul]

/-- Backward pullback on the stable character raises it to the actual
gap's prime power. No branch counting enters this formula. -/
theorem traceBackwardDomain_character (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (x : stableTraceDomain A d (n+j) k) :
    traceDomainCharacter A d hm l k le W ann embed n (traceBackwardDomain A d n j k x) =
      traceDomainCharacter A d hm l k le W ann embed (n+j) x ^ (p^j) := by
  unfold traceDomainCharacter
  change matchedPhase k embed (traceDomainResidue A d hm l k le W ann n
      (traceBackwardDomain A d n j k x)) =
    (matchedPhase k embed (traceDomainResidue A d hm l k le W ann (n+j) x)) ^ (p^j)
  rw [traceBackwardDomain_residue]
  unfold matchedPhase
  rw [map_nsmul, traceComplexValue_nsmul]

/-- The two orders of forward transfer and backward pullback across a
square give the same power of the character, on the same fixed domain. -/
theorem traceForward_return_power (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n a b : ℕ)
    (z : stableTraceDomain A d (n+a+b) k) :
    letI := traceForwardDomain_fibre_finite A d (n+a) b k z
    traceFibreAverage (traceForwardDomain A d (n+a) b k) z
      (fun x => traceDomainCharacter A d hm l k le W ann embed n
        (traceBackwardDomain A d n a k x)) =
      traceDomainCharacter A d hm l k le W ann embed (n+a+b) z ^ (p^a) := by
  let := traceForwardDomain_fibre_finite A d (n+a) b k z
  apply traceFibreAverage_constant
  · exact traceForwardDomain_onto A d (n+a) b k z
  · intro x e
    rw [traceBackwardDomain_character A d hm l k le W ann embed n a]
    apply congrArg (fun v : ℂ => v ^ (p^a))
    unfold traceDomainCharacter
    change matchedPhase k embed _ = matchedPhase k embed _
    rw [← e, traceDomainResidue_forward]

/-- Backward restriction across two gaps composes with the sum of the
gaps. This makes the exponent change exact under iteration. -/
theorem traceBackwardDomain_two_gaps (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n a b : ℕ)
    (x : stableTraceDomain A d (n+a+b) k) :
    traceDomainCharacter A d hm l k le W ann embed n
      (traceBackwardDomain A d n a k (traceBackwardDomain A d (n+a) b k x)) =
      traceDomainCharacter A d hm l k le W ann embed (n+a+b) x ^ (p^(a+b)) := by
  rw [traceBackwardDomain_character, traceBackwardDomain_character, ← pow_mul, ← pow_add]
  simp only [Nat.add_comm a b]

/-- The fixed trace still takes value one on the same tensor after it is
projected into the extended domain, at arbitrary quotient depth. -/
theorem traceDomainResidue_torsion (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n : ℕ) (x : T k) :
    traceDomainResidue A d hm l k le W ann n (traceTorsionDomain A d n k x) =
      traceOnTorsion A d W k x := by
  have proj (m : ℕ) :
      (traceDomainProjection A d m k (traceTorsionDomain A d m k x)).val = stableRead A d x.val := by
    change stableProjection A d m (traceTorsionDomain A d m k x).val = _
    rw [traceTorsionDomain_val]
    rfl
  have e : traceDomainProjection A d n k (traceTorsionDomain A d n k x) =
      traceDomainProjection A d (l+k) k (traceTorsionDomain A d (l+k) k x) :=
    Subtype.ext ((proj n).trans (proj (l+k)).symm)
  unfold traceDomainResidue
  change traceStableResidue A d hm l k le W ann
    (traceDomainProjection A d n k (traceTorsionDomain A d n k x)) = _
  rw [e]
  exact matchedCutTrace_torsion A d hm l k le W ann x

theorem traceDomainResidue_tensor (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n : ℕ) (X : Four O) :
    traceDomainResidue A d hm l k le W ann n (traceTorsionDomain A d n k (traceTuple A d k X)) =
      PadicInt.toZModPow k (W * X).trace := by
  rw [traceDomainResidue_torsion, ← traceOnTorsion_eq_loss A d W ann l k]
  exact traceOnLoss_apply_matrix A d W ann l k X

/-- The exact conductor of the p^j-th power at fixed precision, tested on
the same trace-one tensor. -/
theorem traceDomain_power_order (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n j r : ℕ) (X : Four O) (hit : (W * X).trace = 1) :
    (∀ x : stableTraceDomain A d n k,
      (p^j * r) • traceDomainResidue A d hm l k le W ann n x = 0) ↔ p^(k-j) ∣ r := by
  have atOne : traceDomainResidue A d hm l k le W ann n
      (traceTorsionDomain A d n k (traceTuple A d k X)) = 1 := by
    rw [traceDomainResidue_tensor, hit, map_one]
  have e : (∀ x : stableTraceDomain A d n k,
        (p^j * r) • traceDomainResidue A d hm l k le W ann n x = 0) ↔ p^k ∣ p^j * r := by
    constructor
    · intro h
      have z := h (traceTorsionDomain A d n k (traceTuple A d k X))
      rw [atOne, nsmul_one] at z
      exact (ZMod.natCast_eq_zero_iff _ _).mp z
    · intro h x
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul]
  rw [e]
  by_cases h : j ≤ k
  · rw [show p^k = p^j * p^(k-j) by rw [← pow_add, Nat.add_sub_of_le h]]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos j), mul_dvd_mul_left _⟩
  · have hj : k ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le hj, pow_zero]
    exact ⟨fun _ => one_dvd _,fun _ => (pow_dvd_pow p hj).trans (dvd_mul_right _ _)⟩

section FiniteBackwardTransfer

/-- A nontrivial character sums to zero on any finite fibre admitting a
translation in the kernel with nontrivial phase. The fibre may be empty. -/
theorem traceFibreAverage_vanish_of_shift {S U : Type} [AddCommGroup S]
    (f : S → U) (z : U) [Finite {x // f x = z}]
    (g : S → ℂ) (u : S) (perm : ∀ x, f (x+u) = f x)
    (mul : ∀ x, g (x+u) = g u * g x) (detect : g u ≠ 1) :
    traceFibreAverage f z g = 0 := by
  unfold traceFibreAverage
  let := Fintype.ofFinite {x // f x = z}
  let e : {x // f x = z} ≃ {x // f x = z} :=
    { toFun := fun x => ⟨x.val+u,(perm x.val).trans x.property⟩
      invFun := fun x => ⟨x.val-u, by
        have h := perm (x.val-u)
        rw [sub_add_cancel] at h
        exact h.symm.trans x.property⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  have h : g u * (∑ x : {x // f x = z}, g x.val) = ∑ x : {x // f x = z}, g x.val := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ x, g ((e x).val) := Finset.sum_congr rfl (fun x _ => (mul x.val).symm)
      _ = _ := Equiv.sum_comp e (fun x => g x.val)
  have zsum : ∑ x : {x // f x = z}, g x.val = 0 := by
    have eq := (sub_mul (g u) 1 (∑ x : {x // f x = z}, g x.val))
    rw [h, one_mul, sub_self, mul_eq_zero] at eq
    exact eq.resolve_left (sub_ne_zero.mpr detect)
  rw [zsum, zero_div]


set_option maxHeartbeats 400000 in
/-- Scalarity supplies an actual kernel translation with nontrivial phase.
Every finite fibre of any geometric backward homomorphism has zero
normalized character transfer, even on the enlarged stable domain. -/
theorem traceGeometricBackward_average_zero (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (sc : scalarEndomorphisms A)
    (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ) (hj : 0 < j) (hk : 0 < k)
    (X : Four O) (hit : (W * X).trace = 1)
    (f : (Y) (n+j) ⟶ (Y) n) [IsMonHom f] (z : (V) n)
    [Finite {x : stableTraceDomain A d (n+j) k // quotientReading A d f x.val = z}] :
    traceFibreAverage (fun x : stableTraceDomain A d (n+j) k => quotientReading A d f x.val)
      z (traceDomainCharacter A d hm l k le W ann embed (n+j)) = 0 := by
  let t := traceTuple A d k X
  let w := p^(k-1) • t
  let u := traceTorsionDomain A d (n+j) k w
  have kill : p^j • w.val = 0 := by
    change p^j • (p^(k-1) • t.val) = 0
    rw [← mul_smul, ← pow_add]
    have h : k ≤ j+(k-1) := by omega
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      ((addOrderOf_dvd_of_nsmul_eq_zero (show p^k • t.val = 0 from t.property)).trans
        (pow_dvd_pow p h))
  have zero : quotientReading A d f u.val = 0 :=
    return_annihilates A d sc n j f w.val kill
  have residue : traceDomainResidue A d hm l k le W ann (n+j) u = (p^(k-1) : ℕ) := by
    dsimp only [u,w,t]
    rw [map_nsmul, map_nsmul, traceDomainResidue_tensor, hit, map_one, nsmul_one]
  apply traceFibreAverage_vanish_of_shift _ z _ u
  · intro x
    change quotientReading A d f (x.val+u.val) = quotientReading A d f x.val
    rw [map_add, zero, add_zero]
  · intro x
    let read := traceDomainResidue A d hm l k le W ann (n+j)
    let phase := matchedPhase (p := p) k embed
    change phase (read (x+u)) = phase (read u) * phase (read x)
    calc
      phase (read (x+u)) = phase (read x + read u) := congrArg phase (map_add read _ _)
      _ = phase (read x) * phase (read u) := matchedPhase_mul (p := p) embed k _ _
      _ = _ := mul_comm _ _
  · intro e
    change matchedPhase k embed (traceDomainResidue A d hm l k le W ann (n+j) u) = 1 at e
    rw [residue] at e
    have h := (traceComplexValue_eq_one embed _).mp e
    let L := finiteRootLog ((primitiveRootTower p).primitive k)
    have zz : ((p^(k-1) : ℕ) : ZMod (p^k)) = 0 := L.symm.injective (h.trans (map_zero _).symm)
    have dv := (ZMod.natCast_eq_zero_iff (p^(k-1)) (p^k)).mp zz
    have lt : p^(k-1) < p^k := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    exact (not_le_of_gt lt) (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) dv)

end FiniteBackwardTransfer

theorem backRead_traceDomain_fibre_finite (n j k : ℕ) (z : (V) n) :
    Finite {x : stableTraceDomain A d (n+j) k // backRead A d n j x.val = z} := by
  let S := {x : stableTraceDomain A d (n+j) k // backRead A d n j x.val = z}
  have fin : Finite (backRead A d n j).ker := by
    rw [exact_loss]
    exact lost_finite A d n j
  by_cases h : Nonempty S
  · let b := Classical.choice h
    let f (x : S) : (backRead A d n j).ker :=
      ⟨x.val.val - b.val.val,AddMonoidHom.mem_ker.mpr
        (by rw [map_sub,x.property,b.property,sub_self])⟩
    refine Finite.of_injective f ?_
    intro x y eq
    have e : x.val.val - b.val.val = y.val.val - b.val.val :=
      congrArg (fun u : (backRead A d n j).ker => u.val) eq
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp e))
  · have : IsEmpty S := not_nonempty_iff.mp h
    infer_instance

/-- For the canonical geometric return there is no additional finiteness
premise. Its normalized pushforward of the primitive phase is zero. -/
theorem traceCanonicalBackward_pushforward_zero (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (sc : scalarEndomorphisms A)
    (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ) (hj : 0 < j) (hk : 0 < k)
    (X : Four O) (hit : (W * X).trace = 1) (z : (V) n) :
    letI := backRead_traceDomain_fibre_finite A d n j k z
    traceFibreAverage (fun x : stableTraceDomain A d (n+j) k => backRead A d n j x.val)
      z (traceDomainCharacter A d hm l k le W ann embed (n+j)) = 0 := by
  exact @traceGeometricBackward_average_zero p _ A _ _ _ d M hm l k le W ann sc
    embed n j hj hk X hit (backward A d n j) _ z (backRead_traceDomain_fibre_finite A d n j k z)

/-- Forward averaging followed by backward pullback gives the same power
as backward pullback followed by forward averaging in the adjacent window. -/
theorem traceForward_return_commute_character (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (z : stableTraceDomain A d (n+j+j) k) :
    letI := traceForwardDomain_fibre_finite A d (n+j) j k z
    letI := traceForwardDomain_fibre_finite A d n j k (traceBackwardDomain A d (n+j) j k z)
    traceFibreAverage (traceForwardDomain A d n j k) (traceBackwardDomain A d (n+j) j k z)
      (traceDomainCharacter A d hm l k le W ann embed n) =
    traceFibreAverage (traceForwardDomain A d (n+j) j k) z
      (fun x => traceDomainCharacter A d hm l k le W ann embed n
        (traceBackwardDomain A d n j k x)) := by
  rw [traceForward_character_average, traceBackwardDomain_character]
  exact (traceForward_return_power A d hm l k le W ann embed n j j z).symm

/-- Forward transfer followed by normalized geometric return transfer
annihilates the primitive character. This uses the actual return fibres. -/
theorem traceForward_then_return_transfer_zero (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (sc : scalarEndomorphisms A) (embed : Closure →ₐ[ℚ] ℂ)
    (n j : ℕ) (hj : 0 < j) (hk : 0 < k) (X : Four O) (hit : (W * X).trace = 1)
    (z : (V) n) :
    letI := backRead_traceDomain_fibre_finite A d n j k z
    traceFibreAverage (fun x : stableTraceDomain A d (n+j) k => backRead A d n j x.val) z
      (fun y => letI := traceForwardDomain_fibre_finite A d n j k y
        traceFibreAverage (traceForwardDomain A d n j k) y
          (traceDomainCharacter A d hm l k le W ann embed n)) = 0 := by
  have e : (fun y : stableTraceDomain A d (n+j) k =>
      letI := traceForwardDomain_fibre_finite A d n j k y
      traceFibreAverage (traceForwardDomain A d n j k) y
        (traceDomainCharacter A d hm l k le W ann embed n)) =
      traceDomainCharacter A d hm l k le W ann embed (n+j) :=
    funext (traceForward_character_average A d hm l k le W ann embed n j)
  rw [e]
  exact traceCanonicalBackward_pushforward_zero A d hm l k le W ann sc embed n j hj hk X hit z

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

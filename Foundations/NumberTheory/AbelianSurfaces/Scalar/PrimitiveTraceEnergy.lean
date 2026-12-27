/- Ravel Project, various models
The cyclic translation energy of the primitive trace on actual torsion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceReturn
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationTateForm
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlaceSystem
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotTorsion
import Foundations.LinearAlgebra.SupportGeometry
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H

/-- The root of unity corresponding to the integral trace on the actual loss. -/
def traceLossCharacter (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : lost A d m k →+ Additive (rootsOfUnity (p^k) Closure) :=
  ((finiteRootLog ((primitiveRootTower p).primitive k)).symm.toAddMonoidHom).comp
    (traceOnLoss A d W annihilates m k)

/-- Pull the same character back through the loss projection of the geometric torsion. -/
def traceTorsionCharacter (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : torsionQuad (p := p) A k →+ Additive (rootsOfUnity (p^k) Closure) :=
  (traceLossCharacter A d W annihilates m k).comp (traceTorsionToLoss A d m k)

/-- The order is exact even on the pullback. The same trace-one integral tensor
witnesses the entire root group at each depth. -/
theorem traceTorsionCharacter_surjective (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (m k : ℕ) : Function.Surjective (traceTorsionCharacter A d W annihilates m k) := by
  obtain ⟨i,hi⟩ := primitive_trace_loss_fixed_axis A d W X hit annihilates
  intro z
  let log := finiteRootLog ((primitiveRootTower p).primitive k)
  obtain ⟨a,ha⟩ := hi m k (log z)
  exact ⟨traceAxisInclusion A i k a, log.symm_apply_eq.mpr ha⟩

theorem traceTorsionCharacter_order (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (m k n : ℕ) :
    n • traceTorsionCharacter A d W annihilates m k = 0 ↔ p^k ∣ n := by
  let χ := traceTorsionCharacter A d W annihilates m k
  let log := finiteRootLog ((primitiveRootTower p).primitive k)
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := traceTorsionCharacter_surjective A d W X hit annihilates m k (log.symm 1)
    have ea : n • χ a = 0 := DFunLike.congr_fun hz a
    have ez : n • (1 : ZMod (p^k)) = 0 := by
      have h := congrArg log ea
      rw [map_nsmul, map_zero, ha, AddEquiv.apply_symm_apply] at h
      exact h
    exact (ZMod.natCast_eq_zero_iff n (p^k)).mp (by simpa only [nsmul_one] using ez)
  · intro div
    apply AddMonoidHom.ext
    intro a
    change n • χ a = 0
    apply log.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n (p^k)).mpr div, zero_mul]

/-- The `k`-torsion tuple obtained by reading any integral matrix `B : Four O` in the
arithmetic basis `d.basis`. -/
def traceMatrixDirection (k : ℕ) (B : Four O) : torsionQuad (p := p) A k :=
  ⟨matrixPoints A d.basis k B,
    funext fun j => Tate.torsion (Tate.synth d.basis (B j)) k⟩

/-- The `k`-torsion tuple at a good non-`p` place `v : Away F p bad` and power `m`, obtained
from the dual Frobenius action `integralDual d.basis (action A) (placesFrob F p bad v) ^ m`. -/
def traceNonPDirection {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v : Away F p bad) (m k : ℕ) : torsionQuad (p := p) A k :=
  traceMatrixDirection A d k ((integralDual d.basis (action A) (placesFrob F p bad v)) ^ m)

/-- The sixteen tensor directions are expressed in the arithmetic basis before
taking finite torsion readings. -/
def traceDirectionBasis (b : Module.Basis Index O (Integral A p)) :
    Module.Basis (Fin 4 × Fin 4) O (Four O) :=
  (directedContractionBasis O).map
    (contractionConjugation (contractionBasisChange A d b)).toLinearEquiv

def traceDirection (b : Module.Basis Index O (Integral A p)) (k : ℕ) (i : Fin 4 × Fin 4) :
    torsionQuad (p := p) A k :=
  traceMatrixDirection A d k (traceDirectionBasis A d b i)

/-- Any finite family `B : J → Four O` whose `O`-span contains `X` detects the primitive
trace character `traceTorsionCharacter A d W annihilates m k` in at least one direction. -/
theorem traceDirection_span_detects {J : Type*} [Fintype J]
    (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (B : J → Four O) (hspan : X ∈ Submodule.span O (Set.range B)) (m k : ℕ) (hk : 0 < k) :
    ∃ i : J, traceTorsionCharacter A d W annihilates m k
      (traceMatrixDirection A d k (B i)) ≠ 0 := by
  by_contra! hz
  let F : Four O →ₗ[O] O := (Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O W)
  let red := PadicInt.toZModPow (p := p) k
  have kills (i : J) : red (F (B i)) = 0 := by
    have h := congrArg (finiteRootLog ((primitiveRootTower p).primitive k)) (hz i)
    simp only [traceTorsionCharacter, AddMonoidHom.comp_apply, traceLossCharacter,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, map_zero] at h
    change traceOnLoss A d W annihilates m k (lossMatrix A d m k (B i)) = 0 at h
    rw [traceOnLoss_apply_matrix] at h
    exact h
  have zero : red (F X) = 0 := by
    clear hit
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact kills i
    | zero => simp
    | add y z _ _ hy hz' => simp only [map_add, hy, hz', add_zero]
    | smul c y _ hy => simp only [map_smul, smul_eq_mul, map_mul, hy, mul_zero]
  have eq : (1 : ZMod (p^k)) = 0 := by
    change red (W * X).trace = 0 at zero
    simpa only [hit, map_one] using zero
  have lt : 1 < p ^ k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  exact (not_le_of_gt lt) (Nat.le_of_dvd Nat.one_pos
    ((ZMod.natCast_eq_zero_iff 1 (p^k)).mp (by simpa only [Nat.cast_one] using eq)))

theorem traceDirection_detects (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (b : Module.Basis Index O (Integral A p)) (m k : ℕ) (hk : 0 < k) :
    ∃ i, traceTorsionCharacter A d W annihilates m k (traceDirection A d b k i) ≠ 0 :=
  traceDirection_span_detects A d W X hit annihilates (traceDirectionBasis A d b)
    (by rw [Module.Basis.span_eq]; trivial) m k hk

/-- Every good non-`p` place `v : Away F p bad` whose Frobenius power `placesFrob^m` lies in
`principalFrame` kills `traceTorsionCharacter` on `traceNonPDirection` at every depth `k`. -/
theorem traceDirection_nonP_vanish {F : Type} [Field F] [NumberField F]
    (bad : Finset (Place F)) (W : Four O)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (v : Away F p bad) (m : ℕ) (hm : placesFrob F p bad v ^ m ∈ H) (r k : ℕ) :
    traceTorsionCharacter A d W annihilates r k (traceNonPDirection A d bad v m k) = 0 := by
  let B : Four O := (integralDual d.basis (action A) (placesFrob F p bad v)) ^ m
  have hB : B ∈ (inside D).toSubmodule := by
    show integralCast p B ∈ D
    have hpow : B = integralDual d.basis (action A) (placesFrob F p bad v ^ m) :=
      (map_pow _ _ m).symm
    rw [hpow]
    exact Algebra.subset_adjoin ⟨⟨placesFrob F p bad v ^ m, hm⟩, rfl⟩
  apply (finiteRootLog ((primitiveRootTower p).primitive k)).injective
  simp only [traceTorsionCharacter, AddMonoidHom.comp_apply, traceLossCharacter,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, map_zero]
  change traceOnLoss A d W annihilates r k (lossMatrix A d r k B) = 0
  rw [traceOnLoss_apply_matrix, annihilates B hB, map_zero]

section Average

open scoped Classical

variable {G : Type} [AddCommGroup G]

/-- Evaluate an algebraic root using one fixed complex embedding of the algebraic closure. -/
def traceComplexValue {N : ℕ} (embed : Closure →ₐ[ℚ] ℂ) (x : Additive (rootsOfUnity N Closure)) : ℂ :=
  embed (x.toMul.val : Closure)

theorem traceComplexValue_add {N : ℕ} (embed : Closure →ₐ[ℚ] ℂ) (x y : Additive (rootsOfUnity N Closure)) :
    traceComplexValue embed (x+y) = traceComplexValue embed x * traceComplexValue embed y :=
  map_mul embed _ _

theorem traceComplexValue_nsmul {N : ℕ} (embed : Closure →ₐ[ℚ] ℂ) (x : Additive (rootsOfUnity N Closure))
    (n : ℕ) : traceComplexValue embed (n • x) = traceComplexValue embed x ^ n := by
  induction n with
  | zero => simp [traceComplexValue]
  | succ n ih => rw [succ_nsmul, traceComplexValue_add, ih, pow_succ]

theorem traceComplexValue_eq_one {N : ℕ} (embed : Closure →ₐ[ℚ] ℂ) (x : Additive (rootsOfUnity N Closure)) :
    traceComplexValue embed x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact embed.injective (h.trans (map_one embed).symm)
  · rintro rfl
    exact map_one embed

/-- The full (N)-term average of translations along a direction. -/
def cyclicTraceAverage (N : ℕ) (f : G → ℂ) (u x : G) : ℂ :=
  (∑ j ∈ Finset.range N, f (x + j • u)) / N

/-- On a root-valued character the average is exactly the character or zero. -/
theorem cyclicTraceAverage_character {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (χ : G →+ Additive (rootsOfUnity N Closure)) (u x : G) :
    cyclicTraceAverage N (traceComplexValue embed ∘ χ) u x =
      if χ u = 0 then traceComplexValue embed (χ x) else 0 := by
  classical
  let z := traceComplexValue embed (χ u)
  let v := traceComplexValue embed (χ x)
  have pow : z ^ N = 1 := by
    change (embed ((χ u).toMul.val : Closure)) ^ N = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, (χ u).toMul.property]
    exact map_one embed
  have series : cyclicTraceAverage N (traceComplexValue embed ∘ χ) u x =
      v * (∑ j ∈ Finset.range N, z ^ j) / N := by
    unfold cyclicTraceAverage
    congr 1
    simp only [Function.comp_apply, map_add, map_nsmul, traceComplexValue_add,
      traceComplexValue_nsmul, Finset.mul_sum, z, v]
  rw [series]
  split_ifs with hz
  · have ez : z = 1 := (traceComplexValue_eq_one embed _).mpr hz
    have nz : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [ez, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact mul_div_cancel_right₀ _ nz
  · have ez : z ≠ 1 := fun h => hz ((traceComplexValue_eq_one embed _).mp h)
    have e := geom_sum_mul z N
    rw [pow, sub_self, mul_eq_zero] at e
    rw [e.resolve_right (sub_ne_zero.mpr ez), mul_zero, zero_div]

/-- Squared modulus of the average of the `J`-indexed cyclic residuals, for any finite
nonempty direction index type `J`. This is the pointwise energy of `(I - P)` on a character. -/
def cyclicTraceEnergy {J : Type*} [Fintype J] [Nonempty J] {N : ℕ}
    (f : G → ℂ) (u : J → G) (x : G) : ℝ :=
  ‖f x - (∑ i : J, cyclicTraceAverage N f (u i) x) / (Fintype.card J : ℂ)‖ ^ 2

theorem cyclicTraceEnergy_character_card {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (χ : G →+ Additive (rootsOfUnity N Closure)) (u : J → G)
    (x : G) (detect : ∃ i : J, χ (u i) ≠ 0) :
    1 / ((Fintype.card J : ℝ) ^ 2) ≤ cyclicTraceEnergy (N := N) (traceComplexValue embed ∘ χ) u x := by
  classical
  let n : ℕ := Fintype.card J
  have hn : 0 < n := Fintype.card_pos
  let S : Finset J := Finset.univ.filter fun i => χ (u i) = 0
  have card : S.card < n := by
    obtain ⟨i, hi⟩ := detect
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun e => hi ((Finset.mem_filter.mp
        (show i ∈ S from e.symm ▸ Finset.mem_univ i)).2)⟩)
  let v := traceComplexValue embed (χ x)
  have norm : ‖v‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ hN
    change (embed ((χ x).toMul.val : Closure)) ^ N = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, (χ x).toMul.property]
    exact map_one embed
  have sums : ∑ i : J, cyclicTraceAverage N (traceComplexValue embed ∘ χ) (u i) x =
      (S.card : ℂ) * v := by
    simp only [cyclicTraceAverage_character hN embed χ, ← Finset.sum_filter, S,
      Finset.sum_const, nsmul_eq_mul, v]
  unfold cyclicTraceEnergy
  rw [sums]
  change 1 / ((n : ℝ) ^ 2) ≤ ‖v - (S.card : ℂ) * v / (n : ℂ)‖ ^ 2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e : v - (S.card : ℂ) * v / (n : ℂ) = (((1 - (S.card : ℝ) / (n : ℝ) : ℝ) : ℂ) * v) := by
    push_cast
    field_simp [hn0]
  rw [e, norm_mul, norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hle : (S.card : ℝ) ≤ (n : ℝ) - 1 := by
    have : S.card + 1 ≤ n := card
    exact_mod_cast (by omega : (S.card : ℤ) ≤ (n : ℤ) - 1)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow : (1 : ℝ) / n ≤ 1 - (S.card : ℝ) / n := by
    rw [div_le_iff₀ hnr]
    have hmul : (1 - (S.card : ℝ) / n) * n = n - S.card := by field_simp [hnr.ne']
    linarith
  rw [abs_of_nonneg (le_trans (by positivity) hlow)]
  have hsq : (1 / (n : ℝ)) ^ 2 ≤ (1 - (S.card : ℝ) / n) ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) < 1 / n by positivity]) hlow
  simpa [one_div, inv_pow] using hsq

theorem cyclicTraceEnergy_character {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (χ : G →+ Additive (rootsOfUnity N Closure)) (u : Fin 4 × Fin 4 → G)
    (x : G) (detect : ∃ i, χ (u i) ≠ 0) :
    1 / 256 ≤ cyclicTraceEnergy (N := N) (traceComplexValue embed ∘ χ) u x := by
  have h := cyclicTraceEnergy_character_card hN embed χ u x detect
  norm_num [Fintype.card_prod, Fintype.card_fin] at h
  exact h

/-- If every direction in `u` lies in `χ.ker` (in particular, along any family of non-`p`
Frobenius powers in `principalFrame`), then `cyclicTraceEnergy` vanishes identically for all `x`. -/
theorem cyclicTraceEnergy_ker_zero {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (χ : G →+ Additive (rootsOfUnity N Closure)) (u : J → G)
    (hkill : ∀ i : J, χ (u i) = 0) (x : G) :
    cyclicTraceEnergy (N := N) (traceComplexValue embed ∘ χ) u x = 0 := by
  have hn : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold cyclicTraceEnergy
  simp only [cyclicTraceAverage_character hN embed χ, hkill, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn, Function.comp_apply, sub_self,
    norm_zero, zero_pow (by decide : 2 ≠ 0)]

end Average

/-- Along ANY finite family of good non-`p` places `v : J → Away F p bad` and powers `m` landing
in `principalFrame`, `cyclicTraceEnergy` of every annihilating primitive trace character vanishes
identically for all torsion points `x`. -/
theorem cyclicTraceEnergy_nonP_zero {J : Type*} [Fintype J] [Nonempty J]
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (W : Four O) (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (v : J → Away F p bad) (m : J → ℕ) (hm : ∀ i : J, placesFrob F p bad (v i) ^ m i ∈ H)
    (r k : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k) :
    cyclicTraceEnergy (N := p^k)
      (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates r k)
      (fun i => traceNonPDirection A d bad (v i) (m i) k) x = 0 :=
  cyclicTraceEnergy_ker_zero (NeZero.ne _) embed _ _
    (fun i => traceDirection_nonP_vanish A d bad W annihilates (v i) (m i) (hm i) r k) x

/-- **Generalized primitive trace witness**: for ANY positive rank (`carrierRank A d ≠ 0`),
the same primitive tensor `W` gives a uniform lower bound `1 / (card J)^2` on EVERY finite
`O`-spanning direction family `B : J → Four O` AND simultaneously has **zero** cyclic energy
along EVERY non-`p` good-place Frobenius family in `principalFrame`! -/
theorem rank_pos_trace_fast_witness_general (b : Module.Basis Index O (Integral A p))
    (rank : carrierRank A d ≠ 0) :
    ∃ (i : Fin 4) (W : Four O)
      (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0),
      let X := contractionConjugation (contractionBasisChange A d b) (contractionGenerator O i)
      (W * X).trace = 1 ∧
      (∀ {J : Type*} [Fintype J] [Nonempty J] (B : J → Four O),
        X ∈ Submodule.span O (Set.range B) →
        ∀ (m k : ℕ) (_ : 0 < k) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
          1 / ((Fintype.card J : ℝ) ^ 2) ≤ cyclicTraceEnergy (N := p^k)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k)
            (fun j => traceMatrixDirection A d k (B j)) x) ∧
      (∀ {J : Type*} [Fintype J] [Nonempty J] {F : Type} [Field F] [NumberField F]
        (bad : Finset (Place F)) (v : J → Away F p bad) (m : J → ℕ),
        (∀ j, placesFrob F p bad (v j) ^ m j ∈ H) →
        ∀ (r k : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
          cyclicTraceEnergy (N := p^k)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates r k)
            (fun j => traceNonPDirection A d bad (v j) (m j) k) x = 0) := by
  obtain ⟨i, W, hit, annihilates, -⟩ := rank_pos_primitive_paired_trace A d b rank
  refine ⟨i, W, annihilates, hit, ?_, ?_⟩
  · intro J _ _ B hspan m k hk embed x
    exact cyclicTraceEnergy_character_card (NeZero.ne _) embed _ _ x
      (traceDirection_span_detects A d W _ hit annihilates B hspan m k hk)
  · intro J _ _ F _ _ bad v m hm r k embed x
    exact cyclicTraceEnergy_nonP_zero A d bad W annihilates v m hm r k embed x

/-- Keep the primitive tensor together with the uniform lower estimate
for its trace on the actual geometric torsion. -/
theorem rank_pos_trace_fast_witness (b : Module.Basis Index O (Integral A p))
    (rank : carrierRank A d ≠ 0) :
    ∃ (i : Fin 4) (W : Four O)
      (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0),
      let X := contractionConjugation (contractionBasisChange A d b) (contractionGenerator O i)
      (W*X).trace = 1 ∧
      ∀ (m k : ℕ) (_ : 0 < k) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
        1 / 256 ≤ cyclicTraceEnergy (N := p^k)
          (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k)
          (traceDirection A d b k) x := by
  obtain ⟨i, W, annihilates, hit, hgen, -⟩ := rank_pos_trace_fast_witness_general.{0, 0} A d b rank
  refine ⟨i, W, annihilates, hit, fun m k hk embed x => ?_⟩
  have h := hgen (traceDirectionBasis A d b) (by rw [Module.Basis.span_eq]; trivial) m k hk embed x
  norm_num [Fintype.card_prod, Fintype.card_fin] at h
  exact h

/-- A surviving paired tensor yields a uniform energy lower bound for its
same primitive trace on the actual geometric torsion at all positive depths. -/
theorem rank_pos_trace_fast (b : Module.Basis Index O (Integral A p)) (rank : carrierRank A d ≠ 0) :
    ∃ (W : Four O)
      (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0),
      ∀ (m k : ℕ) (_ : 0 < k) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
        1 / 256 ≤ cyclicTraceEnergy (N := p^k)
          (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k)
          (traceDirection A d b k) x := by
  obtain ⟨_, W, annihilates, _, energy⟩ := rank_pos_trace_fast_witness A d b rank
  exact ⟨W, annihilates, energy⟩

/-- Every geometric backward map is constant on this fibre. Pulling back
any target observable therefore has zero cyclic energy along ANY direction family `u : J → T k`. -/
theorem backward_pullback_trace_energy_zero_of {J : Type*} [Fintype J] [Nonempty J]
    (sc : scalarEndomorphisms A) (m k : ℕ)
    (f : principalOrbit A d (m+k) ⟶ principalOrbit A d m) [IsMonHom f]
    (h : _ → ℂ) (u : J → torsionQuad (p := p) A k) (x : torsionQuad (p := p) A k) :
    cyclicTraceEnergy (N := p^k)
      (fun y : torsionQuad (p := p) A k => h (quotientReading A d f (traceTorsionToLoss A d m k y).val))
      u x = 0 := by
  have zero (y : torsionQuad (p := p) A k) :
      quotientReading A d f (traceTorsionToLoss A d m k y).val = 0 :=
    (common_loss A d sc m k _).mpr (traceTorsionToLoss A d m k y).property f
  have nz : (p^k : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (p^k))
  have hn : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [cyclicTraceEnergy, cyclicTraceAverage, zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ nz, Finset.card_univ, mul_div_cancel_left₀ _ hn,
    sub_self, norm_zero, sq, mul_zero]

theorem backward_pullback_trace_energy_zero (sc : scalarEndomorphisms A)
    (m k : ℕ) (f : principalOrbit A d (m+k) ⟶ principalOrbit A d m) [IsMonHom f]
    (h : _ → ℂ) (b : Module.Basis Index O (Integral A p)) (x : torsionQuad (p := p) A k) :
    cyclicTraceEnergy (N := p^k)
      (fun y : torsionQuad (p := p) A k => h (quotientReading A d f (traceTorsionToLoss A d m k y).val))
      (traceDirection A d b k) x = 0 :=
  backward_pullback_trace_energy_zero_of A d sc m k f h (traceDirection A d b k) x

/-- A single backward map cannot supply a representative of the primitive
trace on the whole fibre (relative to ANY spanning family `B : J → Four O`). -/
theorem trace_character_ne_backward_pullback_of {J : Type*} [Fintype J] [Nonempty J]
    (sc : scalarEndomorphisms A) (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (B : J → Four O) (hspan : X ∈ Submodule.span O (Set.range B))
    (m k : ℕ) (hk : 0 < k) (embed : Closure →ₐ[ℚ] ℂ)
    (f : principalOrbit A d (m+k) ⟶ principalOrbit A d m) [IsMonHom f]
    (h : _ → ℂ) :
    traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k ≠
      (fun y : torsionQuad (p := p) A k =>
        h (quotientReading A d f (traceTorsionToLoss A d m k y).val)) := by
  intro eq
  let u : J → torsionQuad (p := p) A k := fun j => traceMatrixDirection A d k (B j)
  have low : 1 / ((Fintype.card J : ℝ) ^ 2) ≤ cyclicTraceEnergy (N := p^k)
      (traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k) u 0 :=
    cyclicTraceEnergy_character_card (NeZero.ne _) embed _ u _
      (traceDirection_span_detects A d W X hit annihilates B hspan m k hk)
  rw [eq, backward_pullback_trace_energy_zero_of A d sc m k f h u 0] at low
  have hpos : (0 : ℝ) < 1 / ((Fintype.card J : ℝ) ^ 2) := by
    have : 0 < Fintype.card J := Fintype.card_pos
    positivity
  linarith

/-- A single backward map cannot supply a representative of the primitive
trace on the whole fibre. The two finite test functions have different energy. -/
theorem trace_character_ne_backward_pullback (sc : scalarEndomorphisms A)
    (W X : Four O) (hit : (W * X).trace = 1)
    (annihilates : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (b : Module.Basis Index O (Integral A p)) (m k : ℕ) (hk : 0 < k)
    (embed : Closure →ₐ[ℚ] ℂ)
    (f : principalOrbit A d (m+k) ⟶ principalOrbit A d m) [IsMonHom f]
    (h : _ → ℂ) :
    traceComplexValue embed ∘ traceTorsionCharacter A d W annihilates m k ≠
      (fun y : torsionQuad (p := p) A k =>
        h (quotientReading A d f (traceTorsionToLoss A d m k y).val)) :=
  trace_character_ne_backward_pullback_of A d sc W X hit annihilates
    (traceDirectionBasis A d b) (by rw [Module.Basis.span_eq]; trivial) m k hk embed f h

theorem carrier_rank_zero_of_deep_eq_top (b : Module.Basis Index O (Integral A p))
    (htop : D = ⊤) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis := by
  have hrank : carrierRank A d = 0 := by
    by_contra hne
    obtain ⟨i, W, annihilates, hit, -⟩ := rank_pos_trace_fast_witness A d b hne
    set X := contractionConjugation (contractionBasisChange A d b) (contractionGenerator O i)
    have hXin : X ∈ (inside D).toSubmodule := by
      show integralCast p X ∈ D
      rw [htop]
      trivial
    have hz : (W * X).trace = 0 := annihilates X hXin
    rw [hz] at hit
    exact zero_ne_one hit
  have hunif : uniformFrames A d.basis := (carrierRank_spec A d).1.mp hrank
  exact ⟨hrank, hunif, compare_frames A d.basis hunif⟩

/-- **Direct Faltings/Galois-skipping `carrierRank = 0` theorem for Abelian surfaces**:
any two witnesses `F₁, F₂ ∈ deepAlgebra` with `Irreducible F₁.charpoly` over `ℚ_p` and no
non-scalar element of `ℚ_p[F₁]` commuting with `F₂` force `D = ⊤` (via
`Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_two_witnesses`), which kills
every annihilating primitive tensor `W` in `rank_pos_trace_fast_witness` and immediately yields
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis` — with zero
Faltings, zero Galois, and zero Northcott height machinery! -/
theorem carrier_rank_zero_of_two_witnesses (b : Module.Basis Index O (Integral A p))
    {F₁ F₂ : Four ℚ_[p]} (hF₁ : F₁ ∈ D) (hF₂ : F₂ ∈ D) (irr : Irreducible F₁.charpoly)
    (no_nonscalar_comm : ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
      Z * F₂ = F₂ * Z → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_deep_eq_top A d b
    (Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_two_witnesses
      D hF₁ hF₂ irr no_nonscalar_comm)

/-- **Disjoint-fields `carrierRank = 0` criterion** (zero commutation check):
if `deepAlgebra` contains `F₁, F₂` with irreducible characteristic polynomials over `ℚ_p` whose
subalgebras `ℚ_p[F₁]` and `ℚ_p[F₂]` intersect only in scalars, then `carrierRank A d = 0`,
`uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_disjoint_fields (b : Module.Basis Index O (Integral A p))
    {F₁ F₂ : Four ℚ_[p]} (hF₁ : F₁ ∈ D) (hF₂ : F₂ ∈ D)
    (irr₁ : Irreducible F₁.charpoly) (irr₂ : Irreducible F₂.charpoly)
    (hdisj : ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
      Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_deep_eq_top A d b
    (Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_disjoint_fields
      D hF₁ hF₂ irr₁ irr₂ hdisj)

/-- **Irreducible Frobenius + rank-one inertia `carrierRank = 0` criterion**:
any irreducible-charpoly element `F₁ ∈ deepAlgebra` together with ANY nonzero rank-one matrix
`vecMulVec w φ ∈ deepAlgebra` (`w ≠ 0`, `φ ≠ 0`, e.g. from a toric inertia transvection at a
semistable non-`p` place) forces `carrierRank A d = 0`, `uniformFrames A d.basis`, and
`allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_irred_and_rank_one (b : Module.Basis Index O (Integral A p))
    {F₁ : Four ℚ_[p]} {w φ : Index → ℚ_[p]} (hF₁ : F₁ ∈ D) (irr : Irreducible F₁.charpoly)
    (hN : Matrix.vecMulVec w φ ∈ D) (hw : w ≠ 0) (hφ : φ ≠ 0) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_deep_eq_top A d b
    (Foundations.LinearAlgebra.SupportGeometry.full_matrix_algebra_of_irred_and_rank_one
      D hF₁ irr hN hw hφ)

/-- Any element `g ∈ principalFrame A d.basis` puts `matrixAction d.basis (action A) g`
inside `deepAlgebra`. -/
theorem matrixAction_mem_deepAlgebra {g : Galois} (hg : g ∈ H) :
    matrixAction d.basis (action A) g ∈ D := by
  rw [← scalar_extension]
  exact Algebra.subset_adjoin ⟨⟨g, hg⟩, rfl⟩

/-- Any Galois element `g : Galois` (for instance `placesFrob F p bad v` at a non-`p` place `v`)
puts a positive power `(matrixAction d.basis (action A) g) ^ H.index.factorial` inside `deepAlgebra`. -/
theorem pow_factorial_matrixAction_mem_deepAlgebra (g : Galois) :
    (matrixAction d.basis (action A) g) ^ (H).index.factorial ∈ D := by
  have hfin : (H).FiniteIndex := principal_finite A d.basis
  have hpow : g ^ (H).index.factorial ∈ H :=
    (H).pow_mem_of_index_ne_zero_of_dvd hfin.index_ne_zero g
      (fun _ hm hle => Nat.dvd_factorial hm hle)
  rw [← map_pow (matrixAction d.basis (action A)) g (H).index.factorial]
  exact matrixAction_mem_deepAlgebra A d hpow

/-- **Non-`p` good-place wiring of `primitive_trace_energy` (two disjoint places)**:
over ANY number field `F`, given ANY two good places `v₁, v₂ : Away F p bad` (primes of `F` not
dividing `p`), let `k := (principalFrame A d.basis).index.factorial` and
`Fᵢ := (localMatrix A d.basis (placesFrob F p bad) vᵢ) ^ k`. Both `F₁` and `F₂` automatically lie
in `deepAlgebra`; if both have irreducible characteristic polynomials over `ℚ_p` whose subalgebras
intersect only in scalars, then `rank_pos_trace_fast_witness` is impossible, hence
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_nonP_places (b : Module.Basis Index O (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v₁ v₂ : Away F p bad)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_disjoint_fields A d b
    (pow_factorial_matrixAction_mem_deepAlgebra A d (placesFrob F p bad v₁))
    (pow_factorial_matrixAction_mem_deepAlgebra A d (placesFrob F p bad v₂))
    irr₁ irr₂ hdisj

/-- **Non-`p` good-place wiring (explicit exponents, e.g. places over `principalField A d.basis`)**:
for any good non-`p` places `v₁, v₂ : Away F p bad` and exponents `m₁, m₂` with
`placesFrob F p bad vᵢ ^ mᵢ ∈ principalFrame A d.basis`, disjoint fields over `ℚ_p` force
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_nonP_places_pow (b : Module.Basis Index O (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v₁ v₂ : Away F p bad) (m₁ m₂ : ℕ)
    (hm₁ : placesFrob F p bad v₁ ^ m₁ ∈ H) (hm₂ : placesFrob F p bad v₂ ^ m₂ ∈ H)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₁) ^ m₁).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₂) ^ m₂).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob F p bad) v₁) ^ m₁
      let F₂ := (localMatrix A d.basis (placesFrob F p bad) v₂) ^ m₂
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_disjoint_fields A d b
    ((map_pow (matrixAction d.basis (action A)) _ m₁).symm ▸ matrixAction_mem_deepAlgebra A d hm₁)
    ((map_pow (matrixAction d.basis (action A)) _ m₂).symm ▸ matrixAction_mem_deepAlgebra A d hm₂)
    irr₁ irr₂ hdisj

/-- **Non-`p` good-place + toric rank-one wiring of `primitive_trace_energy`**:
one good non-`p` place `v : Away F p bad` whose Frobenius power in `principalFrame` has
irreducible characteristic polynomial over `ℚ_p`, together with one rank-one matrix
`vecMulVec w φ ∈ deepAlgebra` (`w ≠ 0`, `φ ≠ 0`, e.g. from inertia at a bad prime `q ≠ p`),
kills all primitive trace energy witnesses and forces `carrierRank A d = 0`,
`uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_nonP_place_and_rank_one (b : Module.Basis Index O (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v : Away F p bad) (m : ℕ) (hm : placesFrob F p bad v ^ m ∈ H)
    (irr : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v) ^ m).charpoly)
    {w φ : Index → ℚ_[p]} (hN : Matrix.vecMulVec w φ ∈ D) (hw : w ≠ 0) (hφ : φ ≠ 0) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_irred_and_rank_one A d b
    ((map_pow (matrixAction d.basis (action A)) _ m).symm ▸ matrixAction_mem_deepAlgebra A d hm)
    irr hN hw hφ

/-- **Rational non-`p` places specialization (`F = ℚ`)**:
any two good rational primes `v₁, v₂ : Away ℚ p bad` (`vᵢ ≠ (p)`) with irreducible disjoint
Frobenius fields at `k = (principalFrame A d.basis).index.factorial` force
`carrierRank A d = 0`, `uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_rational_nonP_places (b : Module.Basis Index O (Integral A p))
    (bad : Finset (Place ℚ)) (v₁ v₂ : Away ℚ p bad)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob ℚ p bad) v₁) ^ (H).index.factorial).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob ℚ p bad) v₂) ^ (H).index.factorial).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob ℚ p bad) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob ℚ p bad) v₂) ^ (H).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_nonP_places A d b bad v₁ v₂ irr₁ irr₂ hdisj

/-- **Non-`p` algebraic-span `carrierRank = 0` theorem**:
if ANY finite family of good non-`p` places `v : J → Away F p bad` and powers `m : J → ℕ` in
`principalFrame` generates `Four ℚ_[p]` as a `ℚ_p`-algebra, then `carrierRank A d = 0`,
`uniformFrames A d.basis`, and `allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_nonP_span {J : Type*} (b : Module.Basis Index O (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v : J → Away F p bad) (m : J → ℕ)
    (hm : ∀ j : J, placesFrob F p bad (v j) ^ m j ∈ H)
    (hspan : Algebra.adjoin ℚ_[p]
      (Set.range fun j : J => (localMatrix A d.basis (placesFrob F p bad) (v j)) ^ m j) = ⊤) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis := by
  refine carrier_rank_zero_of_deep_eq_top A d b ?_
  rw [eq_top_iff, ← hspan]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨j, rfl⟩
  dsimp only
  have hpow : (localMatrix A d.basis (placesFrob F p bad) (v j)) ^ m j =
      matrixAction d.basis (action A) (placesFrob F p bad (v j) ^ m j) :=
    (map_pow (matrixAction d.basis (action A)) _ (m j)).symm
  rw [hpow]
  exact matrixAction_mem_deepAlgebra A d (hm j)

/-- **Non-`p` Gram-frame `carrierRank = 0` theorem**:
if ANY 16 elements of `deepAlgebra` (e.g. products of non-`p` Frobenius powers) have nonzero
Gram determinant, then `D = ⊤`, hence `carrierRank A d = 0`, `uniformFrames A d.basis`, and
`allComparisons A d.basis`. -/
theorem carrier_rank_zero_of_nonP_gram (b : Module.Basis Index O (Integral A p))
    (G : Fin 16 → Four ℚ_[p]) (hG : ∀ i, G i ∈ D)
    (hgram : (TraceComparison.gram G).det ≠ 0) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis := by
  refine carrier_rank_zero_of_deep_eq_top A d b ?_
  have onto := (TraceComparison.full G (by simp [Index]) hgram).2
  rw [eq_top_iff]
  intro M _
  obtain ⟨c, rfl⟩ := onto M
  change (∑ i, c i • G i) ∈ (D).toSubmodule
  exact (D).toSubmodule.sum_mem fun i _ => (D).toSubmodule.smul_mem (c i) (hG i)

/-- **Rank-positivity obstructs full non-`p` frames**:
conversely, if `carrierRank A d ≠ 0`, then `D ≠ ⊤` and `traceTorsionCharacter` vanishes along
every non-`p` place family while remaining nonzero on every spanning basis. -/
theorem nonP_places_obstruct_rank_pos (b : Module.Basis Index O (Integral A p))
    (rank : carrierRank A d ≠ 0) :
    D ≠ ⊤ ∧
    (∀ {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v₁ v₂ : Away F p bad)
      (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial).charpoly)
      (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial).charpoly),
      let F₁ := (localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial
      ¬ ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
          Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) := by
  refine ⟨fun htop => rank (carrier_rank_zero_of_deep_eq_top A d b htop).1, ?_⟩
  intro F _ _ bad v₁ v₂ irr₁ irr₂ _ _ hdisj
  exact rank (carrier_rank_zero_of_nonP_places A d b bad v₁ v₂ irr₁ irr₂ hdisj).1

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

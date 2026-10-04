import Foundations.Substitutions.ParrySchema
import Foundations.Substitutions.ParryWeightTransport
import Foundations.Substitutions.Geometry.ExactGamma

/-!
# The expanding realization of the Parry constructor

The Perron embedding of the exact power-basis carrier is the real evaluation
at `β`, scaled so that the left Perron window of the letter `b` is the real
value of its integer greedy vector: `ω*_b = c · v_b(β)`. This is the
`QNativeExpandingRealization` the Γ carrier needs.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral Foundations.Substitutions.Geometry.ExactGamma ParryReturn

/-- `qEval R lam`, as the `ℚ`-linear functional it is. -/
noncomputable def qEvalLinear (R : ExactPowerBasisRing) (lam : ℝ) :
    QCoordinateState R.rank →ₗ[ℚ] ℝ where
  toFun x := ∑ i : Fin R.rank, (x i : ℝ) * lam ^ (i : ℕ)
  map_add' x y := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Rat.smul_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

@[simp] theorem qEvalLinear_apply (R : ExactPowerBasisRing) (lam : ℝ)
    (x : QCoordinateState R.rank) : qEvalLinear R lam x = qEval R lam x := by
  show (∑ i : Fin R.rank, (x i : ℝ) * lam ^ (i : ℕ)) = qEval R lam x
  unfold qEval
  apply Finset.sum_congr rfl
  intro i _
  rw [qcoeff_inRange]

/-- A root of the relation, in the displayed sign convention of `betaMul`. -/
theorem relation_root_neg_form (rel : List ℤ) (lam : ℝ)
    (hroot : lam ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * lam ^ (i : ℕ)) :
    lam ^ rel.length =
      - ∑ i : Fin rel.length, (zcoeff (rel.map Neg.neg) i : ℝ) * lam ^ (i : ℕ) := by
  rw [hroot, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hcast : zcoeff (rel.map Neg.neg) i.1 = - rel.getD i.1 0 := by
    unfold zcoeff
    rw [List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using i.2)]
  rw [hcast]
  push_cast
  ring

/-- **A Perron datum whose left window is a scalar multiple of the real
evaluation of the letter weights gives the expanding realization.** -/
noncomputable def expandingOfScale {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (hn : 0 < R.rank) {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hroot : P.lam ^ R.rank =
      -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * P.lam ^ (i : ℕ)) (c : ℝ)
    (hc : ∀ b, P.omega_dual b =
      c * qEval R P.lam (rationalizeZVector R.rank (weight b))) :
    QNativeExpandingRealization R P AT weight where
  value := c • qEvalLinear R P.lam
  beta := fun q => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [qEvalLinear_apply, qEvalLinear_apply, qEval_rationalBetaMul R hn P.lam hroot q]
    ring
  letter := fun b => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [qEvalLinear_apply]
    exact (hc b).symm

/-- The real evaluation of the rationalized integer vector is the greedy real
evaluation. -/
theorem qEval_rationalize_ofFn {n : ℕ} (R : ExactPowerBasisRing) (hR : R.rank = n)
    (v : Fin n → ℤ) (lam : ℝ) :
    qEval R lam (rationalizeZVector R.rank (List.ofFn v)) =
      ∑ i : Fin n, (v i : ℝ) * lam ^ (i : ℕ) := by
  subst hR
  unfold qEval
  apply Finset.sum_congr rfl
  intro i _
  rw [qcoeff_inRange, rationalizeZVector_apply]
  simp [zcoeff_ofFn]

/-- The alphabet table of a finite alphabet `Fin n`. -/
def finAlphabetTable (n : ℕ) : AlphabetTable (Fin n) where
  letters := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

theorem ParrySourceParam.perronData_lam (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) : (p.perronData o l).lam = p.domain.β := rfl

theorem ParrySourceParam.perronData_scale (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    ∃ T : ℝ, ∀ a, (p.perronData o l).omega_dual a =
      orbitState (p.canonicalOrbit) a / T :=
  ⟨_, fun a => rfl⟩

/-- **The expanding realization of the Parry constructor.** -/
noncomputable def ParrySourceParam.expanding (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    QNativeExpandingRealization (parrySchema.basis o l p) (p.perronData o l)
      (finAlphabetTable (p.scan.N)) p.weight :=
  expandingOfScale (parrySchema.basis o l p) p.pos (p.perronData o l)
    (finAlphabetTable (p.scan.N)) p.weight
    (by
      rw [ParrySourceParam.perronData_lam]
      exact relation_root_neg_form p.1 p.domain.β p.domain.root)
    (1 / (p.perronData_scale o l).choose)
    (fun b => by
      have h := (p.perronData_scale o l).choose_spec b
      rw [h]
      have hq : qEval (parrySchema.basis o l p) (p.perronData o l).lam
          (rationalizeZVector (parrySchema.basis o l p).rank (p.weight b)) =
          orbitState (p.canonicalOrbit) b := by
        rw [ParrySourceParam.perronData_lam]
        change qEval ⟨p.1.length,p.1.map Neg.neg⟩ p.domain.β
          (rationalizeZVector p.1.length (p.weight b)) = greedyState p.domain b.val
        have hw : p.weight b = List.ofFn (greedyVec p.domain b.val) := p.weight_eq b
        have he := congrArg (fun w : ZVector =>
          qEval ⟨p.1.length,p.1.map Neg.neg⟩ p.domain.β (rationalizeZVector p.1.length w)) hw
        exact he.trans (qEval_rationalize_ofFn ⟨p.1.length,p.1.map Neg.neg⟩ rfl _ _)
      rw [hq]
      ring)

end Foundations.Substitutions

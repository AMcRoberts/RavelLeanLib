/- Ravel Project, various models
Lifting an entire Tate basis from one prime-torsion level. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateDual
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate
open IsLocalRing
open scoped Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M I : Type*} [AddCommGroup M]

theorem multiple {X : Type*} [AddCommGroup X] [Module ℤ_[p] X] (x : X) (n : ℕ) :
    x ∈ (maximalIdeal ℤ_[p])^n • (⊤ : Submodule ℤ_[p] X) ↔
      ∃ y : X, (p : ℤ_[p])^n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  simp

instance hausdorff : IsHausdorff (maximalIdeal ℤ_[p]) (ModuleAt p M) where
  haus' x h := by
    apply Subtype.ext
    funext n
    apply (kernel x n).mpr
    apply (multiple x n).mp
    simpa only [SModEq.sub_mem,sub_zero] using h n

theorem cancel_p (x : ModuleAt p M) (h : (p : ℤ_[p]) • x = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  have e := congrArg (fun y : ModuleAt p M => y.val (n+1)) h
  rw [eval_nat,x.property.2] at e
  exact e

theorem complete_coordinates : IsPrecomplete (maximalIdeal ℤ_[p]) (I → ℤ_[p]) where
  prec' f h := by
    have each (i : I) : ∃ L : ℤ_[p], ∀ n,
        f n i ≡ L [SMOD (maximalIdeal ℤ_[p])^n • (⊤ : Submodule ℤ_[p] ℤ_[p])] := by
      apply IsPrecomplete.prec' (I := maximalIdeal ℤ_[p]) (fun n => f n i)
      intro m n mn
      have e := h mn
      rw [SModEq.sub_mem,multiple] at e ⊢
      obtain ⟨y,hy⟩ := e
      exact ⟨y i,congrFun hy i⟩
    choose L hL using each
    refine ⟨L,fun n => ?_⟩
    rw [SModEq.sub_mem,multiple]
    have step (i : I) := (multiple _ n).mp (SModEq.sub_mem.mp (hL i n))
    choose y hy using step
    exact ⟨y,funext hy⟩

/-- This tests surjectivity only at the first finite coordinate. -/
theorem span_from_first (f : (I → ℤ_[p]) →ₗ[ℤ_[p]] ModuleAt p M)
    (first : ∀ x : ModuleAt p M, ∃ v, (f v).val 1 = x.val 1) : Function.Surjective f := by
  let : IsPrecomplete (maximalIdeal ℤ_[p]) (I → ℤ_[p]) := complete_coordinates
  apply surjective_of_mkQ_comp_surjective (I := maximalIdeal ℤ_[p])
  intro y
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨v,hv⟩ := first x
  refine ⟨v,?_⟩
  apply (Submodule.Quotient.eq _).mpr
  have e : (f v - x).val 1 = 0 := sub_eq_zero.mpr hv
  have h := (multiple (f v - x) 1).mpr ((kernel _ _).mp e)
  simpa only [pow_one] using h

/-- A relation that vanishes in the whole tower must have every
coefficient divisible by every power of p. -/
theorem independent_from_first (f : (I → ℤ_[p]) →ₗ[ℤ_[p]] ModuleAt p M)
    (first : ∀ v, (f v).val 1 = 0 → ∃ w : I → ℤ_[p], (p : ℤ_[p]) • w = v) :
    Function.Injective f := by
  have step (n : ℕ) (v : I → ℤ_[p]) (hv : f v = 0) :
      ∃ w : I → ℤ_[p], (p : ℤ_[p])^n • w = v := by
    induction n generalizing v with
    | zero => exact ⟨v,by simp⟩
    | succ n ih =>
      obtain ⟨u,rfl⟩ := first v (by rw [hv]; rfl)
      rw [map_smul] at hv
      obtain ⟨w,hw⟩ := ih u (cancel_p _ hv)
      exact ⟨w,by rw [pow_succ',mul_smul,hw]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext i
  apply IsHausdorff.haus' (I := maximalIdeal ℤ_[p])
  intro n
  rw [SModEq.sub_mem,sub_zero,multiple]
  obtain ⟨w,hw⟩ := step n v hv
  exact ⟨w i,congrFun hw i⟩

variable [Fintype I]
def synth (v : I → ModuleAt p M) : (I → ℤ_[p]) →ₗ[ℤ_[p]] ModuleAt p M where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem synth_level (v : I → ModuleAt p M) (x : I → ℤ_[p]) (n : ℕ) :
    (synth v x).val n = ∑ i, digit (x i) n • (v i).val n := by
  change (∑ i, x i • v i : ModuleAt p M).val n = _
  have e := map_sum (threads p M).subtype (fun i => x i • v i) Finset.univ
  exact (congrFun e n).trans (Finset.sum_apply _ _ _)


/-- One level of geometric data. Coordinates are finite residues, so
there is no assumed freeness in the inverse limit. -/
def residueSum (b : I → M) (v : I → ZMod p) : M := ∑ i, (v i).val • b i

def levelOne (v : I → ModuleAt p M) (i : I) := (v i).val 1

theorem first_digit (v : I → ModuleAt p M) (x : I → ℤ_[p]) :
    (synth v x).val 1 =
      residueSum (levelOne v) (fun i => (digit (x i) 1 : ZMod p)) := by
  rw [synth_level]
  apply Finset.sum_congr rfl
  intro i _
  unfold levelOne
  apply same_scalar
  rw [pow_one]
  exact (ZMod.natCast_zmod_val _).symm

theorem basis_lift (v : I → ModuleAt p M)
    (span : ∀ x : M, p • x = 0 → ∃ r, residueSum (levelOne v) (p := p) r = x)
    (free : ∀ r : I → ZMod p, residueSum (levelOne v) r = 0 → r = 0) :
    Function.Bijective (synth v) := by
  constructor
  · apply independent_from_first
    intro c zero
    rw [first_digit] at zero
    have eq := free _ zero
    have div (i) : ∃ w : ℤ_[p], (p : ℤ_[p]) * w = c i := by
      have hi : (digit (c i) 1 : ZMod p) = 0 := congrFun eq i
      have hd : PadicInt.toZModPow 1 (c i) = 0 := by
        rw [← digit_cast _ _ _ le_rfl]
        rw [pow_one]; exact hi
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one,Ideal.mem_span_singleton] at hd
      obtain ⟨w,hw⟩ := hd
      exact ⟨w,hw.symm⟩
    choose w hw using div
    exact ⟨w,funext hw⟩
  · apply span_from_first
    intro x
    obtain ⟨r,hr⟩ := span (x.val 1) (by simpa only [pow_one] using torsion x 1)
    refine ⟨fun i => ((r i).val : ℤ_[p]),?_⟩
    rw [first_digit,← hr]
    apply congrArg (residueSum (levelOne v))
    funext i
    have e := digit_cast (((r i).val : ℤ_[p])) 1 1 le_rfl
    rw [map_natCast] at e
    rw [pow_one] at e
    exact e.trans (ZMod.natCast_zmod_val _)

def basis (v : I → ModuleAt p M)
    (span : ∀ x : M, p • x = 0 → ∃ r : I → ZMod p, residueSum (levelOne v) r = x)
    (free : ∀ r : I → ZMod p, residueSum (levelOne v) r = 0 → r = 0) :
    Module.Basis I ℤ_[p] (ModuleAt p M) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (synth v) (basis_lift v span free)).symm

def dualCoordinates (b : Module.Basis I ℤ_[p] (ModuleAt p M)) :
    Dual p M ≃ₗ[ℚ_[p]] (I → ℚ_[p]) :=
  (b.constr ℚ_[p] (M' := ℚ_[p])).symm

/-- Lift any chosen p-division operation. No coherence of successive
choices is required. -/
def prolong (divide : M → M) (right : ∀ x, p • divide x = x)
    (x : M) (hx : p • x = 0) : ModuleAt p M :=
  ⟨fun n => Nat.casesOn n 0 (fun m => divide^[m] x), by
    constructor
    · rfl
    · intro n
      cases n with
      | zero => exact hx
      | succ n =>
        change p • divide^[n+1] x = divide^[n] x
        rw [Function.iterate_succ_apply',right]⟩

def basisOfDivision (divide : M → M) (right : ∀ x, p • divide x = x)
    (b : I → M) (killed : ∀ i, p • b i = 0)
    (span : ∀ x : M, p • x = 0 → ∃ r : I → ZMod p, residueSum b r = x)
    (free : ∀ r : I → ZMod p, residueSum b r = 0 → r = 0) :
    Module.Basis I ℤ_[p] (ModuleAt p M) :=
  basis (fun i => prolong divide right (b i) (killed i)) span free

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate

/- Ravel Project, various models
Finite trace comparison in dmt:identify of the December 11 draft.
This is the matrix-algebra version of the project's based return probes. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section
variable {K n I : Type} [Field K] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I]

def gram (A : I → Matrix n n K) : Matrix I I K :=
  Matrix.of fun i j => (A j * A i).trace

def synth (A : I → Matrix n n K) : (I → K) →ₗ[K] Matrix n n K where
  toFun c := ∑ i, c i • A i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' k x := by simp [Finset.smul_sum,mul_smul]

def probes (A : I → Matrix n n K) (X : Matrix n n K) (i : I) := (X*A i).trace

omit [DecidableEq I] in
theorem recover (A : I → Matrix n n K) (x : I → K) :
    probes A (synth A x) = gram A *ᵥ x := by
  funext i
  simp only [probes,synth,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,smul_mul_assoc,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mulVec,dotProduct,gram,of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem full (A : I → Matrix n n K) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) : Function.Bijective (synth A) := by
  have inj : Function.Injective (synth A) := by
    intro x y e
    exact Matrix.mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr good))
      (by rw [← recover,← recover,e])
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_matrix,size])).mp inj⟩

theorem faithful (A : I → Matrix n n K) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) : Function.Injective (probes A) := by
  intro X Y e
  obtain ⟨x,rfl⟩ := (full A size good).2 X
  obtain ⟨y,rfl⟩ := (full A size good).2 Y
  rw [recover,recover] at e
  exact congrArg (synth A) (Matrix.mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr good)) e)

/-- The two Gram readings give a linear equivalence. The triple
readings force that very same equivalence to preserve multiplication. -/
theorem reconstruct (A B : I → Matrix n n K)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) (pairs : gram A = gram B)
    (triples : ∀ i j, probes A (A i*A j) = probes B (B i*B j)) :
    ∃ f : Matrix n n K ≃ₗ[K] Matrix n n K,
      (∀ X Y, f (X*Y) = f X * f Y) ∧
      ∀ X Y, probes A X = probes B Y → f X = Y := by
  have gb : (gram B).det ≠ 0 := pairs ▸ good
  let a := LinearEquiv.ofBijective (synth A) (full A size good)
  let b := LinearEquiv.ofBijective (synth B) (full B size gb)
  let f := a.symm.trans b
  have read (X Y : Matrix n n K) (eq : probes A X = probes B Y) : f X = Y := by
    obtain ⟨x,hx⟩ := a.surjective X
    rw [← hx] at eq ⊢
    change probes A (synth A x) = _ at eq
    apply faithful B size gb
    rw [show f (a x) = synth B x by simp [f]; rfl,recover,← pairs,← recover]
    exact eq
  have gen (i : I) : f (A i) = B i := read _ _ (funext fun j =>
    congrArg (fun G : Matrix I I K => G j i) pairs)
  refine ⟨f,?_,read⟩
  intro X Y
  obtain ⟨x,rfl⟩ := (full A size good).2 X
  obtain ⟨y,rfl⟩ := (full A size good).2 Y
  change f ((∑ i, x i • A i) * (∑ j, y j • A j)) =
    f (∑ i, x i • A i) * f (∑ j, y j • A j)
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,map_smul,
    smul_mul_assoc,mul_smul_comm,gen,fun i j => read _ _ (triples i j)]

omit [DecidableEq I] [Fintype I] in
theorem column_identity (A : Matrix n n K) (j a : n) :
    A * single j a 1 = ∑ i, A i j • single i a (1:K) := by
  ext k l
  by_cases hl : l = a
  · subst l; simp [Matrix.sum_apply,single,Matrix.mul_apply]
  · simp [Matrix.sum_apply,single,Matrix.mul_apply,Ne.symm hl]

/-- Explicit Skolem-Noether argument. Take a single nonzero column
in the image of a matrix unit, then transport all the matrix units. -/
theorem inner [Nonempty n] (f : Matrix n n K ≃ₗ[K] Matrix n n K)
    (mul : ∀ X Y, f (X*Y) = f X * f Y) :
    ∃ P : (Matrix n n K)ˣ, ∀ X, f X * P.val = P.val * X := by
  classical
  let a : n := Classical.choice inferInstance
  have ne : f (single a a 1) ≠ 0 := by
    intro h
    have bad := f.injective (h.trans (map_zero f).symm)
    simpa using congrArg (fun X : Matrix n n K => X a a) bad
  obtain ⟨b,c,nz⟩ : ∃ b c, f (single a a 1) b c ≠ 0 := by
    by_contra! bad
    exact ne (Matrix.ext bad)
  let P : Matrix n n K := Matrix.of fun i j => f (single j a 1) i c
  have intertwine (X : Matrix n n K) : f X * P = P * X := by
    ext i j
    have eq := congrArg (fun Y : Matrix n n K => Y i c) (mul X (single j a 1)).symm
    rw [column_identity,map_sum] at eq
    change (f X * f (single j a 1)) i c = (∑ k, f (X k j • single k a 1)) i c at eq
    simp only [Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at eq
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have det : P.det ≠ 0 := by
    intro e
    obtain ⟨v,nv,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    apply nv
    funext j
    have eq := congrArg (fun X : Matrix n n K => (X *ᵥ v) b) (intertwine (single a j 1))
    change ((f (single a j 1)*P) *ᵥ v) b = ((P*single a j 1) *ᵥ v) b at eq
    rw [← mulVec_mulVec,ker,mulVec_zero,← mulVec_mulVec] at eq
    have unit : single a j (1:K) *ᵥ v = Pi.single a (v j) := by
      funext k
      by_cases h : k = a
      · subst k; simp [single_mulVec]
      · simp [single_mulVec,h]
    rw [unit,Matrix.mulVec_single] at eq
    have z : f (single a a 1) b c * v j = 0 := eq.symm
    exact (mul_eq_zero.mp z).resolve_left nz
  obtain ⟨U,hU⟩ := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  exact ⟨U,by rw [hU]; exact intertwine⟩

theorem one_frame [Nonempty n] (A B : I → Matrix n n K)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram A).det ≠ 0) (pairs : gram A = gram B)
    (triples : ∀ i j, probes A (A i*A j) = probes B (B i*B j)) :
    ∃ P : (Matrix n n K)ˣ, (∀ i, B i * P.val = P.val * A i) ∧
      ∀ X Y, probes A X = probes B Y → Y * P.val = P.val * X := by
  obtain ⟨f,mul,read⟩ := reconstruct A B size good pairs triples
  obtain ⟨P,hP⟩ := inner f mul
  exact ⟨P,fun i => by
    have eq := read (A i) (B i) (funext fun j => congrArg (fun G : Matrix I I K => G j i) pairs)
    rw [← eq]; exact hP _,fun X Y e => by rw [← read X Y e]; exact hP _⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

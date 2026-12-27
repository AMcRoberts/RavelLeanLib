/- Ravel Project, various models
Normalized transfer of a fixed stable trace on actual forward fibres. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedTraceComparison
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedForwardCover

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
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false

/-- The actual domain is the inverse image of the finite stable layer.
Points on this domain can have larger order than the fixed precision. -/
def stableTraceDomain (n k : ℕ) : AddSubgroup ((V) n) :=
  (stableLayer A d k).comap (stableProjection A d n)

def traceDomainProjection (n k : ℕ) : stableTraceDomain A d n k →+ stableLayer A d k :=
  ((stableProjection A d n).comp (stableTraceDomain A d n k).subtype).codRestrict _
    (fun x => x.property)

def fullCutTraceInclusion (n k : ℕ) : (C) n k →+ stableTraceDomain A d n k :=
  ((C) n k).subtype.codRestrict _ (fun x => (stableCutProjection A d n k x).property)

theorem traceDomainProjection_cut (n k : ℕ) (x : (C) n k) :
    traceDomainProjection A d n k (fullCutTraceInclusion A d n k x) =
      stableCutProjection A d n k x := rfl

private theorem stableProjection_read (n : ℕ) (v : Quad A) :
    stableProjection A d n ((Q) n v) = stableRead A d v := rfl

/-- A forward reading is the quotient by the later orbit kernel. -/
def traceForwardRead (n j : ℕ) : (V) n →+ (V) (n+j) :=
  quotientReading A d (matchedForward A d n j)

theorem stableProjection_forward (n j : ℕ) (x : (V) n) :
    stableProjection A d (n+j) (traceForwardRead A d n j x) = stableProjection A d n x := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) n) x
  change (Q) n v = x at e
  rw [← e, traceForwardRead, matchedForward_read, ptStepK_mk, stableProjection_read,
    stableProjection_read]

theorem stableProjection_common_forward (n j k : ℕ) (x : (V) n) :
    stableProjection A d (n+j+k) (quotientReading A d (matchedCommonForward A d n j k) x) =
      stableProjection A d n x := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) n) x
  change (Q) n v = x at e
  rw [← e, matchedCommonForward_read, stableProjection_read, stableProjection_read]

theorem stableProjection_back_read (n j : ℕ) (x : (V) (n+j)) :
    stableProjection A d n (backRead A d n j x) = p^j • stableProjection A d (n+j) x := by
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) (n+j)) x
  change (Q) (n+j) v = x at e
  rw [← e, back_read, stableProjection_read, stableProjection_read, map_nsmul]

/-- The whole forward fibre is a translate of the image of the later
orbit kernel. No torsion assertion on an individual lift is needed. -/
theorem traceForward_ker (n j : ℕ) :
    (traceForwardRead A d n j).ker = ((K) (n+j)).map ((Q) n) := by
  ext x
  constructor
  · intro h
    obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) n) x
    change (Q) n v = x at e
    have zero := AddMonoidHom.mem_ker.mp h
    rw [← e, traceForwardRead, matchedForward_read, ptStepK_mk] at zero
    exact ⟨v,(project_zero A d.basis H _ _).mp zero,e⟩
  · rintro ⟨v,hv,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [traceForwardRead, matchedForward_read, ptStepK_mk]
    exact (project_zero A d.basis H _ _).mpr hv

theorem traceForward_fibre_finite (n j : ℕ) (z : (V) (n+j)) :
    Finite {x : (V) n // traceForwardRead A d n j x = z} := by
  have onto : Function.Surjective (traceForwardRead A d n j) := by
    intro w
    obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) (n+j)) w
    refine ⟨(Q) n v,?_⟩
    rw [traceForwardRead, matchedForward_read, ptStepK_mk]
    exact e
  obtain ⟨y,hy⟩ := onto z
  have fin : Finite (traceForwardRead A d n j).ker :=
    Set.finite_coe_iff.mpr (by
      rw [traceForward_ker]
      exact (kernel_finite A d.basis H (n+j)).image ((Q) n))
  apply Finite.of_injective (f := fun x : {x : (V) n // traceForwardRead A d n j x = z} =>
    (⟨x.val-y, AddMonoidHom.mem_ker.mpr (by rw [map_sub,x.property,hy,sub_self])⟩ :
      (traceForwardRead A d n j).ker))
  intro x w eq
  exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val eq))

/-- The action by addition of the kernel parametrizes every point of a
nonempty fibre, with its actual scheme-point reading. -/
def traceForward_fibre_coset (n j : ℕ) (y : (V) n) :
    (traceForwardRead A d n j).ker ≃
      {x : (V) n // traceForwardRead A d n j x = traceForwardRead A d n j y} where
  toFun z := ⟨y+z.val, by rw [map_add, AddMonoidHom.mem_ker.mp z.property, add_zero]⟩
  invFun x := ⟨x.val-y,AddMonoidHom.mem_ker.mpr (by rw [map_sub,x.property,sub_self])⟩
  left_inv z := Subtype.ext (by change y + z.val - y = z.val; abel)
  right_inv x := Subtype.ext (by change y + (x.val-y) = x.val; abel)

private def restrictTraceHom {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {B : AddSubgroup G} {C' : AddSubgroup G'} (f : G →+ G')
    (h : ∀ x : B, f x.val ∈ C') : B →+ C' :=
  (f.comp B.subtype).codRestrict C' h

private theorem restrictTraceHom_val {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {B : AddSubgroup G} {C' : AddSubgroup G'} (f : G →+ G')
    (h : ∀ x : B, f x.val ∈ C') (x : B) :
    (restrictTraceHom f h x).val = f x.val := rfl

def traceForwardDomain (n j k : ℕ) :
    stableTraceDomain A d n k →+ stableTraceDomain A d (n+j) k :=
  restrictTraceHom (traceForwardRead A d n j) (fun x => by
    change stableProjection A d (n+j) (traceForwardRead A d n j x.val) ∈ stableLayer A d k
    exact (stableProjection_forward A d n j x.val).symm ▸ x.property)

set_option maxHeartbeats 350000 in
theorem traceForwardDomain_val (n j k : ℕ) (x : stableTraceDomain A d n k) :
    (traceForwardDomain A d n j k x).val = traceForwardRead A d n j x.val :=
  restrictTraceHom_val (traceForwardRead A d n j) _ x

theorem traceForwardDomain_onto (n j k : ℕ) : Function.Surjective (traceForwardDomain A d n j k) := by
  intro z
  obtain ⟨v,e⟩ := QuotientAddGroup.mk'_surjective ((K) (n+j)) z.val
  change (Q) (n+j) v = z.val at e
  have h : traceForwardRead A d n j ((Q) n v) = z.val := by
    rw [traceForwardRead, matchedForward_read, ptStepK_mk, e]
  refine ⟨⟨(Q) n v,?_⟩,Subtype.ext h⟩
  change stableProjection A d n ((Q) n v) ∈ stableLayer A d k
  rw [← stableProjection_forward A d n j, h]
  exact z.property

set_option maxHeartbeats 400000 in
theorem traceForwardDomain_fibre_finite (n j k : ℕ) (z : stableTraceDomain A d (n+j) k) :
    Finite {x : stableTraceDomain A d n k // traceForwardDomain A d n j k x = z} := by
  have := traceForward_fibre_finite A d n j z.val
  let f (x : {x : stableTraceDomain A d n k // traceForwardDomain A d n j k x = z}) :
      {y : (V) n // traceForwardRead A d n j y = z.val} :=
    ⟨x.val.val,(traceForwardDomain_val A d n j k x.val).symm.trans
      (congrArg Subtype.val x.property)⟩
  refine Finite.of_injective f ?_
  intro x y h
  have e : x.val.val = y.val.val := congrArg
    (fun q : {w : (V) n // traceForwardRead A d n j w = z.val} => q.val) h
  exact Subtype.ext (Subtype.ext e)

/-- A fiber average divides in the complex field, after evaluating the function. -/
def traceFibreAverage {S U : Type} (f : S → U) (z : U) [Finite {x // f x = z}]
    (g : S → ℂ) : ℂ :=
  letI := Fintype.ofFinite {x // f x = z}
  (∑ x : {x // f x = z}, g x.val) / Nat.card {x // f x = z}

theorem traceFibreAverage_constant {S U : Type} (f : S → U) (z : U) [Finite {x // f x = z}]
    (g : S → ℂ) (c : ℂ) (nonempty : ∃ x, f x = z) (h : ∀ x, f x = z → g x = c) :
    traceFibreAverage f z g = c := by
  unfold traceFibreAverage
  let := Fintype.ofFinite {x // f x = z}
  have : Nonempty {x // f x = z} := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  have hn : (Nat.card {x // f x = z} : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Finset.sum_congr rfl (fun x _ => h x.val x.property), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ hn]

variable {M : ℕ}

/-- A single trace on the stable layer, anchored at depth l+k. -/
def traceStableResidue (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) :
    stableLayer A d k →+ ZMod (p^k) :=
  (traceOnLoss A d W ann l k).comp (lossStableEquiv A d hm l k le).symm.toAddMonoidHom

def traceDomainResidue (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n : ℕ) :
    stableTraceDomain A d n k →+ ZMod (p^k) :=
  (traceStableResidue A d hm l k le W ann).comp (traceDomainProjection A d n k)

def traceDomainCharacter (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (l k : ℕ) (le : M ≤ l) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (embed : Closure →ₐ[ℚ] ℂ) (n : ℕ) : stableTraceDomain A d n k → ℂ :=
  matchedPhase k embed ∘ traceDomainResidue A d hm l k le W ann n

theorem matchedPhase_mul (embed : Closure →ₐ[ℚ] ℂ) (k : ℕ) (a b : ZMod (p^k)) :
    matchedPhase k embed (a+b) = matchedPhase k embed a * matchedPhase k embed b := by
  unfold matchedPhase
  rw [map_add, traceComplexValue_add]

variable (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (l k : ℕ) (le : M ≤ l)


theorem traceDomainResidue_cut (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (x : (C) (l+k) k) :
    traceDomainResidue A d hm l k le W ann (l+k) (fullCutTraceInclusion A d (l+k) k x) =
      matchedCutTrace A d hm l k le W ann x := rfl

theorem traceDomainResidue_forward (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (n j : ℕ) (x : stableTraceDomain A d n k) :
    traceDomainResidue A d hm l k le W ann (n+j) (traceForwardDomain A d n j k x) =
      traceDomainResidue A d hm l k le W ann n x := by
  have h : traceDomainProjection A d (n+j) k (traceForwardDomain A d n j k x) =
      traceDomainProjection A d n k x := by
    apply Subtype.ext
    change stableProjection A d (n+j) ((traceForwardDomain A d n j k x).val) =
      stableProjection A d n x.val
    rw [traceForwardDomain_val, stableProjection_forward]
  exact congrArg (traceStableResidue A d hm l k le W ann) h

/-- Forward transfer fixes the character on the stable coordinate, with
no point-sum factor. -/
theorem traceForward_character_average (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n j : ℕ)
    (z : stableTraceDomain A d (n+j) k) :
    letI := traceForwardDomain_fibre_finite A d n j k z
    traceFibreAverage (traceForwardDomain A d n j k) z (traceDomainCharacter A d hm l k le W ann embed n) =
      traceDomainCharacter A d hm l k le W ann embed (n+j) z := by
  let := traceForwardDomain_fibre_finite A d n j k z
  apply traceFibreAverage_constant
  · exact traceForwardDomain_onto A d n j k z
  · intro x h
    unfold traceDomainCharacter
    change matchedPhase k embed _ = matchedPhase k embed _
    rw [← h, traceDomainResidue_forward]

/-- Compose finite fibres through their intermediate point. -/
theorem traceFibre_comp_finite {S U Z : Type} (f : S → U) (g : U → Z) (z : Z)
    [Finite {u // g u = z}] (fin : ∀ u : U, Finite {s // f s = u}) :
    Finite {x // g (f x) = z} := by
  let (u : {u // g u = z}) : Finite {s // f s = u.val} := fin u.val
  let e (x : {x // g (f x) = z}) : Σ u : {u // g u = z}, {s // f s = u.val} :=
    ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  exact Finite.of_injective e (fun _ _ h =>
    Subtype.ext (congrArg (fun a : Σ u : {u // g u = z}, {s // f s = u.val} => a.2.val) h))

/-- Forward averaging commutes with composition on the fixed character.
The direct average and the two successive averages each use the size
of their own actual geometric fibre. -/
theorem traceForward_character_comp (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (embed : Closure →ₐ[ℚ] ℂ) (n i j : ℕ)
    (z : stableTraceDomain A d (n+i+j) k) :
    let f := traceForwardDomain A d n i k
    let g := traceForwardDomain A d (n+i) j k
    letI := traceForwardDomain_fibre_finite A d (n+i) j k z
    letI : Finite {x // (g ∘ f) x = z} :=
      traceFibre_comp_finite f g z (traceForwardDomain_fibre_finite A d n i k)
    traceFibreAverage g z
      (fun w => letI := traceForwardDomain_fibre_finite A d n i k w
        traceFibreAverage f w (traceDomainCharacter A d hm l k le W ann embed n)) =
    traceFibreAverage (g ∘ f) z (traceDomainCharacter A d hm l k le W ann embed n) := by
  let := traceForwardDomain_fibre_finite A d (n+i) j k z
  let : Finite {x // ((traceForwardDomain A d (n+i) j k) ∘ (traceForwardDomain A d n i k)) x = z} :=
    traceFibre_comp_finite (traceForwardDomain A d n i k) (traceForwardDomain A d (n+i) j k) z
      (traceForwardDomain_fibre_finite A d n i k)
  dsimp only
  have e : (fun w : stableTraceDomain A d (n+i) k =>
        letI := traceForwardDomain_fibre_finite A d n i k w
        traceFibreAverage (traceForwardDomain A d n i k) w
          (traceDomainCharacter A d hm l k le W ann embed n)) =
      traceDomainCharacter A d hm l k le W ann embed (n+i) :=
    funext (traceForward_character_average A d hm l k le W ann embed n i)
  rw [e, traceForward_character_average]
  symm
  apply traceFibreAverage_constant
  · obtain ⟨w,hw⟩ := traceForwardDomain_onto A d (n+i) j k z
    obtain ⟨x,hx⟩ := traceForwardDomain_onto A d n i k w
    exact ⟨x,(congrArg (traceForwardDomain A d (n+i) j k) hx).trans hw⟩
  · intro x h
    change traceForwardDomain A d (n+i) j k (traceForwardDomain A d n i k x) = z at h
    rw [← h]
    exact congrArg (matchedPhase k embed)
      ((traceDomainResidue_forward A d hm l k le W ann n i x).symm.trans
        (traceDomainResidue_forward A d hm l k le W ann (n+i) j
          (traceForwardDomain A d n i k x)).symm)

set_option maxHeartbeats 420000 in
def traceBackwardDomain (n j k : ℕ) :
    stableTraceDomain A d (n+j) k →+ stableTraceDomain A d n k :=
  ((backRead A d n j).comp (stableTraceDomain A d (n+j) k).subtype).codRestrict _
    (fun x => by
      change stableProjection A d n (backRead A d n j x.val) ∈ stableLayer A d k
      rw [stableProjection_back_read]
      exact (stableLayer A d k).nsmul_mem x.property _)

theorem traceDomainProjection_backward (n j k : ℕ) (x : stableTraceDomain A d (n+j) k) :
    traceDomainProjection A d n k (traceBackwardDomain A d n j k x) =
      p^j • traceDomainProjection A d (n+j) k x :=
  Subtype.ext (stableProjection_back_read A d n j x.val)

def traceTorsionDomain (n k : ℕ) : T k →+ stableTraceDomain A d n k :=
  (fullCutTraceInclusion A d n k).comp (torsionIntoCut A d n k)

theorem traceTorsionDomain_val (n k : ℕ) (x : T k) :
    (traceTorsionDomain A d n k x).val = (Q) n x.val := rfl


end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
**The integral canonical rings.**

Degeneracy of `canRing` (`canRing_le_fixed`): `K_0 = 0` (`zeroKernel`), the origin generators of
`D_0` are `HG`-invariant, and `[p]^*` intertwines `K_{N+1}` with `K_N` (`pChartHom_smul`). So every
element of `canRing N` is fixed by the whole deck group `K_N` and by `HG`. Hence
`canFixed N n = canRing N` (`canFixed_eq_canRing`), kernel evaluations of `canFixed` are constant
(`kerEvalFun_canFixed`), and the augmentation cotangents `intKerCot M k` and `kernelCotangent M k`
are trivial (`intKerCot_subsingleton`, `kernelCotangent_subsingleton`).

The fix: `intCanRing N` is the integral closure of `canRing N` in the level-`N` chart ring, and
`intCanFixed N n` is its `K_n`-fixed part.
* (1) `intCanRing_smul`: closed under `K_N`-translation.
* (2) `intCanRing_galois`: closed under `HG`.
* (3) `pChart_intCanFixed`: `[p]^* : intCanFixed N n → intCanFixed (N+1) (n+1)`.
* `intCanKernelSubring M k ⊆ (G_M → 𝒪_{F_M})` (kernel evaluations of `HG`-invariant elements of
  `intCanFixed (M+k+2) (M+k+1)` with integral values) is increasing in `k` and stabilizes
  (`intCanKernelSubring_stabilizes`, Noetherian `ℤ`-module `G_M → 𝒪_{F_M}`); so do its augmentation
  cotangents `intCanKernelCot M k` (`intCanKernelCot_stabilizes`).
* `intCanKerImage M k ⊆ (G_{M+k} → Closure)` is the same ring read on `G_{M+k}`
  (`intCanKernelEquiv`, `intCanKernelCotEquiv` when `iterDeckHom` is bijective).
* `intDescRep M k`: germs of descended sections `stepDescend x` for such `x` vanishing at `0`. The
  cotangent `intDescCot M k` maps onto `intCanKerCot M k` (`intDescCotToInt_surjective`), hence onto
  the stabilizing `intCanKernelCot M k` (`intDescCot_kernel_surjective`), and carries the descended
  differential `intDescLdiff` into `Hom_L(T_0(D_0), L)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiffSpanDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section SubringIntClosure
variable {B B' : Type*} [CommRing B] [CommRing B']

/-- The integral closure of a subring `S ≤ B` inside `B`. -/
def subringIntClosure (S : Subring B) : Subring B := (integralClosure S B).toSubring

theorem mem_subringIntClosure {S : Subring B} {x : B} :
    x ∈ subringIntClosure S ↔ IsIntegral S x := Iff.rfl

theorem le_subringIntClosure (S : Subring B) : S ≤ subringIntClosure S := fun x hx =>
  isIntegral_algebraMap (R := S) (A := B) (x := ⟨x, hx⟩)

/-- A ring map carrying `S` into `S'` carries the integral closure of `S` into that of `S'`. -/
theorem subringIntClosure_map (S : Subring B) (S' : Subring B') (f : B →+* B')
    (hf : ∀ x ∈ S, f x ∈ S') {x : B} (hx : x ∈ subringIntClosure S) :
    f x ∈ subringIntClosure S' :=
  IsIntegral.map_of_comp_eq (f.restrict S S' hf) f (RingHom.ext fun _ => rfl) hx

end SubringIntClosure

section CanRingDegenerate
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- Level-`N` chart functions fixed by every deck translation and by every `g ∈ HG`. -/
def deckGaloisFixed (N : ℕ) : Subring (levelRing A (originBox A) (p := p) N) where
  carrier := {x | (∀ g : deckGroup A d.basis (HG) N, g • x = x) ∧
    ∀ g : HG, (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom x = x}
  one_mem' := ⟨fun g => smul_one g, fun g => map_one _⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨fun g => by rw [smul_mul', hx.1 g, hy.1 g], fun g => by rw [map_mul, hx.2 g, hy.2 g]⟩
  zero_mem' := ⟨fun g => smul_zero g, fun g => map_zero _⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun g => by rw [smul_add, hx.1 g, hy.1 g], fun g => by rw [map_add, hx.2 g, hy.2 g]⟩
  neg_mem' := fun {x} hx => ⟨fun g => by rw [smul_neg, hx.1 g], fun g => by rw [map_neg, hx.2 g]⟩

omit [Fact p.Prime] in
theorem fieldChart_pChartHom (N : ℕ) (g : Galois) (x : levelRing A (originBox A) (p := p) N) :
    (fieldChart A (originBox A) (p ^ (N + 1)) g).appTop.hom (pChartHom A (originBox A) N x) =
      pChartHom A (originBox A) N ((fieldChart A (originBox A) (p ^ N) g).appTop.hom x) := by
  unfold pChartHom
  have hc : (pChart A (originBox A) N).appTop ≫
      (fieldChart A (originBox A) (p ^ (N + 1)) g).appTop =
      (fieldChart A (originBox A) (p ^ N) g).appTop ≫ (pChart A (originBox A) N).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, fieldChart_pChart]
  exact congrArg (fun u => u.hom x) hc

/-- **Every canonical chart function is fixed by the whole deck group and by `HG`.** -/
theorem canRing_le_fixed (N : ℕ) : canRing A d L N ≤ deckGaloisFixed A d L N := by
  have hR : ∀ (M : ℕ) (g : deckGroup A d.basis (HG) M), ∀ x ∈ deckGaloisFixed A d L M,
      g • x ∈ deckGaloisFixed A d L M := fun M g x hx => by rw [hx.1 g]; exact hx
  induction N with
  | zero =>
    refine stableHull_le ?_ (hR 0)
    rintro _ ⟨s, -, rfl⟩
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have hg : g = 1 := Multiplicative.toAdd.injective (zeroKernel A d (HG) _)
      rw [hg, one_smul]
    · exact congrArg Subtype.val (((originSections A d L 0).hom.hom s).property g)
  | succ N ih =>
    refine stableHull_le ?_ (hR (N + 1))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyd, hyg⟩ := ih hy
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rw [← pChartHom_smul A d (HG) (originBox A) N g y, hyd]
    · rw [fieldChart_pChartHom, hyg g]

/-- **`canFixed N n = canRing N` for every depth `n`.** -/
theorem canFixed_eq_canRing (N n : ℕ) : canFixed A d L N n = canRing A d L N := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, fun k _ => (canRing_le_fixed A d L N h).1 k⟩⟩

/-- **Kernel evaluations of canonical chart functions are constant.** -/
theorem kerEvalFun_canFixed (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : x ∈ canFixed A d L (n + 2) (n + 1)) (q : stepDeckGroup A d L n) :
    kerEvalFun A d L n x (fun t ht => hx.2 t ht) q = evalZero A (p := p) (n + 2) x := by
  refine Quotient.inductionOn' q fun k => ?_
  rw [kerEvalFun_mk, (canRing_le_fixed A d L (n + 2) hx.1).1 k.1]

theorem intKerImage_aug_zero (M k : ℕ) {f : stepDeckGroup A d L (M + k) → Closure}
    (hf : f ∈ intKerImage A d L M k) (h1 : f 1 = 0) : f = 0 := by
  obtain ⟨x, -, -, rfl⟩ := hf
  funext q
  change kerEvalFun A d L (M + k) x.1 x.2.2 q = 0
  rw [kerEvalFun_canFixed A d L (M + k) x.1 x.2]
  rw [← kerEvalFun_canFixed A d L (M + k) x.1 x.2 1]
  exact h1

theorem subringCotangent_subsingleton {R B : Type*} [CommRing R] [CommRing B] (ev : R →+* B)
    (S : Subring R) (h : ∀ x : S, ev x = 0 → x = 0) : Subsingleton (subringCotangent ev S) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have ha : a = 0 := Subtype.ext (h a.1 a.2)
  have hb : b = 0 := Subtype.ext (h b.1 b.2)
  rw [ha, hb]

/-- **The integral kernel-evaluation cotangent of `canRing` is trivial.** -/
theorem intKerCot_subsingleton (M k : ℕ) : Subsingleton (intKerCot A d L M k) :=
  subringCotangent_subsingleton _ _ fun x hx =>
    Subtype.ext (intKerImage_aug_zero A d L M k x.2 hx)

theorem iterDeckHom_surjective (M k : ℕ) : Function.Surjective (iterDeckHom A d L M k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih =>
    intro y
    obtain ⟨z, rfl⟩ := ih y
    obtain ⟨x, rfl⟩ := deckStepHom_surjective A d L (M + k) z
    exact ⟨x, rfl⟩

/-- **The step-kernel cotangent `I_k / I_k²` of `canRing` is trivial.** -/
theorem kernelCotangent_subsingleton (M k : ℕ) : Subsingleton (kernelCotangent A d L M k) := by
  refine subringCotangent_subsingleton _ _ fun φ hφ => ?_
  obtain ⟨x, hx, -, h⟩ := φ.2
  have hconst : ∀ q, ((φ.1 (iterDeckHom A d L M k q)).1 : Closure) =
      evalZero A (p := p) (M + k + 2) x := fun q =>
    (h q).trans (kerEvalFun_canFixed A d L (M + k) x hx q)
  apply Subtype.ext
  funext r
  obtain ⟨q, rfl⟩ := iterDeckHom_surjective A d L M k r
  have h1 := hconst 1
  rw [map_one] at h1
  have hφ1 : φ.1 1 = 0 := hφ
  apply NumberField.RingOfIntegers.coe_injective
  apply Subtype.ext
  change ((φ.1 (iterDeckHom A d L M k q)).1 : Closure) = 0
  rw [hconst q, ← h1, hφ1]
  rfl

end CanRingDegenerate

section IntCanRing
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- **The integral canonical ring**: the integral closure of `canRing N` in the level-`N`
origin chart ring. -/
def intCanRing (N : ℕ) : Subring (levelRing A (originBox A) (p := p) N) :=
  subringIntClosure (canRing A d L N)

/-- The depth-`n` part of the integral canonical ring. -/
abbrev intCanFixed (N n : ℕ) : Subring (levelRing A (originBox A) (p := p) N) :=
  towerFixedRing A (originBox A) d.basis (HG) N n (intCanRing A d L N)

theorem canRing_le_intCanRing (N : ℕ) : canRing A d L N ≤ intCanRing A d L N :=
  le_subringIntClosure _

theorem canFixed_le_intCanFixed (N n : ℕ) : canFixed A d L N n ≤ intCanFixed A d L N n :=
  fun _ hx => ⟨canRing_le_intCanRing A d L N hx.1, hx.2⟩

/-- **(1) `intCanRing N` is closed under `K_N`-translation.** -/
theorem intCanRing_smul (N : ℕ) (g : deckGroup A d.basis (HG) N)
    {x : levelRing A (originBox A) (p := p) N} (hx : x ∈ intCanRing A d L N) :
    g • x ∈ intCanRing A d L N :=
  subringIntClosure_map _ _ (MulSemiringAction.toRingHom _ _ g)
    (fun _ hy => canRing_smul A d L N g hy) hx

/-- **(2) `intCanRing N` is closed under `HG`.** -/
theorem intCanRing_galois (N : ℕ) (g : HG) {x : levelRing A (originBox A) (p := p) N}
    (hx : x ∈ intCanRing A d L N) :
    (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom x ∈ intCanRing A d L N :=
  subringIntClosure_map _ _ (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom
    (fun y hy => by rw [(canRing_le_fixed A d L N hy).2 g]; exact hy) hx

theorem pChart_canRing (N : ℕ) {y : levelRing A (originBox A) (p := p) N}
    (hy : y ∈ canRing A d L N) : pChartHom A (originBox A) N y ∈ canRing A d L (N + 1) :=
  subset_stableHull (T := deckGroup A d.basis (HG) (N + 1)) _ ⟨y, hy, rfl⟩

theorem pChart_intCanRing (N : ℕ) {x : levelRing A (originBox A) (p := p) N}
    (hx : x ∈ intCanRing A d L N) : pChartHom A (originBox A) N x ∈ intCanRing A d L (N + 1) :=
  subringIntClosure_map _ _ (pChartHom A (originBox A) N)
    (fun _ hy => pChart_canRing A d L N hy) hx

/-- **(3) `[p]^* : intCanFixed N n → intCanFixed (N+1) (n+1)`.** -/
theorem pChart_intCanFixed (N n : ℕ) {x : levelRing A (originBox A) (p := p) N}
    (hx : x ∈ intCanFixed A d L N n) :
    pChartHom A (originBox A) N x ∈ intCanFixed A d L (N + 1) (n + 1) :=
  ⟨pChart_intCanRing A d L N hx.1, pChartHom_fixed A d (HG) (originBox A) N n hx.2⟩

end IntCanRing

section IntCanKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- **The integral canonical step-kernel ring** at depth `M + k` inside `G_M → 𝒪_{F_M}`:
kernel evaluations of `HG`-invariant elements of `intCanFixed (M+k+2) (M+k+1)`. -/
def intCanKernelSubring (M k : ℕ) :
    Subring (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) where
  carrier := {φ | ∃ (x : levelRing A (originBox A) (p := p) (M + k + 2))
      (hx : x ∈ intCanFixed A d L (M + k + 2) (M + k + 1)),
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x = x) ∧
      ∀ q : stepDeckGroup A d L (M + k),
        ((φ (iterDeckHom A d L M k q)).1 : Closure) =
          kerEvalFun A d L (M + k) x (fun t ht => hx.2 t ht) q}
  one_mem' := by
    refine ⟨1, (intCanFixed A d L (M + k + 2) (M + k + 1)).one_mem, fun g => map_one _,
      fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    rw [kerEvalFun_mk]
    change (1 : Closure) = evalZero A (p := p) (M + k + 2) (t.1 • 1)
    rw [smul_one, map_one]
  mul_mem' := by
    rintro φ₁ φ₂ ⟨x₁, hx₁, hH₁, h₁⟩ ⟨x₂, hx₂, hH₂, h₂⟩
    refine ⟨x₁ * x₂, (intCanFixed A d L (M + k + 2) (M + k + 1)).mul_mem hx₁ hx₂,
      fun g => by rw [map_mul, hH₁ g, hH₂ g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e₁ := h₁ (QuotientGroup.mk t)
    have e₂ := h₂ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e₁ e₂ ⊢
    change ((φ₁ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) *
      ((φ₂ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) = _
    rw [e₁, e₂, smul_mul', map_mul]
  zero_mem' := by
    refine ⟨0, (intCanFixed A d L (M + k + 2) (M + k + 1)).zero_mem, fun g => map_zero _,
      fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    rw [kerEvalFun_mk]
    change (0 : Closure) = evalZero A (p := p) (M + k + 2) (t.1 • 0)
    rw [smul_zero, map_zero]
  add_mem' := by
    rintro φ₁ φ₂ ⟨x₁, hx₁, hH₁, h₁⟩ ⟨x₂, hx₂, hH₂, h₂⟩
    refine ⟨x₁ + x₂, (intCanFixed A d L (M + k + 2) (M + k + 1)).add_mem hx₁ hx₂,
      fun g => by rw [map_add, hH₁ g, hH₂ g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e₁ := h₁ (QuotientGroup.mk t)
    have e₂ := h₂ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e₁ e₂ ⊢
    change ((φ₁ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) +
      ((φ₂ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) = _
    rw [e₁, e₂, smul_add, map_add]
  neg_mem' := by
    rintro φ ⟨x, hx, hH, hφ⟩
    refine ⟨-x, (intCanFixed A d L (M + k + 2) (M + k + 1)).neg_mem hx,
      fun g => by rw [map_neg, hH g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e := hφ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e ⊢
    change -((φ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) = _
    rw [e, smul_neg, map_neg]

/-- **Monotonicity** along `[p]^*`. -/
theorem intCanKernelSubring_mono (M k : ℕ) :
    intCanKernelSubring A d L M k ≤ intCanKernelSubring A d L M (k + 1) := by
  rintro φ ⟨x, hx, hH, hφ⟩
  refine ⟨pChartHom A (originBox A) (M + k + 2) x,
    pChart_intCanFixed A d L (M + k + 2) (M + k + 1) hx, fun g => ?_, fun q => ?_⟩
  · exact (fieldChart_pChartHom A (M + k + 2) g.val x).trans
      (congrArg (pChartHom A (originBox A) (M + k + 2)) (hH g))
  · change ((φ (iterDeckHom A d L M k (deckStepHom A d L (M + k) q))).1 : Closure) =
      kerEvalFun A d L (M + k + 1) (pChartHom A (originBox A) (M + k + 2) x) _ q
    rw [hφ (deckStepHom A d L (M + k) q), ← kerEval_pChart]

/-- **Stabilization of the integral canonical step-kernel rings** (Noetherian `G_M → 𝒪_{F_M}`). -/
theorem intCanKernelSubring_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, intCanKernelSubring A d L M k = intCanKernelSubring A d L M k₀ := by
  obtain ⟨M, hbij⟩ := deckStepHom_bijective A d L eq
  have : NumberField (stepField A d L M) := stepField_number A d L eq M
  have : IsNoetherian ℤ (NumberField.RingOfIntegers (stepField A d L M)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : IsNoetherian ℤ
      (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) := isNoetherian_pi
  let chain : ℕ →o Submodule ℤ
      (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) :=
    ⟨fun k => AddSubgroup.toIntSubmodule (intCanKernelSubring A d L M k).toAddSubgroup,
      monotone_nat_of_le_succ fun k _ hφ => intCanKernelSubring_mono A d L M k hφ⟩
  obtain ⟨k₀, hk₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨M, hbij, k₀, fun k hk => SetLike.ext fun φ => ?_⟩
  exact SetLike.ext_iff.mp (hk₀ k hk).symm φ

/-- The augmentation cotangent `I_k / I_k²` of the integral canonical step-kernel ring. -/
abbrev intCanKernelCot (M k : ℕ) :=
  subringCotangent (evalOneRingHom A d L M) (intCanKernelSubring A d L M k)

/-- **Stabilization of the integral canonical step-kernel cotangent modules.** -/
theorem intCanKernelCot_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Nonempty (intCanKernelCot A d L M k ≃+ intCanKernelCot A d L M k₀) ∧
        Nat.card (intCanKernelCot A d L M k) = Nat.card (intCanKernelCot A d L M k₀) := by
  obtain ⟨M, hbij, k₀, hstab⟩ := intCanKernelSubring_stabilizes A d L eq
  refine ⟨M, hbij, k₀, fun k hk => ?_⟩
  let e := subringCotangentEquiv (evalOneRingHom A d L M) (hstab k hk)
  exact ⟨⟨e⟩, Nat.card_congr e.toEquiv⟩

/-- **The integral canonical kernel-evaluation ring** on `G_{M+k}`. -/
def intCanKerImage (M k : ℕ) : Subring (stepDeckGroup A d L (M + k) → Closure) where
  carrier := {f | ∃ x : intCanFixed A d L (M + k + 2) (M + k + 1),
    (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
    (∀ q, f q ∈ (intEmbed A d L M).range) ∧
    kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) x = f}
  one_mem' := ⟨1, fun _ => map_one _, fun _ => Subring.one_mem _, map_one _⟩
  mul_mem' := by
    rintro f₁ f₂ ⟨x₁, hH₁, hv₁, rfl⟩ ⟨x₂, hH₂, hv₂, rfl⟩
    refine ⟨x₁ * x₂, fun g => ?_, fun q => Subring.mul_mem _ (hv₁ q) (hv₂ q), map_mul _ _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 * x₂.1) =
      x₁.1 * x₂.1
    rw [map_mul, hH₁ g, hH₂ g]
  zero_mem' := ⟨0, fun _ => map_zero _, fun _ => Subring.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro f₁ f₂ ⟨x₁, hH₁, hv₁, rfl⟩ ⟨x₂, hH₂, hv₂, rfl⟩
    refine ⟨x₁ + x₂, fun g => ?_, fun q => Subring.add_mem _ (hv₁ q) (hv₂ q), map_add _ _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 + x₂.1) =
      x₁.1 + x₂.1
    rw [map_add, hH₁ g, hH₂ g]
  neg_mem' := by
    rintro f ⟨x, hH, hv, rfl⟩
    refine ⟨-x, fun g => ?_, fun q => Subring.neg_mem _ (hv q), map_neg _ _⟩
    change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (-x.1) = -x.1
    rw [map_neg, hH g]

/-- The augmentation cotangent of `intCanKerImage M k` at `1 ∈ G_{M+k}`. -/
abbrev intCanKerCot (M k : ℕ) :=
  subringCotangent (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k)

theorem intCanKerEval_one (n : ℕ) (x : intCanFixed A d L (n + 2) (n + 1)) :
    kerEval A d L n (intCanRing A d L (n + 2)) x 1 = evalZero A (p := p) (n + 2) x.1 := by
  change kerEvalFun A d L n x.1 x.2.2 (QuotientGroup.mk 1) = _
  rw [kerEvalFun_mk]
  exact congrArg _ (one_smul _ _)

theorem iterPull_mem_intCan (M k : ℕ) {φ} (hφ : φ ∈ intCanKernelSubring A d L M k) :
    iterPull A d L M k φ ∈ intCanKerImage A d L M k := by
  obtain ⟨x, hx, hH, h⟩ := hφ
  refine ⟨⟨x, hx⟩, hH, fun q => ⟨φ (iterDeckHom A d L M k q), rfl⟩, funext fun q => ?_⟩
  rw [iterPull_apply, h q]
  rfl

/-- Pull-up along `iterDeckHom`: `intCanKernelSubring M k →+* intCanKerImage M k`. -/
def intCanKernelToInt (M k : ℕ) : intCanKernelSubring A d L M k →+* intCanKerImage A d L M k :=
  (iterPull A d L M k).restrict _ _ fun _ hφ => iterPull_mem_intCan A d L M k hφ

theorem intCanKernelToInt_injective (M k : ℕ) :
    Function.Injective (intCanKernelToInt A d L M k) := by
  intro φ ψ h
  apply Subtype.ext
  funext q
  obtain ⟨q', rfl⟩ := iterDeckHom_surjective A d L M k q
  exact intEmbed_injective A d L M (congrFun (congrArg Subtype.val h) q')

theorem intCanKernelToInt_surjective (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    Function.Surjective (intCanKernelToInt A d L M k) := by
  rintro ⟨_, x, hH, hv, rfl⟩
  choose a ha using fun q => hv q
  refine ⟨⟨fun q => a ((Equiv.ofBijective _ hb).symm q), x.1, x.2, hH, fun q => ?_⟩, ?_⟩
  · change intEmbed A d L M (a ((Equiv.ofBijective _ hb).symm (iterDeckHom A d L M k q))) =
      kerEvalFun A d L (M + k) x.1 (fun t ht => x.2.2 t ht) q
    rw [Equiv.ofBijective_symm_apply_apply, ha q]
    rfl
  · apply Subtype.ext
    funext q
    change intEmbed A d L M (a ((Equiv.ofBijective _ hb).symm (iterDeckHom A d L M k q))) = _
    rw [Equiv.ofBijective_symm_apply_apply, ha q]

/-- **`intCanKernelSubring M k ≃+* intCanKerImage M k`** once `iterDeckHom` is bijective. -/
def intCanKernelEquiv (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    intCanKernelSubring A d L M k ≃+* intCanKerImage A d L M k :=
  RingEquiv.ofBijective (intCanKernelToInt A d L M k)
    ⟨intCanKernelToInt_injective A d L M k, intCanKernelToInt_surjective A d L M k hb⟩

theorem intCanKernelToInt_aug_iff (M k : ℕ) (φ : intCanKernelSubring A d L M k) :
    kerEvalOne A d L (M + k)
        (intCanKernelToInt A d L M k φ : stepDeckGroup A d L (M + k) → Closure) = 0 ↔
      evalOneRingHom A d L M (φ : stepDeckGroup A d L M →
        NumberField.RingOfIntegers (stepField A d L M)) = 0 := by
  change intEmbed A d L M (φ.1 (iterDeckHom A d L M k 1)) = 0 ↔ φ.1 1 = 0
  rw [map_one]
  exact (intEmbed_injective A d L M).eq_iff' (map_zero _)

/-- **`intCanKernelCot M k ≃+ intCanKerCot M k`** once `iterDeckHom` is bijective. -/
def intCanKernelCotEquiv (M k : ℕ) (hb : Function.Bijective (iterDeckHom A d L M k)) :
    intCanKernelCot A d L M k ≃+ intCanKerCot A d L M k :=
  subringCotEquiv _ _ _ _ (intCanKernelEquiv A d L M k hb) (intCanKernelToInt_aug_iff A d L M k)

end IntCanKernel

section IntDescendedRep
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- Pairs whose chart coordinate is an `HG`-invariant element of `intCanFixed (M+k+2) (M+k+1)`
vanishing at `0` with `𝒪_{F_M}`-integral kernel values. -/
def intCanChartVan (M k : ℕ) :
    AddSubgroup (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) where
  carrier := {z | ∃ x : intCanFixed A d L (M + k + 2) (M + k + 1), x.1 = z.2 ∧
    (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
    (∀ q, kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) x q ∈ (intEmbed A d L M).range) ∧
    evalZero A (p := p) (M + k + 2) x.1 = 0}
  zero_mem' := ⟨0, rfl, fun _ => map_zero _, fun q => by
    rw [map_zero]; exact Subring.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro z₁ z₂ ⟨x₁, e₁, hH₁, hv₁, h₁⟩ ⟨x₂, e₂, hH₂, hv₂, h₂⟩
    refine ⟨x₁ + x₂, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change x₁.1 + x₂.1 = z₁.2 + z₂.2
      rw [e₁, e₂]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (x₁.1 + x₂.1) =
        x₁.1 + x₂.1
      rw [map_add, hH₁ g, hH₂ g]
    · rw [map_add]; exact Subring.add_mem _ (hv₁ q) (hv₂ q)
    · change evalZero A (p := p) (M + k + 2) (x₁.1 + x₂.1) = 0
      rw [map_add, h₁, h₂, add_zero]
  neg_mem' := by
    rintro z ⟨x, e, hH, hv, h⟩
    refine ⟨-x, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change -x.1 = -z.2
      rw [e]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (-x.1) = -x.1
      rw [map_neg, hH g]
    · rw [map_neg]; exact Subring.neg_mem _ (hv q)
    · change evalZero A (p := p) (M + k + 2) (-x.1) = 0
      rw [map_neg, h, neg_zero]

theorem intCanChartVan_fixed (M k : ℕ) (z : intCanChartVan A d L M k) :
    z.1.2 ∈ intCanFixed A d L (M + k + 2) (M + k + 1) := by
  obtain ⟨x, e, -⟩ := z.2
  exact e ▸ x.2

/-- The chart coordinate of an element of `intCanChartVan`. -/
def intCanChartSnd (M k : ℕ) :
    intCanChartVan A d L M k →+ intCanFixed A d L (M + k + 2) (M + k + 1) :=
  ((AddMonoidHom.snd _ _).comp (intCanChartVan A d L M k).subtype).codRestrict
    (intCanFixed A d L (M + k + 2) (M + k + 1)).toAddSubgroup (intCanChartVan_fixed A d L M k)

theorem intCanChartSnd_eq (M k : ℕ) (z : intCanChartVan A d L M k) :
    ∃ x : intCanFixed A d L (M + k + 2) (M + k + 1), x = intCanChartSnd A d L M k z ∧
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1) ∧
      (∀ q, kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) x q ∈
        (intEmbed A d L M).range) ∧
      evalZero A (p := p) (M + k + 2) x.1 = 0 := by
  obtain ⟨x, e, hH, hv, h0⟩ := z.2
  exact ⟨x, Subtype.ext e, hH, hv, h0⟩

theorem intCanChart_mem (M k : ℕ) (z : intCanChartVan A d L M k) :
    kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) (intCanChartSnd A d L M k z) ∈
      intCanKerImage A d L M k := by
  obtain ⟨x, e, hH, hv, -⟩ := intCanChartSnd_eq A d L M k z
  exact ⟨x, hH, fun q => e ▸ hv q, by rw [e]⟩

/-- Kernel evaluation of integral pairs, landing in `intCanKerImage M k`. -/
def intCanChartEval (M k : ℕ) : intCanChartVan A d L M k →+ intCanKerImage A d L M k :=
  ((kerEval A d L (M + k) (intCanRing A d L (M + k + 2))).toAddMonoidHom.comp
    (intCanChartSnd A d L M k)).codRestrict (intCanKerImage A d L M k).toAddSubgroup
    (intCanChart_mem A d L M k)

theorem intCanChartEval_aug (M k : ℕ) (z : intCanChartVan A d L M k) :
    intCanChartEval A d L M k z ∈
      subringAugIdeal (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k) := by
  obtain ⟨x, e, -, -, h0⟩ := intCanChartSnd_eq A d L M k z
  change kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) (intCanChartSnd A d L M k z) 1 = 0
  rw [← e, intCanKerEval_one]
  exact h0

/-- **Integral descended representatives** at `0 ∈ D_{M+k+1}`: the germ of the descended section
of an `HG`-invariant `x ∈ intCanFixed (M+k+2) (M+k+1)` vanishing at `0` with `𝒪_{F_M}`-integral
kernel values, paired with `x`. -/
def intDescRep (M k : ℕ) :
    Set (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) :=
  {z | ∃ (x : intCanFixed A d L (M + k + 2) (M + k + 1))
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x.1 = x.1),
    (∀ q, kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) x q ∈ (intEmbed A d L M).range) ∧
    evalZero A (p := p) (M + k + 2) x.1 = 0 ∧
    z = (((arithObject A d L (M + k + 1)).left.presheaf.germ (stepOpen A d L (M + k)) _
      (identity_mem_stepOpen A d L (M + k))).hom
        (stepDescend A d L (M + k) x.1 (fun g hg => x.2.2 g hg) hH), x.1)}

def intDescRepProd (M k : ℕ) :
    Set (identityStalk L (arithObject A d L (M + k + 1)) ×
      levelRing A (originBox A) (p := p) (M + k + 2)) :=
  {z | ∃ a ∈ intDescRep A d L M k, ∃ b ∈ intDescRep A d L M k, z = a * b}

def intDescIdeal (M k : ℕ) :=
  AddSubgroup.closure (intDescRep A d L M k ∪ intDescRepProd A d L M k)
def intDescSq (M k : ℕ) := AddSubgroup.closure (intDescRepProd A d L M k)

theorem intDescSq_le (M k : ℕ) : intDescSq A d L M k ≤ intDescIdeal A d L M k :=
  AddSubgroup.closure_mono Set.subset_union_right

/-- The integral descended-representative cotangent module. -/
abbrev intDescCot (M k : ℕ) :=
  intDescIdeal A d L M k ⧸ (intDescSq A d L M k).addSubgroupOf (intDescIdeal A d L M k)

/-- **Integral descended germs vanish at `0`.** -/
theorem intDescRep_eval (M k : ℕ) {z} (hz : z ∈ intDescRep A d L M k) :
    stalkEval L _ z.1 = 0 := by
  obtain ⟨x, hH, -, h0, rfl⟩ := hz
  exact Subtype.ext ((stepDescend_eval A d L (M + k) x.1 _ hH).trans h0)

theorem intDescRep_mem_van (M k : ℕ) {z} (hz : z ∈ intDescRep A d L M k) :
    z ∈ intCanChartVan A d L M k := by
  obtain ⟨x, hH, hv, h0, rfl⟩ := hz
  exact ⟨x, rfl, hH, hv, h0⟩

theorem intDescIdeal_le_van (M k : ℕ) :
    intDescIdeal A d L M k ≤ intCanChartVan A d L M k := by
  rw [intDescIdeal, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact intDescRep_mem_van A d L M k hz
  · obtain ⟨xa, ea, hHa, hva, ha0⟩ := intDescRep_mem_van A d L M k ha
    obtain ⟨xb, eb, hHb, hvb, hb0⟩ := intDescRep_mem_van A d L M k hb
    refine ⟨xa * xb, ?_, fun g => ?_, fun q => ?_, ?_⟩
    · change xa.1 * xb.1 = a.2 * b.2
      rw [ea, eb]
    · change (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom (xa.1 * xb.1) =
        xa.1 * xb.1
      rw [map_mul, hHa g, hHb g]
    · rw [map_mul]; exact Subring.mul_mem _ (hva q) (hvb q)
    · change evalZero A (p := p) (M + k + 2) (xa.1 * xb.1) = 0
      rw [map_mul, ha0, zero_mul]

/-- Integral descended representatives to the augmentation ideal of `intCanKerImage M k`. -/
def intDescToKer (M k : ℕ) :
    intDescIdeal A d L M k →+
      subringAugIdeal (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k) :=
  ((intCanChartEval A d L M k).codRestrict
      (subringAugIdeal (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k)).toAddSubgroup
      (intCanChartEval_aug A d L M k)).comp
    (AddSubgroup.inclusion (intDescIdeal_le_van A d L M k))

theorem intDescToKer_val (M k : ℕ) (z : intDescIdeal A d L M k)
    (hz : z.1.2 ∈ intCanFixed A d L (M + k + 2) (M + k + 1)) :
    ((intDescToKer A d L M k z : intCanKerImage A d L M k) :
        stepDeckGroup A d L (M + k) → Closure) =
      kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) ⟨z.1.2, hz⟩ := rfl

theorem intDescRep_snd_mem (M k : ℕ) {a} (ha : a ∈ intDescRep A d L M k) :
    a.2 ∈ intCanFixed A d L (M + k + 2) (M + k + 1) := by
  obtain ⟨x, -, -, -, rfl⟩ := ha
  exact x.2

theorem intDescToKer_mul (M k : ℕ) {a b} (ha : a ∈ intDescRep A d L M k)
    (hb : b ∈ intDescRep A d L M k) :
    ((intDescToKer A d L M k
        ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ :
          intCanKerImage A d L M k)) =
      (intDescToKer A d L M k ⟨a, AddSubgroup.subset_closure (Or.inl ha)⟩ :
          intCanKerImage A d L M k) *
        (intDescToKer A d L M k ⟨b, AddSubgroup.subset_closure (Or.inl hb)⟩ :
          intCanKerImage A d L M k) := by
  have hca := intDescRep_snd_mem A d L M k ha
  have hcb := intDescRep_snd_mem A d L M k hb
  apply Subtype.ext
  rw [intDescToKer_val _ _ _ _ _ _
      ((intCanFixed A d L (M + k + 2) (M + k + 1)).mul_mem hca hcb),
    Subring.coe_mul, intDescToKer_val _ _ _ _ _ _ hca, intDescToKer_val _ _ _ _ _ _ hcb]
  exact map_mul (kerEval A d L (M + k) (intCanRing A d L (M + k + 2))) ⟨a.2, hca⟩ ⟨b.2, hcb⟩

/-- **The integral descended-representative cotangent maps to `intCanKerCot M k`.** -/
def intDescCotToInt (M k : ℕ) : intDescCot A d L M k →+ intCanKerCot A d L M k :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (intDescToKer A d L M k)) (by
    have hle : intDescSq A d L M k ≤
        (((Submodule.comap (subringAugIdeal (kerEvalOne A d L (M + k))
          (intCanKerImage A d L M k)).subtype
          (subringAugIdeal (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k) ^ 2)).toAddSubgroup.comap
          (intDescToKer A d L M k)).map (intDescIdeal A d L M k).subtype) := by
      rw [intDescSq, AddSubgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩, ?_, rfl⟩
      change ((intDescToKer A d L M k
        ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ :
          intCanKerImage A d L M k)) ∈
          subringAugIdeal (kerEvalOne A d L (M + k)) (intCanKerImage A d L M k) ^ 2
      rw [intDescToKer_mul A d L M k ha hb, pow_two]
      exact Ideal.mul_mem_mul (intDescToKer A d L M k _).2 (intDescToKer A d L M k _).2
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hle hz
    have : w = z := Subtype.ext hwz
    subst this
    rw [AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff (intDescToKer A d L M k w)).mpr hw)

theorem intDescCotToInt_mk (M k : ℕ) (z : intDescIdeal A d L M k) :
    intDescCotToInt A d L M k (QuotientAddGroup.mk z) =
      Submodule.Quotient.mk (intDescToKer A d L M k z) := rfl

/-- **Every augmentation class of `intCanKerImage M k` comes from a descended section.** -/
theorem intDescCotToInt_surjective (M k : ℕ) :
    Function.Surjective (intDescCotToInt A d L M k) := by
  intro w
  obtain ⟨⟨⟨f, x, hH, hv, rfl⟩, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hf' : kerEval A d L (M + k) (intCanRing A d L (M + k + 2)) x 1 = 0 := hf
  have h0 : evalZero A (p := p) (M + k + 2) x.1 = 0 :=
    (intCanKerEval_one A d L (M + k) x).symm.trans hf'
  refine ⟨QuotientAddGroup.mk ⟨_, AddSubgroup.subset_closure (Or.inl ⟨x, hH, hv, h0, rfl⟩)⟩, ?_⟩
  rw [intDescCotToInt_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext rfl))

/-- **Integral descended sections reach the stabilizing integral step-kernel cotangent.** -/
theorem intDescCot_kernel_surjective (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, ∃ hb : ∀ k, Function.Bijective (iterDeckHom A d L M k),
      (∀ k, Function.Surjective ((intCanKernelCotEquiv A d L M k (hb k)).symm.toAddMonoidHom.comp
        (intDescCotToInt A d L M k))) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        Nat.card (intCanKernelCot A d L M k) = Nat.card (intCanKernelCot A d L M k₀) := by
  obtain ⟨M, hbij, k₀, hk₀⟩ := intCanKernelCot_stabilizes A d L eq
  exact ⟨M, iterDeckHom_bijective A d L M hbij, fun k =>
    (intCanKernelCotEquiv A d L M k _).symm.surjective.comp (intDescCotToInt_surjective A d L M k),
    k₀, fun k hk => (hk₀ k hk).2⟩

end IntDescendedRep

section IntDescendedDiff
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

theorem ldiff_intDescSq (M k : ℕ) {z} (hz : z ∈ intDescSq A d L M k) :
    ldiff A d L eq (M + k + 1) z.1 = 0 := by
  have : intDescSq A d L M k ≤
      ((ldiff A d L eq (M + k + 1)).comp (AddMonoidHom.fst _ _)).ker := by
    rw [intDescSq, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ldiff_mul_vanish A d L eq (M + k + 1) (intDescRep_eval A d L M k ha)
      (intDescRep_eval A d L M k hb)
  exact this hz

/-- **The descended differential** on the integral descended-representative cotangent. -/
def intDescLdiff (M k : ℕ) :
    intDescCot A d L M k →+
      Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  QuotientAddGroup.lift _
    ((ldiff A d L eq (M + k + 1)).comp
      ((AddMonoidHom.fst _ _).comp (intDescIdeal A d L M k).subtype))
    (fun _ hz => ldiff_intDescSq A d L eq M k hz)

theorem intDescLdiff_mk (M k : ℕ) (z : intDescIdeal A d L M k) :
    intDescLdiff A d L eq M k (QuotientAddGroup.mk z) = ldiff A d L eq (M + k + 1) z.1.1 := rfl

end IntDescendedDiff

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

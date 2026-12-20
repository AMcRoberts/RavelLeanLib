/- Ravel Project, various models
**Connected-kernel division and the kernel cotangent sequence.**

One-variable formal group over a complete local ring `A`, kernel cut out by a distinguished
polynomial `P` with `P(0) = 0` (e.g. `[p](X) = (1+X)^p - 1` for `μ_p`, where `P'(0) = p`).

* `exists_distinguished_mod`: every `x ∈ A⟦X⟧` is `P * q + r` with `r ∈ A[X]`, `deg r < deg P`
  (through `A⟦X⟧ ⧸ (P) ≃ A[X] ⧸ (P)`).
* `kernel_division`: if `x` vanishes at `deg P` distinct kernel points (ring evaluations
  `A⟦X⟧ → Ω` into a domain, `A ↪ Ω`), then `x = P * q` with `q ∈ A⟦X⟧` — **integrally**.
* `coeff_one_mem_of_kernel_vanish`: hence `x'(0) = P'(0) q(0) ∈ P'(0) A`. For connected kernels
  this is the divisibility by `p` that no trace/pairing argument gives.
* `mem_span_sup_sq_iff`: converse at the cotangent level: for `x(0) = 0`,
  `x ∈ (P) + (X)^2 ↔ x'(0) ∈ P'(0) A`, i.e. the kernel cotangent `(X)/((X)^2 + (P))` is
  `A / P'(0)`, the step quotient of the differential lattices.
* `mem_map_sup_sq_iff` (any dimension): for an augmented `O`-algebra map `φ : R → S`
  (`φ(I_R) ⊆ I_S`, `S = O + I_S`), `x ∈ φ(I_R) S + I_S^2 ↔ x ≡ φ(y) mod I_S^2` for some
  `y ∈ I_R`: the cotangent of the formal kernel `S ⧸ φ(I_R) S` is `coker(I_R/I_R^2 → I_S/I_S^2)`.
-/
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section

section KernelDivision
open PowerSeries Polynomial IsLocalRing
variable {A : Type*} [CommRing A] {I : Ideal A} {P : A[X]}

theorem exists_distinguished_mod [Nontrivial A] (H : P.IsDistinguishedAt I) [IsAdicComplete I A] (x : A⟦X⟧) :
    ∃ r : A[X], r.degree < P.degree ∧ ∃ q : A⟦X⟧, x = (P : A⟦X⟧) * q + (r : A⟦X⟧) := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (H.algEquivQuotient.symm (Ideal.Quotient.mk _ x))
  have hx : Ideal.Quotient.mk (Ideal.span {(P : A⟦X⟧)}) (f : A⟦X⟧) = Ideal.Quotient.mk _ x := by
    have := congrArg H.algEquivQuotient hf
    rwa [AlgEquiv.apply_symm_apply] at this
  refine ⟨f %ₘ P, Polynomial.degree_modByMonic_lt f H.monic, ?_⟩
  have hdiv : (f : A⟦X⟧) = (P : A⟦X⟧) * ((f /ₘ P : A[X]) : A⟦X⟧) + ((f %ₘ P : A[X]) : A⟦X⟧) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_add, add_comm, Polynomial.modByMonic_add_div f P]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨((f /ₘ P : A[X]) : A⟦X⟧) - c, by linear_combination hdiv + hc⟩

/-- A ring evaluation `A⟦X⟧ → Ω` restricted to polynomials is polynomial evaluation. -/
theorem ev_coe_poly {Ω : Type*} [CommRing Ω] (φ : A →+* Ω) (ev : A⟦X⟧ →+* Ω)
    (hC : ∀ a, ev (PowerSeries.C a) = φ a) (r : A[X]) :
    ev (r : A⟦X⟧) = (r.map φ).eval (ev PowerSeries.X) := by
  have h : ev.comp (Polynomial.coeToPowerSeries.ringHom (R := A)) =
      (Polynomial.evalRingHom (ev PowerSeries.X)).comp (Polynomial.mapRingHom φ) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [Polynomial.coeToPowerSeries.ringHom, hC]
    · simp [Polynomial.coeToPowerSeries.ringHom]
  exact congrArg (fun F : A[X] →+* Ω => F r) h

/-- **Integral division by a connected kernel.** If `x ∈ A⟦X⟧` vanishes at `deg P` distinct
kernel points `α ∈ s` (ring evaluations `ev α` with `ev α X = α`, over an injective
`φ : A → Ω`, `Ω` a domain), then `x = P * q` with `q ∈ A⟦X⟧`. -/
theorem kernel_division [Nontrivial A] {Ω : Type*} [CommRing Ω] [IsDomain Ω] (H : P.IsDistinguishedAt I)
    [IsAdicComplete I A] (φ : A →+* Ω) (hφ : Function.Injective φ) (s : Finset Ω)
    (hs : s.card = P.natDegree) (ev : Ω → A⟦X⟧ →+* Ω)
    (hC : ∀ α ∈ s, ∀ a, ev α (PowerSeries.C a) = φ a) (hX : ∀ α ∈ s, ev α PowerSeries.X = α)
    (hP : ∀ α ∈ s, ev α (P : A⟦X⟧) = 0) {x : A⟦X⟧} (hx : ∀ α ∈ s, ev α x = 0) :
    ∃ q : A⟦X⟧, x = (P : A⟦X⟧) * q := by
  obtain ⟨r, hr, q, hxq⟩ := exists_distinguished_mod H x
  have hroot : ∀ α ∈ s, (r.map φ).eval α = 0 := fun α hα => by
    have h := hx α hα
    rw [hxq, map_add, map_mul, hP α hα, zero_mul, zero_add, ev_coe_poly φ (ev α) (hC α hα),
      hX α hα] at h
    exact h
  have hr0 : r = 0 := by
    by_contra hne
    have hlt : r.natDegree < P.natDegree := Polynomial.natDegree_lt_natDegree hne hr
    have hm : r.map φ = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s hroot
      ((Polynomial.natDegree_map_le).trans_lt (hs ▸ hlt))
    exact hne (Polynomial.map_injective φ hφ (by rw [hm, Polynomial.map_zero]))
  exact ⟨q, by rw [hxq, hr0, Polynomial.coe_zero, add_zero]⟩

theorem coeff_one_mul_of_coeff_zero {f q : A⟦X⟧} (hf : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff 1 (f * q) = PowerSeries.coeff 1 f * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [hf]

/-- **Link 2 in one variable.** A function vanishing on the connected kernel has
`x'(0) ∈ P'(0) A` (for `μ_p`: `∈ p A`). -/
theorem coeff_one_mem_of_kernel_vanish [Nontrivial A] {Ω : Type*} [CommRing Ω] [IsDomain Ω]
    (H : P.IsDistinguishedAt I) [IsAdicComplete I A] (hP0 : P.coeff 0 = 0) (φ : A →+* Ω)
    (hφ : Function.Injective φ) (s : Finset Ω) (hs : s.card = P.natDegree) (ev : Ω → A⟦X⟧ →+* Ω)
    (hC : ∀ α ∈ s, ∀ a, ev α (PowerSeries.C a) = φ a) (hX : ∀ α ∈ s, ev α PowerSeries.X = α)
    (hP : ∀ α ∈ s, ev α (P : A⟦X⟧) = 0) {x : A⟦X⟧} (hx : ∀ α ∈ s, ev α x = 0) :
    PowerSeries.coeff 1 x ∈ Ideal.span {P.coeff 1} := by
  obtain ⟨q, rfl⟩ := kernel_division H φ hφ s hs ev hC hX hP hx
  rw [coeff_one_mul_of_coeff_zero (by rw [Polynomial.coeff_coe]; exact hP0),
    Polynomial.coeff_coe]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- **Converse (kernel cotangent).** For `x(0) = 0`: `x ∈ (P) + (X)^2 ↔ x'(0) ∈ P'(0) A`. -/
theorem mem_span_sup_sq_iff (hP0 : P.coeff 0 = 0) {x : A⟦X⟧} (hx0 : PowerSeries.coeff 0 x = 0) :
    x ∈ Ideal.span {(P : A⟦X⟧)} ⊔ Ideal.span {PowerSeries.X} ^ 2 ↔
      PowerSeries.coeff 1 x ∈ Ideal.span {P.coeff 1} := by
  have hPc : PowerSeries.coeff 0 (P : A⟦X⟧) = 0 := by rw [Polynomial.coeff_coe]; exact hP0
  rw [Ideal.span_singleton_pow]
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hz1 : PowerSeries.coeff 1 (w * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow', if_neg (by norm_num)]
    rw [map_add, hz1, add_zero, mul_comm, coeff_one_mul_of_coeff_zero hPc, Polynomial.coeff_coe]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · intro h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h
    have hdvd : PowerSeries.X ^ 2 ∣ x - (P : A⟦X⟧) * PowerSeries.C a := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      match m, hm with
      | 0, _ =>
        rw [map_sub, hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPc, zero_mul, sub_zero]
      | 1, _ =>
        rw [map_sub, coeff_one_mul_of_coeff_zero hPc, Polynomial.coeff_coe,
          PowerSeries.coeff_zero_C, ← ha, mul_comm, sub_self]
    obtain ⟨w, hw⟩ := hdvd
    refine Submodule.mem_sup.mpr ⟨(P : A⟦X⟧) * PowerSeries.C a,
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), PowerSeries.X ^ 2 * w,
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), by rw [← hw]; ring⟩

end KernelDivision

section AugmentedCotangent
variable {O R S : Type*} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]

/-- **Kernel cotangent sequence** (any dimension): for an augmented `O`-algebra map
`φ : R → S` with `φ(I_R) ⊆ I_S` and `S = O + I_S`,
`φ(I_R) S + I_S^2 = φ(I_R) + I_S^2`. -/
theorem mem_map_sup_sq_iff (φ : R →ₐ[O] S) (IR : Ideal R) (IS : Ideal S)
    (hmap : ∀ y ∈ IR, φ y ∈ IS) (haug : ∀ s : S, ∃ c : O, s - algebraMap O S c ∈ IS) {x : S} :
    x ∈ IR.map φ ⊔ IS ^ 2 ↔ ∃ y ∈ IR, x - φ y ∈ IS ^ 2 := by
  constructor
  · intro h
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp h
    have key : ∀ u ∈ IR.map φ, ∃ y ∈ IR, u - φ y ∈ IS ^ 2 := by
      intro u hu
      rw [Ideal.map, Ideal.span] at hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, hy, rfl⟩ := hv
        exact ⟨y, hy, by rw [sub_self]; exact Submodule.zero_mem _⟩
      | zero => exact ⟨0, IR.zero_mem, by rw [map_zero, sub_self]; exact Submodule.zero_mem _⟩
      | add a b _ _ ha hb =>
        obtain ⟨y₁, hy₁, h₁⟩ := ha
        obtain ⟨y₂, hy₂, h₂⟩ := hb
        exact ⟨y₁ + y₂, IR.add_mem hy₁ hy₂, by
          rw [map_add, show a + b - (φ y₁ + φ y₂) = (a - φ y₁) + (b - φ y₂) by ring]
          exact Submodule.add_mem _ h₁ h₂⟩
      | smul s a _ ha =>
        obtain ⟨y, hy, h⟩ := ha
        obtain ⟨c, hc⟩ := haug s
        have hyc : c • y ∈ IR := by
          rw [Algebra.smul_def]; exact IR.mul_mem_left _ hy
        have haIS : a ∈ IS := by
          have h2 : a - φ y ∈ IS := Ideal.pow_le_self two_ne_zero h
          simpa using IS.add_mem h2 (hmap y hy)
        refine ⟨c • y, hyc, ?_⟩
        rw [map_smul, smul_eq_mul, Algebra.smul_def,
          show s * a - algebraMap O S c * φ y =
            algebraMap O S c * (a - φ y) + (s - algebraMap O S c) * a by ring]
        refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ h) ?_
        rw [pow_two]
        exact Ideal.mul_mem_mul hc haIS
    obtain ⟨y, hy, h⟩ := key u hu
    exact ⟨y, hy, by
      rw [show u + w - φ y = (u - φ y) + w by ring]; exact Submodule.add_mem _ h hw⟩
  · rintro ⟨y, hy, h⟩
    rw [show x = φ y + (x - φ y) by ring]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hy) h

end AugmentedCotangent

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

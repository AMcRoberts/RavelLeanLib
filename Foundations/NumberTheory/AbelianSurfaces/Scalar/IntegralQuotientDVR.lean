/- Ravel Project, various models
**Complete DVR instantiation (`v.adicCompletionIntegers K`) and formal step-cotangent stabilization.**

* `adicInt_completeSpace`, `adicInt_isLinearTopology`, `adicInt_charZero`: topological and
  characteristic-zero instances on `v.adicCompletionIntegers K` matching `IntFGL.quotient_subgroup_dvr`.
* `IntFGL.quotient_subgroup_adicInt`, `IntFGL.quotient_step_adicInt`: direct instantiation of
  finite `p`-subgroup quotients and tower steps on `𝒪_v = v.adicCompletionIntegers K`.
* `exists_arith_intFGL_adicInt`: base change of `D_0`'s integral formal group law from `𝒪_L` to `𝒪_v`.
* `evalAugIdeal`, `evalAugCot`, `cotangentEquiv_evalAugCot`: identification of the step cotangent
  `I_X ⧸ (I_ψ ⊔ ord 2)` (and hence `dΓ_n(A^g) ⧸ dΓ_{n+1}(A^g)`) with the augmentation cotangent
  `I_S ⧸ I_S^2` of the step-kernel evaluation subalgebra `S = (evalB).range ⊆ (P → A)`.
* `evalAugCot_congr_of_equiv`: an equivalence of pointed evaluation subalgebras induces an
  `A`-linear isomorphism (hence equal cardinality) on augmentation cotangents, closing formal
  step-cotangent stabilization.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFGLBaseChange
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalPowerSeries
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology IsLocalRing IsDedekindDomain

section AdicIntInstances
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

instance adicInt_completeSpace : CompleteSpace (v.adicCompletionIntegers K) :=
  (show IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) from
    Valued.isClosed_integer _).completeSpace_coe

instance adicInt_isLinearTopology :
    IsLinearTopology (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) :=
  IsLinearTopology.mk_of_hasBasis' _ (adicInt_isAdic v).hasBasis_nhds_zero
    (fun _ _ _ h => Ideal.mul_mem_left _ _ h)

instance adicInt_charZero [CharZero K] : CharZero (v.adicCompletionIntegers K) := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact ⟨fun a b h => Nat.cast_injective (R := v.adicCompletion K)
    (by simpa only [SubringClass.coe_natCast] using congrArg Subtype.val h)⟩

end AdicIntInstances

section AdicIntQuotient
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The maximal ideal of `v.adicCompletionIntegers K` as a `TopNilIdeal`. -/
def adicMaxTopNil : TopNilIdeal (v.adicCompletionIntegers K) :=
  maxTopNil (adicInt_isAdic v)

theorem adicMaxTopNil_I :
    (adicMaxTopNil (K := K) v).I = maximalIdeal (v.adicCompletionIntegers K) := rfl

namespace IntFGL

/-- **Quotients by finite `p`-subgroups over `𝒪_v = v.adicCompletionIntegers K`.** -/
theorem quotient_subgroup_adicInt {p : ℕ} (hp : p.Prime) (n : ℕ)
    (G : IntFGL (v.adicCompletionIntegers K) σ)
    (H : AddSubgroup (G.Pt (adicMaxTopNil (K := K) v))) (hH : Nat.card H = p ^ n) :
    ∃ (Γ : σ → MvPowerSeries σ (v.adicCompletionIntegers K))
      (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
      (G' : IntFGL (v.adicCompletionIntegers K) σ)
      (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i)),
      (G.ptHom (adicMaxTopNil (K := K) v) hΓ0 G' hstar).ker = H ∧
      Function.Injective (MvPowerSeries.subst Γ :
        MvPowerSeries σ (v.adicCompletionIntegers K) →
          MvPowerSeries σ (v.adicCompletionIntegers K)) ∧
      (∀ f : MvPowerSeries σ (v.adicCompletionIntegers K),
        (∀ s ∈ H, G.trans (adicMaxTopNil (K := K) v) s.2 f = f) ↔
          ∃ r : MvPowerSeries σ (v.adicCompletionIntegers K), f = MvPowerSeries.subst Γ r) ∧
      Function.Injective (jacMap Γ) ∧
      ∃ b : Fin (p ^ n) → MvPowerSeries σ (v.adicCompletionIntegers K), Function.Bijective
        (fun r : Fin (p ^ n) → MvPowerSeries σ (v.adicCompletionIntegers K) =>
          ∑ k, MvPowerSeries.subst Γ (r k) * b k) :=
  quotient_subgroup_dvr (adicInt_isAdic v) (adicMaxTopNil (K := K) v) hp n G H hH

/-- **Tower step over `𝒪_v = v.adicCompletionIntegers K`** for nested finite `p`-subgroups
`H_n ≤ H_{n+1} ⊆ G(𝔪_v)` of orders `p^e` and `p^(e+m)`. -/
theorem quotient_step_adicInt {p : ℕ} (hp : p.Prime) {e m : ℕ}
    (G Gn : IntFGL (v.adicCompletionIntegers K) σ)
    {Γ : σ → MvPowerSeries σ (v.adicCompletionIntegers K)} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (Gn.F i) = MvPowerSeries.subst G.F (Γ i))
    {Hn Hn1 : AddSubgroup (G.Pt (adicMaxTopNil (K := K) v))} (hle : Hn ≤ Hn1)
    (hkerH : (G.ptHom (adicMaxTopNil (K := K) v) hΓ0 Gn hstar).ker = Hn)
    (hinj : Function.Injective (MvPowerSeries.subst Γ :
      MvPowerSeries σ (v.adicCompletionIntegers K) → MvPowerSeries σ (v.adicCompletionIntegers K)))
    (hinv : ∀ f : MvPowerSeries σ (v.adicCompletionIntegers K),
      (∀ s ∈ Hn, G.trans (adicMaxTopNil (K := K) v) s.2 f = f) ↔
        ∃ r : MvPowerSeries σ (v.adicCompletionIntegers K), f = MvPowerSeries.subst Γ r)
    (hjac : Function.Injective (jacMap Γ))
    (hcn : Nat.card Hn = p ^ e) (hcn1 : Nat.card Hn1 = p ^ (e + m)) :
    ∃ (ψ : σ → MvPowerSeries σ (v.adicCompletionIntegers K))
      (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
      (Gn1 : IntFGL (v.adicCompletionIntegers K) σ)
      (hstarψ : ∀ i, MvPowerSeries.subst (twoPt ψ) (Gn1.F i) = MvPowerSeries.subst Gn.F (ψ i))
      (b : Fin (p ^ m) → MvPowerSeries σ (v.adicCompletionIntegers K)),
      (Gn.ptHom (adicMaxTopNil (K := K) v) hψ0 Gn1 hstarψ).ker =
        Hn1.map (G.ptHom (adicMaxTopNil (K := K) v) hΓ0 Gn hstar) ∧
      Function.Bijective (fun r : Fin (p ^ m) → MvPowerSeries σ (v.adicCompletionIntegers K) =>
        ∑ k, MvPowerSeries.subst ψ (r k) * b k) ∧
      (G.ptHom (adicMaxTopNil (K := K) v) (constantCoeff_subst_comp hΓ0 hψ0) Gn1
        (hstar_comp hΓ0 hψ0 hstar hstarψ)).ker = Hn1 ∧
      Function.Injective (MvPowerSeries.subst (fun i => MvPowerSeries.subst Γ (ψ i)) :
        MvPowerSeries σ (v.adicCompletionIntegers K) →
          MvPowerSeries σ (v.adicCompletionIntegers K)) ∧
      (∀ f : MvPowerSeries σ (v.adicCompletionIntegers K),
        (∀ s ∈ Hn1, G.trans (adicMaxTopNil (K := K) v) s.2 f = f) ↔
          ∃ r : MvPowerSeries σ (v.adicCompletionIntegers K),
            f = MvPowerSeries.subst (fun i => MvPowerSeries.subst Γ (ψ i)) r) ∧
      Nonempty ((MvPowerSeries σ (v.adicCompletionIntegers K) ⧸ Ideal.span (Set.range ψ)) ≃ₗ[
        v.adicCompletionIntegers K] (Fin (p ^ m) → v.adicCompletionIntegers K)) ∧
      (∀ f : MvPowerSeries σ (v.adicCompletionIntegers K),
        f ∈ Ideal.span (Set.range ψ) ↔
          ∀ s ∈ Hn1.map (G.ptHom (adicMaxTopNil (K := K) v) hΓ0 Gn hstar),
            aeval (hasEval_pt (adicMaxTopNil (K := K) v) s.2) f = 0) ∧
      Function.Injective (jacMap (fun i => MvPowerSeries.subst Γ (ψ i))) ∧
      Nonempty ((((ordIdeal 1 : Ideal (MvPowerSeries σ (v.adicCompletionIntegers K))).restrictScalars
          (v.adicCompletionIntegers K)) ⧸
        Submodule.comap (Submodule.subtype _)
          ((Ideal.span (Set.range ψ) ⊔ ordIdeal 2 :
            Ideal (MvPowerSeries σ (v.adicCompletionIntegers K))).restrictScalars
              (v.adicCompletionIntegers K)))
        ≃ₗ[v.adicCompletionIntegers K]
          (LinearMap.range (jacMap Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap Γ)).subtype
              (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i))))) := by
  have hm := adicInt_isAdic (K := K) v
  have : IsAdicComplete (maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) := adicCompletionIntegers_isAdicComplete v
  have hmem : ∀ c ∈ (adicMaxTopNil (K := K) v).I, c ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    fun _ hc => hc
  exact quotient_step (adicMaxTopNil (K := K) v)
    (fun c hc hc0 => exists_topNil_span hm hc0 (hmem c hc))
    (fun c hc hc0 => cSep_cPrec_of_dvr hc0 (hmem c hc))
    hp hle hcn hcn1 hkerH hinj hinv hjac

end IntFGL

end AdicIntQuotient

section ArithBaseChange
open AlgebraicGeometry CategoryTheory Betti IntermediateField NumberField
open scoped CategoryTheory.MonObj

/-- **Base change of `D_0`'s integral formal group law to `v.adicCompletionIntegers L`.** -/
theorem exists_arith_intFGL_adicInt {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A]
    [IsProper A.hom] [GeometricallyIntegral A.hom] (d : FirstLevel A p)
    (L : IntermediateField ℚ Closure) [NumberField L]
    (v : HeightOneSpectrum (RingOfIntegers L)) :
    ∃ (n : ℕ) (_ : IntFGL (v.adicCompletionIntegers L) (Fin n)), True := by
  obtain ⟨M, G, _, _, _, _⟩ := exists_arith_intFGL A d L
  exact ⟨_, G.map (algebraMap (RingOfIntegers L) (v.adicCompletionIntegers L)), trivial⟩

end ArithBaseChange

section AugmentationCotangent
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A]

/-- The augmentation ideal `ker ε` of an augmented `A`-algebra `ε : S →ₐ[A] A`. -/
def algAugIdeal {S : Type*} [CommRing S] [Algebra A S] (ε : S →ₐ[A] A) : Ideal S :=
  RingHom.ker ε.toRingHom

/-- The augmentation cotangent `I ⧸ I^2` (as an `A`-module) of an augmented `A`-algebra
`ε : S →ₐ[A] A`. -/
abbrev algAugCot {S : Type*} [CommRing S] [Algebra A S] (ε : S →ₐ[A] A) :=
  ((algAugIdeal ε).restrictScalars A) ⧸
    Submodule.comap ((algAugIdeal ε).restrictScalars A).subtype
      ((algAugIdeal ε ^ 2 : Ideal S).restrictScalars A)

/-- The augmentation map `f ↦ f p₀` on a subalgebra `S ≤ (P → A)`. -/
def evalAugMap {P : Type*} (S : Subalgebra A (P → A)) (p₀ : P) : S →ₐ[A] A :=
  (Pi.evalAlgHom A (fun _ => A) p₀).comp S.val

/-- **An algebra isomorphism preserving augmentations induces an `A`-linear isomorphism on
augmentation cotangents.** -/
def algAugCot_congr {S₁ S₂ : Type*} [CommRing S₁] [Algebra A S₁] [CommRing S₂] [Algebra A S₂]
    {ε₁ : S₁ →ₐ[A] A} {ε₂ : S₂ →ₐ[A] A} (eqv : S₂ ≃ₐ[A] S₁)
    (hε : ∀ f, ε₁ (eqv f) = ε₂ f) :
    algAugCot ε₂ ≃ₗ[A] algAugCot ε₁ := by
  have hεsymm : ∀ g, ε₂ (eqv.symm g) = ε₁ g := fun g => by
    rw [← hε (eqv.symm g), eqv.apply_symm_apply]
  have hI : (algAugIdeal ε₂).map eqv.toRingHom = algAugIdeal ε₁ := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change ε₁ (eqv f) = 0
      rw [hε]; exact hf
    · intro g hg
      have hpre : eqv.symm g ∈ algAugIdeal ε₂ := by
        change ε₂ (eqv.symm g) = 0
        rw [hεsymm]; exact hg
      have hmem := Ideal.mem_map_of_mem eqv.toRingHom hpre
      have hval : eqv.toRingHom (eqv.symm g) = g := eqv.apply_symm_apply g
      rwa [hval] at hmem
  have hI2 : ∀ x : S₂, eqv x ∈ algAugIdeal ε₁ ^ 2 ↔ x ∈ algAugIdeal ε₂ ^ 2 := by
    have hmap : (algAugIdeal ε₂ ^ 2).map eqv.toRingHom = algAugIdeal ε₁ ^ 2 := by
      rw [Ideal.map_pow, hI]
    intro x
    rw [← hmap]
    constructor
    · intro hx
      have hsymm : (algAugIdeal ε₂ ^ 2).map eqv.toRingHom ≤
          (algAugIdeal ε₂ ^ 2).comap eqv.symm.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change eqv.symm (eqv a) ∈ algAugIdeal ε₂ ^ 2
        simpa using ha
      have h1 : eqv.symm (eqv x) ∈ algAugIdeal ε₂ ^ 2 := hsymm hx
      simpa using h1
    · intro hx
      exact Ideal.mem_map_of_mem eqv.toRingHom hx
  let eI : ((algAugIdeal ε₂).restrictScalars A) ≃ₗ[A] ((algAugIdeal ε₁).restrictScalars A) :=
    LinearEquiv.ofBijective
      ((eqv.toLinearMap.comp ((algAugIdeal ε₂).restrictScalars A).subtype).codRestrict
        ((algAugIdeal ε₁).restrictScalars A) fun x => by
          change ε₁ (eqv x.1) = 0; rw [hε]; exact x.2)
      ⟨fun x y hxy => Subtype.ext (eqv.injective (congrArg Subtype.val hxy)), fun y =>
        ⟨⟨eqv.symm y.1, by change ε₂ (eqv.symm y.1) = 0; rw [hεsymm]; exact y.2⟩,
          Subtype.ext (eqv.apply_symm_apply y.1)⟩⟩
  refine Submodule.Quotient.equiv _ _ eI ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨⟨x, hx⟩, hx2, hxy⟩
    have hval : eqv x = y := congrArg Subtype.val hxy
    rw [← hval]
    exact (hI2 x).mpr hx2
  · intro hy2
    refine ⟨⟨eqv.symm y, by change ε₂ (eqv.symm y) = 0; rw [hεsymm]; exact hy⟩, ?_,
      Subtype.ext (eqv.apply_symm_apply y)⟩
    exact (hI2 (eqv.symm y)).mp (by simpa using hy2)

/-- **An equivalence of pointed evaluation subalgebras induces an `A`-linear isomorphism on
augmentation cotangents.** -/
def evalAugCot_congr_of_equiv {P₁ P₂ : Type*}
    {S₁ : Subalgebra A (P₁ → A)} {S₂ : Subalgebra A (P₂ → A)}
    {p₁ : P₁} {p₂ : P₂} (e : P₁ ≃ P₂) (he : e p₁ = p₂)
    (hS : ∀ f : P₂ → A, f ∈ S₂ ↔ f ∘ e ∈ S₁) :
    algAugCot (evalAugMap S₂ p₂) ≃ₗ[A] algAugCot (evalAugMap S₁ p₁) := by
  let φ : S₂ →ₐ[A] S₁ :=
    { toFun := fun f => ⟨f.1 ∘ e, (hS f.1).mp f.2⟩
      map_one' := Subtype.ext (funext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      commutes' := fun _ => Subtype.ext (funext fun _ => rfl) }
  let ψ : S₁ →ₐ[A] S₂ :=
    { toFun := fun g => ⟨g.1 ∘ e.symm, (hS (g.1 ∘ e.symm)).mpr (by
        have : (g.1 ∘ e.symm) ∘ e = g.1 := funext fun x => by simp
        rw [this]; exact g.2)⟩
      map_one' := Subtype.ext (funext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      commutes' := fun _ => Subtype.ext (funext fun _ => rfl) }
  let eqv : S₂ ≃ₐ[A] S₁ := AlgEquiv.ofAlgHom φ ψ
    (AlgHom.ext fun g => Subtype.ext (funext fun x => by simp [φ, ψ]))
    (AlgHom.ext fun f => Subtype.ext (funext fun x => by simp [φ, ψ]))
  exact algAugCot_congr eqv fun f => by
    change f.1 (e p₁) = f.1 p₂
    rw [he]

section EvalStepCotangent
variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  (J : TopNilIdeal A) {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
  {P : Type*} [Fintype P] (x : P → σ → A) (hx : ∀ p i, x p i ∈ J.I)
  (hvan : ∀ p i, aeval (IntFGL.hasEval_pt J (hx p)) (ψ i) = 0)

theorem ordIdeal_two_eq_sq :
    (ordIdeal (A := A) (σ := σ) 2) = ordIdeal 1 ^ 2 := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := exists_eq_sum_X_mul (r := 1) hf
    rw [pow_two]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (X_mem_ordIdeal_one i) (hg i)
  · rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    exact mul_mem_ordIdeal ha hb

/-- **Abstract identification of `ord 1 ⧸ (I_ψ ⊔ ord 2)` with `I_S ⧸ I_S^2`** for any surjective
`A`-algebra map `q : A⟦X⟧ →ₐ[A] S` with kernel `I_ψ` and augmentation `ε ∘ q = constantCoeff`. -/
def cotangentEquiv_algAugCot {S : Type*} [CommRing S] [Algebra A S]
    (Iψ : Ideal (MvPowerSeries σ A)) (q : MvPowerSeries σ A →ₐ[A] S)
    (hq_surj : Function.Surjective q) (hq_ker : RingHom.ker q.toRingHom = Iψ)
    (ε : S →ₐ[A] A) (hq_ε : ∀ f, ε (q f) = constantCoeff f) :
    (((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) ⧸
      Submodule.comap (Submodule.subtype _)
        ((Iψ ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A))
      ≃ₗ[A] algAugCot ε := by
  have hq_ord1 : ∀ f : MvPowerSeries σ A, q f ∈ algAugIdeal ε ↔ f ∈ ordIdeal 1 := fun f => by
    change ε (q f) = 0 ↔ _
    rw [hq_ε, mem_ordIdeal_one]
  let φ : ((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) →ₗ[A]
      ((algAugIdeal ε).restrictScalars A) :=
    (q.toLinearMap.comp ((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A).subtype).codRestrict
      ((algAugIdeal ε).restrictScalars A) fun f => (hq_ord1 f.1).mpr f.2
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := hq_surj y
    exact ⟨⟨f, (hq_ord1 f).mp hy⟩, Subtype.ext rfl⟩
  have hq_I2 : (ordIdeal (A := A) (σ := σ) 2).map q.toRingHom = algAugIdeal ε ^ 2 := by
    rw [ordIdeal_two_eq_sq, Ideal.map_pow]
    congr 1
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf; exact (hq_ord1 f).mpr hf
    · intro y hy
      obtain ⟨f, rfl⟩ := hq_surj y
      exact Ideal.mem_map_of_mem _ ((hq_ord1 f).mp hy)
  set Q : Submodule A ((algAugIdeal ε).restrictScalars A) :=
    Submodule.comap ((algAugIdeal ε).restrictScalars A).subtype
      ((algAugIdeal ε ^ 2 : Ideal S).restrictScalars A)
  have hker_φ : LinearMap.ker (Q.mkQ.comp φ) =
      Submodule.comap (Submodule.subtype _)
        ((Iψ ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A) := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, Q]
    change q f ∈ algAugIdeal ε ^ 2 ↔ f ∈ Iψ ⊔ ordIdeal 2
    rw [← hq_I2]
    constructor
    · intro hmem
      let J2 : Ideal S :=
        { carrier := {y | ∃ g ∈ ordIdeal (A := A) (σ := σ) 2, q g = y}
          add_mem' := by
            rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
            exact ⟨g₁ + g₂, Ideal.add_mem _ hg₁ hg₂, map_add q g₁ g₂⟩
          zero_mem' := ⟨0, Ideal.zero_mem _, map_zero q⟩
          smul_mem' := by
            rintro c _ ⟨g, hg, rfl⟩
            obtain ⟨r, rfl⟩ := hq_surj c
            exact ⟨r * g, Ideal.mul_mem_left _ r hg, map_mul q r g⟩ }
      have hle : (ordIdeal (A := A) (σ := σ) 2).map q.toRingHom ≤ J2 := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        exact ⟨g, hg, rfl⟩
      obtain ⟨g, hg, hgf⟩ := hle hmem
      have hker : f - g ∈ Iψ := by
        rw [← hq_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
          hgf, sub_self]
      have : f = (f - g) + g := by ring
      rw [this]
      exact Submodule.add_mem_sup hker hg
    · intro hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
      have ha0 : q a = 0 := by
        have : a ∈ RingHom.ker q.toRingHom := by rwa [hq_ker]
        exact this
      rw [map_add, ha0, zero_add]
      exact Ideal.mem_map_of_mem _ hb
  exact (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans
    (LinearMap.quotKerEquivOfSurjective (Q.mkQ.comp φ)
      ((Submodule.mkQ_surjective Q).comp hφ_surj))

/-- **Identification of the step cotangent with the augmentation cotangent of the evaluation
subalgebra `S = (evalB).range ⊆ (P → A)`.** -/
def cotangentEquiv_evalAugCot (p₀ : P) (hp₀ : x p₀ = 0)
    (hevinj : Function.Injective (IntFGL.evalB J x hx hvan)) :
    (((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) ⧸
      Submodule.comap (Submodule.subtype _)
        ((Ideal.span (Set.range ψ) ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A))
      ≃ₗ[A] algAugCot (evalAugMap (IntFGL.evalB J x hx hvan).range p₀) := by
  set Iψ : Ideal (MvPowerSeries σ A) := Ideal.span (Set.range ψ)
  set ev := IntFGL.evalB J x hx hvan
  refine cotangentEquiv_algAugCot Iψ ((ev.rangeRestrict).comp (Ideal.Quotient.mkₐ A Iψ))
    (ev.rangeRestrict_surjective.comp Ideal.Quotient.mk_surjective) ?_ (evalAugMap ev.range p₀) ?_
  · ext f
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    constructor
    · intro hf
      have h0 : ev (Ideal.Quotient.mk Iψ f) = 0 := congrArg Subtype.val hf
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hevinj (h0.trans (map_zero ev).symm))
    · intro hf
      apply Subtype.ext
      change ev (Ideal.Quotient.mk Iψ f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · intro f
    change aeval (IntFGL.hasEval_pt J (hx p₀)) f = constantCoeff f
    have h0 := IntFGL.aeval_pt_zero J (fun _ => J.I.zero_mem) f
    have heq : aeval (IntFGL.hasEval_pt J (hx p₀)) f =
        aeval (IntFGL.hasEval_pt J (t := 0) fun _ => J.I.zero_mem) f :=
      aeval_congr _ _ hp₀ f
    exact heq.trans h0

/-- **Direct identification of the step differential lattice quotient with the augmentation
cotangent of the step-kernel evaluation subalgebra.** -/
def latticeEquiv_evalAugCot {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hjac : Function.Injective (jacMap Γ)) (p₀ : P) (hp₀ : x p₀ = 0)
    (hevinj : Function.Injective (IntFGL.evalB J x hx hvan)) :
    (LinearMap.range (jacMap Γ) ⧸
      Submodule.comap (LinearMap.range (jacMap Γ)).subtype
        (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i)))) ≃ₗ[A]
      algAugCot (evalAugMap (IntFGL.evalB J x hx hvan).range p₀) :=
  ((cotangentEquiv hψ0).trans (latticeEquiv hΓ0 ψ hjac)).symm.trans
    (cotangentEquiv_evalAugCot J x hx hvan p₀ hp₀ hevinj)

/-- **Card equality from evaluation-subalgebra stabilization**: two steps whose evaluation
subalgebras are intertwined by a basepoint-preserving bijection have isomorphic differential
lattice quotients and equal step cotangent cardinalities. -/
theorem lattice_step_card_eq_of_eval_equiv
    {Γ₁ ψ₁ Γ₂ ψ₂ : σ → MvPowerSeries σ A}
    (hΓ₁0 : ∀ i, constantCoeff (Γ₁ i) = 0) (hψ₁0 : ∀ i, constantCoeff (ψ₁ i) = 0)
    (hjac₁ : Function.Injective (jacMap Γ₁))
    (hΓ₂0 : ∀ i, constantCoeff (Γ₂ i) = 0) (hψ₂0 : ∀ i, constantCoeff (ψ₂ i) = 0)
    (hjac₂ : Function.Injective (jacMap Γ₂))
    {P₁ P₂ : Type*} [Fintype P₁] [Fintype P₂]
    (x₁ : P₁ → σ → A) (hx₁ : ∀ p i, x₁ p i ∈ J.I)
    (hvan₁ : ∀ p i, aeval (IntFGL.hasEval_pt J (hx₁ p)) (ψ₁ i) = 0)
    (x₂ : P₂ → σ → A) (hx₂ : ∀ p i, x₂ p i ∈ J.I)
    (hvan₂ : ∀ p i, aeval (IntFGL.hasEval_pt J (hx₂ p)) (ψ₂ i) = 0)
    (p₁ : P₁) (hp₁ : x₁ p₁ = 0) (p₂ : P₂) (hp₂ : x₂ p₂ = 0)
    (hevinj₁ : Function.Injective (IntFGL.evalB J x₁ hx₁ hvan₁))
    (hevinj₂ : Function.Injective (IntFGL.evalB J x₂ hx₂ hvan₂))
    (e : P₁ ≃ P₂) (he : e p₁ = p₂)
    (hS : ∀ f : P₂ → A,
      f ∈ (IntFGL.evalB J x₂ hx₂ hvan₂).range ↔ f ∘ e ∈ (IntFGL.evalB J x₁ hx₁ hvan₁).range) :
    Nonempty ((LinearMap.range (jacMap Γ₂) ⧸
        Submodule.comap (LinearMap.range (jacMap Γ₂)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ₂ (ψ₂ i)))) ≃ₗ[A]
      (LinearMap.range (jacMap Γ₁) ⧸
        Submodule.comap (LinearMap.range (jacMap Γ₁)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ₁ (ψ₁ i))))) ∧
    Nat.card (LinearMap.range (jacMap Γ₂) ⧸
        Submodule.comap (LinearMap.range (jacMap Γ₂)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ₂ (ψ₂ i)))) =
      Nat.card (LinearMap.range (jacMap Γ₁) ⧸
        Submodule.comap (LinearMap.range (jacMap Γ₁)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ₁ (ψ₁ i)))) := by
  let eqv := (latticeEquiv_evalAugCot J hψ₂0 x₂ hx₂ hvan₂ hΓ₂0 hjac₂ p₂ hp₂ hevinj₂).trans
    ((evalAugCot_congr_of_equiv e he hS).trans
      (latticeEquiv_evalAugCot J hψ₁0 x₁ hx₁ hvan₁ hΓ₁0 hjac₁ p₁ hp₁ hevinj₁).symm)
  exact ⟨⟨eqv⟩, Nat.card_congr eqv.toEquiv⟩

end EvalStepCotangent

end AugmentationCotangent

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

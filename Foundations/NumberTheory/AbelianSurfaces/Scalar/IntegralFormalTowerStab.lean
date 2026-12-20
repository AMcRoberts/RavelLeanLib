/- Ravel Project, various models
**Raynaud–Faltings Formal Tower Stabilization and Local Step-Duality Balance over `𝒪_v`.**

Given any integral formal group law `G : IntFGL 𝒪_v σ` over `𝒪_v = v.adicCompletionIntegers K`
and any nested chain of finite `p`-subgroups `H_0 ≤ H_1 ≤ … ⊆ G(𝔪_v)` with `p • H_{n+1} ≤ H_n`
and eventual saturation (`∀ n ≥ M, ∀ s ∈ H_{n+2}, p • s ∈ H_n → s ∈ H_{n+1}`):

* `FormalLevel`, `FormalStep`, `buildFormalTower`: recursive construction of the quotient formal
  group laws `G_n = G / H_n`, homomorphisms `Γ_n : G → G_n`, step homomorphisms `ψ_n : G_n → G_{n+1}`
  with `Γ_{n+1} = ψ_n ∘ Γ_n`, and dual step homomorphisms `ν_n : G_{n+1} → G_n` with `ν_n ∘ ψ_n = [p]`.
* `antitone_nat_stabilizes`: every antitone sequence `ℕ → ℕ` is eventually constant.
* `formal_tower_stabilizes`:
  1. `ν_n : H'_{n+1} → H'_n` is injective for `n ≥ M`, so `|H'_n|` stabilizes at some `M' ≥ M`,
     making `ν_n : H'_{n+1} ≃ H'_n` a basepoint-preserving bijection for all `n ≥ M'`.
  2. Pulling back the step-kernel evaluation subalgebras `S_n ⊆ (H'_n → 𝒪_v)` along `ν_n` gives an
     ascending chain of `𝒪_v`-submodules inside the Noetherian module `(H'_{M'} → 𝒪_v)`, which
     stabilizes at some `n₀ ≥ M'`.
  3. By `lattice_step_card_eq_of_eval_equiv`, for ALL `n ≥ n₀`:
     `(dΓ_n(𝒪_v^g) ⧸ dΓ_{n+1}(𝒪_v^g)) ≃ₗ[𝒪_v] (dΓ_{n₀}(𝒪_v^g) ⧸ dΓ_{n₀+1}(𝒪_v^g))`
     and `Nat.card (dΓ_n(𝒪_v^g) ⧸ dΓ_{n+1}(𝒪_v^g)) = Nat.card (dΓ_{n₀}(𝒪_v^g) ⧸ dΓ_{n₀+1}(𝒪_v^g))`.
* `formal_step_dual_card_mul`: exact local duality balance
  `Nat.card (dΓ_n(𝒪_v^g) ⧸ dΓ_{n+1}(𝒪_v^g)) * Nat.card (𝒪_v^g ⧸ dν_n(𝒪_v^g)) =
    Nat.card (𝒪_v^g ⧸ p • 𝒪_v^g)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalEndo
import Mathlib.RingTheory.Noetherian.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology IsLocalRing IsDedekindDomain

section Helpers

/-- Every antitone sequence `f : ℕ → ℕ` is eventually constant. -/
theorem antitone_nat_stabilizes {f : ℕ → ℕ} (hf : ∀ n, f (n + 1) ≤ f n) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  classical
  have hle : ∀ {a b}, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact (hf _).trans ih
  have hex : ∃ m, ∃ n, f n = m := ⟨f 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  exact ⟨N, fun n hn => le_antisymm (hle hn) (hN ▸ Nat.find_min' hex ⟨n, rfl⟩)⟩

/-- If `H₁ ≤ H₂` are finite `p`-subgroups of orders `p^e₁` and `p^e₂`, then `e₁ ≤ e₂`. -/
theorem pow_le_of_le_addSubgroup {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    {H₁ H₂ : AddSubgroup G} (hle : H₁ ≤ H₂) {e₁ e₂ : ℕ}
    (hc₁ : Nat.card H₁ = p ^ e₁) (hc₂ : Nat.card H₂ = p ^ e₂) : e₁ ≤ e₂ := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (H₁.addSubgroupOf H₂)
  have heq : Nat.card (H₁.addSubgroupOf H₂) = p ^ e₁ := by
    rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv, hc₁]
  rw [hc₂, heq] at h1
  have hpos : 0 < Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) := by
    by_contra h0
    have hz : Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at h1
    exact pow_ne_zero e₂ hp.ne_zero h1
  have hpow : p ^ e₁ ≤ p ^ e₂ := by
    rw [h1]
    exact Nat.le_mul_of_pos_left _ hpos
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow

end Helpers

section FormalTower
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Quotient formal group law data at level `n` for a subgroup `Hn ⊆ G(J)`. -/
structure FormalLevel (G : IntFGL A σ) (J : TopNilIdeal A) (Hn : AddSubgroup (G.Pt J)) where
  Gn : IntFGL A σ
  Γ : σ → MvPowerSeries σ A
  hΓ0 : ∀ i, constantCoeff (Γ i) = 0
  hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (Gn.F i) = MvPowerSeries.subst G.F (Γ i)
  hker : (G.ptHom J hΓ0 Gn hstar).ker = Hn
  hinj : Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A)
  hinv : ∀ f : MvPowerSeries σ A, (∀ s ∈ Hn, G.trans J s.2 f = f) ↔
    ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r
  hjac : Function.Injective (jacMap Γ)

/-- Transition data between consecutive levels `n` and `n + 1`, including both the forward step
`ψ : G_n → G_{n+1}` and the dual step `ν : G_{n+1} → G_n` with `ν ∘ ψ = [p]`. -/
structure FormalStep {G : IntFGL A σ} {J : TopNilIdeal A} {Hn Hn1 : AddSubgroup (G.Pt J)}
    (L0 : FormalLevel G J Hn) (L1 : FormalLevel G J Hn1) (p : ℕ) where
  ψ : σ → MvPowerSeries σ A
  hψ0 : ∀ i, constantCoeff (ψ i) = 0
  hstarψ : ∀ i, MvPowerSeries.subst (twoPt ψ) (L1.Gn.F i) = MvPowerSeries.subst L0.Gn.F (ψ i)
  hcomp : ∀ i, L1.Γ i = MvPowerSeries.subst L0.Γ (ψ i)
  hkerψ : (L0.Gn.ptHom J hψ0 L1.Gn hstarψ).ker =
    Hn1.map (G.ptHom J L0.hΓ0 L0.Gn L0.hstar)
  hvan_iff : ∀ f : MvPowerSeries σ A, f ∈ Ideal.span (Set.range ψ) ↔
    ∀ s ∈ Hn1.map (G.ptHom J L0.hΓ0 L0.Gn L0.hstar),
      aeval (IntFGL.hasEval_pt J s.2) f = 0
  ν : σ → MvPowerSeries σ A
  hν0 : ∀ i, constantCoeff (ν i) = 0
  hstarν : ∀ i, MvPowerSeries.subst (twoPt ν) (L0.Gn.F i) = MvPowerSeries.subst L1.Gn.F (ν i)
  hνψ : ∀ i, MvPowerSeries.subst ψ (ν i) = L0.Gn.nsmulSeries p i
  hψν : ∀ i, MvPowerSeries.subst ν (ψ i) = L1.Gn.nsmulSeries p i
  hptν : ∀ s : L0.Gn.Pt J,
    L1.Gn.ptHom J hν0 L0.Gn hstarν (L0.Gn.ptHom J hψ0 L1.Gn hstarψ s) = p • s
  hjac1 : (jacMap ψ).comp (jacMap ν) = (p : A) • LinearMap.id
  hjac2 : (jacMap ν).comp (jacMap ψ) = (p : A) • LinearMap.id

/-- Exact local step/dual-step cardinality balance:
`#(dΓ_n(A^g) ⧸ dΓ_{n+1}(A^g)) * #(A^g ⧸ dν_n(A^g)) = #(A^g ⧸ p • A^g)`. -/
theorem formal_step_dual_card_mul {G : IntFGL A σ} {J : TopNilIdeal A}
    {Hn Hn1 : AddSubgroup (G.Pt J)} {L0 : FormalLevel G J Hn} {L1 : FormalLevel G J Hn1}
    {p : ℕ} (S : FormalStep L0 L1 p) :
    Nat.card (LinearMap.range (jacMap L0.Γ) ⧸
        Submodule.comap (LinearMap.range (jacMap L0.Γ)).subtype
          (LinearMap.range (jacMap L1.Γ))) *
      Nat.card ((σ → A) ⧸ LinearMap.range (jacMap S.ν)) =
      Nat.card ((σ → A) ⧸ LinearMap.range ((p : A) • (LinearMap.id : (σ → A) →ₗ[A] (σ → A)))) := by
  have hcomp_eq : L1.Γ = fun i => MvPowerSeries.subst L0.Γ (S.ψ i) := funext S.hcomp
  have hlat : Nonempty ((LinearMap.range (jacMap L0.Γ) ⧸
      Submodule.comap (LinearMap.range (jacMap L0.Γ)).subtype
        (LinearMap.range (jacMap L1.Γ))) ≃ₗ[A]
      ((σ → A) ⧸ LinearMap.range (jacMap S.ψ))) := by
    rw [hcomp_eq]
    exact ⟨(latticeEquiv L0.hΓ0 S.ψ L0.hjac).symm⟩
  obtain ⟨eLat⟩ := hlat
  rw [Nat.card_congr eLat.toEquiv]
  have hψ_inj : Function.Injective (jacMap S.ψ) := by
    have hcomp_j : jacMap L1.Γ = (jacMap L0.Γ).comp (jacMap S.ψ) := by
      rw [hcomp_eq]; exact jacMap_comp L0.hΓ0 S.ψ
    intro x y hxy
    apply L1.hjac
    rw [hcomp_j, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  set Rψ : AddSubgroup (σ → A) := (LinearMap.range (jacMap S.ψ)).toAddSubgroup
  set Rp : AddSubgroup (σ → A) :=
    (LinearMap.range ((p : A) • (LinearMap.id : (σ → A) →ₗ[A] (σ → A)))).toAddSubgroup
  have hle : Rp ≤ Rψ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨jacMap S.ν x, ?_⟩
    have := LinearMap.congr_fun S.hjac1 x
    simpa [LinearMap.comp_apply] using this
  have hmid : Nonempty ((Rψ ⧸ Rp.addSubgroupOf Rψ) ≃+ ((σ → A) ⧸ LinearMap.range (jacMap S.ν))) := by
    let f : (σ → A) →+ (Rψ ⧸ Rp.addSubgroupOf Rψ) :=
      (QuotientAddGroup.mk' (Rp.addSubgroupOf Rψ)).comp
        ((jacMap S.ψ).toAddMonoidHom.codRestrict Rψ fun x => ⟨x, rfl⟩)
    have hfsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨y, x, rfl⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨x, rfl⟩
    have hfker : f.ker = (LinearMap.range (jacMap S.ν)).toAddSubgroup := by
      ext x
      simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      change jacMap S.ψ x ∈ Rp ↔ x ∈ LinearMap.range (jacMap S.ν)
      constructor
      · rintro ⟨z, hz⟩
        have h1 : jacMap S.ψ (jacMap S.ν z) = jacMap S.ψ x := by
          have := LinearMap.congr_fun S.hjac1 z
          simpa [LinearMap.comp_apply] using this.trans hz
        exact ⟨z, hψ_inj h1⟩
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        have := LinearMap.congr_fun S.hjac1 z
        simpa [LinearMap.comp_apply] using this.symm
    exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hfker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hfsurj)).symm⟩
  obtain ⟨eMid⟩ := hmid
  have h3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Rψ.addSubgroupOf ⊤)
  -- Use third isomorphism theorem directly on `((σ → A) ⧸ Rp) ⧸ (Rψ/Rp) ≃ (σ → A) ⧸ Rψ`
  let π : ((σ → A) ⧸ Rp) →+ ((σ → A) ⧸ Rψ) :=
    QuotientAddGroup.lift Rp (QuotientAddGroup.mk' Rψ) fun x hx =>
      (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)
  have hπsurj : Function.Surjective π := fun q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Rψ q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hπker : Nonempty (π.ker ≃+ (Rψ ⧸ Rp.addSubgroupOf Rψ)) := by
    let g : Rψ →+ π.ker :=
      { toFun := fun y => ⟨QuotientAddGroup.mk y.1, (QuotientAddGroup.eq_zero_iff y.1).mpr y.2⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    have hgsurj : Function.Surjective g := by
      rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hx : x ∈ Rψ := (QuotientAddGroup.eq_zero_iff x).mp hq
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hgker : g.ker = Rp.addSubgroupOf Rψ := by
      ext ⟨y, hy⟩
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, g]
      change (⟨QuotientAddGroup.mk y, _⟩ : π.ker) = 0 ↔ y ∈ Rp
      rw [Subtype.ext_iff]
      exact QuotientAddGroup.eq_zero_iff y
    exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hgker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hgsurj)).symm⟩
  obtain ⟨eKer⟩ := hπker
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  have hq : Nat.card (((σ → A) ⧸ Rp) ⧸ π.ker) = Nat.card ((σ → A) ⧸ Rψ) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπsurj).toEquiv
  have hk : Nat.card π.ker = Nat.card ((σ → A) ⧸ LinearMap.range (jacMap S.ν)) :=
    Nat.card_congr (eKer.trans eMid).toEquiv
  rw [hq, hk] at hcard
  exact hcard.symm

/-- **Abstract Raynaud–Faltings Formal Tower Stabilization** over any complete linearly topologized
Noetherian ring `A` (given the recursive tower `L`, `S`):
1. `ν_n : P (n+1) → P n` is injective for `n ≥ M`, so `|P n|` stabilizes at some `M' ≥ M` and
   `ν_n : P (n+1) ≃ P n` is bijective for `n ≥ M'`.
2. Transporting the evaluation subalgebras `S_n ⊆ (P n → A)` along `ν_n` gives an ascending chain
   in the Noetherian `A`-module `P M' → A`, stabilizing at `n₀ = M' + k₀`.
3. By `lattice_step_card_eq_of_eval_equiv`, the step differential lattice quotients
   `dΓ_n(A^g) ⧸ dΓ_{n+1}(A^g)` stabilize in isomorphism class and cardinality for all `n ≥ n₀`. -/
theorem formal_tower_stabilizes_abstract [IsNoetherianRing A] {p : ℕ} (hp : p.Prime)
    {G : IntFGL A σ} {J : TopNilIdeal A} {H : ℕ → AddSubgroup (G.Pt J)}
    (hcard : ∀ n, ∃ e, Nat.card (H n) = p ^ e)
    (hstep_p : ∀ n, ∀ s ∈ H (n + 1), p • s ∈ H n)
    (hsat : ∃ M, ∀ n ≥ M, ∀ s ∈ H (n + 2), p • s ∈ H n → s ∈ H (n + 1))
    (L : ∀ n, FormalLevel G J (H n)) (S : ∀ n, FormalStep (L n) (L (n + 1)) p) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Nonempty ((LinearMap.range (jacMap (L n).Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap (L n).Γ)).subtype
            (LinearMap.range (jacMap (L (n + 1)).Γ))) ≃ₗ[A]
        (LinearMap.range (jacMap (L n₀).Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap (L n₀).Γ)).subtype
            (LinearMap.range (jacMap (L (n₀ + 1)).Γ)))) ∧
      Nat.card (LinearMap.range (jacMap (L n).Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap (L n).Γ)).subtype
            (LinearMap.range (jacMap (L (n + 1)).Γ))) =
        Nat.card (LinearMap.range (jacMap (L n₀).Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap (L n₀).Γ)).subtype
            (LinearMap.range (jacMap (L (n₀ + 1)).Γ))) := by
  classical
  obtain ⟨M, hM⟩ := hsat
  let φ : ∀ n, G.Pt J →+ (L n).Gn.Pt J := fun n =>
    G.ptHom J (L n).hΓ0 (L n).Gn (L n).hstar
  let P : ∀ n, AddSubgroup ((L n).Gn.Pt J) := fun n => (H (n + 1)).map (φ n)
  have hPfin : ∀ n, Finite (P n) := fun n => by
    obtain ⟨e, he⟩ := hcard (n + 1)
    have hHfin : Finite (H (n + 1)) :=
      Nat.finite_of_card_ne_zero (by rw [he]; exact pow_ne_zero _ hp.ne_zero)
    let f : H (n + 1) → P n := fun s => ⟨φ n s.1, s.1, s.2, rfl⟩
    have hf : Function.Surjective f := fun ⟨_, t, ht, h⟩ => ⟨⟨t, ht⟩, Subtype.ext h⟩
    exact Finite.of_surjective f hf
  have hφ_step : ∀ n (s : G.Pt J),
      φ (n + 1) s = (L n).Gn.ptHom J (S n).hψ0 (L (n + 1)).Gn (S n).hstarψ (φ n s) := by
    intro n s
    apply IntFGL.Pt.ext; funext i
    change aeval (IntFGL.hasEval_pt J s.2) ((L (n + 1)).Γ i) =
      aeval (IntFGL.hasEval_pt J (φ n s).2) ((S n).ψ i)
    rw [(S n).hcomp i]
    exact aeval_subst' (hasSubst_of_constantCoeff_zero (L n).hΓ0)
      (IntFGL.hasEval_pt J s.2) (IntFGL.hasEval_pt J (φ n s).2) rfl ((S n).ψ i)
  have hν_mem : ∀ n (y : P (n + 1)),
      (L (n + 1)).Gn.ptHom J (S n).hν0 (L n).Gn (S n).hstarν y.1 ∈ P n := by
    rintro n ⟨_, s, hs, rfl⟩
    dsimp only
    rw [hφ_step n s, (S n).hptν (φ n s), ← map_nsmul]
    exact ⟨p • s, hstep_p (n + 1) s hs, rfl⟩
  let νMap : ∀ n, P (n + 1) →+ P n := fun n =>
    (((L (n + 1)).Gn.ptHom J (S n).hν0 (L n).Gn (S n).hstarν).comp (P (n + 1)).subtype).codRestrict
      (P n) fun y => hν_mem n y
  have hν_inj : ∀ n ≥ M, Function.Injective (νMap n) := by
    intro n hn
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, s, hs, rfl⟩ h0
    apply Subtype.ext
    have h1 : (L (n + 1)).Gn.ptHom J (S n).hν0 (L n).Gn (S n).hstarν (φ (n + 1) s) = 0 :=
      congrArg Subtype.val h0
    rw [hφ_step n s, (S n).hptν (φ n s), ← map_nsmul] at h1
    have hps : p • s ∈ H n := by rw [← (L n).hker]; exact h1
    have hs1 : s ∈ H (n + 1) := hM n hn s hs hps
    show φ (n + 1) s = 0
    rw [← AddMonoidHom.mem_ker, (L (n + 1)).hker]; exact hs1
  have hanti : ∀ k, Nat.card (P (M + (k + 1))) ≤ Nat.card (P (M + k)) := fun k => by
    have := hPfin (M + k)
    have := hPfin (M + (k + 1))
    exact Nat.card_le_card_of_injective (νMap (M + k)) (hν_inj (M + k) (Nat.le_add_right M k))
  obtain ⟨k₁, hk₁⟩ := antitone_nat_stabilizes (f := fun k => Nat.card (P (M + k))) hanti
  set M' := M + k₁
  have hν_bij : ∀ n ≥ M', Function.Bijective (νMap n) := by
    intro n hn
    have := hPfin n
    have := hPfin (n + 1)
    have hinj := hν_inj n (le_trans (Nat.le_add_right M k₁) hn)
    have hceq : Nat.card (P (n + 1)) = Nat.card (P n) := by
      have h1 := hk₁ (n - M + 1) (by omega)
      have h2 := hk₁ (n - M) (by omega)
      have e1 : M + (n - M + 1) = n + 1 := by omega
      have e2 : M + (n - M) = n := by omega
      rw [e1] at h1; rw [e2] at h2
      exact h1.trans h2.symm
    let : Fintype (P (n + 1)) := Fintype.ofFinite _
    let : Fintype (P n) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hceq
    exact (Fintype.bijective_iff_injective_and_card (νMap n)).mpr ⟨hinj, hceq⟩
  let stepEquiv : ∀ k, P (M' + k + 1) ≃ P (M' + k) := fun k =>
    Equiv.ofBijective (νMap (M' + k)) (hν_bij (M' + k) (Nat.le_add_right M' k))
  let iterEquiv : (k : ℕ) → P (M' + k) ≃ P M' :=
    Nat.rec (Equiv.refl _) (fun k ek => (stepEquiv k).trans ek)
  have hiter0 : ∀ k, iterEquiv k 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change iterEquiv k (νMap (M' + k) 0) = 0
      rw [map_zero, ih]
  let : ∀ n, Fintype (P n) := fun n => Fintype.ofFinite (P n)
  let xPt : ∀ n, P n → σ → A := fun n y => y.1.1
  have hxPt : ∀ n (y : P n) i, xPt n y i ∈ J.I := fun n y i => y.1.2 i
  have hvanPt : ∀ n (y : P n) i, aeval (IntFGL.hasEval_pt J (hxPt n y)) ((S n).ψ i) = 0 := by
    intro n y i
    have hy : (L n).Gn.ptHom J (S n).hψ0 (L (n + 1)).Gn (S n).hstarψ y.1 = 0 := by
      rw [← AddMonoidHom.mem_ker, (S n).hkerψ]; exact y.2
    exact congrFun (congrArg Subtype.val hy) i
  have hevInj : ∀ n, Function.Injective (IntFGL.evalB J (xPt n) (hxPt n) (hvanPt n)) := by
    intro n
    rw [injective_iff_map_eq_zero]
    intro β hβ
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective β
    rw [Ideal.Quotient.eq_zero_iff_mem, (S n).hvan_iff f]
    intro s hs
    exact congrFun hβ ⟨s, hs⟩
  let evRng : ∀ n, Subalgebra A (P n → A) := fun n =>
    (IntFGL.evalB J (xPt n) (hxPt n) (hvanPt n)).range
  have hev_pull : ∀ n (g : P n → A), g ∈ evRng n → g ∘ νMap n ∈ evRng (n + 1) := by
    intro n g ⟨β, hβ⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective β
    refine ⟨Ideal.Quotient.mk _ (MvPowerSeries.subst (S n).ν f), ?_⟩
    funext y
    change aeval (IntFGL.hasEval_pt J y.1.2) (MvPowerSeries.subst (S n).ν f) = g (νMap n y)
    rw [← hβ]
    exact aeval_subst' (hasSubst_of_constantCoeff_zero (S n).hν0)
      (IntFGL.hasEval_pt J y.1.2) (IntFGL.hasEval_pt J (νMap n y).1.2) rfl f
  let T : ℕ → Submodule A (P M' → A) := fun k =>
    { carrier := {g : P M' → A | g ∘ iterEquiv k ∈ evRng (M' + k)}
      add_mem' := fun {a b} ha hb => by
        show (a + b) ∘ iterEquiv k ∈ evRng (M' + k)
        exact Subalgebra.add_mem (evRng (M' + k)) ha hb
      zero_mem' := by
        show (0 : P M' → A) ∘ iterEquiv k ∈ evRng (M' + k)
        exact Subalgebra.zero_mem (evRng (M' + k))
      smul_mem' := fun c {a} ha => by
        show (c • a) ∘ iterEquiv k ∈ evRng (M' + k)
        exact Subalgebra.smul_mem (evRng (M' + k)) ha c }
  have hTmono : Monotone T := monotone_nat_of_le_succ fun k g hg =>
    hev_pull (M' + k) (g ∘ iterEquiv k) hg
  have : IsNoetherian A (P M' → A) := isNoetherian_pi
  obtain ⟨k₀, hk₀⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian A (P M' → A)›
    ⟨T, hTmono⟩
  refine ⟨M' + k₀, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = M' + k := ⟨n - M', by omega⟩
  have hk_ge : k₀ ≤ k := by omega
  have hTk : T k = T k₀ := (hk₀ k hk_ge).symm
  let e : P (M' + k) ≃ P (M' + k₀) := (iterEquiv k).trans (iterEquiv k₀).symm
  have he0 : e 0 = 0 := by
    simp only [e, Equiv.trans_apply, hiter0 k]
    exact (iterEquiv k₀).symm_apply_eq.mpr (hiter0 k₀).symm
  have hS_iff : ∀ g : P (M' + k₀) → A, g ∈ evRng (M' + k₀) ↔ g ∘ e ∈ evRng (M' + k) := by
    intro g
    have hmem : g ∘ (iterEquiv k₀).symm ∈ T k₀ ↔ g ∘ (iterEquiv k₀).symm ∈ T k := by rw [hTk]
    have hL : g ∘ (iterEquiv k₀).symm ∈ T k₀ ↔ g ∈ evRng (M' + k₀) := by
      change (g ∘ (iterEquiv k₀).symm) ∘ iterEquiv k₀ ∈ evRng (M' + k₀) ↔ _
      have : (g ∘ (iterEquiv k₀).symm) ∘ iterEquiv k₀ = g := funext fun y => by simp
      rw [this]
    have hR : g ∘ (iterEquiv k₀).symm ∈ T k ↔ g ∘ e ∈ evRng (M' + k) := Iff.rfl
    exact hL.symm.trans (hmem.trans hR)
  have hcomp_n : (L (M' + k + 1)).Γ = fun i => MvPowerSeries.subst (L (M' + k)).Γ ((S (M' + k)).ψ i) :=
    funext (S (M' + k)).hcomp
  have hcomp_n0 : (L (M' + k₀ + 1)).Γ = fun i => MvPowerSeries.subst (L (M' + k₀)).Γ ((S (M' + k₀)).ψ i) :=
    funext (S (M' + k₀)).hcomp
  have hres := lattice_step_card_eq_of_eval_equiv J (L (M' + k)).hΓ0 (S (M' + k)).hψ0
    (L (M' + k)).hjac (L (M' + k₀)).hΓ0 (S (M' + k₀)).hψ0 (L (M' + k₀)).hjac
    (xPt (M' + k)) (hxPt (M' + k)) (hvanPt (M' + k))
    (xPt (M' + k₀)) (hxPt (M' + k₀)) (hvanPt (M' + k₀))
    0 rfl 0 rfl (hevInj (M' + k)) (hevInj (M' + k₀)) e he0 hS_iff
  rw [hcomp_n, hcomp_n0]
  exact ⟨⟨(Classical.choice hres.1).symm⟩, hres.2.symm⟩

end FormalTower

section AdicIntStabilization
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) {σ : Type*} [Fintype σ] [DecidableEq σ]

local notation "Av" => v.adicCompletionIntegers K
local notation "Jv" => adicMaxTopNil (K := K) v

/-- **Existence of the full recursive formal quotient tower** `(G_n, Γ_n, ψ_n, ν_n)` over
`𝒪_v = v.adicCompletionIntegers K`. -/
theorem buildFormalTower {p : ℕ} (hp : p.Prime) (G : IntFGL Av σ)
    (H : ℕ → AddSubgroup (G.Pt Jv))
    (hle : ∀ n, H n ≤ H (n + 1))
    (hcard : ∀ n, ∃ e, Nat.card (H n) = p ^ e)
    (hstep_p : ∀ n, ∀ s ∈ H (n + 1), p • s ∈ H n) :
    ∃ (L : ∀ n, FormalLevel G Jv (H n)),
      Nonempty (∀ n, FormalStep (L n) (L (n + 1)) p) := by
  classical
  have hstep_exists : ∀ n (L0 : FormalLevel G Jv (H n)),
      ∃ (L1 : FormalLevel G Jv (H (n + 1))), Nonempty (FormalStep L0 L1 p) := by
    intro n L0
    obtain ⟨e, he⟩ := hcard n
    obtain ⟨e', he'⟩ := hcard (n + 1)
    have hee' : e ≤ e' := pow_le_of_le_addSubgroup hp (hle n) he he'
    set m := e' - e
    have he'm : Nat.card (H (n + 1)) = p ^ (e + m) := by
      rw [he', Nat.add_sub_cancel' hee']
    obtain ⟨ψ, hψ0, Gn1, hstarψ, b, hkerψ, hb, hker1, hinj1, hinv1, _, hvan1, hjac1, _⟩ :=
      IntFGL.quotient_step_adicInt v hp G L0.Gn L0.hΓ0 L0.hstar (hle n) L0.hker L0.hinj L0.hinv
        L0.hjac he he'm
    have hψ_inj : Function.Injective (MvPowerSeries.subst ψ :
        MvPowerSeries σ Av → MvPowerSeries σ Av) := by
      intro r r' hrr
      apply hinj1
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ0)
        (hasSubst_of_constantCoeff_zero L0.hΓ0),
        ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ0)
        (hasSubst_of_constantCoeff_zero L0.hΓ0), hrr]
    have hψ_inv : ∀ f : MvPowerSeries σ Av,
        (∀ s ∈ (H (n + 1)).map (G.ptHom Jv L0.hΓ0 L0.Gn L0.hstar), L0.Gn.trans Jv s.2 f = f) ↔
          ∃ r : MvPowerSeries σ Av, f = MvPowerSeries.subst ψ r := by
      intro f
      constructor
      · intro hf
        have hf0 : ∀ s ∈ H (n + 1), G.trans Jv s.2 (MvPowerSeries.subst L0.Γ f) =
            MvPowerSeries.subst L0.Γ f := fun s hs => by
          rw [G.trans_subst_ptHom Jv L0.hΓ0 L0.Gn L0.hstar s f]
          congr 1
          exact hf _ ⟨s, hs, rfl⟩
        obtain ⟨r, hr⟩ := (hinv1 (MvPowerSeries.subst L0.Γ f)).mp hf0
        rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ0)
          (hasSubst_of_constantCoeff_zero L0.hΓ0)] at hr
        exact ⟨r, L0.hinj hr⟩
      · rintro ⟨r, rfl⟩ s hs
        obtain ⟨t, ht, rfl⟩ := hs
        apply L0.hinj
        rw [← G.trans_subst_ptHom Jv L0.hΓ0 L0.Gn L0.hstar t (MvPowerSeries.subst ψ r),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ0)
            (hasSubst_of_constantCoeff_zero L0.hΓ0)]
        exact ((hinv1 _).mpr ⟨r, rfl⟩) t ht
    have hpH' : ∀ s ∈ (H (n + 1)).map (G.ptHom Jv L0.hΓ0 L0.Gn L0.hstar), p • s = 0 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← map_nsmul, ← AddMonoidHom.mem_ker, L0.hker]
      exact hstep_p n t ht
    obtain ⟨ν, hν0, hstarν, hνψ, hψν, hptν, hjac_ψν, hjac_νψ⟩ :=
      L0.Gn.exists_dualStep Jv hψ0 hstarψ hkerψ hψ_inj hψ_inv hpH'
    let L1 : FormalLevel G Jv (H (n + 1)) :=
      { Gn := Gn1
        Γ := fun i => MvPowerSeries.subst L0.Γ (ψ i)
        hΓ0 := constantCoeff_subst_comp L0.hΓ0 hψ0
        hstar := IntFGL.hstar_comp L0.hΓ0 hψ0 L0.hstar hstarψ
        hker := hker1
        hinj := hinj1
        hinv := hinv1
        hjac := hjac1 }
    exact ⟨L1, ⟨{
      ψ := ψ, hψ0 := hψ0, hstarψ := hstarψ, hcomp := fun _ => rfl, hkerψ := hkerψ,
      hvan_iff := hvan1, ν := ν, hν0 := hν0, hstarν := hstarν, hνψ := hνψ, hψν := hψν,
      hptν := hptν, hjac1 := hjac_ψν, hjac2 := hjac_νψ }⟩⟩
  obtain ⟨e0, he0⟩ := hcard 0
  obtain ⟨Γ0, hΓ0, G0, hstar0, hker0, hinj0, hinv0, hjac0, _⟩ :=
    IntFGL.quotient_subgroup_adicInt v hp e0 G (H 0) he0
  let L0 : FormalLevel G Jv (H 0) :=
    { Gn := G0, Γ := Γ0, hΓ0 := hΓ0, hstar := hstar0, hker := hker0, hinj := hinj0,
      hinv := hinv0, hjac := hjac0 }
  let build : (n : ℕ) → FormalLevel G Jv (H n) :=
    Nat.rec L0 (fun n Ln => Classical.choose (hstep_exists n Ln))
  refine ⟨build, ⟨fun n => Classical.choice (Classical.choose_spec (hstep_exists n (build n)))⟩⟩

/-- **Raynaud–Faltings Formal Tower Stabilization Theorem over `𝒪_v = v.adicCompletionIntegers K`:**
For any integral formal group law `G` over `𝒪_v` and any saturated nested chain of finite
`p`-subgroups `H_0 ≤ H_1 ≤ … ⊆ G(𝔪_v)` with `p • H_{n+1} ≤ H_n`, the quotient formal tower
`(G_n, Γ_n, ψ_n, ν_n)` satisfies:
1. Eventual stabilization of the step differential lattice quotients `dΓ_n(𝒪_v^g) ⧸ dΓ_{n+1}(𝒪_v^g)`
   both in `𝒪_v`-linear isomorphism class and in cardinality for all `n ≥ n₀`;
2. Exact local duality balance `#(dΓ_n(𝒪_v^g) ⧸ dΓ_{n+1}(𝒪_v^g)) * #(𝒪_v^g ⧸ dν_n(𝒪_v^g)) =
   #(𝒪_v^g ⧸ p • 𝒪_v^g)` at every level `n`. -/
theorem formal_tower_stabilizes {p : ℕ} (hp : p.Prime) (G : IntFGL Av σ)
    (H : ℕ → AddSubgroup (G.Pt Jv))
    (hle : ∀ n, H n ≤ H (n + 1))
    (hcard : ∀ n, ∃ e, Nat.card (H n) = p ^ e)
    (hstep_p : ∀ n, ∀ s ∈ H (n + 1), p • s ∈ H n)
    (hsat : ∃ M, ∀ n ≥ M, ∀ s ∈ H (n + 2), p • s ∈ H n → s ∈ H (n + 1)) :
    ∃ (L : ∀ n, FormalLevel G Jv (H n)) (S : ∀ n, FormalStep (L n) (L (n + 1)) p) (n₀ : ℕ),
      (∀ n ≥ n₀,
        Nonempty ((LinearMap.range (jacMap (L n).Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap (L n).Γ)).subtype
              (LinearMap.range (jacMap (L (n + 1)).Γ))) ≃ₗ[Av]
          (LinearMap.range (jacMap (L n₀).Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap (L n₀).Γ)).subtype
              (LinearMap.range (jacMap (L (n₀ + 1)).Γ)))) ∧
        Nat.card (LinearMap.range (jacMap (L n).Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap (L n).Γ)).subtype
              (LinearMap.range (jacMap (L (n + 1)).Γ))) =
          Nat.card (LinearMap.range (jacMap (L n₀).Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap (L n₀).Γ)).subtype
              (LinearMap.range (jacMap (L (n₀ + 1)).Γ)))) ∧
      (∀ n,
        Nat.card (LinearMap.range (jacMap (L n).Γ) ⧸
            Submodule.comap (LinearMap.range (jacMap (L n).Γ)).subtype
              (LinearMap.range (jacMap (L (n + 1)).Γ))) *
          Nat.card ((σ → Av) ⧸ LinearMap.range (jacMap (S n).ν)) =
          Nat.card ((σ → Av) ⧸ LinearMap.range ((p : Av) • (LinearMap.id : (σ → Av) →ₗ[Av] (σ → Av))))) := by
  obtain ⟨L, ⟨S⟩⟩ := buildFormalTower v hp G H hle hcard hstep_p
  obtain ⟨n₀, hn₀⟩ := formal_tower_stabilizes_abstract hp hcard hstep_p hsat L S
  exact ⟨L, S, n₀, hn₀, fun n => formal_step_dual_card_mul (S n)⟩

end AdicIntStabilization

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

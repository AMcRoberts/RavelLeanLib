/- Ravel Project, various models
**Raynaud–Faltings Formal Tower Stabilization and Local Step-Duality Balance over `𝒪_v`.**

Given any integral formal group law `G : IntFGL 𝒪_v σ` over `𝒪_v = v.adicCompletionIntegers K`
and any nested chain of finite `p`-subgroups `H_0 ≤ H_1 ≤ … ⊆ G(𝔪_v)` with `p • H_{n+1} ≤ H_n`
and eventual saturation (`∀ n ≥ M, ∀ s ∈ H_{n+2}, p • s ∈ H_n → s ∈ H_{n+1}`):

* `FormalLevel`, `FormalStep`, `formalQuotientTower`: recursive construction of the quotient formal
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
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalTowerAbstract
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology IsLocalRing IsDedekindDomain

section AdicIntStabilization
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) {σ : Type*} [Fintype σ] [DecidableEq σ]

local notation "Av" => v.adicCompletionIntegers K
local notation "Jv" => adicMaxTopNil (K := K) v

/-- The recursive formal quotient tower `(G_n, Γ_n, ψ_n, ν_n)` over
`𝒪_v = v.adicCompletionIntegers K`. -/
def formalQuotientTower {p : ℕ} (hp : p.Prime) (G : IntFGL Av σ)
    (H : ℕ → AddSubgroup (G.Pt Jv))
    (hle : ∀ n, H n ≤ H (n + 1))
    (hcard : ∀ n, ∃ e, Nat.card (H n) = p ^ e)
    (hstep_p : ∀ n, ∀ s ∈ H (n + 1), p • s ∈ H n) :
    Σ (L : ∀ n, FormalLevel G Jv (H n)), ∀ n, FormalStep (L n) (L (n + 1)) p := by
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
  have initial : Nonempty (FormalLevel G Jv (H 0)) := by
    obtain ⟨e0, he0⟩ := hcard 0
    obtain ⟨Γ0, hΓ0, G0, hstar0, hker0, hinj0, hinv0, hjac0, _⟩ :=
      IntFGL.quotient_subgroup_adicInt v hp e0 G (H 0) he0
    exact ⟨⟨G0, Γ0, hΓ0, hstar0, hker0, hinj0, hinv0, hjac0⟩⟩
  let build : (n : ℕ) → FormalLevel G Jv (H n) :=
    Nat.rec (Classical.choice initial) (fun n Ln => Classical.choose (hstep_exists n Ln))
  exact ⟨build, fun n => Classical.choice (Classical.choose_spec (hstep_exists n (build n)))⟩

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
    let T := formalQuotientTower v hp G H hle hcard hstep_p
    let L := T.1
    let S := T.2
    ∃ n₀ : ℕ,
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
  let T := formalQuotientTower v hp G H hle hcard hstep_p
  obtain ⟨n₀, hn₀⟩ := formal_tower_stabilizes_abstract hp hcard hstep_p hsat T.1 T.2
  exact ⟨n₀, hn₀, fun n => formal_step_dual_card_mul (T.2 n)⟩

/-- Stabilization and local duality for the intrinsic indices of the given subgroups. -/
theorem formal_tower_indices_stabilize {p : ℕ} (hp : p.Prime) (G : IntFGL Av σ)
    (H : ℕ → AddSubgroup (G.Pt Jv))
    (hle : ∀ n, H n ≤ H (n + 1))
    (hcard : ∀ n, ∃ e, Nat.card (H n) = p ^ e)
    (hstep_p : ∀ n, ∀ s ∈ H (n + 1), p • s ∈ H n)
    (hsat : ∃ M, ∀ n ≥ M, ∀ s ∈ H (n + 2), p • s ∈ H n → s ∈ H (n + 1)) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      Nat.card (formalStepQuotient G Jv (H n) (H (n + 1))) =
        Nat.card (formalStepQuotient G Jv (H n₀) (H (n₀ + 1)))) ∧
    (∀ n, Nat.card (formalStepQuotient G Jv (H n) (H (n + 1))) *
      formalDualCard G Jv (H n) (H (n + 1)) p =
        Nat.card ((σ → Av) ⧸
          LinearMap.range ((p : Av) • (LinearMap.id : (σ → Av) →ₗ[Av] (σ → Av))))) := by
  let T := formalQuotientTower v hp G H hle hcard hstep_p
  have hstep (n : ℕ) :
      Nat.card (formalStepQuotient G Jv (H n) (H (n + 1))) =
        Nat.card (LinearMap.range (jacMap (T.1 n).Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap (T.1 n).Γ)).subtype
            (LinearMap.range (jacMap (T.1 (n + 1)).Γ))) := by
    unfold formalStepQuotient
    rw [formalInvariantLattice_eq_range (T.1 n), formalInvariantLattice_eq_range (T.1 (n + 1))]
  obtain ⟨n₀, hn₀, hdual⟩ := formal_tower_stabilizes v hp G H hle hcard hstep_p hsat
  refine ⟨⟨n₀, fun n hn => ?_⟩, fun n => ?_⟩
  · rw [hstep, hstep]
    exact (hn₀ n hn).2
  · rw [hstep, formalDualCard_eq (T.2 n)]
    exact hdual n

end AdicIntStabilization

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

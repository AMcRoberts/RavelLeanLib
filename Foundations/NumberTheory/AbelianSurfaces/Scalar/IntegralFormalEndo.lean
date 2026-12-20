/- Ravel Project, various models
**Formal multiplication `[k]_G` and the dual step isogeny `ν : G_{n+1} → G_n` with `ν ∘ ψ = [p]`.**

* `subst_twoPt_injective`: if `subst ψ` is injective on `A⟦σ⟧`, then `subst (twoPt ψ)` is
  injective on `A⟦σ ⊕ σ⟧`.
* `IntFGL.fAdd`, `IntFGL.fAdd_assoc`, `IntFGL.fAdd_comm`, `IntFGL.fAdd_zero`, `IntFGL.zero_fAdd`:
  formal addition of zero-constant-term series tuples via `G.F`.
* `IntFGL.nsmulSeries G k`: formal `[k]`-endomorphism of `G`, with `nsmulSeries_hom`,
  `ptHom_nsmulSeries` (`ptHom [k] s = k • s`), `trans_nsmulSeries_of_torsion`
  (`k • s = 0 ⇒ T_s([k]_G) = [k]_G`), and `jacMap_nsmulSeries` (`jacMap [k]_G = k • id`).
* `IntFGL.exists_dualStep`: if `ψ : G → G'` has `A⟦X⟧^H = A⟦ψ⟧` and `p • H = 0`, then `[p]_G`
  factors uniquely through `ψ` as a formal group homomorphism `ν : G' → G` satisfying
  `ν ∘ ψ = [p]_G`, `ψ ∘ ν = [p]_{G'}`, `ptHom ν (ptHom ψ s) = p • s`, and
  `jacMap ψ ∘ jacMap ν = p • id = jacMap ν ∘ jacMap ψ`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientDVR
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section TwoPtInjective
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

private def splitL (γ : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => γ (Sum.inl i))

private def splitR (γ : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => γ (Sum.inr i))

private def joinLR (α β : σ →₀ ℕ) : σ ⊕ σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim α β)

private theorem joinLR_split (γ : σ ⊕ σ →₀ ℕ) : joinLR (splitL γ) (splitR γ) = γ := by
  ext k; rcases k with i | i <;> simp [joinLR, splitL, splitR]

private theorem splitL_joinLR (α β : σ →₀ ℕ) : splitL (joinLR α β) = α := by
  ext i; simp [joinLR, splitL]

private theorem splitR_joinLR (α β : σ →₀ ℕ) : splitR (joinLR α β) = β := by
  ext i; simp [joinLR, splitR]

private theorem mapDomain_inl_eq (α : σ →₀ ℕ) :
    Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) α = joinLR α 0 := by
  ext k
  rcases k with i | i
  · change Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) α (Function.Embedding.inl i) = α i
    exact Finsupp.mapDomain_apply (Function.Embedding.inl).injective α i
  · simp [joinLR, Finsupp.mapDomain_of_notMem_range]

private theorem mapDomain_inr_eq (β : σ →₀ ℕ) :
    Finsupp.mapDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) β = joinLR 0 β := by
  ext k
  rcases k with i | i
  · simp [joinLR, Finsupp.mapDomain_of_notMem_range]
  · change Finsupp.mapDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) β (Function.Embedding.inr i) = β i
    exact Finsupp.mapDomain_apply (Function.Embedding.inr).injective β i

/-- Extract the `V^β`-slice of `f ∈ A⟦σ ⊕ σ⟧` as a series in `A⟦σ⟧`. -/
def sliceL (f : MvPowerSeries (σ ⊕ σ) A) (β : σ →₀ ℕ) : MvPowerSeries σ A :=
  fun α => coeff (joinLR α β) f

private theorem coeff_sliceL (f : MvPowerSeries (σ ⊕ σ) A) (β α : σ →₀ ℕ) :
    coeff α (sliceL f β) = coeff (joinLR α β) f := rfl

private theorem coeff_rename_inl_eq (g : MvPowerSeries σ A) (α : σ →₀ ℕ) :
    coeff (joinLR α 0) (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) g) = coeff α g := by
  rw [← mapDomain_inl_eq, coeff_rename]
  refine (Finset.sum_eq_single α (fun δ hδ hne => ?_) (fun hnot => ?_)).trans rfl
  · exfalso
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hδ
    exact hne (Finsupp.mapDomain_injective (Function.Embedding.inl).injective hδ)
  · exfalso
    apply hnot
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]

private theorem coeff_rename_inl_ne (g : MvPowerSeries σ A) (d : σ ⊕ σ →₀ ℕ)
    (hnot : ∀ δ : σ →₀ ℕ, Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) δ ≠ d) :
    coeff d (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) g) = 0 := by
  rw [coeff_rename]
  refine Finset.sum_eq_zero fun δ hδ => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hδ
  exact absurd hδ (hnot δ)

private theorem prod_X_inr_eq_monomial (β : σ →₀ ℕ) :
    (β.prod fun j k => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A) ^ k) =
      monomial (joinLR 0 β) (1 : A) := by
  induction β using Finsupp.induction with
  | zero =>
    have h0 : joinLR (0 : σ →₀ ℕ) 0 = 0 := by ext k; rcases k with i | i <;> simp [joinLR]
    rw [Finsupp.prod_zero_index, h0, monomial_zero_eq_C, map_one]
  | single_add j n b hjb hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih]
    have hsing : ((Finsupp.single j n).prod fun x k =>
        (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) A) ^ k) = (X (Sum.inr j)) ^ n :=
      Finsupp.prod_single_index (pow_zero _)
    rw [hsing]
    have hpow : (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A) ^ n =
        monomial (Finsupp.single (Sum.inr j) n) (1 : A) := by
      clear hn hsing
      induction n with
      | zero => simp [monomial_zero_eq_C]
      | succ m ihm =>
        rw [pow_succ, ihm, show (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A) =
          monomial (Finsupp.single (Sum.inr j) 1) 1 from rfl, monomial_mul_monomial, mul_one,
          ← Finsupp.single_add]
    have hadd : joinLR (0 : σ →₀ ℕ) (Finsupp.single j n + b) =
        Finsupp.single (Sum.inr j) n + joinLR 0 b := by
      ext k; rcases k with i | i <;> simp [joinLR, Finsupp.single_apply]
    rw [hpow, monomial_mul_monomial, one_mul, hadd]

private theorem coeff_rename_inl_mul_X_inr (g : MvPowerSeries σ A) (β α γ : σ →₀ ℕ) :
    coeff (joinLR α γ) (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) g *
        (β.prod fun j k => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A) ^ k)) =
      if γ = β then coeff α g else 0 := by
  rw [prod_X_inr_eq_monomial, coeff_mul_monomial]
  split_ifs with hle hgb hgb
  · have hsub : joinLR α γ - joinLR 0 β = joinLR α 0 := by
      subst hgb; ext k; rcases k with i | i <;> simp [joinLR]
    rw [hsub, coeff_rename_inl_eq, mul_one]
  · have hnot : ∀ δ : σ →₀ ℕ, Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) δ ≠
        joinLR α γ - joinLR 0 β := by
      intro δ hδ
      apply hgb
      ext i
      have hle_i : β i ≤ γ i := by simpa [joinLR] using hle (Sum.inr i)
      have h0 : (joinLR α γ - joinLR 0 β) (Sum.inr i) = 0 := by
        rw [← hδ, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩; exact Sum.inl_ne_inr hj
      have hsub : (joinLR α γ - joinLR 0 β) (Sum.inr i) = γ i - β i := by simp [joinLR]
      rw [hsub] at h0
      omega
    rw [coeff_rename_inl_ne g _ hnot, zero_mul]
  · exfalso; subst hgb; apply hle
    intro k; rcases k with i | i <;> simp [joinLR]
  · rfl

private theorem prod_blockPt_inl {ψ : σ → MvPowerSeries σ A} (γ : σ ⊕ σ →₀ ℕ) :
    (γ.prod fun k e => blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ k ^ e) =
      rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) ((splitL γ).prod fun i e => ψ i ^ e) *
        ((splitR γ).prod fun j e => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A) ^ e) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
    map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by rw [pow_zero, map_one]),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    change blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ (Sum.inl i) ^ γ (Sum.inl i) =
      rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (ψ i ^ splitL γ i)
    rw [map_pow]
    congr 1
    exact blockPt_apply (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ i
  · refine Finset.prod_congr rfl fun j _ => ?_
    change blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ (Sum.inr j) ^ γ (Sum.inr j) =
      X (Sum.inr j) ^ splitR γ j
    rw [blockPt_apply_of_notMem (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ fun i hi => Sum.inl_ne_inr hi]
    rfl

private theorem coeff_subst_blockPt_inl {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ i, constantCoeff (ψ i) = 0) (f : MvPowerSeries (σ ⊕ σ) A) (α β : σ →₀ ℕ) :
    coeff (joinLR α β) (MvPowerSeries.subst (blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ) f) =
      coeff α (MvPowerSeries.subst ψ (sliceL f β)) := by
  have hψ := hasSubst_of_constantCoeff_zero hψ0
  have hb := hasSubst_blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) hψ0
  rw [MvPowerSeries.coeff_subst hb, MvPowerSeries.coeff_subst hψ]
  let g : (σ →₀ ℕ) → A := fun δ =>
    coeff (joinLR δ β) f • coeff α (δ.prod fun i m => ψ i ^ m)
  let F : (σ ⊕ σ →₀ ℕ) → A := fun γ =>
    coeff γ f • coeff (joinLR α β)
      (γ.prod fun k m => blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ k ^ m)
  have hF : ∀ γ, F γ = if splitR γ = β then g (splitL γ) else 0 := fun γ => by
    simp only [F, g, prod_blockPt_inl, coeff_rename_inl_mul_X_inr]
    by_cases hr : splitR γ = β
    · rw [if_pos hr.symm, if_pos hr]
      have hj : joinLR (splitL γ) β = γ := by rw [← hr, joinLR_split]
      rw [hj]
    · rw [if_neg (Ne.symm hr), if_neg hr, smul_zero]
  have hg_eq : (fun δ : σ →₀ ℕ => coeff δ (sliceL f β) • coeff α (δ.prod fun i m => ψ i ^ m)) = g :=
    rfl
  have hfin : (Function.support g).Finite := MvPowerSeries.coeff_subst_finite hψ (sliceL f β) α
  have hfinF : (Function.support F).Finite := by
    refine (hfin.image fun δ => joinLR δ β).subset fun γ hγ => ?_
    rw [Function.mem_support, hF] at hγ
    by_cases hr : splitR γ = β
    · rw [if_pos hr] at hγ
      exact ⟨splitL γ, hγ, by dsimp; rw [← hr, joinLR_split]⟩
    · rw [if_neg hr] at hγ; exact absurd rfl hγ
  change (∑ᶠ γ, F γ) = ∑ᶠ δ, g δ
  rw [finsum_eq_sum _ hfinF, finsum_eq_sum _ hfin]
  refine Finset.sum_bij (fun γ _ => splitL γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ ⊢
    rw [Function.mem_support, hF] at hγ
    split_ifs at hγ with hr
    · exact hγ
    · exact absurd rfl hγ
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    rw [Set.Finite.mem_toFinset, Function.mem_support, hF] at hγ₁ hγ₂
    have hr₁ : splitR γ₁ = β := by by_contra h; rw [if_neg h] at hγ₁; exact hγ₁ rfl
    have hr₂ : splitR γ₂ = β := by by_contra h; rw [if_neg h] at hγ₂; exact hγ₂ rfl
    rw [← joinLR_split γ₁, ← joinLR_split γ₂, heq, hr₁, hr₂]
  · intro δ hδ
    rw [Set.Finite.mem_toFinset] at hδ
    refine ⟨joinLR δ β, ?_, splitL_joinLR δ β⟩
    rw [Set.Finite.mem_toFinset, Function.mem_support, hF, splitR_joinLR, if_pos rfl, splitL_joinLR]
    exact hδ
  · intro γ hγ
    rw [Set.Finite.mem_toFinset, Function.mem_support, hF] at hγ
    have hr : splitR γ = β := by by_contra h; rw [if_neg h] at hγ; exact hγ rfl
    rw [hF, if_pos hr]

theorem subst_blockPt_inl_injective {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst ψ : MvPowerSeries σ A → MvPowerSeries σ A)) :
    Function.Injective (MvPowerSeries.subst (blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ) :
      MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A) := by
  intro f g hfg
  ext γ
  rw [← joinLR_split γ]
  have hslice : sliceL f (splitR γ) = sliceL g (splitR γ) := hinj <| by
    ext α
    rw [← coeff_subst_blockPt_inl hψ0, ← coeff_subst_blockPt_inl hψ0, hfg]
  exact congrArg (coeff (splitL γ)) hslice

theorem subst_blockPt_inr_injective {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst ψ : MvPowerSeries σ A → MvPowerSeries σ A)) :
    Function.Injective (MvPowerSeries.subst (blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) ψ) :
      MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A) := by
  let sw : (σ ⊕ σ) ≃ (σ ⊕ σ) := Equiv.sumComm σ σ
  have hcomm : ∀ f : MvPowerSeries (σ ⊕ σ) A,
      rename sw.toEmbedding (MvPowerSeries.subst (blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) ψ) f) =
        MvPowerSeries.subst (blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ)
          (rename sw.toEmbedding f) := by
    intro f
    have hbr := hasSubst_blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) hψ0
    have hbl := hasSubst_blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) hψ0
    rw [rename_eq_subst, subst_comp_subst_apply hbr (HasSubst.X_comp _),
      subst_rename_pt sw.toEmbedding hbl]
    congr 1
    funext k
    rcases k with i | j
    · rw [blockPt_apply_of_notMem (Function.Embedding.inr : σ ↪ σ ⊕ σ) ψ
        (fun j hj => Sum.inr_ne_inl hj), subst_X (HasSubst.X_comp _)]
      change X (Sum.inr i) = blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ (Sum.inr i)
      rw [blockPt_apply_of_notMem (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ
        (fun j hj => Sum.inl_ne_inr hj)]
    · change MvPowerSeries.subst (X ∘ sw)
        (blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) ψ (Sum.inr j)) =
        blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) ψ (Sum.inl j)
      rw [show (Sum.inr j : σ ⊕ σ) = (Function.Embedding.inr : σ ↪ σ ⊕ σ) j from rfl,
        blockPt_apply, show (Sum.inl j : σ ⊕ σ) = (Function.Embedding.inl : σ ↪ σ ⊕ σ) j from rfl,
        blockPt_apply, ← rename_eq_subst]
      exact (DFunLike.congr_fun (rename_comp_rename (R := A)
        (f := (Function.Embedding.inr : σ ↪ σ ⊕ σ)) (g := sw)) (ψ j))
  intro f g hfg
  have h1 : rename sw.toEmbedding f = rename sw.toEmbedding g :=
    subst_blockPt_inl_injective hψ0 hinj (by rw [← hcomm, ← hcomm, hfg])
  have h2 := congrArg (rename sw.symm.toEmbedding) h1
  simpa [rename_comp_rename] using h2

/-- **Injectivity of `subst ψ` propagates to `subst (twoPt ψ)` unconditionally.** -/
theorem subst_twoPt_injective {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst ψ : MvPowerSeries σ A → MvPowerSeries σ A)) :
    Function.Injective (MvPowerSeries.subst (twoPt ψ) :
      MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A) := fun f g hfg =>
  subst_blockPt_inr_injective hψ0 hinj (subst_blockPt_inl_injective hψ0 hinj
    (by rwa [← subst_twoPt_eq hψ0, ← subst_twoPt_eq hψ0]))

end TwoPtInjective

section FormalEndo
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

namespace IntFGL

/-- Formal addition of two zero-constant-term series tuples via `G.F`. -/
def fAdd (G : IntFGL A σ) {ρ : Type*} (a b : σ → MvPowerSeries ρ A) : σ → MvPowerSeries ρ A :=
  fun i => MvPowerSeries.subst (Sum.elim a b) (G.F i)

theorem constantCoeff_fAdd (G : IntFGL A σ) {ρ : Type*} {a b : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : σ) :
    constantCoeff (G.fAdd a b i) = 0 :=
  constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero (fun k => by rcases k with k | k <;> [exact ha k; exact hb k]))
    (fun k => by rcases k with k | k <;> [exact ha k; exact hb k]) (G.F0 i)

theorem fAdd_comm (G : IntFGL A σ) {ρ : Type*} {a b : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    G.fAdd a b = G.fAdd b a := by
  funext i
  unfold fAdd
  have hab : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero fun k => by
    rcases k with k | k <;> [exact ha k; exact hb k]
  have hsw : HasSubst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
      (fun j => X (Sum.inl j))) := hasSubst_of_constantCoeff_zero fun k => by
    rcases k with k | k <;> exact constantCoeff_X _
  conv_lhs => rw [G.comm i]
  rw [subst_comp_subst_apply hsw hab]
  congr 1
  funext k
  rcases k with k | k <;> simp [subst_X hab]

theorem fAdd_assoc (G : IntFGL A σ) {ρ : Type*} {a b c : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) :
    G.fAdd (G.fAdd a b) c = G.fAdd a (G.fAdd b c) := by
  funext i
  unfold fAdd
  let e3 : σ ⊕ (σ ⊕ σ) → MvPowerSeries ρ A := Sum.elim a (Sum.elim b c)
  have he3 : HasSubst e3 := hasSubst_of_constantCoeff_zero fun k => by
    rcases k with k | k | k <;> [exact ha k; exact hb k; exact hc k]
  have hUV : HasSubst (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hVW : HasSubst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hL : HasSubst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F j)) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_subst_eq_zero hUV
          (fun m => by rcases m with m | m <;> exact constantCoeff_X _) (G.F0 k)
      · exact constantCoeff_X _
  have hR : HasSubst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F j))) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X _
      · exact constantCoeff_subst_eq_zero hVW
          (fun m => by rcases m with m | m <;> exact constantCoeff_X _) (G.F0 k)
  have h1 := congrArg (MvPowerSeries.subst e3) (G.assoc i)
  rw [subst_comp_subst_apply hL he3, subst_comp_subst_apply hR he3] at h1
  convert h1 using 2 <;> funext k <;> rcases k with k | k
  · rw [Sum.elim_inl, Sum.elim_inl, subst_comp_subst_apply hUV he3]
    congr 1; funext m; rcases m with m | m <;> simp [FGLData.blockU, FGLData.blockV, subst_X he3, e3]
  · simp [FGLData.blockW, subst_X he3, e3]
  · simp [FGLData.blockU, subst_X he3, e3]
  · rw [Sum.elim_inr, Sum.elim_inr, subst_comp_subst_apply hVW he3]
    congr 1; funext m; rcases m with m | m <;> simp [FGLData.blockV, FGLData.blockW, subst_X he3, e3]

theorem fAdd_zero (G : IntFGL A σ) {ρ : Type*} {a : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) : G.fAdd a 0 = a := by
  funext i
  unfold fAdd
  have h := congrArg (MvPowerSeries.subst a) (G.unitL i)
  rw [killCompl_inl_eq_subst, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> simp)
    (hasSubst_of_constantCoeff_zero ha), subst_X (hasSubst_of_constantCoeff_zero ha)] at h
  convert h using 2
  funext k; rcases k with k | k
  · simp [subst_X (hasSubst_of_constantCoeff_zero ha)]
  · change (0 : MvPowerSeries ρ A) = MvPowerSeries.subst a (0 : MvPowerSeries σ A)
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero ha), map_zero]

theorem zero_fAdd (G : IntFGL A σ) {ρ : Type*} {b : σ → MvPowerSeries ρ A}
    (hb : ∀ i, constantCoeff (b i) = 0) : G.fAdd 0 b = b := by
  have h0 : ∀ i : σ, constantCoeff ((0 : σ → MvPowerSeries ρ A) i) = 0 := fun _ => map_zero _
  rw [G.fAdd_comm h0 hb, G.fAdd_zero hb]

theorem fAdd_fAdd_comm (G : IntFGL A σ) {ρ : Type*} {a b c d : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) (hd : ∀ i, constantCoeff (d i) = 0) :
    G.fAdd (G.fAdd a b) (G.fAdd c d) = G.fAdd (G.fAdd a c) (G.fAdd b d) := by
  have hcd := G.constantCoeff_fAdd hc hd
  have hbd := G.constantCoeff_fAdd hb hd
  rw [G.fAdd_assoc ha hb hcd, ← G.fAdd_assoc hb hc hd, G.fAdd_comm hb hc,
    G.fAdd_assoc hc hb hd, ← G.fAdd_assoc ha hc hbd]

theorem subst_fAdd (G : IntFGL A σ) {ρ τ : Type*} {a b : σ → MvPowerSeries ρ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    {e : ρ → MvPowerSeries τ A} (he : HasSubst e) (i : σ) :
    MvPowerSeries.subst e (G.fAdd a b i) =
      G.fAdd (fun j => MvPowerSeries.subst e (a j)) (fun j => MvPowerSeries.subst e (b j)) i := by
  unfold fAdd
  have hab : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero fun k => by
    rcases k with k | k <;> [exact ha k; exact hb k]
  rw [subst_comp_subst_apply hab he]
  congr 1; funext k; rcases k with k | k <;> rfl

/-- **Formal multiplication by `k`**: `[0]_G = 0`, `[k+1]_G = F([k]_G, X)`. -/
def nsmulSeries (G : IntFGL A σ) : ℕ → σ → MvPowerSeries σ A
  | 0 => 0
  | k + 1 => G.fAdd (nsmulSeries G k) X

theorem nsmulSeries_zero (G : IntFGL A σ) (i : σ) : G.nsmulSeries 0 i = 0 := rfl

theorem nsmulSeries_succ (G : IntFGL A σ) (k : ℕ) (i : σ) :
    G.nsmulSeries (k + 1) i = G.fAdd (G.nsmulSeries k) X i := rfl

theorem constantCoeff_nsmulSeries (G : IntFGL A σ) :
    ∀ (k : ℕ) (i : σ), constantCoeff (G.nsmulSeries k i) = 0
  | 0, _ => map_zero _
  | k + 1, i => G.constantCoeff_fAdd (constantCoeff_nsmulSeries G k) constantCoeff_X i

/-- **`[k]_G` is a formal group endomorphism `G → G`.** -/
theorem nsmulSeries_hom (G : IntFGL A σ) : ∀ (k : ℕ) (i : σ),
    MvPowerSeries.subst (twoPt (G.nsmulSeries k)) (G.F i) =
      MvPowerSeries.subst G.F (G.nsmulSeries k i)
  | 0, i => by
    have h0 : twoPt (G.nsmulSeries 0) = (0 : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A) := by
      funext k; rcases k with k | k <;> simp [twoPt, nsmulSeries_zero]
    rw [h0, nsmulSeries_zero, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero G.F0), map_zero]
    have hF := G.fAdd_zero (ρ := σ ⊕ σ) (a := 0) (fun _ => map_zero _)
    have hsub : MvPowerSeries.subst (0 : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A) (G.F i) =
        G.fAdd (0 : σ → MvPowerSeries (σ ⊕ σ) A) 0 i := by
      unfold fAdd; congr 1; funext k; rcases k with k | k <;> rfl
    rw [hsub, hF]; rfl
  | k + 1, i => by
    have ih := nsmulSeries_hom G k
    have hF := hasSubst_of_constantCoeff_zero G.F0
    have hk0 := G.constantCoeff_nsmulSeries k
    have hk10 := G.constantCoeff_nsmulSeries (k + 1)
    have hsub_two : ∀ (g : σ → MvPowerSeries σ A) (_ : ∀ j, constantCoeff (g j) = 0),
        MvPowerSeries.subst (twoPt g) (G.F i) =
          G.fAdd (fun j => rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (g j))
            (fun j => rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (g j)) i := fun _ _ => rfl
    have hren : ∀ (e : σ ↪ σ ⊕ σ) (j : σ),
        rename e (G.nsmulSeries (k + 1) j) =
          G.fAdd (fun m => rename e (G.nsmulSeries k m)) (fun m => X (e m)) j := fun e j => by
      rw [nsmulSeries_succ, rename_eq_subst, G.subst_fAdd hk0 constantCoeff_X (HasSubst.X_comp e)]
      congr 1
      · funext m; exact (rename_eq_subst e _).symm
      · funext m; exact subst_X (HasSubst.X_comp e) m
    have hL : MvPowerSeries.subst (twoPt (G.nsmulSeries (k + 1))) (G.F i) =
        G.fAdd
          (G.fAdd (fun m => rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (G.nsmulSeries k m))
            (fun m => X (Sum.inl m)))
          (G.fAdd (fun m => rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (G.nsmulSeries k m))
            (fun m => X (Sum.inr m))) i := by
      rw [hsub_two _ hk10]
      congr 1
      · funext j; exact hren Function.Embedding.inl j
      · funext j; exact hren Function.Embedding.inr j
    have hR : MvPowerSeries.subst G.F (G.nsmulSeries (k + 1) i) =
        G.fAdd
          (G.fAdd (fun m => rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (G.nsmulSeries k m))
            (fun m => rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (G.nsmulSeries k m)))
          (G.fAdd (fun m => X (Sum.inl m)) (fun m => X (Sum.inr m))) i := by
      rw [nsmulSeries_succ, G.subst_fAdd hk0 constantCoeff_X hF]
      congr 1
      · funext m; rw [← ih m]; rfl
      · funext m
        rw [subst_X hF]
        have hFself : G.fAdd (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) A))
            (fun j => X (Sum.inr j)) m = G.F m := by
          unfold fAdd
          have : Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) A))
              (fun j => X (Sum.inr j)) = (X : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A) := by
            funext x; rcases x with x | x <;> rfl
          rw [this, subst_self]; rfl
        exact hFself.symm
    rw [hL, hR]
    exact congrFun (G.fAdd_fAdd_comm
      (fun m => by rw [constantCoeff_rename, hk0])
      (fun _ => constantCoeff_X _)
      (fun m => by rw [constantCoeff_rename, hk0])
      (fun _ => constantCoeff_X _)) i

/-- **Linear part of `G.fAdd a b`**: `linPart (F(a, b)_i) = linPart (a i) + linPart (b i)`. -/
theorem linPart_fAdd (G : IntFGL A σ) {a b : σ → MvPowerSeries σ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : σ) :
    linPart (G.fAdd a b i) = linPart (a i) + linPart (b i) := by
  have hab0 : ∀ k : σ ⊕ σ, constantCoeff (Sum.elim a b k) = 0 := fun k => by
    rcases k with k | k <;> [exact ha k; exact hb k]
  have hab : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero hab0
  have hord := G.F_sub_mem_ord2 i
  have hsub : G.fAdd a b i - (a i + b i) ∈ ordIdeal 2 := by
    have h1 : MvPowerSeries.subst (Sum.elim a b) (G.F i - X (Sum.inl i) - X (Sum.inr i)) ∈
        ordIdeal 2 := by
      have h2 := hord
      obtain ⟨g, hg, hgsum⟩ := exists_eq_sum_X_mul (r := 1) h2
      rw [hgsum, ← coe_substAlgHom hab, map_sum]
      refine Ideal.sum_mem _ fun k _ => ?_
      rw [map_mul, coe_substAlgHom, subst_X hab]
      have hk1 : Sum.elim a b k ∈ ordIdeal 1 := mem_ordIdeal_one.mpr (hab0 k)
      have hgk1 : MvPowerSeries.subst (Sum.elim a b) (g k) ∈ ordIdeal 1 :=
        mem_ordIdeal_one.mpr (constantCoeff_subst_eq_zero hab hab0 (mem_ordIdeal_one.mp (hg k)))
      exact mul_mem_ordIdeal hk1 hgk1
    have h2 : MvPowerSeries.subst (Sum.elim a b)
        (G.F i - X (Sum.inl i) - X (Sum.inr i)) = G.fAdd a b i - (a i + b i) := by
      rw [← coe_substAlgHom hab, map_sub, map_sub, coe_substAlgHom, subst_X hab, subst_X hab]
      change G.fAdd a b i - a i - b i = G.fAdd a b i - (a i + b i)
      ring
    rwa [h2] at h1
  have h0 := linPart_eq_zero_of_ord2 hsub
  rw [map_sub, map_add, sub_eq_zero] at h0
  exact h0

/-- **Jacobian of `[k]_G` is `k • id`.** -/
theorem jacMap_nsmulSeries (G : IntFGL A σ) : ∀ k : ℕ, jacMap (G.nsmulSeries k) = (k : A) • LinearMap.id
  | 0 => by
    ext j i
    simp [jacMap_apply, nsmulSeries_zero]
  | k + 1 => by
    have ih := jacMap_nsmulSeries G k
    ext j i
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Nat.cast_succ, add_smul, one_smul]
    simp only [jacMap_apply, nsmulSeries_succ]
    have hl := G.linPart_fAdd (G.constantCoeff_nsmulSeries k) constantCoeff_X
    have hsum : (∑ x, (Pi.single j (1 : A) : σ → A) x • linPart (G.fAdd (G.nsmulSeries k) X x)) i =
        (∑ x, (Pi.single j (1 : A) : σ → A) x * linPart (G.nsmulSeries k x) i) +
          (∑ x, (Pi.single j (1 : A) : σ → A) x * (Pi.single x (1 : A) : σ → A) i) := by
      simp only [hl, linPart_X, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
    change (∑ x, (Pi.single j (1 : A) : σ → A) x • linPart (G.fAdd (G.nsmulSeries k) X x)) i =
      (k : A) * (Pi.single j (1 : A) : σ → A) i + (Pi.single j (1 : A) : σ → A) i
    rw [hsum]
    congr 1
    · have := congrArg (fun (L : (σ → A) →ₗ[A] (σ → A)) => L (Pi.single j (1 : A)) i) ih
      simpa [jacMap_apply, Finset.sum_apply] using this
    · simp [Pi.single_apply]

end IntFGL
end FormalEndo

section DualStep
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

namespace IntFGL
variable (G : IntFGL A σ) (J : TopNilIdeal A)

/-- **On points, `ptHom [k]_G s = k • s`.** -/
theorem ptHom_nsmulSeries (k : ℕ) (s : G.Pt J) :
    G.ptHom J (G.constantCoeff_nsmulSeries k) G (G.nsmulSeries_hom k) s = k • s := by
  induction k with
  | zero =>
    apply Pt.ext; funext i
    change aeval (hasEval_pt J s.2) (0 : MvPowerSeries σ A) = 0
    exact map_zero _
  | succ k ih =>
    rw [succ_nsmul]
    apply Pt.ext; funext i
    change aeval (hasEval_pt J s.2) (G.fAdd (G.nsmulSeries k) X i) =
      G.add J (k • s).1 s.1 (k • s).2 s.2 i
    unfold fAdd add
    have hlim : HasSubst (Sum.elim (G.nsmulSeries k) (X : σ → MvPowerSeries σ A)) :=
      hasSubst_of_constantCoeff_zero fun m => by
        rcases m with m | m <;> [exact G.constantCoeff_nsmulSeries k m; exact constantCoeff_X m]
    have hpt : (fun m => aeval (hasEval_pt J s.2) (Sum.elim (G.nsmulSeries k) X m)) =
        Sum.elim (k • s).1 s.1 := by
      funext m
      rcases m with m | m
      · exact congrFun (congrArg Subtype.val ih) m
      · exact aeval_X' _ m
    exact aeval_subst' hlim (hasEval_pt J s.2)
      (hasEval_pt J (elim_mem J (k • s).2 s.2)) hpt (G.F i)

/-- **Translation by a `k`-torsion point fixes `[k]_G`.** -/
theorem trans_nsmulSeries_of_torsion {k : ℕ} {s : G.Pt J} (hs : k • s = 0) (i : σ) :
    G.trans J s.2 (G.nsmulSeries k i) = G.nsmulSeries k i := by
  have h1 := G.trans_subst_ptHom J (G.constantCoeff_nsmulSeries k) G (G.nsmulSeries_hom k) s (X i)
  rw [subst_X (hasSubst_of_constantCoeff_zero (G.constantCoeff_nsmulSeries k))] at h1
  rw [h1, G.ptHom_nsmulSeries J k s]
  have h0 : G.trans J (k • s).2 (X i) = X i := by
    have : (k • s).1 = 0 := congrArg Subtype.val hs
    rw [G.trans_congr J (k • s).2 (fun _ => J.I.zero_mem) this, G.trans_zero, AlgHom.id_apply]
  rw [h0, subst_X (hasSubst_of_constantCoeff_zero (G.constantCoeff_nsmulSeries k))]

private theorem subst_zero_of_cc0 {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    MvPowerSeries.subst (0 : σ → MvPowerSeries σ A) f = 0 := by
  have h0s : HasSubst (0 : σ → MvPowerSeries σ A) :=
    hasSubst_of_constantCoeff_zero fun _ => map_zero _
  ext α
  rw [MvPowerSeries.coeff_subst h0s, map_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun δ => ?_
  by_cases hδ : δ = 0
  · subst hδ; rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul]
  · obtain ⟨m, hm⟩ : ∃ m, m ∈ δ.support := by
      by_contra h; simp only [not_exists] at h
      exact hδ (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hm, Pi.zero_apply,
      zero_pow (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)).ne', zero_mul, map_zero,
      smul_zero]

/-- **Factoring `[p]_G` through a quotient step `ψ : G → G'` whose kernel is `p`-torsion**:
there is a formal group homomorphism `ν : G' → G` with `ν ∘ ψ = [p]_G`, `ψ ∘ ν = [p]_{G'}`,
`ptHom ν ∘ ptHom ψ = (p • ·)`, and `jacMap ψ ∘ jacMap ν = p • id = jacMap ν ∘ jacMap ψ`. -/
theorem exists_dualStep {G' : IntFGL A σ} {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt ψ) (G'.F i) = MvPowerSeries.subst G.F (ψ i))
    {H : AddSubgroup (G.Pt J)} (_hker : (G.ptHom J hψ0 G' hstar).ker = H)
    (hinj : Function.Injective (MvPowerSeries.subst ψ : MvPowerSeries σ A → MvPowerSeries σ A))
    (hinv : ∀ f : MvPowerSeries σ A, (∀ s ∈ H, G.trans J s.2 f = f) ↔
      ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst ψ r)
    {p : ℕ} (hpH : ∀ s ∈ H, p • s = 0) :
    ∃ (ν : σ → MvPowerSeries σ A) (hν0 : ∀ i, constantCoeff (ν i) = 0)
      (hstarν : ∀ i, MvPowerSeries.subst (twoPt ν) (G.F i) = MvPowerSeries.subst G'.F (ν i)),
      (∀ i, MvPowerSeries.subst ψ (ν i) = G.nsmulSeries p i) ∧
      (∀ i, MvPowerSeries.subst ν (ψ i) = G'.nsmulSeries p i) ∧
      (∀ s : G.Pt J, G'.ptHom J hν0 G hstarν (G.ptHom J hψ0 G' hstar s) = p • s) ∧
      (jacMap ψ).comp (jacMap ν) = (p : A) • LinearMap.id ∧
      (jacMap ν).comp (jacMap ψ) = (p : A) • LinearMap.id := by
  have hex : ∀ i, ∃ r : MvPowerSeries σ A, G.nsmulSeries p i = MvPowerSeries.subst ψ r := fun i =>
    (hinv (G.nsmulSeries p i)).mp fun s hs => G.trans_nsmulSeries_of_torsion J (hpH s hs) i
  choose ν hνeq using hex
  have hνψ : ∀ i, MvPowerSeries.subst ψ (ν i) = G.nsmulSeries p i := fun i => (hνeq i).symm
  have hψs := hasSubst_of_constantCoeff_zero hψ0
  have hν0 : ∀ i, constantCoeff (ν i) = 0 := fun i => by
    have := congrArg constantCoeff (hνψ i)
    rwa [constantCoeff_subst_cc0 hψs hψ0, G.constantCoeff_nsmulSeries p i] at this
  have hνs := hasSubst_of_constantCoeff_zero hν0
  have h2ψ := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hψ0)
  have h2ν := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hν0)
  have hstarν : ∀ i, MvPowerSeries.subst (twoPt ν) (G.F i) = MvPowerSeries.subst G'.F (ν i) := by
    intro i
    apply subst_twoPt_injective hψ0 hinj
    rw [subst_comp_subst_apply h2ν h2ψ, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero G'.F0) h2ψ]
    have hcompL : (fun k => MvPowerSeries.subst (twoPt ψ) (twoPt ν k)) =
        twoPt (G.nsmulSeries p) := by
      funext k
      rw [← twoPt_subst hψ0 ν k]
      rcases k with j | j <;> simp only [twoPt, Sum.elim_inl, Sum.elim_inr, hνψ]
    have hcompR : (fun k => MvPowerSeries.subst (twoPt ψ) (G'.F k)) =
        fun k => MvPowerSeries.subst G.F (ψ k) := funext hstar
    rw [hcompL, hcompR, ← subst_comp_subst_apply hψs (hasSubst_of_constantCoeff_zero G.F0), hνψ i]
    exact G.nsmulSeries_hom p i
  have hψν : ∀ i, MvPowerSeries.subst ν (ψ i) = G'.nsmulSeries p i := by
    intro i
    apply hinj
    rw [subst_comp_subst_apply hνs hψs]
    have hL : (fun j => MvPowerSeries.subst ψ (ν j)) = G.nsmulSeries p := funext hνψ
    rw [hL]
    suffices hgen : ∀ k i, MvPowerSeries.subst (G.nsmulSeries k) (ψ i) =
        MvPowerSeries.subst ψ (G'.nsmulSeries k i) from hgen p i
    intro k
    induction k with
    | zero =>
      intro j
      rw [nsmulSeries_zero, ← coe_substAlgHom hψs, map_zero]
      exact subst_zero_of_cc0 (hψ0 j)
    | succ k ih =>
      intro j
      rw [nsmulSeries_succ, G'.subst_fAdd (G'.constantCoeff_nsmulSeries k) constantCoeff_X hψs]
      have hsub : (fun m => MvPowerSeries.subst ψ (X m : MvPowerSeries σ A)) = ψ :=
        funext fun m => subst_X hψs m
      have hih : (fun m => MvPowerSeries.subst ψ (G'.nsmulSeries k m)) =
          fun m => MvPowerSeries.subst (G.nsmulSeries k) (ψ m) := funext fun m => (ih m).symm
      rw [hsub, hih]
      have h1 := hom_subst G.F0 hψ0 hstar (x := G.nsmulSeries k) (y := X)
        (G.constantCoeff_nsmulSeries k) constantCoeff_X j
      simp only [subst_self] at h1
      exact h1.symm
  have hpt : ∀ s : G.Pt J, G'.ptHom J hν0 G hstarν (G.ptHom J hψ0 G' hstar s) = p • s := by
    intro s
    rw [← G.ptHom_nsmulSeries J p s]
    apply Pt.ext; funext i
    change aeval (hasEval_pt J (G.ptHom J hψ0 G' hstar s).2) (ν i) =
      aeval (hasEval_pt J s.2) (G.nsmulSeries p i)
    rw [← hνψ i]
    exact (aeval_subst' hψs (hasEval_pt J s.2) (hasEval_pt J (G.ptHom J hψ0 G' hstar s).2)
      rfl (ν i)).symm
  have hjac1 : (jacMap ψ).comp (jacMap ν) = (p : A) • LinearMap.id := by
    rw [← jacMap_comp hψ0]
    have : (fun i => MvPowerSeries.subst ψ (ν i)) = G.nsmulSeries p := funext hνψ
    rw [this, G.jacMap_nsmulSeries p]
  have hjac2 : (jacMap ν).comp (jacMap ψ) = (p : A) • LinearMap.id := by
    rw [← jacMap_comp hν0]
    have : (fun i => MvPowerSeries.subst ν (ψ i)) = G'.nsmulSeries p := funext hψν
    rw [this, G'.jacMap_nsmulSeries p]
  exact ⟨ν, hν0, hstarν, hνψ, hψν, hpt, hjac1, hjac2⟩

end IntFGL
end DualStep

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

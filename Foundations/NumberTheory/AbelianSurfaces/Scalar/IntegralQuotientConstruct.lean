/- Ravel Project, various models
**Construction of `G / ⟨h⟩`** (step (b)3, part 1).

* Block translations fix substitutions of fixed points, commute with substitutions in a disjoint
  block (`blockTrans_subst_blockPt_comm`), and transport `T_h`-invariance through `F`
  (`blockTrans_aeval_F`).
* `IntFGL.exists_cyclicCoords`: `Γ = (N(U_a), W_j)` with all congruences.
* `IntFGL.exists_quotientLaw`: `Γ_i(F(U,V))` is `T_h^{(U)}`-invariant, hence `= Ψ_i(Γ(U), V)`;
  then `Ψ_i` is `T_h^{(V)}`-invariant, hence `Ψ_i = F'_i(W, Γ(V))`.
* `IntFGL.exists_quotientFGL`: the quotient integral formal group law `G / ⟨h⟩` and the
  homomorphism `Γ : G → G / ⟨h⟩`, with `A⟦U⟧^{⟨h⟩} = A⟦Γ⟧` and the decomposition of `A⟦U⟧`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientFGL
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section Construct
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

theorem rename_eq_aeval_X {σ τ : Type*} [Fintype σ] (e : σ ↪ τ) (f : MvPowerSeries σ A) :
    rename e f = aeval (hasEval_of_hasSubst (HasSubst.X_comp (R := A) e)) f := by
  rw [aeval_eq_subst (HasSubst.X_comp _) (hasEval_of_hasSubst (HasSubst.X_comp _)), rename_eq_subst]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ) (J' : TopNilIdeal A)
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I) {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem blockTrans_subst_of_fixed (e : σ ↪ τ) {B : τ → MvPowerSeries τ A} (hB : HasSubst B)
    (hfix : ∀ k, G.blockTrans J' hh e (B k) = B k) (r : MvPowerSeries τ A) :
    G.blockTrans J' hh e (MvPowerSeries.subst B r) = MvPowerSeries.subst B r := by
  rw [← aeval_eq_subst hB (hasEval_of_hasSubst hB)]
  have h1 := DFunLike.congr_fun
    (comp_aeval (hasEval_of_hasSubst hB) (G.continuous_blockTrans J' hh e)) r
  change G.blockTrans J' hh e (aeval (hasEval_of_hasSubst hB) r) = _ at h1
  rw [h1]
  exact aeval_congr _ _ (funext hfix) r

theorem blockTrans_blockPt_self (e : σ ↪ τ) {Γ : σ → MvPowerSeries σ A}
    (hinv : ∀ i, G.trans J' hh (Γ i) = Γ i) (k : τ) :
    G.blockTrans J' hh e (blockPt e Γ k) = blockPt e Γ k := by
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [blockPt_apply, blockTrans_rename, hinv]
  · have hk' : ∀ i, e i ≠ k := fun i hi => hk ⟨i, hi⟩
    rw [blockPt_apply_of_notMem e Γ hk', blockTrans_X, blockPt_apply_of_notMem e _ hk']

theorem blockTrans_rename_of_disjoint (e1 e2 : σ ↪ τ) (hd : ∀ i j, e1 i ≠ e2 j)
    (f : MvPowerSeries σ A) : G.blockTrans J' hh e2 (rename e1 f) = rename e1 f := by
  have hpt : blockPt e2 (G.transSeries J' hh) ∘ e1 = X ∘ e1 :=
    funext fun i => blockPt_apply_of_notMem e2 _ fun j hj => hd i j hj.symm
  have hPe : HasEval (blockPt e2 (G.transSeries J' hh) ∘ e1) := by
    rw [hpt]; exact hasEval_of_hasSubst (HasSubst.X_comp _)
  change aeval _ (rename e1 f) = _
  rw [aeval_rename e1 _ hPe, rename_eq_aeval_X e1 f]
  exact aeval_congr _ _ hpt f

/-- **Block translations commute with substitutions in a disjoint block.** -/
theorem blockTrans_subst_blockPt_comm (e1 e2 : σ ↪ τ) (hd : ∀ i j, e1 i ≠ e2 j)
    {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (Ψ : MvPowerSeries τ A) :
    G.blockTrans J' hh e2 (MvPowerSeries.subst (blockPt e1 Γ) Ψ) =
      MvPowerSeries.subst (blockPt e1 Γ) (G.blockTrans J' hh e2 Ψ) := by
  have hB := hasSubst_blockPt e1 hΓ0
  have hBE := hasEval_of_hasSubst hB
  rw [← aeval_eq_subst hB hBE, ← aeval_eq_subst hB hBE]
  change aeval _ (aeval hBE Ψ) = aeval hBE (aeval _ Ψ)
  rw [aeval_aeval _ _ (hBE.map (G.continuous_blockTrans J' hh e2)),
    aeval_aeval _ _ ((G.hasEval_blockTransPt J' hh e2).map (continuous_aeval hBE))]
  refine aeval_congr _ _ (funext fun k => ?_) Ψ
  by_cases hk1 : ∃ i, e1 i = k
  · obtain ⟨i, rfl⟩ := hk1
    change G.blockTrans J' hh e2 (blockPt e1 Γ (e1 i)) =
      aeval hBE (blockPt e2 (G.transSeries J' hh) (e1 i))
    rw [blockPt_apply_of_notMem e2 _ (k := e1 i) (fun j hj => hd i j hj.symm), aeval_X',
      blockPt_apply, G.blockTrans_rename_of_disjoint J' hh e1 e2 hd]
  · by_cases hk2 : ∃ j, e2 j = k
    · obtain ⟨j, rfl⟩ := hk2
      have hk1' : ∀ i, e1 i ≠ e2 j := fun i hi => hk1 ⟨i, hi⟩
      change G.blockTrans J' hh e2 (blockPt e1 Γ (e2 j)) =
        aeval hBE (blockPt e2 (G.transSeries J' hh) (e2 j))
      rw [blockPt_apply_of_notMem e1 Γ hk1', blockTrans_X, blockPt_apply]
      have hpt : blockPt e1 Γ ∘ e2 = X ∘ e2 :=
        funext fun j => blockPt_apply_of_notMem e1 Γ fun i => hd i j
      rw [aeval_rename e2 hBE (by rw [hpt]; exact hasEval_of_hasSubst (HasSubst.X_comp _)),
        rename_eq_aeval_X e2]
      exact aeval_congr _ _ hpt.symm _
    · have hk1' : ∀ i, e1 i ≠ k := fun i hi => hk1 ⟨i, hi⟩
      have hk2' : ∀ j, e2 j ≠ k := fun j hj => hk2 ⟨j, hj⟩
      change G.blockTrans J' hh e2 (blockPt e1 Γ k) = aeval hBE (blockPt e2 (G.transSeries J' hh) k)
      rw [blockPt_apply_of_notMem e1 Γ hk1', blockPt_apply_of_notMem e2 _ hk2', blockTrans_X,
        blockPt_apply_of_notMem e2 _ hk2', aeval_X', blockPt_apply_of_notMem e1 Γ hk1']

/-- **Invariance transported through `F`**: `T^{(e)}(φ(F(U,V))) = (T_h φ)(F(U,V))`. -/
theorem blockTrans_aeval_F (e : σ ↪ σ ⊕ σ)
    (he : ∀ j, G.blockTrans J' hh e (G.F j) = aeval (G.hasEval_FC J' hh) (G.F j))
    (φ : MvPowerSeries σ A) :
    G.blockTrans J' hh e (aeval G.hasEval_F φ) = aeval G.hasEval_F (G.trans J' hh φ) := by
  have h1 := DFunLike.congr_fun (comp_aeval G.hasEval_F (G.continuous_blockTrans J' hh e)) φ
  change G.blockTrans J' hh e (aeval G.hasEval_F φ) = _ at h1
  rw [h1]
  have h2 := DFunLike.congr_fun
    (comp_aeval (G.hasEval_transSeries J' hh) (continuous_aeval G.hasEval_F)) φ
  change aeval G.hasEval_F (G.trans J' hh φ) = _ at h2
  rw [h2]
  refine aeval_congr _ _ (funext fun k => ?_) φ
  change G.blockTrans J' hh e (G.F k) = aeval G.hasEval_F (aeval (hasEval_transPt J' hh) (G.F k))
  rw [he k]
  rw [aeval_aeval (hasEval_transPt J' hh) G.hasEval_F
    ((hasEval_transPt J' hh).map (continuous_aeval G.hasEval_F))]
  refine aeval_congr _ _ (funext fun m => ?_) _
  rcases m with m | m
  · exact (aeval_X' _ m).symm
  · change (C (h m) : MvPowerSeries (σ ⊕ σ) A) = aeval G.hasEval_F (C (h m))
    rw [show (C (h m) : MvPowerSeries σ A) = algebraMap A _ (h m) by rw [MvPowerSeries.c_eq_algebraMap],
      AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]

variable {c : A} (hJ' : J'.I = Ideal.span {c})
include hJ'

/-- **The cyclic coordinates** `Γ = (N(U_a), W_j)` with all their congruences. -/
theorem exists_cyclicCoords [IsDomain A] [ValuationRing A] [CharZero A] (hc : c ≠ 0) {q : ℕ}
    (hp : (q + 1).Prime) (hord : (G.nsmulPt J' h hh (q + 1)).1 = 0) {a : σ} (ha : h a = c) :
    ∃ (Γ : σ → MvPowerSeries σ A) (t : σ → A), t a = 0 ∧ (∀ j, j ≠ a → h j = c * t j) ∧
      (∀ i, constantCoeff (Γ i) = 0) ∧ (∀ i, G.trans J' hh (Γ i) = Γ i) ∧
      Γ a = G.norm J' h hh q (X a) ∧
      Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ∧
      (∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) ∧
      ((q + 1 : ℕ) : A) ∈ Ideal.span {c} := by
  obtain ⟨lam, hlam⟩ := G.pow_dvd_prime J' hJ' hh hc hp hord ha
  have hlam' : c ^ (q + 1 - 1) * lam = ((q + 1 : ℕ) : A) := hlam.symm
  have hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c} := by
    have hq1 : 1 ≤ q := by have := hp.two_le; omega
    rw [← hlam', show q + 1 - 1 = (q - 1) + 1 by omega, pow_succ, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))
  have ht : ∀ j, ∃ s : A, h j = c * s := fun j => by
    have hj := hh j
    rw [hJ'] at hj
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hj
    exact ⟨s, by rw [← hs, mul_comm]⟩
  choose t0 ht0 using ht
  choose W hWinv hW0 hWc using fun j =>
    G.exists_invariant_coord J' hJ' hh hc hp hord hlam' ha (ht0 j)
  have hJc : coeffIdeal (σ := σ) J'.I = coeffIdeal (Ideal.span {c}) := by rw [hJ']
  refine ⟨fun i => if i = a then G.norm J' h hh q (X a) else W i, Function.update t0 a 0,
    by simp, fun j hj => by rw [Function.update_of_ne hj]; exact ht0 j, fun i => ?_, fun i => ?_,
    by simp, ?_, fun j hj => ?_, hpc⟩
  · by_cases hi : i = a
    · simp only [if_pos hi]; exact G.constantCoeff_norm_X J' hh q a
    · simp only [if_neg hi]; exact hW0 i
  · by_cases hi : i = a
    · simp only [if_pos hi]; exact G.norm_invariant J' h hh q hord (X a)
    · simp only [if_neg hi]; exact hWinv i
  · beta_reduce; rw [if_pos rfl, ← hJc]; exact G.norm_sub_pow_mem J' h hh q (X a)
  · simp only [if_neg hj, triPt, Function.update_of_ne hj]; rw [← hJc]; exact hWc j

/-- **The quotient law `F'`**: `Γ_i(F(U,V)) = F'_i(Γ(U), Γ(V))`. -/
theorem exists_quotientLaw [IsDomain A] (hc : c ≠ 0) (hAsep : CSep c A) (hAprec : CPrec c A)
    {q : ℕ} (hp : (q + 1).Prime) (hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c}) {a : σ}
    (ha : h a = c) {Γ : σ → MvPowerSeries σ A} {t : σ → A} (hta : t a = 0)
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (hinv : ∀ i, G.trans J' hh (Γ i) = Γ i)
    (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) :
    ∃ F' : σ → MvPowerSeries (σ ⊕ σ) A,
      ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i) := by
  have hJc : coeffIdeal (σ := σ ⊕ σ) J'.I = coeffIdeal (Ideal.span {c}) := by rw [hJ']
  have hT : ∀ (e : σ ↪ σ ⊕ σ) x, G.blockTrans J' hh e x - x ∈
      coeffIdeal (σ := σ ⊕ σ) (Ideal.span {c}) := fun e x => hJc ▸ G.blockTrans_sub_mem J' hh e x
  have hda : ∀ e : σ ↪ σ ⊕ σ, IsUnit (adelta (G.blockTrans J' hh e) (hT e) (X (e a))) := by
    intro e
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have h1 := congrArg constantCoeff (C_mul_adelta hc (G.blockTrans J' hh e) (hT e) (X (e a)))
    rw [map_mul, constantCoeff_C, G.constantCoeff_blockTrans_X_sub J' hh e a, ha] at h1
    rw [mul_left_cancel₀ hc (h1.trans (mul_one c).symm)]
    exact isUnit_one
  have hΘ := fun e : σ ↪ σ ⊕ σ => blockDecomp_bijective hc hAsep hAprec hΓ0 t hta hΓa hΓj e
  have hfix : ∀ (e : σ ↪ σ ⊕ σ) r, G.blockTrans J' hh e (MvPowerSeries.subst (blockPt e Γ) r) =
      MvPowerSeries.subst (blockPt e Γ) r := fun e =>
    G.blockTrans_subst_of_fixed J' hh e (hasSubst_blockPt e hΓ0)
      (G.blockTrans_blockPt_self J' hh e hinv)
  have hFs : HasSubst G.F := hasSubst_of_constantCoeff_zero G.F0
  have hinvF : ∀ e : σ ↪ σ ⊕ σ, (∀ j, G.blockTrans J' hh e (G.F j) =
      aeval (G.hasEval_FC J' hh) (G.F j)) → ∀ i, G.blockTrans J' hh e
        (MvPowerSeries.subst G.F (Γ i)) = MvPowerSeries.subst G.F (Γ i) := by
    intro e he i
    rw [← aeval_eq_subst hFs G.hasEval_F, G.blockTrans_aeval_F J' hh e he, hinv]
  have hL : ∀ i, ∃ Ψ, MvPowerSeries.subst G.F (Γ i) =
      MvPowerSeries.subst (blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) Γ) Ψ := fun i =>
    invariant_mem_range hc (G.blockTrans J' hh Function.Embedding.inl) (hT _) hAsep hp hpc
      (hda _) (hasSubst_blockPt _ hΓ0) (hfix _) (hΘ _) (hinvF _ (G.blockTrans_inl_F J' hh) i)
  choose Ψ hΨ using hL
  have hdisj : ∀ i j : σ, (Function.Embedding.inl : σ ↪ σ ⊕ σ) i ≠
      (Function.Embedding.inr : σ ↪ σ ⊕ σ) j := fun i j => Sum.inl_ne_inr
  have hΨinv : ∀ i, G.blockTrans J' hh Function.Embedding.inr (Ψ i) = Ψ i := by
    intro i
    apply subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj
      (Function.Embedding.inl : σ ↪ σ ⊕ σ)
    rw [← G.blockTrans_subst_blockPt_comm J' hh _ _ hdisj hΓ0, ← hΨ i]
    exact hinvF _ (G.blockTrans_inr_F J' hh) i
  have hR : ∀ i, ∃ F'i, Ψ i =
      MvPowerSeries.subst (blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) Γ) F'i := fun i =>
    invariant_mem_range hc (G.blockTrans J' hh Function.Embedding.inr) (hT _) hAsep hp hpc
      (hda _) (hasSubst_blockPt _ hΓ0) (hfix _) (hΘ _) (hΨinv i)
  choose F' hF' using hR
  exact ⟨F', fun i => by rw [subst_twoPt_eq hΓ0, ← hF' i, ← hΨ i]⟩

omit hJ' in
theorem injective_twoPt [IsDomain A] (hc : c ≠ 0) (hAsep : CSep c A) (hAprec : CPrec c A)
    {q : ℕ} {a : σ} {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (t : σ → A) (hta : t a = 0) (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) :
    Function.Injective
      (MvPowerSeries.subst (twoPt Γ) : MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A) :=
  fun r r' hrr => subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj _
    (subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj _
      (by rwa [← subst_twoPt_eq hΓ0, ← subst_twoPt_eq hΓ0]))

omit hJ' in
theorem injective_threePt [IsDomain A] (hc : c ≠ 0) (hAsep : CSep c A) (hAprec : CPrec c A)
    {q : ℕ} {a : σ} {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (t : σ → A) (hta : t a = 0) (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) :
    Function.Injective (MvPowerSeries.subst (threePt Γ) :
      MvPowerSeries (σ ⊕ (σ ⊕ σ)) A → MvPowerSeries (σ ⊕ (σ ⊕ σ)) A) :=
  fun r r' hrr => subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj emb3
    (subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj emb2
      (subst_blockPt_injective hc hAsep hAprec hΓ0 t hta hΓa hΓj emb1
        (by rwa [← subst_threePt_eq hΓ0, ← subst_threePt_eq hΓ0])))

/-- **The quotient formal group law `G / ⟨h⟩`.** For `[q+1] h = 0` (`q + 1` prime) and
`h_a = c` generating `J'`, there are `Γ = (N(U_a), W_j)` and an integral formal group law `G'` with
* `Γ : G → G'` a homomorphism: `Γ(F(U,V)) = F'(Γ(U), Γ(V))`;
* `A⟦U⟧^{⟨h⟩} = A⟦Γ⟧`, `subst Γ` injective, `A⟦U⟧ = ⊕_{k ≤ q} A⟦Γ⟧ U_a^k`;
* the coordinate data `Γ_a = N(U_a)`, `Γ_j ≡ U_j - t_j U_a` used for the kernel. -/
theorem exists_quotientFGL [IsDomain A] [ValuationRing A] [CharZero A] (hc : c ≠ 0)
    (hAsep : CSep c A) (hAprec : CPrec c A) {q : ℕ} (hp : (q + 1).Prime)
    (hord : (G.nsmulPt J' h hh (q + 1)).1 = 0) {a : σ} (ha : h a = c) :
    ∃ (Γ : σ → MvPowerSeries σ A) (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (G' : IntFGL A σ)
      (t : σ → A),
      (∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i)) ∧
      (∀ i, G.trans J' hh (Γ i) = Γ i) ∧
      Function.Bijective (decompMap Γ (hasSubst_of_constantCoeff_zero hΓ0) a q) ∧
      Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A) ∧
      (∀ f : MvPowerSeries σ A, G.trans J' hh f = f ↔
        ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r) ∧
      Γ a = G.norm J' h hh q (X a) ∧ t a = 0 ∧ (∀ j, j ≠ a → h j = c * t j) ∧
      (∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) := by
  obtain ⟨Γ, t, hta, hht, hΓ0, hinv, hΓn, hΓa, hΓj, hpc⟩ :=
    G.exists_cyclicCoords J' hh hJ' hc hp hord ha
  obtain ⟨F', hstar⟩ :=
    G.exists_quotientLaw J' hh hJ' hc hAsep hAprec hp hpc ha hta hΓ0 hinv hΓa hΓj
  have hΓs : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  have hΘ : Function.Bijective (decompMap Γ hΓs a q) :=
    decomp_bijective hc hAsep hAprec hΓs t hta hΓa hΓj
  have hinj := subst_injective_of_decomp hΓs hΘ
  have hJc : coeffIdeal (σ := σ) J'.I = coeffIdeal (Ideal.span {c}) := by rw [hJ']
  have hT : ∀ x, G.trans J' hh x - x ∈ coeffIdeal (σ := σ) (Ideal.span {c}) := fun x =>
    hJc ▸ G.trans_sub_mem J' hh x
  have hda : IsUnit (adelta (G.trans J' hh) hT (X a)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have h1 := congrArg constantCoeff (C_mul_adelta hc (G.trans J' hh) hT (X a))
    rw [map_mul, constantCoeff_C, map_sub, G.trans_X, constantCoeff_X, sub_zero,
      G.constantCoeff_transSeries_eq J' hh a, ha] at h1
    rw [mul_left_cancel₀ hc (h1.trans (mul_one c).symm)]
    exact isUnit_one
  refine ⟨Γ, hΓ0, G.quotientOf hΓ0 hinj
    (injective_twoPt hc hAsep hAprec hΓ0 t hta hΓa hΓj)
    (injective_threePt hc hAsep hAprec hΓ0 t hta hΓa hΓj) F' hstar, t, hstar, hinv, hΘ, hinj,
    fun f => ⟨fun hf => invariant_mem_range hc (G.trans J' hh) hT hAsep hp hpc hda hΓs
      (G.trans_subst_of_invariant J' hh hΓs hinv) hΘ hf,
      fun ⟨r, hr⟩ => hr ▸ G.trans_subst_of_invariant J' hh hΓs hinv r⟩, hΓn, hta, hht, hΓj⟩

end IntFGL

end Construct

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

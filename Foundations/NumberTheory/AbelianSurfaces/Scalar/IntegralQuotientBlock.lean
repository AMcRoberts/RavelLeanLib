/- Ravel Project, various models
**Block substitutions and block translations** (step (b)3).

For an embedding `e : σ ↪ τ` of variable sets:
* `blockPt e Γ`: substitute `Γ` in the `e`-block and keep the other variables;
  `blockDecomp_bijective`: the decomposition over a block is bijective (from `decomp_bijective`).
* `IntFGL.blockTrans e`: translation by `h` in the `e`-block only; it is `≡ id (mod J')`,
  commutes with renaming (`blockTrans_rename`).
* `IntFGL.blockTrans_inl_F`, `IntFGL.blockTrans_inr_F`: `F(F(U,h),V) = F(U,F(V,h)) = F(F(U,V),h)`,
  from associativity and commutativity evaluated at `(U, h, V)` and `(U, V, h)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientAbstract
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section Generic
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ τ : Type*}

/-- **Evaluation after evaluation.** -/
theorem aeval_aeval {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {a : σ → MvPowerSeries τ A} (ha : HasEval a) {e : τ → S}
    (he : HasEval e) (hb : HasEval fun s => aeval he (a s)) (f : MvPowerSeries σ A) :
    aeval he (aeval ha f) = aeval hb f :=
  DFunLike.congr_fun (comp_aeval ha (continuous_aeval he)) f

theorem continuous_rename (e : σ ↪ τ) : Continuous (rename (R := A) e) := by
  classical
  refine continuous_pi fun x => ?_
  by_cases hx : ∃ y, Finsupp.embDomain e y = x
  · obtain ⟨y, rfl⟩ := hx
    exact (continuous_apply y).congr fun p => (coeff_embDomain_rename e p y).symm
  · exact continuous_const.congr fun p => (coeff_rename_eq_zero _ p (by
      rintro ⟨y, hy⟩; exact hx ⟨y, by rw [Finsupp.embDomain_eq_mapDomain]; exact hy⟩)).symm

theorem aeval_rename [Finite σ] {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] (e : σ ↪ τ) {P : τ → S} (hP : HasEval P) (hPe : HasEval (P ∘ e))
    (f : MvPowerSeries σ A) : aeval hP (rename e f) = aeval hPe f := by
  rw [rename_eq_subst]
  exact aeval_subst' (HasSubst.X_comp _) hP hPe (funext fun i => aeval_X' hP (e i)) f

theorem rename_aeval [Finite τ] {ρ : Type*} (e : τ ↪ ρ) {P : σ → MvPowerSeries τ A}
    (hP : HasEval P) (hP' : HasEval fun s => rename e (P s)) (f : MvPowerSeries σ A) :
    rename e (aeval hP f) = aeval hP' f :=
  DFunLike.congr_fun (comp_aeval hP (continuous_rename (A := A) e)) f

theorem aeval_X_self [Finite σ] (hX : HasEval (X : σ → MvPowerSeries σ A))
    (f : MvPowerSeries σ A) : aeval hX f = f := by
  rw [aeval_eq_subst (HasSubst.X (S := A)) hX, subst_self, id]

theorem rename_mem_sup (e : σ ↪ τ) {c : A} {r : ℕ} {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal (Ideal.span {c}) ⊔ ordIdeal r) :
    rename e f ∈ coeffIdeal (σ := τ) (Ideal.span {c}) ⊔ ordIdeal r := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.add_mem_sup (rename_mem_coeffIdeal e _ hy) (rename_mem_ordIdeal e hz)

/-- **Continuous endomorphisms `≡ id` on the variables are `≡ id` everywhere.** -/
theorem sub_mem_of_continuous {I : Ideal A} (hI : IsClosed (I : Set A))
    (T : MvPowerSeries τ A →ₐ[A] MvPowerSeries τ A) (hTc : Continuous T)
    (hX : ∀ k, T (X k) - X k ∈ coeffIdeal (σ := τ) I) (φ : MvPowerSeries τ A) :
    T φ - φ ∈ coeffIdeal (σ := τ) I := by
  refine denseRange_toMvPowerSeries.induction_on (p := fun φ =>
    T φ - φ ∈ coeffIdeal (σ := τ) I) φ ?_ ?_
  · exact (isClosed_coeffIdeal hI).preimage (hTc.sub continuous_id)
  · intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      change T ((MvPolynomial.C a : MvPolynomial τ A) : MvPowerSeries τ A) - _ ∈ _
      rw [MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, sub_self]
      exact Submodule.zero_mem _
    | add p q hp hq =>
      change T ((p + q : MvPolynomial τ A) : MvPowerSeries τ A) - _ ∈ _
      rw [MvPolynomial.coe_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      change T ((p * MvPolynomial.X i : MvPolynomial τ A) : MvPowerSeries τ A) - _ ∈ _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]
      have : T (p : MvPowerSeries τ A) * T (X i) - (p : MvPowerSeries τ A) * X i =
          (T (p : MvPowerSeries τ A) - (p : MvPowerSeries τ A)) * T (X i) +
            (p : MvPowerSeries τ A) * (T (X i) - X i) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hX i))

/-- Substitute `Γ` in the `e`-block, keep the other variables. -/
def blockPt (e : σ ↪ τ) (Γ : σ → MvPowerSeries σ A) : τ → MvPowerSeries τ A :=
  Function.extend e (fun i => rename e (Γ i)) X

theorem blockPt_apply (e : σ ↪ τ) (Γ : σ → MvPowerSeries σ A) (i : σ) :
    blockPt e Γ (e i) = rename e (Γ i) := e.injective.extend_apply _ _ _

theorem blockPt_apply_of_notMem (e : σ ↪ τ) (Γ : σ → MvPowerSeries σ A) {k : τ}
    (hk : ∀ i, e i ≠ k) : blockPt e Γ k = X k :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hk i hi

theorem constantCoeff_blockPt (e : σ ↪ τ) {Γ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (k : τ) : constantCoeff (blockPt e Γ k) = 0 := by
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [blockPt_apply, constantCoeff_rename, hΓ0]
  · rw [blockPt_apply_of_notMem e Γ fun i hi => hk ⟨i, hi⟩, constantCoeff_X]

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem hasSubst_blockPt (e : σ ↪ τ) {Γ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) : HasSubst (blockPt e Γ) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_blockPt e hΓ0)


theorem subst_blockPt_rename (e : σ ↪ τ) {Γ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (f : MvPowerSeries σ A) :
    MvPowerSeries.subst (blockPt e Γ) (rename e f) = rename e (MvPowerSeries.subst Γ f) := by
  have hΓ : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _)
    (hasSubst_blockPt e hΓ0), subst_comp_subst_apply hΓ (HasSubst.X_comp _)]
  congr 1
  funext i
  rw [Function.comp_apply, subst_X (hasSubst_blockPt e hΓ0), blockPt_apply, rename_eq_subst]

/-- **Decomposition over a block is bijective.** -/
theorem blockDecomp_bijective [IsDomain A] {c : A} (hc : c ≠ 0) (hAsep : CSep c A)
    (hAprec : CPrec c A) {q : ℕ} {a : σ} {Γ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (t : σ → A) (ht : t a = 0)
    (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2)
    (e : σ ↪ τ) : Function.Bijective (decompMap (blockPt e Γ) (hasSubst_blockPt e hΓ0) (e a) q) := by
  refine decomp_bijective hc hAsep hAprec _ (Function.extend e t 0)
    (by rw [e.injective.extend_apply]; exact ht) ?_ ?_
  · rw [blockPt_apply, ← rename_X (R := A) e a, ← map_pow, ← map_sub]
    exact rename_mem_coeffIdeal e _ hΓa
  · intro k hk
    by_cases hke : ∃ j, e j = k
    · obtain ⟨j, rfl⟩ := hke
      have hja : j ≠ a := fun h => hk (by rw [h])
      have e1 : blockPt e Γ (e j) - triPt (e a) (Function.extend e t 0) (e j) =
          rename e (Γ j - triPt a t j) := by
        rw [blockPt_apply, triPt, triPt, e.injective.extend_apply, map_sub, map_sub, map_mul,
          rename_X, rename_X, rename_C]
      rw [e1]
      exact rename_mem_sup e (hΓj j hja)
    · have hk' : ∀ i, e i ≠ k := fun i hi => hke ⟨i, hi⟩
      rw [blockPt_apply_of_notMem e Γ hk', triPt,
        Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hk' i hi, Pi.zero_apply, map_zero, zero_mul,
        sub_zero, sub_self]
      exact Submodule.zero_mem _

theorem subst_blockPt_injective [IsDomain A] {c : A} (hc : c ≠ 0) (hAsep : CSep c A)
    (hAprec : CPrec c A) {q : ℕ} {a : σ} {Γ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (t : σ → A) (ht : t a = 0)
    (hΓa : Γ a - X a ^ (q + 1) ∈ coeffIdeal (σ := σ) (Ideal.span {c}))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2)
    (e : σ ↪ τ) : Function.Injective
      (MvPowerSeries.subst (blockPt e Γ) : MvPowerSeries τ A → MvPowerSeries τ A) :=
  subst_injective_of_decomp _ (blockDecomp_bijective hc hAsep hAprec hΓ0 t ht hΓa hΓj e)

end Generic

section BlockTrans
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ) (J : TopNilIdeal A)
  {h : σ → A} (hh : ∀ i, h i ∈ J.I)

/-- `HasEval` for finitely many series with constant coefficients in `J`. -/
theorem hasEval_of_cc {ι ρ : Type*} [Finite ι] {P : ι → MvPowerSeries ρ A}
    (hP : ∀ k, constantCoeff (P k) ∈ J.I) : HasEval P :=
  hasEval_of_finite fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (J.nil _ (hP k))

/-- Constant coefficient of an evaluation at series with constant coefficients in `J`. -/
theorem constantCoeff_aeval_mem {ι ρ : Type*} [Finite ι] {P : ι → MvPowerSeries ρ A}
    (hP : HasEval P) (hPI : ∀ k, constantCoeff (P k) ∈ J.I) {f : MvPowerSeries ι A}
    (hf : constantCoeff f = 0) : constantCoeff (aeval hP f) ∈ J.I := by
  let cc : MvPowerSeries ρ A →ₐ[A] A :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  have hcc : Continuous cc := (uniformContinuous_coeff A 0).continuous.congr fun f => by
    change coeff 0 f = constantCoeff f; exact coeff_zero_eq_constantCoeff_apply f
  have e := DFunLike.congr_fun (comp_aeval hP hcc) f
  change cc (aeval hP f) = _ at e
  change cc (aeval hP f) ∈ J.I
  rw [e]
  exact aeval_mem_of_constantCoeff_zero J.I J.closed _ hPI hf

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem hasEval_blockTransPt (e : σ ↪ τ) : HasEval (blockPt e (G.transSeries J hh)) :=
  hasEval_of_cc J fun k => by
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [blockPt_apply, constantCoeff_rename]; exact G.constantCoeff_transSeries J hh i
    · rw [blockPt_apply_of_notMem e _ fun i hi => hk ⟨i, hi⟩, constantCoeff_X]; exact J.I.zero_mem

/-- **Translation by `h` in the `e`-block.** -/
def blockTrans (e : σ ↪ τ) : MvPowerSeries τ A →ₐ[A] MvPowerSeries τ A :=
  aeval (G.hasEval_blockTransPt J hh e)

theorem continuous_blockTrans (e : σ ↪ τ) : Continuous (G.blockTrans J hh e) :=
  continuous_aeval _

theorem blockTrans_X (e : σ ↪ τ) (k : τ) :
    G.blockTrans J hh e (X k) = blockPt e (G.transSeries J hh) k := aeval_X' _ k

theorem blockTrans_rename (e : σ ↪ τ) (f : MvPowerSeries σ A) :
    G.blockTrans J hh e (rename e f) = rename e (G.trans J hh f) := by
  have hpt : blockPt e (G.transSeries J hh) ∘ e = fun i => rename e (G.transSeries J hh i) :=
    funext fun i => blockPt_apply e _ i
  have hPe : HasEval (blockPt e (G.transSeries J hh) ∘ e) := by
    rw [hpt]; exact (G.hasEval_transSeries J hh).map (continuous_rename e)
  change aeval _ (rename e f) = rename e (aeval _ f)
  rw [aeval_rename e _ hPe, rename_aeval e (G.hasEval_transSeries J hh)
    ((G.hasEval_transSeries J hh).map (continuous_rename e))]
  exact aeval_congr _ _ hpt f

theorem blockTrans_sub_mem (e : σ ↪ τ) (φ : MvPowerSeries τ A) :
    G.blockTrans J hh e φ - φ ∈ coeffIdeal (σ := τ) J.I := by
  refine sub_mem_of_continuous J.closed _ (G.continuous_blockTrans J hh e) (fun k => ?_) φ
  rw [blockTrans_X]
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [blockPt_apply, ← rename_X (R := A) e i, ← map_sub]
    exact rename_mem_coeffIdeal e _ (G.transSeries_sub_X_mem J hh i)
  · rw [blockPt_apply_of_notMem e _ fun i hi => hk ⟨i, hi⟩, sub_self]
    exact Submodule.zero_mem _

theorem constantCoeff_blockTrans_X_sub (e : σ ↪ τ) (a : σ) :
    constantCoeff (G.blockTrans J hh e (X (e a)) - X (e a)) = h a := by
  rw [blockTrans_X, blockPt_apply, map_sub, constantCoeff_rename, constantCoeff_X, sub_zero,
    G.constantCoeff_transSeries_eq J hh a]

theorem cc_elim {ι κ ρ : Type*} {x : ι → MvPowerSeries ρ A} {y : κ → MvPowerSeries ρ A}
    (hx : ∀ i, constantCoeff (x i) ∈ J.I) (hy : ∀ i, constantCoeff (y i) ∈ J.I) :
    ∀ k, constantCoeff (Sum.elim x y k) ∈ J.I
  | Sum.inl k => hx k
  | Sum.inr k => hy k

/-- **Associativity at three evaluation points.** -/
theorem assoc_aeval {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {x y z : σ → S} (hE : HasEval (Sum.elim x (Sum.elim y z)))
    (hxy : HasEval (Sum.elim x y)) (hyz : HasEval (Sum.elim y z))
    (h1 : HasEval (Sum.elim (fun k => aeval hxy (G.F k)) z))
    (h2 : HasEval (Sum.elim x fun k => aeval hyz (G.F k))) (j : σ) :
    aeval h1 (G.F j) = aeval h2 (G.F j) := by
  have hUV : HasSubst (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hVW : HasSubst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hFUV : ∀ k, constantCoeff (MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F k)) = 0 := fun k =>
    constantCoeff_subst_eq_zero hUV (fun k => by rcases k with k | k <;> exact constantCoeff_X _)
      (G.F0 k)
  have hFVW : ∀ k, constantCoeff (MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F k)) = 0 := fun k =>
    constantCoeff_subst_eq_zero hVW (fun k => by rcases k with k | k <;> exact constantCoeff_X _)
      (G.F0 k)
  have ha₁ : HasSubst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F j)) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact hFUV k
      · exact constantCoeff_X _
  have ha₂ : HasSubst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F j))) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X _
      · exact hFVW k
  have hpUV : (fun k => aeval hE (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ) k)) =
      Sum.elim x y := by
    funext k; rcases k with k | k <;> exact aeval_X' hE _
  have hpVW : (fun k => aeval hE (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ) k)) =
      Sum.elim y z := by
    funext k; rcases k with k | k <;> exact aeval_X' hE _
  have hp₁ : (fun k => aeval hE (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F j)) (FGLData.blockW A σ) k)) =
      Sum.elim (fun k => aeval hxy (G.F k)) z := by
    funext k
    rcases k with k | k
    · exact aeval_subst' hUV hE hxy hpUV (G.F k)
    · exact aeval_X' hE _
  have hp₂ : (fun k => aeval hE (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F j)) k)) =
      Sum.elim x fun k => aeval hyz (G.F k) := by
    funext k
    rcases k with k | k
    · exact aeval_X' hE _
    · exact aeval_subst' hVW hE hyz hpVW (G.F k)
  have hA := congrArg (aeval hE) (G.assoc j)
  rwa [aeval_subst' ha₁ hE h1 hp₁, aeval_subst' ha₂ hE h2 hp₂] at hA

/-- **Commutativity at two evaluation points.** -/
theorem comm_aeval {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {x y : σ → S} (hxy : HasEval (Sum.elim x y))
    (hyx : HasEval (Sum.elim y x)) (j : σ) : aeval hxy (G.F j) = aeval hyx (G.F j) := by
  have hsw : HasSubst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
      fun j => X (Sum.inl j)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hp : (fun k => aeval hxy (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j)) k)) =
      Sum.elim y x := by
    funext k; rcases k with k | k <;> exact aeval_X' _ _
  have h1 := congrArg (aeval hxy) (G.comm j)
  rwa [aeval_subst' hsw hxy hyx hp] at h1

include hh in
/-- The point `(F(U,V), h)` in `A⟦U, V⟧`. -/
theorem hasEval_FC : HasEval (Sum.elim G.F fun k => (C (h k) : MvPowerSeries (σ ⊕ σ) A)) :=
  hasEval_of_cc J fun k => by
    rcases k with k | k
    · rw [Sum.elim_inl, G.F0]; exact J.I.zero_mem
    · rw [Sum.elim_inr, constantCoeff_C]; exact hh k

theorem hasEval_F : HasEval G.F :=
  hasEval_of_finite fun k => isTopologicallyNilpotent_of_constantCoeff_zero' (G.F0 k)

/-- `F(U, h)` and `F(V, h)` inside `A⟦U, V⟧`. -/
theorem rename_transSeries (e : σ ↪ σ ⊕ σ) (k : σ)
    (hP : HasEval (Sum.elim (fun i => (X (e i) : MvPowerSeries (σ ⊕ σ) A)) fun i => C (h i))) :
    rename e (G.transSeries J hh k) = aeval hP (G.F k) := by
  change rename e (aeval _ (G.F k)) = _
  rw [rename_aeval e (hasEval_transPt J hh) ((hasEval_transPt J hh).map (continuous_rename e))]
  refine aeval_congr _ _ (funext fun k => ?_) _
  rcases k with k | k
  · exact rename_X _ k
  · exact rename_C _ _

/-- **`F(F(U,h),V) = F(F(U,V),h)`.** -/
theorem blockTrans_inl_F (j : σ) :
    G.blockTrans J hh Function.Embedding.inl (G.F j) = aeval (G.hasEval_FC J hh) (G.F j) := by
  let U : σ → MvPowerSeries (σ ⊕ σ) A := fun i => X (Sum.inl i)
  let V : σ → MvPowerSeries (σ ⊕ σ) A := fun i => X (Sum.inr i)
  let H : σ → MvPowerSeries (σ ⊕ σ) A := fun i => C (h i)
  have hU : ∀ i, constantCoeff (U i) ∈ J.I := fun i => by
    simp only [U, constantCoeff_X]; exact J.I.zero_mem
  have hV : ∀ i, constantCoeff (V i) ∈ J.I := fun i => by
    simp only [V, constantCoeff_X]; exact J.I.zero_mem
  have hH : ∀ i, constantCoeff (H i) ∈ J.I := fun i => by
    simp only [H, constantCoeff_C]; exact hh i
  have el := @cc_elim A _ _ _ _ _ _ _ J
  have hUH := hasEval_of_cc J (el hU hH)
  have hHV := hasEval_of_cc J (el hH hV)
  have hVH := hasEval_of_cc J (el hV hH)
  have hUV := hasEval_of_cc J (el hU hV)
  have cF : ∀ {x y : σ → MvPowerSeries (σ ⊕ σ) A} (hx : ∀ i, constantCoeff (x i) ∈ J.I)
      (hy : ∀ i, constantCoeff (y i) ∈ J.I), ∀ i : σ,
      constantCoeff (aeval (hasEval_of_cc J (el hx hy)) (G.F i)) ∈ J.I :=
    fun hx hy i => constantCoeff_aeval_mem J _ (el hx hy) (G.F0 i)
  -- `blockTrans inl` is evaluation at `(F(U,h), V)`.
  have hpt : blockPt Function.Embedding.inl (G.transSeries J hh) =
      Sum.elim (fun k => aeval hUH (G.F k)) V := by
    funext k
    rcases k with k | k
    · exact (blockPt_apply _ _ k).trans (G.rename_transSeries J hh _ k hUH)
    · exact blockPt_apply_of_notMem _ _ fun i hi => Sum.inl_ne_inr hi
  have h1 := hasEval_of_cc J (el (cF hU hH) hV)
  have step0 : G.blockTrans J hh Function.Embedding.inl (G.F j) = aeval h1 (G.F j) :=
    aeval_congr _ _ hpt _
  have hE1 := hasEval_of_cc J (el hU (el hH hV))
  have hE2 := hasEval_of_cc J (el hU (el hV hH))
  have step1 := G.assoc_aeval hE1 hUH hHV h1 (hasEval_of_cc J (el hU (cF hH hV))) j
  have hcomm : (fun k => aeval hHV (G.F k)) = fun k => aeval hVH (G.F k) :=
    funext fun k => G.comm_aeval hHV hVH k
  have step2 := G.assoc_aeval hE2 hUV hVH (hasEval_of_cc J (el (cF hU hV) hH))
    (hasEval_of_cc J (el hU (cF hV hH))) j
  have hFUV : (fun k => aeval hUV (G.F k)) = G.F := by
    funext k
    have hX : (Sum.elim U V) = (X : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A) := by
      funext k; rcases k with k | k <;> rfl
    rw [aeval_congr hUV (hX ▸ hUV) hX, aeval_X_self]
  rw [step0, step1, aeval_congr _ (hasEval_of_cc J (el hU (cF hV hH)))
    (by rw [hcomm]) (G.F j), ← step2]
  exact aeval_congr _ _ (by rw [hFUV]) _

/-- **`F(U,F(V,h)) = F(F(U,V),h)`.** -/
theorem blockTrans_inr_F (j : σ) :
    G.blockTrans J hh Function.Embedding.inr (G.F j) = aeval (G.hasEval_FC J hh) (G.F j) := by
  let U : σ → MvPowerSeries (σ ⊕ σ) A := fun i => X (Sum.inl i)
  let V : σ → MvPowerSeries (σ ⊕ σ) A := fun i => X (Sum.inr i)
  let H : σ → MvPowerSeries (σ ⊕ σ) A := fun i => C (h i)
  have hU : ∀ i, constantCoeff (U i) ∈ J.I := fun i => by
    simp only [U, constantCoeff_X]; exact J.I.zero_mem
  have hV : ∀ i, constantCoeff (V i) ∈ J.I := fun i => by
    simp only [V, constantCoeff_X]; exact J.I.zero_mem
  have hH : ∀ i, constantCoeff (H i) ∈ J.I := fun i => by
    simp only [H, constantCoeff_C]; exact hh i
  have el := @cc_elim A _ _ _ _ _ _ _ J
  have hVH := hasEval_of_cc J (el hV hH)
  have hUV := hasEval_of_cc J (el hU hV)
  have cF : ∀ {x y : σ → MvPowerSeries (σ ⊕ σ) A} (hx : ∀ i, constantCoeff (x i) ∈ J.I)
      (hy : ∀ i, constantCoeff (y i) ∈ J.I), ∀ i : σ,
      constantCoeff (aeval (hasEval_of_cc J (el hx hy)) (G.F i)) ∈ J.I :=
    fun hx hy i => constantCoeff_aeval_mem J _ (el hx hy) (G.F0 i)
  have hpt : blockPt Function.Embedding.inr (G.transSeries J hh) =
      Sum.elim U fun k => aeval hVH (G.F k) := by
    funext k
    rcases k with k | k
    · exact blockPt_apply_of_notMem _ _ fun i hi => Sum.inr_ne_inl hi
    · exact (blockPt_apply _ _ k).trans (G.rename_transSeries J hh _ k hVH)
  have hE2 := hasEval_of_cc J (el hU (el hV hH))
  have step2 := G.assoc_aeval hE2 hUV hVH (hasEval_of_cc J (el (cF hU hV) hH))
    (hasEval_of_cc J (el hU (cF hV hH))) j
  have hFUV : (fun k => aeval hUV (G.F k)) = G.F := by
    funext k
    have hX : (Sum.elim U V) = (X : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A) := by
      funext k; rcases k with k | k <;> rfl
    rw [aeval_congr hUV (hX ▸ hUV) hX, aeval_X_self]
  change aeval _ (G.F j) = _
  rw [aeval_congr _ (hasEval_of_cc J (el hU (cF hV hH))) hpt, ← step2]
  exact aeval_congr _ _ (by rw [hFUV]) _

end IntFGL

end BlockTrans

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

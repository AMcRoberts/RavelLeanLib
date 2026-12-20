/- Ravel Project, various models
**Unrescaled integral formal group laws from smooth `A`-group schemes, direct products `G⁴`,
and formal-point embeddings `G(𝔪_B) ↪ 𝒢(B)` (Piece 1, Sub-part 1.1: Lemmas 1.1.3–1.1.5).**

* `IntFGL.reindex`, `IntFGL.pi`, `IntFGL.prod4`: transporting an `IntFGL` along an index
  equivalence and forming direct-product formal group laws (e.g., `Fin 2 → Fin 8` for `A⁴`),
  with canonical point-group isomorphisms `IntFGL.reindexPtEquiv`, `IntFGL.piPtEquiv`,
  `IntFGL.prod4PtEquiv`.
* `SmoothChartData`: an unrescaled (`M = 1`) Taylor chart `τ : Γ(𝒢, U) →ₐ[A] A⟦σ⟧` on an affine
  open `U` of a commutative group scheme `𝒢` over `Spec A` with centred coordinates `τ (t_i) = X i`
  and comultiplication `Φ = subst F ∘ τ` matching `μ[𝒢]`.
* `SmoothChartData.toIntFGL`: proves all five `IntFGL` axioms (`F0`, `unitL`, `unitR`, `assoc`,
  `comm`) directly over any commutative ring `A` with zero rescaling (`M = 1`).
* `SmoothChartData.formalPointHom` & `formalPointHom_injective`: for any complete linearly
  topologized `A`-algebra `B` (`φ : A →+* B`) and point ideal `J : TopNilIdeal B`, embeds
  `(G.map φ).Pt J` injectively as a group homomorphism into `Additive (Spec B ⟶ 𝒢)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralSmoothTaylor
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientDVR
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section ProductFGL
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A]

private theorem rename_subst_equiv {σ τ ρ : Type*} [Finite σ] [Finite τ]
    (e : σ ≃ τ) {a : τ → MvPowerSeries ρ A} (ha : HasSubst a) (f : MvPowerSeries σ A) :
    MvPowerSeries.subst a (rename e f) = MvPowerSeries.subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp e) ha]
  congr 1; funext i; exact subst_X ha (e i)

private theorem killCompl_inl_rename_map {σ τ : Type*} (e : σ ↪ τ) (f : MvPowerSeries (σ ⊕ σ) A) :
    killCompl (Function.Embedding.inl : τ ↪ τ ⊕ τ)
        (rename (e.sumMap e) f) =
      rename e (killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) f) := by
  classical
  ext d
  rw [coeff_killCompl, coeff_rename, coeff_rename]
  have hsum : Function.Injective (e.sumMap e) := (e.sumMap e).injective
  have hinl : Function.Injective (Function.Embedding.inl : τ ↪ τ ⊕ τ) :=
    (Function.Embedding.inl).injective
  refine Finset.sum_bij (fun α _ => α.comapDomain Sum.inl Sum.inl_injective.injOn) ?_ ?_ ?_ ?_
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα ⊢
    have hR : ∀ j : σ, α (Sum.inr j) = 0 := fun j => by
      have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inr (e j))) hα
      change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inr j)) =
        (Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ τ) d) (Sum.inr (e j)) at h0
      rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
      · exact h0
      · rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    have hα_eq : Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ)
        (α.comapDomain Sum.inl Sum.inl_injective.injOn) = α := by
      ext k
      rcases k with i | j
      · change (Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ)
          (α.comapDomain Sum.inl Sum.inl_injective.injOn)) (Function.Embedding.inl i) = α (Sum.inl i)
        rw [Finsupp.embDomain_apply_self]
        exact Finsupp.comapDomain_apply _ _ _ _
      · rw [Finsupp.embDomain_of_notMem_range, hR j]
        rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    apply Finsupp.mapDomain_injective hinl
    conv_rhs => rw [← Finsupp.embDomain_eq_mapDomain (Function.Embedding.inl : τ ↪ τ ⊕ τ) d,
      ← hα, ← hα_eq]
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  · intro α₁ hα₁ α₂ hα₂ h
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα₁ hα₂
    have hR : ∀ (α : σ ⊕ σ →₀ ℕ),
        Finsupp.mapDomain (e.sumMap e) α = Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ τ) d →
        ∀ j : σ, α (Sum.inr j) = 0 := fun α hα j => by
      have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inr (e j))) hα
      change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inr j)) =
        (Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ τ) d) (Sum.inr (e j)) at h0
      rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
      · exact h0
      · rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    ext k
    rcases k with i | j
    · have hi := congrArg (fun (m : σ →₀ ℕ) => m i) h
      simpa [Finsupp.comapDomain_apply] using hi
    · rw [hR α₁ hα₁ j, hR α₂ hα₂ j]
  · intro β hβ
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hβ
    refine ⟨Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) β, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp, ← hβ, ← Finsupp.mapDomain_comp]
      rfl
    · ext i
      rw [Finsupp.comapDomain_apply]
      exact Finsupp.embDomain_apply_self _ _ _
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα
    rw [coeff_killCompl]
    have hEq : α = Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ)
        (α.comapDomain Sum.inl Sum.inl_injective.injOn) := by
      ext k
      rcases k with i | j
      · change α (Sum.inl i) = (Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ)
          (α.comapDomain Sum.inl Sum.inl_injective.injOn)) (Function.Embedding.inl i)
        rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
      · rw [Finsupp.embDomain_of_notMem_range]
        · have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inr (e j))) hα
          change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inr j)) =
            (Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ τ) d) (Sum.inr (e j)) at h0
          rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
          · exact h0
          · rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
        · rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
    conv_lhs => rw [hEq]

private theorem killCompl_inr_rename_map {σ τ : Type*} (e : σ ↪ τ) (f : MvPowerSeries (σ ⊕ σ) A) :
    killCompl (Function.Embedding.inr : τ ↪ τ ⊕ τ)
        (rename (e.sumMap e) f) =
      rename e (killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) f) := by
  classical
  ext d
  rw [coeff_killCompl, coeff_rename, coeff_rename]
  have hsum : Function.Injective (e.sumMap e) := (e.sumMap e).injective
  have hinr : Function.Injective (Function.Embedding.inr : τ ↪ τ ⊕ τ) :=
    (Function.Embedding.inr).injective
  refine Finset.sum_bij (fun α _ => α.comapDomain Sum.inr Sum.inr_injective.injOn) ?_ ?_ ?_ ?_
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα ⊢
    have hL : ∀ j : σ, α (Sum.inl j) = 0 := fun j => by
      have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inl (e j))) hα
      change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inl j)) =
        (Finsupp.embDomain (Function.Embedding.inr : τ ↪ τ ⊕ τ) d) (Sum.inl (e j)) at h0
      rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
      · exact h0
      · rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
    have hα_eq : Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ)
        (α.comapDomain Sum.inr Sum.inr_injective.injOn) = α := by
      ext k
      rcases k with j | i
      · rw [Finsupp.embDomain_of_notMem_range, hL j]
        rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
      · change (Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ)
          (α.comapDomain Sum.inr Sum.inr_injective.injOn)) (Function.Embedding.inr i) = α (Sum.inr i)
        rw [Finsupp.embDomain_apply_self]
        exact Finsupp.comapDomain_apply _ _ _ _
    apply Finsupp.mapDomain_injective hinr
    conv_rhs => rw [← Finsupp.embDomain_eq_mapDomain (Function.Embedding.inr : τ ↪ τ ⊕ τ) d,
      ← hα, ← hα_eq]
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  · intro α₁ hα₁ α₂ hα₂ h
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα₁ hα₂
    have hL : ∀ (α : σ ⊕ σ →₀ ℕ),
        Finsupp.mapDomain (e.sumMap e) α = Finsupp.embDomain (Function.Embedding.inr : τ ↪ τ ⊕ τ) d →
        ∀ j : σ, α (Sum.inl j) = 0 := fun α hα j => by
      have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inl (e j))) hα
      change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inl j)) =
        (Finsupp.embDomain (Function.Embedding.inr : τ ↪ τ ⊕ τ) d) (Sum.inl (e j)) at h0
      rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
      · exact h0
      · rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
    ext k
    rcases k with j | i
    · rw [hL α₁ hα₁ j, hL α₂ hα₂ j]
    · have hi := congrArg (fun (m : σ →₀ ℕ) => m i) h
      simpa [Finsupp.comapDomain_apply] using hi
  · intro β hβ
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hβ
    refine ⟨Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) β, ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp, ← hβ, ← Finsupp.mapDomain_comp]
      rfl
    · ext i
      rw [Finsupp.comapDomain_apply]
      exact Finsupp.embDomain_apply_self _ _ _
  · intro α hα
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα
    rw [coeff_killCompl]
    have hEq : α = Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ)
        (α.comapDomain Sum.inr Sum.inr_injective.injOn) := by
      ext k
      rcases k with j | i
      · rw [Finsupp.embDomain_of_notMem_range]
        · have h0 := congrArg (fun (m : τ ⊕ τ →₀ ℕ) => m (Sum.inl (e j))) hα
          change (Finsupp.mapDomain (e.sumMap e) α) ((e.sumMap e) (Sum.inl j)) =
            (Finsupp.embDomain (Function.Embedding.inr : τ ↪ τ ⊕ τ) d) (Sum.inl (e j)) at h0
          rw [Finsupp.mapDomain_apply hsum, Finsupp.embDomain_of_notMem_range] at h0
          · exact h0
          · rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
        · rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
      · change α (Sum.inr i) = (Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ)
          (α.comapDomain Sum.inr Sum.inr_injective.injOn)) (Function.Embedding.inr i)
        rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
    conv_lhs => rw [hEq]

namespace IntFGL

/-- **Reindex an `IntFGL` along a coordinate bijection `e : σ ≃ τ`.** -/
def reindex {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (G : IntFGL A σ) : IntFGL A τ where
  F j := rename (e.toEmbedding.sumMap e.toEmbedding) (G.F (e.symm j))
  F0 j := by rw [constantCoeff_rename, G.F0]
  unitL j := by
    rw [killCompl_inl_rename_map, G.unitL, rename_X]
    simp
  unitR j := by
    rw [killCompl_inr_rename_map, G.unitR, rename_X]
    simp
  assoc j := by
    let e3 : (σ ⊕ (σ ⊕ σ)) ≃ (τ ⊕ (τ ⊕ τ)) := e.sumCongr (e.sumCongr e)
    have hX : ∀ k, constantCoeff (Sum.elim (FGLData.blockU A τ) (FGLData.blockV A τ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hX' : ∀ k, constantCoeff (Sum.elim (FGLData.blockV A τ) (FGLData.blockW A τ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hUV := hasSubst_of_constantCoeff_zero hX
    have hVW := hasSubst_of_constantCoeff_zero hX'
    have hL : HasSubst (Sum.elim (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockU A τ) (FGLData.blockV A τ))
        (rename (e.toEmbedding.sumMap e.toEmbedding) (G.F (e.symm m)))) (FGLData.blockW A τ)) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_subst_eq_zero hUV hX (by rw [constantCoeff_rename, G.F0])
        · exact constantCoeff_X _
    have hR : HasSubst (Sum.elim (FGLData.blockU A τ) (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockV A τ) (FGLData.blockW A τ))
        (rename (e.toEmbedding.sumMap e.toEmbedding) (G.F (e.symm m))))) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_X _
        · exact constantCoeff_subst_eq_zero hVW hX' (by rw [constantCoeff_rename, G.F0])
    have h1 := congrArg (rename e3) (G.assoc (e.symm j))
    have hXσ : ∀ k, constantCoeff (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hXσ' : ∀ k, constantCoeff (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hUVσ := hasSubst_of_constantCoeff_zero hXσ
    have hVWσ := hasSubst_of_constantCoeff_zero hXσ'
    have hLσ : HasSubst (Sum.elim (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F m)) (FGLData.blockW A σ)) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_subst_eq_zero hUVσ hXσ (G.F0 k)
        · exact constantCoeff_X _
    have hRσ : HasSubst (Sum.elim (FGLData.blockU A σ) (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F m))) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_X _
        · exact constantCoeff_subst_eq_zero hVWσ hXσ' (G.F0 k)
    rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply hLσ (HasSubst.X_comp e3),
      subst_comp_subst_apply hRσ (HasSubst.X_comp e3)] at h1
    change MvPowerSeries.subst _ (rename (e.sumCongr e) (G.F (e.symm j))) =
      MvPowerSeries.subst _ (rename (e.sumCongr e) (G.F (e.symm j)))
    rw [rename_subst_equiv (e.sumCongr e) hL, rename_subst_equiv (e.sumCongr e) hR]
    convert h1 using 2 <;> funext k <;> rcases k with k | k
    · change MvPowerSeries.subst (Sum.elim (FGLData.blockU A τ) (FGLData.blockV A τ))
        (rename (e.sumCongr e) (G.F (e.symm (e k)))) =
        MvPowerSeries.subst (X ∘ e3) (MvPowerSeries.subst
          (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F k))
      rw [Equiv.symm_apply_apply, rename_subst_equiv (e.sumCongr e) hUV,
        subst_comp_subst_apply hUVσ (HasSubst.X_comp e3)]
      congr 1; funext m; rcases m with m | m <;>
        simp [FGLData.blockU, FGLData.blockV, e3, subst_X (HasSubst.X_comp e3)]
    · simp [FGLData.blockW, e3, subst_X (HasSubst.X_comp e3)]
    · simp [FGLData.blockU, e3, subst_X (HasSubst.X_comp e3)]
    · change MvPowerSeries.subst (Sum.elim (FGLData.blockV A τ) (FGLData.blockW A τ))
        (rename (e.sumCongr e) (G.F (e.symm (e k)))) =
        MvPowerSeries.subst (X ∘ e3) (MvPowerSeries.subst
          (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F k))
      rw [Equiv.symm_apply_apply, rename_subst_equiv (e.sumCongr e) hVW,
        subst_comp_subst_apply hVWσ (HasSubst.X_comp e3)]
      congr 1; funext m; rcases m with m | m <;>
        simp [FGLData.blockV, FGLData.blockW, e3, subst_X (HasSubst.X_comp e3)]
  comm j := by
    have hsw : HasSubst (Sum.elim (fun m => (X (Sum.inr m) : MvPowerSeries (τ ⊕ τ) A))
        (fun m => X (Sum.inl m))) := hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k <;> exact constantCoeff_X _
    have hswσ : HasSubst (Sum.elim (fun m => (X (Sum.inr m) : MvPowerSeries (σ ⊕ σ) A))
        (fun m => X (Sum.inl m))) := hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k <;> exact constantCoeff_X _
    have h1 := congrArg (rename (e.sumCongr e)) (G.comm (e.symm j))
    change rename (e.sumCongr e) (G.F (e.symm j)) =
      MvPowerSeries.subst _ (rename (e.sumCongr e) (G.F (e.symm j)))
    rw [rename_subst_equiv (e.sumCongr e) hsw]
    conv_lhs => rw [h1]
    rw [rename_eq_subst, subst_comp_subst_apply hswσ (HasSubst.X_comp (e.sumCongr e))]
    congr 1; funext k; rcases k with k | k <;>
      simp [subst_X (HasSubst.X_comp (e.sumCongr e))]

/-- **Direct-product formal group law `G^ι`** on `ι × σ`. -/
def pi (ι : Type*) [Fintype ι] {σ : Type*} [Fintype σ] (G : IntFGL A σ) : IntFGL A (ι × σ) where
  F ki := rename ((Function.Embedding.mk (fun j : σ => (ki.1, j))
      fun _ _ h => congrArg Prod.snd h).sumMap
      (Function.Embedding.mk (fun j : σ => (ki.1, j)) fun _ _ h => congrArg Prod.snd h)) (G.F ki.2)
  F0 ki := by rw [constantCoeff_rename, G.F0]
  unitL ki := by
    rw [killCompl_inl_rename_map, G.unitL, rename_X]
    rfl
  unitR ki := by
    rw [killCompl_inr_rename_map, G.unitR, rename_X]
    rfl
  assoc ki := by
    let emb : σ ↪ ι × σ := ⟨fun j => (ki.1, j), fun _ _ h => congrArg Prod.snd h⟩
    let emb2 : σ ⊕ σ ↪ (ι × σ) ⊕ (ι × σ) := emb.sumMap emb
    let emb3 : σ ⊕ (σ ⊕ σ) ↪ (ι × σ) ⊕ ((ι × σ) ⊕ (ι × σ)) := emb.sumMap (emb.sumMap emb)
    have hX : ∀ k, constantCoeff (Sum.elim (FGLData.blockU A (ι × σ)) (FGLData.blockV A (ι × σ)) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hX' : ∀ k, constantCoeff (Sum.elim (FGLData.blockV A (ι × σ)) (FGLData.blockW A (ι × σ)) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hUV := hasSubst_of_constantCoeff_zero hX
    have hVW := hasSubst_of_constantCoeff_zero hX'
    have hL : HasSubst (Sum.elim (fun m : ι × σ => MvPowerSeries.subst
        (Sum.elim (FGLData.blockU A (ι × σ)) (FGLData.blockV A (ι × σ)))
        (rename ((Function.Embedding.mk (fun j : σ => (m.1, j)) fun _ _ h => congrArg Prod.snd h).sumMap
          (Function.Embedding.mk (fun j : σ => (m.1, j)) fun _ _ h => congrArg Prod.snd h))
          (G.F m.2))) (FGLData.blockW A (ι × σ))) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_subst_eq_zero hUV hX (by rw [constantCoeff_rename, G.F0])
        · exact constantCoeff_X _
    have hR : HasSubst (Sum.elim (FGLData.blockU A (ι × σ)) (fun m : ι × σ => MvPowerSeries.subst
        (Sum.elim (FGLData.blockV A (ι × σ)) (FGLData.blockW A (ι × σ)))
        (rename ((Function.Embedding.mk (fun j : σ => (m.1, j)) fun _ _ h => congrArg Prod.snd h).sumMap
          (Function.Embedding.mk (fun j : σ => (m.1, j)) fun _ _ h => congrArg Prod.snd h))
          (G.F m.2)))) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_X _
        · exact constantCoeff_subst_eq_zero hVW hX' (by rw [constantCoeff_rename, G.F0])
    have hXσ : ∀ k, constantCoeff (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hXσ' : ∀ k, constantCoeff (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ) k) = 0 :=
      fun k => by rcases k with k | k <;> exact constantCoeff_X _
    have hUVσ := hasSubst_of_constantCoeff_zero hXσ
    have hVWσ := hasSubst_of_constantCoeff_zero hXσ'
    have hLσ : HasSubst (Sum.elim (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F m)) (FGLData.blockW A σ)) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_subst_eq_zero hUVσ hXσ (G.F0 k)
        · exact constantCoeff_X _
    have hRσ : HasSubst (Sum.elim (FGLData.blockU A σ) (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F m))) :=
      hasSubst_of_constantCoeff_zero fun k => by
        rcases k with k | k
        · exact constantCoeff_X _
        · exact constantCoeff_subst_eq_zero hVWσ hXσ' (G.F0 k)
    have h1 := congrArg (rename emb3) (G.assoc ki.2)
    rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply hLσ (HasSubst.X_comp emb3),
      subst_comp_subst_apply hRσ (HasSubst.X_comp emb3)] at h1
    change MvPowerSeries.subst _ (rename emb2 (G.F ki.2)) =
      MvPowerSeries.subst _ (rename emb2 (G.F ki.2))
    rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp emb2) hL,
      subst_comp_subst_apply (HasSubst.X_comp emb2) hR]
    convert h1 using 2 <;> funext k <;> rcases k with k | k
    · rw [Function.comp_apply, subst_X hL]
      change MvPowerSeries.subst (Sum.elim (FGLData.blockU A (ι × σ)) (FGLData.blockV A (ι × σ)))
        (rename emb2 (G.F k)) =
        MvPowerSeries.subst (X ∘ emb3) (MvPowerSeries.subst
          (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F k))
      rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp emb2) hUV,
        subst_comp_subst_apply hUVσ (HasSubst.X_comp emb3)]
      congr 1; funext m; rcases m with m | m
      · rw [Function.comp_apply, subst_X hUV, Sum.elim_inl, subst_X (HasSubst.X_comp emb3)]; rfl
      · rw [Function.comp_apply, subst_X hUV, Sum.elim_inr, subst_X (HasSubst.X_comp emb3)]; rfl
    · rw [Function.comp_apply, subst_X hL, Sum.elim_inr, subst_X (HasSubst.X_comp emb3)]; rfl
    · rw [Function.comp_apply, subst_X hR, Sum.elim_inl, subst_X (HasSubst.X_comp emb3)]; rfl
    · rw [Function.comp_apply, subst_X hR]
      change MvPowerSeries.subst (Sum.elim (FGLData.blockV A (ι × σ)) (FGLData.blockW A (ι × σ)))
        (rename emb2 (G.F k)) =
        MvPowerSeries.subst (X ∘ emb3) (MvPowerSeries.subst
          (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F k))
      rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp emb2) hVW,
        subst_comp_subst_apply hVWσ (HasSubst.X_comp emb3)]
      congr 1; funext m; rcases m with m | m
      · rw [Function.comp_apply, subst_X hVW, Sum.elim_inl, subst_X (HasSubst.X_comp emb3)]; rfl
      · rw [Function.comp_apply, subst_X hVW, Sum.elim_inr, subst_X (HasSubst.X_comp emb3)]; rfl
  comm ki := by
    let emb : σ ↪ ι × σ := ⟨fun j => (ki.1, j), fun _ _ h => congrArg Prod.snd h⟩
    let emb2 : σ ⊕ σ ↪ (ι × σ) ⊕ (ι × σ) := emb.sumMap emb
    have hsw : HasSubst (Sum.elim (fun m => (X (Sum.inr m) : MvPowerSeries ((ι × σ) ⊕ (ι × σ)) A))
        (fun m => X (Sum.inl m))) := hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k <;> exact constantCoeff_X _
    have hswσ : HasSubst (Sum.elim (fun m => (X (Sum.inr m) : MvPowerSeries (σ ⊕ σ) A))
        (fun m => X (Sum.inl m))) := hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k <;> exact constantCoeff_X _
    have h1 := congrArg (rename emb2) (G.comm ki.2)
    change rename emb2 (G.F ki.2) = MvPowerSeries.subst _ (rename emb2 (G.F ki.2))
    conv_lhs => rw [h1]
    rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply hswσ (HasSubst.X_comp emb2),
      subst_comp_subst_apply (HasSubst.X_comp emb2) hsw]
    congr 1; funext k; rcases k with k | k
    · rw [Function.comp_apply, Sum.elim_inl, subst_X (HasSubst.X_comp emb2), subst_X hsw]; rfl
    · rw [Function.comp_apply, Sum.elim_inr, subst_X (HasSubst.X_comp emb2), subst_X hsw]; rfl

/-- **Fourfold product formal group law `G⁴ : IntFGL A (Fin 8)`** from a 2-dimensional formal
group law `G : IntFGL A (Fin 2)` (matching `D_0 = A⁴`). -/
def prod4 (G : IntFGL A (Fin 2)) : IntFGL A (Fin 8) :=
  (G.pi (Fin 4)).reindex finProdFinEquiv

theorem map_reindex {B : Type*} [CommRing B] (φ : A →+* B)
    {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (G : IntFGL A σ) :
    (G.reindex e).map φ = (G.map φ).reindex e := by
  cases G; simp only [IntFGL.map, IntFGL.reindex]
  congr 1; funext j
  ext d; simp [coeff_map, coeff_rename]

theorem map_pi {B : Type*} [CommRing B] (φ : A →+* B)
    (ι : Type*) [Fintype ι] {σ : Type*} [Fintype σ] (G : IntFGL A σ) :
    (G.pi ι).map φ = (G.map φ).pi ι := by
  cases G; simp only [IntFGL.map, IntFGL.pi]
  congr 1; funext ki
  ext d; simp [coeff_map, coeff_rename]

theorem map_prod4 {B : Type*} [CommRing B] (φ : A →+* B) (G : IntFGL A (Fin 2)) :
    G.prod4.map φ = (G.map φ).prod4 := by
  rw [prod4, map_reindex, map_pi]; rfl

section ProductPoints
variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A]
  [CompleteSpace A] [T2Space A] (J : TopNilIdeal A)

/-- **Point-group isomorphism for reindexed formal group laws.** -/
def reindexPtEquiv {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) (G : IntFGL A σ) : (G.reindex e).Pt J ≃+ G.Pt J where
  toFun s := ⟨fun i => s.1 (e i), fun i => s.2 (e i)⟩
  invFun t := ⟨fun j => t.1 (e.symm j), fun j => t.2 (e.symm j)⟩
  left_inv s := Pt.ext _ _ (funext fun j => by simp)
  right_inv t := Pt.ext _ _ (funext fun i => by simp)
  map_add' s t := by
    apply Pt.ext; funext i
    change aeval (hasEval_pt J (elim_mem J s.2 t.2))
        (rename (e.toEmbedding.sumMap e.toEmbedding) (G.F (e.symm (e i)))) =
      aeval (hasEval_pt J (elim_mem J (fun k => s.2 (e k)) (fun k => t.2 (e k)))) (G.F i)
    rw [Equiv.symm_apply_apply]
    have hcomp := aeval_rename (e.toEmbedding.sumMap e.toEmbedding)
      (hasEval_pt J (elim_mem J s.2 t.2))
      (hasEval_pt J fun k => by rcases k with k | k; exact s.2 (e k); exact t.2 (e k)) (G.F i)
    refine hcomp.trans (aeval_congr _ _ ?_ (G.F i))
    funext k; rcases k with k | k <;> rfl

/-- **Point-group isomorphism for direct-product formal group laws: `(G^ι)(J) ≃+ (ι → G(J))`.** -/
def piPtEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (G : IntFGL A σ) : (G.pi ι).Pt J ≃+ (ι → G.Pt J) where
  toFun s k := ⟨fun i => s.1 (k, i), fun i => s.2 (k, i)⟩
  invFun f := ⟨fun ki => (f ki.1).1 ki.2, fun ki => (f ki.1).2 ki.2⟩
  left_inv s := Pt.ext _ _ (funext fun ⟨_, _⟩ => rfl)
  right_inv f := funext fun k => Pt.ext _ _ (funext fun _ => rfl)
  map_add' s t := by
    funext k
    apply Pt.ext; funext i
    let emb : σ ↪ ι × σ := ⟨fun j => (k, j), fun _ _ h => congrArg Prod.snd h⟩
    change aeval (hasEval_pt J (elim_mem J s.2 t.2)) (rename (emb.sumMap emb) (G.F i)) =
      aeval (hasEval_pt J (elim_mem J (fun j => s.2 (k, j)) (fun j => t.2 (k, j)))) (G.F i)
    have hcomp := aeval_rename (emb.sumMap emb) (hasEval_pt J (elim_mem J s.2 t.2))
      (hasEval_pt J fun m => by rcases m with m | m; exact s.2 (k, m); exact t.2 (k, m)) (G.F i)
    refine hcomp.trans (aeval_congr _ _ ?_ (G.F i))
    funext m; rcases m with m | m <;> rfl

/-- **Point-group isomorphism for `G⁴`: `(G.prod4)(J) ≃+ (Fin 4 → G(J))`.** -/
def prod4PtEquiv (G : IntFGL A (Fin 2)) : G.prod4.Pt J ≃+ (Fin 4 → G.Pt J) :=
  (reindexPtEquiv J finProdFinEquiv (G.pi (Fin 4))).trans (piPtEquiv J (Fin 4) G)

/-- Transport a point group along an equality of formal group laws. -/
def ptEquivOfEq {σ : Type*} [Fintype σ] [DecidableEq σ] {G₁ G₂ : IntFGL A σ} (h : G₁ = G₂) :
    G₁.Pt J ≃+ G₂.Pt J :=
  h ▸ AddEquiv.refl _

end ProductPoints

end IntFGL
end ProductFGL

section UnrescaledSmoothFGL
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable (A : Type) [CommRing A]

/-- The base scheme `Spec A`. -/
abbrev ringBase : Scheme := Spec (CommRingCat.of A)

/-- An `A`-algebra `R` as an object over `Spec A`. -/
def specObjOver (R : Type) [CommRing R] [Algebra A R] : Over (ringBase A) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R)))

/-- A morphism `Spec R' ⟶ Spec R` over `Spec A` from an `A`-algebra map `R →ₐ[A] R'`. -/
def specAlgMap {R R' : Type} [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R']
    (g : R →+* R') (hg : g.comp (algebraMap A R) = algebraMap A R') :
    specObjOver A R' ⟶ specObjOver A R :=
  Over.homMk (Spec.map (CommRingCat.ofHom g)) (by
    change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R'))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hg])

/-- The canonical `A`-algebra map `A →+* Γ(𝒢, U)` on an open `U` of an `Spec A`-scheme `𝒢`. -/
def openBaseHom {𝒢 : Over (ringBase A)} (U : 𝒢.left.Opens) : A →+* Γ(𝒢.left, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ 𝒢.hom.appLE ⊤ U le_top).hom

theorem specMap_openBaseHom {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (openBaseHom A U)) = hU.fromSpec ≫ 𝒢.hom := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ 𝒢.hom.appLE ⊤ U le_top) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact IsAffineOpen.SpecMap_appLE_fromSpec 𝒢.hom (isAffineOpen_top (ringBase A)) hU le_top

/-- `Spec R ⟶ 𝒢` over `Spec A` from a ring map `φ : Γ(𝒢, U) →+* R` compatible with `A`. -/
def specOpenPoint {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] [Algebra A R] (φ : Γ(𝒢.left, U) →+* R)
    (hφ : φ.comp (openBaseHom A U) = algebraMap A R) :
    specObjOver A R ⟶ 𝒢 :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) (by
    change (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫ 𝒢.hom =
      Spec.map (CommRingCat.ofHom (algebraMap A R))
    rw [Category.assoc, ← specMap_openBaseHom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ])

theorem specOpenPoint_congr {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] [Algebra A R] {φ φ' : Γ(𝒢.left, U) →+* R}
    (hφ : φ.comp (openBaseHom A U) = algebraMap A R)
    (hφ' : φ'.comp (openBaseHom A U) = algebraMap A R) (h : φ = φ') :
    specOpenPoint A hU φ hφ = specOpenPoint A hU φ' hφ' := by
  subst h; rfl

theorem specOpenPoint_injective {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] [Algebra A R] {φ φ' : Γ(𝒢.left, U) →+* R}
    (hφ : φ.comp (openBaseHom A U) = algebraMap A R)
    (hφ' : φ'.comp (openBaseHom A U) = algebraMap A R)
    (h : specOpenPoint A hU φ hφ = specOpenPoint A hU φ' hφ') : φ = φ' := by
  have h1 := congrArg CommaMorphism.left h
  change Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec =
    Spec.map (CommRingCat.ofHom φ') ≫ hU.fromSpec at h1
  have h2 := Spec.map_injective ((cancel_mono hU.fromSpec).mp h1)
  exact congrArg CommRingCat.Hom.hom h2

theorem specAlgMap_specOpenPoint {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U)
    {R R' : Type} [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R']
    (g : R →+* R') (hg : g.comp (algebraMap A R) = algebraMap A R')
    (φ : Γ(𝒢.left, U) →+* R) (hφ : φ.comp (openBaseHom A U) = algebraMap A R) :
    specAlgMap A g hg ≫ specOpenPoint A hU φ hφ =
      specOpenPoint A hU (g.comp φ) (by rw [RingHom.comp_assoc, hφ, hg]) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec =
    Spec.map (CommRingCat.ofHom (g.comp φ)) ≫ hU.fromSpec
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- Any `Spec R`-point of `𝒢` whose underlying topological image lies in an affine open `U`
arises from a ring map `Γ(𝒢, U) →+* R` over `A`. -/
theorem exists_specOpenPoint_eq {𝒢 : Over (ringBase A)} {U : 𝒢.left.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] [Algebra A R] (f : specObjOver A R ⟶ 𝒢)
    (hall : ∀ x, f.left.base x ∈ U) :
    ∃ (ψ : Γ(𝒢.left, U) →+* R) (hψ : ψ.comp (openBaseHom A U) = algebraMap A R),
      specOpenPoint A hU ψ hψ = f := by
  have hle : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ f.left ⁻¹ᵁ U := fun x _ => hall x
  let f' : Spec (CommRingCat.of R) ⟶ 𝒢.left := f.left
  let ψc : Γ(𝒢.left, U) ⟶ CommRingCat.of R :=
    f'.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  have hspec : Spec.map ψc ≫ hU.fromSpec = f' := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec f' hU
      (isAffineOpen_top (Spec (CommRingCat.of R))) hle
    rw [IsAffineOpen.fromSpec_top (X := Spec (CommRingCat.of R)), Scheme.isoSpec_Spec_inv] at h
    change Spec.map (f'.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
      hU.fromSpec = f'
    rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.id_comp]
  have hψ : ψc.hom.comp (openBaseHom A U) = algebraMap A R := by
    have h1 : Spec.map (CommRingCat.ofHom (ψc.hom.comp (openBaseHom A U))) =
        Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_openBaseHom A hU, CommRingCat.ofHom_hom,
        ← Category.assoc, hspec]
      exact Over.w f
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  refine ⟨ψc.hom, hψ, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ψc.hom) ≫ hU.fromSpec = f.left
  rw [CommRingCat.ofHom_hom]
  exact hspec

/-- If the identity section `1 : Spec A ⟶ 𝒢` is `specOpenPoint ε`, then for every `A`-algebra `R`,
the identity `1 : Spec R ⟶ 𝒢` is `specOpenPoint (algebraMap A R ∘ ε)`. -/
theorem one_eq_specOpenPoint {𝒢 : Over (ringBase A)} [GrpObj 𝒢] {U : 𝒢.left.Opens}
    (hU : IsAffineOpen U) (ε : Γ(𝒢.left, U) →+* A)
    (hε : ε.comp (openBaseHom A U) = algebraMap A A)
    (hone : (1 : specObjOver A A ⟶ 𝒢) = specOpenPoint A hU ε hε)
    {R : Type} [CommRing R] [Algebra A R] :
    (1 : specObjOver A R ⟶ 𝒢) =
      specOpenPoint A hU ((algebraMap A R).comp ε)
        (by rw [RingHom.comp_assoc, hε, Algebra.algebraMap_self, RingHom.comp_id]) := by
  let u : specObjOver A R ⟶ specObjOver A A :=
    specAlgMap A (algebraMap A R) (by rw [Algebra.algebraMap_self, RingHom.comp_id])
  have hu : (1 : specObjOver A R ⟶ 𝒢) = u ≫ (1 : specObjOver A A ⟶ 𝒢) := by
    rw [Hom.one_def, Hom.one_def, ← Category.assoc, toUnit_unique (u ≫ toUnit _) (toUnit _)]
  rw [hu, hone, specAlgMap_specOpenPoint]

/-- **Unrescaled (`M = 1`) smooth formal chart data** on an affine open `U` of an `A`-group scheme
`𝒢`: a centred Taylor map `τ : Γ(𝒢, U) →+* A⟦σ⟧`, formal group series `F ∈ A⟦σ ⊕ σ⟧^σ`, and
compatibility with `μ[𝒢]` and coordinate separation `hτ_X` (satisfied automatically when `τ`
factors through a localization `Localization.Away f` carrying coordinates `t_i ↦ X i`). -/
structure SmoothChartData (𝒢 : Over (ringBase A)) [GrpObj 𝒢] (U : 𝒢.left.Opens)
    (hU : IsAffineOpen U) (σ : Type) [Fintype σ] where
  ε : Γ(𝒢.left, U) →+* A
  hε : ε.comp (openBaseHom A U) = algebraMap A A
  hone : (1 : specObjOver A A ⟶ 𝒢) = specOpenPoint A hU ε hε
  τ : Γ(𝒢.left, U) →+* MvPowerSeries σ A
  hτ_base : τ.comp (openBaseHom A U) = algebraMap A (MvPowerSeries σ A)
  hcc : ∀ r, constantCoeff (τ r) = ε r
  hτ_X : ∀ {R : Type} [CommRing R] (g₁ g₂ : MvPowerSeries σ A →+* R),
    g₁.comp τ = g₂.comp τ → ∀ i : σ, g₁ (X i) = g₂ (X i)
  F : σ → MvPowerSeries (σ ⊕ σ) A
  hF0 : ∀ i, constantCoeff (F i) = 0
  hmul :
    specOpenPoint A hU
        ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0)).toRingHom.comp τ)
        (by
          rw [RingHom.comp_assoc, hτ_base]
          exact (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0)).comp_algebraMap) =
      lift
        (specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
          (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap))
        (specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
          (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap)) ≫ μ[𝒢]

namespace SmoothChartData
variable {A} {𝒢 : Over (ringBase A)} [GrpObj 𝒢] {U : 𝒢.left.Opens} {hU : IsAffineOpen U}
  {σ : Type} [Fintype σ] (C : SmoothChartData A 𝒢 U hU σ)

theorem point_base {ρ : Type} (a : σ → MvPowerSeries ρ A) (ha : ∀ i, constantCoeff (a i) = 0) :
    ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom.comp C.τ).comp
      (openBaseHom A U) = algebraMap A (MvPowerSeries ρ A) := by
  rw [RingHom.comp_assoc, C.hτ_base]
  exact (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero ha)).comp_algebraMap

/-- The `A⟦ρ⟧`-point of `𝒢` with formal coordinates `a`. -/
def point {ρ : Type} (a : σ → MvPowerSeries ρ A) (ha : ∀ i, constantCoeff (a i) = 0) :
    specObjOver A (MvPowerSeries ρ A) ⟶ 𝒢 :=
  specOpenPoint A hU
    ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom.comp C.τ)
    (C.point_base a ha)

theorem F_subst_cc {ρ : Type} (e : σ ⊕ σ → MvPowerSeries ρ A)
    (he0 : ∀ k, constantCoeff (e k) = 0) (j : σ) :
    constantCoeff (MvPowerSeries.subst e (C.F j)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero he0) he0 (C.hF0 j)

omit [Fintype σ] in
theorem elim_cc {ρ : Type} {a b : σ → MvPowerSeries ρ A} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : ∀ k, constantCoeff (Sum.elim a b k) = 0
  | Sum.inl i => ha i
  | Sum.inr i => hb i

/-- `point a * point b = point (F(a, b))` in `Hom(Spec A⟦ρ⟧, 𝒢)`. -/
theorem point_mul {ρ : Type} (a b : σ → MvPowerSeries ρ A) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    lift (C.point a ha) (C.point b hb) ≫ μ[𝒢] =
      C.point (fun j => MvPowerSeries.subst (Sum.elim a b) (C.F j))
        (C.F_subst_cc _ (elim_cc ha hb)) := by
  have hE := hasSubst_of_constantCoeff_zero (elim_cc ha hb)
  let g := (MvPowerSeries.substAlgHom (R := A) hE).toRingHom
  have hg : g.comp (algebraMap A (MvPowerSeries (σ ⊕ σ) A)) = algebraMap A (MvPowerSeries ρ A) :=
    (MvPowerSeries.substAlgHom (R := A) hE).comp_algebraMap
  have hren : ∀ (f : σ → σ ⊕ σ) [Filter.TendstoCofinite f] (φ : MvPowerSeries σ A),
      MvPowerSeries.subst (Sum.elim a b) (rename f φ) =
        MvPowerSeries.subst (fun s => Sum.elim a b (f s)) φ := fun f _ φ => by
    rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp f) hE]
    congr 1; funext s; rw [Function.comp_apply, subst_X hE]
  have h1 : specAlgMap A g hg ≫
      specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      C.point a ha := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change MvPowerSeries.substAlgHom hE (rename _ (C.τ r)) =
      MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero ha) (C.τ r)
    rw [coe_substAlgHom, coe_substAlgHom, hren]; rfl
  have h2 : specAlgMap A g hg ≫
      specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      C.point b hb := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change MvPowerSeries.substAlgHom hE (rename _ (C.τ r)) =
      MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hb) (C.τ r)
    rw [coe_substAlgHom, coe_substAlgHom, hren]; rfl
  rw [← h1, ← h2, ← comp_lift, Category.assoc, ← C.hmul, specAlgMap_specOpenPoint]
  apply specOpenPoint_congr
  refine RingHom.ext fun r => ?_
  have hF := hasSubst_of_constantCoeff_zero C.hF0
  change MvPowerSeries.substAlgHom hE (MvPowerSeries.substAlgHom hF (C.τ r)) =
    MvPowerSeries.substAlgHom
      (hasSubst_of_constantCoeff_zero (C.F_subst_cc _ (elim_cc ha hb))) (C.τ r)
  rw [coe_substAlgHom, coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply hF hE]

/-- Points determine their coordinates (zero rescaling!). -/
theorem point_inj {ρ : Type} (a b : σ → MvPowerSeries ρ A) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (h : C.point a ha = C.point b hb) : a = b := by
  have hring := specOpenPoint_injective A hU _ _ h
  funext i
  have hi := C.hτ_X _ _ hring i
  change MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero ha) (X i) =
    MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hb) (X i) at hi
  rw [coe_substAlgHom, coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero ha),
    subst_X (hasSubst_of_constantCoeff_zero hb)] at hi
  exact hi

theorem point_zero {ρ : Type} :
    C.point (fun _ => (0 : MvPowerSeries ρ A)) (fun _ => constantCoeff_zero) = 1 := by
  classical
  rw [one_eq_specOpenPoint A hU C.ε C.hε C.hone]
  apply specOpenPoint_congr
  refine RingHom.ext fun r => ?_
  change MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_zero)) (C.τ r) =
    algebraMap A (MvPowerSeries ρ A) (C.ε r)
  rw [coe_substAlgHom, ← c_eq_algebraMap, ← C.hcc r]
  ext e
  rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_zero)), coeff_C]
  rw [finsum_eq_single _ 0]
  · rw [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff_apply, smul_eq_mul, coeff_one]
    split_ifs <;> simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    have hp : (d.prod fun _ n => (0 : MvPowerSeries ρ A) ^ n) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
    rw [hp, map_zero, smul_zero]

theorem unitL (i : σ) : killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (C.F i) = X i := by
  let k := (killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom
  have hk : k.comp (algebraMap A (MvPowerSeries (σ ⊕ σ) A)) = algebraMap A (MvPowerSeries σ A) :=
    (killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ)).comp_algebraMap
  have h1 : specAlgMap A k hk ≫
      specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      specOpenPoint A hU C.τ C.hτ_base := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => killCompl_rename_app (C.τ r)
  have h2 : specAlgMap A k hk ≫
      specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      1 := by
    rw [specAlgMap_specOpenPoint, one_eq_specOpenPoint A hU C.ε C.hε C.hone]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)
      (rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (C.τ r)) = algebraMap A _ (C.ε r)
    rw [killCompl_inl_rename_inr, C.hcc, ← c_eq_algebraMap]
  have hmain : specAlgMap A k hk ≫
      specOpenPoint A hU
        ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).toRingHom.comp C.τ)
        (by
          rw [RingHom.comp_assoc, C.hτ_base]
          exact (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).comp_algebraMap) =
      specOpenPoint A hU C.τ C.hτ_base := by
    rw [C.hmul, ← Category.assoc, comp_lift, h1, h2, Hom.one_def, MonObj.lift_comp_one_right]
  have hring := specOpenPoint_injective A hU _ _ ((specAlgMap_specOpenPoint A hU k hk _ _).symm.trans hmain)
  have hcomp : (k.comp (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).toRingHom).comp C.τ =
      (RingHom.id (MvPowerSeries σ A)).comp C.τ := by
    rw [RingHom.comp_assoc, RingHom.id_comp]; exact hring
  have hi := C.hτ_X _ _ hcomp i
  change killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)
      (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0) (X i)) = X i at hi
  rwa [coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero C.hF0)] at hi

theorem unitR (i : σ) : killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) (C.F i) = X i := by
  let k := (killCompl (R := A) (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom
  have hk : k.comp (algebraMap A (MvPowerSeries (σ ⊕ σ) A)) = algebraMap A (MvPowerSeries σ A) :=
    (killCompl (R := A) (Function.Embedding.inr : σ ↪ σ ⊕ σ)).comp_algebraMap
  have h1 : specAlgMap A k hk ≫
      specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      1 := by
    rw [specAlgMap_specOpenPoint, one_eq_specOpenPoint A hU C.ε C.hε C.hone]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ)
      (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (C.τ r)) = algebraMap A _ (C.ε r)
    rw [killCompl_inr_rename_inl, C.hcc, ← c_eq_algebraMap]
  have h2 : specAlgMap A k hk ≫
      specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
        (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
      specOpenPoint A hU C.τ C.hτ_base := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => killCompl_rename_app (C.τ r)
  have hmain : specAlgMap A k hk ≫
      specOpenPoint A hU
        ((MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).toRingHom.comp C.τ)
        (by
          rw [RingHom.comp_assoc, C.hτ_base]
          exact (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).comp_algebraMap) =
      specOpenPoint A hU C.τ C.hτ_base := by
    rw [C.hmul, ← Category.assoc, comp_lift, h1, h2, Hom.one_def, MonObj.lift_comp_one_left]
  have hring := specOpenPoint_injective A hU _ _ ((specAlgMap_specOpenPoint A hU k hk _ _).symm.trans hmain)
  have hcomp : (k.comp (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0)).toRingHom).comp C.τ =
      (RingHom.id (MvPowerSeries σ A)).comp C.τ := by
    rw [RingHom.comp_assoc, RingHom.id_comp]; exact hring
  have hi := C.hτ_X _ _ hcomp i
  change killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ)
      (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0) (X i)) = X i at hi
  rwa [coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero C.hF0)] at hi

theorem assoc (i : σ) :
    MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ)
      (FGLData.blockV A σ)) (C.F j)) (FGLData.blockW A σ)) (C.F i) =
    MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ)
      (fun j => MvPowerSeries.subst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ))
        (C.F j))) (C.F i) := by
  have hX : ∀ (k : σ ⊕ (σ ⊕ σ)), constantCoeff (X k : MvPowerSeries (σ ⊕ (σ ⊕ σ)) A) = 0 :=
    fun k => constantCoeff_X k
  have hass := MonObj.lift_lift_assoc (C.point (FGLData.blockU A σ) fun j => hX _)
    (C.point (FGLData.blockV A σ) fun j => hX _) (C.point (FGLData.blockW A σ) fun j => hX _)
  rw [C.point_mul, C.point_mul, C.point_mul, C.point_mul] at hass
  exact congrFun (C.point_inj _ _ _ _ hass) i

theorem comm [IsCommMonObj 𝒢] (i : σ) :
    C.F i = MvPowerSeries.subst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
      (fun j => X (Sum.inl j))) (C.F i) := by
  have hX : ∀ (k : σ ⊕ σ), constantCoeff (X k : MvPowerSeries (σ ⊕ σ) A) = 0 :=
    fun k => constantCoeff_X k
  have hc := mul_comm (C.point (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) A))
    fun j => hX _) (C.point (fun j => X (Sum.inr j)) fun j => hX _)
  rw [Hom.mul_def, Hom.mul_def, C.point_mul, C.point_mul] at hc
  have h := congrFun (C.point_inj _ _ _ _ hc) i
  have hid : (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) A))
      (fun j => X (Sum.inr j))) = X := by
    funext k; rcases k with k | k <;> rfl
  simp only [hid, MvPowerSeries.subst_self, id] at h
  exact h

/-- **Unrescaled (`M = 1`) integral formal group law** attached to `SmoothChartData`. -/
def toIntFGL [IsCommMonObj 𝒢] : IntFGL A σ where
  F := C.F
  F0 := C.hF0
  unitL := C.unitL
  unitR := C.unitR
  assoc := C.assoc
  comm := C.comm

section FormalPointEmbedding
variable [IsCommMonObj 𝒢] [DecidableEq σ]
  {B : Type} [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  (J : TopNilIdeal B)

omit [DecidableEq σ] in
private theorem evPt_base (s : (C.toIntFGL.map (algebraMap A B)).Pt J) :
    (((aeval (IntFGL.hasEval_pt J s.2)).toRingHom.comp (MvPowerSeries.map (algebraMap A B))).comp
      C.τ).comp (openBaseHom A U) = algebraMap A B := by
  rw [RingHom.comp_assoc, RingHom.comp_assoc, C.hτ_base]
  refine RingHom.ext fun a => ?_
  change aeval (IntFGL.hasEval_pt J s.2)
    (MvPowerSeries.map (algebraMap A B) (MvPowerSeries.C a)) = algebraMap A B a
  rw [map_C, c_eq_algebraMap, AlgHom.commutes]; rfl

/-- **Canonical formal-point embedding `(G.map (algebraMap A B)).Pt J →+ Additive (Spec B ⟶ 𝒢)`**
for any complete linearly topologized `A`-algebra `B` and topologically nilpotent ideal
`J : TopNilIdeal B`. -/
def formalPointHom :
    (C.toIntFGL.map (algebraMap A B)).Pt J →+ Additive (specObjOver A B ⟶ 𝒢) where
  toFun s := Additive.ofMul (specOpenPoint A hU
    (((aeval (IntFGL.hasEval_pt J s.2)).toRingHom.comp (MvPowerSeries.map (algebraMap A B))).comp
      C.τ)
    (C.evPt_base J s))
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul (1 : specObjOver A B ⟶ 𝒢)
    apply congrArg Additive.ofMul
    rw [one_eq_specOpenPoint A hU C.ε C.hε C.hone]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change aeval (IntFGL.hasEval_pt J (0 : (C.toIntFGL.map (algebraMap A B)).Pt J).2)
        (MvPowerSeries.map (algebraMap A B) (C.τ r)) = algebraMap A B (C.ε r)
    have h0eq : aeval (IntFGL.hasEval_pt J (0 : (C.toIntFGL.map (algebraMap A B)).Pt J).2)
        (MvPowerSeries.map (algebraMap A B) (C.τ r)) =
        constantCoeff (MvPowerSeries.map (algebraMap A B) (C.τ r)) := by
      have hsum := hasSum_aeval
        (IntFGL.hasEval_pt J (0 : (C.toIntFGL.map (algebraMap A B)).Pt J).2)
        (MvPowerSeries.map (algebraMap A B) (C.τ r))
      have h0 : HasSum (fun d : σ →₀ ℕ => coeff d (MvPowerSeries.map (algebraMap A B) (C.τ r)) •
          (d.prod fun s n => ((0 : (C.toIntFGL.map (algebraMap A B)).Pt J).1 s) ^ n))
          (constantCoeff (MvPowerSeries.map (algebraMap A B) (C.τ r))) := by
        refine (hasSum_ite_eq (0 : σ →₀ ℕ)
          (constantCoeff (MvPowerSeries.map (algebraMap A B) (C.τ r)))).congr_fun fun d => ?_
        by_cases hd : d = 0
        · subst hd
          simp [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff_apply]
        · rw [if_neg hd]
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
            by_contra h
            exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
          have hp : (d.prod fun s n =>
              ((0 : (C.toIntFGL.map (algebraMap A B)).Pt J).1 s) ^ n) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
          rw [hp, smul_zero]
      exact hsum.unique h0
    rw [h0eq, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, C.hcc]
  map_add' s t := by
    rw [← ofMul_mul]
    apply congrArg Additive.ofMul
    rw [Hom.mul_def]
    let g : MvPowerSeries (σ ⊕ σ) A →+* B :=
      (aeval (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))).toRingHom.comp
        (MvPowerSeries.map (algebraMap A B))
    have hg : g.comp (algebraMap A (MvPowerSeries (σ ⊕ σ) A)) = algebraMap A B := by
      refine RingHom.ext fun a => ?_
      change aeval (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))
        (MvPowerSeries.map (algebraMap A B) (MvPowerSeries.C a)) = algebraMap A B a
      rw [map_C, c_eq_algebraMap, AlgHom.commutes]; rfl
    have h1 : specAlgMap A g hg ≫
        specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
          (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
        specOpenPoint A hU
          (((aeval (IntFGL.hasEval_pt J s.2)).toRingHom.comp
            (MvPowerSeries.map (algebraMap A B))).comp C.τ)
          (C.evPt_base J s) := by
      rw [specAlgMap_specOpenPoint]
      apply specOpenPoint_congr
      refine RingHom.ext fun r => ?_
      change aeval (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))
          (MvPowerSeries.map (algebraMap A B)
            (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (C.τ r))) =
        aeval (IntFGL.hasEval_pt J s.2) (MvPowerSeries.map (algebraMap A B) (C.τ r))
      have hmr : MvPowerSeries.map (algebraMap A B)
            (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (C.τ r)) =
          rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)
            (MvPowerSeries.map (algebraMap A B) (C.τ r)) := by
        ext d; simp [coeff_map, coeff_rename]
      rw [hmr, aeval_rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)
        (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2)) (IntFGL.hasEval_pt J s.2)]
    have h2 : specAlgMap A g hg ≫
        specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp C.τ)
          (by rw [RingHom.comp_assoc, C.hτ_base]; exact (rename _).comp_algebraMap) =
        specOpenPoint A hU
          (((aeval (IntFGL.hasEval_pt J t.2)).toRingHom.comp
            (MvPowerSeries.map (algebraMap A B))).comp C.τ)
          (C.evPt_base J t) := by
      rw [specAlgMap_specOpenPoint]
      apply specOpenPoint_congr
      refine RingHom.ext fun r => ?_
      change aeval (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))
          (MvPowerSeries.map (algebraMap A B)
            (rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (C.τ r))) =
        aeval (IntFGL.hasEval_pt J t.2) (MvPowerSeries.map (algebraMap A B) (C.τ r))
      have hmr : MvPowerSeries.map (algebraMap A B)
            (rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (C.τ r)) =
          rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)
            (MvPowerSeries.map (algebraMap A B) (C.τ r)) := by
        ext d; simp [coeff_map, coeff_rename]
      rw [hmr, aeval_rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)
        (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2)) (IntFGL.hasEval_pt J t.2)]
    rw [← h1, ← h2, ← comp_lift, Category.assoc, ← C.hmul, specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change aeval (IntFGL.hasEval_pt J (s + t).2) (MvPowerSeries.map (algebraMap A B) (C.τ r)) =
      aeval (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))
        (MvPowerSeries.map (algebraMap A B)
          (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero C.hF0) (C.τ r)))
    have hF := hasSubst_of_constantCoeff_zero C.hF0
    rw [coe_substAlgHom, map_subst hF]
    have hFφ : HasSubst (fun i => MvPowerSeries.map (algebraMap A B) (C.F i)) :=
      hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_map_eq_zero (algebraMap A B) (C.hF0 i)
    exact (aeval_subst' hFφ (IntFGL.hasEval_pt J (IntFGL.elim_mem J s.2 t.2))
      (IntFGL.hasEval_pt J (s + t).2) rfl (MvPowerSeries.map (algebraMap A B) (C.τ r))).symm

/-- **Injectivity of `formalPointHom`**: distinct formal points give distinct `B`-points of `𝒢`. -/
theorem formalPointHom_injective : Function.Injective (C.formalPointHom J) := by
  intro s t hst
  have h1 : specOpenPoint A hU
      (((aeval (IntFGL.hasEval_pt J s.2)).toRingHom.comp
        (MvPowerSeries.map (algebraMap A B))).comp C.τ)
      (C.evPt_base J s) =
    specOpenPoint A hU
      (((aeval (IntFGL.hasEval_pt J t.2)).toRingHom.comp
        (MvPowerSeries.map (algebraMap A B))).comp C.τ)
      (C.evPt_base J t) := congrArg Additive.toMul hst
  have hring := specOpenPoint_injective A hU _ _ h1
  apply IntFGL.Pt.ext
  funext i
  have hi := C.hτ_X _ _ hring i
  change aeval (IntFGL.hasEval_pt J s.2) (MvPowerSeries.map (algebraMap A B) (X i)) =
    aeval (IntFGL.hasEval_pt J t.2) (MvPowerSeries.map (algebraMap A B) (X i)) at hi
  rw [map_X, aeval_X', aeval_X'] at hi
  exact hi

end FormalPointEmbedding

/-- **Fourfold formal-point embedding for `D_0 = A⁴`**: injects `(G⁴.map (algebraMap A B)).Pt J`
into `Fin 4 → Additive (Spec B ⟶ 𝒢)`. -/
def prod4FormalPointHom [IsCommMonObj 𝒢] {U : 𝒢.left.Opens} {hU : IsAffineOpen U}
    (C : SmoothChartData A 𝒢 U hU (Fin 2))
    {B : Type} [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
    (J : TopNilIdeal B) :
    (C.toIntFGL.prod4.map (algebraMap A B)).Pt J →+ (Fin 4 → Additive (specObjOver A B ⟶ 𝒢)) :=
  let e := (IntFGL.ptEquivOfEq J (IntFGL.map_prod4 (algebraMap A B) C.toIntFGL)).trans
    (IntFGL.prod4PtEquiv J (C.toIntFGL.map (algebraMap A B)))
  { toFun := fun s k => C.formalPointHom J (e s k)
    map_zero' := by funext k; rw [map_zero]; exact map_zero _
    map_add' := fun s t => by funext k; rw [map_add]; exact map_add _ _ _ }

theorem prod4FormalPointHom_injective [IsCommMonObj 𝒢] {U : 𝒢.left.Opens} {hU : IsAffineOpen U}
    (C : SmoothChartData A 𝒢 U hU (Fin 2))
    {B : Type} [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
    (J : TopNilIdeal B) :
    Function.Injective (C.prod4FormalPointHom J) := by
  let e := (IntFGL.ptEquivOfEq J (IntFGL.map_prod4 (algebraMap A B) C.toIntFGL)).trans
    (IntFGL.prod4PtEquiv J (C.toIntFGL.map (algebraMap A B)))
  intro s t hst
  exact e.injective (funext fun k => C.formalPointHom_injective J (congrFun hst k))

end SmoothChartData

end UnrescaledSmoothFGL

/-- Pure-algebra factorization over an opaque standard étale `A[X₁,…,Xₙ]`-algebra `B`: any
`A`-algebra map `Φ_loc : B →ₐ[A] A⟦Fin n ⊕ Fin n⟧` with `constantCoeff ∘ Φ_loc = ε_loc` equals
`(subst F).comp τ_loc`. -/
private theorem factor_standardEtale_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (n : ℕ) [Algebra (MvPolynomial (Fin n) A) B]
    [IsScalarTower A (MvPolynomial (Fin n) A) B]
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    (ε_loc : B →ₐ[A] A) (τ_loc : B →ₐ[A] MvPowerSeries (Fin n) A)
    (hcc_loc : ∀ r : B, constantCoeff (τ_loc r) = ε_loc r)
    (ht_X : ∀ i : Fin n,
      τ_loc (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i) -
        algebraMap A B (ε_loc (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i)))) =
        MvPowerSeries.X i)
    (Φ_loc : B →ₐ[A] MvPowerSeries (Fin n ⊕ Fin n) A)
    (hccΦ_loc : ∀ b : B, constantCoeff (Φ_loc b) = ε_loc b) :
    ∃ (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) A)
      (hF0 : ∀ i, constantCoeff (F i) = 0),
      Φ_loc = (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0)).comp τ_loc := by
  let t : Fin n → B := fun i =>
    algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i) -
      algebraMap A B (ε_loc (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i)))
  let F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) A := fun i => Φ_loc (t i)
  have hF0 : ∀ i, constantCoeff (F i) = 0 := fun i => by
    change constantCoeff (Φ_loc (t i)) = 0
    rw [hccΦ_loc, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  refine ⟨F, hF0, ?_⟩
  apply standardEtale_hom_unique_ring P
  · intro i
    have hti : algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i) =
        t i + algebraMap A B
          (ε_loc (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i))) :=
      (sub_add_cancel _ _).symm
    rw [hti, map_add, map_add, AlgHom.commutes, AlgHom.commutes]
    change Φ_loc (t i) + _ =
      MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0) (τ_loc (t i)) + _
    rw [coe_substAlgHom, ht_X i, subst_X (hasSubst_of_constantCoeff_zero hF0)]
  · rw [hccΦ_loc]
    change ε_loc P.x =
      constantCoeff (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0) (τ_loc P.x))
    rw [coe_substAlgHom]
    have h0 : constantCoeff (τ_loc P.x - MvPowerSeries.C (ε_loc P.x)) = 0 := by
      rw [map_sub, hcc_loc, constantCoeff_C, sub_self]
    have hs := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hF0) hF0 h0
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hF0), map_sub, coe_substAlgHom,
      subst_C, map_sub, constantCoeff_C, sub_eq_zero] at hs
    exact hs.symm

/-- Pure-algebra factorization helper over an opaque smooth `A`-algebra `S`: any `A`-algebra map
`Φ : S →+* A⟦Fin n ⊕ Fin n⟧` with `constantCoeff ∘ Φ = ε` factors through the unrescaled Taylor
chart `τ : S →ₐ[A] A⟦Fin n⟧` via a centred series tuple `F : Fin n → A⟦Fin n ⊕ Fin n⟧`. -/
private theorem factor_unrescaled_of_standardEtale {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (ε : S →ₐ[A] A) (f : S) (hf : IsUnit (ε f)) (n : ℕ)
    [Algebra (MvPolynomial (Fin n) A) (Localization.Away f)]
    [IsScalarTower A (MvPolynomial (Fin n) A) (Localization.Away f)]
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) (Localization.Away f))
    (ε_loc : Localization.Away f →ₐ[A] A)
    (τ_loc : Localization.Away f →ₐ[A] MvPowerSeries (Fin n) A)
    (hε_loc : ∀ s : S, ε_loc (algebraMap S (Localization.Away f) s) = ε s)
    (hcc_loc : ∀ r : Localization.Away f, constantCoeff (τ_loc r) = ε_loc r)
    (ht_X : ∀ i : Fin n,
      τ_loc (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i) -
        algebraMap A (Localization.Away f)
          (ε_loc (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i)))) =
        MvPowerSeries.X i)
    (Φ : S →+* MvPowerSeries (Fin n ⊕ Fin n) A)
    (hΦ_base : Φ.comp (algebraMap A S) = algebraMap A (MvPowerSeries (Fin n ⊕ Fin n) A))
    (hccΦ : ∀ r : S, constantCoeff (Φ r) = ε r) :
    ∃ (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) A)
      (hF0 : ∀ i, constantCoeff (F i) = 0),
      Φ = (MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0)).toRingHom.comp
        (τ_loc.toRingHom.comp (algebraMap S (Localization.Away f))) := by
  have hΦf_unit : IsUnit (Φ f) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hccΦ]
    exact hf
  let Φ_loc : Localization.Away f →ₐ[A] MvPowerSeries (Fin n ⊕ Fin n) A :=
    { toRingHom := IsLocalization.Away.lift f (g := Φ) hΦf_unit
      commutes' := fun c => by
        change IsLocalization.Away.lift f (g := Φ) hΦf_unit
          (algebraMap S (Localization.Away f) (algebraMap A S c)) = _
        rw [IsLocalization.Away.lift_eq f hΦf_unit]
        exact RingHom.congr_fun hΦ_base c }
  have hccΦ_loc : ∀ b : Localization.Away f, constantCoeff (Φ_loc b) = ε_loc b := by
    have h1 : (constantCoeff (σ := Fin n ⊕ Fin n) (R := A)).comp Φ_loc.toRingHom =
        ε_loc.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      refine RingHom.ext fun r => ?_
      change constantCoeff (IsLocalization.Away.lift f (g := Φ) hΦf_unit
          (algebraMap S (Localization.Away f) r)) =
        ε_loc (algebraMap S (Localization.Away f) r)
      rw [IsLocalization.Away.lift_eq f hΦf_unit, hccΦ, hε_loc]
    exact fun b => RingHom.congr_fun h1 b
  obtain ⟨F, hF0, hΦ_eq_subst⟩ :=
    factor_standardEtale_eq n P ε_loc τ_loc hcc_loc ht_X Φ_loc hccΦ_loc
  refine ⟨F, hF0, RingHom.ext fun r => ?_⟩
  have h1 : Φ_loc (algebraMap S (Localization.Away f) r) =
      MvPowerSeries.substAlgHom (hasSubst_of_constantCoeff_zero hF0)
        (τ_loc (algebraMap S (Localization.Away f) r)) :=
    AlgHom.congr_fun hΦ_eq_subst (algebraMap S (Localization.Away f) r)
  have h2 : Φ_loc (algebraMap S (Localization.Away f) r) = Φ r :=
    IsLocalization.Away.lift_eq f (g := Φ) hΦf_unit r
  exact h2.symm.trans h1

section SmoothSectionConstruction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory IsLocalRing
open scoped CategoryTheory.MonObj

section LocalTensor
variable {A : Type*} [CommRing A] [IsLocalRing A] {R : Type*} [CommRing R] [Algebra A R] {σ : Type*}

/-- Evaluation `ev ⊗ ev : R ⊗_A R →ₐ[A] A`. -/
def tensorEvalRing (ev : R →ₐ[A] A) : TensorProduct A R R →ₐ[A] A :=
  Algebra.TensorProduct.lift ev ev fun _ _ => Commute.all _ _

omit [IsLocalRing A] in
theorem tensorEvalRing_tmul (ev : R →ₐ[A] A) (a b : R) :
    tensorEvalRing ev (a ⊗ₜ b) = ev a * ev b := by
  simp [tensorEvalRing]

/-- The prime ideal `(ev ⊗ ev)⁻¹(𝔪_A)` of `R ⊗_A R`. -/
def tensorMaxPrime (ev : R →ₐ[A] A) : Ideal (TensorProduct A R R) :=
  Ideal.comap (tensorEvalRing ev).toRingHom (maximalIdeal A)

instance tensorMaxPrime_isPrime (ev : R →ₐ[A] A) : (tensorMaxPrime ev).IsPrime :=
  Ideal.IsPrime.comap (tensorEvalRing ev).toRingHom

/-- Two-block Taylor map `τ ⊗ τ : R ⊗_A R →ₐ[A] A⟦σ ⊕ σ⟧`. -/
def tensorTaylorRing (τ : R →ₐ[A] MvPowerSeries σ A) :
    TensorProduct A R R →ₐ[A] MvPowerSeries (σ ⊕ σ) A :=
  Algebra.TensorProduct.lift
    ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).comp τ)
    ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).comp τ)
    fun _ _ => Commute.all _ _

omit [IsLocalRing A] in
theorem tensorTaylorRing_tmul (τ : R →ₐ[A] MvPowerSeries σ A) (a b : R) :
    tensorTaylorRing τ (a ⊗ₜ b) =
      rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (τ a) *
        rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (τ b) := by
  simp [tensorTaylorRing]

omit [IsLocalRing A] in
theorem constantCoeff_tensorTaylorRing (ev : R →ₐ[A] A) (τ : R →ₐ[A] MvPowerSeries σ A)
    (hτ : ∀ r, constantCoeff (τ r) = ev r) (t : TensorProduct A R R) :
    constantCoeff (tensorTaylorRing τ t) = tensorEvalRing ev t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [tensorTaylorRing_tmul, map_mul, constantCoeff_rename, constantCoeff_rename, hτ, hτ,
      tensorEvalRing_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- Two-block Taylor map on the localization `(R ⊗_A R)_{(ev ⊗ ev)⁻¹(𝔪_A)}`. -/
def tensorTaylorLocRing (ev : R →ₐ[A] A) (τ : R →ₐ[A] MvPowerSeries σ A)
    (hτ : ∀ r, constantCoeff (τ r) = ev r) :
    Localization.AtPrime (tensorMaxPrime ev) →+* MvPowerSeries (σ ⊕ σ) A :=
  IsLocalization.lift (M := (tensorMaxPrime ev).primeCompl) (g := (tensorTaylorRing τ).toRingHom) (by
    rintro ⟨t, ht⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (constantCoeff (tensorTaylorRing τ t))
    rw [constantCoeff_tensorTaylorRing ev τ hτ]
    by_contra hnu
    exact ht ((mem_maximalIdeal (tensorEvalRing ev t)).mpr hnu))

theorem tensorTaylorLocRing_algebraMap (ev : R →ₐ[A] A) (τ : R →ₐ[A] MvPowerSeries σ A)
    (hτ : ∀ r, constantCoeff (τ r) = ev r) (t : TensorProduct A R R) :
    tensorTaylorLocRing ev τ hτ (algebraMap _ _ t) = tensorTaylorRing τ t :=
  IsLocalization.lift_eq _ t

theorem tensorTaylorLocRing_algebraMap_base (ev : R →ₐ[A] A) (τ : R →ₐ[A] MvPowerSeries σ A)
    (hτ : ∀ r, constantCoeff (τ r) = ev r) (c : A) :
    tensorTaylorLocRing ev τ hτ (algebraMap A (Localization.AtPrime (tensorMaxPrime ev)) c) = C c := by
  rw [IsScalarTower.algebraMap_apply A (TensorProduct A R R), tensorTaylorLocRing_algebraMap,
    AlgHom.commutes]
  rfl

/-- Local evaluation `(R ⊗_A R)_{(ev ⊗ ev)⁻¹(𝔪_A)} →+* A`. -/
def tensorEvalLocRing (ev : R →ₐ[A] A) : Localization.AtPrime (tensorMaxPrime ev) →+* A :=
  IsLocalization.lift (M := (tensorMaxPrime ev).primeCompl) (g := (tensorEvalRing ev).toRingHom) (by
    rintro ⟨t, ht⟩
    by_contra hnu
    exact ht ((mem_maximalIdeal (tensorEvalRing ev t)).mpr hnu))

theorem tensorEvalLocRing_algebraMap (ev : R →ₐ[A] A) (t : TensorProduct A R R) :
    tensorEvalLocRing ev (algebraMap _ _ t) = tensorEvalRing ev t :=
  IsLocalization.lift_eq _ t

theorem constantCoeff_tensorTaylorLocRing (ev : R →ₐ[A] A) (τ : R →ₐ[A] MvPowerSeries σ A)
    (hτ : ∀ r, constantCoeff (τ r) = ev r) (a : Localization.AtPrime (tensorMaxPrime ev)) :
    constantCoeff (tensorTaylorLocRing ev τ hτ a) = tensorEvalLocRing ev a := by
  have h : (constantCoeff (σ := σ ⊕ σ) (R := A)).comp (tensorTaylorLocRing ev τ hτ) =
      tensorEvalLocRing ev := by
    apply IsLocalization.ringHom_ext (tensorMaxPrime ev).primeCompl
    refine RingHom.ext fun t => ?_
    change constantCoeff (tensorTaylorLocRing ev τ hτ (algebraMap _ _ t)) =
      tensorEvalLocRing ev (algebraMap _ _ t)
    rw [tensorTaylorLocRing_algebraMap, tensorEvalLocRing_algebraMap,
      constantCoeff_tensorTaylorRing ev τ hτ]
  exact RingHom.congr_fun h a

theorem comap_maximalIdeal_tensorEvalLocRing (ev : R →ₐ[A] A) :
    Ideal.comap (tensorEvalLocRing ev) (maximalIdeal A) =
      maximalIdeal (Localization.AtPrime (tensorMaxPrime ev)) := by
  ext a
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    not_iff_not]
  constructor
  · intro hu
    obtain ⟨⟨t, s, hs⟩, ha⟩ := IsLocalization.surj (tensorMaxPrime ev).primeCompl a
    have ht_not : t ∉ tensorMaxPrime ev := by
      intro ht
      have h1 : tensorEvalLocRing ev a * tensorEvalRing ev s = tensorEvalRing ev t := by
        rw [← tensorEvalLocRing_algebraMap ev s, ← map_mul, ← tensorEvalLocRing_algebraMap ev t]
        exact congrArg (tensorEvalLocRing ev) ha
      have hsu : IsUnit (tensorEvalRing ev s) := by
        by_contra hnu; exact hs ((mem_maximalIdeal _).mpr hnu)
      have htu : IsUnit (tensorEvalRing ev t) := h1 ▸ hu.mul hsu
      exact (mem_maximalIdeal _).mp ht htu
    have htu' : IsUnit (algebraMap (TensorProduct A R R)
        (Localization.AtPrime (tensorMaxPrime ev)) t) :=
      IsLocalization.map_units (Localization.AtPrime (tensorMaxPrime ev))
        (⟨t, ht_not⟩ : (tensorMaxPrime ev).primeCompl)
    have hsu' : IsUnit (algebraMap (TensorProduct A R R)
        (Localization.AtPrime (tensorMaxPrime ev)) s) :=
      IsLocalization.map_units (Localization.AtPrime (tensorMaxPrime ev))
        (⟨s, hs⟩ : (tensorMaxPrime ev).primeCompl)
    have ha_eq : a = algebraMap _ _ t * (hsu'.unit⁻¹ : _) := by
      calc a = (a * algebraMap _ _ s) * (hsu'.unit⁻¹ : _) := by
            rw [mul_assoc, hsu'.mul_val_inv, mul_one]
        _ = algebraMap _ _ t * (hsu'.unit⁻¹ : _) := by rw [ha]
    rw [ha_eq]
    exact htu'.mul (Units.isUnit _)
  · intro hu
    exact hu.map (tensorEvalLocRing ev)

end LocalTensor

/-- **Comultiplication Taylor map** on an affine neighborhood `U` of the identity section over a
local ring `A`: given any centred `A`-algebra map `τ : Γ(𝒢, U) →ₐ[A] A⟦σ⟧`, produces
`Φ : Γ(𝒢, U) →+* A⟦σ ⊕ σ⟧` matching `μ[𝒢]` on `specOpenPoint` with `constantCoeff ∘ Φ = ε`. -/
theorem exists_comul_of_section {A : Type} [CommRing A] [IsLocalRing A]
    (𝒢 : Over (ringBase A)) [GrpObj 𝒢]
    (U : 𝒢.left.Opens) (hU : IsAffineOpen U)
    (he : (1 : specObjOver A A ⟶ 𝒢).left.base (IsLocalRing.closedPoint A) ∈ U)
    (ε₀ : Γ(𝒢.left, U) →+* A) (hε₀ : ε₀.comp (openBaseHom A U) = algebraMap A A)
    (hone₀ : specOpenPoint A hU ε₀ hε₀ = (1 : specObjOver A A ⟶ 𝒢))
    {σ : Type} [Fintype σ]
    (τ : Γ(𝒢.left, U) →+* MvPowerSeries σ A)
    (hτ_base : τ.comp (openBaseHom A U) = algebraMap A (MvPowerSeries σ A))
    (hcc : ∀ r, constantCoeff (τ r) = ε₀ r) :
    ∃ (Φ : Γ(𝒢.left, U) →+* MvPowerSeries (σ ⊕ σ) A)
      (hΦ_base : Φ.comp (openBaseHom A U) = algebraMap A (MvPowerSeries (σ ⊕ σ) A)),
      (∀ r, constantCoeff (Φ r) = ε₀ r) ∧
      specOpenPoint A hU Φ hΦ_base =
        lift
          (specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
            (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap))
          (specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
            (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap)) ≫ μ[𝒢] := by
  let _ : Algebra A Γ(𝒢.left, U) := (openBaseHom A U).toAlgebra
  let ε : Γ(𝒢.left, U) →ₐ[A] A :=
    { toRingHom := ε₀, commutes' := fun c => RingHom.congr_fun hε₀ c }
  let τA : Γ(𝒢.left, U) →ₐ[A] MvPowerSeries σ A :=
    { toRingHom := τ, commutes' := fun c => RingHom.congr_fun hτ_base c }
  let TT := TensorProduct A Γ(𝒢.left, U) Γ(𝒢.left, U)
  let LT := Localization.AtPrime (tensorMaxPrime ε)
  let iL : Γ(𝒢.left, U) →+* LT :=
    (algebraMap TT LT).comp Algebra.TensorProduct.includeLeftRingHom
  let iR : Γ(𝒢.left, U) →+* LT :=
    (algebraMap TT LT).comp
      (Algebra.TensorProduct.includeRight : Γ(𝒢.left, U) →ₐ[A] TT).toRingHom
  have hiL : iL.comp (openBaseHom A U) = algebraMap A LT := RingHom.ext fun c => by
    change algebraMap TT LT (algebraMap A Γ(𝒢.left, U) c ⊗ₜ 1) = algebraMap A LT c
    rw [IsScalarTower.algebraMap_apply A TT LT]; rfl
  have hiR : iR.comp (openBaseHom A U) = algebraMap A LT := RingHom.ext fun c => by
    change algebraMap TT LT (1 ⊗ₜ algebraMap A Γ(𝒢.left, U) c) = algebraMap A LT c
    rw [IsScalarTower.algebraMap_apply A TT LT, Algebra.TensorProduct.algebraMap_apply']
  let a1 := specOpenPoint A hU iL hiL
  let a2 := specOpenPoint A hU iR hiR
  let mL : specObjOver A LT ⟶ 𝒢 := lift a1 a2 ≫ μ[𝒢]
  let eL : LT →+* A := tensorEvalLocRing ε
  have heL : eL.comp (algebraMap A LT) = algebraMap A A := RingHom.ext fun c => by
    change tensorEvalLocRing ε (algebraMap A LT c) = c
    rw [IsScalarTower.algebraMap_apply A TT LT, tensorEvalLocRing_algebraMap, AlgHom.commutes]; rfl
  let z := specAlgMap A eL heL
  have hz1 : z ≫ a1 = 1 := by
    rw [specAlgMap_specOpenPoint, hone₀.symm]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change tensorEvalLocRing ε (algebraMap TT LT (r ⊗ₜ 1)) = ε₀ r
    rw [tensorEvalLocRing_algebraMap, tensorEvalRing_tmul, map_one, mul_one]; rfl
  have hz2 : z ≫ a2 = 1 := by
    rw [specAlgMap_specOpenPoint, hone₀.symm]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change tensorEvalLocRing ε (algebraMap TT LT (1 ⊗ₜ r)) = ε₀ r
    rw [tensorEvalLocRing_algebraMap, tensorEvalRing_tmul, map_one, one_mul]; rfl
  have hzm : z ≫ mL = 1 := by
    change z ≫ lift a1 a2 ≫ μ[𝒢] = 1
    rw [← Category.assoc, comp_lift, hz1, hz2, Hom.one_def, MonObj.lift_comp_one_right]
  have hpt : (Spec.map (CommRingCat.ofHom eL)).base (IsLocalRing.closedPoint A) =
      IsLocalRing.closedPoint LT := by
    apply PrimeSpectrum.ext
    exact comap_maximalIdeal_tensorEvalLocRing ε
  have hclosed : mL.left.base (IsLocalRing.closedPoint LT) ∈ U := by
    have h1 := congrArg (fun m => m.left.base (IsLocalRing.closedPoint A)) hzm
    change mL.left.base ((Spec.map (CommRingCat.ofHom eL)).base (IsLocalRing.closedPoint A)) =
      (1 : specObjOver A A ⟶ 𝒢).left.base (IsLocalRing.closedPoint A) at h1
    rw [hpt] at h1
    rw [h1]; exact he
  have hallM : ∀ x, mL.left.base x ∈ U := fun x =>
    ((IsLocalRing.specializes_closedPoint x).map mL.left.continuous).mem_open U.isOpen hclosed
  obtain ⟨ψ, hψ, hψeq⟩ := exists_specOpenPoint_eq A hU mL hallM
  have heLψ : eL.comp ψ = ε₀ := by
    have h1 : specOpenPoint A hU (eL.comp ψ) (by rw [RingHom.comp_assoc, hψ, heL]) =
        specOpenPoint A hU ε₀ hε₀ := by
      rw [← specAlgMap_specOpenPoint A hU eL heL ψ hψ, hψeq, hzm, hone₀]
    exact specOpenPoint_injective A hU _ _ h1
  let TL : LT →+* MvPowerSeries (σ ⊕ σ) A := tensorTaylorLocRing ε τA hcc
  have hTL : TL.comp (algebraMap A LT) = algebraMap A (MvPowerSeries (σ ⊕ σ) A) :=
    RingHom.ext fun c => by
      change tensorTaylorLocRing ε τA hcc (algebraMap A LT c) = _
      rw [tensorTaylorLocRing_algebraMap_base, ← c_eq_algebraMap]
  let Φ : Γ(𝒢.left, U) →+* MvPowerSeries (σ ⊕ σ) A := TL.comp ψ
  have hΦ_base : Φ.comp (openBaseHom A U) = algebraMap A (MvPowerSeries (σ ⊕ σ) A) := by
    change TL.comp (ψ.comp (openBaseHom A U)) = _
    rw [hψ, hTL]
  have hccΦ : ∀ r, constantCoeff (Φ r) = ε₀ r := fun r => by
    change constantCoeff (tensorTaylorLocRing ε τA hcc (ψ r)) = ε₀ r
    rw [constantCoeff_tensorTaylorLocRing ε τA hcc]
    exact RingHom.congr_fun heLψ r
  let θ := specAlgMap A TL hTL
  have hθm : θ ≫ mL = specOpenPoint A hU Φ hΦ_base := by
    rw [← hψeq, specAlgMap_specOpenPoint]
  have hθ1 : θ ≫ a1 =
      specOpenPoint A hU ((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
        (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap) := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change tensorTaylorLocRing ε τA hcc (algebraMap TT LT (r ⊗ₜ 1)) = rename _ (τ r)
    rw [tensorTaylorLocRing_algebraMap, tensorTaylorRing_tmul, map_one, map_one, mul_one]; rfl
  have hθ2 : θ ≫ a2 =
      specOpenPoint A hU ((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ)
        (by rw [RingHom.comp_assoc, hτ_base]; exact (rename _).comp_algebraMap) := by
    rw [specAlgMap_specOpenPoint]
    apply specOpenPoint_congr
    refine RingHom.ext fun r => ?_
    change tensorTaylorLocRing ε τA hcc (algebraMap TT LT (1 ⊗ₜ r)) = rename _ (τ r)
    rw [tensorTaylorLocRing_algebraMap, tensorTaylorRing_tmul, map_one, map_one, one_mul]; rfl
  refine ⟨Φ, hΦ_base, hccΦ, ?_⟩
  rw [← hθm, ← hθ1, ← hθ2]
  change θ ≫ lift a1 a2 ≫ μ[𝒢] = _
  rw [← Category.assoc, comp_lift]

/-- **Unrescaled smooth formal chart & `IntFGL` from a smooth affine neighborhood of the identity
section over a local ring `A`** (e.g. `𝒪_v`): given a commutative group scheme `𝒢 → Spec A` and an
affine open `U` containing the closed point of the identity section such that `Γ(𝒢, U)` is finitely
presented over `A` and smooth over `A` at the closed identity point, there exists a dimension `n`
and an unrescaled (`M = 1`) `SmoothChartData A 𝒢 U hU (Fin n)` (hence an unrescaled
`IntFGL A (Fin n)` with injective `formalPointHom`!). -/
theorem exists_smoothChartData_of_smoothAt {A : Type} [CommRing A] [IsLocalRing A]
    (𝒢 : Over (ringBase A)) [GrpObj 𝒢] [IsCommMonObj 𝒢]
    (U : 𝒢.left.Opens) (hU : IsAffineOpen U)
    (he : (1 : specObjOver A A ⟶ 𝒢).left.base (IsLocalRing.closedPoint A) ∈ U)
    (hfp : letI : Algebra A Γ(𝒢.left, U) := (openBaseHom A U).toAlgebra
      Algebra.FinitePresentation A Γ(𝒢.left, U))
    (hsmooth : ∀ (ε : Γ(𝒢.left, U) →+* A) (hε : ε.comp (openBaseHom A U) = algebraMap A A),
      (1 : specObjOver A A ⟶ 𝒢) = specOpenPoint A hU ε hε →
      letI : Algebra A Γ(𝒢.left, U) := (openBaseHom A U).toAlgebra
      Algebra.IsSmoothAt A (Ideal.comap ε (maximalIdeal A))) :
    ∃ (n : ℕ), Nonempty (SmoothChartData A 𝒢 U hU (Fin n)) := by
  let _ : Algebra A Γ(𝒢.left, U) := (openBaseHom A U).toAlgebra
  have hall1 : ∀ x, (1 : specObjOver A A ⟶ 𝒢).left.base x ∈ U := fun x =>
    ((IsLocalRing.specializes_closedPoint x).map (1 : specObjOver A A ⟶ 𝒢).left.continuous).mem_open U.isOpen he
  obtain ⟨ε₀, hε₀, hone₀⟩ := exists_specOpenPoint_eq A hU (1 : specObjOver A A ⟶ 𝒢) hall1
  let ε : Γ(𝒢.left, U) →ₐ[A] A :=
    { toRingHom := ε₀, commutes' := fun c => RingHom.congr_fun hε₀ c }
  have _ : Algebra.FinitePresentation A Γ(𝒢.left, U) := hfp
  have _ : Algebra.IsSmoothAt A (Ideal.comap ε.toRingHom (maximalIdeal A)) :=
    hsmooth ε₀ hε₀ hone₀.symm
  obtain ⟨f, hf, n, instAlg, htower, P, ε_loc, τ_loc, hε_loc, hcc_loc, ht_X⟩ :=
    smoothAt_exists_unrescaledTaylor ε
  let _ : Algebra (MvPolynomial (Fin n) A) (Localization.Away f) := instAlg
  let _ : IsScalarTower A (MvPolynomial (Fin n) A) (Localization.Away f) := htower
  let τ : Γ(𝒢.left, U) →+* MvPowerSeries (Fin n) A :=
    τ_loc.toRingHom.comp (algebraMap Γ(𝒢.left, U) (Localization.Away f))
  have hτ_base : τ.comp (openBaseHom A U) = algebraMap A (MvPowerSeries (Fin n) A) :=
    RingHom.ext fun c => by
      change τ_loc (algebraMap Γ(𝒢.left, U) (Localization.Away f) (algebraMap A Γ(𝒢.left, U) c)) = _
      rw [← IsScalarTower.algebraMap_apply A Γ(𝒢.left, U) (Localization.Away f), τ_loc.commutes]
  have hcc : ∀ r, constantCoeff (τ r) = ε₀ r := fun r => by
    change constantCoeff (τ_loc (algebraMap _ _ r)) = ε₀ r
    rw [hcc_loc, hε_loc]; rfl
  obtain ⟨Φ, hΦ_base, hccΦ, hspecΦ⟩ :=
    exists_comul_of_section 𝒢 U hU he ε₀ hε₀ hone₀ τ hτ_base hcc
  obtain ⟨F, hF0, hΦ_subst_R⟩ :=
    factor_unrescaled_of_standardEtale ε f hf n P ε_loc τ_loc hε_loc hcc_loc ht_X Φ hΦ_base hccΦ
  let t : Fin n → Localization.Away f := fun i =>
    algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i) -
      algebraMap A (Localization.Away f)
        (ε_loc (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i)))
  refine ⟨n, ⟨{
    ε := ε₀
    hε := hε₀
    hone := hone₀.symm
    τ := τ
    hτ_base := hτ_base
    hcc := hcc
    hτ_X := fun g₁ g₂ hcomp i => by
      have hloc : g₁.comp τ_loc.toRingHom = g₂.comp τ_loc.toRingHom :=
        IsLocalization.ringHom_ext (Submonoid.powers f) hcomp
      have hi := RingHom.congr_fun hloc (t i)
      change g₁ (τ_loc (t i)) = g₂ (τ_loc (t i)) at hi
      rwa [ht_X i] at hi
    F := F
    hF0 := hF0
    hmul := (specOpenPoint_congr A hU _ _ hΦ_subst_R.symm).trans hspecΦ
  }⟩⟩

end SmoothSectionConstruction

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

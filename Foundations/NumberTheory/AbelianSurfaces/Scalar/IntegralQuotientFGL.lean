/- Ravel Project, various models
**The quotient formal group law `G / ⟨h⟩`** (step (b)3, part 1).

* `twoPt Γ = (Γ(U), Γ(V))`, `threePt Γ = (Γ(U), Γ(V), Γ(W))`; their substitutions factor through
  block substitutions and are injective.
* `IntFGL.exists_cyclicCoords`: the invariant coordinates `Γ = (N(U_a), W_j)` with their
  congruences.
* `IntFGL.exists_quotientLaw`: `Γ_i(F(U,V)) = F'_i(Γ(U), Γ(V))` for a unique `F'`, by descending
  `Γ_i(F(U,V))` first in `U` (it is `T_h^{(U)}`-invariant) and then in `V`.
* `IntFGL.quotient_F0/unitL/unitR/comm/assoc`: `F'` is again an integral formal group law;
  `IntFGL.exists_quotientFGL` packages `G / ⟨h⟩` with `Γ : G → G / ⟨h⟩`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientBlock
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section Points
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ τ ρ : Type*}

theorem subst_rename_pt (e : σ ↪ τ) {P : τ → MvPowerSeries ρ A} (hP : HasSubst P)
    (f : MvPowerSeries σ A) : MvPowerSeries.subst P (rename e f) = MvPowerSeries.subst (P ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hP]
  congr 1
  funext i
  exact subst_X hP (e i)

theorem constantCoeff_subst_cc0 {a : σ → MvPowerSeries τ A} (ha : HasSubst a)
    (h0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ A) :
    constantCoeff (MvPowerSeries.subst a f) = constantCoeff f := by
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [← coe_substAlgHom ha, map_add, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes,
    ← MvPowerSeries.c_eq_algebraMap, map_add, constantCoeff_C, coe_substAlgHom,
    constantCoeff_subst_eq_zero ha h0
      (by rw [map_sub, ← MvPowerSeries.c_eq_algebraMap, constantCoeff_C, sub_self]), add_zero]

theorem subst_blockPt_rename_of_disjoint [Finite τ] (e1 e2 : σ ↪ τ) (hd : ∀ i j, e1 i ≠ e2 j)
    {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (f : MvPowerSeries σ A) :
    MvPowerSeries.subst (blockPt e1 Γ) (rename e2 f) = rename e2 f := by
  rw [subst_rename_pt e2 (hasSubst_of_constantCoeff_zero (constantCoeff_blockPt e1 hΓ0)),
    rename_eq_subst]
  congr 1
  funext j
  exact blockPt_apply_of_notMem e1 Γ fun i => hd i j

/-- `(Γ(U), Γ(V))`. -/
def twoPt (Γ : σ → MvPowerSeries σ A) : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A :=
  Sum.elim (fun k => rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) (Γ k))
    (fun k => rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) (Γ k))

/-- The three block embeddings of `σ` into `σ ⊕ (σ ⊕ σ)`. -/
def emb1 : σ ↪ σ ⊕ (σ ⊕ σ) := Function.Embedding.inl
def emb2 : σ ↪ σ ⊕ (σ ⊕ σ) := Function.Embedding.inl.trans Function.Embedding.inr
def emb3 : σ ↪ σ ⊕ (σ ⊕ σ) := Function.Embedding.inr.trans Function.Embedding.inr

/-- `(Γ(U), Γ(V), Γ(W))`. -/
def threePt (Γ : σ → MvPowerSeries σ A) : σ ⊕ (σ ⊕ σ) → MvPowerSeries (σ ⊕ (σ ⊕ σ)) A :=
  Sum.elim (fun k => rename emb1 (Γ k))
    (Sum.elim (fun k => rename emb2 (Γ k)) fun k => rename emb3 (Γ k))

variable [Fintype σ] [DecidableEq σ]

theorem constantCoeff_twoPt {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (k : σ ⊕ σ) : constantCoeff (twoPt Γ k) = 0 := by
  rcases k with k | k <;> simp only [twoPt, Sum.elim_inl, Sum.elim_inr, constantCoeff_rename, hΓ0]

theorem constantCoeff_threePt {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (k : σ ⊕ (σ ⊕ σ)) : constantCoeff (threePt Γ k) = 0 := by
  rcases k with k | k | k <;>
    simp only [threePt, Sum.elim_inl, Sum.elim_inr, constantCoeff_rename, hΓ0]

theorem subst_twoPt_eq {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (r : MvPowerSeries (σ ⊕ σ) A) :
    MvPowerSeries.subst (twoPt Γ) r = MvPowerSeries.subst (blockPt Function.Embedding.inl Γ)
      (MvPowerSeries.subst (blockPt Function.Embedding.inr Γ) r) := by
  have h1 := hasSubst_blockPt (Function.Embedding.inl : σ ↪ σ ⊕ σ) hΓ0
  have h2 := hasSubst_blockPt (Function.Embedding.inr : σ ↪ σ ⊕ σ) hΓ0
  rw [subst_comp_subst_apply h2 h1]
  congr 1
  funext k
  rcases k with k | k
  · rw [blockPt_apply_of_notMem _ Γ fun i hi => Sum.inr_ne_inl hi, subst_X h1]
    exact (blockPt_apply _ Γ k).symm
  · rw [show (Sum.inr k : σ ⊕ σ) = (Function.Embedding.inr : σ ↪ σ ⊕ σ) k from rfl,
      blockPt_apply, subst_blockPt_rename_of_disjoint _ _ (fun i j => Sum.inl_ne_inr) hΓ0]
    rfl

theorem subst_threePt_eq {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (r : MvPowerSeries (σ ⊕ (σ ⊕ σ)) A) :
    MvPowerSeries.subst (threePt Γ) r = MvPowerSeries.subst (blockPt emb1 Γ)
      (MvPowerSeries.subst (blockPt emb2 Γ) (MvPowerSeries.subst (blockPt emb3 Γ) r)) := by
  have h1 := hasSubst_blockPt (emb1 (σ := σ)) hΓ0
  have h2 := hasSubst_blockPt (emb2 (σ := σ)) hΓ0
  have h3 := hasSubst_blockPt (emb3 (σ := σ)) hΓ0
  have h23 : HasSubst fun s => MvPowerSeries.subst (blockPt emb2 Γ) (blockPt emb3 Γ s) :=
    hasSubst_of_constantCoeff_zero fun s => by
      rw [constantCoeff_subst_cc0 h2 (constantCoeff_blockPt _ hΓ0), constantCoeff_blockPt _ hΓ0]
  rw [subst_comp_subst_apply h3 h2, subst_comp_subst_apply h23 h1]
  congr 1
  funext k
  have d12 : ∀ i j : σ, emb1 i ≠ emb2 j := fun i j => Sum.inl_ne_inr
  have d13 : ∀ i j : σ, emb1 i ≠ emb3 j := fun i j => Sum.inl_ne_inr
  have d23 : ∀ i j : σ, emb2 i ≠ emb3 j := fun i j h => Sum.inl_ne_inr (Sum.inr_injective h)
  rcases k with k | k | k
  · rw [blockPt_apply_of_notMem emb3 Γ (k := Sum.inl k) fun i hi => (d13 k i).symm hi, subst_X h2,
      blockPt_apply_of_notMem emb2 Γ (k := Sum.inl k) fun i hi => (d12 k i).symm hi, subst_X h1]
    exact (blockPt_apply emb1 Γ k).symm
  · rw [blockPt_apply_of_notMem emb3 Γ (k := Sum.inr (Sum.inl k)) fun i hi => (d23 k i).symm hi,
      subst_X h2,
      show (Sum.inr (Sum.inl k) : σ ⊕ (σ ⊕ σ)) = emb2 k from rfl, blockPt_apply,
      subst_blockPt_rename_of_disjoint _ _ d12 hΓ0]
    rfl
  · rw [show (Sum.inr (Sum.inr k) : σ ⊕ (σ ⊕ σ)) = emb3 k from rfl, blockPt_apply,
      subst_blockPt_rename_of_disjoint _ _ d23 hΓ0, subst_blockPt_rename_of_disjoint _ _ d13 hΓ0]
    rfl

/-- **The hom identity at arbitrary substituted points**: from `F'(Γ(U),Γ(V)) = Γ(F(U,V))`,
get `F'(Γ(x),Γ(y)) = Γ(F(x,y))`. -/
theorem hom_subst {F : σ → MvPowerSeries (σ ⊕ σ) A} (hF0 : ∀ i, constantCoeff (F i) = 0)
    {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst F (Γ i))
    [Fintype ρ] {x y : σ → MvPowerSeries ρ A} (hx : ∀ k, constantCoeff (x k) = 0)
    (hy : ∀ k, constantCoeff (y k) = 0) (i : σ) :
    MvPowerSeries.subst (Sum.elim (fun k => MvPowerSeries.subst x (Γ k))
      fun k => MvPowerSeries.subst y (Γ k)) (F' i) =
    MvPowerSeries.subst (fun k => MvPowerSeries.subst (Sum.elim x y) (F k)) (Γ i) := by
  have hxy : HasSubst (Sum.elim x y) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k; exacts [hx k, hy k]
  have h1 := congrArg (MvPowerSeries.subst (Sum.elim x y)) (hstar i)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ0)) hxy,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hF0) hxy] at h1
  rw [← h1]
  congr 1
  funext k
  rcases k with k | k
  · change _ = MvPowerSeries.subst (Sum.elim x y) (rename _ (Γ k))
    rw [subst_rename_pt _ hxy]; rfl
  · change _ = MvPowerSeries.subst (Sum.elim x y) (rename _ (Γ k))
    rw [subst_rename_pt _ hxy]; rfl

theorem killCompl_inl_eq_subst (f : MvPowerSeries (σ ⊕ σ) A) :
    killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) f =
      MvPowerSeries.subst (Sum.elim X (0 : σ → MvPowerSeries σ A)) f := by
  have hk := aeval_unique (σ := σ ⊕ σ) (S := MvPowerSeries σ A)
    (ε := killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ)) (continuous_killCompl _)
  have hpt : (fun k => killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ) (X k)) =
      Sum.elim X (0 : σ → MvPowerSeries σ A) := by
    funext k
    rcases k with k | k
    · exact killCompl_X k
    · exact killCompl_X_eq_zero (by simp)
  have hS : HasSubst (Sum.elim X (0 : σ → MvPowerSeries σ A)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X k
      · exact map_zero _
  rw [← aeval_eq_subst hS (hasEval_of_hasSubst hS),
    ← aeval_congr (HasEval.X.map (continuous_killCompl _)) _ hpt, hk]

theorem killCompl_inr_eq_subst (f : MvPowerSeries (σ ⊕ σ) A) :
    killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) f =
      MvPowerSeries.subst (Sum.elim (0 : σ → MvPowerSeries σ A) X) f := by
  have hk := aeval_unique (σ := σ ⊕ σ) (S := MvPowerSeries σ A)
    (ε := killCompl (R := A) (Function.Embedding.inr : σ ↪ σ ⊕ σ)) (continuous_killCompl _)
  have hpt : (fun k => killCompl (R := A) (Function.Embedding.inr : σ ↪ σ ⊕ σ) (X k)) =
      Sum.elim (0 : σ → MvPowerSeries σ A) X := by
    funext k
    rcases k with k | k
    · exact killCompl_X_eq_zero (by simp)
    · exact killCompl_X k
  have hS : HasSubst (Sum.elim (0 : σ → MvPowerSeries σ A) X) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact map_zero _
      · exact constantCoeff_X k
  rw [← aeval_eq_subst hS (hasEval_of_hasSubst hS),
    ← aeval_congr (HasEval.X.map (continuous_killCompl _)) _ hpt, hk]

end Points

section Quotient
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ)

/-- **Pulling back the axioms.** If `F'(Γ(U),Γ(V)) = Γ(F(U,V))` and the substitutions of
`Γ`, `(Γ,Γ)`, `(Γ,Γ,Γ)` are injective, `F'` is an integral formal group law. -/
theorem quotient_F0 {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) (i : σ) :
    constantCoeff (F' i) = 0 := by
  have h := congrArg constantCoeff (hstar i)
  rwa [constantCoeff_subst_cc0 (hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ0))
    (constantCoeff_twoPt hΓ0), constantCoeff_subst_cc0 (hasSubst_of_constantCoeff_zero G.F0) G.F0,
    hΓ0] at h

theorem quotient_unitL {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A))
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) (i : σ) :
    killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (F' i) = X i := by
  have hΓ : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  have hS : HasSubst (Sum.elim X (0 : σ → MvPowerSeries σ A)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X k
      · exact map_zero _
  apply hinj
  rw [killCompl_inl_eq_subst, subst_comp_subst_apply hS hΓ, subst_X hΓ]
  have hpt : (fun s => MvPowerSeries.subst Γ (Sum.elim X (0 : σ → MvPowerSeries σ A) s)) =
      Sum.elim (fun k => MvPowerSeries.subst X (Γ k))
        (fun k => MvPowerSeries.subst (0 : σ → MvPowerSeries σ A) (Γ k)) := by
    funext k
    rcases k with k | k
    · change MvPowerSeries.subst Γ (X k) = MvPowerSeries.subst X (Γ k)
      rw [subst_X hΓ, subst_self, id]
    · change MvPowerSeries.subst Γ 0 = MvPowerSeries.subst 0 (Γ k)
      rw [subst_zero_of_constantCoeff_zero (hΓ0 k), ← coe_substAlgHom hΓ, map_zero]
  rw [hpt, hom_subst G.F0 hΓ0 hstar (x := X) (y := (0 : σ → MvPowerSeries σ A)) (fun k => constantCoeff_X k)
    (fun k => map_zero _)]
  have hX : (fun k => MvPowerSeries.subst (Sum.elim X (0 : σ → MvPowerSeries σ A)) (G.F k)) =
      X := funext fun k => by rw [← killCompl_inl_eq_subst, G.unitL]
  rw [hX, subst_self, id]

theorem quotient_unitR {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A))
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) (i : σ) :
    killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) (F' i) = X i := by
  have hΓ : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  have hS : HasSubst (Sum.elim (0 : σ → MvPowerSeries σ A) X) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact map_zero _
      · exact constantCoeff_X k
  apply hinj
  rw [killCompl_inr_eq_subst, subst_comp_subst_apply hS hΓ, subst_X hΓ]
  have hpt : (fun s => MvPowerSeries.subst Γ (Sum.elim (0 : σ → MvPowerSeries σ A) X s)) =
      Sum.elim (fun k => MvPowerSeries.subst (0 : σ → MvPowerSeries σ A) (Γ k))
        (fun k => MvPowerSeries.subst X (Γ k)) := by
    funext k
    rcases k with k | k
    · change MvPowerSeries.subst Γ 0 = MvPowerSeries.subst 0 (Γ k)
      rw [subst_zero_of_constantCoeff_zero (hΓ0 k), ← coe_substAlgHom hΓ, map_zero]
    · change MvPowerSeries.subst Γ (X k) = MvPowerSeries.subst X (Γ k)
      rw [subst_X hΓ, subst_self, id]
  rw [hpt, hom_subst G.F0 hΓ0 hstar (x := (0 : σ → MvPowerSeries σ A)) (y := X) (fun k => map_zero _)
    (fun k => constantCoeff_X k)]
  have hX : (fun k => MvPowerSeries.subst (Sum.elim (0 : σ → MvPowerSeries σ A) X) (G.F k)) =
      X := funext fun k => by rw [← killCompl_inr_eq_subst, G.unitR]
  rw [hX, subst_self, id]

theorem quotient_comm {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinj2 : Function.Injective
      (MvPowerSeries.subst (twoPt Γ) : MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A))
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) (i : σ) :
    F' i = MvPowerSeries.subst (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) fun j => X (Sum.inl j)) (F' i) := by
  have h2 := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ0)
  have hsw : HasSubst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
      fun j => X (Sum.inl j)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  apply hinj2
  rw [subst_comp_subst_apply hsw h2]
  have hpt : (fun s => MvPowerSeries.subst (twoPt Γ) (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j)) s)) =
      Sum.elim (fun k => MvPowerSeries.subst (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
        (Γ k)) (fun k => MvPowerSeries.subst (fun j => (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) A))
        (Γ k)) := by
    funext k
    rcases k with k | k
    · change MvPowerSeries.subst (twoPt Γ) (X (Sum.inr k)) = _
      rw [subst_X h2]
      exact rename_eq_subst _ _
    · change MvPowerSeries.subst (twoPt Γ) (X (Sum.inl k)) = _
      rw [subst_X h2]
      exact rename_eq_subst _ _
  rw [hpt, hom_subst G.F0 hΓ0 hstar (fun k => constantCoeff_X _) (fun k => constantCoeff_X _),
    hstar]
  congr 1
  funext k
  exact G.comm k

theorem quotient_assoc {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinj3 : Function.Injective (MvPowerSeries.subst (threePt Γ) :
      MvPowerSeries (σ ⊕ (σ ⊕ σ)) A → MvPowerSeries (σ ⊕ (σ ⊕ σ)) A))
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) (i : σ) :
    MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F' j)) (FGLData.blockW A σ)) (F' i) =
    MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F' j))) (F' i) := by
  have hF'0 := G.quotient_F0 hΓ0 hstar
  have h3 := hasSubst_of_constantCoeff_zero (constantCoeff_threePt hΓ0)
  have cX : ∀ k : σ ⊕ (σ ⊕ σ), constantCoeff (X k : MvPowerSeries (σ ⊕ (σ ⊕ σ)) A) = 0 :=
    fun k => constantCoeff_X k
  have hUV : HasSubst (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact cX _
  have hVW : HasSubst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact cX _
  have cUV : ∀ {P : σ → MvPowerSeries (σ ⊕ σ) A}, (∀ k, constantCoeff (P k) = 0) → ∀ k,
      constantCoeff (MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ))
        (P k)) = 0 := fun hP k =>
    constantCoeff_subst_eq_zero hUV (fun k => by rcases k with k | k <;> exact cX _) (hP k)
  have cVW : ∀ {P : σ → MvPowerSeries (σ ⊕ σ) A}, (∀ k, constantCoeff (P k) = 0) → ∀ k,
      constantCoeff (MvPowerSeries.subst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ))
        (P k)) = 0 := fun hP k =>
    constantCoeff_subst_eq_zero hVW (fun k => by rcases k with k | k <;> exact cX _) (hP k)
  have ha₁ : HasSubst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F' j)) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact cUV hF'0 k
      · exact cX _
  have ha₂ : HasSubst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F' j))) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact cX _
      · exact cVW hF'0 k
  have hU : ∀ k, MvPowerSeries.subst (FGLData.blockU A σ) (Γ k) = rename emb1 (Γ k) :=
    fun k => (rename_eq_subst _ _).symm
  have hV : ∀ k, MvPowerSeries.subst (FGLData.blockV A σ) (Γ k) = rename emb2 (Γ k) :=
    fun k => (rename_eq_subst _ _).symm
  have hW : ∀ k, MvPowerSeries.subst (FGLData.blockW A σ) (Γ k) = rename emb3 (Γ k) :=
    fun k => (rename_eq_subst _ _).symm
  apply hinj3
  rw [subst_comp_subst_apply ha₁ h3, subst_comp_subst_apply ha₂ h3]
  have hp1 : (fun s => MvPowerSeries.subst (threePt Γ) (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F' j)) (FGLData.blockW A σ) s)) =
      Sum.elim (fun k => MvPowerSeries.subst (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F m)) (Γ k))
        (fun k => MvPowerSeries.subst (FGLData.blockW A σ) (Γ k)) := by
    funext k
    rcases k with k | k
    · change MvPowerSeries.subst (threePt Γ) (MvPowerSeries.subst _ (F' k)) =
        MvPowerSeries.subst (fun m => MvPowerSeries.subst
          (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F m)) (Γ k)
      rw [subst_comp_subst_apply hUV h3, ← hom_subst G.F0 hΓ0 hstar (x := FGLData.blockU A σ)
        (y := FGLData.blockV A σ) (fun k => cX _) (fun k => cX _)]
      congr 1
      funext m
      rcases m with m | m
      · change MvPowerSeries.subst (threePt Γ) (X _) = _
        rw [subst_X h3]; exact (hU m).symm
      · change MvPowerSeries.subst (threePt Γ) (X _) = _
        rw [subst_X h3]; exact (hV m).symm
    · change MvPowerSeries.subst (threePt Γ) (X _) = _
      rw [subst_X h3]; exact (hW k).symm
  have hp2 : (fun s => MvPowerSeries.subst (threePt Γ) (Sum.elim (FGLData.blockU A σ)
      (fun j => MvPowerSeries.subst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F' j)) s)) =
      Sum.elim (fun k => MvPowerSeries.subst (FGLData.blockU A σ) (Γ k))
        (fun k => MvPowerSeries.subst (fun m => MvPowerSeries.subst
        (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F m)) (Γ k)) := by
    funext k
    rcases k with k | k
    · change MvPowerSeries.subst (threePt Γ) (X _) = _
      rw [subst_X h3]; exact (hU k).symm
    · change MvPowerSeries.subst (threePt Γ) (MvPowerSeries.subst _ (F' k)) =
        MvPowerSeries.subst (fun m => MvPowerSeries.subst
          (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F m)) (Γ k)
      rw [subst_comp_subst_apply hVW h3, ← hom_subst G.F0 hΓ0 hstar (x := FGLData.blockV A σ)
        (y := FGLData.blockW A σ) (fun k => cX _) (fun k => cX _)]
      congr 1
      funext m
      rcases m with m | m
      · change MvPowerSeries.subst (threePt Γ) (X _) = _
        rw [subst_X h3]; exact (hV m).symm
      · change MvPowerSeries.subst (threePt Γ) (X _) = _
        rw [subst_X h3]; exact (hW m).symm
  rw [hp1, hp2, hom_subst G.F0 hΓ0 hstar (x := fun m => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F m)) (y := FGLData.blockW A σ)
      (cUV G.F0) (fun k => cX _),
    hom_subst G.F0 hΓ0 hstar (x := FGLData.blockU A σ) (y := fun m => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F m)) (fun k => cX _) (cVW G.F0)]
  congr 1
  funext m
  exact G.assoc m

/-- **The quotient law** assembled from `F'`. -/
def quotientOf {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinj : Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A))
    (hinj2 : Function.Injective
      (MvPowerSeries.subst (twoPt Γ) : MvPowerSeries (σ ⊕ σ) A → MvPowerSeries (σ ⊕ σ) A))
    (hinj3 : Function.Injective (MvPowerSeries.subst (threePt Γ) :
      MvPowerSeries (σ ⊕ (σ ⊕ σ)) A → MvPowerSeries (σ ⊕ (σ ⊕ σ)) A))
    (F' : σ → MvPowerSeries (σ ⊕ σ) A)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i)) :
    IntFGL A σ where
  F := F'
  F0 := G.quotient_F0 hΓ0 hstar
  unitL := G.quotient_unitL hΓ0 hinj hstar
  unitR := G.quotient_unitR hΓ0 hinj hstar
  assoc := G.quotient_assoc hΓ0 hinj3 hstar
  comm := G.quotient_comm hΓ0 hinj2 hstar

end IntFGL

end Quotient

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

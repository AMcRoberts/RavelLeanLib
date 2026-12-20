/- Ravel Project, various models
**The group of points `G(J)`** (step (b)3, part 3).

* `IntFGL.Pt G J`: the `J`-points, an `AddCommGroup` (inverse from the formal inverse `ι`).
* `IntFGL.ptHom`: `Γ : G(J) →+ G'(J)` for `Γ(F(U,V)) = F'(Γ(U), Γ(V))`.
* `IntFGL.nsmul_val`: `k • s` is `[k] s`.
* `IntFGL.trans_subst_ptHom`: `T_s ∘ subst Γ = subst Γ ∘ T'_{Γ(s)}`.
* `IntFGL.trans_indep`, `IntFGL.nsmulPt_indep`, `IntFGL.norm_indep`: translations do not depend on
  the ideal used to certify membership.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientPoints
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section Group
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ) (J : TopNilIdeal A)

theorem trans_indep {J₁ J₂ : TopNilIdeal A} {t : σ → A} (h₁ : ∀ i, t i ∈ J₁.I)
    (h₂ : ∀ i, t i ∈ J₂.I) : G.trans J₁ h₁ = G.trans J₂ h₂ := rfl

theorem add_indep {J₁ J₂ : TopNilIdeal A} {s t : σ → A} (hs₁ : ∀ i, s i ∈ J₁.I)
    (ht₁ : ∀ i, t i ∈ J₁.I) (hs₂ : ∀ i, s i ∈ J₂.I) (ht₂ : ∀ i, t i ∈ J₂.I) :
    G.add J₁ s t hs₁ ht₁ = G.add J₂ s t hs₂ ht₂ := rfl

theorem nsmulPt_indep {J₁ J₂ : TopNilIdeal A} {h : σ → A} (h₁ : ∀ i, h i ∈ J₁.I)
    (h₂ : ∀ i, h i ∈ J₂.I) (k : ℕ) : (G.nsmulPt J₁ h h₁ k).1 = (G.nsmulPt J₂ h h₂ k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G.add J₁ h (G.nsmulPt J₁ h h₁ k).1 h₁ (G.nsmulPt J₁ h h₁ k).2 =
      G.add J₂ h (G.nsmulPt J₂ h h₂ k).1 h₂ (G.nsmulPt J₂ h h₂ k).2
    rw [G.add_indep h₁ (G.nsmulPt J₁ h h₁ k).2 h₂ (ih ▸ (G.nsmulPt J₂ h h₂ k).2)]
    exact G.add_congr J₂ h₂ _ h₂ _ rfl ih

theorem norm_indep {J₁ J₂ : TopNilIdeal A} {h : σ → A} (h₁ : ∀ i, h i ∈ J₁.I)
    (h₂ : ∀ i, h i ∈ J₂.I) (q : ℕ) (φ : MvPowerSeries σ A) :
    G.norm J₁ h h₁ q φ = G.norm J₂ h h₂ q φ := by
  unfold norm
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [G.trans_indep (G.nsmulPt J₁ h h₁ k).2 ((G.nsmulPt_indep h₁ h₂ k) ▸ (G.nsmulPt J₂ h h₂ k).2)]
  exact congrFun (congrArg DFunLike.coe (G.trans_congr J₂ _ _ (G.nsmulPt_indep h₁ h₂ k))) φ

set_option linter.unusedVariables false in
/-- The `J`-points of `G`. -/
def Pt (G₀ : IntFGL A σ) (J₀ : TopNilIdeal A) : Type _ := {s : σ → A // ∀ i, s i ∈ J₀.I}

/-- The formal inverse, chosen. -/
def inv : σ → MvPowerSeries σ A := G.exists_inv.choose

theorem constantCoeff_inv (i : σ) : constantCoeff (G.inv i) = 0 := G.exists_inv.choose_spec.1 i

theorem add_neg_pt {s : σ → A} (hs : ∀ i, s i ∈ J.I) :
    G.add J s (fun i => aeval (hasEval_pt J hs) (G.inv i)) hs
      (aeval_mem_pt J G.constantCoeff_inv hs) = 0 := by
  funext i
  have hS : HasSubst (Sum.elim (X : σ → MvPowerSeries σ A) G.inv) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X k
      · exact G.constantCoeff_inv k
  have hpt : (fun k => aeval (hasEval_pt J hs) (Sum.elim (X : σ → MvPowerSeries σ A) G.inv k)) =
      Sum.elim s (fun i => aeval (hasEval_pt J hs) (G.inv i)) := by
    funext k
    rcases k with k | k
    · exact aeval_X' _ k
    · rfl
  have e := congrArg (aeval (hasEval_pt J hs)) (G.exists_inv.choose_spec.2 i)
  change aeval _ (MvPowerSeries.subst (Sum.elim X G.inv) (G.F i)) = aeval _ 0 at e
  rw [aeval_subst' hS (hasEval_pt J hs) (hasEval_pt J (elim_mem J hs
    (aeval_mem_pt J G.constantCoeff_inv hs))) hpt, map_zero] at e
  exact e

instance : Zero (G.Pt J) := ⟨⟨0, fun _ => J.I.zero_mem⟩⟩

instance : Add (G.Pt J) := ⟨fun s t => ⟨G.add J s.1 t.1 s.2 t.2, G.add_mem J s.2 t.2⟩⟩

instance : Neg (G.Pt J) :=
  ⟨fun s => ⟨fun i => aeval (hasEval_pt J s.2) (G.inv i), aeval_mem_pt J G.constantCoeff_inv s.2⟩⟩

theorem Pt.ext {s t : G.Pt J} (h : s.1 = t.1) : s = t := Subtype.ext h

instance : AddCommGroup (G.Pt J) where
  add_assoc s t u := Pt.ext G J (G.add_assoc_pt J s.2 t.2 u.2)
  zero_add s := Pt.ext G J (G.zero_add_pt J s.2 fun _ => J.I.zero_mem)
  add_zero s := Pt.ext G J (G.add_zero_pt J s.2 fun _ => J.I.zero_mem)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel s := Pt.ext G J ((G.add_comm' J _ s.2).trans (G.add_neg_pt J s.2))
  add_comm s t := Pt.ext G J (G.add_comm' J s.2 t.2)

theorem add_val (s t : G.Pt J) : (s + t).1 = G.add J s.1 t.1 s.2 t.2 := rfl

theorem zero_val : (0 : G.Pt J).1 = 0 := rfl

theorem nsmul_val (s : G.Pt J) (k : ℕ) : (k • s).1 = (G.nsmulPt J s.1 s.2 k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, add_val, G.add_comm' J (k • s).2 s.2]
    exact G.add_congr J s.2 _ s.2 (G.nsmulPt J s.1 s.2 k).2 rfl ih

/-- **`Γ` on points**, an additive homomorphism. -/
def ptHom {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (G' : IntFGL A σ)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i)) :
    G.Pt J →+ G'.Pt J where
  toFun s := ⟨fun i => aeval (hasEval_pt J s.2) (Γ i), aeval_mem_pt J hΓ0 s.2⟩
  map_zero' := Subtype.ext (funext fun i => by
    change aeval (hasEval_pt J fun _ => J.I.zero_mem) (Γ i) = 0
    rw [aeval_pt_zero J (fun _ => J.I.zero_mem), hΓ0])
  map_add' s t := Subtype.ext (G.add_hom_pt J hΓ0 G' hstar s.2 t.2)

theorem ptHom_val {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (G' : IntFGL A σ)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i))
    (s : G.Pt J) (i : σ) :
    (G.ptHom J hΓ0 G' hstar s).1 i = aeval (hasEval_pt J s.2) (Γ i) := rfl

/-- **Translations intertwine**: `T_s (r(Γ)) = (T'_{Γ(s)} r)(Γ)`. -/
theorem trans_subst_ptHom {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (G' : IntFGL A σ)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i))
    (s : G.Pt J) (r : MvPowerSeries σ A) :
    G.trans J s.2 (MvPowerSeries.subst Γ r) =
      MvPowerSeries.subst Γ (G'.trans J (G.ptHom J hΓ0 G' hstar s).2 r) := by
  have hΓ : HasSubst Γ := hasSubst_of_constantCoeff_zero hΓ0
  have hΓE := hasEval_of_hasSubst hΓ
  rw [← aeval_eq_subst hΓ hΓE, ← aeval_eq_subst hΓ hΓE]
  change aeval _ (aeval hΓE r) = aeval hΓE (aeval _ r)
  rw [aeval_aeval hΓE (G.hasEval_transSeries J s.2)
      (hΓE.map (G.continuous_trans J s.2)),
    aeval_aeval (G'.hasEval_transSeries J (G.ptHom J hΓ0 G' hstar s).2) hΓE
      ((G'.hasEval_transSeries J (G.ptHom J hΓ0 G' hstar s).2).map (continuous_aeval hΓE))]
  refine aeval_congr _ _ (funext fun k => ?_) r
  -- `Γ_k(F(U,s)) = F'_k(Γ(U), Γ(s))`
  have hCs : HasEval fun i => (C (s.1 i) : MvPowerSeries σ A) :=
    hasEval_of_finite fun i => (J.nil _ (s.2 i)).map (by exact continuous_C)
  have hX : HasEval (X : σ → MvPowerSeries σ A) := hasEval_of_hasSubst HasSubst.X
  have hXC : HasEval (Sum.elim (X : σ → MvPowerSeries σ A) fun i => C (s.1 i)) :=
    hasEval_transPt J s.2
  have hCΓ : ∀ m, aeval hCs (Γ m) = C (aeval (hasEval_pt J s.2) (Γ m)) := fun m =>
    aeval_C_comp (hasEval_pt J s.2) hCs (Γ m)
  have h1 : HasEval (Sum.elim (fun m => aeval hX (Γ m)) fun m => aeval hCs (Γ m)) := by
    have : (Sum.elim (fun m => aeval hX (Γ m)) fun m => aeval hCs (Γ m)) =
        fun m => aeval hΓE (transPt (fun i => aeval (hasEval_pt J s.2) (Γ i)) m) := by
      funext m
      rcases m with m | m
      · change aeval hX (Γ m) = aeval hΓE (X m)
        rw [aeval_X_self, aeval_X']
      · change aeval hCs (Γ m) = aeval hΓE (C _)
        rw [hCΓ, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
    rw [this]
    exact (hasEval_transPt J (G.ptHom J hΓ0 G' hstar s).2).map (continuous_aeval hΓE)
  have e := G.hom_aeval hΓ0 hstar hXC hX hCs h1 (G.hasEval_transSeries J s.2) k
  change G.trans J s.2 (Γ k) =
    aeval hΓE (aeval (hasEval_transPt J (G.ptHom J hΓ0 G' hstar s).2) (G'.F k))
  rw [aeval_aeval (hasEval_transPt J (G.ptHom J hΓ0 G' hstar s).2) hΓE
    ((hasEval_transPt J (G.ptHom J hΓ0 G' hstar s).2).map (continuous_aeval hΓE))]
  change aeval (G.hasEval_transSeries J s.2) (Γ k) = _
  refine e.symm.trans (aeval_congr _ _ (funext fun m => ?_) _)
  rcases m with m | m
  · change aeval hX (Γ m) = aeval hΓE (X m)
    rw [aeval_X_self, aeval_X']
  · change aeval hCs (Γ m) = aeval hΓE (C _)
    rw [hCΓ, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
    rfl

end IntFGL

end Group

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

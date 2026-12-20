/- Ravel Project, various models
**Translations by points of an integral formal group law** over a complete linearly topologized
ring `A` (e.g. `𝒪_E` with its `𝔪`-adic topology), with a closed ideal `I` of topologically
nilpotent elements (e.g. `𝔪_E`).

* `hasEval_of_finite`, `aeval_mem_of_constantCoeff_zero`, `aeval_eq_subst`, `aeval_subst`:
  evaluation of power series at `I`-points and its compatibility with substitution.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalGroupAxioms
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

section Evaluation
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

theorem hasEval_of_finite {S : Type*} [CommRing S] [TopologicalSpace S] {ι : Type*} [Finite ι]
    {a : ι → S} (h : ∀ i, IsTopologicallyNilpotent (a i)) : HasEval a :=
  ⟨h, by rw [Filter.cofinite_eq_bot]; exact tendsto_bot⟩

omit [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] in
theorem isTopologicallyNilpotent_of_constantCoeff_zero' {σ : Type*} {f : MvPowerSeries σ A}
    (h : constantCoeff f = 0) : IsTopologicallyNilpotent f :=
  LinearTopology.isTopologicallyNilpotent_of_constantCoeff (by rw [h]; exact IsTopologicallyNilpotent.zero)

/-- **Evaluation at an `I`-point of a series without constant term lands in `I`.** -/
theorem aeval_mem_of_constantCoeff_zero (I : Ideal A) (hIc : IsClosed (I : Set A)) {ι : Type*}
    {b : ι → A} (hb : HasEval b) (hbI : ∀ i, b i ∈ I) {f : MvPowerSeries ι A}
    (hf : constantCoeff f = 0) : aeval hb f ∈ I := by
  classical
  have hs := hasSum_aeval hb f
  have hterm : ∀ d : ι →₀ ℕ, coeff d f • (d.prod fun s e => b s ^ e) ∈ I := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul]; exact I.zero_mem
    · obtain ⟨s, hs⟩ : ∃ s, s ∈ d.support := by
        by_contra h
        simp only [not_exists] at h
        exact hd (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
      rw [smul_eq_mul, Finsupp.prod, ← Finset.mul_prod_erase _ _ hs]
      refine I.mul_mem_left _ (I.mul_mem_right _ (I.pow_mem_of_mem (hbI s) _ ?_))
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  exact hIc.mem_of_tendsto hs (Eventually.of_forall fun s => I.sum_mem fun d _ => hterm d)

variable {σ τ : Type*}

/-- **Substitution is evaluation** in the product topology, for finitely many substituents. -/
theorem aeval_eq_subst [Finite σ] {a : σ → MvPowerSeries τ A} (ha : HasSubst a)
    (ha' : HasEval a) (f : MvPowerSeries σ A) : aeval ha' f = MvPowerSeries.subst a f := by
  ext e
  rw [MvPowerSeries.coeff_subst ha, finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite ha f e)]
  have h1 := (hasSum_aeval ha' f).map (coeff e : MvPowerSeries τ A →ₗ[A] A).toAddMonoidHom
    (by exact (uniformContinuous_coeff A e).continuous)
  have h2 : HasSum (fun d : σ →₀ ℕ => (coeff e : MvPowerSeries τ A →ₗ[A] A).toAddMonoidHom
      (coeff d f • (d.prod fun s k => a s ^ k)))
      (∑ d ∈ (MvPowerSeries.coeff_subst_finite ha f e).toFinset,
        coeff d f • coeff e (d.prod fun s k => a s ^ k)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    by_contra hne
    exact hd ((Set.Finite.mem_toFinset _).mpr (by simpa [coeff_smul] using hne))
  exact h1.unique h2

omit [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] in
theorem hasEval_of_hasSubst [Finite σ] {a : σ → MvPowerSeries τ A} (ha : HasSubst a) :
    HasEval a :=
  hasEval_of_finite fun s =>
    LinearTopology.isTopologicallyNilpotent_of_constantCoeff (ha.const_coeff s).isTopologicallyNilpotent

/-- **Evaluation after substitution.** -/
theorem aeval_subst [Finite σ] {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {a : σ → MvPowerSeries τ A} (ha : HasSubst a)
    {e : τ → S} (he : HasEval e) (hb : HasEval fun s => aeval he (a s))
    (f : MvPowerSeries σ A) : aeval he (MvPowerSeries.subst a f) = aeval hb f := by
  rw [← aeval_eq_subst ha (hasEval_of_hasSubst ha)]
  have h := comp_aeval (hasEval_of_hasSubst ha) (ε := aeval he) (continuous_aeval he)
  exact DFunLike.congr_fun h f

end Evaluation

section Translation
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

theorem aeval_congr {ι S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {a b : ι → S} (ha : HasEval a) (hb : HasEval b) (h : a = b)
    (f : MvPowerSeries ι A) : aeval ha f = aeval hb f := by
  subst h; rfl

theorem aeval_X' {ι S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {a : ι → S} (ha : HasEval a) (k : ι) :
    aeval ha (X k : MvPowerSeries ι A) = a k := by
  rw [coe_aeval, eval₂_X]

/-- **Evaluation at constants**: `f(C b) = C (f(b))`. -/
theorem aeval_C_comp {ι σ : Type*} {b : ι → A} (hb : HasEval b)
    (hCb : HasEval fun k => (C (b k) : MvPowerSeries σ A)) (f : MvPowerSeries ι A) :
    aeval hCb f = C (aeval hb f) := by
  have h := comp_aeval hb (ε := Algebra.ofId A (MvPowerSeries σ A))
    (by exact continuous_C)
  have h2 := DFunLike.congr_fun h f
  rw [AlgHom.comp_apply] at h2
  change C (aeval hb f) = _ at h2
  rw [h2]
  exact aeval_congr _ _ rfl f

/-- Evaluation after substitution, with the composite point named. -/
theorem aeval_subst' {σ τ S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] [Finite σ] {a : σ → MvPowerSeries τ A} (ha : HasSubst a)
    {e : τ → S} (he : HasEval e) {b : σ → S} (hb : HasEval b)
    (h : (fun s => aeval he (a s)) = b) (f : MvPowerSeries σ A) :
    aeval he (MvPowerSeries.subst a f) = aeval hb f := by
  rw [aeval_subst ha he (by rw [h]; exact hb) f]
  exact aeval_congr _ _ h f

theorem continuous_killCompl {σ τ : Type*} (e : σ ↪ τ) :
    Continuous (killCompl (R := A) e) :=
  continuous_pi fun x => (continuous_apply (Finsupp.embDomain e x)).congr fun p =>
    (coeff_killCompl (e := e) p x).symm

/-- **A closed ideal of topologically nilpotent elements** (e.g. `𝔪` in the `𝔪`-adic topology). -/
structure TopNilIdeal (A : Type*) [CommRing A] [TopologicalSpace A] where
  I : Ideal A
  closed : IsClosed (I : Set A)
  nil : ∀ a ∈ I, IsTopologicallyNilpotent a

/-- **Integral commutative formal group law** over `A`. -/
structure IntFGL (A : Type*) [CommRing A] (σ : Type*) where
  F : σ → MvPowerSeries (σ ⊕ σ) A
  F0 : ∀ i, constantCoeff (F i) = 0
  unitL : ∀ i, killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (F i) = X i
  unitR : ∀ i, killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) (F i) = X i
  assoc : ∀ i, MvPowerSeries.subst (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (F j)) (FGLData.blockW A σ)) (F i) =
    MvPowerSeries.subst (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (F j))) (F i)
  comm : ∀ i, F i = MvPowerSeries.subst (Sum.elim
    (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j))) (F i)

namespace IntFGL
variable {σ : Type*} [Fintype σ] (G : IntFGL A σ) (J : TopNilIdeal A)

theorem hasEval_pt {ι : Type*} [Finite ι] {t : ι → A} (ht : ∀ i, t i ∈ J.I) : HasEval t :=
  hasEval_of_finite fun i => J.nil _ (ht i)

theorem elim_mem {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) :
    ∀ k, Sum.elim s t k ∈ J.I
  | Sum.inl i => hs i
  | Sum.inr i => ht i

/-- The group law on `I`-points: `F(s, t)`. -/
def add (s t : σ → A) (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) : σ → A := fun i =>
  aeval (hasEval_pt J (elim_mem J hs ht)) (G.F i)

theorem add_mem {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) (i : σ) :
    G.add J s t hs ht i ∈ J.I :=
  aeval_mem_of_constantCoeff_zero J.I J.closed _ (elim_mem J hs ht) (G.F0 i)

/-- The evaluation point `(U, t)`. -/
def transPt (t : σ → A) : σ ⊕ σ → MvPowerSeries σ A := Sum.elim X fun i => C (t i)

theorem hasEval_transPt {t : σ → A} (ht : ∀ i, t i ∈ J.I) : HasEval (transPt t) :=
  hasEval_of_finite fun k => by
    rcases k with k | k
    · exact isTopologicallyNilpotent_of_constantCoeff_zero' (constantCoeff_X k)
    · exact (J.nil _ (ht k)).map (by exact continuous_C)

/-- `F(U, t)`. -/
def transSeries {t : σ → A} (ht : ∀ i, t i ∈ J.I) (i : σ) : MvPowerSeries σ A :=
  aeval (hasEval_transPt J ht) (G.F i)

theorem constantCoeff_transSeries {t : σ → A} (ht : ∀ i, t i ∈ J.I) (i : σ) :
    constantCoeff (G.transSeries J ht i) ∈ J.I := by
  let cc : MvPowerSeries σ A →ₐ[A] A :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  have hcc : Continuous cc := (uniformContinuous_coeff A 0).continuous.congr fun f => by
    change coeff 0 f = constantCoeff f; exact coeff_zero_eq_constantCoeff_apply f
  have h := DFunLike.congr_fun (comp_aeval (hasEval_transPt J ht) hcc) (G.F i)
  change cc (G.transSeries J ht i) = _ at h
  change cc (G.transSeries J ht i) ∈ J.I
  rw [h]
  refine aeval_mem_of_constantCoeff_zero J.I J.closed _ ?_ (G.F0 i)
  rintro (k | k)
  · change constantCoeff (X k : MvPowerSeries σ A) ∈ J.I
    rw [constantCoeff_X]; exact J.I.zero_mem
  · change constantCoeff (C (t k) : MvPowerSeries σ A) ∈ J.I
    rw [constantCoeff_C]; exact ht k

theorem hasEval_transSeries {t : σ → A} (ht : ∀ i, t i ∈ J.I) :
    HasEval (G.transSeries J ht) :=
  hasEval_of_finite fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (J.nil _ (G.constantCoeff_transSeries J ht i))

/-- **Translation by an `I`-point**: `T_t φ = φ(F(U, t))`. -/
def trans {t : σ → A} (ht : ∀ i, t i ∈ J.I) : MvPowerSeries σ A →ₐ[A] MvPowerSeries σ A :=
  aeval (G.hasEval_transSeries J ht)

theorem continuous_trans {t : σ → A} (ht : ∀ i, t i ∈ J.I) :
    Continuous (G.trans J ht) := continuous_aeval _

theorem trans_X {t : σ → A} (ht : ∀ i, t i ∈ J.I) (i : σ) :
    G.trans J ht (X i) = G.transSeries J ht i := aeval_X' _ i

theorem trans_C {t : σ → A} (ht : ∀ i, t i ∈ J.I) (c : A) :
    G.trans J ht (C c) = C c := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]

theorem trans_congr {t t' : σ → A} (ht : ∀ i, t i ∈ J.I) (ht' : ∀ i, t' i ∈ J.I) (h : t = t') :
    G.trans J ht = G.trans J ht' := by
  subst h; rfl

/-- **Unit**: translation by `0` is the identity. -/
theorem trans_zero (h0 : ∀ i, (0 : σ → A) i ∈ J.I) : G.trans J h0 = AlgHom.id A _ := by
  have hk := aeval_unique (σ := σ ⊕ σ) (S := MvPowerSeries σ A)
    (ε := killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ)) (continuous_killCompl _)
  have hpt : (fun k => killCompl (R := A) (Function.Embedding.inl : σ ↪ σ ⊕ σ) (X k)) =
      transPt (0 : σ → A) := by
    funext k
    rcases k with k | k
    · exact killCompl_X k
    · rw [killCompl_X_eq_zero (by simp)]
      change (0 : MvPowerSeries σ A) = C 0
      rw [map_zero]
  have hser : G.transSeries J h0 = X := by
    funext i
    change aeval (hasEval_transPt J h0) (G.F i) = X i
    rw [← aeval_congr (HasEval.X.map (continuous_killCompl _)) (hasEval_transPt J h0) hpt (G.F i),
      hk, G.unitL]
  have hid := aeval_unique (σ := σ) (S := MvPowerSeries σ A) (ε := AlgHom.id A _) continuous_id
  ext1 φ
  change aeval (G.hasEval_transSeries J h0) φ = φ
  rw [aeval_congr _ _ hser φ]
  exact DFunLike.congr_fun hid φ

/-- **Associativity in evaluated form**: `F(F(U, s), t) = F(U, F(s, t))`. -/
theorem assoc_eval {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I)
    (hst : HasEval (Sum.elim (G.transSeries J hs) fun j => (C (t j) : MvPowerSeries σ A)))
    (i : σ) :
    aeval hst (G.F i) = G.transSeries J (G.add_mem J hs ht) i := by
  let E : σ ⊕ (σ ⊕ σ) → MvPowerSeries σ A := Sum.elim X (Sum.elim (fun j => C (s j))
    fun j => C (t j))
  have hE : HasEval E := hasEval_of_finite fun k => by
    rcases k with k | k | k
    · exact isTopologicallyNilpotent_of_constantCoeff_zero' (constantCoeff_X k)
    · exact (J.nil _ (hs k)).map (by exact continuous_C)
    · exact (J.nil _ (ht k)).map (by exact continuous_C)
  have hUV : HasSubst (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hVW : HasSubst (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hFUV : ∀ j, constantCoeff (MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hUV (fun k => by rcases k with k | k <;> exact constantCoeff_X _)
      (G.F0 j)
  have hFVW : ∀ j, constantCoeff (MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hVW (fun k => by rcases k with k | k <;> exact constantCoeff_X _)
      (G.F0 j)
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
      transPt s := by
    funext k; rcases k with k | k <;> exact aeval_X' hE _
  have hpVW : (fun k => aeval hE (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ) k)) =
      fun k => C (Sum.elim s t k) := by
    funext k; rcases k with k | k <;> exact aeval_X' hE _
  have hCst : HasEval fun k => (C (Sum.elim s t k) : MvPowerSeries σ A) :=
    hasEval_of_finite fun k => (J.nil _ (elim_mem J hs ht k)).map (by exact continuous_C)
  have hp₁ : (fun k => aeval hE (Sum.elim (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockU A σ) (FGLData.blockV A σ)) (G.F j)) (FGLData.blockW A σ) k)) =
      Sum.elim (G.transSeries J hs) fun j => C (t j) := by
    funext k
    rcases k with k | k
    · exact aeval_subst' hUV hE (hasEval_transPt J hs) hpUV (G.F k)
    · exact aeval_X' hE _
  have hp₂ : (fun k => aeval hE (Sum.elim (FGLData.blockU A σ) (fun j => MvPowerSeries.subst
      (Sum.elim (FGLData.blockV A σ) (FGLData.blockW A σ)) (G.F j)) k)) =
      transPt (G.add J s t hs ht) := by
    funext k
    rcases k with k | k
    · exact aeval_X' hE _
    · change aeval hE (MvPowerSeries.subst _ (G.F k)) = C (G.add J s t hs ht k)
      rw [aeval_subst' hVW hE hCst hpVW (G.F k), aeval_C_comp (hasEval_pt J (elim_mem J hs ht))]
      rfl
  have hA := congrArg (aeval hE) (G.assoc i)
  rw [aeval_subst' ha₁ hE hst hp₁, aeval_subst' ha₂ hE (hasEval_transPt J (G.add_mem J hs ht)) hp₂]
    at hA
  exact hA

/-- **Composition of translations**: `T_s ∘ T_t = T_{F(s, t)}`. -/
theorem trans_comp {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) :
    (G.trans J hs).comp (G.trans J ht) = G.trans J (G.add_mem J hs ht) := by
  have hpt : (fun k => G.trans J hs (transPt t k)) =
      Sum.elim (G.transSeries J hs) fun j => (C (t j) : MvPowerSeries σ A) := by
    funext k
    rcases k with k | k
    · exact G.trans_X J hs k
    · exact G.trans_C J hs (t k)
  have hst : HasEval (Sum.elim (G.transSeries J hs) fun j => (C (t j) : MvPowerSeries σ A)) := by
    rw [← hpt]; exact (hasEval_transPt J ht).map (G.continuous_trans J hs)
  have hser : (fun i => G.trans J hs (G.transSeries J ht i)) =
      G.transSeries J (G.add_mem J hs ht) := by
    funext i
    have h := DFunLike.congr_fun (comp_aeval (hasEval_transPt J ht) (G.continuous_trans J hs))
      (G.F i)
    change G.trans J hs (G.transSeries J ht i) = _ at h
    rw [h, aeval_congr _ hst hpt]
    exact G.assoc_eval J hs ht hst i
  have h := comp_aeval (G.hasEval_transSeries J ht) (G.continuous_trans J hs)
  change (G.trans J hs).comp (G.trans J ht) = _ at h
  rw [h]
  ext1 φ
  exact aeval_congr _ _ hser φ

/-- **Commutativity of the point law**: `F(s, t) = F(t, s)`. -/
theorem add_comm' {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) :
    G.add J s t hs ht = G.add J t s ht hs := by
  funext i
  have hsw : HasSubst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A))
      fun j => X (Sum.inl j)) :=
    hasSubst_of_constantCoeff_zero fun k => by rcases k with k | k <;> exact constantCoeff_X _
  have hp : (fun k => aeval (hasEval_pt J (elim_mem J hs ht)) (Sum.elim
      (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j)) k)) =
      Sum.elim t s := by
    funext k; rcases k with k | k <;> exact aeval_X' _ _
  have h1 : aeval (hasEval_pt J (elim_mem J hs ht)) (G.F i) =
      aeval (hasEval_pt J (elim_mem J hs ht)) (MvPowerSeries.subst (Sum.elim
        (fun j => (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) A)) (fun j => X (Sum.inl j))) (G.F i)) :=
    congrArg _ (G.comm i)
  rw [aeval_subst' hsw (hasEval_pt J (elim_mem J hs ht)) (hasEval_pt J (elim_mem J ht hs)) hp
    (G.F i)] at h1
  exact h1

/-- Multiples `[k] h` of an `I`-point. -/
def nsmulPt (h : σ → A) (hh : ∀ i, h i ∈ J.I) : ℕ → {t : σ → A // ∀ i, t i ∈ J.I}
  | 0 => ⟨0, fun _ => J.I.zero_mem⟩
  | k + 1 => ⟨G.add J h (nsmulPt h hh k).1 hh (nsmulPt h hh k).2,
      G.add_mem J hh (nsmulPt h hh k).2⟩

/-- **Iterated translation**: `T_h ∘ T_{[k]h} = T_{[k+1]h}`. -/
theorem trans_nsmulPt_succ (h : σ → A) (hh : ∀ i, h i ∈ J.I) (k : ℕ) :
    (G.trans J hh).comp (G.trans J (G.nsmulPt J h hh k).2) =
      G.trans J (G.nsmulPt J h hh (k + 1)).2 :=
  G.trans_comp J hh _

/-- **Translation by a point of order `q + 1` is an automorphism** of `A⟦U⟧`, with inverse
`T_{[q] h}`. -/
def transEquiv (h : σ → A) (hh : ∀ i, h i ∈ J.I) (q : ℕ)
    (hord : (G.nsmulPt J h hh (q + 1)).1 = 0) : MvPowerSeries σ A ≃ₐ[A] MvPowerSeries σ A :=
  AlgEquiv.ofAlgHom (G.trans J hh) (G.trans J (G.nsmulPt J h hh q).2)
    (by
      rw [trans_nsmulPt_succ, G.trans_congr J _ (fun _ => J.I.zero_mem) hord]
      exact G.trans_zero J _)
    (by
      rw [G.trans_comp J, G.trans_congr J _ (G.nsmulPt J h hh (q + 1)).2 (G.add_comm' J _ hh),
        G.trans_congr J _ (fun _ => J.I.zero_mem) hord]
      exact G.trans_zero J _)

theorem transEquiv_apply (h : σ → A) (hh : ∀ i, h i ∈ J.I) (q : ℕ)
    (hord : (G.nsmulPt J h hh (q + 1)).1 = 0) (φ : MvPowerSeries σ A) :
    G.transEquiv J h hh q hord φ = G.trans J hh φ := rfl

end IntFGL

end Translation

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

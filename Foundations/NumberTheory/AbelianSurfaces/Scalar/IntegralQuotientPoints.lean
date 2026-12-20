/- Ravel Project, various models
**Points: the complete-DVR hypotheses, the point homomorphism, the formal inverse**
(step (b)3, part 3 helpers).

* `cSep_cPrec_of_dvr` (helper B): in an `𝔪`-adically complete DVR every non-zero `c ∈ 𝔪` is
  `c`-adically separated and complete (since `(c) = 𝔪^k`).
* `IntFGL.hom_aeval`, `IntFGL.add_hom_pt`: `Γ(F(x,y)) = F'(Γ(x),Γ(y))` at evaluation points; on
  points `Γ(s + t) = Γ(s) + Γ(t)`.
* `IntFGL.F_sub_mem_ord2`: `F(U,V) ≡ U + V` modulo degree `2`.
* `IntFGL.exists_inv`, `IntFGL.add_neg_pt`: the formal inverse `ι` with `F(U, ι(U)) = 0`
  (from the inverse function theorem `bijective_of_X_sub_mem_ord`), and `s + ι(s) = 0` on points.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientKernel
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **Helper B**: `𝔪`-adically complete DVR ⇒ `c`-adically separated and complete. -/
theorem cSep_cPrec_of_dvr {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {c : A} (hc : c ≠ 0)
    (hcm : c ∈ IsLocalRing.maximalIdeal A) : CSep c A ∧ CPrec c A := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      rw [pow_zero, mul_one] at hcu
      exact (IsLocalRing.mem_maximalIdeal _).mp hcm (hcu ▸ u.isUnit)
    · exact hk
  have hm : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have htop : ∀ n : ℕ, ((IsLocalRing.maximalIdeal A ^ n • ⊤ : Submodule A A) : Set A) =
      (IsLocalRing.maximalIdeal A ^ n : Ideal A) := fun n => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have h1 : ∀ n (x : A), (∃ y, x = c ^ n • y) → x ∈ IsLocalRing.maximalIdeal A ^ n := by
    rintro n x ⟨y, rfl⟩
    rw [smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hcm n)
  have h2 : ∀ n (x : A), x ∈ IsLocalRing.maximalIdeal A ^ (k * n) → ∃ y, x = c ^ n • y := by
    intro n x hx
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z * (↑u⁻¹ : A) ^ n, ?_⟩
    rw [smul_eq_mul, hcu, show ((↑u : A) * ϖ ^ k) ^ n * (z * (↑u⁻¹ : A) ^ n) =
      z * ϖ ^ (k * n) * ((↑u : A) * ↑u⁻¹) ^ n by ring, Units.mul_inv, one_pow, mul_one]
  constructor
  · intro x hx
    refine IsHausdorff.haus (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal A) A) x
      fun n => ?_
    rw [SModEq.sub_mem, sub_zero, ← SetLike.mem_coe, htop]
    exact h1 n x (hx n)
  · intro f hf
    have hcau : ∀ m n, m ≤ n → ∃ y, f n - f m = c ^ m • y := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact ⟨0, by simp⟩
      | succ n hmn ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, hz⟩ := hf n
        have e : c ^ n = c ^ m * c ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
        refine ⟨y + c ^ (n - m) * z, ?_⟩
        rw [show f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) by ring, hz, hy, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, e]
        ring
    obtain ⟨L, hL⟩ := IsPrecomplete.prec
      (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal A) A) (f := f) fun {m n} hmn => by
        rw [SModEq.sub_mem, ← SetLike.mem_coe, htop]
        obtain ⟨y, hy⟩ := hcau m n hmn
        exact h1 m _ ⟨-y, by rw [smul_neg, ← hy]; ring⟩
    refine ⟨L, fun n => ?_⟩
    have hLn := hL (k * n)
    rw [SModEq.sub_mem, ← SetLike.mem_coe, htop] at hLn
    obtain ⟨y1, hy1⟩ := hcau n (k * n) (by nlinarith)
    obtain ⟨y2, hy2⟩ := h2 n _ hLn
    exact ⟨-y1 + y2, by rw [smul_add, smul_neg, ← hy1, ← hy2]; ring⟩

section Points
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ) (J : TopNilIdeal A)

/-- **The hom identity at evaluation points**: `F'(Γ(x), Γ(y)) = Γ(F(x, y))`. -/
theorem hom_aeval {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {F' : σ → MvPowerSeries (σ ⊕ σ) A}
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (F' i) = MvPowerSeries.subst G.F (Γ i))
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra A S]
    [ContinuousSMul A S] {x y : σ → S} (hxy : HasEval (Sum.elim x y)) (hx : HasEval x)
    (hy : HasEval y)
    (h1 : HasEval (Sum.elim (fun k => aeval hx (Γ k)) fun k => aeval hy (Γ k)))
    (h2 : HasEval fun k => aeval hxy (G.F k)) (i : σ) :
    aeval h1 (F' i) = aeval h2 (Γ i) := by
  have e := congrArg (aeval hxy) (hstar i)
  have hpt : (fun k => aeval hxy (twoPt Γ k)) =
      Sum.elim (fun k => aeval hx (Γ k)) fun k => aeval hy (Γ k) := by
    funext k
    rcases k with k | k
    · exact aeval_rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) hxy hx (Γ k)
    · exact aeval_rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) hxy hy (Γ k)
  rwa [aeval_subst' (hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ0)) hxy h1 hpt,
    aeval_subst' (hasSubst_of_constantCoeff_zero G.F0) hxy h2 rfl] at e

theorem aeval_mem_pt {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {s : σ → A} (hs : ∀ i, s i ∈ J.I) (i : σ) : aeval (hasEval_pt J hs) (Γ i) ∈ J.I :=
  aeval_mem_of_constantCoeff_zero J.I J.closed _ hs (hΓ0 i)

/-- **`Γ` is a homomorphism on points**: `Γ(s + t) = Γ(s) + Γ(t)`. -/
theorem add_hom_pt {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (G' : IntFGL A σ)
    (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i))
    {s t : σ → A} (hs : ∀ i, s i ∈ J.I) (ht : ∀ i, t i ∈ J.I) :
    (fun i => aeval (hasEval_pt J (G.add_mem J hs ht)) (Γ i)) =
      G'.add J (fun i => aeval (hasEval_pt J hs) (Γ i)) (fun i => aeval (hasEval_pt J ht) (Γ i))
        (aeval_mem_pt J hΓ0 hs) (aeval_mem_pt J hΓ0 ht) := by
  funext i
  exact (G.hom_aeval hΓ0 hstar (hasEval_pt J (elim_mem J hs ht)) (hasEval_pt J hs)
    (hasEval_pt J ht) (hasEval_pt J (elim_mem J (aeval_mem_pt J hΓ0 hs) (aeval_mem_pt J hΓ0 ht)))
    (hasEval_pt J (G.add_mem J hs ht)) i).symm

/-- `F(U, V) ≡ U + V` modulo degree `2`. -/
theorem F_sub_mem_ord2 (i : σ) :
    G.F i - X (Sum.inl i) - X (Sum.inr i) ∈ ordIdeal (σ := σ ⊕ σ) (A := A) 2 := by
  classical
  set g := G.F i - X (Sum.inl i) - X (Sum.inr i) with hg
  have hl : killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) g = 0 := by
    rw [hg, map_sub, map_sub, G.unitL,
      show killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) A)
        = X i from killCompl_X (e := Function.Embedding.inl) i,
      killCompl_X_eq_zero (by simp), sub_self, sub_zero]
  have hr : killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) g = 0 := by
    rw [hg, map_sub, map_sub, G.unitR,
      show killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ) A)
        = X i from killCompl_X (e := Function.Embedding.inr) i,
      killCompl_X_eq_zero (by simp), sub_sub_cancel_left, neg_zero]
  intro d hd
  have hsplit : (∀ b, d (Sum.inr b) = 0) ∨ (∀ a, d (Sum.inl a) = 0) := by
    by_contra hcon
    simp only [not_or, not_forall] at hcon
    obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hcon
    have hsub : ({Sum.inl a, Sum.inr b} : Finset (σ ⊕ σ)) ⊆ d.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by assumption)
    have h2 := Finset.sum_le_sum_of_subset (f := fun x => d x) hsub
    rw [Finset.sum_pair Sum.inl_ne_inr] at h2
    have : Finsupp.degree d = ∑ x ∈ d.support, d x := rfl
    omega
  rcases hsplit with hin | hin
  · let d' : σ →₀ ℕ := Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn
    have hdd : Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) d' = d := by
      ext x
      rcases x with a | b
      · change Finsupp.embDomain _ d' ((Function.Embedding.inl : σ ↪ σ ⊕ σ) a) = _
        rw [Finsupp.embDomain_apply_self]
        rfl
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
        exact (hin b).symm
    rw [← hdd, ← coeff_killCompl, hl, map_zero]
  · let d' : σ →₀ ℕ := Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn
    have hdd : Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) d' = d := by
      ext x
      rcases x with a | b
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
        exact (hin a).symm
      · change Finsupp.embDomain _ d' ((Function.Embedding.inr : σ ↪ σ ⊕ σ) b) = _
        rw [Finsupp.embDomain_apply_self]
        rfl
    rw [← hdd, ← coeff_killCompl, hr, map_zero]

/-- **The formal inverse**: series `ι` without constant term with `F(U, ι(U)) = 0`. -/
theorem exists_inv : ∃ ι : σ → MvPowerSeries σ A, (∀ i, constantCoeff (ι i) = 0) ∧
    ∀ i, MvPowerSeries.subst (Sum.elim (X : σ → MvPowerSeries σ A) ι) (G.F i) = 0 := by
  let φ : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A :=
    Sum.elim (fun i => X (Sum.inl i)) fun i => G.F i - X (Sum.inl i)
  have hφ0 : ∀ k, constantCoeff (φ k) = 0 := fun k => by
    rcases k with k | k
    · exact constantCoeff_X _
    · simp only [φ, Sum.elim_inr, map_sub, G.F0, constantCoeff_X, sub_zero]
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero hφ0
  let S : MvPowerSeries (σ ⊕ σ) A →ₐ[A] MvPowerSeries (σ ⊕ σ) A := substAlgHom hφ
  have hSapp : ∀ f, S f = MvPowerSeries.subst φ f := fun f => by
    simp only [S, coe_substAlgHom]
  have hS : Function.Bijective S := by
    refine bijective_of_X_sub_mem_ord S (fun k => ?_) (fun f => ?_)
    · rw [hSapp, subst_X hφ]
      rcases k with k | k
      · rw [show φ (Sum.inl k) = X (Sum.inl k) from rfl, sub_self]; exact Submodule.zero_mem _
      · rw [show φ (Sum.inr k) = G.F k - X (Sum.inl k) from rfl]
        exact G.F_sub_mem_ord2 k
    · rw [hSapp, constantCoeff_subst_cc0 hφ hφ0]
  let θ : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) A := fun k => (Equiv.ofBijective S hS).symm (X k)
  have hSθ : ∀ k, S (θ k) = X k := fun k => (Equiv.ofBijective S hS).apply_symm_apply (X k)
  have hθ0 : ∀ k, constantCoeff (θ k) = 0 := fun k => by
    have e := congrArg constantCoeff (hSθ k)
    rwa [hSapp, constantCoeff_subst_cc0 hφ hφ0, constantCoeff_X] at e
  have hθ : HasSubst θ := hasSubst_of_constantCoeff_zero hθ0
  have hST : ∀ f, S (MvPowerSeries.subst θ f) = f := fun f => by
    rw [hSapp, subst_comp_subst_apply hθ hφ]
    have : (fun k => MvPowerSeries.subst φ (θ k)) = X := funext fun k => by rw [← hSapp, hSθ]
    rw [this, subst_self, id]
  have hTS : ∀ f, MvPowerSeries.subst θ (S f) = f := fun f => hS.1 (hST (S f))
  have hθl : ∀ i, θ (Sum.inl i) = X (Sum.inl i) := fun i => by
    have e := hTS (X (Sum.inl i))
    rwa [hSapp, subst_X hφ, show φ (Sum.inl i) = X (Sum.inl i) from rfl, subst_X hθ] at e
  have hθF : ∀ i, MvPowerSeries.subst θ (G.F i) = X (Sum.inl i) + X (Sum.inr i) := fun i => by
    have e := hTS (X (Sum.inr i))
    rw [hSapp, subst_X hφ, show φ (Sum.inr i) = G.F i - X (Sum.inl i) from rfl,
      ← coe_substAlgHom hθ, map_sub, coe_substAlgHom, subst_X hθ, hθl] at e
    rw [← e]; ring
  let NX : σ ⊕ σ → MvPowerSeries σ A := Sum.elim X fun i => -X i
  have hNX0 : ∀ k, constantCoeff (NX k) = 0 := fun k => by
    rcases k with k | k
    · exact constantCoeff_X k
    · simp only [NX, Sum.elim_inr, map_neg, constantCoeff_X, neg_zero]
  have hNX : HasSubst NX := hasSubst_of_constantCoeff_zero hNX0
  refine ⟨fun i => MvPowerSeries.subst NX (θ (Sum.inr i)), fun i => ?_, fun i => ?_⟩
  · rw [constantCoeff_subst_cc0 hNX hNX0, hθ0]
  · have hpt : Sum.elim X (fun i => MvPowerSeries.subst NX (θ (Sum.inr i))) =
        fun k => MvPowerSeries.subst NX (θ k) := by
      funext k
      rcases k with k | k
      · change X k = MvPowerSeries.subst NX (θ (Sum.inl k))
        rw [hθl, subst_X hNX]; rfl
      · rfl
    rw [hpt, ← subst_comp_subst_apply hθ hNX, hθF, ← coe_substAlgHom hNX, map_add,
      coe_substAlgHom, subst_X hNX, subst_X hNX]
    change X i + -X i = 0
    ring

end IntFGL

end Points

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

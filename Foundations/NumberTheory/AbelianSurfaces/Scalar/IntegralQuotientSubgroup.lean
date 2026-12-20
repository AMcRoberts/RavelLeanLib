/- Ravel Project, various models
**Quotients by finite `p`-subgroups** (step (b)3, part 3).

* `tower_bijective`: decompositions compose along `Fin N₁ × Fin N₂ ≃ Fin N`.
* `twoPt_subst`, `IntFGL.hstar_comp`, `IntFGL.ptHom_comp`: homomorphisms of formal group laws
  compose.
* `IntFGL.quotient_subgroup`: for every finite subgroup `H ⊆ G(J)` of order `p^n` there are
  `Γ_H` and an integral formal group law `G / H` with
  `Γ_H : G → G / H` a homomorphism, `ker Γ_H = H` on points, `subst Γ_H` injective,
  `A⟦U⟧^H = A⟦Γ_H⟧`, and `A⟦U⟧` free over `A⟦Γ_H⟧` of rank `|H| = p^n`.
  Induction on `n`: an element `h ∈ H` of order `p` (Cauchy), `G → G/⟨h⟩` from
  `exists_quotientFGL`, kernel `⟨h⟩` from `kernel_cyclic`, then `Γ(H) ⊆ (G/⟨h⟩)(J)` of order `p^(n-1)`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientJacobian
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **Towers of decompositions are decompositions.** -/
theorem tower_bijective {R : Type*} {N₁ N₂ N : ℕ} (e : Fin N₁ × Fin N₂ ≃ Fin N)
    {Θ : (Fin N₁ → R) → R} (hΘ : Function.Bijective Θ) {D : (Fin N₂ → R) → R}
    (hD : Function.Bijective D) :
    Function.Bijective (fun r : Fin N → R => Θ fun k => D fun m => r (e (k, m))) := by
  refine hΘ.comp ⟨fun r r' hrr => ?_, fun g => ?_⟩
  · funext j
    have h1 := hD.1 (congrFun hrr (e.symm j).1)
    have h2 := congrFun h1 (e.symm j).2
    simpa using h2
  · refine ⟨fun j => (Function.surjInv hD.2 (g (e.symm j).1)) (e.symm j).2, ?_⟩
    funext k
    simp only [Equiv.symm_apply_apply]
    exact Function.surjInv_eq hD.2 (g k)

section Subgroup
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem twoPt_subst {Γ₁ : σ → MvPowerSeries σ A} (hΓ₁0 : ∀ i, constantCoeff (Γ₁ i) = 0)
    (Γ₂ : σ → MvPowerSeries σ A) (k : σ ⊕ σ) :
    twoPt (fun i => MvPowerSeries.subst Γ₁ (Γ₂ i)) k =
      MvPowerSeries.subst (twoPt Γ₁) (twoPt Γ₂ k) := by
  have hΓ₁ := hasSubst_of_constantCoeff_zero hΓ₁0
  have h2 := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ₁0)
  rcases k with k | k
  · change rename _ (MvPowerSeries.subst Γ₁ (Γ₂ k)) = MvPowerSeries.subst (twoPt Γ₁) (rename _ (Γ₂ k))
    rw [subst_rename_pt _ h2, rename_eq_subst, subst_comp_subst_apply hΓ₁ (HasSubst.X_comp _)]
    congr 1
    funext m
    exact (rename_eq_subst _ _).symm
  · change rename _ (MvPowerSeries.subst Γ₁ (Γ₂ k)) = MvPowerSeries.subst (twoPt Γ₁) (rename _ (Γ₂ k))
    rw [subst_rename_pt _ h2, rename_eq_subst, subst_comp_subst_apply hΓ₁ (HasSubst.X_comp _)]
    congr 1
    funext m
    exact (rename_eq_subst _ _).symm

namespace IntFGL

theorem hstar_comp {G G₁ G₂ : IntFGL A σ} {Γ₁ Γ₂ : σ → MvPowerSeries σ A}
    (hΓ₁0 : ∀ i, constantCoeff (Γ₁ i) = 0) (hΓ₂0 : ∀ i, constantCoeff (Γ₂ i) = 0)
    (h₁ : ∀ i, MvPowerSeries.subst (twoPt Γ₁) (G₁.F i) = MvPowerSeries.subst G.F (Γ₁ i))
    (h₂ : ∀ i, MvPowerSeries.subst (twoPt Γ₂) (G₂.F i) = MvPowerSeries.subst G₁.F (Γ₂ i))
    (i : σ) : MvPowerSeries.subst (twoPt fun i => MvPowerSeries.subst Γ₁ (Γ₂ i)) (G₂.F i) =
      MvPowerSeries.subst G.F (MvPowerSeries.subst Γ₁ (Γ₂ i)) := by
  have hT1 := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ₁0)
  have hT2 := hasSubst_of_constantCoeff_zero (constantCoeff_twoPt hΓ₂0)
  have hΓ₁ := hasSubst_of_constantCoeff_zero hΓ₁0
  have hF₁ := hasSubst_of_constantCoeff_zero G₁.F0
  have hF := hasSubst_of_constantCoeff_zero G.F0
  rw [show (twoPt fun i => MvPowerSeries.subst Γ₁ (Γ₂ i)) =
      fun k => MvPowerSeries.subst (twoPt Γ₁) (twoPt Γ₂ k) from funext (twoPt_subst hΓ₁0 Γ₂),
    ← subst_comp_subst_apply hT2 hT1, h₂, subst_comp_subst_apply hF₁ hT1,
    subst_comp_subst_apply hΓ₁ hF]
  congr 1
  funext k
  exact h₁ k

variable (J : TopNilIdeal A)

theorem ptHom_comp {G G₁ G₂ : IntFGL A σ} {Γ₁ Γ₂ : σ → MvPowerSeries σ A}
    (hΓ₁0 : ∀ i, constantCoeff (Γ₁ i) = 0) (hΓ₂0 : ∀ i, constantCoeff (Γ₂ i) = 0)
    (h₁ : ∀ i, MvPowerSeries.subst (twoPt Γ₁) (G₁.F i) = MvPowerSeries.subst G.F (Γ₁ i))
    (h₂ : ∀ i, MvPowerSeries.subst (twoPt Γ₂) (G₂.F i) = MvPowerSeries.subst G₁.F (Γ₂ i))
    (h0 : ∀ i, constantCoeff (MvPowerSeries.subst Γ₁ (Γ₂ i)) = 0) :
    G.ptHom J h0 G₂ (hstar_comp hΓ₁0 hΓ₂0 h₁ h₂) =
      (G₁.ptHom J hΓ₂0 G₂ h₂).comp (G.ptHom J hΓ₁0 G₁ h₁) := by
  refine AddMonoidHom.ext fun s => Pt.ext G₂ J (funext fun i => ?_)
  change aeval (hasEval_pt J s.2) (MvPowerSeries.subst Γ₁ (Γ₂ i)) =
    aeval (hasEval_pt J (aeval_mem_pt J hΓ₁0 s.2)) (Γ₂ i)
  exact aeval_subst' (hasSubst_of_constantCoeff_zero hΓ₁0) (hasEval_pt J s.2)
    (hasEval_pt J (aeval_mem_pt J hΓ₁0 s.2)) rfl (Γ₂ i)

/-- **Quotients by finite `p`-subgroups of points.** -/
theorem quotient_subgroup [IsDomain A] [ValuationRing A] [CharZero A]
    (hJc : ∀ c ∈ J.I, c ≠ 0 → ∃ J' : TopNilIdeal A, J'.I = Ideal.span {c})
    (hsep : ∀ c ∈ J.I, c ≠ 0 → CSep c A ∧ CPrec c A) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (G : IntFGL A σ) (H : AddSubgroup (G.Pt J)), Nat.card H = p ^ n →
      ∃ (Γ : σ → MvPowerSeries σ A) (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (G' : IntFGL A σ)
        (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i)),
        (G.ptHom J hΓ0 G' hstar).ker = H ∧
        Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A) ∧
        (∀ f : MvPowerSeries σ A, (∀ s ∈ H, G.trans J s.2 f = f) ↔
          ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r) ∧
        Function.Injective (jacMap Γ) ∧
        ∃ b : Fin (p ^ n) → MvPowerSeries σ A, Function.Bijective
          (fun r : Fin (p ^ n) → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst Γ (r k) * b k) := by
  induction n with
  | zero =>
    intro G H hH
    have hbot : H = ⊥ := AddSubgroup.eq_bot_of_card_eq H (by rw [hH, pow_zero])
    have hX0 : ∀ i, constantCoeff (X i : MvPowerSeries σ A) = 0 := constantCoeff_X
    have hXX : twoPt (X : σ → MvPowerSeries σ A) = X :=
      funext fun k => by rcases k with k | k <;> exact rename_X _ k
    have hstar : ∀ i, MvPowerSeries.subst (twoPt (X : σ → MvPowerSeries σ A)) (G.F i) =
        MvPowerSeries.subst G.F (X i) := fun i => by
      rw [hXX, subst_self, id]
      exact (subst_X (R := A) (hasSubst_of_constantCoeff_zero G.F0) i).symm
    refine ⟨X, hX0, G, hstar, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbot]
      ext s
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
      have : G.ptHom J hX0 G hstar s = s := Pt.ext G J (funext fun i => aeval_X' _ i)
      rw [this]
    · intro r r' hrr
      simpa only [subst_self, id] using hrr
    · intro f
      rw [hbot]
      refine ⟨fun _ => ⟨f, by rw [subst_self, id]⟩, fun _ s hs => ?_⟩
      rw [AddSubgroup.mem_bot] at hs
      subst hs
      exact DFunLike.congr_fun (G.trans_zero J (0 : G.Pt J).2) f
    · have hX : ∀ v, jacMap (X : σ → MvPowerSeries σ A) v = v := fun v => by
        funext i
        simp [jacMap_apply, linPart_X, Pi.single_apply]
      intro v w hvw
      rwa [hX, hX] at hvw
    · refine ⟨fun _ => 1, ?_⟩
      show Function.Bijective (fun r : Fin 1 → MvPowerSeries σ A =>
        ∑ k, MvPowerSeries.subst X (r k) * 1)
      simp only [Fin.sum_univ_one, mul_one, subst_self, id]
      exact (Equiv.funUnique (Fin 1) (MvPowerSeries σ A)).bijective
  | succ n ih =>
    intro G H hH
    have : Fact p.Prime := ⟨hp⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hp.ne_zero)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := H) p
      (by rw [hH, pow_succ]; exact dvd_mul_left p _)
    set h : G.Pt J := (x : G.Pt J) with hdef
    have hxH : h ∈ H := x.2
    have hordh : addOrderOf h = p := by rw [← hx]; exact AddSubgroup.addOrderOf_coe x
    set q := p - 1 with hq
    have hpq : p = q + 1 := (Nat.succ_pred_eq_of_pos hp.pos).symm
    have hh0 : h.1 ≠ 0 := by
      intro h0
      have : h = 0 := Pt.ext G J h0
      rw [this, addOrderOf_zero] at hordh
      exact hp.one_lt.ne' hordh.symm
    obtain ⟨a, ha0, hadvd⟩ := exists_dvd_all h.1 hh0
    obtain ⟨J', hJ'⟩ := hJc (h.1 a) (h.2 a) ha0
    have hh' : ∀ i, h.1 i ∈ J'.I := fun i => by
      rw [hJ']; exact Ideal.mem_span_singleton.mpr (hadvd i)
    have hordJ : (G.nsmulPt J h.1 h.2 (q + 1)).1 = 0 := by
      rw [← G.nsmul_val J h (q + 1), ← hpq, ← hordh, addOrderOf_nsmul_eq_zero]; rfl
    have hord : (G.nsmulPt J' h.1 hh' (q + 1)).1 = 0 := by
      rw [← G.nsmulPt_indep h.2 hh']; exact hordJ
    obtain ⟨hAsep, hAprec⟩ := hsep (h.1 a) (h.2 a) ha0
    have hp' : (q + 1).Prime := hpq ▸ hp
    obtain ⟨Γ₁, hΓ₁0, G₁, t, hstar₁, hinv₁, hΘ₁, hinj₁, hinvar₁, hΓn₁, hta, -, hΓj₁⟩ :=
      G.exists_quotientFGL J' hh' hJ' ha0 hAsep hAprec hp' hord rfl
    have hinvJ : ∀ i, G.trans J h.2 (Γ₁ i) = Γ₁ i := hinv₁
    have hΓnJ : Γ₁ a = G.norm J h.1 h.2 q (X a) := by rw [hΓn₁, G.norm_indep hh' h.2]
    set φ := G.ptHom J hΓ₁0 G₁ hstar₁ with hφ
    have hker : ∀ s : G.Pt J, φ s = 0 ↔ ∃ m, m ≤ q ∧ s = m • h := by
      intro s
      have e := G.kernel_cyclic J h.2 (h.2 a) ha0 hordJ hΓ₁0 hinvJ hΓnJ hΓj₁ s.2
      constructor
      · intro hs
        obtain ⟨m, hm, hms⟩ := e.mp fun i => congrArg (fun z : G₁.Pt J => z.1 i) hs
        exact ⟨m, hm, Pt.ext G J (hms.trans (G.nsmul_val J h m).symm)⟩
      · rintro ⟨m, hm, rfl⟩
        exact Pt.ext G₁ J (funext (e.mpr ⟨m, hm, G.nsmul_val J h m⟩))
    have hkerφ : φ.ker = AddSubgroup.zmultiples h := by
      apply le_antisymm
      · intro s hs
        obtain ⟨m, -, rfl⟩ := (hker s).mp hs
        exact ⟨m, natCast_zsmul h m⟩
      · rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
        exact (hker h).mpr ⟨1, by have := hp.two_le; omega, (one_nsmul h).symm⟩
    have hkerH : φ.ker ≤ H := by rw [hkerφ, AddSubgroup.zmultiples_le]; exact hxH
    have hcard₁ : Nat.card (H.map φ) = p ^ n := by
      have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (φ.ker.addSubgroupOf H)
      have e2 : Nat.card (H ⧸ φ.ker.addSubgroupOf H) = Nat.card (H.map φ) := by
        rw [← AddMonoidHom.ker_domRestrict]
        have := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (φ.domRestrict H)).toEquiv
        rwa [AddMonoidHom.domRestrict_range] at this
      have e3 : Nat.card (φ.ker.addSubgroupOf H) = p := by
        rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hkerH).toEquiv, hkerφ,
          Nat.card_zmultiples, hordh]
      rw [hH, e2, e3, pow_succ] at e1
      exact Nat.eq_of_mul_eq_mul_right hp.pos e1.symm
    obtain ⟨Γ₂, hΓ₂0, G₂, hstar₂, hker₂, hinj₂, hinvar₂, hjac₂, b₂, hb₂⟩ := ih G₁ (H.map φ) hcard₁
    have hjac₁ := G.jacMap_injective_cyclic J' hJ' hh' ha0 hp' hord rfl hΓn₁ hta hΓj₁
    have hΓ₁ := hasSubst_of_constantCoeff_zero hΓ₁0
    have hΓ₂ := hasSubst_of_constantCoeff_zero hΓ₂0
    have h0 : ∀ i, constantCoeff (MvPowerSeries.subst Γ₁ (Γ₂ i)) = 0 := fun i => by
      rw [constantCoeff_subst_cc0 hΓ₁ hΓ₁0, hΓ₂0]
    refine ⟨fun i => MvPowerSeries.subst Γ₁ (Γ₂ i), h0, G₂, hstar_comp hΓ₁0 hΓ₂0 hstar₁ hstar₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [ptHom_comp J hΓ₁0 hΓ₂0 hstar₁ hstar₂ h0, ← AddMonoidHom.comap_ker, hker₂,
        AddSubgroup.comap_map_eq, sup_of_le_left hkerH]
    · intro r r' hrr
      apply hinj₂
      apply hinj₁
      rwa [subst_comp_subst_apply hΓ₂ hΓ₁, subst_comp_subst_apply hΓ₂ hΓ₁]
    · intro f
      constructor
      · intro hf
        obtain ⟨r, rfl⟩ := (hinvar₁ f).mp (hf h hxH)
        have hr : ∀ s₁ ∈ H.map φ, G₁.trans J s₁.2 r = r := by
          rintro s₁ ⟨s, hs, rfl⟩
          apply hinj₁
          rw [← G.trans_subst_ptHom J hΓ₁0 G₁ hstar₁ s]
          exact hf s hs
        obtain ⟨r', rfl⟩ := (hinvar₂ r).mp hr
        exact ⟨r', by rw [subst_comp_subst_apply hΓ₂ hΓ₁]⟩
      · rintro ⟨r', rfl⟩ s hs
        rw [← subst_comp_subst_apply hΓ₂ hΓ₁, G.trans_subst_ptHom J hΓ₁0 G₁ hstar₁ s]
        congr 1
        exact (hinvar₂ _).mpr ⟨r', rfl⟩ (φ s) ⟨s, hs, rfl⟩
    · rw [jacMap_comp hΓ₁0]
      exact hjac₁.comp hjac₂
    · let e : Fin (q + 1) × Fin (p ^ n) ≃ Fin (p ^ (n + 1)) :=
        finProdFinEquiv.trans (finCongr (by rw [pow_succ, ← hpq, mul_comm]))
      refine ⟨fun j => MvPowerSeries.subst Γ₁ (b₂ (e.symm j).2) * X a ^ ((e.symm j).1 : ℕ), ?_⟩
      have hT := tower_bijective e hΘ₁ hb₂
      convert hT using 1
      funext r
      rw [decompMap_apply, ← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← coe_substAlgHom hΓ₁, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Equiv.symm_apply_apply, map_mul, coe_substAlgHom]
      rw [subst_comp_subst_apply hΓ₂ hΓ₁]
      ring

end IntFGL

end Subgroup

section DVR
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {I : Ideal A} (hadic : IsAdic I)

include hadic in
theorem isOpen_of_adic {K : Ideal A} {n : ℕ} (hn : I ^ n ≤ K) : IsOpen (K : Set A) :=
  AddSubgroup.isOpen_mono (H₁ := (I ^ n).toAddSubgroup) (H₂ := K.toAddSubgroup) hn
    ((isAdic_iff.mp hadic).1 n)

include hadic in
theorem isTopologicallyNilpotent_of_adic {a : A} (ha : a ∈ I) : IsTopologicallyNilpotent a :=
  hadic.hasBasis_nhds_zero.tendsto_right_iff.mpr fun m _ =>
    Filter.eventually_atTop.mpr ⟨m, fun _ hn => Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha _)⟩

/-- An ideal between `I ^ n` and `I`, in the `I`-adic topology. -/
def adicTopNil {K : Ideal A} (hKI : K ≤ I) {n : ℕ} (hn : I ^ n ≤ K) : TopNilIdeal A where
  I := K
  closed := K.toAddSubgroup.isClosed_of_isOpen (isOpen_of_adic hadic hn)
  nil _ ha := isTopologicallyNilpotent_of_adic hadic (hKI ha)

theorem adicTopNil_I {K : Ideal A} (hKI : K ≤ I) {n : ℕ} (hn : I ^ n ≤ K) :
    (adicTopNil hadic hKI hn).I = K := rfl

variable [IsDomain A] [IsDiscreteValuationRing A]

/-- **`𝔪_A` as a point ideal.** -/
def maxTopNil (hm : IsAdic (IsLocalRing.maximalIdeal A)) : TopNilIdeal A :=
  adicTopNil hm le_rfl (n := 1) (pow_one _).le

theorem maxTopNil_I (hm : IsAdic (IsLocalRing.maximalIdeal A)) :
    (maxTopNil hm).I = IsLocalRing.maximalIdeal A := rfl

theorem exists_topNil_span (hm : IsAdic (IsLocalRing.maximalIdeal A)) {c : A} (hc : c ≠ 0)
    (hcm : c ∈ IsLocalRing.maximalIdeal A) : ∃ J' : TopNilIdeal A, J'.I = Ideal.span {c} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k, u, hcu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have hmϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hspan : Ideal.span {c} = IsLocalRing.maximalIdeal A ^ k := by
    rw [hmϖ, Ideal.span_singleton_pow, hcu, Ideal.span_singleton_mul_left_unit u.isUnit]
  refine ⟨adicTopNil hm ((Ideal.span_singleton_le_iff_mem _).mpr hcm) hspan.ge, rfl⟩

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Quotients by finite `p`-subgroups over a complete DVR**: for `A` a complete discrete
valuation ring of characteristic zero with its `𝔪`-adic topology, and any finite subgroup
`H ⊆ G(J)` of order `p ^ n` (e.g. `J = 𝔪_A`, `maxTopNil`). -/
theorem quotient_subgroup_dvr [CharZero A] (hm : IsAdic (IsLocalRing.maximalIdeal A))
    (J : TopNilIdeal A) {p : ℕ} (hp : p.Prime) (n : ℕ) (G : IntFGL A σ)
    (H : AddSubgroup (G.Pt J)) (hH : Nat.card H = p ^ n) :
      ∃ (Γ : σ → MvPowerSeries σ A) (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (G' : IntFGL A σ)
        (hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (G'.F i) = MvPowerSeries.subst G.F (Γ i)),
        (G.ptHom J hΓ0 G' hstar).ker = H ∧
        Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A) ∧
        (∀ f : MvPowerSeries σ A, (∀ s ∈ H, G.trans J s.2 f = f) ↔
          ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r) ∧
        Function.Injective (jacMap Γ) ∧
        ∃ b : Fin (p ^ n) → MvPowerSeries σ A, Function.Bijective
          (fun r : Fin (p ^ n) → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst Γ (r k) * b k) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    hm.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  have hmem : ∀ c ∈ J.I, c ∈ IsLocalRing.maximalIdeal A := fun c hc =>
    (IsLocalRing.mem_maximalIdeal _).mpr (J.not_isUnit hc)
  exact quotient_subgroup J (fun c hc hc0 => exists_topNil_span hm hc0 (hmem c hc))
    (fun c hc hc0 => cSep_cPrec_of_dvr hc0 (hmem c hc)) hp n G H hH

end IntFGL

end DVR

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

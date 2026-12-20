/- Ravel Project, various models
**The exact kernel of `Γ : G → G / ⟨h⟩` on points** (step (b)3, part 2).

* `exists_dvd_all`: in a valuation ring a nonzero vector has a coordinate dividing all others.
* `IntFGL.aeval_pt_trans`: `(T_t φ)(s) = φ(F(s, t))`; `IntFGL.add_zero_pt`, `IntFGL.add_assoc_pt`,
  `IntFGL.nsmulPt_add`: the point law is unital, associative, and `[k]h + [m]h = [k+m]h`.
* `IntFGL.kernel_cyclic`: `Γ(s) = 0 ↔ s ∈ {[m] h : m ≤ q}`.  If `Γ(s) = 0`, then
  `0 = Γ_a(s) = ∏_k F(s,[k]h)_a`, so some `x = F(s,[k]h)` has `x_a = 0` and `Γ(x) = 0`; a coordinate
  `x_j` dividing all others gives `0 = W_j(x) = x_j (1 + c u + x_j v)`, so `x = 0`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientConstruct
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **A coordinate dividing all others** (valuation rings). -/
theorem exists_dvd_all {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] {ι : Type*} [Fintype ι]
    (x : ι → A) (hx : x ≠ 0) : ∃ j, x j ≠ 0 ∧ ∀ i, x j ∣ x i := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx (funext h)
  have key : ∀ s : Finset ι, ∃ j, x j ≠ 0 ∧ ∀ i ∈ s, x j ∣ x i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨j0, hj0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨j, hj, hjs⟩ := ih
      obtain ⟨d, hd | hd⟩ := PreValuationRing.cond (x j) (x i)
      · refine ⟨j, hj, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact Dvd.intro d hd
        · exact hjs m hm
      · have hi : x i ≠ 0 := fun h0 => hj (by rw [← hd, h0, zero_mul])
        refine ⟨i, hi, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact dvd_rfl
        · exact (Dvd.intro d hd).trans (hjs m hm)
  obtain ⟨j, hj, hjs⟩ := key Finset.univ
  exact ⟨j, hj, fun i => hjs i (Finset.mem_univ i)⟩

section Kernel
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ) (J' : TopNilIdeal A)

/-- **Evaluation of series without constant term at points divisible by `d`.** -/
theorem aeval_mem_span_pow (d : A) {x : σ → A} (hx : ∀ i, x i ∈ J'.I)
    (hxd : ∀ i, x i ∈ Ideal.span {d}) {r : ℕ} {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal r) :
    aeval (hasEval_pt J' hx) f ∈ Ideal.span {d} ^ r := by
  induction r generalizing f with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ r ih =>
    obtain ⟨g, hg, rfl⟩ := exists_eq_sum_X_mul hf
    rw [map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul, aeval_X', pow_succ']
    exact Ideal.mul_mem_mul (hxd i) (ih (hg i))

theorem aeval_pt_trans {s : σ → A} (hs : ∀ i, s i ∈ J'.I) {t : σ → A} (ht : ∀ i, t i ∈ J'.I)
    (φ : MvPowerSeries σ A) :
    aeval (hasEval_pt J' hs) (G.trans J' ht φ) = aeval (hasEval_pt J' (G.add_mem J' hs ht)) φ := by
  change aeval _ (aeval (G.hasEval_transSeries J' ht) φ) = _
  rw [aeval_aeval (G.hasEval_transSeries J' ht) (hasEval_pt J' hs)
    ((G.hasEval_transSeries J' ht).map (continuous_aeval (hasEval_pt J' hs)))]
  refine aeval_congr _ _ (funext fun i => ?_) φ
  change aeval (hasEval_pt J' hs) (aeval (hasEval_transPt J' ht) (G.F i)) =
    aeval (hasEval_pt J' (elim_mem J' hs ht)) (G.F i)
  rw [aeval_aeval (hasEval_transPt J' ht) (hasEval_pt J' hs)
    ((hasEval_transPt J' ht).map (continuous_aeval (hasEval_pt J' hs)))]
  refine aeval_congr _ _ (funext fun m => ?_) _
  rcases m with m | m
  · exact aeval_X' _ m
  · change aeval (hasEval_pt J' hs) (C (t m)) = t m
    rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Evaluation at `0` is the constant coefficient.** -/
theorem aeval_pt_zero (h0 : ∀ i, (0 : σ → A) i ∈ J'.I) (φ : MvPowerSeries σ A) :
    aeval (hasEval_pt J' h0) φ = constantCoeff φ := by
  let cc : MvPowerSeries σ A →ₐ[A] A :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  have hcc : Continuous cc := (uniformContinuous_coeff A 0).continuous.congr fun f => by
    change coeff 0 f = constantCoeff f; exact coeff_zero_eq_constantCoeff_apply f
  rw [aeval_congr _ (HasEval.X.map hcc) (funext fun i => (constantCoeff_X i).symm)]
  exact DFunLike.congr_fun (aeval_unique hcc) φ

theorem add_congr {s s' t t' : σ → A} (hs : ∀ i, s i ∈ J'.I) (ht : ∀ i, t i ∈ J'.I)
    (hs' : ∀ i, s' i ∈ J'.I) (ht' : ∀ i, t' i ∈ J'.I) (e1 : s = s') (e2 : t = t') :
    G.add J' s t hs ht = G.add J' s' t' hs' ht' := by
  subst e1 e2; rfl

theorem add_zero_pt {s : σ → A} (hs : ∀ i, s i ∈ J'.I) (h0 : ∀ i, (0 : σ → A) i ∈ J'.I) :
    G.add J' s 0 hs h0 = s := by
  funext i
  change aeval (hasEval_pt J' (elim_mem J' hs h0)) (G.F i) = s i
  have hS : HasSubst (Sum.elim X (0 : σ → MvPowerSeries σ A)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rcases k with k | k
      · exact constantCoeff_X k
      · exact map_zero _
  have hpt : (fun k => aeval (hasEval_pt J' hs) (Sum.elim X (0 : σ → MvPowerSeries σ A) k)) =
      Sum.elim s 0 := by
    funext k
    rcases k with k | k
    · exact aeval_X' _ k
    · exact map_zero _
  have h1 := congrArg (aeval (hasEval_pt J' hs)) (G.unitL i)
  rw [killCompl_inl_eq_subst, aeval_subst' hS (hasEval_pt J' hs)
    (hasEval_pt J' (elim_mem J' hs h0)) hpt (G.F i), aeval_X'] at h1
  exact h1

theorem zero_add_pt {s : σ → A} (hs : ∀ i, s i ∈ J'.I) (h0 : ∀ i, (0 : σ → A) i ∈ J'.I) :
    G.add J' 0 s h0 hs = s := by
  rw [G.add_comm' J' h0 hs, G.add_zero_pt J' hs h0]

theorem add_assoc_pt {s t u : σ → A} (hs : ∀ i, s i ∈ J'.I) (ht : ∀ i, t i ∈ J'.I)
    (hu : ∀ i, u i ∈ J'.I) :
    G.add J' (G.add J' s t hs ht) u (G.add_mem J' hs ht) hu =
      G.add J' s (G.add J' t u ht hu) hs (G.add_mem J' ht hu) := by
  funext j
  exact G.assoc_aeval (hasEval_pt J' (t := Sum.elim s (Sum.elim t u))
      fun k => by rcases k with k | k | k; exacts [hs k, ht k, hu k])
    (hasEval_pt J' (elim_mem J' hs ht)) (hasEval_pt J' (elim_mem J' ht hu))
    (hasEval_pt J' (elim_mem J' (G.add_mem J' hs ht) hu))
    (hasEval_pt J' (elim_mem J' hs (G.add_mem J' ht hu))) j

variable {h : σ → A} (hh : ∀ i, h i ∈ J'.I)

theorem nsmulPt_add (k m : ℕ) :
    G.add J' (G.nsmulPt J' h hh k).1 (G.nsmulPt J' h hh m).1 (G.nsmulPt J' h hh k).2
      (G.nsmulPt J' h hh m).2 = (G.nsmulPt J' h hh (k + m)).1 := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact G.zero_add_pt J' _ _
  | succ k ih =>
    change G.add J' (G.add J' h (G.nsmulPt J' h hh k).1 hh (G.nsmulPt J' h hh k).2)
      (G.nsmulPt J' h hh m).1 (G.add_mem J' hh (G.nsmulPt J' h hh k).2) (G.nsmulPt J' h hh m).2 = _
    rw [G.add_assoc_pt J' hh (G.nsmulPt J' h hh k).2 (G.nsmulPt J' h hh m).2, G.add_congr J' hh (G.add_mem J' (G.nsmulPt J' h hh k).2 (G.nsmulPt J' h hh m).2) hh
      (G.nsmulPt J' h hh (k + m)).2 rfl ih,
      show k + 1 + m = (k + m) + 1 by omega]
    rfl

/-- **Invariance under `T_h` gives invariance under `T_{[k]h}`.** -/
theorem trans_nsmul_of_invariant {φ : MvPowerSeries σ A} (hφ : G.trans J' hh φ = φ) (k : ℕ) :
    G.trans J' (G.nsmulPt J' h hh k).2 φ = φ := by
  induction k with
  | zero => exact DFunLike.congr_fun (G.trans_zero J' (G.nsmulPt J' h hh 0).2) φ
  | succ k ih =>
    rw [← G.trans_nsmulPt_succ J' h hh k, AlgHom.comp_apply, ih, hφ]

/-- **The exact kernel.** `Γ(s) = 0` iff `s = [m] h` for some `m ≤ q`. -/
theorem kernel_cyclic [IsDomain A] [ValuationRing A] {c : A} (hcJ : c ∈ J'.I)
    (hc : c ≠ 0) {q : ℕ} (hord : (G.nsmulPt J' h hh (q + 1)).1 = 0) {a : σ}
    {Γ : σ → MvPowerSeries σ A} {t : σ → A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (hinv : ∀ i, G.trans J' hh (Γ i) = Γ i) (hΓn : Γ a = G.norm J' h hh q (X a))
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2)
    {s : σ → A} (hs : ∀ i, s i ∈ J'.I) :
    (∀ i, aeval (hasEval_pt J' hs) (Γ i) = 0) ↔
      ∃ m, m ≤ q ∧ s = (G.nsmulPt J' h hh m).1 := by
  have h0 : ∀ i, (0 : σ → A) i ∈ J'.I := fun _ => J'.I.zero_mem
  constructor
  · intro hΓs
    have hprod : ∏ k ∈ Finset.range (q + 1),
        G.add J' s (G.nsmulPt J' h hh k).1 hs (G.nsmulPt J' h hh k).2 a = 0 := by
      have e := hΓs a
      rw [hΓn, norm, map_prod] at e
      rw [← e]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [aeval_pt_trans, aeval_X']
    obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hx := G.add_mem J' hs (G.nsmulPt J' h hh k).2
    set x := G.add J' s (G.nsmulPt J' h hh k).1 hs (G.nsmulPt J' h hh k).2 with hxdef
    have hΓx : ∀ i, aeval (hasEval_pt J' hx) (Γ i) = 0 := fun i => by
      have e := G.aeval_pt_trans J' hs (G.nsmulPt J' h hh k).2 (Γ i)
      rw [G.trans_nsmul_of_invariant J' hh (hinv i) k] at e
      rw [← hΓs i, e]
    have hx0 : x = 0 := by
      by_contra hne
      obtain ⟨j, hj0, hjd⟩ := exists_dvd_all x hne
      have hja : j ≠ a := fun hja => hj0 (hja ▸ hk0)
      obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.mp (hΓj j hja)
      obtain ⟨u, rfl⟩ := coeffIdeal_span_eq hw
      have hv0 : constantCoeff v = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hv 0 (by simp)
      have hu0 : constantCoeff u = 0 := by
        have e := congrArg constantCoeff hwv
        rw [map_add, map_mul, constantCoeff_C, hv0, add_zero, map_sub, hΓ0, triPt, map_sub,
          constantCoeff_X, map_mul, constantCoeff_X, mul_zero, sub_zero, sub_zero] at e
        exact (mul_eq_zero.mp e).resolve_left hc
      have hxd : ∀ i, x i ∈ Ideal.span {x j} := fun i =>
        Ideal.mem_span_singleton.mpr (hjd i)
      have hU : aeval (hasEval_pt J' hx) u ∈ Ideal.span {x j} := by
        simpa using aeval_mem_span_pow J' (x j) hx hxd (r := 1) (mem_ordIdeal_one.mpr hu0)
      obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton'.mp hU
      have hV : aeval (hasEval_pt J' hx) v ∈ Ideal.span {x j ^ 2} := by
        have := aeval_mem_span_pow J' (x j) hx hxd hv
        rwa [Ideal.span_singleton_pow] at this
      obtain ⟨v', hv'⟩ := Ideal.mem_span_singleton'.mp hV
      have hΓjx := hΓx j
      have e : Γ j = triPt a t j + (C c * u + v) := by rw [hwv]; ring
      rw [e, map_add, map_add, map_mul, triPt, map_sub, map_mul, aeval_X', aeval_X',
        show aeval (hasEval_pt J' hx) (C (t j)) = t j by
          rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply],
        show aeval (hasEval_pt J' hx) (C c) = c by
          rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply], ← hu', ← hv', hk0, mul_zero, sub_zero] at hΓjx
      have hunit : 1 + c * u' + x j * v' = 0 := by
        have e2 : x j * (1 + c * u' + x j * v') = 0 := by rw [← hΓjx]; ring
        exact (mul_eq_zero.mp e2).resolve_left hj0
      have hm : c * u' + x j * v' ∈ IsLocalRing.maximalIdeal A :=
        Ideal.add_mem _ (Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr
          (J'.not_isUnit hcJ))) (Ideal.mul_mem_right _ _
          ((IsLocalRing.mem_maximalIdeal _).mpr (J'.not_isUnit (hx j))))
      have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        have : (1 : A) = -(c * u' + x j * v') := by linear_combination hunit
        rw [this]; exact Submodule.neg_mem _ hm
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    by_cases hk' : k = 0
    · subst hk'
      refine ⟨0, Nat.zero_le _, ?_⟩
      change s = 0
      rw [← hx0, hxdef]
      exact (G.add_zero_pt J' hs h0).symm
    · refine ⟨q + 1 - k, by omega, ?_⟩
      have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc s = G.add J' s 0 hs h0 := (G.add_zero_pt J' hs h0).symm
        _ = G.add J' s (G.add J' (G.nsmulPt J' h hh k).1 (G.nsmulPt J' h hh (q + 1 - k)).1
              (G.nsmulPt J' h hh k).2 (G.nsmulPt J' h hh (q + 1 - k)).2) hs
              (G.add_mem J' (G.nsmulPt J' h hh k).2 (G.nsmulPt J' h hh (q + 1 - k)).2) :=
            G.add_congr J' hs h0 hs _ rfl (by
              rw [G.nsmulPt_add J' hh, show k + (q + 1 - k) = q + 1 by omega, hord])
        _ = G.add J' x (G.nsmulPt J' h hh (q + 1 - k)).1 hx (G.nsmulPt J' h hh (q + 1 - k)).2 :=
            (G.add_assoc_pt J' hs _ _).symm
        _ = G.add J' 0 (G.nsmulPt J' h hh (q + 1 - k)).1 h0 (G.nsmulPt J' h hh (q + 1 - k)).2 :=
            G.add_congr J' hx _ h0 _ hx0 rfl
        _ = (G.nsmulPt J' h hh (q + 1 - k)).1 := G.zero_add_pt J' _ h0
  · rintro ⟨m, -, rfl⟩ i
    have e1 : aeval (hasEval_pt J' hs) (Γ i) = aeval (hasEval_pt J' (G.add_mem J' h0
        (G.nsmulPt J' h hh m).2)) (Γ i) := aeval_congr _ _ (G.zero_add_pt J' _ h0).symm _
    rw [e1, ← aeval_pt_trans, G.trans_nsmul_of_invariant J' hh (hinv i) m, aeval_pt_zero J' h0, hΓ0]

end IntFGL

end Kernel

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

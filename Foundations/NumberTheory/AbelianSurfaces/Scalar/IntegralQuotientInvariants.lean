/- Ravel Project, various models
**Invariant transverse coordinates** for a cyclic translation of order `p` (step (b)2).

* `ordIdeal r`: series with no coefficient in total degree `< r`; `mul_mem_ordIdeal`,
  `exists_eq_sum_X_mul` (`ord (r+1) = ∑ X_i · ord r`).
* `IntFGL.delta_mem_sup_ord`: `δ ((c) + ord (r+1)) ⊆ (c) + ord r`.
* `IntFGL.deltaPow_X_pow_mul_X`: `δ^m (U_a^(k+m) U_j) ≡ (k+m)↓m · U_a^k U_j` modulo `(c) + ord (k+2)`
  when `δ U_a ≡ 1`, `δ U_j ≡ 0` modulo `ord 1`.
* `IntFGL.exists_invariant_coord`: for `h_a = c` and `h_j = c t`, there is a
  `T_h`-invariant `W` with `W(0) = 0` and `W ≡ U_j - t U_a` modulo `(c) + ord 2`, namely
  `W = -τ(U_a^(p-1) (U_j - t U_a))` corrected by its constant term (Wilson: `(p-1)! ≡ -1`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientTrace
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

section Order
variable {A : Type*} [CommRing A] {σ : Type*}

/-- Series of order `≥ r`. -/
def ordIdeal (r : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ d : σ →₀ ℕ, Finsupp.degree d < r → coeff d f = 0}
  add_mem' ha hb d hd := by rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' d _ := map_zero _
  smul_mem' a f hf d hd := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have : Finsupp.degree x.2 < r := lt_of_le_of_lt (by rw [← hx', map_add]; omega) hd
    rw [hf x.2 this, mul_zero]

theorem mem_ordIdeal {r : ℕ} {f : MvPowerSeries σ A} :
    f ∈ ordIdeal r ↔ ∀ d : σ →₀ ℕ, Finsupp.degree d < r → coeff d f = 0 := Iff.rfl

theorem ordIdeal_zero : (ordIdeal 0 : Ideal (MvPowerSeries σ A)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hd => absurd hd (Nat.not_lt_zero _)

theorem ordIdeal_anti {a b : ℕ} (hab : a ≤ b) :
    (ordIdeal b : Ideal (MvPowerSeries σ A)) ≤ ordIdeal a := fun _ hf d hd =>
  hf d (lt_of_lt_of_le hd hab)

theorem mul_mem_ordIdeal {a b : ℕ} {f g : MvPowerSeries σ A} (hf : f ∈ ordIdeal a)
    (hg : g ∈ ordIdeal b) : f * g ∈ ordIdeal (a + b) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 < a + b := by rw [← map_add, hx']; exact hd
  rcases lt_or_ge (Finsupp.degree x.1) a with h1 | h1
  · rw [hf x.1 h1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

theorem mem_ordIdeal_one {f : MvPowerSeries σ A} : f ∈ ordIdeal 1 ↔ constantCoeff f = 0 := by
  constructor
  · intro hf
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hf 0 (by rw [map_zero]; exact Nat.one_pos)
  · intro hf d hd
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, hf]

theorem X_mem_ordIdeal_one (i : σ) : (X i : MvPowerSeries σ A) ∈ ordIdeal 1 :=
  mem_ordIdeal_one.mpr (constantCoeff_X i)

theorem X_pow_mem_ordIdeal (i : σ) (k : ℕ) : (X i : MvPowerSeries σ A) ^ k ∈ ordIdeal k := by
  induction k with
  | zero => rw [ordIdeal_zero]; trivial
  | succ k ih => rw [pow_succ]; exact mul_mem_ordIdeal ih (X_mem_ordIdeal_one i)

/-- **Order decomposition**: a series of order `≥ r+1` is `∑ X_i g_i` with `g_i` of order `≥ r`. -/
theorem exists_eq_sum_X_mul [Fintype σ] [DecidableEq σ] {r : ℕ} {f : MvPowerSeries σ A}
    (hf : f ∈ ordIdeal (r + 1)) :
    ∃ g : σ → MvPowerSeries σ A, (∀ i, g i ∈ ordIdeal r) ∧ f = ∑ i, X i * g i := by
  classical
  let j0 : (σ →₀ ℕ) → Option σ := fun d => if hd : ∃ j, d j ≠ 0 then some hd.choose else none
  let g : σ → MvPowerSeries σ A := fun i d' =>
    if j0 (d' + Finsupp.single i 1) = some i then coeff (d' + Finsupp.single i 1) f else 0
  have hg : ∀ i d', coeff d' (g i) =
      if j0 (d' + Finsupp.single i 1) = some i then coeff (d' + Finsupp.single i 1) f else 0 :=
    fun _ _ => rfl
  refine ⟨g, fun i d' hd' => ?_, ?_⟩
  · rw [hg]
    split_ifs
    · exact hf _ (by rw [map_add, Finsupp.degree_single]; omega)
    · rfl
  · ext d
    rw [map_sum]
    simp only [X_def, coeff_monomial_mul, one_mul, hg]
    by_cases hd : ∃ j, d j ≠ 0
    · have hj := hd.choose_spec
      have hj0 : j0 d = some hd.choose := dif_pos hd
      rw [Finset.sum_eq_single hd.choose]
      · rw [if_pos (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)),
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)),
          if_pos hj0]
      · intro i _ hi
        split_ifs with h1 h2
        · rw [tsub_add_cancel_of_le h1, hj0] at h2
          exact absurd (Option.some_injective _ h2).symm hi
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [not_exists, not_not] at hd
      have hd0 : d = 0 := Finsupp.ext hd
      rw [hd0, coeff_zero_eq_constantCoeff_apply, (mem_ordIdeal_one.mp
        (ordIdeal_anti (by omega) hf))]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      intro h1
      have := Finsupp.single_le_iff.mp h1
      simp at this

theorem coeffIdeal_span_eq {c : A} {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal (σ := σ) (Ideal.span {c})) : ∃ g, f = C c * g := by
  refine ⟨show MvPowerSeries σ A from
    fun d => (Ideal.mem_span_singleton'.mp (mem_coeffIdeal.mp hf d)).choose, ?_⟩
  ext d
  rw [coeff_C_mul, mul_comm]
  exact (Ideal.mem_span_singleton'.mp (mem_coeffIdeal.mp hf d)).choose_spec.symm

/-- **Wilson's theorem in `A`**: `(p-1)! + 1 ∈ (p)`. -/
theorem factorial_add_one_mem {p : ℕ} (hp : p.Prime) :
    (((p - 1).factorial : ℕ) : A) + 1 ∈ Ideal.span {(p : A)} := by
  have := Fact.mk hp
  have h1 : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
    push_cast; rw [ZMod.wilsons_lemma]; ring
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
  rw [Ideal.mem_span_singleton']
  exact ⟨(t : A), by rw [mul_comm, ← Nat.cast_mul, ← ht]; push_cast; ring⟩

end Order

section Invariants
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : IntFGL A σ)
  (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c})
  {h : σ → A} (hh : ∀ i, h i ∈ J'.I)
include hJ' hh

theorem delta_mem_coeffIdeal [IsDomain A] (hc : c ≠ 0) {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal (σ := σ) J'.I) : G.delta J' hJ' hh f ∈ coeffIdeal (σ := σ) J'.I := by
  rw [hJ'] at hf ⊢
  obtain ⟨g, rfl⟩ := coeffIdeal_span_eq hf
  rw [← MvPowerSeries.smul_eq_C_mul, G.delta_smul J' hJ' hh hc, MvPowerSeries.smul_eq_C_mul]
  exact Ideal.mul_mem_right _ _ (C_mem_coeffIdeal (Ideal.mem_span_singleton_self c))

/-- **`δ` lowers the order by at most one**, modulo `(c)`. -/
theorem delta_mem_sup_ord_of_ord [IsDomain A] (hc : c ≠ 0) (r : ℕ) {f : MvPowerSeries σ A}
    (hf : f ∈ ordIdeal (r + 1)) :
    G.delta J' hJ' hh f ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal r := by
  induction r generalizing f with
  | zero => exact Submodule.mem_sup_right (by rw [ordIdeal_zero]; trivial)
  | succ r ih =>
    obtain ⟨g, hg, rfl⟩ := exists_eq_sum_X_mul hf
    rw [← G.deltaLin_apply J' hJ' hh hc, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [G.deltaLin_apply J' hJ' hh hc]
    have hL := G.delta_mul_sub_mem J' hJ' hh hc (X i) (g i)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (ih (hg i))
    have e : G.delta J' hJ' hh (X i * g i) =
        (G.delta J' hJ' hh (X i * g i) - (G.delta J' hJ' hh (X i) * g i +
          X i * G.delta J' hJ' hh (g i))) + X i * a + (G.delta J' hJ' hh (X i) * g i + X i * b) := by
      rw [← hab]; ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hL)
      (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ ha))) (Submodule.mem_sup_right ?_)
    refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ (hg i)) ?_
    have := mul_mem_ordIdeal (X_mem_ordIdeal_one (A := A) i) hb
    rwa [add_comm 1 r] at this

theorem delta_mem_sup_ord [IsDomain A] (hc : c ≠ 0) (r : ℕ) {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal (r + 1)) :
    G.delta J' hJ' hh f ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal r := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [← G.deltaLin_apply J' hJ' hh hc, map_add, G.deltaLin_apply J' hJ' hh hc,
    G.deltaLin_apply J' hJ' hh hc]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (G.delta_mem_coeffIdeal J' hJ' hh hc ha))
    (G.delta_mem_sup_ord_of_ord J' hJ' hh hc r hb)

theorem deltaPow_mem_sup_ord [IsDomain A] (hc : c ≠ 0) (m r : ℕ) {f : MvPowerSeries σ A}
    (hf : f ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal (r + m)) :
    (G.deltaLin J' hJ' hh hc ^ m) f ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal r := by
  induction m generalizing f with
  | zero => rw [pow_zero, Module.End.one_apply]; exact hf
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (G.delta_mem_sup_ord J' hJ' hh hc (r + m) hf)

theorem delta_X_pow_sub_mem [IsDomain A] (hc : c ≠ 0) (a : σ) (k : ℕ) :
    G.delta J' hJ' hh (X a ^ (k + 1)) - ((k + 1 : ℕ) : MvPowerSeries σ A) * X a ^ k *
      G.delta J' hJ' hh (X a) ∈ coeffIdeal (σ := σ) J'.I := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hL := G.delta_mul_sub_mem J' hJ' hh hc (X a ^ (k + 1)) (X a)
    have e : G.delta J' hJ' hh (X a ^ (k + 1 + 1)) - ((k + 1 + 1 : ℕ) : MvPowerSeries σ A) *
        X a ^ (k + 1) * G.delta J' hJ' hh (X a) =
        (G.delta J' hJ' hh (X a ^ (k + 1) * X a) - (G.delta J' hJ' hh (X a ^ (k + 1)) * X a +
          X a ^ (k + 1) * G.delta J' hJ' hh (X a))) +
        (G.delta J' hJ' hh (X a ^ (k + 1)) - ((k + 1 : ℕ) : MvPowerSeries σ A) * X a ^ k *
          G.delta J' hJ' hh (X a)) * X a := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Ideal.add_mem _ hL (Ideal.mul_mem_right _ _ ih)

/-- **One step of the falling-factorial computation.** -/
theorem delta_X_pow_mul_X_sub_mem [IsDomain A] (hc : c ≠ 0) {a : σ} {y : MvPowerSeries σ A}
    (ha : G.delta J' hJ' hh (X a) - 1 ∈ ordIdeal 1) (hy1 : y ∈ ordIdeal 1)
    (hj : G.delta J' hJ' hh y ∈ ordIdeal 1)
    (k : ℕ) :
    G.delta J' hJ' hh (X a ^ (k + 1) * y) - ((k + 1 : ℕ) : MvPowerSeries σ A) *
      (X a ^ k * y) ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal (k + 2) := by
  have hL := G.delta_mul_sub_mem J' hJ' hh hc (X a ^ (k + 1)) (y)
  have hP := G.delta_X_pow_sub_mem J' hJ' hh hc a k
  have e : G.delta J' hJ' hh (X a ^ (k + 1) * y) - ((k + 1 : ℕ) : MvPowerSeries σ A) *
      (X a ^ k * y) =
      ((G.delta J' hJ' hh (X a ^ (k + 1) * y) - (G.delta J' hJ' hh (X a ^ (k + 1)) * y +
        X a ^ (k + 1) * G.delta J' hJ' hh (y))) +
        (G.delta J' hJ' hh (X a ^ (k + 1)) - ((k + 1 : ℕ) : MvPowerSeries σ A) * X a ^ k *
          G.delta J' hJ' hh (X a)) * y) +
      (((k + 1 : ℕ) : MvPowerSeries σ A) * (X a ^ k * (G.delta J' hJ' hh (X a) - 1) * y) +
        X a ^ (k + 1) * G.delta J' hJ' hh (y)) := by ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.add_mem _ hL
    (Ideal.mul_mem_right _ _ hP))) (Submodule.mem_sup_right (Ideal.add_mem _ ?_ ?_))
  · have := mul_mem_ordIdeal (a := k + 1) (b := 1) (mul_mem_ordIdeal (X_pow_mem_ordIdeal a k) ha)
      hy1
    exact Ideal.mul_mem_left _ _ this
  · have := mul_mem_ordIdeal (X_pow_mem_ordIdeal (A := A) a (k + 1)) hj
    rwa [show k + 1 + 1 = k + 2 from rfl] at this

/-- **Falling factorials**: `δ^m (U_a^(k+m) U_j) ≡ (k+m)↓m · U_a^k U_j` mod `(c) + ord (k+2)`. -/
theorem deltaPow_X_pow_mul_X [IsDomain A] (hc : c ≠ 0) {a : σ} {y : MvPowerSeries σ A}
    (ha : G.delta J' hJ' hh (X a) - 1 ∈ ordIdeal 1) (hy1 : y ∈ ordIdeal 1)
    (hj : G.delta J' hJ' hh y ∈ ordIdeal 1)
    (m k : ℕ) :
    (G.deltaLin J' hJ' hh hc ^ m) (X a ^ (k + m) * y) -
      (((k + m).descFactorial m : ℕ) : MvPowerSeries σ A) * (X a ^ k * y) ∈
      coeffIdeal (σ := σ) J'.I ⊔ ordIdeal (k + 2) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hs := G.delta_X_pow_mul_X_sub_mem J' hJ' hh hc ha hy1 hj (k + m)
    have herr := G.deltaPow_mem_sup_ord J' hJ' hh hc m (k + 2)
      (show _ ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal (k + 2 + m) by
        rw [show k + 2 + m = k + m + 2 by omega]; exact hs)
    have hih := ih k
    set Δ := G.deltaLin J' hJ' hh hc
    have hlin : (Δ ^ m) (((k + m + 1 : ℕ) : MvPowerSeries σ A) * (X a ^ (k + m) * y)) =
        ((k + m + 1 : ℕ) : MvPowerSeries σ A) * (Δ ^ m) (X a ^ (k + m) * y) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have e : (Δ ^ (m + 1)) (X a ^ (k + (m + 1)) * y) -
        (((k + (m + 1)).descFactorial (m + 1) : ℕ) : MvPowerSeries σ A) * (X a ^ k * y) =
        (Δ ^ m) (G.delta J' hJ' hh (X a ^ (k + m + 1) * y) -
          ((k + m + 1 : ℕ) : MvPowerSeries σ A) * (X a ^ (k + m) * y)) +
        ((k + m + 1 : ℕ) : MvPowerSeries σ A) * ((Δ ^ m) (X a ^ (k + m) * y) -
          (((k + m).descFactorial m : ℕ) : MvPowerSeries σ A) * (X a ^ k * y)) := by
      rw [map_sub, hlin, pow_succ, Module.End.mul_apply, G.deltaLin_apply J' hJ' hh hc,
        show k + (m + 1) = k + m + 1 by omega, Nat.succ_descFactorial_succ]
      push_cast; ring
    rw [e]
    exact Submodule.add_mem _ herr (Ideal.mul_mem_left _ _ hih)

/-- **Invariant transverse coordinate**: if `h_a = c` and `h_j = c t`, some `T_h`-invariant `W`
has `W(0) = 0` and `W ≡ U_j - t U_a` modulo `(c) + ord 2`. -/
theorem exists_invariant_coord [IsDomain A] (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hord : (G.nsmulPt J' h hh p).1 = 0) {lam : A} (hlam : c ^ (p - 1) * lam = p)
    {a j : σ} {t : A} (ha : h a = c) (hj : h j = c * t) :
    ∃ W : MvPowerSeries σ A, G.trans J' hh W = W ∧ constantCoeff W = 0 ∧
      W - (X j - C t * X a) ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal 2 := by
  have hcJ : c ∈ J'.I := by rw [hJ']; exact Ideal.mem_span_singleton_self c
  have hca : constantCoeff (G.delta J' hJ' hh (X a)) = 1 := by
    have := G.constantCoeff_delta_X J' hJ' hh a
    rw [ha] at this
    exact mul_left_cancel₀ hc (this.trans (mul_one c).symm)
  have hda : G.delta J' hJ' hh (X a) - 1 ∈ ordIdeal 1 := by
    rw [mem_ordIdeal_one, map_sub, map_one, sub_eq_zero, hca]
  set y : MvPowerSeries σ A := X j - C t * X a with hy
  have hy1 : y ∈ ordIdeal 1 := by
    rw [mem_ordIdeal_one, hy, map_sub, map_mul, constantCoeff_X, constantCoeff_X, mul_zero,
      sub_zero]
  have hdj : G.delta J' hJ' hh y ∈ ordIdeal 1 := by
    have hj' := G.constantCoeff_delta_X J' hJ' hh j
    rw [hj] at hj'
    have hj'' := mul_left_cancel₀ hc hj'
    rw [mem_ordIdeal_one, hy, ← G.deltaLin_apply J' hJ' hh hc, map_sub,
      ← MvPowerSeries.smul_eq_C_mul, map_smul, G.deltaLin_apply J' hJ' hh hc,
      G.deltaLin_apply J' hJ' hh hc, map_sub, MvPowerSeries.smul_eq_C_mul, map_mul,
      constantCoeff_C, hca, hj'', mul_one, sub_self]
  set φ : MvPowerSeries σ A := X a ^ (p - 1) * y with hφ
  set τφ := G.redTrace J' hJ' hh hc p lam φ with hτφ
  have hτ : τφ + y ∈ coeffIdeal (σ := σ) J'.I ⊔ ordIdeal 2 := by
    obtain ⟨ψ, hψ⟩ := G.redTrace_apply_eq J' hJ' hh hc hp lam φ
    have hB := G.deltaPow_X_pow_mul_X J' hJ' hh hc hda hy1 hdj (p - 1) 0
    simp only [zero_add, pow_zero, one_mul, Nat.descFactorial_self] at hB
    have hW : ((((p - 1).factorial : ℕ) : A) + 1) ∈ J'.I := by
      have h1 := factorial_add_one_mem (A := A) hp
      rw [← hlam] at h1
      rw [hJ']
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h1
      refine Ideal.mem_span_singleton'.mpr ⟨t * c ^ (p - 2) * lam, ?_⟩
      rw [← ht, show p - 1 = p - 2 + 1 by have := hp.two_le; omega, pow_succ]; ring
    have hφ2 : φ ∈ ordIdeal 2 := by
      have := mul_mem_ordIdeal (X_pow_mem_ordIdeal (A := A) a (p - 1)) hy1
      exact ordIdeal_anti (by have := hp.two_le; omega) this
    have e : τφ + y = ((G.deltaLin J' hJ' hh hc ^ (p - 1)) φ -
        (((p - 1).factorial : ℕ) : MvPowerSeries σ A) * y) +
        (C ((((p - 1).factorial : ℕ) : A) + 1) * y + (C c * ψ + C lam * φ)) := by
      rw [hτφ, hψ, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_add, map_one,
        map_natCast]
      ring
    rw [e]
    refine Submodule.add_mem _ hB (Submodule.add_mem _ (Submodule.mem_sup_left
      (Ideal.mul_mem_right _ _ (C_mem_coeffIdeal hW))) (Submodule.add_mem _
        (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ (C_mem_coeffIdeal hcJ)))
        (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hφ2))))
  have hcc : constantCoeff τφ ∈ J'.I := by
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp hτ
    have h1 := congrArg constantCoeff hxz
    rw [map_add, map_add, mem_ordIdeal_one.mp hy1, add_zero, mem_ordIdeal_one.mp
      (ordIdeal_anti (by omega) hz), add_zero] at h1
    rw [← h1, ← coeff_zero_eq_constantCoeff_apply]
    exact hx 0
  refine ⟨-τφ + C (constantCoeff τφ), ?_, ?_, ?_⟩
  · rw [map_add, map_neg, G.trans_C, hτφ, G.trans_redTrace J' hJ' hh hc hp hord hlam]
  · rw [map_add, map_neg, constantCoeff_C, neg_add_cancel]
  · have e : -τφ + C (constantCoeff τφ) - y = -(τφ + y) + C (constantCoeff τφ) := by ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ hτ)
      (Submodule.mem_sup_left (C_mem_coeffIdeal hcc))

end IntFGL

end Invariants

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

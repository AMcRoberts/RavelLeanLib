import Foundations.Substitutions.WilsonTick.RavelCloverNativeSeparation

/-! # Domination of the full separated limit by the axial spectral measure -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

def testSize (t : WilsonFamily.SeparatedTest 2) :=
  ‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖

theorem row_control (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G)
    {s : ℝ} (sp : 0 < s) (sl : s ≤ traceRadius)
    (t : WilsonFamily.SeparatedTest 2) (gap : ∀ x ∈ tsupport t, 4*(2*s)^8 < spaceWeight x)
    (p : ℕ) (hp : (family g slope).suitable p t)
    (stable : ∀ x ∈ tsupport t, boxWeight p x = spaceWeight x)
    {z : ℂ} (row : Tendsto (fun i => (family g slope).smear (m i) p (labels 1) t)
      atTop (𝓝 z)) :
    ‖z‖ ≤ testSize t * F p s := by
  let C := family g slope
  let P := C.period p
  have hsupp : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ i d,
      -((P : ℝ) / 2) < x i d ∧ x i d < (P : ℝ) / 2 := by
    intro x hx
    exact hp (subset_tsupport _ (show t x ≠ 0 by intro h; apply hx; simp [h]))
  let B (N : ℕ) := (C.mesh N : ℂ) ^ (4*2) * ∑ x : Fin 2 → Site (C.period p * C.denominator N),
    ((‖t (WithLp.toLp 2 fun i => C.place N p (x i))‖ : ℝ) : ℂ)
  have hB : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := by
    have a := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp t.continuous.norm) hsupp).comp (tendsto_add_atTop_nat 1)
    simp only [Complex.ofReal_pow] at a
    exact a
  have fit : s ∈ timeRange p := ⟨sp,by linarith [sl.trans_lt radius_lt,Nat.cast_nonneg (α := ℝ) p]⟩
  have limit : Tendsto (fun i => atTime g slope (m i) p s) atTop (𝓝 (F p s)) :=
    L.mesh p s fit _ ((oddScale_tendsto sp.le).comp L.meshMono.tendsto_atTop)
  apply le_of_tendsto_of_tendsto row.norm ((hB.norm.comp L.meshMono.tendsto_atTop).mul limit)
  filter_upwards [L.meshMono.tendsto_atTop.eventually (separated_pairs hg hs sp t gap stable)]
    with n est
  let N := m n
  let f (x : Fin 2 → Site (C.period p * C.denominator N)) :=
    t (WithLp.toLp 2 fun i => C.place N p (x i))
  have e : ‖B N‖ = ‖(C.mesh N : ℂ) ^ (4*2)‖ * ∑ x, ‖f x‖ := by
    unfold B f
    rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  change ‖(C.mesh N : ℂ) ^ (4*2) * ∑ x, f x * C.finiteMoment N p (labels 1) x‖ ≤
    ‖B N‖ * atTime g slope N p s
  rw [norm_mul,e,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (est x (subset_tsupport _ hx)) (norm_nonneg _)

/-- The time s depends only on the support of the fixed test. In particular
the same time works for every volume after the seam has moved outside it. -/
theorem smear_control (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    {hm : StrictMono m} {H : Points 2 → ℂ} (P : PairLimit g slope m hm o H)
    (t : WilsonFamily.SeparatedTest 2) :
    ∀ s : ℝ, 0 < s → s ≤ traceRadius →
      (∀ x ∈ tsupport t, 4*(2*s)^8 < spaceWeight x) →
      ‖∫ x, t x * H x‖ ≤ testSize t * energyRead ρ s := by
  intro s sp sl gap
  obtain ⟨_,_,_,_,eq,_⟩ := R
  obtain ⟨_,ok,row,mesh,vol⟩ := P.2 t
  rw [← eq s sp]
  apply le_of_tendsto_of_tendsto vol.norm ((L.volume s sp).const_mul _)
  filter_upwards [ok,boxWeight_stable t L.volumeMono] with i fit stable
  exact row_control hg hs L sp sl t gap _ fit stable (mesh _ fit)

theorem zero_pair (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    {hm : StrictMono m} {H : Points 2 → ℂ} (P : PairLimit g slope m hm o H)
    (zero : ρ = 0) (t : WilsonFamily.SeparatedTest 2) :
    (∫ x, t x * H x) = 0 := by
  obtain ⟨s,sp,sl,gap⟩ := test_gap t
  have b := smear_control hg hs L R P t s sp sl gap
  simpa [zero,energyRead] using b

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.smear_control
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.zero_pair

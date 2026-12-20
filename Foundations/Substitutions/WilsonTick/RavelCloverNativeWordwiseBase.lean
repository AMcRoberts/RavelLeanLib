import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseWitness

/-! # Bounded sectors, and compression to one clover normalization at every order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

variable {a b : Letters d}

theorem tight_of_cap (hm : StrictMono m) {C : ℝ}
    (cap : ∀ᶠ N in atTop, ∀ p x, ‖entry g slope a N p x‖ ≤ C)
    (t : WilsonFamily.SeparatedTest d) : Tight g slope m o a t := by
  have ev (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ K : ℕ in atTop, ∀ᶠ j in atTop, ∀ p, tailMass g slope a t K (m j) p ≤ ε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with K hi
    filter_upwards [hm.tendsto_atTop.eventually cap] with j h p
    unfold tailMass
    have e (x) := not_lt_of_ge ((h p x).trans hi)
    simpa [e] using ep.le
  exact ⟨fun p _ ε ep => (ev ε ep).mono fun _ h => h.mono fun _ b => b p,
    fun ε ep => (ev ε ep).mono fun _ h => Eventually.of_forall fun i => h.mono fun _ b => b (o i)⟩

theorem tight_mono (hm : StrictMono m)
    (cap : ∀ᶠ N in atTop, ∀ p x, ‖entry g slope a N p x‖ ≤ ‖entry g slope b N p x‖)
    {t : WilsonFamily.SeparatedTest d} (h : Tight g slope m o b t) :
    Tight g slope m o a t := by
  have le : ∀ᶠ j in atTop, ∀ p K, tailMass g slope a t K (m j) p ≤
      tailMass g slope b t K (m j) p := by
    filter_upwards [hm.tendsto_atTop.eventually cap] with j hj p K
    apply Finset.sum_le_sum
    intro x _
    by_cases z : (K:ℝ) < ‖entry g slope a (m j) p x‖
    · rw [if_pos z,if_pos (z.trans_le (hj p x)),contribution,contribution,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hj p x) (norm_nonneg _)
    rw [if_neg z]
    split <;> positivity
  constructor
  · intro p hp ε ep
    filter_upwards [h.1 p hp ε ep] with K u
    filter_upwards [u,le] with j v bnd
    exact (bnd p K).trans v
  intro ε ep
  filter_upwards [h.2 ε ep] with K u
  filter_upwards [u] with i q
  filter_upwards [q,le] with j v bnd
  exact (bnd (o i) K).trans v

def plaq (u : Directions) : Letter := some (some (some u))

theorem plaq_only (g : GaugeGroup) (slope : ℝ) (hm : StrictMono m)
    (f : Fin d → Directions) (t : WilsonFamily.SeparatedTest d) :
    Tight g slope m o (plaq ∘ f) t := by
  apply tight_of_cap hm (C := ((g.n:ℝ)+1)^d)
  filter_upwards with N p x
  have e : entry g slope (plaq ∘ f) N p x =
      (ravelWilsonFamily g slope).finiteMoment N p f x := by
    unfold entry WilsonFamily.finiteMoment
    apply integral_congr_ae
    filter_upwards with U
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [basis,plaq,traceBasis,family,cloverFamily,criticalFamily,ravelTraceWilsonFamily,
      ravelWilsonFamily]
  rw [e]
  exact ravel_finiteMoment_norm_le slope N p f x

def promote : Letter → Letter
  | some none => none
  | x => x

def ratio (g : GaugeGroup) (slope : ℝ) (N p : ℕ) : Letter → ℂ
  | some none => ((traceNormalization g slope N / scale g slope N p : ℝ) : ℂ)
  | _ => 1

theorem compression (hg : g.IsSimple) (hs : 0 < slope) (v : Letters d) :
    ∀ᶠ N in atTop, ∀ p x,
      ‖entry g slope v N p x‖ ≤ ‖entry g slope (promote ∘ v) N p x‖ := by
  obtain ⟨_,_,bd⟩ := scale_bounds hg hs
  obtain ⟨_,_,e⟩ := envelope_control hg hs
  filter_upwards [bd,e] with N b z p x
  have hz := z.2.2.1
  have pos := hz.trans_le (b p).2.2.1
  let C := family g slope
  have eq (i) (U : Configuration g (ravelLattice g slope N p)) :
      C.insertion N p (basis (v i)) (x i) U = ratio g slope N p (v i) *
        C.insertion N p (basis (promote (v i))) (x i) U := by
    rcases v i with _|(_|u)
    · simp [ratio,promote]
    · change _ = ((traceNormalization g slope N / scale g slope N p : ℝ) : ℂ) *
        ((factor g slope N p : ℂ) * C.insertion N p (basis (some none)) (x i) U)
      rw [← mul_assoc,← Complex.ofReal_mul,factor,div_mul_div_cancel₀ pos.ne',div_self hz.ne',
        Complex.ofReal_one,one_mul]
    · simp [ratio,promote]
  have val : entry g slope v N p x = (∏ i, ratio g slope N p (v i)) *
      entry g slope (promote ∘ v) N p x := by
    unfold entry WilsonFamily.finiteMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => eq i U
  rw [val,norm_mul,norm_prod]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rcases v i with _|(_|u)
  · simp [ratio]
  · rw [ratio,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one pos]
    exact (b p).2.2.1
  · simp [ratio]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

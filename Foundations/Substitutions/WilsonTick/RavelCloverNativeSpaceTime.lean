import Foundations.Substitutions.WilsonTick.RavelCloverNativeEvenEnergy

/-! # Real-time covariance for mixed spatial origins of Wilson trace vectors -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace CrossTime
open Repoint
variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

open RealTime

theorem reverse (v E : ℝ) :
    (starRingEnd ℂ) (phase v E) = phase (-v) E := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg]
  ring_nf

theorem factored (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (i : ℕ) (X : TraceSpace ρ) :
    ∀ᵐ E ∂ρ, (probe cut i E)*X E = timeFactor 1 E * weighted hn i X E := by
  unfold probe weighted
  filter_upwards [traceState_ae cut (by positivity : 0 < (i:ℝ)+1+1),
    evolve_ae hn (by positivity : 0 ≤ (i:ℝ)+1) X] with E a b
  rw [a,b,timeFactor_add]
  ring

theorem frequency (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) :
    let X := transfer P a b (probe P.E.cut j)
    let Y := transfer P b a (probe P.E.cut i)
    ∀ᵐ E ∂S.spectrum, probe P.E.cut i E * X E =
      (starRingEnd ℂ) (probe P.E.cut j E * Y E) := by
  intro X Y
  have eq : weighted P.E.hn i X = star (weighted P.E.hn j Y) := spectral_balance hs P a b i j
  filter_upwards [factored P.E.hn P.E.cut i X,factored P.E.hn P.E.cut j Y,
    Lp.coeFn_star (weighted P.E.hn j Y)] with E x y h
  rw [x,y,eq,h,Pi.star_apply,map_mul]
  have p : (starRingEnd ℂ) (timeFactor 1 E) = timeFactor 1 E := Complex.conj_ofReal _
  rw [p]
  rfl

theorem pair_time (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) (v : ℝ) :
    ⟪atOrigin P a (act v (probe P.E.cut i)),atOrigin P b (probe P.E.cut j)⟫_ℂ =
    ⟪atOrigin P a (probe P.E.cut i),atOrigin P b (act (-v) (probe P.E.cut j))⟫_ℂ := by
  rw [← transfer_right,← transfer_left P a b (probe P.E.cut i)
    (act (-v) (probe P.E.cut j)),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequency hs P a b i j,act_ae v (probe P.E.cut i),
    act_ae (-v) (probe P.E.cut j),traceState_ae P.E.cut (by positivity : 0 < (i:ℝ)+1+1),
    traceState_ae P.E.cut (by positivity : 0 < (j:ℝ)+1+1)] with E hz hv hw hi hj
  have rc (n : ℕ) (h : probe P.E.cut n E = timeFactor ((n:ℝ)+1+1) E) :
      (starRingEnd ℂ) (probe P.E.cut n E) = probe P.E.cut n E := by
    rw [h]
    exact Complex.conj_ofReal _
  rw [hv,hw,RCLike.inner_apply,RCLike.inner_apply,map_mul,reverse,rc i hi]
  rw [map_mul,rc j hj] at hz
  exact Eq.trans (by ring : _ = phase (-v) E *
    (probe P.E.cut i E * transfer P a b (probe P.E.cut j) E))
    (by rw [hz]; ring)

theorem integer_dense (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ) :
    DenseRange (Finsupp.linearCombination ℂ (probe cut)) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ (probe cut)) : Set (TraceSpace ρ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  apply probe_zero hn cut one_pos x
  exact fun i => hx (probe cut i) ⟨Finsupp.single i 1,by simp [Finsupp.linearCombination_single]⟩

private theorem scale_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w : H} (h : ⟪x,y⟫_ℂ = ⟪z,w⟫_ℂ) (a b : ℂ) :
    ⟪a • x,b • y⟫_ℂ = ⟪a • z,b • w⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,h]

theorem time_transfer (hs : 0 < slope) (P : Action D A C) (a b : Γ)
    (x y : TraceSpace S.spectrum) (v : ℝ) :
    ⟪atOrigin P a (unitary _ v x),atOrigin P b y⟫_ℂ =
    ⟪atOrigin P a x,atOrigin P b (unitary _ (-v) y)⟫_ℂ := by
  let U := unitary S.spectrum v
  let V := unitary S.spectrum (-v)
  let L := atOrigin P a
  let R := atOrigin P b
  have d := integer_dense P.E.hn P.E.cut
  refine d.induction_on (p := fun z => ⟪L (U z),R y⟫_ℂ = ⟪L z,R (V y)⟫_ℂ)
    x (isClosed_eq ((L.continuous.comp U.continuous).inner continuous_const)
      (L.continuous.inner continuous_const)) ?_
  intro f
  let z := Finsupp.linearCombination ℂ (probe P.E.cut) f
  refine d.induction_on (p := fun w => ⟪L (U z),R w⟫_ℂ = ⟪L z,R (V w)⟫_ℂ)
    y (isClosed_eq (continuous_const.inner R.continuous)
      (continuous_const.inner (R.continuous.comp V.continuous))) ?_
  intro h
  have pair (i j) : ⟪L (U (probe P.E.cut i)),R (probe P.E.cut j)⟫_ℂ =
      ⟪L (probe P.E.cut i),R (V (probe P.E.cut j))⟫_ℂ := pair_time hs P a b i j v
  simp only [z,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact scale_pair (pair i j) (f i) (h j)

theorem covariance (hs : 0 < slope) (P : Action D A C) (a b : Γ)
    (x y : TraceSpace S.spectrum) (v : ℝ) :
    ⟪atOrigin P a (act v x),atOrigin P b (act v y)⟫_ℂ =
      ⟪atOrigin P a x,atOrigin P b y⟫_ℂ := by
  have h := time_transfer hs P a b x (act v y) v
  change _ = ⟪atOrigin P a x,atOrigin P b (act (-v) (act v y))⟫_ℂ at h
  rw [← composition,neg_add_cancel,identity] at h
  exact h

theorem superposition (hs : 0 < slope) (P : Action D A C) {ι : Type} [Fintype ι]
    (a : ι → Γ) (x : ι → TraceSpace S.spectrum) (v : ℝ) :
    ‖∑ i, atOrigin P (a i) (act v (x i))‖ = ‖∑ i, atOrigin P (a i) (x i)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ _ _ _,@norm_sq_eq_re_inner ℂ _ _ _]
  simp only [sum_inner,inner_sum,covariance hs P]

end CrossTime
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.superposition


import Foundations.Substitutions.WilsonTick.RavelCloverNativeIntegrated

/-! # Transport of the entire temporal Hilbert space into the common history

The extra integer-time observations separate all spectral vectors. The
isometry is constructed before any UV or all-order tail estimate. The
target is the recorded law, so no boundary component has been discarded.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


def integers (i : ℕ) : Times := ⟨(i:ℝ)+1+1,show 0 < (i:ℝ)+1+1 by positivity⟩
def times (n : ℕ) := if n%2=0 then probes (n/2) else integers (n/2)
def slot (n : ℕ) := if n%2=0 then 2*(n/2) else 2*(2*(n/2))+1

theorem slot_eq (A : History.Family g slope) (n : ℕ) :
    mixed probes (mixed integers A) (slot n) = axisTrack g slope (times n) := by
  rw [slot,times]
  split
  · exact even _ _ _
  rw [odd,even]

abbrev Space (ν : History.Law) := Lp ℂ 2 (ν : Measure History.Cube)

theorem read_mem (ν : History.Law) (i : ℕ) :
    MemLp (fun x => (History.readout ν i x : ℂ)) 2 (ν : Measure History.Cube) := by
  have c := Complex.continuous_ofReal.comp (History.readout_cont ν i)
  exact c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coordinate (ν : History.Law) (i : ℕ) : Space ν := (read_mem ν i).toLp _

theorem coordinate_inner (ν : History.Law) (i j : ℕ) :
    ⟪coordinate ν i,coordinate ν j⟫_ℂ = (History.decode ν i j : ℂ) := by
  rw [L2.inner_def,History.decode_eq,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(read_mem ν i).coeFn_toLp,(read_mem ν j).coeFn_toLp] with x a b
  unfold coordinate
  rw [a,b,RCLike.inner_apply]
  simp [mul_comm]

section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem from_gram (v : ℕ → E) (w : ℕ → H)
    (dense : Dense (LinearMap.range (Finsupp.linearCombination ℂ v) : Set E))
    (eq : ∀ i j, ⟪w i,w j⟫_ℂ = ⟪v i,v j⟫_ℂ) :
    ∃ U : E →ₗᵢ[ℂ] H, ∀ i, U (v i) = w i := by
  let V := Finsupp.linearCombination ℂ v
  let W := Finsupp.linearCombination ℂ w
  have gram (a b : ℕ →₀ ℂ) : ⟪W a,W b⟫_ℂ = ⟪V a,V b⟫_ℂ := by
    simp only [V,W,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,eq]
  have norm (a) : ‖W a‖ = ‖V a‖ := by
    have h := congrArg Complex.re (gram a a)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    have p : ‖W a‖^2 = ‖V a‖^2 := by simpa [← Complex.ofReal_pow] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp p
  obtain ⟨S,hS⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  have sect (x : V.range) : V (S x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hS x)
  let D := (W.comp S).mkContinuous 1 (fun x => by
    change ‖W (S x)‖ ≤ 1*‖x.val‖
    rw [norm,sect,one_mul])
  let U := D.extend V.range.subtypeL
  have d : DenseRange (V.range.subtypeL : V.range → E) := by
    change Dense (Set.range (fun x : V.range => (x:E)))
    exact dense.mono fun y hy => ⟨⟨y,hy⟩,rfl⟩
  have e (x : V.range) : U x.val = W (S x) :=
    D.extend_eq d isometry_subtype_coe.isUniformInducing x
  have iso (x : E) : ‖U x‖ = ‖x‖ := by
    refine d.induction_on (p := fun y => ‖U y‖ = ‖y‖) x
      (isClosed_eq U.continuous.norm continuous_norm) ?_
    intro y
    change ‖U y.val‖ = ‖y.val‖
    rw [e,norm,sect]
  have agree (x : ℕ →₀ ℂ) : U (V x) = W x := by
    have a := norm (S (V.rangeRestrict x)-x)
    rw [map_sub,map_sub,sect] at a
    change ‖W (S (V.rangeRestrict x)) - W x‖ = ‖V x-V x‖ at a
    rw [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at a
    exact (e (V.rangeRestrict x)).trans a
  refine ⟨⟨U.toLinearMap,iso⟩,fun i => ?_⟩
  change U (v i) = w i
  simpa [V,W,Finsupp.linearCombination_single] using agree (Finsupp.single i 1)

end

def states (cut : HasEnergyCutoffs ρ) (n : ℕ) : TraceSpace ρ :=
  traceState cut (times n).property

theorem state_span (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ) :
    Dense (LinearMap.range (Finsupp.linearCombination ℂ (states cut)) : Set (TraceSpace ρ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  apply probe_zero hn cut one_pos x
  intro n
  have mem : states cut (2*n+1) ∈ LinearMap.range (Finsupp.linearCombination ℂ (states cut)) :=
    ⟨Finsupp.single (2*n+1) 1,by simp [Finsupp.linearCombination_single]⟩
  have h := hx _ mem
  have eq : times (2*n+1) = integers n := by
    rw [times,if_neg (by omega),show (2*n+1)/2=n by omega]
  let u := fun t : Times => traceState cut (t := t.val) t.property
  change ⟪u (times (2*n+1)),x⟫_ℂ = 0 at h
  rw [eq] at h
  exact h

variable {S : Row g slope m o hm F}
  {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

theorem embed (hg : g.IsSimple) (hs : 0 < slope)
    (C : Coupled probes (mixed integers A) W S row base rows)
    (cut : HasEnergyCutoffs S.spectrum) :
    ∃ U : TraceSpace S.spectrum →ₗᵢ[ℂ] Space C.law,
      ∀ n, U (states cut n) = coordinate C.law (slot n+1) := by
  have spec := S.pair.spectral
  obtain ⟨_,hn,_,_,read,_⟩ := spec
  apply from_gram _ _ (state_span hn cut)
  intro i j
  have ip : 0 < (times i).val := (times i).property
  have jp : 0 < (times j).val := (times j).property
  rw [coordinate_inner]
  refine Eq.trans ?_ (traceState_gram cut ip jp).symm
  rw [← read _ (add_pos ip jp)]
  have single (n) : (mixed probes (mixed integers A) (slot n)).arity = 1 := by rw [slot_eq]
  have t := C.built.recoverable _ _ (C.built.singles _ (single i)) (C.built.singles _ (single j))
  rw [← History.decode_eq] at t
  have lim := (Complex.continuous_ofReal.tendsto _).comp
    (cross_limit hs S.pair.axial (times i) (times j))
  apply tendsto_nhds_unique t
  have step := (S.pair.axial.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (exact_cross hg hs times A i j)
  refine lim.congr' (step.mono fun a h => ?_)
  have e := h (o a.1)
  unfold History.readWord at e ⊢
  rw [even,even] at e
  rw [slot_eq,slot_eq]
  exact e.symm

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.embed


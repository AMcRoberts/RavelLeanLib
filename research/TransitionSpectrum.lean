import Foundations.Substitutions.YangMills.TransitionSpectrum
import research.JointReturnReading

/-! Exact transition weights on the realized singular packet. -/
namespace NativePisotInterface.Singular.JointSpectral
open Foundations.Substitutions.YangMills Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap Filter
open scoped Classical Topology
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (D : CompletePacket L V ℝ) [Nonempty D.NC]

open PisotSpec PisotSpec.Subst

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T)

def strength (h : ℕ → Bool) (k : ℕ) (i j : D.NC) :=
  jointWeight R h k * (modes D (velocity D) i j)^2

theorem response (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h : ℕ → Bool) (k : ℕ) (i j : D.NC) :
    strength D R h k i j =
      (gain R false false * ((masses D i - masses D j) * speedSquared D *
        modes D (offsets D) i j))^2 ∧
    (0 < strength D R h k i j ↔
      masses D i ≠ masses D j ∧ modes D (offsets D) i j ≠ 0) := by
  constructor
  · rw [strength,weight_exact R len ex,mass_entry D moving,mul_pow (gain R false false)]
  · rw [strength,mul_pos_iff_of_pos_left (weight_pos R len ex h k),sq_pos_iff,selected_iff D moving]


theorem selected_packet (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ S)
      (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      let C := SourceMassBudget.Native.packet σ β ℓ ex.le len S tr.closed
      ∃ _ : Nonempty C.NC, massGap C = 0 ∧ GroundSpectrum C ∧
       (velocity C ≠ 0 → ∃ i j : C.NC, masses C i ≠ masses C j ∧
        modes C (offsets C) i j ≠ 0 ∧ ∀ (h : ℕ → Bool) (k : ℕ),
        0 < strength C paths h k i j ∧
        strength C paths h k i j =
          (gain paths false false * ((masses C i - masses C j) * speedSquared C *
            modes C (offsets C) i j))^2) := by
  obtain ⟨S,tr,paths,actual,nc,zero,gs,_⟩ := joint_packet len ex singular
  refine ⟨S,tr,paths,actual,nc,zero,gs,?_⟩
  intro moving
  obtain ⟨i,j,ne,live⟩ := some_selected _ moving
  refine ⟨i,j,ne,live,fun h k => ?_⟩
  have both := response _ paths len ex moving h k i j
  exact ⟨both.2.mpr ⟨ne,live⟩,both.1⟩

open YangMills.Hierarchy

def frequencies (h : ℕ → Bool) (k : ℕ) (r : ℝ) :=
  ∑ ij : D.NC × D.NC, (strength D R h k ij.1 ij.2 : ℂ) *
    radial |masses D ij.1 - masses D ij.2| (r : ℂ)

def transitionTracks (h : ℕ → Bool) (k : ℕ) :=
  (Finset.univ : Finset (D.NC × D.NC)).toList.map fun ij =>
    ((strength D R h k ij.1 ij.2 : ℂ),singleTrack |masses D ij.1 - masses D ij.2|)

theorem transition_wick (moving : velocity D ≠ 0) (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    wickProfile (transitionTracks D R h k) r = frequencies D R h k r := by
  rw [wickProfile,transitionTracks,List.map_map,Finset.sum_map_toList,frequencies]
  refine Finset.sum_congr rfl fun ij _ => ?_
  dsimp only [Function.comp_apply]
  by_cases eq : masses D ij.1 = masses D ij.2
  · have z : strength D R h k ij.1 ij.2 = 0 := by
      rw [strength,mass_entry D moving,eq,sub_self,zero_mul,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    rw [z,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [track_value (abs_pos.mpr (sub_ne_zero.mpr eq)) hr]

/-- The vacuum is stationary. Each positive mode uses the same shell
kernel as the joint return reading. -/
def propagation (m r : ℝ) : ℝ :=
  if 0 < m then (radial m (r : ℂ)).re else 1

def fullTrace (h : ℕ → Bool) (k : ℕ) (r : ℝ) : ℝ :=
  let p := fun i => propagation (masses D i) r
  jointWeight R h k * interactionTrace D p p

theorem fullTrace_eq (h : ℕ → Bool) (k : ℕ) (r : ℝ) :
    fullTrace D R h k r =
      ∑ j, ∑ i, strength D R h k i j *
        (propagation (masses D i) r * propagation (masses D j) r) := by
  rw [fullTrace,trace_expansion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [strength,mul_assoc]

theorem fullTrace_pos (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (moving : velocity D ≠ 0) (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < fullTrace D R h k r := by
  obtain ⟨u,v,ne,hit⟩ := some_selected D moving
  have pos (i : D.NC) : 0 < propagation (masses D i) r := by
    unfold propagation
    split
    · exact (radial_real (by assumption) hr).2
    · exact one_pos
  have nn (i j : D.NC) : 0 ≤ strength D R h k i j *
      (propagation (masses D i) r * propagation (masses D j) r) :=
    mul_nonneg (mul_nonneg (weight_pos R len ex h k).le (sq_nonneg _)) (mul_pos (pos i) (pos j)).le
  rw [fullTrace_eq]
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => nn i j)
    ⟨v,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun i _ => nn i v) ⟨u,Finset.mem_univ _,
    mul_pos ((response D R len ex moving h k u v).2.mpr ⟨ne,hit⟩) (mul_pos (pos u) (pos v))⟩

/-- Composing two spectral propagators retains the two component masses. -/
def doubleTrack (a b : ℝ) : Track :=
  if 0 < a then
    if 0 < b then ⟨2,![singleMode a,singleMode b]⟩ else singleTrack a
  else if 0 < b then singleTrack b else ⟨0,Fin.elim0⟩

def trackIntegral (t : Track) (r : ℝ) :=
  ∏ i, ∫ p : YangMills.Space, (t.modes i).kernel r p

theorem one_mode (a : ℝ) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    (∫ p : YangMills.Space, (singleMode a).kernel r p) = propagation a r := by
  rw [propagation,if_pos ha,(radial_real ha hr).1,Complex.ofReal_re]
  simp only [singleMode,Mode.kernel,Real.coe_toNNReal a ha.le,pow_zero,mul_one,E]

theorem two_modes (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    trackIntegral (doubleTrack a b) r = propagation a r * propagation b r := by
  unfold doubleTrack
  split
  · rename_i ha
    split
    · rename_i hb
      change (∏ i : Fin 2, ∫ p : YangMills.Space, (![singleMode a,singleMode b] i).kernel r p) = _
      rw [Fin.prod_univ_two]
      exact congrArg₂ (· * ·) (one_mode a ha hr) (one_mode b hb hr)
    · rename_i hb
      change (∏ _i : Fin 1, ∫ p : YangMills.Space, (singleMode a).kernel r p) = _
      rw [Fin.prod_univ_one,one_mode a ha hr,show propagation b r = 1 from if_neg hb,mul_one]
  · rename_i ha
    split
    · rename_i hb
      change (∏ _i : Fin 1, ∫ p : YangMills.Space, (singleMode b).kernel r p) = _
      rw [Fin.prod_univ_one,one_mode b hb hr,show propagation a r = 1 from if_neg ha,one_mul]
    · rename_i hb
      rw [show propagation a r = 1 from if_neg ha,show propagation b r = 1 from if_neg hb,one_mul]
      exact Finset.prod_of_isEmpty _

def fullTracks (h : ℕ → Bool) (k : ℕ) :=
  (Finset.univ : Finset (D.NC × D.NC)).toList.map fun ji =>
    ((strength D R h k ji.2 ji.1 : ℂ),doubleTrack (masses D ji.2) (masses D ji.1))

theorem fullTrace_wick (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    wickProfile (fullTracks D R h k) r = (fullTrace D R h k r : ℂ) := by
  rw [wickProfile,fullTracks,List.map_map,Finset.sum_map_toList,Fintype.sum_prod_type,fullTrace_eq,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * (↑(trackIntegral (doubleTrack (masses D i) (masses D j)) r) : ℂ) = _
  rw [two_modes _ _ hr,Complex.ofReal_mul (strength D R h k i j)]

theorem fullTrace_excluded (h : ℕ → Bool) (k : ℕ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (same : ∀ᶠ r : ℝ in 𝓝[>] 0, P.traceTwo r = (fullTrace D R h k r : ℂ)) :
    ¬ P.Properties order := by
  intro props
  apply props.nonfree.excludes (fullTracks D R h k)
  filter_upwards [same,self_mem_nhdsWithin] with r e hr
  exact e.trans (fullTrace_wick D R h k hr).symm

open Foundations.Substitutions.YangMills.Spectral

def line (a : ℝ) (z : ℂ) := if 0 < a then radial a z else 1

theorem line_at {r : ℝ} (hr : 0 < r) (a : ℝ) :
    line a (r : ℂ) = (propagation a r : ℂ) := by
  unfold line propagation
  split
  · rename_i ha
    rw [(radial_real ha hr).1,Complex.ofReal_re]
  · exact Complex.ofReal_one.symm

def orderedTrace (h : ℕ → Bool) (k : ℕ) (x y : Momentum) :=
  let z := Complex.sqrt (interval x y)
  ∑ j, ∑ i, (strength D R h k i j : ℂ) *
    (line (masses D i) z * line (masses D j) z)

theorem ordered_frame (h : ℕ → Bool) (k : ℕ) (g : Motion) (p q y : Momentum) :
    let M := g.frame.val.val
    orderedTrace D R h k ((M p + g.shift) - (M q + g.shift)) (M y) =
      orderedTrace D R h k (p-q) y := by
  intro M
  have sq (v : Momentum) : square (M v) = square v := (preserved g.frame v).1
  rw [add_sub_add_right_eq_sub,← map_sub,orderedTrace,orderedTrace,interval,interval,
    ← map_add,sq,sq,sq]

theorem line_boundary (x : Momentum) (sp : square x < 0) (a : ℝ) :
    Tendsto (fun y => line a (Complex.sqrt (interval x y))) (𝓝 0)
      (𝓝 (propagation a (Real.sqrt (-square x)) : ℂ)) := by
  let r := Real.sqrt (-square x)
  have pos := neg_pos.mpr sp
  have hr : 0 < r := Real.sqrt_pos.mpr pos
  have root := interval_limit sp
  rw [← line_at hr]
  unfold line
  by_cases ha : 0 < a
  · simp only [if_pos ha]
    exact (radial_cont ha (z := r) hr).tendsto.comp root
  · simp only [if_neg ha]
    exact tendsto_const_nhds

theorem ordered_limit (h : ℕ → Bool) (k : ℕ) (x : Momentum) (sp : square x < 0) :
    Tendsto (orderedTrace D R h k x) (𝓝 0)
      (𝓝 (fullTrace D R h k (Real.sqrt (-square x)) : ℂ)) := by
  rw [fullTrace_eq]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  unfold orderedTrace
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
  exact tendsto_const_nhds.mul ((line_boundary x sp _).mul (line_boundary x sp _))

theorem ordered_exchange (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h h' : ℕ → Bool) (k l : ℕ) (x : Momentum) (sp : square x < 0) :
    Tendsto (fun y => orderedTrace D R h k x y - orderedTrace D R h' l (-x) y)
      (𝓝 0) (𝓝 0) := by
  have nx : square (-x) = square x := by
    rw [square,square,show energy (-x) = -energy x from rfl,
      show space (-x) = -space x from rfl,neg_sq,norm_neg]
  have b := (ordered_limit D R h k x sp).sub
    (ordered_limit D R h' l (-x) (nx.trans_lt sp))
  have eq (r : ℝ) : fullTrace D R h' l r = fullTrace D R h k r := by
    simp only [fullTrace,weight_exact R len ex]
  rw [nx,eq,sub_self] at b
  exact b

theorem ordered_axis (h : ℕ → Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    orderedTrace D R h k 0 (timeStep r) = (fullTrace D R h k r : ℂ) := by
  rw [orderedTrace,interval_axis hr,fullTrace_eq]
  simp only [line_at hr,Complex.ofReal_sum,Complex.ofReal_mul]

theorem operator_packet (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ S) (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      let C := SourceMassBudget.Native.packet σ β ℓ ex.le len S tr.closed
      ∃ _ : Nonempty C.NC, massGap C = 0 ∧ GroundSpectrum C ∧
        ∀ (h : ℕ → Bool) (k : ℕ),
          (∀ side j, k ≤ j → AdelicSadic.residue σ.mat k (counts σ side (walk paths h j)) =
            AdelicSadic.read σ.mat k (address paths h side)) ∧
          (∀ h' l x, square x < 0 →
            Tendsto (fun y => orderedTrace C paths h k x y - orderedTrace C paths h' l (-x) y)
              (𝓝 0) (𝓝 0)) ∧
          (∀ r : ℝ, 0 < r →
            orderedTrace C paths h k 0 (timeStep r) = wickProfile (fullTracks C paths h k) r ∧
            (velocity C ≠ 0 → 0 < fullTrace C paths h k r)) := by
  obtain ⟨S,tr,paths,real,nc,zero,gs,read⟩ := joint_packet len ex singular
  refine ⟨S,tr,paths,real,nc,zero,gs,?_⟩
  intro h k
  refine ⟨(read h k).1,fun h' l x => ordered_exchange _ paths len ex h h' k l x,?_⟩
  intro r hr
  rw [ordered_axis _ paths h k hr,fullTrace_wick _ paths h k hr]
  exact ⟨rfl,fun moving => fullTrace_pos _ paths len ex moving h k hr⟩

/-- A finite trace continuous at zero cannot have the public positive
short-distance coefficient, even for a propagator mixing all modes. -/
theorem continuous_trace_limit {f : ℝ → ℂ} (hf : ContinuousAt f 0) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt (fun r : ℝ => (r^6 * (r * Real.log r)^2) • f r) 0 :=
    ((continuous_id.pow 6).mul (Real.continuous_mul_log.pow 2)).continuousAt.smul hf
  have eq : (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) =
      fun r => (r^6 * (r * Real.log r)^2) • f r := by
    funext r
    rw [Real.log_inv,neg_sq,mul_pow,← mul_assoc,← pow_add]
  rw [eq]
  simpa using c.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto

/-- Arbitrary continuous matrix mixing on the original packet. No simultaneous
diagonalization of the two propagators is used here. -/
def mixedTrace (h : ℕ → Bool) (k : ℕ)
    (B C : ℝ → Matrix D.NC D.NC ℝ) (r : ℝ) : ℂ :=
  ↑(jointWeight R h k * Matrix.trace ((velocity D).transpose * (B r * velocity D * C r)))

omit [Nonempty D.NC] in
theorem mixedTrace_limit (h : ℕ → Bool) (k : ℕ)
    (B C : ℝ → Matrix D.NC D.NC ℝ) (b : Continuous B) (c : Continuous C) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • mixedTrace D R h k B C r)
      (𝓝[>] 0) (𝓝 0) := by
  have cont : Continuous (mixedTrace D R h k B C) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.matrix_mul ((b.matrix_mul continuous_const).matrix_mul c)).matrix_trace)
  exact continuous_trace_limit cont.continuousAt

omit [Nonempty D.NC] in
theorem mixedTrace_excluded (h : ℕ → Bool) (k : ℕ)
    (B C : ℝ → Matrix D.NC D.NC ℝ) (b : Continuous B) (c : Continuous C)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (same : P.traceTwo =ᶠ[𝓝[>] 0] mixedTrace D R h k B C) :
    ¬ P.Properties order := by
  intro props
  have lim := (mixedTrace_limit D R h k B C b c).congr'
    (show (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • mixedTrace D R h k B C r) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • P.traceTwo r) from
        same.mono fun r e => congrArg ((r^8 * (Real.log r⁻¹)^2) • ·) e.symm)
  exact Complex.ofReal_ne_zero.mpr props.nonfree.amplitudePositive.ne'
    (tendsto_nhds_unique props.nonfree.shortDistance lim)

theorem operator_test_exchange (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h h' : ℕ → Bool) (k l : ℕ) (f g : YangMills.TestFunction)
    (sep : YangMills.FieldSystem.SpacelikeSeparated f g) (x y : Momentum) :
    Tendsto (fun u : Momentum => f x * g y * orderedTrace D R h k (x-y) u -
      g y * f x * orderedTrace D R h' l (y-x) u) (𝓝 0) (𝓝 0) := by
  by_cases fx : f x = 0
  · simp only [fx,zero_mul,mul_zero,sub_self]; exact tendsto_const_nhds
  by_cases gy : g y = 0
  · simp only [gy,zero_mul,mul_zero,sub_self]; exact tendsto_const_nhds
  have sp : square (x-y) < 0 := sep x (subset_tsupport f fx) y (subset_tsupport g gy)
  have b := (ordered_exchange D R len ex h h' k l _ sp).const_mul (f x * g y)
  simp only [neg_sub,mul_sub,mul_zero] at b
  rwa [mul_comm (g y) (f x)]

end
end NativePisotInterface.Singular.JointSpectral
#print axioms NativePisotInterface.Singular.JointSpectral.selected_packet
#print axioms NativePisotInterface.Singular.JointSpectral.transition_wick
#print axioms NativePisotInterface.Singular.JointSpectral.operator_packet
#print axioms NativePisotInterface.Singular.JointSpectral.ordered_frame
#print axioms NativePisotInterface.Singular.JointSpectral.fullTrace_excluded
#print axioms NativePisotInterface.Singular.JointSpectral.continuous_trace_limit
#print axioms NativePisotInterface.Singular.JointSpectral.mixedTrace_excluded

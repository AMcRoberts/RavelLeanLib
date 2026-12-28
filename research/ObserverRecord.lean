import research.SharedInteraction

/-! A record on one two-sided thread. Each encounter carries the two
actual prefix readings and their signed changes. The event index is
retained separately from the length of a local exposure. -/
namespace NativePisotInterface.Singular
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic
open JointSpectral JointSpectral.Observer MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (w : Thread)

def elapsedCut (t : ℤ) (k : ℕ) (s : Bool) :=
  duration ℓ (counts σ s (walk R (past w t) k))

/-- Subtract the inherited prefix at the dilation of the actual return. -/
def actual (t : ℤ) (k : ℕ) (s : Bool) :=
  elapsedCut R w (t+1) (k+1) s - β^R.depth * elapsedCut R w t k s

theorem actual_read (len : σ.LengthVec β ℓ) (t : ℤ) (k : ℕ) (s : Bool) :
    actual R w t k s = duration ℓ (counts σ s (R.path (w t))) := by
  rw [actual,elapsedCut,elapsedCut,extend_record,counts_append,duration_add,
    duration_power len,R.size,add_sub_cancel_left]

theorem finite_read (t : ℤ) (s : Bool) :
    address R (past w (t+1)) s = act σ.mat R.depth (address R (past w t) s) +
      AdelicSadic.diagonal σ.mat (counts σ s (R.path (w t))) := by
  apply internal_ext
  intro k
  change residue σ.mat k (counts σ s (walk R (past w (t+1)) k)) = _
  rw [← coherent_read R (past w (t+1)) s (Nat.le_succ k),extend_record,counts_append,
    R.size,map_add,map_add,read_act,read_diag]
  rfl

theorem joint_update (len : σ.LengthVec β ℓ) (t : ℤ) (s : Bool) :
    let v := counts σ s (R.path (w t))
    (∀ k, actual R w t k s = duration ℓ v) ∧
    address R (past w (t+1)) s - act σ.mat R.depth (address R (past w t) s) =
      AdelicSadic.diagonal σ.mat v := by
  refine ⟨fun k => actual_read R w len t k s,?_⟩
  rw [finite_read,add_sub_cancel_left]

def changeAt (t : ℤ) (k : ℕ) (s : Bool) :=
  actual R w t k s - actual R w (t-1) k s

theorem signed_change (len : σ.LengthVec β ℓ) (t : ℤ) (k : ℕ) (s : Bool) :
    changeAt R w t k s =
      if w t = w (t-1) then 0 else gain R (w t) false := by
  rw [changeAt,actual_read R w len,actual_read R w len]
  by_cases e : w t = w (t-1)
  · rw [if_pos e,e,sub_self]
  · have b : w (t-1) = !(w t) := by
      cases ht : w t <;> cases hp : w (t-1) <;> first | rfl | exact False.elim (e (ht.trans hp.symm))
    rw [if_neg e,b]
    cases s
    · rfl
    · exact (gain_pair R len (w t)).2

theorem actual_identifies (len : σ.LengthVec β ℓ) (u : Thread) (t : ℤ) (k : ℕ) :
    actual R w t k false = actual R u t k false ↔ w t = u t := by
  rw [actual_read R w len,actual_read R u len]
  have sep := (gain_pair R len false).1
  unfold gain at sep
  have ne := sub_ne_zero.mp sep
  cases hw : w t <;> cases hu : u t <;> simp only [Bool.not_false] at ne <;>
    simp [ne,ne.symm]

abbrev Reading := ℤ × ℝ × ℝ × ℝ × ℝ

def markAt (k : ℕ) (t : ℤ) : Reading :=
  (t,actual R w t k false,actual R w t k true,changeAt R w t k false,changeAt R w t k true)

def exposureAt (k : ℕ) (t : ℤ) := radius R (past w (t+1)) k

/-- A positive measure with signed marks. There is only one realization
in this sum, and every term is an interaction on that realization. -/
def logMeasure (k : ℕ) : Measure Reading :=
  Measure.sum fun t => ENNReal.ofReal (exposureAt R w k t) • Measure.dirac (markAt R w k t)

theorem log_atom (k : ℕ) (p : Reading) :
    logMeasure R w k {p} =
      if markAt R w k p.1 = p then ENNReal.ofReal (exposureAt R w k p.1) else 0 := by
  rw [logMeasure,Measure.sum_apply _ (measurableSet_singleton p),tsum_eq_single p.1]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton p)]
    split
    · next e => rw [Set.indicator_of_mem (show markAt R w k p.1 ∈ ({p} : Set Reading) from e),Pi.one_apply,mul_one]
    · next e => rw [Set.indicator_of_notMem (show markAt R w k p.1 ∉ ({p} : Set Reading) from e),mul_zero]
  · intro t ne
    have off : markAt R w k t ∉ ({p} : Set Reading) := fun e => ne (congrArg Prod.fst e)
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton p),
      Set.indicator_of_notMem off,mul_zero]

theorem log_faithful (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
    (k : ℕ) : Function.Injective (fun v => logMeasure R v k) := by
  intro u v same
  funext t
  let p := markAt R u k t
  have eq := congrArg (fun μ : Measure Reading => μ {p}) same
  change logMeasure R u k {p} = logMeasure R v k {p} at eq
  rw [log_atom,log_atom,if_pos (show markAt R u k p.1 = p from rfl)] at eq
  have pos : 0 < exposureAt R u k p.1 := by
    unfold exposureAt radius
    rw [span_time R len]
    exact duration_pos R _ len ex tr
  have mark : markAt R v k t = p := by
    by_contra ne
    rw [if_neg (show markAt R v k p.1 ≠ p from ne)] at eq
    exact (ENNReal.ofReal_pos.mpr pos).ne' eq
  exact (actual_identifies R u len v t k).mp
    (congrArg (fun a : Reading => a.2.1) mark.symm)


theorem recover_history (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
    (u : Thread) (k : ℕ) (eq : logMeasure R w k = logMeasure R u k) (t : ℤ) (s : Bool) :
    address R (past w t) s = address R (past u t) s ∧
    ∀ d, elapsedCut R w t d s = elapsedCut R u t d s := by
  have same := log_faithful R len ex tr k eq
  subst u
  exact ⟨rfl,fun _ => rfl⟩

/-- This signed calibration uses the two possible cut lengths of the rule
as the scale. The only measured value is the actual event. -/
def orientation (t : ℤ) (k : ℕ) :=
  (2 * actual R w t k false -
    (duration ℓ (counts σ false (R.path false)) + duration ℓ (counts σ false (R.path true)))) /
    gain R false false

theorem orientation_read (len : σ.LengthVec β ℓ) (t : ℤ) (k : ℕ) :
    orientation R w t k = if w t then -1 else 1 := by
  have nz := (gain_pair R len false).1
  rw [orientation,actual_read R w len,div_eq_iff nz]
  unfold gain
  cases w t <;> simp only [Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> ring

theorem signed_pair (len : σ.LengthVec β ℓ) (t u : ℤ) (k : ℕ) :
    orientation R w t k * orientation R w u k = if w t = w u then 1 else -1 := by
  rw [orientation_read R w len,orientation_read R w len]
  cases w t <;> cases w u <;> simp

/-- Child multiplicities include every visit of the ordered trap sweep. -/
theorem counted (v : List (Overlap n)) (inside : ∀ o ∈ v, o ∈ T) :
    ∑ j ∈ T, (v.count j : ℝ) * ovLen ℓ j = (v.map (ovLen ℓ)).sum := by
  induction v with
  | nil => simp
  | cons o v ih =>
    have mem := inside o List.mem_cons_self
    have rest := ih (fun _ a => inside _ (List.mem_cons_of_mem _ a))
    simp only [List.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib,rest,
      List.map_cons,List.sum_cons]
    rw [add_comm]
    apply congrArg (· + (v.map (ovLen ℓ)).sum)
    simp [apply_ite Nat.cast,ite_mul,mem]

open Ravel.LevelCarrier

def returnGeometry (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T) :
    Geometry Bool (Overlap n) ℝ where
  A _ := Finset.univ
  X _ := T
  m _ := ovLen ℓ
  N _ _ o j := (population σ β ℓ o R.depth).count j
  β _ _ := β ^ R.depth
  e _ _ _ := 0
  m_pos _ _ ho := ovLen_pos len.1 (tr.overlap _ ho)
  β_pos _ _ _ := pow_pos (zero_lt_one.trans ex) _
  e_nonneg _ _ _ _ _ := le_rfl
  partition _ _ _ o ho := by
    rw [add_zero,counted _ (population_mem len ex tr ho R.depth),exposure len ex tr ho R.depth]

variable (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
local notation "G" => returnGeometry R len ex tr

def recent (t : ℤ) (k : ℕ) := List.ofFn fun j : Fin k => past w t j.val

theorem legal_recent (t : ℤ) (k : ℕ) : recent w t k ∈ (G).level k := by
  have all (l : List Bool) : (G).Adm l := by
    induction l with
    | nil => trivial
    | cons a l ih => exact ⟨ih,Finset.mem_univ _⟩
  exact ((G).mem_level k _).mpr ⟨all _,List.length_ofFn⟩

def realized (t : ℤ) (k : ℕ) : (G).Sampling k where
  weight a := if a = ⟨recent w t k,legal_recent R w len ex tr t k⟩ then 1 else 0
  nonneg _ := by split; exacts [zero_le_one,le_rfl]
  total := by simp


end
end NativePisotInterface.Singular

namespace Ravel.LevelCarrier.Geometry
open NativePisotInterface.Singular.JointSpectral NativePisotInterface.Singular.JointSpectral.Observer
open Filter
open scoped Topology Classical
noncomputable section
variable {D S : Type} [DecidableEq D] [DecidableEq S] (G : Geometry D S ℝ)
    (k : ℕ) (i : G.X [])
local notation "Occ" => G.Occurrences k i
local notation "Idx" => Option Occ

def oriented (law : G.Sampling k) (sign : Occ → ℝ) : Idx → ℝ
  | none => 0
  | some a => sign a * G.clockInput k i law (some a)

theorem signed_flux (law : G.Sampling k) (sign : Occ → ℝ) (a : Occ) :
    G.flux k i (G.oriented k i law sign) a = sign a * (law.weight a.1 * G.clockTime k i a) := by
  rw [← G.clock_flux,flux,flux,oriented,oriented,clockInput,sub_zero,sub_zero,mul_left_comm]

theorem signed_power (law : G.Sampling k) (sign : Occ → ℝ) (unit : ∀ a, sign a ^ 2 = 1) :
    G.power k i (G.oriented k i law sign) = G.power k i (G.clockInput k i law) := by
  unfold power
  simp only [signed_flux,clock_flux,mul_pow,unit,one_mul]

def crossTrace (x y mass : Idx → ℝ) (r : ℝ) :=
  ∑ b, ∑ a, G.spectralCurrent k i x a b * G.spectralCurrent k i y a b *
    (propagation (mass a) r * propagation (mass b) r)

theorem cross_diagonal (x mass : Idx → ℝ) (r : ℝ) :
    G.crossTrace k i x x mass r = G.sharedTrace k i x mass r := by
  simp only [crossTrace,sharedTrace,sq]

theorem cross_control (x y mass : Idx → ℝ) {r : ℝ} (hr : 0 < r) (small : r ≤ 1) :
    |G.crossTrace k i x y mass r| ≤
      G.sharedTrace k i x mass r + G.sharedTrace k i y mass r := by
  have prod (u v : ℝ) : |u * v| ≤ u^2 + v^2 := by
    rw [abs_mul]
    rcases le_total |u| |v| with h|h
    · apply le_trans (mul_le_mul_of_nonneg_right h (abs_nonneg v))
      rw [← sq,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg u)
    · apply le_trans (mul_le_mul_of_nonneg_left h (abs_nonneg u))
      rw [← sq,sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg v)
  have pos (a : Idx) : 0 < propagation (mass a) r :=
    pos_of_mul_pos_right (shell_uniform (mass a) hr small).1 (sq_nonneg _)
  unfold crossTrace sharedTrace
  rw [← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  have nonneg := (mul_pos (pos a) (pos b)).le
  rw [abs_mul,abs_of_nonneg nonneg,← add_mul]
  exact mul_le_mul_of_nonneg_right (prod _ _) nonneg

theorem cross_limit (d : ℕ → ℕ)
    (x y mass : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (first : ∀ m, G.power (d m) i (x m) ≤ 2 * (G.m [] i.val)^2)
    (second : ∀ m, G.power (d m) i (y m) ≤ 2 * (G.m [] i.val)^2)
    (r : ℕ → ℝ) (small : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun m => scale (r m) * G.crossTrace (d m) i (x m) (y m) (mass m) (r m))
      atTop (𝓝 0) := by
  have upper := (G.weighted_level_limit i d x first mass r small).add
    (G.weighted_level_limit i d y second mass r small)
  rw [zero_add] at upper
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  obtain ⟨lim,live⟩ := tendsto_nhdsWithin_iff.mp small
  filter_upwards [lim.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),live] with m lt pos
  have nn : 0 ≤ scale (r m) := by rw [scale_eq]; exact sq_nonneg _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg nn,← mul_add]
  exact mul_le_mul_of_nonneg_left (G.cross_control _ i _ _ _ pos lt.le) nn
end
end Ravel.LevelCarrier.Geometry

namespace NativePisotInterface.Singular
open PisotSpec PisotSpec.Subst JointSpectral JointSpectral.Observer MeasureTheory Filter
open Foundations.Substitutions.YangMills.Spectral Matrix
open scoped Topology Classical ENNReal
noncomputable section
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (w : Thread)
    (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
local notation "G" => returnGeometry R len ex tr
def startingVertex : (G).X [] := ⟨R.root,R.mem⟩
local notation "I₀" => startingVertex R len ex tr

def observedInput (t : ℤ) (k : ℕ) :=
  (G).oriented k I₀ (realized R w len ex tr (t+1) k)
    (fun _ => orientation R w t k)

theorem observed_flux (t : ℤ) (k : ℕ) (a : (G).Occurrences k I₀) :
    (G).flux k I₀ (observedInput R w len ex tr t k) a =
      if a.1.val = recent w (t+1) k then
        orientation R w t k * (G).clockTime k I₀ a else 0 := by
  rw [observedInput,Ravel.LevelCarrier.Geometry.signed_flux]
  simp only [realized,Subtype.ext_iff]
  split <;> simp

theorem event_atom (t : ℤ) (k : ℕ) :
    logMeasure R w k {markAt R w k t} = ENNReal.ofReal (exposureAt R w k t) := by
  rw [log_atom,if_pos (show markAt R w k (markAt R w k t).1 = markAt R w k t from rfl)]
  rfl

theorem observed_budget (t : ℤ) (k : ℕ) :
    (G).power k I₀ (observedInput R w len ex tr t k) ≤ 2 * (G).m [] R.root ^ 2 := by
  unfold observedInput
  have norm : orientation R w t k ^ 2 = 1 := by
    rw [orientation_read R w len]
    split <;> simp
  rw [Ravel.LevelCarrier.Geometry.signed_power _ _ _ _ _ (fun _ => norm)]
  exact (G).exposure_power k I₀ _

theorem observed_locality (t : ℤ) (k : ℕ) (g : Motion)
    (v : EuclideanSpace ℂ (Option ((G).Occurrences k I₀))) :
    ((G).sharedSystem k I₀ ((G).site k I₀ g) (observedInput R w len ex tr t k) v).LocalCommutativity :=
  (G).clock_locality k I₀ g _ v

def observedPair (t u : ℤ) (k : ℕ) (mass : Option ((G).Occurrences k I₀) → ℝ) :=
  (G).crossTrace k I₀ (observedInput R w len ex tr t k) (observedInput R w len ex tr u k)
    mass (exposureAt R w k t)

theorem signed_limit (t : ℤ) (u : ℕ → ℤ)
    (mass : ∀ k, Option ((G).Occurrences k I₀) → ℝ) :
    Tendsto (fun k => scale (exposureAt R w k t) *
      observedPair R w len ex tr t (u k) k (mass k)) atTop (𝓝 0) := by
  exact (G).cross_limit I₀ (fun k => k)
    (fun k => observedInput R w len ex tr t k)
    (fun k => observedInput R w len ex tr (u k) k) mass
    (observed_budget R w len ex tr t) (fun k => observed_budget R w len ex tr (u k) k)
    (fun k => exposureAt R w k t) (radius_limit R len ex tr (past w (t+1)))

theorem signed_hierarchy (t : ℤ) (u : ℕ → ℤ)
    (mass : ∀ k, Option ((G).Occurrences k I₀) → ℝ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ k in atTop, observedPair R w len ex tr t (u k) k (mass k) <
      (P.traceTwo (exposureAt R w k t)).re := by
  intro props
  let c := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have hp : 0 < c := props.nonfree.amplitudePositive
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  filter_upwards [(signed_limit R w len ex tr t u mass).eventually (gt_mem_nhds (half_pos hp)),
    (lim.comp (radius_limit R len ex tr (past w (t+1)))).eventually
      (lt_mem_nhds (half_lt_self hp))] with k low high
  have hi : c/2 < (scale (exposureAt R w k t) • P.traceTwo (exposureAt R w k t)).re := high
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hi
  exact lt_of_mul_lt_mul_left (low.trans hi) (by rw [scale_eq]; exact sq_nonneg _)



/-- A single response system. Only the test label changes when
the realized encounter changes. -/
def baseInput (k : ℕ) : Option ((G).Occurrences k I₀) → ℝ
  | none => 0
  | some a => 1 / (G).B a.1.val

def eventLabel (t : ℤ) (k : ℕ) (a : (G).Occurrences k I₀) : ℂ :=
  if a.1.val = recent w (t+1) k then ↑(orientation R w t k) else 0

theorem event_flux (t : ℤ) (k : ℕ) (a : (G).Occurrences k I₀) :
    (↑((G).flux k I₀ (baseInput R len ex tr k) a) : ℂ) * eventLabel R w len ex tr t k a =
      ↑((G).flux k I₀ (observedInput R w len ex tr t k) a) := by
  rw [observed_flux,eventLabel]
  have e : (G).flux k I₀ (baseInput R len ex tr k) a = (G).clockTime k I₀ a := by
    rw [Ravel.LevelCarrier.Geometry.flux,baseInput,baseInput,sub_zero,← mul_div_assoc,mul_one]
    rfl
  rw [e]
  split
  · rw [Complex.ofReal_mul,mul_comm]
  · rw [mul_zero,Complex.ofReal_zero]

theorem event_operator (t : ℤ) (k : ℕ) (g : Motion) (f : YangMills.TestFunction) :
    let p := (G).site k I₀ g
    (G).insertion k I₀ p (baseInput R len ex tr k) (eventLabel R w len ex tr t k) f =
      (G).insertion k I₀ p (observedInput R w len ex tr t k) (fun _ => 1) f := by
  intro p
  unfold Ravel.LevelCarrier.Geometry.insertion
  apply congrArg ((G).exchange k I₀)
  funext a
  rw [mul_assoc Complex.I,event_flux,mul_one]

theorem joint_locality (t u : ℤ) (k : ℕ) (g : Motion)
    (f q : YangMills.TestFunction) (sep : YangMills.FieldSystem.SpacelikeSeparated f q) :
    let p := (G).site k I₀ g
    Commute ((G).insertion k I₀ p (observedInput R w len ex tr t k) (fun _ => 1) f)
      ((G).insertion k I₀ p (observedInput R w len ex tr u k) (fun _ => 1) q) := by
  intro p
  have ht := event_operator R w len ex tr t k g f
  have hu := event_operator R w len ex tr u k g q
  dsimp only at ht hu
  unfold p
  rw [← ht,← hu]
  have localLaw := (G).clock_locality k I₀ g (baseInput R len ex tr k) 0
  have support := ((G).operator_locality _ _ _ _ _).mp localLaw
  exact ((G).matrix_locality _ _ _ _).mpr support _ _ _ _ sep

theorem ground_at_all_levels (k : ℕ) :
    (G).sharedH k I₀ *ᵥ (fun _ => 1) = 0 := by
  have loss (l : List Bool) : (G).defect l R.root = 0 := by
    induction l with
    | nil => exact (G).defect_root R.mem
    | cons a l ih =>
      rw [(G).defect_cons l (a := a) (Finset.mem_univ _),ih,mul_zero,zero_add]
      exact Finset.sum_eq_zero fun _ _ => mul_zero _
  apply ((G).kernel_identity _ _ _).mpr
  refine ⟨fun _ => rfl,?_⟩
  rw [mul_one,Ravel.LevelCarrier.Geometry.capacity,Matrix.diagonal_apply_eq]
  exact Finset.sum_eq_zero fun l _ => loss l

theorem one_record (t : ℤ) (k : ℕ) :
    0 < logMeasure R w k {markAt R w k t} ∧
    (∀ s, ∀ j, actual R w t j s = duration ℓ (counts σ s (R.path (w t))) ∧
      address R (past w (t+1)) s - AdelicSadic.act σ.mat R.depth (address R (past w t) s) =
        AdelicSadic.diagonal σ.mat (counts σ s (R.path (w t)))) ∧
    (G).sharedH k I₀ *ᵥ (fun _ => 1) = 0 ∧
    ∀ u g f q, YangMills.FieldSystem.SpacelikeSeparated f q →
      let p := (G).site k I₀ g
      Commute ((G).insertion k I₀ p (observedInput R w len ex tr t k) (fun _ => 1) f)
        ((G).insertion k I₀ p (observedInput R w len ex tr u k) (fun _ => 1) q) := by
  refine ⟨?_,fun s j => ⟨actual_read R w len t j s,(joint_update R w len t s).2⟩,
    ground_at_all_levels R len ex tr k,fun u => joint_locality R w len ex tr t u k⟩
  rw [event_atom,ENNReal.ofReal_pos,exposureAt,radius,span_time R len]
  exact duration_pos R _ len ex tr

end
end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.log_faithful
#print axioms NativePisotInterface.Singular.recover_history
#print axioms NativePisotInterface.Singular.signed_pair
#print axioms NativePisotInterface.Singular.event_operator
#print axioms NativePisotInterface.Singular.one_record
#print axioms NativePisotInterface.Singular.signed_hierarchy

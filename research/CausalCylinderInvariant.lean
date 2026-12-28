import research.CausalCylinderSpacetime
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


open Foundations.Substitutions.YangMills.Spectral (projection)
local notation "E" => CrossTime.sectorSpace B

def fixed : Submodule ℂ E where
  carrier := {x | ∀ a t, Q.op a t x = x}
  zero_mem' a t := map_zero _
  add_mem' := by
    intro x y hx hy a t
    rw [map_add,hx a t,hy a t]
  smul_mem' := by
    intro c x hx a t
    rw [map_smul,hx a t]

theorem fixed_closed : IsClosed (fixed B Q : Set E) := by
  change IsClosed {x : E | ∀ a t, Q.op a t x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun t =>
    isClosed_eq (Q.op a t).continuous continuous_id

instance fixedComplete : CompleteSpace (fixed B Q) := (fixed_closed B Q).completeSpace_coe

local instance fixedProj : (fixed B Q).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

def ground : E := (fixed B Q).starProjection (points B 0)

theorem ground_fixed : ground B Q ∈ fixed B Q :=
  Submodule.starProjection_apply_mem _ _

theorem fixed_extends (x : E) (h : x ∈ fixed B Q) : x ∈ sector (native B Q) := by
  let f : BoundedContinuousFunction Spacetime E := BoundedContinuousFunction.const _ x
  refine ⟨⟨f,?_⟩,rfl⟩
  exact fun a t => (h a t).symm

theorem zero_probe (i j : ℕ) :
    projection S.spectrum {0} (CrossTime.probe B.E.cut i) =
      projection S.spectrum {0} (CrossTime.probe B.E.cut j) := by
  have h := measurableSet_singleton (0 : ℝ)
  apply Lp.ext
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read S.spectrum h
      (CrossTime.probe B.E.cut i),Foundations.Substitutions.YangMills.Spectral.read S.spectrum h
      (CrossTime.probe B.E.cut j),traceState_ae B.E.cut
      (show 0 < (i:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos),
    traceState_ae B.E.cut
      (show 0 < (j:ℝ)+1+1 from add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos)]
    with e hi hj ri rj
  rw [hi,hj]
  by_cases he : e ∈ ({0} : Set ℝ)
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
    unfold CrossTime.probe
    rw [ri,rj,Set.mem_singleton_iff.mp he]
    simp only [timeFactor,mul_zero]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he]

variable (hs : 0 < slope)
include hs in
theorem fixed_inner (x : E) (h : x ∈ fixed B Q) (a : Moves) (i : ℕ) :
    ⟪x,includeAt B a (CrossTime.probe B.E.cut i)⟫_ℂ =
      ⟪x,includeAt B 0 (CrossTime.probe B.E.cut 0)⟫_ℂ := by
  have proj := (Energy.stationary_projection B hs Q x).mp (fun t => h 0 t)
  have atZero (j : ℕ) :
      ⟪x,includeAt B 0 (CrossTime.probe B.E.cut j)⟫_ℂ =
      ⟪x,includeAt B 0 (projection S.spectrum {0} (CrossTime.probe B.E.cut j))⟫_ℂ := by
    let : (discarded B {0})ᗮ.HasOrthogonalProjection := complementProjection B {0}
    have symm := Submodule.inner_starProjection_left_eq_right (discarded B {0})ᗮ x
      (includeAt B 0 (CrossTime.probe B.E.cut j))
    change ⟪band B {0} x,_⟫_ℂ = ⟪x,band B {0} _⟫_ℂ at symm
    rw [proj,band_at B hs (measurableSet_singleton 0)] at symm
    exact symm
  have shifted := (Q.op a 0).inner_map_map x (includeAt B 0 (CrossTime.probe B.E.cut i))
  rw [h a 0,Q.placed,zero_add,RealTime.identity] at shifted
  rw [shifted,atZero i,atZero 0,zero_probe B i 0]


include hs in
theorem project_points (i : ℕ) :
    (fixed B Q).starProjection (points B i) = ground B Q := by
  apply ext_inner_left ℂ
  intro y
  rw [ground,← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right (fixed B Q) y (points B 0)]
  have h := Submodule.starProjection_apply_mem (fixed B Q) y
  exact (fixed_inner B Q hs _ h _ _).trans (fixed_inner B Q hs _ h _ _).symm

private theorem line_of_dense {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : Submodule ℂ V) [L.HasOrthogonalProjection] (u : ℕ → V)
    (d : DenseRange (Finsupp.linearCombination ℂ u))
    (v : V) (same : ∀ i, L.starProjection (u i) = v)
    (x : V) (hx : x ∈ L) : ∃ c : ℂ, c • v = x := by
  let M := Submodule.span ℂ ({v} : Set V)
  have all (y : V) : L.starProjection y ∈ M := by
    refine d.induction_on (p := fun z => L.starProjection z ∈ M) y
      (M.closed_of_finiteDimensional.preimage L.starProjection.continuous) ?_
    intro f
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,same]
    exact M.sum_mem fun i _ => M.smul_mem _ (Submodule.mem_span_singleton_self v)
  have mem := all x
  rw [L.starProjection_eq_self_iff.mpr hx] at mem
  exact Submodule.mem_span_singleton.mp mem

include hs in
theorem fixed_line (x : E) (h : x ∈ fixed B Q) : ∃ c : ℂ, c • ground B Q = x :=
  line_of_dense (fixed B Q) (points B) (points_dense B) (ground B Q) (project_points B Q hs) x h

def vacuum : sector (native B Q) :=
  ⟨ground B Q,fixed_extends B Q _ (ground_fixed B Q)⟩

theorem invariant_iff (x : sector (native B Q)) :
    (∀ p, (translations (native B Q)).operator p x = x) ↔ x.val ∈ fixed B Q := by
  constructor
  · intro h a t
    exact (translates B Q a t x).symm.trans (congrArg Subtype.val (h _))
  intro h p
  apply Subtype.ext
  refine (shift_val (native B Q) p x).trans ?_
  refine event_dense.induction_on (p := fun y => (path (native B Q) x).val y = x.val) p
    (isClosed_eq (path (native B Q) x).val.continuous continuous_const) ?_
  rintro ⟨a,t⟩
  exact (path_event _ x a t).trans (h a t)

theorem vacuum_invariant (p : Spacetime) :
    (translations (native B Q)).operator p (vacuum B Q) = vacuum B Q :=
  (invariant_iff B Q _).mpr (ground_fixed B Q) p

include hs in
theorem unique_vacuum (x : sector (native B Q))
    (h : ∀ p, (translations (native B Q)).operator p x = x) :
    ∃ c : ℂ, c • vacuum B Q = x := by
  obtain ⟨c,hit⟩ := fixed_line B Q hs x.val ((invariant_iff B Q x).mp h)
  exact ⟨c,Subtype.ext hit⟩

#print axioms vacuum_invariant
#print axioms unique_vacuum

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime


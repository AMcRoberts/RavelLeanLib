import research.CausalCylinderMarginal
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
noncomputable section

def event (a : Moves) (t : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (fun i => displacement i a) t)

theorem event_add (a b : Moves) (s t : ℝ) :
    event (a+b) (s+t) = event a s + event b t := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [event,WithLp.ofLp_toLp,WithLp.ofLp_add,Pi.add_apply,
      Fin.snoc_last,Fin.snoc_castSucc,map_add]

@[simp] theorem event_time (t : ℝ) : event 0 t = Energy.axisTime t := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [event, Energy.axisTime, WithLp.ofLp_toLp, Fin.snoc_last, Fin.snoc_castSucc,PiLp.single_apply,map_zero,Fin.castSucc_ne_last,if_true,if_false]

theorem event_dense : DenseRange (fun z : Moves × ℝ => event z.1 z.2) := by
  intro x
  let u := fun j : SpaceAxis => x j.castSucc
  let f : (SpaceAxis → ℝ) → Spacetime := fun v => WithLp.toLp 2 (Fin.snoc v (YangMills.time x))
  have cont : Continuous f := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp <;> fun_prop
  have eq : f u = x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [f,u,Fin.snoc_last,Fin.snoc_castSucc,YangMills.time]
  have cl : f u ∈ closure (Set.range (fun z : Moves × ℝ => event z.1 z.2)) := by
    refine dense_displacements.induction_on (p := fun v => f v ∈ closure
      (Set.range (fun z : Moves × ℝ => event z.1 z.2))) u (isClosed_closure.preimage cont) ?_
    intro a
    exact subset_closure ⟨(a,YangMills.time x),rfl⟩
  rwa [eq] at cl

structure GridAction (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  op : Moves → ℝ → (V ≃ₗᵢ[ℂ] V)
  zero : ∀ x, op 0 0 x = x
  add : ∀ a b s t x, op b t (op a s x) = op (a+b) (s+t) x

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Q : GridAction V)
local notation "Paths" => BoundedContinuousFunction Spacetime V

def paths : Submodule ℂ Paths where
  carrier := {f | ∀ a t, f (event a t) = Q.op a t (f 0)}
  zero_mem' := by intro a t; simp
  add_mem' := by
    intro f h hf hh a t
    simp only [BoundedContinuousFunction.add_apply,map_add,hf a t,hh a t]
  smul_mem' := by
    intro c f hf a t
    simp only [BoundedContinuousFunction.smul_apply,map_smul,hf a t]

theorem paths_closed : IsClosed (paths Q : Set Paths) := by
  let eval := fun x : Spacetime => BoundedContinuousFunction.evalCLM ℂ x (β := V)
  change IsClosed {f : Paths | ∀ a t, eval (event a t) f = Q.op a t (eval 0 f)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun t =>
    isClosed_eq (eval _).continuous ((Q.op a t).continuous.comp (eval _).continuous)

instance paths_complete [CompleteSpace V] : CompleteSpace (paths Q) :=
  (paths_closed Q).completeSpace_coe

theorem eval_norm (f : paths Q) (x : Spacetime) : ‖f.val x‖ = ‖f.val 0‖ := by
  refine event_dense.induction_on (p := fun y => ‖f.val y‖ = ‖f.val 0‖) x
    (isClosed_eq f.val.continuous.norm continuous_const) ?_
  rintro ⟨a,t⟩
  exact (congrArg norm (f.property a t)).trans ((Q.op a t).norm_map _)

def initial : paths Q →ₗᵢ[ℂ] V where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    exact le_antisymm (f.val.norm_coe_le_norm 0)
      ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => (eval_norm Q f x).le)

def sector : Submodule ℂ V := LinearMap.range (initial Q).toLinearMap

instance sector_complete [CompleteSpace V] : CompleteSpace (sector Q) :=
  (initial Q).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe

def path : sector Q →ₗᵢ[ℂ] paths Q :=
  (initial Q).equivRange.symm.toLinearIsometry

theorem path_zero (x : sector Q) : (path Q x).val 0 = x.val :=
  congrArg Subtype.val ((initial Q).equivRange.apply_symm_apply x)

theorem path_event (x : sector Q) (a : Moves) (t : ℝ) :
    (path Q x).val (event a t) = Q.op a t x.val :=
  ((path Q x).property a t).trans (congrArg (Q.op a t) (path_zero Q x))


theorem orbit_add (f : paths Q) (p : Spacetime) (a : Moves) (t : ℝ) :
    f.val (p + event a t) = Q.op a t (f.val p) := by
  refine event_dense.induction_on (p := fun y => f.val (y + event a t) = Q.op a t (f.val y)) p
    (isClosed_eq (f.val.continuous.comp (continuous_id.add continuous_const))
      ((Q.op a t).continuous.comp f.val.continuous)) ?_
  rintro ⟨b,s⟩
  change f.val (event b s + event a t) = Q.op a t (f.val (event b s))
  rw [← event_add, f.property, f.property, Q.add]

def shifted (p : Spacetime) (f : paths Q) : paths Q :=
  ⟨f.val.compContinuous ⟨fun y => p+y,continuous_const.add continuous_id⟩, by
    intro a t
    change f.val (p+event a t) = Q.op a t (f.val (p+0))
    rw [add_zero,orbit_add]⟩

def shift (p : Spacetime) (x : sector Q) : sector Q :=
  (initial Q).equivRange (shifted Q p (path Q x))

theorem shift_val (p : Spacetime) (x : sector Q) :
    (shift Q p x).val = (path Q x).val p := by
  change (path Q x).val (p+0) = _
  rw [add_zero]

def operator (p : Spacetime) : sector Q →ₗᵢ[ℂ] sector Q where
  toFun := shift Q p
  map_add' x y := by
    apply Subtype.ext
    rw [Submodule.coe_add,shift_val,shift_val,shift_val,map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change (shift Q p (c • x)).val = c • (shift Q p x).val
    rw [shift_val,shift_val,map_smul]
    rfl
  norm_map' x := by
    change ‖(shift Q p x).val‖ = ‖x.val‖
    rw [shift_val,eval_norm,path_zero]

abbrev hilbert [CompleteSpace V] : HilbertSpace where
  carrier := sector Q

def translations [CompleteSpace V] : TranslationAction (hilbert Q) where
  operator p := (operator Q p).toContinuousLinearMap
  identity := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact (shift_val Q 0 x).trans (path_zero Q x)
  add p q := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (shift Q p (shift Q q x)).val = (shift Q (p+q) x).val
    have h : path Q (shift Q q x) = shifted Q q (path Q x) :=
      (initial Q).equivRange.symm_apply_apply _
    rw [shift_val,h,shift_val]
    change (path Q x).val (q+p) = _
    rw [add_comm]
  unitary p x := (operator Q p).norm_map x
  stronglyContinuous x := by
    change Continuous (fun p => shift Q p x)
    apply continuous_induced_rng.mpr
    change Continuous (fun p => (shift Q p x).val)
    simp only [shift_val]
    exact (path Q x).val.continuous

section Native
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (R : Translation B)


def native : GridAction (CrossTime.sectorSpace B) := ⟨R.op,R.zero,R.add⟩

theorem translates (a : Moves) (v : ℝ) (x : sector (native B R)) :
    ((translations (native B R)).operator (event a v) x).val = R.op a v x.val :=
  (shift_val _ _ _).trans (path_event _ x a v)

theorem time_law (hs : 0 < slope) (v : ℝ) (x : sector (native B R)) :
    MeasureTheory.charFun (Energy.law B hs x.val) v =
      ⟪x,(translations (native B R)).operator (Energy.axisTime v) x⟫_ℂ := by
  rw [Energy.time_representation B hs R,← event_time]
  exact congrArg (fun z => ⟪x.val,z⟫_ℂ) (translates B R 0 v x).symm

end Native
#print axioms translations
#print axioms time_law

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime


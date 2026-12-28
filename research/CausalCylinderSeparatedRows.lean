import research.CausalCylinderEnergyCensus
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

def kept (a : Moves) := (Source.continuousPart G).comp (includeAt B a).toContinuousLinearMap
def rest (a : Moves) : X →L[ℂ] E :=
  (includeAt B a).toContinuousLinearMap - (sector G).subtypeL.comp (kept B Q a)

def Apart (a b : Moves) := ∀ i, displacement i a ≠ displacement i b

theorem generic_of_apart {a b : Moves} (sep : Apart a b) (i j : ℕ) :
    genericPair (positions a b i j) := by
  intro d
  change 0 < |event b (-(times j).val) d - event a (times i).val d|
  refine Fin.lastCases ?_ (fun h => ?_) d <;>
    simp only [event,Fin.snoc_last,Fin.snoc_castSucc]
  · exact abs_pos.mpr (sub_ne_zero.mpr ((neg_neg_of_pos (times j).property).trans
      (times i).property).ne)
  exact abs_pos.mpr (sub_ne_zero.mpr (sep h).symm)

private theorem extend_inner {V Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace V]
    (P : GridAction V) (J K : Y →ₗᵢ[ℂ] V) (u : ℕ → Y)
    (d : DenseRange (Finsupp.linearCombination ℂ u))
    (eq : ∀ i j, ⟪J (u i),K (u j)⟫_ℂ =
      ⟪Source.continuousPart P (J (u i)), Source.continuousPart P (K (u j))⟫_ℂ)
    (x y : Y) :
    ⟪J x,K y⟫_ℂ = ⟪Source.continuousPart P (J x),Source.continuousPart P (K y)⟫_ℂ := by
  let p := Source.continuousPart P
  refine d.induction_on (p := fun w => ⟪J w,K y⟫_ℂ = ⟪p (J w),p (K y)⟫_ℂ) x
    (isClosed_eq (J.continuous.inner continuous_const)
      ((p.continuous.comp J.continuous).inner continuous_const)) ?_
  intro f
  let z := Finsupp.linearCombination ℂ u f
  refine d.induction_on (p := fun w => ⟪J z,K w⟫_ℂ = ⟪p (J z),p (K w)⟫_ℂ) y
    (isClosed_eq (continuous_const.inner K.continuous)
      (continuous_const.inner (p.continuous.comp K.continuous))) ?_
  intro l
  simp only [p,z,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    inner_sum,sum_inner,inner_smul_right,inner_smul_left,eq]

private theorem loss_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (P : GridAction V) (x y : V)
    (eq : ⟪x,y⟫_ℂ = ⟪Source.continuousPart P x,Source.continuousPart P y⟫_ℂ) :
    ⟪Source.remainder P x,Source.remainder P y⟫_ℂ = 0 := by
  have back : ⟪Source.remainder P x,(Source.continuousPart P y).val⟫_ℂ = 0 :=
    (inner_conj_symm _ _).symm.trans
      ((congrArg star (Source.orth P x (Source.continuousPart P y))).trans (star_zero ℂ))
  have h : ⟪(Source.continuousPart P x).val + Source.remainder P x,
      (Source.continuousPart P y).val + Source.remainder P y⟫_ℂ =
      ⟪(Source.continuousPart P x).val,(Source.continuousPart P y).val⟫_ℂ := by
    rw [Source.exact_split,Source.exact_split]
    exact eq
  rw [inner_add_left,inner_add_right,inner_add_right,Source.orth,back,zero_add,add_zero] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

include hs in
theorem separated_inner {a b : Moves} (sep : Apart a b) (x y : X) :
    ⟪includeAt B a x,includeAt B b y⟫_ℂ = ⟪kept B Q a x,kept B Q b y⟫_ℂ := by
  have eq (i j : ℕ) :
      ⟪includeAt B a (states B.E.cut i),includeAt B b (states B.E.cut j)⟫_ℂ =
      ⟪kept B Q a (states B.E.cut i),kept B Q b (states B.E.cut j)⟫_ℂ :=
    (lattice B hs (generic_of_apart sep i j)).trans (projected B Q hs (generic_of_apart sep i j)).symm
  have d : DenseRange (Finsupp.linearCombination ℂ (states B.E.cut)) := state_span B.E.hn B.E.cut
  exact extend_inner G (includeAt B a) (includeAt B b) _ d eq x y

theorem shift (a : Moves) (x : X) :
    (R).operator (event a 0) (kept B Q 0 x) = kept B Q a x := by
  apply ext_inner_left ℂ
  intro y
  refine (Source.restricted_pair G y (includeAt B 0 x) a 0).trans ?_
  have eq : (G).op a 0 (includeAt B 0 x) = includeAt B a x := by
    change Q.op a 0 _ = _
    rw [Q.placed,zero_add,RealTime.identity]
  rw [eq]
  have z := Source.orth G (includeAt B a x) y
  rw [Source.remainder,inner_sub_right] at z
  exact sub_eq_zero.mp z

theorem split (a : Moves) (x : X) :
    (kept B Q a x).val + rest B Q a x = includeAt B a x :=
  Source.exact_split G _

theorem normal (a : Moves) (x : X) (y : sector G) :
    ⟪y.val,rest B Q a x⟫_ℂ = 0 := Source.orth G _ y

theorem split_size (a : Moves) (x : X) :
    ‖kept B Q 0 x‖^2 + ‖rest B Q a x‖^2 = ‖x‖^2 := by
  have h := Source.pythagoras (V := ↥E) _ _ _ (normal B Q a x (kept B Q a x)) (split B Q a x)
  rw [LinearIsometry.norm_map] at h
  have kept_norm : ‖(kept B Q a x).val‖ = ‖kept B Q 0 x‖ :=
    (congrArg norm (shift B Q a x).symm).trans ((R).unitary _ _)
  rwa [kept_norm] at h

include hs in
theorem independent {a b : Moves} (sep : Apart a b) (x y : X) :
    ⟪rest B Q a x,rest B Q b y⟫_ℂ = 0 := by
  exact loss_inner G (includeAt B a x) (includeAt B b y) (separated_inner B Q hs sep x y)

include hs in
theorem separate_limit (x y : X) :
    Tendsto (fun n => ⟪includeAt B 0 x,includeAt B (approach n) y⟫_ℂ) atTop
      (𝓝 ⟪kept B Q 0 x,kept B Q 0 y⟫_ℂ) := by
  have lim := (((R).stronglyContinuous (kept B Q 0 y)).tendsto 0).comp approach_zero
  rw [(R).identity,ContinuousLinearMap.id_apply] at lim
  refine ((innerSL ℂ (kept B Q 0 x)).continuous.continuousAt.tendsto.comp lim).congr fun n => ?_
  have sep : Apart 0 (approach n) := fun i => by
    rw [map_zero,approach_at];exact (positive _).ne
  exact (congrArg (fun z => ⟪kept B Q 0 x,z⟫_ℂ) (shift B Q (approach n) y)).trans
    (separated_inner B Q hs sep x y).symm

#print axioms independent
#print axioms separate_limit

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent


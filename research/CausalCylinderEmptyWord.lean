import research.CausalCylinderInvariant
import research.CausalCylinderContinuousBands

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



open CloverSplit (nested nested_mesh)
open History (source wilson)

section Word
variable {T : History.Family g slope} {ν : History.Law}
  (record : History.Ordered (wilson (source T)) m o row ν)
include record hm

theorem empty_live : 0 < History.slack ν 0 := by
  apply History.margin_pos
    (fun z : ℕ × ℕ => History.records_wilson (source T) (m z.2) (o z.1))
    (hm.tendsto_atTop.comp nested_mesh) record.limit (B := 1)
  exact Eventually.of_forall fun _ => (History.kernel_zero _ _ _).le

theorem empty_unit : ‖coordinate ν 0‖ = 1 := by
  have live := empty_live (hm := hm) record
  have lim := History.recover
    (fun z : ℕ × ℕ => History.records_wilson (source T) (m z.2) (o z.1))
    (hm.tendsto_atTop.comp nested_mesh) record.limit live live
  have one : History.decode ν 0 0 = 1 := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun _ => (History.kernel_zero _ _ _).symm)
  have h := coordinate_inner ν 0 0
  rw [one,Complex.ofReal_one,inner_self_eq_norm_sq_to_K] at h
  have eq : ((‖coordinate ν 0‖^2 : ℝ) : ℂ) = ((1:ℝ):ℂ) := (Complex.ofReal_pow _ _).trans (h.trans Complex.ofReal_one.symm)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((Complex.ofReal_injective eq).trans (one_pow 2).symm)

theorem empty_single (hg : g.IsSimple) (hs : 0 < slope)
    {G : ℝ → ℝ} (joint : Joint g slope m o F G) (k : ℕ)
    (single : (T k).arity = 1) (live : 0 < History.slack ν (k+1)) :
    ⟪coordinate ν 0,coordinate ν (k+1)⟫_ℂ = 0 := by
  have lim := History.recover
    (fun z : ℕ × ℕ => History.records_wilson (source T) (m z.2) (o z.1))
    (hm.tendsto_atTop.comp nested_mesh) record.limit (empty_live (hm := hm) record) live
  rw [coordinate_inner]
  apply tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [History.word_entry hg hs joint (History.withVacuum T) 0 (k+1)] with z eq
  change 0 = (History.kernel (History.observe (History.withVacuum T)) (m z.2) (o z.1) 0 (k+1) : ℂ)
  rw [← eq,History.readWord]
  have oneLetter {n : ℕ} (h : n = 1) (x : Sites g slope (m z.2) (o z.1) n) :
      0 = CloverNative.moment g slope (m z.2) (o z.1) x := by
    subst n
    exact (Bands.Wordwise.centered_one g slope _ _ none x (Or.inl rfl)).symm
  exact oneLetter (show 0 + (T k).arity = 1 by rw [single]) _
end Word

def emptyWord (ν : History.Law) : Space ν := coordinate ν 0

theorem normalized : ‖emptyWord K.law‖ = 1 :=
  empty_unit (hm := hm) K.built.recorded

theorem empty_points (hg : g.IsSimple) (hs : 0 < slope) (i : ℕ) :
    ⟪emptyWord K.law,(points B i).val⟫_ℂ = 0 := by
  let D := grid g slope
  let a := (D.index i).1
  let j := (D.index i).2
  change ⟪coordinate K.law 0,(atOrigin B a (CrossTime.probe B.E.cut j) : Space K.law)⟫_ℂ = 0
  rw [translated_probe hs B]
  have one : (sourceWords (allWords D A) (Repoint.slot (CrossTime.channel D a j))).arity = 1 := by
    rw [sourceWords,channel_track]
    rfl
  exact empty_single (hm := hm) K.built.recorded hg hs S.pair.axial _ one (K.built.singles _ one)

theorem empty_orthogonal (hg : g.IsSimple) (hs : 0 < slope) (x : CrossTime.sectorSpace B) :
    ⟪emptyWord K.law,x.val⟫_ℂ = 0 := by
  refine (points_dense B).induction_on (p := fun y => ⟪emptyWord K.law,y.val⟫_ℂ = 0) x
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const) ?_
  intro f
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    inner_sum,inner_smul_right,empty_points B hg hs,mul_zero,Finset.sum_const_zero]

#print axioms normalized
#print axioms empty_orthogonal

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime


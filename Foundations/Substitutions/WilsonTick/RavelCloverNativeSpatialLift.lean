import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaiting

/-! # The temporal sector inside the translated word space

The probe at the original position occurs twice in the complete record.
Both occurrences are retained until their common inner products prove
that the two decoded vectors coincide. Density then gives the inclusion
of the entire temporal sector in the translated word space.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace Repoint

variable {Γ : Type} [AddGroup Γ] (D : Charts g slope Γ) (A : History.Family g slope)
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

def root (n : ℕ) := D.index.symm (0,n)

theorem original_at (n : ℕ) : orbit D A (root D n) = A n := by
  have z (N p : ℕ) : (D.frame 0).site N p = 0 := by
    have e := D.add 0 0 N p
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  unfold root orbit
  rw [Equiv.apply_symm_apply]
  simp [shift,z]

theorem same_track {B : History.Family g slope} {ν P : History.Law}
    (built : History.Built B m o row base ν P)
    {i j : ℕ} (same : B i = B j) (single : (B i).arity = 1) :
    coordinate ν (i+1) = coordinate ν (j+1) := by
  have a := built.singles i single
  have b := built.singles j (by rw [← same]; exact single)
  have e (k : ℕ) (hk : 0 < History.slack ν (k+1)) :
      ⟪coordinate ν (k+1),coordinate ν (i+1)⟫_ℂ =
      ⟪coordinate ν (k+1),coordinate ν (j+1)⟫_ℂ := by
    have l := built.recoverable k i hk a
    have r := built.recoverable k j hk b
    rw [← History.decode_eq] at l r
    rw [coordinate_inner,coordinate_inner]
    refine tendsto_nhds_unique l (r.congr fun _ => ?_)
    unfold History.readWord
    rw [same]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,e i a,e j b,sub_self,sub_self,sub_self]

theorem in_hull (ν : History.Law) (k : ℕ) : coordinate ν (slot k+1) ∈ hull ν := by
  let c := Real.sqrt (History.budget (slot k+1)) / Real.sqrt (History.slack ν (slot k+1))
  have eq : coordinate ν (slot k+1) = (c:ℂ) • unit ν k := by
    apply Lp.ext
    filter_upwards [(read_mem ν (slot k+1)).coeFn_toLp,Lp.coeFn_smul (c:ℂ) (unit ν k),
      unit_ae ν k] with x a b d
    unfold coordinate
    rw [a,b,Pi.smul_apply,d,smul_eq_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    unfold c History.unitRead History.readout
    rw [div_mul_div_comm,mul_comm (Real.sqrt _),
      mul_div_mul_right _ _ (Real.sqrt_pos.mpr (History.budget_pos _)).ne']
  rw [eq]
  exact (hull ν).smul_mem _ (gen ν k).property

abbrev allWords := orbit D (mixed times A)

variable (C : Record (allWords D A) W S row base rows)

theorem probe_in_hull (n : ℕ) : coordinate C.law (Assembly.slot n+1) ∈ hull C.law := by
  let B := mixed probes (mixed integers (allWords D A))
  let k := root D (2*n)
  have a : B (Assembly.slot n) = axisTrack g slope (times n) := slot_eq _ n
  have b : B (slot k) = axisTrack g slope (times n) := by
    unfold B slot k allWords
    rw [odd,odd,original_at,even]
  have e := same_track C.built (a.trans b.symm) (by change (B (Assembly.slot n)).arity = 1; rw [a])
  rw [e]
  exact in_hull _ _

theorem inclusion (E : Sector C) (x : TraceSpace S.spectrum) :
    E.U x ∈ hull C.law := by
  have denseV : DenseRange (Finsupp.linearCombination ℂ (states E.cut)) :=
    state_span E.hn E.cut
  refine denseV.induction_on (p := fun z => E.U z ∈ hull C.law) x
    ((Submodule.isClosed_topologicalClosure _).preimage E.U.continuous) ?_
  intro v
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,E.realizes]
  exact (hull C.law).sum_mem fun n _ => (hull C.law).smul_mem _ (probe_in_hull D A C n)

def embed_time (E : Sector C) : TraceSpace S.spectrum →ₗᵢ[ℂ] hull C.law where
  toFun x := ⟨E.U x,inclusion D A C E x⟩
  map_add' x y := Subtype.ext (map_add E.U x y)
  map_smul' z x := Subtype.ext (map_smul E.U z x)
  norm_map' x := E.U.norm_map x

/-- The same translation is applied to both members of a time correlation.
This makes no assertion of boost symmetry or of spacetime analyticity. -/
theorem joint_action (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ E : Sector C, ∃ V : Γ → (hull C.law ≃ₗᵢ[ℂ] hull C.law),
      (∀ a i, V a (gen C.law i) = gen C.law (rebase D a i)) ∧
      (∀ x, V 0 x = x) ∧ (∀ a b x, V b (V a x) = V (a+b) x) ∧
      (∀ a s t, ∀ sp : 0 < s, ∀ tp : 0 < t,
        ⟪V a (embed_time D A C E (traceState E.cut sp)),
          V a (embed_time D A C E (traceState E.cut tp))⟫_ℂ =
            (S.timeRead (s+t) : ℂ)) ∧
      (∀ a s t, ∀ sp : 0 < s, ∀ tp : 0 ≤ t,
        V a (embed_time D A C E (evolve E.hn tp (traceState E.cut sp))) =
        V a (embed_time D A C E (traceState E.cut (add_pos_of_nonneg_of_pos tp sp)))) := by
  obtain ⟨E⟩ := sector hg hs C
  obtain ⟨V,hv,z,act⟩ := spatial_action D (mixed times A) C hs
  refine ⟨E,V,hv,z,act,?_,?_⟩
  · intro a s t sp tp
    rw [(V a).inner_map_map]
    exact E.gram s t sp tp
  intro a s t sp tp
  rw [evolve_trace E.hn E.cut sp tp]

end Repoint
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Repoint.joint_action


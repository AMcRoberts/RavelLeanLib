import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGProjections
import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGMeasure

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology _root_.YangMills Set Bands.Wordwise Repoint
open UV.Recut UV.Recut.SpectralBalance
open Foundations.Substitutions.Geometry
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {A : History.Family g slope} {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

namespace CrossTime
open RealTime
variable (P : Action D A C) (Q : Translation P)

/-- Restrict an eigenvector of the full placed sector to a time probe
at the given spatial origin. -/
def restrictAt (a : Γ) := ContinuousLinearMap.adjoint (includeAt P a).toContinuousLinearMap

theorem detects (x : sectorSpace P) (nz : x ≠ 0) :
    ∃ a, restrictAt P a x ≠ 0 := by
  by_contra none
  apply nz
  have orth (a : Γ) (y : TraceSpace S.spectrum) : ⟪x,includeAt P a y⟫_ℂ = 0 := by
    have h : restrictAt P a x = 0 := not_not.mp (fun ne => none ⟨a,ne⟩)
    unfold restrictAt at h
    rw [← show ⟪ContinuousLinearMap.adjoint (includeAt P a).toContinuousLinearMap x,y⟫_ℂ =
      ⟪x,includeAt P a y⟫_ℂ from ContinuousLinearMap.adjoint_inner_left _ _ _,h,inner_zero_left]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (points_dense P).induction_on (p := fun z => ⟪x,z⟫_ℂ = 0) x
    (isClosed_eq (innerSL ℂ x).continuous continuous_const) ?_
  intro f
  rw [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,points,orth,mul_zero]

theorem restrict_time (a : Γ) (x : sectorSpace P) (t : ℝ) :
    restrictAt P a (Q.op 0 t x) = act t (restrictAt P a x) := by
  apply ext_inner_right ℂ
  intro y
  have e (z : sectorSpace P) (w : TraceSpace S.spectrum) :
      ⟪restrictAt P a z,w⟫_ℂ = ⟪z,includeAt P a w⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have m := (Q.op 0 t).inner_map_map x (includeAt P a (act (-t) y))
  rw [Q.placed,add_zero,← composition,add_neg_cancel,identity] at m
  have h := (linear S.spectrum t).inner_map_map (restrictAt P a x) (act (-t) y)
  change ⟪act t (restrictAt P a x),act t (act (-t) y)⟫_ℂ = _ at h
  rw [← composition,add_neg_cancel,identity,e] at h
  rw [e,m,h]

/-- Spatial superpositions create no additional point energies. -/
theorem placed_energy (E : ℝ) :
    (∃ x : sectorSpace P, x ≠ 0 ∧ ∀ t, Q.op 0 t x = phase t E • x) ↔
      S.spectrum {E} ≠ 0 := by
  obtain ⟨_,_,compact,_⟩ := S.pair.spectral
  rw [← energy_line]
  constructor
  · rintro ⟨x,nz,law⟩
    obtain ⟨a,hit⟩ := detects P x nz
    refine ⟨_,hit,fun t => ?_⟩
    rw [← restrict_time P Q,law,map_smul]
  · rintro ⟨y,nz,law⟩
    refine ⟨includeAt P 0 y,fun h => nz ((includeAt P 0).injective (h.trans (map_zero _).symm)),?_⟩
    intro t
    rw [Q.placed,add_zero,law,map_smul]


/-- Every finite superposition of translated two-point probes has its
actual joint grid limit on the original mesh and volume refinement. -/
theorem mixed_words (hs : 0 < slope) {I J : Type} [Fintype I] [Fintype J]
    (a : I → Γ) (b : J → Γ) (u : I → ℕ) (v : J → ℕ)
    (f : I → ℂ) (h : J → ℂ) :
    Tendsto (fun z : ℕ × ℕ => ∑ i, ∑ j, star (f i) * h j *
      Repoint.cross (moved (D.frame (a i)) (u i)) (moved (D.frame (b j)) (v j))
        (m z.2) (o z.1)) CloverSplit.nested
      (𝓝 ⟪∑ i, f i • includeAt P (a i) (probe P.E.cut (u i)),
          ∑ j, h j • includeAt P (b j) (probe P.E.cut (v j))⟫_ℂ) := by
  rw [sum_inner]
  apply tendsto_finsetSum
  intro i _
  rw [inner_sum]
  apply tendsto_finsetSum
  intro j _
  have scalars (x y : sectorSpace P) (r s : ℂ) :
      ⟪r • x,s • y⟫_ℂ = star r * s * ⟪x,y⟫_ℂ := by
    exact (inner_smul_left x (s • y) r).trans
      ((congrArg (star r * ·) (inner_smul_right x y s)).trans (mul_assoc _ _ _).symm)
  rw [scalars]
  exact (mixed_limit hs P (a i) (b j) (u i) (v j)).const_mul (star (f i) * h j)

/-- One time-zero vector generates the two-point readings at every
spatial origin. The off-diagonal entries use the same sample addresses. -/
theorem source_samples (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ x : TraceSpace S.spectrum,
      (∀ t : ℝ, ∀ tp : 0 < t, ∃! y, UV.fourthPower (evolve P.E.hn tp.le x) y) ∧
      ∀ a : Γ, ∀ i j : ℕ, ∀ y z,
        UV.fourthPower (evolve P.E.hn (probes i).property.le x) y →
        UV.fourthPower (evolve P.E.hn (probes j).property.le x) z →
        ⟪includeAt P a y, includeAt P a z⟫_ℂ =
          (History.decode C.law (2*i+1) (2*j+1) : ℂ) := by
  obtain ⟨hn,x,_,_,unique,gram⟩ := UV.source_realization hg hs S.pair.axial S.pair.spectral
  refine ⟨x,unique,?_⟩
  intro a i j y z hy hz
  rw [(includeAt P a).inner_map_map,C.gram]
  exact gram _ _ (probes i).property (probes j).property y z hy hz

/-- Existence of the translated sector precedes all global
obligations. The same sector reads the original history and the atoms. -/
theorem record_measure (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) :
    ∃ P : Action D A C, ∃ Q : Translation P,
      (∀ {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ), (∀ a, 0 < ℓ a) →
        (WilsonLaw Q σ ℓ ↔ PisotSpec.IntrinsicTiling.hasTiling σ = true)) ∧
      (∀ E : ℝ, (∃ y : sectorSpace P, y ≠ 0 ∧ ∀ t, Q.op 0 t y = phase t E • y) ↔
        S.spectrum {E} ≠ 0) ∧
      ∃ x : TraceSpace S.spectrum,
        (∀ t : ℝ, ∀ tp : 0 < t, ∃! y, UV.fourthPower (evolve P.E.hn tp.le x) y) ∧
        ∀ a : Γ, ∀ i j : ℕ, ∀ y z,
          UV.fourthPower (evolve P.E.hn (probes i).property.le x) y →
          UV.fourthPower (evolve P.E.hn (probes j).property.le x) z →
          ⟪includeAt P a y, includeAt P a z⟫_ℂ =
            (History.decode C.law (2*i+1) (2*j+1) : ℂ) := by
  obtain ⟨E,V,move,idn,add,gram,step⟩ := joint_action D A C hg hs
  let P : Action D A C := ⟨E,V,move,idn,add,gram,step⟩
  obtain ⟨Q⟩ := translations P hs
  exact ⟨P,Q,fun _ _ pos => measure_for_all_substitutions Q pos,
    placed_energy P Q,source_samples P hg hs⟩

theorem record_sector (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record (allWords D A) W S row base rows) :
    ∃ P : Action D A C, ∃ Q : Translation P,
      (∀ E : ℝ, (∃ y : sectorSpace P, y ≠ 0 ∧ ∀ t, Q.op 0 t y = phase t E • y) ↔
        S.spectrum {E} ≠ 0) ∧
      ∃ x : TraceSpace S.spectrum,
        (∀ t : ℝ, ∀ tp : 0 < t, ∃! y, UV.fourthPower (evolve P.E.hn tp.le x) y) ∧
        ∀ a : Γ, ∀ i j : ℕ, ∀ y z,
          UV.fourthPower (evolve P.E.hn (probes i).property.le x) y →
          UV.fourthPower (evolve P.E.hn (probes j).property.le x) z →
          ⟪includeAt P a y, includeAt P a z⟫_ℂ =
            (History.decode C.law (2*i+1) (2*j+1) : ℂ) := by
  obtain ⟨P,Q,_,lines,samples⟩ := record_measure hg hs C
  exact ⟨P,Q,lines,samples⟩

/-- This route takes the native UV signal and first-exit costs. The field
construction receives the translated sector built on the selected record.
The inputs do not include a hierarchy closure, a scale or a total price. -/
theorem joint_from_record_data
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ D : Charts g slope Γ, ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {row base : ℕ → History.Law} {r : Bands.Rows} {S : Row g slope m o hm F}
        (C : Record (allWords D A) W S row base r),
        (MobileFailure g slope m o → WordBudget.BandControl g slope m o) ∧
        (S.Wilson → ∃ i, radius i ≤ traceRadius ∧ ¬ UVRead S.timeRead 0 ∧
          Summable (Waiting.Survivor.waitingBefore C.law i)) ∧
        (∀ P : Action D A C, ∀ _ : Translation P, S.Wilson →
          ∀ c, S.Calibrated c → C.Realization c)) : JointExistence := by
  apply joint_from_closures (Γ := Γ)
  intro g hg
  obtain ⟨slope,hs,D,A,W,source⟩ := input g hg
  obtain ⟨m,hm,F,row,base,r,reg,mesh,_,vol⟩ := full_selection hg hs (allWords D A) W
  refine ⟨slope,hs,D,A,W,m,hm,F,row,base,r,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,C,_⟩ := vol p hp
  obtain ⟨cells,signal,build⟩ := source C
  have words : S.Wilson := S.words.elim id (fun bad => WordBudget.words hg hs S (cells bad))
  obtain ⟨i,fit,live,delay⟩ := signal words
  obtain ⟨P,Q,_,_⟩ := record_sector hg hs C
  have clear (d : ℕ) : ∃ r, ((Waiting.ATG.geometry C.law i d).capacity r).det ≠ 0 := by
    obtain ⟨r,full⟩ := Waiting.ATG.closed_population C hs fit live d
    exact ⟨r,by rw [(full r le_rfl).1,Matrix.det_one]; exact one_ne_zero⟩
  let Y : ATGPreparation C := ⟨P,i,fit,clear,delay⟩
  exact ⟨q,hq,S,C,Y.assemble hg hs words (build P Q words)⟩

end CrossTime

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.placed_energy
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.mixed_words
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.source_samples
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.record_measure
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.record_sector
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.joint_from_record_data

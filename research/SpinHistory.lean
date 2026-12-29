import research.ExactSurvivalReadings
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelMovedReadings

/-! Wilson response columns on the actual good-place spin correspondences. -/
namespace Foundations.Logic.Survival.ExactWilson.SpinHistory
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open Waiting Waiting.Horizon Waiting.ReCut UV.Recut
open Foundations.NumberTheory.AbelianSurfaces.ATG
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (q : Surface.Away ℚ p bad)

local instance finiteSpin (d : ℕ) : Fintype (Sheets principalFour (SpinSheets.tower q d)) :=
  @Fintype.ofFinite _ (four_sheets _)

def address (ν : History.Law) (i b d r : ℕ) :=
  SpinSheets.label q d (Horizon.slot ν i b r).val

theorem exact_labels (ν : History.Law) (i b d : ℕ) (fits : width ν i b ≤ d) (r s : ℕ) :
    column principalFour (SpinSheets.tower q d) (address q ν i b d r) =
      column principalFour (SpinSheets.tower q d) (address q ν i b d s) ↔
      SameColumn ν i b r s := by
  rw [(column_injective _ _).eq_iff,← profile_eq,← Horizon.slot_eq]
  let f := SpinSheets.embed q d
  change f (Fin.castLE fits (Horizon.slot ν i b r)) =
    f (Fin.castLE fits (Horizon.slot ν i b s)) ↔ _
  rw [f.injective.eq_iff,Fin.ext_iff,Fin.ext_iff]
  rfl

/-- A cluster of births uses one power of the spin operator. All future
cuts are compared, including those beyond the last birth in the cluster. -/
theorem finite_lift (ν : History.Law) (i : ℕ) (births : Finset ℕ) :
    let d := births.sup (width ν i)
    let u := SpinSheets.tower q d
    (∀ b ∈ births, ∀ r s,
      column principalFour u (address q ν i b d r) =
      column principalFour u (address q ν i b d s) ↔ SameColumn ν i b r s) ∧
    ∃ L : Subgroup (FinitePart ℚ), L ≤ principalFour ∧ IsOpen (L : Set (FinitePart ℚ)) ∧
      IsCompact (L : Set (FinitePart ℚ)) ∧ ∃ B : Sheets principalFour u → analyticSections L,
        (∀ j, adelic L (B j).val ≠ 0 ∧ ∃ J, realizes L (B j).val J) ∧
        (∀ b ∈ births, ∀ r, let j := address q ν i b d r
          adelic L (B j).val = rightRegular (Global ℚ)
            (1,(Quotient.out j).val * u) (adelic principalFour thetaBase.val)) ∧
        adelic principalFour (sectionHecke principalFour u thetaBase.val) =
          ∑ j, adelic L (B j).val := by
  intro d u
  obtain ⟨L,le,op,comp,B,live,read,sum⟩ := simultaneous_theta_sheets (fun _ : Unit => u)
  exact ⟨fun b hb => exact_labels q ν i b d (Finset.le_sup hb),
    L,le,op,comp,B (),live (),fun _ _ _ => read () _,sum ()⟩

theorem finite_separation (ν : History.Law) (i b : ℕ) :
    (¬ SameColumn ν i b 0 1) ↔ ∃ t, b ∈ exits ν i t ∧
      response ν i (b,t) 0 = 1 ∧ response ν i (b,t) 1 = 0 := by
  constructor
  · intro separate
    have hit : ∃ t, b ∈ exits ν i t := by
      by_contra never
      apply separate
      exact (same_column Nat.zero_lt_one).mpr fun t h => (never ⟨t,h⟩).elim
    obtain ⟨t,ht⟩ := hit
    have born := (free_iff.mp (Finset.mem_sdiff.mp ht).1).1
    have next : b ∉ exits ν i (t+1) :=
      Finset.disjoint_left.mp (disjoint_exits ν i (Nat.ne_of_lt (Nat.lt_succ_self t))) ht
    exact ⟨t,ht,by simp [response,ht,born],by simp [response,next]⟩
  rintro ⟨t,hit,one,zero⟩ same
  have born := (free_iff.mp (Finset.mem_sdiff.mp hit).1).1
  exact one_ne_zero (one.symm.trans ((same t born).trans zero))

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (K : Record (allWords (grid g s) A) W S row base rows)

/-- One spin power and one sheet count throughout the entire history.
Each distinct pair has a finite distinguishing observation. -/
def Uniform (ν : History.Law) (i : ℕ) :=
  ∃ d, ∀ b r s,
    column principalFour (SpinSheets.tower q d) (address q ν i b d r) =
    column principalFour (SpinSheets.tower q d) (address q ν i b d s) ↔
    SameColumn ν i b r s

theorem spin_outcomes (hg : g.IsSimple) (hs : 0 < s) :
    let i := ⌈Real.exp 1⌉₊
    (Integrable (fun E : ℝ => E) S.spectrum ∧ Uniform q K.law i ∧
      (∃ T, ∀ b ≥ T, SameColumn K.law i b 0 1) ∧ ∀ c, ¬ S.Calibrated c) ∨
    (Uniform q K.law i ∧
      (∀ b, ∃ t, b ∈ exits K.law i t ∧ response K.law i (b,t) 0 = 1 ∧
        response K.law i (b,t) 1 = 0) ∧
      SurvivalReserveClosure.{0} hg hs K ∧ CauchySeq (relativeReserve K.law) ∧
      ∃! c, S.Calibrated c) ∨
    ((∀ b, ∃ t, b ∈ exits K.law i t ∧ response K.law i (b,t) 0 = 1 ∧
        response K.law i (b,t) 1 = 0) ∧
      ∀ T L D : ℕ, ∃ a ≥ T, ∀ b ∈ Finset.Icc a (a+L), D < width K.law i b) := by
  intro i
  have fit : radius i ≤ traceRadius := by
    rw [radius,traceRadius,Real.exp_neg]
    exact (inv_anti₀ (Real.exp_pos 1)) ((Nat.le_ceil _).trans
      (le_add_of_nonneg_right zero_le_one))
  have common (cap : ∃ d, Capacity K.law i d) : Uniform q K.law i := by
    obtain ⟨d,h⟩ := cap
    exact ⟨d+1,fun b => exact_labels q K.law i b _ (exact_horizon.mp h b)⟩
  by_cases finite : Integrable (fun E : ℝ => E) S.spectrum
  · have cap := (classification K hs fit).mpr (Or.inl finite)
    have zero := UV.finite_moment_read S.pair.spectral finite
    obtain ⟨T,stop⟩ := (Horizon.singular_iff K hs fit).mp finite
    refine Or.inl ⟨finite,common cap,⟨T,?_⟩,?_⟩
    · intro b hb
      by_contra sep
      obtain ⟨t,hit,_⟩ := (finite_separation K.law i b).mp sep
      have born := (free_iff.mp (Finset.mem_sdiff.mp hit).1).1
      rw [stop t (hb.trans born)] at hit
      exact Finset.notMem_empty _ hit
    · intro c cal
      have vanish : UVRead (fun t => c^2 * S.timeRead t) 0 := by
        unfold UVRead at zero ⊢
        have lim := zero.const_mul (c^2)
        rw [mul_zero] at lim
        exact lim.congr fun t => mul_left_comm _ _ _
      exact (Wick.amplitude_positive hg).ne (tendsto_nhds_unique vanish cal.2)
  have no := (ATG.singular_moment K hs fit).not.mpr finite
  have clear := (ATG.clears K.law i).mp (fun d => Classical.byContradiction fun miss =>
    no ⟨d,fun r => Classical.byContradiction fun ne => miss ⟨r,ne⟩⟩)
  have sep (b : ℕ) : ¬ SameColumn K.law i b 0 1 := by
    obtain ⟨t,hit⟩ := clear b
    have born := (free_iff.mp (Finset.mem_sdiff.mp hit).1).1
    intro same
    exact ((same_column Nat.zero_lt_one).mp same t hit).not_ge (by simpa using born)
  have witness := fun b => (finite_separation K.law i b).mp (sep b)
  right
  by_cases bounded : ∃ d, Capacity K.law i d
  · obtain ⟨d,labels⟩ := common bounded
    refine Or.inl ⟨⟨d,labels⟩,witness,?_⟩
    exact sheetTower_to_wilson_reserve principalFour hg hs K (T := 0) (L := 0)
      (D := Fintype.card (Sheets principalFour (SpinSheets.tower q d))) fit
      (fun a _ => ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,le_rfl⟩,SpinSheets.tower q d,
        inferInstance,le_rfl,address q K.law i a d,fun r t => (labels a r t).mp⟩)
      (fun a => ⟨a,le_rfl,sep a⟩)
  refine Or.inr ⟨witness,?_⟩
  intro T L D
  obtain ⟨a,ha,run⟩ := long_run K hs fit bounded T L D
  exact ⟨a,ha,fun b hb => (run b hb).trans_eq card_sheets⟩


/-- Only the observed exit times up to and including N are inspected. -/
def visibleWidth (ν : History.Law) (i b N : ℕ) :=
  max 1 (((Finset.range (N+1)).filter fun t => b ∈ exits ν i t).sup fun t => t-b+2)

theorem visible_at_exit (ν : History.Law) (i b t N : ℕ) (hit : b ∈ exits ν i t) (seen : t ≤ N) :
    visibleWidth ν i b N = t-b+2 := by
  have only : ((Finset.range (N+1)).filter fun k => b ∈ exits ν i k) = {t} := by
    ext k
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · intro h
      by_contra ne
      exact Finset.disjoint_left.mp (disjoint_exits ν i ne) h.2 hit
    rintro rfl
    exact ⟨Nat.lt_succ_of_le seen,hit⟩
  rw [visibleWidth,only,Finset.sup_singleton,max_eq_right (Nat.succ_pos _)]

theorem width_stable (ν : History.Law) (i b : ℕ) :
    ∀ᶠ N in atTop, visibleWidth ν i b N = width ν i b := by
  by_cases hit : ∃ t, b ∈ exits ν i t
  · obtain ⟨t,ht⟩ := hit
    filter_upwards [eventually_ge_atTop t] with N seen
    rw [visible_at_exit ν i b t N ht seen,width_exit ht]
  exact Eventually.of_forall fun N => by
    rw [Horizon.width,dif_neg hit]
    simp [visibleWidth,show ∀ t, b ∉ exits ν i t from fun t h => hit ⟨t,h⟩]

def finiteAddress (ν : History.Law) (i b d N r : ℕ) :=
  SpinSheets.label q d (min r (visibleWidth ν i b N - 1))

/-- The same labelled cosets recur forever after one finite observation
horizon for the whole population, including permanent births. -/
theorem recurring_labels (ν : History.Law) (i : ℕ) (births : Finset ℕ) :
    ∃ d T : ℕ, ∀ N ≥ T, ∀ b ∈ births,
      (∀ r, finiteAddress q ν i b d N r = address q ν i b d r) ∧
      (∀ r s, column principalFour (SpinSheets.tower q d) (finiteAddress q ν i b d N r) =
        column principalFour (SpinSheets.tower q d) (finiteAddress q ν i b d N s) ↔
        SameColumn ν i b r s) := by
  let d := births.sup (width ν i)
  obtain ⟨T,all⟩ := eventually_atTop.mp ((eventually_all_finset births).mpr
    (fun b _ => width_stable ν i b))
  refine ⟨d,T,?_⟩
  intro N seen b hb
  have eq (r) : finiteAddress q ν i b d N r = address q ν i b d r := by
    rw [finiteAddress,all N seen b hb]
    rfl
  refine ⟨eq,?_⟩
  intro r s
  rw [eq,eq]
  exact exact_labels q ν i b d (Finset.le_sup hb) r s


section Surface
open AlgebraicGeometry CategoryTheory FiniteSurvivalModularity ArithmeticDiagram Places
open scoped CategoryTheory.MonObj

variable [Fact p.Prime] (X : Surface.Variety) [GrpObj X] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (basis : Module.Basis Betti.Index ℤ_[p] (Surface.Integral X p))

def sheetMoves (d : ℕ) (j : Sheets principalFour (SpinSheets.tower q d)) :=
  (Quotient.out j).val * SpinSheets.tower q d

/-- Realize all the recurring labels of a finite population on one common
level. The central eigenvalue at every good place is that of the input
surface and is computed by the same integral reading at every precision. -/
theorem lifted_labels (ν : History.Law) (i : ℕ) (births : Finset ℕ) :
    ∃ d T : ℕ, let move := sheetMoves q d
      let L := translationLevel move
      IsOpen (L : Set (FinitePart ℚ)) ∧ IsCompact (L : Set (FinitePart ℚ)) ∧
      (∀ u, Finite (Sheets L u)) ∧
      (∀ N ≥ T, ∀ b ∈ births, ∀ r s,
        column principalFour (SpinSheets.tower q d) (finiteAddress q ν i b d N r) =
        column principalFour (SpinSheets.tower q d) (finiteAddress q ν i b d N s) ↔
        SameColumn ν i b r s) ∧
      (∀ j, adelic L (thetaTranslate move j).val ≠ 0 ∧
        ∀ v : Surface.Away ℚ p bad, ∀ _inst : Fintype (Sheets L (heckeElement ℚ p bad (v,0))),
          sectionHecke L (heckeElement ℚ p bad (v,0)) (thetaTranslate move j).val =
            Surface.complexRead p (integralReading X basis bad (v,0)) •
              (thetaTranslate move j).val) ∧
      adelic principalFour (sectionHecke principalFour (SpinSheets.tower q d) thetaBase.val) =
        ∑ j, adelic L (thetaTranslate move j).val := by
  obtain ⟨d,T,labels⟩ := recurring_labels q ν i births
  refine ⟨d,T,?_⟩
  intro move L
  have op := translationLevel_open move
  have le : L ≤ principalFour := inf_le_left
  have compact := open_sub_integralLevel_compact ℚ
    (le.trans (congruenceLevel_le_integral ℚ fourSupport fourDepth)) op
  refine ⟨op,compact,fun u => sheets_finite L u compact op,
    fun N hn b hb => (labels N hn b hb).2,?_,?_⟩
  · intro j
    refine ⟨thetaTranslate_nonzero move j,?_⟩
    intro v inst
    exact SurfaceMatch.translated_central X basis bad move j v
  let t := SpinSheets.tower q d
  have full : Function.Bijective (fun j : Sheets principalFour t =>
      (QuotientGroup.mk (Quotient.out j) : Sheets principalFour t)) := by
    rw [show (fun j : Sheets principalFour t =>
      (QuotientGroup.mk (Quotient.out j) : Sheets principalFour t)) = id from
        funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  rw [section_translation principalFour (SpinSheets.tower q d) _ full]
  exact Finset.sum_congr rfl fun j _ => (thetaTranslate_eval move j).symm

#print axioms lifted_labels
end Surface

#print axioms visible_at_exit
#print axioms recurring_labels

#print axioms exact_labels
#print axioms finite_lift
#print axioms finite_separation
#print axioms spin_outcomes
end
end Foundations.Logic.Survival.ExactWilson.SpinHistory

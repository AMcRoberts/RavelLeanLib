import research.CausalCylinderScale

/-! The observer clock on the original changing ATG population. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting

open Ravel.LevelCarrier JointSpectral JointSpectral.Observer
open Foundations.Substitutions.YangMills.Spectral

section Carrier
variable {I J : Type} [DecidableEq I] [DecidableEq J] (G : Geometry I J ℝ)
    (r : ℕ) (u : G.X []) (law : G.Sampling r)
local notation "Slots" => Ravel.LevelCarrier.Geometry.Occurrences G r u

def retainedClock (frame : Slots → Motion) (sign : Slots → Bool) :=
  ∑ a : Slots, let τ := G.clockTime r u a
               let s : ℝ := if sign a then 1 else -1
               law.weight a.1 * (coefficient s τ ^ 4 * volume.real (cell (frame a) τ) *
                 unitVolume * τ)

def exitClock := ∑ h : G.level r, law.weight h * G.lostTime u.val h.val

theorem fourth_partition (frame : Slots → Motion) (sign : Slots → Bool) :
    retainedClock G r u law frame sign + exitClock G r u law = G.m [] u.val := by
  rw [← G.clock_total r u law]
  apply congrArg (· + exitClock G r u law)
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : 0 < G.clockTime r u a := div_pos (G.width_pos r u a)
    (G.B_pos _ ((G.mem_level r _).mp a.1.property).1)
  have unit : (if sign a then (1:ℝ) else -1)^2 = 1 := by split <;> norm_num
  dsimp only
  rw [G.clock_flux,cell_volume _ hp,show (4:ℕ) = 2*2 by decide,pow_mul,
    coefficient_sq _ hp unit]
  have hu := unitVolume_pos
  field_simp

theorem exitClock_nonneg : 0 ≤ exitClock G r u law := by
  refine Finset.sum_nonneg fun h _ => mul_nonneg (law.nonneg h) ?_
  have adm := ((G.mem_level r _).mp h.property).1
  exact div_nonneg (G.defect_nonneg u.property _ adm) (G.B_pos _ adm).le

theorem sector_partition (Q : Translation B) (frame : Slots → Motion) (sign : Slots → Bool)
    (move : G.level r → Γ) (time : G.level r → ℝ) (x : CrossTime.sectorSpace B) :
    retainedClock G r u law frame sign * ‖x‖^2 +
      (∑ h : G.level r, law.weight h * G.lostTime u.val h.val *
        ‖Q.op (move h) (time h) x‖^2) = G.m [] u.val * ‖x‖^2 := by
  simp only [LinearIsometryEquiv.norm_map,← Finset.sum_mul]
  rw [← add_mul,← exitClock,fourth_partition]

end Carrier


section Marks
variable (ν : History.Law) (i k r : ℕ)
variable (u : (ATG.geometry ν i k).X []) (sample : (ATG.geometry ν i k).Sampling r)

theorem mark_exit :
    exitClock (ATG.geometry ν i k) r u sample = if caught ν i u.val (k+r) then 1 else 0 := by
  have born := ((ATG.at_mark ν i u.val k).mp u.property).1
  have eq (h : (ATG.geometry ν i k).level r) :
      (ATG.geometry ν i k).lostTime u.val h.val = if caught ν i u.val (k+r) then 1 else 0 := by
    have scale (w : List Unit) : (ATG.geometry ν i k).B w = 1 := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [Geometry.B,ih,one_mul]; rfl
    rw [Geometry.lostTime,scale,div_one,ATG.lost ν i k born,
      (((ATG.geometry ν i k).mem_level _ _).mp h.property).2]
    simp only [ATG.at_mark,born.trans (Nat.le_add_right k r),true_and,ite_not]
  unfold exitClock
  simp_rw [eq]
  rw [← Finset.sum_mul,sample.total,one_mul]

theorem mark_retained (frame : (ATG.geometry ν i k).Occurrences r u → Motion)
    (sign : (ATG.geometry ν i k).Occurrences r u → Bool) :
    retainedClock (ATG.geometry ν i k) r u sample frame sign = if caught ν i u.val (k+r) then 0 else 1 := by
  have e := fourth_partition (ATG.geometry ν i k) r u sample frame sign
  rw [mark_exit] at e
  change _ + _ = (1:ℝ) at e
  split at e
  · next h => rw [if_pos h]; exact add_right_cancel (e.trans (zero_add _).symm)
  · next h => rw [if_neg h]; exact (add_zero _).symm.trans e

end Marks


theorem exit_capacity (ν : History.Law) (i k r : ℕ)
    (u : (ATG.geometry ν i k).X []) (sample : (ATG.geometry ν i k).Sampling r) :
    exitClock (ATG.geometry ν i k) r u sample =
      (ATG.geometry ν i k).capacity r u u := by
  rw [mark_exit,ATG.capacity_formula,Matrix.diagonal_apply_eq]

theorem clock_crossing (hs : 0 < slope) (a b : Γ) (i k r : ℕ)
    (u : (ATG.geometry K.law i k).X []) (sample : (ATG.geometry K.law i k).Sampling r) :
    exitClock (ATG.geometry K.law i k) r u sample = 1 ↔
      ∃ h < k+r, u.val ≤ h ∧ crosses B a b i u.val h := by
  rw [exit_capacity,capacity_crossing B hs]

def elapsedCharge (ν : History.Law) (i k : ℕ)
    (sample : (ATG.geometry ν i k).Sampling 1) :=
  ∑ u : (ATG.geometry ν i k).X [], exitClock (ATG.geometry ν i k) 1 u sample *
    (radius (i+u.val) - radius (i+k))

theorem elapsed_exact (ν : History.Law) (i k : ℕ)
    (sample : (ATG.geometry ν i k).Sampling 1) :
    elapsedCharge ν i k sample = Survivor.waitingBefore ν i k := by
  have eq : ReCut.exits ν i k = (free ν i k).filter (fun j => caught ν i j (k+1)) := by
    ext j
    rw [ReCut.exits,Finset.mem_sdiff,Finset.mem_filter]
    refine and_congr_right fun hj => ?_
    have le := ((ATG.at_mark ν i j k).mp hj).1.trans (Nat.le_succ k)
    rw [ATG.at_mark,and_iff_right le,not_not]
  rw [elapsedCharge,Survivor.waitingBefore,eq,Finset.sum_filter,
    ← Finset.sum_attach (free ν i k) (fun j => if caught ν i j (k+1) then
      radius (i+j) - radius (i+k) else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mark_exit,ite_mul,one_mul,zero_mul]

theorem carrier_payment (hg : g.IsSimple) (hs : 0 < slope) {i : ℕ}
    (fit : radius i ≤ traceRadius) (sample : ∀ k, (ATG.geometry K.law i k).Sampling 1) :
    BddAbove (Set.range (ATG.price K.law i)) ↔
      ¬ Tendsto (gridHigh S.spectrum) atTop (𝓝 0) ∧
        Summable (fun k => elapsedCharge K.law i k (sample k)) := by
  simp_rw [elapsed_exact,grid_iff S hg hs,ATG.raw_payment K hg hs fit]


section Adelic
open PisotSpec.AdelicSadic SadicGeomContext
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {F : Family d} (seq : ℕ → F.ι) (hd : 2 ≤ d) (axis : Fin d)
    {I J : Type} [DecidableEq I] [DecidableEq J] (G : Geometry I J ℝ)
local notation "Ctx" => canonicalCtx F

def cylinderLaw (w : ShiftSpace F seq) (k : ℕ) :=
  ProbabilityTheory.cond (Ctx).haar (decoded seq hd axis (record seq w k))

theorem cylinder_live :
    ∀ᵐ y ∂(Ctx).haar, ∀ k, IsProbabilityMeasure
      (cylinderLaw seq hd axis ((Ctx).decode seq hd axis rfl y) k) := by
  filter_upwards [past_live seq hd axis] with y live k
  exact ProbabilityTheory.cond_isProbabilityMeasure (live k)

/-- Every level uses the same phase space. The event map can distinguish
all admissible histories and need not have independent increments. -/
def phaseSampling (w : ShiftSpace F seq) (k r : ℕ)
    (live : IsProbabilityMeasure (cylinderLaw seq hd axis w k))
    (address : (Ctx).GroupSpace → G.level r)
    (events : ∀ h, MeasurableSet (address ⁻¹' {h})) : G.Sampling r where
  weight h := (cylinderLaw seq hd axis w k).real (address ⁻¹' {h})
  nonneg _ := measureReal_nonneg
  total := by
    rw [sum_measureReal_preimage_singleton _ (fun h _ => events h)]
    simp

theorem phase_exit_zero (w : ShiftSpace F seq) (k r : ℕ)
    (live : IsProbabilityMeasure (cylinderLaw seq hd axis w k))
    (address : (Ctx).GroupSpace → G.level r)
    (events : ∀ h, MeasurableSet (address ⁻¹' {h})) (u : G.X []) :
    exitClock G r u (phaseSampling seq hd axis G w k r live address events) = 0 ↔
      ∀ h : G.level r, cylinderLaw seq hd axis w k (address ⁻¹' {h}) ≠ 0 →
        G.defect h.val u.val = 0 := by
  have p (h : G.level r) := G.B_pos _ ((G.mem_level r _).mp h.property).1
  have nn (h : G.level r) : 0 ≤ (phaseSampling seq hd axis G w k r live address events).weight h * G.lostTime u.val h.val :=
    mul_nonneg measureReal_nonneg (div_nonneg
      (G.defect_nonneg u.property _ ((G.mem_level r _).mp h.property).1) (p h).le)
  rw [exitClock,Finset.sum_eq_zero_iff_of_nonneg (fun h _ => nn h)]
  simp only [phaseSampling,Geometry.lostTime,Finset.mem_univ,forall_const,mul_eq_zero,
    div_eq_zero_iff,measureReal_def,ENNReal.toReal_eq_zero_iff]
  constructor
  · intro h a nz
    exact ((h a).resolve_left (not_or.mpr ⟨nz,measure_ne_top _ _⟩)).resolve_right (p a).ne'
  · intro h a
    by_cases z : cylinderLaw seq hd axis w k (address ⁻¹' {a}) = 0
    · exact Or.inl (Or.inl z)
    exact Or.inr (Or.inl (h a z))


theorem phase_carrier (extend : ∀ h, G.Adm h → (G.A h).Nonempty)
    (w : ShiftSpace F seq) (depth : ℕ → ℕ)
    (live : ∀ r, IsProbabilityMeasure (cylinderLaw seq hd axis w (depth r)))
    (address : ∀ r, (Ctx).GroupSpace → G.level r)
    (events : ∀ r h, MeasurableSet (address r ⁻¹' {h}))
    (support : ∀ r h, cylinderLaw seq hd axis w (depth r) (address r ⁻¹' {h}) ≠ 0) :
    (∃ u : G.X [], ∀ r, exitClock G r u
      (phaseSampling seq hd axis G w (depth r) r (live r) (address r) (events r)) = 0) ↔
        ∃ T, G.Closed T := by
  rw [← (G.level_carrier extend).2.2.1]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u.val,u.property,fun a adm => ?_⟩
    let z : G.level a.length := ⟨a,(G.mem_level _ _).mpr ⟨adm,rfl⟩⟩
    exact (phase_exit_zero seq hd axis G w _ _ _ _ _ u).mp (h a.length) z (support _ z)
  · rintro ⟨u,mem,h⟩
    refine ⟨⟨u,mem⟩,fun r => (phase_exit_zero seq hd axis G w _ _ _ _ _ _).mpr ?_⟩
    exact fun a _ => h _ ((G.mem_level r _).mp a.property).1


/-- A Wilson directive records one tick. Branching lives in the population
of indexed marks. No hypothesis about which directives are sampled is needed. -/
theorem wilson_support (w : ShiftSpace F seq) (k : ℕ)
    (live : IsProbabilityMeasure (cylinderLaw seq hd axis w k))
    (ν : History.Law) (i b r : ℕ)
    (address : (Ctx).GroupSpace → (ATG.geometry ν i b).level r)
    (h : (ATG.geometry ν i b).level r) :
    cylinderLaw seq hd axis w k (address ⁻¹' {h}) = 1 := by
  have uniq (z : (ATG.geometry ν i b).level r) : z.val = List.replicate r () :=
    Finset.mem_singleton.mp (ATG.unique_history ν i b r ▸ z.property :
      z.val ∈ ({List.replicate r ()} : Finset (List Unit)))
  have eq : address ⁻¹' {h} = Set.univ :=
    Set.eq_univ_of_forall fun x => Subtype.ext ((uniq (address x)).trans (uniq h).symm)
  rw [eq,measure_univ]

theorem wilson_phase_carrier (w : ShiftSpace F seq) (depth : ℕ → ℕ)
    (live : ∀ r, IsProbabilityMeasure (cylinderLaw seq hd axis w (depth r)))
    (ν : History.Law) (i b : ℕ)
    (address : ∀ r, (Ctx).GroupSpace → (ATG.geometry ν i b).level r)
    (events : ∀ r h, MeasurableSet (address r ⁻¹' {h})) :
    (∃ u : (ATG.geometry ν i b).X [], ∀ r, exitClock (ATG.geometry ν i b) r u
      (phaseSampling seq hd axis (ATG.geometry ν i b) w (depth r) r
        (live r) (address r) (events r)) = 0) ↔
      ∃ j ≤ b, ∀ r, ¬ caught ν i j (b+r) := by
  have ext : ∀ h, (ATG.geometry ν i b).Adm h → ((ATG.geometry ν i b).A h).Nonempty :=
    fun _ _ => Finset.univ_nonempty
  have pos r h := (wilson_support seq hd axis w _ (live r) ν i b r (address r) h).trans_ne one_ne_zero
  have t := (ATG.geometry ν i b).level_carrier ext
  rw [phase_carrier seq hd axis _ ext w depth live address events pos,
    ← t.2.2.1,← t.1,ATG.persistent_iff]


/-- Push the past-cylinder law onto the birth indices before measuring
the crossing. The same mark is followed for all subsequent depths. -/
theorem phase_mark_read (hs : 0 < slope) (a b : Γ)
    (w : ShiftSpace F seq) (k : ℕ)
    (live : IsProbabilityMeasure (cylinderLaw seq hd axis w k))
    (i d : ℕ) (mark : (Ctx).GroupSpace → (ATG.geometry K.law i d).X [])
    (fibers : ∀ j, MeasurableSet (mark ⁻¹' {j}))
    (r : ℕ) (sample : (ATG.geometry K.law i d).Sampling r) :
    (∑ j : (ATG.geometry K.law i d).X [],
      (cylinderLaw seq hd axis w k).real (mark ⁻¹' {j}) *
        exitClock (ATG.geometry K.law i d) r j sample) =
    (cylinderLaw seq hd axis w k).real
      {y | ∃ h < d+r, (mark y).val ≤ h ∧ crosses B a b i (mark y).val h} := by
  let hits := Finset.univ.filter (fun j : (ATG.geometry K.law i d).X [] =>
    caught K.law i j.val (d+r))
  have eq : {y | ∃ h < d+r, (mark y).val ≤ h ∧ crosses B a b i (mark y).val h} =
      mark ⁻¹' (↑hits : Set _) := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Finset.mem_coe,hits,Finset.mem_filter,
      Finset.mem_univ,true_and,observed_crossing B hs a b]
  rw [eq,← sum_measureReal_preimage_singleton hits (fun j _ => fibers j)]
  unfold hits
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by rw [mark_exit,mul_ite,mul_one,mul_zero]

end Adelic

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.fourth_partition
#print axioms NativePisotInterface.Singular.Past.Wilson.sector_partition
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_exit
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_retained
#print axioms NativePisotInterface.Singular.Past.Wilson.exit_capacity
#print axioms NativePisotInterface.Singular.Past.Wilson.clock_crossing
#print axioms NativePisotInterface.Singular.Past.Wilson.elapsed_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.carrier_payment
#print axioms NativePisotInterface.Singular.Past.Wilson.cylinder_live
#print axioms NativePisotInterface.Singular.Past.Wilson.phase_exit_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.phase_carrier
#print axioms NativePisotInterface.Singular.Past.Wilson.wilson_phase_carrier
#print axioms NativePisotInterface.Singular.Past.Wilson.phase_mark_read

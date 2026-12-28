import research.CausalCylinderMatrixPressure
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

open UV.Recut (radius radius_positive radius_small)
variable (hg : g.IsSimple)

/-- Ordered limits of determinants of the original Wilson readings.
The spatial separation tends to zero after both lattice limits. -/
def rawDet (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (d i : ℕ) :=
  limUnder atTop fun n => limUnder CloverSplit.nested fun z =>
    testDet d i (finiteGrid g slope m o d n (2*i) z)

include hs in
theorem raw_eq (d i : ℕ) : rawDet g slope m o d i = priceDet B Q d i := by
  have rows := ((test_cont d i).tendsto _).comp (collision_limit B Q hs d (states B.E.cut (2*i)))
  apply Tendsto.limUnder_eq
  refine rows.congr fun n => ?_
  exact (((test_cont d i).tendsto _).comp (on_grid B hs d n (2*i))).limUnder_eq.symm

def reading (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) :=
  Real.sqrt (rawDet g slope m o 1 i ^ 2 - rawDet g slope m o 2 i)

include B Q hs in
theorem one (i : ℕ) : rawDet g slope m o 1 i = axis S i := by
  rw [raw_eq B Q hs,priceDet,testDet,Matrix.det_unique,collision,Matrix.of_apply,
    if_pos rfl,Complex.ofReal_re,pow_one,full_size B Q]
  rfl

include B Q hs in
theorem two (i : ℕ) : rawDet g slope m o 2 i = discriminant S i := by
  rw [raw_eq B Q hs,priceDet,testDet]
  have eq := congrArg Complex.re (measured_det B Q hs i)
  rwa [Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re] at eq

include B Q hs in
theorem exact_value : reading g slope m o = price S := by
  funext i
  rw [reading,one B Q hs,two B Q hs,discriminant,sub_sub_cancel,Real.sqrt_sq (ordered B Q hs i).1]

include hs in
theorem family_capacity (i : ℕ) :
    IsLUB (Insert.insert 0 {δ | 0 < δ ∧ Pressure g slope m o i δ}) (sizeAt B Q i) := by
  constructor
  · rintro x (rfl|⟨pos,p⟩)
    · exact size_nonneg B Q i
    exact forced B Q hs pos p
  intro b ub
  have nn : 0 ≤ b := ub (Set.mem_insert _ _)
  by_contra! lt
  obtain ⟨v,l,h⟩ := exists_between lt
  have pos := nn.trans_lt l
  exact l.not_ge (ub (Set.mem_insert_of_mem _ ⟨pos,grid_pressure B Q hs pos h⟩))

include B Q hs in
theorem two_recovers_all (i : ℕ) :
    IsLUB (Insert.insert 0 {δ | 0 < δ ∧ Pressure g slope m o i δ})
      (rawDet g slope m o 1 i - reading g slope m o i) := by
  rw [one B Q hs,exact_value B Q hs,← balance_at B Q hs,add_sub_cancel_left]
  exact family_capacity B Q hs i

theorem profile_test {a : ℝ} (ap : 0 < a) :
    Tendsto (reading g slope m o) atTop (𝓝 a) ↔
      Tendsto (census (visible B Q hg hs)) atTop (𝓝 (a/40320)) := by
  rw [exact_value B Q hs,price_iff B Q hg hs ap]

theorem raw_grid_unique {c : ℝ} (cp : 0 < c) :
    Tendsto (reading g slope m o) atTop (𝓝 (target g/c^2)) ↔
      UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) := by
  have eq := LocalHull.calibrated_iff B Q hs hg (c := c)
  rw [calibratedBy,and_iff_right cp,and_iff_right cp] at eq
  rw [exact_value B Q hs]
  exact eq

#print axioms exact_value
#print axioms two_recovers_all
#print axioms profile_test

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent


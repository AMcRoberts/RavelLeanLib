import Foundations.Substitutions.WilsonTick.RavelSpatialMixed

/-! # Spatial placement in physical units for the shared trace family -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {α : Type*}

def spatialSchedule (g : GaugeGroup) (slope : ℝ) (x : α → Axis → ℝ) :
    SiteSchedule g slope α :=
  fun a N p => ⟨fun d => if d = timeAxis then (0 : ZMod (ravelLattice g slope N p).val) else
    (⌊((N:ℝ)+2) * x a d⌋ : ℤ),by simp; rfl⟩

theorem cell_position_limit (x : ℝ) :
    Tendsto (fun N : ℕ => ((N:ℝ)+2)⁻¹ * (⌊((N:ℝ)+2)*x⌋ : ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have l := h.inv_tendsto_atTop.const_sub x
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds ?_ ?_
  · intro N
    have dp : 0 < (N:ℝ)+2 := by positivity
    change x - ((N:ℝ)+2)⁻¹ ≤ ((N:ℝ)+2)⁻¹ * (⌊((N:ℝ)+2)*x⌋ : ℝ)
    rw [le_inv_mul_iff₀ dp,mul_sub,mul_inv_cancel₀ dp.ne']
    linarith [Int.lt_floor_add_one (((N:ℝ)+2)*x)]
  · intro N
    rw [inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ)+2)]
    exact Int.floor_le _

theorem centered_coordinate {l : ℕ+} {p N : ℕ} (hl : l.val = 2*((p+1)*(N+2)))
    {z : ℤ} (lo : -((p:ℝ)+1) < ((N:ℝ)+2)⁻¹ * (z:ℝ))
    (hi : ((N:ℝ)+2)⁻¹ * (z:ℝ) < (p:ℝ)+1) :
    ZMod.valMinAbs (z : ZMod l.val) = z := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl,?_⟩
  have dp : 0 < (N:ℝ)+2 := by positivity
  rw [lt_inv_mul_iff₀ dp] at lo
  rw [inv_mul_lt_iff₀ dp] at hi
  rw [mem_Ioc,hl]
  constructor
  · have e : -(2*(((p:ℝ)+1)*((N:ℝ)+2))) < (z:ℝ)*2 := by linarith
    exact_mod_cast e
  · have e : (z:ℝ)*2 ≤ 2*(((p:ℝ)+1)*((N:ℝ)+2)) := by linarith
    exact_mod_cast e

variable (g : GaugeGroup) (slope : ℝ) (x : α → Axis → ℝ)

theorem spatial_coordinate_limit (a : α) {i : Axis} (hi : i ≠ timeAxis)
    {p : ℕ} (fit : |x a i| < (p:ℝ)+1) (m n : ℕ → ℕ) (hm : StrictMono m) :
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) m hm
    Tendsto (fun j => C.place j p ((spatialSchedule g slope x a (m j) p).val +
      tsite (ravelLattice g slope (m j) p) (n j)) i) atTop (𝓝 (x a i)) := by
  intro C
  have b := (cell_position_limit (x a i)).comp hm.tendsto_atTop
  refine b.congr' ?_
  obtain ⟨lo,up⟩ := abs_lt.mp fit
  filter_upwards [b.eventually (lt_mem_nhds lo),b.eventually (gt_mem_nhds up)] with j l h
  let z := ⌊((m j:ℝ)+2)*x a i⌋
  have e := centered_coordinate (l := ravelLattice g slope (m j) p) (z := z)
    (ravel_lattice_even slope (m j) p) l h
  change ((m j:ℝ)+2)⁻¹ * (z:ℝ) = (((m j+2:ℕ):ℝ))⁻¹ *
    (ZMod.valMinAbs (((spatialSchedule g slope x a (m j) p).val +
      tsite (ravelLattice g slope (m j) p) (n j)) i) : ℝ)
  rw [Pi.add_apply,tsite,Pi.single_eq_of_ne hi,add_zero]
  simp only [spatialSchedule,if_neg hi,Nat.cast_add,Nat.cast_ofNat]
  rw [e]

theorem temporal_coordinate_limit (a : α) {p : ℕ} (m k : ℕ → ℕ) (hm : StrictMono m)
    {t : ℝ} (fit : t ∈ timeRange p)
    (lim : Tendsto (fun j => oddTraceTime (m j) (k j)) atTop (𝓝 t)) :
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) m hm
    Tendsto (fun j => C.place j p ((spatialSchedule g slope x a (m j) p).val +
      tsite (ravelLattice g slope (m j) p) (2*k j+1)) timeAxis) atTop (𝓝 t) := by
  intro C
  refine lim.congr' ?_
  filter_upwards [lim.eventually (lt_mem_nhds fit.1),lim.eventually (gt_mem_nhds fit.2)] with j l h
  let z : ℤ := (2*k j+1:ℕ)
  have e : ((m j:ℝ)+2)⁻¹ * (z:ℝ) = oddTraceTime (m j) (k j) := by
    unfold z oddTraceTime
    rw [Int.cast_natCast,div_eq_inv_mul]
  have c := centered_coordinate (l := ravelLattice g slope (m j) p) (z := z)
    (ravel_lattice_even slope (m j) p) (by rw [e]; linarith [Nat.cast_nonneg (α := ℝ) p])
    (by rw [e]; exact h)
  change oddTraceTime (m j) (k j) = (((m j+2:ℕ):ℝ))⁻¹ *
    (ZMod.valMinAbs (((spatialSchedule g slope x a (m j) p).val +
      tsite (ravelLattice g slope (m j) p) (2*k j+1)) timeAxis) : ℝ)
  rw [Pi.add_apply,(spatialSchedule g slope x a (m j) p).property,zero_add,tsite,
    Pi.single_eq_same,Nat.cast_add (m j),Nat.cast_ofNat,← e]
  unfold z at c
  rw [Int.cast_natCast] at c
  rw [c]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spatial_coordinate_limit
#print axioms Foundations.Substitutions.WilsonTick.temporal_coordinate_limit

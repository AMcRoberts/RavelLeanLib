import research.CausalCylinderCrossing

/-! The reciprocal energy scale at Wilson births on the shared record. -/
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

def entryEnergy (r : ℝ) := threshold ⌈r⁻¹⌉₊

theorem entry_grid (n : ℕ) : entryEnergy (radius n) = threshold (n+1) := by
  rw [entryEnergy,radius,inv_inv,← Nat.cast_succ,Nat.ceil_natCast]

theorem entry_balance (n : ℕ) :
    radius n * entryEnergy (radius n) = (1 + radius n) * targetMean (n+1) := by
  rw [entry_grid,threshold,radius,radius]
  push_cast
  rw [div_inv_eq_mul]
  field_simp

theorem entry_limit :
    Tendsto (fun n => radius n * entryEnergy (radius n)) atTop (𝓝 8) := by
  have h : Tendsto (fun n => SpectralBalance.depth (n+1)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    simp only [radius,inv_inv]
    exact tendsto_atTop_mono (fun n => (Nat.cast_le.mpr (Nat.le_succ n)).trans
      (le_add_of_nonneg_right zero_le_one)) tendsto_natCast_atTop_atTop
  simp only [entry_balance,targetMean]
  simpa using ((radius_small.const_add 1).mul
    ((h.inv_tendsto_atTop.const_mul 2).const_sub 8))

section Observer
open PisotSpec PisotSpec.Subst JointSpectral JointSpectral.Observer
open Foundations.Substitutions.YangMills.Spectral
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)
    (v : Thread) (k : ℕ) (t : ℤ)
local notation "Geom" => returnGeometry R len ex tr
local notation "Root" => startingVertex R len ex tr
local notation "Slots" => Ravel.LevelCarrier.Geometry.Occurrences Geom k Root

def clockFourth :=
  ∑ a : Slots, let τ := (Geom).clockTime k Root a
               signal R len ex tr v k t a ^ 4 * volume.real (diamond τ) * unitVolume * τ

theorem clockFourth_exact : clockFourth R len ex tr v k t = ovLen ℓ R.root := by
  rw [clockFourth,← recorded_time R v len ex tr k t]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg (· ^ 4) (signal_time R len ex tr v k t a)
  rw [mul_pow,mul_pow,show Real.sqrt unitVolume ^ 4 =
    (Real.sqrt unitVolume ^ 2)^2 by ring,Real.sq_sqrt unitVolume_pos.le] at h
  dsimp only
  rw [volume_exact (time_positive R len ex tr k a)]
  rw [mul_assoc _ _ unitVolume,mul_assoc _ unitVolume unitVolume,← sq,← mul_assoc,h]
  split
  · rw [one_pow,one_mul]
  · rw [zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul]


/-- Each slot has its own inertial frame, location and physical time.
The clock weights come from the occupied branch before integration. -/
def observerEnergy (Q : Translation B) (frame : Slots → Motion)
    (loc : Slots → Γ) (time : Slots → ℝ) (x : CrossTime.sectorSpace B) :=
  (∑ a : Slots, let τ := (Geom).clockTime k Root a
                signal R len ex tr v k t a ^ 4 *
                  volume.real (cell (frame a) τ) * unitVolume * τ *
                  ‖Q.op (loc a) (time a) x‖^2) / ovLen ℓ R.root

theorem observer_isometry (Q : Translation B) (frame : Slots → Motion)
    (loc : Slots → Γ) (time : Slots → ℝ) (x : CrossTime.sectorSpace B) :
    observerEnergy B R len ex tr v k t Q frame loc time x = ‖x‖^2 := by
  have pos := ovLen_pos len.1 (tr.overlap _ R.mem)
  rw [observerEnergy,div_eq_iff pos.ne',mul_comm,← clockFourth_exact R len ex tr v k t,
    clockFourth,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  have hp := time_positive R len ex tr k a
  rw [cell_volume _ hp,volume_exact hp,(Q.op _ _).norm_map]

theorem observer_diagonal (Q : Translation B) (frame : Slots → Motion)
    (loc : Slots → Γ) (time : Slots → ℝ) (i : ℕ) :
    zoomWeight (UV.Recut.radius i) *
      observerEnergy B R len ex tr v k t Q frame loc time
        (includeAt B 0 (traceState B.E.cut (half_pos (radius_positive i)))) =
      diagonal K.law i := by
  rw [observer_isometry,exact_diagonal K,(includeAt B 0).norm_map]
  have e := B.E.gram _ _ (half_pos (radius_positive i)) (half_pos (radius_positive i))
  rw [inner_self_eq_norm_sq_to_K,B.E.U.norm_map,add_halves] at e
  apply congrArg (zoomWeight (UV.Recut.radius i) * ·)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e


open Foundations.Substitutions.Model Foundations.Substitutions.YangMills
variable {l : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : CompletePacket (Fin l) V ℝ) (Q : Translation B)

def localExit (frame : Slots → Motion) (loc : Slots → Γ) (time : Slots → ℝ)
    (j : P.NC) (x : CrossTime.sectorSpace B) :=
  observerEnergy B R len ex tr v k t Q frame loc time
    (returnedState B P Q x 0 j - returnedState B P Q x k j)

theorem localExit_exact (frame : Slots → Motion) (loc : Slots → Γ) (time : Slots → ℝ)
    (j : P.NC) (x : CrossTime.sectorSpace B) :
    localExit B R len ex tr v k t P Q frame loc time j x =
      (1 - P.ncKernel.survival () k j)^2 * ‖x‖^2 := by
  rw [localExit,observer_isometry,transfer_iterate,transfer_iterate,lifted,lifted,
    ← sub_smul,← Complex.ofReal_sub,norm_smul,shift_norm,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

theorem moving_release [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (j : ℕ → P.NC) :
    Tendsto (fun i => (1 - P.ncKernel.survival () i (j i))^2) atTop (𝓝 1) := by
  have access := (Ravel.History.escape P).mp
    (((Ravel.History.mass_reduction P).2.1.mp gap).1)
  have vanish := PisotAbsorption.surviving_tendsto_zero P access
  have h : Tendsto (fun i => P.ncKernel.survival () i (j i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanish
      (fun i => P.ncKernel.survival_nonneg () i (j i))
      (fun i => PisotSpec.SourceMassBudget.le_peak _ (j i))
  simpa only [sub_zero,one_pow] using (h.const_sub 1).pow 2

theorem release_unique [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (node : ℕ → P.NC) :
    ∃! b : ℝ, 0 < b ∧ Tendsto (fun i => (1 - P.ncKernel.survival () i (node i))^2)
      atTop (𝓝 b) :=
  ⟨1,⟨one_pos,moving_release P gap node⟩,
    fun _ h => tendsto_nhds_unique h.2 (moving_release P gap node)⟩


theorem measured_release (frame : Slots → Motion) (loc : Slots → Γ) (time : Slots → ℝ)
    (j : P.NC) :
    zoomWeight (UV.Recut.radius k) *
      localExit B R len ex tr v k t P Q frame loc time j
        (includeAt B 0 (traceState B.E.cut (half_pos (radius_positive k)))) =
      (1 - P.ncKernel.survival () k j)^2 * diagonal K.law k := by
  rw [localExit_exact,mul_left_comm,
    ← observer_diagonal B R len ex tr v k t Q frame loc time k,observer_isometry]

variable (K : Record (allWords D A) W S row base rows)

theorem release_law [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (hg : g.IsSimple) (hs : 0 < slope) (node : ℕ → P.NC) (b : ℝ) :
    Tendsto (fun i => (1 - P.ncKernel.survival () i (node i))^2 * diagonal K.law i)
      atTop (𝓝 b) ↔ UVRead S.timeRead b := by
  rw [← diagonal_law K hg hs]
  have pay := moving_release P gap node
  constructor
  · intro h
    have lim := h.div pay one_ne_zero
    rw [div_one] at lim
    apply lim.congr'
    filter_upwards [pay.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with i nz
    exact mul_div_cancel_left₀ _ (ne_of_gt nz)
  · intro h
    have lim := pay.mul h
    rw [one_mul] at lim
    exact lim

end Observer

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.entry_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.clockFourth_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.observer_isometry
#print axioms NativePisotInterface.Singular.Past.Wilson.observer_diagonal
#print axioms NativePisotInterface.Singular.Past.Wilson.moving_release
#print axioms NativePisotInterface.Singular.Past.Wilson.measured_release
#print axioms NativePisotInterface.Singular.Past.Wilson.release_law
#print axioms NativePisotInterface.Singular.Past.Wilson.release_unique

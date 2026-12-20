import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVInheritance

/-! # Ordered common-grid placement through the existence endpoint

The complete finite prefix lies on a single original row. No divisibility
of the requested volume sequence is needed. The order of the mesh and
volume filters is retained. The final implication lists the still required
estimates and the construction of the physical hierarchy.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {i j k : ℕ}

namespace UV.Recut.SpectralBalance

def orderedPair (N p k R : ℕ) : Prop :=
  R ≤ oddScale (radius (k+1)) N ∧
  oddAddress N (radius (k+1)) < oddAddress N (radius k) ∧
  oddAddress N (radius k) ≤ (p+1)*(N+2)

theorem pair_eventually (L : Joint g slope m o F G) (fit : radius k ≤ traceRadius)
    (R : ℕ) : ∀ᶠ a in nested, orderedPair (m a.2) (o a.1) k R := by
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have wide : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp fine)
  have p := radius_positive k
  have q := radius_positive (k+1)
  filter_upwards [(wide.const_mul_atTop (tick_pos k)).eventually_gt_atTop 2,
    (wide.const_mul_atTop q).eventually_ge_atTop (2*(R:ℝ))] with a gap room
  let N := m a.2
  have start : R ≤ oddScale (radius (k+1)) N := by
    apply Nat.le_floor
    change (R:ℝ) ≤ radius (k+1)*((N:ℝ)+2)/2
    change 2*(R:ℝ) ≤ radius (k+1)*((N:ℝ)+2) at room
    linarith only [room]
  have ordered : oddAddress N (radius (k+1)) < oddAddress N (radius k) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold oddAddress
    change 2 < (radius k-radius (k+1))*((N:ℝ)+2) at gap
    linarith only [gap,(oddScale_bounds q.le N).2,(oddScale_bounds p.le N).1]
  exact ⟨start,ordered,(address_fit p fit).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (o a.1)))⟩

/-- An arbitrary resolution floor, volume floor and mesh floor may be
imposed simultaneously on all previously placed pairs. -/
theorem Forest.common_row (P : Forest g slope m o i)
    (L : Joint g slope m o F G) (fit : radius i ≤ traceRadius)
    (J R V M : ℕ) :
    ∃ᶠ a in nested, V ≤ o a.1 ∧ M ≤ m a.2 ∧ ∀ j ≤ J,
      orderedPair (m a.2) (o a.1) (i+P.atLevel j) R ∧
      placed g slope m o a (i+j) (i+P.atLevel j) (P.floor j) := by
  have ord := (eventually_all_finset (Finset.range (J+1))).mpr (fun j _ =>
    pair_eventually L ((radius_anti (Nat.le_add_right i (P.atLevel j))).trans fit) R)
  have large := ((L.volumeMono.tendsto_atTop.comp nested_volume).eventually_ge_atTop V).and
    ((L.meshMono.tendsto_atTop.comp nested_mesh).eventually_ge_atTop M)
  apply (P.prefixes J).mp
  filter_upwards [large,ord] with a hi matchAll all
  exact ⟨hi.1,hi.2,fun j hj =>
    ⟨matchAll j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),all j hj⟩⟩

/-- An entry on a refined grid can be read without a normalization
factor. The two unscaled clover correlations use one Wilson probability. -/
theorem same_measure (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) :
    ∀ᶠ a in nested, ∀ j k b, placed g slope m o a j k b →
      let N := m a.2
      let p := o a.1
      Real.exp (threshold (j+1)*tick k) * raw g slope N p (oddAddress N (radius k)) ≤
        raw g slope N p (oddAddress N (radius (k+1))) := by
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (regular_grid hg hs)] with a reg j k b h
  have cost := h.2.2
  simp only [sample,atTime,read] at cost
  rw [mul_left_comm] at cost
  exact le_of_mul_le_mul_left cost (pow_pos (reg (o a.1)).1 2)

end UV.Recut.SpectralBalance

namespace Assembly
open UV.Recut.SpectralBalance Bands.Wordwise

/-- A single comparison schedule, shared by all depths, measured in
physical time. It contains neither a coefficient nor a candidate phase. -/
def PaidRows (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ i : ℕ, UV.Recut.radius i ≤ traceRadius ∧
    ∃ P : Forest g slope m o i, Summable P.waits

namespace Row
variable (S : Row g slope m o hm F)

theorem paid_calibration (hg : g.IsSimple) (hs : 0 < slope)
    (paid : PaidRows g slope m o) :
    S.spectrum ≠ 0 ∧ ∃ c, S.Calibrated c := by
  obtain ⟨i,fit,P,sum⟩ := paid
  have R := S.pair.spectral
  have L := S.pair.axial
  obtain ⟨A,ap,law⟩ := P.positive_coefficient hg hs L R fit sum
  have nz' : S.spectrum ≠ 0 := by
    have eq := P.prefixes 0
    have small := (UV.Recut.radius_anti (Nat.le_add_right i (P.atLevel 0))).trans fit
    exact (placed_limit (j := i+0) L R (P.positive 0) small
      (eq.mono fun _ h => h 0 le_rfl)).1
  exact ⟨nz',S.scale hg hs ⟨A,ap,law⟩⟩

theorem paid_completion (hg : g.IsSimple) (hs : 0 < slope)
    (tails : MobileFailure g slope m o → TailControl g slope m o)
    (pay : S.Wilson → PaidRows g slope m o)
    (realize : S.Wilson → (∃ c, S.Calibrated c) →
      ∃ c, S.Calibrated c ∧ S.Realized c) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  have all : S.Wilson := S.words.resolve_right fun bad => tail_exclusion (tails bad) bad
  obtain ⟨c,cal,ready⟩ := realize all (S.paid_calibration hg hs (pay all)).2
  exact S.finish hg all cal ready

/-- Failure of calibration on a genuine row forces bounded physical
readings or nonsummable delays for every complete comparison schedule.
All schedules in the second case admit arbitrarily fine common placements. -/
theorem price_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (fit : UV.Recut.radius i ≤ traceRadius) :
    (∃ c, S.Calibrated c) ∨ BddAbove (range (S.timeRead ∘ UV.Recut.radius)) ∨
      (Nonempty (Forest g slope m o i) ∧ ∀ P : Forest g slope m o i,
        ¬ Summable P.waits ∧ ∀ K : ℕ, ∃ j, j+K < P.atLevel j) :=
  (refinement_alternative hg hs S.pair.axial S.pair.spectral fit).imp_left (S.scale hg hs)

end Row

/-- Sufficient independent construction data. The mesh and row selection
without the three extra inputs is supplied by `selection`. -/
theorem joint_of_ordered_rows
    (input : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (model g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F,
          (MobileFailure g slope m (p ∘ q) → TailControl g slope m (p ∘ q)) ∧
          (S.Wilson → PaidRows g slope m (p ∘ q)) ∧
          (S.Wilson → (∃ c, S.Calibrated c) → ∃ c, S.Calibrated c ∧ S.Realized c)) :
    JointExistence := by
  intro g hg
  obtain ⟨slope,hs,m,hm,F,reg,_,orders⟩ := input g hg
  refine ⟨model g slope m hm,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,tails,pay,realize⟩ := orders p hp
  exact ⟨q,hq,S.paid_completion hg hs tails pay realize⟩

end Assembly
end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.Forest.common_row
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.same_measure
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.joint_of_ordered_rows


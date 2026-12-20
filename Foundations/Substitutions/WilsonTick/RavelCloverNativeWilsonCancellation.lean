import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonMatched
/-! # Cancellation at a common Pisot first-entry boundary -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct.Block
variable {g : GaugeGroup} {slope : ℝ} {i : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target} (B : Block P) (F : Forest P) (b : Fin F.roots)

/-- The response moved across a cohort boundary by ordering the cells.
The same real number occurs on the two sides of the cut. -/
def credit (R : ℕ → ℝ) (d : ℕ) := B.u F b d * R 0 - R d

theorem boundary_step (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) (d : ℕ) :
    let R := B.left F b g slope N p i w
    B.firstCharge F b g slope N p i w d =
      F.released b B.clock d * (geometric i w - R 0) +
        B.credit F b R d - B.credit F b R (d+1) := by
  dsimp only [credit,firstCharge]
  rw [← B.release F b]
  ring

/-- Opposite signs at the identical interior boundaries. Only the
terminal credit remains, with the favorable sign. -/
theorem cancel_inside (nc : ¬ coincident (F.seed b))
    (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) (k : ℕ) :
    let R := B.left F b g slope N p i w
    (∑ d ∈ Finset.range k, B.firstCharge F b g slope N p i w d) =
      (1-B.u F b k)*(geometric i w - R 0) - B.credit F b R k := by
  dsimp only
  induction k with
  | zero => simp [credit,B.u_zero F b nc]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,B.boundary_step]
    rw [← B.release F b]
    ring

theorem credit_series (R : ℕ → ℝ) (order : ∀ d, 0 ≤ R d ∧ R d ≤ B.u F b d * R 0) :
    Summable (B.credit F b R) ∧ ∀ d, 0 ≤ B.credit F b R d := by
  have nn (d) : 0 ≤ B.credit F b R d := sub_nonneg.mpr (order d).2
  refine ⟨Summable.of_nonneg_of_le nn (fun d => ?_)
    ((hasSum_geometric_of_lt_one B.nn B.lt).mul_right (R 0)).summable,nn⟩
  exact (sub_le_self _ (order d).1).trans
    (mul_le_mul_of_nonneg_right (B.shrink F b d) (order 0).1)

/-- Even the infinite cancellation is legitimate. No rearrangement of a
conditionally converging series and no interchange of grid limits occurs. -/
theorem all_entries (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested,
      let M := B.firstCharge F b g slope (m a.2) (o a.1) i w
      let T := strip g slope (m a.2) (o a.1) i w
      Summable M ∧ HasSum M (geometric i w - T) ∧
        ∀ k, (∑ d ∈ Finset.range k, M d) ≤ max 0 (geometric i w - T) := by
  filter_upwards [B.left_exact F b hs C fit nc w long] with a h
  let R := B.left F b g slope (m a.2) (o a.1) i w
  let M := B.firstCharge F b g slope (m a.2) (o a.1) i w
  let Δ := geometric i w - R 0
  obtain ⟨sm,nn⟩ := B.credit_series F b R h.2
  have total : Summable M := by
    have sh := (summable_nat_add_iff 1).mpr sm
    exact (((F.release_series b B.clock).mul_right Δ).add sm |>.sub sh).congr
      fun d => (B.boundary_step F b g slope (m a.2) (o a.1) i w d).symm
  have vanish : Tendsto (B.u F b) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one B.nn B.lt)
      (fun d => (B.range_u F b d).1) (fun d => B.shrink F b d)
  have eql (k : ℕ) : (∑ d ∈ Finset.range k, M d) =
      (1-B.u F b k)*Δ - B.credit F b R k :=
    B.cancel_inside F b nc _ _ _ _ _ _ _
  have lim := (((vanish.const_sub 1).mul_const Δ).sub sm.tendsto_atTop_zero)
  rw [sub_zero,sub_zero,one_mul] at lim
  have eq : ∑' d, M d = Δ := tendsto_nhds_unique total.hasSum.tendsto_sum_nat
    (lim.congr fun k => (eql k).symm)
  dsimp only at h ⊢
  rw [← h.1]
  have summed : HasSum M Δ := by rw [← eq]; exact total.hasSum
  refine ⟨total,summed,fun k => ?_⟩
  change (∑ d ∈ Finset.range k, M d) ≤ max 0 Δ
  rw [eql]
  apply (sub_le_self _ (nn k)).trans
  rcases le_total Δ 0 with neg|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (B.range_u F b k).2)
      neg).trans (le_max_left _ _)
  exact (mul_le_of_le_one_left pos (sub_le_self _ (B.range_u F b k).1)).trans (le_max_right _ _)

def height (G : ℝ → ℝ) (t : ℝ) := Real.log (zoomWeight t) + Real.log (1+G t)

def ends (G : ℝ → ℝ) (i : ℕ) (w : ℕ × ℕ) :=
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  (height G (middle j n), height G (radius n))

def drop (G : ℝ → ℝ) (i : ℕ) (w : ℕ × ℕ) :=
  max 0 ((ends G i w).1 - (ends G i w).2)

theorem drop_formula (G : ℝ → ℝ) (i : ℕ) (w : ℕ × ℕ) :
    drop G i w = max 0 (geometric i w - logRatio G i w) := by
  unfold drop ends height logRatio geometric
  dsimp only
  congr 1
  ring

theorem matched_upper (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (L : List (ℕ × ℕ)) (long : ∀ w ∈ L, 8 ≤ w.2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in nested, B.matched F b g slope (m a.2) (o a.1) i L ≤
      (L.map (drop S.timeRead i)).sum + ε := by
  induction L with
  | nil => intro ε pos; simp [matched,pos.le]
  | cons w L ih =>
    intro ε pos
    have large := long w List.mem_cons_self
    have lim := (tendsto_const_nhds (x := (0:ℝ))).max
      ((strip_limit hs C fit w large).const_sub (geometric i w))
    filter_upwards [ih (fun z hz => long z (List.mem_cons_of_mem _ hz)) _ (half_pos pos),
      B.all_entries F b hs C fit nc w large,
      lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos pos)))] with a tail head small
    have one := (head.2.2 (B.stopAt i w)).trans small.le
    rw [List.map_cons,List.sum_cons,drop_formula]
    unfold matched at tail ⊢
    rw [List.map_cons,List.sum_cons]
    linarith only [one,tail]

end GridProduct.Block
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner

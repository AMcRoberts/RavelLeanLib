import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVDepth

/-! # Placing the signed comparison on the original Wilson rows

All comparisons inside a level use the same volume, coupling and mesh.
The eligible index may change with the row. A finite intersection over the
eligible positions is taken only after fixing the physical level.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {C : ℝ} {i j n : ℕ}

def rowValue (g : GaugeGroup) (slope : ℝ) (N p j : ℕ) :=
  zoomWeight (radius j) * raw g slope N p (oddAddress N (radius j))

def eligible (C : ℝ) (n j : ℕ) :=
  j < n ∧ radius j ≤ traceRadius ∧ lag j n * depth n ^ 2 ≤ C

def reach (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (C : ℝ) (n : ℕ) :=
  ∃ᶠ a in nested, ∃ j, eligible C n j ∧
    rowValue g slope (m a.2) (o a.1) j ≤ rowValue g slope (m a.2) (o a.1) (j+1)

/-- A single nonzero reading at fixed positive separation, expressed using
the same envelope as the lattice field. This asks for no UV estimate. -/
def anchored (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ t ∈ Ioc (0:ℝ) traceRadius, ∃ b > (0:ℝ), ∃ᶠ a in nested,
    b * envelope g slope (m a.2) (o a.1) ≤
      raw g slope (m a.2) (o a.1) (oddAddress (m a.2) t)

theorem anchor_iff (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) : anchored g slope m o ↔ ρ ≠ 0 := by
  obtain ⟨cut,_,_,_,eq,_⟩ := R
  obtain ⟨_,_,env⟩ := scale_bounds hg hs
  have bound := (L.meshMono.tendsto_atTop.comp nested_mesh).eventually env
  have norm (N p : ℕ) (e : 0 < envelope g slope N p) (t : ℝ) :
      atTime g slope N p t = raw g slope N p (oddAddress N t) / envelope g slope N p := by
    rw [atTime,read,scale,inv_pow,Real.sq_sqrt e.le,div_eq_inv_mul]
  constructor
  · rintro ⟨t,tm,b,bp,hi⟩ z
    have q := fixed L tm.1 (tm.2.trans_lt radius_lt)
    rw [eq t tm.1,z,energyRead,integral_zero_measure] at q
    obtain ⟨a,high,e,small⟩ := (hi.and_eventually
      (bound.and (q.eventually (gt_mem_nhds bp)))).exists
    have pos := (e (o a.1)).2.1
    rw [sample,norm (m a.2) _ pos] at small
    exact small.not_ge ((le_div_iff₀ pos).mpr high)
  intro nz
  have p := read_pos cut nz radius_pos
  have h := fixed L radius_pos radius_lt
  rw [eq _ radius_pos] at h
  refine ⟨_,⟨radius_pos,le_rfl⟩,_,half_pos p,Eventually.frequently ?_⟩
  filter_upwards [bound,h.eventually (lt_mem_nhds (half_lt_self p))] with a e b
  have pos := (e (o a.1)).2.1
  rw [sample,norm (m a.2) _ pos] at b
  exact (le_div_iff₀ pos).mp b.le

theorem raw_order {N p : ℕ} (j : ℕ) :
    rowValue g slope N p j ≤ rowValue g slope N p (j+1) →
      zoomWeight (radius j)*atTime g slope N p (radius j) ≤
        zoomWeight (radius (j+1))*atTime g slope N p (radius (j+1)) := by
  intro e
  unfold rowValue at e
  rw [atTime,atTime,read,read,mul_left_comm (zoomWeight _),mul_left_comm (zoomWeight (radius (j+1)))]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

theorem no_match_run (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (nz : ρ ≠ 0) (bad : ¬ Covered G C n) :
    ∀ᶠ a in nested, ∀ j, eligible C n j →
      rowValue g slope (m a.2) (o a.1) (j+1) < rowValue g slope (m a.2) (o a.1) j := by
  obtain ⟨cut,_,_,_,eq,_⟩ := R
  have each (j) (hj : j ∈ Finset.range n) :
      ∀ᶠ a in nested, eligible C n j →
        rowValue g slope (m a.2) (o a.1) (j+1) < rowValue g slope (m a.2) (o a.1) j := by
    by_cases h : eligible C n j
    · obtain ⟨_,fit,price⟩ := h
      have p := radius_positive j
      have q := radius_positive (j+1)
      have sm := (radius_anti (Nat.le_succ j)).trans fit
      have positive : 0 < G (radius j) := (eq _ p).symm ▸ read_pos cut nz p
      have strict : zoomWeight (radius (j+1))*G (radius (j+1)) <
          zoomWeight (radius j)*G (radius j) := by
        by_contra! e
        exact bad ⟨j,Finset.mem_range.mp hj,fit,⟨positive,e⟩,price⟩
      have small := (fixed L q (sm.trans_lt radius_lt)).const_mul (zoomWeight (radius (j+1)))
      have large := (fixed L p (fit.trans_lt radius_lt)).const_mul (zoomWeight (radius j))
      filter_upwards [small.eventually_lt large strict] with a lt _
      exact lt_of_not_ge (fun e => lt.not_ge (raw_order j e))
    exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [eventually_all_finset (Finset.range n) |>.mpr each] with a h j e
  exact h j (Finset.mem_range.mpr e.1) e

theorem row_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (base : anchored g slope m o)
    (cp : 0 ≤ C) (fit : radius i ≤ traceRadius) (rows : ∀ n ≥ i, reach g slope m o C n) :
    ∃ A : ℝ, UVRead G A ∧ 0 < tilt ρ i * Real.exp (-fund (10*C) i) ∧
      tilt ρ i * Real.exp (-fund (10*C) i) ≤ A := by
  have nz := (anchor_iff hg hs L R).mp base
  apply covered_positive hg hs L R cp fit
  intro n hi
  by_contra notCovered
  obtain ⟨a,⟨j,h,e⟩,bad⟩ := ((rows n hi).and_eventually
    (no_match_run L R nz notCovered)).exists
  exact (bad j h).not_ge e

theorem alternative (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ A : ℝ, 0 < A ∧ UVRead G A) ∨
    (∀ t : ℝ, 0 < t → G t = 0) ∨
    (∀ C > (0:ℝ), ∀ i, ∃ n ≥ i, ∀ᶠ a in nested, ∀ j, eligible C n j →
      rowValue g slope (m a.2) (o a.1) (j+1) < rowValue g slope (m a.2) (o a.1) j) := by
  by_cases zero : ρ = 0
  · right; left
    obtain ⟨_,_,_,_,eq,_⟩ := R
    intro t tp
    simp [eq t tp,zero,energyRead]
  by_cases good : ∃ A : ℝ, 0 < A ∧ UVRead G A
  · exact .inl good
  right; right
  intro C cp i
  obtain ⟨k,ki,small⟩ := ((eventually_ge_atTop i).and
    (radius_small.eventually (gt_mem_nhds radius_pos))).exists
  by_contra h
  apply good
  obtain ⟨A,law,lo,hi⟩ := covered_positive hg hs L R cp.le small.le (fun n nk => by
    by_contra bad
    exact h ⟨n,ki.trans nk,no_match_run L R zero bad⟩)
  exact ⟨A,lo.trans_le hi,law⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.row_positive
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.alternative


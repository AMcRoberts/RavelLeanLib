import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVAncestry

/-! # First passages on a common ordered Wilson refinement

Each finite prefix is placed on one grid. Both ends of every comparison,
and every earlier comparison, use exactly the same measure. The grid
filter takes the mesh limit first at fixed volume. The schedule of
positions is fixed before the grid is chosen.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {i j k : ℕ}

/-- Each member is a pair of original odd addresses with the same
normalization. The first reading is bounded away from zero. -/
def placed (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (a : ℕ × ℕ) (j k : ℕ) (b : ℝ) :=
  let X := sample g slope m o a
  1 ≤ oddScale (radius (k+1)) (m a.2) ∧
  b ≤ X (radius k) ∧
  Real.exp (threshold (j+1)*tick k) * X (radius k) ≤ X (radius (k+1))

structure Forest (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) where
  atLevel : ℕ → ℕ
  later : ∀ j, j ≤ atLevel j
  floor : ℕ → ℝ
  positive : ∀ j, 0 < floor j
  prefixes : ∀ J : ℕ, ∃ᶠ a in nested,
    ∀ j ≤ J, placed g slope m o a (i+j) (i+atLevel j) (floor j)

theorem placed_limit (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    {b : ℝ} (bp : 0 < b) (fit : radius k ≤ traceRadius)
    (visits : ∃ᶠ a in nested, placed g slope m o a j k b) :
    ρ ≠ 0 ∧ threshold (j+1) ≤ speed ρ (k+1) := by
  have kp := radius_positive k
  have tp := radius_positive (k+1)
  have x := fixed L kp (fit.trans_lt radius_lt)
  have y := fixed L tp ((radius_anti (Nat.le_succ k)).trans_lt (fit.trans_lt radius_lt))
  have gp : 0 < G (radius k) := by
    by_contra! bad
    obtain ⟨_,h,z⟩ := (visits.and_eventually (x.eventually (gt_mem_nhds (bad.trans_lt bp)))).exists
    exact z.not_ge h.2.1
  have step : Real.exp (threshold (j+1)*tick k)*G (radius k) ≤ G (radius (k+1)) := by
    by_contra! bad
    obtain ⟨_,h,z⟩ := (visits.and_eventually (y.eventually_lt (x.const_mul _) bad)).exists
    exact z.not_ge h.2.2
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  rw [read _ kp] at gp
  have nz : ρ ≠ 0 := by
    rintro e
    rw [e,energyRead,integral_zero_measure] at gp
    exact lt_irrefl _ gp
  rw [read _ kp,read _ tp] at step
  have a := Real.log_le_log (mul_pos (Real.exp_pos _) gp) step
  rw [Real.log_mul (Real.exp_pos _).ne' gp.ne',Real.log_exp] at a
  refine ⟨nz,le_of_mul_le_mul_right ?_ (tick_pos k)⟩
  unfold tick speed at *
  linarith only [a,tangent cut hn nz tp kp]

namespace Forest
variable (P : Forest g slope m o i)

theorem settled (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (j : ℕ) :
    threshold (i+j+1) ≤ speed ρ (i+P.atLevel j+1) := by
  have f := (radius_anti (Nat.le_add_right i (P.atLevel j))).trans fit
  exact (placed_limit (j := i+j) L R (P.positive j) f
    ((P.prefixes j).mono fun _ h => h j le_rfl)).2

def waits (j : ℕ) := radius (i+j) - radius (i+P.atLevel j+1)

def clearance (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (paid : Summable P.waits) : Clearance ρ i where
  finish j := P.atLevel j+1
  later j := (P.later j).trans (Nat.le_succ _)
  paid j := by simpa only [Nat.add_assoc] using P.settled L R fit j
  finite := by unfold waits at paid; simpa only [Nat.add_assoc] using paid

theorem positive_coefficient (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (fit : radius i ≤ traceRadius) (paid : Summable P.waits) :
    ∃ A : ℝ, 0 < A ∧ UVRead G A := by
  obtain ⟨A,h,pos,lo⟩ := (P.clearance L R fit paid).positive hg hs L R fit
  exact ⟨A,pos.trans_le lo,h⟩

end Forest

/-- Every first passage is realized together with the earlier ones if
the physical axial readings are unbounded. No passage time bound is used. -/
theorem place_all (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) (growth : ¬ BddAbove (range (G ∘ radius))) :
    Nonempty (Forest g slope m o i) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  have nz : ρ ≠ 0 := by
    rintro e
    apply growth
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    simp [Function.comp_apply,read _ (radius_positive n),e,energyRead]
  have unbounded : ¬ BddAbove (range (speed ρ)) := by
    rintro ⟨M,b⟩
    have p := read_pos cut nz (radius_positive 0)
    have mp := (mean_nonnegative hn (radius 0)).trans (b (mem_range_self 0))
    apply growth
    refine ⟨Real.exp (Real.log (energyRead ρ (radius 0))+radius 0*M),?_⟩
    rintro _ ⟨n,rfl⟩
    rw [Function.comp_apply,read _ (radius_positive n)]
    apply (Real.log_le_iff_le_exp (read_pos cut nz (radius_positive n))).mp
    have d := tangent cut hn nz (radius_positive n) (radius_positive 0)
    have a := mul_le_mul (sub_le_self (radius 0) (radius_positive n).le)
      (show mean ρ (radius n) ≤ M from b (mem_range_self n))
      (mean_nonnegative hn _) (radius_positive 0).le
    linarith only [d,a]
  have hit (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ threshold (i+j+1) < speed ρ (i+k) := by
    have e : ∃ n, threshold (i+j+1) < speed ρ n := by
      by_contra! h
      exact unbounded ⟨_,by rintro _ ⟨n,rfl⟩; exact h n⟩
    obtain ⟨n,h⟩ := e
    exact ⟨max j n,le_max_left _ _,h.trans_le (monotone_speed cut hn (by omega))⟩
  choose k later crossed using hit
  let b := fun j => G (radius (i+k j))/2
  have gp (j) : 0 < G (radius j) := by
    rw [read _ (radius_positive j)]
    exact read_pos cut nz (radius_positive j)
  have each (j : ℕ) :
      ∀ᶠ a in nested, placed g slope m o a (i+j) (i+k j) (b j) := by
    let n := i+k j
    have rp := radius_positive n
    have tp := radius_positive (n+1)
    have sm : radius n < 1 := (radius_anti (Nat.le_add_right i (k j))).trans_lt
      (fit.trans_lt radius_lt)
    have small := (radius_anti (Nat.le_succ n)).trans_lt sm
    have price : Real.exp (threshold (i+j+1)*tick n)*G (radius n) < G (radius (n+1)) := by
      apply (Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (gp n)) (gp _)).mp
      rw [Real.log_mul (Real.exp_pos _).ne' (gp _).ne',Real.log_exp,read _ rp,read _ tp]
      have a := mul_lt_mul_of_pos_right (crossed j) (tick_pos n)
      change threshold (i+j+1)*tick n < speed ρ n*tick n at a
      unfold tick speed at a
      unfold tick
      linarith only [a,tangent cut hn nz rp tp]
    have x := fixed L rp sm
    have y := fixed L tp small
    have margin := (x.const_mul (Real.exp (threshold (i+j+1)*tick n))).eventually_lt y price
    have fine := (L.meshMono.tendsto_atTop.comp nested_mesh).eventually
      (oddScale_eventually tp (p := 0) (by simpa using small))
    filter_upwards [margin,x.eventually (lt_mem_nhds (half_lt_self (gp n))),fine] with a hi lo ticked
    exact ⟨ticked.1,lo.le,hi.le⟩
  refine ⟨k,later,b,fun j => half_pos (gp _),fun J => ?_⟩
  have e := (eventually_all_finset (Finset.range (J+1))).mpr (fun j _ => each j)
  exact (e.mono fun a h j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).frequently

theorem Forest.bounded_waits (P : Forest g slope m o i)
    {K : ℕ} (bound : ∀ j, P.atLevel j ≤ j+K) : Summable P.waits := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (budget_sum.mul_left ((K:ℝ)+1))
  · exact sub_nonneg.mpr (radius_anti (by have := P.later j; omega))
  have le := radius_anti (show i+P.atLevel j+1 ≤ i+j+(K+1) by
    have := bound j
    omega)
  have eq : radius (i+j) - radius (i+j+(K+1)) =
      ((K:ℝ)+1) * (radius (i+j)*radius (i+j+(K+1))) := by
    unfold radius
    push_cast
    field_simp
    ring
  unfold waits
  apply le_trans (b := radius (i+j)-radius (i+j+(K+1))) (by linarith only [le])
  rw [eq,allowance,sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (radius_anti (by omega)) (radius_anti (by omega))
    (radius_positive _).le (radius_positive _).le

/-- The selected volume and mesh are those of the original row. If the
physical readings are unbounded, absence of a paid refinement entails
infinite waiting cost on every simultaneous placement. -/
theorem refinement_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (fit : radius i ≤ traceRadius) :
    (∃ A : ℝ, 0 < A ∧ UVRead G A) ∨ BddAbove (range (G ∘ radius)) ∨
      (Nonempty (Forest g slope m o i) ∧
        ∀ P : Forest g slope m o i, ¬ Summable P.waits ∧
          ∀ K : ℕ, ∃ j, j+K < P.atLevel j) := by
  by_cases good : ∃ A : ℝ, 0 < A ∧ UVRead G A
  · exact Or.inl good
  by_cases slow : BddAbove (range (G ∘ radius))
  · exact Or.inr (Or.inl slow)
  refine Or.inr (Or.inr ⟨place_all L R fit slow,fun P => ?_⟩)
  have fail := fun h => good (P.positive_coefficient hg hs L R fit h)
  refine ⟨fail,fun K => ?_⟩
  by_contra! bounded
  exact fail (P.bounded_waits bounded)

end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.place_all
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.Forest.positive_coefficient
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.refinement_alternative


import Foundations.Substitutions.WilsonTick.RavelCloverNativePointLimit

/-! # A common continuous pair function from the original lattice reads -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H : Points 2 → ℂ}

structure PairFunction (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (H : Points 2 → ℂ) (K : Points 2 → ℂ) : Prop where
  cont : ContinuousOn K {x | genericPair x}
  lattice : ∀ x, genericPair x → PointLimit g slope m o x (K x)
  localized : ∀ x, genericPair x → ∀ ε > 0, ∃ r > 0, ∀ d : ℝ, d ≤ r →
    ∀ w : LocalTest x d, dist (average w H) (K x) < ε

theorem continuous_of_limit (P : PairLimit g slope m hm o H) {K : Points 2 → ℂ}
    (k : ∀ x, genericPair x → PointLimit g slope m o x (K x)) :
    ContinuousOn K {x | genericPair x} := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨r,rp,a⟩ := k x hx _ (half_pos he)
  refine ⟨r/2,half_pos rp,?_⟩
  intro y hy near
  obtain ⟨d,dp,b⟩ := k y hy _ (half_pos he)
  obtain ⟨w⟩ := local_test_exists (separated hy) (lt_min dp (half_pos rp))
  obtain ⟨i,⟨z,hz⟩,h1,h2⟩ := ((mass_witness P w).and (a.and b)).exists
  have small := lt_min_iff.mp (Metric.mem_ball.mp hz)
  have h := h1 z (Metric.mem_ball.mpr ((dist_triangle _ y _).trans_lt
    ((add_lt_add small.2 near).trans_eq (add_halves r))))
  have h' := h2 z (Metric.mem_ball.mpr small.1)
  rw [dist_comm] at h'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h' h).trans_eq (add_halves ε))

theorem function_exists (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (P : PairLimit g slope m hm o H) : ∃ K, PairFunction g slope m o H K := by
  classical
  let K := fun x => if hx : genericPair x then (point_limit hg hs L R P hx).choose else 0
  have eq (x : Points 2) (hx : genericPair x) :
      K x = (point_limit hg hs L R P hx).choose := dif_pos hx
  have a (x) (hx : genericPair x) : PointLimit g slope m o x (K x) := by
    rw [eq x hx]
    exact (point_limit hg hs L R P hx).choose_spec.1
  refine ⟨K,continuous_of_limit P a,a,fun x hx => ?_⟩
  rw [eq x hx]
  exact (point_limit hg hs L R P hx).choose_spec.2

theorem physical_pair (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (H K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ),
          PairLimit g slope m hm (p ∘ q) H ∧ PairFunction g slope m (p ∘ q) H K ∧
          Joint g slope m (p ∘ q) F G ∧ CloverSplit.Represents G ρ := by
  obtain ⟨m,hm,F,reg,mesh,v⟩ := joint_limit hg hs
  refine ⟨m,hm,F,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,⟨H,P⟩,G,L,ρ,R⟩ := v p hp
  obtain ⟨K,k⟩ := function_exists hg hs L R P
  exact ⟨q,hq,H,K,G,ρ,P,k,L,R⟩

theorem point_unique (P : PairLimit g slope m hm o H) {x : Points 2}
    (hx : genericPair x) {u v : ℂ} (a : PointLimit g slope m o x u)
    (b : PointLimit g slope m o x v) : u = v := by
  by_contra ne
  have hp := half_pos (dist_pos.mpr ne)
  obtain ⟨r,hr,e⟩ := a _ hp
  obtain ⟨d,hd,f⟩ := b _ hp
  exact (lt_irrefl _) ((close_compare P hx hr hd e f).trans_eq (add_halves _))


end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.physical_pair

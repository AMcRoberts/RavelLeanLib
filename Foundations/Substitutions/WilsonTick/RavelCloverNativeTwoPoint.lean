import Foundations.Substitutions.WilsonTick.RavelCloverNativeDensity

/-! # One two-point function for the lattice, the smears and the spectral comparison -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H K : Points 2 → ℂ}


theorem congruent_values (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (R : CloverSplit.Represents G ρ)
    (P : PairLimit g slope m hm o H) (k : PairFunction g slope m o H K)
    {x y : Points 2} (hx : genericPair x) (σ : Equiv.Perm Axis)
    (e : ∀ i, axisGap y (σ.symm i) = axisGap x i) : K x = K y := by
  have hy : genericPair y := by
    intro i
    have h := e (σ i)
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    exact hx _
  by_contra ne
  let ε := dist (K x) (K y)/4
  have ep : 0 < ε := div_pos (dist_pos.mpr ne) (by norm_num)
  obtain ⟨r,rp,h⟩ := congruent_oscillation hg hs L R hx σ e ep
  obtain ⟨a,ap,u⟩ := k.lattice x hx ε ep
  obtain ⟨b,bp,v⟩ := k.lattice y hy ε ep
  obtain ⟨s⟩ := local_test_exists (separated hx) (lt_min rp ap)
  obtain ⟨t⟩ := local_test_exists (separated hy) (lt_min rp bp)
  obtain ⟨j,⟨X,xx⟩,⟨Y,yy⟩,d,p,q⟩ :=
    ((mass_witness P s).and ((mass_witness P t).and (h.and (u.and v)))).exists
  obtain ⟨rx,ax⟩ := lt_min_iff.mp (Metric.mem_ball.mp xx)
  obtain ⟨ry,by'⟩ := lt_min_iff.mp (Metric.mem_ball.mp yy)
  have D := d X Y (Metric.mem_ball.mpr rx) (Metric.mem_ball.mpr ry)
  have A := p X (Metric.mem_ball.mpr ax)
  have B := q Y (Metric.mem_ball.mpr by')
  rw [dist_comm] at A
  let f := obs g slope (m j.2) (o j.1)
  have bad : dist (K x) (K y) < ε + (ε + ε) :=
    (dist_triangle _ (f X) _).trans_lt (add_lt_add A
      ((dist_triangle _ (f Y) _).trans_lt (add_lt_add_of_le_of_lt D B)))
  unfold ε at bad
  linarith [dist_pos.mpr ne]

theorem real_value (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (P : PairLimit g slope m hm o H) (k : PairFunction g slope m o H K)
    {x : Points 2} (hx : genericPair x) : (K x).im = 0 := by
  by_contra ne
  obtain ⟨a,ap,u⟩ := k.lattice x hx _ (abs_pos.mpr ne)
  obtain ⟨s⟩ := local_test_exists (separated hx) ap
  obtain ⟨j,⟨X,xx⟩,d,e⟩ := ((mass_witness P s).and (u.and
    ((L.meshMono.tendsto_atTop.comp nested_mesh).eventually (translate hg hs)))).exists
  have D := d X xx
  simp only [Function.comp_apply] at e
  rw [dist_comm,e _ X,dist_eq_norm] at D
  have bad := (Complex.abs_im_le_norm _).trans_lt D
  simp at bad

structure TwoPoint (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (hm : StrictMono m)
    (F : ℕ → ℝ → ℝ) (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) : Prop where
  smeared : PairLimit g slope m hm o K
  localRead : PairFunction g slope m o K K
  axial : Joint g slope m o F G
  spectral : CloverSplit.Represents G ρ
  real : ∀ x, genericPair x → (K x).im = 0
  symmetry : ∀ x y, genericPair x → ∀ σ : Equiv.Perm Axis,
    (∀ i, axisGap y (σ.symm i) = axisGap x i) → K x = K y
  variation : ∀ x y, genericPair x → genericPair y → K x ≠ K y →
    0 < ρ (Ioi 0) ∧ ∀ s t : ℝ, 0 < s → s < t → G t < G s

theorem two_point_exists (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ),
          TwoPoint g slope m (p ∘ q) hm F K G ρ := by
  obtain ⟨m,hm,F,reg,mesh,v⟩ := physical_pair hg hs
  refine ⟨m,hm,F,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,H,K,G,ρ,P,k,L,R⟩ := v p hp
  have same : PairFunction g slope m (p ∘ q) K K := by
    refine ⟨k.cont,k.lattice,fun x hx ε he => ?_⟩
    obtain ⟨r,rp,h⟩ := k.localized x hx ε he
    refine ⟨r,rp,fun d hd w => ?_⟩
    have eq : average w H = average w K := integral_congr_ae
      ((density_eq P k).mono fun y e => congrArg (w.test y * ·) e)
    rw [← eq]
    exact h d hd w
  refine ⟨q,hq,K,G,ρ,continuous_pair_limit P k,same,L,R,
    fun _ hx => real_value hg hs L P k hx,
    fun _ _ hx => congruent_values hg hs L R P k hx,fun x y hx hy ne => ?_⟩
  have pos := positive_weight hg hs L R P k hx hy ne
  refine ⟨pos,fun s t sp st => ?_⟩
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  rw [read s sp,read t (sp.trans st)]
  exact (strict_energy hn cut sp st).mpr pos

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.two_point_exists

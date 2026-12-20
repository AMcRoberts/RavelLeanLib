import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedThin

/-! # Uniform removal of the thin time band in both orders of limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {t : WilsonFamily.SeparatedTest 2} {f : C(Points 2, ℝ)} {v : Letters 2}

def Seam (p : ℕ) (t : WilsonFamily.SeparatedTest 2) (c : ℝ) :=
  ∀ x ∈ tsupport t, c ≤ ‖seamWeight p x‖

theorem seam_floor (hp : (family g slope).suitable p t) :
    ∃ c : ℝ, 0 < c ∧ Seam p t c :=
  weight_floor t _ (seam_cont p)
    (seam_ne (f := probe t) (p := p) ((box_iff g slope t p).mp hp))

theorem seam_free (ho : StrictMono o) (t : WilsonFamily.SeparatedTest 2) :
    ∀ᶠ j in atTop, Seam (o j) t 1 := by
  obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    clock_continuous.continuousOn
  filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_gt_atTop B]
    with j hj x hx
  change B < (o j:ℝ) at hj
  have u := (le_abs_self _).trans (show |clockDistance x| ≤ B from b x hx)
  have l : traceRadius ≤ (2*((o j:ℝ)+1)-clockDistance x)/2 := by
    linarith [radius_lt,Nat.cast_nonneg (α := ℝ) (o j)]
  simp [seamWeight,min_eq_left l,radius_pos.ne']

theorem remove_band (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (canon : ∀ i, v i ≠ some none) (sc : ∃ i, Scaled (v i))
    (flat : Eighth t) (guard : Guard t f) {c ε : ℝ} (cp : 0 < c) (ep : 0 < ε) :
    ∀ᶠ K in atTop, ∀ p, tsupport f ⊆ box p → Seam p t c →
      ∀ᶠ j in atTop, tailMass g slope v t K (m j) p ≤ ε := by
  obtain ⟨A,ap,small⟩ := flat
  obtain ⟨B,bp,b⟩ := clock_control_all hg hs v canon sc
  let M := B/c
  have mp : 0 < M := div_pos bp cp
  have up : Tendsto (fun J => (∫ x, pad f J x)*(A*M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (pad_limit guard).mul_const (A*M)
  obtain ⟨J,low⟩ := (up.eventually (gt_mem_nhds ep)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((J:ℝ)*M)]
    with K high p fit seam
  have row := (pad_sum_limit g slope J fit).mul_const (A*M)
  filter_upwards [hm.tendsto_atTop.eventually (row.eventually (gt_mem_nhds low)),
    hm.tendsto_atTop.eventually b] with j pay cap
  refine (pad_pays v ap mp small guard high ?_).trans pay.le
  intro z mem
  let y := locate (family g slope) (m j) p z
  have h : ‖clockWeight p y‖ * ‖entry g slope v (m j) p z‖ ≤ B := cap p z
  rw [clock_split,norm_mul,mul_right_comm] at h
  apply (le_div_iff₀ cp).mpr
  exact (mul_le_mul_of_nonneg_left (seam _ mem) (by positivity)).trans h

theorem eighth_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (v : Letters 2) (t : WilsonFamily.SeparatedTest 2) (flat : Eighth t) :
    Tight g slope m o v t := by
  by_contra bad
  obtain ⟨can,_⟩ := reduce_failure hg hs hm ho bad
  have sc : ∃ i, Scaled ((promote ∘ v) i) := can.2.2.1
  apply bad
  apply tight_mono hm (compression hg hs v)
  constructor
  · intro p hp ε ep
    obtain ⟨f,guard,fit⟩ := guard_in t hp
    obtain ⟨c,cp,seam⟩ := seam_floor hp
    exact (remove_band hg hs hm can.2.1 sc flat guard cp ep).mono fun _ h => h p fit seam
  intro ε ep
  obtain ⟨p,hp⟩ := (box_eventually (probe t) ho).exists
  obtain ⟨f,guard,fit⟩ := guard_in t ((box_iff g slope t _).mpr hp)
  filter_upwards [remove_band hg hs hm can.2.1 sc flat guard one_pos ep] with K h
  filter_upwards [seam_free ho t,eventually_ge_atTop p] with j seam le
  apply h _ _ seam
  intro x hx i a
  have q := fit hx i a
  have e : (o p:ℝ) ≤ o j := by exact_mod_cast ho.monotone le
  exact ⟨by linarith [q.1],by linarith [q.2]⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.eighth_tight

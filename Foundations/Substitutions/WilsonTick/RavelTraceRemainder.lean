import Foundations.Substitutions.WilsonTick.RavelEqualTimeReduction

/-! # A common representative of the four equal-time functions

The least suitable volume allows one representative per attained datum
to work in every box in which the original test can be used. The choice
is made before either refinement. It has no dependence on Wilson moments.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup}

abbrev AttainedData := Set.range evenData

def clockDatum (t : WilsonFamily.SeparatedTest 2) : AttainedData := ⟨_,t,rfl⟩

theorem larger_box (C : WilsonFamily g) {p q : ℕ} (le : p ≤ q)
    {t : WilsonFamily.SeparatedTest 2} (fit : C.suitable p t) : C.suitable q t := by
  have b : ((C.period p).val:ℝ) ≤ (C.period q).val :=
    Nat.cast_le.mpr (C.periodStrict.monotone le)
  intro x hx i d
  exact ⟨by linarith [fit hx i d],by linarith [fit hx i d]⟩

theorem representative_exists (C : WilsonFamily g) :
    ∃ R : AttainedData → WilsonFamily.SeparatedTest 2,
    (∀ d, evenData (R d) = d.val) ∧
    (∀ t p, C.suitable p t → C.suitable p (R (clockDatum t))) := by
  classical
  let fits := fun (d : AttainedData) p =>
    ∃ t : WilsonFamily.SeparatedTest 2, evenData t = d.val ∧ C.suitable p t
  have ex (d : AttainedData) : ∃ p, fits d p := by
    obtain ⟨t,ht⟩ := d.property
    have big (i : Fin 2) (a : Axis) :
        ∀ᶠ p in atTop, ∀ x ∈ tsupport t,
          -((C.period p).val / (2:ℝ)) < x i a ∧ x i a < (C.period p).val / (2:ℝ) := by
      obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        (show Continuous (fun x : Points 2 => x i a) by fun_prop).continuousOn
      filter_upwards [(tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop).eventually_gt_atTop
        (2*B)] with p hp x hx
      change 2*B < ((C.period p).val:ℝ) at hp
      have u := b x hx
      rw [Real.norm_eq_abs] at u
      exact abs_lt.mp (u.trans_lt (by linarith))
    obtain ⟨p,hp⟩ := (eventually_all.mpr fun i => eventually_all.mpr (big i)).exists
    exact ⟨p,t,ht,fun x hx i a => hp i a x hx⟩
  let R := fun d => (Nat.find_spec (ex d)).choose
  refine ⟨R,fun d => (Nat.find_spec (ex d)).choose_spec.1,fun t p hp => ?_⟩
  exact larger_box C (Nat.find_min' (ex (clockDatum t)) ⟨t,rfl,hp⟩)
    (Nat.find_spec (ex (clockDatum t))).choose_spec.2

def TraceRemainder (C : WilsonFamily g) (labels : Fin 2 → C.Token)
    (R : AttainedData → WilsonFamily.SeparatedTest 2) (order : ℕ → ℕ) (G : Points 2 → ℂ) :=
  ∀ t : WilsonFamily.SeparatedTest 2, let s := R (clockDatum t)
    Integrable (pairedDensity G (t-s)) volume ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t →
        Tendsto (fun n => C.smear n p labels t - C.smear n p labels s) atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (order j)) atTop (𝓝 (∫ x, pairedDensity G (t-s) x))

theorem wilson_equal_time_reduction (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∃ R : AttainedData → WilsonFamily.SeparatedTest 2,
    (∀ d, evenData (R d) = d.val) ∧
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m,
    let C := refineWilsonMesh (criticalFamily g slope) m hm
    WilsonRegularity C ∧
    (∀ t p, C.suitable p t → C.suitable p (R (clockDatum t))) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ G, TimePairConverges g slope m hm (p ∘ q) G ∧
        TraceRemainder C traceLabels R (p ∘ q) G := by
  obtain ⟨R,eq,ok⟩ := representative_exists (criticalFamily g slope)
  obtain ⟨m,hm,reg,limits⟩ := critical_pair_limits hg hs strictMono_id
  refine ⟨R,eq,m,hm,reg,ok,fun p hp => ?_⟩
  obtain ⟨q,hq,G,L⟩ := limits p hp
  refine ⟨q,hq,G,L,fun t => ?_⟩
  obtain ⟨i,row,mesh,vol⟩ := L.equal_data t (R (clockDatum t)) (eq (clockDatum t)).symm
  exact ⟨i,row,fun j h => mesh j h (ok t j h),vol⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_equal_time_reduction

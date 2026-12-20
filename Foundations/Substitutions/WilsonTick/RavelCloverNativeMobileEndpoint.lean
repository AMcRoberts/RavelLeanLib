import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileBarrier

/-! # A fixed-box endpoint loss forces two spectators at least half a period apart -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


theorem strict_fits {x : Points d} (mem : x ∈ tsupport t)
    (hp : (family g slope).suitable p t) (edge : EndSupport i t)
    (strict : ∀ j ≠ i, ∀ k ≠ i, x j timeAxis - x k timeAxis < (p:ℝ)+1) :
    FitsCut v i p x := by
  obtain ⟨r,rp,_,sm,res⟩ := reserve_floor hp (clear_end edge)
  have pair (j k : Fin d) : ∀ᶠ a : ℝ in 𝓝[>] 0, j ≠ i → k ≠ i →
      offset i p x j + 2*a ≤ offset i p x k + ((p:ℝ)+1) := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ ne => (ne hj).elim
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ _ ne => (ne hk).elim
    have q := strict j hj k hk
    filter_upwards [Ioc_mem_nhdsGT (half_pos (sub_pos.mpr q))] with a ha _ _
    linarith [ha.2,offset_difference (p := p) edge mem hj hk]
  obtain ⟨a,⟨ap,ar⟩,all⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioc 0 r from
    Ioc_mem_nhdsGT rp).and (eventually_all.mpr fun j => eventually_all.mpr (pair j))).exists
  refine ⟨a,ap,timeAxis,.inl rfl,?_⟩
  rw [along_self]
  apply mobile_of_span (δ := a) (by linarith)
  · intro j ne
    constructor <;> linarith [res x mem j ne]
  exact fun j hj k hk => all j k hj hk

def WideWitness (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (i : Fin d) (v : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  ∃ p, (family g slope).suitable p t ∧ ¬ WithinHalf i p t ∧
    ∃ x ∈ tsupport t, PersistentAt g slope v t (fixedOrder m p) x ∧
      ¬ FitsCut (promote ∘ v) i p x ∧
      ∃ j ≠ i, ∃ k ≠ i, j ≠ k ∧ (p:ℝ)+1 ≤ x j timeAxis - x k timeAxis

theorem at_endpoint (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (bad : ¬ Tight g slope m o v t)
    (single : SingleScale (promote ∘ v) i) (edge : EndSupport i t) :
    WideWitness g slope m i v t := by
  have fixed : ¬ ∀ p, (family g slope).suitable p t →
      LocalControl g slope v t (tsupport t) (lossFilter (fixedOrder m p)) := by
    intro all
    refine bad ⟨fun p fit => ?_,outer_tight hg hs hm ho single edge⟩
    simpa only [fixedOrder,eventually_map] using
      (support_iff _).mp (all p fit)
  push Not at fixed
  obtain ⟨p,hp,loss⟩ := fixed
  have wide : ¬ WithinHalf i p t := by
    intro good
    apply loss
    rw [support_iff]
    simpa only [fixedOrder,eventually_map] using fixed_tight hg hs hm single hp
      (clear_end edge) ((span_iff edge).mpr good)
  obtain ⟨x,mem,persist⟩ := localize loss
  have fine : Tendsto Prod.fst (fixedOrder m p) atTop := by
    rw [fixedOrder,tendsto_map'_iff]
    exact hm.tendsto_atTop
  have miss : ¬ FitsCut (promote ∘ v) i p x := by
    apply no_cut hg hs fine persist single
    rw [fixedOrder,eventually_map]
    exact Eventually.of_forall fun _ => .inl rfl
  have fail := mt (strict_fits (v := promote ∘ v) mem hp edge) miss
  push Not at fail
  obtain ⟨j,hj,k,hk,b⟩ := fail
  refine ⟨p,hp,wide,x,mem,persist,miss,j,hj,k,hk,?_,b⟩
  intro e
  subst k
  linarith [Nat.cast_nonneg (α := ℝ) p]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

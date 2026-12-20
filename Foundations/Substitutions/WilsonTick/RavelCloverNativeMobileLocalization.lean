import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileCover

/-! # Compact localization of Wilson concentration, keeping both limit orders -/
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


open CloverSplit (nested)

open scoped Classical in
def onSet (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (S : Set (Points d)) (K N p : ℕ) :=
  ∑ z : Sites g slope N p d,
    if (K:ℝ) < ‖entry g slope v N p z‖ ∧ locate (family g slope) N p z ∈ S then
      ‖contribution g slope v t N p z‖ else 0

theorem on_support (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) :
    onSet g slope v t (tsupport t) K N p = tailMass g slope v t K N p := by
  classical
  apply Finset.sum_congr rfl
  intro z _
  by_cases mem : locate (family g slope) N p z ∈ tsupport t
  · simp only [mem,and_true]
  have e : Recut.testWeights g slope t N p z = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport mem)
  simp [contribution,e]

variable {S T : Set (Points d)}

theorem on_mono (h : S ⊆ T) (K N p : ℕ) :
    onSet g slope v t S K N p ≤ onSet g slope v t T K N p := by
  classical
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · next ok => rw [if_pos ⟨ok.1,h ok.2⟩]
  split <;> positivity

theorem on_union (S T : Set (Points d)) (K N p : ℕ) :
    onSet g slope v t (S ∪ T) K N p ≤ onSet g slope v t S K N p + onSet g slope v t T K N p := by
  classical
  unfold onSet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · next ok =>
    rcases ok.2 with l|r
    · rw [if_pos ⟨ok.1,l⟩]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [add_comm,if_pos ⟨ok.1,r⟩]
      exact le_add_of_nonneg_right (by split <;> positivity)
  split_ifs <;> positivity

def LocalControl (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (S : Set (Points d)) (l : Filter (ℕ × ℕ × ℕ)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, onSet g slope v t S a.1 a.2.1 a.2.2 ≤ ε

def lossFilter (F : Filter (ℕ × ℕ)) := (atTop : Filter ℕ).curry F

theorem local_to_global {F : Filter (ℕ × ℕ)}
    (h : ∀ x ∈ tsupport t, ∃ U ∈ 𝓝 x, LocalControl g slope v t U (lossFilter F)) :
    LocalControl g slope v t (tsupport t) (lossFilter F) := by
  apply t.hasCompactSupport.isCompact.induction_on
    (p := fun S => LocalControl g slope v t S (lossFilter F))
  · intro ε ep
    filter_upwards with a
    simpa [onSet] using ep.le
  · intro S T st ok ε ep
    exact (ok ε ep).mono fun a e => (on_mono st _ _ _).trans e
  · intro S T s t' ε ep
    filter_upwards [s _ (half_pos ep),t' _ (half_pos ep)] with a l r
    exact (on_union _ _ _ _ _).trans ((add_le_add l r).trans_eq (add_halves _))
  · intro x hx
    obtain ⟨U,mem,ok⟩ := h x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds mem,ok⟩

def PersistentAt (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (F : Filter (ℕ × ℕ)) (x : Points d) :=
  ∀ U ∈ 𝓝 x, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ᶠ a in F, ε < onSet g slope v t U K a.1 a.2

theorem localize {F : Filter (ℕ × ℕ)}
    (bad : ¬ LocalControl g slope v t (tsupport t) (lossFilter F)) :
    ∃ x ∈ tsupport t, PersistentAt g slope v t F x := by
  classical
  have q := mt (local_to_global (F := F) (v := v) (t := t) (g := g) (slope := slope)) bad
  push Not at q
  obtain ⟨x,hx,no⟩ := q
  refine ⟨x,hx,fun U hu => ?_⟩
  have e := no U hu
  unfold LocalControl lossFilter at e
  simp only [eventually_curry_iff] at e
  push Not at e
  exact e

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

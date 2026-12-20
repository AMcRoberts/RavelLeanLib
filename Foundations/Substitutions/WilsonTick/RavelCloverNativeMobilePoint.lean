import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileLocalization

/-! # A single configuration and a single limit order witness failure at every neighborhood -/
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


open CloverSplit (nested nested_mesh nested_volume)

def fixedOrder (m : ℕ → ℕ) (p : ℕ) : Filter (ℕ × ℕ) :=
  Filter.map (fun j => (m j,p)) atTop

def volumeOrder (m o : ℕ → ℕ) : Filter (ℕ × ℕ) :=
  Filter.map (fun x : ℕ × ℕ => (m x.2,o x.1)) nested

theorem support_iff (F : Filter (ℕ × ℕ)) :
    LocalControl g slope v t (tsupport t) (lossFilter F) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ a in F, tailMass g slope v t K a.1 a.2 ≤ ε := by
  simp only [LocalControl,lossFilter,eventually_curry_iff,on_support]

theorem point_iff :
    ¬ Tight g slope m o v t ↔ ∃ x ∈ tsupport t,
      (∃ p, (family g slope).suitable p t ∧ PersistentAt g slope v t (fixedOrder m p) x) ∨
      PersistentAt g slope v t (volumeOrder m o) x := by
  have eq : Tight g slope m o v t ↔
      (∀ p, (family g slope).suitable p t →
        LocalControl g slope v t (tsupport t) (lossFilter (fixedOrder m p))) ∧
      LocalControl g slope v t (tsupport t) (lossFilter (volumeOrder m o)) := by
    simp only [support_iff,Tight,fixedOrder,volumeOrder,eventually_map,eventually_curry_iff]
  have clash {F : Filter (ℕ × ℕ)} {x : Points d} (_mem : x ∈ tsupport t)
      (h : PersistentAt g slope v t F x) (ok : LocalControl g slope v t (tsupport t) (lossFilter F)) :
      False := by
    obtain ⟨ε,ep,high⟩ := h univ univ_mem
    have same (K N p) : onSet g slope v t univ K N p = tailMass g slope v t K N p := by
      simp [onSet,tailMass]
    obtain ⟨K,hK,b⟩ := (high.and_eventually ((support_iff F).mp ok ε ep)).exists
    obtain ⟨a,e,f⟩ := (hK.and_eventually b).exists
    rw [same] at e
    exact e.not_ge f
  rw [eq,not_and_or]
  constructor
  · rintro (bad|bad)
    · push Not at bad
      obtain ⟨p,fit,q⟩ := bad
      obtain ⟨x,hx,persist⟩ := localize q
      exact ⟨x,hx,.inl ⟨p,fit,persist⟩⟩
    obtain ⟨x,hx,persist⟩ := localize bad
    exact ⟨x,hx,.inr persist⟩
  rintro ⟨x,hx,⟨p,fit,h⟩|h⟩
  · exact .inl fun ok => clash hx h (ok p fit)
  exact .inr (clash hx h)

theorem no_local_cap {x : Points d} {F : Filter (ℕ × ℕ)}
    (persist : PersistentAt g slope v t F x)
    {U : Set (Points d)} (neighborhood : U ∈ 𝓝 x) (B : ℝ) :
    ∃ᶠ a : ℕ × ℕ in F, ∃ z : Sites g slope a.1 a.2 d,
      locate (family g slope) a.1 a.2 z ∈ U ∧ t (locate (family g slope) a.1 a.2 z) ≠ 0 ∧
        B < ‖entry g slope v a.1 a.2 z‖ := by
  classical
  obtain ⟨ε,ep,high⟩ := persist U neighborhood
  obtain ⟨K,hK,b⟩ := (high.and_eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop B)).exists
  apply hK.mono
  rintro ⟨N,p⟩ e
  have h : onSet g slope v t U K N p ≠ 0 := (ep.trans e).ne'
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hz
  · next ok =>
    refine ⟨z,ok.2,?_,b.trans_lt ok.1⟩
    intro zero
    have wz : Recut.testWeights g slope t N p z = 0 := mul_eq_zero_of_right _ zero
    exact hz (by rw [contribution,wz,zero_mul,norm_zero])
  exact (hz rfl).elim

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

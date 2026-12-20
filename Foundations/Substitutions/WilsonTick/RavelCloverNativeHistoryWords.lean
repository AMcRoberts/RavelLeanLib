import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryJoint

/-! # Countable observation families of arbitrary Wilson words -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


structure Track (g : GaugeGroup) (slope : ℝ) where
  arity : ℕ
  time : Fin arity → Times
  space : ∀ N p : ℕ, Sites g slope N p arity

namespace Track

def sites (T : Track g slope) (N p : ℕ) : Sites g slope N p T.arity :=
  fun i => Function.update (T.space N p i) timeAxis (oddAddress N (T.time i).val)

theorem placed (L : Joint g slope m o F G) (T : Track g slope) :
    ∀ᶠ a in nested, ∀ i,
      let N := m a.2
      let p := o a.1
      let j := oddAddress N (T.time i).val
      siteTime (T.sites N p i) = j ∧ 2*j+5 ≤ (p+1)*(N+2) := by
  rw [eventually_all]
  intro i
  let t := (T.time i).val
  have tp : 0 < t := (T.time i).property
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (L.volumeMono.tendsto_atTop.comp nested_volume)
  filter_upwards [big.eventually_ge_atTop (2*t+7)] with a h
  let N := m a.2
  let p := o a.1
  let j := oddAddress N t
  change 2*t+7 ≤ (p:ℝ) at h
  have fit : 2*j+5 ≤ (p+1)*(N+2) := by
    have v : (j:ℝ) ≤ t*((N:ℝ)+2)+1 := (oddScale_bounds tp.le N).2
    have z := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)+2)
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) N] :
      2*(j:ℝ)+5 ≤ ((p:ℝ)+1)*((N:ℝ)+2))
  refine ⟨?_,fit⟩
  have small : j < (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    omega
  change siteTime (T.sites N p i) = j
  rw [siteTime,sites,Function.update_self]
  exact ZMod.val_natCast_of_lt small

theorem fits (L : Joint g slope m o F G) (T : Track g slope) :
    ∀ᶠ a in nested, Fits g slope (m a.2) (o a.1) (T.sites (m a.2) (o a.1)) := by
  filter_upwards [placed L T] with a h i
  have e := h i
  dsimp only at e
  rw [e.1]
  exact ⟨Nat.succ_pos _,by omega⟩

end Track

abbrev Family (g : GaugeGroup) (slope : ℝ) := ℕ → Track g slope

def observe (T : Family g slope) : Schedule g slope :=
  fun N p i => ⟨field g slope N p (advance ((T i).sites N p) 1),field_cont _ _ _ _ _⟩

def readWord (T : Family g slope) (N p i j : ℕ) :=
  moment g slope N p (join (advance ((T i).sites N p) 1) ((T j).sites N p))

theorem word_entry (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (T : Family g slope) (i j : ℕ) :
    ∀ᶠ a in nested, readWord T (m a.2) (o a.1) i j =
      (kernel (observe T) (m a.2) (o a.1) i j : ℂ) := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  filter_upwards [(T i).fits L,(T j).fits L,top.eventually env,top.eventually_ge_atTop 1]
    with a x y e h
  change 1 ≤ m a.2 at h
  have big : 3 ≤ (o a.1+1)*(m a.2+2) :=
    (show 3 ≤ m a.2+2 by omega).trans (le_mul_of_one_le_left (by omega) (by omega))
  exact field_plane e.2.2.1 big x.next_inside y

theorem word_limit (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {T : Family g slope} (v : Ordered (wilson (observe T)) m o row ν)
    {i j : ℕ} (hi : 0 < slack ν i) (hj : 0 < slack ν j) :
    Tendsto (fun a : ℕ × ℕ => readWord T (m a.2) (o a.1) i j)
      nested (𝓝 (decode ν i j : ℂ)) := by
  have h := recover (fun a : ℕ × ℕ => records_wilson (observe T) (m a.2) (o a.1))
    (L.meshMono.tendsto_atTop.comp nested_mesh) v.limit hi hj
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  exact (word_entry hg hs L T i j).mono fun a e => e.symm

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative

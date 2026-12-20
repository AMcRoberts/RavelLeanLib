import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedComplex

/-! # The same two diagonal budgets control all mixed plane products -/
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


def duo (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (a b : Letter)
    (x y : Site (ravelLattice g slope N p)) :=
  entry g slope ![a,b] N p ![x,y]

theorem duo_integral (a b : Letter) (x y : Site L) :
    duo g slope N p a b x y = ∫ U, (family g slope).insertion N p (basis a) x U *
      (family g slope).insertion N p (basis b) y U ∂law g slope N p := by
  unfold duo entry WilsonFamily.finiteMoment
  apply integral_congr_ae
  filter_upwards with U
  rw [Fin.prod_univ_two]
  rfl

theorem duo_swap (a b : Letter) (x y : Site L) :
    duo g slope N p a b x y = duo g slope N p b a y x := by
  rw [duo_integral,duo_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem duo_reflect (hz : 0 < traceNormalization g slope N)
    (sa : Scaled a) (sb : Scaled b) (ix : Interior (half N p) x) (iy : Interior (half N p) y) :
    duo g slope N p a b x (reflSite y) =
      (pairing g slope N p (realRead g slope N p a x) (realRead g slope N p b y) : ℂ) := by
  rw [duo_integral,pairing,reflForm,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  exact (congrArg₂ (· * ·) (real_pos hz sa ix U) (real_mir hz sb iy U)).trans (Complex.ofReal_mul _ _).symm

theorem plane_cap (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ p, ∀ x : Site (ravelLattice g slope N p),
      Interior (half N p) x → ∀ a, Scaled a → ∀ r : ℝ, 0 < r → r ≤ traceRadius →
        r ≤ (tickDistance (x-reflSite x):ℝ)/(2*((N:ℝ)+2)) →
        cost g slope N p (realRead g slope N p a x) ≤ B/r^8 := by
  obtain ⟨A,ap,cl⟩ := clover_strip hg hs
  obtain ⟨B,bp,tr⟩ := critical_placement_bound hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨max A B,lt_of_lt_of_le ap (le_max_left _ _),?_⟩
  filter_upwards [cl,tr,env,moment_one hg hs] with N h₁ h₂ e eq p x ix a sa r rp small gap
  have id : (cost g slope N p (realRead g slope N p a x) : ℂ) =
      duo g slope N p a a (reflSite x) x :=
    (duo_reflect e.2.2.1 sa sa ix ix).symm.trans (duo_swap a a _ _)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,id,le_div_iff₀' (by positivity)]
  rcases sa with rfl|rfl
  · have q : duo g slope N p none none (reflSite x) x =
        (pair g slope N p x (reflSite x) : ℂ) := eq p ![reflSite x,x]
    rw [q,Complex.norm_real,Real.norm_eq_abs]
    exact (h₁ p x (reflSite x) timeAxis r rp.le small gap).trans (le_max_left _ _)
  · have q : duo g slope N p traceLetter traceLetter (reflSite x) x =
        (traceDisplacement g slope (traceNormalization g slope) N p (x-reflSite x) : ℂ) :=
      ravelTraceMoment_at_pair slope _ N p (reflSite x) x
    rw [q,Complex.norm_real,Real.norm_eq_abs]
    exact (h₂ p _ r rp.le small gap).trans (le_max_right _ _)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

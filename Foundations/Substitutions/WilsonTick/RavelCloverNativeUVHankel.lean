import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVDrop

/-! # Shared positive Hankel forms for the full family of rescaled times -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


variable {U : Filter ℕ} [U.NeBot]

theorem gram_limit (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r)
    (fine : U ≤ atTop)
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun i => profile g slope N p r i t) U (𝓝 (G t)))
    {κ : Type} [Fintype κ] (t : κ → ℝ) (v : κ → ℝ) (tp : ∀ a, 0 < t a) :
    0 ≤ ∑ a, ∑ b, v a * v b * G (t a + t b) := by
  have pair (a b) : Tendsto (fun i => gram g slope N p r i (t a) (t b))
      U (𝓝 (G (t a+t b))) := by
    have q := (lim _ (add_pos (tp a) (tp b))).sub
      ((defect hg hs h (tp a) (tp b)).mono_left fine)
    simpa only [sub_zero,sub_sub_cancel] using q
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => (pair a b).const_mul (v a*v b))
  have all := eventually_all.mpr (fun a => valid h (tp a))
  filter_upwards [all.filter_mono fine] with i fit
  have b := reflection (g := g) hs.le (N i) (p i) (fun a => address N r i (t a))
    (fun a => by unfold address; omega)
    (fun a => by unfold address; have := (fit a).2; omega) v
  refine (mul_nonneg (by unfold zoomWeight; positivity : 0 ≤ zoomWeight (r i)) b).trans_eq ?_
  simp only [Finset.mul_sum,gram]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem hankel (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r)
    (fine : U ≤ atTop)
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun i => profile g slope N p r i t) U (𝓝 (G t)))
    (s a : ℝ) (sp : 0 < s) (ap : 0 < a) :
    HankelPositive (fun n => G (s+(n:ℝ)*a)) := by
  intro n k v
  let t := fun i : Fin k => (s+(n:ℝ)*a)/2 + i.val*a
  have pos (i) : 0 < t i := by unfold t; positivity
  have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val:ℕ):ℝ)*a := by
    unfold t
    push_cast
    ring
  simpa only [eq] using gram_limit hg hs h fine lim t v pos

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative

import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVDrift

/-! # Loss requires unbounded raw distortion on a single type of Wilson change -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def Repeated (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ → ℕ) (r : ℕ → ℝ) :=
  ∀ K > (0:ℝ), ∃ᶠ i in atTop, Drift g slope (N i) (p i) (A i) (B i) (r i) K

theorem reduce_factor {N p A B : ℕ} {t : ℝ}
    (a : Regular g slope N p) (b : Regular g slope A B)
    (mem : t ∈ Ioc (0:ℝ) traceRadius) {K H : ℝ} (le : H ≤ K)
    (drift : Drift g slope N p A B t K) : Drift g slope N p A B t H := by
  have pos {n p : ℕ} (reg : Regular g slope n p) {s : ℝ} (sm : s ∈ Ioc (0:ℝ) traceRadius) :
      0 ≤ unscaled g slope n p s := by
    have h := (reg.2.1 s sm).1
    have w := zoomWeight_pos sm.1 (sm.2.trans_lt radius_lt)
    unfold score at h
    rw [← mul_assoc] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos w (pow_pos reg.1 2))
  obtain ⟨s,sm,k,d⟩ := drift
  exact ⟨s,sm,k,lt_of_le_of_lt (mul_le_mul_of_nonneg_right le
    (mul_nonneg (pos b mem) (pos a sm))) d⟩

theorem one_change (hg : g.IsSimple) (hs : 0 < slope) {N p A B : ℕ → ℕ} {r : ℕ → ℝ}
    (run : Run g slope N p r) (ge : ∀ i, N i ≤ A i) (fine : Finer g slope G r A B)
    (zero : UVRead G 0) :
    Repeated g slope N p A p r ∨ Repeated g slope A p A B r := by
  by_contra! neither
  obtain ⟨no₁,no₂⟩ := neither
  unfold Repeated at no₁ no₂
  push Not at no₁ no₂
  obtain ⟨K,kp,hK⟩ := no₁
  obtain ⟨H,_,hH⟩ := no₂
  have top := tendsto_atTop_mono ge run.fine
  have bad := force hg hs run ge fine (show 0 ≤ max K H from kp.le.trans (le_max_left _ _)) zero (by simp)
  obtain ⟨i,loss,u,v,e,f⟩ := (bad.and (hK.and (hH.and ((run.fine.eventually
    (regular_grid hg hs)).and (top.eventually (regular_grid hg hs)))))).exists
  exact loss.elim (fun d => u (reduce_factor (e _) (f _) (run.domain i) (le_max_left _ _) d))
    (fun d => v (reduce_factor (f _) (f _) (run.domain i) (le_max_right _ _) d))

theorem raw_obstruction (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (inter : Intermediate g slope m o)
    (zero : UVRead G 0) :
    ∃ u v a b : ℕ → ℕ, ∃ r : ℕ → ℝ,
      Run g slope (m ∘ u) (o ∘ v) r ∧ Aligned g slope (m ∘ u) (o ∘ v) r G ∧
      (∀ i, m (u i) < m (a i) ∧ o (v i) < o (b i)) ∧
      Finer g slope G r (m ∘ a) (o ∘ b) ∧
      (Repeated g slope (m ∘ u) (o ∘ v) (m ∘ a) (o ∘ v) r ∨
       Repeated g slope (m ∘ a) (o ∘ v) (m ∘ a) (o ∘ b) r) := by
  obtain ⟨u,v,_,_,r,run,fit⟩ := aligned_run hg hs L R inter
  obtain ⟨a,b,bigger,fine⟩ := finer hg hs L R run
  exact ⟨u,v,a,b,r,run,fit,bigger,fine,one_change hg hs run (fun i => (bigger i).1.le) fine zero⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.raw_obstruction
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.coefficient_floor

import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodGrowth

/-! # Moving the insertion onto every shorter test word with its physical gaps intact -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem insert_window {x : Site l} {z : Chain l} (hx : Strip d c (fun _ : Fin 1 => x))
    (hz : Strip d H z.sites) (az : Apart (2*d+1) z.sites)
    (fit : c+H ≤ l.val) :
    Strip d (c+H) (push c x z).sites ∧ Apart (2*d+1) (push c x z).sites := by
  have a := hx.attach (H := c+H) (y := z.sites) (by simpa using hz)
    (Nat.le_add_right _ _) fit
  have e := attach_times (fun _ : Fin 1 => x) z.sites (c := c)
    (fun i => by have := hz i; omega)
  refine ⟨a,?_⟩
  change Apart (2*d+1) (attach c (fun _ : Fin 1 => x) z.sites)
  intro i j
  have t : siteTime x + d + 1 ≤ c := (hx 0).2
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;> intro ne
  · exact (ne (congrArg _ (Subsingleton.elim u v))).elim
  · rw [e.1,e.2]
    have := hz v
    omega
  · rw [e.2,e.1]
    have := hz u
    omega
  · rw [e.2,e.2]
    have h := az u v (fun eq => ne (congrArg (Fin.natAdd 1) eq))
    omega

def reverseWalk (c : ℕ) (x : Site l) (j : ℕ) : Chain l → ℕ → Chain l
  | z, 0 => z
  | z, k+1 => reverseWalk c x j (push c (turn c (side c x (j+k))) z) k

theorem reverse_count (c : ℕ) (x : Site l) (j : ℕ) (z : Chain l) (k : ℕ) :
    (reverseWalk c x j z k).count = k+z.count := by
  induction k generalizing z with
  | zero => simp [reverseWalk]
  | succ k ih => rw [reverseWalk,ih]; simp only [push]; omega

theorem move_many (hz : 0 < traceNormalization g slope N)
    (c : ℕ) (x : Site (ravelLattice g slope N p))
    (y z : Chain (ravelLattice g slope N p)) (j k : ℕ) :
    overlap g slope N p (walk c x y (j+k)) z =
    overlap g slope N p (walk c x y j) (reverseWalk c x j z k) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,walk,move_one hz,ih,reverseWalk]

theorem reverse_window {x : Site (ravelLattice g slope N p)}
    {z : Chain (ravelLattice g slope N p)} (j : ℕ)
    (hx : Strip d c (fun _ : Fin 1 => x)) (hz : Strip d H z.sites)
    (az : Apart (2*d+1) z.sites) (fit : k*c+H ≤ (ravelLattice g slope N p).val) :
    Strip d (k*c+H) (reverseWalk c x j z k).sites ∧
    Apart (2*d+1) (reverseWalk c x j z k).sites := by
  induction k generalizing z H with
  | zero => simpa only [zero_mul,zero_add,reverseWalk] using And.intro hz az
  | succ k ih =>
    rw [Nat.succ_mul,add_assoc] at fit ⊢
    have a := insert_window (reverse_side hx (by omega) (j+k)) hz az (by omega)
    rw [reverseWalk]
    exact ih a.1 a.2 fit

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

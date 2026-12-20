import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodBound

/-! # Every peeled insertion gains another inverse power against all shorter test words -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem multiply_gain {S : ℕ → ℝ} {γ : ℝ} (gp : 0 < γ) {j a : ℕ}
    (fit : j+a ≤ k) (grow : ∀ i < k, γ*S i < S (i+1)) :
    γ^a * S j ≤ S (j+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) gp.le).trans (grow _ (by omega)).le

theorem transferred_test (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y z : Chain (ravelLattice g slope N p)}
    {γ B : ℝ} (gp : 0 < γ) {j a : ℕ} (fit : j+a ≤ k)
    (grow : ∀ i < k, γ*profile g slope N p c x y i < profile g slope N p c x y (i+1))
    (fy : Fits g slope N p (walk c x y j).sites)
    (fz : Fits g slope N p (reverseWalk c x j z a).sites)
    (bd : diag g slope N p (reverseWalk c x j z a).sites ≤ B) :
    γ^a * (overlap g slope N p (walk c x y (j+a)) z)^2 ≤
      profile g slope N p c x y (j+a) * B := by
  rw [move_many hz]
  have e := mul_le_mul_of_nonneg_left (overlap_sq hs hz fy fz) (pow_nonneg gp.le a)
  rw [← mul_assoc] at e
  have h := multiply_gain gp fit grow
  exact e.trans (mul_le_mul h bd (diag_nn hs hz fz)
    ((mul_nonneg (pow_nonneg gp.le _) (diag_nn hs hz fy)).trans h))

open History
open CloverSplit (nested nested_mesh nested_volume)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

theorem lower_bound_uniform {r : ℕ} (lower : ∀ j ≤ r, ControlledArity g slope m o j)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) (R : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in nested,
      ∀ z : Chain (ravelLattice g slope (m a.2) (o a.1)), z.count ≤ r →
        Window g slope (m a.2) (o a.1) z.count R s z.sites →
          diag g slope (m a.2) (o a.1) z.sites ≤ B := by
  choose C cp h using fun j : Fin (r+1) => lower j.val (by omega) s sp sm R
  obtain ⟨i,_,le⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  refine ⟨C i,cp i,?_⟩
  filter_upwards [eventually_all.mpr h] with a small z size good
  let j : Fin (r+1) := ⟨z.count,by omega⟩
  exact (small j z.sites good).trans (le j (Finset.mem_univ j))

def ShortTest (g : GaugeGroup) (slope : ℝ) (N p c r k R : ℕ)
    (s γ B : ℝ) (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p)) :=
  ∀ (z : Chain (ravelLattice g slope N p)), Window g slope N p z.count R s z.sites →
    ∀ j a : ℕ, j+a ≤ k → z.count+a ≤ r →
      γ^a * (overlap g slope N p (walk c x y (j+a)) z)^2 ≤
        profile g slope N p c x y (j+a) * B

theorem all_short (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}
    {γ B s : ℝ} (gp : 0 < γ) {r R : ℕ}
    (hd : 1 ≤ oddScale s N) (hc : c ≤ R*(N+2))
    (hx : Strip (oddScale s N) c (fun _ : Fin 1 => x))
    (hy : Strip (oddScale s N) (R*(N+2)) y.sites)
    (fit : (k+1)*R*(N+2) ≤ half N p)
    (grow : ∀ i < k, γ*profile g slope N p c x y i < profile g slope N p c x y (i+1))
    (bound : ∀ z : Chain (ravelLattice g slope N p), z.count ≤ r →
      Window g slope N p z.count ((k+1)*R) s z.sites → diag g slope N p z.sites ≤ B) :
    ShortTest g slope N p c r k R s γ B x y := by
  intro z wz j a steps size
  have room (i : ℕ) (hi : i ≤ k) : i*c+R*(N+2) ≤ (k+1)*R*(N+2) := by
    rw [mul_assoc,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul hi hc) _
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have q := room a (by omega)
  obtain ⟨strip,apart⟩ := reverse_window j hx wz.1 wz.2 (q.trans (fit.trans hl))
  apply transferred_test hs hz gp steps grow
    (walk_fit hd hx hy ((room j (by omega)).trans fit))
    (strip_fit hd (strip_mono strip (q.trans fit)))
  exact bound _ (by rw [reverse_count]; omega) ⟨strip_mono strip q,apart⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

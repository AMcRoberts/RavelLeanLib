import Foundations.Substitutions.Evolution.CarrierTracks
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Localization of a specified pair of winning origins. -/
namespace Foundations.Substitutions.Evolution.TrackExtent
open CausalSectors BoundaryClock CarrierEntry AncestryMemory
open PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x a b : Addr n} {σ : Subst n} {β : ℝ}

/-- Recover the whole domain of one label by excluding lower competitors. -/
theorem basin (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hx : x ∈ S) :
    origin S u x = a ↔ a ∈ S ∧ a ≤ x ∧
    ∀ r ∈ S, observedLength u r < observedLength u a → ¬ r ≤ x := by
  obtain ⟨m,h,e⟩ := origin_spec u hx
  constructor
  · intro eq
    subst a
    exact ⟨m,h,fun r hr low le => low.not_ge (e ▸ first_le (u:=u) hr le)⟩
  · rintro ⟨ma,ha,ex⟩
    apply RefinementClock.time_injective det pol cost
    exact le_antisymm (e ▸ first_le (u:=u) ma ha) (le_of_not_gt (fun lt => ex _ m lt h))

/-- A pair can occupy only one layer normal to its edge. -/
theorem pinned (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hx : x ∈ S) (i : Fin n)
    (hy : x + Pi.single i 1 ∈ S)
    (different : origin S u x ≠ origin S u (x + Pi.single i 1)) :
    origin S u (x + Pi.single i 1) i = x i + 1 := by
  have h := (origin_spec u hy).2.1 i
  simp at h
  have lt := (switches det pol cost hx hy i rfl).mp different
  have back : ¬ origin S u (x + Pi.single i 1) i < ((x + Pi.single i (1:ℤ)) : Addr n) i :=
    fun e => lt.ne ((CarrierFeedback.winning_axis det pol cost hx hy i rfl).mpr e)
  simp at back
  omega

/-- Beneath a finite list of forbidden orthants, capping each coordinate
at its largest threshold is exact. -/
theorem capped (F : Set (Addr n)) (cap : Addr n) (bound : ∀ v ∈ F, v ≤ cap)
    (z : Addr n) : (∀ v ∈ F, ¬v ≤ z) ↔ ∀ v ∈ F, ¬v ≤ z ⊓ cap := by
  simp only [le_inf_iff]
  exact ⟨fun f v m h => f v m h.1,fun f v m h => f v m ⟨h,bound v m⟩⟩

/-- A single lane has bounded diameter in its step index at any fixed time. -/
theorem lane {t w base speed : ℝ} {i j : ℕ}
    (early : base + i * speed ≤ t) (late : t < base + j * speed + w) :
    ((i:ℝ) - j) * speed < w := by linarith

/-- Two free steps of positive duration allow arbitrarily many
simultaneous appearances, even on a subgrid of arbitrary stride M. -/
theorem broad {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (M N : ℕ) (hm : 0 < M) :
    ∃ k j : ℕ, 0 < k ∧ ∃ t : ℝ, ∀ h : ℕ, h ≤ N →
      let start := ((M*h*k : ℕ) : ℝ)*a + ((M*(N-h)*j : ℕ) : ℝ)*b
      start ≤ t ∧ t < start + w := by
  let A := (M:ℝ)*a
  let B := (M:ℝ)*b
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨m,large⟩ := exists_nat_gt (2*(N:ℝ)*B/w)
  have mp : 0 < m := by
    have h : (0:ℝ) < m := lt_of_le_of_lt (by positivity) large
    exact_mod_cast h
  obtain ⟨j,k,kp,_,err⟩ := Real.exists_int_int_abs_mul_sub_le (A/B) mp
  have small : 1/((m:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by
    have : (0:ℝ) < m := by exact_mod_cast mp
    linarith)
  have jp : 0 ≤ j := by
    by_contra! neg
    have h : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have pos : 0 < (k:ℝ)*(A/B) := by positivity
    linarith [(abs_le.mp err).2]
  have e : |(k:ℝ)*A-j*B| ≤ B/((m:ℝ)+1) := by
    have ee : |(k:ℝ)*(A/B)-j| * B ≤ (1/((m:ℝ)+1))*B :=
      mul_le_mul_of_nonneg_right err bp.le
    rw [← abs_of_pos bp,← abs_mul,abs_of_pos bp] at ee
    convert ee using 1
    · congr 1
      field_simp
    · ring
  refine ⟨k.toNat,j.toNat,by omega,(N:ℝ)*j*B+w/2,?_⟩
  intro h hn
  dsimp only
  have scale := (div_lt_iff₀ hw).mp large
  have tight : (N:ℝ)*(B/((m:ℝ)+1)) < w/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have he := (mul_le_mul (show (h:ℝ) ≤ N by exact_mod_cast hn) e
    (abs_nonneg _) (by positivity)).trans_lt tight
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h),← abs_mul] at he
  simp only [Nat.cast_mul, Nat.cast_sub hn]
  have jk : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kp.le
  have jj : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg jp
  rw [jk,jj]
  unfold A B at *
  constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2]

/-- In the numerator orthant, feasible elapsed displacements are all
nonnegative step sums dominated by the destination. If dropping one
coordinate inequality preserves the maximizing displacement, then every
positive translation in that coordinate has the same elapsed mark. -/
def feasible (steps : Set (Addr n)) (x : Addr n) := {v ∈ steps | v ≤ x}

def relaxedFeasible (steps : Set (Addr n)) (x : Addr n) (j : Fin n) :=
  {v ∈ steps | ∀ i, i ≠ j → v i ≤ x i}

theorem replica (steps : Set (Addr n)) (x v : Addr n) (j : Fin n)
    (mem : v ∈ feasible steps x)
    (best : ∀ w ∈ relaxedFeasible steps x j, observedLength u w ≤ observedLength u v)
    (m : ℕ) :
    IsGreatest (observedLength u '' feasible steps (x + Pi.single j (m:ℤ)))
      (observedLength u v) := by
  constructor
  · refine ⟨v,⟨mem.1,?_⟩,rfl⟩
    intro i
    have hv : v i ≤ x i := mem.2 i
    by_cases h : i = j
    · subst i; simp; exact hv.trans (le_add_of_nonneg_right (by positivity))
    · simpa [h] using hv
  · rintro _ ⟨w,hw,rfl⟩
    apply best w
    refine ⟨hw.1,fun i hi => ?_⟩
    simpa [hi] using hw.2 i

/-- Translating all origins preserves the measured vector while changing
the absolute source labels. -/
theorem common_shift (r s d : Addr n) :
    (r+d)-(s+d) = r-s := by abel
end
end Foundations.Substitutions.Evolution.TrackExtent

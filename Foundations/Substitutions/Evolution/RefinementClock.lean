import Foundations.Substitutions.Evolution.CausalResponse
import Foundations.Substitutions.Dynamics.ResetBranching

/-! # Refinement-consistent clocks and finite-duration interventions

Assign a positive cost to each direction. Require one common dilation
when a step is replaced by its substitution word. For a primitive
incidence matrix this fixes the dilation and all cost ratios.
-/
namespace Foundations.Substitutions.Evolution.RefinementClock
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open CausalSectors CausalResponse Matrix
noncomputable section
variable {n : ℕ} {σ : Subst n} {β γ : ℝ} {u v : Fin n → ℝ}

def duration (cost : Fin n → ℝ) (w : List (Fin n)) := (w.map cost).sum

theorem duration_counts (cost : Fin n → ℝ) (w : List (Fin n)) :
    duration cost w = observedLength cost (counts w) := by
  induction w with
  | nil => simp [duration,observedLength,counts]
  | cons a w ih =>
    have eq : counts (a::w) = Pi.single a 1 + counts w := by
      funext b
      by_cases h : b = a
      · subst b; simp [counts,add_comm]
      · simp [counts,h,Ne.symm h]
    rw [eq,show duration cost (a::w) = cost a + duration cost w from rfl,ih]
    simp [observedLength,Pi.single_apply,mul_add,Finset.sum_add_distrib]

theorem dilation_iff (positive : ∀ a, 0 < u a) :
    (∀ a, duration u (σ.img a) = β * u a) ↔ σ.LengthVec β u := by
  have eq (a) : duration u (σ.img a) = ∑ b, u b * (σ.mat b a : ℝ) :=
    duration_counts u _
  constructor
  · exact fun h => ⟨positive,fun a => (mul_comm _ _).trans ((h a).symm.trans (eq a))⟩
  · exact fun h a => (eq a).trans ((h.2 a).symm.trans (mul_comm _ _))

theorem dilation_all (h : σ.LengthVec β u) (k : ℕ) (w : List (Fin n)) :
    duration u (w.flatMap (σ.iter k)) = β^k * duration u w := by
  rw [duration_counts,counts_inflate,ResetBranching.length_pow h,duration_counts]

private theorem dilation_le [Nonempty (Fin n)] (hu : σ.LengthVec β u)
    (hv : σ.LengthVec γ v) : β ≤ γ := by
  obtain ⟨a,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => u i / v i) Finset.univ_nonempty
  have bound (b) : u b * v a ≤ v b * u a := by
    have e := (div_le_div_iff₀ (hv.1 b) (hv.1 a)).mp (hi b (Finset.mem_univ b))
    simpa [mul_comm] using e
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    mul_le_mul_of_nonneg_right (bound b) (show 0 ≤ (σ.mat b a : ℝ) by
      exact_mod_cast σ.mat_nonneg b a)
  apply le_of_mul_le_mul_right _ (mul_pos (hu.1 a) (hv.1 a))
  calc
    β * (u a * v a) = (∑ b, u b * (σ.mat b a : ℝ)) * v a := by rw [← hu.2]; ring
    _ = ∑ b, u b * v a * (σ.mat b a : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ b, v b * u a * (σ.mat b a : ℝ) := h
    _ = (∑ b, v b * (σ.mat b a : ℝ)) * u a := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = γ * (u a * v a) := by rw [← hv.2]; ring

theorem unique [Nonempty (Fin n)] (prim : σ.mat.IsPrimitive)
    (hu : σ.LengthVec β u) (hv : σ.LengthVec γ v) :
    β = γ ∧ ∃ c > (0 : ℝ), ∀ a, u a = c * v a := by
  have eq := le_antisymm (dilation_le hu hv) (dilation_le hv hu)
  subst γ
  obtain ⟨a,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => u i / v i) Finset.univ_nonempty
  let c := u a / v a
  have e : u a = c * v a := (div_mul_cancel₀ _ (hv.1 a).ne').symm
  have bound (b) : u b ≤ c * v b := (div_le_iff₀ (hv.1 b)).mp (hi b (Finset.mem_univ b))
  obtain ⟨k,_,hk⟩ := prim.exists_pos_pow
  let z : Addr n := (σ.mat ^ k) *ᵥ Pi.single a 1
  have pos (b) : 0 < (z b : ℝ) := by
    unfold z
    rw [Matrix.mulVec_single_one]
    exact_mod_cast hk b a
  have expand {r : Fin n → ℝ} (hr : σ.LengthVec β r) :
      observedLength r z = β^k * r a := by
    unfold z
    rw [ResetBranching.length_pow hr]
    simp [observedLength,Pi.single_apply]
  have same : observedLength u z = c * observedLength v z := by
    rw [expand hu,expand hv,e]; ring
  refine ⟨rfl,c,div_pos (hu.1 a) (hv.1 a),fun b => le_antisymm (bound b) ?_⟩
  by_contra! low
  apply same.not_lt
  unfold observedLength
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b,Finset.mem_univ _,?_⟩
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (bound j) (pos j).le
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right low (pos b)

/-- A uniform edge cost can rescale only for a constant-length substitution. -/
theorem unit_iff :
    σ.LengthVec β (fun _ => 1) ↔ ∀ a, ((σ.img a).length : ℝ) = β := by
  rw [← dilation_iff (fun _ => zero_lt_one)]
  simp [duration,List.map_const']

theorem time_injective (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (hu : σ.LengthVec β u) : Function.Injective (observedLength u) := by
  intro a b eq
  apply sub_eq_zero.mp
  apply σ.lam_injective_of_invertiblePisot ⟨det,β,p⟩ p hu
  simpa [observedLength, mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using sub_eq_zero.mpr eq

/-- With common start dates the longest weighted arrival is unique. -/
theorem no_tied_arrivals (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (hu : σ.LengthVec β u) (x : Addr n) {a b : Addr n}
    (e : observedLength u x - observedLength u a =
         observedLength u x - observedLength u b) : a = b :=
  time_injective det p hu (sub_right_inj.mp e)

/-- Advance chosen roots by δ. Unchosen roots have start date zero.
A root contributes only at a receiver in its causal future. -/
def reached (H : Addr n → ℝ) (roots advanced : Set (Addr n)) (δ : ℝ)
    (x : Addr n) (t : ℝ) : Prop :=
  ∀ a ∈ roots, a ≤ x →
    (a ∈ advanced ∧ H x - H a - δ ≤ t) ∨ H x - H a ≤ t

def needed (H : Addr n → ℝ) (roots : Set (Addr n)) (x : Addr n) (t : ℝ) :=
  {a | a ∈ roots ∧ a ≤ x ∧ t < H x - H a}

theorem reached_iff {H : Addr n → ℝ} {roots advanced : Set (Addr n)} {δ t : ℝ}
    {x r : Addr n} (root : r ∈ roots) (rx : r ≤ x)
    (minimum : ∀ a ∈ roots, a ≤ x → H r ≤ H a) (pos : 0 ≤ δ) :
    reached H roots advanced δ x t ↔
      H x - H r - δ ≤ t ∧ needed H roots x t ⊆ advanced := by
  constructor
  · intro h
    refine ⟨?_,fun a ha => ?_⟩
    · rcases h r root rx with win|late
      · exact win.2
      · linarith
    · exact ((h a ha.1 ha.2.1).resolve_right ha.2.2.not_ge).1
  · rintro ⟨earliest,yes⟩ a ha le
    rcases le_or_gt (H x - H a) t with late|early
    · exact .inr late
    · exact .inl ⟨yes ⟨ha,le,early⟩,by linarith [minimum a ha le]⟩

/- Exact time support of the two-source response. The other roots
are advanced in all four runs. -/
open scoped Classical in
theorem weighted_pulse {H : Addr n → ℝ} {roots : Set (Addr n)} {δ : ℝ}
    {x r a b : Addr n} (root : r ∈ roots) (rx : r ≤ x)
    (minimum : ∀ y ∈ roots, y ≤ x → H r ≤ H y) (pos : 0 ≤ δ)
    (ar : a ∈ roots) (ax : a ≤ x) (br : b ∈ roots) (bx : b ≤ x) (t : ℝ) :
    mixed (fun i j => if reached H roots (prepare roots a b i j) δ x t then 1 else 0) =
      if H x - H r - δ ≤ t ∧ t < H x - max (H a) (H b) then 1 else 0 := by
  have rule (i j) : reached H roots (prepare roots a b i j) δ x t ↔
      H x - H r - δ ≤ t ∧ (t < H x - H a → i = true) ∧ (t < H x - H b → j = true) := by
    rw [reached_iff root rx minimum pos]
    refine and_congr_right fun _ => ⟨fun s => ⟨fun h => (s (a := a) ⟨ar,ax,h⟩).2.1 rfl,
      fun h => (s (a := b) ⟨br,bx,h⟩).2.2 rfl⟩,?_⟩
    rintro ⟨yes,no⟩ y hy
    exact ⟨hy.1,fun eq => yes (eq ▸ hy.2.2),fun eq => no (eq ▸ hy.2.2)⟩
  have both : t < H x - max (H a) (H b) ↔ t < H x - H a ∧ t < H x - H b := by
    rcases le_total (H a) (H b) with h|h
    · rw [max_eq_right h]; constructor <;> intro e <;> first | linarith | constructor <;> linarith
    · rw [max_eq_left h]; constructor <;> intro e <;> first | linarith | constructor <;> linarith
  by_cases start : H x - H r - δ ≤ t <;> by_cases left : t < H x - H a <;>
    by_cases right : t < H x - H b <;> simp [mixed,rule,both,start,left,right]

theorem positive_threshold (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (hu : σ.LengthVec β u) {r a b : Addr n} (ne : a ≠ b)
    (ra : observedLength u r ≤ observedLength u a)
    (rb : observedLength u r ≤ observedLength u b) :
    0 < max (observedLength u a) (observedLength u b) - observedLength u r := by
  rcases lt_or_gt_of_ne ((time_injective det p hu).ne ne) with lt|gt
  · rw [max_eq_right lt.le]; exact sub_pos.mpr (ra.trans_lt lt)
  · rw [max_eq_left gt.le]; exact sub_pos.mpr (rb.trans_lt gt)


theorem unit_excluded (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (size : 2 ≤ n) : ¬ σ.LengthVec β (fun _ => 1) := by
  intro cost
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  have e : observedLength (fun _ => 1) (Pi.single a 1) =
      observedLength (fun _ => 1) (Pi.single b 1) := by
    simp [observedLength,Pi.single_apply]
  have h := congrFun (time_injective det p cost e) a
  simp [ne] at h

/-- Integer sign certificate for the clock comparison. A componentwise
nonnegative, nonzero iterate suffices without any real root rounding. -/
theorem sign_certificate (hu : σ.LengthVec β u) (pos : 0 < β)
    (v : Addr n) (k : ℕ) (nn : 0 ≤ (σ.mat ^ k) *ᵥ v)
    (nz : ∃ i, 0 < ((σ.mat ^ k) *ᵥ v) i) : 0 < observedLength u v := by
  obtain ⟨i,hi⟩ := nz
  have hp : 0 < observedLength u ((σ.mat ^ k) *ᵥ v) := by
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu.1 j).le
      (by exact_mod_cast (show (0 : ℤ) ≤ ((σ.mat ^ k) *ᵥ v) j from nn j)))
      ⟨i,Finset.mem_univ i,mul_pos (hu.1 i) (by exact_mod_cast hi)⟩
  rw [ResetBranching.length_pow hu] at hp
  exact pos_of_mul_pos_right hp (pow_pos pos k).le

/-- At the first possible read, a set of independently controlled
roots gives a conjunction precisely when each is within δ of the
earliest source height. All roots outside the chosen set start early. -/
theorem earliest_gate {H : Addr n → ℝ} {roots inputs chosen : Set (Addr n)}
    {δ : ℝ} {x r : Addr n} (root : r ∈ roots) (rx : r ≤ x)
    (minimum : ∀ y ∈ roots, y ≤ x → H r ≤ H y) (pos : 0 ≤ δ)
    (present : ∀ y ∈ inputs, y ∈ roots ∧ y ≤ x) :
    reached H roots ((roots \ inputs) ∪ chosen) δ x (H x - H r - δ) ↔
    ∀ a ∈ inputs, H a - H r < δ → a ∈ chosen := by
  rw [reached_iff root rx minimum pos, and_iff_right le_rfl]
  constructor
  · intro sub a ha small
    obtain ⟨ar,ax⟩ := present a ha
    exact (sub (a := a) ⟨ar,ax,by linarith⟩).resolve_left fun h => h.2 ha
  · intro yes y hy
    by_cases mem : y ∈ inputs
    · exact Or.inr (yes y mem (by linarith [hy.2.2]))
    exact Or.inl ⟨hy.1,mem⟩

end
end Foundations.Substitutions.Evolution.RefinementClock

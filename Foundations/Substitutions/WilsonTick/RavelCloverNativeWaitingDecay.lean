import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingRecut
import Foundations.Spectral.UnifiedCarrierGap

/-! Wilson specialization of Dynamics/UnmatchedDecay.lean, from
sum_biUnion_le through unmatched_small. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonDecay
open UV.Recut UV.Recut.SpectralBalance
noncomputable section

theorem sum_biUnion_le {α γ : Type*} [DecidableEq γ] (s : Finset α) (t : α → Finset γ) (f : γ → ℝ) (f0 : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert h]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have := Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun x _ => f0 x)
    linarith

/-- Work in the original waiting grid. A mark keeps its index, and a
descendant is removed as soon as a passing edge appears. -/
def desc (ν : History.Law) (i k : ℕ) (T : ℕ) : Finset ℕ :=
  open Classical in if caught ν i T k then ∅ else {T}

def D (ν : History.Law) (i k : ℕ) (L : Finset ℕ) := L.biUnion (desc ν i k)

theorem mem_D {ν : History.Law} {i k T : ℕ} {L : Finset ℕ} :
    T ∈ D ν i k L ↔ T ∈ L ∧ ¬ caught ν i T k := by
  classical
  rw [D,Finset.mem_biUnion]
  constructor
  · rintro ⟨Q,hQ,q⟩
    unfold desc at q
    split at q
    · simp at q
    · rename_i miss
      obtain rfl := Finset.mem_singleton.mp q
      exact ⟨hQ,miss⟩
  · rintro ⟨hT,miss⟩
    exact ⟨T,hT,by simp [desc,miss]⟩

def cut (i a k : ℕ) := (i+a+1) * 2^k - (i+1)

theorem cut_eq (i a k : ℕ) : i+cut i a k+1 = (i+a+1)*2^k := by
  have h := Nat.le_mul_of_pos_right (i+a+1) (show 0 < 2^k by positivity)
  unfold cut
  omega

theorem cut_mono (i a : ℕ) : Monotone (cut i a) := by
  intro k j le
  unfold cut
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) _

theorem half (i a k : ℕ) :
    radius (i+cut i a (k+1)) = (1/2:ℝ)*radius (i+cut i a k) := by
  have e : i+cut i a (k+1)+1 = (i+cut i a k+1)*2 := by
    rw [cut_eq,cut_eq,pow_succ,Nat.mul_assoc]
  unfold radius
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← Nat.cast_add,e,Nat.cast_mul]
  push_cast
  rw [mul_inv_rev,one_div]

def mass (ν : History.Law) (i a : ℕ) (L : Finset ℕ) (k : ℕ) :=
  ∑ _T ∈ D ν i (cut i a k) L, radius (i+cut i a k)

/-- The fixed-source part of unmatched_small. Here the loss of radius
is geometric. It gives no permission to erase the fresh sources. -/
theorem unmatched_system (ν : History.Law) (i a : ℕ) (L : Finset ℕ) :
    Foundations.Spectral.UnifiedCarrierGap.BlockedScaleSystem
      (mass ν i a L) 1 1 (1/2) := by
  classical
  let N := fun k => D ν i (cut i a k) L
  let u := mass ν i a L
  have u0 (k) : 0 ≤ u k := Finset.sum_nonneg fun _ _ => (radius_positive _).le
  -- parents of unmatched tiles are unmatched
  have parent (k j : ℕ) (A : ℕ) (hA : A ∈ N (k+j)) :
      ∃ T ∈ N k, A ∈ desc ν i (cut i a (k+j)) T := by
    obtain ⟨h₁,h₂⟩ := mem_D.mp hA
    refine ⟨A,mem_D.mpr ⟨h₁,?_⟩,by simp [desc,h₂]⟩
    rintro ⟨h,lt,paid⟩
    exact h₂ ⟨h,lt.trans_le (cut_mono i a (Nat.le_add_right k j)),paid⟩
  have sub (k j : ℕ) : N (k+j) ⊆ (N k).biUnion (desc ν i (cut i a (k+j))) :=
    fun A hA => by
      obtain ⟨T,hT,h⟩ := parent k j A hA
      exact Finset.mem_biUnion.mpr ⟨T,hT,h⟩
  have bill (k j : ℕ) : u (k+j) ≤ ∑ _T ∈ N k, radius (i+cut i a (k+j)) := by
    let f := fun _ : ℕ => radius (i+cut i a (k+j))
    have pos (A) : 0 ≤ f A := (radius_positive _).le
    calc u (k+j) ≤ ∑ A ∈ (N k).biUnion (desc ν i (cut i a (k+j))), f A :=
          Finset.sum_le_sum_of_subset_of_nonneg (sub k j) fun A _ _ => pos A
      _ ≤ ∑ T ∈ N k, ∑ A ∈ desc ν i (cut i a (k+j)) T, f A :=
          sum_biUnion_le _ _ _ pos
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro T _
          unfold desc
          split
          · rw [Finset.sum_empty]; exact (radius_positive _).le
          · rw [Finset.sum_singleton]
  have grow (k j : ℕ) : u (k+j) ≤ (1:ℝ)^j * u k := by
    rw [one_pow,one_mul]
    apply (bill k j).trans
    exact Finset.sum_le_sum fun _ _ =>
      radius_anti (Nat.add_le_add_left (cut_mono i a (Nat.le_add_right k j)) i)
  have loss (k : ℕ) : u (k+1) ≤ (1/2:ℝ) * u k := by
    apply (bill k 1).trans
    unfold u mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => (half i a k).le
  -- normalised lengths via UnifiedCarrierGap
  exact
    { nonneg := u0
      beta_pos := one_pos
      block_pos := Nat.zero_lt_one
      q_nonneg := by norm_num
      step_grow := grow
      block_drop := fun j => by
        simpa using loss j }

theorem unmatched_small (ν : History.Law) (i a : ℕ) (L : Finset ℕ)
    (ε : ℝ) (ε0 : 0 < ε) : ∃ k₀, ∀ k, k₀ ≤ k → mass ν i a L k ≤ ε := by
  have sys := unmatched_system ν i a L
  obtain ⟨k₀,hk₀⟩ := sys.scale_negligible (by norm_num) ε0
  exact ⟨k₀,fun k hk => by simpa using hk₀ k hk⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonDecay

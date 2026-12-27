import Mathlib
import Foundations.WordSubstitution

/-! Bounded sums of stable ORIGINAL eigenweights on actual legal words.
All substitution occurrences are retained. No Parry form, unit condition,
or prescribed number of letters is used. -/
namespace OriginalStableWordBounds
open Foundations.WordSubstitution
open scoped BigOperators
variable {A : Type*}

def weightSum (w : A → ℂ) (v : List A) : ℂ := (v.map w).sum
noncomputable def mass (w : A → ℂ) (v : List A) : ℝ := (v.map (fun a => ‖w a‖)).sum

theorem mass_nonneg (w : A → ℂ) (v : List A) : 0 ≤ mass w v := by
  induction v with
  | nil => simp [mass]
  | cons a v ih => simpa [mass] using add_nonneg (norm_nonneg (w a)) ih

theorem weightSum_norm_le_mass (w : A → ℂ) (v : List A) : ‖weightSum w v‖ ≤ mass w v := by
  induction v with
  | nil => simp [weightSum,mass]
  | cons a v ih =>
    change ‖w a+weightSum w v‖ ≤ ‖w a‖+mass w v
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem prefix_mass_le (w : A → ℂ) {p v : List A} (hp : p <+: v) : mass w p ≤ mass w v := by
  obtain ⟨q,rfl⟩ := hp
  have h := mass_nonneg w q
  simp only [mass,List.map_append,List.sum_append] at *
  linarith

/-- Every image prefix consists of complete original-letter images and
one partial original image (possibly empty). Occurrence order is exact. -/
theorem image_prefix_decomposition (sigma : A → List A) (v : List A) (k : ℕ) :
    ∃ p q : List A, p <+: v ∧
      (q=[] ∨ ∃ a ∈ v, q <+: sigma a) ∧
      (v.flatMap sigma).take k=p.flatMap sigma++q := by
  induction v generalizing k with
  | nil => exact ⟨[],[],by simp,Or.inl rfl,by simp⟩
  | cons a v ih =>
    by_cases hk : k ≤ (sigma a).length
    · refine ⟨[],(sigma a).take k,by simp,Or.inr ⟨a,by simp,List.take_prefix _ _⟩,?_⟩
      simp [List.take_append,Nat.sub_eq_zero_of_le hk]
    · obtain ⟨p,q,hp,hq,he⟩ := ih (k-(sigma a).length)
      refine ⟨a::p,q,by simpa using hp,?_,?_⟩
      · rcases hq with hq | ⟨b,hb,hq⟩
        · exact Or.inl hq
        · exact Or.inr ⟨b,List.mem_cons_of_mem a hb,hq⟩
      · have hlen : (sigma a).length ≤ k := by omega
        simp [List.take_append,List.take_of_length_le hlen,he,List.append_assoc]

theorem image_weightSum (sigma : A → List A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a) (v : List A) :
    weightSum w (v.flatMap sigma)=alpha*weightSum w v := by
  induction v with
  | nil => simp [weightSum]
  | cons a v ih =>
    change weightSum w (sigma a++v.flatMap sigma)=alpha*(w a+weightSum w v)
    simp only [weightSum,List.map_append,List.sum_append] at *
    rw [heigen a,ih,mul_add]

/-- One original substitution step contracts every complete-prefix sum,
with the explicit finite partial-image remainder C. -/
theorem image_prefix_bound (sigma : A → List A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a)
    (C B : ℝ) (hC : 0 ≤ C) (hpartial : ∀ a, mass w (sigma a) ≤ C)
    (v : List A) (hprefix : ∀ p, p <+: v → ‖weightSum w p‖ ≤ B)
    (p : List A) (hp : p <+: v.flatMap sigma) :
    ‖weightSum w p‖ ≤ ‖alpha‖*B+C := by
  obtain ⟨u,q,hu,hq,he⟩ := image_prefix_decomposition sigma v p.length
  have hp' := List.prefix_iff_eq_take.mp hp
  have heq : p=u.flatMap sigma++q := hp'.trans he
  have hqb : ‖weightSum w q‖ ≤ C := by
    rcases hq with rfl | ⟨a,ha,hq⟩
    · simpa [weightSum] using hC
    · exact (weightSum_norm_le_mass w q).trans ((prefix_mass_le w hq).trans (hpartial a))
  rw [heq]
  have hs : weightSum w (u.flatMap sigma++q)=alpha*weightSum w u+weightSum w q := by
    have happ : weightSum w (u.flatMap sigma++q)=weightSum w (u.flatMap sigma)+weightSum w q := by
      simp [weightSum,List.map_append,List.sum_append]
    rw [happ,image_weightSum sigma w alpha heigen]
  rw [hs]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hprefix u hu) (norm_nonneg _)) hqb)

/-- A fixed bound for ALL levels and ALL legal original-image prefixes. -/
theorem iterate_prefix_bound (sigma : A → List A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hpartial : ∀ a, mass w (sigma a) ≤ C)
    (hletter : ∀ a, ‖w a‖ ≤ B) (hclosed : ‖alpha‖*B+C ≤ B) :
    ∀ n a p, p <+: substituteIterate sigma n a → ‖weightSum w p‖ ≤ B := by
  intro n
  induction n with
  | zero =>
    intro a p hp
    have hlen := hp.length_le
    cases p with
    | nil => simpa [weightSum] using hB
    | cons b p =>
      have htail : p=[] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [substituteIterate,List.length_cons,List.length_nil] at hlen
        omega
      subst p
      have hba : b=a := by simpa using hp
      subst b
      simpa [weightSum] using hletter a
  | succ n ih =>
    intro a p hp
    exact (image_prefix_bound sigma w alpha heigen C B hC hpartial
      (substituteIterate sigma n a) (ih a) p hp).trans hclosed

/-- Every actual factor of an inflated word is the difference of TWO
bounded actual prefixes. The bound is independent of inflation depth. -/
theorem iterate_factor_bound (sigma : A → List A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hpartial : ∀ a, mass w (sigma a) ≤ C)
    (hletter : ∀ a, ‖w a‖ ≤ B) (hclosed : ‖alpha‖*B+C ≤ B)
    (n : ℕ) (a : A) (p v q : List A)
    (hword : substituteIterate sigma n a=p++v++q) : ‖weightSum w v‖ ≤ 2*B := by
  have hp : p <+: substituteIterate sigma n a := by
    rw [hword]; exact ⟨v++q,by simp [List.append_assoc]⟩
  have hpv : p++v <+: substituteIterate sigma n a := by
    rw [hword]; exact ⟨q,rfl⟩
  have h₁ := iterate_prefix_bound sigma w alpha heigen C B hC hB hpartial hletter hclosed n a p hp
  have h₂ := iterate_prefix_bound sigma w alpha heigen C B hC hB hpartial hletter hclosed n a (p++v) hpv
  have heq : weightSum w v=weightSum w (p++v)-weightSum w p := by
    simp [weightSum,List.map_append,List.sum_append]
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Finite original alphabet + a stable ORIGINAL eigenweight discharges
all boundedness premises. The constant is explicit; no source discrepancy
bound or continuous representative is assumed. -/
theorem stable_legal_word_bound [Fintype A]
    (sigma : A → List A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a) (hstable : ‖alpha‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n a p, p <+: substituteIterate sigma n a → ‖weightSum w p‖ ≤ B) ∧
      (∀ n a p v q, substituteIterate sigma n a=p++v++q → ‖weightSum w v‖ ≤ 2*B) := by
  classical
  let T : ℝ := ∑ a : A, ‖w a‖
  let C : ℝ := ∑ a : A, mass w (sigma a)
  let B : ℝ := (T+C)/(1-‖alpha‖)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a _ => mass_nonneg w _)
  have hd : 0 < 1-‖alpha‖ := sub_pos.mpr hstable
  have hB : 0 ≤ B := div_nonneg (add_nonneg hT hC) hd.le
  have hpartial (a : A) : mass w (sigma a) ≤ C := by
    exact Finset.single_le_sum (fun b _ => mass_nonneg w _) (Finset.mem_univ a)
  have hletter (a : A) : ‖w a‖ ≤ B := by
    have ha : ‖w a‖ ≤ T := Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ a)
    have hTB : T ≤ B := by
      apply (le_div_iff₀ hd).mpr
      linear_combination mul_nonneg (norm_nonneg alpha) hT + hC
    exact ha.trans hTB
  have heq : (1-‖alpha‖)*B=T+C := by
    dsimp [B]
    exact mul_div_cancel₀ _ (ne_of_gt hd)
  have hclosed : ‖alpha‖*B+C ≤ B := by linear_combination hT - heq
  exact ⟨B,hB,iterate_prefix_bound sigma w alpha heigen C B hC hB hpartial hletter hclosed,
    iterate_factor_bound sigma w alpha heigen C B hC hB hpartial hletter hclosed⟩

#print axioms image_prefix_decomposition
#print axioms image_weightSum
#print axioms image_prefix_bound
#print axioms iterate_prefix_bound
#print axioms iterate_factor_bound
#print axioms stable_legal_word_bound
end OriginalStableWordBounds

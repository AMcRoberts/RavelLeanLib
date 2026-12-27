import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.PhysicalFields.ActualSubstitutionTileBijection

/-! Actual original substitution words grow without a supplied symbolic
source. Positive physical lengths and beta>1 derive unbounded word lengths.
No unit, alphabet-size, or special polynomial-family condition appears. -/
namespace OriginalWordExpansionGrowth
open Foundations.WordSubstitution ActualSubstitutionTileBijection Filter
open scoped Topology BigOperators
variable {A : Type*}

theorem total_substitute (sigma : A → List A) (ell : A → ℝ) (beta : ℝ)
    (hlen : ∀ a, total ell (sigma a)=beta*ell a) (w : List A) :
    total ell (substituteWord sigma w)=beta*total ell w := by
  induction w with
  | nil => simp [total,substituteWord]
  | cons a w ih =>
    have he : substituteWord sigma (a::w)=sigma a++substituteWord sigma w := rfl
    rw [he]
    have ht : total ell (sigma a++substituteWord sigma w)=
        total ell (sigma a)+total ell (substituteWord sigma w) := by
      simp [total,List.map_append,List.sum_append]
    rw [ht,hlen,ih]
    change beta*ell a+beta*total ell w=beta*(ell a+total ell w)
    ring

theorem total_iterate (sigma : A → List A) (ell : A → ℝ) (beta : ℝ)
    (hlen : ∀ a, total ell (sigma a)=beta*ell a) (n : ℕ) (a : A) :
    total ell (substituteIterate sigma n a)=beta^n*ell a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [substituteIterate_succ,total_substitute sigma ell beta hlen,ih,pow_succ]
    ring

theorem total_le_length_max (ell : A → ℝ) (L : ℝ) (hmax : ∀ a, ell a ≤ L) (w : List A) :
    total ell w ≤ (w.length:ℝ)*L := by
  induction w with
  | nil => simp [total]
  | cons a w ih =>
    change ell a+total ell w ≤ ((w.length+1:ℕ):ℝ)*L
    push_cast
    linear_combination ih + hmax a

/-- One ORIGINAL root letter suffices for arbitrarily long actual words.
No cofinal history or bi-infinite word is assumed to exist beforehand. -/
theorem iterate_lengths_unbounded [Fintype A]
    (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (beta : ℝ) (hbeta : 1 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a)
    (a₀ : A) : ∀ N : ℕ, ∃ n : ℕ, N ≤ (substituteIterate sigma n a₀).length := by
  classical
  let L : ℝ := ∑ a : A, ell a
  have hmax (a : A) : ell a ≤ L :=
    Finset.single_le_sum (fun b _ => (hell b).le) (Finset.mem_univ a)
  have hL : 0 < L := (hell a₀).trans_le (hmax a₀)
  have hg : Tendsto (fun n : ℕ => beta^n*ell a₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hbeta).atTop_mul_const (hell a₀)
  intro N
  obtain ⟨n,hn⟩ := ((tendsto_atTop.mp hg) ((N:ℝ)*L)).exists
  have ht := total_le_length_max ell L hmax (substituteIterate sigma n a₀)
  rw [total_iterate sigma ell beta hlen] at ht
  have hh : (N:ℝ) ≤ ((substituteIterate sigma n a₀).length:ℝ) := le_of_mul_le_mul_right (hn.trans ht) hL
  exact ⟨n,by exact_mod_cast hh⟩

#print axioms total_substitute
#print axioms total_iterate
#print axioms total_le_length_max
#print axioms iterate_lengths_unbounded
end OriginalWordExpansionGrowth

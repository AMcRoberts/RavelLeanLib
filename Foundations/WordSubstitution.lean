import Mathlib

/-!
# Finite-word substitutions

Standard combinatorics for substitutions on a finite alphabet: Parikh vectors,
substitution of finite words, incidence matrices, and iterated substitution.  These are
the basic objects used throughout the Dumont--Thomas, Rauzy, Arnoux--Ito,
Canterini--Siegel, Barge--Kwapisz, and Nakaishi arguments formalized later.
-/
namespace Foundations
namespace WordSubstitution

variable {α : Type*}

abbrev Substitution (α : Type*) := α → List α

def parikh [DecidableEq α] (w : List α) : α → ℕ := fun a => w.count a

@[simp] theorem parikh_nil [DecidableEq α] (a : α) :
    parikh ([] : List α) a = 0 := by simp [parikh]

@[simp] theorem parikh_append [DecidableEq α] (u v : List α) (a : α) :
    parikh (u ++ v) a = parikh u a + parikh v a := by simp [parikh]

def weightedParikh [DecidableEq α] [Fintype α]
    (weight : α → ℝ) (w : List α) : ℝ :=
  ∑ a, (parikh w a : ℝ) * weight a

@[simp] theorem weightedParikh_nil [DecidableEq α] [Fintype α]
    (weight : α → ℝ) : weightedParikh weight ([] : List α) = 0 := by
  simp [weightedParikh]

theorem weightedParikh_append [DecidableEq α] [Fintype α]
    (weight : α → ℝ) (u v : List α) :
    weightedParikh weight (u ++ v) =
      weightedParikh weight u + weightedParikh weight v := by
  simp [weightedParikh, parikh, Nat.cast_add, add_mul, Finset.sum_add_distrib]

def substituteWord (σ : Substitution α) (w : List α) : List α := w.flatMap σ

@[simp] theorem substituteWord_nil (σ : Substitution α) :
    substituteWord σ [] = [] := by rfl

@[simp] theorem substituteWord_singleton (σ : Substitution α) (a : α) :
    substituteWord σ [a] = σ a := by simp [substituteWord]

theorem substituteWord_append (σ : Substitution α) (u v : List α) :
    substituteWord σ (u ++ v) = substituteWord σ u ++ substituteWord σ v := by
  simp [substituteWord]

/-- The length of a substituted word is the sum of the image lengths of its
letters, in order. -/
theorem substitution_length_identity (σ : Substitution α) (w : List α) :
    (substituteWord σ w).length = (w.map fun b => (σ b).length).sum := by
  induction w with
  | nil => simp [substituteWord]
  | cons a w ih =>
      have hcons : substituteWord σ (a :: w) = σ a ++ substituteWord σ w := by
        simp [substituteWord]
      rw [hcons, List.length_append, ih, List.map_cons, List.sum_cons]

def incidenceMatrix [DecidableEq α] [Fintype α] (σ : Substitution α) :
    Matrix α α ℕ := fun a b => (σ b).count a

@[simp] theorem incidenceMatrix_apply [DecidableEq α] [Fintype α]
    (σ : Substitution α) (a b : α) :
    incidenceMatrix σ a b = (σ b).count a := by rfl

theorem parikh_substituteWord_listSum [DecidableEq α] [Fintype α]
    (σ : Substitution α) (w : List α) (a : α) :
    parikh (substituteWord σ w) a =
      (w.map (fun b => incidenceMatrix σ a b)).sum := by
  simp [parikh, substituteWord, incidenceMatrix, Function.comp_def,
    List.count_flatMap]

theorem parikh_substituteWord_fintypeSum [DecidableEq α] [Fintype α]
    (σ : Substitution α) (w : List α) (a : α) :
    parikh (substituteWord σ w) a =
      ∑ b, incidenceMatrix σ a b * parikh w b := by
  induction w with
  | nil => simp [parikh, substituteWord]
  | cons b w ih =>
      have hsub : substituteWord σ (b :: w) = σ b ++ substituteWord σ w := by
        simp [substituteWord]
      rw [hsub, parikh_append, ih]
      simp only [parikh, List.count_cons, Nat.mul_add, Finset.sum_add_distrib]
      simp [incidenceMatrix, add_comm]

theorem incidence_column_eq_parikh [DecidableEq α] [Fintype α]
    (σ : Substitution α) (b : α) :
    (fun a => incidenceMatrix σ a b) = parikh (σ b) := by rfl

theorem weightedParikh_substitution_letter [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ) (b : α) :
    weightedParikh weight (σ b) =
      ∑ a, (incidenceMatrix σ a b : ℝ) * weight a := by rfl

def substituteIterate (σ : Substitution α) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => substituteWord σ (substituteIterate σ n a)

@[simp] theorem substituteIterate_zero (σ : Substitution α) (a : α) :
    substituteIterate σ 0 a = [a] := by rfl

@[simp] theorem substituteIterate_succ (σ : Substitution α) (n : ℕ) (a : α) :
    substituteIterate σ (n + 1) a =
      substituteWord σ (substituteIterate σ n a) := by rfl

/-- `substituteIterate` is the `n`-fold iterate of `substituteWord σ` started at
the singleton `[a]` — the form used elsewhere as `(·.flatMap σ)^[n] [a]`. -/
theorem substituteIterate_eq_iterate (σ : Substitution α) (n : ℕ) (a : α) :
    substituteIterate σ n a = (fun w => substituteWord σ w)^[n] [a] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [substituteIterate_succ, ih, Function.iterate_succ']; rfl

end WordSubstitution
end Foundations

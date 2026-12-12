import Foundations.WordSubstitution

/-! Exact order information beyond the incidence count vector. The area
changes by a known boundary term under a different word cut, so neither its
persistence nor its vanishing alone is a physical multiplicity conclusion. -/
namespace Foundations.Substitutions.ComponentActions.OrderedWordMemory
variable {A : Type*} [DecidableEq A]

def count (word : List A) (a : A) : ℤ := (word.count a : ℤ)

def pairs (a b : A) : List A → ℤ
  | [] => 0
  | x::rest => (if x=a then count rest b else 0)+pairs a b rest

def area (word : List A) (a b : A) : ℤ := pairs a b word-pairs b a word

theorem count_append (u v : List A) (a : A) : count (u++v) a = count u a+count v a := by
  simp [count,List.count_append]

theorem count_cons (x : A) (word : List A) (a : A) :
    count (x::word) a = (if x=a then 1 else 0)+count word a := by
  by_cases same : x=a
  · subst x
    simp [count,add_comm]
  · simp [count,same]

theorem pairs_append (u v : List A) (a b : A) :
    pairs a b (u++v) = pairs a b u+pairs a b v+count u a*count v b := by
  induction u with
  | nil => simp [pairs,count]
  | cons x u ih =>
    simp only [List.cons_append,pairs,ih,count_append,count_cons]
    split_ifs <;> ring

/-- The exact concatenation action includes this order-sensitive cross term,
which is absent from the additive count representation. -/
theorem area_append (u v : List A) (a b : A) :
    area (u++v) a b = area u a b+area v a b+
      (count u a*count v b-count u b*count v a) := by
  simp only [area,pairs_append]
  ring

/-- A cyclic change of cut has an explicit boundary correction. Raw ordered
memory must be compared in the same canonical physical frame. -/
theorem area_rotation_difference (u v : List A) (a b : A) :
    area (u++v) a b-area (v++u) a b =
      2*(count u a*count v b-count u b*count v a) := by
  rw [area_append,area_append]
  ring

theorem equal_counts_do_not_identify_order :
    (∀ a : Fin 2, count [0,1] a = count [1,0] a) ∧
      area ([0,1] : List (Fin 2)) 0 1-area [1,0] 0 1 = 2 := by
  constructor
  · intro a
    fin_cases a <;> decide +kernel
  · decide +kernel

#print axioms area_append
#print axioms area_rotation_difference
end Foundations.Substitutions.ComponentActions.OrderedWordMemory

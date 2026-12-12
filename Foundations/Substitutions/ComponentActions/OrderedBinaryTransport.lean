import Foundations.WordSubstitution

/-! Exact action on a binary relative component. Summing column actions
retains signed cancellation; following ordered columns retains their product.
No relation classification, phase quotient, or spectral conclusion is assumed. -/
namespace Foundations.Substitutions.ComponentActions.OrderedBinaryTransport

abbrev Coordinates := Fin 2 → ℤ
abbrev Column := Fin 2 → Fin 2

def relative : Coordinates := ![1,-1]

def act (column : Column) (v : Coordinates) : Coordinates := fun i =>
  ∑ j, if column j = i then v j else 0

def multiplier (column : Column) : ℤ :=
  if column 0 = column 1 then 0 else if column 0 = 0 then 1 else -1

/-- Constant columns eliminate the relative component; the other two columns
act by +1 and -1. This is a formula for the actual action, not an existence claim. -/
theorem act_relative (column : Column) : act column relative = multiplier column • relative := by
  generalize h0 : column 0 = a
  generalize h1 : column 1 = b
  fin_cases a <;> fin_cases b <;> funext i <;> fin_cases i <;>
    simp [act,relative,multiplier,Fin.sum_univ_two,h0,h1,Pi.smul_apply]

theorem act_scaled (column : Column) (c : ℤ) (v : Coordinates) :
    act column (c • v) = c • act column v := by
  funext i
  simp only [act,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

def run : List Column → Coordinates → Coordinates
  | [],v => v
  | column::rest,v => run rest (act column v)

/-- Every ordered path is governed by the product of its actual signed
column actions. Opposite signs do not annihilate a path. -/
theorem run_scaled_relative (columns : List Column) (c : ℤ) :
    run columns (c • relative) = (c*(columns.map multiplier).prod) • relative := by
  induction columns generalizing c with
  | nil => simp [run]
  | cons column rest ih =>
    rw [run,act_scaled,act_relative,smul_smul,ih]
    simp only [List.map_cons,List.prod_cons,mul_assoc]

theorem run_relative (columns : List Column) :
    run columns relative = (columns.map multiplier).prod • relative := by
  simpa only [one_smul,one_mul] using run_scaled_relative columns 1

theorem multiplier_zero_iff (column : Column) :
    multiplier column = 0 ↔ column 0 = column 1 := by
  by_cases constant : column 0 = column 1
  · simp [multiplier,constant]
  · simp [multiplier,constant]
    split_ifs <;> simp

theorem run_zero_iff_constant_column (columns : List Column) :
    run columns relative = 0 ↔ ∃ column ∈ columns, column 0 = column 1 := by
  have product : (columns.map multiplier).prod = 0 ↔
      ∃ column ∈ columns, column 0 = column 1 := by
    induction columns with
    | nil => simp
    | cons column rest ih =>
      simp only [List.map_cons,List.prod_cons,mul_eq_zero,multiplier_zero_iff,ih]
      simp
  rw [← product,run_relative]
  constructor
  · intro zero
    have first := congrFun zero (0 : Fin 2)
    simpa [relative,Pi.smul_apply,smul_eq_mul] using first
  · intro zero
    rw [zero,zero_smul]

/-- The aggregate action keeps only the signed difference of the two
nonconstant column types; it loses the number of surviving branches. -/
theorem multiplier_is_indicator_difference (column : Column) :
    multiplier column = (if column 0 = 0 then 1 else 0) - (if column 1 = 0 then 1 else 0) := by
  generalize h0 : column 0 = a
  generalize h1 : column 1 = b
  fin_cases a <;> fin_cases b <;> simp [multiplier,h0,h1]

variable {L : ℕ}

def survivingDigits (columns : Fin L → Column) : List (Fin L) :=
  (List.finRange L).filter (fun p => decide (columns p 0 ≠ columns p 1))

def survivingWords (columns : Fin L → Column) : ℕ → List (List (Fin L))
  | 0 => [[]]
  | n+1 => (survivingDigits columns).flatMap (fun p =>
      (survivingWords columns n).map (fun word => p::word))

private theorem prepend_branches_length {D : Type*} (digits : List D) (words : List (List D)) :
    (digits.flatMap (fun p => words.map (fun word => p::word))).length = digits.length*words.length := by
  induction digits with
  | nil => simp
  | cons p digits ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]

/-- The exact count of surviving address words is b^n, where b counts
nonconstant columns. This exposes the unsigned branching omitted by incidence
cancellation. It holds for every finite column family and every depth. -/
theorem survivingWords_length (columns : Fin L → Column) (n : ℕ) :
    (survivingWords columns n).length = (survivingDigits columns).length^n := by
  induction n with
  | zero => simp [survivingWords]
  | succ n ih =>
    rw [survivingWords,prepend_branches_length,ih,pow_succ]
    exact Nat.mul_comm _ _

theorem mem_survivingWords (columns : Fin L → Column) (n : ℕ) (word : List (Fin L)) :
    word ∈ survivingWords columns n ↔ word.length = n ∧
      ∀ p ∈ word, columns p 0 ≠ columns p 1 := by
  induction n generalizing word with
  | zero => cases word <;> simp [survivingWords]
  | succ n ih =>
    cases word with
    | nil => simp [survivingWords,List.mem_flatMap,List.mem_map]
    | cons p rest =>
      simp [survivingWords,List.mem_flatMap,List.mem_map,ih,survivingDigits,
        List.mem_filter,and_assoc,and_left_comm,and_comm]

/-- The counted words are precisely the actual paths on which the relative
component survives, rather than a separately defined proxy language. -/
theorem mem_survivingWords_iff_actual_action (columns : Fin L → Column) (n : ℕ)
    (word : List (Fin L)) :
    word ∈ survivingWords columns n ↔ word.length = n ∧ run (word.map columns) relative ≠ 0 := by
  rw [mem_survivingWords]
  have survival : run (word.map columns) relative ≠ 0 ↔
      ∀ p ∈ word, columns p 0 ≠ columns p 1 := by
    rw [ne_eq,run_zero_iff_constant_column]
    simp only [List.mem_map]
    constructor
    · intro noConstant p present same
      exact noConstant ⟨columns p,⟨p,present,rfl⟩,same⟩
    · intro allDifferent ⟨column,⟨p,present,same⟩,constant⟩
      exact allDifferent p present (by simpa [same] using constant)
  rw [survival]

def identity : Column := fun a => a
def swap : Column := fun a => if a = 0 then 1 else 0

/-- Cancellation of the aggregate does not eliminate either ordered history. -/
theorem cancellation_without_elimination :
    act identity relative + act swap relative = 0 ∧ run [identity,swap] relative ≠ 0 := by
  constructor
  · funext i
    fin_cases i <;> decide +kernel
  · intro zero
    have first := congrFun zero (0 : Fin 2)
    norm_num [run,act,identity,swap,relative,Fin.sum_univ_two] at first

#print axioms run_zero_iff_constant_column
#print axioms survivingWords_length
#print axioms mem_survivingWords_iff_actual_action
end Foundations.Substitutions.ComponentActions.OrderedBinaryTransport

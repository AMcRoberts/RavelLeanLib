import Foundations.Substitutions.Dynamics.CoincidenceObstruction

/-!
# The resolved residual rank-one substitutions: every swap seed reaches a coincidence

For each listed substitution `σ` and each swap seed `([a,b],[b,a])` an explicit path of balanced pairs is checked
by `decide`: consecutive pairs are offspring (`BalancedChild`) and the last pair is a coincidence.  Soundness is
`pathCheck_sound`.  Together with `swap_reaches_of_strongCoincidence`'s converse direction not being needed here,
this says the classification "resolved" for these substitutions is a Lean-checked fact about every swap seed.
-/

namespace Foundations.Substitutions.Dynamics.CoincidenceObstruction

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration

section path

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A path of balanced pairs: each pair is an offspring of the previous one and the last is a coincidence. -/
def pathCheck (σ : Substitution A) : List (List A × List A) → Bool
  | [] => false
  | [p] => (match p with | ([a], [b]) => decide (a = b) | _ => false)
  | p :: q :: rest =>
      decide (q ∈ reducePair (substituteWord σ p.1) (substituteWord σ p.2)) && pathCheck σ (q :: rest)

theorem pathCheck_sound (σ : Substitution A) :
    ∀ (L : List (List A × List A)) (p : List A × List A) (rest : List (List A × List A)),
      L = p :: rest → pathCheck σ L = true → ReachesCoincidence σ p := by
  intro L
  induction L with
  | nil => intro p rest h; cases h
  | cons p0 L ih =>
    intro p rest h hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    cases L with
    | nil =>
      simp only [pathCheck] at hc
      match p0, hc with
      | ([a], [b]), hc =>
        have hab : a = b := of_decide_eq_true hc
        subst hab
        exact ⟨([a], [a]), Relation.ReflTransGen.refl, a, rfl⟩
    | cons q L' =>
      simp only [pathCheck, Bool.and_eq_true] at hc
      have hq : q ∈ reducePair (substituteWord σ p0.1) (substituteWord σ p0.2) := of_decide_eq_true hc.1
      obtain ⟨r, hr, hcoin⟩ := ih q L' rfl hc.2
      exact ⟨r, Relation.ReflTransGen.head hq hr, hcoin⟩

end path


-- images 0,0,1;1,0,0
def sig1 : Substitution (Fin 2) := ![[0, 0, 1], [1, 0, 0]]
theorem res1_01 : pathCheck sig1 [([0, 1], [1, 0]), ([0, 0, 1], [1, 0, 0]), ([0], [0])] = true := by decide

-- images 0,1,0,1;1,0
def sig2 : Substitution (Fin 2) := ![[0, 1, 0, 1], [1, 0]]
theorem res2_01 : pathCheck sig2 [([0, 1], [1, 0]), ([0], [0])] = true := by decide

-- images 0,1,1,1;1,1,1,0
def sig3 : Substitution (Fin 2) := ![[0, 1, 1, 1], [1, 1, 1, 0]]
theorem res3_01 : pathCheck sig3 [([0, 1], [1, 0]), ([0, 1, 1, 1], [1, 1, 1, 0]), ([1], [1])] = true := by decide

-- images 0,1,1;1,1,0
def sig4 : Substitution (Fin 2) := ![[0, 1, 1], [1, 1, 0]]
theorem res4_01 : pathCheck sig4 [([0, 1], [1, 0]), ([0, 1, 1], [1, 1, 0]), ([1], [1])] = true := by decide

-- images 0,1;1,0,1,0
def sig5 : Substitution (Fin 2) := ![[0, 1], [1, 0, 1, 0]]
theorem res5_01 : pathCheck sig5 [([0, 1], [1, 0]), ([1], [1])] = true := by decide

-- images 0,1;2,1;1,0
def sig6 : Substitution (Fin 3) := ![[0, 1], [2, 1], [1, 0]]
theorem res6_01 : pathCheck sig6 [([0, 1], [1, 0]), ([1], [1])] = true := by decide
theorem res6_02 : pathCheck sig6 [([0, 2], [2, 0]), ([0, 1], [1, 0]), ([1], [1])] = true := by decide
theorem res6_12 : pathCheck sig6 [([1, 2], [2, 1]), ([2, 1, 1, 0], [1, 0, 2, 1]), ([1], [1])] = true := by decide

-- images 0,2;2,0;1,2
def sig7 : Substitution (Fin 3) := ![[0, 2], [2, 0], [1, 2]]
theorem res7_01 : pathCheck sig7 [([0, 1], [1, 0]), ([0, 2], [2, 0]), ([2], [2])] = true := by decide
theorem res7_02 : pathCheck sig7 [([0, 2], [2, 0]), ([2], [2])] = true := by decide
theorem res7_12 : pathCheck sig7 [([1, 2], [2, 1]), ([2, 0, 1, 2], [1, 2, 2, 0]), ([2], [2])] = true := by decide

-- images 1,0,1,1;0,2,2,1;2,1,2,0
def sig8 : Substitution (Fin 3) := ![[1, 0, 1, 1], [0, 2, 2, 1], [2, 1, 2, 0]]
theorem res8_01 : pathCheck sig8 [([0, 1], [1, 0]), ([1], [1])] = true := by decide
theorem res8_02 : pathCheck sig8 [([0, 2], [2, 0]), ([1, 0, 1, 1, 2, 1, 2, 0], [2, 1, 2, 0, 1, 0, 1, 1]), ([1], [1])] = true := by decide
theorem res8_12 : pathCheck sig8 [([1, 2], [2, 1]), ([0, 2, 2, 1], [2, 1, 2, 0]), ([1], [1])] = true := by decide

-- images 1,0,2;2,2,1;2,1,0
def sig9 : Substitution (Fin 3) := ![[1, 0, 2], [2, 2, 1], [2, 1, 0]]
theorem res9_01 : pathCheck sig9 [([0, 1], [1, 0]), ([1, 0, 2, 2, 2, 1], [2, 2, 1, 1, 0, 2]), ([2], [2])] = true := by decide
theorem res9_02 : pathCheck sig9 [([0, 2], [2, 0]), ([1, 0, 2], [2, 1, 0]), ([2], [2])] = true := by decide
theorem res9_12 : pathCheck sig9 [([1, 2], [2, 1]), ([2], [2])] = true := by decide

-- images 1,2,0;2,1;0
def sig10 : Substitution (Fin 3) := ![[1, 2, 0], [2, 1], [0]]
theorem res10_01 : pathCheck sig10 [([0, 1], [1, 0]), ([0, 2, 1], [1, 2, 0]), ([0], [0])] = true := by decide
theorem res10_02 : pathCheck sig10 [([0, 2], [2, 0]), ([0], [0])] = true := by decide
theorem res10_12 : pathCheck sig10 [([1, 2], [2, 1]), ([2, 1, 0], [0, 2, 1]), ([0, 2, 1], [1, 2, 0]), ([0], [0])] = true := by decide

-- images 2,0,1;2;1,0,2,2
def sig11 : Substitution (Fin 3) := ![[2, 0, 1], [2], [1, 0, 2, 2]]
theorem res11_01 : pathCheck sig11 [([0, 1], [1, 0]), ([2], [2])] = true := by decide
theorem res11_02 : pathCheck sig11 [([0, 2], [2, 0]), ([2, 0, 1], [1, 0, 2]), ([2], [2])] = true := by decide
theorem res11_12 : pathCheck sig11 [([1, 2], [2, 1]), ([2], [2])] = true := by decide

-- images 2,0,2;1,0,2;0,2,1
def sig12 : Substitution (Fin 3) := ![[2, 0, 2], [1, 0, 2], [0, 2, 1]]
theorem res12_01 : pathCheck sig12 [([0, 1], [1, 0]), ([0], [0])] = true := by decide
theorem res12_02 : pathCheck sig12 [([0, 2], [2, 0]), ([2, 0, 2, 1], [1, 2, 0, 2]), ([0, 2, 1], [1, 0, 2]), ([2, 0, 2, 0, 2, 1], [1, 0, 2, 2, 0, 2]), ([2], [2])] = true := by decide
theorem res12_12 : pathCheck sig12 [([1, 2], [2, 1]), ([1, 0, 2], [0, 2, 1]), ([1, 0, 2, 2, 0, 2], [2, 0, 2, 0, 2, 1]), ([2], [2])] = true := by decide

-- images 2,0;0,2,1;1
def sig13 : Substitution (Fin 3) := ![[2, 0], [0, 2, 1], [1]]
theorem res13_01 : pathCheck sig13 [([0, 1], [1, 0]), ([0, 2, 1], [1, 2, 0]), ([1], [1])] = true := by decide
theorem res13_02 : pathCheck sig13 [([0, 2], [2, 0]), ([2, 0, 1], [1, 2, 0]), ([1, 2, 0], [0, 2, 1]), ([1], [1])] = true := by decide
theorem res13_12 : pathCheck sig13 [([1, 2], [2, 1]), ([1], [1])] = true := by decide

-- images 2,1,1;1,1,2;1,2,0
def sig14 : Substitution (Fin 3) := ![[2, 1, 1], [1, 1, 2], [1, 2, 0]]
theorem res14_01 : pathCheck sig14 [([0, 1], [1, 0]), ([2, 1, 1], [1, 1, 2]), ([1], [1])] = true := by decide
theorem res14_02 : pathCheck sig14 [([0, 2], [2, 0]), ([2, 1], [1, 2]), ([1], [1])] = true := by decide
theorem res14_12 : pathCheck sig14 [([1, 2], [2, 1]), ([1], [1])] = true := by decide

-- images 2,1;0,1;1,2
def sig15 : Substitution (Fin 3) := ![[2, 1], [0, 1], [1, 2]]
theorem res15_01 : pathCheck sig15 [([0, 1], [1, 0]), ([1], [1])] = true := by decide
theorem res15_02 : pathCheck sig15 [([0, 2], [2, 0]), ([2, 1], [1, 2]), ([1, 2, 0, 1], [0, 1, 1, 2]), ([0, 1, 1, 2], [2, 1, 0, 1]), ([0], [0])] = true := by decide
theorem res15_12 : pathCheck sig15 [([1, 2], [2, 1]), ([0, 1, 1, 2], [1, 2, 0, 1]), ([2, 1, 0, 1], [0, 1, 1, 2]), ([0], [0])] = true := by decide

-- images 2,1;1,2;0,2
def sig16 : Substitution (Fin 3) := ![[2, 1], [1, 2], [0, 2]]
theorem res16_01 : pathCheck sig16 [([0, 1], [1, 0]), ([2, 1], [1, 2]), ([2], [2])] = true := by decide
theorem res16_02 : pathCheck sig16 [([0, 2], [2, 0]), ([2, 1, 0, 2], [0, 2, 2, 1]), ([2], [2])] = true := by decide
theorem res16_12 : pathCheck sig16 [([1, 2], [2, 1]), ([2], [2])] = true := by decide

-- images 2,2,1;1,0,0;1,2,2
def sig17 : Substitution (Fin 3) := ![[2, 2, 1], [1, 0, 0], [1, 2, 2]]
theorem res17_01 : pathCheck sig17 [([0, 1], [1, 0]), ([2, 2, 1, 1, 0, 0], [1, 0, 0, 2, 2, 1]), ([1], [1])] = true := by decide
theorem res17_02 : pathCheck sig17 [([0, 2], [2, 0]), ([2, 2, 1], [1, 2, 2]), ([1], [1])] = true := by decide
theorem res17_12 : pathCheck sig17 [([1, 2], [2, 1]), ([1], [1])] = true := by decide

-- images 2;0,1;2,0,1
def sig18 : Substitution (Fin 3) := ![[2], [0, 1], [2, 0, 1]]
theorem res18_01 : pathCheck sig18 [([0, 1], [1, 0]), ([2, 0, 1], [0, 1, 2]), ([2], [2])] = true := by decide
theorem res18_02 : pathCheck sig18 [([0, 2], [2, 0]), ([2], [2])] = true := by decide
theorem res18_12 : pathCheck sig18 [([1, 2], [2, 1]), ([0], [0])] = true := by decide

-- images 2;1,0;1,2,0
def sig19 : Substitution (Fin 3) := ![[2], [1, 0], [1, 2, 0]]
theorem res19_01 : pathCheck sig19 [([0, 1], [1, 0]), ([2, 1, 0], [1, 0, 2]), ([1], [1])] = true := by decide
theorem res19_02 : pathCheck sig19 [([0, 2], [2, 0]), ([2, 1], [1, 2]), ([1], [1])] = true := by decide
theorem res19_12 : pathCheck sig19 [([1, 2], [2, 1]), ([1], [1])] = true := by decide

/-! ## every swap seed reaches a coincidence -/

theorem reach1_01 : ReachesCoincidence sig1 ([0, 1], [1, 0]) := pathCheck_sound sig1 _ _ _ rfl res1_01
theorem reach2_01 : ReachesCoincidence sig2 ([0, 1], [1, 0]) := pathCheck_sound sig2 _ _ _ rfl res2_01
theorem reach3_01 : ReachesCoincidence sig3 ([0, 1], [1, 0]) := pathCheck_sound sig3 _ _ _ rfl res3_01
theorem reach4_01 : ReachesCoincidence sig4 ([0, 1], [1, 0]) := pathCheck_sound sig4 _ _ _ rfl res4_01
theorem reach5_01 : ReachesCoincidence sig5 ([0, 1], [1, 0]) := pathCheck_sound sig5 _ _ _ rfl res5_01
theorem reach6_01 : ReachesCoincidence sig6 ([0, 1], [1, 0]) := pathCheck_sound sig6 _ _ _ rfl res6_01
theorem reach6_02 : ReachesCoincidence sig6 ([0, 2], [2, 0]) := pathCheck_sound sig6 _ _ _ rfl res6_02
theorem reach6_12 : ReachesCoincidence sig6 ([1, 2], [2, 1]) := pathCheck_sound sig6 _ _ _ rfl res6_12
theorem reach7_01 : ReachesCoincidence sig7 ([0, 1], [1, 0]) := pathCheck_sound sig7 _ _ _ rfl res7_01
theorem reach7_02 : ReachesCoincidence sig7 ([0, 2], [2, 0]) := pathCheck_sound sig7 _ _ _ rfl res7_02
theorem reach7_12 : ReachesCoincidence sig7 ([1, 2], [2, 1]) := pathCheck_sound sig7 _ _ _ rfl res7_12
theorem reach8_01 : ReachesCoincidence sig8 ([0, 1], [1, 0]) := pathCheck_sound sig8 _ _ _ rfl res8_01
theorem reach8_02 : ReachesCoincidence sig8 ([0, 2], [2, 0]) := pathCheck_sound sig8 _ _ _ rfl res8_02
theorem reach8_12 : ReachesCoincidence sig8 ([1, 2], [2, 1]) := pathCheck_sound sig8 _ _ _ rfl res8_12
theorem reach9_01 : ReachesCoincidence sig9 ([0, 1], [1, 0]) := pathCheck_sound sig9 _ _ _ rfl res9_01
theorem reach9_02 : ReachesCoincidence sig9 ([0, 2], [2, 0]) := pathCheck_sound sig9 _ _ _ rfl res9_02
theorem reach9_12 : ReachesCoincidence sig9 ([1, 2], [2, 1]) := pathCheck_sound sig9 _ _ _ rfl res9_12
theorem reach10_01 : ReachesCoincidence sig10 ([0, 1], [1, 0]) := pathCheck_sound sig10 _ _ _ rfl res10_01
theorem reach10_02 : ReachesCoincidence sig10 ([0, 2], [2, 0]) := pathCheck_sound sig10 _ _ _ rfl res10_02
theorem reach10_12 : ReachesCoincidence sig10 ([1, 2], [2, 1]) := pathCheck_sound sig10 _ _ _ rfl res10_12
theorem reach11_01 : ReachesCoincidence sig11 ([0, 1], [1, 0]) := pathCheck_sound sig11 _ _ _ rfl res11_01
theorem reach11_02 : ReachesCoincidence sig11 ([0, 2], [2, 0]) := pathCheck_sound sig11 _ _ _ rfl res11_02
theorem reach11_12 : ReachesCoincidence sig11 ([1, 2], [2, 1]) := pathCheck_sound sig11 _ _ _ rfl res11_12
theorem reach12_01 : ReachesCoincidence sig12 ([0, 1], [1, 0]) := pathCheck_sound sig12 _ _ _ rfl res12_01
theorem reach12_02 : ReachesCoincidence sig12 ([0, 2], [2, 0]) := pathCheck_sound sig12 _ _ _ rfl res12_02
theorem reach12_12 : ReachesCoincidence sig12 ([1, 2], [2, 1]) := pathCheck_sound sig12 _ _ _ rfl res12_12
theorem reach13_01 : ReachesCoincidence sig13 ([0, 1], [1, 0]) := pathCheck_sound sig13 _ _ _ rfl res13_01
theorem reach13_02 : ReachesCoincidence sig13 ([0, 2], [2, 0]) := pathCheck_sound sig13 _ _ _ rfl res13_02
theorem reach13_12 : ReachesCoincidence sig13 ([1, 2], [2, 1]) := pathCheck_sound sig13 _ _ _ rfl res13_12
theorem reach14_01 : ReachesCoincidence sig14 ([0, 1], [1, 0]) := pathCheck_sound sig14 _ _ _ rfl res14_01
theorem reach14_02 : ReachesCoincidence sig14 ([0, 2], [2, 0]) := pathCheck_sound sig14 _ _ _ rfl res14_02
theorem reach14_12 : ReachesCoincidence sig14 ([1, 2], [2, 1]) := pathCheck_sound sig14 _ _ _ rfl res14_12
theorem reach15_01 : ReachesCoincidence sig15 ([0, 1], [1, 0]) := pathCheck_sound sig15 _ _ _ rfl res15_01
theorem reach15_02 : ReachesCoincidence sig15 ([0, 2], [2, 0]) := pathCheck_sound sig15 _ _ _ rfl res15_02
theorem reach15_12 : ReachesCoincidence sig15 ([1, 2], [2, 1]) := pathCheck_sound sig15 _ _ _ rfl res15_12
theorem reach16_01 : ReachesCoincidence sig16 ([0, 1], [1, 0]) := pathCheck_sound sig16 _ _ _ rfl res16_01
theorem reach16_02 : ReachesCoincidence sig16 ([0, 2], [2, 0]) := pathCheck_sound sig16 _ _ _ rfl res16_02
theorem reach16_12 : ReachesCoincidence sig16 ([1, 2], [2, 1]) := pathCheck_sound sig16 _ _ _ rfl res16_12
theorem reach17_01 : ReachesCoincidence sig17 ([0, 1], [1, 0]) := pathCheck_sound sig17 _ _ _ rfl res17_01
theorem reach17_02 : ReachesCoincidence sig17 ([0, 2], [2, 0]) := pathCheck_sound sig17 _ _ _ rfl res17_02
theorem reach17_12 : ReachesCoincidence sig17 ([1, 2], [2, 1]) := pathCheck_sound sig17 _ _ _ rfl res17_12
theorem reach18_01 : ReachesCoincidence sig18 ([0, 1], [1, 0]) := pathCheck_sound sig18 _ _ _ rfl res18_01
theorem reach18_02 : ReachesCoincidence sig18 ([0, 2], [2, 0]) := pathCheck_sound sig18 _ _ _ rfl res18_02
theorem reach18_12 : ReachesCoincidence sig18 ([1, 2], [2, 1]) := pathCheck_sound sig18 _ _ _ rfl res18_12
theorem reach19_01 : ReachesCoincidence sig19 ([0, 1], [1, 0]) := pathCheck_sound sig19 _ _ _ rfl res19_01
theorem reach19_02 : ReachesCoincidence sig19 ([0, 2], [2, 0]) := pathCheck_sound sig19 _ _ _ rfl res19_02
theorem reach19_12 : ReachesCoincidence sig19 ([1, 2], [2, 1]) := pathCheck_sound sig19 _ _ _ rfl res19_12

end Foundations.Substitutions.Dynamics.CoincidenceObstruction

#print axioms Foundations.Substitutions.Dynamics.CoincidenceObstruction.reach1_01

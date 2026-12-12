import Foundations.Substitutions.NeighborSearch

/-!
# Cycles of the neighbor graph are periodic orbits of integer digit differences

For a Parry row every incoming edge has a constant digit `c • e0` (`e0` the constant `1`).  One
step of the neighbor graph sends `d` to `invβ (d + (c' - c) • e0)`.  A walk therefore moves the
displacement by an affine map built from `invβ` and the digit differences, and a closed walk
forces the periodic-point equation

  `(1 - invβ^k) d = Σ_i Δ_i • invβ^(k-i) e0`.

This is the equation the periodic-word first search solves; the lemmas below are its soundness.
-/

namespace Foundations.Substitutions

variable {rel : List ℤ} {N : ℕ}

theorem invβ_add (y z : QV rel) : invβ rel (y + z) = invβ rel y + invβ rel z := by
  funext j
  simp only [invβ, Pi.add_apply]
  split_ifs <;> ring

theorem invβ_smul (c : ℚ) (y : QV rel) : invβ rel (c • y) = c • invβ rel y := by
  funext j
  simp only [invβ, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Division by `β` as a `ℚ`-linear map. -/
def invβLin (rel : List ℤ) : QV rel →ₗ[ℚ] QV rel where
  toFun := invβ rel
  map_add' := invβ_add
  map_smul' := fun c y => invβ_smul c y

section orbit
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- One step: add the digit difference at the origin direction `e`, then divide. -/
def stepD (L : M →ₗ[ℚ] M) (e : M) (d : M) (δ : ℚ) : M := L (d + δ • e)

def orbitEnd (L : M →ₗ[ℚ] M) (e d : M) (w : List ℚ) : M := w.foldl (stepD L e) d

/-- `Σ_i w_i • L^(k-i) e`. -/
def digitSum (L : M →ₗ[ℚ] M) (e : M) : List ℚ → M
  | [] => 0
  | δ :: w => δ • (L ^ (w.length + 1)) e + digitSum L e w

theorem orbitEnd_eq (L : M →ₗ[ℚ] M) (e : M) :
    ∀ (w : List ℚ) (d : M), orbitEnd L e d w = (L ^ w.length) d + digitSum L e w := by
  intro w
  induction w with
  | nil => intro d; simp [orbitEnd, digitSum]
  | cons δ w ih =>
    intro d
    have h : orbitEnd L e d (δ :: w) = orbitEnd L e (stepD L e d δ) w := rfl
    rw [h, ih]
    simp only [stepD, digitSum, List.length_cons, pow_succ, Module.End.mul_apply, map_add, map_smul]
    abel

/-- A closed orbit is exactly a solution of `(1 - L^k) d = Σ_i Δ_i L^(k-i) e`. -/
theorem orbitEnd_eq_self_iff (L : M →ₗ[ℚ] M) (e d : M) (w : List ℚ) :
    orbitEnd L e d w = d ↔ d - (L ^ w.length) d = digitSum L e w := by
  rw [orbitEnd_eq, sub_eq_iff_eq_add']
  exact eq_comm

end orbit

/-- A walk in the neighbor graph along a list of incoming-edge pairs. -/
def pathEnd (v : NVert rel N) (pairs : List (NEdge rel N × NEdge rel N)) : NVert rel N :=
  pairs.foldl (fun v ee => edgeTarget v ee.1 ee.2) v

/-- With constant digits the displacement moves by `stepD` with the digit difference. -/
theorem edgeTarget_fst_of_const (v : NVert rel N) (e e' : NEdge rel N) (c c' : ℚ) (e0 : QV rel)
    (he : e.digit = c • e0) (he' : e'.digit = c' • e0) :
    (edgeTarget v e e').1 = stepD (invβLin rel) e0 v.1 (c' - c) := by
  simp only [edgeTarget, stepD, invβLin, LinearMap.coe_mk, AddHom.coe_mk, he, he']
  congr 1
  rw [sub_smul]; abel

/-- Along a walk of constant-digit edges the displacement is the orbit of the digit differences. -/
theorem pathEnd_fst_eq_orbitEnd (e0 : QV rel) :
    ∀ (pairs : List (NEdge rel N × NEdge rel N)) (cs : List (ℚ × ℚ)) (v : NVert rel N),
      pairs.length = cs.length →
      (∀ i (h : i < pairs.length) (h' : i < cs.length),
        (pairs[i]).1.digit = (cs[i]).1 • e0 ∧ (pairs[i]).2.digit = (cs[i]).2 • e0) →
      (pathEnd v pairs).1 = orbitEnd (invβLin rel) e0 v.1 (cs.map fun c => c.2 - c.1) := by
  intro pairs
  induction pairs with
  | nil =>
    intro cs v hl _
    have : cs = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst this; simp [pathEnd, orbitEnd]
  | cons ee pairs ih =>
    intro cs v hl hd
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have h0 := hd 0 (by simp) (by simp)
      have hstep : (edgeTarget v ee.1 ee.2).1 = stepD (invβLin rel) e0 v.1 (c.2 - c.1) :=
        edgeTarget_fst_of_const v ee.1 ee.2 c.1 c.2 e0 h0.1 h0.2
      have hrest := ih cs (edgeTarget v ee.1 ee.2) (by simpa using hl) (by
        intro i hi hi'
        exact hd (i + 1) (by simpa using hi) (by simpa using hi'))
      have e1 : pathEnd v (ee :: pairs) = pathEnd (edgeTarget v ee.1 ee.2) pairs := rfl
      rw [e1, hrest, hstep]
      rfl

/-- **Cycles are periodic points.**  A closed walk of constant-digit edges satisfies the
periodic-point equation of its digit-difference word. -/
theorem cycle_periodic (e0 : QV rel) (pairs : List (NEdge rel N × NEdge rel N)) (cs : List (ℚ × ℚ))
    (v : NVert rel N) (hl : pairs.length = cs.length)
    (hd : ∀ i (h : i < pairs.length) (h' : i < cs.length),
      (pairs[i]).1.digit = (cs[i]).1 • e0 ∧ (pairs[i]).2.digit = (cs[i]).2 • e0)
    (hcyc : (pathEnd v pairs).1 = v.1) :
    v.1 - ((invβLin rel) ^ cs.length) v.1 =
      digitSum (invβLin rel) e0 (cs.map fun c => c.2 - c.1) := by
  have := pathEnd_fst_eq_orbitEnd e0 pairs cs v hl hd
  rw [hcyc] at this
  have h2 := (orbitEnd_eq_self_iff (invβLin rel) e0 v.1 (cs.map fun c => c.2 - c.1)).1 this.symm
  simpa using h2

end Foundations.Substitutions

#print axioms Foundations.Substitutions.cycle_periodic

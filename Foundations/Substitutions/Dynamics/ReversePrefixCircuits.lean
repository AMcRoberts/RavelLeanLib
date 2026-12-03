import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.Dynamics.OriginalBranchConstraints

/-! Reverse constraints on original prefix slots. A slot is an occurrence
position, shared by all the proposed pair branches that use it. The
constraints compare differences of its original prefix count vector. -/

namespace PisotSpec.ReversePrefixCircuits

variable {S A : Type*} [AddCommGroup A]

/-- A signed route between source slots, carrying the sum of its
prescribed differences. Reversed equations may be retained explicitly. -/
inductive Route (edge : S → S → A → Prop) : S → S → A → Prop where
  | nil (s : S) : Route edge s s 0
  | tail {s t u : S} {d e : A} :
      Route edge s t d → edge t u e → Route edge s u (d+e)

theorem Route.append {edge : S → S → A → Prop} {s t u : S} {d e : A}
    (a : Route edge s t d) (b : Route edge t u e) : Route edge s u (d+e) := by
  induction b with
  | nil => simpa using a
  | tail path step ih => simpa only [add_assoc] using Route.tail ih step

theorem Route.reverse {edge : S → S → A → Prop}
    (flip : ∀ {s t : S} {d : A}, edge s t d → edge t s (-d))
    {s t : S} {d : A} (path : Route edge s t d) : Route edge t s (-d) := by
  induction path with
  | nil => simp only [neg_zero]; exact .nil _
  | tail old step ih =>
    have first : Route edge _ _ (0 + -_) := Route.tail (.nil _) (flip step)
    have together := first.append ih
    simpa only [zero_add,neg_add_rev] using together

theorem Route.observed {edge : S → S → A → Prop} (prefixCount : S → A)
    (reads : ∀ s t d, edge s t d → prefixCount t-prefixCount s = d)
    {s t : S} {d : A} (path : Route edge s t d) :
    prefixCount t-prefixCount s = d := by
  induction path with
  | nil => exact sub_self _
  | @tail t u d e path step ih =>
    rw [← ih, ← reads t u e step]
    abel

/-- Eliminating the prefix counts is exact on a connected system of
reverse equations. One nonzero circuit sum rules out every source
ordering. If circuit sums vanish, the original prefix counts are
uniquely forced once the root count is specified. -/
theorem anchored_prefix_potential_iff (edge : S → S → A → Prop)
    (flip : ∀ {s t : S} {d : A}, edge s t d → edge t s (-d))
    (root : S) (connected : ∀ s : S, ∃ d, Route edge root s d) :
    (∃! prefixCount : S → A, prefixCount root = 0 ∧
      ∀ s t d, edge s t d → prefixCount t-prefixCount s = d) ↔
      ∀ s d, Route edge s s d → d = 0 := by
  classical
  constructor
  · rintro ⟨read,⟨_,hread⟩,_⟩ s d loop
    simpa using (loop.observed read hread).symm
  · intro loops
    let read (s : S) := Classical.choose (connected s)
    have path (s : S) : Route edge root s (read s) := Classical.choose_spec (connected s)
    have rootZero : read root = 0 := loops root _ (path root)
    have well : ∀ s t d, edge s t d → read t-read s = d := by
      intro s t d update
      have circuit : Route edge root root ((read s+d)+ -read t) :=
        (Route.tail (path s) update).append (Route.reverse (edge := edge) flip (path t))
      have closed := loops root _ circuit
      calc
        read t-read s = d - ((read s+d)+ -read t) := by abel
        _ = d := by rw [closed,sub_zero]
    refine ⟨read,⟨rootZero,well⟩,?_⟩
    intro other rules
    funext s
    have same := (path s).observed other rules.2
    simpa [rules.1] using same

/-- Every closed path of shared source-prefix slots cancels the
fresh emissions, including paths that use reversed equations. The
sum of the outgoing phases is the inflated sum of incoming phases. -/
theorem source_circuit_no_fresh_emission {R : Type*} [Ring R] [Module R A]
    (M : A →ₗ[R] A) (edge : S → S → (A × A) → Prop) (prefixCount : S → A)
    (reads : ∀ s t phase, edge s t phase →
      phase.2-M phase.1 = prefixCount t-prefixCount s)
    {root : S} {phase : A × A} (loop : Route edge root root phase) :
    phase.2 = M phase.1 := by
  have all {s t : S} {d : A × A} (path : Route edge s t d) :
      d.2-M d.1 = prefixCount t-prefixCount s := by
    induction path with
    | nil => simp
    | @tail t u d e prior step ih =>
      change d.2+e.2-M (d.1+e.1) = _
      rw [map_add]
      calc
        d.2+e.2-(M d.1+M e.1) = (d.2-M d.1)+(e.2-M e.1) := by abel
        _ = _ := by rw [ih,reads _ _ _ step]; abel
  exact sub_eq_zero.mp (by simpa using all loop)

/-- The two inverted corners of a source-slot rectangle cannot
occur in one physical sweep. A closed circuit therefore needs the
sharing of slots across parent comparisons. -/
theorem inverted_children_impossible
    (plusEarlierEnd plusLaterStart minusEarlierEnd minusLaterStart : ℝ)
    (plusOrder : plusEarlierEnd ≤ plusLaterStart)
    (minusOrder : minusEarlierEnd ≤ minusLaterStart) :
    ¬ (minusLaterStart < plusEarlierEnd ∧ plusLaterStart < minusEarlierEnd) := by
  intro h
  linarith [h.1,h.2]

/-- A four-branch source-slot circuit cannot re-emit its mixed
difference. All four emissions use the same original row and column
slots. Distinct branches can have entirely different parent offsets. -/
theorem rectangle_no_mixed_emission {R : Type*} [Ring R] [Module R A]
    (M : A →ₗ[R] A) (p₀ p₁ q₀ q₁ : A)
    (D₀₀ D₀₁ D₁₀ D₁₁ E₀₀ E₀₁ E₁₀ E₁₁ : A)
    (e₀₀ : E₀₀ = M D₀₀+q₀-p₀) (e₀₁ : E₀₁ = M D₀₁+q₁-p₀)
    (e₁₀ : E₁₀ = M D₁₀+q₀-p₁) (e₁₁ : E₁₁ = M D₁₁+q₁-p₁) :
    E₀₀+E₁₁-E₀₁-E₁₀ = M (D₀₀+D₁₁-D₀₁-D₁₀) := by
  rw [e₀₀,e₀₁,e₁₀,e₁₁]
  simp only [map_add,map_sub]
  abel

/-- When a reverse circuit fixes every prefix count, the unit
increments reconstruct a unique word. The choice of its order is
therefore removed from the replay problem. -/
theorem word_of_prefix_steps {n : ℕ} (size : ℕ) (P : ℕ → Fin n → ℤ)
    (start : P 0 = 0)
    (steps : ∀ j < size, ∃ a : Fin n, P (j+1) - P j = Pi.single a 1) :
    ∃! w : List (Fin n), w.length = size ∧ ∀ j ≤ size, Subst.ab (w.take j) = P j := by
  classical
  have addLetter (w : List (Fin n)) (j : ℕ) (hj : j < w.length) :
      Subst.ab (w.take (j+1)) = Subst.ab (w.take j) + Pi.single w[j] 1 := by
    have concat (u v : List (Fin n)) : Subst.ab (u++v) = Subst.ab u + Subst.ab v := by
      funext b
      simp [Subst.ab]
    rw [List.take_succ_eq_append_getElem hj,concat]
    congr 1
    funext b
    by_cases same : w[j] = b
    · simp [Subst.ab,same]
    · simp [Subst.ab,same,Ne.symm same]
  let letter (j : Fin size) := Classical.choose (steps j j.isLt)
  let w := List.ofFn letter
  have hw : w.length = size := by simp [w]
  have counted (j : ℕ) (hj : j ≤ size) : Subst.ab (w.take j) = P j := by
    induction j with
    | zero =>
      rw [List.take_zero,start]
      funext a
      simp [Subst.ab]
    | succ j ih =>
      have lt : j < size := by omega
      have record : P (j+1) - P j = Pi.single (letter ⟨j,lt⟩) 1 :=
        Classical.choose_spec (steps j lt)
      have hjw : j < w.length := by simpa [hw] using lt
      rw [addLetter w j hjw, ih (by omega)]
      have here : w[j] = letter ⟨j,lt⟩ := by simp [w]
      rw [here, ← record]
      abel
  refine ⟨w,⟨hw,counted⟩,?_⟩
  intro u rules
  apply List.ext_getElem (rules.1.trans hw.symm)
  intro j hu hw'
  have bound : j+1 ≤ size := by omega
  have e₁ := addLetter u j hu
  have e₂ := addLetter w j hw'
  rw [rules.2 (j+1) bound, rules.2 j (by omega)] at e₁
  rw [counted (j+1) bound, counted j (by omega)] at e₂
  have same := add_left_cancel (e₁.symm.trans e₂)
  by_contra diff
  have atU := congrFun same u[j]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne diff] at atU
  omega

/-- A finite family of circuit charges whose successors keep using
the same source-slot cancellation cannot conserve a nonzero charge. -/
theorem closed_circuit_charges_zero {V : Type*} [Fintype V]
    (step : A → A) (length : A →+ ℝ) (faithful : Function.Injective length)
    (beta : ℝ) (expanding : 1 < beta)
    (inflates : ∀ x, length (step x) = beta * length x)
    (next : V → V) (charge : V → A) (persists : ∀ v, charge (next v) = step (charge v)) :
    charge = 0 :=
  OriginalBranchConstraints.homogeneous_zero step length faithful beta expanding inflates
    (fun v w => w = next v) (fun v => ⟨next v,rfl⟩) charge
    (fun v _w edge => edge.symm ▸ persists v)

end PisotSpec.ReversePrefixCircuits

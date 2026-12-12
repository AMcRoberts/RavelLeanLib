import Mathlib

/-! Positive expansion and cancellation by a legal component exchange. -/

namespace Foundations.Spectral.ReplicaCluster

open scoped BigOperators

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def flip (R : Finset V) (η : V → Bool) : V → Bool :=
  fun v => if v ∈ R then !η v else η v

lemma flip_twice (R : Finset V) (η : V → Bool) : flip R (flip R η) = η := by
  funext v
  by_cases hv : v ∈ R <;> simp [flip, hv]

def flipEquiv (R : Finset V) : (V → Bool) ≃ (V → Bool) where
  toFun := flip R
  invFun := flip R
  left_inv := flip_twice R
  right_inv := flip_twice R

variable (support : I → Finset V) (w : I → (V → Bool) → ℝ)

def Local : Prop :=
  ∀ i η θ, (∀ v ∈ support i, η v = θ v) → w i η = w i θ

def Even : Prop := ∀ i η, w i (fun v => !η v) = w i η

omit [DecidableEq I] in
lemma flip_interaction (hl : Local support w) (he : Even w) (i : I) (R : Finset V)
    (hR : Disjoint (support i) R ∨ support i ⊆ R) (η : V → Bool) :
    w i (flip R η) = w i η := by
  rcases hR with hd | hs
  · apply hl i
    intro v hv
    simp [flip, fun h => Finset.disjoint_left.mp hd hv h]
  · rw [← he i η]
    apply hl i
    intro v hv
    simp [flip, hs hv]

def expansionWeight (w : I → (V → Bool) → ℝ) (base : I → ℝ)
    (s A : Finset I) (η : V → Bool) : ℝ :=
  (∏ i ∈ A, (w i η - base i)) * ∏ i ∈ s \ A, base i

omit [DecidableEq V] in
theorem product_expansion (base : I → ℝ) (s : Finset I) (η : V → Bool) :
    (∏ i ∈ s, w i η) = ∑ A ∈ s.powerset, expansionWeight w base s A η := by
  simpa [expansionWeight] using Finset.prod_add (fun i => w i η - base i) base s

omit [DecidableEq V] in
theorem expansionWeight_nonneg (base : I → ℝ) (s A : Finset I) (η : V → Bool)
    (hb : ∀ i, 0 ≤ base i) (hmin : ∀ i, base i ≤ w i η) :
    0 ≤ expansionWeight w base s A η :=
  mul_nonneg (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hmin i))
    (Finset.prod_nonneg fun i _ => hb i)

omit [DecidableEq V] in
/-- Requiring particular interactions to be active costs precisely
their active factors. Every other interaction is summed out exactly. -/
theorem required_interaction_weight (base : I → ℝ) (s S : Finset I) (hS : S ⊆ s) (η : V → Bool) :
    (∑ A ∈ s.powerset.filter (fun A => S ⊆ A), expansionWeight w base s A η) =
      (∏ i ∈ S, (w i η - base i)) * ∏ i ∈ s \ S, w i η := by
  classical
  let b (i : I) := if i ∈ S then 0 else base i
  let d (i : I) := w i η - base i
  let weight (A : Finset I) := (∏ i ∈ A, d i) * ∏ i ∈ s \ A, b i
  have expanded : (∏ i ∈ s, (d i + b i)) = ∑ A ∈ s.powerset, weight A := by
    exact Finset.prod_add d b s
  have product :
      (∏ i ∈ s, (d i + b i)) =
        (∏ i ∈ S, d i) * ∏ i ∈ s \ S, w i η := by
    rw [← Finset.prod_sdiff hS, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [b, hi]
    · exact Finset.prod_congr rfl fun i hi => by simp [b, d, (Finset.mem_sdiff.mp hi).2]
  have term (A : Finset I) :
      weight A = if S ⊆ A then expansionWeight w base s A η else 0 := by
    by_cases h : S ⊆ A
    · rw [if_pos h]
      unfold weight expansionWeight
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hn : i ∉ S := fun hs => (Finset.mem_sdiff.mp hi).2 (h hs)
      exact if_neg hn
    · rw [if_neg h]
      obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp h
      unfold weight
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hS hiS, hiA⟩) (show b i = 0 from if_pos hiS),
        mul_zero]
  rw [← product, expanded]
  simp_rw [term, Finset.sum_filter]

lemma expansionWeight_exchange (hl : Local support w) (he : Even w)
    (base : I → ℝ) (s A : Finset I) (R : Finset V)
    (legal : ∀ i ∈ A, Disjoint (support i) R ∨ support i ⊆ R) (η : V → Bool) :
    expansionWeight w base s A (flip R η) = expansionWeight w base s A η := by
  unfold expansionWeight
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by rw [flip_interaction support w hl he i R (legal i hi)])

noncomputable def boundaryWeight [Fintype V] (w : I → (V → Bool) → ℝ) (base : I → ℝ)
    (s A : Finset I) (boundary : Finset V) (η : V → Bool) : ℝ := by
  classical
  exact ∑ θ : V → Bool,
    if ∀ v ∈ boundary, θ v = η v then expansionWeight w base s A θ else 0

/-- Integrating out interior colors preserves a boundary exchange whenever it lifts
to a union of active components. -/
theorem boundaryWeight_exchange [Fintype V] (hl : Local support w) (he : Even w)
    (base : I → ℝ) (s A : Finset I) (boundary R : Finset V)
    (legal : ∀ i ∈ A, Disjoint (support i) R ∨ support i ⊆ R)
    (η η' : V → Bool) (hη : ∀ v ∈ boundary, flip R η v = η' v) :
    boundaryWeight w base s A boundary η' = boundaryWeight w base s A boundary η := by
  classical
  unfold boundaryWeight
  let f' : (V → Bool) → ℝ := fun θ =>
    if ∀ v ∈ boundary, θ v = η' v then expansionWeight w base s A θ else 0
  change (∑ θ : V → Bool, f' θ) = _
  rw [← Equiv.sum_comp (flipEquiv R) f']
  apply Finset.sum_congr rfl
  intro θ _
  have hb : (∀ v ∈ boundary, flip R θ v = η' v) ↔
      ∀ v ∈ boundary, θ v = η v := by
    apply forall_congr'
    intro v
    by_cases hv : v ∈ boundary
    · simp only [hv, true_implies, ← hη v hv]
      by_cases hR : v ∈ R <;> simp [flip, hR]
    · simp [hv]
  change f' (flip R θ) = _
  simp only [f', hb, expansionWeight_exchange support w hl he base s A R legal]

/-- A component exchange cancels a signed readout in each active term of the expansion. -/
theorem cancel_exchange [Fintype V] (hl : Local support w) (he : Even w)
    (base : I → ℝ) (s A : Finset I) (R : Finset V)
    (legal : ∀ i ∈ A, Disjoint (support i) R ∨ support i ⊆ R)
    (readout : (V → Bool) → ℝ) (odd : ∀ η, readout (flip R η) = -readout η) :
    (∑ η : V → Bool, expansionWeight w base s A η * readout η) = 0 := by
  let g : (V → Bool) → ℝ := fun η => expansionWeight w base s A η * readout η
  have hneg (η : V → Bool) : g (flip R η) = -g η := by
    simp only [g, expansionWeight_exchange support w hl he base s A R legal, odd, mul_neg]
  have hs : ∑ η : V → Bool, g (flip R η) = ∑ η : V → Bool, g η :=
    Equiv.sum_comp (flipEquiv R) g
  simp_rw [hneg] at hs
  rw [Finset.sum_neg_distrib] at hs
  change (∑ η : V → Bool, g η) = 0
  linarith only [hs]

/-- A chain of actually active interactions growing from a marked support. -/
inductive Reached (support : I → Finset V) (A : Finset I) (left : Finset V) : V → Prop where
  | seed {v : V} : v ∈ left → Reached support A left v
  | cross {i : I} {u v : V} : i ∈ A → u ∈ support i → v ∈ support i →
      Reached support A left u → Reached support A left v

omit [DecidableEq I] in
/-- Grow the marked component until maximal. Any interaction that meets
it is already wholly included. If the growth misses the other support,
the resulting component is a legal exchange. -/
theorem separated_or_reached [Fintype V] (A : Finset I) (left right : Finset V) :
    (∃ R : Finset V, left ⊆ R ∧ Disjoint R right ∧
      ∀ i ∈ A, Disjoint (support i) R ∨ support i ⊆ R) ∨
      ∃ v ∈ right, Reached support A left v := by
  classical
  by_cases h : ∃ v ∈ right, Reached support A left v
  · exact Or.inr h
  · left
    let R := Finset.univ.filter (Reached support A left)
    have mem (v : V) : v ∈ R ↔ Reached support A left v := by simp [R]
    refine ⟨R, fun _ hv => (mem _).mpr (.seed hv), Finset.disjoint_left.mpr ?_, ?_⟩
    · exact fun v hv hw => h ⟨v, hw, (mem v).mp hv⟩
    · intro i hi
      by_cases contact : ∃ v ∈ support i, v ∈ R
      · right
        obtain ⟨v, hv, hm⟩ := contact
        exact fun u hu => (mem u).mpr (.cross hi hv hu ((mem v).mp hm))
      · exact Or.inl (Finset.disjoint_left.mpr fun v hv hu => contact ⟨v, hv, hu⟩)

omit [DecidableEq V] [DecidableEq I] in
/-- A continuation past a level must use an active contact that actually
crosses that level. -/
theorem reached_crosses_level {A : Finset I} {left : Finset V} {v : V}
    (depth : V → ℕ) (k : ℕ) (initial : ∀ u ∈ left, depth u ≤ k)
    (h : Reached support A left v) (hv : k < depth v) :
    ∃ i ∈ A, ∃ u ∈ support i, ∃ z ∈ support i, depth u ≤ k ∧ k < depth z := by
  induction h with
  | seed hu => exact (not_lt_of_ge (initial _ hu) hv).elim
  | @cross i u z hi hu hz _ ih =>
      by_cases hb : k < depth u
      · exact ih hb
      · exact ⟨i, hi, u, hu, z, hz, le_of_not_gt hb, hv⟩

omit [DecidableEq V] [DecidableEq I] in
/-- If a contact can cross at most one level, a reached endpoint has a
distinct required interaction for every intervening cut. -/
theorem reached_distinct_contacts [Nonempty I] {A : Finset I} {left : Finset V} {v : V}
    (depth : V → ℕ) (k : ℕ) (initial : ∀ u ∈ left, depth u ≤ k)
    (h : Reached support A left v)
    (width : ∀ i ∈ A, ∀ u ∈ support i, ∀ z ∈ support i, depth z ≤ depth u + 1) :
    ∃ pick : ℕ → I, (∀ t ∈ Finset.Ico k (depth v), pick t ∈ A) ∧
      Set.InjOn pick (Finset.Ico k (depth v) : Set ℕ) ∧
      ∀ t ∈ Finset.Ico k (depth v), ∃ u ∈ support (pick t), ∃ z ∈ support (pick t),
        depth u ≤ t ∧ t < depth z := by
  classical
  have has (t : ℕ) (ht : t ∈ Finset.Ico k (depth v)) :=
    reached_crosses_level support depth t
      (fun u hu => (initial u hu).trans (Finset.mem_Ico.mp ht).1) h (Finset.mem_Ico.mp ht).2
  choose! f hf hs using has
  refine ⟨f, hf, ?_, hs⟩
  intro t ht s hs' eq
  obtain ⟨u, hu, z, hz, hlow, hhi⟩ := hs t ht
  obtain ⟨u', hu', z', hz', hlow', hhi'⟩ := hs s hs'
  rw [← eq] at hu' hz'
  have h1 := width (f t) (hf t ht) u hu z' hz'
  have h2 := width (f t) (hf t ht) u' hu' z hz
  omega

def readsOn (S : Finset V) (read : (V → Bool) → ℝ) : Prop :=
  ∀ η θ, (∀ v ∈ S, η v = θ v) → read η = read θ

def signedRead (read : (V → Bool) → ℝ) (η : V → Bool) : ℝ :=
  read η - read (fun v => !η v)

open Classical in
/-- Only active chains joining the two marked supports contribute to a
pair of signed readouts. The cancellation is exact for every pair of
replicas and for every permissible placement of the window. -/
theorem reached_correlation [Fintype V] (hl : Local support w) (he : Even w)
    (base : I → ℝ) (s : Finset I) (left right : Finset V)
    {f g : (V → Bool) → ℝ} (hf : readsOn left f) (hg : readsOn right g) :
    (∑ η : V → Bool, (∏ i ∈ s, w i η) * (signedRead f η * signedRead g η)) =
      ∑ A ∈ s.powerset.filter (fun A => ∃ v ∈ right, Reached support A left v),
        ∑ η : V → Bool, expansionWeight w base s A η * (signedRead f η * signedRead g η) := by
  classical
  have vanishes (A : Finset I) (hA : ¬ ∃ v ∈ right, Reached support A left v) :
      (∑ η : V → Bool,
        expansionWeight w base s A η * (signedRead f η * signedRead g η)) = 0 := by
    obtain ⟨R, hleft, hright, legal⟩ := (separated_or_reached support A left right).resolve_right hA
    apply cancel_exchange support w hl he base s A R legal
    intro η
    have a : f (flip R η) = f (fun v => !η v) :=
      hf _ _ fun v hv => by simp [flip, hleft hv]
    have b : f (fun v => !(flip R η v)) = f η :=
      hf _ _ fun v hv => by simp [flip, hleft hv]
    have c : g (flip R η) = g η := hg _ _ fun v hv => by
      have no : v ∉ R := fun h => Finset.disjoint_left.mp hright h hv
      simp [flip, no]
    have d : g (fun v => !(flip R η v)) = g (fun v => !η v) := hg _ _ fun v hv => by
      have no : v ∉ R := fun h => Finset.disjoint_left.mp hright h hv
      simp [flip, no]
    simp only [signedRead, a, b, c, d]
    ring
  simp_rw [product_expansion w base, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset
    (fun A => ∃ v ∈ right, Reached support A left v)]
  rw [Finset.sum_eq_zero (s := s.powerset.filter (fun A => ¬ ∃ v ∈ right, Reached support A left v))
    (fun A hA => vanishes A (Finset.mem_filter.mp hA).2), add_zero]

/-- An observable-dependent prefactor in a long-time estimate does not weaken
the rate for log-convex nonnegative transfer moments. -/
theorem first_ratio_from_long_time {a : ℕ → ℝ} {C r : ℝ} (a0 : 0 < a 0)
    (hr : 0 ≤ r) (convex : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2))
    (bound : ∀ n, a n ≤ C * r ^ n) : a 1 ≤ r * a 0 := by
  by_contra! bad
  let q := a 1 / a 0
  have hrq : r < q := (lt_div_iff₀ a0).mpr bad
  have hq : 0 < q := hr.trans_lt hrq
  have eq₀ : q * a 0 = a 1 := div_mul_cancel₀ _ a0.ne'
  have growth (n : ℕ) : 0 < a n ∧ q * a n ≤ a (n + 1) := by
    induction n with
    | zero => exact ⟨a0, eq₀.le⟩
    | succ n ih =>
        have hn : 0 < a (n + 1) := (mul_pos hq ih.1).trans_le ih.2
        refine ⟨hn, (mul_le_mul_iff_right₀ ih.1).mp ?_⟩
        calc
          _ = q * a n * a (n + 1) := by ring
          _ ≤ a (n + 1) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right ih.2 hn.le
          _ ≤ a n * a (n + 2) := convex n
  have lb (n : ℕ) : a 0 * q ^ n ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← mul_assoc, mul_comm _ q]
        exact (mul_le_mul_of_nonneg_left ih hq.le).trans (growth n).2
  have hn (n : ℕ) : a 0 ≤ C * (r / q) ^ n := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hq n)]
    exact (lb n).trans (bound n)
  have hlim : Filter.Tendsto (fun n : ℕ => C * (r / q) ^ n) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hq.le)
      ((div_lt_one hq).mpr hrq)).const_mul C
  exact a0.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hn)

/-- A long-time squared-norm estimate on an individual vector controls its
first step, without requiring the long-time prefactor to be uniform in that vector. -/
theorem first_step_of_symmetric_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) (symm : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v))
    (x : H) {C r : ℝ} (hr : 0 ≤ r) (hx : x ≠ 0)
    (bound : ∀ n, ‖(T^[n]) x‖ ^ 2 ≤ C * (r ^ 2) ^ n) :
    ‖T x‖ ≤ r * ‖x‖ := by
  let a := fun n : ℕ => ‖(T^[n]) x‖ ^ 2
  have ha₀ : 0 < a 0 := pow_pos (norm_pos_iff.mpr hx) 2
  have cv (n : ℕ) : a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    let u := (T^[n]) x
    have hinner : ‖T u‖ ^ 2 = inner ℝ u (T (T u)) := by
      rw [← symm, real_inner_self_eq_norm_sq]
    have hcs : ‖T u‖ ^ 2 ≤ ‖u‖ * ‖T (T u)‖ := by
      rw [hinner]
      exact real_inner_le_norm _ _
    have hsq : (‖T u‖ ^ 2) ^ 2 ≤ (‖u‖ * ‖T (T u)‖) ^ 2 := by
      gcongr
    simpa only [a, u, Function.iterate_succ_apply', mul_pow, Nat.reduceAdd] using hsq
  have hl : ‖T x‖ ^ 2 ≤ r ^ 2 * ‖x‖ ^ 2 := by
    simpa [a] using first_ratio_from_long_time ha₀ (sq_nonneg r) cv bound
  have hnorm := mul_nonneg hr (norm_nonneg x)
  rw [← mul_pow] at hl
  exact le_of_sq_le_sq hl hnorm

omit [DecidableEq V] in
/-- Coverage of a moving path in a random environment. One controls joint
bad-location moments; the bad locations need not be independent. -/
theorem path_activation_from_moments {Ω : Type*} [Fintype Ω] (s : Finset I)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (bad activation : Ω → I → ℝ) {q t : ℝ} (hq : 0 ≤ q)
    (ha : ∀ ω i, 0 ≤ activation ω i ∧ activation ω i ≤ q + bad ω i)
    (moments : ∀ A ⊆ s, (∑ ω, weight ω * ∏ i ∈ A, bad ω i) ≤ t ^ A.card) :
    (∑ ω, weight ω * ∏ i ∈ s, activation ω i) ≤ (t + q) ^ s.card := by
  classical
  have expand (ω : Ω) : (∏ i ∈ s, (bad ω i + q)) =
      ∑ A ∈ s.powerset, (∏ i ∈ A, bad ω i) * q ^ (s \ A).card := by
    simpa using Finset.prod_add (bad ω) (fun _ => q) s
  calc
    _ ≤ ∑ ω, weight ω * ∏ i ∈ s, (bad ω i + q) := by
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun i _ => (ha ω i).1) (fun i _ =>
          (ha ω i).2.trans_eq (add_comm q (bad ω i)))) (hw ω)
    _ = ∑ A ∈ s.powerset, (∑ ω, weight ω * ∏ i ∈ A, bad ω i) * q ^ (s \ A).card := by
      simp_rw [expand, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ ≤ ∑ A ∈ s.powerset, t ^ A.card * q ^ (s \ A).card := by
      exact Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_right
        (moments A (Finset.mem_powerset.mp hA)) (pow_nonneg hq _)
    _ = _ := by
      simpa using (Finset.prod_add (fun _ : I => t) (fun _ => q) s).symm

end Foundations.Spectral.ReplicaCluster

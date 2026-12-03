import Foundations.Substitutions.Dynamics.NativeExchangeCarrier

/-!
# Exact exchange and re-emission compatibility

The positive mass of every retained indexed child makes an extremal phase
rigid: a zero weighted defect at a maximum propagates that maximum to EVERY
child. For two-valued phases this gives an equivalence, with no cancellation
between different child occurrences.

Applied to the existing original interval vectors, a signed second observation
intertwines precisely when every child preserves its parent's sign. Thus an
arbitrary odd observation is not an additional dynamical copy. The condition
is about the full indexed exchange graph, not its capacity or its spectrum.

This does not prove that every NC obstruction has such a phase, or that a
phase descends to an extra factor of the original incidence polynomial.
-/

namespace PisotSpec

namespace Reemission

variable {V : Type*}

theorem sum_map_sub {R : Type*} [AddCommGroup R] (xs : List V) (f g : V → R) :
    (xs.map (fun v => f v - g v)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

/-- A nonnegative list sum can vanish only term by term. Lists retain
different occurrence indices even when they have the same target. -/
theorem sum_map_zero_iff (xs : List V) (f : V → ℝ)
    (nonneg : ∀ v ∈ xs, 0 ≤ f v) :
    (xs.map f).sum = 0 ↔ ∀ v ∈ xs, f v = 0 := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have hv := nonneg v (by simp)
    have ht : ∀ w ∈ xs, 0 ≤ f w := fun w hw => nonneg w (by simp [hw])
    have hs : 0 ≤ (xs.map f).sum := List.sum_nonneg (by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact ht w hw)
    rw [List.map_cons, List.sum_cons]
    constructor
    · intro h
      have hzero : f v = 0 := by linarith
      have htail : (xs.map f).sum = 0 := by linarith
      simpa [hzero] using (ih ht).mp htail
    · intro h
      rw [h v (by simp), (ih ht).mpr (fun w hw => h w (by simp [hw])), add_zero]

/-- At a phase maximum, mass conservation cannot hide a child with a
different phase: every summand has the same weak sign and positive weight. -/
theorem extremum_propagates (xs : List V) (mass phase : V → ℝ) (a : ℝ)
    (positive : ∀ v ∈ xs, 0 < mass v)
    (bounded : ∀ v ∈ xs, phase v ≤ a)
    (zero : (xs.map (fun v => (a - phase v) * mass v)).sum = 0) :
    ∀ v ∈ xs, phase v = a := by
  have terms := (sum_map_zero_iff xs (fun v => (a - phase v) * mass v)
    (fun v hv => mul_nonneg (sub_nonneg.mpr (bounded v hv)) (positive v hv).le)).mp zero
  intro v hv
  have h := (mul_eq_zero.mp (terms v hv)).resolve_right (ne_of_gt (positive v hv))
  linarith

/-- With a two-valued phase, the full signed defect vanishes exactly when
every indexed child has the parent's phase. -/
theorem binary_defect_zero_iff (xs : List V) (mass phase : V → ℝ) (a : ℝ)
    (positive : ∀ v ∈ xs, 0 < mass v)
    (binary : ∀ v ∈ xs, phase v = 1 ∨ phase v = -1)
    (parent : a = 1 ∨ a = -1) :
    (xs.map (fun v => (phase v - a) * mass v)).sum = 0 ↔
      ∀ v ∈ xs, phase v = a := by
  constructor
  · intro hz
    rcases parent with rfl | rfl
    · have hn : (xs.map (fun v => (1 - phase v) * mass v)).sum = 0 := by
        have term : (fun v => (1 - phase v) * mass v) =
            (fun v => (-1) * ((phase v - 1) * mass v)) := by funext v; ring
        rw [term, List.sum_map_mul_left, hz, mul_zero]
      exact extremum_propagates xs mass phase 1 positive
        (fun v hv => by rcases binary v hv with h | h <;> rw [h] <;> norm_num) hn
    · have hz' : (xs.map (fun v => (1 - (-phase v)) * mass v)).sum = 0 := by
        have term : (fun v => (1 - (-phase v)) * mass v) =
            (fun v => (phase v - -1) * mass v) := by funext v; ring
        rw [term]
        exact hz
      have same := extremum_propagates xs mass (fun v => -phase v) 1 positive
        (fun v hv => by rcases binary v hv with h | h <;> rw [h] <;> norm_num) hz'
      intro v hv
      linarith [same v hv]
  · intro same
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    rw [same v hv, sub_self, zero_mul]

/-- A phase preserved by every actual re-emission is preserved along every
finite path, regardless of branching and occurrence multiplicity. -/
theorem phase_path (children : V → List V) (phase : V → ℚ)
    (preserved : ∀ v, ∀ w ∈ children v, phase w = phase v)
    {v w : V} (path : Relation.ReflTransGen (fun v w => w ∈ children v) v w) :
    phase w = phase v := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact (preserved _ _ step).trans ih

/-- Every real phase with zero weighted re-emission defect is constant on
a finite strongly connected class. No sign or bounded-number-of-values
assumption is made. The maximum is attained because the class is finite. -/
theorem phase_constant [Fintype V] (children : V → List V) (mass phase : V → ℝ)
    (positive : ∀ v, 0 < mass v)
    (zero : ∀ v, ((children v).map (fun t => (phase v - phase t) * mass t)).sum = 0)
    (connected : ∀ u v, Relation.ReflTransGen (fun a b => b ∈ children a) u v) :
    ∀ u v, phase u = phase v := by
  classical
  intro u v
  obtain ⟨r, _, maximal⟩ := (Finset.univ : Finset V).exists_max_image phase
    ⟨u, Finset.mem_univ u⟩
  have bound : ∀ w, phase w ≤ phase r := fun w => maximal w (Finset.mem_univ w)
  have propagated : ∀ w, Relation.ReflTransGen (fun a b => b ∈ children a) r w →
      phase w = phase r := by
    intro w path
    induction path with
    | refl => rfl
    | @tail w z _ step ih =>
      have eqzero := zero w
      rw [ih] at eqzero
      exact extremum_propagates (children w) mass phase (phase r)
        (fun t _ => positive t) (fun t _ => bound t) eqzero z step
  exact (propagated u (connected r u)).trans (propagated v (connected r v)).symm

/-- Dividing an exact covariant mode by positive conserved mass produces
a phase with zero weighted defect. This step is valid on the entire graph. -/
theorem field_ratio_harmonic {K : Type*} [Field K]
    (embed : K →+* ℝ) (children : V → List V) (beta : K) (mass mode : V → K)
    (positive : ∀ v, 0 < embed (mass v))
    (conserved : ∀ v, ((children v).map mass).sum = beta * mass v)
    (covariant : ∀ v, ((children v).map mode).sum = beta * mode v) :
    ∀ v, ((children v).map
      (fun t => (embed (mode v / mass v) - embed (mode t / mass t)) * embed (mass t))).sum = 0 := by
  have hn : ∀ v, mass v ≠ 0 := by
    intro v hz
    have := positive v
    rw [hz, map_zero] at this
    exact (lt_irrefl 0) this
  have prod : ∀ t, embed (mode t / mass t) * embed (mass t) = embed (mode t) := by
    intro t
    rw [← map_mul, div_mul_cancel₀ _ (hn t)]
  intro v
  have term : (fun t => (embed (mode v / mass v) - embed (mode t / mass t)) * embed (mass t)) =
      (fun t => embed (mode v / mass v) * embed (mass t) - embed (mode t)) := by
    funext t
    rw [sub_mul, prod t]
  rw [term, sum_map_sub, List.sum_map_mul_left]
  have cm : ((children v).map (fun t => embed (mass t))).sum = embed (beta * mass v) := by
    simpa only [map_list_sum, List.map_map, Function.comp_def] using congrArg embed (conserved v)
  have dm : ((children v).map (fun t => embed (mode t))).sum = embed (beta * mode v) := by
    simpa only [map_list_sum, List.map_map, Function.comp_def] using congrArg embed (covariant v)
  rw [cm, dm, ← map_mul, ← map_sub]
  have algebra : mode v / mass v * (beta * mass v) - beta * mode v = 0 := by
    field_simp [hn v]
    <;> ring
  rw [algebra, map_zero]

/-- Exact field-valued mode rigidity. For any field with a faithful real
embedding (in particular the distinguished embedding of Q(beta)), two
eigenmodes for the same multiplier on a finite strongly connected child
graph are proportional if one has positive embedded mass at every vertex.
No approximation, separation, or external Perron-Frobenius theorem is used. -/
theorem field_mode_proportional {K : Type*} [Field K] [Fintype V]
    (embed : K →+* ℝ) (children : V → List V) (beta : K) (mass mode : V → K)
    (positive : ∀ v, 0 < embed (mass v))
    (conserved : ∀ v, ((children v).map mass).sum = beta * mass v)
    (covariant : ∀ v, ((children v).map mode).sum = beta * mode v)
    (connected : ∀ u v, Relation.ReflTransGen (fun a b => b ∈ children a) u v) :
    ∀ u v, mode u * mass v = mode v * mass u := by
  have hn : ∀ v, mass v ≠ 0 := by
    intro v hz
    have := positive v
    rw [hz, map_zero] at this
    exact (lt_irrefl 0) this
  have same := phase_constant children (fun v => embed (mass v))
    (fun v => embed (mode v / mass v)) positive
    (field_ratio_harmonic embed children beta mass mode positive conserved covariant) connected
  intro u v
  have eqratio := embed.injective (same u v)
  exact (div_eq_div_iff (hn u) (hn v)).mp eqratio

/-- A reference vertex fixes the unique field scalar of the whole class. -/
theorem field_mode_eq_scalar {K : Type*} [Field K] [Fintype V]
    (embed : K →+* ℝ) (children : V → List V) (beta : K) (mass mode : V → K)
    (positive : ∀ v, 0 < embed (mass v))
    (conserved : ∀ v, ((children v).map mass).sum = beta * mass v)
    (covariant : ∀ v, ((children v).map mode).sum = beta * mode v)
    (connected : ∀ u v, Relation.ReflTransGen (fun a b => b ∈ children a) u v)
    (root : V) : ∀ v, mode v = (mode root / mass root) * mass v := by
  have hn : mass root ≠ 0 := by
    intro hz
    have := positive root
    rw [hz, map_zero] at this
    exact (lt_irrefl 0) this
  intro v
  have eqn := field_mode_proportional embed children beta mass mode positive
    conserved covariant connected v root
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  exact eqn

/-- A harmonic phase has no new maximum in the transient part of a finite
graph: it is bounded by its values on ANY set reachable from every vertex. -/
theorem phase_le_of_boundary [Fintype V] (children : V → List V) (mass phase : V → ℝ)
    (positive : ∀ v, 0 < mass v)
    (zero : ∀ v, ((children v).map (fun t => (phase v - phase t) * mass t)).sum = 0)
    (boundary : Set V) (reaches : ∀ v, ∃ w ∈ boundary,
      Relation.ReflTransGen (fun a b => b ∈ children a) v w)
    (a : ℝ) (bound : ∀ w ∈ boundary, phase w ≤ a) : ∀ v, phase v ≤ a := by
  classical
  intro v
  obtain ⟨r, _, maximal⟩ := (Finset.univ : Finset V).exists_max_image phase
    ⟨v, Finset.mem_univ v⟩
  have upper : ∀ w, phase w ≤ phase r := fun w => maximal w (Finset.mem_univ w)
  obtain ⟨w, hw, path⟩ := reaches r
  have same : phase w = phase r := by
    clear hw
    induction path with
    | refl => rfl
    | @tail u w _ step ih =>
      have eqzero := zero u
      rw [ih] at eqzero
      exact extremum_propagates (children u) mass phase (phase r)
        (fun t _ => positive t) (fun t _ => upper t) eqzero w step
  exact (upper v).trans (same ▸ bound w hw)

/-- Boundary values determine the entire harmonic phase. In applications
the boundary can be one representative from each terminal SCC. -/
theorem phase_zero_of_boundary [Fintype V] (children : V → List V) (mass phase : V → ℝ)
    (positive : ∀ v, 0 < mass v)
    (zero : ∀ v, ((children v).map (fun t => (phase v - phase t) * mass t)).sum = 0)
    (boundary : Set V) (reaches : ∀ v, ∃ w ∈ boundary,
      Relation.ReflTransGen (fun a b => b ∈ children a) v w)
    (boundaryZero : ∀ w ∈ boundary, phase w = 0) : ∀ v, phase v = 0 := by
  have upper := phase_le_of_boundary children mass phase positive zero boundary reaches 0
    (fun w hw => (boundaryZero w hw).le)
  have negzero : ∀ v, ((children v).map (fun t => (-phase v - -phase t) * mass t)).sum = 0 := by
    intro v
    have term : (fun t => (-phase v - -phase t) * mass t) =
        (fun t => (-1) * ((phase v - phase t) * mass t)) := by funext t; ring
    rw [term, List.sum_map_mul_left, zero v, mul_zero]
  have lower := phase_le_of_boundary children mass (fun v => -phase v) positive negzero
    boundary reaches 0 (fun w hw => by rw [boundaryZero w hw, neg_zero])
  intro v
  linarith [upper v, lower v]

/-- Exact field modes agreeing on a reachable boundary agree everywhere.
Transient paths introduce no additional conserved original-field mode. -/
theorem field_mode_unique_of_boundary {K : Type*} [Field K] [Fintype V]
    (embed : K →+* ℝ) (children : V → List V) (beta : K) (mass f g : V → K)
    (positive : ∀ v, 0 < embed (mass v))
    (conserved : ∀ v, ((children v).map mass).sum = beta * mass v)
    (fcov : ∀ v, ((children v).map f).sum = beta * f v)
    (gcov : ∀ v, ((children v).map g).sum = beta * g v)
    (boundary : Set V) (reaches : ∀ v, ∃ w ∈ boundary,
      Relation.ReflTransGen (fun a b => b ∈ children a) v w)
    (agree : ∀ w ∈ boundary, f w = g w) : f = g := by
  have dcov : ∀ v, ((children v).map (fun t => f t - g t)).sum = beta * (f v - g v) := by
    intro v
    rw [sum_map_sub, fcov, gcov, mul_sub]
  have harmonic := field_ratio_harmonic embed children beta mass (fun v => f v - g v)
    positive conserved dcov
  have hz := phase_zero_of_boundary children (fun v => embed (mass v))
    (fun v => embed ((f v - g v) / mass v)) positive harmonic boundary reaches
    (fun w hw => by rw [agree w hw, sub_self, zero_div, map_zero])
  funext v
  have hdiv : (f v - g v) / mass v = 0 := embed.injective (by simpa using hz v)
  have hn : mass v ≠ 0 := by
    intro h
    have := positive v
    rw [h, map_zero] at this
    exact (lt_irrefl 0) this
  exact sub_eq_zero.mp ((div_eq_zero_iff).mp hdiv |>.resolve_right hn)

/-- Exchange within a complete strongly connected class kills every ODD
conserved field mode when the interval mass is even. This is a dynamical
statement, not a bound on the number of auxiliary states. -/
theorem odd_field_mode_zero {K : Type*} [Field K] [Fintype V]
    (embed : K →+* ℝ) (children : V → List V) (beta : K) (mass mode : V → K)
    (positive : ∀ v, 0 < embed (mass v))
    (conserved : ∀ v, ((children v).map mass).sum = beta * mass v)
    (covariant : ∀ v, ((children v).map mode).sum = beta * mode v)
    (connected : ∀ u v, Relation.ReflTransGen (fun a b => b ∈ children a) u v)
    (exchange : V → V) (even : ∀ v, mass (exchange v) = mass v)
    (odd : ∀ v, mode (exchange v) = -mode v) : ∀ v, mode v = 0 := by
  intro v
  have eqn := field_mode_proportional embed children beta mass mode positive
    conserved covariant connected (exchange v) v
  rw [even, odd] at eqn
  have realEq := congrArg embed eqn
  simp only [map_mul, map_neg] at realEq
  have hz : embed (mode v) = 0 := by nlinarith [positive v]
  exact embed.injective (by simpa using hz)

end Reemission

variable {n : ℕ}

theorem originalIntervalCharge_positive (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (v : OriginalOverlap n)
    (legal : Subst.IsOverlap ell (originalProjection ell v)) :
    0 < Lam ell (originalIntervalCharge ell v) := by
  have geometric : PairedOccurrenceEnumeration.InteriorOverlap
      (nativeGeometry sigma beta ell) (nativePairState ell v) := by
    dsimp only [PairedOccurrenceEnumeration.InteriorOverlap, nativeGeometry, nativePairState]
    change Lam ell v.2.2 < ell v.1 ∧ -ell v.2.1 < Lam ell v.2.2 at legal
    constructor <;> linarith [legal.1, legal.2]
  rw [Lam_originalIntervalCharge sigma beta ell v]
  exact PairedOccurrenceEnumeration.overlap_mass_positive
    (nativeGeometry sigma beta ell) lengths.1 (nativePairState ell v) geometric

/-- Exact original-vector criterion. It needs no irreducibility, no unit
condition and no assumption that the trap is aligned. -/
theorem orientationDefect_zero_iff_preserved (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (h : V → ℚ) (binary : ∀ v, h v = 1 ∨ h v = -1) (v : V) :
    orientationDefect sigma ell V closed h v = 0 ↔
      ∀ t ∈ originalChildren sigma ell V closed v, h t = h v := by
  constructor
  · intro zero
    have flux := orientationDefect_physical_flux sigma beta ell V closed h v
    rw [zero] at flux
    have zeroLam : Lam ell (0 : Fin n → ℚ) = 0 := by simp [Lam]
    have fluxzero : ((originalChildren sigma ell V closed v).map (fun t =>
        (((h t : ℝ) - (h v : ℝ))) * Lam ell (originalIntervalCharge ell t.val))).sum = 0 := by
      simpa only [zeroLam, Rat.cast_sub, Lam_originalIntervalCharge sigma beta ell] using flux.symm
    have same := (Reemission.binary_defect_zero_iff
      (originalChildren sigma ell V closed v)
      (fun t => Lam ell (originalIntervalCharge ell t.val)) (fun t => (h t : ℝ)) (h v : ℝ)
      (fun t _ => originalIntervalCharge_positive sigma beta ell lengths t.val (legal _ t.property))
      (fun t _ => by rcases binary t with ht | ht <;> simp [ht])
      (by rcases binary v with hv | hv <;> simp [hv])).mp fluxzero
    intro t ht
    exact_mod_cast same t ht
  · intro same
    unfold orientationDefect
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    rw [same t ht, sub_self, zero_smul]

/-- A signed copy intertwines the ORIGINAL action exactly when there is
no sign switch on ANY retained indexed child. -/
theorem orientedObservation_intertwines_iff_preserved (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (h : V → ℚ) (binary : ∀ v, h v = 1 ∨ h v = -1) :
    (∀ x, orientedObservation ell V h ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x) =
      originalGraphTransfer sigma ell V closed (orientedObservation ell V h x)) ↔
      ∀ v, ∀ t ∈ originalChildren sigma ell V closed v, h t = h v := by
  rw [orientedObservation_intertwines_iff sigma irreducible beta nonnegative ell lengths V closed h]
  exact forall_congr' fun v =>
    orientationDefect_zero_iff_preserved sigma beta ell lengths V closed legal h binary v

/-- Observe an ORIGINAL-coordinate covariant mode. This is a consequence
of its exact incidence equation, not an assumed scalar conservation law. -/
theorem original_mode_observed_covariant (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (mode : V → Fin n → ℚ)
    (covariant : ∀ v, ((originalChildren sigma ell V closed v).map mode).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (mode v)) :
    ∀ v, ((originalChildren sigma ell V closed v).map (fun t => Lam ell (mode t))).sum =
      beta * Lam ell (mode v) := by
  intro v
  have observed := congrArg (Lam ell) (covariant v)
  rw [Lam_list_sum, List.map_map, Lam_mulVec sigma.mat beta ell lengths.2] at observed
  exact observed

/-- The actual complete child graph has the positive conserved mass used
in the rigidity theorems. All repeated occurrence targets remain in the sum. -/
theorem original_interval_observed_conserved (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) :
    ∀ v, ((originalChildren sigma ell V closed v).map
      (fun t => Lam ell (originalIntervalCharge ell t.val))).sum =
      beta * Lam ell (originalIntervalCharge ell v.val) :=
  original_mode_observed_covariant sigma beta ell lengths V closed
    (fun t => originalIntervalCharge ell t.val)
    (originalChildren_charge_sum sigma irreducible beta nonnegative ell lengths V closed)

/-- ORIGINAL-coordinate modes are fixed by their boundary values.
In particular, one representative per terminal strongly connected class
determines every original-coordinate re-emission mode, including all
transient states. This is an exact uniqueness result, not a state-count bound. -/
theorem original_mode_unique_of_boundary (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (f g : V → Fin n → ℚ)
    (fcov : ∀ v, ((originalChildren sigma ell V closed v).map f).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (f v))
    (gcov : ∀ v, ((originalChildren sigma ell V closed v).map g).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (g v))
    (boundary : Set V) (reaches : ∀ v, ∃ w ∈ boundary,
      Relation.ReflTransGen (fun a b => b ∈ originalChildren sigma ell V closed a) v w)
    (agree : ∀ w ∈ boundary, f w = g w) : f = g := by
  have same := Reemission.field_mode_unique_of_boundary (RingHom.id ℝ)
    (originalChildren sigma ell V closed) beta
    (fun t => Lam ell (originalIntervalCharge ell t.val))
    (fun t => Lam ell (f t)) (fun t => Lam ell (g t))
    (fun t => originalIntervalCharge_positive sigma beta ell lengths t.val (legal _ t.property))
    (original_interval_observed_conserved sigma irreducible beta nonnegative ell lengths V closed)
    (original_mode_observed_covariant sigma beta ell lengths V closed f fcov)
    (original_mode_observed_covariant sigma beta ell lengths V closed g gcov)
    boundary reaches (fun w hw => congrArg (Lam ell) (agree w hw))
  funext v
  exact Lam_injective_of_irreducible sigma irreducible beta ell lengths (congrFun same v)

/-- A covariant odd current on a complete exchange-invariant class
can live only in the original length kernel. Irreducibility is not used
to identify this active component. -/
theorem original_odd_mode_in_length_kernel (sigma : Subst n)
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (exclosed : ∀ v ∈ V, originalExchange v ∈ V)
    (mode : V → Fin n → ℚ)
    (covariant : ∀ v, ((originalChildren sigma ell V closed v).map mode).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (mode v))
    (connected : ∀ u v, Relation.ReflTransGen
      (fun a b => b ∈ originalChildren sigma ell V closed a) u v)
    (odd : ∀ v, mode (fibreExchange V exclosed v) = -mode v) :
    ∀ v, Lam ell (mode v) = 0 := by
  have even : ∀ v : V,
      Lam ell (originalIntervalCharge ell (fibreExchange V exclosed v).val) =
        Lam ell (originalIntervalCharge ell v.val) :=
    fun v => originalIntervalCharge_observed_exchange ell v.val
  have oddObserved : ∀ v, Lam ell (mode (fibreExchange V exclosed v)) = -Lam ell (mode v) := by
    intro v
    rw [odd]
    simp [Lam]
  have zero := Reemission.odd_field_mode_zero (RingHom.id ℝ)
    (originalChildren sigma ell V closed) beta
    (fun t => Lam ell (originalIntervalCharge ell t.val))
    (fun t => Lam ell (mode t))
    (fun t => originalIntervalCharge_positive sigma beta ell lengths t.val (legal _ t.property))
    (originalChildren_charge_sum_observed sigma beta nonnegative ell lengths V closed)
    (original_mode_observed_covariant sigma beta ell lengths V closed mode covariant)
    connected (fibreExchange V exclosed) even oddObserved
  simpa using zero

/-- Only the support generated by the actual current needs to be
faithfully observed. Additional original factors outside that support
are immaterial. -/
theorem original_odd_mode_zero_of_visible_support (sigma : Subst n)
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (exclosed : ∀ v ∈ V, originalExchange v ∈ V)
    (mode : V → Fin n → ℚ)
    (covariant : ∀ v, ((originalChildren sigma ell V closed v).map mode).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (mode v))
    (connected : ∀ u v, Relation.ReflTransGen
      (fun a b => b ∈ originalChildren sigma ell V closed a) u v)
    (odd : ∀ v, mode (fibreExchange V exclosed v) = -mode v)
    (visible : ∀ x ∈ Submodule.span ℚ (Set.range mode), Lam ell x = 0 → x = 0) :
    ∀ v, mode v = 0 := by
  intro v
  exact visible (mode v) (Submodule.subset_span ⟨v, rfl⟩)
    (original_odd_mode_in_length_kernel sigma beta nonnegative ell lengths V closed legal
      exclosed mode covariant connected odd v)

/-- On a complete strongly connected class preserved by sheet exchange,
an odd ORIGINAL-coordinate covariant mode must vanish. Neither an auxiliary
dimension nor an arbitrary signed copy supplies the missing carrier. -/
theorem original_odd_mode_zero (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (closed : OriginalClosed sigma ell V)
    (legal : ∀ v ∈ V, Subst.IsOverlap ell (originalProjection ell v))
    (exclosed : ∀ v ∈ V, originalExchange v ∈ V)
    (mode : V → Fin n → ℚ)
    (covariant : ∀ v, ((originalChildren sigma ell V closed v).map mode).sum =
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (mode v))
    (connected : ∀ u v, Relation.ReflTransGen
      (fun a b => b ∈ originalChildren sigma ell V closed a) u v)
    (odd : ∀ v, mode (fibreExchange V exclosed v) = -mode v) : ∀ v, mode v = 0 := by
  apply original_odd_mode_zero_of_visible_support sigma beta nonnegative ell lengths V closed legal
    exclosed mode covariant connected odd
  intro x _ hx
  apply Lam_injective_of_irreducible sigma irreducible beta ell lengths
  rw [hx]
  simp [Lam]

end PisotSpec

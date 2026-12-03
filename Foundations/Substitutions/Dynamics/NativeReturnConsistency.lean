import Foundations.Substitutions.Dynamics.NativePhaseCoupling

/-! A finite recurrent class can check its exact original phase using
one reset at each vertex and all indexed edges. An edge failure gives
two explicitly ordered compositions of actual returns. -/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Matrix

variable {n : ℕ} (σ : Subst n)

def relativePrefixCounts (W : List (Overlap n × (ℕ × ℕ))) : Fin n → ℤ :=
  ab (σ.indexedPrefixWord false W) - ab (σ.indexedPrefixWord true W)

private theorem equal_depth_outcome_iff
    (U V : List (Overlap n × (ℕ × ℕ))) (D : Fin n → ℤ)
    (depth : U.length = V.length) :
    indexedPhaseOutcome σ U D = indexedPhaseOutcome σ V D ↔
      relativePrefixCounts σ U = relativePrefixCounts σ V := by
  unfold indexedPhaseOutcome relativePrefixCounts
  rw [depth, add_sub_assoc, add_sub_assoc, add_right_inj]

/-- If a loop moves the actual fixed point of a positive loop, reversing
the order of the two loops changes the count outcome before any reset. -/
theorem moving_loop_forces_order_effect {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {D : Fin n → ℤ} (past : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    {U V : List (Overlap n × (ℕ × ℕ))}
    (v : σ.IndexedOverlapWalk β ℓ o V o)
    (positive : 0 < U.length) (fixed : indexedPhaseOutcome σ U D = D)
    (moved : indexedPhaseOutcome σ V D ≠ D) :
    relativePrefixCounts σ (U ++ V) ≠ relativePrefixCounts σ (V ++ U) := by
  intro same
  have depth : (U ++ V).length = (V ++ U).length := by simp [Nat.add_comm]
  have eq := (equal_depth_outcome_iff σ _ _ D depth).mpr same
  rw [indexedPhaseOutcome_append, indexedPhaseOutcome_append, fixed] at eq
  have next := historyPhase_append σ past v
  exact moved (fixed_return_phase_unique σ pisot hℓ next past U positive eq.symm fixed)

private theorem edge_and_back_either_moves {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {s t : Overlap n} {D E : Fin n → ℤ}
    (pastS : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    (pastT : HistoryPhase σ (β := β) (ℓ := ℓ) t E)
    {P Q : List (Overlap n × (ℕ × ℕ))}
    (forward : σ.IndexedOverlapWalk β ℓ s P t)
    (positive : 0 < P.length) (bad : indexedPhaseOutcome σ P D ≠ E) :
    indexedPhaseOutcome σ (P ++ Q) D ≠ D ∨ indexedPhaseOutcome σ (Q ++ P) E ≠ E := by
  by_contra! both
  have next : HistoryPhase σ (β := β) (ℓ := ℓ) t (indexedPhaseOutcome σ P D) :=
    historyPhase_append σ pastS forward
  have fnext : indexedPhaseOutcome σ (Q ++ P) (indexedPhaseOutcome σ P D) =
      indexedPhaseOutcome σ P D := by
    rw [indexedPhaseOutcome_append σ Q P, ← indexedPhaseOutcome_append σ P Q, both.1]
  apply bad
  exact fixed_return_phase_unique σ pisot hℓ next pastT (Q ++ P)
    (by simp only [List.length_append]; omega) fnext both.2

theorem indexedPhaseOutcome_single
    (o : Overlap n) (j k : ℕ) (D : Fin n → ℤ) :
    indexedPhaseOutcome σ [(o, j, k)] D = σ.mat *ᵥ D + σ.stepDefect o j k := by
  have singleton (w : List (Fin n)) : w.flatMap (σ.iter 0) = w := by simp [Subst.iter]
  simp only [indexedPhaseOutcome, List.length_cons, List.length_nil, zero_add, pow_one,
    indexedPrefixWord, sheetPrefix, Bool.false_eq_true, if_false, if_true, singleton, List.append_nil,
    stepDefect]
  abel

/-- A failed path equation with an available return path yields two
equal-depth returns, by taking the two orders of the reset and the
offending loop. This binary test sees fresh and persistent action. -/
theorem reset_mismatch_yields_return_fork {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {s t : Overlap n} {D E : Fin n → ℤ}
    (pastS : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    (pastT : HistoryPhase σ (β := β) (ℓ := ℓ) t E)
    {US UT P Q : List (Overlap n × (ℕ × ℕ))}
    (uS : σ.IndexedOverlapWalk β ℓ s US s) (uT : σ.IndexedOverlapWalk β ℓ t UT t)
    (posS : 0 < US.length) (posT : 0 < UT.length)
    (fixedS : indexedPhaseOutcome σ US D = D) (fixedT : indexedPhaseOutcome σ UT E = E)
    (forward : σ.IndexedOverlapWalk β ℓ s P t)
    (back : σ.IndexedOverlapWalk β ℓ t Q s)
    (positive : 0 < P.length) (bad : indexedPhaseOutcome σ P D ≠ E) :
    ∃ o, (o = s ∨ o = t) ∧ ∃ (F : Fin n → ℤ) (U V : List (Overlap n × (ℕ × ℕ))),
      HistoryPhase σ (β := β) (ℓ := ℓ) o F ∧
      σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
      U.length = V.length ∧ relativePrefixCounts σ U ≠ relativePrefixCounts σ V := by
  rcases edge_and_back_either_moves σ pisot hℓ pastS pastT forward (Q := Q) positive bad with
    moveS | moveT
  · have v := forward.append σ back
    exact ⟨s, Or.inl rfl, D, US ++ (P ++ Q), (P ++ Q) ++ US, pastS,
      uS.append σ v, v.append σ uS, by simp only [List.length_append]; omega,
      moving_loop_forces_order_effect σ pisot hℓ pastS v posS fixedS moveS⟩
  · have v := back.append σ forward
    exact ⟨t, Or.inr rfl, E, UT ++ (Q ++ P), (Q ++ P) ++ UT, pastT,
      uT.append σ v, v.append σ uT, by simp only [List.length_append]; omega,
      moving_loop_forces_order_effect σ pisot hℓ pastT v posT fixedT moveT⟩

/-- On a complete strongly connected class, any failure of a reset
assignment on one indexed edge can be reconstructed as a return fork
inside the class, retaining all original occurrence indices. -/
theorem reset_edge_failure_yields_return_fork {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) s t)
    (D : Overlap n → Fin n → ℤ)
    (actual : ∀ o ∈ T, HistoryPhase σ (β := β) (ℓ := ℓ) o (D o))
    (reset : ∀ o ∈ T, ∃ U : List (Overlap n × (ℕ × ℕ)),
      σ.IndexedOverlapWalk β ℓ o U o ∧ 0 < U.length ∧ indexedPhaseOutcome σ U (D o) = D o)
    {s : Overlap n} (hs : s ∈ T) (j k : ℕ)
    (hj : j < (σ.img s.1).length) (hk : k < (σ.img s.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ s j k))
    (bad : σ.mat *ᵥ D s + σ.stepDefect s j k ≠ D (σ.childAt β ℓ s j k)) :
    ∃ o ∈ T, ∃ (F : Fin n → ℤ) (U V : List (Overlap n × (ℕ × ℕ))),
      HistoryPhase σ (β := β) (ℓ := ℓ) o F ∧
      σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
      U.length = V.length ∧ relativePrefixCounts σ U ≠ relativePrefixCounts σ V := by
  let t := σ.childAt β ℓ s j k
  have ht : t ∈ T := trap.closed _ hs _ (σ.isChild_childAt β ℓ s j k hj hk legal)
  have forward : σ.IndexedOverlapWalk β ℓ s [(s, j, k)] t := .cons hj hk legal (.nil _)
  obtain ⟨Q, back⟩ := indexed_of_reachable σ (connected t ht s hs)
  obtain ⟨US, uS, posS, fS⟩ := reset s hs
  obtain ⟨UT, uT, posT, fT⟩ := reset t ht
  obtain ⟨o, loc, F, U, V, past, pathU, pathV, depth, diff⟩ :=
    reset_mismatch_yields_return_fork σ pisot hℓ (actual s hs) (actual t ht)
      uS uT posS posT fS fT forward back (by simp) (by rwa [indexedPhaseOutcome_single])
  have ho : o ∈ T := loc.elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ht)
  exact ⟨o, ho, F, U, V, past, pathU, pathV, depth, diff⟩

/-- The complete phase equations on the original integer coordinates. -/
def IsPhaseAssignment {β : ℝ} {ℓ : Fin n → ℝ} (T : Finset (Overlap n))
    (D : Overlap n → Fin n → ℤ) : Prop :=
  (∀ o ∈ T, HistoryPhase σ (β := β) (ℓ := ℓ) o (D o)) ∧
  (∀ o ∈ T, ∀ j k : ℕ, j < (σ.img o.1).length → k < (σ.img o.2.1).length →
    IsOverlap ℓ (σ.childAt β ℓ o j k) →
    D (σ.childAt β ℓ o j k) = σ.mat *ᵥ D o + σ.stepDefect o j k)

/-- On an actual finite recurrent class, a single reset per vertex
suffices to test whether any order-of-return effect exists. -/
theorem exact_phase_assignment_iff_return_coherence {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (connected : ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) s t)
    {s : Overlap n} (hs : s ∈ T) {D₀ : Fin n → ℤ}
    (past : HistoryPhase σ (β := β) (ℓ := ℓ) s D₀) :
    (∃ D, IsPhaseAssignment σ (β := β) (ℓ := ℓ) T D) ↔
      ∀ o ∈ T, ∀ U V : List (Overlap n × (ℕ × ℕ)),
        σ.IndexedOverlapWalk β ℓ o U o → σ.IndexedOverlapWalk β ℓ o V o →
        U.length = V.length → relativePrefixCounts σ U = relativePrefixCounts σ V := by
  classical
  constructor
  · rintro ⟨D, _, edges⟩ o ho U V u v depth
    apply (equal_depth_outcome_iff σ U V (D o) depth).mp
    exact (all_indexed_paths_follow_phase_assignment σ trap D edges u ho).symm.trans
      (all_indexed_paths_follow_phase_assignment σ trap D edges v ho)
  · intro coherent
    obtain ⟨v, hv, _, _, U, _, u, _, posU, _, _⟩ :=
      σ.exists_trap_returnPrefixComparison pisot.2.1 hℓ trap hs
    have supply (o : Overlap n) (ho : o ∈ T) :
        ∃ E, HistoryPhase σ (β := β) (ℓ := ℓ) o E ∧
          ∃ W : List (Overlap n × (ℕ × ℕ)),
            σ.IndexedOverlapWalk β ℓ o W o ∧ 0 < W.length ∧ indexedPhaseOutcome σ W E = E := by
      obtain ⟨P, p⟩ := indexed_of_reachable σ (connected o ho v hv)
      obtain ⟨Q, q⟩ := indexed_of_reachable σ (connected v hv o ho)
      obtain ⟨A, a⟩ := indexed_of_reachable σ (connected s hs o ho)
      let W := (P ++ U) ++ Q
      have w : σ.IndexedOverlapWalk β ℓ o W o := (p.append σ u).append σ q
      have posW : 0 < W.length := by simp only [W, List.length_append]; omega
      have arrived := historyPhase_append σ past a
      refine ⟨_, return_phase_iterate_realized σ arrived w n, W, w, posW, ?_⟩
      exact reset_is_fixed_return_phase σ pisot hℓ arrived w posW
    let D (o : Overlap n) : Fin n → ℤ := if h : o ∈ T then Classical.choose (supply o h) else 0
    have data (o : Overlap n) (ho : o ∈ T) :
        HistoryPhase σ (β := β) (ℓ := ℓ) o (D o) ∧
          ∃ W : List (Overlap n × (ℕ × ℕ)),
            σ.IndexedOverlapWalk β ℓ o W o ∧ 0 < W.length ∧ indexedPhaseOutcome σ W (D o) = D o := by
      simpa only [D, dif_pos ho] using Classical.choose_spec (supply o ho)
    refine ⟨D, fun o ho => (data o ho).1, ?_⟩
    intro o ho j k hj hk legal
    by_contra bad
    obtain ⟨r, hr, E, P, Q, _, p, q, depth, diff⟩ :=
      reset_edge_failure_yields_return_fork σ pisot hℓ trap connected D
        (fun t ht => (data t ht).1) (fun t ht => (data t ht).2) ho j k hj hk legal (Ne.symm bad)
    exact diff (coherent r hr P Q p q depth)

private theorem split_indexed_walk {β : ℝ} {ℓ : Fin n → ℝ} {s t : Overlap n}
    {W : List (Overlap n × (ℕ × ℕ))} (path : σ.IndexedOverlapWalk β ℓ s W t) (m : ℕ) :
    ∃ o, σ.IndexedOverlapWalk β ℓ s (W.take m) o ∧
      σ.IndexedOverlapWalk β ℓ o (W.drop m) t := by
  induction path generalizing m with
  | nil => cases m <;> exact ⟨_, .nil _, .nil _⟩
  | @cons parent target j k rest hj hk ho tail ih =>
    cases m with
    | zero => exact ⟨parent, .nil _, .cons hj hk ho tail⟩
    | succ m =>
      obtain ⟨o, lead, suffix⟩ := ih m
      exact ⟨o, .cons hj hk ho lead, suffix⟩

private theorem indexed_path_stays_in_trap {β : ℝ} {ℓ : Fin n → ℝ}
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    {s t : Overlap n} {W : List (Overlap n × (ℕ × ℕ))}
    (path : σ.IndexedOverlapWalk β ℓ s W t) (start : s ∈ T) : t ∈ T := by
  induction path with
  | nil => exact start
  | @cons o _ j k _ hj hk legal _ ih =>
    exact ih (trap.closed o start _ (σ.isChild_childAt β ℓ o j k hj hk legal))

/-- Once the actual indexed continuation has length at least the
alphabet size, its endpoint phase is independent of the phase with
which that same physical overlap was reached. -/
theorem long_shared_path_erases_input_phase {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) {o : Overlap n}
    {D E : Fin n → ℤ} (pastD : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (pastE : HistoryPhase σ (β := β) (ℓ := ℓ) o E)
    (W : List (Overlap n × (ℕ × ℕ))) (long : n ≤ W.length) :
    indexedPhaseOutcome σ W D = indexedPhaseOutcome σ W E := by
  have diff : indexedPhaseOutcome σ W D - indexedPhaseOutcome σ W E =
      (σ.mat ^ W.length) *ᵥ (D - E) :=
    indexedPhaseOutcome_iterate_sub σ W 1 E D |>.trans (by simp)
  apply sub_eq_zero.mp
  rw [diff, show W.length = (W.length - n) + n by omega, pow_add, ← mulVec_mulVec,
    pisot_history_phases_killed_at_dimension σ pisot hℓ pastE pastD, mulVec_zero]

/-- After the entry transient, any exact terminal count can be
reconstructed from the last `n` indexed edges and a single actual
reference phase at their starting overlap. No phase choices are
discarded inside that suffix. -/
theorem indexed_phase_has_finite_suffix_memory {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (reference : Overlap n → Fin n → ℤ)
    (actual : ∀ o ∈ T, HistoryPhase σ (β := β) (ℓ := ℓ) o (reference o))
    {s t : Overlap n} {D : Fin n → ℤ} (start : s ∈ T)
    (past : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    {W : List (Overlap n × (ℕ × ℕ))}
    (path : σ.IndexedOverlapWalk β ℓ s W t) (long : n ≤ W.length) :
    ∃ o ∈ T, let suffix := W.drop (W.length - n)
      σ.IndexedOverlapWalk β ℓ o suffix t ∧ suffix.length = n ∧
      indexedPhaseOutcome σ W D = indexedPhaseOutcome σ suffix (reference o) := by
  let m := W.length - n
  obtain ⟨o, lead, tail⟩ := split_indexed_walk σ path m
  have ho := indexed_path_stays_in_trap σ trap lead start
  have depth : (W.drop m).length = n := by rw [List.length_drop]; dsimp [m]; omega
  have arrival := historyPhase_append σ past lead
  have erased := long_shared_path_erases_input_phase σ pisot hℓ arrival (actual o ho)
    (W.drop m) depth.ge
  refine ⟨o, ho, tail, depth, ?_⟩
  calc
    _ = indexedPhaseOutcome σ (W.take m ++ W.drop m) D := by rw [List.take_append_drop]
    _ = _ := (indexedPhaseOutcome_append σ _ _ _).trans erased

/-- A minimal reachable descendant set is a closed recurrent class.
The construction takes place inside the original source's reachable
trap and retains the path from its actual seed. -/
theorem exists_reachable_recurrent_trap {β : ℝ} {ℓ : Fin n → ℝ}
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    {s : Overlap n} (hs : s ∈ T) :
    ∃ (C : Finset (Overlap n)) (o : Overlap n), C ⊆ T ∧ o ∈ C ∧
      Relation.ReflTransGen (σ.IsChild β ℓ) s o ∧ σ.IsTrapSet β ℓ C ∧
      ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen (σ.IsChild β ℓ) u v := by
  classical
  let reaches := Relation.ReflTransGen (σ.IsChild β ℓ)
  let descendants (o : Overlap n) := T.filter (reaches o)
  have memdesc (a b : Overlap n) : b ∈ descendants a ↔ b ∈ T ∧ reaches a b :=
    Finset.mem_filter
  have self (o : Overlap n) (ho : o ∈ T) : o ∈ descendants o :=
    (memdesc _ _).mpr ⟨ho, .refl⟩
  have sub {u v : Overlap n} (path : reaches u v) : descendants v ⊆ descendants u := by
    intro a ha
    obtain ⟨hT, reach⟩ := (memdesc _ _).mp ha
    exact (memdesc _ _).mpr ⟨hT, path.trans reach⟩
  obtain ⟨o, ho, minimum⟩ := (descendants s).exists_min_image
    (fun o => (descendants o).card) ⟨s, self s hs⟩
  obtain ⟨inT, initial⟩ := (memdesc s o).mp ho
  let C := descendants o
  have subT : C ⊆ T := fun a ha => ((memdesc _ _).mp ha).1
  have closed : σ.IsTrapSet β ℓ C := by
    refine ⟨fun a ha => trap.overlap a (subT ha), fun a ha => trap.noncoin a (subT ha), ?_⟩
    intro a ha b edge
    exact (memdesc _ _).mpr ⟨trap.closed a (subT ha) b edge, ((memdesc _ _).mp ha).2.tail edge⟩
  refine ⟨C, o, subT, self o inT, initial, closed, ?_⟩
  intro u hu v hv
  have ou := ((memdesc _ _).mp hu).2
  have uv : descendants u ⊆ descendants o := sub ou
  have hcard := minimum u ((memdesc s u).mpr ⟨subT hu, initial.trans ou⟩)
  have same := Finset.eq_of_subset_of_card_le uv hcard
  exact ((memdesc u v).mp (same ▸ hv)).2

private theorem real_overlap_has_history_phase {β : ℝ} {ℓ : Fin n → ℝ}
    {o : Overlap n} (real : σ.RealOverlap β ℓ o) :
    ∃ D, HistoryPhase σ (β := β) (ℓ := ℓ) o D := by
  obtain ⟨m, a, i, j, r, s, hi, hj, hr, hs, label, plus, minus, offset, overlap⟩ := real
  let w := σ.iter m a
  let D := ab (w.take j) - (ab (w.take r) - ab (w.take s)) - ab (w.take i)
  have source : SourcePhase σ (ℓ := ℓ) o D :=
    ⟨m, a, i, j, r, s, hi, hj, hr, hs, label, plus, minus, offset, overlap, rfl⟩
  refine ⟨D, o, D, [], source, .nil o, ?_⟩
  simp [one_mulVec, indexedPrefixWord]

/-- Any actual finite trap has an actual recurrent descendant class.
On that class either every indexed edge preserves one exact
original phase assignment, or two equal-length actual returns
produce different original relative prefix counts. -/
theorem realized_trap_phase_alternative {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    {seed : Overlap n} (hs : seed ∈ T) (real : σ.RealOverlap β ℓ seed) :
    ∃ (C : Finset (Overlap n)) (o : Overlap n), C ⊆ T ∧ o ∈ C ∧
      Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧ σ.IsTrapSet β ℓ C ∧
      (∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen (σ.IsChild β ℓ) u v) ∧
      ((∃ D, IsPhaseAssignment σ (β := β) (ℓ := ℓ) C D) ∨
        ∃ t ∈ C, ∃ (D : Fin n → ℤ) (U V : List (Overlap n × (ℕ × ℕ))),
          HistoryPhase σ (β := β) (ℓ := ℓ) t D ∧
          σ.IndexedOverlapWalk β ℓ t U t ∧ σ.IndexedOverlapWalk β ℓ t V t ∧
          U.length = V.length ∧ relativePrefixCounts σ U ≠ relativePrefixCounts σ V) := by
  classical
  obtain ⟨C, o, subset, ho, reaches, closed, connected⟩ := exists_reachable_recurrent_trap σ trap hs
  obtain ⟨E, initial⟩ := real_overlap_has_history_phase σ real
  obtain ⟨W, path⟩ := indexed_of_reachable σ reaches
  have arrived := historyPhase_append σ initial path
  refine ⟨C, o, subset, ho, reaches, closed, connected, ?_⟩
  by_cases assignment : ∃ D, IsPhaseAssignment σ (β := β) (ℓ := ℓ) C D
  · exact Or.inl assignment
  · have fails := mt
      (exact_phase_assignment_iff_return_coherence σ pisot hℓ closed connected ho arrived).mpr assignment
    push Not at fails
    obtain ⟨t, ht, U, V, u, v, depth, diff⟩ := fails
    obtain ⟨A, a⟩ := indexed_of_reachable σ (connected o ho t ht)
    exact Or.inr ⟨t, ht, _, U, V, historyPhase_append σ arrived a, u, v, depth, diff⟩

/-- The original count emitted afresh on one legal edge, using a
reference actual phase at both endpoints. -/
def indexedPhaseResidual (reference : Overlap n → Fin n → ℤ)
    (s t : Overlap n) (j k : ℕ) : Fin n → ℤ :=
  σ.mat *ᵥ reference s + σ.stepDefect s j k - reference t

/-- Residuals are transported by the original incidence through the
remaining indexed edges, preserving the point at which each enters. -/
noncomputable def pathPhaseResidual {β : ℝ} {ℓ : Fin n → ℝ} (reference : Overlap n → Fin n → ℤ) :
    List (Overlap n × (ℕ × ℕ)) → Fin n → ℤ
  | [] => 0
  | (s, j, k) :: rest =>
      (σ.mat ^ rest.length) *ᵥ
        indexedPhaseResidual σ reference s (σ.childAt β ℓ s j k) j k +
        pathPhaseResidual (β := β) (ℓ := ℓ) reference rest

theorem phaseOutcome_eq_reference_add_residual {β : ℝ} {ℓ : Fin n → ℝ}
    (reference : Overlap n → Fin n → ℤ) {s t : Overlap n}
    {W : List (Overlap n × (ℕ × ℕ))} (path : σ.IndexedOverlapWalk β ℓ s W t) :
    indexedPhaseOutcome σ W (reference s) =
      reference t + pathPhaseResidual σ (β := β) (ℓ := ℓ) reference W := by
  induction path with
  | nil => simp [indexedPhaseOutcome, indexedPrefixWord, one_mulVec, pathPhaseResidual]
  | @cons o t j k rest hj hk legal tail ih =>
    let c := σ.childAt β ℓ o j k
    let input := indexedPhaseOutcome σ [(o,j,k)] (reference o)
    have difference : indexedPhaseOutcome σ rest input - indexedPhaseOutcome σ rest (reference c) =
        (σ.mat ^ rest.length) *ᵥ (input - reference c) :=
      indexedPhaseOutcome_iterate_sub σ rest 1 (reference c) input |>.trans (by simp)
    have lhs : indexedPhaseOutcome σ ((o,j,k) :: rest) (reference o) =
        indexedPhaseOutcome σ rest input :=
      indexedPhaseOutcome_append σ [(o,j,k)] rest (reference o)
    have res : input - reference c = indexedPhaseResidual σ reference o c j k := by
      unfold input indexedPhaseResidual
      rw [indexedPhaseOutcome_single]
    rw [lhs, pathPhaseResidual, ← res, ← difference, ih]
    abel

/-- For a Pisot characteristic polynomial every fresh residual is
killed by the alphabet power. Its effect on shorter continuations is
retained by the exact path sum. -/
theorem indexed_phase_residual_killed {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    (reference : Overlap n → Fin n → ℤ) {s : Overlap n} (j k : ℕ)
    (hj : j < (σ.img s.1).length) (hk : k < (σ.img s.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ s j k))
    (source : HistoryPhase σ (β := β) (ℓ := ℓ) s (reference s))
    (target : HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ s j k)
      (reference (σ.childAt β ℓ s j k))) :
    (σ.mat ^ n) *ᵥ indexedPhaseResidual σ reference s (σ.childAt β ℓ s j k) j k = 0 :=
  pisot_history_phases_killed_at_dimension σ pisot hℓ target
    (historyPhase_child σ source j k hj hk legal)

/-- Every transported local injection is the difference of two
actual phases at the same physical endpoint. Both take the identical
indexed suffix after the injection. -/
theorem indexed_phase_residual_power_realized {β : ℝ} {ℓ : Fin n → ℝ}
    (reference : Overlap n → Fin n → ℤ) {s t : Overlap n} (j k : ℕ)
    (hj : j < (σ.img s.1).length) (hk : k < (σ.img s.2.1).length)
    (legal : IsOverlap ℓ (σ.childAt β ℓ s j k))
    (source : HistoryPhase σ (β := β) (ℓ := ℓ) s (reference s))
    (target : HistoryPhase σ (β := β) (ℓ := ℓ) (σ.childAt β ℓ s j k)
      (reference (σ.childAt β ℓ s j k)))
    {W : List (Overlap n × (ℕ × ℕ))}
    (suffix : σ.IndexedOverlapWalk β ℓ (σ.childAt β ℓ s j k) W t) :
    ∃ D E, HistoryPhase σ (β := β) (ℓ := ℓ) t D ∧ HistoryPhase σ (β := β) (ℓ := ℓ) t E ∧
      D - E = (σ.mat ^ W.length) *ᵥ indexedPhaseResidual σ reference s (σ.childAt β ℓ s j k) j k := by
  have moved := historyPhase_child σ source j k hj hk legal
  refine ⟨_, _, historyPhase_append σ moved suffix, historyPhase_append σ target suffix, ?_⟩
  unfold indexedPhaseResidual
  simpa only [Function.iterate_one, one_mul, indexedPhaseOutcome] using indexedPhaseOutcome_iterate_sub σ W 1
    (reference (σ.childAt β ℓ s j k)) (σ.mat *ᵥ reference s + σ.stepDefect s j k)

/-- An invariant original subgroup containing all local injections
contains every discrepancy accumulated from a reference phase. -/
theorem pathPhaseResidual_mem {β : ℝ} {ℓ : Fin n → ℝ}
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (reference : Overlap n → Fin n → ℤ) (S : AddSubgroup (Fin n → ℤ))
    (stable : ∀ x ∈ S, σ.mat *ᵥ x ∈ S)
    (edge : ∀ o ∈ T, ∀ j k : ℕ, j < (σ.img o.1).length → k < (σ.img o.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ o j k) →
      indexedPhaseResidual σ reference o (σ.childAt β ℓ o j k) j k ∈ S)
    {s t : Overlap n} {W : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ s W t) (hs : s ∈ T) :
    pathPhaseResidual σ (β := β) (ℓ := ℓ) reference W ∈ S := by
  have powers (x : Fin n → ℤ) (hx : x ∈ S) (r : ℕ) : (σ.mat ^ r) *ᵥ x ∈ S := by
    induction r with
    | zero => simpa only [pow_zero, one_mulVec] using hx
    | succ r ih => rw [pow_succ', ← mulVec_mulVec]; exact stable _ ih
  induction walk with
  | nil => exact S.zero_mem
  | @cons o t j k W hj hk legal rest ih =>
    have inside := trap.closed _ hs _ (σ.isChild_childAt β ℓ o j k hj hk legal)
    exact S.add_mem (powers _ (edge o hs j k hj hk legal) W.length) (ih inside)

/-- The smallest incidence-invariant subgroup generated by the edge
residuals already accounts for all long-history phase discrepancies.
The proof reads the actual last `n` indexed edges. -/
theorem long_history_discrepancy_mem {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (trap : σ.IsTrapSet β ℓ T)
    (reference : Overlap n → Fin n → ℤ)
    (actual : ∀ o ∈ T, HistoryPhase σ (β := β) (ℓ := ℓ) o (reference o))
    (S : AddSubgroup (Fin n → ℤ)) (stable : ∀ x ∈ S, σ.mat *ᵥ x ∈ S)
    (edge : ∀ o ∈ T, ∀ j k : ℕ, j < (σ.img o.1).length → k < (σ.img o.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ o j k) →
      indexedPhaseResidual σ reference o (σ.childAt β ℓ o j k) j k ∈ S)
    {s t : Overlap n} {D : Fin n → ℤ} (hs : s ∈ T)
    (past : HistoryPhase σ (β := β) (ℓ := ℓ) s D)
    {W : List (Overlap n × (ℕ × ℕ))}
    (walk : σ.IndexedOverlapWalk β ℓ s W t) (long : n ≤ W.length) :
    indexedPhaseOutcome σ W D - reference t ∈ S := by
  obtain ⟨o, ho, path, _, eq⟩ :=
    indexed_phase_has_finite_suffix_memory σ pisot hℓ trap reference actual hs past walk long
  rw [eq, phaseOutcome_eq_reference_add_residual σ reference path, add_sub_cancel_left]
  exact pathPhaseResidual_mem σ trap reference S stable edge path ho

end Foundations.FiniteAdelicCarrier.Fourier

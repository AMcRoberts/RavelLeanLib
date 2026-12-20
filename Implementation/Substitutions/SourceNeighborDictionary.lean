import Implementation.Substitutions.SourceNeighborGlue
import Foundations.Substitutions.Dynamics.TileIntertwining

/-!
# Dictionary: the concrete neighbor graph is the abstract tile-model graph

The abstract model of `TileIntertwining` works with real classes `(d, b, b')`.  This file shows that
exact coordinates in `ℚ[β]` are faithfully encoded by their real value, so equalities of
`QV`-vertices are equalities of real classes.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions Foundations.RootIsolation
open Foundations.FiniteAdelicCarrier.Executable

/-- Evaluation at the Perron root is injective on exact coordinates: `1, β, …, β^{n-1}` are linearly
independent over `ℚ` because the relation polynomial is irreducible, monic, of degree `n`. -/
theorem qeval_eq_zero_imp (p : ParrySourceParam) (x : QV p.rel)
    (h : qeval p.domain.β x = 0) : x = 0 := by
  set β := p.domain.β with hβ
  set f := (quotientRelationPolynomial p.1).toPolynomial with hf
  have hf0 : Polynomial.aeval β f = 0 := by
    rw [Polynomial.aeval_def]
    exact quotientRelationPolynomial_eval₂_zero_of_root p.1 β p.domain.root
  have hmin : minpoly ℚ β = f :=
    (minpoly.eq_of_irreducible_of_monic p.irreducible hf0
      (quotientRelationPolynomial_monic _)).symm
  let g : Polynomial ℚ := ∑ i : Fin p.rel.length, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
  have hg0 : Polynomial.aeval β g = 0 := by
    simp only [g, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    simpa [qeval] using h
  have hgdeg : g.degree < (p.rel.length : WithBot ℕ) := Polynomial.degree_sum_fin_lt _
  have hg : g = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero ℚ β hne hg0
    rw [hmin, hf] at hle
    have hd : (quotientRelationPolynomial p.1).toPolynomial.degree = (p.rel.length : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (quotientRelationPolynomial_monic _).ne_zero,
        quotientRelationPolynomial_natDegree]
    rw [hd] at hle
    exact absurd (lt_of_le_of_lt hle hgdeg) (lt_irrefl _)
  funext i
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff i.val) hg
  simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem qeval_injective (p : ParrySourceParam) :
    Function.Injective (qeval p.domain.β : QV p.rel → ℝ) := by
  intro x y hxy
  have : x - y = 0 := qeval_eq_zero_imp p (x - y) (by rw [qeval_sub, hxy, sub_self])
  exact sub_eq_zero.mp this


open Foundations.Substitutions.Dynamics.TileAlignment

/-- The Parry substitution of the row. -/
abbrev dσ (p : ParrySourceParam) : Foundations.WordSubstitution.Substitution (Fin p.scan.N) := derivedSubstitution (parrySchema.at () ()) p

/-! ### the occurrence list of a word is its tile row -/

theorem tilesFrom_wordSteps {A : Type*} (W : A → ℝ) (a : A) :
    ∀ (w pre : List A),
      tilesFrom W (wsum W pre) w = (wordSteps a pre w).map fun e => (wsum W e.pre, e.letter) := by
  intro w
  induction w with
  | nil => intro pre; simp [tilesFrom, wordSteps]
  | cons x w ih =>
    intro pre
    simp only [tilesFrom, wordSteps_cons, List.map_cons]
    congr 1
    have := ih (pre ++ [x])
    rw [wsum_append] at this
    simpa [wsum] using this

theorem list_sum_single {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup) (a : α)
    (ha : a ∈ L) (g : α → ℕ) (h : ∀ b ∈ L, b ≠ a → g b = 0) : (L.map g).sum = g a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    by_cases hba : b = a
    · subst hba
      have : (L.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
        exact h c (List.mem_cons_of_mem _ hc) (fun hca => hnd.1 (hca ▸ hc))
      rw [this]; simp
    · have hb : g b = 0 := h b (List.mem_cons_self ..) hba
      have haL : a ∈ L := by
        rcases List.mem_cons.1 ha with h' | h'
        · exact absurd h'.symm hba
        · exact h'
      rw [hb, zero_add]
      exact ih hnd.2 haL (fun c hc hca => h c (List.mem_cons_of_mem _ hc) hca)

theorem sum_flatMap_nat {α β : Type*} (L : List α) (g : α → List β) (h : β → ℕ) :
    ((L.flatMap g).map h).sum = (L.map fun b => ((g b).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Summing over all edges of the Parry table only sees the edges of one parent when the summand
vanishes off that parent. -/
theorem sum_steps_parent (p : ParrySourceParam) (f : PrefixSuffixStep (Fin p.scan.N) → ℕ)
    (a : Fin p.scan.N) (hf : ∀ s ∈ pL p, s.parent ≠ a → f s = 0) :
    ((pL p).map f).sum = ((wordSteps a [] (dσ p a)).map f).sum := by
  have hL : pL p = (List.finRange p.scan.N).flatMap (fun b => wordSteps b [] (dσ p b)) := rfl
  rw [hL, sum_flatMap_nat]
  rw [list_sum_single (List.finRange p.scan.N) (List.nodup_finRange _) a (List.mem_finRange a)]
  intro b hb hba
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
  apply hf s
  · rw [hL]; exact List.mem_flatMap.2 ⟨b, hb, hs⟩
  · rw [mem_wordSteps_parent b [] _ hs]; exact hba


/-! ### real scale of the exact coordinates -/

theorem omega_scale (p : ParrySourceParam) :
    ∃ c : ℝ, 0 < c ∧ (∀ q : QV p.rel, (p.expanding () ()).value q = c * qeval p.domain.β q) ∧
      ∀ b, (p.perronData () ()).omega_dual b = c * qeval p.domain.β (wvec p b) := by
  obtain ⟨c, hc, hv⟩ := source_value_scale_pos p
  refine ⟨c, hc, hv, fun b => ?_⟩
  have h := (p.expanding () ()).letter b
  rw [hv] at h
  exact h.symm

theorem digit_value (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N)) :
    (p.expanding () ()).value (digitQc p e) = (e.pre.map (p.perronData () ()).omega_dual).sum := by
  show (p.expanding () ()).value (digitQ p e) = _
  exact Foundations.Substitutions.Geometry.ExactGamma.value_rationalize_wordPowerBasisVector_sum (parrySchema.basis () () p)
    (p.perronData () ()) (finAlphabetTable p.scan.N) p.weight (p.expanding () ()) _

/-! ### the target of an edge pair, in real terms -/

theorem edgeTarget_eq_iff (p : ParrySourceParam) (v v' : NVert p.rel p.scan.N)
    (e e' : NEdge p.rel p.scan.N) :
    edgeTarget v e e' = v' ↔ e.parent = v'.2.1 ∧ e'.parent = v'.2.2 ∧
      qeval p.domain.β v.1 + qeval p.domain.β e'.digit - qeval p.domain.β e.digit =
        p.domain.β * qeval p.domain.β v'.1 := by
  have h0 : (p.rel.getD 0 0 : ℚ) ≠ 0 := by exact_mod_cast p.rel0_ne
  obtain ⟨x, y, z⟩ := v'
  simp only [edgeTarget, Prod.mk.injEq]
  have key : invβ p.rel (v.1 + e'.digit - e.digit) = x ↔
      qeval p.domain.β v.1 + qeval p.domain.β e'.digit - qeval p.domain.β e.digit =
        p.domain.β * qeval p.domain.β x := by
    constructor
    · intro h
      have h1 : v.1 + e'.digit - e.digit = mulβ p.rel x := by
        rw [← h, mulβ_invβ p.rel h0]
      have h2 := congrArg (qeval p.domain.β) h1
      rw [qeval_sub, qeval_add] at h2
      rw [h2, qeval_mulβ p.pos p.domain.β p.domain.root]
    · intro h
      have h1 : v.1 + e'.digit - e.digit = mulβ p.rel x := by
        apply qeval_injective p
        rw [qeval_sub, qeval_add, h, qeval_mulβ p.pos p.domain.β p.domain.root]
      rw [h1, invβ_mulβ p.rel h0]
  rw [key]
  tauto

theorem sum_filterMap_indicator {α β : Type*} [DecidableEq β] (l : List α) (g : α → Option β) (b : β) :
    ((l.filterMap g).map fun t => if t = b then 1 else 0).sum =
      (l.map fun x => if g x = some b then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hg : g x with
    | none => simp [List.filterMap_cons, hg, ih]
    | some y =>
      by_cases hy : y = b
      · subst hy; simp [List.filterMap_cons, hg, ih, add_comm]
      · simp [List.filterMap_cons, hg, ih, hy]

/-- Number of edge pairs from `v` to `v'` in the concrete neighbor graph. -/
def Ncnt (p : ParrySourceParam) (v v' : NVert p.rel p.scan.N) : ℕ :=
  ((nTargets (edgesOf p) v).map fun t => if t = v' then 1 else 0).sum

theorem Ncnt_eq_pairs (p : ParrySourceParam) (v v' : NVert p.rel p.scan.N) :
    Ncnt p v v' = ((edgesOf p).map fun e => ((edgesOf p).map fun e' =>
      if edgeGuard v e e' = true ∧ edgeTarget v e e' = v' then 1 else 0).sum).sum := by
  unfold Ncnt nTargets
  rw [sum_flatMap_nat]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [sum_filterMap_indicator]
  congr 1
  apply List.map_congr_left
  intro e' _
  by_cases hg : edgeGuard v e e' = true
  · simp [hg]
  · simp [hg]


/-- The edge table as a map over the occurrence list. -/
theorem edgesOf_eq_map (p : ParrySourceParam) :
    edgesOf p = (pL p).map fun s => (⟨s.letter, s.parent, digitQc p s⟩ : NEdge p.rel p.scan.N) := by
  rw [edgesOf_eq]
  have h : (List.finRange (pL p).length).map (fun i => (pL p).get i) = pL p := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [← h]
  rw [List.map_map]
  rfl

/-- Real class of a concrete vertex, in the scale of the tile lengths `omega_dual`. -/
noncomputable def vclass (p : ParrySourceParam) (c : ℝ) (v : NVert p.rel p.scan.N) : ℝ × Fin p.scan.N × Fin p.scan.N :=
  (c * qeval p.domain.β v.1, v.2.1, v.2.2)

/-- **Dictionary.**  The number of edge pairs from `v` to `v'` in the concrete neighbor graph is the
abstract count of child-tile pairs of the parent class of `v'` having the class of `v`. -/
theorem Ncnt_eq_EE (p : ParrySourceParam) (c : ℝ) (hc : 0 < c)
    (hω : ∀ b, (p.perronData () ()).omega_dual b = c * qeval p.domain.β (wvec p b))
    (hd : ∀ e : PrefixSuffixStep (Fin p.scan.N),
      c * qeval p.domain.β (digitQc p e) = wsum (p.perronData () ()).omega_dual e.pre)
    (v v' : NVert p.rel p.scan.N) :
    Ncnt p v v' = EE (p.perronData () ()).omega_dual (dσ p) p.domain.β (vclass p c v) (vclass p c v') := by
  classical
  set W := (p.perronData () ()).omega_dual with hW
  let toE : PrefixSuffixStep (Fin p.scan.N) → NEdge p.rel p.scan.N := fun s => ⟨s.letter, s.parent, digitQc p s⟩
  have hcond : ∀ s s' : PrefixSuffixStep (Fin p.scan.N),
      (edgeGuard v (toE s) (toE s') = true ∧ edgeTarget v (toE s) (toE s') = v') ↔
        ((s.letter = v.2.1 ∧ s'.letter = v.2.2) ∧ (s.parent = v'.2.1 ∧ s'.parent = v'.2.2 ∧
          qeval p.domain.β v.1 + qeval p.domain.β (digitQc p s') - qeval p.domain.β (digitQc p s) =
            p.domain.β * qeval p.domain.β v'.1)) := by
    intro s s'
    rw [edgeTarget_eq_iff]
    simp only [edgeGuard, Bool.and_eq_true, decide_eq_true_eq, toE]
  rw [Ncnt_eq_pairs, edgesOf_eq_map]
  simp only [List.map_map, Function.comp_def]
  have ht : ∀ b : Fin p.scan.N, tilesFrom W 0 (dσ p b) =
      (wordSteps b [] (dσ p b)).map fun e => (wsum W e.pre, e.letter) := fun b => by
    have h := tilesFrom_wordSteps W b (dσ p b) []
    have h0 : wsum W ([] : List (Fin p.scan.N)) = 0 := by simp [wsum]
    rw [h0] at h
    exact h
  have hdig : ∀ s : PrefixSuffixStep (Fin p.scan.N), wsum W s.pre = c * qeval p.domain.β (digitQc p s) :=
    fun s => (hd s).symm
  -- restrict both sums to the edges of the parents of `v'`
  rw [sum_steps_parent p _ v'.2.1 (by
    intro s _ hs
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨s', _, rfl⟩ := List.mem_map.1 hn
    have := hcond s s'
    simp only [toE] at this
    rw [if_neg]
    intro h
    exact hs (((this.1 h).2).1))]
  unfold EE
  rw [ht, ht]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [sum_steps_parent p _ v'.2.2 (by
    intro s' _ hs'
    have := hcond s s'
    simp only [toE] at this
    rw [if_neg]
    intro h
    exact hs' (((this.1 h).2).2.1))]
  congr 1
  apply List.map_congr_left
  intro s' hs'
  have hps : s.parent = v'.2.1 := mem_wordSteps_parent _ _ _ hs
  have hps' : s'.parent = v'.2.2 := mem_wordSteps_parent _ _ _ hs'
  have key : (edgeGuard v (toE s) (toE s') = true ∧ edgeTarget v (toE s) (toE s') = v') ↔
      (p.domain.β * (c * qeval p.domain.β v'.1) + wsum W s.pre - wsum W s'.pre =
          c * qeval p.domain.β v.1 ∧ s.letter = v.2.1 ∧ s'.letter = v.2.2) := by
    rw [hcond s s', hdig s, hdig s']
    constructor
    · rintro ⟨⟨hl, hl'⟩, _, _, hreal⟩
      refine ⟨?_, hl, hl'⟩
      have := congrArg (fun r => c * r) hreal
      have h2 : c * (qeval p.domain.β v.1 + qeval p.domain.β (digitQc p s') - qeval p.domain.β (digitQc p s)) =
          c * (p.domain.β * qeval p.domain.β v'.1) := this
      nlinarith [h2]
    · rintro ⟨hreal, hl, hl'⟩
      refine ⟨⟨hl, hl'⟩, hps, hps', ?_⟩
      apply mul_left_cancel₀ hc.ne'
      linarith
  by_cases hL : (edgeGuard v { letter := s.letter, parent := s.parent, digit := digitQc p s }
        { letter := s'.letter, parent := s'.parent, digit := digitQc p s' } = true ∧
      edgeTarget v { letter := s.letter, parent := s.parent, digit := digitQc p s }
        { letter := s'.letter, parent := s'.parent, digit := digitQc p s' } = v')
  · rw [if_pos hL]
    symm
    exact if_pos (key.1 hL)
  · rw [if_neg hL]
    symm
    exact if_neg (fun h => hL (key.2 h))


/-- The scale facts, discharged. -/
theorem Ncnt_eq_EE' (p : ParrySourceParam) :
    ∃ c : ℝ, 0 < c ∧ ∀ v v' : NVert p.rel p.scan.N,
      Ncnt p v v' = EE (p.perronData () ()).omega_dual (dσ p) p.domain.β (vclass p c v) (vclass p c v') := by
  obtain ⟨c, hc, hv, hω⟩ := omega_scale p
  refine ⟨c, hc, fun v v' => Ncnt_eq_EE p c hc hω (fun e => ?_) v v'⟩
  have h := digit_value p e
  rw [hv] at h
  simpa [wsum] using h

theorem wsum_eq_sum_count {A : Type*} [Fintype A] [DecidableEq A] (W : A → ℝ) (w : List A) :
    wsum W w = ∑ a, (w.count a : ℝ) * W a := by
  induction w with
  | nil => simp [wsum]
  | cons x w ih =>
    have h : ∀ a, ((x :: w).count a : ℝ) = (w.count a : ℝ) + (if x = a then 1 else 0) := by
      intro a
      by_cases hxa : x = a
      · subst hxa; simp [List.count_cons]
      · simp [List.count_cons, hxa]
    simp only [h, add_mul, Finset.sum_add_distrib, ← ih]
    simp [wsum, add_comm]

/-- The Parry substitution expands the tile lengths `omega_dual` by `β`. -/
theorem source_expansion (p : ParrySourceParam) (a : Fin p.scan.N) :
    wsum (p.perronData () ()).omega_dual (dσ p a) = p.domain.β * (p.perronData () ()).omega_dual a := by
  rw [wsum_eq_sum_count]
  have h := (p.perronData () ()).eigen_omega_dual a
  have hl : (p.perronData () ()).lam = p.domain.β := rfl
  rw [hl] at h
  simp only [Foundations.WordSubstitution.incidenceMatrix_apply] at h
  rw [← h]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

#print axioms Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.source_expansion
#print axioms Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.Ncnt_eq_EE'

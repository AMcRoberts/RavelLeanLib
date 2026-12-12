import Foundations.Substitutions.GreedyScanner
import Foundations.Substitutions.ParryWeightTransport
import Foundations.Substitutions.GreedyBoundCertificateBridge

/-!
# Correctness of the greedy scanner

For a relation with the internal method law and a sign oracle that is correct
at `β`, the scanner returns exactly the classical Parry data
`(greedyDigits, greedyCut, greedyWrap)` of the real greedy orbit, provided its
digit ceiling covers the digits and its fuel covers the cut.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation ParryReturn

variable {rel : List ℤ}

/-- The oracle is correct for the test the scanner uses: nonnegativity of the real
value at `β`. -/
def SignOracle.Correct (O : SignOracle rel) (D : GreedyMethodDomain rel) : Prop :=
  ∀ v : Fin rel.length → ℤ, (0 ≤ O.sign v ↔ 0 ≤ greedyRealEval v D.β)

theorem count_range_succ_le (m : ℕ) : ∀ b : ℕ, m ≤ b →
    ((List.range b).filter fun k => decide (k + 1 ≤ m)).length = m := by
  intro b
  induction b with
  | zero => intro h; simp at h; simp [h]
  | succ b ih =>
      intro h
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hmb : m ≤ b
      · rw [ih hmb]
        have : ¬ (b + 1 ≤ m) ∨ m = b + 1 := by omega
        have hb : ¬ (b + 1 ≤ m) := by omega
        simp [hb] <;> omega
      · have hm : m = b + 1 := by omega
        subst hm
        have hall : (List.range b).filter (fun k => decide (k + 1 ≤ b + 1)) = List.range b := by
          apply List.filter_eq_self.mpr
          intro k hk
          have := List.mem_range.mp hk
          simp; omega
        rw [hall]; simp

/-- The scanner's digit is the floor `⌊β·x⌋₊` whenever the oracle is correct and the
ceiling covers it. -/
theorem scanDigit_eq (D : GreedyMethodDomain rel) (O : SignOracle rel) (hO : O.Correct D)
    (bound : ℕ) (hbound : D.β ≤ bound) (k : ℕ) :
    scanDigit D.pos O bound (greedyVec D k) = ⌊D.β * greedyState D k⌋₊ := by
  have hx : 0 ≤ D.β * greedyState D k :=
    mul_nonneg (by linarith [D.one_lt]) (greedyState_mem D k).1
  have hx1 : greedyState D k ≤ 1 := (greedyState_mem D k).2
  have hfl : ⌊D.β * greedyState D k⌋₊ ≤ bound + 1 := by
    have : D.β * greedyState D k ≤ D.β := by nlinarith [D.one_lt, (greedyState_mem D k).1]
    have h2 : ⌊D.β * greedyState D k⌋₊ ≤ ⌊D.β⌋₊ := Nat.floor_le_floor this
    have h3 : ⌊D.β⌋₊ ≤ bound := Nat.floor_le_of_le hbound |>.trans le_rfl
    omega
  unfold scanDigit
  have hfilter : ∀ j, (0 ≤ O.sign (greedyStep rel D.pos ((j + 1 : ℕ) : ℤ) (greedyVec D k))) ↔
      (j + 1 ≤ ⌊D.β * greedyState D k⌋₊) := by
    intro j
    rw [hO, greedyRealEval_step rel D.pos D.β _ _ D.root]
    have hv : greedyRealEval (greedyVec D k) D.β = greedyState D k := rfl
    rw [hv]
    push_cast
    constructor
    · intro h
      exact (Nat.le_floor_iff hx).mpr (by push_cast; linarith)
    · intro h
      have := (Nat.le_floor_iff hx).mp h
      push_cast at this
      linarith
  have : ((List.range (bound + 1)).filter fun j =>
      0 ≤ O.sign (greedyStep rel D.pos ((j + 1 : ℕ) : ℤ) (greedyVec D k))) =
      ((List.range (bound + 1)).filter fun j => decide (j + 1 ≤ ⌊D.β * greedyState D k⌋₊)) := by
    apply List.filter_congr
    intro j _
    simp only [decide_eq_decide]
    exact hfilter j
  rw [this]
  exact count_range_succ_le _ _ hfl

/-- The scan loop, started at step `j ≤ cut` with the true earlier states and digits,
returns the classical data as soon as its fuel covers the remaining steps. -/
theorem scanGo_correct (D : GreedyMethodDomain rel)
    (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial)
    (O : SignOracle rel) (hO : O.Correct D) (bound : ℕ) (hbound : D.β ≤ bound) :
    ∀ d j : ℕ, j + d = greedyCut D → ∀ f : ℕ, d + 1 ≤ f →
      scanGo D.pos O bound f ((List.range j).map (greedyVec D))
        ((List.range j).map fun k => ⌊D.β * greedyState D k⌋₊) (greedyVec D j) =
        some ⟨greedyDigits D, greedyCut D, greedyWrap D⟩ := by
  obtain ⟨hfin, hper, hnz, hdist⟩ := greedyVec_cut D hirr
  have hnodup : ∀ j, j ≤ greedyCut D → ((List.range j).map (greedyVec D)).Nodup := by
    intro j hj
    apply List.Nodup.map_on
    · intro a ha b hb hab
      exact hdist a b (by have := List.mem_range.mp ha; omega)
        (by have := List.mem_range.mp hb; omega) hab
    · exact List.nodup_range
  intro d
  induction d with
  | zero =>
      intro j hj f hf
      have hjc : j = greedyCut D := by omega
      subst hjc
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rcases hw : greedyWrap D with _ | m
      · have hz := hfin hw
        simp only [scanGo, hz, if_true, List.length_map, List.length_range]
        rfl
      · obtain ⟨hm, hv⟩ := hper m hw
        have hvm : greedyVec D m ≠ 0 := hnz m hm
        have hmem : greedyVec D (greedyCut D) ∈ (List.range (greedyCut D)).map (greedyVec D) := by
          rw [hv]; exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
        have hidx : ((List.range (greedyCut D)).map (greedyVec D)).idxOf (greedyVec D (greedyCut D))
            = m := by
          rw [hv]
          have := (hnodup (greedyCut D) le_rfl).idxOf_getElem m (by simpa using hm)
          simpa using this
        have hnz' : ¬ greedyVec D (greedyCut D) = 0 := by rw [hv]; exact hvm
        simp only [scanGo, hnz', if_false, List.length_map, List.length_range]
        rw [if_pos (by rw [hidx]; exact hm)]
        simp [hidx]
        rfl
  | succ d ih =>
      intro j hj f hf
      have hjlt : j < greedyCut D := by omega
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hvz : ¬ greedyVec D j = 0 := hnz j hjlt
      have hnotmem : ¬ greedyVec D j ∈ (List.range j).map (greedyVec D) := by
        intro hmem
        obtain ⟨i, hi, hij⟩ := List.mem_map.mp hmem
        have := hdist i j (by have := List.mem_range.mp hi; omega) hjlt hij
        have := List.mem_range.mp hi
        omega
      have hidx : ((List.range j).map (greedyVec D)).idxOf (greedyVec D j) =
          ((List.range j).map (greedyVec D)).length :=
        List.idxOf_eq_length hnotmem
      have hdig := scanDigit_eq D O hO bound hbound j
      have hnext : greedyStep rel D.pos ((scanDigit D.pos O bound (greedyVec D j) : ℕ) : ℤ)
          (greedyVec D j) = greedyVec D (j + 1) := by
        rw [hdig]
        funext i
        rw [greedyVec_succ]
        have hx : 0 ≤ D.β * greedyState D j :=
          mul_nonneg (by linarith [D.one_lt]) (greedyState_mem D j).1
        have : (((⌊D.β * greedyState D j⌋₊ : ℕ) : ℤ)) = ⌊D.β * greedyState D j⌋ :=
          Int.natCast_floor_eq_floor hx
        rw [this]
      simp only [scanGo, hvz, if_false]
      rw [if_neg (by rw [hidx]; exact lt_irrefl _)]
      rw [hnext]
      have hlist : (List.range j).map (greedyVec D) ++ [greedyVec D j] =
          (List.range (j + 1)).map (greedyVec D) := by
        rw [List.range_succ, List.map_append]; rfl
      have hlist2 : ((List.range j).map fun k => ⌊D.β * greedyState D k⌋₊) ++
          [scanDigit D.pos O bound (greedyVec D j)] =
          (List.range (j + 1)).map fun k => ⌊D.β * greedyState D k⌋₊ := by
        rw [List.range_succ, List.map_append, hdig]; rfl
      rw [hlist, hlist2]
      exact ih (j + 1) (by omega) f' (by omega)

/-- The cut is at most the number of lattice points of the certified cube: the
states before the cut are pairwise distinct and lie in it. -/
theorem greedyCut_le_cube {rel : List ℤ} (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel) :
    greedyCut D ≤ (2 * C.radius + 1) ^ rel.length := by
  obtain ⟨_, hper, hnz, hdist⟩ := greedyVec_cut D hlaw.1
  have hb := C.bounds_greedy_orbit_of_law hc hlaw D
  have hmaps : ∀ k ∈ Finset.range (greedyCut D),
      greedyVec D k ∈ Fintype.piFinset (fun _ : Fin rel.length =>
        Finset.Icc (-(C.radius : ℤ)) (C.radius : ℤ)) := by
    intro k _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have := abs_le.mp (hb k i)
    exact this
  have hinj : Set.InjOn (greedyVec D) (Finset.range (greedyCut D) : Set ℕ) := by
    intro a ha b hb' hab
    exact hdist a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb') hab
  have := Finset.card_le_card_of_injOn (greedyVec D) hmaps hinj
  have h2 : ((C.radius : ℤ) + 1 + C.radius).toNat = 2 * C.radius + 1 := by omega
  simpa [Fintype.card_piFinset, h2] using this

/-- **The scanner computes the classical Parry data.** For a certified relation under
the internal method law, a correct sign oracle, a digit ceiling covering `β` and
fuel covering the certified cube, the scan returns exactly the digits, the cut and the
wrap of the real greedy orbit. -/
theorem scan_eq_classical {rel : List ℤ} (C : GreedyBoundCertificate rel)
    (hc : C.check = true) (hlaw : GreedyMethod.InternalLaw rel) (D : GreedyMethodDomain rel)
    (O : SignOracle rel) (hO : O.Correct D) (bound : ℕ) (hbound : D.β ≤ bound)
    (fuel : ℕ) (hfuel : (2 * C.radius + 1) ^ rel.length + 1 ≤ fuel) :
    scan D.pos O bound fuel = some ⟨greedyDigits D, greedyCut D, greedyWrap D⟩ := by
  have hcut := greedyCut_le_cube C hc hlaw D
  have h := scanGo_correct D hlaw.1 O hO bound hbound (greedyCut D) 0 (by omega) fuel
    (by omega)
  exact h

end Foundations.Substitutions

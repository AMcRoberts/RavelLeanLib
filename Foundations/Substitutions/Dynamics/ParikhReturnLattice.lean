import Foundations.Substitutions.Dynamics.BoundaryConnectivity
import Foundations.Substitutions.Dynamics.RealPatches

/-!
# The Parikh return lattice of an invertible Pisot substitution is all of `ℤⁿ`

A *return word* is the stretch of a legal word between two occurrences of the same letter.
`returnSum_zero`: for an invertible Pisot substitution, a letter weight `φ : Fin n → G` into
ANY additive group whose sum over every return word is `0` is itself `0`.
`parikhReturn_closure_eq_top`: the Parikh vectors of return words generate `ℤⁿ` (index one,
not only full rank).

Consequence for traps: the Parikh-coset invariant `κ = Δ − π(b) + π(a)` mod `P_R` (diary
2026-10-18), which is nonzero on every state of every virtual-only (unrealised) trap class in
the data, is identically `0` for invertible Pisot `σ`. The torsion / flat obstruction has no
room: there is no nonzero quotient of `ℤⁿ` in which the return words are silent.

Proof: prefix sums of `φ` along one deep supertile `U` that contains every legal two-letter
word are a function of the letter (return sums vanish), and they make `(h, h + φ)` an
edge-consistent boundary pair; `legal_boundary_eq` (valid in any type) forces `φ = 0`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Prefix sum of a letter weight along a word. -/
def psum {G : Type*} [AddCommGroup G] (φ : Fin n → G) (w : List (Fin n)) (i : ℕ) : G :=
  ((w.take i).map φ).sum

theorem psum_succ {G : Type*} [AddCommGroup G] (φ : Fin n → G) (w : List (Fin n)) (i : ℕ)
    (hi : i < w.length) : psum φ w (i + 1) = psum φ w i + φ w[i] := by
  simp only [psum, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]

/-- Every letter weight that sums to zero over every return word vanishes. -/
theorem returnSum_zero (hσ : σ.InvertiblePisot) {G : Type*} [AddCommGroup G] (φ : Fin n → G)
    (hret : ∀ k c i j (hi : i < (σ.iter k c).length) (hj : j < (σ.iter k c).length),
      (σ.iter k c)[i] = (σ.iter k c)[j] → psum φ (σ.iter k c) i = psum φ (σ.iter k c) j) :
    ∀ a, φ a = 0 := by
  classical
  obtain ⟨hdet, β, hP⟩ := hσ
  obtain ⟨p, hp⟩ := σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive ⟨hdet, β, hP⟩)
  have hne : ∀ a, σ.img a ≠ [] := by
    intro b hb
    apply hdet
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a => ?_
    simp [mat, hb]
  -- one depth at which every legal pair and every letter occurs in every supertile
  have hdeep : ∀ q : Fin n × Fin n, ∃ K, σ.Legal2 q.1 q.2 → ∀ m, K ≤ m → ∀ c,
      [q.1, q.2] <:+: σ.iter m c := by
    intro q
    by_cases hq : σ.Legal2 q.1 q.2
    · obtain ⟨k, c, hk⟩ := hq
      obtain ⟨K, hK⟩ := σ.legal_infix_deep hne hp (w := [q.1, q.2]) ⟨k, c, hk⟩
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Kq hKq using hdeep
  let K := Finset.univ.sup Kq + p
  have hKle : ∀ q, Kq q ≤ K := fun q =>
    (Finset.le_sup (f := Kq) (Finset.mem_univ q)).trans (Nat.le_add_right _ _)
  intro a₀
  let c : Fin n := a₀
  set U := σ.iter K c with hU
  have hmem : ∀ a, a ∈ U := fun a => σ.mem_iter_ge hne hp (by omega) a c
  -- potential: prefix sum at the first occurrence of each letter
  let fi : Fin n → ℕ := fun a => U.idxOf a
  have hfi : ∀ a, fi a < U.length := fun a => List.idxOf_lt_length_of_mem (hmem a)
  have hfiget : ∀ a, U[fi a]'(hfi a) = a := fun a => List.getElem_idxOf (hfi a)
  let h : Fin n → G := fun a => psum φ U (fi a)
  have hlet : ∀ i (hi : i < U.length), psum φ U i = h U[i] := by
    intro i hi
    exact hret K c i (fi U[i]) hi (hfi _) (hfiget _).symm
  -- edge consistency on legal pairs
  have hedge : ∀ a b, σ.Legal2 a b → h a + φ a = h b := by
    intro a b hab
    obtain ⟨s, t, hst⟩ := hKq (a, b) hab K (hKle _) c
    have hl : (s ++ [a, b] ++ t).length = U.length := by rw [hst]
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have ga : U[s.length]'(by omega) = a := by
      simp only [hU, ← hst]; simp
    have gb : U[s.length + 1]'(by omega) = b := by
      simp only [hU, ← hst]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    have e1 := hlet s.length (by omega)
    have e2 := hlet (s.length + 1) (by omega)
    rw [psum_succ φ U s.length (by omega), e1, ga] at e2
    rw [gb] at e2
    exact e2
  have := σ.legal_boundary_eq ⟨hdet, β, hP⟩ h (fun a => h a + φ a) hedge
  have ha := this a₀
  -- h a = h a + φ a
  have : h a₀ + φ a₀ = h a₀ + 0 := by rw [add_zero]; exact ha.symm
  exact add_left_cancel this

/-- Parikh vector of a word. -/
def parikh (w : List (Fin n)) : Fin n → ℤ := fun a => (w.count a : ℤ)

/-- **The Parikh return lattice is `ℤⁿ`.** -/
theorem parikhReturn_closure_eq_top (hσ : σ.InvertiblePisot) :
    AddSubgroup.closure {v | ∃ k c i j, ∃ (hi : i < (σ.iter k c).length)
      (hj : j < (σ.iter k c).length), i ≤ j ∧ (σ.iter k c)[i] = (σ.iter k c)[j] ∧
        v = parikh (((σ.iter k c).take j).drop i)} = ⊤ := by
  classical
  set H := AddSubgroup.closure {v | ∃ k c i j, ∃ (hi : i < (σ.iter k c).length)
      (hj : j < (σ.iter k c).length), i ≤ j ∧ (σ.iter k c)[i] = (σ.iter k c)[j] ∧
        v = parikh (((σ.iter k c).take j).drop i)} with hH
  let φ : Fin n → (Fin n → ℤ) ⧸ H := fun a => QuotientAddGroup.mk (Pi.single a 1)
  have hpar : ∀ w : List (Fin n), ((w.map φ).sum) = QuotientAddGroup.mk (parikh w) := by
    intro w
    induction w with
    | nil => simp; rfl
    | cons x w ih =>
      rw [List.map_cons, List.sum_cons, ih, ← QuotientAddGroup.mk_add]
      congr 1
      funext a
      simp only [parikh, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
      split_ifs <;> simp_all <;> omega
  have hzero := σ.returnSum_zero hσ φ (by
    intro k c i j hi hj hij
    rcases le_total i j with hle | hle
    · have hmemH : parikh (((σ.iter k c).take j).drop i) ∈ H :=
        AddSubgroup.subset_closure ⟨k, c, i, j, hi, hj, hle, hij, rfl⟩
      have split : (σ.iter k c).take j = (σ.iter k c).take i ++ ((σ.iter k c).take j).drop i := by
        conv_lhs => rw [← List.take_append_drop i (List.take j (σ.iter k c))]
        rw [List.take_take, min_eq_left hle]
      simp only [psum]
      rw [split, List.map_append, List.sum_append, hpar (((σ.iter k c).take j).drop i),
        (QuotientAddGroup.eq_zero_iff _).2 hmemH, add_zero]
    · have hmemH : parikh (((σ.iter k c).take i).drop j) ∈ H :=
        AddSubgroup.subset_closure ⟨k, c, j, i, hj, hi, hle, hij.symm, rfl⟩
      have split : (σ.iter k c).take i = (σ.iter k c).take j ++ ((σ.iter k c).take i).drop j := by
        conv_lhs => rw [← List.take_append_drop j (List.take i (σ.iter k c))]
        rw [List.take_take, min_eq_left hle]
      simp only [psum]
      rw [split, List.map_append, List.sum_append, hpar (((σ.iter k c).take i).drop j),
        (QuotientAddGroup.eq_zero_iff _).2 hmemH, add_zero])
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℤ)) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _ ?_ _
  exact (QuotientAddGroup.eq_zero_iff _).1 (hzero a)

end Subst

end PisotSpec

import Foundations.Substitutions.Dynamics.TrapReadable

/-!
# A complete closed overlap set exposes every source occurrence

Primitivity and expansion force the descendants of any positive overlap to
cover a whole copy of every source tile. Every occurrence in every image must
therefore be used by an indexed child edge of the closed set.

This is a source reconstruction condition on abstract core templates. A
template omitting an occurrence cannot become a complete trap by silently
leaving that position free. No irreducibility, unit, or coincidence assumption
is used in this coverage theorem.
-/

namespace PisotSpec.Subst

variable {n : ℕ} (σ : Subst n)

theorem closed_overlap_uses_every_plus_occurrence
    {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 1 < β)
    (primitive : ∃ p, ∀ a b, a ∈ σ.iter p b)
    (T : Set (Overlap n))
    (closed : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (root : Overlap n) (hroot : root ∈ T) (hrootOverlap : IsOverlap ℓ root)
    (a : Fin n) (j : ℕ) (hj : j < (σ.img a).length) :
    ∃ o ∈ T, o.1 = a ∧ ∃ k, ∃ hk : k < (σ.img o.2.1).length,
      IsOverlap ℓ ((σ.img a)[j], (σ.img o.2.1)[k],
        β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img a) j) := by
  classical
  have hb : 0 < β := lt_trans zero_lt_one hβ
  obtain ⟨p, hp⟩ := primitive
  let W := 2 * β ^ p * ∑ b, ℓ b
  obtain ⟨m, hm, P, hP, hvP, hPX, hPY⟩ :=
    σ.exists_deep_window hℓ hβ root hrootOverlap W p
  let X := σ.iter m root.1
  let Y := σ.iter m root.2.1
  let v := β ^ m * root.2.2
  obtain ⟨i, hi, hia, hPi, hiW⟩ :=
    σ.iter_letterComplete hℓ hb hp hm root.1 P hP hPX.le a
  change X[i] = a at hia
  change P ≤ pos ℓ X i at hPi
  change pos ℓ X (i + 1) ≤ P + W at hiW
  change v < P at hvP
  change P + W < v + len ℓ Y at hPY
  have hXi := pos_succ ℓ X i hi
  rw [hia] at hXi
  -- Pull the midpoint of occurrence j back into the full parent a-tile.
  let c := (pos ℓ (σ.img a) j + pos ℓ (σ.img a) (j + 1)) / 2
  let r := c / β
  have hBr : β * r = c := by dsimp [r]; field_simp
  have hjs := pos_succ ℓ (σ.img a) j hj
  have hjp := hℓ.1 ((σ.img a)[j])
  have hj0 := pos_nonneg ℓ hℓ.1 (σ.img a) j
  have hjend := pos_le_len ℓ hℓ.1 (σ.img a) (j + 1)
  rw [σ.len_img hℓ] at hjend
  have hcLeft : pos ℓ (σ.img a) j < c := by dsimp [c]; linarith
  have hcRight : c < pos ℓ (σ.img a) (j + 1) := by dsimp [c]; linarith
  have hr0 : 0 < r := by nlinarith
  have hrA : r < ℓ a := by nlinarith
  have hY0 : pos ℓ Y 0 ≤ pos ℓ X i + r - v := by rw [pos_zero]; linarith
  have hYL : pos ℓ X i + r - v < pos ℓ Y Y.length := by
    rw [pos_length]
    linarith
  obtain ⟨k, _, hk, hkl, hkr⟩ := exists_tile_of_mem ℓ hℓ.1 Y hY0 hYL
  have hYk := pos_succ ℓ Y k hk
  let u := v + pos ℓ Y k - pos ℓ X i
  have hru0 : 0 ≤ r - u := by dsimp [u]; linarith
  have hruY : r - u < ℓ Y[k] := by dsimp [u]; linarith
  have hov : IsOverlap ℓ (X[i], Y[k], u) := by
    change u < ℓ X[i] ∧ -ℓ Y[k] < u
    rw [hia]
    constructor <;> linarith
  have hmem : (a, Y[k], u) ∈ T := by
    have hd := (σ.descendant hℓ hb T closed (fun _ => 0) 1
      (by intros; simp) root hroot m i k hi hk hov).1
    change (X[i], Y[k], u) ∈ T at hd
    simpa only [hia] using hd
  -- Locate a minus subtile at the same interior point; all indexed children count.
  have hz0 : pos ℓ (σ.img Y[k]) 0 ≤ β * (r - u) := by
    rw [pos_zero]
    exact mul_nonneg hb.le hru0
  have hzL : β * (r - u) < pos ℓ (σ.img Y[k]) (σ.img Y[k]).length := by
    rw [pos_length, σ.len_img hℓ]
    exact mul_lt_mul_of_pos_left hruY hb
  obtain ⟨q, _, hq, hql, hqr⟩ := exists_tile_of_mem ℓ hℓ.1 (σ.img Y[k]) hz0 hzL
  have hqs := pos_succ ℓ (σ.img Y[k]) q hq
  refine ⟨(a, Y[k], u), hmem, rfl, q, hq, ?_⟩
  change β * u + pos ℓ (σ.img Y[k]) q - pos ℓ (σ.img a) j < ℓ (σ.img a)[j] ∧
    -ℓ (σ.img Y[k])[q] < β * u + pos ℓ (σ.img Y[k]) q - pos ℓ (σ.img a) j
  constructor <;> nlinarith

/-- A complete indexed occurrence trace reconstructs the whole source, including
image lengths. Thus full-core templates must be counted by their reconstructed
sources; crossing them against unrelated matrices adds structural zeroes. -/
theorem source_unique_from_occurrence_trace (τ : Subst n)
    (trace : Fin n → ℕ → Fin n → Prop)
    (readσ : ∀ a j b, trace a j b → (σ.img a)[j]? = some b)
    (readτ : ∀ a j b, trace a j b → (τ.img a)[j]? = some b)
    (coverσ : ∀ a j, j < (σ.img a).length → ∃ b, trace a j b)
    (coverτ : ∀ a j, j < (τ.img a).length → ∃ b, trace a j b) : σ = τ := by
  suffices σ.img = τ.img by cases σ; cases τ; cases this; rfl
  funext a
  apply List.ext_getElem?
  intro j
  cases hs : (σ.img a)[j]? with
  | none =>
    cases ht : (τ.img a)[j]? with
    | none => rfl
    | some b =>
      have hj : j < (τ.img a).length := by
        by_contra h
        have hn := List.getElem?_eq_none_iff.mpr (show (τ.img a).length ≤ j by omega)
        rw [hn] at ht
        contradiction
      obtain ⟨c, hc⟩ := coverτ a j hj
      have h := readσ a j c hc
      rw [hs] at h
      contradiction
  | some b =>
    have hj : j < (σ.img a).length := by
      by_contra h
      have hn := List.getElem?_eq_none_iff.mpr (show (σ.img a).length ≤ j by omega)
      rw [hn] at hs
      contradiction
    obtain ⟨c, hc⟩ := coverσ a j hj
    have h := readσ a j c hc
    rw [hs] at h
    have hbc : b = c := Option.some.inj h
    subst c
    exact (readτ a j b hc).symm

/-- A full, sound occurrence trace is exactly the graph of the source words.
This removes dependence on which closed core supplied the trace. -/
theorem complete_trace_iff_source_occurrence
    (trace : Fin n → ℕ → Fin n → Prop)
    (read : ∀ a j b, trace a j b → (σ.img a)[j]? = some b)
    (cover : ∀ a j, j < (σ.img a).length → ∃ b, trace a j b)
    (a : Fin n) (j : ℕ) (b : Fin n) :
    trace a j b ↔ (σ.img a)[j]? = some b := by
  constructor
  · exact read a j b
  · intro hb
    have hj : j < (σ.img a).length := by
      by_contra h
      have hn := List.getElem?_eq_none_iff.mpr (show (σ.img a).length ≤ j by omega)
      rw [hn] at hb
      contradiction
    obtain ⟨c, hc⟩ := cover a j hj
    have equal : some c = some b := (read a j c hc).symm.trans hb
    exact Option.some.inj equal ▸ hc

/-- Complete cores with the same source have the same occurrence trace. They
must contribute once to a source count even when their vertices/edges differ. -/
theorem complete_traces_equal
    (first second : Fin n → ℕ → Fin n → Prop)
    (readFirst : ∀ a j b, first a j b → (σ.img a)[j]? = some b)
    (readSecond : ∀ a j b, second a j b → (σ.img a)[j]? = some b)
    (coverFirst : ∀ a j, j < (σ.img a).length → ∃ b, first a j b)
    (coverSecond : ∀ a j, j < (σ.img a).length → ∃ b, second a j b) : first = second := by
  funext a j b
  apply propext
  exact (σ.complete_trace_iff_source_occurrence first readFirst coverFirst a j b).trans
    (σ.complete_trace_iff_source_occurrence second readSecond coverSecond a j b).symm

end PisotSpec.Subst

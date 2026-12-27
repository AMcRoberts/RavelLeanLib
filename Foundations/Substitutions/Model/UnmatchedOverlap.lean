import Foundations.Substitutions.SpectralBridge.PisotMismatch

/-! A primitive substitution with an irrational inflation factor has an unmatched overlap (no
irreducibility, no determinant; for an invertible Pisot substitution on at least two letters the
factor is irrational by `SplitMahler.pisot_pow_irrational`).

If every realized overlap were a coincidence, each return would be a period of every long
iterate. Comparing the periods given by a return word and by its image, and pairing the letter
counts with the positive left eigenvector `ℓ`, makes the inflation factor the rational ratio of
the two return lengths. -/

namespace Foundations.Substitutions.Model.UnmatchedOverlap

open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section Words

variable {A : Type*} [DecidableEq A]

/-- Occurrences of `b` in the window of length `L` starting at `m`. -/
def window (X : List A) (b : A) (m L : ℕ) : ℕ := ∑ i ∈ Finset.range L, if X[m+i]? = some b then 1 else 0

theorem window_add (X : List A) (b : A) (m L L' : ℕ) : window X b m (L+L') = window X b m L + window X b (m+L) L' := by
  simp only [window,Finset.sum_range_add,add_assoc]

theorem window_word (R : List A) (b : A) : window R b 0 R.length = R.count b := by
  induction R with
  | nil => simp [window]
  | cons a R ih =>
    rw [List.length_cons,add_comm,window_add,List.count_cons,add_comm,← ih]
    congr 1
    · simp only [window,add_comm 1,zero_add,List.getElem?_cons_succ]
    · by_cases h : a = b <;> simp only [window,Finset.sum_range_one,add_zero,List.getElem?_cons_zero,Option.some.injEq,h,beq_iff_eq]

theorem window_infix (P R Q : List A) (b : A) : window (P ++ (R ++ Q)) b P.length R.length = R.count b := by
  rw [← window_word]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (Finset.mem_range.mp hi),zero_add]

variable {X : List A} {p : ℕ} (per : ∀ i, i + p < X.length → X[i+p]? = X[i]?)
include per

theorem window_slide (b : A) (m : ℕ) (h : m + p ≤ X.length) : window X b m p = window X b 0 p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (by omega)]
    have e₁ := window_add X b m 1 p
    have e₂ := window_add X b m p 1
    rw [add_comm 1 p] at e₁
    have s : window X b (m+p) 1 = window X b m 1 := by
      simp only [window,Finset.sum_range_one,add_zero,per m (by omega)]
    omega

theorem window_mul (b : A) (q : ℕ) (h : q*p ≤ X.length) : window X b 0 (q*p) = q*window X b 0 p := by
  induction q with
  | zero => simp [window]
  | succ q ih =>
    have e : (q+1)*p = q*p+p := by ring
    rw [e] at h ⊢
    rw [window_add,ih (by omega),zero_add,window_slide per b _ h]
    ring

end Words

/-- A return with only coincidences is a period. -/
theorem period (lengths : σ.LengthVec β ℓ) (all : ∀ o, σ.RealOverlap β ℓ o → coincident o) {N : ℕ} {a c : Fin n}
    {P R Q : List (Fin n)} (e : σ.iter N a = P ++ ((c::R) ++ (c::Q))) :
    ∀ i, i + (c::R).length < (σ.iter N a).length → (σ.iter N a)[i+(c::R).length]? = (σ.iter N a)[i]? := by
  obtain ⟨X,hX⟩ : ∃ X, X = σ.iter N a := ⟨_,rfl⟩
  rw [← hX] at e ⊢
  obtain ⟨p,hp⟩ : ∃ p, p = (c::R).length := ⟨_,rfl⟩
  rw [← hp]
  have len : X.length = P.length + (p + (Q.length+1)) := by rw [e]; simp [hp]; omega
  have h₁ : P.length + p < X.length := by omega
  have h₂ : P.length < X.length := by omega
  have g₁ : X[P.length+p] = c := by
    have : X[P.length+p]? = some c := by
      rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega)]
      simp [hp]
    exact (List.getElem?_eq_some_iff.mp this).2
  have g₂ : X[P.length] = c := by
    have : X[P.length]? = some c := by
      rw [e,List.getElem?_append_right (by omega)]
      simp
    exact (List.getElem?_eq_some_iff.mp this).2
  obtain ⟨s,hs⟩ : ∃ s, s = pos ℓ X (P.length+p) - pos ℓ X P.length := ⟨_,rfl⟩
  have tile (i : ℕ) (h : i + p < X.length) (ov : IsOverlap ℓ (X[i],X[i+p],pos ℓ X (i+p) - s - pos ℓ X i)) :
      X[i] = X[i+p] ∧ pos ℓ X (i+p) - s - pos ℓ X i = 0 := by
    refine all (X[i],X[i+p],pos ℓ X (i+p) - s - pos ℓ X i) ?_
    subst hX
    exact ⟨N,a,i,i+p,P.length+p,P.length,by omega,h,h₁,h₂,by rw [g₁,g₂],rfl,rfl,by rw [hs],ov⟩
  have forward (d : ℕ) : P.length + d + p < X.length →
      pos ℓ X (P.length+d+p) = pos ℓ X (P.length+d) + s := by
    induction d with
    | zero => intro _; simp only [add_zero]; linarith
    | succ d ih =>
      intro h
      have q := ih (by omega)
      have t := (tile (P.length+d) (by omega) (by
        rw [IsOverlap,q]
        constructor
        · simpa using lengths.1 _
        · simpa using lengths.1 _)).1
      have a₁ := PisotSpec.pos_succ ℓ X (P.length+d) (by omega)
      have a₂ := PisotSpec.pos_succ ℓ X (P.length+d+p) (by omega)
      rw [show P.length+(d+1)+p = P.length+d+p+1 by ring,show P.length+(d+1) = P.length+d+1 by ring,a₁,a₂,q,t]
      ring
  have backward (d : ℕ) : d ≤ P.length → pos ℓ X (P.length-d+p) = pos ℓ X (P.length-d) + s := by
    induction d with
    | zero => intro _; simp only [Nat.sub_zero]; linarith
    | succ d ih =>
      intro h
      have q := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, i = P.length-(d+1) := ⟨_,rfl⟩
      rw [show P.length-d = i+1 by omega,show i+1+p = i+p+1 by ring] at q
      rw [← hi]
      have a₁ := PisotSpec.pos_succ ℓ X i (by omega)
      have a₂ := PisotSpec.pos_succ ℓ X (i+p) (by omega)
      have t := (tile i (by omega) (by
        have l₁ := lengths.1 X[i]
        have l₂ := lengths.1 X[i+p]
        constructor
        · dsimp only; linarith
        · dsimp only; linarith)).2
      linarith
  have start (i : ℕ) (h : i + p < X.length) : pos ℓ X (i+p) = pos ℓ X i + s := by
    rcases le_total i P.length with le | le
    · have := backward (P.length-i) (by omega)
      rwa [show P.length-(P.length-i) = i by omega] at this
    · have := forward (i-P.length) (by omega)
      rwa [show P.length+(i-P.length) = i by omega] at this
  intro i h
  have t := (tile i h (by
    rw [IsOverlap,start i h]
    constructor
    · simpa using lengths.1 _
    · simpa using lengths.1 _)).1
  rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega : i < X.length),t]

end Foundations.Substitutions.Model.UnmatchedOverlap

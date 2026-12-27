import Foundations.Substitutions.Dynamics.LevelBalance

/-! Simultaneous balance at separated source depths.

Both arms are read in one source word `W` at the index difference fixed by the
original anchor. Let `C` be any set of matched indices returning within `L`.
A count of depth `k` ancestors with blocks much longer than `L` jumps by at
most one between points of `C`, and a near maximum at an ancestor start lasts
longer than `L`, on each arm separately. So the count vanishes on `C`. -/

namespace PisotSpec.RareJointZero

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance

variable {n : ℕ}

/-- Crossing zero on a retained set with bounded returns and unit jumps. -/
theorem passes_zero_on (C : ℕ → Prop) (G : ℕ → ℤ) (L : ℕ) (a b : ℕ)
    (back : ∀ s₀, a ≤ s₀ → s₀+L ≤ b → ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ C s)
    (jump : ∀ s s', a ≤ s → s < s' → s' ≤ s+L+1 → s' ≤ b → |G s' - G s| ≤ 1)
    (x y : ℕ) (ax : a ≤ x) (ay : a ≤ y) (xb : x ≤ b) (yb : y ≤ b) (hx : C x) (hy : C y)
    (low : G x ≤ 0) (high : 0 ≤ G y) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ C s ∧ G s = 0 := by
  classical
  have key (G : ℕ → ℤ)
      (jump : ∀ s s', a ≤ s → s < s' → s' ≤ s+L+1 → s' ≤ b → |G s' - G s| ≤ 1)
      (x y : ℕ) (ax : a ≤ x) (yb : y ≤ b) (hx : C x) (hy : C y) (xy : x ≤ y)
      (low : G x ≤ 0) (high : 0 ≤ G y) : ∃ s, a ≤ s ∧ s ≤ b ∧ C s ∧ G s = 0 := by
    let Pr : ℕ → Prop := fun s => x ≤ s ∧ C s ∧ G s ≤ 0
    let z := Nat.findGreatest Pr y
    have hz : Pr z := Nat.findGreatest_spec (m := x) xy ⟨le_rfl,hx,low⟩
    have zy : z ≤ y := Nat.findGreatest_le y
    have above (s : ℕ) (zs : z < s) (sy : s ≤ y) (cs : C s) : 0 < G s := by
      by_contra! h
      exact Nat.findGreatest_is_greatest zs sy ⟨hz.1.trans zs.le,cs,h⟩
    rcases eq_or_lt_of_le zy with e | lt
    · exact ⟨y,ax.trans xy,yb,hy,le_antisymm (by have := hz.2.2; rwa [e] at this) high⟩
    · obtain ⟨z',l,u,cz,zb⟩ : ∃ z', z < z' ∧ z' ≤ z+L+1 ∧ C z' ∧ z' ≤ y := by
        by_cases room : z+1+L ≤ y
        · obtain ⟨s,h₁,h₂,h₃⟩ := back (z+1) (by have := hz.1; omega) (by omega)
          exact ⟨s,by omega,by omega,h₃,by omega⟩
        · exact ⟨y,lt,by omega,hy,le_rfl⟩
      have up := above z' l zb cz
      have j := abs_le.mp (jump z z' (ax.trans hz.1) l u (zb.trans yb))
      exact ⟨z,ax.trans hz.1,zy.trans yb,hz.2.1,by have := hz.2.2; omega⟩
  rcases le_total x y with h | h
  · exact key G jump x y ax yb hx hy h low high
  · obtain ⟨s,h₁,h₂,h₃,h₄⟩ := key (fun s => -G s) (fun s s' h₁ h₂ h₃ h₄ => by
      have := jump s s' h₁ h₂ h₃ h₄
      rw [abs_le] at this ⊢; constructor <;> omega) y x ay xb hy hx h (by simpa using high)
      (by simpa using low)
    exact ⟨s,h₁,h₂,h₃,by simpa using h₄⟩

/-- Index of the depth `t` ancestor of a cut. -/
def par (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun q => st sigma t V q ≤ i) V.length

theorem st_whole (sigma : Subst n) (t : ℕ) (V : List (Fin n)) :
    st sigma t V V.length = (V.flatMap (sigma.iter t)).length := by
  rw [st, List.take_length]

theorem par_spec (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i : ℕ)
    (h : i < (V.flatMap (sigma.iter t)).length) :
    par sigma t V i < V.length ∧ st sigma t V (par sigma t V i) ≤ i ∧
      i < st sigma t V (par sigma t V i + 1) := by
  have spec : st sigma t V (par sigma t V i) ≤ i :=
    Nat.findGreatest_spec (P := fun q => st sigma t V q ≤ i) (m := 0) (Nat.zero_le _)
      (by simp [st])
  have lt : par sigma t V i < V.length := by
    by_contra! ge
    have e : par sigma t V i = V.length := le_antisymm (Nat.findGreatest_le _) ge
    rw [e, st_whole] at spec
    omega
  refine ⟨lt,spec,?_⟩
  by_contra! ge
  exact Nat.findGreatest_is_greatest (P := fun q => st sigma t V q ≤ i) (Nat.lt_succ_self _) lt ge

theorem par_unique (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i q : ℕ)
    (h : i < (V.flatMap (sigma.iter t)).length) (lo : st sigma t V q ≤ i)
    (hi : i < st sigma t V (q+1)) : par sigma t V i = q := by
  obtain ⟨_,a,b⟩ := par_spec sigma t V i h
  rcases lt_trichotomy (par sigma t V i) q with c | c | c
  · have := st_mono sigma t V (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one] at this; omega
  · exact c
  · have := st_mono sigma t V (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one] at this; omega

/-- A move shorter than every block changes the ancestor by at most one. -/
theorem par_move (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (D i Δ : ℕ)
    (long : ∀ a, D ≤ (sigma.iter t a).length) (hΔ : Δ ≤ D)
    (h : i+Δ < (V.flatMap (sigma.iter t)).length) :
    par sigma t V (i+Δ) = par sigma t V i ∨
      (par sigma t V (i+Δ) = par sigma t V i + 1) := by
  obtain ⟨lt,a,b⟩ := par_spec sigma t V i (by omega)
  by_cases c : i+Δ < st sigma t V (par sigma t V i + 1)
  · exact Or.inl (par_unique sigma t V _ _ h (by omega) c)
  · right
    have lt' : par sigma t V i + 1 < V.length := by
      by_contra! ge
      have e : par sigma t V i + 1 = V.length := by omega
      rw [e, st_whole] at c
      omega
    refine par_unique sigma t V _ _ h (by omega) ?_
    rw [st_step sigma t V _ lt']
    have := long V[par sigma t V i + 1]
    omega

theorem cut_st (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (q : ℕ) :
    cut (V.flatMap (sigma.iter t)) (st sigma t V q) = (sigma.mat^t) *ᵥ cut V q := by
  have split : V.flatMap (sigma.iter t) =
      (V.take q).flatMap (sigma.iter t) ++ (V.drop q).flatMap (sigma.iter t) := by
    rw [← List.flatMap_append, List.take_append_drop]
  unfold cut st
  rw [split, List.take_left, ab_flatMap_iter]

/-- Two matched index ranges in one deep word, with the anchor `M^m N`. -/
def Valid (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (m i₀ j₀ Λ : ℕ) : Prop :=
  (j₀ : ℤ) = i₀ - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^m) *ᵥ N) x ∧
    i₀+Λ < (sigma.iter (d+m) root).length ∧ j₀+Λ < (sigma.iter (d+m) root).length

/-- A condition on matched cuts that returns within a fixed number of steps. -/
def Recurrent (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ)
    (C : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ L M, ∀ m, M ≤ m → ∀ i₀ j₀ Λ, Valid sigma d root N m i₀ j₀ Λ → ∀ s₀, s₀+L ≤ Λ →
    ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ C m (i₀+s) (j₀+s)

/-- Difference of the two arms' counts of depth `k` ancestors in `q`, with the
anchor refined to the ancestor depth. -/
def ancestorCount (sigma : Subst n) (d : ℕ) (root : Fin n) (N q : Fin n → ℤ) (k m i j : ℕ) : ℤ :=
  let V := sigma.iter (d+m-k) root
  ∑ x, q x * cut V (par sigma k V j) x + ∑ x, q x * ((sigma.mat^(m-k)) *ᵥ N) x -
    ∑ x, q x * cut V (par sigma k V i) x

/-! ### Exact relation between fine and ancestor differences -/

/-- A cut is its inflated ancestor cut plus the literal prefix digit. -/
theorem cut_parent (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (i : ℕ)
    (h : i < (V.flatMap (sigma.iter k)).length) :
    ∃ hp : par sigma k V i < V.length,
      cut (V.flatMap (sigma.iter k)) i = (sigma.mat^k) *ᵥ cut V (par sigma k V i) +
        cut (sigma.iter k V[par sigma k V i]) (i - st sigma k V (par sigma k V i)) := by
  obtain ⟨hp,lo,hi⟩ := par_spec sigma k V i h
  refine ⟨hp,?_⟩
  rw [st_step sigma k V _ hp] at hi
  have t := takeAt sigma k V _ hp (i - st sigma k V (par sigma k V i)) (by omega)
  rw [Nat.add_sub_cancel' lo] at t
  unfold cut
  rw [t, ab_append, ab_flatMap_iter]

/-- `E_fine = M^k P + (digit of the second arm - digit of the first arm)`. The
anchor enters through its refinement `u`. -/
theorem fine_parent (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ) (i j : ℕ)
    (hi : i < (V.flatMap (sigma.iter k)).length) (hj : j < (V.flatMap (sigma.iter k)).length) :
    ∃ (pi : par sigma k V i < V.length) (pj : par sigma k V j < V.length),
      cut (V.flatMap (sigma.iter k)) j + (sigma.mat^k) *ᵥ u - cut (V.flatMap (sigma.iter k)) i =
        (sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i)) +
        (cut (sigma.iter k V[par sigma k V j]) (j - st sigma k V (par sigma k V j)) -
          cut (sigma.iter k V[par sigma k V i]) (i - st sigma k V (par sigma k V i))) := by
  obtain ⟨pi,ei⟩ := cut_parent sigma k V i hi
  obtain ⟨pj,ej⟩ := cut_parent sigma k V j hj
  refine ⟨pi,pj,?_⟩
  rw [ei, ej, Matrix.mulVec_sub, Matrix.mulVec_add]
  abel

/-- On matched cuts the total of `M^k P` is the difference of the two phases;
`P` itself need not have total zero. -/
theorem phase_total (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ) (i j : ℕ)
    (hi : i < (V.flatMap (sigma.iter k)).length) (hj : j < (V.flatMap (sigma.iter k)).length)
    (level : (j : ℤ) = i - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ u) x) :
    ∑ x, (1 : Fin n → ℤ) x *
        ((sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i))) x =
      ((i:ℤ) - st sigma k V (par sigma k V i)) - ((j:ℤ) - st sigma k V (par sigma k V j)) := by
  have start (p : ℕ) (hp : p ≤ V.length) :
      ∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ cut V p) a = st sigma k V p := by
    rw [← cut_st]
    apply total_cut
    rw [← st_whole]
    exact st_mono sigma k V hp
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, row_sub, row_add,
    start _ (par_spec sigma k V j hj).1.le, start _ (par_spec sigma k V i hi).1.le]
  omega

/-- The honest scalar test. If the two arms have equal phase inside their
depth `k` ancestors and the phase gap applies, the ancestor cuts are one
common cut of the same placed pair, at most one block to the left. -/
theorem equal_phase_is_common_cut (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ)
    (i j : ℕ) (hi : i < (V.flatMap (sigma.iter k)).length)
    (hj : j < (V.flatMap (sigma.iter k)).length)
    (level : (j : ℤ) = i - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ u) x)
    (gap : cut V (par sigma k V j) + u - cut V (par sigma k V i) ≠ 0 →
      ∑ x, (1 : Fin n → ℤ) x *
        ((sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i))) x ≠ 0)
    (phase : i - st sigma k V (par sigma k V i) = j - st sigma k V (par sigma k V j)) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i-i' = j-j' ∧
      (∃ a, i-i' < (sigma.iter k a).length) ∧
      cut (V.flatMap (sigma.iter k)) j' + (sigma.mat^k) *ᵥ u = cut (V.flatMap (sigma.iter k)) i' := by
  obtain ⟨pi,loi,hii⟩ := par_spec sigma k V i hi
  obtain ⟨pj,loj,_⟩ := par_spec sigma k V j hj
  have zero : cut V (par sigma k V j) + u - cut V (par sigma k V i) = 0 := by
    by_contra ne
    apply gap ne
    rw [phase_total sigma k V u i j hi hj level]
    omega
  refine ⟨st sigma k V (par sigma k V i),st sigma k V (par sigma k V j),loi,loj,phase,
    ⟨V[par sigma k V i],?_⟩,?_⟩
  · rw [st_step sigma k V _ pi] at hii
    omega
  · rw [cut_st, cut_st, ← Matrix.mulVec_add, sub_eq_zero.mp zero]

end PisotSpec.RareJointZero

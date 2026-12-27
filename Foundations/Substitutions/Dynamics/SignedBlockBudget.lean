import Foundations.Substitutions.Dynamics.DigitOccupancy

/-! Signed budgets of source blocks, and a one-interval count.

`interval_budget` compares an actual count in one sheet with the number of
integer vectors available in one interval. Packing is the special case with
separated marks. Budgets are summed over ancestors with their signs; the marks
certified at depth `s` are carried unchanged. A tie is broken by enlarging
the spacing, because only finitely many candidate vectors exist. -/

namespace PisotSpec.SignedBlockBudget

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- A vector a mark may take after the exact inflated anchor is added. -/
def Near (sigma : Subst n) (H : (Fin n → ℤ) →+ F) (k : ℕ) (δ : ℝ)
    (Mk : (Fin n → ℤ) → Prop) (E : Fin n → ℤ) : Prop :=
  ∃ c, Mk c ∧ Cong sigma k (E-c) ∧ ‖H (E-c)‖ ≤ δ

open Classical in
noncomputable def cuts (ell : Fin n → ℝ) (Mk : (Fin n → ℤ) → Prop) (W : List (Fin n))
    (a b : ℝ) : Finset ℕ :=
  (Finset.range W.length).filter fun i => a ≤ pos ell W i ∧ pos ell W i ≤ b ∧ Mk (cut W i)

/-! ### Certified digits and their ancestors -/

/-- Starting index of block `q`. -/
def st (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (q : ℕ) : ℕ :=
  ((V.take q).flatMap (sigma.iter t)).length

/-- Digits of depth `t` blocks that are marked at every occurrence. -/
def Reliable (sigma : Subst n) (Mk : (Fin n → ℤ) → Prop) (t : ℕ) (Dg : Fin n → Finset ℕ) : Prop :=
  ∀ m root q (hq : q < (sigma.iter m root).length), ∀ j ∈ Dg (sigma.iter m root)[q],
    j < (sigma.iter t (sigma.iter m root)[q]).length ∧
      Mk (cut (sigma.iter (m+t) root) (st sigma t (sigma.iter m root) q + j))

theorem st_step (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (q : ℕ) (hq : q < V.length) :
    st sigma t V (q+1) = st sigma t V q + (sigma.iter t V[q]).length := by
  simp only [st]
  rw [List.take_succ_eq_append_getElem hq, List.flatMap_append, List.length_append,
    List.flatMap_singleton]

theorem st_mono (sigma : Subst n) (t : ℕ) (V : List (Fin n)) {x y : ℕ} (h : x ≤ y) :
    st sigma t V x ≤ st sigma t V y := by
  obtain ⟨u,hu⟩ := List.take_prefix_take_left (l := V) h
  simp only [st, ← hu, List.flatMap_append, List.length_append]
  omega

theorem st_inj (sigma : Subst n) (t : ℕ) (V : List (Fin n)) {q q' j j' : ℕ}
    (hq : q < V.length) (hq' : q' < V.length) (hj : j < (sigma.iter t V[q]).length)
    (hj' : j' < (sigma.iter t V[q']).length)
    (eq : st sigma t V q + j = st sigma t V q' + j') : q = q' ∧ j = j' := by
  have same : q = q' := by
    rcases lt_trichotomy q q' with h | h | h
    · have := st_mono sigma t V (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, st_step sigma t V q hq] at this; omega
    · exact h
    · have := st_mono sigma t V (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, st_step sigma t V q' hq'] at this; omega
  subst same
  exact ⟨rfl,by omega⟩

theorem takeAt (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (q : ℕ) (hq : q < V.length) (j : ℕ)
    (hj : j ≤ (sigma.iter t V[q]).length) :
    (V.flatMap (sigma.iter t)).take (st sigma t V q + j) =
      (V.take q).flatMap (sigma.iter t) ++ (sigma.iter t V[q]).take j := by
  have piece : V.flatMap (sigma.iter t) = (V.take q).flatMap (sigma.iter t) ++
      (sigma.iter t V[q] ++ (V.drop (q+1)).flatMap (sigma.iter t)) := by
    conv_lhs => rw [show V = V.take q ++ V[q] :: V.drop (q+1) by
      rw [← List.drop_eq_getElem_cons hq, List.take_append_drop]]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [piece, st, List.take_length_add_append, List.take_append_of_le_length hj]

/-- The depth `s` safe digits are reliable for any finite or infinite union
of region/residue branches. -/
theorem safe_reliable (sigma : Subst n) (H : (Fin n → ℤ) →+ F) {ι : Type*} (U : ι → Set F)
    (ρ : ι → Fin n → ℤ) (k s : ℕ) (hks : k ≤ s) (R : ℝ)
    (parent : ∀ m r i, ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ R)
    (Dg : Fin n → Finset ℕ)
    (safe : ∀ a, ∀ j ∈ Dg a, ∃ i, j ∈ safeDigits sigma H (U i) k s R (ρ i) a) :
    Reliable sigma (fun c => ∃ i, Marked sigma H (U i) k (ρ i) c) s Dg := by
  classical
  intro m root q hq j hj
  obtain ⟨i,hi⟩ := safe _ j hj
  obtain ⟨hjL,inU,res⟩ := Finset.mem_filter.mp hi
  have hjL : j < (sigma.iter s (sigma.iter m root)[q]).length := Finset.mem_range.mp hjL
  refine ⟨hjL,i,?_⟩
  have count : cut (sigma.iter (m+s) root) (st sigma s (sigma.iter m root) q + j) =
      (sigma.mat^s) *ᵥ cut (sigma.iter m root) q +
        cut (sigma.iter s (sigma.iter m root)[q]) j := by
    rw [sigma.iter_add]
    change ab (List.take _ _) = _
    rw [takeAt sigma s _ q hq j hjL.le, ab_append, ab_flatMap_iter]
    rfl
  rw [count]
  refine ⟨?_,?_⟩
  · rw [map_add]; exact inU _ (parent m root q)
  · rw [add_sub_assoc]; exact (Cong.of_deeper hks _).add res

/-- Sum of a letter budget over a depth `r` descendant word. -/
def blockSum (sigma : Subst n) (b : Fin n → ℝ) (r : ℕ) (c : Fin n) : ℝ :=
  ((sigma.iter r c).map b).sum

theorem sum_getD (b : Fin n → ℝ) (l : List (Fin n)) (c : Fin n) :
    (l.map b).sum = ∑ q ∈ Finset.range l.length, b (l.getD q c) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]
    simp

/-- Certified depth `s` marks, carried unchanged into depth `r+s` ancestors.
Their count is the exact block sum. -/
theorem group_reliable (sigma : Subst n) (Mk : (Fin n → ℤ) → Prop) (s r : ℕ)
    (Dg : Fin n → Finset ℕ) (rel : Reliable sigma Mk s Dg) (reach : ∀ a, ∀ j ∈ Dg a,
      j < (sigma.iter s a).length) :
    ∃ Dg' : Fin n → Finset ℕ, Reliable sigma Mk (r+s) Dg' ∧
      (∀ c, ∀ j ∈ Dg' c, j < (sigma.iter (r+s) c).length) ∧
      ∀ c, ((Dg' c).card : ℝ) = blockSum sigma (fun a => ((Dg a).card : ℝ)) r c := by
  classical
  let idx (c : Fin n) : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (sigma.iter r c).length).sigma fun q => Dg ((sigma.iter r c).getD q c)
  let Dg' (c : Fin n) : Finset ℕ := (idx c).image fun x => st sigma s (sigma.iter r c) x.1 + x.2
  have open' {c : Fin n} {q j : ℕ} (h : (⟨q,j⟩ : (_ : ℕ) × ℕ) ∈ idx c) :
      ∃ hq : q < (sigma.iter r c).length, j ∈ Dg (sigma.iter r c)[q] := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp h
    have hq : q < (sigma.iter r c).length := Finset.mem_range.mp h₁
    refine ⟨hq,?_⟩
    rwa [List.getD_eq_getElem _ _ hq] at h₂
  have whole (c : Fin n) : st sigma s (sigma.iter r c) (sigma.iter r c).length =
      (sigma.iter (r+s) c).length := by rw [st, List.take_length, sigma.iter_add]
  have inside (c : Fin n) : ∀ j ∈ Dg' c, j < (sigma.iter (r+s) c).length := by
    intro x hx
    obtain ⟨⟨q,j⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq,hj⟩ := open' h
    have lt := reach _ j hj
    have := st_mono sigma s (sigma.iter r c) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_eq_add_one, st_step sigma s _ q hq, whole] at this
    dsimp only
    omega
  refine ⟨Dg',?_,inside,fun c => ?_⟩
  · intro m root Q hQ x hx
    refine ⟨inside _ x hx,?_⟩
    obtain ⟨⟨q,j⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq,hj⟩ := open' h
    let V := sigma.iter m root
    let V' := sigma.iter (m+r) root
    have VV : V' = V.flatMap (sigma.iter r) := sigma.iter_add m r root
    let q' := st sigma r V Q + q
    have hq' : q' < V'.length := by
      have := st_mono sigma r V (Nat.succ_le_of_lt hQ)
      rw [Nat.succ_eq_add_one, st_step sigma r V Q hQ] at this
      have e : st sigma r V V.length = V'.length := by rw [st, List.take_length, VV]
      rw [e] at this
      have hq2 : q < (sigma.iter r V[Q]).length := hq
      omega
    have tk : V'.take q' = (V.take Q).flatMap (sigma.iter r) ++ (sigma.iter r V[Q]).take q := by
      rw [VV]; exact takeAt sigma r V Q hQ q hq.le
    have letter : V'[q'] = (sigma.iter r V[Q])[q] := by
      have tk' : V'.take (q'+1) = (V.take Q).flatMap (sigma.iter r) ++
          (sigma.iter r V[Q]).take (q+1) := by
        rw [VV]; exact takeAt sigma r V Q hQ (q+1) hq
      have hq2 : q < (sigma.iter r V[Q]).length := hq
      rw [List.take_succ_eq_append_getElem hq', List.take_succ_eq_append_getElem hq2, tk,
        ← List.append_assoc] at tk'
      exact (List.cons.inj (List.append_cancel_left tk')).1
    have base := (rel (m+r) root q' hq' j (by rw [letter]; exact hj)).2
    have index : st sigma s V' q' + j = st sigma (r+s) V Q + (st sigma s (sigma.iter r V[Q]) q + j) := by
      rw [st, tk, List.flatMap_append, List.length_append, List.flatMap_assoc]
      have e : (fun a => (sigma.iter r a).flatMap (sigma.iter s)) = sigma.iter (r+s) := by
        funext a; rw [sigma.iter_add]
      rw [e]
      simp only [st]
      omega
    rw [← index, ← add_assoc]
    exact base
  · have card : (Dg' c).card = (idx c).card := Finset.card_image_of_injOn (by
      rintro ⟨q,j⟩ h ⟨q',j'⟩ h' e
      obtain ⟨hq,hj⟩ := open' h
      obtain ⟨hq',hj'⟩ := open' h'
      obtain ⟨rfl,rfl⟩ := st_inj sigma s _ hq hq' (reach _ _ hj) (reach _ _ hj') e
      rfl)
    rw [card, Finset.card_sigma, Nat.cast_sum, blockSum]
    rw [sum_getD _ _ c]

theorem blockSum_comp (sigma : Subst n) (b : Fin n → ℝ) (r p : ℕ) (c : Fin n) :
    blockSum sigma b (p+r) c = blockSum sigma (blockSum sigma b r) p c := by
  simp only [blockSum, sigma.iter_add]
  generalize sigma.iter p c = l
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp [blockSum]

/-- Exact ancestor formula: budgets add and lengths scale by the left vector. -/
theorem blockSum_budget (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (d : Fin n → ℝ) (S θ : ℝ) (r : ℕ) (c : Fin n) :
    blockSum sigma (fun a => S * d a - θ * ell a) r c =
      S * blockSum sigma d r c - θ * (beta^r * ell c) := by
  rw [← sigma.len_iter lengths r c]
  simp only [blockSum, len]
  generalize sigma.iter r c = l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Strict tie break: nonnegative letter budgets, not all zero. -/
theorem tie_break (sigma : Subst n) (b : Fin n → ℝ) (nonneg : ∀ a, 0 ≤ b a) (a₀ : Fin n)
    (pos : 0 < b a₀) (p : ℕ) (prim : ∀ a c, a ∈ sigma.iter p c) (c : Fin n) :
    0 < blockSum sigma b p c := by
  refine pos.trans_le ?_
  apply List.single_le_sum
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact nonneg a
  · exact List.mem_map.mpr ⟨a₀,prim _ _,rfl⟩

/-- All letter budgets cannot vanish at once on two or more letters. -/
theorem not_all_tied {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a)
    (faithful : ∀ D : Fin n → ℤ, observedLength ell D = 0 → D = 0)
    {x y : Fin n} (ne : x ≠ y) (d : Fin n → ℕ) (S θ : ℝ) (hθ : 0 < θ)
    (tied : ∀ a, S * (d a : ℝ) - θ * ell a = 0) : False := by
  classical
  let E : Fin n → ℤ := Pi.single x (d y : ℤ) - Pi.single y (d x : ℤ)
  have zero : observedLength ell E = 0 := by
    have v (a : Fin n) (t : ℤ) : observedLength ell (Pi.single a t) = ell a * t := by
      unfold observedLength
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h; simp [h]
      · simp
    rw [length_sub, v, v]
    have hx := tied x
    have hy := tied y
    have : θ * (ell x * (d y : ℤ) - ell y * (d x : ℤ)) = 0 := by
      push_cast
      linear_combination (-(d y : ℝ)) * hx + (d x : ℝ) * hy
    exact (mul_eq_zero.mp this).resolve_left hθ.ne'
  have h := congrFun (faithful E zero) x
  simp only [E, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, sub_zero,
    Pi.zero_apply, Nat.cast_eq_zero] at h
  have hy := tied y
  rw [h] at hy
  have := mul_pos hθ (positive y)
  simp at hy
  rcases hy with h | h <;> linarith [positive y]

/-- Perron averaging with negative letters allowed: a positive weighted
average makes every sufficiently deep ancestor budget positive. -/
theorem mixing (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (w : Fin n → ℝ) (wpos : ∀ a, 0 < w a)
    (right : ∀ a, ∑ c, (sigma.mat a c : ℝ) * w c = beta * w a)
    (p : ℕ) (prim : ∀ a c, a ∈ sigma.iter p c)
    (b : Fin n → ℝ) (avg : 0 < ∑ a, w a * b a) :
    ∃ r, ∀ c, 0 < blockSum sigma b r c := by
  classical
  have hb := zero_lt_one.trans expands
  have one (f : Fin n → ℝ) : ∑ c, w c * blockSum sigma f 1 c = beta * ∑ a, w a * f a := by
    have e (c : Fin n) : blockSum sigma f 1 c = ∑ a, (sigma.mat a c : ℝ) * f a := by
      have i1 : sigma.iter 1 c = sigma.img c := by simp [Subst.iter]
      simp only [blockSum, i1, Subst.mat]
      rw [Finset.sum_list_map_count]
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [nsmul_eq_mul]
        try (left; congr)
      · intro a _ h
        rw [List.count_eq_zero_of_not_mem (by simpa using h), zero_nsmul]
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      _ = (∑ c, (sigma.mat a c : ℝ) * w c) * f a := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [right]; ring
  have keep (r : ℕ) : ∑ c, w c * blockSum sigma b r c = beta^r * ∑ a, w a * b a := by
    induction r with
    | zero => simp [blockSum, Subst.iter]
    | succ r ih =>
      rw [show r+1 = 1+r by omega]
      simp only [blockSum_comp sigma b r 1]
      rw [one, ih, pow_add, pow_one]; ring
  have someLetter : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at avg
  let tot := ∑ a, w a * ell a
  have tot0 : 0 < tot := Finset.sum_pos (fun a _ => mul_pos (wpos a) (lengths.1 a))
    Finset.univ_nonempty
  let A := (∑ a, w a * b a)/tot
  have A0 : 0 < A := div_pos avg tot0
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ ell Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ ell Finset.univ_nonempty
  let ε := min (ell lo/(beta^p*ell hi)) (1/2)
  have ε0 : 0 < ε := lt_min (div_pos (lengths.1 _) (mul_pos (pow_pos hb _) (lengths.1 _))) (by norm_num)
  have ε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have step (r : ℕ) (lam : ℝ) (le : lam ≤ A)
      (h : ∀ c, lam*(beta^r*ell c) ≤ blockSum sigma b r c) :
      ∀ c, (lam+ε*(A-lam))*(beta^(p+r)*ell c) ≤ blockSum sigma b (p+r) c := by
    obtain ⟨a₁,ha₁⟩ : ∃ a, A*(beta^r*ell a) ≤ blockSum sigma b r a := by
      by_contra! all
      have lt : ∑ c, w c * blockSum sigma b r c < ∑ c, w c*(A*(beta^r*ell c)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ =>
          mul_lt_mul_of_pos_left (all c) (wpos c)
      rw [keep] at lt
      have e : ∑ c, w c*(A*(beta^r*ell c)) = beta^r*(A*tot) := by
        simp only [tot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [e, div_mul_cancel₀ _ tot0.ne'] at lt
      exact lt_irrefl _ lt
    intro c
    let g : Fin n → ℝ := fun a => blockSum sigma b r a - lam*(beta^r*ell a)
    have big : (A-lam)*(beta^r*ell a₁) ≤ blockSum sigma g p c := by
      have m : g a₁ ≤ blockSum sigma g p c := by
        apply List.single_le_sum
        · intro x hx
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
          exact sub_nonneg.mpr (h a)
        · exact List.mem_map.mpr ⟨a₁,prim _ _,rfl⟩
      refine le_trans ?_ m
      simp only [g]; linarith
    have split : blockSum sigma g p c = blockSum sigma b (p+r) c - lam*(beta^(p+r)*ell c) := by
      rw [blockSum_comp]
      have := blockSum_budget sigma lengths (blockSum sigma b r) 1 (lam*beta^r) p c
      simp only [one_mul] at this
      have e : g = fun a => blockSum sigma b r a - lam*beta^r*ell a := by
        funext a; simp only [g]; ring
      rw [e, this, pow_add]; ring
    have size : ε*(beta^(p+r)*ell c) ≤ beta^r*ell a₁ := by
      have e₁ : ε ≤ ell lo/(beta^p*ell hi) := min_le_left _ _
      have e₂ := (le_div_iff₀ (mul_pos (pow_pos hb p) (lengths.1 hi))).mp e₁
      have e₃ : ε*(beta^p*ell c) ≤ ε*(beta^p*ell hi) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhi c (Finset.mem_univ _))
          (pow_nonneg hb.le _)) ε0.le
      have e₄ : ε*(beta^p*ell c) ≤ ell a₁ := e₃.trans (e₂.trans (hlo a₁ (Finset.mem_univ _)))
      calc
        _ = beta^r*(ε*(beta^p*ell c)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e₄ (pow_nonneg hb.le _)
    have := mul_le_mul_of_nonneg_left size (sub_nonneg.mpr le)
    linarith
  -- start from some floor and iterate
  obtain ⟨lam₀,le₀,h₀⟩ : ∃ lam ≤ A, ∀ c, lam*(beta^0*ell c) ≤ blockSum sigma b 0 c := by
    obtain ⟨c₀,_,hc₀⟩ := Finset.exists_min_image Finset.univ (fun c => b c/ell c) Finset.univ_nonempty
    refine ⟨min A (b c₀/ell c₀),min_le_left _ _,fun c => ?_⟩
    have e : blockSum sigma b 0 c = b c := by simp [blockSum, Subst.iter]
    rw [e, pow_zero, one_mul]
    exact (le_div_iff₀ (lengths.1 c)).mp ((min_le_right _ _).trans (hc₀ c (Finset.mem_univ _)))
  have run (t : ℕ) : ∃ r lam, lam ≤ A ∧ A-lam = (1-ε)^t*(A-lam₀) ∧
      ∀ c, lam*(beta^r*ell c) ≤ blockSum sigma b r c := by
    induction t with
    | zero => exact ⟨0,lam₀,le₀,by simp,h₀⟩
    | succ t ih =>
      obtain ⟨r,lam,le,gap,h⟩ := ih
      refine ⟨p+r,lam+ε*(A-lam),?_,?_,step r lam le h⟩
      · linear_combination mul_nonneg (sub_nonneg.mpr ε1.le) (sub_nonneg.mpr le)
      · rw [pow_succ', mul_assoc, ← gap]; ring
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < A/(A-lam₀+1) by
    have := sub_nonneg.mpr le₀; positivity) (show 1-ε < 1 by linarith)
  obtain ⟨r,lam,_,gap,h⟩ := run t
  have pos : 0 < lam := by
    have g0 := sub_nonneg.mpr le₀
    have : (1-ε)^t*(A-lam₀) < A := by
      calc
        _ ≤ A/(A-lam₀+1)*(A-lam₀) := mul_le_mul_of_nonneg_right ht.le g0
        _ < A := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linear_combination A0
    linarith
  exact ⟨r,fun c => (mul_pos pos (mul_pos (pow_pos hb _) (lengths.1 c))).trans_le (h c)⟩

/-- Marks in one interval from reliable digits; two block lengths are lost. -/
theorem reliable_lower (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Mk : (Fin n → ℤ) → Prop)
    (t : ℕ) (Dg : Fin n → Finset ℕ) (rel : Reliable sigma Mk t Dg)
    (κ C : ℝ) (hκ : 0 ≤ κ) (hC : ∀ a, beta^t * ell a ≤ C)
    (digits : ∀ a, κ * (beta^t * ell a) ≤ ((Dg a).card : ℝ))
    (m : ℕ) (root : Fin n) (a b : ℝ) (ha : 0 ≤ a)
    (hab : b ≤ len ell (sigma.iter (m+t) root)) :
    κ*(b-a-2*C) ≤ ((cuts ell Mk (sigma.iter (m+t) root) a b).card : ℝ) := by
  classical
  let V := sigma.iter m root
  let W := sigma.iter (m+t) root
  have whole : W = V.flatMap (sigma.iter t) := sigma.iter_add m t root
  have posAt (q : ℕ) (hq : q < V.length) (j : ℕ) (hj : j ≤ (sigma.iter t V[q]).length) :
      pos ell W (st sigma t V q + j) = pos ell W (st sigma t V q) + pos ell (sigma.iter t V[q]) j := by
    have e := takeAt sigma t V q hq 0 (Nat.zero_le _)
    simp only [add_zero, List.take_zero, List.append_nil] at e
    unfold pos
    rw [whole, takeAt sigma t V q hq j hj, e, List.map_append, List.sum_append]
  have posStep (q : ℕ) (hq : q < V.length) :
      pos ell W (st sigma t V (q+1)) = pos ell W (st sigma t V q) + beta^t * ell V[q] := by
    have e := sigma.len_iter lengths t V[q]
    unfold len at e
    rw [st_step sigma t V q hq, posAt q hq _ le_rfl, pos_length, e]
  let good := (Finset.range V.length).filter fun q =>
    a ≤ pos ell W (st sigma t V q) ∧ pos ell W (st sigma t V (q+1)) ≤ b
  have open' {q j : ℕ} (h : (⟨q,j⟩ : (_ : ℕ) × ℕ) ∈ good.sigma fun q => Dg (V.getD q root)) :
      ∃ hq : q < V.length, a ≤ pos ell W (st sigma t V q) ∧
        pos ell W (st sigma t V (q+1)) ≤ b ∧ j ∈ Dg V[q] := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp h
    obtain ⟨hq,lo,hi⟩ := Finset.mem_filter.mp h₁
    have hq : q < V.length := Finset.mem_range.mp hq
    refine ⟨hq,lo,hi,?_⟩
    rwa [List.getD_eq_getElem _ _ hq] at h₂
  have card : ∑ q ∈ good, (Dg (V.getD q root)).card ≤ (cuts ell Mk W a b).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun x : (_ : ℕ) × ℕ => st sigma t V x.1 + x.2)
    · rintro ⟨q,j⟩ hx
      obtain ⟨hq,lo,hi,hj⟩ := open' hx
      obtain ⟨hjL,mk⟩ := rel m root q hq j hj
      have hjL : j < (sigma.iter t V[q]).length := hjL
      have pj := pos_nonneg ell lengths.1 (sigma.iter t V[q]) j
      have below := pos_mono ell lengths.1 W
        (show st sigma t V q + j ≤ st sigma t V (q+1) by rw [st_step sigma t V q hq]; omega)
      apply Finset.mem_coe.mpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,below.trans hi,mk⟩
      · have up := st_mono sigma t V (Nat.succ_le_of_lt hq)
        rw [Nat.succ_eq_add_one, st_step sigma t V q hq] at up
        have e : st sigma t V V.length = W.length := by rw [st, List.take_length, whole]
        rw [e] at up
        dsimp only
        omega
      · dsimp only; rw [posAt q hq j hjL.le]; linarith
    · rintro ⟨q,j⟩ hx ⟨q',j'⟩ hy eq
      obtain ⟨hq,_,_,hj⟩ := open' hx
      obtain ⟨hq',_,_,hj'⟩ := open' hy
      obtain ⟨rfl,rfl⟩ := st_inj sigma t V hq hq' (rel m root q hq j hj).1
        (rel m root q' hq' j' hj').1 eq
      rfl
  let clip (x : ℝ) : ℝ := max (a+C) (min x (b-C))
  have blocks : clip (len ell W) - clip 0 ≤ ∑ q ∈ good, beta^t * ell (V.getD q root) := by
    have tele : clip (len ell W) - clip 0 = ∑ q ∈ Finset.range V.length,
        (clip (pos ell W (st sigma t V (q+1))) - clip (pos ell W (st sigma t V q))) := by
      rw [Finset.sum_range_sub (fun q => clip (pos ell W (st sigma t V q)))]
      have e : st sigma t V V.length = W.length := by rw [st, List.take_length, whole]
      have z : st sigma t V 0 = 0 := by simp [st]
      rw [e, z, pos_length, pos_zero]
      rfl
    rw [tele, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    have hq := Finset.mem_range.mp hq
    have ps := posStep q hq
    have cap := hC V[q]
    have lp : 0 < beta^t*ell V[q] := mul_pos (pow_pos hb _) (lengths.1 _)
    rw [List.getD_eq_getElem _ _ hq]
    split_ifs with g
    · simp only [clip]
      rcases max_cases (a+C) (min (pos ell W (st sigma t V (q+1))) (b-C)) with h | h <;>
      rcases max_cases (a+C) (min (pos ell W (st sigma t V q)) (b-C)) with h' | h' <;>
      rcases min_cases (pos ell W (st sigma t V (q+1))) (b-C) with u | u <;>
      rcases min_cases (pos ell W (st sigma t V q)) (b-C) with u' | u' <;>
        linarith [h.1,h.2,h'.1,h'.2,u.1,u.2,u'.1,u'.2]
    · rw [not_and_or, not_le, not_le] at g
      simp only [clip]
      rcases g with g | g
      · have x : min (pos ell W (st sigma t V (q+1))) (b-C) ≤ a+C :=
          (min_le_left _ _).trans (by linarith)
        have u : min (pos ell W (st sigma t V q)) (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
        rw [max_eq_left x, max_eq_left u, sub_self]
      · rw [min_eq_right (by linarith : b-C ≤ pos ell W (st sigma t V (q+1))),
          min_eq_right (by linarith : b-C ≤ pos ell W (st sigma t V q)), sub_self]
  have edge : b-a-2*C ≤ clip (len ell W) - clip 0 := by
    have C0 : 0 ≤ C := (mul_nonneg (pow_nonneg hb.le t) (lengths.1 root).le).trans (hC root)
    simp only [clip]
    have top : b-C ≤ min (len ell W) (b-C) :=
      le_min (by change _ ≤ len ell (sigma.iter (m+t) root); linarith) le_rfl
    have bottom : min 0 (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
    rw [max_eq_left bottom]
    linarith [le_max_right (a+C) (min (len ell W) (b-C))]
  calc
    κ*(b-a-2*C) ≤ κ*∑ q ∈ good, beta^t * ell (V.getD q root) :=
      mul_le_mul_of_nonneg_left (edge.trans blocks) hκ
    _ = ∑ q ∈ good, κ*(beta^t * ell (V.getD q root)) := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ good, ((Dg (V.getD q root)).card : ℝ) := Finset.sum_le_sum fun q _ => digits _
    _ = ((∑ q ∈ good, (Dg (V.getD q root)).card : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast card

/-- Finiteness breaks ties: the spacing can be raised slightly. -/
theorem spacing_room {ell : Fin n → ℝ} (H : (Fin n → ℤ) →+ F) (S R : ℝ)
    (proper : {E : Fin n → ℤ | |observedLength ell E| ≤ S+1 ∧ ‖H E‖ ≤ R}.Finite)
    (Cand : (Fin n → ℤ) → Prop) (bounded : ∀ E, Cand E → ‖H E‖ ≤ R)
    (clean : ∀ E, Cand E → |observedLength ell E| ≤ S → E = 0) :
    ∃ S', S < S' ∧ ∀ E, Cand E → |observedLength ell E| ≤ S' → E = 0 := by
  classical
  let bad := proper.toFinset.filter fun E => S < |observedLength ell E|
  have open' {E : Fin n → ℤ} (h : S < |observedLength ell E|) (h' : |observedLength ell E| ≤ S+1)
      (c : Cand E) : E ∈ bad :=
    Finset.mem_filter.mpr ⟨proper.mem_toFinset.mpr ⟨h',bounded E c⟩,h⟩
  by_cases ne : bad.Nonempty
  · obtain ⟨E₀,h₀,least⟩ := Finset.exists_min_image bad (fun E => |observedLength ell E|) ne
    have gap := (Finset.mem_filter.mp h₀).2
    have top : |observedLength ell E₀| ≤ S+1 :=
      (proper.mem_toFinset.mp (Finset.mem_filter.mp h₀).1).1
    refine ⟨(S+|observedLength ell E₀|)/2,by linarith,fun E c h => ?_⟩
    by_contra nz
    have far : S < |observedLength ell E| := by
      by_contra! le; exact nz (clean E c le)
    have := least E (open' far (by linarith) c)
    linarith
  · refine ⟨S+1,by linarith,fun E c h => ?_⟩
    by_contra nz
    have far : S < |observedLength ell E| := by
      by_contra! le; exact nz (clean E c le)
    exact ne ⟨E,open' far h c⟩

/-- Every actual cut count, with all residue and digit branches at once. -/
def AllCuts (sigma : Subst n) (c : Fin n → ℤ) : Prop := ∃ m r i, c = cut (sigma.iter m r) i

/-- Depth alone gives nothing: refining a candidate set by `M^j` keeps its
number of vectors and multiplies its interval by `beta^j`. -/
theorem scaling_is_neutral (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (nonsingular : sigma.mat.det ≠ 0) (j : ℕ)
    (P : Finset (Fin n → ℤ)) :
    (P.image fun E => (sigma.mat^j) *ᵥ E).card = P.card ∧
      ∀ E, observedLength ell ((sigma.mat^j) *ᵥ E) = beta^j * observedLength ell E := by
  classical
  refine ⟨Finset.card_image_of_injective _ ?_,fun E => ?_⟩
  · apply Matrix.mulVec_injective_of_det_ne_zero
    rw [Matrix.det_pow]
    exact pow_ne_zero _ nonsingular
  · induction j with
    | zero => simp
    | succ j ih =>
      have one (D : Fin n → ℤ) : observedLength ell (sigma.mat *ᵥ D) = beta * observedLength ell D := by
        simp only [observedLength, Matrix.mulVec, dotProduct]
        push_cast
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := lengths.2 b
        calc
          _ = (∑ a, ell a * (sigma.mat a b : ℝ)) * D b := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [← this]; ring
      rw [pow_succ', ← Matrix.mulVec_mulVec, one, ih, pow_succ']; ring

end PisotSpec.SignedBlockBudget

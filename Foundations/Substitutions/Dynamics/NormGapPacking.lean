import Foundations.Substitutions.Dynamics.SignedBlockBudget

/-! Explicit physical gaps from the orbit determinant, and typed packing.

The determinant of the orbit of a bounded difference factors over its length
and all contracted coordinates. This bounds the physical gap below, with the
exact finite-place gain `|det M|^k`. Separation is only ever applied to the
difference of two competing vectors, never to a witness `c` of `Near`. -/

namespace PisotSpec.NormGapPacking

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget

variable {n : ℕ}

/-- Typed gap: contracted bounds for a pair of types give a physical gap. -/
theorem typed_gap {sigma : Subst n} {ell : Fin n → ℝ} {I : Type} [Fintype I]
    (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k : ℕ) (E : Fin n → ℤ) (ne : E ≠ 0) (hk : Cong sigma k E) (r : I → ℝ)
    (inside : ∀ z, ‖H E z‖ ≤ r z) (pos : 0 < ∏ z, r z) :
    g * |(sigma.mat.det : ℝ)|^k / ∏ z, r z ≤ |observedLength ell E| := by
  rw [div_le_iff₀ pos]
  refine (gap k E ne hk).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact Finset.prod_le_prod (fun z _ => norm_nonneg _) fun z _ => inside z

/-- Three points of a segment of length `u`. -/
theorem segment_triple (x y z a u : ℝ) (xy : x ≤ y) (yz : y ≤ z) (lo : a ≤ x) (hi : z ≤ a+u) :
    |y-x| * |z-y| * |z-x| ≤ u^3/4 := by
  rw [abs_of_nonneg (sub_nonneg.mpr xy), abs_of_nonneg (sub_nonneg.mpr yz),
    abs_of_nonneg (sub_nonneg.mpr (xy.trans yz))]
  have s0 : 0 ≤ z-x := sub_nonneg.mpr (xy.trans yz)
  have am : (y-x)*(z-y) ≤ (z-x)^2/4 := by linear_combination sq_nonneg ((y-x)-(z-y)) / 4
  have c : (z-x)^3 ≤ u^3 := pow_le_pow_left₀ s0 (by linarith) 3
  linear_combination mul_le_mul_of_nonneg_right am s0 + c / 4

/-- Three competing vectors together: the span of a triple is larger than two
separate gap bounds whenever the contracted triple product is small. -/
theorem three_mark_span {sigma : Subst n} {ell : Fin n → ℝ} {I : Type} [Fintype I]
    (H : (Fin n → ℤ) →+ (I → ℂ)) (g : ℝ) (hg : 0 ≤ g)
    (gap : ∀ k E, E ≠ 0 → Cong sigma k E →
      g * |(sigma.mat.det : ℝ)|^k ≤ |observedLength ell E| * ∏ z, ‖H E z‖)
    (k : ℕ) (E₀ E₁ E₂ : Fin n → ℤ) (ne₀ : E₁-E₀ ≠ 0) (ne₁ : E₂-E₁ ≠ 0) (ne₂ : E₂-E₀ ≠ 0)
    (c₀ : Cong sigma k (E₁-E₀)) (c₁ : Cong sigma k (E₂-E₁))
    (le₀ : observedLength ell E₀ ≤ observedLength ell E₁)
    (le₁ : observedLength ell E₁ ≤ observedLength ell E₂) (Q s₀ : ℝ)
    (triple : ∏ z, (‖H (E₁-E₀) z‖ * ‖H (E₂-E₁) z‖ * ‖H (E₂-E₀) z‖) ≤ Q) (hQ : 0 < Q)
    (size : s₀^3 * Q ≤ 4 * (g * |(sigma.mat.det : ℝ)|^k)^3) :
    s₀ ≤ observedLength ell E₂ - observedLength ell E₀ := by
  have c₂ : Cong sigma k (E₂-E₀) := by
    have e : E₂-E₀ = (E₂-E₁)+(E₁-E₀) := by abel
    rw [e]; exact c₁.add c₀
  let G := g * |(sigma.mat.det : ℝ)|^k
  have G0 : 0 ≤ G := mul_nonneg hg (pow_nonneg (abs_nonneg _) _)
  have h₀ := gap k _ ne₀ c₀
  have h₁ := gap k _ ne₁ c₁
  have h₂ := gap k _ ne₂ c₂
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr le₀)] at h₀
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr le₁)] at h₁
  rw [length_sub, abs_of_nonneg (sub_nonneg.mpr (le₀.trans le₁))] at h₂
  set x := observedLength ell E₁ - observedLength ell E₀ with hx
  set y := observedLength ell E₂ - observedLength ell E₁ with hy
  have hs : observedLength ell E₂ - observedLength ell E₀ = x+y := by rw [hx, hy]; ring
  rw [hs] at h₂ ⊢
  have x0 : 0 ≤ x := sub_nonneg.mpr le₀
  have y0 : 0 ≤ y := sub_nonneg.mpr le₁
  let p := ∏ z, ‖H (E₁-E₀) z‖
  let q := ∏ z, ‖H (E₂-E₁) z‖
  let t := ∏ z, ‖H (E₂-E₀) z‖
  have p0 : 0 ≤ p := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have q0 : 0 ≤ q := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have t0 : 0 ≤ t := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have pqt : p*q*t ≤ Q := by
    simp only [p, q, t, ← Finset.prod_mul_distrib]; exact triple
  have all : G^3 ≤ (x*p)*(y*q)*((x+y)*t) := by
    have a : G*G ≤ (x*p)*(y*q) := mul_le_mul h₀ h₁ G0 (mul_nonneg x0 p0)
    calc
      G^3 = G*G*G := by ring
      _ ≤ _ := mul_le_mul a h₂ G0 (mul_nonneg (mul_nonneg x0 p0) (mul_nonneg y0 q0))
  have am : x*y*(x+y) ≤ (x+y)^3/4 := by
    linear_combination mul_nonneg (add_nonneg x0 y0) (sq_nonneg (x-y)) / 4
  have xy0 : 0 ≤ x*y*(x+y) := mul_nonneg (mul_nonneg x0 y0) (add_nonneg x0 y0)
  have cube : s₀^3 * Q ≤ (x+y)^3 * Q := by
    calc
      _ ≤ 4*G^3 := size
      _ ≤ 4*((x*y*(x+y))*(p*q*t)) := by
        have e : (x*p)*(y*q)*((x+y)*t) = (x*y*(x+y))*(p*q*t) := by ring
        rw [e] at all; linarith
      _ ≤ 4*((x*y*(x+y))*Q) := by
        have := mul_le_mul_of_nonneg_left pqt xy0; linarith
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right am hQ.le; linarith
  have : s₀^3 ≤ (x+y)^3 := le_of_mul_le_mul_right cube hQ
  by_contra! lt
  have := pow_lt_pow_left₀ lt (add_nonneg x0 y0) (by norm_num : 3 ≠ 0)
  linarith

/-! ### Packing with ordered types -/

/-- Ordered typed packing: gaps depend on both types. -/
theorem typed_packing {α : Type*} (s : Finset α) (f w : α → ℝ) (a b Wm : ℝ) (hab : a ≤ b)
    (hW : 0 ≤ Wm) (wpos : ∀ x ∈ s, 0 < w x) (wle : ∀ x ∈ s, w x ≤ Wm)
    (inside : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b)
    (apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → (w x + w y)/2 ≤ f y - f x) :
    ∑ x ∈ s, w x ≤ (b-a) + Wm := by
  classical
  have key : (∀ x ∈ s, 0 < w x) → (∀ x ∈ s, w x ≤ Wm) → (∀ x ∈ s, a ≤ f x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → (w x + w y)/2 ≤ f y - f x) →
      ∀ x ∈ s, (∀ y ∈ s, f y ≤ f x) → ∑ y ∈ s, w y ≤ f x - a + w x/2 + Wm/2 := by
    clear wpos wle inside apart
    induction s using Finset.induction_on_max_value f with
    | empty => intro _ _ _ _ x hx; simp at hx
    | insert c s hc top ih =>
      intro wp wl lo ap x hx mx
      have xc : x = c := by
        by_contra ne
        have h := ap c (Finset.mem_insert_self _ _) x hx (Ne.symm ne)
          (mx c (Finset.mem_insert_self _ _))
        rcases Finset.mem_insert.mp hx with h' | h'
        · exact ne h'
        · have := top x h'
          linarith [wp x hx, wp c (Finset.mem_insert_self _ _)]
      subst xc
      rw [Finset.sum_insert hc]
      have wc := wl x (Finset.mem_insert_self _ _)
      have lc := lo x (Finset.mem_insert_self _ _)
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simp; linarith
      · obtain ⟨y,hy,my⟩ := Finset.exists_max_image s f ne
        have h := ih (fun z hz => wp z (Finset.mem_insert_of_mem hz))
          (fun z hz => wl z (Finset.mem_insert_of_mem hz))
          (fun z hz => lo z (Finset.mem_insert_of_mem hz))
          (fun z hz z' hz' => ap z (Finset.mem_insert_of_mem hz) z' (Finset.mem_insert_of_mem hz'))
          y hy my
        have yx : y ≠ x := by rintro rfl; exact hc hy
        have g := ap y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self _ _) yx (top y hy)
        linarith
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp; linarith
  · obtain ⟨x,hx,mx⟩ := Finset.exists_max_image s f ne
    have h := key wpos wle (fun x hx => (inside x hx).1) apart x hx mx
    linarith [wle x hx, (inside x hx).2]

/-- If any three points span at least `s₀`, the average gap is `s₀/2`. -/
theorem triple_packing {α : Type*} (s : Finset α) (f : α → ℝ) (a b s₀ : ℝ) (hs : 0 < s₀) (hab : a ≤ b)
    (inside : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b)
    (span : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → x ≠ z → f x ≤ f y → f y ≤ f z →
      s₀ ≤ f z - f x) : (s.card : ℝ) * (s₀/2) ≤ (b-a) + s₀ := by
  classical
  let bin (x : α) : ℕ := ⌊(f x - a)/s₀⌋₊
  have fiber (t : ℕ) : (s.filter fun x => bin x = t).card ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp big
    have close {x y : α} (hx : x ∈ s.filter fun x => bin x = t)
        (hy : y ∈ s.filter fun x => bin x = t) : f y - f x < s₀ := by
      obtain ⟨xs,xb⟩ := Finset.mem_filter.mp hx
      obtain ⟨ys,yb⟩ := Finset.mem_filter.mp hy
      have nx : 0 ≤ (f x - a)/s₀ := div_nonneg (by linarith [(inside x xs).1]) hs.le
      have l := Nat.floor_le nx
      have u := Nat.lt_floor_add_one ((f y - a)/s₀)
      change (bin x : ℝ) ≤ _ at l
      change _ < (bin y : ℝ) + 1 at u
      rw [xb] at l
      rw [yb] at u
      have : (f y - a)/s₀ - (f x - a)/s₀ < 1 := by linarith
      rw [← sub_div, div_lt_one hs] at this
      linarith
    have ms {x : α} (h : x ∈ s.filter fun x => bin x = t) : x ∈ s := (Finset.mem_filter.mp h).1
    have no {x y z : α} (hx : x ∈ s.filter fun x => bin x = t)
        (hy : y ∈ s.filter fun x => bin x = t) (hz : z ∈ s.filter fun x => bin x = t)
        (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (l₁ : f x ≤ f y) (l₂ : f y ≤ f z) : False :=
      absurd (span x (ms hx) y (ms hy) z (ms hz) xy yz xz l₁ l₂) (not_le_of_gt (close hx hz))
    rcases le_total (f x) (f y) with h₁ | h₁ <;> rcases le_total (f y) (f z) with h₂ | h₂ <;>
      rcases le_total (f x) (f z) with h₃ | h₃
    · exact no hx hy hz xy yz xz h₁ h₂
    · exact no hx hy hz xy yz xz h₁ h₂
    · exact no hx hz hy xz yz.symm xy h₃ h₂
    · exact no hz hx hy xz.symm xy yz.symm h₃ h₁
    · exact no hy hx hz xy.symm xz yz h₁ h₃
    · exact no hy hz hx yz xz.symm xy.symm h₂ h₃
    · exact no hz hy hx yz.symm xy.symm xz.symm h₂ h₁
    · exact no hz hy hx yz.symm xy.symm xz.symm h₂ h₁
  have c := Finset.card_le_mul_card_image_of_maps_to (s := s)
    (t := Finset.range (⌊(b-a)/s₀⌋₊+1)) (f := bin) (by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(inside x hx).2]) hs.le)))) 2
      (fun t _ => fiber t)
  rw [Finset.card_range] at c
  have fl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hs.le)
  have c' : (s.card : ℝ) ≤ 2*((⌊(b-a)/s₀⌋₊ : ℝ)+1) := by exact_mod_cast c
  have : (s.card : ℝ) ≤ 2*((b-a)/s₀+1) := by linarith
  calc
    _ ≤ 2*((b-a)/s₀+1)*(s₀/2) := mul_le_mul_of_nonneg_right this (half_pos hs).le
    _ = _ := by field_simp

/-! ### The estimate on actual rows -/

theorem blockSum_sum (sigma : Subst n) {ι : Type*} (s : Finset ι) (b : ι → Fin n → ℝ) (w : ι → ℝ)
    (r : ℕ) (c : Fin n) :
    blockSum sigma (fun a => ∑ i ∈ s, w i * b i a) r c = ∑ i ∈ s, w i * blockSum sigma (b i) r c := by
  simp only [blockSum]
  generalize sigma.iter r c = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]

/-- Weighted count in one interval, all types in the same source blocks. -/
theorem weighted_lower (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {ι : Type*} [Fintype ι]
    (Mk : ι → (Fin n → ℤ) → Prop) (t : ℕ) (Dg : ι → Fin n → Finset ℕ)
    (rel : ∀ i, Reliable sigma (Mk i) t (Dg i)) (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i)
    (κ C : ℝ) (hκ : 0 ≤ κ) (hC : ∀ a, beta^t * ell a ≤ C)
    (digits : ∀ a, κ * (beta^t * ell a) ≤ ∑ i, w i * ((Dg i a).card : ℝ))
    (m : ℕ) (root : Fin n) (a b : ℝ) (ha : 0 ≤ a)
    (hab : b ≤ len ell (sigma.iter (m+t) root)) :
    κ*(b-a-2*C) ≤ ∑ i, w i * ((cuts ell (Mk i) (sigma.iter (m+t) root) a b).card : ℝ) := by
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
  have open' {i : ι} {q j : ℕ}
      (h : (⟨q,j⟩ : (_ : ℕ) × ℕ) ∈ good.sigma fun q => Dg i (V.getD q root)) :
      ∃ hq : q < V.length, a ≤ pos ell W (st sigma t V q) ∧
        pos ell W (st sigma t V (q+1)) ≤ b ∧ j ∈ Dg i V[q] := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp h
    obtain ⟨hq,lo,hi⟩ := Finset.mem_filter.mp h₁
    have hq : q < V.length := Finset.mem_range.mp hq
    refine ⟨hq,lo,hi,?_⟩
    rwa [List.getD_eq_getElem _ _ hq] at h₂
  have card (i : ι) : ∑ q ∈ good, (Dg i (V.getD q root)).card ≤ (cuts ell (Mk i) W a b).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun x : (_ : ℕ) × ℕ => st sigma t V x.1 + x.2)
    · rintro ⟨q,j⟩ hx
      obtain ⟨hq,lo,hi,hj⟩ := open' hx
      obtain ⟨hjL,mk⟩ := rel i m root q hq j hj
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
      obtain ⟨rfl,rfl⟩ := st_inj sigma t V hq hq' (rel i m root q hq j hj).1
        (rel i m root q' hq' j' hj').1 eq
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
    _ ≤ ∑ q ∈ good, ∑ i, w i * ((Dg i (V.getD q root)).card : ℝ) := Finset.sum_le_sum fun q _ => digits _
    _ = ∑ i, w i * ((∑ q ∈ good, (Dg i (V.getD q root)).card : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card i) (w0 i)

/-- Near vectors of two types with congruent residues. -/
theorem near_cong {sigma : Subst n} {F : Type*} [NormedAddCommGroup F] {H : (Fin n → ℤ) →+ F}
    {k : ℕ} {δ : ℝ} {Mk Mk' : (Fin n → ℤ) → Prop} {kk : ℕ} (le : kk ≤ k)
    (res : ∀ c c', Mk c → Mk' c' → Cong sigma kk (c'-c)) {E E' : Fin n → ℤ}
    (hE : Near sigma H k δ Mk E) (hE' : Near sigma H k δ Mk' E') : Cong sigma kk (E'-E) := by
  obtain ⟨c,mk,a,_⟩ := hE
  obtain ⟨c',mk',a',_⟩ := hE'
  have lift {D : Fin n → ℤ} (h : Cong sigma k D) : Cong sigma kk D := by
    obtain ⟨u,rfl⟩ := h
    exact Cong.of_deeper le u
  have e : E'-E = (E'-c') + ((c'-c) - (E-c)) := by abel
  rw [e]
  exact (lift a').add ((res c c' mk mk').sub (lift a))

end PisotSpec.NormGapPacking

import Foundations.Substitutions.Dynamics.ForkItinerary

/-! Backward suffixes and forward centres of the replayed itinerary.

The suffix recursion is stated on the literal replay words, with the boundary
letter, its place and the suffix of its image retained. Every realized pair of
suffixes is a walk from the fork itself, and all walks that can still reach zero
stay in one finite set. The forward collars satisfy a joint restriction: every
arm contains one tile that reproduces itself after a lap, all four around the
same physical point, and the two overlaps of these tiles are nonzero. -/

namespace PisotSpec.LapCentres

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary

variable {n : ℕ}

/-- One lap of the suffix recursion, from the parent suffix `V` of `W` to the
child suffix `Z` of `σ^k(W) ++ U`. Either the child lies strictly inside the last
added word (its parent is the fork and its digit is negative), or it is a proper
suffix `s` of the image of the actual boundary letter, then the inflated parent. -/
def Step (sigma : Subst n) (k : ℕ) (U W V Z : List (Fin n)) (d : Fin n → ℤ) : Prop :=
  (∃ u, u ≠ [] ∧ u ++ Z = U ∧ V = [] ∧ d = -ab u) ∨
    ∃ s, Z = s ++ (V.flatMap (sigma.iter k) ++ U) ∧ d = ab s ∧
      (s = [] ∨ ∃ p a, p ++ a::V = W ∧ s <:+ sigma.iter k a ∧ s ≠ sigma.iter k a)

theorem flat_suffix (X : Fin n → List (Fin n)) : ∀ (W Z : List (Fin n)), Z <:+ W.flatMap X →
    ∃ V s, V <:+ W ∧ Z = s ++ V.flatMap X ∧
      (s = [] ∨ ∃ p a, p ++ a::V = W ∧ s <:+ X a ∧ s ≠ X a) := by
  intro W
  induction W with
  | nil =>
    intro Z h
    exact ⟨[],[],List.suffix_rfl,by simpa using h,Or.inl rfl⟩
  | cons a W ih =>
    intro Z h
    by_cases inner : Z <:+ W.flatMap X
    · obtain ⟨V,s,hV,e,r⟩ := ih Z inner
      refine ⟨V,s,hV.trans (List.suffix_cons a W),e,r.imp_right ?_⟩
      rintro ⟨p,b,rfl,q⟩
      exact ⟨a::p,b,by simp,q⟩
    · obtain ⟨s,rfl⟩ : W.flatMap X <:+ Z := by
        rw [List.flatMap_cons] at h
        exact (List.suffix_or_suffix_of_suffix h (List.suffix_append _ _)).resolve_left inner
      have hs : s <:+ X a := by
        obtain ⟨t,ht⟩ := h
        rw [List.flatMap_cons, ← List.append_assoc] at ht
        exact ⟨t,List.append_cancel_right ht⟩
      by_cases full : s = X a
      · exact ⟨a::W,[],List.suffix_rfl,by simp [full],Or.inl rfl⟩
      · exact ⟨W,s,List.suffix_cons a W,rfl,Or.inr ⟨[],a,rfl,hs,full⟩⟩

/-- Every suffix has a parent: inside, mixed, empty and terminal cases included. -/
theorem step_exists (sigma : Subst n) (k : ℕ) {U W Z : List (Fin n)}
    (h : Z <:+ W.flatMap (sigma.iter k) ++ U) : ∃ V d, V <:+ W ∧ Step sigma k U W V Z d := by
  by_cases inner : Z <:+ U
  · obtain ⟨u,hu⟩ := inner
    by_cases e : u = []
    · subst e
      exact ⟨[],ab ([] : List (Fin n)),List.nil_suffix,Or.inr ⟨[],by simpa using hu,rfl,Or.inl rfl⟩⟩
    · exact ⟨[],-ab u,List.nil_suffix,Or.inl ⟨u,e,hu,rfl,rfl⟩⟩
  · obtain ⟨Z₁,rfl⟩ : U <:+ Z :=
      (List.suffix_or_suffix_of_suffix h (List.suffix_append _ _)).resolve_left inner
    obtain ⟨t,ht⟩ := h
    rw [← List.append_assoc] at ht
    obtain ⟨V,s,hV,rfl,r⟩ := flat_suffix (sigma.iter k) W Z₁ ⟨t,List.append_cancel_right ht⟩
    exact ⟨V,ab s,hV,Or.inr ⟨s,by rw [List.append_assoc],rfl,r⟩⟩

/-- Reconstruction: a step always produces a genuine suffix of the next word. -/
theorem step_suffix {sigma : Subst n} {k : ℕ} {U W V Z : List (Fin n)} {d : Fin n → ℤ}
    (hV : V <:+ W) (h : Step sigma k U W V Z d) : Z <:+ W.flatMap (sigma.iter k) ++ U := by
  rcases h with ⟨u,_,rfl,_⟩ | ⟨s,rfl,_,rfl | ⟨p,a,rfl,⟨t,ht⟩,_⟩⟩
  · exact (List.suffix_append u Z).trans (List.suffix_append _ _)
  · obtain ⟨q,rfl⟩ := hV
    exact ⟨q.flatMap (sigma.iter k),by simp⟩
  · exact ⟨p.flatMap (sigma.iter k) ++ t,by
      rw [List.flatMap_append, List.flatMap_cons, ← ht]; simp⟩

theorem step_ab {sigma : Subst n} {k : ℕ} {U W V Z : List (Fin n)} {d : Fin n → ℤ}
    (h : Step sigma k U W V Z d) : ab Z = (sigma.mat^k) *ᵥ ab V + d + ab U := by
  rcases h with ⟨u,_,rfl,rfl,rfl⟩ | ⟨s,rfl,rfl,_⟩
  · rw [ab_append, ab_nil, Matrix.mulVec_zero]; abel
  · rw [ab_append, ab_append, ab_flatMap_iter]; abel

/-- Parent and digit are unique. -/
theorem step_unique {sigma : Subst n} {k : ℕ} (full : ∀ a, sigma.iter k a ≠ [])
    {U W V V₁ Z : List (Fin n)} {d d₁ : Fin n → ℤ} (hV : V <:+ W) (hV₁ : V₁ <:+ W)
    (h : Step sigma k U W V Z d) (h₁ : Step sigma k U W V₁ Z d₁) : V = V₁ ∧ d = d₁ := by
  have key (V V₁ s s₁ : List (Fin n)) (hV : V <:+ W) (hV₁ : V₁ <:+ W)
      (e : s ++ V.flatMap (sigma.iter k) = s₁ ++ V₁.flatMap (sigma.iter k))
      (r : s = [] ∨ ∃ p a, p ++ a::V = W ∧ s <:+ sigma.iter k a ∧ s ≠ sigma.iter k a) :
      ¬ V.length < V₁.length := by
    intro lt
    obtain ⟨q,hq⟩ := List.suffix_of_suffix_length_le hV hV₁ lt.le
    have l := congrArg List.length e
    rw [← hq] at l
    obtain ⟨x,y,hx⟩ : ∃ x y, q = x ++ [y] := by
      rcases List.eq_nil_or_concat q with rfl | ⟨x,y,h⟩
      · rw [← hq] at lt; simp at lt
      · exact ⟨x,y,by simpa using h⟩
    subst hx
    simp only [List.length_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at l
    have y0 : 0 < (sigma.iter k y).length := List.length_pos_of_ne_nil (full y)
    rcases r with rfl | ⟨p,a,hp,hs,ne⟩
    · simp at l; omega
    · have ay : a = y := by
        have s₁ : a::V <:+ W := ⟨p,hp⟩
        have s₂ : y::V <:+ W := by
          refine List.IsSuffix.trans ⟨x,?_⟩ hV₁
          rw [← hq]; simp
        have := (List.suffix_of_suffix_length_le s₁ s₂ (by simp)).eq_of_length (by simp)
        exact (List.cons.inj this).1
      subst ay
      have := hs.length_le
      have : s.length ≠ (sigma.iter k a).length := fun q => ne (hs.eq_of_length q)
      omega
  rcases h with ⟨u,hu,eu,rfl,rfl⟩ | ⟨s,e,rfl,r⟩ <;> rcases h₁ with ⟨u₁,hu₁,eu₁,rfl,rfl⟩ | ⟨s₁,e₁,rfl,r₁⟩
  · rw [← eu] at eu₁
    rw [List.append_cancel_right eu₁]
    exact ⟨rfl,rfl⟩
  · exfalso
    have l := congrArg List.length eu
    have l₁ := congrArg List.length e₁
    have := List.length_pos_of_ne_nil hu
    simp only [List.length_append] at l l₁
    omega
  · exfalso
    have l := congrArg List.length eu₁
    have l₁ := congrArg List.length e
    have := List.length_pos_of_ne_nil hu₁
    simp only [List.length_append] at l l₁
    omega
  · rw [e, ← List.append_assoc, ← List.append_assoc] at e₁
    have e₂ := List.append_cancel_right e₁
    have a := key V V₁ s s₁ hV hV₁ e₂ r
    have b := key V₁ V s₁ s hV₁ hV e₂.symm r₁
    have c : V = V₁ := (List.suffix_of_suffix_length_le hV hV₁ (by omega)).eq_of_length (by omega)
    subst c
    rw [List.append_cancel_right e₂]
    exact ⟨rfl,rfl⟩

/-- A realized walk: suffixes of the actual replay words, from the fork up. -/
def Walk (sigma : Subst n) (k : ℕ) (U : List (Fin n)) (N : ℕ) (V : ℕ → List (Fin n))
    (d : ℕ → Fin n → ℤ) : Prop :=
  V 0 = [] ∧ ∀ j, j < N → V j <:+ laps sigma k U j ∧ Step sigma k U (laps sigma k U j) (V j) (V (j+1)) (d j)

/-- Realized suffixes and realized walks are the same thing. -/
theorem walk_iff (sigma : Subst n) (k : ℕ) (U : List (Fin n)) (N : ℕ) (Z : List (Fin n)) :
    Z <:+ laps sigma k U N ↔ ∃ V d, Walk sigma k U N V d ∧ V N = Z := by
  constructor
  · induction N generalizing Z with
    | zero =>
      intro h
      have : Z = [] := List.suffix_nil.mp h
      exact ⟨fun _ => [],fun _ => 0,⟨rfl,fun j hj => absurd hj (by omega)⟩,this.symm⟩
    | succ N ih =>
      intro h
      obtain ⟨Y,x,hY,st⟩ := step_exists sigma k h
      obtain ⟨V,d,⟨v0,run⟩,rfl⟩ := ih Y hY
      refine ⟨fun j => if j = N+1 then Z else V j,fun j => if j = N then x else d j,⟨by simp [v0],?_⟩,by simp⟩
      intro j hj
      by_cases e : j = N
      · subst e
        simpa using ⟨hY,st⟩
      · have h := run j (by omega)
        have a : j ≠ N+1 := by omega
        simpa [e, a] using h
  · rintro ⟨V,d,⟨v0,run⟩,rfl⟩
    cases N with
    | zero => rw [v0]; exact List.nil_suffix
    | succ N =>
      obtain ⟨a,b⟩ := run N (by omega)
      exact step_suffix a b

/-- Synchronous residual. The two fixed append words cancel. -/
theorem residual {sigma : Subst n} {k : ℕ} {U U' W W' V V' Z Z' : List (Fin n)} {d d' D : Fin n → ℤ}
    (h : Step sigma k U W V Z d) (h' : Step sigma k U' W' V' Z' d')
    (lap : D = (sigma.mat^k) *ᵥ D + (ab U' - ab U)) :
    ab Z' - ab Z - D = (sigma.mat^k) *ᵥ (ab V' - ab V - D) + (d' - d) := by
  nth_rewrite 1 [lap]
  rw [step_ab h, step_ab h', Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

section Lengths

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem digit_len (lengths : sigma.LengthVec beta ell) {roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (hb : 0 < beta) {k : ℕ} {U W V Z : List (Fin n)} {d : Fin n → ℤ} {G : ℝ}
    (g₁ : len ell U ≤ G) (g₂ : beta^k*roof ≤ G) (h : Step sigma k U W V Z d) :
    |observedLength ell d| ≤ G := by
  have pos := lengths.1
  have G0 : 0 ≤ G := (len_nonneg pos U).trans g₁
  rcases h with ⟨u,_,rfl,_,rfl⟩ | ⟨s,_,rfl,rfl | ⟨p,a,_,⟨t,ht⟩,_⟩⟩
  · have e : observedLength ell (-ab u) = -len ell u := by
      rw [show -ab u = 0 - ab u by abel, length_sub, ← len_ab, show (0 : Fin n → ℤ) = ab [] from ab_nil.symm,
        ← len_ab, len_nil, zero_sub]
    rw [e, abs_neg, abs_of_nonneg (len_nonneg pos u)]
    rw [len_append] at g₁
    linarith [len_nonneg pos Z]
  · rw [← len_ab, len_nil, abs_zero]; exact G0
  · rw [← len_ab, abs_of_nonneg (len_nonneg pos s)]
    have l := congrArg (len ell) ht
    have e := len_image lengths k [a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at e
    rw [len_append, e, len_cons, len_nil, add_zero] at l
    have := mul_le_mul_of_nonneg_left (cap a) (pow_pos hb k).le
    linarith [len_nonneg pos t]

/-- Physical inequality, read backward: a small residual has small parents. -/
theorem parent_small (lengths : sigma.LengthVec beta ell) {k : ℕ} (big : 1 < beta^k)
    {E E₁ d d' : Fin n → ℤ} {G R : ℝ} (e : E₁ = (sigma.mat^k) *ᵥ E + (d' - d))
    (hd : |observedLength ell d| ≤ G) (hd' : |observedLength ell d'| ≤ G)
    (room : 2*G ≤ (beta^k-1)*R) (small : |observedLength ell E₁| ≤ R) : |observedLength ell E| ≤ R := by
  have h := congrArg (observedLength ell) e
  rw [length_add, length_pow lengths, length_sub] at h
  obtain ⟨a₁,a₂⟩ := abs_le.mp hd
  obtain ⟨b₁,b₂⟩ := abs_le.mp hd'
  obtain ⟨c₁,c₂⟩ := abs_le.mp small
  rw [abs_le]
  constructor <;> nlinarith

/-- A tile that reproduces itself after a lap, over the fixed point of the lap. -/
structure Centre (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ) (U w h : List (Fin n)) (c : Fin n)
    (e f : List (Fin n)) : Prop where
  start : h ++ [c] <+: w
  word : U ++ h = h.flatMap (sigma.iter k) ++ e
  fix : sigma.iter k c = e ++ c::f
  lo : (beta^k-1) * len ell h ≤ len ell U
  hi : len ell U < (beta^k-1) * (len ell h + ell c)

theorem crossing (_pos : ∀ a, 0 < ell a) (w : List (Fin n)) (t : ℝ) (t0 : 0 ≤ t) (ht : t < len ell w) :
    ∃ h c, h ++ [c] <+: w ∧ len ell h ≤ t ∧ t < len ell h + ell c := by
  induction w generalizing t with
  | nil => rw [len_nil] at ht; linarith
  | cons a w ih =>
    by_cases q : t < ell a
    · exact ⟨[],a,by simp,by rw [len_nil]; exact t0,by rw [len_nil]; linarith⟩
    · rw [len_cons] at ht
      obtain ⟨h,c,p,x,y⟩ := ih (t - ell a) (by linarith) (by linarith)
      refine ⟨a::h,c,?_,by rw [len_cons]; linarith,by rw [len_cons]; linarith⟩
      rw [List.cons_append]
      exact (List.prefix_cons_inj a).mpr p

/-- Equal collars force a self-reproducing tile. The collar, not only its first
letter, is used. -/
theorem centre (lengths : sigma.LengthVec beta ell) {k : ℕ} (big : 1 < beta^k)
    {U w w₁ : List (Fin n)} {B : ℝ} (same : capw ell B w = capw ell B w₁) (cw : B ≤ len ell w)
    (e : w.flatMap (sigma.iter k) = U ++ w₁) (short : len ell U < (beta^k-1)*B) :
    ∃ h c e f, Centre sigma beta ell k U w h c e f := by
  have pos := lengths.1
  have bk : 0 < beta^k-1 := by linarith
  obtain ⟨t,ht⟩ : ∃ t, t = len ell U/(beta^k-1) := ⟨_,rfl⟩
  have tU : (beta^k-1)*t = len ell U := by rw [ht]; field_simp
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (len_nonneg pos U) bk.le
  have tB : t < B := by
    rw [← tU] at short
    exact lt_of_mul_lt_mul_left short bk.le
  obtain ⟨h,c,p,x,y⟩ := crossing pos (capw ell B w) t t0 (tB.trans_le (capw_len cw))
  have pw : h ++ [c] <+: w := p.trans (capw_prefix ell B w)
  have pw₁ : h ++ [c] <+: w₁ := p.trans (same ▸ capw_prefix ell B w₁)
  have whole : U ++ h ++ [c] <+: w.flatMap (sigma.iter k) := by
    rw [e, List.append_assoc]
    exact (List.prefix_append_right_inj U).mpr pw₁
  have img : h.flatMap (sigma.iter k) ++ sigma.iter k c <+: w.flatMap (sigma.iter k) := by
    obtain ⟨z,hz⟩ := pw
    exact ⟨z.flatMap (sigma.iter k),by rw [← hz]; simp⟩
  have lh := len_image lengths k h
  have lc := len_image lengths k [c]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at lc
  rw [len_cons, len_nil, add_zero] at lc
  have lo := mul_le_mul_of_nonneg_left x bk.le
  have hi := mul_lt_mul_of_pos_left y bk
  rw [tU] at lo hi
  obtain ⟨q,hq⟩ : h.flatMap (sigma.iter k) <+: U ++ h := by
    refine prefix_of_len pos ((List.prefix_append _ _).trans img) ((List.prefix_append _ _).trans whole) ?_
    rw [lh, len_append]
    linarith
  have up : U ++ h ++ [c] <+: h.flatMap (sigma.iter k) ++ sigma.iter k c := by
    refine prefix_of_len pos whole img ?_
    rw [len_append, len_append, len_append, lh, lc, len_cons, len_nil]
    linarith
  rw [← hq, List.append_assoc] at up
  obtain ⟨f,hf⟩ := (List.prefix_append_right_inj _).mp up
  exact ⟨h,c,q,f,pw,hq.symm,by rw [← hf]; simp,lo,hi⟩

/-- The centre is determined by the word. -/
theorem centre_unique (pos : ∀ a, 0 < ell a) {k : ℕ} (big : 1 < beta^k)
    {U w w' h e f h' e' f' : List (Fin n)} {c c' : Fin n} (C : Centre sigma beta ell k U w h c e f)
    (C' : Centre sigma beta ell k U w' h' c' e' f') {W : List (Fin n)} (p : W <+: w) (p' : W <+: w')
    (long : len ell U < (beta^k-1) * len ell W) : h = h' ∧ c = c' ∧ e = e' ∧ f = f' := by
  have bk : 0 < beta^k-1 := by linarith
  have inside (w h e f : List (Fin n)) (c : Fin n) (C : Centre sigma beta ell k U w h c e f) (p : W <+: w) :
      h ++ [c] <+: W := by
    rcases List.prefix_or_prefix_of_prefix C.start p with q | q
    · exact q
    · rcases List.prefix_concat_iff.mp q with q | q
      · rw [q]
      · exfalso
        obtain ⟨z,hz⟩ := q
        have lo := C.lo
        rw [← hz, len_append] at lo
        have := mul_nonneg bk.le (len_nonneg pos z)
        linarith
  have i := inside w h e f c C p
  have i' := inside w' h' e' f' c' C' p'
  have len_eq : h.length = h'.length := by
    rcases lt_trichotomy h.length h'.length with l | l | l
    · exfalso
      obtain ⟨z,hz⟩ := longer i i' l
      have lo := C'.lo
      rw [← hz, len_append, len_append, len_cons, len_nil] at lo
      have := mul_nonneg bk.le (len_nonneg pos z)
      linarith [C.hi]
    · exact l
    · exfalso
      obtain ⟨z,hz⟩ := longer i' i l
      have lo := C.lo
      rw [← hz, len_append, len_append, len_cons, len_nil] at lo
      have := mul_nonneg bk.le (len_nonneg pos z)
      linarith [C'.hi]
  have eq := (List.prefix_of_prefix_length_le i i' (by simp [len_eq])).eq_of_length (by simp [len_eq])
  obtain ⟨rfl,hc⟩ := List.append_inj' eq rfl
  have cc : c = c' := by simpa using hc
  subst cc
  have ee : e = e' := List.append_cancel_left (C.word.symm.trans C'.word)
  subst ee
  have := List.append_cancel_left (C.fix.symm.trans C'.fix)
  exact ⟨rfl,rfl,rfl,(List.cons.inj this).2⟩

/-- Word written to the right of the centre after `N` laps. -/
def right (sigma : Subst n) (k : ℕ) (f : List (Fin n)) : ℕ → List (Fin n)
  | 0 => []
  | N+1 => f ++ (right sigma k f N).flatMap (sigma.iter k)

theorem right_len (lengths : sigma.LengthVec beta ell) (k : ℕ) (f : List (Fin n)) (N : ℕ) :
    (beta^k-1) * len ell (right sigma k f N) = (beta^(N*k)-1) * len ell f := by
  induction N with
  | zero => simp [right, len_nil]
  | succ N ih =>
    simp only [right]
    rw [len_append, len_image lengths, add_mul, one_mul, pow_add]
    linear_combination beta^k * ih

/-- The centre generates the arm at every lap. -/
theorem centre_grow {k : ℕ} {U h e f : List (Fin n)} {c : Fin n} {w : ℕ → List (Fin n)}
    (C : Centre sigma beta ell k U (w 0) h c e f)
    (run : ∀ N, (w N).flatMap (sigma.iter k) = U ++ w (N+1)) (N : ℕ) :
    h ++ c::right sigma k f N <+: w N := by
  induction N with
  | zero => exact C.start
  | succ N ih =>
    obtain ⟨z,hz⟩ := ih
    have r := run N
    rw [← hz] at r
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at r
    rw [C.fix] at r
    have r' : (h.flatMap (sigma.iter k) ++ e) ++ (c::(f ++ ((right sigma k f N).flatMap (sigma.iter k) ++
        z.flatMap (sigma.iter k)))) = U ++ w (N+1) := by rw [← r]; simp
    rw [← C.word, List.append_assoc] at r'
    have r := List.append_cancel_left r'
    exact ⟨z.flatMap (sigma.iter k),by rw [← r]; simp [right]⟩

/-- Displacement between two centres: an exact equation in which only the two
self-reproducing letters remain. -/
theorem centre_equation {k : ℕ} {U U' w w' h e f h' e' f' : List (Fin n)} {c c' : Fin n}
    {D : Fin n → ℤ} (C : Centre sigma beta ell k U w h c e f) (C' : Centre sigma beta ell k U' w' h' c' e' f')
    (lap : (sigma.mat^k) *ᵥ D - D = ab U - ab U') :
    (sigma.mat^k) *ᵥ (D + ab h' - ab h) - (D + ab h' - ab h) = ab e - ab e' := by
  have a := congrArg ab C.word
  have b := congrArg ab C'.word
  rw [ab_append, ab_append, ab_flatMap_iter] at a b
  rw [Matrix.mulVec_sub, Matrix.mulVec_add]
  have a' : (sigma.mat^k) *ᵥ ab h = ab U + ab h - ab e := by rw [a]; abel
  have b' : (sigma.mat^k) *ᵥ ab h' = ab U' + ab h' - ab e' := by rw [b]; abel
  have d' : (sigma.mat^k) *ᵥ D = ab U - ab U' + D := by rw [← lap]; abel
  rw [a', b', d']
  abel

/-- Both centre tiles cover the fixed point, so they overlap. -/
theorem centre_overlap (lengths : sigma.LengthVec beta ell) {k : ℕ} (big : 1 < beta^k)
    {U U' w w' h e f h' e' f' : List (Fin n)} {c c' : Fin n}
    {D : Fin n → ℤ} (C : Centre sigma beta ell k U w h c e f) (C' : Centre sigma beta ell k U' w' h' c' e' f')
    (lap : (sigma.mat^k) *ᵥ D - D = ab U - ab U') :
    -ell c' < observedLength ell (D + ab h' - ab h) ∧ observedLength ell (D + ab h' - ab h) < ell c := by
  have l := congrArg (observedLength ell) lap
  rw [length_sub, length_sub, length_pow lengths, ← len_ab, ← len_ab] at l
  rw [length_sub, length_add, ← len_ab, ← len_ab]
  have bk : 0 < beta^k-1 := by linarith
  have a := C.lo; have b := C.hi; have a' := C'.lo; have b' := C'.hi
  constructor
  · refine lt_of_mul_lt_mul_left ?_ bk.le
    nlinarith
  · refine lt_of_mul_lt_mul_left ?_ bk.le
    nlinarith

end Lengths

section Replay

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

set_option maxHeartbeats 2000000 in
/-- The joint restriction on the actual replayed itinerary, at both occurrences
of the original return pair. Each of the four arms contains one tile that
reproduces itself, at the same place, after every lap. The two advancing centres
differ. Each is strictly overlapped by the retained centre of its occurrence at a
nonzero displacement solving an equation in which only the centre letters appear.
The retained arms either have the same centre, and then agree at every lap along
the generated word, or they already part within `len U'/(beta^k-1)`. If `U'` is
shorter than `(beta^k-1)` times the covering tile, in particular if `U = []`,
they have the same centre, which is the covering tile itself. -/
theorem lap_centres (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      ∀ D₀, ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)) (D : Fin n → ℤ)
        (h e f h' e' f' p u v p' u' v' : List (Fin n)) (c c' q q' : Fin n),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        (sigma.mat^k) *ᵥ D - D = ab U - ab U' ∧
        (∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N) ∧ LinkW sigma k (g N) (g (N+1)) U U' ∧
          (g N).y - (g N).x = D ∧
          h ++ c::right sigma k f N <+: (g N).τ ∧ h' ++ c'::right sigma k f' N <+: (g N).τ' ∧
          p ++ q::right sigma k v N <+: (g N).υ ∧ p' ++ q'::right sigma k v' N <+: (g N).υ') ∧
        Centre sigma beta ell k U (g 0).τ h c e f ∧ Centre sigma beta ell k U (g 0).τ' h' c' e' f' ∧
        Centre sigma beta ell k U' (g 0).υ p q u v ∧ Centre sigma beta ell k U' (g 0).υ' p' q' u' v' ∧
        h ++ [c] ≠ h' ++ [c'] ∧
        (∀ E, E = D + ab p - ab h → (sigma.mat^k) *ᵥ E - E = ab e - ab u ∧ E ≠ 0 ∧
          -ell q < observedLength ell E ∧ observedLength ell E < ell c) ∧
        (∀ E, E = D + ab p' - ab h' → (sigma.mat^k) *ᵥ E - E = ab e' - ab u' ∧ E ≠ 0 ∧
          -ell q' < observedLength ell E ∧ observedLength ell E < ell c') ∧
        ab e ≠ ab u ∧ ab e' ≠ ab u' ∧
        ((p = p' ∧ q = q' ∧ u = u' ∧ v = v') ∨
          ∀ W, W <+: (g 0).υ → W <+: (g 0).υ' → (beta^k-1) * len ell W ≤ len ell U') ∧
        ∀ b s, (g 0).υ = b::s → (len ell U' < (beta^k-1) * ell b ∨ U = []) →
          p = [] ∧ q = b ∧ p' = [] ∧ q' = b ∧ u = u' ∧ v = v' := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  obtain ⟨_,_,_,_,_,_,_,_,_,faithful⟩ := contracted_data sigma o.1 hn pisot irreducible lengths
  obtain ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,_,PQ,F,main⟩ :=
    replay hn pisot irreducible lengths trap noSeam o ho real 0
  refine ⟨d,root,i,j,r,s,P,Q,same,hP,hQ,fun D₀ => ?_⟩
  obtain ⟨m,k,X,Y,X',Y',g,U,U',hm,k0,hXY,hXY',UU,sU,eqn,run⟩ := main D₀
  have big : 1 < beta^k := one_lt_pow₀ expands (by omega)
  have bk : 0 < beta^k-1 := by linarith
  obtain ⟨A0,cov,room,_,_⟩ := run 0
  rw [zero_mul, add_zero] at A0 room
  obtain ⟨c₁,c₂,c₃,c₄,_⟩ := (run 1).2.2.2.1
  obtain ⟨_,_,_,w₁,w₂,w₃,w₄⟩ := (run 0).2.2.2.2.1
  obtain ⟨h,c,e,f,C₁⟩ := centre lengths big c₁ cov.1 w₁ (UU.trans sU)
  obtain ⟨h',c',e',f',C₂⟩ := centre lengths big c₂ cov.2.1 w₂ (UU.trans sU)
  obtain ⟨p,q,u,v,C₃⟩ := centre lengths big c₃ cov.2.2.1 w₃ sU
  obtain ⟨p',q',u',v',C₄⟩ := centre lengths big c₄ cov.2.2.2 w₄ sU
  have inS (Z : Tile n) (h : Z = P ∨ Z = Q) : Z ∈ ({P,Q} : Finset (Tile n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact h
  have arms (X Y : Tile n) (h : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) :
      X ∈ ({P,Q} : Finset (Tile n)) ∧ Y ∈ ({P,Q} : Finset (Tile n)) ∧ X ≠ Y := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨inS _ (Or.inl rfl),inS _ (Or.inr rfl),PQ⟩
    · exact ⟨inS _ (Or.inr rfl),inS _ (Or.inl rfl),PQ.symm⟩
  -- a common start of two centres would be a forbidden common cut of the row
  have apart (X Y : Tile n) (hXY : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) (x y : Fin n → ℤ)
      (w w' h e f p u v : List (Fin n)) (c q : Fin n) (sx : Strand sigma m X x w) (sy : Strand sigma m Y y w')
      (C : Centre sigma beta ell k U w h c e f) (C' : Centre sigma beta ell k U' w' p q u v)
      (low : beta^m*lo < observedLength ell x) (top : observedLength ell x + B ≤ beta^m*hi) :
      (y-x) + ab p - ab h ≠ 0 := by
    intro z
    obtain ⟨hX,hY,ne⟩ := arms X Y hXY
    obtain ⟨t,rfl⟩ := C.start
    obtain ⟨t',rfl⟩ := C'.start
    rw [List.append_assoc] at sx sy
    have tx := sx.move.tile
    have ty := sy.move.tile
    have eq : x + ab h = y + ab p := by
      have := congrArg (fun E => E + x + ab h) z
      have e₁ : y - x + ab p - ab h + x + ab h = y + ab p := by abel
      have e₂ : (0 : Fin n → ℤ) + x + ab h = x + ab h := by abel
      rw [e₁, e₂] at this
      exact this.symm
    have hB : len ell h < B := by
      refine lt_of_mul_lt_mul_left ?_ bk.le
      linarith [C.lo]
    refine F.free X hX Y hY ne m _ _ tx ty ?_ ?_ eq trivial
    · simp only [lft, length_add, ← len_ab]
      linarith [len_nonneg pos h]
    · simp only [lft, length_add, ← len_ab]
      linarith
  obtain ⟨s₁,s₂,s₃,s₄,a,s,a',s',b,t,t',eτ,eτ',aa,eυ,eυ',_,_⟩ := A0
  have z₁ := apart X Y hXY _ _ _ _ _ _ _ _ _ _ _ _ s₁ s₂ C₁ C₃ room.1 room.2.2.1
  have z₂ := apart X' Y' hXY' _ _ _ _ _ _ _ _ _ _ _ _ s₃ s₄ C₂ C₄ (by rw [length_add]; exact room.2.1)
    (by rw [length_add]; exact room.2.2.2)
  rw [add_sub_add_right_eq_sub] at z₂
  have inj (E : Fin n → ℤ) (h : (sigma.mat^k) *ᵥ E - E = 0) : E = 0 := by
    apply faithful
    have l := congrArg (observedLength ell) h
    rw [length_sub, length_pow lengths, show (0 : Fin n → ℤ) = ab [] from ab_nil.symm, ← len_ab, len_nil] at l
    have : (beta^k-1) * observedLength ell E = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left bk.ne'
  have q₁ := centre_equation C₁ C₃ eqn
  have q₂ := centre_equation C₂ C₄ eqn
  have g₁ := centre_grow (w := fun N => (g N).τ) C₁ fun N => (run N).2.2.2.2.1.2.2.2.1
  have g₂ := centre_grow (w := fun N => (g N).τ') C₂ fun N => (run N).2.2.2.2.1.2.2.2.2.1
  have g₃ := centre_grow (w := fun N => (g N).υ) C₃ fun N => (run N).2.2.2.2.1.2.2.2.2.2.1
  have g₄ := centre_grow (w := fun N => (g N).υ') C₄ fun N => (run N).2.2.2.2.1.2.2.2.2.2.2
  refine ⟨m,k,X,Y,X',Y',g,U,U',(g 0).y-(g 0).x,h,e,f,h',e',f',p,u,v,p',u',v',c,c',q,q',hm,k0,hXY,hXY',eqn,
    fun N => ⟨(run N).1,(run N).2.2.2.2.1,(run N).2.2.2.1.2.2.2.2.symm,g₁ N,g₂ N,g₃ N,g₄ N⟩,C₁,C₂,C₃,C₄,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    have x := C₁.start
    have y := C₂.start
    rw [eτ] at x
    rw [eτ', ← eq] at y
    cases h with
    | nil =>
      rw [List.nil_append, List.cons_prefix_cons] at x y
      exact aa (x.1.symm.trans y.1)
    | cons l h =>
      rw [List.cons_append, List.cons_prefix_cons] at x y
      exact aa (x.1.symm.trans y.1)
  · rintro E rfl
    exact ⟨q₁,z₁,centre_overlap lengths big C₁ C₃ eqn⟩
  · rintro E rfl
    exact ⟨q₂,z₂,centre_overlap lengths big C₂ C₄ eqn⟩
  · intro eq
    rw [eq, sub_self] at q₁
    exact z₁ (inj _ q₁)
  · intro eq
    rw [eq, sub_self] at q₂
    exact z₂ (inj _ q₂)
  · by_cases all : ∀ W, W <+: (g 0).υ → W <+: (g 0).υ' → (beta^k-1) * len ell W ≤ len ell U'
    · exact Or.inr all
    · push Not at all
      obtain ⟨W,x,y,l⟩ := all
      exact Or.inl (centre_unique pos big C₃ C₄ x y l)
  · intro b₁ s₅ e₅ small
    have hb₁ : b₁ = b := by rw [eυ] at e₅; exact (List.cons.inj e₅).1.symm
    subst hb₁
    have x : [b₁] <+: (g 0).υ := by rw [eυ]; simp
    have y : [b₁] <+: (g 0).υ' := by rw [eυ']; simp
    have l : len ell U' < (beta^k-1) * len ell [b₁] := by
      rw [len_cons, len_nil, add_zero]
      rcases small with l | rfl
      · exact l
      · have l := congrArg (observedLength ell) eqn
        rw [length_sub, length_sub, length_sub, length_pow lengths, ← len_ab, ← len_ab, len_nil, length_sub] at l
        have : observedLength ell (g 0).x - observedLength ell (g 0).y < ell b₁ := by linarith
        have := mul_lt_mul_of_pos_left this bk
        linarith
    obtain ⟨rfl,rfl,rfl,rfl⟩ := centre_unique pos big C₃ C₄ x y l
    have st := C₃.start
    have head : p = [] := by
      by_contra ne
      have lo := C₃.lo
      obtain ⟨z,hz⟩ := st
      rw [eυ] at hz
      cases p with
      | nil => exact ne rfl
      | cons y₀ p =>
        simp only [List.cons_append, List.cons.injEq] at hz
        rw [hz.1, len_cons] at lo
        rw [len_cons, len_nil, add_zero] at l
        have := mul_nonneg bk.le (len_nonneg pos p)
        nlinarith
    subst head
    rw [eυ, List.nil_append, List.cons_prefix_cons] at st
    exact ⟨rfl,st.1,rfl,st.1,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
/-- The synchronous backward walk on the original return pair. For every lap
number, every pair of realized walks starts at the fork with residual `-D`
(`walk_iff`: walks and realized suffixes are the same; `step_unique`: parents and
digits are unique when images are nonempty); the residual follows the stated
integer recursion; no realized residual is zero; and every realized pair that is
physically within `R` has all its parents in one finite set independent of the
lap number. The finite set is an envelope: not every path in it is realized. -/
theorem backward_walks (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)) (D : Fin n → ℤ) (R : ℝ)
        (S : Set (Fin n → ℤ)),
        0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧ S.Finite ∧ 0 ≤ R ∧
        (∀ N, Adv sigma ell (m+N*k) X Y X' Y' (g N) ∧ LinkW sigma k (g N) (g (N+1)) U U' ∧
          (g N).y - (g N).x = D) ∧
        ∀ N (V V' : ℕ → List (Fin n)) (x x' : ℕ → Fin n → ℤ),
          Walk sigma k U N V x → Walk sigma k U' N V' x' →
          ab (V' 0) - ab (V 0) - D = -D ∧
          (∀ l, l < N → ab (V' (l+1)) - ab (V (l+1)) - D =
            (sigma.mat^k) *ᵥ (ab (V' l) - ab (V l) - D) + (x' l - x l)) ∧
          (∀ l, l ≤ N → ab (V' l) - ab (V l) - D ≠ 0) ∧
          (|observedLength ell (ab (V' N) - ab (V N) - D)| ≤ R →
            ∀ l, l ≤ N → ab (V' l) - ab (V l) - D ∈ S) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma o.1 hn pisot irreducible lengths
  obtain ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,_,PQ,F,main⟩ :=
    replay hn pisot irreducible lengths trap noSeam o ho real 0
  refine ⟨d,root,i,j,r,s,P,Q,same,hP,hQ,?_⟩
  obtain ⟨M₁,small₁⟩ := decay P.2
  obtain ⟨M₂,small₂⟩ := decay Q.2
  obtain ⟨m,k,X,Y,X',Y',g,U,U',hm,k0,hXY,hXY',UU,sU,eqn,run⟩ := main (max M₁ M₂)
  have big : 1 < beta^k := one_lt_pow₀ expands (by omega)
  have bk : 0 < beta^k-1 := by linarith
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (pos o.1).trans_le (cap _)
  let G := beta^k*roof + len ell U'
  have pk := pow_pos hb k
  have G0 : 0 ≤ G := add_nonneg (mul_pos pk roof0).le (len_nonneg pos U')
  let R := 2*G/(beta^k-1)
  have hR : 2*G ≤ (beta^k-1)*R := by
    simp only [R]; rw [mul_div_cancel₀ _ bk.ne']
  have small (Z : Tile n) (hZ : Z = P ∨ Z = Q) (l : ℕ) : ‖H ((sigma.mat^(m+l)) *ᵥ Z.2)‖ ≤ 1 := by
    rcases hZ with rfl | rfl
    · exact small₁ _ (by omega)
    · exact small₂ _ (by omega)
  have size (Z : Tile n) (hZ : Z = P ∨ Z = Q) (l : ℕ) (x w) (S : Strand sigma (m+l) Z x w) : ‖H x‖ ≤ 1+Bc := by
    obtain ⟨i,_,rfl,_⟩ := S
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small Z hZ l) (cutB _ _ _))
  have hX : X = P ∨ X = Q := by rcases hXY with h | h <;> simp [h.1]
  have hY : Y = P ∨ Y = Q := by rcases hXY with h | h <;> simp [h.2]
  -- every realized suffix has bounded contracted coordinates
  have suffix (Z₀ : Tile n) (hZ : Z₀ = P ∨ Z₀ = Q) (l : ℕ) (x x₁ : Fin n → ℤ) (w w₁ W Z : List (Fin n))
      (S : Strand sigma m Z₀ x w) (S₁ : Strand sigma (m+l) Z₀ x₁ w₁)
      (e : w.flatMap (sigma.iter l) = W ++ w₁) (ex : x₁ = (sigma.mat^l) *ᵥ x + ab W) (sz : Z <:+ W) :
      ‖H (ab Z)‖ ≤ 2*(1+Bc) := by
    obtain ⟨t,rfl⟩ := sz
    have S₂ := S.refine l
    rw [e, List.append_assoc] at S₂
    have a := size Z₀ hZ l _ _ S₂.move
    have b := size Z₀ hZ l _ _ S₁
    have eq : ab Z = x₁ - ((sigma.mat^l) *ᵥ x + ab t) := by rw [ex, ab_append]; abel
    rw [eq, map_sub]
    linarith [norm_sub_le (H x₁) (H ((sigma.mat^l) *ᵥ x + ab t))]
  obtain ⟨A0,-⟩ := run 0
  rw [zero_mul, add_zero] at A0
  have hD : ‖H ((g 0).y-(g 0).x)‖ ≤ 2*(1+Bc) := by
    rw [map_sub]
    have a := size X hX 0 _ _ A0.1
    have b := size Y hY 0 _ _ A0.2.1
    linarith [norm_sub_le (H (g 0).y) (H (g 0).x)]
  refine ⟨m,k,X,Y,X',Y',g,U,U',(g 0).y-(g 0).x,R,
    {E | |observedLength ell E| ≤ R ∧ ‖H E‖ ≤ 6*(1+Bc)},k0,hXY,hXY',fin _ _,
    div_nonneg (by linarith) bk.le,
    fun N => ⟨(run N).1,(run N).2.2.2.2.1,(run N).2.2.2.1.2.2.2.2.symm⟩,?_⟩
  intro N V V' x x' hV hV'
  have lap : (g 0).y-(g 0).x = (sigma.mat^k) *ᵥ ((g 0).y-(g 0).x) + (ab U' - ab U) := by
    have h := congrArg (fun E => (sigma.mat^k) *ᵥ ((g 0).y-(g 0).x) - E) eqn
    simp only [sub_sub_cancel] at h
    exact h.trans (by abel)
  have rec₁ (l : ℕ) (hl : l < N) := residual (hV.2 l hl).2 (hV'.2 l hl).2 lap
  have sub (U : List (Fin n)) (V : ℕ → List (Fin n)) (x : ℕ → Fin n → ℤ) (hV : Walk sigma k U N V x) (l : ℕ)
      (hl : l ≤ N) : V l <:+ laps sigma k U l :=
    (walk_iff sigma k U l (V l)).mpr ⟨V,x,⟨hV.1,fun j hj => hV.2 j (by omega)⟩,rfl⟩
  refine ⟨by rw [hV.1, hV'.1, sub_self, zero_sub],rec₁,?_,?_⟩
  · intro l hl z
    exact (run l).2.2.2.2.2.2.2 _ _ (sub U V x hV l hl) (sub U' V' x' hV' l hl) (sub_eq_zero.mp z)
  · intro last
    have phys (t : ℕ) (ht : t ≤ N) :
        |observedLength ell (ab (V' (N-t)) - ab (V (N-t)) - ((g 0).y-(g 0).x))| ≤ R := by
      induction t with
      | zero => exact last
      | succ t ih =>
        have e : N - t = N-(t+1)+1 := by omega
        have h := ih (by omega)
        rw [e] at h
        have lt : N-(t+1) < N := by omega
        refine parent_small lengths big (rec₁ _ lt) ?_ ?_ hR h
        · exact digit_len lengths cap hb (by have := (mul_pos pk roof0).le; simp only [G]; linarith)
            (by simp only [G]; linarith [len_nonneg pos U']) (hV.2 _ lt).2
        · exact digit_len lengths cap hb (by have := (mul_pos pk roof0).le; simp only [G]; linarith)
            (by simp only [G]; linarith [len_nonneg pos U']) (hV'.2 _ lt).2
    intro l hl
    have p := phys (N-l) (by omega)
    rw [show N-(N-l) = l by omega] at p
    refine ⟨p,?_⟩
    have Al := (run l).1
    obtain ⟨_,lx,ly,w₁,_,w₃,_⟩ := (run l).2.2.2.2.2.1
    have a := suffix X hX (l*k) _ _ _ _ _ _ A0.1 Al.1 w₁ lx (sub U V x hV l hl)
    have b := suffix Y hY (l*k) _ _ _ _ _ _ A0.2.1 Al.2.1 w₃ ly (sub U' V' x' hV' l hl)
    rw [map_sub, map_sub]
    linarith [norm_sub_le (H (ab (V' l)) - H (ab (V l))) (H ((g 0).y-(g 0).x)),
      norm_sub_le (H (ab (V' l))) (H (ab (V l)))]

end Replay

end PisotSpec.LapCentres

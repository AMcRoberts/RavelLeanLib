import Foundations.Substitutions.Dynamics.NativeBalancedReturnCore
import Foundations.Substitutions.Dynamics.RationalReturnChain

/-! Exact circular transport for the physical occurrence supports. -/

namespace PisotSpec.Subst

open RationalReturnChain Matrix

variable {n : ℕ}

def circleStep (p : ℝ) (ℓ : Fin n → ℝ) (a : Fin n) : Multiplicative (AddCircle p) :=
  Multiplicative.ofAdd (ℓ a : AddCircle p)

private theorem circlePhase (p : ℝ) (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    phase (circleStep p ℓ) w = Multiplicative.ofAdd (len ℓ w : AddCircle p) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change circleStep p ℓ a * phase (circleStep p ℓ) w = _
    rw [ih]
    rfl

private theorem circular_wordChain_nonneg (p : ℝ) (ℓ : Fin n → ℝ) (s : ℝ)
    (w : List (Fin n)) (e : Multiplicative (AddCircle p) × Fin n) :
    0 ≤ wordChain (circleStep p ℓ) (Multiplicative.ofAdd (s : AddCircle p)) w e := by
  classical
  induction w generalizing s with
  | nil => simp [wordChain]
  | cons a w ih =>
    simp only [wordChain, Pi.add_apply, circleStep]
    apply add_nonneg
    · simp [indicator, Pi.single_apply]; split <;> norm_num
    · exact ih (s + ℓ a)

private theorem circular_wordChain_positive (p : ℝ) (ℓ : Fin n → ℝ) (s : ℝ)
    (w : List (Fin n)) (z : AddCircle p) (b : Fin n) :
    0 < wordChain (circleStep p ℓ) (Multiplicative.ofAdd (s : AddCircle p)) w
        (Multiplicative.ofAdd z, b) ↔
      (z, b) ∈ physicalCycleSupport p ℓ s w := by
  classical
  induction w generalizing s with
  | nil => simp [wordChain, physicalCycleSupport]
  | cons a w ih =>
    let e : Multiplicative (AddCircle p) × Fin n := (Multiplicative.ofAdd z, b)
    let c : Chain (Fin n) (Multiplicative (AddCircle p)) :=
      wordChain (circleStep p ℓ) (Multiplicative.ofAdd ((s + ℓ a : ℝ) : AddCircle p)) w
    have nonnegative : 0 ≤ c e := circular_wordChain_nonneg p ℓ (s + ℓ a) w e
    have tail : 0 < c e ↔ (z, b) ∈ physicalCycleSupport p ℓ (s + ℓ a) w := ih (s + ℓ a)
    have starts : (z,b) ∈ physicalCycleSupport p ℓ s (a :: w) ↔
        (z,b) = ((s : AddCircle p),a) ∨ (z,b) ∈ physicalCycleSupport p ℓ (s + ℓ a) w := by
      unfold physicalCycleSupport
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, h⟩
        refine Fin.cases ?_ (fun j => ?_) i h
        · intro h0
          exact Or.inl (by simpa [pos_zero] using h0.symm)
        · intro hj
          refine Or.inr ⟨j, ?_⟩
          have align : (s + ℓ a) + pos ℓ w j = s + pos ℓ (a :: w) j.succ := by
            change _ = s + ((List.take (j.val + 1) (a :: w)).map ℓ).sum
            simp [pos, add_assoc]
          have letter : (a :: w)[j.succ] = w[j] := by rfl
          simpa only [align, letter] using hj
      · rintro (h | ⟨j,hj⟩)
        · exact ⟨0, by simpa [pos_zero] using h.symm⟩
        · refine ⟨j.succ, ?_⟩
          have align : s + pos ℓ (a :: w) j.succ = (s + ℓ a) + pos ℓ w j := by
            change s + ((List.take (j.val + 1) (a :: w)).map ℓ).sum = _
            simp [pos, add_assoc]
          have letter : (a :: w)[j.succ] = w[j] := by rfl
          simpa only [align, letter] using hj
    change 0 < indicator (Multiplicative.ofAdd (s : AddCircle p)) a e + c e ↔ _
    rw [starts, ← tail]
    by_cases equal : (z, b) = ((s : AddCircle p), a)
    · have eq : e = (Multiplicative.ofAdd (s : AddCircle p),a) :=
        congrArg (fun q : AddCircle p × Fin n => (Multiplicative.ofAdd q.1, q.2)) equal
      rw [eq] at nonnegative
      simp [indicator, eq, equal]
      linarith
    · have ne : e ≠ (Multiplicative.ofAdd (s : AddCircle p),a) := by
        intro eq
        apply equal
        exact congrArg (fun q : Multiplicative (AddCircle p) × Fin n => (q.1.toAdd, q.2)) eq
      simp [indicator, ne, equal]

/-- After a literal recut of a closed period the translated labelled
physical support is exactly preserved, including across the wrap. -/
theorem physicalCycleSupport_recut (p : ℝ) (ℓ : Fin n → ℝ) (s : ℝ)
    (c x x' : List (Fin n)) (period : len ℓ x = p)
    (recut : c ++ x' = x ++ c) :
    physicalCycleSupport p ℓ (s + len ℓ c) x' = physicalCycleSupport p ℓ s x := by
  classical
  let S := Multiplicative.ofAdd (s : AddCircle p)
  have chain := congrArg (wordChain (circleStep p ℓ) S) recut
  rw [wordChain_append, wordChain_append, circlePhase, circlePhase, period,
    AddCircle.coe_period, show (Multiplicative.ofAdd (0 : AddCircle p)) = 1 from rfl,
    mul_one] at chain
  have same := add_left_cancel (chain.trans (add_comm _ _))
  ext e
  obtain ⟨z,b⟩ := e
  rw [← circular_wordChain_positive, ← circular_wordChain_positive]
  exact Iff.of_eq (congrArg (fun q : Chain (Fin n) (Multiplicative (AddCircle p)) =>
    0 < q (Multiplicative.ofAdd z,b)) same)

private def anchoredCuts (ell : Fin n → ℝ) (w : List (Fin n)) : Set (ℝ × Fin n) :=
  {entry | ∃ i : Fin w.length, (pos ell w i,w[i]) = entry}

private theorem anchoredCuts_cons (ell : Fin n → ℝ) (a b : Fin n) (w : List (Fin n))
    (t : ℝ) :
    (t,b) ∈ anchoredCuts ell (a::w) ↔
      (t=0 ∧ b=a) ∨ (t-ell a,b) ∈ anchoredCuts ell w := by
  have advance (i : Fin w.length) : pos ell (a::w) i.succ = ell a+pos ell w i := by
    simp [pos]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      have head : 0=t ∧ a=b := by simpa [pos_zero] using h
      exact Or.inl ⟨head.1.symm,head.2.symm⟩
    · intro h
      right
      refine ⟨j,?_⟩
      change (ell a+pos ell w j,w[j]) = (t,b) at h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      exact Prod.ext (by linarith) hy
  · rintro (⟨rfl,rfl⟩ | ⟨i,h⟩)
    · exact ⟨0,by simp [pos_zero]⟩
    · refine ⟨i.succ,?_⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      exact Prod.ext (by simp only [advance]; linarith) hy

private theorem anchoredCuts_nonnegative {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a)
    {w : List (Fin n)} {t : ℝ} {b : Fin n} (actual : (t,b) ∈ anchoredCuts ell w) : 0 ≤ t := by
  obtain ⟨i,h⟩ := actual
  have eq : pos ell w i=t := congrArg Prod.fst h
  rw [← eq]
  exact pos_nonneg ell positive w i

private theorem anchored_cut_words_unique {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {x y : List (Fin n)}
    (same : anchoredCuts ell x = anchoredCuts ell y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b v =>
      have h : (0,b) ∈ anchoredCuts ell [] := same ▸
        (anchoredCuts_cons ell b b v 0).mpr (Or.inl ⟨rfl,rfl⟩)
      obtain ⟨i,_⟩ := h
      exact i.elim0
  | cons a u ih =>
    cases y with
    | nil =>
      have h : (0,a) ∈ anchoredCuts ell [] := same ▸
        ((anchoredCuts_cons ell a a u 0).mpr (Or.inl ⟨rfl,rfl⟩))
      obtain ⟨i,_⟩ := h
      exact i.elim0
    | cons b v =>
      have first : (0,a) ∈ anchoredCuts ell (b::v) := same ▸
        ((anchoredCuts_cons ell a a u 0).mpr (Or.inl ⟨rfl,rfl⟩))
      have letter : a=b := by
        rcases (anchoredCuts_cons ell b a v 0).mp first with head | tail
        · exact head.2
        · have impossible := anchoredCuts_nonnegative positive tail
          linarith [positive b]
      subst b
      congr 1
      apply ih
      ext pair
      obtain ⟨t,b⟩ := pair
      by_cases nonnegative : 0 ≤ t
      · have shift := congrArg (fun s => (t+ell a,b) ∈ s) same
        have nonzero : t+ell a ≠ 0 := (add_pos_of_nonneg_of_pos nonnegative (positive a)).ne'
        simpa only [anchoredCuts_cons,nonzero,false_and,false_or,add_sub_cancel_right] using shift.to_iff
      · exact iff_of_false
          (fun hu => nonnegative (anchoredCuts_nonnegative positive hu))
          (fun hv => nonnegative (anchoredCuts_nonnegative positive hv))

/-- With the same origin and positive lengths, the circular labelled
cuts determine the entire original word. -/
theorem physicalCycleSupport_anchored_unique {p : ℝ} (hp : 0 < p) {ell : Fin n → ℝ}
    (positive : ∀ a, 0 < ell a) {x y : List (Fin n)}
    (hx : len ell x = p) (hy : len ell y = p)
    (same : physicalCycleSupport p ell 0 x = physicalCycleSupport p ell 0 y) : x=y := by
  classical
  let _ : Fact (0 < p) := ⟨hp⟩
  apply anchored_cut_words_unique positive
  have liftMember (u v : List (Fin n)) (hu : len ell u = p) (hv : len ell v = p)
      (eq : physicalCycleSupport p ell 0 u = physicalCycleSupport p ell 0 v)
      (point : ℝ×Fin n) (atU : point ∈ anchoredCuts ell u) :
      point ∈ anchoredCuts ell v := by
    obtain ⟨i,eqP⟩ := atU
    rw [← eqP]
    have cut : ((pos ell u i : AddCircle p),u[i]) ∈ physicalCycleSupport p ell 0 u := by
      unfold physicalCycleSupport
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp⟩
    rw [eq,physicalCycleSupport] at cut
    obtain ⟨j,_,atJ⟩ := Finset.mem_image.mp cut
    have posEq : (pos ell v j : AddCircle p) = (pos ell u i : AddCircle p) := by
      simpa using congrArg Prod.fst atJ
    have uRegion : pos ell u i ∈ Set.Ico (0 : ℝ) (0+p) := by
      simpa using position_in_period positive hu i
    have vRegion : pos ell v j ∈ Set.Ico (0 : ℝ) (0+p) := by
      simpa using position_in_period positive hv j
    have equal : pos ell v j = pos ell u i :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico vRegion uRegion).mp posEq
    have letter := congrArg (fun q : AddCircle p × Fin n => q.2) atJ
    exact ⟨j,Prod.ext equal letter⟩
  ext point
  exact ⟨liftMember x y hx hy same point,liftMember y x hy hx same.symm point⟩

private theorem circular_shift_congr (p : ℝ) (ell : Fin n → ℝ) (w : List (Fin n))
    (s t : ℝ) (same : (s : AddCircle p) = (t : AddCircle p)) :
    physicalCycleSupport p ell s w = physicalCycleSupport p ell t w := by
  classical
  unfold physicalCycleSupport
  congr 1
  funext i
  apply Prod.ext
  · simp only [AddCircle.coe_add,same]
  · rfl

/-- Exact nonlinear comparison of two circular literal words.
The rotation index is an actual cut of the second word and the
given physical translation has to carry that cut to the first origin. -/
theorem physicalCycleSupport_eq_iff_marked_rotation {p d : ℝ} (hp : 0 < p)
    {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a)
    (x y : List (Fin n)) (hx : len ell x = p) (hy : len ell y = p) :
    physicalCycleSupport p ell 0 x = physicalCycleSupport p ell d y ↔
      ∃ j : Fin y.length, x = y.drop j.val ++ y.take j.val ∧
        ((d + pos ell y j.val : ℝ) : AddCircle p) = 0 := by
  classical
  constructor
  · intro same
    have nonempty : 0 < x.length := by
      apply List.length_pos_iff_ne_nil.mpr
      intro eq
      simp [eq,len] at hx
      linarith
    let first : Fin x.length := ⟨0,nonempty⟩
    have anchor : (0,x[first]) ∈ physicalCycleSupport p ell 0 x := by
      unfold physicalCycleSupport
      exact Finset.mem_image.mpr ⟨first,Finset.mem_univ _,by simp [first,pos_zero]⟩
    rw [same,physicalCycleSupport] at anchor
    obtain ⟨j,_,cut⟩ := Finset.mem_image.mp anchor
    have zero := congrArg Prod.fst cut
    let y' := y.drop j.val ++ y.take j.val
    have recut : y.take j.val ++ y' = y ++ y.take j.val := by
      simp only [y',← List.append_assoc,List.take_append_drop]
    have period' : len ell y' = p := by
      have e := congrArg (len ell) (List.take_append_drop j.val y)
      simp only [y',len,List.map_append,List.sum_append] at e ⊢
      rw [add_comm,e]
      exact hy
    have phase : ((d+len ell (y.take j.val) : ℝ) : AddCircle p) = ((0 : ℝ) : AddCircle p) := by
      simpa [pos,len] using zero
    have marked := physicalCycleSupport_recut p ell d (y.take j.val) y y' hy recut
    rw [circular_shift_congr p ell y' _ _ phase] at marked
    exact ⟨j,physicalCycleSupport_anchored_unique hp positive hx period' (same.trans marked.symm),zero⟩
  · rintro ⟨j,rfl,zero⟩
    have recut : y.take j.val ++ (y.drop j.val ++ y.take j.val) = y ++ y.take j.val := by
      simp only [← List.append_assoc,List.take_append_drop]
    have marked := physicalCycleSupport_recut p ell d (y.take j.val) y
      (y.drop j.val ++ y.take j.val) hy recut
    have phase : ((d+len ell (y.take j.val) : ℝ) : AddCircle p) = ((0 : ℝ) : AddCircle p) := by
      simpa [pos,len] using zero
    rwa [circular_shift_congr p ell _ _ _ phase] at marked

/-- Repeat a whole literal block. -/
def repeatBlock {A : Type*} (w : List A) (k : ℕ) : List A :=
  (List.replicate k w).flatten

theorem repeatBlock_add {A : Type*} (w : List A) (a b : ℕ) :
    repeatBlock w (a+b) = repeatBlock w a ++ repeatBlock w b := by
  simp only [repeatBlock,List.replicate_add,List.flatten_append]

/-- If two concatenations agree in opposite orders, prefix
cancellation expresses both words as repeats of one common block. -/
theorem commuting_words_share_block {A : Type*} (x y : List A)
    (loops : x++y = y++x) :
    ∃ w : List A, ∃ a b : ℕ, x = repeatBlock w a ∧ y = repeatBlock w b := by
  by_cases emptyX : x = []
  · exact ⟨y,0,1,by simp [emptyX,repeatBlock],by simp [repeatBlock]⟩
  by_cases emptyY : y = []
  · exact ⟨x,1,0,by simp [repeatBlock],by simp [emptyY,repeatBlock]⟩
  have prefixX : x <+: x++y := ⟨y,rfl⟩
  have prefixY : y <+: x++y := ⟨x,loops.symm⟩
  rcases List.prefix_or_prefix_of_prefix prefixX prefixY with before | before
  · obtain ⟨tail,eq⟩ := before
    have size := congrArg List.length eq
    have commute : x++(x++tail)=(x++tail)++x := by rwa [eq]
    have short : x++tail=tail++x :=
      List.append_cancel_left (as := x) (by simpa only [List.append_assoc] using commute)
    have positive := List.length_pos_iff_ne_nil.mpr emptyX
    obtain ⟨w,a,b,left,right⟩ := commuting_words_share_block x tail short
    refine ⟨w,a,a+b,left,?_⟩
    rw [repeatBlock_add,← left,← right,eq]
  · obtain ⟨tail,eq⟩ := before
    have size := congrArg List.length eq
    have commute : (y++tail)++y=y++(y++tail) := by rwa [eq]
    have short : tail++y=y++tail :=
      List.append_cancel_left (as := y) (by simpa only [List.append_assoc] using commute)
    have positive := List.length_pos_iff_ne_nil.mpr emptyY
    obtain ⟨w,a,b,left,right⟩ := commuting_words_share_block tail y short
    refine ⟨w,b+a,b,?_ ,right⟩
    rw [repeatBlock_add,← left,← right,eq]
termination_by x.length+y.length
decreasing_by all_goals simp_wf; simp only [List.length_append] at size; omega

/-- A nontrivial symmetry of a labelled circular word requires a
literal repeated block. The shift is constrained by the length of
an integral number of copies of that block. -/
theorem nonzero_circular_symmetry_is_block_repetition {p d : ℝ} (hp : 0 < p)
    {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a) (x : List (Fin n))
    (width : len ell x = p) (moves : (d : AddCircle p) ≠ 0)
    (preserves : physicalCycleSupport p ell 0 x = physicalCycleSupport p ell d x) :
    ∃ w : List (Fin n), w ≠ [] ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      x = repeatBlock w (a+b) ∧ ((d+len ell (repeatBlock w a) : ℝ) : AddCircle p) = 0 := by
  obtain ⟨j,rotate,phase⟩ :=
    (physicalCycleSupport_eq_iff_marked_rotation hp positive x x width width).mp preserves
  have cut : j.val ≠ 0 := by
    intro zero
    apply moves
    simpa [zero,pos_zero] using phase
  have tail : x.drop j.val ≠ [] := by
    intro empty
    have h := congrArg List.length empty
    simp only [List.length_drop,List.length_nil] at h
    have lt := j.isLt
    omega
  have pre : x.take j.val ≠ [] := by
    intro empty
    have h := congrArg List.length empty
    simp only [List.length_take,min_eq_left j.isLt.le,List.length_nil] at h
    exact cut h
  have loops : x.take j.val ++ x.drop j.val = x.drop j.val ++ x.take j.val :=
    (List.take_append_drop j.val x).trans rotate
  obtain ⟨w,a,b,left,right⟩ := commuting_words_share_block _ _ loops
  refine ⟨w,?_ ,a,b,?_ ,?_ ,?_ ,?_⟩
  · intro empty
    exact pre (left.trans (by simp [empty,repeatBlock]))
  · by_contra! no
    have zero : a=0 := by omega
    exact pre (left.trans (by simp [zero,repeatBlock]))
  · by_contra! no
    have zero : b=0 := by omega
    exact tail (right.trans (by simp [zero,repeatBlock]))
  · rw [repeatBlock_add,← left,← right,List.take_append_drop]
  · rw [← left]
    exact phase

theorem len_repeatBlock (ell : Fin n → ℝ) (w : List (Fin n)) (q : ℕ) :
    len ell (repeatBlock w q) = (q : ℝ) * len ell w := by
  induction q with
  | zero => simp [repeatBlock,len]
  | succ q ih =>
    rw [repeatBlock_add]
    have once : repeatBlock w 1 = w := by simp [repeatBlock]
    rw [once]
    simp only [len,List.map_append,List.sum_append] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- A translation preserving one full labelled period is a rational
fraction of that period, by literal word repetition. -/
theorem circular_symmetry_is_rational_period {p d : ℝ} (hp : 0 < p)
    {ell : Fin n → ℝ} (positive : ∀ a, 0 < ell a) (x : List (Fin n))
    (width : len ell x = p)
    (same : physicalCycleSupport p ell 0 x = physicalCycleSupport p ell d x) :
    ∃ z : ℤ, ∃ q : ℕ, 0 < q ∧ (q : ℝ)*d = (z : ℝ)*p := by
  by_cases zero : (d : AddCircle p) = 0
  · obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff p).mp zero
    refine ⟨k,1,by decide,?_⟩
    simpa only [Nat.cast_one,one_mul,zsmul_eq_mul] using hk.symm
  · obtain ⟨w,_,a,b,ha,_,blocked,phase⟩ :=
      nonzero_circular_symmetry_is_block_repetition hp positive x width zero same
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff p).mp phase
    let q := a+b
    have total : p = (q : ℝ)*len ell w := by
      rw [← width,blocked,len_repeatBlock]
    rw [zsmul_eq_mul,len_repeatBlock] at hk
    refine ⟨(q : ℤ)*k-a,q,by dsimp [q]; omega,?_⟩
    push_cast
    linear_combination -(q : ℝ)*hk+(a : ℝ)*total

private theorem common_cycle_margin {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {p d : ℝ} (hp : 0 < p) (wide : |d| < p)
    {x y : List (Fin n)} (hx : len ℓ x = p) (hy : len ℓ y = p)
    (apart : ∀ (i : Fin x.length) (j : Fin y.length), x[i] = y[j] →
      pos ℓ x i ≠ d + pos ℓ y j)
    {z : AddCircle p} {b : Fin n}
    (xm : (z,b) ∈ physicalCycleSupport p ℓ 0 x) (ym : (z,b) ∈ physicalCycleSupport p ℓ d y) :
    ∃ t : ℝ, 0 ≤ t ∧ t < |d| ∧ ((min 0 d + t : ℝ) : AddCircle p) = z := by
  classical
  unfold physicalCycleSupport at xm ym
  obtain ⟨i, _, xi⟩ := Finset.mem_image.mp xm
  obtain ⟨j, _, yj⟩ := Finset.mem_image.mp ym
  have px : (pos ℓ x i : AddCircle p) = z := by simpa using congrArg Prod.fst xi
  have py : ((d + pos ℓ y j : ℝ) : AddCircle p) = z := congrArg Prod.fst yj
  have label : x[i] = y[j] := (congrArg Prod.snd xi).trans (congrArg Prod.snd yj).symm
  by_cases side : 0 ≤ d
  · rw [abs_of_nonneg side] at wide ⊢
    rw [min_eq_left side]
    exact ⟨pos ℓ x i, pos_nonneg ℓ positive x i,
      physical_cycle_match_in_margin positive hp side wide hx hy i j (apart i j label)
        (px.trans py.symm), by simpa using px⟩
  · have neg : d ≤ 0 := le_of_not_ge side
    rw [abs_of_nonpos neg] at wide ⊢
    rw [min_eq_right neg]
    have same' : (pos ℓ y j : AddCircle p) =
        ((-d + pos ℓ x i : ℝ) : AddCircle p) := by
      have equal := px.trans py.symm
      rw [AddCircle.coe_add] at equal ⊢
      rw [AddCircle.coe_neg]
      calc
        _ = -(d : AddCircle p) + ((d : AddCircle p) + (pos ℓ y j : AddCircle p)) := by abel
        _ = _ := by rw [← equal]
    have diff' : pos ℓ y j ≠ -d + pos ℓ x i := by
      intro h
      exact apart i j label (by linarith)
    exact ⟨pos ℓ y j, pos_nonneg ℓ positive y j,
      physical_cycle_match_in_margin positive hp (by linarith) wide hy hx j i diff' same', py⟩

/-- A shared circular edge can only come from a wrap. Two shared edges
cannot be separated by a forward distance greater than the margin
in both circular directions. -/
theorem shared_cycle_edges_cannot_be_far {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {p d q : ℝ} (hp : 0 < p)
    (qleft : |d| < q) (qright : q < p - |d|)
    {x y : List (Fin n)} (hx : len ℓ x = p) (hy : len ℓ y = p)
    (apart : ∀ (i : Fin x.length) (j : Fin y.length), x[i] = y[j] →
      pos ℓ x i ≠ d + pos ℓ y j)
    {z₀ z₁ : AddCircle p} {a₀ a₁ : Fin n}
    (x₀ : (z₀,a₀) ∈ physicalCycleSupport p ℓ 0 x)
    (y₀ : (z₀,a₀) ∈ physicalCycleSupport p ℓ d y)
    (x₁ : (z₁,a₁) ∈ physicalCycleSupport p ℓ 0 x)
    (y₁ : (z₁,a₁) ∈ physicalCycleSupport p ℓ d y)
    (gap : z₁ - z₀ = (q : AddCircle p)) : False := by
  have absd := abs_nonneg d
  have wide : |d| < p := by linarith
  obtain ⟨t₀, h₀, h₀', z₀eq⟩ := common_cycle_margin positive hp wide hx hy apart x₀ y₀
  obtain ⟨t₁, h₁, h₁', z₁eq⟩ := common_cycle_margin positive hp wide hx hy apart x₁ y₁
  rw [← z₁eq, ← z₀eq, ← AddCircle.coe_sub,
    show min 0 d + t₁ - (min 0 d + t₀) = t₁ - t₀ by ring] at gap
  let _ : Fact (0 < p) := ⟨hp⟩
  have a : t₁ - t₀ ∈ Set.Ico (-|d|) (-|d| + p) := ⟨by linarith, by linarith⟩
  have b : q ∈ Set.Ico (-|d|) (-|d| + p) := ⟨by linarith, by linarith⟩
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico a b).mp gap
  linarith

variable (σ : Subst n)

private theorem scaled_cycle_eq {p s t lam c : ℝ}
    (eq : (s : AddCircle p) = (t : AddCircle p)) :
    ((lam * s + c : ℝ) : AddCircle (lam * p)) =
      ((lam * t + c : ℝ) : AddCircle (lam * p)) := by
  have diff : ((s - t : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, eq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff p).mp diff
  have diff' : (((lam * s + c) - (lam * t + c) : ℝ) : AddCircle (lam * p)) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (lam * p)).mpr
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul] at hk ⊢
    linear_combination lam * hk
  rw [AddCircle.coe_sub, sub_eq_zero] at diff'
  exact diff'

private theorem same_word_occurrence {x y : List (Fin n)} (eq : x = y)
    {r : ℕ} (hx : r < x.length) (hy : r < y.length) : x[r] = y[r] := by
  subst y
  rfl

/-- A shared circular edge, if it existed, would give matching
descendants in the interior at a deeper recut. Thus all circular
edge supports of the balanced return family are disjoint. -/
theorem balanced_trap_circular_support_disjoint {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    {U V : List (Overlap n × (ℕ × ℕ))}
    (wU : σ.IndexedOverlapWalk β ℓ o U o) (wV : σ.IndexedOverlapWalk β ℓ o V o)
    (depth : U.length = V.length) (nonempty : 0 < U.length)
    {x y : List (Fin n)} (balanced : ab x = ab y)
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (wide : |o.2.2| < len ℓ x) :
    Disjoint (physicalCycleSupport (len ℓ x) ℓ 0 x)
      (physicalCycleSupport (len ℓ x) ℓ o.2.2 y) := by
  classical
  rw [Finset.disjoint_left]
  intro point xm ym
  obtain ⟨z,a⟩ := point
  simp only [physicalCycleSupport, Finset.mem_image, Finset.mem_univ, true_and] at xm ym
  obtain ⟨i, hi⟩ := xm
  obtain ⟨j, hj⟩ := ym
  have labelX : x[i] = a := congrArg Prod.snd hi
  have labelY : y[j] = a := congrArg Prod.snd hj
  let p := len ℓ x
  let d := o.2.2
  have ylen : len ℓ y = p := by
    unfold p len
    rw [sum_map_eq_ab, sum_map_eq_ab, balanced]
  have shared : (pos ℓ x i : AddCircle p) = ((d + pos ℓ y j : ℝ) : AddCircle p) := by
    have left : (pos ℓ x i : AddCircle p) = z := by
      simpa using congrArg Prod.fst hi
    exact left.trans (congrArg Prod.fst hj).symm
  let roof : ℝ := ∑ b : Fin n, ℓ b
  have roof_bound (b : Fin n) : ℓ b ≤ roof :=
    Finset.single_le_sum (fun c _ => (hℓ.1 c).le) (Finset.mem_univ b)
  have roof_pos : 0 < roof := (hℓ.1 a).trans_le (roof_bound a)
  obtain ⟨bound, hbound⟩ := pow_unbounded_of_one_lt ((2 * |d| + roof + 1) / ℓ a) hβ
  obtain ⟨R, wR, hlong⟩ := σ.long_indexed_return wU nonempty bound
  let lam := β ^ R.length
  let p' := lam * p
  let x₀ := x.flatMap (σ.iter R.length)
  let y₀ := y.flatMap (σ.iter R.length)
  let c := σ.indexedPrefixWord true R
  let e := σ.indexedPrefixWord false R
  have scalePos : 0 < lam := pow_pos (zero_lt_one.trans hβ) _
  have tall : 2 * |d| + roof + 1 < lam * ℓ a :=
    (div_lt_iff₀ (hℓ.1 a)).mp (hbound.trans_le (pow_le_pow_right₀ hβ.le hlong))
  have lenX : len ℓ x₀ = p' := len_flatMap ℓ _ _ (σ.len_iter hℓ R.length) _
  have lenY : len ℓ y₀ = p' := by
    change len ℓ (y.flatMap (σ.iter R.length)) = _
    rw [len_flatMap ℓ _ _ (σ.len_iter hℓ R.length), ylen]
  have tile_bound : ℓ a ≤ p := by
    have edge := pos_succ ℓ x i.val i.isLt
    change _ = pos ℓ x i + ℓ x[i] at edge
    rw [labelX] at edge
    have stop := pos_le_len ℓ hℓ.1 x (i.val + 1)
    have start := pos_nonneg ℓ hℓ.1 x i
    dsimp [p]
    linarith
  have wrapBound : lam * ℓ a ≤ p' := mul_le_mul_of_nonneg_left tile_bound scalePos.le
  let patch := σ.iter R.length a
  have patchLen : len ℓ patch = lam * ℓ a := σ.len_iter hℓ R.length a
  have testPos : 0 ≤ |d| + roof + 1 := by linarith [abs_nonneg d]
  have inside : |d| + roof + 1 < len ℓ patch := by
    rw [patchLen]
    linarith [abs_nonneg d]
  obtain ⟨k, _, hk, hkleft, hkright⟩ :=
    exists_tile_of_mem ℓ hℓ.1 patch (k₁ := 0) (k₂ := patch.length)
      (by simpa only [pos_zero] using testPos) (by simpa only [pos_length] using inside)
  let gap := pos ℓ patch k
  have far : |d| < gap := by
    dsimp [gap]
    rw [pos_succ ℓ patch k hk] at hkright
    linarith [roof_bound patch[k]]
  have farBack : gap < p' - |d| := by dsimp [gap]; linarith
  have first : 0 < patch.length := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨x', y', hx, hy, _, grownWidth, _, _, apart⟩ :=
    σ.extend_balanced_trap_strips hβ hℓ trap ho wU wV wR depth balanced plus minus wide (0 : Fin n → ℤ)
  have xWidth : len ℓ x' = p' := grownWidth
  have yWidth : len ℓ y' = p' := by
    have rotation := congrArg (len ℓ) (σ.indexed_return_common_recut false U V R y y' minus hy)
    simp only [physicalLen_append] at rotation
    change len ℓ e + len ℓ y' = len ℓ y₀ + len ℓ e at rotation
    linarith [lenY]
  have plusRecut := σ.indexed_return_common_recut true U V R x x' plus hx
  have minusRecut := σ.indexed_return_common_recut false U V R y y' minus hy
  have shift : d - len ℓ e = lam * d - len ℓ c := by
    have offset : d = lam * d + len ℓ e - len ℓ c := by
      dsimp [e, c, d, lam]
      rw [len_indexedPrefixWord σ hℓ, len_indexedPrefixWord σ hℓ]
      exact wR.offset_eq_prefixTranslations σ
    linarith
  have changeX : physicalCycleSupport p' ℓ 0 x' =
      physicalCycleSupport p' ℓ (-len ℓ c) x₀ := by
    have rotate := physicalCycleSupport_recut p' ℓ (-len ℓ c) c x₀ x' lenX plusRecut
    simpa using rotate
  have changeY : physicalCycleSupport p' ℓ d y' =
      physicalCycleSupport p' ℓ (lam * d - len ℓ c) y₀ := by
    have rotate := physicalCycleSupport_recut p' ℓ (d - len ℓ e) e y₀ y' lenY minusRecut
    rwa [sub_add_cancel, shift] at rotate
  let edgeAt (r : ℕ) : AddCircle p' :=
    ((lam * pos ℓ x i + pos ℓ patch r - len ℓ c : ℝ) : AddCircle p')
  have common (r : ℕ) (hr : r < patch.length) :
      (edgeAt r, patch[r]) ∈ physicalCycleSupport p' ℓ 0 x' ∧
      (edgeAt r, patch[r]) ∈ physicalCycleSupport p' ℓ d y' := by
    have hrx : r < (σ.iter R.length x[i]).length := by rwa [labelX]
    have hry : r < (σ.iter R.length y[j]).length := by rwa [labelY]
    obtain ⟨I, hI, xLabel, xPos⟩ :=
      flatMap_tile_mk ℓ (σ.iter R.length) lam (σ.len_iter hℓ R.length) x i r i.isLt hrx
    obtain ⟨J, hJ, yLabel, yPos⟩ :=
      flatMap_tile_mk ℓ (σ.iter R.length) lam (σ.len_iter hℓ R.length) y j r j.isLt hry
    have gx : σ.iter R.length x[i.val] = patch := congrArg (σ.iter R.length) labelX
    have gy : σ.iter R.length y[j.val] = patch := congrArg (σ.iter R.length) labelY
    rw [gx] at xPos
    rw [gy] at yPos
    have letterX : x₀[I] = patch[r] := xLabel.trans (same_word_occurrence gx hrx hr)
    have letterY : y₀[J] = patch[r] := yLabel.trans (same_word_occurrence gy hry hr)
    rw [changeX, changeY]
    constructor
    · unfold physicalCycleSupport
      refine Finset.mem_image.mpr ⟨⟨I,hI⟩, Finset.mem_univ _, Prod.ext ?_ letterX⟩
      change ((-len ℓ c + pos ℓ x₀ I : ℝ) : AddCircle p') = edgeAt r
      rw [show pos ℓ x₀ I = lam * pos ℓ x i + pos ℓ patch r from xPos]
      simp only [edgeAt, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_neg]
      abel
    · unfold physicalCycleSupport
      refine Finset.mem_image.mpr ⟨⟨J,hJ⟩, Finset.mem_univ _, Prod.ext ?_ letterY⟩
      change ((lam * d - len ℓ c + pos ℓ y₀ J : ℝ) : AddCircle p') = edgeAt r
      rw [show pos ℓ y₀ J = lam * pos ℓ y j + pos ℓ patch r from yPos]
      have left : lam * d - len ℓ c + (lam * pos ℓ y j + pos ℓ patch r) =
          lam * (d + pos ℓ y j) + (pos ℓ patch r - len ℓ c) := by ring
      have right : edgeAt r =
          ((lam * pos ℓ x i + (pos ℓ patch r - len ℓ c) : ℝ) : AddCircle p') :=
        congrArg (fun t : ℝ => (t : AddCircle p')) (by ring)
      rw [left, right]
      exact (scaled_cycle_eq (lam := lam) (c := pos ℓ patch r - len ℓ c) shared).symm
  have stepGap : edgeAt k - edgeAt 0 = (gap : AddCircle p') := by
    simp only [edgeAt, gap, AddCircle.coe_sub, AddCircle.coe_add, pos_zero, AddCircle.coe_zero]
    abel
  have c0 := common 0 first
  have ck := common k hk
  exact shared_cycle_edges_cannot_be_far hℓ.1 (mul_pos scalePos ((abs_nonneg _).trans_lt wide))
    far farBack xWidth yWidth apart c0.1 c0.2 ck.1 ck.2 stepGap

/-- The weighted squared difference of the two occurrence indicators
on their physical period. Each labelled start is counted once. -/
noncomputable def circularMismatchMass (p : ℝ) (ℓ : Fin n → ℝ) (d : ℝ)
    (x y : List (Fin n)) : ℝ := by
  classical
  let X := physicalCycleSupport p ℓ 0 x
  let Y := physicalCycleSupport p ℓ d y
  exact ∑ e ∈ X ∪ Y, ℓ e.2 *
    ((if e ∈ X then (1 : ℝ) else 0) - (if e ∈ Y then 1 else 0)) ^ 2

theorem cycleSupport_mass {p : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) (s : ℝ) (w : List (Fin n)) (hw : len ℓ w = p) :
    (∑ e ∈ physicalCycleSupport p ℓ s w, ℓ e.2) = p := by
  classical
  let _ : Fact (0 < p) := ⟨hp⟩
  have positioned (i : Fin w.length) : s + pos ℓ w i ∈ Set.Ico s (s + p) := by
    have loc := position_in_period positive hw i
    exact ⟨by linarith [loc.1], by linarith [loc.2]⟩
  have injective : Function.Injective (fun i : Fin w.length =>
      (((s + pos ℓ w i : ℝ) : AddCircle p), w[i])) := by
    intro i j h
    have equal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (positioned i) (positioned j)).mp
      (congrArg Prod.fst h)
    have ep : pos ℓ w i = pos ℓ w j := add_left_cancel equal
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim ((pos_strictMono ℓ positive w lt j.isLt.le).ne ep)
    · exact eq
    · exact False.elim ((pos_strictMono ℓ positive w gt i.isLt.le).ne ep.symm)
  unfold physicalCycleSupport
  rw [Finset.sum_image (fun _ _ _ _ h => injective h), ← List.sum_ofFn]
  simpa [List.ofFn_getElem_eq_map, len] using hw

/-- Complete disjointness makes the positive mismatch exactly twice
the period length, independent of the ordering of the tile labels. -/
theorem circularMismatchMass_of_disjoint {p : ℝ} (hp : 0 < p) {ℓ : Fin n → ℝ}
    (positive : ∀ a, 0 < ℓ a) {d : ℝ} {x y : List (Fin n)}
    (hx : len ℓ x = p) (hy : len ℓ y = p)
    (apart : Disjoint (physicalCycleSupport p ℓ 0 x) (physicalCycleSupport p ℓ d y)) :
    circularMismatchMass p ℓ d x y = 2 * p := by
  classical
  unfold circularMismatchMass
  dsimp only
  calc
    _ = ∑ e ∈ physicalCycleSupport p ℓ 0 x ∪ physicalCycleSupport p ℓ d y, ℓ e.2 := by
      apply Finset.sum_congr rfl
      intro e he
      rcases Finset.mem_union.mp he with inX | inY
      · have notY : e ∉ physicalCycleSupport p ℓ d y := fun inY => (Finset.disjoint_left.mp apart) inX inY
        simp [inX, notY]
      · have notX : e ∉ physicalCycleSupport p ℓ 0 x := fun inX => (Finset.disjoint_left.mp apart) inX inY
        norm_num [notX, inY]
    _ = 2 * p := by
      rw [Finset.sum_union apart, cycleSupport_mass hp positive 0 x hx,
        cycleSupport_mass hp positive d y hy]
      ring

/-- Along every common legal return, the corrected signed area obeys
the exterior action while the positive squared mismatch grows exactly
at the physical expansion rate. -/
theorem balanced_trap_recut_mass {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (trap : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    {U V R : List (Overlap n × (ℕ × ℕ))}
    (wU : σ.IndexedOverlapWalk β ℓ o U o) (wV : σ.IndexedOverlapWalk β ℓ o V o)
    (wR : σ.IndexedOverlapWalk β ℓ o R o) (depth : U.length = V.length)
    (nonempty : 0 < U.length) {x y : List (Fin n)} (balanced : ab x = ab y)
    (plus : σ.indexedPrefixWord true V = σ.indexedPrefixWord true U ++ x)
    (minus : σ.indexedPrefixWord false V = σ.indexedPrefixWord false U ++ y)
    (wide : |o.2.2| < len ℓ x) (D : Fin n → ℤ) :
    ∃ x' y' : List (Fin n),
      σ.indexedPrefixWord true (V ++ R) = σ.indexedPrefixWord true (U ++ R) ++ x' ∧
      σ.indexedPrefixWord false (V ++ R) = σ.indexedPrefixWord false (U ++ R) ++ y' ∧
      ab x' = ab y' ∧ len ℓ x' = β ^ R.length * len ℓ x ∧
      circularMismatchMass (len ℓ x') ℓ o.2.2 x' y' = 2 * (β ^ R.length * len ℓ x) ∧
      closedStripArea ((σ.mat ^ R.length) *ᵥ D + ab (σ.indexedPrefixWord false R) -
          ab (σ.indexedPrefixWord true R)) x' y' =
        σ.mat ^ R.length * closedStripArea D x y * (σ.mat ^ R.length)ᵀ := by
  obtain ⟨x', y', hx, hy, same, width, _, area, _⟩ :=
    σ.extend_balanced_trap_strips hβ hℓ trap ho wU wV wR depth balanced plus minus wide D
  have hlen : (U ++ R).length = (V ++ R).length := by simp [depth]
  have posX : 0 < len ℓ x := (abs_nonneg _).trans_lt wide
  have wide' : |o.2.2| < len ℓ x' := by
    rw [width]
    exact wide.trans_le (le_mul_of_one_le_left posX.le (one_le_pow₀ hβ.le))
  have apart := σ.balanced_trap_circular_support_disjoint hβ hℓ trap ho
    (wU.append σ wR) (wV.append σ wR) hlen
    (by rw [List.length_append]; omega) same hx hy wide'
  have hylen : len ℓ y' = len ℓ x' := by
    unfold len
    rw [sum_map_eq_ab, sum_map_eq_ab, same]
  have mass := circularMismatchMass_of_disjoint ((abs_nonneg _).trans_lt wide') hℓ.1 rfl hylen apart
  exact ⟨x', y', hx, hy, same, width, mass.trans (congrArg (2 * ·) width), area⟩

end PisotSpec.Subst

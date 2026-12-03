import Foundations.Substitutions.Dynamics.ResetBranching

/-! The anchored fork under every refinement.

Images of two words with different first letters separate within a bounded
number of tiles, for every substitution with nonzero incidence determinant.
So a fork between two occurrences of one reset state in the actual return row
is followed by a fork at every deeper level. Arms, both occurrences and both
displacements are retained. A repeated fork state satisfies an exact integer
equation between two literal words read at both occurrences. -/

namespace PisotSpec.ForkPersistence

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching

variable {n : ℕ}

def countMat (X : Fin n → List (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i b => ((X b).count i : ℤ)

/-- Bounded separation. No unit, Parry or alphabet-size hypothesis. -/
theorem separation (T : ℕ) : ∀ X : Fin n → List (Fin n), (countMat X).det ≠ 0 →
    ∑ b, (X b).length ≤ T → ∀ (a c : Fin n) (s t : List (Fin n)) (K : ℕ), a ≠ c → T*(T+1) < K →
      K ≤ ((a::s).flatMap X).length → K ≤ ((c::t).flatMap X).length →
      ((a::s).flatMap X).take K ≠ ((c::t).flatMap X).take K := by
  classical
  induction T with
  | zero =>
    intro X _ total a c s t K _ big len _ _
    have zero (b : Fin n) : X b = [] := by
      have := (Finset.single_le_sum (f := fun b => (X b).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans total
      exact List.length_eq_zero_iff.mp (by omega)
    have : ((a::s).flatMap X).length = 0 := by
      simp [List.length_flatMap, zero]
    omega
  | succ T ih =>
    intro X det total a c s t K ne big len len' eq
    have each (b : Fin n) : (X b).length ≤ T+1 :=
      (Finset.single_le_sum (f := fun b => (X b).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans total
    wlog short : (X a).length ≤ (X c).length generalizing a c s t
    · exact this c a t s ne.symm len' len eq.symm (by omega)
    have KT : T+1 ≤ K := by nlinarith
    have pre (b : Fin n) (u : List (Fin n)) : ((b::u).flatMap X).take K =
        X b ++ (u.flatMap X).take (K - (X b).length) := by
      rw [List.flatMap_cons, List.take_append, List.take_of_length_le ((each b).trans KT)]
    obtain ⟨r,hr⟩ : ∃ r, X c = X a ++ r := by
      refine ⟨(X c).drop (X a).length,?_⟩
      have h := congrArg (List.take (X a).length) eq
      rw [pre, pre, List.take_left, List.take_append_of_le_length short] at h
      conv_lhs => rw [← List.take_append_drop (X a).length (X c)]
      rw [← h]
    have aPos : 0 < (X a).length := by
      by_contra! z
      apply det
      apply Matrix.det_eq_zero_of_column_eq_zero a
      intro i
      have : X a = [] := List.length_eq_zero_iff.mp (by omega)
      simp [countMat, this]
    let Y : Fin n → List (Fin n) := Function.update X c r
    have Yc : Y c = r := Function.update_self _ _ _
    have Yo (b) (h : b ≠ c) : Y b = X b := Function.update_of_ne h _ _
    have detY : (countMat Y).det ≠ 0 := by
      have e : countMat Y = (countMat X).updateCol c (fun k => countMat X k c + (-1:ℤ) • countMat X k a) := by
        ext i b
        by_cases h : b = c
        · subst h
          rw [Matrix.updateCol_self]
          simp only [countMat, Matrix.of_apply, Yc, hr, List.count_append]
          push_cast
          ring
        · rw [Matrix.updateCol_ne h]
          simp only [countMat, Matrix.of_apply, Yo b h]
      rw [e, Matrix.det_updateCol_add_smul_self _ ne.symm]
      exact det
    have totalY : ∑ b, (Y b).length ≤ T := by
      have e₁ := Finset.add_sum_erase Finset.univ (fun b => (Y b).length) (Finset.mem_univ c)
      have e₂ := Finset.add_sum_erase Finset.univ (fun b => (X b).length) (Finset.mem_univ c)
      have e₃ : ∑ b ∈ Finset.univ.erase c, (Y b).length = ∑ b ∈ Finset.univ.erase c, (X b).length :=
        Finset.sum_congr rfl fun b hb => by rw [Yo b (Finset.ne_of_mem_erase hb)]
      have e₄ := congrArg List.length hr
      rw [List.length_append] at e₄
      simp only [Yc] at e₁
      omega
    let ρ : Fin n → List (Fin n) := fun b => if b = c then [a,c] else [b]
    have re (u : List (Fin n)) : (u.flatMap ρ).flatMap Y = u.flatMap X := by
      induction u with
      | nil => rfl
      | cons b u ihu =>
        rw [List.flatMap_cons, List.flatMap_append, ihu, List.flatMap_cons]
        congr 1
        by_cases h : b = c
        · subst h; simp [ρ, Yc, Yo a ne, hr]
        · simp [ρ, h, Yo b h]
    have tailEq : (s.flatMap X).take (K-(X a).length) =
        ((c::t.flatMap ρ).flatMap Y).take (K-(X a).length) := by
      rw [pre, pre, hr, List.append_assoc] at eq
      have h := List.append_cancel_left eq
      rw [h, List.flatMap_cons, re, Yc]
      have rl : r.length ≤ K - (X a).length := by
        have e₄ := congrArg List.length hr
        rw [List.length_append] at e₄
        have := each c
        omega
      rw [List.take_append, List.take_of_length_le rl, List.length_append]
      congr 2
      omega
    have lenS : K - (X a).length ≤ (s.flatMap X).length := by
      rw [List.flatMap_cons, List.length_append] at len; omega
    have lenT : K - (X a).length ≤ ((c::t.flatMap ρ).flatMap Y).length := by
      rw [List.flatMap_cons, re, Yc]
      rw [List.flatMap_cons, hr, List.length_append, List.length_append] at len'
      rw [List.length_append]
      omega
    have big' : T*(T+1) < K - (X a).length := by
      have := each a
      have : T*(T+1) + (T+1) < K := by nlinarith
      omega
    rw [← re s] at tailEq lenS
    cases hs : s.flatMap ρ with
    | nil => rw [hs] at lenS; simp at lenS; omega
    | cons b u =>
      have bc : b ≠ c := by
        cases s with
        | nil => simp at hs
        | cons x s =>
          rw [List.flatMap_cons] at hs
          by_cases h : x = c
          · simp only [ρ, h, if_true, List.cons_append, List.cons.injEq] at hs
            rw [← hs.1]; exact ne
          · simp only [ρ, h, if_false, List.cons_append, List.cons.injEq] at hs
            rw [← hs.1]; exact h
      rw [hs] at tailEq lenS
      exact ih Y detY totalY b c u _ _ bc big' lenS lenT tailEq

/-- Two words with different prefixes of length `K` split at a first letter. -/
theorem first_difference (K : ℕ) : ∀ w w' : List (Fin n), K ≤ w.length → K ≤ w'.length →
    w.take K ≠ w'.take K → ∃ h c r c' r', w = h ++ c::r ∧ w' = h ++ c'::r' ∧ c ≠ c' ∧ h.length < K := by
  induction K with
  | zero => intro w w' _ _ h; simp at h
  | succ K ih =>
    intro w w' l l' ne
    cases w with
    | nil => simp at l
    | cons c w =>
      cases w' with
      | nil => simp at l'
      | cons c' w' =>
        by_cases e : c = c'
        · subst e
          obtain ⟨h,d,r,d',r',e₁,e₂,e₃,e₄⟩ := ih w w' (by simpa using l) (by simpa using l')
            (by intro h; apply ne; simp [h])
          exact ⟨c::h,d,r,d',r',by simp [e₁],by simp [e₂],e₃,by simpa using e₄⟩
        · exact ⟨[],c,w,c',w',rfl,rfl,e,by simp⟩

/-- The same statement for one literal substitution level. -/
theorem image_split (sigma : Subst n) (det : sigma.mat.det ≠ 0) :
    ∃ K, ∀ (a c : Fin n) (s t : List (Fin n)), a ≠ c →
      K ≤ ((a::s).flatMap (sigma.iter 1)).length → K ≤ ((c::t).flatMap (sigma.iter 1)).length →
      ∃ h d r d' r', (a::s).flatMap (sigma.iter 1) = h ++ d::r ∧
        (c::t).flatMap (sigma.iter 1) = h ++ d'::r' ∧ d ≠ d' ∧ h.length < K := by
  have one (a : Fin n) : sigma.iter 1 a = sigma.img a := by simp [Subst.iter]
  have det' : (countMat (sigma.iter 1)).det ≠ 0 := by
    have e : countMat (sigma.iter 1) = sigma.mat := by
      ext i b; simp only [countMat, Matrix.of_apply, one]; rfl
    rw [e]; exact det
  obtain ⟨T,hT⟩ : ∃ T, ∑ b, (sigma.iter 1 b).length = T := ⟨_,rfl⟩
  exact ⟨T*(T+1)+1,fun a c s t ne l l' => first_difference _ _ _ l l'
    (separation T _ det' hT.le a c s t _ ne (Nat.lt_succ_self _) l l')⟩

/-- A placed tail of one literal strand. -/
def Strand (sigma : Subst n) (m : ℕ) (X : Tile n) (x : Fin n → ℤ) (w : List (Fin n)) : Prop :=
  ∃ i, i ≤ (sigma.iter m X.1).length ∧ x = (sigma.mat^m) *ᵥ X.2 + cut (sigma.iter m X.1) i ∧
    w = (sigma.iter m X.1).drop i

theorem Strand.move {sigma : Subst n} {m : ℕ} {X : Tile n} {x : Fin n → ℤ} {h w : List (Fin n)}
    (S : Strand sigma m X x (h++w)) : Strand sigma m X (x + ab h) w := by
  obtain ⟨i,hi,rfl,e⟩ := S
  have l := congrArg List.length e
  rw [List.length_append, List.length_drop] at l
  refine ⟨i+h.length,by omega,?_,?_⟩
  · unfold cut
    have t : (sigma.iter m X.1).take (i+h.length) = (sigma.iter m X.1).take i ++ h := by
      rw [List.take_add, ← e, List.take_left]
    rw [t, ab_append, add_assoc]
  · rw [← List.drop_drop, ← e, List.drop_left]

theorem Strand.refine {sigma : Subst n} {m : ℕ} {X : Tile n} {x : Fin n → ℤ} {w : List (Fin n)}
    (k : ℕ) (S : Strand sigma m X x w) :
    Strand sigma (m+k) X ((sigma.mat^k) *ᵥ x) (w.flatMap (sigma.iter k)) := by
  obtain ⟨i,hi,rfl,rfl⟩ := S
  have whole : sigma.iter (m+k) X.1 = ((sigma.iter m X.1).take i).flatMap (sigma.iter k) ++
      ((sigma.iter m X.1).drop i).flatMap (sigma.iter k) := by
    rw [← List.flatMap_append, List.take_append_drop, sigma.iter_add]
  refine ⟨(((sigma.iter m X.1).take i).flatMap (sigma.iter k)).length,?_,?_,?_⟩
  · rw [whole, List.length_append]; omega
  · unfold cut
    rw [whole, List.take_left, ab_flatMap_iter, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_add,
      add_comm k m]
  · rw [whole, List.drop_left]

theorem Strand.tile {sigma : Subst n} {m : ℕ} {X : Tile n} {x : Fin n → ℤ} {a : Fin n}
    {w : List (Fin n)} (S : Strand sigma m X x (a::w)) : Below sigma m X (a,x) := by
  obtain ⟨i,hi,rfl,e⟩ := S
  have l := congrArg List.length e
  rw [List.length_cons, List.length_drop] at l
  have il : i < (sigma.iter m X.1).length := by omega
  refine ⟨i,il,?_⟩
  rw [List.drop_eq_getElem_cons il] at e
  rw [(List.cons.inj e).1]

theorem strand_of_tile {sigma : Subst n} {m : ℕ} {X A : Tile n} (h : Below sigma m X A) :
    ∃ w, Strand sigma m X A.2 (A.1::w) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨_,i,hi.le,rfl,(List.drop_eq_getElem_cons hi).symm⟩

theorem Strand.end_pos {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) {m : ℕ} {X : Tile n} {x : Fin n → ℤ} {w : List (Fin n)}
    (S : Strand sigma m X x w) : observedLength ell x + len ell w = beta^m * rgt ell X := by
  obtain ⟨i,hi,rfl,rfl⟩ := S
  have l := sigma.len_iter lengths m X.1
  have split : len ell (sigma.iter m X.1) = len ell ((sigma.iter m X.1).take i) +
      len ell ((sigma.iter m X.1).drop i) := by
    conv_lhs => rw [← List.take_append_drop i (sigma.iter m X.1)]
    simp [len]
  rw [length_add, length_pow lengths, ← pos_cut]
  change _ + len ell ((sigma.iter m X.1).take i) + _ = _
  simp only [rgt]
  linarith

theorem len_ab (ell : Fin n → ℝ) (w : List (Fin n)) : len ell w = observedLength ell (ab w) := by
  have := pos_cut ell w w.length
  rw [pos_length] at this
  rw [cut, List.take_length] at this
  exact this

theorem pos_all (ell : Fin n → ℝ) (w : List (Fin n)) : pos ell w w.length = len ell w := pos_length ell w

theorem len_le (ell : Fin n → ℝ) (roof : ℝ) (cap : ∀ a, ell a ≤ roof) (w : List (Fin n)) :
    len ell w ≤ w.length * roof := by
  induction w with
  | nil => simp [len]
  | cons a w ih =>
    simp only [len, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    linarith [cap a]

/-- Both occurrences of one reset state. `τ,υ` are the remaining literal words of
the two arms at the first occurrence, `τ',υ'` at the second; the second one is
displaced by `v` from the first on both arms. -/
structure Rec (n : ℕ) where
  x : Fin n → ℤ
  y : Fin n → ℤ
  v : Fin n → ℤ
  τ : List (Fin n)
  υ : List (Fin n)
  τ' : List (Fin n)
  υ' : List (Fin n)

def Rec.swap (r : Rec n) : Rec n := ⟨r.y,r.x,r.v,r.υ,r.τ,r.υ',r.τ'⟩

/-- The first arm advances: its two next letters differ, while the second arm
has the same tile strictly over the reset at both occurrences. -/
def Adv (sigma : Subst n) (ell : Fin n → ℝ) (m : ℕ) (X Y X' Y' : Tile n) (r : Rec n) : Prop :=
  Strand sigma m X r.x r.τ ∧ Strand sigma m Y r.y r.υ ∧ Strand sigma m X' (r.x+r.v) r.τ' ∧
  Strand sigma m Y' (r.y+r.v) r.υ' ∧ ∃ a s a' s' b u u', r.τ = a::s ∧ r.τ' = a'::s' ∧ a ≠ a' ∧
    r.υ = b::u ∧ r.υ' = b::u' ∧ observedLength ell r.y < observedLength ell r.x ∧
    observedLength ell r.x < observedLength ell r.y + ell b

/-- Exact refinement: the new cuts are the inflated old cuts plus literal words
`U,U'` that are common prefixes of the images at both occurrences. -/
def Link (sigma : Subst n) (k : ℕ) (r r₁ : Rec n) : Prop :=
  r₁.v = (sigma.mat^k) *ᵥ r.v ∧ ∃ U U', r₁.x = (sigma.mat^k) *ᵥ r.x + ab U ∧
    r₁.y = (sigma.mat^k) *ᵥ r.y + ab U' ∧
    r.τ.flatMap (sigma.iter k) = U ++ r₁.τ ∧ r.τ'.flatMap (sigma.iter k) = U ++ r₁.τ' ∧
    r.υ.flatMap (sigma.iter k) = U' ++ r₁.υ ∧ r.υ'.flatMap (sigma.iter k) = U' ++ r₁.υ'

theorem Link.swap {sigma : Subst n} {k : ℕ} {r r₁ : Rec n} (h : Link sigma k r r₁) :
    Link sigma k r.swap r₁.swap := by
  obtain ⟨a,U,U',b,c,d,e,f,g⟩ := h
  exact ⟨a,U',U,c,b,f,g,d,e⟩

theorem link_refl (sigma : Subst n) (r : Rec n) : Link sigma 0 r r := by
  have one (w : List (Fin n)) : w.flatMap (sigma.iter 0) = w := by
    simp [Subst.iter]
  exact ⟨by simp,[],[],by simp [ab_nil],by simp [ab_nil],by rw [one]; rfl,by rw [one]; rfl,
    by rw [one]; rfl,by rw [one]; rfl⟩

theorem Link.trans {sigma : Subst n} {k l : ℕ} {r r₁ r₂ : Rec n} (h : Link sigma k r r₁)
    (g : Link sigma l r₁ r₂) : Link sigma (k+l) r r₂ := by
  obtain ⟨a,U,U',b,c,d,e,f,i⟩ := h
  obtain ⟨a',Z,Z',b',c',d',e',f',i'⟩ := g
  have pw (D : Fin n → ℤ) : (sigma.mat^(k+l)) *ᵥ D = (sigma.mat^l) *ᵥ ((sigma.mat^k) *ᵥ D) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, add_comm]
  have word (w : List (Fin n)) : w.flatMap (sigma.iter (k+l)) = (w.flatMap (sigma.iter k)).flatMap (sigma.iter l) := by
    rw [List.flatMap_assoc]
    congr 1
    funext a
    exact sigma.iter_add k l a
  refine ⟨by rw [a', a, pw],U.flatMap (sigma.iter l) ++ Z,U'.flatMap (sigma.iter l) ++ Z',?_,?_,?_,?_,?_,?_⟩
  · rw [b', b, pw, Matrix.mulVec_add, ab_append, ab_flatMap_iter, add_assoc]
  · rw [c', c, pw, Matrix.mulVec_add, ab_append, ab_flatMap_iter, add_assoc]
  · rw [word, d, List.flatMap_append, d', List.append_assoc]
  · rw [word, e, List.flatMap_append, e', List.append_assoc]
  · rw [word, f, List.flatMap_append, f', List.append_assoc]
  · rw [word, i, List.flatMap_append, i', List.append_assoc]

/-- Residual update through any literal subblocks `h,h'` of the advancing arm and
`g,g'` of the retained arm: the two displacements to the retained arm differ
exactly by the difference of the emitted counts. At a common cut of the two
continuations, with the same retained block, the displacements are equal. -/
theorem residual_update (r : Rec n) (h h' g g' : List (Fin n)) :
    ((r.y+r.v+ab g') - (r.x+r.v+ab h')) - ((r.y+ab g) - (r.x+ab h)) =
      (ab g' - ab g) - (ab h' - ab h) := by
  abel

section Step

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} {lo hi : ℝ} {S : Finset (Tile n)}

theorem link_strands {m k : ℕ} {X X' : Tile n} {x v : Fin n → ℤ} {w w' h s s' : List (Fin n)}
    (A : Strand sigma m X x w) (A' : Strand sigma m X' (x+v) w')
    (e : w.flatMap (sigma.iter k) = h ++ s) (e' : w'.flatMap (sigma.iter k) = h ++ s') :
    Strand sigma (m+k) X ((sigma.mat^k) *ᵥ x + ab h) s ∧
      Strand sigma (m+k) X' ((sigma.mat^k) *ᵥ x + ab h + (sigma.mat^k) *ᵥ v) s' := by
  have a := A.refine k
  have a' := A'.refine k
  rw [e] at a
  rw [e'] at a'
  refine ⟨a.move,?_⟩
  have := a'.move
  rw [Matrix.mulVec_add] at this
  have c : (sigma.mat^k) *ᵥ x + (sigma.mat^k) *ᵥ v + ab h =
      (sigma.mat^k) *ᵥ x + ab h + (sigma.mat^k) *ᵥ v := by abel
  rwa [c] at this

set_option maxHeartbeats 2000000 in
/-- A fork is followed by a fork one level deeper, within `K` tiles of the old
reset. Arms and both occurrences are kept; the advancing arm may change. -/
theorem adv_step (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) (roof : ℝ) (cap : ∀ a, ell a ≤ roof)
    (K : ℕ) (split : ∀ (a c : Fin n) (s t : List (Fin n)), a ≠ c →
      K ≤ ((a::s).flatMap (sigma.iter 1)).length → K ≤ ((c::t).flatMap (sigma.iter 1)).length →
      ∃ h d r d' r', (a::s).flatMap (sigma.iter 1) = h ++ d::r ∧
        (c::t).flatMap (sigma.iter 1) = h ++ d'::r' ∧ d ≠ d' ∧ h.length < K)
    {m : ℕ} {X Y X' Y' : Tile n} (hX : X ∈ S) (hY : Y ∈ S) (hX' : X' ∈ S) (hY' : Y' ∈ S)
    (ne : X ≠ Y) {r : Rec n} (A : Adv sigma ell m X Y X' Y' r) {ρ : ℝ}
    (low : beta^m*lo < observedLength ell r.x) (top : observedLength ell r.x + ρ ≤ beta^m*hi)
    (top' : observedLength ell r.x + observedLength ell r.v + ρ ≤ beta^m*hi)
    (far : (K+1)*roof < beta*ρ) :
    ∃ r₁, Link sigma 1 r r₁ ∧
      ((Adv sigma ell (m+1) X Y X' Y' r₁ ∧ beta*observedLength ell r.x ≤ observedLength ell r₁.x ∧
          observedLength ell r₁.x ≤ beta*observedLength ell r.x + K*roof) ∨
        (Adv sigma ell (m+1) Y X Y' X' r₁.swap ∧ beta*observedLength ell r.x ≤ observedLength ell r₁.y ∧
          observedLength ell r₁.y ≤ beta*observedLength ell r.x + K*roof)) := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨x,y,v,τ,υ,τ',υ'⟩ := r
  obtain ⟨SX,SY,SX',SY',a,s,a',s',b,u,u',eτ,eτ',aa',eυ,eυ',yx,xy⟩ := A
  simp only at SX SY SX' SY' eτ eτ' eυ eυ' yx xy low top top' ⊢
  have roof0 : 0 < roof := (lengths.1 a).trans_le (cap a)
  have pb := pow_pos hb m
  have inl (E : Fin n → ℤ) : observedLength ell ((sigma.mat^1) *ᵥ E) = beta * observedLength ell E := by
    rw [length_pow lengths, pow_one]
  obtain ⟨w,hw⟩ : ∃ w, τ.flatMap (sigma.iter 1) = w := ⟨_,rfl⟩
  obtain ⟨w',hw'⟩ : ∃ w, τ'.flatMap (sigma.iter 1) = w := ⟨_,rfl⟩
  obtain ⟨z,hz⟩ : ∃ w, υ.flatMap (sigma.iter 1) = w := ⟨_,rfl⟩
  obtain ⟨z',hz'⟩ : ∃ w, υ'.flatMap (sigma.iter 1) = w := ⟨_,rfl⟩
  have endw := (SX.refine 1).end_pos lengths
  have endw' := (SX'.refine 1).end_pos lengths
  have endz := (SY.refine 1).end_pos lengths
  have endz' := (SY'.refine 1).end_pos lengths
  rw [hw, inl] at endw
  rw [hw', inl, length_add] at endw'
  rw [hz, inl] at endz
  rw [hz', inl, length_add] at endz'
  have pm : beta^(m+1) = beta*beta^m := pow_succ' _ _
  have reach (Z : Tile n) (hZ : Z ∈ S) : beta*(beta^m*hi) ≤ beta^(m+1) * rgt ell Z := by
    rw [pm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.inside Z hZ).2 pb.le) hb.le
  have rX := reach X hX
  have rX' := reach X' hX'
  have rY := reach Y hY
  have rY' := reach Y' hY'
  have top₁ := mul_le_mul_of_nonneg_left top hb.le
  have top₁' := mul_le_mul_of_nonneg_left top' hb.le
  have low₁ := mul_lt_mul_of_pos_left low hb
  have count (w : List (Fin n)) (h : (K:ℝ)*roof ≤ len ell w) : K ≤ w.length := by
    by_contra! lt
    have := len_le ell roof cap w
    have : (w.length:ℝ)*roof < K*roof := mul_lt_mul_of_pos_right (by exact_mod_cast lt) roof0
    linarith
  obtain ⟨h,d,t,d',t',ew,ew',dd',hK⟩ := split a a' s s' aa'
    (count _ (by rw [← eτ, hw]; nlinarith)) (count _ (by rw [← eτ', hw']; nlinarith))
  rw [← eτ, hw] at ew
  rw [← eτ', hw'] at ew'
  have hlen : len ell h ≤ K*roof := (len_le ell roof cap h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hK.le) roof0.le)
  have h0 : 0 ≤ len ell h := by
    rw [← pos_all]; exact pos_nonneg ell lengths.1 h _
  obtain ⟨f,hf⟩ : ∃ f, f = beta*observedLength ell x + len ell h := ⟨_,rfl⟩
  have flo : beta*observedLength ell x ≤ f := by linarith
  have fhi : f ≤ beta*observedLength ell x + K*roof := by linarith
  have fin₁ : f < beta*(beta^m*hi) := by nlinarith
  have fin₂ : f + beta*observedLength ell v < beta*(beta^m*hi) := by nlinarith
  have wpos (w : List (Fin n)) (i : ℕ) : observedLength ell (ab (w.take i)) = pos ell w i :=
    (pos_cut ell w i).symm
  -- no common cut
  have seam (A B : Tile n) (hA : Below sigma (m+1) X A) (hB : Below sigma (m+1) Y B)
      (p : beta*observedLength ell x ≤ lft ell A) (p' : lft ell A ≤ f) : lft ell A ≠ lft ell B := by
    intro e
    refine F.free X hX Y hY ne (m+1) A B hA hB (by rw [pm, mul_assoc]; linarith)
      (by rw [pm, mul_assoc]; linarith) ?_ trivial
    simp only [lft] at e
    exact sub_eq_zero.mp (faithful _ (by rw [length_sub, e, sub_self]))
  have tz : f - beta*observedLength ell y < pos ell z z.length := by rw [pos_all]; linarith
  have bz : 0 ≤ f - beta*observedLength ell y := by
    have := mul_lt_mul_of_pos_left yx hb
    linarith
  obtain ⟨q,_,qz,q₁,q₂⟩ := exists_tile_of_mem ell lengths.1 z (k₁ := 0) (by rw [pos_zero]; exact bz) tz
  have tz' : f - beta*observedLength ell y < pos ell z' z'.length := by rw [pos_all]; linarith
  by_cases agree : z.take (q+1) = z'.take (q+1) ∧ q+1 ≤ z'.length
  · -- the same arm advances again
    obtain ⟨same,qz'⟩ := agree
    have ez : z = z.take q ++ z[q] :: z.drop (q+1) := by
      rw [← List.drop_eq_getElem_cons qz, List.take_append_drop]
    have ez' : z' = z.take q ++ z[q] :: z'.drop (q+1) := by
      have e := (List.take_append_drop (q+1) z').symm
      rw [← same, List.take_succ_eq_append_getElem qz, List.append_assoc, List.singleton_append] at e
      exact e
    obtain ⟨sx,sx'⟩ := link_strands (k := 1) SX SX' (hw.trans ew) (hw'.trans ew')
    obtain ⟨sy,sy'⟩ := link_strands (k := 1) SY SY' (hz.trans ez) (hz'.trans ez')
    have lx : observedLength ell ((sigma.mat^1) *ᵥ x + ab h) = f := by
      rw [length_add, inl, ← len_ab, hf]
    have ly : observedLength ell ((sigma.mat^1) *ᵥ y + ab (z.take q)) =
        beta*observedLength ell y + pos ell z q := by rw [length_add, inl, wpos]
    have strict := seam _ _ sx.tile sy.tile (by simp only [lft]; rw [lx]; exact flo)
      (by simp only [lft]; rw [lx])
    simp only [lft] at strict
    rw [pos_succ ell z q qz] at q₂
    refine ⟨⟨_,_,_,d::t,z[q]::z.drop (q+1),d'::t',z[q]::z'.drop (q+1)⟩,
      ⟨rfl,h,z.take q,rfl,rfl,hw.trans ew,hw'.trans ew',hz.trans ez,hz'.trans ez'⟩,
      Or.inl ⟨⟨sx,sy,sx',sy',d,t,d',t',z[q],_,_,rfl,rfl,dd',rfl,rfl,?_,?_⟩,?_,?_⟩⟩
    · simp only
      rw [lx, ly] at strict ⊢
      exact lt_of_le_of_ne (by linarith) (Ne.symm strict)
    · simp only
      rw [lx, ly]; linarith
    · simp only
      rw [lx]; exact flo
    · simp only
      rw [lx]; exact fhi
  · -- the retained arm splits first
    obtain ⟨g,c,k,c',k',ez,ez',cc',gq⟩ : ∃ g c k c' k', z = g ++ c::k ∧ z' = g ++ c'::k' ∧ c ≠ c' ∧
        g.length < q+1 := by
      by_cases l : q+1 ≤ z'.length
      · exact first_difference (q+1) z z' qz l fun e => agree ⟨e,l⟩
      · by_cases e : z.take z'.length = z'.take z'.length
        · exfalso
          have : len ell z' = pos ell z z'.length := by
            rw [List.take_length] at e
            conv_lhs => rw [← e]
            rw [len_ab, wpos]
          have m₁ := pos_mono ell lengths.1 z (show z'.length ≤ q by omega)
          rw [pos_all, this] at tz'
          linarith
        · obtain ⟨g,c,k,c',k',e₁,e₂,e₃,e₄⟩ := first_difference z'.length z z' (by omega) le_rfl e
          exact ⟨g,c,k,c',k',e₁,e₂,e₃,by omega⟩
    have blk : (sigma.iter 1 b).length ≤ g.length := by
      by_contra! lt
      apply cc'
      have g₁ : z[g.length]? = some c := by rw [ez]; simp
      have g₂ : z'[g.length]? = some c' := by rw [ez']; simp
      rw [← hz, eυ, List.flatMap_cons, List.getElem?_append_left lt] at g₁
      rw [← hz', eυ', List.flatMap_cons, List.getElem?_append_left lt] at g₂
      rw [g₁] at g₂
      exact Option.some.inj g₂
    have glen : len ell g = pos ell z g.length := by
      rw [len_ab, ← wpos]; congr 2; rw [ez, List.take_left]
    have gb : beta*ell b ≤ len ell g := by
      have m₁ := pos_mono ell lengths.1 z blk
      have e : pos ell z (sigma.iter 1 b).length = beta*ell b := by
        rw [← wpos, ← hz, eυ, List.flatMap_cons, List.take_left, ← len_ab]
        have := sigma.len_iter lengths 1 b
        rw [pow_one] at this
        exact this
      rw [glen]; linarith
    have gf : len ell g ≤ f - beta*observedLength ell y := by
      rw [glen]
      exact (pos_mono ell lengths.1 z (show g.length ≤ q by omega)).trans q₁
    obtain ⟨sy,sy'⟩ := link_strands (k := 1) SY SY' (hz.trans ez) (hz'.trans ez')
    have ly : observedLength ell ((sigma.mat^1) *ᵥ y + ab g) = beta*observedLength ell y + len ell g := by
      rw [length_add, inl, ← len_ab]
    obtain ⟨f₁,hf₁⟩ : ∃ f₁, f₁ = beta*observedLength ell y + len ell g := ⟨_,rfl⟩
    have f₁lo : beta*observedLength ell x < f₁ := by
      have := mul_lt_mul_of_pos_left xy hb
      linarith
    obtain ⟨sx₀,_⟩ := link_strands (k := 1) SX SX' (hw.trans ew) (hw'.trans ew')
    have lx₀ : observedLength ell ((sigma.mat^1) *ᵥ x + ab h) = f := by
      rw [length_add, inl, ← len_ab, hf]
    have f₁f : f₁ < f := by
      have := seam _ _ sx₀.tile sy.tile (by simp only [lft]; rw [lx₀]; exact flo)
        (by simp only [lft]; rw [lx₀])
      simp only [lft] at this
      rw [lx₀, ly] at this
      exact lt_of_le_of_ne (by linarith) (by rw [hf₁]; exact Ne.symm this)
    obtain ⟨p,_,ph,p₁,p₂⟩ := exists_tile_of_mem ell lengths.1 h (k₁ := 0) (k₂ := h.length)
      (t := f₁ - beta*observedLength ell x) (by rw [pos_zero]; linarith) (by rw [pos_all]; linarith)
    have eh : h = h.take p ++ h[p] :: h.drop (p+1) := by
      rw [← List.drop_eq_getElem_cons ph, List.take_append_drop]
    have e₁ : w = h.take p ++ h[p] :: (h.drop (p+1) ++ d::t) := by
      rw [ew]
      calc
        h ++ d::t = (h.take p ++ h[p] :: h.drop (p+1)) ++ d::t := congrArg (fun l => l ++ d::t) eh
        _ = _ := by rw [List.append_assoc, List.cons_append]
    have e₁' : w' = h.take p ++ h[p] :: (h.drop (p+1) ++ d'::t') := by
      rw [ew']
      calc
        h ++ d'::t' = (h.take p ++ h[p] :: h.drop (p+1)) ++ d'::t' := congrArg (fun l => l ++ d'::t') eh
        _ = _ := by rw [List.append_assoc, List.cons_append]
    obtain ⟨sx,sx'⟩ := link_strands (k := 1) SX SX' (hw.trans e₁) (hw'.trans e₁')
    have lx : observedLength ell ((sigma.mat^1) *ᵥ x + ab (h.take p)) =
        beta*observedLength ell x + pos ell h p := by rw [length_add, inl, wpos]
    have strict := seam _ _ sx.tile sy.tile (by
        simp only [lft]; rw [lx]; linarith [pos_nonneg ell lengths.1 h p])
      (by simp only [lft]; rw [lx]; linarith)
    simp only [lft] at strict
    rw [lx, ly] at strict
    rw [pos_succ ell h p ph] at p₂
    refine ⟨⟨_,_,_,h[p]::(h.drop (p+1) ++ d::t),c::k,h[p]::(h.drop (p+1) ++ d'::t'),c'::k'⟩,
      ⟨rfl,h.take p,g,rfl,rfl,hw.trans e₁,hw'.trans e₁',hz.trans ez,hz'.trans ez'⟩,
      Or.inr ⟨⟨sy,sx,sy',sx',c,k,c',k',h[p],_,_,rfl,rfl,cc',rfl,rfl,?_,?_⟩,?_,?_⟩⟩
    · simp only [Rec.swap]
      rw [lx, ly]
      exact lt_of_le_of_ne (by linarith) strict
    · simp only [Rec.swap]
      rw [lx, ly]; linarith
    · simp only
      rw [ly]; linarith
    · simp only
      rw [ly]; linarith

end Step

section Chain

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Time of the reset. -/
noncomputable def ev (ell : Fin n → ℝ) (r : Rec n) : ℝ :=
  max (observedLength ell r.x) (observedLength ell r.y)

/-- A fork of either arm, with room `ρ` left at both occurrences. -/
def Fork (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (lo hi ρ : ℝ) (X Y X' Y' : Tile n)
    (m : ℕ) (r : Rec n) : Prop :=
  (Adv sigma ell m X Y X' Y' r ∨ Adv sigma ell m Y X Y' X' r.swap) ∧ beta^m*lo < ev ell r ∧
    ev ell r + ρ ≤ beta^m*hi ∧ ev ell r + observedLength ell r.v + ρ ≤ beta^m*hi ∧
    beta^m*lo < ev ell r + observedLength ell r.v

theorem Adv.lt {m : ℕ} {X Y X' Y' : Tile n} {r : Rec n} (A : Adv sigma ell m X Y X' Y' r) :
    observedLength ell r.y < observedLength ell r.x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := A
  exact h

set_option maxHeartbeats 1000000 in
theorem fork_step (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) (roof : ℝ) (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 < roof)
    (K : ℕ) (split : ∀ (a c : Fin n) (s t : List (Fin n)), a ≠ c →
      K ≤ ((a::s).flatMap (sigma.iter 1)).length → K ≤ ((c::t).flatMap (sigma.iter 1)).length →
      ∃ h d r d' r', (a::s).flatMap (sigma.iter 1) = h ++ d::r ∧
        (c::t).flatMap (sigma.iter 1) = h ++ d'::r' ∧ d ≠ d' ∧ h.length < K)
    {m : ℕ} {X Y X' Y' : Tile n} (hX : X ∈ S) (hY : Y ∈ S) (hX' : X' ∈ S) (hY' : Y' ∈ S)
    (ne : X ≠ Y) {r : Rec n} {ρ : ℝ} (rρ : (K+1)*roof ≤ (beta-1)*ρ)
    (G : Fork sigma beta ell lo hi ρ X Y X' Y' m r) :
    ∃ r₁, Link sigma 1 r r₁ ∧ Fork sigma beta ell lo hi ρ X Y X' Y' (m+1) r₁ ∧
      beta*ev ell r ≤ ev ell r₁ ∧ ev ell r₁ ≤ beta*ev ell r + K*roof := by
  have hb := zero_lt_one.trans expands
  obtain ⟨side,g₁,g₂,g₃,g₄⟩ := G
  have k0 : 0 < ((K:ℝ)+1)*roof := by positivity
  have ρ0 : 0 < ρ := by
    by_contra! le
    nlinarith
  have far : ((K:ℝ)+1)*roof < beta*ρ := by linarith
  have pm : beta^(m+1) = beta*beta^m := pow_succ' _ _
  have Kr : (K:ℝ)*roof ≤ (K+1)*roof := by linarith
  have wrap (t : ℝ) (r₁ : Rec n) (hv : r₁.v = (sigma.mat^1) *ᵥ r.v) (e : ev ell r₁ = t)
      (a : beta*ev ell r ≤ t) (b : t ≤ beta*ev ell r + K*roof) :
      (beta^(m+1)*lo < ev ell r₁ ∧ ev ell r₁ + ρ ≤ beta^(m+1)*hi ∧
        ev ell r₁ + observedLength ell r₁.v + ρ ≤ beta^(m+1)*hi ∧
        beta^(m+1)*lo < ev ell r₁ + observedLength ell r₁.v) ∧
        beta*ev ell r ≤ ev ell r₁ ∧ ev ell r₁ ≤ beta*ev ell r + K*roof := by
    have h₁ := mul_lt_mul_of_pos_left g₁ hb
    have h₂ := mul_le_mul_of_nonneg_left g₂ hb.le
    have h₃ := mul_le_mul_of_nonneg_left g₃ hb.le
    have h₄ := mul_lt_mul_of_pos_left g₄ hb
    rw [e, hv, length_pow lengths, pow_one, pm, mul_assoc, mul_assoc]
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,a,b⟩
  rcases side with A | A
  · have er : ev ell r = observedLength ell r.x := max_eq_left A.lt.le
    rw [er] at g₁ g₂ g₃ g₄ wrap ⊢
    obtain ⟨r₁,link,⟨B,b₁,b₂⟩ | ⟨B,b₁,b₂⟩⟩ := adv_step lengths expands faithful F roof cap K split
      hX hY hX' hY' ne A g₁ g₂ g₃ far
    · have w := wrap _ r₁ link.1 (max_eq_left B.lt.le) b₁ b₂
      exact ⟨r₁,link,⟨Or.inl B,w.1⟩,w.2⟩
    · have w := wrap _ r₁ link.1 (max_eq_right B.lt.le) b₁ b₂
      exact ⟨r₁,link,⟨Or.inr B,w.1⟩,w.2⟩
  · have er : ev ell r = observedLength ell r.y := max_eq_right A.lt.le
    rw [er] at g₁ g₂ g₃ g₄ wrap ⊢
    obtain ⟨r₁,link,⟨B,b₁,b₂⟩ | ⟨B,b₁,b₂⟩⟩ := adv_step lengths expands faithful F roof cap K split
      hY hX hY' hX' ne.symm A g₁ g₂ g₃ far
    · have w := wrap _ r₁.swap link.1 (max_eq_right B.lt.le) b₁ b₂
      exact ⟨r₁.swap,link.swap,⟨Or.inr B,w.1⟩,w.2⟩
    · have w := wrap _ r₁.swap link.1 (max_eq_left B.lt.le) b₁ b₂
      exact ⟨r₁.swap,link.swap,⟨Or.inl B,w.1⟩,w.2⟩

set_option maxHeartbeats 1000000 in
/-- The branch on a two-member family is a fork with all four placed arms. -/
theorem branch_fork (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) (two : S.card = 2)
    {m : ℕ} {e w : ℝ} {v : Fin n → ℤ} {γ : Tile n} (br : Branch sigma beta ell lo hi S m e w v γ) :
    ∃ X ∈ S, ∃ Y ∈ S, ∃ X' ∈ S, ∃ Y' ∈ S, X ≠ Y ∧ X' ≠ Y' ∧ ∃ r : Rec n, r.v = v ∧
      observedLength ell r.x = e ∧ Adv sigma ell m X Y X' Y' r := by
  classical
  have hb := zero_lt_one.trans expands
  have e₂ := br.room.trans_le br.top
  have e₂' : e + observedLength ell v < beta^m*hi := by linarith [br.room, br.top']
  obtain ⟨α,hα,hαe⟩ := br.first
  have same : α.2 = γ.2 := by
    have := br.start
    simp only [lft] at hαe this
    exact sub_eq_zero.mp (faithful _ (by rw [length_sub, hαe, this, sub_self]))
  have differ : α.1 ≠ γ.1 := by
    intro l
    apply br.fresh
    have : α = γ := Prod.ext l same
    rwa [← this]
  have card := cfg_card lengths expands (fun _ => trivial) F br.inside.le e₂
  rw [two] at card
  obtain ⟨δ,hδ,nδ⟩ := Finset.exists_mem_ne (by omega : 1 < (cfg sigma ell S m e).card) α
  obtain ⟨δe,hδ'⟩ := one_sided lengths hb faithful F br hα same δ hδ nδ
  obtain ⟨X,hX,x₁,x₂,x₃⟩ := (mem_cfg lengths hb F br.inside.le e₂ α).mp hα
  obtain ⟨Y,hY,y₁,y₂,y₃⟩ := (mem_cfg lengths hb F br.inside.le e₂ δ).mp hδ
  obtain ⟨X',hX',x₁',x₂',x₃'⟩ := (mem_cfg lengths hb F br.inside'.le e₂' _).mp br.licensed
  obtain ⟨Y',hY',y₁',y₂',y₃'⟩ := (mem_cfg lengths hb F br.inside'.le e₂' _).mp hδ'
  obtain ⟨s,sX⟩ := strand_of_tile x₁
  obtain ⟨u,sY⟩ := strand_of_tile y₁
  obtain ⟨s',sX'⟩ := strand_of_tile x₁'
  obtain ⟨u',sY'⟩ := strand_of_tile y₁'
  refine ⟨X,hX,Y,hY,X',hX',Y',hY',?_,?_,⟨α.2,δ.2,v,α.1::s,δ.1::u,γ.1::s',δ.1::u'⟩,rfl,hαe,
    sX,sY,?_,sY',α.1,s,γ.1,s',δ.1,u,u',rfl,rfl,differ,rfl,rfl,?_,?_⟩
  · rintro rfl
    exact nδ (below_unique lengths y₁ x₁ y₂ y₃ x₂ x₃)
  · rintro rfl
    have eq := below_unique lengths y₁' x₁' y₂' y₃' x₂' x₃'
    have := congrArg (lft ell) eq
    rw [lft_shift, lft_shift, br.start] at this
    linarith
  · rw [same]; exact sX'
  · change lft ell δ < lft ell α
    rw [hαe]; exact δe
  · change lft ell α < rgt ell δ
    rw [hαe]; exact y₃

theorem mat_det (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) : sigma.mat.det ≠ 0 := by
  intro z
  obtain ⟨v,v0,kern⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  apply v0
  apply faithful
  have := length_pow lengths 1 v
  rw [pow_one, pow_one, kern] at this
  have z : observedLength ell (0 : Fin n → ℤ) = 0 := by simp [observedLength]
  rw [z] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hb.ne'

set_option maxHeartbeats 2000000 in
/-- On the original return pair: an endless chain of forks, one at each level,
each refining the previous one. The four arms do not change along the chain. -/
theorem fork_chain (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (C : ℝ) (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n)
      (lo hi : ℝ), 0 ≤ C ∧
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧
      Family sigma beta ell (fun _ _ => True) lo hi (open Classical in {P,Q}) ∧
      ∀ (D₀ : ℕ) (R : ℝ), ∃ (m : ℕ) (X Y X' Y' : Tile n) (ρ : ℝ) (f : ℕ → Rec n), D₀ ≤ m ∧ R ≤ ρ ∧ 0 ≤ ρ ∧ X ≠ Y ∧
        (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        ∀ k, Fork sigma beta ell lo hi ρ X Y X' Y' (m+k) (f k) ∧ Link sigma 1 (f k) (f (k+1)) ∧
          beta*ev ell (f k) ≤ ev ell (f (k+1)) ∧ ev ell (f (k+1)) ≤ beta*ev ell (f k) + C := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨_,_,_,_,_,_,_,_,_,faithful⟩ := contracted_data sigma o.1 hn pisot irreducible lengths
  obtain ⟨K,split⟩ := image_split sigma (mat_det sigma hb lengths faithful)
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,same,hP,hQ,PQ,F⟩ := return_family (R := fun _ _ => True) lengths hb
    (fun _ => trivial) (fun _ _ _ => trivial) trap (fun a ha z _ => noSeam a ha z) o ho real
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 o.1).trans_le (cap _)
  refine ⟨K*roof,d,root,i,j,r,s,P,Q,lo,hi,by positivity,same,hP,hQ,F,fun D₀ R => ?_⟩
  let ρ := max R (((K:ℝ)+1)*roof/(beta-1))
  have b1 : 0 < beta-1 := by linarith
  have rρ : (K+1)*roof ≤ (beta-1)*ρ := by
    have h := (div_le_iff₀ b1).mp (le_max_right R (((K:ℝ)+1)*roof/(beta-1)))
    linarith
  have ρ0 : 0 ≤ ρ := (by positivity : 0 ≤ ((K:ℝ)+1)*roof/(beta-1)).trans (le_max_right _ _)
  let mid := (lo+hi)/2
  have room := F.room
  have F' : Family sigma beta ell (fun _ _ => True) lo mid {P,Q} := by
    refine ⟨by simp only [mid]; linarith,fun Z hZ => ?_,?_⟩
    · obtain ⟨a,b⟩ := F.inside Z hZ
      exact ⟨a,by simp only [mid]; linarith⟩
    · intro C hC D hD ne k A B a b x y
      refine F.free C hC D hD ne k A B a b x (y.trans ?_)
      exact mul_lt_mul_of_pos_left (by simp only [mid]; linarith) (pow_pos hb k)
  obtain ⟨M,br⟩ := branch_tile o.1 hn pisot irreducible lengths (fun _ => trivial) F'
    ⟨P,Finset.mem_insert_self _ _⟩
  obtain ⟨M',hM'⟩ := pow_unbounded_of_one_lt (ρ/(hi-mid)) expands
  let m := max (max M M') D₀
  obtain ⟨e,w,v,γ,br⟩ := br m (by omega)
  have long : ρ ≤ beta^m*(hi-mid) := by
    have := hM'.trans_le (pow_le_pow_right₀ expands.le (show M' ≤ m by omega))
    rw [div_lt_iff₀ (by simp only [mid]; linarith)] at this
    exact this.le
  obtain ⟨X,hX,Y,hY,X',hX',Y',hY',XY,XY',r₀,hv,he,A⟩ := branch_fork lengths expands faithful F'
    (Finset.card_pair PQ) br
  have pairs (Z W : Tile n) (hZ : Z ∈ ({P,Q} : Finset (Tile n))) (hW : W ∈ ({P,Q} : Finset (Tile n)))
      (ne : Z ≠ W) : Z = P ∧ W = Q ∨ Z = Q ∧ W = P := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hZ hW
    rcases hZ with rfl | rfl <;> rcases hW with rfl | rfl
    · exact absurd rfl ne
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact absurd rfl ne
  have start : Fork sigma beta ell lo hi ρ X Y X' Y' m r₀ := by
    have ee : ev ell r₀ = e := by rw [← he]; exact max_eq_left A.lt.le
    refine ⟨Or.inl A,?_⟩
    rw [ee, hv]
    have h₁ := br.room
    have h₂ := br.top
    have h₃ := br.top'
    refine ⟨br.inside,by linarith,by linarith,br.inside'⟩
  let Good (k : ℕ) := {r : Rec n // Fork sigma beta ell lo hi ρ X Y X' Y' (m+k) r}
  have next (k : ℕ) (r : Good k) : ∃ r₁ : Good (k+1), Link sigma 1 r.1 r₁.1 ∧
      beta*ev ell r.1 ≤ ev ell r₁.1 ∧ ev ell r₁.1 ≤ beta*ev ell r.1 + K*roof := by
    obtain ⟨r₁,l,g,e⟩ := fork_step lengths expands faithful F roof cap roof0 K split hX hY hX' hY' XY rρ r.2
    exact ⟨⟨r₁,g⟩,l,e⟩
  choose nx hnx using next
  let f : (k : ℕ) → Good k := fun k => Nat.rec ⟨r₀,start⟩ (fun k r => nx k r) k
  exact ⟨m,X,Y,X',Y',ρ,fun k => (f k).1,le_max_right _ _,le_max_left _ _,ρ0,XY,pairs X Y hX hY XY,
    pairs X' Y' hX' hY' XY',fun k => ⟨(f k).2,hnx k (f k)⟩⟩

theorem chain_link {f : ℕ → Rec n} (h : ∀ k, Link sigma 1 (f k) (f (k+1))) (a k : ℕ) :
    Link sigma k (f a) (f (a+k)) := by
  induction k with
  | zero => exact link_refl sigma _
  | succ k ih => exact ih.trans (h (a+k))

theorem Adv.heads {m : ℕ} {X Y X' Y' : Tile n} {r : Rec n} (A : Adv sigma ell m X Y X' Y' r) :
    r.τ.head? ≠ r.τ'.head? ∧ r.υ.head? = r.υ'.head? := by
  obtain ⟨_,_,_,_,a,s,a',s',b,u,u',h₁,h₂,h₃,h₄,h₅,_⟩ := A
  rw [h₁, h₂, h₄, h₅]
  simpa using h₃

set_option maxHeartbeats 2000000 in
/-- A repeated fork in the actual return row, with its exact equation. `U,U'` are
literal words common to both occurrences, on the advancing and retained arm.
The displacement `D` satisfies `M^k D - D = ab U - ab U'`, is not zero, and the
retained arm emits the strictly longer word. Units and nonunits are included. -/
theorem periodic_fork (hn : 2 ≤ n)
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
      ∀ D₀, ∃ (m k : ℕ) (X Y X' Y' : Tile n) (a b : Rec n) (U U' : List (Fin n)),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        Adv sigma ell m X Y X' Y' a ∧ Adv sigma ell (m+k) X Y X' Y' b ∧
        b.τ.head? = a.τ.head? ∧ b.τ'.head? = a.τ'.head? ∧ b.υ.head? = a.υ.head? ∧
        b.y - b.x = a.y - a.x ∧ b.v = (sigma.mat^k) *ᵥ a.v ∧
        a.τ.flatMap (sigma.iter k) = U ++ b.τ ∧ a.τ'.flatMap (sigma.iter k) = U ++ b.τ' ∧
        a.υ.flatMap (sigma.iter k) = U' ++ b.υ ∧ a.υ'.flatMap (sigma.iter k) = U' ++ b.υ' ∧
        (sigma.mat^k) *ᵥ (a.y-a.x) - (a.y-a.x) = ab U - ab U' ∧ a.y - a.x ≠ 0 ∧
        len ell U < len ell U' := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,B,B0,cutB,decay,fin,_,_⟩ := contracted_data sigma o.1 hn pisot irreducible lengths
  obtain ⟨_,d,root,i,j,r,s,P,Q,lo,hi,_,same,hP,hQ,_,chain⟩ := fork_chain hn pisot irreducible lengths trap noSeam o ho real
  refine ⟨d,root,i,j,r,s,P,Q,same,hP,hQ,fun D₀ => ?_⟩
  obtain ⟨M₁,small₁⟩ := decay P.2
  obtain ⟨M₂,small₂⟩ := decay Q.2
  obtain ⟨m,X,Y,X',Y',ρ,f,hm,_,_,_,hXY,hXY',run⟩ := chain (max D₀ (max M₁ M₂)) 0
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have small (Z : Tile n) (hZ : Z = P ∨ Z = Q) (k : ℕ) : ‖H ((sigma.mat^(m+k)) *ᵥ Z.2)‖ ≤ 1 := by
    rcases hZ with rfl | rfl
    · exact small₁ _ (by omega)
    · exact small₂ _ (by omega)
  have memX : X = P ∨ X = Q := by rcases hXY with h | h <;> simp [h.1]
  have memY : Y = P ∨ Y = Q := by rcases hXY with h | h <;> simp [h.2]
  have size (Z : Tile n) (hZ : Z = P ∨ Z = Q) (k : ℕ) (x w) (S : Strand sigma (m+k) Z x w) : ‖H x‖ ≤ 1+B := by
    obtain ⟨i,_,rfl,_⟩ := S
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (small Z hZ k) (cutB _ _ _))
  let E : Set (Fin n → ℤ) := {D | |observedLength ell D| ≤ roof ∧ ‖H D‖ ≤ 2*(1+B)}
  have : Finite E := (fin roof (2*(1+B))).to_subtype
  have bound (k : ℕ) : (f k).y - (f k).x ∈ E := by
    have core (A : Rec n) (X Y X' Y') (hX : X = P ∨ X = Q) (hY : Y = P ∨ Y = Q)
        (a : Adv sigma ell (m+k) X Y X' Y' A) : A.y - A.x ∈ E := by
      obtain ⟨S₁,S₂,_,_,_,_,_,_,b,_,_,_,_,_,_,_,l₁,l₂⟩ := a
      have n₁ := size X hX k _ _ S₁
      have n₂ := size Y hY k _ _ S₂
      refine ⟨?_,?_⟩
      · rw [length_sub, abs_le]
        constructor <;> linarith [cap b]
      · rw [map_sub]
        linarith [norm_sub_le (H A.y) (H A.x)]
    rcases (run k).1.1 with h | h
    · exact core _ _ _ _ _ memX memY h
    · have := core _ _ _ _ _ memY memX h
      obtain ⟨p,q⟩ := this
      have e : (f k).y - (f k).x = -((f k).swap.y - (f k).swap.x) := by simp [Rec.swap]
      refine ⟨?_,?_⟩
      · rw [e, show -((f k).swap.y - (f k).swap.x) = (f k).swap.x - (f k).swap.y by abel, length_sub, abs_sub_comm, ← length_sub]
        exact p
      · rw [e, map_neg, norm_neg]; exact q
  let key : ℕ → (Option (Fin n) × Option (Fin n) × Option (Fin n) × Option (Fin n)) × E := fun k =>
    (((f k).τ.head?,(f k).τ'.head?,(f k).υ.head?,(f k).υ'.head?),⟨(f k).y-(f k).x,bound k⟩)
  obtain ⟨p,q,pq,eq⟩ : ∃ p q, p < q ∧ key p = key q := by
    obtain ⟨p,q,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite key
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨p,q,h,e⟩
    · exact ⟨q,p,h,e.symm⟩
  obtain ⟨k,rfl⟩ : ∃ k, q = p+k := ⟨q-p,by omega⟩
  have heads := congrArg Prod.fst eq
  simp only [key, Prod.mk.injEq] at heads
  obtain ⟨h₁,h₂,h₃,h₄⟩ := heads
  have disp : (f p).y - (f p).x = (f (p+k)).y - (f (p+k)).x :=
    congrArg (fun z => (z.2 : Fin n → ℤ)) eq
  have link := chain_link (fun k => (run k).2.1) p k
  -- finish for one choice of the advancing arm
  have finish (X Y X' Y' : Tile n) (a b : Rec n) (hXY : X = P ∧ Y = Q ∨ X = Q ∧ Y = P)
      (hXY' : X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) (A : Adv sigma ell (m+p) X Y X' Y' a)
      (Bq : Adv sigma ell (m+p+k) X Y X' Y' b) (l : Link sigma k a b) (t₁ : b.τ.head? = a.τ.head?)
      (t₂ : b.τ'.head? = a.τ'.head?) (t₃ : b.υ.head? = a.υ.head?) (dd : b.y-b.x = a.y-a.x) :
      ∃ (m k : ℕ) (X Y X' Y' : Tile n) (a b : Rec n) (U U' : List (Fin n)),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        Adv sigma ell m X Y X' Y' a ∧ Adv sigma ell (m+k) X Y X' Y' b ∧
        b.τ.head? = a.τ.head? ∧ b.τ'.head? = a.τ'.head? ∧ b.υ.head? = a.υ.head? ∧
        b.y - b.x = a.y - a.x ∧ b.v = (sigma.mat^k) *ᵥ a.v ∧
        a.τ.flatMap (sigma.iter k) = U ++ b.τ ∧ a.τ'.flatMap (sigma.iter k) = U ++ b.τ' ∧
        a.υ.flatMap (sigma.iter k) = U' ++ b.υ ∧ a.υ'.flatMap (sigma.iter k) = U' ++ b.υ' ∧
        (sigma.mat^k) *ᵥ (a.y-a.x) - (a.y-a.x) = ab U - ab U' ∧ a.y - a.x ≠ 0 ∧
        len ell U < len ell U' := by
    obtain ⟨lv,U,U',lx,ly,w₁,w₂,w₃,w₄⟩ := l
    have eqn : (sigma.mat^k) *ᵥ (a.y-a.x) - (a.y-a.x) = ab U - ab U' := by
      have e : b.y - b.x = (sigma.mat^k) *ᵥ (a.y-a.x) + (ab U' - ab U) := by
        rw [lx, ly, Matrix.mulVec_sub]; abel
      rw [dd] at e
      nth_rewrite 2 [e]
      abel
    have neg : observedLength ell (a.y-a.x) < 0 := by
      rw [length_sub]; linarith [A.lt]
    refine ⟨m+p,k,X,Y,X',Y',a,b,U,U',by omega,by omega,hXY,hXY',A,Bq,t₁,t₂,t₃,dd,lv,w₁,w₂,w₃,w₄,eqn,?_,?_⟩
    · intro z
      rw [z] at neg
      simp [observedLength] at neg
    · have h := congrArg (observedLength ell) eqn
      rw [length_sub ell _ (a.y-a.x), length_sub ell (ab U), length_pow lengths, ← len_ab, ← len_ab] at h
      have big := one_lt_pow₀ expands (show k ≠ 0 by omega)
      nlinarith
  have assoc : m+(p+k) = m+p+k := by omega
  have forkq := (run (p+k)).1.1
  rw [assoc] at forkq
  rcases (run p).1.1 with A | A
  · rcases forkq with Bq | Bq
    · exact finish X Y X' Y' _ _ hXY hXY' A Bq link h₁.symm h₂.symm h₃.symm disp.symm
    · exfalso
      have b₂ : (f (p+k)).τ.head? = (f (p+k)).τ'.head? := (Adv.heads Bq).2
      rw [← h₁, ← h₂] at b₂
      exact (Adv.heads A).1 b₂
  · rcases forkq with Bq | Bq
    · exfalso
      have a₂ : (f p).τ.head? = (f p).τ'.head? := (Adv.heads A).2
      rw [h₁, h₂] at a₂
      exact (Adv.heads Bq).1 a₂
    · refine finish Y X Y' X' _ _ ?_ ?_ A Bq link.swap h₃.symm h₄.symm h₁.symm ?_
      · rcases hXY with h | h
        · exact Or.inr ⟨h.2,h.1⟩
        · exact Or.inl ⟨h.2,h.1⟩
      · rcases hXY' with h | h
        · exact Or.inr ⟨h.2,h.1⟩
        · exact Or.inl ⟨h.2,h.1⟩
      · simp only [Rec.swap]
        rw [← neg_sub (f (p+k)).y, ← neg_sub (f p).y, disp]

/-- A uniform run length: two chains of displacements with the same digit
differences along `r₀` steps are equal. The bounds are those of the row, and no
unit hypothesis is used. -/
theorem digits_determine (hn : 2 ≤ n) (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (c : ℝ) (V : Finset (Fin n → ℤ)) :
    ∃ r₀, ∀ D D' δ : ℕ → Fin n → ℤ, D 0 ∈ V → D' 0 ∈ V →
      (∀ k, k < r₀ → D (k+1) = sigma.mat *ᵥ D k + δ k) →
      (∀ k, k < r₀ → D' (k+1) = sigma.mat *ᵥ D' k + δ k) →
      |observedLength ell (D r₀)| ≤ c → |observedLength ell (D' r₀)| ≤ c →
      ∀ k, k ≤ r₀ → D k = D' k := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨_,_,_,_,_,_,_,_,_,faithful⟩ := contracted_data sigma letter hn pisot irreducible lengths
  let G := ((V ×ˢ V).image fun p => p.1-p.2).erase 0
  obtain ⟨g,g0,hg⟩ : ∃ g : ℝ, 0 < g ∧ ∀ E ∈ G, g ≤ |observedLength ell E| := by
    rcases G.eq_empty_or_nonempty with e | ne
    · exact ⟨1,one_pos,by simp [e]⟩
    · obtain ⟨E,hE,least⟩ := Finset.exists_min_image G (fun E => |observedLength ell E|) ne
      refine ⟨_,abs_pos.mpr fun z => Finset.ne_of_mem_erase hE (faithful _ z),least⟩
  obtain ⟨r₀,hr⟩ := pow_unbounded_of_one_lt (2*c/g) expands
  rw [div_lt_iff₀ g0] at hr
  refine ⟨r₀,fun D D' δ v v' h h' b b' => ?_⟩
  have diff (k : ℕ) (hk : k ≤ r₀) : D k - D' k = (sigma.mat^k) *ᵥ (D 0 - D' 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k hk, h' k hk, pow_succ', ← Matrix.mulVec_mulVec, ← ih (by omega), Matrix.mulVec_sub]; abel
  have zero : D 0 - D' 0 = 0 := by
    by_contra ne
    have inG : D 0 - D' 0 ∈ G := Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr
      ⟨(D 0,D' 0),Finset.mem_product.mpr ⟨v,v'⟩,rfl⟩⟩
    have e := congrArg (fun E => |observedLength ell E|) (diff r₀ le_rfl)
    simp only [length_pow lengths, abs_mul, abs_of_pos (pow_pos hb r₀)] at e
    have big := mul_le_mul_of_nonneg_left (hg _ inG) (pow_pos hb r₀).le
    rw [← e, length_sub] at big
    have b := abs_le.mp b
    have b' := abs_le.mp b'
    have : |observedLength ell (D r₀) - observedLength ell (D' r₀)| ≤ 2*c := by
      rw [abs_le]; constructor <;> linarith [b.1,b.2,b'.1,b'.2]
    linarith
  intro k hk
  exact sub_eq_zero.mp (by rw [diff k hk, zero, Matrix.mulVec_zero])

end Chain

end PisotSpec.ForkPersistence

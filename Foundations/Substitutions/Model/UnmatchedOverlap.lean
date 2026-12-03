import Foundations.Substitutions.SpectralBridge.PisotMismatch

/-! An irreducible Pisot substitution on at least two letters has an unmatched overlap.

If every realized overlap were a coincidence, each return would be a period of every long
iterate. Comparing the periods given by a return word and by its image makes the letter
counts of the return word a rational eigenvector, so the inflation factor is rational. -/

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

theorem exists_unmatched (size : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly)) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) : ∃ o, σ.RealOverlap β ℓ o ∧ ¬ coincident o := by
  classical
  by_contra! all
  have hb := zero_lt_one.trans pisot.2.1
  have a₀ : Fin n := ⟨0,by omega⟩
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 a₀).trans_le (cap a₀)
  have long (L : ℕ) : ∃ k, L ≤ (σ.iter k a₀).length := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L*roof/ℓ a₀) pisot.2.1
    rw [div_lt_iff₀ (lengths.1 a₀)] at hk
    refine ⟨k,?_⟩
    have total : len ℓ (σ.iter k a₀) = β^k*ℓ a₀ := σ.len_iter lengths k a₀
    have up : len ℓ (σ.iter k a₀) ≤ (σ.iter k a₀).length*roof := by
      unfold len
      have := List.sum_le_card_nsmul ((σ.iter k a₀).map ℓ) roof (by
        intro x hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
        exact cap b)
      rwa [List.length_map,nsmul_eq_mul] at this
    by_contra! lt
    have : ((σ.iter k a₀).length : ℝ)*roof < L*roof := mul_lt_mul_of_pos_right (by exact_mod_cast lt) roof0
    linarith
  -- a return word in some iterate
  obtain ⟨k,hk⟩ := long (n+1)
  obtain ⟨P,c,R,Q,e⟩ : ∃ P c R Q, σ.iter k a₀ = P ++ ((c::R) ++ (c::Q)) := by
    obtain ⟨Y,hY⟩ : ∃ Y, Y = σ.iter k a₀ := ⟨_,rfl⟩
    rw [← hY] at hk ⊢
    obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin Y.length => Y.get i)
      (by rw [Fintype.card_fin,Fintype.card_fin]; omega)
    wlog lt : i < j generalizing i j
    · exact this j i ne.symm same.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
    have hi : Y.drop i.1 = Y.get i :: Y.drop (i.1+1) := List.drop_eq_getElem_cons i.2
    have hj : Y.drop j.1 = Y.get i :: Y.drop (j.1+1) := by
      rw [show Y.get i = Y.get j from same]
      exact List.drop_eq_getElem_cons j.2
    have l : i.1 < j.1 := lt
    refine ⟨Y.take i.1,Y.get i,(Y.drop (i.1+1)).take (j.1-i.1-1),Y.drop (j.1+1),?_⟩
    have d : (Y.drop (i.1+1)).drop (j.1-i.1-1) = Y.drop j.1 := by
      rw [List.drop_drop]
      congr 1
      omega
    calc Y = Y.take i.1 ++ Y.drop i.1 := (List.take_append_drop _ _).symm
      _ = Y.take i.1 ++ (Y.get i :: ((Y.drop (i.1+1)).take (j.1-i.1-1) ++ (Y.drop (i.1+1)).drop (j.1-i.1-1))) := by
        rw [List.take_append_drop (j.1-i.1-1) (Y.drop (i.1+1)),← hi,List.take_append_drop]
      _ = _ := by rw [d,hj]; rfl
  -- the image of the first letter is not empty
  obtain ⟨d,t,hd⟩ : ∃ d t, σ.img c = d::t := List.exists_cons_of_ne_nil (by
    intro h
    have := σ.len_img_pos lengths hb c
    rw [h] at this
    simp at this)
  have e' : σ.iter (k+1) a₀ = P.flatMap σ.img ++ ((d::(t ++ R.flatMap σ.img)) ++ (d::(t ++ Q.flatMap σ.img))) := by
    rw [PisotSpec.Subst.iter_succ,e]
    simp [List.flatMap_append,List.flatMap_cons,hd]
  let v := c::R
  let v' := d::(t ++ R.flatMap σ.img)
  have image : v' = v.flatMap σ.img := by simp [v,v',List.flatMap_cons,hd]
  -- both return words occur in one very long iterate
  obtain ⟨N₁,h₁⟩ := SpectralBridge.PisotMismatch.recurs pisot det lengths (z := σ.iter k a₀) ⟨k,a₀,List.infix_rfl⟩
  obtain ⟨N₂,h₂⟩ := SpectralBridge.PisotMismatch.recurs pisot det lengths (z := σ.iter (k+1) a₀) ⟨k+1,a₀,List.infix_rfl⟩
  obtain ⟨m,hm⟩ := long (N₁+N₂+v.length*v'.length)
  have legal : σ.LegalWord (σ.iter m a₀) := ⟨m,a₀,List.infix_rfl⟩
  obtain ⟨A₁,B₁,f₁⟩ := h₁ _ legal (by omega)
  obtain ⟨A₂,B₂,f₂⟩ := h₂ _ legal (by omega)
  have w₁ : σ.iter m a₀ = (A₁ ++ P) ++ ((c::R) ++ (c::(Q ++ B₁))) := by rw [← f₁,e]; simp
  have w₂ : σ.iter m a₀ = (A₂ ++ P.flatMap σ.img) ++ ((d::(t ++ R.flatMap σ.img)) ++ (d::(t ++ Q.flatMap σ.img ++ B₂))) := by
    rw [← f₂,e']; simp
  have p₁ := period lengths all w₁
  have p₂ := period lengths all w₂
  have count (b : Fin n) : v'.length*v.count b = v.length*v'.count b := by
    have i₁ := window_infix (A₁ ++ P) (c::R) (c::(Q ++ B₁)) b
    have i₂ := window_infix (A₂ ++ P.flatMap σ.img) (d::(t ++ R.flatMap σ.img)) (d::(t ++ Q.flatMap σ.img ++ B₂)) b
    rw [← w₁,window_slide p₁ b _ (by rw [w₁]; simp; omega)] at i₁
    rw [← w₂,window_slide p₂ b _ (by rw [w₂]; simp; omega)] at i₂
    have m₁ := window_mul p₁ b v'.length (by rw [mul_comm]; exact (Nat.le_add_left (v.length*v'.length) (N₁+N₂)).trans hm)
    have m₂ := window_mul p₂ b v.length (le_trans (Nat.le_add_left _ _) hm)
    rw [i₁] at m₁
    rw [i₂] at m₂
    rw [← m₁,← m₂,show v.length*(d::(t ++ R.flatMap σ.img)).length = v'.length*(c::R).length from mul_comm _ _]
  -- a rational eigenvector
  let M := σ.mat.map (Int.castRingHom ℚ)
  let x : Fin n → ℚ := fun b => (v.count b : ℚ)
  have x0 : x ≠ 0 := by
    intro h
    have : (v.count c : ℚ) = 0 := congrFun h c
    simp [v] at this
    exact absurd this (by positivity)
  have L0 : (v.length : ℚ) ≠ 0 := by simp [v]; positivity
  let q : ℚ := v'.length/v.length
  have eig : M.mulVec x = q • x := by
    funext b
    have c₁ : (v'.count b : ℚ) = ∑ a, (σ.mat b a : ℚ) * (v.count a : ℚ) := by
      rw [image]
      have := σ.count_flatMap b v
      exact_mod_cast this
    have c₂ : (v'.length : ℚ)*v.count b = v.length*v'.count b := by exact_mod_cast count b
    change ∑ a, (σ.mat b a : ℚ) * (v.count a : ℚ) = v'.length/v.length*v.count b
    rw [← c₁]
    field_simp
    linarith
  have root : M.charpoly.IsRoot q := by
    rw [Polynomial.IsRoot,Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x,x0,?_⟩
    rw [Matrix.sub_mulVec,eig,Matrix.scalar_apply,Matrix.diagonal_const_mulVec,sub_self]
  have one := Polynomial.degree_eq_one_of_irreducible_of_root irr root
  rw [Matrix.charpoly_degree_eq_dim,Fintype.card_fin] at one
  have : n = 1 := by exact_mod_cast one
  omega

end Foundations.Substitutions.Model.UnmatchedOverlap

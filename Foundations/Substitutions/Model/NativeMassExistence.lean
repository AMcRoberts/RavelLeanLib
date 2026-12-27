import Foundations.Substitutions.Model.NativeMass

/-! Native packet existence from the original unmatched-overlap, motion and
Pisot proofs. The common packet uses the general finite-overlap API. -/
namespace Foundations.Substitutions.Model.UnmatchedOverlap

open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem exists_unmatched (size : 0 < n) (prim : σ.mat.IsPrimitive)
    (lengths : σ.LengthVec β ℓ) (irrational : Irrational β) :
    ∃ o, σ.RealOverlap β ℓ o ∧ ¬ coincident o := by
  have expands := lengths.one_lt_of_irrational ⟨0, size⟩ irrational
  classical
  by_contra! all
  have hb := zero_lt_one.trans expands
  have a₀ : Fin n := ⟨0,by omega⟩
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 a₀).trans_le (cap a₀)
  have long (L : ℕ) : ∃ k, L ≤ (σ.iter k a₀).length := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L*roof/ℓ a₀) expands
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
  obtain ⟨N₁,h₁⟩ := SpectralBridge.PisotMismatch.recurs prim lengths (z := σ.iter k a₀) ⟨k,a₀,List.infix_rfl⟩
  obtain ⟨N₂,h₂⟩ := SpectralBridge.PisotMismatch.recurs prim lengths (z := σ.iter (k+1) a₀) ⟨k+1,a₀,List.infix_rfl⟩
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
  -- pairing the counts with the left eigenvector `ℓ` makes `β` the ratio of the return lengths
  have c₁ (b : Fin n) : (v'.count b : ℝ) = ∑ a, (σ.mat b a : ℝ) * (v.count a : ℝ) := by
    rw [image]
    have := σ.count_flatMap b v
    exact_mod_cast this
  have c₂ (b : Fin n) : (v'.length : ℝ) * v.count b = v.length * v'.count b := by exact_mod_cast count b
  let T : ℝ := ∑ a, ℓ a * (v.count a : ℝ)
  have T0 : 0 < T := by
    have hc : 0 < (v.count c : ℝ) := by simp only [v, List.count_cons_self]; positivity
    calc (0 : ℝ) < ℓ c * (v.count c : ℝ) := mul_pos (lengths.1 c) hc
      _ ≤ T := Finset.single_le_sum (f := fun a => ℓ a * (v.count a : ℝ))
          (fun a _ => mul_nonneg (lengths.1 a).le (Nat.cast_nonneg _)) (Finset.mem_univ c)
  have viaImage : ∑ b, ℓ b * (v'.count b : ℝ) = β * T := by
    calc ∑ b, ℓ b * (v'.count b : ℝ) = ∑ b, ∑ a, ℓ b * (σ.mat b a : ℝ) * (v.count a : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [c₁ b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, (∑ b, ℓ b * (σ.mat b a : ℝ)) * (v.count a : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
      _ = β * T := by
          simp only [T, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [← lengths.2 a]; ring
  have viaCount : (v.length : ℝ) * ∑ b, ℓ b * (v'.count b : ℝ) = v'.length * T := by
    simp only [T, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by linear_combination ℓ b * (c₂ b).symm
  have L0 : (0 : ℝ) < v.length := by simp only [v, List.length_cons]; positivity
  have hβ : β = ((v'.length / v.length : ℚ) : ℝ) := by
    rw [viaImage] at viaCount
    push_cast
    rw [eq_div_iff L0.ne']
    exact mul_right_cancel₀ T0.ne' (by rw [← viaCount]; ring)
  exact irrational.ne_rat _ hβ

/-- **Independent lengths force an irrational inflation factor.** If `ℓ` is a positive left
eigenvector of a primitive substitution matrix on at least two letters and no nonzero integer vector
is orthogonal to `ℓ`, then `β` is irrational: for `β = p/q` every column of `q M - p` is an integer
vector orthogonal to `ℓ`, so `M` would be diagonal, which no primitive matrix on two or more letters
is. -/
theorem irrational_of_independent (size : 2 ≤ n) (prim : σ.mat.IsPrimitive)
    (lengths : σ.LengthVec β ℓ)
    (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) : Irrational β := by
  rintro ⟨r, hr⟩
  have hq : (r.den : ℝ) * β = r.num := by
    rw [← hr]
    have h : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact Rat.mul_den_eq_num r
    exact_mod_cast h
  have off (b j : Fin n) (hbj : b ≠ j) : σ.mat b j = 0 := by
    let δ : Fin n → ℤ := fun c => (r.den : ℤ) * σ.mat c j - if c = j then r.num else 0
    have key : ∑ c, ℓ c * (δ c : ℝ) = 0 := by
      have col : ℓ j * β = ∑ a, ℓ a * (σ.mat a j : ℝ) := lengths.2 j
      calc ∑ c, ℓ c * (δ c : ℝ)
          = (r.den : ℝ) * ∑ c, ℓ c * (σ.mat c j : ℝ) - ℓ j * r.num := by
            simp only [δ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub,
              Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun c _ => by ring
            · rw [Finset.sum_eq_single j (fun c _ hc => by simp [hc]) (by simp)]
              simp
        _ = ℓ j * ((r.den : ℝ) * β - r.num) := by rw [← col]; ring
        _ = 0 := by rw [hq, sub_self, mul_zero]
    have h := congrFun (independent δ key) b
    simp only [δ, if_neg hbj, sub_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast r.den_nz)
  have diag : σ.mat = Matrix.diagonal (fun i => σ.mat i i) := by
    ext b j
    by_cases h : b = j
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h]; exact off b j h
  obtain ⟨k, -, pos⟩ := prim.exists_pos_pow
  have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h := pos ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [diag, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ ne] at h
  exact lt_irrefl _ h

end Foundations.Substitutions.Model.UnmatchedOverlap

namespace Foundations.Substitutions.Model.OffsetMotion

open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily UnmatchedOverlap
open SpectralBridge.PisotMismatch (recurs iter_bound legal_infix)

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section

variable (size : 2 ≤ n) (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
include size prim lengths

theorem Pair.real {x y : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) : σ.RealOverlap β ℓ (x,y,u) := by
  obtain ⟨p₀,primitive⟩ := σ.iter_mem_of_isPrimitive prim
  refine (σ.realOverlap_iff_patches (native_image_nonempty σ β (zero_lt_one.trans (lengths.one_lt_of_isPrimitive prim size)) ℓ lengths) primitive β ℓ _).mpr ?_
  obtain ⟨c,p,q,hU,hV,e⟩ := h
  refine ⟨c :: (p ++ x :: U),c :: (q ++ y :: V),p.length+1,0,q.length+1,0,by simp,by simp,by simp,by simp,hU,hV,rfl,by simp,by simp,?_,ov⟩
  have a (r : List (Fin n)) (z : Fin n) (R : List (Fin n)) : pos ℓ (c :: (r ++ z :: R)) (r.length+1) = ℓ c + len ℓ r := by
    simp [pos,len]
  have b (w : List (Fin n)) : pos ℓ w 0 = 0 := by simp [pos]
  rw [a,a,b,b,e]
  ring

theorem long (a : Fin n) (L : ℕ) : ∃ k, L ≤ (σ.iter k a).length := by
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 a).trans_le (cap a)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L*roof/ℓ a) (lengths.one_lt_of_isPrimitive prim size)
  rw [div_lt_iff₀ (lengths.1 a)] at hk
  refine ⟨k,?_⟩
  have total : len ℓ (σ.iter k a) = β^k*ℓ a := σ.len_iter lengths k a
  have up : len ℓ (σ.iter k a) ≤ (σ.iter k a).length*roof := by
    unfold len
    have := List.sum_le_card_nsmul ((σ.iter k a).map ℓ) roof (by
      intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      exact cap b)
    rwa [List.length_map,nsmul_eq_mul] at this
  by_contra! lt
  have : ((σ.iter k a).length : ℝ)*roof < L*roof := mul_lt_mul_of_pos_right (by exact_mod_cast lt) roof0
  linarith

theorem legal_extend {z : List (Fin n)} (a : Fin n) (hz : σ.LegalWord z) : ∃ b, σ.LegalWord (z ++ [b]) := by
  obtain ⟨N,hN⟩ := recurs prim lengths hz
  obtain ⟨k,hk⟩ := long size prim lengths a (N+1)
  obtain ⟨w,hw⟩ : ∃ w, w = σ.iter k a := ⟨_,rfl⟩
  rw [← hw] at hk
  have ne : w ≠ [] := by rintro rfl; simp at hk
  have legal : σ.LegalWord w := ⟨k,a,by rw [hw]⟩
  have whole := List.dropLast_append_getLast ne
  obtain ⟨s,t,e⟩ := hN _ (legal_infix legal (List.dropLast_prefix w).isInfix) (by rw [List.length_dropLast]; omega)
  obtain ⟨b,r,hr⟩ : ∃ b r, t ++ [w.getLast ne] = b :: r := List.exists_cons_of_ne_nil (by simp)
  refine ⟨b,legal_infix legal ⟨s,r,?_⟩⟩
  rw [← whole,← e,List.append_assoc _ t,hr]
  simp

theorem Pair.extend {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) : ∃ a, Pair σ ℓ (U ++ [a]) V u := by
  obtain ⟨c,p,q,hU,hV,e⟩ := h
  obtain ⟨a,ha⟩ := legal_extend size prim lengths c hU
  exact ⟨a,c,p,q,by simpa using ha,hV,e⟩

theorem Pair.extend_right {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) : ∃ b, Pair σ ℓ U (V ++ [b]) u := by
  obtain ⟨b,hb⟩ := Pair.extend size prim lengths h.symm
  have := hb.symm
  rw [neg_neg] at this
  exact ⟨b,this⟩

end
section

variable (size : 2 ≤ n) (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
  (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) (still : Still σ β ℓ)
include size prim lengths independent still

omit independent in
theorem move {x y e d : Fin n} {U V g g' h h' : List (Fin n)} {u v : ℝ} (P : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) (nc : ¬ coincident (x,y,u)) (hx : σ.img x = g ++ e :: g') (hy : σ.img y = h ++ d :: h')
    (hv : v = β*u + len ℓ h - len ℓ g) (ovc : IsOverlap ℓ (e,d,v)) (ncc : ¬ coincident (e,d,v)) : v = u :=
  still _ _ (P.real size prim lengths ov) nc (child_of_split hx hy hv ovc) ncc

omit independent in
/-- Below an overlap with nonzero offset, words starting at the same place agree. -/
theorem agree {x y : Fin n} {U V h t : List (Fin n)} {u : ℝ} (P : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) (hu : u ≠ 0) (hy : σ.img y = h ++ t) (e : β*u = -len ℓ h) : Comp (σ.img x) t := by
  rcases comp_or_split (σ.img x) t with c | ⟨g,a,b,U',V',h₁,h₂,ne⟩
  · exact c
  · exfalso
    have := move size prim lengths still (v := 0) P ov (fun h => hu h.2) h₁
      (show σ.img y = (h ++ g) ++ b :: V' by rw [hy,h₂]; simp)
      (by rw [len_app]; linarith) ⟨lengths.1 a,by simpa using lengths.1 b⟩ (fun h => ne h.1)
    exact hu this.symm

theorem shorter_prefix {a b : Fin n} {U V : List (Fin n)} (P : Pair σ ℓ (a :: U) (b :: V) 0) (lt : ℓ a < ℓ b) :
    σ.img a <+: σ.img b := by
  have pos := lengths.1
  have hb := (lengths.one_lt_of_isPrimitive prim size)
  have la : len ℓ (σ.img a) = β*ℓ a := σ.len_img lengths a
  have lb : len ℓ (σ.img b) = β*ℓ b := σ.len_img lengths b
  have low : β*ℓ a < β*ℓ b := mul_lt_mul_of_pos_left lt (by linarith)
  have full (x : Fin n) : ∃ c g, σ.img x = c :: g := List.exists_cons_of_ne_nil
    (native_image_nonempty σ β (by linarith) ℓ lengths x)
  -- extend to the right
  obtain ⟨p₁,P⟩ := P.extend size prim lengths
  obtain ⟨p₂,P⟩ := P.extend size prim lengths
  obtain ⟨r,P⟩ := P.extend_right size prim lengths
  obtain ⟨a₁,a₂,U',eU⟩ : ∃ a₁ a₂ U', a :: U ++ [p₁] ++ [p₂] = a :: a₁ :: a₂ :: U' := by
    cases U with
    | nil => exact ⟨p₁,p₂,[],rfl⟩
    | cons x U =>
      cases U with
      | nil => exact ⟨x,p₁,[p₂],rfl⟩
      | cons y U => exact ⟨x,y,U ++ [p₁] ++ [p₂],rfl⟩
  obtain ⟨b₁,V',eV⟩ : ∃ b₁ V', b :: V ++ [r] = b :: b₁ :: V' := by
    cases V with
    | nil => exact ⟨r,[],rfl⟩
    | cons x V => exact ⟨x,V ++ [r],rfl⟩
  rw [eU,eV] at P
  rcases comp_or_split (σ.img a) (σ.img b) with c | ⟨w,e,d,g,s,hA,hB,ne⟩
  · rcases c with c | ⟨t,ht⟩
    · exact c
    · exfalso
      have := congrArg (len ℓ) ht
      rw [len_app,la,lb] at this
      linarith [len_nonneg pos t]
  · exfalso
    have ov₀ : IsOverlap ℓ (a,b,(0:ℝ)) := ⟨pos a,by simpa using pos b⟩
    have ab : a ≠ b := by rintro rfl; exact lt_irrefl _ lt
    have nc₀ : ¬ coincident (a,b,(0:ℝ)) := fun h => ab h.1
    have lA := la
    have lB := lb
    rw [hA,len_app,len_con] at lA
    rw [hB,len_app,len_con] at lB
    rcases lt_trichotomy (ℓ e) (ℓ d) with ed | ed | ed
    · -- the shorter image ends with `e`
      have g0 : g = [] := by
        cases g with
        | nil => rfl
        | cons e₂ g' =>
          exfalso
          have := move size prim lengths still (v := -ℓ e) P ov₀ nc₀ (show σ.img a = (w ++ [e]) ++ e₂ :: g' by rw [hA]; simp) hB
            (by rw [len_app,len_con]; simp [len]) ⟨by simpa using (neg_lt_zero.mpr (pos e)).trans (pos e₂),by simpa using ed⟩
            (fun h => by have := h.2; simp only at this; linarith [pos e])
          linarith [pos e]
      subst g0
      have z : len ℓ ([] : List (Fin n)) = 0 := by simp [len]
      rw [z] at lA
      have P₁ := P.left
      have ov₁ : IsOverlap ℓ (a₁,b,0 - ℓ a) := ⟨by simp only; linarith [pos a,pos a₁],by simp only; linarith⟩
      have nc₁ : ¬ coincident (a₁,b,0 - ℓ a) := fun h => by have := h.2; simp only at this; linarith [pos a]
      obtain ⟨c,g₁,hc⟩ := full a₁
      have lc : len ℓ (σ.img a₁) = β*ℓ a₁ := σ.len_img lengths a₁
      rw [hc,len_con] at lc
      have ea := move size prim lengths still (v := -ℓ e) P₁ ov₁ nc₁ (show σ.img a₁ = [] ++ c :: g₁ from hc) hB
        (by rw [z]; linarith) ⟨by simp only; linarith [pos e,pos c],by simp only; linarith⟩
        (fun h => by have := h.2; simp only at this; linarith [pos e])
      rcases lt_trichotomy (ℓ a + ℓ c) (ℓ d) with q | q | q
      · cases g₁ with
        | cons c₂ g₁ =>
          have := move size prim lengths still (v := -ℓ e - ℓ c) P₁ ov₁ nc₁ (show σ.img a₁ = [c] ++ c₂ :: g₁ from hc) hB
            (by rw [len_con,z]; linarith) ⟨by simp only; linarith [pos e,pos c,pos c₂],by simp only; linarith⟩
            (fun h => by have := h.2; simp only at this; linarith [pos e,pos c])
          linarith [pos c]
        | nil =>
          rw [z] at lc
          have P₂ := P₁.left
          have wide : ℓ a + ℓ a₁ < ℓ b := by
            by_contra! le
            have := mul_le_mul_of_nonneg_left le (show 0 ≤ β by linarith)
            linarith [len_nonneg pos s]
          have ov₂ : IsOverlap ℓ (a₂,b,0 - ℓ a - ℓ a₁) :=
            ⟨by simp only; linarith [pos a,pos a₁,pos a₂],by simp only; linarith⟩
          obtain ⟨c₂,g₂,hc₂⟩ := full a₂
          have := move size prim lengths still (v := -ℓ e - ℓ c) P₂ ov₂
            (fun h => by have := h.2; simp only at this; linarith [pos a,pos a₁])
            (show σ.img a₂ = [] ++ c₂ :: g₂ from hc₂) hB
            (by rw [z]; linarith) ⟨by simp only; linarith [pos e,pos c,pos c₂],by simp only; linarith⟩
            (fun h => by have := h.2; simp only at this; linarith [pos e,pos c])
          have eq : β * ℓ a₁ = ℓ a₁ := by linear_combination ea - this - lc
          exact (ne_of_gt (by exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hb (pos a₁)))) eq
      · exact length_sum_ne independent a c d q
      · cases s with
        | cons d₂ s =>
          have := move size prim lengths still (v := ℓ d - ℓ e) P₁ ov₁ nc₁ (show σ.img a₁ = [] ++ c :: g₁ from hc)
            (show σ.img b = (w ++ [d]) ++ d₂ :: s by rw [hB]; simp)
            (by rw [len_app,len_con,z]; linarith) ⟨by simp only; linarith,by simp only; linarith [pos d₂]⟩
            (fun h => by have := h.2; simp only at this; linarith)
          linarith [pos d]
        | nil =>
          rw [z] at lB
          have P₃ := P₁.right
          have narrow : ℓ b - ℓ a < ℓ a₁ := by
            by_contra! le
            have := mul_le_mul_of_nonneg_left le (show 0 ≤ β by linarith)
            linarith [len_nonneg pos g₁]
          have ov₃ : IsOverlap ℓ (a₁,b₁,0 - ℓ a + ℓ b) := ⟨by simp only; linarith,by simp only; linarith [pos b₁]⟩
          obtain ⟨f,k,hf⟩ := full b₁
          have := move size prim lengths still (v := ℓ d - ℓ e) P₃ ov₃
            (fun h => by have := h.2; simp only at this; linarith)
            (show σ.img a₁ = [] ++ c :: g₁ from hc) (show σ.img b₁ = [] ++ f :: k from hf)
            (by rw [z]; linarith) ⟨by simp only; linarith,by simp only; linarith [pos f]⟩
            (fun h => by have := h.2; simp only at this; linarith)
          have eq : β * (ℓ b - ℓ a) = ℓ b - ℓ a := by linear_combination this + lA - lB
          exact (ne_of_gt (by exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hb (sub_pos.mpr lt)))) eq
    · exact length_ne independent ne ed
    · cases s with
      | cons d₂ s =>
        have := move size prim lengths still (v := ℓ d) P ov₀ nc₀ hA (show σ.img b = (w ++ [d]) ++ d₂ :: s by rw [hB]; simp)
          (by rw [len_app,len_con]; simp [len]) ⟨ed,by simp only; linarith [pos d,pos d₂]⟩
          (fun h => by have := h.2; simp only at this; linarith [pos d])
        linarith [pos d]
      | nil =>
        have z : len ℓ ([] : List (Fin n)) = 0 := by simp [len]
        rw [z] at lB
        linarith [len_nonneg pos g]

/-- Inflated words that share an earlier tile agree as far as both go. -/
theorem inflate_comp (N : ℕ) :
    (∀ U V, U.length + V.length ≤ N → Pair σ ℓ U V 0 → Comp (U.flatMap σ.img) (V.flatMap σ.img)) ∧
    (∀ U V y u h t, U.length + V.length ≤ N → Pair σ ℓ U (y :: V) u → -ℓ y < u → u < 0 → σ.img y = h ++ t →
      β*u = -len ℓ h → Comp (U.flatMap σ.img) (t ++ V.flatMap σ.img)) := by
  have pos := lengths.1
  have hb : 0 < β := by linarith [(lengths.one_lt_of_isPrimitive prim size)]
  have li (x : Fin n) : len ℓ (σ.img x) = β*ℓ x := σ.len_img lengths x
  induction N with
  | zero =>
    constructor
    · intro U V h _
      have : U = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact Or.inl List.nil_prefix
    · intro U V y u h t hl _ _ _ _ _
      have : U = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact Or.inl List.nil_prefix
  | succ N ih =>
    obtain ⟨ih₁,ih₂⟩ := ih
    constructor
    · intro U V hl P
      cases U with
      | nil => exact Or.inl List.nil_prefix
      | cons x U =>
        cases V with
        | nil => exact Or.inr List.nil_prefix
        | cons y V =>
          simp only [List.length_cons] at hl
          have main : ∀ {x y : Fin n} {U V : List (Fin n)}, U.length + V.length ≤ N → Pair σ ℓ (x :: U) (y :: V) 0 →
              ℓ x < ℓ y → Comp ((x :: U).flatMap σ.img) ((y :: V).flatMap σ.img) := by
            intro x y U V hl P lt
            obtain ⟨t,ht⟩ := shorter_prefix size prim lengths independent still P lt
            have c := ih₂ U V y (0 - ℓ x) (σ.img x) t hl P.left (by linarith) (by linarith [pos x]) ht.symm (by rw [li]; ring)
            rw [List.flatMap_cons,List.flatMap_cons,← ht,List.append_assoc]
            exact c.append _
          by_cases e : x = y
          · subst e
            rw [List.flatMap_cons,List.flatMap_cons]
            have P' := P.left.right
            rw [zero_sub,neg_add_cancel] at P'
            exact (ih₁ U V (by omega) P').append _
          · rcases lt_or_gt_of_ne (length_ne independent e) with lt | lt
            · exact main (by omega) P lt
            · have Q := P.symm
              rw [neg_zero] at Q
              exact (main (by omega) Q lt).symm
    · intro U V y u h t hl P lo hi hy hu
      cases U with
      | nil => exact Or.inl List.nil_prefix
      | cons x U =>
        simp only [List.length_cons] at hl
        have ov : IsOverlap ℓ (x,y,u) := ⟨by simp only; linarith [pos x],lo⟩
        have ly := li y
        rw [hy,len_app] at ly
        rw [List.flatMap_cons]
        rcases agree size prim lengths still P ov hi.ne hy hu with ⟨t',ht⟩ | ⟨t',ht⟩
        · have lt : len ℓ t = len ℓ (σ.img x) + len ℓ t' := by rw [← ht,len_app]
          rw [← ht,List.append_assoc]
          refine Comp.append _ ?_
          cases t' with
          | nil =>
            have z : len ℓ ([] : List (Fin n)) = 0 := by simp [len]
            rw [z,li] at lt
            have same : u - ℓ x + ℓ y = 0 := by
              have : β*(u - ℓ x + ℓ y) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left hb.ne'
            have P' := P.left.right
            rw [same] at P'
            simpa using ih₁ U V (by omega) P'
          | cons k t' =>
            refine ih₂ U V y (u - ℓ x) (h ++ σ.img x) (k :: t') (by omega) P.left ?_ (by linarith [pos x])
              (by rw [hy,← ht]; simp) (by rw [len_app,li]; linarith)
            by_contra! le
            rw [len_con,li] at lt
            have := mul_le_mul_of_nonneg_left le hb.le
            linarith [pos k,len_nonneg pos t']
        · have lt : len ℓ (σ.img x) = len ℓ t + len ℓ t' := by rw [← ht,len_app]
          rw [← ht,List.append_assoc]
          refine Comp.append _ ?_
          cases t' with
          | nil =>
            have z : len ℓ ([] : List (Fin n)) = 0 := by simp [len]
            rw [z,li] at lt
            have same : u - ℓ x + ℓ y = 0 := by
              have : β*(u - ℓ x + ℓ y) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left hb.ne'
            have P' := P.left.right
            rw [same] at P'
            simpa using ih₁ U V (by omega) P'
          | cons k t' =>
            refine (ih₂ V U x (-(u + ℓ y)) t (k :: t') (by omega) P.right.symm ?_ (by linarith) ht.symm (by linarith)).symm
            by_contra! le
            rw [len_con,li] at lt
            have := mul_le_mul_of_nonneg_left le hb.le
            linarith [pos k,len_nonneg pos t']

/-- After one inflation every return is a period to the right. -/
theorem period_right {c : Fin n} {R Q : List (Fin n)} (legal : σ.LegalWord ((c :: R) ++ (c :: Q))) :
    ∀ i, i + ((c :: R).flatMap σ.img).length < (((c :: R) ++ (c :: Q)).flatMap σ.img).length →
      (((c :: R) ++ (c :: Q)).flatMap σ.img)[i + ((c :: R).flatMap σ.img).length]? =
        (((c :: R) ++ (c :: Q)).flatMap σ.img)[i]? := by
  have P : Pair σ ℓ (R ++ c :: Q) Q 0 :=
    ⟨c,[],[],by simpa using legal,legal_infix legal ⟨c :: R,[],by simp⟩,by simp⟩
  have comp := ((inflate_comp size prim lengths independent still _).1 _ _ le_rfl P).append (σ.img c)
  rw [← List.flatMap_cons,← List.flatMap_cons,← List.cons_append] at comp
  rw [List.flatMap_append] at comp ⊢
  obtain ⟨v,hv⟩ : ∃ v, v = (c :: R).flatMap σ.img := ⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = (c :: Q).flatMap σ.img := ⟨_,rfl⟩
  rw [← hv,← hZ] at comp ⊢
  have v0 : 0 < v.length := by
    have := σ.len_img_pos lengths (by linarith [(lengths.one_lt_of_isPrimitive prim size)]) c
    rw [hv,List.flatMap_cons,List.length_append]
    omega
  have pre : Z <+: v ++ Z := by
    rcases comp with h | h
    · have := h.length_le
      rw [List.length_append] at this
      omega
    · exact h
  intro i hi
  rw [List.length_append] at hi
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  obtain ⟨t,ht⟩ := pre
  rw [← ht,List.getElem?_append_left (by omega)]

end
/-- Some unmatched overlap has an unmatched child with a different offset. -/
theorem not_still (size : 2 ≤ n) (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) : ¬ Still σ β ℓ := by
  classical
  intro still
  have hb : 0 < β := by linarith [(lengths.one_lt_of_isPrimitive prim size)]
  have a₀ : Fin n := ⟨0,by omega⟩
  have hne := fun a => σ.len_img_pos lengths hb a
  obtain ⟨k,hk⟩ := long size prim lengths a₀ (n+1)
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
  obtain ⟨d,t,hd⟩ : ∃ d t, σ.img c = d::t := List.exists_cons_of_length_pos (hne c)
  have e' : σ.iter (k+1) a₀ = P.flatMap σ.img ++ ((d::(t ++ R.flatMap σ.img)) ++ (d::(t ++ Q.flatMap σ.img))) := by
    rw [PisotSpec.Subst.iter_succ,e]
    simp [List.flatMap_append,List.flatMap_cons,hd]
  let R' := t ++ R.flatMap σ.img
  have up : d::R' = (c::R).flatMap σ.img := by simp [R',List.flatMap_cons,hd]
  obtain ⟨N₁,h₁⟩ := recurs prim lengths (z := (c::R) ++ [c])
    ⟨k,a₀,P,Q,by rw [e]; simp⟩
  obtain ⟨N₂,h₂⟩ := recurs prim lengths (z := (d::R') ++ [d])
    ⟨k+1,a₀,P.flatMap σ.img,t ++ Q.flatMap σ.img,by rw [e']; simp [R']⟩
  let v := (c::R).flatMap σ.img
  let v' := (d::R').flatMap σ.img
  let N := N₁ + N₂
  let L := Finset.univ.sup fun a => (σ.img a).length
  have hL (a : Fin n) : (σ.img a).length ≤ L := Finset.le_sup (f := fun a => (σ.img a).length) (Finset.mem_univ a)
  obtain ⟨m,hm⟩ := long size prim lengths a₀ (N + (L*N + (v.length + v'.length + v'.length*v.length)))
  obtain ⟨X,hX⟩ : ∃ X, X = σ.iter m a₀ := ⟨_,rfl⟩
  rw [← hX] at hm
  have legal : σ.LegalWord X := ⟨m,a₀,by rw [hX]⟩
  have tk : (X.take N).length = N := by rw [List.length_take]; omega
  have legalN : σ.LegalWord (X.take N) := legal_infix legal (List.take_prefix _ _).isInfix
  obtain ⟨A₁,B₁,f₁⟩ := h₁ _ legalN (by rw [tk]; omega)
  obtain ⟨A₂,B₂,f₂⟩ := h₂ _ legalN (by rw [tk]; omega)
  have w₁ : X = A₁ ++ ((c::R) ++ (c::(B₁ ++ X.drop N))) := by
    conv_lhs => rw [← List.take_append_drop N X,← f₁]
    simp
  have w₂ : X = A₂ ++ ((d::R') ++ (d::(B₂ ++ X.drop N))) := by
    conv_lhs => rw [← List.take_append_drop N X,← f₂]
    simp
  have a₁ : A₁.length ≤ N := by
    have := congrArg List.length f₁
    rw [tk,List.length_append,List.length_append] at this
    omega
  have a₂ : A₂.length ≤ N := by
    have := congrArg List.length f₂
    rw [tk,List.length_append,List.length_append] at this
    omega
  have p₁ := period_right size prim lengths independent still (legal_infix legal ⟨A₁,[],by rw [List.append_nil]; exact w₁.symm⟩)
  have p₂ := period_right size prim lengths independent still (legal_infix legal ⟨A₂,[],by rw [List.append_nil]; exact w₂.symm⟩)
  let T := X.flatMap σ.img
  have big : N + (L*N + (v.length + v'.length + v'.length*v.length)) ≤ T.length := hm.trans (le_flat_length σ hne X)
  have s₁ : T = A₁.flatMap σ.img ++ ((c::R) ++ (c::(B₁ ++ X.drop N))).flatMap σ.img := by
    rw [← List.flatMap_append,← w₁]
  have s₂ : T = A₂.flatMap σ.img ++ ((d::R') ++ (d::(B₂ ++ X.drop N))).flatMap σ.img := by
    rw [← List.flatMap_append,← w₂]
  have l₁ : (A₁.flatMap σ.img).length ≤ L*N := (flat_length σ hL A₁).trans (Nat.mul_le_mul_left _ a₁)
  have l₂ : (A₂.flatMap σ.img).length ≤ L*N := (flat_length σ hL A₂).trans (Nat.mul_le_mul_left _ a₂)
  have count (b : Fin n) : v'.length*v.count b = v.length*v'.count b := by
    obtain ⟨q₁,i₁⟩ := window_drop (v := v) s₁ List.flatMap_append p₁ (m := L*N) l₁ (by omega) b
    obtain ⟨q₂,i₂⟩ := window_drop (v := v') s₂ List.flatMap_append p₂ (m := L*N) l₂ (by omega) b
    have room : v'.length*v.length ≤ (T.drop (L*N)).length := by
      rw [List.length_drop]
      omega
    have m₁ := window_mul q₁ b v'.length room
    have m₂ := window_mul q₂ b v.length (by rw [mul_comm]; exact room)
    rw [i₁] at m₁
    rw [i₂,mul_comm v.length] at m₂
    rw [← m₁,m₂]
  have image : v' = v.flatMap σ.img := by simp only [v',v,up]
  have vd : v = d::R' := up.symm
  -- pairing the counts with the left eigenvector `ℓ` makes `β` the ratio of the return lengths
  have c₁ (b : Fin n) : (v'.count b : ℝ) = ∑ a, (σ.mat b a : ℝ) * (v.count a : ℝ) := by
    rw [image]
    have := σ.count_flatMap b v
    exact_mod_cast this
  have c₂ (b : Fin n) : (v'.length : ℝ) * v.count b = v.length * v'.count b := by exact_mod_cast count b
  let T : ℝ := ∑ a, ℓ a * (v.count a : ℝ)
  have T0 : 0 < T := by
    have hd : 0 < (v.count d : ℝ) := by rw [vd, List.count_cons_self]; positivity
    calc (0 : ℝ) < ℓ d * (v.count d : ℝ) := mul_pos (lengths.1 d) hd
      _ ≤ T := Finset.single_le_sum (f := fun a => ℓ a * (v.count a : ℝ))
          (fun a _ => mul_nonneg (lengths.1 a).le (Nat.cast_nonneg _)) (Finset.mem_univ d)
  have viaImage : ∑ b, ℓ b * (v'.count b : ℝ) = β * T := by
    calc ∑ b, ℓ b * (v'.count b : ℝ) = ∑ b, ∑ a, ℓ b * (σ.mat b a : ℝ) * (v.count a : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [c₁ b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, (∑ b, ℓ b * (σ.mat b a : ℝ)) * (v.count a : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
      _ = β * T := by
          simp only [T, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [← lengths.2 a]; ring
  have viaCount : (v.length : ℝ) * ∑ b, ℓ b * (v'.count b : ℝ) = v'.length * T := by
    simp only [T, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by linear_combination ℓ b * (c₂ b).symm
  have L0 : (0 : ℝ) < v.length := by rw [vd, List.length_cons]; positivity
  have hβ : β = ((v'.length / v.length : ℚ) : ℝ) := by
    rw [viaImage] at viaCount
    push_cast
    rw [eq_div_iff L0.ne']
    exact mul_right_cancel₀ T0.ne' (by rw [← viaCount]; ring)
  exact (irrational_of_independent size prim lengths independent).ne_rat _ hβ

end Foundations.Substitutions.Model.OffsetMotion

namespace Foundations.Substitutions.Model.PisotMassGap

open PisotSpec PisotSpec.Subst PisotSpec.OverlapCoincidence PairedOccurrenceEnumeration
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section Packet

variable (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
  (lengths : σ.LengthVec β ℓ)

/-- The least eigenvalue of the native Hamiltonian is positive. -/
theorem ground_energy_pos (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) : letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
    ∀ [Nonempty (packet one_le finite lengths).NC], 0 < (packet one_le finite lengths).neutralGroundEnergy := by
  let := nodeFintype finite
  let := Classical.decEq (Node σ β ℓ)
  intro _
  exact (packet one_le finite lengths).neutral_ground_positive_iff_access.mpr (access one_le finite lengths noTrap)

end Packet
section Gap

variable (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
  (lengths : σ.LengthVec β ℓ)

/-- The unmatched overlaps grow strictly more slowly than the tiling. -/
theorem transfer_gap (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) : letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
    ∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < β - ρ ∧ ∀ (μ : ℂ) (f : (packet one_le finite lengths).NC → ℂ), f ≠ 0 →
      (∀ i, ∑ j, ((packet one_le finite lengths).ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ := by
  let := nodeFintype finite
  let := Classical.decEq (Node σ β ℓ)
  obtain ⟨ρ,h0,h1,h⟩ := transfer_radius (packet one_le finite lengths) (access one_le finite lengths noTrap)
  exact ⟨ρ,h0,sub_pos.mpr h1,h⟩

end Gap

/-- **The native mass gap in full generality.** For every expanding substitution whose realized
overlaps are finite and trap free and include an unmatched one (every Pisot substitution through
`realized_finite` and any fork producing `TrapFree`; no irreducibility, any determinant): the native
overlap Hamiltonian has a positive least eigenvalue, the unmatched overlaps grow strictly slower than
the tiling, and the native mass gap is positive exactly when the native velocity is not zero. -/
theorem packet_gap (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
    (lengths : σ.LengthVec β ℓ) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ)
    (unmatched : ∃ o, σ.RealOverlap β ℓ o ∧ ¬ coincident o) :
    letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
    ∃ _ : Nonempty (packet one_le finite lengths).NC,
      0 < (packet one_le finite lengths).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < β - ρ ∧ ∀ (μ : ℂ) (f : (packet one_le finite lengths).NC → ℂ), f ≠ 0 →
        (∀ i, ∑ j, ((packet one_le finite lengths).ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ) ∧
      (0 < massGap (packet one_le finite lengths) ↔ velocity (packet one_le finite lengths) ≠ 0) := by
  let := nodeFintype finite
  let := Classical.decEq (Node σ β ℓ)
  have ne := nc_nonempty one_le finite lengths unmatched
  exact ⟨ne,ground_energy_pos one_le finite lengths noTrap,transfer_gap one_le finite lengths noTrap,
    massGap_pos_iff _ (access one_le finite lengths noTrap)⟩

end Foundations.Substitutions.Model.PisotMassGap

namespace Foundations.Substitutions.Model.NativeMass

open PisotSpec PisotSpec.Subst PisotMassGap PairedOccurrenceEnumeration

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section Pisot

variable (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (lengths : σ.LengthVec β ℓ)

/-- The native velocity is nonzero for every primitive expanding substitution on at least two letters
whose lengths are independent over `ℤ` (no irreducibility, no determinant hypothesis). -/
theorem velocity_ne_zero (prim : σ.mat.IsPrimitive) (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) (size : 2 ≤ n) : letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
    velocity (packet one_le finite lengths) ≠ 0 := by
  let _ := nodeFintype finite
  let _ := Classical.decEq (Node σ β ℓ)
  intro zero
  let C := packet one_le finite lengths
  have hb := zero_lt_one.trans_le one_le
  have no (i : Node σ β ℓ) : C.coincidence i = false ↔ ¬ coincident i.1 := by
    rw [← coincidence_iff one_le finite lengths i,Bool.not_eq_true]
  apply OffsetMotion.not_still size prim lengths independent
  intro o c ro no' child nc
  have rc := realOverlap_child_realized σ β hb ℓ lengths ro child
  by_contra ne
  let a : C.NC := ⟨⟨o,ro⟩,(no _).mpr no'⟩
  let b : C.NC := ⟨⟨c,rc⟩,(no _).mpr nc⟩
  obtain ⟨e,he,eq⟩ := mem_of_child child
  have hit : C.target a.val e.1 = b.val := C.state_injective ((C.child_normalises a.val e he).symm.trans eq)
  have positive : 0 < C.neutralSurvival a b := C.full_entry_positive_of_child a.val b.val ⟨e,he,hit⟩
  have z := edge_of_velocity_zero C zero a b (by
    change c.2.2 - 0 ≠ o.2.2 - 0
    rwa [sub_zero,sub_zero])
  exact positive.ne' z

/-- **The native mass gap is positive** for every primitive expanding substitution on at least two
letters whose realized overlaps are finite and trap free and whose lengths are independent over `ℤ`
(no irreducibility, no determinant hypothesis). -/
theorem massGap_pos (prim : σ.mat.IsPrimitive) (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ)
    (size : 2 ≤ n) : letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
    ∃ _ : Nonempty (packet one_le finite lengths).NC, 0 < massGap (packet one_le finite lengths) := by
  let _ := nodeFintype finite
  let _ := Classical.decEq (Node σ β ℓ)
  have ne := nc_nonempty one_le finite lengths (UnmatchedOverlap.exists_unmatched (by omega) prim lengths
    (UnmatchedOverlap.irrational_of_independent size prim lengths independent))
  exact ⟨ne,(massGap_pos_iff _ (access one_le finite lengths noTrap)).mpr
    (velocity_ne_zero one_le finite lengths prim independent size)⟩

/-- Every invertible Pisot substitution meets the criteria of `massGap_pos`, with its Perron
eigenvalue and a positive left eigenvector. -/
theorem invertiblePisot_massGap (size : 2 ≤ n) (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
      (lengths : σ.LengthVec β ℓ),
      letI := nodeFintype finite; letI := Classical.decEq (Node σ β ℓ)
      ∃ _ : Nonempty (packet one_le finite lengths).NC, 0 < massGap (packet one_le finite lengths) := by
  obtain ⟨det,β,pisot⟩ := hσ
  obtain ⟨ℓ,lengths⟩ := Resolution.exists_lengthVec det pisot
  have finite := OverlapCoincidence.realized_finite pisot lengths
  exact ⟨β,ℓ,pisot.2.1.le,finite,lengths,massGap_pos pisot.2.1.le finite lengths
    (σ.invertiblePisot_isPrimitive ⟨det,β,pisot⟩) (σ.lam_injective_of_invertiblePisot ⟨det,β,pisot⟩ pisot lengths)
    (PisotSpec.SplitSlow.no_real_trap_of_det_ne_zero pisot lengths det) size⟩

end Pisot

end Foundations.Substitutions.Model.NativeMass

#print axioms Foundations.Substitutions.Model.PisotMassGap.packet_gap
#print axioms Foundations.Substitutions.Model.NativeMass.massGap_pos
#print axioms Foundations.Substitutions.Model.NativeMass.invertiblePisot_massGap

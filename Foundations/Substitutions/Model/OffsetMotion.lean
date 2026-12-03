import Foundations.Substitutions.Model.UnmatchedOverlap

/-! Some unmatched overlap has an unmatched child with a different offset.

Suppose not. Compare two legal words that share their first letter, and inflate both. Every
step of the comparison would be an agreement, since a disagreement puts an unmatched child with
offset zero, or with a shifted offset, under an unmatched parent. So the inflated words agree
as far as the shorter one goes, and every return becomes a period. A return and its image give
periods whose letter counts are proportional, which makes the counts a rational eigenvector. -/

namespace Foundations.Substitutions.Model.OffsetMotion

open PisotSpec PisotSpec.Subst PisotSpec.StaggeredReturnFamily UnmatchedOverlap
open SpectralBridge.PisotMismatch (recurs iter_bound legal_infix)

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem len_app (ℓ : Fin n → ℝ) (u v : List (Fin n)) : len ℓ (u ++ v) = len ℓ u + len ℓ v := by simp [len]

theorem len_con (ℓ : Fin n → ℝ) (a : Fin n) (w : List (Fin n)) : len ℓ (a :: w) = ℓ a + len ℓ w := by simp [len]

theorem len_nonneg (pos : ∀ a, 0 < ℓ a) (w : List (Fin n)) : 0 ≤ len ℓ w := by
  induction w with
  | nil => simp [len]
  | cons a w ih => rw [len_con]; linarith [pos a]

theorem pos_app (ℓ : Fin n → ℝ) (g h : List (Fin n)) : pos ℓ (g ++ h) g.length = len ℓ g := by
  simp [pos,len]

/-- Subtiles after given prefixes of the images. -/
theorem child_of_split {x y e d : Fin n} {u v : ℝ} {g g' h h' : List (Fin n)} (hx : σ.img x = g ++ e :: g')
    (hy : σ.img y = h ++ d :: h') (hv : v = β*u + len ℓ h - len ℓ g) (ov : IsOverlap ℓ (e,d,v)) :
    σ.IsChild β ℓ (x,y,u) (e,d,v) := by
  refine ⟨g.length,h.length,by simp [hx],by simp [hy],?_,ov⟩
  simp only [hx,hy,pos_app,hv]
  simp

/-- Two words that continue legal words with a common earlier tile; `v` starts at `u` relative to the first. -/
def Pair (σ : Subst n) (ℓ : Fin n → ℝ) (U V : List (Fin n)) (u : ℝ) : Prop :=
  ∃ c p q, σ.LegalWord (c :: (p ++ U)) ∧ σ.LegalWord (c :: (q ++ V)) ∧ u = len ℓ q - len ℓ p

theorem Pair.symm {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) : Pair σ ℓ V U (-u) := by
  obtain ⟨c,p,q,hU,hV,rfl⟩ := h
  exact ⟨c,q,p,hV,hU,by ring⟩

theorem Pair.left {x : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ (x :: U) V u) : Pair σ ℓ U V (u - ℓ x) := by
  obtain ⟨c,p,q,hU,hV,rfl⟩ := h
  refine ⟨c,p ++ [x],q,by simpa using hU,hV,?_⟩
  rw [len_app,len_con]
  simp [len]
  ring

theorem Pair.right {y : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U (y :: V) u) : Pair σ ℓ U V (u + ℓ y) := by
  have := h.symm.left.symm
  rwa [show -(-u - ℓ y) = u + ℓ y by ring] at this

theorem Pair.prefix {U V U' V' : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) (hU : U' <+: U) (hV : V' <+: V) :
    Pair σ ℓ U' V' u := by
  obtain ⟨s,rfl⟩ := hU
  obtain ⟨t,rfl⟩ := hV
  obtain ⟨c,p,q,h₁,h₂,e⟩ := h
  exact ⟨c,p,q,legal_infix h₁ ⟨[],s,by simp⟩,legal_infix h₂ ⟨[],t,by simp⟩,e⟩

section

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)
include pisot det lengths

theorem irred : σ.IrredPisot := ⟨det,β,pisot⟩

theorem Pair.real {x y : Fin n} {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) : σ.RealOverlap β ℓ (x,y,u) := by
  obtain ⟨p₀,primitive⟩ := σ.iter_mem_of_isPrimitive (σ.irredPisot_isPrimitive ⟨det,β,pisot⟩)
  refine (σ.realOverlap_iff_patches (native_image_nonempty σ β (zero_lt_one.trans pisot.2.1) ℓ lengths) primitive β ℓ _).mpr ?_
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
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L*roof/ℓ a) pisot.2.1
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
  obtain ⟨N,hN⟩ := recurs pisot det lengths hz
  obtain ⟨k,hk⟩ := long pisot det lengths a (N+1)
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
  obtain ⟨a,ha⟩ := legal_extend pisot det lengths c hU
  exact ⟨a,c,p,q,by simpa using ha,hV,e⟩

theorem Pair.extend_right {U V : List (Fin n)} {u : ℝ} (h : Pair σ ℓ U V u) : ∃ b, Pair σ ℓ U (V ++ [b]) u := by
  obtain ⟨b,hb⟩ := Pair.extend pisot det lengths h.symm
  have := hb.symm
  rw [neg_neg] at this
  exact ⟨b,this⟩

/-- Lengths of distinct letters differ. -/
theorem length_ne {a b : Fin n} (ne : a ≠ b) : ℓ a ≠ ℓ b := by
  intro h
  have z := σ.lam_injective_of_irredPisot ⟨det,β,pisot⟩ pisot lengths
    (fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0)) (by
      simp [mul_sub,Finset.sum_sub_distrib,h])
  have := congrFun z a
  simp [ne] at this

/-- No length is the sum of two lengths. -/
theorem length_sum_ne (a c d : Fin n) : ℓ a + ℓ c ≠ ℓ d := by
  intro h
  have z := σ.lam_injective_of_irredPisot ⟨det,β,pisot⟩ pisot lengths
    (fun k => (if k = a then 1 else 0) + (if k = c then 1 else 0) - (if k = d then 1 else 0)) (by
      simp [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      linarith)
  have total : ∑ k : Fin n, ((if k = a then (1:ℤ) else 0) + (if k = c then 1 else 0) - (if k = d then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun k _ => congrFun z k
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib] at total

end

/-- Every unmatched child of an unmatched overlap has the same offset. -/
def Still (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∀ o c, σ.RealOverlap β ℓ o → ¬ coincident o → σ.IsChild β ℓ o c → ¬ coincident c → c.2.2 = o.2.2

/-- One of the words is a prefix of the other. -/
def Comp {A : Type*} (U V : List A) : Prop := U <+: V ∨ V <+: U

theorem Comp.symm {A : Type*} {U V : List A} (h : Comp U V) : Comp V U := Or.symm h

theorem Comp.append {A : Type*} (g : List A) {U V : List A} (h : Comp U V) : Comp (g ++ U) (g ++ V) := by
  rcases h with h | h
  · exact Or.inl ((List.prefix_append_right_inj g).mpr h)
  · exact Or.inr ((List.prefix_append_right_inj g).mpr h)

theorem comp_or_split {A : Type*} (U V : List A) : Comp U V ∨
    ∃ g a b U' V', U = g ++ a :: U' ∧ V = g ++ b :: V' ∧ a ≠ b := by
  induction U generalizing V with
  | nil => exact Or.inl (Or.inl List.nil_prefix)
  | cons x U ih =>
    cases V with
    | nil => exact Or.inl (Or.inr List.nil_prefix)
    | cons y V =>
      by_cases e : x = y
      · subst e
        rcases ih V with h | ⟨g,a,b,U',V',rfl,rfl,ne⟩
        · exact Or.inl (Comp.append [x] h)
        · exact Or.inr ⟨x :: g,a,b,U',V',rfl,rfl,ne⟩
      · exact Or.inr ⟨[],x,y,U,V,rfl,rfl,e⟩

section

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ) (still : Still σ β ℓ)
include pisot det lengths still

theorem move {x y e d : Fin n} {U V g g' h h' : List (Fin n)} {u v : ℝ} (P : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) (nc : ¬ coincident (x,y,u)) (hx : σ.img x = g ++ e :: g') (hy : σ.img y = h ++ d :: h')
    (hv : v = β*u + len ℓ h - len ℓ g) (ovc : IsOverlap ℓ (e,d,v)) (ncc : ¬ coincident (e,d,v)) : v = u :=
  still _ _ (P.real pisot det lengths ov) nc (child_of_split hx hy hv ovc) ncc

/-- Below an overlap with nonzero offset, words starting at the same place agree. -/
theorem agree {x y : Fin n} {U V h t : List (Fin n)} {u : ℝ} (P : Pair σ ℓ (x :: U) (y :: V) u)
    (ov : IsOverlap ℓ (x,y,u)) (hu : u ≠ 0) (hy : σ.img y = h ++ t) (e : β*u = -len ℓ h) : Comp (σ.img x) t := by
  rcases comp_or_split (σ.img x) t with c | ⟨g,a,b,U',V',h₁,h₂,ne⟩
  · exact c
  · exfalso
    have := move pisot det lengths still (v := 0) P ov (fun h => hu h.2) h₁
      (show σ.img y = (h ++ g) ++ b :: V' by rw [hy,h₂]; simp)
      (by rw [len_app]; linarith) ⟨lengths.1 a,by simpa using lengths.1 b⟩ (fun h => ne h.1)
    exact hu this.symm

theorem shorter_prefix {a b : Fin n} {U V : List (Fin n)} (P : Pair σ ℓ (a :: U) (b :: V) 0) (lt : ℓ a < ℓ b) :
    σ.img a <+: σ.img b := by
  have pos := lengths.1
  have hb := pisot.2.1
  have la : len ℓ (σ.img a) = β*ℓ a := σ.len_img lengths a
  have lb : len ℓ (σ.img b) = β*ℓ b := σ.len_img lengths b
  have low : β*ℓ a < β*ℓ b := mul_lt_mul_of_pos_left lt (by linarith)
  have full (x : Fin n) : ∃ c g, σ.img x = c :: g := List.exists_cons_of_ne_nil
    (native_image_nonempty σ β (by linarith) ℓ lengths x)
  -- extend to the right
  obtain ⟨p₁,P⟩ := P.extend pisot det lengths
  obtain ⟨p₂,P⟩ := P.extend pisot det lengths
  obtain ⟨r,P⟩ := P.extend_right pisot det lengths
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
          have := move pisot det lengths still (v := -ℓ e) P ov₀ nc₀ (show σ.img a = (w ++ [e]) ++ e₂ :: g' by rw [hA]; simp) hB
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
      have ea := move pisot det lengths still (v := -ℓ e) P₁ ov₁ nc₁ (show σ.img a₁ = [] ++ c :: g₁ from hc) hB
        (by rw [z]; linarith) ⟨by simp only; linarith [pos e,pos c],by simp only; linarith⟩
        (fun h => by have := h.2; simp only at this; linarith [pos e])
      rcases lt_trichotomy (ℓ a + ℓ c) (ℓ d) with q | q | q
      · cases g₁ with
        | cons c₂ g₁ =>
          have := move pisot det lengths still (v := -ℓ e - ℓ c) P₁ ov₁ nc₁ (show σ.img a₁ = [c] ++ c₂ :: g₁ from hc) hB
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
          have := move pisot det lengths still (v := -ℓ e - ℓ c) P₂ ov₂
            (fun h => by have := h.2; simp only at this; linarith [pos a,pos a₁])
            (show σ.img a₂ = [] ++ c₂ :: g₂ from hc₂) hB
            (by rw [z]; linarith) ⟨by simp only; linarith [pos e,pos c,pos c₂],by simp only; linarith⟩
            (fun h => by have := h.2; simp only at this; linarith [pos e,pos c])
          nlinarith [pos a₁]
      · exact length_sum_ne pisot det lengths a c d q
      · cases s with
        | cons d₂ s =>
          have := move pisot det lengths still (v := ℓ d - ℓ e) P₁ ov₁ nc₁ (show σ.img a₁ = [] ++ c :: g₁ from hc)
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
          have := move pisot det lengths still (v := ℓ d - ℓ e) P₃ ov₃
            (fun h => by have := h.2; simp only at this; linarith)
            (show σ.img a₁ = [] ++ c :: g₁ from hc) (show σ.img b₁ = [] ++ f :: k from hf)
            (by rw [z]; linarith) ⟨by simp only; linarith,by simp only; linarith [pos f]⟩
            (fun h => by have := h.2; simp only at this; linarith)
          nlinarith
    · exact length_ne pisot det lengths ne ed
    · cases s with
      | cons d₂ s =>
        have := move pisot det lengths still (v := ℓ d) P ov₀ nc₀ hA (show σ.img b = (w ++ [d]) ++ d₂ :: s by rw [hB]; simp)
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
  have hb : 0 < β := by linarith [pisot.2.1]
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
            obtain ⟨t,ht⟩ := shorter_prefix pisot det lengths still P lt
            have c := ih₂ U V y (0 - ℓ x) (σ.img x) t hl P.left (by linarith) (by linarith [pos x]) ht.symm (by rw [li]; ring)
            rw [List.flatMap_cons,List.flatMap_cons,← ht,List.append_assoc]
            exact c.append _
          by_cases e : x = y
          · subst e
            rw [List.flatMap_cons,List.flatMap_cons]
            have P' := P.left.right
            rw [zero_sub,neg_add_cancel] at P'
            exact (ih₁ U V (by omega) P').append _
          · rcases lt_or_gt_of_ne (length_ne pisot det lengths e) with lt | lt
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
        rcases agree pisot det lengths still P ov hi.ne hy hu with ⟨t',ht⟩ | ⟨t',ht⟩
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
  have comp := ((inflate_comp pisot det lengths still _).1 _ _ le_rfl P).append (σ.img c)
  rw [← List.flatMap_cons,← List.flatMap_cons,← List.cons_append] at comp
  rw [List.flatMap_append] at comp ⊢
  obtain ⟨v,hv⟩ : ∃ v, v = (c :: R).flatMap σ.img := ⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = (c :: Q).flatMap σ.img := ⟨_,rfl⟩
  rw [← hv,← hZ] at comp ⊢
  have v0 : 0 < v.length := by
    have := σ.len_img_pos lengths (by linarith [pisot.2.1]) c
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

/-- A period to the right of a place also holds after dropping more letters. -/
theorem window_drop {X F Y v Q : List (Fin n)} (e : X = F ++ Y) (hY : Y = v ++ Q)
    (per : ∀ i, i + v.length < Y.length → Y[i+v.length]? = Y[i]?) {m : ℕ} (hF : F.length ≤ m)
    (hm : m + v.length ≤ X.length) (b : Fin n) :
    (∀ i, i + v.length < (X.drop m).length → (X.drop m)[i+v.length]? = (X.drop m)[i]?) ∧
      window (X.drop m) b 0 v.length = v.count b := by
  have d : X.drop m = Y.drop (m - F.length) := by
    rw [e,List.drop_append,List.drop_of_length_le hF,List.nil_append]
  have l : X.length = F.length + Y.length := by rw [e,List.length_append]
  rw [d]
  constructor
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem?_drop,List.getElem?_drop,← add_assoc]
    exact per _ (by omega)
  · have s := window_slide per b (m - F.length) (by omega)
    have w : window Y b 0 v.length = v.count b := by
      have := window_infix [] v Q b
      rw [List.nil_append,← hY] at this
      exact this
    rw [← w,← s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getElem?_drop,zero_add]

theorem flat_length (σ : Subst n) {L : ℕ} (hL : ∀ a, (σ.img a).length ≤ L) (A : List (Fin n)) :
    (A.flatMap σ.img).length ≤ L*A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := hL a
    nlinarith

theorem le_flat_length (σ : Subst n) (hne : ∀ a, 0 < (σ.img a).length) (A : List (Fin n)) :
    A.length ≤ (A.flatMap σ.img).length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := hne a
    omega

/-- Some unmatched overlap has an unmatched child with a different offset. -/
theorem not_still (size : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly)) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) : ¬ Still σ β ℓ := by
  classical
  intro still
  have hb : 0 < β := by linarith [pisot.2.1]
  have a₀ : Fin n := ⟨0,by omega⟩
  have hne := fun a => σ.len_img_pos lengths hb a
  obtain ⟨k,hk⟩ := long pisot det lengths a₀ (n+1)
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
  obtain ⟨N₁,h₁⟩ := recurs pisot det lengths (z := (c::R) ++ [c])
    ⟨k,a₀,P,Q,by rw [e]; simp⟩
  obtain ⟨N₂,h₂⟩ := recurs pisot det lengths (z := (d::R') ++ [d])
    ⟨k+1,a₀,P.flatMap σ.img,t ++ Q.flatMap σ.img,by rw [e']; simp [R']⟩
  let v := (c::R).flatMap σ.img
  let v' := (d::R').flatMap σ.img
  let N := N₁ + N₂
  let L := Finset.univ.sup fun a => (σ.img a).length
  have hL (a : Fin n) : (σ.img a).length ≤ L := Finset.le_sup (f := fun a => (σ.img a).length) (Finset.mem_univ a)
  obtain ⟨m,hm⟩ := long pisot det lengths a₀ (N + (L*N + (v.length + v'.length + v'.length*v.length)))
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
  have p₁ := period_right pisot det lengths still (legal_infix legal ⟨A₁,[],by rw [List.append_nil]; exact w₁.symm⟩)
  have p₂ := period_right pisot det lengths still (legal_infix legal ⟨A₂,[],by rw [List.append_nil]; exact w₂.symm⟩)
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
  let M := σ.mat.map (Int.castRingHom ℚ)
  let x : Fin n → ℚ := fun b => (v.count b : ℚ)
  have vd : v = d::R' := up.symm
  have x0 : x ≠ 0 := by
    intro h
    have : (v.count d : ℚ) = 0 := congrFun h d
    rw [vd,List.count_cons_self] at this
    push_cast at this
    exact absurd this (by positivity)
  have L0 : (v.length : ℚ) ≠ 0 := by
    rw [vd,List.length_cons]
    push_cast
    positivity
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

end Foundations.Substitutions.Model.OffsetMotion

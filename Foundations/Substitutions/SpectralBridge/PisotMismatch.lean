import Foundations.Substitutions.SpectralBridge.HullSpectrum
import Foundations.Substitutions.Dynamics.LegalPatchCoincidence

/-! Small mismatch for irreducible Pisot substitutions.

Every window of an actual physical tiling lies inside an inflated legal word with a
bounded margin. A fixed legal word occurs in every long legal word, so the translation
of an inflated return is realised inside that word. The indexed comparison of the word
with its translate loses a fixed proportion at each step, uniformly in the return. -/

namespace SpectralBridge.PisotMismatch

open PisotSpec PisotSpec.Subst PisotSpec.OrderedSourceRefinement PisotSpec.StaggeredReturnFamily
open PisotSpec.OverlapCoincidence PisotSpec.LegalPatchCoincidence
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource
open SpectralBridge.HullObservables SpectralBridge.HullSpectrum

section Blocks

variable {A : Type*}

theorem prefix_cover (f : A → List A) (M : ℕ) (hM : ∀ a, (f a).length ≤ M) : ∀ w₀ u : List A, u <+: w₀.flatMap f →
    ∃ w₁ t, w₁ <+: w₀ ∧ w₁.flatMap f = u ++ t ∧ t.length ≤ M := by
  intro w₀
  induction w₀ with
  | nil =>
    intro u h
    rw [List.flatMap_nil] at h
    have := List.prefix_nil.mp h
    subst this
    exact ⟨[],[],List.prefix_rfl,rfl,Nat.zero_le _⟩
  | cons a r ih =>
    intro u h
    rw [List.flatMap_cons] at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (f a) _) with ⟨t,ht⟩ | ⟨u',hu⟩
    · refine ⟨[a],t,⟨r,rfl⟩,by simp [ht],?_⟩
      have := congrArg List.length ht
      rw [List.length_append] at this
      have := hM a
      omega
    · subst hu
      obtain ⟨w₁,t,h₁,h₂,h₃⟩ := ih u' ((List.prefix_append_right_inj _).mp h)
      exact ⟨a::w₁,t,(List.prefix_cons_inj a).mpr h₁,by rw [List.flatMap_cons, h₂, List.append_assoc],h₃⟩

theorem drop_cover (f : A → List A) (M : ℕ) (hM : ∀ a, (f a).length ≤ M) : ∀ (w₀ p R : List A), p ++ R = w₀.flatMap f →
    ∃ w₁ q, w₁ <:+ w₀ ∧ w₁.flatMap f = q ++ R ∧ q.length ≤ M := by
  intro w₀
  induction w₀ with
  | nil =>
    intro p R h
    rw [List.flatMap_nil, List.append_eq_nil_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],[],List.suffix_rfl,rfl,Nat.zero_le _⟩
  | cons a r ih =>
    intro p R h
    rw [List.flatMap_cons] at h
    by_cases le : (f a).length ≤ p.length
    · have pre : f a <+: p := by
        refine List.prefix_of_prefix_length_le (l₃ := p ++ R) ?_ (List.prefix_append _ _) le
        rw [h]; exact List.prefix_append _ _
      obtain ⟨p',rfl⟩ := pre
      rw [List.append_assoc] at h
      obtain ⟨w₁,q,h₁,h₂,h₃⟩ := ih p' R (List.append_cancel_left h)
      exact ⟨w₁,q,h₁.trans (List.suffix_cons a r),h₂,h₃⟩
    · refine ⟨a::r,p,List.suffix_rfl,by rw [List.flatMap_cons, h],?_⟩
      have := hM a
      omega

theorem cover (f : A → List A) (M : ℕ) (hM : ∀ a, (f a).length ≤ M) {w₀ w : List A} (h : w <:+: w₀.flatMap f) :
    ∃ w₁ q t, w₁ <:+: w₀ ∧ w₁.flatMap f = q ++ (w ++ t) ∧ q.length ≤ M ∧ t.length ≤ M := by
  obtain ⟨p,s,e⟩ := h
  obtain ⟨w₁,q,h₁,h₂,h₃⟩ := drop_cover f M hM w₀ p (w++s) (by rw [← e, List.append_assoc])
  obtain ⟨w₂,t,h₄,h₅,h₆⟩ := prefix_cover f M hM w₁ (q++w) (by rw [h₂]; exact ⟨s,by simp⟩)
  exact ⟨w₂,q,t,h₄.isInfix.trans h₁.isInfix,by rw [h₅, List.append_assoc],h₃,h₆⟩

theorem infix_of_margins {q w t L B R : List A} (e : q ++ (w ++ t) = L ++ (B ++ R)) (hq : q.length ≤ L.length)
    (ht : t.length ≤ R.length) : B <:+: w := by
  have p₁ : q <+: L := List.prefix_of_prefix_length_le (l₃ := q ++ (w++t)) (List.prefix_append _ _)
    (by rw [e]; exact List.prefix_append _ _) hq
  obtain ⟨x,rfl⟩ := p₁
  rw [List.append_assoc] at e
  have e₂ := List.append_cancel_left e
  have s₁ : t <:+ R := List.suffix_of_suffix_length_le (l₃ := w ++ t) (List.suffix_append _ _)
    (by rw [e₂]; exact (List.suffix_append _ _).trans (List.suffix_append _ _)) ht
  obtain ⟨y,rfl⟩ := s₁
  have e₃ : w = x ++ (B ++ y) := by
    apply List.append_cancel_right (bs := t)
    rw [e₂]; simp
  exact ⟨x,y,by rw [e₃]; simp⟩

theorem flat_length_le (f : A → List A) (M : ℕ) (hM : ∀ a, (f a).length ≤ M) (w : List A) : (w.flatMap f).length ≤ w.length * M := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul, one_mul]
    have := hM a
    omega

theorem le_flat_length (f : A → List A) (ne : ∀ a, f a ≠ []) (w : List A) : w.length ≤ (w.flatMap f).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (ne a)
    omega

end Blocks

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem iter_ne_nil (lengths : σ.LengthVec β ℓ) (hb : 0 < β) (k : ℕ) (a : Fin n) : σ.iter k a ≠ [] := by
  intro h
  have e := σ.len_iter lengths k a
  rw [h] at e
  simp only [len, List.map_nil, List.sum_nil] at e
  exact absurd e.symm (mul_pos (pow_pos hb k) (lengths.1 a)).ne'

theorem iter_bound (σ : Subst n) (k : ℕ) : ∃ M, ∀ a, (σ.iter k a).length ≤ M :=
  ⟨Finset.univ.sup fun a => (σ.iter k a).length,fun a => Finset.le_sup (f := fun a => (σ.iter k a).length) (Finset.mem_univ a)⟩

theorem legal_infix {w z : List (Fin n)} (hw : σ.LegalWord w) (h : z <:+: w) : σ.LegalWord z := by
  obtain ⟨k,c,e⟩ := hw
  exact ⟨k,c,h.trans e⟩

/-- A legal word occurs in every sufficiently long legal word. -/
theorem recurs (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    {z : List (Fin n)} (hz : σ.LegalWord z) : ∃ N, ∀ w, σ.LegalWord w → N ≤ w.length → z <:+: w := by
  classical
  have hb : 0 < β := by
    obtain ⟨_, c, _⟩ := hz
    exact zero_lt_one.trans_le (lengths.one_le_of_isPrimitive prim c)
  obtain ⟨_,primitive⟩ := σ.iter_mem_of_isPrimitive prim
  obtain ⟨K,hK⟩ := σ.legal_infix_deep (native_image_nonempty σ β hb ℓ lengths) primitive hz
  obtain ⟨M,hM⟩ := iter_bound σ K
  choose Ms hMs using iter_bound σ
  refine ⟨(2*M+2)*M + (Finset.range K).sup Ms + 1,fun w hw long => ?_⟩
  obtain ⟨D,e,inf⟩ := hw
  by_cases small : D < K
  · exfalso
    have h₁ := inf.length_le
    have h₂ := hMs D e
    have h₃ : Ms D ≤ (Finset.range K).sup Ms := Finset.le_sup (Finset.mem_range.mpr small)
    omega
  · obtain ⟨D',rfl⟩ : ∃ D', D = D'+K := ⟨D-K,by omega⟩
    rw [σ.iter_add] at inf
    obtain ⟨w₁,q,t,_,h₂,h₃,h₄⟩ := cover (σ.iter K) M hM inf
    have many : 2*M+1 ≤ w₁.length := by
      by_contra! lt
      have a := flat_length_le (σ.iter K) M hM w₁
      have b := congrArg List.length h₂
      rw [List.length_append, List.length_append] at b
      have : w₁.length * M ≤ (2*M+1)*M := Nat.mul_le_mul_right _ lt.le
      have : (2*M+2)*M = (2*M+1)*M + M := by ring
      omega
    have Mlt : M < w₁.length := by omega
    have split : w₁ = w₁.take M ++ (w₁[M] :: w₁.drop (M+1)) := by
      rw [← List.drop_eq_getElem_cons Mlt, List.take_append_drop]
    have e' : q ++ (w ++ t) = (w₁.take M).flatMap (σ.iter K) ++ (σ.iter K w₁[M] ++ (w₁.drop (M+1)).flatMap (σ.iter K)) := by
      rw [← h₂]
      conv_lhs => rw [split]
      rw [List.flatMap_append, List.flatMap_cons]
    refine (hK K le_rfl w₁[M]).trans (infix_of_margins e' ?_ ?_)
    · refine h₃.trans (le_trans ?_ (le_flat_length _ (iter_ne_nil lengths hb K) _))
      rw [List.length_take]; omega
    · refine h₄.trans (le_trans ?_ (le_flat_length _ (iter_ne_nil lengths hb K) _))
      rw [List.length_drop]; omega

theorem pos_le_mul (roof : ℝ) (cap : ∀ a, ℓ a ≤ roof) (roof0 : 0 ≤ roof) (w : List (Fin n)) (i s : ℕ) :
    pos ℓ w (i+s) ≤ pos ℓ w i + s*roof := by
  induction s with
  | zero => simp
  | succ s ih =>
    have step : pos ℓ w (i+s+1) ≤ pos ℓ w (i+s) + roof := by
      by_cases h : i+s < w.length
      · rw [PisotSpec.pos_succ ℓ w _ h]; linarith [cap w[i+s]]
      · have e : w.take (i+s+1) = w.take (i+s) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        unfold pos
        rw [e]; linarith
    push_cast
    rw [← add_assoc]
    linarith

theorem inflate_legal {w : List (Fin n)} (hw : σ.LegalWord w) (k : ℕ) : σ.LegalWord (inflatePatch σ k w) := by
  induction k with
  | zero => exact hw
  | succ k ih => exact σ.legalWord_flatMap ih

theorem ovLen_pos {o : Overlap n} (h : IsOverlap ℓ o) (pos : ∀ a, 0 < ℓ a) : 0 < ovLen ℓ o := by
  obtain ⟨h₁,h₂⟩ := h
  unfold ovLen
  have a := pos o.1
  have b := pos o.2.1
  rw [sub_pos, max_lt_iff]
  exact ⟨lt_min a (by linarith),lt_min h₁ (by linarith)⟩

/-- Overlaps realised in the source have a common positive length. -/
theorem overlap_floor (lengths : σ.LengthVec β ℓ) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ o, σ.RealOverlap β ℓ o → ε ≤ ovLen ℓ o := by
  classical
  have fin := finite
  rcases fin.toFinset.eq_empty_or_nonempty with e | ne
  · refine ⟨1,one_pos,fun o ho => ?_⟩
    have : o ∈ fin.toFinset := fin.mem_toFinset.mpr ho
    rw [e] at this
    simp at this
  · obtain ⟨o,ho,least⟩ := Finset.exists_min_image fin.toFinset (ovLen ℓ) ne
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ := fin.mem_toFinset.mp ho
    exact ⟨_,ovLen_pos ov lengths.1,fun o' h' => least o' (fin.mem_toFinset.mpr h')⟩

theorem iterate_eq (σ : Subst n) (d : ℕ) (a : Fin n) :
    Foundations.WordSubstitution.substituteIterate σ.img d a = σ.iter d a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Foundations.WordSubstitution.substituteIterate_succ, ih]
    rfl

/-- The labels of a finite range of tiles. -/
def window (C : Configuration σ.img ℓ) (p : ℤ) (m : ℕ) : List (Fin n) := (List.range m).map fun j : ℕ => C.label (p+(j:ℤ))

theorem window_length (C : Configuration σ.img ℓ) (p : ℤ) (m : ℕ) : (window C p m).length = m := by simp [window]

theorem window_get (C : Configuration σ.img ℓ) (p : ℤ) (m j : ℕ) (h : j < (window C p m).length) :
    (window C p m)[j] = C.label (p+(j:ℤ)) := by simp [window]

theorem window_legal (C : Configuration σ.img ℓ) (p : ℤ) (m : ℕ) : σ.LegalWord (window C p m) := by
  obtain ⟨d,a,h⟩ := C.legal p m
  rw [iterate_eq] at h
  exact ⟨d,a,h⟩

/-- **Without expansion the language is finite.** For `β ≤ 1` every iterate of a letter keeps the
length of the letter, so legal words have bounded length. -/
theorem legal_length_bound (lengths : σ.LengthVec β ℓ) (le : β ≤ 1) :
    ∃ B : ℕ, ∀ w, σ.LegalWord w → w.length ≤ B := by
  by_cases some : Nonempty (Fin n)
  swap
  · exact ⟨0, fun w ⟨_, c, _⟩ => (some ⟨c⟩).elim⟩
  obtain ⟨b₀⟩ := some
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ ℓ ⟨b₀, Finset.mem_univ b₀⟩
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have m0 := lengths.1 m
  refine ⟨⌈roof / ℓ m⌉₊, fun w ⟨k, c, s, t, e⟩ => ?_⟩
  have upper : len ℓ w ≤ roof := by
    have whole := σ.len_iter lengths k c
    have split : len ℓ (s ++ w ++ t) = len ℓ s + len ℓ w + len ℓ t := by simp [len]; ring
    rw [← e, split] at whole
    have nn (u : List (Fin n)) : 0 ≤ len ℓ u :=
      List.sum_nonneg fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact (lengths.1 a).le
    have hs := nn s
    have ht := nn t
    have pk : β ^ k ≤ 1 := pow_le_one₀ (lengths.beta_nonneg b₀) le
    linear_combination whole + hs + ht + mul_le_mul_of_nonneg_right pk (lengths.1 c).le + cap c
  have lower : (w.length : ℝ) * ℓ m ≤ len ℓ w := by
    have := List.card_nsmul_le_sum (w.map ℓ) (ℓ m) (by
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact hm a (Finset.mem_univ a))
    simpa [len, nsmul_eq_mul] using this
  have : (w.length : ℝ) ≤ roof / ℓ m := by rw [le_div_iff₀ m0]; linarith
  exact_mod_cast this.trans (Nat.le_ceil _)

/-- **A configuration forces expansion**: its windows are legal words of every length. -/
theorem one_lt_of_configuration (lengths : σ.LengthVec β ℓ) (C : Configuration σ.img ℓ) : 1 < β := by
  by_contra le
  obtain ⟨B, hB⟩ := legal_length_bound lengths (not_lt.mp le)
  have := hB _ (window_legal C 0 (B+1))
  rw [window_length] at this
  omega

/-- **A tiling forces expansion.** -/
theorem one_lt_of_tiling (lengths : σ.LengthVec β ℓ) (T : PhysicalTiling σ.img ℓ) : 1 < β := by
  obtain ⟨C, -⟩ := Quotient.exists_rep T
  exact one_lt_of_configuration lengths C

/-- Without expansion there is no tiling. -/
theorem tiling_isEmpty (lengths : σ.LengthVec β ℓ) (le : β ≤ 1) : IsEmpty (PhysicalTiling σ.img ℓ) :=
  ⟨fun T => absurd (one_lt_of_tiling lengths T) (not_lt.mpr le)⟩

/-- Distances between two occurrences of one letter in one legal word have bounded gaps, whenever
there is a tiling at all (a tiling forces `1 < β`, `one_lt_of_tiling`). -/
theorem dense_returns (tiling : Nonempty (PhysicalTiling σ.img ℓ)) (prim : σ.mat.IsPrimitive)
    (lengths : σ.LengthVec β ℓ) (c : Fin n) :
    ∃ G : ℝ, ∀ y : ℝ, 0 ≤ y → ∃ (z : List (Fin n)) (r s : Fin z.length), σ.LegalWord z ∧ z.get r = z.get s ∧
      pos ℓ z s - pos ℓ z r ≤ y ∧ y ≤ pos ℓ z s - pos ℓ z r + G := by
  classical
  have expands := one_lt_of_tiling lengths tiling.some
  have hb := zero_lt_one.trans expands
  have legalc : σ.LegalWord [c] := ⟨0,c,by simp [Subst.iter]⟩
  obtain ⟨N,hN⟩ := recurs prim lengths legalc
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 c).trans_le (cap c)
  refine ⟨(N+2)*roof,fun y y0 => ?_⟩
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((y + (2*N+4)*roof)/ℓ c) expands
  rw [div_lt_iff₀ (lengths.1 c)] at hD
  obtain ⟨z,hz⟩ : ∃ z, z = σ.iter D c := ⟨_,rfl⟩
  have legalz : σ.LegalWord z := ⟨D,c,by rw [hz]⟩
  have whole : pos ℓ z z.length = β^D*ℓ c := by rw [PisotSpec.pos_length, hz]; exact σ.len_iter lengths D c
  have find (i : ℕ) (hi : i + N ≤ z.length) : ∃ r, i ≤ r ∧ r < i + N ∧ ∃ h : r < z.length, z[r] = c := by
    have leg : σ.LegalWord ((z.drop i).take N) := legal_infix legalz ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    obtain ⟨p,q,e⟩ := hN _ leg (by rw [List.length_take, List.length_drop]; omega)
    have l := congrArg List.length e
    rw [List.length_append, List.length_append, List.length_take, List.length_drop] at l
    simp only [List.length_singleton] at l
    have g : ((z.drop i).take N)[p.length]'(by rw [List.length_take, List.length_drop]; omega) = c := by
      simp only [← e]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    rw [List.getElem_take, List.getElem_drop] at g
    exact ⟨i+p.length,by omega,by omega,by omega,g⟩
  have upper (i s : ℕ) := pos_le_mul (ℓ := ℓ) roof cap roof0.le z i s
  have long : N ≤ z.length := by
    by_contra! lt
    have h := upper 0 z.length
    rw [zero_add, PisotSpec.pos_zero, whole] at h
    have : (z.length : ℝ) ≤ N := by exact_mod_cast lt.le
    have := mul_le_mul_of_nonneg_right this roof0.le
    exact lt_irrefl (0:ℝ) (by linear_combination h + this + hD + y0 + (N + 4) * roof0)
  obtain ⟨r,_,hr,hrl,er⟩ := find 0 (by omega)
  let P : ℕ → Prop := fun i => pos ℓ z i ≤ pos ℓ z r + y
  let i₁ := Nat.findGreatest P z.length
  have Pi : P i₁ := Nat.findGreatest_spec (P := P) (m := r) hrl.le (by simp only [P]; linarith)
  have ri : r ≤ i₁ := Nat.le_findGreatest hrl.le (by simp only [P]; linarith)
  have rpos : pos ℓ z r ≤ N*roof := by
    have h := upper 0 r
    rw [zero_add, PisotSpec.pos_zero] at h
    have : (r:ℝ) ≤ N := by exact_mod_cast (by omega : r ≤ N)
    have := mul_le_mul_of_nonneg_right this roof0.le
    linarith
  have il : i₁ < z.length := by
    by_contra! ge
    have e : i₁ = z.length := le_antisymm (Nat.findGreatest_le _) ge
    have h : pos ℓ z i₁ ≤ pos ℓ z r + y := Pi
    rw [e, whole] at h
    exact lt_irrefl (0:ℝ) (by linear_combination h + rpos + hD + (N + 4) * roof0)
  have next : pos ℓ z r + y < pos ℓ z (i₁+1) := by
    by_contra! le
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) il le
  have up₁ := upper i₁ 1
  push_cast at up₁
  by_cases near : i₁ < r + N
  · refine ⟨z,⟨r,hrl⟩,⟨r,hrl⟩,legalz,rfl,by simp only; linarith,?_⟩
    simp only
    have h := upper r (i₁+1-r)
    rw [show r+(i₁+1-r) = i₁+1 by omega] at h
    have : ((i₁+1-r : ℕ) : ℝ) ≤ N+1 := by exact_mod_cast (by omega : i₁+1-r ≤ N+1)
    have := mul_le_mul_of_nonneg_right this roof0.le
    linear_combination next + h + this + roof0
  · rw [not_lt] at near
    obtain ⟨s,hs₁,hs₂,hsl,es⟩ := find (i₁+1-N) (by omega)
    have si : s ≤ i₁ := by omega
    refine ⟨z,⟨r,hrl⟩,⟨s,hsl⟩,legalz,?_,?_,?_⟩
    · simp only [List.get_eq_getElem]
      rw [er, es]
    · simp only
      have : pos ℓ z s ≤ pos ℓ z i₁ := pos_mono ℓ lengths.1 z si
      have h : pos ℓ z i₁ ≤ pos ℓ z r + y := Pi
      linarith
    · simp only
      have h := upper s (i₁+1-s)
      rw [show s+(i₁+1-s) = i₁+1 by omega] at h
      have : ((i₁+1-s : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : i₁+1-s ≤ N)
      have := mul_le_mul_of_nonneg_right this roof0.le
      linear_combination next + h + this + 2 * roof0


theorem window_pos (C : Configuration σ.img ℓ) (p : ℤ) (m j : ℕ) (h : j ≤ m) :
    pos ℓ (window C p m) j = C.endpoint (p+(j:ℤ)) - C.endpoint p := by
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    rw [PisotSpec.pos_succ ℓ _ j (by rw [window_length]; omega), ih (by omega), window_get]
    have e := C.length_eq (p+(j:ℤ))
    push_cast
    rw [← add_assoc, e]
    ring

theorem strict_length {α : Type*} (f : α → ℕ) (l : List α) (B : ℕ) (inc : l.Pairwise fun a b => f a < f b) (bound : ∀ a ∈ l, f a < B) :
    l.length ≤ B := by
  have nd : (l.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact inc.imp fun h => ne_of_lt h
  have sub : (l.map f).toFinset ⊆ Finset.range B := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    exact Finset.mem_range.mpr (bound a ha)
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Finset.card_range] at this
  exact this

/-- Every pair of the inflated comparison is realised in the source. -/
theorem flat_real (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ) (k : ℕ)
    {w' : List (Fin n)} (w'leg : σ.LegalWord w') (ia ib : Fin w'.length) (same : w'.get ia = w'.get ib)
    (X : List (Fin n)) (hX : X = inflatePatch σ k w') (v : ℝ) (hv : v = β^k*(pos ℓ w' ia - pos ℓ w' ib)) (P : Legal X X ℓ v) :
    σ.RealOverlap β ℓ (read ℓ v P.val) := by
  have hb : 0 < β := by
    obtain ⟨_, c, _⟩ := w'leg
    exact zero_lt_one.trans_le (lengths.one_le_of_isPrimitive prim c)
  have leg : σ.LegalWord X := by rw [hX]; exact inflate_legal w'leg k
  rw [inflatePatch_eq] at hX
  subst hX
  have zero (t : Fin w'.length) : 0 < (σ.iter k w'[t]).length := List.length_pos_of_ne_nil (iter_ne_nil lengths hb k _)
  obtain ⟨Ia,_,_,la,pa⟩ := native_occurrence_power_refinement σ β ℓ lengths k w' ia ⟨0,zero ia⟩
  obtain ⟨Ib,_,_,lb,pb⟩ := native_occurrence_power_refinement σ β ℓ lengths k w' ib ⟨0,zero ib⟩
  simp only [PisotSpec.pos_zero, add_zero] at pa pb
  have e : v = pos ℓ (w'.flatMap (σ.iter k)) Ia - pos ℓ (w'.flatMap (σ.iter k)) Ib := by rw [hv, pa, pb]; ring
  have lab : (w'.flatMap (σ.iter k)).get Ia = (w'.flatMap (σ.iter k)).get Ib := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    refine Eq.trans la (Eq.trans ?_ lb.symm)
    have s : w'[ia] = w'[ib] := same
    simp only [Fin.getElem_fin] at s ⊢
    simp only [s]
  subst e
  exact shared_anchor_real prim lengths leg leg Ia Ib lab P

/-- Few noncoincident pairs in one inflated comparison. -/
theorem bad_count (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ)
    {roof : ℝ} (cap : ∀ a, ℓ a ≤ roof) (roof0 : 0 ≤ roof) :
    ∃ (K : ℕ) (θ c : ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 < c ∧ ∀ (j : ℕ) (w' : List (Fin n)), σ.LegalWord w' →
      ∀ (ia ib : Fin w'.length), w'.get ia = w'.get ib → ∀ (X : List (Fin n)), X = inflatePatch σ (j*K) w' →
      ∀ v, v = β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib) →
      ∃ Bad : Finset (Legal X X ℓ v), (∀ P, ¬ coincident (read ℓ v P.val) → P ∈ Bad) ∧
        (Bad.card : ℝ) ≤ c * θ^j * (β^(j*K) * w'.length) := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with none | ⟨⟨a₀⟩⟩
  · exact ⟨1, 0, 1, le_rfl, zero_lt_one, one_pos, fun j w' hw => by obtain ⟨_, c, _⟩ := hw; exact isEmptyElim c⟩
  have hb := zero_lt_one.trans_le (lengths.one_le_of_isPrimitive prim a₀)
  obtain ⟨K,θ,_,θ0,θ1,decay⟩ := inflated_patch_decay prim lengths finite noTrap
  obtain ⟨ε₀,ε0,floor⟩ := overlap_floor lengths finite
  refine ⟨K,θ,2*roof/ε₀+1,θ0,θ1,by positivity,fun j w' leg ia ib same X hX v hv => ?_⟩
  have real := flat_real prim lengths (j*K) leg ia ib same X hX v hv
  subst hX hv
  obtain ⟨row,fine,_,all,sorted,sorted',bound⟩ := decay w' w' leg leg ia ib same j
  refine ⟨Finset.univ.filter fun P => ¬ coincident (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) P.val),fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,?_⟩
  have nd : fine.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact sorted'.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  have total : (fine.map fun p => unmatchedWeight ℓ (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) p.val)).sum =
      ∑ P : Legal (inflatePatch σ (j*K) w') (inflatePatch σ (j*K) w') ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)),
        unmatchedWeight ℓ (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) P.val) := by
    rw [← List.sum_toFinset _ nd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P
    simp [all P]
  have low : ε₀ * ((Finset.univ.filter fun P : Legal (inflatePatch σ (j*K) w') (inflatePatch σ (j*K) w') ℓ
      (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) => ¬ coincident (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) P.val)).card : ℝ) ≤
      (fine.map fun p => unmatchedWeight ℓ (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) p.val)).sum := by
    rw [total, mul_comm, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ (fun P => unmatchedWeight ℓ (read ℓ (β^(j*K)*(pos ℓ w' ia - pos ℓ w' ib)) P.val)) _ fun P hP => ?_).trans ?_
    · have h := (Finset.mem_filter.mp hP).2
      unfold unmatchedWeight
      rw [if_neg h]
      exact floor _ (real P)
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => ?_
      unfold unmatchedWeight
      split_ifs
      · exact le_rfl
      · exact (ovLen_pos P.property lengths.1).le
  have rowlen : row.length ≤ w'.length + w'.length := by
    refine strict_length (fun p => rank p.val) row _ sorted fun p _ => ?_
    have h₁ := p.val.1.isLt
    have h₂ := p.val.2.isLt
    unfold rank
    omega
  have rowsum : (row.map fun p => ovLen ℓ (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val)).sum ≤ (2*w'.length)*roof := by
    have h : (row.map fun p => ovLen ℓ (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val)).sum ≤ row.length * roof := by
      have := List.sum_le_card_nsmul (row.map fun p => ovLen ℓ (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val)) roof (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
        unfold ovLen
        have := cap (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val).1
        have := min_le_left (ℓ (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val).1)
          ((read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val).2.2 + ℓ (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val).2.1)
        have := le_max_left 0 (read ℓ (pos ℓ w' ia - pos ℓ w' ib) p.val).2.2
        linarith)
      rwa [List.length_map, nsmul_eq_mul] at this
    refine h.trans (mul_le_mul_of_nonneg_right ?_ roof0)
    have : (row.length : ℝ) ≤ ((w'.length + w'.length : ℕ) : ℝ) := by exact_mod_cast rowlen
    push_cast at this
    linarith
  have pk := pow_pos hb (j*K)
  have tj := pow_nonneg θ0 j
  have up := low.trans (bound.trans (mul_le_mul_of_nonneg_left rowsum (mul_nonneg tj pk.le)))
  have fin := (le_div_iff₀' ε0).mpr up
  refine fin.trans ?_
  have : θ^j*β^(j*K)*((2*w'.length)*roof)/ε₀ = 2*roof/ε₀*θ^j*(β^(j*K)*w'.length) := by ring
  rw [this]
  have nn : 0 ≤ θ^j*(β^(j*K)*w'.length) := by positivity
  linear_combination nn

set_option maxHeartbeats 4000000 in
/-- Mismatched tile starts of an actual tiling and its translate by one inflated return.
The constant in front of `θ^j` does not depend on the return, on the tiling or on `R`. -/
theorem mismatch_bound (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) (b₀ : Fin n) :
    ∃ (K : ℕ) (θ c₀ : ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 < c₀ ∧
      ∀ j : ℕ, ∃ Cj : ℝ, ∀ (z : List (Fin n)) (r s : Fin z.length), σ.LegalWord z → z.get r = z.get s →
        ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ (T : PhysicalTiling σ.img ℓ) (a : Fin n),
          ((mismatch (β^(j*K)*(pos ℓ z s - pos ℓ z r)) T a ∩ Set.Icc 0 R).ncard : ℝ) ≤
            c₀ * θ^j * (R + |β^(j*K)*(pos ℓ z s - pos ℓ z r)| + Cj) := by
  classical
  by_cases expands : ¬ 1 < β
  · haveI := tiling_isEmpty lengths (not_lt.mp expands)
    exact ⟨1, 0, 1, le_rfl, zero_lt_one, one_pos, fun j => ⟨0, fun z r s _ _ => ⟨0, fun R _ T => isEmptyElim T⟩⟩⟩
  push Not at expands
  have hb := zero_lt_one.trans expands
  have lpos := lengths.1
  let roof := ∑ a : Fin n, ℓ a
  have cap (a : Fin n) : ℓ a ≤ roof := Finset.single_le_sum (fun b _ => (lpos b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lpos b₀).trans_le (cap _)
  obtain ⟨K,θ,c,θ0,θ1,c0,count⟩ := bad_count prim lengths finite noTrap cap roof0.le
  obtain ⟨b₁,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ℓ ⟨b₀,Finset.mem_univ _⟩
  have μ0 := lpos b₁
  refine ⟨K,θ,2*c/ℓ b₁,θ0,θ1,by positivity,fun j => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, k = j*K := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ := iter_bound σ k
  have pk := pow_pos hb k
  refine ⟨2*M*roof + 2 + 2*roof,fun z r s hz same => ?_⟩
  obtain ⟨N,hN⟩ := recurs prim lengths hz
  refine ⟨β^k*roof*(N+1) + 1,fun R hR T a => ?_⟩
  rw [← hk]
  obtain ⟨τ,hτ⟩ : ∃ τ, τ = β^k*(pos ℓ z s - pos ℓ z r) := ⟨_,rfl⟩
  rw [← hτ]
  have R0 : 0 ≤ R := by
    have : 0 ≤ β^k*roof*(N+1) := by positivity
    linarith
  induction T using Quotient.inductionOn with
  | h C =>
  obtain ⟨p,p₁,p₂⟩ := C.covers (min 0 τ - 1)
  obtain ⟨q,q₁,q₂⟩ := C.covers (max R (R+τ) + 1)
  have hmin : min 0 τ ≤ 0 := min_le_left _ _
  have hmin' : min 0 τ ≤ τ := min_le_right _ _
  have hmax : R ≤ max R (R+τ) := le_max_left _ _
  have hmax' : R+τ ≤ max R (R+τ) := le_max_right _ _
  have pq : p < q+1 := by
    by_contra! ge
    have := C.increasing.monotone ge
    linarith
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (m:ℤ) = q+1-p := ⟨(q+1-p).toNat,by omega⟩
  have inWin (i : ℤ) (lo : min 0 τ - 1 < C.endpoint (i+1)) (hi' : C.endpoint i ≤ max R (R+τ) + 1) :
      ∃ t : ℕ, t < m ∧ i = p + (t:ℤ) := by
    have h₁ : p ≤ i := by
      by_contra! lt
      have := C.increasing.monotone (show i+1 ≤ p by omega)
      linarith
    have h₂ : i < q+1 := by
      by_contra! ge
      have := C.increasing.monotone ge
      linarith
    exact ⟨(i-p).toNat,by omega,by omega⟩
  obtain ⟨w,hw⟩ : ∃ w, w = window C p m := ⟨_,rfl⟩
  have wl : w.length = m := by rw [hw, window_length]
  have wpos (t : ℕ) (ht : t ≤ m) : pos ℓ w t = C.endpoint (p+(t:ℤ)) - C.endpoint p := by rw [hw]; exact window_pos C p m t ht
  have wlen : pos ℓ w w.length = C.endpoint (q+1) - C.endpoint p := by
    rw [wl, wpos m le_rfl, hm, show p + (q+1-p) = q+1 by ring]
  have wleg : σ.LegalWord w := by rw [hw]; exact window_legal C p m
  have lenpos (u : List (Fin n)) : pos ℓ u u.length = (u.map ℓ).sum := PisotSpec.pos_length ℓ u
  have wide : R ≤ (w.map ℓ).sum := by rw [← lenpos, wlen]; linarith
  have narrow : (w.map ℓ).sum ≤ R + |τ| + 2 + 2*roof := by
    rw [← lenpos, wlen]
    have e₁ := C.length_eq q
    have e₂ := C.length_eq p
    have := cap (C.label q)
    have := cap (C.label p)
    have mm : max R (R+τ) - min 0 τ ≤ R + |τ| := by
      rcases le_total 0 τ with h | h
      · rw [abs_of_nonneg h, min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [abs_of_nonpos h, min_eq_right h, max_eq_left (by linarith)]; linarith
    linarith
  obtain ⟨D,e,inf⟩ := wleg
  have nn (u : List (Fin n)) : 0 ≤ (u.map ℓ).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact (lpos a).le
  have lenmono {u v : List (Fin n)} (h : u <:+: v) : (u.map ℓ).sum ≤ (v.map ℓ).sum := by
    obtain ⟨x,y,rfl⟩ := h
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
    linarith [nn x, nn y]
  have itlen (D : ℕ) (e : Fin n) : ((σ.iter D e).map ℓ).sum = β^D*ℓ e := σ.len_iter lengths D e
  have deep : k ≤ D := by
    by_contra! lt
    have h := lenmono inf
    rw [itlen] at h
    have h₁ : β^D ≤ β^k := pow_le_pow_right₀ expands.le lt.le
    have h₂ : β^D*ℓ e ≤ β^k*roof := mul_le_mul h₁ (cap e) (lpos e).le pk.le
    have h₃ : β^k*roof ≤ β^k*roof*(N+1) :=
      le_mul_of_one_le_right (mul_pos pk roof0).le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
    linarith
  obtain ⟨D',rfl⟩ : ∃ D', D = D'+k := ⟨D-k,by omega⟩
  rw [σ.iter_add] at inf
  obtain ⟨w',x,y,w'inf,hflat,hx,hy⟩ := cover (σ.iter k) M hM inf
  have w'leg : σ.LegalWord w' := ⟨D',e,w'inf⟩
  obtain ⟨X,hX⟩ : ∃ X, X = inflatePatch σ k w' := ⟨_,rfl⟩
  have Xsplit : X = x ++ w ++ y := by rw [hX, inflatePatch_eq, hflat, List.append_assoc]
  have lenX : (X.map ℓ).sum = β^k * (w'.map ℓ).sum := by
    rw [hX, inflatePatch_eq]
    exact ForkItinerary.len_image lengths k w'
  have lencap (u : List (Fin n)) : (u.map ℓ).sum ≤ u.length * roof := ForkPersistence.len_le ℓ roof cap u
  have lenfloor (u : List (Fin n)) : (u.length:ℝ) * ℓ b₁ ≤ (u.map ℓ).sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith [least a (Finset.mem_univ a)]
  have lenX' : (X.map ℓ).sum ≤ R + |τ| + (2*M*roof + 2 + 2*roof) := by
    have hx' : (x.map ℓ).sum ≤ M*roof := (lencap x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) roof0.le)
    have hy' : (y.map ℓ).sum ≤ M*roof := (lencap y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hy) roof0.le)
    rw [Xsplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
    linarith
  have many : N ≤ w'.length := by
    by_contra! lt
    have h₁ : (w.map ℓ).sum ≤ (X.map ℓ).sum := lenmono ⟨x,y,Xsplit.symm⟩
    rw [lenX] at h₁
    have h₂ := lencap w'
    have h₃ : (w'.length:ℝ) ≤ N := by exact_mod_cast lt.le
    have h₄ : (w'.map ℓ).sum ≤ N*roof := h₂.trans (mul_le_mul_of_nonneg_right h₃ roof0.le)
    have h₅ := mul_le_mul_of_nonneg_left h₄ pk.le
    have := mul_pos pk roof0
    linarith
  obtain ⟨z₁,z₂,hz'⟩ := hN w' w'leg many
  have l' := congrArg List.length hz'
  rw [List.length_append, List.length_append] at l'
  have getz (t : Fin z.length) : w'[z₁.length + t.1]'(by have := t.2; omega) = z.get t := by
    simp only [← hz', List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [List.length_append]; have := t.2; omega), List.getElem_append_right (by omega)]
    simp
  have posz (t : Fin z.length) : pos ℓ w' (z₁.length + t.1) = pos ℓ w' z₁.length + pos ℓ z t := by
    rw [← hz']; exact pos_infix ℓ z₁ z z₂ t.2.le
  let ia : Fin w'.length := ⟨z₁.length + r.1,by have := r.2; omega⟩
  let ib : Fin w'.length := ⟨z₁.length + s.1,by have := s.2; omega⟩
  have sameab : w'.get ia = w'.get ib := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact (getz r).trans (same.trans (getz s).symm)
  have vτ : -τ = β^k*(pos ℓ w' ia - pos ℓ w' ib) := by
    have e₁ : pos ℓ w' ia = pos ℓ w' z₁.length + pos ℓ z r := posz r
    have e₂ : pos ℓ w' ib = pos ℓ w' z₁.length + pos ℓ z s := posz s
    rw [hτ, e₁, e₂]; ring
  obtain ⟨Bad,inBad,few⟩ := count j w' w'leg ia ib sameab X (by rw [hX, hk]) (-τ) (by rw [vτ, hk])
  rw [← hk] at few
  -- indices of the window inside the inflated word
  have Xl : X.length = x.length + m + y.length := by rw [Xsplit, List.length_append, List.length_append, wl]
  have Xget (t : ℕ) (ht : t < m) : X[x.length + t]'(by omega) = C.label (p+(t:ℤ)) := by
    simp only [Xsplit]
    rw [List.getElem_append_left (by rw [List.length_append, wl]; omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, hw]
    exact window_get C p m t _
  have Xpos (t : ℕ) (ht : t ≤ m) : pos ℓ X (x.length + t) = pos ℓ X x.length + (C.endpoint (p+(t:ℤ)) - C.endpoint p) := by
    rw [← wpos t ht, Xsplit]
    exact pos_infix ℓ x w y (by rw [wl]; exact ht)
  obtain ⟨O,hO⟩ : ∃ O, O = C.endpoint p - pos ℓ X x.length := ⟨_,rfl⟩
  let g₁ : Legal X X ℓ (-τ) → ℝ := fun P => O + pos ℓ X P.val.1
  let g₂ : Legal X X ℓ (-τ) → ℝ := fun P => O - τ + pos ℓ X P.val.2
  have sub : mismatch τ (Quotient.mk _ C : PhysicalTiling σ.img ℓ) a ∩ Set.Icc 0 R ⊆ ((Bad.image g₁ ∪ Bad.image g₂ : Finset ℝ) : Set ℝ) := by
    rintro t ⟨mis,t₁,t₂⟩
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
    have mem (u : ℝ) : (u,a) ∈ tiles (Quotient.mk _ C : PhysicalTiling σ.img ℓ) ↔ ∃ i, C.endpoint i = u ∧ C.label i = a := by
      change (u,a) ∈ tileSet C ↔ _
      constructor
      · rintro ⟨i,hi⟩; exact ⟨i,congrArg Prod.fst hi,congrArg Prod.snd hi⟩
      · rintro ⟨i,h₁,h₂⟩; exact ⟨i,Prod.ext h₁ h₂⟩
    by_cases h : (t,a) ∈ tiles (Quotient.mk _ C : PhysicalTiling σ.img ℓ)
    · have h' : (t+τ,a) ∉ tiles (Quotient.mk _ C : PhysicalTiling σ.img ℓ) := fun h' => mis ⟨fun _ => h',fun _ => h⟩
      left
      obtain ⟨i,hi,li⟩ := (mem t).mp h
      obtain ⟨i',j₁,j₂⟩ := C.covers (t+τ)
      have up := C.increasing (show i < i+1 by omega)
      obtain ⟨u,um,rfl⟩ := inWin i (by linarith) (by linarith)
      obtain ⟨u',um',rfl⟩ := inWin i' (by linarith) (by linarith)
      have e₁ := Xpos u um.le
      have e₂ := Xpos u' um'.le
      have value : -τ + pos ℓ X (x.length+u') - pos ℓ X (x.length+u) = C.endpoint (p+(u':ℤ)) - τ - t := by rw [e₁, e₂, hi]; ring
      have len' := C.length_eq (p+(u':ℤ))
      let P : Pair X X := (⟨x.length+u,by omega⟩,⟨x.length+u',by omega⟩)
      have rd : read ℓ (-τ) P = (a,C.label (p+(u':ℤ)),C.endpoint (p+(u':ℤ)) - τ - t) := by
        unfold OrderedSourceRefinement.read
        simp only [P, List.get_eq_getElem]
        rw [Xget u um, Xget u' um', li, value]
      have ov : IsOverlap ℓ (read ℓ (-τ) P) := by
        rw [rd]
        refine ⟨?_,?_⟩
        · simp only; linarith [lpos a]
        · simp only; linarith
      refine ⟨⟨P,ov⟩,inBad _ ?_,?_⟩
      · rw [rd]
        rintro ⟨l,z⟩
        simp only at l z
        exact h' ((mem _).mpr ⟨_,by linarith,l.symm⟩)
      · simp only [g₁, P]
        rw [e₁, hO, hi]; ring
    · have h' : (t+τ,a) ∈ tiles (Quotient.mk _ C : PhysicalTiling σ.img ℓ) := by
        by_contra h'
        exact mis ⟨fun q => absurd q h,fun q => absurd q h'⟩
      right
      obtain ⟨i,hi,li⟩ := (mem _).mp h'
      obtain ⟨i',j₁,j₂⟩ := C.covers t
      have up := C.increasing (show i < i+1 by omega)
      obtain ⟨u,um,rfl⟩ := inWin i (by linarith) (by linarith)
      obtain ⟨u',um',rfl⟩ := inWin i' (by linarith) (by linarith)
      have e₁ := Xpos u um.le
      have e₂ := Xpos u' um'.le
      have value : -τ + pos ℓ X (x.length+u) - pos ℓ X (x.length+u') = t - C.endpoint (p+(u':ℤ)) := by rw [e₁, e₂, hi]; ring
      have len' := C.length_eq (p+(u':ℤ))
      let P : Pair X X := (⟨x.length+u',by omega⟩,⟨x.length+u,by omega⟩)
      have rd : read ℓ (-τ) P = (C.label (p+(u':ℤ)),a,t - C.endpoint (p+(u':ℤ))) := by
        unfold OrderedSourceRefinement.read
        simp only [P, List.get_eq_getElem]
        rw [Xget u um, Xget u' um', li, value]
      have ov : IsOverlap ℓ (read ℓ (-τ) P) := by
        rw [rd]
        refine ⟨?_,?_⟩
        · simp only; linarith
        · simp only; linarith [lpos a]
      refine ⟨⟨P,ov⟩,inBad _ ?_,?_⟩
      · rw [rd]
        rintro ⟨l,z⟩
        simp only at l z
        exact h ((mem _).mpr ⟨_,by linarith,l⟩)
      · simp only [g₂, P]
        rw [e₁, hO, hi]; ring
  have card : (mismatch τ (Quotient.mk _ C : PhysicalTiling σ.img ℓ) a ∩ Set.Icc 0 R).ncard ≤ 2*Bad.card := by
    refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := Bad) (f := g₁)
    have := Finset.card_image_le (s := Bad) (f := g₂)
    omega
  have w'len : (w'.length:ℝ) * ℓ b₁ * β^k ≤ R + |τ| + (2*M*roof + 2 + 2*roof) := by
    have := mul_le_mul_of_nonneg_right (lenfloor w') pk.le
    rw [lenX] at lenX'
    linarith
  have tj := pow_nonneg θ0 j
  calc ((mismatch τ (Quotient.mk _ C : PhysicalTiling σ.img ℓ) a ∩ Set.Icc 0 R).ncard : ℝ) ≤ 2*Bad.card := by exact_mod_cast card
    _ ≤ 2*(c*θ^j*(β^k*w'.length)) := by linarith
    _ = 2*c/ℓ b₁*θ^j*((w'.length:ℝ)*ℓ b₁*β^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left w'len (by positivity)

/-- Small mismatch holds for every primitive substitution with finitely many, trap-free realized
overlaps, at every eigenvalue: without expansion there is no tiling and the statement is empty
(`tiling_isEmpty`). -/
theorem smallMismatch (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) :
    SmallMismatch σ.img ℓ := by
  classical
  intro ε ε0
  rcases isEmpty_or_nonempty (PhysicalTiling σ.img ℓ) with empty | tiling
  · exact ⟨0,fun t => ⟨t,le_rfl,by linarith,0,fun R _ T => isEmptyElim T⟩⟩
  have expands := one_lt_of_tiling lengths tiling.some
  have hb := zero_lt_one.trans expands
  by_cases some : Nonempty (Fin n)
  swap
  · exact ⟨0,fun t => ⟨t,le_rfl,by linarith,0,fun R _ T a => (some ⟨a⟩).elim⟩⟩
  obtain ⟨b₀⟩ := some
  obtain ⟨K,θ,c₀,θ0,θ1,c0,bound⟩ := mismatch_bound prim lengths finite noTrap b₀
  obtain ⟨G,dense⟩ := dense_returns tiling prim lengths b₀
  have lim : Filter.Tendsto (fun j : ℕ => c₀*θ^j) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).const_mul c₀
    rwa [mul_zero] at this
  obtain ⟨j,hj⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε/2 by linarith))).exists
  obtain ⟨Cj,hC⟩ := bound j
  have pk := pow_pos hb (j*K)
  have fin (z : List (Fin n)) (r s : Fin z.length) (hz : σ.LegalWord z) (same : z.get r = z.get s) :
      ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ (T : PhysicalTiling σ.img ℓ) (a : Fin n),
        ((mismatch (β^(j*K)*(pos ℓ z s - pos ℓ z r)) T a ∩ Set.Icc 0 R).ncard : ℝ) ≤ ε*R := by
    obtain ⟨R₀,h⟩ := hC z r s hz same
    refine ⟨max R₀ (max 0 (|β^(j*K)*(pos ℓ z s - pos ℓ z r)| + Cj)),fun R hR T a => ?_⟩
    have h₁ := (le_max_left _ _).trans hR
    have h₂ := (le_max_right _ _).trans hR
    have h₃ := (le_max_left _ _).trans h₂
    have h₄ := (le_max_right _ _).trans h₂
    refine (h R h₁ T a).trans ?_
    have nn : 0 ≤ c₀*θ^j := mul_nonneg c0.le (pow_nonneg θ0 j)
    have a₁ := mul_le_mul_of_nonneg_left (show R + |β^(j*K)*(pos ℓ z s - pos ℓ z r)| + Cj ≤ 2*R by linarith) nn
    have a₂ := mul_le_mul_of_nonneg_right hj.le (show 0 ≤ 2*R by linarith)
    linarith
  refine ⟨β^(j*K)*G,fun t => ?_⟩
  rcases le_total 0 t with h | h
  · obtain ⟨z,r,s,hz,same,d₁,d₂⟩ := dense (t/β^(j*K)) (div_nonneg h pk.le)
    obtain ⟨R₀,f⟩ := fin z r s hz same
    refine ⟨β^(j*K)*(pos ℓ z s - pos ℓ z r),?_,?_,R₀,f⟩
    · rw [le_div_iff₀ pk] at d₁; linarith
    · rw [div_le_iff₀ pk] at d₂; linarith
  · obtain ⟨z,r,s,hz,same,d₁,d₂⟩ := dense (-t/β^(j*K) + max G 0) (add_nonneg (div_nonneg (by linarith) pk.le) (le_max_right _ _))
    obtain ⟨R₀,f⟩ := fin z s r hz same.symm
    have e : β^(j*K)*(-t/β^(j*K)) = -t := by field_simp
    have G0 : 0 ≤ G := by
      obtain ⟨_,_,_,_,_,x₁,x₂⟩ := dense 0 le_rfl
      linarith
    rw [max_eq_left G0] at d₁ d₂
    have m₁ := mul_le_mul_of_nonneg_left d₁ pk.le
    have m₂ := mul_le_mul_of_nonneg_left d₂ pk.le
    rw [mul_add, e] at m₁ m₂
    rw [mul_add] at m₂
    refine ⟨β^(j*K)*(pos ℓ z r - pos ℓ z s),by linarith,by linarith,R₀,f⟩

end SpectralBridge.PisotMismatch

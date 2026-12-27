import Foundations.Substitutions.Dynamics.CentreChart

/-! The branch without mixed contacts: the two advancing arms.

The advancing arms of the two occurrences are translates of one source word. An
equal letter read at actual source indices gives the pair a genuine return
witness. If no common labelled tile follows an overlapping pair, its complete
descendants form a real trap; if no common cut follows, the trap is seam-free.
Adjoining such arms to the prescribed pair stops after boundedly many steps. -/

namespace PisotSpec.AdvancingReturn

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres
open CentreExclusion RightCorridor CentreChart

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Four actual indices of one iterate. The translation is the difference of the
two cuts that carry the same letter; the sign is that of `RealOverlap`. -/
theorem real_of_source {K : ℕ} {root : Fin n} {A C Z₁ Z₂ : Tile n}
    (hA : Below sigma K (root,0) A) (hC : Below sigma K (root,0) C)
    (h₁ : Below sigma K (root,0) Z₁) (h₂ : Below sigma K (root,0) Z₂) (same : Z₁.1 = Z₂.1)
    (ov : IsOverlap ell (A.1,C.1,observedLength ell (C.2 - (Z₁.2 - Z₂.2) - A.2))) :
    sigma.RealOverlap beta ell (A.1,C.1,observedLength ell (C.2 - (Z₁.2 - Z₂.2) - A.2)) := by
  obtain ⟨i,hi,rfl⟩ := hA
  obtain ⟨j,hj,rfl⟩ := hC
  obtain ⟨r,hr,rfl⟩ := h₁
  obtain ⟨s,hs,rfl⟩ := h₂
  refine ⟨K,root,i,j,r,s,hi,hj,hr,hs,same,rfl,rfl,?_,ov⟩
  simp only [Matrix.mulVec_zero, zero_add]
  rw [length_sub, length_sub, length_sub, ← pos_cut, ← pos_cut, ← pos_cut, ← pos_cut]

/-- The shift of each arm of the prescribed pair, removed from its descendants. -/
theorem source_shift {d : ℕ} {root : Fin n} {W : List (Fin n)} (hW : sigma.iter d root = W) {i j : ℕ}
    (hi : i < W.length) (hj : j < W.length) {P Q : Tile n} {δ : Fin n → ℤ} (hP : P = (W[i],cut W i))
    (hQ : Q = (W[j],cut W j + δ)) (ne : P ≠ Q) : ∃ s : Tile n → Fin n → ℤ, s P = 0 ∧ s Q = δ ∧
      ∀ X, (X = P ∨ X = Q) → ∀ m A, Below sigma m X A →
        Below sigma (d+m) (root,0) (A.1,A.2 - (sigma.mat^m) *ᵥ s X) := by
  classical
  subst hW
  refine ⟨fun X => if X = P then 0 else δ,by simp,by simp [ne.symm],?_⟩
  rintro X (rfl | rfl) m A h
  · have b : Below sigma d (root,0) X := ⟨i,hi,by rw [hP]; simp⟩
    simpa using below_trans b h
  · have b : Below sigma d (root,0) ((sigma.iter d root)[j],cut (sigma.iter d root) j) := ⟨j,hj,by simp⟩
    have h' := below_shift (-δ) h
    have e : shift (-δ) X = ((sigma.iter d root)[j],cut (sigma.iter d root) j) := by
      rw [hQ]; simp [shift]
    rw [e] at h'
    have := below_trans b h'
    simp only [ne.symm, if_false]
    simpa [shift, Matrix.mulVec_neg, sub_eq_add_neg] using this

/-- An equal letter carried by two arms at displacement `v` is a return witness for
every overlapping pair of their descendants, compared at that displacement. Both
arm shifts are subtracted, so the arms may have exchanged roles. -/
theorem letter_return {d : ℕ} {root : Fin n} {m : ℕ} {X X' : Tile n} {s : Tile n → Fin n → ℤ}
    (hX : ∀ A, Below sigma m X A → Below sigma (d+m) (root,0) (A.1,A.2 - (sigma.mat^m) *ᵥ s X))
    (hX' : ∀ A, Below sigma m X' A → Below sigma (d+m) (root,0) (A.1,A.2 - (sigma.mat^m) *ᵥ s X'))
    {l α γ : Fin n} {z v a c : Fin n → ℤ} (l₁ : Below sigma m X (l,z)) (l₂ : Below sigma m X' (l,z+v))
    (hα : Below sigma m X (α,a)) (hγ : Below sigma m X' (γ,c))
    (ov : IsOverlap ell (α,γ,observedLength ell (c-v-a))) :
    sigma.RealOverlap beta ell (α,γ,observedLength ell (c-v-a)) := by
  have e : (c - (sigma.mat^m) *ᵥ s X') - ((z+v - (sigma.mat^m) *ᵥ s X') - (z - (sigma.mat^m) *ᵥ s X)) -
      (a - (sigma.mat^m) *ᵥ s X) = c-v-a := by abel
  have h := real_of_source (beta := beta) (hX _ hα) (hX' _ hγ) (hX' _ l₂) (hX _ l₁) rfl
    (by simp only [e]; exact ov)
  simp only [e] at h
  exact h

variable {P Q X Y X' Y' : Tile n} {B lo hi : ℝ} {m k : ℕ} {g : ℕ → Rec n} {U U' : List (Fin n)} {D : Fin n → ℤ}

/-- The letter read by both retained arms at the fork. -/
theorem retained_letter (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (N : ℕ) :
    ∃ b, Below sigma (m+N*k) Y (b,(g N).y) ∧ Below sigma (m+N*k) Y' (b,(g N).y+(g N).v) := by
  obtain ⟨_,s₂,_,s₄,_,_,_,_,b,t,t',_,_,_,eυ,eυ',_⟩ := I.adv N
  rw [eυ] at s₂
  rw [eυ'] at s₄
  exact ⟨b,s₂.tile,s₄.tile⟩

/-- The last letter written by both advancing arms before the next fork. -/
theorem advancing_letter (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (hU : U ≠ []) (N : ℕ) :
    ∃ l z, Below sigma (m+(N+1)*k) X (l,z) ∧ Below sigma (m+(N+1)*k) X' (l,z+(g (N+1)).v) := by
  obtain ⟨U₀,l,rfl⟩ : ∃ U₀ l, U = U₀ ++ [l] := by
    rcases List.eq_nil_or_concat U with h | ⟨p,l,h⟩
    · exact absurd h hU
    · exact ⟨p,l,by simpa using h⟩
  obtain ⟨s₁,_,s₃,_⟩ := I.adv N
  obtain ⟨lv,_,_,w₁,w₂,_⟩ := I.link N
  have r₁ := s₁.refine k
  have r₂ := s₃.refine k
  rw [w₁, List.append_assoc] at r₁
  rw [w₂, List.append_assoc] at r₂
  have t₁ := r₁.move.tile
  have t₂ := r₂.move.tile
  have lvl : m+N*k+k = m+(N+1)*k := by ring
  rw [lvl] at t₁ t₂
  refine ⟨l,_,t₁,?_⟩
  rw [lv]
  rw [Matrix.mulVec_add] at t₂
  have e : (sigma.mat^k) *ᵥ (g N).x + ab U₀ + (sigma.mat^k) *ᵥ (g N).v =
      (sigma.mat^k) *ᵥ (g N).x + (sigma.mat^k) *ᵥ (g N).v + ab U₀ := by abel
  rw [e]; exact t₂

/-- The two advancing arms are a genuine return pair of the original root word,
wherever they overlap: if no roles are exchanged, by the retained letter; in all
cases with `U` nonempty, by the last letter of `U`. -/
theorem advancing_return {d : ℕ} {root : Fin n} {W : List (Fin n)} (hW : sigma.iter d root = W) {i j : ℕ}
    (hi' : i < W.length) (hj : j < W.length) {δ : Fin n → ℤ} (hP : P = (W[i],cut W i)) (hQ : Q = (W[j],cut W j + δ))
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (N : ℕ) (case : X = X' ∨ U ≠ [])
    {α γ : Fin n} {a c : Fin n → ℤ} (hα : Below sigma (m+(N+1)*k) X (α,a)) (hγ : Below sigma (m+(N+1)*k) X' (γ,c))
    (ov : IsOverlap ell (α,γ,observedLength ell (c-(g (N+1)).v-a))) :
    sigma.RealOverlap beta ell (α,γ,observedLength ell (c-(g (N+1)).v-a)) := by
  obtain ⟨s,_,_,src⟩ := source_shift hW hi' hj hP hQ I.ne
  have hX : X = P ∨ X = Q := by rcases I.arms with h | h <;> simp [h.1]
  have hX' : X' = P ∨ X' = Q := by rcases I.arms' with h | h <;> simp [h.1]
  by_cases hU : U ≠ []
  · obtain ⟨l,z,l₁,l₂⟩ := advancing_letter I hU N
    exact letter_return (src X hX _) (src X' hX' _) l₁ l₂ hα hγ ov
  · obtain rfl : X = X' := case.resolve_right hU
    have YY : Y = Y' := by
      have := I.ne
      rcases I.arms with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases I.arms' with ⟨a',b'⟩ | ⟨a',b'⟩
      · rw [b, b']
      · exact absurd (a.symm.trans a') this
      · exact absurd (a'.symm.trans a) this
      · rw [b, b']
    subst YY
    have hY : Y = P ∨ Y = Q := by rcases I.arms with h | h <;> simp [h.2]
    obtain ⟨b,l₁,l₂⟩ := retained_letter I (N+1)
    have e : (c - (sigma.mat^(m+(N+1)*k)) *ᵥ s X) - (((g (N+1)).y+(g (N+1)).v - (sigma.mat^(m+(N+1)*k)) *ᵥ s Y) -
        ((g (N+1)).y - (sigma.mat^(m+(N+1)*k)) *ᵥ s Y)) - (a - (sigma.mat^(m+(N+1)*k)) *ᵥ s X) =
        c-(g (N+1)).v-a := by abel
    have h := real_of_source (beta := beta) (src X hX _ _ hα) (src X hX _ _ hγ) (src Y hY _ _ l₂) (src Y hY _ _ l₁) rfl
      (by simp only [e]; exact ov)
    simp only [e] at h
    exact h

/-- The two retained arms are always a genuine return pair. -/
theorem retained_return {d : ℕ} {root : Fin n} {W : List (Fin n)} (hW : sigma.iter d root = W) {i j : ℕ}
    (hi' : i < W.length) (hj : j < W.length) {δ : Fin n → ℤ} (hP : P = (W[i],cut W i)) (hQ : Q = (W[j],cut W j + δ))
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) (N : ℕ)
    {α γ : Fin n} {a c : Fin n → ℤ} (hα : Below sigma (m+N*k) Y (α,a)) (hγ : Below sigma (m+N*k) Y' (γ,c))
    (ov : IsOverlap ell (α,γ,observedLength ell (c-(g N).v-a))) :
    sigma.RealOverlap beta ell (α,γ,observedLength ell (c-(g N).v-a)) := by
  obtain ⟨s,_,_,src⟩ := source_shift hW hi' hj hP hQ I.ne
  have hY : Y = P ∨ Y = Q := by rcases I.arms with h | h <;> simp [h.2]
  have hY' : Y' = P ∨ Y' = Q := by rcases I.arms' with h | h <;> simp [h.2]
  obtain ⟨b,l₁,l₂⟩ := retained_letter I N
  exact letter_return (src Y hY _) (src Y' hY' _) l₁ l₂ hα hγ ov

/-- Complete descendants of two overlapping placed tiles. Without a common
labelled tile they form a trap; without a common cut the trap is seam-free. -/
theorem new_trap (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (A C : Tile n)
    (ov : IsOverlap ell (A.1,C.1,observedLength ell (C.2-A.2)))
    (noLabel : ∀ j A' C', Below sigma j A A' → Below sigma j C C' → A'.2 = C'.2 → A'.1 ≠ C'.1) :
    ∃ T : Finset (Overlap n), sigma.IsTrapSet beta ell T ∧ (A.1,C.1,observedLength ell (C.2-A.2)) ∈ T ∧
      ((∀ j A' C', Below sigma j A A' → Below sigma j C C' → A'.2 ≠ C'.2) → ∀ a ∈ T, a.2.2 ≠ 0) := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma A.1 pisot lengths
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have bounded (E : Fin n → ℤ) : ∃ b : ℝ, ∀ j, ‖H ((sigma.mat^j) *ᵥ E)‖ ≤ b := by
    obtain ⟨M,hM⟩ := decay E
    refine ⟨max 1 (∑ j ∈ Finset.range M, ‖H ((sigma.mat^j) *ᵥ E)‖),fun j => ?_⟩
    by_cases h : M ≤ j
    · exact (hM j h).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun j => ‖H ((sigma.mat^j) *ᵥ E)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
  -- a common start is a ghost difference, which the first depth-`n` descendants no longer see
  have ne0 (a : Fin n) : 0 < (sigma.iter n a).length := by
    by_contra! h
    have l := sigma.len_iter lengths n a
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)] at l
    simp only [len, List.map_nil, List.sum_nil] at l
    linarith [mul_pos (pow_pos hb n) (lengths.1 a)]
  have first (Z : Tile n) : Below sigma n Z ((sigma.iter n Z.1)[0]'(ne0 Z.1), (sigma.mat^n) *ᵥ Z.2) :=
    ⟨0, ne0 Z.1, by simp [cut, ab_nil]⟩
  have ghost (A' C' : Tile n) (z : observedLength ell (C'.2 - A'.2) = 0) :
      (sigma.mat^n) *ᵥ A'.2 = (sigma.mat^n) *ᵥ C'.2 := by
    have g := ghosts_die pisot lengths _ z
    rw [Matrix.mulVec_sub, sub_eq_zero] at g
    exact g.symm
  obtain ⟨bA,hA⟩ := bounded A.2
  obtain ⟨bC,hC⟩ := bounded C.2
  have size (Z : Tile n) (b : ℝ) (hZ : ∀ j, ‖H ((sigma.mat^j) *ᵥ Z.2)‖ ≤ b) (j : ℕ) (Z' : Tile n)
      (h : Below sigma j Z Z') : ‖H Z'.2‖ ≤ b + Bc := by
    obtain ⟨t,ht,rfl⟩ := h
    simp only [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hZ j) (cutB _ _ _))
  let St : Set (Overlap n) := {o | ∃ j A' C', Below sigma j A A' ∧ Below sigma j C C' ∧
    o = (A'.1,C'.1,observedLength ell (C'.2-A'.2)) ∧ IsOverlap ell o}
  let V := (fin roof (bC+Bc+(bA+Bc))).toFinset
  have finite : St.Finite := by
    refine Set.Finite.subset ((Finset.univ ×ˢ Finset.univ ×ˢ V.image (observedLength ell) :
      Finset (Fin n × Fin n × ℝ)).finite_toSet) ?_
    rintro o ⟨j,A',C',a,c,rfl,o₁,o₂⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨C'.2-A'.2,(Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩,rfl⟩
    · simp only at o₁ o₂
      rw [abs_le]
      constructor <;> linarith [cap A'.1, cap C'.1]
    · rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (size C bC hC j C' c) (size A bA hA j A' a))
  refine ⟨finite.toFinset,⟨?_,?_,?_⟩,?_,?_⟩
  · intro o ho
    obtain ⟨_,_,_,_,_,_,h⟩ := (Set.Finite.mem_toFinset _).mp ho
    exact h
  · intro o ho
    obtain ⟨j,A',C',a,c,rfl,_⟩ := (Set.Finite.mem_toFinset _).mp ho
    rintro ⟨l,z⟩
    obtain ⟨a₁,v₁⟩ := A'
    obtain ⟨c₁,w₁⟩ := C'
    simp only at l z
    subst l
    exact noLabel (j+n) _ _ (below_trans a (first _)) (below_trans c (first _)) (ghost _ _ z) rfl
  · intro o ho c' hc
    obtain ⟨j,A',C',a,c,rfl,_⟩ := (Set.Finite.mem_toFinset _).mp ho
    obtain ⟨p,q,hp,hq,rfl,o'⟩ := hc
    simp only at hp hq o' ⊢
    have one (b : Fin n) : sigma.iter 1 b = sigma.img b := by simp [Subst.iter]
    have bA' : Below sigma 1 A' ((sigma.img A'.1)[p],(sigma.mat^1) *ᵥ A'.2 + cut (sigma.img A'.1) p) :=
      ⟨p,by rw [one]; exact hp,by simp only [one]⟩
    have bC' : Below sigma 1 C' ((sigma.img C'.1)[q],(sigma.mat^1) *ᵥ C'.2 + cut (sigma.img C'.1) q) :=
      ⟨q,by rw [one]; exact hq,by simp only [one]⟩
    have e : beta * observedLength ell (C'.2-A'.2) + pos ell (sigma.img C'.1) q - pos ell (sigma.img A'.1) p =
        observedLength ell ((sigma.mat^1) *ᵥ C'.2 + cut (sigma.img C'.1) q -
          ((sigma.mat^1) *ᵥ A'.2 + cut (sigma.img A'.1) p)) := by
      rw [length_sub, length_sub, length_add, length_add, length_pow lengths, length_pow lengths, pos_cut, pos_cut]
      ring
    refine (Set.Finite.mem_toFinset _).mpr ⟨j+1,_,_,below_trans a bA',below_trans c bC',?_,o'⟩
    rw [e]
  · exact (Set.Finite.mem_toFinset _).mpr ⟨0,A,C,below_refl sigma A,below_refl sigma C,rfl,ov⟩
  · intro noCut o ho z
    obtain ⟨j,A',C',a,c,rfl,_⟩ := (Set.Finite.mem_toFinset _).mp ho
    exact noCut (j+n) _ _ (below_trans a (first A')) (below_trans c (first C')) (ghost A' C' z)

/-- The prescribed tiles can be carried into a family that no branch extends. The
relation `R` chooses common cuts or common labelled tiles. In that family every
branch meets the arm it replaces in every subinterval. Descendants of every
prescribed tile remain in the family. -/
theorem anchored_saturation (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) {R : Fin n → Fin n → Prop} (refl : ∀ a, R a a)
    (symm : ∀ a b, R a b → R b a) {lo hi : ℝ} {S₀ : Finset (Tile n)}
    (F₀ : Family sigma beta ell R lo hi S₀) :
    ∃ (lo' hi' : ℝ) (S : Finset (Tile n)) (m₀ : ℕ), Family sigma beta ell R lo' hi' S ∧
      beta^m₀*lo ≤ lo' ∧ hi' ≤ beta^m₀*hi ∧ (∀ Z ∈ S₀, ∃ Z' ∈ S, Below sigma m₀ Z Z') ∧
      ∀ m e w v γ, Branch sigma beta ell lo' hi' S m e w v γ → ∀ u z, e ≤ u → u < z → z ≤ w →
        ∃ α ∈ cfg sigma ell S m e, lft ell α = lft ell γ ∧ α ≠ γ ∧ Meet sigma beta ell R u z α γ := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨K,bound⟩ := family_bound (R := R) letter pisot lengths refl
  have main (t : ℕ) : ∀ (lo' hi' : ℝ) (S : Finset (Tile n)) (m₀ : ℕ), Family sigma beta ell R lo' hi' S →
      beta^m₀*lo ≤ lo' → hi' ≤ beta^m₀*hi → (∀ Z ∈ S₀, ∃ Z' ∈ S, Below sigma m₀ Z Z') → K ≤ S.card + t →
      ∃ (lo' hi' : ℝ) (S : Finset (Tile n)) (m₀ : ℕ), Family sigma beta ell R lo' hi' S ∧
        beta^m₀*lo ≤ lo' ∧ hi' ≤ beta^m₀*hi ∧ (∀ Z ∈ S₀, ∃ Z' ∈ S, Below sigma m₀ Z Z') ∧
        ∀ m e w v γ, Branch sigma beta ell lo' hi' S m e w v γ → ∀ u z, e ≤ u → u < z → z ≤ w →
          ∃ α ∈ cfg sigma ell S m e, lft ell α = lft ell γ ∧ α ≠ γ ∧ Meet sigma beta ell R u z α γ := by
    induction t with
    | zero =>
      intro lo' hi' S m₀ F a b c le
      refine ⟨lo',hi',S,m₀,F,a,b,c,fun m e w v γ br u z eu uz zw => ?_⟩
      rcases extend_or_meet lengths hb symm F br eu uz zw with G | h
      · exfalso
        have g := bound _ _ _ G
        rw [Finset.card_insert_of_notMem br.fresh,
          cfg_card lengths expands refl F br.inside.le (br.room.trans_le br.top)] at g
        omega
      · exact h
    | succ t ih =>
      intro lo' hi' S m₀ F a b c le
      by_cases all : ∀ m e w v γ, Branch sigma beta ell lo' hi' S m e w v γ → ∀ u z, e ≤ u → u < z → z ≤ w →
          ∃ α ∈ cfg sigma ell S m e, lft ell α = lft ell γ ∧ α ≠ γ ∧ Meet sigma beta ell R u z α γ
      · exact ⟨lo',hi',S,m₀,F,a,b,c,all⟩
      · push Not at all
        obtain ⟨m,e,w,v,γ,br,u,z,eu,uz,zw,no⟩ := all
        have e₂ := br.room.trans_le br.top
        have G := (extend_or_meet lengths hb symm F br eu uz zw).resolve_right (by
          rintro ⟨α,hα,x,y,M⟩
          exact no α hα x y M)
        have pm := (pow_pos hb m).le
        refine ih u z _ (m₀+m) G ?_ ?_ ?_ ?_
        · rw [pow_add]
          have := mul_le_mul_of_nonneg_left a pm
          have := br.inside
          nlinarith
        · rw [pow_add]
          have := mul_le_mul_of_nonneg_left b pm
          have := br.top
          nlinarith
        · intro Z hZ
          obtain ⟨Z',hZ',bl⟩ := c Z hZ
          refine ⟨tileAt sigma ell m e Z',?_,below_trans bl (tileAt_spec lengths hb F br.inside.le e₂ hZ').1⟩
          refine Finset.mem_insert_of_mem ?_
          unfold cfg
          exact Finset.mem_image_of_mem _ hZ'
        · rw [Finset.card_insert_of_notMem br.fresh,
            cfg_card lengths expands refl F br.inside.le e₂]
          omega
  refine main K lo hi S₀ 0 F₀ (by simp) (by simp) (fun Z hZ => ⟨Z,hZ,below_refl sigma Z⟩) (by omega)

/-- A rejoin returns every letter count: the two advancing words are permutations. -/
theorem rejoin_perm {ω ω' : List (Fin n)} (h : ab ω = ab ω') : ω.Perm ω' := by
  rw [List.perm_iff_count]
  intro a
  have := congrFun h a
  simp only [ab] at this
  exact_mod_cast this

/-- Residual transported across the two ordered words from the disagreement to the
rejoin. At prefixes `Y`, `Y'` the original residual of the retained cut `E` differs
by the prefix defect, and the defect of the whole words is zero. -/
theorem rejoin_residual {ω ω' Y Y' : List (Fin n)} (E : Fin n → ℤ) (h : ab ω = ab ω') (j : ℕ) :
    (E - ab Y') - (E - ab Y) = ab Y - ab Y' ∧ E - ab ω' = E - ab ω ∧
      ab (ω.flatMap (sigma.iter j)) = ab (ω'.flatMap (sigma.iter j)) := by
  refine ⟨by abel,by rw [h],?_⟩
  rw [ab_flatMap_iter, ab_flatMap_iter, h]

/-- After a labelled rejoin under a common retained tile, the two occurrences carry
the same original cuts, hence the same original residuals, on the whole inflated
common interval. A rejoin by itself changes no original residual. -/
theorem rejoin_original (lengths : sigma.LengthVec beta ell)
    (I : Itin sigma beta ell P Q B lo hi m k X Y X' Y' g U U' D) {l q : Fin n} {E₀ E₁ : Fin n → ℤ}
    (c : TileAt (g 0).τ 0 l E₀ ∧ TileAt (g 0).τ' 0 l E₀) (c' : TileAt (g 0).υ D q E₁ ∧ TileAt (g 0).υ' D q E₁)
    (j : ℕ) (E : Fin n → ℤ) (E0 : 0 ≤ observedLength ell E) (p : InPatch sigma beta ell k U j E₀ l E)
    (p' : InPatch sigma beta ell k U j E₁ q E) :
    (Cuts (g j).τ 0 E ↔ Cuts (g j).τ' 0 E) ∧ (Cuts (g j).υ D E ↔ Cuts (g j).υ' D E) := by
  obtain ⟨tA,tC,tB,tB'⟩ := I.tracks
  have go {w w' : ℕ → List (Fin n)} {O : Fin n → ℤ} {l : Fin n} {E₀ : Fin n → ℤ} (t : Track sigma beta ell k U B w O)
      (t' : Track sigma beta ell k U B w' O) (h : TileAt (w 0) O l E₀) (h' : TileAt (w' 0) O l E₀)
      (p : InPatch sigma beta ell k U j E₀ l E) (x : Cuts (w j) O E) : Cuts (w' j) O E := by
    obtain ⟨L,e,hO⟩ := t.flat 0 j
    obtain ⟨L',e',hO'⟩ := t'.flat 0 j
    rw [zero_add] at e e'
    exact transfer lengths e e' hO hO' t'.neg h h' x E0 p.1 p.2
  exact ⟨⟨go tA tC c.1 c.2 p,go tC tA c.2 c.1 p⟩,⟨go tB tB' c'.1 c'.2 p',go tB' tB c'.2 c'.1 p'⟩⟩

end PisotSpec.AdvancingReturn

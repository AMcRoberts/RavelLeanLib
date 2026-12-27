import Foundations.Substitutions.Dynamics.SlowSpan
import Foundations.Spectral.UnifiedCarrierGap

/-! Two shifted copies of one largest family.

Every tile of one copy that is not a tile of the other copy has a common labelled
descendant with it, at a depth bounded by a finite set of complete local types.
So the total length of unmatched tiles loses a fixed proportion. -/

namespace PisotSpec.UnmatchedDecay

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- All tiles of the depth `k` image of one tile. -/
noncomputable def desc (sigma : Subst n) (k : ℕ) (Q : Tile n) : Finset (Tile n) :=
  open Classical in Finset.univ.image fun i : Fin (sigma.iter k Q.1).length =>
    ((sigma.iter k Q.1)[i], (sigma.mat^k) *ᵥ Q.2 + cut (sigma.iter k Q.1) i)

theorem mem_desc (k : ℕ) (Q A : Tile n) : A ∈ desc sigma k Q ↔ Below sigma k Q A := by
  classical
  unfold desc Below
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i,i.2,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

/-- A deep descendant has an ancestor at every intermediate level. -/
theorem below_split (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {m k : ℕ} {P A : Tile n}
    (h : Below sigma (m+k) P A) : ∃ Q, Below sigma m P Q ∧ Below sigma k Q A := by
  obtain ⟨i₁,i₂⟩ := below_inside lengths h
  have lr := lft_lt_rgt lengths A
  have pk := pow_pos hb k
  have pm := pow_pos hb m
  obtain ⟨Q,q₁,q₂,q₃⟩ := below_exists (m := m) (t := lft ell A / beta^k) lengths (P := P)
    (by rw [le_div_iff₀ pk]; rw [pow_add] at i₁; linarith)
    (by rw [div_lt_iff₀ pk]; rw [pow_add] at i₂; linarith)
  rw [le_div_iff₀ pk] at q₂
  rw [div_lt_iff₀ pk] at q₃
  obtain ⟨B,b₁,b₂,b₃⟩ := below_exists (m := k) (t := lft ell A) lengths (P := Q) (by linarith) (by linarith)
  have e := below_unique lengths h (below_trans q₁ b₁) le_rfl lr b₂ b₃
  exact ⟨Q,q₁,e ▸ b₁⟩

theorem below_some (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (k : ℕ) (Q : Tile n) :
    ∃ A, Below sigma k Q A := by
  obtain ⟨A,h,_⟩ := below_exists (m := k) (t := beta^k * lft ell Q) lengths (P := Q) le_rfl
    (mul_lt_mul_of_pos_left (lft_lt_rgt lengths Q) (pow_pos hb k))
  exact ⟨A,h⟩

theorem below_unshift {m : ℕ} {P Q : Tile n} (v : Fin n → ℤ)
    (h : Below sigma m (shift v P) (shift ((sigma.mat^m) *ᵥ v) Q)) : Below sigma m P Q := by
  have := below_shift (-v) h
  simpa [shift, Matrix.mulVec_neg] using this

/-- One signed tile. -/
noncomputable def tl (Q : Tile n) : Fin n → Lau n := Pi.single Q.1 (mon Q.2)

/-- The chain of a finite set of tiles. -/
noncomputable def chi (F : Finset (Tile n)) : Fin n → Lau n := ∑ Q ∈ F, tl Q

theorem chain_sum (u : List (Fin n)) (D : Fin n → ℤ) :
    chain u D = ∑ i : Fin u.length, tl (u[i], D + cut u i) := by
  induction u generalizing D with
  | nil => simp [chain]
  | cons a u ih =>
    simp only [chain]
    rw [ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := u.length) fun i => tl ((a::u)[i.1]'(by rw [List.length_cons]; exact i.2), D + cut (a::u) i)).symm
    congr 1
    · simp [tl, cut, ab_nil]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [tl]
      congr 2
      simp only [cut]
      rw [Fin.val_succ, List.take_succ_cons, ab_cons, add_assoc]

theorem index_inj (lengths : sigma.LengthVec beta ell) (k : ℕ) (Q : Tile n) :
    Function.Injective fun i : Fin (sigma.iter k Q.1).length =>
      (((sigma.iter k Q.1)[i], (sigma.mat^k) *ᵥ Q.2 + cut (sigma.iter k Q.1) i) : Tile n) := by
  intro i j h
  have h₂ := congrArg (fun A : Tile n => observedLength ell A.2) h
  simp only [length_add, add_right_inj] at h₂
  rw [← pos_cut, ← pos_cut] at h₂
  rcases lt_trichotomy i.1 j.1 with lt | eq | lt
  · exact absurd h₂ (ne_of_lt (pos_strictMono ell lengths.1 _ lt j.2.le))
  · exact Fin.ext eq
  · exact absurd h₂.symm (ne_of_lt (pos_strictMono ell lengths.1 _ lt i.2.le))

theorem infl_tl (lengths : sigma.LengthVec beta ell) (k : ℕ) (Q : Tile n) :
    infl sigma k (tl Q) = chi (desc sigma k Q) := by
  classical
  unfold tl chi desc
  rw [infl_tile, chain_sum, Finset.sum_image fun i _ j _ h => index_inj lengths k Q h]

theorem desc_len (lengths : sigma.LengthVec beta ell) (k : ℕ) (Q : Tile n) :
    ∑ A ∈ desc sigma k Q, ell A.1 = beta^k * ell Q.1 := by
  classical
  unfold desc
  rw [Finset.sum_image fun i _ j _ h => index_inj lengths k Q h, ← sigma.len_iter lengths k Q.1]
  simp only []
  conv_rhs => rw [← List.ofFn_getElem (xs := (sigma.iter k Q.1))]
  simp [len]

theorem nrm_chi_le (F : Finset (Tile n)) : nrm (chi F) ≤ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [chi, nrm, wt_zero]
  | insert a s h ih =>
    unfold chi at ih ⊢
    rw [Finset.sum_insert h, Finset.card_insert_of_notMem h]
    refine (nrm_add_le _ _).trans ?_
    have one : nrm (tl a) = 1 := by
      unfold nrm tl
      rw [Finset.sum_eq_single a.1]
      · rw [Pi.single_eq_same, mon, wt_single]; simp
      · intro b _ ne; rw [Pi.single_eq_of_ne ne, wt_zero]
      · simp
    push_cast
    linarith

theorem nrm_neg (X : Fin n → Lau n) : nrm (-X) = nrm X := by
  unfold nrm
  exact Finset.sum_congr rfl fun a _ => wt_neg _ _

/-- Depth `k` image of a finite set of tiles. -/
noncomputable def D (sigma : Subst n) (k : ℕ) (F : Finset (Tile n)) : Finset (Tile n) :=
  open Classical in F.biUnion (desc sigma k)

theorem mem_D {k : ℕ} {F : Finset (Tile n)} {A : Tile n} : A ∈ D sigma k F ↔ ∃ Q ∈ F, Below sigma k Q A := by
  classical
  unfold D
  rw [Finset.mem_biUnion]
  simp only [mem_desc]

/-- A tile of the family rows, read in the frame shifted by `w`. -/
def Row (sigma : Subst n) (M : ℕ) (S : Finset (Tile n)) (w : Fin n → ℤ) (Q : Tile n) : Prop :=
  ∃ P ∈ S, Below sigma M P (shift w Q)

/-- The comparison of two finite sets of row tiles: windows, and the rule that a row
tile of the second copy over an unmatched tile is listed or is another tile of the first copy. -/
structure Comp (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (lo hi : ℝ) (S : Finset (Tile n)) (M : ℕ)
    (w₁ w₂ : Fin n → ℤ) (L₁ L₂ : Finset (Tile n)) : Prop where
  row : ∀ Q ∈ L₁, Row sigma M S w₁ Q
  low : ∀ Q ∈ L₁, beta^M*lo < lft ell Q + observedLength ell w₁
  high : ∀ Q ∈ L₁, rgt ell Q + observedLength ell w₁ ≤ beta^M*hi
  low' : ∀ Q ∈ L₁, beta^M*lo < lft ell Q + observedLength ell w₂
  high' : ∀ Q ∈ L₁, rgt ell Q + observedLength ell w₂ ≤ beta^M*hi
  cover : ∀ Q ∈ L₁, Q ∉ L₂ → ∀ C, Row sigma M S w₂ C → ∀ t, lft ell C ≤ t → t < rgt ell C →
    lft ell Q ≤ t → t < rgt ell Q → C ∈ L₂ ∨ Row sigma M S w₁ C ∧ C ≠ Q

/-- Two different tiles of the same copy have no common descendant. -/
theorem clash (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M j : ℕ} {w : Fin n → ℤ} {Q C A : Tile n}
    (hQ : Row sigma M S w Q) (hC : Row sigma M S w C) (ne : Q ≠ C) (a : Below sigma j Q A) (b : Below sigma j C A)
    (low : beta^M*lo < lft ell Q + observedLength ell w) (high : rgt ell Q + observedLength ell w ≤ beta^M*hi) : False := by
  obtain ⟨P,hP,p⟩ := hQ
  obtain ⟨P',hP',p'⟩ := hC
  have pj := pow_pos hb j
  have a' := below_trans p (below_shift w a)
  have b' := below_trans p' (below_shift w b)
  obtain ⟨i₁,i₂⟩ := below_inside lengths a
  have lr := lft_lt_rgt lengths A
  by_cases e : P = P'
  · subst e
    apply ne
    obtain ⟨j₁,j₂⟩ := below_inside lengths b
    have q := below_unique (t := lft ell A / beta^j + observedLength ell w) lengths p p'
      (by rw [lft_shift]; have : lft ell Q ≤ lft ell A / beta^j := by rw [le_div_iff₀ pj]; linarith
          linarith)
      (by rw [rgt_shift]; have : lft ell A / beta^j < rgt ell Q := by rw [div_lt_iff₀ pj]; linarith
          linarith)
      (by rw [lft_shift]; have : lft ell C ≤ lft ell A / beta^j := by rw [le_div_iff₀ pj]; linarith
          linarith)
      (by rw [rgt_shift]; have : lft ell A / beta^j < rgt ell C := by rw [div_lt_iff₀ pj]; linarith
          linarith)
    have h₁ := congrArg Prod.fst q
    have h₂ := congrArg Prod.snd q
    exact Prod.ext h₁ (add_right_cancel h₂)
  · refine F.free P hP P' hP' e (M+j) _ _ a' b' ?_ ?_ rfl rfl
    · rw [lft_shift, length_pow lengths, pow_add]
      have := mul_lt_mul_of_pos_left low pj
      linear_combination this + i₁
    · rw [lft_shift, length_pow lengths, pow_add]
      have := mul_le_mul_of_nonneg_left high pj.le
      linear_combination lr + i₂ + this

/-- Complete local types: a letter and the tiles of the other copy over its start. -/
def Good (sigma : Subst n) (T : Fin n × Finset (Tile n)) (d : ℕ) : Prop :=
  ∃ A, Below sigma d (T.1,0) A ∧ ∃ C ∈ T.2, Below sigma d C A

/-- One depth works for all types inside a finite set of displacements. -/
theorem uniform_depth (sigma : Subst n) (U : Finset (Tile n)) :
    ∃ K, ∀ (l : Fin n) (F : Finset (Tile n)), F ⊆ U → (∃ d, Good sigma (l,F) d) → ∃ d, d ≤ K ∧ Good sigma (l,F) d := by
  classical
  let depth : Fin n × Finset (Tile n) → ℕ := fun T => if h : ∃ d, Good sigma T d then h.choose else 0
  refine ⟨(Finset.univ ×ˢ U.powerset).sup depth,fun l F hF h => ⟨depth (l,F),?_,?_⟩⟩
  · exact Finset.le_sup (f := depth) (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powerset.mpr hF⟩)
  · simp only [depth, h, dif_pos]
    exact h.choose_spec

open Classical in
/-- The gap point of `s` below `z`: the least of `z` and the right ends of the tiles of `s`. -/
noncomputable def gapPt (ell : Fin n → ℝ) (s : Finset (Tile n)) (z : ℝ) : ℝ :=
  (insert z (s.image (rgt ell))).min' (Finset.insert_nonempty _ _)

theorem rgt_pos_gap (ell : Fin n → ℝ) (s : Finset (Tile n)) (t z : ℝ) (tz : t < z)
    (h : ∀ Q ∈ s, t < rgt ell Q) :
    t < gapPt ell s z ∧ gapPt ell s z ≤ z ∧ ∀ Q ∈ s, gapPt ell s z ≤ rgt ell Q := by
  classical
  refine ⟨(Finset.lt_min'_iff _ _).mpr fun y hy => ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun Q hQ => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQ))⟩
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact tz
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hy
    exact h Q hQ

/-- Maximality. A tile over the window and the current tiles at its start always
have a common labelled descendant. -/
theorem forced_match (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card) {m : ℕ} (T : Tile n)
    (low : beta^m*lo ≤ lft ell T) (high : lft ell T < beta^m*hi) :
    ∃ d A, Below sigma d T A ∧ ∃ C ∈ cfg sigma ell S m (lft ell T), Below sigma d C A := by
  classical
  have hb := zero_lt_one.trans expands
  by_cases inside : T ∈ cfg sigma ell S m (lft ell T)
  · exact ⟨0,T,below_refl sigma T,T,inside,below_refl sigma T⟩
  by_contra! none
  have lr := lft_lt_rgt lengths T
  let w := gapPt ell (cfg sigma ell S m (lft ell T)) (min (rgt ell T) (beta^m*hi))
  obtain ⟨w₁,w₂,w₃⟩ := rgt_pos_gap ell (cfg sigma ell S m (lft ell T)) (lft ell T) (min (rgt ell T) (beta^m*hi))
    (lt_min lr high) (fun Q hQ => by
      obtain ⟨_,_,_,_,h⟩ := (mem_cfg lengths hb F low high Q).mp hQ
      exact h)
  have base := cfg_family (m := m) (t := lft ell T) lengths hb F low high le_rfl w₁ (w₂.trans (min_le_right _ _)) w₃
  have big : Family sigma beta ell (fun a b => a = b) (lft ell T) w (insert T (cfg sigma ell S m (lft ell T))) := by
    refine ⟨w₁,?_,?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨le_rfl,w₂.trans (min_le_left _ _)⟩
      · exact base.inside Q hQ
    · intro A hA B hB ne k A' B' a b x y e l
      have e' : A' = B' := Prod.ext l e
      subst e'
      rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ne rfl
      · exact none k A' a B hB b
      · exact none k A' b A hA a
      · exact base.free A hA B hB ne k A' A' a b x y rfl rfl
  have := largest _ _ _ big
  rw [Finset.card_insert_of_notMem inside, cfg_card lengths expands (fun _ => rfl) F low high] at this
  omega

/-- Every unmatched tile of the first copy has, within a fixed depth, a descendant
that is a tile of the second copy. -/
theorem match_soon (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {K : ℕ}
    (hK : ∀ (l : Fin n) (F : Finset (Tile n)), F ⊆ U → (∃ d, Good sigma (l,F) d) → ∃ d, d ≤ K ∧ Good sigma (l,F) d)
    {M : ℕ} {w₁ w₂ : Fin n → ℤ} {L₁ L₂ : Finset (Tile n)} (c : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂)
    (finite : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (k : ℕ) (T : Tile n) (hT : T ∈ D sigma k L₁) (no : T ∉ D sigma k L₂) :
    ∃ A, Below sigma K T A ∧ A ∈ D sigma (k+K) L₂ := by
  classical
  have hb := zero_lt_one.trans expands
  have pk := pow_pos hb k
  obtain ⟨Q,hQ,q⟩ := mem_D.mp hT
  have nQ : Q ∉ L₂ := fun h => no (mem_D.mpr ⟨Q,h,q⟩)
  obtain ⟨i₁,i₂⟩ := below_inside lengths q
  have lr := lft_lt_rgt lengths T
  obtain ⟨T₂,hT₂⟩ : ∃ T₂, T₂ = shift ((sigma.mat^k) *ᵥ w₂) T := ⟨_,rfl⟩
  have l₂ : lft ell T₂ = lft ell T + beta^k*observedLength ell w₂ := by rw [hT₂, lft_shift, length_pow lengths]
  have low : beta^(M+k)*lo ≤ lft ell T₂ := by
    rw [l₂, pow_add]
    have := mul_lt_mul_of_pos_left (c.low' Q hQ) pk
    linear_combination this + i₁
  have high : lft ell T₂ < beta^(M+k)*hi := by
    rw [l₂, pow_add]
    have := mul_le_mul_of_nonneg_left (c.high' Q hQ) pk.le
    linear_combination lr + i₂ + this
  obtain ⟨d₀,A₀,h₀,C₀,hC₀,c₀⟩ := forced_match lengths expands F largest T₂ low high
  -- normalise by the start of the tile
  have norm (v : Fin n → ℤ) (d : ℕ) (X A : Tile n) (h : Below sigma d X A) :
      Below sigma d (shift v X) (shift ((sigma.mat^d) *ᵥ v) A) := below_shift v h
  have self : shift (-T₂.2) T₂ = (T₂.1,0) := by simp [shift]
  obtain ⟨d,dK,A,hA,C',hC',cA⟩ := hK T₂.1 ((cfg sigma ell S (M+k) (lft ell T₂)).image (shift (-T₂.2)))
    (by
      intro X hX
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨P,hP,p₁,p₂,p₃⟩ := (mem_cfg lengths hb F low high C).mp hC
      refine finite k T₂ C ?_ ⟨P,hP,by simpa [shift] using p₁⟩ p₂ p₃
      obtain ⟨P₁,hP₁,r⟩ := c.row Q hQ
      refine ⟨P₁,hP₁,?_⟩
      have := below_trans r (below_shift w₁ q)
      have e : shift ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ = shift ((sigma.mat^k) *ᵥ w₁) T := by
        rw [hT₂]; simp [shift]
      rw [e]; exact this)
    ⟨d₀,shift ((sigma.mat^d₀) *ᵥ (-T₂.2)) A₀,by rw [← self]; exact norm _ _ _ _ h₀,
      shift (-T₂.2) C₀,Finset.mem_image_of_mem _ hC₀,norm _ _ _ _ c₀⟩
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hC'
  obtain ⟨P,hP,p₁,p₂,p₃⟩ := (mem_cfg lengths hb F low high C).mp hC
  -- the common descendant, back in the frame of `T`
  obtain ⟨E,hE⟩ : ∃ E, E = shift ((sigma.mat^d) *ᵥ T.2) A := ⟨_,rfl⟩
  have TE : Below sigma d T E := by
    have h := norm T.2 d _ _ hA
    have e : shift T.2 (T₂.1,(0 : Fin n → ℤ)) = T := by rw [hT₂]; simp [shift]
    rw [e] at h
    rw [hE]; exact h
  obtain ⟨C₁,hC₁⟩ : ∃ C₁, C₁ = shift (-((sigma.mat^k) *ᵥ w₂)) C := ⟨_,rfl⟩
  have CE : Below sigma d C₁ E := by
    have h := norm T.2 d _ _ cA
    have e : shift T.2 (shift (-T₂.2) C) = C₁ := by rw [hC₁, hT₂]; simp [shift]; abel
    rw [e] at h
    rw [hE]; exact h
  obtain ⟨C₂,s₁,s₂⟩ := below_split lengths hb p₁
  obtain ⟨C₃,hC₃⟩ : ∃ C₃, C₃ = shift (-w₂) C₂ := ⟨_,rfl⟩
  have rowC : Row sigma M S w₂ C₃ := ⟨P,hP,by rw [hC₃]; simpa [shift] using s₁⟩
  have C31 : Below sigma k C₃ C₁ := by
    rw [hC₃, hC₁]
    have := below_shift (-w₂) s₂
    rwa [Matrix.mulVec_neg] at this
  have C3E : Below sigma (k+d) C₃ E := below_trans C31 CE
  have QE : Below sigma (k+d) Q E := below_trans q TE
  obtain ⟨j₁,j₂⟩ := below_inside lengths C31
  have lC : lft ell C₁ = lft ell C - beta^k*observedLength ell w₂ := by
    rw [hC₁, lft_shift, show -((sigma.mat^k) *ᵥ w₂) = (sigma.mat^k) *ᵥ (-w₂) by rw [Matrix.mulVec_neg],
      length_pow lengths, show observedLength ell (-w₂) = -observedLength ell w₂ by
        have := length_sub ell 0 w₂; rw [zero_sub] at this; rw [this]; simp [observedLength]]
    ring
  have rC : rgt ell C₁ = rgt ell C - beta^k*observedLength ell w₂ := by
    have h₁ : rgt ell C₁ = lft ell C₁ + ell C.1 := by rw [hC₁]; rfl
    have h₂ : rgt ell C = lft ell C + ell C.1 := rfl
    linarith
  have inL : C₃ ∈ L₂ := by
    rcases c.cover Q hQ nQ C₃ rowC (lft ell T / beta^k)
      (by rw [le_div_iff₀ pk]; linarith) (by rw [div_lt_iff₀ pk]; linarith)
      (by rw [le_div_iff₀ pk]; linarith) (by rw [div_lt_iff₀ pk]; linarith) with h | ⟨r,ne⟩
    · exact h
    · exact (clash lengths hb F (c.row Q hQ) r ne.symm QE C3E (c.low Q hQ) (c.high Q hQ)).elim
  obtain ⟨A',hA'⟩ := below_some lengths hb (K-d) E
  refine ⟨A',?_,mem_D.mpr ⟨C₃,inL,?_⟩⟩
  · have := below_trans TE hA'
    rwa [show d+(K-d) = K by omega] at this
  · have := below_trans C3E hA'
    rwa [show k+d+(K-d) = k+K by omega] at this

theorem sum_biUnion_le {α γ : Type*} [DecidableEq γ] (s : Finset α) (t : α → Finset γ) (f : γ → ℝ) (f0 : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert h]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have := Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun x _ => f0 x)
    linarith


/-! ## The exact value at the critical rate

`openLen X k Q j` is the length of the depth-`j` descendants of the level-`k` tile `Q` on which the
chain is not cleared. It never exceeds `β^j ℓ(Q)` and grows by at most `β` per level. It is the full
`β^j ℓ(Q)` at every depth exactly when `Q` is persistent, and it falls short at some depth exactly
when `Q` has a cleared descendant. `critVal` is its exact normalized value at the rate `β`. -/

section OpenLength

open Classical in
/-- The length of `R` if the chain is not cleared on it, else `0`. -/
noncomputable def openPart (ell : Fin n → ℝ) (Y : Fin n → Lau n) (R : Tile n) : ℝ :=
  if Cleared ell Y (lft ell R) (rgt ell R) then 0 else ell R.1

/-- The uncleared length at depth `j` below the level-`k` tile `Q`. -/
noncomputable def openLen (sigma : Subst n) (ell : Fin n → ℝ) (X : Fin n → Lau n) (k : ℕ)
    (Q : Tile n) (j : ℕ) : ℝ :=
  ∑ R ∈ desc sigma j Q, openPart ell (infl sigma (k+j) X) R

theorem openPart_of_cleared {Y : Fin n → Lau n} {R : Tile n} (h : Cleared ell Y (lft ell R) (rgt ell R)) :
    openPart ell Y R = 0 := by
  unfold openPart; rw [if_pos h]

theorem openPart_of_open {Y : Fin n → Lau n} {R : Tile n} (h : ¬ Cleared ell Y (lft ell R) (rgt ell R)) :
    openPart ell Y R = ell R.1 := by
  unfold openPart; rw [if_neg h]

theorem openPart_nonneg (lengths : sigma.LengthVec beta ell) (Y : Fin n → Lau n) (R : Tile n) :
    0 ≤ openPart ell Y R := by
  unfold openPart; split_ifs
  · exact le_rfl
  · exact (lengths.1 R.1).le

theorem openPart_le (lengths : sigma.LengthVec beta ell) (Y : Fin n → Lau n) (R : Tile n) :
    openPart ell Y R ≤ ell R.1 := by
  unfold openPart; split_ifs
  · exact (lengths.1 R.1).le
  · exact le_rfl

theorem openLen_nonneg (lengths : sigma.LengthVec beta ell) (X : Fin n → Lau n) (k : ℕ) (Q : Tile n)
    (j : ℕ) : 0 ≤ openLen sigma ell X k Q j :=
  Finset.sum_nonneg fun R _ => openPart_nonneg lengths _ R

/-- At most the full length of the descendants. -/
theorem openLen_le (lengths : sigma.LengthVec beta ell) (X : Fin n → Lau n) (k : ℕ) (Q : Tile n)
    (j : ℕ) : openLen sigma ell X k Q j ≤ beta^j * ell Q.1 := by
  rw [← desc_len lengths j Q]
  exact Finset.sum_le_sum fun R _ => openPart_le lengths _ R

/-- **The full length exactly when no descendant is cleared.** -/
theorem openLen_eq_iff (lengths : sigma.LengthVec beta ell) (X : Fin n → Lau n) (k : ℕ) (Q : Tile n)
    (j : ℕ) : openLen sigma ell X k Q j = beta^j * ell Q.1 ↔
      ∀ R, Below sigma j Q R → ¬ Cleared ell (infl sigma (k+j) X) (lft ell R) (rgt ell R) := by
  rw [← desc_len lengths j Q, openLen,
    Finset.sum_eq_sum_iff_of_le fun R _ => openPart_le lengths (infl sigma (k+j) X) R]
  constructor
  · intro h R r c
    have e := h R ((mem_desc j Q R).mpr r)
    rw [openPart_of_cleared c] at e
    exact (lengths.1 R.1).ne' e.symm
  · intro h R r
    exact openPart_of_open (h R ((mem_desc j Q R).mp r))

/-- **At most the critical rate**: one level multiplies the open length by at most `β`. -/
theorem openLen_succ_le (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) (j : ℕ) :
    openLen sigma ell X k Q (j+1) ≤ beta * openLen sigma ell X k Q j := by
  classical
  have sub : desc sigma (j+1) Q ⊆ (desc sigma j Q).biUnion (desc sigma 1) := fun A hA => by
    obtain ⟨R, r₁, r₂⟩ := below_split lengths hb ((mem_desc _ _ _).mp hA)
    exact Finset.mem_biUnion.mpr ⟨R, (mem_desc _ _ _).mpr r₁, (mem_desc _ _ _).mpr r₂⟩
  have f0 (A : Tile n) : 0 ≤ openPart ell (infl sigma (k+(j+1)) X) A := openPart_nonneg lengths _ A
  calc openLen sigma ell X k Q (j+1)
      = ∑ A ∈ desc sigma (j+1) Q, openPart ell (infl sigma (k+(j+1)) X) A := rfl
    _ ≤ ∑ A ∈ (desc sigma j Q).biUnion (desc sigma 1), openPart ell (infl sigma (k+(j+1)) X) A :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun A _ _ => f0 A
    _ ≤ ∑ R ∈ desc sigma j Q, ∑ A ∈ desc sigma 1 R, openPart ell (infl sigma (k+(j+1)) X) A :=
        sum_biUnion_le _ _ _ f0
    _ ≤ ∑ R ∈ desc sigma j Q, beta * openPart ell (infl sigma (k+j) X) R := by
        refine Finset.sum_le_sum fun R _ => ?_
        by_cases c : Cleared ell (infl sigma (k+j) X) (lft ell R) (rgt ell R)
        · rw [openPart_of_cleared c, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun A hA => openPart_of_cleared ?_)
          obtain ⟨i₁, i₂⟩ := below_inside lengths ((mem_desc _ _ _).mp hA)
          have h := c.infl lengths hb.le 1
          rw [pow_one, add_assoc] at h
          rw [pow_one] at i₁ i₂
          exact h.mono i₁ i₂
        · rw [openPart_of_open c]
          calc ∑ A ∈ desc sigma 1 R, openPart ell (infl sigma (k+(j+1)) X) A
              ≤ ∑ A ∈ desc sigma 1 R, ell A.1 := Finset.sum_le_sum fun A _ => openPart_le lengths _ A
            _ = beta * ell R.1 := by rw [desc_len lengths 1 R, pow_one]
    _ = beta * openLen sigma ell X k Q j := by rw [openLen, Finset.mul_sum]

/-- **The exact fastest value.** A tile is persistent exactly when its open length is the full
`β^j ℓ(Q)` at every depth. -/
theorem persistent_iff_openLen (lengths : sigma.LengthVec beta ell) {X : Fin n → Lau n} {k : ℕ}
    {Q : Tile n} : Persistent sigma ell X k Q ↔ ∀ j, openLen sigma ell X k Q j = beta^j * ell Q.1 :=
  ⟨fun h j => (openLen_eq_iff lengths X k Q j).mpr fun R r => h j R r,
    fun h j R r => (openLen_eq_iff lengths X k Q j).mp (h j) R r⟩

/-- Not slow exactly when some tile keeps its full length at the rate `β`. -/
theorem not_slow_iff_openLen (lengths : sigma.LengthVec beta ell) {X : Fin n → Lau n} :
    ¬ Slow sigma ell X ↔ ∃ k Q, ∀ j, openLen sigma ell X k Q j = beta^j * ell Q.1 := by
  rw [not_slow_iff]
  exact exists_congr fun k => exists_congr fun Q => persistent_iff_openLen lengths

/-- Slow exactly when below every tile the open length falls short of `β^j ℓ(Q)` at some depth. -/
theorem slow_iff_openLen (lengths : sigma.LengthVec beta ell) {X : Fin n → Lau n} :
    Slow sigma ell X ↔ ∀ k Q, ∃ j, openLen sigma ell X k Q j < beta^j * ell Q.1 := by
  constructor
  · intro h k Q
    by_contra! no
    exact (not_slow_iff_openLen lengths).mpr
      ⟨k, Q, fun j => le_antisymm (openLen_le lengths X k Q j) (no j)⟩ h
  · intro h
    by_contra ns
    obtain ⟨k, Q, full⟩ := (not_slow_iff_openLen lengths).mp ns
    obtain ⟨j, lt⟩ := h k Q
    exact lt.ne (full j)

/-- **The value at the critical rate**: `⨅ j, openLen j / β^j`. -/
noncomputable def critVal (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) : ℝ :=
  ⨅ j, openLen sigma ell X k Q j / beta^j

/-- The normalized open length decreases. -/
theorem openLen_div_antitone (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (X : Fin n → Lau n) (k : ℕ) (Q : Tile n) :
    Antitone fun j => openLen sigma ell X k Q j / beta^j := by
  refine antitone_nat_of_succ_le fun j => ?_
  have pj := pow_pos hb j
  rw [div_le_div_iff₀ (pow_pos hb (j+1)) pj, pow_succ]
  have := openLen_succ_le lengths hb X k Q j
  linear_combination mul_le_mul_of_nonneg_right this pj.le

theorem critVal_bdd (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) : BddBelow (Set.range fun j => openLen sigma ell X k Q j / beta^j) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (openLen_nonneg lengths X k Q j) (pow_pos hb j).le⟩

theorem critVal_nonneg (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) : 0 ≤ critVal sigma beta ell X k Q :=
  le_ciInf fun j => div_nonneg (openLen_nonneg lengths X k Q j) (pow_pos hb j).le

theorem le_critVal_iff (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) (c : ℝ) :
    c ≤ critVal sigma beta ell X k Q ↔ ∀ j, c * beta^j ≤ openLen sigma ell X k Q j := by
  rw [critVal, le_ciInf_iff (critVal_bdd lengths hb X k Q)]
  exact forall_congr' fun j => le_div_iff₀ (pow_pos hb j)

/-- **Exact lower value.** The open length at depth `j` is at least `critVal · β^j`. -/
theorem critVal_mul_le (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) (j : ℕ) :
    critVal sigma beta ell X k Q * beta^j ≤ openLen sigma ell X k Q j :=
  (le_critVal_iff lengths hb X k Q _).mp le_rfl j

theorem critVal_le (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n)
    (k : ℕ) (Q : Tile n) : critVal sigma beta ell X k Q ≤ ell Q.1 := by
  have h := critVal_mul_le lengths hb X k Q 0
  have u := openLen_le lengths X k Q 0
  simp only [pow_zero, mul_one, one_mul] at h u
  exact h.trans u

/-- **The fastest value is exactly the persistent case**: `critVal = ℓ(Q)`. -/
theorem critVal_eq_iff (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {X : Fin n → Lau n}
    {k : ℕ} {Q : Tile n} : critVal sigma beta ell X k Q = ell Q.1 ↔ Persistent sigma ell X k Q := by
  rw [persistent_iff_openLen lengths]
  constructor
  · intro e j
    refine le_antisymm (openLen_le lengths X k Q j) ?_
    have := critVal_mul_le lengths hb X k Q j
    rw [e, mul_comm] at this
    exact this
  · intro h
    refine le_antisymm (critVal_le lengths hb X k Q) ((le_critVal_iff lengths hb X k Q _).mpr ?_)
    intro j; rw [h j, mul_comm]

/-- **The exact dichotomy at `β`.** A chain is slow exactly when every tile's value at the
critical rate is strictly below its length; otherwise some tile has exactly its full length. -/
theorem slow_iff_critVal (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {X : Fin n → Lau n} :
    Slow sigma ell X ↔ ∀ k Q, critVal sigma beta ell X k Q < ell Q.1 := by
  constructor
  · intro h k Q
    refine lt_of_le_of_ne (critVal_le lengths hb X k Q) fun e => ?_
    exact not_slow_iff.mpr ⟨k, Q, (critVal_eq_iff lengths hb).mp e⟩ h
  · intro h
    by_contra ns
    obtain ⟨k, Q, p⟩ := not_slow_iff.mp ns
    exact (h k Q).ne ((critVal_eq_iff lengths hb).mpr p)

end OpenLength

/-- Coefficients of the chain of a finite set of tiles. -/
theorem coef_chi (F : Finset (Tile n)) (T : Tile n) : coef (chi F) T = if T ∈ F then 1 else 0 := by
  classical
  unfold chi
  rw [coef_sum]
  have one (Q : Tile n) : coef (tl Q) T = if Q = T then 1 else 0 := by
    unfold coef tl
    by_cases h : Q = T
    · subst h; simp [mon]
    · rw [if_neg h]
      by_cases e : T.1 = Q.1
      · rw [e, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
        intro e₂; exact h (Prod.ext e.symm e₂)
      · rw [Pi.single_eq_of_ne e]; rfl
  simp only [one]
  simp

/-- A tile of one family's image that is not a tile of the other's. -/
def Unmatched (sigma : Subst n) (L₁ L₂ : Finset (Tile n)) (d : ℕ) (T : Tile n) : Prop :=
  ¬ (T ∈ D sigma d L₁ ↔ T ∈ D sigma d L₂)

/-- The families of `L₁ ∪ L₂` with an unmatched depth-`d` tile meeting `(a, b)`. -/
noncomputable def layers (sigma : Subst n) (ell : Fin n → ℝ) (L₁ L₂ : Finset (Tile n)) (d : ℕ) (a b : ℝ) :
    Finset (Tile n) :=
  open Classical in (L₁ ∪ L₂).filter fun P =>
    ∃ T, Below sigma d P T ∧ Unmatched sigma L₁ L₂ d T ∧ lft ell T < b ∧ a < rgt ell T

theorem matched_below {L₁ L₂ : Finset (Tile n)} {d j : ℕ} {T T' : Tile n}
    (h₁ : T ∈ D sigma d L₁) (h₂ : T ∈ D sigma d L₂) (l : Below sigma j T T') :
    T' ∈ D sigma (d+j) L₁ ∧ T' ∈ D sigma (d+j) L₂ := by
  obtain ⟨P₁, m₁, b₁⟩ := mem_D.mp h₁
  obtain ⟨P₂, m₂, b₂⟩ := mem_D.mp h₂
  exact ⟨mem_D.mpr ⟨P₁, m₁, below_trans b₁ l⟩, mem_D.mpr ⟨P₂, m₂, below_trans b₂ l⟩⟩

theorem unmatched_parent {L₁ L₂ : Finset (Tile n)} {d : ℕ} {T : Tile n} (u : Unmatched sigma L₁ L₂ d T) :
    ∃ P ∈ L₁ ∪ L₂, Below sigma d P T := by
  by_cases h : T ∈ D sigma d L₁
  · obtain ⟨P, m, b⟩ := mem_D.mp h
    exact ⟨P, Finset.mem_union_left _ m, b⟩
  · have h₂ : T ∈ D sigma d L₂ := by
      by_contra h₂; exact u ⟨fun x => absurd x h, fun x => absurd x h₂⟩
    obtain ⟨P, m, b⟩ := mem_D.mp h₂
    exact ⟨P, Finset.mem_union_right _ m, b⟩

theorem unmatched_ancestor (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {L₁ L₂ : Finset (Tile n)}
    {d j : ℕ} {P T' : Tile n} (hP : P ∈ L₁ ∪ L₂) (l : Below sigma (d+j) P T')
    (u : Unmatched sigma L₁ L₂ (d+j) T') :
    ∃ T, Below sigma d P T ∧ Below sigma j T T' ∧ Unmatched sigma L₁ L₂ d T := by
  obtain ⟨T, l₁, l₂⟩ := below_split lengths hb l
  refine ⟨T, l₁, l₂, fun e => u ?_⟩
  have side : T ∈ D sigma d L₁ ∨ T ∈ D sigma d L₂ := by
    rcases Finset.mem_union.mp hP with m | m
    · exact Or.inl (mem_D.mpr ⟨P, m, l₁⟩)
    · exact Or.inr (mem_D.mpr ⟨P, m, l₁⟩)
  have both : T ∈ D sigma d L₁ ∧ T ∈ D sigma d L₂ := by
    rcases side with s | s
    · exact ⟨s, e.mp s⟩
    · exact ⟨e.mpr s, s⟩
  have := matched_below both.1 both.2 l₂
  exact ⟨fun _ => this.2, fun _ => this.1⟩

theorem layers_mono (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {L₁ L₂ : Finset (Tile n)}
    {d j : ℕ} {a b a' b' : ℝ} (ha : beta^j * a ≤ a') (hb' : b' ≤ beta^j * b) :
    layers sigma ell L₁ L₂ (d+j) a' b' ⊆ layers sigma ell L₁ L₂ d a b := by
  classical
  intro P hP
  simp only [layers, Finset.mem_filter] at hP ⊢
  obtain ⟨mP, T', l, u, x, y⟩ := hP
  obtain ⟨T, l₁, l₂, uT⟩ := unmatched_ancestor lengths hb mP l u
  obtain ⟨i₁, i₂⟩ := below_inside lengths l₂
  have pj := pow_pos hb j
  refine ⟨mP, T, l₁, uT, ?_, ?_⟩
  · by_contra c; push Not at c
    have := mul_le_mul_of_nonneg_left c pj.le
    linarith
  · by_contra c; push Not at c
    have := mul_le_mul_of_nonneg_left c pj.le
    linarith

theorem layers_drop (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {L₁ L₂ : Finset (Tile n)}
    {d K j : ℕ} {P T A : Tile n} (lT : Below sigma d P T) (lA : Below sigma K T A)
    (m₁ : A ∈ D sigma (d+K) L₁) (m₂ : A ∈ D sigma (d+K) L₂) {a' b' : ℝ}
    (ha : beta^j * lft ell A ≤ a') (hb' : b' ≤ beta^j * rgt ell A) (ab : a' < b') :
    P ∉ layers sigma ell L₁ L₂ (d+K+j) a' b' := by
  classical
  intro hP
  simp only [layers, Finset.mem_filter] at hP
  obtain ⟨_, T', l, u, x, y⟩ := hP
  obtain ⟨T'', l₁, l₂⟩ := below_split lengths hb l
  have pA : Below sigma (d+K) P A := below_trans lT lA
  have pj := pow_pos hb j
  obtain ⟨i₁, i₂⟩ := below_inside lengths l₂
  have lr := lft_lt_rgt lengths T'
  set s := max (lft ell T') a'
  have s₁ : s < rgt ell T' := max_lt lr y
  have s₂ : s < b' := max_lt x ab
  have e : A = T'' := by
    refine below_unique lengths pA l₁ (t := s / beta^j) ?_ ?_ ?_ ?_
    · rw [le_div_iff₀ pj]; linear_combination ha + le_max_right (lft ell T') a'
    · rw [div_lt_iff₀ pj]; linear_combination s₂ + hb'
    · rw [le_div_iff₀ pj]; linear_combination i₁ + le_max_left (lft ell T') a'
    · rw [div_lt_iff₀ pj]; linear_combination s₁ + i₂
  subst e
  have := matched_below m₁ m₂ l₂
  exact u ⟨fun _ => this.2, fun _ => this.1⟩

/-- A descendant inside any long enough window of an inflated tile. -/
theorem below_within (lengths : sigma.LengthVec beta ell) {m : ℕ} {Q : Tile n} {a b : ℝ}
    (h₁ : beta^m * lft ell Q ≤ a) (h₂ : b ≤ beta^m * rgt ell Q) (gap : a + 2 * ∑ c, ell c < b) :
    ∃ R, Below sigma m Q R ∧ a ≤ lft ell R ∧ rgt ell R ≤ b := by
  have cap (c : Fin n) : ell c ≤ ∑ c, ell c :=
    Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 ≤ ∑ c, ell c := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  obtain ⟨R, l, x, y⟩ := below_exists (m := m) (t := a + ∑ c, ell c) lengths (P := Q) (by linarith) (by linarith)
  have r : rgt ell R = lft ell R + ell R.1 := rfl
  refine ⟨R, l, ?_, ?_⟩
  · linarith [cap R.1]
  · linarith [cap R.1]

/-- **Exact decay of unmatched tiles.** If every unmatched tile of either image is matched within
`K` further steps, the difference of the two images is slow: on every tile, one family after another
is matched on a nested window, until no unmatched tile is left there. -/
theorem slow_of_soon (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {L₁ L₂ : Finset (Tile n)}
    {K : ℕ} (img₁ : ∀ k, infl sigma k (chi L₁) = chi (D sigma k L₁))
    (img₂ : ∀ k, infl sigma k (chi L₂) = chi (D sigma k L₂))
    (s₁ : ∀ k T, T ∈ D sigma k L₁ → T ∉ D sigma k L₂ → ∃ A, Below sigma K T A ∧ A ∈ D sigma (k+K) L₂)
    (s₂ : ∀ k T, T ∈ D sigma k L₂ → T ∉ D sigma k L₁ → ∃ A, Below sigma K T A ∧ A ∈ D sigma (k+K) L₁) :
    Slow sigma ell (chi L₁ - chi L₂) := by
  classical
  have hb := zero_lt_one.trans expands
  intro k Q
  have nz (d : ℕ) (T : Tile n) (h : coef (infl sigma d (chi L₁ - chi L₂)) T ≠ 0) :
      Unmatched sigma L₁ L₂ d T := by
    rw [infl_sub, img₁, img₂, sub_eq_add_neg, coef_add, coef_neg, coef_chi, coef_chi] at h
    intro e
    by_cases m : T ∈ D sigma d L₁
    · rw [if_pos m, if_pos (e.mp m)] at h; exact h (by ring)
    · rw [if_neg m, if_neg (fun x => m (e.mpr x))] at h; exact h (by ring)
  set Λ := ∑ c : Fin n, ell c with hΛ
  have cap (c : Fin n) : ell c ≤ Λ := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 ≤ Λ := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  have main : ∀ N : ℕ, ∀ j R, Below sigma j Q R →
      (layers sigma ell L₁ L₂ (k+j) (lft ell R) (rgt ell R)).card ≤ N →
      ∃ j' R', Below sigma j' Q R' ∧ Cleared ell (infl sigma (k+j') (chi L₁ - chi L₂)) (lft ell R') (rgt ell R') := by
    intro N
    induction N with
    | zero =>
      intro j R hR card
      refine ⟨j, R, hR, fun T hT => ?_⟩
      by_contra ov; push Not at ov
      obtain ⟨P, mP, lP⟩ := unmatched_parent (nz _ T hT)
      have : P ∈ layers sigma ell L₁ L₂ (k+j) (lft ell R) (rgt ell R) := by
        simp only [layers, Finset.mem_filter]
        exact ⟨mP, T, lP, nz _ T hT, ov.2, ov.1⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp card)] at this
      exact Finset.notMem_empty _ this
    | succ N ih =>
      intro j R hR card
      have ℓR := lengths.1 R.1
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((4*Λ+1) / ell R.1) expands
      rw [div_lt_iff₀ ℓR] at hi
      have pi := pow_pos hb i
      have rR : rgt ell R = lft ell R + ell R.1 := rfl
      set a := beta^i * lft ell R + Λ
      set b := beta^i * rgt ell R - Λ
      by_cases C : ∃ T, Unmatched sigma L₁ L₂ (k+j+i) T ∧ lft ell T < b ∧ a < rgt ell T
      · obtain ⟨T, uT, x, y⟩ := C
        have rT : rgt ell T = lft ell T + ell T.1 := rfl
        have inT₁ : beta^i * lft ell R ≤ lft ell T := by linarith [cap T.1]
        have inT₂ : rgt ell T ≤ beta^i * rgt ell R := by linarith [cap T.1]
        obtain ⟨P, mP, lP⟩ := unmatched_parent uT
        obtain ⟨A, lA, m₁, m₂⟩ : ∃ A, Below sigma K T A ∧ A ∈ D sigma (k+j+i+K) L₁ ∧
            A ∈ D sigma (k+j+i+K) L₂ := by
          by_cases h : T ∈ D sigma (k+j+i) L₁
          · have h₂ : T ∉ D sigma (k+j+i) L₂ := fun h₂ => uT ⟨fun _ => h₂, fun _ => h⟩
            obtain ⟨A, lA, mA⟩ := s₁ _ T h h₂
            obtain ⟨P₁, m, b₁⟩ := mem_D.mp h
            exact ⟨A, lA, mem_D.mpr ⟨P₁, m, below_trans b₁ lA⟩, mA⟩
          · have h₂ : T ∈ D sigma (k+j+i) L₂ := by
              by_contra h₂; exact uT ⟨fun x => absurd x h, fun x => absurd x h₂⟩
            obtain ⟨A, lA, mA⟩ := s₂ _ T h₂ h
            obtain ⟨P₂, m, b₂⟩ := mem_D.mp h₂
            exact ⟨A, lA, mA, mem_D.mpr ⟨P₂, m, below_trans b₂ lA⟩⟩
        obtain ⟨A₁, A₂⟩ := below_inside lengths lA
        have ℓA := lengths.1 A.1
        obtain ⟨i₂, hi₂⟩ := pow_unbounded_of_one_lt ((2*Λ+1) / ell A.1) expands
        rw [div_lt_iff₀ ℓA] at hi₂
        have pK := pow_pos hb K
        have p₂ := pow_pos hb i₂
        have rA : rgt ell A = lft ell A + ell A.1 := rfl
        obtain ⟨R'', l'', x'', y''⟩ := below_within lengths (m := i+K+i₂) (Q := R)
          (a := beta^i₂ * lft ell A) (b := beta^i₂ * rgt ell A)
          (by
            rw [pow_add, pow_add, mul_comm (beta^i * beta^K) (beta^i₂), mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ p₂.le
            calc beta^i * (beta^K * lft ell R) = beta^K * (beta^i * lft ell R) := by ring
              _ ≤ beta^K * lft ell T := mul_le_mul_of_nonneg_left inT₁ pK.le
              _ ≤ lft ell A := A₁)
          (by
            rw [pow_add, pow_add, mul_comm (beta^i * beta^K) (beta^i₂), mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ p₂.le
            calc rgt ell A ≤ beta^K * rgt ell T := A₂
              _ ≤ beta^K * (beta^i * rgt ell R) := mul_le_mul_of_nonneg_left inT₂ pK.le
              _ = beta^i * (beta^K * rgt ell R) := by ring)
          (by rw [← hΛ, rA, mul_add]; linarith)
        refine ih (j + (i+K+i₂)) R'' (below_trans hR l'') ?_
        have sub : layers sigma ell L₁ L₂ (k + (j + (i+K+i₂))) (lft ell R'') (rgt ell R'') ⊆
            (layers sigma ell L₁ L₂ (k+j) (lft ell R) (rgt ell R)).erase P := by
          intro P' hP'
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · rintro rfl
            refine layers_drop lengths hb (j := i₂) lP lA m₁ m₂ x'' y'' (lft_lt_rgt lengths R'') ?_
            rwa [show k+j+i+K+i₂ = k + (j + (i+K+i₂)) by omega]
          · obtain ⟨o₁, o₂⟩ := below_inside lengths l''
            have := layers_mono lengths hb (L₁ := L₁) (L₂ := L₂) (d := k+j) (j := i+K+i₂) o₁ o₂
            rw [show k+j+(i+K+i₂) = k + (j + (i+K+i₂)) by omega] at this
            exact this hP'
        have mem : P ∈ layers sigma ell L₁ L₂ (k+j) (lft ell R) (rgt ell R) := by
          have h := layers_mono lengths hb (L₁ := L₁) (L₂ := L₂) (d := k+j) (j := i)
            (a := lft ell R) (b := rgt ell R) (a' := a) (b' := b) (by linarith) (by linarith)
          refine h ?_
          simp only [layers, Finset.mem_filter]
          exact ⟨mP, T, lP, uT, x, y⟩
        have := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem mem] at this
        omega
      · push Not at C
        obtain ⟨R', l', x', y'⟩ := below_within lengths (m := i) (Q := R) (a := a) (b := b) (by linarith)
          (by linarith) (by
            have e : b - a = beta^i * ell R.1 - 2*Λ := by simp only [a, b, rgt, lft]; ring
            rw [← hΛ]; linarith)
        refine ⟨j+i, R', below_trans hR l', fun T hT => ?_⟩
        rw [← add_assoc] at hT
        have := C T (nz _ T hT)
        by_contra ov; push Not at ov
        have := this (by linarith)
        linarith
  obtain ⟨j', R', l', c'⟩ := main (L₁ ∪ L₂).card 0 Q (below_refl sigma Q)
    (by rw [add_zero]; exact Finset.card_le_card (Finset.filter_subset _ _))
  exact ⟨j', R', l', c'⟩

/-- The signed difference of two comparable finite sets of row tiles is slow. -/
theorem slow_comp (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    {U : Finset (Tile n)} {M : ℕ} {w₁ w₂ : Fin n → ℤ} {L₁ L₂ : Finset (Tile n)}
    (c₁ : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂) (c₂ : Comp sigma beta ell lo hi S M w₂ w₁ L₂ L₁)
    (f₁ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₁ - (sigma.mat^k) *ᵥ w₂) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M+k) S ((sigma.mat^k) *ᵥ w₂ - (sigma.mat^k) *ᵥ w₁) T₂ → Row sigma (M+k) S 0 C →
      lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C → shift (-T₂.2) C ∈ U) :
    Slow sigma ell (chi L₁ - chi L₂) := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨K,hK⟩ := uniform_depth sigma U
  have img (w₁ w₂) (L₁ L₂ : Finset (Tile n)) (c : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂) (k : ℕ) :
      infl sigma k (chi L₁) = chi (D sigma k L₁) := by
    unfold chi D
    rw [infl_sum, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun Q _ => infl_tl lengths k Q
    · intro Q hQ C hC ne
      rw [Function.onFun, Finset.disjoint_left]
      intro A a b
      exact clash lengths hb F (c.row Q hQ) (c.row C hC) ne ((mem_desc _ _ _).mp a) ((mem_desc _ _ _).mp b)
        (c.low Q hQ) (c.high Q hQ)
  have s₁ := match_soon lengths expands F largest hK c₁ f₁
  have s₂ := match_soon lengths expands F largest hK c₂ f₂
  exact slow_of_soon lengths expands (img _ _ _ _ c₁) (img _ _ _ _ c₂) s₁ s₂


section Coincidence

/-! **The singular case, produced.** A closed chain covers every point with signed multiplicity
zero, so a point carrying a nonzero tile carries two. The number of nonzero tiles over a point
never grows under inflation, and drops where two of them coincide. So a persistent tile of a closed
chain lies over two tiles of the chain that never coincide: an explicit family of `≥ 2` sheets,
each column of which holds exactly as many tiles as the family (`cfg_card`). No Pisot property,
determinant, irreducibility or moment criterion is used. -/

/-- Signed mass of a Laurent polynomial at lattice points of length at most `t`. -/
noncomputable def heav (ell : Fin n → ℝ) (t : ℝ) : Lau n →+ ℤ where
  toFun f := f.coeff.sum fun v c => if observedLength ell v ≤ t then c else 0
  map_zero' := by simp
  map_add' f g := by
    simp only [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp

theorem heav_apply (t : ℝ) (f : Lau n) :
    heav ell t f = ∑ v ∈ f.coeff.support, if observedLength ell v ≤ t then f.coeff v else 0 := rfl

theorem heav_single (t : ℝ) (v : Fin n → ℤ) (c : ℤ) :
    heav ell t (AddMonoidAlgebra.single v c) = if observedLength ell v ≤ t then c else 0 := by
  show (AddMonoidAlgebra.single v c).coeff.sum (fun w d => if observedLength ell w ≤ t then d else 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem heav_mon_mul (t : ℝ) (w : Fin n → ℤ) (f : Lau n) :
    heav ell t (mon w * f) =
      ∑ v ∈ f.coeff.support, if observedLength ell w + observedLength ell v ≤ t then f.coeff v else 0 := by
  conv_lhs => rw [expand f, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mon, AddMonoidAlgebra.single_mul_single, one_mul, heav_single, length_add]

/-- Signed number of tiles of `Y` over the point `t`. -/
noncomputable def signedCover (ell : Fin n → ℝ) (Y : Fin n → Lau n) (t : ℝ) : ℤ :=
  ∑ a, ∑ v ∈ (Y a).coeff.support,
    if observedLength ell v ≤ t ∧ t < observedLength ell v + ell a then (Y a).coeff v else 0

/-- The Heaviside reading of the boundary is minus the signed cover. -/
theorem heav_bd (pos : ∀ a, 0 < ell a) (Y : Fin n → Lau n) (t : ℝ) :
    heav ell t (bd Y) = -signedCover ell Y t := by
  unfold bd signedCover
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_mul, one_mul, map_sub, heav_mon_mul, heav_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [length_single]
  have pa := pos a
  rcases le_or_gt (observedLength ell v) t with h₂ | h₂
  · rcases lt_or_ge t (observedLength ell v + ell a) with h₃ | h₃
    · have h₁ : ¬ ell a + observedLength ell v ≤ t := by linarith
      simp [h₁, h₂, h₃]
    · have h₁ : ell a + observedLength ell v ≤ t := by linarith
      simp [h₁, h₂, not_lt.mpr h₃]
  · have h₁ : ¬ ell a + observedLength ell v ≤ t := by linarith
    simp [h₁, not_le.mpr h₂]

/-- **A closed chain covers every point with signed multiplicity zero.** -/
theorem signedCover_closed (pos : ∀ a, 0 < ell a) {Y : Fin n → Lau n} (closed : bd Y = 0) (t : ℝ) :
    signedCover ell Y t = 0 := by
  have h := heav_bd pos Y t
  rw [closed, map_zero] at h
  linarith

/-- The nonzero tiles of `Y` over the point `t`. -/
noncomputable def overSet (ell : Fin n → ℝ) (Y : Fin n → Lau n) (t : ℝ) : Finset (Tile n) :=
  open Classical in
  (Finset.univ ×ˢ Finset.univ.biUnion fun a => (Y a).coeff.support).filter
    fun T => coef Y T ≠ 0 ∧ lft ell T ≤ t ∧ t < rgt ell T

theorem mem_overSet {Y : Fin n → Lau n} {t : ℝ} {T : Tile n} :
    T ∈ overSet ell Y t ↔ coef Y T ≠ 0 ∧ lft ell T ≤ t ∧ t < rgt ell T := by
  classical
  unfold overSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨T.1, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h.1⟩⟩, h⟩⟩

theorem card_overSet_le (Y : Fin n → Lau n) (t : ℝ) :
    (overSet ell Y t).card ≤
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)).biUnion fun a => (Y a).coeff.support).card := by
  classical
  unfold overSet
  exact Finset.card_filter_le _ _

theorem signedCover_eq_sum (Y : Fin n → Lau n) (t : ℝ) :
    signedCover ell Y t = ∑ T ∈ overSet ell Y t, coef Y T := by
  classical
  unfold overSet
  rw [Finset.sum_filter, Finset.sum_product]
  unfold signedCover
  refine Finset.sum_congr rfl fun a _ => ?_
  calc _ = ∑ v ∈ (Y a).coeff.support,
        (if coef Y (a, v) ≠ 0 ∧ lft ell (a, v) ≤ t ∧ t < rgt ell (a, v) then coef Y (a, v) else 0) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have h : (Y a).coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
        simp only [coef, lft, rgt, ne_eq, h, not_false_eq_true, true_and]
    _ = _ := by
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun a => (Y a).coeff.support)
          (Finset.mem_univ a)) fun v _ hv => ?_
        have h : coef Y (a, v) = 0 := Finsupp.notMem_support_iff.mp hv
        simp [h]

/-- **No point carries exactly one tile of a closed chain.** -/
theorem card_overSet_ne_one (pos : ∀ a, 0 < ell a) {Y : Fin n → Lau n} (closed : bd Y = 0) (t : ℝ) :
    (overSet ell Y t).card ≠ 1 := by
  intro h
  obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h
  have e := signedCover_eq_sum (ell := ell) Y t
  rw [signedCover_closed pos closed, hT, Finset.sum_singleton] at e
  exact (mem_overSet.mp (by rw [hT]; exact Finset.mem_singleton_self T)).1 e.symm

/-- The tile of a literal image over a point it covers. -/
theorem tileAt_eq (lengths : sigma.LengthVec beta ell) {m : ℕ} {P U : Tile n} {s : ℝ}
    (b : Below sigma m P U) (l : lft ell U ≤ s) (r : s < rgt ell U) : tileAt sigma ell m s P = U := by
  classical
  have ex : ∃ Q, Below sigma m P Q ∧ lft ell Q ≤ s ∧ s < rgt ell Q := ⟨U, b, l, r⟩
  unfold tileAt
  rw [dif_pos ex]
  obtain ⟨b', l', r'⟩ := ex.choose_spec
  exact below_unique lengths b' b l' r' l r

/-- Every nonzero tile over `β^m t` of an inflation is the child over that point of a nonzero tile
over `t`. -/
theorem overSet_infl (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Y : Fin n → Lau n) (m : ℕ)
    (t : ℝ) : overSet ell (infl sigma m Y) (beta^m * t) ⊆
      (overSet ell Y t).image (tileAt sigma ell m (beta^m * t)) := by
  classical
  intro U hU
  obtain ⟨c, l, r⟩ := mem_overSet.mp hU
  obtain ⟨P, hP, b⟩ := supportIn_infl sigma m Y U c
  obtain ⟨i₁, i₂⟩ := below_inside lengths b
  have pm := pow_pos hb m
  have l' : lft ell P ≤ t := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left h pm
    linarith
  have r' : t < rgt ell P := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h pm.le
    linarith
  exact Finset.mem_image.mpr ⟨P, mem_overSet.mpr ⟨hP, l', r'⟩, tileAt_eq lengths b l r⟩

theorem card_overSet_infl (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Y : Fin n → Lau n)
    (m : ℕ) (t : ℝ) : (overSet ell (infl sigma m Y) (beta^m * t)).card ≤ (overSet ell Y t).card :=
  (Finset.card_le_card (overSet_infl lengths hb Y m t)).trans Finset.card_image_le

/-- Where two tiles over a point have the same child, the count over the point drops. -/
theorem card_overSet_infl_lt (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Y : Fin n → Lau n)
    (m : ℕ) (t : ℝ) {P P' : Tile n} (hP : P ∈ overSet ell Y t) (hP' : P' ∈ overSet ell Y t) (ne : P ≠ P')
    (e : tileAt sigma ell m (beta^m * t) P = tileAt sigma ell m (beta^m * t) P') :
    (overSet ell (infl sigma m Y) (beta^m * t)).card < (overSet ell Y t).card := by
  classical
  refine (Finset.card_le_card (overSet_infl lengths hb Y m t)).trans_lt ?_
  exact lt_of_le_of_ne Finset.card_image_le fun h => ne (Finset.card_image_iff.mp h hP hP' e)

theorem cleared_of_overSet (lengths : sigma.LengthVec beta ell) {Y : Fin n → Lau n} {a b : ℝ} (hab : a < b)
    (h : ∀ t, a ≤ t → t < b → overSet ell Y t = ∅) : Cleared ell Y a b := by
  intro T hT
  by_contra no
  push Not at no
  have mem : T ∈ overSet ell Y (max a (lft ell T)) :=
    mem_overSet.mpr ⟨hT, le_max_right _ _, max_lt no.1 (lft_lt_rgt lengths T)⟩
  rw [h _ (le_max_left _ _) (max_lt hab no.2)] at mem
  exact Finset.notMem_empty _ mem

/-- **Every singular case is produced.** A persistent tile of a closed chain has a descendant over
which two nonzero tiles of the inflated chain form a family: their descendants never coincide. -/
theorem persistent_family (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (closed : bd X = 0) {k : ℕ} {Q : Tile n} (p : Persistent sigma ell X k Q) :
    ∃ j R lo hi S, Below sigma j Q R ∧ lft ell R ≤ lo ∧ hi ≤ rgt ell R ∧
      Family sigma beta ell (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
      ∀ T ∈ S, coef (infl sigma (k+j) X) T ≠ 0 := by
  classical
  have hb := zero_lt_one.trans expands
  have cl (j : ℕ) : bd (infl sigma (k+j) X) = 0 := by rw [bd_infl, closed, map_zero]
  by_contra none
  have main : ∀ c j R, Below sigma j Q R →
      ¬ ∀ t, lft ell R ≤ t → t < rgt ell R → (overSet ell (infl sigma (k+j) X) t).card ≤ c := by
    intro c
    induction c with
    | zero =>
      intro j R hR bnd
      exact p j R hR (cleared_of_overSet lengths (lft_lt_rgt lengths R) fun t h₁ h₂ =>
        Finset.card_eq_zero.mp (Nat.le_zero.mp (bnd t h₁ h₂)))
    | succ c ih =>
      intro j R hR bnd
      obtain ⟨t0, a₀, b₀, big⟩ : ∃ t0, lft ell R ≤ t0 ∧ t0 < rgt ell R ∧
          c < (overSet ell (infl sigma (k+j) X) t0).card := by
        by_contra h
        push Not at h
        exact ih j R hR h
      have two : 1 < (overSet ell (infl sigma (k+j) X) t0).card := by
        have := card_overSet_ne_one lengths.1 (cl j) t0
        omega
      obtain ⟨T₁, m₁, T₂, m₂, ne⟩ := Finset.one_lt_card.mp two
      obtain ⟨c₁, l₁, r₁⟩ := mem_overSet.mp m₁
      obtain ⟨c₂, l₂, r₂⟩ := mem_overSet.mp m₂
      obtain ⟨hi, room, hR', h₁', h₂'⟩ : ∃ hi, t0 < hi ∧ hi ≤ rgt ell R ∧ hi ≤ rgt ell T₁ ∧
          hi ≤ rgt ell T₂ :=
        ⟨min (rgt ell R) (min (rgt ell T₁) (rgt ell T₂)), lt_min b₀ (lt_min r₁ r₂), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have inS (P : Tile n) (hP : P ∈ ({T₁, T₂} : Finset (Tile n))) (t : ℝ) (h₁ : t0 ≤ t)
          (h₂ : t < hi) : P ∈ overSet ell (infl sigma (k+j) X) t := by
        rcases Finset.mem_insert.mp hP with rfl | hP
        · exact mem_overSet.mpr ⟨c₁, l₁.trans h₁, h₂.trans_le h₁'⟩
        · rw [Finset.mem_singleton.mp hP]
          exact mem_overSet.mpr ⟨c₂, l₂.trans h₁, h₂.trans_le h₂'⟩
      -- the two tiles over `t0` would be a family; so two of their descendants coincide
      have nf : ¬ ∀ P ∈ ({T₁, T₂} : Finset (Tile n)), ∀ P' ∈ ({T₁, T₂} : Finset (Tile n)), P ≠ P' →
          ∀ m A B, Below sigma m P A → Below sigma m P' B → beta^m*t0 < lft ell A →
            lft ell A < beta^m*hi → A.2 = B.2 → ¬ A.1 = B.1 := by
        intro free
        refine none ⟨j, R, t0, hi, {T₁, T₂}, hR, a₀, hR', ⟨room, fun P hP => ?_, free⟩,
          (Finset.card_pair ne).ge, fun P hP => (mem_overSet.mp (inS P hP t0 le_rfl room)).1⟩
        rcases Finset.mem_insert.mp hP with rfl | hP
        · exact ⟨l₁, h₁'⟩
        · rw [Finset.mem_singleton.mp hP]
          exact ⟨l₂, h₂'⟩
      push Not at nf
      obtain ⟨P, hP, P', hP', ne', m, A, B, bA, bB, x, y, e₂, e₁⟩ := nf
      have AB : A = B := Prod.ext e₁ e₂
      have pm := pow_pos hb m
      obtain ⟨b, ab, hb₂, hb₃⟩ : ∃ b, lft ell A < b ∧ b ≤ rgt ell A ∧ b ≤ beta^m * hi :=
        ⟨min (rgt ell A) (beta^m * hi), lt_min (lft_lt_rgt lengths A) y, min_le_left _ _,
          min_le_right _ _⟩
      -- over `[lft A, b)` at depth `j + m` at most `c` tiles remain
      have drop : ∀ s, lft ell A ≤ s → s < b →
          (overSet ell (infl sigma (k+(j+m)) X) s).card ≤ c := by
        intro s h₁ h₂
        obtain ⟨t, st⟩ : ∃ t, beta^m * t = s := ⟨s / beta^m, mul_div_cancel₀ s pm.ne'⟩
        have t₁ : t0 ≤ t := (lt_of_mul_lt_mul_left (by rw [st]; linarith) pm.le).le
        have t₂ : t < hi := lt_of_mul_lt_mul_left (by rw [st]; linarith) pm.le
        have lt := card_overSet_infl_lt lengths hb (infl sigma (k+j) X) m t (inS P hP t t₁ t₂)
          (inS P' hP' t t₁ t₂) ne' (by
            rw [st, tileAt_eq lengths bA h₁ (h₂.trans_le hb₂), AB,
              tileAt_eq lengths bB (by rw [← AB]; exact h₁) (by rw [← AB]; exact h₂.trans_le hb₂)])
        rw [infl_comp, st] at lt
        have := bnd t (a₀.trans t₁) (t₂.trans_le hR')
        rw [← add_assoc]
        omega
      obtain ⟨i, hi'⟩ : ∃ i : ℕ, (2 * ∑ x, ell x) / (b - lft ell A) < beta^i :=
        pow_unbounded_of_one_lt _ expands
      have pi := pow_pos hb i
      have gap : beta^i * lft ell A + 2 * ∑ x, ell x < beta^i * b := by
        rw [div_lt_iff₀ (by linarith)] at hi'
        linear_combination hi'
      obtain ⟨R'', bR, lR, rR⟩ := below_within lengths (m := m+i) (Q := R) (a := beta^i * lft ell A)
        (b := beta^i * b) (by
          rw [pow_add, mul_comm (beta^m), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ pi.le
          have := mul_le_mul_of_nonneg_left a₀ pm.le
          linarith) (by
          rw [pow_add, mul_comm (beta^m), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb₃.trans (mul_le_mul_of_nonneg_left hR' pm.le)) pi.le) gap
      refine ih (j + (m+i)) R'' (below_trans hR bR) fun s h₁ h₂ => ?_
      obtain ⟨u, su⟩ : ∃ u, beta^i * u = s := ⟨s / beta^i, mul_div_cancel₀ s pi.ne'⟩
      have u₁ : lft ell A ≤ u := le_of_mul_le_mul_left (by rw [su]; linarith) pi
      have u₂ : u < b := lt_of_mul_lt_mul_left (by rw [su]; linarith) pi.le
      have mono := card_overSet_infl lengths hb (infl sigma (k+(j+m)) X) i u
      rw [infl_comp, su] at mono
      have d := drop u u₁ u₂
      rw [show k + (j + (m+i)) = k + (j+m) + i by omega]
      omega
  exact main _ 0 Q (below_refl sigma Q) fun t _ _ => card_overSet_le _ t

/-- **The singular sheets tile.** Over the window of a persistent tile, every column of the produced
family holds exactly as many tiles as the family, at least two, at every depth. -/
theorem persistent_sheets (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (closed : bd X = 0) {k : ℕ} {Q : Tile n} (p : Persistent sigma ell X k Q) :
    ∃ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
      ∀ m t, beta^m * lo ≤ t → t < beta^m * hi → (cfg sigma ell S m t).card = S.card := by
  obtain ⟨-, -, lo, hi, S, -, -, -, F, two, -⟩ := persistent_family lengths expands closed p
  exact ⟨lo, hi, S, F, two, fun m t h₁ h₂ => cfg_card lengths expands (fun _ => rfl) F h₁ h₂⟩

/-- **Coincidence makes every closed chain slow**: without a family of two sheets nothing persists.
No Pisot property, determinant, irreducibility or moment criterion. -/
theorem slow_of_coincidence (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (coin : ∀ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S → S.card ≤ 1)
    {X : Fin n → Lau n} (closed : bd X = 0) : Slow sigma ell X := by
  by_contra ns
  obtain ⟨k, Q, p⟩ := not_slow_iff.mp ns
  obtain ⟨-, -, lo, hi, S, -, -, -, F, two, -⟩ := persistent_family lengths expands closed p
  have := coin lo hi S F
  omega

end Coincidence

end PisotSpec.UnmatchedDecay

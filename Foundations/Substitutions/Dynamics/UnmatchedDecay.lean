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

theorem lft_lt_rgt (lengths : sigma.LengthVec beta ell) (Q : Tile n) : lft ell Q < rgt ell Q := by
  simp only [lft, rgt]; linarith [lengths.1 Q.1]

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
      nlinarith
    · rw [lft_shift, length_pow lengths, pow_add]
      have := mul_le_mul_of_nonneg_left high pj.le
      nlinarith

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

theorem rgt_pos_gap (ell : Fin n → ℝ) (s : Finset (Tile n)) (t z : ℝ) (tz : t < z)
    (h : ∀ Q ∈ s, t < rgt ell Q) : ∃ w, t < w ∧ w ≤ z ∧ ∀ Q ∈ s, w ≤ rgt ell Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z,tz,le_rfl,by simp⟩
  | insert a s hs ih =>
    obtain ⟨w,w₁,w₂,w₃⟩ := ih fun Q hQ => h Q (Finset.mem_insert_of_mem hQ)
    refine ⟨min w (rgt ell a),lt_min w₁ (h a (Finset.mem_insert_self _ _)),(min_le_left _ _).trans w₂,?_⟩
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (w₃ Q hQ)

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
  obtain ⟨w,w₁,w₂,w₃⟩ := rgt_pos_gap ell (cfg sigma ell S m (lft ell T)) (lft ell T) (min (rgt ell T) (beta^m*hi))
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
    nlinarith
  have high : lft ell T₂ < beta^(M+k)*hi := by
    rw [l₂, pow_add]
    have := mul_le_mul_of_nonneg_left (c.high' Q hQ) pk.le
    nlinarith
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

/-- Unmatched tiles decay: their number is negligible against `beta^k`. -/
theorem unmatched_small (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (L₁ L₂ : Finset (Tile n)) (K : ℕ)
    (soon : ∀ k T, T ∈ D sigma k L₁ → T ∉ D sigma k L₂ → ∃ A, Below sigma K T A ∧ A ∈ D sigma (k+K) L₂)
    (ε : ℝ) (ε0 : 0 < ε) : ∃ k₀, ∀ k, k₀ ≤ k →
      (((open Classical in D sigma k L₁ \ D sigma k L₂) : Finset (Tile n)).card : ℝ) ≤ ε * beta^k := by
  classical
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  let N : ℕ → Finset (Tile n) := fun k => D sigma k L₁ \ D sigma k L₂
  let u : ℕ → ℝ := fun k => ∑ A ∈ N k, ell A.1
  have u0 (k) : 0 ≤ u k := Finset.sum_nonneg fun A _ => (pos A.1).le
  -- parents of unmatched tiles are unmatched
  have parent (k j : ℕ) (A : Tile n) (hA : A ∈ N (k+j)) : ∃ T ∈ N k, A ∈ desc sigma j T := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨Q,hQ,q⟩ := mem_D.mp h₁
    obtain ⟨T,t₁,t₂⟩ := below_split lengths hb q
    refine ⟨T,Finset.mem_sdiff.mpr ⟨mem_D.mpr ⟨Q,hQ,t₁⟩,fun h => h₂ ?_⟩,(mem_desc _ _ _).mpr t₂⟩
    obtain ⟨Q',hQ',q'⟩ := mem_D.mp h
    exact mem_D.mpr ⟨Q',hQ',below_trans q' t₂⟩
  have grow (k j : ℕ) : u (k+j) ≤ beta^j * u k := by
    have sub : N (k+j) ⊆ (N k).biUnion (desc sigma j) := fun A hA => by
      obtain ⟨T,hT,h⟩ := parent k j A hA
      exact Finset.mem_biUnion.mpr ⟨T,hT,h⟩
    calc u (k+j) ≤ ∑ A ∈ (N k).biUnion (desc sigma j), ell A.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun A _ _ => (pos A.1).le
      _ ≤ ∑ T ∈ N k, ∑ A ∈ desc sigma j T, ell A.1 := sum_biUnion_le _ _ _ fun A => (pos A.1).le
      _ = beta^j * u k := by
          simp only [desc_len lengths]
          rw [Finset.mul_sum]
  by_cases some : Nonempty (Fin n)
  swap
  · refine ⟨0,fun k _ => ?_⟩
    have : (D sigma k L₁ \ D sigma k L₂) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A _
      exact some ⟨A.1⟩
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg ε0.le (pow_pos hb k).le
  obtain ⟨a₀⟩ := some
  obtain ⟨a₁,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell ⟨a₀,Finset.mem_univ _⟩
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (pos a₀).trans_le (cap _)
  have μ0 := pos a₁
  let δ := ell a₁ / roof
  have δ0 : 0 < δ := div_pos μ0 roof0
  have loss (k : ℕ) : u (k+K) ≤ (beta^K - δ) * u k := by
    choose! A hA₁ hA₂ using fun T (hT : T ∈ N k) =>
      soon k T (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hT).2
    have sub : N (k+K) ⊆ (N k).biUnion fun T => (desc sigma K T).erase (A T) := fun B hB => by
      obtain ⟨T,hT,h⟩ := parent k K B hB
      refine Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_erase.mpr ⟨?_,h⟩⟩
      rintro rfl
      exact (Finset.mem_sdiff.mp hB).2 (hA₂ T hT)
    calc u (k+K) ≤ ∑ B ∈ (N k).biUnion fun T => (desc sigma K T).erase (A T), ell B.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun B _ _ => (pos B.1).le
      _ ≤ ∑ T ∈ N k, ∑ B ∈ (desc sigma K T).erase (A T), ell B.1 := sum_biUnion_le _ _ _ fun B => (pos B.1).le
      _ ≤ ∑ T ∈ N k, (beta^K - δ) * ell T.1 := by
          refine Finset.sum_le_sum fun T hT => ?_
          have e := Finset.add_sum_erase (desc sigma K T) (fun B => ell B.1) ((mem_desc _ _ _).mpr (hA₁ T hT))
          rw [desc_len lengths] at e
          have l := least (A T).1 (Finset.mem_univ _)
          have r : δ * ell T.1 ≤ ell a₁ := by
            simp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ roof0]
            exact mul_le_mul_of_nonneg_left (cap _) μ0.le
          linarith
      _ = _ := by rw [← Finset.mul_sum]
  -- normalised lengths via UnifiedCarrierGap
  by_cases hK : K = 0
  · subst hK
    have hloss0 := loss 0
    simp only [add_zero, pow_zero] at hloss0
    have hu0 : u 0 = 0 := le_antisymm (by nlinarith [u0 0, δ0]) (u0 0)
    refine ⟨0, fun k _ => ?_⟩
    have le : u k ≤ ε * ell a₁ * beta ^ k := by
      calc u k = u (0 + k) := by rw [zero_add]
        _ ≤ beta ^ k * u 0 := grow 0 k
        _ = 0 := by rw [hu0, mul_zero]
        _ ≤ ε * ell a₁ * beta ^ k := mul_nonneg (mul_nonneg ε0.le μ0.le) (pow_pos hb k).le
    have count : ((N k).card : ℝ) * ell a₁ ≤ u k := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun A _ => least A.1 (Finset.mem_univ _)
    have : ((N k).card : ℝ) * ell a₁ ≤ (ε * beta ^ k) * ell a₁ := by linarith
    exact le_of_mul_le_mul_right this μ0
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  have pK := pow_pos hb K
  let q := 1 - δ / beta ^ K
  have q1 : q < 1 := by simp only [q]; linarith [div_pos δ0 pK]
  let q' := max q 0
  have q0' : 0 ≤ q' := le_max_right _ _
  have q1' : q' < 1 := max_lt q1 one_pos
  have sys : Foundations.Spectral.UnifiedCarrierGap.BlockedScaleSystem u beta K q' :=
    { nonneg := u0
      beta_pos := hb
      block_pos := hKpos
      q_nonneg := q0'
      step_grow := grow
      block_drop := fun j => by
        have e : beta ^ K - δ = q * beta ^ K := by simp only [q]; field_simp
        calc
          u (j * K + K) ≤ (beta ^ K - δ) * u (j * K) := loss (j * K)
          _ ≤ q' * beta ^ K * u (j * K) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) pK.le)
              (u0 _) }
  obtain ⟨k₀, hk₀⟩ := sys.scale_negligible q1' (mul_pos ε0 μ0)
  refine ⟨k₀, fun k hk => ?_⟩
  have count : ((N k).card : ℝ) * ell a₁ ≤ u k := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun A _ => least A.1 (Finset.mem_univ _)
  have hle : u k ≤ (ε * ell a₁) * beta ^ k := hk₀ k hk
  have : ((N k).card : ℝ) * ell a₁ ≤ (ε * beta ^ k) * ell a₁ := by linarith
  exact le_of_mul_le_mul_right this μ0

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
    Slow sigma beta (chi L₁ - chi L₂) := by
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
  intro ε ε0
  obtain ⟨k₁,h₁⟩ := unmatched_small lengths expands L₁ L₂ K s₁ (ε/2) (by linarith)
  obtain ⟨k₂,h₂⟩ := unmatched_small lengths expands L₂ L₁ K s₂ (ε/2) (by linarith)
  refine ⟨max k₁ k₂,fun k hk => ?_⟩
  rw [infl_sub, img _ _ _ _ c₁, img _ _ _ _ c₂]
  have e : chi (D sigma k L₁) - chi (D sigma k L₂) =
      chi (D sigma k L₁ \ D sigma k L₂) + -chi (D sigma k L₂ \ D sigma k L₁) := by
    unfold chi
    have a := Finset.sum_sdiff (f := tl) (Finset.inter_subset_left : D sigma k L₁ ∩ D sigma k L₂ ⊆ D sigma k L₁)
    have b := Finset.sum_sdiff (f := tl) (Finset.inter_subset_right : D sigma k L₁ ∩ D sigma k L₂ ⊆ D sigma k L₂)
    rw [Finset.sdiff_inter_self_left] at a
    rw [Finset.sdiff_inter_self_right] at b
    rw [← a, ← b]; abel
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_neg]
  have a := (nrm_chi_le (D sigma k L₁ \ D sigma k L₂)).trans (h₁ k ((le_max_left _ _).trans hk))
  have b := (nrm_chi_le (D sigma k L₂ \ D sigma k L₁)).trans (h₂ k ((le_max_right _ _).trans hk))
  linarith

end PisotSpec.UnmatchedDecay

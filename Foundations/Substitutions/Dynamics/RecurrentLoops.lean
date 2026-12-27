import Foundations.Substitutions.Dynamics.UnmatchedDecay

/-! Long loops of a largest family.

One nonzero integer translation `v` from a fixed finite set carries the whole set
of current tiles to itself at two times that are arbitrarily far apart. The signed
difference of the two shifted copies between these times is a closed slow chain.
Its first moment in any bounded direction grows with the distance unless that
direction vanishes on `v`. -/

namespace PisotSpec.RecurrentLoops

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem sum_Ico_tel {G : Type*} [AddCommGroup G] (f : ℕ → G) {i j : ℕ} (h : i ≤ j) :
    ∑ r ∈ Finset.Ico i j, (f (r+1) - f r) = f j - f i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; abel

/-- Telescoping along one row. -/
theorem row_tel (lengths : sigma.LengthVec beta ell) {G : Type*} [AddCommGroup G] (g : (Fin n → ℤ) → G) {M : ℕ}
    {P X Y : Tile n} {x y : ℝ} (xy : x ≤ y) (hX : Below sigma M P X) (x₁ : lft ell X ≤ x) (x₂ : x < rgt ell X)
    (hY : Below sigma M P Y) (y₁ : lft ell Y ≤ y) (y₂ : y < rgt ell Y) :
    (∑ Q ∈ (open Classical in (desc sigma M P).filter fun Q => x < rgt ell Q ∧ rgt ell Q ≤ y),
      (g (Q.2 + Pi.single Q.1 1) - g Q.2)) = g Y.2 - g X.2 := by
  classical
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter M P.1 = W := ⟨_,rfl⟩
  let c : ℕ → Fin n → ℤ := fun i => (sigma.mat^M) *ᵥ P.2 + cut W i
  obtain ⟨i₀,hi₀,rfl⟩ := hX
  obtain ⟨i₁,hi₁,rfl⟩ := hY
  simp only [hW] at hi₀ hi₁ x₁ x₂ y₁ y₂ ⊢
  have step (i : ℕ) (hi : i < W.length) : c (i+1) = c i + Pi.single W[i] 1 := by
    simp only [c, cut]
    rw [List.take_succ_eq_append_getElem hi, ab_append, ab_cons, ab_nil, add_zero, add_assoc]
  have rr (i : ℕ) (hi : i < W.length) : rgt ell (W[i],c i) = observedLength ell (c (i+1)) := by
    rw [step i hi, length_add, length_single]; rfl
  have mono {i j : ℕ} (h : i < j) (hj : j ≤ W.length) : observedLength ell (c i) < observedLength ell (c j) := by
    simp only [c]
    rw [length_add, length_add, ← pos_cut, ← pos_cut]
    have := pos_strictMono ell lengths.1 W h hj
    linarith
  have mono' {i j : ℕ} (h : i ≤ j) (hj : j ≤ W.length) : observedLength ell (c i) ≤ observedLength ell (c j) := by
    rcases eq_or_lt_of_le h with e | l
    · rw [e]
    · exact (mono l hj).le
  change observedLength ell (c i₀) ≤ x at x₁
  change observedLength ell (c i₁) ≤ y at y₁
  have x₂' : x < observedLength ell (c (i₀+1)) := by rw [← rr i₀ hi₀]; exact x₂
  have y₂' : y < observedLength ell (c (i₁+1)) := by rw [← rr i₁ hi₁]; exact y₂
  have le : i₀ ≤ i₁ := by
    by_contra! lt
    have := mono' (show i₁+1 ≤ i₀ by omega) hi₀.le
    linarith
  have whole : (∑ Q ∈ (desc sigma M P).filter fun Q => x < rgt ell Q ∧ rgt ell Q ≤ y,
      (g (Q.2 + Pi.single Q.1 1) - g Q.2)) =
      ∑ i ∈ Finset.range W.length, if x < observedLength ell (c (i+1)) ∧ observedLength ell (c (i+1)) ≤ y then
        g (c (i+1)) - g (c i) else 0 := by
    rw [Finset.sum_filter]
    unfold desc
    rw [Finset.sum_image fun i _ j _ h => index_inj lengths M P h, Finset.sum_range]
    subst hW
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₁ := rr i.1 i.2
    have e₂ := step i.1 i.2
    simp only [c] at e₁ e₂ ⊢
    simp only [Fin.getElem_fin]
    rw [e₁, ← e₂]
  rw [whole, ← Finset.sum_filter]
  have set : (Finset.range W.length).filter (fun i => x < observedLength ell (c (i+1)) ∧
      observedLength ell (c (i+1)) ≤ y) = Finset.Ico i₀ i₁ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi,a,b⟩
      constructor
      · by_contra! lt
        have := mono' (show i+1 ≤ i₀ by omega) hi₀.le
        linarith
      · by_contra! ge
        have := mono' (show i₁+1 ≤ i+1 by omega) (by omega)
        linarith
    · rintro ⟨a,b⟩
      refine ⟨by omega,?_,?_⟩
      · have := mono' (show i₀+1 ≤ i+1 by omega) (by omega)
        linarith
      · have := mono' (show i+1 ≤ i₁ by omega) hi₁.le
        linarith
  rw [set, sum_Ico_tel (fun i => g (c i)) le]

/-- Row tiles that end in `(x,y]`. -/
noncomputable def seg (sigma : Subst n) (ell : Fin n → ℝ) (M : ℕ) (S : Finset (Tile n)) (x y : ℝ) : Finset (Tile n) :=
  open Classical in (S.biUnion (desc sigma M)).filter fun Q => x < rgt ell Q ∧ rgt ell Q ≤ y

theorem mem_seg {M : ℕ} {S : Finset (Tile n)} {x y : ℝ} {Q : Tile n} :
    Q ∈ seg sigma ell M S x y ↔ Row sigma M S 0 Q ∧ x < rgt ell Q ∧ rgt ell Q ≤ y := by
  classical
  unfold seg Row
  rw [Finset.mem_filter, Finset.mem_biUnion]
  simp only [mem_desc]
  have : shift 0 Q = Q := by simp [shift]
  rw [this]

section Window

variable {lo hi : ℝ} {S : Finset (Tile n)}

theorem one_row (lengths : sigma.LengthVec beta ell)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {P P' Q : Tile n} (hP : P ∈ S) (hP' : P' ∈ S)
    (a : Below sigma M P Q) (b : Below sigma M P' Q) (low : beta^M*lo < lft ell Q) (high : rgt ell Q ≤ beta^M*hi) : P = P' := by
  by_contra ne
  exact F.free P hP P' hP' ne M Q Q a b low ((lft_lt_rgt lengths Q).trans_le high) rfl rfl

theorem cfg_sum (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {t : ℝ} (h₁ : beta^M*lo ≤ t) (h₂ : t < beta^M*hi)
    {G : Type*} [AddCommMonoid G] (g : Tile n → G) :
    ∑ Q ∈ cfg sigma ell S M t, g Q = ∑ P ∈ S, g (tileAt sigma ell M t P) := by
  classical
  have card := cfg_card lengths expands (fun _ => rfl) F h₁ h₂
  unfold cfg at card ⊢
  rw [Finset.sum_image]
  exact Finset.card_image_iff.mp card

/-- Telescoping over all rows, between two times. -/
theorem seg_tel (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {x y roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (xy : x ≤ y) (low : beta^M*lo + roof < x) (high : y < beta^M*hi)
    {G : Type*} [AddCommGroup G] (g : (Fin n → ℤ) → G) :
    ∑ Q ∈ seg sigma ell M S x y, (g (Q.2 + Pi.single Q.1 1) - g Q.2) =
      ∑ Q ∈ cfg sigma ell S M y, g Q.2 - ∑ Q ∈ cfg sigma ell S M x, g Q.2 := by
  classical
  have hb := zero_lt_one.trans expands
  rw [cfg_sum lengths expands F (by linarith) high, cfg_sum lengths expands F (by linarith) (by linarith),
    ← Finset.sum_sub_distrib]
  have split : seg sigma ell M S x y =
      S.biUnion fun P => (desc sigma M P).filter fun Q => x < rgt ell Q ∧ rgt ell Q ≤ y := by
    ext Q
    unfold seg
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨P,hP,h⟩,c⟩
      exact ⟨P,hP,h,c⟩
    · rintro ⟨P,hP,h,c⟩
      exact ⟨⟨P,hP,h⟩,c⟩
  rw [split, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨a₁,a₂,a₃⟩ := tileAt_spec lengths hb F (t := x) (by linarith) (by linarith) hP
    obtain ⟨b₁,b₂,b₃⟩ := tileAt_spec lengths hb F (t := y) (by linarith) high hP
    exact row_tel lengths g xy a₁ a₂ a₃ b₁ b₂ b₃
  · intro P hP P' hP' ne
    rw [Function.onFun, Finset.disjoint_left]
    intro Q a b
    obtain ⟨a₁,a₂,a₃⟩ := Finset.mem_filter.mp a
    obtain ⟨b₁,_⟩ := Finset.mem_filter.mp b
    refine ne (one_row lengths F hP hP' ((mem_desc _ _ _).mp a₁) ((mem_desc _ _ _).mp b₁) ?_ (by linarith))
    have : rgt ell Q = lft ell Q + ell Q.1 := rfl
    linarith [cap Q.1]

/-- The whole current set at `a` is carried to the one at `a + length v`. -/
def Agree (sigma : Subst n) (ell : Fin n → ℝ) (S : Finset (Tile n)) (M : ℕ) (v : Fin n → ℤ) (a : ℝ) : Prop :=
  cfg sigma ell S M (a + observedLength ell v) = open Classical in (cfg sigma ell S M a).image (shift v)

theorem shift_back (v : Fin n → ℤ) (Q : Tile n) : shift v (shift (-v) Q) = Q := by simp [shift]
theorem shift_forth (v : Fin n → ℤ) (Q : Tile n) : shift (-v) (shift v Q) = Q := by simp [shift]

theorem shift_inj (v : Fin n → ℤ) : Function.Injective (shift v : Tile n → Tile n) := fun a b h => by
  have := congrArg (shift (-v)) h
  rwa [shift_forth, shift_forth] at this

/-- Tiles of the copy shifted by `w` that end in `(a₀,a₁]`. -/
noncomputable def copy (sigma : Subst n) (ell : Fin n → ℝ) (M : ℕ) (S : Finset (Tile n)) (w : Fin n → ℤ) (a₀ a₁ : ℝ) :
    Finset (Tile n) :=
  open Classical in (seg sigma ell M S (a₀ + observedLength ell w) (a₁ + observedLength ell w)).image (shift (-w))

theorem mem_copy {M : ℕ} {w : Fin n → ℤ} {a₀ a₁ : ℝ} {Q : Tile n} :
    Q ∈ copy sigma ell M S w a₀ a₁ ↔ Row sigma M S w Q ∧ a₀ < rgt ell Q ∧ rgt ell Q ≤ a₁ := by
  classical
  unfold copy
  rw [Finset.mem_image]
  have row (R : Tile n) : Row sigma M S 0 (shift w R) ↔ Row sigma M S w R := by
    unfold Row
    have : shift 0 (shift w R) = shift w R := by simp [shift]
    rw [this]
  constructor
  · rintro ⟨R,hR,rfl⟩
    obtain ⟨a,b,c⟩ := mem_seg.mp hR
    have e := rgt_shift (ell := ell) w (shift (-w) R)
    rw [shift_back] at e
    refine ⟨(row _).mp (by rw [shift_back]; exact a),by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine ⟨shift w Q,mem_seg.mpr ⟨(row Q).mpr a,?_,?_⟩,shift_forth w Q⟩
    · rw [rgt_shift]; linarith
    · rw [rgt_shift]; linarith

theorem agree_row (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {v : Fin n → ℤ} {a : ℝ}
    (h : Agree sigma ell S M v a) (l₁ : beta^M*lo ≤ a) (l₂ : a < beta^M*hi)
    (r₁ : beta^M*lo ≤ a + observedLength ell v) (r₂ : a + observedLength ell v < beta^M*hi) {C : Tile n}
    (c₁ : lft ell C ≤ a) (c₂ : a < rgt ell C) : Row sigma M S 0 C ↔ Row sigma M S v C := by
  classical
  have e₁ : Row sigma M S 0 C ↔ C ∈ cfg sigma ell S M a := by
    rw [mem_cfg lengths hb F l₁ l₂]
    unfold Row
    have : shift 0 C = C := by simp [shift]
    rw [this]
    constructor
    · rintro ⟨P,hP,h⟩; exact ⟨P,hP,h,c₁,c₂⟩
    · rintro ⟨P,hP,h,_⟩; exact ⟨P,hP,h⟩
  have e₂ : Row sigma M S v C ↔ shift v C ∈ cfg sigma ell S M (a + observedLength ell v) := by
    rw [mem_cfg lengths hb F r₁ r₂]
    unfold Row
    constructor
    · rintro ⟨P,hP,h⟩
      exact ⟨P,hP,h,by rw [lft_shift]; linarith,by rw [rgt_shift]; linarith⟩
    · rintro ⟨P,hP,h,_⟩; exact ⟨P,hP,h⟩
  rw [e₁, e₂, h, (shift_inj v).mem_finset_image]

theorem copy_comp {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    {w₁ w₂ : Fin n → ℤ}
    (l₁ : beta^M*lo + roof < a₀ + observedLength ell w₁) (h₁ : a₁ + observedLength ell w₁ < beta^M*hi)
    (l₂ : beta^M*lo + roof < a₀ + observedLength ell w₂) (h₂ : a₁ + observedLength ell w₂ < beta^M*hi)
    (agree₀ : ∀ C, lft ell C ≤ a₀ → a₀ < rgt ell C → (Row sigma M S w₁ C ↔ Row sigma M S w₂ C))
    (agree₁ : ∀ C, lft ell C ≤ a₁ → a₁ < rgt ell C → (Row sigma M S w₁ C ↔ Row sigma M S w₂ C)) :
    Comp sigma beta ell lo hi S M w₁ w₂ (copy sigma ell M S w₁ a₀ a₁) (copy sigma ell M S w₂ a₀ a₁) := by
  have len (Q : Tile n) : rgt ell Q = lft ell Q + ell Q.1 := rfl
  refine ⟨fun Q hQ => (mem_copy.mp hQ).1,fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_,fun Q hQ => ?_,?_⟩
  · have := (mem_copy.mp hQ).2.1; linarith [len Q, cap Q.1]
  · have := (mem_copy.mp hQ).2.2; linarith
  · have := (mem_copy.mp hQ).2.1; linarith [len Q, cap Q.1]
  · have := (mem_copy.mp hQ).2.2; linarith
  · intro Q hQ no C hC t c₁ c₂ q₁ q₂
    obtain ⟨rQ,b₁,b₂⟩ := mem_copy.mp hQ
    have start : a₀ < lft ell Q := by
      by_contra! ge
      exact no (mem_copy.mpr ⟨(agree₀ Q ge b₁).mp rQ,b₁,b₂⟩)
    by_cases inside : rgt ell C ≤ a₁
    · exact Or.inl (mem_copy.mpr ⟨hC,by linarith,inside⟩)
    · rw [not_le] at inside
      refine Or.inr ⟨(agree₁ C (by linarith) inside).mpr hC,?_⟩
      rintro rfl
      linarith

/-- The loop chain. -/
noncomputable def loop (sigma : Subst n) (ell : Fin n → ℝ) (M : ℕ) (S : Finset (Tile n)) (v : Fin n → ℤ) (a₀ a₁ : ℝ) :
    Fin n → Lau n := chi (copy sigma ell M S 0 a₀ a₁) - chi (copy sigma ell M S v a₀ a₁)

theorem bd_chi (F : Finset (Tile n)) : bd (chi F) = ∑ Q ∈ F, (mon (Q.2 + Pi.single Q.1 1) - mon Q.2) := by
  unfold chi
  rw [bd_sum]
  exact Finset.sum_congr rfl fun Q _ => bd_tile Q.1 Q.2

theorem sum_copy {G : Type*} [AddCommMonoid G] (M : ℕ) (w : Fin n → ℤ) (a₀ a₁ : ℝ) (f : Tile n → G) :
    ∑ Q ∈ copy sigma ell M S w a₀ a₁, f Q =
      ∑ Q ∈ seg sigma ell M S (a₀ + observedLength ell w) (a₁ + observedLength ell w), f (shift (-w) Q) := by
  classical
  unfold copy
  rw [Finset.sum_image fun a _ b _ h => shift_inj (-w) h]

theorem obs_zero (ell : Fin n → ℝ) : observedLength ell (0 : Fin n → ℤ) = 0 := by simp [observedLength]

/-- Telescoping difference of the two copies vanishes. -/
theorem copy_tel (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (le : a₀ ≤ a₁) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (low : beta^M*lo + roof < a₀) (high : a₁ + observedLength ell v < beta^M*hi)
    (A₀ : Agree sigma ell S M v a₀) (A₁ : Agree sigma ell S M v a₁) {G : Type*} [AddCommGroup G] (g : (Fin n → ℤ) → G) :
    ∑ Q ∈ copy sigma ell M S 0 a₀ a₁, (g (Q.2 + Pi.single Q.1 1) - g Q.2) =
      ∑ Q ∈ copy sigma ell M S v a₀ a₁, (g (Q.2 + Pi.single Q.1 1) - g Q.2) := by
  classical
  rw [sum_copy, sum_copy]
  have z : ∀ Q : Tile n, shift (-0) Q = Q := fun Q => by simp [shift]
  simp only [z, obs_zero, add_zero]
  rw [seg_tel lengths expands F cap roof0 le low (by linarith) g]
  have e : ∑ Q ∈ seg sigma ell M S (a₀ + observedLength ell v) (a₁ + observedLength ell v),
      (g ((shift (-v) Q).2 + Pi.single (shift (-v) Q).1 1) - g (shift (-v) Q).2) =
      ∑ Q ∈ seg sigma ell M S (a₀ + observedLength ell v) (a₁ + observedLength ell v),
        ((fun E => g (E - v)) (Q.2 + Pi.single Q.1 1) - (fun E => g (E - v)) Q.2) := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [shift]
    congr 2
    · abel
  rw [e, seg_tel lengths expands F cap roof0 (by linarith) (by linarith) high (fun E => g (E - v)), A₀, A₁,
    Finset.sum_image fun a _ b _ h => shift_inj v h, Finset.sum_image fun a _ b _ h => shift_inj v h]
  simp [shift]

theorem loop_closed (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (le : a₀ ≤ a₁) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (low : beta^M*lo + roof < a₀) (high : a₁ + observedLength ell v < beta^M*hi)
    (A₀ : Agree sigma ell S M v a₀) (A₁ : Agree sigma ell S M v a₁) : bd (loop sigma ell M S v a₀ a₁) = 0 := by
  unfold loop
  rw [bd_sub, bd_chi, bd_chi, copy_tel lengths expands F cap roof0 le v0 low high A₀ A₁ mon, sub_self]

/-- Pairing of a functional with the moment of a set of tiles. -/
theorem moment_chi (φ : Fin n → ℝ) (F : Finset (Tile n)) :
    ∑ a, φ a * moment ell (chi F) a = ∑ Q ∈ F, φ Q.1 * observedLength ell Q.2 := by
  classical
  unfold moment chi
  simp only [Finset.sum_apply, ev_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_eq_single Q.1]
  · unfold tl; rw [Pi.single_eq_same, ev_mon]
  · intro b _ ne
    unfold tl
    rw [Pi.single_eq_of_ne ne, ev_zero, mul_zero]
  · simp

/-- **The exact loop area identity.** At two agreements whose loop moment `φ` kills, `φ(v)` times
the total length of the shifted segment equals the difference of the weighted window sums
`Σ_{Q ∈ seg} ℓ(Q.1) φ(Q.2)` at `a₁` and at `a₀`. -/
theorem loop_area_eq (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (le : a₀ ≤ a₁) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (gap : a₀ + observedLength ell v ≤ a₁)
    (low : beta^M*lo + roof < a₀) (high : a₁ + observedLength ell v < beta^M*hi)
    (A₀ : Agree sigma ell S M v a₀) (A₁ : Agree sigma ell S M v a₁) (φ : Fin n → ℝ)
    (zero : ∑ a, φ a * moment ell (loop sigma ell M S v a₀ a₁) a = 0) :
    observedLength φ v *
        (∑ Q ∈ seg sigma ell M S (a₀ + observedLength ell v) (a₁ + observedLength ell v), ell Q.1) =
      (∑ Q ∈ seg sigma ell M S a₁ (a₁ + observedLength ell v), ell Q.1 * observedLength φ Q.2) -
        ∑ Q ∈ seg sigma ell M S a₀ (a₀ + observedLength ell v), ell Q.1 * observedLength φ Q.2 := by
  classical
  let ψ : Fin n → ℝ := fun a => ell a * φ a
  let g : (Fin n → ℤ) → ℝ := fun E => observedLength φ E * observedLength ell E - observedLength ψ E
  have dg (Q : Tile n) : g (Q.2 + Pi.single Q.1 1) - g Q.2 =
      φ Q.1 * observedLength ell Q.2 + ell Q.1 * observedLength φ Q.2 := by
    simp only [g]
    rw [length_add, length_add, length_add, length_single, length_single, length_single]
    simp only [ψ]
    ring
  have tel := copy_tel lengths expands F cap roof0 le v0 low high A₀ A₁ g
  simp only [dg, Finset.sum_add_distrib] at tel
  have pair : ∑ a, φ a * moment ell (loop sigma ell M S v a₀ a₁) a =
      (∑ Q ∈ copy sigma ell M S 0 a₀ a₁, φ Q.1 * observedLength ell Q.2) -
        ∑ Q ∈ copy sigma ell M S v a₀ a₁, φ Q.1 * observedLength ell Q.2 := by
    rw [← moment_chi, ← moment_chi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold loop moment
    rw [Pi.sub_apply, ev_sub, mul_sub]
  rw [pair] at zero
  -- so the weighted position sums agree
  let Gs : ℝ → ℝ → ℝ := fun x y => ∑ Q ∈ seg sigma ell M S x y, ell Q.1 * observedLength φ Q.2
  let Ls : ℝ → ℝ → ℝ := fun x y => ∑ Q ∈ seg sigma ell M S x y, ell Q.1
  have first : ∑ Q ∈ copy sigma ell M S 0 a₀ a₁, ell Q.1 * observedLength φ Q.2 = Gs a₀ a₁ := by
    rw [sum_copy]
    have z : ∀ Q : Tile n, shift (-0) Q = Q := fun Q => by simp [shift]
    simp only [z, obs_zero, add_zero, Gs]
  have second : ∑ Q ∈ copy sigma ell M S v a₀ a₁, ell Q.1 * observedLength φ Q.2 =
      Gs (a₀ + observedLength ell v) (a₁ + observedLength ell v) -
        observedLength φ v * Ls (a₀ + observedLength ell v) (a₁ + observedLength ell v) := by
    rw [sum_copy]
    simp only [Gs, Ls]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [shift]
    rw [← sub_eq_add_neg, length_sub]
    ring
  rw [first, second] at tel
  have add (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) (f : Tile n → ℝ) :
      ∑ Q ∈ seg sigma ell M S x z, f Q = ∑ Q ∈ seg sigma ell M S x y, f Q + ∑ Q ∈ seg sigma ell M S y z, f Q := by
    rw [← Finset.sum_union]
    · congr 1
      ext Q
      simp only [Finset.mem_union, mem_seg]
      constructor
      · rintro ⟨r,p,q⟩
        by_cases h : rgt ell Q ≤ y
        · exact Or.inl ⟨r,p,h⟩
        · exact Or.inr ⟨r,not_le.mp h,q⟩
      · rintro (⟨r,p,q⟩ | ⟨r,p,q⟩)
        · exact ⟨r,p,by linarith⟩
        · exact ⟨r,by linarith,q⟩
    · rw [Finset.disjoint_left]
      intro Q p q
      have := (mem_seg.mp p).2.2
      have := (mem_seg.mp q).2.1
      linarith
  have s₁ : Gs a₀ a₁ = Gs a₀ (a₀ + observedLength ell v) + Gs (a₀ + observedLength ell v) a₁ :=
    add _ _ _ (by linarith) gap _
  have s₂ : Gs (a₀ + observedLength ell v) (a₁ + observedLength ell v) =
      Gs (a₀ + observedLength ell v) a₁ + Gs a₁ (a₁ + observedLength ell v) :=
    add _ _ _ gap (by linarith) _
  show observedLength φ v * Ls (a₀ + observedLength ell v) (a₁ + observedLength ell v) =
    Gs a₁ (a₁ + observedLength ell v) - Gs a₀ (a₀ + observedLength ell v)
  linarith

/-- The area estimate. A direction `φ` bounded by `b` on row tiles pairs with the
loop moment as `-φ(v)` times the total length, up to a bounded error. -/
theorem loop_area (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (F : Family sigma beta ell (fun a b => a = b) lo hi S) {M : ℕ} {a₀ a₁ roof : ℝ} (cap : ∀ a, ell a ≤ roof)
    (roof0 : 0 ≤ roof) (le : a₀ ≤ a₁) {v : Fin n → ℤ} (v0 : 0 ≤ observedLength ell v)
    (gap : a₀ + observedLength ell v ≤ a₁)
    (low : beta^M*lo + roof < a₀) (high : a₁ + observedLength ell v < beta^M*hi)
    (A₀ : Agree sigma ell S M v a₀) (A₁ : Agree sigma ell S M v a₁) (φ : Fin n → ℝ) {b : ℝ}
    (bound : ∀ Q, Row sigma M S 0 Q → |observedLength φ Q.2| ≤ b)
    (zero : ∑ a, φ a * moment ell (loop sigma ell M S v a₀ a₁) a = 0) :
    |observedLength φ v| * (S.card * (a₁ - a₀ - roof)) ≤ 2 * (b * (S.card * (observedLength ell v + roof))) := by
  classical
  have hb := zero_lt_one.trans expands
  let Gs : ℝ → ℝ → ℝ := fun x y => ∑ Q ∈ seg sigma ell M S x y, ell Q.1 * observedLength φ Q.2
  let Ls : ℝ → ℝ → ℝ := fun x y => ∑ Q ∈ seg sigma ell M S x y, ell Q.1
  have key : observedLength φ v * Ls (a₀ + observedLength ell v) (a₁ + observedLength ell v) =
      Gs a₁ (a₁ + observedLength ell v) - Gs a₀ (a₀ + observedLength ell v) :=
    loop_area_eq lengths expands F cap roof0 le v0 gap low high A₀ A₁ φ zero
  -- total length of a segment
  have total (x y : ℝ) (xy : x ≤ y) (lx : beta^M*lo + roof < x) (hy : y < beta^M*hi) :
      (S.card : ℝ) * (y - x - roof) ≤ Ls x y ∧ Ls x y ≤ S.card * (y - x + roof) := by
    have t := seg_tel lengths expands F cap roof0 xy lx hy (observedLength ell)
    simp only [length_add, length_single, add_sub_cancel_left] at t
    have cover (t : ℝ) (l : beta^M*lo + roof < t) (h : t < beta^M*hi) :
        (S.card : ℝ) * (t - roof) ≤ ∑ Q ∈ cfg sigma ell S M t, observedLength ell Q.2 ∧
          ∑ Q ∈ cfg sigma ell S M t, observedLength ell Q.2 ≤ S.card * t := by
      have card := cfg_card lengths expands (fun _ => rfl) F (m := M) (t := t) (by linarith) h
      rw [← card, ← nsmul_eq_mul, ← nsmul_eq_mul]
      constructor
      · refine Finset.card_nsmul_le_sum _ _ _ fun Q hQ => ?_
        obtain ⟨_,_,_,_,r⟩ := (mem_cfg lengths hb F (by linarith) h Q).mp hQ
        have : rgt ell Q = observedLength ell Q.2 + ell Q.1 := rfl
        linarith [cap Q.1]
      · refine Finset.sum_le_card_nsmul _ _ _ fun Q hQ => ?_
        obtain ⟨_,_,_,r,_⟩ := (mem_cfg lengths hb F (by linarith) h Q).mp hQ
        exact r
    obtain ⟨p₁,p₂⟩ := cover x lx (by linarith)
    obtain ⟨q₁,q₂⟩ := cover y (by linarith) hy
    simp only [Ls]
    rw [t]
    exact ⟨by linear_combination q₁ + p₂, by linear_combination q₂ + p₁⟩
  have small (x y : ℝ) (xy : x ≤ y) (lx : beta^M*lo + roof < x) (hy : y < beta^M*hi) (b0 : 0 ≤ b) :
      |Gs x y| ≤ b * (S.card * (y - x + roof)) := by
    calc |Gs x y| ≤ ∑ Q ∈ seg sigma ell M S x y, |ell Q.1 * observedLength φ Q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Q ∈ seg sigma ell M S x y, b * ell Q.1 := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [abs_mul, abs_of_pos (lengths.1 _), mul_comm]
          exact mul_le_mul_of_nonneg_right (bound Q (mem_seg.mp hQ).1) (lengths.1 _).le
      _ = b * Ls x y := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (total x y xy lx hy).2 b0
  rcases S.eq_empty_or_nonempty with e | ⟨P,hP⟩
  · subst e; simp
  have b0 : 0 ≤ b := by
    obtain ⟨h,_⟩ := tileAt_spec lengths hb F (t := a₀) (m := M) (by linarith) (by linarith) hP
    exact (abs_nonneg _).trans (bound _ ⟨P,hP,by simpa [shift] using h⟩)
  have g₁ := small a₀ (a₀ + observedLength ell v) (by linarith) low (by linarith) b0
  have g₂ := small a₁ (a₁ + observedLength ell v) (by linarith) (by linarith) high b0
  have g₃ := (total (a₀ + observedLength ell v) (a₁ + observedLength ell v) (by linarith) (by linarith) high).1
  have L0 : 0 ≤ Ls (a₀ + observedLength ell v) (a₁ + observedLength ell v) :=
    Finset.sum_nonneg fun Q _ => (lengths.1 _).le
  have k := congrArg abs key
  rw [abs_mul, abs_of_nonneg L0] at k
  have tri := abs_sub (Gs a₁ (a₁ + observedLength ell v)) (Gs a₀ (a₀ + observedLength ell v))
  have e₁ : a₀ + observedLength ell v - a₀ + roof = observedLength ell v + roof := by ring
  have e₂ : a₁ + observedLength ell v - a₁ + roof = observedLength ell v + roof := by ring
  have e₃ : a₁ + observedLength ell v - (a₀ + observedLength ell v) - roof = a₁ - a₀ - roof := by ring
  rw [e₁] at g₁
  rw [e₂] at g₂
  rw [e₃] at g₃
  have := mul_le_mul_of_nonneg_left g₃ (abs_nonneg (observedLength φ v))
  linarith

end Window

end PisotSpec.RecurrentLoops

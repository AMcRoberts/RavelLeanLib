import Foundations.Substitutions.Dynamics.CentreExclusion

/-! The right side of the lap centre.

All four lines are read in one coordinate, from the fork. `Cuts w O` is the set
of cuts of a line. The original rows forbid a cut shared by the two lines of one
occurrence. A labelled tile shared by two lines makes their cuts agree on its
whole inflated closed interval. Hence contacts of one kind cannot lie in the
patches of the next kind, and every mixed contact has a periodic exact state:
two letters starting at the contact and two tiles strictly over it. -/

namespace PisotSpec.RightCorridor

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary LapCentres
open CentreExclusion

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- `E` is a cut of the word `w` started at `O`. -/
def Cuts (w : List (Fin n)) (O E : Fin n → ℤ) : Prop := ∃ Z, Z <+: w ∧ E = O + ab Z

/-- The tile `l` of `w` started at `O` begins at `E`. -/
def TileAt (w : List (Fin n)) (O : Fin n → ℤ) (l : Fin n) (E : Fin n → ℤ) : Prop :=
  ∃ Y, Y ++ [l] <+: w ∧ E = O + ab Y

/-- Exact transfer. `w` and `w₂` share the tile `l` at `E₀`. After the images, a
cut of one line in the closed interval covered by the image of that tile is a cut
of the other line. -/
theorem transfer (lengths : sigma.LengthVec beta ell) {J : ℕ} {w w₁ L w₂ w₂₁ L₂ : List (Fin n)}
    {O O₂ K E₀ E : Fin n → ℤ} {l : Fin n}
    (e : w.flatMap (sigma.iter J) = L ++ w₁) (e₂ : w₂.flatMap (sigma.iter J) = L₂ ++ w₂₁)
    (hO : (sigma.mat^J) *ᵥ O + ab L = K + O) (hO₂ : (sigma.mat^J) *ᵥ O₂ + ab L₂ = K + O₂)
    (neg₂ : observedLength ell O₂ ≤ 0) (t : TileAt w O l E₀) (t₂ : TileAt w₂ O₂ l E₀)
    (c : Cuts w₁ O E) (E0 : 0 ≤ observedLength ell E)
    (lo : beta^J * observedLength ell E₀ ≤ observedLength ell K + observedLength ell E)
    (hi : observedLength ell K + observedLength ell E ≤ beta^J * (observedLength ell E₀ + ell l)) :
    Cuts w₂₁ O₂ E := by
  have pos := lengths.1
  obtain ⟨Y,hY,rfl⟩ := t
  obtain ⟨Y₂,hY₂,eY⟩ := t₂
  obtain ⟨Z,hZ,rfl⟩ := c
  have l₁ := congrArg (observedLength ell) hO
  have l₂ := congrArg (observedLength ell) hO₂
  have l₃ := congrArg (observedLength ell) eY
  rw [length_add, length_add, length_pow lengths, ← len_ab] at l₁ l₂
  rw [length_add, length_add, ← len_ab, ← len_ab] at l₃
  rw [length_add, ← len_ab] at lo hi E0
  rw [length_add, ← len_ab] at lo hi
  have img {Y w : List (Fin n)} (h : Y ++ [l] <+: w) :
      Y.flatMap (sigma.iter J) ++ sigma.iter J l <+: w.flatMap (sigma.iter J) := by
    obtain ⟨z,hz⟩ := h
    exact ⟨z.flatMap (sigma.iter J),by rw [← hz]; simp⟩
  have ll := len_image lengths J [l]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ll
  rw [len_cons, len_nil, add_zero] at ll
  have i := img hY
  have z : L ++ Z <+: w.flatMap (sigma.iter J) := by
    rw [e]; exact (List.prefix_append_right_inj L).mpr hZ
  obtain ⟨y,hy⟩ : Y.flatMap (sigma.iter J) <+: L ++ Z := by
    refine prefix_of_len pos ((List.prefix_append _ _).trans i) z ?_
    rw [len_image lengths, len_append]
    linarith
  have yl : y <+: sigma.iter J l := by
    have : L ++ Z <+: Y.flatMap (sigma.iter J) ++ sigma.iter J l := by
      refine prefix_of_len pos z i ?_
      rw [len_append, len_append, len_image lengths, ll]
      linarith
    rw [← hy] at this
    exact (List.prefix_append_right_inj _).mp this
  have ly := congrArg (len ell) hy
  rw [len_append, len_append, len_image lengths] at ly
  have i₂ : Y₂.flatMap (sigma.iter J) ++ y <+: L₂ ++ w₂₁ := by
    rw [← e₂]
    exact ((List.prefix_append_right_inj _).mpr yl).trans (img hY₂)
  obtain ⟨Z₂,hZ₂⟩ : L₂ <+: Y₂.flatMap (sigma.iter J) ++ y := by
    refine prefix_of_len pos (List.prefix_append _ _) i₂ ?_
    rw [len_append, len_image lengths]
    have := congrArg (fun r => beta^J * r) l₃
    simp only [mul_add] at this
    linarith
  rw [← hZ₂] at i₂
  refine ⟨Z₂,(List.prefix_append_right_inj L₂).mp i₂,?_⟩
  have a := congrArg ab hy
  have a₂ := congrArg ab hZ₂
  rw [ab_append, ab_append, ab_flatMap_iter] at a a₂
  have M := congrArg (fun E => (sigma.mat^J) *ᵥ E) eY
  simp only [Matrix.mulVec_add] at M
  have s₂ : ab Z₂ = (sigma.mat^J) *ᵥ ab Y₂ + ab y - ab L₂ := by rw [eq_sub_iff_add_eq, add_comm]; exact a₂
  have s₃ : ab Z = (sigma.mat^J) *ᵥ ab Y + ab y - ab L := by rw [eq_sub_iff_add_eq, add_comm]; exact a.symm
  have s₄ : O = (sigma.mat^J) *ᵥ O + ab L - K := by rw [hO]; abel
  have s₅ : O₂ = (sigma.mat^J) *ᵥ O₂ + ab L₂ - K := by rw [hO₂]; abel
  have s₆ : O₂ + ab Z₂ = ((sigma.mat^J) *ᵥ O₂ + (sigma.mat^J) *ᵥ ab Y₂) + ab y - K := by
    rw [s₂]; nth_rewrite 1 [s₅]; abel
  have s₇ : O + ab Z = ((sigma.mat^J) *ᵥ O + (sigma.mat^J) *ᵥ ab Y) + ab y - K := by
    rw [s₃]; nth_rewrite 1 [s₄]; abel
  rw [s₆, s₇, M]

theorem line_tile (lengths : sigma.LengthVec beta ell) {m : ℕ} {X : Tile n} {x : Fin n → ℤ} {w Z : List (Fin n)}
    (S : Strand sigma m X x w) (z : Z <+: w) (inside : observedLength ell x + len ell Z < beta^m * rgt ell X) :
    ∃ c, Z ++ [c] <+: w ∧ Below sigma m X (c, x + ab Z) := by
  obtain ⟨t,rfl⟩ := z
  cases t with
  | nil =>
    have := S.end_pos lengths
    rw [List.append_nil] at this
    linarith
  | cons c t => exact ⟨c,⟨t,by simp⟩,S.move.tile⟩

/-- The original rows have no common cut in the window. -/
theorem row_free (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {m : ℕ} {X Y : Tile n} (hX : X ∈ S) (hY : Y ∈ S)
    (ne : X ≠ Y) {x y E : Fin n → ℤ} {w w' : List (Fin n)} (sx : Strand sigma m X x w) (sy : Strand sigma m Y y w')
    (c : Cuts w 0 E) (c' : Cuts w' (y-x) E) (low : beta^m*lo < observedLength ell x)
    (top : observedLength ell x + observedLength ell E < beta^m*hi) : False := by
  obtain ⟨Z,z,rfl⟩ := c
  obtain ⟨Z',z',e⟩ := c'
  rw [zero_add] at e top
  rw [← len_ab] at top
  have pb := (pow_pos hb m).le
  have meet : x + ab Z = y + ab Z' := by rw [e]; abel
  have l := congrArg (observedLength ell) meet
  rw [length_add, length_add, ← len_ab, ← len_ab] at l
  obtain ⟨a,_,ta⟩ := line_tile lengths sx z (top.trans_le (mul_le_mul_of_nonneg_left (F.inside X hX).2 pb))
  obtain ⟨b,_,tb⟩ := line_tile lengths sy z'
    (by rw [← l]; exact top.trans_le (mul_le_mul_of_nonneg_left (F.inside Y hY).2 pb))
  refine F.free X hX Y hY ne m _ _ ta tb ?_ ?_ meet trivial
  · simp only [lft, length_add, ← len_ab]; linarith [len_nonneg lengths.1 Z]
  · simp only [lft, length_add, ← len_ab]; exact top

/-- The original rows have no common cut position in the window: cuts of the two rows at one
point would start tiles of two different members together (`Family.free_lft`). -/
theorem row_free_pos (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {m : ℕ} {X Y : Tile n} (hX : X ∈ S) (hY : Y ∈ S)
    (ne : X ≠ Y) {x y E : Fin n → ℤ} {w w' : List (Fin n)} (sx : Strand sigma m X x w)
    (sy : Strand sigma m Y y w') {Z Z' : List (Fin n)} (z : Z <+: w) (z' : Z' <+: w')
    (c : observedLength ell E = len ell Z) (c' : observedLength ell E = observedLength ell (y - x + ab Z'))
    (low : beta^m*lo < observedLength ell x)
    (top : observedLength ell x + observedLength ell E < beta^m*hi) : False := by
  have hb := zero_lt_one.trans pisot.2.1
  have pb := (pow_pos hb m).le
  rw [c] at top
  have l : observedLength ell (x + ab Z) = observedLength ell (y + ab Z') := by
    have := c'
    simp only [length_add, length_sub] at this ⊢
    linarith [len_ab ell Z]
  have l' : observedLength ell y + len ell Z' = observedLength ell x + len ell Z := by
    have := l
    simp only [length_add] at this
    linarith [len_ab ell Z, len_ab ell Z']
  obtain ⟨a,_,ta⟩ := line_tile lengths sx z (top.trans_le (mul_le_mul_of_nonneg_left (F.inside X hX).2 pb))
  obtain ⟨b,_,tb⟩ := line_tile lengths sy z'
    (by rw [l']; exact top.trans_le (mul_le_mul_of_nonneg_left (F.inside Y hY).2 pb))
  refine F.free_lft pisot lengths hX hY ne ta tb ?_ ?_ (by simp only [lft]; exact l)
  · simp only [lft, length_add, ← len_ab]; linarith [len_nonneg lengths.1 Z]
  · simp only [lft, length_add, ← len_ab]; exact top

/-- Exact state of a cut of one line under the other line of the same row. The
cut is inherited, the letter at the cut is the first letter of its image, and the
tile strictly over the cut is followed with its exact offset. -/
theorem orbit (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) (k : ℕ) {m : ℕ} {X Y : Tile n} (hX : X ∈ S) (hY : Y ∈ S)
    (ne : X ≠ Y) {α y : Fin n} {a v : Fin n → ℤ} (tα : Below sigma m X (α,a)) (ty : Below sigma m Y (y,v))
    (low : beta^m*lo < observedLength ell v) (top : observedLength ell v < beta^m*hi)
    (c₁ : 0 < observedLength ell (v-a)) (c₂ : observedLength ell (v-a) < ell α) :
    ∃ (A : ℕ → Fin n) (p : ℕ → Fin n → ℤ) (B : ℕ → Fin n), A 0 = α ∧ p 0 = a ∧ B 0 = y ∧ ∀ j,
      Below sigma (m+j*k) X (A j,p j) ∧ Below sigma (m+j*k) Y (B j,(sigma.mat^(j*k)) *ᵥ v) ∧
      0 < observedLength ell ((sigma.mat^(j*k)) *ᵥ v - p j) ∧
      observedLength ell ((sigma.mat^(j*k)) *ᵥ v - p j) < ell (A j) ∧
      (∃ r, sigma.iter k (B j) = B (j+1)::r) ∧
      ∃ u r, sigma.iter k (A j) = u ++ A (j+1)::r ∧
        (sigma.mat^((j+1)*k)) *ᵥ v - p (j+1) = (sigma.mat^k) *ᵥ ((sigma.mat^(j*k)) *ᵥ v - p j) - ab u := by
  have pos := lengths.1
  let Good (j : ℕ) := {s : Fin n × (Fin n → ℤ) × Fin n // Below sigma (m+j*k) X (s.1,s.2.1) ∧
    Below sigma (m+j*k) Y (s.2.2,(sigma.mat^(j*k)) *ᵥ v) ∧
    0 < observedLength ell ((sigma.mat^(j*k)) *ᵥ v - s.2.1) ∧
    observedLength ell ((sigma.mat^(j*k)) *ᵥ v - s.2.1) < ell s.1}
  have lone (c : Fin n) : len ell (sigma.iter k c) = beta^k * ell c := by
    have h := len_image lengths k [c]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    rw [h, len_cons, len_nil, add_zero]
  have pw (j : ℕ) : (sigma.mat^((j+1)*k)) *ᵥ v = (sigma.mat^k) *ᵥ ((sigma.mat^(j*k)) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, add_mul, one_mul, add_comm]
  have next (j : ℕ) (s : Good j) : ∃ s₁ : Good (j+1), (∃ r, sigma.iter k s.1.2.2 = s₁.1.2.2::r) ∧
      ∃ u r, sigma.iter k s.1.1 = u ++ s₁.1.1::r ∧
        (sigma.mat^((j+1)*k)) *ᵥ v - s₁.1.2.1 =
          (sigma.mat^k) *ᵥ ((sigma.mat^(j*k)) *ᵥ v - s.1.2.1) - ab u := by
    obtain ⟨⟨α,a,y⟩,b₁,b₂,g₁,g₂⟩ := s
    simp only at b₁ b₂ g₁ g₂ ⊢
    have pk := pow_pos hb k
    obtain ⟨u,c,hu,x₁,x₂⟩ := crossing pos (sigma.iter k α)
      (beta^k * observedLength ell ((sigma.mat^(j*k)) *ᵥ v - a)) (mul_nonneg pk.le g₁.le)
      (by rw [lone]; exact mul_lt_mul_of_pos_left g₂ pk)
    obtain ⟨r,hr⟩ := hu
    have hr' : sigma.iter k α = u ++ c::r := by rw [← hr]; simp
    obtain ⟨y₁,r₁,hy⟩ : ∃ y₁ r₁, sigma.iter k y = y₁::r₁ := by
      cases h : sigma.iter k y with
      | nil =>
        have := lone y
        rw [h, len_nil] at this
        have := mul_pos pk (pos y)
        linarith
      | cons y₁ r₁ => exact ⟨y₁,r₁,rfl⟩
    have d₁ : Below sigma k (α,a) (c,(sigma.mat^k) *ᵥ a + ab u) := by
      refine ⟨u.length,by simp [hr'],?_⟩
      simp only [cut]
      congr 1
      · simp [hr']
      · simp [hr']
    have d₂ : Below sigma k (y,(sigma.mat^(j*k)) *ᵥ v) (y₁,(sigma.mat^((j+1)*k)) *ᵥ v) := by
      refine ⟨0,by simp [hy],?_⟩
      simp only [cut]
      congr 1
      · simp [hy]
      · rw [pw]; simp [ab_nil]
    have lvl : m+j*k+k = m+(j+1)*k := by ring
    have e₁ := below_trans b₁ d₁
    have e₂ := below_trans b₂ d₂
    rw [lvl] at e₁ e₂
    have off : (sigma.mat^((j+1)*k)) *ᵥ v - ((sigma.mat^k) *ᵥ a + ab u) =
        (sigma.mat^k) *ᵥ ((sigma.mat^(j*k)) *ᵥ v - a) - ab u := by
      rw [pw, Matrix.mulVec_sub]; abel
    have loff : observedLength ell ((sigma.mat^((j+1)*k)) *ᵥ v - ((sigma.mat^k) *ᵥ a + ab u)) =
        beta^k * observedLength ell ((sigma.mat^(j*k)) *ᵥ v - a) - len ell u := by
      rw [off, length_sub, length_pow lengths, ← len_ab]
    have sgn : 0 < beta^k * observedLength ell ((sigma.mat^(j*k)) *ᵥ v - a) - len ell u := by
      rcases lt_or_eq_of_le (sub_nonneg.mpr x₁) with h | h
      · exact h
      · exfalso
        have pj := pow_pos hb ((j+1)*k)
        refine F.free_lft pisot lengths hY hX ne.symm e₂ e₁ ?_ ?_ ?_
        · simp only [lft, length_pow lengths, pow_add]
          have := mul_lt_mul_of_pos_left low pj
          nlinarith
        · simp only [lft, length_pow lengths, pow_add]
          have := mul_lt_mul_of_pos_left top pj
          nlinarith
        · simp only [lft]
          have l := loff
          rw [← h, length_sub] at l
          linarith
    exact ⟨⟨(c,(sigma.mat^k) *ᵥ a + ab u,y₁),e₁,e₂,by rw [loff]; exact sgn,by rw [loff]; linarith⟩,
      ⟨r₁,hy⟩,u,r,hr',off⟩
  choose nx hy ha using next
  let f : (j : ℕ) → Good j := fun j => Nat.rec
    ⟨(α,a,y),by simpa using tα,by simpa using ty,by simpa using c₁,by simpa using c₂⟩ (fun j s => nx j s) j
  exact ⟨fun j => (f j).1.1,fun j => (f j).1.2.1,fun j => (f j).1.2.2,rfl,rfl,rfl,fun j =>
    ⟨(f j).2.1,(f j).2.2.1,(f j).2.2.2.1,(f j).2.2.2.2,hy j (f j),ha j (f j)⟩⟩

/-- Offset and covering letter along several steps of an orbit. -/
theorem orbit_compose {k : ℕ} {A : ℕ → Fin n} {q : ℕ → Fin n → ℤ}
    (h : ∀ j, ∃ u r, sigma.iter k (A j) = u ++ A (j+1)::r ∧ q (j+1) = (sigma.mat^k) *ᵥ q j - ab u) (i j : ℕ) :
    ∃ u r, sigma.iter (j*k) (A i) = u ++ A (i+j)::r ∧ q (i+j) = (sigma.mat^(j*k)) *ᵥ q i - ab u := by
  induction j with
  | zero => exact ⟨[],[],by simp [Subst.iter],by simp [ab_nil]⟩
  | succ j ih =>
    obtain ⟨u,r,a,b⟩ := ih
    obtain ⟨u₁,r₁,c,d⟩ := h (i+j)
    refine ⟨u.flatMap (sigma.iter k) ++ u₁,r₁ ++ r.flatMap (sigma.iter k),?_,?_⟩
    · rw [add_mul, one_mul, sigma.iter_add, a, List.flatMap_append, List.flatMap_cons, c]
      simp [add_assoc]
    · rw [← add_assoc, d, b, ab_append, ab_flatMap_iter, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_add,
        add_mul, one_mul, add_comm k]
      abel

theorem head_compose {k : ℕ} {B : ℕ → Fin n} (h : ∀ j, ∃ r, sigma.iter k (B j) = B (j+1)::r) (i j : ℕ) :
    ∃ r, sigma.iter (j*k) (B i) = B (i+j)::r := by
  induction j with
  | zero => exact ⟨[],by simp [Subst.iter]⟩
  | succ j ih =>
    obtain ⟨r,a⟩ := ih
    obtain ⟨r₁,c⟩ := h (i+j)
    exact ⟨r₁ ++ r.flatMap (sigma.iter k),by
      rw [add_mul, one_mul, sigma.iter_add, a, List.flatMap_cons, c]; simp [add_assoc]⟩

theorem cover_tile (lengths : sigma.LengthVec beta ell) {m : ℕ} {X : Tile n} {x p : Fin n → ℤ} {w : List (Fin n)}
    (S : Strand sigma m X x w) (h₁ : observedLength ell x ≤ observedLength ell p)
    (h₂ : observedLength ell p < beta^m * rgt ell X) :
    ∃ α a, Below sigma m X (α,a) ∧ 0 ≤ observedLength ell (p-a) ∧ observedLength ell (p-a) < ell α ∧
      Cuts w 0 (a - x) := by
  have e := S.end_pos lengths
  obtain ⟨h,c,⟨t,rfl⟩,a,b⟩ := crossing lengths.1 w (observedLength ell p - observedLength ell x)
    (by linarith) (by linarith)
  rw [List.append_assoc] at S
  refine ⟨c,x + ab h,S.move.tile,?_,?_,⟨h,⟨[c] ++ t,by simp⟩,?_⟩⟩
  · rw [length_sub, length_add, ← len_ab]; linarith
  · rw [length_sub, length_add, ← len_ab]; linarith
  · abel

set_option maxHeartbeats 2000000 in
/-- Two cuts read together, one in each row, each under a strict cover. The joint
state of the two letters and the two covers with their offsets is eventually
periodic, so both covers and both letters reproduce themselves. -/
theorem joint_state (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun _ _ => True) lo hi S) {k : ℕ} (k0 : 0 < k) {m : ℕ}
    {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (R : ℝ)
    (fin : ∀ r s : ℝ, {D : Fin n → ℤ | |observedLength ell D| ≤ r ∧ ‖H D‖ ≤ s}.Finite)
    (size : ∀ Z ∈ S, ∀ l Q, Below sigma (m+l) Z Q → ‖H Q.2‖ ≤ R)
    {X Y X' Y' : Tile n} (hX : X ∈ S) (hY : Y ∈ S) (hX' : X' ∈ S) (hY' : Y' ∈ S) (ne : X ≠ Y) (ne' : X' ≠ Y')
    {α β x y : Fin n} {a b v v' : Fin n → ℤ}
    (tα : Below sigma m X (α,a)) (ty : Below sigma m Y (y,v))
    (tx : Below sigma m X' (x,v')) (tβ : Below sigma m Y' (β,b))
    (low : beta^m*lo < observedLength ell v) (top : observedLength ell v < beta^m*hi)
    (low' : beta^m*lo < observedLength ell v') (top' : observedLength ell v' < beta^m*hi)
    (c₁ : 0 < observedLength ell (v-a)) (c₂ : observedLength ell (v-a) < ell α)
    (d₁ : 0 < observedLength ell (v'-b)) (d₂ : observedLength ell (v'-b) < ell β) :
    ∃ (i J : ℕ) (α y x β : Fin n) (G G' : Fin n → ℤ) (u r u' r' s s' : List (Fin n)), 0 < J ∧
      Below sigma (m+i*k) X (α,(sigma.mat^(i*k)) *ᵥ v - G) ∧ Below sigma (m+i*k) Y (y,(sigma.mat^(i*k)) *ᵥ v) ∧
      Below sigma (m+i*k) X' (x,(sigma.mat^(i*k)) *ᵥ v') ∧
      Below sigma (m+i*k) Y' (β,(sigma.mat^(i*k)) *ᵥ v' - G') ∧
      0 < observedLength ell G ∧ observedLength ell G < ell α ∧
      0 < observedLength ell G' ∧ observedLength ell G' < ell β ∧
      sigma.iter J y = y::s ∧ sigma.iter J x = x::s' ∧
      sigma.iter J α = u ++ α::r ∧ sigma.iter J β = u' ++ β::r' ∧ u ≠ [] ∧ r ≠ [] ∧ u' ≠ [] ∧ r' ≠ [] ∧
      (sigma.mat^J) *ᵥ G - G = ab u ∧ (sigma.mat^J) *ᵥ G' - G' = ab u' := by
  classical
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  obtain ⟨A,p,B,_,_,_,hA⟩ := orbit lengths hb pisot F k hX hY ne tα ty low top c₁ c₂
  obtain ⟨A',p',B',_,_,_,hA'⟩ := orbit lengths hb pisot F k hY' hX' ne'.symm tβ tx low' top' d₁ d₂
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  let Sf : Set (Fin n → ℤ) := {D | |observedLength ell D| ≤ roof ∧ ‖H D‖ ≤ 2*R}
  have : Finite Sf := (fin roof (2*R)).to_subtype
  have inS (j : ℕ) : (sigma.mat^(j*k)) *ᵥ v - p j ∈ Sf := by
    obtain ⟨b₁,b₂,g₁,g₂,_⟩ := hA j
    refine ⟨by rw [abs_of_pos g₁]; exact g₂.le.trans (cap _),?_⟩
    have n₁ := size X hX _ _ b₁
    have n₂ := size Y hY _ _ b₂
    simp only at n₁ n₂
    rw [map_sub]
    linarith [norm_sub_le (H ((sigma.mat^(j*k)) *ᵥ v)) (H (p j))]
  have inS' (j : ℕ) : (sigma.mat^(j*k)) *ᵥ v' - p' j ∈ Sf := by
    obtain ⟨b₁,b₂,g₁,g₂,_⟩ := hA' j
    refine ⟨by rw [abs_of_pos g₁]; exact g₂.le.trans (cap _),?_⟩
    have n₁ := size Y' hY' _ _ b₁
    have n₂ := size X' hX' _ _ b₂
    simp only at n₁ n₂
    rw [map_sub]
    linarith [norm_sub_le (H ((sigma.mat^(j*k)) *ᵥ v')) (H (p' j))]
  let key : ℕ → (Fin n × Fin n × Fin n × Fin n) × Sf × Sf := fun j =>
    ((A j,B j,A' j,B' j),⟨_,inS j⟩,⟨_,inS' j⟩)
  obtain ⟨i,l,il,eq⟩ : ∃ i l, i < l ∧ key i = key l := by
    obtain ⟨p,q,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite key
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨p,q,h,e⟩
    · exact ⟨q,p,h,e.symm⟩
  obtain ⟨t,rfl⟩ : ∃ t, l = i+t := ⟨l-i,by omega⟩
  simp only [key, Prod.mk.injEq, Subtype.mk.injEq] at eq
  obtain ⟨⟨e₁,e₂,e₃,e₄⟩,e₅,e₆⟩ := eq
  obtain ⟨u,r,hu,qu⟩ := orbit_compose (q := fun j => (sigma.mat^(j*k)) *ᵥ v - p j) (fun j => (hA j).2.2.2.2.2) i t
  obtain ⟨u',r',hu',qu'⟩ := orbit_compose (q := fun j => (sigma.mat^(j*k)) *ᵥ v' - p' j) (fun j => (hA' j).2.2.2.2.2) i t
  obtain ⟨s,hs⟩ := head_compose (fun j => (hA j).2.2.2.2.1) i t
  obtain ⟨s',hs'⟩ := head_compose (fun j => (hA' j).2.2.2.2.1) i t
  rw [← e₁] at hu
  rw [← e₃] at hu'
  rw [← e₂] at hs
  rw [← e₄] at hs'
  rw [← e₅] at qu
  rw [← e₆] at qu'
  obtain ⟨b₁,b₂,g₁,g₂,_⟩ := hA i
  obtain ⟨b₁',b₂',g₁',g₂',_⟩ := hA' i
  obtain ⟨G,hG⟩ : ∃ G, G = (sigma.mat^(i*k)) *ᵥ v - p i := ⟨_,rfl⟩
  obtain ⟨G',hG'⟩ : ∃ G, G = (sigma.mat^(i*k)) *ᵥ v' - p' i := ⟨_,rfl⟩
  rw [← hG] at qu g₁ g₂
  rw [← hG'] at qu' g₁' g₂'
  have back : p i = (sigma.mat^(i*k)) *ᵥ v - G := by rw [hG]; abel
  have back' : p' i = (sigma.mat^(i*k)) *ᵥ v' - G' := by rw [hG']; abel
  rw [back] at b₁
  rw [back'] at b₁'
  have t0 : t*k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have big : 1 < beta^(t*k) := one_lt_pow₀ expands t0
  have sides (α : Fin n) (u r : List (Fin n)) (G : Fin n → ℤ) (hu : sigma.iter (t*k) α = u ++ α::r)
      (qu : G = (sigma.mat^(t*k)) *ᵥ G - ab u) (g₁ : 0 < observedLength ell G) (g₂ : observedLength ell G < ell α) :
      u ≠ [] ∧ r ≠ [] ∧ (sigma.mat^(t*k)) *ᵥ G - G = ab u := by
    have l₁ := congrArg (observedLength ell) qu
    rw [length_sub, length_pow lengths, ← len_ab] at l₁
    have l₂ := congrArg (len ell) hu
    have l₃ := len_image lengths (t*k) [α]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at l₃
    rw [l₃, len_append, len_cons, len_cons, len_nil, add_zero] at l₂
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      rw [len_nil] at l₁
      nlinarith
    · rintro rfl
      rw [len_nil] at l₂
      nlinarith
    · nth_rewrite 2 [qu]; abel
  obtain ⟨n₁,n₂,n₃⟩ := sides _ _ _ _ hu qu g₁ g₂
  obtain ⟨n₁',n₂',n₃'⟩ := sides _ _ _ _ hu' qu' g₁' g₂'
  exact ⟨i,t*k,A i,B i,B' i,A' i,G,G',u,r,u',r',s,s',Nat.pos_of_ne_zero t0,b₁,b₂,b₂',b₁',g₁,g₂,g₁',g₂',
    hs,hs',hu,hu',n₁,n₂,n₁',n₂',n₃,n₃'⟩

/-- The closed interval that the image of the tile `l` at `E₀` fills at lap `j`. -/
def InPatch (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ) (U : List (Fin n)) (j : ℕ)
    (E₀ : Fin n → ℤ) (l : Fin n) (E : Fin n → ℤ) : Prop :=
  beta^(j*k) * observedLength ell E₀ ≤ observedLength ell (ab (laps sigma k U j)) + observedLength ell E ∧
    observedLength ell (ab (laps sigma k U j)) + observedLength ell E ≤
      beta^(j*k) * (observedLength ell E₀ + ell l)

/-- The part of the right side covered by the retained room, in the fork coordinate. -/
def Win (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (k : ℕ) (U : List (Fin n)) (B : ℝ) (j : ℕ)
    (E : Fin n → ℤ) : Prop :=
  0 ≤ observedLength ell E ∧
    observedLength ell (ab (laps sigma k U j)) + observedLength ell E < beta^(j*k) * B

set_option maxHeartbeats 4000000 in
/-- The right side on the original return pair, at both occurrences. `τ,υ` are the
two lines of the first occurrence and `τ',υ'` those of the second. -/
theorem right_corridor (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irrational beta) (split : ImageSplit sigma)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) (B₀ : ℝ) :
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (sigma.iter d root).length) (P Q : Tile n) (B : ℝ),
      (sigma.iter d root).get r = (sigma.iter d root).get s ∧
      P = ((sigma.iter d root).get i, cut (sigma.iter d root) i) ∧
      Q = ((sigma.iter d root).get j, cut (sigma.iter d root) j +
        (cut (sigma.iter d root) s - cut (sigma.iter d root) r)) ∧ B₀ ≤ B ∧
      ∀ D₀, ∃ (m k : ℕ) (X Y X' Y' : Tile n) (g : ℕ → Rec n) (U U' : List (Fin n)) (D : Fin n → ℤ),
        D₀ ≤ m ∧ 0 < k ∧ (X = P ∧ Y = Q ∨ X = Q ∧ Y = P) ∧ (X' = P ∧ Y' = Q ∨ X' = Q ∧ Y' = P) ∧
        (sigma.mat^k) *ᵥ D - D = ab U - ab U' ∧ len ell U < (beta^k-1) * B ∧
        (∀ j, Adv sigma ell (m+j*k) X Y X' Y' (g j) ∧ LinkW sigma k (g j) (g (j+1)) U U' ∧
          (g j).y - (g j).x = D) ∧
        -- the two original pairs have no common cut
        (∀ j E, Win sigma beta ell k U B j E →
          ¬ (Cuts (g j).τ 0 E ∧ Cuts (g j).υ D E) ∧ ¬ (Cuts (g j).τ' 0 E ∧ Cuts (g j).υ' D E)) ∧
        -- no mixed contact in an inflated common tile of the two advancing lines
        (∀ j E E₀ l, Win sigma beta ell k U B j E → InPatch sigma beta ell k U j E₀ l E →
          TileAt (g 0).τ 0 l E₀ → TileAt (g 0).τ' 0 l E₀ →
          ¬ (Cuts (g j).τ' 0 E ∧ Cuts (g j).υ D E) ∧ ¬ (Cuts (g j).τ 0 E ∧ Cuts (g j).υ' D E)) ∧
        -- nor in an inflated common tile of the two retained lines
        (∀ j E E₀ l, Win sigma beta ell k U B j E → InPatch sigma beta ell k U j E₀ l E →
          TileAt (g 0).υ D l E₀ → TileAt (g 0).υ' D l E₀ →
          ¬ (Cuts (g j).τ' 0 E ∧ Cuts (g j).υ D E) ∧ ¬ (Cuts (g j).τ 0 E ∧ Cuts (g j).υ' D E)) ∧
        -- in an inflated common labelled tile of a mixed pair, neither the advancing
        -- lines nor the retained lines have a common cut
        (∀ j E E₀ l, Win sigma beta ell k U B j E → InPatch sigma beta ell k U j E₀ l E →
          (TileAt (g 0).τ' 0 l E₀ ∧ TileAt (g 0).υ D l E₀ ∨ TileAt (g 0).τ 0 l E₀ ∧ TileAt (g 0).υ' D l E₀) →
          ¬ (Cuts (g j).τ 0 E ∧ Cuts (g j).τ' 0 E) ∧ ¬ (Cuts (g j).υ D E ∧ Cuts (g j).υ' D E)) ∧
        -- every mixed contact has an exact self-reproducing state in the original rows
        ((∀ E, Win sigma beta ell k U B 0 E → Cuts (g 0).τ' 0 E → Cuts (g 0).υ D E →
          ∃ (i J : ℕ) (α y x β : Fin n) (V V' G G' : Fin n → ℤ) (u r u' r' s s' : List (Fin n)), 0 < J ∧
            V = (sigma.mat^(i*k)) *ᵥ ((g 0).x+E) ∧ V' = (sigma.mat^(i*k)) *ᵥ ((g 0).x+(g 0).v+E) ∧
            Below sigma (m+i*k) X (α,V-G) ∧ Below sigma (m+i*k) Y (y,V) ∧
            Below sigma (m+i*k) X' (x,V') ∧ Below sigma (m+i*k) Y' (β,V'-G') ∧
            0 < observedLength ell G ∧ observedLength ell G < ell α ∧
            0 < observedLength ell G' ∧ observedLength ell G' < ell β ∧
            sigma.iter J y = y::s ∧ sigma.iter J x = x::s' ∧
            sigma.iter J α = u ++ α::r ∧ sigma.iter J β = u' ++ β::r' ∧ u ≠ [] ∧ r ≠ [] ∧ u' ≠ [] ∧ r' ≠ [] ∧
            (sigma.mat^J) *ᵥ G - G = ab u ∧ (sigma.mat^J) *ᵥ G' - G' = ab u') ∧
        ∀ E, Win sigma beta ell k U B 0 E → Cuts (g 0).τ 0 E → Cuts (g 0).υ' D E →
          ∃ (i J : ℕ) (α y x β : Fin n) (V V' G G' : Fin n → ℤ) (u r u' r' s s' : List (Fin n)), 0 < J ∧
            V = (sigma.mat^(i*k)) *ᵥ ((g 0).x+E) ∧ V' = (sigma.mat^(i*k)) *ᵥ ((g 0).x+(g 0).v+E) ∧
            Below sigma (m+i*k) Y (α,V-G) ∧ Below sigma (m+i*k) X (y,V) ∧
            Below sigma (m+i*k) Y' (x,V') ∧ Below sigma (m+i*k) X' (β,V'-G') ∧
            0 < observedLength ell G ∧ observedLength ell G < ell α ∧
            0 < observedLength ell G' ∧ observedLength ell G' < ell β ∧
            sigma.iter J y = y::s ∧ sigma.iter J x = x::s' ∧
            sigma.iter J α = u ++ α::r ∧ sigma.iter J β = u' ++ β::r' ∧ u ≠ [] ∧ r ≠ [] ∧ u' ≠ [] ∧ r' ≠ [] ∧
            (sigma.mat^J) *ᵥ G - G = ab u ∧ (sigma.mat^J) *ᵥ G' - G' = ab u') := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,_⟩ := contracted_data sigma o.1 pisot lengths
  obtain ⟨d,root,i,j,r,s,P,Q,B,lo,hi,same,hP,hQ,hB,PQ,F,main⟩ :=
    replay hn pisot irr split lengths trap noSeam o ho real B₀
  refine ⟨d,root,i,j,r,s,P,Q,B,same,hP,hQ,hB,fun D₀ => ?_⟩
  obtain ⟨M₁,small₁⟩ := decay P.2
  obtain ⟨M₂,small₂⟩ := decay Q.2
  obtain ⟨m,k,X,Y,X',Y',g,U,U',hm,k0,hXY,hXY',UU,sU,eqn,run⟩ := main (max D₀ (max M₁ M₂))
  obtain ⟨D,hD⟩ : ∃ D, D = (g 0).y-(g 0).x := ⟨_,rfl⟩
  rw [← hD] at eqn
  have disp (N : ℕ) : (g N).y - (g N).x = D := by rw [hD]; exact (run N).2.2.2.1.2.2.2.2.symm
  have neg : observedLength ell D ≤ 0 := by rw [hD, length_sub]; linarith [(run 0).1.lt]
  have lapD (j : ℕ) : D = (sigma.mat^(j*k)) *ᵥ D + (ab (laps sigma k U' j) - ab (laps sigma k U j)) := by
    have := (run j).2.2.2.2.2.2.1
    rw [← hD] at this
    exact this
  have room := (run 0).2.2.1
  rw [zero_mul, add_zero] at room
  have inS (Z : Tile n) (h : Z = P ∨ Z = Q) : Z ∈ ({P,Q} : Finset (Tile n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact h
  have arms (X Y : Tile n) (h : X = P ∧ Y = Q ∨ X = Q ∧ Y = P) :
      X ∈ ({P,Q} : Finset (Tile n)) ∧ Y ∈ ({P,Q} : Finset (Tile n)) ∧ X ≠ Y := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨inS _ (Or.inl rfl),inS _ (Or.inr rfl),PQ⟩
    · exact ⟨inS _ (Or.inr rfl),inS _ (Or.inl rfl),PQ.symm⟩
  obtain ⟨hX,hY,ne⟩ := arms X Y hXY
  obtain ⟨hX',hY',ne'⟩ := arms X' Y' hXY'
  have place (N : ℕ) : observedLength ell (g N).x = beta^(N*k) * observedLength ell (g 0).x +
      observedLength ell (ab (laps sigma k U N)) ∧
      observedLength ell (g N).v = beta^(N*k) * observedLength ell (g 0).v := by
    obtain ⟨lv,lx,_⟩ := (run N).2.2.2.2.2.1
    rw [lv, lx, length_add, length_pow lengths, length_pow lengths]
    exact ⟨rfl,rfl⟩
  have orig (N : ℕ) (E : Fin n → ℤ) (W : Win sigma beta ell k U B N E) :
      ¬ (Cuts (g N).τ 0 E ∧ Cuts (g N).υ D E) ∧ ¬ (Cuts (g N).τ' 0 E ∧ Cuts (g N).υ' D E) := by
    obtain ⟨s₁,s₂,s₃,s₄,_⟩ := (run N).1
    obtain ⟨p₁,p₂⟩ := place N
    have pN := pow_pos hb (N*k)
    have t₁ := mul_le_mul_of_nonneg_left room.2.2.1 pN.le
    have t₂ := mul_le_mul_of_nonneg_left room.2.2.2 pN.le
    have e : beta^(m+N*k) = beta^(N*k) * beta^m := by rw [pow_add, mul_comm]
    have R := (run N).2.2.1
    constructor
    · rintro ⟨a,b⟩
      refine row_free lengths hb F hX hY ne s₁ s₂ a (by rw [disp]; exact b) R.1 ?_
      rw [e, mul_assoc, p₁]
      linarith [W.2]
    · rintro ⟨a,b⟩
      refine row_free lengths hb F hX' hY' ne' s₃ s₄ a ?_ (by rw [length_add]; exact R.2.1) ?_
      · rw [add_sub_add_right_eq_sub, disp]; exact b
      · rw [length_add, e, mul_assoc, p₁, p₂]
        linarith [W.2]
  have origP (N : ℕ) (E : Fin n → ℤ) (W : Win sigma beta ell k U B N E) :
      (∀ Z Z', Z <+: (g N).τ → Z' <+: (g N).υ → observedLength ell E = len ell Z →
        observedLength ell E = observedLength ell (D + ab Z') → False) ∧
      (∀ Z Z', Z <+: (g N).τ' → Z' <+: (g N).υ' → observedLength ell E = len ell Z →
        observedLength ell E = observedLength ell (D + ab Z') → False) := by
    obtain ⟨s₁,s₂,s₃,s₄,_⟩ := (run N).1
    obtain ⟨p₁,p₂⟩ := place N
    have pN := pow_pos hb (N*k)
    have t₁ := mul_le_mul_of_nonneg_left room.2.2.1 pN.le
    have t₂ := mul_le_mul_of_nonneg_left room.2.2.2 pN.le
    have e : beta^(m+N*k) = beta^(N*k) * beta^m := by rw [pow_add, mul_comm]
    have R := (run N).2.2.1
    constructor
    · intro Z Z' z z' c c'
      refine row_free_pos pisot lengths F hX hY ne s₁ s₂ z z' c (by rw [disp]; exact c') R.1 ?_
      rw [e, mul_assoc, p₁]
      linarith [W.2]
    · intro Z Z' z z' c c'
      refine row_free_pos pisot lengths F hX' hY' ne' s₃ s₄ z z' c ?_ (by rw [length_add]; exact R.2.1) ?_
      · rw [add_sub_add_right_eq_sub, disp]; exact c'
      · rw [length_add, e, mul_assoc, p₁, p₂]
        linarith [W.2]
  -- the four lines in one coordinate
  have words (N : ℕ) := (run N).2.2.2.2.2.1
  have oA (N : ℕ) : (sigma.mat^(N*k)) *ᵥ (0 : Fin n → ℤ) + ab (laps sigma k U N) = ab (laps sigma k U N) + 0 := by
    rw [Matrix.mulVec_zero]; abel
  have oB (N : ℕ) : (sigma.mat^(N*k)) *ᵥ D + ab (laps sigma k U' N) = ab (laps sigma k U N) + D := by
    nth_rewrite 2 [lapD N]; abel
  have z0 : observedLength ell (0 : Fin n → ℤ) ≤ 0 := by
    rw [show (0 : Fin n → ℤ) = ab [] from ab_nil.symm, ← len_ab, len_nil]
  -- the tile of one line starting at a cut, and the cover by another
  have bk := (pow_pos hb m).le
  have cutTile (Z : Tile n) (hZ : Z ∈ ({P,Q} : Finset (Tile n))) (z₀ z E : Fin n → ℤ) (w : List (Fin n))
      (st : Strand sigma m Z z w) (c : Cuts w (z-z₀) E) (top : observedLength ell (z₀+E) < beta^m*hi) :
      ∃ l, Below sigma m Z (l,z₀+E) := by
    obtain ⟨Y₀,p,rfl⟩ := c
    have e : z₀ + (z-z₀ + ab Y₀) = z + ab Y₀ := by abel
    rw [e] at top ⊢
    rw [length_add, ← len_ab] at top
    obtain ⟨l,_,t⟩ := line_tile lengths st p (top.trans_le (mul_le_mul_of_nonneg_left (F.inside Z hZ).2 bk))
    exact ⟨l,t⟩
  have coverTile (Z : Tile n) (hZ : Z ∈ ({P,Q} : Finset (Tile n))) (z₀ z E : Fin n → ℤ) (w : List (Fin n))
      (st : Strand sigma m Z z w)
      (c : ∀ Y₀, Y₀ <+: w → observedLength ell E ≠ observedLength ell (z - z₀ + ab Y₀))
      (E0 : 0 ≤ observedLength ell E)
      (zn : observedLength ell (z-z₀) ≤ 0) (top : observedLength ell (z₀+E) < beta^m*hi) :
      ∃ α a, Below sigma m Z (α,a) ∧ 0 < observedLength ell (z₀+E-a) ∧ observedLength ell (z₀+E-a) < ell α := by
    obtain ⟨α,a,t,g₁,g₂,g₃⟩ := cover_tile lengths st (p := z₀+E)
      (by rw [length_add]; rw [length_sub] at zn; linarith)
      (top.trans_le (mul_le_mul_of_nonneg_left (F.inside Z hZ).2 bk))
    refine ⟨α,a,t,lt_of_le_of_ne g₁ fun q => ?_,g₂⟩
    obtain ⟨Y₀,p,e⟩ := g₃
    refine c Y₀ p ?_
    have ha : a = z + ab Y₀ := by rw [zero_add] at e; rw [← e]; abel
    rw [ha] at q
    have := q.symm
    simp only [length_sub, length_add] at this ⊢
    linarith
  have size (Z : Tile n) (hZ : Z ∈ ({P,Q} : Finset (Tile n))) (l : ℕ) (q : Tile n)
      (b : Below sigma (m+l) Z q) : ‖H q.2‖ ≤ 1+Bc := by
    obtain ⟨t,ht,rfl⟩ := b
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (cutB _ _ _))
    rw [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact small₁ _ (by omega)
    · exact small₂ _ (by omega)
  obtain ⟨s₁,s₂,s₃,s₄,_⟩ := (run 0).1
  rw [zero_mul, add_zero] at s₁ s₂ s₃ s₄
  have win0 (E : Fin n → ℤ) (W : Win sigma beta ell k U B 0 E) : 0 ≤ observedLength ell E ∧ observedLength ell E < B := by
    obtain ⟨a,b⟩ := W
    simp only [laps, zero_mul, pow_zero, one_mul] at b
    rw [← len_ab, len_nil, zero_add] at b
    exact ⟨a,b⟩
  have Dy : (g 0).y - (g 0).x = D := hD.symm
  have Dy' : (g 0).y + (g 0).v - ((g 0).x + (g 0).v) = D := by rw [add_sub_add_right_eq_sub]; exact Dy
  have zz (x : Fin n → ℤ) : x - x = 0 := sub_self x
  refine ⟨m,k,X,Y,X',Y',g,U,U',D,by omega,k0,hXY,hXY',eqn,UU.trans sU,
    fun N => ⟨(run N).1,(run N).2.2.2.2.1,disp N⟩,orig,?_,?_,?_,?_,?_⟩
  · intro N E E₀ l W I t t'
    obtain ⟨_,_,_,y₁,y₂,y₃,y₄⟩ := words N
    constructor
    · rintro ⟨a,b⟩
      exact (orig N E W).1 ⟨transfer lengths y₂ y₁ (oA N) (oA N) z0 t' t a W.1 I.1 I.2,b⟩
    · rintro ⟨a,b⟩
      exact (orig N E W).2 ⟨transfer lengths y₁ y₂ (oA N) (oA N) z0 t t' a W.1 I.1 I.2,b⟩
  · intro N E E₀ l W I t t'
    obtain ⟨_,_,_,y₁,y₂,y₃,y₄⟩ := words N
    constructor
    · rintro ⟨a,b⟩
      exact (orig N E W).2 ⟨a,transfer lengths y₃ y₄ (oB N) (oB N) neg t t' b W.1 I.1 I.2⟩
    · rintro ⟨a,b⟩
      exact (orig N E W).1 ⟨a,transfer lengths y₄ y₃ (oB N) (oB N) neg t' t b W.1 I.1 I.2⟩
  · intro N E E₀ l W I t
    obtain ⟨_,_,_,y₁,y₂,y₃,y₄⟩ := words N
    rcases t with ⟨t,t'⟩ | ⟨t,t'⟩
    · constructor
      · rintro ⟨a,b⟩
        exact (orig N E W).1 ⟨a,transfer lengths y₂ y₃ (oA N) (oB N) neg t t' b W.1 I.1 I.2⟩
      · rintro ⟨a,b⟩
        exact (orig N E W).2 ⟨transfer lengths y₃ y₂ (oB N) (oA N) z0 t' t a W.1 I.1 I.2,b⟩
    · constructor
      · rintro ⟨a,b⟩
        exact (orig N E W).2 ⟨b,transfer lengths y₁ y₄ (oA N) (oB N) neg t t' a W.1 I.1 I.2⟩
      · rintro ⟨a,b⟩
        exact (orig N E W).1 ⟨transfer lengths y₄ y₁ (oB N) (oA N) z0 t' t b W.1 I.1 I.2,a⟩
  · intro E W a b
    obtain ⟨E0,EB⟩ := win0 E W
    have top : observedLength ell ((g 0).x+E) < beta^m*hi := by rw [length_add]; linarith [room.2.2.1]
    have top' : observedLength ell ((g 0).x+(g 0).v+E) < beta^m*hi := by
      rw [length_add, length_add]; linarith [room.2.2.2]
    have low : beta^m*lo < observedLength ell ((g 0).x+E) := by rw [length_add]; linarith [room.1]
    have low' : beta^m*lo < observedLength ell ((g 0).x+(g 0).v+E) := by
      rw [length_add, length_add]; linarith [room.2.1]
    obtain ⟨y,ty⟩ := cutTile Y hY (g 0).x _ E _ s₂ (by rw [Dy]; exact b) top
    obtain ⟨x,tx⟩ := cutTile X' hX' ((g 0).x+(g 0).v) _ E _ s₃ (by rw [zz]; exact a) top'
    obtain ⟨α,a₁,tα,g₁,g₂⟩ := coverTile X hX (g 0).x _ E _ s₁
      (by rw [zz]; intro Y₀ p e; obtain ⟨Z',z',hE⟩ := b
          exact (origP 0 E W).1 Y₀ Z' p z' (by rw [e, zero_add, ← len_ab]) (by rw [hE]))
      E0 (by rw [zz]; exact z0) top
    obtain ⟨β,b₁,tβ,g₃,g₄⟩ := coverTile Y' hY' ((g 0).x+(g 0).v) _ E _ s₄
      (by rw [Dy']; intro Y₀ p e; obtain ⟨Z,z,hE⟩ := a
          exact (origP 0 E W).2 Z Y₀ z p (by rw [hE, zero_add, ← len_ab]) e)
      E0 (by rw [Dy']; exact neg) top'
    obtain ⟨i,J,α,y,x,β,G,G',u,r,u',r',s,s',h⟩ := joint_state lengths expands pisot F k0 H (1+Bc) fin size
      hX hY hX' hY' ne ne' tα ty tx tβ low top low' top' g₁ g₂ g₃ g₄
    exact ⟨i,J,α,y,x,β,_,_,G,G',u,r,u',r',s,s',h.1,rfl,rfl,h.2⟩
  · intro E W a b
    obtain ⟨E0,EB⟩ := win0 E W
    have top : observedLength ell ((g 0).x+E) < beta^m*hi := by rw [length_add]; linarith [room.2.2.1]
    have top' : observedLength ell ((g 0).x+(g 0).v+E) < beta^m*hi := by
      rw [length_add, length_add]; linarith [room.2.2.2]
    have low : beta^m*lo < observedLength ell ((g 0).x+E) := by rw [length_add]; linarith [room.1]
    have low' : beta^m*lo < observedLength ell ((g 0).x+(g 0).v+E) := by
      rw [length_add, length_add]; linarith [room.2.1]
    obtain ⟨y,ty⟩ := cutTile X hX (g 0).x _ E _ s₁ (by rw [zz]; exact a) top
    obtain ⟨x,tx⟩ := cutTile Y' hY' ((g 0).x+(g 0).v) _ E _ s₄ (by rw [Dy']; exact b) top'
    obtain ⟨α,a₁,tα,g₁,g₂⟩ := coverTile Y hY (g 0).x _ E _ s₂
      (by rw [Dy]; intro Y₀ p e; obtain ⟨Z,z,hE⟩ := a
          exact (origP 0 E W).1 Z Y₀ z p (by rw [hE, zero_add, ← len_ab]) e)
      E0 (by rw [Dy]; exact neg) top
    obtain ⟨β,b₁,tβ,g₃,g₄⟩ := coverTile X' hX' ((g 0).x+(g 0).v) _ E _ s₃
      (by rw [zz]; intro Y₀ p e; obtain ⟨Z',z',hE⟩ := b
          exact (origP 0 E W).2 Y₀ Z' p z' (by rw [e, zero_add, ← len_ab]) (by rw [hE]))
      E0 (by rw [zz]; exact z0) top'
    obtain ⟨i,J,α,y,x,β,G,G',u,r,u',r',s,s',h⟩ := joint_state lengths expands pisot F k0 H (1+Bc) fin size
      hY hX hY' hX' ne.symm ne'.symm tα ty tx tβ low top low' top' g₁ g₂ g₃ g₄
    exact ⟨i,J,α,y,x,β,_,_,G,G',u,r,u',r',s,s',h.1,rfl,rfl,h.2⟩

end PisotSpec.RightCorridor

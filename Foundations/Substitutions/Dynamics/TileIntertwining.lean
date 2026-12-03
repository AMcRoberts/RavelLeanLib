import Foundations.Substitutions.Dynamics.TileReduce
import Foundations.Substitutions.SupersolutionTransport

/-!
# The intertwining identity `A_N R = R A_F^T` (abstract tile model)

Face states `X` (balanced pairs of words, closed under the non-coincidence components of their
substitution), core classes `V` (classes `(d,b,b')` of overlapping tile pairs occurring in states),
and the three nonnegative integer matrices

* `R κ x`   = number of alignments of class `κ` in the state `x`,
* `A_F x' x` = number of components of `reducePair (σ x'.1) (σ x'.2)` equal to `x`,
* `A_N κ κ'` = number of pairs of child tiles of a parent pair of class `κ'` having class `κ`
  (the neighbor-graph edge pairs `κ → κ'`).

`intertwining` proves  `Σ_{κ'∈V} A_N κ κ' · R κ' x' = Σ_{x∈X} R κ x · A_F x' x`
for every non-diagonal overlapping class `κ`.
-/

namespace Foundations.Substitutions.Dynamics.TileAlignment

open Classical Foundations.WordSubstitution Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Class of a pair of tiles. -/
def pcls (s t : ℝ × A) : ℝ × A × A := (s.1 - t.1, s.2, t.2)

/-- A class is licensed when tiles of that class overlap. -/
def Lic (W : A → ℝ) (κ : ℝ × A × A) : Prop := -W κ.2.1 < κ.1 ∧ κ.1 < W κ.2.2

def Diag (κ : ℝ × A × A) : Prop := κ.1 = 0 ∧ κ.2.1 = κ.2.2

theorem ov_iff_lic (W : A → ℝ) (s t : ℝ × A) :
    ov W s t ↔ Lic W (pcls s t) := by
  simp only [ov, Lic, pcls]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Child pairs of a parent pair of class `κ'` having class `κ`. -/
noncomputable def EE (W : A → ℝ) (σ : A → List A) (lam : ℝ) (κ κ' : ℝ × A × A) : ℕ :=
  ((tilesFrom W 0 (σ κ'.2.1)).map fun q => ((tilesFrom W 0 (σ κ'.2.2)).map fun q' =>
    if lam * κ'.1 + q.1 - q'.1 = κ.1 ∧ q.2 = κ.2.1 ∧ q'.2 = κ.2.2 then 1 else 0).sum).sum

theorem cnt_children_eq (W : A → ℝ) (σ : A → List A) (lam : ℝ) (κ : ℝ × A × A) (hκ : Lic W κ)
    (s t : ℝ × A) :
    cnt W (children W σ lam s) (children W σ lam t) κ.1 κ.2.1 κ.2.2 = EE W σ lam κ (pcls s t) := by
  unfold cnt EE children pcls
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro q' _
  have hiff : (ov W (lam * s.1 + q.1, q.2) (lam * t.1 + q'.1, q'.2) ∧
        (lam * s.1 + q.1, q.2).1 - (lam * t.1 + q'.1, q'.2).1 = κ.1 ∧ (lam * s.1 + q.1, q.2).2 = κ.2.1 ∧
          (lam * t.1 + q'.1, q'.2).2 = κ.2.2) ↔
      (lam * (s.1 - t.1) + q.1 - q'.1 = κ.1 ∧ q.2 = κ.2.1 ∧ q'.2 = κ.2.2) := by
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      change lam * s.1 + q.1 - (lam * t.1 + q'.1) = κ.1 at h1
      change q.2 = κ.2.1 at h2
      change q'.2 = κ.2.2 at h3
      exact ⟨by linarith, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hd : (lam * s.1 + q.1, q.2).1 - (lam * t.1 + q'.1, q'.2).1 = κ.1 := by
        show lam * s.1 + q.1 - (lam * t.1 + q'.1) = κ.1
        linarith
      refine ⟨?_, hd, h2, h3⟩
      rw [ov_iff_lic]
      show Lic W ((lam * s.1 + q.1, q.2).1 - (lam * t.1 + q'.1, q'.2).1, q.2, q'.2)
      rw [hd, h2, h3]
      exact hκ
  simp only [Function.comp_apply]
  by_cases h1 : (ov W (lam * s.1 + q.1, q.2) (lam * t.1 + q'.1, q'.2) ∧
        (lam * s.1 + q.1, q.2).1 - (lam * t.1 + q'.1, q'.2).1 = κ.1 ∧ (lam * s.1 + q.1, q.2).2 = κ.2.1 ∧
          (lam * t.1 + q'.1, q'.2).2 = κ.2.2)
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]

/-! ### tiles of one row never overlap each other -/

theorem tiles_ov_eq (W : A → ℝ) (hW : ∀ a, 0 < W a) (w : List A) :
    ∀ (x : ℝ), ∀ s ∈ tilesFrom W x w, ∀ t ∈ tilesFrom W x w, ov W s t → s = t := by
  induction w with
  | nil => intro x s hs; simp [tilesFrom] at hs
  | cons a w ih =>
    intro x s hs t ht hov
    simp only [tilesFrom, List.mem_cons] at hs ht
    have hb : ∀ r ∈ tilesFrom W (x + W a) w, x + W a ≤ r.1 := fun r hr =>
      (tilesFrom_bounds W (fun b => (hW b).le) w (x + W a) r hr).1
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · rfl
    · exfalso
      have := hb t ht
      obtain ⟨h1, _⟩ := hov
      simp at h1; linarith
    · exfalso
      have := hb s hs
      obtain ⟨_, h2⟩ := hov
      simp at h2; linarith
    · exact ih (x + W a) s hs t ht hov

theorem EE_diag_zero (W : A → ℝ) (hW : ∀ a, 0 < W a) (σ : A → List A) (lam : ℝ) (κ κ' : ℝ × A × A)
    (hκ : Lic W κ) (hnd : ¬ Diag κ) (hd : Diag κ') : EE W σ lam κ κ' = 0 := by
  unfold EE
  rw [List.sum_eq_zero]
  intro n hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
  rw [List.sum_eq_zero]
  intro m hm
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hm
  by_cases hc : lam * κ'.1 + q.1 - q'.1 = κ.1 ∧ q.2 = κ.2.1 ∧ q'.2 = κ.2.2
  · exfalso
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨hd1, hd2⟩ := hd
    rw [hd1] at h1
    have hov : ov W q q' := by
      rw [ov_iff_lic]
      simp only [pcls]
      have : q.1 - q'.1 = κ.1 := by linarith
      rw [this, h2, h3]; exact hκ
    -- q and q' are tiles of σ κ'.2.1 and σ κ'.2.2, which coincide as words
    have hq'' : q' ∈ tilesFrom W 0 (σ κ'.2.1) := by rw [hd2]; exact hq'
    have := tiles_ov_eq W hW (σ κ'.2.1) 0 q hq q' hq'' hov
    subst this
    apply hnd
    refine ⟨?_, ?_⟩
    · linarith
    · rw [← h2, ← h3]
  · simp [hc]

theorem cnt_coin_zero (W : A → ℝ) (a : A) (κ : ℝ × A × A) (hnd : ¬ Diag κ) :
    cnt W (tilesFrom W 0 [a]) (tilesFrom W 0 [a]) κ.1 κ.2.1 κ.2.2 = 0 := by
  simp only [tilesFrom, cnt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs with h
  · exfalso; apply hnd; exact ⟨by linarith [h.2.1], h.2.2.1.symm.trans h.2.2.2⟩
  · rfl

/-! ### bookkeeping -/

theorem sum_count_eq {α : Type*} [DecidableEq α] (f : α → ℕ) (X : Finset α) (L : List α)
    (hL : ∀ c ∈ L, c ∈ X ∨ f c = 0) :
    ∑ x ∈ X, f x * L.countP (fun c => decide (c = x)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have hL' : ∀ d ∈ L, d ∈ X ∨ f d = 0 := fun d hd => hL d (List.mem_cons_of_mem _ hd)
    have h := ih hL'
    have hsplit : ∑ x ∈ X, f x * (c :: L).countP (fun c => decide (c = x)) =
        ∑ x ∈ X, f x * L.countP (fun c => decide (c = x)) + ∑ x ∈ X, f x * (if c = x then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [List.countP_cons, ← mul_add]
      by_cases hcx : c = x
      · subst hcx; simp
      · simp [hcx]
    have hc : ∑ x ∈ X, f x * (if c = x then 1 else 0) = f c := by
      rcases hL c (List.mem_cons_self ..) with hcX | h0
      · simp [hcX]
      · simp [h0]
    rw [hsplit, h, hc, List.map_cons, List.sum_cons]; ring

theorem finsum_listsum_comm {ι α : Type*} (V : Finset ι) (l : List α) (f : ι → α → ℕ) :
    ∑ i ∈ V, (l.map (f i)).sum = (l.map fun a => ∑ i ∈ V, f i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem pointwise_class (W : A → ℝ) (V : Finset (ℝ × A × A)) (F : ℝ × A × A → ℕ) (s t : ℝ × A) :
    ∑ κ' ∈ V, F κ' * ind W s t κ'.1 κ'.2.1 κ'.2.2 =
      if ov W s t ∧ pcls s t ∈ V then F (pcls s t) else 0 := by
  by_cases hov : ov W s t
  · have h : ∀ κ' ∈ V, F κ' * ind W s t κ'.1 κ'.2.1 κ'.2.2
        = if pcls s t = κ' then F κ' else 0 := by
      intro κ' _
      by_cases hc : pcls s t = κ'
      · have hc' : s.1 - t.1 = κ'.1 ∧ s.2 = κ'.2.1 ∧ t.2 = κ'.2.2 := by
          subst hc; exact ⟨rfl, rfl, rfl⟩
        simp [ind, hov, hc, hc']
      · have hc' : ¬ (s.1 - t.1 = κ'.1 ∧ s.2 = κ'.2.1 ∧ t.2 = κ'.2.2) := by
          rintro ⟨h1, h2, h3⟩
          apply hc
          obtain ⟨a, b, c⟩ := κ'
          simp only [pcls] at *
          rw [h1, h2, h3]
        simp [ind, hc, hc']
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
    simp [hov]
  · simp [ind, hov]

theorem regroup (W : A → ℝ) (V : Finset (ℝ × A × A)) (F : ℝ × A × A → ℕ) (Tu Tv : List (ℝ × A))
    (hV : ∀ s ∈ Tu, ∀ t ∈ Tv, ov W s t → F (pcls s t) ≠ 0 → pcls s t ∈ V) :
    ∑ κ' ∈ V, F κ' * cnt W Tu Tv κ'.1 κ'.2.1 κ'.2.2 =
      (Tu.map fun s => (Tv.map fun t => if ov W s t then F (pcls s t) else 0).sum).sum := by
  simp only [cnt_eq_ind]
  have e1 : ∀ κ' : ℝ × A × A, F κ' * (Tu.map fun s => (Tv.map fun t =>
      ind W s t κ'.1 κ'.2.1 κ'.2.2).sum).sum =
      (Tu.map fun s => (Tv.map fun t => F κ' * ind W s t κ'.1 κ'.2.1 κ'.2.2).sum).sum := by
    intro κ'
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro s _
    rw [← List.sum_map_mul_left]
  rw [Finset.sum_congr rfl (fun κ' _ => e1 κ')]
  rw [finsum_listsum_comm V Tu]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [finsum_listsum_comm V Tv]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [pointwise_class W V F s t]
  by_cases hov : ov W s t
  · by_cases hm : pcls s t ∈ V
    · simp [hov, hm]
    · by_cases h0 : F (pcls s t) = 0
      · simp [hov, hm, h0]
      · exact absurd (hV s hs t ht hov h0) hm
  · simp [hov]

/-- **The intertwining identity** `A_N R = R A_F^T`, entrywise, with multiplicities. -/
theorem intertwining (W : A → ℝ) (hWpos : ∀ a, 0 < W a) (σ : A → List A) (lam : ℝ)
    (hlam : 0 < lam) (hexp : ∀ a, wsum W (σ a) = lam * W a)
    (X : Finset (List A × List A)) (hbalX : ∀ x ∈ X, ParikhEquivalent x.1 x.2)
    (hclosed : ∀ x ∈ X, ∀ c ∈ reducePair (x.1.flatMap σ) (x.2.flatMap σ),
      c ∈ X ∨ ∃ a, c = ([a], [a]))
    (V : Finset (ℝ × A × A))
    (hV : ∀ x ∈ X, ∀ s ∈ tilesFrom W 0 x.1, ∀ t ∈ tilesFrom W 0 x.2, ov W s t →
      ¬ Diag (pcls s t) → pcls s t ∈ V)
    (κ : ℝ × A × A) (hκ : Lic W κ) (hnd : ¬ Diag κ) (x' : List A × List A) (hx' : x' ∈ X) :
    ∑ κ' ∈ V, EE W σ lam κ κ' * cnt W (tilesFrom W 0 x'.1) (tilesFrom W 0 x'.2) κ'.1 κ'.2.1 κ'.2.2 =
      ∑ x ∈ X, cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1 κ.2.1 κ.2.2 *
        (reducePair (x'.1.flatMap σ) (x'.2.flatMap σ)).countP (fun c => decide (c = x)) := by
  have hbal' : ParikhEquivalent (x'.1.flatMap σ) (x'.2.flatMap σ) :=
    ParikhEquivalent.substituteWord σ (hbalX x' hx')
  have key : ∑ x ∈ X, cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1 κ.2.1 κ.2.2 *
        (reducePair (x'.1.flatMap σ) (x'.2.flatMap σ)).countP (fun c => decide (c = x)) =
      ((reducePair (x'.1.flatMap σ) (x'.2.flatMap σ)).map fun c =>
        cnt W (tilesFrom W 0 c.1) (tilesFrom W 0 c.2) κ.1 κ.2.1 κ.2.2).sum :=
    sum_count_eq (fun x => cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1 κ.2.1 κ.2.2) X _ (by
      intro c hc
      rcases hclosed x' hx' c hc with h | ⟨a, rfl⟩
      · exact Or.inl h
      · exact Or.inr (cnt_coin_zero W a κ hnd))
  rw [key]
  rw [components_eq_parents W (fun a => (hWpos a).le) σ lam hlam hexp x'.1 x'.2 hbal' κ.1 κ.2.1 κ.2.2]
  rw [regroup W V (EE W σ lam κ) _ _ (by
    intro s hs t ht hov hne
    apply hV x' hx' s hs t ht hov
    intro hd
    exact hne (EE_diag_zero W hWpos σ lam κ (pcls s t) hκ hnd hd))]
  congr 1
  apply List.map_congr_left
  intro s _
  congr 1
  apply List.map_congr_left
  intro t _
  by_cases hov : ov W s t
  · simp only [hov, if_true]
    exact (cnt_children_eq W σ lam κ hκ s t).symm
  · simp [hov]


/-- Face-state transition counts. -/
def AF (σ : A → List A) (x' x : List A × List A) : ℕ :=
  (reducePair (x'.1.flatMap σ) (x'.2.flatMap σ)).countP (fun c => decide (c = x))

/-- **A face-graph supersolution gives a neighbor-graph supersolution with the same rate.**
If the weights `u > 0` on face states satisfy `Σ_{x'} A_F x' x · u x' ≤ s · u x`, then
`w κ = Σ_x R κ x · u x` is positive on the core classes and satisfies
`Σ_{κ'} A_N κ κ' · w κ' ≤ s · w κ`. -/
theorem neighbor_supersolution (W : A → ℝ) (hWpos : ∀ a, 0 < W a) (σ : A → List A) (lam : ℝ)
    (hlam : 0 < lam) (hexp : ∀ a, wsum W (σ a) = lam * W a)
    (X : Finset (List A × List A)) (hbalX : ∀ x ∈ X, ParikhEquivalent x.1 x.2)
    (hclosed : ∀ x ∈ X, ∀ c ∈ reducePair (x.1.flatMap σ) (x.2.flatMap σ),
      c ∈ X ∨ ∃ a, c = ([a], [a]))
    (V : Finset (ℝ × A × A))
    (hV : ∀ x ∈ X, ∀ s ∈ tilesFrom W 0 x.1, ∀ t ∈ tilesFrom W 0 x.2, ov W s t →
      ¬ Diag (pcls s t) → pcls s t ∈ V)
    (hVlic : ∀ κ ∈ V, Lic W κ ∧ ¬ Diag κ)
    (hVocc : ∀ κ ∈ V, ∃ x ∈ X, 0 < cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1 κ.2.1 κ.2.2)
    (u : {x // x ∈ X} → ℚ) (hu : ∀ x, 0 < u x) (s : ℚ)
    (hs : ∀ x : {x // x ∈ X}, ∑ x' : {x // x ∈ X}, (AF σ x'.1 x.1 : ℚ) * u x' ≤ s * u x) :
    ∃ w : {κ // κ ∈ V} → ℚ, (∀ κ, 0 < w κ) ∧
      ∀ κ : {κ // κ ∈ V}, ∑ κ' : {κ // κ ∈ V}, (EE W σ lam κ.1 κ'.1 : ℚ) * w κ' ≤ s * w κ := by
  let An : Matrix {κ // κ ∈ V} {κ // κ ∈ V} ℚ := Matrix.of fun κ κ' => (EE W σ lam κ.1 κ'.1 : ℚ)
  let Rm : Matrix {κ // κ ∈ V} {x // x ∈ X} ℚ := Matrix.of fun κ x =>
    (cnt W (tilesFrom W 0 x.1.1) (tilesFrom W 0 x.1.2) κ.1.1 κ.1.2.1 κ.1.2.2 : ℚ)
  let Bm : Matrix {x // x ∈ X} {x // x ∈ X} ℚ := Matrix.of fun x x' => (AF σ x'.1 x.1 : ℚ)
  have hAR : An * Rm = Rm * Bm := by
    ext κ x'
    simp only [Matrix.mul_apply, An, Rm, Bm, Matrix.of_apply]
    have h := intertwining W hWpos σ lam hlam hexp X hbalX hclosed V hV κ.1 (hVlic κ.1 κ.2).1
      (hVlic κ.1 κ.2).2 x'.1 x'.2
    have h' : ((∑ κ' ∈ V, EE W σ lam κ.1 κ' * cnt W (tilesFrom W 0 x'.1.1) (tilesFrom W 0 x'.1.2) κ'.1 κ'.2.1 κ'.2.2 : ℕ) : ℚ) =
      ((∑ x ∈ X, cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1.1 κ.1.2.1 κ.1.2.2 *
        (reducePair (x'.1.1.flatMap σ) (x'.1.2.flatMap σ)).countP (fun c => decide (c = x)) : ℕ) : ℚ) :=
      by exact_mod_cast h
    push_cast at h'
    rw [Finset.sum_coe_sort V (fun κ' => (EE W σ lam κ.1 κ' : ℚ) * (cnt W (tilesFrom W 0 x'.1.1) (tilesFrom W 0 x'.1.2) κ'.1 κ'.2.1 κ'.2.2 : ℚ)),
      Finset.sum_coe_sort X (fun x => (cnt W (tilesFrom W 0 x.1) (tilesFrom W 0 x.2) κ.1.1 κ.1.2.1 κ.1.2.2 : ℚ) * (AF σ x'.1 x : ℚ))]
    simpa [AF] using h'
  obtain ⟨h1, h2⟩ := Foundations.Substitutions.transport_supersolution An Bm Rm hAR
    (fun _ _ => by simp only [Rm, Matrix.of_apply]; positivity)
    (fun κ => by
      obtain ⟨x, hx, hpos⟩ := hVocc κ.1 κ.2
      exact ⟨⟨x, hx⟩, by simp only [Rm, Matrix.of_apply]; exact_mod_cast hpos⟩)
    u hu s (fun x => by
      simp only [Matrix.mulVec, dotProduct, Bm, Matrix.of_apply]
      exact hs x)
  refine ⟨Rm.mulVec u, h1, fun κ => ?_⟩
  have := h2 κ
  simpa [Matrix.mulVec, dotProduct, An, Matrix.of_apply] using this

end Foundations.Substitutions.Dynamics.TileAlignment

#print axioms Foundations.Substitutions.Dynamics.TileAlignment.neighbor_supersolution

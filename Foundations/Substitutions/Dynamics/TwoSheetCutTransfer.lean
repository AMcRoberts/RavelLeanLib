import Foundations.Substitutions.Dynamics.LiteralCutGluing

/-! Two source charts on the same indexed overlap row.

Sheet 1 and sheet 2 each cut the row. `chartTransfer` is the normalized
kernel with the common positive length on each indexed intersection. Its
refinement identity holds at every stage. In a recurrent seam-free class the
fixed odd charge is orthogonal to both charts up to the two row ends, and
the owner sign keeps a uniform component along it. -/

namespace PisotSpec.TwoSheetCutTransfer

open Matrix LiteralCutGluing StaggeredReturnFamily Subst

section Transfer

variable {E E' A A' B B' : Type*} [Fintype E] [Fintype E'] [Fintype A] [Fintype A']
  [Fintype B] [Fintype B'] [DecidableEq E] [DecidableEq A] [DecidableEq A']
  [DecidableEq B] [DecidableEq B']

/-- The normalized kernel from the second source chart to the first. -/
noncomputable def chartTransfer (left : E → A) (right : E → B) (mass : E → ℝ)
    (u : A → ℝ) (v : B → ℝ) : Matrix A B ℝ :=
  (prepare left mass u)ᵀ * prepare right mass v

/-- Cutting cells first or tiles first gives the same exterior amplitude. -/
theorem prepare_square (cell : E' → E) (left : E → A) (left' : E' → A')
    (tile : A' → A) (mass : E → ℝ) (mass' : E' → ℝ) (u : A → ℝ) (u' : A' → ℝ)
    (hm : ∀ e, 0 < mass e) (hu' : ∀ a, 0 < u' a)
    (hm' : ∀ e, 0 ≤ mass' e) (compat : ∀ e, tile (left' e) = left (cell e)) :
    prepare left' mass' u' * prepare tile u' u =
      prepare cell mass' mass * prepare left mass u := by
  ext e a
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (left' e),
    Finset.sum_eq_single (cell e)]
  · simp only [prepare, if_true, compat e]
    split_ifs
    · rw [← Real.sqrt_mul (div_nonneg (hm' e) (hu' _).le),
        ← Real.sqrt_mul (div_nonneg (hm' e) (hm _).le)]
      congr 1
      rw [div_mul_div_cancel₀ (hu' _).ne', div_mul_div_cancel₀ (hm _).ne']
    · simp
  · intro b _ ne; simp [prepare, ne.symm]
  · simp
  · intro b _ ne; simp [prepare, ne.symm]
  · simp

/-- The all-stage identity: transfer on fine cuts, seen on the same exterior
pair of coarse charts, is the coarse transfer. The sum is over all indexed
descendants, and both charts are refined. -/
theorem chartTransfer_refines (cell : E' → E) (left : E → A) (right : E → B)
    (left' : E' → A') (right' : E' → B') (tile : A' → A) (tile₂ : B' → B)
    (mass : E → ℝ) (mass' : E' → ℝ) (u : A → ℝ) (u' : A' → ℝ) (v : B → ℝ) (v' : B' → ℝ)
    (hm : ∀ e, 0 < mass e) (hm' : ∀ e, 0 ≤ mass' e)
    (hu' : ∀ a, 0 < u' a) (hv' : ∀ b, 0 < v' b)
    (conserves : ∀ e, ∑ d ∈ Finset.univ.filter (fun d => cell d = e), mass' d = mass e)
    (first : ∀ e, tile (left' e) = left (cell e))
    (second : ∀ e, tile₂ (right' e) = right (cell e)) :
    (prepare tile u' u)ᵀ * chartTransfer left' right' mass' u' v' * prepare tile₂ v' v =
      chartTransfer left right mass u v := by
  have sew := glue_prepared_is_identity cell mass' mass hm' hm conserves
  unfold chartTransfer
  calc
    _ = (prepare left' mass' u' * prepare tile u' u)ᵀ *
        (prepare right' mass' v' * prepare tile₂ v' v) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (prepare left mass u)ᵀ * ((prepare cell mass' mass)ᵀ * prepare cell mass' mass) *
        prepare right mass v := by
      rw [prepare_square cell left left' tile mass mass' u u' hm hu' hm' first,
        prepare_square cell right right' tile₂ mass mass' v v' hm hv' hm' second,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [sew, Matrix.mul_one]

end Transfer

section Charge

/-- A function constant on tiles of sheet 1 sees the charge only at the ends. -/
theorem first_chart_charge (o f : ℕ → ℝ) (N : ℕ)
    (chart : ∀ i < N, o (i+1) ≠ 1 → f (i+1) = f i) :
    ∑ i ∈ Finset.range (N+1), f i*(o (i+1)-o i) = f N*(o (N+1)-1) - f 0*(o 0-1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih fun i h => chart i (h.trans (Nat.lt_succ_self N))]
    by_cases h : o (N+1) = 1
    · rw [h]; ring
    · rw [chart N (Nat.lt_succ_self N) h]; ring

/-- The same for sheet 2. -/
theorem second_chart_charge (o g : ℕ → ℝ) (N : ℕ)
    (chart : ∀ i < N, o (i+1) ≠ -1 → g (i+1) = g i) :
    ∑ i ∈ Finset.range (N+1), g i*(o (i+1)-o i) = g N*(o (N+1)+1) - g 0*(o 0+1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih fun i h => chart i (h.trans (Nat.lt_succ_self N))]
    by_cases h : o (N+1) = -1
    · rw [h]; ring
    · rw [chart N (Nat.lt_succ_self N) h]; ring

/-- What the two exterior (clipped) tiles contribute. -/
def ends (o f g : ℕ → ℝ) (N : ℕ) : ℝ :=
  f N*(o (N+1)-1) - f 0*(o 0-1) + (g N*(o (N+1)+1) - g 0*(o 0+1))

/-- Any sum of one function from each chart misses the owner sign by at
least the stated amount. `M` is the number of mixed cells. -/
theorem two_chart_error (o f g m : ℕ → ℝ) (N : ℕ) (M μ : ℝ)
    (sign : ∀ i, o i = 1 ∨ o i = -1)
    (first : ∀ i < N, o (i+1) ≠ 1 → f (i+1) = f i)
    (second : ∀ i < N, o (i+1) ≠ -1 → g (i+1) = g i)
    (hμ : 0 < μ) (floor : ∀ i ∈ Finset.range (N+1), μ ≤ m i)
    (count : ∑ i ∈ Finset.range (N+1), (if o i = o (i+1) then (0:ℝ) else 1) = M) :
    (2*M + ends o f g N)^2 * μ ≤
      (∑ i ∈ Finset.range (N+1), m i*(o i-f i-g i)^2) * (4*M) := by
  have pair : ∑ i ∈ Finset.range (N+1), (o i-f i-g i)*(o (i+1)-o i) =
      -(2*M + ends o f g N) := by
    have own : ∑ i ∈ Finset.range (N+1), o i*(o (i+1)-o i) = -2*M := by
      rw [← count, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases sign i with a | a <;> rcases sign (i+1) with b | b <;> rw [a,b] <;> norm_num
    simp_rw [sub_mul (o _ - f _), sub_mul (o _) (f _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, own,
      first_chart_charge o f N first, second_chart_charge o g N second, ends]
    ring
  have energy : (∑ i ∈ Finset.range (N+1), (o (i+1)-o i)^2/m i)*μ ≤ 4*M := by
    rw [← count, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have pos := hμ.trans_le (floor i hi)
    have ratio : μ/m i ≤ 1 := (div_le_one pos).mpr (floor i hi)
    have shape : (o (i+1)-o i)^2/m i*μ = (o (i+1)-o i)^2*(μ/m i) := by ring
    rw [shape]
    rcases sign i with a | a <;> rcases sign (i+1) with b | b <;> rw [a,b] <;>
      norm_num <;> linarith
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range (N+1))
    (r := fun i => (o i-f i-g i)*(o (i+1)-o i))
    (f := fun i => m i*(o i-f i-g i)^2) (g := fun i => (o (i+1)-o i)^2/m i)
    (fun i hi => mul_nonneg (hμ.le.trans (floor i hi)) (sq_nonneg _))
    (fun i hi => div_nonneg (sq_nonneg _) (hμ.le.trans (floor i hi)))
    (fun i hi => by
      have := (hμ.trans_le (floor i hi)).ne'
      apply le_of_eq
      field_simp)
  rw [pair, neg_sq] at cs
  have err : 0 ≤ ∑ i ∈ Finset.range (N+1), m i*(o i-f i-g i)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hμ.le.trans (floor i hi)) (sq_nonneg _)
  calc
    _ ≤ (∑ i ∈ Finset.range (N+1), m i*(o i-f i-g i)^2) *
        (∑ i ∈ Finset.range (N+1), (o (i+1)-o i)^2/m i) * μ :=
      mul_le_mul_of_nonneg_right cs hμ.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left energy err

end Charge

section Native

variable {n : ℕ}

/-- Crossing a cut of sheet 2 keeps the same placed tile of sheet 1. -/
theorem sheet_one_tile_continues {ell : Fin n → ℝ} {a b : Overlap n}
    (adj : Adj ell a b) (sep : b.2.2 ≠ 0) (cut : ¬ b.2.2 < 0) :
    b.1 = a.1 ∧ b.2.2 = a.2.2 + ell a.2.1 := by
  obtain ⟨h, c | c | c⟩ := adj
  · exact (cut (by linarith [c.2.1, h.1])).elim
  · exact ⟨c.1, c.2.1⟩
  · exact (sep c.2).elim

/-- Crossing a cut of sheet 1 keeps the same placed tile of sheet 2. -/
theorem sheet_two_tile_continues {ell : Fin n → ℝ} {a b : Overlap n}
    (adj : Adj ell a b) (cut : b.2.2 < 0) :
    b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 - ell a.1 := by
  obtain ⟨h, c | c | c⟩ := adj
  · exact ⟨c.1, c.2.1⟩
  · linarith [c.2.1, h.2]
  · linarith [c.2]

noncomputable def leftSign (o : Overlap n) : ℝ := if o.2.2 < 0 then 1 else -1

noncomputable def rightSign (ell : Fin n → ℝ) (o : Overlap n) : ℝ :=
  if ell o.1 < o.2.2 + ell o.2.1 then 1 else -1

/-- Owner of the `i`-th cut of a row, including its last right end. -/
noncomputable def cutOwner (ell : Fin n → ℝ) {T : Finset (Overlap n)} (w : List T)
    (d : T) (i : ℕ) : ℝ :=
  if i < w.length then leftSign (w.getD i d).val else rightSign ell (w.getD (w.length-1) d).val

private theorem sum_getD {A : Type*} (w : List A) (d : A) (F : A → ℝ) :
    ∑ i ∈ Finset.range w.length, F (w.getD i d) = (w.map F).sum := by
  induction w with
  | nil => simp
  | cons x w ih => rw [List.length_cons, Finset.sum_range_succ']; simp [← ih, add_comm]

theorem cutOwner_succ {ell : Fin n → ℝ} {T : Finset (Overlap n)} (w : List T) (d : T)
    (chain : w.IsChain (fun a b : T => Adj ell a.val b.val))
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) (i : ℕ) (hi : i < w.length) :
    cutOwner ell w d (i+1) = rightSign ell (w.getD i d).val := by
  unfold cutOwner
  by_cases h : i+1 < w.length
  · rw [if_pos h]
    have link := List.isChain_iff_getElem.mp chain i h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ h]
    obtain ⟨hov, c | c | c⟩ := link
    · have neg : (w[i+1]).val.2.2 < 0 := by rw [c.2.1]; linarith [hov.1]
      simp [leftSign, rightSign, neg, c.2.2]
    · have nn : ¬ (w[i+1]).val.2.2 < 0 := by rw [c.2.1]; linarith [hov.2]
      have nr : ¬ ell (w[i]).val.1 < (w[i]).val.2.2 + ell (w[i]).val.2.1 := by linarith [c.2.2]
      simp [leftSign, rightSign, nn, nr]
    · exact (noSeam _ (w[i+1]).property c.2).elim
  · rw [if_neg h]
    have : w.length - 1 = i := by omega
    rw [this]

def mixed (ell : Fin n → ℝ) (o : Overlap n) : Prop := leftSign o ≠ rightSign ell o

/-- Every refined row of an actual trap is a chain of adjacent cells. -/
theorem row_chain (sigma : PisotSpec.Subst n) {beta : ℝ} {ell : Fin n → ℝ} (hb : 0 < beta)
    (lengths : sigma.LengthVec beta ell) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (k : ℕ) (a : T) :
    (wordIter (sigma.trapWord lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).img k a).IsChain
        (fun a b : T => Adj ell a.val b.val) := by
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T obs trap.closed
  have placed (a : T) : (W.img a).map Subtype.val = sigma.trapSub beta ell a.val :=
    sigma.trapImg_val lengths hb T obs trap.closed a
  have raw {z : List (Overlap n)}
      (h : Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.ChainAdj (Adj ell) z) :
      z.IsChain (Adj ell) := by
    induction z with
    | nil => simp
    | cons a tail ih =>
      cases tail with
      | nil => simp
      | cons b rest => exact List.IsChain.cons_cons h.1 (ih h.2)
  change (wordIter W.img k a).IsChain _
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter, List.flatMap_def, List.isChain_flatten]
    · refine ⟨?_, ?_⟩
      · intro xs hx
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
        apply (List.isChain_map Subtype.val).mp
        rw [placed]
        exact raw (trapSub_chain lengths hb (trap.overlap x.val x.property))
      · rw [List.isChain_map]
        refine ih.imp fun a b touch x hx y hy => ?_
        obtain ⟨r,l,atRight,atLeft,link⟩ := sigma.adj_step lengths hb touch
        have rx : x.val = r := by
          have h : (sigma.trapSub beta ell a.val).getLast? = some x.val := by
            rw [← placed, List.getLast?_map]; simp [(Option.mem_def.mp hx).symm]
          exact Option.some.inj (h.symm.trans atRight)
        have ly : y.val = l := by
          have h : (sigma.trapSub beta ell b.val).head? = some y.val := by
            rw [← placed, List.head?_map]; simp [(Option.mem_def.mp hy).symm]
          exact Option.some.inj (h.symm.trans atLeft)
        rw [rx, ly]; exact link
    · intro impossible
      obtain ⟨x,_,eq⟩ := List.mem_map.mp impossible
      exact W.ne x eq

/-- The odd charge of a cell is the total charge of all its descendants, at
every depth. It is one fixed two-sheet source under recutting. -/
theorem row_charge (sigma : PisotSpec.Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (expands : 1 < beta) (lengths : sigma.LengthVec beta ell) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (seed : T)
    (connected : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) a b)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) (k : ℕ) (a : T) :
    ((wordIter (sigma.trapWord lengths (zero_lt_one.trans expands) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed).img k a).map
        fun v => rightOwner ell v.val - leftOwner v.val).sum =
      rightOwner ell a.val - leftOwner a.val := by
  classical
  let hb := zero_lt_one.trans expands
  let W := sigma.trapWord lengths hb T
    (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
  let χ : T → ℂ := fun v => rightOwner ell v.val - leftOwner v.val
  have noRight := sigma.recurrent_no_left_seam_forces_no_right_seam expands lengths trap
    ⟨seed.val,seed.property⟩ connected noSeam
  have fixed := sigma.cut_free_boundary_charge_fixed lengths hb trap noSeam noRight
  have one (x : T) : ((W.img x).map χ).sum = χ x := by
    have entry := congrFun fixed x
    change ∑ b, χ b * ((@List.count T instBEqOfDecidableEq b (W.img x) : ℕ) : ℂ) = χ x at entry
    have total : ((W.img x).map χ).sum =
        ∑ b, χ b * ((@List.count T instBEqOfDecidableEq b (W.img x) : ℕ) : ℂ) := by
      induction W.img x with
      | nil => simp
      | cons y l h =>
        rw [List.map_cons, List.sum_cons, h]
        simp only [List.count_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        simp
    rw [total, entry]
  change ((wordIter W.img k a).map χ).sum = χ a
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter, ← ih]
    generalize wordIter W.img k a = u
    induction u with
    | nil => simp
    | cons x u h => simp [h, one]

/-- Native two-sheet result. In a recurrent seam-free class the number of
mixed cells is a uniform fraction of every deep row, and no sum of one
function from each actual sheet chart approximates the owner sign better
than this, apart from the explicit contribution of the row ends. -/
theorem native_two_sheet_error (sigma : PisotSpec.Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (expands : 1 < beta)
    (lengths : sigma.LengthVec beta ell) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (seed : T)
    (connected : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) a b)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expands) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let weight (a : T) := ovLen ell a.val
    ∃ R : ℕ, ∃ c μ : ℝ, 0 < c ∧ 0 < μ ∧ ∀ a : T, ∀ k : ℕ,
      let w := wordIter W.img (k+R) a
      let o := cutOwner ell w a
      let M := classMass w (fun _ => (1:ℝ)) (fun b => mixed ell b.val)
      c*(beta^(k+R)*weight a) ≤ M ∧
      ∀ f g : ℕ → ℝ,
        (∀ i < w.length-1, o (i+1) ≠ 1 → f (i+1) = f i) →
        (∀ i < w.length-1, o (i+1) ≠ -1 → g (i+1) = g i) →
        (2*M + ends o f g (w.length-1))^2 * μ ≤
          (∑ i ∈ Finset.range w.length,
            weight (w.getD i a)*(o i-f i-g i)^2) * (4*M) := by
  classical
  dsimp only
  let hb := zero_lt_one.trans expands
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T obs trap.closed
  let weight (a : T) := ovLen ell a.val
  have positive (a : T) : 0 < weight a := ovLen_pos lengths.1 (trap.overlap _ a.property)
  have placed (a : T) : (W.img a).map Subtype.val = sigma.trapSub beta ell a.val :=
    sigma.trapImg_val lengths hb T obs trap.closed a
  have one (a : T) : ((W.img a).map weight).sum = beta*weight a := by
    calc
      _ = (((W.img a).map Subtype.val).map (ovLen ell)).sum := by rw [List.map_map]; rfl
      _ = _ := by rw [placed, trapSub_len lengths hb (trap.overlap _ a.property)]
  have covers {a b : T} (edge : sigma.IsChild beta ell a.val b.val) : b ∈ W.img a := by
    have walked := complete_sweep_of_legal_child sigma lengths hb
      (trap.overlap a.val a.property) edge
    rw [← placed a] at walked
    obtain ⟨value, member, same⟩ := List.mem_map.mp walked
    exact Subtype.ext same ▸ member
  have strong (a b : T) : ∃ k, b ∈ wordIter W.img k a := by
    have reach {c : Overlap n}
        (path : Relation.ReflTransGen (sigma.IsChild beta ell) a.val c) :
        ∃ k, ∃ d : T, d.val = c ∧ d ∈ wordIter W.img k a := by
      induction path with
      | refl => exact ⟨0,a,rfl,by simp [wordIter]⟩
      | @tail c e path step ih =>
        obtain ⟨k,d,rfl,occurs⟩ := ih
        exact ⟨k+1,⟨e,trap.closed _ d.property _ step⟩,rfl,
          List.mem_flatMap.mpr ⟨d,occurs,covers step⟩⟩
    obtain ⟨k,d,eq,seen⟩ := reach (connected _ a.property _ b.property)
    exact ⟨k,Subtype.ext eq ▸ seen⟩
  have noRight := sigma.recurrent_no_left_seam_forces_no_right_seam expands lengths trap
    ⟨seed.val,seed.property⟩ connected noSeam
  let P : T → ℂ := fun v => leftOwner v.val
  let Q : T → ℂ := fun v => rightOwner ell v.val
  have fixed : Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.bdry P Q ᵥ*
      W.mat = Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.bdry P Q :=
    sigma.cut_free_boundary_charge_fixed lengths hb trap noSeam noRight
  have chargeZero (v : T) : Q v - P v = 0 ↔ ¬ mixed ell v.val := by
    simp only [P,Q,mixed,leftOwner,rightOwner,leftSign,rightSign]
    split_ifs <;> norm_num
  have keep (a : T) (ha : mixed ell a.val) : ∃ d ∈ W.img a, mixed ell d.val := by
    by_contra none
    push Not at none
    have entry := congrFun fixed a
    have zero : Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.bdry P Q a = 0 := by
      rw [← entry]
      apply Finset.sum_eq_zero
      intro b _
      by_cases mem : b ∈ W.img a
      · have : Q b - P b = 0 := (chargeZero b).mpr (none b mem)
        simp only [Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.bdry]
        rw [this, zero_mul]
      · simp only [Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.mat]
        have none : @List.count T instBEqOfDecidableEq b (W.img a) = 0 :=
          @List.count_eq_zero_of_not_mem T instBEqOfDecidableEq inferInstance b (W.img a) mem
        convert mul_zero _ using 2
        exact_mod_cast none
    exact (chargeZero a).mp zero ha
  obtain ⟨o,ho,neg,right,_⟩ :=
    sigma.cut_free_trap_has_mixed_owners expands lengths trap noSeam seed.property
  let b : T := ⟨o,ho⟩
  have mb : mixed ell b.val := by
    simp only [mixed,leftSign,rightSign,b,if_pos neg,if_neg (not_lt_of_ge right.le)]
    norm_num
  have extend (x : T) (hx : mixed ell x.val) (k : ℕ) :
      ∃ d ∈ wordIter W.img k x, mixed ell d.val := by
    induction k with
    | zero => exact ⟨x, by simp [wordIter], hx⟩
    | succ k ih =>
      obtain ⟨d,hd,md⟩ := ih
      obtain ⟨e,he,me⟩ := keep d md
      exact ⟨e,List.mem_flatMap.mpr ⟨d,hd,he⟩,me⟩
  let l (a : T) := (strong a b).choose
  let R : ℕ := Finset.univ.sup l
  have seen (a : T) : ∃ d ∈ wordIter W.img R a, mixed ell d.val := by
    have bound : l a ≤ R := Finset.le_sup (f := l) (Finset.mem_univ a)
    obtain ⟨y,hy,my⟩ := extend b mb (R - l a)
    refine ⟨y,?_,my⟩
    rw [← Nat.add_sub_of_le bound, wordIter_add]
    exact List.mem_flatMap.mpr ⟨b,(strong a b).choose_spec,hy⟩
  have nonempty : (Finset.univ : Finset T).Nonempty := ⟨seed, Finset.mem_univ _⟩
  obtain ⟨least,_,low⟩ := Finset.exists_min_image Finset.univ weight nonempty
  obtain ⟨most,_,high⟩ := Finset.exists_max_image Finset.univ weight nonempty
  let δ := weight least / (weight most * beta^R)
  have δpos : 0 < δ := div_pos (positive least) (mul_pos (positive most) (pow_pos hb _))
  refine ⟨R, δ/weight most, weight least, div_pos δpos (positive most), positive least,
    fun a k => ?_⟩
  let w := wordIter W.img (k+R) a
  have wne : w ≠ [] := by
    obtain ⟨d,hd,_⟩ := extend b mb 0
    intro empty
    have total := owner_class_mass_floor W.img weight beta _ _ hb (positive least) (positive most)
      (fun b => low b (Finset.mem_univ _)) (fun b => high b (Finset.mem_univ _)) one
      (fun b => mixed ell b.val) R seen a k
    change _ ≤ classMass w weight _ at total
    rw [empty] at total
    simp only [classMass, List.map_nil, List.sum_nil] at total
    exact absurd total (not_le_of_gt (mul_pos δpos (mul_pos (pow_pos hb _) (positive a))))
  have len : w.length - 1 + 1 = w.length :=
    Nat.sub_add_cancel (List.length_pos_iff.mpr wne)
  constructor
  · have floor := owner_class_mass_floor W.img weight beta _ _ hb (positive least) (positive most)
      (fun b => low b (Finset.mem_univ _)) (fun b => high b (Finset.mem_univ _)) one
      (fun b => mixed ell b.val) R seen a k
    have cap (u : List T) : classMass u weight (fun b => mixed ell b.val) ≤
        weight most * classMass u (fun _ => (1:ℝ)) (fun b => mixed ell b.val) := by
      induction u with
      | nil => simp [classMass]
      | cons x u ih =>
        simp only [classMass, List.map_cons, List.sum_cons, mul_add] at ih ⊢
        apply add_le_add _ ih
        split_ifs
        · simpa using high x (Finset.mem_univ _)
        · simp
    have both := floor.trans (cap w)
    calc
      δ/weight most*(beta^(k+R)*weight a) = δ*(beta^(k+R)*weight a)/weight most := by ring
      _ ≤ _ := (div_le_iff₀ (positive most)).mpr (by rw [mul_comm]; simpa [mul_comm] using both)
  · intro f g hf hg
    have chain : w.IsChain (fun a b : T => Adj ell a.val b.val) :=
      row_chain sigma hb lengths trap (k+R) a
    have nxt (i : ℕ) (hi : i < w.length) := cutOwner_succ w a chain noSeam i hi
    have here (i : ℕ) (hi : i < w.length) :
        cutOwner ell w a i = leftSign (w.getD i a).val := if_pos hi
    have key := two_chart_error (cutOwner ell w a) f g (fun i => weight (w.getD i a))
      (w.length-1) (classMass w (fun _ => (1:ℝ)) (fun b => mixed ell b.val)) (weight least)
      (fun i => by unfold cutOwner leftSign rightSign; split_ifs <;> simp)
      hf hg (positive least) (fun i _ => low _ (Finset.mem_univ _))
      (by
        rw [len, classMass, ← sum_getD w a]
        apply Finset.sum_congr rfl
        intro i hi
        have hi := Finset.mem_range.mp hi
        rw [here i hi, nxt i hi]
        by_cases h : leftSign (w.getD i a).val = rightSign ell (w.getD i a).val
        · simp [mixed]
        · simp [mixed])
    rw [len] at key
    exact key

end Native

end PisotSpec.TwoSheetCutTransfer

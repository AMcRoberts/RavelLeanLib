import Foundations.Substitutions.Dynamics.ExposedPairExclusion

/-! Two-sheet packing against a deterministic digit count.

All distances are physical, so no tile slots are compared between sheets.
A mark asks for a contracted region and one finite-place residue. Every block
of depth `s` contributes the digits that stay marked for every parent. -/

namespace PisotSpec.DigitOccupancy

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- Points more than `S` apart in an interval. -/
theorem separated_card (P : Finset ℝ) (a b S : ℝ) (hS : 0 < S) (hab : a ≤ b)
    (inside : ∀ x ∈ P, a ≤ x ∧ x ≤ b)
    (apart : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → S < |x-y|) : (P.card : ℝ) ≤ (b-a)/S + 1 := by
  have inj : Set.InjOn (fun x => ⌊(x-a)/S⌋₊) P := by
    intro x hx y hy same
    by_contra ne
    have nx : 0 ≤ (x-a)/S := div_nonneg (by linarith [(inside x hx).1]) hS.le
    have ny : 0 ≤ (y-a)/S := div_nonneg (by linarith [(inside y hy).1]) hS.le
    have x₁ := Nat.floor_le nx
    have x₂ := Nat.lt_floor_add_one ((x-a)/S)
    have y₁ := Nat.floor_le ny
    have y₂ := Nat.lt_floor_add_one ((y-a)/S)
    simp only at same
    rw [same] at x₁ x₂
    have d : |(x-a)/S - (y-a)/S| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hS, div_lt_one hS] at d
    have := apart x hx y hy ne
    rw [show x-a-(y-a) = x-y by ring] at d
    linarith
  have c := Finset.card_le_card_of_injOn (s := P) (t := Finset.range (⌊(b-a)/S⌋₊+1))
    (fun x => ⌊(x-a)/S⌋₊) (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(inside x hx).2]) hS.le))))) inj
  rw [Finset.card_range] at c
  have f := Nat.floor_le (div_nonneg (by linarith : 0 ≤ b-a) hS.le)
  have : (P.card : ℝ) ≤ (⌊(b-a)/S⌋₊ : ℝ)+1 := by exact_mod_cast c
  linarith

/-- Contracted region and residue of one cut count. -/
def Marked (sigma : Subst n) (H : (Fin n → ℤ) →+ F) (U : Set F) (k : ℕ) (ρ c : Fin n → ℤ) : Prop :=
  H c ∈ U ∧ Cong sigma k (c-ρ)

open Classical in
/-- Digits of a depth-`s` block that stay marked for every parent. -/
noncomputable def safeDigits (sigma : Subst n) (H : (Fin n → ℤ) →+ F) (U : Set F)
    (k s : ℕ) (R : ℝ) (ρ : Fin n → ℤ) (a : Fin n) : Finset ℕ :=
  (Finset.range (sigma.iter s a).length).filter fun j =>
    (∀ e : F, ‖e‖ ≤ R → e + H (cut (sigma.iter s a) j) ∈ U) ∧
      Cong sigma k (cut (sigma.iter s a) j - ρ)

open Classical in
noncomputable def marks (sigma : Subst n) (ell : Fin n → ℝ) (H : (Fin n → ℤ) →+ F) (U : Set F)
    (k : ℕ) (ρ : Fin n → ℤ) (W : List (Fin n)) (a b : ℝ) : Finset ℕ :=
  (Finset.range W.length).filter fun i =>
    a ≤ pos ell W i ∧ pos ell W i ≤ b ∧ Marked sigma H U k ρ (cut W i)

private theorem len_iter (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (s : ℕ) (a : Fin n) :
    len ell (sigma.iter s a) = beta^s * ell a := by
  induction s with
  | zero => simp [Subst.iter, len]
  | succ s ih => rw [sigma.iter_succ, len_flatMap ell sigma.img beta (sigma.len_img lengths), ih]; ring

/-- Deterministic count in one sheet: blocks wholly inside the interval
contribute their safe digits. Only two block lengths are lost. -/
theorem marks_lower (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (H : (Fin n → ℤ) →+ F) (U : Set F) (k s : ℕ) (hks : k ≤ s) (R : ℝ) (ρ : Fin n → ℤ)
    (parent : ∀ m r i, ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ R)
    (κ S C : ℝ) (hκ : 0 ≤ κ) (hS : 0 < S) (hC : ∀ a, beta^s * ell a ≤ C)
    (digits : ∀ a, κ * (beta^s * ell a) ≤ S * ((safeDigits sigma H U k s R ρ a).card : ℝ))
    (m : ℕ) (root : Fin n) (a b : ℝ) (ha : 0 ≤ a)
    (hab : b ≤ len ell (sigma.iter (m+s) root)) :
    κ*(b-a-2*C) ≤ S*((marks sigma ell H U k ρ (sigma.iter (m+s) root) a b).card : ℝ) := by
  classical
  let V := sigma.iter m root
  let W := sigma.iter (m+s) root
  have whole : W = V.flatMap (sigma.iter s) := sigma.iter_add m s root
  let st (q : ℕ) : ℕ := ((V.take q).flatMap (sigma.iter s)).length
  have piece (q : ℕ) (hq : q < V.length) : W = (V.take q).flatMap (sigma.iter s) ++
      (sigma.iter s V[q] ++ (V.drop (q+1)).flatMap (sigma.iter s)) := by
    rw [whole]
    conv_lhs => rw [show V = V.take q ++ V[q] :: V.drop (q+1) by
      rw [← List.drop_eq_getElem_cons hq, List.take_append_drop]]
    rw [List.flatMap_append, List.flatMap_cons]
  have takeAt (q : ℕ) (hq : q < V.length) (j : ℕ) (hj : j ≤ (sigma.iter s V[q]).length) :
      W.take (st q + j) = (V.take q).flatMap (sigma.iter s) ++ (sigma.iter s V[q]).take j := by
    rw [piece q hq, List.take_length_add_append, List.take_append_of_le_length hj]
  have step (q : ℕ) (hq : q < V.length) : st (q+1) = st q + (sigma.iter s V[q]).length := by
    simp only [st]
    rw [List.take_succ_eq_append_getElem hq, List.flatMap_append, List.length_append,
      List.flatMap_singleton]
  have posAt (q : ℕ) (hq : q < V.length) (j : ℕ) (hj : j ≤ (sigma.iter s V[q]).length) :
      pos ell W (st q + j) = pos ell W (st q) + pos ell (sigma.iter s V[q]) j := by
    have e := takeAt q hq 0 (Nat.zero_le _)
    simp only [add_zero, List.take_zero, List.append_nil] at e
    unfold pos
    rw [takeAt q hq j hj, e, List.map_append, List.sum_append]
  have posStep (q : ℕ) (hq : q < V.length) :
      pos ell W (st (q+1)) = pos ell W (st q) + beta^s * ell V[q] := by
    have e := len_iter sigma lengths s V[q]
    unfold len at e
    rw [step q hq, posAt q hq _ le_rfl, pos_length, e]
  let good := (Finset.range V.length).filter fun q => a ≤ pos ell W (st q) ∧ pos ell W (st (q+1)) ≤ b
  have card : ∑ q ∈ good, ((safeDigits sigma H U k s R ρ (V.getD q root)).card) ≤
      (marks sigma ell H U k ρ W a b).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun x : (_ : ℕ) × ℕ => st x.1 + x.2)
    · rintro ⟨q,j⟩ hx
      obtain ⟨hq,hj⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hqV,lo,hi⟩ := Finset.mem_filter.mp hq
      have hqV : q < V.length := Finset.mem_range.mp hqV
      rw [List.getD_eq_getElem _ _ hqV] at hj
      obtain ⟨hjL,safe,res⟩ := Finset.mem_filter.mp hj
      have hjL : j < (sigma.iter s V[q]).length := Finset.mem_range.mp hjL
      have pj := pos_nonneg ell lengths.1 (sigma.iter s V[q]) j
      have below := pos_mono ell lengths.1 W
        (show st q + j ≤ st (q+1) by rw [step q hqV]; omega)
      have count : cut W (st q + j) = (sigma.mat^s) *ᵥ cut V q + cut (sigma.iter s V[q]) j := by
        change ab (W.take _) = _
        rw [takeAt q hqV j hjL.le, ab_append, ab_flatMap_iter]
        rfl
      apply Finset.mem_coe.mpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,below.trans hi,?_,?_⟩
      · rw [piece q hqV, List.length_append, List.length_append]
        change st q + j < st q + _
        omega
      · dsimp only; rw [posAt q hqV j hjL.le]; linarith
      · dsimp only; rw [count, map_add]; exact safe _ (parent m root q)
      · dsimp only
        rw [count, add_sub_assoc]
        exact (Cong.of_deeper hks _).add res
    · rintro ⟨q,j⟩ hx ⟨q',j'⟩ hy eq
      obtain ⟨hq,hj⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq',hj'⟩ := Finset.mem_sigma.mp hy
      have qV : q < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      have qV' : q' < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hq').1
      rw [List.getD_eq_getElem _ _ qV] at hj
      rw [List.getD_eq_getElem _ _ qV'] at hj'
      have jL : j < (sigma.iter s V[q]).length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have jL' : j' < (sigma.iter s V[q']).length := Finset.mem_range.mp (Finset.mem_filter.mp hj').1
      have mono {x y : ℕ} (h : x ≤ y) : st x ≤ st y := by
        obtain ⟨t,ht⟩ := List.take_prefix_take_left (l := V) h
        simp only [st, ← ht, List.flatMap_append, List.length_append]
        omega
      dsimp only at eq
      have same : q = q' := by
        rcases lt_trichotomy q q' with h | h | h
        · have := mono (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, step q qV] at this; omega
        · exact h
        · have := mono (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, step q' qV'] at this; omega
      subst same
      have : j = j' := by omega
      rw [this]
  let clip (x : ℝ) : ℝ := max (a+C) (min x (b-C))
  have blocks : clip (len ell W) - clip 0 ≤ ∑ q ∈ good, beta^s * ell (V.getD q root) := by
    have tele : clip (len ell W) - clip 0 =
        ∑ q ∈ Finset.range V.length, (clip (pos ell W (st (q+1))) - clip (pos ell W (st q))) := by
      rw [Finset.sum_range_sub (fun q => clip (pos ell W (st q)))]
      have e : st V.length = W.length := by simp only [st]; rw [List.take_length, whole]
      have z : st 0 = 0 := by simp [st]
      rw [e, z, pos_length, pos_zero]
      rfl
    rw [tele, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    have hq := Finset.mem_range.mp hq
    have ps := posStep q hq
    have cap := hC V[q]
    have lp : 0 < beta^s*ell V[q] := mul_pos (pow_pos hb _) (lengths.1 _)
    rw [List.getD_eq_getElem _ _ hq]
    split_ifs with g
    · simp only [clip]
      rcases max_cases (a+C) (min (pos ell W (st (q+1))) (b-C)) with h | h <;>
      rcases max_cases (a+C) (min (pos ell W (st q)) (b-C)) with h' | h' <;>
      rcases min_cases (pos ell W (st (q+1))) (b-C) with t | t <;>
      rcases min_cases (pos ell W (st q)) (b-C) with t' | t' <;> linarith [h.1,h.2,h'.1,h'.2,t.1,t.2,t'.1,t'.2]
    · rw [not_and_or, not_le, not_le] at g
      simp only [clip]
      rcases g with g | g
      · have : min (pos ell W (st (q+1))) (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
        have u : min (pos ell W (st q)) (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
        rw [max_eq_left this, max_eq_left u, sub_self]
      · rw [min_eq_right (by linarith : b-C ≤ pos ell W (st (q+1))),
          min_eq_right (by linarith : b-C ≤ pos ell W (st q)), sub_self]
  have edge : b-a-2*C ≤ clip (len ell W) - clip 0 := by
    have C0 : 0 ≤ C := (mul_nonneg (pow_nonneg hb.le s) (lengths.1 root).le).trans (hC root)
    simp only [clip]
    have top : b-C ≤ min (len ell W) (b-C) := le_min (by change _ ≤ len ell (sigma.iter (m+s) root); linarith) le_rfl
    have bottom : min 0 (b-C) ≤ a+C := (min_le_left _ _).trans (by linarith)
    rw [max_eq_left bottom]
    linarith [le_max_right (a+C) (min (len ell W) (b-C))]
  calc
    κ*(b-a-2*C) ≤ κ*∑ q ∈ good, beta^s * ell (V.getD q root) :=
      mul_le_mul_of_nonneg_left (edge.trans blocks) hκ
    _ = ∑ q ∈ good, κ*(beta^s * ell (V.getD q root)) := Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ good, S*((safeDigits sigma H U k s R ρ (V.getD q root)).card : ℝ) :=
      Finset.sum_le_sum fun q _ => digits _
    _ = S*((∑ q ∈ good, (safeDigits sigma H U k s R ρ (V.getD q root)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card) hS.le

/-- Finite digit criterion. If some marked region has more than half of the
physical packing budget in every depth-`s` block, no realized seam-free class
exists. `separates` is a finite check on integer count vectors. -/
theorem occupancy_excludes_seam_free (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (H : (Fin n → ℤ) →+ F) (U : Set F) (k s : ℕ) (hks : k ≤ s) (R δ : ℝ) (ρ : Fin n → ℤ)
    (hδ : 0 < δ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    (parent : ∀ m r i, ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ R)
    (κ S : ℝ) (half : 1/2 < κ) (hS : 0 < S)
    (digits : ∀ a, κ * (beta^s * ell a) ≤ S * ((safeDigits sigma H U k s R ρ a).card : ℝ))
    (separates : ∀ E : Fin n → ℤ, |observedLength ell E| ≤ S → Cong sigma k E →
      (∃ u ∈ U, ∃ v ∈ U, ‖H E - (u-v)‖ ≤ δ) → E = 0)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have hb := zero_lt_one.trans expands
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  let C := beta^s*roof
  have hC (a : Fin n) : beta^s*ell a ≤ C := mul_le_mul_of_nonneg_left (cap a) (pow_nonneg hb.le s)
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell ⟨o.1,Finset.mem_univ _⟩
  let μ := ell a₀
  have μpos : 0 < μ := lengths.1 _
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt ((4*κ*C+S)/((2*κ-1)*μ))
  have κ1 : 0 < 2*κ-1 := by linarith
  obtain ⟨d,root,N,rows⟩ := native_row sigma lengths hb o (trap.overlap o ho) real
  obtain ⟨M₁,cover⟩ := deep_row_covers sigma lengths expands o (trap.overlap o ho) (L₀+1)
  obtain ⟨M₂,tiny⟩ := decay N
  let m := max (max M₁ M₂) (max s k)
  obtain ⟨r,t,same,anchor,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem⟩ := rows m
  let W := sigma.iter (d+m) root
  let z := pos ell W t.val - pos ell W r.val
  have state (x : Pair W W) (hx : x ∈ pairs) : OrderedSourceRefinement.read ell z x ∈ T := by
    have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
      induction l with
      | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
      | succ l ih =>
        intro c hc
        obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
        exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
    apply inside m
    rw [← labels]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨i,fits,covered⟩ := cover m (by omega) W z pairs ordered labels i₀ i₁ j₀ j₁ mem
  obtain ⟨p,hp,pi⟩ := covered i le_rfl (by omega)
  obtain ⟨q,hq,qi⟩ := covered (i+(L₀+1)) (by omega) le_rfl
  obtain ⟨p0,p1,p2,p3,po⟩ := (mem p).mp hp
  obtain ⟨q0,q1,q2,q3,qo⟩ := (mem q).mp hq
  let x₀ := pos ell W (i+1)
  let x₁ := pos ell W (i+(L₀+1))
  have iW : i+(L₀+1) < W.length := by rw [← qi]; exact q.1.isLt
  have pyx : z + pos ell W p.2.val < x₀ := by
    have h := po.1
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sp := pos_succ ell W p.1.val p.1.isLt
    simp only [pi] at h sp
    change _ < pos ell W (i+1)
    rw [sp]; linarith
  have qyx : x₁ < z + pos ell W (q.2.val+1) := by
    have h := qo.2
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sq := pos_succ ell W q.2.val q.2.isLt
    rw [sq]
    simp only [qi] at h
    change pos ell W (i+(L₀+1)) < _
    linarith
  have long : (L₀:ℝ)*μ ≤ x₁ - x₀ := by
    have gain (j : ℕ) (h : i+1+j ≤ W.length) : pos ell W (i+1) + j*μ ≤ pos ell W (i+1+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : i+1+j < W.length := by omega
        have f : μ ≤ ell W[i+1+j] := least _ (Finset.mem_univ _)
        rw [← add_assoc, pos_succ ell W _ hj]
        push_cast
        linarith [ih hj.le]
    have := gain L₀ (by omega)
    have e : i+1+L₀ = i+(L₀+1) := by omega
    rw [e] at this
    linarith
  have x01 : x₀ ≤ x₁ := by have : (0:ℝ) ≤ L₀*μ := by positivity
                           linarith
  let X := marks sigma ell H U k ρ W x₀ x₁
  let Y := marks sigma ell H U k ρ W (x₀-z) (x₁-z)
  have Wlen : len ell W = pos ell W W.length := (pos_length ell W).symm
  have depth : W = sigma.iter ((d+m-s)+s) root := by
    change sigma.iter (d+m) root = _
    rw [Nat.sub_add_cancel (by omega : s ≤ d+m)]
  have lowX : κ*(x₁-x₀-2*C) ≤ S*(X.card:ℝ) := by
    have h := marks_lower sigma lengths hb H U k s hks R ρ parent κ S C (by linarith) hS hC digits
      (d+m-s) root x₀ x₁ (pos_nonneg ell lengths.1 W _)
      (by rw [← depth, Wlen]; exact pos_mono ell lengths.1 W iW.le)
    rw [← depth] at h
    exact h
  have lowY : κ*(x₁-x₀-2*C) ≤ S*(Y.card:ℝ) := by
    have h := marks_lower sigma lengths hb H U k s hks R ρ parent κ S C (by linarith) hS hC digits
      (d+m-s) root (x₀-z) (x₁-z)
      (by have := pos_nonneg ell lengths.1 W p.2.val; linarith)
      (by rw [← depth, Wlen]
          have := pos_mono ell lengths.1 W (Nat.succ_le_of_lt q.2.isLt)
          rw [Nat.succ_eq_add_one] at this
          linarith)
    rw [← depth, show x₁-z-(x₀-z) = x₁-x₀ by ring] at h
    exact h
  have memMarks {a b : ℝ} {i : ℕ} (h : i ∈ marks sigma ell H U k ρ W a b) :
      i < W.length ∧ a ≤ pos ell W i ∧ pos ell W i ≤ b ∧ Marked sigma H U k ρ (cut W i) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp h₁,h₂⟩
  have far (c c' A : Fin n → ℤ) (hc : Marked sigma H U k ρ c) (hc' : Marked sigma H U k ρ c')
      (hA : Cong sigma k A) (small : ‖H A‖ ≤ δ)
      (near : |observedLength ell (c'-c+A)| ≤ S) : c'-c+A = 0 := by
    apply separates _ near
    · have e : c'-c+A = (c'-ρ)-(c-ρ)+A := by abel
      rw [e]
      exact (hc'.2.sub hc.2).add hA
    · refine ⟨_,hc'.1,_,hc.1,?_⟩
      rw [map_add, map_sub, add_sub_cancel_left]
      exact small
  have zeroCong : Cong sigma k (0 : Fin n → ℤ) := ⟨0,Matrix.mulVec_zero _⟩
  have zlen : observedLength ell (0 : Fin n → ℤ) = 0 := by simp [observedLength]
  have anchor' : cut W t.val - cut W r.val = (sigma.mat^m) *ᵥ N := anchor
  let A := cut W t.val - cut W r.val
  have zA : z = observedLength ell A := by simp only [z, A, length_sub, pos_cut]
  have Acong : Cong sigma k A := by
    simp only [A]; rw [anchor']; exact Cong.of_deeper (by omega) _
  have Asmall : ‖H A‖ ≤ δ := by simp only [A]; rw [anchor']; exact tiny m (by omega)
  let P := X.image (pos ell W)
  let Q := Y.image fun j => z + pos ell W j
  have strict {i j : ℕ} (hi : i < W.length) (hj : j < W.length) (e : pos ell W i = pos ell W j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (pos_strictMono ell lengths.1 W h hj.le).ne
    · exact h
    · exact absurd e (pos_strictMono ell lengths.1 W h hi.le).ne'
  have cardP : P.card = X.card := Finset.card_image_of_injOn fun i hi j hj e =>
    strict (memMarks hi).1 (memMarks hj).1 e
  have cardQ : Q.card = Y.card := Finset.card_image_of_injOn fun i hi j hj e =>
    strict (memMarks hi).1 (memMarks hj).1 (by have e' : z + pos ell W i = z + pos ell W j := e; linarith)
  have sameSheet {a b : ℝ} {i j : ℕ} (hi : i ∈ marks sigma ell H U k ρ W a b)
      (hj : j ∈ marks sigma ell H U k ρ W a b) (near : |pos ell W j - pos ell W i| ≤ S) :
      pos ell W j = pos ell W i := by
    have e := far _ _ 0 (memMarks hi).2.2.2 (memMarks hj).2.2.2 zeroCong
      (by rw [map_zero, norm_zero]; exact hδ.le)
      (by rw [add_zero, length_sub, ← pos_cut, ← pos_cut]; exact near)
    have h := congrArg (observedLength ell) e
    rw [add_zero, length_sub, zlen, ← pos_cut, ← pos_cut] at h
    linarith
  have cross {i j : ℕ} (hi : i ∈ X) (hj : j ∈ Y) : S < |z + pos ell W j - pos ell W i| := by
    by_contra! near
    obtain ⟨iL,ilo,ihi,im⟩ := memMarks hi
    obtain ⟨jL,jlo,jhi,jm⟩ := memMarks hj
    have value : observedLength ell (cut W j - cut W i + A) = z + pos ell W j - pos ell W i := by
      rw [length_add, length_sub, ← zA, ← pos_cut, ← pos_cut]; ring
    have e := far _ _ A im jm Acong Asmall (by rw [value]; exact near)
    have touch : z + pos ell W j - pos ell W i = 0 := by rw [← value, e, zlen]
    let c : Pair W W := (⟨i,iL⟩,⟨j,jL⟩)
    have flat : (OrderedSourceRefinement.read ell z c).2.2 = 0 := by
      change z + pos ell W j - pos ell W i = 0
      exact touch
    have lo₁ : i₀ ≤ i := by
      by_contra! h
      have := pos_mono ell lengths.1 W (show i ≤ i+1 by omega)
      have p' : p.1.val ≤ i := by
        by_contra! h'
        have := pos_mono ell lengths.1 W (show i+1 ≤ p.1.val+1 by omega)
        have st := pos_strictMono ell lengths.1 W (show i < p.1.val+1 by omega) (by have := p.1.isLt; omega)
        rw [pi] at st
        have : x₀ ≤ pos ell W i := ilo
        linarith
      omega
    have hi₁ : i < i₁ := by
      by_contra! h
      have st := pos_strictMono ell lengths.1 W (show q.1.val < i by omega) iL.le
      rw [qi] at st
      have : pos ell W i ≤ x₁ := ihi
      linarith
    have lo₂ : j₀ ≤ j := by
      by_contra! h
      have := pos_mono ell lengths.1 W (show j ≤ p.2.val by omega)
      linarith
    have hi₂ : j < j₁ := by
      by_contra! h
      have := pos_mono ell lengths.1 W (show q.2.val+1 ≤ j by omega)
      linarith
    have inRow : c ∈ pairs := (mem c).mpr ⟨lo₁,hi₁,lo₂,hi₂,by
      constructor
      · change (OrderedSourceRefinement.read ell z c).2.2 < _
        rw [flat]; exact lengths.1 _
      · change _ < (OrderedSourceRefinement.read ell z c).2.2
        rw [flat]; exact neg_neg_of_pos (lengths.1 _)⟩
    exact noSeam _ (state c inRow) flat
  have disjoint : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hy
    have := cross hi hj
    rw [e, sub_self, abs_zero] at this
    linarith
  have packed := separated_card (P ∪ Q) x₀ x₁ S hS x01 (by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(memMarks hi).2.1,(memMarks hi).2.2.1⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      constructor <;> linarith [(memMarks hj).2.1,(memMarks hj).2.2.1]) (by
    intro x hx y hy ne
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
      by_contra! near
      exact ne (sameSheet hj hi near)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
      rw [abs_sub_comm]; exact cross hi hj
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h'
      exact cross hi hj
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
      by_contra! near
      apply ne
      have : |pos ell W i - pos ell W j| ≤ S := by
        rw [show pos ell W i - pos ell W j = z + pos ell W i - (z + pos ell W j) by ring]; exact near
      rw [sameSheet hj hi this])
  rw [Finset.card_union_of_disjoint disjoint, cardP, cardQ, Nat.cast_add] at packed
  have budget : S*((X.card:ℝ)+Y.card) ≤ (x₁-x₀) + S := by
    calc
      _ ≤ S*((x₁-x₀)/S+1) := mul_le_mul_of_nonneg_left packed hS.le
      _ = _ := by field_simp
  have finish : (2*κ-1)*(x₁-x₀) ≤ 4*κ*C + S := by linarith
  have large := (div_lt_iff₀ (mul_pos κ1 μpos)).mp hL₀
  have : (2*κ-1)*(L₀*μ) ≤ (2*κ-1)*(x₁-x₀) := mul_le_mul_of_nonneg_left long κ1.le
  linarith

/-- The cut radius of `H` at rate `θ`: `K/(1-θ) + L`, with `K` the total norm of the image
prefixes and `L` the total norm of the single letters. -/
noncomputable def cutRadius (sigma : Subst n) (H : (Fin n → ℤ) →+ F) (θ : ℝ) : ℝ :=
  (∑ a : Fin n, ∑ j ∈ Finset.range ((sigma.img a).length+1), ‖H (ab ((sigma.img a).take j))‖)/(1-θ)
    + ∑ a : Fin n, ‖H (ab [a])‖

/-- Parent heights are bounded by `θ^s * cutRadius`, and every orbit contracts at rate `θ`. -/
theorem contraction_data (sigma : Subst n) (H : (Fin n → ℤ) →+ F) (θ : ℝ) (θ0 : 0 ≤ θ)
    (θ1 : θ < 1) (shrink : ∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) :
    (0 ≤ cutRadius sigma H θ ∧ ∀ s m r i,
        ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ θ^s * cutRadius sigma H θ) ∧
      ∀ s (D : Fin n → ℤ), ‖H ((sigma.mat^s) *ᵥ D)‖ ≤ θ^s * ‖H D‖ := by
  classical
  have pow (s : ℕ) (D : Fin n → ℤ) : ‖H ((sigma.mat^s) *ᵥ D)‖ ≤ θ^s * ‖H D‖ := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
      exact (shrink _).trans (mul_le_mul_of_nonneg_left ih θ0)
  constructor
  · let K : ℝ := ∑ a : Fin n, ∑ j ∈ Finset.range ((sigma.img a).length+1),
      ‖H (ab ((sigma.img a).take j))‖
    have rows (a : Fin n) : 0 ≤ ∑ j ∈ Finset.range ((sigma.img a).length+1),
        ‖H (ab ((sigma.img a).take j))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have K0 : 0 ≤ K := Finset.sum_nonneg fun a _ => rows a
    have gap : 0 < 1-θ := by linarith
    let L : ℝ := ∑ a : Fin n, ‖H (ab [a])‖
    have L0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
    let B := K/(1-θ) + L
    have B0 : 0 ≤ B := add_nonneg (div_nonneg K0 gap.le) L0
    have step : θ*B + K ≤ B := by
      have e : K = K/(1-θ) - θ*(K/(1-θ)) := by field_simp
      have l : θ*L ≤ L := mul_le_of_le_one_left L0 θ1.le
      simp only [B, mul_add]
      linarith
    have base (m : ℕ) (r : Fin n) : ∀ i, ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
      induction m with
      | zero =>
        intro i
        rcases i with _ | i
        · have e : cut (sigma.iter 0 r) 0 = 0 := by simp [cut, ab_nil]
          rw [e, map_zero, norm_zero]
          exact B0
        · have e : cut (sigma.iter 0 r) (i+1) = ab [r] := by simp [cut, Subst.iter]
          rw [e]
          exact (Finset.single_le_sum (f := fun a => ‖H (ab [a])‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ r)).trans (le_add_of_nonneg_left (div_nonneg K0 gap.le))
      | succ m ih =>
        intro i
        obtain ⟨q,t,eq,ht⟩ := take_flatMap_split sigma.img (sigma.iter m r) i
        have tail : ‖H (ab t)‖ ≤ K := by
          rcases ht with rfl | ⟨a,j,hj,rfl⟩
          · rw [ab_nil, map_zero, norm_zero]; exact K0
          · exact (Finset.single_le_sum (f := fun j => ‖H (ab ((sigma.img a).take j))‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
              (Finset.single_le_sum (f := fun a => ∑ j ∈ Finset.range ((sigma.img a).length+1),
                ‖H (ab ((sigma.img a).take j))‖) (fun a _ => rows a) (Finset.mem_univ a))
        have e : cut (sigma.iter (m+1) r) i =
            sigma.mat *ᵥ cut (sigma.iter m r) q + ab t := by
          change ab (((sigma.iter m r).flatMap sigma.img).take i) = _
          rw [eq, ab_append]
          congr 1
          exact ab_image (σ := sigma) _
        rw [e, map_add]
        calc
          _ ≤ θ*‖H (cut (sigma.iter m r) q)‖ + K :=
            (norm_add_le _ _).trans (add_le_add (shrink _) tail)
          _ ≤ θ*B + K := add_le_add_left (mul_le_mul_of_nonneg_left (ih q) θ0) _
          _ ≤ B := step
    exact ⟨B0,fun s m r i => (pow s _).trans
      (mul_le_mul_of_nonneg_left (base m r i) (pow_nonneg θ0 s))⟩
  · exact pow

/-- Closed-form depth after which a `θ`-contracting orbit of radius `R` lies within `1`. -/
noncomputable def decayDepth (θ R : ℝ) : ℕ := ⌈R / (1 - θ)⌉₊

/-- Bernoulli: `θ^m (1 + m(1-θ)) ≤ θ^m (2-θ)^m ≤ 1`. -/
theorem pow_mul_le_one {θ R : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) {m : ℕ}
    (hm : decayDepth θ R ≤ m) : θ^m * R ≤ 1 := by
  have x0 : 0 < 1 - θ := by linarith
  have bern : 1 + (m:ℝ) * (1 - θ) ≤ (2 - θ)^m := by
    have h := one_add_mul_le_pow (a := 1 - θ) (by linarith) m
    rwa [show (1:ℝ) + (1 - θ) = 2 - θ by ring] at h
  have prod : θ^m * (2 - θ)^m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg θ0 (by linarith)) (by linear_combination sq_nonneg (1 - θ))
  have mR : R ≤ (m:ℝ) * (1 - θ) := by
    have h := (Nat.le_ceil (R / (1 - θ))).trans (Nat.cast_le.mpr hm)
    rwa [div_le_iff₀ x0] at h
  calc θ^m * R ≤ θ^m * (1 + (m:ℝ) * (1 - θ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg θ0 m)
    _ ≤ θ^m * (2 - θ)^m := mul_le_mul_of_nonneg_left bern (pow_nonneg θ0 m)
    _ ≤ 1 := prod

/-- A `θ`-contracting orbit lies within `1` from depth `decayDepth θ ‖H N‖` on. -/
theorem contract_le_one (sigma : Subst n) (H : (Fin n → ℤ) →+ F) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (contract : ∀ s (D : Fin n → ℤ), ‖H ((sigma.mat^s) *ᵥ D)‖ ≤ θ^s * ‖H D‖)
    (N : Fin n → ℤ) {m : ℕ} (hm : decayDepth θ ‖H N‖ ≤ m) : ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ 1 :=
  (contract m N).trans (pow_mul_le_one θ0 θ1 hm)

open Polynomial in
/-- Every integer row is a multiple of length plus a contracted functional, for every Pisot
characteristic polynomial `Xᵏ · q`. The coordinates are the Lagrange components at the simple nonzero roots
other than `β`, and doubly weighted iterates of the nilpotent component. -/
theorem full_split (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ q : Fin n → ℤ, ∃ (c W : ℝ) (φ : (Fin n → ℤ) →+ ℝ), 0 ≤ W ∧
        (∀ E, |φ E| ≤ W * ‖H E‖) ∧
        ∀ E, ((∑ a, q a * E a : ℤ) : ℝ) = c * observedLength ell E + φ E := by
  classical
  obtain ⟨k,Q,hpq,hQ0,hQP⟩ := pisot_split pisot
  let Cm := sigma.mat.map (Int.castRingHom ℂ)
  let P : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have poly : Cm.charpoly = X ^ k * P := by
    rw [Matrix.charpoly_map, hpq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hPm : P.Monic := hQP.1.map _
  have hQirr : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hQP.1.isPrimitive).1 (irreducible_of_pisot hQP hQ0)
  have qP : (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = P := by
    rw [Polynomial.map_map]
    congr 1
  have sep : P.Separable := by rw [← qP]; exact hQirr.separable.map
  let Z := P.roots.toFinset
  have splitP : Lagrange.nodal Z id = P := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots sep).dedup]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm IsAlgClosed.card_roots_eq_natDegree
  have bZ : (beta : ℂ) ∈ Z := by
    rw [Multiset.mem_toFinset, mem_roots hPm.ne_zero, ← rootMultiplicity_pos hPm.ne_zero, hQP.2.2.1]
    exact one_pos
  have inner (z : ℂ) (hz : z ∈ Z.erase (beta : ℂ)) : ‖z‖ < 1 := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
    exact hQP.2.2.2 z (Multiset.mem_toFinset.mp mem) ne
  have basisX (z : ℂ) (hz : z ∈ Z) :
      Lagrange.basis Z id z * (X - C z) = C (Lagrange.nodalWeight Z id z) * P := by
    have hn := Lagrange.nodal_eq_mul_nodal_erase (v := id) hz
    simp only [id_eq] at hn
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hz, ← Lagrange.nodal_erase_eq_nodal_div hz, mul_assoc,
      mul_comm (Lagrange.nodal (Z.erase z) id), ← hn, splitP]
  -- Bezout between the nilpotent and the Perron parts
  have cop : IsCoprime (X ^ k : ℂ[X]) P := by
    refine IsCoprime.pow_left ?_
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, Polynomial.coeff_map]
    simpa using hQ0
  obtain ⟨a,b,hab⟩ := cop
  let U : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => aeval Cm (a * X ^ k * Lagrange.basis Z id z)
  let W : Matrix (Fin n) (Fin n) ℂ := aeval Cm (b * P)
  have Ueig (z : ℂ) (hz : z ∈ Z) : U z * Cm = z • U z := by
    have key : a * X ^ k * Lagrange.basis Z id z * (X - C z) =
        C (Lagrange.nodalWeight Z id z) * (a * Cm.charpoly) := by
      rw [mul_assoc, basisX z hz, poly]; ring
    have h0 : aeval Cm (a * X ^ k * Lagrange.basis Z id z * (X - C z)) = 0 := by
      rw [key, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, mul_zero]
    rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_sub, Matrix.mul_smul,
      Matrix.mul_one, sub_eq_zero] at h0
    exact h0
  have Wnil : W * Cm ^ k = 0 := by
    have h0 : aeval Cm (b * P * X ^ k) = 0 := by
      rw [show b * P * X ^ k = b * Cm.charpoly by rw [poly]; ring, map_mul, Matrix.aeval_self_charpoly, mul_zero]
    rw [map_mul, map_pow, aeval_X] at h0
    exact h0
  have decomp : ∑ z ∈ Z, U z + W = 1 := by
    have e : ∑ z ∈ Z, a * X ^ k * Lagrange.basis Z id z + b * P = 1 := by
      rw [← Finset.mul_sum, Lagrange.sum_basis (Set.injOn_id _) ⟨_,bZ⟩, mul_one, hab]
    have h := congrArg (aeval Cm) e
    rw [map_add, map_sum, map_one] at h
    exact h
  -- the length as a left eigenvector, and the Perron line
  let lv : Fin n → ℂ := fun i => (ell i : ℂ)
  have lvne : lv ≠ 0 := by
    intro h
    have := congrFun h letter
    simp only [lv, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (lengths.1 letter).ne' this
  have lveig : lv ᵥ* Cm = (beta:ℂ) • lv := by
    ext b
    have h := congrArg (fun x : ℝ => (x : ℂ)) (lengths.2 b)
    push_cast at h
    simp only [Matrix.vecMul, dotProduct, lv, Cm, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Int.coe_castRingHom]
    rw [mul_comm, h]
  let φl : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' Cm.transpose
  have mem (η : Fin n → ℂ) (h : η ᵥ* Cm = (beta:ℂ) • η) : η ∈ φl.eigenspace (beta:ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    simp only [φl, Matrix.toLin'_apply, Matrix.mulVec_transpose, h]
  have fr : Module.finrank ℂ (φl.eigenspace (beta:ℂ)) = 1 := by
    have le := LinearMap.finrank_eigenspace_le φl (beta:ℂ)
    rw [show φl.charpoly = Cm.charpoly by rw [Matrix.charpoly_toLin', Matrix.charpoly_transpose],
      Matrix.charpoly_map, pisot.2.2.1] at le
    have pos : 0 < Module.finrank ℂ (φl.eigenspace (beta:ℂ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨lv,mem lv lveig⟩,fun h => lvne (congrArg Subtype.val h)⟩
    omega
  have line (η : Fin n → ℂ) (h : η ᵥ* Cm = (beta:ℂ) • η) : ∃ c : ℂ, η = c • lv := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨lv,mem lv lveig⟩ : φl.eigenspace (beta:ℂ))
      (fun h => lvne (congrArg Subtype.val h))).mp fr ⟨η,mem η h⟩
    exact ⟨c,(congrArg Subtype.val hc).symm⟩
  -- coordinates
  let cst (D : Fin n → ℤ) : Fin n → ℂ := fun i => (D i : ℂ)
  have cast (D : Fin n → ℤ) : cst (sigma.mat *ᵥ D) = Cm *ᵥ cst D := by
    ext i; simp [Matrix.mulVec, dotProduct, Cm, cst]
  let I := ({z // z ∈ Z.erase (beta:ℂ)} × Fin n) ⊕ (Fin (k+1) × Fin n)
  let coord (x : Fin n → ℂ) : I → ℂ := Sum.elim (fun zi => (U zi.1.1 *ᵥ x) zi.2)
    (fun ji => (2:ℂ) ^ (ji.1 : ℕ) * ((W * Cm ^ (ji.1 : ℕ)) *ᵥ x) ji.2)
  let H : (Fin n → ℤ) →+ (I → ℂ) :=
    { toFun := fun D => coord (cst D)
      map_zero' := by
        have c0 : cst 0 = 0 := by ext i; simp [cst]
        funext ι
        rcases ι with ⟨z,i⟩ | ⟨j,i⟩ <;> simp [coord, c0]
      map_add' := fun D E => by
        have ce : cst (D + E) = cst D + cst E := by ext i; simp [cst]
        funext ι
        rcases ι with ⟨z,i⟩ | ⟨j,i⟩ <;> simp [coord, ce, Matrix.mulVec_add, mul_add] }
  have Hinl (D : Fin n → ℤ) (z : {z // z ∈ Z.erase (beta:ℂ)}) (i : Fin n) :
      H D (Sum.inl (z,i)) = (U z.1 *ᵥ cst D) i := rfl
  have Hinr (D : Fin n → ℤ) (j : Fin (k+1)) (i : Fin n) :
      H D (Sum.inr (j,i)) = (2:ℂ) ^ (j : ℕ) * ((W * Cm ^ (j : ℕ)) *ᵥ cst D) i := rfl
  let θ : NNReal := max (1/2) ((Z.erase (beta:ℂ)).sup fun z => ‖z‖₊)
  have θ1 : θ < 1 := by
    refine max_lt (by norm_num) ((Finset.sup_lt_iff (by simp)).mpr fun z hz => ?_)
    exact inner z hz
  refine ⟨I,inferInstance,H,θ,θ.2,by exact_mod_cast θ1,fun D => ?_,fun q => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg θ.2 (norm_nonneg _))).mpr
    intro ι
    rcases ι with ⟨z,i⟩ | ⟨j,i⟩
    · rw [Hinl, cast, Matrix.mulVec_mulVec, Ueig z.1 (Finset.mem_of_mem_erase z.2), Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, norm_mul]
      have hz : ‖z.1‖₊ ≤ θ :=
        le_max_of_le_right (Finset.le_sup (f := fun z => ‖z‖₊) z.2)
      exact mul_le_mul (by exact_mod_cast hz) (norm_le_pi_norm (H D) (Sum.inl (z,i))) (norm_nonneg _) θ.2
    · rw [Hinr, cast, Matrix.mulVec_mulVec, mul_assoc, ← pow_succ]
      by_cases last : (j : ℕ) + 1 ≤ k
      · let j' : Fin (k+1) := ⟨j+1,by omega⟩
        have e : (2:ℂ) ^ (j : ℕ) * ((W * Cm ^ ((j : ℕ) + 1)) *ᵥ cst D) i = (1/2 : ℂ) * H D (Sum.inr (j',i)) := by
          rw [Hinr]
          simp only [j', pow_succ]
          ring
        rw [e, norm_mul]
        have h2 : ‖(1/2 : ℂ)‖ ≤ θ := by
          rw [show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
          exact_mod_cast le_max_left (1/2 : NNReal) _
        exact mul_le_mul h2 (norm_le_pi_norm (H D) (Sum.inr (j',i))) (norm_nonneg _) θ.2
      · have jk : (j : ℕ) + 1 = k + 1 := by omega
        rw [jk, pow_succ, ← mul_assoc, Wnil, zero_mul, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, norm_zero]
        exact mul_nonneg θ.2 (norm_nonneg _)
  · let qc : Fin n → ℂ := fun i => (q i : ℂ)
    obtain ⟨cβ,hcβ⟩ := line (qc ᵥ* U (beta:ℂ)) (by
      rw [Matrix.vecMul_vecMul, Ueig _ bZ, Matrix.vecMul_smul])
    let j0 : Fin (k+1) := ⟨0,by omega⟩
    let S : (Fin n → ℤ) → ℂ := fun E => (∑ z : {z // z ∈ Z.erase (beta:ℂ)}, ∑ i, qc i * H E (Sum.inl (z,i))) +
      ∑ i, qc i * H E (Sum.inr (j0,i))
    have Sadd (D E : Fin n → ℤ) : S (D + E) = S D + S E := by
      simp only [S, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    let φ : (Fin n → ℤ) →+ ℝ :=
      { toFun := fun E => (S E).re
        map_zero' := by simp [S]
        map_add' := fun D E => by rw [Sadd, Complex.add_re] }
    let Wt : ℝ := (∑ i, ‖qc i‖) * ((Z.erase (beta:ℂ)).card + 1)
    refine ⟨cβ.re,Wt,φ,mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity),
      fun E => ?_,fun E => ?_⟩
    · change |(S E).re| ≤ _
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      have b1 : ‖∑ z : {z // z ∈ Z.erase (beta:ℂ)}, ∑ i, qc i * H E (Sum.inl (z,i))‖ ≤
          (Z.erase (beta:ℂ)).card * ((∑ i, ‖qc i‖) * ‖H E‖) := by
        refine (norm_sum_le _ _).trans ?_
        have each (z : {z // z ∈ Z.erase (beta:ℂ)}) : ‖∑ i, qc i * H E (Sum.inl (z,i))‖ ≤ (∑ i, ‖qc i‖) * ‖H E‖ := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (H E) _) (norm_nonneg _)
        refine (Finset.sum_le_sum fun z _ => each z).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have b2 : ‖∑ i, qc i * H E (Sum.inr (j0,i))‖ ≤ (∑ i, ‖qc i‖) * ‖H E‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (H E) _) (norm_nonneg _)
      have : Wt * ‖H E‖ = (Z.erase (beta:ℂ)).card * ((∑ i, ‖qc i‖) * ‖H E‖) + (∑ i, ‖qc i‖) * ‖H E‖ := by
        simp only [Wt]; ring
      rw [this]
      exact add_le_add b1 b2
    · -- the complex identity
      let x := cst E
      have whole : ((∑ a, q a * E a : ℤ) : ℂ) = qc ⬝ᵥ x := by simp [dotProduct, qc, x, cst]
      have split1 : qc ⬝ᵥ x = ∑ z ∈ Z, qc ⬝ᵥ (U z *ᵥ x) + qc ⬝ᵥ (W *ᵥ x) := by
        conv_lhs => rw [← Matrix.one_mulVec x, ← decomp]
        rw [Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
      have lead : qc ⬝ᵥ (U (beta:ℂ) *ᵥ x) = cβ * ((observedLength ell E : ℝ) : ℂ) := by
        rw [Matrix.dotProduct_mulVec, hcβ, smul_dotProduct, smul_eq_mul]
        congr 1
        simp [lv, x, cst, dotProduct, observedLength]
      have rest : ∑ z ∈ Z.erase (beta:ℂ), qc ⬝ᵥ (U z *ᵥ x) =
          ∑ z : {z // z ∈ Z.erase (beta:ℂ)}, ∑ i, qc i * H E (Sum.inl (z,i)) := by
        rw [← Finset.sum_coe_sort (Z.erase (beta:ℂ))]
        rfl
      have nil0 : qc ⬝ᵥ (W *ᵥ x) = ∑ i, qc i * H E (Sum.inr (j0,i)) := by
        simp only [Hinr, j0, pow_zero, one_mul, mul_one, dotProduct, x]
      have total : ((∑ a, q a * E a : ℤ) : ℂ) = cβ * ((observedLength ell E : ℝ) : ℂ) + S E := by
        rw [whole, split1, ← Finset.add_sum_erase Z _ bZ, lead, rest, nil0]
        simp only [S]; ring
      have re := congrArg Complex.re total
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.intCast_re] at re
      exact re


/-- The full contracted space: with the physical length it leaves only finitely many
candidate count vectors. Every coordinate is a row of `full_split`. -/
theorem full_contracted (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (∀ D, ‖H (sigma.mat *ᵥ D)‖ ≤ θ * ‖H D‖) ∧
      ∀ S R : ℝ, {E : Fin n → ℤ | |observedLength ell E| ≤ S ∧ ‖H E‖ ≤ R}.Finite := by
  classical
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma letter pisot lengths
  refine ⟨I,fI,H,θ,θ0,θ1,shrink,fun S R => ?_⟩
  choose c W φ W0 hφ hq using fun a : Fin n => split (Pi.single a 1)
  let Q : Fin n → ℤ := fun a => ⌈|c a| * S + W a * R⌉
  refine (Set.finite_Icc (fun i => -Q i) Q).subset ?_
  rintro E ⟨hS, hR⟩
  have hb (a : Fin n) : |(E a : ℝ)| ≤ |c a| * S + W a * R := by
    have e := hq a E
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e
    rw [e]
    calc |c a * observedLength ell E + φ a E|
        ≤ |c a * observedLength ell E| + |φ a E| := abs_add_le _ _
      _ ≤ |c a| * S + W a * R := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
          ((hφ a E).trans (mul_le_mul_of_nonneg_left hR (W0 a)))
  have hc (a : Fin n) : |E a| ≤ Q a := by
    have := (hb a).trans (Int.le_ceil _)
    exact_mod_cast this
  exact ⟨fun a => neg_le_of_abs_le (hc a), fun a => le_of_abs_le (hc a)⟩

/-- Ceiling on one sheet, trap or not: the digit count never beats one full
packing budget. The criterion therefore works inside `1/2 < κ ≤ 1`. -/
theorem one_sheet_ceiling (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (root : Fin n)
    (H : (Fin n → ℤ) →+ F) (U : Set F) (k s : ℕ) (hks : k ≤ s) (R δ : ℝ) (ρ : Fin n → ℤ)
    (hδ : 0 < δ)
    (parent : ∀ m r i, ‖H ((sigma.mat^s) *ᵥ cut (sigma.iter m r) i)‖ ≤ R)
    (κ S : ℝ) (hκ : 0 ≤ κ) (hS : 0 < S)
    (digits : ∀ a, κ * (beta^s * ell a) ≤ S * ((safeDigits sigma H U k s R ρ a).card : ℝ))
    (separates : ∀ E : Fin n → ℤ, |observedLength ell E| ≤ S → Cong sigma k E →
      (∃ u ∈ U, ∃ v ∈ U, ‖H E - (u-v)‖ ≤ δ) → E = 0) : κ ≤ 1 := by
  classical
  have hb := zero_lt_one.trans expands
  let C := beta^s*∑ a : Fin n, ell a
  have hC (a : Fin n) : beta^s*ell a ≤ C := mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)) (pow_nonneg hb.le s)
  by_contra! big
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((2*κ*C+S)/((κ-1)*ell root)) expands
  let W := sigma.iter (m+s) root
  have wl : len ell W = beta^(m+s)*ell root := len_iter sigma lengths _ _
  have w0 : 0 ≤ len ell W := by rw [wl]; exact mul_nonneg (pow_nonneg hb.le _) (lengths.1 _).le
  have low := marks_lower sigma lengths hb H U k s hks R ρ parent κ S C hκ hS hC digits
    m root 0 (len ell W) le_rfl le_rfl
  let X := marks sigma ell H U k ρ W 0 (len ell W)
  have memX {i : ℕ} (h : i ∈ X) : i < W.length ∧ 0 ≤ pos ell W i ∧ pos ell W i ≤ len ell W ∧
      Marked sigma H U k ρ (cut W i) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp h₁,h₂⟩
  have inj : Set.InjOn (pos ell W) X := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (pos_strictMono ell lengths.1 W h (memX hj).1.le).ne
    · exact h
    · exact absurd e (pos_strictMono ell lengths.1 W h (memX hi).1.le).ne'
  have packed := separated_card (X.image (pos ell W)) 0 (len ell W) S hS w0 (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(memX hi).2.1,(memX hi).2.2.1⟩) (by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    by_contra! near
    apply ne
    have im := (memX hi).2.2.2
    have jm := (memX hj).2.2.2
    have e : cut W i - cut W j = 0 := separates _
      (by rw [length_sub, ← pos_cut, ← pos_cut]; exact near)
      (by have e : cut W i - cut W j = (cut W i - ρ) - (cut W j - ρ) := by abel
          rw [e]; exact im.2.sub jm.2)
      ⟨_,im.1,_,jm.1,by rw [map_sub, sub_self, norm_zero]; exact hδ.le⟩
    rw [pos_cut, pos_cut, sub_eq_zero.mp e])
  rw [Finset.card_image_of_injOn inj] at packed
  have budget : S*(X.card:ℝ) ≤ len ell W + S := by
    calc
      _ ≤ S*((len ell W-0)/S+1) := mul_le_mul_of_nonneg_left packed hS.le
      _ = _ := by field_simp; ring
  have rp := lengths.1 root
  have grow := (div_lt_iff₀ (mul_pos (sub_pos.mpr big) rp)).mp hm
  have more : beta^m*((κ-1)*ell root) ≤ (κ-1)*len ell W := by
    rw [wl]
    have := pow_le_pow_right₀ expands.le (show m ≤ m+s by omega)
    have kp : 0 ≤ (κ-1)*ell root := (mul_pos (sub_pos.mpr big) rp).le
    linarith [mul_le_mul_of_nonneg_right this kp]
  have low' : κ*(len ell W-0-2*C) ≤ S*(X.card:ℝ) := low
  linarith

end PisotSpec.DigitOccupancy

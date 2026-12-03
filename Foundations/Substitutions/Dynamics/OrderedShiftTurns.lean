import Foundations.Substitutions.Dynamics.OrderedResidueSupport
import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! A nonzero shift between two return-placed sheets cannot persist.

`H` is a contracted coordinate of original prefix counts. Every long window
of a deep source word comes close to the largest value of `H` in a chosen
direction. The other sheet obeys the same bound after its inflated anchor is
removed, so the shift must turn. No prefix-code, recognizability or determinant
hypothesis is used. -/

namespace PisotSpec.OrderedShiftTurns

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport

variable {n : ℕ}

theorem take_flatMap_split {A C : Type*} (f : A → List C) (w : List A) (i : ℕ) :
    ∃ q : ℕ, ∃ t : List C, (w.flatMap f).take i = (w.take q).flatMap f ++ t ∧
      (t = [] ∨ ∃ a j, j ≤ (f a).length ∧ t = (f a).take j) := by
  induction w generalizing i with
  | nil => exact ⟨0,[],by simp,Or.inl rfl⟩
  | cons x w ih =>
    by_cases h : i ≤ (f x).length
    · refine ⟨0,(f x).take i,?_,Or.inr ⟨x,i,h,rfl⟩⟩
      simp [List.take_append_of_le_length h]
    · obtain ⟨q,t,eq,ht⟩ := ih (i-(f x).length)
      refine ⟨q+1,t,?_,ht⟩
      rw [List.flatMap_cons, List.take_append, List.take_of_length_le (by omega), eq]
      simp

section Source

variable (sigma : Subst n) (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ)

theorem inflate_pow (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (k : ℕ) (D : Fin n → ℤ) :
    H ((sigma.mat ^ k) *ᵥ D) = lam^k * H D := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, eig, ih, pow_succ']; ring

theorem prefix_bound (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (small : ‖lam‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
  classical
  let K : ℝ := ∑ a : Fin n, ∑ j ∈ Finset.range ((sigma.img a).length+1),
    ‖H (ab ((sigma.img a).take j))‖
  have rows (a : Fin n) : 0 ≤ ∑ j ∈ Finset.range ((sigma.img a).length+1),
      ‖H (ab ((sigma.img a).take j))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have K0 : 0 ≤ K := Finset.sum_nonneg fun a _ => rows a
  have gap : 0 < 1-‖lam‖ := by linarith
  let L : ℝ := ∑ a : Fin n, ‖H (ab [a])‖
  have L0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B := K/(1-‖lam‖) + L
  have B0 : 0 ≤ B := add_nonneg (div_nonneg K0 gap.le) L0
  have step : ‖lam‖*B + K ≤ B := by
    have e : K = K/(1-‖lam‖) - ‖lam‖*(K/(1-‖lam‖)) := by field_simp
    have l : ‖lam‖*L ≤ L := mul_le_of_le_one_left L0 small.le
    simp only [B, mul_add]
    linarith
  refine ⟨B,B0,fun m r => ?_⟩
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
    rw [e, map_add, eig]
    calc
      _ ≤ ‖lam‖*‖H (cut (sigma.iter m r) q)‖ + ‖H (ab t)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖lam‖*B + K := add_le_add (mul_le_mul_of_nonneg_left (ih q) (norm_nonneg _)) tail
      _ ≤ B := step

/-- Reading of a cut in direction `w`. -/
def height (w : ℂ) (D : Fin n → ℤ) : ℝ := (w * H D).re

theorem height_le (w : ℂ) (D : Fin n → ℤ) : |height H w D| ≤ ‖w‖*‖H D‖ := by
  rw [← norm_mul]; exact Complex.abs_re_le_norm _

theorem height_add (w : ℂ) (D E : Fin n → ℤ) :
    height H w (D+E) = height H w D + height H w E := by
  simp [height, mul_add]

/-- A cut at some arbitrarily deep stage nearly bounds all later stages. -/
theorem near_top (root : Fin n) (w : ℂ) (B ε : ℝ) (hε : 0 < ε)
    (bound : ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ B) (K : ℕ) :
    ∃ m₀ r₀ i₀, K ≤ m₀ ∧ ∃ M, ∀ m, M ≤ m → ∀ r i,
      height H w (cut (sigma.iter m r) i) ≤ height H w (cut (sigma.iter m₀ r₀) i₀) + ε := by
  by_contra! fail
  have climb (t : ℕ) : ∃ m r i, K ≤ m ∧
      height H w (cut (sigma.iter K root) 0) + t*ε ≤ height H w (cut (sigma.iter m r) i) := by
    induction t with
    | zero => exact ⟨K,root,0,le_rfl,by simp⟩
    | succ t ih =>
      obtain ⟨m,r,i,hm,hi⟩ := ih
      obtain ⟨m',hm',r',i',up⟩ := fail m r i hm K
      refine ⟨m',r',i',hm',?_⟩
      push_cast
      linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (2*(‖w‖*B)/ε)
  obtain ⟨m,r,i,_,hi⟩ := climb t
  have cap (m r i) : |height H w (cut (sigma.iter m r) i)| ≤ ‖w‖*B :=
    (height_le H w _).trans (mul_le_mul_of_nonneg_left (bound m r i) (norm_nonneg _))
  have a := abs_le.mp (cap m r i)
  have b := abs_le.mp (cap K root 0)
  have c := (div_lt_iff₀ hε).mp ht
  linarith [a.2,b.1]

end Source

/-- A long enough window of a concatenation contains a whole block. -/
theorem window_contains_block {A C : Type*} (g : A → List C) (V : List A) (c i : ℕ)
    (pos : 0 < c) (cap : ∀ a, (g a).length ≤ c) (fits : i+2*c ≤ (V.flatMap g).length) :
    ∃ q, ∃ hq : q < V.length, i ≤ ((V.take q).flatMap g).length ∧
      ((V.take q).flatMap g).length + (g V[q]).length ≤ i+2*c := by
  classical
  have ex : ∃ q, i ≤ ((V.take q).flatMap g).length :=
    ⟨V.length, by rw [List.take_length]; omega⟩
  let q := Nat.find ex
  have hi : i ≤ ((V.take q).flatMap g).length := Nat.find_spec ex
  have short : ((V.take q).flatMap g).length ≤ i+c := by
    rcases Nat.eq_zero_or_pos q with z | z
    · rw [z]; simp
    · have before := Nat.find_min ex (Nat.sub_lt z Nat.one_pos)
      rw [not_le] at before
      by_cases hl : q-1 < V.length
      · have e : V.take q = V.take (q-1) ++ [V[q-1]] := by
          conv_lhs => rw [show q = q-1+1 by omega]
          rw [List.take_succ_eq_append_getElem hl]
        rw [e, List.flatMap_append, List.length_append, List.flatMap_singleton]
        have := cap V[q-1]
        change ((V.take (q-1)).flatMap g).length < i at before
        omega
      · have e : V.take q = V.take (q-1) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [e]
        change ((V.take (q-1)).flatMap g).length < i at before
        omega
  have hq : q < V.length := by
    by_contra h
    rw [List.take_of_length_le (by omega)] at short
    omega
  exact ⟨q,hq,hi,by have := cap V[q]; omega⟩

/-- Every window of one fixed length, in every deep enough source word, comes
within `ε` of bounding every cut of every deep enough source word. -/
theorem window_near_top (sigma : Subst n) (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ)
    (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (small : ‖lam‖ < 1)
    (ρ : ℕ) (prim : ∀ a b, b ∈ sigma.iter ρ a) (root : Fin n)
    (w : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L M, ∀ m, M ≤ m → ∀ r i, i+L ≤ (sigma.iter m r).length →
      ∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ m', M ≤ m' → ∀ r' j',
        height H w (cut (sigma.iter m' r') j') ≤ height H w (cut (sigma.iter m r) j) + ε := by
  classical
  obtain ⟨B,B0,bound⟩ := prefix_bound sigma H lam eig small
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(4*(‖w‖*B+1)) by positivity) small
  obtain ⟨m₀,r₀,i₀,hm₀,M,top⟩ := near_top sigma H root w B (ε/2) (by positivity) bound K
  let e := ρ+m₀
  let c := (∑ a : Fin n, (sigma.iter e a).length) + 1
  have cap (a : Fin n) : (sigma.iter e a).length ≤ c :=
    (Finset.single_le_sum (f := fun a => (sigma.iter e a).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)).trans (Nat.le_succ _)
  refine ⟨2*c, max M e, fun m hm r i fits => ?_⟩
  have he : e ≤ m := (le_max_right _ _).trans hm
  let V := sigma.iter (m-e) r
  have whole : sigma.iter m r = V.flatMap (sigma.iter e) := by
    rw [← sigma.iter_add, Nat.sub_add_cancel he]
  rw [whole] at fits
  obtain ⟨q,hq,lower,upper⟩ := window_contains_block (sigma.iter e) V c i
    (Nat.succ_pos _) cap fits
  obtain ⟨x,y,parts⟩ := List.append_of_mem (prim V[q] r₀)
  have block : sigma.iter e V[q] =
      x.flatMap (sigma.iter m₀) ++ (sigma.iter m₀ r₀ ++ y.flatMap (sigma.iter m₀)) := by
    rw [sigma.iter_add, parts, List.flatMap_append, List.flatMap_cons]
  let t := (sigma.iter m₀ r₀).take i₀
  let pre := (V.take q).flatMap (sigma.iter e) ++ (x.flatMap (sigma.iter m₀) ++ t)
  have start : sigma.iter m r = pre ++ ((sigma.iter m₀ r₀).drop i₀ ++
      (y.flatMap (sigma.iter m₀) ++ (V.drop (q+1)).flatMap (sigma.iter e))) := by
    have cutV : V = V.take q ++ V[q] :: V.drop (q+1) := by
      rw [← List.drop_eq_getElem_cons hq, List.take_append_drop]
    rw [whole]
    conv_lhs => rw [cutV]
    rw [List.flatMap_append, List.flatMap_cons, block]
    conv_lhs => rw [← List.take_append_drop i₀ (sigma.iter m₀ r₀)]
    simp only [pre, t, List.append_assoc]
  have tlen : t.length ≤ (sigma.iter m₀ r₀).length := by simp [t]
  have bl := congrArg List.length block
  simp only [List.length_append] at bl
  have pl : pre.length = ((V.take q).flatMap (sigma.iter e)).length +
      ((x.flatMap (sigma.iter m₀)).length + t.length) := by simp [pre]
  refine ⟨pre.length, by omega, by omega, fun m' hm' r' j' => ?_⟩
  have value : cut (sigma.iter m r) pre.length =
      (sigma.mat^e) *ᵥ ab (V.take q) + ((sigma.mat^m₀) *ᵥ ab x + cut (sigma.iter m₀ r₀) i₀) := by
    change ab ((sigma.iter m r).take pre.length) = _
    rw [start, List.take_left, ab_append, ab_append, ab_flatMap_iter, ab_flatMap_iter]
    rfl
  have xcut : ab x = cut (sigma.iter ρ V[q]) x.length := by
    change _ = ab ((sigma.iter ρ V[q]).take x.length)
    rw [parts, List.take_left]
  have tiny (k : ℕ) (hk : K ≤ k) (D : Fin n → ℤ) (hD : ‖H D‖ ≤ B) :
      -(ε/4) ≤ height H w ((sigma.mat^k) *ᵥ D) := by
    have h := height_le H w ((sigma.mat^k) *ᵥ D)
    rw [inflate_pow sigma H lam eig, norm_mul, norm_pow] at h
    have p : ‖lam‖^k ≤ ε/(4*(‖w‖*B+1)) :=
      (pow_le_pow_of_le_one (norm_nonneg _) small.le hk).trans hK.le
    have wb : 0 ≤ ‖w‖*B := mul_nonneg (norm_nonneg _) B0
    have final : ‖w‖*(‖lam‖^k*‖H D‖) ≤ ε/4 := by
      calc
        _ ≤ ‖w‖*(‖lam‖^k*B) := by gcongr
        _ = ‖lam‖^k*(‖w‖*B) := by ring
        _ ≤ ε/(4*(‖w‖*B+1))*(‖w‖*B) := mul_le_mul_of_nonneg_right p wb
        _ ≤ ε/4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    linarith [(abs_le.mp (h.trans final)).1]
  have one := tiny e (hm₀.trans (Nat.le_add_left _ _)) _ (bound (m-e) r q)
  have two := tiny m₀ hm₀ (ab x) (by rw [xcut]; exact bound _ _ _)
  have t := top m' ((le_max_left _ _).trans hm') r' j'
  rw [value, height_add, height_add]
  change -(ε/4) ≤ height H w ((sigma.mat^e) *ᵥ ab (V.take q)) at one
  linarith

/-- Turning theorem on an actual return-placed sweep. In each long window of
sheet 1 cuts covered by the row, some cell's exact count shift does not move
forward in direction `w` by more than `ε`. The shift may change freely. -/
theorem realized_shift_turns (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ)
    (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (small : ‖lam‖ < 1)
    (ρ : ℕ) (prim : ∀ a b, b ∈ sigma.iter ρ a) (w : ℂ) (ε : ℝ) (hε : 0 < ε)
    (o : Overlap n) (initial : IsOverlap ell o) (real : sigma.RealOverlap beta ell o) :
    ∃ L : ℕ, ∃ d : ℕ, ∃ root : Fin n, ∃ M : ℕ, ∀ m, M ≤ m →
      let W := sigma.iter (d+m) root
      ∃ r s : Fin W.length, W.get r = W.get s ∧ ∃ pairs : List (Pair W W),
        pairs.Pairwise (fun p q => rank p < rank q) ∧
        pairs.map (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val)) =
          wordIter (sigma.trapSub beta ell) m o ∧
        ∀ i, i+L ≤ W.length → (∀ j, i ≤ j → j ≤ i+L → ∃ p ∈ pairs, p.1.val = j) →
          ∃ p ∈ pairs, i ≤ p.1.val ∧ p.1.val ≤ i+L ∧ ∃ D : Fin n → ℤ,
            observedLength ell D = (OrderedSourceRefinement.read ell
              (pos ell W s.val - pos ell W r.val) p).2.2 ∧ height H w D ≤ ε := by
  obtain ⟨d,root,_,_,a₁,a₂,rows⟩ := native_sweep_in_one_source sigma lengths hb o initial real
  obtain ⟨L,M,near⟩ := window_near_top sigma H lam eig small ρ prim root w (ε/2) (by positivity)
  let w₀ := sigma.iter d root
  let N : Fin n → ℤ := ab (w₀.take a₂) - ab (w₀.take a₁)
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(2*(‖w‖*‖H N‖+1)) by positivity) small
  refine ⟨L,d,root,max M K,fun m hm => ?_⟩
  obtain ⟨r,s,same,hr,hs,pairs,ordered,labels,_⟩ := rows m
  refine ⟨r,s,same,pairs,ordered,labels,fun i fits covered => ?_⟩
  let W := sigma.iter (d+m) root
  obtain ⟨j,lo,hi,best⟩ := near (d+m) (by omega) root i fits
  obtain ⟨p,hp,rfl⟩ := covered j lo hi
  have anchorCut (a : ℕ) : cut W ((w₀.take a).flatMap (sigma.iter m)).length =
      (sigma.mat^m) *ᵥ ab (w₀.take a) := by
    have split : W = (w₀.take a).flatMap (sigma.iter m) ++ (w₀.drop a).flatMap (sigma.iter m) := by
      rw [← List.flatMap_append, List.take_append_drop, ← sigma.iter_add]
    unfold cut
    rw [split, List.take_left, ab_flatMap_iter]
  let A : Fin n → ℤ := cut W s.val - cut W r.val
  have inflated : A = (sigma.mat^m) *ᵥ N := by
    simp only [A, N, hr, hs, Matrix.mulVec_sub]
    rw [← anchorCut, ← anchorCut]
  refine ⟨p,hp,lo,hi,cut W p.2.val - cut W p.1.val + A,?_,?_⟩
  · have linear (D E : Fin n → ℤ) :
        observedLength ell (D-E) = observedLength ell D - observedLength ell E := by
      simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    have plus (D E : Fin n → ℤ) :
        observedLength ell (D+E) = observedLength ell D + observedLength ell E := by
      simp only [observedLength, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    have position (i : ℕ) : pos ell W i = observedLength ell (cut W i) := pos_eq_ab ell W i
    change _ = (pos ell W s.val - pos ell W r.val) + pos ell W p.2.val - pos ell W p.1.val
    simp only [A, plus, linear, position]
    ring
  · have other := best (d+m) (by omega) root p.2.val
    have hA : height H w A ≤ ε/2 := by
      have h := height_le H w A
      rw [inflated, inflate_pow sigma H lam eig, norm_mul, norm_pow] at h
      have pw : ‖lam‖^m ≤ ε/(2*(‖w‖*‖H N‖+1)) :=
        (pow_le_pow_of_le_one (norm_nonneg _) small.le (by omega)).trans hK.le
      have wb : 0 ≤ ‖w‖*‖H N‖ := by positivity
      have final : ‖w‖*(‖lam‖^m*‖H N‖) ≤ ε/2 := by
        calc
          _ = ‖lam‖^m*(‖w‖*‖H N‖) := by ring
          _ ≤ ε/(2*(‖w‖*‖H N‖+1))*(‖w‖*‖H N‖) := mul_le_mul_of_nonneg_right pw wb
          _ ≤ ε/2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      rw [inflated]
      exact (le_abs_self _).trans (h.trans final)
    have subtract : height H w (cut W p.2.val - cut W p.1.val + A) =
        height H w (cut W p.2.val) - height H w (cut W p.1.val) + height H w A := by
      simp [height, mul_add, mul_sub]
    rw [subtract]
    change height H w (cut W p.2.val) ≤ height H w (cut W p.1.val) + ε/2 at other
    linarith

/-- Every irreducible Pisot matrix of size at least two has a contracted
coordinate that is zero on no nonzero integer count vector. -/
theorem contracted_coordinate (sigma : Subst n) (two : 2 ≤ n) {beta : ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly)) :
    ∃ (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ), (∀ D, H (sigma.mat *ᵥ D) = lam * H D) ∧
      ‖lam‖ < 1 ∧ ∀ D, H D = 0 → D = 0 := by
  classical
  let C := sigma.mat.map (Int.castRingHom ℂ)
  have poly : sigma.mat.charpoly.map (Int.castRingHom ℂ) = C.charpoly :=
    (Matrix.charpoly_map _ _).symm
  obtain ⟨_,_,simple,inner⟩ := pisot
  rw [poly] at simple inner
  have card : C.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨z,hz,ne⟩ : ∃ z ∈ C.charpoly.roots, z ≠ (beta : ℂ) := by
    by_contra! all
    have rep := Multiset.eq_replicate.mpr ⟨card,all⟩
    rw [← Polynomial.count_roots, rep, Multiset.count_replicate_self] at simple
    omega
  have det : (Matrix.scalar (Fin n) z - C).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots'.mp hz).2
  obtain ⟨η,nonzero,kernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  have left : η ᵥ* C = z • η := by
    rw [Matrix.vecMul_sub, sub_eq_zero] at kernel
    rw [← kernel, Matrix.scalar_apply, Matrix.vecMul_diagonal_const]
    ext i; simp [mul_comm]
  let H : (Fin n → ℤ) →+ ℂ :=
    { toFun := fun D => η ⬝ᵥ (fun i => (D i : ℂ))
      map_zero' := by simp [dotProduct]
      map_add' := fun D E => by simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  have cast (D : Fin n → ℤ) : (fun i => ((sigma.mat *ᵥ D) i : ℂ)) = C *ᵥ fun i => (D i : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct, C]
  have eig (D : Fin n → ℤ) : H (sigma.mat *ᵥ D) = z * H D := by
    change η ⬝ᵥ (fun i => ((sigma.mat *ᵥ D) i : ℂ)) = z * (η ⬝ᵥ fun i => (D i : ℂ))
    rw [cast, Matrix.dotProduct_mulVec, left, smul_dotProduct, smul_eq_mul]
  refine ⟨H,z,eig,inner z hz ne,fun D hD => ?_⟩
  by_contra hne
  have orbit := orbit_det_ne_zero sigma.mat irreducible D hne
  have mapped : ((orbitMatrix sigma.mat D).map (Int.castRingHom ℂ)).det ≠ 0 := by
    have e : ((orbitMatrix sigma.mat D).map (Int.castRingHom ℂ)).det =
        (Int.castRingHom ℂ) (orbitMatrix sigma.mat D).det :=
      ((Int.castRingHom ℂ).map_det _).symm
    rw [e]
    simpa using orbit
  apply nonzero
  apply Matrix.eq_zero_of_vecMul_eq_zero mapped
  ext j
  change H ((sigma.mat ^ (j : ℕ)) *ᵥ D) = 0
  rw [inflate_pow sigma H z eig, hD, mul_zero]

/-- A fixed nonzero physical shift cannot last through a long window of cuts,
for any irreducible Pisot substitution on at least two letters, unit or not. -/
theorem no_persistent_shift (sigma : Subst n) (two : 2 ≤ n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (o : Overlap n) (initial : IsOverlap ell o) (real : sigma.RealOverlap beta ell o)
    (t : ℝ) (nonzero : t ≠ 0) :
    ∃ L : ℕ, ∃ d : ℕ, ∃ root : Fin n, ∃ M : ℕ, ∀ m, M ≤ m →
      let W := sigma.iter (d+m) root
      ∃ r s : Fin W.length, W.get r = W.get s ∧ ∃ pairs : List (Pair W W),
        pairs.map (OrderedSourceRefinement.read ell (pos ell W s.val - pos ell W r.val)) =
          wordIter (sigma.trapSub beta ell) m o ∧
        ∀ i, i+L ≤ W.length → (∀ j, i ≤ j → j ≤ i+L → ∃ p ∈ pairs, p.1.val = j) →
          ∃ p ∈ pairs, i ≤ p.1.val ∧ p.1.val ≤ i+L ∧
            (OrderedSourceRefinement.read ell
              (pos ell W s.val - pos ell W r.val) p).2.2 ≠ t := by
  obtain ⟨H,lam,eig,small,hfaith⟩ := contracted_coordinate sigma two pisot irreducible
  obtain ⟨ρ,mem⟩ := sigma.iter_mem_of_isPrimitive primitive
  have hb := zero_lt_one.trans pisot.2.1
  have key : ∃ (w : ℂ) (ε : ℝ), 0 < ε ∧
      ∀ D, observedLength ell D = t → ε < height H w D := by
    by_cases h : ∃ D, observedLength ell D = t
    · obtain ⟨D,hD⟩ := h
      have D0 : D ≠ 0 := by rintro rfl; exact nonzero (by rw [← hD]; simp [observedLength])
      have sq : 0 < ‖H D‖^2 := pow_pos (norm_pos_iff.mpr fun z => D0 (hfaith D z)) 2
      refine ⟨(starRingEnd ℂ) (H D),‖H D‖^2/2,by positivity,fun E hE => ?_⟩
      have same : E = D := by
        apply sub_eq_zero.mp
        apply faithful
        simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub,
          Finset.sum_sub_distrib] at hD hE ⊢
        linarith
      have value : height H ((starRingEnd ℂ) (H D)) D = ‖H D‖^2 := by
        rw [height, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [same, value]
      linarith
    · exact ⟨0,1,one_pos,fun D hD => (h ⟨D,hD⟩).elim⟩
  obtain ⟨w,ε,hε,forward⟩ := key
  obtain ⟨L,d,root,M,rows⟩ := realized_shift_turns sigma lengths hb H lam eig small ρ
    (fun a b => mem b a) w ε hε o initial real
  refine ⟨L,d,root,M,fun m hm => ?_⟩
  obtain ⟨r,s,same,pairs,_,labels,turn⟩ := rows m hm
  refine ⟨r,s,same,pairs,labels,fun i fits covered => ?_⟩
  obtain ⟨p,hp,lo,hi,D,len,low⟩ := turn i fits covered
  refine ⟨p,hp,lo,hi,fun eq => ?_⟩
  exact (forward D (len.trans eq)).not_ge low

end PisotSpec.OrderedShiftTurns

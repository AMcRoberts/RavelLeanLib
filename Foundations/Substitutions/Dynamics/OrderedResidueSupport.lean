import Foundations.Substitutions.Dynamics.BalancedPairArea
import Foundations.Substitutions.Dynamics.OrderedSourceRefinement
import Foundations.Substitutions.Dynamics.NonunitReturnSeparation

/-! Ordered cut residues of two return-placed sheets, in prefix counts.

The last `s` prefix digits fix a cut count modulo `M^s`. The return anchor
inflates into the same lattice and drops out. On a realized seam-free sweep
the two residues therefore never match at one certified modulus, and their
difference determines the physical offset. -/

namespace PisotSpec.OrderedResidueSupport

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily

variable {n : ℕ}

theorem ab_flatMap_iter (sigma : Subst n) (m : ℕ) (w : List (Fin n)) :
    ab (w.flatMap (sigma.iter m)) = (sigma.mat ^ m) *ᵥ ab w := by
  induction m with
  | zero => simp [Subst.iter]
  | succ m ih =>
    have e : w.flatMap (sigma.iter (m+1)) = sigma.image (w.flatMap (sigma.iter m)) := by
      unfold Subst.image
      rw [List.flatMap_assoc]
      rfl
    rw [e, ab_image, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Joint-support recursion on one sheet: a refined cut is the inflated
parent cut plus the local prefix in its own depth-`s` supertile. -/
theorem cut_count_suffix (sigma : Subst n) (s : ℕ) (w : List (Fin n)) (i : Fin w.length)
    (j : ℕ) :
    ab ((w.take i.val).flatMap (sigma.iter s) ++ (sigma.iter s (w.get i)).take j) =
      (sigma.mat ^ s) *ᵥ ab (w.take i.val) + ab ((sigma.iter s (w.get i)).take j) := by
  rw [ab_append, ab_flatMap_iter]

/-- Two refined cuts and a refined return anchor, read together. Only the
two local prefixes survive modulo `M^s`. Both parents are retained. -/
theorem paired_cut_suffix (sigma : Subst n) (s : ℕ) (w : List (Fin n))
    (i i' : Fin w.length) (j j' : ℕ) (r r' : ℕ) :
    ab ((w.take i'.val).flatMap (sigma.iter s) ++ (sigma.iter s (w.get i')).take j') -
      ab ((w.take i.val).flatMap (sigma.iter s) ++ (sigma.iter s (w.get i)).take j) +
      (ab ((w.take r').flatMap (sigma.iter s)) - ab ((w.take r).flatMap (sigma.iter s))) =
    (sigma.mat ^ s) *ᵥ (ab (w.take i'.val) - ab (w.take i.val) +
        (ab (w.take r') - ab (w.take r))) +
      (ab ((sigma.iter s (w.get i')).take j') - ab ((sigma.iter s (w.get i)).take j)) := by
  rw [cut_count_suffix, cut_count_suffix, ab_flatMap_iter, ab_flatMap_iter]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

/-- Congruence modulo the lattice `M^k Z^n`. -/
def Cong (sigma : Subst n) (k : ℕ) (D : Fin n → ℤ) : Prop :=
  ∃ u : Fin n → ℤ, (sigma.mat ^ k) *ᵥ u = D

theorem Cong.sub {sigma : Subst n} {k : ℕ} {D E : Fin n → ℤ}
    (hD : Cong sigma k D) (hE : Cong sigma k E) : Cong sigma k (D-E) := by
  obtain ⟨u,rfl⟩ := hD
  obtain ⟨v,rfl⟩ := hE
  exact ⟨u-v, Matrix.mulVec_sub _ _ _⟩

theorem Cong.add {sigma : Subst n} {k : ℕ} {D E : Fin n → ℤ}
    (hD : Cong sigma k D) (hE : Cong sigma k E) : Cong sigma k (D+E) := by
  obtain ⟨u,rfl⟩ := hD
  obtain ⟨v,rfl⟩ := hE
  exact ⟨u+v, Matrix.mulVec_add _ _ _⟩

theorem Cong.of_deeper {sigma : Subst n} {k m : ℕ} (h : k ≤ m) (v : Fin n → ℤ) :
    Cong sigma k ((sigma.mat ^ m) *ᵥ v) :=
  ⟨(sigma.mat ^ (m-k)) *ᵥ v, by rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' h]⟩

/-- Cut count of the `i`-th cut of a literal word. -/
def cut (W : List (Fin n)) (i : ℕ) : Fin n → ℤ := ab (W.take i)

private theorem inflated_anchor (sigma : Subst n) (d m : ℕ) (root : Fin n) (a : ℕ) :
    cut (sigma.iter (d+m) root)
      (((sigma.iter d root).take a).flatMap (sigma.iter m)).length =
      (sigma.mat ^ m) *ᵥ ab ((sigma.iter d root).take a) := by
  have split : sigma.iter (d+m) root =
      ((sigma.iter d root).take a).flatMap (sigma.iter m) ++
        ((sigma.iter d root).drop a).flatMap (sigma.iter m) := by
    rw [← List.flatMap_append, List.take_append_drop, sigma.iter_add]
  unfold cut
  rw [split, List.take_left, ab_flatMap_iter]

/-- Realized seam-free sweeps. One modulus, depending only on the class,
works for every deep row. All cells lie in one literal source with one
same-label return anchor. The residues of the two cut counts never match,
and the residue of their difference fixes the physical offset. -/
theorem realized_residues (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |sigma.mat.det|)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) (N : ℕ) :
    ∃ k : ℕ, ∀ o ∈ T, sigma.RealOverlap beta ell o →
      ∃ d : ℕ, ∃ root : Fin n, ∀ m : ℕ, k ≤ m →
        let W := sigma.iter (d+m) root
        ∃ r s : Fin W.length, W.get r = W.get s ∧
          ∃ pairs : List (Pair W W),
            pairs.Pairwise (fun p q => rank p < rank q) ∧
            pairs.map (read ell (pos ell W s.val - pos ell W r.val)) =
              wordIter (sigma.trapSub beta ell) m o ∧
            (∀ p ∈ pairs, ¬ Cong sigma k (cut W p.2.val - cut W p.1.val)) ∧
            (∀ p ∈ pairs, ∀ q ∈ pairs,
              Cong sigma k ((cut W p.2.val - cut W p.1.val) -
                (cut W q.2.val - cut W q.1.val)) →
              (read ell (pos ell W s.val - pos ell W r.val) p).2.2 =
                (read ell (pos ell W s.val - pos ell W r.val) q).2.2) ∧
            ∀ p ∈ pairs, ∀ q ∈ pairs,
              p.1.val ≤ q.1.val + N → q.1.val ≤ p.1.val + N →
              Cong sigma k (cut W q.2.val - cut W p.1.val) →
              pos ell W s.val - pos ell W r.val + pos ell W q.2.val = pos ell W p.1.val := by
  classical
  have linear (D E : Fin n → ℤ) :
      observedLength ell (D-E) = observedLength ell D - observedLength ell E := by
    simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  have inj : Function.Injective (observedLength ell) := by
    intro D E h
    exact sub_eq_zero.mp (faithful _ (by rw [linear, h, sub_self]))
  let offsets : Finset ℝ := T.image fun a => a.2.2
  let S : Finset (Fin n → ℤ) :=
    (offsets.finite_toSet.preimage inj.injOn : Set.Finite
      (observedLength ell ⁻¹' (offsets : Set ℝ))).toFinset
  have memS (D : Fin n → ℤ) : D ∈ S ↔ observedLength ell D ∈ offsets := by simp [S]
  obtain ⟨k,test⟩ := finite_envelope_alignment sigma.mat irreducible nonunit
    ((S ∪ (S ×ˢ S).image fun x => x.1-x.2) ∪
      (S ×ˢ Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).image fun x => x.1+x.2)
  refine ⟨k, fun o ho real => ?_⟩
  obtain ⟨d,root,_,_,a₁,a₂,rows⟩ :=
    native_sweep_in_one_source sigma lengths hb o (trap.overlap o ho) real
  refine ⟨d,root,fun m hm => ?_⟩
  obtain ⟨r,s,same,hr,hs,pairs,ordered,labels,_⟩ := rows m
  refine ⟨r,s,same,pairs,ordered,labels,?_⟩
  let W := sigma.iter (d+m) root
  let shift := pos ell W s.val - pos ell W r.val
  let A : Fin n → ℤ := cut W s.val - cut W r.val
  let D (p : Pair W W) : Fin n → ℤ := cut W p.2.val - cut W p.1.val + A
  have position (i : ℕ) : pos ell W i = observedLength ell (cut W i) := pos_eq_ab ell W i
  have offset (p : Pair W W) : observedLength ell (D p) = (read ell shift p).2.2 := by
    have plus (A B : Fin n → ℤ) :
        observedLength ell (A+B) = observedLength ell A + observedLength ell B := by
      simp only [observedLength, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [D, A, plus, linear, OrderedSourceRefinement.read, shift, position]
    ring
  have anchor : Cong sigma k A := by
    simp only [A, W, hr, hs]
    rw [inflated_anchor, inflated_anchor]
    exact (Cong.of_deeper hm _).sub (Cong.of_deeper hm _)
  have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
    induction l with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
    | succ l ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
  have state (p : Pair W W) (hp : p ∈ pairs) : read ell shift p ∈ T := by
    apply inside m
    rw [← labels]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have envelope (p : Pair W W) (hp : p ∈ pairs) : D p ∈ S := by
    rw [memS, offset]
    exact Finset.mem_image.mpr ⟨_,state p hp,rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp match_
    have zero : D p = 0 :=
      (test _ (Finset.mem_union_left _ (Finset.mem_union_left _ (envelope p hp)))).mp (match_.add anchor)
    apply noSeam _ (state p hp)
    rw [← offset, zero]
    simp [observedLength]
  · intro p hp q hq match_
    have diff : D p - D q = 0 := by
      apply (test _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(D p,D q),Finset.mem_product.mpr ⟨envelope p hp,envelope q hq⟩,rfl⟩)))).mp
      have e : D p - D q = (cut W p.2.val - cut W p.1.val) -
          (cut W q.2.val - cut W q.1.val) := by simp only [D]; abel
      rw [e]
      exact match_
    change (read ell shift p).2.2 = (read ell shift q).2.2
    rw [← offset, ← offset, sub_eq_zero.mp diff]
  · intro p hp q hq near near' match_
    have small : cut W q.1.val - cut W p.1.val ∈
        Finset.Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ)) := by
      have step (i j : ℕ) (a : Fin n) (h : i ≤ j) (b : j ≤ i+N) :
          0 ≤ cut W j a - cut W i a ∧ cut W j a - cut W i a ≤ N := by
        have e : W.take j = W.take i ++ (W.drop i).take (j-i) := by
          conv_lhs => rw [show j = i+(j-i) by omega]
          exact List.take_add
        have c : ((W.drop i).take (j-i)).count a ≤ j-i :=
          List.count_le_length.trans (List.length_take_le _ _)
        simp only [cut, ab, e, List.count_append, Nat.cast_add]
        omega
      rw [Finset.mem_Icc]
      rcases le_total p.1.val q.1.val with h | h
      · refine ⟨fun a => ?_, fun a => ?_⟩ <;>
          have := step _ _ a h near' <;> simp only [Pi.sub_apply] <;> omega
      · refine ⟨fun a => ?_, fun a => ?_⟩ <;>
          have := step _ _ a h near <;> simp only [Pi.sub_apply] <;> omega
    have e : cut W q.2.val - cut W p.1.val + A = D q + (cut W q.1.val - cut W p.1.val) := by
      simp only [D]; abel
    have zero : cut W q.2.val - cut W p.1.val + A = 0 := by
      refine (test _ ?_).mp (match_.add anchor)
      rw [e]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(_,_),Finset.mem_product.mpr ⟨envelope q hq,small⟩,rfl⟩)
    have len := congrArg (observedLength ell) zero
    have plus (A B : Fin n → ℤ) :
        observedLength ell (A+B) = observedLength ell A + observedLength ell B := by
      simp only [observedLength, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    have none : observedLength ell (0 : Fin n → ℤ) = 0 := by simp [observedLength]
    simp only [A, plus, linear, none] at len
    change pos ell W s.val - pos ell W r.val + pos ell W q.2.val = pos ell W p.1.val
    rw [position, position, position, position]
    linarith

/-- Same-residue cuts on one sheet are arbitrarily far apart at a deep
enough modulus, independently of the source. -/
theorem same_sheet_separation (sigma : Subst n)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |sigma.mat.det|) (N : ℕ) :
    ∃ k : ℕ, ∀ (W : List (Fin n)) (i j : ℕ), i < j → j ≤ W.length → j - i ≤ N →
      ¬ Cong sigma k (cut W j - cut W i) := by
  classical
  obtain ⟨k,test⟩ := finite_envelope_alignment sigma.mat irreducible nonunit
    (Finset.Icc 0 (fun _ => (N : ℤ)))
  refine ⟨k, fun W i j lt bound short match_ => ?_⟩
  let u := (W.drop i).take (j-i)
  have split : W.take j = W.take i ++ u := by
    have e : j = i+(j-i) := by omega
    conv_lhs => rw [e]
    exact List.take_add
  have window : cut W j - cut W i = ab u := by
    unfold cut
    rw [split, ab_append]
    abel
  have len : u.length = j-i := by simp [u]; omega
  have inEnvelope : ab u ∈ Finset.Icc (0 : Fin n → ℤ) (fun _ => (N : ℤ)) := by
    rw [Finset.mem_Icc]
    refine ⟨fun a => by simp [ab], fun a => ?_⟩
    have c : u.count a ≤ u.length := List.count_le_length
    simp only [ab]
    exact_mod_cast c.trans (len.le.trans short)
  rw [window] at match_
  have zero := (test _ inEnvelope).mp match_
  have ne : u ≠ [] := by intro e; rw [e] at len; simp at len; omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil u ne
  have pos : 0 < u.count x := List.count_pos_iff.mpr hx
  have at_x := congrFun zero x
  simp only [ab, Pi.zero_apply] at at_x
  omega

/-- Cuts of one sheet sharing a residue are a vanishing fraction: at most one
in each block of `N+1`. So no single residue can carry half of the cuts. -/
theorem single_residue_sparse (sigma : Subst n)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |sigma.mat.det|) (N : ℕ) :
    ∃ k : ℕ, ∀ (W : List (Fin n)) (X : Finset ℕ), X ⊆ Finset.range (W.length+1) →
      (∀ i ∈ X, ∀ j ∈ X, Cong sigma k (cut W j - cut W i)) →
      X.card ≤ W.length/(N+1) + 1 := by
  obtain ⟨k,apart⟩ := same_sheet_separation sigma irreducible nonunit N
  refine ⟨k, fun W X inside same => ?_⟩
  rw [← Finset.card_range (W.length/(N+1)+1)]
  have close {i j : ℕ} (hi : i ∈ X) (hj : j ∈ X) (lt : i < j)
      (block : i/(N+1) = j/(N+1)) : False := by
    have bound := Finset.mem_range.mp (inside hj)
    have di := Nat.div_add_mod i (N+1)
    have dj := Nat.div_add_mod j (N+1)
    have mj : j % (N+1) < N+1 := Nat.mod_lt j (Nat.succ_pos N)
    rw [block] at di
    exact apart W i j lt (by omega) (by omega) (same i hi j hj)
  apply Finset.card_le_card_of_injOn (fun i => i/(N+1))
  · intro i hi
    have := Finset.mem_range.mp (inside hi)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro i hi j hj block
    rcases lt_trichotomy i j with h | h | h
    · exact (close hi hj h block).elim
    · exact h
    · exact (close hj hi h block.symm).elim

/-- The exact limit of residue-only Hall tests. If the marginal is uniform on
a finite abelian group, a nonempty set of allowed displacements never gives
a strict neighbor shortfall. -/
theorem uniform_marginal_no_deficit {G : Type*} [AddCommGroup G] [DecidableEq G]
    (allowed X : Finset G) (nonempty : allowed.Nonempty) :
    X.card ≤ (X.biUnion fun x => allowed.image fun d => x+d).card := by
  obtain ⟨d,hd⟩ := nonempty
  apply Finset.card_le_card_of_injOn (fun x => x+d)
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
  · intro x _ y _ h
    exact add_right_cancel h

end PisotSpec.OrderedResidueSupport

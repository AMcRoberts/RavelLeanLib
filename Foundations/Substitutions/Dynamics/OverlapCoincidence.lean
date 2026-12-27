import Foundations.Substitutions.Dynamics.SplitSlow
import Foundations.Substitutions.Dynamics.TrapOwnership

/-! The overlap formulation on literal substitution words. The finite envelope
contains every placed overlap, and yields one coincidence depth for all returns.

Every statement here is in full generality: the realized overlaps are finite for every Pisot
characteristic polynomial (no irreducibility, any determinant), and the coincidence and decay
layers consume only the acceptance criteria `finite` and `SplitSlow.TrapFree`, which each fork
(`SplitSlow.trapFree_of_moments`, `SplitSlow.no_real_trap_of_det_ne_zero`,
`SplitSlow.no_real_trap_of_deg_one`) produces. -/

namespace PisotSpec.OverlapCoincidence

open Subst ResetBranching OrderedResidueSupport StaggeredReturnFamily
open NonunitReturnSeparation ExposedPairExclusion

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- **The realized overlaps are finite** for every Pisot characteristic polynomial (no
irreducibility, any determinant): the contracted core (`ResetBranching.contracted_data`) bounds every
realized offset. -/
theorem realized_finite (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) :
    {o : Overlap n | σ.RealOverlap β ℓ o}.Finite := by
  classical
  by_cases h : ∃ o, σ.RealOverlap β ℓ o
  · obtain ⟨seed, _⟩ := h
    obtain ⟨I, fI, H, B, B0, bounded, _, proper, _, _⟩ := ResetBranching.contracted_data σ seed.1 pisot lengths
    let L := ∑ a, ℓ a
    have cap (a : Fin n) : ℓ a ≤ L :=
      Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
    let E := {D : Fin n → ℤ | |observedLength ℓ D| ≤ L ∧ ‖H D‖ ≤ 4 * B}
    let V : Set (Fin n × Fin n × (Fin n → ℤ)) := {p | p.2.2 ∈ E}
    have finite : V.Finite :=
      (Set.finite_univ.prod (Set.finite_univ.prod (proper L (4 * B)))).subset
        (fun _ hp => ⟨trivial, trivial, hp⟩)
    refine (finite.image (fun p => (p.1, p.2.1, observedLength ℓ p.2.2))).subset ?_
    intro o real
    obtain ⟨m,a,i,j,r,s,_,_,_,_,_,_,_,offset,overlap⟩ := real
    let w := σ.iter m a
    let D := cut w j - (cut w r - cut w s) - cut w i
    have obs : o.2.2 = observedLength ℓ D := by
      rw [offset]
      simp only [D, length_sub, ← pos_cut, w]
    have small : |observedLength ℓ D| ≤ L := by
      rw [← obs, abs_le]
      exact ⟨(neg_le_neg (cap _)).trans overlap.2.le, overlap.1.le.trans (cap _)⟩
    have hs : ‖H D‖ ≤ 4 * B := by
      simp only [D, map_sub]
      have im := norm_sub_le (H (cut w r)) (H (cut w s))
      have out := norm_sub_le (H (cut w j)) (H (cut w r) - H (cut w s))
      have outer := norm_sub_le (H (cut w j) - (H (cut w r) - H (cut w s))) (H (cut w i))
      linarith [bounded m a r, bounded m a s, bounded m a j, bounded m a i]
    exact ⟨(o.1, o.2.1, D), ⟨small, hs⟩, by simp [← obs]⟩
  · push Not at h
    simp [h]

/-- **Trap freedom forces a coincident descendant of every real overlap**, given only that the
realized overlaps are finite (no Pisot, irreducibility or determinant hypothesis). -/
theorem reaches_coincidence (hb : 0 < β) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ)
    {o : Overlap n} (real : σ.RealOverlap β ℓ o) :
    ∃ c, Descends σ β ℓ o c ∧ coincident c := by
  classical
  by_contra! none
  have actual {a : Overlap n} (h : Descends σ β ℓ o a) : σ.RealOverlap β ℓ a := by
    induction h with
    | refl => exact real
    | tail _ step ih =>
      exact realOverlap_child_realized σ β hb ℓ lengths ih step
  let S := {a : Overlap n | Descends σ β ℓ o a}
  have fin : S.Finite := finite.subset (fun _ ha => actual ha)
  have seed : o ∈ fin.toFinset := fin.mem_toFinset.mpr Relation.ReflTransGen.refl
  refine noTrap fin.toFinset ⟨fun a ha => ?_, fun a ha => none a (fin.mem_toFinset.mp ha),
    fun a ha c hc => fin.mem_toFinset.mpr ((fin.mem_toFinset.mp ha).tail hc)⟩ o seed real
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ov⟩ := actual (fin.mem_toFinset.mp ha)
  exact ov

theorem child_coincident (lengths : σ.LengthVec β ℓ) {o c : Overlap n}
    (same : coincident o) (child : σ.IsChild β ℓ o c) : coincident c := by
  rcases o with ⟨a,b,u⟩
  change a = b ∧ u = 0 at same
  obtain ⟨rfl,rfl⟩ := same
  obtain ⟨j,k,hj,hk,rfl,h⟩ := child
  have ov : pos ℓ (σ.img a) k - pos ℓ (σ.img a) j < ℓ (σ.img a)[j] ∧
      -ℓ (σ.img a)[k] < pos ℓ (σ.img a) k - pos ℓ (σ.img a) j := by
    simpa [IsOverlap] using h
  have jk : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · have e := pos_succ ℓ (σ.img a) j hj
      have m := pos_mono ℓ lengths.1 (σ.img a) (show j+1 ≤ k by omega)
      linarith [ov.1]
    · exact h
    · have e := pos_succ ℓ (σ.img a) k hk
      have m := pos_mono ℓ lengths.1 (σ.img a) (show k+1 ≤ j by omega)
      linarith [ov.2]
  subst k
  simp [coincident]

private theorem real_isOverlap {o : Overlap n} (real : σ.RealOverlap β ℓ o) :
    IsOverlap ℓ o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := real
  exact h

private theorem row_real (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ∀ c ∈ wordIter (σ.trapSub β ℓ) k o, σ.RealOverlap β ℓ c := by
  induction k with
  | zero =>
    intro c hc
    have eq : c = o := by simpa [wordIter] using hc
    exact eq.symm ▸ real
  | succ k ih =>
    intro c hc
    obtain ⟨p,hp,edge⟩ := List.mem_flatMap.mp hc
    have actual := ih p hp
    exact realOverlap_child_realized σ β hb ℓ lengths actual
      (σ.trapSub_mem lengths hb (real_isOverlap actual) edge)

private theorem descendant_mem (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o c : Overlap n}
    (real : σ.RealOverlap β ℓ o) (path : Descends σ β ℓ o c) :
    ∃ k, c ∈ wordIter (σ.trapSub β ℓ) k o := by
  induction path with
  | refl => exact ⟨0,by simp [wordIter]⟩
  | tail _ edge ih =>
    obtain ⟨k, hp⟩ := ih
    have parent := row_real lengths hb real k _ hp
    exact ⟨k+1,List.mem_flatMap.mpr ⟨_,hp,complete_sweep_of_legal_child σ lengths hb
      (real_isOverlap parent) edge⟩⟩

private theorem coin_persists (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (same : coincident o) (k : ℕ) :
    ∃ c ∈ wordIter (σ.trapSub β ℓ) k o, coincident c := by
  induction k with
  | zero => exact ⟨o, by simp [wordIter], same⟩
  | succ k ih =>
    obtain ⟨p,hp,coin⟩ := ih
    have actual := row_real lengths hb real k _ hp
    have ov := real_isOverlap actual
    have mass := σ.trapSub_len lengths hb ov
    have notEmpty : σ.trapSub β ℓ p ≠ [] := by
      intro empty
      rw [empty,List.map_nil,List.sum_nil] at mass
      exact (mul_pos hb (ovLen_pos lengths.1 ov)).ne' mass.symm
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ notEmpty
    exact ⟨c,List.mem_flatMap.mpr ⟨p,hp,hc⟩,
      child_coincident lengths coin (σ.trapSub_mem lengths hb ov hc)⟩

/-- One depth suffices for all placed overlaps, with arbitrary return lengths. -/
theorem uniform_coincidence (hb : 0 < β) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ) :
    ∃ K : ℕ, 0 < K ∧ ∀ o, σ.RealOverlap β ℓ o →
      ∃ c ∈ wordIter (σ.trapSub β ℓ) K o, coincident c := by
  classical
  have reaches (o : Overlap n) (real : σ.RealOverlap β ℓ o) :
      ∃ k, ∃ c ∈ wordIter (σ.trapSub β ℓ) k o, coincident c := by
    obtain ⟨c,path,same⟩ := reaches_coincidence hb lengths finite noTrap real
    obtain ⟨k, hc⟩ := descendant_mem lengths hb real path
    exact ⟨k,c,hc,same⟩
  let A := finite.toFinset
  let first (o : Overlap n) := if h : σ.RealOverlap β ℓ o then (reaches o h).choose else 0
  let K := A.sup first + 1
  refine ⟨K, by dsimp [K]; omega, fun o real => ?_⟩
  have hmem : o ∈ A := finite.mem_toFinset.mpr real
  have le : first o ≤ K := (Finset.le_sup (f := first) hmem).trans (Nat.le_succ _)
  have bound : (reaches o real).choose ≤ K := by simpa [first,real] using le
  obtain ⟨c,hc,coin⟩ := (reaches o real).choose_spec
  have actual := row_real lengths hb real _ _ hc
  obtain ⟨t,ht,same⟩ := coin_persists lengths hb actual coin (K-(reaches o real).choose)
  refine ⟨t, ?_, same⟩
  rw [← Nat.add_sub_of_le bound, wordIter_add]
  exact List.mem_flatMap.mpr ⟨c,hc,ht⟩

/-- `uniform_coincidence` on the actual return words, with `RealOverlap` verified
rather than assumed. Tile `i` of the first copy of `W = σ.iter m root` in `W++y`,
and tile `j` of the copy of `W` in `y++W`, which follows `y = W[r..s)` and is
therefore shifted by the same-type return vector `cut W s - cut W r`, form an
overlap realised in the supertile `W` against the return `W[r] = W[s]` whenever
they overlap at all. These are the windows `i` and `|y|+j` of December's
`no_real_trap`. A pair that meets a `y`-block is shifted by `-cut W r` or by
`ab W`, which is a same-type return only when the corresponding letters agree,
so it is not covered here.

The uniform depth `K` gives SOME coincident descendant of each such overlap. It
does not say that every descendant coincides: the descendants that never coincide
remain, and only their share of the unmatched weight is reduced. -/
theorem return_block_coincidence (hb : 0 < β) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ)
    (m : ℕ) (root : Fin n)
    (r s : Fin (σ.iter m root).length)
    (label : (σ.iter m root)[r.val] = (σ.iter m root)[s.val]) :
    ∃ K : ℕ, 0 < K ∧ ∀ i j : Fin (σ.iter m root).length,
      IsOverlap ℓ ((σ.iter m root)[i.val], (σ.iter m root)[j.val],
        observedLength ℓ (cut (σ.iter m root) j.val +
          (cut (σ.iter m root) s.val - cut (σ.iter m root) r.val)) -
          observedLength ℓ (cut (σ.iter m root) i.val)) →
      σ.RealOverlap β ℓ ((σ.iter m root)[i.val], (σ.iter m root)[j.val],
        observedLength ℓ (cut (σ.iter m root) j.val +
          (cut (σ.iter m root) s.val - cut (σ.iter m root) r.val)) -
          observedLength ℓ (cut (σ.iter m root) i.val)) ∧
      ∃ c ∈ wordIter (σ.trapSub β ℓ) K ((σ.iter m root)[i.val], (σ.iter m root)[j.val],
        observedLength ℓ (cut (σ.iter m root) j.val +
          (cut (σ.iter m root) s.val - cut (σ.iter m root) r.val)) -
          observedLength ℓ (cut (σ.iter m root) i.val)), coincident c := by
  obtain ⟨K, hK, uni⟩ := uniform_coincidence hb lengths finite noTrap
  refine ⟨K, hK, fun i j ov => ?_⟩
  have real : σ.RealOverlap β ℓ ((σ.iter m root)[i.val], (σ.iter m root)[j.val],
      observedLength ℓ (cut (σ.iter m root) j.val +
        (cut (σ.iter m root) s.val - cut (σ.iter m root) r.val)) -
        observedLength ℓ (cut (σ.iter m root) i.val)) := by
    refine ⟨m, root, i.val, j.val, r.val, s.val, i.isLt, j.isLt, r.isLt, s.isLt, label,
      rfl, rfl, ?_, ov⟩
    show observedLength ℓ (cut (σ.iter m root) j.val +
        (cut (σ.iter m root) s.val - cut (σ.iter m root) r.val)) -
        observedLength ℓ (cut (σ.iter m root) i.val) =
      Subst.pos ℓ (σ.iter m root) j.val -
        (Subst.pos ℓ (σ.iter m root) r.val - Subst.pos ℓ (σ.iter m root) s.val) -
        Subst.pos ℓ (σ.iter m root) i.val
    simp only [pos_cut, length_add, length_sub]
    ring
  exact ⟨real, uni _ real⟩

noncomputable def unmatchedWeight (ℓ : Fin n → ℝ) (o : Overlap n) : ℝ := by
  classical
  exact if coincident o then 0 else ovLen ℓ o

noncomputable def unmatchedWidth (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (k : ℕ) (o : Overlap n) : ℝ :=
  ((wordIter (σ.trapSub β ℓ) k o).map (unmatchedWeight ℓ)).sum

private theorem sum_split {A : Type*} (w : List A) (f : A → List A) (g : A → ℝ) :
    ((w.flatMap f).map g).sum = (w.map fun a => ((f a).map g).sum).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.flatMap_cons, ih]

private theorem sum_scale {A : Type*} (w : List A) (f : A → ℝ) (s : ℝ) :
    (w.map fun a => s * f a).sum = s * (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_add]

private theorem row_width (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum = β^k * ovLen ℓ o := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter, sum_split]
    calc
      _ = ((wordIter (σ.trapSub β ℓ) k o).map (fun p => β * ovLen ℓ p)).sum := by
        congr 1
        apply List.map_congr_left
        intro p hp
        exact σ.trapSub_len lengths hb (real_isOverlap (row_real lengths hb real k p hp))
      _ = β * (((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum) := by
        exact sum_scale _ _ _
      _ = β^(k+1) * ovLen ℓ o := by rw [ih, pow_succ']; ring

private theorem row_all_coincident (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (same : coincident o) (k : ℕ) :
    ∀ p ∈ wordIter (σ.trapSub β ℓ) k o, coincident p := by
  induction k with
  | zero =>
    intro p hp
    have eq : p = o := by simpa [wordIter] using hp
    exact eq.symm ▸ same
  | succ k ih =>
    intro p hp
    obtain ⟨a,ha,edge⟩ := List.mem_flatMap.mp hp
    exact child_coincident lengths (ih a ha)
      (σ.trapSub_mem lengths hb (real_isOverlap (row_real lengths hb real k a ha)) edge)

private theorem width_subtract_match (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) {k : ℕ} {t : Overlap n}
    (ht : t ∈ wordIter (σ.trapSub β ℓ) k o) (matchTile : coincident t) :
    unmatchedWidth σ β ℓ k o + ovLen ℓ t ≤ β^k * ovLen ℓ o := by
  classical
  rw [← row_width lengths hb real k]
  have nonneg (c : Overlap n) (hc : c ∈ wordIter (σ.trapSub β ℓ) k o) :
      unmatchedWeight ℓ c ≤ ovLen ℓ c := by
    have hp := (ovLen_pos lengths.1 (real_isOverlap (row_real lengths hb real k c hc))).le
    by_cases h : coincident c <;> simp [unmatchedWeight, h, hp]
  unfold unmatchedWidth
  generalize hW : wordIter (σ.trapSub β ℓ) k o = w at ht nonneg ⊢
  obtain ⟨p,s,rfl⟩ := List.append_of_mem ht
  have left : (p.map (unmatchedWeight ℓ)).sum ≤ (p.map (ovLen ℓ)).sum :=
    List.sum_le_sum (fun c hc => nonneg c (List.mem_append_left _ hc))
  have right : (s.map (unmatchedWeight ℓ)).sum ≤ (s.map (ovLen ℓ)).sum :=
    List.sum_le_sum (fun c hc => nonneg c (List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,unmatchedWeight,
    if_pos matchTile,zero_add]
  linarith only [left, right]

/-- Geometric decay of the unmatched proportion in a complete inflated row.
The constants work for every literal same-label return. The only condition on `β` is that no letter is
erased (`0 < β`); expansion is not needed. -/
theorem unmatched_decay (hb : 0 < β) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : SplitSlow.TrapFree σ β ℓ) :
    ∃ (K : ℕ) (θ : ℝ), 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ o, σ.RealOverlap β ℓ o → ∀ j : ℕ,
        unmatchedWidth σ β ℓ (j*K) o ≤ θ^j * (β^(j*K) * ovLen ℓ o) := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with none | ⟨⟨a₀⟩⟩
  · exact ⟨1, 0, one_pos, le_rfl, zero_lt_one, fun o => isEmptyElim o.1⟩
  have one_le := lengths.one_le_of_pos hb a₀
  obtain ⟨K,hK,hit⟩ := uniform_coincidence hb lengths finite noTrap
  by_cases hs : ∃ a, σ.RealOverlap β ℓ a
  · let F := finite.toFinset
    have mem (a : Overlap n) : a ∈ F ↔ σ.RealOverlap β ℓ a :=
      finite.mem_toFinset
    obtain ⟨a,ha⟩ := hs
    have nz : F.Nonempty := ⟨a,(mem a).mpr ha⟩
    obtain ⟨small, hsmall, lower⟩ := Finset.exists_min_image F (ovLen ℓ) nz
    obtain ⟨large, hlarge, upper⟩ := Finset.exists_max_image F (ovLen ℓ) nz
    have positive (p : Overlap n) (hp : p ∈ F) : 0 < ovLen ℓ p :=
      ovLen_pos lengths.1 (real_isOverlap ((mem p).mp hp))
    let δ := ovLen ℓ small / (β^K * ovLen ℓ large)
    have denom : 0 < β^K * ovLen ℓ large := mul_pos (pow_pos hb _) (positive _ hlarge)
    have δpos : 0 < δ := div_pos (positive _ hsmall) denom
    have δle : δ ≤ 1 := by
      apply (div_le_one denom).mpr
      exact (upper _ hsmall).trans (le_mul_of_one_le_left (positive _ hlarge).le
        (one_le_pow₀ one_le))
    let θ := 1-δ
    have θ0 : 0 ≤ θ := sub_nonneg.mpr δle
    have θ1 : θ < 1 := sub_lt_self 1 δpos
    have block (p : Overlap n) (real : σ.RealOverlap β ℓ p) :
        unmatchedWidth σ β ℓ K p ≤ (θ * β^K) * unmatchedWeight ℓ p := by
      by_cases same : coincident p
      · unfold unmatchedWidth
        rw [show unmatchedWeight ℓ p = 0 by simp [unmatchedWeight, same], mul_zero]
        have z : ((wordIter (σ.trapSub β ℓ) K p).map (unmatchedWeight ℓ)).sum = 0 := by
          have rows := row_all_coincident lengths hb real same K
          rw [List.map_congr_left (g := fun _ => (0 : ℝ))
            (fun t ht => by simp [unmatchedWeight, rows t ht])]
          simp
        exact z.le
      · obtain ⟨t,ht,coin⟩ := hit p real
        have tReal := row_real lengths hb real K t ht
        have removed := width_subtract_match lengths hb real ht coin
        have enough : δ * (β^K * ovLen ℓ p) ≤ ovLen ℓ t := by
          calc
            _ ≤ δ * (β^K * ovLen ℓ large) := by gcongr; exact upper _ ((mem p).mpr real)
            _ = ovLen ℓ small := div_mul_cancel₀ _ denom.ne'
            _ ≤ _ := lower _ ((mem t).mpr tReal)
        rw [unmatchedWeight, if_neg same]
        dsimp only [θ]
        linear_combination removed + enough
    refine ⟨K,θ,hK,θ0,θ1,fun o real j => ?_⟩
    have step (r : ℕ) : unmatchedWidth σ β ℓ (r+K) o ≤
        (θ * β^K) * unmatchedWidth σ β ℓ r o := by
      unfold unmatchedWidth
      rw [wordIter_add, sum_split]
      calc
        _ ≤ ((wordIter (σ.trapSub β ℓ) r o).map
            (fun p => (θ*β^K) * unmatchedWeight ℓ p)).sum := by
          exact List.sum_le_sum fun p hp => block p (row_real lengths hb real r p hp)
        _ = _ := sum_scale _ _ _
    induction j with
    | zero =>
      simp only [zero_mul,pow_zero,one_mul,unmatchedWidth,wordIter,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero]
      have hp := (ovLen_pos lengths.1 (real_isOverlap real)).le
      by_cases h : coincident o <;> simp [unmatchedWeight,h,hp]
    | succ j ih =>
      rw [Nat.succ_mul]
      calc
        _ ≤ (θ*β^K)*unmatchedWidth σ β ℓ (j*K) o := step _
        _ ≤ (θ*β^K)*(θ^j*(β^(j*K)*ovLen ℓ o)) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg θ0 (pow_nonneg hb.le _))
        _ = θ^(j+1)*(β^(j*K+K)*ovLen ℓ o) := by rw [pow_succ',pow_add]; ring
  · exact ⟨K,0,hK,le_rfl,zero_lt_one,fun o h => (hs ⟨o,h⟩).elim⟩

end PisotSpec.OverlapCoincidence

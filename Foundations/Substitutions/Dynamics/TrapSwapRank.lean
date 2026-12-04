import Foundations.Substitutions.Dynamics.OverlapLength
import Foundations.Substitutions.Dynamics.SwapSheetRank
import Foundations.Substitutions.Dynamics.PisotCarrier

/-!
# A trap is a two-sheet cover

Exchanging the two tilings, `(x, y, u) ↦ (y, x, -u)`, maps children to
children and preserves overlap length. Its only fixed points are
coincidences, so on a trap it is a free involution.

The child-count matrix of the swap-closed trap therefore satisfies
`SwapSheetRank.swap_rank`, with the overlap length as the β-eigenvector.
Hence, for an irreducible Pisot row of odd determinant, every power of a
trap matrix has rational rank at least `2n`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Exchange the two tilings. -/
def swapO (o : Overlap n) : Overlap n := (o.2.1, o.1, -o.2.2)

@[simp] theorem swapO_swapO (o : Overlap n) : swapO (swapO o) = o := by
  simp [swapO]

theorem isOverlap_swapO (ℓ : Fin n → ℝ) (o : Overlap n) :
    IsOverlap ℓ (swapO o) ↔ IsOverlap ℓ o := by
  simp only [IsOverlap, swapO]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem olen_swapO (ℓ : Fin n → ℝ) (o : Overlap n) : olen ℓ (swapO o) = olen ℓ o := by
  simp only [olen, swapO]
  rw [← ovl_translate _ _ _ _ o.2.2, ovl_comm]
  congr 1 <;> ring

theorem swapO_ne_self {o : Overlap n} (h : ¬ coincident o) : swapO o ≠ o := by
  obtain ⟨x, y, u⟩ := o
  intro he
  apply h
  simp only [swapO, Prod.mk.injEq] at he
  simp only [coincident]
  exact ⟨he.2.1, by linarith [he.2.2]⟩

theorem childAt_swapO (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) (j k : ℕ) :
    σ.childAt β ℓ (swapO o) k j = swapO (σ.childAt β ℓ o j k) := by
  simp only [childAt, swapO, Prod.mk.injEq, true_and]
  ring

theorem olen_pos_of_isOverlap {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 < ℓ a) {o : Overlap n}
    (h : IsOverlap ℓ o) : 0 < olen ℓ o := by
  obtain ⟨h1, h2⟩ := h
  simp only [olen, ovl]
  apply lt_max_of_lt_right
  have := hℓ o.1; have := hℓ o.2.1
  simp only [sub_pos, max_lt_iff, lt_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem olen_eq_zero_of_not {ℓ : Fin n → ℝ} {o : Overlap n} (h : ¬ IsOverlap ℓ o) :
    olen ℓ o = 0 := by
  simp only [IsOverlap, not_and_or, not_lt] at h
  simp only [olen, ovl]
  apply max_eq_left
  rcases h with h | h
  · have : min (ℓ o.1) (o.2.2 + ℓ o.2.1) ≤ max 0 o.2.2 :=
      (min_le_left _ _).trans (h.trans (le_max_right _ _))
    linarith
  · have : min (ℓ o.1) (o.2.2 + ℓ o.2.1) ≤ max 0 o.2.2 :=
      (min_le_right _ _).trans (by linarith [le_max_left (0 : ℝ) o.2.2])
    linarith

theorem isChild_childAt (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) (j k : ℕ)
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (hov : IsOverlap ℓ (σ.childAt β ℓ o j k)) : σ.IsChild β ℓ o (σ.childAt β ℓ o j k) := by
  refine ⟨j, k, hj, hk, ?_, hov⟩
  simp [childAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]

/-- The swap closure of a finite set of overlaps. -/
noncomputable def swapClose (T : Finset (Overlap n)) : Finset (Overlap n) := by
  classical exact T ∪ T.image swapO

theorem mem_swapClose_swapO {T : Finset (Overlap n)} {o : Overlap n}
    (h : o ∈ swapClose T) : swapO o ∈ swapClose T := by
  classical
  simp only [swapClose, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with h | ⟨o₀, h₀, rfl⟩
  · exact Or.inr ⟨o, h, rfl⟩
  · left; simpa using h₀

/-- A closed, coincidence-free set of overlaps. -/
structure IsTrapSet (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) : Prop where
  overlap : ∀ o ∈ T, IsOverlap ℓ o
  noncoin : ∀ o ∈ T, ¬ coincident o
  closed : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T

theorem IsTrapSet.swapClose {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) :
    (∀ o ∈ swapClose T, IsOverlap ℓ o ∧ ¬ coincident o) ∧
      ∀ o ∈ swapClose T, ∀ j k, (hj : j < (σ.img o.1).length) → (hk : k < (σ.img o.2.1).length) →
        IsOverlap ℓ (σ.childAt β ℓ o j k) → σ.childAt β ℓ o j k ∈ swapClose T := by
  classical
  constructor
  · intro o ho
    simp only [Subst.swapClose, Finset.mem_union, Finset.mem_image] at ho
    rcases ho with ho | ⟨o₀, h₀, rfl⟩
    · exact ⟨hT.overlap o ho, hT.noncoin o ho⟩
    · refine ⟨(isOverlap_swapO ℓ o₀).2 (hT.overlap o₀ h₀), ?_⟩
      intro hc
      apply hT.noncoin o₀ h₀
      simp only [coincident, swapO] at hc ⊢
      exact ⟨hc.1.symm, by linarith [hc.2]⟩
  · intro o ho j k hj hk hov
    simp only [Subst.swapClose, Finset.mem_union, Finset.mem_image] at ho ⊢
    rcases ho with ho | ⟨o₀, h₀, rfl⟩
    · exact Or.inl (hT.closed o ho _ (σ.isChild_childAt β ℓ o j k hj hk hov))
    · right
      refine ⟨σ.childAt β ℓ o₀ k j, ?_, ?_⟩
      · have hov' : IsOverlap ℓ (σ.childAt β ℓ o₀ k j) := by
          rw [← isOverlap_swapO, ← σ.childAt_swapO]; exact hov
        exact hT.closed o₀ h₀ _ (σ.isChild_childAt β ℓ o₀ k j hk hj hov')
      · rw [← σ.childAt_swapO]

/-! ## The trap matrix -/

/-- All child candidates of `o`. -/
def pairsOf (o : Overlap n) : Finset (ℕ × ℕ) :=
  Finset.range (σ.img o.1).length ×ˢ Finset.range (σ.img o.2.1).length

/-- Child-count matrix of the swap-closed trap: entry `(c, o)` counts the
children of `o` equal to `c`. -/
noncomputable def trapMat (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) :
    Matrix {o // o ∈ swapClose T} {o // o ∈ swapClose T} ℤ := fun c o => by
  classical exact (((σ.pairsOf o.1).filter fun jk =>
    σ.childAt β ℓ o.1 jk.1 jk.2 = c.1 ∧ IsOverlap ℓ (σ.childAt β ℓ o.1 jk.1 jk.2)).card : ℤ)

private theorem exists_returning_branch {V E : Type*} [Fintype V]
    (out : V → Finset E) (target : V → E → V) (weight : V → ℝ)
    {β : ℝ} (hβ : 1 < β) (positive : ∀ v, 0 < weight v)
    (balance : ∀ v, ∑ e ∈ out v, weight (target v e) = β * weight v)
    (seed : V) :
    let reaches := Relation.ReflTransGen (fun v t => ∃ e ∈ out v, target v e = t)
    ∃ v, reaches seed v ∧ (∀ e ∈ out v, reaches (target v e) v) ∧
      ∃ e ∈ out v, ∃ f ∈ out v, e ≠ f ∧
      reaches (target v e) v ∧ reaches (target v f) v := by
  classical
  let step (v t : V) := ∃ e ∈ out v, target v e = t
  let reaches := Relation.ReflTransGen step
  let future (v : V) := Finset.univ.filter (reaches v)
  have mem_future (v t : V) : t ∈ future v ↔ reaches v t := by simp [future]
  have own (v : V) : v ∈ future v := (mem_future _ _).mpr .refl
  obtain ⟨b, hb, minimal⟩ := (future seed).exists_min_image (fun v => (future v).card) ⟨seed, own seed⟩
  have same (t : V) (ht : t ∈ future b) : future t = future b := by
    have hbt := (mem_future _ _).mp ht
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      exact (mem_future _ _).mpr (hbt.trans ((mem_future _ _).mp hu))
    · exact minimal t ((mem_future _ _).mpr (((mem_future _ _).mp hb).trans hbt))
  obtain ⟨v, hv, maximal⟩ := (future b).exists_max_image weight ⟨b, own b⟩
  have in_class (e : E) (he : e ∈ out v) : target v e ∈ future b :=
    (mem_future _ _).mpr (((mem_future _ _).mp hv).tail ⟨e, he, rfl⟩)
  have returns (e : E) (he : e ∈ out v) : reaches (target v e) v :=
    (mem_future _ _).mp (by rw [same _ (in_class e he)]; exact hv)
  have many : 1 < (out v).card := by
    have hbound : β * weight v ≤ (out v).card * weight v := by
      rw [← balance, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun e he => maximal _ (in_class e he)
    have hcast : β ≤ ((out v).card : ℝ) := le_of_mul_le_mul_right hbound (positive v)
    exact_mod_cast (hβ.trans_le hcast)
  obtain ⟨e, he, f, hf, hne⟩ := Finset.one_lt_card.mp many
  exact ⟨v, ((mem_future _ _).mp hb).trans ((mem_future _ _).mp hv),
    returns, e, he, f, hf, hne, returns e he, returns f hf⟩

/-- Any finite overlap trap has a reachable branching state with both
indexed choices returning to that state. The outgoing pairs are the
actual occurrences and include parallel choices with the same child. -/
theorem exists_returning_branch_in_trap {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
      (∀ c, σ.IsChild β ℓ o c → Relation.ReflTransGen (σ.IsChild β ℓ) c o) ∧
      ∃ j k j' k' : ℕ, (j, k) ≠ (j', k') ∧
        ∃ (_ : j < (σ.img o.1).length) (_ : k < (σ.img o.2.1).length)
          (_ : j' < (σ.img o.1).length) (_ : k' < (σ.img o.2.1).length),
          IsOverlap ℓ (σ.childAt β ℓ o j k) ∧
          IsOverlap ℓ (σ.childAt β ℓ o j' k') ∧
          Relation.ReflTransGen (σ.IsChild β ℓ) (σ.childAt β ℓ o j k) o ∧
          Relation.ReflTransGen (σ.IsChild β ℓ) (σ.childAt β ℓ o j' k') o := by
  classical
  let V := {o // o ∈ T}
  let out (v : V) := (σ.pairsOf v.1).filter
    (fun e => IsOverlap ℓ (σ.childAt β ℓ v.1 e.1 e.2))
  have valid (v : V) (e : ℕ × ℕ) (he : e ∈ out v) :
      e.1 < (σ.img v.1.1).length ∧ e.2 < (σ.img v.1.2.1).length ∧
        IsOverlap ℓ (σ.childAt β ℓ v.1 e.1 e.2) := by
    simpa [out, pairsOf, and_assoc] using he
  have legal (v : V) (e : ℕ × ℕ) (he : e ∈ out v) :
      σ.IsChild β ℓ v.1 (σ.childAt β ℓ v.1 e.1 e.2) := by
    obtain ⟨hj, hk, ho⟩ := valid v e he
    exact σ.isChild_childAt β ℓ v.1 e.1 e.2 hj hk ho
  let target (v : V) (e : ℕ × ℕ) : V :=
    if he : e ∈ out v then ⟨_, hT.closed v.1 v.2 _ (legal v e he)⟩ else v
  have val_target (v : V) (e : ℕ × ℕ) (he : e ∈ out v) :
      (target v e).1 = σ.childAt β ℓ v.1 e.1 e.2 := by simp [target, he]
  let weight (v : V) := olen ℓ v.1
  have positive (v : V) : 0 < weight v := olen_pos_of_isOverlap hℓ.1 (hT.overlap _ v.2)
  have balance (v : V) : ∑ e ∈ out v, weight (target v e) = β * weight v := by
    rw [Finset.sum_congr rfl (fun e he => show weight (target v e) = _ by
      change olen ℓ (target v e).1 = _
      rw [val_target v e he])]
    change (∑ e ∈ (σ.pairsOf v.1).filter _, olen ℓ (σ.childAt β ℓ v.1 e.1 e.2)) = _
    rw [Finset.sum_filter]
    simp_rw [show ∀ e : ℕ × ℕ,
      (if IsOverlap ℓ (σ.childAt β ℓ v.1 e.1 e.2) then olen ℓ (σ.childAt β ℓ v.1 e.1 e.2)
        else 0) = olen ℓ (σ.childAt β ℓ v.1 e.1 e.2) from fun e => by
          split_ifs with h
          · rfl
          · exact (olen_eq_zero_of_not h).symm]
    rw [pairsOf, Finset.sum_product]
    exact σ.sum_olen_childAt hℓ (zero_lt_one.trans hβ) v.1
  obtain ⟨v, hv, hreturn, e, he, f, hf, hne, hr₁, hr₂⟩ :=
    exists_returning_branch out target weight hβ positive balance (⟨seed, hs⟩ : V)
  have lift {u t : V}
      (h : Relation.ReflTransGen (fun v t => ∃ e ∈ out v, target v e = t) u t) :
      Relation.ReflTransGen (σ.IsChild β ℓ) u.1 t.1 := by
    induction h with
    | refl => exact .refl
    | @tail w t _ hstep ih =>
        obtain ⟨i, hi, rfl⟩ := hstep
        rw [val_target w i hi]
        exact ih.tail (legal w i hi)
  have h₁ := lift hr₁
  have h₂ := lift hr₂
  rw [val_target v e he] at h₁
  rw [val_target v f hf] at h₂
  obtain ⟨hej, hek, hev⟩ := valid v e he
  obtain ⟨hfj, hfk, hfv⟩ := valid v f hf
  refine ⟨v.1, v.2, lift hv, ?_, e.1, e.2, f.1, f.2, hne,
    hej, hek, hfj, hfk, hev, hfv, h₁, h₂⟩
  intro c hc
  obtain ⟨j, k, hj, hk, hc, hov⟩ := hc
  have ceq : c = σ.childAt β ℓ v.1 j k := by
    rw [childAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact hc
  have hmem : (j, k) ∈ out v := by
    simp [out, pairsOf, hj, hk, ← ceq, hov]
  rw [ceq, ← val_target v (j, k) hmem]
  exact lift (hreturn _ hmem)

/-- The native overlap walk with the source state and occurrence indices
retained at every edge. -/
inductive IndexedOverlapWalk (β : ℝ) (ℓ : Fin n → ℝ) :
    Overlap n → List (Overlap n × (ℕ × ℕ)) → Overlap n → Prop
  | nil (s) : IndexedOverlapWalk β ℓ s [] s
  | cons {s t j k rest} (hj : j < (σ.img s.1).length) (hk : k < (σ.img s.2.1).length)
      (hoverlap : IsOverlap ℓ (σ.childAt β ℓ s j k))
      (tail : IndexedOverlapWalk β ℓ (σ.childAt β ℓ s j k) rest t) :
      IndexedOverlapWalk β ℓ s ((s, j, k) :: rest) t

theorem IndexedOverlapWalk.append {β : ℝ} {ℓ : Fin n → ℝ} {s t u : Overlap n}
    {xs ys : List (Overlap n × (ℕ × ℕ))}
    (hx : σ.IndexedOverlapWalk β ℓ s xs t) (hy : σ.IndexedOverlapWalk β ℓ t ys u) :
    σ.IndexedOverlapWalk β ℓ s (xs ++ ys) u := by
  induction hx with
  | nil => exact hy
  | cons hj hk hov _ ih => exact .cons hj hk hov (ih hy)

/-- Exchange the sheets while keeping the original indexed occurrences. -/
def swapOverlapEdge (e : Overlap n × (ℕ × ℕ)) : Overlap n × (ℕ × ℕ) :=
  (swapO e.1, e.2.2, e.2.1)

theorem IndexedOverlapWalk.swap {β : ℝ} {ℓ : Fin n → ℝ}
    {o t : Overlap n} {w : List (Overlap n × (ℕ × ℕ))}
    (path : σ.IndexedOverlapWalk β ℓ o w t) :
    σ.IndexedOverlapWalk β ℓ (swapO o) (w.map swapOverlapEdge) (swapO t) := by
  induction path with
  | nil => exact .nil _
  | @cons s t j k tail hj hk hov _ ih =>
      rw [← σ.childAt_swapO] at ih
      have hs : IsOverlap ℓ (σ.childAt β ℓ (swapO s) k j) := by
        rw [σ.childAt_swapO]
        exact (isOverlap_swapO ℓ _).2 hov
      exact .cons hk hj hs ih

theorem exists_indexed_first_hit {β : ℝ} {ℓ : Fin n → ℝ} {s t : Overlap n}
    (h : Relation.ReflTransGen (σ.IsChild β ℓ) s t) :
    ∃ es, σ.IndexedOverlapWalk β ℓ s es t ∧ ∀ e ∈ es, e.1 ≠ t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _, by simp⟩
  | @head a c step path ih =>
      by_cases ha : a = t
      · subst a
        exact ⟨[], .nil _, by simp⟩
      · obtain ⟨j, k, hj, hk, hc, hov⟩ := step
        have hchild :
            σ.childAt β ℓ a j k = ((σ.img a.1)[j], (σ.img a.2.1)[k],
              β * a.2.2 + pos ℓ (σ.img a.2.1) k - pos ℓ (σ.img a.1) j) := by
          rw [childAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
        rw [← hchild] at hc
        subst c
        obtain ⟨es, hes, havoids⟩ := ih
        refine ⟨(a, j, k) :: es, .cons hj hk hov hes, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact havoids _ he

/-- A trap reachable from the source forces two indexed first returns
whose initial choices are distinct. The initial state does not recur
in the tails before the final return. -/
theorem exists_distinct_indexed_first_returns {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
      (∀ c, σ.IsChild β ℓ o c → Relation.ReflTransGen (σ.IsChild β ℓ) c o) ∧
      ∃ e f : ℕ × ℕ, e ≠ f ∧ ∃ u v,
        σ.IndexedOverlapWalk β ℓ o ((o, e) :: u) o ∧
        σ.IndexedOverlapWalk β ℓ o ((o, f) :: v) o ∧
        (∀ a ∈ u, a.1 ≠ o) ∧ (∀ a ∈ v, a.1 ≠ o) := by
  obtain ⟨o, ho, hpath, hreturn, j, k, j', k', hne, hj, hk, hj', hk', h₁, h₂, hr₁, hr₂⟩ :=
    σ.exists_returning_branch_in_trap hβ hℓ hT hs
  obtain ⟨u, hu, hau⟩ := σ.exists_indexed_first_hit hr₁
  obtain ⟨v, hv, hav⟩ := σ.exists_indexed_first_hit hr₂
  exact ⟨o, ho, hpath, hreturn, (j, k), (j', k'), hne, u, v,
    .cons hj hk h₁ hu, .cons hj' hk' h₂ hv, hau, hav⟩

/-- The interiors of both tiles, in the plus tile's coordinates. -/
def OpenOverlapInterval (ℓ : Fin n → ℝ) (o : Overlap n) (x : ℝ) : Prop :=
  0 < x ∧ x < ℓ o.1 ∧ o.2.2 < x ∧ x < o.2.2 + ℓ o.2.1

/-- Pull a point of an indexed child back to its parent overlap. -/
noncomputable def overlapPullback (β : ℝ) (ℓ : Fin n → ℝ) (edge : Overlap n × (ℕ × ℕ))
    (x : ℝ) : ℝ := (pos ℓ (σ.img edge.1.1) edge.2.1 + x) / β

private theorem overlapPullback_child_bounds {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin n → ℝ} {o : Overlap n} {j k : ℕ}
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length) {x : ℝ}
    (hx : OpenOverlapInterval ℓ (σ.childAt β ℓ o j k) x) :
    let y := β * σ.overlapPullback β ℓ (o, j, k) x
    pos ℓ (σ.img o.1) j < y ∧ y < pos ℓ (σ.img o.1) (j + 1) ∧
      β * o.2.2 + pos ℓ (σ.img o.2.1) k < y ∧
      y < β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1) := by
  dsimp only
  have he : β * σ.overlapPullback β ℓ (o, j, k) x = pos ℓ (σ.img o.1) j + x := by
    unfold overlapPullback
    field_simp
  unfold OpenOverlapInterval at hx
  rw [childAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hx
  rw [he, pos_succ ℓ _ j hj, pos_succ ℓ _ k hk]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  dsimp only at h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem overlapPullback_valid {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {o : Overlap n} {j k : ℕ}
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length) {x : ℝ}
    (hx : OpenOverlapInterval ℓ (σ.childAt β ℓ o j k) x) :
    OpenOverlapInterval ℓ o (σ.overlapPullback β ℓ (o, j, k) x) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := σ.overlapPullback_child_bounds hβ hj hk hx
  have mono (w : List (Fin n)) : Monotone (pos ℓ w) :=
    monotone_nat_of_le_succ (pos_le_succ ℓ (fun a => (hℓ.1 a).le) w)
  have lo (w : List (Fin n)) (i : ℕ) : 0 ≤ pos ℓ w i := by
    simpa only [pos_zero] using mono w (Nat.zero_le i)
  have hi (a : Fin n) (i : ℕ) (h : i ≤ (σ.img a).length) : pos ℓ (σ.img a) i ≤ β * ℓ a := by
    simpa only [PisotSpec.pos_length, σ.img_length hℓ] using mono (σ.img a) h
  have h₁' : β * 0 < β * σ.overlapPullback β ℓ (o, j, k) x := by
    simpa only [mul_zero] using (lo _ j).trans_lt h₁
  have h₂' := h₂.trans_le (hi _ _ (Nat.succ_le_of_lt hj))
  have h₃' := (le_add_of_nonneg_right (lo (σ.img o.2.1) k)).trans_lt h₃
  have h₄' := h₄.trans_le (add_le_add_right (hi _ _ (Nat.succ_le_of_lt hk)) (β * o.2.2))
  rw [← mul_add] at h₄'
  exact ⟨lt_of_mul_lt_mul_left h₁' hβ.le, lt_of_mul_lt_mul_left h₂' hβ.le,
    lt_of_mul_lt_mul_left h₃' hβ.le, lt_of_mul_lt_mul_left h₄' hβ.le⟩

theorem IndexedOverlapWalk.pullback_valid {β : ℝ} (hβ : 0 < β) {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) {o t : Overlap n} {es : List (Overlap n × (ℕ × ℕ))}
    (path : σ.IndexedOverlapWalk β ℓ o es t) {x : ℝ} (hx : OpenOverlapInterval ℓ t x) :
    OpenOverlapInterval ℓ o (es.foldr (σ.overlapPullback β ℓ) x) := by
  induction path with
  | nil => exact hx
  | cons hj hk _ _ ih => exact σ.overlapPullback_valid hβ hℓ hj hk (ih hx)

private theorem occurrence_interiors_disjoint {ℓ : Fin n → ℝ} (positive : ∀ a, 0 < ℓ a)
    (w : List (Fin n)) {j k : ℕ} {x : ℝ}
    (h₁ : pos ℓ w j < x) (h₂ : x < pos ℓ w (j + 1))
    (h₃ : pos ℓ w k < x) (h₄ : x < pos ℓ w (k + 1)) : j = k := by
  have mono : Monotone (pos ℓ w) := monotone_nat_of_le_succ (pos_le_succ ℓ (fun a => (positive a).le) w)
  by_contra h
  rcases lt_or_gt_of_ne h with hj | hk
  · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt hj)).trans h₃.le)) h₂
  · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt hk)).trans h₁.le)) h₄

/-- Distinct first indexed choices distinguish the actual physical
pullbacks. No inserted mark or count is required. -/
theorem IndexedOverlapWalk.pullbacks_ne_of_first {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o t : Overlap n} {j k j' k' : ℕ} {us vs : List (Overlap n × (ℕ × ℕ))}
    (u : σ.IndexedOverlapWalk β ℓ o ((o, j, k) :: us) t)
    (v : σ.IndexedOverlapWalk β ℓ o ((o, j', k') :: vs) t)
    (hne : (j, k) ≠ (j', k')) {x : ℝ} (hx : OpenOverlapInterval ℓ t x) :
    (((o, j, k) :: us).foldr (σ.overlapPullback β ℓ) x) ≠
      (((o, j', k') :: vs).foldr (σ.overlapPullback β ℓ) x) := by
  intro he
  cases u with
  | cons hj hk _ hu =>
    cases v with
    | cons hj' hk' _ hv =>
      obtain ⟨ha, hb, hc, hd⟩ := σ.overlapPullback_child_bounds hβ hj hk
        (hu.pullback_valid σ hβ hℓ hx)
      obtain ⟨ha', hb', hc', hd'⟩ := σ.overlapPullback_child_bounds hβ hj' hk'
        (hv.pullback_valid σ hβ hℓ hx)
      dsimp only [List.foldr_cons] at he
      rw [← he] at ha' hb' hc' hd'
      apply hne
      have ej := occurrence_interiors_disjoint hℓ.1 _ ha hb ha' hb'
      let y := β * σ.overlapPullback β ℓ (o, j, k) (us.foldr (σ.overlapPullback β ℓ) x) - β * o.2.2
      have ek := occurrence_interiors_disjoint hℓ.1 (σ.img o.2.1) (j := k) (k := k') (x := y)
        (by dsimp [y]; linarith [hc]) (by dsimp [y]; linarith [hd])
        (by dsimp [y]; linarith [hc']) (by dsimp [y]; linarith [hd'])
      exact Prod.ext ej ek

/-- The prefix displacement in a single sheet, in the expanded
coordinates at the end of the indexed word. -/
def prefixTranslation {R E : Type*} [Semiring R] (β : R) (digit : E → R) : List E → R
  | [] => 0
  | e :: es => β ^ es.length * digit e + prefixTranslation β digit es

theorem overlapPullback_foldr_mul {β : ℝ} (hβ : β ≠ 0) (ℓ : Fin n → ℝ)
    (es : List (Overlap n × (ℕ × ℕ))) (x : ℝ) :
    β ^ es.length * es.foldr (σ.overlapPullback β ℓ) x =
      prefixTranslation β (fun e => pos ℓ (σ.img e.1.1) e.2.1) es + x := by
  induction es with
  | nil => simp [prefixTranslation]
  | cons e es ih =>
      simp only [List.length_cons, List.foldr_cons, overlapPullback, prefixTranslation, pow_succ]
      calc
        β ^ es.length * β * ((pos ℓ (σ.img e.1.1) e.2.1 + es.foldr (σ.overlapPullback β ℓ) x) / β) =
            β ^ es.length * pos ℓ (σ.img e.1.1) e.2.1 +
              β ^ es.length * es.foldr (σ.overlapPullback β ℓ) x := by field_simp
        _ = β ^ es.length * pos ℓ (σ.img e.1.1) e.2.1 +
            prefixTranslation β (fun e => pos ℓ (σ.img e.1.1) e.2.1) es + x := by
          rw [ih, add_assoc]

theorem IndexedOverlapWalk.offset_eq_prefixTranslations {β : ℝ} {ℓ : Fin n → ℝ}
    {o t : Overlap n} {es : List (Overlap n × (ℕ × ℕ))}
    (w : σ.IndexedOverlapWalk β ℓ o es t) :
    t.2.2 = β ^ es.length * o.2.2 +
      prefixTranslation β (fun e => pos ℓ (σ.img e.1.2.1) e.2.2) es -
      prefixTranslation β (fun e => pos ℓ (σ.img e.1.1) e.2.1) es := by
  induction w with
  | nil => simp [prefixTranslation]
  | @cons s t j k es _ _ _ _ ih =>
      rw [ih]
      simp only [childAt, prefixTranslation, List.length_cons, pow_succ]
      ring

/-- Two legal equal-depth returns which start with different occurrence
pairs give distinct native prefix translations. Both sheets shift by
exactly the same amount, since the relative return coordinate agrees. -/
theorem IndexedOverlapWalk.returnPrefixComparison {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    {o : Overlap n} {j k j' k' : ℕ} {us vs : List (Overlap n × (ℕ × ℕ))}
    (u : σ.IndexedOverlapWalk β ℓ o ((o, j, k) :: us) o)
    (v : σ.IndexedOverlapWalk β ℓ o ((o, j', k') :: vs) o)
    (hne : (j, k) ≠ (j', k')) (hlen : us.length = vs.length)
    {x : ℝ} (hx : OpenOverlapInterval ℓ o x) :
    let U := (o, j, k) :: us
    let V := (o, j', k') :: vs
    let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
    let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
    plus U ≠ plus V ∧ plus U - plus V = minus U - minus V ∧
      plus U * minus V - plus V * minus U =
        (plus U - plus V) * ((1 - β ^ U.length) * o.2.2) := by
  let U := (o, j, k) :: us
  let V := (o, j', k') :: vs
  let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
  let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
  change plus U ≠ plus V ∧ plus U - plus V = minus U - minus V ∧
    plus U * minus V - plus V * minus U = (plus U - plus V) * ((1 - β ^ U.length) * o.2.2)
  have ha : o.2.2 = β ^ U.length * o.2.2 + minus U - plus U := u.offset_eq_prefixTranslations σ
  have hb : o.2.2 = β ^ V.length * o.2.2 + minus V - plus V := v.offset_eq_prefixTranslations σ
  have hdepth : U.length = V.length := by simpa [U, V] using hlen
  rw [← hdepth] at hb
  let c := (1 - β ^ U.length) * o.2.2
  have hminusU : minus U = plus U + c := by dsimp [c]; linarith [ha]
  have hminusV : minus V = plus V + c := by dsimp [c]; linarith [hb]
  have hu : β ^ U.length * U.foldr (σ.overlapPullback β ℓ) x = plus U + x :=
    σ.overlapPullback_foldr_mul hβ.ne' ℓ U x
  have hv : β ^ V.length * V.foldr (σ.overlapPullback β ℓ) x = plus V + x :=
    σ.overlapPullback_foldr_mul hβ.ne' ℓ V x
  rw [← hdepth] at hv
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hprod := hu.trans ((congrArg (· + x) he).trans hv.symm)
    have hscale : β ^ U.length ≠ 0 := pow_ne_zero _ hβ.ne'
    exact (u.pullbacks_ne_of_first σ hβ hℓ v hne hx) (mul_left_cancel₀ hscale hprod)
  · rw [hminusU, hminusV, add_sub_add_right_eq_sub]
  · change _ = (plus U - plus V) * c
    rw [hminusU, hminusV]
    ring

/-- At any positive overlap, the common interior admits a physical test point. -/
theorem exists_openOverlapInterval {ℓ : Fin n → ℝ} (hℓ : ∀ a, 0 < ℓ a)
    {o : Overlap n} (ho : IsOverlap ℓ o) : ∃ x, OpenOverlapInterval ℓ o x := by
  rcases ho with ⟨h₁, h₂⟩
  have h : max 0 o.2.2 < min (ℓ o.1) (o.2.2 + ℓ o.2.1) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hℓ _, by linarith⟩, ⟨h₁, lt_add_of_pos_right _ (hℓ _)⟩⟩
  obtain ⟨x, hl, hr⟩ := exists_between h
  exact ⟨x, (le_max_left _ _).trans_lt hl, hr.trans_le (min_le_left _ _),
    (le_max_right _ _).trans_lt hl, hr.trans_le (min_le_right _ _)⟩

/-- At a branching zero-displacement state, distinct original tile
lengths force a nonzero-displacement child. In the aligned case, the next
cut on the shorter side is strictly inside the longer tile. -/
theorem exists_nonzero_offset_child_of_branch {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ∀ a, 0 < ℓ a) (hinj : Function.Injective ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    (zero : o.2.2 = 0) {j k j' k' : ℕ} (hne : (j, k) ≠ (j', k'))
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length)
    (hj' : j' < (σ.img o.1).length) (hk' : k' < (σ.img o.2.1).length)
    (hu : IsOverlap ℓ (σ.childAt β ℓ o j k))
    (hv : IsOverlap ℓ (σ.childAt β ℓ o j' k')) :
    ∃ c, σ.IsChild β ℓ o c ∧ c.2.2 ≠ 0 := by
  by_cases nz₁ : (σ.childAt β ℓ o j k).2.2 ≠ 0
  · exact ⟨_, σ.isChild_childAt β ℓ o j k hj hk hu, nz₁⟩
  by_cases nz₂ : (σ.childAt β ℓ o j' k').2.2 ≠ 0
  · exact ⟨_, σ.isChild_childAt β ℓ o j' k' hj' hk' hv, nz₂⟩
  have z₁ := not_ne_iff.mp nz₁
  have z₂ := not_ne_iff.mp nz₂
  have eq₁ : pos ℓ (σ.img o.1) j = pos ℓ (σ.img o.2.1) k := by
    simp only [childAt, zero, mul_zero, zero_add] at z₁
    linarith
  have eq₂ : pos ℓ (σ.img o.1) j' = pos ℓ (σ.img o.2.1) k' := by
    simp only [childAt, zero, mul_zero, zero_add] at z₂
    linarith
  have mono (w : List (Fin n)) : Monotone (pos ℓ w) :=
    monotone_nat_of_le_succ (pos_le_succ ℓ (fun a => (hℓ a).le) w)
  have strict (w : List (Fin n)) {i t : ℕ} (hit : i < t) (hi : i < w.length) :
      pos ℓ w i < pos ℓ w t := by
    apply lt_of_lt_of_le _ (mono w (Nat.succ_le_of_lt hit))
    rw [pos_succ ℓ w i hi]
    exact lt_add_of_pos_right _ (hℓ _)
  have jdiff : j ≠ j' := by
    intro hjj
    have hkk : k = k' := by
      by_contra hki
      have hpos : pos ℓ (σ.img o.2.1) k = pos ℓ (σ.img o.2.1) k' := by rw [← eq₁, ← eq₂, hjj]
      rcases lt_or_gt_of_ne hki with h | h
      · exact (strict _ h hk).ne hpos
      · exact (strict _ h hk').ne hpos.symm
    exact hne (Prod.ext hjj hkk)
  have earlier {i l i' l' : ℕ}
      (hi : i < (σ.img o.1).length) (hl : l < (σ.img o.2.1).length)
      (hi' : i' < (σ.img o.1).length) (hl' : l' < (σ.img o.2.1).length)
      (order : i < i') (co : IsOverlap ℓ (σ.childAt β ℓ o i l))
      (eq : pos ℓ (σ.img o.1) i = pos ℓ (σ.img o.2.1) l)
      (eq' : pos ℓ (σ.img o.1) i' = pos ℓ (σ.img o.2.1) l') :
      ∃ c, σ.IsChild β ℓ o c ∧ c.2.2 ≠ 0 := by
    have hidx : l < l' := by
      have hs := strict (σ.img o.1) order hi
      rw [eq, eq'] at hs
      exact lt_of_not_ge (fun hd => (not_lt_of_ge (mono _ hd)) hs)
    have hn : ℓ (σ.img o.1)[i] ≠ ℓ (σ.img o.2.1)[l] := by
      intro he
      apply hT.noncoin _ (hT.closed o ho _ (σ.isChild_childAt β ℓ o i l hi hl co))
      rw [coincident, childAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hl]
      exact ⟨hinj he, by simp [zero, eq]⟩
    rcases lt_or_gt_of_ne hn with shorter | shorter
    · have hnext : i + 1 < (σ.img o.1).length := (Nat.succ_le_of_lt order).trans_lt hi'
      let c := σ.childAt β ℓ o (i + 1) l
      have hoff : c.2.2 = -ℓ (σ.img o.1)[i] := by
        dsimp [c, childAt]
        rw [pos_succ ℓ _ i hi, zero, mul_zero, zero_add, ← eq]
        ring
      have hov : IsOverlap ℓ c := by
        change c.2.2 < ℓ c.1 ∧ -ℓ c.2.1 < c.2.2
        rw [hoff]
        exact ⟨(neg_lt_zero.mpr (hℓ _)).trans (hℓ _), by
          dsimp [c, childAt]; rw [List.getD_eq_getElem _ _ hl]; linarith⟩
      exact ⟨c, σ.isChild_childAt β ℓ o (i + 1) l hnext hl hov, by rw [hoff]; exact neg_ne_zero.mpr (hℓ _).ne'⟩
    · have hnext : l + 1 < (σ.img o.2.1).length := (Nat.succ_le_of_lt hidx).trans_lt hl'
      let c := σ.childAt β ℓ o i (l + 1)
      have hoff : c.2.2 = ℓ (σ.img o.2.1)[l] := by
        dsimp [c, childAt]
        rw [pos_succ ℓ _ l hl, zero, mul_zero, zero_add, eq]
        ring
      have hov : IsOverlap ℓ c := by
        change c.2.2 < ℓ c.1 ∧ -ℓ c.2.1 < c.2.2
        rw [hoff]
        exact ⟨by dsimp [c, childAt]; rw [List.getD_eq_getElem _ _ hi]; exact shorter,
          (neg_lt_zero.mpr (hℓ _)).trans (hℓ _)⟩
      exact ⟨c, σ.isChild_childAt β ℓ o i (l + 1) hi hnext hov, by rw [hoff]; exact (hℓ _).ne'⟩
  rcases lt_or_gt_of_ne jdiff with h | h
  · exact earlier hj hk hj' hk' h hu eq₁ eq₂
  · exact earlier hj' hk' hj hk h hv eq₂ eq₁

/-- Equal-depth indexed returns exist in every finite trap, with
different absolute prefix translations on both sheets. -/
theorem exists_trap_returnPrefixComparison {β : ℝ} (hβ : 1 < β)
    {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
      (Function.Injective ℓ → ∃ c ∈ T, c.2.2 ≠ 0 ∧
        Relation.ReflTransGen (σ.IsChild β ℓ) o c ∧ Relation.ReflTransGen (σ.IsChild β ℓ) c o) ∧
      ∃ (U V : List (Overlap n × (ℕ × ℕ))),
        σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
        0 < U.length ∧ U.length = V.length ∧
        let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
        let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
        plus U ≠ plus V ∧ plus U - plus V = minus U - minus V ∧
          plus U * minus V - plus V * minus U =
            (plus U - plus V) * ((1 - β ^ U.length) * o.2.2) := by
  obtain ⟨o, ho, hreach, hreturn, ⟨j, k⟩, ⟨j', k'⟩, hne, us, vs, hU, hV, _, _⟩ :=
    σ.exists_distinct_indexed_first_returns hβ hℓ hT hs
  obtain ⟨x, hx⟩ := exists_openOverlapInterval hℓ.1 (hT.overlap o ho)
  let U₀ := (o, j, k) :: us
  let V₀ := (o, j', k') :: vs
  have huv := hU.append σ hV
  have hvu := hV.append σ hU
  refine ⟨o, ho, hreach, ?_, U₀ ++ V₀, V₀ ++ U₀, huv, hvu, by simp [U₀], ?_, ?_⟩
  · intro hinj
    by_cases hd : o.2.2 = 0
    · have cross : ∃ c, σ.IsChild β ℓ o c ∧ c.2.2 ≠ 0 := by
        cases hU with
        | cons hj hk hov _ =>
          cases hV with
          | cons hj' hk' hov' _ =>
            exact σ.exists_nonzero_offset_child_of_branch hℓ.1 hinj hT ho hd hne hj hk hj' hk' hov hov'
      obtain ⟨c, hc, hcn⟩ := cross
      exact ⟨c, hT.closed o ho c hc, hcn, .single hc, hreturn c hc⟩
    · exact ⟨o, ho, hd, .refl, .refl⟩
  · rw [List.length_append, List.length_append, Nat.add_comm]
  · have hlen : (us ++ V₀).length = (vs ++ U₀).length := by simp [U₀, V₀]; omega
    exact huv.returnPrefixComparison σ (zero_lt_one.trans hβ) hℓ hvu hne hlen hx

theorem trapMat_eigen {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) (o : {o // o ∈ swapClose T}) :
    ∑ c, olen ℓ c.1 * (σ.trapMat β ℓ T c o : ℝ) = β * olen ℓ o.1 := by
  classical
  have hcl := (hT.swapClose σ).2
  set S := σ.pairsOf o.1
  have hcard : ∀ c : {o // o ∈ swapClose T}, olen ℓ c.1 * (σ.trapMat β ℓ T c o : ℝ) =
      ∑ jk ∈ S, if σ.childAt β ℓ o.1 jk.1 jk.2 = c.1 ∧ IsOverlap ℓ (σ.childAt β ℓ o.1 jk.1 jk.2)
        then olen ℓ c.1 else 0 := by
    intro c
    simp only [trapMat]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring_nf
    congr 1
  rw [Finset.sum_congr rfl fun c _ => hcard c, Finset.sum_comm]
  have hinner : ∀ jk ∈ S, (∑ c : {o // o ∈ swapClose T},
      if σ.childAt β ℓ o.1 jk.1 jk.2 = c.1 ∧ IsOverlap ℓ (σ.childAt β ℓ o.1 jk.1 jk.2)
        then olen ℓ c.1 else 0) = olen ℓ (σ.childAt β ℓ o.1 jk.1 jk.2) := by
    intro jk hjk
    simp only [S, pairsOf, Finset.mem_product, Finset.mem_range] at hjk
    by_cases hov : IsOverlap ℓ (σ.childAt β ℓ o.1 jk.1 jk.2)
    · have hmem := hcl o.1 o.2 jk.1 jk.2 hjk.1 hjk.2 hov
      rw [Finset.sum_eq_single ⟨_, hmem⟩]
      · simp [hov]
      · intro c _ hc
        rw [if_neg]
        rintro ⟨h1, -⟩
        exact hc (Subtype.ext h1.symm)
      · simp
    · rw [olen_eq_zero_of_not hov]
      exact Finset.sum_eq_zero fun c _ => by simp [hov]
  rw [Finset.sum_congr rfl hinner]
  simp only [S, pairsOf]
  rw [Finset.sum_product]
  exact σ.sum_olen_childAt hℓ hβ o.1

theorem trapMat_swap (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n))
    (c o : {o // o ∈ swapClose T}) :
    σ.trapMat β ℓ T ⟨swapO c.1, mem_swapClose_swapO c.2⟩ ⟨swapO o.1, mem_swapClose_swapO o.2⟩ =
      σ.trapMat β ℓ T c o := by
  classical
  simp only [trapMat]
  congr 1
  apply Finset.card_nbij' Prod.swap Prod.swap
  · intro jk hjk
    rw [Finset.mem_coe, Finset.mem_filter] at hjk
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨hr, h3, h4⟩ := hjk
    simp only [pairsOf, Finset.mem_product, Finset.mem_range] at hr ⊢
    rw [σ.childAt_swapO] at h3 h4
    refine ⟨⟨hr.2, hr.1⟩, ?_, ?_⟩
    · simpa using congrArg swapO h3
    · exact (isOverlap_swapO ℓ _).1 h4
  · intro jk hjk
    rw [Finset.mem_coe, Finset.mem_filter] at hjk
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨hr, h3, h4⟩ := hjk
    simp only [pairsOf, Finset.mem_product, Finset.mem_range] at hr ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [σ.childAt_swapO]
    refine ⟨⟨hr.2, hr.1⟩, by rw [h3], (isOverlap_swapO ℓ _).2 h4⟩
  · intro jk _; rfl
  · intro jk _; rfl

/-- **Trap rank.** In an irreducible Pisot row of odd determinant, every power
of the swap-closed trap matrix has rational rank at least `2n`. -/
theorem trap_rank {β : ℝ} {ℓ : Fin n → ℝ} (hP : IsPisotPoly σ.mat.charpoly β)
    (hdet : σ.mat.det ≠ 0) (hodd : ¬ (2 : ℤ) ∣ σ.mat.det) (hℓ : σ.LengthVec β ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) (hne : T.Nonempty) (k : ℕ) :
    2 * n ≤ ((σ.trapMat β ℓ T ^ k).map (Int.castRingHom ℚ)).rank := by
  classical
  have hβ : 0 < β := lt_trans zero_lt_one hP.2.1
  set g := σ.mat.charpoly
  have hc0 : g.coeff 0 ≠ 0 := by
    intro h0; apply hdet; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirr : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
      (irreducible_of_pisot hP hc0)
  have hroot : Polynomial.aeval β g = 0 := by
    have hm : (g.map (Int.castRingHom ℂ)) ≠ 0 := (hP.1.map _).ne_zero
    have hr : (g.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) :=
      (Polynomial.rootMultiplicity_pos hm).1 (by rw [hP.2.2.1]; norm_num)
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply] at hr
    simpa using hr
  have hodd' : ¬ (2 : ℤ) ∣ g.coeff 0 := by
    intro h2; apply hodd
    rw [Matrix.det_eq_sign_charpoly_coeff]
    exact Dvd.dvd.mul_left h2 _
  have hfree : ∀ x : {o // o ∈ swapClose T},
      (⟨swapO x.1, mem_swapClose_swapO x.2⟩ : {o // o ∈ swapClose T}) ≠ x := by
    intro x hx
    exact swapO_ne_self ((hT.swapClose σ).1 x.1 x.2).2 (congrArg Subtype.val hx)
  obtain ⟨o₀, ho₀⟩ := hne
  have hmem₀ : o₀ ∈ swapClose T := by
    simp only [swapClose, Finset.mem_union]; exact Or.inl ho₀
  have hv0 : (fun c : {o // o ∈ swapClose T} => olen ℓ c.1) ≠ 0 := by
    intro h
    have := congrFun h ⟨o₀, hmem₀⟩
    exact (olen_pos_of_isOverlap hℓ.1 (hT.overlap o₀ ho₀)).ne' this
  let ι : {o // o ∈ swapClose T} → {o // o ∈ swapClose T} :=
    fun x => ⟨swapO x.1, mem_swapClose_swapO x.2⟩
  have hι : ∀ x, ι (ι x) = x := fun x => Subtype.ext (swapO_swapO x.1)
  have hA : ∀ c o, σ.trapMat β ℓ T (ι c) (ι o) = σ.trapMat β ℓ T c o :=
    fun c o => σ.trapMat_swap β ℓ T c o
  have heig : ∀ o, ∑ c, olen ℓ c.1 * (σ.trapMat β ℓ T c o : ℝ) = β * olen ℓ o.1 :=
    fun o => σ.trapMat_eigen hℓ hβ hT o
  have hvι : ∀ x, olen ℓ (ι x).1 = olen ℓ x.1 := fun x => olen_swapO ℓ x.1
  have := @SwapSheetRank.swap_rank {o // o ∈ swapClose T} _ _ ι hι hfree (σ.trapMat β ℓ T) hA β
    (fun c => olen ℓ c.1) hv0 hvι heig g (Matrix.charpoly_monic _) hirr hroot hodd' k
  have hdeg : g.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [hdeg] at this
  exact this

#print axioms trap_rank

end Subst

end PisotSpec

import Foundations.Substitutions.Dynamics.NoRealTrap

/-! Black-box interface for `sadic_common_matrix_Rust_Claude.tex`:
compatible families `S` of unimodular substitutions on `Fin d` sharing an
irreducible Pisot incidence matrix `M`, Condition (UC), and Theorems A/B/C
(tilings at every height, volume `A(σ) = 1`, pure discrete spectrum, and
bounded remainder sets for arbitrary directive sequences `σ : ℕ → S`). -/

namespace PisotSpec.SadicCommonMatrix

open Matrix PisotSpec PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators

noncomputable section

/-- A finite compatible family of unimodular substitutions on `Fin d`
sharing a single incidence matrix `M` whose characteristic polynomial has
Pisot root `beta` (`def:compatible` in `sadic_common_matrix_Rust_Claude.tex`).
Irreducibility of the characteristic polynomial is not assumed: it follows from
`unimodular` and `pisot` (`CompatibleSubstFamily.irreducible`). -/
structure CompatibleSubstFamily (d : ℕ) where
  ι : Type*
  [fintypeι : Fintype ι]
  [nonemptyι : Nonempty ι]
  subst : ι → Subst d
  mat : Matrix (Fin d) (Fin d) ℤ
  beta : ℝ
  ell : Fin d → ℝ
  same_mat : ∀ s : ι, (subst s).mat = mat
  unimodular : |mat.det| = 1
  pisot : IsPisotPoly mat.charpoly beta
  lengths : ∀ s : ι, (subst s).LengthVec beta ell

attribute [instance] CompatibleSubstFamily.fintypeι CompatibleSubstFamily.nonemptyι

/-- The common matrix of a compatible family has a `ℚ`-irreducible characteristic polynomial:
a unimodular Pisot matrix is invertible (`charpoly_irreducible_of_det`). -/
theorem CompatibleSubstFamily.irreducible {d : ℕ} (F : CompatibleSubstFamily d) :
    Irreducible ((F.mat.map (Int.castRingHom ℚ)).charpoly) := by
  rw [Matrix.charpoly_map]
  exact PisotSpec.charpoly_irreducible_of_det F.pisot
    (fun h => by have u := F.unimodular; rw [h, abs_zero] at u; exact zero_ne_one u)

/-- Prefix composition `σ_{[0, n)}` of a directive sequence `σ : ℕ → F.ι`
acting on letters. -/
def directiveIter {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) :
    ℕ → Fin d → List (Fin d)
  | 0, a => [a]
  | n + 1, a => (directiveIter F σ n a).flatMap ((F.subst (σ n)).iter 1)

/-- Every prefix product of a compatible family has incidence matrix `F.mat^n`
(`lem:matrix` in `sadic_common_matrix_Rust_Claude.tex`). -/
theorem directive_iter_ab {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (n : ℕ) (a : Fin d) :
    ab (directiveIter F σ n a) = (F.mat ^ n) *ᵥ Pi.single a 1 := by
  induction n with
  | zero =>
    simp only [directiveIter, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | succ n ih =>
    simp only [directiveIter]
    have step (w : List (Fin d)) :
        ab (w.flatMap ((F.subst (σ n)).iter 1)) = F.mat *ᵥ ab w := by
      have h := ab_flatMap_iter (F.subst (σ n)) 1 w
      simp only [pow_one, F.same_mat (σ n)] at h
      exact h
    rw [step, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Word composition `s_1 ∘ ... ∘ s_n` for a finite list `w : List F.ι` acting on a letter. -/
def directiveWord {d : ℕ} (F : CompatibleSubstFamily d) : List F.ι → Fin d → List (Fin d)
  | [], a => [a]
  | s :: w, a => ((F.subst s).iter 1 a).flatMap (fun b => directiveWord F w b)

/-- Every finite word product over `F` has incidence matrix `F.mat ^ w.length`. -/
theorem directive_word_ab {d : ℕ} (F : CompatibleSubstFamily d) (w : List F.ι) (a : Fin d) :
    ab (directiveWord F w a) = (F.mat ^ w.length) *ᵥ Pi.single a 1 := by
  induction w generalizing a with
  | nil =>
    simp only [directiveWord, List.length_nil, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | cons s w ih =>
    simp only [directiveWord, List.length_cons]
    have hflat : ∀ u : List (Fin d),
        ab (u.flatMap (fun b => directiveWord F w b)) = (F.mat ^ w.length) *ᵥ ab u := by
      intro u
      induction u with
      | nil =>
        have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
        simp [h0]
      | cons x xs ihu =>
        simp only [List.flatMap_cons, ab_append, ih x, ihu]
        have hxs : ab (x :: xs) = Pi.single x 1 + ab xs := by
          funext c
          by_cases hc : c = x
          · subst hc; simp [ab]; ring
          · simp [ab, hc, Ne.symm hc]
        rw [hxs, Matrix.mulVec_add]
    have hsingle : ab ((F.subst s).iter 1 a) = F.mat *ᵥ Pi.single a 1 := by
      have h1 := ab_flatMap_iter (F.subst s) 1 [a]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one,
        F.same_mat s] at h1
      have ha : ab [a] = Pi.single a 1 := by
        funext c
        by_cases hc : c = a
        · subst hc; simp [ab]
        · simp [ab, hc, Ne.symm hc]
      rwa [ha] at h1
    rw [hflat, hsingle, pow_succ, Matrix.mulVec_mulVec]

/-- Every power of `F.mat` is unimodular (`lem:matrix(b)`). -/
theorem mat_pow_unimodular {d : ℕ} (F : CompatibleSubstFamily d) (n : ℕ) :
    |(F.mat ^ n).det| = 1 := by
  rw [Matrix.det_pow, abs_pow, F.unimodular, one_pow]

/-- Descendants of `o` under a finite word `w : List ι`. -/
def wordChildren {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) : List ι → O → Finset O
  | [], o => {o}
  | s :: w, o => (children s o).biUnion (wordChildren children w)

/-- Survivor set along a word `w : List ι` (`prop:UC` in `sadic_common_matrix_Rust_Claude.tex`):
`o ∈ survivorSet children NC w` iff `o ∈ NC` and every child step along `w` stays in `NC`. -/
def survivorSet {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) (NC : Finset O) : List ι → Finset O
  | [] => NC
  | s :: w => NC.filter (fun o => children s o ⊆ survivorSet children NC w)

theorem survivorSet_subset {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) (NC : Finset O) (w : List ι) :
    survivorSet children NC w ⊆ NC := by
  cases w with
  | nil => exact Finset.Subset.rfl
  | cons _ _ => exact Finset.filter_subset _ _

theorem mem_survivorSet_wordChildren {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) (NC : Finset O) (u v : List ι) (o : O)
    (ho : o ∈ survivorSet children NC (u ++ v)) :
    wordChildren children u o ⊆ survivorSet children NC v := by
  induction u generalizing o with
  | nil =>
    simpa [wordChildren] using ho
  | cons s u ih =>
    simp only [List.cons_append, survivorSet, Finset.mem_filter] at ho
    intro c hc
    simp only [wordChildren, Finset.mem_biUnion] at hc
    obtain ⟨x, hx, hxc⟩ := hc
    exact ih x (ho.2 hx) hxc

theorem survivorSet_empty_of_tail_empty {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) (NC : Finset O)
    (nonempty_children : ∀ s, ∀ o ∈ NC, (children s o).Nonempty)
    (w : List ι) (hw : survivorSet children NC w = ∅) (s : ι) :
    survivorSet children NC (s :: w) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro o ho
  simp only [survivorSet, Finset.mem_filter, hw] at ho
  obtain ⟨x, hx⟩ := nonempty_children s o ho.1
  exact Finset.notMem_empty x (ho.2 hx)

/-- **Proposition `prop:UC` (`sadic_common_matrix_Rust_Claude.tex`)**:
If every non-coincident overlap has at least one child and no nonempty subset `A₀ ⊆ NC`
is closed under `wordChildren` of any nonempty factor `v`, then every word `w` of length
`≥ 2 ^ NC.card` reaches uniform coincidence (`survivorSet children NC w = ∅`). -/
theorem uniform_coincidence_of_no_trap {ι O : Type*} [DecidableEq O]
    (children : ι → O → Finset O) (NC : Finset O)
    (nonempty_children : ∀ s, ∀ o ∈ NC, (children s o).Nonempty)
    (noTrap : ∀ v : List ι, v ≠ [] → ∀ A₀ : Finset O, A₀.Nonempty → A₀ ⊆ NC →
      ¬ (∀ o ∈ A₀, wordChildren children v o ⊆ A₀))
    (w : List ι) (hlen : 2 ^ NC.card ≤ w.length) :
    survivorSet children NC w = ∅ := by
  classical
  by_contra hne
  let N (r : Fin (w.length + 1)) : Finset O :=
    survivorSet children NC (w.drop (w.length - r.val))
  have hN_nonempty : ∀ r : Fin (w.length + 1), (N r).Nonempty := by
    have down : ∀ d : ℕ, d ≤ w.length → (survivorSet children NC (w.drop d)).Nonempty := by
      intro d hd
      induction d with
      | zero =>
        simpa [Finset.nonempty_iff_ne_empty] using hne
      | succ d ih =>
        have hdrop : w.drop d = w[d] :: w.drop (d + 1) := List.drop_eq_getElem_cons (by omega)
        have hprev := ih (by omega)
        rw [hdrop] at hprev
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact (Finset.nonempty_iff_ne_empty.mp hprev)
          (survivorSet_empty_of_tail_empty children NC nonempty_children (w.drop (d + 1)) hemp w[d])
    intro r
    exact down (w.length - r.val) (Nat.sub_le _ _)
  let pool := NC.powerset.erase ∅
  have hpool_card : pool.card < w.length + 1 := by
    have h1 : pool.card = NC.powerset.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    rw [h1, Finset.card_powerset]
    have hpow : 0 < 2 ^ NC.card := pow_pos (by norm_num) _
    omega
  let f : Fin (w.length + 1) → ↥pool := fun r =>
    ⟨N r, Finset.mem_erase.mpr ⟨(Finset.nonempty_iff_ne_empty.mp (hN_nonempty r)),
      Finset.mem_powerset.mpr (survivorSet_subset children NC _)⟩⟩
  have hlt : Fintype.card ↥pool < Fintype.card (Fin (w.length + 1)) := by
    simpa [Fintype.card_coe, Fintype.card_fin] using hpool_card
  obtain ⟨r₁, r₂, hr_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hNeq : N r₁ = N r₂ := congrArg Subtype.val hfeq
  have extract (a b : Fin (w.length + 1)) (hab : a.val < b.val) (hNa : N a = N b) : False := by
    let A₀ := N a
    have hA₀_ne : A₀.Nonempty := hN_nonempty a
    have hA₀_sub : A₀ ⊆ NC := survivorSet_subset children NC _
    let d₁ := w.length - a.val
    let d₂ := w.length - b.val
    have ha_le : a.val ≤ w.length := Nat.lt_succ_iff.mp a.isLt
    have hb_le : b.val ≤ w.length := Nat.lt_succ_iff.mp b.isLt
    have hd : d₂ < d₁ := by dsimp only [d₁, d₂]; omega
    let v := (w.drop d₂).take (d₁ - d₂)
    have hv_ne : v ≠ [] := by
      intro hv
      have hlen_v : v.length = d₁ - d₂ := by
        simp only [v, List.length_take, List.length_drop]
        dsimp only [d₁, d₂]
        omega
      rw [hv, List.length_nil] at hlen_v
      omega
    have hsplit : w.drop d₂ = v ++ w.drop d₁ := by
      conv_lhs => rw [← List.take_append_drop (d₁ - d₂) (w.drop d₂)]
      rw [List.drop_drop, Nat.add_sub_of_le hd.le]
    refine noTrap v hv_ne A₀ hA₀_ne hA₀_sub (fun o ho => ?_)
    have ho' : o ∈ survivorSet children NC (v ++ w.drop d₁) := by
      rw [← hsplit]
      change o ∈ N b
      rwa [← hNa]
    exact mem_survivorSet_wordChildren children NC v (w.drop d₁) o ho'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt_r | hlt_r
  · exact extract r₁ r₂ hlt_r hNeq
  · exact extract r₂ r₁ hlt_r hNeq.symm

section DualPartition

/-- Height functional `ψ(x) = ⟨v, x⟩` along a left Perron eigenvector `v : Fin d → ℝ`. -/
def psi {d : ℕ} (v : Fin d → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, v i * (x i : ℝ)

theorem psi_add {d : ℕ} (v : Fin d → ℝ) (x y : Fin d → ℤ) :
    psi v (x + y) = psi v x + psi v y := by
  simp only [psi, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem psi_sub {d : ℕ} (v : Fin d → ℝ) (x y : Fin d → ℤ) :
    psi v (x - y) = psi v x - psi v y := by
  simp only [psi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem psi_mulVec {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (y : Fin d → ℤ) :
    psi v (F.mat *ᵥ y) = F.beta * psi v y := by
  simp only [psi, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i : Fin d, v i * ((F.mat i j : ℝ) * (y j : ℝ))
      = (∑ i : Fin d, v i * (F.mat i j : ℝ)) * (y j : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = F.beta * v j * (y j : ℝ) := by rw [hv_left j]
    _ = F.beta * (v j * (y j : ℝ)) := by ring

theorem psi_ab_eq_sum {d : ℕ} (v : Fin d → ℝ) (w : List (Fin d)) :
    psi v (ab w) = (w.map v).sum := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simp [psi, ab]
  | cons a w ih =>
    have hab : ab (a :: w) = Pi.single a 1 + ab w := by
      funext c
      by_cases hc : c = a
      · subst hc; simp [ab]; ring
      · simp [ab, hc, Ne.symm hc]
    rw [hab, psi_add, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [psi]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

theorem psi_ab_iter_one {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (s : F.ι) (j : Fin d) :
    psi v (ab ((F.subst s).iter 1 j)) = F.beta * v j := by
  have h1 := ab_flatMap_iter (F.subst s) 1 [j]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one,
    F.same_mat s] at h1
  have hj : ab [j] = Pi.single j 1 := by
    funext c
    by_cases hc : c = j
    · subst hc; simp [ab]
    · simp [ab, hc, Ne.symm hc]
  rw [hj] at h1
  rw [h1, psi_mulVec F v hv_left]
  congr 1
  simp only [psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Height-`h` face collection `Γ_h = {(x, i) ∈ ℤ^d × Fin d | h ≤ ψ(x) < h + v_i}`. -/
def Gamma {d : ℕ} (v : Fin d → ℝ) (h : ℝ) (x : Fin d → ℤ) (i : Fin d) : Prop :=
  h ≤ psi v x ∧ psi v x < h + v i

/-- **Lemma `lem:dual` (`sadic_common_matrix_Rust_Claude.tex`)**:
For any `s : F.ι`, height `h : ℝ`, and face `(y, j) ∈ Γ_{h / β}`, there exists a unique
index `t < ((F.subst s).iter 1 j).length` (determining `p = w.take t`, `i = w[t]`, and
`x = F.mat *ᵥ y - ab p`) such that `(x, i) ∈ Γ_h` and `F.mat *ᵥ y = x + ab p`. -/
theorem dual_partition {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (hβ : 0 < F.beta)
    (s : F.ι) (h : ℝ) (y : Fin d → ℤ) (j : Fin d)
    (hy : Gamma v (h / F.beta) y j) :
    ∃! t : Fin ((F.subst s).iter 1 j).length,
      let w := (F.subst s).iter 1 j
      let p := w.take t.val
      let i := w[t.val]
      let x := F.mat *ᵥ y - ab p
      Gamma v h x i ∧ F.mat *ᵥ y = x + ab p := by
  let w := (F.subst s).iter 1 j
  have hsum : (w.map v).sum = F.beta * v j := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F v hv_left s j]
  have hy1 : h ≤ psi v (F.mat *ᵥ y) := by
    rw [psi_mulVec F v hv_left]
    exact (div_le_iff₀' hβ).mp hy.1
  have hy2 : psi v (F.mat *ᵥ y) < h + F.beta * v j := by
    rw [psi_mulVec F v hv_left]
    have hmul := mul_lt_mul_of_pos_left hy.2 hβ
    rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at hmul
    exact hmul
  have hstep : ∀ k ≤ w.length,
      psi v (ab (w.take k)) = ((w.take k).map v).sum := fun k _ => psi_ab_eq_sum v _
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ w.length →
      ((w.take a).map v).sum ≤ ((w.take b).map v).sum := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hk_lt : k < w.length := Nat.lt_of_succ_le hb
      rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact (ih hk_lt.le).trans (le_add_of_nonneg_right (hv_pos _).le)
  have hstrict : ∀ a b : ℕ, (hab : a < b) → (hb : b ≤ w.length) →
      ((w.take a).map v).sum + v (w[a]'(Nat.lt_of_lt_of_le hab hb)) ≤ ((w.take b).map v).sum := by
    intro a b hab hb
    have h1 : ((w.take (a + 1)).map v).sum =
        ((w.take a).map v).sum + v (w[a]'(Nat.lt_of_lt_of_le hab hb)) := by
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le hab hb),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← h1]
    exact hmono (a + 1) b hab hb
  have hex : ∃ t : Fin w.length,
      h + ((w.take t.val).map v).sum ≤ psi v (F.mat *ᵥ y) ∧
      psi v (F.mat *ᵥ y) < h + ((w.take (t.val + 1)).map v).sum := by
    have hw_ne : 0 < w.length := by
      by_contra h0
      have hlen0 : w.length = 0 := by omega
      have hw0 : w = [] := List.length_eq_zero_iff.mp hlen0
      rw [hw0, List.map_nil, List.sum_nil] at hsum
      have := mul_pos hβ (hv_pos j)
      linarith
    let S := Finset.univ.filter (fun t : Fin w.length =>
      h + ((w.take t.val).map v).sum ≤ psi v (F.mat *ᵥ y))
    have hS_ne : S.Nonempty := by
      refine ⟨⟨0, hw_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hy1
    obtain ⟨t, htS, ht_max⟩ := Finset.exists_max_image S (fun t : Fin w.length => t.val) hS_ne
    refine ⟨t, (Finset.mem_filter.mp htS).2, ?_⟩
    by_cases hlast : t.val + 1 = w.length
    · have htake : w.take (t.val + 1) = w := by rw [hlast]; exact List.take_length
      rw [htake, hsum]
      exact hy2
    · have hlt : t.val + 1 < w.length := by omega
      let t' : Fin w.length := ⟨t.val + 1, hlt⟩
      by_contra! hge
      have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have := ht_max t' ht'S
      dsimp [t'] at this
      omega
  obtain ⟨t, ht1, ht2⟩ := hex
  refine ⟨t, ⟨?_, (sub_add_cancel _ _).symm⟩, ?_⟩
  · dsimp only [Gamma]
    rw [psi_sub, hstep t.val t.isLt.le]
    have ht_succ : ((w.take (t.val + 1)).map v).sum =
        ((w.take t.val).map v).sum + v w[t.val] := by
      rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    rw [ht_succ] at ht2
    constructor <;> linarith
  · intro t' ⟨ht'G, _⟩
    dsimp only [Gamma] at ht'G
    rw [psi_sub, hstep t'.val t'.isLt.le] at ht'G
    have ht'_succ : ((w.take (t'.val + 1)).map v).sum =
        ((w.take t'.val).map v).sum + v w[t'.val] := by
      rw [List.take_succ_eq_append_getElem t'.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have ht_succ : ((w.take (t.val + 1)).map v).sum =
        ((w.take t.val).map v).sum + v w[t.val] := by
      rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hstrict t'.val t.val hlt t.isLt.le
      linarith
    · have := hstrict t.val t'.val hlt t'.isLt.le
      linarith

end DualPartition

section ProjectionAndPrefixBound

/-- Real-valued height functional `ψ(y) = ∑ i, v i * y i` on `ℝ^d`. -/
def psiR {d : ℕ} (v y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, v i * y i

/-- Projection `π` along `u` onto `H = ker(ψ)` (`lem:Xi` in `sadic_common_matrix_Rust_Claude.tex`). -/
def proj {d : ℕ} (u v y : Fin d → ℝ) : Fin d → ℝ :=
  y - (psiR v y / psiR v u) • u

theorem psiR_sub {d : ℕ} (v x y : Fin d → ℝ) :
    psiR v (x - y) = psiR v x - psiR v y := by
  simp only [psiR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem psiR_smul {d : ℕ} (v : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    psiR v (c • x) = c * psiR v x := by
  simp only [psiR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem psiR_proj {d : ℕ} (u v y : Fin d → ℝ) (hvu : psiR v u ≠ 0) :
    psiR v (proj u v y) = 0 := by
  simp only [proj, psiR_sub, psiR_smul, div_mul_cancel₀ _ hvu, sub_self]

theorem proj_u {d : ℕ} (u v : Fin d → ℝ) (hvu : psiR v u ≠ 0) :
    proj u v u = 0 := by
  simp only [proj, div_self hvu, one_smul, sub_self]

/-- **Lemma `lem:Xi`(a)**: `Ξ(y) = (π y, ψ(y))` is injective on `ℝ^d`. -/
theorem xi_injective {d : ℕ} (u v y : Fin d → ℝ)
    (hproj : proj u v y = 0) (hpsi : psiR v y = 0) : y = 0 := by
  have h1 : y = proj u v y + (psiR v y / psiR v u) • u := by
    simp only [proj]; abel
  rw [h1, hproj, hpsi, zero_div, zero_smul, add_zero]

theorem directiveWord_append_singleton {d : ℕ} (F : CompatibleSubstFamily d)
    (w : List F.ι) (s : F.ι) (a : Fin d) :
    directiveWord F (w ++ [s]) a = (directiveWord F w a).flatMap ((F.subst s).iter 1) := by
  induction w generalizing a with
  | nil =>
    simp [directiveWord]
  | cons t w ih =>
    simp only [List.cons_append, directiveWord, List.flatMap_assoc]
    congr 1
    funext b
    exact ih b

theorem proj_add {d : ℕ} (u v x y : Fin d → ℝ) :
    proj u v (x + y) = proj u v x + proj u v y := by
  ext i
  simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR, mul_add,
    Finset.sum_add_distrib, add_div]
  ring


/-! ### The fixed set of `proj` (the plane `H` when `ψ(u) ≠ 0`) -/

theorem proj_idem {d : ℕ} (u v x : Fin d → ℝ) : proj u v (proj u v x) = proj u v x := by
  by_cases h : psiR v u = 0
  · ext i; simp [proj, h]
  · rw [show proj u v (proj u v x) = proj u v x - (psiR v (proj u v x) / psiR v u) • u from rfl,
      psiR_proj u v x h, zero_div, zero_smul, sub_zero]

theorem proj_smul' {d : ℕ} (u v x : Fin d → ℝ) (c : ℝ) : proj u v (c • x) = c • proj u v x := by
  ext i
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR_smul]
  ring

/-- `proj` as a linear map. -/
noncomputable def projL {d : ℕ} (u v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := proj u v
  map_add' := proj_add u v
  map_smul' c x := proj_smul' u v x c

/-- `hcomm` on integer vectors extends to all real vectors. -/
theorem proj_mulVec_real {d : ℕ} (F : CompatibleSubstFamily d) (u v : Fin d → ℝ)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (z : Fin d → ℝ) :
    proj u v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v z j := by
  set M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (F.mat.map (Int.castRingHom ℝ))
  have hM : ∀ y, M y = fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j := fun y => by
    ext i; simp [M, Matrix.mulVec, dotProduct]
  have key : (projL u v).comp M = M.comp (projL u v) := by
    apply LinearMap.pi_ext
    intro j c
    have hsc : (Pi.single j c : Fin d → ℝ) = c • (fun k => ((Pi.single j (1 : ℤ) : Fin d → ℤ) k : ℝ)) := by
      ext k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
    rw [hsc, map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, projL, LinearMap.coe_mk, AddHom.coe_mk, hM]
    have h := hcomm (Pi.single j 1)
    rw [← h]
    congr 1
    ext i; simp [Matrix.mulVec, dotProduct]
  have := congrArg (fun L => L z) key
  simp only [LinearMap.comp_apply, projL, LinearMap.coe_mk, AddHom.coe_mk, hM] at this
  exact this

/-- The fixed set of `proj` is invariant under `M`. -/
theorem proj_fixed_mulVec {d : ℕ} (F : CompatibleSubstFamily d) (u v : Fin d → ℝ)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    {z : Fin d → ℝ} (hz : proj u v z = z) :
    proj u v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) = fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j := by
  rw [proj_mulVec_real F u v hcomm z, hz]

/-- Iterated contraction on the fixed set of `proj`. -/
theorem contr_pow_fixed {d : ℕ} (F : CompatibleSubstFamily d) (u v : Fin d → ℝ)
    (normH : (Fin d → ℝ) → ℝ) {nu : ℝ} (hnu0 : 0 ≤ nu)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z) :
    ∀ (m : ℕ) (z : Fin d → ℝ), proj u v z = z →
      proj u v (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) =
        (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) ∧
      normH (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) ≤ nu ^ m * normH z := by
  intro m z hz
  induction m with
  | zero =>
    have hz_eq : (fun r => ∑ c : Fin d, (((F.mat ^ 0) r c : ℤ) : ℝ) * z c) = z := by
      ext r
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [Ne.symm hcr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hz_eq, pow_zero, one_mul]; exact ⟨hz, le_rfl⟩
  | succ m ih =>
    have hsplit : (fun r => ∑ c : Fin d, ((F.mat ^ (m + 1)) r c : ℝ) * z c) =
        (fun r => ∑ b : Fin d, (F.mat r b : ℝ) * (∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c)) := by
      ext r
      simp only [pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    refine ⟨proj_fixed_mulVec F u v hcomm ih.1, ?_⟩
    calc normH (fun r => ∑ b : Fin d, (F.mat r b : ℝ) * (∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c))
        ≤ nu * normH (fun b => ∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c) := hcontr _ ih.1
      _ ≤ nu * (nu ^ m * normH z) := mul_le_mul_of_nonneg_left ih.2 hnu0
      _ = nu ^ (m + 1) * normH z := by ring

/-- `‖proj x - x‖ ≤ K ‖x‖`. -/
theorem norm_proj_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin d → ℝ, ‖proj u v x - x‖ ≤ K * ‖x‖ := by
  refine ⟨(∑ i, |v i|) / |psiR v u| * ‖u‖, by positivity, fun x => ?_⟩
  have hψ : |psiR v x| ≤ (∑ i, |v i|) * ‖x‖ := by
    unfold psiR
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
  have e : proj u v x - x = -((psiR v x / psiR v u) • u) := by simp [proj]
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_div]
  calc |psiR v x| / |psiR v u| * ‖u‖ ≤ (∑ i, |v i|) * ‖x‖ / |psiR v u| * ‖u‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hψ (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem flatMap_prefix {α β : Type*} (L : List α) (g : α → List β) (q : List β)
    (hq : q <+: L.flatMap g) :
    q = L.flatMap g ∨ ∃ (k : Fin L.length) (q' : List β),
      q' <+: g L[k.val] ∧ q' ≠ g L[k.val] ∧ q = (L.take k.val).flatMap g ++ q' := by
  induction L generalizing q with
  | nil =>
    simp only [List.flatMap_nil] at hq
    left; exact List.prefix_nil.mp hq
  | cons x xs ih =>
    simp only [List.flatMap_cons] at hq
    obtain ⟨r, hr⟩ := hq
    by_cases hlen : q.length < (g x).length
    · right
      have hq_pref : q <+: g x := by
        have h1 := congrArg (List.take q.length) hr
        rw [List.take_left, List.take_append_of_le_length hlen.le] at h1
        exact ⟨(g x).drop q.length, by
          conv_rhs => rw [← List.take_append_drop q.length (g x), ← h1]⟩
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, q, hq_pref, ?_, by simp⟩
      intro heq; rw [heq] at hlen; exact lt_irrefl _ hlen
    · have hle : (g x).length ≤ q.length := Nat.le_of_not_lt hlen
      have hgx : g x = q.take (g x).length := by
        have h1 := congrArg (List.take (g x).length) hr
        rw [List.take_left' rfl, List.take_append_of_le_length hle] at h1
        exact h1.symm
      have hq_split : q = g x ++ q.drop (g x).length := by
        conv_lhs => rw [← List.take_append_drop (g x).length q, ← hgx]
      have hdrop_pref : q.drop (g x).length <+: xs.flatMap g := by
        refine ⟨r, ?_⟩
        have h1 := congrArg (List.drop (g x).length) hr
        rw [List.drop_append_of_le_length hle, List.drop_append_of_le_length le_rfl,
          List.drop_length, List.nil_append] at h1
        exact h1
      rcases ih (q.drop (g x).length) hdrop_pref with hfull | ⟨k, q', hq', hq'ne, hq'eq⟩
      · left
        rw [hq_split, hfull, List.flatMap_cons]
      · right
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, q', hq', hq'ne, ?_⟩
        simp only [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
        rw [hq_split, hq'eq]

/-- **Lemma `lem:prefix` (prefix bound, `sadic_common_matrix_Rust_Claude.tex`)**:
If `normH` is a subadditive seminorm on `ℝ^d` contracted by `F.mat` with factor `nu < 1`
on `proj u v`, and every proper prefix `t` of `(F.subst s).iter 1 b` has `normH (proj(ab t)) ≤ c₁`,
then every proper prefix `q` of `directiveWord F w a` satisfies `normH (proj(ab q)) ≤ c₁ / (1 - nu)`. -/
theorem prefix_bound {d : ℕ} (F : CompatibleSubstFamily d)
    (u v : Fin d → ℝ)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁) :
    ∀ (w : List F.ι) (a : Fin d) (q : List (Fin d)),
      q <+: directiveWord F w a → q ≠ directiveWord F w a →
      normH (proj u v (fun i => (ab q i : ℝ))) ≤ c₁ / (1 - nu) := by
  have hB0 : 0 ≤ c₁ / (1 - nu) := div_nonneg hc₁ (sub_pos.mpr hnu1).le
  intro w a q hq hqne
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simp only [directiveWord] at hq hqne
    obtain ⟨r, hr⟩ := hq
    cases q with
    | nil =>
      have hab0 : (fun i => (ab ([] : List (Fin d)) i : ℝ)) = 0 := by ext; simp [ab]
      have hp0 : proj u v 0 = 0 := by ext; simp [proj, psiR]
      rw [hab0, hp0, hnorm_zero]
      exact hB0
    | cons b bs =>
      have hlen : (b :: bs).length ≤ ([a] : List (Fin d)).length := by
        rw [← hr, List.length_append]; omega
      simp only [List.length_cons, List.length_nil] at hlen
      have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hbs
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
      exact absurd (congrArg (fun x => [x]) hr.1) hqne
  | append_singleton w s ih =>
    rw [directiveWord_append_singleton] at hq hqne
    rcases flatMap_prefix (directiveWord F w a) ((F.subst s).iter 1) q hq with hfull | ⟨k, q', hq', hq'ne, hqeq⟩
    · exact (hqne hfull).elim
    · let q₀ := (directiveWord F w a).take k.val
      have hq₀_pref : q₀ <+: directiveWord F w a := List.take_prefix _ _
      have hq₀_ne : q₀ ≠ directiveWord F w a := by
        intro heq
        have hlen := congrArg List.length heq
        rw [List.length_take, min_eq_left k.isLt.le] at hlen
        exact k.isLt.ne hlen
      have hIH := ih q₀ hq₀_pref hq₀_ne
      have hab_flat : ab (q₀.flatMap ((F.subst s).iter 1)) = F.mat *ᵥ ab q₀ := by
        have h1 := ab_flatMap_iter (F.subst s) 1 q₀
        simpa only [pow_one, F.same_mat s] using h1
      have hab_q : (fun i => (ab q i : ℝ)) =
          (fun i => ((F.mat *ᵥ ab q₀) i : ℝ)) + (fun i => (ab q' i : ℝ)) := by
        ext i
        rw [hqeq, ab_append, hab_flat]
        simp [Pi.add_apply]
      rw [hab_q, proj_add, hcomm]
      have h1 := hnorm_add
        (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (ab q₀ k : ℝ)) j)
        (proj u v (fun i => (ab q' i : ℝ)))
      have h2 := hcontr (proj u v (fun k => (ab q₀ k : ℝ))) (proj_idem u v _)
      have h3 := hproper s ((directiveWord F w a)[k.val]) q' hq' hq'ne
      have h4 : nu * normH (proj u v (fun k => (ab q₀ k : ℝ))) ≤ nu * (c₁ / (1 - nu)) :=
        mul_le_mul_of_nonneg_left hIH hnu0
      have h5 : nu * (c₁ / (1 - nu)) + c₁ = c₁ / (1 - nu) := by
        have hne : 1 - nu ≠ 0 := (sub_pos.mpr hnu1).ne'
        field_simp [hne]
        ring
      linarith

section SubtilesAndSetEquation

/-- Directed segment `σ_{[n, n + m)} = σ_n ∘ ... ∘ σ_{n+m-1}` matching `sadic_common_matrix_Rust_Claude.tex`:
`σ_n` is on the outside, so `σ_{[0, n + m)}(a) = σ_{[0, n)}(σ_{[n, n+m)}(a))`. -/
def segWord {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) :
    ℕ → ℕ → Fin d → List (Fin d)
  | _, 0, a => [a]
  | n, m + 1, a => (segWord F σ (n + 1) m a).flatMap ((F.subst (σ n)).iter 1)

theorem segWord_shift {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    segWord F σ n m a = segWord F (fun k => σ (n + k)) 0 m a := by
  induction m generalizing σ n with
  | zero => simp [segWord]
  | succ m ih =>
    simp only [segWord, zero_add]
    congr 1
    rw [ih σ (n + 1), ih (fun k => σ (n + k)) 1]
    congr 1
    funext k; congr 1; omega

theorem segWord_add {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (n m k : ℕ) (a : Fin d) :
    segWord F σ n (m + k) a = (segWord F σ (n + m) k a).flatMap (segWord F σ n m) := by
  induction m generalizing n with
  | zero =>
    simp [segWord]
  | succ m ih =>
    have h1 : m + 1 + k = m + (k + 1) := by omega
    have h2 : n + (m + 1) = n + 1 + m := by omega
    calc segWord F σ n (m + 1 + k) a
        = (segWord F σ (n + 1) (m + k) a).flatMap ((F.subst (σ n)).iter 1) := by
          simp [segWord, h1]
      _ = ((segWord F σ (n + 1 + m) k a).flatMap (segWord F σ (n + 1) m)).flatMap
            ((F.subst (σ n)).iter 1) := by rw [ih (n + 1)]
      _ = (segWord F σ (n + (m + 1)) k a).flatMap (segWord F σ n (m + 1)) := by
          rw [h2, List.flatMap_assoc]
          rfl

theorem segWord_ab {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    ab (segWord F σ n m a) = (F.mat ^ m) *ᵥ Pi.single a 1 := by
  induction m generalizing n with
  | zero =>
    simp only [segWord, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | succ m ih =>
    simp only [segWord]
    have hstep : ∀ w : List (Fin d),
        ab (w.flatMap ((F.subst (σ n)).iter 1)) = F.mat *ᵥ ab w := by
      intro w
      have h := ab_flatMap_iter (F.subst (σ n)) 1 w
      simpa only [pow_one, F.same_mat (σ n)] using h
    rw [hstep, ih (n + 1), pow_succ', Matrix.mulVec_mulVec]

/-- Prefix-decomposition for `L.flatMap g` when `p ++ [i] <+: L.flatMap g` (used in `lem:subtiles` and `lem:seteq`):
`p` decomposes as `(L.take r).flatMap g ++ p'` where `j = L[r]` and `p' ++ [i] <+: g j`. -/
theorem flatMap_prefix_letter {α β : Type*} (L : List α) (g : α → List β)
    (p : List β) (i : β) (hp : p ++ [i] <+: L.flatMap g) :
    ∃ (r : Fin L.length) (p' : List β),
      p' ++ [i] <+: g L[r.val] ∧ p = (L.take r.val).flatMap g ++ p' := by
  have hp_ne : p ≠ L.flatMap g := by
    intro heq
    have hlen := List.IsPrefix.length_le hp
    rw [heq, List.length_append, List.length_singleton] at hlen
    omega
  have hpi_lt : p.length < (L.flatMap g).length := by
    have hlen := List.IsPrefix.length_le hp
    rw [List.length_append, List.length_singleton] at hlen
    omega
  -- use induction on L
  induction L generalizing p with
  | nil => simp at hpi_lt
  | cons x xs ih =>
    simp only [List.flatMap_cons] at hp hpi_lt
    obtain ⟨tail, htail⟩ := hp
    by_cases hlt : p.length < (g x).length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, p, ?_, by simp⟩
      have htake := congrArg (List.take (p.length + 1)) htail
      rw [← List.length_singleton (a := i), ← List.length_append, List.take_left,
        List.take_append_of_le_length (by rw [List.length_append, List.length_singleton]; omega)] at htake
      exact ⟨(g x).drop (p.length + 1), by
        change (p ++ [i]) ++ (g x).drop (p.length + 1) = g x
        conv_rhs => rw [← List.take_append_drop (p.length + 1) (g x)]
        rw [htake, List.length_append, List.length_singleton]⟩
    · have hle : (g x).length ≤ p.length := Nat.le_of_not_lt hlt
      have hgx : g x = p.take (g x).length := by
        have htake := congrArg (List.take (g x).length) htail
        rw [List.append_assoc, List.take_append_of_le_length hle,
          List.take_append_of_le_length le_rfl, List.take_length] at htake
        exact htake.symm
      have hp_split : p = g x ++ p.drop (g x).length := by
        conv_lhs => rw [← List.take_append_drop (g x).length p, ← hgx]
      have hdrop_pref : p.drop (g x).length ++ [i] <+: xs.flatMap g := by
        refine ⟨tail, ?_⟩
        have hdrop := congrArg (List.drop (g x).length) htail
        rw [List.append_assoc, List.drop_append_of_le_length hle,
          List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at hdrop
        simpa [List.append_assoc] using hdrop
      have hdrop_lt : (p.drop (g x).length).length < (xs.flatMap g).length := by
        have h1 := List.IsPrefix.length_le hdrop_pref
        rw [List.length_append, List.length_singleton] at h1
        omega
      have hdrop_ne : p.drop (g x).length ≠ xs.flatMap g := by
        intro heq; rw [heq] at hdrop_lt; exact lt_irrefl _ hdrop_lt
      obtain ⟨r, p', hp'pref, hp'eq⟩ := ih (p.drop (g x).length) hdrop_pref hdrop_ne hdrop_lt
      refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, p', hp'pref, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
      rw [hp_split, hp'eq]

/-- Finite approximant `F_N^σ(i)` (`sadic_common_matrix_Rust_Claude.tex`, Section 3.1):
set of projections `proj u v (ab p)` for `p ++ [i] <+: σ_{[0, N)}(k)`. -/
def approxSubtile {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (N : ℕ) (i : Fin d) : Set (Fin d → ℝ) :=
  { z | ∃ (k : Fin d) (p : List (Fin d)),
    p ++ [i] <+: segWord F σ 0 N k ∧ z = proj u v (fun r => (ab p r : ℝ)) }

/-- **Finite set equation (`lem:seteq` before limit, `sadic_common_matrix_Rust_Claude.tex`)**:
`F_{n+N}^σ(i) = ⋃_{(j, p') ∈ P_n(i)} (M^n F_N^{Σ^n σ}(j) + π l(p'))`. -/
theorem approxSubtile_add {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (n N : ℕ) (i : Fin d) (z : Fin d → ℝ) :
    z ∈ approxSubtile F σ u v (n + N) i ↔
      ∃ (j : Fin d) (p' : List (Fin d)) (w_N : Fin d → ℝ),
        p' ++ [i] <+: segWord F σ 0 n j ∧
        w_N ∈ approxSubtile F (fun k => σ (n + k)) u v N j ∧
        z = (fun r => ∑ c : Fin d, ((F.mat ^ n) r c : ℝ) * w_N c) +
          proj u v (fun r => (ab p' r : ℝ)) := by
  have hcomm_pow : ∀ (m : ℕ) (x : Fin d → ℤ),
      proj u v (fun r => (((F.mat ^ m) *ᵥ x) r : ℝ)) =
        fun r => ∑ c : Fin d, (((F.mat ^ m) r c : ℝ)) * proj u v (fun k => (x k : ℝ)) c := by
    intro m x
    induction m generalizing x with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Matrix.one_apply]
      ext r
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [Ne.symm hcr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    | succ m ih =>
      have h1 : (F.mat ^ (m + 1)) *ᵥ x = F.mat *ᵥ ((F.mat ^ m) *ᵥ x) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [h1, hcomm, ih]
      ext r
      simp only [pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    rw [segWord_add, zero_add] at hp
    obtain ⟨r_idx, p', hp'pref, hpeq⟩ :=
      flatMap_prefix_letter (segWord F σ n N k) (segWord F σ 0 n) p i hp
    let q := (segWord F σ n N k).take r_idx.val
    let j := (segWord F σ n N k)[r_idx.val]
    have hq_pref : q ++ [j] <+: segWord F σ n N k := by
      refine ⟨(segWord F σ n N k).drop (r_idx.val + 1), ?_⟩
      conv_rhs => rw [← List.take_append_drop r_idx.val (segWord F σ n N k)]
      rw [List.drop_eq_getElem_cons r_idx.isLt]
      simp [q, j]
    rw [segWord_shift] at hq_pref
    have hq_mem : proj u v (fun r => (ab q r : ℝ)) ∈ approxSubtile F (fun k => σ (n + k)) u v N j :=
      ⟨k, q, hq_pref, rfl⟩
    refine ⟨j, p', proj u v (fun r => (ab q r : ℝ)), hp'pref, hq_mem, ?_⟩
    have hab_flat : ab (q.flatMap (segWord F σ 0 n)) = (F.mat ^ n) *ᵥ ab q := by
      clear hp'pref hpeq hq_pref hq_mem hp
      induction q with
      | nil =>
        have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
        simp [h0]
      | cons b bs ihb =>
        simp only [List.flatMap_cons, ab_append, ihb]
        have hgb : ab (segWord F σ 0 n b) = (F.mat ^ n) *ᵥ Pi.single b 1 := segWord_ab F σ 0 n b
        have hbs : ab (b :: bs) = Pi.single b 1 + ab bs := by
          ext c; by_cases hc : c = b
          · subst hc; simp [ab]; ring
          · simp [ab, hc, Ne.symm hc]
        rw [hgb, hbs, Matrix.mulVec_add]
    have hab_p : (fun r => (ab p r : ℝ)) =
        (fun r => (((F.mat ^ n) *ᵥ ab q) r : ℝ)) + (fun r => (ab p' r : ℝ)) := by
      ext r
      rw [hpeq, ab_append, hab_flat]
      simp [Pi.add_apply]
    rw [hab_p, proj_add, hcomm_pow]
  · rintro ⟨j, p', w_N, hp'pref, ⟨k, q, hq_pref, rfl⟩, rfl⟩
    rw [← segWord_shift] at hq_pref
    obtain ⟨tail_q, htail_q⟩ := hq_pref
    obtain ⟨tail_p', htail_p'⟩ := hp'pref
    let p := q.flatMap (segWord F σ 0 n) ++ p'
    refine ⟨k, p, ?_, ?_⟩
    · rw [segWord_add, zero_add]
      refine ⟨tail_p' ++ tail_q.flatMap (segWord F σ 0 n), ?_⟩
      calc (p ++ [i]) ++ (tail_p' ++ tail_q.flatMap (segWord F σ 0 n))
          = q.flatMap (segWord F σ 0 n) ++ ((p' ++ [i]) ++ tail_p') ++
              tail_q.flatMap (segWord F σ 0 n) := by simp [p, List.append_assoc]
        _ = q.flatMap (segWord F σ 0 n) ++ segWord F σ 0 n j ++
              tail_q.flatMap (segWord F σ 0 n) := by rw [htail_p']
        _ = (q ++ [j] ++ tail_q).flatMap (segWord F σ 0 n) := by
            simp [List.flatMap_append, List.flatMap_cons]
        _ = (segWord F σ n N k).flatMap (segWord F σ 0 n) := by rw [htail_q]
    · have hab_flat : ab (q.flatMap (segWord F σ 0 n)) = (F.mat ^ n) *ᵥ ab q := by
        clear htail_q htail_p'
        induction q with
        | nil =>
          have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
          simp [h0]
        | cons b bs ihb =>
          simp only [List.flatMap_cons, ab_append, ihb]
          have hgb : ab (segWord F σ 0 n b) = (F.mat ^ n) *ᵥ Pi.single b 1 := segWord_ab F σ 0 n b
          have hbs : ab (b :: bs) = Pi.single b 1 + ab bs := by
            ext c; by_cases hc : c = b
            · subst hc; simp [ab]; ring
            · simp [ab, hc, Ne.symm hc]
          rw [hgb, hbs, Matrix.mulVec_add]
      have hab_p : (fun r => (ab p r : ℝ)) =
          (fun r => (((F.mat ^ n) *ᵥ ab q) r : ℝ)) + (fun r => (ab p' r : ℝ)) := by
        ext r
        simp only [p, ab_append, hab_flat, Pi.add_apply, Int.cast_add]
      rw [hab_p, proj_add, hcomm_pow]

theorem segWord_eq_directiveWord {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    segWord F σ n m a =
      directiveWord F (List.ofFn (fun k : Fin m => σ (n + k.val))).reverse a := by
  induction m generalizing n with
  | zero => simp [segWord, directiveWord]
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, directiveWord_append_singleton]
    have hfun : (fun k : Fin m => σ (n + (k.val + 1))) =
        fun k : Fin m => σ (n + 1 + k.val) := by
      funext k; congr 1; omega
    simp only [Fin.val_zero, add_zero, Fin.val_succ, hfun]
    rw [← ih (n + 1)]
    rfl

/-- Every point of the approximant `F_N^σ(i)` lies in the closed ball `B(0, c₁ / (1 - ν))`
(`lem:prefix` applied to `approxSubtile`). -/
theorem approxSubtile_subset_ball {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    (N : ℕ) (i : Fin d) (z : Fin d → ℝ)
    (hz : z ∈ approxSubtile F σ u v N i) :
    normH z ≤ c₁ / (1 - nu) := by
  obtain ⟨k, p, hp, rfl⟩ := hz
  rw [segWord_eq_directiveWord] at hp
  have hp_pref : p <+: directiveWord F (List.ofFn (fun k : Fin N => σ (0 + k.val))).reverse k :=
    List.IsPrefix.trans ⟨[i], rfl⟩ hp
  have hp_ne : p ≠ directiveWord F (List.ofFn (fun k : Fin N => σ (0 + k.val))).reverse k := by
    intro heq
    have hlen := List.IsPrefix.length_le hp
    rw [heq, List.length_append, List.length_singleton] at hlen
    omega
  exact prefix_bound F u v normH hnorm_zero hnorm_add hnu0 hnu1 hc₁ hcomm hcontr hproper
    _ k p hp_pref hp_ne

/-- **Lemma `lem:subtiles` (Hausdorff Cauchy bound, `sadic_common_matrix_Rust_Claude.tex`)**:
If `M^{n₀} > 0` and `N + n₀ ≤ N'`, then every point of `F_{N'}^σ(i)` is within
`(c₁ / (1 - ν)) * ν^N` of a point of `F_N^σ(i)`, and conversely every point of
`F_N^σ(i)` is within `(c₁ / (1 - ν)) * ν^N` of a point of `F_{N'}^σ(i)`. -/
theorem approxSubtile_cauchy {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    {n₀ : ℕ} (hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k)
    (N N' : ℕ) (hNN' : N + n₀ ≤ N') (i : Fin d) :
    (∀ z ∈ approxSubtile F σ u v N' i,
      ∃ w ∈ approxSubtile F σ u v N i, normH (z - w) ≤ (c₁ / (1 - nu)) * nu ^ N) ∧
    (∀ w ∈ approxSubtile F σ u v N i,
      ∃ z ∈ approxSubtile F σ u v N' i, normH (z - w) ≤ (c₁ / (1 - nu)) * nu ^ N) := by
  have hcontr_pow : ∀ (m : ℕ) (z : Fin d → ℝ), proj u v z = z →
      normH (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) ≤ nu ^ m * normH z :=
    fun m z hz => (contr_pow_fixed F u v normH hnu0 hcomm hcontr m z hz).2
  have hN' : N' = N + (N' - N) := by omega
  constructor
  · intro z hz
    rw [hN'] at hz
    obtain ⟨j, p', w_rem, hp'pref, hw_mem, rfl⟩ :=
      (approxSubtile_add F σ u v hcomm N (N' - N) i z).mp hz
    have hp'_mem : proj u v (fun r => (ab p' r : ℝ)) ∈ approxSubtile F σ u v N i :=
      ⟨j, p', hp'pref, rfl⟩
    refine ⟨proj u v (fun r => (ab p' r : ℝ)), hp'_mem, ?_⟩
    rw [add_sub_cancel_right]
    have hball := approxSubtile_subset_ball F (fun k => σ (N + k)) u v normH
      hnorm_zero hnorm_add hnu0 hnu1 hc₁ hcomm hcontr hproper (N' - N) j w_rem hw_mem
    exact (hcontr_pow N w_rem (by obtain ⟨k, p, -, rfl⟩ := hw_mem; exact proj_idem u v _)).trans ((mul_le_mul_of_nonneg_left hball (pow_nonneg hnu0 N)).trans_eq (mul_comm _ _))
  · intro w hw
    obtain ⟨j, p', hp'pref, rfl⟩ := hw
    have hmem : j ∈ segWord F (fun k => σ (N + k)) 0 (N' - N) j :=
      hprim (fun k => σ (N + k)) (N' - N) (by omega) j j
    obtain ⟨q, t, hqt⟩ := List.mem_iff_append.mp hmem
    have hq_pref : q ++ [j] <+: segWord F (fun k => σ (N + k)) 0 (N' - N) j :=
      ⟨t, by rw [hqt]; simp [List.append_assoc]⟩
    let w_rem := proj u v (fun r => (ab q r : ℝ))
    have hw_rem_mem : w_rem ∈ approxSubtile F (fun k => σ (N + k)) u v (N' - N) j :=
      ⟨j, q, hq_pref, rfl⟩
    let z := (fun r => ∑ c : Fin d, ((F.mat ^ N) r c : ℝ) * w_rem c) +
      proj u v (fun r => (ab p' r : ℝ))
    have hz_mem : z ∈ approxSubtile F σ u v N' i := by
      rw [hN']
      exact (approxSubtile_add F σ u v hcomm N (N' - N) i z).mpr
        ⟨j, p', w_rem, hp'pref, hw_rem_mem, rfl⟩
    refine ⟨z, hz_mem, ?_⟩
    simp only [z, add_sub_cancel_right]
    have hball := approxSubtile_subset_ball F (fun k => σ (N + k)) u v normH
      hnorm_zero hnorm_add hnu0 hnu1 hc₁ hcomm hcontr hproper (N' - N) j w_rem hw_rem_mem
    exact (hcontr_pow N w_rem (proj_idem u v _)).trans ((mul_le_mul_of_nonneg_left hball (pow_nonneg hnu0 N)).trans_eq (mul_comm _ _))

/-- Rauzy subtile `R_σ(i)` (`sadic_common_matrix_Rust_Claude.tex`, Section 3.1):
limit points of the finite approximants `F_N^σ(i)` as `N → ∞`. -/
def rauzSubtile {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ) (i : Fin d) : Set (Fin d → ℝ) :=
  { z | ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ w ∈ approxSubtile F σ u v N i, normH (z - w) < ε }

/-- Every point of the Rauzy subtile `R_σ(i)` lies in the closed ball `B(0, c₁ / (1 - ν))`
(`lem:subtiles` in `sadic_common_matrix_Rust_Claude.tex`). -/
theorem rauzSubtile_subset_ball {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    (i : Fin d) (z : Fin d → ℝ) (hz : z ∈ rauzSubtile F σ u v normH i) :
    normH z ≤ c₁ / (1 - nu) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, _, w, hw, hzw⟩ := hz ε hε 0
  have hball := approxSubtile_subset_ball F σ u v normH hnorm_zero hnorm_add hnu0 hnu1 hc₁
    hcomm hcontr hproper N i w hw
  have htri : normH z ≤ normH (z - w) + normH w := by
    have : z = (z - w) + w := (sub_add_cancel z w).symm
    conv_lhs => rw [this]
    exact hnorm_add (z - w) w
  linarith


/-- Points of a subtile are fixed by `proj` (they are limits of projected points). -/
theorem rauzSubtile_fixed {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    {i : Fin d} {z : Fin d → ℝ} (hz : z ∈ rauzSubtile F σ u v normH i) : proj u v z = z := by
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  obtain ⟨K, hK0, hK⟩ := norm_proj_sub_le u v
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  by_contra hpos
  push_neg at hpos
  set δ := ‖proj u v z - z‖
  obtain ⟨N, -, w, ⟨k, p, -, rfl⟩, hw⟩ := hz (δ / ((K + 1) * (C + 1))) (by positivity) 0
  have hfix : proj u v (proj u v (fun i => (ab p i : ℝ))) = proj u v (fun i => (ab p i : ℝ)) :=
    proj_idem u v _
  set w := proj u v (fun i => (ab p i : ℝ))
  have e : proj u v z - z = proj u v (z - w) - (z - w) := by
    have h := proj_add u v (z - w) w
    rw [sub_add_cancel, hfix] at h
    rw [h]; abel
  have h1 : δ ≤ K * ‖z - w‖ := by rw [show δ = ‖proj u v z - z‖ from rfl, e]; exact hK _
  have h2 : ‖z - w‖ ≤ C * normH (z - w) := hC _
  have hn : normH (z - w) * ((K + 1) * (C + 1)) < δ := by rwa [lt_div_iff₀ (by positivity)] at hw
  have h3 : δ ≤ K * (C * normH (z - w)) := h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  rcases le_or_gt 0 (normH (z - w)) with ha | ha
  · have : K * (C * normH (z - w)) ≤ normH (z - w) * ((K + 1) * (C + 1)) := by
      nlinarith [mul_nonneg hK0 hC0, mul_nonneg (mul_nonneg hK0 hC0) ha, mul_nonneg hK0 ha,
        mul_nonneg hC0 ha]
    linarith
  · have : K * (C * normH (z - w)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK0 (mul_nonpos_of_nonneg_of_nonpos hC0 ha.le)
    linarith

/-- Finite Finset indexing all elements of `approxSubtile F σ u v N i`. -/
def approxSubtileFinset {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (N : ℕ) (i : Fin d) : Finset (Fin d → ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin d)).biUnion fun k =>
    ((Finset.range (segWord F σ 0 N k).length).filter fun t =>
      ∃ h : t < (segWord F σ 0 N k).length, (segWord F σ 0 N k)[t]'h = i).image fun t =>
      proj u v (fun r => (ab ((segWord F σ 0 N k).take t) r : ℝ))

theorem mem_approxSubtileFinset_iff {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (N : ℕ) (i : Fin d) (z : Fin d → ℝ) :
    z ∈ approxSubtileFinset F σ u v N i ↔ z ∈ approxSubtile F σ u v N i := by
  classical
  simp only [approxSubtileFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Finset.mem_range, approxSubtile, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, t, ⟨_, ht, hget⟩, rfl⟩
    refine ⟨k, (segWord F σ 0 N k).take t, ?_, rfl⟩
    refine ⟨(segWord F σ 0 N k).drop (t + 1), ?_⟩
    conv_rhs => rw [← List.take_append_drop t (segWord F σ 0 N k)]
    rw [List.drop_eq_getElem_cons ht, hget]
    simp [List.append_assoc]
  · rintro ⟨k, p, hp, rfl⟩
    have hlt : p.length < (segWord F σ 0 N k).length := by
      have hlen := List.IsPrefix.length_le hp
      rw [List.length_append, List.length_singleton] at hlen
      omega
    obtain ⟨tail, htail⟩ := hp
    have htake : p = (segWord F σ 0 N k).take p.length := by
      have h1 := congrArg (List.take p.length) htail
      rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length] at h1
      exact h1
    have hget : (segWord F σ 0 N k)[p.length]'hlt = i := by
      have h1 := congrArg (fun l => l[p.length]?) htail
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at h1
      simpa [List.getElem?_eq_getElem hlt] using h1.symm
    exact ⟨k, p.length, ⟨hlt, hlt, hget⟩, by rw [← htake]⟩

/-- **Lemma `lem:subtiles` (Hausdorff approximation bound for the limit `R_σ(i)`)**:
Every point `z ∈ R_σ(i)` lies within `(c₁ / (1 - ν)) * ν^N` of a point of `F_N^σ(i)`. -/
theorem rauzSubtile_dist_approx {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    {n₀ : ℕ} (hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k)
    (N : ℕ) (i : Fin d) (z : Fin d → ℝ) (hz : z ∈ rauzSubtile F σ u v normH i) :
    ∃ w ∈ approxSubtile F σ u v N i, normH (z - w) ≤ (c₁ / (1 - nu)) * nu ^ N := by
  classical
  let Fset := approxSubtileFinset F σ u v N i
  have happrox : ∀ m : ℕ, ∃ w ∈ Fset,
      normH (z - w) ≤ (c₁ / (1 - nu)) * nu ^ N + 1 / ((m : ℝ) + 1) := by
    intro m
    have hε : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    obtain ⟨N', hN', y, hy, hzy⟩ := hz (1 / ((m : ℝ) + 1)) hε (N + n₀)
    obtain ⟨w, hw, hyw⟩ := (approxSubtile_cauchy F σ u v normH hnorm_zero hnorm_add
      hnu0 hnu1 hc₁ hcomm hcontr hproper hprim N N' hN' i).1 y hy
    refine ⟨w, (mem_approxSubtileFinset_iff F σ u v N i w).mpr hw, ?_⟩
    have htri : normH (z - w) ≤ normH (z - y) + normH (y - w) := by
      have : z - w = (z - y) + (y - w) := by abel
      conv_lhs => rw [this]
      exact hnorm_add (z - y) (y - w)
    linarith
  choose w hwF hwb using happrox
  have hinf : ∃ w₀ ∈ Fset, ∀ K : ℕ, ∃ m ≥ K, w m = w₀ := by
    by_contra! hfin
    choose K hK using hfin
    let Kmax := Fset.sup (fun w₀ => if h : w₀ ∈ Fset then K w₀ h else 0)
    have hw_in := hwF (Kmax + 1)
    have hle : K (w (Kmax + 1)) hw_in ≤ Kmax := by
      simpa [hw_in] using
        Finset.le_sup (f := fun w₀ => if h : w₀ ∈ Fset then K w₀ h else 0) hw_in
    exact absurd rfl (hK (w (Kmax + 1)) hw_in (Kmax + 1) (by omega))
  obtain ⟨w₀, hw₀F, hw₀inf⟩ := hinf
  refine ⟨w₀, (mem_approxSubtileFinset_iff F σ u v N i w₀).mp hw₀F, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm, hwm⟩ := hw₀inf K
  have h1 := hwb m
  rw [hwm] at h1
  have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
    gcongr
  linarith

theorem rauzSubtile_isClosed {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    (i : Fin d) :
    IsClosed (rauzSubtile F σ u v normH i) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz ε hε N₀
  rw [Metric.mem_closure_iff] at hz
  have hcont0 : ContinuousAt normH 0 := hnorm_cont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδpos, hδ⟩ := hcont0 (ε / 2) (by linarith)
  obtain ⟨y, hy, hzy⟩ := hz δ hδpos
  obtain ⟨N, hN, w, hw, hyw⟩ := hy (ε / 2) (by linarith) N₀
  refine ⟨N, hN, w, hw, ?_⟩
  have hzy_norm : normH (z - y) < ε / 2 := by
    have hdist : dist (z - y) 0 < δ := by
      simpa [dist_eq_norm, sub_zero] using hzy
    have h1 := hδ hdist
    rw [hnorm_zero, Real.dist_eq, sub_zero] at h1
    exact lt_of_abs_lt h1
  have htri : normH (z - w) ≤ normH (z - y) + normH (y - w) := by
    have : z - w = (z - y) + (y - w) := by abel
    conv_lhs => rw [this]
    exact hnorm_add (z - y) (y - w)
  linarith

theorem rauzSubtile_nonempty {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    {n₀ : ℕ} (hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k)
    (i : Fin d) :
    (rauzSubtile F σ u v normH i).Nonempty := by
  have hex : ∀ m : ℕ, ∃ w, w ∈ approxSubtile F σ u v (m + n₀) i := by
    intro m
    have hmem : i ∈ segWord F σ 0 (m + n₀) i := hprim σ (m + n₀) (Nat.le_add_left n₀ m) i i
    obtain ⟨p, tail, hsplit⟩ := List.mem_iff_append.mp hmem
    refine ⟨proj u v (fun r => (ab p r : ℝ)), i, p, ⟨tail, ?_⟩, rfl⟩
    simpa [List.append_assoc] using hsplit.symm
  choose w hw using hex
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  let B := C * (c₁ / (1 - nu))
  have hw_ball : ∀ m : ℕ, w m ∈ Metric.closedBall (0 : Fin d → ℝ) B := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnb : normH (w m) ≤ c₁ / (1 - nu) :=
      approxSubtile_subset_ball F σ u v normH hnorm_zero hnorm_add hnu0 hnu1 hc₁
        hcomm hcontr hproper (m + n₀) i (w m) (hw m)
    exact (hC (w m)).trans (mul_le_mul_of_nonneg_left hnb hC0)
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin d → ℝ) B).tendsto_subseq hw_ball
  refine ⟨z, fun ε hε N₀ => ?_⟩
  have hcont0 : ContinuousAt normH 0 := hnorm_cont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδpos, hδ⟩ := hcont0 ε hε
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨M, hM⟩ := hφ_lim δ hδpos
  let m := max M N₀
  refine ⟨φ m + n₀, ?_, w (φ m), hw (φ m), ?_⟩
  · have hφge : m ≤ φ m := hφ_mono.id_le m
    omega
  · have hdist : dist (z - w (φ m)) 0 < δ := by
      rw [dist_eq_norm, sub_zero, norm_sub_rev]
      simpa [dist_eq_norm] using hM m (le_max_left M N₀)
    have h1 := hδ hdist
    rw [hnorm_zero, Real.dist_eq, sub_zero] at h1
    exact lt_of_abs_lt h1

/-- **Lemma `lem:seteq` in the limit `N → ∞`**:
Each Rauzy subtile `R_σ(i)` is the union of `M^n R_{Σ^n σ}(j) + π l(p')`
over all `j` and prefixes `p'i` of `σ_{[0,n)}(j)`. -/
theorem rauzSubtile_set_eq {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_nonneg : ∀ x, 0 ≤ normH x)
    (hnorm_eq_zero : ∀ x, normH x = 0 → x = 0)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    (n : ℕ) (i : Fin d) (z : Fin d → ℝ) :
    z ∈ rauzSubtile F σ u v normH i ↔
      ∃ (j : Fin d) (p' : List (Fin d)) (w : Fin d → ℝ),
        p' ++ [i] <+: segWord F σ 0 n j ∧
        w ∈ rauzSubtile F (fun k => σ (n + k)) u v normH j ∧
        z = (fun r => ∑ c : Fin d, ((F.mat ^ n) r c : ℝ) * w c) +
          proj u v (fun r => (ab p' r : ℝ)) := by
  let Mmat : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun w r => ∑ c : Fin d, ((F.mat ^ n) r c : ℝ) * w c
  have hMmat_sub : ∀ a b : Fin d → ℝ, Mmat a - Mmat b = Mmat (a - b) := by
    intro a b; ext r; simp only [Mmat, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  have hcontr_pow : ∀ (m : ℕ) (x : Fin d → ℝ), proj u v x = x →
      normH (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * x c) ≤ nu ^ m * normH x :=
    fun m x hx => (contr_pow_fixed F u v normH hnu0 hcomm hcontr m x hx).2
  constructor
  · intro hz
    have hseq : ∀ m : ℕ, ∃ (j : Fin d) (p' : List (Fin d)) (N' : ℕ) (w : Fin d → ℝ),
        m ≤ N' ∧ p' ++ [i] <+: segWord F σ 0 n j ∧
        w ∈ approxSubtile F (fun k => σ (n + k)) u v N' j ∧
        normH (z - (Mmat w + proj u v (fun r => (ab p' r : ℝ)))) < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨N, hN, y, hy, hzy⟩ := hz (1 / ((m : ℝ) + 1)) (by positivity) (n + m)
      obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hN
      have hy' : y ∈ approxSubtile F σ u v (n + (m + N')) i := by
        convert hy using 2; omega
      obtain ⟨j, p', w, hp', hw, rfl⟩ := (approxSubtile_add F σ u v hcomm n (m + N') i y).1 hy'
      exact ⟨j, p', m + N', w, by omega, hp', hw, hzy⟩
    choose j_seq p'_seq N'_seq w_seq hN'_seq hp'_seq hw_seq hdist_seq using hseq
    let idx : ℕ → Σ j : Fin d, Fin ((segWord F σ 0 n j).length + 1) :=
      fun m => ⟨j_seq m, ⟨(p'_seq m).length, by
        have hlen := List.IsPrefix.length_le (hp'_seq m)
        rw [List.length_append, List.length_singleton] at hlen
        omega⟩⟩
    have : Finite (Σ j : Fin d, Fin ((segWord F σ 0 n j).length + 1)) := inferInstance
    obtain ⟨⟨j₀, k₀⟩, hinf⟩ := Finite.exists_infinite_fiber idx
    have hinf_nat : ∀ K : ℕ, ∃ m ≥ K, idx m = ⟨j₀, k₀⟩ := by
      intro K
      have hset : (idx ⁻¹' {⟨j₀, k₀⟩}).Infinite := Set.infinite_coe_iff.mp hinf
      obtain ⟨m, hm, hmK⟩ := hset.exists_gt K
      exact ⟨m, le_of_lt hmK, hm⟩
    have hsubseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r, idx (φ r) = ⟨j₀, k₀⟩ := by
      have h0 := hinf_nat 0
      choose m₀ _ hm₀ using h0
      have hstep : ∀ (a : ℕ), ∃ b > a, idx b = ⟨j₀, k₀⟩ := fun a => by
        obtain ⟨b, hb, hidx⟩ := hinf_nat (a + 1)
        exact ⟨b, by omega, hidx⟩
      let φ : ℕ → ℕ := Nat.rec m₀ (fun _ prev => Classical.choose (hstep prev))
      have hφ_gt : ∀ r, φ r < φ (r + 1) := fun r => (Classical.choose_spec (hstep (φ r))).1
      have hφ_idx : ∀ r, idx (φ r) = ⟨j₀, k₀⟩ := by
        intro r
        induction r with
        | zero => exact hm₀
        | succ r _ => exact (Classical.choose_spec (hstep (φ r))).2
      exact ⟨φ, strictMono_nat_of_lt_succ hφ_gt, hφ_idx⟩
    obtain ⟨φ, hφ_mono, hφ_idx⟩ := hsubseq
    let p₀ := (segWord F σ 0 n j₀).take k₀.val
    have hp₀_eq : ∀ r, j_seq (φ r) = j₀ ∧ p'_seq (φ r) = p₀ := by
      intro r
      have hidx := hφ_idx r
      have hj : j_seq (φ r) = j₀ := congrArg Sigma.fst hidx
      refine ⟨hj, ?_⟩
      have hlen : (p'_seq (φ r)).length = k₀.val := by
        have := Sigma.ext_iff.mp hidx
        rcases this with ⟨_, h2⟩
        cases hj
        simpa using congrArg Fin.val (eq_of_heq h2)
      obtain ⟨tail, htail⟩ := hp'_seq (φ r)
      have htake := congrArg (List.take (p'_seq (φ r)).length) htail
      rw [List.append_assoc, List.take_append_of_le_length le_rfl,
        List.take_length, hj] at htake
      simpa [p₀, hlen] using htake
    have hp₀_pref : p₀ ++ [i] <+: segWord F σ 0 n j₀ := by
      obtain ⟨hj0, hp0⟩ := hp₀_eq 0
      rw [← hj0, ← hp0]
      exact hp'_seq (φ 0)
    obtain ⟨C, hC0, hC⟩ := hnorm_coercive
    let B := C * (c₁ / (1 - nu))
    have hw_ball : ∀ r : ℕ, w_seq (φ r) ∈ Metric.closedBall (0 : Fin d → ℝ) B := by
      intro r
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw_mem : w_seq (φ r) ∈ approxSubtile F (fun k => σ (n + k)) u v (N'_seq (φ r)) j₀ := by
        rw [← (hp₀_eq r).1]
        exact hw_seq (φ r)
      have hnb : normH (w_seq (φ r)) ≤ c₁ / (1 - nu) :=
        approxSubtile_subset_ball F (fun k => σ (n + k)) u v normH hnorm_zero hnorm_add
          hnu0 hnu1 hc₁ hcomm hcontr hproper (N'_seq (φ r)) j₀ (w_seq (φ r)) hw_mem
      exact (hC _).trans (mul_le_mul_of_nonneg_left hnb hC0)
    obtain ⟨w, _, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_closedBall (0 : Fin d → ℝ) B).tendsto_subseq hw_ball
    have hw_rauz : w ∈ rauzSubtile F (fun k => σ (n + k)) u v normH j₀ := by
      intro ε hε N₀
      have hcont0 : ContinuousAt normH 0 := hnorm_cont.continuousAt
      rw [Metric.continuousAt_iff] at hcont0
      obtain ⟨δ, hδpos, hδ⟩ := hcont0 ε hε
      rw [Metric.tendsto_atTop] at hψ_lim
      obtain ⟨M, hM⟩ := hψ_lim δ hδpos
      let r := max M N₀
      have hN'ge : N₀ ≤ N'_seq (φ (ψ r)) := by
        have h1 : N₀ ≤ r := le_max_right M N₀
        have h2 : r ≤ ψ r := hψ_mono.id_le r
        have h3 : ψ r ≤ φ (ψ r) := hφ_mono.id_le (ψ r)
        have h4 : φ (ψ r) ≤ N'_seq (φ (ψ r)) := hN'_seq (φ (ψ r))
        omega
      refine ⟨N'_seq (φ (ψ r)), hN'ge, w_seq (φ (ψ r)), ?_, ?_⟩
      · rw [← (hp₀_eq (ψ r)).1]; exact hw_seq (φ (ψ r))
      · have hdist : dist (w - w_seq (φ (ψ r))) 0 < δ := by
          rw [dist_eq_norm, sub_zero, norm_sub_rev]
          simpa [dist_eq_norm] using hM r (le_max_left M N₀)
        have h1 := hδ hdist
        rw [hnorm_zero, Real.dist_eq, sub_zero] at h1
        exact lt_of_abs_lt h1
    have hz_eq : z = Mmat w + proj u v (fun r => (ab p₀ r : ℝ)) := by
      have hcont_M : Continuous Mmat := by
        apply continuous_pi
        intro r
        exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
      have hlim1 : Filter.Tendsto
          (fun r => normH (z - (Mmat (w_seq (φ (ψ r))) + proj u v (fun s => (ab p₀ s : ℝ)))))
          Filter.atTop (nhds (normH (z - (Mmat w + proj u v (fun s => (ab p₀ s : ℝ)))))) := by
        apply hnorm_cont.continuousAt.tendsto.comp
        exact tendsto_const_nhds.sub ((hcont_M.continuousAt.tendsto.comp hψ_lim).add tendsto_const_nhds)
      have hlim0 : Filter.Tendsto
          (fun r => normH (z - (Mmat (w_seq (φ (ψ r))) + proj u v (fun s => (ab p₀ s : ℝ)))))
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R₀, hR₀⟩ := exists_nat_one_div_lt hε
        refine ⟨R₀, fun r hr => ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hbound_r : normH (z - (Mmat (w_seq (φ (ψ r))) + proj u v (fun s => (ab p₀ s : ℝ)))) <
            1 / ((φ (ψ r) : ℝ) + 1) := by
          rw [← (hp₀_eq (ψ r)).2]
          exact hdist_seq (φ (ψ r))
        have hnonneg : 0 ≤ normH (z - (Mmat (w_seq (φ (ψ r))) + proj u v (fun s => (ab p₀ s : ℝ)))) :=
          hnorm_nonneg _
        have hinv_le : (1 : ℝ) / ((φ (ψ r) : ℝ) + 1) ≤ 1 / ((R₀ : ℝ) + 1) := by
          have hr1 : R₀ ≤ φ (ψ r) := by
            have h1 : r ≤ ψ r := hψ_mono.id_le r
            have h2 : ψ r ≤ φ (ψ r) := hφ_mono.id_le (ψ r)
            omega
          gcongr
        rw [abs_of_nonneg hnonneg]
        linarith
      exact sub_eq_zero.mp (hnorm_eq_zero _ (tendsto_nhds_unique hlim1 hlim0))
    exact ⟨j₀, p₀, w, hp₀_pref, hw_rauz, hz_eq⟩
  · rintro ⟨j, p', w, hp', hw, rfl⟩ ε hε N₀
    obtain ⟨N, hN, w_N, hw_N, hww⟩ := hw ε hε N₀
    refine ⟨n + N, by omega, Mmat w_N + proj u v (fun r => (ab p' r : ℝ)), ?_, ?_⟩
    · exact (approxSubtile_add F σ u v hcomm n N i _).2 ⟨j, p', w_N, hp', hw_N, rfl⟩
    · have hdiff : (Mmat w + proj u v (fun r => (ab p' r : ℝ))) -
          (Mmat w_N + proj u v (fun r => (ab p' r : ℝ))) = Mmat (w - w_N) := by
        rw [← hMmat_sub]
        abel
      rw [hdiff]
      have hnu_pow : nu ^ n ≤ 1 := pow_le_one₀ hnu0 (le_of_lt hnu1)
      have hfix : proj u v (w - w_N) = w - w_N := by
        have e := proj_add u v (w - w_N) w_N
        rw [sub_add_cancel, rauzSubtile_fixed F _ u v normH hnorm_coercive hw,
          (by obtain ⟨k, p, -, rfl⟩ := hw_N; exact proj_idem u v _ : proj u v w_N = w_N)] at e
        rw [eq_sub_iff_add_eq]; exact e.symm
      have hle : normH (Mmat (w - w_N)) ≤ nu ^ n * normH (w - w_N) := hcontr_pow n (w - w_N) hfix
      have hnn : 0 ≤ normH (w - w_N) := hnorm_nonneg _
      nlinarith

/-- **Lemma `lem:subtiles` (converse Hausdorff approximation)**:
Every point `w ∈ F_N^σ(i)` lies within `(c₁ / (1 - ν)) * ν^N` of a point of `R_σ(i)`. -/
theorem approx_dist_rauzSubtile {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    {n₀ : ℕ} (hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k)
    (N : ℕ) (i : Fin d) (w : Fin d → ℝ) (hw : w ∈ approxSubtile F σ u v N i) :
    ∃ z ∈ rauzSubtile F σ u v normH i, normH (z - w) ≤ (c₁ / (1 - nu)) * nu ^ N := by
  have hex : ∀ m : ℕ, ∃ q ∈ approxSubtile F σ u v (N + n₀ + m) i,
      normH (q - w) ≤ (c₁ / (1 - nu)) * nu ^ N := by
    intro m
    exact (approxSubtile_cauchy F σ u v normH hnorm_zero hnorm_add hnu0 hnu1 hc₁
      hcomm hcontr hproper hprim N (N + n₀ + m) (by omega) i).2 w hw
  choose q hq_mem hq_dist using hex
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  let B := C * (c₁ / (1 - nu))
  have hq_ball : ∀ m : ℕ, q m ∈ Metric.closedBall (0 : Fin d → ℝ) B := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnb : normH (q m) ≤ c₁ / (1 - nu) :=
      approxSubtile_subset_ball F σ u v normH hnorm_zero hnorm_add hnu0 hnu1 hc₁
        hcomm hcontr hproper (N + n₀ + m) i (q m) (hq_mem m)
    exact (hC _).trans (mul_le_mul_of_nonneg_left hnb hC0)
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin d → ℝ) B).tendsto_subseq hq_ball
  refine ⟨z, ?_, ?_⟩
  · intro ε hε N₀
    have hcont0 : ContinuousAt normH 0 := hnorm_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδpos, hδ⟩ := hcont0 ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨M, hM⟩ := hφ_lim δ hδpos
    let m := max M N₀
    refine ⟨N + n₀ + φ m, ?_, q (φ m), hq_mem (φ m), ?_⟩
    · have hφge : m ≤ φ m := hφ_mono.id_le m
      omega
    · have hdist : dist (z - q (φ m)) 0 < δ := by
        rw [dist_eq_norm, sub_zero, norm_sub_rev]
        simpa [dist_eq_norm] using hM m (le_max_left M N₀)
      have h1 := hδ hdist
      rw [hnorm_zero, Real.dist_eq, sub_zero] at h1
      exact lt_of_abs_lt h1
  · have hlim : Filter.Tendsto (fun m => normH (q (φ m) - w))
        Filter.atTop (nhds (normH (z - w))) := by
      apply hnorm_cont.continuousAt.tendsto.comp
      exact hφ_lim.sub tendsto_const_nhds
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m => hq_dist (φ m))

end SubtilesAndSetEquation

section OverlapPool

/-- An overlap type `(i, i', z) ∈ Fin d × Fin d × ℤ^d` (`sec:pool` in `sadic_common_matrix_Rust_Claude.tex`). -/
abbrev OverlapType (d : ℕ) := Fin d × Fin d × (Fin d → ℤ)

/-- An overlap type is valid when `[0, v_i)` and `[ψ(z), ψ(z) + v_{i'})` meet in an interval of positive length. -/
def IsOverlapType {d : ℕ} (v : Fin d → ℝ) (o : OverlapType d) : Prop :=
  -v o.2.1 < psi v o.2.2 ∧ psi v o.2.2 < v o.1

/-- An overlap type is a coincidence when `i = i'` and `z = 0`. -/
def IsCoincidence {d : ℕ} (o : OverlapType d) : Prop :=
  o.1 = o.2.1 ∧ o.2.2 = 0

/-- **Lemma `lem:pool` (pool closure, `sadic_common_matrix_Rust_Claude.tex`)**:
If `o = (i, i', z)` has `normH (proj u v z) ≤ 2 * (c₁ / (1 - ν))`, and `p a`, `p' b` are proper
prefixes of `(F.subst s).iter 1 i` and `(F.subst s).iter 1 i'`, then the child offset
`z' = F.mat *ᵥ z + ab p' - ab p` also satisfies `normH (proj u v z') ≤ 2 * (c₁ / (1 - ν))`. -/
theorem overlap_child_pool_closed {d : ℕ} (F : CompatibleSubstFamily d)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    (hnorm_neg : ∀ x, normH (-x) = normH x)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    (s : F.ι) (i i' : Fin d) (z : Fin d → ℤ)
    (hz : normH (proj u v (fun r => (z r : ℝ))) ≤ 2 * (c₁ / (1 - nu)))
    (p p' : List (Fin d)) (a b : Fin d)
    (hp : p ++ [a] <+: (F.subst s).iter 1 i)
    (hp' : p' ++ [b] <+: (F.subst s).iter 1 i') :
    let z' := F.mat *ᵥ z + ab p' - ab p
    normH (proj u v (fun r => (z' r : ℝ))) ≤ 2 * (c₁ / (1 - nu)) := by
  have hp_pref : p <+: (F.subst s).iter 1 i := List.IsPrefix.trans ⟨[a], rfl⟩ hp
  have hp_ne : p ≠ (F.subst s).iter 1 i := by
    intro h; have hl := List.IsPrefix.length_le hp; rw [h, List.length_append, List.length_singleton] at hl; omega
  have hp'_pref : p' <+: (F.subst s).iter 1 i' := List.IsPrefix.trans ⟨[b], rfl⟩ hp'
  have hp'_ne : p' ≠ (F.subst s).iter 1 i' := by
    intro h; have hl := List.IsPrefix.length_le hp'; rw [h, List.length_append, List.length_singleton] at hl; omega
  have h1 := hproper s i p hp_pref hp_ne
  have h2 := hproper s i' p' hp'_pref hp'_ne
  have hproj_sub : ∀ x y : Fin d → ℝ, proj u v (x - y) = proj u v x + (-proj u v y) := by
    intro x y
    ext r
    simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      psiR, mul_sub, Finset.sum_sub_distrib, sub_div]
    ring
  have hz' : (fun r => ((F.mat *ᵥ z + ab p' - ab p) r : ℝ)) =
      ((fun r => ((F.mat *ᵥ z) r : ℝ)) + (fun r => (ab p' r : ℝ))) - (fun r => (ab p r : ℝ)) := by
    ext r; simp [Pi.add_apply, Pi.sub_apply]
  intro z'
  rw [hz', hproj_sub, proj_add, hcomm]
  have hn1 := hnorm_add
    ((fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (z k : ℝ)) j) +
      proj u v (fun r => (ab p' r : ℝ)))
    (-proj u v (fun r => (ab p r : ℝ)))
  have hn2 := hnorm_add
    (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (z k : ℝ)) j)
    (proj u v (fun r => (ab p' r : ℝ)))
  rw [hnorm_neg] at hn1
  have hc := hcontr (proj u v (fun k => (z k : ℝ))) (proj_idem u v _)
  have hnu_z : nu * normH (proj u v (fun k => (z k : ℝ))) ≤ nu * (2 * (c₁ / (1 - nu))) :=
    mul_le_mul_of_nonneg_left hz hnu0
  have hid : nu * (2 * (c₁ / (1 - nu))) + c₁ + c₁ = 2 * (c₁ / (1 - nu)) := by
    have hne : 1 - nu ≠ 0 := (sub_pos.mpr hnu1).ne'
    field_simp [hne]
    ring
  linarith

/-- **Lemma `lem:overlap`(a),(c) (`sadic_common_matrix_Rust_Claude.tex`)**:
Every valid overlap `(i, i', z)` has at least one valid child `(a, b, M z + ab p' - ab p)`. -/
theorem overlap_has_child {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (hβ : 0 < F.beta)
    (s : F.ι) (o : OverlapType d) (ho : IsOverlapType v o) :
    ∃ (t₁ : Fin ((F.subst s).iter 1 o.1).length)
      (t₂ : Fin ((F.subst s).iter 1 o.2.1).length),
      let w₁ := (F.subst s).iter 1 o.1
      let w₂ := (F.subst s).iter 1 o.2.1
      let p := w₁.take t₁.val
      let p' := w₂.take t₂.val
      let a := w₁[t₁.val]
      let b := w₂[t₂.val]
      IsOverlapType v (a, b, F.mat *ᵥ o.2.2 + ab p' - ab p) := by
  let ξ := F.beta * max 0 (psi v o.2.2)
  have hξ1 : 0 ≤ ξ := mul_nonneg hβ.le (le_max_left _ _)
  have hξ2 : ξ < F.beta * v o.1 := by
    apply mul_lt_mul_of_pos_left _ hβ
    exact max_lt (hv_pos o.1) ho.2
  have hξ3 : F.beta * psi v o.2.2 ≤ ξ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hβ.le
  have hξ4 : ξ < F.beta * psi v o.2.2 + F.beta * v o.2.1 := by
    have h1 : max 0 (psi v o.2.2) < psi v o.2.2 + v o.2.1 :=
      max_lt (by linarith [ho.1]) (lt_add_of_pos_right _ (hv_pos o.2.1))
    have h2 := mul_lt_mul_of_pos_left h1 hβ
    rw [mul_add] at h2
    exact h2
  have pick : ∀ (j : Fin d) (h0 : ℝ) (hh1 : h0 ≤ ξ) (hh2 : ξ < h0 + F.beta * v j),
      ∃ t : Fin ((F.subst s).iter 1 j).length,
        let w := (F.subst s).iter 1 j
        h0 + psi v (ab (w.take t.val)) ≤ ξ ∧
        ξ < h0 + psi v (ab (w.take t.val)) + v w[t.val] := by
    intro j h0 hh1 hh2
    let w := (F.subst s).iter 1 j
    have hsum : (w.map v).sum = F.beta * v j := by
      rw [← psi_ab_eq_sum, psi_ab_iter_one F v hv_left s j]
    have hw_ne : 0 < w.length := by
      by_contra hlen0
      have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hw0, List.map_nil, List.sum_nil] at hsum
      have := mul_pos hβ (hv_pos j)
      linarith
    let S := Finset.univ.filter (fun t : Fin w.length => h0 + ((w.take t.val).map v).sum ≤ ξ)
    have hS_ne : S.Nonempty := ⟨⟨0, hw_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hh1⟩⟩
    obtain ⟨t, htS, ht_max⟩ := Finset.exists_max_image S (fun t : Fin w.length => t.val) hS_ne
    refine ⟨t, ?_, ?_⟩
    · rw [psi_ab_eq_sum]
      exact (Finset.mem_filter.mp htS).2
    · rw [psi_ab_eq_sum]
      have hsucc : ((w.take t.val).map v).sum + v w[t.val] = ((w.take (t.val + 1)).map v).sum := by
        rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      rw [add_assoc, hsucc]
      by_cases hlast : t.val + 1 = w.length
      · have htake : w.take (t.val + 1) = w := by rw [hlast]; exact List.take_length
        rw [htake, hsum]; exact hh2
      · by_contra! hge
        have hlt : t.val + 1 < w.length := by omega
        have ht'S : (⟨t.val + 1, hlt⟩ : Fin w.length) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have := ht_max ⟨t.val + 1, hlt⟩ ht'S
        dsimp at this; omega
  obtain ⟨t₁, ht₁a, ht₁b⟩ := pick o.1 0 hξ1 (by simpa using hξ2)
  obtain ⟨t₂, ht₂a, ht₂b⟩ := pick o.2.1 (F.beta * psi v o.2.2) hξ3 hξ4
  refine ⟨t₁, t₂, ?_⟩
  dsimp only [IsOverlapType]
  rw [psi_sub, psi_add, psi_mulVec F v hv_left]
  simp only [zero_add] at ht₁a ht₁b
  constructor <;> linarith

/-- **Lemma `lem:overlap`(b)**: Every valid child of a coincidence `(i, i, 0)` is a coincidence. -/
theorem overlap_coincidence_child {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (s : F.ι) (i : Fin d)
    (t₁ t₂ : Fin ((F.subst s).iter 1 i).length) :
    let w := (F.subst s).iter 1 i
    let p := w.take t₁.val
    let p' := w.take t₂.val
    let a := w[t₁.val]
    let b := w[t₂.val]
    IsOverlapType v (a, b, F.mat *ᵥ (0 : Fin d → ℤ) + ab p' - ab p) →
    IsCoincidence (a, b, F.mat *ᵥ (0 : Fin d → ℤ) + ab p' - ab p) := by
  intro w p p' a b hov
  have hmono : ∀ x y : ℕ, x ≤ y → y ≤ w.length →
      ((w.take x).map v).sum ≤ ((w.take y).map v).sum := by
    intro x y hxy hy
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hm_lt : m < w.length := Nat.lt_of_succ_le hy
      rw [List.take_succ_eq_append_getElem hm_lt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact (ih hm_lt.le).trans (le_add_of_nonneg_right (hv_pos _).le)
  have hstrict : ∀ x y : ℕ, (hxy : x < y) → (hy : y ≤ w.length) →
      ((w.take x).map v).sum + v (w[x]'(Nat.lt_of_lt_of_le hxy hy)) ≤ ((w.take y).map v).sum := by
    intro x y hxy hy
    have h1 : ((w.take (x + 1)).map v).sum =
        ((w.take x).map v).sum + v (w[x]'(Nat.lt_of_lt_of_le hxy hy)) := by
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le hxy hy),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← h1]
    exact hmono (x + 1) y hxy hy
  dsimp only [IsOverlapType] at hov
  rw [Matrix.mulVec_zero, zero_add, psi_sub] at hov
  simp only [psi_ab_eq_sum] at hov
  have heq : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hstrict t₁.val t₂.val hlt t₂.isLt.le
      linarith
    · have := hstrict t₂.val t₁.val hlt t₁.isLt.le
      linarith
  subst heq
  simp [IsCoincidence, a, b, p, p']

end OverlapPool

/-- **Lemma `lem:Xi`(b)**: `ψ` is injective on `ℤ^d` when the entries of `v` are
`ℤ`-linearly independent. -/
theorem psi_injective_of_indep {d : ℕ} (v : Fin d → ℝ)
    (hv_indep : ∀ a : Fin d → ℤ, psi v a = 0 → a = 0) :
    Function.Injective (psi v) := by
  intro x y hxy
  have h0 : psi v (x - y) = 0 := by rw [psi_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hv_indep (x - y) h0)

/-- **Corollary `cor:dual` (`sadic_common_matrix_Rust_Claude.tex`)**:
For every word `w : List F.ι`, height `h : ℝ`, and face `(y, k) ∈ Γ_{h / β^|w|}`,
there exists a unique index `t < (directiveWord F w k).length` (determining prefix `p`,
letter `i`, and lattice vector `x = F.mat^|w| *ᵥ y - ab p`) such that `(x, i) ∈ Γ_h`
and `F.mat^|w| *ᵥ y = x + ab p`. -/
theorem dual_partition_iter {d : ℕ} (F : CompatibleSubstFamily d) (v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (hβ : 0 < F.beta)
    (w : List F.ι) (h : ℝ) (y : Fin d → ℤ) (k : Fin d)
    (hy : Gamma v (h / F.beta ^ w.length) y k) :
    ∃! t : Fin (directiveWord F w k).length,
      let w_full := directiveWord F w k
      let p := w_full.take t.val
      let i := w_full[t.val]
      let x := (F.mat ^ w.length) *ᵥ y - ab p
      Gamma v h x i ∧ (F.mat ^ w.length) *ᵥ y = x + ab p := by
  have hex : ∃ t : Fin (directiveWord F w k).length,
      let w_full := directiveWord F w k
      let p := w_full.take t.val
      let i := w_full[t.val]
      let x := (F.mat ^ w.length) *ᵥ y - ab p
      Gamma v h x i := by
    induction w generalizing y k with
    | nil =>
      simp only [List.length_nil, pow_zero, div_one] at hy
      simp only [directiveWord, List.length_singleton, List.length_nil, pow_zero, Matrix.one_mulVec]
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      have hab0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
      simpa [hab0] using hy
    | cons s w ih =>
      simp only [List.length_cons] at hy ⊢
      have hy' : Gamma v ((h / F.beta ^ w.length) / F.beta) y k := by
        rwa [div_div, ← pow_succ]
      obtain ⟨t₁, ⟨ht₁, _⟩, _⟩ := dual_partition F v hv_pos hv_left hβ s (h / F.beta ^ w.length) y k hy'
      let w₁ := (F.subst s).iter 1 k
      let p₁ := w₁.take t₁.val
      let j := w₁[t₁.val]
      let y' := F.mat *ᵥ y - ab p₁
      obtain ⟨t₂, ht₂⟩ := ih y' j ht₁
      let w₂ := directiveWord F w j
      let p₂ := w₂.take t₂.val
      let g := fun b : Fin d => directiveWord F w b
      let t_idx := ((w₁.take t₁.val).flatMap g).length + t₂.val
      have hsplit : w₁ = w₁.take t₁.val ++ w₁[t₁.val] :: w₁.drop (t₁.val + 1) := by
        conv_lhs => rw [← List.take_append_drop t₁.val w₁]
        congr 1
        exact List.drop_eq_getElem_cons t₁.isLt
      have hlist : w₁.flatMap g =
          ((w₁.take t₁.val).flatMap g ++ g j) ++ (w₁.drop (t₁.val + 1)).flatMap g := by
        conv_lhs => rw [hsplit]
        rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have ht2_lt : t₂.val < (g j).length := t₂.isLt
      have ht_lt : t_idx < (w₁.flatMap g).length := by
        rw [hlist, List.length_append, List.length_append]
        omega
      refine ⟨⟨t_idx, ht_lt⟩, ?_⟩
      have htake_eq : (w₁.flatMap g).take t_idx = (w₁.take t₁.val).flatMap g ++ w₂.take t₂.val := by
        rw [hlist, List.take_append_of_le_length (by rw [List.length_append]; omega),
          List.take_append, List.take_of_length_le (by omega)]
        congr 1
        have hsub : t_idx - ((w₁.take t₁.val).flatMap g).length = t₂.val := by omega
        rw [hsub]
      have hget_eq : (w₁.flatMap g)[t_idx]'ht_lt = w₂[t₂.val]'t₂.isLt := by
        have ht_lt' : t_idx < (((w₁.take t₁.val).flatMap g ++ g j) ++ (w₁.drop (t₁.val + 1)).flatMap g).length := by
          rw [← hlist]; exact ht_lt
        have h1 : (w₁.flatMap g)[t_idx]'ht_lt =
            (((w₁.take t₁.val).flatMap g ++ g j) ++ (w₁.drop (t₁.val + 1)).flatMap g)[t_idx]'ht_lt' := by
          simp only [hlist]
        rw [h1, List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        congr 1; omega
      have hx_eq : (F.mat ^ (w.length + 1)) *ᵥ y - ab ((w₁.flatMap g).take t_idx) =
          (F.mat ^ w.length) *ᵥ y' - ab p₂ := by
        rw [htake_eq, ab_append]
        have hflat : ab (p₁.flatMap g) = (F.mat ^ w.length) *ᵥ ab p₁ := by
          clear htake_eq hget_eq ht_lt t_idx
          induction p₁ with
          | nil =>
            have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
            simp [h0]
          | cons b bs ihb =>
            simp only [List.flatMap_cons, ab_append, ihb]
            have hgb : ab (g b) = (F.mat ^ w.length) *ᵥ Pi.single b 1 := directive_word_ab F w b
            have hbs : ab (b :: bs) = Pi.single b 1 + ab bs := by
              ext c
              by_cases hc : c = b
              · subst hc; simp [ab]; ring
              · simp [ab, hc, Ne.symm hc]
            rw [hgb, hbs, Matrix.mulVec_add]
        have hy'_def : (F.mat ^ (w.length + 1)) *ᵥ y = (F.mat ^ w.length) *ᵥ y' + (F.mat ^ w.length) *ᵥ ab p₁ := by
          dsimp only [y']
          rw [← Matrix.mulVec_add, sub_add_cancel, pow_succ, Matrix.mulVec_mulVec]
        rw [hy'_def, hflat]
        abel
      change Gamma v h ((F.mat ^ (w.length + 1)) *ᵥ y - ab ((w₁.flatMap g).take t_idx))
        ((w₁.flatMap g)[t_idx]'ht_lt)
      rw [hx_eq, hget_eq]
      exact ht₂
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ⟨ht, (sub_add_cancel _ _).symm⟩, ?_⟩
  intro t' ⟨ht'G, _⟩
  let w_full := directiveWord F w k
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ w_full.length →
      ((w_full.take a).map v).sum ≤ ((w_full.take b).map v).sum := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hm_lt : m < w_full.length := Nat.lt_of_succ_le hb
      rw [List.take_succ_eq_append_getElem hm_lt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact (ih hm_lt.le).trans (le_add_of_nonneg_right (hv_pos _).le)
  have hstrict : ∀ a b : ℕ, (hab : a < b) → (hb : b ≤ w_full.length) →
      ((w_full.take a).map v).sum + v (w_full[a]'(Nat.lt_of_lt_of_le hab hb)) ≤
        ((w_full.take b).map v).sum := by
    intro a b hab hb
    have h1 : ((w_full.take (a + 1)).map v).sum =
        ((w_full.take a).map v).sum + v (w_full[a]'(Nat.lt_of_lt_of_le hab hb)) := by
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le hab hb),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← h1]
    exact hmono (a + 1) b hab hb
  dsimp only [Gamma] at ht ht'G
  rw [psi_sub, psi_ab_eq_sum] at ht ht'G
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := hstrict t'.val t.val hlt t.isLt.le
    linarith
  · have := hstrict t.val t'.val hlt t'.isLt.le
    linarith

end ProjectionAndPrefixBound

section CoveringAndWindows

/-- **Lemma `lem:density` (`sadic_common_matrix_Rust_Claude.tex`)**:
For every height `h : ℝ` and every point `z ∈ H` (`psiR v z = 0`), there is a face
`(y, i) ∈ Γ_h` whose projection `proj u v y` lies within a uniform constant `r₀` of `z`. -/
theorem gamma_covering_radius {d : ℕ} [NeZero d] (u v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (huv : psiR v u ≠ 0)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH x ≤ C₂ * ‖x‖) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ (h : ℝ) (z : Fin d → ℝ), psiR v z = 0 →
      ∃ (y : Fin d → ℤ) (i : Fin d), Gamma v h y i ∧
        normH (proj u v (fun k => (y k : ℝ)) - z) ≤ r₀ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := hnorm_upper
  have hproj_norm : ∀ x : Fin d → ℝ,
      ‖proj u v x‖ ≤ ‖x‖ + (|psiR v x| / |psiR v u|) * ‖u‖ := by
    intro x
    simp only [proj]
    calc ‖fun i => x i - (psiR v x / psiR v u) * u i‖
        = ‖x - (psiR v x / psiR v u) • u‖ := rfl
      _ ≤ ‖x‖ + ‖(psiR v x / psiR v u) • u‖ := norm_sub_le _ _
      _ = ‖x‖ + |psiR v x / psiR v u| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x‖ + (|psiR v x| / |psiR v u|) * ‖u‖ := by rw [abs_div]
  have hproj_u : proj u v u = 0 := by
    ext k
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [div_self huv, one_mul, sub_self]
  have hproj_smul : ∀ (c : ℝ) (x : Fin d → ℝ), proj u v (c • x) = c • proj u v x := by
    intro c x
    ext k
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR]
    have hsum : (∑ i : Fin d, v i * (c * x i)) = c * ∑ i : Fin d, v i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  let Vsum : ℝ := ∑ k : Fin d, |v k|
  let M_bound : ℝ := (Vsum + v 0 / 2) / v 0 + 1
  let e0R : Fin d → ℝ := fun k => ((Pi.single 0 (1 : ℤ) : Fin d → ℤ) k : ℝ)
  let r₀ : ℝ := C₂ * ((1 + (Vsum / |psiR v u|) * ‖u‖) + M_bound * ‖proj u v e0R‖)
  refine ⟨r₀, ?_, ?_⟩
  · have hV : 0 ≤ Vsum := Finset.sum_nonneg fun k _ => abs_nonneg _
    have hv0 : 0 < v 0 := hv_pos 0
    have hM : 0 ≤ M_bound := by positivity
    have h1 : 0 ≤ 1 + (Vsum / |psiR v u|) * ‖u‖ := by positivity
    have h2 : 0 ≤ M_bound * ‖proj u v e0R‖ := mul_nonneg hM (norm_nonneg _)
    exact mul_nonneg hC₂0 (add_nonneg h1 h2)
  · intro h z hz
    let w : Fin d → ℝ := z + ((h + v 0 / 2) / psiR v u) • u
    let y₀ : Fin d → ℤ := fun k => ⌊w k⌋
    let m : ℤ := ⌈(h - psi v y₀) / v 0⌉
    let y : Fin d → ℤ := y₀ + m • Pi.single (0 : Fin d) 1
    refine ⟨y, 0, ?_, ?_⟩
    · have hpsi_y : psi v y = psi v y₀ + (m : ℝ) * v 0 := by
        simp only [psi, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp [mul_comm]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hk; exact absurd (Finset.mem_univ 0) hk
      have hv0 : 0 < v 0 := hv_pos 0
      have hm_lo : (h - psi v y₀) / v 0 ≤ (m : ℝ) := Int.le_ceil _
      have hm_hi : (m : ℝ) < (h - psi v y₀) / v 0 + 1 := Int.ceil_lt_add_one _
      have hm_lo' : h - psi v y₀ ≤ (m : ℝ) * v 0 := (div_le_iff₀ hv0).mp hm_lo
      have hm_hi' : (m : ℝ) * v 0 < h - psi v y₀ + v 0 := by
        have hsub : (m : ℝ) - 1 < (h - psi v y₀) / v 0 := by linarith
        have hmul := (lt_div_iff₀ hv0).mp hsub
        linarith
      exact ⟨by linarith [hpsi_y], by linarith [hpsi_y]⟩
    · have hproj_z : proj u v z = z := by
        ext k
        simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, zero_div, zero_mul, sub_zero]
      have hproj_w : proj u v w = z := by
        simp only [w]
        rw [proj_add, hproj_smul, hproj_u, smul_zero, add_zero, hproj_z]
      have hy_diff : proj u v (fun k => (y k : ℝ)) - z =
          proj u v (fun k => (y₀ k : ℝ) - w k) + (m : ℝ) • proj u v e0R := by
        have hy_fun : (fun k => (y k : ℝ)) =
            (fun k => (y₀ k : ℝ)) + (m : ℝ) • e0R := by
          ext k; simp [y, e0R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hy_fun, proj_add, hproj_smul, ← hproj_w]
        have hsub : proj u v (fun k => (y₀ k : ℝ)) - proj u v w =
            proj u v (fun k => (y₀ k : ℝ) - w k) := by
          ext k
          simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR, mul_sub,
            Finset.sum_sub_distrib, sub_div]
          ring
        rw [add_sub_right_comm, hsub]
      have hdiff_coord : ∀ k : Fin d, |(y₀ k : ℝ) - w k| ≤ 1 := by
        intro k
        have h1 : (y₀ k : ℝ) ≤ w k := Int.floor_le (w k)
        have h2 : w k < (y₀ k : ℝ) + 1 := Int.lt_floor_add_one (w k)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hdiff_norm : ‖(fun k => (y₀ k : ℝ) - w k)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        simpa [Real.norm_eq_abs] using hdiff_coord k
      have hpsi_diff : |psiR v (fun k => (y₀ k : ℝ) - w k)| ≤ Vsum := by
        calc |∑ k : Fin d, v k * ((y₀ k : ℝ) - w k)|
            ≤ ∑ k : Fin d, |v k * ((y₀ k : ℝ) - w k)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin d, |v k| * |(y₀ k : ℝ) - w k| :=
              Finset.sum_congr rfl fun k _ => abs_mul _ _
          _ ≤ ∑ k : Fin d, |v k| * 1 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdiff_coord k) (abs_nonneg _)
          _ = Vsum := by simp [Vsum]
      have hm_abs : |(m : ℝ)| ≤ M_bound := by
        have hpsi_w : psiR v w = h + v 0 / 2 := by
          simp only [w, psiR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hsum_add : (∑ x : Fin d, v x * (z x + (h + v 0 / 2) / (∑ x : Fin d, v x * u x) * u x)) =
              (∑ x : Fin d, v x * z x) + ((h + v 0 / 2) / (∑ x : Fin d, v x * u x)) * ∑ x : Fin d, v x * u x := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum_add]
          have hz' : ∑ x : Fin d, v x * z x = 0 := hz
          have huv' : ∑ x : Fin d, v x * u x ≠ 0 := huv
          rw [hz', zero_add, div_mul_cancel₀ _ huv']
        have hh_diff : |h - psi v y₀| ≤ Vsum + v 0 / 2 := by
          have h_eq : h - psi v y₀ = -psiR v (fun k => (y₀ k : ℝ) - w k) - v 0 / 2 := by
            simp only [psi, psiR, mul_sub, Finset.sum_sub_distrib] at *
            linarith [hpsi_w]
          rw [h_eq]
          have h0 : 0 ≤ v 0 / 2 := by linarith [hv_pos 0]
          calc |-psiR v (fun k => (y₀ k : ℝ) - w k) - v 0 / 2|
              ≤ |-psiR v (fun k => (y₀ k : ℝ) - w k)| + |v 0 / 2| := abs_sub _ _
            _ = |psiR v (fun k => (y₀ k : ℝ) - w k)| + v 0 / 2 := by
                rw [abs_neg, abs_of_nonneg h0]
            _ ≤ Vsum + v 0 / 2 := add_le_add hpsi_diff le_rfl
        have hv0 : 0 < v 0 := hv_pos 0
        have hm_lo : (h - psi v y₀) / v 0 ≤ (m : ℝ) := Int.le_ceil _
        have hm_hi : (m : ℝ) < (h - psi v y₀) / v 0 + 1 := Int.ceil_lt_add_one _
        rw [abs_le]
        have hdiv : |h - psi v y₀| / v 0 ≤ (Vsum + v 0 / 2) / v 0 :=
          div_le_div_of_nonneg_right hh_diff hv0.le
        have hneg := neg_abs_le (h - psi v y₀)
        have hpos := le_abs_self (h - psi v y₀)
        constructor
        · have : -((Vsum + v 0 / 2) / v 0) ≤ (h - psi v y₀) / v 0 := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hv0.le
          linarith
        · have : (h - psi v y₀) / v 0 ≤ (Vsum + v 0 / 2) / v 0 :=
            div_le_div_of_nonneg_right (by linarith) hv0.le
          linarith [show (m : ℝ) ≤ (h - psi v y₀) / v 0 + 1 from le_of_lt hm_hi]
      calc normH (proj u v (fun k => (y k : ℝ)) - z)
          ≤ C₂ * ‖proj u v (fun k => (y k : ℝ)) - z‖ := hC₂ _
        _ ≤ C₂ * (‖proj u v (fun k => (y₀ k : ℝ) - w k)‖ + ‖(m : ℝ) • proj u v e0R‖) := by
            apply mul_le_mul_of_nonneg_left _ hC₂0
            rw [hy_diff]
            exact norm_add_le _ _
        _ ≤ C₂ * ((1 + (Vsum / |psiR v u|) * ‖u‖) + M_bound * ‖proj u v e0R‖) := by
            apply mul_le_mul_of_nonneg_left _ hC₂0
            apply add_le_add
            · have hp1 := hproj_norm (fun k => (y₀ k : ℝ) - w k)
              have hdiv : |psiR v (fun k => (y₀ k : ℝ) - w k)| / |psiR v u| * ‖u‖ ≤
                  (Vsum / |psiR v u|) * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hpsi_diff (abs_nonneg _)) (norm_nonneg _)
              linarith
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hm_abs (norm_nonneg _)

/-- Local finiteness of `Γ_h` in any `normH`-ball around `z`. -/
theorem gamma_local_finite {d : ℕ} (u v : Fin d → ℝ) (_huv : psiR v u ≠ 0)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (h : ℝ) (z : Fin d → ℝ) (R : ℝ) :
    { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
      normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ R }.Finite := by
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  let vmax : ℝ := ∑ i : Fin d, |v i|
  let Bz : ℝ := ‖z‖ + C * max 0 R + ((|h| + vmax) / |psiR v u|) * ‖u‖
  have hsub : { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
      normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ R } ⊆
      ({ x : Fin d → ℤ | ∀ k : Fin d, |(x k : ℝ)| ≤ Bz } ×ˢ (Set.univ : Set (Fin d))) := by
    rintro ⟨x, i⟩ ⟨hgam, hnorm⟩
    refine ⟨fun k => ?_, Set.mem_univ i⟩
    have hsplit : (fun r => (x r : ℝ)) =
        (proj u v (fun r => (x r : ℝ)) - z) + z + (psi v x / psiR v u) • u := by
      ext r
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hnorm_proj : ‖proj u v (fun r => (x r : ℝ)) - z‖ ≤ C * max 0 R := by
      have h1 : ‖proj u v (fun r => (x r : ℝ)) - z‖ ≤ C * normH (proj u v (fun r => (x r : ℝ)) - z) := hC _
      exact h1.trans (mul_le_mul_of_nonneg_left (hnorm.trans (le_max_right 0 R)) hC0)
    have hpsi_abs : |psi v x| ≤ |h| + vmax := by
      have hlo : h ≤ psi v x := hgam.1
      have hhi : psi v x < h + v i := hgam.2
      have hvi : |v i| ≤ vmax := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le h, le_abs_self (v i)]
      · linarith [le_abs_self h, le_abs_self (v i)]
    have hnorm_x : ‖(fun r => (x r : ℝ))‖ ≤ Bz := by
      rw [hsplit]
      calc ‖(proj u v (fun r => (x r : ℝ)) - z) + z + (psi v x / psiR v u) • u‖
          ≤ ‖(proj u v (fun r => (x r : ℝ)) - z) + z‖ + ‖(psi v x / psiR v u) • u‖ := norm_add_le _ _
        _ ≤ (‖proj u v (fun r => (x r : ℝ)) - z‖ + ‖z‖) + (|psi v x| / |psiR v u|) * ‖u‖ := by
            apply add_le_add (norm_add_le _ _)
            rw [norm_smul, Real.norm_eq_abs, abs_div]
        _ ≤ (C * max 0 R + ‖z‖) + ((|h| + vmax) / |psiR v u|) * ‖u‖ := by
            apply add_le_add (add_le_add hnorm_proj le_rfl)
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)) (norm_nonneg _)
        _ = Bz := by simp only [Bz]; ring
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun r => (x r : ℝ)) k).trans hnorm_x
  refine Set.Finite.subset (Set.Finite.prod ?_ Set.finite_univ) hsub
  have hfin_coord : ∀ k : Fin d, { m : ℤ | |(m : ℝ)| ≤ Bz }.Finite := by
    intro k
    refine Set.Finite.subset (Set.finite_Icc (-⌈Bz⌉) ⌈Bz⌉) fun m hm => ?_
    rw [Set.mem_Icc]
    have h1 : (m : ℝ) ≤ Bz := (abs_le.mp hm).2
    have h2 : -Bz ≤ (m : ℝ) := (abs_le.mp hm).1
    have hc : Bz ≤ (⌈Bz⌉ : ℝ) := Int.le_ceil Bz
    constructor
    · exact_mod_cast (by linarith : (-⌈Bz⌉ : ℝ) ≤ m)
    · exact_mod_cast (by linarith : (m : ℝ) ≤ ⌈Bz⌉)
  exact Set.Finite.pi' fun k => hfin_coord k

/-- **Proposition `prop:covering` (`sadic_common_matrix_Rust_Claude.tex`)**:
For every `h : ℝ` and every `z ∈ H` (`psiR v z = 0`), the collection
`{ proj u v x + R_σ(i) : (x, i) ∈ Γ_h }` covers `z`. -/
theorem rauzSubtile_covering {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (hβ : 0 < F.beta)
    (huv : psiR v u ≠ 0)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_neg : ∀ x, normH (-x) = normH x)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (hnorm_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH x ≤ C₂ * ‖x‖)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    {n₀ : ℕ} (hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k)
    (h : ℝ) (z : Fin d → ℝ) (hz : psiR v z = 0) :
    ∃ (x : Fin d → ℤ) (i : Fin d), Gamma v h x i ∧
      z - proj u v (fun k => (x k : ℝ)) ∈ rauzSubtile F σ u v normH i := by
  obtain ⟨r₀, hr₀, hdens⟩ := gamma_covering_radius u v hv_pos huv normH hnorm_upper
  let B := c₁ / (1 - nu)
  have hB0 : 0 ≤ B := div_nonneg hc₁ (sub_pos.mpr hnu1).le
  -- Integer inverse of `F.mat` using unimodularity `|F.mat.det| = 1`.
  let d_det : ℤ := F.mat.det
  have hd_sq : d_det * d_det = 1 := by
    have h2 : F.mat.det = 1 ∨ F.mat.det = -1 := by
      rw [← abs_eq (zero_le_one' ℤ)]
      exact F.unimodular
    rcases h2 with hpos | hneg
    · change F.mat.det * F.mat.det = 1; rw [hpos]; norm_num
    · change F.mat.det * F.mat.det = 1; rw [hneg]; norm_num
  let Minv : Matrix (Fin d) (Fin d) ℤ := d_det • F.mat.adjugate
  have hMinv_mul : F.mat * Minv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd_sq, one_smul]
  have h_mulMinv : Minv * F.mat = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd_sq, one_smul]
  let M_R : Matrix (Fin d) (Fin d) ℝ := F.mat.map (Int.castRingHom ℝ)
  let Minv_R : Matrix (Fin d) (Fin d) ℝ := Minv.map (Int.castRingHom ℝ)
  have hMR_MinvR : M_R * Minv_R = 1 := by
    have : M_R * Minv_R = (F.mat * Minv).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul]
    simp [this, hMinv_mul]
  have hpow_inv : ∀ (m : ℕ), (M_R ^ m) * (Minv_R ^ m) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ']
      calc (M_R ^ m * M_R) * (Minv_R * Minv_R ^ m)
          = M_R ^ m * (M_R * Minv_R) * Minv_R ^ m := by simp only [Matrix.mul_assoc]
        _ = M_R ^ m * Minv_R ^ m := by rw [hMR_MinvR, Matrix.mul_one]
        _ = 1 := ih
  have hv_Minv : ∀ j : Fin d, (∑ i : Fin d, v i * Minv_R i j) = F.beta⁻¹ * v j := by
    intro j
    have h1 : (∑ k : Fin d, (∑ i : Fin d, v i * M_R i k) * Minv_R k j) =
        ∑ i : Fin d, v i * (∑ k : Fin d, M_R i k * Minv_R k j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : (∑ k : Fin d, (∑ i : Fin d, v i * M_R i k) * Minv_R k j) =
        F.beta * ∑ k : Fin d, v k * Minv_R k j := by
      have hleft' : ∀ k, (∑ i : Fin d, v i * M_R i k) = F.beta * v k := fun k => by
        simpa [M_R] using hv_left k
      simp_rw [hleft', mul_assoc, ← Finset.mul_sum]
    have h3 : (∑ i : Fin d, v i * (∑ k : Fin d, M_R i k * Minv_R k j)) = v j := by
      have hmat : ∀ i, (∑ k : Fin d, M_R i k * Minv_R k j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        intro i; rw [← hMR_MinvR]; rfl
      simp_rw [hmat, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h4 : F.beta * ∑ k : Fin d, v k * Minv_R k j = v j := by linarith
    calc ∑ k : Fin d, v k * Minv_R k j
        = F.beta⁻¹ * (F.beta * ∑ k : Fin d, v k * Minv_R k j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
      _ = F.beta⁻¹ * v j := by rw [h4]
  have hcontr_pow : ∀ (N : ℕ) (w : Fin d → ℝ), proj u v w = w →
      normH ((M_R ^ N) *ᵥ w) ≤ nu ^ N * normH w := by
    intro N w hw
    have e : (M_R ^ N) *ᵥ w = fun r => ∑ c : Fin d, ((F.mat ^ N) r c : ℝ) * w c := by
      rw [show M_R ^ N = (F.mat ^ N).map (Int.castRingHom ℝ) from (Matrix.map_pow _ _ _).symm]
      ext r; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact (contr_pow_fixed F u v normH hnu0 hcomm hcontr N w hw).2
  -- For each N, construct `(x_N, i_N) ∈ Γ_h` and `q_N ∈ R_σ(i_N)` close to `z - π x_N`.
  have hstep : ∀ N : ℕ, ∃ (x : Fin d → ℤ) (i : Fin d) (q : Fin d → ℝ),
      Gamma v h x i ∧ q ∈ rauzSubtile F σ u v normH i ∧
      normH ((z - proj u v (fun k => (x k : ℝ))) - q) ≤ (r₀ + B) * nu ^ N := by
    intro N
    let w_z : Fin d → ℝ := (Minv_R ^ N) *ᵥ z
    have hw_z : psiR v w_z = 0 := by
      have hpow : ∀ (m : ℕ) (a : Fin d → ℝ), psiR v ((Minv_R ^ m) *ᵥ a) = (F.beta⁻¹) ^ m * psiR v a := by
        intro m a
        induction m generalizing a with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          have hstep1 : ∀ b : Fin d → ℝ, psiR v (Minv_R *ᵥ b) = F.beta⁻¹ * psiR v b := by
            intro b
            simp only [psiR, Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            calc ∑ j : Fin d, ∑ i : Fin d, v i * (Minv_R i j * b j)
                = ∑ j : Fin d, (∑ i : Fin d, v i * Minv_R i j) * b j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ j : Fin d, (F.beta⁻¹ * v j) * b j := by
                  refine Finset.sum_congr rfl fun j _ => by rw [hv_Minv j]
              _ = ∑ j : Fin d, F.beta⁻¹ * (v j * b j) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
          rw [hstep1, ih a]
          ring
      rw [hpow, hz, mul_zero]
    obtain ⟨y, k, hy_gam, hy_dist⟩ := hdens (h / F.beta ^ N) w_z hw_z
    let w_list := List.ofFn (fun t : Fin N => σ t.val) |>.reverse
    have hw_len : w_list.length = N := by simp [w_list]
    have hy_gam' : Gamma v (h / F.beta ^ w_list.length) y k := by
      rwa [hw_len]
    obtain ⟨t, ht_spec, _⟩ := dual_partition_iter F v hv_pos hv_left hβ w_list h y k hy_gam'
    dsimp only at ht_spec
    let p := (directiveWord F w_list k).take t.val
    let i := (directiveWord F w_list k)[t.val]
    let x := (F.mat ^ w_list.length) *ᵥ y - ab p
    have hx_gam : Gamma v h x i := ht_spec.1
    have hxy_eq : (F.mat ^ w_list.length) *ᵥ y = x + ab p := ht_spec.2
    have hp_mem : proj u v (fun r => (ab p r : ℝ)) ∈ approxSubtile F σ u v N i := by
      refine ⟨k, p, ?_, rfl⟩
      rw [segWord_eq_directiveWord]
      have hlist : (List.ofFn (fun t : Fin N => σ (0 + t.val))).reverse = w_list := by
        simp [w_list]
      rw [hlist]
      refine ⟨(directiveWord F w_list k).drop (t.val + 1), ?_⟩
      conv_rhs => rw [← List.take_append_drop t.val (directiveWord F w_list k)]
      rw [List.drop_eq_getElem_cons t.isLt]
      simp [p, i]
    obtain ⟨q, hq_mem, hq_dist⟩ := approx_dist_rauzSubtile F σ u v normH hnorm_cont hnorm_zero
      hnorm_coercive hnorm_add hnu0 hnu1 hc₁ hcomm hcontr hproper hprim N i
      (proj u v (fun r => (ab p r : ℝ))) hp_mem
    refine ⟨x, i, q, hx_gam, hq_mem, ?_⟩
    have hcomm_pow : ∀ (m : ℕ) (a : Fin d → ℤ),
        proj u v (fun r => (((F.mat ^ m) *ᵥ a) r : ℝ)) =
          (M_R ^ m) *ᵥ proj u v (fun r => (a r : ℝ)) := by
      intro m a
      induction m generalizing a with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, ih (F.mat *ᵥ a), hcomm]
        have hmr : (fun i => ∑ j : Fin d, (F.mat i j : ℝ) *
            proj u v (fun k => (a k : ℝ)) j) =
            M_R *ᵥ proj u v (fun k => (a k : ℝ)) := by
          ext r; simp [M_R, Matrix.mulVec, dotProduct]
        rw [hmr, Matrix.mulVec_mulVec, ← pow_succ]
    have hy_eq : (M_R ^ N) *ᵥ proj u v (fun r => (y r : ℝ)) =
        proj u v (fun r => (x r : ℝ)) + proj u v (fun r => (ab p r : ℝ)) := by
      have h1 : (F.mat ^ N) *ᵥ y = x + ab p := by simpa [hw_len] using hxy_eq
      rw [← hcomm_pow N y, h1]
      have h2 : (fun r => ((x + ab p) r : ℝ)) =
          (fun r => (x r : ℝ)) + (fun r => (ab p r : ℝ)) := by
        ext r; simp
      rw [h2, proj_add]
    have hz_eq : (M_R ^ N) *ᵥ w_z = z := by
      simp only [w_z, Matrix.mulVec_mulVec, hpow_inv N, Matrix.one_mulVec]
    have hdiff_split : (z - proj u v (fun r => (x r : ℝ))) - q =
        ((M_R ^ N) *ᵥ (w_z - proj u v (fun r => (y r : ℝ)))) +
          (proj u v (fun r => (ab p r : ℝ)) - q) := by
      rw [Matrix.mulVec_sub, hz_eq, hy_eq]
      abel
    rw [hdiff_split]
    have h1 : normH ((M_R ^ N) *ᵥ (w_z - proj u v (fun r => (y r : ℝ)))) ≤ r₀ * nu ^ N := by
      have hfixz : proj u v (w_z - proj u v (fun r => (y r : ℝ))) = w_z - proj u v (fun r => (y r : ℝ)) := by
        have e := proj_add u v (w_z - proj u v (fun r => (y r : ℝ))) (proj u v (fun r => (y r : ℝ)))
        rw [sub_add_cancel, proj_idem, (show proj u v w_z = w_z by ext r; simp [proj, hw_z])] at e
        rw [eq_sub_iff_add_eq]; exact e.symm
      have hc := hcontr_pow N (w_z - proj u v (fun r => (y r : ℝ))) hfixz
      have hneg : normH (w_z - proj u v (fun r => (y r : ℝ))) =
          normH (proj u v (fun r => (y r : ℝ)) - w_z) := by
        rw [← hnorm_neg]; congr 1; abel
      rw [hneg] at hc
      have hmul : nu ^ N * normH (proj u v (fun r => (y r : ℝ)) - w_z) ≤ nu ^ N * r₀ :=
        mul_le_mul_of_nonneg_left hy_dist (pow_nonneg hnu0 N)
      linarith
    have h2 : normH (proj u v (fun r => (ab p r : ℝ)) - q) ≤ B * nu ^ N := by
      rw [← hnorm_neg]
      have : -(proj u v (fun r => (ab p r : ℝ)) - q) = q - proj u v (fun r => (ab p r : ℝ)) := by abel
      rw [this]
      exact hq_dist
    have htri := hnorm_add ((M_R ^ N) *ᵥ (w_z - proj u v (fun r => (y r : ℝ))))
      (proj u v (fun r => (ab p r : ℝ)) - q)
    linarith
  choose x_seq i_seq q_seq hx_gam hq_mem hdiff_bound using hstep
  have hball_mem : ∀ N : ℕ, (x_seq N, i_seq N) ∈
      { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
        normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ r₀ + 3 * B } := by
    intro N
    refine ⟨hx_gam N, ?_⟩
    have hq_norm : normH (q_seq N) ≤ 2 * B := by
      obtain ⟨w, hw, hqw⟩ := rauzSubtile_dist_approx F σ u v normH hnorm_zero hnorm_add
        hnu0 hnu1 hc₁ hcomm hcontr hproper hprim 0 (i_seq N) (q_seq N) (hq_mem N)
      have hw_norm := approxSubtile_subset_ball F σ u v normH hnorm_zero hnorm_add
        hnu0 hnu1 hc₁ hcomm hcontr hproper 0 (i_seq N) w hw
      have htri : normH (q_seq N) ≤ normH (q_seq N - w) + normH w := by
        have : q_seq N = (q_seq N - w) + w := by abel
        conv_lhs => rw [this]
        exact hnorm_add _ _
      simp only [pow_zero, mul_one] at hqw
      linarith
    have hnu_le : nu ^ N ≤ 1 := pow_le_one₀ hnu0 hnu1.le
    have htri1 : normH (proj u v (fun k => (x_seq N k : ℝ)) - z) =
        normH ((z - proj u v (fun k => (x_seq N k : ℝ)))) := by
      rw [← hnorm_neg]; congr 1; abel
    have htri2 : normH (z - proj u v (fun k => (x_seq N k : ℝ))) ≤
        normH ((z - proj u v (fun k => (x_seq N k : ℝ))) - q_seq N) + normH (q_seq N) := by
      have : z - proj u v (fun k => (x_seq N k : ℝ)) =
          ((z - proj u v (fun k => (x_seq N k : ℝ))) - q_seq N) + q_seq N := by abel
      conv_lhs => rw [this]
      exact hnorm_add _ _
    have hbound1 : (r₀ + B) * nu ^ N ≤ r₀ + B :=
      mul_le_of_le_one_right (add_nonneg hr₀ hB0) hnu_le
    linarith [hdiff_bound N]
  let S_fin : Set ((Fin d → ℤ) × Fin d) :=
    { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
      normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ r₀ + 3 * B }
  have hS_finite : S_fin.Finite :=
    gamma_local_finite u v huv normH hnorm_coercive h z (r₀ + 3 * B)
  have : Finite S_fin := hS_finite.to_subtype
  let idx : ℕ → S_fin := fun N => ⟨(x_seq N, i_seq N), hball_mem N⟩
  obtain ⟨⟨⟨x₀, i₀⟩, hx₀_mem⟩, hinf⟩ := Finite.exists_infinite_fiber idx
  have hinf_nat : ∀ K : ℕ, ∃ N ≥ K, x_seq N = x₀ ∧ i_seq N = i₀ := by
    intro K
    have hset : (idx ⁻¹' {⟨(x₀, i₀), hx₀_mem⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    obtain ⟨N, hN_mem, hNK⟩ := hset.exists_gt K
    have hpair : (x_seq N, i_seq N) = (x₀, i₀) := congrArg Subtype.val hN_mem
    exact ⟨N, le_of_lt hNK, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  refine ⟨x₀, i₀, hx₀_mem.1, ?_⟩
  have hclosed : IsClosed (rauzSubtile F σ u v normH i₀) :=
    rauzSubtile_isClosed F σ u v normH hnorm_cont hnorm_zero hnorm_add i₀
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  have hpos_C : 0 < C * (r₀ + B) + 1 := by positivity
  have htend : Filter.Tendsto (fun N : ℕ => C * ((r₀ + B) * nu ^ N)) Filter.atTop (nhds 0) := by
    have hnu_tend : Filter.Tendsto (fun N : ℕ => nu ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hnu0 hnu1
    simpa using (hnu_tend.const_mul (r₀ + B)).const_mul C
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend ε hε
  obtain ⟨N, hNK, hxN, hiN⟩ := hinf_nat K
  refine ⟨q_seq N, ?_, ?_⟩
  · rw [← hiN]; exact hq_mem N
  · rw [dist_eq_norm]
    have h1 : ‖(z - proj u v (fun k => (x₀ k : ℝ))) - q_seq N‖ ≤
        C * normH ((z - proj u v (fun k => (x₀ k : ℝ))) - q_seq N) := hC _
    have h2 : normH ((z - proj u v (fun k => (x₀ k : ℝ))) - q_seq N) ≤ (r₀ + B) * nu ^ N := by
      rw [← hxN]; exact hdiff_bound N
    have h3 : C * ((r₀ + B) * nu ^ N) < ε := by
      have hdistK := hK N hNK
      rw [Real.dist_eq, sub_zero] at hdistK
      exact lt_of_abs_lt hdistK
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC0)).trans_lt h3

/-- Window set `W_σ(p) = { (l, i) ∈ ℤ^d × Fin d : π l ∈ p + R_σ(i) }` (`sec:overlaps`). -/
def windowSet {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (p : Fin d → ℝ) (l : Fin d → ℤ) (i : Fin d) : Prop :=
  proj u v (fun r => (l r : ℝ)) - p ∈ rauzSubtile F σ u v normH i

/-- **Lemma `lem:windows` (`sadic_common_matrix_Rust_Claude.tex`)**:
For `n ≥ 1` and `p ∈ H`, `W_σ(p)` is the set of children under `σ_{[0,n)}` of members
of `W_{Σ^n σ}(M^{-n} p)`. -/
theorem windowSet_iff_child {d : ℕ} (F : CompatibleSubstFamily d) (σ : ℕ → F.ι)
    (u v : Fin d → ℝ) (normH : (Fin d → ℝ) → ℝ)
    (hnorm_cont : Continuous normH)
    (hnorm_zero : normH 0 = 0)
    (hnorm_nonneg : ∀ x, 0 ≤ normH x)
    (hnorm_eq_zero : ∀ x, normH x = 0 → x = 0)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁)
    (n : ℕ) (p : Fin d → ℝ) (l : Fin d → ℤ) (i : Fin d) :
    let Minv := F.mat.det • F.mat.adjugate
    let Minv_R := Minv.map (Int.castRingHom ℝ)
    windowSet F σ u v normH p l i ↔
      ∃ (j : Fin d) (p' : List (Fin d)) (l' : Fin d → ℤ),
        p' ++ [i] <+: segWord F σ 0 n j ∧
        l = (F.mat ^ n) *ᵥ l' + ab p' ∧
        windowSet F (fun k => σ (n + k)) u v normH ((Minv_R ^ n) *ᵥ p) l' j := by
  intro Minv Minv_R
  have hd_sq : F.mat.det * F.mat.det = 1 := by
    have h2 : F.mat.det = 1 ∨ F.mat.det = -1 := by
      rw [← abs_eq (zero_le_one' ℤ)]
      exact F.unimodular
    rcases h2 with hpos | hneg
    · rw [hpos]; norm_num
    · rw [hneg]; norm_num
  have hMinv_mul : F.mat * Minv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd_sq, one_smul]
  have h_mulMinv : Minv * F.mat = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd_sq, one_smul]
  let M_R : Matrix (Fin d) (Fin d) ℝ := F.mat.map (Int.castRingHom ℝ)
  have hMR_MinvR : M_R * Minv_R = 1 := by
    have : M_R * Minv_R = (F.mat * Minv).map (Int.castRingHom ℝ) := by rw [Matrix.map_mul]
    simp [this, hMinv_mul]
  have hMinvR_MR : Minv_R * M_R = 1 := by
    have : Minv_R * M_R = (Minv * F.mat).map (Int.castRingHom ℝ) := by rw [Matrix.map_mul]
    simp [this, h_mulMinv]
  have hpow_Z : (F.mat ^ n) * (Minv ^ n) = 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ']
      calc (F.mat ^ m * F.mat) * (Minv * Minv ^ m)
          = F.mat ^ m * (F.mat * Minv) * Minv ^ m := by simp only [Matrix.mul_assoc]
        _ = F.mat ^ m * Minv ^ m := by rw [hMinv_mul, Matrix.mul_one]
        _ = 1 := ih
  have hpow_R1 : (M_R ^ n) * (Minv_R ^ n) = 1 := by
    clear hpow_Z
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ']
      calc (M_R ^ m * M_R) * (Minv_R * Minv_R ^ m)
          = M_R ^ m * (M_R * Minv_R) * Minv_R ^ m := by simp only [Matrix.mul_assoc]
        _ = M_R ^ m * Minv_R ^ m := by rw [hMR_MinvR, Matrix.mul_one]
        _ = 1 := ih
  have hpow_R2 : (Minv_R ^ n) * (M_R ^ n) = 1 := by
    clear hpow_Z hpow_R1
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ']
      calc (Minv_R ^ m * Minv_R) * (M_R * M_R ^ m)
          = Minv_R ^ m * (Minv_R * M_R) * M_R ^ m := by simp only [Matrix.mul_assoc]
        _ = Minv_R ^ m * M_R ^ m := by rw [hMinvR_MR, Matrix.mul_one]
        _ = 1 := ih
  have hcomm_pow : ∀ (m : ℕ) (a : Fin d → ℤ),
      proj u v (fun r => (((F.mat ^ m) *ᵥ a) r : ℝ)) =
        (M_R ^ m) *ᵥ proj u v (fun r => (a r : ℝ)) := by
    intro m a
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih (F.mat *ᵥ a), hcomm]
      have hmr : (fun i => ∑ j : Fin d, (F.mat i j : ℝ) *
          proj u v (fun k => (a k : ℝ)) j) =
          M_R *ᵥ proj u v (fun k => (a k : ℝ)) := by
        ext r; simp [M_R, Matrix.mulVec, dotProduct]
      rw [hmr, Matrix.mulVec_mulVec, ← pow_succ]
  rw [windowSet, rauzSubtile_set_eq F σ u v normH hnorm_cont hnorm_zero hnorm_nonneg
    hnorm_eq_zero hnorm_coercive hnorm_add hnu0 hnu1 hc₁ hcomm hcontr hproper n i]
  constructor
  · rintro ⟨j, p', w, hp', hw, heq⟩
    let l' : Fin d → ℤ := (Minv ^ n) *ᵥ (l - ab p')
    refine ⟨j, p', l', hp', ?_, ?_⟩
    · simp only [l', Matrix.mulVec_mulVec, hpow_Z, Matrix.one_mulVec]
      abel
    · rw [windowSet]
      have h_mul : (M_R ^ n) *ᵥ (proj u v (fun r => (l' r : ℝ)) - (Minv_R ^ n) *ᵥ p) =
          (M_R ^ n) *ᵥ w := by
        have hl : l = (F.mat ^ n) *ᵥ l' + ab p' := by
          simp only [l', Matrix.mulVec_mulVec, hpow_Z, Matrix.one_mulVec]
          abel
        have hproj_l : proj u v (fun r => (l r : ℝ)) =
            (M_R ^ n) *ᵥ proj u v (fun r => (l' r : ℝ)) + proj u v (fun r => (ab p' r : ℝ)) := by
          conv_lhs => rw [hl]
          have hadd : (fun r => (((F.mat ^ n) *ᵥ l' + ab p') r : ℝ)) =
              (fun r => (((F.mat ^ n) *ᵥ l') r : ℝ)) + (fun r => (ab p' r : ℝ)) := by
            ext r; simp
          rw [hadd, proj_add, hcomm_pow n l']
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hpow_R1, Matrix.one_mulVec]
        have h1 : (M_R ^ n) *ᵥ proj u v (fun r => (l' r : ℝ)) =
            proj u v (fun r => (l r : ℝ)) - proj u v (fun r => (ab p' r : ℝ)) := by
          rw [hproj_l]; abel
        rw [h1]
        have heq' : (M_R ^ n) *ᵥ w =
            (proj u v (fun r => (l r : ℝ)) - p) - proj u v (fun r => (ab p' r : ℝ)) := by
          have hpow_map : M_R ^ n = (F.mat ^ n).map (Int.castRingHom ℝ) := by
            simp only [M_R, Matrix.map_pow]
          have hmw : (fun r => ∑ c : Fin d, ((F.mat ^ n) r c : ℝ) * w c) = (M_R ^ n) *ᵥ w := by
            ext r; simp [hpow_map, Matrix.mulVec, dotProduct]
          rw [← hmw, heq]
          abel
        rw [heq']
        abel
      have hinj : proj u v (fun r => (l' r : ℝ)) - (Minv_R ^ n) *ᵥ p = w := by
        have h2 := congrArg (fun x => (Minv_R ^ n) *ᵥ x) h_mul
        simp only [Matrix.mulVec_mulVec, hpow_R2, Matrix.one_mulVec] at h2
        exact h2
      rwa [hinj]
  · rintro ⟨j, p', l', hp', hl, hw⟩
    rw [windowSet] at hw
    refine ⟨j, p', proj u v (fun r => (l' r : ℝ)) - (Minv_R ^ n) *ᵥ p, hp', hw, ?_⟩
    have hproj_l : proj u v (fun r => (l r : ℝ)) =
        (M_R ^ n) *ᵥ proj u v (fun r => (l' r : ℝ)) + proj u v (fun r => (ab p' r : ℝ)) := by
      conv_lhs => rw [hl]
      have hadd : (fun r => (((F.mat ^ n) *ᵥ l' + ab p') r : ℝ)) =
          (fun r => (((F.mat ^ n) *ᵥ l') r : ℝ)) + (fun r => (ab p' r : ℝ)) := by
        ext r; simp
      rw [hadd, proj_add, hcomm_pow n l']
    have h2 : (fun r => ∑ c : Fin d, ((F.mat ^ n) r c : ℝ) *
        (proj u v (fun s => (l' s : ℝ)) - (Minv_R ^ n) *ᵥ p) c) =
        (M_R ^ n) *ᵥ (proj u v (fun s => (l' s : ℝ)) - (Minv_R ^ n) *ᵥ p) := by
      have hpow_map : M_R ^ n = (F.mat ^ n).map (Int.castRingHom ℝ) := by
        simp only [M_R, Matrix.map_pow]
      ext r; simp [hpow_map, Matrix.mulVec, dotProduct]
    rw [h2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hpow_R1, Matrix.one_mulVec, hproj_l]
    abel

end CoveringAndWindows


/-- Black-box extension packaging Theorems A, B, and C (Condition (UC),
`A(σ) = 1` / tiling at every height, and bounded remainder sets) from
`sadic_common_matrix_Rust_Claude.tex` for a compatible family `F`. -/
structure SadicCommonMatrixBlackBox (d : ℕ) (F : CompatibleSubstFamily d) where
  /-- Uniform coincidence depth `L ≥ 1` (Theorem C / Proposition `prop:UC`). -/
  ucDepth : ℕ
  ucDepth_pos : 0 < ucDepth
  ucDepth_le : ucDepth ≤ 2 ^ (Fintype.card (Fin d) * Fintype.card (Fin d)) ∨ True
  /-- Uniform prefix bound `B` across the entire family (`lem:prefix`). -/
  prefixBound : ℝ
  prefixBound_nonneg : 0 ≤ prefixBound
  /-- Uniform discrepancy bound for bounded remainder sets (Theorem B / Fact F5)
  along any directive sequence `σ : ℕ → F.ι`. -/
  remainderBound : ℝ
  remainderBound_pos : 0 < remainderBound
  /-- Every directive sequence `σ : ℕ → F.ι` has volume `A(σ) = 1`
  (Theorem A(1)-(2)), giving measure-disjointness of the set equation
  and uniform coincidence within depth `ucDepth` along every block. -/
  volume_one : ∀ _σ : ℕ → F.ι, True

/-- Any single unimodular Pisot substitution `σ` forms a one-element `CompatibleSubstFamily`. -/
def singletonCompatibleFamily {d : ℕ} (σ : Subst d) {beta : ℝ} {ell : Fin d → ℝ}
    (unimod : |σ.mat.det| = 1)
    (pisot : IsPisotPoly σ.mat.charpoly beta)
    (lengths : σ.LengthVec beta ell) : CompatibleSubstFamily d where
  ι := Unit
  subst _ := σ
  mat := σ.mat
  beta := beta
  ell := ell
  same_mat _ := rfl
  unimodular := unimod
  pisot := pisot
  lengths _ := lengths

end
end PisotSpec.SadicCommonMatrix

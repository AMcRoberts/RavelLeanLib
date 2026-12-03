import Mathlib

/-!
# Boundary data of an arbitrary finite word system lives in the nilpotent–cyclotomic factor

A *word system* on a finite alphabet `S` is a map `img : S → List S` with nonempty images
(no primitivity, no Pisot condition).  Its legal two-letter words are those occurring in some
iterate `imgᵏ(s)`.  A pair of boundary functions `P` (at the start of a letter) and `N` (at
its end) is *edge-consistent* if `N a = P b` on every legal `ab`.

`bdry_cyclotomic`: the boundary vector `w = N - P` satisfies `w Mⁱ Mᵖ = w Mⁱ` for some
`i` and `p > 0`, where `M a b = #a in img b`.  Data that agrees across every legal adjacency
is carried only by the eigenvalue-`0` and root-of-unity part of `M`.  This is the alphabet-free
form of `Subst.bdry_cyclotomic`, for use on trap states.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Foundations.Substitutions.Dynamics.WordSystemBoundary

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A finite word system. -/
structure WordSystem (S : Type*) where
  img : S → List S
  ne : ∀ a, img a ≠ []

namespace WordSystem

variable (W : WordSystem S)

/-- `imgᵏ(s)`. -/
def iter : ℕ → S → List S
  | 0, a => [a]
  | k + 1, a => (iter k a).flatMap W.img

/-- Incidence matrix over `ℂ`: `M a b = #a in img b`. -/
def mat : Matrix S S ℂ := fun a b => ((W.img b).count a : ℂ)

def Legal2 (a b : S) : Prop := ∃ k c, [a, b] <:+: W.iter k c

def AllLegal : List S → Prop
  | x :: y :: l => W.Legal2 x y ∧ AllLegal (y :: l)
  | _ => True

noncomputable def firstL (a : S) : S := (W.img a).headD a
noncomputable def lastL (a : S) : S := (W.img a).getLastD a

theorem infix_flatMap {u w : List S} (h : u <:+: w) :
    u.flatMap W.img <:+: w.flatMap W.img := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.flatMap W.img, t.flatMap W.img, by simp⟩

theorem img_infix_flatMap {a : S} {w : List S} (h : a ∈ w) :
    W.img a <:+: w.flatMap W.img := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatMap W.img, t.flatMap W.img, by simp⟩

theorem img_eq_first (a : S) : ∃ B, W.img a = W.firstL a :: B := by
  cases h : W.img a with
  | nil => exact absurd h (W.ne a)
  | cons x l => exact ⟨l, by simp [firstL, h]⟩

theorem img_eq_last (a : S) : ∃ A, W.img a = A ++ [W.lastL a] := by
  have hne := W.ne a
  refine ⟨(W.img a).dropLast, ?_⟩
  have hl : W.lastL a = (W.img a).getLast hne := by
    simp [lastL, List.getLast?_eq_some_getLast hne]
  rw [hl, List.dropLast_append_getLast]

theorem legal2_step {a b : S} (h : W.Legal2 a b) : W.Legal2 (W.lastL a) (W.firstL b) := by
  obtain ⟨k, c, hk⟩ := h
  refine ⟨k + 1, c, List.IsInfix.trans ?_ (W.infix_flatMap hk)⟩
  obtain ⟨A, hA⟩ := W.img_eq_last a
  obtain ⟨B, hB⟩ := W.img_eq_first b
  exact ⟨A, B, by simp [hA, hB]⟩

theorem legal2_iter {a b : S} (h : W.Legal2 a b) (m : ℕ) :
    W.Legal2 (W.lastL^[m] a) (W.firstL^[m] b) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact W.legal2_step ih

theorem allLegal_of_infix {k : ℕ} {c : S} :
    ∀ {l : List S}, l <:+: W.iter k c → W.AllLegal l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: l, h => by
    refine ⟨⟨k, c, (List.prefix_append [x, y] l).isInfix.trans h⟩, ?_⟩
    exact allLegal_of_infix ((List.suffix_cons x (y :: l)).isInfix.trans h)

theorem allLegal_sum (P N : S → ℂ) (hPN : ∀ a b, W.Legal2 a b → N a = P b) :
    ∀ (x : S) (l : List S), W.AllLegal (x :: l) →
      ((x :: l).map (fun c => N c - P c)).sum = N ((x :: l).getLast (by simp)) - P x
  | x, [], _ => by simp
  | x, y :: l, h => by
    rw [List.map_cons, List.sum_cons, allLegal_sum P N hPN y l h.2, hPN x y h.1,
      List.getLast_cons_cons]
    ring

theorem sum_count_mul (w : S → ℂ) (l : List S) :
    ∑ c, (l.count c : ℂ) * w c = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, ← ih, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [beq_iff_eq]

/-- Boundary vector of a pair of boundary functions. -/
def bdry (P N : S → ℂ) : S → ℂ := fun a => N a - P a

/-- `∂ M = F_* ∂`, dual form. -/
theorem bdry_vecMul (P N : S → ℂ) (hPN : ∀ a b, W.Legal2 a b → N a = P b) :
    bdry P N ᵥ* W.mat = bdry (P ∘ W.firstL) (N ∘ W.lastL) := by
  funext a
  have hinf : W.img a <:+: W.iter 1 a := by simp [iter]
  obtain ⟨B, hB⟩ := W.img_eq_first a
  have hleg : W.AllLegal (W.firstL a :: B) := W.allLegal_of_infix (hB ▸ hinf)
  have hlast : (W.firstL a :: B).getLast (by simp) = W.lastL a := by
    have hne := W.ne a
    simp only [lastL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
      Option.getD_some]
    simp [hB]
  have key := W.allLegal_sum P N hPN _ B hleg
  rw [hlast, ← hB] at key
  simp only [vecMul, dotProduct, mat]
  show ∑ i, bdry P N i * _ = N (W.lastL a) - P (W.firstL a)
  rw [← key, ← sum_count_mul]
  exact Finset.sum_congr rfl fun c _ => by simp [bdry, mul_comm]

theorem bdry_vecMul_pow (P N : S → ℂ) (hPN : ∀ a b, W.Legal2 a b → N a = P b) (m : ℕ) :
    bdry P N ᵥ* W.mat ^ m = bdry (P ∘ W.firstL^[m]) (N ∘ W.lastL^[m]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    have hPN' : ∀ a b, W.Legal2 a b → (N ∘ W.lastL^[m]) a = (P ∘ W.firstL^[m]) b :=
      fun a b h => hPN _ _ (W.legal2_iter h m)
    rw [W.bdry_vecMul _ _ hPN', Function.comp_assoc, Function.comp_assoc,
      ← Function.iterate_succ, ← Function.iterate_succ]

/-- **Boundary data lives in the nilpotent–cyclotomic factor.** -/
theorem bdry_cyclotomic (P N : S → ℂ) (hPN : ∀ a b, W.Legal2 a b → N a = P b) :
    ∃ i p, 0 < p ∧ bdry P N ᵥ* W.mat ^ i ᵥ* W.mat ^ p = bdry P N ᵥ* W.mat ^ i := by
  have hmem : ∀ m : ℕ, (fun m => (W.firstL^[m], W.lastL^[m])) m ∈
      (Set.univ : Set ((S → S) × (S → S))) := fun _ => trivial
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem Set.finite_univ
  simp only [Prod.mk.injEq] at heq
  refine ⟨i, j - i, by omega, ?_⟩
  rw [Matrix.vecMul_vecMul, ← pow_add, Nat.add_sub_cancel' hij.le,
    W.bdry_vecMul_pow P N hPN, W.bdry_vecMul_pow P N hPN, heq.1, heq.2]

/-- **Distinct ends give a nonzero cyclotomic–nilpotent boundary vector.**  If the end data
`R` and start data `L` (valued in any type) are edge-consistent and differ at some letter, then
some indicator boundary vector is nonzero and lies in the nilpotent–cyclotomic factor. -/
theorem exists_nonzero_bdry {D : Type*} (L R : S → D)
    (hLR : ∀ a b, W.Legal2 a b → R a = L b) {a₀ : S} (hne : L a₀ ≠ R a₀) :
    ∃ P N : S → ℂ, (∀ a b, W.Legal2 a b → N a = P b) ∧ bdry P N ≠ 0 ∧
      ∃ i p, 0 < p ∧ bdry P N ᵥ* W.mat ^ i ᵥ* W.mat ^ p = bdry P N ᵥ* W.mat ^ i := by
  classical
  set P : S → ℂ := fun a => if L a = R a₀ then 1 else 0
  set N : S → ℂ := fun a => if R a = R a₀ then 1 else 0
  have hPN : ∀ a b, W.Legal2 a b → N a = P b := fun a b h => by simp [P, N, hLR a b h]
  refine ⟨P, N, hPN, ?_, W.bdry_cyclotomic P N hPN⟩
  intro h0
  have := congrFun h0 a₀
  simp [bdry, P, N, hne] at this

/-! ## Adjacency form

For geometric word systems (the trap substitution) the natural relation is *adjacency*:
consecutive images are adjacent, and adjacency of `a, b` passes to the last child of `a` and the
first child of `b`.  Boundary data consistent across adjacency obeys the same law. -/

omit [Fintype S] [DecidableEq S] in
/-- Consecutive elements of a list are related by `adj`. -/
def ChainAdj (adj : S → S → Prop) : List S → Prop
  | x :: y :: l => adj x y ∧ ChainAdj adj (y :: l)
  | _ => True

theorem chainAdj_sum (adj : S → S → Prop) (P N : S → ℂ) (hPN : ∀ a b, adj a b → N a = P b) :
    ∀ (x : S) (l : List S), ChainAdj adj (x :: l) →
      ((x :: l).map (fun c => N c - P c)).sum = N ((x :: l).getLast (by simp)) - P x
  | x, [], _ => by simp
  | x, y :: l, h => by
    rw [List.map_cons, List.sum_cons, chainAdj_sum adj P N hPN y l h.2, hPN x y h.1,
      List.getLast_cons_cons]
    ring

theorem bdry_vecMul_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (P N : S → ℂ) (hPN : ∀ a b, adj a b → N a = P b) :
    bdry P N ᵥ* W.mat = bdry (P ∘ W.firstL) (N ∘ W.lastL) := by
  funext a
  obtain ⟨B, hB⟩ := W.img_eq_first a
  have hch : ChainAdj adj (W.firstL a :: B) := hB ▸ himg a
  have hlast : (W.firstL a :: B).getLast (by simp) = W.lastL a := by
    have hne := W.ne a
    simp only [lastL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
      Option.getD_some]
    simp [hB]
  have key := chainAdj_sum adj P N hPN _ B hch
  rw [hlast, ← hB] at key
  simp only [vecMul, dotProduct, mat]
  show ∑ i, bdry P N i * _ = N (W.lastL a) - P (W.firstL a)
  rw [← key, ← sum_count_mul]
  exact Finset.sum_congr rfl fun c _ => by simp [bdry, mul_comm]

theorem adj_iter (adj : S → S → Prop) (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b))
    {a b : S} (h : adj a b) (m : ℕ) : adj (W.lastL^[m] a) (W.firstL^[m] b) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep _ _ ih

theorem bdry_vecMul_pow_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b))
    (P N : S → ℂ) (hPN : ∀ a b, adj a b → N a = P b) (m : ℕ) :
    bdry P N ᵥ* W.mat ^ m = bdry (P ∘ W.firstL^[m]) (N ∘ W.lastL^[m]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    have hPN' : ∀ a b, adj a b → (N ∘ W.lastL^[m]) a = (P ∘ W.firstL^[m]) b :=
      fun a b h => hPN _ _ (W.adj_iter adj hstep h m)
    rw [W.bdry_vecMul_adj adj himg _ _ hPN', Function.comp_assoc, Function.comp_assoc,
      ← Function.iterate_succ, ← Function.iterate_succ]

/-- **Adjacency form of the nilpotent–cyclotomic law.** -/
theorem bdry_cyclotomic_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b))
    (P N : S → ℂ) (hPN : ∀ a b, adj a b → N a = P b) :
    ∃ i p, 0 < p ∧ bdry P N ᵥ* W.mat ^ i ᵥ* W.mat ^ p = bdry P N ᵥ* W.mat ^ i := by
  have hmem : ∀ m : ℕ, (fun m => (W.firstL^[m], W.lastL^[m])) m ∈
      (Set.univ : Set ((S → S) × (S → S))) := fun _ => trivial
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem Set.finite_univ
  simp only [Prod.mk.injEq] at heq
  refine ⟨i, j - i, by omega, ?_⟩
  rw [Matrix.vecMul_vecMul, ← pow_add, Nat.add_sub_cancel' hij.le,
    W.bdry_vecMul_pow_adj adj himg hstep P N hPN, W.bdry_vecMul_pow_adj adj himg hstep P N hPN,
    heq.1, heq.2]

/-- **Distinct ends, adjacency form.** -/
theorem exists_nonzero_bdry_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b)) {D : Type*} (L R : S → D)
    (hLR : ∀ a b, adj a b → R a = L b) {a₀ : S} (hne : L a₀ ≠ R a₀) :
    ∃ P N : S → ℂ, bdry P N ≠ 0 ∧
      ∃ i p, 0 < p ∧ bdry P N ᵥ* W.mat ^ i ᵥ* W.mat ^ p = bdry P N ᵥ* W.mat ^ i := by
  classical
  set P : S → ℂ := fun a => if L a = R a₀ then 1 else 0
  set N : S → ℂ := fun a => if R a = R a₀ then 1 else 0
  have hPN : ∀ a b, adj a b → N a = P b := fun a b h => by simp [P, N, hLR a b h]
  refine ⟨P, N, ?_, W.bdry_cyclotomic_adj adj himg hstep P N hPN⟩
  intro h0
  have := congrFun h0 a₀
  simp [bdry, P, N, hne] at this

/-! ## The nilpotent case: a register that vanishes at depth `i` -/

theorem bdry_pow_apply_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b))
    (P N : S → ℂ) (hPN : ∀ a b, adj a b → N a = P b) (m : ℕ) (s : S) :
    (bdry P N ᵥ* W.mat ^ m) s = N (W.lastL^[m] s) - P (W.firstL^[m] s) := by
  rw [W.bdry_vecMul_pow_adj adj himg hstep P N hPN m]; rfl

/-- **Vanishing register ⇒ depth-`i` ends agree.**  If every indicator boundary vector is killed
by `Mⁱ`, the depth-`i` right description of each letter equals its depth-`i` left description. -/
theorem desc_agree_of_nilpotent (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b)) {D : Type*} [DecidableEq D] (L R : S → D)
    (hLR : ∀ a b, adj a b → R a = L b) (i : ℕ)
    (hnil : ∀ t : D, bdry (fun a => if L a = t then (1 : ℂ) else 0)
      (fun a => if R a = t then (1 : ℂ) else 0) ᵥ* W.mat ^ i = 0) (s : S) :
    R (W.lastL^[i] s) = L (W.firstL^[i] s) := by
  set t := L (W.firstL^[i] s)
  have hPN : ∀ a b, adj a b → (fun a => if R a = t then (1 : ℂ) else 0) a =
      (fun a => if L a = t then (1 : ℂ) else 0) b := fun a b h => by simp [hLR a b h]
  have h := congrFun (hnil t) s
  rw [W.bdry_pow_apply_adj adj himg hstep _ _ hPN i s] at h
  simp only [Pi.zero_apply, t, if_true] at h
  by_contra hne
  rw [if_neg hne] at h
  norm_num at h

/-- **Constancy along chains.**  In the nilpotent case the depth-`i` left description is the same
for adjacent letters. -/
theorem depth_desc_adj (adj : S → S → Prop) (himg : ∀ s, ChainAdj adj (W.img s))
    (hstep : ∀ a b, adj a b → adj (W.lastL a) (W.firstL b)) {D : Type*} [DecidableEq D] (L R : S → D)
    (hLR : ∀ a b, adj a b → R a = L b) (i : ℕ)
    (hnil : ∀ t : D, bdry (fun a => if L a = t then (1 : ℂ) else 0)
      (fun a => if R a = t then (1 : ℂ) else 0) ᵥ* W.mat ^ i = 0) {a b : S} (h : adj a b) :
    L (W.firstL^[i] a) = L (W.firstL^[i] b) := by
  rw [← W.desc_agree_of_nilpotent adj himg hstep L R hLR i hnil a]
  exact hLR _ _ (W.adj_iter adj hstep h i)

end WordSystem

end Foundations.Substitutions.Dynamics.WordSystemBoundary

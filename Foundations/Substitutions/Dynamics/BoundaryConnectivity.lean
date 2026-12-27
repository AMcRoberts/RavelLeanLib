import Foundations.Substitutions.Dynamics.PisotPrimitive
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Boundary connectivity: the legal two-word graph of an invertible Pisot substitution

Give each letter `a` a start vertex `a⁺` and an end vertex `a⁻`, and join `a⁻` to `b⁺` whenever
`ab` is a legal two-letter word.  Data attached to tile boundaries that is consistent across
every legal adjacency is a pair `L, R : Fin n → α` with `R a = L b` for legal `ab` (`L` at the
start of a tile, `R` at its end).

`legal_boundary_eq`: for an invertible Pisot substitution every such pair has `L = R`, and
`legal_boundary_const`: `R` is constant.  So the bipartite legal two-word graph is connected.

Proof (dual form of `∂ M = F_* ∂`): the boundary vector `w a = N a - P a` of an edge-consistent
pair satisfies `w M = w'`, where `w'` is the boundary vector of the pulled-back pair
`(P ∘ first ∘ σ, N ∘ last ∘ σ)` (the internal boundaries of each image word telescope).  The
first/last-letter maps are self-maps of a finite set, so their iterates repeat: `w Mⁱ Mᵖ = w Mⁱ`.
A Pisot matrix has no root-of-unity eigenvalue and is invertible, so `w = 0`.
-/

open Polynomial Matrix

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- `ab` is a legal two-letter word: it occurs in some `σᵏ(c)`. -/
def Legal2 (a b : Fin n) : Prop := ∃ k c, [a, b] <:+: σ.iter k c

/-- Every consecutive pair of the word is legal. -/
def AllLegal : List (Fin n) → Prop
  | x :: y :: l => σ.Legal2 x y ∧ AllLegal (y :: l)
  | _ => True

/-- First letter of `σ(a)` (default `a` if empty). -/
def firstL (a : Fin n) : Fin n := (σ.img a).headD a

/-- Last letter of `σ(a)` (default `a` if empty). -/
def lastL (a : Fin n) : Fin n := (σ.img a).getLastD a

theorem infix_flatMap {u w : List (Fin n)} (h : u <:+: w) :
    u.flatMap σ.img <:+: w.flatMap σ.img := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.flatMap σ.img, t.flatMap σ.img, by simp⟩

theorem img_infix_flatMap {a : Fin n} {w : List (Fin n)} (h : a ∈ w) :
    σ.img a <:+: w.flatMap σ.img := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatMap σ.img, t.flatMap σ.img, by simp⟩

theorem img_eq_first (hne : ∀ a, σ.img a ≠ []) (a : Fin n) :
    ∃ B, σ.img a = σ.firstL a :: B := by
  have hne := hne a
  cases h : σ.img a with
  | nil => exact absurd h hne
  | cons x l => exact ⟨l, by simp [firstL, h]⟩

theorem img_eq_last (hne : ∀ a, σ.img a ≠ []) (a : Fin n) :
    ∃ A, σ.img a = A ++ [σ.lastL a] := by
  have hne := hne a
  refine ⟨(σ.img a).dropLast, ?_⟩
  have hl : σ.lastL a = (σ.img a).getLast hne := by
    simp [lastL, List.getLast?_eq_some_getLast hne]
  rw [hl, List.dropLast_append_getLast]

/-- A legal adjacency `ab` yields the legal adjacency `last σ(a) · first σ(b)`. -/
theorem legal2_step (hne : ∀ a, σ.img a ≠ []) {a b : Fin n} (h : σ.Legal2 a b) :
    σ.Legal2 (σ.lastL a) (σ.firstL b) := by
  obtain ⟨k, c, hk⟩ := h
  refine ⟨k + 1, c, List.IsInfix.trans ?_ (σ.infix_flatMap hk)⟩
  obtain ⟨A, hA⟩ := σ.img_eq_last hne a
  obtain ⟨B, hB⟩ := σ.img_eq_first hne b
  refine ⟨A, B, ?_⟩
  simp [hA, hB]

theorem legal2_iter (hne : ∀ a, σ.img a ≠ []) {a b : Fin n} (h : σ.Legal2 a b) (m : ℕ) :
    σ.Legal2 (σ.lastL^[m] a) (σ.firstL^[m] b) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact σ.legal2_step hne ih

theorem allLegal_of_infix {k : ℕ} {c : Fin n} :
    ∀ {l : List (Fin n)}, l <:+: σ.iter k c → σ.AllLegal l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: l, h => by
    refine ⟨⟨k, c, (List.prefix_append [x, y] l).isInfix.trans h⟩, ?_⟩
    exact allLegal_of_infix ((List.suffix_cons x (y :: l)).isInfix.trans h)

/-- Telescoping along a legal word. -/
theorem allLegal_sum (P N : Fin n → ℂ) (hPN : ∀ a b, σ.Legal2 a b → N a = P b) :
    ∀ (x : Fin n) (l : List (Fin n)), σ.AllLegal (x :: l) →
      ((x :: l).map (fun c => N c - P c)).sum = N ((x :: l).getLast (by simp)) - P x
  | x, [], _ => by simp
  | x, y :: l, h => by
    rw [List.map_cons, List.sum_cons, allLegal_sum P N hPN y l h.2, hPN x y h.1,
      List.getLast_cons_cons]
    ring

theorem sum_count_mul (w : Fin n → ℂ) (l : List (Fin n)) :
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
def bdry (P N : Fin n → ℂ) : Fin n → ℂ := fun a => N a - P a

/-- **`∂ M = F_* ∂`** (dual form). -/
theorem bdry_vecMul (hne : ∀ a, σ.img a ≠ []) (hocc : ∀ a, ∃ k c, a ∈ σ.iter k c)
    (P N : Fin n → ℂ) (hPN : ∀ a b, σ.Legal2 a b → N a = P b) :
    bdry P N ᵥ* σ.mat.map (Int.castRingHom ℂ) = bdry (P ∘ σ.firstL) (N ∘ σ.lastL) := by
  funext a
  obtain ⟨k, c, hkc⟩ := hocc a
  have hinf : σ.img a <:+: σ.iter (k + 1) c := σ.img_infix_flatMap hkc
  obtain ⟨B, hB⟩ := σ.img_eq_first hne a
  have hleg : σ.AllLegal (σ.firstL a :: B) := σ.allLegal_of_infix (hB ▸ hinf)
  have hlast : (σ.firstL a :: B).getLast (by simp) = σ.lastL a := by
    have hne := hne a
    simp only [lastL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    simp [hB]
  have key := σ.allLegal_sum P N hPN _ B hleg
  rw [hlast, ← hB] at key
  simp only [vecMul, dotProduct, Matrix.map_apply, mat, eq_intCast, Int.cast_natCast, bdry,
    Function.comp]
  rw [← key, ← sum_count_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem bdry_vecMul_pow (hne : ∀ a, σ.img a ≠ []) (hocc : ∀ a, ∃ k c, a ∈ σ.iter k c)
    (P N : Fin n → ℂ) (hPN : ∀ a b, σ.Legal2 a b → N a = P b) (m : ℕ) :
    bdry P N ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ m =
      bdry (P ∘ σ.firstL^[m]) (N ∘ σ.lastL^[m]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    have hPN' : ∀ a b, σ.Legal2 a b →
        (N ∘ σ.lastL^[m]) a = (P ∘ σ.firstL^[m]) b :=
      fun a b h => hPN _ _ (σ.legal2_iter hne h m)
    rw [σ.bdry_vecMul hne hocc _ _ hPN', Function.comp_assoc, Function.comp_assoc,
      ← Function.iterate_succ, ← Function.iterate_succ]

/-- A Pisot matrix has no root-of-unity eigenvalue, so `u Mᵖ = u` with `p > 0` forces `u = 0`. -/
theorem vecMul_pow_fixed_zero {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β) (u : Fin n → ℂ)
    {p : ℕ} (hp : 0 < p) (hu : u ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ p = u) : u = 0 := by
  classical
  by_contra hu0
  set MC := σ.mat.map (Int.castRingHom ℂ)
  have hdet : (1 - MC ^ p).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨u, hu0, ?_⟩
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hu, sub_self]
  have h1 : (1 : ℂ) ∈ spectrum ℂ (MC ^ p) := by
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  rw [spectrum.map_pow_of_pos MC hp] at h1
  obtain ⟨μ, hμ, hμp⟩ := h1
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hμ
  have hpC : (σ.mat.charpoly.map (Int.castRingHom ℂ)) ≠ 0 :=
    (hP.1.map (Int.castRingHom ℂ)).ne_zero
  have hmem : μ ∈ (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots hpC).2 hμ
  have hn1 : ‖μ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hμp (by omega)
  by_cases hb : μ = (β : ℂ)
  · rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hP.2.1])] at hn1
    linarith [hP.2.1]
  · have := hP.2.2.2 _ hmem hb
    linarith

/-- **Boundary data lives in the nilpotent-and-cyclotomic part** (any substitution).  For an
arbitrary substitution with nonempty images in which every letter occurs, the boundary vector
of edge-consistent data satisfies `w Mⁱ (Mᵖ - 1) = 0` for some `i` and `p > 0`: it lies in the
generalized left eigenspaces of `M` for the eigenvalue `0` and the `p`-th roots of unity.  Data
that is consistent across every legal adjacency can only be carried by such a spectral factor;
for an irreducible Pisot matrix there is none (`bdry_eq_zero`). -/
theorem bdry_cyclotomic (hne : ∀ a, σ.img a ≠ []) (hocc : ∀ a, ∃ k c, a ∈ σ.iter k c)
    (P N : Fin n → ℂ) (hPN : ∀ a b, σ.Legal2 a b → N a = P b) :
    ∃ i p, 0 < p ∧ bdry P N ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ i ᵥ*
      σ.mat.map (Int.castRingHom ℂ) ^ p = bdry P N ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ i := by
  have hmem : ∀ m : ℕ, (fun m => (σ.firstL^[m], σ.lastL^[m])) m ∈ (Set.univ :
      Set ((Fin n → Fin n) × (Fin n → Fin n))) := fun _ => trivial
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem Set.finite_univ
  simp only [Prod.mk.injEq] at heq
  refine ⟨i, j - i, by omega, ?_⟩
  rw [Matrix.vecMul_vecMul, ← pow_add, Nat.add_sub_cancel' hij.le,
    σ.bdry_vecMul_pow hne hocc P N hPN, σ.bdry_vecMul_pow hne hocc P N hPN, heq.1, heq.2]

/-- **Boundary vectors vanish.**  For an invertible Pisot substitution, an edge-consistent pair
of boundary functions has `N = P`. -/
theorem bdry_eq_zero (hσ : σ.InvertiblePisot) (P N : Fin n → ℂ)
    (hPN : ∀ a b, σ.Legal2 a b → N a = P b) : ∀ a, N a = P a := by
  classical
  obtain ⟨hdet, β, hP⟩ := hσ
  obtain ⟨p, hp⟩ := σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive ⟨hdet, β, hP⟩)
  have hocc : ∀ a, ∃ k c, a ∈ σ.iter k c := fun a => ⟨p, a, hp a a⟩
  set MC := σ.mat.map (Int.castRingHom ℂ)
  have hmem : ∀ m : ℕ, (fun m => (σ.firstL^[m], σ.lastL^[m])) m ∈ (Set.univ :
      Set ((Fin n → Fin n) × (Fin n → Fin n))) := fun _ => trivial
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem Set.finite_univ
  simp only [Prod.mk.injEq] at heq
  have hfix : (bdry P N ᵥ* MC ^ i) ᵥ* MC ^ (j - i) = bdry P N ᵥ* MC ^ i := by
    rw [Matrix.vecMul_vecMul, ← pow_add, Nat.add_sub_cancel' hij.le,
      σ.bdry_vecMul_pow (σ.img_ne_nil hdet) hocc P N hPN, σ.bdry_vecMul_pow (σ.img_ne_nil hdet) hocc P N hPN, heq.1, heq.2]
  have hu := σ.vecMul_pow_fixed_zero hP _ (by omega) hfix
  have hdetC : (MC ^ i).det ≠ 0 := by
    rw [Matrix.det_pow]
    refine pow_ne_zero _ ?_
    rw [show MC.det = ((σ.mat.det : ℤ) : ℂ) from (RingHom.map_det _ _).symm]
    exact_mod_cast hdet
  have hb : bdry P N = 0 := by
    by_contra hne
    exact hdetC (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hne, hu⟩)
  intro a
  have := congrFun hb a
  simp only [bdry, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

/-- **Start and end of every letter lie in one boundary component.** -/
theorem legal_boundary_eq (hσ : σ.InvertiblePisot) {α : Type*} (L R : Fin n → α)
    (h : ∀ a b, σ.Legal2 a b → R a = L b) : ∀ a, L a = R a := by
  classical
  intro a
  have := σ.bdry_eq_zero hσ (fun x => if L x = R a then 1 else 0)
    (fun x => if R x = R a then 1 else 0) (fun x y hxy => by simp [h x y hxy]) a
  by_contra hne
  simp [hne] at this

theorem allLegal_const {α : Type*} (f : Fin n → α) (hf : ∀ a b, σ.Legal2 a b → f a = f b) :
    ∀ (x : Fin n) (l : List (Fin n)), σ.AllLegal (x :: l) → ∀ y ∈ x :: l, f y = f x
  | x, [], _ => by simp
  | x, z :: l, h => by
    intro y hy
    have hz := hf x z h.1
    rcases List.mem_cons.1 hy with rfl | hy
    · rfl
    · rw [allLegal_const f hf z l h.2 y hy, hz]

/-- **The legal two-word graph is connected**: edge-consistent boundary data is constant. -/
theorem legal_boundary_const (hσ : σ.InvertiblePisot) {α : Type*} (L R : Fin n → α)
    (h : ∀ a b, σ.Legal2 a b → R a = L b) : ∀ a b, R a = R b := by
  have hLR := σ.legal_boundary_eq hσ L R h
  have hRR : ∀ a b, σ.Legal2 a b → R a = R b := fun a b hab => (h a b hab).trans (hLR b)
  obtain ⟨hdet, β, hP⟩ := hσ
  obtain ⟨p, hp⟩ := σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive ⟨hdet, β, hP⟩)
  intro a b
  have hne : σ.iter p a ≠ [] := by
    intro h0; have := hp a a; simp [h0] at this
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
  have hleg : σ.AllLegal (x :: l) := σ.allLegal_of_infix (k := p) (c := a)
    (by rw [hxl])
  have ha := σ.allLegal_const R hRR x l hleg a (by rw [← hxl]; exact hp a a)
  have hb := σ.allLegal_const R hRR x l hleg b (by rw [← hxl]; exact hp b a)
  rw [ha, hb]

end Subst

end PisotSpec

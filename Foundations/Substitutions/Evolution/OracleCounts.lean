import Foundations.Substitutions.Evolution.OracleCA
import Foundations.Substitutions.Dynamics.PisotExactCounts

/-! # The oracle's columns are the CA's tile counts, exactly

Running the oracle (equivalently the CA) on `K` copies of a substitution's
directive gives columns equal to the letter counts of the `K`-th iterate.
For an invertible Pisot substitution each column entry is therefore exactly
a fixed combination of the `K`-th powers of all eigenvalues, the expanding
time direction and every contracting space direction, for every `K`.
-/

namespace Foundations.Substitutions.Evolution.FaceOracle

open PisotSpec PisotSpec.Subst

variable {n : Nat}

theorem iter_succ_left (σ : Subst n) (K : ℕ) (b : Fin n) :
    σ.iter (K+1) b = (σ.img b).flatMap (σ.iter K) := by
  rw [show K+1 = 1+K from add_comm K 1, σ.iter_add]
  simp [Subst.iter]

/-- The oracle's columns after `K` copies of a directive are the letter
counts of the `K`-th iterate. -/
theorem compile_columns (σ : Subst n) (K : ℕ) (b a : Fin n) :
    (compile n (List.replicate K σ.img)).col b a = ((σ.iter K b).count a : ℤ) := by
  induction K generalizing b with
  | zero =>
    change unit b a = (([b] : List (Fin n)).count a : ℤ)
    unfold unit
    by_cases h : a = b
    · rw [if_pos h, h, List.count_singleton_self]
      rfl
    · rw [if_neg h, List.count_singleton, if_neg (fun e => h (beq_iff_eq.mp e).symm)]
      rfl
  | succ K ih =>
    rw [List.replicate_succ', compile, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ((extend (compile n (List.replicate K σ.img)) σ.img).col) b a = _
    simp only [extend, cache_eq, width]
    rw [iter_succ_left, List.count_flatMap, Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact ih c

/-- The same for the CA history. -/
theorem history_columns (σ : Subst n) (p : Vec n → Bool) (K : ℕ) (b a : Fin n) :
    (history p (List.replicate K σ.img)).1 b a = ((σ.iter K b).count a : ℤ) := by
  rw [history_eq]
  exact compile_columns σ K b a

/-- The cheat sheet: every oracle (and CA) column entry at every level is
exactly a fixed combination of the powers of all eigenvalues. -/
theorem oracle_exact_columns (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (hdet : σ.mat.det ≠ 0) (p : Vec n → Bool) (a b : Fin n) :
    ∃ c : (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots.toFinset → ℂ, ∀ K : ℕ,
      (((history p (List.replicate K σ.img)).1 b a : ℤ) : ℂ) = ∑ μ, c μ * (μ : ℂ) ^ K := by
  obtain ⟨c, hc⟩ := exact_counts σ β hP hdet a b
  refine ⟨c, fun K => ?_⟩
  rw [history_columns, Int.cast_natCast]
  exact hc K

/-- Geometry at a cut. No earlier configurations are stored. -/
@[ext] structure Cut (n : ℕ) where
  col : Fin n → Vec n
  nonneg : ∀ i j, 0 ≤ col i j

namespace Cut

def power (σ : Subst n) (k : ℕ) : Cut n where
  col b a := (σ.mat ^ k) a b
  nonneg b a := by rw [σ.mat_pow_apply]; exact Int.natCast_nonneg _

theorem power_eq (σ : Subst n) (k : ℕ) (p : Vec n → Bool) :
    (power σ k).col = (history p (List.replicate k σ.img)).1 := by
  funext b a
  rw [history_columns]
  exact σ.mat_pow_apply k a b

/-- Evaluate all levels from one table of mode coefficients. The integer
projection is exact because the mode sum is an integer in ℂ. -/
theorem spectral (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (det : σ.mat.det ≠ 0) :
    ∃ c : Fin n → Fin n → (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots.toFinset → ℂ,
      ∀ k b a, (power σ k).col b a = ⌊(∑ μ, c b a μ * (μ : ℂ) ^ k).re⌋ ∧
        ((power σ k).col b a : ℂ) = ∑ μ, c b a μ * (μ : ℂ) ^ k := by
  choose c hc using fun (b a : Fin n) => pisot_exact_entries σ.mat β hP det a b
  refine ⟨c, fun k b a => ⟨?_, hc b a k⟩⟩
  rw [← hc b a k, Complex.intCast_re, Int.floor_intCast]
  rfl

/-- One spectral table for every cut and every face. -/
noncomputable def modes (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (det : σ.mat.det ≠ 0) (k : ℕ) : Cut n where
  col b a := ⌊(∑ μ, (spectral σ β hP det).choose b a μ * (μ : ℂ) ^ k).re⌋
  nonneg b a := by
    rw [← ((spectral σ β hP det).choose_spec k b a).1]
    exact (power σ k).nonneg b a

theorem modes_eq (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (det : σ.mat.det ≠ 0) (k : ℕ) : modes σ β hP det k = power σ k := by
  have e : (modes σ β hP det k).col = (power σ k).col := by
    funext b a
    exact ((spectral σ β hP det).choose_spec k b a).1.symm
  exact Cut.ext e

def place (C : Cut n) (origin v : Vec n) : Vec n :=
  fun a => origin a + ∑ b, C.col b a * v b

/-- Start oracle descent at the cut. F is queried only at the selected
source address. No synchronous tick or expanded word is constructed. -/
def read (C : Cut n) (p : Vec n → Bool) (u : List (Rule n)) (F : Field n) : Field n :=
  (u.foldl extend ⟨C.col, fun _ => F⟩).read p

theorem read_eq (C : Cut n) (p : Vec n → Bool) (past future : List (Rule n))
    (h : C.col = (history p past).1) (F : Field n) :
    C.read p future F = advance p past future F := by
  suffices ∀ (A : Program n) (u : List (Rule n)), A.col = (history p u).1 →
      (future.foldl extend A).read p = advance p u future (A.read p) from
    this ⟨C.col, fun _ => F⟩ past h
  induction future with
  | nil => exact fun _ _ _ => rfl
  | cons s rest ih =>
    intro A u hu
    have hs : history p (u ++ [s]) = step p s (history p u) := by
      rw [history, List.foldl_append]
      rfl
    have col : (extend A s).col = (history p (u ++ [s])).1 := by
      funext i
      rw [hs]
      simp only [extend, cache_eq, step, hu]
    rw [List.foldl_cons, ih _ _ col, advance, ← hu]
    exact congrArg (advance p (u ++ [s]) rest) (congrArg Prod.snd (step_eq A p s)).symm

/-- A direct descent depends only on incoming values below the query.
No reachability assumption on the cut is necessary. -/
theorem read_local (C : Cut n) (p : Vec n → Bool) (u : List (Rule n))
    (F G : Field n) (x : Vec n) (h : ∀ z, prior z x → F z = G z) :
    C.read p u F x = C.read p u G x := by
  suffices ∀ A B : Program n, A.col = B.col → (∀ i j, 0 ≤ A.col i j) →
      (∀ z, prior z x → A.read p z = B.read p z) →
      (u.foldl extend A).read p x = (u.foldl extend B).read p x from
    this ⟨C.col, fun _ => F⟩ ⟨C.col, fun _ => G⟩ rfl C.nonneg h
  induction u with
  | nil => exact fun _ _ _ _ agree => agree x (fun _ => le_rfl)
  | cons s rest ih =>
    intro A B eq nn agree
    apply ih (extend A s) (extend B s)
    · simp only [extend, eq]
    · intro i j
      simp only [extend, cache_eq]
      exact width_nonneg nn (s i) j
    intro z hz
    funext i
    change seek A p z 0 (s i) = seek B p z 0 (s i)
    suffices ∀ (w : List (Fin n)) (y : Vec n) (k : ℕ), prior y x →
        seek A p y k w = seek B p y k w from this (s i) z 0 hz
    intro w
    induction w with
    | nil => exact fun _ _ _ => rfl
    | cons a w tail =>
      intro y k hy
      simp only [seek, cache_eq, ← eq, agree y hy]
      rw [tail (minus y (A.col a)) (k+1) (fun j => (sub_le_self (y j) (nn a j)).trans (hy j))]

end Cut
end Foundations.Substitutions.Evolution.FaceOracle

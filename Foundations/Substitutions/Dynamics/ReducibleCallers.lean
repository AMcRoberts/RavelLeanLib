import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The reducible callers of a trap cannot carry an irreducible characteristic polynomial

The non-coincident (trap) classes of the substitution census are accounted for by named callers
(lift, letter-merging factor, integer Perron root, symmetry, template).  Every one of them leaves an
invariant subspace of the incidence matrix.  The single linear-algebra fact used:

* `invariant_trivial_of_irreducible_charpoly`: if the characteristic polynomial of `f` is irreducible
  over the field `K`, every `f`-invariant subspace is `⊥` or `⊤`.

so a caller producing a proper nonzero invariant subspace forces `charpoly` reducible.
-/

open Polynomial Module

namespace PisotSpec

section Invariant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Polynomial evaluation commutes with restriction to an invariant submodule. -/
lemma aeval_restrict_apply (f : End K V) (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W)
    (q : K[X]) (w : W) :
    ((aeval (f.restrict hW) q) w : V) = aeval f q (w : V) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [aeval_monomial, Module.End.pow_restrict n hW]

/-- **Irreducible characteristic polynomial ⇒ no proper invariant subspace.** -/
theorem invariant_trivial_of_irreducible_charpoly (f : End K V) (hirr : Irreducible f.charpoly)
    (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  set g : End K W := f.restrict hW with hg
  have hVnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hbot (Subsingleton.elim W ⊥)
  have hWnt : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hbot
  -- minpoly f ∣ charpoly f, charpoly irreducible, minpoly not a unit ⇒ they are associates
  obtain ⟨c, hc⟩ := LinearMap.minpoly_dvd_charpoly f
  have hmf_nu : ¬ IsUnit (minpoly K f) := minpoly.not_isUnit K f
  have hc_unit : IsUnit c := (hirr.isUnit_or_isUnit hc).resolve_left hmf_nu
  have hassoc : Associated (minpoly K f) f.charpoly := ⟨hc_unit.unit, by simpa [mul_comm] using hc.symm⟩
  have hmf_irr : Irreducible (minpoly K f) := hassoc.irreducible_iff.2 hirr
  have hmf0 : minpoly K f ≠ 0 := (minpoly.monic (LinearMap.isIntegral f)).ne_zero
  have hdeg_f : (minpoly K f).natDegree = Module.finrank K V := by
    rw [← LinearMap.charpoly_natDegree f, hc, Polynomial.natDegree_mul hmf0 hc_unit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hc_unit, add_zero]
  -- the restriction g satisfies the minimal polynomial of f, so minpoly g ∣ minpoly f
  have hgann : aeval g (minpoly K f) = 0 := by
    ext w
    rw [hg, aeval_restrict_apply f W hW]
    simp [minpoly.aeval]
  obtain ⟨d, hd⟩ := minpoly.dvd K g hgann
  have hg_nu : ¬ IsUnit (minpoly K g) := minpoly.not_isUnit K g
  have hd_unit : IsUnit d := (hmf_irr.isUnit_or_isUnit hd).resolve_left hg_nu
  have hg0 : minpoly K g ≠ 0 := (minpoly.monic (LinearMap.isIntegral g)).ne_zero
  have hdeg_g : (minpoly K g).natDegree = (minpoly K f).natDegree := by
    have h : (minpoly K f).natDegree = (minpoly K g).natDegree + d.natDegree := by
      rw [hd]; exact Polynomial.natDegree_mul hg0 hd_unit.ne_zero
    rw [h, Polynomial.natDegree_eq_zero_of_isUnit hd_unit, add_zero]
  -- natDegree (minpoly g) ≤ finrank W, via minpoly g ∣ charpoly g
  have hdeg_le : (minpoly K g).natDegree ≤ Module.finrank K W := by
    rw [← LinearMap.charpoly_natDegree g]
    exact Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly g)
      (LinearMap.charpoly_monic g).ne_zero
  have hfin : Module.finrank K V ≤ Module.finrank K W := by
    rw [← hdeg_f, ← hdeg_g]; exact hdeg_le
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) hfin)

end Invariant

section MatrixCallers

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- A proper nonzero invariant subspace of `M` makes `charpoly M` reducible. -/
theorem not_irreducible_of_invariant (M : Matrix n n K) (W : Submodule K (n → K))
    (hW : ∀ v ∈ W, M.mulVec v ∈ W) (h1 : W ≠ ⊥) (h2 : W ≠ ⊤) : ¬ Irreducible M.charpoly := by
  intro hirr
  have hirr' : Irreducible M.mulVecLin.charpoly := by rwa [Matrix.charpoly_mulVecLin]
  rcases invariant_trivial_of_irreducible_charpoly M.mulVecLin hirr' W
      (fun w hw => by simpa using hW w hw) with h | h
  · exact h1 h
  · exact h2 h

/-- **Symmetry.** An incidence matrix equivariant under a non-identity permutation of the letters has a
reducible characteristic polynomial: the functions constant on the orbits form a proper invariant subspace. -/
theorem not_irreducible_of_symmetry [Nonempty n] (M : Matrix n n K) (τ : Equiv.Perm n) (hτ : τ ≠ 1)
    (hM : ∀ i j, M (τ i) (τ j) = M i j) : ¬ Irreducible M.charpoly := by
  let W : Submodule K (n → K) :=
    { carrier := {v | ∀ i, v (τ i) = v i}
      add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]
      zero_mem' := fun i => rfl
      smul_mem' := fun c a ha i => by simp [ha i] }
  refine not_irreducible_of_invariant M W ?_ ?_ ?_
  · intro v hv i
    show (M.mulVec v) (τ i) = (M.mulVec v) i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp τ (fun j => M (τ i) j * v j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hM, hv j]
  · intro h
    have : (fun _ : n => (1 : K)) ∈ W := fun i => rfl
    rw [h] at this
    obtain ⟨i⟩ := ‹Nonempty n›
    have := congrFun (Submodule.mem_bot K |>.1 this) i
    simp at this
  · intro h
    have hex : ∃ i, τ i ≠ i := by
      by_contra hne
      push Not at hne
      exact hτ (Equiv.ext hne)
    obtain ⟨i, hi⟩ := hex
    have hmem : (Pi.single i (1 : K) : n → K) ∈ W := by rw [h]; trivial
    have := hmem i
    simp [hi] at this

/-- **Letter-merging factor.** If `P M = N P` with `P` onto a smaller alphabet, `charpoly M` is reducible
(the kernel of `P` is a proper nonzero invariant subspace). -/
theorem not_irreducible_of_factor {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (M : Matrix n n K) (N : Matrix m m K) (P : Matrix m n K) (hPM : P * M = N * P)
    (hsurj : LinearMap.range P.mulVecLin = ⊤) (hlt : Fintype.card m < Fintype.card n) :
    ¬ Irreducible M.charpoly := by
  refine not_irreducible_of_invariant M (LinearMap.ker P.mulVecLin) ?_ ?_ ?_
  · intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hPM, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro hker
    have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [hsurj, hker, finrank_top, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    omega
  · intro hker
    have h0 : P.mulVecLin = 0 := LinearMap.ker_eq_top.1 hker
    rw [h0, LinearMap.range_zero] at hsurj
    exact bot_ne_top hsurj

/-- **Eigenvector over the field** (an integer Perron root, an integer eigenvalue of a template): in
dimension at least two, `charpoly M` has the linear factor, so it is reducible. -/
theorem not_irreducible_of_eigenvector (M : Matrix n n K) (v : n → K) (hv : v ≠ 0) (μ : K)
    (hMv : M.mulVec v = μ • v) (h2 : 2 ≤ Fintype.card n) : ¬ Irreducible M.charpoly := by
  refine not_irreducible_of_invariant M (Submodule.span K {v}) ?_ ?_ ?_
  · intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Matrix.mulVec_smul, hMv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · intro h
    exact hv (Submodule.span_singleton_eq_bot.1 h)
  · intro h
    have h1 := finrank_span_singleton (K := K) hv
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    omega

end MatrixCallers

end PisotSpec

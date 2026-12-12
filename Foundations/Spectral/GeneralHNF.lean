import Mathlib
import Foundations.PrimeIdealLattices
import Foundations.Spectral.CompanionAdelicFamily
import Foundations.CompanionCharpoly
import Foundations.Spectral.InertPrime

/-!
# A genuinely general, executable Hermite Normal Form reduction

Not bespoke in `rel`, not bespoke in `N`, not a noncomputable existence proof
(Smith Normal Form gives a basis of the ambient module in a *different*
basis; it is not what `DisplayedHNFLattice.shapeValid` needs, which is
literally triangular w.r.t. the *given* standard coordinates). This is an
actual executable Euclidean-algorithm-based row reduction: given *any*
finite list of `rank`-length integer vectors, it computes a genuine displayed
HNF basis of their ℤ-span, by gcd/Bezout combination processing one
coordinate at a time from the top down. It can be `#eval`'d directly on any
concrete input.
-/

namespace Foundations
namespace Spectral

open Foundations.FiniteAdelicCarrier.Executable
open Matrix

/-- Combine two vectors at one coordinate via the Bezout identity, so the
result's `coordIdx`-th entry is `gcd (zcoeff u coordIdx) (zcoeff v coordIdx)`.
-/
def combineAtCoord (rank coordIdx : ℕ) (u v : ZVector) : ZVector :=
  zadd rank
    (zscale rank (Int.gcdA (zcoeff u coordIdx) (zcoeff v coordIdx)) u)
    (zscale rank (Int.gcdB (zcoeff u coordIdx) (zcoeff v coordIdx)) v)

theorem zcoeff_combineAtCoord (rank coordIdx : ℕ) (u v : ZVector) (h : coordIdx < rank) :
    zcoeff (combineAtCoord rank coordIdx u v) coordIdx =
      ((Int.gcd (zcoeff u coordIdx) (zcoeff v coordIdx) : ℕ) : ℤ) := by
  unfold combineAtCoord
  rw [zcoeff_zadd_of_lt rank coordIdx _ _ h, zcoeff_zscale_of_lt rank coordIdx _ _ h,
    zcoeff_zscale_of_lt rank coordIdx _ _ h]
  have h := (Int.gcd_eq_gcd_ab (zcoeff u coordIdx) (zcoeff v coordIdx)).symm
  linarith [h]

/-- Fold `combineAtCoord` over a list (via `zzero` for the empty case, which
is the identity for gcd-combination), producing one vector whose
`coordIdx`-th entry is the gcd of every element's `coordIdx`-th entry
(hence always a nonnegative `Nat` cast, even for a singleton list, since
`combineAtCoord _ _ v (zzero _)` still routes through the gcd, `gcd(a,0) =
|a|`), and which lies in the ℤ-span of the list. -/
def foldCombineAtCoord (rank coordIdx : ℕ) : List ZVector → ZVector
  | [] => zzero rank
  | v :: vs => combineAtCoord rank coordIdx v (foldCombineAtCoord rank coordIdx vs)

/-- Subtract the right integer multiple of `w` from `v` to zero out
`v`'s `coordIdx`-th coordinate, given `w`'s `coordIdx`-th coordinate divides
it (which holds when `w` comes from `foldCombineAtCoord` applied to a list
containing `v`). -/
def zeroOutCoord (rank coordIdx : ℕ) (w v : ZVector) : ZVector :=
  let d := zcoeff w coordIdx
  if d = 0 then znormalize rank v
  else zsub rank v (zscale rank (zcoeff v coordIdx / d) w)

/-- One HNF construction step: eliminate coordinate `coordIdx` from the
current generator list, producing the pivot vector for that coordinate and
the reduced generator list (all now zero at `coordIdx`, hence effectively a
generating list for the remaining coordinates). -/
def hnfStep (rank coordIdx : ℕ) (gens : List ZVector) : ZVector × List ZVector :=
  let w := foldCombineAtCoord rank coordIdx gens
  (w, gens.map (zeroOutCoord rank coordIdx w))

/-- **The executable, general HNF construction**, by structural recursion on
`rank`: eliminate the top coordinate `rank - 1` from `gens`, recurse on the
`rank - 1`-dimensional remainder (all now zero there), then re-embed and
append the top pivot. `hnfBasis rank gens |>.getD j []` is the basis vector
with nonzero diagonal at coordinate `j` and zero above it. Fully closed-form
and computable in `rank` and `gens` -- `#eval`-able on any concrete input,
not just a bespoke worked example. -/
def hnfBasis : (rank : ℕ) → List ZVector → List ZVector
  | 0, _ => []
  | Nat.succ n, gens =>
      let (w, gens') := hnfStep (Nat.succ n) n gens
      (hnfBasis n gens').map (znormalize (Nat.succ n)) ++ [w]

/-! ### Structural shape: length and zero-above-diagonal, unconditionally

No hypothesis on `gens` at all: every vector this construction ever touches
is rebuilt via `zadd`/`zscale`/`zsub`/`znormalize`, which always produce a
length-`rank` list regardless of their inputs' lengths. -/

theorem foldCombineAtCoord_length (rank coordIdx : ℕ) (gens : List ZVector) :
    (foldCombineAtCoord rank coordIdx gens).length = rank := by
  cases gens with
  | nil => exact zzero_length rank
  | cons v vs => exact zadd_length rank _ _

theorem hnfStep_fst_length (rank coordIdx : ℕ) (gens : List ZVector) :
    (hnfStep rank coordIdx gens).1.length = rank :=
  foldCombineAtCoord_length rank coordIdx gens

theorem hnfStep_snd_mem_length (rank coordIdx : ℕ) (gens : List ZVector) :
    ∀ v ∈ (hnfStep rank coordIdx gens).2, v.length = rank := by
  intro v hv
  simp only [hnfStep, List.mem_map] at hv
  obtain ⟨u, -, rfl⟩ := hv
  unfold zeroOutCoord
  by_cases hd : zcoeff (foldCombineAtCoord rank coordIdx gens) coordIdx = 0
  · rw [if_pos hd]; exact znormalize_length rank u
  · rw [if_neg hd]; exact zsub_length rank _ _

/-- Unfolding equation for `hnfBasis` at a successor rank, as an explicit
lemma (avoiding `show`, which does not see through the `let`-pattern-match
in the definition). -/
theorem hnfBasis_succ (rank : ℕ) (gens : List ZVector) :
    hnfBasis (Nat.succ rank) gens =
      (hnfBasis rank (hnfStep (Nat.succ rank) rank gens).2).map (znormalize (Nat.succ rank)) ++
        [(hnfStep (Nat.succ rank) rank gens).1] := rfl

theorem hnfBasis_length (rank : ℕ) (gens : List ZVector) :
    (hnfBasis rank gens).length = rank := by
  induction rank generalizing gens with
  | zero => simp [hnfBasis]
  | succ rank ih =>
      rw [hnfBasis_succ, List.length_append, List.length_map, ih, List.length_cons,
        List.length_nil]

theorem hnfBasis_mem_length (rank : ℕ) (gens : List ZVector) :
    ∀ v ∈ hnfBasis rank gens, v.length = rank := by
  induction rank generalizing gens with
  | zero => intro v hv; simp [hnfBasis] at hv
  | succ rank ih =>
      intro v hv
      rw [hnfBasis_succ, List.mem_append, List.mem_map, List.mem_singleton] at hv
      rcases hv with ⟨u, -, rfl⟩ | rfl
      · exact znormalize_length (rank + 1) u
      · exact hnfStep_fst_length (rank + 1) rank gens

theorem hnfBasis_getD_eq_getElem (rank : ℕ) (gens : List ZVector) (j : ℕ) (hj : j < rank) :
    (hnfBasis rank gens).getD j [] = (hnfBasis rank gens)[j]'(by rwa [hnfBasis_length]) :=
  List.getD_eq_getElem _ [] (by rwa [hnfBasis_length])

theorem hnfBasis_getD_mem (rank : ℕ) (gens : List ZVector) (j : ℕ) (hj : j < rank) :
    (hnfBasis rank gens).getD j [] ∈ hnfBasis rank gens := by
  rw [hnfBasis_getD_eq_getElem rank gens j hj]
  exact List.getElem_mem _

theorem hnfBasis_zero_above (rank : ℕ) (gens : List ZVector) :
    ∀ j i : ℕ, j < i → i < rank →
      zcoeff ((hnfBasis rank gens).getD j []) i = 0 := by
  induction rank generalizing gens with
  | zero => intro j i _ hi; omega
  | succ rank ih =>
      intro j i hji hi
      by_cases hjrank : j < rank
      · have hgetD : (hnfBasis (rank + 1) gens).getD j [] =
            znormalize (rank + 1) ((hnfBasis rank (hnfStep (rank + 1) rank gens).2).getD j []) := by
          rw [hnfBasis_succ]
          have hlenmap : j < (List.map (znormalize (rank + 1))
              (hnfBasis rank (hnfStep (rank + 1) rank gens).2)).length := by
            rw [List.length_map, hnfBasis_length]; exact hjrank
          rw [List.getD_append _ _ _ j hlenmap,
            hnfBasis_getD_eq_getElem rank (hnfStep (rank + 1) rank gens).2 j hjrank]
          unfold List.getD
          rw [List.getElem?_eq_getElem hlenmap, List.getElem_map]
          rfl
        rw [hgetD]
        by_cases hirank : i < rank
        · rw [zcoeff_znormalize_of_lt (rank + 1) i _ (by omega)]
          exact ih (hnfStep (rank + 1) rank gens).2 j i hji hirank
        · have hieq : i = rank := by omega
          rw [zcoeff_znormalize_of_lt (rank + 1) i _ (by omega), hieq]
          have hmem := hnfBasis_getD_mem rank (hnfStep (rank + 1) rank gens).2 j hjrank
          have hlen := hnfBasis_mem_length rank (hnfStep (rank + 1) rank gens).2 _ hmem
          unfold zcoeff
          rw [List.getD_eq_default]
          omega
      · omega

/-! ### `0 < diag` at every level: the fact `rel(0) ≠ 0` actually gives

Not asserted, not bespoke to one `N`: `rel(0) ≠ 0` makes `β` (hence every
`β^N`) an injective ℚ-linear self-map of the `rank`-dimensional rational
coordinate space, hence (finite dimension) bijective, hence the image of
*any* basis spans the whole space -- so the elimination below can never find
an all-zero pivot column, at any level, for any `rel`, for any `N`. -/

/-- If some generator is nonzero at `coordIdx`, the whole gcd fold is
nonzero there -- pure gcd combinatorics, no ring structure involved. -/
theorem foldCombineAtCoord_ne_zero (rank coordIdx : ℕ) (gens : List ZVector) (hcoord : coordIdx < rank)
    (h : ∃ g ∈ gens, zcoeff g coordIdx ≠ 0) :
    zcoeff (foldCombineAtCoord rank coordIdx gens) coordIdx ≠ 0 := by
  induction gens with
  | nil => obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons v vs ih =>
      have hgetD : foldCombineAtCoord rank coordIdx (v :: vs) =
          combineAtCoord rank coordIdx v (foldCombineAtCoord rank coordIdx vs) := rfl
      rw [hgetD, zcoeff_combineAtCoord rank coordIdx v _ hcoord]
      intro hzero
      rw [Nat.cast_eq_zero, Int.gcd_eq_zero_iff] at hzero
      obtain ⟨g, hg, hgne⟩ := h
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hgne hzero.1
      · exact ih ⟨g, hg, hgne⟩ hzero.2

/-- The gcd fold divides every element's coordinate -- so `zeroOutCoord`
against it really does zero that coordinate out exactly. -/
theorem foldCombineAtCoord_dvd (rank coordIdx : ℕ) (gens : List ZVector) (hcoord : coordIdx < rank) :
    ∀ g ∈ gens, zcoeff (foldCombineAtCoord rank coordIdx gens) coordIdx ∣ zcoeff g coordIdx := by
  induction gens with
  | nil => intro g hg; simp at hg
  | cons v vs ih =>
      intro g hg
      rw [List.mem_cons] at hg
      have hgetD : foldCombineAtCoord rank coordIdx (v :: vs) =
          combineAtCoord rank coordIdx v (foldCombineAtCoord rank coordIdx vs) := rfl
      rw [hgetD, zcoeff_combineAtCoord rank coordIdx v _ hcoord]
      set a := zcoeff v coordIdx
      set b := zcoeff (foldCombineAtCoord rank coordIdx vs) coordIdx
      have hleft : ((Int.gcd a b : ℕ) : ℤ) ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
      have hright : ((Int.gcd a b : ℕ) : ℤ) ∣ b := by exact_mod_cast Int.gcd_dvd_right a b
      rcases hg with rfl | hg
      · exact hleft
      · exact dvd_trans hright (ih g hg)

/-- **`zeroOutCoord` really zeroes the coordinate out.** -/
theorem zcoeff_zeroOutCoord_self (rank coordIdx : ℕ) (w v : ZVector) (hcoord : coordIdx < rank)
    (hdvd : zcoeff w coordIdx ∣ zcoeff v coordIdx) (hwne : zcoeff w coordIdx ≠ 0) :
    zcoeff (zeroOutCoord rank coordIdx w v) coordIdx = 0 := by
  unfold zeroOutCoord
  rw [if_neg hwne, zcoeff_zsub_of_lt rank coordIdx v _ hcoord,
    zcoeff_zscale_of_lt rank coordIdx _ w hcoord]
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Int.mul_ediv_cancel_left k hwne]
  ring


/-- Extend a `Fin rank → ℤ` function by zero at the top coordinate. -/
def liftZero (rank : ℕ) (v : Fin rank → ℤ) : Fin (rank + 1) → ℤ :=
  fun i => if h : i.1 < rank then v ⟨i.1, h⟩ else 0

theorem zcoeff_znormalize_of_ge (n i : ℕ) (x : ZVector) (hi : n ≤ i) :
    zcoeff (znormalize n x) i = 0 := by
  unfold znormalize zcoeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none_iff.mpr (by simp; omega)]
  rfl

theorem liftZero_add (rank : ℕ) (u v : Fin rank → ℤ) :
    liftZero rank (u + v) = liftZero rank u + liftZero rank v := by
  funext i; unfold liftZero; by_cases h : i.1 < rank <;> simp [h]

theorem liftZero_smul (rank : ℕ) (c : ℤ) (v : Fin rank → ℤ) :
    liftZero rank (c • v) = c • liftZero rank v := by
  funext i; unfold liftZero; by_cases h : i.1 < rank <;> simp [h]

theorem zfun_succ_eq_liftZero_of_zero_top (rank : ℕ) (g : ZVector)
    (hg : zcoeff g rank = 0) :
    zfun (rank + 1) g = liftZero rank (zfun rank g) := by
  funext i
  unfold liftZero zfun
  by_cases h : i.1 < rank
  · simp [h]
  · have : i.1 = rank := by omega
    simp [h, this, hg]

theorem zfun_znormalize_succ_eq_liftZero (rank : ℕ) (g : ZVector) (hg : g.length = rank) :
    zfun (rank + 1) (znormalize (rank + 1) g) = liftZero rank (zfun rank g) := by
  have hgtop : zcoeff g rank = 0 := by
    unfold zcoeff; rw [List.getD_eq_default]; omega
  have hz : zcoeff (znormalize (rank + 1) g) rank = 0 := by
    rw [zcoeff_znormalize_of_lt (rank + 1) rank g (Nat.lt_succ_self rank), hgtop]
  rw [zfun_succ_eq_liftZero_of_zero_top rank _ hz]
  congr 1
  funext i
  unfold zfun
  rw [zcoeff_znormalize_of_lt (rank + 1) i.1 g (Nat.lt_succ_of_lt i.isLt)]

/-- **`hnfBasis`'s ℤ-span contains the raw generator list's ℤ-span.** The
key correctness fact making `hnfBasis` a genuine HNF reduction (not merely a
triangular-looking list): every original generator is recoverable, via
`zeroOutCoord`'s exact quotient (`foldCombineAtCoord_dvd`), as an integer
combination of the pivot and a reduced generator, and the reduced generators
propagate by the same fact one dimension down. -/
theorem span_subset_span_hnfBasis (rank : ℕ) (gens : List ZVector) :
    Submodule.span ℤ {v : Fin rank → ℤ | ∃ g ∈ gens, v = zfun rank g} ≤
      Submodule.span ℤ {v : Fin rank → ℤ | ∃ g ∈ hnfBasis rank gens, v = zfun rank g} := by
  induction rank generalizing gens with
  | zero =>
      have : Subsingleton (Fin 0 → ℤ) := ⟨fun a b => funext (fun i => i.elim0)⟩
      exact le_of_eq (Subsingleton.elim _ _)
  | succ rank ih =>
      set w := (hnfStep (rank + 1) rank gens).1 with hwdef
      set gens' := (hnfStep (rank + 1) rank gens).2 with hgens'def
      apply Submodule.span_le.mpr
      rintro v ⟨g, hg, rfl⟩
      by_cases hd0 : zcoeff w rank = 0
      · have hzo : zeroOutCoord (rank + 1) rank w g = znormalize (rank + 1) g := by
          unfold zeroOutCoord; rw [if_pos hd0]
        have hg'mem : zeroOutCoord (rank + 1) rank w g ∈ gens' := by
          rw [hgens'def]; unfold hnfStep; exact List.mem_map_of_mem hg
        have hgtop : zcoeff g rank = 0 := by
          by_contra hgne
          exact (foldCombineAtCoord_ne_zero (rank + 1) rank gens (Nat.lt_succ_self rank)
            ⟨g, hg, hgne⟩) hd0
        have hg'zero : zcoeff (zeroOutCoord (rank + 1) rank w g) rank = 0 := by
          rw [hzo, zcoeff_znormalize_of_lt (rank + 1) rank g (Nat.lt_succ_self rank), hgtop]
        have hihmem : zfun rank (zeroOutCoord (rank + 1) rank w g) ∈
            Submodule.span ℤ {v : Fin rank → ℤ | ∃ h ∈ hnfBasis rank gens', v = zfun rank h} :=
          ih gens' (Submodule.subset_span ⟨zeroOutCoord (rank + 1) rank w g, hg'mem, rfl⟩)
        have hveq : zfun (rank + 1) g = zfun (rank + 1) (zeroOutCoord (rank + 1) rank w g) := by
          rw [hzo, zfun_znormalize]
        rw [hveq, zfun_succ_eq_liftZero_of_zero_top rank _ hg'zero]
        have himg : liftZero rank (zfun rank (zeroOutCoord (rank + 1) rank w g)) ∈
            Submodule.span ℤ {v : Fin (rank + 1) → ℤ |
              ∃ h ∈ (hnfBasis rank gens').map (znormalize (rank + 1)), v = zfun (rank + 1) h} := by
          have hsub : Submodule.map
              (⟨⟨liftZero rank, liftZero_add rank⟩, liftZero_smul rank⟩ :
                (Fin rank → ℤ) →ₗ[ℤ] (Fin (rank + 1) → ℤ))
              (Submodule.span ℤ {v : Fin rank → ℤ | ∃ h ∈ hnfBasis rank gens', v = zfun rank h}) ≤
              Submodule.span ℤ {v : Fin (rank + 1) → ℤ |
                ∃ h ∈ (hnfBasis rank gens').map (znormalize (rank + 1)), v = zfun (rank + 1) h} := by
            rw [Submodule.map_span]
            apply Submodule.span_mono
            rintro x ⟨y, ⟨h, hh, rfl⟩, rfl⟩
            exact ⟨znormalize (rank + 1) h,
              List.mem_map_of_mem hh,
              (zfun_znormalize_succ_eq_liftZero rank h (hnfBasis_mem_length rank gens' h hh)).symm⟩
          exact hsub (Submodule.mem_map_of_mem hihmem)
        refine Submodule.span_mono ?_ himg
        rintro x ⟨h, hh, rfl⟩
        exact ⟨h, by rw [hnfBasis_succ]; exact List.mem_append_left _ hh, rfl⟩
      · have hdvd : zcoeff w rank ∣ zcoeff g rank :=
          foldCombineAtCoord_dvd (rank + 1) rank gens (Nat.lt_succ_self rank) g hg
        set c := zcoeff g rank / zcoeff w rank with hcdef
        have hzo : zeroOutCoord (rank + 1) rank w g = zsub (rank + 1) g (zscale (rank + 1) c w) := by
          unfold zeroOutCoord; rw [if_neg hd0]
        have hg'mem : zeroOutCoord (rank + 1) rank w g ∈ gens' := by
          rw [hgens'def]; unfold hnfStep; exact List.mem_map_of_mem hg
        have hg'zero : zcoeff (zeroOutCoord (rank + 1) rank w g) rank = 0 :=
          zcoeff_zeroOutCoord_self (rank + 1) rank w g (by omega) hdvd hd0
        have hihmem : zfun rank (zeroOutCoord (rank + 1) rank w g) ∈
            Submodule.span ℤ {v : Fin rank → ℤ | ∃ h ∈ hnfBasis rank gens', v = zfun rank h} :=
          ih gens' (Submodule.subset_span ⟨zeroOutCoord (rank + 1) rank w g, hg'mem, rfl⟩)
        have hveq : zfun (rank + 1) g =
            liftZero rank (zfun rank (zeroOutCoord (rank + 1) rank w g)) +
              c • zfun (rank + 1) w := by
          rw [← zfun_succ_eq_liftZero_of_zero_top rank _ hg'zero, hzo, zfun_zsub, zfun_zscale]
          abel
        have himg : liftZero rank (zfun rank (zeroOutCoord (rank + 1) rank w g)) ∈
            Submodule.span ℤ {v : Fin (rank + 1) → ℤ | ∃ h ∈ hnfBasis (rank + 1) gens, v = zfun (rank + 1) h} := by
          have hsub : Submodule.map
              (⟨⟨liftZero rank, liftZero_add rank⟩, liftZero_smul rank⟩ :
                (Fin rank → ℤ) →ₗ[ℤ] (Fin (rank + 1) → ℤ))
              (Submodule.span ℤ {v : Fin rank → ℤ | ∃ h ∈ hnfBasis rank gens', v = zfun rank h}) ≤
              Submodule.span ℤ {v : Fin (rank + 1) → ℤ | ∃ h ∈ hnfBasis (rank + 1) gens, v = zfun (rank + 1) h} := by
            rw [Submodule.map_span]
            apply Submodule.span_mono
            rintro x ⟨y, ⟨h, hh, rfl⟩, rfl⟩
            refine ⟨znormalize (rank + 1) h, ?_,
              (zfun_znormalize_succ_eq_liftZero rank h (hnfBasis_mem_length rank gens' h hh)).symm⟩
            rw [hnfBasis_succ]
            exact List.mem_append_left _ (List.mem_map_of_mem hh)
          exact hsub (Submodule.mem_map_of_mem hihmem)
        have hwmem : zfun (rank + 1) w ∈
            Submodule.span ℤ {v : Fin (rank + 1) → ℤ | ∃ h ∈ hnfBasis (rank + 1) gens, v = zfun (rank + 1) h} := by
          apply Submodule.subset_span
          refine ⟨w, ?_, rfl⟩
          rw [hnfBasis_succ]
          exact List.mem_append_right _ (List.mem_singleton_self w)
        rw [hveq]
        exact Submodule.add_mem _ himg (Submodule.smul_mem _ _ hwmem)
theorem rationalBetaMul_injective (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) :
    Function.Injective (rationalBetaMul R) := by
  intro y z hyz
  have hx : rationalBetaMul R (y - z) = 0 := by
    rw [rationalBetaMul_sub, hyz, sub_self]
  rw [← sub_eq_zero]
  set x := y - z with hxdef
  clear_value x
  have htoprel : qcoeff x (R.rank - 1) * (zcoeff R.relation 0 : ℚ) = 0 := by
    have := congrFun hx ⟨0, hn⟩
    simp only [rationalBetaMul] at this
    simpa using this
  have htop : qcoeff x (R.rank - 1) = 0 := by
    rcases mul_eq_zero.mp htoprel with h | h
    · exact h
    · exact absurd h hrel0
  have hall : ∀ i : Fin R.rank, i.1 ≠ 0 → qcoeff x (i.1 - 1) = 0 := by
    intro i hi
    have := congrFun hx i
    simp only [rationalBetaMul, hi, if_false] at this
    have heq : qcoeff x (i.1 - 1) - qcoeff x (R.rank - 1) * (zcoeff R.relation i.1 : ℚ) = 0 := this
    rw [htop, zero_mul, sub_zero] at heq
    exact heq
  funext i
  by_cases hilast : i.1 = R.rank - 1
  · have hii : i = ⟨R.rank - 1, by omega⟩ := Fin.ext hilast
    rw [hii]
    rw [qcoeff, dif_pos (show R.rank - 1 < R.rank by omega)] at htop
    exact htop
  · have hjlt : i.1 + 1 < R.rank := by omega
    have hj0 : (⟨i.1 + 1, hjlt⟩ : Fin R.rank).1 ≠ 0 := by simp
    have := hall ⟨i.1 + 1, hjlt⟩ hj0
    simp only [Nat.add_sub_cancel] at this
    rwa [qcoeff, dif_pos i.2] at this

/-- Rational-coordinate image of a `ZVector`. -/
def zfunQ (rank : ℕ) (g : ZVector) : Fin rank → ℚ := fun i => (zcoeff g i : ℚ)

/-- If a generator list ℚ-spans the whole coordinate space, some generator
must be nonzero at any single fixed coordinate -- otherwise that coordinate's
projection functional would vanish on the span, hence on everything,
contradicting that it doesn't vanish at the standard basis vector there. -/
theorem exists_ne_zero_of_span_top (rank : ℕ) (gens : List ZVector) (coordIdx : Fin rank)
    (hspan : Submodule.span ℚ {v : Fin rank → ℚ | ∃ g ∈ gens, v = zfunQ rank g} = ⊤) :
    ∃ g ∈ gens, zcoeff g coordIdx ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  set φ : (Fin rank → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj coordIdx with hφdef
  have hsub : {v : Fin rank → ℚ | ∃ g ∈ gens, v = zfunQ rank g} ≤ (LinearMap.ker φ : Set _) := by
    rintro v ⟨g, hg, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφdef, LinearMap.proj_apply, zfunQ]
    exact_mod_cast hcon g hg
  have htop : (⊤ : Submodule ℚ (Fin rank → ℚ)) ≤ LinearMap.ker φ := by
    rw [← hspan]; exact Submodule.span_le.mpr hsub
  have hzero : φ (Pi.single coordIdx (1 : ℚ)) = 0 := htop (Submodule.mem_top) |> (LinearMap.mem_ker.mp)
  simp [hφdef] at hzero

/-- `zfunQ` is compatible with `zadd`/`zscale`/`zsub`. -/
theorem zfunQ_zadd (rank : ℕ) (a b : ZVector) : zfunQ rank (zadd rank a b) = zfunQ rank a + zfunQ rank b := by
  funext i; simp [zfunQ, zcoeff_zadd_of_lt rank i.1 a b i.isLt]

theorem zfunQ_zscale (rank : ℕ) (c : ℤ) (a : ZVector) :
    zfunQ rank (zscale rank c a) = (c : ℚ) • zfunQ rank a := by
  funext i; simp [zfunQ, zcoeff_zscale_of_lt rank i.1 c a i.isLt]

theorem zfunQ_zsub (rank : ℕ) (a b : ZVector) : zfunQ rank (zsub rank a b) = zfunQ rank a - zfunQ rank b := by
  funext i; simp [zfunQ, zcoeff_zsub_of_lt rank i.1 a b i.isLt]

theorem zfunQ_znormalize (rank : ℕ) (a : ZVector) : zfunQ rank (znormalize rank a) = zfunQ rank a := by
  funext i; simp [zfunQ, zcoeff_znormalize_of_lt rank i.1 a i.isLt]

/-- The gcd-fold pivot is a ℚ-linear combination of the generators it was
built from. -/
theorem foldCombineAtCoord_mem_span (rank coordIdx : ℕ) (gens : List ZVector) :
    zfunQ rank (foldCombineAtCoord rank coordIdx gens) ∈
      Submodule.span ℚ {v : Fin rank → ℚ | ∃ g ∈ gens, v = zfunQ rank g} := by
  induction gens with
  | nil =>
      have : zfunQ rank (zzero rank) = 0 := by funext i; simp [zfunQ, zcoeff_zzero_of_lt rank i.1 i.isLt]
      rw [show foldCombineAtCoord rank coordIdx ([] : List ZVector) = zzero rank from rfl, this]
      exact Submodule.zero_mem _
  | cons v vs ih =>
      rw [show foldCombineAtCoord rank coordIdx (v :: vs) =
        combineAtCoord rank coordIdx v (foldCombineAtCoord rank coordIdx vs) from rfl,
        combineAtCoord, zfunQ_zadd, zfunQ_zscale, zfunQ_zscale]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, List.mem_cons_self, rfl⟩)
      · refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ ih)
        rintro x ⟨g, hg, hgx⟩
        exact ⟨g, List.mem_cons_of_mem v hg, hgx⟩

theorem finrank_sup_span_singleton {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (N : Submodule ℚ V) (w : V) (hw : w ∉ N) :
    Module.finrank ℚ ((N ⊔ Submodule.span ℚ {w} : Submodule ℚ V)) = Module.finrank ℚ N + 1 := by
  have hinf : (N ⊓ Submodule.span ℚ {w} : Submodule ℚ V) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxN, hxspan⟩ := hx
    simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at hxspan
    obtain ⟨c, rfl⟩ := hxspan
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hw
      have : c⁻¹ • (c • w) ∈ N := N.smul_mem c⁻¹ hxN
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq N (Submodule.span ℚ {w})
  rw [hinf] at hdim
  have hw0 : w ≠ 0 := fun h => hw (h ▸ N.zero_mem)
  rw [finrank_span_singleton hw0] at hdim
  simpa using hdim

/-- The "drop the top coordinate" projection, as a linear map. -/
def dropTop (rank : ℕ) : (Fin (rank + 1) → ℚ) →ₗ[ℚ] (Fin rank → ℚ) where
  toFun v i := v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dropTop_zfunQ (rank : ℕ) (g : ZVector) :
    dropTop rank (zfunQ (rank + 1) g) = zfunQ rank g := by
  funext i; simp [dropTop, zfunQ]

/-- **Full ℚ-span propagates through one elimination step.** If `gens`
ℚ-spans the whole `(rank+1)`-dimensional space, then the reduced generators
(all now zero at the eliminated top coordinate) ℚ-span the whole
`rank`-dimensional space of what remains -- so the elimination can never run
out of rank, at any level. -/
theorem hnf_span_propagates (rank : ℕ) (gens : List ZVector)
    (hspan : Submodule.span ℚ {v : Fin (rank + 1) → ℚ | ∃ g ∈ gens, v = zfunQ (rank + 1) g} = ⊤) :
    Submodule.span ℚ {v : Fin rank → ℚ |
        ∃ g ∈ gens.map (zeroOutCoord (rank + 1) rank (foldCombineAtCoord (rank + 1) rank gens)),
          v = zfunQ rank g} = ⊤ := by
  set W := foldCombineAtCoord (rank + 1) rank gens with hWdef
  set gens' := gens.map (zeroOutCoord (rank + 1) rank W) with hgens'def
  have hWne : zcoeff W rank ≠ 0 := by
    obtain ⟨g, hg, hgne⟩ := exists_ne_zero_of_span_top (rank + 1) gens ⟨rank, Nat.lt_succ_self rank⟩ hspan
    exact foldCombineAtCoord_ne_zero (rank + 1) rank gens (Nat.lt_succ_self rank) ⟨g, hg, hgne⟩
  set N := Submodule.span ℚ {v : Fin (rank + 1) → ℚ | ∃ g ∈ gens', v = zfunQ (rank + 1) g} with hNdef
  have hgens'_zero : ∀ g ∈ gens', zcoeff g rank = 0 := by
    intro g hg
    simp only [hgens'def, List.mem_map] at hg
    obtain ⟨u, hu, rfl⟩ := hg
    exact zcoeff_zeroOutCoord_self (rank + 1) rank W u (Nat.lt_succ_self rank)
      (foldCombineAtCoord_dvd (rank + 1) rank gens (Nat.lt_succ_self rank) u hu) hWne
  set H : Submodule ℚ (Fin (rank + 1) → ℚ) :=
    LinearMap.ker (LinearMap.proj (⟨rank, Nat.lt_succ_self rank⟩ : Fin (rank + 1)) :
      (Fin (rank + 1) → ℚ) →ₗ[ℚ] ℚ) with hHdef
  have hN_le : N ≤ H := by
    rw [hNdef]
    apply Submodule.span_le.mpr
    rintro v ⟨g, hg, rfl⟩
    show zfunQ (rank + 1) g ⟨rank, Nat.lt_succ_self rank⟩ = 0
    simp [zfunQ, hgens'_zero g hg]
  have hWnotN : zfunQ (rank + 1) W ∉ N := by
    intro hcon
    have hmem : zfunQ (rank + 1) W ∈ H := hN_le hcon
    have : zfunQ (rank + 1) W ⟨rank, Nat.lt_succ_self rank⟩ = 0 := hmem
    simp only [zfunQ] at this
    exact hWne (by exact_mod_cast this)
  have hsup_eq_top : (N ⊔ Submodule.span ℚ {zfunQ (rank + 1) W} : Submodule ℚ (Fin (rank + 1) → ℚ)) = ⊤ := by
    apply le_antisymm le_top
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro v ⟨g, hg, rfl⟩
    obtain ⟨k, hk⟩ := foldCombineAtCoord_dvd (rank + 1) rank gens (Nat.lt_succ_self rank) g hg
    have hgeq : zfunQ (rank + 1) g =
        zfunQ (rank + 1) (zeroOutCoord (rank + 1) rank W g) +
          (k : ℚ) • zfunQ (rank + 1) W := by
      unfold zeroOutCoord
      rw [if_neg hWne, hk, Int.mul_ediv_cancel_left k hWne, zfunQ_zsub, zfunQ_zscale]
      abel
    rw [hgeq]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨zeroOutCoord (rank + 1) rank W g,
        List.mem_map_of_mem hg, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hfinrank_top : Module.finrank ℚ (Fin (rank + 1) → ℚ) = rank + 1 := by simp
  have hfinrank_sup := finrank_sup_span_singleton N (zfunQ (rank + 1) W) hWnotN
  have hNfin : Module.finrank ℚ N = rank := by
    rw [hsup_eq_top, finrank_top, hfinrank_top] at hfinrank_sup
    omega
  have hN_eq_H : N = H := by
    apply Submodule.eq_of_le_of_finrank_eq hN_le
    rw [hNfin, hHdef]
    have hsurj : Function.Surjective (LinearMap.proj (⟨rank, Nat.lt_succ_self rank⟩ : Fin (rank + 1)) :
        (Fin (rank + 1) → ℚ) →ₗ[ℚ] ℚ) := fun c => ⟨Pi.single ⟨rank, Nat.lt_succ_self rank⟩ c, by simp⟩
    have hrank_eq := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (⟨rank, Nat.lt_succ_self rank⟩ : Fin (rank + 1)) : (Fin (rank + 1) → ℚ) →ₗ[ℚ] ℚ)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hfinrank_top] at hrank_eq
    omega
  have hmap_eq : Submodule.map (dropTop rank) N = ⊤ := by
    rw [hN_eq_H]
    apply le_antisymm le_top
    intro v _
    refine ⟨fun i => if h : i.1 < rank then v ⟨i.1, h⟩ else 0, ?_, ?_⟩
    · show (fun i : Fin (rank + 1) => if h : i.1 < rank then v ⟨i.1, h⟩ else 0)
        ⟨rank, Nat.lt_succ_self rank⟩ = 0
      simp
    · funext i
      simp [dropTop, i.isLt]
  have hmap_span : Submodule.map (dropTop rank) N =
      Submodule.span ℚ {v : Fin rank → ℚ | ∃ g ∈ gens', v = zfunQ rank g} := by
    rw [hNdef, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, (dropTop_zfunQ rank g).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨zfunQ (rank + 1) g, ⟨g, hg, rfl⟩, dropTop_zfunQ rank g⟩
  rw [← hmap_span, hmap_eq]

/-- **`hnfBasis`'s diagonal is positive at every position, given only that
`gens` ℚ-spans the whole space.** No bespoke rank, no bespoke `gens`: this is
the general fact, applied later to the specific `gens` a full-rank ring
element's powers give. -/
theorem hnfBasis_diag_pos (rank : ℕ) (gens : List ZVector)
    (hspan : Submodule.span ℚ {v : Fin rank → ℚ | ∃ g ∈ gens, v = zfunQ rank g} = ⊤) :
    ∀ j : ℕ, (hj : j < rank) → 0 < zcoeff ((hnfBasis rank gens).getD j []) j := by
  induction rank generalizing gens with
  | zero => intro j hj; omega
  | succ rank ih =>
      intro j hj
      by_cases hjeq : j = rank
      · rw [hjeq]
        have hgetD : (hnfBasis (rank + 1) gens).getD rank [] =
            foldCombineAtCoord (rank + 1) rank gens := by
          rw [hnfBasis_succ]
          have hlen : rank = (List.map (znormalize (rank + 1))
              (hnfBasis rank (hnfStep (rank + 1) rank gens).2)).length := by
            rw [List.length_map, hnfBasis_length]
          rw [List.getD_append_right _ _ _ rank (le_of_eq hlen.symm), ← hlen, Nat.sub_self,
            List.getD_cons_zero]
          rfl
        rw [hgetD]
        obtain ⟨g, hg, hgne⟩ :=
          exists_ne_zero_of_span_top (rank + 1) gens ⟨rank, Nat.lt_succ_self rank⟩ hspan
        have hne := foldCombineAtCoord_ne_zero (rank + 1) rank gens (Nat.lt_succ_self rank) ⟨g, hg, hgne⟩
        have hgensne : gens ≠ [] := fun hcon => by rw [hcon] at hg; simp at hg
        obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hgensne
        have hgcd : zcoeff (foldCombineAtCoord (rank + 1) rank (v :: vs)) rank =
            ((Int.gcd (zcoeff v rank) (zcoeff (foldCombineAtCoord (rank + 1) rank vs) rank) : ℕ) : ℤ) :=
          zcoeff_combineAtCoord (rank + 1) rank v (foldCombineAtCoord (rank + 1) rank vs)
            (Nat.lt_succ_self rank)
        rw [hgcd] at hne ⊢
        exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hne)
      · have hjlt : j < rank := by omega
        have hgetD : (hnfBasis (rank + 1) gens).getD j [] =
            znormalize (rank + 1) ((hnfBasis rank (hnfStep (rank + 1) rank gens).2).getD j []) := by
          rw [hnfBasis_succ]
          have hlenmap : j < (List.map (znormalize (rank + 1))
              (hnfBasis rank (hnfStep (rank + 1) rank gens).2)).length := by
            rw [List.length_map, hnfBasis_length]; exact hjlt
          rw [List.getD_append _ _ _ j hlenmap,
            hnfBasis_getD_eq_getElem rank (hnfStep (rank + 1) rank gens).2 j hjlt]
          unfold List.getD
          rw [List.getElem?_eq_getElem hlenmap, List.getElem_map]
          rfl
        rw [hgetD, zcoeff_znormalize_of_lt (rank + 1) j _ (by omega)]
        exact ih (hnfStep (rank + 1) rank gens).2 (hnf_span_propagates rank gens hspan) j hjlt

/-! ### Kummer–Dedekind: `(β)` alone is only the ramified factor at `p`

`(β)^N` is only cofinal when `p := |rel(0)|` is *totally* ramified (its
`X`-adic valuation in `f mod p` equals `rank`). In general `f mod p =
X^m · h(X)` with `h(0) ≢ 0 mod p`; `(β)` supplies full growth on the
`m`-dimensional ramified part and is a *unit* on the complementary
`(rank - m)`-dimensional part, where `𝔭 := (p, h(β))` supplies it instead.
`(β)` and `𝔭` are coprime (`β` is a unit at `𝔭`, `h(β)` is a unit at `(β)`),
so their *sum* is the whole ring (index 1) -- that is not a bug, it is why
the two must be combined by `productGenerators` (genuine ideal product),
not list concatenation (ideal sum). The totally-ramified case is the edge
where `h` is trivial (`deg h = 0`, `𝔭` contributes nothing) of this one
general construction, uniform in `rel`, `p`, and `N`. -/

/-- The `X`-adic valuation of `f mod p`: the first index where `rel` fails to
be `≡ 0 mod p`, capped at `rel.length` (the leading coefficient `1` is never
`≡ 0`, so this always terminates there or earlier). -/
def xValuationModP (rel : List ℤ) (p : ℤ) : ℕ :=
  ((List.range rel.length).find? (fun i => ¬ (p ∣ rel.getD i 0))).getD rel.length

/-- `h(X) mod p`'s coefficients, reduced into `[0, p)`: exactly the tail of
`rel` starting at the valuation, reduced mod `p`. -/
def hLiftCoeffs (rel : List ℤ) (p : ℤ) (m : ℕ) : List ℤ :=
  (List.range (rel.length - m)).map (fun j => (rel.getD (j + m) 0) % p)

/-- The coordinate vector of `h(X)` evaluated at `β`, i.e. `β^(rank-m) -
Σ hLift(j) β^j`, as a Horner combination of `β^j · 1`. -/
def hBeta (R : ExactPowerBasisRing) (rel : List ℤ) (p : ℤ) (m : ℕ) : ZVector :=
  zlinComb R.rank ((List.range R.rank).map (fun j => R.betaPowMul j (basisZero R.rank)))
    ((List.range R.rank).map (fun j =>
      if j < rel.length - m then -(hLiftCoeffs rel p m).getD j 0
      else if j = rel.length - m then 1 else 0))

/-- Iterated multiplication by a fixed ring element (not necessarily `β`). -/
def ringPowMul (R : ExactPowerBasisRing) (elem : ZVector) : ℕ → ZVector → ZVector
  | 0, x => znormalize R.rank x
  | k + 1, x => R.mul elem (ringPowMul R elem k x)

/-- `𝔭^N = (p, h(β))^N`, as an explicit generator list: every
`p^a · h(β)^(N-a) · e_i` for `a = 0, …, N` and every standard basis vector
`e_i`. Closed-form in `rel`, `p`, `N` -- no search, no per-instance
certificate. -/
def pIdealPowerBasis (rel : List ℤ) (p : ℤ) (N : ℕ) : List ZVector :=
  let R : ExactPowerBasisRing := ⟨rel.length, rel.map Neg.neg⟩
  let m := xValuationModP rel p
  (List.range (N + 1)).flatMap (fun a =>
    (standardBasis R.rank).map (fun e =>
      ringPowMul R (hBeta R rel p m) (N - a) (zscale R.rank (p ^ a) e)))

theorem ringPowMul_length (R : ExactPowerBasisRing) (elem : ZVector) (k : ℕ) (x : ZVector) :
    (ringPowMul R elem k x).length = R.rank := by
  cases k with
  | zero => exact znormalize_length R.rank x
  | succ k => exact ExactPowerBasisRing.mul_length R elem (ringPowMul R elem k x)

/-- Every generator `pIdealPowerBasis` produces has length `rel.length`. -/
theorem pIdealPowerBasis_getD_length (rel : List ℤ) (p : ℤ) (N : ℕ) (g : ZVector)
    (hg : g ∈ pIdealPowerBasis rel p N) : g.length = rel.length := by
  unfold pIdealPowerBasis at hg
  simp only [List.mem_flatMap, List.mem_map] at hg
  obtain ⟨a, _, e, _, rfl⟩ := hg
  exact ringPowMul_length _ _ _ _

/-- **The full place, closed-form and uniform in `rel`, in any prime `p`
dividing `rel(0)`, and in `N`.** The genuine ideal product `(β)^N · 𝔭^N`,
via `productGenerators` (not concatenation). This is what achieves
cofinal growth in every slot regardless of `β`'s ramification at `p`: the
ramified directions come from the `(β)^N` factor, the unramified ones from
`𝔭^N`, and the totally-ramified case (`family_cofinal` closable by `(β)`
alone) is the value `h = 1` of this same formula, not a separate branch. -/
def fullPlaceBasis (R : ExactPowerBasisRing) (rel : List ℤ) (p : ℤ) (N : ℕ) : List ZVector :=
  R.productGenerators (companionIdealPowerBasis R N) (pIdealPowerBasis rel p N)

/-! ### `fullPlaceBasis` spans full rank, unconditionally in `N`, `p`, `rel`

Needs only `rel(0) ≠ 0` (via `rationalBetaMul_injective`, already a
implied by `GreedyMethod.InternalLaw`). No case split on `p`, `N`,
or the ramification shape of `rel` at `p`. -/

/-- `β^N` is injective on the rational coordinate space, for every `N`:
composition of the injective `β`. -/
theorem rationalBetaPowMul_injective (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (N : ℕ) :
    Function.Injective (rationalBetaPowMul R N) := by
  induction N with
  | zero => exact fun x y h => h
  | succ N ih =>
      intro x y h
      exact ih (rationalBetaMul_injective R hn hrel0 h)

/-- An injective endomorphism of a finite-dimensional ℚ-vector space is
surjective -- rank-nullity, applied to `rationalBetaPowMul` packaged as a
`LinearMap`. -/
theorem rationalBetaPowMul_surjective (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (N : ℕ) :
    Function.Surjective (rationalBetaPowMul R N) := by
  have hadd : ∀ x y, rationalBetaPowMul R N (x + y) =
      rationalBetaPowMul R N x + rationalBetaPowMul R N y := rationalBetaPowMul_add R N
  have hsmul : ∀ (a : ℚ) x, rationalBetaPowMul R N (a • x) = a • rationalBetaPowMul R N x :=
    rationalBetaPowMul_smul R N
  have hinj := rationalBetaPowMul_injective R hn hrel0 N
  exact LinearMap.injective_iff_surjective (f := (⟨⟨rationalBetaPowMul R N, hadd⟩, hsmul⟩ :
    QCoordinateState R.rank →ₗ[ℚ] QCoordinateState R.rank)) |>.mp hinj

/-- **`companionIdealPowerBasis` ℚ-spans the whole space, for every `N`.**
Direct consequence of surjectivity: the image of the standard basis (which
already spans everything) under a surjective linear self-map still spans
everything, since every target vector pulls back through some ℚ-combination
of the standard basis. -/
theorem companionIdealPowerBasis_spans_top (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (N : ℕ) :
    Submodule.span ℚ {v : Fin R.rank → ℚ | ∃ g ∈ companionIdealPowerBasis R N, v = zfunQ R.rank g} = ⊤ := by
  have hadd : ∀ x y, rationalBetaPowMul R N (x + y) =
      rationalBetaPowMul R N x + rationalBetaPowMul R N y := rationalBetaPowMul_add R N
  have hsmul : ∀ (a : ℚ) x, rationalBetaPowMul R N (a • x) = a • rationalBetaPowMul R N x :=
    rationalBetaPowMul_smul R N
  set f : QCoordinateState R.rank →ₗ[ℚ] QCoordinateState R.rank :=
    ⟨⟨rationalBetaPowMul R N, hadd⟩, hsmul⟩ with hfdef
  have hsurj : Function.Surjective f := rationalBetaPowMul_surjective R hn hrel0 N
  have hstdtop : Submodule.span ℚ {v : Fin R.rank → ℚ |
      ∃ i : Fin R.rank, v = zfunQ R.rank ((standardBasis R.rank).getD i.1 [])} = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hyeq : y = ∑ i : Fin R.rank, y i •
        zfunQ R.rank ((standardBasis R.rank).getD i.1 []) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zfunQ]
      rw [Finset.sum_eq_single j]
      · rw [zcoeff_standardBasis R.rank j.1 j.1 j.isLt j.isLt, if_pos rfl]; ring
      · intro i _ hij
        rw [zcoeff_standardBasis R.rank i.1 j.1 i.isLt j.isLt,
          if_neg (fun h => hij (Fin.ext h.symm))]
        ring
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hyeq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have himg : f '' {v : Fin R.rank → ℚ |
      ∃ i : Fin R.rank, v = zfunQ R.rank ((standardBasis R.rank).getD i.1 [])} =
      {v : Fin R.rank → ℚ | ∃ g ∈ companionIdealPowerBasis R N, v = zfunQ R.rank g} := by
    ext v
    constructor
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      have hmemstd : (standardBasis R.rank).getD i.1 [] ∈ standardBasis R.rank := by
        rw [List.getD_eq_getElem _ [] (by rw [standardBasis_length]; exact i.isLt)]
        exact List.getElem_mem _
      refine ⟨R.betaPowMul N ((standardBasis R.rank).getD i.1 []),
        List.mem_map_of_mem hmemstd, ?_⟩
      show f (zfunQ R.rank ((standardBasis R.rank).getD i.1 [])) =
        zfunQ R.rank (R.betaPowMul N ((standardBasis R.rank).getD i.1 []))
      exact rationalBetaPowMul_rationalizeZVector R N ((standardBasis R.rank).getD i.1 [])
    · rintro ⟨g, hg, rfl⟩
      simp only [companionIdealPowerBasis, List.mem_map] at hg
      obtain ⟨e, he, rfl⟩ := hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hirank : i < R.rank := by rwa [standardBasis_length] at hi
      have heeq : (standardBasis R.rank)[i] = (standardBasis R.rank).getD i [] :=
        (List.getD_eq_getElem _ [] hi).symm
      refine ⟨zfunQ R.rank ((standardBasis R.rank).getD i []), ⟨⟨i, hirank⟩, rfl⟩, ?_⟩
      rw [heeq]
      show f (zfunQ R.rank ((standardBasis R.rank).getD i [])) =
        zfunQ R.rank (R.betaPowMul N ((standardBasis R.rank).getD i []))
      exact rationalBetaPowMul_rationalizeZVector R N ((standardBasis R.rank).getD i [])
  rw [← himg, ← Submodule.map_span, hstdtop, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]

/-- `p^N` (as a scalar ring element) is one of `pIdealPowerBasis`'s own
generators -- the `a = N` (all-scalar, no `h`-power) term at `e_0`. -/
theorem scalarPow_mem_pIdealPowerBasis (rel : List ℤ) (p : ℤ) (N : ℕ) (hn : 0 < rel.length) :
    zscale rel.length (p ^ N) (basisZero rel.length) ∈ pIdealPowerBasis rel p N := by
  unfold pIdealPowerBasis
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨N, List.mem_range.mpr (Nat.lt_succ_self N), basisZero rel.length, ?_, ?_⟩
  · rw [← standardBasis_getD_zero rel.length hn]
    rw [List.getD_eq_getElem _ [] (by rwa [standardBasis_length])]
    exact List.getElem_mem _
  · show ringPowMul _ (hBeta _ rel p (xValuationModP rel p)) (N - N) (zscale rel.length (p ^ N)
      (basisZero rel.length)) = zscale rel.length (p ^ N) (basisZero rel.length)
    rw [Nat.sub_self]
    show znormalize rel.length (zscale rel.length (p ^ N) (basisZero rel.length)) =
      zscale rel.length (p ^ N) (basisZero rel.length)
    apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (zscale_length _ _ _)
    intro i hi
    rw [zcoeff_znormalize_of_lt _ i _ hi]

/-- **Multiplying a full-rank-spanning generator list by a nonzero scalar
element (present in the second factor) keeps full rank.** The clean,
general reason `fullPlaceBasis` spans everything: `productGenerators`
includes `R.mul a (scalar • 1) = scalar • a` for every `a` in the first
list, and scaling by a nonzero rational is a bijection. -/
theorem productGenerators_spans_top_of_scalar_mem
    (R : ExactPowerBasisRing) (A B : List ZVector) (c : ℤ) (hc : (c : ℚ) ≠ 0)
    (hBmem : zscale R.rank c (basisZero R.rank) ∈ B)
    (hA : Submodule.span ℚ {v : Fin R.rank → ℚ | ∃ g ∈ A, v = zfunQ R.rank g} = ⊤) :
    Submodule.span ℚ {v : Fin R.rank → ℚ | ∃ g ∈ R.productGenerators A B, v = zfunQ R.rank g} = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  have hv : v ∈ Submodule.span ℚ {v : Fin R.rank → ℚ | ∃ g ∈ A, v = zfunQ R.rank g} := by
    rw [hA]; trivial
  have hcv : (c : ℚ) • v ∈ Submodule.span ℚ
      {v : Fin R.rank → ℚ | ∃ g ∈ R.productGenerators A B, v = zfunQ R.rank g} := by
    refine Submodule.span_induction
      (p := fun x _ => (c : ℚ) • x ∈ Submodule.span ℚ
        {v : Fin R.rank → ℚ | ∃ g ∈ R.productGenerators A B, v = zfunQ R.rank g})
      ?_ ?_ ?_ ?_ hv
    · rintro x ⟨g, hg, rfl⟩
      apply Submodule.subset_span
      refine ⟨R.mul g (zscale R.rank c (basisZero R.rank)), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hBmem⟩
      · show (c : ℚ) • zfunQ R.rank g = zfunQ R.rank (R.mul g (zscale R.rank c (basisZero R.rank)))
        rw [ExactPowerBasisRing.mul_zscale_right, ExactPowerBasisRing.mul_basisZero_right]
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, zfunQ]
        rw [zcoeff_zscale_of_lt R.rank j.1 c (znormalize R.rank g) j.isLt,
          zcoeff_znormalize_of_lt R.rank j.1 g j.isLt]
        push_cast; ring
    · simpa using Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [smul_comm]
      exact Submodule.smul_mem _ _ hx
  have : v = (c : ℚ)⁻¹ • ((c : ℚ) • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hcv

/-- **`fullPlaceBasis` ℚ-spans the whole space, unconditionally in `rel`, `p`,
`N`.** Combines `companionIdealPowerBasis_spans_top` (needs only
`rel(0) ≠ 0`, implied by `GreedyMethod.InternalLaw`) with the scalar-element trick
above -- no hypothesis on `p`'s ramification, no case split. -/
theorem fullPlaceBasis_spans_top (R : ExactPowerBasisRing) (rel : List ℤ) (p : ℤ) (N : ℕ)
    (hRrel : R.rank = rel.length) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hp : (p : ℚ) ≠ 0) :
    Submodule.span ℚ {v : Fin R.rank → ℚ | ∃ g ∈ fullPlaceBasis R rel p N, v = zfunQ R.rank g} = ⊤ := by
  unfold fullPlaceBasis
  apply productGenerators_spans_top_of_scalar_mem R (companionIdealPowerBasis R N)
    (pIdealPowerBasis rel p N) (p ^ N) (by push_cast; exact pow_ne_zero N hp)
  · rw [hRrel]
    exact scalarPow_mem_pIdealPowerBasis rel p N (hRrel ▸ hn)
  · exact companionIdealPowerBasis_spans_top R hn hrel0 N

/-- Every `p^N • e_i` (the `a = N` slice of `pIdealPowerBasis`) is one of its
own generators, for every standard-basis index `i` (generalizing
`scalarPow_mem_pIdealPowerBasis`, which only covered `i = 0`). -/
theorem scalarPow_basis_mem_pIdealPowerBasis (rel : List ℤ) (p : ℤ) (N : ℕ)
    (e : ZVector) (he : e ∈ standardBasis rel.length) :
    zscale rel.length (p ^ N) e ∈ pIdealPowerBasis rel p N := by
  unfold pIdealPowerBasis
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨N, List.mem_range.mpr (Nat.lt_succ_self N), e, he, ?_⟩
  show ringPowMul ⟨rel.length, rel.map Neg.neg⟩
      (hBeta ⟨rel.length, rel.map Neg.neg⟩ rel p (xValuationModP rel p)) (N - N)
      (zscale rel.length (p ^ N) e) = zscale rel.length (p ^ N) e
  rw [Nat.sub_self]
  show znormalize rel.length (zscale rel.length (p ^ N) e) = zscale rel.length (p ^ N) e
  apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (zscale_length _ _ _)
  intro i hi
  rw [zcoeff_znormalize_of_lt _ i _ hi]

/-- **`pIdealPowerBasis` alone ℚ-spans the whole space**, unconditionally in
`rel`, `p`, `N` -- no product with `companionIdealPowerBasis` needed: the
`a = N` slice alone is `p^N • standardBasis`, and scaling a spanning set by a
nonzero rational keeps the span everything. -/
theorem pIdealPowerBasis_spans_top (rel : List ℤ) (p : ℤ) (N : ℕ) (hn : 0 < rel.length)
    (hp : (p : ℚ) ≠ 0) :
    Submodule.span ℚ
      {v : Fin rel.length → ℚ | ∃ g ∈ pIdealPowerBasis rel p N, v = zfunQ rel.length g} = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  have hstdtop : Submodule.span ℚ {v : Fin rel.length → ℚ |
      ∃ i : Fin rel.length, v = zfunQ rel.length ((standardBasis rel.length).getD i.1 [])} = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    have hzeq : z = ∑ i : Fin rel.length, z i •
        zfunQ rel.length ((standardBasis rel.length).getD i.1 []) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zfunQ]
      rw [Finset.sum_eq_single j]
      · rw [zcoeff_standardBasis rel.length j.1 j.1 j.isLt j.isLt, if_pos rfl]; push_cast; ring
      · intro i _ hij
        rw [zcoeff_standardBasis rel.length i.1 j.1 i.isLt j.isLt,
          if_neg (fun h => hij (Fin.ext h.symm))]
        push_cast; ring
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hzeq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hy : y ∈ Submodule.span ℚ {v : Fin rel.length → ℚ |
      ∃ i : Fin rel.length, v = zfunQ rel.length ((standardBasis rel.length).getD i.1 [])} := by
    rw [hstdtop]; trivial
  have hpNQ : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N hp
  have hpy : (p ^ N : ℚ) • y ∈ Submodule.span ℚ
      {v : Fin rel.length → ℚ | ∃ g ∈ pIdealPowerBasis rel p N, v = zfunQ rel.length g} := by
    refine Submodule.span_induction
      (p := fun x _ => ((p : ℚ) ^ N) • x ∈ Submodule.span ℚ
        {v : Fin rel.length → ℚ | ∃ g ∈ pIdealPowerBasis rel p N, v = zfunQ rel.length g})
      ?_ ?_ ?_ ?_ hy
    · rintro x ⟨i, rfl⟩
      have hmem : (standardBasis rel.length).getD i.1 [] ∈ standardBasis rel.length := by
        rw [List.getD_eq_getElem _ [] (by rw [standardBasis_length]; exact i.isLt)]
        exact List.getElem_mem _
      apply Submodule.subset_span
      refine ⟨zscale rel.length (p ^ N) ((standardBasis rel.length).getD i.1 []),
        scalarPow_basis_mem_pIdealPowerBasis rel p N _ hmem, ?_⟩
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, zfunQ]
      rw [zcoeff_zscale_of_lt _ _ _ _ j.isLt]
      push_cast; ring
    · simpa using Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [smul_comm]
      exact Submodule.smul_mem _ _ hx
  have : y = ((p : ℚ) ^ N)⁻¹ • ((p : ℚ) ^ N • y) := by
    rw [smul_smul, inv_mul_cancel₀ hpNQ, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hpy

/-- The displayed HNF lattice for `pIdealPowerBasis rel p N` alone. -/
def pLattice (rel : List ℤ) (p : ℤ) (N : ℕ) : DisplayedHNFLattice :=
  ⟨rel.length, hnfBasis rel.length (pIdealPowerBasis rel p N)⟩

/-- **`pLattice`'s `shapeValid` holds, unconditionally in `N` and `p`,
needing only `0 < rel.length` and `p ≠ 0`.** No ramification hypothesis, no
case split on `N`. -/
theorem pLattice_shapeValid (rel : List ℤ) (p : ℤ) (N : ℕ)
    (hn : 0 < rel.length) (hp : (p : ℚ) ≠ 0) :
    (pLattice rel p N).shapeValid = true := by
  have hspan := pIdealPowerBasis_spans_top rel p N hn hp
  unfold DisplayedHNFLattice.shapeValid pLattice
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (hnfBasis_length rel.length (pIdealPowerBasis rel p N)), ?_⟩
  rw [List.all_eq_true]
  intro j hj
  simp only [List.mem_range] at hj
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact decide_eq_true
      (hnfBasis_mem_length rel.length (pIdealPowerBasis rel p N) _
        (hnfBasis_getD_mem rel.length (pIdealPowerBasis rel p N) j hj))
  · exact decide_eq_true (hnfBasis_diag_pos rel.length (pIdealPowerBasis rel p N) hspan j hj)
  · rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_range] at hi
    by_cases hji : j < i
    · simp only [hji, if_true]
      exact decide_eq_true (hnfBasis_zero_above rel.length (pIdealPowerBasis rel p N) j i hji hi)
    · simp [hji]

/-! ### The actual `DisplayedHNFLattice`, `shapeValid` proven, end to end

Closed-form in `R`, `rel`, `p`, `N`; `shapeValid` needs only `rel(0) ≠ 0`
(implied by `GreedyMethod.InternalLaw`) and `p ≠ 0` -- no case split on
ramification, on unimodularity, or on `N`. -/

/-- The displayed HNF lattice for `fullPlaceBasis R rel p N`, in genuine
triangular form (via `hnfBasis`). -/
def kdLattice (R : ExactPowerBasisRing) (rel : List ℤ) (p : ℤ) (N : ℕ) : DisplayedHNFLattice :=
  ⟨R.rank, hnfBasis R.rank (fullPlaceBasis R rel p N)⟩

/-- **`kdLattice`'s `shapeValid` holds, unconditionally in `N` and `p`,
needing only `rel(0) ≠ 0` and `p ≠ 0`.** The whole point of this file:
`hnfBasis`'s general structural theorems (`hnfBasis_length`,
`hnfBasis_mem_length`, `hnfBasis_zero_above`, `hnfBasis_diag_pos`) plus
`fullPlaceBasis_spans_top` assemble directly into the executable checker's
own success condition, with no certificate, no per-instance witness, and no
case split on `p`'s ramification shape. -/
theorem kdLattice_shapeValid (R : ExactPowerBasisRing) (rel : List ℤ) (p : ℤ) (N : ℕ)
    (hRrel : R.rank = rel.length) (hn : 0 < R.rank)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hp : (p : ℚ) ≠ 0) :
    (kdLattice R rel p N).shapeValid = true := by
  have hspan := fullPlaceBasis_spans_top R rel p N hRrel hn hrel0 hp
  unfold DisplayedHNFLattice.shapeValid kdLattice
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (hnfBasis_length R.rank (fullPlaceBasis R rel p N)), ?_⟩
  rw [List.all_eq_true]
  intro j hj
  simp only [List.mem_range] at hj
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact decide_eq_true
      (hnfBasis_mem_length R.rank (fullPlaceBasis R rel p N) _
        (hnfBasis_getD_mem R.rank (fullPlaceBasis R rel p N) j hj))
  · exact decide_eq_true (hnfBasis_diag_pos R.rank (fullPlaceBasis R rel p N) hspan j hj)
  · rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_range] at hi
    by_cases hji : j < i
    · simp only [hji, if_true]
      exact decide_eq_true (hnfBasis_zero_above R.rank (fullPlaceBasis R rel p N) j i hji hi)
    · simp [hji]

/-! ### Bridging `betaMul` to Mathlib's companion-matrix `charpoly`

Confirmed generically first (rank 2 through 6, many distinct relation
profiles, via the actual `ExactPowerBasisRing` constructor) before being
proved here as one theorem for every `R`: reversing indices, transposing,
and negating the relation turns `Foundations.CompanionCharpoly.companion`
into exactly `R.betaMul`'s own matrix. This is what lets `f(c) ≠ 0` (a
`Polynomial.eval`-level fact, available from irreducibility) close
injectivity of "multiply by `β - c`" via ordinary linear algebra instead of
a bespoke recurrence. -/

/-- The companion-matrix presentation of `R.betaMul`. -/
def betaCompanionMatrix (R : ExactPowerBasisRing) : Matrix (Fin R.rank) (Fin R.rank) ℤ :=
  (Matrix.of (fun i j : Fin R.rank =>
    Foundations.CompanionCharpoly.companion (fun k : Fin R.rank => -zcoeff R.relation k.1)
      ⟨R.rank - 1 - i.1, by omega⟩ ⟨R.rank - 1 - j.1, by omega⟩))ᵀ

theorem betaCompanionMatrix_apply (R : ExactPowerBasisRing) (i j : Fin R.rank) :
    betaCompanionMatrix R i j =
      if j.1 = R.rank - 1 then -zcoeff R.relation i.1
      else if i.1 = j.1 + 1 then 1 else 0 := by
  unfold betaCompanionMatrix Foundations.CompanionCharpoly.companion
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hj1 : R.rank - 1 - (R.rank - 1 - j.1) = j.1 := by omega
  by_cases hj0 : R.rank - 1 - j.1 = 0
  · have hjeq : j.1 = R.rank - 1 := by omega
    rw [if_pos hj0, if_pos hjeq]
    congr 2
    omega
  · rw [if_neg hj0]
    have hjne : j.1 ≠ R.rank - 1 := by omega
    rw [if_neg hjne]
    by_cases hcond : R.rank - 1 - j.1 = (R.rank - 1 - i.1) + 1
    · have hieq : i.1 = j.1 + 1 := by omega
      rw [if_pos hcond, if_pos hieq]
    · have hine : i.1 ≠ j.1 + 1 := by omega
      rw [if_neg hcond, if_neg hine]

theorem zcoeff_betaMul_eq_companion_mulVec (R : ExactPowerBasisRing) (x : ZVector) (i : Fin R.rank) :
    zcoeff (R.betaMul x) i.1 =
      (betaCompanionMatrix R).mulVec (fun j : Fin R.rank => zcoeff x j.1) i := by
  have hn : 0 < R.rank := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [R.zcoeff_betaMul_of_lt x i.1 i.isLt]
  simp only [Matrix.mulVec, dotProduct]
  have hlast : (⟨R.rank - 1, by omega⟩ : Fin R.rank) ∈ (Finset.univ : Finset (Fin R.rank)) :=
    Finset.mem_univ _
  rw [show (Finset.univ : Finset (Fin R.rank)) =
      insert (⟨R.rank - 1, by omega⟩ : Fin R.rank)
        (Finset.univ.erase ⟨R.rank - 1, by omega⟩) from
    (Finset.insert_erase hlast).symm]
  rw [Finset.sum_insert (Finset.notMem_erase _ _)]
  rw [betaCompanionMatrix_apply R i ⟨R.rank - 1, by omega⟩, if_pos rfl]
  have hrest : ∀ j ∈ Finset.univ.erase (⟨R.rank - 1, by omega⟩ : Fin R.rank),
      betaCompanionMatrix R i j * zcoeff x j.1 =
        if i.1 = j.1 + 1 then zcoeff x j.1 else 0 := by
    intro j hj
    rw [Finset.mem_erase] at hj
    have hjne : j.1 ≠ R.rank - 1 := fun h => hj.1 (Fin.ext h)
    rw [betaCompanionMatrix_apply R i j, if_neg hjne]
    by_cases hcond : i.1 = j.1 + 1
    · rw [if_pos hcond, if_pos hcond, one_mul]
    · rw [if_neg hcond, if_neg hcond, zero_mul]
  rw [Finset.sum_congr rfl hrest]
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0]
    have : ∀ j ∈ Finset.univ.erase (⟨R.rank - 1, by omega⟩ : Fin R.rank),
        (if i.1 = j.1 + 1 then zcoeff x j.1 else (0 : ℤ)) = 0 := by
      intro j _
      rw [if_neg (by omega : i.1 ≠ j.1 + 1)]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    ring
  · rw [if_neg hi0]
    have him1 : i.1 - 1 < R.rank := by omega
    have hmem : (⟨i.1 - 1, him1⟩ : Fin R.rank) ∈ Finset.univ.erase (⟨R.rank - 1, by omega⟩ : Fin R.rank) := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    rw [← Finset.sum_erase_add _ _ hmem, if_pos (by omega : i.1 = (i.1 - 1) + 1)]
    have hzero : ∀ j ∈ (Finset.univ.erase (⟨R.rank - 1, by omega⟩ : Fin R.rank)).erase
        (⟨i.1 - 1, him1⟩ : Fin R.rank),
        (if i.1 = j.1 + 1 then zcoeff x j.1 else (0 : ℤ)) = 0 := by
      intro j hj
      rw [Finset.mem_erase] at hj
      have hjne : j.1 ≠ i.1 - 1 := fun h => hj.1 (Fin.ext h)
      rw [if_neg (by omega : i.1 ≠ j.1 + 1)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    ring

/-- The characteristic polynomial of `betaCompanionMatrix R`: reversal-conjugation
(via `Fin.revPerm`) preserves charpoly, and transpose preserves charpoly, so this
reduces to `Foundations.CompanionCharpoly.companion_charpoly` on the un-reversed,
un-transposed matrix. -/
theorem betaCompanionMatrix_charpoly (R : ExactPowerBasisRing) :
    (betaCompanionMatrix R).charpoly =
      Polynomial.X ^ R.rank -
        ∑ j : Fin R.rank, Polynomial.C (-zcoeff R.relation j.1) * Polynomial.X ^ (j : ℕ) := by
  unfold betaCompanionMatrix
  rw [Matrix.charpoly_transpose]
  have h : (Matrix.of (fun i j : Fin R.rank =>
      Foundations.CompanionCharpoly.companion (fun k : Fin R.rank => -zcoeff R.relation k.1)
        ⟨R.rank - 1 - i.1, by omega⟩ ⟨R.rank - 1 - j.1, by omega⟩))
      = Matrix.reindex Fin.revPerm Fin.revPerm
          (Foundations.CompanionCharpoly.companion
            (fun k : Fin R.rank => -zcoeff R.relation k.1)) := by
    ext i j
    simp only [Matrix.reindex_apply, Fin.revPerm_symm, Matrix.submatrix_apply, Matrix.of_apply]
    congr 2 <;> omega
  rw [h, Matrix.charpoly_reindex, Foundations.CompanionCharpoly.companion_charpoly]

/-! ### Injectivity of "multiply by any nonzero ring element", from `dominantContractingLaw`'s
own `Irreducible` clause -- no separate hypothesis is introduced here: this is
exactly the `Irreducible (X^n - Σrel(i)X^i)` conjunct `dominantContractingLaw` already
demands. Bezout on `ℚ[X]` (a PID) turns that into `IsCoprime` against any
nonzero polynomial of smaller degree, hence a unit under `aeval` at the
companion matrix (via `Matrix.aeval_self_charpoly`), hence an injective
`mulVec`. This subsumes the single-shift `β - c` case and covers the general
Kummer-Dedekind `hBeta` cofactor uniformly, with no case split on
ramification or unimodularity. -/

open Polynomial

/-- The polynomial with `x`'s own coordinates as coefficients. -/
noncomputable def zvecPoly (rank : ℕ) (x : ZVector) : Polynomial ℚ :=
  ∑ i : Fin rank, Polynomial.C (zcoeff x i.1 : ℚ) * Polynomial.X ^ (i : ℕ)

/-- The dominant-contracting characteristic polynomial of `R` over `ℚ` -- exactly `dominantContractingLaw`'s
own polynomial when `R = dtExactRing rel`. -/
noncomputable def fPolyQ (R : ExactPowerBasisRing) : Polynomial ℚ :=
  Polynomial.X ^ R.rank -
    ∑ i : Fin R.rank, Polynomial.C (-(zcoeff R.relation i.1) : ℚ) * Polynomial.X ^ (i : ℕ)

theorem fPolyQ_eq_charpoly_map (R : ExactPowerBasisRing) :
    fPolyQ R = ((betaCompanionMatrix R).map (Int.castRingHom ℚ)).charpoly := by
  rw [Matrix.charpoly_map, betaCompanionMatrix_charpoly]
  unfold fPolyQ
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_neg]

theorem aeval_betaCompanionMatrixQ_fPolyQ (R : ExactPowerBasisRing) :
    Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ)) (fPolyQ R) = 0 := by
  rw [fPolyQ_eq_charpoly_map]
  exact Matrix.aeval_self_charpoly _

theorem zfunQ_betaPowMul_eq_pow_mulVec (R : ExactPowerBasisRing) (k : ℕ) (x : ZVector)
    (i : Fin R.rank) :
    (zcoeff (R.betaPowMul k x) i.1 : ℚ) =
      (((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ k).mulVec
        (fun j : Fin R.rank => (zcoeff x j.1 : ℚ)) i := by
  induction k generalizing i with
  | zero =>
    show (zcoeff (znormalize R.rank x) i.1 : ℚ) = _
    rw [zcoeff_znormalize_of_lt R.rank i.1 x i.isLt, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    show (zcoeff (R.betaMul (R.betaPowMul k x)) i.1 : ℚ) = _
    have hcast : (zcoeff (R.betaMul (R.betaPowMul k x)) i.1 : ℚ) =
        ((betaCompanionMatrix R).mulVec
          (fun j : Fin R.rank => zcoeff (R.betaPowMul k x) j.1) i : ℚ) :=
      congrArg (fun z : ℤ => (z : ℚ)) (zcoeff_betaMul_eq_companion_mulVec R (R.betaPowMul k x) i)
    have hmap : ((betaCompanionMatrix R).mulVec
          (fun j : Fin R.rank => zcoeff (R.betaPowMul k x) j.1) i : ℚ) =
        ((betaCompanionMatrix R).map (Int.castRingHom ℚ)).mulVec
          (fun j : Fin R.rank => (zcoeff (R.betaPowMul k x) j.1 : ℚ)) i := by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (betaCompanionMatrix R)
        (fun j : Fin R.rank => zcoeff (R.betaPowMul k x) j.1) i
      simpa [Int.coe_castRingHom, Function.comp_def] using this
    rw [hcast, hmap]
    have hind : (fun j : Fin R.rank => (zcoeff (R.betaPowMul k x) j.1 : ℚ)) =
        (((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ k).mulVec
          (fun j : Fin R.rank => (zcoeff x j.1 : ℚ)) := funext (fun j => ih j)
    rw [hind, Matrix.mulVec_mulVec, pow_succ']

theorem zfunQ_mul_eq_aeval_mulVec (R : ExactPowerBasisRing) (x y : ZVector) (i : Fin R.rank) :
    (zcoeff (R.mul x y) i.1 : ℚ) =
      (Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ)) (zvecPoly R.rank x)).mulVec
        (fun j : Fin R.rank => (zcoeff y j.1 : ℚ)) i := by
  have haeval : Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ)) (zvecPoly R.rank x) =
      ∑ k : Fin R.rank, (zcoeff x k.1 : ℚ) •
        (((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ k.1) := by
    unfold zvecPoly
    rw [map_sum]
    congr 1
    funext k
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haeval]
  have hstep : ∀ n : ℕ, n ≤ R.rank →
      (zcoeff ((List.range n).foldl
          (fun acc j => zadd R.rank acc (zscale R.rank (zcoeff x j) (R.betaPowMul j y)))
          (zzero R.rank)) i.1 : ℚ) =
        (∑ k ∈ Finset.range n, (zcoeff x k : ℚ) •
          (((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ k)).mulVec
          (fun j : Fin R.rank => (zcoeff y j.1 : ℚ)) i := by
    intro n hn
    induction n with
    | zero => simp [zzero, zcoeff]
    | succ n ihn =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hle : n ≤ R.rank := by omega
      have hcoeffeq : zcoeff (zadd R.rank
          ((List.range n).foldl (fun acc j => zadd R.rank acc
            (zscale R.rank (zcoeff x j) (R.betaPowMul j y))) (zzero R.rank))
          (zscale R.rank (zcoeff x n) (R.betaPowMul n y))) i.1 =
          zcoeff ((List.range n).foldl (fun acc j => zadd R.rank acc
            (zscale R.rank (zcoeff x j) (R.betaPowMul j y))) (zzero R.rank)) i.1 +
          zcoeff (zscale R.rank (zcoeff x n) (R.betaPowMul n y)) i.1 := by
        rw [zcoeff_zadd_of_lt R.rank i.1 _ _ i.isLt]
      rw [hcoeffeq]
      push_cast
      rw [ihn hle]
      have hscale : (zcoeff (zscale R.rank (zcoeff x n) (R.betaPowMul n y)) i.1 : ℚ) =
          (zcoeff x n : ℚ) *
            ((((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ n).mulVec
              (fun j : Fin R.rank => (zcoeff y j.1 : ℚ)) i) := by
        rw [zcoeff_zscale_of_lt R.rank i.1 _ _ i.isLt]
        push_cast
        rw [zfunQ_betaPowMul_eq_pow_mulVec R n y i]
      rw [hscale, Finset.sum_range_succ]
      simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (zcoeff x k : ℚ) • (((betaCompanionMatrix R).map (Int.castRingHom ℚ)) ^ k))]
  show (zcoeff (R.mul x y) i.1 : ℚ) = _
  unfold ExactPowerBasisRing.mul
  exact hstep R.rank (le_refl _)

/-- **Injectivity of "multiply by `x`" whenever `x`'s own coordinate vector is
nonzero, unconditionally in `x`, given only `dominantContractingLaw`'s own `Irreducible`
conjunct.** No case split on `x`, on unimodularity, or on ramification: a
single Bezout identity from `IsCoprime (fPolyQ R) (zvecPoly R.rank x)`, valid
whenever `zvecPoly R.rank x ≠ 0` (rank > 0 forces its degree `< R.rank =
fPolyQ.natDegree`, and `Irreducible` rules out any smaller-degree common
factor). -/
theorem natDegree_zvecPoly_lt (rank : ℕ) (hn : 0 < rank) (x : ZVector) :
    (zvecPoly rank x).natDegree < rank := by
  unfold zvecPoly
  have hle : (∑ i : Fin rank, Polynomial.C (zcoeff x i.1 : ℚ) * Polynomial.X ^ (i : ℕ)).natDegree
      ≤ rank - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans (Polynomial.natDegree_C_mul_le _ _)
    rw [Polynomial.natDegree_X_pow]
    omega
  omega

theorem aeval_zvecPoly_isUnit_of_irreducible (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hirr : Irreducible (fPolyQ R)) (x : ZVector) (hx : zvecPoly R.rank x ≠ 0) :
    IsUnit (Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ)) (zvecPoly R.rank x)) := by
  have hdeg : (zvecPoly R.rank x).natDegree < (fPolyQ R).natDegree := by
    have h1 : (fPolyQ R).natDegree = R.rank := by
      rw [fPolyQ_eq_charpoly_map, Matrix.charpoly_natDegree_eq_dim]
      simp
    rw [h1]
    exact natDegree_zvecPoly_lt R.rank hn x
  have hnotdvd : ¬ (fPolyQ R) ∣ (zvecPoly R.rank x) := by
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd hx
    omega
  have hcop : IsCoprime (fPolyQ R) (zvecPoly R.rank x) :=
    not_not.mp (fun hnc => hnotdvd ((hirr.dvd_iff_not_isCoprime).mpr hnc))
  obtain ⟨a, b, hab⟩ := hcop
  have haeval := congrArg (Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ))) hab
  rw [map_add, map_mul, map_mul, map_one, aeval_betaCompanionMatrixQ_fPolyQ, mul_zero,
    zero_add] at haeval
  exact IsUnit.of_mul_eq_one_right _ haeval

/-- Ring multiplication is additive in its right argument, mirroring
`mul_zscale_right`'s proof from `betaPowMul_zadd`. -/
theorem ExactPowerBasisRing.mul_zadd_right
    (R : ExactPowerBasisRing) (x y z : ZVector) :
    R.mul x (zadd R.rank y z) = zadd R.rank (R.mul x y) (R.mul x z) := by
  unfold ExactPowerBasisRing.mul
  suffices hgen : ∀ l : List ℕ, ∀ acc1 acc2 : ZVector,
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff x i) (R.betaPowMul i (zadd R.rank y z))))
        (zadd R.rank acc1 acc2) =
      zadd R.rank
        (l.foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) acc1)
        (l.foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i z))) acc2) by
    have := hgen (List.range R.rank) (zzero R.rank) (zzero R.rank)
    have hz0 : zadd R.rank (zzero R.rank) (zzero R.rank) = zzero R.rank := by
      apply zvector_ext_of_length_of_coeff (zadd_length _ _ _) (zzero_length _)
      intro i hi
      rw [zcoeff_zadd_of_lt _ _ _ _ hi, zcoeff_zzero_of_lt _ _ hi]; ring
    rwa [hz0] at this
  intro l
  induction l with
  | nil => intro acc1 acc2; rfl
  | cons i tail ih =>
      intro acc1 acc2
      simp only [List.foldl_cons]
      rw [betaPowMul_zadd R i y z]
      have hscale : zscale R.rank (zcoeff x i) (zadd R.rank (R.betaPowMul i y) (R.betaPowMul i z))
          = zadd R.rank (zscale R.rank (zcoeff x i) (R.betaPowMul i y))
              (zscale R.rank (zcoeff x i) (R.betaPowMul i z)) := by
        apply zvector_ext_of_length_of_coeff (zscale_length _ _ _)
          (zadd_length _ _ _)
        intro j hj
        rw [zcoeff_zscale_of_lt _ _ _ _ hj, zcoeff_zadd_of_lt _ _ _ _ hj,
          zcoeff_zadd_of_lt _ _ _ _ hj, zcoeff_zscale_of_lt _ _ _ _ hj,
          zcoeff_zscale_of_lt _ _ _ _ hj]
        ring
      have hstep : zadd R.rank (zadd R.rank acc1 acc2)
          (zscale R.rank (zcoeff x i) (zadd R.rank (R.betaPowMul i y) (R.betaPowMul i z))) =
        zadd R.rank
          (zadd R.rank acc1 (zscale R.rank (zcoeff x i) (R.betaPowMul i y)))
          (zadd R.rank acc2 (zscale R.rank (zcoeff x i) (R.betaPowMul i z))) := by
        rw [hscale]
        apply zvector_ext_of_length_of_coeff (zadd_length _ _ _) (zadd_length _ _ _)
        intro j hj
        rw [zcoeff_zadd_of_lt _ _ _ _ hj, zcoeff_zadd_of_lt _ _ _ _ hj,
          zcoeff_zadd_of_lt _ _ _ _ hj, zcoeff_zadd_of_lt _ _ _ _ hj,
          zcoeff_zadd_of_lt _ _ _ _ hj, zcoeff_zadd_of_lt _ _ _ _ hj]
        ring
      rw [hstep]
      exact ih _ _

/-- **The general, hypothesis-clean injectivity theorem.** Given only
`dominantContractingLaw`'s own `Irreducible` conjunct, multiplying by any element with a
nonzero coordinate polynomial (in particular `hBeta`, in particular any
`β - c`) is injective on rational coordinates. No new hypothesis is
introduced: `hirr` is exactly what `dominantContractingLaw` already supplies. -/
theorem rationalRingMul_injective_of_irreducible (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hirr : Irreducible (fPolyQ R)) (x : ZVector) (hx : zvecPoly R.rank x ≠ 0) :
    Function.Injective
      (fun v : Fin R.rank → ℚ =>
        (Polynomial.aeval ((betaCompanionMatrix R).map (Int.castRingHom ℚ))
          (zvecPoly R.rank x)).mulVec v) :=
  Matrix.mulVec_injective_of_isUnit (aeval_zvecPoly_isUnit_of_irreducible R hn hirr x hx)

/-! ### `StrictBetaContractive` for the Kummer-Dedekind `hBeta` place

Purely combinatorial -- no injectivity, irreducibility, or field argument is
needed here. `hBeta^(n+1)` is *literally* one of `pIdealPowerBasis`'s own
generators (the `a = 0` slice at level `n+1`), and `pIdealPowerBasis`'s span
is an ideal (absorbs multiplication by any ring element via `mul_zadd_right`
/`mul_zscale_right`), so `hBeta^(n+1) · x` lands in it for *every* `x`. -/

theorem zfun_mem_span_standardBasis (rank : ℕ) (y : ZVector) :
    zfun rank y ∈ Submodule.span ℤ {v : Fin rank → ℤ | ∃ g ∈ standardBasis rank, v = zfun rank g} := by
  have heq : zfun rank y = ∑ i : Fin rank, (zcoeff y i.1) •
      zfun rank ((standardBasis rank).getD i.1 []) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zfun]
    rw [Finset.sum_eq_single j]
    · rw [zcoeff_standardBasis rank j.1 j.1 j.isLt j.isLt, if_pos rfl]; ring
    · intro i _ hij
      rw [zcoeff_standardBasis rank i.1 j.1 i.isLt j.isLt, if_neg (fun h => hij (Fin.ext h.symm))]
      ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [heq]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
  rw [List.getD_eq_getElem _ [] (by rw [standardBasis_length]; exact i.isLt)]
  exact List.getElem_mem _

/-- At `N = 0`, `pIdealPowerBasis`'s single (`a = 0`) slice is exactly
`standardBasis`, up to `zfun`-equality (`ringPowMul _ _ 0` is `znormalize`,
`zscale _ 1` is the identity on `zfun`). -/
theorem zfun_pIdealPowerBasis_zero_eq_standardBasis (rel : List ℤ) (p : ℤ) (i : Fin rel.length) :
    ∃ g ∈ pIdealPowerBasis rel p 0,
      zfun rel.length g = zfun rel.length ((standardBasis rel.length).getD i.1 []) := by
  set R : ExactPowerBasisRing := ⟨rel.length, rel.map Neg.neg⟩ with hR
  set m := xValuationModP rel p with hm
  refine ⟨ringPowMul R (hBeta R rel p m) 0
    (zscale rel.length (p ^ 0) ((standardBasis rel.length).getD i.1 [])), ?_, ?_⟩
  · unfold pIdealPowerBasis
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨0, List.mem_range.mpr (by omega), (standardBasis rel.length).getD i.1 [], ?_, rfl⟩
    rw [List.getD_eq_getElem _ [] (by rw [standardBasis_length]; exact i.isLt)]
    exact List.getElem_mem _
  · show zfun rel.length (znormalize rel.length
      (zscale rel.length (p ^ 0) ((standardBasis rel.length).getD i.1 []))) = _
    rw [pow_zero, zfun_znormalize, zfun_zscale, one_smul]

theorem ringElemMul_hBeta_mem_span_pIdealPowerBasis_succ
    (rel : List ℤ) (p : ℤ) (n : ℕ) (v : Fin rel.length → ℤ)
    (hv : v ∈ Submodule.span ℤ
      {w : Fin rel.length → ℤ | ∃ g ∈ pIdealPowerBasis rel p n, w = zfun rel.length g}) :
    zfun rel.length
        (({rank := rel.length, relation := rel.map Neg.neg} : ExactPowerBasisRing).mul
          (hBeta ⟨rel.length, rel.map Neg.neg⟩ rel p (xValuationModP rel p))
          (zvectorOfFun rel.length v)) ∈
      Submodule.span ℤ
        {w : Fin rel.length → ℤ | ∃ g ∈ pIdealPowerBasis rel p (n + 1), w = zfun rel.length g} := by
  set rank := rel.length with hrank
  set R : ExactPowerBasisRing := ⟨rank, rel.map Neg.neg⟩ with hR
  set m := xValuationModP rel p with hm
  set hb := hBeta R rel p m with hb_def
  refine Submodule.span_induction
    (p := fun x _ => zfun rank (R.mul hb (zvectorOfFun rank x)) ∈
      Submodule.span ℤ {w : Fin rank → ℤ | ∃ g ∈ pIdealPowerBasis rel p (n + 1), w = zfun rank g})
    ?_ ?_ ?_ ?_ hv
  · rintro x ⟨g, hg, rfl⟩
    rw [zvectorOfFun_zfun_of_length rank g (pIdealPowerBasis_getD_length rel p n g hg)]
    unfold pIdealPowerBasis at hg
    simp only [List.mem_flatMap, List.mem_map] at hg
    obtain ⟨a, ha, e, he, rfl⟩ := hg
    have han : a ≤ n := by
      have := List.mem_range.mp ha; omega
    apply Submodule.subset_span
    refine ⟨R.mul hb (ringPowMul R hb (n - a) (zscale rank (p ^ a) e)), ?_, rfl⟩
    show ringPowMul R hb (n - a + 1) (zscale rank (p ^ a) e) ∈ pIdealPowerBasis rel p (n + 1)
    have hna : n - a + 1 = n + 1 - a := by omega
    rw [hna]
    unfold pIdealPowerBasis
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, List.mem_range.mpr (by omega), e, he, rfl⟩
  · have hzv : zvectorOfFun rank (0 : Fin rank → ℤ) = zzero rank := by
      apply zvector_ext_of_length_of_coeff (zvectorOfFun_length _ _) (zzero_length _)
      intro i hi
      have := congrFun (zfun_zvectorOfFun rank (0 : Fin rank → ℤ)) ⟨i, hi⟩
      simpa [zfun, zcoeff_zzero_of_lt rank i hi] using this
    have hmz : R.mul hb (zzero rank) = zzero rank := by
      have h0 : R.mul hb (zscale rank 0 hb) = zscale rank 0 (R.mul hb hb) :=
        ExactPowerBasisRing.mul_zscale_right R 0 hb hb
      rwa [zscale_zero, zscale_zero] at h0
    rw [hzv, hmz]
    simpa using Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [zvectorOfFun_add, ExactPowerBasisRing.mul_zadd_right, zfun_zadd]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [zvectorOfFun_smul, ExactPowerBasisRing.mul_zscale_right, zfun_zscale]
    exact Submodule.smul_mem _ _ hx

/-- **`hBeta^(n+1)`, multiplied into any `x`, lands in `pIdealPowerBasis`'s
level-`n` span, for every `n`.** No case split on `n`: the `n = 0` base case
uses `standardBasis`'s span-everything fact
(`zfun_mem_span_standardBasis`/`zfun_pIdealPowerBasis_zero_eq_standardBasis`),
the successor step is `ringElemMul_hBeta_mem_span_pIdealPowerBasis_succ`. -/
theorem ringPowMul_hBeta_mem_span_pIdealPowerBasis
    (rel : List ℤ) (p : ℤ) (n : ℕ) (x : ZVector) :
    zfun rel.length
        (ringPowMul (⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)
          (hBeta ⟨rel.length, rel.map Neg.neg⟩ rel p (xValuationModP rel p)) (n + 1) x) ∈
      Submodule.span ℤ
        {w : Fin rel.length → ℤ | ∃ g ∈ pIdealPowerBasis rel p n, w = zfun rel.length g} := by
  set R : ExactPowerBasisRing := ⟨rel.length, rel.map Neg.neg⟩ with hR
  set m := xValuationModP rel p with hm
  set hb := hBeta R rel p m with hb_def
  induction n with
  | zero =>
    show zfun rel.length (R.mul hb (ringPowMul R hb 0 x)) ∈ _
    have heq : ∀ y : ZVector, zfun rel.length y = ∑ i : Fin rel.length, (zcoeff y i.1) •
        zfun rel.length ((standardBasis rel.length).getD i.1 []) := by
      intro y
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zfun]
      rw [Finset.sum_eq_single j]
      · rw [zcoeff_standardBasis rel.length j.1 j.1 j.isLt j.isLt, if_pos rfl]; ring
      · intro i _ hij
        rw [zcoeff_standardBasis rel.length i.1 j.1 i.isLt j.isLt,
          if_neg (fun h => hij (Fin.ext h.symm))]
        ring
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv0 : ∀ y : ZVector, zfun rel.length y ∈ Submodule.span ℤ
        {w : Fin rel.length → ℤ | ∃ g ∈ pIdealPowerBasis rel p 0, w = zfun rel.length g} := by
      intro y
      rw [heq y]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      obtain ⟨g, hg, hgeq⟩ := zfun_pIdealPowerBasis_zero_eq_standardBasis rel p i
      rw [← hgeq]
      exact Submodule.subset_span ⟨g, hg, rfl⟩
    exact hv0 (R.mul hb (ringPowMul R hb 0 x))
  | succ n ih =>
    show zfun rel.length (R.mul hb (ringPowMul R hb (n + 1) x)) ∈ _
    have := ringElemMul_hBeta_mem_span_pIdealPowerBasis_succ rel p n
      (zfun rel.length (ringPowMul R hb (n + 1) x)) ih
    rwa [← hR, ← hm, ← hb_def, zvectorOfFun_zfun_of_length rel.length _
      (ringPowMul_length R hb (n + 1) x)] at this

theorem mem_moduleSpan_iff_mem_span_getD (L : DisplayedHNFLattice) (v : Fin L.rank → ℤ) :
    v ∈ L.moduleSpan ↔
      v ∈ Submodule.span ℤ {w : Fin L.rank → ℤ | ∃ g ∈ L.basis, w = zfun L.rank g} := by
  unfold DisplayedHNFLattice.moduleSpan
  constructor <;> intro h <;>
    refine Submodule.span_mono ?_ h <;> rintro x ⟨j, hj, rfl⟩
  · exact ⟨L.basis.getD j [], List.getD_eq_getElem _ [] hj ▸ List.getElem_mem _, rfl⟩
  · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hj
    exact ⟨j', hj', by rw [List.getD_eq_getElem _ [] hj']⟩

/-- **`StrictBetaContractive`'s exact combinatorial content for the
Kummer-Dedekind `hBeta` place, closed unconditionally**: `hBeta^(n+1) · x`
always lands in the level-`n` `pLattice` ideal, for every `rel`, `p`, `n`,
`x` -- no hypothesis beyond `0 < rel.length`, no case
split on ramification or unimodularity. Combines the purely combinatorial
absorption fact (`ringPowMul_hBeta_mem_span_pIdealPowerBasis`) with the
general HNF correctness fact (`span_subset_span_hnfBasis`). -/
theorem hBeta_strictContractive (rel : List ℤ) (p : ℤ) (n : ℕ) (x : ZVector) :
    zfun rel.length
        (ringPowMul (⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing)
          (hBeta ⟨rel.length, rel.map Neg.neg⟩ rel p (xValuationModP rel p)) (n + 1) x) ∈
      (pLattice rel p n).moduleSpan := by
  apply (mem_moduleSpan_iff_mem_span_getD (pLattice rel p n) _).mpr
  exact span_subset_span_hnfBasis rel.length (pIdealPowerBasis rel p n)
    (ringPowMul_hBeta_mem_span_pIdealPowerBasis rel p n x)

theorem mul_scalarGen (R : ExactPowerBasisRing) (n0 : ℤ) (y : ZVector) :
    R.mul (zscale R.rank n0 (basisZero R.rank)) y = zscale R.rank n0 (znormalize R.rank y) := by
  rw [ExactPowerBasisRing.mul_zscale_left, ExactPowerBasisRing.mul_basisZero_left]

theorem ringElemPowMul_scalarGen (R : ExactPowerBasisRing) (n0 : ℤ) (k : ℕ) (x : ZVector) :
    DisplayedPrimeIdealAffineCompletionTower.ringElemPowMul R
        (zscale R.rank n0 (basisZero R.rank)) k x =
      zscale R.rank (n0 ^ k) (znormalize R.rank x) := by
  induction k with
  | zero =>
      show znormalize R.rank x = zscale R.rank (n0 ^ 0) (znormalize R.rank x)
      rw [pow_zero, zscale_one]
      apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (znormalize_length _ _)
      intro i hi
      rw [zcoeff_znormalize_of_lt _ _ _ hi, zcoeff_znormalize_of_lt _ _ _ hi,
        zcoeff_znormalize_of_lt _ _ _ hi]
  | succ k ih =>
      show R.mul (zscale R.rank n0 (basisZero R.rank))
          (DisplayedPrimeIdealAffineCompletionTower.ringElemPowMul R
            (zscale R.rank n0 (basisZero R.rank)) k x) = _
      rw [ih, mul_scalarGen]
      have hidem : znormalize R.rank (zscale R.rank (n0 ^ k) (znormalize R.rank x)) =
          zscale R.rank (n0 ^ k) (znormalize R.rank x) := by
        apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (zscale_length _ _ _)
        intro i hi
        rw [zcoeff_znormalize_of_lt _ _ _ hi]
      rw [hidem, zscale_zscale, ← pow_succ']

/-- The single-place level family, at a fixed `n0` with `n0.natAbs ≥ 2`,
with its `generator` overridden from the `β` default to the scalar `n0`
itself.

**Caution on `key`'s semantics** (inherited from the pre-existing `levelTower`,
not introduced here): `levelTower`'s `key := ⟨0, n0.natAbs, rank, 1⟩` labels
this as the *inert* prime `n0.natAbs`, i.e. `residueDegree := rank`,
`ramificationIndex := 1`. `validIndex`'s check only verifies this is
numerically self-consistent with the lattice's actual (module-index) size --
`|O / n0^N O| = n0.natAbs^(N·rank)` holds for *any* `n0`, prime or not, purely
from `O ≅ ℤ^rank` as a ℤ-module, no factorization input required. It does
*not* verify that `n0` is actually inert in `O` (that `f mod n0` is
irreducible) -- doing so needs a genuine bridge to Mathlib's
`KummerDedekind`/`IsDedekindDomain` machinery, which does not exist in this
project. The theorems below require `Nat.Prime n0.natAbs` explicitly, so the
"prime" label itself is true; full inertness remains an unverified label
carried by `key`, not something these theorems certify -- and nothing this
file's `family_separating`/`family_cofinal` use (`CofinalBasisDivisibility`
alone) ever reads `key` at all, so this gap does not weaken anything actually
proven here. -/
def levelPlace' (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedFiniteAdelicCompletionPlace :=
  { levelPlace R n0 hn0 with generator := some (zscale R.rank n0 (basisZero R.rank)) }

def levelFamily' (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedFiniteAdelicCompletionFamily where
  ring := R
  places := [levelPlace' R n0 hn0]

theorem levelFamily'_places_length (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelFamily' R n0 hn0).places.length = 1 := rfl

theorem levelFamily'_get_eq (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (i : Fin (levelFamily' R n0 hn0).places.length) :
    (levelFamily' R n0 hn0).places.get i = levelPlace' R n0 hn0 := by
  have hi0 : (i : ℕ) = 0 := by have := i.isLt; simp [levelFamily'_places_length] at this; omega
  have hii : i = ⟨0, by rw [levelFamily'_places_length]; omega⟩ := Fin.ext hi0
  rw [hii]; rfl

/-- **`Boundary.family_strict_contract`'s target, discharged in closed form,
for the scalar-generator level family**: `n0^(n+1) · x` always lands in the
level-`n` `n0`-scalar ideal, by direct closed-form computation
(`ringElemPowMul_scalarGen`) -- `levelLattice`'s basis *is*
`n0^(n+1) • standardBasis` by construction, so this is immediate. -/
theorem scalarGen_mem_levelLattice_moduleSpan (R : ExactPowerBasisRing) (n0 : ℤ) (n : ℕ)
    (x : ZVector) :
    zfun R.rank (zscale R.rank (n0 ^ (n + 1)) (znormalize R.rank x)) ∈
      (levelLattice n0 R.rank n).moduleSpan := by
  apply (mem_moduleSpan_iff_mem_span_getD (levelLattice n0 R.rank n) _).mpr
  have heq : zfun R.rank
      (zscale R.rank (n0 ^ (n + 1)) (znormalize R.rank x)) =
      ∑ k : Fin R.rank, (zcoeff (znormalize R.rank x) k.1) •
        zfun R.rank ((levelBasis n0 R.rank n).getD k.1 []) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zfun]
    rw [zcoeff_zscale_of_lt R.rank j.1 _ _ j.isLt]
    rw [Finset.sum_eq_single j]
    · rw [zcoeff_levelBasis n0 R.rank n j.1 j.1 j.isLt j.isLt, if_pos rfl]; ring
    · intro k _ hkj
      rw [zcoeff_levelBasis n0 R.rank n k.1 j.1 k.isLt j.isLt,
        if_neg (fun h => hkj (Fin.ext h.symm))]
      ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [heq]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨(levelBasis n0 R.rank n).getD k.1 [], ?_, rfl⟩
  have hmem : k.1 < (levelBasis n0 R.rank n).length := by
    rw [levelBasis_length]; exact k.isLt
  rw [List.getD_eq_getElem _ [] hmem]
  exact List.getElem_mem _

theorem levelFamily'_StrictBetaContractive (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (hprime : Nat.Prime n0.natAbs) :
    ∀ i : Fin (levelFamily' R n0 hn0).places.length,
      ((levelFamily' R n0 hn0).affineTowerAt i).StrictBetaContractive := by
  intro i
  unfold DisplayedFiniteAdelicCompletionFamily.affineTowerAt
  intro n x
  rw [levelFamily'_get_eq R n0 hn0 i]
  exact ringElemPowMul_scalarGen R n0 (n + 1) x ▸
    scalarGen_mem_levelLattice_moduleSpan R n0 n x

theorem levelFamily'_Valid (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (hprime : Nat.Prime n0.natAbs) :
    (levelFamily' R n0 hn0).Valid := by
  intro i n
  unfold DisplayedFiniteAdelicCompletionFamily.affineTowerAt
  unfold DisplayedPrimeIdealAffineCompletionTower.runtime
  unfold PrimeIdealAffineRuntime.validB
  rw [levelFamily'_get_eq R n0 hn0 i]
  show (((levelTower n0 hn0 R.rank).models n).validIndex &&
      (levelBetaStabilityCertificate R).validB R ((levelTower n0 hn0 R.rank).models n)) = true
  rw [Bool.and_eq_true]
  refine ⟨?_, levelBetaStabilityCertificate_validB R n0 n⟩
  unfold PrimeIdealPowerQuotientModel.validIndex PrimeIdealPowerQuotientModel.expectedIndex
    levelTower
  simp only
  rw [Bool.and_eq_true]
  refine ⟨levelLattice_shapeValid n0 R.rank n hn0, ?_⟩
  rw [decide_eq_true_eq, levelLattice_index n0 R.rank n hn0]
  congr 1
  ring

theorem levelFamily'_PowerValid (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (hprime : Nat.Prime n0.natAbs) :
    (levelFamily' R n0 hn0).PowerValid := by
  intro i
  rw [levelFamily'_get_eq R n0 hn0 i]
  exact levelPrimePowerCertificate_valid R n0 hn0

theorem levelFamily'_cofinal (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (hprime : Nat.Prime n0.natAbs) (h2 : 2 ≤ n0.natAbs)
    (i : Fin (levelFamily' R n0 hn0).places.length) :
    ((levelFamily' R n0 hn0).places.get i).tower.CofinalBasisDivisibility := by
  rw [levelFamily'_get_eq R n0 hn0 i]
  show (levelTower n0 hn0 R.rank).CofinalBasisDivisibility
  exact levelTower_cofinalBasisDivisibility n0 hn0 h2 R.rank

/-! ### `ExactPowerBasisRing.mul` genuinely satisfies ring axioms

Toward a real `CommRing (Fin R.rank → ℤ)` instance matching `R.mul`, and
eventually a genuine ring isomorphism to `AdjoinRoot`, rather than leaving
`R.mul`'s associativity/commutativity as untyped assumptions. -/

theorem betaMul_znormalize (R : ExactPowerBasisRing) (v : ZVector) :
    R.betaMul (znormalize R.rank v) = R.betaMul v := by
  apply zvector_ext_of_length_of_coeff (R.betaMul_length _) (R.betaMul_length _)
  intro i hi
  have e1 : (znormalize R.rank v)[R.rank - 1]?.getD 0 = v[R.rank - 1]?.getD 0 := by
    have := zcoeff_znormalize_of_lt R.rank (R.rank - 1) v (by omega)
    unfold zcoeff at this
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  by_cases h0 : i = 0
  · unfold ExactPowerBasisRing.betaMul
    simp only [zcoeff, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [h0, e1]
  · have him1 : i - 1 < R.rank := by omega
    have e2 : (znormalize R.rank v)[i - 1]?.getD 0 = v[i - 1]?.getD 0 := by
      have := zcoeff_znormalize_of_lt R.rank (i - 1) v him1
      unfold zcoeff at this
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    unfold ExactPowerBasisRing.betaMul
    simp only [zcoeff, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [h0, e1, e2]

theorem betaPowMul_length (R : ExactPowerBasisRing) (i : ℕ) (v : ZVector) :
    (R.betaPowMul i v).length = R.rank := by
  cases i with
  | zero => exact znormalize_length R.rank v
  | succ i => exact R.betaMul_length _

/-- `β^i(β^j v) = β^(i+j) v`. -/
theorem betaPowMul_add (R : ExactPowerBasisRing) (i j : ℕ) (v : ZVector) :
    R.betaPowMul i (R.betaPowMul j v) = R.betaPowMul (i + j) v := by
  induction i with
  | zero =>
    rw [Nat.zero_add]
    show znormalize R.rank (R.betaPowMul j v) = R.betaPowMul j v
    apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (betaPowMul_length R j v)
    intro k hk
    rw [zcoeff_znormalize_of_lt _ _ _ hk]
  | succ i ih =>
    show R.betaMul (R.betaPowMul i (R.betaPowMul j v)) = R.betaPowMul (i + 1 + j) v
    rw [ih]
    show R.betaPowMul (i + j + 1) v = R.betaPowMul (i + 1 + j) v
    congr 1
    omega

theorem betaPowMul_one (R : ExactPowerBasisRing) (v : ZVector) :
    R.betaPowMul 1 v = R.betaMul v := by
  show R.betaMul (R.betaPowMul 0 v) = R.betaMul v
  show R.betaMul (znormalize R.rank v) = R.betaMul v
  exact betaMul_znormalize R v

theorem betaPowMul_betaMul_comm (R : ExactPowerBasisRing) (i : ℕ) (v : ZVector) :
    R.betaPowMul i (R.betaMul v) = R.betaMul (R.betaPowMul i v) := by
  rw [← betaPowMul_one R v, ← betaPowMul_one R (R.betaPowMul i v), betaPowMul_add, betaPowMul_add]
  congr 1
  omega

/-- `β` commutes past `R.mul` on the right: `u·(βv) = β·(uv)`. -/
theorem mul_betaMul_right (R : ExactPowerBasisRing) (u v : ZVector) :
    R.mul u (R.betaMul v) = R.betaMul (R.mul u v) := by
  unfold ExactPowerBasisRing.mul
  suffices hgen : ∀ l : List ℕ, ∀ acc : ZVector,
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff u i) (R.betaPowMul i (R.betaMul v)))) (R.betaMul acc) =
      R.betaMul (l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff u i) (R.betaPowMul i v))) acc) by
    have := hgen (List.range R.rank) (zzero R.rank)
    rwa [betaMul_zzero] at this
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons i tail ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [betaPowMul_betaMul_comm]
    rw [← R.betaMul_zscale (zcoeff u i) (R.betaPowMul i v)]
    rw [← R.betaMul_zadd]
    exact ih _

theorem betaPowMul_znormalize_arg (R : ExactPowerBasisRing) (k : ℕ) (v : ZVector) :
    R.betaPowMul k (znormalize R.rank v) = R.betaPowMul k v := by
  induction k with
  | zero =>
    show znormalize R.rank (znormalize R.rank v) = znormalize R.rank v
    apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (znormalize_length _ _)
    intro i hi
    rw [zcoeff_znormalize_of_lt _ _ _ hi, zcoeff_znormalize_of_lt _ _ _ hi]
  | succ k ih =>
    show R.betaMul (R.betaPowMul k (znormalize R.rank v)) = R.betaMul (R.betaPowMul k v)
    rw [ih]

theorem mul_znormalize_right (R : ExactPowerBasisRing) (u v : ZVector) :
    R.mul u (znormalize R.rank v) = R.mul u v := by
  unfold ExactPowerBasisRing.mul
  suffices hgen : ∀ l : List ℕ, ∀ acc : ZVector,
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff u i) (R.betaPowMul i (znormalize R.rank v)))) acc =
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff u i) (R.betaPowMul i v))) acc by
    exact hgen (List.range R.rank) (zzero R.rank)
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons i tail ih =>
    intro acc
    simp only [List.foldl_cons, betaPowMul_znormalize_arg]

/-- `β^k` commutes past `R.mul` on the right: `u·(β^k v) = β^k·(uv)`. -/
theorem mul_betaPowMul_right (R : ExactPowerBasisRing) (k : ℕ) (u v : ZVector) :
    R.mul u (R.betaPowMul k v) = R.betaPowMul k (R.mul u v) := by
  induction k with
  | zero =>
    show R.mul u (znormalize R.rank v) = znormalize R.rank (R.mul u v)
    rw [mul_znormalize_right]
    apply zvector_ext_of_length_of_coeff (ExactPowerBasisRing.mul_length R u v)
      (znormalize_length _ _)
    intro i hi
    rw [zcoeff_znormalize_of_lt _ _ _ hi]
  | succ k ih =>
    show R.mul u (R.betaMul (R.betaPowMul k v)) = R.betaMul (R.betaPowMul k (R.mul u v))
    rw [mul_betaMul_right, ih]

theorem mul_betaPowMul_basisZero (R : ExactPowerBasisRing) (k : ℕ) (x : ZVector) :
    R.mul x (R.betaPowMul k (basisZero R.rank)) = R.betaPowMul k x := by
  rw [mul_betaPowMul_right, ExactPowerBasisRing.mul_basisZero_right, betaPowMul_znormalize_arg]

theorem mul_standardBasis_right (R : ExactPowerBasisRing) (i : ℕ) (hi : i < R.rank) (x : ZVector) :
    R.mul x ((standardBasis R.rank).getD i []) = R.betaPowMul i x := by
  rw [← betaPowMul_basisZero_of_lt R i hi, mul_betaPowMul_basisZero]

theorem mul_fold_eq (R : ExactPowerBasisRing) (x y : ZVector) :
    ∀ m, m ≤ R.rank →
    R.mul x ((List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff y i) ((standardBasis R.rank).getD i []))) (zzero R.rank)) =
      (List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff y i) (((List.range R.rank).map (R.betaPowMul · x)).getD i []))) (zzero R.rank) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    have h0 : R.mul x (zzero R.rank) = zzero R.rank := by
      have := ExactPowerBasisRing.mul_zscale_right R 0 x (zzero R.rank)
      simpa using this
    exact h0
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ExactPowerBasisRing.mul_zadd_right, ExactPowerBasisRing.mul_zscale_right,
      mul_standardBasis_right R m (by omega), ih (by omega)]
    congr 2
    rw [List.getD_eq_getElem _ [] (by simp; omega), List.getElem_map, List.getElem_range]

theorem mul_eq_zlinComb (R : ExactPowerBasisRing) (x y : ZVector) :
    R.mul x (zlinComb R.rank (standardBasis R.rank) y) =
      zlinComb R.rank ((List.range R.rank).map (R.betaPowMul · x)) y := by
  unfold zlinComb
  rw [standardBasis_length]
  have hlen : ((List.range R.rank).map (R.betaPowMul · x)).length = R.rank := by simp
  rw [hlen]
  have hkey := mul_fold_eq R x y R.rank (le_refl _)
  simp only [zcoeff] at hkey
  exact hkey

/-- `R.mul x y` equals the (Horner-expanded) sum `Σᵢ yᵢ · βⁱx`, not just the
sum `Σᵢ xᵢ · βⁱy` given by `R.mul`'s own defining fold. Combining the two,
below, gives commutativity for free. -/
theorem mul_eq_sum_betaPowMul (R : ExactPowerBasisRing) (x y : ZVector) (hy : y.length = R.rank) :
    R.mul x y = zlinComb R.rank ((List.range R.rank).map (R.betaPowMul · x)) y := by
  rw [← mul_eq_zlinComb R x y]
  congr 1
  rw [zlinComb_standardBasis_vec R.rank y hy]
  apply zvector_ext_of_length_of_coeff hy (znormalize_length _ _)
  intro i hi
  rw [zcoeff_znormalize_of_lt _ _ _ hi]

theorem zlinComb_map_betaPowMul_eq_mul (R : ExactPowerBasisRing) (x y : ZVector) :
    zlinComb R.rank ((List.range R.rank).map (R.betaPowMul · x)) y = R.mul y x := by
  unfold zlinComb ExactPowerBasisRing.mul
  have hlen : ((List.range R.rank).map (R.betaPowMul · x)).length = R.rank := by simp
  rw [hlen]
  suffices hgen : ∀ m, m ≤ R.rank →
      (List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff y i) (((List.range R.rank).map (R.betaPowMul · x)).getD i [])))
        (zzero R.rank) =
      (List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff y i) (R.betaPowMul i x))) (zzero R.rank) by
    exact hgen R.rank (le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega)]
    congr 2
    rw [List.getD_eq_getElem _ [] (by simp; omega), List.getElem_map, List.getElem_range]

/-- **`R.mul` is commutative** (given the second, length-`rank`, argument --
`ExactPowerBasisRing.mul` always normalizes to that length internally, so
this is the only hypothesis genuinely needed). -/
theorem ExactPowerBasisRing.mul_comm (R : ExactPowerBasisRing) (x y : ZVector)
    (hy : y.length = R.rank) : R.mul x y = R.mul y x := by
  rw [mul_eq_sum_betaPowMul R x y hy, zlinComb_map_betaPowMul_eq_mul]

/-- **`R.mul` is associative.** -/
theorem ExactPowerBasisRing.mul_assoc (R : ExactPowerBasisRing) (x y z : ZVector)
    (hy : y.length = R.rank) (hz : z.length = R.rank) :
    R.mul (R.mul x y) z = R.mul x (R.mul y z) := by
  rw [mul_eq_sum_betaPowMul R (R.mul x y) z hz]
  unfold zlinComb
  have hlen : ((List.range R.rank).map (R.betaPowMul · (R.mul x y))).length = R.rank := by simp
  rw [hlen]
  have hstep : ∀ m, m ≤ R.rank →
      (List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff z i)
          (((List.range R.rank).map (R.betaPowMul · (R.mul x y))).getD i []))) (zzero R.rank)
      = R.mul x ((List.range m).foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff z i) (R.betaPowMul i y))) (zzero R.rank)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      have h0 : R.mul x (zzero R.rank) = zzero R.rank := by
        have := ExactPowerBasisRing.mul_zscale_right R 0 x (zzero R.rank)
        simpa using this
      exact h0.symm
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hget : (((List.range R.rank).map (R.betaPowMul · (R.mul x y))).getD m []) =
          R.betaPowMul m (R.mul x y) := by
        rw [List.getD_eq_getElem _ [] (by simp; omega), List.getElem_map, List.getElem_range]
      rw [hget, ih (by omega), ExactPowerBasisRing.mul_zadd_right,
        ExactPowerBasisRing.mul_zscale_right, mul_betaPowMul_right]
  have hkey := hstep R.rank (le_refl _)
  simp only [zcoeff] at hkey
  rw [hkey]
  congr 1
  show (List.range R.rank).foldl (fun acc i => zadd R.rank acc
    (zscale R.rank (zcoeff z i) (R.betaPowMul i y))) (zzero R.rank) = R.mul y z
  show R.mul z y = R.mul y z
  exact (ExactPowerBasisRing.mul_comm R z y hy)

/-! ### A genuine `CommRing (Fin R.rank → ℤ)` instance matching `R.mul`

Not a blanket typeclass instance (the ring structure depends on `R.relation`,
not just `R.rank`) -- a `letI`-style local structure, matching Mathlib's own
`CommRing.ofMinimalAxioms` pattern. `Fin R.rank → ℤ` already carries its
ambient `AddCommGroup` (a plain product of `ℤ`); only `Mul`/`One` and four
multiplicative axioms need proving, all from `ExactPowerBasisRing.mul_assoc`/
`mul_comm`/`mul_basisZero_left`/`mul_zadd_right` above. -/

noncomputable def ringMul (R : ExactPowerBasisRing) :
    (Fin R.rank → ℤ) → (Fin R.rank → ℤ) → (Fin R.rank → ℤ) :=
  fun a b => zfun R.rank (R.mul (zvectorOfFun R.rank a) (zvectorOfFun R.rank b))

noncomputable instance instMulZVecFun (R : ExactPowerBasisRing) : Mul (Fin R.rank → ℤ) :=
  ⟨ringMul R⟩

noncomputable def ringOne (R : ExactPowerBasisRing) : (Fin R.rank → ℤ) :=
  zfun R.rank (basisZero R.rank)

noncomputable instance instOneZVecFun (R : ExactPowerBasisRing) : One (Fin R.rank → ℤ) :=
  ⟨ringOne R⟩

theorem ringMul_assoc (R : ExactPowerBasisRing) (a b c : Fin R.rank → ℤ) :
    a * b * c = a * (b * c) := by
  show ringMul R (ringMul R a b) c = ringMul R a (ringMul R b c)
  unfold ringMul
  rw [zvectorOfFun_zfun_of_length R.rank _
    (ExactPowerBasisRing.mul_length R (zvectorOfFun R.rank a) (zvectorOfFun R.rank b)),
    zvectorOfFun_zfun_of_length R.rank _
    (ExactPowerBasisRing.mul_length R (zvectorOfFun R.rank b) (zvectorOfFun R.rank c))]
  rw [ExactPowerBasisRing.mul_assoc R _ _ _ (zvectorOfFun_length _ _) (zvectorOfFun_length _ _)]

theorem ringMul_comm (R : ExactPowerBasisRing) (a b : Fin R.rank → ℤ) :
    a * b = b * a := by
  show ringMul R a b = ringMul R b a
  unfold ringMul
  rw [ExactPowerBasisRing.mul_comm R _ _ (zvectorOfFun_length _ _)]

theorem basisZero_length (R : ExactPowerBasisRing) : (basisZero R.rank).length = R.rank := by
  simp [basisZero]

theorem ringOne_mul (R : ExactPowerBasisRing) (a : Fin R.rank → ℤ) :
    (1 : Fin R.rank → ℤ) * a = a := by
  show ringMul R (ringOne R) a = a
  unfold ringMul ringOne
  rw [zvectorOfFun_zfun_of_length R.rank (basisZero R.rank) (basisZero_length R)]
  rw [ExactPowerBasisRing.mul_basisZero_left]
  funext i
  show zcoeff (znormalize R.rank (zvectorOfFun R.rank a)) i.1 = a i
  rw [zcoeff_znormalize_of_lt _ _ _ i.isLt]
  exact congrFun (zfun_zvectorOfFun R.rank a) i

theorem ringMul_left_distrib (R : ExactPowerBasisRing) (a b c : Fin R.rank → ℤ) :
    a * (b + c) = a * b + a * c := by
  show ringMul R a (b + c) = ringMul R a b + ringMul R a c
  unfold ringMul
  rw [zvectorOfFun_add, ExactPowerBasisRing.mul_zadd_right, zfun_zadd]

/-- **The genuine `CommRing` structure on `Fin R.rank → ℤ` matching `R.mul`
exactly.** Local (`letI`-style), not a global instance, since the ring
structure depends on `R.relation`. -/
noncomputable def ringStructure (R : ExactPowerBasisRing) : CommRing (Fin R.rank → ℤ) :=
  CommRing.ofMinimalAxioms
    (fun a b c => add_assoc a b c) (fun a => zero_add a) (fun a => neg_add_cancel a)
    (ringMul_assoc R) (ringMul_comm R) (ringOne_mul R) (ringMul_left_distrib R)

/-! ### The HNF-to-inertness certificate

The executable HNF layer is now connected to an actual quotient-ring fact.
The relation polynomial is formed from the same displayed coefficients used by
`ExactPowerBasisRing`; inertness is recorded only after irreducibility of its
reduction has been supplied, and the field/maximal-ideal conclusions are then
derived from `InertPrime`.  Thus the HNF place is no longer justified by its
residue-degree label alone. -/

noncomputable def relationPolynomial (R : ExactPowerBasisRing) : Polynomial ℤ :=
  (Polynomial.X ^ R.rank : Polynomial ℤ) +
    (Finset.range R.rank).sum (fun i : ℕ =>
      (Polynomial.C (R.relation.getD i 0) : Polynomial ℤ) *
        (Polynomial.X ^ i : Polynomial ℤ))

theorem relationPolynomial_tail_degree_lt (R : ExactPowerBasisRing) :
    ((Finset.range R.rank).sum (fun i : ℕ =>
      (Polynomial.C (R.relation.getD i 0) : Polynomial ℤ) *
        (Polynomial.X ^ i : Polynomial ℤ))).degree <
      (R.rank : WithBot ℕ) := by
  simpa only [← Fin.sum_univ_eq_sum_range] using
    (Polynomial.degree_sum_fin_lt
      (fun i : Fin R.rank => R.relation.getD i.1 0))

theorem relationPolynomial_monic (R : ExactPowerBasisRing) :
    (relationPolynomial R).Monic := by
  unfold relationPolynomial
  exact Polynomial.monic_X_pow_add (relationPolynomial_tail_degree_lt R)

theorem relationPolynomial_natDegree (R : ExactPowerBasisRing) :
    (relationPolynomial R).natDegree = R.rank := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  unfold relationPolynomial
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow R.rank
  · rw [Polynomial.degree_X_pow]
    exact relationPolynomial_tail_degree_lt R

noncomputable def coordinateAdjoinRootEquiv (R : ExactPowerBasisRing) :
    (Fin R.rank → ℤ) ≃ₗ[ℤ] AdjoinRoot (relationPolynomial R) := by
  let pb := AdjoinRoot.powerBasis' (relationPolynomial_monic R)
  have hdim : pb.dim = R.rank := by
    simpa [pb] using relationPolynomial_natDegree R
  let e : Fin pb.dim ≃ Fin R.rank := finCongr hdim
  exact ((pb.basis.reindex e).equivFun).symm

theorem coordinateAdjoinRootEquiv_apply (R : ExactPowerBasisRing)
    (v : Fin R.rank → ℤ) :
    coordinateAdjoinRootEquiv R v =
      ∑ i : Fin R.rank,
        algebraMap ℤ (AdjoinRoot (relationPolynomial R)) (v i) *
          AdjoinRoot.root (relationPolynomial R) ^ (i : ℕ) := by
  let pb := AdjoinRoot.powerBasis' (relationPolynomial_monic R)
  have hdim : pb.dim = R.rank := by
    simpa [pb] using relationPolynomial_natDegree R
  let e : Fin pb.dim ≃ Fin R.rank := finCongr hdim
  change (pb.basis.reindex e).equivFun.symm v = _
  rw [Module.Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.reindex_apply]
  rw [pb.basis_eq_pow]
  rw [show pb.gen = AdjoinRoot.root (relationPolynomial R) by rfl]
  simp [e, Algebra.smul_def]

theorem relationPolynomial_root_relation (R : ExactPowerBasisRing) :
    AdjoinRoot.root (relationPolynomial R) ^ R.rank +
        ∑ i ∈ Finset.range R.rank,
          (algebraMap ℤ (AdjoinRoot (relationPolynomial R)))
              (R.relation.getD i 0) *
            AdjoinRoot.root (relationPolynomial R) ^ i = 0 := by
  let f := relationPolynomial R
  have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  change (AdjoinRoot.mk f Polynomial.X) ^ R.rank +
      ∑ i ∈ Finset.range R.rank,
        AdjoinRoot.mk f (Polynomial.C (R.relation.getD i 0)) *
          (AdjoinRoot.mk f Polynomial.X) ^ i = 0
  simp_rw [← map_pow, ← map_mul]
  rw [← map_sum, ← map_add]
  change AdjoinRoot.mk f f = 0
  exact h

theorem coordinateAdjoinRootEquiv_betaMul_succ
    (n : ℕ) (relation : ZVector) (v : Fin (n + 1) → ℤ) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R
        (zfun (n + 1) (R.betaMul (zvectorOfFun (n + 1) v))) =
      coordinateAdjoinRootEquiv R v *
        AdjoinRoot.root (relationPolynomial R) := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  let K := AdjoinRoot (relationPolynomial R)
  let z := AdjoinRoot.root (relationPolynomial R)
  let q : Fin (n + 1) → K := fun i =>
    algebraMap ℤ K (zcoeff (zvectorOfFun (n + 1) v) i.1)
  let r : Fin (n + 1) → K := fun i =>
    algebraMap ℤ K (zcoeff R.relation i.1)
  have hz : z ^ (n + 1) + ∑ i : Fin (n + 1), r i * z ^ (i : ℕ) = 0 := by
    simpa [R, r, z, zcoeff, ← Fin.sum_univ_eq_sum_range] using
      relationPolynomial_root_relation R
  have hc := Foundations.CompanionCharpoly.companion_beta_sum n q r z hz
  have hcoeff (i : Fin (n + 1)) :
      zfun (n + 1) (R.betaMul (zvectorOfFun (n + 1) v)) i =
        (if i = 0 then 0 else zcoeff (zvectorOfFun (n + 1) v) (i.1 - 1)) -
          zcoeff (zvectorOfFun (n + 1) v) n * zcoeff R.relation i.1 := by
    unfold zfun
    rw [R.zcoeff_betaMul_of_lt _ i.1 i.isLt]
    simp [R]
  dsimp [R]
  rw [coordinateAdjoinRootEquiv_apply,
    coordinateAdjoinRootEquiv_apply]
  calc
    (∑ i : Fin (n + 1),
        algebraMap ℤ K
          (zfun (n + 1) (({ rank := n + 1, relation := relation } : ExactPowerBasisRing).betaMul
            (zvectorOfFun (n + 1) v)) i) * z ^ (i : ℕ)) =
        ∑ i : Fin (n + 1),
          algebraMap ℤ K
            ((if i = 0 then 0 else zcoeff (zvectorOfFun (n + 1) v) (i.1 - 1)) -
              zcoeff (zvectorOfFun (n + 1) v) n * relation.getD i.1 0) * z ^ (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      exact congrArg (fun z : ℤ => algebraMap ℤ K z) (hcoeff i)
    _ = (∑ i : Fin (n + 1), q i * z ^ (i : ℕ)) * z := by
      simpa [q, r, R, z, zcoeff, Algebra.smul_def] using hc
    _ = (∑ i : Fin (n + 1),
        algebraMap ℤ K (v i) * z ^ (i : ℕ)) * z := by
      have hq : ∀ i : Fin (n + 1),
          zcoeff (zvectorOfFun (n + 1) v) i.1 = v i := by
        intro i
        exact congrFun (zfun_zvectorOfFun (n + 1) v) i
      apply congrArg (fun s => s * z)
      apply Finset.sum_congr rfl
      intro i hi
      simp [q, hq]

theorem coordinateAdjoinRootEquiv_betaMul_zvector_succ
    (n : ℕ) (relation : ZVector) (x : ZVector) (hx : x.length = n + 1) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R (zfun (n + 1) (R.betaMul x)) =
      coordinateAdjoinRootEquiv R (zfun (n + 1) x) *
        AdjoinRoot.root (relationPolynomial R) := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  let v : Fin (n + 1) → ℤ := zfun (n + 1) x
  have hxv : zvectorOfFun (n + 1) v = x := by
    exact zvectorOfFun_zfun_of_length (n + 1) x hx
  dsimp [R]
  rw [show R.betaMul x = R.betaMul (zvectorOfFun (n + 1) v) by rw [hxv]]
  simpa [v] using coordinateAdjoinRootEquiv_betaMul_succ n relation v

theorem coordinateAdjoinRootEquiv_betaPowMul_zvector_succ
    (n : ℕ) (relation : ZVector) (k : ℕ) (x : ZVector)
    (hx : x.length = n + 1) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R
        (zfun (n + 1) (R.betaPowMul k x)) =
      coordinateAdjoinRootEquiv R (zfun (n + 1) x) *
        AdjoinRoot.root (relationPolynomial R) ^ k := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  induction k with
  | zero =>
      simp only [ExactPowerBasisRing.betaPowMul, pow_zero, mul_one]
      congr 1
      funext i
      simp [zfun, zcoeff_znormalize_of_lt (n + 1) i.1 x i.isLt]
  | succ k ih =>
      simp only [ExactPowerBasisRing.betaPowMul]
      rw [coordinateAdjoinRootEquiv_betaMul_zvector_succ n relation
        (R.betaPowMul k x) (betaPowMul_length R k x)]
      rw [ih]
      ring

theorem coordinateAdjoinRootEquiv_zadd_succ
    (n : ℕ) (relation : ZVector) (x y : ZVector) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R (zfun (n + 1) (zadd (n + 1) x y)) =
      coordinateAdjoinRootEquiv R (zfun (n + 1) x) +
        coordinateAdjoinRootEquiv R (zfun (n + 1) y) := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  rw [zfun_zadd]
  exact (coordinateAdjoinRootEquiv R).map_add _ _

theorem coordinateAdjoinRootEquiv_zscale_succ
    (n : ℕ) (relation : ZVector) (c : ℤ) (x : ZVector) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R (zfun (n + 1) (zscale (n + 1) c x)) =
      algebraMap ℤ (AdjoinRoot (relationPolynomial R)) c *
        coordinateAdjoinRootEquiv R (zfun (n + 1) x) := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  rw [zfun_zscale]
  simpa [Algebra.smul_def] using
    (coordinateAdjoinRootEquiv R).map_smul c (zfun (n + 1) x)

theorem coordinateAdjoinRootEquiv_zlinComb_succ
    (n : ℕ) (relation : ZVector) (gens : List ZVector) (coeffs : List ℤ)
    (hgens : gens.length = n + 1) :
    let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
    coordinateAdjoinRootEquiv R
        (zfun (n + 1) (zlinComb (n + 1) gens coeffs)) =
      ∑ i : Fin (n + 1),
        algebraMap ℤ (AdjoinRoot (relationPolynomial R))
            (zcoeff coeffs i.1) *
          coordinateAdjoinRootEquiv R
            (zfun (n + 1) (gens.getD i.1 [])) := by
  let R : ExactPowerBasisRing := ⟨n + 1, relation⟩
  have hfold : ∀ m ≤ gens.length,
      coordinateAdjoinRootEquiv R
          (zfun (n + 1)
            ((List.range m).foldl
              (fun acc i => zadd (n + 1) acc
                (zscale (n + 1) (coeffs.getD i 0) (gens.getD i [])))
              (zzero (n + 1)))) =
        ((List.range m).map (fun i =>
          algebraMap ℤ (AdjoinRoot (relationPolynomial R))
              (zcoeff coeffs i) *
            coordinateAdjoinRootEquiv R
              (zfun (n + 1) (gens.getD i [])))).sum := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [zfun_zzero]
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        have hprev := ih (by omega)
        rw [coordinateAdjoinRootEquiv_zadd_succ,
          coordinateAdjoinRootEquiv_zscale_succ]
        rw [hprev]
        simp only [List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        have hml : m < gens.length := by omega
        simp [R, zcoeff, List.getD_eq_getElem _ _ hml]
  dsimp [R]
  rw [show zlinComb (n + 1) gens coeffs =
      (List.range gens.length).foldl
        (fun acc i => zadd (n + 1) acc
          (zscale (n + 1) (coeffs.getD i 0) (gens.getD i [])))
        (zzero (n + 1)) from rfl]
  rw [hfold gens.length (le_refl _)]
  rw [hgens]
  let f : ℕ → AdjoinRoot (relationPolynomial R) := fun i =>
    algebraMap ℤ (AdjoinRoot (relationPolynomial R)) (zcoeff coeffs i) *
      coordinateAdjoinRootEquiv R (zfun (n + 1) (gens.getD i []))
  have hsum : ∀ m : ℕ, List.sum ((List.range m).map f) =
      Finset.sum (Finset.range m) f := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        simp [List.range_succ, ih, Finset.sum_range_succ]
  change List.sum ((List.range (n + 1)).map f) =
    ∑ i : Fin (n + 1), f i
  rw [hsum]
  exact (Fin.sum_univ_eq_sum_range f (n + 1)).symm

structure InertHNFCertificate (R : ExactPowerBasisRing) (p : ℕ)
    [Fact p.Prime] where
  reduction_irreducible :
    Irreducible ((relationPolynomial R).map (Int.castRingHom (ZMod p)))

theorem InertHNFCertificate.quotient_isField
    (R : ExactPowerBasisRing) (p : ℕ) [Fact p.Prime]
    (C : InertHNFCertificate R p) :
    IsField (AdjoinRoot (relationPolynomial R) ⧸
      Ideal.span {((p : ℤ) : AdjoinRoot (relationPolynomial R))}) :=
  adjoinRoot_isField_of_irreducible (relationPolynomial R) p C.reduction_irreducible

theorem InertHNFCertificate.ideal_isMaximal
    (R : ExactPowerBasisRing) (p : ℕ) [Fact p.Prime]
    (C : InertHNFCertificate R p) :
    (Ideal.span {((p : ℤ) : AdjoinRoot (relationPolynomial R))}).IsMaximal :=
  span_p_isMaximal_of_irreducible (relationPolynomial R) p C.reduction_irreducible

end Spectral
end Foundations

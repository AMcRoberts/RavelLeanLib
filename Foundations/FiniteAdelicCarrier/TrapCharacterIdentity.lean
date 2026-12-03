import Foundations.FiniteAdelicCarrier.FourierProjection
import Foundations.Substitutions.Dynamics.TrapCharge
import Foundations.Substitutions.Dynamics.PisotExteriorExclusion
import Foundations.FiniteAdelicCarrier.JetCarry

/-!
# The character identity of a trap

For any substitution (any number of letters, no unit or irreducibility assumption) and any state
`o = (x, y, u)` of a trap `T` with an integral lift `u = Σ ℓ_a D₀_a`, two tiles of `σᵐ(x)` (at `0`) and `σᵐ(y)`
(at `Mᵐ D₀`) with the same letter at the same lattice vertex start at the same point; they overlap, so by
`descendant` that coincidence is in `T`, which is impossible. Hence the coincidence count is `0`, and for every
modulus `N` larger than the vertex differences the exact character projection gives

  `Σ_k ftr (k/N) σᵐ(x) a · conj (ftr (k/N) σᵐ(y) a) · e(−(k/N) · Mᵐ D₀) = 0`   (`trap_character_identity`),

where by `ftr_iter` the word sums are the cocycle products `B(κ) ⋯ B(M^{T(m−1)}κ)`. The `k = 0` term is the
diagonal `(Mᵐ)_{ax} (Mᵐ)_{ay}`, so the nontrivial characters must cancel it exactly.
-/

namespace Foundations.FiniteAdelicCarrier.Fourier

universe u

open PisotSpec PisotSpec.Subst Matrix Polynomial

variable {n : ℕ} (σ : Subst n)

theorem length_mulVec_pow {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (m : ℕ) (D : Fin n → ℤ) :
    ∑ a, ℓ a * (((σ.mat ^ m) *ᵥ D) a : ℝ) = β ^ m * ∑ a, ℓ a * (D a : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, length_mulVec hℓ, ih, pow_succ]; ring

theorem pos_eq_ab_sum (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) :
    pos ℓ w i = ∑ a, ℓ a * (ab (w.take i) a : ℝ) := pos_eq_ab ℓ w i

/-- **The character identity of a trap.** -/
theorem trap_character_identity {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hnc : ∀ o ∈ T, ¬ coincident o)
    (o : Overlap n) (ho : o ∈ T) (D₀ : Fin n → ℤ) (hD : o.2.2 = ∑ a, ℓ a * (D₀ a : ℝ))
    (m N : ℕ) (hN : 0 < N)
    (hbig : ∀ (i : Fin (σ.iter m o.1).length) (j : Fin (σ.iter m o.2.1).length) (c : Fin n),
      |(ab ((σ.iter m o.1).take i) - ab ((σ.iter m o.2.1).take j) - (σ.mat ^ m) *ᵥ D₀) c| < N)
    (a : Fin n) :
    ∑ k : Fin n → Fin N, ftr (freq N k) (σ.iter m o.1) a *
        (starRingEnd ℂ) (ftr (freq N k) (σ.iter m o.2.1) a) * ex (-pair (freq N k) ((σ.mat ^ m) *ᵥ D₀)) = 0 := by
  classical
  rw [← projection N hN]
  -- the filtered set is empty
  have hempty : ((Finset.univ : Finset (Fin (σ.iter m o.1).length × Fin (σ.iter m o.2.1).length)).filter fun ij =>
      (σ.iter m o.1)[ij.1] = a ∧ (σ.iter m o.2.1)[ij.2] = a ∧
        ∀ c, (N : ℤ) ∣ (ab ((σ.iter m o.1).take ij.1) - ab ((σ.iter m o.2.1).take ij.2) - (σ.mat ^ m) *ᵥ D₀) c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ - ⟨hi, hj, hdiv⟩
    -- the vertex difference vanishes
    have hzero : ∀ c, (ab ((σ.iter m o.1).take i) - ab ((σ.iter m o.2.1).take j) - (σ.mat ^ m) *ᵥ D₀) c = 0 := by
      intro c
      obtain ⟨q, hq⟩ := hdiv c
      have hb := hbig i j c
      rw [hq] at hb ⊢
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      rw [abs_mul, abs_of_pos hN'] at hb
      have : |q| < 1 := by
        by_contra h
        push Not at h
        nlinarith [abs_nonneg q]
      have : q = 0 := abs_lt.mp this |>.elim (fun h1 h2 => by omega)
      simp [this]
    -- so the offset of the descendant pair is 0
    have hoff : β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) j - pos ℓ (σ.iter m o.1) i = 0 := by
      rw [pos_eq_ab_sum, pos_eq_ab_sum, hD, ← length_mulVec_pow σ hℓ m D₀]
      have : ∀ c, (ab ((σ.iter m o.1).take i) c : ℝ) = (ab ((σ.iter m o.2.1).take j) c : ℝ) +
          (((σ.mat ^ m) *ᵥ D₀) c : ℝ) := by
        intro c
        have := hzero c
        simp only [Pi.sub_apply] at this
        exact_mod_cast (by linarith : (ab ((σ.iter m o.1).take i) c) =
          ab ((σ.iter m o.2.1).take j) c + ((σ.mat ^ m) *ᵥ D₀) c)
      simp_rw [this, mul_add, Finset.sum_add_distrib]
      ring
    have hov : IsOverlap ℓ ((σ.iter m o.1)[(i : ℕ)], (σ.iter m o.2.1)[(j : ℕ)],
        β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) j - pos ℓ (σ.iter m o.1) i) := by
      rw [hoff]; exact ⟨hℓ.1 _, by simpa using hℓ.1 _⟩
    obtain ⟨hmem, -⟩ := σ.descendant hℓ hβ T hT (fun _ => 0) 0 (by intros; simp) o ho m i j i.2 j.2 hov
    apply hnc _ hmem
    refine ⟨?_, hoff⟩
    simp only [Fin.getElem_fin] at hi hj
    exact hi.trans hj.symm
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- The same identity through the cocycle: the word sums at level `m` are cocycle products, and the phase is
`e(−(M^{Tm} κ) · D₀)`. -/
theorem trap_character_identity_cocycle {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hnc : ∀ o ∈ T, ¬ coincident o)
    (o : Overlap n) (ho : o ∈ T) (D₀ : Fin n → ℤ) (hD : o.2.2 = ∑ a, ℓ a * (D₀ a : ℝ))
    (m N : ℕ) (hN : 0 < N)
    (hbig : ∀ (i : Fin (σ.iter m o.1).length) (j : Fin (σ.iter m o.2.1).length) (c : Fin n),
      |(ab ((σ.iter m o.1).take i) - ab ((σ.iter m o.2.1).take j) - (σ.mat ^ m) *ᵥ D₀) c| < N)
    (a : Fin n) :
    ∑ k : Fin n → Fin N, (fprod σ (freq N k) m *ᵥ Pi.single o.1 1) a *
        (starRingEnd ℂ) ((fprod σ (freq N k) m *ᵥ Pi.single o.2.1 1) a) *
        ex (-pair (freq N k) ((σ.mat ^ m) *ᵥ D₀)) = 0 := by
  have h := trap_character_identity σ hℓ hβ T hT hnc o ho D₀ hD m N hN hbig a
  simp_rw [ftr_iter] at h
  exact h

open Foundations.FiniteAdelicCarrier.Executable

private theorem markedReturnPolynomial_eq_zero {E : Type*} (weight : E → ℤ)
    (xs : List E) (hz : ∀ e ∈ xs, weight e = 0) : markedReturnPolynomial weight xs = 0 := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
      simp [markedReturnPolynomial, hz e (List.mem_cons_self ..), ih
        (fun f hf => hz f (List.mem_cons_of_mem _ hf))]

/-- Every realized finite trap supplies a nonzero primitive occurrence
period, with explicit exchange multipliers at all stages. Padding the
marked block by the unmarked return changes the multipliers while
preserving the normalized value and the native indexed walks. -/
theorem native_trap_marked_period_tower {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) :
    ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
      ∃ (u v : List (Overlap n × (ℕ × ℕ))) (weight : Overlap n × (ℕ × ℕ) → ℤ),
        0 < v.length ∧ (1 - β ^ v.length ≠ 0) ∧ (∀ (pad : Bool) (m : ℕ),
          let a := if pad then u ++ v else u
          let words := returnSwapTower (a ++ v) (v ++ a) m
          let diff := markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2
          let factor := (-1) ^ m * returnSwapFactor (a.length + v.length) m
          σ.IndexedOverlapWalk β ℓ o words.1 o ∧
          σ.IndexedOverlapWalk β ℓ o words.2 o ∧
          diff = factor * (1 - Polynomial.X ^ v.length) ∧
          diff.eval₂ (Int.castRingHom ℝ) β / factor.eval₂ (Int.castRingHom ℝ) β =
            1 - β ^ v.length ∧
          ∀ (A : Type) [CommRing A] (I : Ideal A) (b : A),
            b ^ (a.length + v.length) - 1 ∈ I →
              diff.eval₂ (Int.castRingHom A) b ∈ I ^ m) ∧
          ∀ (A : Type u) [CommRing A] [IsDomain A] (b : A) (q : ℕ),
            q.Prime → 2 < q → v.length < q → orderOf b = q → ∃ pad : Bool, ∀ m : ℕ,
              let a := if pad then u ++ v else u
              let words := returnSwapTower (a ++ v) (v ++ a) m
              (markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2).eval₂
                (Int.castRingHom A) b ≠ 0 := by
  classical
  obtain ⟨o, ho, hreach, _, e, f, hef, xs, ys, hx, hy, hxs, hys⟩ :=
    σ.exists_distinct_indexed_first_returns hβ hℓ hT hs
  let weight : Overlap n × (ℕ × ℕ) → ℤ := fun a => if a = (o, e) then 1 else 0
  have hz (as : List (Overlap n × (ℕ × ℕ))) (h : ∀ a ∈ as, a.1 ≠ o) :
      markedReturnPolynomial weight as = 0 :=
    markedReturnPolynomial_eq_zero weight as fun a ha => if_neg
      (fun htag => h a ha (congrArg Prod.fst htag))
  have h₁ : markedReturnPolynomial weight ((o, e) :: xs) = 1 := by
    simp [markedReturnPolynomial, weight, hz xs hxs]
  have h₂ : markedReturnPolynomial weight ((o, f) :: ys) = 0 := by
    simp [markedReturnPolynomial, weight, hz ys hys, Ne.symm hef]
  have hlen : 0 < ((o, f) :: ys).length := by simp
  have hprimitive := (sub_neg.mpr (one_lt_pow₀ hβ hlen.ne')).ne
  let v := (o, f) :: ys
  let u := (o, e) :: xs
  have hvpos : 0 < v.length := hlen
  refine ⟨o, ho, hreach, u, v, weight, hvpos, hprimitive, ?_, ?_⟩
  · intro pad m
    let a := if pad then (o, e) :: xs ++ v else (o, e) :: xs
    have ha : σ.IndexedOverlapWalk β ℓ o a o := by
      cases pad
      · exact hx
      · exact hx.append σ hy
    have hpa : markedReturnPolynomial weight a = 1 := by
      cases pad
      · exact h₁
      · change markedReturnPolynomial weight (((o, e) :: xs) ++ v) = 1
        rw [markedReturnPolynomial_append, show markedReturnPolynomial weight v = 0 from h₂, h₁,
          mul_zero, add_zero]
    change
      let words := returnSwapTower (a ++ v) (v ++ a) m
      let diff := markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2
      let factor := (-1) ^ m * returnSwapFactor (a.length + v.length) m
      σ.IndexedOverlapWalk β ℓ o words.1 o ∧ σ.IndexedOverlapWalk β ℓ o words.2 o ∧
        diff = factor * (1 - Polynomial.X ^ v.length) ∧
        diff.eval₂ (Int.castRingHom ℝ) β / factor.eval₂ (Int.castRingHom ℝ) β = 1 - β ^ v.length ∧
        ∀ (A : Type) [CommRing A] (I : Ideal A) (b : A),
          b ^ (a.length + v.length) - 1 ∈ I → diff.eval₂ (Int.castRingHom A) b ∈ I ^ m
    have hw : ∀ k : ℕ,
        let words := returnSwapTower (a ++ v) (v ++ a) k
        σ.IndexedOverlapWalk β ℓ o words.1 o ∧ σ.IndexedOverlapWalk β ℓ o words.2 o := by
      intro k
      induction k with
      | zero => exact ⟨ha.append σ hy, hy.append σ ha⟩
      | succ k ih => exact ⟨ih.1.append σ ih.2, ih.2.append σ ih.1⟩
    dsimp only
    have hid := markedReturnPolynomial_firstReturn_exchange _ _ _ hpa h₂ m
    dsimp only at hid
    refine ⟨(hw m).1, (hw m).2, hid, ?_, ?_⟩
    · have hfactor : ((-1) ^ m * returnSwapFactor (a.length + v.length) m).eval₂ (Int.castRingHom ℝ) β ≠ 0 := by
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (returnSwapFactor_eval_pos _ hβ _ (by omega : 0 < a.length + v.length) _).ne'
      rw [hid, Polynomial.eval₂_mul, mul_comm, mul_div_cancel_right₀ _ hfactor]
      simp [v]
    · intro A _ I b hb
      rw [hid, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
      exact (I ^ m).mul_mem_right _ ((I ^ m).mul_mem_left _
        (returnSwapFactor_eval_mem_pow I b _ hb m))
  · intro A _ _ b q hq htwo hlarge horder
    have hr : ¬ q ∣ v.length := fun h => (not_le_of_gt hlarge) (Nat.le_of_dvd hvpos h)
    have hprimitive : 1 - b ^ v.length ≠ 0 := by
      intro h
      apply hr
      rw [← horder, orderOf_dvd_iff_pow_eq_one]
      exact (sub_eq_zero.mp h).symm
    have no_two : ¬ q ∣ 2 := fun h => (not_le_of_gt htwo) (Nat.le_of_dvd (by decide) h)
    have proof_for (a : List (Overlap n × (ℕ × ℕ))) (ha : markedReturnPolynomial weight a = 1)
        (hd : ¬ q ∣ a.length + v.length) (m : ℕ) :
        let words := returnSwapTower (a ++ v) (v ++ a) m
        (markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2).eval₂
          (Int.castRingHom A) b ≠ 0 := by
      have hf : (returnSwapFactor (a.length + v.length) m).eval₂ (Int.castRingHom A) b ≠ 0 := by
        intro hz
        have hp := returnSwapFactor_pow_eq_one_of_eval_zero b (a.length + v.length) m hz
        have hdiv : q ∣ 2 ^ m * (a.length + v.length) := by
          rwa [← horder, orderOf_dvd_iff_pow_eq_one]
        exact ((hq.dvd_mul.mp hdiv).elim (fun h => no_two (hq.dvd_of_dvd_pow h)) hd)
      dsimp only
      rw [markedReturnPolynomial_firstReturn_exchange weight a v ha h₂ m]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
        Polynomial.eval₂_one, Polynomial.eval₂_sub, Polynomial.eval₂_X]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hf) hprimitive
    by_cases hd : q ∣ u.length + v.length
    · have huv : markedReturnPolynomial weight (u ++ v) = 1 := by
        rw [markedReturnPolynomial_append, show markedReturnPolynomial weight v = 0 from h₂,
          mul_zero, add_zero]
        exact h₁
      have hpad : ¬ q ∣ (u ++ v).length + v.length := by
        intro h
        have hsub := Nat.dvd_sub h hd
        rw [List.length_append, Nat.add_sub_cancel_left] at hsub
        exact hr hsub
      exact ⟨true, proof_for (u ++ v) huv hpad⟩
    · exact ⟨false, proof_for u h₁ hd⟩

private theorem prefixTranslation_append {A E : Type*} [CommRing A]
    (b : A) (digit : E → A) (u v : List E) :
    prefixTranslation b digit (u ++ v) =
      b ^ v.length * prefixTranslation b digit u + prefixTranslation b digit v := by
  induction u with
  | nil => simp [prefixTranslation]
  | cons a u ih =>
      simp only [List.cons_append, prefixTranslation, List.length_append, ih, pow_add]
      ring

/-- The native prefix displacement has the same integral exchange
factor as the return tower. This applies to either sheet's actual digits. -/
theorem prefixTranslation_swapTower {A E : Type*} [CommRing A]
    (b : A) (digit : E → A) (u v : List E) (hlen : u.length = v.length) (m : ℕ) :
    let w := returnSwapTower u v m
    prefixTranslation b digit w.1 - prefixTranslation b digit w.2 =
      (returnSwapFactor u.length m).eval₂ (Int.castRingHom A) b *
        (prefixTranslation b digit u - prefixTranslation b digit v) := by
  have lengths (k : ℕ) := (markedReturnPolynomial_swapTower (fun _ : E => 0) u v hlen k)
  induction m with
  | zero => simp [returnSwapTower, returnSwapFactor]
  | succ m ih =>
      let w := returnSwapTower u v m
      have h₁ : w.1.length = 2 ^ m * u.length := (lengths m).1
      have h₂ : w.2.length = 2 ^ m * u.length := (lengths m).2.1
      change prefixTranslation b digit (w.1 ++ w.2) - prefixTranslation b digit (w.2 ++ w.1) = _
      change prefixTranslation b digit w.1 - prefixTranslation b digit w.2 = _ at ih
      rw [prefixTranslation_append, prefixTranslation_append, h₁, h₂, returnSwapFactor,
        Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, mul_assoc, ← ih]
      ring

/-- The two-sheet prefix minor in the original coefficient ring. -/
def pairedPrefixMinor {A : Type*} [CommRing A] (b : A) (len : Fin n → A)
    (u v : List (Overlap n × (ℕ × ℕ))) : A :=
  let plus := prefixTranslation b (fun e : Overlap n × (ℕ × ℕ) =>
    ((σ.img e.1.1).take e.2.1 |>.map len).sum)
  let minus := prefixTranslation b (fun e : Overlap n × (ℕ × ℕ) =>
    ((σ.img e.1.2.1).take e.2.2 |>.map len).sum)
  plus u * minus v - plus v * minus u

/-- Both repeated and exchanged return blocks are legal concatenations
of existing indexed paths. -/
def returnOrderStep {E : Type*} (exchange : Bool) (words : List E × List E) : List E × List E :=
  if exchange then (words.1 ++ words.2, words.2 ++ words.1)
  else (words.1 ++ words.1, words.2 ++ words.2)

def prefixRows {A : Type*} [CommRing A] (b : A) (len : Fin n → A)
    (words : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ))) :
    Matrix (Fin 2) (Fin 2) A :=
  let plus := prefixTranslation b (fun e : Overlap n × (ℕ × ℕ) =>
    ((σ.img e.1.1).take e.2.1 |>.map len).sum)
  let minus := prefixTranslation b (fun e : Overlap n × (ℕ × ℕ) =>
    ((σ.img e.1.2.1).take e.2.2 |>.map len).sum)
  !![plus words.1, minus words.1; plus words.2, minus words.2]

def returnOrderMatrix {A : Type*} [CommRing A] (exchange : Bool) (x : A) :
    Matrix (Fin 2) (Fin 2) A :=
  if exchange then !![x, 1; 1, x] else !![x + 1, 0; 0, x + 1]

private theorem prefixRows_det {A : Type*} [CommRing A] (b : A) (len : Fin n → A)
    (w : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ))) :
    (prefixRows σ b len w).det = pairedPrefixMinor σ b len w.1 w.2 := by
  simp [prefixRows, pairedPrefixMinor, Matrix.det_fin_two, mul_comm]

/-- The literal row maps for the two legal continuations, acting on the
same two prefix columns in their original coefficient ring. -/
private theorem prefixRows_returnOrderStep {A : Type*} [CommRing A]
    (b : A) (len : Fin n → A) (exchange : Bool)
    (w : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ)))
    (hlen : w.1.length = w.2.length) :
    prefixRows σ b len (returnOrderStep exchange w) =
      returnOrderMatrix exchange (b ^ w.1.length) * prefixRows σ b len w := by
  cases exchange <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [prefixRows, returnOrderStep, returnOrderMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, prefixTranslation_append, ← hlen] <;> ring

/-- The even eigenvalue agrees for the two legal choices, while the
signed eigenvalue distinguishes them by exactly two. -/
theorem returnOrderMatrix_lines {A : Type*} [CommRing A] (exchange : Bool) (x : A) :
    (returnOrderMatrix exchange x).mulVec ![1, 1] = (x + 1) • (![1, 1] : Fin 2 → A) ∧
    (returnOrderMatrix exchange x).mulVec ![1, -1] =
      (if exchange then x - 1 else x + 1) • (![1, -1] : Fin 2 → A) := by
  cases exchange <;> constructor <;> ext i <;> fin_cases i <;>
    simp [returnOrderMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem det_returnOrderMatrix {A : Type*} [CommRing A] (exchange : Bool) (x : A) :
    (returnOrderMatrix exchange x).det = (x + 1) * (if exchange then x - 1 else x + 1) := by
  cases exchange
  · simp [returnOrderMatrix, Matrix.det_fin_two]
  · simp [returnOrderMatrix, Matrix.det_fin_two]
    ring

/-- The difference of the two determinant readouts retains the signed
factor after taking out the common even eigenvalue. -/
theorem pairedPrefixMinor_repeat_sub_exchange {A : Type*} [CommRing A]
    (b : A) (len : Fin n → A)
    (w : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ)))
    (hlen : w.1.length = w.2.length) :
    let r := returnOrderStep false w
    let x := returnOrderStep true w
    pairedPrefixMinor σ b len r.1 r.2 - pairedPrefixMinor σ b len x.1 x.2 =
      2 * (b ^ w.1.length + 1) * pairedPrefixMinor σ b len w.1 w.2 := by
  dsimp only
  rw [← prefixRows_det σ b len (returnOrderStep false w),
    ← prefixRows_det σ b len (returnOrderStep true w),
    prefixRows_returnOrderStep σ b len false w hlen,
    prefixRows_returnOrderStep σ b len true w hlen, Matrix.det_mul, Matrix.det_mul,
    det_returnOrderMatrix, det_returnOrderMatrix, prefixRows_det]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- The common even and odd histories, using an unnormalized basis so
that every entry is integral. -/
def returnParityMatrix (A : Type*) [CommRing A] : Matrix (Fin 2) (Fin 2) A :=
  !![1, 1; 1, -1]

/-- Subtract the two sheet columns, then correct the other column by
a multiple of the difference. This column change has determinant `-1`. -/
def returnProbeCorrection {A : Type*} [CommRing A] (a : A) : Matrix (Fin 2) (Fin 2) A :=
  !![-1, 1 + a; 1, -a]

def returnLineEigenvalues {A : Type*} [CommRing A] (exchange : Bool) (x : A) : Fin 2 → A :=
  ![x + 1, if exchange then x - 1 else x + 1]

theorem returnParityMatrix_intertwines {A : Type*} [CommRing A] (exchange : Bool) (x : A) :
    returnParityMatrix A * returnOrderMatrix exchange x =
      Matrix.diagonal (returnLineEigenvalues exchange x) * returnParityMatrix A := by
  cases exchange <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [returnParityMatrix, returnOrderMatrix, returnLineEigenvalues, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- A common relative separation makes one column purely even. An
integral shear removes the even coordinate from the remaining column.
Both diagonal coordinates are units whenever the original minor is. -/
theorem exists_returnProbeCorrection {A : Type*} [CommRing A]
    (X : Matrix (Fin 2) (Fin 2) A) (htwo : IsUnit (2 : A))
    (hdet : IsUnit X.det) (hrel : X 0 1 - X 0 0 = X 1 1 - X 1 0) :
    ∃ a : A, ∃ plane tangent : Aˣ, IsUnit (returnProbeCorrection a) ∧
      returnParityMatrix A * X * returnProbeCorrection a =
        Matrix.diagonal ![(plane : A), (tangent : A)] := by
  let c := X 0 1 - X 0 0
  let d := X 0 0 - X 1 0
  have h₀ : X 0 1 = X 0 0 + c := by dsimp [c]; ring
  have h₁ : X 1 1 = X 1 0 + c := by
    rw [show c = X 1 1 - X 1 0 from hrel]
    ring
  have hD : X.det = d * c := by rw [Matrix.det_fin_two, h₀, h₁]; dsimp [d]; ring
  rw [hD] at hdet
  obtain ⟨ud, hud⟩ := isUnit_of_mul_isUnit_left hdet
  obtain ⟨uc, huc⟩ := htwo.mul (isUnit_of_mul_isUnit_right hdet)
  let a := ((uc⁻¹ : Aˣ) : A) * (X 0 0 + X 1 0)
  have hc : a * (2 * c) = X 0 0 + X 1 0 := by
    change (↑uc⁻¹ * (X 0 0 + X 1 0)) * (2 * c) = X 0 0 + X 1 0
    rw [← huc, mul_right_comm, Units.inv_mul, one_mul]
  refine ⟨a, uc, ud, (Matrix.isUnit_iff_isUnit_det _).mpr ?_, ?_⟩
  · have h : (returnProbeCorrection a).det = -1 := by
      simp [returnProbeCorrection, Matrix.det_fin_two]
    rw [h]
    exact isUnit_one.neg
  · rw [hud, huc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [returnParityMatrix, returnProbeCorrection, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, h₀, h₁, d] <;>
      first | ring1 | linear_combination -hc

/-- At each depth one may repeat the two closed walks or exchange them.
The choice may depend on depth but the original column correction is fixed. -/
def returnOrderTower {E : Type*} (choice : ℕ → Bool) (u v : List E) : ℕ → List E × List E
  | 0 => (u, v)
  | m + 1 => returnOrderStep (choice m) (returnOrderTower choice u v m)

private theorem returnOrderTower_lengths {E : Type*} (choice : ℕ → Bool)
    (u v : List E) (hlen : u.length = v.length) (m : ℕ) :
    let w := returnOrderTower choice u v m
    w.1.length = 2 ^ m * u.length ∧ w.2.length = 2 ^ m * u.length := by
  induction m with
  | zero => simp [returnOrderTower, hlen]
  | succ m ih =>
      let w := returnOrderTower choice u v m
      have h₁ : w.1.length = 2 ^ m * u.length := ih.1
      have h₂ : w.2.length = 2 ^ m * u.length := ih.2
      change (returnOrderStep (choice m) w).1.length = _ ∧
        (returnOrderStep (choice m) w).2.length = _
      cases choice m <;> simp [returnOrderStep, h₁, h₂, pow_succ] <;> ring

def returnSplitScale {A : Type*} [CommRing A] (b : A) (d : ℕ) (choice : ℕ → Bool) :
    ℕ → Fin 2 → A
  | 0 => 1
  | m + 1 => returnLineEigenvalues (choice m) (b ^ (2 ^ m * d)) * returnSplitScale b d choice m

/-- The ordered two-column minor has one integral correction that works
throughout both legal lifts. The resulting plane and tangent columns
never mix under further native continuation. -/
theorem prefixRows_common_split {A : Type*} [CommRing A] (b : A) (len : Fin n → A)
    (u v : List (Overlap n × (ℕ × ℕ))) (hlen : u.length = v.length)
    (a : A) (split : Fin 2 → A)
    (hsplit : returnParityMatrix A * prefixRows σ b len (u, v) * returnProbeCorrection a =
      Matrix.diagonal split) (choice : ℕ → Bool) (m : ℕ) :
    returnParityMatrix A * prefixRows σ b len (returnOrderTower choice u v m) *
      returnProbeCorrection a =
      Matrix.diagonal (returnSplitScale b u.length choice m * split) := by
  induction m with
  | zero => simpa [returnOrderTower, returnSplitScale] using hsplit
  | succ m ih =>
      let w := returnOrderTower choice u v m
      let t := choice m
      have hl := returnOrderTower_lengths choice u v hlen m
      have h₁ : w.1.length = _ := hl.1
      change returnParityMatrix A * prefixRows σ b len (returnOrderStep t w) *
          returnProbeCorrection a = _
      rw [prefixRows_returnOrderStep σ b len t w (hl.1.trans hl.2.symm), h₁,
        ← Matrix.mul_assoc (returnParityMatrix A), returnParityMatrix_intertwines,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (returnParityMatrix A), ih,
        Matrix.diagonal_mul_diagonal, returnSplitScale]
      congr 1
      exact (mul_assoc _ _ _).symm

theorem returnOrderStep_walks {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {u v : List (Overlap n × (ℕ × ℕ))}
    (hu : σ.IndexedOverlapWalk β ℓ o u o) (hv : σ.IndexedOverlapWalk β ℓ o v o)
    (exchange : Bool) :
    σ.IndexedOverlapWalk β ℓ o (returnOrderStep exchange (u, v)).1 o ∧
      σ.IndexedOverlapWalk β ℓ o (returnOrderStep exchange (u, v)).2 o := by
  cases exchange
  · exact ⟨hu.append σ hu, hv.append σ hv⟩
  · exact ⟨hu.append σ hv, hv.append σ hu⟩

/-- Sum over all choices of native continuations, with a minus sign each
time the exchange is used. The signed difference is taken at every depth. -/
def signedReturnDet {A : Type*} [CommRing A] (b : A) (len : Fin n → A) :
    ℕ → (List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ))) → A
  | 0, w => pairedPrefixMinor σ b len w.1 w.2
  | m + 1, w => signedReturnDet b len m (returnOrderStep false w) -
      signedReturnDet b len m (returnOrderStep true w)

def signedReturnFactor {A : Type*} [CommRing A] (b : A) : ℕ → ℕ → A
  | 0, _ => 1
  | m + 1, depth => signedReturnFactor b m (depth + depth) * (2 * (b ^ depth + 1))

/-- The same primitive determinant can be extracted at any lift depth
using the two native continuations and the same signed dual evaluation. -/
theorem signedReturnDet_eq_factor {A : Type*} [CommRing A] (b : A) (len : Fin n → A)
    (m : ℕ) (w : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ)))
    (hlen : w.1.length = w.2.length) :
    signedReturnDet σ b len m w = signedReturnFactor b m w.1.length *
      pairedPrefixMinor σ b len w.1 w.2 := by
  induction m generalizing w with
  | zero => simp [signedReturnDet, signedReturnFactor]
  | succ m ih =>
      have hr : (returnOrderStep false w).1.length = (returnOrderStep false w).2.length := by
        simp [returnOrderStep, hlen]
      have hx : (returnOrderStep true w).1.length = (returnOrderStep true w).2.length := by
        simp [returnOrderStep, hlen]
      rw [signedReturnDet, ih _ hr, ih _ hx]
      have rlen : (returnOrderStep false w).1.length = w.1.length + w.1.length := by
        simp [returnOrderStep]
      have xlen : (returnOrderStep true w).1.length = w.1.length + w.1.length := by
        simp [returnOrderStep, hlen]
      rw [rlen, xlen, ← mul_sub, pairedPrefixMinor_repeat_sub_exchange σ b len w hlen,
        signedReturnFactor]
      ring

theorem signedReturnFactor_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    (b : A) {q : ℕ} (hq : Odd q) (hpow : b ^ q = 1) (htwo : (2 : A) ≠ 0)
    (m d : ℕ) : signedReturnFactor b m d ≠ 0 := by
  have hplus (k : ℕ) : b ^ k + 1 ≠ 0 := by
    intro h
    have he : b ^ k = -1 := eq_neg_of_add_eq_zero_left h
    have he' : (b ^ k) ^ q = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
    rw [he, hq.neg_one_pow] at he'
    apply htwo
    calc
      (2 : A) = 1 + 1 := by ring
      _ = -1 + 1 := congrArg (· + 1) he'.symm
      _ = 0 := by ring
  induction m generalizing d with
  | zero => simp [signedReturnFactor]
  | succ m ih =>
      exact mul_ne_zero (ih (d + d)) (mul_ne_zero htwo (hplus d))

/-- The signed comparison of the two-sheet powers with a common
test coordinate. Its first possible coefficient below the two canceled
leading coefficients detects the native minor. -/
noncomputable def prefixPowerContrast {A : Type*} [CommRing A] (N : ℕ) (a d a' d' : A) : A[X] :=
  ((Polynomial.X + Polynomial.C d) ^ N - (Polynomial.X + Polynomial.C a) ^ N) -
  ((Polynomial.X + Polynomial.C d') ^ N - (Polynomial.X + Polynomial.C a') ^ N)

/-- The quadratic slot is the determinant multiplied by the known
binomial factor. The hypotheses express equality of relative offset. -/
theorem prefixPowerContrast_coeff {A : Type*} [CommRing A]
    (N : ℕ) (hN : 2 ≤ N) (a d a' d' : A) (h : d - a = d' - a') :
    (prefixPowerContrast N a d a' d').coeff (N - 2) =
      (N : A) * ((N : A) - 1) * (a * d' - a' * d) := by
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.mul_comm 2, Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self N)]
  have hcast : (2 : A) * (N.choose 2 : A) = (N : A) * ((N : A) - 1) := by
    have hm := congrArg (fun m : ℕ => (m : A)) hchoose
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] using hm
  have hc : (N.choose (N - 2) : A) = (N.choose 2 : A) := by rw [Nat.choose_symm hN]
  have hn : N - (N - 2) = 2 := by omega
  simp only [prefixPowerContrast, Polynomial.coeff_sub, Polynomial.coeff_X_add_C_pow, hn, hc, ← hcast]
  have hd : d' = a' + (d - a) := by
    calc d' = a' + (d' - a') := by ring
         _ = a' + (d - a) := by rw [h]
  rw [hd]
  ring

/-- An extra residue-ideal factor beyond the Frobenius degree in this
coefficient is equivalent to vanishing of the native minor at that
same place. -/
theorem prefixPowerContrast_extra_gain_iff {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [CommRing F] (red : A →+* F) (p e : ℕ) (hp : 2 ≤ p) (he : 0 < e)
    (hred : red (p : A) = 0) (a d a' d' : A) (h : d - a = d' - a') :
    (∃ x : A, red x = 0 ∧ (prefixPowerContrast (p ^ e) a d a' d').coeff (p ^ e - 2) = (p : A) ^ e * x) ↔
      red (a * d' - a' * d) = 0 := by
  have hN : 2 ≤ p ^ e := hp.trans (by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ e)))
  rw [prefixPowerContrast_coeff _ hN a d a' d' h, Nat.cast_pow, mul_assoc]
  have hp0 : (p : A) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
  have erase : red ((p : A) ^ e - 1) = -1 := by
    simp [map_sub, hred, zero_pow he.ne']
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hh := congrArg red (mul_left_cancel₀ hp0 hxp)
    rw [map_mul, erase, hx, neg_one_mul, neg_eq_zero] at hh
    exact hh
  · intro hz
    refine ⟨((p : A) ^ e - 1) * (a * d' - a' * d), ?_, rfl⟩
    rw [map_mul, hz, mul_zero]

/-- The native determinant of the two sheets' prefix translations
along two histories. -/
noncomputable def nativePrefixMinor (β : ℝ) (ℓ : Fin n → ℝ)
    (u v : List (Overlap n × (ℕ × ℕ))) : ℝ :=
  let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
  let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
  plus u * minus v - plus v * minus u

/-- Summing the four native comparisons with the product of the two
sign characters preserves the determinant, up to the group order. -/
theorem nativePrefixMinor_exchange_readout (β : ℝ) (ℓ : Fin n → ℝ)
    (u v : List (Overlap n × (ℕ × ℕ))) :
    nativePrefixMinor σ β ℓ u v - nativePrefixMinor σ β ℓ v u -
        nativePrefixMinor σ β ℓ (u.map swapOverlapEdge) (v.map swapOverlapEdge) +
        nativePrefixMinor σ β ℓ (v.map swapOverlapEdge) (u.map swapOverlapEdge) =
      4 * nativePrefixMinor σ β ℓ u v := by
  let plus (e : Overlap n × (ℕ × ℕ)) := pos ℓ (σ.img e.1.1) e.2.1
  let minus (e : Overlap n × (ℕ × ℕ)) := pos ℓ (σ.img e.1.2.1) e.2.2
  have swapped (w : List (Overlap n × (ℕ × ℕ))) :
      prefixTranslation β plus (w.map swapOverlapEdge) = prefixTranslation β minus w ∧
      prefixTranslation β minus (w.map swapOverlapEdge) = prefixTranslation β plus w := by
    induction w with
    | nil => simp [prefixTranslation]
    | cons a w ih =>
        simp only [List.map_cons, prefixTranslation, List.length_map, ih.1, ih.2]
        exact ⟨rfl, rfl⟩
  change prefixTranslation β plus u * prefixTranslation β minus v -
      prefixTranslation β plus v * prefixTranslation β minus u -
    (prefixTranslation β plus v * prefixTranslation β minus u -
      prefixTranslation β plus u * prefixTranslation β minus v) -
    (prefixTranslation β plus (u.map swapOverlapEdge) * prefixTranslation β minus (v.map swapOverlapEdge) -
      prefixTranslation β plus (v.map swapOverlapEdge) * prefixTranslation β minus (u.map swapOverlapEdge)) +
    (prefixTranslation β plus (v.map swapOverlapEdge) * prefixTranslation β minus (u.map swapOverlapEdge) -
      prefixTranslation β plus (u.map swapOverlapEdge) * prefixTranslation β minus (v.map swapOverlapEdge)) =
    4 * (prefixTranslation β plus u * prefixTranslation β minus v -
      prefixTranslation β plus v * prefixTranslation β minus u)
  rw [(swapped u).1, (swapped v).1, (swapped u).2, (swapped v).2]
  ring

/-- The determinant on the two original prefix translations across two
returns has an explicit all-stage factorization. The primitive factors are
the common translation difference and the starting sheet separation. -/
theorem native_prefix_det_swapTower {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {u v : List (Overlap n × (ℕ × ℕ))}
    (hu : σ.IndexedOverlapWalk β ℓ o u o) (hv : σ.IndexedOverlapWalk β ℓ o v o)
    (hlen : u.length = v.length) (m : ℕ) :
    let words := returnSwapTower u v m
    let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
    let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
    plus words.1 * minus words.2 - plus words.2 * minus words.1 =
      (returnSwapFactor u.length m).eval₂ (Int.castRingHom ℝ) β *
        (plus u - plus v) * ((1 - β ^ (2 ^ m * u.length)) * o.2.2) := by
  let words := returnSwapTower u v m
  let plus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.1) e.2.1)
  let minus := prefixTranslation β (fun e : Overlap n × (ℕ × ℕ) => pos ℓ (σ.img e.1.2.1) e.2.2)
  change plus words.1 * minus words.2 - plus words.2 * minus words.1 = _
  have hw (j : ℕ) : let w := returnSwapTower u v j
      σ.IndexedOverlapWalk β ℓ o w.1 o ∧ σ.IndexedOverlapWalk β ℓ o w.2 o := by
    induction j with
    | zero => exact ⟨hu, hv⟩
    | succ j ih => exact ⟨ih.1.append σ ih.2, ih.2.append σ ih.1⟩
  have h₁ : o.2.2 = β ^ words.1.length * o.2.2 + minus words.1 - plus words.1 :=
    (hw m).1.offset_eq_prefixTranslations σ
  have h₂ : o.2.2 = β ^ words.2.length * o.2.2 + minus words.2 - plus words.2 :=
    (hw m).2.offset_eq_prefixTranslations σ
  have hl := markedReturnPolynomial_swapTower (fun _ : Overlap n × (ℕ × ℕ) => 0) u v hlen m
  have hl₁ : words.1.length = 2 ^ m * u.length := hl.1
  have hl₂ : words.2.length = 2 ^ m * u.length := hl.2.1
  rw [hl₁] at h₁
  rw [hl₂] at h₂
  let c := (1 - β ^ (2 ^ m * u.length)) * o.2.2
  have hm₁ : minus words.1 = plus words.1 + c := by dsimp [c]; linarith
  have hm₂ : minus words.2 = plus words.2 + c := by dsimp [c]; linarith
  have he : plus words.1 - plus words.2 =
      (returnSwapFactor u.length m).eval₂ (Int.castRingHom ℝ) β * (plus u - plus v) :=
    prefixTranslation_swapTower β _ u v hlen m
  rw [hm₁, hm₂]
  calc
    plus words.1 * (plus words.2 + c) - plus words.2 * (plus words.1 + c) =
        (plus words.1 - plus words.2) * c := by ring
    _ = _ := by rw [he]

/-- A trap with distinct original tile lengths supplies a nonzero
determinant of its own two prefix rows at every exchange stage. The
signed exchange sum uses four legal indexed comparisons and preserves
the same determinant. -/
theorem native_trap_has_intrinsic_prefix_det {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) (hinj : Function.Injective ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T) :
    ∃ c ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed c ∧ c.2.2 ≠ 0 ∧
      ∃ u v : List (Overlap n × (ℕ × ℕ)),
        σ.IndexedOverlapWalk β ℓ c u c ∧ σ.IndexedOverlapWalk β ℓ c v c ∧
        0 < u.length ∧ u.length = v.length ∧
        ∀ m : ℕ,
          let w := returnSwapTower u v m
          let u' := w.1.map swapOverlapEdge
          let v' := w.2.map swapOverlapEdge
          σ.IndexedOverlapWalk β ℓ c w.1 c ∧ σ.IndexedOverlapWalk β ℓ c w.2 c ∧
          σ.IndexedOverlapWalk β ℓ (swapO c) u' (swapO c) ∧
          σ.IndexedOverlapWalk β ℓ (swapO c) v' (swapO c) ∧
          nativePrefixMinor σ β ℓ w.1 w.2 - nativePrefixMinor σ β ℓ w.2 w.1 -
            nativePrefixMinor σ β ℓ u' v' + nativePrefixMinor σ β ℓ v' u' ≠ 0 := by
  obtain ⟨o, _, hreach, hc, U, V, hU, hV, hpos, hlen, hdiff, _, _⟩ :=
    σ.exists_trap_returnPrefixComparison hβ hℓ hT hs
  obtain ⟨c, hmem, hsep, hforward, hback⟩ := hc hinj
  obtain ⟨forward, hf, _⟩ := σ.exists_indexed_first_hit hforward
  obtain ⟨back, hb, _⟩ := σ.exists_indexed_first_hit hback
  let u := (back ++ U) ++ forward
  let v := (back ++ V) ++ forward
  have hu : σ.IndexedOverlapWalk β ℓ c u c := (hb.append σ hU).append σ hf
  have hv : σ.IndexedOverlapWalk β ℓ c v c := (hb.append σ hV).append σ hf
  have hlen' : u.length = v.length := by simp [u, v, hlen]
  have hp : 0 < u.length := by simp only [u, List.length_append]; omega
  let d (e : Overlap n × (ℕ × ℕ)) := pos ℓ (σ.img e.1.1) e.2.1
  have hdiff' : prefixTranslation β d u - prefixTranslation β d v ≠ 0 := by
    have he : prefixTranslation β d u - prefixTranslation β d v =
        β ^ forward.length * (prefixTranslation β d U - prefixTranslation β d V) := by
      simp only [u, v, prefixTranslation_append, hlen]
      ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hβ).ne') (sub_ne_zero.mpr hdiff)
  refine ⟨c, hmem, hreach.trans hforward, hsep, u, v, hu, hv, hp, hlen', fun m => ?_⟩
  have hw (i : ℕ) :
      let w := returnSwapTower u v i
      σ.IndexedOverlapWalk β ℓ c w.1 c ∧ σ.IndexedOverlapWalk β ℓ c w.2 c := by
    induction i with
    | zero => exact ⟨hu, hv⟩
    | succ i ih => exact ⟨ih.1.append σ ih.2, ih.2.append σ ih.1⟩
  refine ⟨(hw m).1, (hw m).2, (hw m).1.swap σ, (hw m).2.swap σ, ?_⟩
  rw [nativePrefixMinor_exchange_readout]
  apply mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
  unfold nativePrefixMinor
  rw [native_prefix_det_swapTower σ hu hv hlen' m]
  have hsize : 0 < 2 ^ m * u.length := Nat.mul_pos (by positivity) hp
  exact mul_ne_zero (mul_ne_zero (returnSwapFactor_eval_pos _ hβ _ hp _).ne' hdiff')
    (mul_ne_zero (sub_ne_zero.mpr (one_lt_pow₀ hβ hsize.ne').ne) hsep)

/-- One finite place and one choice of padding suffice at every stage.
The original marked comparison is nonzero there even before dividing
out its exchange multiplier. -/
theorem native_trap_has_residue_period_at_all_stages {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {K : Type*} [Field K] [NumberField K] (b : NumberField.RingOfIntegers K)
    (arch : K →ₐ[ℚ] ℂ) (arch_eq : arch (b : K) = (β : ℂ))
    (stable : ∀ σ' : K →ₐ[ℚ] ℂ, σ' ≠ arch → ‖σ' (b : K)‖ < 1)
    (L : ℕ) (avoid : Finset (NumberField.RingOfIntegers K))
    (hne : ∀ x ∈ avoid, x ≠ 0) :
    ∃ (q : ℕ) (P : Ideal (NumberField.RingOfIntegers K)),
      L < q ∧ P.IsMaximal ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      (∀ x ∈ avoid, Ideal.Quotient.mk P x ≠ 0) ∧
      ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
        ∃ (a v : List (Overlap n × (ℕ × ℕ))) (weight : Overlap n × (ℕ × ℕ) → ℤ), ∀ m : ℕ,
          let words := returnSwapTower (a ++ v) (v ++ a) m
          σ.IndexedOverlapWalk β ℓ o words.1 o ∧ σ.IndexedOverlapWalk β ℓ o words.2 o ∧
          (markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2).eval₂
            (Int.castRingHom _) (Ideal.Quotient.mk P b) ≠ 0 := by
  obtain ⟨o, ho, hreach, u, v, weight, _, _, hstage, hres⟩ :=
    native_trap_marked_period_tower σ hβ hℓ hT hs
  have expands : 1 < ‖arch (b : K)‖ := by
    rw [arch_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hβ)]
    exact hβ
  obtain ⟨q, P, hq, htwo, hprime, hP, horder, havoid⟩ :=
    Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_exists_residue_prime_order_avoiding
      b arch expands stable (max L v.length) avoid hne
  let _ : P.IsMaximal := hP
  let _ := Ideal.Quotient.field P
  obtain ⟨pad, hn⟩ := hres _ (Ideal.Quotient.mk P b) q hprime htwo
    ((le_max_right _ _).trans_lt hq) horder
  exact ⟨q, P, (le_max_left _ _).trans_lt hq, hP, horder, havoid, o, ho, hreach,
    (if pad then u ++ v else u), v, weight, fun m =>
      ⟨(hstage pad m).1, (hstage pad m).2.1, hn m⟩⟩

private theorem prefixTranslation_map {A B E : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (b : A) (digit : E → A) (w : List E) :
    f (prefixTranslation b digit w) = prefixTranslation (f b) (f ∘ digit) w := by
  induction w with
  | nil => simp [prefixTranslation]
  | cons e w ih => simp [prefixTranslation, ih]

theorem pairedPrefixMinor_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (b : A) (len : Fin n → A)
    (u v : List (Overlap n × (ℕ × ℕ))) :
    f (pairedPrefixMinor σ b len u v) = pairedPrefixMinor σ (f b) (f ∘ len) u v := by
  simp [pairedPrefixMinor, prefixTranslation_map, Function.comp_def, map_list_sum, List.map_map]

theorem prefixRows_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (b : A) (len : Fin n → A)
    (w : List (Overlap n × (ℕ × ℕ)) × List (Overlap n × (ℕ × ℕ))) :
    (prefixRows σ b len w).map f = prefixRows σ (f b) (f ∘ len) w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prefixRows, prefixTranslation_map, Function.comp_def, map_list_sum, List.map_map]

/-- The two columns of any pair of equal-depth parallel returns have
the same relative displacement in the integral coefficient ring. -/
theorem prefixRows_parallel_relative_eq {A : Type*} [CommRing A]
    (f : A →+* ℂ) (fi : Function.Injective f) (b : A) (len : Fin n → A)
    {β : ℝ} {ℓ : Fin n → ℝ} (fb : f b = (β : ℂ))
    (flen : ∀ a, f (len a) = (ℓ a : ℂ))
    {o : Overlap n} {U V : List (Overlap n × (ℕ × ℕ))}
    (hu : σ.IndexedOverlapWalk β ℓ o U o) (hv : σ.IndexedOverlapWalk β ℓ o V o)
    (hlen : U.length = V.length) :
    let X := prefixRows σ b len (U, V)
    X 0 1 - X 0 0 = X 1 1 - X 1 0 := by
  let X := prefixRows σ b len (U, V)
  let Y := prefixRows σ β ℓ (U, V)
  have hmap : X.map f = Y.map Complex.ofRealHom := by
    rw [prefixRows_map, fb, show f ∘ len = Complex.ofRealHom ∘ ℓ from funext flen, prefixRows_map]
    rfl
  have coord (i j : Fin 2) : f (X i j) = Complex.ofReal (Y i j) :=
    congrFun (congrFun hmap i) j
  have h₁ := hu.offset_eq_prefixTranslations σ
  have h₂ := hv.offset_eq_prefixTranslations σ
  change o.2.2 = β ^ U.length * o.2.2 + Y 0 1 - Y 0 0 at h₁
  change o.2.2 = β ^ V.length * o.2.2 + Y 1 1 - Y 1 0 at h₂
  rw [← hlen] at h₂
  change X 0 1 - X 0 0 = X 1 1 - X 1 0
  apply fi
  rw [map_sub, map_sub, coord, coord, coord, coord, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (by linarith [h₁, h₂])

/-- Cross-multiplying the return factors keeps the primitive determinant
in its original integral ring and avoids any division in a residue field. -/
theorem nativePrefixMinor_return_identity {β : ℝ} {ℓ : Fin n → ℝ} {o : Overlap n}
    {u v : List (Overlap n × (ℕ × ℕ))}
    (hu : σ.IndexedOverlapWalk β ℓ o u o) (hv : σ.IndexedOverlapWalk β ℓ o v o)
    (hlen : u.length = v.length) (m : ℕ) :
    let w := returnSwapTower u v m
    (1 - β ^ u.length) * pairedPrefixMinor σ β ℓ w.1 w.2 =
      (returnSwapFactor u.length m).eval₂ (Int.castRingHom ℝ) β *
        (1 - β ^ (2 ^ m * u.length)) * pairedPrefixMinor σ β ℓ u v := by
  dsimp only
  have hm := native_prefix_det_swapTower σ hu hv hlen m
  have h0 := native_prefix_det_swapTower σ hu hv hlen 0
  dsimp only at hm h0
  simp only [returnSwapTower, returnSwapFactor, Polynomial.eval₂_one, one_mul,
    pow_zero, one_mul] at h0
  unfold pairedPrefixMinor
  unfold pos at hm h0
  rw [hm, h0]
  ring

/-- The native prefix determinant itself survives every stage at one
finite place. Both prefix columns use the original integral-scaled tile
lengths, with no occurrence indicator inserted. -/
theorem native_trap_has_residue_prefix_minor {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) (hinj : Function.Injective ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {K : Type*} [Field K] [NumberField K] (b : NumberField.RingOfIntegers K)
    (arch : K →ₐ[ℚ] ℂ) (arch_eq : arch (b : K) = (β : ℂ))
    (stable : ∀ σ' : K →ₐ[ℚ] ℂ, σ' ≠ arch → ‖σ' (b : K)‖ < 1)
    (len : Fin n → NumberField.RingOfIntegers K)
    (hlen : ∀ a, arch (len a : K) = (ℓ a : ℂ)) (L : ℕ) :
    ∃ (q : ℕ) (P : Ideal (NumberField.RingOfIntegers K)),
      L < q ∧ 2 < q ∧ q.Prime ∧ P.IsMaximal ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      (6 : NumberField.RingOfIntegers K ⧸ P) ≠ 0 ∧
      ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
        ∃ U V : List (Overlap n × (ℕ × ℕ)),
          σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
          0 < U.length ∧ U.length < q ∧ U.length = V.length ∧
          ∀ m : ℕ,
            let red := Ideal.Quotient.mk P
            let w := returnSwapTower U V m
            pairedPrefixMinor σ (red b) (red ∘ len) w.1 w.2 ≠ 0 ∧
            signedReturnDet σ (red b) (red ∘ len) m (U, V) ≠ 0 ∧
            ∀ p e : ℕ, 2 ≤ p → 0 < e → red (p : NumberField.RingOfIntegers K) = 0 →
              let X := prefixRows σ b len w
              ¬ ∃ x : NumberField.RingOfIntegers K, red x = 0 ∧
                (prefixPowerContrast (p ^ e) (X 0 0) (X 0 1) (X 1 0) (X 1 1)).coeff (p ^ e - 2) =
                  (p : NumberField.RingOfIntegers K) ^ e * x := by
  classical
  obtain ⟨o, ho, hreach, _, U, V, hU, hV, hpos, hlenUV, hw⟩ :=
    native_trap_has_intrinsic_prefix_det σ hβ hℓ hinj hT hs
  let O := NumberField.RingOfIntegers K
  let f : O →+* ℂ := arch.toRingHom.comp (algebraMap O K)
  have fb : f b = (β : ℂ) := arch_eq
  have fi : Function.Injective f := arch.injective.comp NumberField.RingOfIntegers.coe_injective
  have flen : f ∘ len = Complex.ofRealHom ∘ ℓ := funext hlen
  have fminor (u v : List (Overlap n × (ℕ × ℕ))) :
      f (pairedPrefixMinor σ b len u v) = Complex.ofReal (pairedPrefixMinor σ β ℓ u v) := by
    rw [pairedPrefixMinor_map, fb, flen]
    exact (pairedPrefixMinor_map σ Complex.ofRealHom β ℓ u v).symm
  let primitive := pairedPrefixMinor σ b len U V
  have hprimitive : primitive ≠ 0 := by
    intro he
    have h0 := (hw 0).2.2.2.2
    dsimp [returnSwapTower] at h0
    rw [nativePrefixMinor_exchange_readout] at h0
    apply h0
    have h := fminor U V
    change f primitive = Complex.ofReal (nativePrefixMinor σ β ℓ U V) at h
    rw [he, map_zero, eq_comm, Complex.ofReal_eq_zero] at h
    rw [h, mul_zero]
  have expands : 1 < ‖arch (b : K)‖ := by
    rw [arch_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hβ)]
    exact hβ
  obtain ⟨q, P, hq, htwo, hprime, hP, horder, havoid⟩ :=
    Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_exists_residue_prime_order_avoiding
      b arch expands stable (max L U.length) {primitive, (6 : O)} (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hprimitive
        · norm_num)
  let red := Ideal.Quotient.mk P
  let _ : P.IsMaximal := hP
  let _ := Ideal.Quotient.field P
  have hpr : red primitive ≠ 0 := havoid _ (by simp)
  have hsix : (6 : O ⧸ P) ≠ 0 := by
    have he := havoid ((6 : ℕ) : O) (by simp)
    rw [map_natCast] at he
    exact he
  refine ⟨q, P, (le_max_left _ _).trans_lt hq, htwo, hprime, hP, horder, hsix, o, ho, hreach, U, V,
    hU, hV, hpos, (le_max_right _ _).trans_lt hq, hlenUV, fun m => ?_⟩
  have hsign : signedReturnDet σ (red b) (red ∘ len) m (U, V) ≠ 0 := by
    rw [signedReturnDet_eq_factor σ _ _ m (U, V) hlenUV, ← pairedPrefixMinor_map]
    have hpow : red b ^ q = 1 := by
      rw [← horder]
      exact pow_orderOf_eq_one _
    have hchar : (2 : O ⧸ P) ≠ 0 := by
      intro he
      apply hsix
      rw [show (6 : O ⧸ P) = 2 * 3 by ring, he, zero_mul]
    exact mul_ne_zero (signedReturnFactor_ne_zero _ (hprime.odd_of_ne_two htwo.ne')
      hpow hchar _ _) hpr
  let w := returnSwapTower U V m
  have hn : (red b) ^ (2 ^ m * U.length) ≠ 1 := by
    intro he
    have hd : q ∣ 2 ^ m * U.length := by rwa [← horder, orderOf_dvd_iff_pow_eq_one]
    rcases hprime.dvd_mul.mp hd with hd | hd
    · exact (not_le_of_gt htwo) (Nat.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow hd))
    · exact (not_le_of_gt ((le_max_right _ _).trans_lt hq)) (Nat.le_of_dvd hpos hd)
  have hf : (returnSwapFactor U.length m).eval₂ (Int.castRingHom _) (red b) ≠ 0 :=
    fun he => hn (returnSwapFactor_pow_eq_one_of_eval_zero _ _ _ he)
  have hideal : (1 - b ^ U.length) * pairedPrefixMinor σ b len w.1 w.2 =
      (returnSwapFactor U.length m).eval₂ (Int.castRingHom O) b *
        (1 - b ^ (2 ^ m * U.length)) * primitive := by
    apply fi
    rw [map_mul, map_sub, map_one, map_pow, fb, fminor, map_mul, map_mul,
      Polynomial.hom_eval₂, show f.comp (Int.castRingHom O) = Int.castRingHom ℂ from Subsingleton.elim _ _,
      fb, map_sub, map_one, map_pow, fb, show f primitive = _ from fminor U V]
    have hcast := congrArg Complex.ofReal (nativePrefixMinor_return_identity σ hU hV hlenUV m)
    change Complex.ofRealHom _ = Complex.ofRealHom _ at hcast
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.hom_eval₂] at hcast
    rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
      at hcast
    exact hcast
  have hr := congrArg red hideal
  rw [map_mul, map_sub, map_one, map_pow, pairedPrefixMinor_map, map_mul, map_mul,
    Polynomial.hom_eval₂, show red.comp (Int.castRingHom O) = Int.castRingHom _ from Subsingleton.elim _ _,
    map_sub, map_one, map_pow] at hr
  have hminor : pairedPrefixMinor σ (red b) (red ∘ len) w.1 w.2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hr
    exact (mul_ne_zero (mul_ne_zero hf (sub_ne_zero.mpr (Ne.symm hn))) hpr) hr.symm
  refine ⟨hminor, hsign, fun p e hp he hzero => ?_⟩
  let X := prefixRows σ b len w
  have hm := markedReturnPolynomial_swapTower (fun _ : Overlap n × (ℕ × ℕ) => 0) U V hlenUV m
  have hdepth : w.1.length = w.2.length := hm.1.trans hm.2.1.symm
  have hrel : X 0 1 - X 0 0 = X 1 1 - X 1 0 :=
    prefixRows_parallel_relative_eq σ f fi b len fb hlen (hw m).1 (hw m).2.1 hdepth
  change ¬ ∃ x : O, red x = 0 ∧
    (prefixPowerContrast (p ^ e) (X 0 0) (X 0 1) (X 1 0) (X 1 1)).coeff (p ^ e - 2) = (p : O) ^ e * x
  rw [prefixPowerContrast_extra_gain_iff red p e hp he hzero _ _ _ _ hrel]
  rw [mul_comm (X 1 0) (X 0 1), ← Matrix.det_fin_two X, prefixRows_det, pairedPrefixMinor_map]
  exact hminor

/-- There is a single integral column correction at an actual finite
place of the Pisot field. It separates the plane and tangent columns
of the original prefix rows for every legal sequence of return lifts. -/
theorem native_trap_has_integral_split_lift {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) (hinj : Function.Injective ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {K : Type*} [Field K] [NumberField K] (b : NumberField.RingOfIntegers K)
    (arch : K →ₐ[ℚ] ℂ) (arch_eq : arch (b : K) = (β : ℂ))
    (stable : ∀ g : K →ₐ[ℚ] ℂ, g ≠ arch → ‖g (b : K)‖ < 1)
    (len : Fin n → NumberField.RingOfIntegers K)
    (hlen : ∀ a, arch (len a : K) = (ℓ a : ℂ)) (L : ℕ) :
    let O := NumberField.RingOfIntegers K
    ∃ (q : ℕ) (P : Ideal O) (hP : P.IsMaximal), L < q ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      (6 : O ⧸ P) ≠ 0 ∧
      let _ : P.IsPrime := hP.isPrime
      let A := Localization.AtPrime P
      let i := algebraMap O A
      ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
        ∃ (U V : List (Overlap n × (ℕ × ℕ))) (a : A) (plane tangent : Aˣ),
          IsUnit (returnProbeCorrection a) ∧
          ∀ (choice : ℕ → Bool) (m : ℕ),
            let w := returnOrderTower choice U V m
            let scale := returnSplitScale (i b) U.length choice m
            σ.IndexedOverlapWalk β ℓ o w.1 o ∧ σ.IndexedOverlapWalk β ℓ o w.2 o ∧
              (∀ j, IsUnit (scale j)) ∧
              returnParityMatrix A * prefixRows σ (i b) (i ∘ len) w * returnProbeCorrection a =
                Matrix.diagonal (scale * ![(plane : A), (tangent : A)]) := by
  obtain ⟨q, P, hL, htwo, hprime, hP, horder, h6, o, ho, ho', U, V, hU, hV,
      hdepth, hdq, hUV, hminor⟩ :=
    native_trap_has_residue_prefix_minor σ hβ hℓ hinj hT hs b arch arch_eq stable len hlen L
  let O := NumberField.RingOfIntegers K
  let _ : P.IsPrime := hP.isPrime
  let A := Localization.AtPrime P
  let i := algebraMap O A
  let red := Ideal.Quotient.mk P
  have unitOf (x : O) (h : red x ≠ 0) : IsUnit (i x) :=
    IsLocalization.map_units A (⟨x, fun hm => h (Ideal.Quotient.eq_zero_iff_mem.mpr hm)⟩ : P.primeCompl)
  have h2 : IsUnit (2 : A) := by
    have h := unitOf ((2 : ℕ) : O) (by
      intro hz
      apply h6
      have hh : ((6 : ℕ) : O) = 2 * 3 := by norm_num
      change ((6 : ℕ) : O ⧸ P) = 0
      rw [← map_natCast red, hh, map_mul]
      have hz' : red (2 : O) = 0 := hz
      rw [hz', zero_mul])
    rw [map_natCast] at h
    exact h
  let X := prefixRows σ b len (U, V)
  have hdet : IsUnit (prefixRows σ (i b) (i ∘ len) (U, V)).det := by
    rw [← prefixRows_map]
    change IsUnit (i.mapMatrix (prefixRows σ b len (U, V))).det
    rw [← RingHom.map_det]
    apply unitOf
    rw [prefixRows_det, pairedPrefixMinor_map]
    exact (hminor 0).1
  let f : O →+* ℂ := arch.toRingHom.comp (algebraMap O K)
  have fi : Function.Injective f := arch.injective.comp NumberField.RingOfIntegers.coe_injective
  have hrel : X 0 1 - X 0 0 = X 1 1 - X 1 0 :=
    prefixRows_parallel_relative_eq σ f fi b len arch_eq hlen hU hV hUV
  have hrel' :
      let Y := prefixRows σ (i b) (i ∘ len) (U, V)
      Y 0 1 - Y 0 0 = Y 1 1 - Y 1 0 := by
    rw [← prefixRows_map]
    simpa only [Matrix.map_apply, map_sub] using congrArg i hrel
  obtain ⟨a, plane, tangent, ha, hbase⟩ := exists_returnProbeCorrection _ h2 hdet hrel'
  have no_phase (m : ℕ) : red b ^ (2 ^ m * U.length) ≠ 1 := by
    intro hz
    have hd : q ∣ 2 ^ m * U.length := by rwa [← horder, orderOf_dvd_iff_pow_eq_one]
    rcases hprime.dvd_mul.mp hd with he | he
    · exact (not_le_of_gt htwo) (Nat.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow he))
    · exact (not_le_of_gt hdq) (Nat.le_of_dvd hdepth he)
  have hplus (m : ℕ) : IsUnit ((i b) ^ (2 ^ m * U.length) + 1) := by
    rw [← map_pow, ← map_one i, ← map_add]
    apply unitOf
    simp only [map_add, map_pow, map_one]
    intro he
    have hn : (red b ^ (2 ^ m * U.length)) ^ 2 = 1 := by
      rw [eq_neg_of_add_eq_zero_left he]
      ring
    apply no_phase (m + 1)
    rw [show 2 ^ (m + 1) * U.length = (2 ^ m * U.length) * 2 by rw [pow_succ]; ring, pow_mul, hn]
  have hminus (m : ℕ) : IsUnit ((i b) ^ (2 ^ m * U.length) - 1) := by
    rw [← map_pow, ← map_one i, ← map_sub]
    apply unitOf
    simp only [map_sub, map_pow, map_one, sub_ne_zero]
    exact no_phase m
  refine ⟨q, P, hP, hL, horder, h6, o, ho, ho', U, V, a, plane, tangent, ha, fun choice m => ?_⟩
  have legal (k : ℕ) : let w := returnOrderTower choice U V k
      σ.IndexedOverlapWalk β ℓ o w.1 o ∧ σ.IndexedOverlapWalk β ℓ o w.2 o := by
    induction k with
    | zero => exact ⟨hU, hV⟩
    | succ k ih => exact returnOrderStep_walks σ ih.1 ih.2 (choice k)
  have scales (k : ℕ) (j : Fin 2) : IsUnit (returnSplitScale (i b) U.length choice k j) := by
    induction k with
    | zero => simp [returnSplitScale]
    | succ k ih =>
        simp only [returnSplitScale, Pi.mul_apply]
        apply IsUnit.mul _ ih
        fin_cases j
        · exact hplus k
        · cases h : choice k
          · simpa [returnLineEigenvalues, h] using hplus k
          · simpa [returnLineEigenvalues, h] using hminus k
  exact ⟨(legal m).1, (legal m).2, scales m,
    prefixRows_common_split σ (i b) (i ∘ len) U V hUV a _ hbase choice m⟩

/-- The same nonzero geometric phase is read on either sheet at a single
finite place throughout the return tower. The input lengths are the
original lengths in an integral scale of the Pisot field. -/
theorem native_trap_has_common_prefix_period {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) {T : Finset (Overlap n)}
    (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {K : Type*} [Field K] [NumberField K] (b : NumberField.RingOfIntegers K)
    (arch : K →ₐ[ℚ] ℂ) (arch_eq : arch (b : K) = (β : ℂ))
    (stable : ∀ σ' : K →ₐ[ℚ] ℂ, σ' ≠ arch → ‖σ' (b : K)‖ < 1)
    (len : Fin n → NumberField.RingOfIntegers K)
    (hlen : ∀ a, arch (len a : K) = (ℓ a : ℂ)) (L : ℕ) :
    ∃ (q : ℕ) (P : Ideal (NumberField.RingOfIntegers K)),
      L < q ∧ P.IsMaximal ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      ∃ o ∈ T, Relation.ReflTransGen (σ.IsChild β ℓ) seed o ∧
        ∃ U V : List (Overlap n × (ℕ × ℕ)),
          σ.IndexedOverlapWalk β ℓ o U o ∧ σ.IndexedOverlapWalk β ℓ o V o ∧
          ∀ m : ℕ,
            let red := Ideal.Quotient.mk P
            let w := returnSwapTower U V m
            let digit (left : Bool) (e : Overlap n × (ℕ × ℕ)) :=
              if left then ((σ.img e.1.1).take e.2.1 |>.map len).sum
              else ((σ.img e.1.2.1).take e.2.2 |>.map len).sum
            let diff (left : Bool) := prefixTranslation (red b) (red ∘ digit left) w.1 -
              prefixTranslation (red b) (red ∘ digit left) w.2
            diff true = diff false ∧ diff true ≠ 0 := by
  classical
  let O := NumberField.RingOfIntegers K
  let f : O →+* ℂ := arch.toRingHom.comp (algebraMap O K)
  have fb : f b = (β : ℂ) := arch_eq
  have finj : Function.Injective f := arch.injective.comp NumberField.RingOfIntegers.coe_injective
  let digit (left : Bool) (e : Overlap n × (ℕ × ℕ)) : O :=
    if left then ((σ.img e.1.1).take e.2.1 |>.map len).sum
    else ((σ.img e.1.2.1).take e.2.2 |>.map len).sum
  let phys (left : Bool) (e : Overlap n × (ℕ × ℕ)) : ℝ :=
    if left then pos ℓ (σ.img e.1.1) e.2.1 else pos ℓ (σ.img e.1.2.1) e.2.2
  have fmap (w : List (Overlap n × (ℕ × ℕ))) (left : Bool) :
      f (prefixTranslation b (digit left) w) = ((prefixTranslation β (phys left) w : ℝ) : ℂ) := by
    have hp (e : Overlap n × (ℕ × ℕ)) : f (digit left e) = (phys left e : ℂ) := by
      have castSum (xs : List ℝ) : Complex.ofReal xs.sum = (xs.map Complex.ofReal).sum :=
        map_list_sum Complex.ofRealHom xs
      cases left <;>
        simp [digit, phys, pos, map_list_sum, castSum, List.map_map, Function.comp_def,
          show ∀ a, f (len a) = _ from hlen]
    induction w with
    | nil => simp [prefixTranslation]
    | cons e w ih => simp only [prefixTranslation, map_add, map_mul, map_pow,
        hp, ih, fb, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  obtain ⟨o, ho, hreach, _, U, V, hu, hv, hU, hlenUV, hne, heq, _⟩ :=
    σ.exists_trap_returnPrefixComparison hβ hℓ hT hs
  let Δ (left : Bool) := prefixTranslation b (digit left) U - prefixTranslation b (digit left) V
  have Δmap (left : Bool) : f (Δ left) =
      ((prefixTranslation β (phys left) U - prefixTranslation β (phys left) V : ℝ) : ℂ) := by
    simp only [Δ, map_sub, fmap, Complex.ofReal_sub]
  have Δne : Δ true ≠ 0 := by
    intro h
    have hm := Δmap true
    rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero] at hm
    exact hne (sub_eq_zero.mp hm)
  have Δeq : Δ true = Δ false := by
    apply finj
    rw [Δmap, Δmap]
    exact congrArg Complex.ofReal heq
  have expands : 1 < ‖arch (b : K)‖ := by
    rw [arch_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hβ)]
    exact hβ
  obtain ⟨q, P, hq, htwo, hprime, hP, horder, havoid⟩ :=
    Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_exists_residue_prime_order_avoiding
      b arch expands stable (max L U.length) {Δ true} (by simpa using Δne)
  let red := Ideal.Quotient.mk P
  let _ : P.IsMaximal := hP
  let _ := Ideal.Quotient.field P
  have hΔ : red (Δ true) ≠ 0 := havoid _ (Finset.mem_singleton_self _)
  refine ⟨q, P, (le_max_left _ _).trans_lt hq, hP, horder, o, ho, hreach, U, V, hu, hv, fun m => ?_⟩
  let b' := red b
  have hfactor : (returnSwapFactor U.length m).eval₂ (Int.castRingHom _) b' ≠ 0 := by
    intro hz
    have hp := returnSwapFactor_pow_eq_one_of_eval_zero b' U.length m hz
    have hd : q ∣ 2 ^ m * U.length := by rwa [← horder, orderOf_dvd_iff_pow_eq_one]
    rcases hprime.dvd_mul.mp hd with hd | hd
    · exact (not_le_of_gt htwo) (Nat.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow hd))
    · exact (not_le_of_gt ((le_max_right _ _).trans_lt hq)) (Nat.le_of_dvd hU hd)
  have ht (left : Bool) := prefixTranslation_swapTower b' (red ∘ digit left) U V hlenUV m
  dsimp only at ht ⊢
  rw [ht true, ht false, ← prefixTranslation_map, ← prefixTranslation_map,
    ← prefixTranslation_map, ← prefixTranslation_map, ← map_sub, ← map_sub]
  change _ * red (Δ true) = _ * red (Δ false) ∧ _ * red (Δ true) ≠ 0
  exact ⟨by rw [Δeq], mul_ne_zero hfactor hΔ⟩

end Foundations.FiniteAdelicCarrier.Fourier

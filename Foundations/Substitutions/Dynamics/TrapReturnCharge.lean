import Foundations.Substitutions.Dynamics.PisotPrimitive

/-!
# Returns absorb every charge in the cut-free branch

Let `N` be any additive abelian group (finite quotients such as `ℤ[β]/I` included),
`χ : ℤⁿ →+ N`, `h : letters → N`, and let a child-closed set `T` carry the charge
`Q(o) = χ(D o) + h(x) - h(y)` (`D o` the integer lift of the displacement) with
`Q c = ζ (Q o)` along children.

If `T` has no left-aligned node `(a, b, 0)` (the cut-free branch), the charge vanishes at every
real seed: cuts inside trap regions are interior to tiles of the other word, so
`h(next) - h(cur) = χ(e_cur)` along deep windows; primitivity puts the whole seed supertile `w`
in such a window; then `ψ(c) = h(w[c]) - χ(Parikh(w<c))` is constant and the seed charge equals
`h(w[r₁]) - h(w[r₂]) = 0` because the return joins equal letters.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Parikh vector of the first `c` letters. -/
def pv (w : List (Fin n)) (c : ℕ) : Fin n → ℤ := fun a => ((w.take c).count a : ℤ)

theorem lam_pv (ℓ : Fin n → ℝ) (w : List (Fin n)) (c : ℕ) :
    ∑ a, ℓ a * ((pv w c a : ℤ) : ℝ) = pos ℓ w c := by
  rw [pos_eq_count]; simp [pv]

theorem pv_succ (w : List (Fin n)) (c : ℕ) (hc : c < w.length) :
    pv w (c + 1) = pv w c + Pi.single w[c] 1 := by
  funext a
  simp only [pv, Pi.add_apply, count_take_succ w a c hc, Pi.single_apply]
  by_cases h : a = w[c] <;> simp [h]

/-- Two tiles at consecutive positions are consecutive. -/
theorem index_succ_of_pos {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) (X : List (Fin n)) {t₁ t₂ : ℕ}
    (h₁ : t₁ < X.length) (h₂ : t₂ < X.length)
    (he : pos ℓ X t₂ = pos ℓ X t₁ + ℓ X[t₁]) : t₂ = t₁ + 1 := by
  have hs := pos_succ ℓ X t₁ h₁
  rcases lt_trichotomy t₂ (t₁ + 1) with h | h | h
  · have := pos_mono ℓ hpos X (show t₂ ≤ t₁ by omega); linarith [hpos X[t₁]]
  · exact h
  · have := pos_strictMono ℓ hpos X h (by omega); linarith

theorem iter_add_tile {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (p q : ℕ) (b : Fin n)
    (t₀ : ℕ) (ht₀ : t₀ < (σ.iter p b).length) (c : ℕ)
    (hc : c < (σ.iter q (σ.iter p b)[t₀]).length) :
    ∃ s, ∃ hs : s < (σ.iter (p + q) b).length,
      (σ.iter (p + q) b)[s] = (σ.iter q (σ.iter p b)[t₀])[c] ∧
        pos ℓ (σ.iter (p + q) b) s =
          β ^ q * pos ℓ (σ.iter p b) t₀ + pos ℓ (σ.iter q (σ.iter p b)[t₀]) c := by
  have := flatMap_tile_mk ℓ (σ.iter q) (β ^ q) (σ.len_iter hℓ q) (σ.iter p b) t₀ c ht₀ hc
  rw [← iter_add] at this
  exact this

/-- **Windows contain the seed supertile.**  For primitive `σ`, every window of length
`2 β^{p+q} Σℓ` in `σᵐ(x)` (`m ≥ p + q`) contains a full copy of `σ^q(a)` for every `a`. -/
theorem window_contains_iter {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {p : ℕ} (hprim : ∀ a b, a ∈ σ.iter p b) (q : ℕ) (a : Fin n) {m : ℕ} (hm : p + q ≤ m)
    (x : Fin n) (P : ℝ) (h0 : 0 ≤ P)
    (hPW : P + 2 * β ^ (p + q) * ∑ b, ℓ b ≤ len ℓ (σ.iter m x)) :
    ∃ B, P ≤ B ∧ B + len ℓ (σ.iter q a) ≤ P + 2 * β ^ (p + q) * ∑ b, ℓ b ∧
      ∀ c (hc : c < (σ.iter q a).length), ∃ t, ∃ ht : t < (σ.iter m x).length,
        (σ.iter m x)[t] = (σ.iter q a)[c] ∧ pos ℓ (σ.iter m x) t = B + pos ℓ (σ.iter q a) c := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + (p + q) := ⟨m - (p + q), by omega⟩
  set Z := σ.iter r x
  have hf : ∀ b, len ℓ (σ.iter (p + q) b) = β ^ (p + q) * ℓ b := σ.len_iter hℓ (p + q)
  have hβp : 0 < β ^ (p + q) := pow_pos hβ _
  set S := ∑ b, ℓ b
  have hS : ∀ b, ℓ b ≤ S := fun b =>
    Finset.single_le_sum (fun a _ => (hℓ.1 a).le) (Finset.mem_univ b)
  have hlenX : len ℓ (σ.iter (r + (p + q)) x) = β ^ (p + q) * len ℓ Z := by
    rw [iter_add, len_flatMap ℓ _ _ hf]
  rw [hlenX] at hPW
  set t := P + β ^ (p + q) * S
  have hSpos : 0 < S := Finset.sum_pos (fun a _ => hℓ.1 a) (Finset.univ_nonempty_iff.2 ⟨x⟩)
  have ht0 : pos ℓ Z 0 ≤ t / β ^ (p + q) := by rw [pos_zero]; positivity
  have htL : t / β ^ (p + q) < pos ℓ Z Z.length := by
    rw [pos_length, div_lt_iff₀ hβp]
    have : 0 < β ^ (p + q) * S := by positivity
    linarith
  obtain ⟨i, -, hi, hil, hir⟩ := exists_tile_of_mem ℓ hℓ.1 Z ht0 htL
  rw [pos_succ ℓ Z i hi] at hir
  have hil' : β ^ (p + q) * pos ℓ Z i ≤ t := by rwa [le_div_iff₀ hβp, mul_comm] at hil
  have hir' : t < β ^ (p + q) * pos ℓ Z i + β ^ (p + q) * ℓ Z[i] := by
    rw [div_lt_iff₀ hβp] at hir; linarith
  obtain ⟨t₀, ht₀, hta⟩ := List.mem_iff_getElem.1 (hprim a Z[i])
  have hpt₀ := pos_succ ℓ (σ.iter p Z[i]) t₀ ht₀
  have hlt₀ := pos_le_len ℓ hℓ.1 (σ.iter p Z[i]) (t₀ + 1)
  rw [σ.len_iter hℓ p] at hlt₀
  refine ⟨β ^ (p + q) * pos ℓ Z i + β ^ q * pos ℓ (σ.iter p Z[i]) t₀, ?_, ?_, ?_⟩
  · have := pos_nonneg ℓ hℓ.1 (σ.iter p Z[i]) t₀
    have := hS Z[i]
    have : 0 ≤ β ^ q * pos ℓ (σ.iter p Z[i]) t₀ := by positivity
    linear_combination hir' + mul_le_mul_of_nonneg_left (hS Z[i]) hβp.le + this - (rfl : t = P + β ^ (p + q) * S)
  · rw [σ.len_iter hℓ q, ← hta]
    have h3 : β ^ q * (pos ℓ (σ.iter p Z[i]) t₀ + ℓ (σ.iter p Z[i])[t₀]) ≤
        β ^ q * (β ^ p * ℓ Z[i]) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hβ q).le
    have h4 : β ^ q * (β ^ p * ℓ Z[i]) = β ^ (p + q) * ℓ Z[i] := by rw [pow_add]; ring
    have h5 := mul_le_mul_of_nonneg_left (hS Z[i]) hβp.le
    linear_combination hil' + h3 + h4 + h5 + (rfl : t = P + β ^ (p + q) * S)
  · rw [σ.iter_add r (p + q) x]
    intro c hc
    have hc' : c < (σ.iter q (σ.iter p Z[i])[t₀]).length := by rw [hta]; exact hc
    obtain ⟨s, hs, hse, hsp⟩ := σ.iter_add_tile hℓ p q Z[i] t₀ ht₀ c hc'
    obtain ⟨t', ht', he, hp⟩ := flatMap_tile_mk ℓ (σ.iter (p + q)) (β ^ (p + q)) hf Z i s hi hs
    refine ⟨t', ht', ?_, ?_⟩
    · rw [he, hse]; congr 1 <;> simp [hta]
    · rw [hp, hsp]
      have : pos ℓ (σ.iter q (σ.iter p Z[i])[t₀]) c = pos ℓ (σ.iter q a) c := by rw [hta]
      rw [this]; ring

section Charge

/-- `descendant` for cocycles with values in any type, `Q c = ζ (Q o)`. -/
theorem descendant_gen {α : Type*} {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (Q : Overlap n → α) (ζ : α → α) (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → Q c = ζ (Q o))
    (o : Overlap n) (ho : o ∈ T) (m : ℕ) (i k : ℕ) (hi : i < (σ.iter m o.1).length)
    (hk : k < (σ.iter m o.2.1).length)
    (hov : IsOverlap ℓ ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i)) :
    ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) ∈ T ∧
    Q ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) = ζ^[m] (Q o) := by
  induction m generalizing i k with
  | zero =>
    have hi0 : i = 0 := by simpa [iter] using hi
    have hk0 : k = 0 := by simpa [iter] using hk
    subst hi0; subst hk0
    simp only [iter, pow_zero, one_mul, pos_zero, add_zero, sub_zero, List.getElem_cons_zero,
      Function.iterate_zero, id]
    exact ⟨ho, trivial⟩
  | succ m ih =>
    obtain ⟨i₀, j, hi₀, hj, hxe, hxp⟩ := flatMap_tile ℓ σ.img β (σ.len_img hℓ) _ i hi
    obtain ⟨k₀, j₂, hk₀, hj₂, hye, hyp⟩ := flatMap_tile ℓ σ.img β (σ.len_img hℓ) _ k hk
    set X := σ.iter m o.1
    set Y := σ.iter m o.2.1
    set U := β ^ m * o.2.2 + pos ℓ Y k₀ - pos ℓ X i₀ with hU
    have hc : (σ.iter (m + 1) o.1)[i] = (σ.img X[i₀])[j] := hxe
    have hd : (σ.iter (m + 1) o.2.1)[k] = (σ.img Y[k₀])[j₂] := hye
    have hu : β ^ (m + 1) * o.2.2 + pos ℓ (σ.iter (m + 1) o.2.1) k - pos ℓ (σ.iter (m + 1) o.1) i
        = β * U + pos ℓ (σ.img Y[k₀]) j₂ - pos ℓ (σ.img X[i₀]) j := by
      rw [show pos ℓ (σ.iter (m + 1) o.2.1) k = β * pos ℓ Y k₀ + pos ℓ (σ.img Y[k₀]) j₂ from hyp,
        show pos ℓ (σ.iter (m + 1) o.1) i = β * pos ℓ X i₀ + pos ℓ (σ.img X[i₀]) j from hxp, hU]
      ring
    rw [hc, hd, hu] at hov ⊢
    obtain ⟨hx0, hx1⟩ := σ.img_tile_bounds hℓ X[i₀] j hj
    obtain ⟨hy0, hy1⟩ := σ.img_tile_bounds hℓ Y[k₀] j₂ hj₂
    have hpar : IsOverlap ℓ (X[i₀], Y[k₀], U) := by
      obtain ⟨h1, h2⟩ := hov
      constructor
      · have : β * U < β * ℓ X[i₀] := by simp only at h1; linarith
        exact lt_of_mul_lt_mul_left this hβ.le
      · have : β * (-ℓ Y[k₀]) < β * U := by simp only at h2; linarith
        simpa using lt_of_mul_lt_mul_left this hβ.le
    obtain ⟨hmem, hQv⟩ := ih i₀ k₀ hi₀ hk₀ hpar
    have hchild : σ.IsChild β ℓ (X[i₀], Y[k₀], U)
        ((σ.img X[i₀])[j], (σ.img Y[k₀])[j₂], β * U + pos ℓ (σ.img Y[k₀]) j₂ -
          pos ℓ (σ.img X[i₀]) j) :=
      ⟨j, j₂, hj, hj₂, rfl, hov⟩
    refine ⟨hT _ hmem _ hchild, ?_⟩
    rw [hQ _ hmem _ hchild, hQv, Function.iterate_succ_apply']

variable {N : Type*} [AddCommGroup N]

/-- **The local rule.**  In the cut-free branch, a cut of `X` interior to a trap region lies
inside a `Y`-tile, and charge conservation across it gives `h(next) - h(cur) = χ(e_cur)`. -/
theorem charge_rule {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (hinj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnoal : ∀ a b, (a, b, (0 : ℝ)) ∉ T)
    (χ : (Fin n → ℤ) →+ N) (h : Fin n → N) (ζ : N → N) (D : Overlap n → Fin n → ℤ)
    (hD : ∀ o ∈ T, ∑ a, ℓ a * ((D o a : ℤ) : ℝ) = o.2.2)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c →
      χ (D c) + h c.1 - h c.2.1 = ζ (χ (D o) + h o.1 - h o.2.1))
    (o : Overlap n) (ho : o ∈ T) (m t : ℕ) (ht1 : t + 1 < (σ.iter m o.1).length)
    (hq1 : max 0 (β ^ m * o.2.2) < pos ℓ (σ.iter m o.1) (t + 1))
    (hq2 : pos ℓ (σ.iter m o.1) (t + 1) < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1)) :
    h (σ.iter m o.1)[t + 1] - h (σ.iter m o.1)[t] = χ (Pi.single (σ.iter m o.1)[t] 1) := by
  set X := σ.iter m o.1
  set Y := σ.iter m o.2.1
  set v := β ^ m * o.2.2
  set q := pos ℓ X (t + 1)
  have ht : t < X.length := by omega
  have hY0 : pos ℓ Y 0 ≤ q - v := by
    rw [pos_zero]; linarith [le_max_right 0 v]
  have hYL : q - v < pos ℓ Y Y.length := by rw [pos_length]; linarith
  obtain ⟨k, -, hk, hkl, hkr⟩ := exists_tile_of_mem ℓ hℓ.1 Y hY0 hYL
  have hstrict : pos ℓ Y k < q - v := by
    rcases lt_or_eq_of_le hkl with hl | he
    · exact hl
    · exfalso
      exact hnoal _ _ (σ.aligned_node_of_common_cut hℓ hβ T hT o ho m (t + 1) k ht1 hk
        (by simp only [q] at he; linarith))
  have hsX := pos_succ ℓ X t ht
  have hsY := pos_succ ℓ Y k hk
  have hov1 : IsOverlap ℓ (X[t], Y[k], v + pos ℓ Y k - pos ℓ X t) :=
    ⟨by simp only; linarith, by simp only; linarith [hℓ.1 X[t]]⟩
  have hov2 : IsOverlap ℓ (X[t + 1], Y[k], v + pos ℓ Y k - pos ℓ X (t + 1)) :=
    ⟨by simp only; linarith [hℓ.1 X[t + 1]], by simp only; linarith⟩
  set Q : Overlap n → N := fun o => χ (D o) + h o.1 - h o.2.1
  obtain ⟨hm1, hq1'⟩ := σ.descendant_gen hℓ hβ T hT Q ζ hQ o ho m t k ht hk hov1
  obtain ⟨hm2, hq2'⟩ := σ.descendant_gen hℓ hβ T hT Q ζ hQ o ho m (t + 1) k ht1 hk hov2
  have hQeq := hq1'.trans hq2'.symm
  -- the lifts differ by `e_{X[t]}`
  have hDd : D (X[t + 1], Y[k], v + pos ℓ Y k - pos ℓ X (t + 1)) =
      D (X[t], Y[k], v + pos ℓ Y k - pos ℓ X t) - Pi.single X[t] 1 := by
    have h1 := hD _ hm1
    have h2 := hD _ hm2
    simp only at h1 h2
    have := hinj (D (X[t + 1], Y[k], v + pos ℓ Y k - pos ℓ X (t + 1)) -
      (D (X[t], Y[k], v + pos ℓ Y k - pos ℓ X t) - Pi.single X[t] 1)) (by
      simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, h1, h2]
      simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith)
    exact sub_eq_zero.1 this
  have hDd' : D ((σ.iter m o.1)[t + 1], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) (t + 1)) =
      D ((σ.iter m o.1)[t], (σ.iter m o.2.1)[k],
        β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) t) -
        Pi.single (σ.iter m o.1)[t] 1 := hDd
  simp only [Q] at hQeq
  rw [hDd', map_sub] at hQeq
  have e2 : ∀ A B C E F : N, A + B - C = A - E + F - C → F - B = E := by
    intro A B C E F hh
    have : F - B - E = (A - E + F - C) - (A + B - C) := by abel
    rw [← hh, sub_self] at this
    exact sub_eq_zero.1 this
  exact e2 _ _ _ _ _ hQeq

/-- **Returns absorb every charge (cut-free branch).**  Let `T` be child-closed with no
left-aligned node, `σ` primitive, `Λ` injective.  For any additive group `N`, `χ : ℤⁿ →+ N`,
`h`, `ζ`, and integer lifts `D` (`Λ (D o) = u`), if `χ(D) + h(x) - h(y)` is carried to
`ζ(·)` along children, then it vanishes at every real seed
`(w[i], w[j], pos j - (pos r₁ - pos r₂) - pos i)` of `w = σᵏ(a)` with `w[r₁] = w[r₂]`. -/
theorem returns_absorb_charge {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 1 < β)
    (hinj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (hprim : ∃ p, ∀ a b, a ∈ σ.iter p b)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnoal : ∀ a b, (a, b, (0 : ℝ)) ∉ T)
    (χ : (Fin n → ℤ) →+ N) (h : Fin n → N) (ζ : N → N) (D : Overlap n → Fin n → ℤ)
    (hD : ∀ o ∈ T, ∑ a, ℓ a * ((D o a : ℤ) : ℝ) = o.2.2)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c →
      χ (D c) + h c.1 - h c.2.1 = ζ (χ (D o) + h o.1 - h o.2.1))
    (k : ℕ) (a : Fin n) (i j r₁ r₂ : ℕ) (hi : i < (σ.iter k a).length)
    (hj : j < (σ.iter k a).length) (hr₁ : r₁ < (σ.iter k a).length)
    (hr₂ : r₂ < (σ.iter k a).length) (hret : (σ.iter k a)[r₁] = (σ.iter k a)[r₂])
    (hseed : ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i) ∈ T)
    (hov : IsOverlap ℓ ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i)) :
    χ (D ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i)) +
      h (σ.iter k a)[i] - h (σ.iter k a)[j] = 0 := by
  obtain ⟨p, hp⟩ := hprim
  set w := σ.iter k a
  set o₀ : Overlap n := (w[i], w[j], pos ℓ w j - (pos ℓ w r₁ - pos ℓ w r₂) - pos ℓ w i)
  have hβ0 : 0 < β := by linarith
  -- Step 1: the local rule along `w`
  have hrule : ∀ c (hc : c + 1 < w.length), h w[c + 1] - h w[c] = χ (Pi.single w[c] 1) := by
    intro c hc
    obtain ⟨hux, huy⟩ := hov
    set u := o₀.2.2
    replace hux : u < ℓ w[i] := hux
    replace huy : -ℓ w[j] < u := huy
    set S := ∑ b, ℓ b
    have hSpos : 0 < S :=
      Finset.sum_pos (fun b _ => hℓ.1 b) (Finset.univ_nonempty_iff.2 ⟨a⟩)
    set W := 2 * β ^ (p + k) * S
    have hW0 : 0 < W := by positivity
    set L := min (ℓ w[i]) (u + ℓ w[j]) - max 0 u with hL
    have hL0 : 0 < L := by
      rw [hL, sub_pos, lt_min_iff]
      exact ⟨max_lt (hℓ.1 _) hux, max_lt (by linarith) (by linarith [hℓ.1 w[j]])⟩
    obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (W / L) hβ
    set m := m₀ + (p + k)
    have hβm : W ≤ β ^ m * L := by
      have h1 : β ^ m₀ ≤ β ^ m := pow_le_pow_right₀ hβ.le (by omega)
      have h2 : W < β ^ m₀ * L := by rwa [div_lt_iff₀ hL0] at hm₀
      linarith [mul_le_mul_of_nonneg_right h1 hL0.le]
    have hβm0 : 0 < β ^ m := pow_pos hβ0 m
    set P := β ^ m * max 0 u
    have hPX : P + W ≤ len ℓ (σ.iter m o₀.1) := by
      rw [σ.len_iter hℓ]
      have : L ≤ ℓ w[i] - max 0 u := by rw [hL]; linarith [min_le_left (ℓ w[i]) (u + ℓ w[j])]
      show β ^ m * max 0 u + W ≤ β ^ m * ℓ w[i]
      linarith [mul_le_mul_of_nonneg_left this hβm0.le]
    have hPY : P + W ≤ β ^ m * u + len ℓ (σ.iter m o₀.2.1) := by
      rw [σ.len_iter hℓ]
      have : L ≤ u + ℓ w[j] - max 0 u := by rw [hL]; linarith [min_le_right (ℓ w[i]) (u + ℓ w[j])]
      show β ^ m * max 0 u + W ≤ β ^ m * u + β ^ m * ℓ w[j]
      linarith [mul_le_mul_of_nonneg_left this hβm0.le]
    obtain ⟨B, hPB, hBW, htile⟩ := σ.window_contains_iter hℓ hβ0 hp k a (by omega) o₀.1 P
      (by positivity) hPX
    have hc0 : c < w.length := by omega
    obtain ⟨t₁, ht₁, he₁, hp₁⟩ := htile c hc0
    obtain ⟨t₂, ht₂, he₂, hp₂⟩ := htile (c + 1) hc
    have hsw := pos_succ ℓ w c hc0
    have ht₂eq : t₂ = t₁ + 1 := index_succ_of_pos hℓ.1 _ ht₁ ht₂ (by rw [hp₂, hp₁, he₁, hsw]; ring)
    subst ht₂eq
    have hwpos : 0 < pos ℓ w (c + 1) := by rw [hsw]; linarith [pos_nonneg ℓ hℓ.1 w c, hℓ.1 w[c]]
    have hwlt : pos ℓ w (c + 1) < len ℓ w := by
      rw [← pos_length]; exact pos_strictMono ℓ hℓ.1 w (by omega) le_rfl
    have hmax : max 0 (β ^ m * o₀.2.2) = P := by
      show max 0 (β ^ m * u) = β ^ m * max 0 u
      rw [mul_max_of_nonneg _ _ hβm0.le, mul_zero]
    have hr := σ.charge_rule hℓ hβ0 hinj T hT hnoal χ h ζ D hD hQ o₀ hseed m t₁ ht₂
      (by rw [hmax, hp₂]; linarith) (by rw [hp₂]; linarith)
    rwa [he₂, he₁] at hr
  -- Step 2: the phase `ψ` is constant along `w`
  have hψ : ∀ c (hc : c < w.length), h w[c] - χ (pv w c) = h (w[0]'(by omega)) - χ (pv w 0) := by
    intro c hc
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [← ih (by omega), pv_succ w c (by omega), map_add]
      have := hrule c hc
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
  -- Step 3: the lift of the seed
  have hDseed : D o₀ = pv w j - pv w r₁ + pv w r₂ - pv w i := by
    have h1 := hD o₀ hseed
    apply sub_eq_zero.1
    apply hinj
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, lam_pv]
    simp only [o₀] at h1
    rw [h1]; ring
  -- Step 4: the charge telescopes to `h w[r₁] - h w[r₂] = 0`
  show χ (D o₀) + h w[i] - h w[j] = 0
  have E1 := (hψ j hj).trans (hψ i hi).symm
  have E2 := (hψ r₁ hr₁).trans (hψ i hi).symm
  have E3 := (hψ r₂ hr₂).trans (hψ i hi).symm
  have c1 : χ (pv w j) = h w[j] - (h w[i] - χ (pv w i)) := by rw [← E1]; abel
  have c2 : χ (pv w r₁) = h w[r₁] - (h w[i] - χ (pv w i)) := by rw [← E2]; abel
  have c3 : χ (pv w r₂) = h w[r₂] - (h w[i] - χ (pv w i)) := by rw [← E3]; abel
  have hret' : h w[r₁] = h w[r₂] := congrArg h hret
  rw [hDseed, map_sub, map_add, map_sub, c1, c2, c3, hret']
  abel

/-- **Invertible Pisot, cut-free branch: every abelian charge of a real trap vanishes.**
`returns_absorb_charge` with `Λ`-injectivity and primitivity derived from `InvertiblePisot`. The
values may lie in any additive group `N` (finite quotients `ℤ[β]/I`, `ℤ/p`, …). -/
theorem invertiblePisot_returns_absorb_charge (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnoal : ∀ a b, (a, b, (0 : ℝ)) ∉ T)
    (χ : (Fin n → ℤ) →+ N) (h : Fin n → N) (ζ : N → N) (D : Overlap n → Fin n → ℤ)
    (hD : ∀ o ∈ T, ∑ a, ℓ a * ((D o a : ℤ) : ℝ) = o.2.2)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c →
      χ (D c) + h c.1 - h c.2.1 = ζ (χ (D o) + h o.1 - h o.2.1))
    (k : ℕ) (a : Fin n) (i j r₁ r₂ : ℕ) (hi : i < (σ.iter k a).length)
    (hj : j < (σ.iter k a).length) (hr₁ : r₁ < (σ.iter k a).length)
    (hr₂ : r₂ < (σ.iter k a).length) (hret : (σ.iter k a)[r₁] = (σ.iter k a)[r₂])
    (hseed : ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i) ∈ T)
    (hov : IsOverlap ℓ ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i)) :
    χ (D ((σ.iter k a)[i], (σ.iter k a)[j], pos ℓ (σ.iter k a) j -
      (pos ℓ (σ.iter k a) r₁ - pos ℓ (σ.iter k a) r₂) - pos ℓ (σ.iter k a) i)) +
      h (σ.iter k a)[i] - h (σ.iter k a)[j] = 0 :=
  σ.returns_absorb_charge hℓ hP.2.1 (σ.lam_injective_of_invertiblePisot hσ hP hℓ)
    (σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive hσ)) T hT hnoal χ h ζ D hD hQ
    k a i j r₁ r₂ hi hj hr₁ hr₂ hret hseed hov

end Charge

end Subst

end PisotSpec

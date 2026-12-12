import Foundations.Substitutions.Dynamics.TwoLetterChain

/-!
# The recursion step for two-path loops

`step_bound`: let `X, Y` be words with offset `E`, level-`k` indices `i₀ ≤ i₁ ≤ |X|`, `j₀ ≤ j₁ ≤ |Y|`, connectors
`c₀ = E + q_{j₀} − p_{i₀}`, `c₁ = E + q_{j₁} − p_{i₁}` of norm `≤ K`. At the next level (`X' = σX`, `Y' = σY`,
`E' = M E`) take indices inside the image ranges, at most `B` away from their ends. Then the loop areas satisfy
`|Λ' − det(M) Λ| ≤ C(K, B, M)`.
-/

namespace PisotSpec

namespace TwoLetter

variable (σ : Subst 2)

/-- Entry norm of the incidence matrix. -/
def mnorm : ℤ := |mat2 σ.img 0 0| + |mat2 σ.img 0 1| + |mat2 σ.img 1 0| + |mat2 σ.img 1 1|

theorem norm1_mulM (v : ℤ × ℤ) : norm1 (mulM σ.img v) ≤ mnorm σ * norm1 v := by
  unfold norm1 mulM mnorm
  have h1 := abs_add_le (mat2 σ.img 0 0 * v.1) (mat2 σ.img 0 1 * v.2)
  have h2 := abs_add_le (mat2 σ.img 1 0 * v.1) (mat2 σ.img 1 1 * v.2)
  simp only [abs_mul] at h1 h2
  nlinarith [abs_nonneg (mat2 σ.img 0 0), abs_nonneg (mat2 σ.img 0 1), abs_nonneg (mat2 σ.img 1 0),
    abs_nonneg (mat2 σ.img 1 1), abs_nonneg v.1, abs_nonneg v.2]

theorem norm1_add_le (u v : ℤ × ℤ) : norm1 (u + v) ≤ norm1 u + norm1 v := by
  unfold norm1; simp only [Prod.fst_add, Prod.snd_add]
  linarith [abs_add_le u.1 v.1, abs_add_le u.2 v.2]

theorem norm1_neg (u : ℤ × ℤ) : norm1 (-u) = norm1 u := by simp [norm1]

theorem norm1_sub_le (u v : ℤ × ℤ) : norm1 (u - v) ≤ norm1 u + norm1 v := by
  rw [sub_eq_add_neg]; exact (norm1_add_le _ _).trans (by rw [norm1_neg])

theorem lnorm_append (u v : List (ℤ × ℤ)) : lnorm (u ++ v) = lnorm u + lnorm v := by
  induction u with
  | nil => simp [lnorm]
  | cons a u ih => simp [lnorm, ih]; ring

theorem lnorm_map_step (U : List (Fin 2)) : lnorm (U.map step) = U.length := by
  induction U with
  | nil => simp [lnorm]
  | cons a U ih =>
    simp only [List.map_cons, lnorm, ih, List.length_cons]
    fin_cases a <;> simp [norm1, step] <;> ring

theorem lnorm_rpath (V : List (Fin 2)) : lnorm (rpath V) = V.length := by
  have h : ∀ l : List (ℤ × ℤ), lnorm l.reverse = lnorm l := by
    intro l; induction l with
    | nil => simp [lnorm]
    | cons a l ih => simp [lnorm_append, lnorm, ih]; ring
  have h2 : ∀ l : List (ℤ × ℤ), lnorm (l.map Neg.neg) = lnorm l := by
    intro l; induction l with
    | nil => simp [lnorm]
    | cons a l ih => simp [lnorm, ih, norm1_neg]
  simp [rpath, h, h2, lnorm_map_step]

theorem lnorm_single (v : ℤ × ℤ) : lnorm [v] = norm1 v := by simp [lnorm]

/-- **The recursion step.** -/
theorem step_bound (X Y : List (Fin 2)) (E : ℤ × ℤ) (i₀ i₁ j₀ j₁ i₀' i₁' j₀' j₁' : ℕ) (K B : ℤ)
    (hi : i₀ ≤ i₁) (hi₁ : i₁ ≤ X.length) (hj : j₀ ≤ j₁) (hj₁ : j₁ ≤ Y.length)
    (a₀ : iota σ X i₀ ≤ i₀') (a₁ : i₀' ≤ i₁') (a₂ : i₁' ≤ iota σ X i₁)
    (b₀ : iota σ Y j₀ ≤ j₀') (b₁ : j₀' ≤ j₁') (b₂ : j₁' ≤ iota σ Y j₁)
    (ha₀ : (i₀' : ℤ) - iota σ X i₀ ≤ B) (ha₂ : (iota σ X i₁ : ℤ) - i₁' ≤ B)
    (hb₀ : (j₀' : ℤ) - iota σ Y j₀ ≤ B) (hb₂ : (iota σ Y j₁ : ℤ) - j₁' ≤ B)
    (hc₀ : norm1 (E + vert 0 Y j₀ - vert 0 X i₀) ≤ K) (hc₁ : norm1 (E + vert 0 Y j₁ - vert 0 X i₁) ≤ K) :
    |larea (loopOf (seg (X.flatMap σ.img) i₀' i₁') (seg (Y.flatMap σ.img) j₀' j₁')
        (mulM σ.img E + vert 0 (Y.flatMap σ.img) j₁' - vert 0 (X.flatMap σ.img) i₁')
        (mulM σ.img E + vert 0 (Y.flatMap σ.img) j₀' - vert 0 (X.flatMap σ.img) i₀'))
      - det2 σ.img * larea (loopOf (seg X i₀ i₁) (seg Y j₀ j₁) (E + vert 0 Y j₁ - vert 0 X i₁)
        (E + vert 0 Y j₀ - vert 0 X i₀))|
      ≤ 2 * K * (|larea (ipath σ.img 0)| + |larea (ipath σ.img 1)|) + 2 * (2 * B + mnorm σ * K) ^ 2 := by
  set X' := X.flatMap σ.img
  set Y' := Y.flatMap σ.img
  set c₀ := E + vert 0 Y j₀ - vert 0 X i₀
  set c₁ := E + vert 0 Y j₁ - vert 0 X i₁
  have hX'l : iota σ X i₁ ≤ X'.length := iota_le σ X i₁
  have hY'l : iota σ Y j₁ ≤ Y'.length := iota_le σ Y j₁
  -- the image loop and its split
  have hsU : (seg X i₀ i₁).flatMap σ.img = seg X' (iota σ X i₀) (iota σ X i₁) := (segment_image σ X hi).symm
  have hsV : (seg Y j₀ j₁).flatMap σ.img = seg Y' (iota σ Y j₀) (iota σ Y j₁) := (segment_image σ Y hj).symm
  have hU := seg_split X' a₀ a₁ a₂
  have hV := seg_split Y' b₀ b₁ b₂
  -- connectors map to connectors
  have hMc₁ : mulM σ.img c₁ = mulM σ.img E + vert 0 Y' (iota σ Y j₁) - vert 0 X' (iota σ X i₁) := by
    simp only [c₁, sub_eq_add_neg, mulM_add, mulM_neg, vert_image σ X i₁ hi₁, vert_image σ Y j₁ hj₁]
  have hMc₀ : mulM σ.img c₀ = mulM σ.img E + vert 0 Y' (iota σ Y j₀) - vert 0 X' (iota σ X i₀) := by
    simp only [c₀, sub_eq_add_neg, mulM_add, mulM_neg, vert_image σ X i₀ (by omega), vert_image σ Y j₀ (by omega)]
  -- image law
  have himg := larea_loopOf_image σ (seg X i₀ i₁) (seg Y j₀ j₁) c₁ c₀
  rw [hsU, hsV, hU, hV] at himg
  -- trimming
  have hclosed : vsum ((seg X' (iota σ X i₀) i₀' ++ seg X' i₀' i₁' ++ seg X' i₁' (iota σ X i₁)).map step)
      + mulM σ.img c₁ = mulM σ.img c₀ +
        vsum ((seg Y' (iota σ Y j₀) j₀' ++ seg Y' j₀' j₁' ++ seg Y' j₁' (iota σ Y j₁)).map step) := by
    rw [← hU, ← hV, vsum_seg X' (a₀.trans (a₁.trans a₂)) hX'l, vsum_seg Y' (b₀.trans (b₁.trans b₂)) hY'l, hMc₁, hMc₀]
    abel
  have htrim := larea_loopOf_trim _ _ _ _ _ _ _ _ hclosed
  -- the inner connectors are the next-level connectors
  have e1 : vsum ((seg X' i₁' (iota σ X i₁)).map step) + mulM σ.img c₁ - vsum ((seg Y' j₁' (iota σ Y j₁)).map step)
      = mulM σ.img E + vert 0 Y' j₁' - vert 0 X' i₁' := by
    rw [vsum_seg X' a₂ hX'l, vsum_seg Y' b₂ hY'l, hMc₁]; abel
  have e0 : mulM σ.img c₀ + vsum ((seg Y' (iota σ Y j₀) j₀').map step) - vsum ((seg X' (iota σ X i₀) i₀').map step)
      = mulM σ.img E + vert 0 Y' j₀' - vert 0 X' i₀' := by
    rw [vsum_seg X' a₀ (a₁.trans (a₂.trans hX'l)), vsum_seg Y' b₀ (b₁.trans (b₂.trans hY'l)), hMc₀]; abel
  rw [e1, e0] at htrim
  -- combine
  rw [htrim] at himg
  -- bounds
  set E₁ := rpath (seg Y' (iota σ Y j₀) j₀') ++ [-mulM σ.img c₀] ++ (seg X' (iota σ X i₀) i₀').map step
  set E₂ := (seg X' i₁' (iota σ X i₁)).map step ++ [mulM σ.img c₁] ++ rpath (seg Y' j₁' (iota σ Y j₁))
  have hnE₁ : lnorm E₁ ≤ 2 * B + mnorm σ * K := by
    simp only [E₁, lnorm_append, lnorm_rpath, lnorm_single, norm1_neg, lnorm_map_step,
      seg_length X' a₀ (a₁.trans (a₂.trans hX'l)), seg_length Y' b₀ (b₁.trans (b₂.trans hY'l))]
    have := norm1_mulM σ c₀
    have hm : 0 ≤ mnorm σ := by unfold mnorm; positivity
    push_cast [Nat.cast_sub a₀, Nat.cast_sub b₀]
    nlinarith
  have hnE₂ : lnorm E₂ ≤ 2 * B + mnorm σ * K := by
    simp only [E₂, lnorm_append, lnorm_rpath, lnorm_single, lnorm_map_step,
      seg_length X' a₂ hX'l, seg_length Y' b₂ hY'l]
    have := norm1_mulM σ c₁
    have hm : 0 ≤ mnorm σ := by unfold mnorm; positivity
    push_cast [Nat.cast_sub a₂, Nat.cast_sub b₂]
    nlinarith
  have hE₁ := (larea_le_norm E₁).trans (pow_le_pow_left₀ (lnorm_nonneg _) hnE₁ 2)
  have hE₂ := (larea_le_norm E₂).trans (pow_le_pow_left₀ (lnorm_nonneg _) hnE₂ 2)
  -- the correction: count difference = c₀ − c₁
  have hcorr : |((seg X i₀ i₁).map fun a => larea (ipath σ.img a)).sum -
      ((seg Y j₀ j₁).map fun b => larea (ipath σ.img b)).sum|
      ≤ 2 * K * (|larea (ipath σ.img 0)| + |larea (ipath σ.img 1)|) := by
    rw [sum_map_letter, sum_map_letter, vsum_seg X hi hi₁, vsum_seg Y hj hj₁]
    set d := (vert 0 X i₁ - vert 0 X i₀) - (vert 0 Y j₁ - vert 0 Y j₀) with hd
    have hdc : d = c₀ - c₁ := by simp only [hd, c₀, c₁]; abel
    have hdn : norm1 d ≤ 2 * K := by rw [hdc]; linarith [norm1_sub_le c₀ c₁]
    have : (vert 0 X i₁ - vert 0 X i₀).1 * larea (ipath σ.img 0) + (vert 0 X i₁ - vert 0 X i₀).2 * larea (ipath σ.img 1)
        - ((vert 0 Y j₁ - vert 0 Y j₀).1 * larea (ipath σ.img 0) + (vert 0 Y j₁ - vert 0 Y j₀).2 * larea (ipath σ.img 1))
        = d.1 * larea (ipath σ.img 0) + d.2 * larea (ipath σ.img 1) := by
      simp only [hd, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]
    unfold norm1 at hdn
    calc |d.1 * larea (ipath σ.img 0) + d.2 * larea (ipath σ.img 1)|
        ≤ |d.1| * |larea (ipath σ.img 0)| + |d.2| * |larea (ipath σ.img 1)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * K * (|larea (ipath σ.img 0)| + |larea (ipath σ.img 1)|) := by
          nlinarith [abs_nonneg d.1, abs_nonneg d.2, abs_nonneg (larea (ipath σ.img 0)),
            abs_nonneg (larea (ipath σ.img 1))]
  -- final
  have hfin : larea (loopOf (seg X' i₀' i₁') (seg Y' j₀' j₁') (mulM σ.img E + vert 0 Y' j₁' - vert 0 X' i₁')
        (mulM σ.img E + vert 0 Y' j₀' - vert 0 X' i₀')) - det2 σ.img * larea (loopOf (seg X i₀ i₁) (seg Y j₀ j₁) c₁ c₀)
      = (((seg X i₀ i₁).map fun a => larea (ipath σ.img a)).sum -
          ((seg Y j₀ j₁).map fun b => larea (ipath σ.img b)).sum) - larea E₁ - larea E₂ := by
    linarith [himg]
  rw [hfin]
  calc |_ - larea E₁ - larea E₂| ≤ |((seg X i₀ i₁).map fun a => larea (ipath σ.img a)).sum -
          ((seg Y j₀ j₁).map fun b => larea (ipath σ.img b)).sum| + |larea E₁| + |larea E₂| := by
        have := abs_sub _ (larea E₂); have := abs_sub (((seg X i₀ i₁).map fun a => larea (ipath σ.img a)).sum -
          ((seg Y j₀ j₁).map fun b => larea (ipath σ.img b)).sum) (larea E₁)
        linarith [abs_sub (((seg X i₀ i₁).map fun a => larea (ipath σ.img a)).sum -
          ((seg Y j₀ j₁).map fun b => larea (ipath σ.img b)).sum - larea E₁) (larea E₂)]
    _ ≤ _ := by linarith

end TwoLetter

end PisotSpec

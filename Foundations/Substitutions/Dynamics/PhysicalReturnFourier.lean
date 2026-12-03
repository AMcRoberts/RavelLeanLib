import Foundations.Substitutions.Dynamics.PhysicalCycleRecutting
import Foundations.FiniteAdelicCarrier.FourierCocycle
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv

/-! Moving circle harmonics and the exact boundary row on the literal
return strips. Division by physical frequency makes the boundary row
extend to the Perron length row at zero. -/

namespace Foundations.FiniteAdelicCarrier.Fourier

open PisotSpec PisotSpec.Subst Matrix
open scoped Topology

variable {n : ℕ} (σ : Subst n)

def physicalFrequency (ℓ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := fun a => t * ℓ a

theorem physical_pair (ℓ : Fin n → ℝ) (t : ℝ) (D : Fin n → ℤ) :
    pair (physicalFrequency ℓ t) D = t * ∑ a, ℓ a * (D a : ℝ) := by
  simp only [pair, physicalFrequency, Finset.mul_sum, mul_assoc]

theorem physical_pair_counts (ℓ : Fin n → ℝ) (t : ℝ) (w : List (Fin n)) :
    pair (physicalFrequency ℓ t) (ab w) = t * len ℓ w := by
  rw [physical_pair, ← sum_map_eq_ab]
  rfl

theorem tact_physicalFrequency {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (t : ℝ) :
    tact σ (physicalFrequency ℓ t) = physicalFrequency ℓ (β * t) := by
  funext a
  simp only [tact, physicalFrequency, mul_assoc, ← Finset.mul_sum, ← hℓ.2]
  ring

theorem tactN_physicalFrequency {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (t : ℝ) (r : ℕ) :
    tactN σ (physicalFrequency ℓ t) r = physicalFrequency ℓ (β ^ r * t) := by
  induction r generalizing t with
  | zero => simp [tactN]
  | succ r ih =>
    rw [tactN, tact_physicalFrequency σ hℓ, ih, pow_succ, mul_assoc]

/-- The boundary of each subdivided letter is the phase of its
endpoint minus the phase of its starting vertex. -/
noncomputable def wordBoundary (κ : Fin n → ℝ) : Fin n → ℂ :=
  fun a => ex (pair κ (Pi.single a 1)) - 1

theorem wordBoundary_transfer (κ : Fin n → ℝ) :
    wordBoundary κ ᵥ* fmat σ κ = wordBoundary (tact σ κ) := by
  funext a
  change ∑ b, (ex (pair κ (Pi.single b 1)) - 1) * ftr κ (σ.img a) b = _
  rw [ftr_edge_boundary, ab_img, ← pair_tact]
  rfl

theorem wordBoundary_annihilates_cycle (κ : Fin n → ℝ) (D : Fin n → ℤ)
    (x y : List (Fin n)) (counts : ab x = ab y) (period : ex (pair κ (ab x)) = 1) :
    wordBoundary κ ⬝ᵥ translatedChainFourier κ D x y = 0 :=
  translatedChainFourier_edge_boundary κ D x y counts period

theorem fprod_word (r : ℕ) (κ : Fin n → ℝ) (w : List (Fin n)) :
    ftr κ (w.flatMap (σ.iter r)) = fprod σ κ r *ᵥ ftr (tactN σ κ r) w := by
  induction r generalizing κ with
  | zero => simp [Subst.iter, fprod, tactN]
  | succ r ih =>
    have expand : w.flatMap (σ.iter (r + 1)) = (w.flatMap (σ.iter r)).flatMap σ.img := by
      rw [List.flatMap_assoc]
      rfl
    rw [expand, ftr_image, ih, mulVec_mulVec]
    rfl

theorem physical_fourier_inflation {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (t : ℝ) (D : Fin n → ℤ) (x y : List (Fin n)) (r : ℕ) :
    translatedChainFourier (physicalFrequency ℓ t) ((σ.mat ^ r) *ᵥ D)
        (x.flatMap (σ.iter r)) (y.flatMap (σ.iter r)) =
      fprod σ (physicalFrequency ℓ t) r *ᵥ
        translatedChainFourier (physicalFrequency ℓ (β ^ r * t)) D x y := by
  have physicalLength (r : ℕ) :
      (∑ a, ℓ a * (((σ.mat ^ r) *ᵥ D) a : ℝ)) = β ^ r * ∑ a, ℓ a * (D a : ℝ) := by
    induction r with
    | zero => simp [one_mulVec]
    | succ r ih =>
      rw [pow_succ' σ.mat, ← mulVec_mulVec, length_mulVec hℓ, ih, pow_succ' β, mul_assoc]
  have phase : pair (physicalFrequency ℓ t) ((σ.mat ^ r) *ᵥ D) =
      pair (physicalFrequency ℓ (β ^ r * t)) D := by
    rw [physical_pair, physical_pair, physicalLength]
    ring
  unfold translatedChainFourier
  rw [fprod_word, fprod_word, tactN_physicalFrequency σ hℓ, phase, mulVec_sub, mulVec_smul]

private theorem integer_ex (m : ℤ) : ex (m : ℝ) = 1 := by
  unfold ex
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (m : ℝ) : ℂ) =
      (m : ℤ) • (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast
        rw [zsmul_eq_mul]
        ring, zsmul_eq_mul, Complex.exp_int_mul]
  simp [Complex.exp_two_pi_mul_I]

/-- Physical harmonics follow the actual balanced recut via a unit phase
and the exact original Fourier matrix product. -/
theorem recut_physical_harmonic {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (x y x' y' c e : List (Fin n)) (D : Fin n → ℤ) (r : ℕ) (m : ℤ)
    (balanced : ab x = ab y) (width : 0 < len ℓ x)
    (plus : c ++ x' = x.flatMap (σ.iter r) ++ c)
    (minus : e ++ y' = y.flatMap (σ.iter r) ++ e) :
    let p := len ℓ x
    let κ := physicalFrequency ℓ ((m : ℝ) / (β ^ r * p))
    ex (pair κ (ab c)) •
        translatedChainFourier κ ((σ.mat ^ r) *ᵥ D + ab e - ab c) x' y' =
      fprod σ κ r *ᵥ translatedChainFourier (physicalFrequency ℓ ((m : ℝ) / p)) D x y := by
  dsimp only
  let t := (m : ℝ) / (β ^ r * len ℓ x)
  let κ := physicalFrequency ℓ t
  have period : ex (pair κ (ab (x.flatMap (σ.iter r)))) = 1 := by
    rw [show pair κ (ab (x.flatMap (σ.iter r))) = t * len ℓ (x.flatMap (σ.iter r)) from
      physical_pair_counts ℓ t _,
      len_flatMap ℓ (σ.iter r) (β ^ r) (σ.len_iter hℓ r)]
    have cancel : t * (β ^ r * len ℓ x) = (m : ℝ) := by
      dsimp [t]
      field_simp
    rw [cancel, integer_ex]
  have stable : ab (x.flatMap (σ.iter r)) = ab (y.flatMap (σ.iter r)) := by
    rw [iterWord_counts σ, iterWord_counts σ, balanced]
  have shift := translatedChainFourier_cyclic_change κ ((σ.mat ^ r) *ᵥ D)
    ((σ.mat ^ r) *ᵥ D + ab e - ab c) c e _ _ x' y' plus minus stable period (by abel)
  change ex (pair κ (ab c)) •
      translatedChainFourier κ ((σ.mat ^ r) *ᵥ D + ab e - ab c) x' y' = _
  rw [shift, physical_fourier_inflation σ hℓ]
  have scale : β ^ r * t = (m : ℝ) / len ℓ x := by
    dsimp [t]
    field_simp
  rw [scale]

/-- Divided-difference boundary, extended at zero by the derivative.
Keeping the common factor `2πi` avoids choosing a normalization of the
Perron row. -/
noncomputable def differentialBoundary (ℓ : Fin n → ℝ) (t : ℝ) : Fin n → ℂ :=
  fun a => dslope (fun s : ℝ => ex (s * ℓ a)) 0 t

private theorem phase_derivative (L : ℝ) :
    HasDerivAt (fun s : ℝ => ex (s * L))
      (2 * (Real.pi : ℂ) * Complex.I * (L : ℂ)) 0 := by
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (L : ℂ)
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasDerivAt
  have he := (h.const_mul C).cexp
  convert he using 1
  · funext s
    simp only [ex, Complex.ofReal_mul, C]
    congr 1
    ring
  · simp [C]

@[simp] theorem differentialBoundary_zero (ℓ : Fin n → ℝ) (a : Fin n) :
    differentialBoundary ℓ 0 a = 2 * (Real.pi : ℂ) * Complex.I * (ℓ a : ℂ) := by
  rw [differentialBoundary, dslope_same, (phase_derivative (ℓ a)).deriv]

theorem differentialBoundary_continuousAt_zero (ℓ : Fin n → ℝ) :
    ContinuousAt (differentialBoundary ℓ) 0 := by
  rw [continuousAt_pi]
  intro a
  exact continuousAt_dslope_same.mpr (phase_derivative (ℓ a)).differentiableAt

theorem differentialBoundary_of_ne_zero (ℓ : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    differentialBoundary ℓ t = t⁻¹ • wordBoundary (physicalFrequency ℓ t) := by
  funext a
  unfold differentialBoundary
  rw [dslope_of_ne _ ht]
  have unit : pair (physicalFrequency ℓ t) (Pi.single a 1) = t * ℓ a := by
    simp [pair, physicalFrequency, Pi.single_apply]
  simp [slope, wordBoundary, unit, ex_zero]

/-- Exact division of the boundary row transfers the full expanding
one-dimensional quotient at rate `β`. The balanced difference lives
in its kernel at every nonzero circular harmonic. -/
theorem differentialBoundary_transfer {β : ℝ} {ℓ : Fin n → ℝ}
    (hb : β ≠ 0) (hℓ : σ.LengthVec β ℓ) {t : ℝ} (ht : t ≠ 0) :
    differentialBoundary ℓ t ᵥ* fmat σ (physicalFrequency ℓ t) =
      β • differentialBoundary ℓ (β * t) := by
  rw [differentialBoundary_of_ne_zero ℓ ht,
    differentialBoundary_of_ne_zero ℓ (mul_ne_zero hb ht),
    smul_vecMul, wordBoundary_transfer, tact_physicalFrequency σ hℓ, smul_smul]
  congr 1
  field_simp

theorem differentialBoundary_annihilates_cycle (ℓ : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0)
    (D : Fin n → ℤ) (x y : List (Fin n)) (balanced : ab x = ab y)
    (period : ex (t * len ℓ x) = 1) :
    differentialBoundary ℓ t ⬝ᵥ translatedChainFourier (physicalFrequency ℓ t) D x y = 0 := by
  rw [differentialBoundary_of_ne_zero ℓ ht, smul_dotProduct, wordBoundary_annihilates_cycle,
    smul_zero]
  · exact balanced
  · rwa [physical_pair_counts]

/-- Project a vector to the given boundary kernel along one
coordinate. The formula is useful with both the moving and limiting
rows, using the same coordinate at each depth. -/
noncomputable def boundaryProjection (g : Fin n → ℂ) (a : Fin n)
    (x : Fin n → ℂ) : Fin n → ℂ :=
  x - ((g ⬝ᵥ x) / g a) • Pi.single a 1

theorem boundaryProjection_fixes (g : Fin n → ℂ) (a : Fin n) (x : Fin n → ℂ)
    (h : g ⬝ᵥ x = 0) : boundaryProjection g a x = x := by
  simp [boundaryProjection, h]

theorem boundaryProjection_removes (g : Fin n → ℂ) (a : Fin n) (x : Fin n → ℂ)
    (h : g a ≠ 0) : g ⬝ᵥ boundaryProjection g a x = 0 := by
  have basis : g ⬝ᵥ (Pi.single a 1 : Fin n → ℂ) = g a := by simp [dotProduct, Pi.single_apply]
  rw [boundaryProjection, dotProduct_sub, dotProduct_smul, basis, smul_eq_mul]
  field_simp
  ring

/-- Both charts use the same discarded line, so transporting through
any second chart forgets the first chart exactly. -/
theorem boundaryProjection_absorbs (g h : Fin n → ℂ) (a : Fin n) (x : Fin n → ℂ)
    (nonzero : g a ≠ 0) :
    boundaryProjection g a (boundaryProjection h a x) = boundaryProjection g a x := by
  have basis : g ⬝ᵥ (Pi.single a 1 : Fin n → ℂ) = g a := by simp [dotProduct, Pi.single_apply]
  unfold boundaryProjection
  rw [dotProduct_sub, dotProduct_smul, basis]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Rewrite the transfer in the fixed kernel of the Perron row. There
is no division by a small Fourier coefficient: the denominator tends
to the nonzero coordinate of the original length row. -/
theorem fixed_boundary_chart_transfer {β : ℝ} {ℓ : Fin n → ℝ}
    (hb : β ≠ 0) (hℓ : σ.LengthVec β ℓ) {t : ℝ} (ht : t ≠ 0) (a : Fin n)
    (denom : differentialBoundary ℓ (β * t) a ≠ 0) (x : Fin n → ℂ)
    (cycle : differentialBoundary ℓ (β * t) ⬝ᵥ x = 0) :
    let g := differentialBoundary ℓ 0
    differentialBoundary ℓ t ⬝ᵥ (fmat σ (physicalFrequency ℓ t) *ᵥ x) = 0 ∧
    boundaryProjection g a (fmat σ (physicalFrequency ℓ t) *ᵥ x) =
      boundaryProjection g a (fmat σ (physicalFrequency ℓ t) *ᵥ
        boundaryProjection (differentialBoundary ℓ (β * t)) a (boundaryProjection g a x)) := by
  dsimp only
  constructor
  · rw [dotProduct_mulVec, differentialBoundary_transfer σ hb hℓ ht,
      smul_dotProduct, cycle, smul_zero]
  · rw [boundaryProjection_absorbs _ _ a x denom, boundaryProjection_fixes _ a x cycle]

theorem ftr_physical_from_positions (ℓ : Fin n → ℝ) (t : ℝ)
    (w : List (Fin n)) (a : Fin n) :
    ftr (physicalFrequency ℓ t) w a =
      ∑ i : Fin w.length, if w[i] = a then ex (t * pos ℓ w i) else 0 := by
  induction w with
  | nil => simp [ftr]
  | cons b w ih =>
    let terms (i : Fin (w.length + 1)) : ℂ :=
      if (b :: w)[i] = a then ex (t * pos ℓ (b :: w) i) else 0
    change _ = ∑ i, terms i
    rw [Fin.sum_univ_succ terms]
    dsimp only [terms]
    simp only [ftr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    have head : (Pi.single b (1 : ℂ) : Fin n → ℂ) a =
        if (b :: w)[(0 : Fin (b :: w).length)] = a
        then ex (t * pos ℓ (b :: w) (0 : Fin (b :: w).length)) else 0 := by
      simp [Pi.single_apply, Subst.pos_zero, ex_zero, eq_comm]
    have edge : pair (physicalFrequency ℓ t) (Pi.single b 1) = t * ℓ b := by
      simp [pair, physicalFrequency, Pi.single_apply]
    rw [head, edge, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have label : (b :: w)[i.succ] = w[i] := by rfl
    have offset : pos ℓ (b :: w) i.succ = ℓ b + pos ℓ w i := by
      change ((List.take (i.val + 1) (b :: w)).map ℓ).sum = _
      simp [pos]
    rw [label, offset, mul_add, ex_add]
    by_cases same : w[i] = a <;> simp [same]

/-- An actual history supplies the phase of the physical offset, so the
harmonic reads precisely the two labelled point sums on their circle. -/
theorem realized_physical_harmonic_from_positions {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) {o : Overlap n} {D : Fin n → ℤ}
    (phase : HistoryPhase σ (β := β) (ℓ := ℓ) o D)
    (t : ℝ) (x y : List (Fin n)) (a : Fin n) :
    translatedChainFourier (physicalFrequency ℓ t) D x y a =
      (∑ i : Fin x.length, if x[i] = a then ex (t * pos ℓ x i) else 0) -
      (∑ j : Fin y.length, if y[j] = a then ex (t * (o.2.2 + pos ℓ y j)) else 0) := by
  simp only [translatedChainFourier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ftr_physical_from_positions, physical_pair, historyPhase_has_length σ hℓ phase]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, ex_add]
  by_cases same : y[j] = a <;> simp [same]

private theorem continuous_physical_word (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    Continuous (fun t : ℝ => ftr (physicalFrequency ℓ t) w) := by
  rw [continuous_pi_iff]
  intro a
  simp only [ftr_physical_from_positions]
  apply continuous_finsetSum
  intro i _
  change Continuous (fun t : ℝ => if w[i] = a then ex (t * pos ℓ w i) else 0)
  by_cases same : w[i] = a
  · simp only [same, if_true, ex]
    fun_prop
  · simpa only [if_neg same] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))

theorem continuous_physical_matrix (ℓ : Fin n → ℝ) :
    Continuous (fun t : ℝ => fmat σ (physicalFrequency ℓ t)) := by
  apply continuous_matrix
  intro i j
  exact (continuous_pi_iff.mp (continuous_physical_word ℓ (σ.img j))) i

theorem physical_matrix_zero (ℓ : Fin n → ℝ) :
    fmat σ (physicalFrequency ℓ 0) = σ.mat.map (Int.castRingHom ℂ) := by
  ext a b
  dsimp only [fmat, Matrix.map_apply, mat]
  rw [show physicalFrequency ℓ 0 = 0 by funext i; simp [physicalFrequency], ftr_zero_counts]
  rfl

/-- On a fixed transverse input the change of boundary coordinates
converges to the original incidence action on the Perron kernel. -/
theorem fixed_boundary_operator_limit {β : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : σ.LengthVec β ℓ) (a : Fin n) (x : Fin n → ℂ)
    (transverse : differentialBoundary ℓ 0 ⬝ᵥ x = 0) :
    Filter.Tendsto
      (fun t : ℝ => boundaryProjection (differentialBoundary ℓ 0) a
        (fmat σ (physicalFrequency ℓ t) *ᵥ boundaryProjection (differentialBoundary ℓ (β * t)) a x))
      (𝓝 0) (𝓝 (σ.mat.map (Int.castRingHom ℂ) *ᵥ x)) := by
  let g := differentialBoundary ℓ 0
  have gNonzero : g a ≠ 0 := by
    dsimp [g]
    rw [differentialBoundary_zero]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (hℓ.1 a).ne')
  have gh : ContinuousAt (fun t : ℝ => differentialBoundary ℓ (β * t)) 0 := by
    have scale : ContinuousAt (fun t : ℝ => β * t) 0 := by fun_prop
    exact (differentialBoundary_continuousAt_zero ℓ).comp_of_eq scale (mul_zero _)
  have quotient : ContinuousAt (fun t : ℝ => (differentialBoundary ℓ (β * t) ⬝ᵥ x) /
      differentialBoundary ℓ (β * t) a) 0 := by
    apply ContinuousAt.div
    · unfold dotProduct
      apply tendsto_finsetSum Finset.univ
      intro i _
      exact ((continuousAt_pi.mp gh) i).mul continuousAt_const
    · exact (continuousAt_pi.mp gh) a
    · simpa only [mul_zero] using gNonzero
  have input : ContinuousAt
      (fun t : ℝ => boundaryProjection (differentialBoundary ℓ (β * t)) a x) 0 :=
    continuousAt_const.sub (quotient.smul continuousAt_const)
  have mat : ContinuousAt (fun t : ℝ => fmat σ (physicalFrequency ℓ t)) 0 :=
    (continuous_physical_matrix σ ℓ).continuousAt
  have matInput : ContinuousAt (fun t : ℝ => fmat σ (physicalFrequency ℓ t) *ᵥ
      boundaryProjection (differentialBoundary ℓ (β * t)) a x) 0 := by
    rw [continuousAt_pi]
    intro i
    unfold Matrix.mulVec dotProduct
    apply tendsto_finsetSum Finset.univ
    intro j _
    exact ((continuousAt_pi.mp ((continuousAt_pi.mp mat) i)) j).mul ((continuousAt_pi.mp input) j)
  have output :
      ContinuousAt (fun t : ℝ => boundaryProjection g a (fmat σ (physicalFrequency ℓ t) *ᵥ
        boundaryProjection (differentialBoundary ℓ (β * t)) a x)) 0 := by
    have inner : ContinuousAt (fun t => g ⬝ᵥ (fmat σ (physicalFrequency ℓ t) *ᵥ
        boundaryProjection (differentialBoundary ℓ (β * t)) a x)) 0 := by
      unfold dotProduct
      apply tendsto_finsetSum Finset.univ
      intro i _
      exact continuousAt_const.mul ((continuousAt_pi.mp matInput) i)
    exact matInput.sub ((inner.div_const (g a)).smul continuousAt_const)
  have invariant : g ⬝ᵥ (σ.mat.map (Int.castRingHom ℂ) *ᵥ x) = 0 := by
    have row : g ᵥ* σ.mat.map (Int.castRingHom ℂ) = (β : ℂ) • g := by
      funext b
      simp only [g, vecMul, dotProduct, differentialBoundary_zero, Matrix.map_apply,
        Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul]
      have h := congrArg (fun u : ℝ => (u : ℂ)) (hℓ.2 b)
      push_cast at h
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [← h]
      ring
    rw [dotProduct_mulVec, row, smul_dotProduct, transverse, smul_zero]
  have outZero : boundaryProjection g a (fmat σ (physicalFrequency ℓ 0) *ᵥ
      boundaryProjection (differentialBoundary ℓ (β * 0)) a x) =
      σ.mat.map (Int.castRingHom ℂ) *ᵥ x := by
    rw [mul_zero, physical_matrix_zero σ ℓ, boundaryProjection_fixes _ _ _ transverse,
      boundaryProjection_fixes _ _ _ invariant]
  simpa only [outZero] using output.tendsto

end Foundations.FiniteAdelicCarrier.Fourier

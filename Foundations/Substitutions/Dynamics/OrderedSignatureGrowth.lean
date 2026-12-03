import Foundations.Substitutions.Dynamics.OrderedSignatureReversalSpectrum
import Foundations.Substitutions.Dynamics.PhysicalReturnCycle

/-! Quantitative restrictions from the original tensor and the child
transfer of a closed balanced-pair family. -/
namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution Matrix Finset Polynomial
open scoped IntermediateField

variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

/-- A nonzero leading signature forces a tensor product of genuine
original eigenvalues into the balanced child transfer. -/
theorem nonzero_signature_intertwiner_eigenrow {K : Type*} [Field K]
    (M W : Matrix A A K) (roots : A → K) (basis : W.det ≠ 0)
    (row : W * M = diagonal roots * W)
    (C : Matrix V V K) (d : ℕ) (H : Matrix (Fin d → A) V K) (signal : H ≠ 0)
    (inter : wordTensor M d * H = H * C) :
    ∃ (u : Fin d → A) (f : V → K), f ≠ 0 ∧ f ᵥ* C = (∏ i, roots (u i)) • f ∧
      ∃ coeff : (Fin d → A) → K, f = coeff ᵥ* H := by
  let U := wordTensor W d
  let B := wordTensor M d
  let D := diagonal (fun u : Fin d → A => ∏ i, roots (u i))
  have tensorRow : U * B = D * U := by
    rw [← wordTensor_mul, row, wordTensor_mul, wordTensor_diagonal]
  let F := U * H
  have Fsignal : F ≠ 0 := by
    intro zero
    apply signal
    ext i j
    have column : U *ᵥ (fun k => H k j) = U *ᵥ (0 : (Fin d → A) → K) := by
      funext k
      change F k j = _
      rw [zero, Matrix.zero_apply, mulVec_zero]
      rfl
    have disappear := wordTensor_mulVec_injective W basis d column
    exact congrFun disappear i
  have edge : F * C = D * F := by
    change (U * H) * C = D * (U * H)
    rw [Matrix.mul_assoc, ← inter, ← Matrix.mul_assoc, tensorRow, Matrix.mul_assoc]
  obtain ⟨u, nonzero⟩ : ∃ u, (fun j => F u j) ≠ 0 := by
    by_contra! all
    apply Fsignal
    ext i j
    exact congrFun (all i) j
  refine ⟨u, fun j => F u j, nonzero, ?_, ⟨U.row u, rfl⟩⟩
  funext j
  have m := congrFun (congrFun edge u) j
  rwa [Matrix.diagonal_mul] at m

/-- Positive child length conservation bounds the modulus of a
nonzero left eigenrow. Working on the left avoids a change of basis
or any assumption of reversibility. -/
theorem weighted_left_eigenrow_bound (C : Matrix V V ℤ)
    (mass : V → ℝ) (beta : ℝ)
    (nonnegative : ∀ i j, 0 ≤ C i j) (positive : ∀ i, 0 < mass i)
    (balance : ∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j)
    (lambda : ℂ) (f : V → ℂ) (signal : f ≠ 0)
    (row : f ᵥ* C.map (Int.castRingHom ℂ) = lambda • f) :
    ‖lambda‖ ≤ beta := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! all
    exact signal (funext all)
  let r (v : V) := ‖f v‖ / mass v
  obtain ⟨j, _, maxj⟩ := (univ : Finset V).exists_max_image r ⟨v, mem_univ _⟩
  have bound (i : V) : ‖f i‖ ≤ r j * mass i :=
    (div_le_iff₀ (positive i)).mp (maxj i (mem_univ _))
  have peak : r j * mass j = ‖f j‖ := div_mul_cancel₀ _ (positive j).ne'
  have pos : 0 < r j := (div_pos (norm_pos_iff.mpr hv) (positive v)).trans_le (maxj v (mem_univ _))
  have left : ‖lambda‖ * ‖f j‖ ≤ beta * ‖f j‖ := by
    have hj := congrFun row j
    change (∑ i, f i * ((C i j : ℤ) : ℂ)) = lambda * f j at hj
    rw [← norm_mul, ← hj, ← peak]
    calc
      _ ≤ ∑ i, ‖f i * ((C i j : ℤ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i, ‖f i‖ * (C i j : ℝ) := by
        apply sum_congr rfl
        intro i _
        rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast nonnegative i j)]
      _ ≤ ∑ i, r j * (mass i * (C i j : ℝ)) := by
        apply sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (bound i) (by exact_mod_cast nonnegative i j)
      _ = beta * (r j * mass j) := by rw [← mul_sum, balance]; ring
  exact le_of_mul_le_mul_right left (by rw [← peak]; exact mul_pos pos (positive j))

/-- Each complex embedding of an algebraic child eigenrow obeys the
same exact length bound. -/
theorem embedded_left_eigenrow_bound {K : Type*} [Field K]
    (C : Matrix V V ℤ) (mass : V → ℝ) (beta : ℝ)
    (nonnegative : ∀ i j, 0 ≤ C i j) (positive : ∀ i, 0 < mass i)
    (balance : ∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j)
    (place : K →+* ℂ) (lambda : K) (f : V → K) (signal : f ≠ 0)
    (row : f ᵥ* C.map (Int.castRingHom K) = lambda • f) :
    ‖place lambda‖ ≤ beta := by
  let g (v : V) := place (f v)
  have nonzero : g ≠ 0 := by
    intro gone
    apply signal
    funext v
    apply place.injective
    change g v = place 0
    have vanishes := congrFun gone v
    change g v = 0 at vanishes
    exact vanishes.trans (map_zero place).symm
  apply weighted_left_eigenrow_bound C mass beta nonnegative positive balance _ g nonzero
  funext j
  have e := congrArg (fun z : K => place z) (congrFun row j)
  simpa [g, vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using e

/-- Give one original tensor eigenvalue and retain all of its actual
child eigenrows and its bounds at the conjugate places. -/
theorem weighted_signature_eigenproduct {K : Type*} [Field K] [Algebra ℚ K]
    (M : Matrix A A ℤ) (W : Matrix A A K) (roots : A → K) (basis : W.det ≠ 0)
    (rows : W * M.map (Int.castRingHom K) = diagonal roots * W)
    (C : Matrix V V ℤ) (mass : V → ℝ) (beta : ℝ)
    (nonnegative : ∀ i j, 0 ≤ C i j) (positive : ∀ v, 0 < mass v)
    (balance : ∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j)
    (place : K →ₐ[ℚ] ℂ) (d : ℕ) (H : Matrix (Fin d → A) V ℤ) (signal : H ≠ 0)
    (inter : wordTensor M d * H = H * C) :
    ∃ (u : Fin d → A) (f : V → K), f ≠ 0 ∧
      f ᵥ* C.map (Int.castRingHom K) = (∏ i, roots (u i)) • f ∧
      (∀ g : K ≃ₐ[ℚ] K, ‖place (g (∏ i, roots (u i)))‖ ≤ beta) ∧
      ∃ coeff : (Fin d → A) → K, f = coeff ᵥ* H.map (Int.castRingHom K) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let cast := Int.castRingHom K
  have notzero : H.map cast ≠ 0 := by
    intro zero
    apply signal
    ext i j
    have eq := congrFun (congrFun zero i) j
    change (H i j : K) = 0 at eq
    change H i j = 0
    exact_mod_cast eq
  have interK : wordTensor (M.map cast) d * H.map cast = H.map cast * C.map cast := by
    have matrixEq := congrArg (fun D : Matrix (Fin d → A) V ℤ => D.map cast) inter
    simpa only [Matrix.map_mul, wordTensor_map] using matrixEq
  obtain ⟨u, f, fsignal, eigen, coefficients⟩ :=
    nonzero_signature_intertwiner_eigenrow (M.map cast) W roots basis rows (C.map cast) d
      (H.map cast) notzero interK
  exact ⟨u, f, fsignal, eigen, (fun g =>
    embedded_left_eigenrow_bound C mass beta nonnegative positive balance
      (place.toRingHom.comp g.toRingHom) _ f fsignal eigen), coefficients⟩

/-- A family with a nonzero leading signature at degree `d` and
exact positive child-length conservation must obey the integer-power
bound `|det M|^d ≤ β^n`. No reversal or boundedness hypothesis is used. -/
theorem weighted_signature_degree_bound
    (M : Matrix A A ℤ) {beta : ℝ} (pisot : PisotSpec.IsPisotPoly M.charpoly beta)
    (irr : Irreducible (M.charpoly.map (Int.castRingHom ℚ))) (det : M.det ≠ 0)
    (C : Matrix V V ℤ) (mass : V → ℝ) (nonnegative : ∀ i j, 0 ≤ C i j)
    (positive : ∀ v, 0 < mass v)
    (balance : ∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j)
    (d : ℕ) (H : Matrix (Fin d → A) V ℤ) (signal : H ≠ 0)
    (inter : wordTensor M d * H = H * C) :
    |(M.det : ℝ)| ^ d ≤ beta ^ Fintype.card A := by
  classical
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let K := P.SplittingField
  let _ : Normal ℚ K := Polynomial.SplittingField.instNormal P
  let place : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have split : (P.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P
  obtain ⟨W, r, basis, rows, inj, roots⟩ := left_eigenrows_of_irreducible_splitting M irr split
  have determinant := eigenrows_product_eq_incidence_det M W r basis rows
  obtain ⟨perron, _, fullRoots, _, contracting, normEq⟩ :=
    pisot_splitting_root_data M pisot irr det split r inj roots determinant place
  obtain ⟨u, _, _, _, tupleBound, _⟩ :=
    weighted_signature_eigenproduct M W r basis rows C mass beta nonnegative positive balance
      place d H signal inter
  let a (i : A) := Fintype.card {j : Fin d // u j = i}
  have grouped : (∏ i, r i ^ a i) = ∏ j, r (u j) := by
    simpa only [a, Finset.prod_const, Finset.card_univ] using Fintype.prod_fiberwise' u r
  have total : (∑ i, a i) = d := by
    simpa only [a, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Nat.cast_id] using (Fintype.sum_fiberwise' u (fun _ => (1 : ℕ)))
  have bound (g : K ≃ₐ[ℚ] K) : ‖place (g (∏ i, r i ^ a i))‖ ≤ beta := by
    rw [grouped]
    exact tupleBound g
  have norm_ge : 1 ≤ ∏ i, ‖place (r i)‖ := by
    rw [normEq]
    exact_mod_cast Int.one_le_abs det
  have alg : IsAlgebraic ℚ (r perron) := Algebra.IsAlgebraic.isAlgebraic _
  have hd := Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_tensor_degree_bound
    r place.toRingHom perron a inj alg fullRoots
    (fun i different => (contracting i different).le) norm_ge beta bound
  change (∏ i, ‖place (r i)‖) ^ (∑ i, a i) ≤ beta ^ Fintype.card A at hd
  rwa [normEq, total] at hd

/-- In the unit case, bounded conjugate magnitudes leave only
finitely many tensor products across all degrees. The same complete
set of roots can be removed twice without changing the value. -/
theorem unit_pisot_tensor_products_finite {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]
    (roots : A → K) (place : K →+* ℂ) (perron : A) (beta : ℝ) (expands : 1 < beta)
    (distinct : Function.Injective roots) (algebraic : IsAlgebraic ℚ (roots perron))
    (listed : ∀ x : K, Polynomial.aeval x (minpoly ℚ (roots perron)) = 0 ↔ ∃ i, roots i = x)
    (stable : ∀ i, i ≠ perron → ‖place (roots i)‖ < 1)
    (normProd : (∏ i, ‖place (roots i)‖) = 1) (unit : (∏ i, roots i) ^ 2 = 1) :
    ∃ S : Finset K, ∀ a : A → ℕ,
      (∀ g : K ≃ₐ[ℚ] K, ‖place (g (∏ i, roots i ^ a i))‖ ≤ beta) →
      (∏ i, roots i ^ a i) ∈ S := by
  classical
  have present : (univ : Finset A).Nonempty := ⟨perron, mem_univ _⟩
  let stableNorm (i : A) := if i = perron then 0 else ‖place (roots i)‖
  obtain ⟨j, _, maxStable⟩ := (univ : Finset A).exists_max_image stableNorm present
  let rate := stableNorm j
  have rateNonnegative : 0 ≤ rate := by
    unfold rate stableNorm
    split_ifs <;> positivity
  have rateSmall : rate < 1 := by
    unfold rate stableNorm
    split_ifs with eq
    · norm_num
    · exact stable j eq
  have caps (i : A) (different : i ≠ perron) : ‖place (roots i)‖ ≤ rate := by
    simpa only [stableNorm, if_neg different] using maxStable i (mem_univ i)
  have bpos : 0 < beta := zero_lt_one.trans expands
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr bpos) rateSmall
  have kbound : beta * rate ^ k < 1 := by
    have h := mul_lt_mul_of_pos_left hk bpos
    rwa [mul_inv_cancel₀ bpos.ne'] at h
  let cap := k + 1
  let decode (v : (A → Fin cap) × Fin 2) : K :=
    (∏ i, roots i ^ (v.1 i).val) * (∏ i, roots i) ^ v.2.val
  refine ⟨(univ : Finset ((A → Fin cap) × Fin 2)).image decode, fun a bounded => ?_⟩
  obtain ⟨hi, _, top⟩ := (univ : Finset A).exists_max_image a present
  obtain ⟨lo, _, bottom⟩ := (univ : Finset A).exists_min_image a present
  have spread (i : A) : a hi - a i < cap := by
    by_cases eq : i = hi
    · subst i
      simp [cap]
    · have exactBound := Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_tensor_exponent_spread
        roots place perron i hi a distinct algebraic listed rate beta rateSmall.le bpos.le caps
        (fun j => top j (mem_univ j)) eq bounded
      rw [normProd, one_pow] at exactBound
      by_contra! h
      have diff : k ≤ a hi - a i := by dsimp [cap] at h; omega
      have u := pow_le_pow_of_le_one rateNonnegative rateSmall.le diff
      exact (not_le_of_gt ((mul_le_mul_of_nonneg_left u bpos.le).trans_lt kbound)) exactBound
  let small (i : A) : Fin cap := ⟨a i - a lo, by
    exact (Nat.sub_le_sub_right (top i (mem_univ i)) _).trans_lt (spread lo)⟩
  let sign : Fin 2 := ⟨a lo % 2, Nat.mod_lt _ (by decide)⟩
  apply mem_image.mpr
  refine ⟨(small,sign), mem_univ _, ?_⟩
  change (∏ i, roots i ^ (a i - a lo)) * (∏ i, roots i) ^ (a lo % 2) = _
  rw [← pow_eq_pow_mod (a lo) unit, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, Nat.sub_add_cancel (bottom i (mem_univ i))]

/-- One finite set from the original unit incidence applies to every
mass-conserving child transfer and every leading signature degree.
It is built before choosing the family or the degree. -/
theorem unit_incidence_signature_spectral_filter (M : Matrix A A ℤ) {beta : ℝ}
    (pisot : PisotSpec.IsPisotPoly M.charpoly beta)
    (irr : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (unit : |M.det| = 1) :
    let K := (M.charpoly.map (Int.castRingHom ℚ)).SplittingField
    ∃ S : Finset K, ∀ (C : Matrix V V ℤ) (mass : V → ℝ),
      (∀ i j, 0 ≤ C i j) → (∀ v, 0 < mass v) →
      (∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j) →
      ∀ (d : ℕ) (H : Matrix (Fin d → A) V ℤ), H ≠ 0 →
      wordTensor M d * H = H * C →
      ∃ lambda ∈ S, ∃ f : V → K, f ≠ 0 ∧
        f ᵥ* C.map (Int.castRingHom K) = lambda • f ∧
        ∃ coeff : (Fin d → A) → K, f = coeff ᵥ* H.map (Int.castRingHom K) := by
  classical
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let K := P.SplittingField
  let _ : Normal ℚ K := Polynomial.SplittingField.instNormal P
  let place : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have split : (P.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P
  obtain ⟨W, r, basis, rows, inj, roots⟩ := left_eigenrows_of_irreducible_splitting M irr split
  have det : M.det ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at unit
    omega
  have determinant := eigenrows_product_eq_incidence_det M W r basis rows
  obtain ⟨perron, _, fullRoots, _, contracting, normEq⟩ :=
    pisot_splitting_root_data M pisot irr det split r inj roots determinant place
  have alg : IsAlgebraic ℚ (r perron) := Algebra.IsAlgebraic.isAlgebraic _
  have normOne : (∏ i, ‖place.toRingHom (r i)‖) = 1 := by
    change (∏ i, ‖place (r i)‖) = 1
    rw [normEq]
    exact_mod_cast unit
  have sign : (∏ i, r i) ^ 2 = 1 := by
    rw [determinant]
    have sq : M.det ^ 2 = 1 := by rw [← sq_abs, unit, one_pow]
    exact_mod_cast sq
  obtain ⟨S, finite⟩ := unit_pisot_tensor_products_finite r place.toRingHom perron beta pisot.2.1
    inj alg fullRoots contracting normOne sign
  refine ⟨S, fun C mass hC hpos balance d H signal inter => ?_⟩
  obtain ⟨u, f, fsignal, signalRow, bounded, coeff⟩ :=
    weighted_signature_eigenproduct M W r basis rows C mass beta hC hpos balance
      place d H signal inter
  let a (i : A) := Fintype.card {j : Fin d // u j = i}
  have grouped : (∏ i, r i ^ a i) = ∏ j, r (u j) := by
    simpa only [a, Finset.prod_const, Finset.card_univ] using Fintype.prod_fiberwise' u r
  have hit := finite a (fun g => by rw [grouped]; exact bounded g)
  rw [grouped] at hit
  exact ⟨_,hit,f,fsignal,signalRow,coeff⟩

/-- The same finite unit test applies to the odd transfer when
reversing the sheets negates the actual signature. -/
theorem unit_incidence_signature_odd_spectral_filter (M : Matrix A A ℤ) {beta : ℝ}
    (pisot : PisotSpec.IsPisotPoly M.charpoly beta)
    (irr : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (unit : |M.det| = 1) :
    let K := (M.charpoly.map (Int.castRingHom ℚ)).SplittingField
    ∃ S : Finset K, ∀ (C : Matrix V V ℤ) (mass : V → ℝ),
      (∀ i j, 0 ≤ C i j) → (∀ v, 0 < mass v) →
      (∀ j, ∑ i, mass i * (C i j : ℝ) = beta * mass j) →
      ∀ (d : ℕ) (H : Matrix (Fin d → A) V ℤ) (swap : V → V),
        H ≠ 0 → (∀ u v, H u (swap v) = -H u v) →
        wordTensor M d * H = H * C →
        ∃ lambda ∈ S, ∃ f : V → K, f ≠ 0 ∧
          f ᵥ* C.map (Int.castRingHom K) = lambda • f ∧
          ∀ v, f (swap v) = -f v := by
  obtain ⟨S, filter⟩ := unit_incidence_signature_spectral_filter (V := V) M pisot irr unit
  refine ⟨S, fun C mass hC positive balance d H swap signal odd inter => ?_⟩
  obtain ⟨z, inS, f, survives, row, c, read⟩ :=
    filter C mass hC positive balance d H signal inter
  refine ⟨z,inS,f,survives,row,fun v => ?_⟩
  rw [read]
  simp only [vecMul, dotProduct, Matrix.map_apply, odd, map_neg, mul_neg, sum_neg_distrib]

open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Dynamics.CoincidenceObstruction

/-- Literal earliest-cut children conserve the full positive word
length after scaling. The row uses the exact occurrence count. -/
private theorem balanced_family_length_balance {n : ℕ} (sigma : PisotSpec.Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (T : Finset (List (Fin n) × List (Fin n)))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord sigma.img s.1)
      (substituteWord sigma.img s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2) (s : T) :
    (∑ v : T, (PisotSpec.Subst.len ell v.val.1) *
      (@List.count T instBEqOfDecidableEq v (actualBalancedChildren sigma.img T closed s) : ℝ)) =
        beta * PisotSpec.Subst.len ell s.val.1 := by
  let weight (v : T) := PisotSpec.Subst.len ell v.val.1
  have sumCounts (l : List T) :
      (∑ v : T, weight v * (@List.count T instBEqOfDecidableEq v l : ℝ)) =
        (l.map weight).sum := by
    classical
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true,
        List.map_cons, List.sum_cons]
      rw [ih, add_comm]
  rw [sumCounts]
  have flatten (l : List T) : (l.map weight).sum =
      PisotSpec.Subst.len ell (l.flatMap (fun v => v.val.1)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, PisotSpec.Subst.physicalLen_append, ← ih]
  rw [flatten, (actualBalancedChildren_reconstruct sigma.img T closed balanced s).1]
  exact PisotSpec.Subst.len_flatMap ell sigma.img beta (sigma.len_img lengths) _

/-- Exact degree cap for an actual closed balanced-pair family. A
nonunit determinant gives a finite cap even if its reversal counts
grow exponentially. All child weights are supplied by the source. -/
theorem actual_pisot_balanced_family_first_degree_norm_bound {n : ℕ} (sigma : PisotSpec.Subst n)
    {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (det : sigma.mat.det ≠ 0)
    (T : Finset (List (Fin n) × List (Fin n)))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord sigma.img s.1)
      (substituteWord sigma.img s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2)
    (nonempty : ∀ s ∈ T, s.1 ≠ [])
    (different : ∃ s ∈ T, s.1 ≠ s.2) :
    ∃ d : ℕ, 0 < d ∧ |(sigma.mat.det : ℝ)| ^ d ≤ beta ^ n ∧
      (∀ s ∈ T, ∀ q : List (Fin n), q.length < d → (terms s.1).count q = (terms s.2).count q) ∧
      ∃ s ∈ T, ∃ q : List (Fin n), q.length = d ∧ (terms s.1).count q ≠ (terms s.2).count q := by
  classical
  let x (s : T) := s.val.1
  let y (s : T) := s.val.2
  let children := actualBalancedChildren sigma.img T closed
  let C := Matrix.of (fun v s : T => (@List.count T instBEqOfDecidableEq v (children s) : ℤ))
  let mass (v : T) := PisotSpec.Subst.len ell (x v)
  obtain ⟨s, hs, unequal⟩ := different
  obtain ⟨d, a, q, hd, len, signal, lower⟩ :=
    first_detected_family_degree x y (show ∃ s : T, x s ≠ y s from ⟨⟨s,hs⟩,unequal⟩)
  let H := leadingSignatureMatrix x y d
  have Hnonzero : H ≠ 0 := by
    intro zero
    let u (i : Fin d) := q[Fin.cast len.symm i]
    have eq : List.ofFn u = q := by unfold u; subst d; simp
    have entry := congrFun (congrFun zero u) a
    change ((terms (x a)).count (List.ofFn u) : ℤ) -
      ((terms (y a)).count (List.ofFn u) : ℤ) = 0 at entry
    rw [eq] at entry
    exact signal (by exact_mod_cast sub_eq_zero.mp entry)
  have coeff0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro zero
    exact det (by rw [Matrix.det_eq_sign_charpoly_coeff, zero, mul_zero])
  have irred := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp
    (PisotSpec.irreducible_of_pisot pisot coeff0)
  have masses (s : T) : 0 < mass s := by
    change 0 < PisotSpec.Subst.len ell s.val.1
    have h := PisotSpec.Subst.pos_strictMono ell lengths.1 s.val.1
      (i := 0) (j := s.val.1.length) (List.length_pos_iff_ne_nil.mpr (nonempty s.val s.property)) le_rfl
    rwa [PisotSpec.Subst.pos_zero, PisotSpec.Subst.pos_length] at h
  have conservation (s : T) : ∑ v, mass v * (C v s : ℝ) = beta * mass s := by
    have h := balanced_family_length_balance sigma lengths T closed balanced s
    simpa only [mass, x, C, Matrix.of_apply, children, Int.cast_natCast] using h
  have inter : wordTensor sigma.mat d * H = H * C :=
    balanced_family_signature_intertwines sigma.img x y children d
      (fun s => (actualBalancedChildren_reconstruct sigma.img T closed balanced s).1.symm)
      (fun s => (actualBalancedChildren_reconstruct sigma.img T closed balanced s).2.symm) lower
  have bound := weighted_signature_degree_bound sigma.mat pisot irred det C mass
    (fun i j => Int.natCast_nonneg _) masses conservation d H Hnonzero inter
  refine ⟨d,hd,?_, fun s ps => lower ⟨s,ps⟩,a.val,a.property,q,len,signal⟩
  simpa only [Fintype.card_fin] using bound

end Foundations.Substitutions.Dynamics.SubstitutionMagnus

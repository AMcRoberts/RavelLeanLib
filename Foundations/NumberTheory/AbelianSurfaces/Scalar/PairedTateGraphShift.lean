/- Ravel Project, various models
A paired graph construction that retains the operator at the prime two. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalProductRetracts
import Mathlib.NumberTheory.Padics.ProperSpace

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open scoped BigOperators

noncomputable section

variable {R G M : Type*} [CommRing R] [AddCommGroup G] [Module R G]
  [AddCommGroup M] [Module R M]

/-- The shift fixes the difference of the two coordinates. This makes its
inverse integral without dividing by two. -/
def pairedGraphShift (e : G →ₗ[R] G) : (G × G) ≃ₗ[R] (G × G) where
  toFun x := (x.1 + e (x.1-x.2),x.2 + e (x.1-x.2))
  invFun x := (x.1 - e (x.1-x.2),x.2 - e (x.1-x.2))
  left_inv x := by
    have h : x.1 + e (x.1-x.2) - (x.2 + e (x.1-x.2)) = x.1-x.2 := by abel
    apply Prod.ext <;> simp only [h,add_sub_cancel_right]
  right_inv x := by
    have h : x.1 - e (x.1-x.2) - (x.2 - e (x.1-x.2)) = x.1-x.2 := by abel
    apply Prod.ext <;> simp only [h,sub_add_cancel]
  map_add' x y := by
    have h : (x.1+y.1)-(x.2+y.2) = (x.1-x.2)+(y.1-y.2) := by abel
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,h,map_add] <;> abel
  map_smul' a x := by
    change (a • x.1 + e (a • x.1-a • x.2),a • x.2 + e (a • x.1-a • x.2)) =
      (a • (x.1+e (x.1-x.2)),a • (x.2+e (x.1-x.2)))
    rw [← smul_sub,map_smul,smul_add,smul_add]

/-- In signed paired coordinates, a skew-adjoint shift preserves the
difference form at every modulus. -/
theorem pairedGraphShift_signed (B : G →ₗ[R] G →ₗ[R] M) (e : G →ₗ[R] G)
    (skew : ∀ u v, B (e u) v + B u (e v) = 0) (x y : G × G) :
    B ((pairedGraphShift e x).1) ((pairedGraphShift e y).1) -
      B ((pairedGraphShift e x).2) ((pairedGraphShift e y).2) =
        B x.1 y.1 - B x.2 y.2 := by
  let u := e (x.1-x.2)
  let v := e (y.1-y.2)
  change B (x.1+u) (y.1+v) - B (x.2+u) (y.2+v) = _
  calc
    _ = (B x.1 y.1 - B x.2 y.2) + (B u (y.1-y.2) + B (x.1-x.2) v) := by
      simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
      abel
    _ = _ := by rw [show B u (y.1-y.2) + B (x.1-x.2) v = 0 from skew _ _,add_zero]

def doubledGraphPair (B : G →ₗ[R] G →ₗ[R] M) :
    (G × G) →ₗ[R] (G × G) →ₗ[R] M :=
  ((B.compl₂ (LinearMap.fst R G G)).comp (LinearMap.fst R G G)) +
    ((B.compl₂ (LinearMap.snd R G G)).comp (LinearMap.snd R G G))

def pairedGraphSkew (e adjoint : G →ₗ[R] G) : (G × G) →ₗ[R] (G × G) :=
  (e.comp (LinearMap.snd R G G)).prod ((-adjoint).comp (LinearMap.fst R G G))

/-- An arbitrary operator with its paired adjoint supplies the skew
operator used in the graph construction. -/
theorem pairedGraphSkew_relation (B : G →ₗ[R] G →ₗ[R] M) (e adjoint : G →ₗ[R] G)
    (adj : ∀ x y, B (e x) y = B x (adjoint y))
    (adj' : ∀ x y, B (adjoint x) y = B x (e y))
    (x y : G × G) :
    doubledGraphPair B (pairedGraphSkew e adjoint x) y +
      doubledGraphPair B x (pairedGraphSkew e adjoint y) = 0 := by
  change (B (e x.2) y.1 + B (-adjoint x.1) y.2) +
    (B x.1 (e y.2) + B x.2 (-adjoint y.1)) = 0
  simp only [map_neg, LinearMap.neg_apply, adj, adj']
  abel

/-- An anti-isometry changes the signed calculation into an isometry for
the sum form. Over the finite layer the quaternion block supplies the
anti-isometry without a parity restriction. -/
def positivePairedGraphShift (flip : G ≃ₗ[R] G) (e : G →ₗ[R] G) :
    (G × G) ≃ₗ[R] (G × G) :=
  let h := (LinearEquiv.refl R G).prodCongr flip
  h.symm.trans ((pairedGraphShift e).trans h)

theorem positivePairedGraphShift_preserves (B : G →ₗ[R] G →ₗ[R] M)
    (flip : G ≃ₗ[R] G) (hflip : ∀ x y, B (flip x) (flip y) = -B x y)
    (e : G →ₗ[R] G) (skew : ∀ u v, B (e u) v + B u (e v) = 0) (x y : G × G) :
    doubledGraphPair B (positivePairedGraphShift flip e x) (positivePairedGraphShift flip e y) =
      doubledGraphPair B x y := by
  let h := (LinearEquiv.refl R G).prodCongr flip
  let a := pairedGraphShift e (h.symm x)
  let b := pairedGraphShift e (h.symm y)
  change B a.1 b.1 + B (flip a.2) (flip b.2) = B x.1 y.1 + B x.2 y.2
  rw [hflip, ← sub_eq_add_neg]
  have eq := pairedGraphShift_signed B e skew (h.symm x) (h.symm y)
  change B a.1 b.1 - B a.2 b.2 = B x.1 y.1 - B (flip.symm x.2) (flip.symm y.2) at eq
  rw [eq]
  have rev := hflip (flip.symm x.2) (flip.symm y.2)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at rev
  rw [rev, sub_eq_add_neg]

/-- Compose the positive isometry with the paired anti-isometry. Its
graph uses the shift coming from the specified operator. -/
def pairedGraphAnti (flip : G ≃ₗ[R] G) (e : G →ₗ[R] G) :
    (G × G) ≃ₗ[R] (G × G) :=
  (positivePairedGraphShift flip e).trans (flip.prodCongr flip)

theorem pairedGraphAnti_pair (B : G →ₗ[R] G →ₗ[R] M)
    (flip : G ≃ₗ[R] G) (hflip : ∀ x y, B (flip x) (flip y) = -B x y)
    (e : G →ₗ[R] G) (skew : ∀ u v, B (e u) v + B u (e v) = 0) (x y : G × G) :
    doubledGraphPair B (pairedGraphAnti flip e x) (pairedGraphAnti flip e y) =
      -doubledGraphPair B x y := by
  let a := positivePairedGraphShift flip e x
  let b := positivePairedGraphShift flip e y
  change B (flip a.1) (flip b.1) + B (flip a.2) (flip b.2) = -(B x.1 y.1 + B x.2 y.2)
  rw [hflip,hflip,← neg_add]
  exact congrArg Neg.neg (positivePairedGraphShift_preserves B flip hflip e skew x y)

/-- The graph preserves the full input module and is its own
orthogonal complement for the sum of the two positive forms. -/
theorem pairedGraphAnti_selfOrthogonal (B : G →ₗ[R] G →ₗ[R] M)
    (separates : ∀ z : G, (∀ x : G, B x z = 0) → z = 0)
    (flip : G ≃ₗ[R] G) (hflip : ∀ x y, B (flip x) (flip y) = -B x y)
    (e : G →ₗ[R] G) (skew : ∀ u v, B (e u) v + B u (e v) = 0) (x y : G × G) :
    (∀ z : G × G, doubledGraphPair B z x +
      doubledGraphPair B (pairedGraphAnti flip e z) y = 0) ↔
        y = pairedGraphAnti flip e x := by
  constructor
  · intro h
    let J := pairedGraphAnti flip e
    obtain ⟨v,rfl⟩ := J.surjective y
    have same (z : G × G) : doubledGraphPair B z x = doubledGraphPair B z v := by
      have hz := h z
      rw [show J v = pairedGraphAnti flip e v from rfl, pairedGraphAnti_pair B flip hflip e skew,
        ← sub_eq_add_neg, sub_eq_zero] at hz
      exact hz
    have eq : x = v := by
      apply Prod.ext <;> apply sub_eq_zero.mp <;> apply separates <;> intro t
      · have hz := same (t,0)
        change B t x.1 + B 0 x.2 = B t v.1 + B 0 v.2 at hz
        simp only [map_zero, LinearMap.zero_apply,add_zero] at hz
        rw [map_sub,hz,sub_self]
      · have hz := same (0,t)
        change B 0 x.1 + B t x.2 = B 0 v.1 + B t v.2 at hz
        simp only [map_zero, LinearMap.zero_apply,zero_add] at hz
        rw [map_sub,hz,sub_self]
    exact congrArg J eq.symm
  · rintro rfl z
    rw [pairedGraphAnti_pair B flip hflip e skew, add_neg_cancel]

def fourGraphPair (B : G →ₗ[R] G →ₗ[R] M) :
    (Fin 4 → G) →ₗ[R] (Fin 4 → G) →ₗ[R] M :=
  ∑ i, (B.compl₂ (LinearMap.proj i)).comp (LinearMap.proj i)

theorem fourGraphPair_read (B : G →ₗ[R] G →ₗ[R] M) (x y : Fin 4 → G) :
    fourGraphPair B x y = ∑ i, B (x i) (y i) := by
  simp [fourGraphPair, LinearMap.sum_apply, LinearMap.compl₂_apply]

def fourGraphOperator (e : G →ₗ[R] G) : (Fin 4 → G) →ₗ[R] (Fin 4 → G) where
  toFun x i := e (x i)
  map_add' x y := funext (fun i => map_add e (x i) (y i))
  map_smul' a x := funext (fun i => map_smul e a (x i))

end

section FiniteShift

noncomputable section
variable {N : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod N) G] [Finite G]
  [AddCommGroup M] [Module (ZMod N) M]

/-- Use the existing quaternion anti-isometry on the four copies. This gives
one self-orthogonal graph in positive paired coordinates for the specified
operator at each finite precision, with no restriction at the prime two. -/
theorem finitePairedGraph (hN : 0 < N) (B : G →ₗ[ZMod N] G →ₗ[ZMod N] M)
    (separates : ∀ z : G, (∀ x : G, B x z = 0) → z = 0)
    (e : G →ₗ[ZMod N] G) (skew : ∀ u v, B (e u) v + B u (e v) = 0) :
    ∃ q : (Fin 4 → G) ≃ₗ[ZMod N] (Fin 4 → G),
      (∀ x y, fourGraphPair B (q x) (q y) = -fourGraphPair B x y) ∧
      ∀ x y : (Fin 4 → G) × (Fin 4 → G),
        (∀ z, doubledGraphPair (fourGraphPair B) z x +
            doubledGraphPair (fourGraphPair B) (pairedGraphAnti q (fourGraphOperator e) z) y = 0)
          ↔ y = pairedGraphAnti q (fourGraphOperator e) x := by
  obtain ⟨f, flip, injective, _⟩ := exists_fourPair_kernel_antiisometry N hN B
  let q := LinearEquiv.ofBijective f ⟨injective, (Finite.injective_iff_surjective).mp injective⟩
  have anti (x y : Fin 4 → G) : fourGraphPair B (q x) (q y) = -fourGraphPair B x y := by
    simp only [fourGraphPair_read]
    exact flip x y
  have sep (z : Fin 4 → G) (hz : ∀ x, fourGraphPair B x z = 0) : z = 0 := by
    classical
    funext i
    apply separates
    intro t
    have h := hz (Pi.single i t)
    rw [fourGraphPair_read, Finset.sum_eq_single i] at h
    · simpa only [Pi.single_eq_same] using h
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,map_zero,LinearMap.zero_apply]
    · simp
  have sk (u v : Fin 4 → G) :
      fourGraphPair B (fourGraphOperator e u) v + fourGraphPair B u (fourGraphOperator e v) = 0 := by
    simp only [fourGraphPair_read, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun i _ => skew (u i) (v i))
  exact ⟨q,anti,fun x y => pairedGraphAnti_selfOrthogonal (fourGraphPair B) sep q anti
    (fourGraphOperator e) sk x y⟩

end
end FiniteShift

section CompatibleBlock

open Matrix

noncomputable section

/-- One integral p-adic block works at every precision. The finite
quaternion solutions supply a nested family of compact congruence sets,
so there is no need for a fresh unrelated choice at each step. -/
theorem exists_compatibleTatePairBlock (p : ℕ) [Fact p.Prime] :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ_[p], Qᵀ * Q = -1 := by
  let L := Matrix (Fin 4) (Fin 4) ℤ_[p]
  let : CompactSpace L := inferInstanceAs (CompactSpace (Fin 4 → Fin 4 → ℤ_[p]))
  let F (Q : L) := Qᵀ * Q + 1
  let S (n : ℕ) : Set L := {Q | ∀ i j, ‖F Q i j‖ ≤ (p : ℝ)^(-n : ℤ)}
  have read (n : ℕ) (Q : L) :
      Q ∈ S n ↔ ∀ i j, PadicInt.toZModPow n (F Q i j) = 0 := by
    change (∀ i j, ‖F Q i j‖ ≤ (p : ℝ)^(-n : ℤ)) ↔ _
    simp only [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have nested (n : ℕ) : S (n+1) ⊆ S n := by
    intro Q h
    apply (read n Q).mpr
    intro i j
    rw [← PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n), (read (n+1) Q).mp h i j, ZMod.cast_zero]
  have closed (n : ℕ) : IsClosed (S n) := by
    have c (i j : Fin 4) : Continuous fun Q : L => F Q i j := by
      dsimp only [F]
      fun_prop
    have eq : S n = ⋂ i : Fin 4, ⋂ j : Fin 4, {Q : L | ‖F Q i j‖ ≤ (p : ℝ)^(-n : ℤ)} := by
      ext Q
      simp [S]
    rw [eq]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
      isClosed_le (c i j).norm continuous_const))
  have some (n : ℕ) : (S n).Nonempty := by
    have pos : 0 < p^n := pow_pos (Fact.out : p.Prime).pos n
    obtain ⟨Q,_,hq⟩ := exists_fourPair_kernel_matrix (p^n) pos
    let z : L := Q.map (Int.castRingHom ℤ_[p])
    let red := PadicInt.toZModPow (p := p) n
    have readz : z.map red = Q.map (Int.castRingHom (ZMod (p^n))) := by
      ext i j
      simp [z,red]
    refine ⟨z,(read n z).mpr ?_⟩
    intro i j
    have e : (F z).map red = 0 := by
      unfold F
      rw [Matrix.map_add red (map_add red), Matrix.map_mul, Matrix.transpose_map, readz,
        hq, Matrix.map_one red (map_zero red) (map_one red), neg_add_cancel]
    exact congrArg (fun Q : Matrix (Fin 4) (Fin 4) (ZMod (p^n)) => Q i j) e
  obtain ⟨Q,hQ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S nested some ((closed 0).isCompact) closed
  refine ⟨Q,eq_neg_iff_add_eq_zero.mpr ?_⟩
  ext i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [Matrix.zero_apply, map_zero]
  exact (read n Q).mp (Set.mem_iInter.mp hQ n) i j

/-- The reduction of the same block acts at every finite precision,
and the coefficients agree under the actual residue transition. -/
theorem compatibleTatePairBlock_read {p : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin 4) (Fin 4) ℤ_[p]) (hQ : Qᵀ*Q = -1) (n : ℕ) :
    (Q.map (PadicInt.toZModPow n))ᵀ * Q.map (PadicInt.toZModPow n) = -1 := by
  have e := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ_[p] => M.map (PadicInt.toZModPow n)) hQ
  let red := PadicInt.toZModPow (p := p) n
  change (Qᵀ * Q).map red = (-1 : Matrix (Fin 4) (Fin 4) ℤ_[p]).map red at e
  rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_neg red (map_neg red),
    Matrix.map_one red (map_zero red) (map_one red)] at e
  exact e

theorem compatibleTatePairBlock_reduce {p : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin 4) (Fin 4) ℤ_[p]) {m n : ℕ} (h : m ≤ n) (i j : Fin 4) :
    ZMod.cast ((Q.map (PadicInt.toZModPow n)) i j) = (Q.map (PadicInt.toZModPow m)) i j :=
  PadicInt.cast_toZModPow m n h (Q i j)

end
end CompatibleBlock
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

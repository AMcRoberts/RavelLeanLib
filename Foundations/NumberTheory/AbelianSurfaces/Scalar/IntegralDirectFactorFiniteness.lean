/- Ravel Project, various models
Bottleneck 4a: finiteness of direct factors of an integral matrix order.

Key results:
1. `int_idempotent_conj_diag`: every idempotent `e ∈ M_k(ℤ)` has `ℤ^k = im e ⊕ ker e`
   (`idem_isCompl`) and, choosing PID bases of both summands, is conjugate by a unit
   `P ∈ GL_k(ℤ)` to the standard projection `diagProj k r`.
2. `finite_idempotent_classes_int_order`: in a subring `R' ⊆ M_k(ℤ)` containing
   `N • M_k(ℤ)`, idempotents fall into finitely many classes `(r, {x e P_e mod N})`, and
   equal classes give `a, b ∈ R'` with `a b = e₁`, `b a = e₂` (`idem_equiv_of_reductions`).
3. `matrix_order_conjugate_int`: a full-rank `ℤ`-order `R ⊆ M_k(ℚ)` (`IsMatrixOrder`)
   stabilises the lattice `Λ = R · ℤ^k`; conjugating by a basis matrix `P` of `Λ` gives
   `R ≃+* R' ⊆ M_k(ℤ)` with a conductor `N • M_k(ℤ) ⊆ R'`. Hence
   `finite_idempotent_classes_matrix_order`.
4. `retract_iso_of_idem_equiv`, `finite_retracts_of_matrix_order`: infinitely many retracts
   of one object whose endomorphism submonoid is a matrix order contain two isomorphic
   ones; `uniformFrames_of_finite_retract_targets` applies this to the principal tower
   `principalModel A d n` via `principal_collision`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section

section MatrixOrders
open Matrix

/-- The diagonal projection `diag(1, …, 1, 0, …, 0)` of rank `min r k`. -/
def diagProj (k r : ℕ) : Matrix (Fin k) (Fin k) ℤ := fun i j => if i = j ∧ i.val < r then 1 else 0

theorem idem_isCompl {k : ℕ} (e : Matrix (Fin k) (Fin k) ℤ) (he : e * e = e) :
    IsCompl (LinearMap.range e.mulVecLin) (LinearMap.ker e.mulVecLin) := by
  have hid : ∀ v, e.mulVecLin (e.mulVecLin v) = e.mulVecLin v := fun v => by
    simp [Matrix.mulVec_mulVec, he]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro v ⟨w, rfl⟩ hv
    rw [LinearMap.mem_ker, hid] at hv
    exact hv
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨e.mulVecLin v, ⟨v, rfl⟩, v - e.mulVecLin v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hid, sub_self]

/-- **Integral idempotents are `GL_k(ℤ)`-conjugate to `diagProj k r`.** -/
theorem int_idempotent_conj_diag {k : ℕ} (e : Matrix (Fin k) (Fin k) ℤ) (he : e * e = e) :
    ∃ (r : ℕ) (P : (Matrix (Fin k) (Fin k) ℤ)ˣ), r ≤ k ∧ e * P.val = P.val * diagProj k r := by
  classical
  have hc := idem_isCompl e he
  set f := e.mulVecLin
  have hid : ∀ v, f (f v) = f v := fun v => by simp [f, Matrix.mulVec_mulVec, he]
  let b₁ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin k)) (LinearMap.range f)
  let b₂ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin k)) (LinearMap.ker f)
  let bs : Module.Basis (Fin b₁.1 ⊕ Fin b₂.1) ℤ (Fin k → ℤ) :=
    (b₁.2.prod b₂.2).map (Submodule.prodEquivOfIsCompl _ _ hc)
  have hk : b₁.1 + b₂.1 = k := by
    have h1 := Module.finrank_eq_card_basis bs
    have h2 := Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin k))
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    omega
  let σ : Fin b₁.1 ⊕ Fin b₂.1 ≃ Fin k := finSumFinEquiv.trans (finCongr hk)
  let b := bs.reindex σ
  let Pm := (Pi.basisFun ℤ (Fin k)).toMatrix b
  let _ := (Pi.basisFun ℤ (Fin k)).invertibleToMatrix b
  refine ⟨b₁.1, unitOfInvertible Pm, by omega, ?_⟩
  change e * Pm = Pm * diagProj k b₁.1
  have hP : ∀ i j, Pm i j = b j i := fun i j => by
    simp [Pm, Module.Basis.toMatrix_apply]
  ext i j
  obtain ⟨s, rfl⟩ := σ.surjective j
  have hbs : b (σ s) = bs s := by simp [b]
  have hL : (e * Pm) i (σ s) = f (bs s) i := by
    rw [Matrix.mul_apply]
    simp [hP, hbs, f, Matrix.mulVec, dotProduct]
  have hR : (Pm * diagProj k b₁.1) i (σ s) = if (σ s).val < b₁.1 then bs s i else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ s)]
    · simp [hP, hbs, diagProj]
    · intro l _ hl
      simp [diagProj, hl]
    · simp
  rw [hL, hR]
  rcases s with a | c
  · have hv : bs (Sum.inl a) = (b₁.2 a : Fin k → ℤ) := by simp [bs]
    have hlt : (σ (Sum.inl a)).val < b₁.1 := by simp [σ]
    rw [if_pos hlt, hv]
    obtain ⟨w, hw⟩ := (b₁.2 a).2
    rw [← hw, hid]
  · have hv : bs (Sum.inr c) = (b₂.2 c : Fin k → ℤ) := by simp [bs]
    have hlt : ¬ (σ (Sum.inr c)).val < b₁.1 := by simp [σ]
    rw [if_neg hlt, hv, LinearMap.mem_ker.mp (b₂.2 c).2]
    rfl

/-- Matrices over `ℤ` congruent modulo `N` differ by `N • W`. -/
theorem exists_nsmul_of_map_eq {k N : ℕ} {X Y : Matrix (Fin k) (Fin k) ℤ}
    (h : X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N))) :
    ∃ W : Matrix (Fin k) (Fin k) ℤ, X - Y = (N : ℤ) • W := by
  have hd : ∀ i j, (N : ℤ) ∣ (X - Y) i j := fun i j => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun (congrFun h i) j
  choose W hW using hd
  exact ⟨Matrix.of W, by ext i j; simp [hW i j]⟩

/-- **The 4-line key lemma.** -/
theorem idem_equiv_of_reductions {k N : ℕ} (R : Subring (Matrix (Fin k) (Fin k) ℤ))
    (hcond : ∀ M : Matrix (Fin k) (Fin k) ℤ, (N : ℤ) • M ∈ R) {r : ℕ}
    (e₁ e₂ : R) (he₁ : (e₁ : Matrix (Fin k) (Fin k) ℤ) * e₁ = e₁)
    (P₁ P₂ : (Matrix (Fin k) (Fin k) ℤ)ˣ)
    (hP₁ : (e₁ : Matrix (Fin k) (Fin k) ℤ) * P₁ = P₁ * diagProj k r)
    (hP₂ : (e₂ : Matrix (Fin k) (Fin k) ℤ) * P₂ = P₂ * diagProj k r)
    (he₂ : (e₂ : Matrix (Fin k) (Fin k) ℤ) * e₂ = e₂)
    (u₁ u₂ : R)
    (hu₁ : ((e₁ : Matrix (Fin k) (Fin k) ℤ) * P₁).map (Int.castRingHom (ZMod N)) =
      ((u₁ : Matrix (Fin k) (Fin k) ℤ) * e₂ * P₂).map (Int.castRingHom (ZMod N)))
    (hu₂ : ((e₂ : Matrix (Fin k) (Fin k) ℤ) * P₂).map (Int.castRingHom (ZMod N)) =
      ((u₂ : Matrix (Fin k) (Fin k) ℤ) * e₁ * P₁).map (Int.castRingHom (ZMod N))) :
    ∃ a b : R, a * b = e₁ ∧ b * a = e₂ := by
  obtain ⟨W₁, hW₁⟩ := exists_nsmul_of_map_eq hu₁
  obtain ⟨W₂, hW₂⟩ := exists_nsmul_of_map_eq hu₂
  set E₁ : Matrix (Fin k) (Fin k) ℤ := e₁.1
  set E₂ : Matrix (Fin k) (Fin k) ℤ := e₂.1
  set p₁ : Matrix (Fin k) (Fin k) ℤ := P₁.val
  set p₂ : Matrix (Fin k) (Fin k) ℤ := P₂.val
  set q₁ : Matrix (Fin k) (Fin k) ℤ := (P₁⁻¹).val
  set q₂ : Matrix (Fin k) (Fin k) ℤ := (P₂⁻¹).val
  have h₁ : p₁ * q₁ = 1 := P₁.mul_inv
  have h₂ : p₂ * q₂ = 1 := P₂.mul_inv
  have h₁' : q₁ * p₁ = 1 := P₁.inv_mul
  have h₂' : q₂ * p₂ = 1 := P₂.inv_mul
  have ha : E₁ * p₁ * q₂ = u₁.1 * E₂ + (N : ℤ) • (W₁ * q₂) := by
    have : E₁ * p₁ = u₁.1 * E₂ * p₂ + (N : ℤ) • W₁ := by rw [← hW₁]; abel
    rw [this, add_mul, Matrix.smul_mul, mul_assoc (u₁.1 * E₂), h₂, mul_one]
  have hb : E₂ * p₂ * q₁ = u₂.1 * E₁ + (N : ℤ) • (W₂ * q₁) := by
    have : E₂ * p₂ = u₂.1 * E₁ * p₁ + (N : ℤ) • W₂ := by rw [← hW₂]; abel
    rw [this, add_mul, Matrix.smul_mul, mul_assoc (u₂.1 * E₁), h₁, mul_one]
  have ha_mem : E₁ * p₁ * q₂ ∈ R := by
    rw [ha]; exact R.add_mem (R.mul_mem u₁.2 e₂.2) (hcond _)
  have hb_mem : E₂ * p₂ * q₁ ∈ R := by
    rw [hb]; exact R.add_mem (R.mul_mem u₂.2 e₁.2) (hcond _)
  refine ⟨⟨_, ha_mem⟩, ⟨_, hb_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change E₁ * p₁ * q₂ * (E₂ * p₂ * q₁) = E₁
    calc E₁ * p₁ * q₂ * (E₂ * p₂ * q₁) = E₁ * p₁ * q₂ * (p₂ * diagProj k r * q₁) := by
          rw [show E₂ * p₂ = p₂ * diagProj k r from hP₂]
      _ = E₁ * (p₁ * diagProj k r) * q₁ := by
          simp only [mul_assoc]; rw [← mul_assoc q₂, h₂', one_mul]
      _ = E₁ * E₁ * (p₁ * q₁) := by
          rw [show p₁ * diagProj k r = E₁ * p₁ from hP₁.symm]; simp only [mul_assoc]
      _ = E₁ := by rw [h₁, mul_one]; exact he₁
  · change E₂ * p₂ * q₁ * (E₁ * p₁ * q₂) = E₂
    calc E₂ * p₂ * q₁ * (E₁ * p₁ * q₂) = E₂ * p₂ * q₁ * (p₁ * diagProj k r * q₂) := by
          rw [show E₁ * p₁ = p₁ * diagProj k r from hP₁]
      _ = E₂ * (p₂ * diagProj k r) * q₂ := by
          simp only [mul_assoc]; rw [← mul_assoc q₁, h₁', one_mul]
      _ = E₂ * E₂ * (p₂ * q₂) := by
          rw [show p₂ * diagProj k r = E₂ * p₂ from hP₂.symm]; simp only [mul_assoc]
      _ = E₂ := by rw [h₂, mul_one]; exact he₂

/-- **Finiteness of idempotent classes in an integral order with conductor `N`.** -/
theorem finite_idempotent_classes_int_order {k N : ℕ} (hN : 0 < N)
    (R : Subring (Matrix (Fin k) (Fin k) ℤ))
    (hcond : ∀ M : Matrix (Fin k) (Fin k) ℤ, (N : ℤ) • M ∈ R) :
    ∃ (I : Type) (_ : Finite I) (cls : {e : R // e * e = e} → I),
      ∀ e₁ e₂, cls e₁ = cls e₂ → ∃ a b : R, a * b = e₁.1 ∧ b * a = e₂.1 := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hval : ∀ e : {e : R // e * e = e},
      (e.1 : Matrix (Fin k) (Fin k) ℤ) * e.1 = e.1 := fun e => congrArg Subtype.val e.2
  choose r P hr hP using fun e : {e : R // e * e = e} =>
    int_idempotent_conj_diag (e.1 : Matrix (Fin k) (Fin k) ℤ) (hval e)
  let img : {e : R // e * e = e} → Set (Matrix (Fin k) (Fin k) (ZMod N)) := fun e =>
    {Y | ∃ x : R, Y = (x.1 * e.1.1 * (P e).val).map
      (Int.castRingHom (ZMod N))}
  refine ⟨Fin (k + 1) × Set (Matrix (Fin k) (Fin k) (ZMod N)), inferInstance,
    fun e => (⟨r e, Nat.lt_succ_of_le (hr e)⟩, img e), fun e₁ e₂ h => ?_⟩
  have hr12 : r e₁ = r e₂ := congrArg Fin.val (congrArg Prod.fst h)
  have himg : img e₁ = img e₂ := congrArg Prod.snd h
  have m₁ : (e₁.1.1 * (P e₁).val).map
      (Int.castRingHom (ZMod N)) ∈ img e₂ := himg ▸ ⟨1, by simp⟩
  have m₂ : (e₂.1.1 * (P e₂).val).map
      (Int.castRingHom (ZMod N)) ∈ img e₁ := himg ▸ ⟨1, by simp⟩
  obtain ⟨u₁, hu₁⟩ := m₁
  obtain ⟨u₂, hu₂⟩ := m₂
  have hP₂ := hP e₂
  rw [← hr12] at hP₂
  exact idem_equiv_of_reductions R hcond e₁.1 e₂.1 (hval e₁) (P e₁) (P e₂) (hP e₁) hP₂
    (hval e₂) u₁ u₂ hu₁ hu₂


/-- `R` is a full-rank `ℤ`-order in `M_k(ℚ)`. -/
def IsMatrixOrder {k : ℕ} (R : Subring (Matrix (Fin k) (Fin k) ℚ)) : Prop :=
  Module.Finite ℤ R ∧ ∀ M : Matrix (Fin k) (Fin k) ℚ, ∃ N : ℕ, 0 < N ∧ (N : ℚ) • M ∈ R

section Lattice
variable {k : ℕ} (R : Subring (Matrix (Fin k) (Fin k) ℚ))

/-- `(c_i)_i ↦ ∑ c_i e_i`, whose image is the lattice `R · ℤ^k ⊆ ℚ^k`. -/
def orderLatticeMap : (Fin k → R) →ₗ[ℤ] (Fin k → ℚ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c => ∑ i, (c i : Matrix (Fin k) (Fin k) ℚ) *ᵥ Pi.single i 1
      map_zero' := by
        simp only [Pi.zero_apply, ZeroMemClass.coe_zero, Matrix.zero_mulVec, Finset.sum_const_zero]
      map_add' := fun c d => by
        simp only [Pi.add_apply, AddMemClass.coe_add, Matrix.add_mulVec, Finset.sum_add_distrib] }

theorem orderLatticeMap_apply (c : Fin k → R) :
    orderLatticeMap R c = ∑ i, (c i : Matrix (Fin k) (Fin k) ℚ) *ᵥ Pi.single i 1 := rfl

/-- The `R`-stable lattice `Λ = R · ℤ^k`. -/
def orderLattice : Submodule ℤ (Fin k → ℚ) := LinearMap.range (orderLatticeMap R)

theorem single_mem_orderLattice (i : Fin k) : (Pi.single i 1 : Fin k → ℚ) ∈ orderLattice R := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  rw [orderLatticeMap_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, OneMemClass.coe_one, Matrix.one_mulVec]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, ZeroMemClass.coe_zero, Matrix.zero_mulVec]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem mulVec_mem_orderLattice {r : Matrix (Fin k) (Fin k) ℚ} (hr : r ∈ R) {v : Fin k → ℚ}
    (hv : v ∈ orderLattice R) : r *ᵥ v ∈ orderLattice R := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨fun i => ⟨r, hr⟩ * c i, ?_⟩
  rw [orderLatticeMap_apply, orderLatticeMap_apply, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_mulVec]
  rfl

variable {R}

theorem orderLattice_finite (hR : IsMatrixOrder R) : Module.Finite ℤ (orderLattice R) := by
  have := hR.1
  unfold orderLattice
  infer_instance

theorem orderLattice_free (hR : IsMatrixOrder R) : Module.Free ℤ (orderLattice R) := by
  have := orderLattice_finite hR
  infer_instance

theorem orderLattice_finrank (hR : IsMatrixOrder R) : Module.finrank ℤ (orderLattice R) = k := by
  have := orderLattice_finite hR
  have := orderLattice_free hR
  apply le_antisymm
  · let b := Module.Free.chooseBasis ℤ (orderLattice R)
    have hli : LinearIndependent ℤ (fun i => ((b i : orderLattice R) : Fin k → ℚ)) :=
      b.linearIndependent.map' (orderLattice R).subtype (Submodule.ker_subtype _)
    have hliQ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
    rw [Module.finrank_eq_card_chooseBasisIndex]
    simpa using hliQ.fintype_card_le_finrank
  · let v : Fin k → orderLattice R := fun i => ⟨Pi.single i 1, single_mem_orderLattice R i⟩
    have hliQ : LinearIndependent ℚ (fun i => (Pi.single i 1 : Fin k → ℚ)) := by
      convert (Pi.basisFun ℚ (Fin k)).linearIndependent using 1
      funext i
      rw [Pi.basisFun_apply]
    have hliZ : LinearIndependent ℤ ((orderLattice R).subtype ∘ v) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hliQ
    simpa using (LinearIndependent.of_comp _ hliZ).fintype_card_le_finrank
end Lattice
section Conjugation
variable {k : ℕ} {R : Subring (Matrix (Fin k) (Fin k) ℚ)} (hR : IsMatrixOrder R)

/-- A `ℤ`-basis of `Λ` indexed by `Fin k`. -/
def orderLatticeBasis : Module.Basis (Fin k) ℤ (orderLattice R) :=
  haveI := orderLattice_finite hR
  haveI := orderLattice_free hR
  Module.finBasisOfFinrankEq ℤ _ (orderLattice_finrank hR)

theorem orderLatticeBasis_linearIndependent :
    LinearIndependent ℚ (fun j => ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ)) := by
  have hli : LinearIndependent ℤ (fun j => ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ)) :=
    (orderLatticeBasis hR).linearIndependent.map' (orderLattice R).subtype (Submodule.ker_subtype _)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli

/-- The basis of `Λ` is a `ℚ`-basis of `ℚ^k`. -/
theorem orderLatticeBasis_span :
    ⊤ ≤ Submodule.span ℚ (Set.range (fun j => ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ))) := by
  have h := (linearIndependent_iff_card_eq_finrank_span.mp (orderLatticeBasis_linearIndependent hR))
  have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range
      (fun j => ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ)))) =
      Module.finrank ℚ (Fin k → ℚ) := by
    change Set.finrank ℚ _ = _
    rw [← h]; simp
  exact (Submodule.eq_top_of_finrank_eq h2).ge

/-- The basis of `Λ` is a `ℚ`-basis of `ℚ^k`. -/
def orderLatticeBasisQ : Module.Basis (Fin k) ℚ (Fin k → ℚ) :=
  Module.Basis.mk (orderLatticeBasis_linearIndependent hR) (orderLatticeBasis_span hR)

/-- The change-of-basis matrix `P`, whose columns are the basis vectors of `Λ`. -/
def orderConjMatrix : Matrix (Fin k) (Fin k) ℚ :=
  (Pi.basisFun ℚ (Fin k)).toMatrix (orderLatticeBasisQ hR)

theorem orderConjMatrix_apply (i j : Fin k) :
    orderConjMatrix hR i j = ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ) i := by
  simp [orderConjMatrix, Module.Basis.toMatrix_apply, orderLatticeBasisQ]

/-- `P` as a unit of `M_k(ℚ)`. -/
def orderConjUnit : (Matrix (Fin k) (Fin k) ℚ)ˣ :=
  letI := (Pi.basisFun ℚ (Fin k)).invertibleToMatrix (orderLatticeBasisQ hR)
  unitOfInvertible ((Pi.basisFun ℚ (Fin k)).toMatrix (orderLatticeBasisQ hR))

theorem orderConjUnit_val : (orderConjUnit hR).val = orderConjMatrix hR := rfl

/-- The integral coordinates of `r ∈ R` acting on the basis of `Λ`. -/
def orderIntMatrix (r : R) : Matrix (Fin k) (Fin k) ℤ := fun i j =>
  (orderLatticeBasis hR).repr ⟨r.1 *ᵥ ((orderLatticeBasis hR j : orderLattice R) : Fin k → ℚ),
    mulVec_mem_orderLattice R r.2 (orderLatticeBasis hR j).2⟩ i

theorem orderConj_mul_int (r : R) :
    orderConjMatrix hR * (orderIntMatrix hR r).map (Int.castRingHom ℚ) =
      r.1 * orderConjMatrix hR := by
  ext i j
  set b := orderLatticeBasis hR
  have hsum := b.sum_repr ⟨r.1 *ᵥ ((b j : orderLattice R) : Fin k → ℚ),
    mulVec_mem_orderLattice R r.2 (b j).2⟩
  have hi := congrFun (congrArg Subtype.val hsum) i
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at hi
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [orderConjMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [show (∑ l, r.1 i l * ((b j : orderLattice R) : Fin k → ℚ) l) =
      (r.1 *ᵥ ((b j : orderLattice R) : Fin k → ℚ)) i from rfl, ← hi]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

theorem orderIntMatrix_spec (r : R) :
    (orderIntMatrix hR r).map (Int.castRingHom ℚ) =
      ((orderConjUnit hR)⁻¹).val * r.1 * (orderConjUnit hR).val := by
  have h := orderConj_mul_int hR r
  rw [← orderConjUnit_val] at h
  rw [mul_assoc, ← h, ← mul_assoc, Units.inv_mul, one_mul]

/-- Conjugation `X ↦ U⁻¹ X U` as a ring endomorphism of `M_k(ℚ)`. -/
def unitConjHom (U : (Matrix (Fin k) (Fin k) ℚ)ˣ) : Matrix (Fin k) (Fin k) ℚ →+* Matrix (Fin k) (Fin k) ℚ where
  toFun X := (U⁻¹).val * X * U.val
  map_one' := by rw [mul_one, Units.inv_mul]
  map_mul' _ _ := by
    simp only [mul_assoc]
    rw [← mul_assoc U.val, Units.mul_inv, one_mul]
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

theorem castMap_injective :
    Function.Injective ((Int.castRingHom ℚ).mapMatrix : Matrix (Fin k) (Fin k) ℤ → _) :=
  fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

/-- The integral conjugate order `R' = {M ∈ M_k(ℤ) | M = P⁻¹ r P, r ∈ R}`. -/
def intConjOrder : Subring (Matrix (Fin k) (Fin k) ℤ) :=
  (R.map (unitConjHom (orderConjUnit hR))).comap (Int.castRingHom ℚ).mapMatrix

/-- The ring isomorphism `R ≃+* R'`, `r ↦ P⁻¹ r P`. -/
def intConjEquiv : R ≃+* intConjOrder hR where
  toFun r := ⟨orderIntMatrix hR r, ⟨r.1, r.2, (orderIntMatrix_spec hR r).symm⟩⟩
  invFun x := ⟨(orderConjUnit hR).val * (Int.castRingHom ℚ).mapMatrix x.1 * ((orderConjUnit hR)⁻¹).val,
    by
      obtain ⟨r, hr, hrx⟩ := x.2
      rw [← hrx]
      change (orderConjUnit hR).val * (((orderConjUnit hR)⁻¹).val * r * (orderConjUnit hR).val) *
        ((orderConjUnit hR)⁻¹).val ∈ R
      simp only [mul_assoc]
      rw [Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      exact hr⟩
  left_inv r := by
    apply Subtype.ext
    change (orderConjUnit hR).val * (orderIntMatrix hR r).map (Int.castRingHom ℚ) *
      ((orderConjUnit hR)⁻¹).val = r.1
    rw [orderIntMatrix_spec]
    simp only [mul_assoc]
    rw [Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  right_inv x := by
    apply Subtype.ext
    apply castMap_injective
    change (orderIntMatrix hR _).map (Int.castRingHom ℚ) = _
    rw [orderIntMatrix_spec]
    change ((orderConjUnit hR)⁻¹).val * ((orderConjUnit hR).val *
      (Int.castRingHom ℚ).mapMatrix x.1 * ((orderConjUnit hR)⁻¹).val) * (orderConjUnit hR).val = _
    simp only [mul_assoc]
    rw [Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
  map_mul' r s := by
    apply Subtype.ext
    apply castMap_injective
    change (orderIntMatrix hR (r * s)).map (Int.castRingHom ℚ) =
      ((orderIntMatrix hR r) * (orderIntMatrix hR s)).map (Int.castRingHom ℚ)
    rw [Matrix.map_mul, orderIntMatrix_spec, orderIntMatrix_spec, orderIntMatrix_spec]
    exact map_mul (unitConjHom (orderConjUnit hR)) r.1 s.1
  map_add' r s := by
    apply Subtype.ext
    apply castMap_injective
    change (orderIntMatrix hR (r + s)).map (Int.castRingHom ℚ) =
      ((orderIntMatrix hR r) + (orderIntMatrix hR s)).map (Int.castRingHom ℚ)
    rw [Matrix.map_add _ (map_add (Int.castRingHom ℚ)), orderIntMatrix_spec, orderIntMatrix_spec,
      orderIntMatrix_spec]
    exact map_add (unitConjHom (orderConjUnit hR)) r.1 s.1

theorem intConjEquiv_spec (r : R) :
    ((intConjEquiv hR r : Matrix (Fin k) (Fin k) ℤ)).map (Int.castRingHom ℚ) =
      ((orderConjUnit hR)⁻¹).val * r.1 * (orderConjUnit hR).val :=
  orderIntMatrix_spec hR r

/-- **Conductor**: some `N > 0` has `N • M_k(ℤ) ⊆ R'`. -/
theorem intConjOrder_conductor :
    ∃ N : ℕ, 0 < N ∧ ∀ M : Matrix (Fin k) (Fin k) ℤ, (N : ℤ) • M ∈ intConjOrder hR := by
  classical
  set U := orderConjUnit hR
  choose N hN hNmem using fun ij : Fin k × Fin k =>
    hR.2 (U.val * Matrix.single ij.1 ij.2 1 * (U⁻¹).val)
  refine ⟨∏ ij, N ij, Finset.prod_pos fun ij _ => hN ij, fun M => ?_⟩
  set Nt := ∏ ij, N ij
  have hY : ∀ i j, (Nt : ℚ) • (U.val * Matrix.single i j 1 * (U⁻¹).val) ∈ R := by
    intro i j
    obtain ⟨c, hc⟩ : N (i, j) ∣ Nt := Finset.dvd_prod_of_mem N (Finset.mem_univ _)
    rw [hc, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
    exact R.nsmul_mem (hNmem (i, j)) c
  let L : Matrix (Fin k) (Fin k) ℚ →ₗ[ℚ] Matrix (Fin k) (Fin k) ℚ :=
    (LinearMap.mulLeft ℚ U.val).comp (LinearMap.mulRight ℚ (U⁻¹).val)
  have hX : (Int.castRingHom ℚ).mapMatrix ((Nt : ℤ) • M) =
      ∑ i, ∑ j, (M i j : ℚ) • ((Nt : ℚ) • Matrix.single i j 1) := by
    have h1 : (Int.castRingHom ℚ).mapMatrix ((Nt : ℤ) • M) =
        (Nt : ℚ) • M.map (Int.castRingHom ℚ) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    rw [h1, Matrix.matrix_eq_sum_single (M.map (Int.castRingHom ℚ)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext a b
    simp only [Matrix.smul_apply, Matrix.single_apply, Matrix.map_apply, smul_eq_mul,
      Int.coe_castRingHom]
    split_ifs <;> ring
  have hmem : L ((Int.castRingHom ℚ).mapMatrix ((Nt : ℤ) • M)) ∈ R := by
    rw [hX, map_sum]
    refine R.sum_mem fun i _ => ?_
    rw [map_sum]
    refine R.sum_mem fun j _ => ?_
    rw [map_smul, map_smul, Int.cast_smul_eq_zsmul ℚ]
    refine R.zsmul_mem ?_ (M i j)
    have : L (Matrix.single i j 1) = U.val * Matrix.single i j 1 * (U⁻¹).val := by
      simp [L, mul_assoc]
    rw [this]
    exact hY i j
  refine ⟨_, hmem, ?_⟩
  change (U⁻¹).val * (U.val * ((Int.castRingHom ℚ).mapMatrix ((Nt : ℤ) • M) * (U⁻¹).val)) *
    U.val = _
  simp only [mul_assoc]
  rw [Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]

end Conjugation


/-- **Step 1 — integral conjugation of a matrix order.** -/
theorem matrix_order_conjugate_int {k : ℕ} (R : Subring (Matrix (Fin k) (Fin k) ℚ))
    (hR : IsMatrixOrder R) :
    ∃ (P : (Matrix (Fin k) (Fin k) ℚ)ˣ) (R' : Subring (Matrix (Fin k) (Fin k) ℤ)) (φ : R ≃+* R')
      (N : ℕ), 0 < N ∧ (∀ M : Matrix (Fin k) (Fin k) ℤ, (N : ℤ) • M ∈ R') ∧
      ∀ r : R, (φ r : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℚ) = (P⁻¹).val * r.1 * P.val := by
  obtain ⟨N, hN, hNm⟩ := intConjOrder_conductor hR
  exact ⟨orderConjUnit hR, intConjOrder hR, intConjEquiv hR, N, hN, hNm, intConjEquiv_spec hR⟩

/-- **Finiteness of idempotent classes in a matrix order.** -/
theorem finite_idempotent_classes_matrix_order {k : ℕ} (R : Subring (Matrix (Fin k) (Fin k) ℚ))
    (hR : IsMatrixOrder R) :
    ∃ (I : Type) (_ : Finite I) (cls : {e : R // e * e = e} → I),
      ∀ e₁ e₂, cls e₁ = cls e₂ → ∃ a b : R, a * b = e₁.1 ∧ b * a = e₂.1 := by
  obtain ⟨_, R', φ, N, hN, hNm, -⟩ := matrix_order_conjugate_int R hR
  obtain ⟨I, hI, cls, hcls⟩ := finite_idempotent_classes_int_order hN R' hNm
  let tr : {e : R // e * e = e} → {e : R' // e * e = e} := fun e =>
    ⟨φ e.1, by rw [← map_mul, e.2]⟩
  refine ⟨I, hI, fun e => cls (tr e), fun e₁ e₂ h => ?_⟩
  obtain ⟨a, b, hab, hba⟩ := hcls _ _ h
  refine ⟨φ.symm a, φ.symm b, ?_, ?_⟩
  · rw [← map_mul, hab]; exact φ.symm_apply_apply e₁.1
  · rw [← map_mul, hba]; exact φ.symm_apply_apply e₂.1

end MatrixOrders

section Retracts
variable {C : Type*} [Category C]

/-- The isomorphism between two retracts `D₁, D₂` of `Z` whose idempotents
`π₁ ≫ i₁` and `π₂ ≫ i₂` are equivalent via `b ≫ a = π₁ ≫ i₁`, `a ≫ b = π₂ ≫ i₂`. -/
def retractIso {Z D₁ D₂ : C} (i₁ : D₁ ⟶ Z) (π₁ : Z ⟶ D₁) (i₂ : D₂ ⟶ Z) (π₂ : Z ⟶ D₂)
    (h₁ : i₁ ≫ π₁ = 𝟙 D₁) (h₂ : i₂ ≫ π₂ = 𝟙 D₂) (a b : Z ⟶ Z)
    (hab : b ≫ a = π₁ ≫ i₁) (hba : a ≫ b = π₂ ≫ i₂) : D₁ ≅ D₂ where
  hom := i₁ ≫ b ≫ π₂
  inv := i₂ ≫ a ≫ π₁
  hom_inv_id := by
    calc (i₁ ≫ b ≫ π₂) ≫ i₂ ≫ a ≫ π₁ = i₁ ≫ (b ≫ (a ≫ b)) ≫ a ≫ π₁ := by
          rw [hba]; simp only [Category.assoc]
      _ = i₁ ≫ π₁ ≫ (i₁ ≫ π₁) ≫ (i₁ ≫ π₁) := by
          rw [← Category.assoc b a b, hab]; simp only [Category.assoc]; rw [reassoc_of% hab]
      _ = 𝟙 D₁ := by rw [h₁, Category.id_comp, Category.comp_id, h₁]
  inv_hom_id := by
    calc (i₂ ≫ a ≫ π₁) ≫ i₁ ≫ b ≫ π₂ = i₂ ≫ (a ≫ (b ≫ a)) ≫ b ≫ π₂ := by
          rw [hab]; simp only [Category.assoc]
      _ = i₂ ≫ π₂ ≫ (i₂ ≫ π₂) ≫ (i₂ ≫ π₂) := by
          rw [← Category.assoc a b a, hba]; simp only [Category.assoc]; rw [reassoc_of% hba]
      _ = 𝟙 D₂ := by rw [h₂, Category.id_comp, Category.comp_id, h₂]

/-- **Equivalent retract idempotents give isomorphic retracts.** -/
theorem retract_iso_of_idem_equiv {Z D₁ D₂ : C} (i₁ : D₁ ⟶ Z) (π₁ : Z ⟶ D₁) (i₂ : D₂ ⟶ Z)
    (π₂ : Z ⟶ D₂) (h₁ : i₁ ≫ π₁ = 𝟙 D₁) (h₂ : i₂ ≫ π₂ = 𝟙 D₂) (a b : Z ⟶ Z)
    (hab : b ≫ a = π₁ ≫ i₁) (hba : a ≫ b = π₂ ≫ i₂) :
    ∃ e : D₁ ≅ D₂, e.hom = i₁ ≫ b ≫ π₂ ∧ e.inv = i₂ ≫ a ≫ π₁ :=
  ⟨retractIso i₁ π₁ i₂ π₂ h₁ h₂ a b hab hba, rfl, rfl⟩

/-- **Finiteness of retracts of an object with matrix-order endomorphisms.**
Among infinitely many retracts `D n` of `Z` whose idempotents `π n ≫ i n` lie in a submonoid
`T ≤ End Z` multiplicatively isomorphic to a full-rank `ℤ`-order in `M_k(ℚ)`, two distinct
ones are isomorphic through `i m ≫ a ≫ π n` for some `a ∈ T`. -/
theorem finite_retracts_of_matrix_order {J : Type*} [Infinite J] {Z : C} (D : J → C)
    (inc : ∀ n, D n ⟶ Z) (π : ∀ n, Z ⟶ D n) (hret : ∀ n, inc n ≫ π n = 𝟙 (D n))
    (T : Submonoid (End Z)) (hT : ∀ n, π n ≫ inc n ∈ T) {k : ℕ}
    (R : Subring (Matrix (Fin k) (Fin k) ℚ)) (hR : IsMatrixOrder R) (Φ : T ≃* R) :
    ∃ m n, m ≠ n ∧ ∃ e : D m ≅ D n, ∃ a ∈ T, e.hom = inc m ≫ a ≫ π n := by
  obtain ⟨I, hI, cls, hcls⟩ := finite_idempotent_classes_matrix_order R hR
  have hidem : ∀ n, (⟨π n ≫ inc n, hT n⟩ : T) * ⟨π n ≫ inc n, hT n⟩ = ⟨π n ≫ inc n, hT n⟩ :=
    fun n => Subtype.ext (by
      change (π n ≫ inc n) ≫ π n ≫ inc n = π n ≫ inc n
      rw [Category.assoc, reassoc_of% (hret n)])
  let ε : J → {e : R // e * e = e} := fun n =>
    ⟨Φ ⟨π n ≫ inc n, hT n⟩, by rw [← map_mul, hidem]⟩
  obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => cls (ε n))
  obtain ⟨a, b, hab, hba⟩ := hcls _ _ hmn
  have hab' : Φ.symm a * Φ.symm b = ⟨π m ≫ inc m, hT m⟩ := by
    rw [← map_mul, hab]; exact Φ.symm_apply_apply _
  have hba' : Φ.symm b * Φ.symm a = ⟨π n ≫ inc n, hT n⟩ := by
    rw [← map_mul, hba]; exact Φ.symm_apply_apply _
  obtain ⟨e, he, -⟩ := retract_iso_of_idem_equiv (inc m) (π m) (inc n) (π n) (hret m) (hret n)
    (Φ.symm a).1 (Φ.symm b).1 (congrArg Subtype.val hab') (congrArg Subtype.val hba')
  exact ⟨m, n, hne, e, (Φ.symm b).1, (Φ.symm b).2, he⟩

end Retracts

section MonHomEnd
variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The submonoid of monoid-object endomorphisms of `X`. -/
def monHomEnd (X : C) [MonObj X] : Submonoid (End X) where
  carrier := {f | IsMonHom f}
  one_mem' := by
    change IsMonHom (𝟙 X)
    infer_instance
  mul_mem' {f g} hf hg := by
    change IsMonHom (g ≫ f)
    have : IsMonHom f := hf
    have : IsMonHom g := hg
    infer_instance

end MonHomEnd

section PrincipalRetracts
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **Bottleneck 4a: finitely many retract targets force `uniformFrames`.**
If every `principalModel A d n` is a monoid-object retract of some `Z n`, the `Z n` fall into
finitely many monoid-isomorphism classes, and each monoid of monoid endomorphisms of `Z n`
is a full-rank `ℤ`-order in a matrix algebra over `ℚ`, then two principal models are
monoid-isomorphic, hence `uniformFrames A d.basis` and `allComparisons A d.basis`. -/
theorem uniformFrames_of_finite_retract_targets (sc : scalarEndomorphisms A)
    (Z : ℕ → FieldVariety (principalField A d.basis)) [∀ n, MonObj (Z n)]
    {I : Type*} [Finite I] (zc : ℕ → I)
    (hzc : ∀ m n, zc m = zc n → ∃ e : Z m ≅ Z n, IsMonHom e.hom)
    (inc : ∀ n, principalModel A d n ⟶ Z n) (π : ∀ n, Z n ⟶ principalModel A d n)
    [∀ n, IsMonHom (inc n)] [∀ n, IsMonHom (π n)] (hret : ∀ n, inc n ≫ π n = 𝟙 _)
    (k : ℕ → ℕ) (R : ∀ n, Subring (Matrix (Fin (k n)) (Fin (k n)) ℚ))
    (hR : ∀ n, IsMatrixOrder (R n)) (Φ : ∀ n, monHomEnd (Z n) ≃* R n) :
    uniformFrames A d.basis ∧ allComparisons A d.basis := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber zc
  let S := zc ⁻¹' {c}
  have : Infinite S := Set.infinite_coe_iff.mpr (Set.infinite_coe_iff.mp hc)
  obtain ⟨n₀, hn₀⟩ := (Set.infinite_coe_iff.mp hc).nonempty
  have hf : ∀ s : S, ∃ f : Z s.1 ≅ Z n₀, IsMonHom f.hom := fun s =>
    hzc s.1 n₀ (s.2.trans hn₀.symm)
  choose f hfm using hf
  have hfm' : ∀ s, IsMonHom (f s).inv := fun s => by have := hfm s; infer_instance
  obtain ⟨s, t, hst, e, a, ha, he⟩ := finite_retracts_of_matrix_order
    (fun s : S => principalModel A d s.1) (fun s => inc s.1 ≫ (f s).hom)
    (fun s => (f s).inv ≫ π s.1)
    (fun s => by simp [hret])
    (monHomEnd (Z n₀)) (fun s => by
      change IsMonHom (((f s).inv ≫ π s.1) ≫ inc s.1 ≫ (f s).hom)
      have := hfm s; have := hfm' s; infer_instance)
    (R n₀) (hR n₀) (Φ n₀)
  have hem : IsMonHom e.hom := by
    have : IsMonHom a := ha
    have := hfm s; have := hfm' t
    rw [he]; infer_instance
  have hunif : uniformFrames A d.basis := by
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hst) with hlt | hgt
    · have : IsMonHom e.symm.hom := by change IsMonHom e.inv; infer_instance
      exact principal_collision A d sc hlt e.symm
    · exact principal_collision A d sc hgt e
  exact ⟨hunif, compare_frames A d.basis hunif⟩

end PrincipalRetracts

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

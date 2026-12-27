/- Ravel Project, various models
**Piece 2, Sub-part 2.1: Base-change invariance of the normalized `p`-adic Jacobian step exponent,
Galois descent of the evaluation subalgebra and augmentation cotangent, and varying-field tower
stabilization.**

* `vecMul_baseChange_quot_card`, `jacMap_map_quot_card`, `normJacExp_baseChange_eq`: for any finite
  free extension `B / A` of rank `d = |ι|` (`b : Module.Basis ι A B`), extending scalars of an
  integral formal morphism `ψ` multiplies the `p`-adic Jacobian exponent by `d`, leaving the
  normalized exponent `e / [E : F_v]` strictly invariant.
* `algAugCot_baseChange_equiv`, `algAugCot_baseChange_card`: for an augmented `A`-algebra `(S, ε)`
  and finite free `B / A` of rank `d`, `algAugCot (B ⊗_A S) ≃ₗ[A] (ι → algAugCot S)`, hence
  `Nat.card (algAugCot (B ⊗_A S)) = (Nat.card (algAugCot S)) ^ d`.
* `galois_linearIndependent_equivariant`, `dvr_pi_submodule_isClosed`, `galois_restrict_dvr`,
  `exists_evalA_baseChange_equiv_evalB`, `galois_descent_jacMap_card`: for a `Gal(E/K)`-invariant
  finite `p`-subgroup `H` over an `𝔪_B`-adic complete DVR `B` finite free of rank `d` over a PID
  `A`, the descended evaluation subalgebra `S_A = evalA.range ⊆ (H → B)` satisfies
  `B ⊗_A S_A ≃ₐ[B] evalB.range`, forcing
  `Nat.card (dΓ ⧸ d(ψ ∘ Γ)) = (Nat.card (algAugCot S_A)) ^ d` — so `d` divides the `p`-adic
  Jacobian exponent and the local step exponent `e_v(H) ∈ ℕ` is independent of `E`.
* `varying_field_formal_tower_stabilizes`: stabilization of the descended local exponents `e_v(n)`
  and `eDual_v(n)` across a varying tower of splitting fields `E_0 ⊆ E_1 ⊆ …`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalGlobalHeight
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Matrix

section MatrixAndJacBaseChange
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {ι : Type*} [Fintype ι] {σ : Type*} [Fintype σ]

/-- Coordinate isomorphism `(σ → B) ≃ₗ[A] (ι → σ → A)` induced by an `A`-basis `b` of `B`. -/
def piBasisEquiv (b : Module.Basis ι A B) : (σ → B) ≃ₗ[A] (ι → σ → A) where
  toFun v k i := b.repr (v i) k
  invFun w i := b.repr.symm (Finsupp.equivFunOnFinite.symm fun k => w k i)
  map_add' v₁ v₂ := by ext k i; simp
  map_smul' a v := by ext k i; simp
  left_inv v := by
    funext i
    dsimp only
    have h : (Finsupp.equivFunOnFinite.symm fun k => b.repr (v i) k) = b.repr (v i) := by
      ext k; simp
    rw [h, LinearEquiv.symm_apply_apply]
  right_inv w := by
    funext k i
    simp

/-- `piBasisEquiv` intertwines `vecMul (M.map (algebraMap A B))` with coordinatewise `vecMul M`. -/
theorem piBasisEquiv_vecMul (b : Module.Basis ι A B) (M : Matrix σ σ A) (v : σ → B) :
    piBasisEquiv b (v ᵥ* M.map (algebraMap A B)) = fun k => (piBasisEquiv b v k) ᵥ* M := by
  funext k j
  change b.repr (∑ i, v i * algebraMap A B (M i j)) k = ∑ i, b.repr (v i) k * M i j
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (v i), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Quotient isomorphism `((σ → B) ⧸ range (vecMul (M.map φ))) ≃ₗ[A] (ι → (σ → A) ⧸ range (vecMul M))`. -/
def vecMul_baseChange_quot_equiv (b : Module.Basis ι A B) (M : Matrix σ σ A) :
    ((σ → B) ⧸ LinearMap.range (Matrix.vecMulLinear (M.map (algebraMap A B)))) ≃ₗ[A]
      (ι → (σ → A) ⧸ LinearMap.range (Matrix.vecMulLinear M)) := by
  let q : (σ → B) →ₗ[A] (ι → (σ → A) ⧸ LinearMap.range (Matrix.vecMulLinear M)) :=
    { toFun := fun v k => Submodule.Quotient.mk (piBasisEquiv b v k)
      map_add' := fun v₁ v₂ => by funext k; simp [map_add]
      map_smul' := fun a v => by funext k; simp [map_smul] }
  have hsurj : Function.Surjective q := fun y => by
    choose w hw using fun k => Submodule.Quotient.mk_surjective _ (y k)
    refine ⟨(piBasisEquiv b).symm w, funext fun k => ?_⟩
    change Submodule.Quotient.mk (piBasisEquiv b ((piBasisEquiv b).symm w) k) = y k
    rw [LinearEquiv.apply_symm_apply, hw]
  have hker : LinearMap.ker q =
      (LinearMap.range (Matrix.vecMulLinear (M.map (algebraMap A B)))).restrictScalars A := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, LinearMap.mem_range,
      funext_iff, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, q, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro hv
      choose u hu using hv
      refine ⟨(piBasisEquiv b).symm u, fun j => ?_⟩
      have heq : (piBasisEquiv b).symm u ᵥ* M.map (algebraMap A B) = v := by
        apply (piBasisEquiv b).injective
        rw [piBasisEquiv_vecMul, LinearEquiv.apply_symm_apply]
        funext k i; exact hu k i
      exact congrFun heq j
    · rintro ⟨w, hw⟩ k
      refine ⟨piBasisEquiv b w k, fun j => ?_⟩
      have hw' : w ᵥ* M.map (algebraMap A B) = v := funext hw
      have h := congrFun (congrFun (piBasisEquiv_vecMul b M w) k) j
      rw [hw'] at h
      exact h.symm
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj)

/-- **Matrix base-change cokernel cardinality**: extending scalars along a free extension of rank
`d = Fintype.card ι` raises `#(A^σ ⧸ range (vecMul M))` to the `d`-th power. -/
theorem vecMul_baseChange_quot_card (b : Module.Basis ι A B) (M : Matrix σ σ A) :
    Nat.card ((σ → B) ⧸ LinearMap.range (Matrix.vecMulLinear (M.map (algebraMap A B)))) =
      (Nat.card ((σ → A) ⧸ LinearMap.range (Matrix.vecMulLinear M))) ^ Fintype.card ι := by
  rw [Nat.card_congr (vecMul_baseChange_quot_equiv b M).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]

theorem linPart_map {R S τ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPowerSeries τ R) (i : τ) :
    linPart (MvPowerSeries.map φ f) i = φ (linPart f i) := by
  change coeff (Finsupp.single i 1) (MvPowerSeries.map φ f) = φ (coeff (Finsupp.single i 1) f)
  exact coeff_map φ _ f

private theorem jacMap_eq_vecMul_ring {R : Type*} [CommRing R] [DecidableEq σ]
    (ψ : σ → MvPowerSeries σ R) (v : σ → R) :
    jacMap ψ v = v ᵥ* Matrix.of (fun j i => linPart (ψ j) i) := by
  funext i
  simp [jacMap_apply, Matrix.vecMul, dotProduct, smul_eq_mul]

/-- **Formal Jacobian base-change cokernel cardinality**: for any `ψ : σ → A⟦σ⟧` and finite free
`B / A` of rank `d = |ι|`, `#(B^σ ⧸ jacMap (ψ.map)) = (#(A^σ ⧸ jacMap ψ)) ^ d`. -/
theorem jacMap_map_quot_card [DecidableEq σ] (b : Module.Basis ι A B)
    (ψ : σ → MvPowerSeries σ A) :
    Nat.card ((σ → B) ⧸ LinearMap.range (jacMap fun i => MvPowerSeries.map (algebraMap A B) (ψ i))) =
      (Nat.card ((σ → A) ⧸ LinearMap.range (jacMap ψ))) ^ Fintype.card ι := by
  let M : Matrix σ σ A := Matrix.of fun j i => linPart (ψ j) i
  have hA : jacMap ψ = Matrix.vecMulLinear M :=
    LinearMap.ext fun v => jacMap_eq_vecMul_ring ψ v
  have hB : jacMap (fun i => MvPowerSeries.map (algebraMap A B) (ψ i)) =
      Matrix.vecMulLinear (M.map (algebraMap A B)) := by
    apply LinearMap.ext fun v => ?_
    rw [jacMap_eq_vecMul_ring]
    change v ᵥ* Matrix.of (fun j i => linPart (MvPowerSeries.map (algebraMap A B) (ψ j)) i) =
      v ᵥ* M.map (algebraMap A B)
    congr 1
  rw [hA, hB]
  exact vecMul_baseChange_quot_card b M

/-- **Exact base-change invariance of the normalized `p`-adic Jacobian exponent**: if
`#(A^σ ⧸ jacMap ψ) = p ^ e` and `#(B^σ ⧸ jacMap (ψ.map)) = p ^ e'`, then `e' = |ι| * e`. -/
theorem normJacExp_baseChange_eq [DecidableEq σ] (b : Module.Basis ι A B)
    {p : ℕ} (hp : p.Prime) (ψ : σ → MvPowerSeries σ A) {e e' : ℕ}
    (hA : Nat.card ((σ → A) ⧸ LinearMap.range (jacMap ψ)) = p ^ e)
    (hB : Nat.card ((σ → B) ⧸
        LinearMap.range (jacMap fun i => MvPowerSeries.map (algebraMap A B) (ψ i))) = p ^ e') :
    e' = Fintype.card ι * e := by
  have h := jacMap_map_quot_card b ψ
  rw [hA, hB, ← pow_mul, mul_comm] at h
  exact Nat.pow_right_injective hp.two_le h

end MatrixAndJacBaseChange

section CotangentBaseChange
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {ι : Type*} [Fintype ι] {S : Type*} [CommRing S] [Algebra A S]

/-- Base-changed augmentation `id ⊗ ε : B ⊗_A S →ₐ[B] B` from `ε : S →ₐ[A] A`. -/
def tensorAugMap (ε : S →ₐ[A] A) : TensorProduct A B S →ₐ[B] B where
  toRingHom := (Algebra.TensorProduct.lift (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
    fun _ _ => Commute.all _ _).toRingHom
  commutes' x := by
    change Algebra.TensorProduct.lift (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
      (fun _ _ => Commute.all _ _) (x ⊗ₜ[A] 1) = x
    simp

theorem tensorAugMap_tmul (ε : S →ₐ[A] A) (x : B) (s : S) :
    tensorAugMap (B := B) ε (x ⊗ₜ[A] s) = x * algebraMap A B (ε s) := by
  change Algebra.TensorProduct.lift (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
    (fun _ _ => Commute.all _ _) (x ⊗ₜ[A] s) = _
  simp

/-- `A`-linear isomorphism `B ⊗_A S ≃ₗ[A] (ι → S)` from an `A`-basis `b` of `B`. -/
def tensorBasisEquiv (b : Module.Basis ι A B) : TensorProduct A B S ≃ₗ[A] (ι → S) :=
  let fwd : TensorProduct A B S →ₗ[A] (ι → S) :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun s k => b.repr x k • s
            map_add' := fun s₁ s₂ => funext fun k => smul_add _ s₁ s₂
            map_smul' := fun a s => funext fun k => by
              change b.repr x k • (a • s) = a • (b.repr x k • s)
              rw [smul_comm] }
        map_add' := fun x₁ x₂ => LinearMap.ext fun s => funext fun k => by
          change b.repr (x₁ + x₂) k • s = b.repr x₁ k • s + b.repr x₂ k • s
          rw [map_add, Finsupp.add_apply, add_smul]
        map_smul' := fun a x => LinearMap.ext fun s => funext fun k => by
          change b.repr (a • x) k • s = a • (b.repr x k • s)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
  let bwd : (ι → S) →ₗ[A] TensorProduct A B S :=
    { toFun := fun f => ∑ k : ι, b k ⊗ₜ[A] f k
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact TensorProduct.tmul_add _ _ _
      map_smul' := fun a f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact TensorProduct.tmul_smul a (b k) (f k) }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun f => funext fun j => by
      change (fwd (∑ k : ι, b k ⊗ₜ[A] f k)) j = f j
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [fwd, b.repr_self]
      · intro k _ hkj; simp [fwd, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hkj)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)
    (TensorProduct.ext' fun x s => by
      change ∑ k : ι, b k ⊗ₜ[A] (b.repr x k • s) = x ⊗ₜ[A] s
      conv_rhs => rw [← b.sum_repr x]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.smul_tmul])

theorem tensorBasisEquiv_tmul (b : Module.Basis ι A B) (x : B) (s : S) (k : ι) :
    tensorBasisEquiv (S := S) b (x ⊗ₜ[A] s) k = b.repr x k • s := rfl

theorem tensorBasisEquiv_symm_apply (b : Module.Basis ι A B) (f : ι → S) :
    (tensorBasisEquiv (S := S) b).symm f = ∑ k : ι, b k ⊗ₜ[A] f k := rfl

theorem mem_algAugIdeal_tensor_iff (b : Module.Basis ι A B) (ε : S →ₐ[A] A)
    (t : TensorProduct A B S) :
    t ∈ algAugIdeal (tensorAugMap (B := B) ε) ↔
      ∀ k : ι, tensorBasisEquiv (S := S) b t k ∈ algAugIdeal ε := by
  have hcoord : ∀ t : TensorProduct A B S,
      tensorAugMap (B := B) ε t = ∑ k : ι, ε (tensorBasisEquiv (S := S) b t k) • b k := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x s =>
      rw [tensorAugMap_tmul]
      conv_lhs => rw [← b.sum_repr x]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tensorBasisEquiv_tmul, map_smul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
        map_mul, mul_assoc, mul_comm (b k), ← mul_assoc]
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add, Pi.add_apply, map_add, add_smul]
  change tensorAugMap (B := B) ε t = 0 ↔ ∀ k : ι, ε (tensorBasisEquiv (S := S) b t k) = 0
  rw [hcoord t]
  constructor
  · intro h k
    have hk := congrArg (fun z => b.repr z k) h
    rw [map_zero, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single k] at hk
    · simpa [b.repr_self] using hk
    · intro j _ hjk; simp [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjk)]
    · intro hk'; exact (hk' (Finset.mem_univ k)).elim
  · intro h
    exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_smul]

theorem mem_algAugIdeal_sq_tensor_iff (b : Module.Basis ι A B) (ε : S →ₐ[A] A)
    (t : TensorProduct A B S) :
    t ∈ algAugIdeal (tensorAugMap (B := B) ε) ^ 2 ↔
      ∀ k : ι, tensorBasisEquiv (S := S) b t k ∈ algAugIdeal ε ^ 2 := by
  constructor
  · intro ht
    rw [pow_two] at ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro x hx y hy k
      rw [mem_algAugIdeal_tensor_iff b ε] at hx hy
      have hx' : x = ∑ i : ι, b i ⊗ₜ[A] tensorBasisEquiv (S := S) b x i :=
        ((tensorBasisEquiv (S := S) b).symm_apply_apply x).symm
      have hy' : y = ∑ j : ι, b j ⊗ₜ[A] tensorBasisEquiv (S := S) b y j :=
        ((tensorBasisEquiv (S := S) b).symm_apply_apply y).symm
      have hxy : x * y = ∑ i : ι, ∑ j : ι,
          (b i * b j) ⊗ₜ[A] (tensorBasisEquiv (S := S) b x i * tensorBasisEquiv (S := S) b y j) := by
        conv_lhs => rw [hx', hy']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
      rw [hxy, map_sum, Finset.sum_apply]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [map_sum, Finset.sum_apply]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [tensorBasisEquiv_tmul, Algebra.smul_def, pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hx i) (hy j))
    · intro u v hu hv k
      rw [map_add, Pi.add_apply]
      exact Ideal.add_mem _ (hu k) (hv k)
  · intro ht
    have ht' : t = ∑ k : ι, b k ⊗ₜ[A] tensorBasisEquiv (S := S) b t k :=
      ((tensorBasisEquiv (S := S) b).symm_apply_apply t).symm
    rw [ht']
    refine Ideal.sum_mem _ fun k _ => ?_
    have hmem : ∀ s ∈ algAugIdeal ε ^ 2, ∀ x : B,
        x ⊗ₜ[A] s ∈ algAugIdeal (tensorAugMap (B := B) ε) ^ 2 := by
      intro s hs
      rw [pow_two] at hs
      refine Submodule.mul_induction_on hs ?_ ?_
      · intro s₁ hs₁ s₂ hs₂ x
        change ε s₁ = 0 at hs₁
        change ε s₂ = 0 at hs₂
        have h1 : (1 : B) ⊗ₜ[A] s₁ ∈ algAugIdeal (tensorAugMap (B := B) ε) := by
          change tensorAugMap (B := B) ε ((1 : B) ⊗ₜ[A] s₁) = 0
          rw [tensorAugMap_tmul, hs₁, map_zero, mul_zero]
        have h2 : x ⊗ₜ[A] s₂ ∈ algAugIdeal (tensorAugMap (B := B) ε) := by
          change tensorAugMap (B := B) ε (x ⊗ₜ[A] s₂) = 0
          rw [tensorAugMap_tmul, hs₂, map_zero, mul_zero]
        have hmul : x ⊗ₜ[A] (s₁ * s₂) = ((1 : B) ⊗ₜ[A] s₁) * (x ⊗ₜ[A] s₂) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hmul, pow_two]
        exact Ideal.mul_mem_mul h1 h2
      · intro u v hu hv x
        rw [TensorProduct.tmul_add]
        exact Ideal.add_mem _ (hu x) (hv x)
    exact hmem _ (ht k) (b k)

/-- **Base-change isomorphism on augmentation cotangent modules**: for any finite free extension
`B / A` (`b : Module.Basis ι A B`), `algAugCot (B ⊗_A S) ≃+ (ι → algAugCot S)`. -/
def algAugCot_baseChange_equiv (b : Module.Basis ι A B) (ε : S →ₐ[A] A) :
    algAugCot (tensorAugMap (B := B) ε) ≃+ (ι → algAugCot ε) := by
  let mkCot : (s : S) → s ∈ algAugIdeal ε → algAugCot ε :=
    fun s hs => Submodule.Quotient.mk (⟨s, hs⟩ : (algAugIdeal ε).restrictScalars A)
  let q : ((algAugIdeal (tensorAugMap (B := B) ε)).restrictScalars B) →+ (ι → algAugCot ε) :=
    { toFun := fun x k => mkCot (tensorBasisEquiv (S := S) b x.1 k)
        ((mem_algAugIdeal_tensor_iff b ε x.1).mp x.2 k)
      map_zero' := funext fun k => by
        change Submodule.Quotient.mk (⟨tensorBasisEquiv (S := S) b 0 k, _⟩ :
          (algAugIdeal ε).restrictScalars A) = 0
        have h0 : (⟨tensorBasisEquiv (S := S) b 0 k,
            (mem_algAugIdeal_tensor_iff b ε 0).mp (Ideal.zero_mem _) k⟩ :
            (algAugIdeal ε).restrictScalars A) = 0 := Subtype.ext (by simp)
        rw [h0, Submodule.Quotient.mk_zero]
      map_add' := fun x y => funext fun k => by
        let xk : (algAugIdeal ε).restrictScalars A :=
          ⟨tensorBasisEquiv (S := S) b x.1 k, (mem_algAugIdeal_tensor_iff b ε x.1).mp x.2 k⟩
        let yk : (algAugIdeal ε).restrictScalars A :=
          ⟨tensorBasisEquiv (S := S) b y.1 k, (mem_algAugIdeal_tensor_iff b ε y.1).mp y.2 k⟩
        let xyk : (algAugIdeal ε).restrictScalars A :=
          ⟨tensorBasisEquiv (S := S) b (x.1 + y.1) k,
            (mem_algAugIdeal_tensor_iff b ε (x.1 + y.1)).mp (Ideal.add_mem _ x.2 y.2) k⟩
        change (Submodule.Quotient.mk xyk : algAugCot ε) =
          (Submodule.Quotient.mk xk : algAugCot ε) + (Submodule.Quotient.mk yk : algAugCot ε)
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        change tensorBasisEquiv (S := S) b (x.1 + y.1) k =
          tensorBasisEquiv (S := S) b x.1 k + tensorBasisEquiv (S := S) b y.1 k
        rw [map_add, Pi.add_apply] }
  have hsurj : Function.Surjective q := fun y => by
    choose u hu using fun k => Submodule.Quotient.mk_surjective _ (y k)
    let t : TensorProduct A B S := (tensorBasisEquiv (S := S) b).symm fun k => (u k).1
    have ht : t ∈ algAugIdeal (tensorAugMap (B := B) ε) := by
      rw [mem_algAugIdeal_tensor_iff b ε]
      intro k
      change tensorBasisEquiv (S := S) b ((tensorBasisEquiv (S := S) b).symm fun j => (u j).1) k ∈
        algAugIdeal ε
      rw [LinearEquiv.apply_symm_apply]
      exact (u k).2
    refine ⟨⟨t, ht⟩, funext fun k => ?_⟩
    have heq : (⟨tensorBasisEquiv (S := S) b t k,
        (mem_algAugIdeal_tensor_iff b ε t).mp ht k⟩ : (algAugIdeal ε).restrictScalars A) = u k := by
      apply Subtype.ext
      change tensorBasisEquiv (S := S) b
        ((tensorBasisEquiv (S := S) b).symm fun j => (u j).1) k = (u k).1
      rw [LinearEquiv.apply_symm_apply]
    change Submodule.Quotient.mk (⟨tensorBasisEquiv (S := S) b t k,
      (mem_algAugIdeal_tensor_iff b ε t).mp ht k⟩ : (algAugIdeal ε).restrictScalars A) = y k
    rw [heq, hu]
  have hker : q.ker =
      (Submodule.comap ((algAugIdeal (tensorAugMap (B := B) ε)).restrictScalars B).subtype
        ((algAugIdeal (tensorAugMap (B := B) ε) ^ 2 : Ideal (TensorProduct A B S)).restrictScalars
          B)).toAddSubgroup := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, Submodule.mem_toAddSubgroup,
      Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem, q,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkCot, Submodule.Quotient.mk_eq_zero]
    exact (mem_algAugIdeal_sq_tensor_iff b ε x).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q hsurj)

/-- **Cardinality of the base-changed augmentation cotangent**:
`Nat.card (algAugCot (B ⊗_A S)) = (Nat.card (algAugCot S)) ^ |ι|`. -/
theorem algAugCot_baseChange_card (b : Module.Basis ι A B) (ε : S →ₐ[A] A) :
    Nat.card (algAugCot (tensorAugMap (B := B) ε)) =
      (Nat.card (algAugCot ε)) ^ Fintype.card ι := by
  rw [Nat.card_congr (algAugCot_baseChange_equiv b ε).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]

/-- **Descended step Jacobian cardinality**: if `(evalB J x hx hvan).range` over `B` is isomorphic
as an augmented `B`-algebra to `B ⊗_A S` for an augmented `A`-algebra `(S, ε)`, then
`#(dΓ ⧸ d(ψ ∘ Γ)) = (#(algAugCot ε)) ^ |ι|`. -/
theorem jacMap_quot_card_of_descended_evalRing (b : Module.Basis ι A B)
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
    [CompleteSpace B] [T2Space B]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    {Γ ψ : σ → MvPowerSeries σ B}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hjac : Function.Injective (jacMap Γ))
    {P : Type*} [Fintype P] (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I)
    (hvan : ∀ p i, aeval (IntFGL.hasEval_pt J (hx p)) (ψ i) = 0)
    (p₀ : P) (hp₀ : x p₀ = 0) (hevinj : Function.Injective (IntFGL.evalB J x hx hvan))
    (ε : S →ₐ[A] A)
    (eqv : TensorProduct A B S ≃ₐ[B] (IntFGL.evalB J x hx hvan).range)
    (hε : ∀ t, evalAugMap (IntFGL.evalB J x hx hvan).range p₀ (eqv t) = tensorAugMap ε t) :
    Nat.card (LinearMap.range (jacMap Γ) ⧸
        Submodule.comap (LinearMap.range (jacMap Γ)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i)))) =
      (Nat.card (algAugCot ε)) ^ Fintype.card ι := by
  let e1 := latticeEquiv_evalAugCot J hψ0 x hx hvan hΓ0 hjac p₀ hp₀ hevinj
  let e2 := algAugCot_congr eqv hε
  rw [Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv, algAugCot_baseChange_card b ε]

end CotangentBaseChange

section GaloisDescentEvalRing

section MinimalRelation
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E] [FiniteDimensional K E]

/-- **Dedekind–Artin minimal-relation lemma for Galois descent**: if a family `v : Fin m → (P → E)`
is `Gal(E/K)`-equivariant (`∀ g p, g (v j p) = v j (act g p)`) and `K`-linearly independent, then
it is `E`-linearly independent. -/
theorem galois_linearIndependent_equivariant {P : Type*}
    (act : (E ≃ₐ[K] E) → P ≃ P) {m : ℕ} (v : Fin m → P → E)
    (heqv : ∀ (g : E ≃ₐ[K] E) (j : Fin m) (p : P), g (v j p) = v j (act g p))
    (hK : LinearIndependent K v) : LinearIndependent E v := by
  classical
  rw [Fintype.linearIndependent_iff]
  by_contra hnot
  push Not at hnot
  let supp (c : Fin m → E) : Finset (Fin m) := Finset.univ.filter fun j => c j ≠ 0
  let P_rel : ℕ → Prop := fun k =>
    ∃ c : Fin m → E, (∑ j, c j • v j = 0) ∧ (supp c).card = k ∧ 0 < k
  have hex : ∃ k, P_rel k := by
    obtain ⟨c, hc0, i, hi⟩ := hnot
    refine ⟨(supp c).card, c, hc0, rfl, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  let k₀ := Nat.find hex
  obtain ⟨c, hc0, hcard, hkpos⟩ := Nat.find_spec hex
  have hmin : ∀ d : Fin m → E, (∑ j, d j • v j = 0) → (supp d).card < k₀ → d = 0 := by
    intro d hd hlt
    by_contra hd0
    have hpos : 0 < (supp d).card := by
      rw [Finset.card_pos]
      obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (funext hall)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    exact Nat.find_min hex hlt ⟨d, hd, rfl, hpos⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c j₀ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hcard.symm ▸ hkpos)
    exact ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
  let c' : Fin m → E := fun j => (c j₀)⁻¹ * c j
  have hc'0 : ∑ j, c' j • v j = 0 := by
    have hsmul := congrArg ((c j₀)⁻¹ • ·) hc0
    simp only [smul_zero, Finset.smul_sum, smul_smul] at hsmul
    exact hsmul
  have hc'j0 : c' j₀ = 1 := inv_mul_cancel₀ hj₀
  have hsupp_eq : supp c' = supp c := by
    ext j
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, c', mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨inv_ne_zero hj₀, h⟩⟩
  have hfix : ∀ (g : E ≃ₐ[K] E) (j : Fin m), g (c' j) = c' j := by
    intro g
    let d : Fin m → E := fun j => g (c' j) - c' j
    have hd0 : ∑ j, d j • v j = 0 := by
      have hg0 : ∑ j, g (c' j) • v j = 0 := by
        funext p
        have hp := congrFun hc'0 ((act g).symm p)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
        have hgp := congrArg g hp
        rw [map_zero, map_sum] at hgp
        refine (Finset.sum_congr rfl fun j _ => ?_).trans hgp
        symm
        rw [map_mul, heqv g j ((act g).symm p), Equiv.apply_symm_apply]
      calc ∑ j, d j • v j = (∑ j, g (c' j) • v j) - (∑ j, c' j • v j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [d, sub_smul]
        _ = 0 := by rw [hg0, hc'0, sub_zero]
    have hsub : supp d ⊂ supp c' := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [hc'j0]; exact one_ne_zero⟩, ?_⟩
        simp [supp, d, hc'j0]
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, fun hcj => hj.2 ?_⟩
        simp [d, hcj]
    have hlt : (supp d).card < k₀ := by
      change (supp d).card < Nat.find hex
      rw [← hcard, ← hsupp_eq]
      exact Finset.card_lt_card hsub
    have hd_zero := hmin d hd0 hlt
    intro j
    exact sub_eq_zero.mp (congrFun hd_zero j)
  have hmemK : ∀ j : Fin m, ∃ a : K, algebraMap K E a = c' j := fun j =>
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => hfix g j
  choose a ha using hmemK
  have ha0 : ∑ j, a j • v j = 0 := by
    calc ∑ j, a j • v j = ∑ j, c' j • v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          funext p
          change a j • v j p = c' j * v j p
          rw [Algebra.smul_def, ha j]
      _ = 0 := hc'0
  have ha_zero := Fintype.linearIndependent_iff.mp hK a ha0 j₀
  have h1 : (0 : E) = 1 := by
    calc (0 : E) = algebraMap K E (a j₀) := by rw [ha_zero, map_zero]
      _ = c' j₀ := ha j₀
      _ = 1 := hc'j0
  exact zero_ne_one h1

end MinimalRelation

section DVRClosedSubmodule
set_option linter.unusedSectionVars false
variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
  [CompleteSpace B] [T2Space B]

/-- In an `𝔪`-adic DVR, every nonzero principal ideal `a · B` is open (being `𝔪^k`). -/
theorem dvr_span_singleton_isOpen (hadic : IsAdic (IsLocalRing.maximalIdeal B))
    {a : B} (ha : a ≠ 0) :
    IsOpen (Ideal.span {a} : Set B) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hm : IsLocalRing.maximalIdeal B = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hspan : Ideal.span {a} = IsLocalRing.maximalIdeal B ^ k := by
    rw [hm, Ideal.span_singleton_pow, hu, Ideal.span_singleton_mul_left_unit u.isUnit]
  rw [hspan]
  exact isOpen_of_adic hadic (le_refl (IsLocalRing.maximalIdeal B ^ k))

/-- In an `𝔪`-adic `T2` DVR, every ideal `I : Ideal B` is closed. -/
theorem dvr_ideal_isClosed (hadic : IsAdic (IsLocalRing.maximalIdeal B)) (I : Ideal B) :
    IsClosed (I : Set B) := by
  by_cases hI : I = ⊥
  · subst hI
    change IsClosed ({0} : Set B)
    exact isClosed_singleton
  · obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    have ha : a ≠ 0 := by
      intro ha0; apply hI; simp [ha0]
    exact AddSubgroup.isClosed_of_isOpen (Ideal.span {a}).toAddSubgroup
      (dvr_span_singleton_isOpen hadic ha)

/-- **Every `B`-submodule of `Fin n → B` over an `𝔪`-adic `T2` DVR `B` is closed.** -/
theorem dvr_fin_submodule_isClosed (hadic : IsAdic (IsLocalRing.maximalIdeal B)) :
    ∀ (n : ℕ) (N : Submodule B (Fin n → B)), IsClosed (N : Set (Fin n → B)) := by
  intro n
  induction n with
  | zero =>
    intro N
    have hsub : (N : Set (Fin 0 → B)) = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx]; exact N.zero_mem
    rw [hsub]; exact isClosed_univ
  | succ n ih =>
    intro N
    let π₀ : (Fin (n + 1) → B) →ₗ[B] B := LinearMap.proj 0
    let tail : (Fin (n + 1) → B) →ₗ[B] (Fin n → B) :=
      { toFun := fun v i => v i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπ₀_cont : Continuous π₀ := continuous_apply 0
    have htail_cont : Continuous tail := continuous_pi fun i => continuous_apply i.succ
    let N₀ : Submodule B (Fin n → B) := Submodule.map tail (N ⊓ LinearMap.ker π₀)
    have hN₀_closed : IsClosed (N₀ : Set (Fin n → B)) := ih N₀
    let I : Ideal B := Submodule.map π₀ N
    obtain ⟨a, haI⟩ := IsPrincipalIdealRing.principal I
    have hI_closed : IsClosed (I : Set B) := dvr_ideal_isClosed hadic I
    rw [← closure_subset_iff_isClosed]
    intro v hv
    have hv0 : v 0 ∈ I :=
      hI_closed.closure_subset (image_closure_subset_closure_image hπ₀_cont ⟨v, hv, rfl⟩)
    rw [haI, Ideal.mem_span_singleton] at hv0
    obtain ⟨c, hc⟩ := hv0
    have ha_mem : a ∈ I := by rw [haI]; exact Ideal.mem_span_singleton_self a
    obtain ⟨w, hwN, hw0⟩ := ha_mem
    change w 0 = a at hw0
    let v' : Fin (n + 1) → B := v - c • w
    have hv'0 : v' 0 = 0 := by
      change v 0 - c * w 0 = 0
      rw [hw0, hc, mul_comm, sub_self]
    have hv'_cl : v' ∈ closure (N : Set (Fin (n + 1) → B)) := by
      have hshift : Continuous (fun z : Fin (n + 1) → B => z - c • w) :=
        continuous_id.sub continuous_const
      have hsub : (fun z => z - c • w) '' (N : Set (Fin (n + 1) → B)) ⊆ N := by
        rintro _ ⟨z, hz, rfl⟩
        exact N.sub_mem hz (N.smul_mem c hwN)
      exact closure_mono hsub (image_closure_subset_closure_image hshift ⟨v, hv, rfl⟩)
    have htv' : tail v' ∈ N₀ := by
      change tail v' ∈ (N₀ : Set (Fin n → B))
      rw [← hN₀_closed.closure_eq, mem_closure_iff]
      intro U hU htv'U
      have hnhds : U ∈ nhds (tail v') := hU.mem_nhds htv'U
      rw [nhds_pi, Filter.mem_pi'] at hnhds
      obtain ⟨_, s, hs, hsubU⟩ := hnhds
      have hk_exists : ∀ i : Fin n, ∃ k : ℕ,
          ∀ b : B, b - tail v' i ∈ (IsLocalRing.maximalIdeal B ^ k : Ideal B) → b ∈ s i := by
        intro i
        have hmem0 : (fun b : B => b + tail v' i) ⁻¹' (s i) ∈ nhds (0 : B) := by
          have hcont : Continuous (fun b : B => b + tail v' i) := continuous_id.add continuous_const
          exact hcont.continuousAt.preimage_mem_nhds (by simpa using hs i)
        rw [(hadic.hasBasis_nhds_zero).mem_iff] at hmem0
        obtain ⟨k, _, hk⟩ := hmem0
        exact ⟨k, fun b hb => by
          have := hk hb
          simpa [sub_add_cancel] using this⟩
      choose k hk using hk_exists
      let K : ℕ := Finset.univ.sup k
      by_cases ha0 : a = 0
      · let W : Set (Fin (n + 1) → B) :=
          ⋂ i : Fin n, {z | z i.succ - v' i.succ ∈ (IsLocalRing.maximalIdeal B ^ K : Ideal B)}
        have hW_open : IsOpen W := isOpen_iInter_of_finite fun i =>
          (isOpen_of_adic hadic (le_refl (IsLocalRing.maximalIdeal B ^ K))).preimage
            ((continuous_apply i.succ).sub continuous_const)
        have hv'W : v' ∈ W := Set.mem_iInter.mpr fun i => by rw [Set.mem_ofPred_eq, sub_self]; exact Ideal.zero_mem _
        obtain ⟨u, huW, huN⟩ := (mem_closure_iff.mp hv'_cl) W hW_open hv'W
        have huW' : ∀ i : Fin n, u i.succ - v' i.succ ∈ (IsLocalRing.maximalIdeal B ^ K : Ideal B) :=
          fun i => Set.mem_iInter.mp huW i
        have hu0 : u 0 = 0 := by
          have hmemI : u 0 ∈ I := ⟨u, huN, rfl⟩
          rw [haI, ha0, Ideal.mem_span_singleton] at hmemI
          obtain ⟨r, hr⟩ := hmemI
          simpa using hr
        have htuN₀ : tail u ∈ N₀ := ⟨u, ⟨huN, hu0⟩, rfl⟩
        refine ⟨tail u, ?_, htuN₀⟩
        apply hsubU
        intro i _
        exact hk i (tail u i) (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) (huW' i))
      · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
        obtain ⟨e, u₀, hu₀⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
        have hm : IsLocalRing.maximalIdeal B = Ideal.span {ϖ} :=
          (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
        have ha_mk : Ideal.span {a} * IsLocalRing.maximalIdeal B ^ K =
            IsLocalRing.maximalIdeal B ^ (e + K) := by
          rw [hm, Ideal.span_singleton_pow, Ideal.span_singleton_pow, hu₀,
            Ideal.span_singleton_mul_left_unit u₀.isUnit, Ideal.span_singleton_mul_span_singleton,
            ← pow_add]
        let W : Set (Fin (n + 1) → B) :=
          {z | z 0 ∈ (IsLocalRing.maximalIdeal B ^ (e + K) : Ideal B)} ∩
          ⋂ i : Fin n, {z | z i.succ - v' i.succ ∈ (IsLocalRing.maximalIdeal B ^ K : Ideal B)}
        have hW_open : IsOpen W := IsOpen.inter
          ((isOpen_of_adic hadic (le_refl (IsLocalRing.maximalIdeal B ^ (e + K)))).preimage
            (continuous_apply 0))
          (isOpen_iInter_of_finite fun i =>
            (isOpen_of_adic hadic (le_refl (IsLocalRing.maximalIdeal B ^ K))).preimage
              ((continuous_apply i.succ).sub continuous_const))
        have hv'W : v' ∈ W := ⟨by rw [Set.mem_ofPred_eq, hv'0]; exact Ideal.zero_mem _,
          Set.mem_iInter.mpr fun i => by rw [Set.mem_ofPred_eq, sub_self]; exact Ideal.zero_mem _⟩
        obtain ⟨u, huW, huN⟩ := (mem_closure_iff.mp hv'_cl) W hW_open hv'W
        have hu0_mem : u 0 ∈ Ideal.span {a} * IsLocalRing.maximalIdeal B ^ K := by
          rw [ha_mk]; exact huW.1
        have hex_r : ∀ z ∈ Ideal.span {a} * IsLocalRing.maximalIdeal B ^ K,
            ∃ r ∈ (IsLocalRing.maximalIdeal B ^ K : Ideal B), a * r = z := by
          intro z hz
          refine Submodule.mul_induction_on hz ?_ ?_
          · intro x hx y hy
            rw [Ideal.mem_span_singleton] at hx
            obtain ⟨c', rfl⟩ := hx
            exact ⟨c' * y, Ideal.mul_mem_left _ c' hy, (mul_assoc a c' y).symm⟩
          · rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
            exact ⟨r₁ + r₂, Ideal.add_mem _ hr₁ hr₂, mul_add a r₁ r₂⟩
        obtain ⟨r, hrK, hur⟩ := hex_r (u 0) hu0_mem
        let u' : Fin (n + 1) → B := u - r • w
        have hu'N : u' ∈ N := N.sub_mem huN (N.smul_mem r hwN)
        have hu'0 : u' 0 = 0 := by
          change u 0 - r * w 0 = 0
          rw [hw0, ← hur, mul_comm, sub_self]
        have htu'N₀ : tail u' ∈ N₀ := ⟨u', ⟨hu'N, hu'0⟩, rfl⟩
        refine ⟨tail u', ?_, htu'N₀⟩
        apply hsubU
        intro i _
        have hdiff : tail u' i - tail v' i ∈ (IsLocalRing.maximalIdeal B ^ K : Ideal B) := by
          have heq : tail u' i - tail v' i = (u i.succ - v' i.succ) - r * w i.succ := by
            change (u i.succ - r * w i.succ) - v' i.succ = _
            ring
          rw [heq]
          exact Ideal.sub_mem _ (Set.mem_iInter.mp huW.2 i) (Ideal.mul_mem_right (w i.succ) _ hrK)
        exact hk i (tail u' i) (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) hdiff)
    obtain ⟨z, ⟨hzN, hz0⟩, hztail⟩ := htv'
    have hv'eq : v' = z := by
      funext j
      refine Fin.cases ?_ ?_ j
      · exact hv'0.trans hz0.symm
      · intro i; exact (congrFun hztail i).symm
    have hv'N : v' ∈ N := hv'eq ▸ hzN
    have hv_eq : v = v' + c • w := (sub_add_cancel v (c • w)).symm
    rw [hv_eq]
    exact N.add_mem hv'N (N.smul_mem c hwN)

/-- **Every `B`-submodule of `P → B` (for finite `P`) over an `𝔪`-adic `T2` DVR `B` is closed.** -/
theorem dvr_pi_submodule_isClosed (hadic : IsAdic (IsLocalRing.maximalIdeal B))
    {P : Type*} [Fintype P] (N : Submodule B (P → B)) :
    IsClosed (N : Set (P → B)) := by
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eL : (P → B) ≃ₗ[B] (Fin (Fintype.card P) → B) := LinearEquiv.funCongrLeft B B e.symm
  have heL_cont : Continuous eL := continuous_pi fun i => continuous_apply (e.symm i)
  have hpre : (N : Set (P → B)) = eL ⁻¹' (Submodule.map eL.toLinearMap N : Set _) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact (eL.injective hyx) ▸ hy
  rw [hpre]
  exact (dvr_fin_submodule_isClosed hadic (Fintype.card P) (Submodule.map eL.toLinearMap N)).preimage
    heL_cont

end DVRClosedSubmodule

section EvalAlgebraDescent
set_option linter.unusedSectionVars false
variable {A B K E : Type*}
  [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field E] [Algebra B E] [IsFractionRing B E]
  [Algebra K E] [Algebra A E] [IsScalarTower A K E] [IsScalarTower A B E]
  [IsGalois K E] [FiniteDimensional K E]
  {ι : Type*} [Fintype ι]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
  [CompleteSpace B] [T2Space B]

/-- Evaluation homomorphism `evalA : A⟦σ⟧ →ₐ[A] (P → B)` induced by `x : P → σ → B`. -/
def evalA {σ P : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I) :
    MvPowerSeries σ A →ₐ[A] (P → B) where
  toRingHom :=
    { toFun := fun f p => aeval (IntFGL.hasEval_pt J (hx p)) (MvPowerSeries.map (algebraMap A B) f)
      map_one' := funext fun p => by simp [map_one]
      map_mul' := fun f g => funext fun p => by simp [map_mul]
      map_zero' := funext fun p => by simp [map_zero]
      map_add' := fun f g => funext fun p => by simp [map_add] }
  commutes' a := funext fun p => by
    change aeval (IntFGL.hasEval_pt J (hx p))
      (MvPowerSeries.map (algebraMap A B) (MvPowerSeries.C a)) = algebraMap A B a
    rw [map_C, c_eq_algebraMap, AlgHom.commutes]; rfl

/-- Evaluation homomorphism `evalBAlg : B⟦σ⟧ →ₐ[B] (P → B)` induced by `x : P → σ → B`. -/
def evalBAlg {σ P : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I) :
    MvPowerSeries σ B →ₐ[B] (P → B) where
  toRingHom :=
    { toFun := fun f p => aeval (IntFGL.hasEval_pt J (hx p)) f
      map_one' := funext fun p => by simp [map_one]
      map_mul' := fun f g => funext fun p => by simp [map_mul]
      map_zero' := funext fun p => by simp [map_zero]
      map_add' := fun f g => funext fun p => by simp [map_add] }
  commutes' r := funext fun p => by
    change aeval (IntFGL.hasEval_pt J (hx p)) (MvPowerSeries.C r) = r
    rw [c_eq_algebraMap, AlgHom.commutes]; rfl

private theorem evalAAugMap_exists {σ P : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I) (p₀ : P) (hp₀ : x p₀ = 0)
    (s : (evalA (A := A) J x hx).range) :
    ∃ a : A, algebraMap A B a = s.1 p₀ := by
  obtain ⟨f, hf⟩ := s.2
  refine ⟨constantCoeff f, ?_⟩
  have h0 := IntFGL.aeval_pt_zero J (fun _ => J.I.zero_mem) (MvPowerSeries.map (algebraMap A B) f)
  have h1 := aeval_congr (IntFGL.hasEval_pt J (hx p₀))
    (IntFGL.hasEval_pt J (t := 0) fun _ => J.I.zero_mem) hp₀
    (MvPowerSeries.map (algebraMap A B) f)
  have hval : evalA (A := A) J x hx f p₀ = algebraMap A B (constantCoeff f) := by
    change aeval (IntFGL.hasEval_pt J (hx p₀)) (MvPowerSeries.map (algebraMap A B) f) = _
    rw [h1, h0, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  exact hval.symm.trans (congrFun hf p₀)

/-- The `A`-valued augmentation `s ↦ constantCoeff f` on `(evalA J x hx).range`, uniquely
determined by `algebraMap A B (εA s) = s.1 p₀` when `x p₀ = 0`. -/
def evalAAugMap {σ P : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I) (p₀ : P) (hp₀ : x p₀ = 0)
    (hinjAB : Function.Injective (algebraMap A B)) :
    (evalA (A := A) J x hx).range →ₐ[A] A where
  toFun s := (evalAAugMap_exists J x hx p₀ hp₀ s).choose
  map_one' := hinjAB (by rw [(evalAAugMap_exists J x hx p₀ hp₀ 1).choose_spec, map_one]; rfl)
  map_mul' s t := hinjAB (by
    rw [(evalAAugMap_exists J x hx p₀ hp₀ (s * t)).choose_spec, map_mul,
      (evalAAugMap_exists J x hx p₀ hp₀ s).choose_spec,
      (evalAAugMap_exists J x hx p₀ hp₀ t).choose_spec]; rfl)
  map_zero' := hinjAB (by rw [(evalAAugMap_exists J x hx p₀ hp₀ 0).choose_spec, map_zero]; rfl)
  map_add' s t := hinjAB (by
    rw [(evalAAugMap_exists J x hx p₀ hp₀ (s + t)).choose_spec, map_add,
      (evalAAugMap_exists J x hx p₀ hp₀ s).choose_spec,
      (evalAAugMap_exists J x hx p₀ hp₀ t).choose_spec]; rfl)
  commutes' a := hinjAB (by
    rw [(evalAAugMap_exists J x hx p₀ hp₀ (algebraMap A _ a)).choose_spec]; rfl)

theorem evalAAugMap_spec {σ P : Type*} [Fintype σ] [DecidableEq σ] (J : TopNilIdeal B)
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I) (p₀ : P) (hp₀ : x p₀ = 0)
    (hinjAB : Function.Injective (algebraMap A B))
    (s : (evalA (A := A) J x hx).range) :
    algebraMap A B (evalAAugMap J x hx p₀ hp₀ hinjAB s) = s.1 p₀ :=
  (evalAAugMap_exists J x hx p₀ hp₀ s).choose_spec

/-- Any Galois automorphism `g : E ≃ₐ[K] E` restricts to a continuous `A`-algebra automorphism of
the integrally closed finite free `A`-algebra `B` (an `𝔪_B`-adic DVR). -/
theorem galois_restrict_dvr (b : Module.Basis ι A B) (hadic : IsAdic (IsLocalRing.maximalIdeal B))
    (g : E ≃ₐ[K] E) :
    ∃ gB : B ≃ₐ[A] B, (∀ y : B, g (algebraMap B E y) = algebraMap B E (gB y)) ∧
      Continuous gB := by
  have _ : Module.Finite A B := Module.Finite.of_basis b
  have hinjBE : Function.Injective (algebraMap B E) := IsFractionRing.injective B E
  have hmem : ∀ (h : E ≃ₐ[K] E) (y : B), ∃ y' : B, algebraMap B E y' = h (algebraMap B E y) := by
    intro h y
    have hintA : IsIntegral A y := Algebra.IsIntegral.isIntegral y
    have hintE : IsIntegral A (h (algebraMap B E y)) :=
      (hintA.map (IsScalarTower.toAlgHom A B E)).map (h.restrictScalars A)
    have hintB : IsIntegral B (h (algebraMap B E y)) := hintE.tower_top
    obtain ⟨y', hy'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintB
    exact ⟨y', hy'⟩
  choose f hf using hmem g
  choose fi hfi using hmem g.symm
  let gB : B ≃ₐ[A] B :=
    { toFun := f
      invFun := fi
      left_inv := fun y => hinjBE (by rw [hfi, hf, AlgEquiv.symm_apply_apply])
      right_inv := fun y => hinjBE (by rw [hf, hfi, AlgEquiv.apply_symm_apply])
      map_mul' := fun x y => hinjBE (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_add' := fun x y => hinjBE (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun a => hinjBE (by
        rw [hf, ← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A K E,
          g.commutes]) }
  have hgB_eq : ∀ y : B, g (algebraMap B E y) = algebraMap B E (gB y) := fun y => (hf y).symm
  have hm_pre : ∀ k : ℕ, (gB : B → B) ⁻¹' ((IsLocalRing.maximalIdeal B ^ k : Ideal B) : Set B) =
      ((IsLocalRing.maximalIdeal B ^ k : Ideal B) : Set B) := by
    have hm1 : (IsLocalRing.maximalIdeal B).comap gB.toRingHom = IsLocalRing.maximalIdeal B := by
      ext y
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
      exact ⟨fun hu => by simpa using hu.map gB.symm.toRingHom, fun hu => hu.map gB.toRingHom⟩
    have hm_map : (IsLocalRing.maximalIdeal B).map gB.toRingHom = IsLocalRing.maximalIdeal B := by
      ext y
      constructor
      · intro hy
        have hle : (IsLocalRing.maximalIdeal B).map gB.toRingHom ≤ IsLocalRing.maximalIdeal B := by
          rw [Ideal.map_le_iff_le_comap, hm1]
        exact hle hy
      · intro hy
        have hpre : gB.symm y ∈ IsLocalRing.maximalIdeal B := by
          have : gB (gB.symm y) ∈ IsLocalRing.maximalIdeal B := by simpa using hy
          rw [← hm1]; exact this
        have := Ideal.mem_map_of_mem gB.toRingHom hpre
        simpa using this
    intro k
    have hpow : (IsLocalRing.maximalIdeal B ^ k).map gB.toRingHom =
        IsLocalRing.maximalIdeal B ^ k := by
      rw [Ideal.map_pow, hm_map]
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe]
    constructor
    · intro hy
      rw [← hpow] at hy
      have hsymm : (IsLocalRing.maximalIdeal B ^ k).map gB.toRingHom ≤
          (IsLocalRing.maximalIdeal B ^ k).comap gB.symm.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro z hz
        change gB.symm (gB z) ∈ (IsLocalRing.maximalIdeal B ^ k : Ideal B)
        simpa using hz
      simpa using hsymm hy
    · intro hy
      rw [← hpow]
      exact Ideal.mem_map_of_mem gB.toRingHom hy
  have hcont : Continuous gB := by
    refine continuous_of_continuousAt_zero gB.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [(hadic.hasBasis_nhds_zero).mem_iff] at hU
    obtain ⟨k, _, hk⟩ := hU
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨((IsLocalRing.maximalIdeal B ^ k : Ideal B) : Set B),
      (isOpen_of_adic hadic (le_refl (IsLocalRing.maximalIdeal B ^ k))).mem_nhds (Ideal.zero_mem _),
      fun y hy => hk ?_⟩
    rw [← hm_pre k] at hy
    exact hy
  exact ⟨gB, hgB_eq, hcont⟩

/-- **Galois descent of the evaluation subalgebra**: if `x : P → σ → B` is `Gal(E/K)`-invariant
and `(evalBAlg J x hx).range` is free of rank `|P|` over `B`, then the descended `A`-subalgebra
`S_A = (evalA J x hx).range ⊆ (P → B)` satisfies `B ⊗_A S_A ≃ₐ[B] (evalBAlg J x hx).range`
preserving the augmentation at `p₀`. -/
theorem exists_evalA_baseChange_equiv_evalB
    (b : Module.Basis ι A B) (hadic : IsAdic (IsLocalRing.maximalIdeal B))
    {σ P : Type*} [Fintype σ] [DecidableEq σ] [Fintype P]
    (J : TopNilIdeal B) (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I)
    (p₀ : P) (hp₀ : x p₀ = 0)
    (act : (E ≃ₐ[K] E) → P ≃ P)
    (hgal : ∀ (g : E ≃ₐ[K] E) (p : P) (i : σ),
      g (algebraMap B E (x p i)) = algebraMap B E (x (act g p) i))
    (hfreeB : Nonempty (Module.Basis P B (evalBAlg J x hx).range)) :
    ∃ (hinjAB : Function.Injective (algebraMap A B))
      (eqv : TensorProduct A B (evalA (A := A) J x hx).range ≃ₐ[B] (evalBAlg J x hx).range),
      ∀ t, evalAugMap (evalBAlg J x hx).range p₀ (eqv t) =
        tensorAugMap (B := B) (evalAAugMap J x hx p₀ hp₀ hinjAB) t := by
  have hinjAE : Function.Injective (algebraMap A E) := by
    have : algebraMap A E = (algebraMap K E).comp (algebraMap A K) :=
      IsScalarTower.algebraMap_eq A K E
    rw [this]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have hinjBE : Function.Injective (algebraMap B E) := IsFractionRing.injective B E
  have hinjAB : Function.Injective (algebraMap A B) := by
    intro a₁ a₂ h
    apply hinjAE
    rw [IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A B E, h]
  let SA := (evalA (A := A) J x hx).range
  let SB := (evalBAlg J x hx).range
  -- Step 1: `SA` is finitely generated free over the PID `A`
  have _ : Module.Free A B := Module.Free.of_basis b
  have _ : Module.Finite A B := Module.Finite.of_basis b
  have _ : Module.Free A (P → B) := Module.Free.pi A (fun _ : P => B)
  have _ : Module.Finite A (P → B) := Module.Finite.pi
  have hnoeth : IsNoetherian A (P → B) := isNoetherian_of_isNoetherianRing_of_finite A (P → B)
  have _ : Module.Finite A SA :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian SA.toSubmodule)
  have _ : Module.IsTorsionFree A SA := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a s has => ?_
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr (Subtype.ext (funext fun p => ?_))
      have hp : algebraMap A B a * s.1 p = 0 := by
        simpa [Algebra.smul_def] using congrFun (congrArg Subtype.val has) p
      have haB : algebraMap A B a ≠ 0 := by
        intro h0; exact ha (hinjAB (h0.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hp).resolve_left haB
  have _ : Module.Free A SA := Module.free_of_finite_type_torsion_free'
  let rA : ℕ := Module.finrank A SA
  let bSA : Module.Basis (Fin rA) A SA := Module.finBasis A SA
  -- Step 2: Every element of `SA` is `Gal(E/K)`-equivariant in `P → E`, hence `rA ≤ |P|`
  have hSA_gal : ∀ (g : E ≃ₐ[K] E) (s : SA) (p : P),
      g (algebraMap B E (s.1 p)) = algebraMap B E (s.1 (act g p)) := by
    intro g s p
    obtain ⟨f, hf⟩ := s.2
    obtain ⟨gB, hgB_eq, hgB_cont⟩ := galois_restrict_dvr (A := A) (K := K) b hadic g
    have hx_gB : ∀ (p' : P) (i : σ), gB (x p' i) = x (act g p') i := fun p' i =>
      hinjBE ((hgB_eq (x p' i)).symm.trans (hgal g p' i))
    have h1 : gB (evalA (A := A) J x hx f p) = evalA (A := A) J x hx f (act g p) := by
      change gB (aeval (IntFGL.hasEval_pt J (hx p)) (MvPowerSeries.map (algebraMap A B) f)) =
        aeval (IntFGL.hasEval_pt J (hx (act g p))) (MvPowerSeries.map (algebraMap A B) f)
      have hsum1 := (hasSum_aeval (IntFGL.hasEval_pt J (hx p))
        (MvPowerSeries.map (algebraMap A B) f)).map gB.toAddMonoidHom hgB_cont
      have hsum2 := hasSum_aeval (IntFGL.hasEval_pt J (hx (act g p)))
        (MvPowerSeries.map (algebraMap A B) f)
      have hterm : ∀ d : σ →₀ ℕ,
          gB (coeff d (MvPowerSeries.map (algebraMap A B) f) •
            (d.prod fun i n => (x p i) ^ n)) =
          coeff d (MvPowerSeries.map (algebraMap A B) f) •
            (d.prod fun i n => (x (act g p) i) ^ n) := fun d => by
        rw [smul_eq_mul, smul_eq_mul, map_mul, coeff_map, gB.commutes, map_finsuppProd]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only
        rw [map_pow, hx_gB p i]
      exact (hsum1.congr_fun fun d => (hterm d).symm).unique hsum2
    have hsp : s.1 p = evalA (A := A) J x hx f p := (congrFun hf p).symm
    have hsgp : s.1 (act g p) = evalA (A := A) J x hx f (act g p) := (congrFun hf (act g p)).symm
    rw [hsp, hsgp, hgB_eq, h1]
  have hrA_le : rA ≤ Fintype.card P := by
    let v : Fin rA → P → E := fun j p => algebraMap B E ((bSA j).1 p)
    have hK : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hden : ∀ j : Fin rA, ∃ a : A, ∃ s : nonZeroDivisors A,
          c j = IsLocalization.mk' K a s := fun j => by
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (c j)
        exact ⟨a, s, hs.symm⟩
      choose a s hs using hden
      let S_prod : nonZeroDivisors A := ∏ j : Fin rA, s j
      have hmul : ∀ j : Fin rA, ∃ a' : A, algebraMap A K a' = (algebraMap A K S_prod) * c j := by
        intro j
        have hdvd : s j ∣ S_prod := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q.1 * a j, ?_⟩
        rw [hs j, map_mul, hq, Submonoid.coe_mul, map_mul, mul_comm (algebraMap A K (s j).1),
          mul_assoc, IsLocalization.mk'_spec' K (a j) (s j)]
      choose a' ha' using hmul
      have ha'_sum : ∑ j, a' j • bSA j = 0 := by
        apply Subtype.ext
        funext p
        apply hinjBE
        change algebraMap B E ((∑ j, a' j • bSA j).1 p) = algebraMap B E 0
        rw [map_zero]
        have h1 : algebraMap B E ((∑ j, a' j • bSA j).1 p) =
            (algebraMap K E (algebraMap A K S_prod)) * (∑ j, c j • v j) p := by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum, Finset.sum_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply A B E,
            IsScalarTower.algebraMap_apply A K E, ha' j, map_mul, mul_assoc,
            Pi.smul_apply, Algebra.smul_def]
        rw [h1, hc, Pi.zero_apply, mul_zero]
      have ha'_zero : ∀ j, a' j = 0 :=
        Fintype.linearIndependent_iff.mp bSA.linearIndependent a' ha'_sum
      intro j
      have hS0 : algebraMap A K S_prod.1 ≠ 0 := by
        simp [nonZeroDivisors.ne_zero S_prod.2]
      have hmul0 : algebraMap A K S_prod.1 * c j = 0 := by
        rw [← ha' j, ha'_zero j, map_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hS0
    have hE : LinearIndependent E v :=
      galois_linearIndependent_equivariant act v (fun g j p => hSA_gal g (bSA j) p) hK
    have hcard := hE.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hcard
  -- Step 3: Build the canonical `B`-algebra map `μ : TensorProduct A B SA →ₐ[B] SB`
  have hSA_le_SB : ∀ s : SA, s.1 ∈ SB := by
    rintro ⟨g, f, rfl⟩
    exact ⟨MvPowerSeries.map (algebraMap A B) f, rfl⟩
  let inclA : SA →ₐ[A] SB :=
    { toFun := fun s => ⟨s.1, hSA_le_SB s⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      commutes' := fun a => Subtype.ext (funext fun p => rfl) }
  let μ : TensorProduct A B SA →ₐ[B] SB :=
    { toRingHom := (Algebra.TensorProduct.lift ((Algebra.ofId B SB).restrictScalars A) inclA
        fun _ _ => Commute.all _ _).toRingHom
      commutes' := fun y => by
        change Algebra.TensorProduct.lift ((Algebra.ofId B SB).restrictScalars A) inclA
          (fun _ _ => Commute.all _ _) (y ⊗ₜ[A] 1) = algebraMap B SB y
        simp }
  have hμ_tmul : ∀ (y : B) (s : SA), (μ (y ⊗ₜ[A] s)).1 = y • s.1 := fun y s => by
    change (Algebra.TensorProduct.lift ((Algebra.ofId B SB).restrictScalars A) inclA
      (fun _ _ => Commute.all _ _) (y ⊗ₜ[A] s)).1 = y • s.1
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.coe_restrictScalars', Algebra.ofId_apply]
    rfl
  -- Step 4: `μ` is surjective by closedness of `B`-submodules of `P → B`
  have hμ_surj : Function.Surjective μ := by
    let N : Submodule B (P → B) :=
      Submodule.map SB.val.toLinearMap (LinearMap.range μ.toLinearMap)
    have hN_closed : IsClosed (N : Set (P → B)) := dvr_pi_submodule_isClosed hadic N
    rintro ⟨g, f, rfl⟩
    have hg_mem : evalBAlg J x hx f ∈ N := by
      have hsum : HasSum (fun d : σ →₀ ℕ => coeff d f •
          evalA (A := A) J x hx (monomial d (1 : A))) (evalBAlg J x hx f) := by
        rw [Pi.hasSum]
        intro p
        have hp := hasSum_aeval (IntFGL.hasEval_pt J (hx p)) f
        refine hp.congr_fun fun d => ?_
        change coeff d f * aeval (IntFGL.hasEval_pt J (hx p))
            (MvPowerSeries.map (algebraMap A B) (monomial d 1)) =
          coeff d f * (d.prod fun i n => (x p i) ^ n)
        congr 1
        rw [map_monomial, map_one]
        have hmon : monomial d (1 : B) = d.prod fun i n => (X i : MvPowerSeries σ B) ^ n := by
          rw [MvPowerSeries.monomial_one_eq]
        rw [hmon, map_finsuppProd]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only
        rw [map_pow, aeval_X']
      have hfin : ∀ s : Finset (σ →₀ ℕ),
          ∑ d ∈ s, coeff d f • evalA (A := A) J x hx (monomial d (1 : A)) ∈ N := fun s => by
        refine N.sum_mem fun d _ => ?_
        let t_d : TensorProduct A B SA :=
          coeff d f ⊗ₜ[A] ⟨evalA (A := A) J x hx (monomial d 1), ⟨monomial d 1, rfl⟩⟩
        exact ⟨μ t_d, ⟨t_d, rfl⟩, hμ_tmul _ _⟩
      exact hN_closed.mem_of_tendsto hsum (Filter.Eventually.of_forall hfin)
    obtain ⟨y, ⟨t, rfl⟩, hy⟩ := hg_mem
    exact ⟨t, Subtype.ext hy⟩
  -- Step 5: `μ` is bijective by rank equality (`rA ≤ |P|` + split surjection onto free rank `|P|`)
  obtain ⟨bSB⟩ := hfreeB
  let bTB : Module.Basis (Fin rA) B (TensorProduct A B SA) := bSA.baseChange B
  choose pre hpre using fun p : P => hμ_surj (bSB p)
  let sec : SB →ₗ[B] TensorProduct A B SA := bSB.constr B pre
  have hμ_sec : μ.toLinearMap.comp sec = LinearMap.id := by
    apply bSB.ext; intro p
    change μ (bSB.constr B pre (bSB p)) = bSB p
    rw [Module.Basis.constr_basis, hpre]
  have hsec_inj : Function.Injective sec := Function.HasLeftInverse.injective ⟨μ, fun y =>
    LinearMap.congr_fun hμ_sec y⟩
  have hcard_le : Fintype.card P ≤ rA := by
    have hli : LinearIndependent B (fun p : P => sec (bSB p)) :=
      bSB.linearIndependent.map' sec (LinearMap.ker_eq_bot.mpr hsec_inj)
    have hfin := hli.fintype_card_le_finrank
    have hfr : Module.finrank B (TensorProduct A B SA) = rA := by
      rw [Module.finrank_eq_card_basis bTB, Fintype.card_fin]
    omega
  have hrA_eq : rA = Fintype.card P := le_antisymm hrA_le hcard_le
  let e : SB ≃ₗ[B] TensorProduct A B SA :=
    bSB.equiv bTB ((Fintype.equivFin P).trans (finCongr hrA_eq.symm))
  have hsurj_endo : Function.Surjective (e.toLinearMap.comp μ.toLinearMap) :=
    e.surjective.comp hμ_surj
  -- Over the domain `B` with fraction field `E`, a surjective endomorphism of `B^{rA}` is injective
  have hinj_endo : Function.Injective (e.toLinearMap.comp μ.toLinearMap) := by
    let φ := e.toLinearMap.comp μ.toLinearMap
    let M : Matrix (Fin rA) (Fin rA) B := LinearMap.toMatrix bTB bTB φ
    have hME_surj : Function.Surjective (Matrix.mulVecLin (M.map (algebraMap B E))) := by
      -- Since `φ` is surjective on `bTB`, every standard basis vector of `E^{rA}` is in the range
      intro w
      have hbasis_hit : ∀ j : Fin rA, ∃ u : Fin rA → B, M *ᵥ u = Pi.single j 1 := by
        intro j
        obtain ⟨t, ht⟩ := hsurj_endo (bTB j)
        refine ⟨bTB.repr t, ?_⟩
        have h1 := LinearMap.toMatrix_mulVec_repr bTB bTB φ t
        rw [ht, bTB.repr_self] at h1
        exact h1.trans (funext fun k => by by_cases hk : k = j <;> simp [hk])
      choose u hu using hbasis_hit
      refine ⟨fun i => ∑ j, w j * algebraMap B E (u j i), ?_⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc ∑ i, algebraMap B E (M k i) * ∑ j, w j * algebraMap B E (u j i)
          = ∑ j, w j * algebraMap B E (∑ i, M k i * u j i) := by
              simp_rw [Finset.mul_sum, map_sum, map_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = ∑ j, w j * algebraMap B E ((Pi.single j (1 : B) : Fin rA → B) k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 2
              exact congrFun (hu j) k
        _ = w k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk
                rw [Pi.single_eq_of_ne (Ne.symm hjk), map_zero, mul_zero]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hME_inj : Function.Injective (Matrix.mulVecLin (M.map (algebraMap B E))) :=
      LinearMap.injective_iff_surjective.mpr hME_surj
    intro t₁ t₂ h
    apply bTB.repr.injective
    ext i
    apply hinjBE
    have hdiff : Matrix.mulVecLin (M.map (algebraMap B E))
        (fun j => algebraMap B E (bTB.repr t₁ j)) =
      Matrix.mulVecLin (M.map (algebraMap B E))
        (fun j => algebraMap B E (bTB.repr t₂ j)) := by
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        ← map_mul, ← map_sum]
      congr 1
      have h1 := congrFun (LinearMap.toMatrix_mulVec_repr bTB bTB φ t₁) k
      have h2 := congrFun (LinearMap.toMatrix_mulVec_repr bTB bTB φ t₂) k
      change (M *ᵥ ⇑(bTB.repr t₁)) k = (bTB.repr (φ t₁)) k at h1
      change (M *ᵥ ⇑(bTB.repr t₂)) k = (bTB.repr (φ t₂)) k at h2
      change (M *ᵥ ⇑(bTB.repr t₁)) k = (M *ᵥ ⇑(bTB.repr t₂)) k
      rw [h1, h2, h]
    exact congrFun (hME_inj hdiff) i
  have hμ_inj : Function.Injective μ := fun t₁ t₂ h =>
    hinj_endo (by simp [h])
  let eqv : TensorProduct A B SA ≃ₐ[B] SB := AlgEquiv.ofBijective μ ⟨hμ_inj, hμ_surj⟩
  refine ⟨hinjAB, eqv, fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y s =>
    change (μ (y ⊗ₜ[A] s)).1 p₀ = y * algebraMap A B (evalAAugMap J x hx p₀ hp₀ hinjAB s)
    rw [hμ_tmul, Pi.smul_apply, smul_eq_mul, evalAAugMap_spec]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- **Galois descent of the step Jacobian cardinality (Piece 2, Sub-part 2.1)**:
For a `Gal(E/K)`-invariant finite `p`-subgroup `x : P → σ → B` over an `𝔪_B`-adic complete DVR `B`
finite free of rank `d = |ι|` over a PID `A`, the step Jacobian cokernel cardinality over `B` is the
`d`-th power of the descended `A`-augmentation cotangent cardinality `#(algAugCot S_A)`! -/
theorem galois_descent_jacMap_card
    (b : Module.Basis ι A B) (hadic : IsAdic (IsLocalRing.maximalIdeal B))
    {σ P : Type*} [Fintype σ] [DecidableEq σ] [Fintype P]
    (J : TopNilIdeal B) {Γ ψ : σ → MvPowerSeries σ B}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (hjac : Function.Injective (jacMap Γ))
    (x : P → σ → B) (hx : ∀ p i, x p i ∈ J.I)
    (hvan : ∀ p i, aeval (IntFGL.hasEval_pt J (hx p)) (ψ i) = 0)
    (p₀ : P) (hp₀ : x p₀ = 0)
    (hevinj : Function.Injective (IntFGL.evalB J x hx hvan))
    (act : (E ≃ₐ[K] E) → P ≃ P)
    (hgal : ∀ (g : E ≃ₐ[K] E) (p : P) (i : σ),
      g (algebraMap B E (x p i)) = algebraMap B E (x (act g p) i))
    (hfreeB : Nonempty (Module.Basis P B (evalBAlg J x hx).range)) :
    ∃ (hinjAB : Function.Injective (algebraMap A B)),
      Nat.card (LinearMap.range (jacMap Γ) ⧸
          Submodule.comap (LinearMap.range (jacMap Γ)).subtype
            (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i)))) =
        (Nat.card (algAugCot (evalAAugMap (A := A) J x hx p₀ hp₀ hinjAB))) ^ Fintype.card ι := by
  obtain ⟨hinjAB, eqv1, hε1⟩ :=
    exists_evalA_baseChange_equiv_evalB (A := A) (K := K) b hadic J x hx p₀ hp₀ act hgal hfreeB
  have hrange_eq : (evalBAlg J x hx).range = (IntFGL.evalB J x hx hvan).range := by
    ext g
    simp only [AlgHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Ideal.Quotient.mk _ f, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨f, rfl⟩
  let eqv2 : (evalBAlg J x hx).range ≃ₐ[B] (IntFGL.evalB J x hx hvan).range :=
    Subalgebra.equivOfEq _ _ hrange_eq
  let eqv := eqv1.trans eqv2
  refine ⟨hinjAB, jacMap_quot_card_of_descended_evalRing b J hΓ0 hψ0 hjac x hx hvan p₀ hp₀ hevinj
    (evalAAugMap (A := A) J x hx p₀ hp₀ hinjAB) eqv fun t => ?_⟩
  exact hε1 t

end EvalAlgebraDescent

end GaloisDescentEvalRing

section VaryingFieldStabilization

/-- The dual exponent descended from a splitting field of degree `degree`. -/
def descendedDualStepExp (degree dualExponent : ℕ) : ℕ :=
  dualExponent / degree

/-- **Level-by-level splitting-field tower stabilization (Piece 2, Sub-part 2.1)**:
Suppose at a place `v ∣ p` with local degree `d_v_base = [F_v : ℚ_p]` and ambient dimension `g`,
the `n`-th step of the formal tower splits over a finite extension `E_n / F_v` of degree `d_n > 0`
with step Jacobian exponent `E_step n` and dual step exponent `E_dual n` satisfying:
1. Local dual-step balance over `E_n`: `E_step n + E_dual n = g * d_v_base * d_n`;
2. Galois descent at each level `n`: `d_n ∣ E_step n` (`E_step n = d_n * e_v n`, guaranteed by
   `galois_descent_jacMap_card`);
3. Normalized step monotonicity after comparing level `n` and `n + 1` in `E_{n+1}` (via
   `normJacExp_baseChange_eq` + `formal_step_dual_card_mul`):
   `d_{n+1} * E_step n ≤ d_n * E_step (n + 1)` for `n ≥ M`.
Then the descended local step exponents `e_v n ∈ ℕ` and dual exponents `eDual_v n ∈ ℕ` satisfy
`e_v n + eDual_v n = g * d_v_base` for all `n`, are eventually monotone/antitone, and **stabilize**
to constants `d_v, dDual_v` with `d_v + dDual_v = g * d_v_base`. -/
theorem varying_field_formal_tower_stabilizes {g d_v_base M : ℕ}
    (d_ext E_step E_dual e_v : ℕ → ℕ)
    (hd_pos : ∀ n, 0 < d_ext n)
    (hbal : ∀ n, E_step n + E_dual n = g * d_v_base * d_ext n)
    (hdesc : ∀ n, E_step n = d_ext n * e_v n)
    (hmono : ∀ n ≥ M, d_ext (n + 1) * E_step n ≤ d_ext n * E_step (n + 1)) :
    let eDual_v := fun n => descendedDualStepExp (d_ext n) (E_dual n)
    ∃ n₀ : ℕ,
      (∀ n, E_dual n = d_ext n * eDual_v n) ∧
      (∀ n, e_v n + eDual_v n = g * d_v_base) ∧
      (∀ n ≥ M, e_v n ≤ e_v (n + 1) ∧ eDual_v (n + 1) ≤ eDual_v n) ∧
      (∀ n ≥ n₀, e_v n = e_v n₀ ∧ eDual_v n = eDual_v n₀) ∧
      e_v n₀ + eDual_v n₀ = g * d_v_base := by
  have he_le : ∀ n, e_v n ≤ g * d_v_base := fun n => by
    have h1 : d_ext n * e_v n ≤ d_ext n * (g * d_v_base) := by
      rw [← hdesc n, mul_comm (d_ext n)]
      exact (hbal n) ▸ Nat.le_add_right (E_step n) (E_dual n)
    exact Nat.le_of_mul_le_mul_left h1 (hd_pos n)
  let eDual_v : ℕ → ℕ := fun n => g * d_v_base - e_v n
  have hsum : ∀ n, e_v n + eDual_v n = g * d_v_base := fun n =>
    Nat.add_sub_of_le (he_le n)
  have hdual_desc : ∀ n, E_dual n = d_ext n * eDual_v n := fun n => by
    have h1 := hbal n
    have h2 := hdesc n
    have h3 := hsum n
    nlinarith
  have hstep_mono : ∀ n ≥ M, e_v n ≤ e_v (n + 1) := fun n hn => by
    have h1 := hmono n hn
    rw [hdesc n, hdesc (n + 1)] at h1
    have h2 : (d_ext n * d_ext (n + 1)) * e_v n ≤ (d_ext n * d_ext (n + 1)) * e_v (n + 1) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (hd_pos n) (hd_pos (n + 1)))
  have hdual_anti : ∀ n ≥ M, eDual_v (n + 1) ≤ eDual_v n := fun n hn => by
    have := hstep_mono n hn
    have h1 := hsum n
    have h2 := hsum (n + 1)
    omega
  obtain ⟨k₀, hk₀⟩ := antitone_nat_stabilizes (f := fun k => eDual_v (M + k)) fun k => by
    simpa [Nat.add_assoc] using hdual_anti (M + k) (Nat.le_add_right M k)
  have hread (n : ℕ) : descendedDualStepExp (d_ext n) (E_dual n) = eDual_v n := by
    rw [descendedDualStepExp, hdual_desc n, Nat.mul_comm, Nat.mul_div_cancel _ (hd_pos n)]
  change ∃ n₀ : ℕ, _
  simp only [hread]
  refine ⟨M + k₀, hdual_desc, hsum,
    fun n hn => ⟨hstep_mono n hn, hdual_anti n hn⟩, fun n hn => ?_, hsum (M + k₀)⟩
  have hdn : eDual_v n = eDual_v (M + k₀) := by
    have h1 := hk₀ (n - M) (by omega)
    have h2 : M + (n - M) = n := by omega
    rwa [h2] at h1
  have hsn : e_v n = e_v (M + k₀) := by
    have h1 := hsum n
    have h2 := hsum (M + k₀)
    omega
  exact ⟨hsn, hdn⟩

end VaryingFieldStabilization

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

import Mathlib
import Foundations.Substitutions.Dynamics.SymmetricPerronInvariance

/-! # The rational Perron projection is the trace of the Perron eigenprojection (model step 15)

`M` is an `n × n` rational matrix, `f` the (irreducible) minimal polynomial of the Perron root, `K = ℚ[X]/f`,
`β = root f`. `u, r : Fin n → K` are left and right `β`-eigenvectors with `Σ u_i r_i = 1`.

* `φ x = (Tr_{K/ℚ}(x r_i))_i` and `ψ v = Σ u_i v_i` intertwine `β` with `M` (`φ_aeval`, `ψ_aeval`).
* `L_one`: `ψ (φ 1) = Σ u_i Tr(r_i) = 1` (sum over the complex embeddings; conjugate eigenvectors are orthogonal to
  `u` because the roots of `f` are distinct).
* `φψ_of_mem`: on `ker f(M)` the map `φ ∘ ψ` is the identity (`dim ker f(M) = deg f`, invariant subspaces are
  trivial). So `φ ∘ ψ = Tr(r uᵀ)` is the rational Perron projection.
* `gp_integral`: if `G • v = p + q` with `f(M) p = 0`, `ψ q = 0` for every integer `v` (the gluing index `G`,
  `card_smul_mem_glue`), then `G · φ(ψ v)` is integral.
* `trace_integral`: if `Σ a_i u_i r_i = q ∈ ℚ` for integer weights `a`, then `G · q · Tr(h(β)) ∈ ℤ` for every `h`
  with `h(M)` integral. With `q = N/d` this is `d ∣ G·N·Tr(h(β))` — the denominator argument of Update 69.
-/

namespace Foundations.FiniteAdelicCarrier.TracePerron

open Polynomial Matrix Foundations.Substitutions.Dynamics.SymmetricPerron

variable {n : ℕ} {f : ℚ[X]} [hf : Fact (Irreducible f)]

/-- `φ x = (Tr(x r_i))_i`. -/
noncomputable def φ (r : Fin n → AdjoinRoot f) (x : AdjoinRoot f) : Fin n → ℚ :=
  fun i => Algebra.trace ℚ (AdjoinRoot f) (x * r i)

/-- `ψ v = Σ u_i v_i`. -/
noncomputable def ψ (u : Fin n → AdjoinRoot f) (v : Fin n → ℚ) : AdjoinRoot f :=
  ∑ i, u i * algebraMap ℚ (AdjoinRoot f) (v i)

theorem φ_add (r : Fin n → AdjoinRoot f) (x y : AdjoinRoot f) : φ r (x + y) = φ r x + φ r y := by
  ext i; simp [φ, add_mul, map_add]

theorem φ_smul (r : Fin n → AdjoinRoot f) (c : ℚ) (x : AdjoinRoot f) :
    φ r (algebraMap ℚ _ c * x) = c • φ r x := by
  ext i
  simp only [φ, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem φ_zero (r : Fin n → AdjoinRoot f) : φ r 0 = 0 := by ext i; simp [φ]

theorem ψ_add (u : Fin n → AdjoinRoot f) (v w : Fin n → ℚ) : ψ u (v + w) = ψ u v + ψ u w := by
  simp [ψ, mul_add, Finset.sum_add_distrib]

theorem ψ_smul (u : Fin n → AdjoinRoot f) (c : ℚ) (v : Fin n → ℚ) :
    ψ u (c • v) = algebraMap ℚ _ c * ψ u v := by
  simp only [ψ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ψ_zero (u : Fin n → AdjoinRoot f) : ψ u 0 = 0 := by simp [ψ]

variable (M : Matrix (Fin n) (Fin n) ℚ) (u r : Fin n → AdjoinRoot f)

/-- Left eigenvector: `uᵀ M = β uᵀ`. -/
def IsLeft : Prop := ∀ j, ∑ i, u i * algebraMap ℚ _ (M i j) = AdjoinRoot.root f * u j

/-- Right eigenvector: `M r = β r`. -/
def IsRight : Prop := ∀ i, ∑ j, algebraMap ℚ _ (M i j) * r j = AdjoinRoot.root f * r i

theorem ψ_mulVec (hu : IsLeft M u) (v : Fin n → ℚ) :
    ψ u (M *ᵥ v) = AdjoinRoot.root f * ψ u v := by
  simp only [ψ, mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ∑ i, u i * (algebraMap ℚ (AdjoinRoot f) (M i j) * algebraMap ℚ (AdjoinRoot f) (v j)) =
      (∑ i, u i * algebraMap ℚ (AdjoinRoot f) (M i j)) * algebraMap ℚ (AdjoinRoot f) (v j) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, hu j]
  ring

theorem φ_root (hr : IsRight M r) (x : AdjoinRoot f) :
    φ r (AdjoinRoot.root f * x) = M *ᵥ φ r x := by
  ext i
  simp only [φ, mulVec, dotProduct]
  have : AdjoinRoot.root f * x * r i = ∑ j, algebraMap ℚ _ (M i j) * (x * r j) := by
    rw [mul_comm (AdjoinRoot.root f) x, mul_assoc, ← hr i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem φ_aeval (hr : IsRight M r) (h : ℚ[X]) (x : AdjoinRoot f) :
    φ r (aeval (AdjoinRoot.root f) h * x) = aeval M h *ᵥ φ r x := by
  induction h using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, φ_smul]
    ext i; simp [Matrix.algebraMap_eq_diagonal, mulVec_diagonal]
  | add p q hp hq =>
    rw [map_add, add_mul, φ_add, hp, hq, map_add, add_mulVec]
  | monomial k a ih =>
    have e1 : aeval (AdjoinRoot.root f) (C a * X ^ (k + 1)) * x =
        AdjoinRoot.root f * (aeval (AdjoinRoot.root f) (C a * X ^ k) * x) := by
      simp only [map_mul, aeval_C, aeval_X_pow]; rw [pow_succ]; ring
    have e2 : aeval M (C a * X ^ (k + 1)) = M * aeval M (C a * X ^ k) := by
      rw [map_mul, map_mul, aeval_C, aeval_X_pow, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, pow_succ, pow_mul_comm']
    rw [e1, φ_root M r hr, ih, e2, ← mulVec_mulVec]

theorem ψ_aeval (hu : IsLeft M u) (h : ℚ[X]) (v : Fin n → ℚ) :
    ψ u (aeval M h *ᵥ v) = aeval (AdjoinRoot.root f) h * ψ u v := by
  induction h using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Matrix.algebraMap_eq_diagonal]
    have : diagonal (algebraMap ℚ (Fin n → ℚ) a) *ᵥ v = a • v := by ext i; simp [mulVec_diagonal]
    rw [this, ψ_smul]
  | add p q hp hq =>
    rw [map_add, add_mulVec, ψ_add, hp, hq, map_add, add_mul]
  | monomial k a ih =>
    have e2 : aeval M (C a * X ^ (k + 1)) = M * aeval M (C a * X ^ k) := by
      rw [map_mul, map_mul, aeval_C, aeval_X_pow, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, pow_succ, pow_mul_comm']
    rw [e2, ← mulVec_mulVec, ψ_mulVec M u hu, ih]
    simp only [map_mul, aeval_C, aeval_X_pow]; rw [pow_succ]; ring

/-- `L x = ψ (φ x)` is multiplication by `L 1`. -/
theorem L_eq (hu : IsLeft M u) (hr : IsRight M r) (x : AdjoinRoot f) :
    ψ u (φ r x) = x * ψ u (φ r 1) := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    have h1 : AdjoinRoot.mk f p = aeval (AdjoinRoot.root f) p * 1 := by
      rw [mul_one]; exact (AdjoinRoot.aeval_eq p).symm
    rw [h1, φ_aeval M r hr, ψ_aeval M u hu, mul_one]

theorem exists_embedding : Nonempty (AdjoinRoot f →ₐ[ℚ] ℂ) := by
  have hdeg : f.degree ≠ 0 := by
    intro h
    exact hf.out.not_isUnit (isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f hdeg
  exact ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℂ) z (by rw [aeval_def] at hz; exact hz)⟩

/-- **`Σ u_i Tr(r_i) = 1`.** -/
theorem L_one (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1) :
    ψ u (φ r 1) = 1 := by
  classical
  obtain ⟨σ0⟩ := exists_embedding (f := f)
  apply (σ0 : AdjoinRoot f →+* ℂ).injective
  rw [map_one]
  have hσ : ∀ τ : AdjoinRoot f →ₐ[ℚ] ℂ, τ ≠ σ0 → ∑ i, σ0 (u i) * τ (r i) = 0 := by
    intro τ hne
    set S := ∑ i, σ0 (u i) * τ (r i) with hS
    have hneq : σ0 (AdjoinRoot.root f) ≠ τ (AdjoinRoot.root f) := fun h =>
      hne (AdjoinRoot.algHom_ext h.symm)
    have hcomm : σ0 (AdjoinRoot.root f) * S = τ (AdjoinRoot.root f) * S := by
      calc σ0 (AdjoinRoot.root f) * S
          = ∑ j, σ0 (AdjoinRoot.root f * u j) * τ (r j) := by
            rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = ∑ j, ∑ i, σ0 (u i) * (algebraMap ℚ ℂ (M i j)) * τ (r j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hu j, map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [map_mul, AlgHom.commutes]
        _ = ∑ i, σ0 (u i) * τ (∑ j, algebraMap ℚ _ (M i j) * r j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_mul, AlgHom.commutes]; ring
        _ = τ (AdjoinRoot.root f) * S := by
            rw [hS, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [hr i, map_mul]; ring
    have := sub_eq_zero.2 hcomm
    rw [← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hneq)
  calc σ0 (ψ u (φ r 1))
      = ∑ i, σ0 (u i) * algebraMap ℚ ℂ (Algebra.trace ℚ (AdjoinRoot f) (r i)) := by
        simp only [ψ, φ, one_mul, map_sum, map_mul, AlgHom.commutes]
    _ = ∑ i, σ0 (u i) * ∑ τ : AdjoinRoot f →ₐ[ℚ] ℂ, τ (r i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [trace_eq_sum_embeddings]
    _ = ∑ τ : AdjoinRoot f →ₐ[ℚ] ℂ, ∑ i, σ0 (u i) * τ (r i) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i, σ0 (u i) * σ0 (r i) := by
        rw [Finset.sum_eq_single σ0 (fun τ _ hne => hσ τ hne) (by simp)]
    _ = 1 := by
        simp only [← map_mul, ← map_sum, hnorm, map_one]

/-- **On `ker f(M)` the map `φ ∘ ψ` is the identity.** -/
theorem φψ_of_mem (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1)
    (hdim : Module.finrank ℚ (V M f) = f.natDegree) (p : Fin n → ℚ) (hp : aeval M f *ᵥ p = 0) :
    φ r (ψ u p) = p := by
  set w := φ r (ψ u p) - p with hw
  have hL1 := L_one M u r hu hr hnorm
  have hψw : ψ u w = 0 := by
    have e : ψ u w = ψ u (φ r (ψ u p)) - ψ u p := by
      rw [hw, sub_eq_add_neg, ψ_add, ← neg_one_smul ℚ p, ψ_smul]; simp; ring
    rw [e, L_eq M u r hu hr, hL1, mul_one, sub_self]
  have hfroot : aeval (AdjoinRoot.root f) f = 0 := AdjoinRoot.aeval_eq f ▸ AdjoinRoot.mk_self
  have hφV : ∀ x, aeval M f *ᵥ φ r x = 0 := by
    intro x
    rw [← φ_aeval M r hr, hfroot, zero_mul, φ_zero]
  have hwV : aeval M f *ᵥ w = 0 := by
    rw [hw, mulVec_sub, hφV, hp, sub_self]
  -- the M-invariant subspace `V ∩ ker ψ`
  let ψL : (Fin n → ℚ) →ₗ[ℚ] AdjoinRoot f :=
    { toFun := ψ u
      map_add' := ψ_add u
      map_smul' := fun c v => by rw [ψ_smul]; exact (Algebra.smul_def c (ψ u v)).symm }
  let W : Submodule ℚ (Fin n → ℚ) := V M f ⊓ LinearMap.ker ψL
  have hWV : W ≤ V M f := inf_le_left
  have hWM : ∀ x ∈ W, M *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨hxV, hxK⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have hx' : pact M f x = 0 := mem_V.1 hxV
      rw [mem_V]
      simp only [pact, mulVec_mulVec] at hx' ⊢
      have hc : aeval M f * M = M * aeval M f := by
        rw [aeval_eq_sum_range]
        exact (Commute.sum_left _ _ _ fun k _ => ((Commute.refl M).pow_left k).smul_left _).eq
      rw [hc, ← mulVec_mulVec, hx', mulVec_zero]
    · have hxK' : ψ u x = 0 := LinearMap.mem_ker.1 hxK
      refine LinearMap.mem_ker.2 ?_
      show ψ u (M *ᵥ x) = 0
      rw [ψ_mulVec M u hu, hxK', mul_zero]
  rcases invariant_subspace_trivial M hf.out hdim W hWV hWM with hbot | htop
  · have : w ∈ W := Submodule.mem_inf.2 ⟨mem_V.2 hwV, LinearMap.mem_ker.2 hψw⟩
    rw [hbot, Submodule.mem_bot] at this
    rw [hw] at this
    exact sub_eq_zero.1 this
  · exfalso
    have h1 : φ r 1 ∈ V M f := mem_V.2 (hφV 1)
    rw [← htop] at h1
    have : ψ u (φ r 1) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 h1).2
    rw [hL1] at this
    exact one_ne_zero this

/-- **Integrality of `G · φψ`.** -/
theorem gp_integral (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1)
    (hdim : Module.finrank ℚ (V M f) = f.natDegree) (G : ℕ)
    (hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, (G : ℤ) • v = p + q ∧
      aeval M f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0)
    (v : Fin n → ℤ) : ∃ z : Fin n → ℤ, ∀ i, (G : ℚ) * φ r (ψ u (fun i => (v i : ℚ))) i = z i := by
  obtain ⟨p, q, hpq, hp, hq⟩ := hsplit v
  refine ⟨p, fun i => ?_⟩
  have hv : (G : ℚ) • (fun i => (v i : ℚ)) = (fun i => (p i : ℚ)) + (fun i => (q i : ℚ)) := by
    ext j
    have := congrFun hpq j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
    exact_mod_cast this
  have h1 : (G : ℚ) • φ r (ψ u (fun i => (v i : ℚ))) = φ r (ψ u (fun i => (p i : ℚ))) := by
    rw [← φ_smul, ← ψ_smul, hv, ψ_add, hq, add_zero]
  rw [φψ_of_mem M u r hu hr hnorm hdim _ hp] at h1
  have := congrFun h1 i
  simpa using this

/-- **The denominator argument (Update 69), formal.** -/
theorem trace_integral (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1)
    (hdim : Module.finrank ℚ (V M f) = f.natDegree) (G : ℕ)
    (hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, (G : ℤ) • v = p + q ∧
      aeval M f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0)
    (a : Fin n → ℤ) (q : ℚ) (hq : ∑ i, (a i : AdjoinRoot f) * u i * r i = algebraMap ℚ _ q)
    (h : ℚ[X]) (hint : ∀ i j, ∃ z : ℤ, aeval M h i j = z) :
    ∃ z : ℤ, (G : ℚ) * q * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) = z := by
  classical
  -- column `i` of `h(M)` is integral
  have hcol : ∀ i, ∃ c : Fin n → ℤ, (fun j => (c j : ℚ)) = aeval M h *ᵥ Pi.single i 1 := by
    intro i
    refine ⟨fun j => (hint j i).choose, ?_⟩
    ext j
    rw [mulVec_single_one]
    exact ((hint j i).choose_spec).symm
  have hcoord : ∀ i, ∃ z : ℤ, (G : ℚ) *
      Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * u i * r i) = z := by
    intro i
    obtain ⟨c, hc⟩ := hcol i
    obtain ⟨z, hz⟩ := gp_integral M u r hu hr hnorm hdim G hsplit c
    refine ⟨z i, ?_⟩
    rw [← hz i, hc, ψ_aeval M u hu]
    have hψe : ψ u (Pi.single i 1) = u i := by
      simp [ψ, Pi.single_apply]
    rw [hψe]
    rfl
  choose zs hzs using hcoord
  refine ⟨∑ i, a i * zs i, ?_⟩
  rw [Int.cast_sum]
  simp only [Int.cast_mul, ← hzs]
  have hsum : Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * algebraMap ℚ _ q) =
      ∑ i, (a i : ℚ) * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * u i * r i) := by
    rw [← hq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : aeval (AdjoinRoot.root f) h * ((a i : AdjoinRoot f) * u i * r i) =
        algebraMap ℚ _ (a i : ℚ) * (aeval (AdjoinRoot.root f) h * u i * r i) := by
      rw [map_intCast]; ring
    rw [this, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have htr : Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * algebraMap ℚ _ q) =
      q * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) := by
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  calc (G : ℚ) * q * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h)
      = (G : ℚ) * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * algebraMap ℚ _ q) := by
        rw [htr]; ring
    _ = ∑ i, (a i : ℚ) * ((G : ℚ) *
          Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h * u i * r i)) := by
        rw [hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **From a real multiplicity ratio to divisibility.** `ρ` is a real embedding of `K`; the real images of `u`,
`r` are multiples of real vectors `w`, `rr` satisfying `N · Σ w rr = d · Σ a w rr`. Then `N/d = Σ a u r`, and
`G · (N/d) · Tr(h(β)) ∈ ℤ`. -/
theorem dvd_of_real_ratio (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1)
    (hdim : Module.finrank ℚ (V M f) = f.natDegree) (G : ℕ)
    (hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, (G : ℤ) • v = p + q ∧
      aeval M f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0)
    (ρ : AdjoinRoot f →+* ℝ) (w rr : Fin n → ℝ) (cu cr : ℝ)
    (hρu : ∀ i, ρ (u i) = cu * w i) (hρr : ∀ i, ρ (r i) = cr * rr i)
    (a : Fin n → ℕ) (N d : ℕ) (hd : 0 < d)
    (hratio : (N : ℝ) * ∑ i, w i * rr i = d * ∑ i, (a i : ℝ) * w i * rr i)
    (h : ℚ[X]) (hint : ∀ i j, ∃ z : ℤ, aeval M h i j = z) :
    ∃ z : ℤ, (G : ℚ) * ((N : ℚ) / d) * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) = z := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : cu * cr * ∑ i, w i * rr i = 1 := by
    have := congrArg ρ hnorm
    rw [map_sum, map_one] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hρu, hρr]; ring
  have hq : ∑ i, ((a i : ℤ) : AdjoinRoot f) * u i * r i = algebraMap ℚ _ ((N : ℚ) / d) := by
    apply ρ.injective
    rw [map_sum]
    have hL : ∑ i, ρ (((a i : ℤ) : AdjoinRoot f) * u i * r i) =
        cu * cr * ∑ i, (a i : ℝ) * w i * rr i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, map_mul, map_intCast, hρu, hρr]; push_cast; ring
    rw [hL]
    have hR : ρ (algebraMap ℚ (AdjoinRoot f) ((N : ℚ) / d)) = (N : ℝ) / d := by
      rw [show algebraMap ℚ (AdjoinRoot f) ((N : ℚ) / d) = ((N : ℚ) / d : ℚ) from rfl, map_ratCast]
      push_cast; ring
    rw [hR]
    have hsum : ∑ i, (a i : ℝ) * w i * rr i = (N : ℝ) / d * ∑ i, w i * rr i := by
      field_simp; linarith [hratio]
    rw [hsum, show cu * cr * ((N : ℝ) / d * ∑ i, w i * rr i) = (N : ℝ) / d * (cu * cr * ∑ i, w i * rr i) by ring,
      h1, mul_one]
  exact trace_integral M u r hu hr hnorm hdim G hsplit (fun i => (a i : ℤ)) ((N : ℚ) / d) hq h hint

/-- **A free symmetry divides the gluing index times the trace** (no class condition). `π` permutes the letters
freely with orbits of size `g`, parametrised by `e : O × Fin g ≃ Fin n`, `e (o, j) = π^j o`; the real vectors `w`,
`rr` (images of `u`, `r` up to scale) are `π`-invariant. Then `G · (1/g) · Tr(h(β)) ∈ ℤ`: with `Tr(h(β)) = t_β`,
`g ∣ G · t_β`. Applied to the deck group of the Galois-cover substitution this is the lift-level divisibility. -/
theorem free_symmetry_dvd (hu : IsLeft M u) (hr : IsRight M r) (hnorm : ∑ i, u i * r i = 1)
    (hdim : Module.finrank ℚ (V M f) = f.natDegree) (G : ℕ)
    (hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, (G : ℤ) • v = p + q ∧
      aeval M f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0)
    (ρ : AdjoinRoot f →+* ℝ) (w rr : Fin n → ℝ) (cu cr : ℝ)
    (hρu : ∀ i, ρ (u i) = cu * w i) (hρr : ∀ i, ρ (r i) = cr * rr i)
    (π : Equiv.Perm (Fin n)) (hw : ∀ i, w (π i) = w i) (hrr : ∀ i, rr (π i) = rr i)
    (O : Finset (Fin n)) (g : ℕ) (hg : 0 < g) (e : O × Fin g ≃ Fin n)
    (he : ∀ oj : O × Fin g, e oj = (π ^ (oj.2 : ℕ)) oj.1)
    (h : ℚ[X]) (hint : ∀ i j, ∃ z : ℤ, aeval M h i j = z) :
    ∃ z : ℤ, (G : ℚ) * ((1 : ℚ) / g) * Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) = z := by
  classical
  have hinv : ∀ (k : ℕ) i, w ((π ^ k) i) * rr ((π ^ k) i) = w i * rr i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [pow_succ, Equiv.Perm.mul_apply, ih, hw, hrr]
  have hsum : ∑ i, w i * rr i = g * ∑ o ∈ O, w o * rr o := by
    rw [← e.sum_comp (fun i => w i * rr i), Fintype.sum_prod_type]
    simp only [he, hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_coe_sort O]
  let a : Fin n → ℕ := fun i => if i ∈ O then 1 else 0
  have hratio : ((1 : ℕ) : ℝ) * ∑ i, w i * rr i = (g : ℝ) * ∑ i, (a i : ℝ) * w i * rr i := by
    rw [Nat.cast_one, one_mul, hsum]
    congr 1
    simp only [a]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ O)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ O) (fun i hi => by
      simp [(Finset.mem_filter.1 hi).2]), add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  have := dvd_of_real_ratio M u r hu hr hnorm hdim G hsplit ρ w rr cu cr hρu hρr a 1 g hg hratio h hint
  simpa using this

end Foundations.FiniteAdelicCarrier.TracePerron

import Foundations.Substitutions.Evolution.PisotLorentz

/-! # The natural chart of a Pisot substitution

For an invertible Pisot substitution on `d+1` letters with length vector
`ℓ`, the expanding eigenvector `r` exists. Space is the quotient of the
real address space by the line of `r`, identified with `d`-dimensional
Euclidean space, and time is the length pairing. The resulting chart into
`(d+1)`-dimensional Minkowski space is injective and causal at every
sufficiently deep refinement level.
-/

namespace Foundations.Substitutions.Evolution.PisotLorentz

open PisotSpec PisotSpec.Subst Matrix Filter Topology CausalSectors LorentzChart

variable {d : ℕ} {σ : Subst (d+1)} {β : ℝ} {ℓ : Fin (d+1) → ℝ}

/-- The length vector forces an expanding right eigenvector. -/
theorem exists_expanding (lengths : σ.LengthVec β ℓ) :
    ∃ r : Fin (d+1) → ℝ, r ≠ 0 ∧ realMat σ *ᵥ r = β • r := by
  have hℓ0 : ℓ ≠ 0 := fun h => (lengths.1 0).ne' (congrFun h 0)
  have left : (β • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) - (realMat σ)ᵀ) *ᵥ ℓ = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, length_left lengths, sub_self]
  have detT : (β • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) - (realMat σ)ᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨ℓ, hℓ0, left⟩
  have tr : (β • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) - (realMat σ)ᵀ) =
      (β • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) - realMat σ)ᵀ := by
    rw [transpose_sub, transpose_smul, transpose_one]
  rw [tr, det_transpose] at detT
  obtain ⟨r, hr0, hr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr detT
  refine ⟨r, hr0, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hr
  exact hr.symm

/-- A linear map onto `d`-dimensional Euclidean space whose kernel is the
line of a nonzero vector. -/
theorem exists_quotient {r : Fin (d+1) → ℝ} (hr0 : r ≠ 0) :
    ∃ S : (Fin (d+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      LinearMap.ker S = Submodule.span ℝ {r} := by
  let P := Submodule.span ℝ {r}
  have rank : Module.finrank ℝ ((Fin (d+1) → ℝ) ⧸ P) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h := Submodule.finrank_quotient_add_finrank P
    rw [finrank_span_singleton hr0, Module.finrank_fin_fun] at h
    rw [finrank_euclideanSpace_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ rank
  refine ⟨e.toLinearMap.comp P.mkQ, ?_⟩
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

/-- Assemble a time functional and a spatial map into a chart. -/
noncomputable def assemble (τ : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (S : (Fin (d+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Fin (d+1) → ℝ) →ₗ[ℝ] Event d where
  toFun v := WithLp.toLp 2 (fun j => Fin.lastCases (τ v) (fun i => S v i) j)
  map_add' u v := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [PiLp.add_apply, Fin.lastCases_last, map_add]
    · simp only [PiLp.add_apply, Fin.lastCases_castSucc, map_add]
  map_smul' c v := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [PiLp.smul_apply, Fin.lastCases_last, map_smul, smul_eq_mul,
        RingHom.id_apply]
    · simp only [PiLp.smul_apply, Fin.lastCases_castSucc, map_smul, smul_eq_mul,
        RingHom.id_apply]

theorem assemble_time (τ : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (S : (Fin (d+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (v : Fin (d+1) → ℝ) :
    time (assemble τ S v) = τ v := by
  change (WithLp.toLp 2 (fun j => Fin.lastCases (τ v) (fun i => S v i) j)) (Fin.last d) = τ v
  rw [PiLp.toLp_apply, Fin.lastCases_last]

theorem assemble_spatial (τ : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (S : (Fin (d+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (v : Fin (d+1) → ℝ) :
    spatial (assemble τ S v) = S v := by
  ext i
  change (WithLp.toLp 2 (fun j => Fin.lastCases (τ v) (fun i => S v i) j)) i.castSucc = S v i
  rw [PiLp.toLp_apply, Fin.lastCases_castSucc]

/-- The length pairing as a linear functional. -/
def lengthPairing (ℓ : Fin (d+1) → ℝ) : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ℓ ⬝ᵥ v
  map_add' u v := dotProduct_add ℓ u v
  map_smul' c v := by
    rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]

/-- Every invertible Pisot substitution has an injective natural chart:
time is the length pairing, space forgets exactly the expanding direction,
and the chart is causal at every sufficiently deep level. -/
theorem natural_chart (hP : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) :
    ∃ L : (Fin (d+1) → ℝ) →ₗ[ℝ] Event d, Function.Injective L ∧
      (∀ v, time (L v) = ℓ ⬝ᵥ v) ∧ ∀ᶠ k in atTop, Causal σ k L := by
  obtain ⟨r, hr0, hr⟩ := exists_expanding lengths
  obtain ⟨S, hS⟩ := exists_quotient hr0
  let L := assemble (lengthPairing ℓ) S
  have hTime : ∀ v, time (L v) = ℓ ⬝ᵥ v := fun v => assemble_time _ S v
  have hBlind : spatial (L r) = 0 := by
    rw [assemble_spatial]
    have mem : r ∈ LinearMap.ker S := by
      rw [hS]
      exact Submodule.mem_span_singleton_self r
    exact mem
  refine ⟨L, ?_, hTime, eventually_causal hP det lengths hr hr0 L hTime hBlind⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : L v = 0 := hv
  have sp : S v = 0 := by
    rw [← assemble_spatial (lengthPairing ℓ) S v]
    change spatial (L v) = 0
    rw [hv0]
    rfl
  have tm : ℓ ⬝ᵥ v = 0 := by
    rw [← hTime v, hv0]
    rfl
  have inSpan : v ∈ Submodule.span ℝ {r} := by
    rw [← hS]
    exact sp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp inSpan
  have hℓr : ℓ ⬝ᵥ r ≠ 0 := by
    intro h0
    have hℓ0 : ℓ ≠ 0 := fun h => (lengths.1 0).ne' (congrFun h 0)
    have dr := pisot_transverse_decay σ.mat β hP det ℓ hℓ0 (length_left lengths) r h0
    have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have small : ‖(0 : Fin (d+1) → ℝ)‖ < ‖r‖ := by
      rw [norm_zero]
      exact hpos
    obtain ⟨K, hK⟩ := (dr.norm.eventually (gt_mem_nhds small)).exists
    change ‖(realMat σ ^ K) *ᵥ r‖ < ‖r‖ at hK
    rw [eigen_pow hr K, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hP.2.1.le) K)] at hK
    exact absurd hK (not_lt.mpr (le_mul_of_one_le_left hpos.le (one_le_pow₀ hP.2.1.le)))
  rw [dotProduct_smul, smul_eq_mul] at tm
  rw [(mul_eq_zero.mp tm).resolve_right hℓr, zero_smul]

/-- Local commutation at every sufficiently deep level, in one fixed
injective chart, with arbitrary insertions on both sides. -/
def LocalMoments (σ : Subst (d+1)) (ℓ : Fin (d+1) → ℝ) : Prop :=
  ∃ L : (Fin (d+1) → ℝ) →ₗ[ℝ] Event d, Function.Injective L ∧
    (∀ v, time (L v) = ℓ ⬝ᵥ v) ∧
    ∀ᶠ k in atTop, ∀ (origin : Addr (d+1)) (P Q : Probe (d+1))
      (R S : Finset (Addr (d+1))) (f g : Event d → ℂ),
      (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, minkowskiSquare (x - y) < 0) →
      let place := fun x => L (real (chart σ k origin x))
      ∀ (left right : Module.End ℂ (Amplitude (d+1))) (v : Amplitude (d+1)),
        left (smear P R place f (smear Q S place g (right v))) =
        left (smear Q S place g (smear P R place f (right v)))

theorem local_moments (hP : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) : LocalMoments σ ℓ := by
  obtain ⟨L, inj, tm, causal⟩ := natural_chart hP det lengths
  refine ⟨L, inj, tm, causal.mono ?_⟩
  intro k hk origin P Q R S f g sep place left right v
  exact congrArg left (spacelike_ca hk origin P Q R S f g sep (right v))

/-- The very same mode sum places the observation sites and supplies the
incoming columns for both insertions. The incoming amplitudes may already
contain other insertions. -/
theorem LocalMoments.spectral (loc : LocalMoments σ ℓ)
    (hP : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) :
    ∃ L : (Fin (d+1) → ℝ) →ₗ[ℝ] Event d, Function.Injective L ∧
      (∀ v, time (L v) = ℓ ⬝ᵥ v) ∧
      ∀ᶠ k in atTop, ∀ (origin : Addr (d+1)) (I J : Insertion (d+1))
        (R S : Finset (Addr (d+1))) (f g : Event d → ℂ),
        (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, minkowskiSquare (x - y) < 0) →
        let C := FaceOracle.Cut.modes σ β hP det k
        let place := fun x => L (real (C.place origin x))
        ∀ (left right : Module.End ℂ (Amplitude (d+1))) (v : Amplitude (d+1)),
          left (smear (I.atCut C) R place f (smear (J.atCut C) S place g (right v))) =
          left (smear (J.atCut C) S place g (smear (I.atCut C) R place f (right v))) := by
  obtain ⟨L, inj, tm, commute⟩ := loc
  refine ⟨L, inj, tm, commute.mono ?_⟩
  intro k hk origin I J R S f g sep
  rw [FaceOracle.Cut.modes_eq]
  let C := FaceOracle.Cut.power σ k
  exact hk origin (I.atCut C) (J.atCut C) R S f g sep

end Foundations.Substitutions.Evolution.PisotLorentz

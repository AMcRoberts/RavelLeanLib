import Foundations.Substitutions.WilsonTick.Sphere
import Foundations.Substitutions.WilsonTick.Commutator
import Foundations.Substitutions.WilsonTick.SU2
import YM.Next.FOUNDATIONS.SU2

/-! The measure bridge: the vendor SU(2) Haar measure is the pushed-forward unit-sphere measure.

`Φ x = φ x` sends a unit quaternion to the vendor group `SUtwo` (det-one unitary 2 × 2 matrices).

* `Φ_mul`: `Φ` is multiplicative; `Φ_surj`: every element of `SUtwo` is `Φ x` (from
  `star M = adj M` for a unitary `M` with `det M = 1`).
* `haar_eq`: `map Φ σ = σ(S³) • probHaar`. Proof: `map Φ σ` is left invariant, because left
  multiplication by `g = Φ u` pulls back to left multiplication by the unit quaternion `u`, which
  preserves `σ` (`Sphere.sphere_mul_left`); then Haar uniqueness.
* `haar_integral`: `∫ f dprobHaar = σ(S³)⁻¹ ∫ f ∘ Φ dσ`.
* `price_Φ`: `price (Φ x) = 1 - Re x`; `price_comm`: the vendor price of a commutator of two SU(2)
  links is `2 ‖x × y‖²` (`SU2.deficit_cross`).
-/

namespace Foundations.Substitutions.WilsonTick.Bridge

open MeasureTheory Metric Set Quaternion YM YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.SU2 (φ φ_mul φ_add φ_star φ_trace)
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere mulLeftIso sphere_mul_left)

noncomputable section

set_option autoImplicit false

/-- The unit 3-sphere of quaternions. -/
abbrev S3 := sphere (0 : ℍ[ℝ]) 1

lemma φ_one : φ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [φ] <;> rfl

lemma φ_smul (c : ℝ) (q : ℍ[ℝ]) : φ (c • q) = c • φ q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [φ] <;> apply Complex.ext <;> simp

/-- `φ` as a real-linear map. -/
def φL : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := φ
  map_add' := φ_add
  map_smul' := φ_smul

lemma φ_cont : Continuous φ := (φL).continuous_of_finiteDimensional

lemma normSq_one {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : normSq x = 1 := by
  rw [normSq_eq_norm_mul_self, hx]; norm_num

lemma φ_unit (x : ℍ[ℝ]) (hx : ‖x‖ = 1) : φ x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', ← φ_star, ← φ_mul, star_mul_self, normSq_one hx]
  simpa using φ_one

lemma φ_det (q : ℍ[ℝ]) : (φ q).det = ((normSq q : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, normSq_def']
  simp [φ]; apply Complex.ext <;> simp [sq] <;> ring

/-- A unit quaternion, as an element of the vendor group `SUtwo`. -/
def Φ (x : S3) : SUtwo.El :=
  ⟨⟨φ x, φ_unit x (by simpa using x.2)⟩, by
    change (φ x).det = 1
    rw [φ_det, normSq_one (by simpa using x.2)]; simp⟩

lemma mat_Φ (x : S3) : SUtwo.mat (Φ x) = φ x := rfl

lemma Φ_cont : Continuous Φ := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact φ_cont.comp continuous_subtype_val

lemma Φ_meas : Measurable Φ := Φ_cont.measurable

lemma Φ_ext {g h : SUtwo.El} (e : SUtwo.mat g = SUtwo.mat h) : g = h :=
  Subtype.ext (Subtype.ext e)

/-- Multiplication on the sphere. -/
abbrev smul3 (u x : S3) : S3 := onSphere (mulLeftIso u (by simpa using u.2)) x

lemma Φ_mul (u x : S3) : Φ (smul3 u x) = Φ u * Φ x :=
  Φ_ext (by rw [SUtwo.mat_mul]; exact φ_mul (u : ℍ[ℝ]) x)

/-- **Surjectivity**: every vendor SU(2) element is the image of a unit quaternion. -/
theorem Φ_surj (g : SUtwo.El) : ∃ x : S3, Φ x = g := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := SUtwo.mat g with hM
  have hu : star M * M = 1 := SUtwo.mat_star_mul g
  have hd : M.det = 1 := g.2
  have hadj : star M = Matrix.adjugate M := by
    have h1 : M * Matrix.adjugate M = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
    calc star M = star M * (M * Matrix.adjugate M) := by rw [h1, mul_one]
      _ = Matrix.adjugate M := by rw [← mul_assoc, hu, one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have e00 := congr_fun (congr_fun hadj 0) 0
  have e01 := congr_fun (congr_fun hadj 0) 1
  simp [Matrix.star_apply] at e00 e01
  -- e00 : conj (M 0 0) = M 1 1, e01 : conj (M 1 0) = -M 0 1
  set q : ℍ[ℝ] := ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩ with hq
  have h10 : M 1 0 = -(starRingEnd ℂ) (M 0 1) := by
    have := congr_arg (starRingEnd ℂ) e01; simpa using this
  have hφ : φ q = M := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [φ, q]
    · simp [φ, q]
    · simp [φ, q, h10]; apply Complex.ext <;> simp
    · simp [φ, q, ← e00]; apply Complex.ext <;> simp
  have hn : ‖q‖ = 1 := by
    have h := φ_det q
    rw [hφ, hd] at h
    have h' : normSq q = 1 := by exact_mod_cast h.symm
    rw [normSq_eq_norm_mul_self] at h'
    nlinarith [norm_nonneg q]
  exact ⟨⟨q, by simpa using hn⟩, Φ_ext (by rw [mat_Φ]; exact hφ)⟩

instance : (σ.map Φ).IsMulLeftInvariant := by
  constructor
  intro g
  obtain ⟨u, rfl⟩ := Φ_surj g
  rw [Measure.map_map (measurable_const_mul _) Φ_meas]
  have hfun : (fun x => Φ u * x) ∘ Φ = Φ ∘ smul3 u := by
    funext x; simp [Φ_mul]
  rw [hfun, ← Measure.map_map Φ_meas (Sphere.onSphere_meas _)]
  rw [(sphere_mul_left u.1 (by simpa using u.2)).map_eq]

/-- **Haar bridge**: the vendor SU(2) Haar measure is the normalized unit-sphere measure. -/
theorem haar_eq : σ.map Φ = σ univ • SUtwo.probHaar := by
  have h := Measure.haarMeasure_unique (σ.map Φ) SUtwo.allElements
  conv_lhs => rw [h]
  change (σ.map Φ) univ • SUtwo.probHaar = _
  rw [Measure.map_apply Φ_meas MeasurableSet.univ, preimage_univ]

lemma σ_univ_pos : 0 < (σ univ).toReal := by
  have h0 : σ ≠ 0 := (volume : Measure ℍ[ℝ]).toSphere_ne_zero
  exact ENNReal.toReal_pos (Measure.measure_univ_pos.mpr h0).ne' (measure_ne_top _ _)

lemma Φ_inj : Function.Injective Φ := by
  intro x y h
  have e : φ x = φ y := congr_arg SUtwo.mat h
  have h00 := congr_fun (congr_fun e 0) 0
  have h01 := congr_fun (congr_fun e 0) 1
  simp only [φ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.mk.injEq] at h00 h01
  apply Subtype.ext
  ext
  · exact h00.1
  · exact h00.2
  · exact h01.1
  · exact h01.2

lemma Φ_emb : MeasurableEmbedding Φ := (Φ_cont.isClosedEmbedding Φ_inj).measurableEmbedding

/-- **Haar integrals as sphere integrals**. -/
theorem haar_integral (f : SUtwo.El → ℝ) :
    ∫ g, f g ∂SUtwo.probHaar = (σ univ).toReal⁻¹ * ∫ x, f (Φ x) ∂σ := by
  rw [← Φ_emb.integral_map, haar_eq, integral_smul_measure, smul_eq_mul]
  have := σ_univ_pos
  field_simp

lemma repDim_two : (SUtwo.repDim : ℝ) = 2 := by norm_num [Gauge.repDim, SUtwo]

/-- The vendor price of an SU(2) element is `1 - Re x`. -/
lemma price_Φ (x : S3) : SUtwo.price (Φ x) = 1 - (x : ℍ[ℝ]).re := by
  unfold Gauge.price
  have h : (SUtwo.mat (Φ x)).trace.re = 2 * (x : ℍ[ℝ]).re := φ_trace x
  rw [h, repDim_two]; ring

lemma Φ_inv (x : S3) : (Φ x)⁻¹ = Φ ⟨star (x : ℍ[ℝ]), by simpa using x.2⟩ :=
  Φ_ext (by rw [SUtwo.mat_inv]; exact (φ_star _).symm)

/-- **Commutator price on the vendor group**: two SU(2) links `Φ u, Φ v` have
`price (Φu Φv Φu⁻¹ Φv⁻¹) = 2 ‖x × y‖²`. -/
theorem price_comm (u v : S3) :
    SUtwo.price (Φ u * Φ v * (Φ u)⁻¹ * (Φ v)⁻¹) = 2 * ‖SU2.cross u v‖ ^ 2 := by
  have hu : ‖(u : ℍ[ℝ])‖ = 1 := by simpa using u.2
  have hv : ‖(v : ℍ[ℝ])‖ = 1 := by simpa using v.2
  have key : (SUtwo.mat (Φ u * Φ v * (Φ u)⁻¹ * (Φ v)⁻¹)).trace.re =
      2 * ((u : ℍ[ℝ]) * v * (u : ℍ[ℝ])⁻¹ * (v : ℍ[ℝ])⁻¹).re := by
    rw [SUtwo.mat_mul, SUtwo.mat_mul, SUtwo.mat_mul, SUtwo.mat_inv, SUtwo.mat_inv,
      SU2.inv_unit _ hu, SU2.inv_unit _ hv, ← φ_trace, φ_mul, φ_mul, φ_mul, φ_star, φ_star]
    rfl
  unfold Gauge.price
  rw [key, repDim_two]
  have := SU2.deficit_cross _ _ hu hv
  linarith

end

end Foundations.Substitutions.WilsonTick.Bridge

import Foundations.Substitutions.Geometry.DegreeFormula
import Foundations.Substitutions.Geometry.ExactHaarBalance
import Foundations.Spectral.PFUniqueness

/-! # The tile measures are the multiplicity times the normalised Perron vector

For every Haar measure `μ` on `T`, the tile measures satisfy the graph-directed equation
`λ · μ(R_b) = Σ_{e : letter e = b} μ(R_{parent e})` (`tile_measure_eigen`: branches of one tile overlap in null
sets, the inflation has Haar modulus `λ⁻¹`, and the exceptional point of `tile_sub` is null). With a primitive
parent matrix the positive solution is unique up to scale (`perron_unique_of_primitive`), and the degree formula
fixes the scale:

  `tile_measure_formula`: μ(R_b) = d · covol · r_b / Σ_c w_c r_c,

`d` the covering multiplicity and `r` any positive Perron vector of the parent matrix. So the multiplicity is
exactly the normalisation of the tile measures against the covolume, and `d = 1` is equivalent to the arithmetic
period formula `μ(R_b) = covol · r_b / Σ_c w_c r_c`.
-/

namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped ENNReal NNReal

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The parent matrix: `N b c = #{e : letter e = b, parent e = c}`. -/
def parentMatrix : Matrix B B ℝ := fun b c =>
  ((Finset.univ.filter fun e : E => S.letter e = b ∧ S.parent e = c).card : ℝ)

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

theorem tile_measure_ne_top (b : B) : μ (S.tile b) ≠ ⊤ :=
  (S.tile_compact b).measure_lt_top.ne

/-- **The graph-directed measure equation**, for every Haar measure. -/
theorem tile_measure_eigen (b : B) :
    μ (S.tile b) = ∑ e ∈ Finset.univ.filter (fun e : E => S.letter e = b),
      ENNReal.ofReal S.lam⁻¹ * μ (S.tile (S.parent e)) := by
  classical
  have := S.nhdsNe_neBot
  obtain ⟨μ0, hμ0, κ, -, -, -, hbr⟩ := S.exists_haar_branch_null
  have hac : μ ≪ μ0 := Measure.absolutelyContinuous_isAddHaarMeasure μ μ0
  set In := Finset.univ.filter (fun e : E => S.letter e = b) with hIn
  have hbranch : ∀ e, μ (S.branch e) = ENNReal.ofReal S.lam⁻¹ * μ (S.tile (S.parent e)) := by
    intro e
    rw [branch, ← Set.image_image (fun x => S.γ (S.dq e) + x) S.Φ, Set.image_add_left,
      measure_preimage_add]
    exact S.haar_image_exact μ _ (S.tile_compact _).isClosed.measurableSet
  have hunion : μ (⋃ e ∈ In, S.branch e) = ∑ e ∈ In, μ (S.branch e) := by
    refine measure_biUnion_finset₀ ?_ fun e _ => (S.branch_compact e).isClosed.measurableSet.nullMeasurableSet
    intro e he e' he' hne
    have hl : S.letter e = S.letter e' := by
      rw [(Finset.mem_filter.1 he).2, (Finset.mem_filter.1 he').2]
    exact hac (hbr e e' hne hl)
  have hle : μ (S.tile b) ≤ μ (⋃ e ∈ In, S.branch e) := by
    obtain ⟨z0, hz0⟩ := S.tile_sub b
    calc μ (S.tile b) ≤ μ ({z0} ∪ ⋃ e ∈ In, S.branch e) := measure_mono hz0
      _ ≤ μ {z0} + μ (⋃ e ∈ In, S.branch e) := measure_union_le _ _
      _ = μ (⋃ e ∈ In, S.branch e) := by rw [measure_singleton, zero_add]
  have hge : μ (⋃ e ∈ In, S.branch e) ≤ μ (S.tile b) := by
    refine measure_mono (Set.iUnion₂_subset fun e he => ?_)
    have := S.branch_sub e
    rw [(Finset.mem_filter.1 he).2] at this
    exact this
  rw [le_antisymm hle hge, hunion]
  exact Finset.sum_congr rfl fun e _ => hbranch e

/-- The tile measures as a real vector. -/
noncomputable def tileMass (b : B) : ℝ := (μ (S.tile b)).toReal

theorem tileMass_eigen (b : B) : ∑ c, S.parentMatrix b c * S.tileMass μ c = S.lam * S.tileMass μ b := by
  classical
  have hlam : 0 < S.lam := by linarith [S.lam_gt]
  have h := congrArg ENNReal.toReal (S.tile_measure_eigen μ b)
  rw [ENNReal.toReal_sum fun e _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.tile_measure_ne_top μ _)]
    at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hlam.le)] at h
  -- regroup the edges by parent
  have hfib : ∑ e ∈ Finset.univ.filter (fun e : E => S.letter e = b), S.tileMass μ (S.parent e) =
      ∑ c, S.parentMatrix b c * S.tileMass μ c := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun e : E => S.letter e = b)) S.parent]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const,
      nsmul_eq_mul, parentMatrix, Finset.filter_filter]
  rw [← hfib]
  unfold tileMass
  rw [h, ← Finset.mul_sum]
  field_simp

theorem tileMass_nonneg (b : B) : 0 ≤ S.tileMass μ b := ENNReal.toReal_nonneg

/-- With a primitive parent matrix every tile has positive measure. -/
theorem tileMass_pos (hprim : Matrix.IsPrimitive S.parentMatrix) (b : B) : 0 < S.tileMass μ b := by
  classical
  obtain ⟨c, hc⟩ := S.some_tile_haar_positive μ
  have hcpos : 0 < S.tileMass μ c :=
    ENNReal.toReal_pos (ne_of_gt hc) (S.tile_measure_ne_top μ c)
  obtain ⟨k, -, hk⟩ := hprim.exists_pos_pow
  have hlam : 0 < S.lam := by linarith [S.lam_gt]
  -- `N^k m = λ^k m`
  have heig : Matrix.mulVec S.parentMatrix (S.tileMass μ) = S.lam • S.tileMass μ := by
    ext b'
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact S.tileMass_eigen μ b'
  have hpowv : ∀ j : ℕ, Matrix.mulVec (S.parentMatrix ^ j) (S.tileMass μ) = (S.lam ^ j) • S.tileMass μ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hpow : ∀ j : ℕ, ∀ b, ∑ c', (S.parentMatrix ^ j) b c' * S.tileMass μ c' = S.lam ^ j * S.tileMass μ b := by
    intro j b'
    have := congrFun (hpowv j) b'
    simpa [Matrix.mulVec, dotProduct] using this
  have hsum := hpow k b
  have hle : (S.parentMatrix ^ k) b c * S.tileMass μ c ≤
      ∑ c', (S.parentMatrix ^ k) b c' * S.tileMass μ c' :=
    Finset.single_le_sum (f := fun c' => (S.parentMatrix ^ k) b c' * S.tileMass μ c')
      (fun c' _ => mul_nonneg (Matrix.pow_apply_nonneg hprim.nonneg k b c') (S.tileMass_nonneg μ c')) (Finset.mem_univ c)
  have hpos : 0 < (S.parentMatrix ^ k) b c * S.tileMass μ c := mul_pos (hk b c) hcpos
  rw [hsum] at hle
  have := lt_of_lt_of_le hpos hle
  exact pos_of_mul_pos_right this (pow_nonneg hlam.le k)

/-- **The tile measures are the multiplicity times the normalised Perron vector.** -/
theorem tile_measure_formula (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hprim : Matrix.IsPrimitive S.parentMatrix) (r : B → ℝ) (hr : ∀ b, 0 < r b)
    (hreig : ∀ b, ∑ c, S.parentMatrix b c * r c = S.lam * r b)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) (b : B) :
    S.tileMass μ b =
      S.genericDegree * ((μ.prod volume) F).toReal * r b / ∑ c, S.w c * r c := by
  classical
  haveI : Nonempty B := ⟨b⟩
  obtain ⟨-, t, htpos, ht⟩ := Foundations.Spectral.perron_unique_of_primitive _ hprim r (S.tileMass μ)
    S.lam S.lam hr (S.tileMass_pos μ hprim) hreig (S.tileMass_eigen μ)
  have hdeg := S.degree_formula μ P hdense F hF huniq
  have hfinR : ∑ c, μ (S.tile c) * ENNReal.ofReal (S.w c) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top (S.tile_measure_ne_top μ c) ENNReal.ofReal_ne_top
  have hdreal := congrArg ENNReal.toReal hdeg
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun c _ =>
    ENNReal.mul_ne_top (S.tile_measure_ne_top μ c) ENNReal.ofReal_ne_top] at hdreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (S.w_pos _).le, ENNReal.toReal_natCast] at hdreal
  have hwr : 0 < ∑ c, S.w c * r c := Finset.sum_pos (fun c _ => mul_pos (S.w_pos c) (hr c)) Finset.univ_nonempty
  have hsum : ∑ c, (μ (S.tile c)).toReal * S.w c = t * ∑ c, S.w c * r c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by
      have := ht c; unfold tileMass at this; rw [this]; ring
  rw [hsum] at hdreal
  have htval : t = S.genericDegree * ((μ.prod volume) F).toReal / ∑ c, S.w c * r c := by
    rw [hdreal]; field_simp
  rw [ht b, htval]
  ring

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

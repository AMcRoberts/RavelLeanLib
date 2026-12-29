import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelModularLift

/-! Construct a principal compact open level from the finite adele 1/4.
Its support and its local orders are read from the same adele. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix NumberField IsDedekindDomain Places Filter HeightOneSpectrum
open scoped NumberField.AdeleRing Classical
noncomputable section

abbrev RatPlace := HeightOneSpectrum (𝓞 ℚ)

def quarter : 𝔸ᶠ[ℚ] := algebraMap ℚ 𝔸ᶠ[ℚ] (1/4)

theorem quarter_support_finite :
    {v : RatPlace | quarter v ∉ v.adicCompletionIntegers ℚ}.Finite := by
  have legal : ∀ᶠ v : RatPlace in cofinite, quarter v ∈ v.adicCompletionIntegers ℚ := quarter.2
  exact eventually_cofinite.mp legal

def fourSupport := quarter_support_finite.toFinset

def fourDepth (v : RatPlace) := (WithZero.log (Valued.v (quarter v))).toNat

def principalFour := congruenceLevel ℚ fourSupport fourDepth

theorem four_open : IsOpen (principalFour : Set (FinitePart ℚ)) :=
  congruenceLevel_isOpen ℚ fourSupport fourDepth

theorem four_compact : IsCompact (principalFour : Set (FinitePart ℚ)) :=
  congruenceLevel_isCompact ℚ fourSupport fourDepth

theorem four_sheets (x : FinitePart ℚ) : Finite (Sheets principalFour x) :=
  congruenceLevel_sheets_finite ℚ fourSupport fourDepth x

theorem rational_integer {x : ℚ} (h : algebraMap ℚ 𝔸ᶠ[ℚ] x ∈ intSubring ℚ) :
    ∃ n : ℤ, (n : ℚ) = x := by
  have val (v : RatPlace) : v.valuation ℚ x ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    exact h v
  obtain ⟨u,e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ x val
  exact ⟨Rat.ringOfIntegersEquiv u, (Rat.ringOfIntegersEquiv_apply_coe u).trans e⟩

theorem quarter_times_integral {x : 𝔸ᶠ[ℚ]} (hx : x ∈ intSubring ℚ)
    (h : ∀ v ∈ fourSupport, Valued.v (x v) ≤ WithZero.exp (-(fourDepth v : ℤ))) :
    quarter * x ∈ intSubring ℚ := by
  intro v
  change quarter v * x v ∈ v.adicCompletionIntegers ℚ
  by_cases hv : v ∈ fourSupport
  · rw [mem_adicCompletionIntegers, map_mul]
    have pos : Valued.v (quarter v) ≠ 0 := by
      change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) ((1:ℚ)/4)) ≠ 0
      apply (Valuation.ne_zero_iff _).mpr
      exact (map_ne_zero _).mpr (by norm_num)
    have e : Valued.v (quarter v) ≤ WithZero.exp (fourDepth v : ℤ) := by
      exact (WithZero.log_le_iff_le_exp pos).mp (Int.self_le_toNat _)
    refine (mul_le_mul e (h v hv) zero_le zero_le).trans ?_
    rw [← WithZero.exp_add,add_neg_cancel,WithZero.exp_zero]
  exact mul_mem (by
    by_contra bad
    exact hv (quarter_support_finite.mem_toFinset.mpr bad)) (hx v)

theorem rational_multiple_four {x : ℚ} (hx : algebraMap ℚ 𝔸ᶠ[ℚ] x ∈ intSubring ℚ)
    (h : ∀ v ∈ fourSupport, Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) ≤
      WithZero.exp (-(fourDepth v : ℤ))) : ∃ n : ℤ, x = 4 * (n : ℚ) := by
  have mul := quarter_times_integral hx h
  unfold quarter at mul
  rw [← map_mul] at mul
  obtain ⟨n,en⟩ := rational_integer mul
  exact ⟨n,by rw [en]; ring⟩

theorem principalFour_multiplier {γ : Rational ℚ} (h : finiteMap ℚ γ ∈ principalFour) :
    multiplier ℚ γ = 1 := by
  have level : finiteMap ℚ γ ∈ integralLevel ℚ := h.1
  rcases rational_mem_integralLevel_multiplier level with one | neg
  · exact Units.ext one
  have inRing : algebraMap ℚ 𝔸ᶠ[ℚ] ((multiplier ℚ γ).val - 1) ∈ intSubring ℚ := by
    rw [map_sub,map_one]
    exact (intSubring ℚ).sub_mem level.2.2.1 (intSubring ℚ).one_mem
  obtain ⟨n,eq⟩ := rational_multiple_four inRing (by
    intro v hv
    rw [map_sub,map_one]
    exact (h.2 v hv).2)
  rw [neg] at eq
  have e : (-1 : ℤ) - 1 = 4*n := by exact_mod_cast eq
  have impossible := congrArg (fun z : ℤ => z % 4) e
  norm_num [Int.mul_emod_right] at impossible

theorem principalFour_entries {γ : Rational ℚ} (h : finiteMap ℚ γ ∈ principalFour) :
    ∃ X : Four ℤ, (standard ℚ γ).val = 1 + (4 : ℚ) • X.map (Int.castRingHom ℚ) := by
  have entry (i j : Index) :
      ∃ n : ℤ, (standard ℚ γ).val i j - (1 : Four ℚ) i j = 4 * (n : ℚ) := by
    apply rational_multiple_four
    · rw [map_sub]
      apply (intSubring ℚ).sub_mem (h.1.1 i j)
      by_cases eq : i = j <;> simp [Matrix.one_apply,eq]
    intro v hv
    rw [map_sub,show algebraMap ℚ (v.adicCompletion ℚ) ((1 : Four ℚ) i j) =
        (1 : Four (v.adicCompletion ℚ)) i j by simp [Matrix.one_apply,apply_ite]]
    exact (h.2 v hv).1 i j
  choose f hf using entry
  refine ⟨Matrix.of f,?_⟩
  ext i j
  exact (sub_eq_iff_eq_add'.mp (hf i j))

/-- Extract the integral symplectic matrix that acts at infinity.
The same matrix is the identity modulo four. -/
theorem principalFour_symplectic {γ : Rational ℚ} (h : finiteMap ℚ γ ∈ principalFour) :
    ∃ X : Four ℤ, let U := (1 : Four ℤ) + (4 : ℤ) • X
      Uᵀ * Matrix.J (Fin 2) ℤ * U = Matrix.J (Fin 2) ℤ ∧
      U.map (Int.castRingHom ℚ) = (standard ℚ γ).val ∧
      ∀ v : InfinitePlace ℚ, U.map (Int.castRingHom ℂ) =
        atPlace (infiniteRead v) (archMap ℚ γ) := by
  obtain ⟨X,e⟩ := principalFour_entries h
  refine ⟨X,?_⟩
  intro U
  have rat : U.map (Int.castRingHom ℚ) = (standard ℚ γ).val := by
    rw [e]
    ext i j
    simp only [U, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.one_apply, apply_ite]
  have sym := γ.property
  change (standard ℚ γ).valᵀ * Matrix.J (Fin 2) ℚ * (standard ℚ γ).val =
    (multiplier ℚ γ).val • Matrix.J (Fin 2) ℚ at sym
  rw [principalFour_multiplier h,Units.val_one,one_smul] at sym
  refine ⟨?_,rat,?_⟩
  · have eq : (Uᵀ * Matrix.J (Fin 2) ℤ * U).map (Int.castRingHom ℚ) =
        (Matrix.J (Fin 2) ℤ).map (Int.castRingHom ℚ) := by
      rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J,rat,sym]
    ext i j
    exact Int.cast_injective (α := ℚ) (congrFun (congrFun eq i) j)
  intro v
  change U.map (Int.castRingHom ℂ) =
    ((standard ℚ γ).val.map (algebraMap ℚ (InfiniteAdeleRing ℚ))).map (infiniteRead v)
  rw [← rat]
  ext i j
  simp only [Matrix.map_apply,eq_intCast,map_intCast]

#print axioms principalFour_symplectic
#print axioms principalFour_multiplier
#print axioms principalFour_entries
#print axioms four_sheets

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

/- Ravel Project, various models
The scalar correction in solvable descent from agreement at good primes.
Only the normal core is used to build the frame. Trace comparison on
the larger subgroup forces the correction to be trivial there too. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GoodPrimeComparison
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison Spin CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable (F : Type) [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (bad : Finset (Place F)) {E : Type} [Field E]
    (ρ σ : Galois →* Four E)

def correctionSpec (χ : Galois →* E) : Prop :=
  (∀ g ∈ baseSubgroup F, χ g = 1) ∧
    ∃ P : (Four E)ˣ, ∀ g, based σ P g = χ g • ρ g

theorem correction_trace {χ : Galois →* E} (h : correctionSpec F ρ σ χ) (g : Galois) :
    (σ g).trace = χ g * (ρ g).trace := by
  obtain ⟨P,hP⟩ := h.2
  have e := congrArg Matrix.trace (hP g)
  rw [trace_smul,smul_eq_mul] at e
  exact (Matrix.trace_units_conj' P _).symm.trans e

theorem correction_unique (a : Fin 16 → core F)
    (full : (gram (fun i => ρ (a i))).det ≠ 0)
    {χ ψ : Galois →* E} (h : correctionSpec F ρ σ χ) (k : correctionSpec F ρ σ ψ) :
    χ = ψ := by
  ext g
  obtain ⟨i,live⟩ := (tests_of_gram ρ (core F) a full).2.1 g
  have sub := (baseSubgroup F).normalCore_le (a i).property
  have e := (correction_trace F ρ σ h (g*a i)).symm.trans (correction_trace F ρ σ k _)
  rw [map_mul χ,map_mul ψ,h.1 _ sub,k.1 _ sub,mul_one,mul_one] at e
  exact mul_right_cancel₀ live e

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
theorem good_correction (c : Continuous ρ) (d : Continuous σ)
    (a : Fin 16 → core F) (full : (gram (fun i => ρ (a i))).det ≠ 0)
    (eq : ∀ v : Away F p bad, (ρ (placesFrob F p bad v)).charpoly =
      (σ (placesFrob F p bad v)).charpoly) :
    ∃! χ : Galois →* E, correctionSpec F ρ σ χ := by
  have tr : ∀ g ∈ baseSubgroup F, (ρ g).trace = (σ g).trace :=
    fun g hg => trace_from_good F bad (ρ.comp (baseSubgroup F).subtype)
      (σ.comp (baseSubgroup F).subtype)
      (c.comp continuous_subtype_val) (d.comp continuous_subtype_val) eq ⟨g,hg⟩
  have size : Fintype.card (Fin 16) = Fintype.card Index * Fintype.card Index := by simp [Index]
  obtain ⟨P,same⟩ := restrict_frame ρ σ (core F) a size full
    (fun g => tr g ((baseSubgroup F).normalCore_le g.property))
  have law := ratio_eq ρ (based σ P) (.inl 0) (core F) same a size full
  let χ := correction ρ (based σ P) (.inl 0) law
  have step : ∀ g, based σ P g = χ g • ρ g := law
  have he (g : Galois) (hg : g ∈ baseSubgroup F) : χ g = 1 := by
    obtain ⟨i,nz⟩ := (tests_of_gram ρ (core F) a full).2.1 g
    have inH := (baseSubgroup F).mul_mem hg ((baseSubgroup F).normalCore_le (a i).property)
    have ei : χ (a i) = 1 := correction_trivial _ _ _ law _ (same _ (a i).property)
    have e := congrArg Matrix.trace (step (g*a i))
    rw [trace_smul,smul_eq_mul,map_mul χ,ei,mul_one] at e
    apply mul_right_cancel₀ nz
    rw [← e,one_mul,tr _ inH]
    exact Matrix.trace_units_conj' P _
  have spec : correctionSpec F ρ σ χ := ⟨he,P,step⟩
  exact ⟨χ,spec,fun _ h => correction_unique F ρ σ a full h spec⟩

omit [IsTopologicalRing E] [T2Space E] in
theorem corrected_everywhere {χ : Galois →* E} (h : correctionSpec F ρ σ χ) :
    Continuous χ ∧ (∀ g, χ g ^ (core F).index = 1) ∧
    ∀ g, ((χ g)⁻¹ • σ g).charpoly = (ρ g).charpoly := by
  have triv : ∀ g ∈ core F, χ g = 1 := fun g hg => h.1 g ((baseSubgroup F).normalCore_le hg)
  refine ⟨finite_continuous F χ triv,finite_order F χ triv,?_⟩
  obtain ⟨P,hP⟩ := h.2
  intro g
  have e : (χ g)⁻¹ • based σ P g = ρ g := by
    rw [hP,inv_smul_smul₀ ((Group.isUnit g).map χ).ne_zero]
  rw [← e]
  change _ = ((χ g)⁻¹ • ((↑P⁻¹ : Four E) * σ g * P.val)).charpoly
  rw [← smul_mul_assoc,← mul_smul_comm,Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj' P _).symm

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem descent_alternatives (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (d : Continuous σ) :
    let R := matrixAction b (action A)
    let M := Spin.Space (R.comp (core F).subtype)
    (¬ IsSemisimpleModule (MonoidAlgebra ℚ_[p] (core F)) M) ∨
    (∃ L : Intertwiners (R.comp (core F).subtype), ∀ c : ℚ_[p], ∃ x, L x ≠ c • x) ∨
    (∃ v : Away F p bad, (R (placesFrob F p bad v)).charpoly.map emb ≠
      (σ (placesFrob F p bad v)).charpoly) ∨
    ∃! χ : Galois →* E, correctionSpec F (Spin.extend R emb) σ χ := by
  classical
  intro R M
  by_cases sem : IsSemisimpleModule (MonoidAlgebra ℚ_[p] (core F)) M
  · by_cases sc : ScalarEnd (R.comp (core F).subtype)
    · refine Or.inr (Or.inr ?_)
      by_contra! fail
      obtain ⟨same,never⟩ := fail
      have sel := select_from_ends (R.comp (core F).subtype) sc
      rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
      obtain ⟨a,full⟩ := sel
      have c : Continuous (Spin.extend R emb) := by
        apply continuous_matrix
        intro i j
        exact ce.comp ((continuous_rational A b).matrix_elem i j)
      apply never
      apply good_correction (p := p) F bad _ σ c d a (gram_preserved R (core F) emb a full)
      intro v
      rw [← same v,← Matrix.charpoly_map]
      rfl
    · unfold ScalarEnd at sc
      push Not at sc
      exact Or.inr (Or.inl sc)
  · exact Or.inl sem
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

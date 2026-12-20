/- Ravel Project, various models
Uniform Galois comparison for all number fields from one ground-field
residual calculation. No restriction on the normal closure or its degree. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepGenerators
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

def groundFour : Prop :=
  let I := Set.range (reduceFour (integralDual b (action A)))
  exchange (ZMod p) ∈ I ∧ Matrix.J (Fin 2) (ZMod p) ∈ I ∧
    shear (ZMod p) ∈ I ∧ mix (ZMod p) ∈ I

theorem ground_gram (hp : 5 ≤ p) (hit : groundFour A b)
    (H : Subgroup Galois) [H.FiniteIndex] :
    ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
  obtain ⟨s,j,t,u⟩ := hit
  obtain ⟨a,h⟩ := deep_gram (integralDual b (action A)) H hp s j t u
  refine ⟨a,?_⟩
  change (gram (fun i => (integralDual b (action A) (a i)).map
    (algebraMap ℤ_[p] ℚ_[p]))).det ≠ 0 at h
  simp only [scalar_extension] at h
  exact h

variable (F : Type) [Field F] [NumberField F] (bad : Finset (Place F))
  {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  (emb : ℚ_[p] →+* E)

def uniformFrames : Prop :=
  ∀ H : Subgroup Galois, H.FiniteIndex →
    ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0

theorem frames_of_four (hp : 5 ≤ p) (hit : groundFour A b) : uniformFrames A b :=
  fun H _ => ground_gram A b hp hit H

omit [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] in
theorem uniform_tests (frames : uniformFrames A b)
    (H : Subgroup Galois) [H.FiniteIndex] :
    ∃ a : Fin 16 → H, TestFamily (extend (matrixAction b (action A)) emb) H a := by
  obtain ⟨a,h⟩ := frames H inferInstance
  exact ⟨a,tests_of_gram _ _ _ (gram_preserved _ H emb a h)⟩

theorem uniform_split (frames : uniformFrames A b) (ce : Continuous emb)
    (σ τ : baseSubgroup F →* Two E) (cs : Continuous σ) (ct : Continuous τ) :
    ∃ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb ≠
      (blocks σ τ (goodElement F bad v)).charpoly := by
  obtain ⟨a,tests⟩ := uniform_tests A b emb frames (baseSubgroup F)
  obtain ⟨i,j,ne⟩ := tests.1 σ τ
  let ρ := (extend (matrixAction b (action A)) emb).comp (baseSubgroup F).subtype
  have c : Continuous ρ := by
    apply continuous_matrix
    intro i j
    exact ce.comp (((continuous_rational A b).matrix_elem i j).comp continuous_subtype_val)
  by_contra! eq
  have he (v : Away F p bad) : (ρ (goodElement F bad v)).charpoly =
      (blocks σ τ (goodElement F bad v)).charpoly := by
    rw [← eq v,← Matrix.charpoly_map]
    rfl
  have e := trace_from_good F bad ρ (blocks σ τ) c (continuous_blocks F σ τ cs ct) he
    (a i * a j)
  rw [blocks_trace] at e
  exact ne e

theorem uniform_twist (frames : uniformFrames A b) (ce : Continuous emb)
    (χ : baseSubgroup F →* E) (cc : Continuous χ) (ne : χ ≠ 1) :
    let r := extend (baseAction F A b) emb
    ∃ v : Away F p bad, (r (goodElement F bad v)).charpoly ≠
      (χ (goodElement F bad v) • r (goodElement F bad v)).charpoly := by
  classical
  intro r
  by_contra! eq
  let R := extend (matrixAction b (action A)) emb
  have c : Continuous R := by
    apply continuous_matrix
    intro i j
    exact ce.comp ((continuous_rational A b).matrix_elem i j)
  have live (g : baseSubgroup F) (nz : (R g.val).trace ≠ 0) : χ g = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul]
    exact (matching_twist_trace F bad r χ (c.comp continuous_subtype_val) cc eq g).symm
  have op : IsOpen {g : Galois | (R g).trace ≠ 0} :=
    (isClosed_eq c.matrix_trace continuous_const).isOpen_compl
  have id : (R 1).trace ≠ 0 := by
    rw [map_one,trace_one]
    have nz : (4 : ℚ_[p]) ≠ 0 := by norm_num
    have hn : emb (4 : ℚ_[p]) ≠ 0 := fun h => nz (emb.injective (h.trans (map_zero _).symm))
    rw [show Fintype.card Index = 4 by simp [Index]]
    rw [show (4 : ℚ_[p]) = ((4 : ℕ) : ℚ_[p]) by norm_num,map_natCast] at hn
    exact hn
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((base_open F).inter op) (show (1 : Galois) ∈ _ from ⟨(baseSubgroup F).one_mem,id⟩)
  have : Finite (Galois ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨a,tests⟩ := uniform_tests A b emb frames N.toSubgroup
  apply ne
  apply MonoidHom.ext
  intro g
  obtain ⟨i,nz⟩ := tests.2.1 g.val
  let h : baseSubgroup F := ⟨a i,(sub (a i).property).1⟩
  have e := live (g*h) nz
  rw [map_mul,live h (sub (a i).property).2,mul_one] at e
  exact e

theorem uniform_descent (frames : uniformFrames A b) (ce : Continuous emb)
    (σ : Galois →* Four E) (cs : Continuous σ)
    (eq : ∀ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb =
      (σ (placesFrob F p bad v)).charpoly) :
    let R := extend (matrixAction b (action A)) emb
    ∃! χ : Galois →* E, correctionSpec F R σ χ ∧ Continuous χ ∧
      (∀ g, χ g ^ (core F).index = 1) ∧
      ∀ g, ((χ g)⁻¹ • σ g).charpoly = (R g).charpoly := by
  intro R
  obtain ⟨a,h⟩ := frames (core F) inferInstance
  have c : Continuous R := by
    apply continuous_matrix
    intro i j; exact ce.comp ((continuous_rational A b).matrix_elem i j)
  have e (v : Away F p bad) : (R (placesFrob F p bad v)).charpoly =
      (σ (placesFrob F p bad v)).charpoly := by
    rw [← eq v,← Matrix.charpoly_map]
    rfl
  obtain ⟨χ,spec,uniq⟩ := good_correction F bad R σ c cs a (gram_preserved _ _ emb a h) e
  exact ⟨χ,⟨spec,corrected_everywhere F R σ spec⟩,fun ψ hψ => uniq ψ hψ.1⟩

omit [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] in
theorem ground_tests (hp : 5 ≤ p) (hit : groundFour A b)
    (H : Subgroup Galois) [H.FiniteIndex] :
    ∃ a : Fin 16 → H, TestFamily (extend (matrixAction b (action A)) emb) H a :=
  uniform_tests A b emb (frames_of_four A b hp hit) H

theorem ground_split (hp : 5 ≤ p) (hit : groundFour A b) (ce : Continuous emb)
    (σ τ : baseSubgroup F →* Two E) (cs : Continuous σ) (ct : Continuous τ) :
    ∃ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb ≠
      (blocks σ τ (goodElement F bad v)).charpoly :=
  uniform_split A b F bad emb (frames_of_four A b hp hit) ce σ τ cs ct

theorem ground_twist (hp : 5 ≤ p) (hit : groundFour A b) (ce : Continuous emb)
    (χ : baseSubgroup F →* E) (cc : Continuous χ) (ne : χ ≠ 1) :
    let r := extend (baseAction F A b) emb
    ∃ v : Away F p bad, (r (goodElement F bad v)).charpoly ≠
      (χ (goodElement F bad v) • r (goodElement F bad v)).charpoly :=
  uniform_twist A b F bad emb (frames_of_four A b hp hit) ce χ cc ne

theorem ground_descent (hp : 5 ≤ p) (hit : groundFour A b) (ce : Continuous emb)
    (σ : Galois →* Four E) (cs : Continuous σ)
    (eq : ∀ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb =
      (σ (placesFrob F p bad v)).charpoly) :
    let R := extend (matrixAction b (action A)) emb
    ∃! χ : Galois →* E, correctionSpec F R σ χ ∧ Continuous χ ∧
      (∀ g, χ g ^ (core F).index = 1) ∧
      ∀ g, ((χ g)⁻¹ • σ g).charpoly = (R g).charpoly :=
  uniform_descent A b F bad emb (frames_of_four A b hp hit) ce σ cs eq


end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

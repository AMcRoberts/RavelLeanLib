/- Ravel Project, various models
Lift the three-matrix calculation at one coefficient prime to a
characteristic-zero trace test and realize it at a good place. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GoodBoundary
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GoodSelfTwist
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ThreeMatrices
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Matrix Betti TraceComparison
open scoped CategoryTheory.MonObj
noncomputable section

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
def residueMap (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod p :=
  (ZMod.ringEquivCongr (pow_one p)).toRingHom.comp (PadicInt.toZModPow 1)

def reduceFour (ρ : G →* Four ℤ_[p]) : G →* Four (ZMod p) :=
  (residueMap p).mapMatrix.toMonoidHom.comp ρ

def integralGram {R : Type} [CommRing R] (a : Fin 16 → Four R) : Matrix (Fin 16) (Fin 16) R :=
  Matrix.of fun i j => (a j * a i).trace

theorem gram_base {K R : Type} [Field K] [CommRing R] (φ : R →+* K)
    (a : Fin 16 → Four R) :
    (gram (fun i => (a i).map φ)).det = φ (integralGram a).det := by
  have eq : gram (fun i => (a i).map φ) = φ.mapMatrix (integralGram a) := by
    ext i j
    change ((a j).map φ * (a i).map φ).trace = φ ((a j * a i).trace)
    rw [← Matrix.map_mul,AddMonoidHom.map_trace]
  rw [eq,RingHom.map_det]

theorem lift_gram (ρ : G →* Four ℤ_[p]) (a : Fin 16 → G)
    (h : (gram (reduceFour ρ ∘ a)).det ≠ 0) :
    (gram (fun i => (ρ (a i)).map (algebraMap ℤ_[p] ℚ_[p]))).det ≠ 0 := by
  have e : (residueMap p) (integralGram (ρ ∘ a)).det ≠ 0 := by
    rw [← gram_base]
    exact h
  change (gram (fun i => ((ρ ∘ a) i).map (algebraMap ℤ_[p] ℚ_[p]))).det ≠ 0
  rw [gram_base (algebraMap ℤ_[p] ℚ_[p]) (ρ ∘ a)]
  intro zero
  have t := FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (zero.trans (map_zero _).symm)
  exact e (by rw [t,map_zero])

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis Index ℤ_[p] (Integral A p))

def restrictedReduction (H : Subgroup Galois) :=
  reduceFour ((integralDual b (action A)).comp H.subtype)

theorem three_lifts (H : Subgroup Galois)
    (s j t : H)
    (hs : restrictedReduction A b H s = Spin.exchange (ZMod p))
    (hj : restrictedReduction A b H j = Matrix.J (Fin 2) (ZMod p))
    (ht : restrictedReduction A b H t = Spin.shear (ZMod p)) :
    ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
  obtain ⟨a,h⟩ := Spin.three_gram _ s j t hs hj ht
  have e := lift_gram ((integralDual b (action A)).comp H.subtype) a h
  simp only [MonoidHom.comp_apply,scalar_extension] at e
  exact ⟨a,e⟩

variable (F : Type) [Field F] [NumberField F] (bad : Finset (Place F))
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

set_option maxHeartbeats 650000 in
theorem split_or_missing (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (σ τ : baseSubgroup F →* Spin.Two E) (cs : Continuous σ) (ct : Continuous τ) :
    let R := restrictedReduction A b (baseSubgroup F)
    Spin.exchange (ZMod p) ∉ Set.range R ∨ Matrix.J (Fin 2) (ZMod p) ∉ Set.range R ∨
    Spin.shear (ZMod p) ∉ Set.range R ∨
    ∃ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb ≠
      (Spin.blocks σ τ (goodElement F bad v)).charpoly := by
  classical
  intro R
  by_contra! fail
  obtain ⟨⟨s,hs⟩,⟨j,hj⟩,⟨t,ht⟩,matchAt⟩ := fail
  obtain ⟨a,h⟩ := three_lifts A b (baseSubgroup F) s j t hs hj ht
  let ρ := matrixAction b (action A)
  have full := Spin.gram_preserved ρ (baseSubgroup F) emb a h
  obtain ⟨i,k,ne⟩ := (Spin.tests_of_gram _ _ _ full).1 σ τ
  let r := (Spin.extend ρ emb).comp (baseSubgroup F).subtype
  have cont : Continuous r := by
    apply continuous_matrix
    intro i j
    exact ce.comp (((continuous_rational A b).matrix_elem i j).comp continuous_subtype_val)
  have good (v : Away F p bad) : (r (goodElement F bad v)).charpoly =
      (Spin.blocks σ τ (goodElement F bad v)).charpoly := by
    rw [← matchAt v,← Matrix.charpoly_map]; rfl
  have e := trace_from_good F bad r (Spin.blocks σ τ) cont (continuous_blocks F σ τ cs ct)
    good (a i*a k)
  rw [Spin.blocks_trace] at e
  exact ne e

theorem character_of_three (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (σ : Galois →* Four E) (cs : Continuous σ)
    (s j t : core F)
    (hs : restrictedReduction A b (core F) s = Spin.exchange (ZMod p))
    (hj : restrictedReduction A b (core F) j = Matrix.J (Fin 2) (ZMod p))
    (ht : restrictedReduction A b (core F) t = Spin.shear (ZMod p))
    (eq : ∀ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb =
      (σ (placesFrob F p bad v)).charpoly) :
    ∃! χ : Galois →* E, correctionSpec F (Spin.extend (matrixAction b (action A)) emb) σ χ := by
  obtain ⟨a,h⟩ := three_lifts A b (core F) s j t hs hj ht
  have c : Continuous (Spin.extend (matrixAction b (action A)) emb) := by
    apply continuous_matrix
    intro i j; exact ce.comp ((continuous_rational A b).matrix_elem i j)
  apply good_correction (p := p) F bad _ σ c cs a (Spin.gram_preserved _ (core F) emb a h)
  intro v
  rw [← eq v,← Matrix.charpoly_map]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

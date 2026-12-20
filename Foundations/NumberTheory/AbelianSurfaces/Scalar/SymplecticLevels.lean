/- Ravel Project, various models
The full standard matrix determines both coordinates of a symplectic
similitude and the induced topology. Track level through the inclusion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitCohomology
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface Topology NumberField
open scoped CategoryTheory.MonObj Classical NumberField.AdeleRing
noncomputable section

def multiplierEntry {R : Type} [CommRing R] (x : (Four R)ˣ) :=
  (x.valᵀ * Matrix.J (Fin 2) R * x.val) (.inr 0) (.inl 0)

theorem multiplier_read {R : Type} [CommRing R] (g : GSp R) :
    multiplierEntry (standard R g) = (multiplier R g).val := by
  have e : (standard R g).valᵀ * Matrix.J (Fin 2) R * (standard R g).val =
      (multiplier R g).val • Matrix.J (Fin 2) R := g.property
  rw [multiplierEntry,e]; simp [Matrix.J]

theorem standard_inducing {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsInducing (standard R) := by
  have t : Continuous (fun x : (Four R)ˣ => x.valᵀ) := by
    apply continuous_matrix
    intro i j
    exact Units.continuous_val.matrix_elem j i
  have c : Continuous (multiplierEntry (R := R)) :=
    ((t.matrix_mul (continuous_const (y := Matrix.J (Fin 2) R))).matrix_mul
      Units.continuous_val).matrix_elem (.inr 0) (.inl 0)
  let F := fun x : (Four R)ˣ => (x, multiplierEntry x, MulOpposite.op (multiplierEntry x⁻¹))
  have cf : Continuous F := continuous_id.prodMk
    (c.prodMk (MulOpposite.opHomeomorph.continuous.comp (c.comp continuous_inv)))
  apply IsInducing.of_comp (show Continuous (standard R) from continuous_subtype_val.fst) cf
  have eq : F ∘ standard R =
      Prod.map id (Units.embedProduct R) ∘ (similitudes R).subtype := by
    funext g
    change (standard R g,multiplierEntry (standard R g),
      MulOpposite.op (multiplierEntry (standard R g)⁻¹)) = _
    rw [multiplier_read,← map_inv,multiplier_read,map_inv]
    rfl
  rw [eq]
  exact (IsInducing.id.prodMap Units.isEmbedding_embedProduct.isInducing).comp IsInducing.subtypeVal

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

def atSymLevel {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : FinitePart ℚ →* Module.End ℂ M) (n : ℕ) (z : M) : Prop :=
  ∀ (g : Galois) (t : FinitePart ℚ), forgetFinite t = act A b g →
    stageAction A b n g = 1 → π t z = z

theorem sym_exhaustive {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : FinitePart ℚ →* Module.End ℂ M) (z : M) (hz : z ∈ smooth π) :
    ∃ n, atSymLevel A b π n z := by
  obtain ⟨K,op,fix⟩ := hz
  obtain ⟨W,ow,e⟩ := (standard_inducing (R := 𝔸ᶠ[ℚ])).isOpen_iff.mp op
  have one : 1 ∈ W := by
    have h : (1:FinitePart ℚ) ∈ forgetFinite ⁻¹' W := by rw [e]; exact K.one_mem
    exact (map_one forgetFinite) ▸ (show forgetFinite 1 ∈ W from h)
  obtain ⟨n,hn⟩ := stage_in_set A b W ow one
  refine ⟨n,fun g t same hit => fix t ?_⟩
  change t ∈ (K : Set (FinitePart ℚ))
  rw [← e]
  exact (show forgetFinite t ∈ W by rw [same]; exact hn g hit)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck

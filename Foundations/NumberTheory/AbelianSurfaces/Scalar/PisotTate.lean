/- Ravel Project, various models
Pisot irreducibility as a criterion on the original Tate action.
Only the incidence matrix and its one-entry increment are required.
Membership is in the span of actual matrices at the p² frame stabilizer. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalSpan
import Foundations.Substitutions.Dynamics.PisotTrapSpec
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

theorem principal_pisot (T : Four ℤ) (β : ℝ)
    (pisot : PisotSpec.IsPisotPoly T.charpoly β) (det : T.det ≠ 0)
    {x y : Index → ℚ} (nx : x ≠ 0) (ny : y ≠ 0) :
    uniformFrames A b ↔
      T.map (Int.castRingHom ℚ_[p]) ∈ spinSpan A b (principalFrame A b) ∧
      (vecMulVec x y).map (algebraMap ℚ ℚ_[p]) ∈ spinSpan A b (principalFrame A b) := by
  rw [uniform_iff_principal]
  constructor
  · intro h; rw [h]; exact ⟨Submodule.mem_top,Submodule.mem_top⟩
  rw [← action_span]
  rintro ⟨hm,hr⟩
  rw [PisotAction.pisot_generates _ T β pisot det hm nx ny hr]
  rfl

def placedIncidence (σ : PisotSpec.Subst 4) (e : Fin 4 ≃ Index) : Four ℤ :=
  Matrix.reindex e e σ.mat

theorem paired_incidence_iff (σ : PisotSpec.Subst 4) (hσ : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let T := placedIncidence σ e
    let S := spinSpan A b (principalFrame A b)
    uniformFrames A b ↔ T.map (Int.castRingHom ℚ_[p]) ∈ S ∧
      (T + Matrix.single i j 1).map (Int.castRingHom ℚ_[p]) ∈ S := by
  intro T S
  obtain ⟨det,β,h⟩ := hσ
  have he : PisotSpec.IsPisotPoly T.charpoly β := by
    unfold T placedIncidence; rwa [charpoly_reindex]
  have hd : T.det ≠ 0 := by unfold T placedIncidence; rwa [det_reindex_self]
  have nz (k : Index) : (Pi.single k (1 : ℚ) : Index → ℚ) ≠ 0 :=
    fun eq => one_ne_zero (α := ℚ) (by simpa using congrFun eq k)
  rw [principal_pisot A b T β he hd (nz i) (nz j),← single_eq_single_vecMulVec_single]
  have m : (T + Matrix.single i j 1).map (Int.castRingHom ℚ_[p]) =
      T.map (Int.castRingHom ℚ_[p]) + Matrix.single i j 1 := by
    change (Int.castRingHom ℚ_[p]).mapMatrix _ = _
    rw [map_add]; congr 1; ext a b; simp [Matrix.single_apply,apply_ite]
  rw [m]
  have a : (Matrix.single i j (1 : ℚ)).map (algebraMap ℚ ℚ_[p]) = Matrix.single i j 1 := by simp
  rw [a]
  exact ⟨fun ⟨x,y⟩ => ⟨x,S.add_mem x y⟩,fun ⟨x,y⟩ => ⟨x,by
    simpa only [add_sub_cancel_left] using S.sub_mem y x⟩⟩

theorem absolute_from_frame (h : uniformFrames A b) (H : Subgroup Galois) [H.FiniteIndex]
    {E : Type} [Field E] (emb : ℚ_[p] →+* E) :
    Representation.IsIrreducible
      (underlying ((extend (matrixAction b (action A)) emb).comp H.subtype)) := by
  obtain ⟨a,ha⟩ := h H inferInstance
  let R := underlying ((extend (matrixAction b (action A)) emb).comp H.subtype)
  have ne : (⊥ : Subrepresentation R) ≠ ⊤ := by
    intro e
    have h : (⊥ : Submodule E (Index → E)) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top h
  refine { toNontrivial := ⟨⊥,⊤,ne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  have all := invariant_space A b H emb a ha W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx)
  exact all.imp (fun e => Subrepresentation.toSubmodule_injective e)
    (fun e => Subrepresentation.toSubmodule_injective e)

theorem uniform_of_absolute
    (irr : Representation.IsIrreducible (underlying
      ((extend (matrixAction b (action A)) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))).comp
        (principalFrame A b).subtype))) : uniformFrames A b := by
  let E := AlgebraicClosure ℚ_[p]
  let φ := algebraMap ℚ_[p] E
  let R := (extend (matrixAction b (action A)) φ).comp (principalFrame A b).subtype
  have simple : IsSimpleModule (MonoidAlgebra E (principalFrame A b)) (Space R) :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp irr
  have fd : FiniteDimensional E (Space R) := (underlying R).asModuleEquiv.finiteDimensional
  have scalar : ScalarEnd R := by
    intro T
    obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed E
      (A := MonoidAlgebra E (principalFrame A b)) (V := Space R)).2 T
    exact ⟨c,fun _ => rfl⟩
  obtain ⟨a,ha⟩ := select_from_ends R scalar
  let V := fun i => matrixAction b (action A) (a i)
  have nz : (gram V).det ≠ 0 := by
    intro zero
    have eq : gram (R ∘ a) = φ.mapMatrix (gram V) := by
      ext i j
      change ((V j).map φ * (V i).map φ).trace = φ ((V j * V i).trace)
      rw [← Matrix.map_mul,AddMonoidHom.map_trace]
    apply ha
    rw [eq,← RingHom.map_det,zero,map_zero]
  apply (uniform_iff_principal A b).mpr
  apply top_unique
  intro M _
  obtain ⟨c,rfl⟩ := (full V rfl nz).2 M
  change (∑ i, c i • V i) ∈ _
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i,rfl⟩)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Finite Galois diagrams on actual geometric points, before any rank
or polarization input. Realization of a compatible orbit by one
absolute Galois element uses compactness, not independent lifts. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateContinuity
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlaceSystem
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} {I : Type} [Finite I] (x : I → Integral A p)

local instance absoluteGalois : IsGalois ℚ Closure := by
  have alg : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure ℚ Closure := ⟨inferInstance,alg⟩
  exact (isGalois_iff ..).mpr ⟨inferInstance,inferInstance⟩

def snapshot (n : ℕ) (g : Galois) (i : I) : Points A := action A g ((x i).val n)

theorem local_snapshot (n : ℕ) (g : Galois) :
    ∀ᶠ h in 𝓝 g, snapshot A x n h = snapshot A x n g := by
  have e : ∀ᶠ h in 𝓝 g, ∀ i, snapshot A x n h i = snapshot A x n g i :=
    eventually_all.mpr fun i => point_orbit A g _
  exact e.mono fun _ he => funext he

abbrev Stage (n : ℕ) := ↥(Set.range (snapshot A x n))

instance stageFinite (n : ℕ) : Finite (Stage A x n) := by
  let : TopologicalSpace (I → Points A) := ⊥
  let : DiscreteTopology (I → Points A) := ⟨rfl⟩
  have c : Continuous (snapshot A x n) := continuous_iff_continuousAt.mpr fun g =>
    continuousAt_const.congr ((local_snapshot A x n g).mono fun _ h => h.symm)
  exact (isCompact_range c).finite_of_discrete

omit [Finite I] in
theorem snapshot_mul (n : ℕ) (g h : Galois) (i : I) :
    snapshot A x n (g*h) i = action A g (snapshot A x n h i) := by
  unfold snapshot
  rw [map_mul]
  rfl

def stageMove (n : ℕ) (g : Galois) (y : Stage A x n) : Stage A x n :=
  ⟨fun i => action A g (y.val i),by
    obtain ⟨h,hh⟩ := y.property
    exact ⟨g*h,funext fun i => by rw [snapshot_mul,hh]⟩⟩

def stageAction (n : ℕ) : Galois →* Equiv.Perm (Stage A x n) where
  toFun g := {
    toFun := stageMove A x n g
    invFun := stageMove A x n g⁻¹
    left_inv := by
      intro y; apply Subtype.ext; funext i
      change (action A g⁻¹ * action A g) (y.val i) = _
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
    right_inv := by
      intro y; apply Subtype.ext; funext i
      change (action A g * action A g⁻¹) (y.val i) = _
      rw [← map_mul,mul_inv_cancel,map_one]; rfl }
  map_one' := by
    apply Equiv.ext; intro y; apply Subtype.ext; funext i
    change action A 1 (y.val i) = y.val i
    rw [map_one]; rfl
  map_mul' := by
    intro g h
    apply Equiv.ext; intro y; apply Subtype.ext; funext i
    change action A (g*h) (y.val i) = action A g (action A h (y.val i))
    rw [map_mul]; rfl

omit [Finite I] in
theorem snapshot_down (n : ℕ) (g : Galois) (i : I) :
    p • snapshot A x (n+1) g i = snapshot A x n g i := by
  unfold snapshot
  rw [← map_nsmul,(x i).property.2]

def down (n : ℕ) (y : Stage A x (n+1)) : Stage A x n :=
  ⟨fun i => p • y.val i,by
    obtain ⟨g,hg⟩ := y.property
    exact ⟨g,funext fun i => by rw [← hg,snapshot_down]⟩⟩

omit [Finite I] in
theorem onto_down (n : ℕ) : Function.Surjective (down A x n) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨⟨_,g,rfl⟩,Subtype.ext (funext (snapshot_down A x n g))⟩

omit [Finite I] in
theorem equivariant_down (n : ℕ) (g : Galois) (y : Stage A x (n+1)) :
    down A x n (stageAction A x (n+1) g y) = stageAction A x n g (down A x n y) :=
  Subtype.ext (funext fun i => (map_nsmul (action A g) p (y.val i)).symm)

omit [Finite I] in
theorem frobenius_square {F : Type} [Field F] [NumberField F] (v : Place F)
    (n : ℕ) (y : Stage A x (n+1)) :
    down A x n (stageAction A x (n+1) (chosenFrob F v) y) =
      stageAction A x n (chosenFrob F v) (down A x n y) :=
  equivariant_down A x n _ y

theorem realize_orbit (y : ∀ n, Stage A x n)
    (coherent : ∀ n, down A x n (y (n+1)) = y n) :
    ∃ g : Galois, ∀ n, snapshot A x n g = (y n).val := by
  let s (n : ℕ) := {g : Galois | snapshot A x n g = (y n).val}
  have closed (n) : IsClosed (s n) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro g hg
    filter_upwards [local_snapshot A x n g] with h hh
    exact fun he => hg (hh.symm.trans he)
  have dec : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n g hg
    change snapshot A x (n+1) g = _ at hg
    change snapshot A x n g = _
    rw [← coherent n]
    exact funext fun i => by
      change snapshot A x n g i = p • (y (n+1)).val i
      rw [← hg,snapshot_down]
  have inhabited (n) : (s n).Nonempty := (y n).property
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s (fun n => dec (Nat.le_succ n)) inhabited (closed 0).isCompact closed
  exact ⟨g,Set.mem_iInter.mp hg⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

/- Ravel Project, various models
Transfer the number field topology to the matrix similitude group. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdeleTopology
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSections
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open Matrix Betti NumberField Topology
open scoped NumberField.AdeleRing
noncomputable section

theorem units_countable (M : Type) [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
theorem group_t2 [T2Space R] : T2Space (GSp R) := by
  have : T2Space (Four R) := inferInstanceAs (T2Space (Index → Index → R))
  exact inferInstanceAs (T2Space ↥(similitudes R : Set ((Four R)ˣ × Rˣ)))

omit [IsTopologicalRing R] in
theorem group_countable [SecondCountableTopology R] : SecondCountableTopology (GSp R) := by
  have : SecondCountableTopology (Four R) :=
    inferInstanceAs (SecondCountableTopology (Index → Index → R))
  have := units_countable (Four R)
  have := units_countable R
  exact TopologicalSpace.Subtype.secondCountableTopology (similitudes R : Set ((Four R)ˣ × Rˣ))

theorem group_compact [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (GSp R) := by
  have : T2Space (Four R) := inferInstanceAs (T2Space (Index → Index → R))
  have : LocallyCompactSpace (Four R) := inferInstanceAs (LocallyCompactSpace (Index → Index → R))
  have : LocallyCompactSpace (Four R)ˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : LocallyCompactSpace Rˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have c : Continuous (fun g : (Four R)ˣ × Rˣ => g.1.val) := Units.continuous_val.comp continuous_fst
  have t : Continuous (fun g : (Four R)ˣ × Rˣ => g.1.valᵀ) := by
    apply continuous_matrix; intro i j; exact c.matrix_elem j i
  have r : Continuous (fun g : (Four R)ˣ × Rˣ => g.2.val • Matrix.J (Fin 2) R) :=
    (Units.continuous_val.comp continuous_snd).smul continuous_const
  have closed : IsClosed (similitudes R : Set ((Four R)ˣ × Rˣ)) :=
    isClosed_eq ((t.matrix_mul continuous_const).matrix_mul c) r
  exact closed.isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (F : Type) [Field F] [NumberField F]
theorem global_t2 : T2Space (Global F) := by
  have := infinite_t2 F
  have := finite_t2 F
  have := group_t2 (InfiniteAdeleRing F)
  have := group_t2 𝔸ᶠ[F]
  exact inferInstanceAs (T2Space (Arch F × FinitePart F))

theorem global_countable : SecondCountableTopology (Global F) := by
  have := infinite_countable F
  have := finite_countable F
  have := group_countable (InfiniteAdeleRing F)
  have := group_countable 𝔸ᶠ[F]
  exact inferInstanceAs (SecondCountableTopology (Arch F × FinitePart F))

theorem global_compact : LocallyCompactSpace (Global F) := by
  have := infinite_t2 F
  have := finite_t2 F
  have := finite_lc F
  have := group_compact (InfiniteAdeleRing F)
  have := group_compact 𝔸ᶠ[F]
  exact inferInstanceAs (LocallyCompactSpace (Arch F × FinitePart F))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Places

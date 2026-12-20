import Implementation.Substitutions.SourceReturnRegular
import Implementation.Substitutions.SourceTranslatedContactTail

/-! Source-backed arithmetic shift bijections on an invariant dense base
domain. The maps are fixed by their actual shifted ancestor histories before
equal finite covering degree is used to prove surjectivity. Identification
with translation of the decoded physical tiling is a separate theorem. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions
open Foundations.Substitutions.ComponentActions.CoverFibreTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def sourceArithmeticSheetMap (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) :
    Fibre (sourceTiling p) z → Fibre (sourceTiling p) (z+pγ p shift) :=
  sourceShiftedContact p z (sourceReturnRegular_base p good) good.1 shift (good.2 shift)

theorem sourceArithmeticSheetMap_tail (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) (r : Fibre (sourceTiling p) z) :
    ∃ N : ℕ, ∀ n≥N,
      (backwardContact (sourceTiling p) (z+pγ p shift) (good.2 shift)
        (sourceArithmeticSheetMap p z good shift r) n).val=
        sourceShiftedAncestor p z (sourceReturnRegular_base p good) r shift n :=
  sourceShiftedContact_tail p z (sourceReturnRegular_base p good) good.1 shift (good.2 shift) r

theorem sourceArithmeticSheetMap_bijective (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) :
    Function.Bijective (sourceArithmeticSheetMap p z good shift) := by
  letI : Fintype (Fibre (sourceTiling p) z) := ((sourceTiling p).cov_finite z).fintype
  letI : Fintype (Fibre (sourceTiling p) (z+pγ p shift)) :=
    ((sourceTiling p).cov_finite (z+pγ p shift)).fintype
  have count (x : PT p) [Fintype (Fibre (sourceTiling p) x)] :
      Fintype.card (Fibre (sourceTiling p) x)=(sourceTiling p).degree x := by
    change Fintype.card ((sourceTiling p).cov x)=((sourceTiling p).cov x).ncard
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have sourceOff : z∈(sourceTiling p).Off := by
    simpa [backPoint] using ((sourceReturnRegular_base p good) 0).2 0
  have targetOff : z+pγ p shift∈(sourceTiling p).Off := by
    simpa [backPoint] using (good.2 shift 0).2 0
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨sourceShiftedContact_injective p z (sourceReturnRegular_base p good) good.1 shift (good.2 shift),
    by rw [count,count]; exact (sourceTiling p).degree_eq_of_off _ _ sourceOff targetOff⟩

noncomputable def sourceArithmeticSheetEquiv (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) :
    Fibre (sourceTiling p) z ≃ Fibre (sourceTiling p) (z+pγ p shift) :=
  Equiv.ofBijective (sourceArithmeticSheetMap p z good shift)
    (sourceArithmeticSheetMap_bijective p z good shift)

noncomputable def sourceArithmeticSheetLinearTransport {R : Type*} [CommRing R]
    (p : SourceData) (z : PT p) (good : z∈sourceReturnRegular p) (shift : PQ p) :
    (Fibre (sourceTiling p) z →₀ R) ≃ₗ[R] (Fibre (sourceTiling p) (z+pγ p shift) →₀ R) :=
  Finsupp.domLCongr (sourceArithmeticSheetEquiv p z good shift)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

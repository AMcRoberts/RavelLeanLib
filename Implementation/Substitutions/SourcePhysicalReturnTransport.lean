import Implementation.Substitutions.SourceArithmeticSheetTransport
import Foundations.Substitutions.Geometry.HistoryPhysicalAlignment

/-! The source-backed arithmetic sheet map is the actual physical
translation of the decoded source tiling. This identifies its dynamics,
rather than naming an abstract fibre permutation a physical return. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.CoverFibreTransport
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization
open Foundations.Substitutions.Geometry.HistoryPhysicalAlignment
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.WordSubstitution.FiniteWordOwner

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sourceArithmeticSheetMap_physical (p : SourceData) (z : PT p)
    (good : z∈sourceReturnRegular p) (shift : PQ p) (r : Fibre (sourceTiling p) z) :
    sourceContactPhysicalTiling p (z+pγ p shift) (good.2 shift)
        (sourceReturnRegular_translate p good shift).1 (sourceArithmeticSheetMap p z good shift r)=
      physicalTranslate (-(pv p shift))
        (sourceContactPhysicalTiling p z (sourceReturnRegular_base p good) good.1 r) := by
  let s := sourceArithmeticSheetMap p z good shift r
  let H := sourceContactCofinalHistory p z (sourceReturnRegular_base p good) good.1 r
  let K := sourceContactCofinalHistory p (z+pγ p shift) (good.2 shift)
    (sourceReturnRegular_translate p good shift).1 s
  obtain ⟨N,tail⟩ := sourceArithmeticSheetMap_tail p z good shift r
  change realizeHistoryPhysical K p.perronData.omega_dual p.perronData.omega_dual_pos (-(pv p s.val.1))=
    physicalTranslate (-(pv p shift))
      (realizeHistoryPhysical H p.perronData.omega_dual p.perronData.omega_dual_pos (-(pv p r.val.1)))
  apply physical_translation_of_common_ancestors K H p.perronData.omega_dual
    p.perronData.omega_dual_pos _ _ _ N
  · intro n hn
    have labels := congrArg Prod.snd (tail n hn)
    change (backwardContact (sourceTiling p) (z+pγ p shift) (good.2 shift) s n).val.2=
      (backwardContact (sourceTiling p) z (sourceReturnRegular_base p good) r n).val.2 at labels
    change ((sourceBackwardHistory p (z+pγ p shift) (good.2 shift) s).level n).full=
      ((sourceBackwardHistory p z (sourceReturnRegular_base p good) r).level n).full
    rw [sourceBackwardHistory_full,sourceBackwardHistory_full,labels]
  · intro n hn
    have oldHeight := (source_ancestor_height_equations p z (sourceReturnRegular_base p good) r n).1
    have newHeight := (source_ancestor_height_equations p (z+pγ p shift) (good.2 shift) s n).1
    rw [source_word_value] at oldHeight newHeight
    have shifted := congrArg (fun c : PQ p × Fin p.N => pv p c.1) (tail n hn)
    change pv p (backwardContact (sourceTiling p) (z+pγ p shift) (good.2 shift) s n).val.1=
      pv p ((backwardContact (sourceTiling p) z (sourceReturnRegular_base p good) r n).val.1+
        backShift (sourceTiling p) shift n) at shifted
    rw [map_add] at shifted
    have inverseHeight := backShift_height (sourceTiling p) shift n
    change p.perronData.lam^n*pv p (backShift (sourceTiling p) shift n)=pv p shift at inverseHeight
    rw [p.lam_eq] at inverseHeight
    have total := congrArg (fun x : ℝ => p.domain.β^n*x) shifted
    rw [mul_add,inverseHeight] at total
    change -(pv p s.val.1)-mass p.perronData.omega_dual (K.toHistory.level n).pre=
      -(pv p r.val.1)-mass p.perronData.omega_dual (H.toHistory.level n).pre+(-(pv p shift))
    change p.domain.β^n*pv p (backwardContact (sourceTiling p) z (sourceReturnRegular_base p good) r n).val.1=
      pv p r.val.1+mass p.perronData.omega_dual (H.toHistory.level n).pre at oldHeight
    change p.domain.β^n*pv p (backwardContact (sourceTiling p) (z+pγ p shift) (good.2 shift) s n).val.1=
      pv p s.val.1+mass p.perronData.omega_dual (K.toHistory.level n).pre at newHeight
    linarith [oldHeight,newHeight,total]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

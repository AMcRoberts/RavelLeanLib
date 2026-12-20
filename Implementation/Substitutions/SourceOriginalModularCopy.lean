import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.Substitutions.Dynamics.OriginalModularCopy

/-!
# Original irreducibility excludes an independently certified whole copy

The columns are original integer history memory, supplied by finite actual
path/combination certificates. Their rational independence is checked before
reducing the INTRINSIC history coordinates. No NC-to-copy existence assertion
is hidden here, and no modular ambient-lattice saturation is assumed.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics

theorem source_modular_history_copy_forces_original_reducibility (p : SourceData)
    (region : Set (SourcePairReturn.State p)) {r : ℕ}
    (H : Matrix (Fin p.N) (Fin r) ℤ)
    (historyLeft : Matrix (Fin r) (Fin p.N) ℚ)
    (independent : historyLeft * H.map (Int.castRingHom ℚ) = 1)
    (actual : ∀ j, (fun a => H a j) ∈ sourceHistoryCarrier p region)
    {F : Type*} [Field F]
    (J : Matrix (Fin r) (Fin p.rel.length) F)
    (copyLeft : Matrix (Fin p.rel.length) (Fin r) F)
    (copy_checked : copyLeft * J = 1) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  intro irreducible
  have hd := OriginalModularCopy.copy_dimension_le J copyLeft copy_checked
  have hr : 0 < r := lt_of_lt_of_le p.pos hd
  let j : Fin r := ⟨0,hr⟩
  have hz : (fun a => H a j) = 0 := by
    have member := actual j
    rw [sourceHistoryCarrier_eq_bot_of_irreducible p irreducible region,
      AddSubgroup.mem_bot] at member
    exact member
  have column : (H.map (Int.castRingHom ℚ)).mulVec (Pi.single j 1) = 0 := by
    rw [Matrix.mulVec_single_one]
    ext a
    have ha : H a j = 0 := congrFun hz a
    simp [ha]
  have back := congrArg historyLeft.mulVec column
  rw [Matrix.mulVec_mulVec,independent,Matrix.one_mulVec,Matrix.mulVec_zero] at back
  have impossible := congrFun back j
  simp at impossible

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

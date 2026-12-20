import Implementation.Substitutions.SourceContactCofinality

/-! A dense arithmetic-translation-invariant domain for the physical
contact decoder. Every arithmetic translate has genuine two-sided regular
histories; this is derived once for all SourceData, not supplied per return. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.CoverFibreTransport Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sourceReturnRegular (p : SourceData) : Set (PT p) :=
  {z | z∉Set.range (sourceArithmeticEmbedding p) ∧
    ∀ q : PQ p, TwoSidedRegular (sourceTiling p) (z+pγ p q)}

theorem sourceReturnRegular_dense (p : SourceData) : Dense (sourceReturnRegular p) := by
  let A : Set (PT p) := {z | z∉Set.range (sourceArithmeticEmbedding p)}
  let D : Set (PT p) := ⋂ q : PQ p,
    (fun z => z+pγ p q) ⁻¹' {z | TwoSidedRegular (sourceTiling p) z}
  have ga : IsGδ A := by
    have same : A=⋂ q : QCoordinateState p.rel.length,
        ({sourceArithmeticEmbedding p q}ᶜ : Set (PT p)) := by
      ext z
      simp [A,eq_comm]
    rw [same]
    exact IsGδ.iInter_of_isOpen fun q => isClosed_singleton.isOpen_compl
  have da : Dense A := (source_contact_decoder_base_dense p).mono (fun _ h => h.2)
  have gd (q : PQ p) : IsGδ ((fun z => z+pγ p q) ⁻¹' {z | TwoSidedRegular (sourceTiling p) z}) :=
    (twoSidedRegular_isGδ (sourceTiling p)).preimage (continuous_id.add continuous_const)
  have dd (q : PQ p) : Dense ((fun z => z+pγ p q) ⁻¹' {z | TwoSidedRegular (sourceTiling p) z}) :=
    (twoSidedRegular_dense (sourceTiling p)).preimage (Homeomorph.addRight (pγ p q)).isOpenMap
  have same : sourceReturnRegular p=A∩D := by
    ext z
    simp [sourceReturnRegular,A,D]
  rw [same]
  exact Dense.inter_of_Gδ ga (IsGδ.iInter gd) da (dense_iInter_of_Gδ gd dd)

theorem sourceReturnRegular_base (p : SourceData) {z : PT p} (good : z∈sourceReturnRegular p) :
    TwoSidedRegular (sourceTiling p) z := by simpa using good.2 0

theorem sourceReturnRegular_translate (p : SourceData) {z : PT p}
    (good : z∈sourceReturnRegular p) (shift : PQ p) : z+pγ p shift∈sourceReturnRegular p := by
  constructor
  · rintro ⟨q,equal⟩
    apply good.1
    refine ⟨q-shift.val,?_⟩
    rw [map_sub,equal]
    change z+pγ p shift-pγ p shift=z
    abel
  · intro q
    have regular := good.2 (shift+q)
    simpa only [map_add,add_assoc] using regular

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

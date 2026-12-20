import Implementation.Substitutions.SourceTranslatedAncestors
import Foundations.WordSubstitution.FiniteWordOwner

/-! A source occurrence whose child really owns the physical point is
the selected parent step. Positivity of the ORIGINAL finite source word
proves uniqueness; no disjointness of different Rauzy tiles is assumed. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.WordSubstitution.FiniteWordOwner
open Foundations.FiniteAdelicCarrier.Executable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem source_step_owner_unique (p : SourceData) (s t : PrefixSuffixStep (Fin p.N))
    (validS : s.Valid p.sigma) (validT : t.Valid p.sigma) (parent : s.parent=t.parent)
    (x : ℝ)
    (first : mass p.perronData.omega_dual s.pre≤x ∧
      x < mass p.perronData.omega_dual s.pre+p.perronData.omega_dual s.letter)
    (second : mass p.perronData.omega_dual t.pre≤x ∧
      x < mass p.perronData.omega_dual t.pre+p.perronData.omega_dual t.letter) : s=t := by
  have wordS : p.sigma s.parent=s.pre++s.letter::s.suffix := by simpa [PrefixSuffixStep.Valid] using validS
  have wordT : p.sigma s.parent=t.pre++t.letter::t.suffix := by
    rw [parent]
    simpa [PrefixSuffixStep.Valid] using validT
  obtain ⟨pre,letter,suffix⟩ := decomposition_owner_unique p.perronData.omega_dual
    p.perronData.omega_dual_pos _ _ _ _ _ _ _ wordS wordT x first second
  cases s
  cases t
  simp_all

theorem source_pv_digit_mass (p : SourceData) (i : pE p) :
    pv p (pdq p i)=mass p.perronData.omega_dual ((pL p).get i).pre := source_word_value p _

theorem source_admissible_parent_get (p : SourceData) (r : PQ p × Fin p.N)
    (present : r∈(sourceTiling p).Gam) (e : pE p) (parent : pparent p e=r.2)
    (box : 0≤pv p (pA p r.1-pdq p e) ∧
      pv p (pA p r.1-pdq p e)<p.perronData.omega_dual (pletter p e)) :
    (pL p).get ((sourceTiling p).pe r present)=(pL p).get e := by
  let selected := (sourceTiling p).pe r present
  have spec := (sourceTiling p).pe_spec r present
  have value (i : pE p) : pv p (pA p r.1-pdq p i)=
      p.perronData.lam*pv p r.1-mass p.perronData.omega_dual ((pL p).get i).pre := by
    change (sourceTiling p).v ((sourceTiling p).A r.1-(sourceTiling p).dq i)=_
    rw [map_sub,(sourceTiling p).A_v]
    change p.perronData.lam*pv p r.1-pv p (pdq p i)=_
    rw [source_pv_digit_mass]
  have selectedBox : 0≤pv p (pA p r.1-pdq p selected) ∧
      pv p (pA p r.1-pdq p selected)<p.perronData.omega_dual (pletter p selected) := spec.2
  rw [value selected] at selectedBox
  rw [value e] at box
  apply source_step_owner_unique p _ _
    (mem_substitutionSteps_valid _ _ (List.get_mem _ _))
    (mem_substitutionSteps_valid _ _ (List.get_mem _ _))
    (spec.1.trans parent.symm) (p.perronData.lam*pv p r.1)
  · change mass p.perronData.omega_dual ((pL p).get selected).pre ≤ p.perronData.lam*pv p r.1 ∧
      p.perronData.lam*pv p r.1 < mass p.perronData.omega_dual ((pL p).get selected).pre+
        p.perronData.omega_dual (pletter p selected)
    constructor <;> linarith [selectedBox.1,selectedBox.2]
  · change mass p.perronData.omega_dual ((pL p).get e).pre ≤ p.perronData.lam*pv p r.1 ∧
      p.perronData.lam*pv p r.1 < mass p.perronData.omega_dual ((pL p).get e).pre+
        p.perronData.omega_dual (pletter p e)
    constructor <;> linarith [box.1,box.2]

theorem source_pmap_of_admissible_edge (p : SourceData) (r : PQ p × Fin p.N)
    (present : r∈(sourceTiling p).Gam) (e : pE p) (parent : pparent p e=r.2)
    (box : 0≤pv p (pA p r.1-pdq p e) ∧
      pv p (pA p r.1-pdq p e)<p.perronData.omega_dual (pletter p e)) :
    (sourceTiling p).pmap r=(pA p r.1-pdq p e,pletter p e) := by
  have same := source_admissible_parent_get p r present e parent box
  apply Prod.ext
  · rw [(sourceTiling p).pmap_fst r present]
    change pA p r.1-pdq p ((sourceTiling p).pe r present)=pA p r.1-pdq p e
    congr 1
    apply Subtype.ext
    change digitQ p ((pL p).get ((sourceTiling p).pe r present))=digitQ p ((pL p).get e)
    rw [same]
  · rw [(sourceTiling p).pmap_snd r present]
    exact congrArg PrefixSuffixStep.letter same

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

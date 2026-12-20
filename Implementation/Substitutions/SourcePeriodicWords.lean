import Implementation.Substitutions.SourcePeriodicOriginalLift

/-! Literal pointed source words on the derived periodic contact core.
All ordered prefixes and suffixes are retained. No arbitrary digit cycle
is substituted for a legal occurrence in the original substitution. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable

theorem source_integer_weight_power (p : SourceData) (n : ℕ) (D : Fin p.N → ℤ) :
    ((sourceBetaIntegerLinear p)^n) (sourceIntegerWeightLinear p D)=
      sourceIntegerWeightLinear p (((incidenceMatrixInt p.sigma)^n).mulVec D) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,source_integer_weight_transport,
      Matrix.mulVec_mulVec,← pow_succ']

/-- Exact ordered expansion of an ACTUAL contact orbit. The prefix charge
is proved alongside the full word; it is not supplied by a cycle model. -/
theorem source_contact_literal_word (p : SourceData) (z : PT p)
    (r : PQ p × Fin p.N) (present : r∈(sourceTiling p).cov z) (n : ℕ) :
    ∃ pre post : List (Fin p.N),
      Foundations.WordSubstitution.substituteIterate p.sigma n r.2 =
        pre ++ [((sourceTiling p).pmap^[n] r).2] ++ post ∧
      ((sourceTiling p).pmap^[n] r).1.val =
        ((sourceBetaIntegerLinear p)^n) r.1.val-
          sourceIntegerWeightLinear p (wordVector pre) := by
  induction n with
  | zero =>
    refine ⟨[],[],by simp,?_⟩
    change r.1.val=r.1.val-sourceIntegerWeightLinear p 0
    simp
  | succ n ih =>
    obtain ⟨pre,post,full,charge⟩ := ih
    let current := (sourceTiling p).pmap^[n] r
    have cpresent := (sourceTiling p).pmap_iter_mem_cov z n r present
    let edge := (sourceTiling p).pe current cpresent.1
    let e := (pL p).get edge
    have actual : e.Valid p.sigma :=
      mem_substitutionSteps_valid _ _ (List.get_mem _ _)
    have parent : e.parent=current.2 := (sourceTiling p).pe_spec current cpresent.1 |>.1
    have next : ((sourceTiling p).pmap current).2=e.letter :=
      (sourceTiling p).pmap_snd current cpresent.1
    have localWord : p.sigma current.2=e.pre ++ [e.letter] ++ e.suffix := by
      simpa only [PrefixSuffixStep.Valid,parent] using actual
    refine ⟨Foundations.WordSubstitution.substituteWord p.sigma pre ++ e.pre,
      e.suffix ++ Foundations.WordSubstitution.substituteWord p.sigma post,?_,?_⟩
    · rw [Foundations.WordSubstitution.substituteIterate_succ,full,
        Foundations.WordSubstitution.substituteWord_append,
        Foundations.WordSubstitution.substituteWord_append]
      change Foundations.WordSubstitution.substituteWord p.sigma pre ++
        (p.sigma current.2 ++ []) ++ Foundations.WordSubstitution.substituteWord p.sigma post = _
      rw [localWord,Function.iterate_succ_apply',next]
      simp only [List.append_nil,List.append_assoc]
    · have update := congrArg (fun q : PQ p => q.val)
        ((sourceTiling p).pmap_fst current cpresent.1)
      change ((sourceTiling p).pmap current).1.val=
        sourceBetaIntegerLinear p current.1.val-SourcePairReturn.wordQ p e.pre at update
      rw [← sourceOriginalWeight_word] at update
      have prefixCharge : sourceIntegerWeightLinear p
          (wordVector (Foundations.WordSubstitution.substituteWord p.sigma pre ++ e.pre))=
          sourceBetaIntegerLinear p (sourceIntegerWeightLinear p (wordVector pre))+
            sourceIntegerWeightLinear p (wordVector e.pre) := by
        rw [wordVector_append,map_add,wordVector_substituteWord,
          ← source_integer_weight_transport]
      rw [Function.iterate_succ_apply']
      change ((sourceTiling p).pmap current).1.val=_
      rw [update]
      change current.1.val=_ at charge
      rw [charge,prefixCharge,map_sub,pow_succ',Module.End.mul_apply]
      abel

/-- A periodic contact supplies an ORIGINAL literal self-occurrence and
its full integer cycle equation, in the hypothesized one-factor case. -/
theorem periodic_source_original_word (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (z : PT p) (r : PQ p × Fin p.N) (present : r∈(sourceTiling p).cov z)
    (period : ℕ) (positive : 0<period) (periodic : (sourceTiling p).pmap^[period] r=r) :
    ∃ (D : Fin p.N → ℤ) (pre post : List (Fin p.N)),
      sourceOriginalWeight p D=r.1.val ∧
      Foundations.WordSubstitution.substituteIterate p.sigma period r.2 = pre ++ [r.2] ++ post ∧
      wordVector pre=((incidenceMatrixInt p.sigma)^period).mulVec D-D := by
  obtain ⟨D,lift⟩ := periodic_source_contact_has_original_integer_lift p z r present period positive periodic
  obtain ⟨pre,post,full,charge⟩ := source_contact_literal_word p z r present period
  rw [periodic] at full charge
  refine ⟨D,pre,post,lift,full,?_⟩
  change sourceIntegerWeightLinear p D=r.1.val at lift
  have exactLift : ((incidenceMatrixInt p.sigma)^period).mulVec D-wordVector pre=D := by
    apply source_integer_weight_injective_of_irreducible p irreducible
    rw [map_sub,← source_integer_weight_power,lift]
    exact charge.symm
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp exactLift).symm

/-- Multiplicity forces TWO literal periodic source occurrences over one
actual common covering point, with exact ORIGINAL integer prefix equations.
This strengthens the earlier contact-coordinate reduction, not its scope. -/
theorem multiple_source_has_periodic_original_words (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (multiple : 1<pmult p) :
    ∃ z : PT p, z∈(sourceTiling p).Off ∧
      ∃ r∈(sourceTiling p).cov z, ∃ s∈(sourceTiling p).cov z,
        r≠s ∧ ∃ period : ℕ, 0<period ∧
          (sourceTiling p).pmap^[period] r=r ∧ (sourceTiling p).pmap^[period] s=s ∧
          ∃ (D E : Fin p.N → ℤ) (pre post pre' post' : List (Fin p.N)),
            sourceOriginalWeight p D=r.1.val ∧ sourceOriginalWeight p E=s.1.val ∧
            Foundations.WordSubstitution.substituteIterate p.sigma period r.2=pre ++ [r.2] ++ post ∧
            Foundations.WordSubstitution.substituteIterate p.sigma period s.2=pre' ++ [s.2] ++ post' ∧
            wordVector pre=((incidenceMatrixInt p.sigma)^period).mulVec D-D ∧
            wordVector pre'=((incidenceMatrixInt p.sigma)^period).mulVec E-E := by
  obtain ⟨z,off,r,hr,s,hs,distinct,period,positive,rperiod,speriod⟩ :=
    multiple_source_has_periodic_contacts p multiple
  obtain ⟨D,pre,post,lift,full,charge⟩ :=
    periodic_source_original_word p irreducible z r hr period positive rperiod
  obtain ⟨E,pre',post',lift',full',charge'⟩ :=
    periodic_source_original_word p irreducible z s hs period positive speriod
  exact ⟨z,off,r,hr,s,hs,distinct,period,positive,rperiod,speriod,
    D,E,pre,post,pre',post',lift,lift',full,full',charge,charge'⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

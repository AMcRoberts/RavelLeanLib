import Implementation.Substitutions.SourceAdmissibleParentStep

/-! The shifted ancestors form a coherent ACTUAL contact tail and hence
select a definite root contact. This is derived by positive-word ownership,
not by an arbitrary bijection of equal-cardinality fibres. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.CoverFibreTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def sourceShiftedAncestor (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) (n : ℕ) : PQ p × Fin p.N :=
  ((backwardContact (sourceTiling p) z regular r n).val.1+backShift (sourceTiling p) shift n,
    (backwardContact (sourceTiling p) z regular r n).val.2)

theorem sourceShiftedAncestor_step (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) (n : ℕ)
    (present : sourceShiftedAncestor p z regular r shift n∈
      (sourceTiling p).cov (backPoint (sourceTiling p) (z+pγ p shift) n))
    (next : sourceShiftedAncestor p z regular r shift (n+1)∈
      (sourceTiling p).cov (backPoint (sourceTiling p) (z+pγ p shift) (n+1))) :
    (sourceTiling p).pmap (sourceShiftedAncestor p z regular r shift (n+1))=
      sourceShiftedAncestor p z regular r shift n := by
  let c := backwardContact (sourceTiling p) z regular r (n+1)
  let e := (sourceTiling p).pe c.val c.property.1
  have old := backwardContact_step (sourceTiling p) z regular r n
  have first := congrArg Prod.fst old
  have second := congrArg Prod.snd old
  change ((sourceTiling p).pmap c.val).1=_ at first
  change ((sourceTiling p).pmap c.val).2=_ at second
  rw [(sourceTiling p).pmap_fst c.val c.property.1] at first
  rw [(sourceTiling p).pmap_snd c.val c.property.1] at second
  have shift_step : pA p (backShift (sourceTiling p) shift (n+1))=
      backShift (sourceTiling p) shift n := by
    simp only [backShift,Function.iterate_succ_apply']
    exact (pA p).apply_symm_apply _
  have coordinates : pA p (sourceShiftedAncestor p z regular r shift (n+1)).1-pdq p e=
      (sourceShiftedAncestor p z regular r shift n).1 := by
    change pA p (c.val.1+backShift (sourceTiling p) shift (n+1))-pdq p e=_
    rw [map_add,shift_step]
    change pA p c.val.1-pdq p e=(backwardContact (sourceTiling p) z regular r n).val.1 at first
    change _=(backwardContact (sourceTiling p) z regular r n).val.1+backShift (sourceTiling p) shift n
    rw [← first]
    abel
  have labels : pletter p e=(sourceShiftedAncestor p z regular r shift n).2 := second
  have parent : pparent p e=(sourceShiftedAncestor p z regular r shift (n+1)).2 :=
    ((sourceTiling p).pe_spec c.val c.property.1).1
  have box : 0≤pv p (pA p (sourceShiftedAncestor p z regular r shift (n+1)).1-pdq p e) ∧
      pv p (pA p (sourceShiftedAncestor p z regular r shift (n+1)).1-pdq p e)<
        p.perronData.omega_dual (pletter p e) := by
    rw [coordinates,labels]
    exact present.1
  rw [source_pmap_of_admissible_edge p _ next.1 e parent box]
  exact Prod.ext coordinates labels

/-- The translated actual ancestor tail determines a single actual root
contact, with all sufficiently deep word witnesses retained. -/
theorem source_shifted_contact_tail (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) :
    ∃ N : ℕ, ∃ s : Fibre (sourceTiling p) (z+pγ p shift), ∀ n≥N,
      sourceShiftedAncestor p z regular r shift n∈
        (sourceTiling p).cov (backPoint (sourceTiling p) (z+pγ p shift) n) ∧
      (sourceTiling p).pmap^[n] (sourceShiftedAncestor p z regular r shift n)=s.val := by
  obtain ⟨N,present⟩ := source_translated_ancestors p z regular nonarithmetic r shift
  have stable : ∀ n≥N,
      (sourceTiling p).pmap^[n] (sourceShiftedAncestor p z regular r shift n)=
        (sourceTiling p).pmap^[N] (sourceShiftedAncestor p z regular r shift N) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Function.iterate_succ_apply,sourceShiftedAncestor_step p z regular r shift n
        (present n hn) (present (n+1) (by omega)),ih]
  have root := (sourceTiling p).pmap_iter_mem_cov
    (backPoint (sourceTiling p) (z+pγ p shift) N) N _ (present N le_rfl)
  have cancels : (sourceTiling p).Φ^[N] (backPoint (sourceTiling p) (z+pγ p shift) N)=z+pγ p shift :=
    Function.LeftInverse.iterate (fun x => (sourceTiling p).Φ.apply_symm_apply x) N _
  rw [cancels] at root
  exact ⟨N,⟨_,root⟩,fun n hn => ⟨present n hn,stable n hn⟩⟩

/-- At a two-sided regular translated base, the constructed tail is
exactly the unique inverse history used by the physical decoder. -/
theorem source_shifted_history_tail (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) (translated : TwoSidedRegular (sourceTiling p) (z+pγ p shift)) :
    ∃ s : Fibre (sourceTiling p) (z+pγ p shift), ∃ N : ℕ, ∀ n≥N,
      (backwardContact (sourceTiling p) (z+pγ p shift) translated s n).val=
        sourceShiftedAncestor p z regular r shift n := by
  obtain ⟨N,s,tail⟩ := source_shifted_contact_tail p z regular nonarithmetic r shift
  exact ⟨s,N,fun n hn =>
    (backwardContact_unique (sourceTiling p) _ translated s n _ (tail n hn).1 (tail n hn).2).symm⟩

theorem source_shifted_history_tail_unique (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p)) (r : Fibre (sourceTiling p) z)
    (shift : PQ p) (translated : TwoSidedRegular (sourceTiling p) (z+pγ p shift)) :
    ∃! s : Fibre (sourceTiling p) (z+pγ p shift), ∃ N : ℕ, ∀ n≥N,
      (backwardContact (sourceTiling p) (z+pγ p shift) translated s n).val=
        sourceShiftedAncestor p z regular r shift n := by
  obtain ⟨s,N,tail⟩ := source_shifted_history_tail p z regular nonarithmetic r shift translated
  refine ⟨s,⟨N,tail⟩,?_⟩
  rintro t ⟨M,other⟩
  have equal := (other (max M N) (Nat.le_max_left _ _)).trans
    (tail (max M N) (Nat.le_max_right _ _)).symm
  have root := congrArg ((sourceTiling p).pmap^[max M N]) equal
  rw [backwardContact_projects,backwardContact_projects] at root
  exact Subtype.ext root

noncomputable def sourceShiftedContact (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p))
    (shift : PQ p) (translated : TwoSidedRegular (sourceTiling p) (z+pγ p shift))
    (r : Fibre (sourceTiling p) z) : Fibre (sourceTiling p) (z+pγ p shift) :=
  Classical.choose (source_shifted_history_tail_unique p z regular nonarithmetic r shift translated)

theorem sourceShiftedContact_tail (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p))
    (shift : PQ p) (translated : TwoSidedRegular (sourceTiling p) (z+pγ p shift))
    (r : Fibre (sourceTiling p) z) :
    ∃ N : ℕ, ∀ n≥N,
      (backwardContact (sourceTiling p) (z+pγ p shift) translated
        (sourceShiftedContact p z regular nonarithmetic shift translated r) n).val=
        sourceShiftedAncestor p z regular r shift n :=
  (Classical.choose_spec (source_shifted_history_tail_unique p z regular nonarithmetic r shift translated)).1

theorem sourceShiftedContact_injective (p : SourceData) (z : PT p)
    (regular : TwoSidedRegular (sourceTiling p) z)
    (nonarithmetic : z∉Set.range (sourceArithmeticEmbedding p))
    (shift : PQ p) (translated : TwoSidedRegular (sourceTiling p) (z+pγ p shift)) :
    Function.Injective (sourceShiftedContact p z regular nonarithmetic shift translated) := by
  intro r t same
  obtain ⟨N,first⟩ := sourceShiftedContact_tail p z regular nonarithmetic shift translated r
  obtain ⟨M,second⟩ := sourceShiftedContact_tail p z regular nonarithmetic shift translated t
  let n := max N M
  have roots := congrArg (fun s => (backwardContact (sourceTiling p) (z+pγ p shift) translated s n).val) same
  rw [first n (Nat.le_max_left _ _),second n (Nat.le_max_right _ _)] at roots
  have coordinate := add_right_cancel (congrArg Prod.fst roots)
  have label := congrArg Prod.snd roots
  have ancestors : (backwardContact (sourceTiling p) z regular r n).val=
      (backwardContact (sourceTiling p) z regular t n).val := Prod.ext coordinate label
  have original := congrArg ((sourceTiling p).pmap^[n]) ancestors
  rw [backwardContact_projects,backwardContact_projects] at original
  exact Subtype.ext original

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

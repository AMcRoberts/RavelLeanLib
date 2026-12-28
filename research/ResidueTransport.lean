import research.JointHistoryField
namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)

variable (r : Fin 4 → ℝ)
local notation "Obs" => ContinuousMap (GroupSpace (canonicalCtx F)) ℂ
local notation "Test" => YangMills.TestFunction
local notation "Ω" => vacuum C hp
local notation "ρ" => Direct.lift F 0
local notation "P" => SadicGeomContext.project (canonicalCtx F)
local notation "S" => Direct.shiftPhase J

def sandwich (A B : Physical C →L[ℂ] Physical C) (a : Obs) : OperatorTest C where
  toFun f := (A.comp ((Direct.field J (Direct.sample ρ a f)).comp B)).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top)
  map_add' f g := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (map_add (A.toLinearMap.comp
      ((Direct.fieldOn J (B v.val)).toLinearMap.comp (Direct.sample ρ a))) f g)
  map_smul' c f := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (map_smul (A.toLinearMap.comp
      ((Direct.fieldOn J (B v.val)).toLinearMap.comp (Direct.sample ρ a))) c f)

local notation "I₀" => ContinuousLinearMap.id ℂ (Physical C)

def outgoing (x : Internal F.mat) (a : Obs) :=
  sandwich J (S (P (r,x))) I₀ a

def returning (x : Internal F.mat) (a : Obs) :=
  sandwich J I₀ (S (-(P (r,x)))) a

theorem retained (x y : Internal F.mat) (a : Obs) (f : Test) :
    ((outgoing J r x a - outgoing J r y a) f ⟨Ω,Submodule.mem_top⟩).val =
      historyDifference J r x y a f := rfl

def residueSet : Set (OperatorTest C) :=
  {T | ∃ (x : Internal F.mat) (a : Obs), T = outgoing J r x a ∨ T = returning J r x a}

local notation "R" => residueSet J r

theorem residue_adjoints (onto : Function.Surjective J.embed) : HasAdjoints R := by
  rintro T ⟨x,a,h|h⟩ <;> subst T
  · refine ⟨_,⟨x,star a,Or.inr rfl⟩,?_⟩
    intro f u v
    change ⟪S (P (r,x)) (Direct.field J (Direct.sample ρ a f) u.val),v.val⟫_ℂ =
      ⟪u.val,Direct.field J (Direct.sample ρ (star a) (YangMills.conjugateTest f))
        (S (-(P (r,x))) v.val)⟫_ℂ
    rw [Direct.reverse_inner J onto,Direct.field_adjoint,Direct.sample_star _ _ f _ (fun _ => rfl)]
  · refine ⟨_,⟨x,star a,Or.inl rfl⟩,?_⟩
    intro f u v
    change ⟪Direct.field J (Direct.sample ρ a f) (S (-(P (r,x))) u.val),v.val⟫_ℂ =
      ⟪u.val,S (P (r,x)) (Direct.field J
        (Direct.sample ρ (star a) (YangMills.conjugateTest f)) v.val)⟫_ℂ
    rw [Direct.field_adjoint,Direct.sample_star _ _ f _ (fun _ => rfl)]
    exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ)
      (Direct.reverse_inner J onto (P (r,x)) _ _).symm).trans (inner_conj_symm _ _))

theorem residue_continuous : ∀ A ∈ R, ∀ v : Full C, Continuous fun f => (A f v).val := by
  rintro T ⟨x,a,h|h⟩ v <;> subst T
  · exact (S (P (r,x))).continuous.comp
      ((Direct.fieldOn J v.val).continuous.comp (Direct.sample_continuous ρ a))
  · exact (Direct.fieldOn J (S (-(P (r,x))) v.val)).continuous.comp
      (Direct.sample_continuous ρ a)

theorem residue_domain (onto : Function.Surjective J.embed) :
    (wordFields hp R).DomainAxioms where
  normalizedVacuum := vacuum_unit C hp
  denseDomain := by
    apply Direct.dense J ρ onto (Direct.lift_zero F)
    intro a f
    let l : (testLabels R).carrier :=
      ⟨returning J r 0 a,Submodule.subset_span ⟨0,a,Or.inr rfl⟩⟩
    have eq : ((fieldSystem hp R).vector [(l,f)]).val = Direct.field J (Direct.sample ρ a f) Ω :=
      congrArg (Direct.field J (Direct.sample ρ a f)) (Direct.shiftPhase_vacuum J (-(P (r,0))))
    exact Submodule.subset_span ⟨[(l,f)],eq⟩
  cyclicVacuum := word_cyclic hp R
  tempered A v := by
    let x := ambient hp R v
    change Continuous (fun f => (A.val f x).val)
    have mem := A.property
    generalize A.val = B at *
    induction mem using Submodule.span_induction with
    | mem B hb => exact residue_continuous J r B hb x
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

def residueTheory (onto : Function.Surjective J.embed) :=
  withFields C hp (wordFields hp (orbitLabels hp R))
    (adjointLabels (orbit_adjoints hp (residue_adjoints J r onto))) (orbitRep hp R)

theorem residue_laws (onto : Function.Surjective J.embed) :
    let T := residueTheory J r onto
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.W1 ∧ T.W2 :=
  ⟨rfl,w0 C hp _ _ _ rfl,
    ⟨orbit_domain hp _ (residue_domain J r onto) (residue_continuous J r),
      word_adjoint hp (orbit_adjoints hp (residue_adjoints J r onto))⟩,
    orbit_w2 hp _ _⟩


local notation "U" => translation (law C)

/-- Keep the shift on both sides of the exchange. The operator on the
return leg shifts the input, while its adjoint shifts the output. -/
private theorem residue_exchange (x : Internal F.mat)
    {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (cov : (withFields C hp fields adj rep).W2)
    (loc : fields.LocalCommutativity)
    (backward : ∀ a : Obs, ∃ l, ∀ f v, (fields.field l f v).val =
      Direct.field J (Direct.sample ρ a f) (S (-(P (r,x))) v.val))
    (forward : ∀ a : Obs, ∃ l, ∀ f v, (fields.field l f v).val =
      S (P (r,x)) (Direct.field J (Direct.sample ρ a f) v.val))
    {W V' : Set Momentum} (op : IsOpen W) (ne : W.Nonempty)
    (sep : ∀ x ∈ W, ∀ y ∈ V', square (x-y) < 0)
    (a : Obs) (f : Test) (hf : tsupport f ⊆ V') (t : Momentum) (b : Obs) :
    let A := (Direct.field J (Direct.sample ρ a f)).comp (S (-(P (r,x))))
    let D := displaced A (-t)
    D (S (P (r,x)) (Direct.field J b Ω)) = S (P (r,x)) (Direct.field J b (D Ω)) := by
  intro A D
  obtain ⟨l,hl⟩ := backward a
  let B := fields.field (rep (slide (-t)) l) (testMove (slide (-t)) f)
  let act (r : Momentum) (x : fields.domain) : fields.domain :=
    ⟨action C hp (slide r) x.val,cov.domainInvariant (slide r) x.property⟩
  have act_eq (r : Momentum) (x : fields.domain) :
      (act r x).val = U r x.val := by
    change action C hp (slide r) _ = _
    rw [slide_action]
  have back (v : fields.domain) : act (-t) (act t v) = v := by
    apply Subtype.ext
    rw [act_eq,act_eq,← ContinuousLinearMap.comp_apply,translation_add,neg_add_cancel,translation_zero]
    rfl
  have image (v : fields.domain) : (B v).val = D v.val := by
    have e : act (-t) (fields.field l f (act t v)) = B (act (-t) (act t v)) :=
      Subtype.ext (cov.fieldCovariance (slide (-t)) l f (act t v))
    rw [back] at e
    rw [← e,act_eq,hl,act_eq]
    simp only [D,A,displaced,ContinuousLinearMap.comp_apply,neg_neg]
  obtain ⟨y,hy⟩ := ne
  have open' : IsOpen ((fun x => x+t) ⁻¹' W) := op.preimage (continuous_id.add_const t)
  have nonempty : ((fun x => x+t) ⁻¹' W).Nonempty :=
    ⟨y-t,by simpa only [mem_preimage,sub_add_cancel] using hy⟩
  let Z := S (P (r,x))
  let Q := D.comp (Z.comp (Direct.fieldOn J Ω)) - Z.comp (Direct.fieldOn J (D Ω))
  apply sub_eq_zero.mp
  refine Direct.local_separation ρ Q open' nonempty ?_ b
  intro c g hg
  apply sub_eq_zero.mpr
  obtain ⟨m,hm⟩ := forward c
  have e := congrArg (fun v : fields.domain => v.val)
    (loc m (rep (slide (-t)) l) g (testMove (slide (-t)) f)
      (shifted_separation sep hf t hg) fields.vacuum)
  change (fields.field m g (B fields.vacuum)).val = (B (fields.field m g fields.vacuum)).val at e
  rw [hm,image,image,hm,same] at e
  exact e.symm

theorem residue_locality_test (onto : Function.Surjective J.embed) (x : Internal F.mat)
    {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (cov : (withFields C hp fields adj rep).W2)
    (loc : fields.LocalCommutativity)
    (backward : ∀ a : Obs, ∃ l, ∀ f v, (fields.field l f v).val =
      Direct.field J (Direct.sample ρ a f) (S (-(P (r,x))) v.val))
    (forward : ∀ a : Obs, ∃ l, ∀ f v, (fields.field l f v).val =
      S (P (r,x)) (Direct.field J (Direct.sample ρ a f) v.val)) : False := by
  have existsSpace : {t : Momentum | square t < 0}.Nonempty := by
    by_contra h
    have hc := close_spacelike
    rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at hc
    exact hc
  obtain ⟨t,ht⟩ := existsSpace
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.1-p.2) < 0} :=
    isOpen_lt (cs.comp (continuous_fst.sub continuous_snd)) continuous_const
  obtain ⟨W,Y,ow,tw,oy,zy,pair⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show (t,(0:Momentum)) ∈ _ from by change square (t-0) < 0; rwa [sub_zero]))
  have sep : ∀ u ∈ W, ∀ v ∈ Y, square (u-v) < 0 :=
    fun _ hu _ hv => pair (mk_mem_prod hu hv)
  obtain ⟨a,f,supp,hit⟩ := Direct.tick_response F J 0 oy ⟨0,zy⟩
  let b := Direct.sample ρ a f
  let z := P (r,x)
  let A := (Direct.field J b).comp (S (-z))
  let B := (S z).comp (Direct.field J (star b))
  have equal : A Ω = Direct.field J b Ω := by
    unfold A
    rw [ContinuousLinearMap.comp_apply,Direct.shiftPhase_vacuum]
  have scalar : A Ω ∈ ℂ ∙ Ω := by
    apply reflected_spectrum hp (A Ω) (B Ω)
    intro s
    have eq : U (-s) (A (U s (B Ω))) = B (U (-s) (A Ω)) := by
      have e := residue_exchange J r x fields adj rep same cov loc backward forward ow ⟨t,tw⟩ sep a f supp s (star b)
      simp only [displaced,ContinuousLinearMap.comp_apply,neg_neg,vacuum_fixed] at e
      exact e
    have h (v w : Physical C) : ⟪A v,w⟫_ℂ = ⟪v,B w⟫_ℂ := by
      change ⟪Direct.field J b (S (-z) v),w⟫_ℂ = _
      rw [Direct.field_adjoint]
      exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ)
        (Direct.reverse_inner J onto z _ _).symm).trans (inner_conj_symm _ _))
    rw [h,← eq,← translated_inner (s := s),vacuum_fixed]
    exact (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) (h (U s (B Ω)) Ω)).trans (inner_conj_symm _ _))
  rw [equal] at scalar
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp scalar
  apply hit
  rw [Direct.shiftPhase_vacuum]
  change S _ (Direct.field J b Ω) = Direct.field J b Ω
  rw [← eq,map_smul,Direct.shiftPhase_vacuum]

theorem residue_test (onto : Function.Surjective J.embed) :
    let T := residueTheory J r onto
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.W1 ∧ T.W2 ∧ ¬ T.W3 := by
  intro T
  obtain ⟨same,spec,dom,cov⟩ := residue_laws J r onto
  refine ⟨same,spec,dom,cov,?_⟩
  intro loc
  apply residue_locality_test J r onto 0 (wordFields hp (orbitLabels hp R))
    (adjointLabels (orbit_adjoints hp (residue_adjoints J r onto))) (orbitRep hp R)
    rfl cov loc.locality
  · intro a
    have mem : returning J r 0 a ∈ R := ⟨0,a,Or.inr rfl⟩
    exact ⟨⟨_,Submodule.subset_span (orbit_contains hp R mem)⟩,fun _ _ => rfl⟩
  · intro a
    have mem : outgoing J r 0 a ∈ R := ⟨0,a,Or.inl rfl⟩
    exact ⟨⟨_,Submodule.subset_span (orbit_contains hp R mem)⟩,fun _ _ => rfl⟩


/-- The difference is measured by a single label on the public domain.
The test can be confined to any prescribed nonempty open set. -/
theorem residue_public (onto : Function.Surjective J.embed) (x y : Internal F.mat)
    {W : Set Momentum} (op : IsOpen W) (ne : W.Nonempty) :
    let T := residueTheory J r onto
    (∃ n, read F.mat n x ≠ read F.mat n y) ↔
      ∃ (l : Orbit hp R) (a : Obs) (f : Test), tsupport f ⊆ W ∧
        (T.fields.field l f T.fields.vacuum).val = historyDifference J r x y a f ∧
        (T.fields.field l f T.fields.vacuum).val ≠ 0 ∧
        ⟪Ω,(T.fields.field l f T.fields.vacuum).val⟫_ℂ = 0 := by
  intro T
  rw [residue_excitation J onto r x y op ne]
  constructor
  · rintro ⟨a,f,supp,hit,orth⟩
    have mem (z : Internal F.mat) : outgoing J r z a ∈ orbitLabels hp R :=
      orbit_contains hp R ⟨z,a,Or.inl rfl⟩
    let l : Orbit hp R := ⟨outgoing J r x a - outgoing J r y a,
      Submodule.sub_mem _ (Submodule.subset_span (mem x)) (Submodule.subset_span (mem y))⟩
    exact ⟨l,a,f,supp,retained J r x y a f,hit,orth⟩
  · rintro ⟨l,a,f,supp,eq,hit,orth⟩
    rw [eq] at hit orth
    exact ⟨a,f,supp,hit,orth⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.residue_public
#print axioms NativePisotInterface.residue_laws
#print axioms NativePisotInterface.residue_locality_test
#print axioms NativePisotInterface.residue_test

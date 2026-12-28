import research.WaitingTransportInterface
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
    (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4) (D : Finset (Addr 4))
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (onto : Function.Surjective J.embed)
local notation "Inputs" => Gate seq base D F.ell
local notation "Test" => YangMills.TestFunction
local notation "Ω" => vacuum C hp

local notation "Hist" => wordDomain hp (intervalGenerators J seq axis base D i k M onto)
local notation "U" => translation (law C)

def historyLag (a : Inputs) (b : Bool) : Momentum :=
  let t := a.track i k M a.consumption.port.atTime - a.track i k M a.arrival.port.atTime
  if b then -t else t

def historyAmplitude (a : Inputs) (b : Bool) (u v : Hist) (f : Test) : ℂ :=
  ⟪u.val,a.waiting J axis i k M onto b f v.val⟫_ℂ

local notation "amp" => historyAmplitude J seq axis base D i k M onto
local notation "lag" => historyLag seq base D i k M

/-- Retain the net spacetime translation and contract the Adelic indices
against two coherent history words on the original common domain. -/
def historyChannel (a : Inputs) (b : Bool) (u v : Hist) : OperatorTest C where
  toFun f := amp a b u v f • ((U (lag a b)).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top))
  map_add' f g := by rw [historyAmplitude,Gate.waiting_add,inner_add_right,add_smul]; rfl
  map_smul' c f := by rw [historyAmplitude,Gate.waiting_scale,inner_smul_right,mul_smul]; rfl

local notation "chan" => historyChannel J seq axis base D i k M onto

def jointChannels : Set (OperatorTest C) :=
  {A | ∃ (a : Inputs) (b : Bool) (u v : Hist), A = chan a b u v}

local notation "S" => jointChannels J seq axis base D i k M onto

theorem channel_adjoints : HasAdjoints S := by
  rintro _ ⟨a,b,u,v,rfl⟩
  refine ⟨_,⟨a,!b,v,u,rfl⟩,?_⟩
  intro f x y
  have e : lag a (!b) = -lag a b := by cases b <;> simp [historyLag]
  change ⟪amp a b u v f • U (lag a b) x.val,y.val⟫_ℂ =
    ⟪x.val,amp a (!b) v u (YangMills.conjugateTest f) • U (lag a (!b)) y.val⟫_ℂ
  rw [inner_smul_left,inner_smul_right,translated_inner,e,historyAmplitude,
    inner_conj_symm,Gate.waiting_adjoint J axis i k M onto a b f (YangMills.conjugateTest f)
      (fun _ => rfl)]
  rfl

private theorem move_lag (g : Motion) (x : Physical C) (t : Momentum) (c : ℂ) :
    action C hp g (c • U t (action C hp g⁻¹ x)) = c • U (g.frame.val.val t) x := by
  let z := action C hp g⁻¹ x

  change action C hp g (c • U t z) = _
  rw [map_smul]
  have cancel : action C hp g z = x := by
    rw [show z = action C hp g⁻¹ x from rfl,← ContinuousLinearMap.comp_apply,
      ← action_mul,mul_inv_cancel,action_one,ContinuousLinearMap.id_apply]
  conv_rhs => rw [← cancel]
  rw [acted,acted]
  change c • U g.shift (pull C hp (dualChange g.frame) (move (law C) t z)) =
    c • U (g.frame.val.val t) (U g.shift (pull C hp (dualChange g.frame) z))
  rw [pull_slide]
  change c • U g.shift (U (g.frame.val.val t) (pull C hp (dualChange g.frame) z)) = _
  rw [← ContinuousLinearMap.comp_apply,translation_add,← ContinuousLinearMap.comp_apply,
    translation_add,add_comm g.shift]


theorem channel_form (A : OperatorTest C) (h : A ∈ orbitLabels hp S) (f : Test) :
    ∃ (c : ℂ) (t : Momentum), ∀ x : Full C, (A f x).val = c • U t x.val := by
  obtain ⟨g,_,⟨a,b,u,v,rfl⟩,rfl⟩ := h
  refine ⟨amp a b u v (testMove g⁻¹ f),g.frame.val.val (lag a b),fun x => ?_⟩
  exact move_lag (hp := hp) g x.val (lag a b) (amp a b u v (testMove g⁻¹ f))

local notation "O" => orbitLabels hp S

def jointTheory := withFields C hp (wordFields hp O)
  (adjointLabels (orbit_adjoints hp (channel_adjoints J seq axis base D i k M onto)))
  (orbitRep hp S)

theorem joint_laws :
    let T := jointTheory J seq axis base D i k M onto
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.fields.AdjointAxiom T.adjointLabel ∧
      T.W2 ∧ T.W3 := by
  intro T
  have ad := orbit_adjoints hp (channel_adjoints J seq axis base D i k M onto)
  refine ⟨rfl,w0 C hp _ (adjointLabels ad) (orbitRep hp S) rfl,word_adjoint hp ad,
    orbit_w2 hp S (adjointLabels ad),⟨word_local hp O ?_⟩⟩
  apply locality
  intro A hA B hB f g _
  obtain ⟨c,t,ha⟩ := channel_form J seq axis base D i k M onto A hA f
  obtain ⟨d,s,hb⟩ := channel_form J seq axis base D i k M onto B hB g
  show _ * _ = _ * _
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [Module.End.mul_apply,ha,hb,map_smul,smul_smul]
  rw [← ContinuousLinearMap.comp_apply,translation_add,← ContinuousLinearMap.comp_apply,
    translation_add,add_comm t,mul_comm c]


theorem channel_live (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (live : a.actionAt J axis Ω ≠ 0) :
    ∃ (u v : Hist) (f : Test), amp a false u v f ≠ 0 := by
  obtain ⟨f,_,ne⟩ := interval_live J seq axis base D i k M onto a wait live
    isOpen_univ (mem_univ _)
  let v : Hist := ⟨Ω,Submodule.subset_span ⟨[],rfl⟩⟩
  let l : (testLabels (intervalGenerators J seq axis base D i k M onto)).carrier :=
    ⟨intervalTest J seq axis base D i k M onto a false,Submodule.subset_span ⟨(a,false),rfl⟩⟩
  let u : Hist := ⟨a.waiting J axis i k M onto false f Ω,Submodule.subset_span ⟨[(l,f)],rfl⟩⟩
  exact ⟨u,v,f,fun z => ne (inner_self_eq_zero.mp z)⟩


theorem joint_domain :
    wordDomain hp O = ℂ ∙ (Ω : Physical C) := by
  have scalar (A : OperatorTest C) (h : A ∈ Submodule.span ℂ O) (f : Test)
      (x : Full C) (hx : x.val ∈ ℂ ∙ (Ω : Physical C)) :
      (A f x).val ∈ ℂ ∙ (Ω : Physical C) := by
    induction h using Submodule.span_induction with
    | mem A h =>
      obtain ⟨c,t,eq⟩ := channel_form J seq axis base D i k M onto A h f
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hx
      rw [eq,← hz,map_smul,vacuum_fixed,smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h j => exact Submodule.add_mem _ h j
    | smul c _ _ h => exact Submodule.smul_mem _ c h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    induction w with
    | nil => exact Submodule.mem_span_singleton_self _
    | cons l w ih => exact scalar l.1.val l.1.property l.2 _ ih
  · apply Submodule.span_le.mpr
    rintro x (rfl : x = Ω)
    exact Submodule.subset_span ⟨[],rfl⟩

/-- The original history supplies a concrete direction missing from
the cyclic domain after contraction of both history indices. -/
theorem excitation_outside (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (off : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    ∃ f : Test, a.waiting J axis i k M onto false f Ω ∉
      closure (wordDomain hp O : Set (Physical C)) := by
  obtain ⟨f,_,ne⟩ := interval_live J seq axis base D i k M onto a wait live
    isOpen_univ (mem_univ _)
  refine ⟨f,?_⟩
  rw [joint_domain]
  have closed : IsClosed ((ℂ ∙ (Ω : Physical C) : Submodule ℂ (Physical C)) : Set (Physical C)) :=
    Submodule.closed_of_finiteDimensional _
  rw [closed.closure_eq]
  intro mem
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp mem
  have twice := a.directed_square_zero J axis i k M onto off f f Ω
  have zero : z • a.waiting J axis i k M onto false f Ω = 0 := by
    rw [← map_smul,hz,twice]
  have ez := (smul_eq_zero.mp zero).resolve_right ne
  exact ne (hz.symm.trans (by rw [ez,zero_smul]))

theorem joint_test (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (off : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    let T := jointTheory J seq axis base D i k M onto
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.fields.AdjointAxiom T.adjointLabel ∧
      T.W2 ∧ T.W3 ∧ ¬ T.W1 := by
  intro T
  obtain ⟨same,spec,ad,cov,loc⟩ := joint_laws J seq axis base D i k M onto
  refine ⟨same,spec,ad,cov,loc,?_⟩
  intro h
  obtain ⟨f,missing⟩ := excitation_outside J seq axis base D i k M onto a wait off live
  exact missing (h.domain.denseDomain (a.waiting J axis i k M onto false f Ω))


/-- With the real coordinate held fixed, no nonzero coherent residue
difference can be swallowed by the period lattice. -/
theorem internal_faithful (r : Fin 4 → ℝ) (x y : Internal F.mat) :
    (canonicalCtx F).project (r,x) = (canonicalCtx F).project (r,y) ↔ x = y := by
  let G := canonicalCtx F
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  obtain ⟨z,hz,eq⟩ := (G.project_eq _ _).mp e
  have zero : z = 0 := by
    have h := G.straighten_lift z hz
    rw [eq] at h
    funext j
    have hj := congrFun h.symm j
    simp [straighten,SadicGeomContext.phase] at hj
    exact hj
  rw [zero,G.lift_zero] at eq
  exact sub_eq_zero.mp (congrArg Prod.snd eq.symm)

local notation "Obs" => ContinuousMap (GroupSpace (canonicalCtx F)) ℂ
local notation "phaseOp" => Direct.shiftPhase J

def historyDifference (r : Fin 4 → ℝ) (x y : Internal F.mat)
    (a : Obs) (f : Test) : Physical C :=
  let v := Direct.field J (Direct.sample (Direct.lift F 0) a f) Ω
  phaseOp ((canonicalCtx F).project (r,x)) v -
    phaseOp ((canonicalCtx F).project (r,y)) v

include onto in
theorem residue_excitation (r : Fin 4 → ℝ) (x y : Internal F.mat)
    {B : Set Momentum} (op : IsOpen B) (ne : B.Nonempty) :
    (∃ n, read F.mat n x ≠ read F.mat n y) ↔
    ∃ (a : Obs) (f : Test), tsupport f ⊆ B ∧
      historyDifference J r x y a f ≠ 0 ∧
      ⟪Ω,historyDifference J r x y a f⟫_ℂ = 0 := by
  constructor
  · rintro ⟨n,hn⟩
    let p := (canonicalCtx F).project (r,x)
    let q := (canonicalCtx F).project (r,y)
    have nz : p - q ≠ 0 := fun z => hn (congrArg (read F.mat n)
      ((internal_faithful (F := F) r x y).mp (sub_eq_zero.mp z)))
    obtain ⟨a,f,hf,h⟩ := Direct.shift_response J (Direct.lift F 0) _ nz op ne
    rw [Direct.shiftPhase_vacuum] at h
    let v := Direct.field J (Direct.sample (Direct.lift F 0) a f) Ω
    refine ⟨a,f,hf,?_,?_⟩
    · intro z
      have eq : phaseOp p v = phaseOp q v := sub_eq_zero.mp z
      apply h
      change phaseOp (p-q) v = v
      have sub {G : Type} [AddCommGroup G] (a b : G) : a - b = -b + a := (sub_eq_add_neg a b).trans (add_comm _ _)
      rw [sub p q,← Direct.shiftPhase_add J onto,eq,Direct.reverse_shift J onto]
    · change ⟪Ω,phaseOp p v - phaseOp q v⟫_ℂ = 0
      have fix (t : GroupSpace (canonicalCtx F)) :
          ⟪Ω,phaseOp t v⟫_ℂ = ⟪Ω,v⟫_ℂ := by
        have h₁ := Direct.reverse_inner J onto t v Ω
        rw [Direct.shiftPhase_vacuum] at h₁
        exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) h₁).trans (inner_conj_symm _ _))
      rw [inner_sub_right,fix,fix,sub_self]
  · rintro ⟨a,f,_,h,_⟩
    by_contra none
    have eq : x = y := Subtype.ext (funext fun n =>
      Classical.byContradiction fun hn => none ⟨n,hn⟩)
    exact h (by rw [eq,historyDifference,sub_self])


include onto in
theorem finite_response_iff (r : Fin 4 → ℝ) {B : Set Momentum}
    (op : IsOpen B) (ne : B.Nonempty) :
    F.mat.det.natAbs ≠ 1 ↔
    ∃ (x : Internal F.mat) (a : Obs) (f : Test), tsupport f ⊆ B ∧
      historyDifference J r x 0 a f ≠ 0 ∧
      ⟪Ω,historyDifference J r x 0 a f⟫_ℂ = 0 := by
  constructor
  · intro nonunit
    have split : ∃ x : Internal F.mat, read F.mat 1 x ≠ read F.mat 1 0 := by
      by_contra none
      have same (x : Internal F.mat) : read F.mat 1 x = read F.mat 1 0 :=
        Classical.byContradiction fun h => none ⟨x,h⟩
      have sub : Subsingleton (Residue F.mat 1) := by
        constructor
        intro x y
        obtain ⟨u,rfl⟩ := read_onto F.mat 1 x
        obtain ⟨v,rfl⟩ := read_onto F.mat 1 y
        exact (same u).trans (same v).symm
      have one := Nat.card_eq_one_iff_unique.mpr ⟨sub,⟨(0 : Residue F.mat 1)⟩⟩
      rw [residue_card F.mat F.nonsingular, pow_one] at one
      exact nonunit one
    obtain ⟨x,hx⟩ := split
    exact ⟨x,(residue_excitation J onto r x 0 op ne).mp ⟨1,hx⟩⟩
  · rintro ⟨x,a,f,hf,h,z⟩ unit
    obtain ⟨n,hn⟩ := (residue_excitation J onto r x 0 op ne).mpr ⟨a,f,hf,h,z⟩
    exact hn (congrArg (read F.mat n) ((unit_internal F.mat unit).elim x 0))

end
end NativePisotInterface
#print axioms NativePisotInterface.joint_laws
#print axioms NativePisotInterface.channel_live
#print axioms NativePisotInterface.joint_domain
#print axioms NativePisotInterface.joint_test
#print axioms NativePisotInterface.residue_excitation
#print axioms NativePisotInterface.finite_response_iff

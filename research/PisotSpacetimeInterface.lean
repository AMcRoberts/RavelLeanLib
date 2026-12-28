import Foundations.Substitutions.YangMills.PisotCyclic
import PublicTheory

/-! Public type check for the native spectral construction.
Only the public definitions are imported from the challenge. -/
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open scoped InnerProductSpace
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

abbrev hilbert : YangMills.HilbertSpace where
  carrier := Lp ℂ 2 (law C)

def momentumMeasure : YangMills.EnergyMomentumMeasure (hilbert C) where
  projection := projection (law C)
  empty := empty (law C)
  univ := full (law C)
  intersection := inter (law C)
  selfAdjoint := adjoint (law C)
  countablyAdditive := additive (law C)
  diagonal := diagonal (law C)
  finite := finite (law C)
  diagonalIdentity := diagonal_identity (law C)

def translations : YangMills.TranslationAction (hilbert C) where
  operator := translation (law C)
  identity := translation_zero (law C)
  add := translation_add (law C)
  unitary := move_norm (law C)
  stronglyContinuous := strong (law C)

theorem momentum_gap (pos : 0 < massGap C) :
    (∀ x : (hilbert C).carrier, ∀ t,
      charFun ((momentumMeasure C).diagonal x) t =
        inner ℂ x ((translations C).operator t x)) ∧
    (momentumMeasure C).projection YangMills.forwardConeᶜ = 0 ∧
    (∀ x : (hilbert C).carrier, (∀ t, (translations C).operator t x = x) →
      ∃ c : ℂ, c • (vacuum C pos : (hilbert C).carrier) = x) ∧
    (∀ r : ℝ, 0 ≤ r →
      ((momentumMeasure C).projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
        p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap C)) ∧
    (∃ Δ : ℝ, Δ = massGap C ∧ 0 < Δ ∧ ∀ state : (hilbert C).carrier,
      inner ℂ (vacuum C pos : (hilbert C).carrier) state = 0 →
        (momentumMeasure C).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
            YangMills.minkowskiSquare p < Δ ^ 2} state = 0) := by
  refine ⟨representation (law C),positive_energy C,vacuum_unique C pos,
    fun _ hr => exact_gap C pos hr,massGap C,rfl,pos,?_⟩
  intro state _
  exact DFunLike.congr_fun (zero_projection C _ pos.le le_rfl) state


/-- Above the native threshold the nonzero projection is visible on
the vacuum complement itself. -/
theorem sharp_on_complement (pos : 0 < massGap C) (d : ℝ) (hd : 0 ≤ d) :
    (∀ state : (hilbert C).carrier, inner ℂ (vacuum C pos : (hilbert C).carrier) state = 0 →
      (momentumMeasure C).projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
        p ≠ 0 ∧ YangMills.minkowskiSquare p < d^2} state = 0) ↔ d ≤ massGap C := by
  let R := projection (law C) (below d)
  have kills : R (vacuum C pos) = 0 := by
    apply Lp.ext
    filter_upwards [read (law C) (below_measurable d) (vacuum C pos),
      vacuum_ae C pos,Lp.coeFn_zero ℂ 2 (law C)] with p h e z
    refine h.trans (Eq.trans ?_ z.symm)
    by_cases hp : p ∈ below d
    · rw [indicator_of_mem hp,e]
      exact indicator_of_notMem (show p ∉ ({0} : Set Momentum) from hp.2.1) _
    · exact indicator_of_notMem hp _
  have idem (x : Lp ℂ 2 (law C)) : R (R x) = R x := by
    have e := Spectral.inter (law C) (below_measurable d) (below_measurable d)
    rw [inter_self] at e
    exact DFunLike.congr_fun e x
  rw [← exact_gap C pos hd]
  change (∀ x : Lp ℂ 2 (law C), ⟪vacuum C pos,x⟫_ℂ = 0 → R x = 0) ↔ R = 0
  constructor
  · intro vanish
    apply ContinuousLinearMap.ext
    intro x
    have orth : ⟪vacuum C pos,R x⟫_ℂ = 0 := by
      have sa : R.adjoint = R := Spectral.adjoint (law C) (below_measurable d)
      rw [← ContinuousLinearMap.adjoint_inner_left,sa,kills,inner_zero_left]
    exact (idem x).symm.trans (vanish _ orth)
  · intro z x _
    rw [z,zero_apply]

open PisotSpec PisotSpec.Subst
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

/-- The actual Pisot witness supplies the scale, invariant probability,
normalized energy phases, vacuum, translations and sharp mass projection.
There is no separate positivity hypothesis on the resulting packet. -/
theorem pisot_spacetime_local {d : ℕ} {σ : Subst (d+1)} (size : 2 ≤ d+1) (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin (d+1) → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap (d+1) | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
      Foundations.Substitutions.Evolution.PisotLorentz.LocalMoments σ ℓ ∧
      (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
      IsProbabilityMeasure (phaseMeasure B) ∧ (phaseMeasure B).IsOpenPosMeasure ∧
      (phaseMeasure B).map (Subtype.val : MassPhase B → ℝ) = (massProbability B : Measure ℝ) ∧
      (selectedMass B).val = massGap B ∧ 0 < massGap B ∧
      ∃ Ω : (hilbert B).carrier, ‖Ω‖ = 1 ∧
        (∀ t, (translations B).operator t Ω = Ω) ∧
        (∀ x : (hilbert B).carrier, ∀ t, charFun ((momentumMeasure B).diagonal x) t =
            inner ℂ x ((translations B).operator t x)) ∧
        (momentumMeasure B).projection YangMills.forwardConeᶜ = 0 ∧
        (∀ x : (hilbert B).carrier, (∀ t, (translations B).operator t x = x) →
          ∃ c : ℂ, c • Ω = x) ∧
        (∀ r : ℝ, 0 ≤ r →
          ((momentumMeasure B).projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        (∃ Δ : ℝ, Δ = massGap B ∧ 0 < Δ ∧ ∀ state : (hilbert B).carrier,
          inner ℂ Ω state = 0 → (momentumMeasure B).projection
            {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
              YangMills.minkowskiSquare p < Δ ^ 2} state = 0) := by
  obtain ⟨β,ℓ,hb,fin,len,ne,ν,loc,inv,pos,_⟩ := pisot_local_measure_and_gap size hσ
  let := nodeFintype fin
  let := Classical.decEq (Node σ β ℓ)
  let B := packet hb fin len
  exact ⟨β,ℓ,hb,fin,len,ne,ν,loc,inv,phaseNormalized B,phaseFullSupport B,
    recover_mass B,rfl,pos,vacuum B pos,vacuum_unit B pos,vacuum_fixed B pos,momentum_gap B pos⟩

theorem pisot_spacetime {n : ℕ} {σ : Subst n} (size : 2 ≤ n) (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
      (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
      IsProbabilityMeasure (phaseMeasure B) ∧ (phaseMeasure B).IsOpenPosMeasure ∧
      (phaseMeasure B).map (Subtype.val : MassPhase B → ℝ) = (massProbability B : Measure ℝ) ∧
      (selectedMass B).val = massGap B ∧ 0 < massGap B ∧
      ∃ Ω : (hilbert B).carrier, ‖Ω‖ = 1 ∧
        (∀ t, (translations B).operator t Ω = Ω) ∧
        (∀ x : (hilbert B).carrier, ∀ t, charFun ((momentumMeasure B).diagonal x) t =
            inner ℂ x ((translations B).operator t x)) ∧
        (momentumMeasure B).projection YangMills.forwardConeᶜ = 0 ∧
        (∀ x : (hilbert B).carrier, (∀ t, (translations B).operator t x = x) →
          ∃ c : ℂ, c • Ω = x) ∧
        (∀ r : ℝ, 0 ≤ r →
          ((momentumMeasure B).projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        (∃ Δ : ℝ, Δ = massGap B ∧ 0 < Δ ∧ ∀ state : (hilbert B).carrier,
          inner ℂ Ω state = 0 → (momentumMeasure B).projection
            {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧ p ≠ 0 ∧
              YangMills.minkowskiSquare p < Δ ^ 2} state = 0) := by
  cases n with
  | zero => exact False.elim ((by decide : ¬ 2 ≤ 0) size)
  | succ d =>
    obtain ⟨β,ℓ,hb,fin,len,ne,ν,_,rest⟩ := pisot_spacetime_local size hσ
    exact ⟨β,ℓ,hb,fin,len,ne,ν,rest⟩

open Foundations.Substitutions.Evolution CausalSectors LorentzChart

/-- The public Schwartz separation predicate applied directly to the
substitution operators, on the CA amplitude space. -/
theorem separated_probes {σ : Subst 4} {ℓ : Fin 4 → ℝ}
    (loc : PisotLorentz.LocalMoments σ ℓ) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] YangMills.Spacetime, Function.Injective L ∧
      ∀ᶠ k in Filter.atTop, ∀ (origin : Addr 4) (P Q : Probe 4)
        (R S : Finset (Addr 4)) (f g : YangMills.TestFunction),
        YangMills.FieldSystem.SpacelikeSeparated f g →
        let place := fun x => L (real (chart σ k origin x))
        ∀ v : Amplitude 4, smear P R place f (smear Q S place g v) =
          smear Q S place g (smear P R place f v) := by
  obtain ⟨L,inj,_,h⟩ := loc
  refine ⟨L,inj,h.mono ?_⟩
  intro k hk origin P Q R S f g sep place v
  exact hk origin P Q R S f g sep 1 1 v

/-- Public tests on the D+1 realization. Both the insertion and its
spacetime coordinate use the same spectral cut. -/
theorem separated_modes {σ : Subst 4} (hσ : σ.InvertiblePisot) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] YangMills.Spacetime, Function.Injective L ∧
      ∀ᶠ k in Filter.atTop, ∀ (origin : Addr 4) (I J : Insertion 4)
        (R S : Finset (Addr 4)) (f g : YangMills.TestFunction),
        YangMills.FieldSystem.SpacelikeSeparated f g →
        let C := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
        let place := fun x => L (real (C.place origin x))
        ∀ v : Amplitude 4,
          smear (I.atCut C) R place f (smear (J.atCut C) S place g v) =
          smear (J.atCut C) S place g (smear (I.atCut C) R place f v) := by
  obtain ⟨_,_,_,_,_,_,_,loc,_⟩ := pisot_spacetime_local (d := 3) (by decide) hσ
  obtain ⟨L,inj,_,h⟩ := loc.spectral hσ.2.choose_spec hσ.1
  refine ⟨L,inj,h.mono ?_⟩
  intro k hk origin I J R S f g sep C place v
  exact hk origin I J R S f g sep 1 1 v

end
end NativePisotInterface
#print axioms NativePisotInterface.momentum_gap
#print axioms NativePisotInterface.pisot_spacetime
#print axioms NativePisotInterface.sharp_on_complement

#print axioms NativePisotInterface.pisot_spacetime_local
#print axioms NativePisotInterface.separated_probes
#print axioms NativePisotInterface.separated_modes

namespace NativePisotInterface
open Foundations.Substitutions.YangMills.Spectral Foundations.Substitutions.Model
open Foundations.Substitutions.Model.NativeMass Foundations.Substitutions.Evolution
open Foundations.Substitutions.Model.PisotMassGap LorentzChart CausalSectors
open scoped InnerProductSpace
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {ι : Type} {P : ι → Probe 4} {F : FaceOracle.Field 4}

abbrev Full (C : CompletePacket L V ℝ) [Nonempty C.NC] :=
  (⊤ : Submodule ℂ (Physical C))

abbrev OperatorTest (C : CompletePacket L V ℝ) [Nonempty C.NC] :=
  YangMills.TestFunction →ₗ[ℂ] Module.End ℂ (Full C)

def testOperator (R : Realization C P hp F) (i : ι)
    (sites : Finset (Addr 4)) (place : Addr 4 → YangMills.Spacetime) : OperatorTest C where
  toFun f := (R.smeared i sites place (d := 3) f).restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top)
  map_add' f g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change R.smeared i sites place (d := 3) (f+g : YangMills.TestFunction) v.val =
      R.smeared i sites place (d := 3) f v.val + R.smeared i sites place (d := 3) g v.val
    simp only [Realization.smeared, add_apply, add_smul,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change R.smeared i sites place (d := 3) (c • f : YangMills.TestFunction) v.val =
      c • R.smeared i sites place (d := 3) f v.val
    simp only [Realization.smeared, smul_apply, smul_assoc,
      LinearMap.sum_apply, Finset.smul_sum, LinearMap.smul_apply]

abbrev testLabels (S : Set (OperatorTest C)) : YangMills.FieldLabels where
  carrier := ↥(Submodule.span ℂ S)
  addCommGroup := Module.addCommMonoidToAddCommGroup ℂ
  module := by infer_instance

def fieldSystem (pos : 0 < massGap C) (S : Set (OperatorTest C)) :
    YangMills.FieldSystem (hilbert C) (testLabels S) where
  domain := Full C
  vacuum := ⟨vacuum C pos,by exact Submodule.mem_top⟩
  field := (Submodule.span ℂ S).subtype

theorem faithful (pos : 0 < massGap C) (S : Set (OperatorTest C)) :
    (fieldSystem pos S).Faithful := by
  intro a ne
  by_contra no
  apply ne
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  exact Classical.byContradiction fun h => no ⟨f,h⟩

theorem locality (pos : 0 < massGap C) (S : Set (OperatorTest C))
    (pair : ∀ A ∈ S, ∀ B ∈ S, ∀ f g, YangMills.FieldSystem.SpacelikeSeparated f g →
      Commute (A f) (B g)) : (fieldSystem pos S).LocalCommutativity := by
  intro a b f g sep v
  suffices ∀ A ∈ Submodule.span ℂ S, ∀ B ∈ Submodule.span ℂ S, Commute (A f) (B g) from
    DFunLike.congr_fun (this a.val a.property b.val b.property).eq v
  intro A hA
  induction hA using Submodule.span_induction with
  | mem A ha =>
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B hb => exact pair A ha B hb f g sep
    | zero => exact Commute.zero_right _
    | add _ _ _ _ h j => exact h.add_right j
    | smul c _ _ h => exact h.smul_right c
  | zero => exact fun _ _ => Commute.zero_left _
  | add _ _ _ _ h j => exact fun B hb => (h B hb).add_left (j B hb)
  | smul c _ _ h => exact fun B hb => (h B hb).smul_left c


open PisotSpec PisotSpec.Subst Foundations.Substitutions.Model

def generators (R : Realization C P hp F) {J : Type} (index : J → ι)
    (place : Addr 4 → YangMills.Spacetime) : Set (OperatorTest C) :=
  Set.range fun a : J × Finset (Addr 4) => testOperator R (index a.1) a.2 place

/-- One representation for all depths. Each sufficiently deep chart
gives a public field system on the original momentum space. -/
theorem mode_fields {σ : Subst 4} {ℓ : Fin 4 → ℝ} (hσ : σ.InvertiblePisot)
    (loc : PisotLorentz.LocalMoments σ ℓ) (I : ι → Insertion 4)
    (R : Realization C (modeFamily (d := 3) hσ I) hp F) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] YangMills.Spacetime, Function.Injective L ∧
      ∀ᶠ k in Filter.atTop, ∀ origin : Addr 4,
        let cut := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
        let place := fun x => L (real (cut.place origin x))
        let fields := fieldSystem hp (generators R (fun i => (k,i)) place)
        fields.LocalCommutativity ∧ fields.Faithful ∧
        Dense (fields.domain : Set (hilbert C).carrier) ∧
        fields.vacuum.val = vacuum C hp ∧ ‖fields.vacuum.val‖ = 1 := by
  obtain ⟨L,inj,_,comm⟩ := physical_locality C hp hσ loc I R
  refine ⟨L,inj,comm.mono ?_⟩
  intro k hk origin cut place fields
  refine ⟨locality hp _ ?_,faithful hp _,?_,rfl,vacuum_unit C hp⟩
  · rintro _ ⟨⟨i,A⟩,rfl⟩ _ ⟨⟨j,B⟩,rfl⟩ f g sep
    apply Commute.symm
    show _ * _ = _ * _
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (hk origin i j A B f g sep v.val).symm
  · exact dense_univ

/-- The packet and the operator representation come from the same
substitution. The positive threshold is the actual projection cutoff. -/
theorem physical_modes {σ : Subst 4} (hσ : σ.InvertiblePisot) [Countable ι]
    (I : ι → Insertion 4) (G : FaceOracle.Field 4) :
    ∃ (β : ℝ) (ℓ : Fin 4 → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap 4 | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (pos : 0 < massGap B)
        (R : Realization B (modeFamily (d := 3) hσ I) pos G),
        (∀ r : ℝ, 0 ≤ r → ((momentumMeasure B).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        (∀ w, inner ℂ (vacuum B pos) (R.ordered w) = response (modeFamily hσ I) w G) ∧
        ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] YangMills.Spacetime, Function.Injective L ∧
          ∀ᶠ k in Filter.atTop, ∀ origin : Addr 4,
            let cut := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
            let place := fun x => L (real (cut.place origin x))
            let fields := fieldSystem pos (generators R (fun i => (k,i)) place)
            fields.LocalCommutativity ∧ fields.Faithful ∧
            Dense (fields.domain : Set (hilbert B).carrier) ∧
            fields.vacuum.val = vacuum B pos ∧ ‖fields.vacuum.val‖ = 1 := by
  obtain ⟨β,ℓ,hb,fin,len,ne,_,loc,_,_,_,_,_,pos,_,_,_,_,_,_,sharp,_⟩ :=
    pisot_spacetime_local (d := 3) (by decide) hσ
  let := nodeFintype fin
  let := Classical.decEq (Node σ β ℓ)
  let B := packet hb fin len
  obtain ⟨R⟩ := realize B (modeFamily (d := 3) hσ I) pos G
  exact ⟨β,ℓ,hb,fin,len,ne,pos,R,sharp,R.moment,mode_fields hσ loc I R⟩

end
end NativePisotInterface

#print axioms NativePisotInterface.mode_fields
#print axioms NativePisotInterface.physical_modes

namespace NativePisotInterface
open Foundations.Substitutions.YangMills.Spectral Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap Foundations.Substitutions.Evolution
open LorentzChart CausalSectors
open scoped InnerProductSpace
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {ι : Type} {P : ι → Probe 4} {F : FaceOracle.Field 4}

theorem tempered_generators (R : Realization C P hp F) {J : Type} (index : J → ι)
    (place : Addr 4 → YangMills.Spacetime)
    (a : (testLabels (generators R index place)).carrier) (v : Full C) :
    Continuous (fun f => (a.val f v).val) := by
  have h := a.property
  generalize a.val = A at *
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨⟨i,S⟩,rfl⟩ := h
    change Continuous (fun f : YangMills.TestFunction =>
      R.smeared (index i) S place (d := 3) f v.val)
    simp only [Realization.smeared,LinearMap.sum_apply,LinearMap.smul_apply]
    apply continuous_finsetSum
    intro x _
    have ev : Continuous (fun f : YangMills.TestFunction => f (place x)) :=
      by
        have e : Continuous (fun b : BoundedContinuousFunction YangMills.Spacetime ℂ => b (place x)) := continuous_eval_const _
        exact e.comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ YangMills.Spacetime ℂ).continuous
    exact ev.smul continuous_const
  | zero => exact continuous_const
  | add A B _ _ ha hb => exact ha.add hb
  | smul c A _ ha => exact (continuous_const (y := c)).smul ha

variable (pos : 0 < massGap C) (S : Set (OperatorTest C))

def wordDomain : Submodule ℂ (Physical C) :=
  Submodule.span ℂ (Set.range fun w => ((fieldSystem pos S).vector w).val)

def ambient (v : wordDomain pos S) : Full C := ⟨v.val,Submodule.mem_top⟩

theorem word_invariant (a : (testLabels S).carrier) (f : YangMills.TestFunction)
    (v : Physical C) (h : v ∈ wordDomain pos S) :
    (a.val f ⟨v,Submodule.mem_top⟩).val ∈ wordDomain pos S := by
  let T := (Full C).subtype.comp ((a.val f).comp (LinearMap.id.codRestrict (Full C)
    (fun _ => Submodule.mem_top)))
  change T v ∈ wordDomain pos S
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w,rfl⟩ := h
    exact Submodule.subset_span ⟨(a,f)::w,rfl⟩
  | zero => rw [map_zero]; exact (wordDomain pos S).zero_mem
  | add _ _ _ _ h j => rw [map_add]; exact (wordDomain pos S).add_mem h j
  | smul c _ _ h => rw [map_smul]; exact (wordDomain pos S).smul_mem c h

def wordFields : YangMills.FieldSystem (hilbert C) (testLabels S) where
  domain := wordDomain pos S
  vacuum := ⟨vacuum C pos,Submodule.subset_span ⟨[],rfl⟩⟩
  field := {
    toFun := fun a => {
      toFun := fun f => {
        toFun := fun v => ⟨(a.val f (ambient pos S v)).val,word_invariant pos S a f _ v.property⟩
        map_add' := fun x y => Subtype.ext (congrArg (fun u : Full C => u.val)
          (map_add (a.val f) (ambient pos S x) (ambient pos S y)))
        map_smul' := fun c x => Subtype.ext (congrArg (fun u : Full C => u.val)
          (map_smul (a.val f) c (ambient pos S x))) }
      map_add' := fun f g => LinearMap.ext fun x => Subtype.ext
        (congrArg (fun A : Module.End ℂ (Full C) => (A (ambient pos S x)).val)
          (map_add a.val f g))
      map_smul' := fun c f => LinearMap.ext fun x => Subtype.ext
        (congrArg (fun A : Module.End ℂ (Full C) => (A (ambient pos S x)).val)
          (map_smul a.val c f)) }
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem word_preserved (w : List ((testLabels S).carrier × YangMills.TestFunction)) :
    ((wordFields pos S).vector w).val = ((fieldSystem pos S).vector w).val := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact congrArg (fun v : Full C => (a.1.val a.2 v).val)
      (show ambient pos S ((wordFields pos S).vector w) =
        (fieldSystem pos S).vector w from Subtype.ext ih)

theorem word_cyclic : (wordFields pos S).domain =
    Submodule.span ℂ (Set.range fun w => ((wordFields pos S).vector w).val) := by
  simp only [word_preserved]
  rfl

theorem word_local (h : (fieldSystem pos S).LocalCommutativity) :
    (wordFields pos S).LocalCommutativity := by
  intro a b f g sep v
  exact Subtype.ext (congrArg (fun u : Full C => u.val) (h a b f g sep (ambient pos S v)))

theorem word_tempered (R : Realization C P hp F) {J : Type} (index : J → ι)
    (place : Addr 4 → YangMills.Spacetime)
    (a : (testLabels (generators R index place)).carrier)
    (v : (wordFields hp (generators R index place)).domain) :
    Continuous fun f => ((wordFields hp (generators R index place)).field a f v).val :=
  tempered_generators R index place a (ambient hp _ v)

end
end NativePisotInterface
#print axioms NativePisotInterface.word_cyclic
#print axioms NativePisotInterface.word_tempered
#print axioms NativePisotInterface.word_local

namespace NativePisotInterface
open Foundations.Substitutions.YangMills.Spectral Foundations.Substitutions.Model
open Foundations.Substitutions.Model.PisotMassGap Foundations.Substitutions.Evolution
open LorentzChart CausalSectors Set
open scoped InnerProductSpace Topology
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {ι : Type} {P : ι → Probe 4} {F : FaceOracle.Field 4}

theorem bump (x : YangMills.Spacetime) (s : Set YangMills.Spacetime) (hs : s ∈ 𝓝 x) :
    ∃ f : YangMills.TestFunction, f x = 1 ∧ ∀ y ∉ s, f y = 0 := by
  obtain ⟨f,hf,hc,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  refine ⟨(hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd),?_,?_⟩
  · change (f x : ℂ) = 1
    rw [hx,Complex.ofReal_one]
  intro y hy
  have z : f y = 0 := Classical.byContradiction fun ne => hy (hf (subset_tsupport f ne))
  change (f y : ℂ) = 0
  rw [z,Complex.ofReal_zero]

theorem encoded_words (R : Realization C P hp F)
    (place : Addr 4 → YangMills.Spacetime) :
    Set.range R.encode ⊆ (wordDomain hp (generators R id place) : Set (Physical C)) := by
  let S := generators R id place
  let D := wordDomain hp S
  have hit (w : List (ι × Addr 4)) : R.ordered w ∈ D := by
    induction w with
    | nil => exact Submodule.subset_span ⟨[],rfl⟩
    | cons a w ih =>
      obtain ⟨f,hf,_⟩ := bump (place a.2) univ Filter.univ_mem
      let label : (testLabels S).carrier :=
        ⟨testOperator R a.1 {a.2} place,Submodule.subset_span ⟨(a.1,{a.2}),rfl⟩⟩
      have h := word_invariant hp S label f _ ih
      change R.smeared a.1 {a.2} place (d := 3) f (R.ordered w) ∈ D at h
      rw [Realization.smeared,Finset.sum_singleton,hf,one_smul] at h
      exact h
  rintro _ ⟨⟨v,hv⟩,rfl⟩
  change R.encode ⟨v,hv⟩ ∈ D
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact R.ordered_eq w ▸ hit w
  | zero => exact (show R.encode 0 ∈ D by rw [map_zero]; exact D.zero_mem)
  | add x y hx hy a b =>
    change R.encode (⟨x,hx⟩ + ⟨y,hy⟩) ∈ D
    rw [map_add]
    exact D.add_mem a b
  | smul c x hx h =>
    change R.encode (c • ⟨x,hx⟩) ∈ D
    rw [map_smul]
    exact D.smul_mem c h

theorem dense_words (R : Realization C P hp F) (dr : DenseRange R.encode)
    (place : Addr 4 → YangMills.Spacetime) :
    Dense (wordDomain hp (generators R id place) : Set (Physical C)) :=
  Dense.mono (encoded_words R place) dr

theorem native_domain [Countable ι] (pos : 0 < massGap C) (G : FaceOracle.Field 4)
    (cut : FaceOracle.Cut 4) (b : Fin 4) (i : ι) (face : P i = faceRead cut b) :
    ∃ R : Realization C P pos G, ∀ place : Addr 4 → YangMills.Spacetime,
      (wordFields pos (generators R id place)).DomainAxioms := by
  obtain ⟨R,dr⟩ := dense_realization C pos P G (face_rank P G cut b i face)
  exact ⟨R,fun place => ⟨vacuum_unit C pos,dense_words R dr place,
    word_cyclic pos _,word_tempered R id place⟩⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.native_domain

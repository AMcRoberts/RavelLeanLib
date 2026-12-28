import ChallengeSpec
import Foundations.Substitutions.YangMills.AdelicVacuum
import research.PisotPoincareInterface

/-! Full Adelic histories on the native mass-shell Hilbert space.
The unit determinant removes only the finite coordinate. The same Haar law,
decoder and cyclicity proof cover both cases.

The instantaneous readings commute in a shared frame. Point sampling cannot
meet the public label grading. Integrating translates keeps translations out
of the labels and gives W0, W1 and W2. The final packet theorem records
the failure of W3 for these integrated sharp history observations. -/
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Evolution.CausalSectors
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (J : JointVacuum C hp μ)

def historyTest (s : Set X) (x : Momentum) : OperatorTest C where
  toFun f := f x • ((J.event s).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top))
  map_add' f g := by rw [add_apply,add_smul]
  map_smul' c f := by rw [smul_apply,smul_assoc]; rfl

def AdjointPair (A B : OperatorTest C) : Prop :=
  ∀ f : YangMills.TestFunction, ∀ u v : Full C,
    ⟪(A f u).val,v.val⟫_ℂ = ⟪u.val,(B (YangMills.conjugateTest f) v).val⟫_ℂ

theorem history_pair {s : Set X} (hs : MeasurableSet s) (x : Momentum) :
    AdjointPair (historyTest J s x) (historyTest J s x) := by
  intro f u v
  change ⟪f x • J.event s u.val,v.val⟫_ℂ =
    ⟪u.val,(starRingEnd ℂ (f x)) • J.event s v.val⟫_ℂ
  rw [inner_smul_left,inner_smul_right,← ContinuousLinearMap.adjoint_inner_right,J.selfAdjoint hs]

theorem AdjointPair.unique {A B D : OperatorTest C}
    (h : AdjointPair A B) (g : AdjointPair A D) : B = D := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro u
  have e := (h (YangMills.conjugateTest f) ⟨u,Submodule.mem_top⟩ v).symm.trans
    (g (YangMills.conjugateTest f) ⟨u,Submodule.mem_top⟩ v)
  have inv : YangMills.conjugateTest (YangMills.conjugateTest f) = f := by
    ext x
    exact star_star (f x)
  rw [inv] at e
  exact e

theorem AdjointPair.add {A B D E : OperatorTest C}
    (h : AdjointPair A B) (g : AdjointPair D E) : AdjointPair (A+D) (B+E) := by
  intro f u v
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,h f,g f]

theorem AdjointPair.scale {A B : OperatorTest C}
    (h : AdjointPair A B) (z : ℂ) : AdjointPair (z • A) (starRingEnd ℂ z • B) := by
  intro f u v
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,h f]

variable {S : Set (OperatorTest C)}
def HasAdjoints (S : Set (OperatorTest C)) : Prop :=
  ∀ A ∈ S, ∃ B ∈ S, AdjointPair A B

theorem adjoints_span (h : HasAdjoints S) (A : (testLabels S).carrier) :
    ∃ B : (testLabels S).carrier, AdjointPair A.val B.val := by
  have mem := A.property
  generalize A.val = D at *
  induction mem using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨B,hb,p⟩ := h A ha
    exact ⟨⟨B,Submodule.subset_span hb⟩,p⟩
  | zero => exact ⟨0,by intro f u v; change ⟪(0 : Physical C),v.val⟫_ℂ = ⟪u.val,(0 : Physical C)⟫_ℂ
                        rw [inner_zero_left,inner_zero_right]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨B,p⟩ := ha
    obtain ⟨D,q⟩ := hb
    exact ⟨B+D,p.add q⟩
  | smul c _ _ ha =>
    obtain ⟨D,q⟩ := ha
    exact ⟨starRingEnd ℂ c • D,q.scale c⟩

def adjointLabels (h : HasAdjoints S) :
    (testLabels S).carrier →ₛₗ[starRingEnd ℂ] (testLabels S).carrier where
  toFun A := (adjoints_span h A).choose
  map_add' A B := Subtype.ext ((adjoints_span h (A+B)).choose_spec.unique
    ((adjoints_span h A).choose_spec.add (adjoints_span h B).choose_spec))
  map_smul' c A := Subtype.ext ((adjoints_span h (c • A)).choose_spec.unique
    ((adjoints_span h A).choose_spec.scale c))

theorem word_adjoint (pos : 0 < massGap C) (h : HasAdjoints S) :
    (wordFields pos S).AdjointAxiom (adjointLabels h) :=
  fun a f x y => (adjoints_span h a).choose_spec f (ambient pos S x) (ambient pos S y)

/-- Moving an event and both of its argument vectors by the same motion
preserves the adjoint identity. -/
theorem transport_pair (pos : 0 < massGap C) {A B : OperatorTest C} (a : Motion)
    (p : AdjointPair A B) : AdjointPair (transport pos a A) (transport pos a B) := by
  let U : Physical C →ₗᵢ[ℂ] Physical C :=
    ⟨(action C pos a).toLinearMap,action_unit C pos a⟩
  have cancel (v : Full C) : onFull pos a (onFull pos a⁻¹ v) = v := by
    rw [← onFull_mul,mul_inv_cancel,onFull_one]
  intro f x y
  have e : testMove a⁻¹ (YangMills.conjugateTest f) =
      YangMills.conjugateTest (testMove a⁻¹ f) := by
    ext z
    change testMove a⁻¹ (YangMills.conjugateTest f) z = star (testMove a⁻¹ f z)
    rw [test_formula,test_formula]
    rfl
  rw [transport_apply,transport_apply,e]
  have move (v w : Full C) : ⟪(onFull pos a v).val,(onFull pos a w).val⟫_ℂ =
      ⟪v.val,w.val⟫_ℂ := U.inner_map_map v.val w.val
  have l (v : Full C) : ⟪(onFull pos a v).val,y.val⟫_ℂ =
      ⟪v.val,(onFull pos a⁻¹ y).val⟫_ℂ := by
    have h := move v (onFull pos a⁻¹ y)
    rwa [cancel] at h
  have r (v : Full C) : ⟪x.val,(onFull pos a v).val⟫_ℂ =
      ⟪(onFull pos a⁻¹ x).val,v.val⟫_ℂ := by
    have h := move (onFull pos a⁻¹ x) v
    rwa [cancel] at h
  rw [l,r,p]

theorem orbit_adjoints (pos : 0 < massGap C) (h : HasAdjoints S) :
    HasAdjoints (orbitLabels pos S) := by
  rintro _ ⟨a,A,hA,rfl⟩
  obtain ⟨B,hB,p⟩ := h A hA
  exact ⟨transport pos a B,⟨a,B,hB,rfl⟩,transport_pair pos a p⟩

section Windows
open SadicGeomContext JointVacuum

variable {d : ℕ} [NeZero d] {F : Family d}
    (K : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (hd : 2 ≤ d) (axis : Fin d)
    (place : Set (ShiftSpace F seq) → Momentum)

def historyGenerators : Set (OperatorTest C) :=
  {A | ∃ U, IsClopen U ∧ historyTest K (decoded seq hd axis U) (place U) = A}

theorem history_adjoints : HasAdjoints (historyGenerators K seq hd axis place) := by
  intro A h
  refine ⟨A,h,?_⟩
  obtain ⟨x,hx,rfl⟩ := h
  exact history_pair K (decoded_meas seq hd axis hx.isOpen.measurableSet) (place x)

theorem history_local :
    (wordFields hp (historyGenerators K seq hd axis place)).LocalCommutativity := by
  apply word_local
  apply locality
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ f g _
  apply Commute.smul_left
  apply Commute.smul_right
  show _ * _ = _ * _
  apply LinearMap.ext
  intro v
  exact Subtype.ext (DFunLike.congr_fun (K.commute (decoded_meas seq hd axis hx.isOpen.measurableSet) (decoded_meas seq hd axis hy.isOpen.measurableSet)).eq v.val)


/-- The continuum insertion uses the entire translated reading. Its
label is a clopen history event, with no extra point parameter. -/
def smearedTest (A : Physical C →L[ℂ] Physical C) : OperatorTest C where
  toFun f := (integrated A f).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top)
  map_add' f g := LinearMap.ext fun v => Subtype.ext (integrated_add A f g v.val)
  map_smul' c f := LinearMap.ext fun v => Subtype.ext (integrated_scale A c f v.val)

theorem fixed_sample (A : Physical C →L[ℂ] Physical C) (pos : 0 < massGap C)
    (t : Momentum) : transport pos (slide t) (smearedTest A) = smearedTest A := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  let u := onFull pos (slide t)⁻¹ v
  let g := testMove (slide t)⁻¹ f
  have eq : onFull pos (slide t) (smearedTest A g u) =
      smearedTest A (testMove (slide t) g) (onFull pos (slide t) u) := by
    apply Subtype.ext
    change action C pos (slide t) (integrated A g u.val) =
      integrated A (testMove (slide t) g) (action C pos (slide t) u.val)
    rw [slide_action,integrated_covariant]
  have back : onFull pos (slide t) u = v := by
    unfold u
    rw [← onFull_mul,mul_inv_cancel,onFull_one]
  have pull : testMove (slide t) g = f := by
    unfold g
    rw [← test_mul,mul_inv_cancel,test_one]
  rw [back,pull] at eq
  exact eq

def readings : Set (OperatorTest C) :=
  {A | ∃ U, IsClopen U ∧ smearedTest (K.event (decoded seq hd axis U)) = A}

theorem readings_countable : (readings K seq hd axis).Countable := by
  have : Countable (TopologicalSpace.Clopens (ShiftSpace F seq)) :=
    TopologicalSpace.Clopens.countable_iff_secondCountable.mpr inferInstance
  let f := fun U : TopologicalSpace.Clopens (ShiftSpace F seq) =>
    smearedTest (K.event (decoded seq hd axis U))
  apply (countable_range f).mono
  rintro _ ⟨U,h,rfl⟩
  exact ⟨⟨U,h⟩,rfl⟩

theorem readings_adjoints : HasAdjoints (readings K seq hd axis) := by
  intro A h
  refine ⟨A,h,?_⟩
  obtain ⟨U,hu,rfl⟩ := h
  intro f x y
  exact integrated_adjoint _ (K.selfAdjoint (decoded_meas seq hd axis hu.isOpen.measurableSet))
    f (YangMills.conjugateTest f) (fun _ => rfl) x.val y.val

theorem history_continuous : ∀ A ∈ readings K seq hd axis, ∀ v : Full C,
    Continuous fun f => (A f v).val := by
  rintro _ ⟨U,_,rfl⟩ v
  exact integrated_continuous _ v.val

theorem history_domain (onto : Function.Surjective K.embed) :
    (wordFields hp (readings K seq hd axis)).DomainAxioms where
  normalizedVacuum := vacuum_unit C hp
  denseDomain := by
    apply K.dense_windows seq hd axis onto
    · exact Submodule.subset_span ⟨[],rfl⟩
    intro x hx
    let A := K.event (decoded seq hd axis x)
    apply integrated_recovers
    intro f
    let a : (testLabels (readings K seq hd axis)).carrier :=
      ⟨smearedTest A,Submodule.subset_span ⟨x,hx,rfl⟩⟩
    exact Submodule.subset_span ⟨[(a,f)],rfl⟩
  cyclicVacuum := word_cyclic hp _
  tempered A v := by
    let x := ambient hp (readings K seq hd axis) v
    change Continuous (fun f => (A.val f x).val)
    have mem := A.property
    generalize A.val = B at *
    induction mem using Submodule.span_induction with
    | mem B hb => exact history_continuous K seq hd axis B hb x
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

def historyTheory :=
  withFields C hp (wordFields hp (orbitLabels hp (readings K seq hd axis)))
    (adjointLabels (orbit_adjoints hp (readings_adjoints K seq hd axis))) (orbitRep hp (readings K seq hd axis))

theorem history_axioms (onto : Function.Surjective K.embed) :
    (historyTheory K seq hd axis).W0 ∧ (historyTheory K seq hd axis).W1 ∧ (historyTheory K seq hd axis).W2 :=
  ⟨w0 C hp _ _ _ rfl,
    ⟨orbit_domain hp _ (history_domain K seq hd axis onto) (history_continuous K seq hd axis),
      word_adjoint hp (orbit_adjoints hp (readings_adjoints K seq hd axis))⟩,
    orbit_w2 hp _ _⟩

end Windows
end
end NativePisotInterface
#print axioms NativePisotInterface.history_local
#print axioms NativePisotInterface.history_axioms

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution LorentzChart CausalSectors
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {d : ℕ} [NeZero d] {F : Family d}
    (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (hd : 2 ≤ d) (axis : Fin d)
    (place : Set (ShiftSpace F seq) → Momentum)

def historyLabel (a : Motion) (A : (testLabels (historyGenerators J seq hd axis place)).carrier) :
    Orbit hp (historyGenerators J seq hd axis place) :=
  orbitRep hp _ a ⟨A.val,Submodule.span_mono (orbit_contains hp _) A.property⟩

/-- A common change of frame preserves commutation, on the larger
invariant domain itself, for arbitrary finite linear combinations. -/
theorem frame_exchange (a : Motion) (A B : (testLabels (historyGenerators J seq hd axis place)).carrier)
    (f g : YangMills.TestFunction) (v : (wordFields hp (orbitLabels hp (historyGenerators J seq hd axis place))).domain) :
    let fields := wordFields hp (orbitLabels hp (historyGenerators J seq hd axis place))
    let label := historyLabel J seq hd axis place a
    fields.field (label A) f (fields.field (label B) g v) =
      fields.field (label B) g (fields.field (label A) f v) := by
  have base : ∀ M ∈ Submodule.span ℂ (historyGenerators J seq hd axis place),
      ∀ D ∈ Submodule.span ℂ (historyGenerators J seq hd axis place),
      Commute (M (testMove a⁻¹ f)) (D (testMove a⁻¹ g)) := by
    intro M hm
    induction hm using Submodule.span_induction with
    | mem M hm =>
      intro D hd
      induction hd using Submodule.span_induction with
      | mem D hd =>
        obtain ⟨x,hx,rfl⟩ := hm
        obtain ⟨y,hy,rfl⟩ := hd
        apply Commute.smul_left
        apply Commute.smul_right
        show _ * _ = _ * _
        apply LinearMap.ext
        intro u
        exact Subtype.ext (DFunLike.congr_fun
          (J.commute (decoded_meas seq hd axis hx.isOpen.measurableSet) (decoded_meas seq hd axis hy.isOpen.measurableSet)).eq u.val)
      | zero => exact Commute.zero_right _
      | add _ _ _ _ h j => exact h.add_right j
      | smul c _ _ h => exact h.smul_right c
    | zero => exact fun _ _ => Commute.zero_left _
    | add _ _ _ _ h j => exact fun D hd => (h D hd).add_left (j D hd)
    | smul c _ _ h => exact fun D hd => (h D hd).smul_left c
  let u : Full C := ⟨v.val, Submodule.mem_top⟩
  have e : transport hp a A.val f (transport hp a B.val g u) =
      transport hp a B.val g (transport hp a A.val f u) := by
    have back (w : Full C) : onFull hp a⁻¹ (onFull hp a w) = w := by
      rw [← onFull_mul,inv_mul_cancel,onFull_one]
    simp only [transport_apply,back]
    exact congrArg (onFull hp a)
      (DFunLike.congr_fun (base _ A.property _ B.property).eq (onFull hp a⁻¹ u))
  exact Subtype.ext (congrArg (fun w : Full C => w.val) e)

theorem history_faithful (onto : Function.Surjective J.embed) :
    (historyTheory J seq hd axis).fields.Faithful := by
  let S := readings J seq hd axis
  let D := wordDomain hp (orbitLabels hp S)
  have dense : Dense (D : Set (Physical C)) :=
    (history_axioms J seq hd axis onto).2.1.domain.denseDomain
  intro label ne
  by_contra zero
  let A : Orbit hp S := label
  apply ne
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  have cont : Continuous fun v : Physical C => (A.val f ⟨v,Submodule.mem_top⟩).val := by
    have h := A.property
    generalize A.val = M at *
    induction h using Submodule.span_induction with
    | mem M h =>
      obtain ⟨a,B,⟨x,_,rfl⟩,rfl⟩ := h
      exact (action C hp a).continuous.comp
        ((integrated (J.event (decoded seq hd axis x)) (testMove a⁻¹ f)).continuous.comp
          (action C hp a⁻¹).continuous)
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h
  have eq : (historyTheory J seq hd axis).fields.field label f = 0 :=
    Classical.byContradiction fun h => zero ⟨f,h⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have cl := isClosed_eq cont (continuous_const (y := (0 : Physical C)))
  apply cl.closure_subset_iff.mpr _ (dense v.val)
  intro y h
  exact congrArg (fun w : D => w.val) (DFunLike.congr_fun eq ⟨y,h⟩)


end
end NativePisotInterface

#print axioms NativePisotInterface.frame_exchange

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Cardinal
noncomputable section

/-- The countable grading required by Hierarchy.Reconstructed.covers
bounds the algebraic dimension of the entire label space. -/
theorem graded_rank {E : Type} [AddCommGroup E] [Module ℂ E]
    (D : ℕ → Type) [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℂ (D k)]
    [∀ k, FiniteDimensional ℂ (D k)] (toLabel : ∀ k, D k →ₗ[ℂ] E)
    (covers : Function.Surjective (fun x : Σ k, D k => toLabel x.1 x.2)) :
    Module.rank ℂ E ≤ ℵ₀ := by
  let b (k) := Module.finBasis ℂ (D k)
  let U := ⋃ k, Set.range fun i => toLabel k (b k i)
  have count : U.Countable := countable_iUnion fun k => countable_range _
  have all : Function.Surjective (Submodule.span ℂ U).subtype := by
    intro x
    obtain ⟨⟨k,v⟩,rfl⟩ := covers x
    refine ⟨⟨toLabel k v,?_⟩,rfl⟩
    rw [← (b k).sum_repr v,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_iUnion.mpr ⟨k,i,rfl⟩))
  have le : Module.rank ℂ E ≤ Module.rank ℂ (Submodule.span ℂ U) := by
    simpa using (Submodule.span ℂ U).subtype.lift_rank_le_of_surjective all
  exact le.trans ((rank_span_le _).trans count.le_aleph0)

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {d : ℕ} [NeZero d] {F : Family d}
    (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (hd : 2 ≤ d) (axis : Fin d)
    (place : Set (ShiftSpace F seq) → Momentum)

local notation "S" => historyGenerators J seq hd axis place

/-- Translating even the sure event gives point evaluations at every
location. This tests the actual choice of test-function sampling. -/
theorem translated_evaluation (y : Momentum) :
    ∃ A : Orbit hp S, ∀ f : YangMills.TestFunction,
      (A.val f ⟨vacuum C hp,Submodule.mem_top⟩).val = f y • vacuum C hp := by
  let x := place univ
  let a := slide (y-x)
  have m : historyTest J univ x ∈ S :=
    ⟨univ,isClopen_univ,by rw [decoded,preimage_univ]⟩
  let G : (testLabels S).carrier := ⟨_,Submodule.subset_span m⟩
  refine ⟨historyLabel J seq hd axis place a G,?_⟩
  intro f
  let v : Full C := ⟨vacuum C hp,Submodule.mem_top⟩
  have fixed : onFull hp a⁻¹ v = v := Subtype.ext (action_vacuum C hp _)
  have test : testMove a⁻¹ f x = f y := by
    rw [test_formula]
    change f (((((1 : Frameˣ)⁻¹)⁻¹).val) (x - -(((1 : Frameˣ)⁻¹).val (y-x)))) = _
    rw [inv_one,inv_one,sub_neg_eq_add]
    change f (x+(y-x)) = _
    rw [add_sub_cancel]
  change (transport hp a (historyTest J univ x) f v).val = _
  rw [transport_apply,fixed]
  change action C hp a (testMove a⁻¹ f x • J.event univ (vacuum C hp)) = _
  have sure : J.event univ (vacuum C hp) = vacuum C hp := by
    rw [← J.initial,J.apply_event,full]
    rfl
  rw [test,sure,map_smul,action_vacuum]

theorem evaluation_rank {E H : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup H] [Module ℂ H] (T : YangMills.TestFunction → E →ₗ[ℂ] H)
    (v : H) (nv : v ≠ 0) (ev : ∀ x : Momentum, ∃ A, ∀ f, T f A = f x • v) :
    ℵ₀ < Module.rank ℂ E := by
  let y (r : ℝ) : Momentum := WithLp.toLp 2 fun _ => r
  have inj : Function.Injective y := fun _ _ h => congrArg (fun x : Momentum => x 0) h
  choose A value using fun r => ev (y r)
  have li : LinearIndependent ℂ A := by
    apply linearIndependent_iff'.mpr
    intro s c h i hi
    let U := y '' (↑(s.erase i) : Set ℝ)
    have off : y i ∉ U := by
      rintro ⟨j,hj,e⟩
      exact (Finset.mem_erase.mp hj).1 (inj e)
    obtain ⟨f,hf,hz⟩ := bump (y i) Uᶜ
      (((s.erase i).finite_toSet.image y).isClosed.isOpen_compl.mem_nhds off)
    let eval := T f
    have e := congrArg eval h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at e
    · rw [map_smul,show eval (A i) = _ from value i f,hf,one_smul] at e
      exact (smul_eq_zero.mp e).resolve_right nv
    intro j hj ne
    have z := hz (y j) (fun h => h ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,rfl⟩)
    rw [map_smul,show eval (A j) = _ from value j f,z,zero_smul,smul_zero]
  exact Cardinal.aleph0_lt_mk.trans_le li.cardinal_le_rank


theorem point_label_rank : ℵ₀ < Module.rank ℂ (Orbit hp S) := by
  let eval (f : YangMills.TestFunction) : Orbit hp S →ₗ[ℂ] Physical C :=
    { toFun := fun B => (B.val f ⟨vacuum C hp,Submodule.mem_top⟩).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have nv : vacuum C hp ≠ 0 := norm_ne_zero_iff.mp ((vacuum_unit C hp).trans_ne one_ne_zero)
  exact @evaluation_rank (Orbit hp S) (Physical C) (testLabels (orbitLabels hp S)).addCommGroup (testLabels (orbitLabels hp S)).module _ _
    eval (vacuum C hp) nv (translated_evaluation J seq hd axis place)

/-- This specific point-evaluation label space cannot be the covered
space in the public hierarchy, for any choice of field grading. -/
theorem point_label_obstruction {g : YangMills.GaugeGroup} {w : YangMills.WilsonFamily g}
    (T : YangMills.Hierarchy w) (same : T.labels = testLabels (orbitLabels hp S)) :
    ¬ T.Reconstructed := by
  intro h
  let size := fun B : YangMills.FieldLabels => Module.rank ℂ B.carrier
  have low : size T.labels ≤ ℵ₀ := graded_rank T.Field T.toLabel h.covers
  rw [same] at low
  exact (point_label_rank J seq hd axis place).not_ge low

end
end NativePisotInterface
#print axioms NativePisotInterface.graded_rank
#print axioms NativePisotInterface.point_label_rank

#print axioms NativePisotInterface.point_label_obstruction


namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec.AdelicSadic SadicGeomContext JointVacuum Filter
open scoped InnerProductSpace Classical Topology ENNReal
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] (hp : 0 < massGap C)

theorem reflected_spectrum (v w : Physical C)
    (re : ∀ t, ⟪v,translation (law C) (-t) v⟫_ℂ = ⟪w,translation (law C) t w⟫_ℂ) :
    v ∈ ℂ ∙ vacuum C hp := by
  let μ := diagonal (law C) v
  have := Foundations.Substitutions.YangMills.Spectral.finite (law C) v
  have := Foundations.Substitutions.YangMills.Spectral.finite (law C) w
  have symm : μ.map (fun p => -p) = diagonal (law C) w := by
    apply Measure.ext_of_charFun
    funext t
    have h : charFun (μ.map (fun p => -p)) t = charFun μ (-t) := by
      change (∫ p, wave t p ∂μ.map (fun p => -p)) = ∫ p, wave (-t) p ∂μ
      have cont : Continuous (wave t) := by
        rw [show wave t = (fun p => wave p t) from funext fun p => by rw [wave,wave,real_inner_comm]]
        exact wave_cont t
      rw [integral_map measurable_neg.aemeasurable cont.aestronglyMeasurable]
      simp only [wave,inner_neg_left,inner_neg_right]
    rw [h,representation,representation]
    exact re t
  have energy_support (x : Physical C) : ∀ᵐ p ∂diagonal (law C) x, p ∈ cone := by
    rw [ae_iff]
    change diagonal (law C) x coneᶜ = 0
    have h := diagonal_identity (law C) cone_closed.measurableSet.compl x
    rw [positive_energy,zero_apply,inner_zero_right] at h
    have := Foundations.Substitutions.YangMills.Spectral.finite (law C) x
    exact (ENNReal.toReal_eq_zero_iff _).mp (Complex.ofReal_eq_zero.mp h) |>.resolve_right
      (measure_ne_top _ _)
  have opposite : ∀ᵐ p ∂μ, -p ∈ cone := by
    have h : ∀ᵐ p ∂μ.map (fun p => -p), p ∈ cone := by rw [symm]; exact energy_support w
    exact ae_of_ae_map measurable_neg.aemeasurable h
  have zero : ∀ᵐ p ∂μ, p = 0 := by
    filter_upwards [energy_support v,opposite] with p a b
    have c : ‖space p‖ ≤ energy p := a
    change ‖-space p‖ ≤ -energy p at b
    rw [norm_neg] at b
    have e := le_antisymm (neg_nonneg.mp ((norm_nonneg _).trans b)) ((norm_nonneg _).trans c)
    have z := norm_le_zero_iff.mp (c.trans e.le)
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact e
    · exact congrArg (fun q : Spatial => q j) z
  apply Submodule.mem_span_singleton.mpr
  apply vacuum_unique C hp v
  intro t
  have eq : charFun μ t = charFun μ 0 := by
    rw [charFun_apply,charFun_apply]
    exact integral_congr_ae (zero.mono fun p h => by simp [h])
  change charFun (diagonal (law C) v) t = charFun (diagonal (law C) v) 0 at eq
  rw [representation,representation,translation_zero,ContinuousLinearMap.id_apply] at eq
  have eq' : ⟪translation (law C) t v,v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← inner_conj_symm,eq,inner_conj_symm]
  have unit : ⟪translation (law C) t v,translation (law C) t v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      show ‖translation (law C) t v‖ = ‖v‖ from move_norm _ _ _]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,eq,eq',unit,sub_self]

private theorem real_spectrum (v : Physical C)
    (re : ∀ t, (⟪v,translation (law C) t v⟫_ℂ).im = 0) :
    v ∈ ℂ ∙ vacuum C hp := by
  apply reflected_spectrum hp v v
  intro t
  rw [← representation, charFun_neg, representation]
  exact Complex.conj_eq_iff_im.mpr (re t)

private theorem spacelike_difference (t : Momentum) :
    ∃ a b : Momentum, square a < 0 ∧ square b < 0 ∧ t = b - a := by
  let u : Momentum := EuclideanSpace.single 0 (1 : ℝ)
  have hz : energy u = 0 := by
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.last 3) = 0
    simp [Fin.last]
  have hn : space u ≠ 0 := by
    intro h
    have e := congrArg (fun z : Spatial => z 0) h
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.castSucc (0 : Fin 3)) = 0 at e
    simp at e
  have neg : square u < 0 := by
    rw [square,hz,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
    exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, square (r • t + u) < 0 := by
    have c : Continuous fun r : ℝ => square (r • t + u) :=
      cs.comp ((continuous_id.smul continuous_const).add continuous_const)
    exact c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using neg))
  obtain ⟨r,hr,h⟩ := (near.and self_mem_nhdsWithin).exists
  have rn : r ≠ 0 := ne_of_gt (show 0 < r from h)
  have scale (p : Momentum) (hp : square p < 0) : square (r⁻¹ • p) < 0 := by
    change (r⁻¹ * energy p)^2 - ‖r⁻¹ • space p‖^2 < 0
    rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,← mul_sub]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (inv_ne_zero rn)) hp
  exact ⟨_,_,scale _ neg,scale _ hr,by rw [smul_add,inv_smul_smul₀ rn,add_sub_cancel_right]⟩


theorem flip_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (h : (⟪x,y⟫_ℂ).im = 0) : (⟪y,x⟫_ℂ).im = 0 := by
  rw [← inner_conj_symm,Complex.conj_im,h,neg_zero]

private theorem real_total {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type} (a : ι → H)
    (total : ∀ z : H, (∀ i, ⟪a i,z⟫_ℂ = 0) → z = 0)
    (pair : ∀ i j, (⟪a i,a j⟫_ℂ).im = 0) (x y : H)
    (hx : ∀ i, (⟪a i,x⟫_ℂ).im = 0) (hy : ∀ i, (⟪a i,y⟫_ℂ).im = 0) :
    (⟪x,y⟫_ℂ).im = 0 := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  let K := (Submodule.span ℝ (range a)).topologicalClosure
  have hclosed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  let _ := hclosed.completeSpace_coe
  have extend (z : H) (hz : ∀ i, (⟪a i,z⟫_ℂ).im = 0) (w : H) (hw : w ∈ K) :
      (⟪z,w⟫_ℂ).im = 0 := by
    let f := Complex.imCLM.comp ((innerSL ℂ z).restrictScalars ℝ)
    have le : K ≤ f.toLinearMap.ker := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.isClosed_ker
      rintro _ ⟨i,rfl⟩
      exact flip_real (hz i)
    exact le hw
  let p := K.starProjection x
  have pm : p ∈ K := (K.orthogonalProjectionOnto x).property
  have xp : x-p = 0 := by
    apply total
    intro i
    have orth : ⟪a i,x-p⟫_ℝ = 0 :=
      (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i)))
    rw [real_inner_eq_re_inner ℂ] at orth
    apply Complex.ext
    · exact orth
    · rw [inner_sub_right,Complex.sub_im,hx,extend (a i) (fun j => pair j i) p pm,sub_self]
      rfl
  exact flip_real (extend y hy x ((sub_eq_zero.mp xp).symm ▸ pm))

theorem recover_real (A : Physical C →L[ℂ] Physical C) (v w : Physical C)
    (U : Set Momentum) (op : IsOpen U)
    (read : ∀ f : YangMills.TestFunction, YangMills.conjugateTest f = f →
      tsupport f ⊆ U → (⟪w,integrated A f v⟫_ℂ).im = 0)
    (x : Momentum) (hx : x ∈ U) : (⟪w,displaced A x v⟫_ℂ).im = 0 := by
  let Q := Complex.imCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
  let g := fun t => Q (displaced A t v)
  have cg : Continuous g := Q.continuous.comp (displaced_cont A v)
  have h : ∀ᵐ t ∂volume, t ∈ U → g t = 0 := by
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cg.locallyIntegrable.locallyIntegrableOn U)
    intro f smooth compact sub
    let a : YangMills.TestFunction := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp smooth)
    have same : YangMills.conjugateTest a = a := by
      ext t
      exact Complex.conj_ofReal (f t)
    have supp : tsupport a ⊆ U := by
      apply Subset.trans (closure_mono _) sub
      intro t ht h0
      exact ht ((congrArg Complex.ofReal h0).trans Complex.ofReal_zero)
    have eq : Q (integrated A a v) = 0 := read a same supp
    rw [integrated_apply,← Q.integral_comp_comm (smear_integrable A a v)] at eq
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
    change f t • _ = Q ((f t : ℂ) • _)
    rw [Complex.coe_smul,map_smul]
  have e : g =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' op.measurableSet).mpr h
  exact Measure.eqOn_of_ae_eq e cg.continuousOn continuousOn_const
    (by rw [op.interior_eq]; exact subset_closure) hx


variable {d : ℕ} [NeZero d] {F : Family d}
    (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (hd : 2 ≤ d) (axis : Fin d)

local notation "Ω" => vacuum C hp
local notation "W" => ShiftSpace F seq
local notation "T" => historyTheory J seq hd axis
local notation "E" => fun s : Set W => J.event (decoded seq hd axis s)

private theorem vacuum_pair_real (loc : (T).W3)
    (s r : Set W) (hs : IsClopen s) (hr : IsClopen r)
    (t : Momentum) (ht : square t < 0) :
    (⟪(E s) Ω,translation (law C) t ((E r) Ω)⟫_ℂ).im = 0 := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.2 - p.1) < 0} :=
    isOpen_lt (cs.comp (continuous_snd.sub continuous_fst)) continuous_const
  obtain ⟨U,V,hu,zu,hv,tv,sep⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show ((0:Momentum),t) ∈ _ from by change square (t-0) < 0; rwa [sub_zero]))
  let A := E s
  let B := E r
  let base := readings J seq hd axis
  have lift (D : OperatorTest C) (h : D ∈ base) : D ∈ Submodule.span ℂ (orbitLabels hp base) :=
    Submodule.subset_span (orbit_contains hp base h)
  let a : Orbit hp base := ⟨smearedTest A,lift _ ⟨s,hs,rfl⟩⟩
  let b : Orbit hp base := ⟨smearedTest B,lift _ ⟨r,hr,rfl⟩⟩
  have both (f g : YangMills.TestFunction) (rf : YangMills.conjugateTest f = f)
      (rg : YangMills.conjugateTest g = g) (sf : tsupport f ⊆ U) (sg : tsupport g ⊆ V) :
      (⟪integrated A f Ω,integrated B g Ω⟫_ℂ).im = 0 := by
    have spaced : YangMills.FieldSystem.SpacelikeSeparated f g := by
      intro x hx y hy
      have h : square (y-x) < 0 := sep (show (x,y) ∈ U ×ˢ V from ⟨sf hx,sg hy⟩)
      change Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare (d := 3) (x-y) < 0
      rw [← neg_sub,Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare_neg]
      exact h
    have eq : integrated A f (integrated B g Ω) = integrated B g (integrated A f Ω) :=
      congrArg (fun v : (T).fields.domain => v.val) (loc.locality a b f g spaced (T).fields.vacuum)
    have sa : A.adjoint = A := J.selfAdjoint (decoded_meas seq hd axis hs.isOpen.measurableSet)
    have sb : B.adjoint = B := J.selfAdjoint (decoded_meas seq hd axis hr.isOpen.measurableSet)
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm,integrated_adjoint B sb g g
      (fun x => congrArg (fun h : YangMills.TestFunction => h x) rg.symm),
      integrated_adjoint A sa f f
      (fun x => congrArg (fun h : YangMills.TestFunction => h x) rf.symm),eq]
  have atZero : displaced A 0 Ω = A Ω := by
    simp only [displaced,ContinuousLinearMap.comp_apply,neg_zero,translation_zero,
      ContinuousLinearMap.id_apply]
  have atT : displaced B t Ω = translation (law C) t (B Ω) := by
    rw [displaced,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,vacuum_fixed]
  change (⟪A Ω,translation (law C) t (B Ω)⟫_ℂ).im = 0
  rw [← atT,← atZero]
  refine recover_real B Ω _ V hv ?_ t tv
  intro g rg sg
  apply flip_real
  refine recover_real A Ω _ U hu ?_ 0 zu
  exact fun f rf sf => flip_real (both f g rf rg sf sg)


/-- A total family of decoded events necessarily has a non-real
translation coefficient at a spacelike displacement. No sampling rule
or choice of larger label algebra enters the proof. -/
theorem history_nonreal (onto : Function.Surjective J.embed) :
    ¬ ∀ (s r : Set W), IsClopen s → IsClopen r → ∀ t : Momentum, square t < 0 →
      (⟪(E s) Ω,translation (law C) t ((E r) Ω)⟫_ℂ).im = 0 := by
  intro all
  let I := {s : Set W // IsClopen s}
  let v := fun i : I => (E i.val) Ω
  have total (D : Submodule ℂ (Physical C)) (h : ∀ i, v i ∈ D) :
      Dense (D : Set (Physical C)) := by
    apply J.dense_windows seq hd axis onto D
    · have mem := h ⟨univ,isClopen_univ⟩
      change J.event (decoded seq hd axis univ) Ω ∈ D at mem
      rw [decoded,preimage_univ,← J.initial,J.apply_event,full,
        ContinuousLinearMap.id_apply,J.initial] at mem
      exact mem
    exact fun U hs => D.le_topologicalClosure (h ⟨U,hs⟩)
  have separates (z : Physical C) (hz : ∀ i, ⟪v i,z⟫_ℂ = 0) : z = 0 := by
    let f := innerSL ℂ z
    have dense := total f.toLinearMap.ker (fun i => inner_eq_zero_symm.mp (hz i))
    have e := f.isClosed_ker.closure_subset (dense z)
    exact inner_self_eq_zero (𝕜 := ℂ) |>.mp e
  have pair (i j : I) : (⟪v i,v j⟫_ℂ).im = 0 := by
    have h := decoded_meas seq hd axis i.property.isOpen.measurableSet
    have g := decoded_meas seq hd axis j.property.isOpen.measurableSet
    change (⟪J.event _ Ω,J.event _ Ω⟫_ℂ).im = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,J.selfAdjoint h,
      ← ContinuousLinearMap.comp_apply,J.joint h g,J.expectation (h.inter g)]
    rfl
  have trapped (i : I) : v i ∈ ℂ ∙ Ω := by
    apply real_spectrum hp
    intro t
    obtain ⟨a,b,ha,hb,rfl⟩ := spacelike_difference t
    have reality (s : Momentum) (hs : square s < 0) (j : I) :
        (⟪v j,translation (law C) s (v i)⟫_ℂ).im = 0 :=
      all _ _ j.property i.property s hs
    have h := real_total v separates pair _ _ (reality a ha) (reality b hb)
    rwa [translated_inner,← ContinuousLinearMap.comp_apply,translation_add,
      add_comm (-a),← sub_eq_add_neg] at h
  have dense := total (ℂ ∙ Ω) trapped
  obtain ⟨w,li⟩ := independent_packets C hp
  have mem := (ℂ ∙ Ω).closed_of_finiteDimensional.closure_subset (dense (w 0).val)
  have h := ((ℂ ∙ Ω).mem_orthogonal _).mp (w 0).property _ mem
  exact li.ne_zero 0 (Subtype.ext (inner_self_eq_zero.mp h))

/-- Sharp joint-history events give a total family of vectors with real
pairwise inner products. For the spacetime integral of their translation
orbits, locality would propagate reality to all translation coefficients.
The forward spectrum would then force every event vector into the vacuum
line. This concerns this particular choice of insertions only. -/
theorem integrated_history_obstruction (onto : Function.Surjective J.embed) :
    ¬ (T).W3 := by
  intro loc
  exact history_nonreal hp J seq hd axis onto (vacuum_pair_real hp J seq hd axis loc)

theorem full_packet_obstruction {g : YangMills.GaugeGroup} {w : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy w) (onto : Function.Surjective J.embed)
    (ident : HEq H.theory (T)) (sameH : H.H = hilbert C)
    (sameL : H.labels = testLabels (orbitLabels hp (readings J seq hd axis)))
    (order : ℕ → ℕ) : ¬ H.Properties order := by
  intro h
  apply integrated_history_obstruction hp J seq hd axis onto
  have transfer : ∀ (space : YangMills.HilbertSpace) (labels : YangMills.FieldLabels)
      (theory : YangMills.WightmanTheory space labels), space = hilbert C →
      labels = testLabels (orbitLabels hp (readings J seq hd axis)) →
      HEq theory (T) → theory.W3 → (T).W3 := by
    intro space labels theory e f
    subst space
    subst labels
    intro same w3
    exact eq_of_heq same ▸ w3
  exact transfer _ _ H.theory sameH sameL ident h.reconstruction.axioms.w3

end
end NativePisotInterface
#print axioms NativePisotInterface.integrated_history_obstruction
#print axioms NativePisotInterface.full_packet_obstruction

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext
noncomputable section

/-- A stationary directive in the project's general common-matrix theorem.
All entries are taken from the same packet witnesses. -/
def stationary {τ : Subst 4} {β : ℝ} {ℓ : Fin 4 → ℝ}
    (hτ : τ.InvertiblePisot) (p : IsPisotPoly τ.mat.charpoly β)
    (len : τ.LengthVec β ℓ) : Family 4 where
  ι := Unit
  subst := fun _ => τ
  mat := τ.mat
  beta := β
  ell := ℓ
  same_mat := fun _ => rfl
  nonsingular := hτ.1
  pisot := p
  lengths := fun _ => len

theorem adelic_packet {τ : Subst 4} (hτ : τ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin 4 → ℝ) (hb : 1 ≤ β)
      (finite : {o : Overlap 4 | τ.RealOverlap β ℓ o}.Finite)
      (len : τ.LengthVec β ℓ) (p : IsPisotPoly τ.mat.charpoly β),
      letI := nodeFintype finite
      letI := Classical.decEq (Node τ β ℓ)
      let B := packet hb finite len
      let family := stationary hτ p len
      let ctx := canonicalCtx family
      ∃ (_ : Nonempty B.NC) (pos : 0 < massGap B)
        (K : JointVacuum B pos ctx.haar),
        Function.Surjective K.embed ∧
        (τ.mat.det.natAbs = 1 → ∀ x : Ambient τ.mat, ctx.project x = ctx.project (x.1,0)) ∧
        (∀ r : ℝ, 0 ≤ r → ((momentumMeasure B).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        ∀ (seq : ℕ → family.ι) (axis : Fin 4) (loc : Set (ShiftSpace family seq) → Momentum),
          let base := historyGenerators K seq (by decide) axis loc
          let T := historyTheory K seq (by decide) axis
          (wordFields pos base).AdjointAxiom (adjointLabels (history_adjoints K seq (by decide) axis loc)) ∧
          (wordFields pos base).LocalCommutativity ∧ T.W0 ∧ T.W1 ∧ T.W2 ∧ T.fields.Faithful ∧ ¬ T.W3 := by
  obtain ⟨β,ℓ,hb,fin,len,ne,_,⟨b,p,h⟩,_,pos,_⟩ :=
    Foundations.Substitutions.YangMills.pisot_measure_and_gap_with (by decide : 2 ≤ 4) hτ
      (fun l => ∃ b, IsPisotPoly τ.mat.charpoly b ∧ τ.LengthVec b l)
      (fun b l p h => ⟨b,p,h⟩)
  have same : b = β := mul_left_cancel₀ (len.1 0).ne' ((h.2 0).trans (len.2 0).symm)
  subst b
  let := nodeFintype fin
  let := Classical.decEq (Node τ β ℓ)
  let B := packet hb fin len
  let family := stationary hτ p len
  obtain ⟨K,onto⟩ := joint_vacuum B pos family (by decide)
  refine ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,unit_corner family,?_,?_⟩
  · intro r hr
    exact exact_gap B pos hr
  intro u i loc base T
  obtain ⟨w0,w1,w2⟩ := history_axioms K u (by decide) i onto
  exact ⟨word_adjoint pos _,history_local K u (by decide) i loc,w0,w1,w2,
    history_faithful K u (by decide) i onto,
    integrated_history_obstruction pos K u (by decide) i onto⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.adelic_packet

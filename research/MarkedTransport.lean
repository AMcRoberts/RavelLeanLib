import research.ResidueTransport
import Foundations.Substitutions.AdelicSadic.PrimeReadback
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
    (seq : ℕ → F.ι) (axis : Fin 4)

local notation "W" => ShiftSpace F seq
local notation "Op" => Physical C →L[ℂ] Physical C
local notation "Test" => YangMills.TestFunction
local notation "Ω" => vacuum C hp
local notation "S" => Direct.shiftPhase J
local notation "E" => (fun s : Set W => J.event (decoded seq (by decide) axis s))
local notation "z" => (fun t : ℤ => t • SadicGeomContext.project (canonicalCtx F)
  (SadicGeomContext.tick (canonicalCtx F) axis))

def mark (t : ℤ) (i : Fin 4) : Set W := {w | w.val t = i}
theorem mark_open (t : ℤ) (i : Fin 4) : IsClopen (mark seq t i) :=
  (isClopen_discrete ({i} : Set (Fin 4))).preimage
    ((continuous_apply t).comp continuous_subtype_val)

/-- The same integer selects the observed coordinate and the Adelic orbit step. -/
def markedStep (t : ℤ) (i : Fin 4) : Op :=
  (S (z t)).comp (E (initial seq i))

local notation "A" => markedStep J seq axis

theorem mark_compatibility (onto : Function.Surjective J.embed) (t : ℤ) (i : Fin 4) :
    A t i = (E (mark seq t i)).comp (S (z t)) :=
  Gate.letter_shift J seq axis onto t i

theorem mark_reverse (onto : Function.Surjective J.embed) (t : ℤ) (i : Fin 4) :
    (A t i).adjoint = (E (initial seq i)).comp (S (-(z t))) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,markedStep,ContinuousLinearMap.comp_apply,
    Direct.reverse_inner J onto,← ContinuousLinearMap.adjoint_inner_right,
    J.selfAdjoint (decoded_meas seq (by decide) axis (initial_clopen seq i).isOpen.measurableSet)]
  rfl

theorem mark_products (onto : Function.Surjective J.embed) (t : ℤ) (i : Fin 4)
    (v : Physical C) :
    A t i ((A t i).adjoint v) = E (mark seq t i) v ∧
    (A t i).adjoint (A t i v) = E (initial seq i) v := by
  have idemp (u : Physical C) : E (initial seq i) (E (initial seq i) u) = E (initial seq i) u := by
    have m := decoded_meas seq (by decide) axis (initial_clopen seq i).isOpen.measurableSet
    rw [Gate.event_product J m m,inter_self]
  have cancel : S (z t) (S (-(z t)) v) = v := by
    have h := Direct.reverse_shift J onto (-(z t)) v
    rwa [show - -(z t) = z t from neg_neg (z t)] at h
  rw [mark_reverse J seq axis onto]
  constructor
  · change S (z t) (E (initial seq i) (E (initial seq i) (S (-(z t)) v))) = _
    rw [idemp]
    change A t i (S (-(z t)) v) = _
    rw [mark_compatibility J seq axis onto,ContinuousLinearMap.comp_apply,cancel]
  · change E (initial seq i) (S (-(z t)) (S (z t) (E (initial seq i) v))) = _
    rw [Direct.reverse_shift J onto,idemp]

def markedSet : Set (OperatorTest C) := {B | ∃ (t : ℤ) (i : Fin 4),
  B = smearedTest (A t i) ∨ B = smearedTest (A t i).adjoint}

local notation "R" => markedSet J seq axis

theorem smeared_pair (B : Op) : AdjointPair (smearedTest B) (smearedTest B.adjoint) := by
  intro f u v
  let g := YangMills.conjugateTest f
  change ⟪integrated B f u.val,v.val⟫_ℂ = ⟪u.val,integrated B.adjoint g v.val⟫_ℂ
  rw [integrated_apply,integrated_apply,← inner_conj_symm,
    ← integral_inner (smear_integrable B f u.val),← integral_conj,
    ← integral_inner (smear_integrable B.adjoint g v.val)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [inner_conj_symm,inner_smul_left,inner_smul_right]
  simp only [displaced,ContinuousLinearMap.comp_apply]
  rw [translated_inner,← ContinuousLinearMap.adjoint_inner_right,translated_inner (-s) u.val,neg_neg]
  rfl

theorem marked_adjoints : HasAdjoints R := by
  rintro B ⟨t,i,h|h⟩ <;> subst B
  · exact ⟨_,⟨t,i,Or.inr rfl⟩,smeared_pair (A t i)⟩
  · have h := smeared_pair (A t i).adjoint
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact ⟨_,⟨t,i,Or.inl rfl⟩,h⟩

theorem marked_continuous : ∀ B ∈ R, ∀ v : Full C, Continuous fun f => (B f v).val := by
  rintro B ⟨t,i,h|h⟩ v <;> subst B
  · exact integrated_continuous (A t i) v.val
  · exact integrated_continuous (A t i).adjoint v.val


theorem marked_domain (onto : Function.Surjective J.embed) :
    (wordFields hp R).DomainAxioms where
  normalizedVacuum := vacuum_unit C hp
  denseDomain := by
    let H := wordDomain hp R
    let K := H.topologicalClosure
    let stable := fun B : Op => ∀ v ∈ K, B v ∈ K
    have preserved (B : Op) (mem : smearedTest B ∈ R) : stable B := by
      intro v hv
      have closed : IsClosed (B ⁻¹' (K : Set (Physical C))) :=
        H.isClosed_topologicalClosure.preimage B.continuous
      refine closed.closure_subset_iff.mpr ?_ hv
      intro u hu
      change B u ∈ H.topologicalClosure
      apply integrated_recovers
      exact fun f => word_invariant hp R ⟨_,Submodule.subset_span mem⟩ f u hu
    have windows (X : Set W) (hx : IsClopen X) : stable (E X) := by
      apply clopen_from_letters seq (fun Y => stable (E Y)) _ _ _ _ X hx
      · intro v hv
        change J.event (_ ⁻¹' (univ : Set W)) v ∈ K
        rw [preimage_univ,Gate.full_event J onto]
        exact hv
      · intro Y hy h v hv
        have e : E Yᶜ = 1 - E Y := Gate.compl_event J onto
          (decoded_meas seq (by decide) axis hy.isOpen.measurableSet)
        rw [e]
        exact K.sub_mem hv (h v hv)
      · intro Y Z hy hz y w v hv
        have eq := Gate.event_product J
          (decoded_meas seq (by decide) axis hy.isOpen.measurableSet)
          (decoded_meas seq (by decide) axis hz.isOpen.measurableSet) v
        exact eq ▸ y _ (w v hv)
      · intro t i v hv
        change E (mark seq t i) v ∈ K
        rw [← (mark_products J seq axis onto t i v).1]
        exact preserved _ ⟨t,i,Or.inl rfl⟩ _ (preserved _ ⟨t,i,Or.inr rfl⟩ v hv)
    have vac : Ω ∈ H := Submodule.subset_span ⟨[],rfl⟩
    exact J.dense_windows seq (by decide) axis onto H vac
      (fun X hx => windows X hx Ω (H.le_topologicalClosure vac))
  cyclicVacuum := word_cyclic hp R
  tempered B v := by
    let x := ambient hp R v
    change Continuous (fun f => (B.val f x).val)
    have mem := B.property
    generalize B.val = D at *
    induction mem using Submodule.span_induction with
    | mem D hd => exact marked_continuous J seq axis D hd x
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

def markedTheory :=
  withFields C hp (wordFields hp (orbitLabels hp R))
    (adjointLabels (orbit_adjoints hp (marked_adjoints J seq axis))) (orbitRep hp R)

theorem marked_laws (onto : Function.Surjective J.embed) :
    let T := markedTheory J seq axis
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.W1 ∧ T.W2 :=
  ⟨rfl,w0 C hp _ _ _ rfl,
    ⟨orbit_domain hp _ (marked_domain J seq axis onto) (marked_continuous J seq axis),
      word_adjoint hp (orbit_adjoints hp (marked_adjoints J seq axis))⟩,
    orbit_w2 hp _ _⟩


/-- Recover an exchange identity on the open support of the tests. -/
private theorem integrated_exchange (B D : Op) (v : Physical C)
    {X : Set Momentum} (op : IsOpen X)
    (all : ∀ f : Test, tsupport f ⊆ X → D (integrated B f v) = integrated B f (D v))
    (s : Momentum) (hs : s ∈ X) :
    D (displaced B s v) = displaced B s (D v) := by
  let g := fun t => D (displaced B t v) - displaced B t (D v)
  have cg : Continuous g := (D.continuous.comp (displaced_cont B v)).sub
    (displaced_cont B (D v))
  have null : ∀ᵐ t ∂volume, t ∈ X → g t = 0 := by
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cg.locallyIntegrable.locallyIntegrableOn X)
    intro f smooth compact sub
    let h : Test := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp smooth)
    have supp : tsupport h ⊆ X := by
      apply Subset.trans (closure_mono _) sub
      intro t ht h0
      exact ht ((congrArg Complex.ofReal h0).trans Complex.ofReal_zero)
    have iv := smear_integrable B h v
    have iw := smear_integrable B h (D v)
    have e := all h supp
    rw [integrated_apply,integrated_apply,← D.integral_comp_comm iv] at e
    have eq := integral_sub (D.integrable_comp iv) iw
    rw [e,sub_self] at eq
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
    change f t • (D (displaced B t v) - displaced B t (D v)) =
      D ((f t : ℂ) • displaced B t v) - (f t : ℂ) • displaced B t (D v)
    rw [map_smul,← smul_sub]
    exact (Complex.coe_smul (f t) (g t)).symm
  have e : g =ᵐ[volume.restrict X] fun _ => 0 := (ae_restrict_iff' op.measurableSet).mpr null
  exact sub_eq_zero.mp (Measure.eqOn_of_ae_eq e cg.continuousOn continuousOn_const
    (by rw [op.interior_eq]; exact subset_closure) hs)

theorem integrated_contact (B D : Op) (v : Physical C)
    (exchange : ∀ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g →
      integrated B f (integrated D g v) = integrated D g (integrated B f v)) :
    B (D v) = D (B v) := by
  have closed : IsClosed {t | B (displaced D t v) = displaced D t (B v)} :=
    isClosed_eq (B.continuous.comp (displaced_cont D v)) (displaced_cont D (B v))
  have zero (Q : Op) : displaced Q 0 = Q := by
    ext1 u
    simp only [displaced,ContinuousLinearMap.comp_apply,neg_zero,translation_zero,
      ContinuousLinearMap.id_apply]
  suffices h : B (displaced D 0 v) = displaced D 0 (B v) by rwa [zero] at h
  apply closed.closure_subset_iff.mpr _ close_spacelike
  intro t ht
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.2 - p.1) < 0} :=
    isOpen_lt (cs.comp (continuous_snd.sub continuous_fst)) continuous_const
  obtain ⟨X,Y,ox,zx,oy,ty,sep⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show ((0:Momentum),t) ∈ _ from by change square (t-0) < 0; rwa [sub_zero]))
  refine integrated_exchange D B v oy ?_ t ty
  intro g hg
  have atZero : integrated D g (displaced B 0 v) = displaced B 0 (integrated D g v) := by
    refine integrated_exchange B (integrated D g) v ox ?_ 0 zx
    intro f hf
    symm
    apply exchange
    intro x hx y hy
    change minkowskiSquare (d := 3) (x-y) < 0
    rw [← neg_sub,minkowskiSquare_neg]
    exact sep (show (x,y) ∈ X ×ˢ Y from ⟨hf hx,hg hy⟩)
  rw [zero] at atZero
  exact atZero.symm


theorem mark_changes (onto : Function.Surjective J.embed) :
    ∃ i : Fin 4, A 1 i ((A 1 i).adjoint Ω) ≠ (A 1 i).adjoint (A 1 i Ω) := by
  obtain ⟨i,cross⟩ := changes seq axis
  refine ⟨i,fun eq => ?_⟩
  obtain ⟨a,b⟩ := mark_products J seq axis onto 1 i Ω
  rw [a,b] at eq
  let G := canonicalCtx F
  let B := decoded seq (by decide) axis (initial seq i)
  let t := G.project (G.tick axis)
  have fixed : S t (J.event B Ω) = J.event B Ω := by
    have h := congrArg (fun Q : Op => Q Ω) (mark_compatibility J seq axis onto 1 i)
    change S (z 1) (J.event B Ω) = E (mark seq 1 i) (S (z 1) Ω) at h
    have one : z 1 = t := one_zsmul t
    rw [one,Direct.shiftPhase_vacuum,eq] at h
    exact h
  let u := projection G.haar B (constantVacuum G.haar)
  rw [← J.initial,J.apply_event,Direct.shiftPhase_apply] at fixed
  have same : Direct.pullPhase G.haar t u = u := J.embed.injective fixed
  have hb := decoded_meas seq (by decide) axis (initial_clopen seq i).isOpen.measurableSet
  have h : ⇑u =ᵐ[G.haar] B.indicator (fun _ => (1:ℂ)) := by
    filter_upwards [Foundations.Substitutions.YangMills.Spectral.read G.haar hb
      (constantVacuum G.haar),Lp.coeFn_const 2 G.haar (1:ℂ)] with x p q
    rw [p]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact q
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  have read := Direct.pullPhase_read t u
  rw [same] at read
  apply cross
  filter_upwards [read,h,(measurePreserving_add_right G.haar t).quasiMeasurePreserving.ae h]
    with x step now later
  intro inside
  change x + t ∈ B at inside
  change x ∈ B
  by_contra out
  have e : B.indicator (fun _ => (1:ℂ)) x = B.indicator (fun _ => (1:ℂ)) (x+t) :=
    now.symm.trans (step.trans later)
  rw [indicator_of_notMem out,indicator_of_mem inside] at e
  exact zero_ne_one e

theorem marked_test (onto : Function.Surjective J.embed) :
    let T := markedTheory J seq axis
    T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.W1 ∧ T.W2 ∧ ¬ T.W3 := by
  intro T
  obtain ⟨same,spec,dom,cov⟩ := marked_laws J seq axis onto
  refine ⟨same,spec,dom,cov,?_⟩
  intro loc
  obtain ⟨i,ne⟩ := mark_changes J seq axis onto
  let left : Orbit hp R := ⟨smearedTest (A 1 i),
    Submodule.subset_span (orbit_contains hp R ⟨1,i,Or.inl rfl⟩)⟩
  let right : Orbit hp R := ⟨smearedTest (A 1 i).adjoint,
    Submodule.subset_span (orbit_contains hp R ⟨1,i,Or.inr rfl⟩)⟩
  apply ne
  apply integrated_contact
  intro f g sep
  exact congrArg (fun v : T.fields.domain => v.val)
    (loc.locality left right f g sep T.fields.vacuum)


/-- Signed address difference along the decoded history between 0 and t.
For negative indices the walk starts at t and its displacement is reversed. -/
def markedAddress (w : W) (t : ℤ) : Addr 4 :=
  HistorySupport.walk 0 w.val t.toNat - HistorySupport.walk 0 (fun j => w.val (t+j)) (-t).toNat

theorem address_index (w : W) (t : ℤ) : indexSum (markedAddress seq w t) = t := by
  have count (u : ℤ → Fin 4) (n : ℕ) : indexSum (HistorySupport.walk 0 u n) = n := by
    induction n with
    | zero => simp [HistorySupport.walk,indexSum]
    | succ n ih =>
      rw [HistorySupport.walk,indexSum,Pi.add_def,Finset.sum_add_distrib]
      rw [indexSum] at ih
      simp [ih,Pi.single_apply]
  rw [markedAddress,indexSum,Pi.sub_def,Finset.sum_sub_distrib]
  change indexSum (HistorySupport.walk 0 w.val t.toNat) - indexSum (HistorySupport.walk 0 (fun j => w.val (t+j)) (-t).toNat) = t
  rw [count,count,Int.toNat_sub_toNat_neg]

theorem marked_history (onto : Function.Surjective J.embed) (w : W) (t : ℤ) :
    let G := canonicalCtx F
    let d := G.liftAddress (markedAddress seq w t)
    (∀ n, AdelicSadic.read F.mat n d.2 = residue F.mat n (markedAddress seq w t)) ∧
      A t (w.val t) = (E (mark seq t (w.val t))).comp (S (G.project d)) := by
  intro G d
  refine ⟨fun _ => rfl,?_⟩
  have e : G.project d = z t := by
    rw [show d = G.liftAddress (markedAddress seq w t) from rfl,G.project_lift _ axis,
      address_index]
  rw [e]
  exact mark_compatibility J seq axis onto t (w.val t)


/-- The exchange test uses only the one-step labels. It therefore also
applies when the hierarchy includes more than the marked fields. -/
theorem marked_hierarchy (onto : Function.Surjective J.embed)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (embed : H.H.carrier → Physical C)
    (same : embed H.theory.fields.vacuum.val = Ω)
    (labels : ∀ i : Fin 4, ∃ a b : H.labels.carrier,
      (∀ f v, embed (H.theory.fields.field a f v).val =
        integrated (A 1 i) f (embed v.val)) ∧
      (∀ f v, embed (H.theory.fields.field b f v).val =
        integrated (A 1 i).adjoint f (embed v.val))) :
    ¬ H.Properties order := by
  intro props
  obtain ⟨i,conflict⟩ := mark_changes J seq axis onto
  obtain ⟨a,b,ha,hb⟩ := labels i
  apply conflict
  apply integrated_contact
  intro f h sep
  have eq := congrArg (fun v : H.theory.fields.domain => embed v.val)
    (props.reconstruction.axioms.w3.locality a b f h sep H.theory.fields.vacuum)
  change embed (H.theory.fields.field a f (H.theory.fields.field b h H.theory.fields.vacuum)).val =
    embed (H.theory.fields.field b h (H.theory.fields.field a f H.theory.fields.vacuum)).val at eq
  rw [ha,hb,hb,ha,same] at eq
  exact eq


open Matrix Foundations.FiniteAdelicCarrier Foundations.FiniteAdelicCarrier.Executable

/-- All determinant places read a single difference of the two signed walks.
The precision at each prime comes from the determinant at this level. -/
def markedPlaces (w v : W) (t : ℤ) (n : ℕ) :=
  let M := F.mat ^ n
  let D := M.det.natAbs
  latticeToResidues (determinantPlaces D) (exactPrecision D)
    (M.adjugate *ᵥ (markedAddress seq w t - markedAddress seq v t))

theorem marked_places_exact (w v : W) (t : ℤ) (n : ℕ) :
    let G := canonicalCtx F
    let x := G.liftAddress (markedAddress seq w t)
    let y := G.liftAddress (markedAddress seq v t)
    AdelicSadic.read F.mat n x.2 = AdelicSadic.read F.mat n y.2 ↔
      ∀ j, ∀ i, markedPlaces seq w v t n j i = 0 := by
  intro G x y
  have eq : AdelicSadic.read F.mat n x.2 = AdelicSadic.read F.mat n y.2 ↔
      markedPlaces seq w v t n = 0 :=
    exact_prime_readback F.mat F.nonsingular n (markedAddress seq w t) (markedAddress seq v t)
  rw [eq]
  exact ⟨fun h j i => congrFun (congrFun h j) i,fun h => funext fun j => funext (h j)⟩

/-- At fixed real displacement a mismatch at any prime is detectable.
With both parts of the actual displacement restored, both signed walks
project to the same t-tick group element. -/
theorem marked_places_response (onto : Function.Surjective J.embed)
    (w v : W) (t : ℤ) (r : Fin 4 → ℝ) {B : Set Momentum} (op : IsOpen B) (ne : B.Nonempty) :
    let G := canonicalCtx F
    let x := G.liftAddress (markedAddress seq w t)
    let y := G.liftAddress (markedAddress seq v t)
    G.project x = G.project y ∧
      ((∃ n j i, markedPlaces seq w v t n j i ≠ 0) ↔
      ∃ (a : ContinuousMap G.GroupSpace ℂ) (f : Test), tsupport f ⊆ B ∧
        historyDifference J r x.2 y.2 a f ≠ 0 ∧
        ⟪Ω,historyDifference J r x.2 y.2 a f⟫_ℂ = 0) := by
  intro G x y
  constructor
  · unfold x y
    rw [G.project_lift _ (0 : Fin 4),G.project_lift _ (0 : Fin 4),address_index,address_index]
  · rw [← residue_excitation J onto r x.2 y.2 op ne]
    constructor
    · rintro ⟨n,j,i,hit⟩
      exact ⟨n,fun h => hit ((marked_places_exact seq w v t n).mp h j i)⟩
    · rintro ⟨n,hit⟩
      by_contra none
      exact hit ((marked_places_exact seq w v t n).mpr fun j i =>
        Classical.byContradiction fun h => none ⟨n,j,i,h⟩)


/-- Sum over the actual decoded letter partition on a single history. -/
theorem compensated_sum (onto : Function.Surjective J.embed) (w : W) (t : ℤ) :
    let G := canonicalCtx F
    let d := G.liftAddress (markedAddress seq w t)
    (∑ i, A t i) = S (G.project d) := by
  intro G d
  have same : G.project d = z t := by
    unfold d
    rw [G.project_lift _ axis,address_index]
  rw [same]
  ext1 v
  simp only [_root_.sum_apply,markedStep,ContinuousLinearMap.comp_apply,← map_sum]
  apply congrArg (S (z t))
  obtain ⟨u,rfl⟩ := onto v
  simp only [J.apply_event,← map_sum]
  apply congrArg J.embed
  let B := fun i => decoded seq (by decide) axis (initial seq i)
  have each : ∀ᵐ x ∂G.haar, ∀ i, projection G.haar (B i) u x = (B i).indicator u x :=
    ae_all_iff.mpr fun i => Foundations.Substitutions.YangMills.Spectral.read _
      (decoded_meas seq (by decide) axis (initial_clopen seq i).isOpen.measurableSet) u
  apply Lp.ext
  filter_upwards [each,Lp.coeFn_finsetSum Finset.univ (fun i => projection G.haar (B i) u)]
    with x h e
  rw [e,Finset.sum_apply]
  let j := (G.decode seq (by decide) axis rfl x).val 0
  rw [Finset.sum_eq_single j]
  · exact (h j).trans (indicator_of_mem (show x ∈ B j from rfl) _)
  · intro i _ ne
    exact (h i).trans (indicator_of_notMem (show x ∉ B i from fun eq => ne (Eq.symm eq)) _)
  · exact fun n => False.elim (n (Finset.mem_univ _))

theorem fixed_tick (onto : Function.Surjective J.embed) (v : Physical C)
    (fixed : S (z 1) v = v) : v ∈ ℂ ∙ Ω := by
  let G := canonicalCtx F
  let q := G.project (G.tick axis)
  obtain ⟨u,rfl⟩ := onto v
  rw [show z 1 = q from one_zsmul q,Direct.shiftPhase_apply] at fixed
  have read := Direct.pullPhase_read q u
  rw [J.embed.injective fixed] at read
  have erg : Ergodic (fun x => q + x) G.haar :=
    ergodic_add_left_of_denseRange_zsmul (G.dense_translation axis) G.haar
  have inv : (⇑u ∘ (fun x => q + x)) =ᵐ[G.haar] ⇑u := by
    filter_upwards [read] with x h
    change u (q+x) = u x
    rw [add_comm q x]
    exact h.symm
  obtain ⟨c,hc⟩ := erg.ae_eq_const_of_ae_eq_comp_ae (Lp.memLp u).aestronglyMeasurable inv
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  rw [← J.initial,← map_smul]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [hc,Lp.coeFn_smul c (constantVacuum G.haar),Lp.coeFn_const 2 G.haar (1:ℂ)]
    with x h a b
  rw [a,Pi.smul_apply,constantVacuum,b,h]
  exact mul_one c

theorem compensated_exchange (onto : Function.Surjective J.embed) (w : W) (B : Op)
    (exchange : ∀ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g →
      integrated (∑ i, A 1 i) f (integrated B g Ω) =
        integrated B g (integrated (∑ i, A 1 i) f Ω)) :
    B Ω ∈ ℂ ∙ Ω := by
  have eq := integrated_contact _ _ Ω exchange
  have total : (∑ i, A 1 i) = S (z 1) := by
    rw [compensated_sum J seq axis onto w 1,(canonicalCtx F).project_lift _ axis,address_index]
  rw [total,Direct.shiftPhase_vacuum] at eq
  exact fixed_tick J axis onto _ eq


open Foundations.Substitutions.YangMills
open scoped ENNReal

/-- The zero phase in the existing shell law is distinct from its vacuum atom.
The punctured ball witnesses every positive cutoff on the same measure. -/
theorem singular_shell (D : CompletePacket L V ℝ) [Nonempty D.NC]
    (zero : massGap D = 0) (d : ℝ) (pos : 0 < d) :
    projection (law D) (below d) ≠ 0 := by
  let ball := Metric.ball (0 : Spatial) 1
  let X := below d ∩ space ⁻¹' ball
  have hm : MeasurableSet X :=
    (below_measurable d).inter (space_cont.measurable Metric.isOpen_ball.measurableSet)
  have off : (0:Momentum) ∉ X := fun h => h.1.2.1 rfl
  have eq : law D X = ((phaseMeasure D).prod volume) (shell D ⁻¹' X) := by
    rw [law,Measure.add_apply,Measure.dirac_apply' _ hm,indicator_of_notMem off,zero_add,
      Measure.map_apply (shell_cont D).measurable hm]
  have mass : 0 < law D X := by
    have incl : ({selectedMass D} : Set (MassPhase D)) ×ˢ (ball \ {0}) ⊆ shell D ⁻¹' X := by
      rintro ⟨m,p⟩ ⟨hm,hp,hn⟩
      change m = selectedMass D at hm
      subst m
      refine ⟨⟨shell_positive D _,?_,?_⟩,?_⟩
      · intro h
        have e := shell_space D (selectedMass D,p)
        rw [h] at e
        exact hn (show p = 0 from e.symm)
      · rw [shell_square]
        change massGap D ^ 2 < d ^ 2
        rw [zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact sq_pos_of_pos pos
      · change space (shell D (selectedMass D,p)) ∈ ball
        rwa [shell_space]
    rw [eq]
    apply lt_of_lt_of_le _ (measure_mono incl)
    rw [Measure.prod_prod,measure_sdiff_null (measure_singleton (0 : Spatial))]
    have pb : 0 < (volume : Measure Spatial) ball :=
      Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self one_pos⟩
    exact pos_iff_ne_zero.mpr (mul_ne_zero (phase_atom D _).ne' pb.ne')
  have fin : law D X < ⊤ := by
    have incl : shell D ⁻¹' X ⊆ (univ : Set (MassPhase D)) ×ˢ ball := by
      intro x h
      have b : space (shell D x) ∈ ball := h.2
      exact ⟨mem_univ _,(shell_space D x) ▸ b⟩
    rw [eq]
    apply lt_of_le_of_lt (measure_mono incl)
    rw [Measure.prod_prod,measure_univ,one_mul]
    exact measure_ball_lt_top
  intro h
  have f := memLp_indicator_const (μ := law D) 2 hm (1:ℂ) (Or.inr fin.ne)
  let x := f.toLp _
  have hx : ⇑x =ᵐ[law D] X.indicator (fun _ => (1:ℂ)) := f.coeFn_toLp
  have e := Foundations.Substitutions.YangMills.Spectral.read (law D) (below_measurable d) x
  rw [h,_root_.zero_apply] at e
  have none : ∀ᵐ a ∂law D, a ∉ X := by
    filter_upwards [hx,e,Lp.coeFn_zero ℂ 2 (law D)] with a ha ea z0 member
    rw [indicator_of_mem member] at ha
    rw [indicator_of_mem member.1] at ea
    exact one_ne_zero (ha.symm.trans (ea.symm.trans z0))
  rw [ae_iff] at none
  exact mass.ne' (by simpa only [not_not,Set.ofPred_mem_eq] using none)

theorem packet_cutoff (D : CompletePacket L V ℝ) [Nonempty D.NC]
    (d : ℝ) (hd : 0 ≤ d) : projection (law D) (below d) = 0 ↔ d ≤ massGap D := by
  obtain ⟨j,eq⟩ := (mass_minimum D).2
  have nn : 0 ≤ massGap D := by
    rw [← eq]
    exact div_nonneg ((neutral_positive_semidefinite D.system.beta
      (fun i : D.NC => D.mass i.val) D.ncCountMatrix).eigenvalues_nonneg j)
      ((velocity_gram D).eigenvalues_nonneg j |>.trans (Finset.le_sup' _ (Finset.mem_univ j)))
  rcases nn.eq_or_lt with h|h
  · exact ⟨fun zero => le_of_not_gt fun lt => singular_shell D h.symm d (h.trans_lt lt) zero,
      zero_projection D d hd⟩
  · exact exact_gap D h hd


/-- The packet furnished by the singular tiling itself, with no Pisot
or determinant hypothesis. The first positive eigenmass on a moving
sheet coexists with nonzero null momenta in the current spacetime law. -/
theorem singular_history {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    {len : σ.LengthVec β ℓ} {ex : 1 < β}
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (T : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ T),
      T.Nonempty ∧ (∀ o ∈ T, σ.RealOverlap β ℓ o) ∧
      let D := SourceMassBudget.Native.packet σ β ℓ ex.le len T tr.closed
      ∃ _ : Nonempty D.NC, massGap D = 0 ∧
        (∀ d : ℝ, 0 < d → projection (law D) (below d) ≠ 0) ∧
        (velocity D = 0 ∨ ∃ m : ℝ, 0 < m ∧ m * speedSquared D ∈ spectrum ℝ D.neutralH ∧
          ∀ x : ℝ, x * speedSquared D ∈ spectrum ℝ D.neutralH → 0 < x → m ≤ x) := by
  obtain ⟨T,tr,ne,actual,_,_,nc,_,_,zero,_,_,_,_,_,excite⟩ := singular
  exact ⟨T,tr,ne,actual,nc,zero,singular_shell _ zero,excite⟩


section Ground
variable (D : CompletePacket L V ℝ) [Nonempty D.NC]

/-- Spatial momentum zero is forced for a stationary vector. The shell
measure gives that point no weight, including on the massless shell. -/
theorem origin_weight : law D {0} = 1 := by
  have sub : shell D ⁻¹' ({0} : Set Momentum) ⊆
      (univ : Set (MassPhase D)) ×ˢ ({0} : Set Spatial) := by
    intro x hx
    have h : shell D x = 0 := hx
    have e := shell_space D x
    rw [h] at e
    exact ⟨mem_univ _,e.symm⟩
  have off := measure_mono_null (μ := (phaseMeasure D).prod volume) sub
    (by rw [Measure.prod_prod,measure_singleton,mul_zero])
  rw [law,Measure.add_apply,Measure.map_apply (shell_cont D).measurable
    (measurableSet_singleton _),off,add_zero,Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _)]
  rfl

def groundState : Physical D :=
  indicatorConstLp 2 (measurableSet_singleton 0)
    (show law D {0} ≠ ⊤ by rw [origin_weight]; exact ENNReal.one_ne_top) 1

theorem ground_agrees (pos : 0 < massGap D) : groundState D = vacuum D pos := rfl

theorem ground_unit : ‖groundState D‖ = 1 := by
  rw [groundState,norm_indicatorConstLp two_ne_zero (by simp : (2:ℝ≥0∞) ≠ ⊤),
    Measure.real,origin_weight]
  simp

theorem ground_fixed (v : Physical D) :
    (∀ t, translation (law D) t v = v) ↔ ∃ c : ℂ, c • groundState D = v := by
  have read : ⇑(groundState D) =ᵐ[law D] ({0}:Set Momentum).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn ..
  constructor
  · intro fixed
    refine ⟨v 0,?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (v 0) (groundState D),read,fixed_origin _ v fixed]
      with p h e off
    rw [h,Pi.smul_apply,e,smul_eq_mul]
    by_cases eq : p = 0
    · rw [eq,indicator_of_mem (mem_singleton _),mul_one]
    · rw [indicator_of_notMem (show p ∉ ({0}:Set Momentum) from eq),mul_zero]
      exact (off eq).symm
  · rintro ⟨c,rfl⟩ t
    rw [map_smul]
    apply congrArg (c • ·)
    apply Lp.ext
    filter_upwards [move_ae (law D) t (groundState D),read] with p h e
    change move (law D) t (groundState D) p = _
    rw [h,e]
    by_cases eq : p = 0
    · rw [eq,wave,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    · rw [indicator_of_notMem (show p ∉ ({0}:Set Momentum) from eq),mul_zero]

/-- Normalize the actual ground atom in the packet's phase law, then
place it at rest. For a singular packet this gives exactly the fixed
part of the original spacetime law. -/
theorem ground_from_phase (zero : massGap D = 0) :
    let a := selectedMass D
    (((phaseMeasure D) {a})⁻¹ • (phaseMeasure D).restrict {a}).map
      (fun m => shell D (m,0)) = (law D).restrict {0} := by
  intro a
  have e : shell D (a,0) = 0 := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      change energy (shell D (a,0)) = 0
      rw [shell_energy,show a.val = 0 from zero,norm_zero]
      simp
    | cast j => exact congrArg (fun p : Spatial => p j) (shell_space D (a,0))
  rw [Measure.restrict_singleton,smul_smul,ENNReal.inv_mul_cancel
    (phase_atom D a).ne' (measure_ne_top _ _),one_smul,Measure.map_dirac' (f := fun m : MassPhase D => shell D (m,0))
    ((shell_cont D).measurable.comp (measurable_id.prodMk measurable_const)),
    Measure.restrict_singleton,origin_weight,one_smul]
  exact congrArg Measure.dirac e

def stationaryOrMassive : Set Momentum := {p | p = 0 ∨ 0 < square p}

theorem stationaryOrMassive_meas : MeasurableSet stationaryOrMassive :=
  (measurableSet_singleton 0).union (isOpen_lt continuous_const
    ((energy_cont.pow 2).sub (space_cont.norm.pow 2))).measurableSet

def groundSector := projection (law D) stationaryOrMassive

theorem positive_preserved (X : Set Momentum) (meas : MeasurableSet X)
    (pos : ∀ p ∈ X, 0 < square p) :
    (groundSector D).comp (projection (law D) X) = projection (law D) X := by
  rw [groundSector,Foundations.Substitutions.YangMills.Spectral.inter _
    stationaryOrMassive_meas meas,inter_eq_self_of_subset_right]
  exact fun p h => Or.inr (pos p h)


theorem ground_in_sector : groundSector D (groundState D) = groundState D := by
  apply Lp.ext
  have atom : ⇑(groundState D) =ᵐ[law D] ({0}:Set Momentum).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn ..
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read (law D)
    stationaryOrMassive_meas (groundState D),atom] with p h e
  change projection (law D) stationaryOrMassive (groundState D) p = _
  rw [h]
  by_cases mem : p ∈ stationaryOrMassive
  · rw [indicator_of_mem mem]
  · have ne : p ≠ 0 := fun eq => mem (Or.inl eq)
    rw [indicator_of_notMem mem,e,indicator_of_notMem (show p ∉ ({0}:Set Momentum) from ne)]

theorem ground_sector_invariant (t : Momentum) (v : Physical D) :
    groundSector D (translation (law D) t v) =
      translation (law D) t (groundSector D v) := by
  apply Lp.ext
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read (law D)
      stationaryOrMassive_meas (translation (law D) t v),
    Foundations.Substitutions.YangMills.Spectral.read (law D) stationaryOrMassive_meas v,
    move_ae (law D) t v,move_ae (law D) t (groundSector D v)] with p l h a b
  refine l.trans (Eq.trans ?_ b.symm)
  change stationaryOrMassive.indicator (⇑(move (law D) t v)) p =
    wave t p * projection (law D) stationaryOrMassive v p
  rw [h]
  by_cases mem : p ∈ stationaryOrMassive
  · rw [indicator_of_mem mem,indicator_of_mem mem,a]
  · rw [indicator_of_notMem mem,indicator_of_notMem mem,mul_zero]

theorem phase_spectrum (moving : velocity D ≠ 0) (m : ℝ) :
    m ∈ Set.range (masses D) ↔ m * speedSquared D ∈ spectrum ℝ D.neutralH := by
  have psd : D.neutralH.PosSemidef :=
    neutral_positive_semidefinite D.system.beta (fun i : D.NC => D.mass i.val) D.ncCountMatrix
  have nz := ((speedSquared_pos_iff D).mpr moving).ne'
  rw [psd.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact exists_congr fun i => div_eq_iff nz

/-- The only momenta excluded by the joint projection inside the
forward cone are nonzero lightlike momenta. -/
theorem excitation_cutoff (moving : velocity D ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ m * speedSquared D ∈ spectrum ℝ D.neutralH ∧
      (∀ x : ℝ, x * speedSquared D ∈ spectrum ℝ D.neutralH → 0 < x → m ≤ x) ∧
      (projection (law D) (below m)).comp (groundSector D) = 0 ∧
      ∀ d : ℝ, m < d → 0 < law D (below d ∩ stationaryOrMassive) := by
  obtain ⟨m,pm,mem,least,_⟩ := D.first_positive_mass moving
  have minphase := (phase_spectrum D moving m).mpr mem
  let a : MassPhase D := ⟨m,minphase⟩
  refine ⟨m,pm,mem,least,?_,?_⟩
  · let X := below m ∩ stationaryOrMassive
    have hm : MeasurableSet X := (below_measurable m).inter stationaryOrMassive_meas
    have off : (0 : Momentum) ∉ X := fun h => h.1.2.1 rfl
    have none : shell D ⁻¹' X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      have low : square (shell D x) < m^2 := h.1.2.2
      have pos : 0 < square (shell D x) := h.2.resolve_left h.1.2.1
      rw [shell_square] at low pos
      obtain ⟨j,hj⟩ := x.1.property
      have nn : 0 ≤ x.1.val := by
        rw [← hj]
        exact div_nonneg ((neutral_positive_semidefinite D.system.beta
          (fun i : D.NC => D.mass i.val) D.ncCountMatrix).eigenvalues_nonneg j)
          ((speedSquared_pos_iff D).mpr moving).le
      have px := lt_of_le_of_ne nn (fun e => pos.ne (by rw [← e]; simp))
      have ge := least x.1.val ((phase_spectrum D moving _).mp x.1.property) px
      exact (pow_le_pow_left₀ pm.le ge 2).not_gt low
    have null : law D X = 0 := by
      rw [law,Measure.add_apply,Measure.dirac_apply' _ hm,indicator_of_notMem off,
        Measure.map_apply (shell_cont D).measurable hm,none,measure_empty,zero_add]
    rw [groundSector,Foundations.Substitutions.YangMills.Spectral.inter _
      (below_measurable m) stationaryOrMassive_meas]
    have avoid : ∀ᵐ p ∂law D, p ∉ X := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using null
    ext1 v
    apply Lp.ext
    filter_upwards [avoid,Foundations.Substitutions.YangMills.Spectral.read (law D) hm v,
      Lp.coeFn_zero ℂ 2 (law D)] with p h e b
    exact e.trans ((indicator_of_notMem h _).trans b.symm)
  · intro d lt
    let X := below d ∩ stationaryOrMassive
    have hm : MeasurableSet X := (below_measurable d).inter stationaryOrMassive_meas
    have incl : ({a} : Set (MassPhase D)) ×ˢ (univ : Set Spatial) ⊆ shell D ⁻¹' X := by
      rintro ⟨b,p⟩ ⟨hb,_⟩
      change b = a at hb
      subst b
      have positive : 0 < square (shell D (a,p)) := by
        rw [shell_square]
        exact sq_pos_of_pos pm
      refine ⟨⟨shell_positive D _,fun eq => ?_,?_⟩,Or.inr positive⟩
      · rw [eq] at positive
        rw [square,show energy 0 = 0 from rfl,show space 0 = 0 from rfl,norm_zero,sub_self] at positive
        exact (lt_irrefl _) positive
      · rw [shell_square]
        exact pow_lt_pow_left₀ lt pm.le (by decide : (2:ℕ) ≠ 0)
    change 0 < law D X
    rw [law,Measure.add_apply,Measure.map_apply (shell_cont D).measurable hm]
    apply lt_of_lt_of_le _ (le_add_self)
    apply lt_of_lt_of_le _ (measure_mono incl)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (phase_atom D a).ne' (NeZero.ne _))


theorem regular_sector (pos : 0 < massGap D) :
    groundSector D = ContinuousLinearMap.id ℂ _ := by
  have none : shell D ⁻¹' stationaryOrMassiveᶜ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    apply h
    right
    rw [shell_square]
    exact sq_pos_of_pos (pos.trans_le (phase_lower D x.1))
  have off : (0:Momentum) ∉ stationaryOrMassiveᶜ := fun h => h (Or.inl rfl)
  have full : ∀ᵐ p ∂law D, p ∈ stationaryOrMassive := by
    rw [ae_iff]
    change law D stationaryOrMassiveᶜ = 0
    rw [law,Measure.add_apply,Measure.dirac_apply' _ stationaryOrMassive_meas.compl,
      indicator_of_notMem off,Measure.map_apply (shell_cont D).measurable
        stationaryOrMassive_meas.compl,none,measure_empty,zero_add]
  ext1 v
  apply Lp.ext
  filter_upwards [full,Foundations.Substitutions.YangMills.Spectral.read (law D)
    stationaryOrMassive_meas v] with p hp h
  exact h.trans (indicator_of_mem hp _)

def GroundSpectrum : Prop :=
  ‖groundState D‖ = 1 ∧ groundSector D (groundState D) = groundState D ∧
    (∀ v : Physical D, (∀ t, translation (law D) t v = v) ↔ ∃ c : ℂ, c • groundState D = v) ∧
    (∀ t v, groundSector D (translation (law D) t v) = translation (law D) t (groundSector D v)) ∧
    (∀ X : Set Momentum, MeasurableSet X → (∀ p ∈ X, 0 < square p) →
      (groundSector D).comp (projection (law D) X) = projection (law D) X) ∧
    (0 < massGap D → groundSector D = ContinuousLinearMap.id ℂ _) ∧
    (massGap D = 0 →
      let a := selectedMass D
      (((phaseMeasure D) {a})⁻¹ • (phaseMeasure D).restrict {a}).map
        (fun m => shell D (m,0)) = (law D).restrict {0}) ∧
    (velocity D ≠ 0 → ∃ m : ℝ, 0 < m ∧ m * speedSquared D ∈ spectrum ℝ D.neutralH ∧
      (∀ x : ℝ, x * speedSquared D ∈ spectrum ℝ D.neutralH → 0 < x → m ≤ x) ∧
      (projection (law D) (below m)).comp (groundSector D) = 0 ∧
      ∀ d : ℝ, m < d → 0 < law D (below d ∩ stationaryOrMassive))

theorem ground_spectrum : GroundSpectrum D :=
  ⟨ground_unit D,ground_in_sector D,ground_fixed D,ground_sector_invariant D,
    positive_preserved D,regular_sector D,ground_from_phase D,excitation_cutoff D⟩

end Ground

theorem singular_ground {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    {len : σ.LengthVec β ℓ} {ex : 1 < β}
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (T : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ T),
      T.Nonempty ∧ (∀ o ∈ T, σ.RealOverlap β ℓ o) ∧
      let D := SourceMassBudget.Native.packet σ β ℓ ex.le len T tr.closed
      ∃ _ : Nonempty D.NC, (∀ i : D.NC, ∀ k, D.ncKernel.survival () k i = 1) ∧
        D.neutralSurvival *ᵥ (fun _ => 1) = (fun _ => 1) ∧
        D.neutralH *ᵥ (fun _ => 1) = 0 ∧ massGap D = 0 ∧ GroundSpectrum D := by
  obtain ⟨T,tr,ne,actual,_,_,nc,_,_,zero,_,_,survive,fixed,kernel,_⟩ := singular
  exact ⟨T,tr,ne,actual,nc,survive,fixed,kernel,zero,ground_spectrum _⟩


/-- A cyclic vacuum cannot lie in a proper closed invariant sector
when the domain is required to be dense on the entire shell space. -/
theorem singular_domain_conflict (D : CompletePacket L V ℝ) [Nonempty D.NC]
    (zero : massGap D = 0) (moving : velocity D ≠ 0)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert D) labels)
    (same : fields.vacuum.val = groundState D)
    (domain : fields.DomainAxioms)
    (preserve : ∀ a f (v : fields.domain), groundSector D v.val = v.val →
      groundSector D (fields.field a f v).val = (fields.field a f v).val) : False := by
  let K := (groundSector D - ContinuousLinearMap.id ℂ (Physical D)).ker
  have words (w : List (labels.carrier × Test)) :
      groundSector D (fields.vector w).val = (fields.vector w).val := by
    induction w with
    | nil => change groundSector D fields.vacuum.val = fields.vacuum.val
             rw [same,ground_in_sector]
    | cons l w ih => exact preserve l.1 l.2 (fields.vector w) ih
  have sub : fields.domain ≤ K := by
    rw [domain.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact sub_eq_zero.mpr (words w)
  have closed : IsClosed (K : Set (Physical D)) :=
    (groundSector D - ContinuousLinearMap.id ℂ (Physical D)).isClosed_ker
  have full : groundSector D = ContinuousLinearMap.id ℂ _ := by
    ext1 v
    exact sub_eq_zero.mp (closed.closure_subset (Dense.mono sub domain.denseDomain v))
  obtain ⟨m,pos,_,_,cut,_⟩ := excitation_cutoff D moving
  rw [full,ContinuousLinearMap.comp_id] at cut
  exact singular_shell D zero m pos cut

theorem marked_projection (onto : Function.Surjective J.embed) :
    (∀ t i, (groundSector C).comp (A t i) = (A t i).comp (groundSector C) ∧
      (groundSector C).comp (A t i).adjoint = (A t i).adjoint.comp (groundSector C)) ∧
    (let T := markedTheory J seq axis
     T.fields.vacuum.val = groundState C ∧ T.W0 ∧ T.W1 ∧ T.W2 ∧ ¬ T.W3) := by
  constructor
  · intro t i
    rw [regular_sector C hp]
    exact ⟨rfl,rfl⟩
  · exact marked_test J seq axis onto

section Transfer

variable {L' V' : Type} [DecidableEq L'] [Fintype V'] [DecidableEq V']
  {D : CompletePacket L' V' ℝ} [Nonempty D.NC]
  (K : Physical C →ₗᵢ[ℂ] Physical D)

section TransferMaps
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (Umap : H₁ →ₗᵢ[ℂ] H₂)

def carry (B : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  Umap.toContinuousLinearMap.comp (B.comp Umap.toContinuousLinearMap.adjoint)

theorem carry_apply (B : H₁ →L[ℂ] H₁) (v : H₁) : carry Umap B (Umap v) = Umap (B v) := by
  have h : Umap.toContinuousLinearMap.adjoint (Umap v) = v :=
    DFunLike.congr_fun Umap.adjoint_comp_self v
  change Umap (B (Umap.toContinuousLinearMap.adjoint (Umap v))) = _
  rw [h]

theorem carry_adjoint (B : H₁ →L[ℂ] H₁) : (carry Umap B).adjoint = carry Umap B.adjoint := by
  rw [carry,carry,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint Umap.toContinuousLinearMap]
  rfl

theorem carry_compatible (P : H₂ →L[ℂ] H₂) (self : P.adjoint = P) (inside : ∀ v, P (Umap v) = Umap v) (B : H₁ →L[ℂ] H₁) :
    P.comp (carry Umap B) = carry Umap B ∧
    (carry Umap B).comp P = carry Umap B := by
  have left (Q : H₁ →L[ℂ] H₁) : P.comp (carry Umap Q) = carry Umap Q := by
    ext1 v
    exact inside (Q (Umap.toContinuousLinearMap.adjoint v))
  refine ⟨left B,?_⟩
  have e := congrArg (fun Q : H₂ →L[ℂ] H₂ => Q.adjoint) (left B.adjoint)
  change (P.comp (carry Umap B.adjoint)).adjoint = (carry Umap B.adjoint).adjoint at e
  rw [ContinuousLinearMap.adjoint_comp,self] at e
  have back : (carry Umap B.adjoint).adjoint = carry Umap B :=
    (carry_adjoint Umap B.adjoint).trans (congrArg (carry Umap) (ContinuousLinearMap.adjoint_adjoint B))
  rwa [back] at e

end TransferMaps

theorem carried_contact (onto : Function.Surjective J.embed)
    (same : K Ω = groundState D) :
    ∃ i : Fin 4, ∃ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g ∧
      integrated (carry K (A 1 i)) f (integrated (carry K (A 1 i)).adjoint g (groundState D)) ≠
      integrated (carry K (A 1 i)).adjoint g (integrated (carry K (A 1 i)) f (groundState D)) := by
  obtain ⟨i,ne⟩ := mark_changes J seq axis onto
  refine ⟨i,?_⟩
  by_contra no
  have eq := integrated_contact (carry K (A 1 i)) (carry K (A 1 i)).adjoint
    (groundState D) (fun f g sep => Classical.byContradiction fun h => no ⟨f,g,sep,h⟩)
  rw [← same] at eq
  simp only [carry_adjoint,carry_apply] at eq
  exact ne (K.injective eq)


def sectorSpace (D : CompletePacket L' V' ℝ) [Nonempty D.NC] :=
  (groundSector D - ContinuousLinearMap.id ℂ (Physical D)).ker

theorem sector_infinite (moving : velocity D ≠ 0) :
    ¬ Module.Finite ℂ (sectorSpace D) := by
  obtain ⟨m,pm,mem,_⟩ := D.first_positive_mass moving
  let a : MassPhase D := ⟨m,(phase_spectrum D moving m).mpr mem⟩
  let U (j : ℕ) := {p : Spatial | (j : ℝ) < ‖p‖ ∧ ‖p‖ < (j : ℝ) + 1}
  let X (j : ℕ) := {p : Momentum | 0 < square p} ∩ space ⁻¹' U j
  have op (j : ℕ) : IsOpen (U j) := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have meas (j : ℕ) : MeasurableSet (X j) :=
    ((isOpen_lt continuous_const ((energy_cont.pow 2).sub (space_cont.norm.pow 2))).inter
      ((op j).preimage space_cont)).measurableSet
  have size (j : ℕ) : 0 < law D (X j) ∧ law D (X j) < ⊤ := by
    have low : ({a} : Set (MassPhase D)) ×ˢ U j ⊆ shell D ⁻¹' X j := by
      rintro ⟨b,p⟩ ⟨hb,hp⟩
      change b = a at hb
      subst b
      change 0 < square (shell D (a,p)) ∧ space (shell D (a,p)) ∈ U j
      rw [shell_square,shell_space]
      exact ⟨sq_pos_of_pos pm,hp⟩
    have high : shell D ⁻¹' X j ⊆ (univ : Set (MassPhase D)) ×ˢ U j := by
      intro x hx
      have h : space (shell D x) ∈ U j := hx.2
      rw [shell_space] at h
      exact ⟨mem_univ _,h⟩
    have off : (0:Momentum) ∉ X j := fun h =>
      (Nat.cast_nonneg j).not_gt (show (0:ℝ) > j from (show (j:ℝ) < ‖(0:Spatial)‖ from h.2.1).trans_eq norm_zero)
    rw [law,Measure.add_apply,Measure.dirac_apply' _ (meas j),indicator_of_notMem off,zero_add,
      Measure.map_apply (shell_cont D).measurable (meas j)]
    constructor
    · apply lt_of_lt_of_le _ (measure_mono low)
      rw [Measure.prod_prod]
      obtain ⟨r,hr,hr'⟩ := exists_between (lt_add_one (j : ℝ))
      obtain ⟨p,hp⟩ := exists_norm_eq Spatial ((Nat.cast_nonneg j).trans hr.le)
      have ne : (U j).Nonempty := ⟨p, by change _ < ‖p‖ ∧ ‖p‖ < _; rw [hp]; exact ⟨hr,hr'⟩⟩
      exact pos_iff_ne_zero.mpr (mul_ne_zero (phase_atom D a).ne' ((op j).measure_pos volume ne).ne')
    · apply lt_of_le_of_lt (measure_mono high)
      rw [Measure.prod_prod,measure_univ,one_mul]
      apply lt_of_le_of_lt _ (measure_ball_lt_top (μ := volume) (x := (0 : Spatial)) (r := (j : ℝ)+1))
      exact measure_mono fun y hy => Metric.mem_ball.mpr ((dist_zero_right y).symm ▸ hy.2)
  let packet (j : ℕ) : Physical D := indicatorConstLp 2 (meas j) (size j).2.ne (1:ℂ)
  have read (j : ℕ) : ⇑(packet j) =ᵐ[law D] (X j).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn ..
  have inside (j : ℕ) : packet j ∈ sectorSpace D := by
    apply sub_eq_zero.mpr
    apply Lp.ext
    filter_upwards [Foundations.Substitutions.YangMills.Spectral.read (law D)
      stationaryOrMassive_meas (packet j),read j] with p h e
    refine h.trans ?_
    by_cases hx : p ∈ stationaryOrMassive
    · exact indicator_of_mem hx _
    · change stationaryOrMassive.indicator (⇑(packet j)) p = packet j p
      rw [indicator_of_notMem hx,e,indicator_of_notMem (show p ∉ X j from fun h => hx (Or.inr h.1))]
  have off (i j : ℕ) (h : i < j) (p : Momentum) (u : p ∈ X i) (v : p ∈ X j) : False := by
    have le : (i : ℝ) + 1 ≤ (j : ℝ) := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr h
    exact (lt_of_lt_of_le u.2.2 le).not_ge v.2.1.le
  have li : LinearIndependent ℂ packet := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro j
      apply norm_pos_iff.mp
      unfold packet
      rw [norm_indicatorConstLp two_ne_zero
        (by simp : (2 : ℝ≥0∞) ≠ ⊤),norm_one,one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (size j).1.ne' (size j).2.ne) _
    intro i j diff
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [read i,read j] with p u v
    rw [u,v]
    by_cases h : p ∈ X i
    · have no : p ∉ X j := fun hj => (lt_or_gt_of_ne diff).elim
        (fun e => off i j e p h hj) (fun e => off j i e p hj h)
      rw [indicator_of_notMem no,inner_zero_right,Pi.zero_apply]
    · rw [indicator_of_notMem h,inner_zero_left,Pi.zero_apply]
  have free : LinearIndependent ℂ (fun j => (⟨packet j,inside j⟩ : sectorSpace D)) :=
    LinearIndependent.of_comp (sectorSpace D).subtype li
  intro small
  have := free.finite
  exact _root_.not_finite ℕ


theorem sector_transport (hp' : 0 < massGap C) (zero : massGap D = 0)
    (moving : velocity D ≠ 0) :
    ∃ e : Physical C →ₗᵢ[ℂ] Physical D, e (vacuum C hp') = groundState D ∧
      ∀ v, groundSector D v = v ↔ ∃ u, e u = v := by
  have inj : Function.Injective (shell D) := by
    intro a b h
    apply Prod.ext
    · apply Subtype.ext
      have eq := congrArg square h
      rw [shell_square,shell_square] at eq
      exact (pow_left_inj₀ (zero ▸ phase_lower D a.1 : 0 ≤ a.1.val)
        (zero ▸ phase_lower D b.1 : 0 ≤ b.1.val) (by decide : (2:ℕ) ≠ 0)).mp eq
    · exact (shell_space D a).symm.trans ((congrArg space h).trans (shell_space D b))
  let : SigmaFinite (law D) := by
    have := ((shell_cont D).measurable.measurableEmbedding inj).sigmaFinite_map
      (μ := (phaseMeasure D).prod (volume : Measure Spatial))
    unfold law
    infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have closed : IsClosed (sectorSpace D : Set (Physical D)) :=
    (groundSector D - ContinuousLinearMap.id ℂ (Physical D)).isClosed_ker
  let := closed.completeSpace_coe
  let u : sectorSpace D := ⟨groundState D,sub_eq_zero.mpr (ground_in_sector D)⟩
  obtain ⟨j,send,onto⟩ := vacuum_isometry C hp' u (ground_unit D)
  let q := LinearIsometryEquiv.ofSurjective j (onto (sector_infinite moving))
  refine ⟨(sectorSpace D).subtypeₗᵢ.comp q.symm.toLinearIsometry,?_,?_⟩
  · exact congrArg Subtype.val (q.symm_apply_eq.mpr send.symm)
  · intro v
    constructor
    · intro hv
      let y : sectorSpace D := ⟨v,sub_eq_zero.mpr hv⟩
      exact ⟨q y,congrArg Subtype.val (q.symm_apply_apply y)⟩
    · rintro ⟨x,rfl⟩
      exact sub_eq_zero.mp (q.symm x).property


/-- Move the whole marked algebra and the original Haar vacuum together.
The range is exactly the fixed subspace of the ground projection. -/
theorem projected_test (onto : Function.Surjective J.embed)
    (zero : massGap D = 0) (moving : velocity D ≠ 0) :
    ∃ e : Physical C →ₗᵢ[ℂ] Physical D,
      e (J.embed (constantVacuum (canonicalCtx F).haar)) = groundState D ∧
      (∀ v, groundSector D v = v ↔ ∃ u, e u = v) ∧
      (∀ B : Op, (groundSector D).comp (carry e B) = carry e B ∧
        (carry e B).comp (groundSector D) = carry e B) ∧
      ∃ i : Fin 4, ∃ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g ∧
        integrated (carry e (A 1 i)) f (integrated (carry e (A 1 i)).adjoint g (groundState D)) ≠
        integrated (carry e (A 1 i)).adjoint g (integrated (carry e (A 1 i)) f (groundState D)) := by
  obtain ⟨e,same,rangeEq⟩ := sector_transport hp zero moving
  have inside (v : Physical C) : groundSector D (e v) = e v :=
    (rangeEq _).mpr ⟨v,rfl⟩
  have self : (groundSector D).adjoint = groundSector D :=
    Foundations.Substitutions.YangMills.Spectral.adjoint _ stationaryOrMassive_meas
  exact ⟨e,(congrArg e J.initial).trans same,rangeEq,
    carry_compatible e (groundSector D) self inside,carried_contact J seq axis e onto same⟩

theorem projected_hierarchy (onto : Function.Surjective J.embed)
    (same : K Ω = groundState D)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (readState : H.H.carrier → Physical D)
    (vac : readState H.theory.fields.vacuum.val = groundState D)
    (labels : ∀ i : Fin 4, ∃ a b : H.labels.carrier,
      (∀ f v, readState (H.theory.fields.field a f v).val =
        integrated (carry K (A 1 i)) f (readState v.val)) ∧
      (∀ f v, readState (H.theory.fields.field b f v).val =
        integrated (carry K (A 1 i)).adjoint f (readState v.val))) :
    ¬ H.Properties order := by
  intro props
  obtain ⟨i,f,h,sep,conflict⟩ := carried_contact J seq axis K onto same
  obtain ⟨a,b,ha,hb⟩ := labels i
  have eq := congrArg (fun v : H.theory.fields.domain => readState v.val)
    (props.reconstruction.axioms.w3.locality a b f h sep H.theory.fields.vacuum)
  change readState (H.theory.fields.field a f (H.theory.fields.field b h H.theory.fields.vacuum)).val =
    readState (H.theory.fields.field b h (H.theory.fields.field a f H.theory.fields.vacuum)).val at eq
  rw [ha,hb,hb,ha,vac] at eq
  exact conflict eq

end Transfer
end
end NativePisotInterface
#print axioms NativePisotInterface.ground_spectrum
#print axioms NativePisotInterface.singular_ground
#print axioms NativePisotInterface.singular_domain_conflict
#print axioms NativePisotInterface.marked_projection
#print axioms NativePisotInterface.projected_test
#print axioms NativePisotInterface.projected_hierarchy

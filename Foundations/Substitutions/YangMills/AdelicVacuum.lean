import Foundations.Substitutions.YangMills.PisotCovariance
import Foundations.Substitutions.YangMills.PisotCyclic
import Foundations.Substitutions.AdelicSadic.TheoremB
import Foundations.Substitutions.Bell.AdelicExchange
import Foundations.Substitutions.Bell.OccurrenceEvents

/-! Joint readings of the compatible incidence histories. The reference
state is normalized Haar on the full Adelic translation quotient. One isometry carries the
whole event algebra, including its adjoints, into the mass-shell space. -/
namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap
open scoped InnerProductSpace ENNReal Classical Cardinal
noncomputable section

private theorem basis_count {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type} (b : HilbertBasis ι ℂ H) :
    Countable ι := by
  obtain ⟨u,du⟩ := TopologicalSpace.exists_dense_seq H
  let s (j : ℕ) := Function.support (fun i => ⟪u j,b i⟫_ℂ * ⟪b i,u j⟫_ℂ)
  have ct : (⋃ j, s j).Countable :=
    countable_iUnion fun j => (b.summable_inner_mul_inner (u j) (u j)).countable_support
  apply countable_univ_iff.mp
  apply ct.mono
  intro i _
  by_contra h
  have e (j : ℕ) : ⟪u j,b i⟫_ℂ = 0 := by
    by_contra ne
    exact h (mem_iUnion.mpr ⟨j,mul_ne_zero ne (fun z => ne (inner_eq_zero_symm.mp z))⟩)
  have z : ⟪b i,b i⟫_ℂ = 0 := by
    refine du.induction_on (b i) (p := fun x => ⟪x,b i⟫_ℂ = 0) ?_ e
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact (b.orthonormal.ne_zero i) (inner_self_eq_zero.mp z)

private theorem basis_at {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) (hv : ‖v‖ = 1) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (i : w), b i = v := by
  have one : Orthonormal ℂ (Subtype.val : ({v} : Set H) → H) := by
    constructor
    · rintro ⟨x,hx⟩; exact (show x = v from hx).symm ▸ hv
    · intro i j ne
      exact False.elim (ne (Subsingleton.elim i j))
  obtain ⟨w,b,sub,hb⟩ := one.exists_hilbertBasis_extension
  exact ⟨w,b,⟨v,sub (mem_singleton _)⟩,congrFun hb _⟩

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC] (hp : 0 < massGap C)

theorem vacuum_isometry {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (v : H) (hv : ‖v‖ = 1) :
    ∃ J : H →ₗᵢ[ℂ] Physical C, J v = vacuum C hp ∧
      (¬ Module.Finite ℂ H → Function.Surjective J) := by
  obtain ⟨s,b,i,hi⟩ := basis_at v hv
  obtain ⟨t,q,j,hj⟩ := basis_at (vacuum C hp) (vacuum_unit C hp)
  have inf : Infinite t := by
    by_contra! ft
    let := Fintype.ofFinite t
    let := Module.Finite.of_basis q.toOrthonormalBasis.toBasis
    obtain ⟨w,hw⟩ := independent_packets C hp
    have := hw.finite
    exact _root_.not_finite ℕ
  have := basis_count b
  have emb : ∃ e : s ↪ t, ¬ Module.Finite ℂ H → Function.Surjective e := by
    by_cases small : Module.Finite ℂ H
    · obtain ⟨e⟩ := (Cardinal.le_def s t).mp
        (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk t))
      exact ⟨e,fun ne => (ne small).elim⟩
    have large : Infinite s := by
      by_contra! fs
      let := Fintype.ofFinite s
      exact small (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
    let := shell_sigmaFinite C hp
    let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    have := basis_count q
    obtain ⟨e⟩ := Cardinal.eq.mp (show Cardinal.mk s = Cardinal.mk t from
      le_antisymm (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk t))
        (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk s)))
    exact ⟨e.toEmbedding,fun _ => e.surjective⟩
  obtain ⟨e,onto⟩ := emb
  let f := e.trans (Equiv.swap (e i) j).toEmbedding
  have normed := q.orthonormal.comp f f.injective
  let U := normed.orthogonalFamily.linearIsometry
  let J := U.comp b.repr.toLinearIsometry
  have send (a : s) : J (b a) = q (f a) := by
    change U (b.repr (b a)) = _
    rw [b.repr_self,OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply,one_smul]
    rfl
  refine ⟨J,by rw [← hi,send,show f i = j from Equiv.swap_apply_left _ _,hj],?_⟩
  intro large
  have sur : Function.Surjective f := (Equiv.swap (e i) j).surjective.comp (onto large)
  have le : Submodule.span ℂ (range q) ≤ LinearMap.range J.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    obtain ⟨a,rfl⟩ := sur r
    exact ⟨b a,send a⟩
  apply (LinearMap.range_eq_top (f := J.toLinearMap)).mp
  apply top_unique
  rw [← q.dense_span]
  exact Submodule.topologicalClosure_minimal _ le J.isometry.isClosedEmbedding.isClosed_range

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def constantVacuum := Lp.const 2 μ (1:ℂ)

theorem constant_unit : ‖constantVacuum μ‖ = 1 := by
  rw [constantVacuum,Lp.norm_const _ _ _ two_ne_zero,Measure.real,measure_univ]
  simp

structure JointVacuum where
  embed : Lp ℂ 2 μ →ₗᵢ[ℂ] Physical C
  initial : embed (constantVacuum μ) = vacuum C hp

namespace JointVacuum
variable {C hp μ} (J : JointVacuum C hp μ)

def event (s : Set X) : Physical C →L[ℂ] Physical C :=
  J.embed.toContinuousLinearMap.comp ((projection μ s).comp J.embed.toContinuousLinearMap.adjoint)

theorem apply_event (s : Set X) (x : Lp ℂ 2 μ) :
    J.event s (J.embed x) = J.embed (projection μ s x) := by
  have h : J.embed.toContinuousLinearMap.adjoint (J.embed x) = x :=
    DFunLike.congr_fun J.embed.adjoint_comp_self x
  simp only [event,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,h]

theorem selfAdjoint {s : Set X} (hs : MeasurableSet s) : (J.event s).adjoint = J.event s := by
  rw [event,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,adjoint μ hs]
  rfl

theorem joint {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (J.event s).comp (J.event t) = J.event (s ∩ t) := by
  ext1 v
  change J.event s (J.embed (projection μ t (J.embed.toContinuousLinearMap.adjoint v))) = _
  rw [J.apply_event,← ContinuousLinearMap.comp_apply,inter μ hs ht]
  rfl

theorem commute {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (J.event s) (J.event t) := by
  show (J.event s).comp (J.event t) = (J.event t).comp (J.event s)
  rw [J.joint hs ht,J.joint ht hs,inter_comm]

theorem expectation {s : Set X} (hs : MeasurableSet s) :
    ⟪vacuum C hp,J.event s (vacuum C hp)⟫_ℂ = (μ.real s : ℂ) := by
  rw [← J.initial,J.apply_event,J.embed.inner_map_map,← diagonal_identity μ hs]
  have e : diagonal μ (constantVacuum μ) = μ := by
    unfold diagonal
    have h : (fun x => ENNReal.ofReal (‖constantVacuum μ x‖ ^ 2)) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [Lp.coeFn_const 2 μ (1:ℂ)] with x a
      simp only [constantVacuum,a,Function.const_apply,norm_one,one_pow,ENNReal.ofReal_one]
    exact (withDensity_congr_ae h).trans withDensity_one
  rw [e]

end JointVacuum
end
end Foundations.Substitutions.YangMills.Spectral

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Evolution Evolution.CausalSectors
open PisotSpec PisotSpec.AdelicSadic
open scoped InnerProductSpace ENNReal Classical
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC] (hp : 0 < massGap C)
    {n : ℕ} (σ : Subst n) (det : σ.mat.det ≠ 0)

open SadicGeomContext

/-- A finite phase group would give a positive period for the decoded
two-sided history. This argument uses both coordinates and never tests
whether the determinant is a unit. -/
theorem phase_infinite {d : ℕ} [NeZero d] (F : Family d) (hd : 2 ≤ d) :
    Infinite (canonicalCtx F).GroupSpace := by
  let G := canonicalCtx F
  let u : ℕ → F.ι := fun _ => Classical.arbitrary F.ι
  let j : Fin d := 0
  by_contra! small
  let q := G.project (G.tick j)
  let k := addOrderOf q
  obtain ⟨x,h⟩ := (G.decode_orbit u hd j rfl (k : ℤ)).exists
  have fixed : G.orbit j (k : ℤ) x = x := by
    change x + (k : ℤ) • q = x
    rw [natCast_zsmul,addOrderOf_nsmul_eq_zero,add_zero]
  rw [Function.comp_apply,fixed,Function.comp_apply] at h
  let w := G.decode u hd j rfl x
  exact G.subshift_aperiodic hd u w.val w.property k (addOrderOf_pos q) (congrArg Subtype.val h.symm)

/-- Infinitely many disjoint positive Haar windows give independent
states, including when the finite-place coordinate is a singleton. -/
theorem phase_space_large {d : ℕ} [NeZero d] (F : Family d) (hd : 2 ≤ d) :
    ¬ Module.Finite ℂ (Lp ℂ 2 (canonicalCtx F).haar) := by
  let G := canonicalCtx F
  let μ := G.haar
  have := phase_infinite F hd
  obtain ⟨A,nonempty,op,disj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint G.GroupSpace
  let w (r : ℕ) : Lp ℂ 2 μ := indicatorConstLp 2 (op r).measurableSet (measure_ne_top μ _) 1
  have li : LinearIndependent ℂ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro r
      have h : μ (A r) ≠ 0 := ((op r).measure_pos μ (nonempty r).nonempty).ne'
      apply norm_pos_iff.mp
      unfold w
      rw [norm_indicatorConstLp two_ne_zero (by simp : (2:ℝ≥0∞) ≠ ⊤),norm_one,one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos h (measure_ne_top μ _)) _
    intro r t ne
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    have read (u) : ⇑(w u) =ᵐ[μ] (A u).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn ..
    filter_upwards [read r,read t] with x a b
    rw [a,b,Pi.zero_apply]
    by_cases h : x ∈ A r
    · rw [indicator_of_notMem (show x ∉ A t from Set.disjoint_left.mp (disj ne) h),inner_zero_right]
    · rw [indicator_of_notMem h,inner_zero_left]
  intro small
  have := li.finite
  exact _root_.not_finite ℕ

theorem joint_vacuum {d : ℕ} [NeZero d] (F : Family d) (hd : 2 ≤ d) :
    ∃ J : JointVacuum C hp (canonicalCtx F).haar, Function.Surjective J.embed := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨J,h,onto⟩ := vacuum_isometry C hp _ (constant_unit (canonicalCtx F).haar)
  exact ⟨⟨J,h⟩,onto (phase_space_large F hd)⟩

/-- Only the finite coordinate disappears. The projection of the real
coordinate and the probability law are the same ones as above. -/
theorem unit_corner {d : ℕ} [NeZero d] (F : Family d) (unit : F.mat.det.natAbs = 1)
    (x : Ambient F.mat) : (canonicalCtx F).project x = (canonicalCtx F).project (x.1,0) :=
  congrArg (canonicalCtx F).project (Prod.ext rfl ((unit_internal F.mat unit).elim _ _))

/-- The CA common-future test is precisely equality of history cylinders. -/
theorem joint_residue (k : ℕ) (x y : Addr n) :
    residue σ.mat k x = residue σ.mat k y ↔
      ∃ z r s, Path σ k x r z ∧ Path σ k y s z := by
  rw [common_future,residue_eq,CausalSectors.phase,CausalSectors.phase,QuotientAddGroup.eq_iff_sub_mem]
  exact Iff.rfl

def window (k : ℕ) (x : Addr n) :=
  cylinder σ.mat k (residue σ.mat k x)

theorem window_meas (k : ℕ) (x : Addr n) : MeasurableSet (window σ k x) :=
  (cylinder_clopen σ.mat k _).isClosed.measurableSet

/-- The finer observation fixes the coarser one. The intersection is
empty when the coarser residues disagree. -/
theorem window_meet {k l : ℕ} (kl : k ≤ l) (x y : Addr n) :
    window σ k x ∩ window σ l y =
      if residue σ.mat k x = residue σ.mat k y then window σ l y else ∅ := by
  ext h
  have reduce (hy : h ∈ window σ l y) : AdelicSadic.read σ.mat k h = residue σ.mat k y :=
    agrees_below σ.mat (x := h) (y := AdelicSadic.diagonal σ.mat y) kl hy
  split
  · next e => exact ⟨fun a => a.2,fun a => ⟨(reduce a).trans e.symm,a⟩⟩
  · next e =>
      exact ⟨fun a => False.elim (e ((show AdelicSadic.read σ.mat k h = _ from a.1).symm.trans
        (reduce a.2))),fun a => False.elim a⟩

variable {C hp σ det}
namespace JointVacuum
variable (J : JointVacuum C hp (internalHaar σ.mat det))

def observe (k : ℕ) (x : Addr n) := J.event (window σ k x)

theorem observe_adjoint (k : ℕ) (x : Addr n) :
    (J.observe k x).adjoint = J.observe k x := J.selfAdjoint (window_meas σ k x)

theorem observe_joint {k l : ℕ} (kl : k ≤ l) (x y : Addr n) :
    ⟪vacuum C hp,J.observe k x (J.observe l y (vacuum C hp))⟫_ℂ =
      if ∃ z r s, Path σ k x r z ∧ Path σ k y s z
      then (((↑(σ.mat.det.natAbs ^ l) : ℝ≥0∞)⁻¹).toReal : ℂ) else 0 := by
  change ⟪vacuum C hp,((J.event (window σ k x)).comp (J.event (window σ l y))) _⟫_ℂ = _
  rw [J.joint (window_meas _ _ _) (window_meas _ _ _),
    J.expectation ((window_meas _ _ _).inter (window_meas _ _ _)),
    window_meet σ kl,← joint_residue,Measure.real]
  split
  · rw [window,cylinder_mass]
  · rw [measure_empty,ENNReal.toReal_zero,Complex.ofReal_zero]

end JointVacuum
end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.joint_vacuum
#print axioms Foundations.Substitutions.YangMills.Spectral.JointVacuum.observe_joint

namespace Foundations.Substitutions.YangMills.Spectral.JointVacuum
open MeasureTheory Set Model Model.PisotMassGap
open scoped InnerProductSpace ENNReal Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (J : JointVacuum C hp μ)

theorem simple_read (c : ℂ) {s : Set X} (hs : MeasurableSet s) (h : μ s ≠ ⊤) :
    J.embed (indicatorConstLp 2 hs h c) = c • J.event s (vacuum C hp) := by
  rw [← J.initial,J.apply_event,← map_smul]
  apply congrArg J.embed
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := h) (c := c),
    read μ hs (constantVacuum μ),Lp.coeFn_const 2 μ (1:ℂ),
    Lp.coeFn_smul c (projection μ s (constantVacuum μ))] with x a b e d
  rw [a,d,Pi.smul_apply,b]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,indicator_of_mem hx,constantVacuum,e]
    exact (mul_one c).symm
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

theorem dense_events (onto : Function.Surjective J.embed) (D : Submodule ℂ (Physical C))
    (events : ∀ s, MeasurableSet s → J.event s (vacuum C hp) ∈ D.topologicalClosure) :
    Dense (D : Set (Physical C)) := by
  intro x
  obtain ⟨v,rfl⟩ := onto x
  refine Lp.induction (by simp : (2:ℝ≥0∞) ≠ ⊤)
    (fun v => J.embed v ∈ D.topologicalClosure) ?_ ?_ ?_ v
  · intro c s hs h
    rw [Lp.simpleFunc.coe_indicatorConst,J.simple_read]
    exact D.topologicalClosure.smul_mem c (events s hs)
  · intro f g hf hg _ a b
    rw [map_add]
    exact D.topologicalClosure.add_mem a b
  · exact D.isClosed_topologicalClosure.preimage J.embed.continuous

end
end Foundations.Substitutions.YangMills.Spectral.JointVacuum

namespace Foundations.Substitutions.YangMills.Spectral
open Model Model.PisotMassGap Evolution Evolution.CausalSectors Bell.FaceRace
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic
open scoped InnerProductSpace ENNReal Classical
noncomputable section

/-- The two recorded changes select events on one history space. Their
joint vacuum reading is exact at each resolving depth and common tail. -/
theorem exchange_vacuum {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ}
    (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (nonunit : 1 < |σ.mat.det|)
    (k : Fin n) (short : ∀ i, u k ≤ u i)
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (internalHaar σ.mat det)) :
    ∃ m, ∀ (a b z x y : Addr n) (j l : Fin n), a ≠ b →
      a + Pi.single k 1 ≤ x → x ≤ z → ¬ b ≤ x →
      b + Pi.single k 1 ≤ y → y ≤ z → ¬ a ≤ y →
      ∀ A : Set (Addr n), ∀ d ≥ m, ∀ tail : Addr n,
        let left := tail + Bell.FaceRace.change (twoCones a b z) A u x j
        let right := tail + Bell.FaceRace.change (twoCones a b z) A u y l
        ⟪vacuum C hp,J.observe d left (J.observe d right (vacuum C hp))⟫_ℂ =
          if (a ∈ A ↔ b ∈ A) then (((↑(σ.mat.det.natAbs ^ d) : ℝ≥0∞)⁻¹).toReal : ℂ)
          else 0 := by
  obtain ⟨m,resolve⟩ := exchange_history det p cost nonunit k short
  refine ⟨m,?_⟩
  intro a b z x y j l ne ax xz bx by' yz ay A d md tail left right
  rw [J.observe_joint (le_refl d)]
  exact if_congr (resolve a b z x y j l ne ax xz bx by' yz ay A d md tail) rfl rfl

end
end Foundations.Substitutions.YangMills.Spectral

#print axioms Foundations.Substitutions.YangMills.Spectral.exchange_vacuum
#print axioms Foundations.Substitutions.YangMills.Spectral.JointVacuum.dense_events

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Evolution Evolution.CausalSectors TopologicalSpace Filter
open PisotSpec PisotSpec.AdelicSadic
open scoped Topology Classical ENNReal
noncomputable section
variable {n : ℕ} (σ : Subst n)

def tailWindows (N : ℕ) : Set (Set (Internal σ.mat)) :=
  {s | ∃ k ≥ N, ∃ x, window σ k x = s}

theorem tail_basis (N : ℕ) : IsTopologicalBasis (tailWindows σ N) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨k,_,x,rfl⟩
    exact (cylinder_clopen _ _ _).isOpen
  intro h U hu op
  by_contra miss
  have bad (j : ℕ) :
      ∃ y ∉ U, AdelicSadic.read σ.mat j y = AdelicSadic.read σ.mat j h := by
    let k := max j N
    obtain ⟨x,hx⟩ := (level σ.mat k).mkQ_surjective (AdelicSadic.read σ.mat k h)
    have e : residue σ.mat k x = AdelicSadic.read σ.mat k h := hx
    have outside : ¬ window σ k x ⊆ U :=
      fun sub => miss ⟨_,⟨k,le_max_right j N,x,rfl⟩,e.symm,sub⟩
    obtain ⟨y,hy,off⟩ := Set.not_subset.mp outside
    exact ⟨y,off,agrees_below σ.mat (le_max_left j N)
      ((show AdelicSadic.read σ.mat k y = _ from hy).trans e)⟩
  choose y off eq using bad
  obtain ⟨j,hj⟩ := ((read_converges σ.mat eq).eventually (op.eventually_mem hu)).exists
  exact off j hj

theorem tail_pi (N : ℕ) : IsPiSystem (tailWindows σ N) := by
  rintro _ ⟨k,hk,x,rfl⟩ _ ⟨l,hl,y,rfl⟩ ⟨w,wx,wy⟩
  have sub {a b : ℕ} (le : a ≤ b) {u v : Addr n}
      (ha : w ∈ window σ a u) (hb : w ∈ window σ b v) :
      window σ b v ⊆ window σ a u := by
    intro t ht
    have eq : AdelicSadic.read σ.mat b t = AdelicSadic.read σ.mat b w :=
      (show AdelicSadic.read σ.mat b t = residue σ.mat b v from ht).trans
        (show AdelicSadic.read σ.mat b w = residue σ.mat b v from hb).symm
    exact (agrees_below σ.mat le eq).trans ha
  rcases le_total k l with h|h
  · exact ⟨l,hl,y,(inter_eq_self_of_subset_right (sub h wx wy)).symm⟩
  · exact ⟨k,hk,x,(inter_eq_self_of_subset_left (sub h wy wx)).symm⟩

/-- For *any* probability on the coherent histories a nonconstant
setting event is correlated with some finite reading past each cutoff.
The conclusion need not hold for a coarser source-only variable. -/
theorem setting_witness
    (μ : Measure (Internal σ.mat)) [IsProbabilityMeasure μ]
    {A : Set (Internal σ.mat)} (meas : MeasurableSet A)
    (yes : μ A ≠ 0) (no : μ A ≠ 1) (N : ℕ) :
    ∃ k ≥ N, ∃ x, μ (window σ k x ∩ A) ≠ μ A * μ (window σ k x) := by
  have ct (k : ℕ) : Countable (Residue σ.mat k) :=
    (level σ.mat k).mkQ_surjective.countable
  have sc (k : ℕ) : SecondCountableTopology (Residue σ.mat k) := by
    have := discrete_residue σ.mat k
    have := ct k
    infer_instance
  have sc' : SecondCountableTopology (∀ k, Residue σ.mat k) := by infer_instance
  have : SecondCountableTopology (Internal σ.mat) := Topology.IsInducing.subtypeVal.secondCountableTopology
  by_contra none
  have eq : μ.restrict A = μ A • μ := by
    apply ext_of_generate_finite (tailWindows σ N)
      (BorelSpace.measurable_eq.trans (tail_basis σ N).borel_eq_generateFrom) (tail_pi σ N)
    · rintro _ ⟨k,hk,x,rfl⟩
      rw [Measure.restrict_apply (window_meas _ _ _),Measure.smul_apply,smul_eq_mul]
      exact Classical.byContradiction fun ne => none ⟨k,hk,x,ne⟩
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.smul_apply,
      smul_eq_mul,measure_univ,mul_one]
  have e := congrArg (fun ν : Measure (Internal σ.mat) => ν A) eq
  change μ.restrict A A = (μ A • μ : Measure (Internal σ.mat)) A at e
  rw [Measure.restrict_apply meas,inter_self,Measure.smul_apply,smul_eq_mul] at e
  exact no ((ENNReal.mul_right_inj yes (measure_ne_top μ A)).mp (e.symm.trans (mul_one _).symm))

end
end Foundations.Substitutions.YangMills.Spectral

#print axioms Foundations.Substitutions.YangMills.Spectral.setting_witness

namespace Foundations.Substitutions.YangMills.Spectral.JointVacuum
open MeasureTheory Set Model Model.PisotMassGap Evolution Evolution.CausalSectors
open PisotSpec PisotSpec.AdelicSadic
open scoped InnerProductSpace ENNReal Classical
noncomputable section
variable {n : ℕ} {σ : Subst n}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {μ : Measure (Internal σ.mat)} [IsProbabilityMeasure μ]

theorem setting_correlation (J : JointVacuum C hp μ)
    {A : Set (Internal σ.mat)} (meas : MeasurableSet A)
    (yes : μ A ≠ 0) (no : μ A ≠ 1) (N : ℕ) :
    ∃ k ≥ N, ∃ x, let B := window σ k x
      let Ω := vacuum C hp
      Commute (J.event B) (J.event A) ∧
      ⟪Ω,J.event B (J.event A Ω)⟫_ℂ ≠ ⟪Ω,J.event A Ω⟫_ℂ * ⟪Ω,J.event B Ω⟫_ℂ := by
  obtain ⟨k,hk,x,diff⟩ := setting_witness σ μ meas yes no N
  have b := window_meas σ k x
  refine ⟨k,hk,x,J.commute b meas,?_⟩
  intro eq
  change ⟪vacuum C hp,((J.event (window σ k x)).comp (J.event A)) (vacuum C hp)⟫_ℂ =
    ⟪vacuum C hp,J.event A (vacuum C hp)⟫_ℂ *
    ⟪vacuum C hp,J.event (window σ k x) (vacuum C hp)⟫_ℂ at eq
  rw [J.joint b meas,J.expectation (b.inter meas),J.expectation meas,J.expectation b,
    ← Complex.ofReal_mul,Complex.ofReal_inj,Measure.real,Measure.real,Measure.real,
    ← ENNReal.toReal_mul] at eq
  exact diff ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp eq)

end
end Foundations.Substitutions.YangMills.Spectral.JointVacuum
#print axioms Foundations.Substitutions.YangMills.Spectral.JointVacuum.setting_correlation

namespace Foundations.Substitutions.YangMills.Spectral.JointVacuum
open MeasureTheory Set Model Model.PisotMassGap Evolution Evolution.CausalSectors
open PisotSpec PisotSpec.AdelicSadic
open scoped InnerProductSpace ENNReal Classical
noncomputable section
variable {n : ℕ} {σ : Subst n} {det : σ.mat.det ≠ 0}
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (internalHaar σ.mat det))

open SadicGeomContext

variable {d : ℕ} [NeZero d] {F : Family d}
    (K : JointVacuum C hp (canonicalCtx F).haar)
    (u : ℕ → F.ι) (hd : 2 ≤ d) (j : Fin d)

/-- Pull finite symbolic observations back to the actual Adelic phase. -/
def decoded (U : Set (ShiftSpace F u)) : Set (canonicalCtx F).GroupSpace :=
  (canonicalCtx F).decode u hd j rfl ⁻¹' U

theorem decoded_meas {U : Set (ShiftSpace F u)} (h : MeasurableSet U) :
    MeasurableSet (decoded u hd j U) := ((canonicalCtx F).decode_meas u hd j rfl) h

/-- A single family of clopen word readings generates all Haar events
modulo null sets by the project's almost-everywhere coding inverse. -/
theorem dense_windows (onto : Function.Surjective K.embed)
    (D : Submodule ℂ (Physical C)) (vac : vacuum C hp ∈ D)
    (cyl : ∀ U, IsClopen U → K.event (decoded u hd j U) (vacuum C hp) ∈ D.topologicalClosure) :
    Dense (D : Set (Physical C)) := by
  let G := canonicalCtx F
  let μ := G.haar
  let v := constantVacuum μ
  let q := G.decode u hd j rfl
  have mq : Measurable q := G.decode_meas u hd j rfl
  have all (s : Set (ShiftSpace F u)) (hs : MeasurableSet s) :
      K.embed (projection μ (q ⁻¹' s) v) ∈ D.topologicalClosure := by
    have piSys : IsPiSystem {s : Set (ShiftSpace F u) | IsClopen s} :=
      fun _ h _ k _ => IsClopen.inter h k
    induction s,hs using MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom) piSys with
    | empty =>
      rw [preimage_empty,empty,zero_apply,map_zero]
      exact D.topologicalClosure.zero_mem
    | basic s h =>
      have a := cyl s h
      rw [← K.initial,K.apply_event] at a
      exact a
    | compl s hs ih =>
      rw [preimage_compl]
      have e : projection μ (q ⁻¹' s)ᶜ v = v - projection μ (q ⁻¹' s) v := by
        apply Lp.ext
        filter_upwards [Spectral.read μ (mq hs).compl v, Spectral.read μ (mq hs) v,
          Lp.coeFn_sub v (projection μ (q ⁻¹' s) v)] with x a b c
        rw [a,c,Pi.sub_apply,b]
        by_cases hit : x ∈ q ⁻¹' s
        · rw [indicator_of_notMem (show x ∉ (q ⁻¹' s)ᶜ from fun h => h hit),
              indicator_of_mem hit,sub_self]
        · rw [indicator_of_mem (show x ∈ (q ⁻¹' s)ᶜ from hit),indicator_of_notMem hit,sub_zero]
      rw [e,map_sub]
      exact D.topologicalClosure.sub_mem (D.le_topologicalClosure (K.initial.symm ▸ vac)) ih
    | iUnion f disj hf ih =>
      rw [preimage_iUnion]
      have h := (additive μ (fun i => q ⁻¹' f i) (fun i => mq (hf i))
        (fun _ _ ne => Disjoint.preimage q (disj ne)) v).mapL K.embed.toContinuousLinearMap
      exact D.isClosed_topologicalClosure.mem_of_tendsto h
        (Filter.Eventually.of_forall fun S => D.topologicalClosure.sum_mem (fun i _ => ih i))
  apply K.dense_events onto D
  intro s hs
  let c := G.codingMap u hd j
  have hc : MeasurableSet (c ⁻¹' s) := (G.coding_cont u hd j).measurable hs
  have same : projection μ s v = projection μ (q ⁻¹' (c ⁻¹' s)) v := by
    apply Lp.ext
    filter_upwards [Spectral.read μ hs v,Spectral.read μ (mq hc) v,
      G.decode_ae u hd j rfl] with x a b h
    have e : x ∈ q ⁻¹' (c ⁻¹' s) ↔ x ∈ s := by
      change c (q x) ∈ s ↔ x ∈ s
      rw [show c (q x) = x from h.1]
    simp only [a,b,indicator,e]
  rw [← K.initial,K.apply_event]
  exact (congrArg K.embed same).symm ▸ all _ hc

end
end Foundations.Substitutions.YangMills.Spectral.JointVacuum
#print axioms Foundations.Substitutions.YangMills.Spectral.JointVacuum.dense_windows

namespace Foundations.Substitutions.YangMills.Spectral
open Model Model.PisotMassGap Evolution Evolution.CausalSectors Bell.FaceRace
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic
open scoped InnerProductSpace ENNReal Classical
noncomputable section

/-- At a resolving depth the joint vacuum reading detects precisely
the XOR used by the occurrence-rank detector. A zero reading is the
disagreement case. The retry law supplies the conditional setting weights. -/
theorem vacuum_gate {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ}
    (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (nonunit : 1 < |σ.mat.det|)
    (k : Fin n) (short : ∀ i, u k ≤ u i)
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    (J : JointVacuum C hp (internalHaar σ.mat det)) :
    ∃ m, ∀ (a b z x y : Addr n) (j l : Fin n), a ≠ b →
      a + Pi.single k 1 ≤ x → x ≤ z → ¬ b ≤ x →
      b + Pi.single k 1 ≤ y → y ≤ z → ¬ a ≤ y →
      ∀ A : Set (Addr n), ∀ d ≥ m, ∀ tail : Addr n,
        let left := tail + Bell.FaceRace.change (twoCones a b z) A u x j
        let right := tail + Bell.FaceRace.change (twoCones a b z) A u y l
        let v := ⟪vacuum C hp,J.observe d left (J.observe d right (vacuum C hp))⟫_ℂ
        ∀ (q : ℝ) (setting : Bool),
          flagsSetting q (decide (a ∈ A)) (decide (b ∈ A)) setting =
            (if setting = decide (v = 0) then q else 1-q)/4 := by
  obtain ⟨m,read⟩ := exchange_vacuum det p cost nonunit k short J
  refine ⟨m,?_⟩
  intro a b z x y j l ne ax xz bx by' yz ay A d md tail left right v q setting
  have eq : v = _ := read a b z x y j l ne ax xz bx by' yz ay A d md tail
  have bit : (decide (a ∈ A) ^^ decide (b ∈ A)) = decide (v = 0) := by
    rw [eq]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha,hb,det]
  rw [flags_setting_exact,bit]

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.vacuum_gate

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC]
    (A : Physical C →L[ℂ] Physical C)

local notation "U" => translation (law C)
local notation "Test" => SchwartzMap Momentum ℂ

/-- Translate the operator inside the integral. The history event itself
has no absolute spacetime anchor in its label. -/
def displaced (t : Momentum) : Physical C →L[ℂ] Physical C :=
  (U t).comp (A.comp (U (-t)))

theorem displaced_bound (t : Momentum) (v : Physical C) :
    ‖displaced A t v‖ ≤ ‖A‖ * ‖v‖ := by
  change ‖move (law C) t (A (U (-t) v))‖ ≤ _
  rw [move_norm]
  exact (A.le_opNorm _).trans_eq (congrArg (‖A‖ * ·) (move_norm (law C) (-t) v))

theorem displaced_cont (v : Physical C) : Continuous fun t => displaced A t v := by
  let w := fun t => A (U (-t) v)
  have hw : Continuous w := A.continuous.comp ((strong (law C) v).comp continuous_neg)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hw.continuousAt (x := s)).tendsto
  have h₂ := tendsto_iff_dist_tendsto_zero.mp
    ((strong (law C) (w s)).continuousAt (x := s)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (by
    simpa only [add_zero] using h₁.add h₂)
  change dist (U t (w t)) (U s (w s)) ≤ dist (w t) (w s) + dist (U t (w s)) (U s (w s))
  refine (dist_triangle _ (U t (w s)) _).trans (add_le_add_left ?_ _)
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact (move_norm (law C) t _).le

theorem smear_integrable (f : Test) (v : Physical C) :
    Integrable (fun t => f t • displaced A t v) := by
  refine (f.integrable.norm.mul_const (‖A‖ * ‖v‖)).mono'
    (f.continuous.smul (displaced_cont A v)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left (displaced_bound A t v) (norm_nonneg _))

def integrated (f : Test) : Physical C →L[ℂ] Physical C := by
  let T : Module.End ℂ (Physical C) :=
    { toFun := fun v => ∫ t, f t • displaced A t v
      map_add' := by
        intro x y
        simp only [map_add,smul_add,integral_add (smear_integrable A f x) (smear_integrable A f y)]
      map_smul' := by
        intro z x
        simp only [map_smul,RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun t => smul_comm _ _ _) }
  apply T.mkContinuous ((∫ t, ‖f t‖) * ‖A‖)
  intro v
  rw [mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le (f.integrable.norm.mul_const _)
  exact Eventually.of_forall fun t => (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left (displaced_bound A t v) (norm_nonneg _))

theorem integrated_apply (f : Test) (x : Physical C) :
    integrated A f x = ∫ t, f t • displaced A t x := rfl

theorem integrated_covariant (f : Test) (s : Momentum) (x : Physical C) :
    U s (integrated A f x) = integrated A (testMove (slide s) f) (U s x) := by
  rw [integrated_apply,integrated_apply,
    ← (U s).integral_comp_comm (smear_integrable A f x),
    ← integral_add_right_eq_self (fun t => testMove (slide s) f t • displaced A t (U s x)) s]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have e : testMove (slide s) f (t+s) = f t := by
    rw [test_formula]
    change f (((1 : Frameˣ)⁻¹).val (t+s-s)) = _
    rw [inv_one,add_sub_cancel_right]
    rfl
  have mul (a b : Momentum) (v : Physical C) : U a (U b v) = U (a+b) v :=
    DFunLike.congr_fun (translation_add (law C) a b) v
  simp only [e,map_smul,displaced,ContinuousLinearMap.comp_apply,mul]
  rw [show -(t+s)+s = -t by rw [neg_add,add_assoc,neg_add_cancel,add_zero],add_comm t s]

theorem translated_inner (s : Momentum) (x y : Physical C) :
    ⟪U s x,y⟫_ℂ = ⟪x,U (-s) y⟫_ℂ := by
  let T : Physical C →ₗᵢ[ℂ] Physical C := ⟨(U s).toLinearMap, move_norm (law C) s⟩
  have e := T.inner_map_map x (U (-s) y)
  change ⟪U s x,U s (U (-s) y)⟫_ℂ = _ at e
  rwa [← ContinuousLinearMap.comp_apply,translation_add,add_neg_cancel,translation_zero] at e

theorem integrated_adjoint (self : A.adjoint = A) (f g : Test)
    (conj : ∀ x, g x = starRingEnd ℂ (f x)) (x y : Physical C) :
    ⟪integrated A f x,y⟫_ℂ = ⟪x,integrated A g y⟫_ℂ := by
  rw [integrated_apply,integrated_apply,← inner_conj_symm,
    ← integral_inner (smear_integrable A f x),← integral_conj,
    ← integral_inner (smear_integrable A g y)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [inner_conj_symm,inner_smul_left,inner_smul_right,conj]
  simp only [displaced,ContinuousLinearMap.comp_apply]
  rw [translated_inner,← ContinuousLinearMap.adjoint_inner_right,self,
    translated_inner (-t) x,neg_neg]

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.integrated_covariant
#print axioms Foundations.Substitutions.YangMills.Spectral.integrated_adjoint

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Model Model.PisotMassGap Filter
open scoped Topology InnerProductSpace ENNReal Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC]
    (A : Physical C →L[ℂ] Physical C)
local notation "Test" => SchwartzMap Momentum ℂ

theorem integrated_add (f g : Test) (v : Physical C) :
    integrated A (f+g) v = integrated A f v + integrated A g v := by
  simp only [integrated_apply,add_apply,add_smul]
  exact integral_add (smear_integrable A f v) (smear_integrable A g v)

theorem integrated_scale (z : ℂ) (f : Test) (v : Physical C) :
    integrated A (z • f) v = z • integrated A f v := by
  simp only [integrated_apply,smul_apply,smul_assoc,integral_smul]

theorem integrated_continuous (v : Physical C) : Continuous fun f : Test => integrated A f v := by
  let T : Test →ₗ[ℂ] Physical C := {
    toFun f := integrated A f v
    map_add' f g := integrated_add A f g v
    map_smul' c f := integrated_scale A c f v }
  let B := SchwartzMap.toLpCLM ℂ (E := Momentum) ℂ 1 volume
  have bound (f : Test) : ‖T f‖ ≤ ‖B f‖ * (‖A‖ * ‖v‖) := by
    have eq : ‖B f‖ = ∫ x, ‖f x‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((f.coeFn_toLp 1 volume).mono fun _ h => congrArg norm h)
    rw [eq,← integral_mul_const]
    apply norm_integral_le_of_norm_le (f.integrable.norm.mul_const _)
    exact Eventually.of_forall fun t => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (displaced_bound A t v) (norm_nonneg _))
  apply continuous_iff_continuousAt.mpr
  intro f
  change ContinuousAt T f
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_)
    (show Tendsto (fun g => ‖B (g-f)‖ * (‖A‖ * ‖v‖)) (𝓝 f) (𝓝 0) from ?_)
  · rw [dist_eq_norm,← map_sub]
    exact bound (g-f)
  · have h := (((B.continuous.comp (continuous_id.sub (continuous_const (y := f)))).norm.mul
      (continuous_const (y := ‖A‖ * ‖v‖))).continuousAt (x := f)).tendsto
    simpa only [Function.comp_apply,id_eq,sub_self,map_zero,norm_zero,zero_mul,Pi.mul_apply,
      Pi.sub_apply] using! h

/-- Recover the unsmeared response in the closed span of its test readings
by separating with the normed quotient. -/
theorem integrated_recovers (v : Physical C) (D : Submodule ℂ (Physical C))
    (all : ∀ f : Test, integrated A f v ∈ D) : A v ∈ D.topologicalClosure := by
  let K := D.topologicalClosure
  let _ : IsClosed (K : Set (Physical C)) := D.isClosed_topologicalClosure
  let Q := K.mkQL
  let g := fun t => Q (displaced A t v)
  have cg : Continuous g := Q.continuous.comp (displaced_cont A v)
  have null : ∀ᵐ t ∂volume, g t = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero cg.locallyIntegrable
    intro f smooth compact
    let h : Test := (compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp smooth)
    have eq : Q (integrated A h v) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
      (D.le_topologicalClosure (all h))
    rw [integrated_apply,← Q.integral_comp_comm (smear_integrable A h v)] at eq
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) eq
    rw [map_smul]
    exact (Complex.coe_smul (f t) (g t)).symm
  have z : g = fun _ => 0 := Measure.eq_of_ae_eq null cg continuous_const
  have e := congrFun z 0
  change Q (translation (law C) 0 (A (translation (law C) (-0) v))) = 0 at e
  rw [neg_zero,translation_zero,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at e
  exact (Submodule.Quotient.mk_eq_zero K).mp e

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.integrated_recovers

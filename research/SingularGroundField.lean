import research.MarkedTransport
import Foundations.Substitutions.Dynamics.TrapSwapRank
import Foundations.Substitutions.Dynamics.TrapSegmentBalance

/-! Direct reads of a singular packet. Occurrences are indexed before
the real and finite components are read. The two cuts belong to the
same walk and every deeper address retains the earlier residues. -/
namespace NativePisotInterface.Singular
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic Matrix
open scoped InnerProductSpace Classical Topology ENNReal
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
abbrev Edge (n : ℕ) := Overlap n × (ℕ × ℕ)
abbrev Address (n : ℕ) := Fin n → ℤ

structure ReturnPair (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (T : Finset (Overlap n)) where
  root : Overlap n
  mem : root ∈ T
  path : Bool → List (Edge n)
  legal : ∀ b, σ.IndexedOverlapWalk β ℓ root (path b) root
  depth : ℕ
  positive : 0 < depth
  size : ∀ b, (path b).length = depth
  separated : prefixTranslation β (fun e : Edge n => pos ℓ (σ.img e.1.1) e.2.1) (path false) ≠
    prefixTranslation β (fun e : Edge n => pos ℓ (σ.img e.1.1) e.2.1) (path true)

theorem returns (len : σ.LengthVec β ℓ) (ex : 1 < β) {T : Finset (Overlap n)}
    (tr : σ.IsTrapSet β ℓ T) (ne : T.Nonempty) : Nonempty (ReturnPair σ β ℓ T) := by
  obtain ⟨seed,hs⟩ := ne
  obtain ⟨o,ho,_,_,u,v,hu,hv,p,size,sep,_,_⟩ :=
    σ.exists_trap_returnPrefixComparison ex len tr hs
  exact ⟨⟨o,ho,(fun b => if b then v else u),
    (by intro b; cases b; exact hu; exact hv),u.length,p,
    (by intro b; cases b; rfl; exact size.symm),sep⟩⟩

def counts (σ : Subst n) (side : Bool) : List (Edge n) → Address n
  | [] => 0
  | e :: es => (σ.mat ^ es.length) *ᵥ
      ab (if side then (σ.img e.1.2.1).take e.2.2 else (σ.img e.1.1).take e.2.1) +
        counts σ side es

theorem counts_append (side : Bool) (u v : List (Edge n)) :
    counts σ side (u ++ v) = (σ.mat ^ v.length) *ᵥ counts σ side u + counts σ side v := by
  induction u with
  | nil => rw [List.nil_append,counts,mulVec_zero,zero_add]
  | cons a u ih =>
    rw [List.cons_append,counts,counts,ih,List.length_append,
      add_comm u.length,pow_add,← mulVec_mulVec,mulVec_add,add_assoc]

def duration (ℓ : Fin n → ℝ) (x : Address n) : ℝ := ∑ i, ℓ i * (x i : ℝ)

theorem duration_add (x y : Address n) :
    duration ℓ (x+y) = duration ℓ x + duration ℓ y := by
  simp only [duration,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem duration_power (len : σ.LengthVec β ℓ) (x : Address n) (k : ℕ) :
    duration ℓ ((σ.mat^k) *ᵥ x) = β^k * duration ℓ x := by
  induction k with
  | zero => rw [pow_zero,one_mulVec,pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,show duration ℓ (σ.mat *ᵥ ((σ.mat ^ k) *ᵥ x)) =
      β * duration ℓ ((σ.mat ^ k) *ᵥ x) from length_mulVec len _,ih,← mul_assoc,pow_succ']

theorem counts_read (len : σ.LengthVec β ℓ) (side : Bool) (u : List (Edge n)) :
    duration ℓ (counts σ side u) = prefixTranslation β (fun e : Edge n =>
      if side then pos ℓ (σ.img e.1.2.1) e.2.2 else pos ℓ (σ.img e.1.1) e.2.1) u := by
  induction u with
  | nil => simp [counts,duration,prefixTranslation]
  | cons a u ih =>
    rw [counts,duration_add,duration_power len,ih,prefixTranslation]
    cases side <;> simp only [Bool.false_eq_true,if_false,if_true,pos_eq_ab,duration]

variable {T : Finset (Overlap n)} (R : ReturnPair σ β ℓ T)

def walk (h : ℕ → Bool) : ℕ → List (Edge n)
  | 0 => []
  | m+1 => R.path (h m) ++ walk h m

theorem legal_walk (h : ℕ → Bool) (m : ℕ) :
    σ.IndexedOverlapWalk β ℓ R.root (walk R h m) R.root := by
  induction m with
  | zero => exact .nil _
  | succ m ih => exact (R.legal (h m)).append σ ih

theorem walk_depth (h : ℕ → Bool) (m : ℕ) : m ≤ (walk R h m).length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [walk,List.length_append,R.size,add_comm R.depth]
    exact Nat.add_le_add ih R.positive

theorem coherent_read (h : ℕ → Bool) (side : Bool) {i j : ℕ} (le : i ≤ j) :
    residue σ.mat i (counts σ side (walk R h j)) =
      residue σ.mat i (counts σ side (walk R h i)) := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    refine Eq.trans ?_ ih
    rw [walk,counts_append]
    apply (residue_eq σ.mat i _ _).mpr
    rw [add_sub_cancel_right]
    exact (mem_level σ.mat i _).mp
      (level_anti σ.mat (hj.trans (walk_depth R h j)) ⟨_,rfl⟩)

def address (h : ℕ → Bool) (side : Bool) : Internal σ.mat :=
  ⟨fun m => residue σ.mat m (counts σ side (walk R h m)),
    fun _ _ le => coherent_read R h side le⟩



theorem paired_clock (len : σ.LengthVec β ℓ) (u : List (Edge n)) (o : Overlap n)
    (legal : σ.IndexedOverlapWalk β ℓ o u o) :
    duration ℓ (counts σ true u) - duration ℓ (counts σ false u) =
      o.2.2 - β ^ u.length * o.2.2 := by
  rw [counts_read len,counts_read len]
  simp only [Bool.false_eq_true,if_true,if_false]
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm,← add_sub_assoc]
  exact (legal.offset_eq_prefixTranslations σ).symm

def gain (R : ReturnPair σ β ℓ T) (b : Bool) (side : Bool) :=
  duration ℓ (counts σ side (R.path b)) - duration ℓ (counts σ side (R.path (!b)))

theorem gain_pair (len : σ.LengthVec β ℓ) (b : Bool) :
    gain R b false ≠ 0 ∧ gain R b true = gain R b false := by
  have a := paired_clock len _ _ (R.legal b)
  have c := paired_clock len _ _ (R.legal (!b))
  rw [R.size] at a c
  constructor
  · unfold gain
    rw [sub_ne_zero,counts_read len,counts_read len]
    simp only [Bool.false_eq_true,if_false]
    cases b
    · exact R.separated
    · exact R.separated.symm
  · unfold gain
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact a.trans c.symm

theorem extension (len : σ.LengthVec β ℓ) (h : ℕ → Bool) (m : ℕ) (b side : Bool) :
    let u := R.path b ++ walk R h m
    let v := R.path (!b) ++ walk R h m
    σ.IndexedOverlapWalk β ℓ R.root u R.root ∧
      residue σ.mat m (counts σ side u) = AdelicSadic.read σ.mat m (address R h side) ∧
      duration ℓ (counts σ side u) - duration ℓ (counts σ side v) =
        β^(walk R h m).length * gain R b side := by
  intro u v
  refine ⟨(R.legal b).append σ (legal_walk R h m),?_,?_⟩
  · change residue σ.mat m (counts σ side (R.path b ++ walk R h m)) =
      residue σ.mat m (counts σ side (walk R h m))
    rw [counts_append,residue_eq,add_sub_cancel_right]
    exact (mem_level σ.mat m _).mp (level_anti σ.mat (walk_depth R h m) ⟨_,rfl⟩)
  · unfold u v
    rw [counts_append,counts_append,duration_add,duration_add,duration_power len,
      duration_power len,add_sub_add_right_eq_sub,gain,mul_sub]


/-- A recorded contrast uses one extension and its alternative at the
same address. Its normalization is fixed by the length of the common suffix. -/
def contrast (h : ℕ → Bool) (m : ℕ) (side : Bool) :=
  (duration ℓ (counts σ side (R.path (h m) ++ walk R h m)) -
    duration ℓ (counts σ side (R.path (!(h m)) ++ walk R h m))) / β^(walk R h m).length

theorem contrast_read (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h : ℕ → Bool) (m : ℕ) (side : Bool) :
    contrast R h m side = gain R (h m) false := by
  unfold contrast
  rw [(extension R len h m (h m) side).2.2,mul_div_cancel_left₀ _
    (pow_ne_zero _ (zero_lt_one.trans ex).ne')]
  cases side
  · rfl
  · exact (gain_pair R len (h m)).2

section Operators
open InnerProductSpace
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {D : CompletePacket L V ℝ} [Nonempty D.NC]
local notation "Ω" => groundState D
local notation "H" => Physical D
local notation "Op" => Physical D →L[ℂ] Physical D
local notation "Test" => YangMills.TestFunction

def Excited (x : H) : Prop := groundSector D x = x ∧ ⟪Ω,x⟫_ℂ = 0

/-- The two off-diagonal blocks fixed by the vacuum response and adjoint. -/
def transition (x : H) : Op :=
  rankOne ℂ x Ω + rankOne ℂ Ω x

theorem ground_inner : ⟪Ω,Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,ground_unit]
  simp

theorem transition_apply (x v : H) :
    transition x v = ⟪Ω,v⟫_ℂ • x + ⟪x,v⟫_ℂ • Ω := by
  rw [transition,_root_.add_apply,rankOne_apply,rankOne_apply]

theorem transition_adjoint (x : H) : (transition x).adjoint = transition x := by
  rw [transition,map_add,adjoint_rankOne,adjoint_rankOne,add_comm]

theorem transition_vacuum {x : H} (hx : Excited x) : transition x Ω = x := by
  rw [transition_apply,ground_inner,one_smul,inner_eq_zero_symm.mp hx.2,zero_smul,add_zero]

theorem transition_sector {x : H} (hx : Excited x) (v : H) :
    groundSector D (transition x v) = transition x v := by
  rw [transition_apply,map_add,map_smul,map_smul,hx.1,ground_in_sector]

/-- The field block read directly from an indexed pair of returns.
The excitation profile x belongs to the original spectral space. -/
def returnBlock (h : ℕ → Bool) (m : ℕ) (side : Bool) (x : H) : Op :=
  (contrast R h m side : ℂ) • transition x

theorem return_read (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h : ℕ → Bool) (m : ℕ) (side : Bool) {x : H} (hx : Excited x) :
    (returnBlock R h m side x).adjoint = returnBlock R h m side x ∧
    returnBlock R h m side x Ω = (gain R (h m) false : ℂ) • x ∧
    (∀ v, groundSector D (returnBlock R h m side x v) = returnBlock R h m side x v) := by
  rw [returnBlock,contrast_read R len ex]
  refine ⟨?_,?_,?_⟩
  · rw [map_smulₛₗ,transition_adjoint,Complex.conj_ofReal]
  · rw [_root_.smul_apply,transition_vacuum hx]
  · intro v
    rw [_root_.smul_apply,map_smul,transition_sector hx]

theorem field_adjoint (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h : ℕ → Bool) (m : ℕ) (side : Bool) {x : H} (hx : Excited x)
    (f : Test) (u v : H) :
    ⟪integrated (returnBlock R h m side x) f u,v⟫_ℂ =
    ⟪u,integrated (returnBlock R h m side x) (YangMills.conjugateTest f) v⟫_ℂ :=
  integrated_adjoint _ (return_read R len ex h m side hx).1 f _ (fun _ => rfl) u v

/-- Recovery uses the full spacetime test integral. -/
theorem response_recovery (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (h : ℕ → Bool) (m : ℕ) (side : Bool) {x : H} (hx : Excited x)
    (Q : Submodule ℂ H) (reads : ∀ f : Test, integrated (returnBlock R h m side x) f Ω ∈ Q) :
    x ∈ Q.topologicalClosure := by
  have hit := integrated_recovers (returnBlock R h m side x) Ω Q reads
  rw [(return_read R len ex h m side hx).2.1] at hit
  have nz : (gain R (h m) false : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gain_pair R len (h m)).1
  have undo := Q.topologicalClosure.smul_mem (gain R (h m) false : ℂ)⁻¹ hit
  rwa [inv_smul_smul₀ nz] at undo


/-- Read the original spectral measure on a finite window and remove
the vacuum coefficient on that same measure. -/
structure Window (D : CompletePacket L V ℝ) [Nonempty D.NC] where
  region : Set Momentum
  measurable : MeasurableSet region
  finite : law D region ≠ ⊤

def Window.packet (q : Window D) : H :=
  indicatorConstLp 2 q.measurable q.finite (1:ℂ)

def Window.response (q : Window D) : H :=
  groundSector D q.packet - ⟪Ω,groundSector D q.packet⟫_ℂ • Ω

theorem sector_idem (v : H) : groundSector D (groundSector D v) = groundSector D v := by
  have h := Foundations.Substitutions.YangMills.Spectral.inter (law D)
    stationaryOrMassive_meas stationaryOrMassive_meas
  rw [inter_self] at h
  exact DFunLike.congr_fun h v

theorem Window.excited (q : Window D) : Excited q.response := by
  unfold response
  constructor
  · rw [map_sub,map_smul,sector_idem,ground_in_sector]
  · rw [inner_sub_right,inner_smul_right,ground_inner,mul_one,sub_self]

theorem window_total (Q : Submodule ℂ H) (closed : IsClosed (Q : Set H))
    (vac : Ω ∈ Q) (has : ∀ q : Window D, q.response ∈ Q) :
    ∀ v : H, groundSector D v ∈ Q := by
  intro x
  refine Lp.induction (by simp : (2:ℝ≥0∞) ≠ ⊤) (fun v => groundSector D v ∈ Q) ?_ ?_ ?_ x
  · intro c s hs h
    let q : Window D := ⟨s,hs,h.ne⟩
    have mem := Q.add_mem (has q) (Q.smul_mem ⟪Ω,groundSector D q.packet⟫_ℂ vac)
    rw [Window.response,sub_add_cancel] at mem
    have eq : indicatorConstLp 2 hs h.ne c = c • q.packet := by
      apply Lp.ext
      have read : ⇑q.packet =ᵐ[law D] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn ..
      filter_upwards [read,Lp.coeFn_smul c q.packet,
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := h.ne) (c := c)] with p a b e
      rw [e,b,Pi.smul_apply,a]
      by_cases m : p ∈ s
      · rw [indicator_of_mem m,indicator_of_mem m,smul_eq_mul,mul_one]
      · rw [indicator_of_notMem m,indicator_of_notMem m,smul_zero]
    rw [Lp.simpleFunc.coe_indicatorConst,eq,map_smul]
    exact Q.smul_mem _ mem
  · intro f g _ _ _ hf hg
    rw [map_add]
    exact Q.add_mem hf hg
  · exact closed.preimage (groundSector D).continuous

def field (h : ℕ → Bool) (m : ℕ) (q : Window D) (f : Test) : Op :=
  integrated (returnBlock R h m false q.response) f

theorem field_translation (h : ℕ → Bool) (m : ℕ) (q : Window D) (f : Test)
    (s : Momentum) (v : H) :
    translation (law D) s (field R h m q f v) =
      field R h m q (testMove (slide s) f) (translation (law D) s v) :=
  integrated_covariant _ _ _ _

theorem field_sector (len : σ.LengthVec β ℓ) (ex : 1 < β) (h : ℕ → Bool)
    (m : ℕ) (q : Window D) (f : Test) (v : H) :
    groundSector D (field R h m q f v) = field R h m q f v := by
  let B := returnBlock R h m false q.response
  change groundSector D (integrated B f v) = integrated B f v
  rw [integrated_apply,← (groundSector D).integral_comp_comm (smear_integrable B f v)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have keep : ∀ x, groundSector D (B x) = B x :=
    (return_read R len ex h m false q.excited).2.2
  dsimp only
  rw [map_smul,displaced,ContinuousLinearMap.comp_apply,
    ground_sector_invariant,ContinuousLinearMap.comp_apply,keep]

def responses (h : ℕ → Bool) (m : ℕ) (D : CompletePacket L V ℝ) [Nonempty D.NC] :=
  Submodule.span ℂ (insert (groundState D)
    {v | ∃ (q : Window D) (f : Test), field R h m q f (groundState D) = v})

theorem field_total (len : σ.LengthVec β ℓ) (ex : 1 < β) (h : ℕ → Bool)
    (m : ℕ) : (responses R h m D).topologicalClosure = sectorSpace D := by
  let Q := responses R h m D
  have vac : Ω ∈ Q := Submodule.subset_span (mem_insert _ _)
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (groundSector D - ContinuousLinearMap.id ℂ H).isClosed_ker
    rintro v (rfl | ⟨q,f,rfl⟩)
    · exact sub_eq_zero.mpr (ground_in_sector D)
    · exact sub_eq_zero.mpr (field_sector R len ex h m q f Ω)
  · intro v hv
    have eq : groundSector D v = v := sub_eq_zero.mp hv
    have total := window_total Q.topologicalClosure Q.isClosed_topologicalClosure
      (Q.le_topologicalClosure vac) (fun q => response_recovery R len ex h m false q.excited Q
        (fun f => Submodule.subset_span (Or.inr ⟨q,f,rfl⟩))) v
    exact eq ▸ total


theorem independent_windows (moving : velocity D ≠ 0) :
    ∃ q r : Window D, q.response ≠ 0 ∧ r.response ∉ ℂ ∙ q.response := by
  have large (u : H) : ∃ r : Window D, r.response ∉ ℂ ∙ u := by
    by_contra none
    let Q := Submodule.span ℂ ({Ω,u} : Set H)
    have fin : FiniteDimensional ℂ Q := FiniteDimensional.span_of_finite ℂ
      ((Set.finite_singleton u).insert Ω)
    have vac : Ω ∈ Q := Submodule.subset_span (mem_insert _ _)
    have has (q : Window D) : q.response ∈ Q := by
      have mem : q.response ∈ ℂ ∙ u := Classical.byContradiction fun h => none ⟨q,h⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
      rw [← hc]
      exact Q.smul_mem c (Submodule.subset_span (Or.inr rfl))
    have sub : sectorSpace D ≤ Q := by
      intro v hv
      have eq : groundSector D v = v := sub_eq_zero.mp hv
      exact eq ▸ window_total Q Q.closed_of_finiteDimensional vac has v
    exact sector_infinite moving (Submodule.finiteDimensional_of_le sub)
  obtain ⟨q,nq⟩ := large 0
  obtain ⟨r,nr⟩ := large q.response
  exact ⟨q,r,fun h => nq (h.symm ▸ (Submodule.zero_mem _)),nr⟩

theorem two_orders {x y : H} (hx : Excited x) (hy : Excited y)
    (nx : x ≠ 0) (ind : y ∉ ℂ ∙ x) :
    transition x (transition y x) ≠ transition y (transition x x) := by
  intro eq
  have act (v : H) : transition v x = ⟪v,x⟫_ℂ • Ω := by
    rw [transition_apply,hx.2,zero_smul,zero_add]
  rw [act y,act x,map_smul,map_smul,transition_vacuum hx,transition_vacuum hy] at eq
  have nn : ⟪x,x⟫_ℂ ≠ 0 := fun h => nx (inner_self_eq_zero.mp h)
  apply ind
  exact Submodule.mem_span_singleton.mpr ⟨(⟪x,x⟫_ℂ)⁻¹ * ⟪y,x⟫_ℂ,by
    rw [mul_smul,eq,inv_smul_smul₀ nn]⟩

theorem block_exchange (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h : ℕ → Bool) (m : ℕ) :
    ∃ q r : Window D, ∃ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g ∧
      field R h m q f (field R h m r g q.response) ≠
        field R h m r g (field R h m q f q.response) := by
  obtain ⟨q,r,nq,ind⟩ := independent_windows moving
  refine ⟨q,r,?_⟩
  by_contra none
  have eq := integrated_contact (returnBlock R h m false q.response)
    (returnBlock R h m false r.response) q.response
    (fun f g sep => Classical.byContradiction fun ne => none ⟨f,g,sep,ne⟩)
  have nz : (contrast R h m false : ℂ) ≠ 0 := by
    rw [contrast_read R len ex]
    exact Complex.ofReal_ne_zero.mpr (gain_pair R len (h m)).1
  simp only [returnBlock,_root_.smul_apply,map_smul] at eq
  exact two_orders q.excited r.excited nq ind
    (smul_right_injective _ nz (smul_right_injective _ nz eq))

/-- The remaining block is determined on the vacuum by centering. This
identity tests the precise commutator required of the excited states. -/
def remainder (B : Op) : Op := B - transition (B Ω)

theorem remainder_zero (B : Op) (exc : Excited (B Ω)) : remainder B Ω = 0 := by
  rw [remainder,_root_.sub_apply,transition_vacuum exc,sub_self]

theorem excited_exchange (B C : Op)
    (b : B.adjoint = B) (c : C.adjoint = C)
    (eb : Excited (B Ω)) (ec : Excited (C Ω))
    (exchange : ∀ v : H, ∀ f g : Test, YangMills.FieldSystem.SpacelikeSeparated f g →
      integrated B f (integrated C g v) = integrated C g (integrated B f v))
    {v : H} (ev : Excited v) :
    remainder B (remainder C v) - remainder C (remainder B v) =
      ⟪B Ω,v⟫_ℂ • C Ω - ⟪C Ω,v⟫_ℂ • B Ω := by
  have rest (Y : Op) (_e : Excited (Y Ω)) (u : H) :
      remainder Y u = Y u - (⟪Ω,u⟫_ℂ • Y Ω + ⟪Y Ω,u⟫_ℂ • Ω) := by
    rw [remainder,_root_.sub_apply,transition_apply]
  have cancel (Y Z : Op) (y : Y.adjoint = Y) (z : Z.adjoint = Z)
      (ey : Excited (Y Ω)) (ez : Excited (Z Ω)) :
      remainder Y (remainder Z v) =
        Y (Z v) - ⟪Z Ω,v⟫_ℂ • Y Ω - ⟪Ω,Y (Z v)⟫_ℂ • Ω := by
    have pair (x : H) : ⟪Y Ω,x⟫_ℂ = ⟪Ω,Y x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,y]
    have orth : ⟪Ω,remainder Z v⟫_ℂ = 0 := by
      rw [rest Z ez,ev.2,zero_smul,zero_add,inner_sub_right,inner_smul_right,
        ground_inner,mul_one,← ContinuousLinearMap.adjoint_inner_right Z,z,sub_self]
    rw [rest Y ey,orth,zero_smul,zero_add,pair,rest Z ez,ev.2,zero_smul,zero_add,
      map_sub,map_smul,inner_sub_right,inner_smul_right,ey.2,mul_zero,sub_zero]
  rw [cancel B C b c eb ec,cancel C B c b ec eb,integrated_contact B C v (exchange v),
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_left]


theorem direct_hierarchy (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h : ℕ → Bool) (m : ℕ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (read : P.theory.fields.domain → H)
    (same : read P.theory.fields.vacuum = Ω)
    (labels : ∀ q : Window D, ∃ l, ∀ f u,
      read (P.theory.fields.field l f u) = field R h m q f (read u)) :
    ¬ P.Properties order := by
  intro props
  obtain ⟨q,r,f,k,sep,conflict⟩ := block_exchange R len ex moving h m
  obtain ⟨a,ha⟩ := labels q
  obtain ⟨b,hb⟩ := labels r
  let M := (field R h m q f).comp (field R h m r k) -
    (field R h m r k).comp (field R h m q f)
  have each (u : P.theory.fields.domain) : read u ∈ M.ker := by
    have eq := congrArg read (props.reconstruction.axioms.w3.locality a b f k sep u)
    rw [ha,hb,hb,ha] at eq
    exact sub_eq_zero.mpr eq
  have mem : q.response ∈ M.ker.topologicalClosure := by
    refine response_recovery R len ex h m false q.excited M.ker ?_
    intro l
    have v := each (P.theory.fields.field a l P.theory.fields.vacuum)
    rw [ha,same] at v
    exact v
  exact conflict (sub_eq_zero.mp (M.isClosed_ker.closure_subset mem))

end Operators

/-- All data come from one realized trap. The same packet determines
the return walks, finite residues, ground vector, and spectral windows. -/
theorem direct_packet (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ S)
      (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      let D := SourceMassBudget.Native.packet σ β ℓ ex.le len S tr.closed
      ∃ _ : Nonempty D.NC,
        D.neutralH *ᵥ (fun _ => 1) = 0 ∧ massGap D = 0 ∧ GroundSpectrum D ∧
        ∀ (h : ℕ → Bool) (m : ℕ),
          (∀ side j, m ≤ j → residue σ.mat m (counts σ side (walk paths h j)) =
            AdelicSadic.read σ.mat m (address paths h side)) ∧
          (∀ side, contrast paths h m side = gain paths (h m) false) ∧
          gain paths (h m) false ≠ 0 ∧
          (responses paths h m D).topologicalClosure = sectorSpace D ∧
          (∀ q : Window D, ∀ f t v, translation (law D) t (field paths h m q f v) =
            field paths h m q (testMove (slide t) f) (translation (law D) t v)) ∧
          (∀ q : Window D, ∀ f u v,
            ⟪field paths h m q f u,v⟫_ℂ =
              ⟪u,field paths h m q (YangMills.conjugateTest f) v⟫_ℂ) ∧
          (velocity D ≠ 0 → ∃ q r : Window D, ∃ f k : YangMills.TestFunction,
            YangMills.FieldSystem.SpacelikeSeparated f k ∧
            field paths h m q f (field paths h m r k q.response) ≠
              field paths h m r k (field paths h m q f q.response)) := by
  obtain ⟨S,tr,ne,actual,nc,_,_,kernel,zero,spectrum⟩ := singular_ground singular
  obtain ⟨paths⟩ := returns len ex tr ne
  refine ⟨S,tr,paths,actual,nc,kernel,zero,spectrum,?_⟩
  intro h m
  exact ⟨fun side _ le => coherent_read paths h side le,contrast_read paths len ex h m,
    (gain_pair paths len (h m)).1,field_total paths len ex h m,
    field_translation paths h m,fun q => field_adjoint paths len ex h m false q.excited,
    fun moving => block_exchange paths len ex moving h m⟩


section Interaction
open Foundations.Substitutions.YangMills
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {D : CompletePacket L V ℝ} [Nonempty D.NC]
local notation "Ω" => groundState D
local notation "H" => Physical D
local notation "Op" => Physical D →L[ℂ] Physical D
local notation "Test" => YangMills.TestFunction
local notation "U" => translation (law D)

/-- A finite native window on which the imaginary part of a spacelike
translation is strictly positive. Its support misses the vacuum. -/
theorem positive_wave_window (moving : velocity D ≠ 0) :
    ∃ (t : Momentum) (q : Window D), square t < 0 ∧ 0 < law D q.region ∧
      ∀ p ∈ q.region, 0 < square p ∧ 0 < (wave t p).im := by
  obtain ⟨m,pm,mem,_⟩ := D.first_positive_mass moving
  let a : MassPhase D := ⟨m,(phase_spectrum D moving m).mpr mem⟩
  let t : Momentum := EuclideanSpace.single 0 (1:ℝ)
  let u : Spatial := EuclideanSpace.single 0 (1:ℝ)
  have hz : energy t = 0 := by simp [energy,t,Fin.last]
  have hn : space t ≠ 0 := by
    intro h
    have e := congrArg (fun z : Spatial => z 0) h
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.castSucc (0 : Fin 3)) = 0 at e
    simp at e
  have neg : square t < 0 := by
    rw [square,hz,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  have pairing : ⟪shell D (a,u),t⟫_ℝ = 1 := by
    rw [show t = EuclideanSpace.single 0 (1:ℝ) from rfl,EuclideanSpace.inner_single_right]
    have first : shell D (a,u) 0 = 1 := by
      change space (shell D (a,u)) 0 = 1
      rw [shell_space]
      simp [u]
    simp [first]
  have sign : 0 < (wave t (shell D (a,u))).im := by
    rw [wave,pairing,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi one_pos ((by norm_num : (1:ℝ) < 3).trans Real.pi_gt_three)
  let ball := Metric.ball u 1
  let X := {p : Momentum | 0 < square p ∧ 0 < (wave t p).im} ∩ space ⁻¹' ball
  have wc : Continuous (wave t) := by
    rw [show wave t = (fun p => wave p t) from funext fun p => by rw [wave,wave,real_inner_comm]]
    exact wave_cont t
  have op : IsOpen X := ((isOpen_lt continuous_const
    ((energy_cont.pow 2).sub (space_cont.norm.pow 2))).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp wc))).inter
        (Metric.isOpen_ball.preimage space_cont)
  have off : (0:Momentum) ∉ X := by
    intro h
    have bad : 0 < square 0 := h.1.1
    rw [square,show energy 0 = 0 from rfl,show space 0 = 0 from rfl,norm_zero,sub_self] at bad
    exact lt_irrefl _ bad
  have eq : law D X = ((phaseMeasure D).prod volume) (shell D ⁻¹' X) := by
    rw [law,Measure.add_apply,Measure.dirac_apply' _ op.measurableSet,indicator_of_notMem off,
      zero_add,Measure.map_apply (shell_cont D).measurable op.measurableSet]
  have fin : law D X < ⊤ := by
    have sub : shell D ⁻¹' X ⊆ (univ : Set (MassPhase D)) ×ˢ ball := by
      intro x h
      have e : space (shell D x) ∈ ball := h.2
      rw [shell_space] at e
      exact ⟨mem_univ _,e⟩
    rw [eq]
    apply lt_of_le_of_lt (measure_mono sub)
    rw [Measure.prod_prod,measure_univ,one_mul]
    exact measure_ball_lt_top
  refine ⟨t,⟨X,op.measurableSet,fin.ne⟩,neg,?_,fun _ h => h.1⟩
  change 0 < law D X
  rw [eq]
  let Y := (fun p : Spatial => shell D (a,p)) ⁻¹' X
  have oy : IsOpen Y := op.preimage ((shell_cont D).comp (continuous_const.prodMk continuous_id))
  have inside : u ∈ Y := by
    refine ⟨⟨?_,sign⟩,?_⟩
    · change 0 < square (shell D (a,u))
      rw [shell_square]
      exact sq_pos_of_pos pm
    · change space (shell D (a,u)) ∈ ball
      rw [shell_space]
      exact Metric.mem_ball_self one_pos
  have sub : ({a} : Set (MassPhase D)) ×ˢ Y ⊆ shell D ⁻¹' X := by
    rintro ⟨b,p⟩ ⟨hb,hp⟩
    change b = a at hb
    subst b
    exact hp
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (phase_atom D a).ne'
    (oy.measure_pos volume ⟨u,inside⟩).ne')


theorem window_phase (moving : velocity D ≠ 0) :
    ∃ (t : Momentum) (q : Window D), square t < 0 ∧
      0 < (⟪q.response,U t q.response⟫_ℂ).im := by
  obtain ⟨t,q,neg,mass,positive⟩ := positive_wave_window moving
  have read : ⇑q.packet =ᵐ[law D] q.region.indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn ..
  have off : (0 : Momentum) ∉ q.region := by
    intro h
    have bad := (positive _ h).1
    rw [square,show energy 0 = 0 from rfl,show space 0 = 0 from rfl,norm_zero,sub_self] at bad
    exact lt_irrefl _ bad
  have inside : groundSector D q.packet = q.packet := by
    apply Lp.ext
    filter_upwards [Foundations.Substitutions.YangMills.Spectral.read (law D)
      stationaryOrMassive_meas q.packet,read] with p e h
    refine e.trans ?_
    by_cases a : p ∈ stationaryOrMassive
    · exact indicator_of_mem a _
    · rw [indicator_of_notMem a,h,indicator_of_notMem (show p ∉ q.region from
        fun b => a (Or.inr (positive p b).1))]
  have centered : ⟪Ω,q.packet⟫_ℂ = 0 := by
    have dis : ({0} : Set Momentum) ∩ q.region = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨rfl,h⟩
      exact off h
    rw [groundState,Window.packet,L2.inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_singleton 0) q.measurable (by rw [origin_weight]; exact ENNReal.one_ne_top) q.finite,dis]
    simp
  refine ⟨t,q,neg,?_⟩
  rw [Window.response,inside,centered,zero_smul,sub_zero,L2.inner_def]
  let f (p : Momentum) := ⟪q.packet p,U t q.packet p⟫_ℂ
  have int : Integrable f (law D) := L2.integrable_inner _ _
  change 0 < Complex.imCLM (∫ p, f p ∂law D)
  rw [← Complex.imCLM.integral_comp_comm int]
  have eq : (fun p => Complex.imCLM (f p)) =ᵐ[law D]
      q.region.indicator (fun p => (wave t p).im) := by
    filter_upwards [read,move_ae (law D) t q.packet] with p h e
    change (⟪q.packet p,move (law D) t q.packet p⟫_ℂ).im = _
    rw [e,h]
    by_cases mem : p ∈ q.region
    · rw [indicator_of_mem mem,indicator_of_mem mem,mul_one]
      simp
    · rw [indicator_of_notMem mem,indicator_of_notMem mem,inner_zero_left,Complex.zero_im]
  rw [integral_congr_ae eq]
  have nn (p : Momentum) : 0 ≤ q.region.indicator (fun p => (wave t p).im) p := by
    by_cases mem : p ∈ q.region
    · rw [indicator_of_mem mem]; exact (positive p mem).2.le
    · rw [indicator_of_notMem mem]
  rw [integral_pos_iff_support_of_nonneg nn ((Complex.imCLM.integrable_comp int).congr eq)]
  apply lt_of_lt_of_le mass (measure_mono _)
  intro p mem
  change q.region.indicator (fun p => (wave t p).im) p ≠ 0
  rw [indicator_of_mem mem]
  exact (positive p mem).2.ne'


/-- Locality on two real tests forces a real vacuum coefficient at
every spacelike displacement, before choosing an excited-state action. -/
theorem spacelike_real (B : Op)
    (realPair : ∀ f g : Test, YangMills.conjugateTest f = f → YangMills.conjugateTest g = g →
      YangMills.FieldSystem.SpacelikeSeparated f g →
      (⟪integrated B f Ω,integrated B g Ω⟫_ℂ).im = 0)
    (t : Momentum) (ht : square t < 0) :
    (⟪B Ω,U t (B Ω)⟫_ℂ).im = 0 := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.2 - p.1) < 0} :=
    isOpen_lt (cs.comp (continuous_snd.sub continuous_fst)) continuous_const
  obtain ⟨X,Y,hx,zx,hy,ty,sep⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show ((0:Momentum),t) ∈ _ from by change square (t-0) < 0; rwa [sub_zero]))
  have fixed (s : Momentum) : U s Ω = Ω :=
    (ground_fixed D Ω).mpr ⟨1,one_smul _ _⟩ s
  have atZero : displaced B 0 Ω = B Ω := by
    simp only [displaced,ContinuousLinearMap.comp_apply,neg_zero,translation_zero,
      ContinuousLinearMap.id_apply]
  have atT : displaced B t Ω = U t (B Ω) := by
    rw [displaced,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,fixed]
  rw [← atT,← atZero]
  refine recover_real B Ω _ Y hy ?_ t ty
  intro g rg sg
  apply flip_real
  refine recover_real B Ω _ X hx ?_ 0 zx
  intro f rf sf
  apply flip_real
  apply realPair f g rf rg
  intro x a y b
  change Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare (d := 3) (x-y) < 0
  rw [← neg_sub,Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare_neg]
  exact sep (show (x,y) ∈ X ×ˢ Y from ⟨sf a,sg b⟩)


/-- The imaginary part is fixed by the vacuum read alone. A change on
the orthogonal complement cannot change this test. -/
theorem interaction_test (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (moving : velocity D ≠ 0) (h : ℕ → Bool) (m : ℕ) :
    ∃ (q : Window D) (f g : Test), YangMills.conjugateTest f = f ∧
      YangMills.conjugateTest g = g ∧ YangMills.FieldSystem.SpacelikeSeparated f g ∧
      (⟪field R h m q f Ω,field R h m q g Ω⟫_ℂ).im ≠ 0 := by
  obtain ⟨t,q,ht,pos⟩ := window_phase moving
  refine ⟨q,?_⟩
  by_contra none
  let B := returnBlock R h m false q.response
  have eq := spacelike_real B (fun f g rf rg sep =>
    Classical.byContradiction fun hit => none ⟨f,g,rf,rg,sep,hit⟩) t ht
  have read : B Ω = (gain R (h m) false : ℂ) • q.response :=
    (return_read R len ex h m false q.excited).2.1
  rw [read,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re] at eq
  have nz := (gain_pair R len (h m)).1
  exact (mul_ne_zero nz (mul_ne_zero nz pos.ne')) eq


/-- The excited part of a read of the same native event is its spectral
projection restricted to nonzero timelike momenta. -/
def Window.live (q : Window D) := q.region ∩ {p : Momentum | 0 < square p}

theorem Window.live_meas (q : Window D) : MeasurableSet q.live :=
  q.measurable.inter (isOpen_lt continuous_const
    ((energy_cont.pow 2).sub (space_cont.norm.pow 2))).measurableSet

def Window.interaction (q : Window D) : Op := projection (law D) q.live

theorem Window.intersection (q r : Window D) :
    q.interaction.comp r.interaction = projection (law D) (q.live ∩ r.live) :=
  Foundations.Substitutions.YangMills.Spectral.inter _ q.live_meas r.live_meas

theorem Window.interaction_sector (q : Window D) :
    (groundSector D).comp q.interaction = q.interaction :=
  positive_preserved D q.live q.live_meas (fun _ h => h.2)

theorem Window.interaction_vacuum (q : Window D) : q.interaction Ω = 0 := by
  have off : (0 : Momentum) ∉ q.live := by
    intro h
    have bad := h.2
    change 0 < square 0 at bad
    rw [square,show energy 0 = 0 from rfl,show space 0 = 0 from rfl,norm_zero,sub_self] at bad
    exact lt_irrefl _ bad
  have read : ⇑Ω =ᵐ[law D] ({0}:Set Momentum).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn ..
  apply Lp.ext
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read (law D) q.live_meas Ω,
    read,Lp.coeFn_zero ℂ 2 (law D)] with p e a b
  refine e.trans (Eq.trans ?_ b.symm)
  by_cases hp : p ∈ q.live
  · rw [indicator_of_mem hp,a,indicator_of_notMem (show p ∉ ({0}:Set Momentum) from
      fun eq => off ((show p = 0 from eq) ▸ hp))]
    rfl
  · exact indicator_of_notMem hp _

def interactionBlock (h : ℕ → Bool) (m : ℕ) (q : Window D) : Op :=
  (contrast R h m false : ℂ) • (transition q.response + q.interaction)

theorem interaction_adjoint (h : ℕ → Bool) (m : ℕ) (q : Window D) :
    (interactionBlock R h m q).adjoint = interactionBlock R h m q := by
  have e : q.interaction.adjoint = q.interaction :=
    Foundations.Substitutions.YangMills.Spectral.adjoint _ q.live_meas
  rw [interactionBlock,map_smulₛₗ,Complex.conj_ofReal,map_add,transition_adjoint,e]

theorem same_vacuum_read (h : ℕ → Bool) (m : ℕ) (q : Window D) (B : Op)
    (same : B Ω = returnBlock R h m false q.response Ω) (f : Test) :
    integrated B f Ω = field R h m q f Ω := by
  have fixed (s : Momentum) : U s Ω = Ω :=
    (ground_fixed D Ω).mpr ⟨1,one_smul _ _⟩ s
  rw [field,integrated_apply,integrated_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [displaced,ContinuousLinearMap.comp_apply,fixed,same]

theorem interaction_read (h : ℕ → Bool) (m : ℕ) (q : Window D) (f : Test) :
    integrated (interactionBlock R h m q) f Ω = field R h m q f Ω := by
  apply same_vacuum_read
  rw [interactionBlock,returnBlock,_root_.smul_apply,_root_.add_apply,
    Window.interaction_vacuum,add_zero,_root_.smul_apply]

/-- Only the vacuum two-point data are prescribed here. The public
field may act arbitrarily on the remainder of its common domain. -/
theorem vacuum_obstruction (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h : ℕ → Bool) (m : ℕ)
    {G : YangMills.HilbertSpace} {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem G labels)
    (read : ∀ q : Window D, ∃ l : labels.carrier,
      (∀ f : Test, YangMills.conjugateTest f = f → ∀ u v : fields.domain,
        ⟪(fields.field l f u).val,v.val⟫_ℂ = ⟪u.val,(fields.field l f v).val⟫_ℂ) ∧
      ∀ f g : Test, YangMills.conjugateTest f = f → YangMills.conjugateTest g = g →
        ⟪(fields.field l f fields.vacuum).val,(fields.field l g fields.vacuum).val⟫_ℂ =
        ⟪field R h m q f Ω,field R h m q g Ω⟫_ℂ) : ¬ fields.LocalCommutativity := by
  intro loc
  obtain ⟨q,f,g,rf,rg,sep,ne⟩ := interaction_test R len ex moving h m
  obtain ⟨l,sym,pair⟩ := read q
  apply ne
  rw [← pair f g rf rg]
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,sym g rg,sym f rf,loc l l g f _ fields.vacuum]
  intro x hx y hy
  change Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare (d := 3) (x-y) < 0
  rw [← neg_sub,Foundations.Substitutions.Evolution.LorentzChart.minkowskiSquare_neg]
  exact sep y hy x hx


/-- A correction may mix different positive energies and need not
commute with the window projections. Only its value on the ground
vector is prescribed. -/
theorem correction_test (len : σ.LengthVec β ℓ) (ex : 1 < β) (moving : velocity D ≠ 0)
    (h : ℕ → Bool) (m : ℕ) (extra : Window D → Op)
    (excited : ∀ q, extra q Ω = 0) (symmetric : ∀ q, (extra q).adjoint = extra q) :
    let B := fun q => returnBlock R h m false q.response + extra q
    ∃ (q : Window D) (f g : Test), YangMills.FieldSystem.SpacelikeSeparated f g ∧
      integrated (B q) f (integrated (B q) g Ω) ≠
        integrated (B q) g (integrated (B q) f Ω) := by
  intro B
  obtain ⟨q,f,g,rf,rg,sep,ne⟩ := interaction_test R len ex moving h m
  have same : B q Ω = returnBlock R h m false q.response Ω := by
    unfold B
    rw [_root_.add_apply,excited,add_zero]
  have sym : (B q).adjoint = B q := by
    unfold B
    rw [map_add,symmetric,(return_read R len ex h m false q.excited).1]
  refine ⟨q,f,g,sep,fun eq => ne ?_⟩
  rw [← same_vacuum_read R h m q _ same f,← same_vacuum_read R h m q _ same g]
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,integrated_adjoint _ sym g g
    (fun x => congrArg (fun u : Test => u x) rg.symm),
    integrated_adjoint _ sym f f (fun x => congrArg (fun u : Test => u x) rf.symm),eq]

/-- The public test uses only two-point readings on real tests of
Hermitian labels. Neither the ambient Hilbert space nor the actions
on excited states have to be identified. -/
theorem interaction_hierarchy (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (moving : velocity D ≠ 0) (h : ℕ → Bool) (m : ℕ)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (matchesPair : ∀ q : Window D, ∃ l : P.labels.carrier, P.theory.adjointLabel l = l ∧
      ∀ f k : Test, YangMills.conjugateTest f = f → YangMills.conjugateTest k = k →
        ⟪(P.theory.fields.field l f P.theory.fields.vacuum).val,
          (P.theory.fields.field l k P.theory.fields.vacuum).val⟫_ℂ =
        ⟪integrated (interactionBlock R h m q) f Ω,integrated (interactionBlock R h m q) k Ω⟫_ℂ) :
    ¬ P.Properties order := by
  intro props
  have ax := props.reconstruction.axioms
  refine vacuum_obstruction R len ex moving h m P.theory.fields ?_ ax.w3.locality
  intro q
  obtain ⟨l,starLabel,pair⟩ := matchesPair q
  refine ⟨l,?_,?_⟩
  · intro f rf x y
    have e := ax.w1.adjoint l f x y
    rwa [starLabel,rf] at e
  · intro f k rf rk
    rw [pair f k rf rk,interaction_read,interaction_read]

/-- Kinematic covariance holds for the singular sector and each
intersection, including boosts, even at zero ground mass. -/
theorem frame_sector (g : Change) (p : Momentum) :
    g.mat p ∈ stationaryOrMassive ↔ p ∈ stationaryOrMassive := by
  have eq : g.mat p = 0 ↔ p = 0 := by
    refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
    have e := DFunLike.congr_fun g.left p
    change g.revMat (g.mat p) = p at e
    rw [h,map_zero] at e
    exact e.symm
  change (g.mat p = 0 ∨ 0 < square (g.mat p)) ↔ (p = 0 ∨ 0 < square p)
  rw [eq,(g.preserves p).1]

theorem frame_intersection (g : Change) (q r : Window D) :
    g.mat ⁻¹' (q.live ∩ r.live) =
    (g.mat ⁻¹' q.region ∩ g.mat ⁻¹' r.region) ∩ {p | 0 < square p} := by
  ext p
  change ((g.mat p ∈ q.region ∧ 0 < square (g.mat p)) ∧
          (g.mat p ∈ r.region ∧ 0 < square (g.mat p))) ↔
          (g.mat p ∈ q.region ∧ g.mat p ∈ r.region) ∧ 0 < square p
  rw [(g.preserves p).1]
  exact ⟨fun a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,⟨a.1.2,a.2⟩⟩⟩

end Interaction
end
end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.direct_packet
#print axioms NativePisotInterface.Singular.interaction_test
#print axioms NativePisotInterface.Singular.correction_test
#print axioms NativePisotInterface.Singular.interaction_hierarchy
#print axioms NativePisotInterface.Singular.frame_sector
#print axioms NativePisotInterface.Singular.frame_intersection

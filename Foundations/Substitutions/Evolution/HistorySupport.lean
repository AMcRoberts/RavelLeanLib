import Foundations.Substitutions.Evolution.InternalObserver
import Foundations.Substitutions.Evolution.MemoryCurvature
import Foundations.Substitutions.Evolution.PisotChart
import Foundations.Substitutions.AdelicSadic.TheoremB
import Foundations.Substitutions.Bell.SourceTangent

/-! Local firing windows on prefixes decoded from the full Adelic quotient.
Refinement depth k fixes the displacement and time scale. At that depth S
determines both the active port and the interval from arrival to consumption. -/
namespace Foundations.Substitutions.Evolution.HistorySupport
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.AdelicSadic SadicGeomContext Matrix
open CausalSectors BoundaryClock AncestryMemory LorentzChart
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ} {S : Finset (Addr n)}

def incoming (S : Finset (Addr n)) (u : Fin n → ℝ) (p x : Addr n) :=
  date S u p + (observedLength u x - observedLength u p)

theorem incoming_le (cut : ConvexCut S) {p x : Addr n} (hp : p ∈ S) (hx : x ∈ S)
    (le : p ≤ x) : incoming S u p x ≤ date S u x :=
  BoundaryClock.propagate cut (date_legal S u) hp hx le

theorem wait_exact {p x : Addr n} (hp : p ∈ S) (hx : x ∈ S) (i : Fin n)
    (edge : x = p + Pi.single i 1) :
    date S u x - incoming S u p x =
      observedLength u (origin S u p - origin S u x) := by
  rw [← InternalObserver.read_duration hp hx i edge,incoming,
    show observedLength u x = observedLength u p + u i from edge ▸ weight_step u p i,
    add_sub_cancel_left,sub_add_eq_sub_sub]

theorem wait_zero_iff (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β u) {p x : Addr n} (hp : p ∈ S) (hx : x ∈ S) (i : Fin n)
    (edge : x = p + Pi.single i 1) :
    date S u x = incoming S u p x ↔ origin S u p = origin S u x := by
  rw [incoming,show observedLength u x = observedLength u p + u i from edge ▸ weight_step u p i,
    add_sub_cancel_left,eq_comm (a := origin S u p),InternalObserver.branch det pol len hp hx i edge]

/-- The excess over flight time on four parallel edges is exactly the
alternating contribution to the integrated cube deficit. -/
theorem cube_wait (S : Finset (Addr n)) (u : Fin n → ℝ)
    (x : ℕ → Addr n) (i : Fin n) (mem : ∀ a, x a ∈ S)
    (edge : ∀ a, x (2*a+1) = x (2*a) + Pi.single i 1) :
    let delay := fun a => observedLength u (origin S u (x (2*a)) - origin S u (x (2*a+1)))
    MemoryCurvature.contrast (fun a => date S u (x a)) =
      (delay 1 - delay 0) - (delay 3 - delay 2) := by
  intro delay
  have pair (a : ℕ) : date S u (x (2*a)) - date S u (x (2*a+1)) = -(delay a + u i) := by
    unfold delay
    rw [← InternalObserver.read_duration (mem _) (mem _) i (edge a),sub_add_cancel,neg_sub]
  rw [MemoryCurvature.four_links]
  change (date S u (x (2*0)) - date S u (x (2*0+1)) -
    (date S u (x (2*1)) - date S u (x (2*1+1)))) -
    (date S u (x (2*2)) - date S u (x (2*2+1)) -
    (date S u (x (2*3)) - date S u (x (2*3+1)))) = _
  rw [pair,pair,pair,pair]
  abel

/-- The observation instant may be anywhere in the actual waiting interval.
The root has r = 0 and occupies the single instant at which it opens. -/
structure Port (S : Finset (Addr n)) (u : Fin n → ℝ) where
  r : ℕ
  prev : Addr n
  site : Addr n
  prev_mem : prev ∈ S
  site_mem : site ∈ S
  atTime : ℝ
  arrived : incoming S u prev site ≤ atTime
  pending : atTime ≤ date S u site

def walk (base : Addr n) (w : ℤ → Fin n) : ℕ → Addr n
  | 0 => base
  | r+1 => walk base w r + Pi.single (w r) 1

theorem walk_mono (base : Addr n) (w : ℤ → Fin n) : Monotone (walk base w) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [walk]
  exact (edge_lt (show Edge (walk base w r) _ from ⟨w r,rfl⟩)).le

theorem walk_cont (base : Addr n) (r : ℕ) : Continuous (fun w : ℤ → Fin n => walk base w r) := by
  induction r with
  | zero => exact continuous_const
  | succ r ih =>
    have h : Continuous (fun a : Fin n => (Pi.single a 1 : Addr n)) := continuous_of_discreteTopology
    exact ih.add (h.comp (continuous_apply (r : ℤ)))

variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4)
    {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}

def slice (a : Port D ℓ) : Set (ShiftSpace F seq) := {w |
  walk base w.val (a.r-1) = a.prev ∧ walk base w.val a.r = a.site}

theorem slice_clopen (a : Port D ℓ) : IsClopen (slice seq base a) := by
  have h (r : ℕ) (v : Addr 4) : IsClopen {w : ShiftSpace F seq | walk base w.val r = v} :=
    (isClopen_discrete ({v} : Set (Addr 4))).preimage
      ((walk_cont base r).comp continuous_subtype_val)
  exact (h _ _).inter (h _ _)

def support (a : Port D ℓ) : Set (canonicalCtx F).GroupSpace :=
  (canonicalCtx F).decode seq (by decide) axis rfl ⁻¹' slice seq base a

theorem support_meas (a : Port D ℓ) : MeasurableSet (support seq axis base a) :=
  (canonicalCtx F).decode_meas seq (by decide) axis rfl (slice_clopen seq base a).isOpen.measurableSet

theorem common_order (cut : ConvexCut D) {a b : Port D ℓ}
    (h : (support seq axis base a ∩ support seq axis base b).Nonempty) (r : a.r ≤ b.r) :
    a.site ≤ b.site ∧ (a.r < b.r →
      observedLength ℓ b.site - observedLength ℓ a.site ≤ b.atTime - a.atTime) := by
  obtain ⟨g,ag,bg⟩ := h
  let w := (canonicalCtx F).decode seq (by decide) axis rfl g
  have ha : w ∈ slice seq base a := ag
  have hb : w ∈ slice seq base b := bg
  have le : a.site ≤ b.site := ha.2 ▸ hb.2 ▸ walk_mono base w.val r
  refine ⟨le,fun lt => ?_⟩
  have prior : a.site ≤ b.prev := by
    rw [← ha.2,← hb.1]
    exact walk_mono base w.val (Nat.le_sub_one_of_lt lt)
  have d := BoundaryClock.propagate cut (date_legal D ℓ) a.site_mem b.prev_mem prior
  apply le_sub_iff_add_le.mpr
  calc
    _ = a.atTime + (observedLength ℓ b.prev - observedLength ℓ a.site) +
        (observedLength ℓ b.site - observedLength ℓ b.prev) := by abel
    _ ≤ incoming D ℓ b.prev b.site := add_le_add_left
      ((add_le_add_left a.pending _).trans d) _
    _ ≤ _ := b.arrived

end
end Foundations.Substitutions.Evolution.HistorySupport

namespace Foundations.Substitutions.Evolution.HistorySupport
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.AdelicSadic SadicGeomContext Matrix
open CausalSectors BoundaryClock AncestryMemory LorentzChart
noncomputable section

variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4)
    {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ} {σ : Subst 4} {β : ℝ} {k : ℕ}
    {L : (Fin 4 → ℝ) →ₗ[ℝ] Event 3}

/-- Numerator placement uses the substitution depth. The last coordinate
uses the actual receiver date in that frame's time units. -/
def position (σ : Subst 4) (β : ℝ) (k : ℕ) (L : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (a : Port D ℓ) : Event 3 :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (spatial (L (real (chart σ k 0 a.site)))).ofLp (β^k * a.atTime))

theorem pos_space (a : Port D ℓ) : spatial (position σ β k L a) =
    spatial (L (real (chart σ k 0 a.site))) := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

theorem pos_time (a : Port D ℓ) : time (position σ β k L a) = β^k * a.atTime :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (β^k * a.atTime) (spatial (L (real (chart σ k 0 a.site)))).ofLp

theorem space_sub (x y : Event 3) : spatial (x-y) = spatial x - spatial y := rfl
theorem time_sub (x y : Event 3) : time (x-y) = time x - time y := rfl

theorem common_causal (cut : ConvexCut D) (det : σ.mat.det ≠ 0)
    (pos : 0 < β) (len : σ.LengthVec β ℓ)
    (tm : ∀ v, time (L v) = ℓ ⬝ᵥ v) (causal : Causal σ k L)
    {a b : Port D ℓ} (h : (support seq axis base a ∩ support seq axis base b).Nonempty)
    (r : a.r ≤ b.r) :
    0 ≤ minkowskiSquare (position σ β k L b - position σ β k L a) := by
  rcases r.eq_or_lt with e | lt
  · obtain ⟨g,ag,bg⟩ := h
    let w := (canonicalCtx F).decode seq (by decide) axis rfl g
    have ha : w ∈ slice seq base a := ag
    have hb : w ∈ slice seq base b := bg
    have same : a.site = b.site := by rw [← ha.2,← hb.2,e]
    rw [minkowskiSquare,space_sub,pos_space,pos_space,same,sub_self,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact sq_nonneg _
  obtain ⟨le,dt⟩ := common_order seq axis base cut h lt.le
  obtain ⟨_,path⟩ := (chart_order σ k det 0 a.site b.site).mpr le
  have cone := path_cone causal path
  have clock (x : Addr 4) : time (L (real (chart σ k 0 x))) = β^k * observedLength ℓ x := by
    rw [tm,chart,zero_add]
    exact ResetBranching.length_pow len k x
  rw [real_sub,map_sub] at cone
  change ‖spatial _‖ ≤ time _ at cone
  rw [space_sub,time_sub,clock,clock,← mul_sub] at cone
  apply cone_nonneg
  change ‖spatial _‖ ≤ time _
  rw [space_sub,pos_space,pos_space,time_sub,pos_time,pos_time,← mul_sub]
  exact cone.trans (mul_le_mul_of_nonneg_left (dt lt) (pow_nonneg pos.le _))

theorem disjoint_of_spacelike (cut : ConvexCut D) (det : σ.mat.det ≠ 0)
    (pos : 0 < β) (len : σ.LengthVec β ℓ)
    (tm : ∀ v, time (L v) = ℓ ⬝ᵥ v) (causal : Causal σ k L)
    {a b : Port D ℓ}
    (sp : minkowskiSquare (position σ β k L a - position σ β k L b) < 0) :
    Disjoint (support seq axis base a) (support seq axis base b) := by
  apply Set.disjoint_left.mpr
  intro g ga gb
  rcases le_total b.r a.r with ba | ab
  · exact sp.not_ge (common_causal seq axis base cut det pos len tm causal ⟨g,gb,ga⟩ ba)
  rw [← neg_sub,minkowskiSquare_neg] at sp
  exact sp.not_ge (common_causal seq axis base cut det pos len tm causal ⟨g,ga,gb⟩ ab)

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.disjoint_of_spacelike
#print axioms Foundations.Substitutions.Evolution.HistorySupport.cube_wait

namespace Foundations.Substitutions.Evolution.HistorySupport
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.AdelicSadic SadicGeomContext Matrix
open CausalSectors BoundaryClock AncestryMemory LorentzChart
noncomputable section

variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4)
    {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}

/-- One ordered prefix has both the incidence-lattice placement and
the compatible finite coordinate at every refinement. -/
theorem lift_walk (σ : Subst 4) (w : ℤ → Fin 4) (r k : ℕ) :
    let x := walk base w r
    let next := walk base w (r+1)
    chart σ k 0 next = chart σ k 0 x + jump σ k (w r) ∧
    AdelicSadic.diagonal σ.mat (chart σ k 0 x) =
      act σ.mat k (AdelicSadic.diagonal σ.mat x) := by
  intro x next
  change chart σ k 0 (x + Pi.single (w r) 1) = _ ∧ _
  simp only [chart,CausalSectors.jump,zero_add,mulVec_add,act_diag,and_self]

/-- The local time coordinate includes the actual waiting cost, which
is zero on a tight edge and strictly positive on a change of origin. -/
theorem switch_wait {σ : Subst 4} {β : ℝ} (cut : ConvexCut D)
    (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β ℓ) {p x : Addr 4} (hp : p ∈ D) (hx : x ∈ D)
    (i : Fin 4) (edge : x = p + Pi.single i 1) (k : ℕ) :
    0 < β^k * (date D ℓ x - incoming D ℓ p x) ↔ origin D ℓ p ≠ origin D ℓ x := by
  have le := incoming_le (u := ℓ) cut hp hx (edge_lt (show Edge p x from ⟨i,edge⟩)).le
  rw [mul_pos_iff_of_pos_left (pow_pos (zero_lt_one.trans pol.2.1) _),sub_pos,
    lt_iff_le_and_ne, and_iff_right le,ne_comm,Ne,wait_zero_iff det pol len hp hx i edge]

def start (ℓ : Fin 4 → ℝ) (h : base ∈ D) : Port D ℓ :=
  ⟨0,base,base,h,h,date D ℓ base,by simp [incoming],le_rfl⟩

def firstPort (ℓ : Fin 4 → ℝ) (cut : ConvexCut D) (h : base ∈ D)
    (i : Fin 4) (m : base + Pi.single i 1 ∈ D) : Port D ℓ :=
  ⟨1,base,base + Pi.single i 1,h,m,date D ℓ (base + Pi.single i 1),
    incoming_le cut h m (edge_lt (show Edge base _ from ⟨i,rfl⟩)).le,le_rfl⟩

theorem start_all (h : base ∈ D) : slice seq base (start base ℓ h) = Set.univ := by
  exact Set.eq_univ_of_forall fun w => ⟨rfl,rfl⟩

theorem first_iff (cut : ConvexCut D) (h : base ∈ D) (i : Fin 4)
    (m : base + Pi.single i 1 ∈ D) (w : ShiftSpace F seq) :
    w ∈ slice seq base (firstPort base ℓ cut h i m) ↔ w.val 0 = i := by
  change (_ ∧ base + Pi.single (w.val 0) (1:ℤ) = base + Pi.single i 1) ↔ _
  constructor
  · intro a
    have eq := congrFun (add_left_cancel a.2) i
    by_contra ne
    rw [Pi.single_eq_of_ne (Ne.symm ne),Pi.single_eq_same] at eq
    exact zero_ne_one eq
  · intro e
    exact ⟨rfl,by rw [e]⟩

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.switch_wait

namespace Foundations.Substitutions.Evolution.HistorySupport
open MeasureTheory Set Filter CausalSectors PisotSpec.AdelicSadic SadicGeomContext
noncomputable section
variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4)
local notation "W" => ShiftSpace F seq

def initial (i : Fin 4) : Set W := {w | w.val 0 = i}

theorem initial_clopen (i : Fin 4) : IsClopen (initial seq i) :=
  (isClopen_discrete ({i} : Set (Fin 4))).preimage
    ((continuous_apply (0:ℤ)).comp continuous_subtype_val)

/-- With positive Haar probability a native tick enters a different
first-letter cylinder. Otherwise almost every decoded word has period one. -/
theorem changes :
    let G := canonicalCtx F
    let code := G.decode seq (by decide) axis rfl
    let z := G.project (G.tick axis)
    ∃ i : Fin 4, ¬ ∀ᵐ x ∂G.haar, code (x+z) ∈ initial seq i → code x ∈ initial seq i := by
  intro G code z
  by_contra! h
  have each : ∀ᵐ x ∂G.haar, ∀ i, code (x+z) ∈ initial seq i → code x ∈ initial seq i :=
    ae_all_iff.mpr h
  have one : ∀ᵐ x ∂G.haar, (code x).val 1 = (code x).val 0 := by
    filter_upwards [each,G.decode_orbit seq (by decide) axis rfl 1] with x h e
    have same : (code x).val 0 = (code (x+z)).val 0 := h _ rfl
    have t : G.orbit axis 1 x = x+z := by rw [orbit,one_zsmul]
    have shifted : code (x+z) = iterateShift seq 1 (code x) := t ▸ e
    rw [shifted] at same
    exact same.symm
  have all : ∀ᵐ x ∂G.haar, ∀ t : ℤ, (code x).val (t+1) = (code x).val t := by
    apply ae_all_iff.mpr
    intro t
    filter_upwards [(G.move_haar axis t).quasiMeasurePreserving.ae one,
      G.decode_orbit seq (by decide) axis rfl t] with x h e
    change code (G.orbit axis t x) = iterateShift seq t (code x) at e
    rw [e] at h
    change (code x).val (1+t) = (code x).val (0+t) at h
    rwa [add_comm 1,zero_add] at h
  obtain ⟨x,hx⟩ := all.exists
  exact G.subshift_aperiodic (by decide) seq (code x).val (code x).property 1 Nat.one_pos (funext hx)

end
end Foundations.Substitutions.Evolution.HistorySupport

namespace Foundations.Substitutions.Evolution.HistorySupport
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.AdelicSadic SadicGeomContext Matrix Filter
open CausalSectors BoundaryClock LorentzChart PisotLorentz
noncomputable section

/-- The spatial quotient is taken along the very Perron vector used
by the Adelic decoder. Applying eventual causality to twice the spatial
functional certifies strict separation in the original chart. -/
theorem strict_chart (F : Family 4) (i : F.ι) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] Event 3, Function.Injective L ∧
      (∀ x, time (L x) = F.ell ⬝ᵥ x) ∧
      (∀ x, spatial (L (proj (canonicalCtx F).u F.ell x)) = spatial (L x)) ∧
      ∀ᶠ k in atTop, Causal (F.subst i) k L ∧
        ∀ j, ‖spatial (L (real (CausalSectors.jump (F.subst i) k j)))‖ < F.beta^k * F.ell j := by
  let G := canonicalCtx F
  let r := G.u
  let σ := F.subst i
  have nz : r ≠ 0 := fun h => (G.positive 0).ne' (congrFun h 0)
  have hr : realMat σ *ᵥ r = F.beta • r := by
    unfold realMat σ
    rw [F.same_mat]
    exact funext G.hu_right
  obtain ⟨S,hs⟩ := exists_quotient (d := 3) nz
  have blind : S r = 0 := by
    change r ∈ LinearMap.ker S
    rw [hs]
    exact Submodule.mem_span_singleton_self r
  let L := assemble (lengthPairing F.ell) S
  have tm (x) : time (L x) = F.ell ⬝ᵥ x := assemble_time _ _ _
  have sp (x) : spatial (L x) = S x := assemble_spatial _ _ _
  refine ⟨L,?_,tm,?_,?_⟩
  · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have e : L x = 0 := hx
    have h : x ∈ LinearMap.ker S := by
      change S x = 0
      rw [← sp,e]
      rfl
    have t : F.ell ⬝ᵥ x = 0 := by rw [← tm,e]; rfl
    rw [hs] at h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [dotProduct_smul,smul_eq_mul] at t
    have ne : F.ell ⬝ᵥ r ≠ 0 := G.huv
    rw [(mul_eq_zero.mp t).resolve_right ne,zero_smul]
  · intro x
    change spatial (L (proj r F.ell x)) = _
    rw [sp,sp,proj,map_sub,map_smul,blind,smul_zero,sub_zero]
  · have pol : IsPisotPoly σ.mat.charpoly F.beta := (F.same_mat i).symm ▸ F.pisot
    have det : σ.mat.det ≠ 0 := (F.same_mat i).symm ▸ F.nonsingular
    let M := assemble (lengthPairing F.ell) ((2:ℝ) • S)
    have mt (x) : time (M x) = F.ell ⬝ᵥ x := assemble_time _ _ _
    have ms (x) : spatial (M x) = (2:ℝ) • S x := assemble_spatial _ _ _
    have mb : spatial (M r) = 0 := by rw [ms,blind,smul_zero]
    have lb : spatial (L r) = 0 := by rw [sp,blind]
    filter_upwards [eventually_causal pol det (F.lengths i) hr nz L tm lb,
      eventually_causal pol det (F.lengths i) hr nz M mt mb] with k h k2
    refine ⟨h,fun j => ?_⟩
    have le := k2 j
    change ‖spatial (M (real (CausalSectors.jump σ k j)))‖ ≤ time (M _) at le
    rw [ms,mt,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at le
    have ht : F.ell ⬝ᵥ real (CausalSectors.jump σ k j) = F.beta ^ k * F.ell j := by
      rw [real_jump (d := 3),length_pow (F.lengths i),dotProduct_single,mul_one]
    rw [ht] at le
    rw [sp]
    have positive : 0 < F.beta ^ k * F.ell j :=
      mul_pos (pow_pos (zero_lt_one.trans F.pisot.2.1) _) ((F.lengths i).1 j)
    by_contra! ge
    exact (lt_mul_of_one_lt_left positive (by norm_num : (1:ℝ) < 2)).not_ge
      ((mul_le_mul_of_nonneg_left ge (by norm_num : (0:ℝ) ≤ 2)).trans le)

theorem first_timelike {D : Finset (Addr 4)} (base : Addr 4) (ℓ : Fin 4 → ℝ)
    (cut : ConvexCut D) (h : base ∈ D) (i : Fin 4) (m : base + Pi.single i 1 ∈ D)
    (σ : Subst 4) {β : ℝ} (pos : 0 < β) (k : ℕ) (L : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (strict : ‖spatial (L (real (CausalSectors.jump σ k i)))‖ < β^k * ℓ i) :
    0 < minkowskiSquare (position σ β k L (firstPort base ℓ cut h i m) -
      position σ β k L (start base ℓ h)) := by
  have step : chart σ k 0 (base + Pi.single i 1) - chart σ k 0 base =
      CausalSectors.jump σ k i := by
    rw [chart,chart,zero_add,zero_add,mulVec_add,add_sub_cancel_left]
    rfl
  have d := (date_legal D ℓ).2 base h i m
  have bound := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr d) (pow_nonneg pos.le k)
  rw [minkowskiSquare,sub_pos,time_sub,space_sub,pos_space,pos_space,pos_time,pos_time,
    ← space_sub]
  change ‖spatial (L (real (chart σ k 0 (base + Pi.single i 1))) - L (real (chart σ k 0 base)))‖ ^ 2 < _
  rw [← map_sub,← real_sub,step,← mul_sub]
  exact pow_lt_pow_left₀ (strict.trans_le bound) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.strict_chart

namespace Foundations.Substitutions.Evolution.HistorySupport
open Set PisotSpec.AdelicSadic SadicGeomContext
noncomputable section
open scoped Classical
variable {F : Family 4} (seq : ℕ → F.ι)
local notation "W" => ShiftSpace F seq

/-- A mask at index r only sees the decoded prefix through that letter. -/
def Available (r : ℕ) (A : Set W) :=
  ∀ v w : W, (∀ j : ℕ, j ≤ r → v.val j = w.val j) → (v ∈ A ↔ w ∈ A)

theorem available_first (i : Fin 4) (r : ℕ) : Available seq r (initial seq i) := by
  intro v w eq
  change v.val 0 = i ↔ w.val 0 = i
  exact iff_of_eq (congrArg (fun j => j = i) (eq 0 (Nat.zero_le _)))

theorem available_all (r : ℕ) : Available seq r univ := fun _ _ _ => Iff.rfl

/-- Finite intersections and complements of time-shifted one-letter
reads suffice for all clopen windows of the two-sided word space. -/
theorem clopen_from_letters (P : Set W → Prop) (top : P univ)
    (comp : ∀ A, IsClopen A → P A → P Aᶜ)
    (meet : ∀ A B, IsClopen A → IsClopen B → P A → P B → P (A ∩ B))
    (letter : ∀ t : ℤ, ∀ i, P {w : W | w.val t = i})
    (X : Set W) (hx : IsClopen X) : P X := by
  let Q := fun A => IsClopen A ∧ P A
  have neg {A} (h : Q A) : Q Aᶜ := ⟨h.1.compl,comp A h.1 h.2⟩
  have union {A B} (a : Q A) (b : Q B) : Q (A ∪ B) := by
    have h := neg (A := Aᶜ ∩ Bᶜ) ⟨a.1.compl.inter b.1.compl,
      meet _ _ a.1.compl b.1.compl (neg a).2 (neg b).2⟩
    rwa [compl_inter,compl_compl,compl_compl] at h
  have many {ι : Type} (s : Finset ι) (A : ι → Set W) (h : ∀ i, Q (A i)) :
      Q (⋃ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty =>
      have e := neg (A := univ) ⟨isClopen_univ,top⟩
      simpa using e
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact union (h i) ih
  have around (v : X) : ∃ A : Set W, Q A ∧ v.val ∈ A ∧ A ⊆ X := by
    let D (t : ℤ) : Set W := {w | w.val t = v.val.val t}ᶜ
    have good (t) : Q (D t) := neg (A := {w : W | w.val t = v.val.val t})
      ⟨(isClopen_discrete ({v.val.val t} : Set (Fin 4))).preimage
        ((continuous_apply t).comp continuous_subtype_val),letter _ _⟩
    have cover : Xᶜ ⊆ ⋃ t, D t := by
      intro w hw
      by_contra bad
      have e : w = v.val := Subtype.ext (funext fun t => by
        by_contra ne
        exact bad (mem_iUnion.mpr ⟨t,ne⟩))
      exact hw (e.symm ▸ v.property)
    obtain ⟨s,hs⟩ := hx.compl.isClosed.isCompact.elim_finite_subcover D
      (fun t => (good t).1.isOpen) cover
    refine ⟨_,neg (many s D good),?_,?_⟩
    · intro h
      obtain ⟨t,_,ht⟩ := mem_iUnion₂.mp h
      exact ht rfl
    · intro w hw
      exact Classical.byContradiction fun h => hw (hs h)
  choose A good mem sub using around
  obtain ⟨s,hs⟩ := hx.isClosed.isCompact.elim_finite_subcover A
    (fun v => (good v).1.isOpen) (fun v h => mem_iUnion.mpr ⟨⟨v,h⟩,mem ⟨v,h⟩⟩)
  have e : X = ⋃ i ∈ s, A i := subset_antisymm hs (iUnion₂_subset fun i _ => sub i)
  exact e.symm ▸ (many s A good).2

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.clopen_from_letters

namespace Foundations.Substitutions.Evolution.HistorySupport
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open BoundaryClock CausalSectors AncestryMemory CutMemory LorentzChart MemoryCurvature
noncomputable section
variable {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}

/-- The observer's remaining time in the projected frame, reconstructed
from the current incoming registers alone. k is held fixed throughout. -/
theorem projected_countdown (σ : Subst 4) (β : ℝ) (k : ℕ)
    (L : (Fin 4 → ℝ) →ₗ[ℝ] Event 3) (cut : ConvexCut D)
    (a : Port D ℓ) (closed : a.atTime = date D ℓ a.site) (cursor : Addr 4)
    (pending : a.site ∈ future D (date D ℓ) (observedLength ℓ cursor))
    (now : 0 ≤ observedLength ℓ cursor)
    (ready : ∀ y ∈ future D (date D ℓ) (observedLength ℓ cursor), ¬ y < a.site) :
    let remaining := fun j : Fin 4 => observedLength ℓ
      (AncestryMemory.clear ℓ (relative D ℓ cursor (a.site - Pi.single j 1) j))
    time (position σ β k L a) - β^k * observedLength ℓ cursor =
      β^k * (insert (0 : ℝ) (Finset.univ.image remaining)).max' (Finset.insert_nonempty _ _) := by
  intro remaining
  rw [pos_time,closed,← mul_sub,ready_from_marks cut pending now ready]

/-- The contribution of the four incoming waits to the difference of
integrated angular deficits over a common observation horizon. -/
theorem curvature_from_origins (D V : Finset (Addr 4)) (ℓ : Fin 4 → ℝ)
    (x : ℕ → Addr 4) (i : Fin 4) (hd : ∀ j, x j ∈ D) (hv : ∀ j, x j ∈ V)
    (edge : ∀ a, x (2*a+1) = x (2*a) + Pi.single i 1) (H : ℝ) :
    let δ := fun (S : Finset (Addr 4)) (a : ℕ) =>
      observedLength ℓ (origin S ℓ (x (2*a)) - origin S ℓ (x (2*a+1)))
    let K := fun S => (δ S 1 - δ S 0) - (δ S 3 - δ S 2)
    contrast (fun j => H - date V ℓ (x j)) - contrast (fun j => H - date D ℓ (x j)) =
      K D - K V := by
  intro δ K
  have eq (S : Finset (Addr 4)) (h : ∀ j, x j ∈ S) :
      contrast (fun j => H - date S ℓ (x j)) = -K S := by
    have e : contrast (fun j => H - date S ℓ (x j)) =
        contrast (fun _ => H) - contrast (fun j => date S ℓ (x j)) := by
      unfold contrast
      ring
    rw [e,uniform,zero_sub,cube_wait S ℓ x i h edge]
  rw [eq V hv,eq D hd,neg_sub_neg]

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.projected_countdown
#print axioms Foundations.Substitutions.Evolution.HistorySupport.curvature_from_origins

namespace Foundations.Substitutions.Evolution.HistorySupport
open MeasureTheory Set Filter CausalSectors BoundaryClock AncestryMemory
open LorentzChart PisotSpec.NonunitReturnSeparation PisotSpec.AdelicSadic SadicGeomContext
open Foundations.Substitutions.Bell.FaceRace
noncomputable section
variable {D : Finset (Addr 4)} {ℓ : Fin 4 → ℝ}

/-- The two endpoints are determined by the incoming edge, including
the case in which it is tight. -/
def Port.enter (p : Port D ℓ) : Port D ℓ :=
  { p with atTime := incoming D ℓ p.prev p.site, arrived := le_rfl,
           pending := p.arrived.trans p.pending }

def Port.consume (p : Port D ℓ) : Port D ℓ :=
  { p with atTime := date D ℓ p.site, arrived := p.arrived.trans p.pending,
           pending := le_rfl }

theorem endpoint_clock (p : Port D ℓ) (σ : PisotSpec.Subst 4) (β : ℝ)
    (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3) :
    let start := position σ β k M p.enter
    let finish := position σ β k M p.consume
    spatial finish = spatial start ∧
    time finish - time start = β^k * (date D ℓ p.site - incoming D ℓ p.prev p.site) ∧
    minkowskiSquare (finish-start) = (time finish - time start)^2 := by
  intro start finish
  have eq : spatial finish = spatial start := by
    unfold finish start
    rw [pos_space,pos_space]
    rfl
  refine ⟨eq,?_,?_⟩
  · unfold finish start
    rw [pos_time,pos_time,mul_sub]
    rfl
  · rw [minkowskiSquare,space_sub,eq,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
        sub_zero,time_sub]

/-- A competing earlier root supplies actual delay, with no added
holding time. The first edge is in the chosen direction. -/
theorem delayed_edge (pos : ∀ j, 0 < ℓ j) (base : Addr 4) (i : Fin 4) :
    ∃ D : Finset (Addr 4), ConvexCut D ∧ base ∈ D ∧ base + Pi.single i 1 ∈ D ∧
      incoming D ℓ base (base + Pi.single i 1) < date D ℓ (base + Pi.single i 1) := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨n,hn⟩ := exists_nat_gt (ℓ i / ℓ j)
  have long := (div_lt_iff₀ (pos j)).mp hn
  let x := base + Pi.single i (1:ℤ)
  let z := x - Pi.single j (n:ℤ)
  let S := twoCones base z x
  have bx : base ≤ x := (edge_lt (show Edge base x from ⟨i,rfl⟩)).le
  have zx : z ≤ x := sub_le_self _ (by
    intro a
    simp only [Pi.single_apply, Pi.zero_apply]
    split
    · exact Int.natCast_nonneg _
    · exact le_rfl)
  have zb : ¬ z ≤ base := by
    intro h
    have e := h i
    simp [z,x,Pi.single_eq_of_ne (Ne.symm ne)] at e
  have bh : base ∈ S := Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨le_rfl,bx⟩))
  have zh : z ∈ S := Finset.mem_union.mpr (.inr (Finset.mem_Icc.mpr ⟨le_rfl,zx⟩))
  have xh : x ∈ S := Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨bx,le_rfl⟩))
  have eq : firstHeight S ℓ base = observedLength ℓ base := by
    obtain ⟨y,hy,yb,e⟩ := first_attained S ℓ bh
    rcases Finset.mem_union.mp hy with a|a
    · exact e.trans (congrArg _ (le_antisymm yb (Finset.mem_Icc.mp a).1))
    · exact (zb ((Finset.mem_Icc.mp a).1.trans yb)).elim
  have hz : observedLength ℓ z < observedLength ℓ base := by
    have unit : observedLength ℓ (Pi.single j (n:ℤ)) = n * ℓ j := by
      simp [observedLength,Pi.single_apply,mul_comm]
    unfold z
    rw [difference,unit]
    unfold x
    rw [weight_step, sub_lt_iff_lt_add]
    exact add_lt_add_right long _
  refine ⟨S,two_convex _ _ _,bh,xh,?_⟩
  change incoming S ℓ base x < date S ℓ x
  rw [incoming,date,eq,sub_self,zero_add,date]
  exact sub_lt_sub_left ((first_le zh zx).trans_lt hz) _

variable {F : Family 4} (seq : ℕ → F.ι)
open scoped Classical
local notation "W" => ShiftSpace F seq

/-- Two legal continuations after the very same first letter. -/
theorem branching : ∃ a b : W, a.val 0 = b.val 0 ∧ a.val 1 ≠ b.val 1 := by
  by_contra! unique
  let G := canonicalCtx F
  obtain ⟨w,hw⟩ := G.shift_nonempty seq
  let v : W := ⟨w,hw⟩
  have nextSame (s t : ℤ) (e : w s = w t) : w (s+1) = w (t+1) := by
    have h := unique (iterateShift seq s v) (iterateShift seq t v)
    change w (0+s) = w (0+t) → w (1+s) = w (1+t) at h
    rw [zero_add,zero_add,add_comm 1,add_comm 1] at h
    exact h e
  let next (i : Fin 4) : Fin 4 :=
    if h : ∃ t, w t = i then w (h.choose+1) else i
  have step (t : ℤ) : next (w t) = w (t+1) := by
    have h : ∃ s, w s = w t := ⟨t,rfl⟩
    unfold next
    rw [dif_pos h]
    exact nextSame _ _ h.choose_spec
  have orbit (t : ℤ) (n : ℕ) : (next^[n]) (w t) = w (t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,step,Int.natCast_succ,add_assoc]
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n])
  have period (a b : ℕ) (lt : a < b) (eq : next^[a] = next^[b]) : False := by
    apply G.subshift_aperiodic (by decide) seq w hw (b-a) (Nat.sub_pos_of_lt lt)
    funext t
    have h := congrFun eq (w (t-a))
    rw [orbit,orbit,sub_add_cancel] at h
    rw [Int.natCast_sub lt.le, show t + ((b:ℤ)-a) = t-a+b by abel]
    exact h.symm
  exact (lt_or_gt_of_ne ne).elim (fun h => period a b h e) (fun h => period b a h e.symm)

end
end Foundations.Substitutions.Evolution.HistorySupport

namespace Foundations.Substitutions.Evolution.HistorySupport
open MeasureTheory Set Filter PisotSpec.AdelicSadic SadicGeomContext
noncomputable section
variable {F : Family 4} (seq : ℕ → F.ι) (axis : Fin 4)
local notation "W" => ShiftSpace F seq

def pairWindow (i j : Fin 4) : Set W := {w | w.val 0 = i ∧ w.val 1 = j}

theorem pair_clopen (i j : Fin 4) : IsClopen (pairWindow seq i j) :=
  (initial_clopen seq i).inter ((isClopen_discrete ({j} : Set (Fin 4))).preimage
    ((continuous_apply (1:ℤ)).comp continuous_subtype_val))

theorem pair_available (i j : Fin 4) : Available seq 1 (pairWindow seq i j) := by
  intro v w eq
  have e : v.val 0 = w.val 0 := eq 0 (Nat.zero_le _)
  have f : v.val 1 = w.val 1 := eq 1 le_rfl
  change (v.val 0 = i ∧ v.val 1 = j) ↔ _
  rw [e,f]
  rfl

set_option maxHeartbeats 600000 in
/-- The same history can enter both nonempty windows at two different
integer phases. No independence or external choice of a transition law. -/
theorem joint_visit {A B : Set W} (a : IsOpen A) (b : IsOpen B)
    (na : A.Nonempty) (nb : B.Nonempty) :
    let G := canonicalCtx F
    let code := G.decode seq (by decide) axis rfl
    ∃ t : ℤ, ¬ ∀ᵐ x ∂G.haar, code x ∈ A → code (G.orbit axis t x) ∉ B := by
  intro G code
  by_contra never
  have avoids : ∀ᵐ x ∂G.haar, ∀ t : ℤ, code x ∈ A → code (G.orbit axis t x) ∉ B :=
    ae_all_iff.mpr fun t => Classical.byContradiction fun h => never ⟨t,h⟩
  have uniform : ∀ᵐ x ∂G.haar, ∀ r : ℤ, ∀ t : ℤ,
      code (G.orbit axis r x) ∈ A → code (G.orbit axis t (G.orbit axis r x)) ∉ B :=
    ae_all_iff.mpr fun r => (G.move_haar axis r).quasiMeasurePreserving.ae avoids
  have shifts : ∀ᵐ x ∂G.haar, ∀ t : ℤ, code (G.orbit axis t x) = iterateShift seq t (code x) :=
    ae_all_iff.mpr fun t => G.decode_orbit seq (by decide) axis rfl t
  obtain ⟨x,h,e⟩ := (uniform.and shifts).exists
  have dense := G.shift_dense seq (code x)
  obtain ⟨r,hr⟩ := dense.exists_mem_open a na
  obtain ⟨s,hs⟩ := dense.exists_mem_open b nb
  have orbit_eq : G.orbit axis (s-r) (G.orbit axis r x) = G.orbit axis s x := by
    have add {Y : Type} [AddCommGroup Y] (x y : Y) :
        x + r • y + (s-r) • y = x + s • y := by rw [add_assoc,← add_smul,add_sub_cancel]
    exact add x (G.project (G.tick axis))
  have no := h r (s-r)
  rw [orbit_eq,e r,e s] at no
  exact no hr hs

end
end Foundations.Substitutions.Evolution.HistorySupport
#print axioms Foundations.Substitutions.Evolution.HistorySupport.delayed_edge
#print axioms Foundations.Substitutions.Evolution.HistorySupport.branching
#print axioms Foundations.Substitutions.Evolution.HistorySupport.joint_visit

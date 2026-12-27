import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGSpectrum
import Foundations.Substitutions.WilsonTick.RavelCloverNativeTimeAction
import Foundations.Substitutions.WilsonTick.ExactWilsonMain
import Foundations.Substitutions.YangMills.GaugeTagged

/-! The ATG overlap packet acts on sections of the selected Wilson sector
over the original tiling probability. The displacement acts on both
coordinates. The spectral statements refer to the packet Hamiltonian.
The Wilson time action on constant sections is the original one. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime
open MeasureTheory _root_.YangMills Set Bands.Wordwise Repoint
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.YangMills PairedOccurrenceEnumeration
open PisotSpec PisotSpec.Subst PisotSpec.ATGConclusions PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Ravel.Suspension Ravel.History
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {A : History.Family g slope} {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows} {P : Action D A C} (Q : Translation P)
  {n : ℕ} {σ : Subst n} {ℓ : Fin n → ℝ} {β : ℝ}
  {μ : Measure (Hull σ ℓ)} (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ)

/-- Move the observation point on the tiling and the original Wilson
trace vectors by the same elapsed time. -/
def along (t : ℝ) : Lp (sectorSpace P) 2 μ →L[ℂ] Lp (sectorSpace P) 2 μ :=
  ((Q.op 0 t).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℂ ((flow σ ℓ).act t) (inv t)).toContinuousLinearMap

theorem along_ae (t : ℝ) (x : Lp (sectorSpace P) 2 μ) :
    ∀ᵐ T ∂μ, along Q inv t x T = Q.op 0 t (x ((flow σ ℓ).act t T)) := by
  have inner := Lp.coeFn_compMeasurePreserving x (inv t)
  have outer := (Q.op 0 t).toLinearIsometry.toContinuousLinearMap.coeFn_compLp
    (Lp.compMeasurePreserving _ (inv t) x)
  filter_upwards [inner,outer] with T i o
  exact o.trans (congrArg (Q.op 0 t) i)

theorem along_norm (t : ℝ) (x : Lp (sectorSpace P) 2 μ) :
    ‖along Q inv t x‖ = ‖x‖ := by
  let y := Lp.compMeasurePreservingₗᵢ ℂ ((flow σ ℓ).act t) (inv t) (p := 2) (E := sectorSpace P)
  have h : ∀ᵐ T ∂μ, ‖along Q inv t x T‖ = ‖y x T‖ := by
    filter_upwards [along_ae Q inv t x,Lp.coeFn_compMeasurePreserving x (inv t)] with T a b
    exact (congrArg norm a).trans (((Q.op 0 t).norm_map _).trans (congrArg norm b.symm))
  exact (le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))).trans (y.norm_map x)

set_option maxHeartbeats 600000 in
theorem along_add (t u : ℝ) (x : Lp (sectorSpace P) 2 μ) :
    along Q inv t (along Q inv u x) = along Q inv (u+t) x := by
  apply Lp.ext
  filter_upwards [along_ae Q inv t (along Q inv u x),
    (inv t).quasiMeasurePreserving.ae (along_ae Q inv u x),
    along_ae Q inv (u+t) x] with T a b c
  refine a.trans ((congrArg (Q.op 0 t) b).trans ((Q.add 0 0 u t _).trans ?_))
  rw [zero_add,c,(flow σ ℓ).add_act]

theorem along_zero (x : Lp (sectorSpace P) 2 μ) : along Q inv 0 x = x := by
  apply Lp.ext
  filter_upwards [along_ae Q inv 0 x] with T h
  exact h.trans ((Q.zero _).trans (congrArg x ((flow σ ℓ).zero_act T)))

section Packet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : ℝ → E →L[ℂ] E) (iso : ∀ t x, ‖U t x‖ = ‖x‖)
    (add : ∀ t u x, U t (U u x) = U (u+t) x)
variable {V : Type} [Fintype V] [DecidableEq V] (B : CompletePacket (Fin n) V ℝ)

def offset (j : B.NC) : ℝ := separation (B.state j.val)

def edge (j k : B.NC) := U (offset B j - offset B k)

/-- The time shift used on a particular edge comes from its two indexed
prefixes. Two occurrences of the same target retain their multiplicity. -/
theorem edge_index (j k : B.NC) (e : (ℕ × ℕ) × PairState (Fin n) ℝ)
    (he : e ∈ B.children j.val) (hk : B.target j.val e.1 = k.val) :
    edge U B j k = U (offset B j -
      (B.system.beta * offset B j + weight B.system.length (edgeCode B j.val e.1 0))) := by
  apply congrArg U
  have h := edge_transport B j.val e he
  rw [hk] at h
  exact congrArg (offset B j - ·) h

variable [Nonempty B.NC]

def lifted (x : E) (v : B.NC → ℝ) (j : B.NC) :=
  (v j : ℂ) • U (offset B j) x

omit [Nonempty B.NC] in
include add in
theorem transported (x : E) (v : B.NC → ℝ) (j k : B.NC) :
    edge U B j k (lifted U B x v k) =
      (v k : ℂ) • U (offset B j) x := by
  rw [edge,lifted,map_smul,add,add_sub_cancel]

omit [Nonempty B.NC] in
include add in
theorem intertwine (x : E) (v : B.NC → ℝ) :
    taggedTransfer B.ncKernel (edge U B) () (lifted U B x v) =
      lifted U B x (B.neutralSurvival.mulVec v) := by
  funext j
  change (∑ k, (B.neutralSurvival j k : ℂ) •
    edge U B j k (lifted U B x v k)) = _
  simp only [transported U add,smul_smul]
  rw [← Finset.sum_smul]
  unfold lifted
  simp only [Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]

include iso in
theorem native_floor (f : B.NC → E) :
    B.neutralGroundEnergy * (∑ j, ‖f j‖^2) ≤
      ∑ j, ‖f j - taggedTransfer B.ncKernel (edge U B) () f j‖^2 := by
  by_cases ok : ∀ j : B.NC, B.ReachesCoincidence j
  · exact native_tagged_gap B ok (edge U B) (fun _ _ _ => (iso _ _).le) f
  · rw [B.neutral_zero_iff_closed.mpr (B.closed_nc_iff_not_all_reach.mpr ok),zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty B.NC] in
include iso in
theorem lifted_norm (x : E) (v : B.NC → ℝ) :
    ∑ j, ‖lifted U B x v j‖^2 = (∑ j, v j ^ 2) * ‖x‖^2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [lifted,norm_smul,iso,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

omit [Nonempty B.NC] in
include add in
theorem lifted_residual (x : E) (v : B.NC → ℝ) :
    lifted U B x v - taggedTransfer B.ncKernel (edge U B) () (lifted U B x v) =
      lifted U B x ((1-B.neutralSurvival).mulVec v) := by
  rw [intertwine U add,Matrix.sub_mulVec,Matrix.one_mulVec]
  funext j
  rw [Pi.sub_apply,lifted,lifted,lifted,Pi.sub_apply,Complex.ofReal_sub,sub_smul]

omit [Nonempty B.NC] in
theorem packet_mode {e : ℝ} (mem : e ∈ spectrum ℝ B.neutralH) :
    ∃ v : B.NC → ℝ, (∑ j, v j ^ 2) = 1 ∧
      (∑ j, ((1 - B.neutralSurvival).mulVec v j)^2) = e := by
  have h := (neutral_positive_semidefinite B.system.beta
    (fun i : B.NC => B.mass i.val) B.ncCountMatrix).isHermitian
  change B.neutralH.IsHermitian at h
  rw [h.spectrum_real_eq_range_eigenvalues] at mem
  obtain ⟨j,rfl⟩ := mem
  let v := (h.eigenvectorBasis j).ofLp
  have norm : (∑ i, v i ^ 2) = 1 := by
    have q := PiLp.norm_sq_eq_of_L2 (fun _ : B.NC => ℝ) (h.eigenvectorBasis j)
    rw [h.eigenvectorBasis.orthonormal.1 j,one_pow] at q
    simpa only [Real.norm_eq_abs,sq_abs] using q.symm
  let M := 1 - B.neutralSurvival
  have eq : (M.transpose * M).mulVec v = h.eigenvalues j • v := h.mulVec_eigenvectorBasis j
  refine ⟨v,norm,?_⟩
  have z := congrArg (fun u => dotProduct v u) eq
  change dotProduct v ((M.transpose * M).mulVec v) = dotProduct v (h.eigenvalues j • v) at z
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_smul] at z
  simp only [dotProduct,← sq,norm,smul_eq_mul,mul_one] at z
  exact z

theorem ground_mem : B.neutralGroundEnergy ∈ spectrum ℝ B.neutralH := by
  have h := (neutral_positive_semidefinite B.system.beta
    (fun i : B.NC => B.mass i.val) B.ncCountMatrix).isHermitian
  change B.neutralH.IsHermitian at h
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  have eq : B.neutralGroundEnergy = h.eigenvalues i :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
      (Finset.le_inf' Finset.univ_nonempty _ lo)
  rw [eq]
  exact h.eigenvalues_mem_spectrum_real i

omit [Nonempty B.NC] in
include iso add in
theorem attain (x : E) {e : ℝ} (mem : e ∈ spectrum ℝ B.neutralH) :
    ∃ f : B.NC → E, (∑ j, ‖f j‖^2) = ‖x‖^2 ∧
      (∑ j, ‖f j - taggedTransfer B.ncKernel (edge U B) () f j‖^2) = e * ‖x‖^2 := by
  obtain ⟨v,unit,energy⟩ := packet_mode B mem
  refine ⟨lifted U B x v,?_,?_⟩
  · rw [lifted_norm U iso,unit,one_mul]
  · change (∑ j, ‖(lifted U B x v - taggedTransfer B.ncKernel (edge U B) ()
        (lifted U B x v)) j‖^2) = _
    rw [lifted_residual U add,lifted_norm U iso,energy]

def ReadsEnergy (e : ℝ) : Prop :=
  ∀ x : E, ∃ f : B.NC → E, (∑ j, ‖f j‖^2) = ‖x‖^2 ∧
    (∑ j, ‖f j - taggedTransfer B.ncKernel (edge U B) () f j‖^2) = e * ‖x‖^2

/-- The lower energy inequality and its equality witnesses refer to the
same operator. The excitation is measured in the packet's native units. -/
def PacketReadout : Prop :=
  (∀ f : B.NC → E, B.neutralGroundEnergy * (∑ j, ‖f j‖^2) ≤
    ∑ j, ‖f j - taggedTransfer B.ncKernel (edge U B) () f j‖^2) ∧
  ReadsEnergy U B B.neutralGroundEnergy ∧
  (B.HasClosedNCClass → massGap B = 0 ∧ ∀ x : E,
    ∃ f : B.NC → E, (∑ j, ‖f j‖^2) = ‖x‖^2 ∧ taggedTransfer B.ncKernel (edge U B) () f = f) ∧
  (offsetChange B → ∃ m : ℝ, 0 < m ∧ m * speedSquared B ∈ spectrum ℝ B.neutralH ∧
    ReadsEnergy U B (m * speedSquared B) ∧
    (∀ y : ℝ, y * speedSquared B ∈ spectrum ℝ B.neutralH → 0 < y → m ≤ y) ∧
    (m = massGap B ↔ ∀ j : B.NC, B.ReachesCoincidence j))

include iso add in
theorem read_packet : PacketReadout U B := by
  refine ⟨native_floor U iso B,fun x => attain U iso add B x (ground_mem B),?_,?_⟩
  · intro closed
    refine ⟨B.native_mass_zero_iff.mpr (Or.inl closed),fun x => ?_⟩
    obtain ⟨f,size,eq⟩ := attain U iso add B x (ground_mem B)
    rw [B.neutral_zero_iff_closed.mpr closed,zero_mul] at eq
    refine ⟨f,size,?_⟩
    funext j
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp eq j
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z))).symm
  · intro move
    obtain ⟨m,pos,mem,least,same,_⟩ := first_mass B move
    exact ⟨m,pos,mem,fun x => attain U iso add B x mem,least,same.trans (Ravel.History.escape B)⟩
end Packet

open scoped Classical InnerProductSpace

section Readout
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (U : ℝ → E →L[ℂ] E) (iso : ∀ t x, ‖U t x‖ = ‖x‖)
  (add : ∀ t u x, U t (U u x) = U (u+t) x)

/-- Every finite closed part is read on the original tiling law, before
selecting a packet, a level or a test vector. -/
def MeasuredPackets (len : σ.LengthVec β ℓ) (ex : 1 < β) : Prop :=
  ∀ (T : Finset (Overlap n)) (closed : ∀ o ∈ T, ∀ y, σ.IsChild β ℓ o y → y ∈ T),
    (∀ o ∈ T, σ.RealOverlap β ℓ o) →
    let B := SourceMassBudget.Native.packet σ β ℓ ex.le len T closed
    ∀ [Nonempty B.NC], PacketReadout U B

include iso add in
theorem measured_packets (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    MeasuredPackets U len ex := by
  intro T closed _ B inst
  exact read_packet U iso add B
end Readout

theorem packet_on_Lp {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ν : Measure X}
    (U : ℝ → Lp H 2 ν →L[ℂ] Lp H 2 ν)
    (iso : ∀ t x, ‖U t x‖ = ‖x‖)
    (add : ∀ t u x, U t (U u x) = U (u+t) x)
    (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    MeasuredPackets (E := ↥(Lp H 2 ν)) U len ex :=
  measured_packets (E := ↥(Lp H 2 ν)) U iso add len ex

/-- A constant section at a spatial origin reads the actual Wilson
translations under the invariant probability. -/
theorem read_origin [IsProbabilityMeasure μ] (a : Γ) (x : TraceSpace S.spectrum) (t : ℝ) :
    along Q inv t (Lp.const 2 μ (includeAt P a x)) =
      Lp.const 2 μ (includeAt P a (RealTime.act t x)) := by
  apply Lp.ext
  filter_upwards [along_ae Q inv t (Lp.const 2 μ (includeAt P a x)),
    (inv t).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ (includeAt P a x)),
    Lp.coeFn_const 2 μ (includeAt P a (RealTime.act t x))] with T h old new
  refine h.trans ((congrArg (Q.op 0 t) old).trans (Eq.trans ?_ new.symm))
  change Q.op 0 t (includeAt P a x) = includeAt P a (RealTime.act t x)
  rw [Q.placed,add_zero]

theorem read_gram [IsProbabilityMeasure μ] (a : Γ) (s t : ℝ) (sp : 0 < s) (tp : 0 < t) :
    ⟪Lp.const 2 μ (includeAt P a (traceState P.E.cut sp)),
      Lp.const 2 μ (includeAt P a (traceState P.E.cut tp))⟫_ℂ =
        (S.timeRead (s+t) : ℂ) := by
  let x := includeAt P a (traceState P.E.cut sp)
  let y := includeAt P a (traceState P.E.cut tp)
  rw [MeasureTheory.L2.inner_def]
  have eq : ⟪x,y⟫_ℂ = (S.timeRead (s+t) : ℂ) := P.correlation a s t sp tp
  calc
    _ = ∫ _ : Hull σ ℓ, ⟪x,y⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 μ x,Lp.coeFn_const 2 μ y] with T hx hy
      exact congrArg₂ (inner ℂ) hx hy
    _ = _ := by rw [integral_const,probReal_univ,one_smul,eq]

/-- One invariant law for the full language. Its clock and the selected
trace sector act together. The packet conclusions require a common
dilation only where the original ATG theorem requires one. -/
def WilsonLaw (σ : Subst n) (ℓ : Fin n → ℝ) : Prop :=
  ∃ (μ : Measure (Hull σ ℓ)) (_ : IsProbabilityMeasure μ)
    (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ),
    FlowReadings σ ℓ μ inv ∧
    (∀ β : ℝ, ∀ len : σ.LengthVec β ℓ, ∀ ex : 1 < β, MeasuredPackets (E := ↥(Lp (sectorSpace P) 2 μ)) (along Q inv) len ex) ∧
    (∀ a : Γ, ∀ x : TraceSpace S.spectrum, ∀ t,
      along Q inv t (Lp.const 2 μ (includeAt P a x)) =
        Lp.const 2 μ (includeAt P a (RealTime.act t x))) ∧
    ∀ a : Γ, ∀ s t : ℝ, ∀ sp : 0 < s, ∀ tp : 0 < t,
      ⟪Lp.const 2 μ (includeAt P a (traceState P.E.cut sp)),
        Lp.const 2 μ (includeAt P a (traceState P.E.cut tp))⟫_ℂ =
          (S.timeRead (s+t) : ℂ)

theorem law_from_measure (mu : InvariantFlow σ ℓ) : WilsonLaw Q σ ℓ := by
  obtain ⟨μ,prob,inv⟩ := mu
  exact ⟨μ,prob,inv,actual_flow σ ℓ μ inv,fun _ len ex => packet_on_Lp (H := ↥(sectorSpace P)) (ν := μ)
    (along Q inv) (along_norm Q inv) (along_add Q inv) len ex,
    read_origin Q inv,read_gram (P := P) (μ := μ)⟩

theorem measure_for_all_substitutions (pos : ∀ a, 0 < ℓ a) :
    WilsonLaw Q σ ℓ ↔ hasTiling σ = true := by
  rw [← flow_iff σ ℓ pos]
  constructor
  · intro law
    obtain ⟨μ,h,inv,_⟩ := law
    exact ⟨μ,h,inv⟩
  · exact law_from_measure Q

/-- Apply the exact Wilson theorem to this record's transport. Retain
the original exchange and packet alternatives on the same substitution. -/
theorem measured_wilson (len : σ.LengthVec β ℓ) :
    ((n = 0 ∨ β ≤ 1) ∧ IsEmpty (Hull σ ℓ)) ∨
    (∃ ex : 1 < β, WilsonLaw Q σ ℓ ∧
      (RegularPackets len ex ∨ SingularPacket len ex) ∧
      ¬ (RegularPackets len ex ∧ SingularPacket len ex) ∧
      ∀ u v : List (Fin n), ab u = ab v → ∀ d : Fin n → ℤ,
        SingularTiling.ExactExchange σ β ℓ u v d) := by
  rcases ExactWilson.wilson_exact_main σ len with empty | ⟨ex,mu,packets⟩
  · exact Or.inl empty
  · exact Or.inr ⟨ex,law_from_measure Q mu,packets⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.edge_index
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.intertwine
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.attain
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.read_packet
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.read_origin
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.read_gram
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.measure_for_all_substitutions
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.measured_wilson

import research.CausalCylinderWordJoint
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

section Time
open RealTime
open Foundations.Substitutions.YangMills.Spectral (diagonal square_integrable)
attribute [local instance] Foundations.Substitutions.YangMills.Spectral.finite
variable {ρ : Measure ℝ}

theorem read (x : TraceSpace ρ) (v : ℝ) :
    charFun (Foundations.Substitutions.YangMills.Spectral.diagonal ρ x) v =
      ⟪x,act v x⟫_ℂ := by
  have meas := (square_integrable ρ x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [RealTime.diagonal,charFun_apply_real,Foundations.Substitutions.YangMills.Spectral.diagonal,
    integral_withDensity_eq_integral_toReal_smul₀ meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with E
  rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,mul_comm,phase,mul_right_comm]

theorem same_size (x y : TraceSpace ρ)
    (eq : ∀ t, ⟪x,act t x⟫_ℂ = ⟪y,act t y⟫_ℂ) :
    ∀ᵐ e ∂ρ, ‖x e‖ = ‖y e‖ := by
  have same : Foundations.Substitutions.YangMills.Spectral.diagonal ρ x =
      Foundations.Substitutions.YangMills.Spectral.diagonal ρ y :=
    Measure.ext_of_charFun (funext fun t => (read _ _).trans ((eq t).trans (read _ _).symm))
  have a := (square_integrable ρ x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have b := (square_integrable ρ y).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have fin : ∫⁻ e, ENNReal.ofReal (‖x e‖^2) ∂ρ ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable (square_integrable ρ x).1
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr (square_integrable ρ x)
  filter_upwards [(withDensity_eq_iff a b fin).mp same] with e h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h)

theorem orth_size (x y : TraceSpace ρ) (orth : ∀ t, ⟪x,act t y⟫_ℂ = 0) :
    ∀ᵐ e ∂ρ, ‖x e + y e‖ = ‖x e - y e‖ := by
  have back (t : ℝ) : ⟪y,act t x⟫_ℂ = 0 := by
    have eq := (linear ρ t).inner_map_map x (act (-t) y)
    change ⟪act t x,act t (act (-t) y)⟫_ℂ = _ at eq
    rw [← composition,add_neg_cancel,identity,orth] at eq
    rw [← inner_conj_symm y (act t x),eq,map_zero]
  have both (t : ℝ) : ⟪x+y,act t (x+y)⟫_ℂ = ⟪x-y,act t (x-y)⟫_ℂ := by
    change ⟪x+y,linear ρ t (x+y)⟫_ℂ = ⟪x-y,linear ρ t (x-y)⟫_ℂ
    have l : ⟪x,linear ρ t y⟫_ℂ = 0 := orth t
    have r : ⟪y,linear ρ t x⟫_ℂ = 0 := back t
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,l,r]
    ring
  filter_upwards [same_size _ _ both,Lp.coeFn_add x y,Lp.coeFn_sub x y] with e h a b
  rwa [a,b,Pi.add_apply,Pi.sub_apply] at h

theorem time_total (x y : TraceSpace ρ) (nz : ∀ᵐ e ∂ρ, y e ≠ 0)
    (orth : ∀ t, ⟪x,act t y⟫_ℂ = 0) : x = 0 := by
  have rotated (t : ℝ) : ⟪x,act t (Complex.I • y)⟫_ℂ = 0 := by
    change ⟪x,linear ρ t (Complex.I • y)⟫_ℂ = 0
    rw [map_smul,inner_smul_right,show ⟪x,linear ρ t y⟫_ℂ = 0 from orth t,mul_zero]
  apply Lp.ext
  filter_upwards [orth_size x y orth,orth_size x _ rotated,Lp.coeFn_smul Complex.I y,
    nz,Lp.coeFn_zero ℂ 2 ρ] with e h k a ne z
  rw [a,Pi.smul_apply] at k
  have off : ⟪x e,y e⟫_ℂ = 0 := by
    rw [inner_eq_sum_norm_sq_div_four,h,show RCLike.I = Complex.I from rfl,k]
    simp
  rw [RCLike.inner_apply] at off
  rw [z]
  exact star_eq_zero.mp ((mul_eq_zero.mp off).resolve_left ne)

theorem detects (h : Integrable UV.inverseMass ρ) (x : TraceSpace ρ)
    (orth : ∀ t, ⟪x,act t (UV.source h)⟫_ℂ = 0) : x = 0 := by
  refine time_total x _ ?_ orth
  filter_upwards [UV.source_ae h] with e he
  rw [he,UV.kernelFour]
  exact Complex.ofReal_ne_zero.mpr (by positivity)
end Time
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "E" => CrossTime.sectorSpace B
local notation "R" => SpaceTime.translations (native B Q)

variable (hg : g.IsSimple) (hs : 0 < slope)

def seed := UV.source (UV.critical_energy hg hs S.pair.axial S.pair.spectral)

def origin : E := includeAt B 0 (seed (S := S) hg hs)

theorem grid_total (x : E)
    (h : ∀ a t, ⟪x,Q.op a t (origin B hg hs)⟫_ℂ = 0) : x = 0 := by
  have each (a : Moves) (y : TraceSpace S.spectrum) : ⟪x,includeAt B a y⟫_ℂ = 0 := by
    let J := (includeAt B a).toContinuousLinearMap
    have zero : J.adjoint x = 0 := by
      apply detects (UV.critical_energy hg hs S.pair.axial S.pair.spectral)
      intro t
      rw [ContinuousLinearMap.adjoint_inner_left]
      have e := h a t
      rw [origin,Q.placed,zero_add] at e
      exact e
    exact (ContinuousLinearMap.adjoint_inner_left J y x).symm.trans
      (by rw [zero,inner_zero_left])
  have all (y : E) : ⟪x,y⟫_ℂ = 0 := by
    refine (points_dense B).induction_on (p := fun z => ⟪x,z⟫_ℂ = 0) y
      (isClosed_eq (innerSL ℂ x).continuous continuous_const) ?_
    intro f
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,
      points,each,mul_zero,Finset.sum_const_zero]
  exact inner_self_eq_zero.mp (all x)

section Restriction
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (G : GridAction V)

def continuousPart : V →L[ℂ] sector G := (sector G).subtypeₗᵢ.toContinuousLinearMap.adjoint

theorem restricted_pair (x : sector G) (y : V) (a : Moves) (t : ℝ) :
    ⟪x,(SpaceTime.translations G).operator (event a t) (continuousPart G y)⟫_ℂ =
      ⟪x.val,G.op a t y⟫_ℂ := by
  let b := event (-a) (-t)
  have back : event a t + b = 0 := by
    rw [← event_add,add_neg_cancel,add_neg_cancel,event_time]
    simp [Energy.axisTime]
  have adj := ContinuousLinearMap.adjoint_inner_right (sector G).subtypeₗᵢ.toContinuousLinearMap
    ((SpaceTime.translations G).operator b x) y
  have h := (Connected.shiftIso (SpaceTime.translations G) (event a t)).inner_map_map
    ((SpaceTime.translations G).operator b x) (continuousPart G y)
  change ⟪(SpaceTime.translations G).operator (event a t)
    ((SpaceTime.translations G).operator b x),_⟫_ℂ = _ at h
  rw [← ContinuousLinearMap.comp_apply,(SpaceTime.translations G).add,back,
    (SpaceTime.translations G).identity,ContinuousLinearMap.id_apply] at h
  have inv : (((SpaceTime.translations G).operator b x) : V) = G.op (-a) (-t) x.val :=
    (shift_val G b x).trans (path_event G x _ _)
  refine h.trans (adj.trans ?_)
  change ⟪((SpaceTime.translations G).operator b x).val,y⟫_ℂ = _
  rw [inv,← (G.op a t).inner_map_map,G.add,neg_add_cancel,neg_add_cancel,G.zero]

open Connected
theorem excitation_pair {Z : HilbertSpace} (U : TranslationAction Z)
    (x : (space U).carrier) (y : Z.carrier) (a : Spacetime) :
    ⟪x,(dynamics U).operator a (SpaceTime.insert U y 0)⟫_ℂ =
      ⟪x.snd.val,U.operator a y⟫_ℂ := by
  change ⟪x.fst,(0:ℂ)⟫_ℂ + ⟪x.snd.val,U.operator a (y-(constants U).starProjection y)⟫_ℂ = _
  have h : (constants U).starProjection y ∈ constants U := Submodule.starProjection_apply_mem _ _
  have eq := (Submodule.mem_orthogonal' _ _).mp x.snd.property _ h
  rw [inner_zero_right,zero_add,map_sub,h a,inner_sub_right,eq,sub_zero]

theorem vacuum_coordinate {Z : HilbertSpace} (U : TranslationAction Z)
    (x : (space U).carrier) (empty : ⟪x,unitWord U⟫_ℂ = 0) (zero : x.snd.val = 0) : x = 0 := by
  change ⟪x.fst,(1:ℂ)⟫_ℂ + ⟪x.snd,(0:↥(constants U)ᗮ)⟫_ℂ = 0 at empty
  have fst : x.fst = 0 := by simpa [RCLike.inner_apply] using empty
  exact congrArg (WithLp.toLp 2) (show x.ofLp = (0,0) from Prod.ext fst (Subtype.ext zero))
end Restriction

open Connected
def vector : (space R).carrier :=
  SpaceTime.insert R (continuousPart (native B Q) (origin B hg hs)) 0

theorem cyclic (x : (space R).carrier)
    (empty : ⟪x,unitWord R⟫_ℂ = 0)
    (off : ∀ a, ⟪x,(dynamics R).operator a (vector B Q hg hs)⟫_ℂ = 0) : x = 0 := by
  apply vacuum_coordinate R x empty
  apply Subtype.ext
  apply grid_total B Q hg hs
  intro a t
  exact (restricted_pair (native B Q) x.snd.val (origin B hg hs) a t).symm.trans
    ((excitation_pair R x _ (event a t)).symm.trans (off _))

#print axioms grid_total
#print axioms cyclic

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source


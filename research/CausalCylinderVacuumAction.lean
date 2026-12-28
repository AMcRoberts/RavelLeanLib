import research.CausalCylinderEmptyWord
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
noncomputable section

namespace Connected
variable {H : HilbertSpace} (T : TranslationAction H)

def constants : Submodule ℂ H.carrier where
  carrier := {x | ∀ p, T.operator p x = x}
  zero_mem' p := map_zero _
  add_mem' := by
    intro x y hx hy p
    rw [map_add,hx p,hy p]
  smul_mem' := by
    intro c x hx p
    rw [map_smul,hx p]

instance complete : CompleteSpace (constants T) := by
  have cl : IsClosed (constants T : Set H.carrier) := by
    change IsClosed {x : H.carrier | ∀ p, T.operator p x = x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_eq (T.operator p).continuous continuous_id
  exact cl.completeSpace_coe

instance project : (constants T).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

def fluctuation (x : H.carrier) : (constants T)ᗮ :=
  ⟨x - (constants T).starProjection x, (constants T).sub_starProjection_mem_orthogonal x⟩

def shiftIso (p : Spacetime) : H.carrier →ₗᵢ[ℂ] H.carrier where
  toLinearMap := (T.operator p).toLinearMap
  norm_map' := T.unitary p

theorem orthogonal (p : Spacetime) (x : H.carrier) (hx : x ∈ (constants T)ᗮ) :
    T.operator p x ∈ (constants T)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have eq := (shiftIso T p).inner_map_map y x
  change ⟪T.operator p y,T.operator p x⟫_ℂ = ⟪y,x⟫_ℂ at eq
  rw [hy p] at eq
  exact eq.trans ((Submodule.mem_orthogonal _ _).mp hx y hy)

def restricted (p : Spacetime) : (constants T)ᗮ →L[ℂ] (constants T)ᗮ :=
  (T.operator p).restrict (orthogonal T p)

abbrev space : HilbertSpace where
  carrier := WithLp 2 (ℂ × ↥(constants T)ᗮ)

private theorem pair_ext {X Y : Type} {x y : WithLp 2 (X × Y)} (h : x.ofLp = y.ofLp) : x = y :=
  congrArg (WithLp.toLp 2) h

def action (p : Spacetime) : (space T).carrier →ₗᵢ[ℂ] (space T).carrier where
  toFun x := WithLp.toLp 2 (x.fst,restricted T p x.snd)
  map_add' x y := by
    apply pair_ext
    exact Prod.ext rfl (map_add (restricted T p) _ _)
  map_smul' c x := by
    apply pair_ext
    exact Prod.ext rfl (map_smul (restricted T p) c _)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact congrArg (fun r : ℝ => ‖x.fst‖^2 + r^2) (T.unitary p x.snd.val)

def dynamics : TranslationAction (space T) where
  operator p := (action T p).toContinuousLinearMap
  identity := by
    apply ContinuousLinearMap.ext
    intro x
    apply pair_ext
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change T.operator 0 x.snd.val = x.snd.val
    rw [T.identity]
    rfl
  add p q := by
    apply ContinuousLinearMap.ext
    intro x
    apply pair_ext
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact DFunLike.congr_fun (T.add p q) x.snd.val
  unitary p := (action T p).norm_map
  stronglyContinuous x := by
    apply (WithLp.prod_continuous_toLp 2 ℂ ↥(constants T)ᗮ).comp
    apply Continuous.prodMk continuous_const
    exact continuous_induced_rng.mpr (T.stronglyContinuous x.snd.val)

def unitWord : (space T).carrier := WithLp.toLp 2 (1,0)

theorem unit_norm : ‖unitWord T‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(1:ℂ)‖^2 + ‖(0 : ↥(constants T)ᗮ)‖^2 = _
  simp

theorem invariant (p : Spacetime) : (dynamics T).operator p (unitWord T) = unitWord T := by
  apply pair_ext
  exact Prod.ext rfl (map_zero (restricted T p))

theorem unique (x : (space T).carrier) (h : ∀ p, (dynamics T).operator p x = x) :
    ∃ c : ℂ, c • unitWord T = x := by
  have mem : x.snd.val ∈ constants T := fun p =>
    congrArg (fun y : (space T).carrier => y.snd.val) (h p)
  have zero : x.snd = 0 := Subtype.ext (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp x.snd.property _ mem))
  refine ⟨x.fst,?_⟩
  apply pair_ext
  apply Prod.ext
  · exact mul_one _
  · exact (smul_zero x.fst).trans zero.symm


theorem subtract_constant (x y : H.carrier) :
    ⟪fluctuation T x,fluctuation T y⟫_ℂ +
      ⟪(constants T).starProjection x,(constants T).starProjection y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let L := constants T
  have hx := L.starProjection_inner_eq_zero x _ (L.starProjection_apply_mem y)
  have hy := (L.mem_orthogonal _).mp (L.sub_starProjection_mem_orthogonal y)
    _ (L.starProjection_apply_mem x)
  change ⟪x-L.starProjection x,y-L.starProjection y⟫_ℂ +
    ⟪L.starProjection x,L.starProjection y⟫_ℂ = _
  rw [inner_sub_left,hy,sub_zero,inner_sub_right]
  rw [inner_sub_left] at hx
  rw [← sub_eq_zero.mp hx,sub_add_cancel]

end Connected

open Connected

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "T" => translations (native B Q)
private def joinIso {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (J : X →ₗᵢ[ℂ] Y)
    (u : Y) (unit : ‖u‖ = 1) (orth : ∀ x, ⟪u,J x⟫_ℂ = 0) :
    WithLp 2 (ℂ × X) →ₗᵢ[ℂ] Y where
  toFun x := x.fst • u + J x.snd
  map_add' x y := by
    change (x.fst+y.fst) • u + J (x.snd+y.snd) = _
    rw [add_smul,map_add,add_add_add_comm]
  map_smul' c x := by
    change (c • x.fst) • u + J (c • x.snd) = c • (x.fst • u + J x.snd)
    rw [smul_add,smul_assoc,map_smul]
  norm_map' x := by
    change ‖x.fst • u + J x.snd‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h : ⟪x.fst • u,J x.snd⟫_ℂ = 0 := by rw [inner_smul_left,orth,mul_zero]
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
      ← sq,← sq,norm_smul,unit,mul_one,J.norm_map,WithLp.prod_norm_sq_eq_of_L2]

private def assemble {Z : HilbertSpace} (R : TranslationAction Z)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (J : Z.carrier →ₗᵢ[ℂ] Y)
    (u : Y) (unit : ‖u‖ = 1) (orth : ∀ x, ⟪u,J x⟫_ℂ = 0) :
    (space R).carrier →ₗᵢ[ℂ] Y :=
  joinIso (J.comp (constants R)ᗮ.subtypeₗᵢ) u unit (fun x => orth x.val)

def realize (hg : g.IsSimple) (hs : 0 < slope) :
    (space T).carrier →ₗᵢ[ℂ] Space K.law :=
  assemble T ((CrossTime.sectorSpace B).subtypeₗᵢ.comp (sector (native B Q)).subtypeₗᵢ)
    (emptyWord K.law) (normalized (K := K)) (fun x => empty_orthogonal B hg hs x.val)

theorem realizes_vacuum (hg : g.IsSimple) (hs : 0 < slope) :
    realize B Q hg hs (unitWord T) = emptyWord K.law := by
  change (1:ℂ) • emptyWord K.law + 0 = _
  rw [one_smul,add_zero]

#print axioms Connected.unique
#print axioms Connected.subtract_constant
#print axioms realizes_vacuum

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime


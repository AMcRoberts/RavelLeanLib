import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLocal
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke PointCounts.CuspidalSurvival Matrix
open PointCounts.GlobalGLn PointCounts.GLOrbitTransport Scalar.Places
open NumberField RamanujanBound.Statement Filter Topology
open scoped Classical NumberField.AdeleRing RestrictedProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (w : LocalHecke.Prime) {n : ℕ} [NeZero n]

local notation "O" => (LocalInt w)
local notation "K" => LocalField w
local notation "π" => localPiInt w
local notation "ι" => algebraMap O K
local notation "Mat" => Matrix (Fin n) (Fin n) O
local notation "Ext" => Matrix (Fin n) (Fin n) K

def liftMat : Mat →+* Ext := RingHom.mapMatrix ι

omit [NeZero n] in
theorem lift_inj : Function.Injective (liftMat (n := n) w) := by
  intro x y eq
  exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun eq i) j)

omit [NeZero n] in
theorem lift_smul (r : O) (X : Mat) : liftMat w (r • X) = ι r • liftMat w X := by
  apply Matrix.ext; intro i j
  exact map_mul ι r (X i j)

def integral (g : glK w n) : Matˣ :=
  let A : Mat := of fun i j => ⟨g.val.val i j,g.property.1 i j⟩
  let B : Mat := of fun i j => ⟨g.val.inv i j,g.property.2 i j⟩
  ⟨A,B,by apply lift_inj w; rw [map_mul,map_one]; exact g.val.val_inv,
    by apply lift_inj w; rw [map_mul,map_one]; exact g.val.inv_val⟩

def near (g : LocalGL w n) := ∃ X : Mat, g.val = liftMat w (1 + π^2 • X)

def coeff (g : LocalGL w n) : ℂ :=
  if h : near w g then sign w h.choose else 0

theorem coeff_at {g : LocalGL w n} {X : Mat} (e : g.val = liftMat w (1 + π^2 • X)) :
    coeff w g = sign w X := by
  have h : near w g := ⟨X,e⟩
  have eq := add_left_cancel (lift_inj w (h.choose_spec.symm.trans e))
  have nz := pow_ne_zero 2 (uniform_prime w).ne_zero
  have same : h.choose = X := Matrix.ext fun i j =>
    mul_left_cancel₀ nz (congrFun (congrFun eq i) j)
  rw [coeff,dif_pos h,same]

theorem coeff_one : coeff w (1 : LocalGL w n) = 1 := by
  rw [coeff_at w (X := (0:Mat)) (by rw [smul_zero,add_zero,map_one]; rfl)]
  unfold sign pairing
  rw [Matrix.mul_zero,trace_zero,map_zero,zero_div,localPhase,map_zero]
  exact ATG.Phase.integral_phase _ (zero_mem _)

theorem coeff_norm (g : LocalGL w n) : ‖coeff w g‖ ≤ 1 := by
  rw [coeff]
  split
  · exact (ATG.Phase.wave_norm _).le
  rw [norm_zero]
  exact zero_le_one

theorem coeff_mul (g : glK w n) {h : LocalGL w n} {Y : Mat}
    (e : h.val = liftMat w (1 + π^2 • Y)) :
    coeff w (g.val * h) = coeff w g.val * sign w Y := by
  by_cases live : near w g.val
  · obtain ⟨X,hx⟩ := live
    rw [coeff_at w hx,← sign_mul]
    apply coeff_at
    rw [Units.val_mul,hx,e,← map_mul]
    apply congrArg
    rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      smul_add,smul_add]
    abel
  have no : ¬ near w (g.val*h) := by
    rintro ⟨Z,hz⟩
    apply live
    refine ⟨Z - (integral w g).val * Y,?_⟩
    have eq : (integral w g).val * (1 + π^2 • Y) = 1 + π^2 • Z := by
      apply lift_inj w
      rw [map_mul,← e]
      exact hz
    rw [mul_add,mul_one,Matrix.mul_smul] at eq
    rw [smul_sub,← add_sub_assoc,← eq,add_sub_cancel_right]
    rfl
  rw [coeff,coeff,dif_neg no,dif_neg live,zero_mul]

open private localPhase_int from Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival
theorem deep (Y : Mat) : sign w (π^2 • Y) = 1 := by
  rw [sign,pairing,Matrix.mul_smul,trace_smul,smul_eq_mul,map_mul,map_pow,
    show ι π = (localPi w).val from rfl,mul_div_cancel_left₀ _ (pow_ne_zero 2 (localPi w).ne_zero)]
  exact localPhase_int w (pairing w Y).property

theorem small (h : LocalGL w n)
    (close : ∀ i j, (h.val i j - (1 : Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w) :
    ∃ Y : Mat, h.val = liftMat w (1 + π^2 • Y) ∧ sign w Y = 1 := by
  let Z : Mat := of fun i j => ⟨_,close i j⟩
  refine ⟨π^2 • Z,?_,deep w Z⟩
  rw [smul_smul,← pow_add,map_add,map_one,lift_smul,map_pow]
  apply Matrix.ext
  intro i j
  change h.val i j = (1 : Ext) i j + (localPi w).val ^ 4 *
    ((h.val i j - (1 : Ext) i j) / (localPi w).val ^ 4)
  rw [mul_div_cancel₀ _ (pow_ne_zero 4 (localPi w).ne_zero),add_sub_cancel]


def channel (a : integralLevelGL n) := coeff w (projGLAt n w a.val)

theorem channel_one : channel w (1 : integralLevelGL n) = 1 := by
  rw [channel,Subgroup.coe_one,map_one,coeff_one]

theorem channel_cont : Continuous (channel (n := n) w) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  let h := fun b : integralLevelGL n => (a⁻¹ * b).val
  have co : Continuous h :=
    continuous_subtype_val.comp (continuous_const.mul continuous_id)
  have eq : h a = 1 := by unfold h; rw [inv_mul_cancel]; rfl
  have nearOne : ∀ᶠ b in 𝓝 a, ∀ i j : Fin n,
      ((projGLAt n w (h b)).val i j - (1 : Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ev : Continuous (fun x : 𝔸ᶠ[ℚ] => x w) := RestrictedProduct.continuous_eval w
    have c : Continuous (fun b => ((projGLAt n w (h b)).val i j -
        (1 : Ext) i j) / (localPi w).val ^ 4) :=
      ((ev.comp ((Units.continuous_val.comp co).matrix_elem i j)).sub continuous_const).div_const _
    apply c.continuousAt.eventually
    apply (Valued.isOpen_valuationSubring K).eventually_mem
    change ((projGLAt n w (h a)).val i j - (1 : Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w
    rw [eq,map_one,Units.val_one,sub_self,zero_div]
    exact zero_mem _
  filter_upwards [nearOne] with b hb
  obtain ⟨Y,e,unit⟩ := small w _ hb
  let x : glK w n := ⟨projGLAt n w a.val, a.property w⟩
  have law := coeff_mul w x e
  rw [unit,mul_one] at law
  have prod : x.val * projGLAt n w (h b) = projGLAt n w b.val := by
    change projGLAt n w a.val * projGLAt n w (a.val⁻¹ * b.val) = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [prod] at law
  exact law

theorem channel_away (u : LocalHecke.Prime) (ne : u ≠ w) (v : glK u n) (a : integralLevelGL n) :
    channel w (a * embedIntegralGL n u v) = channel w a := by
  change coeff w (projGLAt n w (a.val * embedGLAt n u v.val)) = _
  rw [map_mul,projGLAt_embedGLAt_ne n ne.symm,mul_one]
  rfl

#print axioms channel_cont
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

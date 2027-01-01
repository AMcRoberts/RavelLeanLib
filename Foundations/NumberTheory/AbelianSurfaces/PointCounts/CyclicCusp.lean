import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicOrbit
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicMove

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement Filter Topology MeasureTheory
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable (w : LocalHecke.Prime) {n : ℕ} [NeZero n]
local notation "O" => (LocalInt w)
local notation "K" => LocalField w
local notation "π" => localPiInt w
local notation "Mat" => Matrix (Fin n) (Fin n) O
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "J" => integralLevelGL n

theorem chart_right (a : GL (Fin n) ℝ) (k : J) (y : glK w n) (Y : Mat)
    (e : y.val.val = liftMat w (1 + π^2 • Y)) :
    chart w a (k * embedIntegralGL n w y) = chart w a k * sign w Y := by
  unfold chart
  split
  · rename_i h
    unfold localValue
    rw [Subgroup.coe_mul,← mul_assoc (ratFinite n h.choose),map_mul (projGLAt n w)]
    change _ * coeff w (_ * projGLAt n w (embedGLAt n w y.val)) = _
    rw [projGLAt_embedGLAt_same, mul_assoc]
    exact congrArg (_ * ·) (coeff_mul w
      ⟨_,((integralLevelGL n).mul_mem h.choose_spec.1 k.property) w⟩ e)
  exact (zero_mul _).symm

omit [NeZero n] in
theorem lift_unip (k : ℕ) (x : Fin n → Fin n → K) :
    unipotent k (fun i j => adeleAt w (x i j)) = matrixAt w (unipotent k x) := by
  apply Units.ext
  change _ = 1 + ((unipotent k x).val - 1).map (adeleAt w)
  unfold unipotent
  dsimp only
  rw [add_sub_cancel_left]
  apply congrArg (fun a : Matrix (Fin n) (Fin n) 𝔸[ℚ] => 1 + a)
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.of_apply,apply_ite (adeleAt w),map_zero]

omit [NeZero n] in
theorem arch_one (x : LocalGL w n) : arch n (matrixAt w x) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ATG.Phase.inf ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j +
    adeleAt w ((x.val-1) i j)) = _
  have zero (z : K) : ATG.Phase.inf (adeleAt w z) = 0 := Scalar.Cusp.ratInfRingEquiv.map_zero
  rw [map_add,zero,add_zero,Units.val_one,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

omit [NeZero n] in
theorem finite_slide (g : FiniteGL n) (a b : LocalGL w n)
    (h : a * projGLAt n w g = projGLAt n w g * b) :
    embedGLAt n w a * g = g * embedGLAt n w b := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext u
  have eq : projGLAt n u (embedGLAt n w a * g) =
      projGLAt n u (g * embedGLAt n w b) := by
    rw [map_mul,map_mul]
    by_cases same : u = w
    · subst u
      rw [projGLAt_embedGLAt_same,projGLAt_embedGLAt_same,h]
    rw [projGLAt_embedGLAt_ne n same,projGLAt_embedGLAt_ne n same,one_mul,mul_one]
  exact congrFun (congrFun (congrArg (fun a => a.val) eq) i) j

theorem form_right (g : G) (y : glK w n) (Y : Mat)
    (e : y.val.val = liftMat w (1 + π^2 • Y)) :
    form w (g * matrixAt w y.val) = form w g * sign w Y := by
  let γ := intFactor (finite n g)
  let b : J := ⟨ratFinite n γ * finite n g,intFactor_spec _⟩
  let z := g * matrixAt w y.val
  have eq : ratFinite n γ * finite n z = (b * embedIntegralGL n w y).val := by
    unfold z
    rw [map_mul (finite n),matrix_at,← mul_assoc]
    rfl
  have good : ratFinite n γ * finite n z ∈ J := eq.symm ▸ (b * embedIntegralGL n w y).property
  have ea : arch n z = arch n g := by unfold z; rw [map_mul,arch_one,mul_one]
  change glAdelicExtend (chart w) z = _
  rw [glAdelicExtend_eq_of_clear (chart_left w) good,ea,
    show (⟨_,good⟩ : J) = b * embedIntegralGL n w y from Subtype.ext eq,
    chart_right w _ _ _ Y e]
  rfl

theorem exact_shift (g : G) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (x : Fin n → Fin n → 𝔸[ℚ]) (s : ℂ), s ≠ 1 ∧
      ∀ z : Fin n → Fin n → 𝔸[ℚ],
      form w (unipotent k z * unipotent k x * g) = form w (unipotent k z * g) * s := by
  obtain ⟨x,y,Y,e,nz,slide⟩ := local_move w (projGLAt n w (finite n g)) k lo hi
  refine ⟨fun i j => adeleAt w (x i j),sign w Y,nz,fun z => ?_⟩
  have eq : matrixAt w (unipotent k x) * g = g * matrixAt w y.val := by
    have ea : arch n (matrixAt w (unipotent k x) * g) = arch n (g * matrixAt w y.val) := by
      rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
    have ef : finite n (matrixAt w (unipotent k x) * g) = finite n (g * matrixAt w y.val) := by
      rw [map_mul,map_mul,matrix_at,matrix_at]
      exact finite_slide w _ _ _ slide
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact Prod.ext (Scalar.Cusp.ratInfRingEquiv.injective
      (congrFun (congrFun (congrArg (fun a => a.val) ea) i) j))
      (congrFun (congrFun (congrArg (fun a => a.val) ef) i) j)
  rw [lift_unip,mul_assoc,eq,← mul_assoc,form_right w _ _ Y e]

open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem cuspidal : IsCuspidal (form w (n:=n)) := by
  intro meas borel μ haar k lo hi g
  obtain ⟨x,s,ne,act⟩ := exact_shift w g k lo hi
  let Y := Fin n → Fin n → AdeleClass ℚ
  let m : Y := fun i j => QuotientAddGroup.mk (x i j)
  let f (z : Y) := form w (unipotent k (fun i j => (z i j).out)*g)
  have shift (z:Y) : f (m+z) = f z * s := by
    rw [add_comm m z]
    let a := fun i j => ((z+m) i j).out
    let b := fun i j => (z i j).out + x i j
    have hq (i j:Fin n) : ∃ q:ℚ, a i j = algebraMap ℚ 𝔸[ℚ] q + b i j := by
      have rep (y:AdeleClass ℚ) : (QuotientAddGroup.mk y.out : AdeleClass ℚ) = y :=
        Quotient.out_eq' _
      have same : (QuotientAddGroup.mk (b i j):AdeleClass ℚ) = QuotientAddGroup.mk (a i j) := by
        unfold b a
        rw [QuotientAddGroup.mk_add,rep,rep]
        rfl
      obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp same
      have sub : a i j - b i j = algebraMap ℚ 𝔸[ℚ] q := by
        rw [sub_eq_add_neg,add_comm]
        exact hq.symm
      exact ⟨q,by rw [← sub,sub_add_cancel]⟩
    choose q hq using hq
    have hy : a = fun i j => algebraMap ℚ 𝔸[ℚ] (q i j) + b i j := funext fun i => funext (hq i)
    have hrat : unipotent k (fun i j => algebraMap ℚ 𝔸[ℚ] (q i j)) =
        ratAdele n (unipotent k q) := (ATG.Phase.unip_map (algebraMap ℚ 𝔸[ℚ]) k q).symm
    change form w (unipotent k a*g) = _
    rw [hy,unipotent_add_mat,hrat,mul_assoc,(form_laws w (n:=n)).2.2.2.1]
    unfold b
    rw [unipotent_add_mat]
    exact act _
  have eq := integral_add_left_eq_self f m (μ:=μ)
  simp_rw [shift] at eq
  rw [integral_mul_const] at eq
  exact (mul_eq_zero.mp (show (∫ z, f z ∂μ)*(s-1) = 0 by
    rw [mul_sub,eq,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ne)

theorem cusp_form : IsCuspForm (form w (n:=n)) := by
  obtain ⟨one,cont,bd,left,_⟩ := form_laws w (n:=n)
  refine ⟨?_,cont,⟨1,bd⟩,left,cuspidal w⟩
  intro h
  exact one_ne_zero (one.symm.trans (congrFun h 1))

#print axioms exact_shift
#print axioms cusp_form
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLevel

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport Scalar.Places
open RamanujanBound.Statement NumberField Filter Topology
open scoped Classical NumberField.AdeleRing Pointwise Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n]
local notation "G" => GL (Fin n) ℝ
local notation "Γ" => GL (Fin n) ℚ
local notation "K" => integralLevelGL n

def window (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {a | ∀ i j, |a.val i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| < 1}

omit [NeZero n] in
theorem near_identity (n : ℕ) : window n ∈ 𝓝 1 := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have c : Continuous (fun a : GL (Fin n) ℝ =>
      |a.val i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j|) :=
    ((Units.continuous_val.matrix_elem i j).sub continuous_const).abs
  exact c.continuousAt.eventually (gt_mem_nhds (by simp))

omit [NeZero n] in
theorem no_repeat (γ : Γ) (good : ratFinite n γ ∈ K)
    (hit : ratArch n γ ∈ window n) : γ = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let z := γ.val i j - (1 : Matrix (Fin n) (Fin n) ℚ) i j
  have int : algebraMap ℚ 𝔸ᶠ[ℚ] z ∈ intSubring ℚ := by
    rw [show z = _ - _ from rfl,map_sub]
    apply sub_mem
    · exact fun w => (good w).1 i j
    rw [Matrix.one_apply]
    split <;> simp [one_mem,zero_mem]
  have close : |(z : ℝ)| < 1 := by
    have h := hit i j
    change |(γ.val i j : ℝ) - (1 : Matrix (Fin n) (Fin n) ℝ) i j| < 1 at h
    simpa only [z,Rat.cast_sub,Matrix.one_apply,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero] using h
  have zero := Scalar.Cusp.rat_discrete_in_box (q := z)
    (by rw [Scalar.Cusp.ratInfRingEquiv_algebraMap]; exact close) int
  exact sub_eq_zero.mp zero

structure Patch (n : ℕ) where
  large : Set (GL (Fin n) ℝ)
  small : Set (GL (Fin n) ℝ)
  support : C(GL (Fin n) ℝ, ℝ)
  one : support 1 = 1
  range : ∀ a, support a ∈ Set.Icc (0:ℝ) 1
  open_large : IsOpen large
  one_large : 1 ∈ large
  one_small : small ∈ 𝓝 1
  off : ∀ a, a ∉ small → support a = 0
  split : ∀ a ∈ large, ∀ b ∈ large, a*b⁻¹ ∈ window n
  inside : ∀ a ∈ small, ∀ b ∈ small, a*b ∈ large

def patch (n : ℕ) : Patch n := by
  have h : ∃ X : Patch n, True := by
    obtain ⟨L,hL,_,sym,prod⟩ := exists_closed_nhds_one_inv_eq_mul_subset (near_identity n)
    obtain ⟨S,hS,_,_,sub⟩ :=
      exists_closed_nhds_one_inv_eq_mul_subset (interior_mem_nhds.mpr hL)
    let : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℝ))
    let : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isEmbedding.metrizableSpace
    let : NormalSpace (GL (Fin n) ℝ) := Units.isClosedEmbedding_embedProduct.normalSpace
    obtain ⟨f,zero,one,range⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_interior (s := S)).isClosed_compl (isClosed_singleton (x := (1 : GL (Fin n) ℝ)))
      (Set.disjoint_singleton_right.mpr (by
        exact fun ne => ne (mem_interior_iff_mem_nhds.mpr hS)))
    refine ⟨⟨interior L,S,f,one (Set.mem_singleton _),range,isOpen_interior,
      mem_interior_iff_mem_nhds.mpr hL,hS,?_,?_,?_⟩,trivial⟩
    · exact fun a out => zero (fun h => out (interior_subset h))
    · intro a ha b hb
      have inv : b⁻¹ ∈ L := sym ▸ (show b⁻¹ ∈ L⁻¹ by simpa using interior_subset hb)
      exact prod (Set.mul_mem_mul (interior_subset ha) inv)
    · exact fun _ ha _ hb => sub (Set.mul_mem_mul ha hb)
  exact h.choose

def fits (a : G) (γ : Γ) := ratFinite n γ ∈ K ∧ ratArch n γ * a ∈ (patch n).large

omit [NeZero n] in
theorem unique_chart (a : G) {γ δ : Γ} (x : fits a γ) (y : fits a δ) : γ = δ := by
  apply mul_inv_eq_one.mp
  apply no_repeat
  · rw [map_mul,map_inv]
    exact (integralLevelGL n).mul_mem x.1 ((integralLevelGL n).inv_mem y.1)
  have h := (patch n).split _ x.2 _ y.2
  rw [_root_.mul_inv_rev,mul_assoc,mul_inv_cancel_left] at h
  rw [map_mul,map_inv]
  exact h

variable (w : LocalHecke.Prime)
def localValue (a : G) (k : K) (γ : Γ) :=
  ((patch n).support (ratArch n γ * a) : ℂ) * coeff w (projGLAt n w (ratFinite n γ * k.val))

def chart (a : G) (k : K) : ℂ :=
  if h : ∃ γ, fits a γ then localValue w a k h.choose else 0

theorem chart_at (a : G) (k : K) {γ : Γ} (h : fits a γ) :
    chart w a k = localValue w a k γ := by
  have hit : ∃ γ, fits a γ := ⟨γ,h⟩
  rw [chart,dif_pos hit,unique_chart a hit.choose_spec h]

theorem chart_one : chart w (1 : G) 1 = 1 := by
  have h : fits (1 : G) 1 := by
    unfold fits
    rw [map_one,map_one,one_mul]
    exact ⟨(integralLevelGL n).one_mem,(patch n).one_large⟩
  rw [chart_at w _ _ h,localValue,map_one,one_mul,(patch n).one,
    map_one,Subgroup.coe_one,one_mul,map_one,coeff_one,Complex.ofReal_one,one_mul]

theorem chart_left (γ : Γ) (hγ : ratFinite n γ ∈ K) (a : G) (k : K) :
    chart w (ratArch n γ*a) (⟨ratFinite n γ,hγ⟩ * k) = chart w a k := by
  by_cases h : ∃ δ, fits a δ
  · obtain ⟨δ,hd⟩ := h
    have shifted : fits (ratArch n γ*a) (δ*γ⁻¹) := by
      unfold fits
      rw [map_mul,map_mul,map_inv,map_inv,mul_assoc,inv_mul_cancel_left]
      exact ⟨(integralLevelGL n).mul_mem hd.1 ((integralLevelGL n).inv_mem hγ),hd.2⟩
    rw [chart_at w _ _ shifted,chart_at w _ _ hd,localValue,localValue,
      map_mul (ratArch n),map_inv,mul_assoc,inv_mul_cancel_left,Subgroup.coe_mul]
    change _ * coeff w (projGLAt n w (ratFinite n (δ*γ⁻¹) * (ratFinite n γ * k.val))) = _
    rw [map_mul (ratFinite n),map_inv,mul_assoc,inv_mul_cancel_left]
  have no : ¬ ∃ δ, fits (ratArch n γ*a) δ := by
    rintro ⟨δ,hδ⟩
    apply h
    refine ⟨δ*γ,?_⟩
    unfold fits
    rw [map_mul,map_mul,mul_assoc]
    exact ⟨(integralLevelGL n).mul_mem hδ.1 hγ,hδ.2⟩
  rw [chart,chart,dif_neg no,dif_neg h]

theorem chart_away (u : LocalHecke.Prime) (hu : u ≠ w) (v : glK u n) (a : G) (k : K) :
    chart w a (k * embedIntegralGL n u v) = chart w a k := by
  unfold chart
  split
  · rename_i h
    unfold localValue
    rw [Subgroup.coe_mul,← mul_assoc (ratFinite n h.choose),map_mul (projGLAt n w)]
    change _ * coeff w (_ * projGLAt n w (embedGLAt n u v.val)) = _
    rw [projGLAt_embedGLAt_ne n hu.symm,mul_one]
  rfl

theorem chart_bound (a : G) (k : K) : ‖chart w a k‖ ≤ 1 := by
  rw [chart]
  split
  · rw [localValue,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((patch n).range _).1]
    exact mul_le_one₀ ((patch n).range _).2 (norm_nonneg _) (coeff_norm w _)
  rw [norm_zero]
  exact zero_le_one


theorem chart_cont : Continuous (fun p : G × K => chart w p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,k⟩
  by_cases live : ∃ γ, fits a γ
  · obtain ⟨γ,hf⟩ := live
    let r : K := ⟨ratFinite n γ,hf.1⟩
    have c : Continuous (fun p : G × K => localValue w p.1 p.2 γ) :=
      (Complex.continuous_ofReal.comp ((patch n).support.continuous.comp
        (continuous_const.mul continuous_fst))).mul
          ((channel_cont w).comp (continuous_const.mul continuous_snd : Continuous
            (fun p : G × K => r * p.2)))
    apply c.continuousAt.congr
    have around : ∀ᶠ p : G × K in 𝓝 (a,k), ratArch n γ * p.1 ∈ (patch n).large :=
      (continuous_const.mul continuous_fst).continuousAt.eventually
        ((patch n).open_large.eventually_mem hf.2)
    exact around.mono fun p hp => (chart_at w p.1 p.2 (γ := γ) ⟨hf.1,hp⟩).symm
  apply (continuousAt_const (y := (0:ℂ))).congr
  have back : ∀ᶠ p : G × K in 𝓝 (a,k), p.1⁻¹*a ∈ (patch n).small := by
    have c : Continuous (fun p : G × K => p.1⁻¹*a) := continuous_fst.inv.mul continuous_const
    apply c.continuousAt.eventually
    change (patch n).small ∈ 𝓝 (a⁻¹*a)
    rw [inv_mul_cancel]
    exact (patch n).one_small
  filter_upwards [back] with p hp
  symm
  rw [chart]
  split
  · rename_i h
    have off : ratArch n h.choose * p.1 ∉ (patch n).small := by
      intro inside
      have z := (patch n).inside _ inside _ hp
      rw [mul_assoc,mul_inv_cancel_left] at z
      exact live ⟨_,h.choose_spec.1,z⟩
    rw [localValue,(patch n).off _ off,Complex.ofReal_zero,zero_mul]
  rfl

def form (g : GL (Fin n) 𝔸[ℚ]) := glAdelicExtend (chart w) g

theorem form_one : form w (1 : GL (Fin n) 𝔸[ℚ]) = 1 := by
  have h : ratFinite n 1 * PointCounts.GlobalGLn.Challenge.finite n 1 ∈ K := by simp
  rw [form,glAdelicExtend_eq_of_clear (chart_left w) h,map_one,map_one,one_mul]
  have eq : (⟨_,h⟩ : K) = 1 := Subtype.ext (by simp)
  rw [eq,chart_one]

theorem form_laws :
    form w (1 : GL (Fin n) 𝔸[ℚ]) = 1 ∧ Continuous (form w (n := n)) ∧
    (∀ g : GL (Fin n) 𝔸[ℚ], ‖form w g‖ ≤ 1) ∧
    (∀ γ : Γ, ∀ g, form w (ratAdele n γ * g) = form w g) ∧
    ∀ u ≠ w, IsUnramified u (form w (n := n)) :=
  ⟨form_one w,glAdelicExtend_continuous (chart_left w) (chart_cont w),
    fun _ => chart_bound w _ _,glAdelicExtend_left (chart_left w),
    fun u hu => glAdelicExtend_unramified_at (chart_left w) u (chart_away w u hu)⟩

#print axioms form_laws
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

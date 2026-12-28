import research.CausalCylinderOneLetter

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills InnerProductSpace
open scoped Classical InnerProductSpace
noncomputable section

section Capacity
variable {I : Type} {H : HilbertSpace} (b : I → H.carrier)

def readings (F : (I →₀ ℂ) →ₗ[ℂ] ℂ) : Set ℝ :=
  {r | ∃ z, ‖Finsupp.linearCombination ℂ b z‖ ≤ 1 ∧ ‖F z‖ = r}

variable {b} {F : (I →₀ ℂ) →ₗ[ℂ] ℂ} {r : ℝ}

theorem scaled (h : IsLUB (readings (H := H) b F) r) (z : I →₀ ℂ) :
    ‖F z‖ ≤ r * ‖Finsupp.linearCombination ℂ b z‖ := by
  let d := ‖Finsupp.linearCombination ℂ b z‖
  have low : 0 ≤ d := norm_nonneg _
  have lim : Tendsto (fun a : ℝ => r * a) (𝓝[>] d) (𝓝 (r*d)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ap := low.trans_lt (show d < a from ha)
  have m : ‖((a⁻¹ : ℝ) : ℂ)‖ = a⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap)]
  have nz : ‖F (((a⁻¹ : ℝ) : ℂ) • z)‖ ≤ r := by
    apply h.1
    refine ⟨_,?_,rfl⟩
    rw [map_smul,norm_smul,m]
    exact (inv_mul_le_iff₀ ap).mpr (by rw [mul_one];exact le_of_lt ha)
  rw [map_smul,norm_smul,m] at nz
  rw [mul_comm r]
  exact (inv_mul_le_iff₀ ap).mp nz

def recover (b : I → H.carrier) (F : (I →₀ ℂ) →ₗ[ℂ] ℂ) : H.carrier :=
  (toDual ℂ H.carrier).symm (F.extendOfNorm (Finsupp.linearCombination ℂ b))

theorem recover_exact (dense : DenseRange (Finsupp.linearCombination ℂ b))
    (h : IsLUB (readings (H := H) b F) r) (z : I →₀ ℂ) :
    ⟪recover (H := H) b F,Finsupp.linearCombination ℂ b z⟫_ℂ = F z :=
  toDual_symm_apply.trans (LinearMap.extendOfNorm_eq dense ⟨r,scaled h⟩ z)

theorem recover_norm (dense : DenseRange (Finsupp.linearCombination ℂ b))
    (h : IsLUB (readings (H := H) b F) r) :
    ‖recover (H := H) b F‖ = r := by
  have nn : 0 ≤ r := (norm_nonneg (F 0)).trans (h.1 ⟨0,by simp,rfl⟩)
  apply le_antisymm
  · rw [recover,LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le dense nn (scaled h)
  apply h.2
  rintro _ ⟨z,hz,rfl⟩
  rw [← recover_exact dense h z]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)

theorem recover_unique (dense : DenseRange (Finsupp.linearCombination ℂ b))
    {v w : H.carrier} (eq : ∀ i, ⟪v,b i⟫_ℂ = ⟪w,b i⟫_ℂ) : v = w := by
  apply ext_inner_right ℂ
  intro x
  refine dense.induction_on (p := fun y => ⟪v,y⟫_ℂ = ⟪w,y⟫_ℂ) x
    (isClosed_eq (innerSL ℂ v).continuous (innerSL ℂ w).continuous) ?_
  intro z
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,eq]

theorem recover_at (dense : DenseRange (Finsupp.linearCombination ℂ b))
    (h : IsLUB (readings (H := H) b F) r) (i : I) :
    ⟪recover (H := H) b F,b i⟫_ℂ = F (Finsupp.single i 1) := by
  simpa only [Finsupp.linearCombination_single,one_smul] using recover_exact dense h (Finsupp.single i 1)

end Capacity

open Words
variable {H : HilbertSpace} {T : TranslationAction H} {L : FieldLabels}

abbrev Index := Option TestFunction

def sample (P : Probe T) : Index → H.carrier
  | none => P.vacuum
  | some f => P.single f

def tag (a : L.carrier) : Index → Word L
  | none => []
  | some f => [(a,f)]

theorem sample_dense (P : Probe T) : DenseRange (Finsupp.linearCombination ℂ (sample P)) := by
  apply dense_of_total (H := H)
  exact fun x h => P.total x (h none) (fun f => h (some f))

def column (a : L.carrier) (K : Word L → Word L → ℂ) (w : Word L) :
    (Index →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun i => K w (tag a i))

/-- The capacity on each superposition is measured against just the empty
word and the single smeared trace on the same physical Hilbert space. -/
structure Saturated (P : Probe T) (a : L.carrier) (K : Word L → Word L → ℂ) : Prop where
  base : ∀ i j, K (tag a i) (tag a j) = ⟪sample P i,sample P j⟫_ℂ
  exact : ∀ w u (c : ℂ), ∃ r : ℝ,
    IsLUB (readings (H := H) (sample P) (column a K w + star c • column a K u)) r ∧
    K w w + c*K w u + star c*(K u w + c*K u u) = ((r^2:ℝ):ℂ)

namespace Saturated
variable {P : Probe T} {a : L.carrier} {K : Word L → Word L → ℂ}
  (sat : Saturated P a K)

def state (_ : Saturated P a K) (w : Word L) := recover (H := H) (sample P) (column a K w)

include sat in
theorem diagonal (w : Word L) :
    ∃ r, IsLUB (readings (H := H) (sample P) (column a K w)) r ∧ K w w = ((r^2:ℝ):ℂ) := by
  simpa using sat.exact w w 0

theorem test (w : Word L) (i : Index) :
    ⟪sat.state w,sample P i⟫_ℂ = K w (tag a i) := by
  obtain ⟨_,h,_⟩ := sat.diagonal w
  rw [state,recover_at (sample_dense P) h,column,Finsupp.linearCombination_single,one_smul]

theorem on_sample (i : Index) : sat.state (tag a i) = sample P i :=
  recover_unique (H := H) (sample_dense P) fun j => (sat.test _ _).trans (sat.base i j)

theorem self (w : Word L) : ⟪sat.state w,sat.state w⟫_ℂ = K w w := by
  obtain ⟨r,h,e⟩ := sat.diagonal w
  have norm : ‖sat.state w‖ = r := recover_norm (sample_dense P) h
  rw [inner_self_eq_norm_sq_to_K,norm,e,Complex.ofReal_pow]
  rfl

theorem cross (w u : Word L) (c : ℂ) :
    c * ⟪sat.state w,sat.state u⟫_ℂ + star c * ⟪sat.state u,sat.state w⟫_ℂ =
      c * K w u + star c * K u w := by
  obtain ⟨r,h,e⟩ := sat.exact w u c
  have eq : sat.state w + c • sat.state u =
      recover (H := H) (sample P) (column a K w + star c • column a K u) := by
    apply recover_unique (H := H) (sample_dense P)
    intro i
    rw [inner_add_left,inner_smul_left,test,test,recover_at (sample_dense P) h,
      LinearMap.add_apply,LinearMap.smul_apply,column,column,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,one_smul,one_smul]
    rfl
  have norm : ‖sat.state w + c • sat.state u‖ = r :=
    (congrArg _ eq).trans (recover_norm (sample_dense P) h)
  have val : ⟪sat.state w + c • sat.state u,sat.state w + c • sat.state u⟫_ℂ =
      K w w + c*K w u + star c*(K u w + c*K u u) := by
    rw [inner_self_eq_norm_sq_to_K,norm,e,Complex.ofReal_pow]
    rfl
  rw [inner_add_left,inner_smul_left,inner_add_right,inner_add_right,
      inner_smul_right,inner_smul_right,self,self] at val
  change K w w + c * _ + star c * (_ + c * K u u) = _ at val
  exact add_left_cancel (a := K w w + star c*c*K u u) (by
    convert val using 1 <;> ring)

theorem pair (w u : Word L) : ⟪sat.state w,sat.state u⟫_ℂ = K w u := by
  have sum := sat.cross w u 1
  simp only [star_one,one_mul] at sum
  have eq := sat.cross w u Complex.I
  rw [show star Complex.I = -Complex.I from Complex.conj_I,neg_mul,neg_mul,
    ← sub_eq_add_neg,← sub_eq_add_neg,← mul_sub,← mul_sub] at eq
  have diff := mul_left_cancel₀ Complex.I_ne_zero eq
  exact mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) (by
    convert congrArg₂ (· + ·) sum diff using 1 <;> ring)


theorem attained (v : H.carrier) (F : (Index →₀ ℂ) →ₗ[ℂ] ℂ)
    (read : ∀ i, F (Finsupp.single i 1) = ⟪v,sample P i⟫_ℂ) :
    IsLUB (readings (H := H) (sample P) F) ‖v‖ := by
  have eq (z : Index →₀ ℂ) : F z = ⟪v,Finsupp.linearCombination ℂ (sample P) z⟫_ℂ := by
    have lin : F = (innerSL ℂ v).toLinearMap.comp (Finsupp.linearCombination ℂ (sample P)) := by
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,read,Finsupp.linearCombination_single,
        one_smul,ContinuousLinearMap.coe_coe,innerSL_apply_apply]
    rw [lin]
    rfl
  have upper : ‖v‖ ∈ upperBounds (readings (H := H) (sample P) F) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [eq]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  have lub := isLUB_csSup (s := readings (H := H) (sample P) F)
    ⟨_,0,by simp,rfl⟩ ⟨_,upper⟩
  have exactV : recover (H := H) (sample P) F = v :=
    recover_unique (H := H) (sample_dense P) fun i =>
      (recover_at (sample_dense P) lub i).trans (read i)
  have value := recover_norm (sample_dense P) lub
  rw [exactV] at value
  exact value.symm ▸ lub

theorem iff_realized :
    Saturated P a K ↔ ∃ v : Word L → H.carrier,
      (∀ i, v (tag a i) = sample P i) ∧ ∀ w u, ⟪v w,v u⟫_ℂ = K w u := by
  refine ⟨fun h => ⟨h.state,h.on_sample,h.pair⟩,?_⟩
  rintro ⟨v,base,gram⟩
  constructor
  · intro i j
    rw [← gram,base,base]
  intro w u c
  refine ⟨‖v w+c • v u‖,attained _ _ ?_,?_⟩
  · intro i
    rw [LinearMap.add_apply,LinearMap.smul_apply,column,column,
      Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      one_smul,one_smul,inner_add_left,inner_smul_left,← base i,gram,gram]
    rfl
  have e : ⟪v w+c • v u,v w+c • v u⟫_ℂ = ((‖v w+c • v u‖^2:ℝ):ℂ) :=
    (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
  rw [inner_add_left,inner_smul_left,inner_add_right,inner_add_right,
    inner_smul_right,inner_smul_right,gram,gram,gram,gram] at e
  exact e

end Saturated
#print axioms Saturated.pair
#print axioms Saturated.iff_realized

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source


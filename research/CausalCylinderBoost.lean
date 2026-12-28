import research.CausalCylinderMomentumTransport
import Foundations.Substitutions.YangMills.PisotCovariance

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency.Boost
open MeasureTheory Filter Topology YangMills
open scoped InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral (Frame coords_eq rev rev_space rev_energy rev_rev pairing)
noncomputable section

def pack (x : YangMills.Space) (t : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x.ofLp t)

theorem clock (x : YangMills.Space) (t : ℝ) : time (pack x t) = t :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) t x.ofLp
theorem axes (x : YangMills.Space) (t : ℝ) : spatial (pack x t) = x := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

theorem same {p q : Spacetime} (e : time p = time q) (s : spatial p = spatial q) : p = q :=
  coords_eq e s
theorem add_space (p q : Spacetime) : spatial (p+q) = spatial p + spatial q := by ext; rfl
theorem scale_space (c : ℝ) (p : Spacetime) : spatial (c • p) = c • spatial p := by ext; rfl
theorem add_time (p q : Spacetime) : time (p+q) = time p + time q := rfl
theorem scale_time (c : ℝ) (p : Spacetime) : time (c • p) = c * time p := rfl

variable (u : YangMills.Space) (c s : ℝ)

def along (p : Spacetime) := ⟪u,spatial p⟫_ℝ

def raw (p : Spacetime) : Spacetime :=
  pack (spatial p + ((c-1)*along u p + s*time p) • u) (c*time p + s*along u p)

def shift : Frame :=
  LinearMap.toContinuousLinearMap ({
    toFun := raw u c s
    map_add' := by
      intro x y
      apply same
      · simp only [raw,add_time,clock,along,add_space,inner_add_right]
        ring
      simp only [raw,add_space,axes,along,add_time,inner_add_right]
      module
    map_smul' := by
      intro a x
      apply same
      · simp only [raw,scale_time,clock,along,scale_space,real_inner_smul_right,RingHom.id_apply]
        ring
      simp only [raw,scale_space,axes,along,scale_time,real_inner_smul_right,RingHom.id_apply]
      module } : Spacetime →ₗ[ℝ] Spacetime)

theorem shift_time (p : Spacetime) :
    time (shift u c s p) = c*time p + s*along u p := clock _ _
theorem shift_space (p : Spacetime) :
    spatial (shift u c s p) = spatial p + ((c-1)*along u p + s*time p) • u := axes _ _

variable {u c s} (unit : ‖u‖ = 1) (balance : c^2 - s^2 = 1)

include unit in
theorem shift_axis (c s : ℝ) (p : Spacetime) :
    along u (shift u c s p) = c*along u p + s*time p := by
  unfold along
  rw [shift_space,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,along]
  ring

include unit balance in
theorem cancel (p : Spacetime) : shift u c (-s) (shift u c s p) = p := by
  apply same
  · rw [shift_time,shift_time,shift_axis unit]
    calc
      _ = (c^2-s^2)*time p := by ring
      _ = _ := by rw [balance,one_mul]
  rw [shift_space,shift_space,shift_axis unit,shift_time,add_assoc,← add_smul]
  have z : (c-1)*along u p + s*time p +
      ((c-1)*(c*along u p+s*time p)+ -s*(c*time p+s*along u p)) = 0 := by
    calc
      _ = (c^2-s^2-1)*along u p := by ring
      _ = _ := by rw [balance,sub_self,zero_mul]
  rw [z,zero_smul,add_zero]

include unit balance in
theorem interval (p : Spacetime) :
    minkowskiSquare (shift u c s p) = minkowskiSquare p := by
  rw [minkowskiSquare,minkowskiSquare,shift_time,shift_space,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm u (spatial p),norm_smul,unit,mul_one,
    Real.norm_eq_abs,sq_abs]
  change _ - (‖spatial p‖^2 + 2 * (_ * along u p) + _) = _
  calc
    _ = (c^2-s^2-1)*(time p^2 - along u p^2) + (time p^2 - ‖spatial p‖^2) := by ring
    _ = _ := by rw [balance,sub_self,zero_mul,zero_add]


theorem neg_balance (h : c^2-s^2 = 1) : c^2-(-s)^2 = 1 := by rw [neg_sq,h]

include unit balance in
theorem other (p : Spacetime) : shift u c s (shift u c (-s) p) = p := by
  have eq := cancel unit (neg_balance balance) p
  rwa [neg_neg] at eq

include unit balance in
theorem future (cp : 0 ≤ c) {p : Spacetime} (hp : p ∈ forwardCone) :
    shift u c s p ∈ forwardCone := by
  change ‖spatial p‖ ≤ time p at hp
  have tp := (norm_nonneg _).trans hp
  have dom : |s| ≤ c := (sq_le_sq₀ (abs_nonneg _) cp).mp (by
    rw [sq_abs]
    exact sub_nonneg.mp (zero_le_one.trans_eq balance.symm))
  have proj : |along u p| ≤ time p := by
    have a := abs_real_inner_le_norm u (spatial p)
    rw [unit,one_mul] at a
    exact a.trans hp
  have positive : 0 ≤ time (shift u c s p) := by
    rw [shift_time]
    have bound : |s*along u p| ≤ c*time p := by
      rw [abs_mul]
      exact mul_le_mul dom proj (abs_nonneg _) cp
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp (neg_le_of_abs_le bound)
  have h := interval unit balance p
  unfold minkowskiSquare at h
  have base := (sq_le_sq₀ (norm_nonneg _) tp).mpr hp
  exact (sq_le_sq₀ (norm_nonneg _) positive).mp (sub_nonneg.mp
    ((sub_nonneg.mpr base).trans_eq h.symm))

include unit balance in
theorem cone_test (cp : 0 ≤ c) (p : Spacetime) :
    shift u c s p ∈ forwardCone ↔ p ∈ forwardCone := by
  refine ⟨fun h => ?_,future unit balance cp⟩
  have hp := future unit (neg_balance balance) cp h
  rwa [cancel unit balance] at hp

def parity : Frame :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun p => pack (spatial p) (-time p)
    map_add' := by
      intro p q
      apply same
      · rw [clock,add_time,add_time,clock,clock,neg_add]
      rw [axes,add_space,add_space,axes,axes]
    map_smul' := by
      intro a p
      apply same
      · rw [clock,scale_time,scale_time,clock,RingHom.id_apply,mul_neg]
      rw [axes,scale_space,scale_space,axes,RingHom.id_apply] } : Spacetime →ₗ[ℝ] Spacetime)

theorem parity_time (p : Spacetime) : time (parity p) = -time p := clock _ _
theorem parity_space (p : Spacetime) : spatial (parity p) = spatial p := axes _ _
theorem twice (p : Spacetime) : parity (parity p) = p := by
  apply same
  · rw [parity_time,parity_time,neg_neg]
  rw [parity_space,parity_space]

theorem conjugate (u : YangMills.Space) (c s : ℝ) (p : Spacetime) :
    parity (shift u c s (parity p)) = shift u c (-s) p := by
  apply same
  · rw [parity_time,shift_time,parity_time,shift_time,along,parity_space,along]
    ring
  rw [parity_space,shift_space,shift_space,parity_time,along,parity_space,along,mul_neg,neg_mul]

private theorem prod_det (A B : Frame) :
    LinearMap.det (A*B).toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap :=
  LinearMap.det_comp _ _

include unit balance in
theorem determinant : LinearMap.det (shift u c s * shift u c s).toLinearMap = 1 := by
  have pp : parity * parity = 1 := ContinuousLinearMap.ext twice
  have conj : parity * (shift u c s * parity) = shift u c (-s) :=
    ContinuousLinearMap.ext (conjugate u c s)
  have back : shift u c (-s) * shift u c s = 1 :=
    ContinuousLinearMap.ext (cancel unit balance)
  have det : LinearMap.det (shift u c (-s)).toLinearMap = LinearMap.det (shift u c s).toLinearMap := by
    rw [← conj,prod_det,prod_det,mul_left_comm,← prod_det,pp]
    change _ * LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = _
    rw [LinearMap.det_id,mul_one]
  have eq : LinearMap.det (shift u c (-s) * shift u c s).toLinearMap = 1 := by
    rw [back]
    exact LinearMap.det_id
  rw [prod_det,det] at eq
  rw [prod_det,eq]

def frame (unit : ‖u‖ = 1) (balance : c^2-s^2 = 1) (cp : 0 ≤ c) : ProperLorentz :=
  ⟨⟨shift u c (-s) * shift u c (-s),shift u c s * shift u c s,
    ContinuousLinearMap.ext (fun p => by
      change shift u c (-s) (shift u c (-s) (shift u c s (shift u c s p))) = p
      rw [cancel unit balance,cancel unit balance]),
    ContinuousLinearMap.ext (fun p => by
      change shift u c s (shift u c s (shift u c (-s) (shift u c (-s) p))) = p
      rw [other unit balance,other unit balance])⟩,
    determinant unit (neg_balance balance),
    fun p => (interval unit (neg_balance balance) _).trans (interval unit (neg_balance balance) p),
    fun p => (cone_test unit (neg_balance balance) cp _).trans (cone_test unit (neg_balance balance) cp p)⟩


theorem split_inner (p q : Spacetime) :
    ⟪p,q⟫_ℝ = ⟪spatial p,spatial q⟫_ℝ + time p * time q := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
  congr 1
  exact Real.inner_apply _ _

theorem symmetric (u : YangMills.Space) (c s : ℝ) :
    (shift u c s).adjoint = shift u c s := by
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_right ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_left,split_inner,split_inner,shift_time,shift_time,
    shift_space,shift_space,inner_add_right,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm u (spatial p)]
  unfold along
  ring

def dual (A : ProperLorentz) := ((A.val⁻¹).val).adjoint

include unit balance in
theorem boosted (cp : 0 ≤ c) (p : Spacetime) :
    time (dual (frame unit balance cp) p) =
      c*(c*time p+s*along u p) + s*(c*along u p+s*time p) := by
  change time ((shift u c s * shift u c s).adjoint p) = _
  rw [Foundations.Substitutions.YangMills.Spectral.adj_prod,symmetric]
  change time (shift u c s (shift u c s p)) = _
  rw [shift_time,shift_time,shift_axis unit]

theorem escape (p : Spacetime) (hp : p ∉ forwardCone) :
    ∃ A : ProperLorentz, time (dual A p) < 0 := by
  have less : time p < ‖spatial p‖ := lt_of_not_ge hp
  by_cases negative : time p < 0
  · refine ⟨⟨1,LinearMap.det_id,fun _ => rfl,fun _ => Iff.rfl⟩,?_⟩
    change time ((ContinuousLinearMap.id ℝ Spacetime).adjoint p) < 0
    rw [ContinuousLinearMap.adjoint_id]
    exact negative
  have tn := le_of_not_gt negative
  let n := ‖spatial p‖
  have np : 0 < n := tn.trans_lt less
  let u := -(n⁻¹ • spatial p)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np)]
    exact inv_mul_cancel₀ np.ne'
  have axis : along u p = -n := by
    unfold along u
    rw [inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc]
    change -(n⁻¹*n*n) = _
    rw [inv_mul_cancel₀ np.ne',one_mul]
  obtain ⟨r,lo,hi⟩ := exists_between ((div_lt_one np).mpr less)
  have rp := (div_nonneg tn np.le).trans_lt lo
  have gap : 0 < 1-r^2 := sub_pos.mpr ((pow_lt_one₀ rp.le hi (by decide : (2:ℕ) ≠ 0)))
  let c := (Real.sqrt (1-r^2))⁻¹
  have cp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr gap)
  let s := c*r
  have sp : 0 < s := mul_pos cp rp
  have bal : c^2-s^2 = 1 := by
    change c^2 - (c*r)^2 = _
    rw [mul_pow,← mul_one_sub]
    unfold c
    rw [inv_pow,Real.sq_sqrt gap.le,inv_mul_cancel₀ gap.ne']
  refine ⟨frame hu bal cp.le,?_⟩
  rw [boosted,axis]
  have h₁ : c*time p+s*(-n) < 0 := by
    rw [mul_neg,← sub_eq_add_neg,sub_neg]
    change c*time p < c*r*n
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ np).mp lo) cp
  have h₂ : c*(-n)+s*time p < 0 := by
    rw [add_comm,mul_neg,← sub_eq_add_neg,sub_neg]
    change c*r*time p < c*n
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left ((mul_le_of_le_one_left tn hi.le).trans_lt less) cp
  exact add_neg (mul_neg_of_pos_of_neg cp h₁) (mul_neg_of_pos_of_neg sp h₂)

#print axioms frame
#print axioms escape

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency.Boost


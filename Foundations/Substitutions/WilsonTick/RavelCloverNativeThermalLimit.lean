import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodSaving

/-! # Disappearance of action-scale mixed words on the growing-ratio branch -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {j : ℕ}

def atCoupling (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  ∫ U, ∏ i, ((ravelWilsonFamily g slope).beta N p *
    (cloverEnergy (x i) U - sliceMean (law g slope N p))) ∂law g slope N p

def thermalRead (T : Family g slope) (N p i j : ℕ) :=
  atCoupling g slope N p (join (advance ((T i).sites N p) 1) ((T j).sites N p))

theorem factor_word (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n, 0 < factorRatio g slope N p ∧
      ‖moment g slope N p x‖ = factorRatio g slope N p ^ n * |atCoupling g slope N p x| := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  obtain ⟨_,_,sc⟩ := scale_bounds hg hs
  filter_upwards [env,sc] with N e h p n x
  have sp := e.2.2.1.trans_le (h p).2.2.1
  have bp : 0 < (ravelWilsonFamily g slope).beta N p :=
    mul_pos hs (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have rp : 0 < factorRatio g slope N p := div_pos (abs_pos.mpr sp.ne') bp
  refine ⟨rp,?_⟩
  have eq : (∫ U, field g slope N p x U ∂law g slope N p) =
      factorRatio g slope N p ^ n * atCoupling g slope N p x := by
    unfold atCoupling
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    unfold field
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have b : factorRatio g slope N p * (ravelWilsonFamily g slope).beta N p =
        scale g slope N p := by
      change |scale g slope N p| / (ravelWilsonFamily g slope).beta N p * _ = _
      rw [div_mul_cancel₀ _ bp.ne',abs_of_pos sp]
    rw [← mul_assoc,← mul_pow,b]
  rw [field_integral e.2.2.1,Complex.norm_real,Real.norm_eq_abs,eq,abs_mul,
    abs_of_pos (pow_pos rp n)]

theorem action_bound (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (dj : Distinct (T j) m o) :
    ∃ B > 0, ∀ᶠ a in nested, |thermalRead T (m a.2) (o a.1) j j| ≤ B := by
  obtain ⟨C,cp,h⟩ := separated_bound hg hs L
  refine ⟨C^((T j).arity+(T j).arity),by positivity,?_⟩
  filter_upwards [h T j j dj dj,
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually (factor_word hg hs)] with a b e
  dsimp only at b
  obtain ⟨rp,eq⟩ := e (o a.1) _
    (join (advance ((T j).sites (m a.2) (o a.1)) 1) ((T j).sites (m a.2) (o a.1)))
  simp only [Function.comp_apply] at eq rp
  unfold readWord at b
  rw [eq,mul_pow,mul_comm (C^_)] at b
  exact le_of_mul_le_mul_left b (pow_pos rp _)

theorem diagonal_decay (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (si : Function.Injective (T i).time) (ni : (T i).arity = n+1)
    (rise : Tendsto (fun a : ℕ × ℕ => factorRatio g slope (m a.2) (o a.1)) nested atTop) :
    Tendsto (fun a : ℕ × ℕ => |thermalRead T (m a.2) (o a.1) i i|) nested (𝓝 0) := by
  obtain ⟨C,cp,A,ap,power⟩ := thermal_power hg hs L si ni
  have zero := (tendsto_const_nhds (x := Real.sqrt A * C^(2*n+1))).div_atTop rise
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [power 1,(L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (factor_word hg hs)] with a h e
  let N := m a.2
  let p := o a.1
  let r := factorRatio g slope N p
  let Z := |thermalRead T N p i i|
  obtain ⟨rp,eq⟩ := e p _ (join (advance ((T i).sites N p) 1) ((T i).sites N p))
  change ‖readWord T N p i i‖ = r ^ ((T i).arity+(T i).arity) * Z at eq
  change 0 < r at rp
  change ‖readWord T N p i i‖^2 ≤ A^1 * (C*r)^(2*(2*n+1)) at h
  rw [eq,ni,pow_one] at h
  have u : r^(n+1+(n+1)) * Z ≤ Real.sqrt A * (C*r)^(2*n+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt A),Real.sq_sqrt (zero_le_one.trans ap),← pow_mul,Nat.mul_comm _ 2]
    exact h
  change Z ≤ _ / r
  apply (le_div_iff₀ rp).mpr
  apply le_of_mul_le_mul_left _ (pow_pos rp (2*n+1))
  rw [mul_pow] at u
  rw [show n+1+(n+1)=2*n+1+1 by omega,pow_succ r] at u
  linarith only [u]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative

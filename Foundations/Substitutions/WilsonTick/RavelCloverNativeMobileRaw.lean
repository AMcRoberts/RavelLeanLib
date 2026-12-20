import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileFlat

/-! # Only the distinguished insertion pays a power of the inverse spacing -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


theorem single_cap (hg : g.IsSimple) (hs : 0 < slope) (single : SingleScale v i) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      ‖entry g slope v N p z‖ ≤ B*((N:ℝ)+2)^4 := by
  obtain ⟨K,kp,cap⟩ := scale_bounds hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  let A := max ((g.n:ℝ)+1) (24*Real.sqrt K)
  let B := ((g.n:ℝ)+1)^(d-1)
  refine ⟨B*A,by unfold A B; positivity,?_⟩
  filter_upwards [cap,env] with N h e p z
  let D := (N:ℝ)+2
  have one : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N]
  have pos := zero_lt_one.trans_le one
  have scaleCap : scale g slope N p ≤ Real.sqrt K*D^4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt kp.le,← pow_mul]
    exact (h p).2.2.2
  have lim : max ((g.n:ℝ)+1) (24*scale g slope N p) ≤ A*D^4 := by
    unfold A
    rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ D^4),mul_assoc (24:ℝ)]
    exact max_le_max (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one))
      (mul_le_mul_of_nonneg_left scaleCap (by norm_num))
  let C := family g slope
  let F := fun (U : Configuration g (ravelLattice g slope N p)) j =>
    C.insertion N p (basis (v j)) (z j) U
  have b (U) : ‖∏ j, F U j‖ ≤ B*A*D^4 := by
    have non : v i ≠ some none := by rcases single.1 with h|h <;> rw [h] <;> decide
    have anchor : ‖F U i‖ ≤ A*D^4 :=
      (raw_read e.2.2.1 (h p).2.2.1 _ non (z i) U).trans lim
    rw [norm_prod,← Finset.prod_erase_mul Finset.univ (fun j => ‖F U j‖) (Finset.mem_univ i),
      mul_assoc B]
    refine mul_le_mul ?_ anchor (norm_nonneg _) (by unfold B; positivity)
    refine le_trans (b := ∏ _ ∈ Finset.univ.erase i, ((g.n:ℝ)+1)) ?_ (by simp [B])
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro j hj
    obtain ⟨u,eq⟩ := single.2 j (Finset.mem_erase.mp hj).1
    unfold F C
    rw [eq,face_value]
    exact plaqTrace_norm_le _ _ _
  have := law_prob g slope N p
  change ‖∫ U, ∏ j, F U j ∂law g slope N p‖ ≤ B*A*D^4
  simpa using norm_integral_le_of_norm_le_const (μ := law g slope N p) (Eventually.of_forall b)

theorem rectangle_cost (g : GaugeGroup) (slope : ℝ) (p : ℕ) (N d : ℕ) :
    (Fintype.card (Sites g slope N p d) : ℝ) * ‖((family g slope).mesh N:ℂ)^(4*d)‖ =
      (2*((p:ℝ)+1))^(4*d) := by
  let l := ravelLattice g slope N p
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2 : ℕ) : ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  have card : Fintype.card (Site l) = l.val^4 := by
    simp [Site,ZMod.card,show Fintype.card Axis = 4 by decide]
  have len : (l.val:ℝ) = 2*((p:ℝ)+1)*D := by
    rw [show l.val = _ from ravel_lattice_even slope N p]
    unfold D
    push_cast
    ring
  change (Fintype.card (Fin d → Site l):ℝ) * _ = _
  rw [Fintype.card_fun,Fintype.card_fin,card,← pow_mul,Nat.cast_pow,len,norm_pow,
    Complex.norm_real,mesh,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),← mul_pow,
    mul_inv_cancel_right₀ dp.ne']

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

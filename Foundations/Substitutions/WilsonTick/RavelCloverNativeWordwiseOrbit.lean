import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseTranslate

/-! # Exact high-amplitude mass on the free translation quotient -/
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

variable {n : ℕ}

theorem orbit_formula (hs : 0 < slope) (a : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (K N p : ℕ) :
    tailMass g slope a t K N p =
      ∑ z : Sites g slope N p n, if (K:ℝ) < ‖entry g slope a N p (traceOffsets z)‖ then
        orbitWeight g slope t N p z * ‖entry g slope a N p (traceOffsets z)‖ else 0 := by
  unfold tailMass
  rw [← (tracePlacement (ravelLattice g slope N p) n).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [orbitWeight,Finset.sum_mul]
  have aux {ι : Type} [Fintype ι] (f : ι → ℝ) (P : Prop) [Decidable P] :
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
    by_cases b : P <;> simp [b]
  rw [aux]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : entry g slope a N p (tracePlacement _ n (z,x)) = entry g slope a N p (traceOffsets z) :=
    moment_translate hs N p (basis ∘ a) (traceOffsets z) x
  rw [contribution,norm_mul,e]
  rfl

theorem orbit_cap (g : GaugeGroup) (slope : ℝ)
    (t : WilsonFamily.SeparatedTest (n+1)) {B : ℝ}
    (bound : ∀ y, ‖t y‖ ≤ B) (N p : ℕ) (z : Sites g slope N p n) :
    orbitWeight g slope t N p z ≤ (2*((p:ℝ)+1))^4 * B * (((N:ℝ)+2)⁻¹)^(4*n) := by
  let L := ravelLattice g slope N p
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2 : ℕ) : ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  have card : Fintype.card (Site L) = L.val^4 := by
    simp [Site,ZMod.card,show Fintype.card Axis = 4 by decide]
  have len : (L.val:ℝ) = 2*((p:ℝ)+1)*D := by
    rw [show L.val = _ from ravel_lattice_even slope N p]
    unfold D
    push_cast
    ring
  have a : orbitWeight g slope t N p z ≤ ∑ _ : Site L, D⁻¹^(4*(n+1))*B := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Recut.testWeights,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      mesh,abs_of_pos (inv_pos.mpr dp)]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  refine a.trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card,Nat.cast_pow,len,
    Nat.mul_succ,pow_add]
  change _ = _ * (D⁻¹)^(4*n)
  field_simp

theorem orbit_atoms (g : GaugeGroup) (slope : ℝ) (hn : 0 < n)
    (t : WilsonFamily.SeparatedTest (n+1)) {δ : ℝ} (dp : 0 < δ) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ z, orbitWeight g slope t N p z ≤ δ/2 := by
  obtain ⟨B,_,b⟩ := Recut.test_bounded t
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  let C := (2*((p:ℝ)+1))^4 * B
  have lim : Tendsto (fun N : ℕ => C * ((N:ℝ)+2)⁻¹^(4*n)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,zero_pow (by positivity : 4*n ≠ 0),mul_zero] using
      (far.inv_tendsto_atTop.pow (4*n)).const_mul C
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos dp))] with N h z
  exact (orbit_cap g slope t b N p z).trans h.le

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative

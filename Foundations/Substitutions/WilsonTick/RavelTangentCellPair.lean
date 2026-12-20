import Foundations.Substitutions.WilsonTick.RavelQuadraticTransverse

/-! # Uniform control of the transverse error for a connected cell pair -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def tangentCell (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, tangentPrice (x + cellOffset d b) d U) / 16

def cubicCell (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, plaqEnergy (x + cellOffset d b) d U ^ 3) / 16

theorem tangentCell_continuous (x : Site l) : Continuous (tangentCell (g := g) x) :=
  continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun b _ =>
    tangentPrice_continuous (x + cellOffset d b) d).div_const _

theorem cubicCell_continuous (x : Site l) : Continuous (cubicCell (g := g) x) :=
  continuous_finsetSum _ fun d _ => (continuous_finsetSum _ fun b _ =>
    (plaqEnergy_continuous (x + cellOffset d b) d).pow 3).div_const _

private theorem weighted_products {ι : Type} [Fintype ι] (a b u v c d : ι → ℝ)
    (h : ∀ i j, 0 ≤ a i*b j-u i*v j ∧ a i*b j-u i*v j ≤ c i+d j) :
    0 ≤ (∑ i, a i)/16 * ((∑ j, b j)/16) - (∑ i, u i)/16 * ((∑ j, v j)/16) ∧
    (∑ i, a i)/16 * ((∑ j, b j)/16) - (∑ i, u i)/16 * ((∑ j, v j)/16) ≤
      (Fintype.card ι:ℝ)/16 * ((∑ i, c i)/16 + (∑ j, d j)/16) := by
  have E : (∑ i, a i)/16 * ((∑ j, b j)/16) - (∑ i, u i)/16 * ((∑ j, v j)/16) =
      (∑ i, ∑ j, (a i*b j-u i*v j))/256 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [E]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (h i j).1) (by norm_num), ?_⟩
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => (h i j).2
  refine (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 256)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem tangentCell_product_error (g : GaugeGroup) :
    ∃ K > (0:ℝ), ∀ {l : ℕ+} (x y : Site l) (U V : Configuration g l),
      let Δ := cellEnergy x U * cellEnergy y V - tangentCell x U * tangentCell y V
      0 ≤ Δ ∧ Δ ≤ K * (cubicCell x U + cubicCell y V) := by
  obtain ⟨K,hK,bound⟩ := tangentPrice_error g
  refine ⟨6*K,by positivity,fun {l} x y U V => ?_⟩
  let a (z : Site l) (W : Configuration g l) (i : Directions × Corner) :=
    plaqEnergy (z + cellOffset i.1 i.2) i.1 W
  let u (z : Site l) (W : Configuration g l) (i : Directions × Corner) :=
    tangentPrice (z + cellOffset i.1 i.2) i.1 W
  have h := weighted_products (a x U) (a y V) (u x U) (u y V)
    (fun i => K * a x U i ^ 3) (fun i => K * a y V i ^ 3) (by
      intro i j
      obtain ⟨h₁,h₂⟩ := bound (x + cellOffset i.1 i.2) i.1 U
      obtain ⟨h₃,h₄⟩ := bound (y + cellOffset j.1 j.2) j.1 V
      rw [← mul_add]
      exact tangent_product_error hK.le (by unfold u tangentPrice; positivity)
        (by unfold u tangentPrice; positivity) h₁ h₃ h₂ h₄)
  dsimp only [cellEnergy,tangentCell,cubicCell]
  simp only [← Finset.mul_sum,Fintype.sum_prod_type,a,u,
    show Fintype.card (Directions × Corner) = 96 by decide] at h
  simp only [← Finset.sum_div]
  refine ⟨h.1,h.2.trans_eq ?_⟩
  push_cast
  ring


section Center
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem ci {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem avg_order {a b c d : Ω → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (h : ∀ x, 0 ≤ a x - b x ∧ a x - b x ≤ c x + d x) :
    0 ≤ (∫ x, a x ∂μ) - ∫ x, b x ∂μ ∧
    (∫ x, a x ∂μ) - (∫ x, b x ∂μ) ≤ (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  rw [← integral_sub (ci μ ha) (ci μ hb), ← integral_add (ci μ hc) (ci μ hd)]
  exact ⟨integral_nonneg fun x => (h x).1,
    integral_mono (ci μ (ha.sub hb)) (ci μ (hc.add hd)) fun x => (h x).2⟩

private theorem pair_order {a b u v c d : Ω → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v)
    (hc : Continuous c) (hd : Continuous d)
    (h : ∀ x y, 0 ≤ a x*b y-u x*v y ∧ a x*b y-u x*v y ≤ c x+d y) :
    |((∫ x, a x*b x ∂μ) - (∫ x, a x ∂μ)*(∫ x, b x ∂μ)) -
      ((∫ x, u x*v x ∂μ) - (∫ x, u x ∂μ)*(∫ x, v x ∂μ))| ≤
      (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  have diag := avg_order μ (ha.mul hb) (hu.mul hv) hc hd (fun x => h x x)
  have row (x : Ω) := avg_order μ (hb.const_mul (a x)) (hv.const_mul (u x))
    (continuous_const (y := c x)) hd (h x)
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at row
  have ind := avg_order μ (ha.mul_const (∫ x, b x ∂μ)) (hu.mul_const (∫ x, v x ∂μ))
    hc (continuous_const (y := ∫ x, d x ∂μ)) row
  simp only [integral_mul_const,integral_const,probReal_univ,one_smul] at ind
  simp only [Pi.mul_apply] at diag
  rw [abs_le]
  constructor <;> linarith [diag.1,diag.2,ind.1,ind.2]

private theorem centered_product {a b : Ω → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ x, (a x - ∫ y, a y ∂μ) * (b x - ∫ y, b y ∂μ) ∂μ) =
    (∫ x, a x*b x ∂μ) - (∫ x, a x ∂μ)*(∫ x, b x ∂μ) := by
  let A := ∫ x, a x ∂μ
  let B := ∫ x, b x ∂μ
  simp_rw [sub_mul,mul_sub]
  have i : Integrable (fun x => a x*b x) μ := ci μ (ha.mul hb)
  have j : Integrable (fun x => a x*b x-a x*B) μ := i.sub ((ci μ ha).mul_const B)
  have k : Integrable (fun x => A*b x-A*B) μ :=
    ((ci μ hb).const_mul A).sub (integrable_const (A*B))
  rw [integral_sub j k,integral_sub i ((ci μ ha).mul_const B),
    integral_sub ((ci μ hb).const_mul A) (integrable_const (A*B)),
    integral_const_mul,integral_mul_const,integral_const,probReal_univ,one_smul]
  ring
end Center

def tangentPair (μ : Measure (Configuration g l)) (x y : Site l) :=
  (∫ U, tangentCell x U * tangentCell y U ∂μ) -
    (∫ U, tangentCell x U ∂μ)*(∫ U, tangentCell y U ∂μ)

theorem cellPair_transverse (g : GaugeGroup) :
    ∃ K > (0:ℝ), ∀ {l : ℕ+} (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
      (x y : Site l), |cellPair μ x y - tangentPair μ x y| ≤
        K * ((∫ U, cubicCell x U ∂μ) + ∫ U, cubicCell y U ∂μ) := by
  obtain ⟨K,hK,bound⟩ := tangentCell_product_error g
  refine ⟨K,hK,?_⟩
  intro l μ hμ x y
  have h := pair_order μ (cellEnergy_continuous x) (cellEnergy_continuous y)
    (tangentCell_continuous x) (tangentCell_continuous y)
    ((cubicCell_continuous x).const_mul K) ((cubicCell_continuous y).const_mul K)
    (fun U V => by rw [← mul_add]; exact bound x y U V)
  rw [integral_const_mul,integral_const_mul,← mul_add] at h
  unfold cellPair centeredCell tangentPair
  rw [centered_product μ (cellEnergy_continuous x) (cellEnergy_continuous y)]
  exact h


theorem wilson_tangent_pair_rate (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ C > (0:ℝ), ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ (x y : Site l),
        let μ := wilsonLaw g l β haar
        β^3 * |cellPair μ x y - tangentPair μ x y| ≤ C := by
  obtain ⟨K,hK,bound⟩ := cellPair_transverse g
  obtain ⟨D,_,mom⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨K * (576 * Real.exp D),by positivity,fun l h hl hh β hb hL x y => ?_⟩
  let μ := wilsonLaw g l β haar
  have hp : 0 < β := by linarith
  have one (z : Site l) (d : Directions) :
      β^3 * (∫ U, plaqEnergy z d U ^ 3 ∂μ) ≤ 48 * Real.exp D := by
    have a := mom l h hl hh β hb hL z d 3
    simp only [mul_pow, integral_const_mul,show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat,
      div_pow] at a
    unfold μ
    linarith
  have all (z : Site l) : β^3 * (∫ U, cubicCell z U ∂μ) ≤ 288 * Real.exp D := by
    have hi (d : Directions) (b : Corner) :
        Integrable (fun U => plaqEnergy (z + cellOffset d b) d U ^ 3) μ :=
      ci μ ((plaqEnergy_continuous _ _).pow 3)
    unfold cubicCell
    simp only [← Finset.sum_div]
    rw [integral_div,integral_finsetSum _ fun d _ => integrable_finsetSum _ fun b _ => hi d b]
    simp_rw [integral_finsetSum _ fun b _ => hi _ b]
    rw [← mul_div_assoc,Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have H := Finset.sum_le_sum (s := Finset.univ) fun d _ =>
      Finset.sum_le_sum (s := Finset.univ) fun b _ => one (z + cellOffset d b) d
    refine (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,
      show Fintype.card Corner = 16 by decide,nsmul_eq_mul]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left (bound μ x y) (by positivity : 0 ≤ β^3)).trans ?_
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [all x,all y]) hK.le

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_tangent_pair_rate

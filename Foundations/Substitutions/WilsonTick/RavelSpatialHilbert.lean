import Foundations.Substitutions.WilsonTick.RavelSpatialGram

/-! # One Hilbert space for mixed spatial and temporal placements -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace
noncomputable section

abbrev SpaceTimeIndex (α : Type*) := α × {t : ℝ // 0 < t}

structure TraceGram (α : Type*) where
  entry : SpaceTimeIndex α → SpaceTimeIndex α → ℝ
  symm : ∀ i j, entry i j = entry j i
  positive : ∀ (s : Finset (SpaceTimeIndex α)) (w : SpaceTimeIndex α → ℝ),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * entry i j

variable {α : Type*} {g : GaugeGroup} {slope : ℝ}
  {D : SiteSchedule g slope α} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ}
  {G : α × α → ℝ → ℝ}

def SpatialFamily.gram (L : SpatialFamily D m o F G) (hs : 0 < slope) : TraceGram α where
  entry i j := G (i.1,j.1) (i.2.val+j.2.val)
  symm i j := by
    rw [L.symmetric i.1 j.1 (add_pos i.2.property j.2.property),add_comm]
  positive s w := by
    have a := L.joint_positive hs (fun i : ↥s => i.val.1) (fun i => i.val.2.val)
      (fun i => w i.val) (fun i => i.val.2.property)
    simp_rw [← Finset.sum_coe_sort s]
    exact a

namespace TraceGram
variable (K : TraceGram α)

def Pre (_K : TraceGram α) := SpaceTimeIndex α →₀ ℂ
instance : AddCommGroup K.Pre := inferInstanceAs (AddCommGroup (SpaceTimeIndex α →₀ ℂ))
instance : Module ℂ K.Pre := inferInstanceAs (Module ℂ (SpaceTimeIndex α →₀ ℂ))

def coeff (x : K.Pre) : SpaceTimeIndex α →₀ ℂ := x

def pairing (x y : K.Pre) : ℂ :=
  (K.coeff x).sum fun i a => (K.coeff y).sum fun j b =>
    starRingEnd ℂ a * b * (K.entry i j : ℂ)

theorem pairing_positive (x : K.Pre) : 0 ≤ (K.pairing x x).re := by
  let f := K.coeff x
  have a := K.positive f.support (fun i => (f i).re)
  have b := K.positive f.support (fun i => (f i).im)
  have e := add_nonneg a b
  simp only [← Finset.sum_add_distrib] at e
  unfold pairing
  simp only [Finsupp.sum,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im, mul_zero,sub_zero,neg_mul,sub_neg_eq_add,
    add_mul]
  exact e

instance core : PreInnerProductSpace.Core ℂ K.Pre where
  inner := K.pairing
  conj_inner_symm x y := by
    change starRingEnd ℂ (K.pairing y x) = K.pairing x y
    simp only [pairing,Finsupp.sum,map_sum,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [K.symm j i,mul_comm (K.coeff y j)]
  re_inner_nonneg := K.pairing_positive
  add_left x y z := by
    change K.pairing (x+y) z = K.pairing x z + K.pairing y z
    unfold pairing
    rw [show K.coeff (x+y) = K.coeff x + K.coeff y from rfl,
      Finsupp.sum_add_index' (by simp) (by intros; simp [map_add,add_mul,Finsupp.sum_add])]
  smul_left x y r := by
    change K.pairing (r • x) y = starRingEnd ℂ r * K.pairing x y
    unfold pairing
    rw [show K.coeff (r • x) = r • K.coeff x from rfl,Finsupp.sum_smul_index (by simp)]
    simp only [Finsupp.sum,Finset.mul_sum,map_mul,mul_assoc]

instance : SeminormedAddCommGroup K.Pre :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ K.Pre := InnerProductSpace.ofCore (K.core)

abbrev Space := UniformSpace.Completion (SeparationQuotient K.Pre)

def atom (i : SpaceTimeIndex α) : K.Pre := Finsupp.single i 1

def state (i : SpaceTimeIndex α) : K.Space :=
  ((SeparationQuotient.mk (K.atom i) : SeparationQuotient K.Pre) : K.Space)

theorem state_inner (i j : SpaceTimeIndex α) :
    ⟪K.state i,K.state j⟫_ℂ = (K.entry i j : ℂ) := by
  unfold state
  rw [UniformSpace.Completion.inner_coe,SeparationQuotient.inner_mk_mk]
  change K.pairing (K.atom i) (K.atom j) = _
  simp [pairing,coeff,atom]

end TraceGram

theorem SpatialFamily.state_pair (L : SpatialFamily D m o F G) (hs : 0 < slope)
    (a b : α) {t s : ℝ} (ht : 0 < t) (hu : 0 < s) :
    ⟪(L.gram hs).state (a,⟨t,ht⟩),(L.gram hs).state (b,⟨s,hu⟩)⟫_ℂ =
      (G (a,b) (t+s) : ℂ) := (L.gram hs).state_inner _ _

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.state_pair

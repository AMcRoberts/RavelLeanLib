import Foundations.NumberTheory.AbelianSurfaces.ATG.Bidegree
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

abbrev Shape (p : ℕ) (bad : Finset (Surface.Place ℚ)) := Good p bad → ℕ × ℕ
abbrev Stamp (p : ℕ) (bad : Finset (Surface.Place ℚ)) := Good p bad → Set (ℕ × ℕ)
def shape (w : List (Label p bad)) : Shape p bad := fun v => totalsAt v w

variable (K : Subgroup FiniteG)
def stamp (p : ℕ) (bad : Finset (Surface.Place ℚ)) (b : FiniteG) : Stamp p bad :=
  fun v => {u | ∃ l r : K, Reached (placeOf v) (l.val*b*r.val) (sizes v u)}

theorem stamp_fixed (l r : K) (b : FiniteG) :
    stamp K p bad (l.val*b*r.val) = stamp K p bad b := by
  funext v
  ext u
  constructor
  · rintro ⟨a,c,h⟩
    refine ⟨a*l,r*c,?_⟩
    simpa only [Subgroup.coe_mul,mul_assoc] using h
  · rintro ⟨a,c,h⟩
    refine ⟨a*l⁻¹,r⁻¹*c,?_⟩
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left,
      mul_inv_cancel_left] using h

theorem stamp_right (b k : FiniteG) (hk : k ∈ K) :
    stamp K p bad (b*k) = stamp K p bad b := by
  simpa only [Subgroup.coe_one,one_mul] using stamp_fixed (p := p) (bad := bad) K 1 ⟨k,hk⟩ b

theorem stamp_same {a b : FiniteG} (eq : DoubleCoset.mk K K a = DoubleCoset.mk K K b) :
    stamp K p bad a = stamp K p bad b := by
  obtain ⟨l,hl,r,hr,rfl⟩ := (DoubleCoset.eq K K _ _).mp eq
  exact (stamp_fixed K ⟨l,hl⟩ ⟨r,hr⟩ a).symm

def Scales (w : Prime) (g : FiniteG) : Prop :=
  ∃ z : At w, z ≠ 0 ∧ localMatrix w g = z • (1 : Four (At w)) ∧ modulus w g = ‖z‖^2

theorem scales_rat (g : Rational ℚ) (r : ℚ) (sc : (standard ℚ g).val = r • (1 : Four ℚ))
    (w : Prime) : Scales w (finiteMap ℚ g) := by
  let z := algebraMap ℚ (𝔸ᶠ[ℚ]) r
  have mo : (multiplier _ (finiteMap ℚ g)).val w = (z w)^2 := by
    change (algebraMap ℚ (𝔸ᶠ[ℚ]) (multiplier ℚ g).val) w = _
    rw [scalar_multiplier g r sc,map_pow,pow_two,pow_two]
    rfl
  have nz : Valued.v ((multiplier _ (finiteMap ℚ g)).val w) ≠ 0 :=
    left_ne_zero_of_mul ((adelic_inv w _).trans_ne one_ne_zero)
  refine ⟨z w,fun h => nz (by rw [mo,h,zero_pow (by decide : (2:ℕ) ≠ 0),map_zero]),?_,?_⟩
  · change ((standard ℚ g).val.map (algebraMap ℚ (𝔸ᶠ[ℚ]))).map (evAt w) = _
    rw [sc]
    ext i j : 1
    by_cases e : i = j
    · subst j
      simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
      rfl
    · simp [e]
  · rw [modulus,mo,norm_pow]

theorem scales_center (v : Good p bad) (w : Prime) :
    Scales w (heckeElement ℚ p bad (v,0)) := by
  let z := localUniformizer ℚ v.val
  have nz : Valued.v (z.val w) ≠ 0 := left_ne_zero_of_mul ((adelic_inv w z).trans_ne one_ne_zero)
  refine ⟨z.val w,fun h => nz (by rw [h,map_zero]),?_,?_⟩
  · ext i j : 1
    by_cases h : i = j <;> simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,h,z]
    rfl
  · rw [modulus,pow_two,← norm_mul]
    simp only [heckeElement,Matrix.cons_val_zero,diagonalSimilitude_multiplier,pow_two]
    rfl

theorem reached_scale {w : Prime} {z : FiniteG} (sc : Scales w z) (b : FiniteG) (u : ℝ × ℝ) :
    Reached w (z*b) u ↔ Reached w b u := by
  obtain ⟨a,nz,mat,mo⟩ := sc
  have e : localMatrix w (z*b) = a • localMatrix w b := by
    rw [local_mul,mat,Matrix.smul_mul,Matrix.one_mul]
  have m (i j k l : Index) :
      minor2 (localMatrix w (z*b)) i j k l = a^2 * minor2 (localMatrix w b) i j k l := by
    rw [e]
    simp only [minor2,Matrix.smul_apply,smul_eq_mul]
    ring
  unfold Reached
  rw [m,norm_mul,norm_pow,e,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    modulus_mul,mo,mul_assoc,mul_assoc]
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
  exact and_congr (mul_right_inj' ne) (mul_right_inj' ne)

theorem stamp_scalar (z : FiniteG) (cent : z ∈ Subgroup.center FiniteG)
    (sc : ∀ w, Scales w z) (b : FiniteG) :
    stamp K p bad (z*b) = stamp K p bad b := by
  funext v
  ext u
  apply exists_congr
  intro l
  apply exists_congr
  intro r
  rw [← mul_assoc l.val z,Subgroup.mem_center_iff.mp cent,mul_assoc,mul_assoc,
    reached_scale (sc _),mul_assoc]

def topStamp (w : List (Label p bad)) :=
  stamp K p bad (w.map (heckeElement ℚ p bad)).prod

theorem contains_degree (w : List (Label p bad)) (v : Good p bad) :
    shape w v ∈ topStamp K w v := by
  refine ⟨1,1,?_⟩
  rw [Subgroup.coe_one,one_mul,mul_one]
  exact diagonal_hit v w

variable (compact : IsCompact (K : Set FiniteG)) (integral : K ≤ integralLevel)
include compact integral in
theorem degree_le_of_occurs (w w' : List (Label p bad))
    (a : History K (w'.map (heckeElement ℚ p bad)))
    (eq : stamp K p bad (endpoint K _ a) = topStamp K w) :
    shape w ≤ shape w' := by
  intro v
  have mem := contains_degree K w v
  rw [← eq] at mem
  obtain ⟨l,r,h₁,h₂⟩ := mem
  have safe := room_left ((integral l.property).1 (placeOf v))
    (compact_component K compact _ _ l.property) (mixed_room v K compact integral w' a r)
  rw [← mul_assoc] at safe
  apply (sizes_le v _ _).mp
  have pos := modulus_pos v (l.val * endpoint K _ a * r.val)
  exact ⟨le_of_mul_le_mul_left (h₁.symm.le.trans (safe.1 _ _)) pos,
    le_of_mul_le_mul_left (h₂.symm.le.trans (safe.2 _ _ _ _)) pos⟩

theorem top_occurs (w : List (Label p bad)) :
    ∃ a : History K (w.map (heckeElement ℚ p bad)),
      stamp K p bad (endpoint K _ a) = topStamp K w := by
  let u := w.map (heckeElement ℚ p bad)
  refine ⟨(feed K u 1).1,?_⟩
  have eq := feed_product K u 1
  rw [Subgroup.coe_one,one_mul] at eq
  unfold topStamp
  rw [eq,stamp_right K _ _ (feed K u 1).2.property]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


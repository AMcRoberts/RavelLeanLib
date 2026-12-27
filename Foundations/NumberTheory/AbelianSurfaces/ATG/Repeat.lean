import Foundations.NumberTheory.AbelianSurfaces.ATG.MarkedSurface
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (K : Subgroup FiniteG) [∀ a, Fintype (Sheets K a)]
    (compact : IsCompact (K : Set FiniteG)) (c : Label p bad → ℂ) (v : Good p bad)

open scoped RestrictedProduct
abbrev spinRow (m : ℕ) := row K (heckeElement ℚ p bad) (v,1) m

abbrev spinPath (m : ℕ) := path K (heckeElement ℚ p bad) (v,1) m

def middleCount (m : ℕ) :=
  (Finset.univ.filter (fun a : Fin (spinRow K v m).length =>
    mode K v (spinPath K v m a) = 2)).card

theorem spin_order : orderAt (placeOf v) (heckeElement ℚ p bad (v,1)) = -1 := by
  let w := placeOf v
  have e : (localUniformizer ℚ v.val).val w =
      algebraMap ℚ (w.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ (uniformizer ℚ v.val)) :=
    RestrictedProduct.mulSingle_eq_same (fun u : Prime => u.adicCompletionIntegers ℚ) _ _
  change WithZero.log (Valued.v ((localUniformizer ℚ v.val).val w)) = _
  rw [e,Places.val_global,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  unfold w placeOf
  rw [uniformizer_valuation,WithZero.log_exp]

include compact in
theorem path_data (m : ℕ) (a : Fin (spinRow K v m).length) :
    let b := spinPath K v m a
    scale ℚ b = scale ℚ (heckeElement ℚ p bad (v,1)) ^ m ∧
      orderAt (placeOf v) b = -(m:ℤ) ∧
      ∀ u : Good p bad, u ≠ v → mode K u b = 0 := by
  induction m with
  | zero =>
    have eq : spinPath K v 0 a = 1 := rfl
    have one : modulus (placeOf v) 1 = 1 := by rw [modulus,map_one]; exact norm_one
    simp only [eq,map_one,pow_zero,order_unit _ _ one,mode_identity,Nat.cast_zero,neg_zero,
      implies_true, and_self]
  | succ m ih =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (address (spinRow K v m)).surjective a
    obtain ⟨sc,ord,elsewhere⟩ := ih i
    let k := sheetRep K (heckeElement ℚ p bad) (v,1) j
    have step : spinPath K v (m+1) (address (spinRow K v m) (i,j)) =
        spinPath K v m i * (k.val * heckeElement ℚ p bad (v,1)) :=
      path_at K (heckeElement ℚ p bad) (v,1) m i j
    rw [step]
    refine ⟨?_,?_,?_⟩
    · rw [map_mul,sc,map_mul,scale_level K compact _ k.property,one_mul,pow_succ]
    · rw [order_mul,ord,order_mul,order_unit _ _ (compact_component K compact _ _ k.property),
        spin_order]; omega
    · intro u ne
      rw [mode_away K compact v u ne,elsewhere u ne]

include compact in
theorem path_amplitude (central : CentralData K c) (m : ℕ) (a : Fin (spinRow K v m).length) :
    amplitude K c (spinPath K v m a) =
      scale ℚ (heckeElement ℚ p bad (v,1)) ^ m *
        relative K c (v,mode K v (spinPath K v m a)) := by
  obtain ⟨sc,_,off⟩ := path_data K compact v m a
  rw [amplitude,sc,finprod_eq_single _ v]
  · rfl
  · intro u ne
    rw [factors,off u ne,relative_zero K c central]

include compact in
theorem even_sum (central : CentralData K c) (m : ℕ) (even : m % 2 = 0) :
    ∑ a, amplitude K c (spinPath K v m a) =
      scale ℚ (heckeElement ℚ p bad (v,1)) ^ m *
        ((sheetCount K (heckeElement ℚ p bad) (v,1) : ℂ)^m +
          (middleCount K v m : ℂ) * (relative K c (v,2) - 1)) := by
  have val (a : Fin (spinRow K v m).length) :
      relative K c (v,mode K v (spinPath K v m a)) =
        1 + if mode K v (spinPath K v m a) = 2 then relative K c (v,2) - 1 else 0 := by
    obtain ⟨_,ord,_⟩ := path_data K compact v m a
    have ne : orderAt (placeOf v) (spinPath K v m a) % 2 ≠ 1 := by omega
    simp only [mode,if_neg ne]
    split <;> simp [relative_zero K c central]
  simp only [path_amplitude K compact c v central,val,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    spinRow,row_length,Nat.cast_pow,mul_one,middleCount]

include compact in
theorem odd_sum (central : CentralData K c) (m : ℕ) (odd : m % 2 = 1) :
    ∑ a, amplitude K c (spinPath K v m a) =
      (countCharacter K (heckeElement ℚ p bad) (v,1))^m * relative K c (v,1) := by
  have val (a : Fin (spinRow K v m).length) : mode K v (spinPath K v m a) = 1 := by
    obtain ⟨_,ord,_⟩ := path_data K compact v m a
    rw [mode,if_pos (by omega)]
  simp only [path_amplitude K compact c v central,val,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,row_length,Nat.cast_pow,countCharacter,mul_pow,mul_assoc]

theorem count_relative (i : Label p bad) :
    countCharacter K (heckeElement ℚ p bad) i * relative K c i = c i := by
  have hn := sheet_nonzero K (heckeElement ℚ p bad i)
  have hs := scale_ne (heckeElement ℚ p bad i)
  rw [countCharacter,sheetCount,relative,part]
  field_simp

include compact in
/-- This specific assignment can match the third spin sum only at
the three indicated values. This says nothing against finer assignments. -/
theorem cube_test (central : CentralData K c) :
    let N := countCharacter K (heckeElement ℚ p bad) (v,1)
    (∑ a, amplitude K c (spinPath K v 3 a)) = c (v,1)^3 ↔
      c (v,1) = 0 ∨ c (v,1) = N ∨ c (v,1) = -N := by
  intro N
  rw [odd_sum K compact c v central 3 (by decide)]
  have id : N * relative K c (v,1) = c (v,1) := count_relative K c _
  change N^3 * relative K c (v,1) = _ ↔ _
  rw [show N^3 * relative K c (v,1) = N^2 * c (v,1) by rw [← id]; ring]
  have fact : N^2 * c (v,1) = c (v,1)^3 ↔
      c (v,1) * ((c (v,1) - N) * (c (v,1) + N)) = 0 := by
    constructor <;> intro eq <;> linear_combination -eq
  rw [fact,mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

include compact in
theorem square_test (central : CentralData K c) :
    let N := countCharacter K (heckeElement ℚ p bad) (v,1)
    (∑ a, amplitude K c (spinPath K v 2 a)) = c (v,1)^2 ↔
      c (v,1)^2 = N^2 +
        (middleCount K v 2 : ℂ) * (part K c (v,2) - scale ℚ (heckeElement ℚ p bad (v,2))) := by
  intro N
  rw [even_sum K compact c v central 2 (by decide),eq_comm]
  have sq : scale ℚ (heckeElement ℚ p bad (v,1)) ^ 2 =
      scale ℚ (heckeElement ℚ p bad (v,2)) := by
    rw [scale_hecke,scale_hecke]
    simp [inv_pow]
  have r : scale ℚ (heckeElement ℚ p bad (v,2)) * relative K c (v,2) = part K c (v,2) :=
    mul_div_cancel₀ _ (scale_ne _)
  unfold N countCharacter
  rw [mul_pow,sq,← r]
  ring_nf
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


import Foundations.NumberTheory.AbelianSurfaces.ATG.TiledSection
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

theorem uniformizer_small (v : Surface.Place ℚ) :
    ‖(localUniformizer ℚ v).val (placeSpectrum ℚ v)‖ < 1 := by
  let w := placeSpectrum ℚ v
  have e : (localUniformizer ℚ v).val w =
      algebraMap ℚ (w.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ (uniformizer ℚ v)) :=
    RestrictedProduct.mulSingle_eq_same (fun u : Prime => u.adicCompletionIntegers ℚ) _ _
  have value := local_value w (localUniformizer ℚ v)
  rw [weightAt,e,Places.val_global,valuation_of_algebraMap,uniformizer_valuation,
    WithZero.log_exp,_root_.zpow_neg_one] at value
  have real : ‖(localUniformizer ℚ v).val w‖ = (Surface.cardinal ℚ v : ℝ)⁻¹ := by
    rw [e]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_inv,Complex.ofReal_natCast,← value]
    rfl
  rw [show placeSpectrum ℚ v = w from rfl,real]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Surface.cardinal_gt_one ℚ v)

def probe (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) (a : FinitePart ℚ) :=
  ‖(standard _ (x⁻¹ * a)).val (.inl 0) (.inl 0) (placeSpectrum ℚ v.val)‖

theorem probe_continuous (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) :
    Continuous (probe x v) := by
  let w := placeSpectrum ℚ v.val
  have ev : Continuous (fun z : 𝔸ᶠ[ℚ] => z w) :=
    RestrictedProduct.continuous_eval (R := fun u : Prime => u.adicCompletion ℚ)
      (A := fun u => (u.adicCompletionIntegers ℚ : Set (u.adicCompletion ℚ))) (𝓕 := Filter.cofinite) w
  have cs : Continuous (fun a : FinitePart ℚ => (standard _ a).val) :=
    Units.continuous_val.comp continuous_subtype_val.fst
  exact (ev.comp ((cs.comp (continuous_const.mul continuous_id)).matrix_elem (.inl 0) (.inl 0))).norm

theorem probe_self (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) :
    probe x v x = 1 := by
  rw [probe,inv_mul_cancel,map_one,Units.val_one,Matrix.one_apply_eq]
  exact norm_one

theorem probe_central (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) (a : FinitePart ℚ) :
    probe x v (a * heckeElement ℚ p bad (v,0)) =
      probe x v a * ‖(localUniformizer ℚ v.val).val (placeSpectrum ℚ v.val)‖ := by
  rw [probe,← mul_assoc,map_mul,Units.val_mul]
  simp only [heckeElement,Matrix.cons_val_zero,diagonalSimilitude_matrix,Matrix.mul_diagonal]
  exact norm_mul _ _

theorem probe_middle (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) (a : FinitePart ℚ) :
    probe x v (a * heckeElement ℚ p bad (v,2)) = probe x v a := by
  rw [probe,← mul_assoc,map_mul,Units.val_mul]
  simp [heckeElement,diagonalSimilitude_matrix,probe]

variable (K : Subgroup (FinitePart ℚ)) (compact : IsCompact (K : Set (FinitePart ℚ)))

include compact in
theorem maximal_probe (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) :
    ∃ a : FinitePart ℚ, DoubleCoset.mk K K x = DoubleCoset.mk K K a ∧
      DoubleCoset.mk K K (x * heckeElement ℚ p bad (v,0)) ≠
        DoubleCoset.mk K K (a * heckeElement ℚ p bad (v,2)) := by
  have cc : IsCompact (DoubleCoset.doubleCoset x K K) :=
    (compact.mul isCompact_singleton).mul compact
  obtain ⟨a,ha,top⟩ := cc.exists_isMaxOn ⟨x,DoubleCoset.mem_doubleCoset_self K K x⟩
    (probe_continuous x v).continuousOn
  refine ⟨a,(DoubleCoset.eq K K _ _).mpr (DoubleCoset.mem_doubleCoset.mp ha),?_⟩
  intro eq
  obtain ⟨l,hl,r,hr,e⟩ := (DoubleCoset.eq K K _ _).mp eq
  have e' := congrArg (probe x v) e
  rw [probe_middle,← mul_assoc,mul_assoc (l*x),
    ← Subgroup.mem_center_iff.mp (central_commutes p bad v) r,← mul_assoc,probe_central] at e'
  have pos : 0 < probe x v a := zero_lt_one.trans_le ((probe_self x v).symm.le.trans
    (top (DoubleCoset.mem_doubleCoset_self K K x)))
  have le : probe x v (l*x*r) ≤ probe x v a :=
    top (DoubleCoset.mem_doubleCoset.mpr ⟨l,hl,r,hr,rfl⟩)
  exact (ne_of_lt ((mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right pos (uniformizer_small v.val)))) e'.symm

include compact in
/-- A middle sheet always leaves the central double coset. -/
theorem middle_escape (x : FinitePart ℚ) (v : Surface.Away ℚ p bad) :
    ∃ s : Sheets K (heckeElement ℚ p bad (v,2)),
      DoubleCoset.mk K K (x * stepAt K _ s) ≠
        DoubleCoset.mk K K (x * heckeElement ℚ p bad (v,0)) := by
  obtain ⟨a,same,ne⟩ := maximal_probe K compact x v
  obtain ⟨l,hl,r,hr,rfl⟩ := (DoubleCoset.eq K K _ _).mp same
  let y := heckeElement ℚ p bad (v,2)
  let s : Sheets K y := QuotientGroup.mk (⟨r,hr⟩ : K)
  have col : (QuotientGroup.mk (stepAt K y s) : FinitePart ℚ ⧸ K) =
      QuotientGroup.mk (r*y) := column_eq K y ⟨r,hr⟩
  have inside := QuotientGroup.eq.mp col
  refine ⟨s,fun eq => ne (eq.symm.trans ?_)⟩
  rw [DoubleCoset.eq]
  refine ⟨l,hl,_,inside,?_⟩
  change l*x*r*y = l*(x*stepAt K y s)*((stepAt K y s)⁻¹*(r*y))
  simp only [mul_assoc,mul_inv_cancel_left]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


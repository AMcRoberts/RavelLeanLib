import Foundations.Substitutions.Model.NativeCovariantReturn
import Foundations.Substitutions.Model.NativeOrderedDefect
import Foundations.Substitutions.Model.NativeCrossingDefect
import Foundations.Substitutions.Model.NativeMassMeasure
import Foundations.Substitutions.Model.NativeMassExistence

/-! # Native tile-field results

Apply the finite atomic measure construction to the actual eigenvalues
of the complete neutral packet. Repeated eigenvalues retain their multiplicity.
The measure here belongs to the finite packet.
-/

namespace Foundations.Substitutions.Model.NativeMass

open PisotSpec PisotSpec.Subst PisotMassGap MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- The empirical mass ledger has no support below the native gap and
assigns positive weight to the gap itself, for every primitive substitution on at least two letters
erasing no letter, with finitely many trap-free realized overlaps and lengths independent over `ℤ`. -/
theorem packet_counting_measure (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
    (lengths : σ.LengthVec β ℓ) (prim : σ.mat.IsPrimitive) (independent : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) (size : 2 ≤ n) :
    letI := nodeFintype finite
    letI := Classical.decEq (Node σ β ℓ)
    let C := packet one_le finite lengths
    letI : Nonempty C.NC := nc_nonempty one_le finite lengths (UnmatchedOverlap.exists_unmatched (lt_of_lt_of_le (by decide : 0 < 2) size) prim lengths
      (UnmatchedOverlap.irrational_of_independent size prim lengths independent))
    let e := (neutral_positive_semidefinite C.system.beta
      (fun i : C.NC => C.mass i.val) C.ncCountMatrix).isHermitian.eigenvalues
    let μ := NativeMassMeasure.atomic (fun i => e i / speedSquared C) (fun _ => 1)
    μ univ ≠ ⊤ ∧ μ (Iio (massGap C)) = 0 ∧ 0 < μ {massGap C} ∧ 0 < massGap C := by
  let := nodeFintype finite
  let := Classical.decEq (Node σ β ℓ)
  let C := packet one_le finite lengths
  let : Nonempty C.NC := nc_nonempty one_le finite lengths (UnmatchedOverlap.exists_unmatched (lt_of_lt_of_le (by decide : 0 < 2) size) prim lengths
      (UnmatchedOverlap.irrational_of_independent size prim lengths independent))
  let e := (neutral_positive_semidefinite C.system.beta
    (fun i : C.NC => C.mass i.val) C.ncCountMatrix).isHermitian.eigenvalues
  let m := fun i => e i / speedSquared C
  let weights := fun _ : C.NC => (1 : ℝ≥0∞)
  have sp := (speedSquared_pos_iff C).mpr (velocity_ne_zero one_le finite lengths prim independent size)
  have lo (i : C.NC) : C.neutralGroundEnergy ≤ e i :=
    Finset.inf'_le e (Finset.mem_univ i)
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have bottom : m j = massGap C := by
    have eq : e j = C.neutralGroundEnergy :=
      le_antisymm (Finset.le_inf' Finset.univ_nonempty e (fun i hi => least i hi)) (lo j)
    rw [show m j = e j / speedSquared C from rfl,eq,massGap]
  refine ⟨NativeMassMeasure.atomic_finite m weights (fun _ => ENNReal.one_ne_top),
    NativeMassMeasure.atomic_below_zero m weights (massGap C)
      (fun i => div_le_div_of_nonneg_right (lo i) sp.le),?_,
    div_pos (ground_energy_pos one_le finite lengths noTrap) sp⟩
  have h := NativeMassMeasure.atomic_at_least_weight m weights j
  rw [bottom] at h
  exact (show 0 < weights j from zero_lt_one).trans_le h

end Foundations.Substitutions.Model.NativeMass

#print axioms Foundations.Substitutions.Model.NativeMass.packet_counting_measure

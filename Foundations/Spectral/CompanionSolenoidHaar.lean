import Foundations.Spectral.CompanionSolenoidFourier

/-! The canonical invariant measure on the actual companion-solenoid target.
This supplies a measure, not an assumed Parry configuration conjugacy. -/
namespace Foundations.Spectral.CompanionSolenoid
open Foundations Topology MeasureTheory TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def bondedSubgroup (A : Matrix (Fin n) (Fin n) ℤ) : AddSubgroup (ℕ → Torus n) where
  carrier := Bonded A
  zero_mem' := by intro k; funext i; simp [torusEnd]
  add_mem' := by
    intro x y hx hy k
    change torusEnd A (x (k+1)+y (k+1)) = x k+y k
    rw [torusEnd_add,hx k,hy k]
  neg_mem' := by
    intro x hx k
    change torusEnd A (-(x (k+1))) = -(x k)
    have hn : torusEnd A (-(x (k+1))) = -(torusEnd A (x (k+1))) := by
      funext i
      simp [torusEnd]
    rw [hn,hx k]

def groupModelEquiv (A : Matrix (Fin n) (Fin n) ℤ) : Solenoid A ≃ bondedSubgroup A :=
  modelEquiv A

instance solenoidAddCommGroup (A : Matrix (Fin n) (Fin n) ℤ) : AddCommGroup (Solenoid A) :=
  (groupModelEquiv A).addCommGroup

theorem coord_add (A : Matrix (Fin n) (Fin n) ℤ) (x y : Solenoid A) :
    (x+y).coord = x.coord+y.coord := rfl
theorem coord_neg (A : Matrix (Fin n) (Fin n) ℤ) (x : Solenoid A) :
    (-x).coord = -x.coord := rfl

theorem all_coords_continuous (A : Matrix (Fin n) (Fin n) ℤ) :
    Continuous (fun x : Solenoid A => x.coord) :=
  continuous_subtype_val.comp (modelHomeomorph A).continuous_toFun

instance solenoidTopologicalAddGroup (A : Matrix (Fin n) (Fin n) ℤ) :
    IsTopologicalAddGroup (Solenoid A) where
  continuous_add := by
    apply continuous_induced_rng.mpr
    apply Continuous.subtype_mk
    exact ((all_coords_continuous A).comp continuous_fst).add
      ((all_coords_continuous A).comp continuous_snd)
  continuous_neg := by
    apply continuous_induced_rng.mpr
    apply Continuous.subtype_mk
    exact (all_coords_continuous A).neg

noncomputable def wholePositiveCompact (A : Matrix (Fin n) (Fin n) ℤ) :
    PositiveCompacts (Solenoid A) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

noncomputable def haar (A : Matrix (Fin n) (Fin n) ℤ) : Measure (Solenoid A) :=
  Measure.addHaarMeasure (wholePositiveCompact A)

instance haar_probability (A : Matrix (Fin n) (Fin n) ℤ) : IsProbabilityMeasure (haar A) := by
  constructor
  exact Measure.addHaarMeasure_self (K₀ := wholePositiveCompact A)

instance haar_regular (A : Matrix (Fin n) (Fin n) ℤ) : (haar A).Regular :=
  inferInstanceAs ((Measure.addHaarMeasure (wholePositiveCompact A)).Regular)

instance haar_leftInvariant (A : Matrix (Fin n) (Fin n) ℤ) : (haar A).IsAddLeftInvariant :=
  inferInstanceAs ((Measure.addHaarMeasure (wholePositiveCompact A)).IsAddLeftInvariant)

theorem shift_eq_add (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) (t : ℝ)
    (x : Solenoid A) : shift A D t x = x + shift A D t 0 := by
  apply NaturalExtension.ext_coord
  intro k
  funext i
  change x.coord k i + _ = x.coord k i + ((0 : Torus n) i + _)
  simp

theorem shift_measurePreserving (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (t : ℝ) : MeasurePreserving (shift A D t) (haar A) (haar A) := by
  rw [show shift A D t = (fun x => x+shift A D t 0) from funext (shift_eq_add A D t)]
  exact measurePreserving_add_right (haar A) _

end Foundations.Spectral.CompanionSolenoid

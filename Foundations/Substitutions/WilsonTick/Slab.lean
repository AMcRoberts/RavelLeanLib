import Foundations.Substitutions.WilsonTick.Tick

/-! Euclidean time slabs of the Wilson lattice of the definition.

The time of a site is its last coordinate. The face at a site lies in the slab of that site's time.
The Wilson energy is the sum of the slab energies, and the energy of slab `t` depends only on the
links that start at time `t` and the space links that start at time `t+1`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- The time of a site. -/
def timeOf (x : Site l) : ZMod l.val := x timeAxis

/-- The energy of one face. -/
def faceEnergy (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)

/-- The energy of the faces at time `t`. -/
def slabEnergy (U : Configuration g l) (t : ZMod l.val) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => timeOf p.1 = t), faceEnergy U p

/-- The Wilson energy is the sum of the slab energies. -/
theorem energy_slabs (U : Configuration g l) : wilsonEnergy U = ∑ t : ZMod l.val, slabEnergy U t :=
  (Finset.sum_fiberwise Finset.univ (fun p : Site l × Directions => timeOf p.1) (faceEnergy U)).symm

/-- The links of slab `t`: all links starting at time `t`, and the space links starting at time `t+1`. -/
def InSlab (t : ZMod l.val) (e : Link l) : Prop := timeOf e.1 = t ∨ (timeOf e.1 = t + 1 ∧ e.2 ≠ timeAxis)

theorem single_time (i : Axis) : (Pi.single i (1 : ZMod l.val) : Site l) timeAxis = if i = timeAxis then 1 else 0 := by
  by_cases h : i = timeAxis
  · subst h; simp
  · rw [if_neg h,Pi.single_eq_of_ne' h]

theorem lt_not_time {i j : Axis} (h : i < j) : i ≠ timeAxis := by
  intro e
  rw [e] at h
  exact absurd h (not_lt.mpr (Fin.le_last j))

/-- A face sees only the links of its slab. -/
theorem face_links (p : Site l × Directions) (U V : Configuration g l)
    (agree : ∀ e, InSlab (timeOf p.1) e → U e = V e) : faceEnergy U p = faceEnergy V p := by
  obtain ⟨x,⟨⟨i,j⟩,ij⟩⟩ := p
  have ni : i ≠ timeAxis := lt_not_time ij
  have a : U (x,i) = V (x,i) := agree _ (Or.inl rfl)
  have d : U (x,j) = V (x,j) := agree _ (Or.inl rfl)
  have b : U (x + Pi.single i 1,j) = V (x + Pi.single i 1,j) := by
    refine agree _ (Or.inl ?_)
    simp only [timeOf,Pi.add_apply,single_time,if_neg ni,add_zero]
  have c : U (x + Pi.single j 1,i) = V (x + Pi.single j 1,i) := by
    by_cases hj : j = timeAxis
    · refine agree _ (Or.inr ⟨?_,ni⟩)
      simp only [timeOf,Pi.add_apply,single_time,if_pos hj]
    · refine agree _ (Or.inl ?_)
      simp only [timeOf,Pi.add_apply,single_time,if_neg hj,add_zero]
  simp only [faceEnergy,plaquette,a,b,c,d]

/-- The energy of slab `t` depends only on the links of slab `t`. -/
theorem slab_local (t : ZMod l.val) (U V : Configuration g l) (agree : ∀ e, InSlab t e → U e = V e) :
    slabEnergy U t = slabEnergy V t := by
  refine Finset.sum_congr rfl fun p hp => face_links p U V ?_
  rw [(Finset.mem_filter.mp hp).2]
  exact agree

/-- The Wilson weight is the product of the slab weights. -/
theorem weight_slabs (β : ℝ) (U : Configuration g l) :
    Real.exp (-β * wilsonEnergy U) = ∏ t : ZMod l.val, Real.exp (-β * slabEnergy U t) := by
  rw [energy_slabs,Finset.mul_sum,Real.exp_sum]

end

end Foundations.Substitutions.WilsonTick

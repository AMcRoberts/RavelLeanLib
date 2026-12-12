import Foundations.Substitutions.WilsonTick.Slab
import Foundations.Substitutions.WilsonTick.Compact

/-! Time reflection of the Wilson lattice of the definition.

Time `t` goes to `-t`. Space links are carried along; a time link is carried to the reversed link.
Each face of the reflected configuration has the energy of the reflected face, and the Wilson energy
is the energy of the upper h plus the energy of the upper h of the reflection, the faces in the
two fixed planes counted half in each. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- One step forward in time. -/
abbrev tstep (l : ℕ+) : Site l := Pi.single timeAxis 1

/-- Reflect the time of a site. -/
def refl (x : Site l) : Site l := Function.update x timeAxis (-(x timeAxis))

theorem refl_refl (x : Site l) : refl (refl x) = x := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [refl]
  · simp [refl,Function.update_of_ne h]

theorem refl_time (x : Site l) : timeOf (refl x) = -timeOf x := by simp [refl,timeOf]

theorem refl_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) : refl (x + Pi.single i 1) = refl x + Pi.single i 1 := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [refl,Pi.single_eq_of_ne' hi]
  · simp [refl,Function.update_of_ne h]

theorem refl_up (x : Site l) : refl (x + tstep l) = refl x - tstep l := by
  funext a
  by_cases h : a = timeAxis
  · subst h; simp [refl,tstep]; ring
  · simp [refl,Function.update_of_ne h,tstep,Pi.single_eq_of_ne h]

/-- Reflect a configuration. -/
def reflect (U : Configuration g l) : Configuration g l := fun e =>
  if e.2 = timeAxis then (U (refl e.1 - tstep l,timeAxis))⁻¹ else U (refl e.1,e.2)

theorem reflect_reflect (U : Configuration g l) : reflect (reflect U) = U := by
  funext ⟨x,i⟩
  by_cases h : i = timeAxis
  · subst h
    have q : refl (refl x - tstep l) = x + tstep l := by rw [← refl_up,refl_refl]
    simp only [reflect,if_true]
    rw [q,add_sub_cancel_right,inv_inv]
  · simp only [reflect,if_neg h,refl_refl]

/-- Reflect a face. -/
def reflFace (p : Site l × Directions) : Site l × Directions :=
  if p.2.val.2 = timeAxis then (refl p.1 - tstep l,p.2) else (refl p.1,p.2)

theorem trace_conj (v u : g.image) : (Matrix.trace (mat (v*u*v⁻¹))).re = (Matrix.trace (mat u)).re := by
  rw [mat_mul,mat_mul,Matrix.trace_mul_cycle,mat_inv_mul,Matrix.one_mul]

theorem trace_inv (u : g.image) : (Matrix.trace (mat u⁻¹)).re = (Matrix.trace (mat u)).re := by
  rw [mat_inv,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]

/-- Each face of the reflection has the energy of the reflected face. -/
theorem face_reflect (U : Configuration g l) (p : Site l × Directions) : faceEnergy (reflect U) p = faceEnergy U (reflFace p) := by
  obtain ⟨x,⟨⟨i,j⟩,ij⟩⟩ := p
  have ni : i ≠ timeAxis := lt_not_time ij
  simp only [faceEnergy,reflFace]
  by_cases hj : j = timeAxis
  · subst hj
    simp only [if_true]
    set y := refl x - tstep l
    have hx : refl x = y + tstep l := by simp [y]
    have a : reflect U (x,i) = U (y + tstep l,i) := by simp [reflect,ni,hx]
    have b : reflect U (x + Pi.single i 1,timeAxis) = (U (y + Pi.single i 1,timeAxis))⁻¹ := by
      simp only [reflect,if_true,refl_space x ni,hx]
      congr 3; abel
    have c : reflect U (x + tstep l,i) = U (y,i) := by simp [reflect,ni,refl_up,y]
    have d : reflect U (x,timeAxis) = (U (y,timeAxis))⁻¹ := by simp [reflect,y]
    have key : plaquette (reflect U) x i timeAxis =
        (U (y,timeAxis))⁻¹ * (plaquette U y i timeAxis)⁻¹ * ((U (y,timeAxis))⁻¹)⁻¹ := by
      rw [plaquette,plaquette,a,b,c,d]
      have : y + Pi.single timeAxis 1 = y + tstep l := rfl
      rw [this]
      group
    have e := trace_conj (U (y,timeAxis))⁻¹ (plaquette U y i timeAxis)⁻¹
    rw [trace_inv] at e
    simp only [mat] at e
    rw [key,e]
  · simp only [if_neg hj]
    have nj : j ≠ timeAxis := hj
    have a : ∀ k : Axis, k ≠ timeAxis → ∀ z : Site l, reflect U (z,k) = U (refl z,k) := fun k hk z => by simp [reflect,hk]
    rw [plaquette,plaquette,a i ni,a j nj,a i ni,a j nj,refl_space x ni,refl_space x nj]

theorem reflFace_reflFace (p : Site l × Directions) : reflFace (reflFace p) = p := by
  obtain ⟨x,d⟩ := p
  by_cases h : d.val.2 = timeAxis
  · simp only [reflFace,if_pos h]
    have q : refl (refl x - tstep l) = x + tstep l := by rw [← refl_up,refl_refl]
    rw [q,add_sub_cancel_right]
  · simp only [reflFace,if_neg h,refl_refl]

/-- Reflecting faces, as a bijection. -/
def reflFaceEquiv : Equiv.Perm (Site l × Directions) := ⟨reflFace,reflFace,reflFace_reflFace,reflFace_reflFace⟩

/-- The share of a face in the upper h, for time length `2h`. -/
def share (h : ℕ) (p : Site l × Directions) : ℝ :=
  if p.2.val.2 = timeAxis then (if (timeOf p.1).val < h then 1 else 0)
  else (if (timeOf p.1).val = 0 ∨ (timeOf p.1).val = h then 1/2 else if (timeOf p.1).val < h then 1 else 0)

/-- The energy of the upper h. -/
def upper (h : ℕ) (U : Configuration g l) : ℝ := ∑ p, share h p * faceEnergy U p

variable {h : ℕ} (half : (l : ℕ) = 2 * h)
include half

theorem val_lt (x : Site l) : (timeOf x).val < 2 * h := half ▸ ZMod.val_lt _

theorem val_neg_time (x : Site l) : (timeOf (refl x)).val = if (timeOf x).val = 0 then 0 else 2*h - (timeOf x).val := by
  rw [refl_time]
  have : NeZero (l : ℕ) := ⟨l.ne_zero⟩
  by_cases z : (timeOf x).val = 0
  · rw [if_pos z,(ZMod.val_eq_zero _).mp z,neg_zero,ZMod.val_zero]
  · rw [if_neg z,ZMod.neg_val,if_neg (fun q => z (by rw [q,ZMod.val_zero]))]
    omega

theorem val_back_time (x : Site l) : (timeOf (refl x - tstep l)).val = 2*h - 1 - (timeOf x).val := by
  have lt := val_lt half x
  have : NeZero (l : ℕ) := ⟨l.ne_zero⟩
  have e : timeOf (refl x - tstep l) = ((2*h - 1 - (timeOf x).val : ℕ) : ZMod l.val) := by
    have t : timeOf (refl x - tstep l) = -timeOf x - 1 := by
      simp [timeOf,refl,tstep]
    rw [t,Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_val,ZMod.cast_id',id]
    have z : ((2*h : ℕ) : ZMod l.val) = 0 := by rw [← half]; exact ZMod.natCast_self _
    push_cast at z ⊢
    rw [z]; ring
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem share_add (p : Site l × Directions) : share h p + share h (reflFace p) = 1 := by
  obtain ⟨x,d⟩ := p
  have lt := val_lt half x
  by_cases t : d.val.2 = timeAxis
  · have v := val_back_time half x
    simp only [share,reflFace,if_pos t,v]
    have lp := l.pos
    split_ifs <;> (try norm_num) <;> omega
  · have v := val_neg_time half x
    simp only [share,reflFace,if_neg t,v]
    have lp := l.pos
    split_ifs <;> (try norm_num) <;> omega

/-- The Wilson energy is the energy of the upper h plus that of the upper h of the reflection. -/
theorem energy_split (U : Configuration g l) : wilsonEnergy U = upper h U + upper h (reflect U) := by
  have r : upper h (reflect U) = ∑ p, share h (reflFace p) * faceEnergy U p := by
    rw [upper]
    simp only [face_reflect]
    exact Fintype.sum_equiv reflFaceEquiv _ _ fun q => by simp [reflFaceEquiv,reflFace_reflFace]
  rw [r,upper,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← add_mul,share_add half,one_mul]
  rfl

end

end Foundations.Substitutions.WilsonTick

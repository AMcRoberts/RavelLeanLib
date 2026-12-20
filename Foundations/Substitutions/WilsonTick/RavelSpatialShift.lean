import Foundations.Substitutions.WilsonTick.RavelSpatialHilbert

/-! # Time translation of the joint spatial sector -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace NNReal
noncomputable section
variable {α : Type*}

def later (t : ℝ≥0) (i : SpaceTimeIndex α) : SpaceTimeIndex α :=
  (i.1,⟨i.2.val + t,add_pos_of_pos_of_nonneg i.2.property t.property⟩)

namespace TraceGram
variable (K : TraceGram α)

theorem pre_induction {P : K.Pre → Prop} (x : K.Pre) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (atom : ∀ i (z : ℂ), P (z • K.atom i)) : P x := by
  let Q := fun f : SpaceTimeIndex α →₀ ℂ => P f
  change Q (K.coeff x)
  induction K.coeff x using Finsupp.induction_linear with
  | zero => exact zero
  | add f g a b => exact add f g a b
  | single i z =>
    have h := atom i z
    change Q (z • Finsupp.single i (1:ℂ)) at h
    simpa only [Finsupp.smul_single,smul_eq_mul,mul_one] using h

def shift (t : ℝ≥0) : K.Pre →ₗ[ℂ] K.Pre :=
  Finsupp.lmapDomain ℂ ℂ (later t)

theorem shift_atom (t : ℝ≥0) (i : SpaceTimeIndex α) :
    K.shift t (K.atom i) = K.atom (later t i) := by
  change Finsupp.mapDomain (later t) (Finsupp.single i (1:ℂ)) = _
  exact Finsupp.mapDomain_single

theorem atom_inner (i j : SpaceTimeIndex α) :
    ⟪K.atom i,K.atom j⟫_ℂ = (K.entry i j : ℂ) := by
  change K.pairing (K.atom i) (K.atom j) = _
  simp [pairing,coeff,atom]

structure TimeLaw : Prop where
  symmetric : ∀ (t : ℝ≥0) i j, K.entry (later t i) j = K.entry i (later t j)
  decreasing : ∀ (t : ℝ≥0) i, K.entry (later t i) (later t i) ≤ K.entry i i

variable {K} (L : K.TimeLaw)
include L

theorem TimeLaw.symm (t : ℝ≥0) (x y : K.Pre) :
    ⟪K.shift t x,y⟫_ℂ = ⟪x,K.shift t y⟫_ℂ := by
  induction x using K.pre_induction with
  | zero => simp
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]
  | atom i z =>
    rw [map_smul,inner_smul_left,inner_smul_left]
    congr 1
    induction y using K.pre_induction with
    | zero => simp
    | add x y a b => rw [map_add,inner_add_right,inner_add_right,a,b]
    | atom j w =>
      rw [map_smul,inner_smul_right,inner_smul_right,shift_atom,shift_atom,
        atom_inner,atom_inner,L.symmetric]

theorem TimeLaw.bounded (t : ℝ≥0) (x : K.Pre) :
    ∃ C, ∀ n : ℕ, ‖((K.shift t)^n) x‖ ≤ C := by
  induction x using K.pre_induction with
  | zero => exact ⟨0,fun _ => by simp⟩
  | add x y a b =>
    obtain ⟨A,a⟩ := a
    obtain ⟨B,b⟩ := b
    refine ⟨A+B,fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (a n) (b n))
  | atom i z =>
    have bound (n : ℕ) (j : SpaceTimeIndex α) :
        ‖((K.shift t)^n) (K.atom j)‖ ≤ ‖K.atom j‖ := by
      induction n generalizing j with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,Module.End.mul_apply,shift_atom]
        apply (ih (later t j)).trans
        have le : ‖K.atom (later t j)‖^2 ≤ ‖K.atom j‖^2 := by
          rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,atom_inner,atom_inner]
          exact L.decreasing t j
        exact le_of_sq_le_sq le (norm_nonneg _)
    refine ⟨‖z‖ * ‖K.atom i‖,fun n => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (bound n i) (norm_nonneg _)

theorem TimeLaw.contraction (t : ℝ≥0) (x : K.Pre) : ‖K.shift t x‖ ≤ ‖x‖ := by
  obtain ⟨C,bd⟩ := L.bounded t x
  let T := K.shift t
  let b := fun n : ℕ => ‖(T^n) x‖
  have step (n : ℕ) : b (n+1)^2 ≤ b n * b (n+2) := by
    let y := (T^n) x
    have eq : (T^(n+1)) x = T y := by rw [pow_succ',Module.End.mul_apply]
    have eq' : (T^(n+2)) x = T (T y) := by
      rw [show n+2 = n+1+1 by omega,pow_succ',Module.End.mul_apply,eq]
    simp only [b,eq,eq']
    rw [@norm_sq_eq_re_inner ℂ,L.symm t y (T y)]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  simpa [b,T] using logconvex_bounded_le b (fun _ => norm_nonneg _) step C bd

end TraceGram

variable {g : GaugeGroup} {slope : ℝ}
  {D : SiteSchedule g slope α} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ}
  {G : α × α → ℝ → ℝ}

theorem SpatialFamily.timeLaw (L : SpatialFamily D m o F G) (hs : 0 < slope) :
    (L.gram hs).TimeLaw where
  symmetric t i j := by
    change G _ (i.2.val + t + j.2.val) = G _ (i.2.val + (j.2.val + t))
    rw [add_right_comm,add_assoc]
    rfl
  decreasing t i := by
    have e : i.2.val+i.2.val ≤ i.2.val+t+(i.2.val+t) := by linarith [t.property]
    have a := (L.packet_order (fun _ : Unit => i.1) (fun _ => 1) hs
      (add_pos i.2.property i.2.property) e).2
    simpa [packetValue,SpatialFamily.gram,later] using a

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.TraceGram.TimeLaw.contraction
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.timeLaw

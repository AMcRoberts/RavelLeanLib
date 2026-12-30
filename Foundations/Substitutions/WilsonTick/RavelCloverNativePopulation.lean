import Foundations.Substitutions.WilsonTick.RavelCloverNativeCells
import Foundations.Substitutions.WilsonTick.RavelCloverPair

/-! A single finite population evaluates the UV scale and every signed word.
The original trace labels carry their separate, volume-independent coefficient Z.
The native clover labels obtain their coefficient from this population. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open YangMills MeasureTheory
noncomputable section

def labels (c : ℝ) : Fin 2 → (RavelTraceToken ⊕ ℂ) ⊕ ℂ := fun _ => .inr c

structure FiniteRow (g : GaugeGroup) (s : ℝ) (N p n : ℕ) where
  prior : stdSimplex ℝ (Fin n)
  field : Fin n → Configuration g (ravelLattice g s N p)

namespace FiniteRow
variable {g : GaugeGroup} {s : ℝ} {N p n : ℕ} (R : FiniteRow g s N p n)

def charge (b : Fin n) :=
  R.prior.val b * Real.exp (-(ravelWilsonFamily g s).beta N p * wilsonEnergy (R.field b))

def partition := ∑ b, R.charge b
def mass (b : Fin n) := R.charge b / R.partition
def center := ∑ b, R.mass b * cloverEnergy 0 (R.field b)

def pair (i : ℕ) := ∑ b, R.mass b *
  ((cloverEnergy 0 (R.field b) - R.center) *
   (cloverEnergy (tsite (ravelLattice g s N p) i) (R.field b) - R.center))

def amplitude := (Real.sqrt (UVCells.peak N R.pair))⁻¹

def insert (Z : ℝ) (v : (RavelTraceToken ⊕ ℂ) ⊕ ℂ)
    (x : Site (ravelLattice g s N p)) (b : Fin n) : ℂ :=
  match v with
  | .inl (.inl (.plaquette c)) => ∑ dir, c dir * plaqTrace dir x (R.field b)
  | .inl (.inl (.zeroInDegree _)) => 0
  | .inl (.inl (.trace c)) => c * ((Z * (symE x (R.field b) - R.center) : ℝ) : ℂ)
  | .inl (.inr c) => c * ((Z * (cloverEnergy x (R.field b) - R.center) : ℝ) : ℂ)
  | .inr c => c * ((R.amplitude * (cloverEnergy x (R.field b) - R.center) : ℝ) : ℂ)

def word (Z : ℝ) {d : ℕ} (v : Fin d → (RavelTraceToken ⊕ ℂ) ⊕ ℂ)
    (x : Fin d → Site (ravelLattice g s N p)) :=
  ∑ b, (R.mass b : ℂ) * ∏ i, R.insert Z (v i) (x i) b

/-- Only the two original trace tags carry the external normalization. -/
def original (Z : ℝ) : (RavelTraceToken ⊕ ℂ) ⊕ ℂ → ℂ
  | .inl (.inl (.trace _)) | .inl (.inr _) => (Z : ℂ)
  | _ => 1

theorem factor_word (Z : ℝ) {d : ℕ} (v : Fin d → (RavelTraceToken ⊕ ℂ) ⊕ ℂ)
    (x : Fin d → Site (ravelLattice g s N p)) :
    R.word Z v x = (∏ i, original Z (v i)) * R.word 1 v x := by
  have tag (a : (RavelTraceToken ⊕ ℂ) ⊕ ℂ) y b :
      R.insert Z a y b = original Z a * R.insert 1 a y b := by
    rcases a with ((c | c) | c)
    · cases c <;> simp only [insert,original,one_mul,Complex.ofReal_mul]
      exact mul_left_comm _ _ _
    · simp only [insert,original,one_mul,Complex.ofReal_mul]
      exact mul_left_comm _ _ _
    · exact (one_mul _).symm
  rw [word,word,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [tag,Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

theorem partition_pos : 0 < R.partition := by
  have one : 0 < ∑ b, R.prior.val b := R.prior.property.2.symm ▸ zero_lt_one
  obtain ⟨b,_,hb⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => R.prior.property.1 i)).mp one
  exact Finset.sum_pos' (fun i _ => mul_nonneg (R.prior.property.1 i) (Real.exp_pos _).le)
    ⟨b,Finset.mem_univ _,mul_pos hb (Real.exp_pos _)⟩

theorem normalized : ∑ b, R.mass b = 1 := by
  unfold mass
  rw [← Finset.sum_div]
  exact div_self R.partition_pos.ne'

theorem centered : ∑ b, R.mass b * (cloverEnergy 0 (R.field b) - R.center) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, normalized, one_mul]
  exact sub_self _

/-- No nonvanishing denominator or restriction to positive grids. -/
theorem axial (Z c : ℝ) (i : ℕ) :
    R.word Z (labels c) ![tsite (ravelLattice g s N p) i,0] =
      ((c^2 * (R.amplitude^2 * R.pair i) : ℝ) : ℂ) := by
  rw [word,pair,Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two,labels,insert,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- The UV marker is evaluated on the very same signed two-letter word.
On a positive grid some finite slot attains one, including truncated cells. -/
theorem saturation (Z : ℝ) :
    let mark := fun j => zoomWeight (UVCells.mark N R.pair j) *
      (R.word Z (labels 1) ![tsite (ravelLattice g s N p) (2*j+1),0]).re
    (0 < UVCells.peak N R.pair ∧ IsGreatest (mark '' (↑(UVCells.slots N) : Set ℕ)) 1) ∨
      (R.amplitude = 0 ∧ ∀ i, R.word Z (labels 1) ![tsite (ravelLattice g s N p) i,0] = 0) := by
  intro mark
  rcases UVCells.saturation N R.pair with ⟨pos,top⟩ | ⟨zero,_⟩
  · have eq : mark = UVCells.normalized N R.pair := by
      funext j
      unfold mark
      rw [axial,Complex.ofReal_re,one_pow,one_mul,mul_left_comm]
      rfl
    exact Or.inl ⟨pos,eq.symm ▸ top⟩
  · have z : R.amplitude = 0 := by
      rw [amplitude,Real.sqrt_eq_zero_of_nonpos zero,inv_zero]
    refine Or.inr ⟨z,fun i => ?_⟩
    rw [axial,z,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,Complex.ofReal_zero]

end FiniteRow
end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.FiniteRow.saturation

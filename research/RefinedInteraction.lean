import research.LocalInteraction
import Foundations.Substitutions.Dynamics.CoreTheorems

/-! A Hamiltonian from the ordered intervals of the paired observer.
The degrees of freedom are the handoff values, including both endpoints.
The energy law integrates the squared rate along each linear segment.
No endpoint is identified with another occurrence of the same label. -/
namespace NativePisotInterface.Singular.JointSpectral.Observer
open PisotSpec PisotSpec.Subst StaggeredReturnFamily
open Foundations.Substitutions.YangMills Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Matrix Filter
open scoped Classical ENNReal Topology
noncomputable section

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (k : ℕ)

abbrev slots := (population σ β ℓ R.root k).length
abbrev Nodes := Fin (slots R k + 1)
abbrev Steps := Fin (slots R k)
local notation "N" => Nodes R k
local notation "J" => Steps R k

def boundary (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℝ :=
  fun i j => (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

theorem boundary_apply {m : ℕ} (f : Fin (m+1) → ℝ) (i : Fin m) :
    (boundary m *ᵥ f) i = f i.succ - f i.castSucc := by
  simp only [mulVec,dotProduct,boundary,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def clockRate {m : ℕ} (t : Fin m → ℝ) :=
  Matrix.diagonal (fun i => (Real.sqrt (t i))⁻¹) * boundary m

def clockGram {m : ℕ} (t : Fin m → ℝ) := (clockRate t)ᴴ * clockRate t

theorem clock_energy {m : ℕ} (t : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ t i)
    (f : Fin (m+1) → ℝ) :
    f ⬝ᵥ (clockGram t *ᵥ f) = ∑ i, (f i.succ - f i.castSucc)^2 / t i := by
  rw [clockGram,Matrix.conjTranspose_eq_transpose_of_trivial,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clockRate,← mulVec_mulVec,Matrix.mulVec_diagonal,boundary_apply,← sq,mul_pow,
    inv_pow,Real.sq_sqrt (nonneg i),div_eq_mul_inv,mul_comm]

theorem clock_kernel {m : ℕ} (t : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ t i)
    (f : Fin (m+1) → ℝ) (compatible : ∀ i : Fin m, t i = 0 → f i.succ = f i.castSucc) :
    clockGram t *ᵥ f = 0 ↔ ∀ j, f j = f 0 := by
  constructor
  · intro zero
    have e := clock_energy t nonneg f
    rw [zero,dotProduct_zero] at e
    have edge (i : Fin m) : f i.succ = f i.castSucc := by
      have z := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun j : Fin m => (f j.succ - f j.castSucc)^2 / t j)
        (fun j _ => div_nonneg (sq_nonneg _) (nonneg j))).mp e.symm i
          (Finset.mem_univ i)
      rcases div_eq_zero_iff.mp z with flat|instant
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp flat)
      · exact compatible i instant
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (edge i).trans ih
  · intro same
    have e : boundary m *ᵥ f = 0 := by
      funext i
      rw [boundary_apply,same i.succ,same i.castSucc,sub_self]
      rfl
    rw [clockGram,← mulVec_mulVec,clockRate,← mulVec_mulVec,e,mulVec_zero,mulVec_zero]

def rateMatrix : Matrix J N ℝ := clockRate (lag R k)

def hamiltonian : Matrix N N ℝ := (rateMatrix R k)ᴴ * rateMatrix R k

theorem hamiltonian_psd : (hamiltonian R k).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

def clockPosition : Matrix N N ℝ :=
  Matrix.diagonal (fun i : N => elapsed R k i.val)

def interaction : Matrix N N ℝ :=
  hamiltonian R k * clockPosition R k - clockPosition R k * hamiltonian R k

def energyForm (f : N → ℝ) : ℝ :=
  ∑ i : J, (f i.succ - f i.castSucc)^2 / lag R k i

variable (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)

include len ex tr in
theorem energy_exact (f : N → ℝ) :
    f ⬝ᵥ (hamiltonian R k *ᵥ f) = energyForm R k f := by
  exact clock_energy (lag R k) (fun i => (lag_pos R len ex tr k i).le) f

theorem constant_ground : hamiltonian R k *ᵥ (fun _ => 1) = 0 := by
  have e : boundary (slots R k) *ᵥ (fun _ => 1) = 0 := by
    funext i
    rw [boundary_apply,sub_self]
    rfl
  rw [hamiltonian,← mulVec_mulVec,rateMatrix,clockRate,← mulVec_mulVec,e,mulVec_zero,mulVec_zero]

include len ex tr in
theorem ground_only (f : N → ℝ) :
    hamiltonian R k *ᵥ f = 0 ↔ ∀ j, f j = f 0 := by
  exact clock_kernel (lag R k) (fun i => (lag_pos R len ex tr k i).le) f
    (fun i e => False.elim ((lag_pos R len ex tr k i).ne' e))

def affine (a b : ℝ) (j : N) := a + b * elapsed R k j.val

include len ex tr in
theorem affine_energy (a b : ℝ) :
    energyForm R k (affine R k a b) = b^2 * ovLen ℓ R.root := by
  rw [← clock_total R len ex tr k,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [affine,affine,add_sub_add_left_eq_sub,← mul_sub]
  change (b * lag R k j)^2 / lag R k j = _
  rw [mul_pow,pow_two (lag R k j),← mul_assoc,mul_div_cancel_right₀ _
    (lag_pos R len ex tr k j).ne']


def pulse {m : ℕ} (e : Fin m) (i j : Fin (m+1)) : ℝ :=
  (if i = e.succ then if j = e.castSucc then 1 else 0 else 0) -
  (if i = e.castSucc then if j = e.succ then 1 else 0 else 0)

theorem endpoints_ne {m : ℕ} (e : Fin m) : e.succ ≠ e.castSucc :=
  fun h => (Nat.succ_ne_self e.val) (congrArg Fin.val h)

include len ex tr in
theorem interaction_entry (i j : N) :
    interaction R k i j = ∑ e : J, pulse e i j := by
  rw [interaction,Matrix.sub_apply,clockPosition,Matrix.mul_diagonal,
    Matrix.diagonal_mul,hamiltonian,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.conjTranspose_apply,star_trivial,mul_comm (elapsed R k i.val),← mul_sub,
    rateMatrix,clockRate,Matrix.diagonal_mul,Matrix.diagonal_mul,mul_mul_mul_comm,← sq,inv_pow,
    Real.sq_sqrt (lag_pos R len ex tr k e).le]
  have ne := endpoints_ne e
  have v : (lag R k e)⁻¹ * (elapsed R k e.succ.val - elapsed R k e.castSucc.val) = 1 :=
    inv_mul_cancel₀ (lag_pos R len ex tr k e).ne'
  by_cases a : i = e.succ
  · subst i
    by_cases b : j = e.castSucc
    · subst j
      simp only [boundary,pulse,if_true,if_false,ne,ne.symm,sub_zero,zero_sub,
        mul_neg,mul_one,neg_mul]
      rw [← neg_sub (elapsed R k e.succ.val),mul_neg,neg_neg,v]
    · by_cases c : j = e.succ
      · subst j; simp [boundary,pulse,ne]
      · simp [boundary,pulse,b,c,ne]
  · by_cases b : i = e.castSucc
    · subst i
      by_cases c : j = e.succ
      · subst j
        simp only [boundary,pulse,if_true,if_false,ne,ne.symm,sub_zero,zero_sub,
          mul_one,mul_neg,neg_mul,v]
      · by_cases d : j = e.castSucc
        · subst j; simp [boundary,pulse,ne.symm]
        · simp [boundary,pulse,c,d,ne.symm]
    · simp [boundary,pulse,a,b]

theorem pulse_cases {m : ℕ} {e : Fin m} {i j : Fin (m+1)} (h : pulse e i j ≠ 0) :
    (i = e.succ ∧ j = e.castSucc) ∨ (i = e.castSucc ∧ j = e.succ) := by
  by_cases a : i = e.succ
  · left
    refine ⟨a,?_⟩
    by_contra b
    exact h (by simp [pulse,a,b,endpoints_ne e])
  · right
    by_cases b : i = e.castSucc
    · refine ⟨b,?_⟩
      by_contra c
      exact h (by simp [pulse,b,c,(endpoints_ne e).symm])
    · exact False.elim (h (by simp [pulse,a,b]))

theorem pulse_unique {m : ℕ} {e f : Fin m} {i j : Fin (m+1)}
    (a : pulse e i j ≠ 0) (b : pulse f i j ≠ 0) : e = f := by
  have total (r : Fin m) (h : pulse r i j ≠ 0) : i.val + j.val = r.val + r.val + 1 := by
    rcases pulse_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Nat.succ_add _ _
    · rfl
  apply Fin.ext
  have eq := Nat.add_right_cancel ((total e a).symm.trans (total f b))
  rw [← two_mul,← two_mul] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq

theorem pulse_sq {m : ℕ} (i j : Fin (m+1)) :
    (∑ e : Fin m, pulse e i j)^2 = ∑ e : Fin m, (pulse e i j)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : pulse e i j = 0
  · rw [h,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · have single : ∑ f : Fin m, pulse f i j = pulse e i j := by
      apply Finset.sum_eq_single_of_mem e (Finset.mem_univ e)
      exact fun f _ ne => Classical.byContradiction fun live => ne (pulse_unique live h)
    rw [single,sq]


theorem pulse_mass {m : ℕ} (e : Fin m) :
    ∑ j, ∑ i, (pulse e i j)^2 = 2 := by
  have val (i j : Fin (m+1)) : (pulse e i j)^2 =
      (if i = e.succ then if j = e.castSucc then (1:ℝ) else 0 else 0) +
      (if i = e.castSucc then if j = e.succ then (1:ℝ) else 0 else 0) := by
    by_cases a : i = e.succ
    · by_cases b : j = e.castSucc <;> simp [pulse,a,b,endpoints_ne e]
    · by_cases b : i = e.castSucc
      · by_cases c : j = e.succ <;> simp [pulse,b,c,(endpoints_ne e).symm]
      · simp [pulse,a,b]
  simp_rw [val,Finset.sum_add_distrib]
  simp [one_add_one_eq_two]

theorem gram_trace {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (Bᴴ * B).trace = ∑ j, ∑ i, B i j ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_apply,star_trivial,sq]

include len ex tr in
theorem interaction_mass :
    ((interaction R k)ᴴ * interaction R k).trace = (slots R k : ℝ) * 2 := by
  rw [gram_trace]
  simp_rw [interaction_entry R k len ex tr,pulse_sq]
  have move (j : N) : (∑ i, ∑ e : J, (pulse e i j)^2) =
      ∑ e : J, ∑ i, (pulse e i j)^2 := Finset.sum_comm
  simp_rw [move]
  rw [Finset.sum_comm]
  simp only [pulse_mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem eigen : (hamiltonian R k).IsHermitian := (hamiltonian_psd R k).isHermitian
def transform := Unitary.conjStarAlgAut ℝ _ (star (eigen R k).eigenvectorUnitary)
def frequencies := (eigen R k).eigenvalues
def coupling := transform R k (interaction R k)

theorem coupling_entry (i j : N) :
    coupling R k i j = (frequencies R k i - frequencies R k j) *
      transform R k (clockPosition R k) i j := by
  have eq : transform R k (hamiltonian R k) = Matrix.diagonal (frequencies R k) :=
    (eigen R k).conjStarAlgAut_star_eigenvectorUnitary
  rw [coupling,interaction,map_sub,map_mul,map_mul,eq,Matrix.sub_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,sub_mul,mul_comm (frequencies R k j)]

include len ex tr in
theorem spectral_mass :
    ∑ j, ∑ i, coupling R k i j ^ 2 = (slots R k : ℝ) * 2 := by
  have eq : transform R k (interaction R k)ᴴ = (coupling R k)ᴴ :=
    map_star (transform R k) (interaction R k)
  rw [← gram_trace,← eq,show coupling R k = transform R k (interaction R k) from rfl,
    ← map_mul,transform,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,interaction_mass R k len ex tr]


/-- A single integrable function works for every eigenmass produced
by every observation mesh, including eigenmasses approaching zero. -/
def envelope (p : Spatial) := ‖p‖⁻¹ * Real.exp (-‖p‖)
def normalization := 1 + ∫ p, envelope p

theorem envelope_integrable : Integrable envelope := by
  apply (integrable_fun_norm_addHaar (volume : Measure Spatial)
    (f := fun r => r⁻¹ * Real.exp (-r))).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ) < 1 from
    neg_one_lt_zero.trans one_pos) one_pos one_pos
  have hi : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one,neg_one_mul] using h
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have dim : Module.finrank ℝ Spatial = 3 := by simp [Spatial]
  dsimp only
  rw [dim,smul_eq_mul,show (3:ℕ)-1 = 2 from rfl,sq,← mul_assoc,
    mul_assoc x x, mul_inv_cancel₀ (ne_of_gt (show 0 < x from hx)),mul_one]

theorem normalization_ge : 1 ≤ normalization :=
  le_add_of_nonneg_right (integral_nonneg (fun p =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg p)) (Real.exp_pos _).le))

theorem shell_uniform (a : ℝ) {r : ℝ} (hr : 0 < r) (small : r ≤ 1) :
    0 < r^2 * propagation a r ∧ r^2 * propagation a r ≤ normalization := by
  unfold propagation
  split
  · rename_i ha
    refine ⟨mul_pos (sq_pos_of_pos hr) (radial_real ha hr).2,?_⟩
    have dim : Module.finrank ℝ Spatial = 3 := by simp [Spatial]
    have transform := Measure.integral_comp_inv_smul_of_nonneg volume
      (mode a (r : ℂ)) hr.le
    rw [dim] at transform
    have estimate : ‖∫ p : Spatial, mode a (r : ℂ) (r⁻¹ • p)‖ ≤ ∫ p, r * envelope p := by
      apply norm_integral_le_of_norm_le (envelope_integrable.const_mul r)
      have nz : ∀ᵐ p : Spatial ∂volume, p ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not,Set.ofPred_eq_eq_singleton] using
          (measure_singleton (μ := volume) (0:Spatial))
      filter_upwards [nz] with p hp
      let q := r⁻¹ • p
      have qnorm : ‖q‖ = r⁻¹ * ‖p‖ := by
        rw [show q = r⁻¹ • p from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
      have eq : r * ‖q‖ = ‖p‖ := by rw [qnorm,mul_inv_cancel_left₀ hr.ne']
      have ep := ha.trans_le (e_low ha q)
      have qp : 0 < ‖q‖ := qnorm.symm ▸ mul_pos (inv_pos.mpr hr) (norm_pos_iff.mpr hp)
      change ‖mode a (r : ℂ) q‖ ≤ r * (‖p‖⁻¹ * Real.exp (-‖p‖))
      rw [mode,norm_mul,Complex.norm_real,Real.norm_of_nonneg (one_div_pos.mpr
        (mul_pos two_pos ep)).le,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,
        sub_zero,Complex.neg_re,Complex.ofReal_re,← mul_assoc]
      have first : 1 / (2 * E a q) ≤ r * ‖p‖⁻¹ := by
        rw [← eq,mul_inv,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,← one_div ‖q‖]
        exact one_div_le_one_div_of_le qp ((e_space a q).trans
          (le_mul_of_one_le_left ep.le one_le_two))
      exact mul_le_mul first (Real.exp_le_exp.mpr (by
        rw [neg_mul,neg_le_neg_iff,← eq]
        exact mul_le_mul_of_nonneg_left (e_space a q) hr.le))
        (Real.exp_pos _).le (mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr hp))).le
    rw [transform,norm_smul,Real.norm_of_nonneg (pow_pos hr 3).le,integral_const_mul,
      show r^3 = r * r^2 from pow_succ' r 2,mul_assoc] at estimate
    apply le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg r))
    exact (le_of_mul_le_mul_left estimate hr).trans (le_add_of_nonneg_left zero_le_one)
  · rw [mul_one]
    exact ⟨sq_pos_of_pos hr,(pow_le_one₀ hr.le small).trans normalization_ge⟩


/-- The same velocity normalization as the original packet, recomputed
from the new matrix. -/
def speedSq : ℝ := Finset.univ.sup' Finset.univ_nonempty
  (Matrix.posSemidef_conjTranspose_mul_self (interaction R k)).isHermitian.eigenvalues

def mass (i : N) := frequencies R k i / speedSq R k

include len ex tr in
theorem slots_pos : 0 < slots R k := by
  by_contra h
  have zero : slots R k = 0 := Nat.eq_zero_of_not_pos h
  have eq := clock_total R len ex tr k
  have empty : IsEmpty (Steps R k) := ⟨fun i => (Nat.not_lt_zero i.val)
    (lt_of_lt_of_eq i.isLt zero)⟩
  change (∑ i : J, lag R k i) = _ at eq
  rw [Finset.sum_of_isEmpty] at eq
  exact (ovLen_pos len.1 (tr.overlap _ R.mem)).ne eq

include len ex tr in
theorem speed_pos : 0 < speedSq R k := by
  let P := Matrix.posSemidef_conjTranspose_mul_self (interaction R k)
  by_contra! le
  have z : P.isHermitian.eigenvalues = 0 := by
    funext i
    exact le_antisymm ((Finset.le_sup' _ (Finset.mem_univ i)).trans le) (P.eigenvalues_nonneg i)
  have eq := P.isHermitian.eigenvalues_eq_zero_iff.mp z
  have total := interaction_mass R k len ex tr
  rw [eq,Matrix.trace_zero] at total
  exact (mul_pos (Nat.cast_pos.mpr (slots_pos R k len ex tr)) two_pos).ne total

def pairTrace (r : ℝ) :=
  ∑ j : N, ∑ i : N, coupling R k i j ^ 2 *
    (propagation (mass R k i) r * propagation (mass R k j) r)

def reading (h : ℕ → Bool) (m : ℕ) :=
  jointWeight R h m * pairTrace R (walk R h m).length (finish R h m - start R h m)

include len ex tr in
theorem pair_control {r : ℝ} (hr : 0 < r) (small : r ≤ 1) :
    0 < r^4 * pairTrace R k r ∧
    r^4 * pairTrace R k r ≤ slots R k * 2 * normalization^2 := by
  let b := fun i => r^2 * propagation (mass R k i) r
  have p (i : N) : 0 < b i ∧ b i ≤ normalization := shell_uniform _ hr small
  have eq : r^4 * pairTrace R k r =
      ∑ j : N, ∑ i : N, coupling R k i j ^ 2 * (b i * b j) := by
    rw [pairTrace,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [show r^4 = r^2 * r^2 from pow_add r 2 2]
    ac_rfl
  rw [eq]
  have total := spectral_mass R k len ex tr
  constructor
  · have positive : 0 < ∑ j, ∑ i, coupling R k i j ^ 2 := by
      rw [total]
      exact mul_pos (Nat.cast_pos.mpr (slots_pos R k len ex tr)) two_pos
    obtain ⟨j,hj,live⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp positive
    obtain ⟨i,hi,hit⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp live
    have nn (a c : N) := mul_nonneg (sq_nonneg (coupling R k a c))
      (mul_pos (p a).1 (p c).1).le
    exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun c _ => nn c a))
      ⟨j,hj,Finset.sum_pos' (fun c _ => nn c j) ⟨i,hi,mul_pos hit (mul_pos (p i).1 (p j).1)⟩⟩
  · rw [← total,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul (p i).2 (p j).2 (p j).1.le (zero_le_one.trans normalization_ge))
      (sq_nonneg _)


def durationAt (k : ℕ) := ovLen ℓ R.root / β^k

include len ex tr in
theorem duration_pos : 0 < durationAt R k :=
  div_pos (ovLen_pos len.1 (tr.overlap _ R.mem)) (pow_pos (zero_lt_one.trans ex) _)

include len ex tr in
theorem mesh_control :
    ∃ a : ℝ, 0 < a ∧ ∀ d : ℕ, durationAt R d * slots R d ≤ a := by
  let b := T.inf' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have hb : 0 < b := (Finset.lt_inf'_iff _).mpr
    (fun o h => ovLen_pos len.1 (tr.overlap o h))
  have root := ovLen_pos len.1 (tr.overlap _ R.mem)
  refine ⟨ovLen ℓ R.root ^ 2 / b,div_pos (sq_pos_of_pos root) hb,fun d => ?_⟩
  have sum : (slots R d : ℝ) * b ≤ β^d * ovLen ℓ R.root := by
    rw [← exposure len ex tr R.mem d]
    let w := population σ β ℓ R.root d
    have e : ∑ i : Fin w.length, b ≤ ∑ i : Fin w.length, ovLen ℓ (w.get i) :=
      Finset.sum_le_sum fun i _ => Finset.inf'_le _ (population_mem len ex tr R.mem _ _
        (List.get_mem _ _))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Fin.sum_ofFn] at e
    change (w.length : ℝ) * b ≤ (List.ofFn (ovLen ℓ ∘ w.get)).sum at e
    rw [← List.map_ofFn,List.ofFn_get] at e
    exact e
  rw [le_div_iff₀ hb,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left sum (duration_pos R d len ex tr).le)
  rw [durationAt,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero d (zero_lt_one.trans ex).ne'),sq]

include len ex tr in
theorem population_grows : Tendsto (fun d : ℕ => (slots R d : ℝ)) atTop atTop := by
  let b := T.sup' ⟨R.root,R.mem⟩ (ovLen ℓ)
  have root := ovLen_pos len.1 (tr.overlap _ R.mem)
  have hb : 0 < b := root.trans_le (Finset.le_sup' _ R.mem)
  have s : Tendsto (fun d : ℕ => β^d * ovLen ℓ R.root / b) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt ex).atTop_mul_const root).atTop_div_const hb
  apply tendsto_atTop_mono _ s
  intro d
  change β^d * ovLen ℓ R.root / b ≤ (slots R d : ℝ)
  rw [div_le_iff₀ hb,← exposure len ex tr R.mem d]
  let w := population σ β ℓ R.root d
  have e : ∑ i : Fin w.length, ovLen ℓ (w.get i) ≤ ∑ i : Fin w.length, b :=
    Finset.sum_le_sum fun i _ => Finset.le_sup' _ (population_mem len ex tr R.mem _ _
      (List.get_mem _ _))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Fin.sum_ofFn] at e
  change (List.ofFn (ovLen ℓ ∘ w.get)).sum ≤ (w.length : ℝ) * b at e
  rw [← List.map_ofFn,List.ofFn_get] at e
  exact e

def radius (h : ℕ → Bool) (m : ℕ) := finish R h m - start R h m

include len ex tr in
theorem radius_limit (h : ℕ → Bool) :
    Tendsto (radius R h) atTop (𝓝[>] 0) := by
  have grows : Tendsto (fun m => (walk R h m).length) atTop atTop :=
    tendsto_atTop_mono (walk_depth R h) tendsto_id
  have e : radius R h = fun m => durationAt R (walk R h m).length :=
    funext (span_time R len h)
  rw [e]
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt ex).comp grows),
      Eventually.of_forall fun _ => duration_pos R _ len ex tr⟩

include len ex tr in
theorem refined_limit (h : ℕ → Bool) :
    Tendsto (fun m => scale (radius R h m) * reading R h m) atTop (𝓝 0) := by
  obtain ⟨a,ha,control⟩ := mesh_control R len ex tr
  have lim := radius_limit R len ex tr h
  have toZero := tendsto_nhdsWithin_iff.mp lim |>.1
  let u (r : ℝ) := r * (r * Real.log r)^2
  have vanish : Tendsto (fun m => u (radius R h m)) atTop (𝓝 0) := by
    have e := toZero.mul ((Real.continuous_mul_log.continuousAt.tendsto.comp toZero).pow 2)
    simpa only [zero_mul] using! e
  let c := (gain R false false)^2
  have upper := vanish.mul (tendsto_const_nhds (x := c * (a * 2 * normalization^2)))
  rw [zero_mul] at upper
  have eventuallySmall := toZero.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventuallySmall] with m hm
    let d := (walk R h m).length
    have hp : 0 < radius R h m := by rw [radius,span_time R len]; exact duration_pos R d len ex tr
    have p := (pair_control R d len ex tr hp hm.le).1
    have pp := pos_of_mul_pos_right p (pow_nonneg hp.le _)
    rw [scale_eq]
    exact mul_nonneg (sq_nonneg _) (mul_pos (weight_pos R len ex h m) pp).le
  · filter_upwards [eventuallySmall] with m hm
    let d := (walk R h m).length
    let r := radius R h m
    have same : r = durationAt R d := span_time R len h m
    have hp : 0 < r := same.symm ▸ duration_pos R d len ex tr
    have p := (pair_control R d len ex tr hp hm.le).2
    have cap : r * (slots R d : ℝ) ≤ a := same.symm ▸ control d
    have budget : r * (r^4 * pairTrace R d r) ≤ a * 2 * normalization^2 := by
      apply le_trans (mul_le_mul_of_nonneg_left p hp.le)
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap two_pos.le) (sq_nonneg _)
    have norm : scale r * reading R h m = u r * (c * (r * (r^4 * pairTrace R d r))) := by
      rw [reading,weight_exact R len ex]
      change (r^8 * (Real.log r⁻¹)^2) * (c * pairTrace R d r) = _
      unfold u
      rw [Real.log_inv,neg_sq]
      ring
    rw [norm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left budget (sq_nonneg _))
      (mul_nonneg hp.le (sq_nonneg _))


/-- The matrix in the two-point reading is rebuilt at the actual
return depth. The analytic shell kernel is unchanged. -/
def twoPoint (h : ℕ → Bool) (m : ℕ) (x y : Momentum) :=
  let d := (walk R h m).length
  let z := Complex.sqrt (interval x y)
  (jointWeight R h m : ℂ) *
    ∑ j : Nodes R d, ∑ i : Nodes R d, (↑(coupling R d i j ^ 2) : ℂ) *
      (line (mass R d i) z * line (mass R d j) z)

theorem frame (h : ℕ → Bool) (m : ℕ) (g : Motion) (x y u : Momentum) :
    let M := g.frame.val.val
    twoPoint R h m ((M x + g.shift) - (M y + g.shift)) (M u) =
    twoPoint R h m (x-y) u := by
  intro M
  have sq (p : Momentum) : square (M p) = square p := (preserved g.frame p).1
  rw [add_sub_add_right_eq_sub,← map_sub,twoPoint,twoPoint,interval,interval,← map_add,sq,sq,sq]

theorem boundary_read (h : ℕ → Bool) (m : ℕ) (x : Momentum) (sp : square x < 0) :
    Tendsto (twoPoint R h m x) (𝓝 0)
      (𝓝 (↑(jointWeight R h m * pairTrace R (walk R h m).length (Real.sqrt (-square x))) : ℂ)) := by
  rw [Complex.ofReal_mul]
  simp only [pairTrace,Complex.ofReal_sum,Complex.ofReal_mul]
  unfold twoPoint
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_)
  exact tendsto_const_nhds.mul ((line_boundary x sp _).mul (line_boundary x sp _))

theorem spacelike_exchange (h : ℕ → Bool) (m : ℕ) (x : Momentum) (sp : square x < 0) :
    Tendsto (fun y => twoPoint R h m x y - twoPoint R h m (-x) y) (𝓝 0) (𝓝 0) := by
  have nx : square (-x) = square x := by
    rw [square,square,show energy (-x) = -energy x from rfl,
      show space (-x) = -space x from rfl,neg_sq,norm_neg]
  have b := (boundary_read R h m x sp).sub (boundary_read R h m (-x) (nx.trans_lt sp))
  rw [nx,sub_self] at b
  exact b

include len ex tr in
theorem time_read (h : ℕ → Bool) (m : ℕ) :
    twoPoint R h m 0 (timeStep (radius R h m)) = (reading R h m : ℂ) := by
  have pos : 0 < radius R h m := by rw [radius,span_time R len]; exact duration_pos R _ len ex tr
  change _ = (↑(jointWeight R h m * pairTrace R (walk R h m).length (radius R h m)) : ℂ)
  rw [twoPoint,interval_axis pos]
  simp only [pairTrace,line_at pos,Complex.ofReal_mul,Complex.ofReal_sum]

include len ex tr in
theorem trace_comparison (h : ℕ → Bool)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order →
      ∀ᶠ m in atTop, reading R h m < (P.traceTwo (radius R h m)).re := by
  intro props
  let a := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have pos : 0 < a := props.nonfree.amplitudePositive
  have lim : Tendsto (fun r => (scale r • P.traceTwo r).re) (𝓝[>] (0:ℝ)) (𝓝 a) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  filter_upwards [(refined_limit R len ex tr h).eventually (gt_mem_nhds (half_pos pos)),
    (lim.comp (radius_limit R len ex tr h)).eventually (lt_mem_nhds (half_lt_self pos))]
      with m low high
  have hi : a/2 < (scale (radius R h m) • P.traceTwo (radius R h m)).re := high
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hi
  exact lt_of_mul_lt_mul_left (low.trans hi) (by rw [scale_eq]; exact sq_nonneg _)

include len ex tr in
theorem hierarchy_test (h : ℕ → Bool)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (same : ∃ᶠ m in atTop, P.traceTwo (radius R h m) =
      twoPoint R h m 0 (timeStep (radius R h m))) : ¬ P.Properties order := by
  intro props
  obtain ⟨m,eq,lt⟩ := (same.and_eventually (trace_comparison R len ex tr h P order props)).exists
  rw [eq,time_read R len ex tr,Complex.ofReal_re] at lt
  exact lt_irrefl _ lt


/-- Resolve the refined trace into its observed handoff columns.
The eigenvectors and the two legs belong to this exact mesh. -/
def amplitudes (r : ℝ) : Matrix N N ℝ :=
  let M := Matrix.diagonal (fun i : N => Real.sqrt (propagation (mass R k i) r))
  M * coupling R k * M * star ((eigen R k).eigenvectorUnitary : Matrix N N ℝ)

def responseAt (r : ℝ) (a : N) := ∑ i, amplitudes R k r i a ^ 2

theorem response_sum {r : ℝ} (hr : 0 < r) :
    ∑ a, responseAt R k r a = pairTrace R k r := by
  let p := fun i => propagation (mass R k i) r
  have nn (i : N) : 0 ≤ p i := by
    unfold p propagation
    split
    · exact (radial_real (by assumption) hr).2.le
    · exact zero_le_one
  have e := channel_sum (eigen R k).eigenvectorUnitary (coupling R k) p nn
  refine e.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- Only the part of a handoff interval that meets the actual two-sheet
return contributes. The final endpoint has no outgoing interval. -/
def contact (h : ℕ → Bool) (m : ℕ) (i : Steps R (walk R h m).length) :=
  let d := (walk R h m).length
  max 0 (min (finish R h m) (elapsed R d (i.val+1)) -
    max (start R h m) (elapsed R d i.val))

def intensityAt (h : ℕ → Bool) (m : ℕ) (i : Steps R (walk R h m).length) :=
  jointWeight R h m * responseAt R (walk R h m).length (radius R h m) i.castSucc

def observed (h : ℕ → Bool) (m : ℕ) :=
  (∑ i, intensityAt R h m i * contact R h m i) / radius R h m

include len ex tr in
theorem contact_sum (h : ℕ → Bool) (m : ℕ) :
    observed R h m ∈ Set.Icc 0 (reading R h m) := by
  let d := (walk R h m).length
  let r := radius R h m
  have pos : 0 < r := by
    unfold r radius
    rw [span_time R len]
    exact duration_pos R d len ex tr
  have hit (i : Steps R d) : contact R h m i ≤ r :=
    max_le pos.le (sub_le_sub (min_le_left _ _) (le_max_left _ _))
  have nn (a : Nodes R d) : 0 ≤ responseAt R d r a :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have live (i : Steps R d) : 0 ≤ intensityAt R h m i :=
    mul_nonneg (weight_pos R len ex h m).le (nn i.castSucc)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (live i) (le_max_left _ _)) pos.le
  · apply (div_le_iff₀ pos).mpr
    have total : ∑ i, intensityAt R h m i ≤ reading R h m := by
      unfold intensityAt
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (weight_pos R len ex h m).le
      change (∑ i : Steps R d, responseAt R d r i.castSucc) ≤ pairTrace R d r
      rw [← response_sum R d pos,Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (nn _)
    apply le_trans _ (mul_le_mul_of_nonneg_right total pos.le)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit i) (live i)

include len ex tr in
theorem observed_limit (h : ℕ → Bool) :
    Tendsto (fun m => scale (radius R h m) * observed R h m) atTop (𝓝 0) := by
  have nn (m : ℕ) : 0 ≤ scale (radius R h m) := by rw [scale_eq]; exact sq_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (refined_limit R len ex tr h)
    (fun m => mul_nonneg (nn m) (contact_sum R len ex tr h m).1)
    (fun m => mul_le_mul_of_nonneg_left (contact_sum R len ex tr h m).2 (nn m))

include len ex tr in
theorem observed_hierarchy (h : ℕ → Bool)
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ)
    (same : ∃ᶠ m in atTop, P.traceTwo (radius R h m) = (observed R h m : ℂ)) :
    ¬ P.Properties order := by
  intro props
  obtain ⟨m,eq,lt⟩ := (same.and_eventually (trace_comparison R len ex tr h P order props)).exists
  rw [eq,Complex.ofReal_re] at lt
  exact lt.not_ge (contact_sum R len ex tr h m).2


/-- The real amplitude is continued before squaring. At positive real
radius the principal root agrees with the original detector factors. -/
def complexAmplitude (z : ℂ) (i a : N) : ℂ :=
  ∑ j : N, (Complex.sqrt (line (mass R k i) z) * (coupling R k i j : ℂ) *
    Complex.sqrt (line (mass R k j) z)) *
    (↑((eigen R k).eigenvectorUnitary a j) : ℂ)

theorem amplitude_at {r : ℝ} (hr : 0 < r) (i a : N) :
    complexAmplitude R k r i a = (amplitudes R k r i a : ℂ) := by
  have root (b : ℝ) : Complex.sqrt (line b (r : ℂ)) = (↑(Real.sqrt (propagation b r)) : ℂ) := by
    have nn : 0 ≤ propagation b r := by
      unfold propagation
      split
      · exact (radial_real (by assumption) hr).2.le
      · exact zero_le_one
    rw [line_at hr,Complex.sqrt_of_nonneg (Complex.nonneg_iff.mpr ⟨nn,rfl⟩),Complex.ofReal_re]
  unfold amplitudes complexAmplitude
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [root,root,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_mul]
  rfl

theorem amplitude_limit (i a : N) {x : Momentum} (sp : square x < 0) :
    Tendsto (fun y => complexAmplitude R k (Complex.sqrt (interval x y)) i a) (𝓝 0)
      (𝓝 (↑(amplitudes R k (Real.sqrt (-square x)) i a) : ℂ)) := by
  let r := Real.sqrt (-square x)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr sp)
  have root (b : ℝ) : Tendsto (fun y => Complex.sqrt (line b (Complex.sqrt (interval x y))))
      (𝓝 0) (𝓝 (Complex.sqrt (line b (r : ℂ)))) := by
    have nn : 0 ≤ propagation b r := by
      unfold propagation
      split
      · exact (radial_real (by assumption) hr).2.le
      · exact zero_le_one
    rw [line_at hr]
    exact (Complex.continuousAt_sqrt (z := (propagation b r : ℂ)) (Or.inl nn)).tendsto.comp
      (line_boundary x sp b)
  rw [← amplitude_at R k hr]
  unfold complexAmplitude
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (((root _).mul tendsto_const_nhds).mul (root _)).mul tendsto_const_nhds

def localPair (h : ℕ → Bool) (m : ℕ) (x y : Momentum) :=
  let d := (walk R h m).length
  let z := Complex.sqrt (interval x y)
  (∑ a : Steps R d, ((jointWeight R h m : ℂ) *
    ∑ i : Nodes R d, complexAmplitude R d z i a.castSucc ^ 2) * (contact R h m a : ℂ)) /
      (radius R h m : ℂ)

theorem localFrame (h : ℕ → Bool) (m : ℕ) (g : Motion) (x y u : Momentum) :
    let M := g.frame.val.val
    localPair R h m ((M x + g.shift) - (M y + g.shift)) (M u) =
      localPair R h m (x-y) u := by
  intro M
  have sq (p : Momentum) : square (M p) = square p := (preserved g.frame p).1
  rw [add_sub_add_right_eq_sub,← map_sub,localPair,localPair,interval,interval,
    ← map_add,sq,sq,sq]

include len ex tr in
theorem local_axis (h : ℕ → Bool) (m : ℕ) :
    localPair R h m 0 (timeStep (radius R h m)) = (observed R h m : ℂ) := by
  have pos : 0 < radius R h m := by rw [radius,span_time R len]; exact duration_pos R _ len ex tr
  rw [localPair,interval_axis pos]
  simp only [observed,intensityAt,responseAt,amplitude_at R _ pos,
    Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem local_exchange (h : ℕ → Bool) (m : ℕ) {x : Momentum} (sp : square x < 0) :
    Tendsto (fun y => localPair R h m x y - localPair R h m (-x) y) (𝓝 0) (𝓝 0) := by
  let d := (walk R h m).length
  let val (r : ℝ) : ℂ :=
    (∑ a : Steps R d, ((jointWeight R h m : ℂ) *
      ∑ i : Nodes R d, (↑(amplitudes R d r i a.castSucc) : ℂ)^2) * (contact R h m a : ℂ)) /
        (radius R h m : ℂ)
  have limit (p : Momentum) (hp : square p < 0) :
      Tendsto (localPair R h m p) (𝓝 0) (𝓝 (val (Real.sqrt (-square p)))) := by
    unfold localPair val
    refine Tendsto.div_const (tendsto_finsetSum _ fun a _ => ?_) _
    refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)).mul tendsto_const_nhds
    exact (amplitude_limit R d i a.castSucc hp).pow 2
  have nx : square (-x) = square x := by
    rw [square,square,show energy (-x) = -energy x from rfl,
      show space (-x) = -space x from rfl,neg_sq,norm_neg]
  have both := (limit x sp).sub (limit (-x) (nx.trans_lt sp))
  rw [nx,sub_self] at both
  exact both


/-- The clock, residues, changing matrix and the test of its local trace
on the *same* path. The scalar exchange concerns each finite refinement. -/
theorem refined_packet (singular : ATGConclusions.SingularPacket len ex) :
    ∃ (S : Finset (Overlap n)) (_ : σ.IsTrapSet β ℓ S) (paths : ReturnPair σ β ℓ S),
      (∀ o ∈ S, σ.RealOverlap β ℓ o) ∧
      Tendsto (fun d => (slots paths d : ℝ)) atTop atTop ∧
      (∀ d, (hamiltonian paths d).PosSemidef ∧
        (∀ f, hamiltonian paths d *ᵥ f = 0 ↔ ∀ j, f j = f 0) ∧
        (∑ j, ∑ i, coupling paths d i j ^ 2) = (slots paths d : ℝ) * 2) ∧
      ∀ h : ℕ → Bool, Tendsto (radius paths h) atTop (𝓝[>] 0) ∧
        Tendsto (fun m => scale (radius paths h m) * observed paths h m) atTop (𝓝 0) ∧
        ∀ m, (∀ side j, m ≤ j → AdelicSadic.residue σ.mat m (counts σ side (walk paths h j)) =
          AdelicSadic.read σ.mat m (address paths h side)) ∧
          localPair paths h m 0 (timeStep (radius paths h m)) = (observed paths h m : ℂ) ∧
          ∀ x, square x < 0 → Tendsto
            (fun y => localPair paths h m x y - localPair paths h m (-x) y) (𝓝 0) (𝓝 0) := by
  obtain ⟨S,cl,paths,real,_,rows⟩ := observer_packet len ex singular
  refine ⟨S,cl,paths,real,population_grows paths len ex cl,fun d =>
    ⟨hamiltonian_psd paths d,ground_only paths d len ex cl,spectral_mass paths d len ex cl⟩,?_⟩
  intro h
  exact ⟨radius_limit paths len ex cl h,observed_limit paths len ex cl h,fun m =>
    ⟨((rows h).2 m).1,local_axis paths len ex cl h m,fun _ sp => local_exchange paths h m sp⟩⟩

end
end NativePisotInterface.Singular.JointSpectral.Observer

namespace Ravel.LevelCarrier.Geometry
open Matrix
noncomputable section
variable {D S K : Type*} [DecidableEq D] [DecidableEq S]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : Geometry D S K)

/-- Rates may distinguish every occurrence, even two descendants
that share a state. The most recent directive heads the history. -/
abbrev Readings (i : S) := ∀ h : List D, ∀ j : S, Fin (G.path h i j) → K

/-- Quadratic energy at one starting coordinate. The first term uses
the full incoming width. Only actual descendants supply output readings. -/
def responseEnergy (i : S) (h : List D) (x : K) (y : G.Readings i) :=
  G.B h * G.m [] i * x^2 +
    ∑ j ∈ G.X h, ∑ a : Fin (G.path h i j),
      G.m h j * ((y h j a)^2 - 2 * x * y h j a)

def variation (i : S) (h : List D) (x : K) (y : G.Readings i) :=
  ∑ j ∈ G.X h, ∑ a : Fin (G.path h i j), G.m h j * (y h j a - x)^2

omit [DecidableEq D] in
theorem split_response (i : S) (h : List D) (x : K) (y : G.Readings i) :
    G.responseEnergy i h x y = G.defect h i * x^2 + G.variation i h x y := by
  rw [responseEnergy,defect,variation,sub_mul,sub_add_eq_add_sub,add_sub_assoc,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply congrArg (fun z => G.B h * G.m [] i * x^2 + z)
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (G.path h i j : K) * G.m h j * x^2 =
      ∑ _ : Fin (G.path h i j), G.m h j * x^2 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  rw [e,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

def levelEnergy (k : ℕ) (i : S) (x : K) (y : G.Readings i) :=
  ∑ h ∈ G.level k, G.responseEnergy i h x y

theorem eliminate_readings (k : ℕ) (i : G.X []) (x : K) :
    IsLeast (Set.range (G.levelEnergy k i.val x)) (G.capacity k i i * x^2) := by
  have split (y : G.Readings i.val) :
      G.levelEnergy k i.val x y = G.capacity k i i * x^2 +
        ∑ h ∈ G.level k, G.variation i.val h x y := by
    simp only [levelEnergy,split_response,Finset.sum_add_distrib,capacity,
      Matrix.diagonal_apply_eq,Finset.sum_mul]
  constructor
  · refine ⟨fun _ _ _ => x,?_⟩
    rw [split]
    simp [variation]
  · rintro _ ⟨y,rfl⟩
    rw [split]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun h _ =>
      Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (G.m_pos h j hj).le (sq_nonneg _))

theorem zero_reading (i : G.X []) (h : List D) (adm : G.Adm h)
    (y : G.Readings i.val) :
    G.responseEnergy i.val h 1 y = 0 ↔ G.defect h i.val = 0 ∧
      ∀ j ∈ G.X h, ∀ a, y h j a = 1 := by
  have p (j) (hj : j ∈ G.X h) (a : Fin (G.path h i.val j)) :=
    mul_nonneg (G.m_pos h j hj).le (sq_nonneg (y h j a - 1))
  rw [split_response,one_pow,mul_one,variation,
    add_eq_zero_iff_of_nonneg (G.defect_nonneg i.property h adm)
      (Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun a _ => p j hj a))),
    Finset.sum_eq_zero_iff_of_nonneg (fun j hj => Finset.sum_nonneg (fun a _ => p j hj a))]
  apply and_congr_right
  intro _
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => p j hj a)]
  simp only [Finset.mem_univ,forall_true_left,mul_eq_zero,(G.m_pos h j hj).ne',
    false_or,sq_eq_zero_iff,sub_eq_zero]


/-- The measured loss per unit of the original clock. -/
def lostTime (i : S) (h : List D) := G.defect h i / G.B h

theorem clock_balance (i : S) (h : List D) (adm : G.Adm h) :
    G.lostTime i h + ∑ j ∈ G.X h, ∑ _ : Fin (G.path h i j), G.m h j / G.B h =
      G.m [] i := by
  simp only [lostTime,defect,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_div_assoc]
  rw [← Finset.sum_div,← add_div,sub_add_cancel,mul_div_cancel_left₀ _ (G.B_pos h adm).ne']

theorem clock_increment (i : S) (h : List D) (a : D) (ha : a ∈ G.A h) :
    G.lostTime i (a :: h) = G.lostTime i h +
      (∑ j ∈ G.X h, (G.path h i j : K) * G.e h a j) / G.B (a :: h) := by
  rw [lostTime,G.defect_cons h ha,add_div,lostTime,B,mul_comm (G.B h),
    mul_div_mul_left _ _ (G.β_pos h a ha).ne']

theorem shared_energy (extend : ∀ h, G.Adm h → (G.A h).Nonempty) :
    ((∀ d, (G.capacity d).det = 0) ↔
      ∃ (i : G.X []) (y : G.Readings i.val), ∀ h, G.Adm h →
        G.responseEnergy i.val h 1 y = 0) ∧
    ((∃ (i : G.X []) (y : G.Readings i.val), ∀ h, G.Adm h →
        G.responseEnergy i.val h 1 y = 0) ↔ ∃ F, G.Closed F) ∧
    ((¬ ∀ d, (G.capacity d).det = 0) ↔
      ∃ d, ∀ (i : G.X []) (y : G.Readings i.val), 0 < G.levelEnergy d i.val 1 y) := by
  obtain ⟨common,_,closed,regular⟩ := Ravel.level_carrier_principle G extend
  have eq : (∃ (i : G.X []) (y : G.Readings i.val), ∀ h, G.Adm h →
        G.responseEnergy i.val h 1 y = 0) ↔
      ∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0 := by
    constructor
    · rintro ⟨i,y,all⟩
      exact ⟨i,i.property,fun h adm => ((G.zero_reading i h adm y).mp (all h adm)).1⟩
    · rintro ⟨i,hi,all⟩
      exact ⟨⟨i,hi⟩,fun _ _ _ => 1,fun h adm =>
        (G.zero_reading ⟨i,hi⟩ h adm _).mpr ⟨all h adm,fun _ _ _ => rfl⟩⟩
  refine ⟨common.trans eq.symm,eq.trans closed,regular.symm.trans ?_⟩
  refine exists_congr fun d => forall_congr' fun i => ?_
  have low := G.eliminate_readings d i 1
  rw [one_pow,mul_one] at low
  constructor
  · exact fun pos y => pos.trans_le (low.2 (Set.mem_range_self y))
  · intro all
    obtain ⟨y,hy⟩ := low.1
    exact hy ▸ all y

end
end Ravel.LevelCarrier.Geometry
#print axioms Ravel.LevelCarrier.Geometry.shared_energy
#print axioms Ravel.LevelCarrier.Geometry.clock_balance
#print axioms Ravel.LevelCarrier.Geometry.clock_increment
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.refined_packet
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.observed_hierarchy

namespace NativePisotInterface.Singular.JointSpectral.Observer
open PisotSpec PisotSpec.IntrinsicTiling Matrix
noncomputable section

/-- Transport the energy through the actual parent and occurrence indices.
A signed read contributes its duration. At a zero-duration handoff a
single-valued clock reading takes the same value on both sides. -/
theorem every_slot {n : ℕ} (σ : Subst n) (k : ℕ) (w : List (Fin n)) :
    let τ : Subst n := ⟨σ.iter k⟩
    let m := (w.flatMap τ.img).length
    Function.Bijective (place τ w) ∧
    ((slotMatrix τ w).map (Int.castRingHom ℚ)).rank = (w.map (width σ k)).sum ∧
    ∀ (s : Fin m → ℝ),
      let t := fun j => |s j|
      (clockGram t).PosSemidef ∧
      ∀ f : Fin (m+1) → ℝ,
        f ⬝ᵥ (clockGram t *ᵥ f) =
          ∑ a : Slot τ w, (f (place τ w a).succ - f (place τ w a).castSucc)^2 / t (place τ w a) ∧
        ((∀ j : Fin m, s j = 0 → f j.succ = f j.castSucc) →
          (clockGram t *ᵥ f = 0 ↔ ∀ j, f j = f 0)) := by
  intro τ m
  obtain ⟨bij,rank⟩ := (Ravel.substitution_theorem σ).1 k w
  refine ⟨bij,rank,?_⟩
  intro s t
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self (clockRate t),fun f => ⟨?_,?_⟩⟩
  · rw [clock_energy t (fun j => abs_nonneg (s j)) f]
    exact (Fintype.sum_bijective (place τ w) bij _ _ (fun _ => rfl)).symm
  · intro compatible
    exact clock_kernel t (fun j => abs_nonneg (s j)) f
      (fun j hj => compatible j (abs_eq_zero.mp hj))

end
end NativePisotInterface.Singular.JointSpectral.Observer
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.every_slot
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.local_exchange
#print axioms NativePisotInterface.Singular.JointSpectral.Observer.localFrame

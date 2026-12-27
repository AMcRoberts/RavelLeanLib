import Mathlib

/-!
# Future noncoincident mass

An indexed substochastic row is a finite measure, not a set of target nodes:
different occurrences with the same target retain their separate weights.
The structural row bound is checked on the complete row, before absorption.
This module does not assert escape for irreducible substitutions.
-/
namespace Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Edge]

structure Kernel (Node Act Edge : Type*) [Fintype Edge] where
  target : Node → Act → Edge → Node
  weight : Node → Act → Edge → ℝ
  nonneg : ∀ s a e, 0 ≤ weight s a e
  row_le : ∀ s a, ∑ e, weight s a e ≤ 1

namespace Kernel

variable (K : Kernel Node Act Edge)

def transfer (a : Act) (f : Node → ℝ) (s : Node) : ℝ :=
  ∑ e, K.weight s a e * f (K.target s a e)

theorem transfer_nonneg (a : Act) {f : Node → ℝ} (hf : ∀ s, 0 ≤ f s) (s : Node) :
    0 ≤ K.transfer a f s :=
  Finset.sum_nonneg fun e _ => mul_nonneg (K.nonneg s a e) (hf _)

theorem transfer_mono (a : Act) {f g : Node → ℝ} (h : ∀ s, f s ≤ g s) (s : Node) :
    K.transfer a f s ≤ K.transfer a g s :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h _) (K.nonneg s a e)

theorem transfer_one_le (a : Act) (s : Node) : K.transfer a (fun _ => 1) s ≤ 1 := by
  simpa [transfer] using K.row_le s a

theorem transfer_add (a : Act) (f g : Node → ℝ) (s : Node) :
    K.transfer a (fun t => f t + g t) s = K.transfer a f s + K.transfer a g s := by
  simp [transfer, mul_add, Finset.sum_add_distrib]

def survival (K : Kernel Node Act Edge) (a : Act) : ℕ → Node → ℝ
  | 0 => fun _ => 1
  | n+1 => K.transfer a (survival K a n)

theorem survival_nonneg (a : Act) (n : ℕ) (s : Node) : 0 ≤ K.survival a n s := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih => exact K.transfer_nonneg a ih s

theorem survival_antitone_step (a : Act) (n : ℕ) (s : Node) :
    K.survival a (n+1) s ≤ K.survival a n s := by
  induction n generalizing s with
  | zero => exact K.transfer_one_le a s
  | succ n ih => exact K.transfer_mono a ih s

/-- Expected remaining exposure over a finite horizon. This is a function of
the whole row distribution; it need not decrease on each individual edge. -/
def exposure (a : Act) (n : ℕ) (s : Node) : ℝ :=
  ∑ k ∈ Finset.range n, K.survival a k s

theorem exposure_zero (a : Act) (s : Node) : K.exposure a 0 s = 0 := by
  simp [exposure]

theorem exposure_succ (a : Act) (n : ℕ) (s : Node) :
    K.exposure a (n+1) s = K.exposure a n s + K.survival a n s := by
  simp [exposure, Finset.sum_range_succ]

theorem transfer_exposure (a : Act) (n : ℕ) (s : Node) :
    K.transfer a (K.exposure a n) s = K.exposure a n s - 1 + K.survival a n s := by
  induction n generalizing s with
  | zero => simp [exposure, transfer, survival]
  | succ n ih =>
    have hf : K.exposure a (n+1) = fun t => K.exposure a n t + K.survival a n t :=
      funext (K.exposure_succ a n)
    rw [hf, K.transfer_add, ih]
    change _ + K.survival a (n+1) s = _
    ring

/-- Exact strictness criterion. A finite escape certificate supplies the
right-hand inequality; original irreducibility alone is NOT used as one. -/
theorem exposure_strict_iff (a : Act) (n : ℕ) (s : Node) :
    K.transfer a (K.exposure a n) s < K.exposure a n s ↔
      K.survival a n s < 1 := by
  rw [K.transfer_exposure]
  constructor <;> intro h <;> linarith

/-- A conserved surviving mass cannot have a strictly decreasing exposure. -/
theorem exposure_no_drift_of_full_survival (a : Act) (n : ℕ) (s : Node)
    (h : K.survival a n s = 1) :
    K.transfer a (K.exposure a n) s = K.exposure a n s := by
  rw [K.transfer_exposure, h]
  ring

theorem survival_le_one (a : Act) (n : ℕ) (s : Node) : K.survival a n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih => exact (K.transfer_mono a ih s).trans (K.transfer_one_le a s)

theorem transfer_mul_const (a : Act) (c : ℝ) (f : Node → ℝ) (s : Node) :
    K.transfer a (fun t => c * f t) s = c * K.transfer a f s := by
  simp only [transfer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem survival_add (a : Act) (n m : ℕ) :
    K.survival a (n+m) = ((K.transfer a)^[n]) (K.survival a m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add]
    change K.transfer a (K.survival a (n+m)) = _
    rw [ih, Function.iterate_succ_apply']

theorem transfer_iterate_le_survival (a : Act) (n : ℕ) (c : ℝ)
    (f : Node → ℝ) (bound : ∀ s, f s ≤ c) (s : Node) :
    ((K.transfer a)^[n]) f s ≤ c * K.survival a n s := by
  induction n generalizing s with
  | zero => simpa only [Function.iterate_zero, id_eq, survival, mul_one] using bound s
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change K.transfer a (((K.transfer a)^[n]) f) s ≤ c * K.transfer a (K.survival a n) s
    calc
      _ ≤ K.transfer a (fun t => c * K.survival a n t) s := K.transfer_mono a ih s
      _ = _ := K.transfer_mul_const a c (K.survival a n) s

/-- A checked positive loss over one fixed block excludes an obstruction
appearing only at infinite depth in THIS kernel. The bound is uniform in
the current surviving state, not asserted uniform over different sources. -/
theorem survival_block_bound (a : Act) (h : ℕ) (q : ℝ) (qnonneg : 0 ≤ q)
    (block : ∀ s, K.survival a h s ≤ q) (k : ℕ) (s : Node) :
    K.survival a (h*k) s ≤ q^k := by
  induction k generalizing s with
  | zero => simp [survival]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, K.survival_add a h (h*k)]
    calc
      _ ≤ q^k * K.survival a h s :=
        K.transfer_iterate_le_survival a h (q^k) (K.survival a (h*k)) ih s
      _ ≤ q^k * q := mul_le_mul_of_nonneg_left (block s) (pow_nonneg qnonneg k)
      _ = q^(k+1) := (pow_succ q k).symm

theorem survival_block_tendsto_zero (a : Act) (h : ℕ) (q : ℝ)
    (qnonneg : 0 ≤ q) (qlt : q < 1) (block : ∀ s, K.survival a h s ≤ q) (s : Node) :
    Filter.Tendsto (fun k : ℕ => K.survival a (h*k) s) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun k => K.survival_nonneg a (h*k) s)
    (fun k => K.survival_block_bound a h q qnonneg block k s)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one qnonneg qlt

/-- The same block loss persists after conditioning on survival to ANY
earlier layer. A concentrating survivor profile cannot evade this bound. -/
theorem survival_future_block_le (a : Act) (h : ℕ) (q : ℝ)
    (block : ∀ s, K.survival a h s ≤ q) (n : ℕ) (s : Node) :
    K.survival a (n+h) s ≤ q * K.survival a n s := by
  rw [K.survival_add a n h]
  exact K.transfer_iterate_le_survival a n q (K.survival a h) block s

/-- Asymptotic stability after conditioning is not conservation of the
original probability. If enforcing NC to depth h*k still has positive
probability, its selection information costs at least k*(-log q). -/
theorem survival_selection_information_lower (a : Act) (h : ℕ) (q : ℝ)
    (qpos : 0 < q) (block : ∀ s, K.survival a h s ≤ q)
    (k : ℕ) (s : Node) (positive : 0 < K.survival a (h*k) s) :
    k * (-Real.log q) ≤ -Real.log (K.survival a (h*k) s) := by
  have hb := K.survival_block_bound a h q qpos.le block k s
  have hl := Real.log_le_log positive hb
  rw [Real.log_pow] at hl
  linarith

/-- Uniform positive cost for each further block, even after selecting an
arbitrarily late survivor population. Real.log at zero is deliberately not
used: extinct events do not have a finite conditioning cost. -/
theorem survival_selection_information_block (a : Act) (h : ℕ) (q : ℝ)
    (qpos : 0 < q) (block : ∀ s, K.survival a h s ≤ q)
    (n : ℕ) (s : Node) (positive : 0 < K.survival a (n+h) s) :
    -Real.log q ≤ -Real.log (K.survival a (n+h) s) + Real.log (K.survival a n s) := by
  have hb := K.survival_future_block_le a h q block n s
  have hn : 0 < K.survival a n s := lt_of_mul_lt_mul_right (by linear_combination positive + hb : 0 * q < K.survival a n s * q) qpos.le
  have hr : K.survival a (n+h) s / K.survival a n s ≤ q :=
    (div_le_iff₀ hn).mpr hb
  have hl := Real.log_le_log (div_pos positive hn) hr
  rw [Real.log_div positive.ne' hn.ne'] at hl
  linarith

end Kernel

/-! The state here is the ENTIRE weighted frontier. One action updates that
whole frontier. Taking the maximum at individual overlap nodes would silently
permit incompatible source-word choices; this construction does not do so. -/
namespace Shared

variable {Frontier : Type*} [Fintype Act] [Nonempty Act]

structure Game (Frontier Act : Type*) where
  step : Frontier → Act → Frontier
  mass : Frontier → ℝ
  mass_mono : ∀ x a, mass (step x a) ≤ mass x

namespace Game
variable (G : Game Frontier Act)

/-- Largest surviving mass after n globally shared moves. -/
noncomputable def worst (G : Game Frontier Act) : ℕ → Frontier → ℝ
  | 0 => G.mass
  | n+1 => fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun a => worst G n (G.step x a))

theorem worst_step_le (n : ℕ) (x : Frontier) (a : Act) :
    G.worst n (G.step x a) ≤ G.worst (n+1) x := by
  change _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun b => G.worst n (G.step x b))
  exact Finset.le_sup' (fun b => G.worst n (G.step x b)) (Finset.mem_univ a)

theorem worst_antitone_step (n : ℕ) (x : Frontier) :
    G.worst (n+1) x ≤ G.worst n x := by
  induction n generalizing x with
  | zero =>
    exact Finset.sup'_le Finset.univ_nonempty _ fun a _ => G.mass_mono x a
  | succ n ih =>
    apply Finset.sup'_le Finset.univ_nonempty
    intro a _
    exact (ih (G.step x a)).trans (G.worst_step_le n x a)

noncomputable def exposure (n : ℕ) (x : Frontier) : ℝ :=
  ∑ k ∈ Finset.range n, G.worst k x

/-- Exact finite-horizon identity separating present mass from delayed mass. -/
theorem shifted_exposure (n : ℕ) (x : Frontier) :
    (∑ k ∈ Finset.range n, G.worst (k+1) x) =
      G.exposure n x - G.mass x + G.worst n x := by
  induction n with
  | zero => simp [exposure, worst]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have he : G.exposure (n+1) x = G.exposure n x + G.worst n x := by
      simp [exposure, Finset.sum_range_succ]
    rw [he]
    ring

/-- A common potential valid for EVERY single shared action. No independent
choice is made at separate overlap nodes. -/
theorem exposure_drift (n : ℕ) (x : Frontier) (a : Act) :
    G.exposure n (G.step x a) ≤ G.exposure n x - G.mass x + G.worst n x := by
  rw [← G.shifted_exposure]
  exact Finset.sum_le_sum fun k _ => G.worst_step_le k x a

/-- A checked finite-horizon mass loss yields strict decrease even on a move
that has no immediate coincidence exit. It is not assumed for all sources. -/
theorem exposure_strict_of_loss (n : ℕ) (x : Frontier) (a : Act)
    (loss : G.worst n x < G.mass x) :
    G.exposure n (G.step x a) < G.exposure n x := by
  have h := G.exposure_drift n x a
  linarith

end Game
end Shared

/-- A finite positive mass, represented by its action on observables. Finite
weighted frontiers and their indexed pushes have this form. -/
structure Mass (Node : Type*) where
  eval : (Node → ℝ) →ₗ[ℝ] ℝ
  positive : ∀ f, (∀ s, 0 ≤ f s) → 0 ≤ eval f

namespace Kernel

variable (K : Kernel Node Act Edge)

def transferLinear (a : Act) : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) where
  toFun := K.transfer a
  map_add' f g := funext (K.transfer_add a f g)
  map_smul' c f := by
    ext s
    simp only [transfer, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- One action is applied to the entire mass. The edge sum is indexed, so
parallel occurrences are counted separately even when targets agree. -/
def push (ν : Mass Node) (a : Act) : Mass Node where
  eval := ν.eval.comp (K.transferLinear a)
  positive f hf := ν.positive _ (K.transfer_nonneg a hf)

theorem push_mass_le (ν : Mass Node) (a : Act) :
    (K.push ν a).eval (fun _ => 1) ≤ ν.eval (fun _ => 1) := by
  have h := ν.positive (fun s => 1 - K.transfer a (fun _ => 1) s)
    (fun s => sub_nonneg.mpr (K.transfer_one_le a s))
  have he : (fun s => 1 - K.transfer a (fun _ => 1) s) =
      (fun _ => (1 : ℝ)) - K.transfer a (fun _ => 1) := rfl
  rw [he, map_sub] at h
  change ν.eval (K.transfer a (fun _ => 1)) ≤ _
  linarith

/-- The shared-move game used above is produced from the actual indexed
substochastic rows, rather than supplied a separate decay assumption. -/
def measuredGame : Shared.Game (Mass Node) Act where
  step := K.push
  mass ν := ν.eval (fun _ => 1)
  mass_mono := K.push_mass_le

/-- Unit seed mass; no probabilistic witness is chosen. -/
def seedMass (s : Node) : Mass Node where
  eval := LinearMap.proj s
  positive f hf := hf s

end Kernel
end Foundations.Substitutions.Dynamics.SurvivalMass

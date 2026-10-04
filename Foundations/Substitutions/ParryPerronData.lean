import Foundations.Spectral.PerronData
import Foundations.Spectral.PFExistence
import Foundations.Substitutions.ParryReturnLattice

/-!
# Perron data of the Parry substitution, from the greedy orbit

For the Parry substitution of a canonical greedy orbit, the orbit states
`x_k` are a positive left eigenvector of the incidence matrix with eigenvalue
`β`: the greedy step `β x_k = d_{k+1} x_0 + x_{k+1}` is exactly column `k` of
`xᵀ M = β xᵀ`, because `σ(k) = 0^{d_{k+1}} · succ(k)`, `x_0 = 1`, and the
wrap or termination of the orbit identifies `x_N` with `x_m` or `0`.
The graph of the substitution is strongly connected, so Perron–Frobenius
supplies a positive right eigenvector, and its eigenvalue is forced to be `β`
by pairing with `x`. No positivity hypothesis on the relation is used.
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.Substitutions.ParryEndpoint
open Foundations.Spectral

section Counting

variable {N : ℕ}

/-- Weighted letter counts of a word are the sum of the weights along it. -/
theorem sum_count_mul (w : List (Fin N)) (f : Fin N → ℝ) :
    ∑ i, (w.count i : ℝ) * f i = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have h : ∀ i : Fin N, ((a :: w).count i : ℝ) * f i =
          (w.count i : ℝ) * f i + (if a = i then f i else 0) := by
        intro i
        by_cases hai : a = i
        · subst hai; simp [List.count_cons, add_mul]
        · simp [List.count_cons, hai]
      simp only [h, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      rw [Finset.sum_ite_eq]
      simp [add_comm]

end Counting

section Orbit

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

/-- The incidence matrix of the Parry substitution, as a real matrix. -/
noncomputable def parryMatrix (digits : List ℕ) (N : ℕ) (wrap : Option ℕ) (hn : 0 < N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ((incidenceMatrix (parrySubstitution digits N wrap hn) i j : ℕ) : ℝ)

theorem parryMatrix_nonneg (hn : 0 < N) (i j : Fin N) :
    0 ≤ parryMatrix digits N wrap hn i j := by
  unfold parryMatrix; positivity

/-- The orbit states, indexed by the letters. -/
noncomputable def orbitState (O : CanonicalGreedyOrbit digits N wrap) (a : Fin N) : ℝ :=
  O.state a.val

theorem orbitState_pos (O : CanonicalGreedyOrbit digits N wrap) (a : Fin N) :
    0 < orbitState O a := O.positive a.val a.isLt

/-- **The orbit states are a left eigenvector of the incidence matrix with
eigenvalue `β`.** -/
theorem orbitState_left_eigen (hn : 0 < N) (O : CanonicalGreedyOrbit digits N wrap)
    (j : Fin N) :
    ∑ i, parryMatrix digits N wrap hn i j * orbitState O i = O.beta * orbitState O j := by
  unfold parryMatrix
  simp only [incidenceMatrix_apply]
  rw [sum_count_mul]
  have hstep := O.step j.val j.isLt
  have hform := parrySubstitution_formula digits N wrap hn j
  rw [hform]
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul]
  have h0 : orbitState O (⟨0, hn⟩ : Fin N) = 1 := O.initial
  rw [h0, mul_one]
  have key : O.beta * orbitState O j =
      ((digits.getD j.val 0 : ℕ) : ℝ) + O.state (j.val + 1) := by
    unfold orbitState; linarith [hstep]
  rw [key]
  by_cases hj : j.val + 1 < N
  · simp only [dif_pos hj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold orbitState; simp
  · have hjN : j.val + 1 = N := by have := j.isLt; omega
    simp only [dif_neg hj]
    rcases Option.eq_none_or_eq_some wrap with hw | ⟨m, hw⟩
    · subst hw
      have := O.finite rfl
      simp only [List.map_nil, List.sum_nil, add_zero]
      rw [hjN, this]; ring
    · subst hw
      obtain ⟨hm, hs⟩ := O.periodic m rfl
      simp only [dif_pos hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      unfold orbitState
      simp only [Fin.val_mk]
      rw [hjN, hs]

end Orbit


section Connectivity

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

theorem parryMatrix_pow_nonneg (hn : 0 < N) (k : ℕ) (i j : Fin N) :
    0 ≤ (parryMatrix digits N wrap hn ^ k) i j := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (ih i l) (parryMatrix_nonneg hn l j)

/-- Walks compose: a walk `j ⇒ l` of length `a` and a walk `l ⇒ i` of length
`b` give a walk `j ⇒ i` of length `b + a`. -/
theorem walk_trans (hn : 0 < N) {a b : ℕ} {i l j : Fin N}
    (h1 : 0 < (parryMatrix digits N wrap hn ^ a) l j)
    (h2 : 0 < (parryMatrix digits N wrap hn ^ b) i l) :
    0 < (parryMatrix digits N wrap hn ^ (b + a)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h2 h1)
    (Finset.single_le_sum (f := fun x => (parryMatrix digits N wrap hn ^ b) i x *
      (parryMatrix digits N wrap hn ^ a) x j)
      (fun x _ => mul_nonneg (parryMatrix_pow_nonneg hn b i x)
        (parryMatrix_pow_nonneg hn a x j)) (Finset.mem_univ l))

theorem edge_of_mem (hn : 0 < N) {i j : Fin N}
    (h : i ∈ parrySubstitution digits N wrap hn j) :
    0 < parryMatrix digits N wrap hn i j := by
  unfold parryMatrix
  simp only [incidenceMatrix_apply]
  exact_mod_cast List.count_pos_iff.mpr h

theorem walk_one (hn : 0 < N) {i j : Fin N}
    (h : 0 < parryMatrix digits N wrap hn i j) :
    0 < (parryMatrix digits N wrap hn ^ 1) i j := by
  rwa [pow_one]

theorem succ_mem (hn : 0 < N) (j : Fin N) (hj : j.val + 1 < N) :
    (⟨j.val + 1, hj⟩ : Fin N) ∈ parrySubstitution digits N wrap hn j := by
  rw [parrySubstitution_formula]
  simp [hj]

theorem wrap_mem (hn : 0 < N) {m : ℕ} (hm : m < N) (hw : wrap = some m) :
    (⟨m, hm⟩ : Fin N) ∈ parrySubstitution digits N wrap hn ⟨N - 1, by omega⟩ := by
  rw [parrySubstitution_formula]
  have : ¬ (N - 1 + 1 < N) := by omega
  simp [this, hw, hm]

theorem zero_mem (hn : 0 < N) (j : Fin N) (hd : 0 < digits.getD j.val 0) :
    (⟨0, hn⟩ : Fin N) ∈ parrySubstitution digits N wrap hn j := by
  rw [parrySubstitution_formula]
  exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)

/-- Walks along the successor chain. -/
theorem chain_walk (hn : 0 < N) :
    ∀ (t j : ℕ) (ht : t < N) (hj : j ≤ t),
      ∃ k, 0 < (parryMatrix digits N wrap hn ^ k) (⟨t, ht⟩ : Fin N) ⟨j, by omega⟩ := by
  intro t
  induction t with
  | zero =>
      intro j ht hj
      have : j = 0 := by omega
      subst this
      exact ⟨0, by simp⟩
  | succ t ih =>
      intro j ht hj
      by_cases hjt : j = t + 1
      · subst hjt; exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := ih j (by omega) (by omega)
        refine ⟨1 + k, walk_trans hn hk (walk_one hn (edge_of_mem hn ?_))⟩
        exact succ_mem hn ⟨t, by omega⟩ ht

end Connectivity

section StrongConnectivity

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

/-- **The graph of the Parry substitution of a canonical greedy orbit is
strongly connected.** `0` reaches every letter along the successor chain, and
every letter reaches `0`: through the terminal digit when the orbit is finite,
through the positive digit on the cycle when it is periodic. -/
theorem parry_hConn (hn : 0 < N) (O : CanonicalGreedyOrbit digits N wrap) :
    ∀ i j : Fin N, ∃ k, 0 < (parryMatrix digits N wrap hn ^ k) i j := by
  have hreach : ∀ i : Fin N, ∃ k, 0 < (parryMatrix digits N wrap hn ^ k) i ⟨0, hn⟩ :=
    fun i => chain_walk (digits := digits) (wrap := wrap) hn i.val 0 i.isLt (Nat.zero_le _)
  have hto : ∀ j : Fin N, ∃ k, 0 < (parryMatrix digits N wrap hn ^ k) ⟨0, hn⟩ j := by
    intro j
    obtain ⟨k1, hk1⟩ := chain_walk (digits := digits) (wrap := wrap) hn (N - 1) j.val (by omega) (by have := j.isLt; omega)
    rcases Option.eq_none_or_eq_some wrap with hw | ⟨m, hw⟩
    · subst hw
      have hd := O.terminal_positive hn rfl
      have e := edge_of_mem (digits := digits) (wrap := none) hn
        (zero_mem (digits := digits) (wrap := none) hn (⟨N - 1, by omega⟩ : Fin N) hd)
      exact ⟨1 + k1, walk_trans hn hk1 (walk_one hn e)⟩
    · subst hw
      obtain ⟨_, hmN, _⟩ := O.wrap_constraints hn m rfl
      obtain ⟨js, hmj, hjN, hdpos⟩ := O.cycle_positive m rfl
      have ew := edge_of_mem (digits := digits) (wrap := some m) hn
        (wrap_mem (digits := digits) (wrap := some m) hn hmN rfl)
      obtain ⟨k2, hk2⟩ := chain_walk (digits := digits) (wrap := some m) hn js m hjN hmj
      have ez := edge_of_mem (digits := digits) (wrap := some m) hn
        (zero_mem (digits := digits) (wrap := some m) hn (⟨js, hjN⟩ : Fin N) hdpos)
      have w1 := walk_trans hn hk1 (walk_one hn ew)
      have w2 := walk_trans hn w1 hk2
      exact ⟨1 + (k2 + (1 + k1)), walk_trans hn w2 (walk_one hn ez)⟩
  intro i j
  obtain ⟨k1, hk1⟩ := hto j
  obtain ⟨k2, hk2⟩ := hreach i
  exact ⟨k2 + k1, walk_trans hn hk1 hk2⟩

end StrongConnectivity

section Generic

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The incidence matrix as a real matrix, `M i j` = count of `i` in `σ j`. -/
noncomputable def incMat (σ : Substitution A) : Matrix A A ℝ :=
  fun i j => ((incidenceMatrix σ i j : ℕ) : ℝ)

/-- A positive left eigenvector of a strongly connected incidence matrix gives a
positive right eigenvector with the same eigenvalue: Perron–Frobenius, with the
eigenvalue pinned by pairing with the left eigenvector. -/
theorem right_eigen_of_left [Nonempty A] (σ : Substitution A) (x : A → ℝ)
    (hx : ∀ a, 0 < x a) (β : ℝ)
    (hleft : ∀ j, ∑ i, incMat σ i j * x i = β * x j)
    (hconn : ∀ i j, ∃ k, 0 < (incMat σ ^ k) i j) :
    ∃ v : A → ℝ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, incMat σ i j * v j = β * v i := by
  by_cases hN : Nontrivial A
  · obtain ⟨v, lam, hlam, hv, heig⟩ := perron_exists_of_irreducible (incMat σ)
      (fun i j => by unfold incMat; positivity) hconn
    have hS : 0 < ∑ i, x i * v i :=
      Finset.sum_pos (fun i _ => mul_pos (hx i) (hv i))
        ⟨Classical.arbitrary A, Finset.mem_univ _⟩
    have h1 : ∑ i, x i * (∑ j, incMat σ i j * v j) =
        ∑ j, v j * (∑ i, incMat σ i j * x i) := by
      calc _ = ∑ i, ∑ j, x i * (incMat σ i j * v j) := by simp_rw [Finset.mul_sum]
        _ = ∑ j, ∑ i, x i * (incMat σ i j * v j) := Finset.sum_comm
        _ = _ := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hL : ∑ i, x i * (∑ j, incMat σ i j * v j) = lam * ∑ i, x i * v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [heig i]; ring
    have hR : ∑ j, v j * (∑ i, incMat σ i j * x i) = β * ∑ i, x i * v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hleft j]; ring
    have hlb : lam = β := mul_right_cancel₀ hS.ne' (hL.symm.trans (h1.trans hR))
    exact ⟨v, hv, fun i => by rw [← hlb]; exact heig i⟩
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hN
    haveI : Unique A := @Unique.mk' A ⟨Classical.arbitrary A⟩ _
    refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    have h := hleft i
    have hi : i = default := Subsingleton.elim _ _
    subst hi
    simp only [Fintype.sum_unique, mul_one] at h ⊢
    have := hx default
    exact mul_right_cancel₀ this.ne' h

/-- **Perron data from a positive left eigenvector of a strongly connected
incidence matrix.** -/
noncomputable def perronDataOfLeftEigen [Nonempty A] (σ : Substitution A) (x : A → ℝ)
    (hx : ∀ a, 0 < x a) (β : ℝ) (hβ : 1 < β)
    (hleft : ∀ j, ∑ i, incMat σ i j * x i = β * x j)
    (hconn : ∀ i j, ∃ k, 0 < (incMat σ ^ k) i j) : PerronData σ := by
  classical
  have hex := right_eigen_of_left σ x hx β hleft hconn
  let v : A → ℝ := hex.choose
  have hv : ∀ i, 0 < v i := hex.choose_spec.1
  have hveig := hex.choose_spec.2
  let s : ℝ := Real.sqrt (∑ i, (v i) ^ 2)
  have hsq : 0 < ∑ i, (v i) ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (hv i) 2) ⟨Classical.arbitrary A, Finset.mem_univ _⟩
  have hs : 0 < s := Real.sqrt_pos.mpr hsq
  have hs2 : s ^ 2 = ∑ i, (v i) ^ 2 := Real.sq_sqrt hsq.le
  let w : A → ℝ := fun i => v i / s
  have hw : ∀ i, 0 < w i := fun i => div_pos (hv i) hs
  have hT : 0 < ∑ i, w i * x i :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i)) ⟨Classical.arbitrary A, Finset.mem_univ _⟩
  let T : ℝ := ∑ i, w i * x i
  exact
    { lam := β
      lam_gt_one := hβ
      omega := w
      omega_pos := hw
      omega_dual := fun i => x i / T
      omega_dual_pos := fun i => div_pos (hx i) hT
      eigen_omega := fun i => by
        have := hveig i
        have e : ∑ j, ((incidenceMatrix σ i j : ℕ) : ℝ) * w j
            = (∑ j, incMat σ i j * v j) / s := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by unfold incMat; ring
        rw [e, this]; simp only [w]; ring
      eigen_omega_dual := fun j => by
        have e : ∑ i, ((incidenceMatrix σ i j : ℕ) : ℝ) * (x i / T)
            = (∑ i, incMat σ i j * x i) / T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by unfold incMat; ring
        rw [e, hleft j]; ring
      omega_unit := by
        simp only [w, div_pow]
        rw [← Finset.sum_div, ← hs2, div_self (pow_pos hs 2).ne']
      pairing_one := by
        simp only [w]
        have : ∑ i, w i * (x i / T) = (∑ i, w i * x i) / T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; exact div_self hT.ne' }

@[simp] theorem perronDataOfLeftEigen_lam [Nonempty A] (σ : Substitution A) (x : A → ℝ)
    (hx : ∀ a, 0 < x a) (β : ℝ) (hβ : 1 < β)
    (hleft : ∀ j, ∑ i, incMat σ i j * x i = β * x j)
    (hconn : ∀ i j, ∃ k, 0 < (incMat σ ^ k) i j) :
    (perronDataOfLeftEigen σ x hx β hβ hleft hconn).lam = β := rfl

theorem perronDataOfLeftEigen_scale [Nonempty A] (σ : Substitution A) (x : A → ℝ)
    (hx : ∀ a, 0 < x a) (β : ℝ) (hβ : 1 < β)
    (hleft : ∀ j, ∑ i, incMat σ i j * x i = β * x j)
    (hconn : ∀ i j, ∃ k, 0 < (incMat σ ^ k) i j) :
    ∃ T : ℝ, ∀ a, (perronDataOfLeftEigen σ x hx β hβ hleft hconn).omega_dual a = x a / T :=
  ⟨_, fun a => rfl⟩

end Generic

section Assembly

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

/-- **Perron data of the Parry substitution of a canonical greedy orbit**, with
eigenvalue `β`. Built from the orbit alone: no sign or positivity hypothesis on
the relation. -/
noncomputable def parryPerronData (hn : 0 < N) (O : CanonicalGreedyOrbit digits N wrap) :
    PerronData (parrySubstitution digits N wrap hn) :=
  haveI : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  perronDataOfLeftEigen (parrySubstitution digits N wrap hn) (orbitState O)
    (orbitState_pos O) O.beta O.beta_gt_one (orbitState_left_eigen hn O) (parry_hConn hn O)

end Assembly

end Foundations.Substitutions.ParryReturn

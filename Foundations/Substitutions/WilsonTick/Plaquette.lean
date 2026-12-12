import Foundations.Substitutions.WilsonTick.Orientation

/-! The even plaquette expansion, by matrix multiplication and normalized trace.

On a face `p` with steps `k = 0..3`, let `X k`, `X' k` be the matrices that the two replicas read
there (a link value or its inverse). Put `A k = (X k + X' k)/2` and `B k = (X k - X' k)/2`. The
factor of copy 1 under orientation bit `b` is `A k + (-1)^b B k`; copy 2 uses the opposite bit.

* `expand`: `∏ₖ (A k + (-1)^{z k} B k) = ∑_s χ_s(z) · M_s`, where `M_s` is the ordered product
  taking `B k` where `s k = 1` and `A k` elsewhere (matrix multiplication, any ring).
* `faceTerm_expand`: the sum of both copies' prices on `p` is
  `2 - ∑_s χ_s(σ ∘ links) (1 + (-1)^{|s|}) ntr(M_s)`, with `ntr` the normalized real trace.
  Odd `s` cancel; even `s` are doubled.
* `J_expand`: for `w ≠ 0`, `J p w = β ∑_{s ↦ w} (1 + (-1)^{|s|}) ntr(M_s)` exactly.
* `J_bound` (provisional constant, Frobenius norm):
  `|J p w| ≤ 2|β| ∑_{s ↦ w} ∏ₖ (s k = 0 ? √r : d_{link k}/2)` with
  `d_l = ‖U_l - U'_l‖_F` the replica disagreement on link `l`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset Parity YM YM.Lattice YM.Wilson
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Expansion of an ordered product -/

section Expand

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The ordered monomial: `B k` where `s k = 1`, `A k` elsewhere. -/
def mono {m : ℕ} (A B : Fin m → R) (s : Fin m → ZMod 2) : R :=
  (List.ofFn fun k => if s k = 0 then A k else B k).prod

lemma sum_cons {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (m + 1) → ZMod 2) → M) :
    ∑ s, F s = ∑ b : ZMod 2, ∑ s' : Fin m → ZMod 2, F (Fin.cons b s') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2) _ _ fun _ => rfl).symm

lemma chi_cons {m : ℕ} (b : ZMod 2) (s' : Fin m → ZMod 2) (z : Fin (m + 1) → ZMod 2) :
    chi (Fin.cons b s' : Fin (m + 1) → ZMod 2) z = sg (b * z 0) * chi s' (fun k => z k.succ) := by
  unfold chi; rw [Fin.sum_univ_succ, sg_add]; simp

lemma mono_cons {m : ℕ} (A B : Fin (m + 1) → R) (b : ZMod 2) (s' : Fin m → ZMod 2) :
    mono A B (Fin.cons b s') =
      (if b = 0 then A 0 else B 0) * mono (fun k => A k.succ) (fun k => B k.succ) s' := by
  simp [mono, List.ofFn_succ]

/-- **Multilinear expansion** of the ordered product of `A k ± B k`. -/
theorem expand : ∀ {m : ℕ} (A B : Fin m → R) (z : Fin m → ZMod 2),
    (List.ofFn fun k => A k + sg (z k) • B k).prod = ∑ s, chi s z • mono A B s
  | 0, A, B, z => by simp [mono, chi]
  | m + 1, A, B, z => by
    rw [List.ofFn_succ, List.prod_cons,
      expand (fun k => A k.succ) (fun k => B k.succ) (fun k => z k.succ), sum_cons]
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h01, Finset.sum_pair z2_one_ne.symm]
    simp only [chi_cons, mono_cons, zero_mul, one_mul, sg_zero, if_neg z2_one_ne, if_true]
    rw [add_mul, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun s' _ => by rw [mul_smul_comm]
    · exact sum_congr rfl fun s' _ => by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

end Expand

/-! ### The actual Wilson face -/

variable {G : Gauge} {n : Side}

/-- The four steps of a face. -/
def fsteps (p : Face (Per n)) : Fin 4 → Step :=
  ![posDir p.2.val.1, posDir p.2.val.2, negDir p.2.val.1, negDir p.2.val.2]

/-- The four sites where the steps start. -/
def fpos (p : Face (Per n)) : Fin 4 → Four (Per n) :=
  ![p.1, p.1 + (posDir p.2.val.1).vec, p.1 + (posDir p.2.val.1).vec + (posDir p.2.val.2).vec,
    p.1 + (posDir p.2.val.1).vec + (posDir p.2.val.2).vec + (negDir p.2.val.1).vec]

/-- The link read by step `k`. -/
def flink (p : Face (Per n)) (k : Fin 4) : Edge (Four (Per n)) := (fsteps p k).used (fpos p k)

lemma face_list (V : Config G n) (p : Face (Per n)) :
    faceValue V p = (List.ofFn fun k => (fsteps p k).read V (fpos p k)).prod := by
  simp [faceValue, square, travel, List.ofFn_succ, fsteps, fpos]

lemma mat_prod (l : List G.El) : G.mat l.prod = (l.map G.mat).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The matrix that replica `U` reads at step `k`. -/
def Xm (U : Config G n) (p : Face (Per n)) (k : Fin 4) : G.Mat := G.mat ((fsteps p k).read U (fpos p k))

/-- Midpoint of the two replicas' factors. -/
def Am (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) : G.Mat := (1 / 2 : ℝ) • (Xm U p k + Xm U' p k)

/-- Half difference of the two replicas' factors. -/
def Bm (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) : G.Mat := (1 / 2 : ℝ) • (Xm U p k - Xm U' p k)

lemma read_label (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) (d : Step) (x : Four (Per n)) :
    d.read (label U U' σ) x = if σ (d.used x) = 0 then d.read U x else d.read U' x := by
  unfold Step.read label; split_ifs <;> rfl

lemma factor_label (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) (p : Face (Per n)) (k : Fin 4) :
    G.mat ((fsteps p k).read (label U U' σ) (fpos p k)) = Am U U' p k + sg (σ (flink p k)) • Bm U U' p k := by
  rw [read_label]
  unfold Am Bm flink
  rcases z2_cases (σ ((fsteps p k).used (fpos p k))) with h | h
  · rw [if_pos h, h, sg_zero]; unfold Xm; module
  · rw [if_neg (h ▸ z2_one_ne), h, sg_one]; unfold Xm; module

/-- Copy 1 on face `p`, expanded. -/
theorem face_expand (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) (p : Face (Per n)) :
    G.mat (faceValue (label U U' σ) p) = ∑ s, chi s (σ ∘ flink p) • mono (Am U U' p) (Bm U U' p) s := by
  rw [face_list, mat_prod, List.map_ofFn]
  simp only [Function.comp_def, factor_label]
  exact expand _ _ _

/-- Copy 2 on face `p`: the same monomials, odd ones with the opposite sign. -/
theorem face_expand' (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) (p : Face (Per n)) :
    G.mat (faceValue (label U' U σ) p) =
      ∑ s, (chi s (σ ∘ flink p) * sg (∑ k, s k)) • mono (Am U U' p) (Bm U U' p) s := by
  rw [← label_flip, face_expand]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  have : (σ + ones) ∘ flink p = σ ∘ flink p + fun _ => 1 := rfl
  rw [this, chi_add_right]
  congr 1
  simp [chi]

/-- The normalized real trace. -/
def ntr (M : G.Mat) : ℝ := M.trace.re / G.repDim

lemma price_ntr (g : G.El) : G.price g = 1 - ntr (G.mat g) := rfl

lemma ntr_sum {α : Type*} (t : Finset α) (c : α → ℝ) (M : α → G.Mat) :
    ntr (∑ a ∈ t, c a • M a) = ∑ a ∈ t, c a * ntr (M a) := by
  unfold ntr
  rw [Matrix.trace_sum, Complex.re_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_div_assoc]

/-- **Even plaquette expansion**: both copies' prices on one face. -/
theorem faceTerm_expand (U U' : Config G n) (p : Face (Per n)) (σ : Edge (Four (Per n)) → ZMod 2) :
    faceTerm U U' p σ = 2 - ∑ s, chi s (σ ∘ flink p) * (1 + sg (∑ k, s k)) *
      ntr (mono (Am U U' p) (Bm U U' p) s) := by
  unfold faceTerm
  rw [price_ntr, price_ntr, face_expand, face_expand', ntr_sum, ntr_sum]
  have : ∑ s, chi s (σ ∘ flink p) * (1 + sg (∑ k, s k)) * ntr (mono (Am U U' p) (Bm U U' p) s) =
      ∑ s, chi s (σ ∘ flink p) * ntr (mono (Am U U' p) (Bm U U' p) s) +
        ∑ s, chi s (σ ∘ flink p) * sg (∑ k, s k) * ntr (mono (Am U U' p) (Bm U U' p) s) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; ring

/-- Push a position pattern forward to links. -/
def push {m : ℕ} (f : Fin m → Edge (Four (Per n))) (s : Fin m → ZMod 2) :
    Edge (Four (Per n)) → ZMod 2 :=
  fun l => ∑ k, if f k = l then s k else 0

lemma chi_push {m : ℕ} (f : Fin m → Edge (Four (Per n))) (s : Fin m → ZMod 2)
    (σ : Edge (Four (Per n)) → ZMod 2) : chi s (σ ∘ f) = chi (push f s) σ := by
  unfold chi push
  congr 1
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [sum_ite_eq]

lemma coeff_poly {L : Type*} [Fintype L] [DecidableEq L] {α : Type*} [Fintype α] (c : ℝ)
    (a : α → ℝ) (v : α → L → ZMod 2) (w : L → ZMod 2) :
    coeff (fun σ => c + ∑ s, a s * chi (v s) σ) w =
      (if w = 0 then c else 0) + ∑ s, if v s = w then a s else 0 := by
  have h1 := coeff_add (fun _ => c) (fun σ => ∑ s, a s * chi (v s) σ) w
  have h2 := coeff_sum univ (fun s σ => a s * chi (v s) σ) w
  try simp only at h1 h2
  rw [h1, h2, coeff_const]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have h3 := coeff_smul (a s) (chi (v s)) w
  try simp only at h3
  rw [h3, coeff_chi]
  split_ifs <;> ring

/-- **Exact orientation coefficients** of the Wilson face `p`. -/
theorem J_expand (β : ℝ) (U U' : Config G n) (p : Face (Per n)) (w : Edge (Four (Per n)) → ZMod 2)
    (hw : w ≠ 0) :
    J β U U' p w = β * ∑ s, if push (flink p) s = w then
      (1 + sg (∑ k, s k)) * ntr (mono (Am U U' p) (Bm U U' p) s) else 0 := by
  have hfun : faceTerm U U' p = fun σ => 2 + ∑ s, (-((1 + sg (∑ k, s k)) *
      ntr (mono (Am U U' p) (Bm U U' p) s))) * chi (push (flink p) s) σ := by
    funext σ
    rw [faceTerm_expand, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [chi_push]; ring
  unfold J
  rw [hfun, coeff_poly, if_neg hw, zero_add, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-! ### Provisional coefficient bound -/

lemma entry_le (M : G.Mat) (i : Fin G.repDim) : ‖M i i‖ ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def]
  have h : ‖M i i‖ ^ (2 : ℝ) ≤ ∑ a, ∑ b, ‖M a b‖ ^ (2 : ℝ) :=
    (single_le_sum (f := fun b => ‖M i b‖ ^ (2 : ℝ)) (fun _ _ => by positivity) (mem_univ i)).trans
      (single_le_sum (f := fun a => ∑ b, ‖M a b‖ ^ (2 : ℝ)) (fun _ _ => sum_nonneg fun _ _ => by positivity)
        (mem_univ i))
  calc ‖M i i‖ = (‖M i i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

lemma ntr_le (M : G.Mat) : |ntr M| ≤ ‖M‖ := by
  unfold ntr
  have hr : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  calc |M.trace.re| ≤ ‖M.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin G.repDim, ‖M‖ := sum_le_sum fun i _ => entry_le M i
    _ = ‖M‖ * G.repDim := by simp [mul_comm]

lemma norm_mono_le : ∀ {m : ℕ} (A B : Fin (m + 1) → G.Mat) (s : Fin (m + 1) → ZMod 2),
    ‖mono A B s‖ ≤ ∏ k, ‖if s k = 0 then A k else B k‖
  | 0, A, B, s => by simp [mono]
  | m + 1, A, B, s => by
    unfold mono
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    refine (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_mono_le (fun k => A k.succ) (fun k => B k.succ) (fun k => s k.succ)

/-- Frobenius disagreement of the two replicas on a link. -/
def dlink (U U' : Config G n) (l : Edge (Four (Per n))) : ℝ := ‖G.mat (U l) - G.mat (U' l)‖

lemma Xm_norm (U : Config G n) (p : Face (Per n)) (k : Fin 4) : ‖Xm U p k‖ = Real.sqrt G.repDim := by
  unfold Xm; exact Gauge.unitary_frob (G.mat_mul_star _)

lemma Am_norm (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) : ‖Am U U' p k‖ ≤ Real.sqrt G.repDim := by
  unfold Am
  rw [norm_smul]
  calc ‖(1 / 2 : ℝ)‖ * ‖Xm U p k + Xm U' p k‖ ≤ 1 / 2 * (‖Xm U p k‖ + ‖Xm U' p k‖) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by rw [Xm_norm, Xm_norm]; ring

lemma Bm_norm (U U' : Config G n) (p : Face (Per n)) (k : Fin 4) :
    ‖Bm U U' p k‖ = dlink U U' (flink p k) / 2 := by
  unfold Bm Xm dlink flink
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  unfold Step.read
  split_ifs
  · rw [G.mat_inv, G.mat_inv, ← star_sub, Matrix.star_eq_conjTranspose,
      Matrix.frobenius_norm_conjTranspose]; ring
  · ring

/-- **Provisional bound** on the exact orientation coefficients (Frobenius constants). -/
theorem J_bound (β : ℝ) (U U' : Config G n) (p : Face (Per n)) (w : Edge (Four (Per n)) → ZMod 2)
    (hw : w ≠ 0) :
    |J β U U' p w| ≤ 2 * |β| * ∑ s, if push (flink p) s = w then
      ∏ k, (if s k = 0 then Real.sqrt G.repDim else dlink U U' (flink p k) / 2) else 0 := by
  rw [J_expand β U U' p w hw, abs_mul]
  have key : |∑ s, (if push (flink p) s = w then
      (1 + sg (∑ k, s k)) * ntr (mono (Am U U' p) (Bm U U' p) s) else 0)| ≤
      2 * ∑ s, (if push (flink p) s = w then
        ∏ k, (if s k = 0 then Real.sqrt G.repDim else dlink U U' (flink p k) / 2) else 0) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    split_ifs
    · have hsg : |1 + sg (∑ k, s k)| ≤ 2 := by
        rcases sg_pm (∑ k, s k) with h | h <;> rw [h] <;> norm_num
      rw [abs_mul]
      refine mul_le_mul hsg ((ntr_le _).trans ((norm_mono_le _ _ s).trans ?_)) (abs_nonneg _) (by norm_num)
      refine prod_le_prod (fun k _ => norm_nonneg _) fun k _ => ?_
      split_ifs
      · exact Am_norm U U' p k
      · exact (Bm_norm U U' p k).le
    · simp
  calc |β| * _ ≤ |β| * (2 * _) := mul_le_mul_of_nonneg_left key (abs_nonneg β)
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient

/- Ravel Project, various models
Dan Rust and Claude, common-matrix S-adic manuscript. Generalized
from the project proof for nonsingular incidence matrices. -/
import Foundations.Substitutions.AdelicSadic.Uniform
namespace PisotSpec.AdelicSadic

open Matrix PisotSpec PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators

noncomputable section
def directiveIter {d : ℕ} (F : Family d) (σ : ℕ → F.ι) :
    ℕ → Fin d → List (Fin d)
  | 0, a => [a]
  | n + 1, a => (directiveIter F σ n a).flatMap ((F.subst (σ n)).iter 1)

/-- Every prefix product of a compatible family has incidence matrix `F.mat^n`
(`lem:matrix` in `sadic_common_matrix_Rust_Claude.tex`). -/
theorem directive_iter_ab {d : ℕ} (F : Family d) (σ : ℕ → F.ι)
    (n : ℕ) (a : Fin d) :
    ab (directiveIter F σ n a) = (F.mat ^ n) *ᵥ Pi.single a 1 := by
  induction n with
  | zero =>
    simp only [directiveIter, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | succ n ih =>
    simp only [directiveIter]
    have step (w : List (Fin d)) :
        ab (w.flatMap ((F.subst (σ n)).iter 1)) = F.mat *ᵥ ab w := by
      have h := ab_flatMap_iter (F.subst (σ n)) 1 w
      simp only [pow_one, F.same_mat (σ n)] at h
      exact h
    rw [step, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Word composition `s_1 ∘ ... ∘ s_n` for a finite list `w : List F.ι` acting on a letter. -/
def directiveWord {d : ℕ} (F : Family d) : List F.ι → Fin d → List (Fin d)
  | [], a => [a]
  | s :: w, a => ((F.subst s).iter 1 a).flatMap (fun b => directiveWord F w b)

/-- Every finite word product over `F` has incidence matrix `F.mat ^ w.length`. -/
theorem directive_word_ab {d : ℕ} (F : Family d) (w : List F.ι) (a : Fin d) :
    ab (directiveWord F w a) = (F.mat ^ w.length) *ᵥ Pi.single a 1 := by
  induction w generalizing a with
  | nil =>
    simp only [directiveWord, List.length_nil, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | cons s w ih =>
    simp only [directiveWord, List.length_cons]
    have hflat : ∀ u : List (Fin d),
        ab (u.flatMap (fun b => directiveWord F w b)) = (F.mat ^ w.length) *ᵥ ab u := by
      intro u
      induction u with
      | nil =>
        have h0 : ab ([] : List (Fin d)) = 0 := by ext; simp [ab]
        simp [h0]
      | cons x xs ihu =>
        simp only [List.flatMap_cons, ab_append, ih x, ihu]
        have hxs : ab (x :: xs) = Pi.single x 1 + ab xs := by
          funext c
          by_cases hc : c = x
          · subst hc; simp [ab]; ring
          · simp [ab, hc, Ne.symm hc]
        rw [hxs, Matrix.mulVec_add]
    have hsingle : ab ((F.subst s).iter 1 a) = F.mat *ᵥ Pi.single a 1 := by
      have h1 := ab_flatMap_iter (F.subst s) 1 [a]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one,
        F.same_mat s] at h1
      have ha : ab [a] = Pi.single a 1 := by
        funext c
        by_cases hc : c = a
        · subst hc; simp [ab]
        · simp [ab, hc, Ne.symm hc]
      rwa [ha] at h1
    rw [hflat, hsingle, pow_succ, Matrix.mulVec_mulVec]

section DualPartition

/-- Height functional `ψ(x) = ⟨v, x⟩` along a left Perron eigenvector `v : Fin d → ℝ`. -/
def psi {d : ℕ} (v : Fin d → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, v i * (x i : ℝ)

theorem psi_add {d : ℕ} (v : Fin d → ℝ) (x y : Fin d → ℤ) :
    psi v (x + y) = psi v x + psi v y := by
  simp only [psi, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem psi_sub {d : ℕ} (v : Fin d → ℝ) (x y : Fin d → ℤ) :
    psi v (x - y) = psi v x - psi v y := by
  simp only [psi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem psi_mulVec {d : ℕ} (F : Family d) (v : Fin d → ℝ)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (y : Fin d → ℤ) :
    psi v (F.mat *ᵥ y) = F.beta * psi v y := by
  simp only [psi, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i : Fin d, v i * ((F.mat i j : ℝ) * (y j : ℝ))
      = (∑ i : Fin d, v i * (F.mat i j : ℝ)) * (y j : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = F.beta * v j * (y j : ℝ) := by rw [hv_left j]
    _ = F.beta * (v j * (y j : ℝ)) := by ring

theorem psi_ab_eq_sum {d : ℕ} (v : Fin d → ℝ) (w : List (Fin d)) :
    psi v (ab w) = (w.map v).sum := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simp [psi, ab]
  | cons a w ih =>
    have hab : ab (a :: w) = Pi.single a 1 + ab w := by
      funext c
      by_cases hc : c = a
      · subst hc; simp [ab]; ring
      · simp [ab, hc, Ne.symm hc]
    rw [hab, psi_add, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [psi]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

theorem psi_ab_iter_one {d : ℕ} (F : Family d) (v : Fin d → ℝ)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (s : F.ι) (j : Fin d) :
    psi v (ab ((F.subst s).iter 1 j)) = F.beta * v j := by
  have h1 := ab_flatMap_iter (F.subst s) 1 [j]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one,
    F.same_mat s] at h1
  have hj : ab [j] = Pi.single j 1 := by
    funext c
    by_cases hc : c = j
    · subst hc; simp [ab]
    · simp [ab, hc, Ne.symm hc]
  rw [hj] at h1
  rw [h1, psi_mulVec F v hv_left]
  congr 1
  simp only [psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Height-`h` face collection `Γ_h = {(x, i) ∈ ℤ^d × Fin d | h ≤ ψ(x) < h + v_i}`. -/
def Gamma {d : ℕ} (v : Fin d → ℝ) (h : ℝ) (x : Fin d → ℤ) (i : Fin d) : Prop :=
  h ≤ psi v x ∧ psi v x < h + v i

/-- **Lemma `lem:dual` (`sadic_common_matrix_Rust_Claude.tex`)**:
For any `s : F.ι`, height `h : ℝ`, and face `(y, j) ∈ Γ_{h / β}`, there exists a unique
index `t < ((F.subst s).iter 1 j).length` (determining `p = w.take t`, `i = w[t]`, and
`x = F.mat *ᵥ y - ab p`) such that `(x, i) ∈ Γ_h` and `F.mat *ᵥ y = x + ab p`. -/
theorem dual_partition {d : ℕ} (F : Family d) (v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j)
    (hβ : 0 < F.beta)
    (s : F.ι) (h : ℝ) (y : Fin d → ℤ) (j : Fin d)
    (hy : Gamma v (h / F.beta) y j) :
    ∃! t : Fin ((F.subst s).iter 1 j).length,
      let w := (F.subst s).iter 1 j
      let p := w.take t.val
      let i := w[t.val]
      let x := F.mat *ᵥ y - ab p
      Gamma v h x i ∧ F.mat *ᵥ y = x + ab p := by
  let w := (F.subst s).iter 1 j
  have hsum : (w.map v).sum = F.beta * v j := by
    rw [← psi_ab_eq_sum, psi_ab_iter_one F v hv_left s j]
  have hy1 : h ≤ psi v (F.mat *ᵥ y) := by
    rw [psi_mulVec F v hv_left]
    exact (div_le_iff₀' hβ).mp hy.1
  have hy2 : psi v (F.mat *ᵥ y) < h + F.beta * v j := by
    rw [psi_mulVec F v hv_left]
    have hmul := mul_lt_mul_of_pos_left hy.2 hβ
    rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at hmul
    exact hmul
  have hstep : ∀ k ≤ w.length,
      psi v (ab (w.take k)) = ((w.take k).map v).sum := fun k _ => psi_ab_eq_sum v _
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ w.length →
      ((w.take a).map v).sum ≤ ((w.take b).map v).sum := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hk_lt : k < w.length := Nat.lt_of_succ_le hb
      rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact (ih hk_lt.le).trans (le_add_of_nonneg_right (hv_pos _).le)
  have hstrict : ∀ a b : ℕ, (hab : a < b) → (hb : b ≤ w.length) →
      ((w.take a).map v).sum + v (w[a]'(Nat.lt_of_lt_of_le hab hb)) ≤ ((w.take b).map v).sum := by
    intro a b hab hb
    have h1 : ((w.take (a + 1)).map v).sum =
        ((w.take a).map v).sum + v (w[a]'(Nat.lt_of_lt_of_le hab hb)) := by
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le hab hb),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← h1]
    exact hmono (a + 1) b hab hb
  have hex : ∃ t : Fin w.length,
      h + ((w.take t.val).map v).sum ≤ psi v (F.mat *ᵥ y) ∧
      psi v (F.mat *ᵥ y) < h + ((w.take (t.val + 1)).map v).sum := by
    have hw_ne : 0 < w.length := by
      by_contra h0
      have hlen0 : w.length = 0 := by omega
      have hw0 : w = [] := List.length_eq_zero_iff.mp hlen0
      rw [hw0, List.map_nil, List.sum_nil] at hsum
      have := mul_pos hβ (hv_pos j)
      linarith
    let S := Finset.univ.filter (fun t : Fin w.length =>
      h + ((w.take t.val).map v).sum ≤ psi v (F.mat *ᵥ y))
    have hS_ne : S.Nonempty := by
      refine ⟨⟨0, hw_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hy1
    obtain ⟨t, htS, ht_max⟩ := Finset.exists_max_image S (fun t : Fin w.length => t.val) hS_ne
    refine ⟨t, (Finset.mem_filter.mp htS).2, ?_⟩
    by_cases hlast : t.val + 1 = w.length
    · have htake : w.take (t.val + 1) = w := by rw [hlast]; exact List.take_length
      rw [htake, hsum]
      exact hy2
    · have hlt : t.val + 1 < w.length := by omega
      let t' : Fin w.length := ⟨t.val + 1, hlt⟩
      by_contra! hge
      have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have := ht_max t' ht'S
      dsimp [t'] at this
      omega
  obtain ⟨t, ht1, ht2⟩ := hex
  refine ⟨t, ⟨?_, (sub_add_cancel _ _).symm⟩, ?_⟩
  · dsimp only [Gamma]
    rw [psi_sub, hstep t.val t.isLt.le]
    have ht_succ : ((w.take (t.val + 1)).map v).sum =
        ((w.take t.val).map v).sum + v w[t.val] := by
      rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    rw [ht_succ] at ht2
    constructor <;> linarith
  · intro t' ⟨ht'G, _⟩
    dsimp only [Gamma] at ht'G
    rw [psi_sub, hstep t'.val t'.isLt.le] at ht'G
    have ht'_succ : ((w.take (t'.val + 1)).map v).sum =
        ((w.take t'.val).map v).sum + v w[t'.val] := by
      rw [List.take_succ_eq_append_getElem t'.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have ht_succ : ((w.take (t.val + 1)).map v).sum =
        ((w.take t.val).map v).sum + v w[t.val] := by
      rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hstrict t'.val t.val hlt t.isLt.le
      linarith
    · have := hstrict t.val t'.val hlt t'.isLt.le
      linarith

end DualPartition

section ProjectionAndPrefixBound

/-- Real-valued height functional `ψ(y) = ∑ i, v i * y i` on `ℝ^d`. -/
def psiR {d : ℕ} (v y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, v i * y i

/-- Projection `π` along `u` onto `H = ker(ψ)` (`lem:Xi` in `sadic_common_matrix_Rust_Claude.tex`). -/
def proj {d : ℕ} (u v y : Fin d → ℝ) : Fin d → ℝ :=
  y - (psiR v y / psiR v u) • u

theorem psiR_sub {d : ℕ} (v x y : Fin d → ℝ) :
    psiR v (x - y) = psiR v x - psiR v y := by
  simp only [psiR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem psiR_smul {d : ℕ} (v : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    psiR v (c • x) = c * psiR v x := by
  simp only [psiR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem psiR_proj {d : ℕ} (u v y : Fin d → ℝ) (hvu : psiR v u ≠ 0) :
    psiR v (proj u v y) = 0 := by
  simp only [proj, psiR_sub, psiR_smul, div_mul_cancel₀ _ hvu, sub_self]

theorem proj_u {d : ℕ} (u v : Fin d → ℝ) (hvu : psiR v u ≠ 0) :
    proj u v u = 0 := by
  simp only [proj, div_self hvu, one_smul, sub_self]

/-- **Lemma `lem:Xi`(a)**: `Ξ(y) = (π y, ψ(y))` is injective on `ℝ^d`. -/
theorem xi_injective {d : ℕ} (u v y : Fin d → ℝ)
    (hproj : proj u v y = 0) (hpsi : psiR v y = 0) : y = 0 := by
  have h1 : y = proj u v y + (psiR v y / psiR v u) • u := by
    simp only [proj]; abel
  rw [h1, hproj, hpsi, zero_div, zero_smul, add_zero]

theorem directiveWord_append_singleton {d : ℕ} (F : Family d)
    (w : List F.ι) (s : F.ι) (a : Fin d) :
    directiveWord F (w ++ [s]) a = (directiveWord F w a).flatMap ((F.subst s).iter 1) := by
  induction w generalizing a with
  | nil =>
    simp [directiveWord]
  | cons t w ih =>
    simp only [List.cons_append, directiveWord, List.flatMap_assoc]
    congr 1
    funext b
    exact ih b

theorem proj_add {d : ℕ} (u v x y : Fin d → ℝ) :
    proj u v (x + y) = proj u v x + proj u v y := by
  ext i
  simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR, mul_add,
    Finset.sum_add_distrib, add_div]
  ring

/-! ### The fixed set of `proj` (the plane `H` when `ψ(u) ≠ 0`) -/

theorem proj_idem {d : ℕ} (u v x : Fin d → ℝ) : proj u v (proj u v x) = proj u v x := by
  by_cases h : psiR v u = 0
  · ext i; simp [proj, h]
  · rw [show proj u v (proj u v x) = proj u v x - (psiR v (proj u v x) / psiR v u) • u from rfl,
      psiR_proj u v x h, zero_div, zero_smul, sub_zero]

theorem proj_smul' {d : ℕ} (u v x : Fin d → ℝ) (c : ℝ) : proj u v (c • x) = c • proj u v x := by
  ext i
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR_smul]
  ring

/-- `proj` as a linear map. -/
noncomputable def projL {d : ℕ} (u v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := proj u v
  map_add' := proj_add u v
  map_smul' c x := proj_smul' u v x c

/-- `hcomm` on integer vectors extends to all real vectors. -/
theorem proj_mulVec_real {d : ℕ} (F : Family d) (u v : Fin d → ℝ)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (z : Fin d → ℝ) :
    proj u v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v z j := by
  set M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (F.mat.map (Int.castRingHom ℝ))
  have hM : ∀ y, M y = fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j := fun y => by
    ext i; simp [M, Matrix.mulVec, dotProduct]
  have key : (projL u v).comp M = M.comp (projL u v) := by
    apply LinearMap.pi_ext
    intro j c
    have hsc : (Pi.single j c : Fin d → ℝ) = c • (fun k => ((Pi.single j (1 : ℤ) : Fin d → ℤ) k : ℝ)) := by
      ext k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
    rw [hsc, map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, projL, LinearMap.coe_mk, AddHom.coe_mk, hM]
    have h := hcomm (Pi.single j 1)
    rw [← h]
    congr 1
    ext i; simp [Matrix.mulVec, dotProduct]
  have := congrArg (fun L => L z) key
  simp only [LinearMap.comp_apply, projL, LinearMap.coe_mk, AddHom.coe_mk, hM] at this
  exact this

/-- The fixed set of `proj` is invariant under `M`. -/
theorem proj_fixed_mulVec {d : ℕ} (F : Family d) (u v : Fin d → ℝ)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    {z : Fin d → ℝ} (hz : proj u v z = z) :
    proj u v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) = fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j := by
  rw [proj_mulVec_real F u v hcomm z, hz]

/-- Iterated contraction on the fixed set of `proj`. -/
theorem contr_pow_fixed {d : ℕ} (F : Family d) (u v : Fin d → ℝ)
    (normH : (Fin d → ℝ) → ℝ) {nu : ℝ} (hnu0 : 0 ≤ nu)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z) :
    ∀ (m : ℕ) (z : Fin d → ℝ), proj u v z = z →
      proj u v (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) =
        (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) ∧
      normH (fun r => ∑ c : Fin d, ((F.mat ^ m) r c : ℝ) * z c) ≤ nu ^ m * normH z := by
  intro m z hz
  induction m with
  | zero =>
    have hz_eq : (fun r => ∑ c : Fin d, (((F.mat ^ 0) r c : ℤ) : ℝ) * z c) = z := by
      ext r
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [Ne.symm hcr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hz_eq, pow_zero, one_mul]; exact ⟨hz, le_rfl⟩
  | succ m ih =>
    have hsplit : (fun r => ∑ c : Fin d, ((F.mat ^ (m + 1)) r c : ℝ) * z c) =
        (fun r => ∑ b : Fin d, (F.mat r b : ℝ) * (∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c)) := by
      ext r
      simp only [pow_succ', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    refine ⟨proj_fixed_mulVec F u v hcomm ih.1, ?_⟩
    calc normH (fun r => ∑ b : Fin d, (F.mat r b : ℝ) * (∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c))
        ≤ nu * normH (fun b => ∑ c : Fin d, ((F.mat ^ m) b c : ℝ) * z c) := hcontr _ ih.1
      _ ≤ nu * (nu ^ m * normH z) := mul_le_mul_of_nonneg_left ih.2 hnu0
      _ = nu ^ (m + 1) * normH z := by ring

/-- `‖proj x - x‖ ≤ K ‖x‖`. -/
theorem norm_proj_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin d → ℝ, ‖proj u v x - x‖ ≤ K * ‖x‖ := by
  refine ⟨(∑ i, |v i|) / |psiR v u| * ‖u‖, by positivity, fun x => ?_⟩
  have hψ : |psiR v x| ≤ (∑ i, |v i|) * ‖x‖ := by
    unfold psiR
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
  have e : proj u v x - x = -((psiR v x / psiR v u) • u) := by simp [proj]
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_div]
  calc |psiR v x| / |psiR v u| * ‖u‖ ≤ (∑ i, |v i|) * ‖x‖ / |psiR v u| * ‖u‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hψ (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem flatMap_prefix {α β : Type*} (L : List α) (g : α → List β) (q : List β)
    (hq : q <+: L.flatMap g) :
    q = L.flatMap g ∨ ∃ (k : Fin L.length) (q' : List β),
      q' <+: g L[k.val] ∧ q' ≠ g L[k.val] ∧ q = (L.take k.val).flatMap g ++ q' := by
  induction L generalizing q with
  | nil =>
    simp only [List.flatMap_nil] at hq
    left; exact List.prefix_nil.mp hq
  | cons x xs ih =>
    simp only [List.flatMap_cons] at hq
    obtain ⟨r, hr⟩ := hq
    by_cases hlen : q.length < (g x).length
    · right
      have hq_pref : q <+: g x := by
        have h1 := congrArg (List.take q.length) hr
        rw [List.take_left, List.take_append_of_le_length hlen.le] at h1
        exact ⟨(g x).drop q.length, by
          conv_rhs => rw [← List.take_append_drop q.length (g x), ← h1]⟩
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, q, hq_pref, ?_, by simp⟩
      intro heq; rw [heq] at hlen; exact lt_irrefl _ hlen
    · have hle : (g x).length ≤ q.length := Nat.le_of_not_lt hlen
      have hgx : g x = q.take (g x).length := by
        have h1 := congrArg (List.take (g x).length) hr
        rw [List.take_left' rfl, List.take_append_of_le_length hle] at h1
        exact h1.symm
      have hq_split : q = g x ++ q.drop (g x).length := by
        conv_lhs => rw [← List.take_append_drop (g x).length q, ← hgx]
      have hdrop_pref : q.drop (g x).length <+: xs.flatMap g := by
        refine ⟨r, ?_⟩
        have h1 := congrArg (List.drop (g x).length) hr
        rw [List.drop_append_of_le_length hle, List.drop_append_of_le_length le_rfl,
          List.drop_length, List.nil_append] at h1
        exact h1
      rcases ih (q.drop (g x).length) hdrop_pref with hfull | ⟨k, q', hq', hq'ne, hq'eq⟩
      · left
        rw [hq_split, hfull, List.flatMap_cons]
      · right
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, q', hq', hq'ne, ?_⟩
        simp only [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
        rw [hq_split, hq'eq]

/-- **Lemma `lem:prefix` (prefix bound, `sadic_common_matrix_Rust_Claude.tex`)**:
If `normH` is a subadditive seminorm on `ℝ^d` contracted by `F.mat` with factor `nu < 1`
on `proj u v`, and every proper prefix `t` of `(F.subst s).iter 1 b` has `normH (proj(ab t)) ≤ c₁`,
then every proper prefix `q` of `directiveWord F w a` satisfies `normH (proj(ab q)) ≤ c₁ / (1 - nu)`. -/
theorem prefix_bound {d : ℕ} (F : Family d)
    (u v : Fin d → ℝ)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_zero : normH 0 = 0)
    (hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y)
    {nu c₁ : ℝ} (hnu0 : 0 ≤ nu) (hnu1 : nu < 1) (hc₁ : 0 ≤ c₁)
    (hcomm : ∀ x : Fin d → ℤ,
      proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
        fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j)
    (hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
      normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z)
    (hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
      t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
      normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁) :
    ∀ (w : List F.ι) (a : Fin d) (q : List (Fin d)),
      q <+: directiveWord F w a → q ≠ directiveWord F w a →
      normH (proj u v (fun i => (ab q i : ℝ))) ≤ c₁ / (1 - nu) := by
  have hB0 : 0 ≤ c₁ / (1 - nu) := div_nonneg hc₁ (sub_pos.mpr hnu1).le
  intro w a q hq hqne
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simp only [directiveWord] at hq hqne
    obtain ⟨r, hr⟩ := hq
    cases q with
    | nil =>
      have hab0 : (fun i => (ab ([] : List (Fin d)) i : ℝ)) = 0 := by ext; simp [ab]
      have hp0 : proj u v 0 = 0 := by ext; simp [proj, psiR]
      rw [hab0, hp0, hnorm_zero]
      exact hB0
    | cons b bs =>
      have hlen : (b :: bs).length ≤ ([a] : List (Fin d)).length := by
        rw [← hr, List.length_append]; omega
      simp only [List.length_cons, List.length_nil] at hlen
      have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hbs
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
      exact absurd (congrArg (fun x => [x]) hr.1) hqne
  | append_singleton w s ih =>
    rw [directiveWord_append_singleton] at hq hqne
    rcases flatMap_prefix (directiveWord F w a) ((F.subst s).iter 1) q hq with hfull | ⟨k, q', hq', hq'ne, hqeq⟩
    · exact (hqne hfull).elim
    · let q₀ := (directiveWord F w a).take k.val
      have hq₀_pref : q₀ <+: directiveWord F w a := List.take_prefix _ _
      have hq₀_ne : q₀ ≠ directiveWord F w a := by
        intro heq
        have hlen := congrArg List.length heq
        rw [List.length_take, min_eq_left k.isLt.le] at hlen
        exact k.isLt.ne hlen
      have hIH := ih q₀ hq₀_pref hq₀_ne
      have hab_flat : ab (q₀.flatMap ((F.subst s).iter 1)) = F.mat *ᵥ ab q₀ := by
        have h1 := ab_flatMap_iter (F.subst s) 1 q₀
        simpa only [pow_one, F.same_mat s] using h1
      have hab_q : (fun i => (ab q i : ℝ)) =
          (fun i => ((F.mat *ᵥ ab q₀) i : ℝ)) + (fun i => (ab q' i : ℝ)) := by
        ext i
        rw [hqeq, ab_append, hab_flat]
        simp [Pi.add_apply]
      rw [hab_q, proj_add, hcomm]
      have h1 := hnorm_add
        (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (ab q₀ k : ℝ)) j)
        (proj u v (fun i => (ab q' i : ℝ)))
      have h2 := hcontr (proj u v (fun k => (ab q₀ k : ℝ))) (proj_idem u v _)
      have h3 := hproper s ((directiveWord F w a)[k.val]) q' hq' hq'ne
      have h4 : nu * normH (proj u v (fun k => (ab q₀ k : ℝ))) ≤ nu * (c₁ / (1 - nu)) :=
        mul_le_mul_of_nonneg_left hIH hnu0
      have h5 : nu * (c₁ / (1 - nu)) + c₁ = c₁ / (1 - nu) := by
        have hne : 1 - nu ≠ 0 := (sub_pos.mpr hnu1).ne'
        field_simp [hne]
        ring
      linarith

section SubtilesAndSetEquation

/-- Directed segment `σ_{[n, n + m)} = σ_n ∘ ... ∘ σ_{n+m-1}` matching `sadic_common_matrix_Rust_Claude.tex`:
`σ_n` is on the outside, so `σ_{[0, n + m)}(a) = σ_{[0, n)}(σ_{[n, n+m)}(a))`. -/
def segWord {d : ℕ} (F : Family d) (σ : ℕ → F.ι) :
    ℕ → ℕ → Fin d → List (Fin d)
  | _, 0, a => [a]
  | n, m + 1, a => (segWord F σ (n + 1) m a).flatMap ((F.subst (σ n)).iter 1)

theorem segWord_shift {d : ℕ} (F : Family d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    segWord F σ n m a = segWord F (fun k => σ (n + k)) 0 m a := by
  induction m generalizing σ n with
  | zero => simp [segWord]
  | succ m ih =>
    simp only [segWord, zero_add]
    congr 1
    rw [ih σ (n + 1), ih (fun k => σ (n + k)) 1]
    congr 1
    funext k; congr 1; omega

theorem segWord_add {d : ℕ} (F : Family d) (σ : ℕ → F.ι)
    (n m k : ℕ) (a : Fin d) :
    segWord F σ n (m + k) a = (segWord F σ (n + m) k a).flatMap (segWord F σ n m) := by
  induction m generalizing n with
  | zero =>
    simp [segWord]
  | succ m ih =>
    have h1 : m + 1 + k = m + (k + 1) := by omega
    have h2 : n + (m + 1) = n + 1 + m := by omega
    calc segWord F σ n (m + 1 + k) a
        = (segWord F σ (n + 1) (m + k) a).flatMap ((F.subst (σ n)).iter 1) := by
          simp [segWord, h1]
      _ = ((segWord F σ (n + 1 + m) k a).flatMap (segWord F σ (n + 1) m)).flatMap
            ((F.subst (σ n)).iter 1) := by rw [ih (n + 1)]
      _ = (segWord F σ (n + (m + 1)) k a).flatMap (segWord F σ n (m + 1)) := by
          rw [h2, List.flatMap_assoc]
          rfl

theorem segWord_ab {d : ℕ} (F : Family d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    ab (segWord F σ n m a) = (F.mat ^ m) *ᵥ Pi.single a 1 := by
  induction m generalizing n with
  | zero =>
    simp only [segWord, pow_zero, Matrix.one_mulVec]
    funext b
    by_cases h : b = a
    · subst h; simp [ab]
    · simp [ab, h, Ne.symm h]
  | succ m ih =>
    simp only [segWord]
    have hstep : ∀ w : List (Fin d),
        ab (w.flatMap ((F.subst (σ n)).iter 1)) = F.mat *ᵥ ab w := by
      intro w
      have h := ab_flatMap_iter (F.subst (σ n)) 1 w
      simpa only [pow_one, F.same_mat (σ n)] using h
    rw [hstep, ih (n + 1), pow_succ', Matrix.mulVec_mulVec]

/-- Prefix-decomposition for `L.flatMap g` when `p ++ [i] <+: L.flatMap g` (used in `lem:subtiles` and `lem:seteq`):
`p` decomposes as `(L.take r).flatMap g ++ p'` where `j = L[r]` and `p' ++ [i] <+: g j`. -/
theorem flatMap_prefix_letter {α β : Type*} (L : List α) (g : α → List β)
    (p : List β) (i : β) (hp : p ++ [i] <+: L.flatMap g) :
    ∃ (r : Fin L.length) (p' : List β),
      p' ++ [i] <+: g L[r.val] ∧ p = (L.take r.val).flatMap g ++ p' := by
  have hp_ne : p ≠ L.flatMap g := by
    intro heq
    have hlen := List.IsPrefix.length_le hp
    rw [heq, List.length_append, List.length_singleton] at hlen
    omega
  have hpi_lt : p.length < (L.flatMap g).length := by
    have hlen := List.IsPrefix.length_le hp
    rw [List.length_append, List.length_singleton] at hlen
    omega
  -- use induction on L
  induction L generalizing p with
  | nil => simp at hpi_lt
  | cons x xs ih =>
    simp only [List.flatMap_cons] at hp hpi_lt
    obtain ⟨tail, htail⟩ := hp
    by_cases hlt : p.length < (g x).length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, p, ?_, by simp⟩
      have htake := congrArg (List.take (p.length + 1)) htail
      rw [← List.length_singleton (a := i), ← List.length_append, List.take_left,
        List.take_append_of_le_length (by rw [List.length_append, List.length_singleton]; omega)] at htake
      exact ⟨(g x).drop (p.length + 1), by
        change (p ++ [i]) ++ (g x).drop (p.length + 1) = g x
        conv_rhs => rw [← List.take_append_drop (p.length + 1) (g x)]
        rw [htake, List.length_append, List.length_singleton]⟩
    · have hle : (g x).length ≤ p.length := Nat.le_of_not_lt hlt
      have hgx : g x = p.take (g x).length := by
        have htake := congrArg (List.take (g x).length) htail
        rw [List.append_assoc, List.take_append_of_le_length hle,
          List.take_append_of_le_length le_rfl, List.take_length] at htake
        exact htake.symm
      have hp_split : p = g x ++ p.drop (g x).length := by
        conv_lhs => rw [← List.take_append_drop (g x).length p, ← hgx]
      have hdrop_pref : p.drop (g x).length ++ [i] <+: xs.flatMap g := by
        refine ⟨tail, ?_⟩
        have hdrop := congrArg (List.drop (g x).length) htail
        rw [List.append_assoc, List.drop_append_of_le_length hle,
          List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at hdrop
        simpa [List.append_assoc] using hdrop
      have hdrop_lt : (p.drop (g x).length).length < (xs.flatMap g).length := by
        have h1 := List.IsPrefix.length_le hdrop_pref
        rw [List.length_append, List.length_singleton] at h1
        omega
      have hdrop_ne : p.drop (g x).length ≠ xs.flatMap g := by
        intro heq; rw [heq] at hdrop_lt; exact lt_irrefl _ hdrop_lt
      obtain ⟨r, p', hp'pref, hp'eq⟩ := ih (p.drop (g x).length) hdrop_pref hdrop_ne hdrop_lt
      refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, p', hp'pref, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
      rw [hp_split, hp'eq]

end SubtilesAndSetEquation
end ProjectionAndPrefixBound
end
end PisotSpec.AdelicSadic

import Foundations.Substitutions.Dynamics.PisotCert
import Foundations.Substitutions.Dynamics.PisotSignVec
import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# Automaton 2: certificates for real traps, exact validity, soundness

A `Cert m` (alphabet `n = m + 1`) carries a substitution, its characteristic polynomial
coefficients, a Pisot bracket and Stein certificate, the tile lengths as elements of
`ℚ(β)` (coefficient vectors), a real-overlap witness inside a supertile, and a finite list
`T` of overlaps. `Valid c` is a decidable conjunction of exact checks over `ℤ`/`ℚ`.

`Cert.sound : c.Valid → c.σ.IrredPisot ∧ c.σ.HasRealTrap`.

The automaton runs through all certificates and halts at the first valid one.
-/

open Polynomial Matrix

namespace PisotSpec

variable {N m : ℕ}

/-! ### Arithmetic in `ℚ(β)` on coefficient vectors -/

lemma realVal_add (v w : Fin N → ℚ) (x : ℝ) : realVal (v + w) x = realVal v x + realVal w x := by
  simp [realVal, add_mul, Finset.sum_add_distrib]

lemma realVal_sub (v w : Fin N → ℚ) (x : ℝ) : realVal (v - w) x = realVal v x - realVal w x := by
  simp [realVal, sub_mul, Finset.sum_sub_distrib]

lemma realVal_zero (x : ℝ) : realVal (0 : Fin N → ℚ) x = 0 := by simp [realVal]

lemma realVal_smul (q : ℚ) (v : Fin N → ℚ) (x : ℝ) : realVal (q • v) x = (q : ℝ) * realVal v x := by
  simp [realVal, Finset.mul_sum, mul_assoc]

lemma realVal_list_sum (l : List (Fin N → ℚ)) (x : ℝ) : realVal l.sum x = (l.map (realVal · x)).sum := by
  induction l with
  | nil => simp [realVal_zero]
  | cons v l ih => simp [realVal_add, ih]

lemma realVal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℚ) (x : ℝ) :
    realVal (∑ i ∈ s, f i) x = ∑ i ∈ s, realVal (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realVal_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, realVal_add, ih]

/-- Shift `v_i ↦ v_{i-1}` (multiplication by `X` before reduction). -/
def shiftV (v : Fin (m + 1) → ℚ) : Fin (m + 1) → ℚ := fun i =>
  if h : (i : ℕ) = 0 then 0 else v ⟨(i : ℕ) - 1, by omega⟩

/-- Multiplication by `β`, reducing with `β^(m+1) = -Σ cf_i β^i`. -/
def mulX (cf : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℚ) : Fin (m + 1) → ℚ :=
  shiftV v - fun i => (cf i : ℚ) * v (Fin.last m)

lemma realVal_shiftV (v : Fin (m + 1) → ℚ) (x : ℝ) :
    realVal (shiftV v) x = ∑ j : Fin m, (v (Fin.castSucc j) : ℝ) * x ^ ((j : ℕ) + 1) := by
  unfold realVal
  rw [Fin.sum_univ_succ]
  have h0 : shiftV v 0 = 0 := by simp [shiftV]
  rw [h0, Rat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : shiftV v j.succ = v (Fin.castSucc j) := by
    simp only [shiftV, Fin.val_succ]; rw [dif_neg (by omega)]; rfl
  rw [hs, Fin.val_succ]

lemma realVal_mulX (cf : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℚ) (β : ℝ)
    (hβ : β ^ (m + 1) + ∑ i : Fin (m + 1), (cf i : ℝ) * β ^ (i : ℕ) = 0) :
    realVal (mulX cf v) β = β * realVal v β := by
  rw [mulX, realVal_sub, realVal_shiftV]
  have h2 : realVal (fun i => (cf i : ℚ) * v (Fin.last m)) β
      = (v (Fin.last m) : ℝ) * ∑ i : Fin (m + 1), (cf i : ℝ) * β ^ (i : ℕ) := by
    simp [realVal, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, show ∑ i : Fin (m + 1), (cf i : ℝ) * β ^ (i : ℕ) = -β ^ (m + 1) by linarith]
  rw [realVal, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  simp only [Fin.coe_castSucc, Fin.val_last]
  have : ∀ j : Fin m, β * ((v (Fin.castSucc j) : ℝ) * β ^ (j : ℕ)) = (v (Fin.castSucc j) : ℝ) * β ^ ((j : ℕ) + 1) := by
    intro j; ring
  simp only [this]
  ring

/-! ### Certificates -/

structure Cert (m : ℕ) where
  img : Fin (m + 1) → List (Fin (m + 1))
  cf : Fin (m + 1) → ℤ
  lo : ℚ
  hi : ℚ
  L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ
  Lq : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ
  D : Fin (m + 1) → ℚ
  Dq : Fin (m + 1) → ℚ
  i0 : Fin (m + 1)
  ell : Fin (m + 1) → Fin (m + 1) → ℚ
  k : ℕ
  a0 : Fin (m + 1)
  wi : ℕ
  wj : ℕ
  r1 : ℕ
  r2 : ℕ
  T : List (Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ))

namespace Cert

variable (c : Cert m)

def σ : Subst (m + 1) := ⟨c.img⟩

def MQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := c.σ.mat.map (Int.castRingHom ℚ)

def evalP (t : ℤ) : ℤ := t ^ (m + 1) + ∑ i : Fin (m + 1), c.cf i * t ^ (i : ℕ)

def evalPQ (t : ℚ) : ℚ := t ^ (m + 1) + ∑ i : Fin (m + 1), (c.cf i : ℚ) * t ^ (i : ℕ)

noncomputable def cpoly : ℤ[X] := X ^ (m + 1) + ∑ i : Fin (m + 1), C (c.cf i) * X ^ (i : ℕ)

/-- Coefficients of the derivative `p'`. -/
def derV : Fin (m + 1) → ℚ := fun i =>
  (((i : ℕ) : ℚ) + 1) * (if h : (i : ℕ) = m then 1 else (c.cf ⟨(i : ℕ) + 1, by omega⟩ : ℚ))

def posV (w : List (Fin (m + 1))) (i : ℕ) : Fin (m + 1) → ℚ := ((w.take i).map c.ell).sum

def childV (x y : Fin (m + 1)) (t : Fin (m + 1) → ℚ) (j k : ℕ) : Fin (m + 1) → ℚ :=
  mulX c.cf t + c.posV (c.img y) k - c.posV (c.img x) j

def Test (w : Fin (m + 1) → ℚ) : Prop := (c.hi - c.lo) * bndVec w (max |c.lo| |c.hi|) < |evalVec w c.lo|
def Pos (w : Fin (m + 1) → ℚ) : Prop := c.Test w ∧ 0 < evalVec w c.lo
def NonPos (w : Fin (m + 1) → ℚ) : Prop := w = 0 ∨ (c.Test w ∧ evalVec w c.lo < 0)
def NonZero (w : Fin (m + 1) → ℚ) : Prop := c.Test w ∧ evalVec w c.lo ≠ 0

instance (w) : Decidable (c.Test w) := by unfold Test; infer_instance
instance (w) : Decidable (c.Pos w) := by unfold Pos; infer_instance
instance (w) : Decidable (c.NonPos w) := by unfold NonPos; infer_instance
instance (w) : Decidable (c.NonZero w) := by unfold NonZero; infer_instance

def word : List (Fin (m + 1)) := c.σ.iter c.k c.a0

def root : Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ) :=
  (c.word.getD c.wi c.a0, c.word.getD c.wj c.a0,
    c.posV c.word c.wj - (c.posV c.word c.r1 - c.posV c.word c.r2) - c.posV c.word c.wi)

/-- All exact checks. -/
def Valid : Prop :=
  (∀ t ∈ Finset.range (m + 2), c.evalP t = (Matrix.scalar (Fin (m + 1)) (t : ℤ) - c.σ.mat).det) ∧
  (1 < c.lo ∧ c.lo ≤ c.hi ∧ c.evalPQ c.lo < 0 ∧ 0 < c.evalPQ c.hi) ∧
  c.NonZero c.derV ∧
  c.σ.mat.det ≠ 0 ∧
  (∀ i, i ≠ c.i0 → 0 ≤ c.D i) ∧ (∀ i, 0 < c.Dq i) ∧ c.Lq.det ≠ 0 ∧
  (c.Lᵀ * diagonal c.D * c.L - c.MQᵀ * (c.Lᵀ * diagonal c.D * c.L) * c.MQ = c.Lqᵀ * diagonal c.Dq * c.Lq) ∧
  (∀ b, (∑ a, ((c.σ.mat a b : ℤ) : ℚ) • c.ell a) = mulX c.cf (c.ell b)) ∧
  (∀ a, c.Pos (c.ell a)) ∧
  (c.wi < c.word.length ∧ c.wj < c.word.length ∧ c.r1 < c.word.length ∧ c.r2 < c.word.length ∧
    c.word.getD c.r1 c.a0 = c.word.getD c.r2 c.a0) ∧
  c.root ∈ c.T ∧
  (∀ o ∈ c.T, c.Pos (c.ell o.1 - o.2.2) ∧ c.Pos (c.ell o.2.1 + o.2.2) ∧ (o.1 ≠ o.2.1 ∨ c.NonZero o.2.2)) ∧
  (∀ o ∈ c.T, ∀ j (hj : j < (c.img o.1).length), ∀ k (hk : k < (c.img o.2.1).length),
    ((c.img o.1)[j], (c.img o.2.1)[k], c.childV o.1 o.2.1 o.2.2 j k) ∈ c.T ∨
    c.NonPos (c.ell (c.img o.1)[j] - c.childV o.1 o.2.1 o.2.2 j k) ∨
    c.NonPos (c.ell (c.img o.2.1)[k] + c.childV o.1 o.2.1 o.2.2 j k))

instance : Decidable c.Valid := by unfold Valid; infer_instance

/-! ### Soundness -/

lemma cpoly_eval (t : ℤ) : c.cpoly.eval t = c.evalP t := by
  simp [cpoly, evalP, eval_finset_sum]

lemma cpoly_evalQ (t : ℚ) : (c.cpoly.map (Int.castRingHom ℚ)).eval t = c.evalPQ t := by
  simp [cpoly, evalPQ, eval_finset_sum, Polynomial.map_add, Polynomial.map_sum]

lemma cpoly_evalR (x : ℝ) : (c.cpoly.map (Int.castRingHom ℝ)).eval x =
    x ^ (m + 1) + ∑ i : Fin (m + 1), (c.cf i : ℝ) * x ^ (i : ℕ) := by
  simp [cpoly, eval_finset_sum, Polynomial.map_add, Polynomial.map_sum]

lemma cpoly_natDegree : c.cpoly.natDegree ≤ m + 1 := by
  unfold cpoly
  refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma derV_eval (x : ℝ) : realVal c.derV x = (derivative (c.cpoly.map (Int.castRingHom ℝ))).eval x := by
  have hd : derivative (c.cpoly.map (Int.castRingHom ℝ)) =
      C ((m : ℝ) + 1) * X ^ m + ∑ i : Fin (m + 1), C ((c.cf i : ℝ) * (i : ℕ)) * X ^ ((i : ℕ) - 1) := by
    simp only [cpoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, derivative_add, derivative_X_pow, derivative_sum,
      derivative_C_mul_X_pow]
    simp [mul_comm]
  rw [hd, eval_add, eval_finset_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  unfold realVal
  rw [Fin.sum_univ_castSucc]
  have hl : c.derV (Fin.last m) = (m : ℚ) + 1 := by simp [derV]
  have hc : ∀ j : Fin m, c.derV (Fin.castSucc j) = (((j : ℕ) : ℚ) + 1) * (c.cf j.succ : ℚ) := by
    intro j
    simp only [derV, Fin.coe_castSucc]
    rw [dif_neg (by omega)]
    rfl
  rw [hl]
  simp only [hc, Fin.val_last, Fin.coe_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  push_cast
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sound (h : c.Valid) : c.σ.IrredPisot ∧ c.σ.HasRealTrap := by
  obtain ⟨hval, ⟨h1, hlh, hlo, hhi⟩, hder, hdet, hD, hDq, hLq, hS, heig, hpos, ⟨hwi, hwj, hr1, hr2, hret⟩,
    hroot, hTok, hclosed⟩ := h
  -- characteristic polynomial
  have hcp : c.cpoly = c.σ.mat.charpoly :=
    charpoly_eq_of_evals c.σ.mat c.cpoly c.cpoly_natDegree fun t ht => by
      rw [cpoly_eval]; exact hval t ht
  have hloQ : (c.cpoly.map (Int.castRingHom ℚ)).eval c.lo < 0 := by rw [cpoly_evalQ]; exact hlo
  have hhiQ : 0 < (c.cpoly.map (Int.castRingHom ℚ)).eval c.hi := by rw [cpoly_evalQ]; exact hhi
  have hder2 : ∀ x : ℝ, (c.lo : ℝ) ≤ x → x ≤ c.hi → (derivative (c.cpoly.map (Int.castRingHom ℝ))).eval x ≠ 0 := by
    intro x hx1 hx2
    rw [← derV_eval]
    intro h0
    have := sign_vec c.derV c.lo c.hi x hx1 hx2 hder.1
    rw [h0, sign_zero] at this
    exact hder.2 (sign_eq_zero_iff.1 this.symm)
  obtain ⟨β, hP⟩ := pisot_of_cert2 c.σ.mat c.cpoly c.cpoly_natDegree
    (fun t ht => by rw [cpoly_eval]; exact hval t ht) c.lo c.hi h1 hlh hloQ hhiQ
    (by rw [hcp] at hder2; rw [hcp]; exact hder2) c.L c.Lq c.D c.Dq c.i0 hD hDq hLq hS
  refine ⟨⟨hdet, β, hP⟩, ?_⟩
  -- the root β and its bracket
  rw [← hcp] at hP
  obtain ⟨hβlo, hβhi⟩ := bracket_of_signs hP c.lo c.hi h1.le hlh hloQ hhiQ
  have hroot0 : β ^ (m + 1) + ∑ i : Fin (m + 1), (c.cf i : ℝ) * β ^ (i : ℕ) = 0 := by
    have hr : (c.cpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
      by_contra hn
      have := hP.2.2.1
      rw [rootMultiplicity_eq_zero hn] at this
      exact absurd this (by norm_num)
    rw [IsRoot.def, eval_complex_of_real] at hr
    rw [← cpoly_evalR]; exact_mod_cast hr
  -- lengths
  set ℓ : Fin (m + 1) → ℝ := fun a => realVal (c.ell a) β
  have hℓpos : ∀ a, 0 < ℓ a := fun a => pos_of_test _ c.lo c.hi β hβlo hβhi (hpos a).1 (hpos a).2
  have hLV : c.σ.LengthVec β ℓ := by
    refine ⟨hℓpos, fun b => ?_⟩
    have e := congrArg (fun v => realVal v β) (heig b)
    simp only [realVal_finset_sum, realVal_smul, realVal_mulX c.cf _ β hroot0] at e
    simp only [ℓ]
    rw [mul_comm, ← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  have hposR : ∀ (w : List (Fin (m + 1))) (i : ℕ), realVal (c.posV w i) β = Subst.pos ℓ w i := by
    intro w i
    simp only [posV, Subst.pos, realVal_list_sum, List.map_map]
    rfl
  have hchildR : ∀ x y t j k, realVal (c.childV x y t j k) β =
      β * realVal t β + Subst.pos ℓ (c.img y) k - Subst.pos ℓ (c.img x) j := by
    intro x y t j k
    simp only [childV, realVal_sub, realVal_add, realVal_mulX c.cf _ β hroot0, hposR]
  -- the trap
  let emb : Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ) → Subst.Overlap (m + 1) :=
    fun o => (o.1, o.2.1, realVal o.2.2 β)
  refine ⟨β, ℓ, (by rw [← hcp]; exact hP), hLV, (c.T.map emb).toFinset, ?_, ?_, ?_⟩
  · -- a real overlap
    refine ⟨emb c.root, List.mem_toFinset.2 (List.mem_map.2 ⟨c.root, hroot, rfl⟩), ?_⟩
    refine ⟨c.k, c.a0, c.wi, c.wj, c.r1, c.r2, hwi, hwj, hr1, hr2, ?_, ?_, ?_, ?_, ?_⟩
    · have := hret; simp only [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2] at this
      exact this
    · simp only [emb, root]; rw [List.getD_eq_getElem _ _ hwi]; rfl
    · simp only [emb, root]; rw [List.getD_eq_getElem _ _ hwj]; rfl
    · simp only [emb, root, realVal_sub, hposR]; rfl
    · obtain ⟨hp1, hp2, _⟩ := hTok _ hroot
      have a1 := pos_of_test _ c.lo c.hi β hβlo hβhi hp1.1 hp1.2
      have a2 := pos_of_test _ c.lo c.hi β hβlo hβhi hp2.1 hp2.2
      rw [realVal_sub] at a1; rw [realVal_add] at a2
      exact ⟨by simp only [emb]; linarith, by simp only [emb]; linarith⟩
  · -- every element is a noncoincident overlap
    intro o' ho'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ho')
    obtain ⟨hp1, hp2, hnc⟩ := hTok o ho
    have a1 := pos_of_test _ c.lo c.hi β hβlo hβhi hp1.1 hp1.2
    have a2 := pos_of_test _ c.lo c.hi β hβlo hβhi hp2.1 hp2.2
    rw [realVal_sub] at a1; rw [realVal_add] at a2
    refine ⟨⟨by simp only [emb]; linarith, by simp only [emb]; linarith⟩, ?_⟩
    rintro ⟨hxy, ht⟩
    rcases hnc with hne | ⟨htest, hnz⟩
    · exact hne hxy
    · have := sign_vec o.2.2 c.lo c.hi β hβlo hβhi htest
      simp only [emb] at ht
      rw [ht, sign_zero] at this
      exact hnz (sign_eq_zero_iff.1 this.symm)
  · -- closed under children
    intro o' ho' ch hch
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ho')
    obtain ⟨j, k, hj, hk, rfl, hov⟩ := hch
    simp only [emb] at hj hk hov ⊢
    have hR := hchildR o.1 o.2.1 o.2.2 j k
    rcases hclosed o ho j hj k hk with hmem | hn | hn
    · apply List.mem_toFinset.2
      refine List.mem_map.2 ⟨_, hmem, ?_⟩
      simp only [σ] at hR ⊢
      rw [hR]
      rfl
    · exfalso
      have hlt : realVal (c.childV o.1 o.2.1 o.2.2 j k) β < ℓ (c.img o.1)[j] := by
        rw [hR]; exact hov.1
      rcases hn with h0 | ⟨ht, hneg⟩
      · have := congrArg (fun v => realVal v β) h0
        simp only [realVal_sub, realVal_zero] at this
        simp only [ℓ] at hlt; linarith
      · have := neg_of_test _ c.lo c.hi β hβlo hβhi ht hneg
        rw [realVal_sub] at this
        simp only [ℓ] at hlt; linarith
    · exfalso
      have hgt : -ℓ (c.img o.2.1)[k] < realVal (c.childV o.1 o.2.1 o.2.2 j k) β := by
        rw [hR]; exact hov.2
      rcases hn with h0 | ⟨ht, hneg⟩
      · have := congrArg (fun v => realVal v β) h0
        simp only [realVal_add, realVal_zero] at this
        simp only [ℓ] at hgt; linarith
      · have := neg_of_test _ c.lo c.hi β hβlo hβhi ht hneg
        rw [realVal_add] at this
        simp only [ℓ] at hgt; linarith

end Cert

end PisotSpec

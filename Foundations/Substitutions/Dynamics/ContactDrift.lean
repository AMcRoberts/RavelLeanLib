import Foundations.Substitutions.Dynamics.ContactUniversal
import Foundations.Substitutions.Dynamics.ContactCharacterization

/-!
# Drift: a guarded cycle in ray form makes the closure infinite

For a positive eigenweight `W`, a digit block `w` that carries a closure vertex `κ₀` to `κ₁` with the same letters, through
overlapping tiles only, and whose iterate map `L = M^{|w|}` fixes both `E₀` and the translation `t = E₁ - E₀`, produces the
pairwise distinct closure vertices `E₀ + n t`.  (`L t = t` forces `Λ t = 0`, so the overlap condition is constant along the
ray.)
-/

namespace Foundations.Substitutions.Dynamics.ContactDrift

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration
  Foundations.Substitutions.Dynamics.ContactUniversal
open Foundations.Substitutions.Dynamics.ContactTheory (Weight ov lamE Vtx CReach)
open Foundations.Substitutions.Dynamics.ContactCone (Mn Mn_succ' Mn_succ)

variable {A : Type*} [Fintype A] [DecidableEq A]

open Classical in
/-- Digit sequences applied through overlapping tiles only. -/
noncomputable def liftSeqG {σ : Substitution A} (W : Weight σ) : Vtx A → List (ℕ × ℕ) → Option (Vtx A)
  | κ, [] => some κ
  | κ, (s, t) :: ds =>
      if h : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length then
        if ov W.Λ (liftV σ κ s t h.1 h.2) then liftSeqG W (liftV σ κ s t h.1 h.2) ds else none
      else none

theorem liftSeqG_to_liftSeq {σ : Substitution A} (W : Weight σ) :
    ∀ (ds : List (ℕ × ℕ)) (κ κ' : Vtx A), liftSeqG W κ ds = some κ' → liftSeq σ κ ds = some κ' := by
  classical
  intro ds
  induction ds with
  | nil => intro κ κ' h; simpa [liftSeqG, liftSeq] using h
  | cons x ds ih =>
    intro κ κ' h
    obtain ⟨s, t⟩ := x
    simp only [liftSeqG] at h
    by_cases hst : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · rw [dif_pos hst] at h
      by_cases ho : ov W.Λ (liftV σ κ s t hst.1 hst.2)
      · rw [if_pos ho] at h
        simp only [liftSeq]; rw [dif_pos hst]; exact ih _ _ h
      · rw [if_neg ho] at h; simp at h
    · rw [dif_neg hst] at h; simp at h

theorem creach_of_liftSeqG {σ : Substitution A} (W : Weight σ) {u v : List A} :
    ∀ (ds : List (ℕ × ℕ)) (κ κ' : Vtx A), CReach W u v κ → liftSeqG W κ ds = some κ' →
      CReach W u v κ' := by
  classical
  intro ds
  induction ds with
  | nil => intro κ κ' h h2; simp [liftSeqG] at h2; subst h2; exact h
  | cons x ds ih =>
    intro κ κ' h h2
    obtain ⟨s, t⟩ := x
    simp only [liftSeqG] at h2
    by_cases hst : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · rw [dif_pos hst] at h2
      by_cases ho : ov W.Λ (liftV σ κ s t hst.1 hst.2)
      · rw [if_pos ho] at h2
        exact ih _ _ (ContactTheory.CReach.step h s t hst.1 hst.2 ho) h2
      · rw [if_neg ho] at h2; simp at h2
    · rw [dif_neg hst] at h2; simp at h2

theorem liftSeqG_append_list {σ : Substitution A} (W : Weight σ) (ds es : List (ℕ × ℕ)) :
    ∀ κ : Vtx A, liftSeqG W κ (ds ++ es) = (liftSeqG W κ ds).bind (fun κ' => liftSeqG W κ' es) := by
  classical
  induction ds with
  | nil => intro κ; simp [liftSeqG]
  | cons x ds ih =>
    intro κ
    obtain ⟨s, t⟩ := x
    simp only [List.cons_append, liftSeqG]
    by_cases h : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length
    · simp only [h, and_self, dite_true]
      by_cases ho : ov W.Λ (liftV σ κ s t h.1 h.2)
      · simp only [ho, if_true]; exact ih _
      · simp [ho]
    · simp [h]

theorem lamE_Mn {σ : Substitution A} (W : Weight σ) (p : ℕ) (F : A → ℤ) :
    lamE W.Λ (Mn σ p F) = W.θ ^ p * lamE W.Λ F := by
  induction p generalizing F with
  | zero => simp [Mn]
  | succ p ih => rw [Mn_succ', ih, ContactTheory.lamE_Mv, pow_succ]; ring

theorem ov_congr {σ : Substitution A} (W : Weight σ) {κ κ' : Vtx A} (h2 : κ.2 = κ'.2)
    (hl : lamE W.Λ κ.1 = lamE W.Λ κ'.1) (h : ov W.Λ κ) : ov W.Λ κ' := by
  have h21 : κ.2.1 = κ'.2.1 := congrArg Prod.fst h2
  have h22 : κ.2.2 = κ'.2.2 := congrArg Prod.snd h2
  unfold ov at h ⊢
  rw [← h21, ← h22, ← hl]
  exact h

/-- Guarded translation invariance. -/
theorem liftSeqG_shift {σ : Substitution A} (W : Weight σ) :
    ∀ (ds : List (ℕ × ℕ)) (κ κ'' κ' : Vtx A), κ.2 = κ''.2 → lamE W.Λ (κ''.1 - κ.1) = 0 →
      liftSeqG W κ ds = some κ' →
      ∃ κ''' : Vtx A, liftSeqG W κ'' ds = some κ''' ∧ κ'''.2 = κ'.2 ∧
        κ'''.1 = κ'.1 + Mn σ ds.length (κ''.1 - κ.1) := by
  classical
  intro ds
  induction ds with
  | nil =>
    intro κ κ'' κ' hl hz h
    simp [liftSeqG] at h
    subst h
    exact ⟨κ'', by simp [liftSeqG], hl.symm, by simp [Mn]⟩
  | cons x ds ih =>
    intro κ κ'' κ' hl hz h
    obtain ⟨s, t⟩ := x
    simp only [liftSeqG] at h
    have hv : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length := by
      by_contra hn; rw [dif_neg hn] at h; simp at h
    rw [dif_pos hv] at h
    have ho : ov W.Λ (liftV σ κ s t hv.1 hv.2) := by
      by_contra hn; rw [if_neg hn] at h; simp at h
    rw [if_pos ho] at h
    have hv'' : s < (σ κ''.2.1).length ∧ t < (σ κ''.2.2).length := by rw [← hl]; exact hv
    have hl1 : (liftV σ κ s t hv.1 hv.2).2 = (liftV σ κ'' s t hv''.1 hv''.2).2 := by
      simp [liftV, hl]
    have hE : (liftV σ κ'' s t hv''.1 hv''.2).1 - (liftV σ κ s t hv.1 hv.2).1 =
        ContactTheory.Mv σ (κ''.1 - κ.1) := by
      rw [liftV_fst, liftV_fst, ContactTheory.Mv_sub]
      have : edgeVec σ κ'' s t = edgeVec σ κ s t := by simp [edgeVec, hl]
      rw [this]; abel
    have hz' : lamE W.Λ ((liftV σ κ'' s t hv''.1 hv''.2).1 - (liftV σ κ s t hv.1 hv.2).1) = 0 := by
      rw [hE, ContactTheory.lamE_Mv, hz]; simp
    have hlam : lamE W.Λ (liftV σ κ s t hv.1 hv.2).1 = lamE W.Λ (liftV σ κ'' s t hv''.1 hv''.2).1 := by
      have := hz'
      rw [ContactTheory.lamE_sub] at this
      linarith
    have ho'' : ov W.Λ (liftV σ κ'' s t hv''.1 hv''.2) := ov_congr W hl1 hlam ho
    obtain ⟨κ3, h3, hl3, hE3⟩ := ih _ _ _ hl1 hz' h
    refine ⟨κ3, ?_, hl3, ?_⟩
    · simp only [liftSeqG]; rw [dif_pos hv'', if_pos ho'']; exact h3
    · rw [hE3, hE, List.length_cons, ← Mn_succ']


theorem Mn_nsmul {σ : Substitution A} (p n : ℕ) (F : A → ℤ) : Mn σ p (n • F) = n • Mn σ p F := by
  induction p generalizing F with
  | zero => rfl
  | succ p ih => rw [Mn_succ', Mn_succ', ContactTheory.Mv_nsmul, ih]

/-- **The guarded ray.**  A guarded digit block from a closure vertex that returns to the same letters and whose iterate map
fixes the start vector and the translation can be pumped through overlapping tiles. -/
theorem guarded_ray {σ : Substitution A} (W : Weight σ) (hθ : 1 < W.θ)
    (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ)) (hw : 0 < w.length)
    (h1 : liftSeqG W κ0 w = some κ1) (hl : κ1.2 = κ0.2)
    (hfix0 : Mn σ w.length κ0.1 = κ0.1) (hfixt : Mn σ w.length (κ1.1 - κ0.1) = κ1.1 - κ0.1) :
    ∀ n : ℕ, ∃ κn : Vtx A, liftSeqG W κ0 (repeatDigits w n) = some κn ∧ κn.2 = κ0.2 ∧
      κn.1 = κ0.1 + n • (κ1.1 - κ0.1) := by
  classical
  have hpow : 1 < W.θ ^ w.length := one_lt_pow₀ hθ (by omega)
  have hlt : lamE W.Λ (κ1.1 - κ0.1) = 0 := by
    have h := congrArg (lamE W.Λ) hfixt
    rw [lamE_Mn] at h
    have : (W.θ ^ w.length - 1) * lamE W.Λ (κ1.1 - κ0.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact h0
  intro n
  induction n with
  | zero => exact ⟨κ0, by simp [repeatDigits, liftSeqG], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨κn, hn, hln, hEn⟩ := ih
    have hz : lamE W.Λ (κn.1 - κ0.1) = 0 := by
      rw [hEn]
      have : κ0.1 + n • (κ1.1 - κ0.1) - κ0.1 = n • (κ1.1 - κ0.1) := by abel
      rw [this, ContactTheory.lamE_nsmul, hlt]; simp
    obtain ⟨κ3, h3, hl3, hE3⟩ := liftSeqG_shift W w κ0 κn κ1 hln.symm hz h1
    refine ⟨κ3, ?_, by rw [hl3, hl], ?_⟩
    · simp only [repeatDigits]
      rw [liftSeqG_append_list, hn]
      simpa using h3
    · rw [hE3, hEn]
      have e1 : κ0.1 + n • (κ1.1 - κ0.1) - κ0.1 = n • (κ1.1 - κ0.1) := by abel
      rw [e1, Mn_nsmul, hfixt]
      rw [succ_nsmul]
      abel

/-- **Drift forces an infinite closure.**  If a guarded block from a vertex of the closure is in ray form with nonzero
translation, the closure is infinite. -/
theorem closure_infinite_of_ray {σ : Substitution A} (W : Weight σ) (hθ : 1 < W.θ) {u v : List A}
    (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ)) (hw : 0 < w.length) (h0 : CReach W u v κ0)
    (h1 : liftSeqG W κ0 w = some κ1) (hl : κ1.2 = κ0.2)
    (hfix0 : Mn σ w.length κ0.1 = κ0.1) (hfixt : Mn σ w.length (κ1.1 - κ0.1) = κ1.1 - κ0.1)
    (hne : κ1.1 - κ0.1 ≠ 0) :
    ¬ Set.Finite {κ : Vtx A | CReach W u v κ} := by
  classical
  intro hfin
  set t := κ1.1 - κ0.1 with ht
  let g : ℕ → Vtx A := fun n => (κ0.1 + n • t, κ0.2)
  have hmem : ∀ n, g n ∈ {κ : Vtx A | CReach W u v κ} := by
    intro n
    obtain ⟨κn, hn, hln, hEn⟩ := guarded_ray W hθ κ0 κ1 w hw h1 hl hfix0 hfixt n
    have hreach := creach_of_liftSeqG W (repeatDigits w n) κ0 κn h0 hn
    have : κn = g n := by
      refine Prod.ext ?_ ?_
      · simpa [g] using hEn
      · simpa [g] using hln
    show CReach W u v (g n)
    rw [← this]; exact hreach
  have hinj : Function.Injective g := by
    intro n m hnm
    have hE : κ0.1 + n • t = κ0.1 + m • t := congrArg Prod.fst hnm
    have hc : n • t = m • t := add_left_cancel hE
    obtain ⟨x, hx⟩ : ∃ x, t x ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    have h2 : (n : ℤ) * t x = (m : ℤ) * t x := by
      have := congrFun hc x
      simpa [Pi.smul_apply, nsmul_eq_mul] using this
    have h3 : (n : ℤ) = m := mul_right_cancel₀ hx h2
    exact_mod_cast h3
  exact Set.infinite_range_of_injective hinj ((hfin.subset (by rintro _ ⟨n, rfl⟩; exact hmem n)))



/-! ### The general pumped orbit: expanding and Jordan cases included -/

theorem lamE_nsmul' {σ : Substitution A} (W : Weight σ) (n : ℕ) (F : A → ℤ) :
    lamE W.Λ (n • F) = n • lamE W.Λ F := ContactTheory.lamE_nsmul W.Λ n F

/-- **The guarded pumped orbit.**  A guarded block returning to the same letters and preserving the Perron coordinate
(`Λ (E₁ - E₀) = 0`) can be repeated through overlapping tiles forever, and the vector after `n` repetitions is
`Lⁿ E₀ + Σ_{j<n} Lʲ t` with `L = M^{|w|}`, `t = E₁ - L E₀`. -/
theorem guarded_pump {σ : Substitution A} (W : Weight σ)
    (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ))
    (h1 : liftSeqG W κ0 w = some κ1) (hl : κ1.2 = κ0.2) (hz : lamE W.Λ (κ1.1 - κ0.1) = 0) :
    ∀ n : ℕ, ∃ κn : Vtx A, liftSeqG W κ0 (repeatDigits w n) = some κn ∧ κn.2 = κ0.2 ∧
      lamE W.Λ (κn.1 - κ0.1) = 0 ∧
      κn.1 = Mn σ (w.length * n) κ0.1 +
        ∑ j ∈ Finset.range n, Mn σ (w.length * j) (κ1.1 - Mn σ w.length κ0.1) := by
  classical
  intro n
  induction n with
  | zero => exact ⟨κ0, by simp [repeatDigits, liftSeqG], rfl, by simp [ContactTheory.lamE], by simp [Mn]⟩
  | succ n ih =>
    obtain ⟨κn, hn, hln, hzn, _⟩ := ih
    obtain ⟨κ3, h3, hl3, hE3⟩ := liftSeqG_shift W w κ0 κn κ1 hln.symm hzn h1
    have hnew : liftSeqG W κ0 (repeatDigits w (n + 1)) = some κ3 := by
      simp only [repeatDigits]
      rw [liftSeqG_append_list, hn]
      simpa using h3
    refine ⟨κ3, hnew, by rw [hl3, hl], ?_, ?_⟩
    · have : κ3.1 - κ0.1 = (κ1.1 - κ0.1) + Mn σ w.length (κn.1 - κ0.1) := by
        rw [hE3]; abel
      rw [this, ContactTheory.lamE_add, lamE_Mn, hz, hzn]; simp
    · -- the explicit formula, from the unguarded pumping identity
      have hun1 : liftSeq σ κ0 w = some κ1 := liftSeqG_to_liftSeq W w κ0 κ1 h1
      have hpump := pumping σ κ0 κ1 w hun1 hl (n + 1)
      obtain ⟨κ4, h4, _, hE4⟩ := hpump
      have h3' := liftSeqG_to_liftSeq W _ κ0 κ3 hnew
      rw [h4] at h3'
      simp only [Option.some.injEq] at h3'
      rw [← h3']
      exact hE4

/-- **Infinite closure from any pumped infinite orbit.**  If a guarded Perron-preserving block from a vertex of the closure
returns to the same letters and the pumped vectors take infinitely many values (expanding, Jordan, or any other growth),
the closure is infinite. -/
theorem closure_infinite_of_pump {σ : Substitution A} (W : Weight σ) {u v : List A}
    (κ0 κ1 : Vtx A) (w : List (ℕ × ℕ)) (h0 : CReach W u v κ0)
    (h1 : liftSeqG W κ0 w = some κ1) (hl : κ1.2 = κ0.2) (hz : lamE W.Λ (κ1.1 - κ0.1) = 0)
    (hinf : Set.Infinite (Set.range fun n : ℕ => Mn σ (w.length * n) κ0.1 +
        ∑ j ∈ Finset.range n, Mn σ (w.length * j) (κ1.1 - Mn σ w.length κ0.1))) :
    ¬ Set.Finite {κ : Vtx A | CReach W u v κ} := by
  classical
  intro hfin
  let g : ℕ → A → ℤ := fun n => Mn σ (w.length * n) κ0.1 +
        ∑ j ∈ Finset.range n, Mn σ (w.length * j) (κ1.1 - Mn σ w.length κ0.1)
  have hmem : ∀ n, (g n, κ0.2) ∈ {κ : Vtx A | CReach W u v κ} := by
    intro n
    obtain ⟨κn, hn, hln, _, hEn⟩ := guarded_pump W κ0 κ1 w h1 hl hz n
    have hreach := creach_of_liftSeqG W (repeatDigits w n) κ0 κn h0 hn
    have : κn = (g n, κ0.2) := Prod.ext hEn hln
    show CReach W u v (g n, κ0.2)
    rw [← this]; exact hreach
  have himg : Set.Infinite (Prod.fst '' {κ : Vtx A | CReach W u v κ}) := by
    refine hinf.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨(g n, κ0.2), hmem n, rfl⟩
  exact himg (hfin.image _)

end Foundations.Substitutions.Dynamics.ContactDrift

#print axioms Foundations.Substitutions.Dynamics.ContactDrift.closure_infinite_of_pump

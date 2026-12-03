import Foundations.Substitutions.Dynamics.ContactFiniteGen

/-!
# Finite closure from a spectral splitting of the stable action

`Q` is a `T`-commuting idempotent with stable range (the neutral part: unit-circle eigenvalues).
Hypotheses: `T` is power-bounded on `Q ∘ prs`; `T` contracts the stable complement `prs - Q∘prs`;
the residuals of all digit edges have zero neutral part (trivial holonomy = coboundary).
Conclusion: the guarded closure is finite.  Contraction alone is `Q = 0`.
-/

namespace Foundations.Substitutions.Dynamics.ContactFiniteSplit

open Filter Topology Foundations Foundations.WordSubstitution Foundations.Spectral
  Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ContactFinite
  Foundations.Substitutions.Dynamics.ContactFiniteGen
open Foundations.Substitutions.Dynamics.ContactTheory (Vtx)

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}

/-- The contracting stable complement operator. -/
noncomputable def compOp (P : PerronData σ) (Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)) : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
  incLin σ ∘ₗ (prsLin P - Q ∘ₗ prsLin P)

theorem compOp_apply (P : PerronData σ) (Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (x : A → ℝ) :
    compOp P Q x = incLin σ (P.prs x - Q (P.prs x)) := by
  simp [compOp, prsLin_apply]

/-- Hypotheses on the splitting. -/
structure Split (P : PerronData σ) (Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)) : Prop where
  comm : ∀ x, Q (incLin σ x) = incLin σ (Q x)
  idem : ∀ x, Q (Q x) = Q x
  stable : ∀ x, P.prs (Q x) = Q x

theorem residT_stable (P : PerronData σ) (H : A × A → (A → ℝ)) (κ : Vtx A) (s t : ℕ) :
    P.prs (residT P H κ s t) = residT P H κ s t := by
  unfold residT
  rw [prs_add, prs_sub, prs_prs, prs_prs, prs_incLin, prs_prs]

theorem iter_ker {P : PerronData σ} {Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)} (S : Split P Q)
    (n : ℕ) : ∀ y, P.prs y = y → Q y = 0 → (⇑(compOp P Q))^[n] y = (⇑(incLin σ))^[n] y := by
  induction n with
  | zero => intro y _ _; rfl
  | succ n ih =>
    intro y hp hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : compOp P Q y = incLin σ y := by
      rw [compOp_apply, hp, hy]; simp
    rw [h1]
    exact ih _ (by rw [prs_incLin, hp]) (by rw [S.comm, hy]; simp)

theorem split_pb {P : PerronData σ} {Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)} (S : Split P Q) (C : ℝ)
    (hQb : ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (Q (P.prs z))‖ ≤ C * ‖z‖)
    (hF : ∀ x, Tendsto (fun k => (⇑(compOp P Q))^[k] x) atTop (𝓝 0)) :
    ∃ C' : ℝ, ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (P.prs z)‖ ≤ C' * ‖z‖ := by
  obtain ⟨R, hR0, hR⟩ := LinearDecay.exists_summable_bound (compOp P Q) hF
  have hop : ∀ n, LinearDecay.opSum (compOp P Q) n ≤ R := fun n =>
    (Finset.single_le_sum (f := fun j => LinearDecay.opSum (compOp P Q) j)
      (fun j _ => LinearDecay.opSum_nonneg _ j) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
      (hR (n + 1))
  have hK := Kprs_nonneg P
  refine ⟨max C 0 + R * (Kprs P + max C 0), fun n z => ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hq0 : ‖Q (P.prs z)‖ ≤ max C 0 * ‖z‖ := by
    have := hQb 0 z
    simp only [Function.iterate_zero, id] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hdec : P.prs z = Q (P.prs z) + (P.prs z - Q (P.prs z)) := by abel
  have hker : Q (P.prs z - Q (P.prs z)) = 0 := by rw [map_sub, S.idem]; simp
  have hstab : P.prs (P.prs z - Q (P.prs z)) = P.prs z - Q (P.prs z) := by
    rw [prs_sub, prs_prs, S.stable]
  have hb : ‖P.prs z - Q (P.prs z)‖ ≤ (Kprs P + max C 0) * ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := prs_norm_le P z
    nlinarith
  have hT : (⇑(incLin σ))^[n] (P.prs z) =
      (⇑(incLin σ))^[n] (Q (P.prs z)) + (⇑(compOp P Q))^[n] (P.prs z - Q (P.prs z)) := by
    rw [iter_ker S n _ hstab hker]
    conv_lhs => rw [hdec]
    rw [LinearDecay.iterate_linear, map_add]
  rw [hT]
  refine (norm_add_le _ _).trans ?_
  have h1 := hQb n z
  have h1' : ‖(⇑(incLin σ))^[n] (Q (P.prs z))‖ ≤ max C 0 * ‖z‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 := LinearDecay.norm_iterate_le (compOp P Q) n (P.prs z - Q (P.prs z))
  have h3 : ‖(⇑(compOp P Q))^[n] (P.prs z - Q (P.prs z))‖ ≤ R * ((Kprs P + max C 0) * ‖z‖) :=
    h2.trans (mul_le_mul (hop n) hb (norm_nonneg _) hR0)
  nlinarith

theorem split_sum {P : PerronData σ} {Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)} (S : Split P Q)
    (hF : ∀ x, Tendsto (fun k => (⇑(compOp P Q))^[k] x) atTop (𝓝 0))
    (r : A → ℝ) (hp : P.prs r = r) (hr : Q r = 0) :
    ∃ R : ℝ, ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖(⇑(incLin σ))^[j] r‖ ≤ R := by
  obtain ⟨R, hR0, hR⟩ := LinearDecay.exists_summable_bound (compOp P Q) hF
  refine ⟨R * ‖r‖, fun N => ?_⟩
  calc ∑ j ∈ Finset.range N, ‖(⇑(incLin σ))^[j] r‖
      = ∑ j ∈ Finset.range N, ‖(⇑(compOp P Q))^[j] r‖ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [iter_ker S j r hp hr]
    _ ≤ ∑ j ∈ Finset.range N, LinearDecay.opSum (compOp P Q) j * ‖r‖ :=
        Finset.sum_le_sum (fun j _ => LinearDecay.norm_iterate_le _ j r)
    _ = (∑ j ∈ Finset.range N, LinearDecay.opSum (compOp P Q) j) * ‖r‖ := by rw [Finset.sum_mul]
    _ ≤ R * ‖r‖ := mul_le_mul_of_nonneg_right (hR N) (norm_nonneg _)

/-- **Finite closure from a spectral splitting.** -/
theorem closure_finite_split (P : PerronData σ) (H : A × A → (A → ℝ))
    (Q : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (S : Split P Q) (C : ℝ)
    (hQb : ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (Q (P.prs z))‖ ≤ C * ‖z‖)
    (hF : ∀ x, Tendsto (fun k => (⇑(compOp P Q))^[k] x) atTop (𝓝 0))
    (hres : ∀ (a b : A) (s t : ℕ), s < (σ a).length → t < (σ b).length →
      Q (residT P H ((0 : A → ℤ), (a, b)) s t) = 0)
    (u v : List A) :
    Set.Finite {κ : Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ} := by
  classical
  obtain ⟨C', hC'⟩ := split_pb S C hQb hF
  have hsum : ∀ e ∈ edgeSet σ, ∃ R : ℝ, ∀ N : ℕ, ∑ j ∈ Finset.range N,
      ‖(⇑(incLin σ))^[j] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖ ≤ R := by
    intro e he
    have he' := (Finset.mem_filter.1 he).2
    exact split_sum S hF _ (residT_stable P H _ _ _)
      (hres e.1 e.2.1 e.2.2.1 e.2.2.2 he'.1 he'.2)
  choose! Rf hRf using hsum
  refine closure_finite_gen P H C' (∑ e ∈ edgeSet σ, |Rf e|) hC' ?_ u v
  intro a b s t hs ht N
  have hm := mem_edgeSet (σ := σ) hs ht
  exact (hRf _ hm N).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |Rf e|) (fun _ _ => abs_nonneg _) hm))


/-- Contraction (`Q = 0`, `H = 0`) recovers `closure_finite` through the splitting theorem. -/
theorem closure_finite_via_split (P : PerronData σ)
    (hstab : ∀ x : A → ℝ, Tendsto (fun k => (incidenceApplyReal σ)^[k] (P.prs x)) atTop (𝓝 0))
    (u v : List A) :
    Set.Finite {κ : Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ} := by
  have hp0 : P.prs (0 : A → ℝ) = 0 := by
    rw [← prsLin_apply]; exact map_zero _
  have hS : Split P (0 : (A → ℝ) →ₗ[ℝ] (A → ℝ)) :=
    ⟨fun x => by simp, fun x => by simp, fun x => by simpa using hp0⟩
  refine closure_finite_split P (fun _ => 0) 0 hS 0 (fun n z => by simp) ?_ ?_ u v
  · intro x
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (hstab x).comp (tendsto_add_atTop_nat 1)
    have hc : compOp P (0 : (A → ℝ) →ₗ[ℝ] (A → ℝ)) = stableMap P := by
      ext y; simp [compOp_apply, stableMap, prsLin_apply]
    rw [hc]
    simpa [stableMap_iterate, Function.comp_def] using this
  · intro a b s t _ _
    simp [residT, hp0]

end Foundations.Substitutions.Dynamics.ContactFiniteSplit

#print axioms Foundations.Substitutions.Dynamics.ContactFiniteSplit.closure_finite_via_split

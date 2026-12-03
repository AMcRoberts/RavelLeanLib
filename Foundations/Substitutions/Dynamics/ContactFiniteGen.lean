import Foundations.Substitutions.Dynamics.ContactFinite

/-!
# Finite closure with a transfer function (neutral part with trivial holonomy, mixed spectra)

Closure finiteness does not need contraction.  Let `T = M` act on the stable space, `H : A × A → ℝ^A` a *transfer function*
on letter pairs, and `ρ(a,b,s,t) = prs(translation) - prs H(σa[s], σb[t]) + T prs H(a,b)` the residual of the digit
`(s,t)`.  If `T` is power-bounded on the stable space and every residual has summable `T`-orbit, the closure of every pair is
finite.  Contraction is `H = 0`; a unit-circle part with trivial holonomy is a residual that vanishes (a coboundary).
-/

namespace Foundations.Substitutions.Dynamics.ContactFiniteGen

open Filter Topology Foundations Foundations.WordSubstitution Foundations.Spectral
  Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ContactFinite
open Foundations.Substitutions.Dynamics.ContactTheory (Vtx)
open Foundations.Substitutions.Dynamics.ContactUniversal (liftSeq liftV edgeVec liftV_fst)

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem prs_add {σ : Substitution A} (P : PerronData σ) (x y : A → ℝ) :
    P.prs (x + y) = P.prs x + P.prs y := by
  simpa [prsLin_apply] using (prsLin P).map_add x y

theorem prs_sub {σ : Substitution A} (P : PerronData σ) (x y : A → ℝ) :
    P.prs (x - y) = P.prs x - P.prs y := by
  simpa [prsLin_apply] using (prsLin P).map_sub x y

theorem prs_incLin {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.prs (incLin σ x) = incLin σ (P.prs x) := by
  rw [incLin_apply, P.prs_incidence, ← incLin_apply]

variable {σ : Substitution A} (P : PerronData σ) (H : A × A → (A → ℝ))

/-- The stable error of a vertex against the transfer function. -/
noncomputable def zOf (κ : Vtx A) : A → ℝ :=
  P.prs (latticeToReal κ.1) - P.prs (H κ.2)

/-- The residual of the digit `(s, t)` at a vertex (depends only on the letters). -/
noncomputable def residT (κ : Vtx A) (s t : ℕ) : A → ℝ :=
  P.prs (latticeToReal (edgeVec σ κ s t)) -
    P.prs (H ((σ κ.2.1).getD s κ.2.1, (σ κ.2.2).getD t κ.2.2)) + incLin σ (P.prs (H κ.2))

theorem residT_letters (κ κ' : Vtx A) (h : κ.2 = κ'.2) (s t : ℕ) :
    residT P H κ s t = residT P H κ' s t := by
  have h1 : κ.2.1 = κ'.2.1 := congrArg Prod.fst h
  have h2 : κ.2.2 = κ'.2.2 := congrArg Prod.snd h
  simp only [residT, edgeVec, h1, h2, h]

theorem z_step (κ : Vtx A) (s t : ℕ) (hs : s < (σ κ.2.1).length) (ht : t < (σ κ.2.2).length) :
    zOf P H (liftV σ κ s t hs ht) = incLin σ (zOf P H κ) + residT P H κ s t := by
  have hl : (liftV σ κ s t hs ht).2 = ((σ κ.2.1).getD s κ.2.1, (σ κ.2.2).getD t κ.2.2) := by
    simp [liftV, List.getD_eq_getElem?_getD, hs, ht]
  unfold zOf residT
  rw [hl, liftV_fst, cast_add, cast_Mv, prs_add, ← incLin_apply, prs_incLin, map_sub]
  abel

/-- The residual at step `m` of a digit path. -/
noncomputable def rr (κ : Vtx A) (ds : List (ℕ × ℕ)) (m : ℕ) : A → ℝ :=
  match liftSeq σ κ (ds.take m) with
  | some κm => residT P H κm (ds.getD m (0, 0)).1 (ds.getD m (0, 0)).2
  | none => 0

theorem z_unroll :
    ∀ (ds : List (ℕ × ℕ)) (κ κ' : Vtx A), liftSeq σ κ ds = some κ' →
      zOf P H κ' = (⇑(incLin σ))^[ds.length] (zOf P H κ) +
        ∑ m ∈ Finset.range ds.length, (⇑(incLin σ))^[ds.length - 1 - m] (rr P H κ ds m) := by
  intro ds
  induction ds with
  | nil => intro κ κ' h; simp [ContactUniversal.liftSeq] at h; subst h; simp
  | cons x ds ih =>
    intro κ κ' h
    obtain ⟨s, t⟩ := x
    simp only [ContactUniversal.liftSeq] at h
    have hv : s < (σ κ.2.1).length ∧ t < (σ κ.2.2).length := by
      by_contra hn; rw [dif_neg hn] at h; simp at h
    rw [dif_pos hv] at h
    have hih := ih _ _ h
    rw [z_step P H κ s t hv.1 hv.2] at hih
    rw [hih, List.length_cons, Finset.sum_range_succ']
    -- the head term and the shifted tail terms
    have hhead : rr P H κ ((s, t) :: ds) 0 = residT P H κ s t := by simp [rr, ContactUniversal.liftSeq]
    have htail : ∀ m, rr P H κ ((s, t) :: ds) (m + 1) = rr P H (liftV σ κ s t hv.1 hv.2) ds m := by
      intro m
      simp [rr, ContactUniversal.liftSeq, dif_pos hv]
    simp only [hhead, htail]
    have hadd : ∀ (n : ℕ) (x y : A → ℝ), (⇑(incLin σ))^[n] (x + y) =
        (⇑(incLin σ))^[n] x + (⇑(incLin σ))^[n] y := by
      intro n x y
      simp only [LinearDecay.iterate_linear, map_add]
    set n := ds.length with hn
    have e1 : ∀ x ∈ Finset.range n,
        (⇑(incLin σ))^[n + 1 - 1 - (x + 1)] (rr P H (liftV σ κ s t hv.1 hv.2) ds x) =
        (⇑(incLin σ))^[n - 1 - x] (rr P H (liftV σ κ s t hv.1 hv.2) ds x) := by
      intro x _
      have : n + 1 - 1 - (x + 1) = n - 1 - x := by omega
      rw [this]
    rw [Finset.sum_congr rfl e1]
    have e0 : n + 1 - 1 - 0 = n := by omega
    rw [e0, hadd, Function.iterate_succ_apply]
    abel


/-! ### from a bound on the stable part to finiteness -/

theorem finite_of_prs_bound (P : PerronData σ) (u v : List A) (B : ℝ)
    (hB : ∀ κ : Vtx A, ContactTheory.CReach (weightOfPerron P) u v κ → ‖P.prs (latticeToReal κ.1)‖ ≤ B) :
    Set.Finite {κ : Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ} := by
  classical
  set SL : ℝ := ∑ x, P.omega_dual x with hSL
  set SO : ℝ := ∑ a, P.omega a with hSO
  have hSO0 : 0 ≤ SO := Finset.sum_nonneg (fun a _ => (P.omega_pos a).le)
  have hbound : ∀ κ ∈ {κ : Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ},
      ∀ a, |(κ.1 a : ℝ)| ≤ B + SL * SO := by
    intro κ hκ a
    have hκ' : ContactTheory.CReach (weightOfPerron P) u v κ := hκ
    have hov : ContactTheory.ov (weightOfPerron P).Λ κ := by
      cases hκ' with
      | seed hc => obtain ⟨_, _, _, _, _, h⟩ := hc; exact h
      | step _ s t hs ht h => exact h
    have hpru : ‖P.pru (latticeToReal κ.1)‖ ≤ SL * SO := by
      refine (pru_norm_le' P _).trans ?_
      have hw := lamE_eq_unstable P κ.1
      obtain ⟨hl, hr⟩ := hov
      rw [hw] at hl hr
      have hs1 : P.omega_dual κ.2.1 ≤ SL :=
        Finset.single_le_sum (f := P.omega_dual) (fun x _ => (P.omega_dual_pos x).le) (Finset.mem_univ _)
      have hs2 : P.omega_dual κ.2.2 ≤ SL :=
        Finset.single_le_sum (f := P.omega_dual) (fun x _ => (P.omega_dual_pos x).le) (Finset.mem_univ _)
      have hl' : -P.omega_dual κ.2.1 < P.unstableCoordinate (latticeToReal κ.1) := by
        simpa [weightOfPerron] using hl
      have hr' : P.unstableCoordinate (latticeToReal κ.1) < P.omega_dual κ.2.2 := by
        simpa [weightOfPerron] using hr
      have habs : |P.unstableCoordinate (latticeToReal κ.1)| ≤ SL := by
        rw [abs_le]
        exact ⟨(neg_le_neg hs1).trans hl'.le, hr'.le.trans hs2⟩
      exact mul_le_mul_of_nonneg_right habs hSO0
    have hsplit : latticeToReal κ.1 = P.pru (latticeToReal κ.1) + P.prs (latticeToReal κ.1) := by
      funext y; simp [PerronData.prs]
    have hnorm : ‖latticeToReal κ.1‖ ≤ B + SL * SO := by
      calc ‖latticeToReal κ.1‖ = ‖P.pru (latticeToReal κ.1) + P.prs (latticeToReal κ.1)‖ := by
            rw [← hsplit]
        _ ≤ ‖P.pru (latticeToReal κ.1)‖ + ‖P.prs (latticeToReal κ.1)‖ := norm_add_le _ _
        _ ≤ B + SL * SO := by linarith [hB κ hκ']
    have hentry : |latticeToReal κ.1 a| ≤ ‖latticeToReal κ.1‖ := by
      have := norm_le_pi_norm (latticeToReal κ.1) a
      simpa using this
    simpa [latticeToReal] using hentry.trans hnorm
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ, B + SL * SO ≤ Nb := ⟨⌈B + SL * SO⌉₊, Nat.le_ceil _⟩
  have hbox : Set.Finite {E : A → ℤ | ∀ a, |E a| ≤ (Nb : ℤ)} := by
    refine (Set.finite_Icc (fun _ : A => -(Nb : ℤ)) (fun _ => (Nb : ℤ))).subset ?_
    intro E hE
    refine ⟨fun a => ?_, fun a => ?_⟩
    · exact (abs_le.1 (hE a)).1
    · exact (abs_le.1 (hE a)).2
  have hfin : Set.Finite ({E : A → ℤ | ∀ a, |E a| ≤ (Nb : ℤ)} ×ˢ (Set.univ : Set A) ×ˢ (Set.univ : Set A)) :=
    hbox.prod (Set.finite_univ.prod Set.finite_univ)
  refine hfin.subset ?_
  intro κ hκ
  refine ⟨?_, Set.mem_univ _, Set.mem_univ _⟩
  intro a
  have h2 : |(κ.1 a : ℝ)| ≤ (Nb : ℝ) := (hbound κ hκ a).trans hNb
  have : ((|κ.1 a| : ℤ) : ℝ) ≤ ((Nb : ℤ) : ℝ) := by
    rw [Int.cast_abs]; exact_mod_cast h2
  exact_mod_cast this


/-! ### the orbit bound -/

theorem digit_valid (ds : List (ℕ × ℕ)) (κ κ' : Vtx A) (h : liftSeq σ κ ds = some κ')
    (m : ℕ) (hm : m < ds.length) :
    ∃ κm : Vtx A, liftSeq σ κ (ds.take m) = some κm ∧
      (ds[m]'hm).1 < (σ κm.2.1).length ∧ (ds[m]'hm).2 < (σ κm.2.2).length := by
  have hsplit : ds = ds.take m ++ ds.drop m := (List.take_append_drop m ds).symm
  rw [hsplit, ContactUniversal.liftSeq_append_list] at h
  cases hk : liftSeq σ κ (ds.take m) with
  | none => rw [hk] at h; simp at h
  | some κm =>
    rw [hk] at h
    simp only [Option.bind_some] at h
    refine ⟨κm, rfl, ?_⟩
    have hd : ds.drop m = ds[m]'hm :: ds.drop (m + 1) := List.drop_eq_getElem_cons hm
    rw [hd] at h
    simp only [ContactUniversal.liftSeq] at h
    by_contra hn
    rw [dif_neg hn] at h
    simp at h

theorem rr_eq_rho (ds : List (ℕ × ℕ)) (κ κ' : Vtx A) (h : liftSeq σ κ ds = some κ')
    (m : ℕ) (hm : m < ds.length) :
    ∃ a b s t : _, s < (σ a).length ∧ t < (σ b).length ∧
      rr P H κ ds m = residT P H ((0 : A → ℤ), (a, b)) s t := by
  obtain ⟨κm, hk, hs, ht⟩ := digit_valid ds κ κ' h m hm
  refine ⟨κm.2.1, κm.2.2, (ds[m]'hm).1, (ds[m]'hm).2, hs, ht, ?_⟩
  have hg : ds.getD m (0, 0) = ds[m]'hm := by simp [List.getD_eq_getElem?_getD, hm]
  simp only [rr, hk, hg]
  exact residT_letters P H κm ((0 : A → ℤ), (κm.2.1, κm.2.2)) rfl _ _

/-- The finite set of valid digit-edges. -/
noncomputable def edgeSet (σ : Substitution A) : Finset (A × A × ℕ × ℕ) :=
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (Lmax σ) ×ˢ Finset.range (Lmax σ)).filter
    (fun e => e.2.2.1 < (σ e.1).length ∧ e.2.2.2 < (σ e.2.1).length)

theorem mem_edgeSet {a b : A} {s t : ℕ} (hs : s < (σ a).length) (ht : t < (σ b).length) :
    (a, b, s, t) ∈ edgeSet σ := by
  have h1 : (σ a).length ≤ Lmax σ := Finset.le_sup (f := fun c => (σ c).length) (Finset.mem_univ a)
  have h2 : (σ b).length ≤ Lmax σ := Finset.le_sup (f := fun c => (σ c).length) (Finset.mem_univ b)
  simp only [edgeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  exact ⟨⟨by omega, by omega⟩, hs, ht⟩

theorem rr_le_sum (ds : List (ℕ × ℕ)) (κ0 κ : Vtx A) (h : liftSeq σ κ0 ds = some κ)
    (m : ℕ) (hm : m < ds.length) (n : ℕ) :
    ‖(⇑(incLin σ))^[n] (rr P H κ0 ds m)‖ ≤ ∑ e ∈ edgeSet σ,
      ‖(⇑(incLin σ))^[n] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖ := by
  obtain ⟨a, b, s, t, hs, ht, hr⟩ := rr_eq_rho P H ds κ0 κ h m hm
  rw [hr]
  have hmem := mem_edgeSet (σ := σ) hs ht
  let g : A × A × ℕ × ℕ → ℝ := fun e =>
    ‖(⇑(incLin σ))^[n] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖
  have key : g (a, b, s, t) ≤ ∑ e ∈ edgeSet σ, g e :=
    Finset.single_le_sum (f := g) (fun e _ => norm_nonneg _) hmem
  exact key

theorem z_bound (C : ℝ) (hC : ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (P.prs z)‖ ≤ C * ‖z‖)
    (R : ℝ) (hR : ∀ (a b : A) (s t : ℕ), s < (σ a).length → t < (σ b).length → ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ‖(⇑(incLin σ))^[j] (residT P H ((0 : A → ℤ), (a, b)) s t)‖ ≤ R)
    (κ0 κ : Vtx A) (ds : List (ℕ × ℕ)) (h : liftSeq σ κ0 ds = some κ) :
    ‖zOf P H κ‖ ≤ C * ‖latticeToReal κ0.1 - H κ0.2‖ + ((edgeSet σ).card : ℝ) * R := by
  rw [z_unroll P H ds κ0 κ h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have : zOf P H κ0 = P.prs (latticeToReal κ0.1 - H κ0.2) := by
      unfold zOf; rw [prs_sub]
    rw [this]; exact hC _ _
  · set k := ds.length with hk
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range k, ‖(⇑(incLin σ))^[k - 1 - m] (rr P H κ0 ds m)‖
        ≤ ∑ m ∈ Finset.range k, ∑ e ∈ edgeSet σ,
            ‖(⇑(incLin σ))^[k - 1 - m] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          exact rr_le_sum P H ds κ0 κ h m (Finset.mem_range.1 hm) (k - 1 - m)
      _ = ∑ e ∈ edgeSet σ, ∑ m ∈ Finset.range k,
            ‖(⇑(incLin σ))^[k - 1 - m] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖ :=
          Finset.sum_comm
      _ = ∑ e ∈ edgeSet σ, ∑ j ∈ Finset.range k,
            ‖(⇑(incLin σ))^[j] (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖ := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_range_reflect (fun j => ‖(⇑(incLin σ))^[j]
            (residT P H ((0 : A → ℤ), (e.1, e.2.1)) e.2.2.1 e.2.2.2)‖) k]
      _ ≤ ∑ e ∈ edgeSet σ, R := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have he' := (Finset.mem_filter.1 he).2
          exact hR e.1 e.2.1 e.2.2.1 e.2.2.2 he'.1 he'.2 k
      _ = ((edgeSet σ).card : ℝ) * R := by simp


theorem seed_bound (u v : List A) :
    ∃ B0 : ℝ, ∀ (i j : ℕ) (hi : i < u.length) (hj : j < v.length),
      ‖latticeToReal (ContactUniversal.seedV u v i j hi hj).1 - H (ContactUniversal.seedV u v i j hi hj).2‖ ≤ B0 := by
  classical
  let g : ℕ × ℕ → ℝ := fun p =>
    if h : p.1 < u.length ∧ p.2 < v.length then
      ‖latticeToReal (ContactUniversal.seedV u v p.1 p.2 h.1 h.2).1 -
        H (ContactUniversal.seedV u v p.1 p.2 h.1 h.2).2‖ else 0
  refine ⟨∑ p ∈ Finset.range u.length ×ˢ Finset.range v.length, g p, fun i j hi hj => ?_⟩
  have hm : (i, j) ∈ Finset.range u.length ×ˢ Finset.range v.length := by
    simp [Finset.mem_product, hi, hj]
  have := Finset.single_le_sum (f := g) (fun p _ => by
    simp only [g]; split_ifs <;> positivity) hm
  simpa [g, hi, hj] using this

/-- **Finite closure with a transfer function** (power-bounded stable action,
summable residual orbits).  Contraction is the case `H = 0`. -/
theorem closure_finite_gen (C R : ℝ)
    (hC : ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (P.prs z)‖ ≤ C * ‖z‖)
    (hR : ∀ (a b : A) (s t : ℕ), s < (σ a).length → t < (σ b).length → ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ‖(⇑(incLin σ))^[j] (residT P H ((0 : A → ℤ), (a, b)) s t)‖ ≤ R)
    (u v : List A) :
    Set.Finite {κ : Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ} := by
  classical
  obtain ⟨B0, hB0⟩ := seed_bound H u v
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ (n : ℕ) (z : A → ℝ), ‖(⇑(incLin σ))^[n] (P.prs z)‖ ≤ max C 0 * ‖z‖ := fun n z =>
    (hC n z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine finite_of_prs_bound P u v
    (max C 0 * B0 + ((edgeSet σ).card : ℝ) * R + ∑ p : A × A, ‖P.prs (H p)‖ + 0) ?_
  intro κ hκ
  obtain ⟨i, j, hi, hj, ds, hds⟩ :=
    (ContactUniversal.closure_iff_path σ u v κ).1 (creach_to_T _ hκ)
  have hz := z_bound P H (max C 0) hC' R hR _ κ ds hds
  have hz0 := mul_le_mul_of_nonneg_left (hB0 i j hi hj) hC0
  have hH : ‖P.prs (H κ.2)‖ ≤ ∑ p : A × A, ‖P.prs (H p)‖ :=
    Finset.single_le_sum (f := fun p : A × A => ‖P.prs (H p)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  have hdec : P.prs (latticeToReal κ.1) = zOf P H κ + P.prs (H κ.2) := by
    unfold zOf; abel
  rw [hdec]
  calc ‖zOf P H κ + P.prs (H κ.2)‖ ≤ ‖zOf P H κ‖ + ‖P.prs (H κ.2)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Foundations.Substitutions.Dynamics.ContactFiniteGen

#print axioms Foundations.Substitutions.Dynamics.ContactFiniteGen.closure_finite_gen

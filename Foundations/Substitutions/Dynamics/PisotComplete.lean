import Foundations.Substitutions.Dynamics.PisotComplete1
import Foundations.Substitutions.Dynamics.PisotMachine
import Foundations.Substitutions.Dynamics.PisotSteinFull
import Foundations.Substitutions.Dynamics.PisotBracketExist

/-!
# Completeness of the Pisot automaton

`completeness : Completeness` — every counterexample (an irreducible Pisot substitution with
a real trap) has a valid certificate. Hence (`neverHalts_iff`)

  `NeverHalts ↔ PisotConjectureTrap`.
-/

open Polynomial Matrix

namespace PisotSpec

variable {m : ℕ}

lemma charpoly_as_cpoly (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    X ^ (m + 1) + ∑ i : Fin (m + 1), C (M.charpoly.coeff i) * X ^ (i : ℕ) = M.charpoly := by
  have h := (charpoly_monic M).as_sum
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  conv_rhs => rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (M.charpoly.coeff i) * X ^ i)]

lemma realVal_neg' {N : ℕ} (v : Fin N → ℚ) (x : ℝ) : realVal (-v) x = -realVal v x := by
  simp [realVal, Finset.sum_neg_distrib]

theorem completeness : Completeness := by
  intro hnot
  simp only [PisotConjectureTrap, not_forall, not_not] at hnot
  obtain ⟨n, σ, ⟨hdet, _⟩, β, ℓ, hP, hLV, T, ⟨o, hoT, hreal⟩, hTov, hTcl⟩ := hnot
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso
      have := hP.2.2.1
      have h1 : σ.mat.charpoly = 1 := Matrix.charpoly_isEmpty
      rw [h1, Polynomial.map_one, rootMultiplicity_eq_zero (by simp)] at this
      norm_num at this
    · exact ⟨m, rfl⟩
  classical
  set M := σ.mat
  obtain ⟨w, lam, hlam, hw⟩ := exact_lengths M β hP ℓ hLV.1 hLV.2
  obtain ⟨L, Lq, D, Dq, i0, hD, hDq, hLq, hS⟩ := stein_cert_of_pisot M (Nat.succ_pos m) β hP hdet
  have hirr := irreducible_rat_of_pisot M β hP hdet
  have hβR := pisot_real_root _ β hP
  have hind : ∀ u : Fin (m + 1) → ℚ, realVal u β = 0 → u = 0 := fun u h =>
    (realVal_eq_zero_iff M.charpoly (charpoly_monic M) (by simp) hirr β hβR u).1 h
  obtain ⟨k, a0, wi, wj, r1, r2, hwi, hwj, hr1, hr2, hret, ho1, ho2, ho3, hoov⟩ := hreal
  -- provisional certificate (bracket filled in later)
  set g : Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ) → Subst.Overlap (m + 1) :=
    fun u => (u.1, u.2.1, realVal u.2.2 β / lam)
  have hginj : Set.InjOn g (g ⁻¹' (T : Set _)) := by
    intro u _ u' _ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : realVal (u.2.2 - u'.2.2) β = 0 := by
      rw [realVal_sub]; field_simp at h3; linarith
    have := hind _ this
    exact Prod.ext h1 (Prod.ext h2 (sub_eq_zero.mp this))
  set DS : Finset (Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ)) := T.preimage g hginj
  let c0 : Cert m := ⟨σ.img, fun i => M.charpoly.coeff i, 0, 0, L, Lq, D, Dq, i0, w, k, a0, wi, wj, r1, r2,
    DS.toList⟩
  have hc0σ : c0.σ = σ := rfl
  -- real values of positions and children
  have hposR : ∀ (ws : List (Fin (m + 1))) (i : ℕ), realVal (c0.posV ws i) β = lam * Subst.pos ℓ ws i := by
    intro ws i
    simp only [Cert.posV, Subst.pos, realVal_list_sum, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun a _ => by
      show realVal (c0.ell a) β = lam * ℓ a
      exact hw a
  have hcp : c0.cpoly = M.charpoly := charpoly_as_cpoly M
  have hroot0 : β ^ (m + 1) + ∑ i : Fin (m + 1), (c0.cf i : ℝ) * β ^ (i : ℕ) = 0 := by
    rw [← c0.cpoly_evalR, hcp]; exact hβR
  have hchildR : ∀ x y t j k', realVal (c0.childV x y t j k') β =
      β * realVal t β + lam * Subst.pos ℓ (σ.img y) k' - lam * Subst.pos ℓ (σ.img x) j := by
    intro x y t j k'
    simp only [Cert.childV, realVal_sub, realVal_add, realVal_mulX c0.cf _ β hroot0, hposR]
    rfl
  -- candidate test vectors
  set kids : Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ) → List (Fin (m + 1) → ℚ) := fun u =>
    (List.range (σ.img u.1).length).flatMap fun j => (List.range (σ.img u.2.1).length).flatMap fun k' =>
      [w ((σ.img u.1).getD j a0) - c0.childV u.1 u.2.1 u.2.2 j k',
       w ((σ.img u.2.1).getD k' a0) + c0.childV u.1 u.2.1 u.2.2 j k']
  set cand : List (Fin (m + 1) → ℚ) := [c0.derV] ++ (List.finRange (m + 1)).map w ++
    DS.toList.flatMap fun u => [w u.1 - u.2.2, w u.2.1 + u.2.2, u.2.2] ++ kids u
  set W := cand.filter fun u => decide (realVal u β ≠ 0)
  obtain ⟨lo, hi, hlo1, hlh, hloP, hhiP, hβlo, hβhi, htestW⟩ :=
    bracket_exists M.charpoly β hP W (fun u hu => by simpa [W] using (List.mem_filter.1 hu).2)
  let c : Cert m := { c0 with lo := lo, hi := hi }
  have hcσ : c.σ = σ := rfl
  have htest : ∀ u ∈ cand, realVal u β ≠ 0 → c.Test u := fun u hu hne =>
    htestW u (List.mem_filter.2 ⟨hu, by simpa using hne⟩)
  have hsgn : ∀ u, c.Test u → SignType.sign (evalVec u lo) = SignType.sign (realVal u β) := fun u ht =>
    (sign_vec u lo hi β hβlo hβhi ht).symm
  have hPos : ∀ u ∈ cand, 0 < realVal u β → c.Pos u := by
    intro u hu hp
    refine ⟨htest u hu hp.ne', ?_⟩
    have := hsgn u (htest u hu hp.ne')
    rw [sign_pos hp] at this
    exact sign_eq_one_iff.1 this
  have hNonZero : ∀ u ∈ cand, realVal u β ≠ 0 → c.NonZero u := by
    intro u hu hne
    refine ⟨htest u hu hne, fun h0 => ?_⟩
    have := hsgn u (htest u hu hne)
    rw [h0, sign_zero] at this
    exact hne (sign_eq_zero_iff.1 this.symm)
  have hNonPos : ∀ u ∈ cand, realVal u β ≤ 0 → c.NonPos u := by
    intro u hu hle
    rcases hle.lt_or_eq with hlt | heq
    · right
      refine ⟨htest u hu hlt.ne, ?_⟩
      have := hsgn u (htest u hu hlt.ne)
      rw [sign_neg hlt] at this
      exact sign_eq_neg_one_iff.1 this
    · left; exact hind u heq
  -- membership facts for the candidate list
  have hmem_der : c0.derV ∈ cand := by simp [cand]
  have hmem_w : ∀ a, w a ∈ cand := fun a => by simp [cand]
  have hmem_T : ∀ u ∈ DS, w u.1 - u.2.2 ∈ cand ∧ w u.2.1 + u.2.2 ∈ cand ∧ u.2.2 ∈ cand := by
    intro u hu
    have hu' : u ∈ DS.toList := Finset.mem_toList.2 hu
    refine ⟨?_, ?_, ?_⟩ <;> simp only [cand, List.mem_append, List.mem_flatMap] <;>
      exact Or.inr ⟨u, hu', by simp⟩
  have hmem_kid : ∀ u ∈ DS, ∀ j (hj : j < (σ.img u.1).length) k' (hk : k' < (σ.img u.2.1).length),
      w (σ.img u.1)[j] - c0.childV u.1 u.2.1 u.2.2 j k' ∈ cand ∧
      w (σ.img u.2.1)[k'] + c0.childV u.1 u.2.1 u.2.2 j k' ∈ cand := by
    intro u hu j hj k' hk
    have hu' : u ∈ DS.toList := Finset.mem_toList.2 hu
    have e1 : (σ.img u.1).getD j a0 = (σ.img u.1)[j] := List.getD_eq_getElem _ _ hj
    have e2 : (σ.img u.2.1).getD k' a0 = (σ.img u.2.1)[k'] := List.getD_eq_getElem _ _ hk
    constructor <;> simp only [cand, List.mem_append, List.mem_flatMap] <;> refine Or.inr ⟨u, hu', ?_⟩ <;>
      simp only [List.mem_append, kids, List.mem_flatMap, List.mem_range] <;> right <;>
      exact ⟨j, hj, k', hk, by simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]⟩
  -- the simple root: p'(β) ≠ 0
  have hder : realVal c0.derV β ≠ 0 := by
    rw [c0.derV_eval, hcp]
    intro h0
    have hne0 : M.charpoly.map (Int.castRingHom ℂ) ≠ 0 := ((charpoly_monic M).map _).ne_zero
    have hr : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
      by_contra hn
      have := hP.2.2.1
      rw [rootMultiplicity_eq_zero hn] at this
      exact absurd this (by norm_num)
    have : 1 < rootMultiplicity (β : ℂ) (M.charpoly.map (Int.castRingHom ℂ)) := by
      rw [one_lt_rootMultiplicity_iff_isRoot hne0]
      refine ⟨hr, ?_⟩
      rw [IsRoot.def, derivative_map, eval_complex_of_real]
      rw [← derivative_map]; exact_mod_cast h0
    rw [hP.2.2.1] at this; norm_num at this
  -- assemble
  refine ⟨m, c, ?_⟩
  refine ⟨?_, ⟨hlo1, hlh, ?_, ?_⟩, ?_, hdet, hD, hDq, hLq, hS, ?_, ?_, ⟨hwi, hwj, hr1, hr2, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    show c0.evalP t = _
    rw [← c0.cpoly_eval, hcp, eval_charpoly]
    rfl
  · show c0.evalPQ lo < 0
    rw [← c0.cpoly_evalQ, hcp]; exact hloP
  · show 0 < c0.evalPQ hi
    rw [← c0.cpoly_evalQ, hcp]; exact hhiP
  · exact hNonZero _ hmem_der hder
  · intro b
    rw [← sub_eq_zero]
    apply hind
    show realVal (∑ a, ((σ.mat a b : ℤ) : ℚ) • w a - mulX c0.cf (w b)) β = 0
    rw [realVal_sub, realVal_finset_sum, realVal_mulX c0.cf _ β hroot0]
    simp only [realVal_smul, hw]
    have := hLV.2 b
    simp only [Subst.mat] at this
    rw [sub_eq_zero]
    calc ∑ a, (((σ.mat a b : ℤ) : ℚ) : ℝ) * (lam * ℓ a) = lam * ∑ a, ℓ a * (σ.mat a b : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by push_cast; ring
      _ = β * (lam * ℓ b) := by simp only [Subst.mat]; rw [← this]; ring
  · intro a
    exact hPos _ (hmem_w a) (by rw [hw]; exact mul_pos hlam (hLV.1 a))
  · show (σ.iter k a0).getD r1 a0 = (σ.iter k a0).getD r2 a0
    rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2]; exact hret
  · -- the root is in the trap list
    apply Finset.mem_toList.2
    rw [Finset.mem_preimage]
    have : g c0.root = o := by
      show g ((σ.iter k a0).getD wi a0, (σ.iter k a0).getD wj a0,
        c0.posV (σ.iter k a0) wj - (c0.posV (σ.iter k a0) r1 - c0.posV (σ.iter k a0) r2) -
          c0.posV (σ.iter k a0) wi) = o
      simp only [g]
      rw [List.getD_eq_getElem _ _ hwi, List.getD_eq_getElem _ _ hwj]
      refine Prod.ext ho1.symm (Prod.ext ho2.symm ?_)
      show realVal (c0.posV (σ.iter k a0) wj - (c0.posV (σ.iter k a0) r1 - c0.posV (σ.iter k a0) r2) -
          c0.posV (σ.iter k a0) wi) β / lam = o.2.2
      simp only [realVal_sub, hposR]
      rw [ho3]; field_simp
    show g c0.root ∈ T
    rw [this]; exact hoT
  · intro u hu
    have huDS : u ∈ DS := Finset.mem_toList.1 hu
    have hgT : g u ∈ T := Finset.mem_preimage.1 huDS
    obtain ⟨⟨hov1, hov2⟩, hnc⟩ := hTov (g u) hgT
    obtain ⟨m1, m2, m3⟩ := hmem_T u huDS
    simp only [g] at hov1 hov2 hnc
    refine ⟨hPos _ m1 ?_, hPos _ m2 ?_, ?_⟩
    · rw [realVal_sub, hw]
      have := (div_lt_iff₀ hlam).1 hov1
      linarith
    · rw [realVal_add, hw]
      have := (lt_div_iff₀ hlam).1 hov2
      linarith
    · by_cases hxy : u.1 = u.2.1
      · right
        refine hNonZero _ m3 fun h0 => hnc ⟨hxy, ?_⟩
        simp [h0]
      · left; exact hxy
  · intro u hu j hj k' hk
    have huDS : u ∈ DS := Finset.mem_toList.1 hu
    have hgT : g u ∈ T := Finset.mem_preimage.1 huDS
    obtain ⟨mk1, mk2⟩ := hmem_kid u huDS j hj k' hk
    set cv := c0.childV u.1 u.2.1 u.2.2 j k'
    set t' := realVal cv β / lam
    have ht' : t' = β * (realVal u.2.2 β / lam) + Subst.pos ℓ (σ.img u.2.1) k' -
        Subst.pos ℓ (σ.img u.1) j := by
      simp only [t', cv, hchildR]; field_simp
    by_cases hov : Subst.IsOverlap ℓ ((σ.img u.1)[j], (σ.img u.2.1)[k'], t')
    · left
      have hch : σ.IsChild β ℓ (g u) ((σ.img u.1)[j], (σ.img u.2.1)[k'], t') :=
        ⟨j, k', hj, hk, by simp only [g]; rw [ht'], hov⟩
      have hin := hTcl (g u) hgT _ hch
      apply Finset.mem_toList.2
      rw [Finset.mem_preimage]
      exact hin
    · right
      simp only [Subst.IsOverlap, not_and_or, not_lt] at hov
      rcases hov with h | h
      · left
        apply hNonPos _ mk1
        rw [realVal_sub, hw]
        have : lam * ℓ (σ.img u.1)[j] ≤ realVal cv β := by
          have := mul_le_mul_of_nonneg_left h hlam.le
          simp only [t'] at this; rwa [mul_div_cancel₀ _ hlam.ne'] at this
        linarith
      · right
        apply hNonPos _ mk2
        rw [realVal_add, hw]
        have : realVal cv β ≤ -(lam * ℓ (σ.img u.2.1)[k']) := by
          have := mul_le_mul_of_nonneg_left h hlam.le
          simp only [t'] at this; rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith
        linarith

theorem neverHalts_iff_conjecture : NeverHalts ↔ PisotConjectureTrap :=
  neverHalts_iff completeness

end PisotSpec

import Implementation.Substitutions.ParryDegreeOne
import Foundations.Substitutions.ParryEndpointCoincidence

/-!
# First-letter coincidence holds for every admitted relation

The first-letter map `a ↦ head (σ a)` of the Parry substitution `σ(a) = 0^{d_a}·succ(a)` is
`0` where `d_a > 0` and the successor where `d_a = 0`.  Along a run of zero digits the greedy
states are multiplied by `β` at every step, so a run cannot continue forever (the states are
bounded): every orbit reaches a positive digit, hence `0`; and `0` is fixed because the first
digit is positive.  So every two letters have the same iterated first letter.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Substitutions.ParryEndpoint Foundations.WordSubstitution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable (p : ParrySourceParam)

private abbrev dg (a : Fin p.scan.N) : ℕ := p.scan.digits.getD a.val 0

private theorem hwrap : ∀ m, p.scan.wrap = some m → m < p.scan.N := fun m h =>
  (p.canonicalOrbit.periodic m h).1

private theorem hfinite : p.scan.wrap = none → 0 < p.scan.digits.getD (p.scan.N - 1) 0 :=
  fun hw => p.canonicalOrbit.terminal_positive p.scan_pos hw

private theorem hnon (a : Fin p.scan.N) (hz : dg p a = 0) :
    parrySuccessor p.scan.N p.scan.wrap a ≠ none :=
  parry_nonempty_constraint _ _ _ (hwrap p) (hfinite p) a hz

theorem phead_eq (b : Fin p.scan.N) :
    phead p b = zeroRunHead (⟨0, p.scan_pos⟩ : Fin p.scan.N) (dg p)
      (parrySuccessor p.scan.N p.scan.wrap) b := by
  have himg := p.derived_images () () b
  have hhead := zeroRun_head (⟨0, p.scan_pos⟩ : Fin p.scan.N) (dg p)
    (parrySuccessor p.scan.N p.scan.wrap) (hnon p) b
  have : pσ p b = zeroRunSubstitution (⟨0, p.scan_pos⟩ : Fin p.scan.N) (dg p)
      (parrySuccessor p.scan.N p.scan.wrap) b := himg
  have hh : (pσ p b).head? = some (zeroRunHead (⟨0, p.scan_pos⟩ : Fin p.scan.N) (dg p)
      (parrySuccessor p.scan.N p.scan.wrap) b) := by rw [this]; exact hhead
  unfold phead
  have h2 := List.head?_eq_head (pσ_ne_nil p b)
  rw [h2] at hh
  exact Option.some.inj hh

private abbrev gh : Fin p.scan.N → Fin p.scan.N :=
  zeroRunHead (⟨0, p.scan_pos⟩ : Fin p.scan.N) (dg p) (parrySuccessor p.scan.N p.scan.wrap)

private theorem gh_pos (a : Fin p.scan.N) (h : 0 < dg p a) : gh p a = ⟨0, p.scan_pos⟩ := by
  unfold gh zeroRunHead
  rw [if_neg (Nat.pos_iff_ne_zero.1 h)]

private theorem d0_pos : 0 < dg p ⟨0, p.scan_pos⟩ := by
  have h := p.canonicalOrbit.greedyDigit 0 p.scan_pos
  have hs := p.canonicalOrbit.initial
  show 0 < p.scan.digits.getD 0 0
  rw [h, hs, mul_one]
  exact Nat.floor_pos.2 p.canonicalOrbit.beta_gt_one.le

private theorem gh_zero : gh p ⟨0, p.scan_pos⟩ = ⟨0, p.scan_pos⟩ := gh_pos p _ (d0_pos p)

/-- A run of zero digits multiplies the greedy state by `β` at each step. -/
private theorem state_step (a : Fin p.scan.N) (hz : dg p a = 0) :
    p.canonicalOrbit.state (gh p a).val = p.canonicalOrbit.beta * p.canonicalOrbit.state a.val := by
  set O := p.canonicalOrbit
  have hs : gh p a = (parrySuccessor p.scan.N p.scan.wrap a).getD ⟨0, p.scan_pos⟩ := by
    unfold gh zeroRunHead; rw [if_pos hz]
  have hstep := O.step a.val a.isLt
  have hz' : (p.scan.digits.getD a.val 0 : ℝ) = 0 := by
    have : p.scan.digits.getD a.val 0 = 0 := hz
    rw [this]; simp
  rw [hz', sub_zero] at hstep
  unfold parrySuccessor at hs
  by_cases hlt : a.val + 1 < p.scan.N
  · rw [dif_pos hlt] at hs
    rw [hs]
    simpa using hstep
  · rw [dif_neg hlt] at hs
    have haN : a.val + 1 = p.scan.N := by have := a.isLt; omega
    rcases Option.eq_none_or_eq_some p.scan.wrap with hw | ⟨m, hw⟩
    · exfalso
      have := hfinite p hw
      have h0 : a.val = p.scan.N - 1 := (Nat.eq_sub_of_add_eq haN)
      rw [← h0] at this
      have h1 : p.scan.digits.getD a.val 0 = 0 := hz
      rw [h1] at this
      exact absurd this (lt_irrefl 0)
    · rw [hw] at hs
      simp only at hs
      have hm := hwrap p m hw
      rw [dif_pos hm] at hs
      rw [hs]
      have hper := (O.periodic m hw).2
      have hN' : O.state p.scan.N = O.beta * O.state a.val := by
        have h := hstep
        rw [haN] at h
        exact h
      show O.state m = _
      rw [← hper]
      exact hN'

private theorem exists_pos_digit (a : Fin p.scan.N) : ∃ n, 0 < dg p ((gh p)^[n] a) := by
  by_contra hno
  push Not at hno
  have hz : ∀ n, dg p ((gh p)^[n] a) = 0 := fun n => Nat.le_zero.1 (hno n)
  set O := p.canonicalOrbit
  have hgrow : ∀ n, O.state ((gh p)^[n] a).val = O.beta ^ n * O.state a.val := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', state_step p _ (hz n), ih, pow_succ]; ring
  set Bd : ℝ := ∑ k ∈ Finset.range p.scan.N, O.state k with hBd
  have hbound : ∀ n, O.state ((gh p)^[n] a).val ≤ Bd := by
    intro n
    exact Finset.single_le_sum (f := O.state)
      (fun k hk => (O.positive k (Finset.mem_range.1 hk)).le)
      (Finset.mem_range.2 ((gh p)^[n] a).isLt)
  have hs0 : 0 < O.state a.val := O.positive a.val a.isLt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Bd / O.state a.val) O.beta_gt_one
  have := hbound n
  rw [hgrow n, div_lt_iff₀ hs0] at *
  linarith

theorem headCoincides (p : ParrySourceParam) : HeadCoincides p := by
  have hfix : ∀ k, (gh p)^[k] (⟨0, p.scan_pos⟩ : Fin p.scan.N) = ⟨0, p.scan_pos⟩ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, gh_zero, ih]
  have hreach : ∀ a : Fin p.scan.N, ∃ n, (gh p)^[n] a = ⟨0, p.scan_pos⟩ := by
    intro a
    obtain ⟨n, hn⟩ := exists_pos_digit p a
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', gh_pos p _ hn]
  have hall : ∀ a, (∃ n, (gh p)^[n] a = ⟨0, p.scan_pos⟩) →
      ∃ n, ∀ j ≥ n, (gh p)^[j] a = ⟨0, p.scan_pos⟩ := by
    intro a ⟨n, hn⟩
    refine ⟨n, fun j hj => ?_⟩
    have : j = (j - n) + n := by omega
    rw [this, Function.iterate_add_apply, hn, hfix]
  intro a a'
  obtain ⟨n1, h1⟩ := hall a (hreach a)
  obtain ⟨n2, h2⟩ := hall a' (hreach a')
  have hph : ∀ b, phead p b = gh p b := phead_eq p
  have hiter : ∀ k b, (phead p)^[k] b = (gh p)^[k] b := by
    intro k; induction k with
    | zero => intro b; rfl
    | succ k ih => intro b; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hph, ih]
  refine ⟨max n1 n2, ?_⟩
  rw [hiter, hiter, h1 _ (le_max_left _ _), h2 _ (le_max_right _ _)]

end

/-- **Property (F) alone gives multiplicity one**, for every admitted relation: the
first-letter coincidence needed for the zero seed is automatic (`headCoincides`). -/
theorem pmult_eq_one_of_propertyF (p : ParrySourceParam) (hF : PropertyF p) : pmult p = 1 :=
  pmult_eq_one p hF (headCoincides p)

/-- **Property (F) ⇒ a genuine tiling of the relative representation space** (MT's tiling
criterion, here with its multiple-tiling and exclusive-origin arguments proved). -/
theorem parry_tiling_of_propertyF (p : ParrySourceParam) (hF : PropertyF p) :
    (sourceMultipleTilingBlock p).multiplicity = 1 ∧
      (∀ x ∈ Foundations.RauzyTiling.offBoundary (sourceMultipleTilingBlock p).pieces
          (sourceMultipleTilingBlock p).translations,
        Foundations.RauzyTiling.tileCoverCount (sourceMultipleTilingBlock p).pieces
          (sourceMultipleTilingBlock p).translations x = 1) ∧
      ∀ q₁ ∈ (sourceMultipleTilingBlock p).translations,
        ∀ q₂ ∈ (sourceMultipleTilingBlock p).translations, q₁ ≠ q₂ →
          Disjoint (interior (Foundations.RauzyTiling.translatedTile
              ((sourceMultipleTilingBlock p).pieces q₁.2) q₁.1))
            (interior (Foundations.RauzyTiling.translatedTile
              ((sourceMultipleTilingBlock p).pieces q₂.2) q₂.1)) :=
  parry_tiling_of_certificate p hF (headCoincides p)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

import Foundations.Substitutions.Dynamics.SplitMahler

/-! # Extreme active points of split chains

Section `SplitActive` of the split slow-span development: active-endpoint alignment of slow
relations, carrying capacity, the column-stochastic contraction `P_t`, and Plücker exponent
pinning. -/

namespace PisotSpec.SplitSlow

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

section SplitActive
/-! ## Extreme persistent points, carrying capacity, the column-stochastic contraction, and
Plücker pinning

For `C₀ = chain up 0 - chain um 0` the coefficients of every inflation are `0, ±1`. In a slow
relation `g • infl¹ C₀ - h • C₀` the extreme copies of `g` and `h` are isolated, so they meet at
the persistent top and bottom of `C₀` (`TileChains.topP`, `TileChains.botP`):
`maxLen h - maxLen g = (β - 1) topP`, `minLen h - minLen g = (β - 1) botP`, and the extreme
coefficients agree in absolute value. Every copy below the top copy has no persistent tile near
the top, which is where the top copy has one. The `k`-step multipliers of a telescoped relation
carry at least `capConst · βᵏ` monomials at every persistent tile (`TileChains.capacity`). -/

open Matrix Subst Polynomial

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-! ### Weighted counts under shifts and pointwise comparison -/

theorem wt_mono {ω ω' : (Fin n → ℤ) → ℝ} (h : ∀ v, ω v ≤ ω' v) (f : Lau n) : wt ω f ≤ wt ω' f :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (abs_nonneg _)

theorem wt_le_of_abs {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) {f g : Lau n}
    (h : ∀ v, |(g.coeff v : ℝ)| ≤ |(f.coeff v : ℝ)|) : wt ω g ≤ wt ω f := by
  classical
  rw [wt_eq ω g (g.coeff.support ∪ f.coeff.support) Finset.subset_union_left,
    wt_eq ω f (g.coeff.support ∪ f.coeff.support) Finset.subset_union_right]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (pos v)

theorem wt_mon_mul_le {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (w : Fin n → ℤ) (f : Lau n) :
    wt ω (mon w * f) ≤ wt (fun u => ω (w + u)) f := by
  conv_lhs => rw [expand f, Finset.mul_sum]
  refine (wt_sum_le pos _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
  rw [mon, AddMonoidAlgebra.single_mul_single, one_mul, wt_single]

/-- **A unit monomial shifts the weight.** -/
theorem wt_mon_mul_eq {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (w : Fin n → ℤ) (f : Lau n) :
    wt ω (mon w * f) = wt (fun u => ω (w + u)) f := by
  refine le_antisymm (wt_mon_mul_le pos w f) ?_
  have h := wt_mon_mul_le (ω := fun u => ω (w + u)) (fun _ => pos _) (-w) (mon w * f)
  rw [← mul_assoc, mon_mul, neg_add_cancel, mon_zero, one_mul] at h
  simpa only [add_neg_cancel_left] using h

theorem coeff_mon_mul (w : Fin n → ℤ) (f : Lau n) (u : Fin n → ℤ) :
    (mon w * f).coeff u = f.coeff (-w + u) := by
  rw [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]

theorem wt_projLau_le (Dsp : SplitData sigma) (f : Lau n) :
    wt (fun _ => 1) (Dsp.projLau f) ≤ wt (fun _ => 1) f := by
  conv_lhs => rw [expand f]
  rw [map_sum]
  refine (wt_sum_le one_pos' _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
  rw [SplitData.projLau_single, wt_single]

theorem nrm_projChain_le (Dsp : SplitData sigma) (X : Fin n → Lau n) :
    nrm (Dsp.projChain X) ≤ nrm X :=
  Finset.sum_le_sum fun a _ => wt_projLau_le Dsp (X a)

theorem nrm_finsum_le {ι : Type*} (s : Finset ι) (X : ι → Fin n → Lau n) :
    nrm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, nrm (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm, wt_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nrm_add_le _ _).trans (add_le_add le_rfl ih)

theorem nrm_tile (b : Fin n) (D : Fin n → ℤ) : nrm (Pi.single b (mon D) : Fin n → Lau n) = 1 := by
  unfold nrm
  rw [Finset.sum_eq_single b (fun a _ hab => by rw [Pi.single_eq_of_ne hab, wt_zero])
    (fun h => absurd (Finset.mem_univ b) h), Pi.single_eq_same, mon, wt_single]
  simp

theorem nrm_chain_le (w : List (Fin n)) (D : Fin n → ℤ) : nrm (chain w D) ≤ w.length := by
  induction w generalizing D with
  | nil => simp [chain, nrm, wt_zero]
  | cons b u ih =>
    simp only [chain, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_tile]
    linarith [ih (D + Pi.single b 1)]

theorem len_cons' (b : Fin n) (u : List (Fin n)) : len ell (b :: u) = ell b + len ell u := by
  simp [len]

theorem len_nonneg' (lengths : sigma.LengthVec beta ell) (u : List (Fin n)) : 0 ≤ len ell u := by
  induction u with
  | nil => simp [len]
  | cons b u ih => rw [len_cons']; exact add_nonneg (lengths.1 b).le ih

/-- The number of letters is at most `(Σ 1/ℓ) · len`. -/
theorem length_le_len (lengths : sigma.LengthVec beta ell) (u : List (Fin n)) :
    (u.length : ℝ) ≤ (∑ a, (ell a)⁻¹) * len ell u := by
  induction u with
  | nil => simp [len]
  | cons b u ih =>
    rw [len_cons', List.length_cons, Nat.cast_add, Nat.cast_one, mul_add]
    have one : 1 ≤ (∑ a, (ell a)⁻¹) * ell b := by
      have hb := lengths.1 b
      have le : (ell b)⁻¹ ≤ ∑ a, (ell a)⁻¹ :=
        Finset.single_le_sum (f := fun a => (ell a)⁻¹) (fun a _ => (inv_pos.mpr (lengths.1 a)).le)
          (Finset.mem_univ b)
      calc (1 : ℝ) = (ell b)⁻¹ * ell b := (inv_mul_cancel₀ hb.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right le hb.le
    linarith

/-- **Inflation multiplies the tile count by at most `Σ_b |σᵏ(b)|`.** -/
theorem nrm_infl_le (sigma : Subst n) (k : ℕ) (Y : Fin n → Lau n) :
    nrm (infl sigma k Y) ≤ (∑ b, ((sigma.iter k b).length : ℝ)) * nrm Y := by
  unfold infl
  refine (nrm_finsum_le _ _).trans ?_
  unfold nrm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (nrm_smul_le _ _).trans ?_
  have w1 : wt (fun _ => 1) (mu sigma k (Y a)) ≤ wt (fun _ => 1) (Y a) :=
    (wt_mu_le sigma k (fun _ => 1) one_pos' (Y a)).trans (le_of_eq rfl)
  have c1 : nrm (chain (sigma.iter k a) 0) ≤ ∑ b, ((sigma.iter k b).length : ℝ) :=
    (nrm_chain_le _ _).trans (Finset.single_le_sum (f := fun b => ((sigma.iter k b).length : ℝ))
      (fun b _ => Nat.cast_nonneg _) (Finset.mem_univ a))
  have w0 := wt_nonneg one_pos' (Y a)
  calc wt (fun _ => 1) (mu sigma k (Y a)) * nrm (chain (sigma.iter k a) 0)
      ≤ wt (fun _ => 1) (Y a) * (∑ b, ((sigma.iter k b).length : ℝ)) :=
        mul_le_mul w1 c1 (nrm_nonneg _) w0
    _ = _ := mul_comm _ _

/-! ### Tails and windows -/


/-! ### Isolated extreme copies -/

/-- `v` is the `φ`-top of the support of `f`, every other exponent lying `δ` below. -/
def TopGap (phi : (Fin n → ℤ) → ℝ) (f : Lau n) (v : Fin n → ℤ) (δ : ℝ) : Prop :=
  f.coeff v ≠ 0 ∧ 0 < δ ∧ ∀ u, f.coeff u ≠ 0 → u ≠ v → phi u + δ ≤ phi v

theorem TopGap.le {phi : (Fin n → ℤ) → ℝ} {f : Lau n} {v : Fin n → ℤ} {δ : ℝ}
    (t : TopGap phi f v δ) {u : Fin n → ℤ} (hu : f.coeff u ≠ 0) : phi u ≤ phi v := by
  by_cases e : u = v
  · rw [e]
  · have := t.2.2 u hu e
    linarith [t.2.1]

/-- **A support with an injective `φ` has an isolated top.** -/
theorem exists_topGap {phi : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : f ≠ 0)
    (inj : ∀ u v, f.coeff u ≠ 0 → f.coeff v ≠ 0 → phi u = phi v → u = v) :
    ∃ v δ, TopGap phi f v δ ∧ phi v = topVal phi f hf := by
  classical
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hf
  have le (u : Fin n → ℤ) (hu : u ∈ f.coeff.support) : phi u ≤ phi v :=
    (le_topVal phi hf hu).trans ev.ge
  by_cases hne : (f.coeff.support.erase v).Nonempty
  · obtain ⟨u₀, hu₀, e₀⟩ := Finset.exists_mem_eq_sup' hne phi
    obtain ⟨hu₀v, hu₀s⟩ := Finset.mem_erase.mp hu₀
    have lt : phi u₀ < phi v := lt_of_le_of_ne (le u₀ hu₀s) fun e =>
      hu₀v (inj _ _ (Finsupp.mem_support_iff.mp hu₀s) (Finsupp.mem_support_iff.mp hv) e)
    refine ⟨v, phi v - phi u₀, ⟨Finsupp.mem_support_iff.mp hv, by linarith, fun u hu huv => ?_⟩, ev⟩
    have := Finset.le_sup' phi (Finset.mem_erase.mpr ⟨huv, Finsupp.mem_support_iff.mpr hu⟩)
    rw [e₀] at this
    linarith
  · refine ⟨v, 1, ⟨Finsupp.mem_support_iff.mp hv, one_pos, fun u hu huv => ?_⟩, ev⟩
    exact absurd ⟨u, Finset.mem_erase.mpr ⟨huv, Finsupp.mem_support_iff.mpr hu⟩⟩ hne

/-! ### The Perron-projected inflations of the ghost cycle -/

theorem SplitData.obs_proj (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (Dsp : SplitData sigma)
    (u : Fin n → ℤ) : observedLength ell (Dsp.P *ᵥ u) = observedLength ell u := by
  have g : (sigma.mat^n) *ᵥ (u - Dsp.P *ᵥ u) = 0 := by
    have e : u - Dsp.P *ᵥ u = (1 - Dsp.P) *ᵥ u := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [e, Matrix.mulVec_mulVec, Dsp.ghost, Matrix.zero_mulVec]
  have l := length_pow lengths n (u - Dsp.P *ᵥ u)
  rw [g, obs_zero, obsLen_sub] at l
  have : observedLength ell u - observedLength ell (Dsp.P *ᵥ u) = 0 :=
    (mul_eq_zero.mp l.symm).resolve_left (pow_ne_zero _ hb.ne')
  linarith

theorem SplitData.projLau_coeff_ne (Dsp : SplitData sigma) {f : Lau n} {v : Fin n → ℤ}
    (h : (Dsp.projLau f).coeff v ≠ 0) : ∃ u, f.coeff u ≠ 0 ∧ Dsp.P *ᵥ u = v := by
  classical
  rw [Dsp.projLau_coeff] at h
  obtain ⟨u, hu, e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  exact ⟨u, Finsupp.mem_support_iff.mp hu, e⟩

theorem chain_coeff_nonneg (w : List (Fin n)) (D : Fin n → ℤ) (a : Fin n) (v : Fin n → ℤ) :
    0 ≤ (chain w D a).coeff v := by
  induction w generalizing D with
  | nil => simp [chain]
  | cons b u ih =>
    simp only [chain, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine add_nonneg ?_ (ih _)
    by_cases hab : a = b
    · subst hab
      rw [Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
    · rw [Pi.single_eq_of_ne hab]; simp

/-- **Positions of a chain** lie in `[ℓ D, ℓ D + len w]`. -/
theorem chain_pos (lengths : sigma.LengthVec beta ell) (w : List (Fin n)) (D : Fin n → ℤ) (a : Fin n)
    (v : Fin n → ℤ) (h : (chain w D a).coeff v ≠ 0) :
    observedLength ell D ≤ observedLength ell v ∧
      observedLength ell v ≤ observedLength ell D + len ell w := by
  induction w generalizing D with
  | nil => simp [chain] at h
  | cons b u ih =>
    have lb := lengths.1 b
    have hu := len_nonneg' lengths u
    simp only [chain, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    rw [len_cons']
    by_cases h2 : (chain u (D + Pi.single b 1) a).coeff v = 0
    · rw [h2, add_zero] at h
      by_cases hab : a = b
      · subst hab
        rw [Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
        split_ifs at h with hv
        · subst hv; constructor <;> linarith
        · exact absurd rfl h
      · rw [Pi.single_eq_of_ne hab] at h; simp at h
    · obtain ⟨l1, l2⟩ := ih _ h2
      rw [obsLen_add, length_single] at l1 l2
      constructor <;> linarith

/-- **Projected chains have coefficients `0` or `1`**: distinct starts have distinct lengths. -/
theorem SplitData.proj_chain_coeff (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (Dsp : SplitData sigma) (w : List (Fin n)) (D : Fin n → ℤ) (a : Fin n) (v : Fin n → ℤ) :
    (Dsp.projLau (chain w D a)).coeff v = 0 ∨ (Dsp.projLau (chain w D a)).coeff v = 1 := by
  induction w generalizing D with
  | nil => left; simp [chain]
  | cons b u ih =>
    simp only [chain, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have first : (Dsp.projLau ((Pi.single b (mon D) : Fin n → Lau n) a)).coeff v =
        if a = b ∧ Dsp.P *ᵥ D = v then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        rw [Pi.single_eq_same, Dsp.projLau_mon, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        simp
      · rw [Pi.single_eq_of_ne hab, map_zero]; simp [hab]
    rw [first]
    split_ifs with hc
    · obtain ⟨hab, hPD⟩ := hc
      right
      have z : (Dsp.projLau (chain u (D + Pi.single b 1) a)).coeff v = 0 := by
        by_contra hne
        obtain ⟨u', hu', e⟩ := Dsp.projLau_coeff_ne hne
        have l := (chain_pos lengths u _ a u' hu').1
        rw [obsLen_add, length_single] at l
        have e1 : observedLength ell v = observedLength ell u' := by rw [← e, Dsp.obs_proj lengths hb]
        have e2 : observedLength ell v = observedLength ell D := by rw [← hPD, Dsp.obs_proj lengths hb]
        linarith [lengths.1 b]
      rw [z, add_zero]
    · rw [zero_add]; exact ih _


open Classical in
/-- The `φ`-top exponent of `f` (constructive singleton sum whenever the `φ`-maximum is unique,
zero `Classical.choose`). -/
noncomputable def topPt (phi : (Fin n → ℤ) → ℝ) (f : Lau n) (hf : f ≠ 0) : Fin n → ℤ :=
  ∑ v ∈ f.coeff.support.filter (fun v => phi v = topVal phi f hf), v

/-- The coefficient at the `φ`-top. -/
noncomputable def topCoeff (phi : (Fin n → ℤ) → ℝ) (f : Lau n) (hf : f ≠ 0) : ℤ :=
  f.coeff (topPt phi f hf)

/-- **The leading coefficient** (at the largest exponent length). -/
noncomputable def lcLen (ell : Fin n → ℝ) (f : Lau n) (hf : f ≠ 0) : ℤ :=
  topCoeff (observedLength ell) f hf

/-- **The trailing coefficient** (at the smallest exponent length). -/
noncomputable def tcLen (ell : Fin n → ℝ) (f : Lau n) (hf : f ≠ 0) : ℤ :=
  topCoeff (fun v => - observedLength ell v) f hf

theorem topVal_eq_of_gap {phi : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : f ≠ 0) {v : Fin n → ℤ} {δ : ℝ}
    (t : TopGap phi f v δ) : topVal phi f hf = phi v :=
  le_antisymm (Finset.sup'_le _ _ fun _ hu => t.le (Finsupp.mem_support_iff.mp hu))
    (le_topVal phi hf (Finsupp.mem_support_iff.mpr t.1))

theorem topPt_eq_of_gap {phi : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : f ≠ 0) {v : Fin n → ℤ} {δ : ℝ}
    (t : TopGap phi f v δ) : topPt phi f hf = v := by
  have htop : topVal phi f hf = phi v := topVal_eq_of_gap hf t
  have hfilt : f.coeff.support.filter (fun u => phi u = topVal phi f hf) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton, htop]
    constructor
    · rintro ⟨hu, eu⟩
      by_contra hne
      have h1 := t.2.2 u (Finsupp.mem_support_iff.mp hu) hne
      linarith [t.2.1]
    · rintro rfl
      exact ⟨Finsupp.mem_support_iff.mpr t.1, rfl⟩
  simp [topPt, hfilt]

theorem topPt_eq_of_inj {phi : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : f ≠ 0)
    (inj : ∀ u v, f.coeff u ≠ 0 → f.coeff v ≠ 0 → phi u = phi v → u = v) {v : Fin n → ℤ}
    (hv : f.coeff v ≠ 0) (e : phi v = topVal phi f hf) : topPt phi f hf = v := by
  have hfilt : f.coeff.support.filter (fun u => phi u = topVal phi f hf) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, eu⟩
      exact inj u v (Finsupp.mem_support_iff.mp hu) hv (eu.trans e.symm)
    · rintro rfl
      exact ⟨Finsupp.mem_support_iff.mpr hv, e⟩
  simp [topPt, hfilt]

theorem topPt_spec_of_inj {phi : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : f ≠ 0)
    (inj : ∀ u v, f.coeff u ≠ 0 → f.coeff v ≠ 0 → phi u = phi v → u = v) :
    topPt phi f hf ∈ f.coeff.support ∧ phi (topPt phi f hf) = topVal phi f hf := by
  obtain ⟨v, hv, ev⟩ := exists_topVal phi hf
  rw [topPt_eq_of_inj hf inj (Finsupp.mem_support_iff.mp hv) ev]
  exact ⟨hv, ev⟩

theorem SplitData.ell_inj_supp (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) :
    ∀ u v, f.coeff u ≠ 0 → f.coeff v ≠ 0 → observedLength ell u = observedLength ell v → u = v :=
  fun u v hu hv e => Dsp.ell_inj_on_proj hb nil lengths (Dsp.projLau_support (by rw [ff]; exact hu))
    (Dsp.projLau_support (by rw [ff]; exact hv)) e

theorem SplitData.negell_inj_supp (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {f : Lau n} (ff : Dsp.projLau f = f) :
    ∀ u v, f.coeff u ≠ 0 → f.coeff v ≠ 0 → - observedLength ell u = - observedLength ell v → u = v :=
  fun u v hu hv e => Dsp.ell_inj_supp hb nil lengths ff u v hu hv (neg_inj.mp e)

theorem ell_add_hom (ell : Fin n → ℝ) : ∀ u v : Fin n → ℤ,
    observedLength ell (u + v) = observedLength ell u + observedLength ell v := obsLen_add ell

theorem negell_add_hom (ell : Fin n → ℝ) : ∀ u v : Fin n → ℤ,
    - observedLength ell (u + v) = - observedLength ell u + - observedLength ell v := fun u v => by
  rw [obsLen_add]; ring

theorem ell_pow_hom (lengths : sigma.LengthVec beta ell) :
    ∀ m u, observedLength ell ((sigma.mat^m) *ᵥ u) = beta^m * observedLength ell u :=
  fun m u => length_pow lengths m u

theorem negell_pow_hom (lengths : sigma.LengthVec beta ell) :
    ∀ m u, - observedLength ell ((sigma.mat^m) *ᵥ u) = beta^m * - observedLength ell u :=
  fun m u => by rw [length_pow lengths m u]; ring
/-- Chain coefficients are at most `1`: two letters of one word never share a start. -/
theorem chain_coeff_le_one (lengths : sigma.LengthVec beta ell) (w : List (Fin n)) (D : Fin n → ℤ)
    (a : Fin n) (v : Fin n → ℤ) : (chain w D a).coeff v ≤ 1 := by
  induction w generalizing D with
  | nil => simp [chain]
  | cons b u ih =>
    simp only [chain, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases first : a = b ∧ v = D
    · obtain ⟨hab, hv⟩ := first
      have z : (chain u (D + Pi.single b 1) a).coeff v = 0 := by
        by_contra ne
        have := (chain_pos lengths u _ a v ne).1
        rw [obsLen_add, length_single, hv] at this
        linarith [lengths.1 b]
      rw [z, add_zero, hab, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_pos hv.symm]
    · have z : ((Pi.single b (mon D) : Fin n → Lau n) a).coeff v = 0 := by
        by_cases hab : a = b
        · rw [hab, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            if_neg (fun e => first ⟨hab, e.symm⟩)]
        · rw [Pi.single_eq_of_ne hab]; simp
      rw [z, zero_add]
      exact ih _

/-- Every inflation of `chain up 0 - chain um 0` has coefficients `0, ±1`. -/
theorem unit_chain_sub (lengths : sigma.LengthVec beta ell) (up um : List (Fin n)) :
    ∀ m T, |coef (infl sigma m (chain up 0 - chain um 0)) T| ≤ 1 := fun m T => by
  rw [infl_sub, infl_chain, infl_chain, Matrix.mulVec_zero, sub_eq_add_neg, coef_add, coef_neg]
  unfold coef
  have a₁ := chain_coeff_nonneg (up.flatMap (sigma.iter m)) 0 T.1 T.2
  have a₂ := chain_coeff_le_one lengths (up.flatMap (sigma.iter m)) 0 T.1 T.2
  have b₁ := chain_coeff_nonneg (um.flatMap (sigma.iter m)) 0 T.1 T.2
  have b₂ := chain_coeff_le_one lengths (um.flatMap (sigma.iter m)) 0 T.1 T.2
  rw [abs_le]; constructor <;> linarith

/-- The hypotheses of the extreme-point theorems for a slow relation `g • infl¹ C₀ - h • C₀`. -/
structure ActiveSetup (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (Dsp : SplitData sigma)
    (up um : List (Fin n)) (g h : Lau n) : Prop where
  expands : 1 < beta
  nil : GhostsDie sigma ell
  lengths : sigma.LengthVec beta ell
  notSlow : ¬ Slow sigma ell (chain up 0 - chain um 0)
  fg : Dsp.projLau g = g
  fh : Dsp.projLau h = h
  slow : Slow sigma ell (g • infl sigma 1 (chain up 0 - chain um 0) - h • (chain up 0 - chain um 0))

/-- **Top alignment**: the top copies of `g` and `h` meet at the persistent top of `C₀`. -/
theorem ActiveSetup.top_max {Dsp : SplitData sigma} {up um : List (Fin n)} {g h : Lau n}
    (A : ActiveSetup sigma beta ell Dsp up um g h) (hg : g ≠ 0) (hh : h ≠ 0) :
    maxLen ell h hh - maxLen ell g hg = (beta - 1) * topP sigma beta ell (chain up 0 - chain um 0) ∧
      |lcLen ell h hh| = |lcLen ell g hg| := by
  have b0 : 0 < beta := zero_lt_one.trans A.expands
  obtain ⟨vg, δg, tg, eg⟩ := exists_topGap hg (Dsp.ell_inj_supp b0 A.nil A.lengths A.fg)
  obtain ⟨vh, δh, th, eh⟩ := exists_topGap hh (Dsp.ell_inj_supp b0 A.nil A.lengths A.fh)
  obtain ⟨al, co⟩ := top_align A.lengths A.expands A.notSlow (unit_chain_sub A.lengths up um)
    tg.1 tg.2.1 tg.2.2 th.1 th.2.1 th.2.2 A.slow
  rw [maxLen_eq, maxLen_eq, ← eg, ← eh]
  refine ⟨al, ?_⟩
  unfold lcLen topCoeff
  rw [topPt_eq_of_gap hg tg, topPt_eq_of_gap hh th]
  exact co

/-- **Bottom alignment**: the bottom copies of `g` and `h` meet at the persistent bottom of `C₀`. -/
theorem ActiveSetup.top_min {Dsp : SplitData sigma} {up um : List (Fin n)} {g h : Lau n}
    (A : ActiveSetup sigma beta ell Dsp up um g h) (hg : g ≠ 0) (hh : h ≠ 0) :
    minLen ell h hh - minLen ell g hg = (beta - 1) * botP sigma beta ell (chain up 0 - chain um 0) ∧
      |tcLen ell h hh| = |tcLen ell g hg| := by
  have b0 : 0 < beta := zero_lt_one.trans A.expands
  obtain ⟨vg, δg, tg, eg⟩ := exists_topGap hg (Dsp.negell_inj_supp b0 A.nil A.lengths A.fg)
  obtain ⟨vh, δh, th, eh⟩ := exists_topGap hh (Dsp.negell_inj_supp b0 A.nil A.lengths A.fh)
  obtain ⟨al, co⟩ := bot_align A.lengths A.expands A.notSlow (unit_chain_sub A.lengths up um)
    tg.1 tg.2.1 (fun u hu ne => by have := tg.2.2 u hu ne; linarith)
    th.1 th.2.1 (fun u hu ne => by have := th.2.2 u hu ne; linarith) A.slow
  rw [minLen_eq, minLen_eq, ← eg, ← eh]
  refine ⟨by linarith, ?_⟩
  unfold tcLen topCoeff
  rw [topPt_eq_of_gap hg tg, topPt_eq_of_gap hh th]
  exact co


/-! ### The telescoped `d = 2` form -/

theorem SplitData.topCoeff_mul (Dsp : SplitData sigma) {phi : (Fin n → ℤ) → ℝ}
    (hadd : ∀ u v, phi (u + v) = phi u + phi v)
    (hinj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → phi u = phi v → u = v)
    {A B : Lau n} (fA : Dsp.projLau A = A) (fB : Dsp.projLau B = B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A * B ≠ 0) :
    topCoeff phi (A * B) hAB = topCoeff phi A hA * topCoeff phi B hB := by
  classical
  have suppA (w : Fin n → ℤ) (hw : A.coeff w ≠ 0) : Dsp.P *ᵥ w = w := Dsp.projLau_support (by rw [fA]; exact hw)
  have suppB (w : Fin n → ℤ) (hw : B.coeff w ≠ 0) : Dsp.P *ᵥ w = w := Dsp.projLau_support (by rw [fB]; exact hw)
  have sA := topPt_spec_of_inj hA (fun u v hu hv e => hinj u v (suppA u hu) (suppA v hv) e)
  have sB := topPt_spec_of_inj hB (fun u v hu hv e => hinj u v (suppB u hu) (suppB v hv) e)
  set a := topPt phi A hA
  set b := topPt phi B hB
  have uniq : UniqueAdd A.coeff.support B.coeff.support a b := by
    intro a' b' ha' hb' e
    have la := le_topVal phi hA ha'
    have lb := le_topVal phi hB hb'
    have s := congrArg phi e
    rw [hadd, hadd] at s
    have ea : phi a = topVal phi A hA := sA.2
    have eb : phi b = topVal phi B hB := sB.2
    have e1 : phi a' = phi a := by linarith
    have e2 : phi b' = phi b := by linarith
    exact ⟨hinj _ _ (suppA _ (Finsupp.mem_support_iff.mp ha')) (suppA _ (Finsupp.mem_support_iff.mp sA.1)) e1,
      hinj _ _ (suppB _ (Finsupp.mem_support_iff.mp hb')) (suppB _ (Finsupp.mem_support_iff.mp sB.1)) e2⟩
  have c := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd uniq
  have ne : (A * B).coeff (a + b) ≠ 0 := by
    rw [c]; exact mul_ne_zero (Finsupp.mem_support_iff.mp sA.1) (Finsupp.mem_support_iff.mp sB.1)
  have top : phi (a + b) = topVal phi (A * B) hAB := by
    rw [Dsp.topVal_mul hadd hinj fA fB hA hB hAB, hadd]
    exact congrArg₂ (· + ·) sA.2 sB.2
  unfold topCoeff
  rw [topPt_eq_of_inj hAB (fun u v hu hv e => hinj u v
    (Dsp.projLau_support (A := A * B) (by rw [Dsp.projLau_mul, fA, fB]; exact hu))
    (Dsp.projLau_support (A := A * B) (by rw [Dsp.projLau_mul, fA, fB]; exact hv)) e) ne top]
  exact c

theorem SplitData.topCoeff_mu_one (Dsp : SplitData sigma) (hb : 0 < beta) {phi : (Fin n → ℤ) → ℝ}
    (hM : ∀ v, Dsp.P *ᵥ v = v → phi ((sigma.mat^1) *ᵥ v) = beta * phi v)
    (hinj : ∀ u v, Dsp.P *ᵥ u = u → Dsp.P *ᵥ v = v → phi u = phi v → u = v)
    {A : Lau n} (fA : Dsp.projLau A = A) (hA : A ≠ 0) (h1 : mu sigma 1 A ≠ 0) :
    topCoeff phi (mu sigma 1 A) h1 = topCoeff phi A hA := by
  have b0 : 0 < beta := hb
  have injM := Dsp.mapMat_inj (sigma.mat^1) b0 hM hinj
  have sA := topPt_spec_of_inj hA (fun u v hu hv e =>
    hinj u v (Dsp.projLau_support (by rw [fA]; exact hu)) (Dsp.projLau_support (by rw [fA]; exact hv)) e)
  have fa : Dsp.P *ᵥ topPt phi A hA = topPt phi A hA :=
    Dsp.projLau_support (by rw [fA]; exact Finsupp.mem_support_iff.mp sA.1)
  have c : (mu sigma 1 A).coeff ((sigma.mat^1) *ᵥ topPt phi A hA) = A.coeff (topPt phi A hA) :=
    Dsp.mapMat_coeff (sigma.mat^1) injM fA fa
  have ne : (mu sigma 1 A).coeff ((sigma.mat^1) *ᵥ topPt phi A hA) ≠ 0 := by
    rw [c]; exact Finsupp.mem_support_iff.mp sA.1
  have top : phi ((sigma.mat^1) *ᵥ topPt phi A hA) = topVal phi (mu sigma 1 A) h1 := by
    have t : topVal phi (mu sigma 1 A) h1 = beta * topVal phi A hA :=
      Dsp.topVal_mapMat (sigma.mat^1) b0 hM hinj fA hA h1
    rw [t, hM _ fa]
    exact congrArg (beta * ·) sA.2
  unfold topCoeff
  rw [topPt_eq_of_inj h1 (fun u v hu hv e => hinj u v
    (Dsp.projLau_support (A := mu sigma 1 A) (by rw [Dsp.projLau_fix_mu fA]; exact hu))
    (Dsp.projLau_support (A := mu sigma 1 A) (by rw [Dsp.projLau_fix_mu fA]; exact hv)) e) ne top]
  exact c

/-- **The telescoped form `g = μ₁ B`, `h = B r₀`**: the extreme coefficients of `r₀` are units
and its exponent width is `(β - 1)((width B) + (topP - botP))`. -/
theorem SplitData.telescoped_extremes (expands : 1 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {up um : List (Fin n)}
    (notSlow : ¬ Slow sigma ell (chain up 0 - chain um 0))
    {B r₀ : Lau n} (fB : Dsp.projLau B = B) (fr : Dsp.projLau r₀ = r₀) (hB : B ≠ 0) (hr : r₀ ≠ 0)
    (slow : Slow sigma ell (mu sigma 1 B • infl sigma 1 (chain up 0 - chain um 0) -
      (B * r₀) • (chain up 0 - chain um 0))) :
    |lcLen ell r₀ hr| = 1 ∧ |tcLen ell r₀ hr| = 1 ∧
      maxLen ell r₀ hr - minLen ell r₀ hr = (beta - 1) * ((maxLen ell B hB - minLen ell B hB) +
        (topP sigma beta ell (chain up 0 - chain um 0) - botP sigma beta ell (chain up 0 - chain um 0))) := by
  have b0 : 0 < beta := (zero_lt_one.trans expands)
  have hg : mu sigma 1 B ≠ 0 := Dsp.mu_one_ne_zero (zero_lt_one.trans expands) nil lengths fB hB
  have hh : B * r₀ ≠ 0 := mul_ne_zero hB hr
  have fh : Dsp.projLau (B * r₀) = B * r₀ := by rw [Dsp.projLau_mul, fB, fr]
  have A : ActiveSetup sigma beta ell Dsp up um (mu sigma 1 B) (B * r₀) :=
    ⟨expands, nil, lengths, notSlow, Dsp.projLau_fix_mu fB 1, fh, slow⟩
  obtain ⟨mx, lc⟩ := A.top_max hg hh
  obtain ⟨mn, tc⟩ := A.top_min hg hh
  have injL (u v : Fin n → ℤ) (hu : Dsp.P *ᵥ u = u) (hv : Dsp.P *ᵥ v = v)
      (e : observedLength ell u = observedLength ell v) : u = v := Dsp.ell_inj_on_proj (zero_lt_one.trans expands) nil lengths hu hv e
  have injN (u v : Fin n → ℤ) (hu : Dsp.P *ᵥ u = u) (hv : Dsp.P *ᵥ v = v)
      (e : - observedLength ell u = - observedLength ell v) : u = v := injL u v hu hv (neg_inj.mp e)
  have hML (v : Fin n → ℤ) (_ : Dsp.P *ᵥ v = v) :
      observedLength ell ((sigma.mat^1) *ᵥ v) = beta * observedLength ell v := by
    rw [length_pow lengths 1 v, pow_one]
  have hMN (v : Fin n → ℤ) (_ : Dsp.P *ᵥ v = v) :
      - observedLength ell ((sigma.mat^1) *ᵥ v) = beta * - observedLength ell v := by
    rw [length_pow lengths 1 v, pow_one]; ring
  have lcB : lcLen ell (mu sigma 1 B) hg = lcLen ell B hB :=
    Dsp.topCoeff_mu_one b0 hML injL fB hB hg
  have tcB : tcLen ell (mu sigma 1 B) hg = tcLen ell B hB :=
    Dsp.topCoeff_mu_one b0 hMN injN fB hB hg
  have lcBr : lcLen ell (B * r₀) hh = lcLen ell B hB * lcLen ell r₀ hr :=
    Dsp.topCoeff_mul (ell_add_hom ell) injL fB fr hB hr hh
  have tcBr : tcLen ell (B * r₀) hh = tcLen ell B hB * tcLen ell r₀ hr :=
    Dsp.topCoeff_mul (negell_add_hom ell) injN fB fr hB hr hh
  have lB0 : lcLen ell B hB ≠ 0 :=
    Finsupp.mem_support_iff.mp (topPt_spec_of_inj hB (Dsp.ell_inj_supp b0 nil lengths fB)).1
  have tB0 : tcLen ell B hB ≠ 0 :=
    Finsupp.mem_support_iff.mp (topPt_spec_of_inj hB (Dsp.negell_inj_supp b0 nil lengths fB)).1
  refine ⟨?_, ?_, ?_⟩
  · rw [lcBr, lcB, abs_mul] at lc
    exact (mul_right_eq_self₀.mp lc).resolve_right (abs_ne_zero.mpr lB0)
  · rw [tcBr, tcB, abs_mul] at tc
    exact (mul_right_eq_self₀.mp tc).resolve_right (abs_ne_zero.mpr tB0)
  · rw [Dsp.maxLen_mul (zero_lt_one.trans expands) nil lengths fB fr hB hr hh, Dsp.maxLen_mu (zero_lt_one.trans expands) nil lengths fB hB hg] at mx
    rw [Dsp.minLen_mul (zero_lt_one.trans expands) nil lengths fB fr hB hr hh, Dsp.minLen_mu (zero_lt_one.trans expands) nil lengths fB hB hg] at mn
    linarith

theorem wt_one_lau : wt (fun _ => 1) (1 : Lau n) = 1 := by
  rw [AddMonoidAlgebra.one_def, wt_single]; simp

theorem wt_muProd_le (sigma : Subst n) (r : Lau n) (k : ℕ) :
    wt (fun _ => 1) (muProd sigma r k) ≤ (wt (fun _ => 1) r)^k := by
  induction k with
  | zero => rw [muProd, Finset.range_zero, Finset.prod_empty, wt_one_lau, pow_zero]
  | succ k ih =>
    rw [muProd_succ, pow_succ]
    refine (wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _).trans ?_
    have h1 : wt (fun _ => 1) (mu sigma k r) ≤ wt (fun _ => 1) r :=
      (wt_mu_le sigma k (fun _ => 1) one_pos' r).trans (le_of_eq rfl)
    exact mul_le_mul ih h1 (wt_nonneg one_pos' _) (pow_nonneg (wt_nonneg one_pos' _) _)

/-- Capacity growth `c βᵏ ≤ W ρᵏ` for all `k ≥ 1` forces `β ≤ ρ`. -/
theorem le_of_capacity {c W ρ : ℝ} (c0 : 0 < c) (hb : 0 < beta) (hρ : 0 ≤ ρ)
    (h : ∀ k ≥ 1, c * beta^k ≤ W * ρ^k) : beta ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have r0 : 0 ≤ ρ / beta := div_nonneg hρ hb.le
  have r1 : ρ / beta < 1 := (div_lt_one hb).mpr hlt
  have W0 : 0 ≤ W := by
    by_contra hW
    push Not at hW
    have := h 1 le_rfl
    rw [pow_one, pow_one] at this
    exact lt_irrefl (0:ℝ) (by linear_combination this + mul_pos c0 hb + mul_le_mul_of_nonneg_right hW.le hρ)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 (by linarith : (0:ℝ) < W + 1)) r1
  have hk1 := h (k + 1) (by omega)
  have e : W * ρ^(k+1) = beta^(k+1) * (W * (ρ / beta)^(k+1)) := by
    rw [div_pow]; field_simp
  rw [e] at hk1
  have hc : c ≤ W * (ρ / beta)^(k+1) := by
    have p := pow_pos hb (k+1)
    exact le_of_mul_le_mul_left (by linear_combination hk1) p
  have q1 : (ρ / beta)^(k+1) ≤ (ρ / beta)^k := pow_le_pow_of_le_one r0 r1.le (Nat.le_succ k)
  have q2 : W * (ρ / beta)^(k+1) ≤ W * (c / (W + 1)) := mul_le_mul_of_nonneg_left (q1.trans hk.le) W0
  have q3 : W * (c / (W + 1)) < c := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    linear_combination c0
  linarith

theorem nrm_sub_le_add (X Y : Fin n → Lau n) : nrm (X - Y) ≤ nrm X + nrm Y := by
  rw [sub_eq_add_neg]
  exact (nrm_add_le X (-Y)).trans (le_of_eq (by rw [nrm_neg]))

/-- The `k`-step telescoping identity of a slow relation `μ₁ B • infl¹ C₀ - (B r₀) • C₀`. -/
theorem step_identity (sigma : Subst n) (C₀ : Fin n → Lau n) (B r₀ : Lau n) (k : ℕ) :
    mu sigma (k+1) B • infl sigma (k+1) C₀ - (B * muProd sigma r₀ (k+1)) • C₀ =
      infl sigma k (mu sigma 1 B • infl sigma 1 C₀ - (B * r₀) • C₀) +
        mu sigma k r₀ • (mu sigma k B • infl sigma k C₀ - (B * muProd sigma r₀ k) • C₀) := by
  rw [infl_sub, infl_smul, infl_smul, infl_comp, mu_comp, muProd_succ, map_mul, Nat.add_comm 1 k]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The `k`-step slow relations** `μₖ B • inflᵏ C₀ - (B Rₖ) • C₀`. -/
theorem slow_steps (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n} {B r₀ : Lau n}
    (slow : Slow sigma ell (mu sigma 1 B • infl sigma 1 C₀ - (B * r₀) • C₀)) (k : ℕ) :
    Slow sigma ell (mu sigma k B • infl sigma k C₀ - (B * muProd sigma r₀ k) • C₀) := by
  induction k with
  | zero =>
    rw [mu_zero_level, infl_zero_level, muProd, Finset.range_zero, Finset.prod_empty, mul_one, sub_self]
    exact slow_zero
  | succ k ih =>
    rw [step_identity]
    exact (slow.inflate k).add lengths hb.le (ih.smul lengths hb.le _)

/-- **Carrying capacity**: in the telescoped form the `k`-step multipliers `B Rₖ`,
`Rₖ = Π_{j<k} μⱼ r₀`, carry at least `capConst C₀ k₀ W₀ · βᵏ` of weight at every persistent tile `W₀`
of `B • C₀`; hence `β ≤ |r₀|₁`. -/
theorem SplitData.carrying_capacity (hb : 0 < beta) (nil : GhostsDie sigma ell)
    (lengths : sigma.LengthVec beta ell) (Dsp : SplitData sigma) {C₀ : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell C₀) {B r₀ : Lau n} (fB : Dsp.projLau B = B) (hB : B ≠ 0)
    (slow : Slow sigma ell (mu sigma 1 B • infl sigma 1 C₀ - (B * r₀) • C₀)) :
    (∀ (k₀ : ℕ) (W₀ : Tile n), Persistent sigma ell (B • C₀) k₀ W₀ → ∀ k,
      capConst beta ell C₀ k₀ W₀ * beta^k ≤ wt (fun _ => 1) (B * muProd sigma r₀ k)) ∧
      beta ≤ wt (fun _ => 1) r₀ := by
  have notBC : ¬ Slow sigma ell (B • C₀) := fun s =>
    notSlow (Slow.of_smul lengths hb (K := n) nil (Dsp.mu_ne_zero_of_projLau hb nil lengths fB hB) s)
  have hc : ∀ (k₀ : ℕ) (W₀ : Tile n), Persistent sigma ell (B • C₀) k₀ W₀ → ∀ k,
      capConst beta ell C₀ k₀ W₀ * beta^k ≤ wt (fun _ => 1) (B * muProd sigma r₀ k) :=
    fun _ _ p₀ k => capacity_wt lengths hb p₀ k _ (slow_steps lengths hb slow k)
  refine ⟨hc, ?_⟩
  obtain ⟨k₀, W₀, p₀⟩ := not_slow_iff.mp notBC
  refine le_of_capacity (capConst_pos lengths hb C₀ k₀ W₀) hb (wt_nonneg one_pos' r₀)
    (W := wt (fun _ => 1) B) fun k _ => ?_
  exact (hc k₀ W₀ p₀ k).trans ((wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _).trans
    (mul_le_mul_of_nonneg_left (wt_muProd_le sigma r₀ k) (wt_nonneg one_pos' B)))

/-! ### The column-stochastic contraction -/

/-- The Laurent substitution matrix: `subLau a b` records the starts of `a` in `σ(b)`. -/
noncomputable def subLau (sigma : Subst n) : Matrix (Fin n) (Fin n) (Lau n) :=
  fun a b => chain (sigma.iter 1 b) 0 a

/-- **`A_σ(t)`**: the Laurent substitution matrix at `mon v ↦ exp (t ℓ(v))`. -/
noncomputable def subMatT (sigma : Subst n) (ell : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => SlowSpan.ev (fun v => Real.exp (t * observedLength ell v)) (subLau sigma a b)

/-- `D_t a = |exp (t ℓ_a) - 1|`. -/
noncomputable def dT (ell : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := fun a => |Real.exp (t * ell a) - 1|

/-- **`P_t a b = D_t a · A_σ(t) a b / D_{βt} b`**. -/
noncomputable def contrT (sigma : Subst n) (ell : Fin n → ℝ) (beta t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => dT ell t a * subMatT sigma ell t a b / dT ell (beta * t) b

theorem ev_nonneg' {h : (Fin n → ℤ) → ℝ} {f : Lau n} (hf : ∀ v, 0 ≤ f.coeff v) (hh : ∀ v, 0 ≤ h v) :
    0 ≤ SlowSpan.ev h f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (by exact_mod_cast hf v) (hh v)

theorem ev_const_mul (h : (Fin n → ℤ) → ℝ) (c : ℝ) (f : Lau n) :
    SlowSpan.ev (fun v => c * h v) f = c * SlowSpan.ev h f := by
  unfold SlowSpan.ev
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem subMatT_nonneg (sigma : Subst n) (ell : Fin n → ℝ) (t : ℝ) (a b : Fin n) :
    0 ≤ subMatT sigma ell t a b :=
  ev_nonneg' (fun v => chain_coeff_nonneg _ _ _ v) fun _ => (Real.exp_pos _).le

/-- **The boundary column identity**: `Σ_a (e^{tℓ_a} - 1) A_σ(t) a b = e^{βtℓ_b} - 1`, the
evaluation of `bd ∘ infl¹ = μ₁ ∘ bd` on the tile `b`. -/
theorem subMatT_col (lengths : sigma.LengthVec beta ell) (t : ℝ) (b : Fin n) :
    ∑ a, (Real.exp (t * ell a) - 1) * subMatT sigma ell t a b = Real.exp (beta * t * ell b) - 1 := by
  have hbd := ev_bd (fun v => Real.exp (t * observedLength ell v)) (chain (sigma.iter 1 b) 0)
  rw [bd_chain, ev_sub, ev_mon, ev_mon, zero_add, obs_zero, mul_zero, Real.exp_zero,
    ← len_ab, sigma.len_iter lengths 1 b, pow_one] at hbd
  have term (a : Fin n) : SlowSpan.ev (fun v => Real.exp (t * observedLength ell (Pi.single a 1 + v)) -
      Real.exp (t * observedLength ell v)) (chain (sigma.iter 1 b) 0 a) =
      (Real.exp (t * ell a) - 1) * subMatT sigma ell t a b := by
    have e : (fun v => Real.exp (t * observedLength ell (Pi.single a 1 + v)) -
        Real.exp (t * observedLength ell v)) =
        fun v => (Real.exp (t * ell a) - 1) * Real.exp (t * observedLength ell v) := by
      funext v
      rw [obsLen_add, length_single, mul_add, Real.exp_add]; ring
    rw [e, ev_const_mul]
    rfl
  simp only [term] at hbd
  rw [← hbd]
  congr 2
  ring

theorem dT_sign {t : ℝ} (ht : t ≠ 0) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ x : ℝ, 0 < x → |Real.exp (t * x) - 1| = s * (Real.exp (t * x) - 1) := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have : Real.exp (t * x) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hx)
    rw [abs_of_neg (by linarith)]; ring
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    have : 1 < Real.exp (t * x) := Real.one_lt_exp_iff.mpr (mul_pos hp hx)
    rw [abs_of_pos (by linarith)]; ring

theorem dT_pos (lengths : sigma.LengthVec beta ell) {t : ℝ} (ht : t ≠ 0) (a : Fin n) : 0 < dT ell t a := by
  unfold dT
  refine abs_pos.mpr fun h => ?_
  have := Real.exp_eq_one_iff (t * ell a) |>.mp (by linarith)
  exact mul_ne_zero ht (lengths.1 a).ne' this

/-- **`P_t` is nonnegative.** -/
theorem contrT_nonneg (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {t : ℝ} (ht : t ≠ 0)
    (a b : Fin n) : 0 ≤ contrT sigma ell beta t a b :=
  div_nonneg (mul_nonneg (abs_nonneg _) (subMatT_nonneg sigma ell t a b))
    (dT_pos lengths (mul_ne_zero hb.ne' ht) b).le

/-- **`P_t` is column-stochastic.** -/
theorem contrT_col (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {t : ℝ} (ht : t ≠ 0) (b : Fin n) :
    ∑ a, contrT sigma ell beta t a b = 1 := by
  obtain ⟨s, hs, hsx⟩ := dT_sign ht
  have hD := dT_pos lengths (mul_ne_zero hb.ne' ht) b
  unfold contrT
  rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
  have e1 : ∑ a, dT ell t a * subMatT sigma ell t a b =
      s * ∑ a, (Real.exp (t * ell a) - 1) * subMatT sigma ell t a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by unfold dT; rw [hsx _ (lengths.1 a)]; ring
  rw [e1, subMatT_col lengths t b]
  unfold dT
  rw [show beta * t * ell b = t * (beta * ell b) by ring, hsx _ (mul_pos hb (lengths.1 b))]

/-- **`P_t` contracts the `ℓ¹` norm.** -/
theorem contrT_contract (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {t : ℝ} (ht : t ≠ 0)
    (w : Fin n → ℝ) : ∑ a, |(contrT sigma ell beta t *ᵥ w) a| ≤ ∑ b, |w b| := by
  calc ∑ a, |(contrT sigma ell beta t *ᵥ w) a|
      ≤ ∑ a, ∑ b, contrT sigma ell beta t a b * |w b| := by
        refine Finset.sum_le_sum fun a _ => ?_
        unfold Matrix.mulVec dotProduct
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (contrT_nonneg lengths hb ht a b)]
    _ = ∑ b, (∑ a, contrT sigma ell beta t a b) * |w b| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    _ = ∑ b, |w b| := Finset.sum_congr rfl fun b _ => by rw [contrT_col lengths hb ht b, one_mul]

/-- **The eigenvalue bound**: `A_σ(t) S(βt) = s S(t)` gives
`|s| Σ |D_t S(t)| ≤ Σ |D_{βt} S(βt)|`. -/
theorem contrT_eigen (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {t : ℝ} (ht : t ≠ 0)
    (S : ℝ → Fin n → ℝ) (s : ℝ) (hS : subMatT sigma ell t *ᵥ S (beta * t) = s • S t) :
    |s| * (∑ a, |dT ell t a * S t a|) ≤ ∑ b, |dT ell (beta * t) b * S (beta * t) b| := by
  have hw : contrT sigma ell beta t *ᵥ (fun b => dT ell (beta * t) b * S (beta * t) b) =
      fun a => dT ell t a * (s * S t a) := by
    funext a
    have e := congrFun hS a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold contrT
    have := (dT_pos lengths (mul_ne_zero hb.ne' ht) b).ne'
    field_simp
  have c := contrT_contract lengths hb ht (fun b => dT ell (beta * t) b * S (beta * t) b)
  rw [hw] at c
  refine le_trans (le_of_eq ?_) c
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← abs_mul]; ring_nf

/-! ### Plücker exponent pinning -/

/-- **All-degree Plücker exponent pinning**: `(-1)^d q(0) β^{(d-2)-m} ∈ ℤ` with `m ≤ d - 1`
forces `m = d - 2` and the integer to be `(-1)^d q(0)`. -/
theorem pisot_plucker_pin {q : ℤ[X]} (hP : IsPisotPoly q beta) (h0 : q.coeff 0 ≠ 0)
    (hdeg : 2 ≤ q.natDegree) {d : ℕ} (hd : d = q.natDegree) {m : ℕ} (_hm : m ≤ d - 1) {z : ℤ}
    (hz : ((-1 : ℝ)^d * (q.coeff 0 : ℝ)) * beta ^ ((d - 2 : ℤ) - (m : ℤ)) = (z : ℝ)) :
    m = d - 2 ∧ z = (-1)^d * q.coeff 0 := by
  have b0 : 0 < beta := zero_lt_one.trans hP.2.1
  have irr := pisot_pow_irrational hP h0 hdeg
  have d2 : 2 ≤ d := hd ▸ hdeg
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (-1)^d * q.coeff 0 := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  have cR : ((-1 : ℝ)^d * (q.coeff 0 : ℝ)) = (c : ℝ) := by rw [hc]; push_cast; ring
  rw [cR] at hz
  rw [← hc]
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = (d - 2 : ℤ) - (m : ℤ) := ⟨_, rfl⟩
  rw [← he] at hz
  rcases lt_trichotomy e 0 with hneg | hzero | hpos
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -e := ⟨(-e).toNat, Int.toNat_of_nonneg (by omega)⟩
    have k1 : 1 ≤ k := by omega
    rw [show e = -(k : ℤ) by omega, _root_.zpow_neg, zpow_natCast] at hz
    have bk : 0 < beta^k := pow_pos b0 k
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, mul_eq_zero] at hz
      rcases hz with h | h
      · exact c0 (by exact_mod_cast h)
      · exact (inv_ne_zero bk.ne') h
    apply irr k k1 ((c : ℚ) / z)
    push_cast
    rw [eq_div_iff (by exact_mod_cast hz0), ← hz]
    field_simp
  · refine ⟨by omega, ?_⟩
    rw [hzero, zpow_zero, mul_one] at hz
    exact_mod_cast hz.symm
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = e := ⟨e.toNat, Int.toNat_of_nonneg hpos.le⟩
    rw [← hk, zpow_natCast] at hz
    apply irr k (by omega) ((z : ℚ) / c)
    push_cast
    rw [eq_div_iff (by exact_mod_cast c0), ← hz]
    ring

end SplitActive

end PisotSpec.SplitSlow

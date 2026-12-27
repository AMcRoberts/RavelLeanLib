import Foundations.Substitutions.Dynamics.SplitSlow

/-! # Chain speed: the slow moment span

Comparable row differences of the largest family are exactly slow, and their moments span
everything except length on `M^n(ℤ^n)`.

* `unmatched_drop`: in `K` levels the unmatched length drops to at most `β^K - ℓ_min / ∑ ℓ`
  times itself, exactly.
* `Slow.of_block_drop`: a chain dominated by such a mass is slow; the contradiction depth is the
  closed form `decayDepth`.
* `slow_comp_uniform`: comparable row differences are slow.
* `slow_length_multiple`, `slow_only_length` (with the actual constant `c = φ(Mⁿ eₐ) / (βⁿ ℓₐ)`),
  `slow_only_length_sub`, `Slow.projChain_iff`. -/

namespace PisotSpec.ChainSpeed

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary
open TileChains SlowSpan UnmatchedDecay RecurrentLoops LongLoops NoRealTrap SplitSlow
open BigOperators

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem nrm_nonneg (X : Fin n → Lau n) : 0 ≤ nrm X :=
  Finset.sum_nonneg fun a _ => wt_nonneg one_pos' (X a)

/-! ## Exact slowness of comparable rows -/

/-- The unmatched length of `L₁` against `L₂` at level `k`. -/
noncomputable def unmatchedMass (sigma : Subst n) (ell : Fin n → ℝ) (L₁ L₂ : Finset (Tile n))
    (k : ℕ) : ℝ :=
  ∑ A ∈ D sigma k L₁ \ D sigma k L₂, ell A.1

/-- The shortest tile length. -/
noncomputable def shortLen [Nonempty (Fin n)] (ell : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ell

theorem unmatchedMass_nonneg (lengths : sigma.LengthVec beta ell) (L₁ L₂ : Finset (Tile n))
    (k : ℕ) : 0 ≤ unmatchedMass sigma ell L₁ L₂ k :=
  Finset.sum_nonneg fun A _ => (lengths.1 A.1).le

/-- **Exact block drop of the unmatched length.** If every unmatched tile of `L₁` has, `K` levels
down, a descendant matched in `L₂`, then in `K` levels the unmatched length drops to at most
`β^K - ℓ_min / ∑ ℓ` times itself. -/
theorem unmatched_drop [Nonempty (Fin n)] (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    (K : ℕ) (L₁ L₂ : Finset (Tile n))
    (soon : ∀ k T, T ∈ D sigma k L₁ → T ∉ D sigma k L₂ →
      ∃ A, Below sigma K T A ∧ A ∈ D sigma (k + K) L₂) (m : ℕ) :
    unmatchedMass sigma ell L₁ L₂ (m + K) ≤
      (beta ^ K - shortLen ell / ∑ a, ell a) * unmatchedMass sigma ell L₁ L₂ m := by
  classical
  have hb := zero_lt_one.trans expands
  have pos := lengths.1
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  have least (a : Fin n) : shortLen ell ≤ ell a := Finset.inf'_le _ (Finset.mem_univ a)
  have roof0 : 0 < roof := Finset.sum_pos (fun a _ => pos a) Finset.univ_nonempty
  have μ0 : 0 ≤ shortLen ell := (Finset.le_inf'_iff _ _).mpr fun a _ => (pos a).le
  let δ := shortLen ell / roof
  let N : ℕ → Finset (Tile n) := fun k => D sigma k L₁ \ D sigma k L₂
  have parent (m j : ℕ) (A : Tile n) (hA : A ∈ N (m + j)) : ∃ T ∈ N m, A ∈ desc sigma j T := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨Q, hQ, q⟩ := mem_D.mp h₁
    obtain ⟨T, t₁, t₂⟩ := below_split lengths hb q
    refine ⟨T, Finset.mem_sdiff.mpr ⟨mem_D.mpr ⟨Q, hQ, t₁⟩, fun h => h₂ ?_⟩, (mem_desc _ _ _).mpr t₂⟩
    obtain ⟨Q', hQ', q'⟩ := mem_D.mp h
    exact mem_D.mpr ⟨Q', hQ', below_trans q' t₂⟩
  choose! A hA₁ hA₂ using fun T (hT : T ∈ N m) =>
    soon m T (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hT).2
  have sub : N (m + K) ⊆ (N m).biUnion fun T => (desc sigma K T).erase (A T) := fun B hB => by
    obtain ⟨T, hT, h⟩ := parent m K B hB
    refine Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_erase.mpr ⟨?_, h⟩⟩
    rintro rfl; exact (Finset.mem_sdiff.mp hB).2 (hA₂ T hT)
  calc unmatchedMass sigma ell L₁ L₂ (m + K)
      ≤ ∑ B ∈ (N m).biUnion fun T => (desc sigma K T).erase (A T), ell B.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun B _ _ => (pos B.1).le
    _ ≤ ∑ T ∈ N m, ∑ B ∈ (desc sigma K T).erase (A T), ell B.1 :=
        sum_biUnion_le _ _ _ fun B => (pos B.1).le
    _ ≤ ∑ T ∈ N m, (beta ^ K - δ) * ell T.1 := by
        refine Finset.sum_le_sum fun T hT => ?_
        have e := Finset.add_sum_erase (desc sigma K T) (fun B => ell B.1)
          ((mem_desc _ _ _).mpr (hA₁ T hT))
        rw [desc_len lengths] at e
        have l := least (A T).1
        have r : δ * ell T.1 ≤ shortLen ell := by
          simp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ roof0]
          exact mul_le_mul_of_nonneg_left (cap _) μ0
        linarith
    _ = (beta ^ K - shortLen ell / ∑ a, ell a) * unmatchedMass sigma ell L₁ L₂ m := by
        rw [← Finset.mul_sum]; rfl

/-- **Exact slowness from a block drop.** A chain whose norm is dominated by a mass that drops to
at most `β^K - δ` times itself in `K` levels is slow: a persistent tile `W₀` at level `k₀` would
give `μ ℓ(W₀) ≤ 3 (∑ ℓ) t^i u(k₀)` with `t = max (β^K - δ) 0 / β^K < 1`, false at the closed-form
depth `i = decayDepth t (2 · 3 (∑ ℓ) u(k₀) / (μ ℓ(W₀)))`. -/
theorem Slow.of_block_drop (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {X : Fin n → Lau n} (K : ℕ) {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (u : ℕ → ℝ)
    (u0 : ∀ m, 0 ≤ u m) (drop : ∀ m, u (m + K) ≤ (beta ^ K - δ) * u m)
    (dom : ∀ k, μ * nrm (infl sigma k X) ≤ u k) : Slow sigma ell X := by
  by_contra ns
  obtain ⟨k₀, W₀, p₀⟩ := not_slow_iff.mp ns
  have w0 := lengths.1 W₀.1
  let Λ := 3 * (∑ c, ell c)
  have Λ0 : 0 ≤ Λ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => (lengths.1 c).le)
  have pK := pow_pos hb K
  let q := max (beta ^ K - δ) 0
  have q0 : 0 ≤ q := le_max_right _ _
  have qlt : q < beta ^ K := max_lt (by linarith) pK
  have iter (i : ℕ) : u (k₀ + i * K) ≤ q ^ i * u k₀ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := drop (k₀ + i * K)
      rw [show k₀ + i * K + K = k₀ + (i + 1) * K by ring] at d
      calc u (k₀ + (i + 1) * K) ≤ (beta ^ K - δ) * u (k₀ + i * K) := d
        _ ≤ q * u (k₀ + i * K) := mul_le_mul_of_nonneg_right (le_max_left _ _) (u0 _)
        _ ≤ q * (q ^ i * u k₀) := mul_le_mul_of_nonneg_left ih q0
        _ = q ^ (i + 1) * u k₀ := by ring
  let t := q / beta ^ K
  have t0 : 0 ≤ t := div_nonneg q0 pK.le
  have t1 : t < 1 := (div_lt_one pK).mpr qlt
  let R := 2 * Λ * u k₀ / (μ * ell W₀.1)
  let i := decayDepth t R
  have small : t ^ i * R ≤ 1 := pow_mul_le_one (R := R) t0 t1 (m := i) le_rfl
  have lower := p₀.nrm_lower lengths hb (i * K)
  have up : μ * (beta ^ (i * K) * ell W₀.1) ≤ Λ * (q ^ i * u k₀) := by
    calc μ * (beta ^ (i * K) * ell W₀.1)
        ≤ μ * (Λ * nrm (infl sigma (k₀ + i * K) X)) := mul_le_mul_of_nonneg_left lower hμ.le
      _ = Λ * (μ * nrm (infl sigma (k₀ + i * K) X)) := by ring
      _ ≤ Λ * u (k₀ + i * K) := mul_le_mul_of_nonneg_left (dom _) Λ0
      _ ≤ Λ * (q ^ i * u k₀) := mul_le_mul_of_nonneg_left (iter i) Λ0
  have eb : beta ^ (i * K) = (beta ^ K) ^ i := by rw [mul_comm, pow_mul]
  have e : q ^ i = t ^ i * (beta ^ K) ^ i := by rw [← mul_pow, div_mul_cancel₀ _ pK.ne']
  have bK := pow_pos pK i
  have core : μ * ell W₀.1 ≤ Λ * t ^ i * u k₀ := by
    rw [eb, e] at up
    have h : (beta ^ K) ^ i * (μ * ell W₀.1) ≤ (beta ^ K) ^ i * (Λ * t ^ i * u k₀) := by
      calc (beta ^ K) ^ i * (μ * ell W₀.1) = μ * ((beta ^ K) ^ i * ell W₀.1) := by ring
        _ ≤ Λ * (t ^ i * (beta ^ K) ^ i * u k₀) := up
        _ = (beta ^ K) ^ i * (Λ * t ^ i * u k₀) := by ring
    exact le_of_mul_le_mul_left h bK
  have mw := mul_pos hμ w0
  have half : t ^ i * (2 * Λ * u k₀) ≤ μ * ell W₀.1 := by
    have h := small
    simp only [R] at h
    rwa [mul_div_assoc', div_le_one mw] at h
  exact lt_irrefl (0:ℝ) (by linear_combination 2 * core + half + mw)

/-- **Comparable row differences are exactly slow**, for the depth `K` of `uniform_depth`. -/
theorem slow_comp_uniform (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family sigma beta ell (fun a b => a = b) lo hi S)
    (largest : ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card)
    (U : Finset (Tile n)) (M : ℕ) (w₁ w₂ : Fin n → ℤ) {L₁ L₂ : Finset (Tile n)}
    (c₁ : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂) (c₂ : Comp sigma beta ell lo hi S M w₂ w₁ L₂ L₁)
    (f₁ : ∀ k T₂ C, Row sigma (M + k) S ((sigma.mat ^ k) *ᵥ w₁ - (sigma.mat ^ k) *ᵥ w₂) T₂ →
      Row sigma (M + k) S 0 C → lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C →
      shift (-T₂.2) C ∈ U)
    (f₂ : ∀ k T₂ C, Row sigma (M + k) S ((sigma.mat ^ k) *ᵥ w₂ - (sigma.mat ^ k) *ᵥ w₁) T₂ →
      Row sigma (M + k) S 0 C → lft ell C ≤ lft ell T₂ → lft ell T₂ < rgt ell C →
      shift (-T₂.2) C ∈ U) :
    Slow sigma ell (chi L₁ - chi L₂) := by
  classical
  have hb := zero_lt_one.trans expands
  rcases isEmpty_or_nonempty (Fin n) with e | ne
  · exact fun k Q => (IsEmpty.false Q.1).elim
  obtain ⟨K, hK⟩ := uniform_depth sigma U
  have img (w₁ w₂) (L₁ L₂ : Finset (Tile n)) (c : Comp sigma beta ell lo hi S M w₁ w₂ L₁ L₂)
      (k : ℕ) : infl sigma k (chi L₁) = chi (D sigma k L₁) := by
    unfold chi D
    rw [infl_sum, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun Q _ => infl_tl lengths k Q
    · intro Q hQ C hC ne
      rw [Function.onFun, Finset.disjoint_left]
      intro A a b
      exact clash lengths hb F (c.row Q hQ) (c.row C hC) ne ((mem_desc _ _ _).mp a)
        ((mem_desc _ _ _).mp b) (c.low Q hQ) (c.high Q hQ)
  have d₁ := unmatched_drop lengths expands K L₁ L₂ (match_soon lengths expands F largest hK c₁ f₁)
  have d₂ := unmatched_drop lengths expands K L₂ L₁ (match_soon lengths expands F largest hK c₂ f₂)
  have pos := lengths.1
  have μ0 : 0 < shortLen ell := (Finset.lt_inf'_iff _).mpr fun a _ => pos a
  have δ0 : 0 < shortLen ell / ∑ a, ell a :=
    div_pos μ0 (Finset.sum_pos (fun a _ => pos a) Finset.univ_nonempty)
  have cnt (L L' : Finset (Tile n)) (k : ℕ) :
      ((D sigma k L \ D sigma k L').card : ℝ) * shortLen ell ≤ unmatchedMass sigma ell L L' k := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun A _ => Finset.inf'_le _ (Finset.mem_univ _)
  refine Slow.of_block_drop lengths hb K δ0 μ0
    (fun k => unmatchedMass sigma ell L₁ L₂ k + unmatchedMass sigma ell L₂ L₁ k)
    (fun m => add_nonneg (unmatchedMass_nonneg lengths _ _ m) (unmatchedMass_nonneg lengths _ _ m))
    (fun m => by linarith [d₁ m, d₂ m]) (fun k => ?_)
  have e : chi (D sigma k L₁) - chi (D sigma k L₂) =
      chi (D sigma k L₁ \ D sigma k L₂) + -chi (D sigma k L₂ \ D sigma k L₁) := by
    unfold chi
    have a := Finset.sum_sdiff (f := tl)
      (Finset.inter_subset_left : D sigma k L₁ ∩ D sigma k L₂ ⊆ D sigma k L₁)
    have b := Finset.sum_sdiff (f := tl)
      (Finset.inter_subset_right : D sigma k L₁ ∩ D sigma k L₂ ⊆ D sigma k L₂)
    rw [Finset.sdiff_inter_self_left] at a
    rw [Finset.sdiff_inter_self_right] at b
    rw [← a, ← b]; abel
  rw [infl_sub, img _ _ _ _ c₁, img _ _ _ _ c₂, e]
  have t := nrm_add_le (chi (D sigma k L₁ \ D sigma k L₂)) (-chi (D sigma k L₂ \ D sigma k L₁))
  rw [nrm_neg] at t
  have a := nrm_chi_le (D sigma k L₁ \ D sigma k L₂)
  have b := nrm_chi_le (D sigma k L₂ \ D sigma k L₁)
  have c := cnt L₁ L₂ k
  have d := cnt L₂ L₁ k
  calc shortLen ell * nrm (chi (D sigma k L₁ \ D sigma k L₂) + -chi (D sigma k L₂ \ D sigma k L₁))
      ≤ shortLen ell * (((D sigma k L₁ \ D sigma k L₂).card : ℝ) +
          (D sigma k L₂ \ D sigma k L₁).card) :=
        mul_le_mul_of_nonneg_left (t.trans (add_le_add a b)) μ0.le
    _ ≤ _ := by linarith

/-- **The slow moments span all but length**: for every Pisot substitution (`χ = Xᵏ q`, all `n`,
all `k`, all `q(0) ≠ 0`), a functional `φ` killing the moments of the slow closed chains agrees with a
multiple of `ell` on `M^n(ℤ^n)`. The multiple is computed in `slow_only_length`. -/
theorem slow_length_multiple (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) :
    ∀ φ : Fin n → ℝ,
      (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, ∀ D, observedLength (φ - c • ell) ((sigma.mat ^ n) *ᵥ D) = 0 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨letter⟩⟩
  · exact fun φ _ => ⟨0, fun D => by simp [observedLength]⟩
  obtain ⟨I, fI, H, Bc, Bc0, cutB, decay, fin, _, _⟩ := contracted_data sigma letter pisot lengths
  obtain ⟨J, fJ, H₁, θ, θ0, θ1, shrink, split⟩ := full_split sigma letter pisot lengths
  let B₁ := cutRadius sigma H₁ θ
  obtain ⟨⟨B₁0, hB₁⟩, contract₁⟩ := contraction_data sigma H₁ θ θ0 θ1 shrink
  obtain ⟨lo, hi, S, F, some, largest⟩ := largest_family letter pisot lengths
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (4 * (1 + Bc))).toFinset
  have hcomp := slow_comp_uniform lengths expands F largest U
  intro φ kill
  choose c W ψ W0 hψ rep using fun a : Fin n => split (Pi.single a 1)
  have coord (a : Fin n) (E : Fin n → ℤ) : (E a : ℝ) = c a * observedLength ell E + ψ a E := by
    rw [← rep a E]; congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne; simp [ne]
    · simp
  let c₀ := ∑ a, φ a * c a
  let φ' : Fin n → ℝ := φ - c₀ • ell
  let Wt := ∑ a, |φ a| * W a
  have Wt0 : 0 ≤ Wt := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (W0 a)
  have small (E : Fin n → ℤ) : |observedLength φ' E| ≤ Wt * ‖H₁ E‖ := by
    have e : observedLength φ' E = ∑ a, φ a * ψ a E := by
      have h₁ : observedLength φ' E = ∑ a, φ a * (E a : ℝ) - c₀ * observedLength ell E := by
        simp only [observedLength, φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      rw [h₁]
      simp only [coord _ E, mul_add, Finset.sum_add_distrib, c₀, Finset.sum_mul]
      have : ∑ a, φ a * (c a * observedLength ell E) = ∑ a, φ a * c a * observedLength ell E :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Wt, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hψ a E) (abs_nonneg _)
  have kill' (X : Fin n → Lau n) (h₁ : bd X = 0) (h₂ : Slow sigma ell X) :
      ∑ a, φ' a * moment ell X a = 0 := by
    have e : ∑ a, φ' a * moment ell X a = ∑ a, φ a * moment ell X a - c₀ * ∑ a, ell a * moment ell X a := by
      simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, kill X h₁ h₂, moment_len ell h₁, mul_zero, sub_zero]
  obtain ⟨M₁, rows₁⟩ := row_bound S H₁ B₁ (fun m r i => by simpa using hB₁ 0 m r i) (fun N => ⟨_, fun _ hm => contract_le_one sigma H₁ θ0 θ1 contract₁ N hm⟩)
  obtain ⟨v, v0, Hv, loops⟩ := loops_exist lengths expands H Bc cutB decay fin F some cap roof0 M₁
  have zshift : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
  have vanish (i : ℕ) : observedLength φ' ((sigma.mat ^ i) *ᵥ v) = 0 := by
    by_contra ne
    have p0 := abs_pos.mpr ne
    let φi : Fin n → ℝ := fun a => observedLength φ' ((sigma.mat ^ i) *ᵥ Pi.single a 1)
    have hφi (E : Fin n → ℤ) : observedLength φi E = observedLength φ' ((sigma.mat ^ i) *ᵥ E) := obs_expand φ' _ E
    let b : ℝ := Wt * (1 + B₁)
    have b0 : 0 ≤ b := mul_nonneg Wt0 (by linarith)
    let q : ℝ := (2 * (b * (observedLength ell v + roof)) + 1) / |observedLength φ' ((sigma.mat ^ i) *ᵥ v)|
    have qe : |observedLength φ' ((sigma.mat ^ i) *ᵥ v)| * q = 2 * (b * (observedLength ell v + roof)) + 1 := by
      dsimp only [q]; field_simp
    obtain ⟨M, a₀, a₁, hM, rowH, far, low, high, A₀, A₁⟩ := loops (roof + q + observedLength ell v)
    have q0 : 0 < q := div_pos (by have := mul_nonneg b0 (add_nonneg v0.le roof0.le); linarith) p0
    have le : a₀ ≤ a₁ := by linarith
    have gap : a₀ + observedLength ell v ≤ a₁ := by linarith
    set X := loop sigma ell M S v a₀ a₁ with hX
    have closed : bd X = 0 := loop_closed lengths expands F cap roof0.le le v0.le low high A₀ A₁
    have rowShift (m : ℕ) (w : Fin n → ℤ) (T : Tile n) : Row sigma m S w T ↔ Row sigma m S 0 (shift w T) := by
      unfold Row; simp only [zshift]
    have zobs := obs_zero ell (n := n)
    have agree₀ : ∀ C, lft ell C ≤ a₀ → a₀ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₀ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
    have agree₁ : ∀ C, lft ell C ≤ a₁ → a₁ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₁ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
    have fine (w : Fin n → ℤ) (hw : ∀ k, ‖H ((sigma.mat ^ k) *ᵥ w)‖ ≤ 2 * (1 + Bc)) (k : ℕ) (T₂ C : Tile n)
        (r : Row sigma (M + k) S ((sigma.mat ^ k) *ᵥ w) T₂) (rC : Row sigma (M + k) S 0 C)
        (h₁ : lft ell C ≤ lft ell T₂) (h₂ : lft ell T₂ < rgt ell C) : shift (-T₂.2) C ∈ U := by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr ⟨?_, ?_⟩⟩
      · simp only [shift]; rw [← sub_eq_add_neg, length_sub]
        have h₂' : lft ell T₂ < lft ell C + ell C.1 := h₂
        unfold lft at h₁ h₂'; rw [abs_le]; constructor <;> linarith [cap C.1]
      · simp only [shift]; rw [← sub_eq_add_neg, map_sub]
        have n₁ := rowH k C rC
        have n₂ := rowH k _ ((rowShift _ _ _).mp r)
        simp only [shift, map_add] at n₂
        have n₃ := hw k
        have n₄ : ‖H T₂.2‖ ≤ (1 + Bc) + 2 * (1 + Bc) := by
          have := norm_sub_le (H T₂.2 + H ((sigma.mat ^ k) *ᵥ w)) (H ((sigma.mat ^ k) *ᵥ w))
          rw [add_sub_cancel_right] at this; linarith
        linarith [norm_sub_le (H C.2) (H T₂.2)]
    have Hneg : ∀ k, ‖H ((sigma.mat ^ k) *ᵥ (-v))‖ ≤ 2 * (1 + Bc) := fun k => by
      rw [Matrix.mulVec_neg, map_neg, norm_neg]; exact Hv k
    have hsp : Slow sigma ell X := by
      rw [hX]; unfold loop
      refine hcomp M 0 v ?_ ?_ ?_ ?_
      · exact copy_comp cap (by rw [zobs]; linarith) (by rw [zobs]; linarith) (by linarith) high agree₀ agree₁
      · exact copy_comp cap (by linarith) high (by rw [zobs]; linarith) (by rw [zobs]; linarith)
          (fun C h₁ h₂ => (agree₀ C h₁ h₂).symm) (fun C h₁ h₂ => (agree₁ C h₁ h₂).symm)
      · intro k T₂ C r rC h₁ h₂
        refine fine (-v) Hneg k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, zero_sub] at r; rw [Matrix.mulVec_neg]; exact r
      · intro k T₂ C r rC h₁ h₂
        refine fine v Hv k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, sub_zero] at r; exact r
    have zero : ∑ a, φi a * moment ell X a = 0 := by
      have h := kill' (infl sigma i X) (by rw [bd_infl, closed, map_zero]) (hsp.inflate i)
      rw [moment_infl lengths i closed φ'] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_pos hb i).ne'
    have area := loop_area lengths expands F cap roof0.le le v0.le gap low high A₀ A₁ φi (b := b)
      (by
        intro Q hQ
        rw [hφi]
        refine (small _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ Wt0
        obtain ⟨P, hP, p⟩ := hQ
        obtain ⟨y, hy⟩ := first_below lengths hb i Q
        rw [zshift] at p
        exact rows₁ (M + i) (hM.trans (Nat.le_add_right _ _)) (y, (sigma.mat ^ i) *ᵥ Q.2)
          ⟨P, hP, by rw [zshift]; exact below_trans p hy⟩)
      zero
    rw [hφi] at area
    have card : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr some
    have long : q ≤ a₁ - a₀ - roof := by linarith
    have up := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left long (show (0 : ℝ) ≤ S.card by linarith)) p0.le
    have e : |observedLength φ' ((sigma.mat ^ i) *ᵥ v)| * (S.card * q) =
        S.card * (2 * (b * (observedLength ell v + roof)) + 1) := by rw [← qe]; ring
    rw [e] at up
    exact absurd (by linear_combination up + area + card : (1:ℝ) ≤ 0) (not_le.mpr one_pos)
  exact ⟨c₀, orbit_kills_perron pisot lengths _ v v0 vanish⟩

/-- Slow chains and their Perron projections are slow together. -/
theorem Slow.projChain_iff (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (D : SplitData sigma)
    (X : Fin n → Lau n) : Slow sigma ell (D.projChain X) ↔ Slow sigma ell X :=
  ⟨fun s => Slow.of_infl lengths hb n (by rw [← D.infl_projChain X]; exact s.inflate n),
   fun s => Slow.of_infl lengths hb n (by rw [D.infl_projChain X]; exact s.inflate n)⟩

theorem observedLength_sub_smul (φ ψ : Fin n → ℝ) (c : ℝ) (v : Fin n → ℤ) :
    observedLength (φ - c • ψ) v = observedLength φ v - c * observedLength ψ v := by
  simp only [observedLength, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- **Exact only-length, with the actual constant.** A functional `φ` killing the moments of every
slow closed chain is, on `Mⁿ(ℤⁿ)`, the length functional scaled by `φ(Mⁿ e_a) / (βⁿ ℓ_a)`, for
every letter `a`. -/
theorem slow_only_length (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) (a : Fin n)
    (D : Fin n → ℤ) :
    observedLength φ ((sigma.mat ^ n) *ᵥ D) =
      observedLength φ ((sigma.mat ^ n) *ᵥ Pi.single a 1) / (beta ^ n * ell a) *
        observedLength ell ((sigma.mat ^ n) *ᵥ D) := by
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨c, hc⟩ := slow_length_multiple pisot lengths φ kill
  have split (v : Fin n → ℤ) := observedLength_sub_smul φ ell c v
  have ha := hc (Pi.single a 1)
  rw [split, length_pow lengths, sub_eq_zero] at ha
  have obs : observedLength ell (Pi.single a 1) = ell a := by
    simp [observedLength, Pi.single_apply]
  rw [obs] at ha
  have ne : beta ^ n * ell a ≠ 0 := mul_ne_zero (pow_pos hb n).ne' (lengths.1 a).ne'
  have hD := hc D
  rw [split, sub_eq_zero] at hD
  rw [ha, mul_comm c, mul_div_cancel_left₀ _ ne]
  exact hD

/-- `slow_only_length` as the vanishing of `φ - c • ℓ` on `Mⁿ(ℤⁿ)`, `c = φ(Mⁿ e_a) / (βⁿ ℓ_a)`. -/
theorem slow_only_length_sub (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) (a : Fin n)
    (D : Fin n → ℤ) :
    observedLength (φ - (observedLength φ ((sigma.mat ^ n) *ᵥ Pi.single a 1) / (beta ^ n * ell a)) • ell)
      ((sigma.mat ^ n) *ᵥ D) = 0 := by
  rw [observedLength_sub_smul, slow_only_length pisot lengths φ kill a D, sub_self]

end PisotSpec.ChainSpeed


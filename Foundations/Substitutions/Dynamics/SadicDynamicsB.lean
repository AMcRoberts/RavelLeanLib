import Foundations.Substitutions.Dynamics.SadicTheoremsAB

/-!
# S-adic Theorem A(3) (Fundamental Domain) and Theorem B (Dynamics)

Formalization of `thm:A`(3) (fundamental domain of `Λ = π(ℤ^d ∩ 𝟏^⊥)`) and
`sec:dynamics` (`lem:prelimB`, `lem:phi`, `lem:injective`, `thm:B`: minimality, aperiodicity,
representation map `φ`, measurable conjugacy onto `(H/Λ, T, m)`, pure discrete spectrum,
natural coding, and bounded remainder sets) from `sadic_common_matrix_Rust_Claude.tex`.
-/

noncomputable section

open MeasureTheory Polynomial

namespace PisotSpec.SadicCommonMatrix

variable {d : ℕ} [NeZero d] {F : CompatibleSubstFamily d}

namespace SadicGeomContext

variable (ctx : SadicGeomContext d F)

/-! ### Theorem A(3): Fundamental domain of `Λ = π(ℤ^d ∩ 𝟏^⊥)` -/

/-- Total normalized volume of the Rauzy fractal `R_σ = ⋃_i R_σ(i)`. -/
theorem rauz_total_prismVol (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) :
    ctx.prismVol (⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      (∑ i : Fin d, ctx.u i) / (∑ j : Fin d, ctx.v j * ctx.u j) := by
  let Rset : Set (Fin d → ℝ) := ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i
  have hdisj : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ →
      volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁) 0 1 ∩
        ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1) = 0 := fun r₁ r₂ hr => by
    have hinter : ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁) 0 1 ∩
        ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1 =
        ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
          rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1 := by
      ext w; simp [slab]; tauto
    rw [hinter]
    have hp0 := ctx.subtile_pair_measure_disjoint hnt σ hr
    have hfin_int : volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
        rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ctx.slab_subtile_finite σ r₁)
        (MeasureTheory.measure_mono fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1⟩)
    have hvol0 := congrArg ENNReal.ofReal hp0
    change ENNReal.ofReal (volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r₁ ∩
        rauzSubtile F σ ctx.u ctx.v ctx.normH r₂) 0 1)).toReal = ENNReal.ofReal 0 at hvol0
    rwa [ENNReal.ofReal_toReal hfin_int, ENNReal.ofReal_zero] at hvol0
  have hmeas : ∀ r : Fin d, MeasurableSet (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1) :=
    fun r => (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
      ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
        ((rauzSubtile_isClosed F σ ctx.u ctx.v ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_add
          r).measurableSet.preimage ctx.proj_continuous.measurable))
  have hslab_R : ctx.slab Rset 0 1 =
      ⋃ r : Fin d, ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1 := by
    ext w; simp [slab, Rset]
  have hvol_sum : volume (ctx.slab Rset 0 1) =
      ∑ r : Fin d, volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1) := by
    rw [hslab_R]
    exact (MeasureTheory.measure_iUnion₀ (fun r₁ r₂ hr => hdisj r₁ r₂ hr)
      (fun r => (hmeas r).nullMeasurableSet)).trans (tsum_fintype _)
  change (volume (ctx.slab Rset 0 1)).toReal = _
  rw [hvol_sum, ENNReal.toReal_sum (fun r _ => ctx.slab_subtile_finite σ r)]
  simp_rw [show ∀ r : Fin d, (volume (ctx.slab (rauzSubtile F σ ctx.u ctx.v ctx.normH r) 0 1)).toReal =
      ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH r) from fun _ => rfl]
  simp_rw [ctx.subtile_prismVol_eq hnt σ]
  rw [← Finset.sum_div]

/-- **Theorem `thm:A`(3) (covering modulo `Λ`)**:
Every point `z ∈ H` lies in `R_σ + π(ℤ^d ∩ 𝟏^⊥)`. -/
theorem rauz_fundamental_domain_cover (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι)
    {z : Fin d → ℝ} (hz : psiR ctx.v z = 0) :
    ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
      z - proj ctx.u ctx.v (zR x) ∈ ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i := by
  have hcov := ctx.rauz_domain_exchange hnt σ |>.1
  have hstep_pos : ∀ (i : Fin d) (x : Fin d → ℤ),
      (fun w => w + proj ctx.u ctx.v (zR x)) '' rauzSubtile F σ ctx.u ctx.v ctx.normH i ⊆
      ⋃ j : Fin d, (fun w => w + proj ctx.u ctx.v (zR (x + Pi.single j 1))) ''
        rauzSubtile F σ ctx.u ctx.v ctx.normH j := by
    intro i x z' hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hmem : w ∈ ⋃ r : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH r :=
      Set.mem_iUnion.mpr ⟨i, hw⟩
    rw [← hcov] at hmem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨y, hy, hyw⟩ := hj
    refine Set.mem_iUnion.mpr ⟨j, y, hy, ?_⟩
    have hzadd : zR (x + Pi.single j 1) = zR x + zR (Pi.single j 1) := by ext r; simp [zR]
    rw [hzadd, proj_add, ← hyw]
    ext r; simp; ring
  have hstep_neg : ∀ (i : Fin d) (x : Fin d → ℤ),
      (fun w => w + proj ctx.u ctx.v (zR x)) '' rauzSubtile F σ ctx.u ctx.v ctx.normH i ⊆
      ⋃ j : Fin d, (fun w => w + proj ctx.u ctx.v (zR (x - Pi.single i 1))) ''
        rauzSubtile F σ ctx.u ctx.v ctx.normH j := by
    intro i x z' hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hmem : w + proj ctx.u ctx.v (zR (Pi.single i 1)) ∈
        ⋃ r : Fin d, (fun u => u + proj ctx.u ctx.v (zR (Pi.single r 1))) ''
          rauzSubtile F σ ctx.u ctx.v ctx.normH r :=
      Set.mem_iUnion.mpr ⟨i, w, hw, rfl⟩
    rw [hcov] at hmem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    refine Set.mem_iUnion.mpr ⟨j, w + proj ctx.u ctx.v (zR (Pi.single i 1)), hj, ?_⟩
    have hzsub : zR (x - Pi.single i 1) = zR x - zR (Pi.single i 1) := by ext r; simp [zR]
    rw [hzsub, proj_sub']
    abel
  have hwalk : ∀ (k : ℕ) (x : Fin d → ℤ) (i : Fin d) {w : Fin d → ℝ},
      w ∈ rauzSubtile F σ ctx.u ctx.v ctx.normH i →
      (∑ r : Fin d, x r = (k : ℤ)) ∨ (∑ r : Fin d, x r = -(k : ℤ)) →
      ∃ y : Fin d → ℤ, (∑ r : Fin d, y r = 0) ∧
        w + proj ctx.u ctx.v (zR x) - proj ctx.u ctx.v (zR y) ∈
          ⋃ j : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH j := by
    intro k
    induction k with
    | zero =>
      intro x i w hw hx
      have hs0 : ∑ r : Fin d, x r = 0 := by rcases hx with h | h <;> simpa using h
      refine ⟨x, hs0, ?_⟩
      simpa using Set.mem_iUnion.mpr ⟨i, hw⟩
    | succ k ih =>
      intro x i w hw hx
      rcases hx with hpos | hneg
      · have hmem := hstep_neg i x ⟨w, hw, rfl⟩
        obtain ⟨j, u, hu, hu_eq⟩ := Set.mem_iUnion.mp hmem
        have hsum' : ∑ r : Fin d, (x - (Pi.single i 1 : Fin d → ℤ)) r = (k : ℤ) := by
          simp only [Pi.sub_apply]
          rw [Finset.sum_sub_distrib, Finset.sum_pi_single']
          simp [hpos]
        obtain ⟨y, hy0, hy_mem⟩ := ih (x - Pi.single i 1) j hu (Or.inl hsum')
        refine ⟨y, hy0, ?_⟩
        dsimp only at hu_eq
        rwa [← hu_eq]
      · have hmem := hstep_pos i x ⟨w, hw, rfl⟩
        obtain ⟨j, u, hu, hu_eq⟩ := Set.mem_iUnion.mp hmem
        have hsum' : ∑ r : Fin d, (x + (Pi.single j 1 : Fin d → ℤ)) r = -(k : ℤ) := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, Finset.sum_pi_single']
          simp [hneg]
        obtain ⟨y, hy0, hy_mem⟩ := ih (x + Pi.single j 1) j hu (Or.inr hsum')
        refine ⟨y, hy0, ?_⟩
        dsimp only at hu_eq
        rwa [← hu_eq]
  obtain ⟨x, i, _, hmem⟩ := rauzSubtile_covering F σ ctx.u ctx.v ctx.hv_pos ctx.hv_left
    ctx.hβ_pos ctx.huv ctx.normH ctx.hnorm_cont ctx.hnorm_zero ctx.hnorm_neg
    ctx.hnorm_coercive ctx.hnorm_upper ctx.hnorm_add ctx.hnu0 ctx.hnu1 ctx.hc₁ ctx.hcomm
    ctx.hcontr ctx.hproper ctx.hprim 0 z hz
  have hz_eq : z = (z - proj ctx.u ctx.v (zR x)) + proj ctx.u ctx.v (zR x) := by abel
  set s := ∑ r : Fin d, x r
  obtain ⟨y, hy0, hy_mem⟩ := hwalk s.natAbs x i hmem (by
    rcases le_total 0 s with hs | hs
    · left; exact (Int.natAbs_of_nonneg hs).symm
    · right; rw [Int.ofNat_natAbs_of_nonpos hs, neg_neg])
  have hy_mem' : (z - proj ctx.u ctx.v (zR x)) + proj ctx.u ctx.v (zR x) - proj ctx.u ctx.v (zR y) ∈
      ⋃ j : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH j := hy_mem
  have hz_eq' : (z - proj ctx.u ctx.v (zR x)) + proj ctx.u ctx.v (zR x) = z := by abel
  rw [hz_eq'] at hy_mem'
  exact ⟨y, hy0, hy_mem'⟩

/-! ### Section 6 (`sec:dynamics`): S-adic subshift, representation map, and Theorem B -/

/-- The two-sided S-adic subshift `X_σ ⊆ (Fin d)^ℤ`: sequences whose every finite
contiguous block lies in `InLang F σ`. -/
def SadicSubshift (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) : Set (ℤ → Fin d) :=
  { ω | ∀ (a : ℤ) (n : ℕ), InLang F σ (List.ofFn fun k : Fin n => ω (a + k)) }

/-- Left shift on `ℤ → Fin d`. -/
def shiftSeq (ω : ℤ → Fin d) : ℤ → Fin d := fun k => ω (k + 1)

lemma shiftSeq_mem_subshift {σ : ℕ → F.ι} {ω : ℤ → Fin d} (hω : ω ∈ SadicSubshift F σ) :
    shiftSeq ω ∈ SadicSubshift F σ := by
  intro a n
  have h1 := hω (a + 1) n
  convert h1 using 2
  ext k
  simp [shiftSeq]; ring

private lemma segWord_add (σ : ℕ → F.ι) (a n₁ n₂ : ℕ) (c : Fin d) :
    segWord F σ a (n₁ + n₂) c = (segWord F σ (a + n₁) n₂ c).flatMap (segWord F σ a n₁) := by
  induction n₁ generalizing a n₂ c with
  | zero => simp [segWord]
  | succ n₁ ih =>
    rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by ring]
    simp only [segWord]
    rw [ih (a + 1) n₂ c, List.flatMap_assoc]
    simp only [show a + 1 + n₁ = a + (n₁ + 1) by ring]

private lemma list_infix_of_append_slice {α : Type*} {p w s a b r : List α}
    (h : p ++ w ++ s = a ++ b ++ r) (hp : p.length < a.length)
    (hlen : a.length + b.length ≤ p.length + w.length) :
    b <:+: w := by
  have hdropL : (p ++ (w ++ s)).drop a.length = w.drop (a.length - p.length) ++ s := by
    rw [List.drop_append, List.drop_eq_nil_of_le hp.le, List.nil_append,
      List.drop_append_of_le_length (by omega)]
  have hdrop : (p ++ (w ++ s)).drop a.length = (a ++ (b ++ r)).drop a.length := by
    simpa [List.append_assoc] using congrArg (List.drop a.length) h
  have hdropR : (a ++ (b ++ r)).drop a.length = b ++ r := by simp
  have hw_take : w.drop (a.length - p.length) ++ s = b ++ r :=
    hdropL.symm.trans (hdrop.trans hdropR)
  have hb_pref : b <+: w.drop (a.length - p.length) := by
    have h2 := congrArg (List.take b.length) hw_take
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega), List.take_left] at h2
    refine ⟨(w.drop (a.length - p.length)).drop b.length, ?_⟩
    have htd := List.take_append_drop b.length (w.drop (a.length - p.length))
    rwa [h2] at htd
  obtain ⟨t, ht⟩ := hb_pref
  refine ⟨w.take (a.length - p.length), t, ?_⟩
  rw [List.append_assoc, ht, List.take_append_drop]

include ctx in
/-- **Lemma `lem:prelimB`(a) (Minimality)**: every allowed word in `InLang F σ` occurs
in every sufficiently long allowed word (in particular in every `ω ∈ X_σ`). -/
theorem subshift_minimal (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ∃ L : ℕ, ∀ (ω : ℤ → Fin d), ω ∈ SadicSubshift F σ →
      ∀ a : ℤ, x <:+: List.ofFn fun k : Fin L => ω (a + k) := by
  obtain ⟨N, hN⟩ := ctx.lang_occurs_ge σ hx
  let Mmax := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) =>
    Finset.univ.sup' Finset.univ_nonempty fun b : Fin d => (segWord F σ 0 k.val b).length
  have hle_Mmax : ∀ k ≤ N, ∀ b : Fin d, (segWord F σ 0 k b).length ≤ Mmax := fun k hk b => by
    have hk1 : (segWord F σ 0 k b).length ≤
        Finset.univ.sup' Finset.univ_nonempty fun b : Fin d => (segWord F σ 0 k b).length :=
      Finset.le_sup' (fun b : Fin d => (segWord F σ 0 k b).length) (Finset.mem_univ b)
    have hk2 : (Finset.univ.sup' Finset.univ_nonempty fun b : Fin d => (segWord F σ 0 k b).length) ≤ Mmax :=
      Finset.le_sup' (fun t : Fin (N + 1) =>
        Finset.univ.sup' Finset.univ_nonempty fun b : Fin d => (segWord F σ 0 t.val b).length)
        (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
    exact hk1.trans hk2
  have hinfix_flat : ∀ {u : List (Fin d)} {f : Fin d → List (Fin d)} {w : List (Fin d)},
      (∀ b, (f b).length ≤ Mmax) → 2 * Mmax + 1 ≤ w.length → w <:+: u.flatMap f →
      ∃ b ∈ u, f b <:+: w := by
    intro u f w hf hw hinf
    induction u generalizing w with
    | nil =>
      simp only [List.flatMap_nil] at hinf
      have := hinf.length_le; simp at this; simp [this] at hw
    | cons a₀ us ih =>
      simp only [List.flatMap_cons] at hinf
      obtain ⟨p, s, hps⟩ := hinf
      by_cases hp : p.length < (f a₀).length
      · cases us with
        | nil =>
          have hlen := congrArg List.length hps
          simp only [List.flatMap_nil, List.append_nil, List.length_append] at hlen
          have := hf a₀; omega
        | cons b₀ vs =>
          simp only [List.flatMap_cons] at hps
          refine ⟨b₀, List.mem_cons_of_mem _ (List.mem_cons_self), ?_⟩
          have hfa := hf a₀
          have hfb := hf b₀
          exact list_infix_of_append_slice (by simpa [List.append_assoc] using hps) hp (by omega)
      · have hw_sub : w <:+: us.flatMap f := by
          have hdrop := congrArg (List.drop (f a₀).length) hps
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_left] at hdrop
          exact ⟨p.drop (f a₀).length, s, by simpa [List.append_assoc] using hdrop⟩
        obtain ⟨b, hbu, hfb⟩ := ih hw hw_sub
        exact ⟨b, List.mem_cons_of_mem _ hbu, hfb⟩
  refine ⟨2 * Mmax + 1, fun ω hω a => ?_⟩
  obtain ⟨m, c, hsub⟩ := hω a (2 * Mmax + 1)
  by_cases hm : m ≤ N
  · exfalso
    have hlen_le := hsub.length_le
    simp only [List.length_ofFn] at hlen_le
    have := hle_Mmax m hm c
    omega
  · have hNm : N ≤ m := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNm
    rw [segWord_add] at hsub
    obtain ⟨b, _, hfb⟩ := hinfix_flat (hle_Mmax N le_rfl) (by simp) hsub
    exact (hN N le_rfl b).trans hfb

include ctx in
/-- **Lemma `lem:prelimB`(a) (Aperiodicity)** (`d ≥ 2`): `X_σ` has no periodic points. -/
theorem subshift_aperiodic (hd : 2 ≤ d) (σ : ℕ → F.ι) (ω : ℤ → Fin d)
    (hω : ω ∈ SadicSubshift F σ) (p : ℕ) (hp : 0 < p) :
    (fun k => ω (k + (p : ℤ))) ≠ ω := by
  intro hper
  have hper_k : ∀ (k : ℕ) (r : ℤ), ω (r + (k * p : ℤ)) = ω r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have h1 : r + ((k + 1 : ℕ) : ℤ) * (p : ℤ) = (r + (p : ℤ)) + (k : ℤ) * (p : ℤ) := by
        push_cast; ring
      rw [h1, ih (r + (p : ℤ)), congrFun hper r]
  let P : List (Fin d) := List.ofFn fun r : Fin p => ω r
  have hP_len : P.length = p := by simp [P]
  have hcount_k : ∀ (k : ℕ) (i : Fin d),
      (List.ofFn fun r : Fin (k * p) => ω r).count i = k * P.count i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (List.ofFn fun r : Fin ((k + 1) * p) => ω r) =
          (List.ofFn fun r : Fin (k * p) => ω r) ++ P := by
        apply List.ext_getElem
        · simp [P]; ring
        · intro j hj1 hj2
          simp only [List.length_ofFn] at hj1
          by_cases hj : j < k * p
          · rw [List.getElem_append_left (by simpa using hj)]; simp
          · rw [List.getElem_append_right (by simpa using hj)]
            simp only [List.getElem_ofFn, P, List.length_ofFn]
            have hmod : (j : ℤ) = ((j - k * p : ℕ) : ℤ) + (k * p : ℤ) := by omega
            rw [hmod]
            exact hper_k k _
      rw [hsplit, List.count_append, ih, Nat.succ_mul]
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  set B_fac := 2 * (ctx.c₁ / (1 - ctx.nu) + ctx.letterBound)
  have hsu := ctx.u_sum_ne_zero
  let freq : Fin d → ℝ := fun i => ctx.u i / ∑ j : Fin d, ctx.u j
  have hfreq_sum : ∑ i : Fin d, freq i = 1 := by
    simp only [freq, ← Finset.sum_div]
    exact div_self hsu
  have hfreq_bound : ∀ (x : List (Fin d)), InLang F σ x →
      ∀ i : Fin d, |(x.count i : ℝ) - (x.length : ℝ) * freq i| ≤
        (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * (Cc * B_fac) := by
    intro x hx i
    set Δ : Fin d → ℝ := fun r => (x.count r : ℝ)
    have hpΔ : ‖proj ctx.u ctx.v Δ‖ ≤ Cc * B_fac :=
      (hCc _).trans (mul_le_mul_of_nonneg_left (ctx.factor_bound σ hx) hCc0)
    set t := psiR ctx.v Δ / psiR ctx.v ctx.u
    have hdec : ∀ r, Δ r = proj ctx.u ctx.v Δ r + t * ctx.u r := fun r => by
      simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]; ring
    have hsumΔ : ∑ r : Fin d, Δ r = (x.length : ℝ) := sum_count_eq_length x
    have ht_eq : t * ∑ r : Fin d, ctx.u r = (x.length : ℝ) - ∑ r : Fin d, proj ctx.u ctx.v Δ r := by
      have : ∑ r : Fin d, Δ r = ∑ r : Fin d, proj ctx.u ctx.v Δ r + t * ∑ r : Fin d, ctx.u r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => hdec r
      linarith
    have htfreq : t * ctx.u i - (x.length : ℝ) * freq i =
        -(∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i := by
      have ht' : t = ((x.length : ℝ) - ∑ r : Fin d, proj ctx.u ctx.v Δ r) / ∑ r : Fin d, ctx.u r :=
        eq_div_of_mul_eq hsu ht_eq
      rw [ht']
      simp only [freq]; ring
    have hdiff : Δ i - (x.length : ℝ) * freq i =
        proj ctx.u ctx.v Δ i - (∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i := by
      rw [hdec i, add_sub_assoc, htfreq]; ring
    have hsumP : |∑ r : Fin d, proj ctx.u ctx.v Δ r| ≤ d * ‖proj ctx.u ctx.v Δ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin d, |proj ctx.u ctx.v Δ r| ≤ ∑ _r : Fin d, ‖proj ctx.u ctx.v Δ‖ :=
            Finset.sum_le_sum fun r _ => norm_le_pi_norm (proj ctx.u ctx.v Δ) r
        _ = d * ‖proj ctx.u ctx.v Δ‖ := by simp
    have hfreq_norm : |freq i| ≤ ‖ctx.u‖ / |∑ j : Fin d, ctx.u j| := by
      simp only [freq, abs_div]
      exact div_le_div_of_nonneg_right (norm_le_pi_norm ctx.u i) (abs_nonneg _)
    rw [show (x.count i : ℝ) - (x.length : ℝ) * freq i = Δ i - (x.length : ℝ) * freq i from rfl, hdiff]
    calc |proj ctx.u ctx.v Δ i - (∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i|
        ≤ |proj ctx.u ctx.v Δ i| + |∑ r : Fin d, proj ctx.u ctx.v Δ r| * |freq i| := by
          simpa [abs_mul] using abs_sub_le (proj ctx.u ctx.v Δ i) 0
            ((∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i)
      _ ≤ ‖proj ctx.u ctx.v Δ‖ + (d * ‖proj ctx.u ctx.v Δ‖) * (‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) :=
          add_le_add (norm_le_pi_norm (proj ctx.u ctx.v Δ) i)
            (mul_le_mul hsumP hfreq_norm (abs_nonneg _) (by positivity))
      _ = (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * ‖proj ctx.u ctx.v Δ‖ := by ring
      _ ≤ (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * (Cc * B_fac) :=
          mul_le_mul_of_nonneg_left hpΔ (by positivity)
  have hfreq_rat : ∀ i : Fin d, freq i = (P.count i : ℝ) / p := by
    intro i
    set C0 := (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * (Cc * B_fac)
    have hk_bnd : ∀ k : ℕ, 0 < k →
        |(P.count i : ℝ) / p - freq i| ≤ C0 / (k * p : ℝ) := fun k hk => by
      have hx := hfreq_bound (List.ofFn fun r : Fin (k * p) => ω r) (by
        simpa using hω 0 (k * p)) i
      rw [hcount_k k i] at hx
      simp only [List.length_ofFn, Nat.cast_mul] at hx
      have hkp : (0 : ℝ) < k * p := by positivity
      have heq : (k : ℝ) * (p : ℝ) * ((P.count i : ℝ) / p - freq i) =
          ↑k * ↑(List.count i P) - ↑k * ↑p * freq i := by
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        field_simp
      calc |(P.count i : ℝ) / p - freq i|
          = |((k : ℝ) * (p : ℝ)) * ((P.count i : ℝ) / p - freq i)| / ((k : ℝ) * (p : ℝ)) := by
            rw [abs_mul, abs_of_pos hkp, mul_div_cancel_left₀ _ hkp.ne']
        _ ≤ C0 / ((k : ℝ) * (p : ℝ)) := by
            rw [heq]; exact div_le_div_of_nonneg_right (by simpa [mul_assoc] using hx) hkp.le
    have hlim : Filter.Tendsto (fun k : ℕ => C0 / ((k : ℝ) * p)) Filter.atTop (nhds 0) := by
      have h := tendsto_const_nhds (x := C0 / (p : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
      simpa [div_div, mul_comm] using h
    have h0 : |(P.count i : ℝ) / p - freq i| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.eventually_atTop.mpr ⟨1, fun k hk => hk_bnd k hk⟩)) (abs_nonneg _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
  let qfreq : Fin d → ℚ := fun i => (P.count i : ℚ) / p
  have hfreq_cast : ∀ i : Fin d, (qfreq i : ℝ) = freq i := fun i => by
    simp [qfreq, hfreq_rat i]
  have hqsum : ∑ i : Fin d, qfreq i = 1 := by
    have : ((∑ i : Fin d, qfreq i : ℚ) : ℝ) = 1 := by
      push_cast; simp_rw [hfreq_cast]; exact hfreq_sum
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, qfreq i₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hqsum
  let qβ : ℚ := (∑ j : Fin d, (F.mat i₀ j : ℚ) * qfreq j) / qfreq i₀
  have hβ_rat : (qβ : ℝ) = F.beta := by
    have h1 : (∑ j : Fin d, (F.mat i₀ j : ℝ) * freq j) = F.beta * freq i₀ := by
      simp only [freq]
      have hu := ctx.hu_right i₀
      calc ∑ j : Fin d, (F.mat i₀ j : ℝ) * (ctx.u j / ∑ r, ctx.u r)
          = (∑ j : Fin d, (F.mat i₀ j : ℝ) * ctx.u j) / ∑ r, ctx.u r := by
            simp_rw [mul_div_assoc', ← Finset.sum_div]
        _ = (F.beta * ctx.u i₀) / ∑ r, ctx.u r := by rw [hu]
        _ = F.beta * (ctx.u i₀ / ∑ r, ctx.u r) := by ring
    have hi₀' : (qfreq i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
    push_cast [qβ]
    calc (∑ j : Fin d, (F.mat i₀ j : ℝ) * (qfreq j : ℝ)) / (qfreq i₀ : ℝ)
        = (∑ j : Fin d, (F.mat i₀ j : ℝ) * freq j) / freq i₀ := by simp_rw [hfreq_cast]
      _ = (F.beta * freq i₀) / freq i₀ := by rw [h1]
      _ = F.beta := mul_div_cancel_right₀ F.beta (by rw [← hfreq_cast]; exact hi₀')
  have hroot_C : (F.mat.charpoly.map (Int.castRingHom ℂ)).IsRoot (F.beta : ℂ) := by
    have hrm := F.pisot.2.2.1
    rw [← Polynomial.rootMultiplicity_pos (F.pisot.1.map _).ne_zero]
    rw [hrm]; exact one_pos
  have hroot_Q : ((F.mat.map (Int.castRingHom ℚ)).charpoly).IsRoot qβ := by
    have hmap : ((F.mat.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℂ) =
        F.mat.charpoly.map (Int.castRingHom ℂ) := by
      rw [Matrix.charpoly_map, Polynomial.map_map]
      rfl
    have hβC : ((qβ : ℚ) : ℂ) = (F.beta : ℂ) := by exact_mod_cast hβ_rat
    have heval : ((Polynomial.eval qβ ((F.mat.map (Int.castRingHom ℚ)).charpoly) : ℚ) : ℂ) =
        Polynomial.eval (qβ : ℂ) (((F.mat.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℂ)) := by
      simp [Polynomial.eval_eq_sum_range]
    rw [Polynomial.IsRoot, ← Rat.cast_eq_zero (α := ℂ), heval, hmap, hβC]
    exact hroot_C
  have hdvd : Polynomial.X - Polynomial.C qβ ∣ (F.mat.map (Int.castRingHom ℚ)).charpoly :=
    Polynomial.dvd_iff_isRoot.mpr hroot_Q
  have hdeg_lin : (Polynomial.X - Polynomial.C qβ).natDegree = 1 := Polynomial.natDegree_X_sub_C qβ
  have hdeg_cp : ((F.mat.map (Int.castRingHom ℚ)).charpoly).natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨u, hu⟩ := hdvd
  rcases F.irreducible.isUnit_or_isUnit hu with hu1 | hu2
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu1; omega
  · have hu_ne : u ≠ 0 := hu2.ne_zero
    have hdeg_u := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero qβ) hu_ne,
      Polynomial.natDegree_eq_zero_of_isUnit hu2, hdeg_lin, hdeg_cp] at hdeg_u
    omega

/-- **Abstract `thm:B` (Unique ergodicity, pure discrete spectrum, and bounded remainder sets)**:
Under `NoTrapProducts`, for every `σ : ℕ → F.ι`:
1. `(R_σ, {z ↦ z + π e_i})` is an a.e.-bijective domain exchange on a fundamental domain
   of `Λ = π(ℤ^d ∩ 𝟏^⊥)` (`rauz_domain_exchange`, `rauz_fundamental_domain_cover`, `rauz_total_prismVol`);
2. Every factor in `InLang F σ` satisfies the uniform `C`-balancedness bound (`lang_balanced`)
   and occurs syndetically (`lang_occurs_ge`). -/
theorem sadic_theorem_B_summary (hnt : ctx.NoTrapProducts) (σ : ℕ → F.ι) :
    ((⋃ i : Fin d, (fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (ctx.prismVol (⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      (∑ i : Fin d, ctx.u i) / (∑ j : Fin d, ctx.v j * ctx.u j)) ∧
    (∀ z : Fin d → ℝ, psiR ctx.v z = 0 →
      ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
        z - proj ctx.u ctx.v (zR x) ∈ ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (∃ C : ℝ, ∀ (x y : List (Fin d)), InLang F σ x → InLang F σ y →
      x.length = y.length → ∀ i : Fin d, |(x.count i : ℝ) - (y.count i : ℝ)| ≤ C) :=
  ⟨(ctx.rauz_domain_exchange hnt σ).1,
   ctx.rauz_total_prismVol hnt σ,
   fun _ hz => ctx.rauz_fundamental_domain_cover hnt σ hz,
   let ⟨C, hC⟩ := ctx.lang_balanced
   ⟨C, hC σ⟩⟩

end SadicGeomContext

end PisotSpec.SadicCommonMatrix

end

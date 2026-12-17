/- Ravel Project, various models
Dan Rust and Claude, common-matrix S-adic manuscript. Generalized
from the project proof for nonsingular incidence matrices. -/
import Foundations.Substitutions.AdelicSadic.Canonical
namespace PisotSpec.AdelicSadic
open Matrix Polynomial PisotSpec.Subst
noncomputable section
theorem segWord_eq_directiveWord {d : ℕ} (F : Family d) (σ : ℕ → F.ι)
    (n m : ℕ) (a : Fin d) :
    segWord F σ n m a =
      directiveWord F (List.ofFn (fun k : Fin m => σ (n + k.val))).reverse a := by
  induction m generalizing n with
  | zero => simp [segWord, directiveWord]
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, directiveWord_append_singleton]
    have hfun : (fun k : Fin m => σ (n + (k.val + 1))) =
        fun k : Fin m => σ (n + 1 + k.val) := by
      funext k; congr 1; omega
    simp only [Fin.val_zero, add_zero, Fin.val_succ, hfun]
    rw [← ih (n + 1)]
    rfl

namespace SadicGeomContext
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
lemma u_sum_ne_zero : ∑ i : Fin d, ctx.u i ≠ 0 :=
  (Finset.sum_pos (fun i _ => ctx.positive i) Finset.univ_nonempty).ne'
lemma proj_sub' (y z : Fin d → ℝ) :
    proj ctx.u ctx.v (y - z) = proj ctx.u ctx.v y - proj ctx.u ctx.v z := by
  have h := proj_add ctx.u ctx.v (y - z) z
  rw [sub_add_cancel] at h
  rw [h]; abel
omit [NeZero d] in
lemma ab_app (p q : List (Fin d)) : ab (p ++ q) = ab p + ab q := by
  ext a; simp [ab, List.count_append]

omit [NeZero d] in
lemma ab_cast_add (p q : List (Fin d)) :
    (fun i => (ab (p ++ q) i : ℝ)) = (fun i => (ab p i : ℝ)) + (fun i => (ab q i : ℝ)) := by
  ext i; simp [ab_app]

/-- The constant `max_b ‖π e_b‖` (as a sum of nonnegative terms). -/
def letterBound : ℝ := ∑ b : Fin d, ctx.normH (proj ctx.u ctx.v (fun i => (ab [b] i : ℝ)))

/-- Every prefix (proper or not) of `σ_{[0,n)}(a)` has `‖π l(q)‖ ≤ B + c_e`. -/
lemma prefix_bound_all (σ : ℕ → F.ι) (n : ℕ) (a : Fin d) (q : List (Fin d))
    (hq : q <+: segWord F σ 0 n a) :
    ctx.normH (proj ctx.u ctx.v (fun i => (ab q i : ℝ))) ≤ ctx.c₁ / (1 - ctx.nu) + ctx.letterBound := by
  have hB := prefix_bound F ctx.u ctx.v ctx.normH ctx.hnorm_zero ctx.hnorm_add ctx.hnu0 ctx.hnu1
    ctx.hc₁ ctx.hcomm ctx.hcontr ctx.hproper
  have hL0 : 0 ≤ ctx.letterBound := Finset.sum_nonneg fun b _ => ctx.hnorm_nonneg _
  rw [segWord_eq_directiveWord] at hq
  set W := directiveWord F (List.ofFn fun k : Fin n => σ (0 + k.val)).reverse a
  by_cases hne : q = W
  · -- the full word: a proper prefix followed by one letter
    have hWne : W ≠ [] := by
      intro h
      set w := (List.ofFn fun k : Fin n => σ (0 + k.val)).reverse
      have hab := directive_word_ab F w a
      rw [show directiveWord F w a = W from rfl, h] at hab
      have h0 : (F.mat ^ w.length) *ᵥ (Pi.single a 1 : Fin d → ℤ) = 0 := by
        rw [← hab]; ext; simp [ab]
      have e := Matrix.eq_zero_of_mulVec_eq_zero (M := F.mat ^ w.length)
        (by rw [det_pow]; exact pow_ne_zero _ F.nonsingular) h0
      simpa using congrFun e a
    obtain ⟨p, c, hpc⟩ : ∃ p c, W = p ++ [c] := ⟨W.dropLast, W.getLast hWne,
      (List.dropLast_append_getLast hWne).symm⟩
    have hp : ctx.normH (proj ctx.u ctx.v (fun i => (ab p i : ℝ))) ≤ ctx.c₁ / (1 - ctx.nu) :=
      hB _ a p (by change p <+: W; rw [hpc]; exact List.prefix_append _ _) (by change p ≠ W; rw [hpc]; simp)
    have hc : ctx.normH (proj ctx.u ctx.v (fun i => (ab [c] i : ℝ))) ≤ ctx.letterBound :=
      Finset.single_le_sum (f := fun b => ctx.normH (proj ctx.u ctx.v (fun i => (ab [b] i : ℝ))))
        (fun b _ => ctx.hnorm_nonneg _) (Finset.mem_univ c)
    rw [hne, hpc, ab_cast_add, proj_add]
    exact (ctx.hnorm_add _ _).trans (add_le_add hp hc)
  · exact (hB _ a q hq hne).trans (le_add_of_nonneg_right hL0)

omit [NeZero d] in
/-- The language `𝓛_σ`: factors of the words `σ_{[0,n)}(a)`. -/
def InLang (F : Family d) (σ : ℕ → F.ι) (x : List (Fin d)) : Prop :=
  ∃ (n : ℕ) (a : Fin d), x <:+: segWord F σ 0 n a

omit [NeZero d] in
lemma sum_count_eq_length (x : List (Fin d)) : ∑ i : Fin d, (x.count i : ℝ) = x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.count_cons, List.length_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, beq_iff_eq, Finset.sum_add_distrib, ih]
    rw [Finset.sum_ite_eq Finset.univ a, if_pos (Finset.mem_univ a)]

/-- A factor of the language has `‖π l(x)‖ ≤ 2 (B + c_e)`. -/
lemma factor_bound (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ctx.normH (proj ctx.u ctx.v (fun i => (ab x i : ℝ))) ≤
      2 * (ctx.c₁ / (1 - ctx.nu) + ctx.letterBound) := by
  obtain ⟨n, a, s, t, hst⟩ := hx
  have h1 : s <+: segWord F σ 0 n a := ⟨x ++ t, by rw [← hst, List.append_assoc]⟩
  have h2 : s ++ x <+: segWord F σ 0 n a := ⟨t, hst⟩
  have b1 := ctx.prefix_bound_all σ n a s h1
  have b2 := ctx.prefix_bound_all σ n a (s ++ x) h2
  have e : proj ctx.u ctx.v (fun i => (ab x i : ℝ)) =
      proj ctx.u ctx.v (fun i => (ab (s ++ x) i : ℝ)) + -proj ctx.u ctx.v (fun i => (ab s i : ℝ)) := by
    rw [ab_cast_add, proj_add]; abel
  rw [e]
  refine (ctx.hnorm_add _ _).trans ?_
  rw [ctx.hnorm_neg]
  linarith

include ctx in
/-- **Lemma `lem:prelimB`(c)**: the languages of all directive sequences `σ ∈ S^ℕ` (in particular of
all shifts `Σ^n σ`) are `C`-balanced with one constant `C`: equal-length factors have letter counts
differing by at most `C`. -/
theorem lang_balanced : ∃ C : ℝ, ∀ (σ : ℕ → F.ι) (x y : List (Fin d)), InLang F σ x → InLang F σ y →
    x.length = y.length → ∀ i : Fin d, |(x.count i : ℝ) - (y.count i : ℝ)| ≤ C := by
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  set K := ctx.c₁ / (1 - ctx.nu) + ctx.letterBound
  have hsu := ctx.u_sum_ne_zero
  have hsu' : 0 < |∑ i : Fin d, ctx.u i| := abs_pos.mpr hsu
  refine ⟨(1 + d * ‖ctx.u‖ / |∑ i : Fin d, ctx.u i|) * (Cc * (4 * K)), ?_⟩
  intro σ x y hx hy hlen k
  set Δ : Fin d → ℝ := (fun i => (ab x i : ℝ)) - (fun i => (ab y i : ℝ))
  have hΔk : Δ k = (x.count k : ℝ) - (y.count k : ℝ) := by simp [Δ, ab]
  rw [← hΔk]
  -- `‖π Δ‖`
  have hpΔ : ctx.normH (proj ctx.u ctx.v Δ) ≤ 4 * K := by
    have bx := ctx.factor_bound σ hx
    have by' := ctx.factor_bound σ hy
    rw [show proj ctx.u ctx.v Δ = proj ctx.u ctx.v (fun i => (ab x i : ℝ)) +
      -proj ctx.u ctx.v (fun i => (ab y i : ℝ)) by rw [ctx.proj_sub']; abel]
    refine (ctx.hnorm_add _ _).trans ?_
    rw [ctx.hnorm_neg]; linarith
  have hpΔn : ‖proj ctx.u ctx.v Δ‖ ≤ Cc * (4 * K) :=
    (hCc _).trans (mul_le_mul_of_nonneg_left hpΔ hCc0)
  -- `Δ ∈ 𝟏^⊥`
  have hsum : ∑ i : Fin d, Δ i = 0 := by
    simp only [Δ, Pi.sub_apply, Finset.sum_sub_distrib]
    have ex := sum_count_eq_length x
    have ey := sum_count_eq_length y
    simp only [ab, Int.cast_natCast]
    rw [ex, ey, hlen, sub_self]
  -- decomposition `Δ = π Δ + t u`
  set t := psiR ctx.v Δ / psiR ctx.v ctx.u
  have hdec : ∀ i, Δ i = proj ctx.u ctx.v Δ i + t * ctx.u i := fun i => by
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]; ring
  have ht : t * ∑ i : Fin d, ctx.u i = -∑ i : Fin d, proj ctx.u ctx.v Δ i := by
    have : ∑ i : Fin d, Δ i = ∑ i : Fin d, proj ctx.u ctx.v Δ i + t * ∑ i : Fin d, ctx.u i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hdec i
    linarith
  have hsumP : |∑ i : Fin d, proj ctx.u ctx.v Δ i| ≤ d * ‖proj ctx.u ctx.v Δ‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |proj ctx.u ctx.v Δ i| ≤ ∑ _i : Fin d, ‖proj ctx.u ctx.v Δ‖ :=
          Finset.sum_le_sum fun i _ => norm_le_pi_norm (proj ctx.u ctx.v Δ) i
      _ = d * ‖proj ctx.u ctx.v Δ‖ := by simp
  have htabs : |t| ≤ d * ‖proj ctx.u ctx.v Δ‖ / |∑ i : Fin d, ctx.u i| := by
    rw [le_div_iff₀ hsu', ← abs_mul, ht, abs_neg]; exact hsumP
  have hk : |Δ k| ≤ ‖proj ctx.u ctx.v Δ‖ + |t| * ‖ctx.u‖ := by
    rw [hdec k]
    refine (abs_add_le _ _).trans (add_le_add (norm_le_pi_norm (proj ctx.u ctx.v Δ) k) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ctx.u k) (abs_nonneg _)
  have hN0 : 0 ≤ ‖proj ctx.u ctx.v Δ‖ := norm_nonneg _
  calc |Δ k| ≤ ‖proj ctx.u ctx.v Δ‖ + |t| * ‖ctx.u‖ := hk
    _ ≤ ‖proj ctx.u ctx.v Δ‖ + d * ‖proj ctx.u ctx.v Δ‖ / |∑ i : Fin d, ctx.u i| * ‖ctx.u‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right htabs (norm_nonneg _)) _
    _ = (1 + d * ‖ctx.u‖ / |∑ i : Fin d, ctx.u i|) * ‖proj ctx.u ctx.v Δ‖ := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpΔn (by positivity)
/-! ### Lemma `lem:prelimB`(a): uniform recurrence of the language -/

omit [NeZero d] in
lemma infix_flatMap_of_mem {α β : Type*} (f : α → List β) {L : List α} {a : α} (ha : a ∈ L) :
    f a <:+: L.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  exact ⟨s.flatMap f, t.flatMap f, by simp [List.flatMap_append, List.append_assoc]⟩

include ctx in
/-- **Uniform recurrence**: every factor of `𝓛_σ` occurs in every block `σ_{[0,N)}(b)` for some `N`
independent of `b`. -/
theorem lang_occurs (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ∃ N, ∀ b : Fin d, x <:+: segWord F σ 0 N b := by
  obtain ⟨n, a, hxa⟩ := hx
  refine ⟨n + ctx.n₀, fun b => ?_⟩
  have hmem : a ∈ segWord F σ n ctx.n₀ b := by
    rw [segWord_shift]; exact ctx.hprim (fun k => σ (n + k)) ctx.n₀ le_rfl a b
  rw [segWord_add, zero_add]
  exact hxa.trans (infix_flatMap_of_mem (segWord F σ 0 n) hmem)

include ctx in
/-- Uniform recurrence along every block from a common depth onward. -/
theorem lang_occurs_ge (σ : ℕ → F.ι) {x : List (Fin d)} (hx : InLang F σ x) :
    ∃ N, ∀ m, N ≤ m → ∀ b : Fin d, x <:+: segWord F σ 0 m b := by
  obtain ⟨n, a, hxa⟩ := hx
  refine ⟨n + ctx.n₀, fun m hm b => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmem : a ∈ segWord F σ n (ctx.n₀ + k) b := by
    rw [segWord_shift]; exact ctx.hprim (fun j => σ (n + j)) (ctx.n₀ + k) (by omega) a b
  rw [show n + ctx.n₀ + k = n + (ctx.n₀ + k) by omega, segWord_add, zero_add]
  exact hxa.trans (infix_flatMap_of_mem (segWord F σ 0 n) hmem)
/-- The two-sided S-adic subshift `X_σ ⊆ (Fin d)^ℤ`: sequences whose every finite
contiguous block lies in `InLang F σ`. -/
def SadicSubshift (F : Family d) (σ : ℕ → F.ι) : Set (ℤ → Fin d) :=
  { ω | ∀ (a : ℤ) (n : ℕ), InLang F σ (List.ofFn fun k : Fin n => ω (a + k)) }

/-- Left shift on `ℤ → Fin d`. -/
def shiftSeq (ω : ℤ → Fin d) : ℤ → Fin d := fun k => ω (k + 1)

omit [NeZero d] in
lemma shiftSeq_mem_subshift {σ : ℕ → F.ι} {ω : ℤ → Fin d} (hω : ω ∈ SadicSubshift F σ) :
    shiftSeq ω ∈ SadicSubshift F σ := by
  intro a n
  have h1 := hω (a + 1) n
  convert h1 using 2
  ext k
  simp [shiftSeq]; ring

omit [NeZero d] in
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

end SadicGeomContext
end
end PisotSpec.AdelicSadic

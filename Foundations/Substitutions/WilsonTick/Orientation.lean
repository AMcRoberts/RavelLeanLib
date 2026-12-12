import YM.Wilson.Law
import Foundations.Substitutions.WilsonTick.Replica
import Foundations.Substitutions.WilsonTick.Blocked

/-! Orientation reduction of the actual periodic Wilson pair law.

Two replicas `U, U'` of the periodic Wilson configuration. At each link a bit `σ l` says which of the
two link values goes to copy 1 (`label U U' σ`); copy 2 is `label U' U σ = label U U' (σ + 1)`.

* `orientation`: `bare β (copy 1) · bare β (copy 2) = exp (∑_faces ∑_w J p w χ_w(σ))`, where
  `J p w` vanishes for odd `w` (`J_odd`: the two copies cancel odd characters) and for `w`
  reaching outside the links of the face `p` (`J_outside`).
* `pair_disintegration`: for the reference product measure and any positive bounded weight,
  `∫ W⊗W h = ∫ W⊗W · E_π[h | unordered pair]`, where `π(D) ∝ W⊗W(exch D q)` is the exact law of
  the orientations given the unordered pairs. `exch_label` identifies `exch D` with relabelling by
  the bits `out D`. So for the vendor's `prior` and `bare β`, the conditional orientation law is
  `∝ exp (∑ J χ)`, with the probability over the actual unordered replica pairs kept explicit.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset MeasureTheory Parity

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Fourier coefficients on bit vectors -/

section Fourier

variable {L : Type*} [Fintype L] [DecidableEq L]

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma add_eq_zero_iff_eq' (τ σ : L → ZMod 2) : τ + σ = 0 ↔ τ = σ := by
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    calc τ i = τ i + σ i + σ i := by rw [add_assoc, z2_add_self, add_zero]
      _ = σ i := by rw [this, zero_add]
  · rintro rfl; funext i; exact z2_add_self _

/-- Fourier coefficient. -/
def coeff (h : (L → ZMod 2) → ℝ) (w : L → ZMod 2) : ℝ :=
  (∑ σ, h σ * chi w σ) / 2 ^ Fintype.card L

lemma sum_chi_mul (v w : L → ZMod 2) :
    ∑ σ : L → ZMod 2, chi v σ * chi w σ = if v = w then (2 : ℝ) ^ Fintype.card L else 0 := by
  simp_rw [← chi_add, sum_chi, add_eq_zero_iff_eq']

/-- Coefficient of a single character. -/
lemma coeff_chi (v w : L → ZMod 2) : coeff (chi v) w = if v = w then 1 else 0 := by
  unfold coeff; rw [sum_chi_mul]; split_ifs <;> simp

lemma coeff_const (c : ℝ) (w : L → ZMod 2) :
    coeff (fun _ => c) w = if w = 0 then c else 0 := by
  unfold coeff
  rw [← mul_sum]
  have := sum_chi w
  simp_rw [this]
  split_ifs <;> simp

lemma coeff_add (h k : (L → ZMod 2) → ℝ) (w : L → ZMod 2) :
    coeff (fun σ => h σ + k σ) w = coeff h w + coeff k w := by
  unfold coeff; rw [← add_div]; congr 1; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma coeff_smul (c : ℝ) (h : (L → ZMod 2) → ℝ) (w : L → ZMod 2) :
    coeff (fun σ => c * h σ) w = c * coeff h w := by
  unfold coeff; rw [mul_div_assoc', mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring

lemma coeff_sum {α : Type*} (s : Finset α) (h : α → (L → ZMod 2) → ℝ) (w : L → ZMod 2) :
    coeff (fun σ => ∑ a ∈ s, h a σ) w = ∑ a ∈ s, coeff (h a) w := by
  unfold coeff; rw [← sum_div]; congr 1; simp_rw [sum_mul]; exact sum_comm

/-- Fourier inversion. -/
theorem fourier (h : (L → ZMod 2) → ℝ) (σ : L → ZMod 2) : h σ = ∑ w, coeff h w * chi w σ := by
  unfold coeff
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  have : ∀ τ : L → ZMod 2, ∑ w : L → ZMod 2, chi w τ * chi w σ = if τ = σ then 2 ^ Fintype.card L else 0 :=
    fun τ => by simp_rw [chi_comm _ τ, chi_comm _ σ]; exact sum_chi_mul τ σ
  simp_rw [this, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  field_simp

/-- The all-ones bit vector: flipping every orientation. -/
def ones : L → ZMod 2 := fun _ => 1

/-- A shift that preserves `h` and reverses the character kills the coefficient. -/
lemma coeff_shift (h : (L → ZMod 2) → ℝ) (e w : L → ZMod 2) (hh : ∀ σ, h (σ + e) = h σ)
    (hc : chi w e = -1) : coeff h w = 0 := by
  have key : ∑ σ, h σ * chi w σ = -∑ σ, h σ * chi w σ := by
    calc ∑ σ, h σ * chi w σ = ∑ σ, h (σ + e) * chi w (σ + e) :=
          (Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl).symm
      _ = -∑ σ, h σ * chi w σ := by
          simp_rw [hh, chi_add_right, hc, mul_neg_one, mul_neg, sum_neg_distrib]
  unfold coeff; rw [show ∑ σ, h σ * chi w σ = 0 by linarith, zero_div]

/-- Odd characters vanish for functions invariant under the global flip. -/
theorem coeff_even (h : (L → ZMod 2) → ℝ) (hs : ∀ σ, h (σ + ones) = h σ) (w : L → ZMod 2)
    (hw : ∑ i, w i = 1) : coeff h w = 0 :=
  coeff_shift h ones w hs (by unfold chi ones; simp only [mul_one, hw, sg_one])

/-- Characters reaching outside the support of `h` vanish. -/
theorem coeff_local (h : (L → ZMod 2) → ℝ) (P : Finset L)
    (hloc : ∀ σ σ', (∀ i ∈ P, σ i = σ' i) → h σ = h σ') (w : L → ZMod 2) (i : L) (hi : i ∉ P)
    (hwi : w i ≠ 0) : coeff h w = 0 := by
  have hw1 : w i = 1 := by rcases z2_cases (w i) with h | h; exacts [absurd h hwi, h]
  set e : L → ZMod 2 := Pi.single i 1
  have hc : chi w e = -1 := by
    simp only [chi, e, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, hw1, sg_one]
  have hh : ∀ σ, h (σ + e) = h σ := fun σ => hloc _ _ fun j hj => by
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [e, Pi.single_apply, this]
  have key : ∑ σ, h σ * chi w σ = -∑ σ, h σ * chi w σ := by
    calc ∑ σ, h σ * chi w σ = ∑ σ, h (σ + e) * chi w (σ + e) :=
          (Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl).symm
      _ = -∑ σ, h σ * chi w σ := by
          simp_rw [hh, chi_add_right, hc, mul_neg_one, mul_neg, sum_neg_distrib]
  unfold coeff; rw [show ∑ σ, h σ * chi w σ = 0 by linarith, zero_div]

end Fourier

/-! ### The actual Wilson pair weight -/

open YM YM.Lattice YM.Wilson

variable {G : Gauge} {n : Side}

/-- Copy 1 of the relabelled pair: bit `0` keeps `U l`, bit `1` takes `U' l`. -/
def label (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) : Config G n :=
  fun l => if σ l = 0 then U l else U' l

lemma label_flip (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) :
    label U U' (σ + ones) = label U' U σ := by
  funext l
  simp only [label, Pi.add_apply, ones]
  rcases z2_cases (σ l) with h | h <;> simp [h, z2_one_add, z2_one_ne]

/-- The links read by a walk. -/
def walkLinks (x : Four (Per n)) : Walk → Finset (Edge (Four (Per n)))
  | [] => ∅
  | d :: w => insert (d.used x) (walkLinks (x + d.vec) w)

lemma travel_label (U U' : Config G n) (σ σ' : Edge (Four (Per n)) → ZMod 2) :
    ∀ (w : Walk) (x : Four (Per n)), (∀ l ∈ walkLinks x w, σ l = σ' l) →
      travel (label U U' σ) x w = travel (label U U' σ') x w
  | [], _, _ => rfl
  | d :: w, x, h => by
    simp only [travel, Step.read, label]
    rw [h _ (mem_insert_self _ _),
      travel_label U U' σ σ' w (x + d.vec) fun l hl => h l (mem_insert_of_mem hl)]

/-- The (at most four) links of a face. -/
def faceLinks (p : Face (Per n)) : Finset (Edge (Four (Per n))) :=
  walkLinks p.1 (square p.2.val.1 p.2.val.2)

/-- Both copies' prices on one face, as a function of the orientation bits. -/
def faceTerm (U U' : Config G n) (p : Face (Per n)) (σ : Edge (Four (Per n)) → ZMod 2) : ℝ :=
  G.price (faceValue (label U U' σ) p) + G.price (faceValue (label U' U σ) p)

lemma faceTerm_flip (U U' : Config G n) (p : Face (Per n)) (σ : Edge (Four (Per n)) → ZMod 2) :
    faceTerm U U' p (σ + ones) = faceTerm U U' p σ := by
  have h2 : label U' U (σ + ones) = label U U' σ := by rw [label_flip]
  simp only [faceTerm, label_flip, h2, add_comm]

lemma faceTerm_local (U U' : Config G n) (p : Face (Per n)) (σ σ' : Edge (Four (Per n)) → ZMod 2)
    (h : ∀ l ∈ faceLinks p, σ l = σ' l) : faceTerm U U' p σ = faceTerm U U' p σ' := by
  simp only [faceTerm, faceValue, travel_label U U' σ σ' _ _ h, travel_label U' U σ σ' _ _ h]

lemma pair_energy (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) :
    energy (label U U' σ) + energy (label U' U σ) = ∑ p, faceTerm U U' p σ := by
  simp only [energy, faceTerm, sum_add_distrib]

/-- The orientation coefficients of one face. -/
def J (β : ℝ) (U U' : Config G n) (p : Face (Per n)) (w : Edge (Four (Per n)) → ZMod 2) : ℝ :=
  -β * coeff (faceTerm U U' p) w

/-- **Orientation reduction** of the actual Wilson pair weight. -/
theorem orientation (β : ℝ) (U U' : Config G n) (σ : Edge (Four (Per n)) → ZMod 2) :
    bare β (label U U' σ) * bare β (label U' U σ) =
      Real.exp (∑ p, ∑ w, J β U U' p w * chi w σ) := by
  rw [bare, bare, ← Real.exp_add, ← mul_add, pair_energy, mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [fourier (faceTerm U U' p) σ, mul_sum]
  exact sum_congr rfl fun w _ => by simp only [J]; ring

/-- The two copies cancel all odd characters. -/
theorem J_odd (β : ℝ) (U U' : Config G n) (p : Face (Per n)) (w : Edge (Four (Per n)) → ZMod 2)
    (hw : ∑ i, w i = 1) : J β U U' p w = 0 := by
  rw [J, coeff_even _ (faceTerm_flip U U' p) w hw, mul_zero]

/-- Only characters inside the face's links appear. -/
theorem J_outside (β : ℝ) (U U' : Config G n) (p : Face (Per n)) (w : Edge (Four (Per n)) → ZMod 2)
    (i : Edge (Four (Per n))) (hi : i ∉ faceLinks p) (hwi : w i ≠ 0) : J β U U' p w = 0 := by
  rw [J, coeff_local _ (faceLinks p) (faceTerm_local U U' p) w i hi hwi, mul_zero]

/-! ### Exact law of the orientations given the unordered pairs -/

section Pair

open Replica

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] (ν : Measure E)
  [IsProbabilityMeasure ν]

/-- The reference product of the two replicas. -/
def ref : Measure ((ι → E) × (ι → E)) := (Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)

/-- The pair weight. -/
def W2 (W : (ι → E) → ℝ) (q : (ι → E) × (ι → E)) : ℝ := W q.1 * W q.2

/-- Composition of two exchanges. -/
def cmp (D D' : Finset ι) : Finset ι := univ.filter fun p => (p ∈ D ↔ p ∈ D')

lemma exch_exch (D D' : Finset ι) (q : (ι → E) × (ι → E)) :
    exch D (exch D' q) = exch (cmp D D') q := by
  ext p <;> by_cases h : p ∈ D <;> by_cases h' : p ∈ D' <;> simp [exch, cmp, h, h']

lemma cmp_cmp (D D' : Finset ι) : cmp D (cmp D D') = D' := by
  ext p; by_cases h : p ∈ D <;> by_cases h' : p ∈ D' <;> simp [cmp, h, h']

lemma cmp_comm (D D' : Finset ι) : cmp D D' = cmp D' D := by
  ext p; simp [cmp, Iff.comm]

lemma exch_invol (D : Finset ι) (q : (ι → E) × (ι → E)) : exch D (exch D q) = q := by
  rw [exch_exch]
  have : cmp D D = univ := by ext p; simp [cmp]
  rw [this]; ext p <;> simp [exch]

/-- `∑_D F (exch D q)` is constant along exchanges. -/
lemma sum_exch_invariant {M : Type*} [AddCommMonoid M] (F : (ι → E) × (ι → E) → M)
    (D : Finset ι) (q : (ι → E) × (ι → E)) :
    ∑ D', F (exch D' (exch D q)) = ∑ D', F (exch D' q) := by
  simp_rw [exch_exch]
  let e : Finset ι ≃ Finset ι :=
    ⟨fun D' => cmp D' D, fun D' => cmp D' D,
      fun D' => by simp only; rw [cmp_comm (cmp D' D), cmp_comm D', cmp_cmp],
      fun D' => by simp only; rw [cmp_comm (cmp D' D), cmp_comm D', cmp_cmp]⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **Exact disintegration over orientations.** For a positive bounded measurable weight `W` and a
bounded measurable `h`, the `W⊗W`-integral of `h` equals that of its conditional average over
the orientations of the unordered pair, `∑_D W⊗W(exch D q) h(exch D q) / ∑_D W⊗W(exch D q)`. -/
theorem pair_disintegration (W : (ι → E) → ℝ) (hWm : Measurable W) (hWp : ∀ x, 0 < W x)
    {CW : ℝ} (hWb : ∀ x, W x ≤ CW) (h : (ι → E) × (ι → E) → ℝ) (hm : Measurable h) {C : ℝ}
    (hb : ∀ q, |h q| ≤ C) :
    ∫ q, W2 W q * h q ∂(ref ν) =
      ∫ q, W2 W q * ((∑ D, W2 W (exch D q) * h (exch D q)) / ∑ D, W2 W (exch D q)) ∂(ref ν) := by
  unfold ref
  set R := (Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν) with hR
  set V : (ι → E) × (ι → E) → ℝ := W2 W with hV
  have hV2p : ∀ q, 0 < V q := fun q => mul_pos (hWp _) (hWp _)
  have hV2m : Measurable V := (hWm.comp measurable_fst).mul (hWm.comp measurable_snd)
  have hV2b : ∀ q, V q ≤ CW * CW := fun q =>
    mul_le_mul (hWb _) (hWb _) (hWp _).le ((hWp q.1).le.trans (hWb _))
  set N : (ι → E) × (ι → E) → ℝ := fun q => ∑ D, V (exch D q) with hNdef
  have hNp : ∀ q, 0 < N q := fun q => sum_pos (fun D _ => hV2p _) univ_nonempty
  have hN : ∀ D q, N (exch D q) = N q := fun D q => sum_exch_invariant V D q
  have hle : ∀ D q, V (exch D q) ≤ N q := fun D q =>
    single_le_sum (f := fun D => V (exch D q)) (fun D _ => (hV2p _).le) (mem_univ D)
  have hem : ∀ D : Finset ι, Measurable (exch (E := E) D) := fun D => (exch_preserving ν D).measurable
  have hNm : Measurable N := Finset.measurable_sum _ fun D _ => hV2m.comp (hem D)
  -- each term of the conditional average
  set T : Finset ι → (ι → E) × (ι → E) → ℝ := fun D q => V q * V (exch D q) * h (exch D q) / N q with hT
  have hTm : ∀ D, Measurable (T D) := fun D =>
    ((hV2m.mul (hV2m.comp (hem D))).mul (hm.comp (hem D))).div hNm
  have hTb : ∀ D q, |T D q| ≤ CW * CW * C := fun D q => by
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb q)
    simp only [hT, abs_div, abs_mul, abs_of_pos (hV2p _), abs_of_pos (hNp q)]
    rw [div_le_iff₀ (hNp q)]
    calc V q * V (exch D q) * |h (exch D q)| ≤ CW * CW * C * V (exch D q) := by
          have := mul_le_mul (hV2b q) (hb (exch D q)) (abs_nonneg _) ((hV2p q).le.trans (hV2b q))
          nlinarith [hV2p (exch D q)]
      _ ≤ CW * CW * C * N q := by
          apply mul_le_mul_of_nonneg_left (hle D q)
          exact mul_nonneg ((hV2p q).le.trans (hV2b q)) hC
  have hTi : ∀ D, Integrable (T D) R := fun D =>
    Integrable.of_bound (hTm D).aestronglyMeasurable _ (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hTb D q)
  have hrhs : ∀ q, V q * ((∑ D, V (exch D q) * h (exch D q)) / ∑ D, V (exch D q)) = ∑ D, T D q :=
      fun q => by
    change _ = ∑ D, V q * V (exch D q) * h (exch D q) / ∑ D', V (exch D' q)
    rw [mul_div_assoc', mul_sum, sum_div]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hrhs]
  rw [integral_finsetSum _ fun D _ => hTi D]
  -- change variables in each term
  have hswap : ∀ D, ∫ q, T D q ∂ R = ∫ q, V q * h q * (V (exch D q) / N q) ∂ R := by
    intro D
    have hmp : MeasurePreserving (exch D) R R := exch_preserving ν D
    rw [← hmp.map_eq, integral_map (hem D).aemeasurable (hTm D).aestronglyMeasurable,
      hmp.map_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hT, exch_invol, hN]
    ring
  simp_rw [hswap]
  rw [← integral_finsetSum _ fun D _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only
    rw [← mul_sum, ← sum_div]
    change V q * h q = V q * h q * (N q / N q)
    rw [div_self (hNp q).ne', mul_one]
  · refine Integrable.of_bound ((((hV2m.mul hm).mul ((hV2m.comp (hem D)).div hNm))).aestronglyMeasurable)
      (CW * CW * C * 1) (Filter.Eventually.of_forall fun q => ?_)
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb q)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hV2p q),
      abs_of_pos (div_pos (hV2p _) (hNp q))]
    exact mul_le_mul (mul_le_mul (hV2b q) (hb q) (abs_nonneg _) ((hV2p q).le.trans (hV2b q)))
      ((div_le_one (hNp q)).2 (hle D q)) (div_pos (hV2p _) (hNp q)).le
      (mul_nonneg ((hV2p q).le.trans (hV2b q)) hC)

end Pair

/-- The bits of an exchange: `exch D` relabels by `out D` (`0` inside `D`, `1` outside). -/
def out (D : Finset (Edge (Four (Per n)))) : Edge (Four (Per n)) → ZMod 2 :=
  fun l => if l ∈ D then 0 else 1

lemma exch_label (D : Finset (Edge (Four (Per n)))) (q : Config G n × Config G n) :
    Replica.exch D q = (label q.1 q.2 (out D), label q.2 q.1 (out D)) := by
  ext l <;> by_cases h : l ∈ D <;> simp [Replica.exch, label, out, h, z2_one_ne]

/-- The conditional weight of the orientations `out D` of the actual Wilson pair. -/
theorem wilson_orientation_weight (β : ℝ) (D : Finset (Edge (Four (Per n))))
    (q : Config G n × Config G n) :
    bare β (Replica.exch D q).1 * bare β (Replica.exch D q).2 =
      Real.exp (∑ p, ∑ w, J β q.1 q.2 p w * chi w (out D)) := by
  rw [exch_label]; exact orientation β q.1 q.2 (out D)

/-- The pair disintegration for the vendor's prior and Wilson weight. -/
theorem wilson_pair_disintegration (β : ℝ) (h : Config G n × Config G n → ℝ) (hm : Measurable h)
    {C : ℝ} (hb : ∀ q, |h q| ≤ C) :
    ∫ q, bare β q.1 * bare β q.2 * h q ∂((prior G n).prod (prior G n)) =
      ∫ q, bare β q.1 * bare β q.2 *
        ((∑ D, Real.exp (∑ p, ∑ w, J β q.1 q.2 p w * chi w (out D)) * h (Replica.exch D q)) /
          ∑ D, Real.exp (∑ p, ∑ w, J β q.1 q.2 p w * chi w (out D))) ∂((prior G n).prod (prior G n)) := by
  obtain ⟨CW, hCW⟩ := isCompact_univ.exists_bound_of_continuousOn (bare_cont β (G := G) (n := n)).continuousOn
  have key := pair_disintegration (ι := Edge (Four (Per n))) G.probHaar (bare β) (measurable_bare β)
    (bare_pos β) (CW := CW) (fun x => (le_abs_self _).trans (by
      have := hCW x (Set.mem_univ _); rwa [Real.norm_eq_abs] at this)) h hm hb
  simp only [ref, W2] at key
  unfold prior
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [wilson_orientation_weight]

end

end Foundations.Substitutions.WilsonTick.Orient

import Foundations.Substitutions.WilsonTick.Periodic

/-! Chapman–Kolmogorov collapse of cyclic kernel integrals.

For a family of real kernels `K i` on a probability space (jointly measurable, `|K i| ≤ 1`):

* `seg_int`: integrating the interior points of a path gives the composed kernel `compF`;
* `cycle_int`: `∫ cycle K = ∫ x, compF K x x` (the whole circle is kept);
* `run_comp`: a run of `j+1` plain steps of `k` in front of a family `G` composes to
  `∫ w, kpow j x w · compF G w y`;
* `two_point_cycle`: with observables `A` at slice `0` and `B` at slice `s+1` on a circle of
  `s + r + 2` slices, `∫ cycle = ∫ x, A x ∫ w, kpow s x w · B w · kpow r w x`. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Real path product along `q`. -/
def rseg {j : ℕ} (K : Fin (j + 1) → X → X → ℝ) (q : Fin (j + 2) → X) : ℝ :=
  ∏ i : Fin (j + 1), K i (q i.castSucc) (q i.succ)

/-- Real cyclic product. -/
def rcyc {m : ℕ} (K : Fin m → X → X → ℝ) (p : Fin m → X) : ℝ :=
  ∏ i, K i (p i) (p (finRotate m i))

open YM.TimeKernel in
lemma rstarts {j : ℕ} (x : X) (a : Fin j → X) (K : Fin (j + 1) → X → X → ℝ) :
    rcyc K (Fin.cons x a) = rseg K (packet a x x) := by
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [packet, Fin.snoc_castSucc]
  congr 1
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ, Fin.snoc_eq_cons_rotate]

open YM.TimeKernel in
lemma rcut {j : ℕ} (x y : X) (K : Fin (j + 1 + 1) → X → X → ℝ) (p : Fin j → X) (v : X) :
    rseg K (packet (Fin.cons v p) x y) = K 0 x v * rseg (Fin.tail K) (packet p v y) := by
  rw [packet, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [rseg, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_castSucc, Fin.snoc_apply_zero]
  rfl

variable (μ) in
/-- Composition of a kernel family. -/
def compF : (m : ℕ) → (Fin (m + 1) → X → X → ℝ) → X → X → ℝ
  | 0, K => K 0
  | m + 1, K => fun x y => ∫ z, K 0 x z * compF m (Fin.tail K) z y ∂μ

/-- Kernel family hypotheses. -/
def Fam {m : ℕ} (K : Fin m → X → X → ℝ) : Prop :=
  ∀ i, Measurable (Function.uncurry (K i)) ∧ ∀ x y, |K i x y| ≤ 1

lemma Fam.tail {m : ℕ} {K : Fin (m + 1) → X → X → ℝ} (hK : Fam K) : Fam (Fin.tail K) :=
  fun i => hK i.succ

lemma abs_int_le_one {f : X → ℝ} (hf : ∀ z, |f z| ≤ 1) : |∫ z, f z ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun z =>
    (show ‖f z‖ ≤ 1 by simpa [Real.norm_eq_abs] using hf z))
  simpa [Real.norm_eq_abs] using this

lemma compF_fam : ∀ (m : ℕ) (K : Fin (m + 1) → X → X → ℝ), Fam K →
    Measurable (Function.uncurry (compF μ m K)) ∧ ∀ x y, |compF μ m K x y| ≤ 1
  | 0, K, hK => hK 0
  | m + 1, K, hK => by
    obtain ⟨hm, hb⟩ := compF_fam m (Fin.tail K) hK.tail
    have hF : Measurable fun q : (X × X) × X => K 0 q.1.1 q.2 * compF μ m (Fin.tail K) q.2 q.1.2 :=
      ((hK 0).1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    refine ⟨?_, fun x y => ?_⟩
    · exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    · show |∫ z, K 0 x z * compF μ m (Fin.tail K) z y ∂μ| ≤ 1
      exact abs_int_le_one fun z => by
        rw [abs_mul]
        exact mul_le_one₀ ((hK 0).2 x z) (abs_nonneg _) (hb z y)

/-- Integrate out the first coordinate of a product over `Fin (j+1)`. -/
lemma peel {j : ℕ} {F : (Fin (j + 1) → X) → ℝ} (hF : Measurable F) (hb : ∀ p, |F p| ≤ 1) :
    ∫ p, F p ∂(Measure.pi fun _ => μ) = ∫ z, ∫ a, F (Fin.cons z a) ∂(Measure.pi fun _ => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => X) 0
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0
  rw [← hp.symm.integral_comp' (g := F)]
  have he : ∀ q : X × (Fin j → X), e.symm q = Fin.cons q.1 q.2 := fun q => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  simp_rw [show ∀ q, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => X) 0).symm q =
    Fin.cons q.1 q.2 from he]
  have hm : Measurable fun q : X × (Fin j → X) => F (Fin.cons q.1 q.2) := by
    have : (fun q : X × (Fin j → X) => F (Fin.cons q.1 q.2)) = F ∘ e.symm := by
      funext q; simp [he q]
    rw [this]; exact hF.comp e.symm.measurable
  have hint : Integrable (fun q : X × (Fin j → X) => F (Fin.cons q.1 q.2))
      (μ.prod (Measure.pi fun _ : Fin j => μ)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      simpa [Real.norm_eq_abs] using hb _)
  exact integral_prod _ hint

open YM.TimeKernel in
lemma packet_meas {j : ℕ} (x y : X) (i : Fin (j + 2)) :
    Measurable fun a : Fin j → X => packet a x y i := by
  induction i using Fin.lastCases with
  | last => simp only [packet, Fin.snoc_last]; exact measurable_const
  | cast i =>
    simp only [packet, Fin.snoc_castSucc]
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply i

open YM.TimeKernel in
lemma rseg_fam {j : ℕ} {K : Fin (j + 1) → X → X → ℝ} (hK : Fam K) (x y : X) :
    Measurable (fun a : Fin j → X => rseg K (packet a x y)) ∧
      ∀ a : Fin j → X, |rseg K (packet a x y)| ≤ 1 := by
  refine ⟨Finset.measurable_prod _ fun i _ =>
    (hK i).1.comp ((packet_meas x y _).prodMk (packet_meas x y _)), fun a => ?_⟩
  unfold rseg
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => (hK i).2 _ _

open YM.TimeKernel in
/-- Integrating the interior points of a path gives the composed kernel. -/
theorem seg_int : ∀ (j : ℕ) (K : Fin (j + 1) → X → X → ℝ), Fam K → ∀ x y : X,
    ∫ a, rseg K (packet a x y) ∂(Measure.pi fun _ : Fin j => μ) = compF μ j K x y
  | 0, K, _, x, y => by
    rw [integral_unique]
    simp [rseg, packet, compF]
    rfl
  | j + 1, K, hK, x, y => by
    obtain ⟨hm, hb⟩ := rseg_fam hK x y
    rw [peel hm hb]
    show _ = ∫ z, K 0 x z * compF μ j (Fin.tail K) z y ∂μ
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [rcut]
    rw [integral_const_mul, seg_int j (Fin.tail K) hK.tail v y]

/-- The cyclic integral collapses to the trace of the composed kernel. -/
theorem cycle_int {m : ℕ} {K : Fin (m + 1) → X → X → ℝ} (hK : Fam K) :
    ∫ p, rcyc K p ∂(Measure.pi fun _ => μ) = ∫ x, compF μ m K x x ∂μ := by
  have hm : Measurable (rcyc K) :=
    Finset.measurable_prod _ fun i _ => by
      have hp : Measurable fun a : Fin (m + 1) → X => (a i, a (finRotate (m + 1) i)) := by fun_prop
      exact (hK i).1.comp hp
  have hb : ∀ p, |rcyc K p| ≤ 1 := fun p => by
    unfold rcyc; rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => (hK i).2 _ _
  rw [peel hm hb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rstarts]
  exact seg_int m K hK x x

/-! ### Runs of plain steps -/

/-- Prepend `j` copies of the kernel `k` to a family `G`. -/
def runCons (k : X → X → ℝ) {i : ℕ} : (j : ℕ) → (Fin (i + 1) → X → X → ℝ) → Fin (i + j + 1) → X → X → ℝ
  | 0, G => G
  | j + 1, G => Fin.cons k (runCons k j G)

variable {k : X → X → ℝ} {δ : ℝ}

lemma kpow_fam (hk : Bounds k δ) (j : ℕ) :
    Measurable (Function.uncurry (kpow μ k j)) ∧ ∀ x y, |kpow μ k j x y| ≤ 1 := by
  induction j with
  | zero => exact ⟨hk.meas.measurable, hk.abs_le_one⟩
  | succ j ih =>
    have hF : Measurable fun q : (X × X) × X => k q.1.1 q.2 * kpow μ k j q.2 q.1.2 :=
      (hk.meas.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.1.comp (measurable_snd.prodMk measurable_fst.snd))
    refine ⟨(hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, fun x y => ?_⟩
    show |∫ z, k x z * kpow μ k j z y ∂μ| ≤ 1
    exact abs_int_le_one fun z => by
      rw [abs_mul]; exact mul_le_one₀ (hk.abs_le_one x z) (abs_nonneg _) (ih.2 z y)

/-- A run of `j+1` plain steps composes to `kpow j`. -/
theorem run_comp (hk : Bounds k δ) {i : ℕ} {G : Fin (i + 1) → X → X → ℝ} (hG : Fam G) :
    ∀ (j : ℕ) (x y : X), compF μ (i + (j + 1)) (runCons k (j + 1) G) x y =
      ∫ w, kpow μ k j x w * compF μ i G w y ∂μ
  | 0, x, y => rfl
  | j + 1, x, y => by
    show ∫ z, k x z * compF μ (i + (j + 1)) (runCons k (j + 1) G) z y ∂μ = _
    simp_rw [run_comp hk hG j]
    obtain ⟨hgm, hgb⟩ := compF_fam (μ := μ) i G hG
    obtain ⟨hpm, hpb⟩ := kpow_fam (μ := μ) hk j
    have hint : Integrable (Function.uncurry fun z w => k x z * (kpow μ k j z w * compF μ i G w y))
        (μ.prod μ) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun q => ?_)
      · exact ((hk.meas.measurable.comp (measurable_const.prodMk measurable_fst)).mul
          (hpm.mul (hgm.comp (measurable_snd.prodMk measurable_const)))).aestronglyMeasurable
      · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (hk.abs_le_one _ _) (by positivity)
          (mul_le_one₀ (hpb _ _) (abs_nonneg _) (hgb _ _))
    calc ∫ z, k x z * ∫ w, kpow μ k j z w * compF μ i G w y ∂μ ∂μ
        = ∫ z, ∫ w, k x z * (kpow μ k j z w * compF μ i G w y) ∂μ ∂μ := by
          simp_rw [integral_const_mul]
      _ = ∫ w, ∫ z, k x z * (kpow μ k j z w * compF μ i G w y) ∂μ ∂μ :=
          integral_integral_swap hint
      _ = ∫ w, kpow μ k (j + 1) x w * compF μ i G w y ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          show _ = (∫ z, k x z * kpow μ k j z w ∂μ) * compF μ i G w y
          rw [← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- `kpow` is the composition of a constant family. -/
lemma compF_const : ∀ (j : ℕ) (x y : X), compF μ j (fun _ => k) x y = kpow μ k j x y
  | 0, _, _ => rfl
  | j + 1, x, y => by
    show ∫ z, k x z * compF μ j (fun _ => k) z y ∂μ = ∫ z, k x z * kpow μ k j z y ∂μ
    simp_rw [compF_const j]


/-! ### Two observables on the circle -/

/-- Prepend `j` empty observables (`1`) to an observable family. -/
def runObs {i : ℕ} : (j : ℕ) → (Fin (i + 1) → X → ℝ) → Fin (i + j + 1) → X → ℝ
  | 0, c => c
  | j + 1, c => Fin.cons (fun _ => 1) (runObs j c)

/-- `A` at slice `0`, `B` at slice `s+1`, nothing elsewhere, on `r + s + 2` slices. -/
def twoObs (A B : X → ℝ) (s r : ℕ) : Fin (r + s + 1 + 1) → X → ℝ :=
  Fin.cons A (runObs s (Fin.cons B fun (_ : Fin r) _ => 1))

lemma runObs_kernel (k : X → X → ℝ) {i : ℕ} (c : Fin (i + 1) → X → ℝ) (G : Fin (i + 1) → X → X → ℝ)
    (hG : ∀ t x y, c t x * k x y = G t x y) :
    ∀ (j : ℕ) t x y, runObs j c t x * k x y = runCons k j G t x y
  | 0, t, x, y => hG t x y
  | j + 1, t, x, y => by
    induction t using Fin.cases with
    | zero => simp [runObs, runCons]
    | succ t => simpa [runObs, runCons] using runObs_kernel k c G hG j t x y

lemma twoObs_kernel (A B : X → ℝ) (k : X → X → ℝ) (s r : ℕ) (t : Fin (r + s + 1 + 1)) (x y : X) :
    twoObs A B s r t x * k x y =
      (Fin.cons (fun x y => A x * k x y)
        (runCons k s (Fin.cons (fun x y => B x * k x y) fun (_ : Fin r) => k)) :
          Fin (r + s + 1 + 1) → X → X → ℝ) t x y := by
  induction t using Fin.cases with
  | zero => rfl
  | succ t =>
    simp only [twoObs, Fin.cons_succ]
    refine runObs_kernel k _ _ (fun t x y => ?_) s t x y
    induction t using Fin.cases with
    | zero => rfl
    | succ t => simp

lemma runObs_prod {r : ℕ} (B : X → ℝ) :
    ∀ (s : ℕ) (z : Fin (r + s + 1) → X),
      ∏ i, runObs s (Fin.cons B fun (_ : Fin r) _ => 1) i (z i) = B (z ⟨s, by omega⟩)
  | 0, z => by simp [runObs, Fin.prod_univ_succ]
  | s + 1, z => by
    rw [Fin.prod_univ_succ]
    simp only [runObs, Fin.cons_zero, Fin.cons_succ, one_mul]
    exact runObs_prod B s (fun i => z i.succ)

lemma twoObs_prod (A B : X → ℝ) (s r : ℕ) (z : Fin (r + s + 1 + 1) → X) :
    ∏ i, twoObs A B s r i (z i) = A (z 0) * B (z ⟨s + 1, by omega⟩) := by
  rw [Fin.prod_univ_succ]
  simp only [twoObs, Fin.cons_zero, Fin.cons_succ]
  rw [runObs_prod B s (fun i => z i.succ)]
  rfl

lemma compF_obs {k : X → X → ℝ} (B : X → ℝ) :
    ∀ (r : ℕ) (w y : X), compF μ r (Fin.cons (fun x y => B x * k x y) fun (_ : Fin r) => k) w y =
      B w * kpow μ k r w y
  | 0, _, _ => rfl
  | r + 1, w, y => by
    show ∫ z, B w * k w z * compF μ r (fun _ => k) z y ∂μ = B w * ∫ z, k w z * kpow μ k r z y ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [compF_const]; ring)

lemma runCons_fam {k : X → X → ℝ} (hk : Bounds k δ) {i : ℕ} {G : Fin (i + 1) → X → X → ℝ}
    (hG : Fam G) : ∀ j, Fam (runCons k j G)
  | 0 => hG
  | j + 1 => fun t => by
    induction t using Fin.cases with
    | zero => exact ⟨hk.meas.measurable, hk.abs_le_one⟩
    | succ t => exact runCons_fam hk hG j t

lemma obsk_fam (hk : Bounds k δ) {A : X → ℝ} (hA : Measurable A) (hA1 : ∀ x, |A x| ≤ 1) :
    Measurable (Function.uncurry fun x y => A x * k x y) ∧ ∀ x y, |A x * k x y| ≤ 1 :=
  ⟨(hA.comp measurable_fst).mul hk.meas.measurable, fun x y => by
    rw [abs_mul]; exact mul_le_one₀ (hA1 x) (abs_nonneg _) (hk.abs_le_one x y)⟩

/-- Chapman–Kolmogorov collapse of the two-observable cycle, with both segments of the circle kept. -/
theorem two_point_cycle (hk : Bounds k δ) {A B : X → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA1 : ∀ x, |A x| ≤ 1) (hB1 : ∀ x, |B x| ≤ 1) (s r : ℕ) :
    ∫ p, rcyc (fun t x y => twoObs A B s r t x * k x y) p ∂(Measure.pi fun _ => μ) =
      ∫ x, A x * ∫ w, kpow μ k s x w * (B w * kpow μ k r w x) ∂μ ∂μ := by
  set G : Fin (r + 1) → X → X → ℝ := Fin.cons (fun x y => B x * k x y) fun (_ : Fin r) => k
  have hG : Fam G := fun t => by
    induction t using Fin.cases with
    | zero => exact obsk_fam hk hB hB1
    | succ t => exact ⟨hk.meas.measurable, hk.abs_le_one⟩
  have hF : Fam (Fin.cons (fun x y => A x * k x y) (runCons k s G) :
      Fin (r + s + 1 + 1) → X → X → ℝ) := fun t => by
    induction t using Fin.cases with
    | zero => exact obsk_fam hk hA hA1
    | succ t => exact runCons_fam hk hG s t
  have e : (fun t x y => twoObs A B s r t x * k x y) =
      (Fin.cons (fun x y => A x * k x y) (runCons k s G) : Fin (r + s + 1 + 1) → X → X → ℝ) := by
    funext t x y; exact twoObs_kernel A B k s r t x y
  rw [e, cycle_int hF]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have h1 : compF μ (r + s + 1) (Fin.cons (fun x y => A x * k x y) (runCons k s G)) x x =
      A x * compF μ (r + (s + 1)) (runCons k (s + 1) G) x x := by
    show ∫ z, A x * k x z * compF μ (r + s) (runCons k s G) z x ∂μ =
      A x * ∫ z, k x z * compF μ (r + s) (runCons k s G) z x ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [h1, run_comp hk hG s x x]
  refine congrArg (A x * ·) (integral_congr_ae (Eventually.of_forall fun w => ?_))
  show kpow μ k s x w * compF μ r (Fin.cons (fun x y => B x * k x y) fun (_ : Fin r) => k) w x = _
  rw [compF_obs B r]

variable {l : ℝ} {h : X → ℝ}

/-- Vacuum form of the collapsed two-point cycle:
`l^(s+r+2) ∫∫ π(dx) π(dw) A x B w dens s x w dens r w x`, written against `μ ⊗ μ`. -/
theorem two_point_vacuum (hG : Ground μ k l h) (A B : X → ℝ) (s r : ℕ) :
    ∫ x, A x * ∫ w, kpow μ k s x w * (B w * kpow μ k r w x) ∂μ ∂μ =
      l ^ (s + r + 2) * ∫ x, ∫ w, (h x ^ 2 / ∫ z, h z ^ 2 ∂μ) * (h w ^ 2 / ∫ z, h z ^ 2 ∂μ) *
        (A x * B w * dens μ k l h s x w * dens μ k l h r w x) ∂μ ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hW := (hG.sq_int_pos (μ := μ)).ne'
  rw [hG.kpow_eq s x w, hG.kpow_eq r w x]
  field_simp
  ring

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel Doeblin

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

lemma runObs_cont {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {i : ℕ}
    {c : Fin (i + 1) → X → ℝ} (hc : ∀ t, Continuous (c t)) :
    ∀ (j : ℕ) t, Continuous (runObs j c t)
  | 0, t => hc t
  | j + 1, t => by
    induction t using Fin.cases with
    | zero => exact continuous_const
    | succ t => exact runObs_cont hc j t

lemma twoObs_cont {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {A B : X → ℝ}
    (hA : Continuous A) (hB : Continuous B) (s r : ℕ) (t : Fin (r + s + 1 + 1)) :
    Continuous (twoObs A B s r t) := by
  induction t using Fin.cases with
  | zero => exact hA
  | succ t =>
    refine runObs_cont (fun t => ?_) s t
    induction t using Fin.cases with
    | zero => exact hB
    | succ t => exact continuous_const

/-- Periodic Wilson two-point function, collapsed by Chapman–Kolmogorov, with both arcs of the
circle kept: for `A` at time `t` and `B` at time `t + s + 1` on a circle of `n = s + r + 2` slices,

`Z ⟨A(X_t) B(X_{t+s+1})⟩ = λⁿ ∫∫ π(dx) π(dw) A x B w dens_s(x,w) dens_r(w,x)`. -/
theorem wilson_two_point (hβ : 0 ≤ β) {A B : Leaf G a n → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hA1 : ∀ x, |A x| ≤ 1) (hB1 : ∀ x, |B x| ≤ 1) (s r : ℕ) (hn : r + s + 1 + 1 = n.val)
    (t : Per n) :
    let μ := trans n G a
    let h := top μ (heatR a β)
    let l := lam μ (heatR (G := G) a β)
    let W := ∫ z, h z ^ 2 ∂μ
    (partition G n β : ℂ) * moment β (fun U => ((A (leaves a U t).1 : ℝ) : ℂ) *
        ((B (leaves a U (t + ((s + 1 : ℕ) : Per n))).1 : ℝ) : ℂ)) =
      ((l ^ (s + r + 2) * ∫ x, ∫ w, (h x ^ 2 / W) * (h w ^ 2 / W) *
        (A x * B w * dens μ (heatR a β) l h s x w * dens μ (heatR a β) l h r w x) ∂μ ∂μ : ℝ) : ℂ) := by
  intro μ h l W
  have hk := slab_bounds (a := a) (G := G) (n := n) hβ
  have hp := slice_pairing (a := a) (G := G) β (m := r + s + 1) hn
    (fun i x => ((twoObs A B s r i x : ℝ) : ℂ))
    (fun i => Complex.continuous_ofReal.comp (twoObs_cont hA hB s r i)) t
  have hmom : (fun U => ∏ i : Fin (r + s + 1 + 1),
      ((twoObs A B s r i (leaves a U (t + ((i : ℕ) : Per n))).1 : ℝ) : ℂ)) =
      fun U => ((A (leaves a U t).1 : ℝ) : ℂ) * ((B (leaves a U (t + ((s + 1 : ℕ) : Per n))).1 : ℝ) : ℂ) := by
    funext U
    rw [← Complex.ofReal_prod, twoObs_prod A B s r (fun i => (leaves a U (t + ((i : ℕ) : Per n))).1)]
    simp
  rw [hmom] at hp
  rw [hp]
  have hcyc : ∀ p : Fin (r + s + 1 + 1) → Leaf G a n,
      cycle (fun i x y => ((twoObs A B s r i x : ℝ) : ℂ) * heat a β x y) p =
        ((rcyc (fun i x y => twoObs A B s r i x * heatR a β x y) p : ℝ) : ℂ) := fun p => by
    simp only [cycle, rcyc, heat_eq, Complex.ofReal_prod, Complex.ofReal_mul]
  simp_rw [hcyc]
  rw [integral_complex_ofReal, two_point_cycle hk hA.measurable hB.measurable hA1 hB1 s r,
    two_point_vacuum (heat_ground hβ) A B s r]

end

end Foundations.Substitutions.WilsonTick

import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedRoutes

/-! Exact odds for separating contours in a single paired Wilson history. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient Doeblin
open scoped ENNReal BigOperators
noncomputable section

/-- Signed loss of an odd observable under an exchange with log-likelihood cost (A). -/
def contourOdds (A : ℝ) : ℝ :=
  (1 - Real.exp (-A)) / (1 + Real.exp (-A))

theorem continuous_contourOdds : Continuous contourOdds := by
  unfold contourOdds
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro A
  positivity

theorem abs_contourOdds_le (A : ℝ) :
    |contourOdds A| ≤ 1 - Real.exp (-|A|) := by
  by_cases h : 0 ≤ A
  · have hr := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
    rw [contourOdds, abs_of_nonneg h,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity))]
    apply div_le_self (sub_nonneg.mpr hr)
    linarith [Real.exp_pos (-A)]
  · have hr := Real.exp_le_one_iff.mpr (le_of_lt (lt_of_not_ge h))
    have hp := Real.exp_pos A
    rw [contourOdds, abs_of_neg (lt_of_not_ge h), neg_neg, Real.exp_neg]
    have e : (1 - (Real.exp A)⁻¹) / (1 + (Real.exp A)⁻¹) =
        -((1 - Real.exp A)/(1 + Real.exp A)) := by
      have hsum : 1 + Real.exp A ≠ 0 := by positivity
      have hinv : 1 + (Real.exp A)⁻¹ ≠ 0 := by positivity
      field_simp
      ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity))]
    apply div_le_self (sub_nonneg.mpr hr)
    linarith

/-- The mean of the log charges gives a lower bound on the sum of
their individual payments. -/
theorem contour_payment_sum_ge_of_mean {J : Type*} (cuts : Finset J) (hc : cuts.Nonempty)
    (B : J → ℝ) :
    (cuts.card : ℝ) * Real.exp (-((∑ j ∈ cuts,B j)/(cuts.card : ℝ))) ≤
      ∑ j ∈ cuts, Real.exp (-B j) := by
  let L := (cuts.card : ℝ)
  let M := (∑ j ∈ cuts, B j)/L
  have L0 : 0 < L := by
    unfold L
    exact_mod_cast hc.card_pos
  have pt (j) : Real.exp (-M)*(1+M-B j) ≤ Real.exp (-B j) := by
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M-B j)) (Real.exp_pos (-M)).le
    rw [← Real.exp_add, show -M+(M-B j) = -B j by ring] at t
    simpa only [show (M-B j)+1 = 1+M-B j by ring] using t
  have h := Finset.sum_le_sum fun j (_ : j ∈ cuts) => pt j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  have e : M * L = ∑ j ∈ cuts, B j := div_mul_cancel₀ _ L0.ne'
  change Real.exp (-M)*(L*(1+M) - ∑ j ∈ cuts, B j) ≤ _ at h
  rw [← e, show L*(1+M)-M*L = L by ring, mul_comm] at h
  exact h

/-- A bound on the mean price pays for the entire collection of
separating contours. The scalar estimate uses each contour once. -/
theorem abs_contourOdds_product_le {J : Type*} (cuts : Finset J) (hc : cuts.Nonempty)
    (A B : J → ℝ) (price : ∀ j ∈ cuts, |A j| ≤ B j) :
    |∏ j ∈ cuts, contourOdds (A j)| ≤
      Real.exp (-((cuts.card : ℝ) * Real.exp (-((∑ j ∈ cuts, B j)/(cuts.card : ℝ))))) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ cuts, Real.exp (-Real.exp (-B j)) := Finset.prod_le_prod
      (fun _ _ => abs_nonneg _) (fun j hj => by
        have h := Real.exp_le_exp.mpr (neg_le_neg (price j hj))
        exact (abs_contourOdds_le _).trans ((sub_le_sub_left h 1).trans
          (by linarith only [Real.add_one_le_exp (-Real.exp (-B j))])))
    _ = Real.exp (-(∑ j ∈ cuts, Real.exp (-B j))) := by
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (contour_payment_sum_ge_of_mean cuts hc B))

private theorem odd_exchange_integral {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d g A : X → ℝ}
    (db : BM d) (gb : BM g) (Am : Measurable A)
    (T : X → X) (pres : MeasurePreserving T μ μ)
    (odd : ∀ x, g (T x) = -g x)
    (cost : ∀ x, A (T x) = - A x)
    (weight : ∀ x, d (T x) = Real.exp (- A x) * d x) :
    (∫ x, d x*g x ∂μ) = ∫ x, d x*g x*contourOdds (A x) ∂μ := by
  let r := fun x => Real.exp (- A x)
  let H := fun x => d x * g x * (r x / (1+r x))
  have rpos (x) : 0 < r x := Real.exp_pos _
  have rm : Measurable r := Am.neg.exp
  have frac : BM (fun x => r x / (1+r x)) := by
    refine ⟨rm.div (measurable_const.add rm),1,fun x => ?_⟩
    have h : 0 < 1 + r x := by linarith [rpos x]
    rw [abs_of_nonneg (div_nonneg (rpos x).le h.le)]
    exact (div_le_one h).mpr (by linarith)
  have Hb : BM H := (db.mul gb).mul frac
  have Hodd (x) : H (T x) = -H x := by
    have e : r (T x) = (r x)⁻¹ := by simp [r,cost,Real.exp_neg]
    have w : d (T x) = r x * d x := weight x
    have hp : r x ≠ 0 := (rpos x).ne'
    have hq : 1 + r x ≠ 0 := by linarith [rpos x]
    have hr : 1 + (r x)⁻¹ ≠ 0 := by have := inv_pos.mpr (rpos x); linarith
    dsimp [H]
    rw [e,w,odd]
    rw [show (1 + (r x)⁻¹) = (1+r x)/r x by field_simp [hp]; ring]
    field_simp [hp,hq]
  have move : (∫ x, H (T x) ∂μ) = ∫ x, H x ∂μ := by
    rw [← integral_map pres.measurable.aemeasurable Hb.1.aestronglyMeasurable, pres.map_eq]
  simp_rw [Hodd, integral_neg] at move
  have zero : (∫ x, H x ∂μ) = 0 := by linarith
  have point (x) : d x*g x*contourOdds (A x) = d x*g x - 2*H x := by
    change d x*g x*((1-r x)/(1+r x)) = d x*g x - 2*(d x*g x*(r x/(1+r x)))
    have h : 1 + r x ≠ 0 := by linarith [rpos x]
    field_simp
    ring
  simp_rw [point]
  rw [integral_sub (db.mul gb).int (Hb.int.const_mul _), integral_const_mul, zero, mul_zero,
    sub_zero]

set_option maxHeartbeats 800000 in
/-- Each fresh cut changes the odd readout and holds all charges already inserted
fixed. This gives the exact signed product, with the original history density. -/
theorem integral_eq_contourOdds_product {X J : Type*} [MeasurableSpace X] [Nonempty X] [DecidableEq J]
    {μ : Measure X} [IsProbabilityMeasure μ] {d g : X → ℝ}
    (db : BM d) (gb : BM g) (cuts : Finset J)
    (A : J → X → ℝ) (T : J → X → X)
    (Am : ∀ j ∈ cuts, Measurable (A j))
    (pres : ∀ j ∈ cuts, MeasurePreserving (T j) μ μ)
    (odd : ∀ j ∈ cuts, ∀ x, g (T j x) = -g x)
    (weight : ∀ j ∈ cuts, ∀ x, d (T j x) = Real.exp (-A j x)*d x)
    (cost : ∀ j ∈ cuts, ∀ x, A j (T j x) = -A j x)
    (other : ∀ i ∈ cuts, ∀ j ∈ cuts, i ≠ j → ∀ x, A i (T j x) = A i x) :
    (∫ x, d x*g x ∂μ) = ∫ x, d x*g x*(∏ j ∈ cuts, contourOdds (A j x)) ∂μ := by
  let c := fun j x => contourOdds (A j x)
  have cb (j) (hj : j ∈ cuts) : BM (c j) :=
    ⟨continuous_contourOdds.measurable.comp (Am j hj),1,fun x =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)⟩
  have prodB (D : Finset J) (sub : D ⊆ cuts) : BM (fun x => ∏ j ∈ D, c j x) := by
    induction D using Finset.induction_on with
    | empty => simpa using (BM.const (X := X) 1)
    | @insert j D hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact (cb j (sub (Finset.mem_insert_self _ _))).mul
        (ih fun k hk => sub (Finset.mem_insert_of_mem hk))
  have step (D : Finset J) (sub : D ⊆ cuts) :
      (∫ x, d x*g x ∂μ) = ∫ x, d x*(g x*(∏ j ∈ D, c j x)) ∂μ := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert j D hj ih =>
      have jd := sub (Finset.mem_insert_self j D)
      have ds : D ⊆ cuts := fun k hk => sub (Finset.mem_insert_of_mem hk)
      let G := fun x => g x * ∏ k ∈ D, c k x
      have fixed (x) : (∏ k ∈ D, c k (T j x)) = ∏ k ∈ D, c k x := by
        apply Finset.prod_congr rfl
        intro k hk
        exact congrArg contourOdds (other k (ds hk) j jd (fun e => hj (e ▸ hk)) x)
      have go (x) : G (T j x) = -G x := by simp [G,odd j jd,fixed]
      rw [ih ds, odd_exchange_integral db (gb.mul (prodB D ds)) (Am j jd) (T j)
        (pres j jd) go (cost j jd) (weight j jd)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change d x * (g x * ∏ k ∈ D, c k x) * c j x = d x * (g x * ∏ k ∈ insert j D, c k x)
        rw [Finset.prod_insert hj]
        ring
  simpa only [mul_assoc] using step cuts (fun _ h => h)

/-- Ordered insertion only asks each new exchange to keep the earlier
charges fixed. This permits choosing its frame from the held interior
even if an earlier exchange would change that frame. -/
theorem integral_eq_ordered_contourOdds_product {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d g : X → ℝ} (db : BM d) (gb : BM g)
    (N : ℕ) (A : ℕ → X → ℝ) (T : ℕ → X → X)
    (Am : ∀ j < N, Measurable (A j))
    (pres : ∀ j < N, MeasurePreserving (T j) μ μ)
    (odd : ∀ j < N, ∀ x, g (T j x) = -g x)
    (weight : ∀ j < N, ∀ x, d (T j x) = Real.exp (-A j x)*d x)
    (cost : ∀ j < N, ∀ x, A j (T j x) = -A j x)
    (earlier : ∀ i j, i < j → j < N → ∀ x, A i (T j x) = A i x) :
    (∫ x, d x*g x ∂μ) = ∫ x, d x*g x*(∏ j ∈ Finset.range N, contourOdds (A j x)) ∂μ := by
  let C := fun r x => ∏ j ∈ Finset.range r, contourOdds (A j x)
  have cb (r : ℕ) (hr : r ≤ N) : BM (C r) := by
    have abs1 (j : ℕ) (hj : j ∈ Finset.range r) (x : X) : |contourOdds (A j x)| ≤ 1 :=
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_pos _).le)
    refine ⟨Finset.measurable_prod _ (fun j hj =>
      continuous_contourOdds.measurable.comp (Am j ((Finset.mem_range.mp hj).trans_le hr))),1,fun x => ?_⟩
    unfold C
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j hj => abs1 j hj x)
  have eq (r : ℕ) (hr : r ≤ N) : (∫ x, d x*g x ∂μ) = ∫ x, d x*(g x*C r x) ∂μ := by
    induction r with
    | zero => simp [C]
    | succ r ih =>
      have h : r < N := hr
      have fixed (x) : C r (T r x) = C r x := by
        unfold C
        exact Finset.prod_congr rfl fun j hj => congrArg contourOdds
          (earlier j r (Finset.mem_range.mp hj) h x)
      have go (x) : g (T r x)*C r (T r x) = -(g x*C r x) := by
        rw [fixed,odd r h,neg_mul]
      rw [ih h.le, odd_exchange_integral db (gb.mul (cb r h.le)) (Am r h) (T r)
        (pres r h) go (cost r h) (weight r h)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [C,Finset.prod_range_succ,mul_assoc])
  simpa only [mul_assoc] using eq N le_rfl

variable {a : Axis} {n : Side} {N : ℕ}

/-- The Wilson transfer readout admits the exact product of its separating
contour odds. Every charge uses the physical direct and crossed weights
at the straddling interactions of that contour. -/
theorem wilson_pinned_read_eq_contourOdds_product {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) {J : Type*} [DecidableEq J] (cuts : Finset J)
    (R : J → Finset (PinnedLink N a n)) (i : Fin (N+1)) (S : Finset (Tile a n))
    (safe : ∀ j ∈ cuts, Disjoint (R j) (pinnedDisagreement N p))
    (cover : ∀ j ∈ cuts, ∀ e ∈ S, (i,e) ∈ R j)
    (apart : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k →
      Disjoint (pinnedCutInteractions (R j)) (pinnedCutInteractions (R k)))
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y) :
    let ν := trans n SUtwo a
    let μ := Measure.pi (fun _ : Fin N => ν.prod ν)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let node := fun q => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
    let g := fun q => f (node q).1 - f (node q).2
    (∫ q, d q*g q ∂μ) = ∫ q, d q*g q *
      (∏ j ∈ cuts, contourOdds (pinnedContourLogAction β p q (R j))) ∂μ := by
  intro ν μ d node g
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have nodeM : Measurable node := by
    unfold node
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have gb : BM g := (Replica.bm_comp fb nodeM.fst).sub (Replica.bm_comp fb nodeM.snd)
  exact integral_eq_contourOdds_product db gb cuts
    (fun j q => pinnedContourLogAction β p q (R j)) (fun j => exchangePinnedHistory (R j))
    (fun j _ => (pinned_contour_log_action_continuous hβ p (R j)).measurable)
    (fun j _ => exchangePinnedHistory_preserving (R j))
    (fun j hj q => pinnedSliceRead_exchange p q (R j) (safe j hj) i S (cover j hj) f localRead)
    (fun j hj q => pinned_contour_log_density hβ p q (R j) (safe j hj))
    (fun j hj q => pinned_contour_log_action_exchange β p q (R j) (safe j hj))
    (fun j hj k hk ne q => pinned_contour_log_action_other_exchange β p q (R j) (R k)
      (safe k hk) (apart j hj k hk ne))

/-- Grow one layer by admitting every link of each interaction already
touched by the current region. All plaquette members enter together. -/
def pinnedContourGrow (R : Finset (PinnedLink N a n)) : Finset (PinnedLink N a n) := by
  classical
  exact R ∪ Finset.univ.filter (fun v => ∃ k : PinnedInteraction N a n,
    v ∈ pinnedInteractionSupport k ∧ ∃ u ∈ pinnedInteractionSupport k, u ∈ R)

def pinnedStencilShell (i : Fin (N+1)) (S : Finset (Tile a n)) :
    ℕ → Finset (PinnedLink N a n)
  | 0 => pinnedSliceContour i S
  | r+1 => pinnedContourGrow (pinnedStencilShell i S r)

theorem pinned_stencil_shell_mono (i : Fin (N+1)) (S : Finset (Tile a n)) :
    Monotone (pinnedStencilShell i S) := by
  apply monotone_nat_of_le_succ
  intro r v hv
  exact Finset.mem_union_left _ hv

theorem pinned_stencil_shell_contains (i : Fin (N+1)) (S : Finset (Tile a n))
    (r : ℕ) (e : Tile a n) (he : e ∈ S) : (i,e) ∈ pinnedStencilShell i S r :=
  pinned_stencil_shell_mono i S (Nat.zero_le r)
    ((mem_pinned_slice_contour i i S e).mpr ⟨rfl,he⟩)

private theorem pinned_interaction_time_step {k : PinnedInteraction N a n}
    {u v : PinnedLink N a n} (hu : u ∈ pinnedInteractionSupport k)
    (hv : v ∈ pinnedInteractionSupport k) : u.1.val ≤ v.1.val+1 := by
  rcases k with _ | ⟨j,e|f|f⟩
  · obtain ⟨_,_,eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_,_,ev⟩ := Finset.mem_image.mp hv
    have eu' : Fin.last N = u.1 := congrArg Prod.fst eu
    have ev' : Fin.last N = v.1 := congrArg Prod.fst ev
    have eq := eu'.symm.trans ev'
    exact Nat.le_succ_of_le (congrArg Fin.val eq).le
  · have a : u = (j.castSucc,e) ∨ u = (j.succ,e) := by
      simpa [pinnedInteractionSupport] using hu
    have b : v = (j.castSucc,e) ∨ v = (j.succ,e) := by
      simpa [pinnedInteractionSupport] using hv
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  · obtain ⟨_,_,eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_,_,ev⟩ := Finset.mem_image.mp hv
    have eu' : j.castSucc = u.1 := congrArg Prod.fst eu
    have ev' : j.castSucc = v.1 := congrArg Prod.fst ev
    have eq := eu'.symm.trans ev'
    exact Nat.le_succ_of_le (congrArg Fin.val eq).le
  · obtain ⟨_,_,eu⟩ := Finset.mem_image.mp hu
    obtain ⟨_,_,ev⟩ := Finset.mem_image.mp hv
    have eu' : j.succ = u.1 := congrArg Prod.fst eu
    have ev' : j.succ = v.1 := congrArg Prod.fst ev
    have eq := eu'.symm.trans ev'
    exact Nat.le_succ_of_le (congrArg Fin.val eq).le

/-- Shell growth respects the time direction of the native plaquettes.
Spatial plaquettes and the vacuum factor occupy one slice each. -/
theorem pinned_stencil_shell_time_bound (i : Fin (N+1)) (S : Finset (Tile a n))
    (r : ℕ) {v : PinnedLink N a n} (hv : v ∈ pinnedStencilShell i S r) :
    i.val ≤ v.1.val+r ∧ v.1.val ≤ i.val+r := by
  classical
  induction r generalizing v with
  | zero =>
    rcases v with ⟨t,e⟩
    have eq := ((mem_pinned_slice_contour i t S e).mp hv).1
    simp [eq]
  | succ r ih =>
    change v ∈ pinnedContourGrow (pinnedStencilShell i S r) at hv
    rcases Finset.mem_union.mp hv with old|fresh
    · obtain ⟨lo,hi⟩ := ih old
      omega
    · obtain ⟨_,k,hv',u,hu',hu⟩ := Finset.mem_filter.mp fresh
      obtain ⟨lo,hi⟩ := ih hu
      have step₁ := pinned_interaction_time_step hu' hv'
      have step₂ := pinned_interaction_time_step hv' hu'
      omega

/-- An interaction straddles at most one shell. By the next layer
its entire support has entered, including all four plaquette members. -/
theorem pinned_stencil_shells_apart (i : Fin (N+1)) (S : Finset (Tile a n))
    {r s : ℕ} (ne : r ≠ s) :
    Disjoint (pinnedCutInteractions (pinnedStencilShell i S r))
      (pinnedCutInteractions (pinnedStencilShell i S s)) := by
  classical
  have step (r s : ℕ) (lt : r < s) :
      Disjoint (pinnedCutInteractions (pinnedStencilShell i S r))
        (pinnedCutInteractions (pinnedStencilShell i S s)) := by
    apply Finset.disjoint_left.mpr
    intro k hr hs
    obtain ⟨_,⟨u,hu,entry⟩,_⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,_,v,hv,outside⟩ := Finset.mem_filter.mp hs
    apply outside
    apply pinned_stencil_shell_mono i S lt
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hv,u,hu,entry⟩)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact step r s lt
  · exact (step s r gt).symm


/-- A straddler is contained in the next shell. Once the preceding
shell is fixed, it lies wholly beyond that shell on its two sides. -/
theorem pinned_stencil_shell_support_between (i : Fin (N+1)) (S : Finset (Tile a n))
    {r : ℕ} {k : PinnedInteraction N a n}
    (hk : k ∈ pinnedCutInteractions (pinnedStencilShell i S r))
    {v : PinnedLink N a n} (hv : v ∈ pinnedInteractionSupport k) :
    v ∈ pinnedStencilShell i S (r+1) ∧
      ∀ s, s < r → v ∉ pinnedStencilShell i S s := by
  classical
  obtain ⟨_,⟨u,hu,inside⟩,z,hz,outside⟩ := Finset.mem_filter.mp hk
  refine ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hv,u,hu,inside⟩),?_⟩
  intro s lt h
  apply outside
  apply pinned_stencil_shell_mono i S lt
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hz,v,hv,h⟩)

theorem pinned_stencil_shell_parent_and_vacuum (i : Fin (N+1)) (S : Finset (Tile a n))
    {r : ℕ} (past : r < i.val) (future : i.val+r < N) (p : WilsonSlicePair a n) :
    Disjoint (pinnedStencilShell i S r) (pinnedDisagreement N p) ∧
      (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions (pinnedStencilShell i S r) := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hm hd
    have zero := (Finset.mem_filter.mp hd).2.1
    have lo := (pinned_stencil_shell_time_bound i S r hm).1
    rw [zero] at lo
    simp only [Fin.val_zero,zero_add] at lo
    exact (not_le_of_gt past) lo
  · apply pinned_vacuum_off_contour _ (.inr fun e hm => ?_)
    have hi := (pinned_stencil_shell_time_bound i S r hm).2
    exact (not_le_of_gt future) hi


/-- A spatial box on the integer cover, translated and projected
to the physical torus. -/
def WilsonRowBox (b : Row a n) (r : ℕ) (x : Row a n) : Prop :=
  ∃ z : Flat a → ℤ, (∀ i, |z i| ≤ (r : ℤ)) ∧ x = b+fun i => (z i : Per n)

private theorem wilson_row_box_mono {b x : Row a n} {r s : ℕ}
    (h : r ≤ s) (box : WilsonRowBox b r x) : WilsonRowBox b s x := by
  obtain ⟨z,bound,eq⟩ := box
  exact ⟨z,fun i => (bound i).trans (by exact_mod_cast h),eq⟩

theorem wilson_row_box_local_step {b x y : Row a n} {r : ℕ}
    (inside : WilsonRowBox b r x) (d : Flat a → ℤ)
    (step : ∀ i, |d i| ≤ 1) (eq : y = x+fun i => (d i : Per n)) :
    WilsonRowBox b (r+1) y := by
  obtain ⟨z,cap,hz⟩ := inside
  refine ⟨z+d,?_ ,?_⟩
  · intro i
    change |z i+d i| ≤ ((r+1 : ℕ) : ℤ)
    exact (abs_add_le _ _).trans (by simpa using add_le_add (cap i) (step i))
  · rw [eq,hz]
    funext i
    simp [Int.cast_add,add_assoc]

/-- The larger coordinate box contains the entire interaction support
of every link held by the smaller one. The temporal buffer is one
slice and the spatial buffer covers both endpoints of a free link. -/
theorem pinned_box_growth_subset (times largerTimes : Finset (Fin (N+1)))
    (box largerBox : Flat a → Finset (Per n)) (buffer : Fin.last N ∉ times)
    (time : ∀ t ∈ times, ∀ u : Fin (N+1), u.val ≤ t.val+1 → t.val ≤ u.val+1 → u ∈ largerTimes)
    (space : ∀ d x, x ∈ box d → ∀ z : ℤ, |z| ≤ 2 → x+(z : Per n) ∈ largerBox d) :
    pinnedContourGrow (pinnedBoxRegion times box) ⊆ pinnedBoxRegion largerTimes largerBox := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with old|fresh
  · obtain ⟨_,vt,l,r⟩ := Finset.mem_filter.mp old
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,time v.1 vt v.1 (by omega) (by omega),?_,?_⟩
    · intro d
      simpa using space d _ (l d) 0 (by norm_num)
    · intro d
      simpa using space d _ (r d) 0 (by norm_num)
  · obtain ⟨_,k,hv',u,hu',hu⟩ := Finset.mem_filter.mp fresh
    obtain ⟨_,ut,left,_⟩ := Finset.mem_filter.mp hu
    have hvac : k ≠ .inl () := by
      intro eq
      subst k
      obtain ⟨e,_,he⟩ := Finset.mem_image.mp hu'
      have endTime : u.1 = Fin.last N := (congrArg Prod.fst he).symm
      rw [endTime] at ut
      exact buffer ut
    obtain ⟨z,zl,eq⟩ := pinned_local_interaction_row_displacement hvac hu' hv'
    have here (d : Flat a) : v.2.1 d = u.2.1 d+(z d : Per n) := congrFun eq d
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      time u.1 ut v.1 (pinned_interaction_time_step hv' hu') (pinned_interaction_time_step hu' hv'),?_,?_⟩
    · intro d
      rw [here]
      exact space d _ (left d) (z d) ((zl d).trans (by norm_num))
    · intro d
      by_cases h : v.2.2 = d
      · have z2 : |z d+1| ≤ 2 := (abs_add_le _ _).trans (by simp; linarith only [zl d])
        simpa only [forward,Pi.add_apply,Pi.single_apply,h,if_true,here,Int.cast_add,Int.cast_one,add_assoc]
          using space d _ (left d) (z d+1) z2
      · simpa only [forward,Pi.add_apply,Pi.single_apply,Ne.symm h,if_false,add_zero,here]
          using space d _ (left d) (z d) ((zl d).trans (by norm_num))

/-- A box with a one-slice time buffer beyond its held region has a
three-slice Gibbs window at every exterior cut address. -/
theorem pinned_box_cut_time_buffer (times : Finset (Fin (N+1)))
    (box : Flat a → Finset (Per n))
    (time : ∀ t ∈ times, 1 < t.val ∧ t.val+1 < N) :
    ∀ i ∈ pinnedCutInteractions (pinnedBoxRegion times box), ∀ v ∈ pinnedInteractionSupport i,
      0 < v.1.val ∧ v.1.val < N := by
  classical
  intro i hi v hv
  obtain ⟨u,hu,inside⟩ := (Finset.mem_filter.mp hi).2.1
  obtain ⟨lo,hi⟩ := time u.1 (Finset.mem_filter.mp inside).2.1
  have l := pinned_interaction_time_step hu hv
  have h := pinned_interaction_time_step hv hu
  omega

/-- Two layers of growth put every earlier cut member strictly away
from the next straddling interactions, on either side of the cut. -/
theorem pinned_cut_member_outside_earlier_growth
    (Q R : Finset (PinnedLink N a n)) (buffer : pinnedContourGrow (pinnedContourGrow Q) ⊆ R)
    (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R)
    (v : PinnedLink N a n) (hv : v ∈ pinnedInteractionSupport i) :
    v ∉ pinnedContourGrow Q := by
  classical
  intro old
  obtain ⟨w,hw,outside⟩ := (Finset.mem_filter.mp hi).2.2
  apply outside
  exact buffer (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, i,hw,v,hv,old⟩))

/-- Taking every other cut of a one-layer schedule keeps the two
layers needed to refresh its held as well as its free incidences. -/
theorem pinned_even_schedule_two_layers (R : ℕ → Finset (PinnedLink N a n))
    (step : ∀ r, pinnedContourGrow (R r) ⊆ R (r+1)) {i j : ℕ} (lt : i < j) :
    pinnedContourGrow (pinnedContourGrow (R (2*i))) ⊆ R (2*j) := by
  classical
  have mono : Monotone (pinnedContourGrow (N := N) (a := a) (n := n)) := by
    intro X Y sub v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact Finset.mem_union_left _ (sub h)
    · obtain ⟨h₀,k,hv,u,hu,inside⟩ := Finset.mem_filter.mp h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h₀,k,hv,u,hu,sub inside⟩)
  have ordered : Monotone R := monotone_nat_of_le_succ fun r v hv =>
    step r (Finset.mem_union_left _ hv)
  exact (mono (step (2*i))).trans ((step (2*i+1)).trans (ordered (by omega : 2*i+1+1 ≤ 2*j)))

/-- Before reaching the terminal slice, each shell layer expands the
observable's spatial box by at most one on the integer cover. -/
theorem pinned_stencil_shell_spatial_box (i : Fin (N+1)) (S : Finset (Tile a n))
    (b : Row a n) (R : ℕ) (seed : ∀ e ∈ S, WilsonRowBox b R e.1)
    (r : ℕ) (room : i.val+r ≤ N) {v : PinnedLink N a n}
    (hv : v ∈ pinnedStencilShell i S r) : WilsonRowBox b (R+r) v.2.1 := by
  classical
  induction r generalizing v with
  | zero =>
    rcases v with ⟨t,e⟩
    simpa only [add_zero] using seed e ((mem_pinned_slice_contour i t S e).mp hv).2
  | succ r ih =>
    change v ∈ pinnedContourGrow (pinnedStencilShell i S r) at hv
    rcases Finset.mem_union.mp hv with old|fresh
    · exact wilson_row_box_mono (by omega) (ih (by omega) old)
    · obtain ⟨_,k,hv',u,hu',hu⟩ := Finset.mem_filter.mp fresh
      have hvac : k ≠ .inl () := by
        intro eq
        subst k
        obtain ⟨e,_,he⟩ := Finset.mem_image.mp hu'
        have t : u.1 = Fin.last N := (congrArg Prod.fst he).symm
        have bound := (pinned_stencil_shell_time_bound i S r hu).2
        rw [t,Fin.val_last] at bound
        omega
      obtain ⟨d,cap,eq⟩ := pinned_local_interaction_row_displacement hvac hu' hv'
      exact wilson_row_box_local_step (ih (by omega) hu) d cap eq

/-- Bounded representatives of a coordinate agree while the box has
diameter below the period. -/
private theorem wilson_integer_row_chart_unique (n : Side) (r : ℕ)
    (thin : 2*r < n.val) {x y : Flat a → ℤ}
    (hx : ∀ i, |x i| ≤ (r : ℤ)) (hy : ∀ i, |y i| ≤ (r : ℤ))
    (eq : ∀ i, (x i : Per n) = (y i : Per n)) : x = y := by
  funext i
  have dv : (n.val : ℤ) ∣ x i-y i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,eq,sub_self])
  have small : |x i-y i| ≤ (2*r : ℕ) := by
    refine (abs_sub _ _).trans ?_
    push_cast
    linarith only [hx i,hy i]
  obtain ⟨k,hk⟩ := dv
  by_contra neq
  have nz : k ≠ 0 := by
    intro z
    apply neq
    rw [z,mul_zero,sub_eq_zero] at hk
    exact hk
  have p : 1 ≤ |k| := by have := abs_pos.mpr nz; omega
  have q := mul_le_mul_of_nonneg_left p (Int.natCast_nonneg n.val)
  rw [hk,abs_mul,abs_of_nonneg (Int.natCast_nonneg n.val)] at small
  linarith only [q,small,(show ((2*r : ℕ) : ℤ) < n.val by exact_mod_cast thin)]

/-- Every member of every straddling interaction lies in one faithful
integer chart. A native unit displacement between chart members
has the same integer displacement. This includes exterior members,
not just the links held inside the shell. -/
theorem pinned_stencil_shell_straddling_integer_chart
    (i : Fin (N+1)) (S : Finset (Tile a n)) (b : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox b R e.1) (room : i.val+r < N)
    (thin : 2*(R+r+2) < n.val) :
    let F := (pinnedCutInteractions (pinnedStencilShell i S r)).biUnion pinnedInteractionSupport
    ∃ lift : {v // v ∈ F} → Flat a → ℤ,
      (∀ v, (∀ j, |lift v j| ≤ (R+r+1 : ℕ)) ∧
        v.1.2.1 = b+fun j => (lift v j : Per n)) ∧
      ∀ v w (d : Flat a → ℤ), (∀ j, |d j| ≤ 1) →
        w.1.2.1 = v.1.2.1+ (fun j => (d j : Per n)) →
        lift w = lift v+d := by
  classical
  intro F
  have boxes (v : {v // v ∈ F}) : WilsonRowBox b (R+r+1) v.1.2.1 := by
    obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp v.2
    have inside := (pinned_stencil_shell_support_between i S hk hv).1
    simpa only [Nat.add_assoc] using
      pinned_stencil_shell_spatial_box i S b R seed (r+1) (by omega) inside
  choose lift cap proj using boxes
  refine ⟨lift,fun v => ⟨cap v,proj v⟩,?_⟩
  intro v w d hd eq
  apply wilson_integer_row_chart_unique n (R+r+2) thin
  · intro j
    exact (cap w j).trans (by exact_mod_cast (show R+r+1 ≤ R+r+2 by omega))
  · intro j
    change |lift v j+d j| ≤ _
    exact (abs_add_le _ _).trans (by
      have h := add_le_add (cap v j) (hd j)
      push_cast at h ⊢
      linarith only [h])
  · intro j
    have e := congrFun (calc
      _ = w.1.2.1 := (proj w).symm
      _ = _ := eq
      _ = _ := by rw [proj v]) j
    change b j+(lift w j : Per n) =
      b j+(lift v j : Per n)+(d j : Per n) at e
    change (lift w j : Per n) = ((lift v j+d j : ℤ) : Per n)
    rw [Int.cast_add]
    exact add_left_cancel (by simpa only [add_assoc] using e)


/-- The lower corner of the lifted box gives one ordered chart for
both sides of every interaction at the cut. All its spatial members
are nonwrapping edges. -/
theorem pinned_stencil_shell_nonwrapping_base
    (i : Fin (N+1)) (S : Finset (Tile a n)) (b : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox b R e.1) (room : i.val+r < N)
    (thin : 2*(R+r+1)+1 < n.val) :
    ∃ b₀ : Row a n, ∀ k ∈ pinnedCutInteractions (pinnedStencilShell i S r),
      ∀ v ∈ pinnedInteractionSupport k, ∀ d : Flat a,
        (v.2.1 d-b₀ d).val ≤ 2*(R+r+1) ∧ (v.2.1 d-b₀ d).val+1 < n.val := by
  classical
  let B := R+r+1
  let b₀ : Row a n := fun d => b d-(B : Per n)
  refine ⟨b₀,?_⟩
  intro k hk v hv d
  have inside := (pinned_stencil_shell_support_between i S hk hv).1
  obtain ⟨z,cap,h⟩ := pinned_stencil_shell_spatial_box i S b R seed (r+1) (by omega) inside
  let m := (z d+B).toNat
  have bot : 0 ≤ z d+(B : ℤ) := by
    have lo := (abs_le.mp (cap d)).1
    push_cast at lo ⊢
    dsimp [B]
    linarith
  have value : (m : ℤ) = z d+(B : ℤ) := Int.toNat_of_nonneg bot
  have top : m ≤ 2*B := by
    have hi := (abs_le.mp (cap d)).2
    dsimp [B] at value ⊢
    push_cast at value hi
    omega
  have cast : v.2.1 d-b₀ d = (m : Per n) := by
    have eq := congrFun h d
    change v.2.1 d = b d+(z d : Per n) at eq
    have val := congrArg (fun x : ℤ => (x : Per n)) value
    simp only [Int.cast_natCast,Int.cast_add] at val
    rw [eq,val]
    dsimp [b₀]
    abel
  have lt : m+1 < n.val := by dsimp [B] at top; omega
  rw [cast,ZMod.val_natCast_of_lt (by omega : m < n.val)]
  exact ⟨top,lt⟩


/-- A closed chain of local moves among straddling members has zero
integer displacement, regardless of its length. Winding cannot occur
even if the local return repeatedly revisits the same members. -/
theorem pinned_stencil_shell_closed_motion_zero
    (i : Fin (N+1)) (S : Finset (Tile a n)) (b : Row a n) (R r : ℕ)
    (seed : ∀ e ∈ S, WilsonRowBox b R e.1) (room : i.val+r < N)
    (thin : 2*(R+r+2) < n.val) :
    let F := (pinnedCutInteractions (pinnedStencilShell i S r)).biUnion pinnedInteractionSupport
    ∀ (m : ℕ) (v : ℕ → {v // v ∈ F}) (d : ℕ → Flat a → ℤ),
      v m = v 0 →
      (∀ t < m, (∀ j, |d t j| ≤ 1) ∧
        (v (t+1)).1.2.1 = (v t).1.2.1+(fun j => (d t j : Per n))) →
      (∑ t ∈ Finset.range m,d t) = 0 := by
  classical
  intro F m v d closed steps
  obtain ⟨lift,_,he⟩ := pinned_stencil_shell_straddling_integer_chart i S b R r seed room thin
  have prefixSum (k : ℕ) (hk : k ≤ m) :
      lift (v k) = lift (v 0)+(∑ t ∈ Finset.range k,d t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := steps k hk
      rw [he (v k) (v (k+1)) (d k) h.1 h.2, ih (Nat.le_of_succ_le hk), Finset.sum_range_succ,
        add_assoc]
  have h := prefixSum m le_rfl
  rw [closed] at h
  funext j
  have hj := congrFun h j
  change lift (v 0) j = lift (v 0) j + (∑ t ∈ Finset.range m, d t) j at hj
  change (∑ t ∈ Finset.range m, d t) j = 0
  omega

/-- The mass left after the first (r) contours. The next conditional cost
is averaged against this original history law weighted by its survival. -/
def contourSurvival {X : Type*} (B : ℕ → X → ℝ) (r : ℕ) (x : X) : ℝ :=
  ∏ j ∈ Finset.range r, (1 - Real.exp (-B j x))

/-- The product of all earlier survival factors is already determined
by the paired field inside the current shell. An exterior conditional
estimate therefore applies with this weight kept fixed. -/
theorem pinned_shell_survival_inner_local (β : ℝ)
    (p p' : WilsonSlicePair a n) (q q' : Fin N → WilsonSlicePair a n)
    (i : Fin (N+1)) (S : Finset (Tile a n)) (r : ℕ) (past : r ≤ i.val) (future : i.val+r ≤ N)
    (agree : ∀ v ∈ pinnedStencilShell i S r, pinnedHistoryLink p q v = pinnedHistoryLink p' q' v) :
    contourSurvival (fun j (q : Fin N → WilsonSlicePair a n) =>
      pinnedContourThermalBudget β p q (pinnedStencilShell i S j)) r q =
    contourSurvival (fun j (q : Fin N → WilsonSlicePair a n) =>
      pinnedContourThermalBudget β p' q (pinnedStencilShell i S j)) r q' := by
  classical
  unfold contourSurvival
  apply Finset.prod_congr rfl
  intro j hj
  have lt := Finset.mem_range.mp hj
  have outer := pinned_stencil_shell_parent_and_vacuum i S (lt.trans_le past)
    (show i.val+j < N by omega) p
  congr 3
  apply pinned_contour_thermal_budget_congr_history β p p' q q' _ outer.2
  intro k hk v hv
  obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hk
  apply agree
  apply pinned_stencil_shell_mono i S lt
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hv,u,hu,inside⟩)

theorem contour_paid_mass_from_mean {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W B : X → ℝ} (wb : BM W) (bb : BM B)
    (w0 : ∀ x, 0 ≤ W x) {C : ℝ}
    (mean : (∫ x, W x*B x ∂μ) ≤ C*(∫ x, W x ∂μ)) :
    Real.exp (-C)*(∫ x, W x ∂μ) ≤ ∫ x, W x*Real.exp (-B x) ∂μ := by
  have expB : BM (fun x => Real.exp (-B x)) := by
    obtain ⟨U, hU⟩ := bb.2
    refine ⟨bb.1.neg.exp, Real.exp U, fun x => ?_⟩
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hU x))
  let e := Real.exp (-C)
  have point (x) : e*((1+C)*W x-W x*B x) ≤ W x*Real.exp (-B x) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (C-B x))
      (mul_nonneg (Real.exp_pos (-C)).le (w0 x))
    have a : Real.exp (C-B x) * (Real.exp (-C) * W x) = W x*Real.exp (-B x) := by
      rw [← mul_assoc, ← Real.exp_add, show C-B x + -C = -B x by ring, mul_comm]
    rw [a] at h
    calc
      _ = (C-B x+1)*(Real.exp (-C)*W x) := by dsimp [e]; ring
      _ ≤ _ := h
  have int := integral_mono (μ := μ)
    (((wb.int.const_mul (1+C)).sub (wb.mul bb).int).const_mul e) (wb.mul expB).int point
  change (∫ x, e*((1+C)*W x-W x*B x) ∂μ) ≤ _ at int
  rw [integral_const_mul, integral_sub (wb.int.const_mul (1+C)) (wb.mul bb).int,
    integral_const_mul] at int
  have pay := mul_le_mul_of_nonneg_left mean (Real.exp_pos (-C)).le
  unfold e at int
  linarith only [int, pay]

/-- Each cut removes its own certified fraction of the mass that
survived the earlier cuts. The measure and all earlier weights are
kept fixed in the recurrence. -/
theorem integral_survival_product_le_of_paid_mass {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (q : ℕ → X → ℝ) (N : ℕ) (δ : ℕ → ℝ)
    (δ1 : ∀ j < N, δ j ≤ 1) (qm : ∀ j < N, Measurable (q j))
    (q0 : ∀ j < N, ∀ x, 0 ≤ q j x) (q1 : ∀ j < N, ∀ x, q j x ≤ 1) :
    let W := fun j x => ∏ i ∈ Finset.range j,q i x
    (∀ j < N, δ j*(∫ x,W j x ∂μ) ≤ ∫ x,W j x*(1-q j x) ∂μ) →
    (∫ x,W N x ∂μ) ≤ ∏ j ∈ Finset.range N,(1-δ j) := by
  intro W paid
  have w0 (r : ℕ) (hr : r ≤ N) (x : X) : 0 ≤ W r x :=
    Finset.prod_nonneg fun j hj => q0 j ((Finset.mem_range.mp hj).trans_le hr) x
  have wb (r : ℕ) (hr : r ≤ N) : BM (W r) := by
    refine ⟨Finset.measurable_prod _ (fun j hj => qm j ((Finset.mem_range.mp hj).trans_le hr)),1,fun x => ?_⟩
    rw [abs_of_nonneg (w0 r hr x)]
    exact Finset.prod_le_one (fun j hj => q0 j ((Finset.mem_range.mp hj).trans_le hr) x)
      (fun j hj => q1 j ((Finset.mem_range.mp hj).trans_le hr) x)
  have bound (r : ℕ) (hr : r ≤ N) : (∫ x,W r x ∂μ) ≤ ∏ j ∈ Finset.range r,(1-δ j) := by
    induction r with
    | zero => simp [W]
    | succ r ih =>
      have h : r < N := hr
      have recut (x : X) : W r x*(1-q r x) = W r x-W (r+1) x := by
        have step : W (r+1) x = W r x*q r x := by
          unfold W
          rw [Finset.prod_range_succ]
        rw [step,mul_sub,mul_one]
      have loss := paid r h
      simp_rw [recut] at loss
      rw [integral_sub (wb r h.le).int (wb (r+1) hr).int] at loss
      have next : (∫ x,W (r+1) x ∂μ) ≤ (∫ x,W r x ∂μ)*(1-δ r) := by
        linarith only [loss]
      rw [Finset.prod_range_succ]
      exact next.trans (mul_le_mul_of_nonneg_right (ih h.le) (sub_nonneg.mpr (δ1 r h)))
  exact bound N le_rfl

/-- The paid rates add across cuts, even when later weights depend
on all earlier responses. -/
theorem integral_ordered_odds_survival_le_exp_of_paid_mass {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (A : ℕ → X → ℝ) (N : ℕ) (C : ℕ → ℝ)
    (C0 : ∀ j < N, 0 ≤ C j) (Am : ∀ j < N, Measurable (A j)) :
    let W := fun j x => ∏ i ∈ Finset.range j, |contourOdds (A i x)|
    (∀ j < N, (∫ x,W j x ∂μ)*Real.exp (-C j) ≤ ∫ x,W j x*(1-|contourOdds (A j x)|) ∂μ) →
    (∫ x,W N x ∂μ) ≤ Real.exp (-(∑ j ∈ Finset.range N,Real.exp (-C j))) := by
  intro W paid
  have bound := integral_survival_product_le_of_paid_mass (μ := μ)
    (fun j x => |contourOdds (A j x)|) N (fun j => Real.exp (-C j))
    (fun j hj => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (C0 j hj)))
    (fun j hj => (continuous_contourOdds.measurable.comp (Am j hj)).abs)
    (fun _ _ _ => abs_nonneg _)
    (fun j _ x => (abs_contourOdds_le (A j x)).trans (sub_le_self _ (Real.exp_pos _).le))
    (fun j hj => by rw [mul_comm]; exact paid j hj)
  refine bound.trans ?_
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_le_prod (fun j hj => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (C0 j (Finset.mem_range.mp hj))))) (fun j _ => ?_)
  linarith only [Real.add_one_le_exp (-Real.exp (-C j))]

/-- The integrated common weight pays for the next removal on the
histories that have survived so far. -/
theorem contour_survival_le_pow_of_paid_mass {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (B : ℕ → X → ℝ) (N : ℕ) {δ : ℝ} (δ1 : δ ≤ 1)
    (bb : ∀ j < N, BM (B j)) (B0 : ∀ j < N, ∀ x, 0 ≤ B j x)
    (paid : ∀ j < N, δ*(∫ x, contourSurvival B j x ∂μ) ≤
      ∫ x, contourSurvival B j x * Real.exp (-B j x) ∂μ) :
    (∫ x, contourSurvival B N x ∂μ) ≤ (1-δ)^N := by
  let q := fun j x => 1-Real.exp (-B j x)
  have h0 (j) (hj : j < N) (x) : 0 ≤ q j x :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (B0 j hj x)))
  have h := integral_survival_product_le_of_paid_mass (μ := μ) q N (fun _ => δ)
    (fun _ _ => δ1) (fun j hj => measurable_const.sub (bb j hj).1.neg.exp) h0
    (fun _ _ _ => sub_le_self _ (Real.exp_pos _).le)
  have pays (j : ℕ) (hj : j < N) : δ*(∫ x,contourSurvival B j x ∂μ) ≤
      ∫ x,contourSurvival B j x*(1-q j x) ∂μ := by
    simpa only [q,sub_sub_cancel] using paid j hj
  simpa only [q,contourSurvival,Finset.prod_const,Finset.card_range] using h pays

/-- A bound on the mean charge is one way to pay for the next removal. -/
theorem contour_survival_le_pow {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (B : ℕ → X → ℝ) (N : ℕ) {C : ℝ} (C0 : 0 ≤ C)
    (bb : ∀ j < N, BM (B j)) (B0 : ∀ j < N, ∀ x, 0 ≤ B j x)
    (mean : ∀ j < N, (∫ x, contourSurvival B j x * B j x ∂μ) ≤
      C*(∫ x, contourSurvival B j x ∂μ)) :
    (∫ x, contourSurvival B N x ∂μ) ≤ (1-Real.exp (-C))^N := by
  have Wb (r) (hr : r < N) : BM (contourSurvival B r) := by
    refine ⟨Finset.measurable_prod _ (fun j hj =>
      measurable_const.sub (bb j ((Finset.mem_range.mp hj).trans hr)).1.neg.exp),1,fun x => ?_⟩
    unfold contourSurvival
    rw [abs_of_nonneg (Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (B0 j ((Finset.mem_range.mp hj).trans hr) x))))]
    exact Finset.prod_le_one
      (fun j hj => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (B0 j ((Finset.mem_range.mp hj).trans hr) x))))
      (fun _ _ => sub_le_self _ (Real.exp_pos _).le)
  apply contour_survival_le_pow_of_paid_mass B N (Real.exp_le_one_iff.mpr (neg_nonpos.mpr C0)) bb B0
  intro r hr
  exact contour_paid_mass_from_mean (Wb r hr) (bb r hr)
    (fun x => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (B0 j ((Finset.mem_range.mp hj).trans hr) x)))) (mean r hr)

/-- Members of a native interaction are at most one recorded time step apart. -/
theorem pinned_interaction_time_le_succ {k : PinnedInteraction N a n}
    {u v : PinnedLink N a n} (hu : u ∈ pinnedInteractionSupport k)
    (hv : v ∈ pinnedInteractionSupport k) : u.1.val ≤ v.1.val+1 :=
  pinned_interaction_time_step hu hv

end
end Foundations.Substitutions.WilsonTick

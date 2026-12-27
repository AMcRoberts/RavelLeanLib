import Foundations.Substitutions.SpectralBridge.AlmostPeriodicFlow
import Foundations.Substitutions.PhysicalFields.CompactOriginalPhysicalSource

/-! Tile-start observables on the actual physical tiling space.

For a label and a compactly supported continuous weight, the weighted sum over tile
starts of that label is continuous on the whole physical tiling space. Countably many
of them separate tilings, so the compact space is metrizable. A change of the sum
under the flow is bounded by the number of mismatched tile starts. -/

namespace SpectralBridge.HullObservables

set_option linter.unusedSectionVars false

open Foundations Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory Topology

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : A → List A} {ell : A → ℝ}

/-- The labelled tile starts of a physical tiling. -/
def tiles : PhysicalTiling σ ell → Set (ℝ × A) := Quotient.lift tileSet fun _ _ h => h

theorem tiles_injective : Function.Injective (tiles (σ := σ) (ell := ell)) := by
  intro T S h
  induction T using Quotient.inductionOn with
  | h C =>
    induction S using Quotient.inductionOn with
    | h D => exact Quotient.sound h

theorem flow_tiles (s : ℝ) (T : PhysicalTiling σ ell) (x : ℝ) (a : A) :
    (x,a) ∈ tiles ((physicalFlow σ ell).act s T) ↔ (x+s,a) ∈ tiles T := by
  induction T using Quotient.inductionOn with
  | h C =>
    change (x,a) ∈ tileSet (PhysicalWordRealization.translate (-s) C) ↔ (x+s,a) ∈ tileSet C
    rw [tileSet_translate]
    constructor
    · rintro ⟨p,hp,e⟩
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only at e₁ e₂
      have : p = (x+s,a) := Prod.ext (by simp only; linarith) e₂
      rwa [← this]
    · intro h
      exact ⟨(x+s,a),h,Prod.ext (by simp) rfl⟩

theorem starts_finite (T : PhysicalTiling σ ell) (a : A) (lo hi : ℝ) :
    {s : ℝ | (s,a) ∈ tiles T ∧ lo ≤ s ∧ s ≤ hi}.Finite := by
  induction T using Quotient.inductionOn with
  | h C =>
    refine ((windowIndices_finite C lo (hi+1)).image C.endpoint).subset ?_
    rintro s ⟨⟨i,hi'⟩,h₁,h₂⟩
    have e := congrArg Prod.fst hi'
    simp only at e
    refine ⟨i,⟨by linarith,?_⟩,e⟩
    have := C.increasing (show i < i+1 by omega)
    linarith

/-- Indicator of a label, as a continuous weight on the discrete alphabet. -/
noncomputable def ind (a b : A) : ℝ := if b = a then 1 else 0

/-- Weighted sum over tile starts of one label. -/
noncomputable def obsC (a : A) (h : ℝ → ℝ) (C : Configuration σ ell) : ℝ := ∑ᶠ i : ℤ, ind a (C.label i) * h (C.endpoint i)

theorem obsC_eq (a : A) (h : ℝ → ℝ) (C : Configuration σ ell) :
    obsC a h C = ∑ᶠ (s : ℝ) (_ : s ∈ {s : ℝ | (s,a) ∈ tileSet C}), h s := by
  have set : {s : ℝ | (s,a) ∈ tileSet C} = C.endpoint '' {i | C.label i = a} := by
    ext s
    constructor
    · rintro ⟨i,e⟩
      exact ⟨i,congrArg Prod.snd e,congrArg Prod.fst e⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,Prod.ext rfl hi⟩
  rw [set, finsum_mem_image C.increasing.injective.injOn]
  unfold obsC
  refine finsum_congr fun i => ?_
  unfold ind
  by_cases e : C.label i = a
  · rw [if_pos e, one_mul, finsum_eq_if, if_pos (show i ∈ {i | C.label i = a} from e)]
  · rw [if_neg e, zero_mul, finsum_eq_if, if_neg (show i ∉ {i | C.label i = a} from e)]

noncomputable def obs (a : A) (h : ℝ → ℝ) (T : PhysicalTiling σ ell) : ℝ :=
  ∑ᶠ (s : ℝ) (_ : s ∈ {s : ℝ | (s,a) ∈ tiles T}), h s

/-- The sum runs over finitely many starts in the support. -/
theorem obs_finset (a : A) {h : ℝ → ℝ} {lo hi : ℝ} (supp : ∀ s, h s ≠ 0 → lo ≤ s ∧ s ≤ hi) (T : PhysicalTiling σ ell) :
    obs a h T = ∑ s ∈ (starts_finite T a lo hi).toFinset, h s := by
  unfold obs
  rw [finsum_mem_eq_sum_of_inter_support_eq]
  ext s
  simp only [Set.mem_inter_iff, Function.mem_support, Set.Finite.coe_toFinset]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨⟨x,supp s y⟩,y⟩
  · rintro ⟨x,y⟩
    exact ⟨x.1,y⟩

theorem obs_continuous (a : A) {h : ℝ → ℝ} (cont : Continuous h) {lo hi : ℝ} (supp : ∀ s, h s ≠ 0 → lo ≤ s ∧ s ≤ hi) :
    Continuous (obs (σ := σ) (ell := ell) a h) := by
  have wd : ∀ C D : Configuration σ ell, physicalSetoid σ ell C D → obsC a h C = obsC a h D := by
    intro C D e
    rw [obsC_eq, obsC_eq]
    have e' : tileSet C = tileSet D := e
    rw [e']
  have hc : Continuous (obsC (σ := σ) (ell := ell) a h) := by
    have both : Continuous fun C : Configuration σ ell => (C.label,C.endpoint) := continuous_induced_dom
    have lab (i : ℤ) : Continuous fun C : Configuration σ ell => C.label i :=
      (continuous_apply i).comp (continuous_fst.comp both)
    have pt (i : ℤ) : Continuous fun C : Configuration σ ell => C.endpoint i :=
      (continuous_apply i).comp (continuous_snd.comp both)
    have term (i : ℤ) : Continuous fun C : Configuration σ ell => ind a (C.label i) * h (C.endpoint i) :=
      ((continuous_of_discreteTopology : Continuous (ind a)).comp (lab i)).mul (cont.comp (pt i))
    rw [continuous_iff_continuousAt]
    intro C
    obtain ⟨p,hp,_⟩ := C.covers (lo-1)
    obtain ⟨q,_,hq⟩ := C.covers (hi+1)
    have near : {D : Configuration σ ell | D.endpoint p < lo ∧ hi < D.endpoint (q+1)} ∈ 𝓝 C := by
      have o : IsOpen {D : Configuration σ ell | D.endpoint p < lo ∧ hi < D.endpoint (q+1)} :=
        (isOpen_lt (pt p) continuous_const).inter (isOpen_lt continuous_const (pt (q+1)))
      exact o.mem_nhds ⟨by linarith,by linarith⟩
    have local_ : (fun D : Configuration σ ell => ∑ i ∈ Finset.Icc p (q+1), ind a (D.label i) * h (D.endpoint i)) =ᶠ[𝓝 C] obsC a h := by
      filter_upwards [near] with D hD
      unfold obsC
      symm
      refine finsum_eq_sum_of_support_subset _ fun i hi' => ?_
      have hi' : ind a (D.label i) * h (D.endpoint i) ≠ 0 := hi'
      have s := supp _ (right_ne_zero_of_mul hi')
      rw [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · by_contra! lt
        have := D.increasing lt
        linarith [hD.1]
      · by_contra! gt
        have := D.increasing gt
        linarith [hD.2]
    exact (continuous_finsetSum _ fun i _ => term i).continuousAt.congr local_
  have lift := hc.quotient_lift wd
  refine lift.congr fun T => ?_
  induction T using Quotient.inductionOn with
  | h C => exact obsC_eq a h C

/-- Tent weight. -/
noncomputable def tent (p r : ℝ) (x : ℝ) : ℝ := max 0 (r - |x-p|)

theorem tent_continuous (p r : ℝ) : Continuous (tent p r) := by unfold tent; fun_prop

theorem tent_nonneg (p r x : ℝ) : 0 ≤ tent p r x := le_max_left _ _

theorem tent_supp (p r x : ℝ) (h : tent p r x ≠ 0) : |x-p| < r := by
  by_contra! ge
  exact h (max_eq_left (by linarith))

theorem tent_supp' (p r x : ℝ) (h : tent p r x ≠ 0) : p-r ≤ x ∧ x ≤ p+r := by
  have := abs_lt.mp (tent_supp p r x h)
  constructor <;> linarith

theorem tent_pos (p r x : ℝ) (h : |x-p| < r) : 0 < tent p r x := lt_max_of_lt_right (by linarith)

theorem tent_le (p r x : ℝ) (r0 : 0 ≤ r) : tent p r x ≤ r := max_le r0 (by linarith [abs_nonneg (x-p)])

/-- A tile start of one tiling that is not one of the other is seen by a rational tent. -/
theorem separate_one {T S : PhysicalTiling σ ell} {s : ℝ} {a : A} (hT : (s,a) ∈ tiles T) (hS : (s,a) ∉ tiles S) :
    ∃ p r : ℚ, obs a (tent p r) T ≠ obs a (tent p r) S := by
  have fin := starts_finite S a (s-1) (s+1)
  have out : s ∈ ({x : ℝ | (x,a) ∈ tiles S ∧ s-1 ≤ x ∧ x ≤ s+1}ᶜ : Set ℝ) := fun h => hS h.1
  obtain ⟨δ,δ0,ball⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl s out
  obtain ⟨r,r₁,r₂⟩ := exists_rat_btwn (show (0:ℝ) < min δ 1/2 by positivity)
  obtain ⟨p,p₁,p₂⟩ := exists_rat_btwn (show s < s + r/2 by linarith)
  refine ⟨p,r,?_⟩
  have sp : |s-p| < r := by rw [abs_lt]; constructor <;> linarith
  have zero : obs a (tent p r) S = 0 := by
    rw [obs_finset a (tent_supp' p r) S]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_contra ne
    have xp := abs_lt.mp (tent_supp p r x ne)
    have hx' := (Set.Finite.mem_toFinset _).mp hx
    have xs : |x-s| < min δ 1 := by rw [abs_lt]; constructor <;> linarith
    have b : x ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq]; exact xs.trans_le (min_le_left _ _)
    have x1 := abs_lt.mp (xs.trans_le (min_le_right _ _))
    exact ball b ⟨hx'.1,by linarith,by linarith⟩
  have pos : 0 < obs a (tent p r) T := by
    rw [obs_finset a (tent_supp' p r) T]
    refine (tent_pos p r s sp).trans_le ?_
    refine Finset.single_le_sum (f := tent p r) (fun x _ => tent_nonneg _ _ _) ?_
    have := abs_lt.mp sp
    exact (Set.Finite.mem_toFinset _).mpr ⟨hT,by linarith,by linarith⟩
  rw [zero]
  exact pos.ne'

theorem separate {T S : PhysicalTiling σ ell} (ne : T ≠ S) : ∃ (a : A) (p r : ℚ), obs a (tent p r) T ≠ obs a (tent p r) S := by
  have d : tiles T ≠ tiles S := fun h => ne (tiles_injective h)
  obtain ⟨⟨s,a⟩,h⟩ : ∃ q, ¬ (q ∈ tiles T ↔ q ∈ tiles S) := by
    by_contra! all
    exact d (Set.ext all)
  by_cases hT : (s,a) ∈ tiles T
  · have hS : (s,a) ∉ tiles S := fun hS => h ⟨fun _ => hS,fun _ => hT⟩
    obtain ⟨p,r,e⟩ := separate_one hT hS
    exact ⟨a,p,r,e⟩
  · have hS : (s,a) ∈ tiles S := by
      by_contra hS
      exact h ⟨fun x => absurd x hT,fun x => absurd x hS⟩
    obtain ⟨p,r,e⟩ := separate_one hS hT
    exact ⟨a,p,r,e.symm⟩

/-- The countable family of tent observables as one map. -/
noncomputable def coordinates (T : PhysicalTiling σ ell) : A × ℚ × ℚ → ℝ := fun i => obs i.1 (tent i.2.1 i.2.2) T

theorem coordinates_continuous : Continuous (coordinates (σ := σ) (ell := ell)) :=
  continuous_pi fun i => obs_continuous i.1 (tent_continuous _ _) (tent_supp' _ _)

theorem coordinates_injective : Function.Injective (coordinates (σ := σ) (ell := ell)) := by
  intro T S e
  by_contra ne
  obtain ⟨a,p,r,d⟩ := separate ne
  exact d (congrFun e (a,p,r))

theorem hull_t2 : T2Space (PhysicalTiling σ ell) := T2Space.of_injective_continuous coordinates_injective coordinates_continuous

/-- The actual physical tiling space is metrizable. -/
theorem hull_metrizable (pos : ∀ a, 0 < ell a) : TopologicalSpace.MetrizableSpace (PhysicalTiling σ ell) := by
  have := physical_source_compact σ ell pos
  have emb : IsClosedEmbedding (coordinates (σ := σ) (ell := ell)) :=
    coordinates_continuous.isClosedEmbedding coordinates_injective
  exact emb.isEmbedding.metrizableSpace

/-- Tile starts of one label that are present in exactly one of `T` and the tiling moved by `τ`. -/
def mismatch (τ : ℝ) (T : PhysicalTiling σ ell) (a : A) : Set ℝ := {s | ¬ ((s,a) ∈ tiles T ↔ (s+τ,a) ∈ tiles T)}

theorem mismatch_finite (τ : ℝ) (T : PhysicalTiling σ ell) (a : A) (lo hi : ℝ) :
    (mismatch τ T a ∩ Set.Icc lo hi).Finite := by
  refine ((starts_finite T a lo hi).union ((starts_finite ((physicalFlow σ ell).act τ T) a lo hi))).subset ?_
  rintro s ⟨h,h₁,h₂⟩
  by_cases e : (s,a) ∈ tiles T
  · exact Or.inl ⟨e,h₁,h₂⟩
  · refine Or.inr ⟨(flow_tiles τ T s a).mpr ?_,h₁,h₂⟩
    by_contra n
    exact h ⟨fun x => absurd x e,fun x => absurd x n⟩

/-- The change of an observable is bounded by the number of mismatches in its window. -/
theorem change_le (a : A) {h : ℝ → ℝ} {lo hi b : ℝ} (supp : ∀ s, h s ≠ 0 → lo ≤ s ∧ s ≤ hi) (bound : ∀ s, |h s| ≤ b)
    (τ : ℝ) (T : PhysicalTiling σ ell) :
    |obs a h ((physicalFlow σ ell).act τ T) - obs a h T| ≤ b * (mismatch τ T a ∩ Set.Icc lo hi).ncard := by
  classical
  rw [obs_finset a supp, obs_finset a supp]
  obtain ⟨S₁,hS₁⟩ : ∃ S, S = (starts_finite ((physicalFlow σ ell).act τ T) a lo hi).toFinset := ⟨_,rfl⟩
  obtain ⟨S₀,hS₀⟩ : ∃ S, S = (starts_finite T a lo hi).toFinset := ⟨_,rfl⟩
  rw [← hS₁, ← hS₀]
  have m₁ (s : ℝ) : s ∈ S₁ ↔ (s+τ,a) ∈ tiles T ∧ lo ≤ s ∧ s ≤ hi := by
    rw [hS₁, Set.Finite.mem_toFinset]
    simp only [Set.mem_ofPred_eq, flow_tiles]
  have m₀ (s : ℝ) : s ∈ S₀ ↔ (s,a) ∈ tiles T ∧ lo ≤ s ∧ s ≤ hi := by
    rw [hS₀, Set.Finite.mem_toFinset]; rfl
  have e₁ := Finset.sum_sdiff (f := h) (Finset.inter_subset_left : S₁ ∩ S₀ ⊆ S₁)
  have e₀ := Finset.sum_sdiff (f := h) (Finset.inter_subset_right : S₁ ∩ S₀ ⊆ S₀)
  rw [Finset.sdiff_inter_self_left] at e₁
  rw [Finset.sdiff_inter_self_right] at e₀
  have split : ∑ s ∈ S₁, h s - ∑ s ∈ S₀, h s = ∑ s ∈ S₁ \ S₀, h s - ∑ s ∈ S₀ \ S₁, h s := by rw [← e₁, ← e₀]; ring
  rw [split]
  have card (S : Finset ℝ) : |∑ s ∈ S, h s| ≤ b * S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun s _ => bound s
  have dis : Disjoint (S₁ \ S₀) (S₀ \ S₁) := disjoint_sdiff_sdiff
  have set : mismatch τ T a ∩ Set.Icc lo hi = ((S₁ \ S₀) ∪ (S₀ \ S₁) : Finset ℝ) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_diff,
      Finset.mem_coe, m₁, m₀, mismatch, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hl, hh⟩
      by_cases hA : (s,a) ∈ tiles T
      · exact Or.inr ⟨⟨hA, hl, hh⟩, fun h => hm ⟨fun _ => h.1, fun _ => hA⟩⟩
      · have hB : (s+τ,a) ∈ tiles T := by
          by_contra hB
          exact hm ⟨fun h => absurd h hA, fun h => absurd h hB⟩
        exact Or.inl ⟨⟨hB, hl, hh⟩, fun h => hA h.1⟩
    · rintro (⟨⟨hB, hl, hh⟩, hn⟩ | ⟨⟨hA, hl, hh⟩, hn⟩)
      · exact ⟨fun h => hn ⟨h.mpr hB, hl, hh⟩, hl, hh⟩
      · exact ⟨fun h => hn ⟨h.mp hA, hl, hh⟩, hl, hh⟩
  rw [set, Set.ncard_coe_finset, Finset.card_union_of_disjoint dis]
  have c₁ := card (S₁ \ S₀)
  have c₂ := card (S₀ \ S₁)
  have t := abs_sub (∑ s ∈ S₁ \ S₀, h s) (∑ s ∈ S₀ \ S₁, h s)
  push_cast
  linarith

theorem mismatch_move (τ t : ℝ) (T : PhysicalTiling σ ell) (a : A) (lo hi : ℝ) :
    (mismatch τ ((physicalFlow σ ell).act t T) a ∩ Set.Icc lo hi).ncard =
      (mismatch τ T a ∩ Set.Icc (lo+t) (hi+t)).ncard := by
  have e : (fun s : ℝ => s + t) '' (mismatch τ ((physicalFlow σ ell).act t T) a ∩ Set.Icc lo hi) =
      mismatch τ T a ∩ Set.Icc (lo+t) (hi+t) := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, mismatch, Set.mem_ofPred_eq, flow_tiles]
    constructor
    · rintro ⟨s,⟨h,h₁,h₂⟩,rfl⟩
      refine ⟨?_,by linarith,by linarith⟩
      rwa [show s + t + τ = s + τ + t by ring]
    · rintro ⟨h,h₁,h₂⟩
      refine ⟨x-t,⟨?_,by linarith,by linarith⟩,by ring⟩
      rwa [show x - t + t = x by ring, show x - t + τ + t = x + τ by ring]
  rw [← e, Set.ncard_image_of_injective _ (add_left_injective t)]

/-- Sliding windows: the counts in unit-step windows add up to at most a fixed multiple of the total count. -/
theorem sliding (X : Set ℝ) (lo hi : ℝ) (w N : ℕ) (wide : hi - lo ≤ w) (fin : (X ∩ Set.Icc lo (hi+N)).Finite) :
    ∑ j ∈ Finset.range N, (X ∩ Set.Icc (lo+j) (hi+j)).ncard ≤ (w+1) * (X ∩ Set.Icc lo (hi+N)).ncard := by
  classical
  obtain ⟨S,hS⟩ : ∃ S, S = fin.toFinset := ⟨_,rfl⟩
  have each (j : ℕ) (hj : j ∈ Finset.range N) : (X ∩ Set.Icc (lo+j) (hi+j)).ncard =
      (S.filter fun x => lo+j ≤ x ∧ x ≤ hi+j).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    rw [hS]
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,h₁,h₂⟩
      have : (j:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hj).le
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      exact ⟨⟨h,by linarith,by linarith⟩,h₁,h₂⟩
    · rintro ⟨⟨h,_⟩,h₁,h₂⟩
      exact ⟨h,h₁,h₂⟩
  rw [Finset.sum_congr rfl each]
  have total : (X ∩ Set.Icc lo (hi+N)).ncard = S.card := by
    rw [hS, Set.ncard_eq_toFinset_card _ fin]
  rw [total]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← Finset.card_filter]
  rcases (Finset.range N |>.filter fun j : ℕ => lo+j ≤ x ∧ x ≤ hi+j).eq_empty_or_nonempty with e | ne
  · rw [e]; simp
  · obtain ⟨m,hm,least⟩ := Finset.exists_min_image _ id ne
    have sub : (Finset.range N |>.filter fun j : ℕ => lo+j ≤ x ∧ x ≤ hi+j) ⊆ Finset.Icc m (m+w) := by
      intro j hj
      have h₁ := (Finset.mem_filter.mp hj).2
      have h₂ := (Finset.mem_filter.mp hm).2
      refine Finset.mem_Icc.mpr ⟨least j hj,?_⟩
      have : (j:ℝ) ≤ m + w := by linarith [h₁.1, h₂.2]
      exact_mod_cast this
    refine (Finset.card_le_card sub).trans ?_
    rw [Nat.card_Icc]; omega

end SpectralBridge.HullObservables

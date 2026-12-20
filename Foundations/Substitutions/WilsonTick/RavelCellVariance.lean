import Foundations.Substitutions.WilsonTick.RavelWeightedResponse

/-! # Axis-symmetric distribution of a source across elementary cells -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

abbrev Corner := Axis → Bool

/-- A face is shared among the four cells meeting it. The two bits in
the face plane are ignored, so each placement occurs four times. -/
def cellOffset (d : Directions) (b : Corner) : Site l :=
  fun i => if i = d.val.1 ∨ i = d.val.2 then 0 else if b i then 1 else 0

def cellCoeff (f : Site l → ℝ) (x : Site l) (d : Directions) : ℝ :=
  (∑ b : Corner, f (x - cellOffset d b)) / 16

def cellSource (f : Site l → ℝ) (U : Configuration g l) : ℝ :=
  ∑ x, ∑ d, cellCoeff f x d * plaqEnergy x d U

def cellVariance (μ : Measure (Configuration g l)) (f : Site l → ℝ) : ℝ :=
  ∫ U, (cellSource f U - ∫ V, cellSource f V ∂μ)^2 ∂μ

theorem cellSource_const (r : ℝ) (U : Configuration g l) :
    cellSource (fun _ => r) U = r * wilsonEnergy U := by
  have e (x : Site l) (d : Directions) : cellCoeff (fun _ => r) x d = r := by
    simp [cellCoeff,show Fintype.card Corner = 16 by decide]
  simp only [cellSource,e,wilsonEnergy_eq_sum,Fintype.sum_prod_type,Finset.mul_sum]

private theorem cellCoeff_permute (σ : Equiv.Perm Axis) (f : Site l → ℝ) (x : Site l)
    (d : Directions) :
    cellCoeff (f ∘ permuteSite σ) x d =
      cellCoeff f (permuteSite σ x) (permuteDirections σ d) := by
  unfold cellCoeff
  congr 1
  let e := Equiv.arrowCongr σ (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun b => congrArg f ?_
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  change (x - cellOffset d b : Site l) (σ.symm (σ i)) =
    x (σ.symm (σ i)) - cellOffset (l := l) (permuteDirections σ d) (e b) (σ i)
  have eb : e b (σ i) = b i := by change b (σ.symm (σ i)) = _; simp
  simp only [Equiv.symm_apply_apply,Pi.sub_apply,cellOffset,permuteDirections_mem,eb]

theorem cellSource_permute (σ : Equiv.Perm Axis) (f : Site l → ℝ) (U : Configuration g l) :
    cellSource (f ∘ permuteSite σ) (permuteConf σ U) = cellSource f U := by
  unfold cellSource
  refine Fintype.sum_equiv (permuteSite σ) _ _ fun x => ?_
  refine Fintype.sum_equiv (permuteDirections σ) _ _ fun d => ?_
  rw [cellCoeff_permute,plaqEnergy_permute]

theorem cellVariance_permute (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    (σ : Equiv.Perm Axis) (f : Site l → ℝ) :
    cellVariance (wilsonLaw g l β haar) (f ∘ permuteSite σ) =
      cellVariance (wilsonLaw g l β haar) f := by
  let μ := wilsonLaw g l β haar
  have m := wilsonLaw_integral_permute σ β haar (cellSource (f ∘ permuteSite σ))
  simp_rw [cellSource_permute] at m
  have e := wilsonLaw_integral_permute σ β haar
    (fun U => (cellSource (f ∘ permuteSite σ) U - ∫ V, cellSource f V ∂μ)^2)
  simp_rw [cellSource_permute] at e
  unfold cellVariance
  rw [← m]
  exact e.symm

def lateralOffset (d : Directions) (b : Corner) : Site l :=
  Function.update (cellOffset d b) timeAxis 0

def cellSlice (f : Site l → ℝ) (t : ZMod l.val) : SlabWeight l :=
  fun x d => (∑ b : Corner, f (slabSite t x - lateralOffset d b)) / 16

private def flipTimeBit : Equiv.Perm Corner where
  toFun b := Function.update b timeAxis (!b timeAxis)
  invFun b := Function.update b timeAxis (!b timeAxis)
  left_inv b := by funext i; by_cases hi : i = timeAxis <;> simp [hi]
  right_inv b := by funext i; by_cases hi : i = timeAxis <;> simp [hi]

theorem cellCoeff_time (f : Site l → ℝ) (t : ZMod l.val) (x : SpatialBase l) (d : Directions) :
    cellCoeff f (slabSite t x) d =
      if d.val.2 = timeAxis then cellSlice f t x d
      else (cellSlice f t x d + cellSlice f (t-1) x d) / 2 := by
  have lat (b : Corner) : lateralOffset (l := l) d (flipTimeBit b) = lateralOffset d b := by
    funext i
    by_cases hi : i = timeAxis <;> simp [lateralOffset,cellOffset,hi,flipTimeBit]
  split_ifs with hd
  · have eq (b : Corner) : lateralOffset (l := l) d b = cellOffset d b := by
      funext i
      by_cases hi : i = timeAxis <;> simp [lateralOffset,cellOffset,hi,hd]
    simp only [cellCoeff,cellSlice,eq]
  have no (b : Corner) (hb : b timeAxis = false) :
      cellOffset (l := l) d b = lateralOffset d b := by
    funext i
    by_cases hi : i = timeAxis <;> simp [lateralOffset,cellOffset,hi,hb]
  have yes (b : Corner) (hb : b timeAxis = true) :
      cellOffset (l := l) d b = lateralOffset d b + eT l := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp [lateralOffset,cellOffset,hb,Ne.symm hd,Ne.symm (directions_fst_ne d),eT]
    · simp [lateralOffset,hi,eT]
  have prev (b : Corner) :
      slabSite t x - (lateralOffset d b + eT l) = slabSite (t-1) x - lateralOffset d b := by
    have eq : slabSite (t-1) x + eT l = slabSite t x := by rw [slabSite_add,sub_add_cancel]
    rw [← eq]
    abel
  let r (b : Corner) := f (slabSite t x - cellOffset d b)
  have pair (b : Corner) : r b + r (flipTimeBit b) =
      f (slabSite t x - lateralOffset d b) + f (slabSite (t-1) x - lateralOffset d b) := by
    unfold r
    cases hb : b timeAxis with
    | false =>
      rw [no b hb,yes (flipTimeBit b) (by simp [flipTimeBit,hb]),lat,prev]
    | true =>
      rw [yes b hb,no (flipTimeBit b) (by simp [flipTimeBit,hb]),lat,prev,add_comm]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => pair b)
  rw [Finset.sum_add_distrib,Equiv.sum_comp flipTimeBit r,Finset.sum_add_distrib] at sum
  unfold cellSlice
  change (∑ b, r b) / 16 = _
  linarith



private theorem exchange_slices {X Y : Type} [Fintype X] [Fintype Y]
    (f g : ZMod l.val → X → Y → ℝ) (P : Y → Prop) [DecidablePred P] :
    (∑ t, ∑ x, ∑ d, (if P d then f t x d else (f t x d + f (t-1) x d) / 2) * g t x d) =
      ∑ t, ∑ x, ∑ d, f t x d * (if P d then g t x d else (g t x d + g (t+1) x d) / 2) := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : P d
  · simp [hd]
  have e := Equiv.sum_comp (Equiv.subRight (1 : ZMod l.val))
    (fun t => f t x d * g (t+1) x d)
  change ∑ t, f (t-1) x d * g (t-1+1) x d = ∑ t, f t x d * g (t+1) x d at e
  simp only [sub_add_cancel] at e
  simp only [hd,if_false,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,
    ← Finset.sum_div,Finset.sum_add_distrib,e]

theorem cellSource_slices (f : Site l → ℝ) (U : Configuration g l) :
    cellSource f U = ∑ t, weightedSlabEnergy (cellSlice f t) t U := by
  unfold cellSource
  rw [← (slabEquiv l).sum_comp (fun x => ∑ d, cellCoeff f x d * plaqEnergy x d U),
    Fintype.sum_prod_type]
  have e (t : ZMod l.val) (x : SpatialBase l) : slabEquiv l (t,x) = slabSite t x := rfl
  simp only [e,cellCoeff_time]
  exact exchange_slices (l := l) (cellSlice f) (fun t x d => plaqEnergy (slabSite t x) d U)
    (fun d => d.val.2 = timeAxis)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem cellVariance_slices (f : Site l → ℝ) :
    let μ := wilsonLaw g l β haar
    cellVariance μ f = slabVariance μ (cellSlice f) := by
  let μ := wilsonLaw g l β haar
  have m (t : ZMod l.val) : (∫ U, weightedSlabEnergy (cellSlice f t) t U ∂μ) =
      ∫ U, weightedSlabEnergy (cellSlice f t) 0 U ∂μ := by
    have eq := wilsonLaw_integral_shift (Pi.single timeAxis t) β haar
      (weightedSlabEnergy (cellSlice f t) 0)
    simp only [weightedSlabEnergy_shift,zero_add] at eq
    exact eq
  have hi (t : ZMod l.val) : Integrable (weightedSlabEnergy (cellSlice f t) t) μ :=
    (weightedSlabEnergy_continuous _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change cellVariance μ f = slabVariance μ (cellSlice f)
  unfold cellVariance slabVariance weightedSlabRead
  simp_rw [cellSource_slices,integral_finsetSum _ (fun t _ => hi t),m,Finset.sum_sub_distrib]

def copySlice (i : Axis) (t : ZMod l.val) (f : Site l → ℝ) (x : Site l) :=
  f (Function.update x i t)

theorem cellSlice_copy (t s : ZMod l.val) (f : Site l → ℝ) :
    cellSlice (copySlice timeAxis t f) s = cellSlice f t := by
  funext x d
  unfold cellSlice copySlice
  congr 1
  refine Finset.sum_congr rfl fun b _ => congrArg f ?_
  funext i
  by_cases hi : i = timeAxis
  · subst i; simp [lateralOffset,slabSite,x.property]
  · simp [hi,slabSite]

variable [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh hβ in
theorem cellVariance_time_copy (f : Site l → ℝ) :
    let μ := wilsonLaw g l β haar
    (l.val : ℝ) * cellVariance μ f ≤ ∑ t, cellVariance μ (copySlice timeAxis t f) := by
  have e (t : ZMod l.val) : cellSlice (copySlice timeAxis t f) = fun _ => cellSlice f t :=
    funext fun s => cellSlice_copy t s f
  dsimp only
  simp_rw [cellVariance_slices,e]
  exact weightedSlab_copy_bound haar hl hh hβ (cellSlice f)

include hl hh hβ in
theorem cellVariance_copy (i : Axis) (f : Site l → ℝ) :
    let μ := wilsonLaw g l β haar
    (l.val : ℝ) * cellVariance μ f ≤ ∑ t, cellVariance μ (copySlice i t f) := by
  let σ := Equiv.swap timeAxis i
  have eq (t : ZMod l.val) : copySlice timeAxis t (f ∘ permuteSite σ) =
      (copySlice i t f) ∘ permuteSite σ := by
    funext x
    apply congrArg f
    funext j
    change Function.update x timeAxis t (σ.symm j) =
      Function.update (permuteSite σ x) i t j
    by_cases hj : j = i
    · subst j; simp [σ]
    · have he : σ.symm j ≠ timeAxis := fun h => hj (by simpa [σ] using σ.symm_apply_eq.mp h)
      rw [Function.update_of_ne he,Function.update_of_ne hj]
      rfl
  have e := cellVariance_time_copy haar hl hh hβ (f ∘ permuteSite σ)
  simp_rw [eq,cellVariance_permute] at e
  exact e


private def swapCoordinate (l : ℕ+) (i : Axis) : Equiv.Perm (ZMod l.val × Site l) :=
  Function.Involutive.toPerm (fun z => (z.2 i,Function.update z.2 i z.1))
    (by rintro ⟨t,x⟩; simp)

theorem sum_copy_squares (i : Axis) (f : Site l → ℝ) :
    (∑ t : ZMod l.val, ∑ x, copySlice i t f x ^ 2) =
      (l.val : ℝ) * ∑ x, f x ^ 2 := by
  have eq := Equiv.sum_comp (swapCoordinate l i) (fun z => f z.2 ^ 2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun z : ZMod l.val × Site l => f z.2 ^ 2)] at eq
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at eq
  exact eq

omit [haar.IsHaarMeasure] in
theorem cellVariance_const (l : ℕ+) (r : ℝ) :
    cellVariance (wilsonLaw g l β haar) (fun _ => r) = r^2 * wilsonSusceptibility haar l β := by
  rw [wilsonSusceptibility_eq,cellVariance]
  simp_rw [cellSource_const,integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  unfold wilsonAverage
  ring

include hl hh hβ in
/-- The constant mode dominates every real source. This estimate holds at
each coupling and retains the complete local source on the left. -/
theorem cellVariance_le_susceptibility (f : Site l → ℝ) :
    (l.val : ℝ)^4 * cellVariance (wilsonLaw g l β haar) f ≤
      wilsonSusceptibility haar l β * ∑ x, f x ^ 2 := by
  let μ := wilsonLaw g l β haar
  let V := cellVariance μ
  let S := wilsonSusceptibility haar l β
  suffices aux : ∀ (J : Finset Axis) (u : Site l → ℝ), DependsOn u (↑J : Set Axis) →
      (l.val : ℝ)^4 * V u ≤ S * ∑ x, u x ^ 2 from
    aux Finset.univ f (fun {x y} eq => congrArg f (funext fun i => eq i (Finset.mem_univ _)))
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro u hu
    have c : u = fun _ => u 0 := funext fun x => hu fun _ hi => by simp at hi
    have card : Fintype.card (Site l) = l.val^4 := by
      rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 4 from Fintype.card_fin 4]
    change _ * cellVariance (wilsonLaw g l β haar) u ≤ _
    rw [c,cellVariance_const,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow]
    unfold S
    exact le_of_eq (by ring)
  | @insert i J hi ih =>
    intro u hu
    have less (t : ZMod l.val) : DependsOn (copySlice i t u) (↑J : Set Axis) := by
      intro x y eq
      apply hu
      intro a ha
      by_cases e : a = i
      · subst a; simp
      · rw [Function.update_of_ne e,Function.update_of_ne e]
        exact eq a ((Finset.mem_insert.mp ha).resolve_left e)
    have step : (l.val : ℝ) * V u ≤ ∑ t, V (copySlice i t u) := cellVariance_copy haar hl hh hβ i u
    have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.pos
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (l.val : ℝ)^4 * ((l.val : ℝ) * V u) := by ring
      _ ≤ (l.val : ℝ)^4 * ∑ t, V (copySlice i t u) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ ≤ ∑ t, S * ∑ x, copySlice i t u x ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ => ih _ (less t)
      _ = _ := by rw [← Finset.mul_sum,sum_copy_squares]; ring


include hl hh hβ in
/-- The optimal coefficient in the cell variance inequality is the
susceptibility per lattice site. The constant source attains it. -/
theorem cellVariance_optimal (K : ℝ) :
    (∀ f : Site l → ℝ, cellVariance (wilsonLaw g l β haar) f ≤ K * ∑ x, f x ^ 2) ↔
      wilsonSusceptibility haar l β ≤ K * (l.val : ℝ)^4 := by
  constructor
  · intro hK
    have one := hK (fun _ => 1)
    have card : Fintype.card (Site l) = l.val^4 := by
      rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 4 from Fintype.card_fin 4]
    simpa only [cellVariance_const, one_pow, one_mul, Finset.sum_const, Finset.card_univ, card,
      nsmul_eq_mul, mul_one, Nat.cast_pow] using one
  · intro hK f
    have hp : 0 < (l.val : ℝ) := by exact_mod_cast l.pos
    apply le_of_mul_le_mul_left _ (pow_pos hp 4)
    apply (cellVariance_le_susceptibility haar hl hh hβ f).trans
    exact (mul_le_mul_of_nonneg_right hK
      (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (f i)))).trans_eq (by ring)

/-- The same logarithmic schedule controls every signed local cell source,
including sources chosen after the schedule and the volume. -/
theorem regular_cell_variance (g : GaugeGroup) (hg : g.IsSimple)
    {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) :
    ∃ schedule : ℕ → ℕ → ℝ, let C := responseFamily g slope Z schedule
    WilsonRegularity C ∧
      (∀ N p : ℕ, C.beta N p ∈ Set.Icc (slope * Real.log ((N : ℝ)+2))
        (slope * Real.log ((N : ℝ)+2)+1)) ∧
      ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        let L := C.period p * C.denominator N
        ∀ f : Site L → ℝ, (slope * Real.log ((N : ℝ)+2)) *
          cellVariance (wilsonLaw g L (C.beta N p) C.haar) f ≤ K * ∑ x, f x ^ 2 := by
  obtain ⟨schedule,reg,_,_,window,K,hK,bound⟩ := exists_regular_response_family g hg hs Z
  let C := responseFamily g slope Z schedule
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  refine ⟨schedule,reg,window,K,hK,?_⟩
  filter_upwards [bound] with N hN
  intro p L f
  let b := slope * Real.log ((N : ℝ)+2)
  have hb : 0 < b := mul_pos hs (Real.log_pos (by linarith [N.cast_nonneg (α := ℝ)]))
  have hc : 0 ≤ C.beta N p := hb.le.trans (window N p).1
  have he : L.val = 2 * ((p+1)*(N+2)) := ravel_lattice_even (g := g) slope N p
  let μ := wilsonLaw g L (C.beta N p) C.haar
  have htotal : wilsonSusceptibility C.haar L (C.beta N p) ≤ K / b * (L.val : ℝ)^4 := by
    rw [susceptibility_sum_rule,mul_comm (K / b)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact hN p)
  have h := (cellVariance_optimal C.haar he (ravel_h_ge N p) hc (K/b)).mpr htotal f
  calc
    _ ≤ b * (K / b * ∑ x, f x ^ 2) := mul_le_mul_of_nonneg_left h hb.le
    _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ hb.ne']

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.cellVariance_le_susceptibility

#print axioms Foundations.Substitutions.WilsonTick.cellVariance_optimal
#print axioms Foundations.Substitutions.WilsonTick.regular_cell_variance

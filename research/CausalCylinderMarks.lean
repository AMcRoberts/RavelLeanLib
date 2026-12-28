import research.CausalCylinderCarrier

/-! Returning phases on the indexed Wilson population. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting

open PisotSpec.AdelicSadic SadicGeomContext
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

/-- Every legal decoding agrees on the observed past. -/
def core (w : ShiftSpace E seq) (k : ℕ) : Set (canonicalCtx E).GroupSpace :=
  ((C).codingMap seq hd axis '' (record seq w k)ᶜ)ᶜ

theorem core_open (w : ShiftSpace E seq) (k : ℕ) : IsOpen (core seq hd axis w k) :=
  (((record_open seq w k).isClosed_compl.isCompact.image
    ((C).coding_cont seq hd axis)).isClosed).isOpen_compl

theorem core_live :
    ∀ᵐ y ∂(C).haar, ∀ k, y ∈ core seq hd axis ((C).decode seq hd axis rfl y) k := by
  filter_upwards [(C).decode_ae seq hd axis rfl] with y hy k
  rintro ⟨v,hv,e⟩
  apply hv
  rw [← hy.2 v e]
  exact fun _ _ => rfl

def returnsAt (U : Set (canonicalCtx E).GroupSpace) (j : ℕ) := (C).orbit axis (j:ℤ) ⁻¹' U

theorem returns_open {U : Set (canonicalCtx E).GroupSpace} (op : IsOpen U) (j : ℕ) :
    IsOpen (returnsAt axis U j) :=
  op.preimage (show Continuous ((C).orbit axis (j:ℤ)) by unfold SadicGeomContext.orbit; fun_prop)

theorem return_span {U : Set (canonicalCtx E).GroupSpace} (op : IsOpen U) (inh : U.Nonempty) :
    ∃ L : ℕ, ∀ (y : (canonicalCtx E).GroupSpace) (a : ℕ), ∃ j : ℕ,
      a ≤ j ∧ j ≤ a + L ∧ y ∈ returnsAt axis U j := by
  let V (t : ℤ) := (C).orbit axis t ⁻¹' U
  have cover : Set.univ ⊆ ⋃ t, V t := by
    intro y _
    obtain ⟨t,hit⟩ := ((C).orbit_dense axis y).exists_mem_open op inh
    exact Set.mem_iUnion.mpr ⟨t,hit⟩
  obtain ⟨s,ss⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => op.preimage (continuous_id.add continuous_const)) cover
  let M := s.sup Int.natAbs
  refine ⟨M+M,fun y a => ?_⟩
  have h := ss (Set.mem_univ ((C).orbit axis ((a:ℤ)+M) y))
  obtain ⟨t,ts,ht⟩ := Set.mem_iUnion₂.mp h
  have le : t.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) ts
  refine ⟨(t+((a:ℤ)+M)).toNat,by omega,by omega,?_⟩
  change (C).orbit axis _ ((C).orbit axis _ y) ∈ U at ht
  rw [orbit_add] at ht
  change (C).orbit axis _ y ∈ U
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ t+((a:ℤ)+M))]
  exact ht


variable (U : Set (canonicalCtx E).GroupSpace) (ν : History.Law) (i k : ℕ)

def candidate (y : (canonicalCtx E).GroupSpace) (j : ℕ) :=
  j ∈ free ν i k ∧ (j = k ∨ y ∈ returnsAt axis U j)

theorem has_candidate (y : (canonicalCtx E).GroupSpace) :
    ∃ j, candidate axis U ν i k y j := by
  refine ⟨k,free_iff.mpr ⟨le_rfl,?_⟩,Or.inl rfl⟩
  rintro ⟨h,lt,le,_⟩
  exact lt.not_ge le

def phaseMark (y : (canonicalCtx E).GroupSpace) : (ATG.geometry ν i k).X [] :=
  ⟨Nat.find (has_candidate axis U ν i k y),(Nat.find_spec (has_candidate axis U ν i k y)).1⟩

theorem candidate_meas (op : IsOpen U) (j : ℕ) :
    MeasurableSet {y | candidate axis U ν i k y j} := by
  by_cases hj : j ∈ free ν i k
  · by_cases eq : j = k
    · simp [candidate,eq,eq ▸ hj]
    simpa only [candidate,hj,eq,false_or,true_and,Set.ofPred_mem_eq] using
      (returns_open axis op j).measurableSet
  simp [candidate,hj]

theorem mark_meas (op : IsOpen U) (z : (ATG.geometry ν i k).X []) :
    MeasurableSet (phaseMark axis U ν i k ⁻¹' {z}) := by
  have eq : phaseMark axis U ν i k ⁻¹' {z} =
      {y | candidate axis U ν i k y z.val} ∩
      ⋂ j : ℕ, ⋂ (_ : j < z.val), {y | candidate axis U ν i k y j}ᶜ := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Subtype.ext_iff,phaseMark,
      Nat.find_eq_iff,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Set.mem_ofPred_eq]
  rw [eq]
  exact (candidate_meas axis U ν i k op _).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (candidate_meas axis U ν i k op j).compl)

theorem transported_read (hs : 0 < slope) (a b : Γ)
    (w : ShiftSpace E seq) (q : ℕ)
    (live : IsProbabilityMeasure (cylinderLaw seq hd axis w q))
    (r : ℕ) (sample : (ATG.geometry K.law i k).Sampling r) :
    let mark := phaseMark axis (core seq hd axis w q) K.law i k
    (∑ j : (ATG.geometry K.law i k).X [],
      (cylinderLaw seq hd axis w q).real (mark ⁻¹' {j}) *
        exitClock (ATG.geometry K.law i k) r j sample) =
    (cylinderLaw seq hd axis w q).real
      {y | ∃ h < k+r, (mark y).val ≤ h ∧ crosses B a b i (mark y).val h} :=
  phase_mark_read B seq hd axis hs a b w q live i k _
    (mark_meas axis _ K.law i k (core_open seq hd axis w q)) r sample


def age (y : (canonicalCtx E).GroupSpace) :=
  k + 1 - (phaseMark axis U ν i k y).val

section Row
variable (K : Record (allWords D A) W S row base rows)

theorem frontier_exact (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    ∃ a ≤ k, (∀ j, j ∈ free K.law i k ↔ j ≤ k ∧ a ≤ j) ∧
      count K.law i k = ((k+1-a : ℕ) : ℝ) := by
  cases k with
  | zero =>
    have h (j : ℕ) : ¬ caught K.law i j 0 := fun ⟨_,lt,_⟩ => Nat.not_lt_zero _ lt
    exact ⟨0,le_rfl,fun j => by simp [free_iff,h],by simp [count,live,h]⟩
  | succ k =>
    obtain ⟨a,le,front,total⟩ := suffix K hs fit k
    refine ⟨a,le,fun j => ?_,total _ le_rfl⟩
    rw [free_iff]
    refine and_congr_right fun hj => ?_
    rw [← not_lt,front j hj,last_edge K hs fit]

theorem mark_population (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {L : ℕ} (visit : ∀ (y : (canonicalCtx E).GroupSpace) (a : ℕ), ∃ j : ℕ,
      a ≤ j ∧ j ≤ a + L ∧ y ∈ returnsAt axis U j) (y : (canonicalCtx E).GroupSpace) :
    ∃ missed : ℕ, missed ≤ L ∧
      count K.law i k = ((age axis U K.law i k y + missed : ℕ) : ℝ) := by
  obtain ⟨a,le,front,total⟩ := frontier_exact i k K hs fit
  let z := phaseMark axis U K.law i k y
  obtain ⟨zk,az⟩ := (front z.val).mp z.property
  have span : z.val ≤ a + L := by
    obtain ⟨j,aj,jl,mem⟩ := visit y a
    rcases le_total j k with jk|kj
    · exact (Nat.find_min' (has_candidate axis U K.law i k y)
        (show candidate axis U K.law i k y j from
          ⟨(front j).mpr ⟨jk,aj⟩,Or.inr mem⟩)).trans jl
    exact zk.trans (kj.trans jl)
  refine ⟨z.val-a,by omega,?_⟩
  rw [total]
  change _ = ((k+1-z.val+(z.val-a) : ℕ) : ℝ)
  exact congrArg Nat.cast (by omega : k+1-a = k+1-z.val+(z.val-a))

theorem mark_price (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (op : IsOpen U) (inh : U.Nonempty) (y : (canonicalCtx E).GroupSpace) :
    BddAbove (Set.range (ATG.price K.law i)) ↔
      Summable (fun k => tick (i+k) * (age axis U K.law i k y : ℝ)) := by
  rw [ATG.budget_iff_exits K hs fit,ATG.clears,← Survivor.full_loss K fit]
  obtain ⟨L,visit⟩ := return_span axis op inh
  choose miss cap eq using fun k => mark_population axis U i k K hs fit visit y
  have paid : Summable (fun k => tick (i+k) * (miss k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le
      (Nat.cast_nonneg _)) (fun k => ?_) ((ticks_sum i).mul_right (L:ℝ))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap k)) (tick_pos _).le
  simp_rw [eq,Nat.cast_add,mul_add]
  constructor
  · intro h
    exact (h.sub paid).congr fun k => add_sub_cancel_right _ _
  exact fun h => h.add paid


end Row

def resolution (L : ℕ → ℕ) (n : ℕ) := Nat.findGreatest
  (fun q => Real.sqrt (UV.Recut.radius n) * (L q : ℝ) ≤ (L 0 : ℝ) + 1) n

theorem resolution_grows (L : ℕ → ℕ) : Tendsto (resolution L) atTop atTop := by
  apply tendsto_atTop.2
  intro q
  have lim := radius_small.sqrt.mul_const (L q : ℝ)
  rw [Real.sqrt_zero,zero_mul] at lim
  filter_upwards [eventually_ge_atTop q,lim.eventually
    (gt_mem_nhds (show (0:ℝ) < L 0 + 1 by positivity))] with n nq small
  exact Nat.le_findGreatest nq small.le

theorem resolution_order (L : ℕ → ℕ) : Monotone (resolution L) := by
  intro a b ab
  exact Nat.findGreatest_mono (fun n h =>
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (radius_anti ab)) (Nat.cast_nonneg (L n))).trans h) ab

theorem resolution_cost (L : ℕ → ℕ) (n : ℕ) :
    tick n * (L (resolution L n) : ℝ) ≤
      Real.sqrt (UV.Recut.radius n) * (2 * ((L 0 : ℝ)+1)) -
      Real.sqrt (UV.Recut.radius (n+1)) * (2 * ((L 0 : ℝ)+1)) := by
  let a := Real.sqrt (UV.Recut.radius n)
  let b := Real.sqrt (UV.Recut.radius (n+1))
  have le : b ≤ a := Real.sqrt_le_sqrt (radius_anti (Nat.le_succ _))
  have start : a * (L 0 : ℝ) ≤ (L 0 : ℝ) + 1 := by
    have h : a ≤ 1 := Real.sqrt_le_one.mpr
      ((radius_anti (Nat.zero_le n)).trans (by simp [UV.Recut.radius]))
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) h).trans (le_add_of_nonneg_right zero_le_one)
  have pay : a * (L (resolution L n) : ℝ) ≤ (L 0 : ℝ) + 1 :=
    Nat.findGreatest_spec (P := fun q => a * (L q : ℝ) ≤ (L 0 : ℝ) + 1) (Nat.zero_le n) start
  have eq : tick n = (a-b)*(a+b) := by
    rw [mul_comm (a-b),← sq_sub_sq,Real.sq_sqrt (radius_positive n).le,Real.sq_sqrt (radius_positive _).le]
    rfl
  rw [eq,mul_assoc,← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr le)
  rw [add_mul,two_mul]
  exact add_le_add pay ((mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans pay)

theorem resolution_sum (L : ℕ → ℕ) (i : ℕ) :
    Summable (fun k => tick (i+k) * (L (resolution L (i+k)) : ℝ)) := by
  let f (k : ℕ) := Real.sqrt (UV.Recut.radius (i+k)) * (2 * ((L 0 : ℝ)+1))
  apply summable_of_sum_range_le (fun k => mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))
    (c := f 0)
  intro N
  calc
    _ ≤ ∑ k ∈ Finset.range N, (f k - f (k+1)) :=
      Finset.sum_le_sum fun k _ => resolution_cost L (i+k)
    _ = f 0 - f N := Finset.sum_range_sub' f N
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)


theorem native_price (K : Record (allWords D A) W S row base rows)
    (hs : 0 < slope) (fit : UV.Recut.radius i ≤ traceRadius) :
    ∀ᵐ y ∂(C).haar, ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
      (BddAbove (Set.range (ATG.price K.law i)) ↔
        Summable (fun k => tick (i+k) *
          (age axis (core seq hd axis ((C).decode seq hd axis rfl y) (q k))
            K.law i k y : ℝ))) := by
  filter_upwards [core_live seq hd axis] with y inside
  let w := (C).decode seq hd axis rfl y
  choose L visits using fun n => return_span axis (core_open seq hd axis w n) ⟨y,inside n⟩
  let q := fun k => resolution L (i+k)
  refine ⟨q,(resolution_order L).comp (monotone_const.add monotone_id),
    (resolution_grows L).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k i) tendsto_id),?_⟩
  rw [ATG.budget_iff_exits K hs fit,ATG.clears,← Survivor.full_loss K fit]
  choose miss cap eq using fun k =>
    mark_population axis (core seq hd axis w (q k)) i k K hs fit (visits (q k)) y
  have paid : Summable (fun k => tick (i+k) * (miss k : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le (Nat.cast_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap k)) (tick_pos _).le)
      (resolution_sum L i)
  simp_rw [eq,Nat.cast_add,mul_add]
  constructor
  · intro h
    exact (h.sub paid).congr fun k => add_sub_cancel_right _ _
  exact fun h => h.add paid


section Detection
variable (K : Record (allWords D A) W S row base rows)

/-- The mark is selected again from the live population at each level.
An unbounded sequence of returns alone does not advance the oldest birth. -/
theorem mark_advances (hs : 0 < slope) (fit : UV.Recut.radius i ≤ traceRadius)
    (op : IsOpen U) (inh : U.Nonempty) (y : (canonicalCtx E).GroupSpace) :
    Tendsto (fun k => (phaseMark axis U K.law i k y).val) atTop atTop ↔
      ¬ Integrable (fun x : ℝ => x) S.spectrum := by
  rw [← ATG.singular_moment K hs fit]
  constructor
  · rintro advance ⟨b,sing⟩
    obtain ⟨j,_,never⟩ := (ATG.persistent_iff K.law i b).mp sing
    obtain ⟨L,visits⟩ := return_span axis op inh
    obtain ⟨t,jt,_,hit⟩ := visits y j
    obtain ⟨k,kt,big⟩ := ((eventually_ge_atTop (max b t)).and
      (advance.eventually (eventually_gt_atTop t))).exists
    obtain ⟨bk,tk⟩ := max_le_iff.mp kt
    have persist : ¬ caught K.law i j k := by
      simpa only [Nat.add_sub_of_le bk] using never (k-b)
    obtain ⟨a,_,front,_⟩ := frontier_exact i k K hs fit
    have aj := ((front j).mp (free_iff.mpr ⟨jt.trans tk,persist⟩)).2
    have candidate_t : candidate axis U K.law i k y t :=
      ⟨(front t).mpr ⟨tk,aj.trans jt⟩,Or.inr hit⟩
    exact big.not_ge (Nat.find_min' (has_candidate axis U K.law i k y) candidate_t)
  · intro clear
    apply tendsto_atTop.2
    intro j
    obtain ⟨r,exit⟩ := not_forall.mp (not_exists.mp clear j)
    have caught_j : caught K.law i j (j+r) := by
      by_contra miss
      exact exit (((ATG.geometry K.law i j).det_capacity_eq_zero_iff r).mpr
        ⟨j,(ATG.surviving K.law i j r j).mpr ⟨le_rfl,miss⟩⟩)
    filter_upwards [eventually_ge_atTop (j+r)] with k hk
    obtain ⟨a,_,front,_⟩ := frontier_exact i k K hs fit
    have lt : j < a := by
      apply lt_of_not_ge
      intro le
      exact (free_iff.mp ((front j).mpr ⟨(Nat.le_add_right _ _).trans hk,le⟩)).2
        (ReCut.carry hk caught_j)
    exact lt.le.trans (((front _).mp (phaseMark axis U K.law i k y).property).2)

theorem native_coefficient (hg : g.IsSimple) (hs : 0 < slope)
    (fit : UV.Recut.radius i ≤ traceRadius) :
    ∀ᵐ y ∂(C).haar, ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
      (Summable (fun k => tick (i+k) *
        (age axis (core seq hd axis ((C).decode seq hd axis rfl y) (q k))
          K.law i k y : ℝ)) →
       ∃! b : ℝ, 0 < b ∧ Tendsto (diagonal K.law) atTop (𝓝 b) ∧
         (∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b))) := by
  filter_upwards [native_price seq hd axis i K hs fit] with y price
  obtain ⟨q,mono,deep,eq⟩ := price
  refine ⟨q,mono,deep,fun paid => ?_⟩
  obtain ⟨_,fin⟩ := (ATG.grid_iff K hs fit).mp (eq.mpr paid)
  obtain ⟨b,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
  have diag := (diagonal_law K hg hs b).mpr law
  have pos := lo.trans_le hi
  exact ⟨b,⟨pos,diag,record_calibration K hg hs pos diag⟩,
    fun _ other => tendsto_nhds_unique other.2.1 diag⟩
end Detection


/-- Simultaneous decoding at every observation depth and every birth.
Each return compares only the two past blocks at offsets zero and j. -/
theorem decoded_returns :
    ∀ᵐ y ∂(C).haar, ∀ q j : ℕ,
      let w := (C).decode seq hd axis rfl y
      y ∈ returnsAt axis (core seq hd axis w q) j ↔
        ∀ n : ℕ, n < q → w.val (-1 - (n:ℤ) + j) = w.val (-1 - (n:ℤ)) := by
  have all : ∀ᵐ y ∂(C).haar, ∀ j : ℕ,
      ∀ v, (C).codingMap seq hd axis v = (C).orbit axis (j:ℤ) y →
        (C).decode seq hd axis rfl ((C).orbit axis (j:ℤ) y) = v :=
    ae_all_iff.mpr fun j =>
      (((C).move_haar axis (j:ℤ)).quasiMeasurePreserving.ae
        ((C).decode_ae seq hd axis rfl)).mono fun _ h => h.2
  filter_upwards [(C).decode_ae seq hd axis rfl,all] with y hy unique q j
  let w := (C).decode seq hd axis rfl y
  have back : (C).codingMap seq hd axis (iterateShift seq (j:ℤ) w) =
      (C).orbit axis (j:ℤ) y := (coding_equiv _ _ _ _ _ _).trans
        (congrArg ((C).orbit axis (j:ℤ)) hy.1)
  change (C).orbit axis (j:ℤ) y ∈ core seq hd axis w q ↔
    iterateShift seq (j:ℤ) w ∈ record seq w q
  constructor
  · exact fun h => Classical.byContradiction fun bad => h ⟨_,bad,back⟩
  · rintro ok ⟨v,bad,e⟩
    exact bad (((unique j _ back).symm.trans (unique j _ e)) ▸ ok)

/-- The current birth is used precisely when no earlier unpaid mark
repeats the observed block. All comparisons end strictly before k. -/
theorem observable_mark :
    ∀ᵐ y ∂(C).haar, ∀ q k j : ℕ,
      let w := (C).decode seq hd axis rfl y
      let eligible := fun a : ℕ => a ∈ free ν i k ∧ (a = k ∨
        ∀ n : ℕ, n < q → w.val (-1 - (n:ℤ) + a) = w.val (-1 - (n:ℤ)))
      (phaseMark axis (core seq hd axis w q) ν i k y).val = j ↔
        eligible j ∧ ∀ a < j, ¬ eligible a := by
  filter_upwards [decoded_returns seq hd axis] with y hy q k j
  dsimp only [phaseMark]
  rw [Nat.find_eq_iff]
  simp only [candidate,hy]

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.core_live
#print axioms NativePisotInterface.Singular.Past.Wilson.return_span
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_meas
#print axioms NativePisotInterface.Singular.Past.Wilson.transported_read
#print axioms NativePisotInterface.Singular.Past.Wilson.frontier_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_population
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_price
#print axioms NativePisotInterface.Singular.Past.Wilson.resolution_grows
#print axioms NativePisotInterface.Singular.Past.Wilson.resolution_order
#print axioms NativePisotInterface.Singular.Past.Wilson.resolution_sum
#print axioms NativePisotInterface.Singular.Past.Wilson.native_price
#print axioms NativePisotInterface.Singular.Past.Wilson.mark_advances
#print axioms NativePisotInterface.Singular.Past.Wilson.native_coefficient
#print axioms NativePisotInterface.Singular.Past.Wilson.decoded_returns
#print axioms NativePisotInterface.Singular.Past.Wilson.observable_mark

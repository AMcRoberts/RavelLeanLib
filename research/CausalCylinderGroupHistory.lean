import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEnergyCut
import research.CausalCylinderHorizon
import research.CausalCylinderContinuum
import research.CausalCylinderLayerExact

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon
open UV.Recut UV.Recut.SpectralBalance ReCut Bands.Wordwise
open MeasureTheory _root_.YangMills Filter Topology
open scoped Classical
noncomputable section
variable {ν : History.Law} {i b t d : ℕ}

/-- Equality is tested at all later cuts of the very same birth. -/
def SameColumn (ν : History.Law) (i b r s : ℕ) : Prop :=
  ∀ k, b ≤ k → response ν i (b,k) r = response ν i (b,k) s

theorem same_column {r s : ℕ} (lt : r < s) :
    SameColumn ν i b r s ↔ ∀ t, b ∈ exits ν i t → t < b+r := by
  constructor
  · intro same u hit
    by_contra! long
    have eq := same (u-r) (Nat.le_sub_of_add_le long)
    have born : b ≤ u-r := Nat.le_sub_of_add_le long
    have back : u-r+r = u := Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) long)
    have miss : b ∉ exits ν i (u-r+s) := by
      intro e
      have later : u < u-r+s := back.symm.trans_lt (Nat.add_lt_add_left lt (u-r))
      exact (exits_iff.mp e).1 (carry later (exits_iff.mp hit).2)
    simp only [response,born,back,hit,miss,and_self,if_true,and_false,if_false] at eq
    exact one_ne_zero eq
  intro early k born
  have none (a : ℕ) (ha : r ≤ a) : b ∉ exits ν i (k+a) :=
    fun h => (early _ h).not_ge (Nat.add_le_add born ha)
  simp only [response,none r le_rfl,none s lt.le,and_false,if_false]

/- Each birth may have its own group, orbit and indexing of the columns.
Only the observed sheet of the transported group element is used. -/
open Foundations.NumberTheory.AbelianSurfaces.ATG
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

theorem orbit_cutoff {B : Type} [Group B] (K : Subgroup B) (u : B)
    [Fintype (Sheets K u)] (labels : ℕ → Sheets K u)
    (desc : ∀ r s, column K u (labels r) = column K u (labels s) → SameColumn ν i b r s)
    (hit : b ∈ exits ν i t) :
    t+1 < b + Fintype.card (Sheets K u) := by
  have born := (free_iff.mp (Finset.mem_sdiff.mp hit).1).1
  let f : Fin (t-b+2) → Sheets K u := fun r => labels r.val
  have strict (r s : Fin (t-b+2)) (lt : r.val < s.val) (eq : f r = f s) : False := by
    have early := (same_column lt).mp (desc _ _ (congrArg (column K u) eq)) t hit
    omega
  have inj : Function.Injective f := by
    intro r s eq
    rcases lt_trichotomy r.val s.val with h|h|h
    · exact (strict r s h eq).elim
    · exact Fin.ext h
    · exact (strict s r h eq.symm).elim
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at bound
  omega



/-- The first pair of indistinguishable columns for a single birth.
The null column is included in the count. -/
def width (ν : History.Law) (i b : ℕ) : ℕ :=
  if h : ∃ t, b ∈ exits ν i t then Nat.find h - b + 2 else 1

theorem width_exit (hit : b ∈ exits ν i t) : width ν i b = t-b+2 := by
  have h : ∃ u, b ∈ exits ν i u := ⟨t,hit⟩
  have eq : Nat.find h = t := by
    by_contra ne
    exact Finset.disjoint_left.mp (disjoint_exits ν i ne) (Nat.find_spec h) hit
  rw [width,dif_pos h,eq]

theorem exact_columns {r s : ℕ} (lt : r < s) :
    SameColumn ν i b r s ↔ width ν i b ≤ r+1 := by
  rw [same_column lt]
  by_cases h : ∃ t, b ∈ exits ν i t
  · constructor
    · intro early
      obtain ⟨u,e⟩ := h
      rw [width_exit e]
      have bound := early u e
      have born := (free_iff.mp (Finset.mem_sdiff.mp e).1).1
      omega
    intro le u e
    rw [width_exit e] at le
    omega
  rw [width,dif_neg h]
  exact iff_of_true (fun t hit => (h ⟨t,hit⟩).elim) (Nat.succ_le_succ (Nat.zero_le _))

theorem exact_horizon :
    Capacity ν i d ↔ ∀ b, width ν i b ≤ d+1 := by
  simp only [← exact_columns (Nat.lt_succ_self d),same_column (Nat.lt_succ_self d)]
  exact exact_capacity

def charge (i b n : ℕ) := radius (i+b) - radius (i+b+(n-1))

theorem exact_charge (hit : b ∈ exits ν i t) :
    charge i b (width ν i b) = Survivor.duration ν i b := by
  have born := (free_iff.mp (Finset.mem_sdiff.mp hit).1).1
  rw [Survivor.duration_exit hit,width_exit hit,charge,
    show i+b+(t-b+2-1) = i+t+1 by omega]

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

/-- An unpaid birth would keep the entire later suffix alive. Its
accumulated duration is the shifted harmonic series. -/
theorem all_exits (pay : Summable (Survivor.duration ν i)) (j : ℕ) :
    ∃ k, j ∈ exits ν i k := by
  by_contra! absent
  have miss (n : ℕ) (le : j ≤ n) (k : ℕ) : ¬ caught ν i n k := by
    intro hit
    have nk : n ≤ k := by obtain ⟨_,lt,lo,_⟩ := hit; exact lo.trans lt.le
    have old : ¬ caught ν i j k := by
      intro past
      obtain ⟨b,⟨_,before,after⟩,_⟩ := owner past
      exact absent b (exits_iff.mpr ⟨before,after⟩)
    obtain ⟨a,_,eq,_,_⟩ := ReturnPair.age_columns ν i k
    have live := free_iff.mpr (show j ≤ k ∧ ¬ caught ν i j k from ⟨le.trans nk,old⟩)
    rw [eq,Finset.mem_Icc] at live
    have also : n ∈ free ν i k := by rw [eq,Finset.mem_Icc]; exact ⟨live.1.trans le,nk⟩
    exact (free_iff.mp also).2 hit
  have tail := (summable_nat_add_iff j).mpr pay
  have eq : (fun k => Survivor.duration ν i (k+j)) =
      (fun k => ((↑(k+(i+j+1):ℕ):ℝ))⁻¹) := by
    funext k
    rw [Survivor.duration_unpaid (miss _ (Nat.le_add_left j k)),radius]
    push_cast
    ring_nf
  rw [eq] at tail
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) (i+j+1)).mp tail)

theorem exact_price (ν : History.Law) (i : ℕ) :
    BddAbove (Set.range (ATG.price ν i)) ↔
      (∀ b, 1 < width ν i b) ∧
      Summable (fun b => charge i b (width ν i b)) := by
  rw [ReturnPair.price_count,Survivor.swap]
  have alive (j : ℕ) : 1 < width ν i j ↔ ∃ t, j ∈ exits ν i t := by
    unfold width
    split
    · exact iff_of_true (by omega) (by assumption)
    · exact iff_of_false (lt_irrefl _) (by assumption)
  simp only [alive]
  have same (all : ∀ j, ∃ t, j ∈ exits ν i t) :
      (fun b => charge i b (width ν i b)) = Survivor.duration ν i := by
    funext b
    obtain ⟨t,e⟩ := all b
    exact exact_charge e
  constructor
  · intro pay
    exact ⟨all_exits pay,by rwa [same (all_exits pay)]⟩
  rintro ⟨all,pay⟩
  rwa [same all] at pay

#print axioms all_exits
#print axioms exact_price

section Realization
variable {X : Type} [DecidableEq X] (x : X)

def anchor (X : Type) := MulAction.stabilizer (Equiv.Perm (Option X)) (none : Option X)
def flipAt (x : X) := Equiv.swap (none : Option X) (some x)

theorem same_sheet (p q : anchor X) :
    (QuotientGroup.mk p : Sheets (anchor X) (flipAt x)) = QuotientGroup.mk q ↔
      p.val (some x) = q.val (some x) := by
  rw [QuotientGroup.eq,mem_overlap]
  change ((flipAt x)⁻¹ * (p⁻¹*q).val * flipAt x) none = none ↔ _
  have inv (f : Equiv.Perm (Option X)) (a b : Option X) : f⁻¹ a = b ↔ a = f b := f.symm_apply_eq
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,inv]
  simp only [flipAt,Equiv.swap_apply_left,Subgroup.coe_mul,Subgroup.coe_inv,
    Equiv.Perm.mul_apply,inv,eq_comm]

def representative (y : X) : anchor X :=
  ⟨Equiv.swap (some x) (some y),show Equiv.swap (some x) (some y) none = none from
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩

def orbitEquiv : X ≃ Sheets (anchor X) (flipAt x) := by
  refine Equiv.ofBijective (fun y => QuotientGroup.mk (representative x y)) ⟨?_,?_⟩
  · intro y z eq
    have h := (same_sheet x _ _).mp eq
    simpa only [representative,Equiv.swap_apply_left,Option.some.injEq] using h
  intro s
  induction s using QuotientGroup.induction_on with
  | _ p =>
    have fixed : p.val none = none := p.property
    cases h : p.val (some x) with
    | none => exact (Option.some_ne_none x (p.val.injective (h.trans fixed.symm))).elim
    | some y =>
      refine ⟨y,(same_sheet x _ _).mpr ?_⟩
      rw [h]
      exact Equiv.swap_apply_left _ _
end Realization

def profile (ν : History.Law) (i b r : ℕ) : ℕ → ℚ :=
  fun k => response ν i (b,b+k) r

theorem profile_eq {r s : ℕ} :
    profile ν i b r = profile ν i b s ↔ SameColumn ν i b r s := by
  constructor
  · intro h k born
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le born
    exact congrFun h a
  exact fun h => funext fun k => h _ (Nat.le_add_right b k)

theorem width_pos : 0 < width ν i b := by
  unfold width
  split <;> omega

def slot (ν : History.Law) (i b r : ℕ) : Fin (width ν i b) :=
  ⟨min r (width ν i b - 1),lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt width_pos Nat.one_pos)⟩

theorem slot_eq (r s : ℕ) :
    slot ν i b r = slot ν i b s ↔ profile ν i b r = profile ν i b s := by
  have h (a c : ℕ) (lt : a < c) :
      slot ν i b a = slot ν i b c ↔ profile ν i b a = profile ν i b c := by
    rw [profile_eq,exact_columns lt,Fin.ext_iff]
    simp only [slot]
    omega
  rcases lt_trichotomy r s with lt|eq|gt
  · exact h _ _ lt
  · simp only [eq]
  rw [eq_comm,eq_comm (a := profile ν i b r)]
  exact h _ _ gt


abbrev sheetType (ν : History.Law) (i b : ℕ) :=
  Sheets (anchor (Fin (width ν i b))) (flipAt (slot ν i b 0))

def sheet (ν : History.Law) (i b r : ℕ) : sheetType ν i b :=
  orbitEquiv (slot ν i b 0) (slot ν i b r)

theorem shared_sheet (r s : ℕ) :
    column _ _ (sheet ν i b r) = column _ _ (sheet ν i b s) ↔ SameColumn ν i b r s := by
  rw [(column_injective _ _).eq_iff,sheet,sheet,Equiv.apply_eq_iff_eq,slot_eq,profile_eq]

theorem all_sheets : Function.Surjective (sheet ν i b) := by
  intro z
  obtain ⟨r,rfl⟩ := (orbitEquiv (slot ν i b 0)).surjective z
  refine ⟨r.val,congrArg (orbitEquiv (slot ν i b 0)) ?_⟩
  exact Fin.ext (min_eq_left (Nat.le_sub_one_of_lt r.isLt))

theorem card_sheets : Nat.card (sheetType ν i b) = width ν i b :=
  (Nat.card_congr (orbitEquiv (slot ν i b 0)).symm).trans (Nat.card_fin _)

def sheetCost (i b n : ℕ) := if n = 1 then radius (i+b) else charge i b n

theorem actual_cost (ν : History.Law) (i b : ℕ) :
    sheetCost i b (Nat.card (sheetType ν i b)) = Survivor.duration ν i b := by
  rw [card_sheets,sheetCost]
  by_cases h : ∃ t, b ∈ exits ν i t
  · obtain ⟨t,e⟩ := h
    have nz : width ν i b ≠ 1 := by rw [width_exit e]; omega
    rw [if_neg nz,exact_charge e]
  rw [if_pos (show width ν i b = 1 from dif_neg h)]
  apply Eq.symm
  apply Survivor.duration_unpaid
  intro k hit
  have ex : ∃ s, caught ν i b s := ⟨k,hit⟩
  have first := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero =>
    rw [eq] at first
    obtain ⟨_,lt,_⟩ := first
    exact Nat.not_lt_zero _ lt
  | succ t =>
    rw [eq] at first
    exact h ⟨t,exits_iff.mpr ⟨Nat.find_min ex (show t < Nat.find ex by rw [eq];exact Nat.lt_succ_self _),first⟩⟩

/-- For a fixed change of starting cut, all sufficiently late births have
the same first exit in absolute coordinates. The invisible law is included. -/
theorem shift_duration (d : ℕ) :
    (fun b => Survivor.duration C.law 0 (b+d)) =ᶠ[atTop] Survivor.duration C.law d := by
  have visible : ∀ᶠ b in atTop, ∀ h ≥ b,
      radius (h+d) < size C.law (h+d) ↔ radius h < size C.law (h+d) := by
    by_cases some : ∃ n, 0 < size C.law n
    · obtain ⟨n,pos⟩ := some
      filter_upwards [eventually_ge_atTop n,radius_small.eventually (gt_mem_nhds pos)] with b nb sm
      intro h bh
      have up : size C.law n ≤ size C.law (h+d) := by
        obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
        rw [size_eq C,size_eq C,read _ (radius_positive _),read _ (radius_positive _)]
        have ordered := WilsonConditioner.EnergyEntry.subread_order cut hn (radius_positive _)
          (radius_anti (nb.trans (bh.trans (Nat.le_add_right h d)))) Set.univ
        rwa [Measure.restrict_univ] at ordered
      have seen := (radius_anti bh).trans_lt (sm.trans_le up)
      exact iff_of_true ((radius_anti (Nat.le_add_right h d)).trans_lt seen) seen
    push Not at some
    exact Eventually.of_forall fun b h _ => iff_of_false
      (not_lt.mpr ((some _).trans (radius_positive _).le))
      (not_lt.mpr ((some _).trans (radius_positive _).le))
  filter_upwards [visible] with b seen
  have paired (k : ℕ) :
      caught C.law 0 (b+d) (k+d) ↔ caught C.law d b k := by
    constructor
    · rintro ⟨z,zk,bz,vis,hit⟩
      obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ z by omega)
      have bh : b ≤ h := by omega
      refine ⟨h,by omega,bh,?_,?_⟩
      · rw [Nat.zero_add,Nat.add_comm d h] at vis
        rw [Nat.add_comm d h]
        exact (seen h bh).mp vis
      · simpa only [Nat.zero_add,Nat.add_comm b d] using hit
    rintro ⟨h,hk,bh,vis,hit⟩
    refine ⟨h+d,by omega,by omega,?_,?_⟩
    · rw [Nat.zero_add]
      rw [Nat.add_comm d h] at vis
      exact (seen h bh).mpr vis
    · simpa only [Nat.zero_add,Nat.add_comm b d,Nat.add_comm h d] using hit
  have eq (k : ℕ) : Survivor.interval C.law 0 (b+d) (k+d) =
      Survivor.interval C.law d b k := by
    simp only [Survivor.interval,free_iff,Nat.add_le_add_iff_right,paired,Nat.zero_add]
    rw [Nat.add_comm k d]
  have early : ∑ k ∈ Finset.range d, Survivor.interval C.law 0 (b+d) k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have kd := Finset.mem_range.mp hk
    exact if_neg fun mem => kd.not_ge ((Nat.le_add_left d b).trans (free_iff.mp mem).1)
  unfold Survivor.duration
  rw [← (Survivor.column C.law 0 (b+d)).sum_add_tsum_nat_add d,early,zero_add]
  exact tsum_congr eq

theorem price_start (d : ℕ) :
    BddAbove (Set.range (ATG.price C.law 0)) ↔ BddAbove (Set.range (ATG.price C.law d)) := by
  rw [ReturnPair.price_count,ReturnPair.price_count,Survivor.swap,Survivor.swap,
    ← summable_nat_add_iff d,summable_congr_atTop (shift_duration C d)]

#print axioms shift_duration
#print axioms price_start

theorem joint_sheet_price (ν : History.Law) (i : ℕ) :
    BddAbove (Set.range (ATG.price ν i)) ↔
      Summable (fun b => sheetCost i b (Nat.card (sheetType ν i b))) := by
  simp only [actual_cost]
  rw [ReturnPair.price_count,Survivor.swap]

open NativePisotInterface.Singular.Past.Wilson
open NativePisotInterface.Singular.Past.Wilson.Continuum

theorem singleton_iff :
    Nat.card (sheetType ν i b) = 1 ↔ ¬ ∃ t, b ∈ exits ν i t := by
  rw [card_sheets,width]
  split
  · exact iff_of_false (by omega) (not_not.mpr (by assumption))
  · exact iff_of_true rfl (by assumption)

theorem long_run (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (unbounded : ¬ ∃ d, Capacity C.law i d) (T L D : ℕ) :
    ∃ a ≥ T, ∀ b ∈ Finset.Icc a (a+L), D < Nat.card (sheetType C.law i b) := by
  have clear : ∀ j, ∃ t, j ∈ exits C.law i t := by
    apply (ATG.clears _ _).mp
    by_contra! none
    apply unbounded
    exact (classification C hs fit).mpr (Or.inl ((ATG.singular_moment C hs fit).mp none))
  obtain ⟨j,t,_,e,long,_⟩ := late_blocks unbounded (T+L+D) 0
  refine ⟨j+T,Nat.le_add_left _ _,?_⟩
  intro k hk
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
  obtain ⟨s,h⟩ := clear k
  have order : t ≤ s := by
    by_contra! lt
    exact (exits_iff.mp e).1 (carry lt
      (earlier_exit C hs fit ((Nat.le_add_right _ _).trans lo) h))
  rw [card_sheets,width_exit h]
  omega

theorem group_alternatives (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    ((∃ T, ∀ b ≥ T, Nat.card (sheetType C.law i b) = 1) ∧
      Tendsto (diagonal C.law) atTop (𝓝 0) ∧ ∀ c, ¬ S.Calibrated c) ∨
    (Funded C.law ∧ (∃! c, S.Calibrated c) ∧
      ∃ μ, UV.LimitMeasure S.timeRead μ ∧ μ ≠ 0 ∧
        (∀ η, UV.LimitMeasure S.timeRead η → η = μ) ∧
        Tendsto (diagonal C.law) atTop (𝓝 (energyRead μ 1))) ∨
    ((∀ T L D : ℕ, ∃ a ≥ T, ∀ b ∈ Finset.Icc a (a+L),
        D < Nat.card (sheetType C.law i b)) ∧
      ¬ Summable (fun b => sheetCost i b (Nat.card (sheetType C.law i b)))) := by
  by_cases budget : BddAbove (Set.range (ATG.price C.law i))
  · have fund := (ATG.funded_iff C hs).mpr ⟨i,fit,budget⟩
    obtain ⟨_,finite⟩ := (ATG.grid_iff C hs fit).mp budget
    obtain ⟨B,h,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit finite
    have pos := lo.trans_le hi
    have lim := (diagonal_law C hg hs B).mpr h
    have mem : B ∈ values C.law :=
      ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,lim.mono_left (Ultrafilter.of_le _)⟩
    have few : (values C.law).Countable := by
      refine (Set.countable_singleton B).mono ?_
      rintro c ⟨U,fine,hit⟩
      exact tendsto_nhds_unique hit (lim.mono_left fine)
    obtain ⟨μ,law,eq⟩ := (physical_values C hg hs B).mp mem
    have uniq := (Continuum.calibrated C hg hs few mem pos).2.2
    refine Or.inr (Or.inl ⟨fund,(Continuum.calibration_iff C hg hs).mpr ⟨few,B,mem,pos⟩,
      μ,law,(UV.limit_nonzero law).mpr (eq.symm ▸ pos),fun η he => uniq.unique he law,?_⟩)
    rwa [eq]
  by_cases cap : ∃ d, Capacity C.law i d
  · rcases (classification C hs fit).mp cap with sing|⟨d,hit⟩
    · obtain ⟨T,none⟩ := (singular_iff C hs fit).mp sing
      have zero := (diagonal_law C hg hs 0).mpr (UV.finite_moment_read S.pair.spectral sing)
      refine Or.inl ⟨⟨T,fun b hb => singleton_iff.mpr ?_⟩,zero,?_⟩
      · rintro ⟨t,e⟩
        rw [none t (hb.trans (free_iff.mp (Finset.mem_sdiff.mp e).1).1)] at e
        exact Finset.notMem_empty _ e
      intro c cal
      obtain ⟨v,hp⟩ := calibrated_value C hg hs cal
      have z : (0:ℝ) ∈ values C.law :=
        ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,zero.mono_left (Ultrafilter.of_le _)⟩
      exact hp.ne (Set.mem_singleton_iff.mp (v ▸ z))
    apply False.elim
    apply budget
    rw [ATG.price_eq C hs fit]
    refine ⟨radius i*((d:ℝ)+1),?_⟩
    rintro _ ⟨k,rfl⟩
    exact pay_of_count C.law i (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (depth_count (depth_iff.mpr hit)) k
  exact Or.inr (Or.inr ⟨long_run C hs fit cap,mt (joint_sheet_price C.law i).mpr budget⟩)


/-- A layer only needs to distinguish profiles of one birth.
Neither its group nor its representatives have to persist to the next birth. -/
def FitsLayer (ν : History.Law) (i b D : ℕ) : Prop :=
  ∃ (B : Type) (_ : Group B) (K : Subgroup B) (u : B) (_ : Fintype (Sheets K u)),
    Fintype.card (Sheets K u) ≤ D ∧ ∃ labels : ℕ → Sheets K u,
      ∀ r s, column K u (labels r) = column K u (labels s) → SameColumn ν i b r s

theorem fits_iff :
    FitsLayer ν i b d ↔ Nat.card (sheetType ν i b) ≤ d := by
  constructor
  · rintro ⟨B,grp,K,u,fin,upper,labels,desc⟩
    by_cases h : ∃ t, b ∈ exits ν i t
    · obtain ⟨t,e⟩ := h
      have need := orbit_cutoff K u labels desc e
      have born := (free_iff.mp (Finset.mem_sdiff.mp e).1).1
      rw [card_sheets,width_exit e]
      omega
    rw [singleton_iff.mpr h]
    have existsSheet : Nonempty (Sheets K u) := ⟨labels 0⟩
    exact (Fintype.card_pos (α := Sheets K u)).trans_le upper
  intro cap
  let : Fintype (sheetType ν i b) :=
    Fintype.ofEquiv _ (orbitEquiv (slot ν i b 0))
  exact ⟨_,inferInstance,anchor (Fin (width ν i b)),flipAt (slot ν i b 0),
    inferInstance,(Nat.card_eq_fintype_card.symm.trans_le cap),sheet ν i b,
    fun r s => (shared_sheet r s).mp⟩

/-- Bounded gaps suffice for the joint capacity restriction. -/
theorem recurrent_layers (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    (∃ T L D : ℕ, ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a+L), FitsLayer C.law i b D) ↔
    (∃ d, Capacity C.law i d) := by
  constructor
  · rintro ⟨T,L,D,h⟩
    by_contra unbounded
    obtain ⟨a,le,high⟩ := long_run C hs fit unbounded T L D
    obtain ⟨b,mem,small⟩ := h a le
    exact (high b mem).not_ge (fits_iff.mp small)
  rintro ⟨d,h⟩
  exact ⟨0,0,d+1,fun a _ => ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,le_rfl⟩,
    fits_iff.mpr (card_sheets.trans_le (exact_horizon.mp h a))⟩⟩

theorem recurrent_trace (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {T L D : ℕ}
    (repeatLayer : ∀ a ≥ T, ∃ b ∈ Finset.Icc a (a+L), FitsLayer C.law i b D)
    (separate : ∀ a, ∃ b ≥ a, ¬ SameColumn C.law i b 0 1) :
    Funded C.law ∧ (∃! c, S.Calibrated c) ∧
      ∃ μ, UV.LimitMeasure S.timeRead μ ∧ μ ≠ 0 ∧
        (∀ η, UV.LimitMeasure S.timeRead η → η = μ) ∧
        Tendsto (diagonal C.law) atTop (𝓝 (energyRead μ 1)) := by
  rcases group_alternatives C hg hs fit with ⟨⟨a,single⟩,_⟩|yes|⟨run,_⟩
  · obtain ⟨b,le,dist⟩ := separate a
    apply False.elim
    apply dist
    rw [exact_columns Nat.zero_lt_one,← card_sheets,single b le]
  · exact yes
  obtain ⟨a,ha,high⟩ := run T L D
  obtain ⟨b,hb,low⟩ := repeatLayer a ha
  exact ((high b hb).not_ge (fits_iff.mp low)).elim

#print axioms shared_sheet
#print axioms all_sheets
#print axioms joint_sheet_price
#print axioms group_alternatives
#print axioms recurrent_layers
#print axioms recurrent_trace

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon


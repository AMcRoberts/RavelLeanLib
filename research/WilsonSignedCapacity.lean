import research.WilsonMeshSpectrum
import Foundations.Substitutions.Dynamics.LevelCarrier

/-! Changing populations of signed Wilson entries. The prefix grows
while the amplitude cut advances. A newly visible grid contributes
its own columns and cannot be charged to an older occurrence. -/
namespace Foundations.Logic.Survival.ExactWilson.SignedCapacity
open Foundations.Logic.Survival WilsonSlots
open Foundations.Substitutions.WilsonTick CloverNative Bands Bands.Wordwise
open Ravel.LevelCarrier YangMills
open scoped Classical
noncomputable section

variable {g : GaugeGroup} {s : ℝ}

abbrev SiteWord (g : GaugeGroup) (s : ℝ) :=
  Σ z : Fine.Grid, Letters z.1 × Sites g s z.2.1 z.2.2 z.1

variable (b : Thread (Fine.forgetGrid g s))

def reading (x : SiteWord g s) :=
  Fine.read g s b x.1 (basis ∘ x.2.1) x.2.2

def visible (g : GaugeGroup) (s : ℝ) (k : ℕ) : Finset (SiteWord g s) :=
  ((Finset.range (k+1)).image gridIndex.symm).sigma (fun _ => Finset.univ)

theorem present (k : ℕ) (x : SiteWord g s) :
    x ∈ visible g s k ↔ gridIndex x.1 ≤ k := by
  rw [visible, Finset.mem_sigma, and_iff_left (Finset.mem_univ _), Finset.mem_image]
  constructor
  · rintro ⟨i,hi,eq⟩
    rw [← eq,Equiv.apply_symm_apply]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · intro h
    exact ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le h),Equiv.symm_apply_apply _ _⟩

def live (k r : ℕ) := (visible g s (k+r)).filter fun x => (r:ℝ) < ‖reading b x‖

def geometry (k : ℕ) : Geometry Unit (SiteWord g s) ℝ where
  A _ := Finset.univ
  X h := live b k h.length
  m _ x := ‖reading b x‖
  β _ _ := 1
  N h _ x y := if x = y ∧ x ∈ live b k (h.length + 1) then 1 else 0
  e h _ x := if x ∈ live b k (h.length + 1) then 0 else ‖reading b x‖
  m_pos h x hx := (Nat.cast_nonneg _).trans_lt (Finset.mem_filter.mp hx).2
  β_pos _ _ _ := zero_lt_one
  e_nonneg _ _ _ _ _ := by split <;> simp only [le_refl,norm_nonneg]
  partition h a _ x _ := by
    by_cases hit : x ∈ live b k (h.length+1)
    · simp only [List.length_cons,hit,and_true,if_true,apply_ite Nat.cast,Nat.cast_one,
        Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,add_zero]
    · simp only [List.length_cons,hit,and_false,if_false,Nat.cast_zero,zero_mul,
        Finset.sum_const_zero,zero_add,one_mul]

variable (k : ℕ)

private theorem path (h : List Unit) (x y : SiteWord g s)
    (hx : gridIndex x.1 ≤ k) (hy : y ∈ live b k h.length) :
    (geometry b k).path h x y = if x = y then 1 else 0 := by
  induction h generalizing y with
  | nil => rfl
  | cons a h ih =>
    have eq : (geometry b k).path (a :: h) x y =
        ∑ z ∈ live b k h.length, (if x = z then 1 else 0) *
          (if z = y ∧ z ∈ live b k (h.length+1) then 1 else 0 : ℕ) := by
      rw [Geometry.path]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [ih z hz]
      rfl
    rw [eq]
    by_cases same : x = y
    · subst y
      have hi : x ∈ live b k h.length := Finset.mem_filter.mpr
        ⟨(present _ _).mpr (hx.trans (Nat.le_add_right _ _)),
          (Nat.cast_lt.mpr (Nat.lt_succ_self h.length)).trans (Finset.mem_filter.mp hy).2⟩
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,hi,if_true,true_and]
      exact if_pos hy
    · rw [if_neg same]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases e : x = z
      · subst z
        rw [if_pos (rfl : x = x),if_neg (fun h => same h.1),mul_zero]
      rw [if_neg e,zero_mul]

theorem retained (r : ℕ) (x : SiteWord g s) :
    x ∈ (geometry b k).sat r ↔ gridIndex x.1 ≤ k ∧ (r:ℝ) < ‖reading b x‖ := by
  have charge (hx : gridIndex x.1 ≤ k) (h : List Unit) :
      (geometry b k).defect h x =
        if (h.length : ℝ) < ‖reading b x‖ then 0 else ‖reading b x‖ := by
    have one : (geometry b k).B h = 1 := by
      induction h with
      | nil => rfl
      | cons a h ih => rw [Geometry.B,ih,one_mul]; rfl
    have eq : ∑ y ∈ (geometry b k).X h, ((geometry b k).path h x y : ℝ) * (geometry b k).m h y =
        ∑ y ∈ live b k h.length, if x = y then ‖reading b y‖ else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [path b k h x y hx hy]
      split <;> simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,geometry]
    rw [Geometry.defect,one,one_mul,eq,Finset.sum_ite_eq]
    have mem : x ∈ live b k h.length ↔ (h.length:ℝ) < ‖reading b x‖ :=
      Finset.mem_filter.trans (and_iff_right
        ((present _ _).mpr (hx.trans (Nat.le_add_right _ _))))
    rw [if_congr mem rfl rfl]
    change ‖reading b x‖ - _ = _
    split <;> simp only [sub_self,sub_zero]
  rw [Geometry.sat,Finset.mem_filter]
  constructor
  · rintro ⟨start,full⟩
    obtain ⟨seen,positive⟩ := Finset.mem_filter.mp (show x ∈ live b k 0 from start)
    have hx : gridIndex x.1 ≤ k := (present _ _).mp seen
    have ok (h : List Unit) : (geometry b k).Adm h := by
      induction h with
      | nil => trivial
      | cons a h ih => exact ⟨ih,Finset.mem_univ _⟩
    have h := full (List.replicate r ()) (((geometry b k).mem_level _ _).mpr
      ⟨ok _,List.length_replicate⟩)
    rw [charge hx,List.length_replicate] at h
    rw [Nat.cast_zero] at positive
    exact ⟨hx,not_not.mp fun miss => positive.ne' ((if_neg miss).symm.trans h)⟩
  · rintro ⟨hx,large⟩
    refine ⟨show x ∈ live b k 0 from Finset.mem_filter.mpr
      ⟨(present _ _).mpr hx,by rw [Nat.cast_zero]; exact (Nat.cast_nonneg _).trans_lt large⟩,?_⟩
    intro h hh
    rw [charge hx,(((geometry b k).mem_level _ _).mp hh).2,if_pos large]

def levelDet {X : Type} [DecidableEq X] (G : Geometry Unit X ℝ) (r : ℕ) :=
  (G.capacity r).det

private theorem det_test {X : Type} [DecidableEq X] (G : Geometry Unit X ℝ) (r : ℕ) :
    levelDet G r ≠ 0 ↔ ¬ (G.sat r).Nonempty := not_congr (G.det_capacity_eq_zero_iff r)

def cutoff := (visible g s k).sup fun x => ⌈‖reading b x‖⌉₊

/-- The determinant detects the exact first cut at which the starting
population is exhausted. Births after k remain on their own levels. -/
theorem decisive (r : ℕ) :
    levelDet (geometry b k) r ≠ 0 ↔ cutoff b k ≤ r := by
  refine (det_test (geometry b k) r).trans ?_
  rw [cutoff,Finset.sup_le_iff]
  constructor
  · intro clear x hx
    exact Nat.ceil_le.mpr (le_of_not_gt fun h =>
      clear ⟨x,(retained b k r x).mpr ⟨(present _ _).mp hx,h⟩⟩)
  · rintro small ⟨x,hx⟩
    obtain ⟨seen,above⟩ := (retained b k r x).mp hx
    exact above.not_ge (Nat.ceil_le.mp (small x ((present _ _).mpr seen)))

/-- Restriction alone fixes a retained coordinate. -/
theorem unchanged (z : Fine.Grid) (extra : ℕ) :
    Fine.entry g s (b.val (gridIndex z + extra)) z (Nat.le_add_right _ _) =
      Fine.read g s b z := by
  induction extra with
  | zero => rfl
  | succ e ih =>
    rw [← b.property (gridIndex z + e)] at ih
    exact ih

def column {d : ℕ} (N p : ℕ) (a : Letters d) (x : Sites g s N p d) : SiteWord g s :=
  ⟨(d,N,p),a,x⟩

/-- Each surviving site contributes the original complex value with
its original test weight. No norm is taken in the sum. -/
theorem signed (r N p : ℕ) {d : ℕ} (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (extra : ℕ) (seen : gridIndex (d,N,p) ≤ k) :
    tableTail g s b a r N p t extra =
      ((family g s).mesh N : ℂ)^(4*d) *
        ∑ x : Sites g s N p d, if column N p a x ∈ (geometry b k).sat r then
          t (locate (family g s) N p x) * reading b (column N p a x) else 0 := by
  rw [tableTail,Fine.tableSmear,tableClipSmear,tableClipProbe,← mul_sub,
    ← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [unchanged]
  have hx : gridIndex (column N p a x).1 ≤ k := seen
  simp only [retained,hx,true_and]
  let v := reading b (column N p a x)
  let u := t (locate (family g s) N p x)
  change u*v - u*(if ‖v‖ ≤ r then v else 0) = if (r:ℝ) < ‖v‖ then u*v else 0
  rcases le_or_gt ‖v‖ (r:ℝ) with lo | hi
  · rw [if_pos lo,if_neg lo.not_gt,sub_self]
  · rw [if_neg hi.not_ge,if_pos hi,mul_zero,sub_zero]

/-- One sharp cutoff for the entire finite prefix, including all later
representations of its rows on this thread. -/
theorem cleared (r : ℕ) (hr : cutoff b k ≤ r) (N p : ℕ) {d : ℕ}
    (a : Letters d) (t : WilsonFamily.SeparatedTest d) (extra : ℕ)
    (seen : gridIndex (d,N,p) ≤ k) :
    tableTail g s b a r N p t extra = 0 := by
  have full := (decisive b k r).mpr hr
  have none : ¬ ((geometry b k).sat r).Nonempty :=
    (det_test (geometry b k) r).mp full
  rw [signed b k r N p a t extra seen]
  refine (congrArg (_ * ·) (Finset.sum_eq_zero fun x _ => ?_)).trans (mul_zero _)
  exact if_neg fun hx => none ⟨_,hx⟩

/-- The same threshold settles every complex phase on the retained
population. Only the probe changes under a rotation. -/
theorem all_probes (r : ℕ) (hr : cutoff b k ≤ r) (N p : ℕ) {d : ℕ} (a : Letters d)
    (test : Bands.Probe d) (extra : ℕ) (seen : gridIndex (d,N,p) ≤ k) :
    tableClipProbe g s b a r N p test extra =
      ((family g s).mesh N : ℂ)^(4*d) *
      ∑ x : Sites g s N p d, test (locate (family g s) N p x) *
        reading b (column N p a x) := by
  unfold tableClipProbe
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  have mem : column N p a x ∈ visible g s k := (present _ _).mpr seen
  have le : ‖reading b (column N p a x)‖ ≤ (r : ℝ) := Nat.ceil_le.mp
    ((Finset.le_sup (f := fun i => ⌈‖reading b i‖⌉₊) mem).trans hr)
  rw [unchanged]
  dsimp only
  exact congrArg (_ * ·) (if_pos le)

open Foundations.NumberTheory.AbelianSurfaces Scalar Scalar.Betti PointCounts
open _root_.Foundations.Logic.Survival.ExactWilson.Modular


open Scalar.ArithmeticDiagram
open _root_.Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
attribute [local instance] levelSheets
local notation "L" => Places.integralLevel ℚ
local notation "op" => Places.integralLevel_isOpen ℚ
local notation "hc" => Places.integralLevel_isCompact ℚ

variable {X : Surface.Variety} {M : Model X} {bad : Finset Place} (D : MarkedSection M bad)

def required (v : PointCounts.Site bad) (N d : ℕ) : ℕ :=
  max (indexSite bad v) (Finset.univ.sup fun j =>
    depthAt (positionAt (N+1) (2*d) * ATG.stepAt L (heckeElement ℚ 1 bad (v,0)) j))

/-- Use one level for every sheet of every row through this stage. -/
def commonDepth (v : ℕ → PointCounts.Site bad) (z : ℕ → Fine.Grid) (n : ℕ) :=
  (Finset.range (n+1)).sup fun i =>
    max (gridIndex (z i)) (required (v i) (z i).2.1 (z i).1)

theorem covers (v : ℕ → PointCounts.Site bad) (z : ℕ → Fine.Grid)
    (n i : ℕ) (hi : i ≤ n) :
    gridIndex (z i) ≤ commonDepth v z n ∧
    required (v i) (z i).2.1 (z i).1 ≤ commonDepth v z n :=
  max_le_iff.mp (Finset.le_sup
    (f := fun j => max (gridIndex (z j)) (required (v j) (z j).2.1 (z j).1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

def coefficient (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N d H : ℕ) : ℂ :=
  let t : Test bad := (v,0)
  (∑ j, fineMean L op hc H D.form (point D.frame)
    (positionAt (N+1) (2*d) * ATG.stepAt L (heckeElement ℚ 1 bad t) j)) /
    PointCounts.readings M bad a t

theorem recovered_weight (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N d H : ℕ) (enough : required v N d ≤ H) :
    coefficient D a v N d H = ((family g s).mesh N : ℂ)^(4*d) := by
  let u := positionAt (N+1) (2*d)
  let t : Test bad := (v,0)
  have ready (j : Sheets L (heckeElement ℚ 1 bad t)) :
      depthAt (u * ATG.stepAt L (heckeElement ℚ 1 bad t) j) ≤ H :=
    (Finset.le_sup (f := fun r => depthAt (u * ATG.stepAt L (heckeElement ℚ 1 bad t) r))
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans enough)
  refine Eq.trans ?_ ((D.mesh_from_sheets a v N d (fun _ => 0)).trans (D.mesh_weight g s N d 0))
  unfold coefficient MarkedSection.meshFromSheets
  dsimp only
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [D.read_at]
  exact recover_all L op hc _ H (ready j) _ _

/-- The same operator over the common refined section for all slots.
The part on surviving sites and its complement remain signed. -/
def contribution (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N p H r : ℕ) {d : ℕ} (w : Letters d) (t : WilsonFamily.SeparatedTest d) (keep : Bool) :=
  coefficient D a v N d H *
    ∑ x : Sites g s N p d,
      if decide (column N p w x ∈ (geometry b H).sat r) = keep then
        t (locate (family g s) N p x) * reading b (column N p w x) else 0

theorem recentered (a : Thread (allDown M bad)) (v : PointCounts.Site bad)
    (N p H r : ℕ) {d : ℕ} (w : Letters d) (t : WilsonFamily.SeparatedTest d)
    (extra : ℕ) (seen : gridIndex (d,N,p) ≤ H) (ready : required v N d ≤ H) :
    contribution b D a v N p H r w t false = tableClipSmear g s b w r N p t extra ∧
    contribution b D a v N p H r w t true = tableTail g s b w r N p t extra ∧
    contribution b D a v N p H r w t false + contribution b D a v N p H r w t true =
      D.smear b N p (basis ∘ w) t extra := by
  have high : contribution b D a v N p H r w t true = tableTail g s b w r N p t extra := by
    rw [signed b H r N p w t extra seen,contribution,
      recovered_weight (g := g) (s := s) D a v N d H ready]
    simp only [decide_eq_true_eq]
  have total : contribution b D a v N p H r w t false + contribution b D a v N p H r w t true =
      D.smear b N p (basis ∘ w) t extra := by
    rw [D.smear_exact,Fine.tableSmear,contribution,contribution,
      recovered_weight (g := g) (s := s) D a v N d H ready,← mul_add,← Finset.sum_add_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [unchanged]
    cases decide (column N p w x ∈ (geometry b H).sat r) <;>
      simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,zero_add,add_zero,reading,column]
  refine ⟨?_,high,total⟩
  rw [D.smear_exact,high,tableTail] at total
  exact add_right_cancel (total.trans (add_sub_cancel _ _).symm)

open CloverNative.Assembly Filter Topology MeasureTheory NativePisotInterface.Singular.Past.Wilson
variable {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
  {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (K : Record A W S row base rows)

/-- Every place, precision and mesh can change in the inner order.
The outer order uses the same rows and densities selected by K. -/
def MeshReadings (a : Thread (allDown M bad)) : Prop :=
  ∀ d, ∀ w : Letters d, ∀ t : WilsonFamily.SeparatedTest d, ∀ r,
    (∀ᶠ l in atTop, (family g s).suitable (o l) t) ∧
    (∀ p, (family g s).suitable p t → ∀ v : ℕ → PointCounts.Site bad, ∀ extra : ℕ → ℕ,
      Tendsto (fun j =>
        let H := commonDepth v (fun i => (d,m i,p)) j + extra j
        contribution b D a (v j) (m j) p H r w t false)
        atTop (𝓝 (rows ⟨d,w,r⟩ (Bands.probe t) p))) ∧
    Tendsto (fun l => rows ⟨d,w,r⟩ (Bands.probe t) (o l)) atTop
      (𝓝 (∫ x, t x * K.densities ⟨d,w,r⟩ x))

theorem mesh_readings (hs : 0 < s) (a : Thread (allDown M bad)) : MeshReadings b D K a := by
  intro d w t r
  obtain ⟨fit,inner,outer⟩ := allArities_clipped_orders g s hs b K (r := id) strictMono_id d w r t
  refine ⟨fit,fun p hp v extra => ?_,outer⟩
  refine (inner p hp extra).congr fun j => ?_
  let z := fun i => (d,m i,p)
  have cover := covers v z j j le_rfl
  have inc := Nat.le_add_right (commonDepth v z j) (extra j)
  exact (recentered b D a (v j) (m j) p _ r w t (extra j) (cover.1.trans inc)
    (cover.2.trans inc)).1.symm

/-- At each stage all earlier and newly admitted tests use the very same
refined section. The ATG sum retains the original complex signs. -/
def Changing (a : Thread (allDown M bad)) : Prop :=
  ∀ v : ℕ → PointCounts.Site bad, ∀ z : ℕ → Fine.Grid, ∀ n H, commonDepth v z n ≤ H →
    ∀ i ≤ n, let d := (z i).1
             let N := (z i).2.1
             let p := (z i).2.2
             indexSite bad (v i) ≤ H ∧
             ∀ w : Letters d, ∀ t : WilsonFamily.SeparatedTest d, ∀ extra r,
                tableTail g s b w r N p t extra =
                  coefficient D a (v i) N d H *
                    ∑ x : Sites g s N p d, if column N p w x ∈ (geometry b H).sat r then
                      t (locate (family g s) N p x) * reading b (column N p w x) else 0

theorem changing (a : Thread (allDown M bad)) : Changing b D a := by
  intro v z n H later i hi d N p
  obtain ⟨seen,ready⟩ := covers v z n i hi
  refine ⟨(le_max_left _ _).trans (ready.trans later),fun w t extra r => ?_⟩
  rw [recovered_weight (g := g) (s := s) D a (v i) N d H (ready.trans later)]
  exact signed b H r N p w t extra (seen.trans later)

/-- The same finite survival thread at every good place gives an exact
first nonsingular level for each prefix and all signed words there.
The mesh and volume can change from one row to the next. -/
theorem shared (g : GaugeGroup) (s : ℝ) (hg : g.IsSimple) (hs : 0 < s) :
    ∃! b : Thread (Fine.forgetGrid g s),
      Fine.FullReadings g s b ∧
      (∀ (A : Surface.Variety) (M : Model A) (bad : Finset Place) (v : PointCounts.Site bad),
        CompleteSurvival.{0,0} (down M v g s) ∧
        ∀ y : Thread (down M v g s), (historyEquiv M v g s).symm y = b) ∧
      (∃ N₀, ∀ N ≥ N₀, ∀ p, 0 < Fine.axialReading g s b 1 N p 3) ∧
      ∀ k,
        (∀ r, levelDet (geometry b k) r ≠ 0 ↔ cutoff b k ≤ r) ∧
        ∀ d N p, gridIndex (d,N,p) ≤ k → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
          ∀ r ≥ cutoff b k, ∀ extra,
            tableTail g s b a r N p t extra = 0 ∧
            ∀ q ≥ cutoff b k, ∀ u : Points d → ℂ, ∀ h : Continuous u,
              tableClipProbe g s b a r N p (Bands.rotate t u h) extra =
              tableClipProbe g s b a q N p (Bands.rotate t u h) extra := by
  obtain ⟨b,ok,only⟩ := Fine.fullReadings g s hs
  refine ⟨b,⟨ok,?_,?_,fun k => ⟨decisive b k,?_⟩⟩,fun c good => only c good.1⟩
  · intro A M bad v
    obtain ⟨_,alive,_⟩ := wilson_equivalence M v g s hs
    refine ⟨alive,fun y => Subtype.ext (funext fun n => ?_)⟩
    exact (Fine.uniqueLevel g s hs n).elim _ _
  · obtain ⟨N₀,hit⟩ := active_slot hg hs
    refine ⟨N₀,fun N hn p => ?_⟩
    obtain ⟨rawPos,ep⟩ := hit N hn p
    have amp : 0 < CloverNative.scale g s N p := inv_pos.mpr (Real.sqrt_pos.mpr ep)
    rw [Fine.axial_read g s hs,NativePisotInterface.Singular.Past.Wilson.moment_read,one_pow,one_mul]
    exact mul_pos (sq_pos_of_pos amp) rawPos
  · intro d N p seen a t r hr extra
    refine ⟨cleared b k r hr N p a t extra seen,fun q hq u h => ?_⟩
    rw [all_probes b k r hr N p a _ extra seen,all_probes b k q hq N p a _ extra seen]

end
end Foundations.Logic.Survival.ExactWilson.SignedCapacity
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.decisive
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.signed
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.cleared
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.mesh_readings
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.changing
#print axioms Foundations.Logic.Survival.ExactWilson.SignedCapacity.shared

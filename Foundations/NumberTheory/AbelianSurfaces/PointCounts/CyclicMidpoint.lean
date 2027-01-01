import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointSheets
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport



open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame
namespace Reverse

open Occupation Occupation.Census PointCounts.SingularIndex
namespace Singular

namespace CrossColumns
namespace JointSheets
open SheetSpan
local notation "P" => LocalHecke.Prime
namespace Midpoint

/-- Parameters, not matrices, are bisected. The path supplies the actual invertible frames. -/
def grid (seed : ℕ → Finset ℝ) : ℕ → Finset ℝ
  | 0 => seed 0
  | m+1 =>
    let U := grid seed m
    U ∪ (U ×ˢ U).image (fun z => (z.1 + z.2)/2) ∪ seed (m+1)

variable (seed : ℕ → Finset ℝ)

theorem scheduled (m : ℕ) : seed m ⊆ grid seed m := by
  cases m with
  | zero => exact Finset.Subset.refl _
  | succ m => exact fun _ h => Finset.mem_union_right _ h

theorem grows : Monotone (grid seed) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem between {m : ℕ} {x y : ℝ} (hx : x ∈ grid seed m) (hy : y ∈ grid seed m)
    (lt : x < y) :
    (x+y)/2 ∈ grid seed (m+1) ∧ x < (x+y)/2 ∧ (x+y)/2 < y := by
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)),?_,?_⟩
  · rw [lt_div_iff₀ zero_lt_two,mul_two]
    exact add_lt_add_right lt _
  rw [div_lt_iff₀ zero_lt_two,mul_two]
  exact add_lt_add_left lt _

theorem halving {m : ℕ} {x y : ℝ} (hx : x ∈ grid seed m) (hy : y ∈ grid seed m)
    (lt : x < y) : ∀ k : ℕ, ∃ z ∈ grid seed (m+k),
      x < z ∧ z ≤ y ∧ z-x = (y-x) / 2^k := by
  intro k
  induction k with
  | zero => exact ⟨y,hy,lt,le_rfl,by rw [pow_zero,div_one]⟩
  | succ k ih =>
    obtain ⟨z,hz,le,up,dist⟩ := ih
    obtain ⟨mem,a,b⟩ := between seed (grows seed (Nat.le_add_right m k) hx) hz le
    refine ⟨_,mem,a,b.le.trans up,?_⟩
    rw [pow_succ,← div_div,← dist,eq_div_iff (ne_of_gt zero_lt_two),sub_mul,div_mul_cancel₀ _ (ne_of_gt zero_lt_two),mul_two,add_sub_add_left_eq_sub]

variable {β : P → Fin n → ℂ} (T : Family S β)
omit [NeZero n] in
theorem finite_input (l : List (Good S)) (g : G) :
    ∃ E : Finset G, ∀ f h : G → ℂ, (∀ y ∈ E, f y = h y) →
      process T f l g = process T h l g := by
  induction l generalizing g with
  | nil => exact ⟨{g},fun _ _ eq => eq g (Finset.mem_singleton_self _)⟩
  | cons q l ih =>
    let p := q.val
    let Y := glHecke p n (n-1)
    let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
    obtain ⟨o,R,rep⟩ := (T q).finite_data
    let loc := fun i : Sheets (glK p n) Y => put p g (Y⁻¹ * (i.out.val * Y))
    choose E same using ih
    refine ⟨E (put p g Y⁻¹) ∪ Finset.univ.biUnion (fun i => E (loc i)),?_⟩
    intro f h hit
    have eq : data p o (process T f l ∘ put p g) = data p o (process T h l ∘ put p g) := by
      apply Prod.ext
      · exact same _ _ _ (fun y hy => hit y (Finset.mem_union_left _ hy))
      funext i
      exact same (loc i.val) _ _ (fun y hy => hit y (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_univ _,hy⟩)))
    rw [process,process,tick,tick,rep,LinearMap.comp_apply,LinearMap.comp_apply,eq]

def relevant (S : Finset P) (g : G) : Finset (Good S) :=
  ((Filter.eventually_cofinite.mp (projGLAt_eventually_glK (frame g))).preimage
    (show Set.InjOn (fun q : Good S => q.val) _ from Subtype.val_injective.injOn)).toFinset

def inputs (g : G) := (finite_input T (relevant S g).toList g).choose

theorem coverage (hn : 1 < n) (g : G) (q : Good S) (miss : q ∉ (relevant S g).toList) :
    Covered q.val (coord q.val g) := by
  apply covered_compact hn
  by_contra bad
  apply miss
  rw [Finset.mem_toList,relevant,Set.Finite.mem_toFinset]
  exact bad

variable (path : ℝ → GL (Fin n) 𝔸[ℚ])

def requested (m : ℕ) : Finset G :=
  (grid seed m).biUnion fun x =>
    (insert (1 : G) (ends (blocks n S m))).image fun z => path x * z

def windows (m : ℕ) : Shared.Window n S :=
  ⟨((requested (S:=S) seed path m).biUnion (inputs T)).image frameIndex,
    blocks n S m, (active n S m).image canon⟩

variable (c : ℕ → Sites n) (ρ : Reader) (hw : w ∈ S)
variable (b : Shared.Tower w (windows seed T path) c ρ hw)

theorem replay (hn : 1 < n) (i m : ℕ) (le : i ≤ m+1)
    (y : G) (hy : y ∈ requested (S:=S) seed path i) (σ : Reader) :
    readout T (stage w (b.val m).val).val σ y = readout T (field w c ρ) ρ y := by
  let d := (b.val m).val
  have nf : Native w S (field w c ρ) :=
    ⟨ρ.left _,reader_level w c ρ,fun p hp => ρ.unramified _ p
      (fun l => blend_unramified w hw (c l) p hp)⟩
  have nd : Native w S (stage w d).val :=
    ⟨(stage w d).property.2.2.1,smooth_stage w d,blend_unramified w hw d⟩
  let l := (relevant S y).toList
  refine (order_free w T _ σ hn nd y l (coverage hn y)).symm.trans
    (Eq.trans ?_ (order_free w T _ ρ hn nf y l (coverage hn y)))
  apply (finite_input T l y).choose_spec
  intro z hz
  apply Shared.atRoot w (windows seed T path) c ρ hw b m i le
  apply index_mem
  exact Finset.mem_image.mpr ⟨z,Finset.mem_biUnion.mpr ⟨y,hy,hz⟩,rfl⟩

theorem point (hn : 1 < n) (i m : ℕ) (le : i ≤ m+1)
    (x : ℝ) (hx : x ∈ grid seed i) (σ : Reader) :
    readout T (stage w (b.val m).val).val σ (path x) =
      readout T (field w c ρ) ρ (path x) :=
  replay w seed T path c ρ hw b hn i m le _
    (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨1,Finset.mem_insert_self _ _,mul_one _⟩⟩) σ

theorem endpoints (hn : 1 < n) (u : List Rows) :
    ∃ k, ∀ i ≥ k, ∀ x ∈ grid seed i, ∀ a : Route u, ∀ m ≥ i, ∀ σ : Reader,
      readout T (stage w (b.val m).val).val σ (path x * walk u a) =
        readout T (field w c ρ) ρ (path x * walk u a) := by
  obtain ⟨k,hk⟩ := covers_sites u
  refine ⟨k,?_⟩
  intro i hi x hx a m hm σ
  have site := Shared.walk_site u a 1
  rw [one_mul] at site
  exact replay w seed T path c ρ hw b hn i m (hm.trans (Nat.le_succ _)) _
    (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr
      ⟨walk u a,Finset.mem_insert_of_mem (hk i hi _ site),rfl⟩⟩) σ


/-- Exact subdivision of a bracket containing a prescribed real parameter.
The two halves are available even when the target is the dividing point. -/
theorem bracket {i : ℕ} {x y t : ℝ} (hx : x ∈ grid seed i) (hy : y ∈ grid seed i)
    (lt : x < y) (ht : t ∈ Set.Icc x y) (k : ℕ) :
    ∃ a ∈ grid seed (i+k), ∃ d ∈ grid seed (i+k),
      x ≤ a ∧ d ≤ y ∧ a < d ∧ t ∈ Set.Icc a d ∧ d-a = (y-x)/2^k := by
  induction k with
  | zero => exact ⟨x,hx,y,hy,le_rfl,le_rfl,lt,ht,by rw [pow_zero,div_one]⟩
  | succ k ih =>
    obtain ⟨a,ha,d,hd,xa,dy,ad,hit,width⟩ := ih
    obtain ⟨hm,lo,hi⟩ := between seed ha hd ad
    have left : (a+d)/2 - a = (y-x)/2^(k+1) := by
      rw [pow_succ,← div_div,← width,eq_div_iff (ne_of_gt zero_lt_two),sub_mul,
        div_mul_cancel₀ _ (ne_of_gt zero_lt_two),mul_two,add_sub_add_left_eq_sub]
    by_cases h : t ≤ (a+d)/2
    · exact ⟨a,grows seed (Nat.le_succ _) ha,_,hm,xa,hi.le.trans dy,lo,⟨hit.1,h⟩,left⟩
    refine ⟨_,hm,d,grows seed (Nat.le_succ _) hd,xa.trans lo.le,dy,hi,
      ⟨(lt_of_not_ge h).le,hit.2⟩,?_⟩
    rw [← left,sub_eq_sub_iff_add_eq_add,add_halves,add_comm]

theorem adjacent {i : ℕ} {x y t : ℝ} (hx : x ∈ grid seed i) (hy : y ∈ grid seed i)
    (lt : x < y) (ht : t ∈ Set.Icc x y) :
    ∃ a ∈ grid seed i, ∃ d ∈ grid seed i,
      x ≤ a ∧ d ≤ y ∧ a < d ∧ t ∈ Set.Icc a d ∧ ∀ z ∈ Set.Ioo a d, z ∉ grid seed i := by
  let choices := (grid seed i ×ˢ grid seed i).filter fun v =>
    x ≤ v.1 ∧ v.2 ≤ y ∧ v.1 < v.2 ∧ t ∈ Set.Icc v.1 v.2
  have mem : (x,y) ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hy⟩,le_rfl,le_rfl,lt,ht⟩
  obtain ⟨⟨a,d⟩,h,best⟩ := Finset.exists_min_image choices (fun v => v.2 - v.1) ⟨_,mem⟩
  obtain ⟨pair,xa,dy,ad,hit⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hd⟩ := Finset.mem_product.mp pair
  refine ⟨a,ha,d,hd,xa,dy,ad,hit,?_⟩
  intro z hz has
  rcases le_total t z with le|le
  · have left : (a,z) ∈ choices := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,has⟩,xa,hz.2.le.trans dy,hz.1,⟨hit.1,le⟩⟩
    exact hz.2.not_ge ((sub_le_sub_iff_right a).mp (best _ left))
  have right : (z,d) ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨has,hd⟩,xa.trans hz.1.le,dy,hz.2,⟨le,hit.2⟩⟩
  exact hz.1.not_ge ((sub_le_sub_iff_left d).mp (best _ right))

def Fresh (j : ℕ) (x y t : ℝ) (U : Set ℝ) (z : ℝ) : Prop :=
  z ∈ grid seed (j+1) ∧ z ∉ grid seed j ∧ z ∈ Set.Ioo x y ∧ z ∈ U ∧
  ∃ a ∈ grid seed j, ∃ d ∈ grid seed j,
    t ∈ Set.Icc a d ∧ Set.Icc a d ⊆ U ∧ a < z ∧ z < d ∧ z = (a+d)/2 ∧
    ∀ e ∈ Set.Ioo a d, e ∉ grid seed j

/-- No finite cut exhausts the available strict midpoint insertions,
even inside a prescribed open neighbourhood of an unrecorded parameter. -/
theorem available {i : ℕ} {x y t : ℝ} (hx : x ∈ grid seed i) (hy : y ∈ grid seed i)
    (lt : x < y) (ht : t ∈ Set.Icc x y) {U : Set ℝ} (openAt : U ∈ 𝓝 t) (start : ℕ) :
    ∃ j ≥ start, ∀ m ≥ j, ∃ z, Fresh seed m x y t U z := by
  obtain ⟨l,r,lr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp openAt
  have pos : 0 < min (t-l) (r-t) :=
    lt_min (sub_pos.mpr lr.1) (sub_pos.mpr lr.2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((y-x)/min (t-l) (r-t)) one_lt_two
  let m := max k start
  have ord : (y-x)/2^m < min (t-l) (r-t) := by
    apply (div_lt_iff₀ (pow_pos zero_lt_two m)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hk.trans_le (pow_le_pow_right₀ one_le_two (le_max_left _ _)))
  obtain ⟨a,ha,d,hd,xa,dy,ad,hit,width⟩ := bracket seed hx hy lt ht m
  have before : l < a := by
    have h : t-a < t-l := (sub_le_sub_right hit.2 a |>.trans_lt
      (width.le.trans_lt (ord.trans_le (min_le_left _ _))))
    exact (sub_lt_sub_iff_left t).mp h
  have after : d < r := by
    have h : d-t < r-t := (sub_le_sub_left hit.1 d).trans_lt
      (width.le.trans_lt (ord.trans_le (min_le_right _ _)))
    exact (sub_lt_sub_iff_right t).mp h
  refine ⟨i+m,(le_max_right k start).trans (Nat.le_add_left _ _),?_⟩
  intro j hj
  obtain ⟨a',ha',d',hd',aa,dd,lt',hit',gap⟩ :=
    adjacent seed (grows seed hj ha) (grows seed hj hd) ad hit
  have inside : Set.Icc a' d' ⊆ U := fun e he =>
    sub ⟨before.trans_le (aa.trans he.1),(he.2.trans dd).trans_lt after⟩
  obtain ⟨mid,small,large⟩ := between seed ha' hd' lt'
  exact ⟨_,mid,gap _ ⟨small,large⟩,⟨(xa.trans aa).trans_lt small,large.trans_le (dd.trans dy)⟩,
    inside ⟨small.le,large.le⟩,a',ha',d',hd',hit',inside,small,large,rfl,gap⟩


local notation "MatR" => Matrix (Fin n) (Fin n) ℝ
local notation "AR" => GL (Fin n) ℝ

/- Every real frame admits genuine affine matrix bisections in every
nonzero matrix direction. Keep the finite part of the given adele fixed. -/
omit [NeZero n] in
theorem segment (g : G) (v : MatR) (nz : v ≠ 0) :
    ∃ (r : ℝ) (line : ℝ → G), 0 < r ∧ line 0 = g ∧
      ContinuousOn line (Set.Icc 0 r) ∧ Set.InjOn line (Set.Icc 0 r) ∧
      (∀ t ∈ Set.Icc 0 r, finite n (line t) = finite n g ∧
        (arch n (line t)).val = (arch n g).val + t • v) ∧
      ∀ a ∈ Set.Icc 0 r, ∀ d ∈ Set.Icc 0 r,
        (arch n (line ((a+d)/2))).val + (arch n (line ((a+d)/2))).val =
          (arch n (line a)).val + (arch n (line d)).val := by
  let B := fun t : ℝ => (arch n g).val + t • v
  have hc : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
  have start : B 0 = (arch n g).val := by rw [show B 0 = _ + (0:ℝ) • v from rfl,zero_smul,add_zero]
  have good : {t | IsUnit (B t).det} ∈ 𝓝 (0:ℝ) := by
    have h : IsUnit (B 0).det := by
      rw [start,← Matrix.isUnit_iff_isUnit_det]
      exact (arch n g).isUnit
    refine Filter.mem_of_superset (hc.matrix_det.continuousAt.preimage_mem_nhds (isOpen_ne_fun continuous_id
      (continuous_const (y:=(0:ℝ))) |>.mem_nhds h.ne_zero)) (fun t ht => isUnit_iff_ne_zero.mpr ht)
  obtain ⟨l,u,lu,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  let r := u/2
  have pos : 0 < r := half_pos lu.2
  have ok (t : ℝ) (ht : t ∈ Set.Icc 0 r) : IsUnit (B t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (sub ⟨lu.1.trans_le ht.1,
      ht.2.trans_lt (half_lt_self lu.2)⟩)
  let A : ℝ → AR := fun t => if h : IsUnit (B t) then h.unit else arch n g
  have read (t : ℝ) (ht : t ∈ Set.Icc 0 r) : (A t).val = B t := by
    unfold A
    rw [dif_pos (ok t ht)]
    rfl
  have cont : ContinuousOn A (Set.Icc 0 r) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Units.continuous_iff.mpr
    have hf : Continuous (fun x : Set.Icc 0 r => B x.val) := hc.comp continuous_subtype_val
    refine ⟨hf.congr (fun x => (read _ x.property).symm),?_⟩
    change Continuous (fun x : Set.Icc 0 r => ((A x.val)⁻¹).val)
    simp_rw [GeneralLinearGroup.coe_inv,read _ (Subtype.property _)]
    apply continuous_iff_continuousAt.mpr
    intro t
    have det := (Matrix.isUnit_iff_isUnit_det _).mp (ok _ t.property)
    have inv : ContinuousAt Ring.inverse (B t.val).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ det.ne_zero
    exact (continuousAt_matrix_inv (B t.val) inv).comp (f:=fun x : Set.Icc 0 r => B x.val) hf.continuousAt
  let line := fun t => archEmbed (A t) * finiteEmbed (finite n g)
  have ar (t) : arch n (line t) = A t := by
    unfold line
    rw [map_mul,arch_archEmbed,arch_finiteEmbed,mul_one]
  have fe (t) : finite n (line t) = finite n g := by
    unfold line
    rw [map_mul,finite_archEmbed,finite_finiteEmbed,one_mul]
  refine ⟨r,line,pos,?_,(continuous_archEmbed.comp_continuousOn cont).mul continuousOn_const,
    ?_,fun t ht => ⟨fe t,(congrArg Units.val (ar t)).trans (read t ht)⟩,?_⟩
  · apply Foundations.NumberTheory.AbelianSurfaces.CyclicCut.joint _ (fe 0)
    rw [ar]
    exact Units.ext ((read 0 ⟨le_rfl,pos.le⟩).trans start)
  · intro a ha d hd he
    have eq : B a = B d := by rw [← read _ ha,← read _ hd,← ar,← ar d,he]
    exact smul_left_injective ℝ nz (add_left_cancel eq)
  intro a ha d hd
  have mid : (a+d)/2 ∈ Set.Icc 0 r := by
    refine ⟨div_nonneg (add_nonneg ha.1 hd.1) zero_le_two,?_⟩
    rw [div_le_iff₀ zero_lt_two,mul_two]
    exact add_le_add ha.2 hd.2
  rw [ar,ar a,ar d,read _ mid,read _ ha,read _ hd]
  unfold B
  rw [add_add_add_comm,← add_smul,add_halves,add_smul,add_add_add_comm]


/-- Refinement of the original shared carrier. No initial test is discarded,
and the same tower handles every later midpoint and every finite word. -/
def Refinement (hw : w ∈ S) (b : Shared.Tower w (windows seed T path) c ρ hw) : Prop :=
    (∀ m k, m ≤ k →
      Shared.proj w (windows seed T path) c (m+1) (b.val k).val = (b.val m).val) ∧
    (∀ i m, i ≤ m+1 → ∀ y ∈ requested (S:=S) seed path i, ∀ σ : Reader,
      readout T (stage w (b.val m).val).val σ y = readout T (field w c ρ) ρ y) ∧
    (∀ i m, i ≤ m+1 → ∀ x ∈ grid seed i, ∀ σ : Reader,
      readout T (stage w (b.val m).val).val σ (path x) =
        readout T (field w c ρ) ρ (path x)) ∧
    (∀ u : List Rows, ∃ k, ∀ i ≥ k, ∀ x ∈ grid seed i, ∀ a : Route u, ∀ m ≥ i, ∀ σ : Reader,
      readout T (stage w (b.val m).val).val σ (path x * walk u a) =
        readout T (field w c ρ) ρ (path x * walk u a))

theorem infinite (hn : 1 < n) :
    let W := windows seed T path
    CompleteSurvival.{0,0} (L:=fun m => ↥(Shared.level w W c ρ hw m))
      (Shared.restrict w W c ρ hw) ∧
    ∃! b : Shared.Tower w W c ρ hw, Refinement w seed T path c ρ hw b := by
  intro W
  obtain ⟨survival,⟨t⟩⟩ := Shared.survives w W c ρ hw
  refine ⟨survival,t,⟨fun _ _ h => Shared.compatible w W c ρ hw t h,
    replay w seed T path c ρ hw t hn,point w seed T path c ρ hw t hn,
    endpoints w seed T path c ρ hw t hn⟩,?_⟩
  intro u _
  exact (Shared.unique w W c ρ hw).unique (Shared.canonical w W c ρ hw u)
    (Shared.canonical w W c ρ hw t)


def endsAt (r : ℝ) (_ : ℕ) : Finset ℝ := {0,r}

theorem inside {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ∀ x ∈ grid (endsAt r) i, x ∈ Set.Icc 0 r := by
  have first (m : ℕ) (x : ℝ) (hx : x ∈ endsAt r m) : x ∈ Set.Icc 0 r := by
    rw [endsAt,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨le_rfl,hr.le⟩
    exact ⟨hr.le,le_rfl⟩
  induction i with
  | zero => exact first 0
  | succ k ih =>
    intro z hz
    rw [grid] at hz
    rcases Finset.mem_union.mp hz with past|now
    · rcases Finset.mem_union.mp past with old|mid
      · exact ih _ old
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp mid
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      have a := ih x hx
      have d := ih y hy
      change (x+y)/2 ∈ Set.Icc 0 r
      refine ⟨div_nonneg (add_nonneg a.1 d.1) zero_le_two,?_⟩
      rw [div_le_iff₀ zero_lt_two,mul_two]
      exact add_le_add a.2 d.2
    exact first _ _ now

def LocalGrid (r : ℝ) (path : ℝ → G) (j : ℕ) (t : ℝ) (U : Set G) (z : ℝ) : Prop :=
  z ∈ grid (endsAt r) (j+1) ∧ path z ∈ U ∧
  path z ∉ (grid (endsAt r) j).image path ∧
  ∃ a ∈ grid (endsAt r) j, ∃ d ∈ grid (endsAt r) j,
    t ∈ Set.Icc a d ∧ (∀ e ∈ Set.Icc a d, path e ∈ U) ∧
    a < z ∧ z < d ∧ z = (a+d)/2 ∧
    (∀ e ∈ Set.Ioo a d, e ∉ grid (endsAt r) j) ∧
    (arch n (path z)).val + (arch n (path z)).val =
      (arch n (path a)).val + (arch n (path d)).val

omit [NeZero n] in
theorem local_grid {r : ℝ} (pos : 0 < r) (ct : ContinuousOn path (Set.Icc 0 r))
    (inj : Set.InjOn path (Set.Icc 0 r))
    (mid : ∀ a ∈ Set.Icc 0 r, ∀ d ∈ Set.Icc 0 r,
      (arch n (path ((a+d)/2))).val + (arch n (path ((a+d)/2))).val =
        (arch n (path a)).val + (arch n (path d)).val)
    (t : ℝ) (ht : t ∈ Set.Icc 0 r) (U : Set G) (hU : U ∈ 𝓝 (path t)) (start : ℕ) :
    ∃ k ≥ start, ∀ j ≥ k, ∃ z, LocalGrid r path j t U z := by
  obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (show path ⁻¹' U ∈ 𝓝[Set.Icc 0 r] t from ct t ht hU)
  have left : 0 ∈ grid (endsAt r) 0 := Finset.mem_insert_self _ _
  have right : r ∈ grid (endsAt r) 0 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨k,hk,next⟩ := available (endsAt r) left right pos ht hV start
  refine ⟨k,hk,fun j hj => ?_⟩
  obtain ⟨z,hz,new,_,zV,a,ha,d,hd,bracket,Vad,az,zd,eq,gap⟩ := next j hj
  have zz := inside pos _ _ hz
  have aa := inside pos _ _ ha
  have dd := inside pos _ _ hd
  refine ⟨z,hz,sub ⟨zV,zz⟩,?_,a,ha,d,hd,bracket,?_,az,zd,eq,gap,?_⟩
  · rintro hit
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hit
    exact new ((inj (inside pos _ _ he) zz heq) ▸ he)
  · intro e he
    exact sub ⟨Vad he,aa.1.trans he.1,he.2.trans dd.2⟩
  rw [eq]
  exact mid _ aa _ dd

def Along (hw : w ∈ S) (r : ℝ) (line : ℝ → G) : Prop :=
  let W := windows (endsAt r) T line
  CompleteSurvival.{0,0} (L:=fun m => ↥(Shared.level w W c ρ hw m))
      (Shared.restrict w W c ρ hw) ∧
  ∃! b : Shared.Tower w W c ρ hw,
    Refinement w (endsAt r) T line c ρ hw b ∧
    ∀ t ∈ Set.Icc 0 r, ∀ U ∈ 𝓝 (line t), ∀ start : ℕ, ∀ u : List Rows,
      ∃ k ≥ start, ∀ j ≥ k, ∃ z, LocalGrid r line j t U z ∧
        ∀ m ≥ j+1, ∀ σ : Reader,
          readout T (stage w (b.val m).val).val σ (line z) =
            readout T (field w c ρ) ρ (line z) ∧
          ∀ a : Route u, readout T (stage w (b.val m).val).val σ (line z * walk u a) =
            readout T (field w c ρ) ρ (line z * walk u a)

theorem directions (hn : 1 < n) (g : G) (v : MatR) (nz : v ≠ 0) :
    ∃ (r : ℝ) (line : ℝ → G), 0 < r ∧ line 0 = g ∧
      ContinuousOn line (Set.Icc 0 r) ∧ Set.InjOn line (Set.Icc 0 r) ∧
      (∀ t ∈ Set.Icc 0 r, finite n (line t) = finite n g ∧
        (arch n (line t)).val = (arch n g).val + t • v) ∧
      Along w T c ρ hw r line := by
  obtain ⟨r,line,pos,root,ct,inj,aff,mid⟩ := segment g v nz
  obtain ⟨surv,b,ref,unique⟩ := infinite w (endsAt r) T line c ρ hw hn
  refine ⟨r,line,pos,root,ct,inj,aff,surv,b,⟨ref,?_⟩,fun a h => unique a h.1⟩
  intro t ht U hu start u
  obtain ⟨cut,ready⟩ := ref.2.2.2 u
  obtain ⟨k,le,next⟩ := local_grid line pos ct inj mid t ht U hu (max start cut)
  refine ⟨k,(le_max_left _ _).trans le,fun j hj => ?_⟩
  obtain ⟨z,hz⟩ := next j hj
  have reach : cut ≤ j+1 := (le_max_right _ _).trans ((le.trans hj).trans (Nat.le_succ _))
  exact ⟨z,hz,fun m hm σ => ⟨ref.2.2.1 (j+1) m (hm.trans (Nat.le_succ m)) z hz.1 σ,
    fun a => ready (j+1) reach z hz.1 a m hm σ⟩⟩

#print axioms directions

theorem stable_cut (hn : 1 < n) :
    let W := windows seed T path
    let f := Shared.restrict w W c ρ hw
    ∀ j, ∀ x ∈ stableImage (L:=fun m => ↥(Shared.level w W c ρ hw m)) f j, ∃! t : Shared.Tower w W c ρ hw,
      t.val j = x ∧ Refinement w seed T path c ρ hw t := by
  intro W f j x hx
  obtain ⟨cs,t,all,_⟩ := infinite w seed T path c ρ hw hn
  obtain ⟨s,hs⟩ := (cs.extension j x).mpr hx
  have same (a : Shared.Tower w W c ρ hw) : a = t :=
    (Shared.unique w W c ρ hw).unique (Shared.canonical w W c ρ hw a)
      (Shared.canonical w W c ρ hw t)
  exact ⟨t,⟨(same s) ▸ hs,all⟩,fun a _ => same a⟩

/-- The operator and the original history are selected before the
direction, the requested neighbourhood or the refinement depth. -/
theorem midpoint_survival (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (e : ℕ → Sites n) (σ : Reader) (A : Family S α),
      let raw := field w e σ
      let f := readout A raw σ
      JointRows w ∅ α e S ∧ Uniform S α A raw ∧
      f 1 = 1 ∧ IsCuspidal f ∧ Native w S f ∧
      (∀ p ∉ S, HasSatake p f (α p)) ∧
      (∀ r : Rows, ∀ g, rowValue α f r g = 0) ∧
      (∀ u : List Rows, ∀ g, traceAt f u g = profile α u * f g) ∧
      EveryColumn w α S f ∧
      (∀ init : ℕ → Finset ℝ, ∀ curve : ℝ → G,
        let W := windows init A curve
        (∃! t : Shared.Tower w W e σ hw, Refinement w init A curve e σ hw t) ∧
        ∀ j, ∀ x ∈ stableImage (L:=fun m => ↥(Shared.level w W e σ hw m)) (Shared.restrict w W e σ hw) j,
          ∃! t : Shared.Tower w W e σ hw, t.val j = x ∧ Refinement w init A curve e σ hw t) ∧
      ∀ g : G, ∀ v : MatR, v ≠ 0 →
        ∃ (r : ℝ) (line : ℝ → G), 0 < r ∧ line 0 = g ∧
          ContinuousOn line (Set.Icc 0 r) ∧ Set.InjOn line (Set.Icc 0 r) ∧
          (∀ t ∈ Set.Icc 0 r, finite n (line t) = finite n g ∧
            (arch n (line t)).val = (arch n g).val + t • v) ∧
          Along w A e σ hw r line := by
  obtain ⟨α,e,σ,A,joint,uniformity,one,cusp,native,sat,_,_,_,_,rows,words,cols,_⟩ :=
    batch w hw hn
  exact ⟨α,e,σ,A,joint,uniformity,one,cusp,native,sat,rows,words,cols,
    fun init curve => ⟨(infinite w init A curve e σ hw hn).2,
      stable_cut w init A curve e σ hw hn⟩,directions w A e σ hw hn⟩

#print axioms available
#print axioms infinite
#print axioms stable_cut
#print axioms midpoint_survival

end Midpoint
end JointSheets
end CrossColumns
end Singular
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace MidpointAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.startsWith "Ravel." || n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.midpoint_survival
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.batch,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.stable_cut,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.infinite,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.directions,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.available,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.adjacent,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.finite_input,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.endpoints,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.replay,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.Midpoint.segment,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.uniform,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.pin,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.onto,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.exchange,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.order_free,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.stationary,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.transport_cancel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.full_cancel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.carry_row,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.all_satake,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.channel,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.shear_pin,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.JointSheets.joint_identity,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.shared_selection, ``SheetSpan.fit, ``Shared.all_coordinates,
      ``Shared.all_words,``Shared.reread,``Shared.unique,
      ``SheetSpan.calibrate,``SheetSpan.differences,``nonreturn_orbit,``prime_slot,``compact_shear,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.every_column,
      ``split_return_at,``split_return,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.placed_cancel, ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.placed_level,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.all_residuals,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.equations,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.recover_local,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.factor,``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.aligned,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.choose_reader,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.unique_read,
      ``FullHistory.HeckeGame.Reverse.Singular.CrossColumns.finite_read,
      ``FullHistory.HeckeGame.prefix_field, ``frame_table,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.anchored_history,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.fill_pair,
      ``FullHistory.HeckeGame.realize, ``FullHistory.InvariantMove.available,
      ``PisotSpec.Reemission.field_mode_unique_of_boundary,
      ``FullHistory.HeckeGame.Reverse.Singular.ColumnMode.apply_both,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.combine_local,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.insert_row,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.anchor,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.survival,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.extend,
      ``FullHistory.HeckeGame.Reverse.Singular.Balanced.boundary_dimension,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.raw_discrepancy,
      ``FullHistory.HeckeGame.normalized_history,
      ``Foundations.Logic.Survival.complete_survival, ``FullHistory.Occupation.linked_read,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  for banned in [``FullHistory.HeckeGame.Reverse.Singular.Indexed.positive_depth,
      ``FullHistory.HeckeGame.Reverse.Singular.Indexed.transport] do
    if names.contains banned then throwError "Used aggregate transfer {banned}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end MidpointAudit

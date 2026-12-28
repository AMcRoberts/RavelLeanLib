import Foundations.Substitutions.Dynamics.SingularTiling
import research.CausalCylinderDisplacement
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ExitCarrier
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

open PisotSpec.NoRealTrap
noncomputable section
variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}

variable (len : sigma.LengthVec beta ell) (ex : 1 < beta) (x y : Fin n)
  (ν : History.Law) (i : ℕ)

open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

/-- Birth columns still unpaid at the terminal cut and old enough to
have reached the specified packet exit. -/
def oldMarks (ν : History.Law) (i t k : ℕ) :=
  (free ν i k).filter fun b => t < k-b

/-- The birth thresholds start at index one. Their ordering does not
require a cutoff on the initial radius. -/
private theorem birth_threshold {u v : ℕ} (hu : 1 ≤ u) (le : u ≤ v) :
    threshold u ≤ threshold v := by
  have half : (2:ℝ)⁻¹ ≤ SpectralBalance.depth 1 := by
    rw [SpectralBalance.depth,UV.Recut.radius,inv_inv,Nat.cast_one,one_add_one_eq_two]
    exact (show (2:ℝ)⁻¹ ≤ 1 - 2⁻¹ by norm_num).trans
      (Real.one_sub_inv_le_log_of_pos zero_lt_two)
  have du := half.trans (depth_mono hu)
  have invu := inv_anti₀ (inv_pos.mpr zero_lt_two) du
  rw [inv_inv] at invu
  have nn : 0 ≤ targetMean u := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left invu zero_le_two).trans (by norm_num : (2:ℝ)*2 ≤ 8))
  have inc : targetMean u ≤ targetMean v :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ ((inv_pos.mpr zero_lt_two).trans_le du) (depth_mono le)) zero_le_two) _
  rw [threshold,threshold,UV.Recut.radius,UV.Recut.radius,div_inv_eq_mul,div_inv_eq_mul]
  exact mul_le_mul inc (add_le_add_left (Nat.cast_le.mpr le) _)
    (by positivity) (nn.trans inc)

/-- One suffix, read in the original column indices, at every cut. -/
theorem age_columns (k : ℕ) :
    ∃ a ≤ k, free ν i k = Finset.Icc a k ∧
      ATG.census ν i k = k+1-a ∧
      ∀ t, oldMarks ν i t k = Finset.Ico a (k-t) := by
  have born : k ∈ free ν i k := free_iff.mpr ⟨le_rfl,by
    rintro ⟨_,h,l,_⟩
    exact h.not_ge l⟩
  let a := (free ν i k).min' ⟨k,born⟩
  have first : a ∈ free ν i k := Finset.min'_mem _ _
  have ak : a ≤ k := (free_iff.mp first).1
  have interval : free ν i k = Finset.Icc a k := by
    ext j
    rw [Finset.mem_Icc]
    refine ⟨fun h => ⟨Finset.min'_le _ _ h,(free_iff.mp h).1⟩,?_⟩
    rintro ⟨aj,jk⟩
    refine free_iff.mpr ⟨jk,?_⟩
    rintro ⟨r,rk,jr,vis,hit⟩
    apply (free_iff.mp first).2
    refine ⟨r,rk,aj.trans jr,vis,lt_of_le_of_lt ?_ hit⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (birth_threshold (by omega) (by omega)) (tick_pos _).le))
      (sq_nonneg _)
  refine ⟨a,ak,interval,?_,?_⟩
  · have cuts : (Finset.range (k+1)).filter (fun r =>
        ((ATG.geometry ν i (k-r)).capacity r).det = 0) = Finset.range (k+1-a) := by
      ext r
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,
        (ATG.geometry ν i (k-r)).det_capacity_eq_zero_iff]
      constructor
      · rintro ⟨hr,j,hj⟩
        obtain ⟨le,no⟩ := (ATG.surviving ν i (k-r) r j).mp hj
        rw [Nat.sub_add_cancel (by omega : r ≤ k)] at no
        have low : a ≤ j := Finset.min'_le _ _ (free_iff.mpr ⟨by omega,no⟩)
        omega
      intro lt
      refine ⟨by omega,a,(ATG.surviving ν i (k-r) r a).mpr ⟨by omega,?_⟩⟩
      rw [Nat.sub_add_cancel (by omega : r ≤ k)]
      exact (free_iff.mp first).2
    rw [ATG.census,cuts,Finset.card_range]
  intro t
  ext b
  rw [oldMarks,Finset.mem_filter,interval,Finset.mem_Icc,Finset.mem_Ico]
  omega

theorem census_count (k : ℕ) : (ATG.census ν i k : ℝ) = count ν i k := by
  obtain ⟨_,_,eq,c,_⟩ := age_columns ν i k
  rw [population,eq,Nat.card_Icc,c]

theorem old_count (t k : ℕ) :
    ((oldMarks ν i t k).card : ℝ) = max 0 (count ν i k - ((t+1:ℕ):ℝ)) := by
  obtain ⟨a,_,eq,_,old⟩ := age_columns ν i k
  rw [population,eq,Nat.card_Icc,old,Nat.card_Ico]
  by_cases le : t+1 ≤ k+1-a
  · rw [max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr le)),← Nat.cast_sub le]
    exact congrArg Nat.cast (by omega)
  rw [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge le))),
    Nat.sub_eq_zero_of_le (by omega : k-t ≤ a),Nat.cast_zero]

#print axioms age_columns
#print axioms census_count

theorem price_exact : ATG.price ν i = costAt ν i := by
  funext k
  rw [ATG.price]
  simp_rw [census_count]
  rfl

theorem price_count :
    BddAbove (Set.range (ATG.price ν i)) ↔
      Summable (fun k => tick (i+k) * count ν i k) := by
  have nn (k : ℕ) : 0 ≤ tick (i+k) * count ν i k :=
    mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun b _ => (bounds ν i b k).1)
  rw [price_exact]
  constructor
  · rintro ⟨B,cap⟩
    exact summable_of_sum_range_le nn (c := B) fun k => cap (Set.mem_range_self k)
  intro finite
  refine ⟨∑' k, tick (i+k) * count ν i k,?_⟩
  rintro _ ⟨k,rfl⟩
  exact finite.sum_le_tsum _ (fun j _ => nn j)

#print axioms price_count


#print axioms old_count
#print axioms price_exact

open PisotSpec.AdelicSadic SadicGeomContext
variable [NeZero n] (E : PisotSpec.AdelicSadic.Family n)

open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Foundations.Substitutions.Model.PisotMassGap
local notation "V" => Fin n → ℤ

def stepVector (x y : Fin n) : V := Pi.single x 1 - Pi.single y 1

def stepsAcross (k p : ℕ) : ℤ := (k+1:ℕ) - (((k+1+p)/2 : ℕ) : ℤ)

omit [NeZero n] in
theorem boundary_step (k p : ℕ) :
    boundarySite x y k p = stepsAcross k p • stepVector x y := by
  funext b
  simp only [boundarySite,clockSite,site,stepVector,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    Pi.single_apply,smul_eq_mul]
  by_cases a : b = x <;> by_cases c : b = y <;>
    simp only [a,c,ite_true,ite_false,mul_zero,sub_self,
      add_zero] <;> unfold stepsAcross <;> split_ifs <;> omega

omit [NeZero n] in
theorem step_overlap (a : E.ι) :
    IsOverlap E.ell (x,y,observedLength E.ell (stepVector x y)) := by
  have pos := (E.lengths a).1
  rw [stepVector,length_sub,length_single,length_single]
  exact ⟨sub_lt_self _ (pos y),neg_lt_sub_iff_lt_add.mpr
    (lt_add_of_pos_right _ (pos x))⟩

omit [NeZero n] in
theorem step_pool (hn : 2 ≤ n) (ne : x ≠ y) :
    ∃ P : LatticePool E, P.HasSmall ∧ ∀ a : E.ι, ∃ j : (P.packet a).NC,
      P.offset j.val = stepVector x y := by
  obtain ⟨P,small,all⟩ := lattice_pool E hn x {stepVector x y}
  refine ⟨P,small,fun a => ?_⟩
  let v : P.Node := ⟨_,all _ (Finset.mem_singleton_self _) x y (step_overlap x y E a)⟩
  have h : (P.packet a).coincidence v = false := (P.nc a v).mpr fun co => ne co.1
  exact ⟨⟨v,h⟩,P.offset_eq v _ rfl⟩

omit [NeZero n] in
theorem lift_boundary (a : E.ι) (hn : 2 ≤ n) (ne : x ≠ y) :
    ∃ P : LatticePool E, P.HasSmall ∧ ∃ j : (P.packet a).NC,
    ∃ l u, P.FirstExit a j l u ∧ P.offset j.val = stepVector x y ∧
      ∀ k p, (exitEquiv E l (boundarySite x y k p)).val =
        (boundarySite x y k p, -(stepsAcross k p • u)) := by
  obtain ⟨P,small,nodes⟩ := step_pool x y E hn ne
  obtain ⟨j,off⟩ := nodes a
  obtain ⟨l,u,hit⟩ := P.has_exit a hn j
  refine ⟨P,small,j,l,u,hit,off,fun k p => ?_⟩
  change (_, -(E.mat^l *ᵥ boundarySite x y k p)) = _
  rw [P.exit_identity a hit,off,boundary_step,mulVec_smul]


open Foundations.Substitutions.Model
variable {E} (P : LatticePool E) (a : E.ι)
local notation "Packet" => P.packet a

def lifespan (H : ℕ) (j : (Packet).NC) :=
  ∑ r ∈ Finset.range H, (Packet).ncKernel.survival () r j

omit [NeZero n] in
theorem lifetime_identity (H : ℕ) (j : (Packet).NC) :
    ((1 - (Packet).neutralSurvival) *ᵥ lifespan P a H) j =
      1 - (Packet).ncKernel.survival () H j := by
  rw [sub_mulVec,one_mulVec,Pi.sub_apply]
  change _ - ∑ k, (Packet).neutralSurvival j k * lifespan P a H k = _
  unfold lifespan
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ),← Finset.sum_sub_distrib]
  exact Finset.sum_range_sub' (fun r => (Packet).ncKernel.survival () r j) H

omit [NeZero n] in
theorem lifetime_defect (H : ℕ) :
    P.defect a (lifespan P a H) ≤ (Fintype.card (Packet).NC : ℝ) := by
  rw [LatticePool.defect,← Finset.card_univ,← nsmul_one,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lifetime_identity]
  exact pow_le_one₀ (sub_nonneg.mpr ((Packet).ncKernel.survival_le_one () H j))
    (sub_le_self _ ((Packet).ncKernel.survival_nonneg () H j))

omit [NeZero n] in
theorem lifetime_cap [Nonempty (Packet).NC] (hn : 2 ≤ n) (H : ℕ) (j : (Packet).NC) :
    lifespan P a H j ≤ Real.sqrt
      ((Fintype.card (Packet).NC : ℝ) / (Packet).neutralGroundEnergy) := by
  have pos := (Packet).neutral_ground_positive_iff_access.mpr (P.access a hn)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ pos,mul_comm]
  have full : (Packet).neutralGroundEnergy * (∑ k, (lifespan P a H k)^2) ≤
      P.defect a (lifespan P a H) :=
    gram_leastEigenvalue_quadratic_bound (1-(Packet).neutralSurvival) _
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun k _ => sq_nonneg (lifespan P a H k)) (Finset.mem_univ j)) pos.le).trans
    (full.trans (lifetime_defect P a H))

def liveCount (j : (Packet).NC) (k : ℕ) :=
  ∑ b ∈ Finset.range (k+1), live ν i b k * (Packet).ncKernel.survival () (k-b) j

omit [NeZero n] in
theorem live_le (j : (Packet).NC) (k : ℕ) :
    liveCount ν i P a j k ≤ lifespan P a (k+1) j := by
  refine le_trans (Finset.sum_le_sum fun b _ =>
    mul_le_of_le_one_left ((Packet).ncKernel.survival_nonneg () (k-b) j)
      (bounds ν i b k).2) ?_
  exact (Finset.sum_range_reflect (fun r => (Packet).ncKernel.survival () r j) (k+1)).le


/-- The indexed address has a known horizontal contribution. Only the
total width of the mark column is needed to read the remaining count. -/
def columnWidth (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n) : ℤ :=
  ∑ l, M l b

def birthTest (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (z : V) : ℝ :=
  live ν i (((∑ l, z l) - (k : ℤ) * columnWidth M x) / columnWidth M y).toNat k

omit [NeZero n] in
theorem transported_count (M : Matrix (Fin n) (Fin n) ℤ) (k b : ℕ) :
    (∑ l, (M *ᵥ site x y k b) l) =
      (k : ℤ) * columnWidth M x + (b : ℤ) * columnWidth M y := by
  have one (z : Fin n) (j : ℤ) (l : Fin n) :
      (M *ᵥ Pi.single z j) l = j * M l z := by
    rw [Matrix.mulVec_single]
    exact mul_comm _ _
  simp only [site,mulVec_add,Pi.add_apply,one,Finset.sum_add_distrib,columnWidth,Finset.mul_sum]

omit [NeZero n] in
theorem read_column (M : Matrix (Fin n) (Fin n) ℤ) (k b : ℕ)
    (liveColumn : columnWidth M y ≠ 0) :
    birthTest x y ν i M k (M *ᵥ site x y k b) = live ν i b k := by
  rw [birthTest,transported_count,add_sub_cancel_left,Int.mul_ediv_cancel _ liveColumn,
    Int.toNat_natCast]

omit [NeZero n] in
theorem birth_read (r k b : ℕ) :
    birthTest x y ν i (E.mat^r) k (E.mat^r *ᵥ site x y k b) = live ν i b k := by
  apply read_column
  let t := Classical.choice E.nonemptyι
  have eq := WedgeRigidity.ab_iter_single (E.subst t) r y
  rw [E.same_mat,Matrix.mulVec_single_one] at eq
  have width : columnWidth (E.mat^r) y = ((E.subst t).iter r y).length := by
    unfold columnWidth
    rw [← SingularTiling.sum_ab,eq]
    rfl
  rw [width]
  exact Int.ofNat_ne_zero.mpr (List.length_pos_iff.mpr
    (SingularTiling.seam_iter_ne_nil (E.lengths t) (zero_lt_one.trans E.pisot.2.1) r y)).ne'

#print axioms read_column

def survivingRead (j : (Packet).NC) (k b : ℕ) :=
  (P.liveTransfer a)^[k-b]
    (fun h z => birthTest x y ν i (E.mat^(k-b)) k (P.offset h.val + z))
      j (site x y k b - P.offset j.val)

def exitedRead (j : (Packet).NC) (k b : ℕ) :=
  P.sweep (List.replicate (k-b) a)
    (fun h z => birthTest x y ν i (E.mat^(k-b)) k (P.offset h + z))
      j.val (site x y k b - P.offset j.val) - survivingRead x y ν i P a j k b

omit [NeZero n] in
theorem surviving_exact (j : (Packet).NC) (k b : ℕ) :
    survivingRead x y ν i P a j k b = live ν i b k * (Packet).ncKernel.survival () (k-b) j := by
  rw [survivingRead,P.live_sweep]
  dsimp only
  rw [add_sub_cancel, birth_read x y ν i (E := E),mul_comm]

omit [NeZero n] in
theorem exited_exact (j : (Packet).NC) (k b : ℕ) :
    exitedRead x y ν i P a j k b =
      ∑ t ∈ Finset.range (k-b), ((Packet).ncKernel.survival () t j -
        (Packet).ncKernel.survival () (t+1) j) * live ν i b k := by
  rw [exitedRead,survivingRead,P.first_entry_split]
  simp only [add_sub_cancel,birth_read x y ν i (E := E)]

def postCount (j : (Packet).NC) (k : ℕ) :=
  ∑ b ∈ Finset.range (k+1), exitedRead x y ν i P a j k b

omit [NeZero n] in
theorem population_split (j : (Packet).NC) (k : ℕ) :
    liveCount ν i P a j k + postCount x y ν i P a j k = count ν i k := by
  rw [liveCount,postCount,← Finset.sum_add_distrib,count]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← surviving_exact x y ν i P a,exitedRead,add_sub_cancel,P.pullback_sweep]
  simp only [List.length_replicate,add_sub_cancel,birth_read x y ν i (E := E)]

omit [NeZero n] in
theorem all_live_paid [Nonempty (Packet).NC] (hn : 2 ≤ n) (j : (Packet).NC) :
    Summable (fun k => tick (i+k) * liveCount ν i P a j k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (tick_pos _).le
    (Finset.sum_nonneg fun b _ => mul_nonneg (bounds ν i b k).1
      ((Packet).ncKernel.survival_nonneg () (k-b) j))) (fun k => ?_)
    ((ticks_sum i).mul_right (Real.sqrt
      ((Fintype.card (Packet).NC : ℝ) / (Packet).neutralGroundEnergy)))
  exact mul_le_mul_of_nonneg_left ((live_le ν i P a j k).trans
    (lifetime_cap P a hn _ j)) (tick_pos _).le


omit [NeZero n] in
theorem native_lift_cost (hn : 2 ≤ n) (ne : x ≠ y) :
    ∃ R : LatticePool E, R.HasSmall ∧ ∀ act : E.ι,
      ∃ _ : Nonempty (R.packet act).NC, 0 < massGap (R.packet act) ∧
      ∃ j : (R.packet act).NC, R.offset j.val = stepVector x y ∧
        (∃ l u, R.FirstExit act j l u ∧
          ∀ k p, (exitEquiv E l (boundarySite x y k p)).val =
            (boundarySite x y k p, -(stepsAcross k p • u))) ∧
        (∀ k, (∑ b ∈ Finset.range (k+1), survivingRead x y ν i R act j k b) +
          postCount x y ν i R act j k = count ν i k) ∧
        Summable (fun k => tick (i+k) *
          ∑ b ∈ Finset.range (k+1), survivingRead x y ν i R act j k b) := by
  obtain ⟨R,small,nodes⟩ := step_pool x y E hn ne
  refine ⟨R,small,fun act => ?_⟩
  obtain ⟨inst,gap⟩ := R.positive_mass act hn small
  obtain ⟨j,off⟩ := nodes act
  obtain ⟨l,u,hit⟩ := R.has_exit act hn j
  refine ⟨inst,gap,j,off,⟨l,u,hit,fun k p => ?_⟩,?_,?_⟩
  · change (_, -(E.mat^l *ᵥ boundarySite x y k p)) = _
    rw [R.exit_identity act hit,off,boundary_step,mulVec_smul]
  · intro k
    simp_rw [surviving_exact x y ν i R act]
    exact population_split x y ν i R act j k
  simp_rw [surviving_exact x y ν i R act]
  exact all_live_paid ν i R act hn j


/- One common depth and a single indexed prefix pair per directive
block. Signed multiplicity is retained on every Wilson boundary. -/
omit [NeZero n] in
theorem uniform_prefix_lift (E : AdelicSadic.Family n) (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ w : List E.ι, N ≤ w.length →
      let X := (E.block w).img x
      let Y := (E.block w).img y
      ∃ r : Fin X.length, ∃ s : Fin Y.length, X.get r = Y.get s ∧
        ∀ k p, let v := boundarySite x y k p
               let u := stepsAcross k p • (cut X r.val - cut Y s.val)
               (exitEquiv E w.length v).val = (v,-u) ∧
               physicalHistory E w.length (v,-u) = 0 := by
  let a := Classical.arbitrary E.ι
  obtain ⟨N,all⟩ := E.uniform_coincidence hn {stepVector x y}
  refine ⟨N,fun w long => ?_⟩
  obtain ⟨o,⟨r,s,hr,hs,rfl,_⟩,label,zero⟩ :=
    all w long x y _ (Finset.mem_singleton_self _) (step_overlap x y E a)
  let X := (E.block w).img x
  let Y := (E.block w).img y
  change E.beta^w.length * observedLength E.ell (stepVector x y) +
    Subst.pos E.ell Y s - Subst.pos E.ell X r = 0 at zero
  have correction : cut X r - cut Y s = E.mat^w.length *ᵥ stepVector x y := by
    apply sub_eq_zero.mp
    apply length_faithful E a
    rw [length_sub,length_sub,← pos_cut,← pos_cut,← E.same_mat a,length_pow (E.lengths a)]
    exact sub_eq_zero.mpr ((sub_eq_iff_eq_add).mpr (sub_eq_zero.mp zero).symm)
  refine ⟨⟨r,hr⟩,⟨s,hs⟩,label,fun k p => ?_⟩
  change (exitEquiv E w.length (boundarySite x y k p)).val =
      (boundarySite x y k p,-(stepsAcross k p • (cut X r - cut Y s))) ∧
    physicalHistory E w.length (boundarySite x y k p,-(stepsAcross k p • (cut X r - cut Y s))) = 0
  have eq : (exitEquiv E w.length (boundarySite x y k p)).val =
      (boundarySite x y k p,-(stepsAcross k p • (cut X r - cut Y s))) := by
    change (_, -(E.mat^w.length *ᵥ boundarySite x y k p)) = _
    rw [correction,boundary_step,mulVec_smul]
  refine ⟨eq,?_⟩
  rw [← eq]
  exact (exitEquiv E w.length (boundarySite x y k p)).property

omit [NeZero n] in
theorem post_criterion [Nonempty (Packet).NC] (hn : 2 ≤ n)
    (j : (Packet).NC) :
    BddAbove (Set.range (ATG.price ν i)) ↔
      Summable (fun k => tick (i+k) * postCount x y ν i P a j k) := by
  rw [price_count]
  have paid := all_live_paid ν i P a hn j
  constructor
  · intro h
    refine (h.sub paid).congr fun k => ?_
    rw [← population_split x y ν i P a j k,mul_add,add_sub_cancel_left]
  intro h
  refine (paid.add h).congr fun k => ?_
  rw [← mul_add,population_split x y ν i P a j k]

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.step_pool
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.lift_boundary
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.lifetime_identity
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.lifetime_defect
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.lifetime_cap
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.birth_read
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.surviving_exact
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.exited_exact
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.population_split
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.all_live_paid
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.native_lift_cost
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.uniform_prefix_lift
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.post_criterion

import research.WilsonCommonView
import research.LocalWilsonGeometry
import research.CausalCylinderCrossing
import research.CausalCylinderExit
import Foundations.Substitutions.AdelicSadic.Volumes
import Foundations.Substitutions.AdelicSadic.ContactVolume

/-! First coincidence on the signed sector of a Wilson record. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar.Surface (LatticePool)
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext
open MeasureTheory Filter Topology _root_.YangMills Matrix
open scoped Classical InnerProductSpace
noncomputable section

variable {E : Family 4} (P : LatticePool E) (a : E.ι)

def fraction (j : (P.packet a).NC) (k : ℕ) : ℝ :=
  1 - (P.packet a).ncKernel.survival () k j

theorem fraction_sum (j : (P.packet a).NC) (k : ℕ) :
    ∑ t ∈ Finset.range k, Waiting.ReturnPair.releaseAt P a j t = fraction P a j k :=
  Finset.sum_range_sub' (fun t => (P.packet a).ncKernel.survival () t j) k

/-- Direct finite accessibility gives one depth for all letters and roots.
The choice of root may change at each subsequent refinement. -/
theorem uniform_release :
    ∃ D : ℕ, ∀ k ≥ D, ∀ b : E.ι, ∀ j : (P.packet b).NC, 0 < fraction P b j k := by
  let : Fintype E.ι := Fintype.ofFinite _
  have first (b : E.ι) (j : (P.packet b).NC) : ∃ t, 0 < fraction P b j t := by
    obtain ⟨t,hit⟩ := (reaches (P.packet b) j).mp (P.access b (by decide) j)
    refine ⟨t,lt_of_le_of_ne
      (sub_nonneg.mpr ((P.packet b).ncKernel.survival_le_one () t j)) ?_⟩
    intro eq
    apply hit
    change fraction P b j t ^ 2 = 0
    rw [← eq,zero_pow (by decide : 2 ≠ 0)]
  let d := fun b => Finset.univ.sup (fun j => Nat.find (first b j))
  refine ⟨Finset.univ.sup d,fun k hk b j => ?_⟩
  have t : Nat.find (first b j) ≤ d b := Finset.le_sup
    (f := fun i => Nat.find (first b i)) (Finset.mem_univ j)
  have mono : Monotone (fraction P b j) :=
    monotone_nat_of_le_succ fun l => sub_le_sub_left
      ((P.packet b).ncKernel.survival_antitone_step () l j) _
  exact (Nat.find_spec (first b j)).trans_le
    (mono (t.trans ((Finset.le_sup (f := d) (Finset.mem_univ b)).trans hk)))

theorem filtered_entry (f : (Fin 4 → ℤ) → ℝ) (z : Fin 4 → ℤ) (k : ℕ)
    (j : (P.packet a).NC) :
    ∑ t ∈ Finset.range k, P.indexedFirstEntry a f k t j z =
      fraction P a j k * f ((E.mat ^ k) *ᵥ (P.offset j.val + z)) := by
  rw [← fraction_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t ht =>
    P.indexedFirstEntry_exact a f (Finset.mem_range.mp ht) j z

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A₀ : History.Family g s}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g s) A₀) W S row base rows}
  (B : Action (grid g s) A₀ K) (Q : Translation B)

/-- Undo the frame change only after collecting the signed exits. -/
def recovered (j : (P.packet a).NC) (k : ℕ) (x : CrossTime.sectorSpace B) :=
  realShift B Q (-offset (P.packet a) j)
    ((fraction P a j k : ℂ)⁻¹ •
      (returnedState B (P.packet a) Q x 0 j - returnedState B (P.packet a) Q x k j))

theorem recover_state (j : (P.packet a).NC) (k : ℕ) (hp : 0 < fraction P a j k)
    (x : CrossTime.sectorSpace B) : recovered P a B Q j k x = x := by
  rw [recovered, transfer_iterate, transfer_iterate, lifted, lifted,
    ← sub_smul, ← Complex.ofReal_sub]
  change realShift B Q _ ((fraction P a j k : ℂ)⁻¹ •
    ((fraction P a j k : ℂ) • realShift B Q (offset (P.packet a) j) x)) = x
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'), shift_add, add_neg_cancel]
  exact Q.zero x

theorem full_read (hs : 0 < s) (u : Moves) (t : ℝ) (ht : 0 < t) :
    bandRead B Set.univ u t = S.timeRead t := by
  rw [NativePisotInterface.Singular.Past.Wilson.bandRead, dif_pos ht, band_weight B hs MeasurableSet.univ u ht,
    setIntegral_univ, S.pair.spectral.2.2.2.2.1 t ht]
  rfl

open Foundations.Substitutions.Evolution HistorySupport LorentzChart

/-- The scale is the actual ratio of transverse prism measures. -/
def prismRatio (O : Local.Observer E) (i : Fin 4) (w : List (Fin 4)) (k : ℕ) :=
  let G := canonicalCtx E
  G.area (G.branch k w '' G.subtile O.seq i) / G.area (G.subtile O.seq i)

theorem prism_exact (O : Local.Observer E) (i : Fin 4) (w : List (Fin 4)) (k : ℕ) :
    prismRatio O i w k = (E.beta ^ k)⁻¹ := by
  let G := canonicalCtx E
  have pos := G.subtile_positive (by decide) rfl O.seq i
  unfold prismRatio
  dsimp only
  rw [G.area_branch k w (G.compact_subtile O.seq i), mul_div_cancel_right₀ _ pos.ne']

theorem observer_balance (O : Local.Observer E) (u : Local.Receiver O)
    (i : Fin 4) (w : List (Fin 4)) :
    Tendsto (fun k => LorentzChart.spatial (Local.event O a k u)) atTop (𝓝 0) ∧
    ∀ k, LorentzChart.time (Local.event O a k u) * prismRatio O i w k = u.atTime := by
  refine ⟨Local.space_contracts O a u,fun k => ?_⟩
  have h : 0 < E.beta := zero_lt_one.trans E.pisot.2.1
  rw [prism_exact, Local.event, pos_time, mul_comm _ u.atTime, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k h.ne'), mul_one]

theorem prism_zoom (O : Local.Observer E) (i : Fin 4) (w : List (Fin 4)) (k : ℕ) :
    zoomWeight (prismRatio O i w k) =
      ((k : ℝ) * Real.log E.beta)^2 / (E.beta ^ k)^8 := by
  rw [prism_exact, zoomWeight, inv_inv, Real.log_pow, inv_pow, div_eq_mul_inv, mul_comm]

/-- The inverse is at the vector level, so the squared fraction occurs
exactly once in the reading. -/
theorem prism_read (hs : 0 < s) (O : Local.Observer E) (i : Fin 4) (w : List (Fin 4))
    (k : ℕ) (j : (P.packet a).NC) (hp : 0 < fraction P a j k) (u : Moves) :
    zoomWeight (prismRatio O i w k) * S.timeRead (prismRatio O i w k) =
      ((k : ℝ) * Real.log E.beta)^2 *
        exitResponse B (P.packet a) Q u Set.univ k j (prismRatio O i w k) /
        ((E.beta ^ k)^8 * fraction P a j k ^ 2) := by
  have ht : 0 < prismRatio O i w k := by
    rw [prism_exact]
    exact inv_pos.mpr (pow_pos (zero_lt_one.trans E.pisot.2.1) k)
  rw [prism_zoom, exit_read, full_read B hs u _ ht, div_mul_eq_mul_div,
    ← mul_assoc, mul_right_comm _ ((1 - _)^2)]
  exact (mul_div_mul_right _ _ (pow_ne_zero 2 hp.ne')).symm

/-- Read a signed observable after first entry, summing the occurrence
indices before dividing by their common mass. Pull back only on the
image of the integral refinement, even at nonunit determinant. -/
def conditioned (j : (P.packet a).NC) (k : ℕ)
    (f : (Fin 4 → ℤ) → ℝ) (z : Fin 4 → ℤ) :=
  (∑ t ∈ Finset.range k, P.indexedFirstEntry a
    (f ∘ Function.invFun (E.mat ^ k).mulVec) k t j (z - P.offset j.val)) /
      fraction P a j k

theorem conditioned_exact (j : (P.packet a).NC) (k : ℕ) (hp : 0 < fraction P a j k)
    (f : (Fin 4 → ℤ) → ℝ) (z : Fin 4 → ℤ) :
    conditioned P a j k f z = f z := by
  have hinj : Function.Injective (E.mat ^ k).mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [Matrix.det_pow]; exact pow_ne_zero k E.nonsingular)
  rw [conditioned, filtered_entry, add_sub_cancel, Function.comp_apply,
    Function.leftInverse_invFun hinj z, mul_div_cancel_left₀ _ hp.ne']

/-- One array of all mesh, volume and separation indices on the surviving thread. -/
def axialArray (b : Thread (Fine.forgetGrid g s)) (z : Fin 4 → ℤ) :=
  Fine.axialReading g s b 1 (z 0).toNat (z 1).toNat (z 2).toNat

def exitRow (j : (P.packet a).NC) (k : ℕ) (b : Thread (Fine.forgetGrid g s))
    (N p i : ℕ) :=
  conditioned P a j k (axialArray b) ![(N : ℤ),(p : ℤ),(i : ℤ),0]

def exitSignal (j : (P.packet a).NC) (k : ℕ) (b : Thread (Fine.forgetGrid g s))
    (N p : ℕ) (r : ℝ) :=
  zoomWeight r * exitRow P a j k b N p (oddAddress N r)

theorem exitRow_exact (j : (P.packet a).NC) (k : ℕ) (hp : 0 < fraction P a j k)
    (hs : 0 < s) (b : Thread (Fine.forgetGrid g s)) (N p : ℕ) :
    exitRow P a j k b N p = CloverNative.read g s N p := by
  funext i
  rw [exitRow, conditioned_exact P a j k hp, axialArray,
    Fine.axial_read g s hs, moment_read, one_pow, one_mul]
  rfl

theorem exitSignal_exact (j : (P.packet a).NC) (k : ℕ) (hp : 0 < fraction P a j k)
    (hs : 0 < s) (b : Thread (Fine.forgetGrid g s)) (N p : ℕ) :
    exitSignal P a j k b N p = signal g s N p := by
  funext r
  rw [exitSignal, exitRow_exact P a j k hp hs b N p]
  rfl

/-- Read the actual population witnessing the retained grid. Changing
the prefix can change the witness, but all its signed entries are fixed. -/
theorem read_grid (b : Thread (Fine.forgetGrid g s)) (z : Fine.Grid) :
    ∃ n, ∃ R : FiniteRow g s z.2.1 z.2.2 n,
      R.amplitude = CloverNative.scale g s z.2.1 z.2.2 ∧
      ∀ v x, Fine.read g s b z v x = R.word (traceNormalization g s z.2.1) v x := by
  let k := gridIndex z
  obtain ⟨n,w,V,data⟩ := Fine.finite_prefix g s k (b.val k)
  let j := Fin.last k
  let R := fun y : Fine.Grid => Fine.population g s w V y
  obtain ⟨_,amp,words,_⟩ := data j
  have eq : (b.val k).val j = Fine.evaluate g s w V (gridIndex.symm k) :=
    funext fun v => funext fun x => (words v x).trans (Fine.evaluate_word g s w V _ v x).symm
  have transfer (y t : Fine.Grid) (h : y = t) :
      (congrArg (Fine.Values g s) h).mp (Fine.evaluate g s w V y) =
        Fine.evaluate g s w V t := by
    subst t
    rfl
  have agree : Fine.read g s b z = Fine.evaluate g s w V z := by
    unfold Fine.read
    rw [eq]
    exact transfer _ _ (gridIndex.symm_apply_apply z)
  have scaleEq : (R (gridIndex.symm (gridIndex z))).amplitude =
      CloverNative.scale g s (gridIndex.symm (gridIndex z)).2.1
        (gridIndex.symm (gridIndex z)).2.2 := amp
  rw [Equiv.symm_apply_apply] at scaleEq
  exact ⟨n,R z,scaleEq,fun v x => (congrFun (congrFun agree v) x).trans
    (Fine.evaluate_word g s w V z v x)⟩

/-- One population evaluates all tests and labels of a retained arity,
with any number of scaled insertions, at every later prefix. -/
theorem finite_smear (hs : 0 < s) (b : Thread (Fine.forgetGrid g s)) (d N p : ℕ) :
    ∃ n, ∃ R : FiniteRow g s N p n, R.amplitude = CloverNative.scale g s N p ∧
    ∀ v : Fin d → Bands.Token, ∀ t : WilsonFamily.SeparatedTest d, ∀ extra : ℕ,
      Fine.tableSmear g s b N p v t extra =
        ((family g s).mesh N : ℂ) ^ (4*d) *
          ∑ z : Sites g s N p d, t (Bands.locate (family g s) N p z) *
            R.word (traceNormalization g s N) v z := by
  obtain ⟨n,R,amp,words⟩ := read_grid b (d,N,p)
  refine ⟨n,R,amp,fun v t extra => ?_⟩
  rw [Fine.table_value g s hs,Fine.smear]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => ?_)
  exact congrArg (_ * ·) (words v z)

/-- A decision on every grid using only its returned axial entries.
In particular the mark can be read without access to the raw integral. -/
theorem exit_saturation (j : (P.packet a).NC) (k : ℕ) (hp : 0 < fraction P a j k)
    (b : Thread (Fine.forgetGrid g s)) (N p : ℕ) :
    (0 < CloverNative.scale g s N p ∧
      IsGreatest (↑(UVCells.scores N (exitRow P a j k b N p)) : Set ℝ) 1) ∨
    (CloverNative.scale g s N p = 0 ∧ ∀ i, exitRow P a j k b N p i = 0) := by
  obtain ⟨n,R,amp,words⟩ := read_grid b (2,N,p)
  let Z := traceNormalization g s N
  have row (i : ℕ) : exitRow P a j k b N p i =
      (R.word Z (CloverNative.labels 1) ![tsite (ravelLattice g s N p) i,0]).re := by
    rw [exitRow,conditioned_exact P a j k hp]
    exact congrArg Complex.re (words (CloverNative.labels 1) ![tsite _ i,0])
  rcases R.saturation Z with ⟨pos,top⟩ | ⟨zero,van⟩
  · have sp : 0 < R.amplitude := inv_pos.mpr (Real.sqrt_pos.mpr pos)
    refine Or.inl ⟨sp.trans_eq amp,?_⟩
    have eq : UVCells.value N (exitRow P a j k b N p) =
        fun i => zoomWeight (UVCells.mark N R.pair i) *
          (R.word Z (CloverNative.labels 1) ![tsite _ (2*i+1),0]).re := by
      funext i
      simp only [UVCells.value,UVCells.mark,row,FiniteRow.axial,Complex.ofReal_re,
        one_pow,one_mul,mul_nonneg_iff_of_pos_left (sq_pos_of_pos sp)]
    rw [UVCells.scores,eq,Finset.coe_image]
    exact top
  · refine Or.inr ⟨amp.symm.trans zero,fun i => ?_⟩
    rw [row,van,Complex.zero_re]

theorem finite_peak (hg : g.IsSimple) (hs : 0 < s) (b : Thread (Fine.forgetGrid g s)) :
    ∃ N₀ D : ℕ, ∀ N ≥ N₀, ∀ p, ∀ k ≥ D, ∀ c : E.ι, ∀ j : (P.packet c).NC,
      0 < exitRow P c j k b N p 3 ∧
      IsGreatest (↑(UVCells.scores N (exitRow P c j k b N p)) : Set ℝ) 1 ∧
      IsLUB (exitSignal P c j k b N p '' resolved N) 1 := by
  obtain ⟨N₀,sat⟩ := active_slot hg hs
  obtain ⟨D,pos⟩ := uniform_release P
  refine ⟨N₀,D,fun N hN p k hk c j => ?_⟩
  obtain ⟨rawPos,pe⟩ := sat N hN p
  have sp : 0 < CloverNative.scale g s N p := inv_pos.mpr (Real.sqrt_pos.mpr pe)
  have top := (exit_saturation P c j k (pos k hk c j) b N p).resolve_right
    (fun zero => sp.ne' zero.1)
  have first : 0 < exitRow P c j k b N p 3 := by
    rw [exitRow_exact P c j k (pos k hk c j) hs]
    exact mul_pos (sq_pos_of_pos sp) rawPos
  refine ⟨first,top.2,?_⟩
  rw [exitSignal_exact P c j k (pos k hk c j) hs]
  obtain ⟨cap,hit⟩ := scale_at pe
  constructor
  · rintro _ ⟨r,⟨rp,fit,ok⟩,rfl⟩
    exact cap r rp fit ok
  · intro y upper
    apply le_of_not_gt
    intro hy
    obtain ⟨r,rp,fit,ok,hr⟩ := hit y hy
    exact hr.not_ge (upper ⟨r,⟨rp,fit,ok⟩,rfl⟩)

/-- Choose a starting node independently for each word, at the letter
actually used by the observer at that depth. -/
def exitWords (O : Local.Observer E)
    (J : ∀ n : ℕ, TiledWords.Word → (P.packet (O.seq n)).NC)
    (laws : ℕ → History.Law) (n : ℕ) (w : TiledWords.Word) :=
  conditioned P (O.seq n) (J n w) n
    (fun z => TiledWords.read (laws (z 0).toNat) w) ![(n : ℤ),0,0,0]

theorem exit_words_uniform (O : Local.Observer E)
    (J : ∀ n : ℕ, TiledWords.Word → (P.packet (O.seq n)).NC)
    (laws : ℕ → History.Law) :
    (fun n => exitWords P O J laws n) =ᶠ[atTop] (fun n => TiledWords.read (laws n)) := by
  obtain ⟨D,pos⟩ := uniform_release P
  filter_upwards [eventually_ge_atTop D] with n hn
  funext w
  rw [exitWords, conditioned_exact P _ _ n (pos n hn _ _)]
  rfl

open Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.YangMills
open Scalar Scalar.Betti PointCounts
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
attribute [local instance] levelSheets
/-- Residual of one step of the actual offset transport, before any
absolute value or contraction of the Wilson states. -/
def packetDifference (v : (P.packet a).NC → ℝ) (x : CrossTime.sectorSpace B) :=
  let T := P.packet a
  let f := lifted (realShift B Q) T x v
  f - taggedTransfer T.ncKernel (edge (realShift B Q) T) () f

def differenceGram (v : (P.packet a).NC → ℝ) (x y : CrossTime.sectorSpace B) :=
  ∑ j, ⟪packetDifference P a B Q v x j,packetDifference P a B Q v y j⟫_ℂ

theorem full_gram (v : (P.packet a).NC → ℝ) (x y : CrossTime.sectorSpace B) :
    differenceGram P a B Q v x y =
      ((∑ j, ((1 - (P.packet a).neutralSurvival).mulVec v j)^2 : ℝ) : ℂ) * ⟪x,y⟫_ℂ := by
  unfold differenceGram packetDifference
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have iso : ⟪realShift B Q (offset (P.packet a) j) x, realShift B Q (offset (P.packet a) j) y⟫_ℂ =
      ⟪x,y⟫_ℂ := (Q.op 0 (offset (P.packet a) j)).inner_map_map x y
  rw [lifted_residual _ (shift_add B Q), lifted_residual _ (shift_add B Q),
    lifted, lifted, inner_smul_left, inner_smul_right, Complex.conj_ofReal, iso,
    Complex.ofReal_pow, sq, mul_assoc]

/-- A single mode recovers every cross reading, with the same real
coefficient for all vectors and all pairs of positive times. -/
theorem mode_readings [Nonempty (P.packet a).NC]
    (ev : massGap (P.packet a) * speedSquared (P.packet a) ∈ spectrum ℝ (P.packet a).neutralH) :
    let e := massGap (P.packet a) * speedSquared (P.packet a)
    ∃ v : (P.packet a).NC → ℝ, (∑ j, v j^2) = 1 ∧
      (∀ x y, differenceGram P a B Q v x y = (e : ℂ) * ⟪x,y⟫_ℂ) ∧
      ∀ u : Moves, ∀ r t : ℝ, ∀ hr : 0 < r, ∀ ht : 0 < t,
        differenceGram P a B Q v (includeAt B u (traceState B.E.cut hr))
          (includeAt B u (traceState B.E.cut ht)) = (e : ℂ) * (S.timeRead (r+t) : ℂ) := by
  obtain ⟨v,unit,energy⟩ := packet_mode (P.packet a) ev
  refine ⟨v,unit,fun x y => ?_,fun u r t hr ht => ?_⟩
  · rw [full_gram,energy]
  · rw [full_gram,energy,(includeAt B u).inner_map_map, traceState_gram,
      S.pair.spectral.2.2.2.2.1 (r+t) (add_pos hr ht)]

open UV.Recut UV.Recut.SpectralBalance Waiting Waiting.ReturnPair

/-- Measure the two halves of the same temporal probe by the residual
interaction. At each depth the letter and the basepoint may change. -/
def measuredSize (O : Local.Observer E)
    (modes : ∀ c : E.ι, (P.packet c).NC → ℝ) (energy : E.ι → ℝ) (u : ℕ → Moves) (n : ℕ) :=
  let z := includeAt B (u n) (traceState B.E.cut (half_pos (radius_positive n)))
  (differenceGram P (O.seq n) B Q (modes (O.seq n)) z z).re / energy (O.seq n)

/-- At age zero the entire reading is on the live side. Later each
first entry is counted once, and the unentered mass remains at its root. -/
theorem all_births (x y : Fin 4) (ν : History.Law) (i k b : ℕ) (j : (P.packet a).NC) :
    (∑ t ∈ Finset.range (k-b), entryRead x y ν i P a j t k b) +
      (P.packet a).ncKernel.survival () (k-b) j * live ν i b k = live ν i b k := by
  have h :
      (∑ t ∈ Finset.range (k-b), entryRead x y ν i P a j t k b) =
        fraction P a j (k-b) * live ν i b k := by
    rw [← fraction_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [entry_exact,if_pos (Finset.mem_range.mp ht)]
  rw [h,← add_mul,fraction,sub_add_cancel,one_mul]

/-- Reconstruct the actual strict test, including the absolute floor.
Both energies use the observer's own letter at their respective depths. -/
def measuredLive (H : ℕ → ℝ) (i b k : ℕ) : ℝ :=
  if ∃ h < k, b ≤ h ∧ radius h < H (i+h) ∧
    Real.exp (threshold (i+b+1)*tick (i+h)) * H (i+h) < H (i+h+1) then 0 else 1

/-- All sites share the same selected law. The reciprocal prism scale, the
first positive packet eigenvalue and the signed Wilson readings use that law
at every depth, including changing roots and words of unbounded arity. -/
theorem common_coincidence
    (X : Surface.Variety) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (O : Local.Observer E) (hg : g.IsSimple) (hs : 0 < s)
    (A : History.Family g s) (W : Recut.Tables) :
    ∃ (N : Model X) (exc : Finset Place), Nonempty (PointCounts.Site exc) ∧
    ∃ R₀ : MarkedSection N exc, ∃ history : Thread (Fine.forgetGrid g s), ∃ P : LatticePool E, ∃ D : ℕ,
      (∀ a : E.ι, ∃ j : (P.packet a).NC,
        P.offset j.val = Waiting.ReturnPair.stepVector 0 1) ∧
      (∀ k ≥ D, ∀ a : E.ι, ∀ j : (P.packet a).NC, 0 < fraction P a j k) ∧
      ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
        WilsonRegularity (Orbit.meshModel g s m hm) ∧ Mesh g s m F ∧
        ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g s m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g s) A) W S row base rows,
        ∃ B : Action (grid g s) A K, ∃ Q : Translation B,
        ∃ modes : ∀ c : E.ι, (P.packet c).NC → ℝ, ∃ energy : E.ι → ℝ,
          (∀ a : E.ι, ∃ _ : Nonempty (P.packet a).NC,
            0 < massGap (P.packet a) ∧
            massGap (P.packet a) * speedSquared (P.packet a) ∈ spectrum ℝ (P.packet a).neutralH ∧
            (∀ x : ℝ, x * speedSquared (P.packet a) ∈ spectrum ℝ (P.packet a).neutralH →
              0 < x → massGap (P.packet a) ≤ x) ∧
            energy a = massGap (P.packet a) * speedSquared (P.packet a) ∧
            0 < energy a ∧ (∑ j, modes a j^2) = 1 ∧
            (∀ x y, differenceGram P a B Q (modes a) x y = (energy a : ℂ) * ⟪x,y⟫_ℂ) ∧
            ∀ u : Moves, ∀ r t : ℝ, ∀ hr : 0 < r, ∀ ht : 0 < t,
              differenceGram P a B Q (modes a) (includeAt B u (traceState B.E.cut hr))
                (includeAt B u (traceState B.E.cut ht)) = (energy a : ℂ) * (S.timeRead (r+t) : ℂ)) ∧
          (∀ u : ℕ → Moves, measuredSize P B Q O modes energy u = Assembly.size K.law ∧
            ∀ x y : Fin 4, ∀ i R : ℕ, ∀ J : ∀ k b : ℕ, (P.packet (O.seq (k-b))).NC,
              costAt K.law i R =
                ∑ k ∈ Finset.range R, tick (i+k) *
                  ∑ b ∈ Finset.range (k+1),
                    ((∑ t ∈ Finset.range (k-b),
                      entryRead x y K.law i P (O.seq (k-b)) (J k b) t k b) +
                     (P.packet (O.seq (k-b))).ncKernel.survival () (k-b) (J k b) *
                       measuredLive (measuredSize P B Q O modes energy u) i b k)) ∧
          (∀ k ≥ D, ∀ j : (P.packet (O.seq k)).NC, ∀ x : CrossTime.sectorSpace B,
            recovered P (O.seq k) B Q j k x = x) ∧
          (∀ J : ∀ n : ℕ, TiledWords.Word → (P.packet (O.seq n)).NC,
            (∀ t, TendstoUniformly
              (exitWords P O J (TiledWords.finiteLaw (allWords (grid g s) A) m t))
              (TiledWords.read (base t)) atTop) ∧
            TendstoUniformly (exitWords P O J (fun n => base (p (q n))))
              (TiledWords.read K.physical) atTop) ∧
          ∃ U : rightHalf → ℂ,
            (∀ i extra, R₀.uvWeight i extra *
              (U (realPoint _ (UV.Recut.radius_positive i))).re = diagonal K.law i) ∧
            (∀ i w k, D ≤ k → ∀ j : (P.packet (O.seq k)).NC, ∀ u : Moves,
              zoomWeight (prismRatio O i w k) * timeReadOf U (prismRatio O i w k) =
                ((k : ℝ) * Real.log E.beta)^2 *
                  exitResponse B (P.packet (O.seq k)) Q u Set.univ k j (prismRatio O i w k) /
                  ((E.beta ^ k)^8 * fraction P (O.seq k) j k ^ 2)) ∧
            ∀ v : PointCounts.Site exc,
              CompleteSurvival.{0,0} (down N v g s) ∧
              ∃ h : Thread (down N v g s),
                (historyEquiv N v g s).symm h = history ∧
                Fine.FullReadings g s history ∧
                Fine.SelectedOrders g s history m (p ∘ q) S.answers ∧
                (∀ a : Thread (allDown N exc), SignedCapacity.Changing ((historyEquiv N v g s).symm h) R₀ a ∧
                  SignedCapacity.MeshReadings ((historyEquiv N v g s).symm h) R₀ K a) ∧
                Foundations.Substitutions.OracleRealization.SheetReadings R₀ v h ∧
                R₀.MovingRead v h K ∧
                R₀.TranslationRead ((historyEquiv N v g s).symm h) ∧
                R₀.SignedTotals ((historyEquiv N v g s).symm h) ∧
                R₀.GroupOrders ((historyEquiv N v g s).symm h) K ∧
                R₀.FieldTables v h ∧
                R₀.Active ((historyEquiv N v g s).symm h) ∧
                (∃! c, R₀.TableScale ((historyEquiv N v g s).symm h) c) ∧
                CanonicalSpace B Q hg hs ((historyEquiv N v g s).symm h) ∧
                SpatialRead B Q hg hs ((historyEquiv N v g s).symm h) ∧
                MotionRead B Q hg hs ((historyEquiv N v g s).symm h) ∧
                RefinementRead ((historyEquiv N v g s).symm h) m (p ∘ q) ∧
                scaleSet ((historyEquiv N v g s).symm h) m (p ∘ q) = {c | S.Calibrated c} ∧
                SplitRead R₀ ((historyEquiv N v g s).symm h) m (p ∘ q) S.spectrum
                  (diagonal K.law) (SpaceTime.LocalHull.price S) ∧
                (∀ V, ReadsAxis N v h m (p ∘ q) V ↔ V = U) ∧
                (∀ d n t, ∃ count, ∃ R : FiniteRow g s n t count,
                  R.amplitude = CloverNative.scale g s n t ∧
                  ∀ labels : Fin d → Bands.Token, ∀ test : WilsonFamily.SeparatedTest d, ∀ extra,
                    R₀.smear ((historyEquiv N v g s).symm h) n t labels test extra =
                      R₀.weight n d extra *
                        ∑ z : Sites g s n t d, test (Bands.locate (family g s) n t z) *
                          R.word (traceNormalization g s n) labels z) ∧
                (∀ n t, ∀ k ≥ D, ∀ a : E.ι, ∀ j : (P.packet a).NC,
                  let f := exitRow P a j k ((historyEquiv N v g s).symm h) n t
                  (0 < CloverNative.scale g s n t ∧ IsGreatest (↑(UVCells.scores n f) : Set ℝ) 1) ∨
                    (CloverNative.scale g s n t = 0 ∧ ∀ i, f i = 0)) ∧
                ∃ N₀ D₀ : ℕ, ∀ n ≥ N₀, ∀ t, ∀ k ≥ D₀, ∀ a : E.ι, ∀ j : (P.packet a).NC,
                  0 < exitRow P a j k ((historyEquiv N v g s).symm h) n t 3 ∧
                  IsGreatest (↑(UVCells.scores n (exitRow P a j k
                    ((historyEquiv N v g s).symm h) n t)) : Set ℝ) 1 ∧
                  IsLUB (exitSignal P a j k ((historyEquiv N v g s).symm h) n t '' resolved n) 1 := by
  obtain ⟨P,small,nodes⟩ := Waiting.ReturnPair.step_pool (0 : Fin 4) 1 E (by decide) (by decide)
  obtain ⟨D,pos⟩ := uniform_release P
  obtain ⟨N,exc,_,sites,_,_,R₀,history,m,hm,F,row,base,rows,reg,mesh,pick⟩ := common_view X g hg s hs A W
  refine ⟨N,exc,sites,R₀,history,P,D,nodes,pos,m,hm,F,row,base,rows,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,U,axisEq,uvEq,all⟩ := pick p hp
  have one (a : E.ι) : ∃ v : (P.packet a).NC → ℝ, ∃ e : ℝ,
      ∃ _ : Nonempty (P.packet a).NC,
        0 < massGap (P.packet a) ∧
        massGap (P.packet a) * speedSquared (P.packet a) ∈ spectrum ℝ (P.packet a).neutralH ∧
        (∀ x : ℝ, x * speedSquared (P.packet a) ∈ spectrum ℝ (P.packet a).neutralH →
          0 < x → massGap (P.packet a) ≤ x) ∧
        e = massGap (P.packet a) * speedSquared (P.packet a) ∧
        0 < e ∧ (∑ j, v j^2) = 1 ∧
        (∀ x y, differenceGram P a B Q v x y = (e : ℂ) * ⟪x,y⟫_ℂ) ∧
        ∀ u : Moves, ∀ r t : ℝ, ∀ hr : 0 < r, ∀ ht : 0 < t,
          differenceGram P a B Q v (includeAt B u (traceState B.E.cut hr))
            (includeAt B u (traceState B.E.cut ht)) = (e : ℂ) * (S.timeRead (r+t) : ℂ) := by
    obtain ⟨ne,motion⟩ := P.moving a small
    have change := (Ravel.History.motion_iff (P.packet a)).mp
      ((Ravel.History.motion (P.packet a)).mpr motion)
    obtain ⟨x,px,ev,least,eq,_⟩ := positive_band_mass B (P.packet a) Q hs change
    have same := eq.mpr (P.access a (by decide))
    subst x
    have ep := mul_pos px ((speedSquared_pos_iff (P.packet a)).mpr motion)
    obtain ⟨v,unit,gram,read⟩ := mode_readings P a B Q ev
    exact ⟨v,_,ne,px,ev,least,rfl,ep,unit,gram,read⟩
  choose modes energy spec using one
  refine ⟨q,hq,S,K,B,Q,modes,energy,spec,fun u => ?_,
    fun k hk j => recover_state P _ B Q j k (pos k hk _ j),fun J => ?_,U,uvEq,?_,fun v => ?_⟩
  · have sz : measuredSize P B Q O modes energy u = Assembly.size K.law := by
      funext n
      obtain ⟨_,_,_,_,_,ep,_,_,read⟩ := spec (O.seq n)
      dsimp only [measuredSize]
      rw [read (u n) _ _ (half_pos (radius_positive n)) (half_pos (radius_positive n)),add_halves,← Complex.ofReal_mul,Complex.ofReal_re,
        mul_div_cancel_left₀ _ ep.ne',size_eq K]
    refine ⟨sz,fun x y i R J => ?_⟩
    rw [sz]
    refine Finset.sum_congr rfl fun k _ => congrArg (tick (i+k) * ·) ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have matchLive : measuredLive (Assembly.size K.law) i b k = live K.law i b k := by
      unfold measuredLive live caught
      split_ifs <;> rfl
    rw [matchLive, all_births]
    rfl
  · constructor
    · intro t V hV
      filter_upwards [TiledWords.mesh_all K t V hV,
        exit_words_uniform P O J (TiledWords.finiteLaw (allWords (grid g s) A) m t)] with n lim eq
      rw [eq]
      exact lim
    · intro V hV
      filter_upwards [TiledWords.volume_all K V hV,
        exit_words_uniform P O J (fun n => base (p (q n)))] with n lim eq
      rw [eq]
      exact lim
  · intro i w k hk j u
    have ht : 0 < prismRatio O i w k := by
      rw [prism_exact]
      exact inv_pos.mpr (pow_pos (zero_lt_one.trans E.pisot.2.1) k)
    rw [timeReadOf, dif_pos ht, axisEq _ ht, Complex.ofReal_re]
    exact prism_read P _ B Q hs O i w k j (pos k hk _ j) u
  · obtain ⟨_,full,h,⟨same,read,orders,across,oracle,moving,projection,totals,grouped,fields,active,scale,canonical,spatialRead,motion,refinement,scales,split,unique,_,_⟩,_⟩ := all v
    refine ⟨full,h,same,read,orders,across,oracle,moving,projection,totals,grouped,fields,active,scale,canonical,spatialRead,motion,refinement,scales,split,unique,?_,
      fun n t k hk c j => exit_saturation P c j k (pos k hk c j) _ n t,finite_peak P hg hs _⟩
    intro d n t
    obtain ⟨count,R,amp,answer⟩ := finite_smear hs ((historyEquiv N v g s).symm h) d n t
    refine ⟨count,R,amp,fun labels test extra => ?_⟩
    rw [R₀.smear_exact,R₀.mesh_weight g s,answer]

#print axioms uniform_release
#print axioms recover_state
#print axioms observer_balance
#print axioms prism_read
#print axioms conditioned_exact
#print axioms read_grid
#print axioms finite_smear
#print axioms exit_saturation
#print axioms finite_peak
#print axioms full_gram
#print axioms common_coincidence
#print axioms all_births

end
end Foundations.Logic.Survival.ExactWilson.Modular

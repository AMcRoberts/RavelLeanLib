import Foundations.Substitutions.Dynamics.OverlapCoincidence
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingTicks

/-! # Wilson conditioner

The source is the original Wilson first-passage process on the integer
time grid. The target is the indexed overlap substitution used by
PisotSpec.OverlapCoincidence. A conditioner is a coupling of these two
processes. A map of addresses alone does not supply one.

A tick can be split among histories. Each history retains the tick it
came from. The substitution, lengths and depth schedule are common to
the ordered grid limit. They cannot be chosen after seeing a horizon. A finite plan is
requested only after its horizon is fixed, before the ordered limits.

The definition imposes no bound on the waiting series, no prescribed
first-passage deadline, and no assumption about a continuum coefficient.
-/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open WilsonTicks Passage
noncomputable section
open scoped Classical

namespace WilsonConditioner

/-- One target for all grids. The determinant need not be a unit. -/
structure Target where
  n : ℕ
  sigma : PisotSpec.Subst n
  beta : ℝ
  ell : Fin n → ℝ
  pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta
  irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly)
  nonsingular : sigma.mat.det ≠ 0
  lengths : sigma.LengthVec beta ell

/-- Rank in the ordered stack of marks and depth in the substitution
are different indices. Neither is the Wilson tick. -/
structure Clock where
  depth : ℕ → ℕ
  initial : depth 0 = 0
  ordered : Monotone depth
  cofinal : Tendsto depth atTop atTop

/-- A source state retains both grid indices. The time coordinate is
an integer address, in the same units as oddAddress. -/
structure Grid where
  group : GaugeGroup
  slope : ℝ
  meshOrder : ℕ → ℕ
  volumeOrder : ℕ → ℕ
  start : ℕ
  index : ℕ × ℕ
  horizon : ℕ

namespace Grid

def denominator (G : Grid) := G.meshOrder G.index.2 + 2
abbrev Tick (G : Grid) := Fin G.denominator

def band (G : Grid) (t : G.Tick) (k : ℕ) : Prop :=
  addr (G.meshOrder G.index.2) G.start (k+1) ≤ t.val ∧
  t.val < addr (G.meshOrder G.index.2) G.start k

/-- At cut k start with mark k and scan back towards the first birth.
The older mark at rank r is k-r. A scan never crosses a grid boundary. -/
structure State (G : Grid) where
  time : G.Tick
  cut : ℕ
  rank : ℕ
  located : G.band time cut
  seen : cut < G.horizon
  born : rank ≤ cut

def State.advance {G : Grid} (s : G.State) (h : s.rank < s.cut) : G.State :=
  { s with rank := s.rank+1, born := h }

def State.mark {G : Grid} (s : G.State) := s.cut - s.rank

def State.paid {G : Grid} (s : G.State) : Prop :=
  Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index s.mark s.cut

theorem paid_persists {G : Grid} (fit : radius G.start ≤ traceRadius)
    (s : G.State) (h : s.rank < s.cut) (paid : s.paid) : (s.advance h).paid := by
  apply native_prefix fit _ paid
  exact Nat.sub_le_sub_left (Nat.le_succ _) _

theorem band_unique {G : Grid} {t : G.Tick} {k l : ℕ}
    (a : G.band t k) (b : G.band t l) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (b.2.not_ge ((addr_anti _ _ h).trans a.1))
  · exact h
  · exact False.elim (a.2.not_ge ((addr_anti _ _ h).trans b.1))

/-- A finite prefix selects real ticks. No payment is inferred when
the source has no remaining mark to observe. -/
def copies (G : Grid) (K : ℕ) (t : G.Tick) :=
  multiplicity G.group G.slope G.meshOrder G.volumeOrder G.start K G.index t.val

theorem member_at_cut {G : Grid} {t : G.Tick} {k K j : ℕ}
    (whereAt : G.band t k) (hk : k < K) :
    t.val ∈ occupied G.group G.slope G.meshOrder G.volumeOrder G.start K G.index j ↔
      j ≤ k ∧ ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index j k := by
  let v := addr (G.meshOrder G.index.2) G.start
  let b := stop G.group G.slope G.meshOrder G.volumeOrder G.start K G.index j
  have ant : Antitone v := addr_anti _ _
  change v (k+1) ≤ t.val ∧ t.val < v k at whereAt
  rw [active_iff hk]
  change t.val ∈ Finset.Ico (v b) (v j) ↔ j ≤ k ∧ k < b
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨le_of_not_gt fun h => hi.not_ge ((ant h).trans whereAt.1),
      lt_of_not_ge fun h => whereAt.2.not_ge ((ant h).trans lo)⟩
  · rintro ⟨lo,hi⟩
    exact ⟨(ant hi).trans whereAt.1,whereAt.2.trans_le (ant lo)⟩

/-- Multiplicity is the number of successive unpaid observations.
In particular it is not the number of different descendant labels. -/
theorem rank_live {G : Grid} (fit : radius G.start ≤ traceRadius)
    (s : G.State) {K : ℕ} (hk : s.cut < K) :
    s.rank < G.copies K s.time ↔ ¬ s.paid := by
  let T := (Finset.range K).filter fun j =>
    s.time.val ∈ occupied G.group G.slope G.meshOrder G.volumeOrder G.start K G.index j
  change s.rank < T.card ↔ ¬ s.paid
  have bound := s.born
  constructor
  · intro big hit
    have sub : T ⊆ Finset.Ioc s.mark s.cut := by
      intro j hj
      obtain ⟨le,no⟩ := (member_at_cut s.located hk).mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun h => no (native_prefix fit h hit),le⟩
    have c := Finset.card_le_card sub
    rw [Nat.card_Ioc,State.mark] at c
    omega
  · intro no
    have sub : Finset.Icc s.mark s.cut ⊆ T := by
      intro j hj
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.trans_lt hk),
        (member_at_cut s.located hk).mpr ⟨hi,fun hit => no (native_prefix fit lo hit)⟩⟩
    have c := Finset.card_le_card sub
    rw [Nat.card_Icc,State.mark] at c
    omega

/-- Recover the unique grid band of an observed tick. The witness is
obtained from the actual stopping address of an owner. -/
theorem locate {G : Grid} {K r : ℕ} {t : G.Tick} (live : r < G.copies K t) :
    ∃ k < K, G.band t k ∧ r ≤ k := by
  let T := (Finset.range K).filter fun j =>
    t.val ∈ occupied G.group G.slope G.meshOrder G.volumeOrder G.start K G.index j
  let v := addr (G.meshOrder G.index.2) G.start
  have ant : Antitone v := addr_anti _ _
  change r < T.card at live
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.zero_le r |>.trans_lt live)
  obtain ⟨top,mem⟩ := Finset.mem_filter.mp hj
  let b := stop G.group G.slope G.meshOrder G.volumeOrder G.start K G.index j
  have endK : b ≤ K := (stop_order (Finset.mem_range.mp top)).2
  change t.val ∈ Finset.Ico (v b) (v j) at mem
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp mem
  have start : t.val < v 0 := hi.trans_le (ant (Nat.zero_le _))
  have ex : ∃ n, v n ≤ t.val := ⟨b,lo⟩
  have e := Nat.find_spec ex
  have bound := (Nat.find_min' ex lo).trans endK
  have pos : 0 < Nat.find ex := Nat.pos_of_ne_zero fun z =>
    start.not_ge (by rw [z] at e; exact e)
  let k := Nat.find ex - 1
  have kk : k+1 = Nat.find ex := by unfold k; omega
  have kK : k < K := by omega
  have atCut : G.band t k := by
    change v (k+1) ≤ t.val ∧ t.val < v k
    exact ⟨by rwa [kk],lt_of_not_ge (Nat.find_min ex (by omega : k < Nat.find ex))⟩
  have sub : T ⊆ Finset.range (k+1) := by
    intro u hu
    have born := ((member_at_cut atCut kK).mp (Finset.mem_filter.mp hu).2).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le born)
  have sz := Finset.card_le_card sub
  rw [Finset.card_range] at sz
  exact ⟨k,kK,atCut,by omega⟩

/-- Number of grid ticks with a surviving mark at rank r. -/
def layer (G : Grid) (K r : ℕ) : ℝ :=
  ∑ t : G.Tick, if r < G.copies K t then (1:ℝ) else 0

theorem total_layers (G : Grid) (fit : radius G.start ≤ traceRadius) (K : ℕ) :
    (∑ r ∈ Finset.range K, G.layer K r) =
      (work G.group G.slope G.meshOrder G.volumeOrder G.start K G.index : ℝ) := by
  rw [count_by_tick _ _ _ _ fit,Nat.cast_sum]
  unfold layer
  rw [Finset.sum_comm]
  have card (t : G.Tick) : G.copies K t ≤ K :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)
  have each (t : G.Tick) :
      (∑ r ∈ Finset.range K, if r < G.copies K t then (1:ℝ) else 0) =
        (G.copies K t : ℝ) := by
    have e : (Finset.range K).filter (fun r => r < G.copies K t) =
        Finset.range (G.copies K t) := by
      ext r
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (card t)
    rw [← Finset.sum_filter,e]
    simp
  simp_rw [each]
  simpa only [copies,Tick,denominator] using
    (Fin.sum_univ_eq_sum_range
      (fun t => (multiplicity G.group G.slope G.meshOrder G.volumeOrder
        G.start K G.index t : ℝ)) G.denominator)

end Grid

/-- Multiple return seeds are allowed. Every root has a literal
same-label return witness in the specified substitution. -/
structure Forest (P : Target) where
  roots : ℕ
  seed : Fin roots → Overlap P.n
  realized : ∀ b, P.sigma.RealOverlap P.beta P.ell (seed b)

namespace Forest
variable {P : Target} (F : Forest P)

def row (d : ℕ) (b : Fin F.roots) :=
  wordIter (P.sigma.trapSub P.beta P.ell) d (F.seed b)

abbrev Index (d : ℕ) (b : Fin F.roots) := Fin (F.row d b).length

def node (d : ℕ) (b : Fin F.roots) (j : F.Index d b) : Overlap P.n :=
  (F.row d b).get j

/-- The prefix length is essential when two children have equal labels. -/
def child (d : ℕ) (b : Fin F.roots) (j : F.Index d b) (k : F.Index (d+1) b) : Prop :=
  let expand := P.sigma.trapSub P.beta P.ell
  let w := expand (F.node d b j)
  ∃ l : Fin w.length,
    k.val = (((F.row d b).take j.val).flatMap expand).length + l.val ∧
    F.node (d+1) b k = w.get l

end Forest

/-- Conditional mass in original tick units. A disintegration records
the share of each individual indexed occurrence owned by each tick.
The local laws below concern one step or a single observation. -/
structure Plan (P : Target) (clock : Clock) (G : Grid) where
  forest : Forest P
  scale : Fin forest.roots → ℝ
  scale_nonneg : ∀ b, 0 ≤ scale b
  mass : ∀ (d : ℕ) (_t : G.Tick) (b : Fin forest.roots), forest.Index d b → ℝ
  nonneg : ∀ d t b j, 0 ≤ mass d t b j
  tick_mass : ∀ d t, (∑ b, ∑ j, mass d t b j) = 1
  /-- The pushforward is the normalized physical overlap length.
  The scale is fixed once per root and stays fixed through refinement. -/
  length_mass : ∀ d b j, P.beta^d * (∑ t, mass d t b j) =
    scale b * ovLen P.ell (forest.node d b j)
  /-- Refining a parent and then reading the tick agrees with
  conditioning first. Every child position occurs in the sum. -/
  refine_mass : ∀ d t b j, mass d t b j =
    ∑ k ∈ Finset.univ.filter (fun k => forest.child d b j k), mass (d+1) t b k
  /-- Match the native Hit predicate on each positive piece. No test
  is imposed for unobserved ranks beyond the first birth. -/
  payment : ∀ (s : G.State) b j, 0 < mass (clock.depth s.rank) s.time b j →
    (coincident (forest.node (clock.depth s.rank) b j) ↔ s.paid)


namespace Plan
variable {P : Target} {clock : Clock} {G : Grid} (p : Plan P clock G)

/-- Pull an observable on one indexed Pisot row back to the original tick. -/
def pull (d : ℕ) (t : G.Tick)
    (f : ∀ b : Fin p.forest.roots, p.forest.Index d b → ℝ) :=
  ∑ b, ∑ j, p.mass d t b j * f b j

theorem pull_one (d : ℕ) (t : G.Tick) :
    p.pull d t (fun _ _ => 1) = 1 := by
  simpa only [pull,mul_one] using p.tick_mass d t

/-- The commuting square on arbitrary observables of parent occurrences.
The parent index, tick and root are held fixed until after the child sum. -/
theorem pull_step (d : ℕ) (t : G.Tick)
    (f : ∀ b : Fin p.forest.roots, p.forest.Index d b → ℝ) :
    p.pull d t f =
      ∑ b, ∑ j : p.forest.Index d b,
        ∑ k ∈ Finset.univ.filter (fun k => p.forest.child d b j k),
          p.mass (d+1) t b k * f b j := by
  unfold pull
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [p.refine_mass d t b j,Finset.sum_mul]

/-- Push the same observable through the geometric marginal. -/
theorem push (d : ℕ) (f : ∀ b : Fin p.forest.roots, p.forest.Index d b → ℝ) :
    P.beta^d * (∑ t, p.pull d t f) =
      ∑ b, p.scale b * ∑ j : p.forest.Index d b,
        ovLen P.ell (p.forest.node d b j) * f b j := by
  unfold pull
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← mul_assoc,p.length_mass,mul_assoc]

def openMass (d : ℕ) (t : G.Tick) :=
  p.pull d t fun b j => if coincident (p.forest.node d b j) then 0 else 1

/-- A partially paid tick cannot be silently credited as a complete
Wilson exit. Zero-weight branches are immaterial. -/
theorem payment_read (s : G.State) :
    p.openMass (clock.depth s.rank) s.time =
      if s.paid then 0 else 1 := by
  let d := clock.depth s.rank
  have eq : p.openMass d s.time =
      p.pull d s.time (fun _ _ => if s.paid then 0 else 1) := by
    unfold openMass pull
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    rcases (p.nonneg d s.time b j).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    · simp only [d,p.payment s b j h]
  change p.openMass d s.time = _
  rw [eq]
  by_cases h : s.paid
  · simp [pull,h]
  · simp only [h,if_false]
    exact p.pull_one d s.time

theorem live_read (fit : radius G.start ≤ traceRadius)
    (s : G.State) {K : ℕ} (hk : s.cut < K) :
    p.openMass (clock.depth s.rank) s.time =
      if s.rank < G.copies K s.time then 1 else 0 := by
  simp only [p.payment_read,Grid.rank_live fit s hk]
  by_cases h : s.paid <;> simp [h]

private theorem indexed_sum {α : Type} (w : List α) (f : α → ℝ) :
    (∑ j : Fin w.length, f (w.get j)) = (w.map f).sum := by
  rw [← List.sum_ofFn]
  simp [List.get_eq_getElem,List.ofFn_getElem_eq_map]

theorem root_mass :
    (∑ b, p.scale b * ovLen P.ell (p.forest.seed b)) = (G.denominator:ℝ) := by
  have h := p.push 0 (fun _ _ => 1)
  simp only [p.pull_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,pow_zero,one_mul] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun b _ => ?_
  have e := indexed_sum (p.forest.row 0 b) (ovLen P.ell)
  simp only [Forest.node]
  rw [e]
  simp [Forest.row,wordIter]

theorem open_mass_eq (d : ℕ) :
    P.beta^d * (∑ t, p.openMass d t) =
      ∑ b, p.scale b * unmatchedWidth P.sigma P.beta P.ell d (p.forest.seed b) := by
  unfold openMass
  rw [p.push]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply congrArg (fun v : ℝ => p.scale b * v)
  refine Eq.trans ?_ (indexed_sum (p.forest.row d b) (unmatchedWeight P.ell))
  apply Finset.sum_congr rfl
  intro j _
  have e (o : Overlap P.n) : ovLen P.ell o * (if coincident o then 0 else 1) =
      unmatchedWeight P.ell o := by
    by_cases h : coincident o <;> simp [unmatchedWeight,h]
  exact e _

/-- A horizon may hide a live branch. It cannot create one.
Only actual occupied ticks enter the left-hand side. -/
theorem layer_le (fit : radius G.start ≤ traceRadius) (K r : ℕ) (hk : K ≤ G.horizon) :
    G.layer K r ≤ ∑ t, p.openMass (clock.depth r) t := by
  apply Finset.sum_le_sum
  intro t _
  by_cases h : r < G.copies K t
  · obtain ⟨k,kK,atCut,rk⟩ := Grid.locate h
    let s : G.State := ⟨t,k,r,atCut,kK.trans_le hk,rk⟩
    exact (p.live_read fit s kK).symm.le
  · rw [if_neg h]
    unfold openMass pull
    apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (p.nonneg _ _ _ _) (by dsimp only; split <;> norm_num)

end Plan

/-- The depth and contraction factor are obtained from the target.
One pair of constants covers all tick counts, plans and volumes. -/
theorem Target.transported_decay (P : Target) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ {G : Grid} {clock : Clock} (p : Plan P clock G) (r : ℕ),
        (∑ t, p.openMass (r*L) t) ≤ q^r * (G.denominator:ℝ) := by
  obtain ⟨L,q,lp,qn,lt,decay⟩ := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  refine ⟨L,q,lp,qn,lt,?_⟩
  intro G clock p r
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans P.pisot.2.1) (r*L))
  rw [p.open_mass_eq,← p.root_mass,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply (mul_le_mul_of_nonneg_left
    (decay _ (p.forest.realized b) r) (p.scale_nonneg b)).trans
  exact le_of_eq (by ring)

/-- The decay estimate on the *native* tick ledger at every rank
that reads a Pisot block endpoint. There is no rank-depth identification. -/
theorem Target.native_layers (P : Target) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ {G : Grid} {clock : Clock}, Plan P clock G →
      radius G.start ≤ traceRadius → ∀ K r b : ℕ, K ≤ G.horizon → clock.depth r = b*L →
        G.layer K r ≤ q^b * (G.denominator:ℝ) := by
  obtain ⟨L,q,lp,qn,lt,decay⟩ := P.transported_decay
  refine ⟨L,q,lp,qn,lt,?_⟩
  intro G clock p fit K r b hk eq
  have bound := p.layer_le fit K r hk
  rw [eq] at bound
  exact bound.trans (decay p b)

section WholeBlocks

open PisotSpec.ResetBranching PisotSpec.OrderedResidueSupport
open PisotSpec.NonunitReturnSeparation PisotSpec.ExposedPairExclusion
variable {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

private theorem seed_overlap {o : Overlap n} (real : σ.RealOverlap β ℓ o) :
    IsOverlap ℓ o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := real
  exact h

private theorem legal_row (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ∀ c ∈ wordIter (σ.trapSub β ℓ) k o, σ.RealOverlap β ℓ c := by
  induction k with
  | zero =>
    intro c hc
    have eq : c = o := by simpa [wordIter] using hc
    exact eq.symm ▸ real
  | succ k ih =>
    intro c hc
    obtain ⟨p,hp,edge⟩ := List.mem_flatMap.mp hc
    have actual := ih p hp
    exact PisotSpec.realOverlap_child_realized σ β hb ℓ lengths actual
      (σ.trapSub_mem lengths hb (seed_overlap actual) edge)

private theorem flat_sum {A : Type*} (w : List A) (f : A → List A) (g : A → ℝ) :
    ((w.flatMap f).map g).sum = (w.map fun a => ((f a).map g).sum).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.flatMap_cons, ih]

private theorem scale_sum {A : Type*} (w : List A) (f : A → ℝ) (s : ℝ) :
    (w.map fun a => s * f a).sum = s * (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_add]

private theorem row_length (lengths : σ.LengthVec β ℓ) (hb : 0 < β) {o : Overlap n}
    (real : σ.RealOverlap β ℓ o) (k : ℕ) :
    ((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum = β^k * ovLen ℓ o := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [wordIter, flat_sum]
    calc
      _ = ((wordIter (σ.trapSub β ℓ) k o).map (fun p => β * ovLen ℓ p)).sum := by
        congr 1
        apply List.map_congr_left
        intro p hp
        exact σ.trapSub_len lengths hb (seed_overlap (legal_row lengths hb real k p hp))
      _ = β * (((wordIter (σ.trapSub β ℓ) k o).map (ovLen ℓ)).sum) := by
        exact scale_sum _ _ _
      _ = β^(k+1) * ovLen ℓ o := by rw [ih, pow_succ']; ring


/-- Apply the existing Pisot estimate after the initial incomplete
block. All the occurrences in that prefix have their original weights. -/
private theorem arbitrary_depth (lengths : σ.LengthVec β ℓ) (hb : 0 < β)
    {L : ℕ} {q : ℝ}
    (decay : ∀ o, σ.RealOverlap β ℓ o → ∀ b : ℕ,
      unmatchedWidth σ β ℓ (b*L) o ≤ q^b * (β^(b*L) * ovLen ℓ o))
    {o : Overlap n} (real : σ.RealOverlap β ℓ o) (d : ℕ) :
    unmatchedWidth σ β ℓ d o ≤ q^(d/L) * (β^d * ovLen ℓ o) := by
  let r := d % L
  let b := d / L
  have e : r+b*L = d := by
    unfold r b
    rw [Nat.mul_comm,Nat.mod_add_div]
  let w := wordIter (σ.trapSub β ℓ) r o
  calc
    _ = (w.map fun a => unmatchedWidth σ β ℓ (b*L) a).sum := by
      conv_lhs => rw [← e,unmatchedWidth,wordIter_add,flat_sum]
      rfl
    _ ≤ (w.map fun a => (q^b * β^(b*L)) * ovLen ℓ a).sum := by
      apply List.sum_le_sum
      intro a ha
      exact (decay a (legal_row lengths hb real r a ha) b).trans_eq
        (mul_assoc _ _ _).symm
    _ = (q^b * β^(b*L)) * (β^r * ovLen ℓ o) := by
      rw [scale_sum]
      exact congrArg (fun z => q^b * β^(b*L) * z) (row_length lengths hb real r)
    _ = _ := by
      have ep : β^d = β^r * β^(b*L) := by rw [← pow_add,e]
      rw [ep]
      unfold b
      ring

end WholeBlocks

/-- The schedule is read at its actual depth. The native rank is
never used as a substitution exponent. -/
theorem Target.all_ranks (P : Target) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ {G : Grid} {clock : Clock}, Plan P clock G →
      radius G.start ≤ traceRadius → ∀ K r : ℕ, K ≤ G.horizon →
        G.layer K r ≤ q^(clock.depth r / L) * (G.denominator:ℝ) := by
  obtain ⟨L,q,lp,qn,lt,decay⟩ := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  refine ⟨L,q,lp,qn,lt,?_⟩
  intro G clock plan fit K r hk
  have hb := zero_lt_one.trans P.pisot.2.1
  apply (plan.layer_le fit K r hk).trans
  apply le_of_mul_le_mul_left _ (pow_pos hb (clock.depth r))
  rw [plan.open_mass_eq,← plan.root_mass,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply (mul_le_mul_of_nonneg_left
    (arbitrary_depth P.lengths hb decay (plan.forest.realized b) (clock.depth r))
      (plan.scale_nonneg b)).trans
  exact le_of_eq (by ring)

end WilsonConditioner

/-- A single conditioner for one selected Wilson family. Each plan
covers all subprefixes up to its stated horizon. The Pisot target and clock precede
the mesh and volume quantifiers. -/
structure WilsonConditioner (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) where
  target : WilsonConditioner.Target
  clock : WilsonConditioner.Clock
  fit : radius i ≤ traceRadius
  plans : ∀ K : ℕ, ∀ᶠ a in nested, Nonempty (WilsonConditioner.Plan target clock
    ⟨g,slope,m,o,i,a,K⟩)

namespace WilsonConditioner
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {i : ℕ}

/-- The output of the conditioner on the original integer tick count.
Both constants come from the target's literal return/overlap theorem.
At each horizon the same grid witnesses all ranks. -/
theorem work_transfer (c : WilsonConditioner g slope m o i) :
    ∃ (L : ℕ) (q : ℝ), 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ K : ℕ, ∀ᶠ a in nested, (work g slope m o i K a : ℝ) ≤
        (∑ r ∈ Finset.range K, q^(c.clock.depth r / L)) * ((m a.2:ℝ)+2) := by
  obtain ⟨L,q,lp,qn,lt,bound⟩ := c.target.all_ranks
  refine ⟨L,q,lp,qn,lt,?_⟩
  intro K
  filter_upwards [c.plans K] with a h
  obtain ⟨plan⟩ := h
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  have fit : radius G.start ≤ traceRadius := c.fit
  have pay := Finset.sum_le_sum (s := Finset.range K) (fun r _ =>
    bound (G := G) (clock := c.clock) plan fit K r le_rfl)
  rw [G.total_layers fit,← Finset.sum_mul] at pay
  simpa only [G,Grid.denominator,Nat.cast_add,Nat.cast_ofNat] using pay

end WilsonConditioner

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting

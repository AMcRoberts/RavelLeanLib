import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonConditioner

/-! # Finite disintegration of the Wilson conditioner

The sole allocation is at the last observable depth. Every earlier
occurrence is recovered by summing its own children. Beyond observation
the factor beta and the two physical lengths determine the split.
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


open PisotSpec.ResetBranching PisotSpec.OrderedResidueSupport
open PisotSpec.NonunitReturnSeparation PisotSpec.ExposedPairExclusion

theorem Grid.cut_lt {G : Grid} (s : G.State) : s.cut < G.denominator := by
  by_contra! large
  have flat (k : ℕ) (h : G.denominator ≤ k) :
      addr (G.meshOrder G.index.2) G.start k = 1 := by
    have le : (G.meshOrder G.index.2:ℝ)+2 ≤ (↑(G.start+k:ℕ):ℝ)+1 := by
      exact_mod_cast (show G.meshOrder G.index.2+2 ≤ G.start+k+1 from
        h.trans (by omega))
    have sm : radius (G.start+k) * ((G.meshOrder G.index.2:ℝ)+2) ≤ 1 := by
      rw [radius,inv_mul_le_iff₀ (by positivity),mul_one]
      exact le
    have zero : oddScale (radius (G.start+k)) (G.meshOrder G.index.2) < 1 :=
      (Nat.floor_lt (by have := radius_positive (G.start+k); positivity)).mpr
        (by push_cast; linarith)
    unfold addr oddAddress
    omega
  have h := s.located
  rw [Grid.band,flat _ large,flat _ (large.trans (Nat.le_succ _))] at h
  exact h.2.not_ge h.1

def lastDepth (clock : Clock) (G : Grid) := clock.depth (min G.denominator G.horizon - 1)

theorem observed_depth (clock : Clock) {G : Grid} (s : G.State) :
    clock.depth s.rank ≤ lastDepth clock G := by
  have l := Grid.cut_lt s
  have b := s.born
  have h := s.seen
  exact clock.ordered (by omega : s.rank ≤ min G.denominator G.horizon - 1)

namespace Forest
variable {P : Target} (F : Forest P)

private theorem flatMap_index_parent {X Y : Type*} (g : X → List Y) (u : List X) (j : ℕ)
    (hj : j < (u.flatMap g).length) :
    ∃ i, ∃ hi : i < u.length, ∃ r < (g u[i]).length,
      j = ((u.take i).flatMap g).length+r := by
  induction u generalizing j with
  | nil => simp at hj
  | cons a u ih =>
    by_cases h : j < (g a).length
    · exact ⟨0,by simp,j,h,by simp⟩
    · have tail : j-(g a).length < (u.flatMap g).length := by
        simp only [List.flatMap_cons,List.length_append] at hj
        omega
      obtain ⟨i,hi,r,hr,eq⟩ := ih _ tail
      refine ⟨i+1,Nat.succ_lt_succ hi,r,hr,?_⟩
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append]
      omega

private theorem start_mono {X Y : Type} (g : X → List Y) (u : List X)
    {i j : ℕ} (le : i ≤ j) :
    ((u.take i).flatMap g).length ≤ ((u.take j).flatMap g).length := by
  obtain ⟨w,e⟩ := List.take_prefix_take_left (l := u) le
  simp only [← e,List.flatMap_append,List.length_append]
  omega

private theorem start_next {X Y : Type} (g : X → List Y) (u : List X)
    (i : ℕ) (hi : i < u.length) :
    ((u.take (i+1)).flatMap g).length =
      ((u.take i).flatMap g).length + (g u[i]).length := by
  rw [List.take_succ_eq_append_getElem hi,List.flatMap_append,
    List.length_append,List.flatMap_singleton]

private theorem read_inside {X Y : Type} (g : X → List Y) (u : List X)
    (j : Fin u.length) (l : Fin (g (u.get j)).length) :
    ∃ k : Fin (u.flatMap g).length,
      k.val = ((u.take j.val).flatMap g).length + l.val ∧
      (u.flatMap g).get k = (g (u.get j)).get l := by
  have piece : u.flatMap g =
      (u.take j.val).flatMap g ++ (g (u.get j) ++ (u.drop (j.val+1)).flatMap g) := by
    conv_lhs => rw [show u = u.take j.val ++ u[j.val] :: u.drop (j.val+1) by
      rw [← List.drop_eq_getElem_cons j.isLt,List.take_append_drop]]
    rw [List.flatMap_append,List.flatMap_cons]
    rfl
  have bound : ((u.take j.val).flatMap g).length + l.val < (u.flatMap g).length := by
    rw [piece,List.length_append,List.length_append]
    have h := l.isLt
    omega
  refine ⟨⟨_,bound⟩,rfl,?_⟩
  have e := congrArg (fun w : List Y => w[((u.take j.val).flatMap g).length + l.val]?) piece
  simp only [List.getElem?_eq_getElem bound,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left l.isLt,List.getElem?_eq_getElem l.isLt] at e
  exact Option.some.inj e

def block (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :=
  P.sigma.trapSub P.beta P.ell (F.node d b j)

theorem indexed_child (d : ℕ) (b : Fin F.roots) (j : F.Index d b)
    (l : Fin (F.block d b j).length) :
    ∃ k : F.Index (d+1) b,
      k.val = (((F.row d b).take j.val).flatMap (P.sigma.trapSub P.beta P.ell)).length + l.val ∧
      F.node (d+1) b k = (F.block d b j).get l :=
  read_inside (P.sigma.trapSub P.beta P.ell) (F.row d b) j l

def indexOf (d : ℕ) (b : Fin F.roots) (j : F.Index d b)
    (l : Fin (F.block d b j).length) : F.Index (d+1) b :=
  (F.indexed_child d b j l).choose

theorem index_spec (d : ℕ) (b : Fin F.roots) (j : F.Index d b)
    (l : Fin (F.block d b j).length) :
    (F.indexOf d b j l).val =
      (((F.row d b).take j.val).flatMap (P.sigma.trapSub P.beta P.ell)).length + l.val ∧
    F.node (d+1) b (F.indexOf d b j l) = (F.block d b j).get l :=
  (F.indexed_child d b j l).choose_spec

theorem index_inj (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    Function.Injective (F.indexOf d b j) := by
  intro l r eq
  have e := congrArg Fin.val eq
  rw [(F.index_spec d b j l).1,(F.index_spec d b j r).1] at e
  exact Fin.ext (Nat.add_left_cancel e)

theorem parent_unique {d : ℕ} {b : Fin F.roots} {j j' : F.Index d b}
    {k : F.Index (d+1) b} (h : F.child d b j k) (h' : F.child d b j' k) : j = j' := by
  let u := F.row d b
  let g := P.sigma.trapSub P.beta P.ell
  have span (p : F.Index d b) (hp : F.child d b p k) :
      ((u.take p.val).flatMap g).length ≤ k.val ∧
        k.val < ((u.take (p.val+1)).flatMap g).length := by
    obtain ⟨l,e,_⟩ := hp
    rw [start_next g u p.val p.isLt]
    change k.val = ((u.take p.val).flatMap g).length + l.val at e
    have hl : l.val < (g u[p.val]).length := l.isLt
    omega
  obtain ⟨a,c⟩ := span j h
  obtain ⟨a',c'⟩ := span j' h'
  rcases lt_trichotomy j.val j'.val with lt|eq|lt
  · exact False.elim (a'.not_gt (c.trans_le (start_mono g u lt)))
  · exact Fin.ext eq
  · exact False.elim (a.not_gt (c'.trans_le (start_mono g u lt)))

theorem has_parent (d : ℕ) (b : Fin F.roots) (k : F.Index (d+1) b) :
    ∃ j : F.Index d b, F.child d b j k := by
  obtain ⟨j,hj,r,hr,e⟩ := flatMap_index_parent (P.sigma.trapSub P.beta P.ell)
    (F.row d b) k.val k.isLt
  let u : F.Index d b := ⟨j,hj⟩
  let l : Fin (F.block d b u).length := ⟨r,hr⟩
  have eq : k = F.indexOf d b u l :=
    Fin.ext (e.trans (F.index_spec d b u l).1.symm)
  refine ⟨u,l,e,?_⟩
  rw [eq]
  exact (F.index_spec d b u l).2

def parent (d : ℕ) (b : Fin F.roots) (k : F.Index (d+1) b) :=
  (F.has_parent d b k).choose

theorem parent_iff (d : ℕ) (b : Fin F.roots) (j : F.Index d b) (k : F.Index (d+1) b) :
    F.child d b j k ↔ F.parent d b k = j := by
  have h : F.child d b (F.parent d b k) k := (F.has_parent d b k).choose_spec
  exact ⟨fun h' => F.parent_unique h h',fun e => e ▸ h⟩

theorem children (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    Finset.univ.filter (fun k => F.child d b j k) =
      Finset.univ.image (F.indexOf d b j) := by
  ext k
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨_,l,e,_⟩
    exact ⟨l,Finset.mem_univ _,Fin.ext ((F.index_spec d b j l).1.trans e.symm)⟩
  · rintro ⟨l,_,rfl⟩
    exact ⟨Finset.mem_univ _,l,F.index_spec d b j l⟩

theorem aggregate (d : ℕ) (b : Fin F.roots) (f : F.Index (d+1) b → ℝ) :
    (∑ j : F.Index d b, ∑ k ∈ Finset.univ.filter (fun k => F.child d b j k), f k) =
      ∑ k, f k := by
  simp only [Finset.sum_filter,F.parent_iff]
  rw [Finset.sum_comm]
  simp

theorem legal (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    P.sigma.RealOverlap P.beta P.ell (F.node d b j) := by
  induction d with
  | zero =>
    have h : F.node 0 b j ∈ [F.seed b] := List.get_mem (F.row 0 b) j
    rw [List.mem_singleton.mp h]
    exact F.realized b
  | succ d ih =>
    obtain ⟨p,l,_,e⟩ := F.has_parent d b j
    have h := ih p
    have ov : IsOverlap P.ell (F.node d b p) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,o⟩ := h
      exact o
    have mem : F.node (d+1) b j ∈ F.block d b p := e.symm ▸ List.get_mem _ _
    have hb := zero_lt_one.trans P.pisot.2.1
    exact PisotSpec.realOverlap_child_realized P.sigma P.beta hb P.ell P.lengths h
      (P.sigma.trapSub_mem P.lengths hb ov mem)

def length (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :=
  ovLen P.ell (F.node d b j)

theorem overlaps (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    IsOverlap P.ell (F.node d b j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := F.legal d b j
  exact h

theorem positive (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    0 < F.length d b j :=
  ovLen_pos P.lengths.1 (F.overlaps d b j)

theorem length_children (d : ℕ) (b : Fin F.roots) (j : F.Index d b) :
    (∑ k ∈ Finset.univ.filter (fun k => F.child d b j k), F.length (d+1) b k) =
      P.beta * F.length d b j := by
  rw [F.children,Finset.sum_image (F.index_inj d b j).injOn]
  unfold length
  have e (l : Fin (F.block d b j).length) := (F.index_spec d b j l).2
  simp_rw [e]
  rw [← List.sum_ofFn]
  simpa [List.ofFn_getElem_eq_map,List.get_eq_getElem,block] using
    P.sigma.trapSub_len P.lengths (zero_lt_one.trans P.pisot.2.1) (F.overlaps d b j)

end Forest

variable {P : Target} {clock : Clock} {G : Grid} {F : Forest P}
  {scale : Fin F.roots → ℝ} {d : ℕ}

/-- Each rank is observed on its actual depth. Several ranks can
refer to one cut. The same label must then answer all of them. -/
def agrees (F : Forest P) (clock : Clock) (G : Grid) (d : ℕ)
    (t : G.Tick) (b : Fin F.roots) (j : F.Index d b) : Prop :=
  ∀ s : G.State, s.time = t → clock.depth s.rank = d →
    (coincident (F.node d b j) ↔ s.paid)

/-- Follow the literal parent chain. Equality at the last depth alone
would lose earlier payment decisions. -/
def compatible (F : Forest P) (clock : Clock) (G : Grid) :
    ∀ d : ℕ, G.Tick → ∀ b : Fin F.roots, F.Index d b → Prop
  | 0,t,b,j => agrees F clock G 0 t b j
  | d+1,t,b,k => agrees F clock G (d+1) t b k ∧
      compatible F clock G d t b (F.parent d b k)

theorem compatible_now {t : G.Tick} {b : Fin F.roots} {j : F.Index d b}
    (h : compatible F clock G d t b j) : agrees F clock G d t b j := by
  cases d with
  | zero => exact h
  | succ _ => exact h.1

/-- A single finite transportation matrix. All allowed entries depend
only on the grid observations and the indexed root words. -/
structure Cut (F : Forest P) (scale : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (d : ℕ) where
  mass : G.Tick → ∀ b : Fin F.roots, F.Index d b → ℝ
  nonneg : ∀ t b j, 0 ≤ mass t b j
  unit : ∀ t, (∑ b, ∑ j, mass t b j) = 1
  width : ∀ b j, P.beta^d * (∑ t, mass t b j) = scale b * F.length d b j
  support : ∀ t b j, 0 < mass t b j → compatible F clock G d t b j

namespace Cut

def collapse (c : Cut F scale clock G (d+1)) (t : G.Tick)
    (b : Fin F.roots) (j : F.Index d b) :=
  ∑ k ∈ Finset.univ.filter (fun k => F.child d b j k), c.mass t b k

def down (c : Cut F scale clock G (d+1)) : Cut F scale clock G d where
  mass := c.collapse
  nonneg t b j := Finset.sum_nonneg fun k _ => c.nonneg t b k
  unit t := by
    unfold collapse
    simp_rw [F.aggregate]
    exact c.unit t
  width b j := by
    have bp := zero_lt_one.trans P.pisot.2.1
    apply mul_left_cancel₀ bp.ne'
    unfold collapse
    rw [Finset.sum_comm,← mul_assoc,← pow_succ',Finset.mul_sum]
    simp_rw [c.width]
    rw [← Finset.mul_sum,F.length_children]
    ring
  support t b j pos := by
    by_contra fail
    apply pos.not_ge
    apply Finset.sum_nonpos
    intro k hk
    by_contra! p
    have h := (c.support t b k p).2
    rw [(F.parent_iff d b j k).mp (Finset.mem_filter.mp hk).2] at h
    exact fail h

/-- Conditional fraction of the parent assigned to child k. The
normalization uses the physical length of this particular parent. -/
def fraction (F : Forest P) (d : ℕ) (b : Fin F.roots) (k : F.Index (d+1) b) :=
  F.length (d+1) b k / (P.beta * F.length d b (F.parent d b k))

theorem fraction_pos (F : Forest P) (d : ℕ) (b : Fin F.roots) (k : F.Index (d+1) b) :
    0 < fraction F d b k :=
  div_pos (F.positive _ _ _) (mul_pos (zero_lt_one.trans P.pisot.2.1) (F.positive _ _ _))

def split (c : Cut F scale clock G d) (t : G.Tick) (b : Fin F.roots)
    (k : F.Index (d+1) b) :=
  c.mass t b (F.parent d b k) * fraction F d b k

theorem split_sum (c : Cut F scale clock G d) (t : G.Tick) (b : Fin F.roots)
    (j : F.Index d b) :
    (∑ k ∈ Finset.univ.filter (fun k => F.child d b j k), c.split t b k) = c.mass t b j := by
  have positive := mul_pos (zero_lt_one.trans P.pisot.2.1) (F.positive d b j)
  calc
    _ = ∑ k ∈ Finset.univ.filter (fun k => F.child d b j k),
          c.mass t b j * (F.length (d+1) b k / (P.beta * F.length d b j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [split,fraction,(F.parent_iff d b j k).mp (Finset.mem_filter.mp hk).2]
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.sum_div,F.length_children,
        div_self positive.ne',mul_one]

/-- Refine freely only after all Wilson observations on this grid
have been accounted for. -/
def up (c : Cut F scale clock G d) (late : lastDepth clock G ≤ d) :
    Cut F scale clock G (d+1) where
  mass := c.split
  nonneg t b k := mul_nonneg (c.nonneg _ _ _) (fraction_pos _ _ _ _).le
  unit t := by
    refine Eq.trans ?_ (c.unit t)
    apply Finset.sum_congr rfl
    intro b _
    rw [← F.aggregate d b (c.split t b)]
    exact Finset.sum_congr rfl fun j _ => c.split_sum t b j
  width b k := by
    have bp := zero_lt_one.trans P.pisot.2.1
    have lp := F.positive d b (F.parent d b k)
    unfold split
    rw [← Finset.sum_mul,pow_succ]
    calc
      _ = (P.beta^d * (∑ t, c.mass t b (F.parent d b k))) * P.beta *
          fraction F d b k := by ring
      _ = _ := by
        rw [c.width,fraction]
        field_simp
  support t b k pos := by
    unfold split at pos
    have p := pos_of_mul_pos_left pos (fraction_pos F d b k).le
    refine ⟨?_,c.support t b _ p⟩
    intro s _ eq
    exact False.elim ((Nat.not_succ_le_self d)
      (eq.ge.trans ((observed_depth clock s).trans late)))

def Sews (c : Cut F scale clock G d) (c' : Cut F scale clock G (d+1)) : Prop :=
  ∀ t b j, c.mass t b j = c'.collapse t b j

theorem down_sews (c : Cut F scale clock G (d+1)) : Sews c.down c :=
  fun _ _ _ => rfl

theorem up_sews (c : Cut F scale clock G d) (late : lastDepth clock G ≤ d) :
    Sews c (c.up late) :=
  fun t b j => (c.split_sum t b j).symm

end Cut

/-- Sew backwards to zero and forwards indefinitely from a single cut.
The recursion below the observed depth never calls the free split. -/
private theorem sew {X : ℕ → Type} (link : ∀ d, X d → X (d+1) → Prop)
    (prev : ∀ d, ∀ y : X (d+1), ∃ x : X d, link d x y)
    (N : ℕ) (top : X N)
    (next : ∀ d ≥ N, ∀ x : X d, ∃ y : X (d+1), link d x y) :
    ∃ x : ∀ d, X d, x N = top ∧ ∀ d, link d (x d) (x (d+1)) := by
  induction N generalizing X with
  | zero =>
    let f : ∀ d, X d := fun d => Nat.rec (motive := X) top
      (fun k x => (next k (Nat.zero_le _) x).choose) d
    exact ⟨f,rfl,fun d => (next d (Nat.zero_le _) (f d)).choose_spec⟩
  | succ N ih =>
    obtain ⟨tail,atTop,step⟩ := ih (X := fun d => X (d+1))
      (fun d => link (d+1)) (fun d => prev (d+1)) top
      (fun d le => next (d+1) (Nat.succ_le_succ le))
    obtain ⟨base,first⟩ := prev 0 (tail 0)
    let f : ∀ d, X d := fun d => Nat.casesOn (motive := X) d base tail
    refine ⟨f,atTop,?_⟩
    intro d
    cases d with
    | zero => exact first
    | succ d => exact step d

theorem Cut.toPlan (hn : ∀ b, 0 ≤ scale b)
    (c : Cut F scale clock G (lastDepth clock G)) :
    ∃ p : Plan P clock G, p.forest = F := by
  obtain ⟨chain,_,links⟩ := sew (X := Cut F scale clock G)
    (fun _ => Cut.Sews) (fun _ y => ⟨y.down,y.down_sews⟩)
    _ c (fun _ h x => ⟨x.up h,x.up_sews h⟩)
  let p : Plan P clock G := {
    forest := F
    scale := scale
    scale_nonneg := hn
    mass := fun d => (chain d).mass
    nonneg := fun d => (chain d).nonneg
    tick_mass := fun d => (chain d).unit
    length_mass := fun d => (chain d).width
    refine_mass := fun d => links d
    payment := by
      intro s b j positive
      exact compatible_now ((chain _).support s.time b j positive) s rfl rfl }
  exact ⟨p,rfl⟩

/-- Restriction to a finite cut preserves every past payment, because
a positive atom has positive mass at each indexed ancestor. -/
def Plan.atDepth (p : Plan P clock G) (d : ℕ) :
    Cut p.forest p.scale clock G d where
  mass := p.mass d
  nonneg := p.nonneg d
  unit := p.tick_mass d
  width := p.length_mass d
  support := by
    intro t b j
    induction d with
    | zero =>
      intro pos s time eq
      subst t
      have pay := p.payment s
      rw [eq] at pay
      exact pay b j pos
    | succ d ih =>
      intro pos
      refine ⟨?_,ih (p.forest.parent d b j) ?_⟩
      · intro s time eq
        subst t
        have pay := p.payment s
        rw [eq] at pay
        exact pay b j pos
      · rw [p.refine_mass]
        have mem := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (p.forest.parent_iff d b _ j).mpr rfl⟩
        exact pos.trans_le (Finset.single_le_sum (fun k _ => p.nonneg (d+1) t b k) mem)

/-- Finite feasibility is exact. The same forest and scale serve all
depths of the resulting plan. -/
theorem plan_iff_terminal (P : Target) (clock : Clock) (G : Grid) :
    Nonempty (Plan P clock G) ↔
      ∃ (F : Forest P) (scale : Fin F.roots → ℝ), (∀ b, 0 ≤ scale b) ∧
        Nonempty (Cut F scale clock G (lastDepth clock G)) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.forest,p.scale,p.scale_nonneg,⟨p.atDepth _⟩⟩
  · rintro ⟨F,s,nn,⟨c⟩⟩
    obtain ⟨p,_⟩ := c.toPlan nn
    exact ⟨p⟩

end WilsonConditioner
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting

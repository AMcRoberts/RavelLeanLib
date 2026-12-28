import research.CausalCylinderSignedTiling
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

theorem frontier_mono (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Monotone (frontier C.law i fit) := by
  intro a b ab
  by_contra! h
  have paid := (front_iff C.law i fit a _).mp h
  have pos := threshold_positive
    ((radius_anti ((Nat.le_add_right i (frontier C.law i fit b)).trans (Nat.le_succ _))).trans fit)
  have vis : radius a < size C.law (i+a) := by
    by_contra no
    rw [Waiting.observed,if_neg no] at paid
    exact pos.not_ge paid.le
  have next : radius b < size C.law (i+b) := by
    refine (radius_anti ab).trans_lt (vis.trans_le ?_)
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.add_le_add_left ab i))).2
  have upper := Nat.find_spec (stop_exists C.law i fit b)
  change Waiting.observed C.law i b ≤ threshold (i+frontier C.law i fit b+1) at upper
  rw [Waiting.observed,if_pos next] at upper
  rw [Waiting.observed,if_pos vis] at paid
  exact paid.not_ge ((secant_order C (Nat.add_le_add_left ab i)).trans upper)

theorem run_ab (k : ℕ) : ab (List.replicate k x) = Pi.single x (k:ℤ) := by
  induction k with
  | zero => simp [ab_nil]
  | succ k ih =>
    rw [List.replicate_succ,ab_cons,ih,← Pi.single_add]
    simp [add_comm]

theorem strip_identity (k p : ℕ) :
    let D := Pi.single x (k:ℤ)
    strip x y k p =
      chain (List.replicate p y ++ [x]) D - chain ([x] ++ List.replicate p y) D := by
  intro D
  induction p with
  | zero => simp [strip]
  | succ p ih =>
    have run : List.replicate (p+1) y = List.replicate p y ++ [y] := by
      rw [← List.replicate_one (a := y),← List.replicate_add]
    rw [strip,Finset.sum_range_succ,← strip,ih,run,List.append_assoc,
      ← List.append_assoc [x],chain_append _ ([y] ++ [x]),chain_append _ [y],
      chain_append _ [x],cell]
    simp only [List.singleton_append,chain,ab_cons,run_ab,
      site,D,add_zero,add_comm,add_left_comm]
    abel


def rectangle (x y : Fin n) (k h : ℕ) :=
  List.replicate k x ++ List.replicate h y

theorem extend_rectangle (k p : ℕ) :
    chain (rectangle x y k p ++ [x]) 0 =
      chain (rectangle x y (k+1) p) 0 + strip x y k p := by
  have run : List.replicate (k+1) x = List.replicate k x ++ [x] := by
    rw [← List.replicate_one (a := x),← List.replicate_add]
  rw [rectangle,rectangle,run,List.append_assoc,List.append_assoc,
    chain_append,chain_append (List.replicate k x) ([x] ++ List.replicate p y),
    run_ab,zero_add,strip_identity]
  abel

theorem follow (p : ℕ → ℕ) (ordered : Monotone p) (k h : ℕ)
    (enough : ∀ a < k, p a ≤ h) :
    ∃ w : List (Fin n), ab w = ab (rectangle x y k h) ∧
      chain w 0 = chain (rectangle x y k h) 0 +
        ∑ a ∈ Finset.range k, strip x y a (p a) := by
  induction k generalizing h with
  | zero => exact ⟨_,rfl,by rw [Finset.range_zero,Finset.sum_empty,add_zero]⟩
  | succ k ih =>
    obtain ⟨w,abW,read⟩ := ih (p k) (fun a lt => ordered lt.le)
    let extra := List.replicate (h - p k) y
    have same : ab (w ++ [x]) = ab (rectangle x y (k+1) (p k)) := by
      rw [ab_append,abW,rectangle,rectangle,ab_append,ab_append,run_ab,run_ab,
        run_ab,ab_cons,ab_nil,add_zero,Nat.cast_succ,Pi.single_add]
      abel
    have place : chain (w ++ [x]) 0 = chain (rectangle x y (k+1) (p k)) 0 +
        ∑ a ∈ Finset.range (k+1), strip x y a (p a) := by
      rw [chain_append,abW,read,Finset.sum_range_succ,add_right_comm,
        ← chain_append,extend_rectangle]
      abel
    have top : rectangle x y (k+1) h = rectangle x y (k+1) (p k) ++ extra := by
      unfold rectangle extra
      rw [List.append_assoc,← List.replicate_add,Nat.add_sub_of_le (enough k (Nat.lt_succ_self _))]
    refine ⟨w ++ [x] ++ extra,?_,?_⟩
    · rw [top,ab_append,ab_append _ extra,same]
    rw [top,chain_append,chain_append _ extra,place,same,add_right_comm]


theorem paired_paths (hs : 0 < slope) (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ab u = ab v ∧
      netSheet x y C.law i fit H = chain u 0 - chain v 0 := by
  let p := frontier C.law i fit
  let h := max (p H) H
  have inc := frontier_mono i C hs fit
  obtain ⟨u,eu,hu⟩ := follow x y p inc H h
    (fun j lt => (inc lt.le).trans (le_max_left _ _))
  obtain ⟨v,ev,hv⟩ := follow x y Nat.succ (fun _ _ le => Nat.succ_le_succ le) H h
    (fun j lt => (show j+1 ≤ H from lt).trans (le_max_right _ _))
  refine ⟨u,v,eu.trans ev.symm,?_⟩
  rw [hu,hv,add_sub_add_left_eq_sub,netSheet,← Finset.sum_sub_distrib]
  rfl

include len in
theorem unit_transport (hs : 0 < slope) (fit : radius i ≤ traceRadius) (H m : ℕ)
    (Q : Tile n) : |coef (infl sigma m (netSheet x y C.law i fit H)) Q| ≤ 1 := by
  obtain ⟨u,v,_,eq⟩ := paired_paths x y i C hs fit H
  rw [eq]
  exact SplitSlow.unit_chain_sub len u v m Q

include len in
theorem path_unique (w : List (Fin n)) {P Q : Tile n} {t : ℝ}
    (cp : coef (chain w 0) P ≠ 0) (cq : coef (chain w 0) Q ≠ 0)
    (lp : lft ell P ≤ t) (rp : t < rgt ell P)
    (lq : lft ell Q ≤ t) (rq : t < rgt ell Q) : P = Q := by
  obtain ⟨a,ha,rfl⟩ := supportIn_chain _ _ P cp
  obtain ⟨b,hb,rfl⟩ := supportIn_chain _ _ Q cq
  simp only [lft,rgt,zero_add,← pos_cut] at lp rp lq rq
  rcases lt_trichotomy a b with lt|eq|gt
  · have le := pos_mono ell len.1 w (Nat.succ_le_of_lt lt)
    rw [Nat.succ_eq_add_one,Subst.pos_succ ell _ _ ha] at le
    exact (rp.not_ge (le.trans lq)).elim
  · subst b
    rfl
  · have le := pos_mono ell len.1 w (Nat.succ_le_of_lt gt)
    rw [Nat.succ_eq_add_one,Subst.pos_succ ell _ _ hb] at le
    exact (rq.not_ge (le.trans lp)).elim


include len in
theorem distinct_signs (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (H m : ℕ) {t : ℝ} {P Q : Tile n}
    (lp : lft ell P ≤ t) (rp : t < rgt ell P)
    (lq : lft ell Q ≤ t) (rq : t < rgt ell Q)
    (hp : coef (infl sigma m (netSheet x y C.law i fit H)) P ≠ 0)
    (hq : coef (infl sigma m (netSheet x y C.law i fit H)) Q ≠ 0)
    (ne : P ≠ Q) :
    coef (infl sigma m (netSheet x y C.law i fit H)) P +
      coef (infl sigma m (netSheet x y C.law i fit H)) Q = 0 := by
  obtain ⟨u,v,_,eq⟩ := paired_paths x y i C hs fit H
  rw [eq,infl_sub,infl_chain,infl_chain,Matrix.mulVec_zero,sub_eq_add_neg] at hp hq ⊢
  simp only [coef_add,coef_neg] at hp hq ⊢
  have range (w : List (Fin n)) (A : Tile n) :
      0 ≤ coef (chain w 0) A ∧ coef (chain w 0) A ≤ 1 :=
    ⟨SplitSlow.chain_coeff_nonneg w 0 A.1 A.2,SplitSlow.chain_coeff_le_one len w 0 A.1 A.2⟩
  have separate (w : List (Fin n)) : coef (chain w 0) P = 0 ∨ coef (chain w 0) Q = 0 :=
    or_iff_not_imp_left.mpr fun cp => Classical.byContradiction fun cq =>
      ne (path_unique len w cp cq lp rp lq rq)
  have left := separate (u.flatMap (sigma.iter m))
  have right := separate (v.flatMap (sigma.iter m))
  have up := range (u.flatMap (sigma.iter m)) P
  have uq := range (u.flatMap (sigma.iter m)) Q
  have vp := range (v.flatMap (sigma.iter m)) P
  have vq := range (v.flatMap (sigma.iter m)) Q
  omega

include len in
theorem two_columns (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (H m : ℕ) {lo hi : ℝ} {U : Finset (Tile n)}
    (family : ResetBranching.Family sigma beta ell (fun a b => a = b) lo hi U)
    (large : 2 ≤ U.card)
    (support : ∀ P ∈ U, coef (infl sigma m (netSheet x y C.law i fit H)) P ≠ 0) :
    U.card = 2 ∧ ∃ P ∈ U, ∃ Q ∈ U,
      coef (infl sigma m (netSheet x y C.law i fit H)) P = 1 ∧
      coef (infl sigma m (netSheet x y C.law i fit H)) Q = -1 := by
  let f := coef (infl sigma m (netSheet x y C.law i fit H))
  have opp (P) (p : P ∈ U) (Q) (q : Q ∈ U) (ne : P ≠ Q) : f P + f Q = 0 :=
    distinct_signs len x y i C hs fit H m (family.inside P p).1
      (family.room.trans_le (family.inside P p).2) (family.inside Q q).1
      (family.room.trans_le (family.inside Q q).2) (support P p) (support Q q) ne
  have unit (P) (p : P ∈ U) : f P = 1 ∨ f P = -1 := by
    have b : |f P| ≤ 1 := unit_transport len x y i C hs fit H m P
    have a : f P ≠ 0 := support P p
    rw [abs_le] at b
    omega
  obtain ⟨P,p,Q,q,ne⟩ := Finset.one_lt_card.mp large
  have both := opp P p Q q ne
  have only : U ⊆ {P,Q} := by
    intro A mem
    by_contra no
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at no
    have ap := opp A mem P p no.1
    have aq := opp A mem Q q no.2
    have a := unit A mem
    omega
  refine ⟨le_antisymm ((Finset.card_le_card only).trans (by simp [ne])) large,?_⟩
  rcases unit P p with plus|minus
  · exact ⟨P,p,Q,q,plus,show f Q = -1 by omega⟩
  exact ⟨Q,q,P,p,show f Q = 1 by omega,minus⟩


/- Choose the overlap once before varying the horizon. At every depth
below the common tile, both signed entries and the full two-column rank
persist for all future horizons. -/
include len ex in
theorem paired_tiling (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (bad : ¬ TileChains.Slow sigma ell (cell x y 0 0))
    (active : ∃ k, frontier C.law i fit k ≠ k+1) :
    ∃ N L W, (∀ H ≥ N, CriticalCarrier.Tiled sigma beta ell
      (netSheet x y C.law i fit H) L W) ∧
      ∀ d R, Below sigma d W R →
        ∃ j B lo hi U, Below sigma j R B ∧ lft ell B ≤ lo ∧ hi ≤ rgt ell B ∧
          ResetBranching.Family sigma beta ell (fun a b => a = b) lo hi U ∧ U.card = 2 ∧
          (∃ P ∈ U, ∃ Q ∈ U, ∀ H ≥ N,
            coef (infl sigma (L+d+j) (netSheet x y C.law i fit H)) P = 1 ∧
            coef (infl sigma (L+d+j) (netSheet x y C.law i fit H)) Q = -1) ∧
          ∀ r t, beta^r * lo ≤ t → t < beta^r * hi →
            (cfg sigma ell U r t).card = 2 ∧
            ((CriticalCarrier.columnMatrix sigma ell U r t).map (Int.castRingHom ℚ)).rank = 2 := by
  obtain ⟨k,L,W,tiled⟩ := signed_tiling len ex x y i C hs fit bad active
  obtain ⟨M,patch⟩ := stable_patch len ex x y C.law i fit L W
  let N := max M (k+1)
  have ready : k < N := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  refine ⟨N,L,W,fun H h => tiled H (ready.trans_le h),fun d R below => ?_⟩
  obtain ⟨j,B,lo,hi,U,step,left,right,fam,many,supp,rank,_⟩ :=
    (tiled N ready).2 d R below
  obtain ⟨two,P,p,Q,q,plus,minus⟩ := two_columns len x y i C hs fit N _ fam many supp
  have fixed (A) (ha : A ∈ U) (H) (h : N ≤ H) :
      coef (infl sigma (L+d+j) (netSheet x y C.law i fit H)) A =
      coef (infl sigma (L+d+j) (netSheet x y C.law i fit N)) A := by
    obtain ⟨al,ar⟩ := fam.inside A ha
    have meet := left.trans_lt (fam.room.trans_le ar)
    have meet' := al.trans_lt (fam.room.trans_le right)
    have mn : M ≤ N := le_max_left _ _
    rw [Nat.add_assoc]
    exact (patch H (mn.trans h) _ _ (below_trans below step) A meet meet').trans
      (patch N mn _ _ (below_trans below step) A meet meet').symm
  refine ⟨j,B,lo,hi,U,step,left,right,fam,two,
    ⟨P,p,Q,q,fun H h => ⟨(fixed P p H h).trans plus,(fixed Q q H h).trans minus⟩⟩,?_⟩
  intro r t l h
  exact ⟨(rank r t l h).1.trans two,(rank r t l h).2.1.trans two⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.frontier_mono
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.strip_identity
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.follow
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.paired_paths
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.unit_transport
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.path_unique
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.distinct_signs
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.two_columns
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.paired_tiling

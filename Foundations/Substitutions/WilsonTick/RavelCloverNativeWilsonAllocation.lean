import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonGluing

/-! # Exact allocation of Wilson ticks to indexed terminal occurrences

Payment histories specify prefix cylinders. Two cylinders that share
a terminal occurrence are ordered by the lengths of their observations.
Allocate a smallest cylinder first. Its neighbors either contain it or
are disjoint, so unit removal preserves all remaining inequalities.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested)
open PisotSpec.Subst
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
open scoped Classical

namespace Allocation
variable {I J : Type} [Fintype I] [Fintype J]

def Laminar (R : I → Finset J) : Prop :=
  ∀ i j, R i ⊆ R j ∨ R j ⊆ R i ∨ Disjoint (R i) (R j)

def Capacity (S : Finset I) (R : I → Finset J) (c : J → ℝ) : Prop :=
  ∀ i ∈ S, ((S.filter fun k => R k ⊆ R i).card : ℝ) ≤ ∑ j ∈ R i, c j

omit [Fintype I] in
/-- There is one inequality per distinct cylinder. No powerset search
over subsets of arbitrary unrelated marks is needed. -/
theorem allocate (R : I → Finset J) (tree : Laminar R) (S : Finset I) (c : J → ℝ)
    (nn : ∀ j, 0 ≤ c j) (total : ∑ j, c j = (S.card:ℝ)) (cap : Capacity S R c) :
    ∃ M : I → J → ℝ, (∀ i j, 0 ≤ M i j) ∧
      (∀ i ∈ S, ∑ j, M i j = 1) ∧
      (∀ j, ∑ i ∈ S, M i j = c j) ∧
      (∀ i j, 0 < M i j → j ∈ R i) := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | ne
    · subst S
      refine ⟨fun _ _ => 0,fun _ _ => le_rfl,by simp,?_,by simp⟩
      intro j
      have h := Finset.single_le_sum (f := c) (fun k _ => nn k) (Finset.mem_univ j)
      simp only [total,Finset.card_empty,Nat.cast_zero] at h
      simpa using (le_antisymm (nn j) h)
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image S (fun k => (R k).card) ne
    let A := R i
    let B := ∑ j ∈ A, c j
    have enough : 1 ≤ B := by
      have mem : i ∈ S.filter (fun k => R k ⊆ R i) := Finset.mem_filter.mpr ⟨hi,Finset.Subset.refl _⟩
      have pos := Finset.card_pos.mpr ⟨i,mem⟩
      exact (show (1:ℝ) ≤ ((S.filter fun k => R k ⊆ R i).card:ℝ) by exact_mod_cast pos).trans (cap i hi)
    have bp := zero_lt_one.trans_le enough
    let take := fun j => if j ∈ A then c j / B else 0
    have take_nn (j) : 0 ≤ take j := by
      unfold take
      split
      · exact div_nonneg (nn j) bp.le
      · exact le_rfl
    have take_le (j) : take j ≤ c j := by
      unfold take
      split
      · exact div_le_self (nn _) enough
      · exact nn _
    have supported (j) (h : 0 < take j) : j ∈ A := by
      by_contra miss
      simp [take,miss] at h
    have one : ∑ j, take j = 1 := by
      unfold take
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        ← Finset.sum_div]
      exact div_self bp.ne'
    let rem := fun j => c j - take j
    let T := S.erase i
    have rest : ∑ j, rem j = (T.card:ℝ) := by
      unfold rem
      rw [Finset.sum_sub_distrib,total,one]
      have size : T.card + 1 = S.card := Finset.card_erase_add_one hi
      have cast : (T.card:ℝ)+1 = S.card := by exact_mod_cast size
      linarith
    have budget : Capacity T R rem := by
      intro u hu
      obtain ⟨diff,us⟩ := Finset.mem_erase.mp hu
      have old := cap u us
      let neighbors := fun k => R k ⊆ R u
      have eq : T.filter neighbors = (S.filter neighbors).erase i := by
        ext k
        simp [T,and_assoc]
      by_cases inside : A ⊆ R u
      · have there : i ∈ S.filter neighbors := Finset.mem_filter.mpr ⟨hi,inside⟩
        have drop : (T.filter neighbors).card + 1 = (S.filter neighbors).card := by
          rw [eq,Finset.card_erase_add_one there]
        have hdrop : ((T.filter neighbors).card:ℝ)+1 = (S.filter neighbors).card := by
          exact_mod_cast drop
        have spend : ∑ j ∈ R u, take j ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => take_nn j)).trans_eq one
        unfold rem
        rw [Finset.sum_sub_distrib]
        change ((T.filter neighbors).card:ℝ) ≤ _
        change ((S.filter neighbors).card:ℝ) ≤ _ at old
        linarith only [old,hdrop,spend]
      have apart : Disjoint A (R u) := by
        rcases tree i u with h|h|h
        · exact False.elim (inside h)
        · have e : R u = R i := Finset.eq_of_subset_of_card_le h (least u us)
          exact False.elim (inside (fun j hj => by rw [e]; exact hj))
        · exact h
      have zero : ∑ j ∈ R u, take j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have miss : j ∉ A := fun h => Finset.disjoint_left.mp apart h hj
        simp [take,miss]
      have sub : T.filter neighbors ⊆ S.filter neighbors := by
        rw [eq]
        exact Finset.erase_subset _ _
      unfold rem
      rw [Finset.sum_sub_distrib,zero,sub_zero]
      exact (show ((T.filter neighbors).card:ℝ) ≤ (S.filter neighbors).card by
        exact_mod_cast Finset.card_le_card sub).trans old
    obtain ⟨M,positive,row,col,permitted⟩ :=
      ih T (Finset.erase_ssubset hi) rem (fun j => sub_nonneg.mpr (take_le j)) rest budget
    let out := fun k j => if k = i then take j else M k j
    refine ⟨out,?_,?_,?_,?_⟩
    · intro k j
      unfold out
      split
      · exact take_nn _
      · exact positive _ _
    · intro k hk
      by_cases e : k = i
      · simpa [out,e] using one
      · simpa [out,e] using row k (Finset.mem_erase.mpr ⟨e,hk⟩)
    · intro j
      have untouched : ∑ k ∈ S.erase i, out k j = rem j := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (col j)
        intro k hk
        exact if_neg (Finset.mem_erase.mp hk).1
      rw [← Finset.add_sum_erase S (fun k => out k j) hi,untouched]
      simp [out,rem]
    · intro k j h
      by_cases e : k = i
      · subst k
        exact supported j (by simpa [out] using h)
      · exact permitted k j (by simpa [out,e] using h)

theorem necessary (R : I → Finset J) (M : I → J → ℝ)
    (nn : ∀ i j, 0 ≤ M i j) (unit : ∀ i, ∑ j, M i j = 1)
    (support : ∀ i j, 0 < M i j → j ∈ R i) :
    Capacity Finset.univ R (fun j => ∑ i, M i j) := by
  intro i _
  let S := Finset.univ.filter fun k => R k ⊆ R i
  have full (k : I) (hk : k ∈ S) : ∑ j ∈ R i, M k j = 1 := by
    rw [← unit k]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ out
    exact le_antisymm (le_of_not_gt fun h => out ((Finset.mem_filter.mp hk).2
      (support k j h))) (nn _ _)
  calc
    _ = ∑ _k ∈ S, (1:ℝ) := by simp [S]
    _ = ∑ k ∈ S, ∑ j ∈ R i, M k j :=
      Finset.sum_congr rfl fun k hk => (full k hk).symm
    _ = ∑ j ∈ R i, ∑ k ∈ S, M k j := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => nn _ _)

end Allocation

variable {P : Target} {F : Forest P} {clock : Clock} {G : Grid} {d : ℕ}

namespace Grid

def ReadsWithin (G : Grid) (t u : G.Tick) : Prop :=
  ∀ s : G.State, s.time = t → ∃ v : G.State, v.time = u ∧ v.rank = s.rank

theorem reads_total (G : Grid) (t u : G.Tick) :
    G.ReadsWithin t u ∨ G.ReadsWithin u t := by
  by_cases ht : ∃ k < G.horizon, G.band t k
  · obtain ⟨k,ks,hk⟩ := ht
    by_cases hu : ∃ l < G.horizon, G.band u l
    · obtain ⟨l,ls,hl⟩ := hu
      rcases le_total k l with h|h
      · left
        intro s e
        have eq := band_unique (show G.band t s.cut from e ▸ s.located) hk
        exact ⟨⟨u,l,s.rank,hl,ls,s.born.trans (eq.le.trans h)⟩,rfl,rfl⟩
      · right
        intro s e
        have eq := band_unique (show G.band u s.cut from e ▸ s.located) hl
        exact ⟨⟨t,k,s.rank,hk,ks,s.born.trans (eq.le.trans h)⟩,rfl,rfl⟩
    · exact Or.inr fun s e => False.elim (hu ⟨s.cut,s.seen,e ▸ s.located⟩)
  · exact Or.inl fun s e => False.elim (ht ⟨s.cut,s.seen,e ▸ s.located⟩)

end Grid

theorem common_observation {t u : G.Tick} {b : Fin F.roots} {j : F.Index d b}
    (ht : compatible F clock G d t b j) (hu : compatible F clock G d u b j)
    (s v : G.State) (ts : s.time = t) (uv : v.time = u) (eq : v.rank = s.rank)
    (seen : clock.depth s.rank ≤ d) : s.paid ↔ v.paid := by
  induction d with
  | zero =>
    have e : clock.depth s.rank = 0 := Nat.eq_zero_of_le_zero seen
    exact ((compatible_now ht) s ts e).symm.trans
      ((compatible_now hu) v uv (by rw [eq,e]))
  | succ d ih =>
    rcases seen.eq_or_lt with e|l
    · exact ((compatible_now ht) s ts e).symm.trans
        ((compatible_now hu) v uv (by rw [eq,e]))
    · exact ih ht.2 hu.2 (Nat.le_of_lt_succ l)

theorem restrict_observations {t u : G.Tick}
    (transfer : ∀ s : G.State, s.time = t → clock.depth s.rank ≤ d →
      ∃ v : G.State, v.time = u ∧ v.rank = s.rank ∧ (s.paid ↔ v.paid))
    {b : Fin F.roots} {j : F.Index d b} (hu : compatible F clock G d u b j) :
    compatible F clock G d t b j := by
  induction d with
  | zero =>
    intro s ts e
    obtain ⟨v,uv,same,pay⟩ := transfer s ts e.le
    exact ((compatible_now hu) v uv (by rw [same,e])).trans pay.symm
  | succ d ih =>
    refine ⟨?_,ih (fun s ts le => transfer s ts (le.trans (Nat.le_succ _))) hu.2⟩
    intro s ts e
    obtain ⟨v,uv,same,pay⟩ := transfer s ts e.le
    exact ((compatible_now hu) v uv (by rw [same,e])).trans pay.symm

namespace Forest

abbrev Leaf (F : Forest P) (d : ℕ) := Σ b : Fin F.roots, F.Index d b

def allowed (F : Forest P) (clock : Clock) (G : Grid) (d : ℕ) (t : G.Tick) :
    Finset (F.Leaf d) :=
  Finset.univ.filter fun z => compatible F clock G d t z.1 z.2

theorem allowed_iff {t : G.Tick} {z : F.Leaf d} :
    z ∈ F.allowed clock G d t ↔ compatible F clock G d t z.1 z.2 := by
  simp [allowed]

theorem nested_of_meet {t u : G.Tick} (le : G.ReadsWithin t u)
    {z : F.Leaf d} (ht : z ∈ F.allowed clock G d t) (hu : z ∈ F.allowed clock G d u) :
    F.allowed clock G d u ⊆ F.allowed clock G d t := by
  intro w hw
  apply allowed_iff.mpr
  refine restrict_observations ?_ (allowed_iff.mp hw)
  intro s ts seen
  obtain ⟨v,uv,eq⟩ := le s ts
  exact ⟨v,uv,eq,common_observation (allowed_iff.mp ht) (allowed_iff.mp hu)
    s v ts uv eq seen⟩

theorem laminar (F : Forest P) (clock : Clock) (G : Grid) (d : ℕ) :
    Allocation.Laminar (F.allowed clock G d) := by
  intro t u
  by_cases h : Disjoint (F.allowed clock G d t) (F.allowed clock G d u)
  · exact Or.inr (Or.inr h)
  obtain ⟨z,ht,hu⟩ := Finset.not_disjoint_iff.mp h
  rcases G.reads_total t u with le|le
  · exact Or.inr (Or.inl (nested_of_meet le ht hu))
  · exact Or.inl (nested_of_meet le hu ht)

def supply (F : Forest P) (scale : Fin F.roots → ℝ) (d : ℕ) (z : F.Leaf d) :=
  scale z.1 * F.length d z.1 z.2 / P.beta^d

theorem supply_nonneg {scale : Fin F.roots → ℝ} (hn : ∀ b, 0 ≤ scale b)
    (z : F.Leaf d) : 0 ≤ F.supply scale d z :=
  div_nonneg (mul_nonneg (hn z.1) (F.positive _ _ _).le)
    (pow_nonneg (zero_lt_one.trans P.pisot.2.1).le _)

end Forest

/-- A finite set of scalar inequalities, with no unknown joint
probabilities. Each root contributes according to its physical length. -/
def Fits (F : Forest P) (scale : Fin F.roots → ℝ) (clock : Clock) (G : Grid) (d : ℕ) :=
  (∑ z, F.supply scale d z) = (G.denominator:ℝ) ∧
    Allocation.Capacity Finset.univ (F.allowed clock G d) (F.supply scale d)

theorem fits_iff_cut {scale : Fin F.roots → ℝ} (hn : ∀ b, 0 ≤ scale b) :
    Fits F scale clock G d ↔ Nonempty (Cut F scale clock G d) := by
  have bp := pow_pos (zero_lt_one.trans P.pisot.2.1) d
  constructor
  · rintro ⟨total,cap⟩
    have size : (∑ z, F.supply scale d z) = ((Finset.univ : Finset G.Tick).card:ℝ) := by
      simpa [Grid.Tick] using total
    obtain ⟨M,nn,unit,col,allowed⟩ := Allocation.allocate _ (F.laminar clock G d) _ _
      (Forest.supply_nonneg hn) size cap
    refine ⟨⟨fun t b j => M t ⟨b,j⟩,fun _ _ _ => nn _ _,?_,?_,?_⟩⟩
    · intro t
      have e := unit t (Finset.mem_univ _)
      rwa [Fintype.sum_sigma] at e
    · intro b j
      have e := col (⟨b,j⟩ : F.Leaf d)
      rw [e,Forest.supply,mul_div_cancel₀ _ bp.ne']
    · intro t b j h
      exact Forest.allowed_iff.mp (allowed t ⟨b,j⟩ h)
  · rintro ⟨c⟩
    let M := fun t (z : F.Leaf d) => c.mass t z.1 z.2
    have col : (fun z => ∑ t, M t z) = F.supply scale d := by
      funext z
      unfold Forest.supply M
      rw [← c.width,mul_div_cancel_left₀ _ bp.ne']
    have unit (t) : ∑ z, M t z = 1 := by
      rw [Fintype.sum_sigma]
      exact c.unit t
    constructor
    · rw [← col,Finset.sum_comm]
      simp [unit,Grid.Tick]
    · rw [← col]
      exact Allocation.necessary _ M (fun _ _ => c.nonneg _ _ _) unit
        (fun t z h => Forest.allowed_iff.mpr (c.support t z.1 z.2 h))

theorem plan_iff_fits (P : Target) (clock : Clock) (G : Grid) :
    Nonempty (Plan P clock G) ↔
      ∃ (F : Forest P) (scale : Fin F.roots → ℝ), (∀ b, 0 ≤ scale b) ∧
        Fits F scale clock G (lastDepth clock G) := by
  rw [plan_iff_terminal]
  exact exists_congr fun F => exists_congr fun scale =>
    and_congr_right fun hn => (fits_iff_cut hn).symm
section Family
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {i : ℕ}

/-- Only finite forests, root scales and scalar inequalities occur
in the grid-dependent part. In particular no payment matrix is an input. -/
def Feasible (P : Target) (clock : Clock) (G : Grid) :=
  ∃ (F : Forest P) (scale : Fin F.roots → ℝ), (∀ b, 0 ≤ scale b) ∧
    Fits F scale clock G (lastDepth clock G)

/-- Construct all the disintegrations with the same target and schedule. -/
def ofFeasible (P : Target) (clock : Clock) (fit : radius i ≤ traceRadius)
    (grids : ∀ K : ℕ, ∀ᶠ a in nested, Feasible P clock ⟨g,slope,m,o,i,a,K⟩) :
    WilsonConditioner g slope m o i where
  target := P
  clock := clock
  fit := fit
  plans := fun K => (grids K).mono fun _ h => (plan_iff_fits _ _ _).mpr h

theorem family_iff :
    Nonempty (WilsonConditioner g slope m o i) ↔
    radius i ≤ traceRadius ∧ ∃ P : Target, ∃ clock : Clock,
      ∀ K : ℕ, ∀ᶠ a in nested, Feasible P clock ⟨g,slope,m,o,i,a,K⟩ := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.fit,c.target,c.clock,fun K => (c.plans K).mono fun _ h => (plan_iff_fits _ _ _).mp h⟩
  · rintro ⟨fit,P,clock,h⟩
    exact ⟨ofFeasible P clock fit h⟩

/-- The timing estimate is separate from the conditioning equations.
It involves only the proposed schedule and the geometric decay rate.
Cofinality alone does not give the series comparison. -/
def Clock.pays (clock : Clock) :=
  ∀ L : ℕ, 0 < L → ∀ q : ℝ, 0 ≤ q → q < 1 →
    Summable (fun r : ℕ => q^(clock.depth r / L))

theorem series {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
    {S : Row g slope m o hm F} {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    (hg : g.IsSimple) (hs : 0 < slope) (C : Record A W S row base rows)
    (c : WilsonConditioner g slope m o i) (timing : c.clock.pays) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) := by
  obtain ⟨L,q,lp,qn,lt,pay⟩ := c.work_transfer
  have total := timing L lp q qn lt
  apply (WilsonTicks.complete hg hs C c.fit).mp
  refine ⟨∑' r : ℕ, q^(c.clock.depth r / L),fun K => ?_⟩
  apply Eventually.frequently
  filter_upwards [pay K] with a cap
  exact cap.trans (mul_le_mul_of_nonneg_right
    (total.sum_le_tsum _ (fun _ _ => pow_nonneg qn _)) (by positivity))

/-- A certificate for the timing estimate with arbitrary variable
delays. The growth comparison is purely on the clock, independent of
the Wilson readings and of the target alphabet. -/
theorem Clock.pays_of_progress (c : Clock)
    (progress : ∀ L : ℕ, 0 < L → ∃ w : ℕ, 0 < w ∧
      ∀ r : ℕ, (r / w) * L ≤ c.depth r) : c.pays := by
  intro L lp q qn lt
  obtain ⟨w,wp,h⟩ := progress L lp
  let f := fun r : ℕ => q^(r/w)
  have pos (r : ℕ) : 0 ≤ f r := pow_nonneg qn _
  have shift (r : ℕ) : f (r+w) = q*f r := by
    unfold f
    rw [Nat.add_div_right _ wp,pow_succ']
  have price (N : ℕ) : (∑ r ∈ Finset.range N, f r) ≤
      (∑ r ∈ Finset.range w, f r) / (1-q) := by
    have tel := Foundations.Spectral.UnifiedCarrierGap.discrete_collar_identity f w 0 N
    simp only [zero_add,shift,Finset.sum_sub_distrib,← Finset.mul_sum] at tel
    have nn : 0 ≤ ∑ r ∈ Finset.range w, f (N+r) :=
      Finset.sum_nonneg fun _ _ => pos _
    rw [le_div_iff₀ (sub_pos.mpr lt)]
    linarith only [tel,nn]
  refine Summable.of_nonneg_of_le (fun _ => pow_nonneg qn _) (fun r => ?_)
    (summable_of_sum_range_le pos price)
  exact pow_le_pow_of_le_one qn lt.le ((Nat.le_div_iff_mul_le lp).mpr (h r))

theorem Clock.pays_of_strict (c : Clock) (h : StrictMono c.depth) : c.pays := by
  apply c.pays_of_progress
  exact fun L lp => ⟨L,lp,fun r => (Nat.div_mul_le_self r L).trans (h.id_le r)⟩

end Family
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner

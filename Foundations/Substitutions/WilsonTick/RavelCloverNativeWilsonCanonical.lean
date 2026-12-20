import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonNative

/-! # One finite set of Pisot roots for all native grids

The canonical forest lists the full set of realized overlaps. Equal
root copies combine by addition of their masses, with each child
position preserved. Only the root weights can depend on the grid.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
open scoped Classical

variable {P : Target} {F H : Forest P} {clock : Clock} {G : Grid}

namespace Target
variable (P : Target)

abbrev Roots := {o : Overlap P.n // P.sigma.RealOverlap P.beta P.ell o}

theorem rootIndex : ∃ n, Nonempty (P.Roots ≃ Fin n) := by
  let _ : Fintype P.Roots := (realized_finite P.pisot P.irreducible P.lengths).fintype
  exact ⟨_,⟨Fintype.equivFin P.Roots⟩⟩

def enumerate : P.Roots ≃ Fin P.rootIndex.choose := P.rootIndex.choose_spec.some

def canonical : Forest P where
  roots := P.rootIndex.choose
  seed b := (P.enumerate.symm b).val
  realized b := (P.enumerate.symm b).property

def label (F : Forest P) (b : Fin F.roots) : Fin P.canonical.roots :=
  P.enumerate ⟨F.seed b,F.realized b⟩

theorem seed_label (F : Forest P) (b : Fin F.roots) :
    P.canonical.seed (P.label F b) = F.seed b := by
  change (P.enumerate.symm (P.enumerate ⟨F.seed b,F.realized b⟩)).val = _
  rw [Equiv.symm_apply_apply]

end Target

namespace Forest

variable {b : Fin F.roots} {c : Fin H.roots}

theorem row_eq (eq : F.seed b = H.seed c) (d : ℕ) :
    F.row d b = H.row d c := by rw [row,row,eq]

def indices (eq : F.seed b = H.seed c) (d : ℕ) : F.Index d b ≃ H.Index d c :=
  finCongr (congrArg List.length (row_eq eq d))

theorem same_node (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index d b} {k : H.Index d c} (e : j.val = k.val) :
    F.node d b j = H.node d c k := by
  have read := congrArg (fun u => u[j.val]?) (row_eq eq d)
  rw [List.getElem?_eq_getElem j.isLt] at read
  conv_rhs at read => rw [e,List.getElem?_eq_getElem k.isLt]
  exact Option.some.inj read

theorem same_parent (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index (d+1) b} {k : H.Index (d+1) c} (e : j.val = k.val) :
    (F.parent d b j).val = (H.parent d c k).val := by
  let l := F.parent d b j
  let r := indices eq d l
  have same : l.val = r.val := rfl
  obtain ⟨u,atIndex,childRead⟩ := (F.parent_iff d b l j).mpr rfl
  have adj : H.child d c r k := by
    unfold child
    dsimp only
    have pref : (H.row d c).take r.val = (F.row d b).take l.val :=
      congrArg₂ List.take same.symm (row_eq eq d).symm
    rw [← same_node eq d same,pref]
    exact ⟨u,e.symm.trans atIndex,(same_node eq (d+1) e).symm.trans childRead⟩
  rw [(H.parent_iff _ _ _ _).mp adj]
  exact same

theorem same_mark (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index d b} {k : H.Index d c} (e : j.val = k.val) (r : ℕ) :
    F.marked d b j r ↔ H.marked d c k r := by
  induction d with
  | zero => simp only [marked,same_node eq 0 e]
  | succ d ih =>
    rw [marked,marked,same_node eq (d+1) e]
    split
    · exact Iff.rfl
    · exact ih (same_parent eq d e)

theorem same_rank (eq : F.seed b = H.seed c) (clock : Clock) (G : Grid)
    {j : F.Index (lastDepth clock G) b} {k : H.Index (lastDepth clock G) c}
    (e : j.val = k.val) :
    F.firstRank clock G ⟨b,j⟩ = H.firstRank clock G ⟨c,k⟩ := by
  apply Fin.ext
  unfold firstRank
  dsimp only
  apply le_antisymm
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ r, G.horizon ≤ r ∨ H.marked _ c k (clock.depth r) from
      ⟨G.horizon,Or.inl le_rfl⟩)).imp_right (same_mark eq _ e _).mpr
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ r, G.horizon ≤ r ∨ F.marked _ b j (clock.depth r) from
      ⟨G.horizon,Or.inl le_rfl⟩)).imp_right (same_mark eq _ e _).mp

def unitBin (F : Forest P) (clock : Clock) (G : Grid) (b : Fin F.roots)
    (r : Fin (G.horizon+1)) :=
  ∑ j : F.Index (lastDepth clock G) b,
    if F.firstRank clock G ⟨b,j⟩ = r then
      F.length (lastDepth clock G) b j / P.beta^(lastDepth clock G) else 0

theorem unitBin_eq (eq : F.seed b = H.seed c) (clock : Clock) (G : Grid)
    (r : Fin (G.horizon+1)) :
    F.unitBin clock G b r = H.unitBin clock G c r := by
  unfold unitBin
  apply Fintype.sum_equiv (indices eq _)
  intro j
  have h : j.val = (indices eq (lastDepth clock G) j).val := rfl
  rw [same_rank eq clock G h,length,length,same_node eq _ h]

end Forest

theorem histogram_linear (F : Forest P) (scale : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (r : Fin (G.horizon+1)) :
    histogram F scale clock G r = ∑ b, scale b * F.unitBin clock G b r := by
  unfold histogram Allocation.bins
  rw [Finset.sum_filter,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Forest.unitBin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Forest.supply,mul_ite,mul_zero,mul_div_assoc]
  split_ifs <;> rfl

def combine (F : Forest P) (scale : Fin F.roots → ℝ) (c : Fin P.canonical.roots) :=
  ∑ b ∈ Finset.univ.filter (fun b => P.label F b = c), scale b

theorem combined_histogram (F : Forest P) (scale : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) :
    histogram P.canonical (combine F scale) clock G = histogram F scale clock G := by
  funext r
  rw [histogram_linear,histogram_linear]
  have eq := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := P.label F)
    (fun _ _ => Finset.mem_univ _) (fun b => scale b * F.unitBin clock G b r)
  rw [← eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [combine,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← (Finset.mem_filter.mp hb).2,Forest.unitBin_eq (P.seed_label F b)]

theorem canonical_test (P : Target) (clock : Clock) (G : Grid) (fit : radius G.start ≤ traceRadius) :
    Feasible P clock G ↔
      ∃ scale : Fin P.canonical.roots → ℝ, (∀ b, 0 ≤ scale b) ∧
        RankTest P.canonical scale clock G := by
  rw [feasible_iff_rank_test P clock G fit]
  constructor
  · rintro ⟨F,s,nn,test⟩
    refine ⟨combine F s,fun b => Finset.sum_nonneg (fun j _ => nn j),?_⟩
    unfold RankTest
    rw [combined_histogram]
    exact test
  · rintro ⟨s,h⟩
    exact ⟨_,s,h⟩


/-- All terminal inequalities are linear in one coefficient per real
overlap. Duplicating roots in an auxiliary forest cannot help. -/
def NativeWeights (P : Target) (clock : Clock) (G : Grid)
    (s : Fin P.canonical.roots → ℝ) : Prop :=
  (∀ b, 0 ≤ s b) ∧ RankTest P.canonical s clock G

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {i : ℕ}

theorem canonical_family :
    Nonempty (WilsonConditioner g slope m o i) ↔
      radius i ≤ traceRadius ∧ ∃ P : Target, ∃ clock : Clock,
        ∀ K : ℕ, ∀ᶠ a in nested, ∃ s, NativeWeights P clock ⟨g,slope,m,o,i,a,K⟩ s := by
  rw [family_iff]
  constructor
  · rintro ⟨fit,P,clock,all⟩
    exact ⟨fit,P,clock,fun K => (all K).mono fun a h => (canonical_test P clock _ fit).mp h⟩
  · rintro ⟨fit,P,clock,all⟩
    exact ⟨fit,P,clock,fun K => (all K).mono fun a h => (canonical_test P clock _ fit).mpr h⟩

variable {hm : StrictMono m} {F₀ : ℕ → ℝ → ℝ}
    {S : Row g slope m o hm F₀} {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}

/-- The only strict supply comparison is at one fixed rank. All
remaining inequalities are the finite allocation tests. -/
theorem canonical_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (P : Target) (clock : Clock) {r : ℕ} {b : ℝ}
    (bn : 0 ≤ b) (strict : b < radius (i+r))
    (build : ∀ K : ℕ, ∀ᶠ a in nested,
      let G : Grid := ⟨g,slope,m,o,i,a,K⟩
      ∃ s, NativeWeights P clock G s ∧
        (r < K → supplyAfter P P.canonical s clock G r ≤ b*G.denominator)) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  refine native_rank_transfer hg hs C fit P clock bn strict (fun K => ?_)
  filter_upwards [build K] with a h
  obtain ⟨s,⟨nn,test⟩,gap⟩ := h
  exact ⟨P.canonical,s,nn,test,gap⟩

/-- Recurrence supplies the first passage. Conversely, if the allocation
is feasible but the series fails, the time read has an explicit global
ceiling and every sufficiently small compact annulus loses the peaks. -/
theorem conditioned_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (c : WilsonConditioner g slope m o i) :
    (Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d)) ∨
    ((∀ s : ℝ, 0 < s → S.timeRead s ≤
        Real.exp (threshold (i+1)*radius i) * S.timeRead (radius i)) ∧
      UVRead S.timeRead 0 ∧ UV.EmptyAnnuli g slope m o ∧
      ∀ K r : ℕ, r ≤ K → Tendsto (tailRatio g slope m o i K r) nested
        (𝓝 (radius (i+r) - radius (i+K)))) := by
  by_cases start : Starts g slope m o i
  · exact .inl ((one_passage_iff hg hs C c).mp start)
  have none : ¬ UV.Occupied g slope m o :=
    fun bands => start (occupied_starts hg hs C c.fit bands)
  exact .inr ⟨fun _ sp => ceiling_of_no_start C hs c.fit start sp,
    zero_of_no_start C hs c.fit start,(UV.bands_or_escape hg hs hm o).resolve_left none,
    fun _ _ le => no_start_limit hm c.fit start le⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner

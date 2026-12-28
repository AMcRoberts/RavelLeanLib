import Foundations.Substitutions.WilsonTick.RavelCloverNativeATGProjections
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingCarrier
import research.CausalCylinderDisplacement

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon
open UV.Recut UV.Recut.SpectralBalance ReCut Bands.Wordwise
open MeasureTheory _root_.YangMills
open scoped Classical
noncomputable section
variable {ν : History.Law} {i d b t : ℕ}

/-- Rows retain the birth and the present cut. Columns advance the same history. -/
def response (ν : History.Law) (i : ℕ) (u : ℕ × ℕ) (r : ℕ) : ℚ :=
  if u.1 ≤ u.2 ∧ u.1 ∈ exits ν i (u.2+r) then 1 else 0

def Capacity (ν : History.Law) (i d : ℕ) : Prop :=
  ∃ (U : Matrix (ℕ × ℕ) (Fin d) ℚ) (V : Matrix (Fin d) ℕ ℚ),
    ∀ u r, response ν i u r = (U * V) u r

theorem exit_identity (exit : b ∈ exits ν i t) (age : b+d ≤ t) :
    (Matrix.of fun a r : Fin (d+1) => response ν i (b,t-a.val) r.val) = 1 := by
  have uniq (s : ℕ) : b ∈ exits ν i s ↔ s = t := by
    refine ⟨fun h => ?_,fun h => h.symm ▸ exit⟩
    obtain ⟨l,r⟩ := exits_iff.mp h
    obtain ⟨x,y⟩ := exits_iff.mp exit
    exact le_antisymm (le_of_not_gt fun lt => l (carry lt y))
      (le_of_not_gt fun lt => x (carry lt r))
  ext a r
  simp only [Matrix.of_apply,response,uniq,Matrix.one_apply]
  have eq : (b ≤ t-a.val ∧ t-a.val+r.val = t) ↔ a = r := by
    rw [Fin.ext_iff]
    omega
  simp only [eq]

theorem exact_capacity : Capacity ν i d ↔
    ∀ b t, b ∈ exits ν i t → t < b+d := by
  constructor
  · rintro ⟨U,V,read⟩ b t exit
    by_contra! age
    let X := U.submatrix (fun a : Fin (d+1) => (b,t-a.val)) id
    let Y := V.submatrix id (fun a : Fin (d+1) => a.val)
    have ident : X * Y = 1 := by
      rw [← exit_identity exit age]
      ext a r
      exact (read (b,t-a.val) r.val).symm
    have bound := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
    rw [ident,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at bound
    exact (Nat.not_succ_le_self d) bound
  intro all
  refine ⟨Matrix.of fun u j => response ν i u j.val,
    Matrix.of fun j r => if j.val = r then 1 else 0,fun u r => ?_⟩
  rw [Matrix.mul_apply]
  by_cases h : r < d
  · rw [Finset.sum_eq_single (⟨r,h⟩ : Fin d)]
    · simp
    · intro j _ ne
      have n : j.val ≠ r := fun h => ne (Fin.ext h)
      simp [n]
    exact fun h => False.elim (h (Finset.mem_univ _))
  have miss : ¬ (u.1 ≤ u.2 ∧ u.1 ∈ exits ν i (u.2+r)) := by
    rintro ⟨le,e⟩
    exact (all _ _ e).not_ge (Nat.add_le_add le (le_of_not_gt h))
  rw [response,if_neg miss]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  have n : j.val ≠ r := fun eq => h (eq ▸ j.isLt)
  simp [n]


variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

theorem earlier_exit (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {a : ℕ} (le : a ≤ b) (exit : b ∈ exits C.law i t) :
    caught C.law i a (t+1) := by
  obtain ⟨j,_,order,_⟩ := suffix C hs fit t
  have paid := (last_edge C hs fit).mp (exits_iff.mp exit).2
  have lim := Nat.le_succ_of_le paid.1
  exact (last_edge C hs fit).mpr ((order a (le.trans lim)).mp
    (le.trans_lt ((order b lim).mpr paid)))

theorem singular_iff (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Integrable (fun E : ℝ => E) S.spectrum ↔
      ∃ T, ∀ t ≥ T, exits C.law i t = ∅ := by
  rw [← ATG.singular_moment C hs fit]
  constructor
  · rintro ⟨k,z⟩
    obtain ⟨a,_,never⟩ := (ATG.persistent_iff _ _ _).mp z
    have stop : ∀ b, (∃ t, b ∈ exits C.law i t) → b < a := by
      rintro b ⟨t,e⟩
      exact lt_of_not_ge fun le => never (t+1)
        (carry (Nat.le_add_left _ _) (earlier_exit C hs fit le e))
    let first (b : ℕ) := if h : ∃ t, b ∈ exits C.law i t then Nat.find h else 0
    refine ⟨(Finset.range a).sup first + 1,fun t ht => Finset.eq_empty_of_forall_notMem ?_⟩
    intro b e
    have h : ∃ s, b ∈ exits C.law i s := ⟨t,e⟩
    have lt : first b < t := (Finset.le_sup (f := first)
      (Finset.mem_range.mpr (stop b h))).trans_lt ht
    have eh : b ∈ exits C.law i (first b) := by
      unfold first
      rw [dif_pos h]
      exact Nat.find_spec h
    exact (exits_iff.mp e).1 (carry lt (exits_iff.mp eh).2)
  rintro ⟨T,none⟩
  refine ⟨T,(ATG.persistent_iff _ _ _).mpr ⟨T,le_rfl,fun r h => ?_⟩⟩
  obtain ⟨t,⟨_,x,y⟩,_⟩ := owner h
  have e := exits_iff.mpr ⟨x,y⟩
  rw [none t ((last_edge C hs fit).mp y).1] at e
  exact Finset.notMem_empty _ e

theorem classification (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    (∃ d, Capacity C.law i d) ↔
      Integrable (fun E : ℝ => E) S.spectrum ∨
      ∃ d, ∀ b, caught C.law i b (b+d+1) := by
  constructor
  · rintro ⟨d,cap⟩
    refine or_iff_not_imp_left.mpr fun nonsing => ⟨d,fun b => ?_⟩
    have all := (ATG.singular_moment C hs fit).not.mpr nonsing
    have clear : ∀ j, ∃ t, j ∈ exits C.law i t := by
      apply (ATG.clears _ _).mp
      exact fun k => Classical.byContradiction fun h => all ⟨k,fun r =>
        Classical.byContradiction fun ne => h ⟨r,ne⟩⟩
    obtain ⟨t,e⟩ := clear b
    exact carry (Nat.succ_le_succ ((exact_capacity.mp cap b t e).le)) (exits_iff.mp e).2
  rintro (sing|⟨d,all⟩)
  · obtain ⟨T,none⟩ := (singular_iff C hs fit).mp sing
    refine ⟨T,exact_capacity.mpr fun b t e => ?_⟩
    by_contra! le
    rw [none t ((Nat.le_add_left _ _).trans le)] at e
    exact Finset.notMem_empty _ e
  refine ⟨d+1,exact_capacity.mpr fun b t e => ?_⟩
  rw [← Nat.add_assoc]
  exact lt_of_not_ge fun le => (exits_iff.mp e).1 (carry le (all b))


open Filter Topology NativePisotInterface.Singular.Past.Wilson

/-- The two finite-capacity outcomes give actual limits of the same fourth moment. -/
theorem finite_trace (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (cap : ∃ d, Capacity C.law i d) :
    ((∃ T, ∀ t ≥ T, exits C.law i t = ∅) ∧
      Tendsto (diagonal C.law) atTop (𝓝 0) ∧ ∀ c, ¬ S.Calibrated c) ∨
    (Funded C.law ∧ ∃ B : ℝ, 0 < B ∧ Tendsto (diagonal C.law) atTop (𝓝 B) ∧
      ∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / B)) := by
  rcases (classification C hs fit).mp cap with sing | ⟨d,hit⟩
  · have zero := UV.finite_moment_read S.pair.spectral sing
    refine Or.inl ⟨(singular_iff C hs fit).mp sing,
      (diagonal_law C hg hs 0).mpr zero,fun c cal => ?_⟩
    have vanish : UVRead (fun t => c^2 * S.timeRead t) 0 := by
      unfold UVRead at zero ⊢
      have lim := zero.const_mul (c^2)
      rw [mul_zero] at lim
      exact lim.congr fun t => mul_left_comm _ _ _
    have pos : 0 < target g := Wick.amplitude_positive hg
    exact pos.ne (tendsto_nhds_unique vanish cal.2)
  have fund : Funded C.law := by
    refine ⟨i,fit,radius i*((d:ℝ)+1),?_⟩
    rintro _ ⟨K,rfl⟩
    exact pay_of_count C.law i (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (depth_count (depth_iff.mpr hit)) K
  obtain ⟨_,small,_,finite⟩ := original_bound C fund
  obtain ⟨B,h,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral small finite
  have law := (diagonal_law C hg hs B).mpr h
  exact Or.inr ⟨fund,B,lo.trans_le hi,law,record_calibration C hg hs (lo.trans_le hi) law⟩

/-- An unbounded family has identity minors of every size, even after
any prescribed initial segment of the exit times has been discarded. -/
theorem late_blocks (uncapped : ¬ ∃ d, Capacity ν i d) (D T : ℕ) :
    ∃ b t, T ≤ t ∧ b ∈ exits ν i t ∧ b+D ≤ t ∧
      (Matrix.of fun a r : Fin (D+1) => response ν i (b,t-a.val) r.val) = 1 := by
  have h : ¬ ∀ b t, b ∈ exits ν i t → t < b+(D+T) :=
    fun h => uncapped ⟨_,exact_capacity.mpr h⟩
  push Not at h
  obtain ⟨b,t,e,le⟩ := h
  have long : b+D ≤ t := by omega
  exact ⟨b,t,by omega,e,long,exit_identity e long⟩


/-- Just one adjacent pair of depths, tested across the entire family
of starting cuts, determines the capacity of the joint matrix. -/
theorem shared_step : Capacity ν i d ↔
    ∀ k, (ATG.geometry ν i k).capacity (d+1) =
      (ATG.geometry ν i k).capacity d := by
  rw [exact_capacity]
  constructor
  · intro early k
    rw [ATG.capacity_formula,ATG.capacity_formula]
    apply congrArg Matrix.diagonal
    funext j
    have born := (free_iff.mp (show j.val ∈ free ν i k from j.property)).1
    rw [← Nat.add_assoc]
    by_cases h : caught ν i j.val (k+d)
    · rw [if_pos h,if_pos (carry (Nat.le_succ _) h)]
    have no : ¬ caught ν i j.val (k+d+1) := fun e =>
      (early _ _ (exits_iff.mpr ⟨h,e⟩)).not_ge (Nat.add_le_add_right born d)
    rw [if_neg no,if_neg h]
  intro same j s e
  by_contra! le
  obtain ⟨before,after⟩ := exits_iff.mp e
  have sub : s-d+d = s := Nat.sub_add_cancel ((Nat.le_add_left _ _).trans le)
  have mem : j ∈ free ν i (s-d) :=
    free_iff.mpr ⟨Nat.le_sub_of_add_le le,fun h => before (carry (Nat.sub_le _ _) h)⟩
  let a : ↥((ATG.geometry ν i (s-d)).X []) := ⟨j,mem⟩
  have eq := congrArg (fun M => M a a) (same (s-d))
  rw [ATG.capacity_formula,ATG.capacity_formula] at eq
  simp only [Matrix.diagonal_apply_eq,a,← Nat.add_assoc,sub,if_pos after,if_neg before] at eq
  exact one_ne_zero eq

theorem stabilization : Capacity ν i d ↔
    ∀ k r, d ≤ r → (ATG.geometry ν i k).capacity r =
      (ATG.geometry ν i k).capacity d := by
  constructor
  · intro cap k r le
    induction r, le using Nat.le_induction with
    | base => rfl
    | succ r le ih =>
      have next : Capacity ν i r := exact_capacity.mpr fun j s e =>
        (exact_capacity.mp cap j s e).trans_le (Nat.add_le_add_left le j)
      exact (shared_step.mp next k).trans ih
  exact fun h => shared_step.mpr fun k => h k _ (Nat.le_succ _)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.exact_capacity
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.classification
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.finite_trace
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.late_blocks
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.shared_step
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.Horizon.stabilization

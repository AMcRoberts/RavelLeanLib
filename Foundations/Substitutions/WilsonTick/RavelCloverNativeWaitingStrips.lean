import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingTicks

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance

namespace Waiting
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows} {i : ℕ}

namespace WilsonTicks
open Passage
variable {a : ℕ × ℕ} {j k K : ℕ}

/-- A strip is fixed before taking either limit. Its temporal support
is a half-open interval of integer addresses on each original row. -/
def strip (N i b d : ℕ) :=
  Finset.Ico (addr N i (b+d-1)) (addr N i (b+d/2))

theorem inside_strip (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {b d : ℕ} (w : window C.law i b d)
    (endpt : b+d ≤ K) (wide : 4 ≤ d) :
    ∀ᶠ a in nested, ∀ j ∈ Finset.Icc (b+1) (b+d/2),
      strip (m a.2) i b d ⊆ occupied g slope m o i K a j := by
  have no := (free_iff.mp w.2.2).2
  filter_upwards [grid_parent C hs fit b (b+d-2)] with a old j hj
  have early : ¬ Hit g slope m o i a (b+1) (b+d-2) := by
    intro hit
    apply no
    rw [show b+d-1=b+d-2+1 by omega]
    exact old hit
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have unpaid : ¬ Hit g slope m o i a j (b+d-2) :=
    fun hit => early (native_prefix fit lo hit)
  have cap : b+d-1 ≤ stop g slope m o i K a j := by
    have lt := (active_iff (K := K) (by omega : b+d-2 < K)).mp unpaid
    omega
  intro t ht
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp ht
  exact Finset.mem_Ico.mpr ⟨(addr_anti _ _ cap).trans l,r.trans_le (addr_anti _ _ hi)⟩

theorem strips_disjoint (N i : ℕ) {b d c e : ℕ} (le : b+d ≤ c) :
    Disjoint (strip N i b d) (strip N i c e) := by
  apply Finset.disjoint_left.mpr
  intro t h h'
  have cmp := addr_anti N i (show b+d-1 ≤ c+e/2 by omega)
  exact (Finset.mem_Ico.mp h').2.not_ge (cmp.trans (Finset.mem_Ico.mp h).1)

theorem strip_length (C : Record A W S row base rows) {b d : ℕ}
    (w : window C.law i b d) (wide : 4 ≤ d) :
    ∀ᶠ a in nested,
      ((m a.2:ℝ)+2) * width i b d ^ 2 ≤
        96 * ((d/2:ℕ):ℝ) * (strip (m a.2) i b d).card := by
  let u := b+d/2
  let v := b+d-1
  have uv : u < v := by unfold u v; omega
  have gap := sub_pos.mpr (lt_of_le_of_lt
    (radius_anti (show i+u+1 ≤ i+v by omega)) (sub_pos.mp (tick_pos (i+u))))
  have far : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      (S.pair.axial.meshMono.tendsto_atTop.comp nested_mesh))
  filter_upwards [(far.const_mul_atTop gap).eventually_ge_atTop 4] with a big
  let N := m a.2
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have lo : radius (i+u)*D-1 ≤ (addr N i u : ℝ) :=
    (oddScale_bounds (radius_positive _).le N).1
  have hi : (addr N i v:ℝ) ≤ radius (i+v)*D+1 :=
    (oddScale_bounds (radius_positive _).le N).2
  have len : (radius (i+u)-radius (i+v))*D ≤
      2*((strip N i b d).card : ℝ) := by
    change _ ≤ 2*((Finset.Ico (addr N i v) (addr N i u)).card : ℝ)
    rw [Nat.card_Ico,Nat.cast_sub (addr_anti N i uv.le)]
    change 4 ≤ (radius (i+u)-radius (i+v))*D at big
    linarith only [lo,hi,big]
  have cap := w.2.1
  have lower (t : ℕ) (ht : t ≤ v) : radius (i+b)/2 ≤ radius (i+t) := by
    have e : (↑(i+t:ℕ):ℝ)+1 ≤ 2*(↑(i+b:ℕ)+1:ℝ) := by
      unfold v at ht
      exact_mod_cast (show i+t+1 ≤ 2*(i+b+1) by omega)
    unfold radius
    field_simp
    linarith
  have eq : radius (i+u) - radius (i+v) =
      ((v:ℝ)-u)*(radius (i+u)*radius (i+v)) := by
    unfold radius
    push_cast
    field_simp
    ring
  have du : (d:ℝ) ≤ 4*((v:ℝ)-u) := by
    have e : (d:ℝ)+4*u ≤ 4*v := by
      unfold u v
      exact_mod_cast (show d+4*(b+d/2) ≤ 4*(b+d-1) by omega)
    linarith
  have half : (d:ℝ) ≤ 3*↑(d/2:ℕ) := by exact_mod_cast (show d ≤ 3*(d/2) by omega)
  have rp := radius_positive (i+b)
  have small := mul_le_mul (lower u uv.le) (lower v le_rfl) (by positivity) (radius_positive _).le
  have price : (d:ℝ) * radius (i+b)^2 ≤ 16*(radius (i+u)-radius (i+v)) := by
    rw [eq]
    linarith only [mul_le_mul du small (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])]
  change D * width i b d ^ 2 ≤ 96 * ↑(d/2:ℕ) * (strip N i b d).card
  unfold width
  have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price dp.le)
    (Nat.cast_nonneg (α := ℝ) d)
  have q := mul_le_mul_of_nonneg_right len (Nat.cast_nonneg (α := ℝ) d)
  have t := mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α := ℝ) (strip N i b d).card)
  linarith only [p,q,t]

def area (N i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map (fun w => (w.2/2) * (strip N i w.1 w.2).card)).sum

theorem on_one_grid (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (L : List (ℕ × ℕ))
    (inside : ∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 4 ≤ w.2) :
    ∀ᶠ a in nested,
      (∀ w ∈ L, ∀ j ∈ Finset.Icc (w.1+1) (w.1+w.2/2),
        strip (m a.2) i w.1 w.2 ⊆ occupied g slope m o i K a j) ∧
      ((m a.2:ℝ)+2)*bill i L ≤ 96*(area (m a.2) i L : ℝ) := by
  induction L with
  | nil => exact Eventually.of_forall fun a => by simp [bill,area]
  | cons w L ih =>
    obtain ⟨bound,win,wide⟩ := inside w List.mem_cons_self
    filter_upwards [ih (fun z hz => inside z (List.mem_cons_of_mem _ hz)),
      inside_strip C hs fit win bound wide,strip_length C win wide] with a tail atHead len
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact atHead
      exact tail.1 z h
    · change ((m a.2:ℝ)+2)*(width i w.1 w.2 ^ 2 + bill i L) ≤
        96*↑((w.2 / 2)*(strip (m a.2) i w.1 w.2).card + area (m a.2) i L)
      rw [Nat.cast_add,Nat.cast_mul]
      linarith only [len,tail.2]

/-- The lower-count direction of the Pisot strip argument. The list is
fixed before either limit and before the original volume and mesh
indices are instantiated. Every strip has a whole consecutive family
of owners on the same Wilson row. -/
theorem large_strips (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (fail : ¬ BddAbove (Set.range (costAt C.law i)))
    (H B : ℕ) :
    ∃ K : ℕ, ∃ L : List (ℕ × ℕ), Waiting.Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ H ≤ w.2/2) ∧
      (∀ N, L.Pairwise fun w z =>
        Disjoint (strip N i w.1 w.2) (strip N i z.1 z.2)) ∧
      ∀ᶠ a in nested, (∀ w ∈ L, ∀ j ∈ Finset.Icc (w.1+1) (w.1+w.2/2),
        strip (m a.2) i w.1 w.2 ⊆ occupied g slope m o i K a j) ∧
        B*(m a.2+2) < area (m a.2) i L := by
  let M : ℝ := 2*H+4
  have mp : 0 ≤ M := by unfold M; positivity
  have big : ∃ K : ℕ,
      Waiting.potential C.law i 0 + 24*M*Real.sqrt (radius i) + 6*(96*B) <
        costAt C.law i K := by
    by_contra! small
    exact fail ⟨_,by rintro _ ⟨K,rfl⟩; exact small K⟩
  obtain ⟨K,price⟩ := big
  obtain ⟨L,mem,order,cap⟩ := disjoint_payment C fit mp K 0 (Nat.zero_le _)
  have grow : 96*(B:ℝ) < bill i L := by
    have z : costAt C.law i 0 = 0 := by simp [costAt]
    rw [z,sub_zero,Nat.add_zero] at cap
    unfold bill
    linarith only [cap,price,mul_nonneg mp (Real.sqrt_nonneg (radius (i+K)))]
  have size (w) (h : w ∈ L) : 2*H+4 < w.2 := by
    have sq : 1 ≤ Real.sqrt (↑(i+w.1:ℕ)+1:ℝ) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have b := (le_mul_of_one_le_right mp sq).trans_lt (mem w h).2.2.2
    unfold M at b
    exact_mod_cast b
  have inside (w) (h : w ∈ L) : w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 4 ≤ w.2 :=
    ⟨(mem w h).2.1,(mem w h).2.2.1,by have := size w h; omega⟩
  refine ⟨K,L,order,fun w h => ⟨(inside w h).1,by have := size w h; omega⟩,
    fun N => List.Pairwise.imp (fun le => strips_disjoint N i le) order,?_⟩
  filter_upwards [on_one_grid C hs fit L inside] with a row
  refine ⟨row.1,?_⟩
  have strict := mul_lt_mul_of_pos_left grow (by positivity : (0:ℝ) < (m a.2:ℝ)+2)
  have goal : (B:ℝ) * ((m a.2:ℝ)+2) < (area (m a.2) i L:ℝ) := by
    linarith only [row.2,strict]
  exact_mod_cast goal

/-- The strips charge disjoint subsets of the original occurrence
indices. No sum over all possible subsets of a window is taken. -/
theorem area_le_work (L : List (ℕ × ℕ)) (ord : Waiting.Ordered L)
    (within : ∀ w ∈ L, w.1+w.2 ≤ K)
    (cover : ∀ w ∈ L, ∀ j ∈ Finset.Icc (w.1+1) (w.1+w.2/2),
      strip (m a.2) i w.1 w.2 ⊆ occupied g slope m o i K a j) :
    area (m a.2) i L ≤ work g slope m o i K a := by
  let F := steps g slope m o i K a
  have bound (s : ℕ) (low : ∀ w ∈ L, s ≤ w.1) :
      area (m a.2) i L ≤ ∑ j ∈ Finset.Ico s K, F j := by
    induction L generalizing s with
    | nil => simp [area]
    | cons w L ih =>
      obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
      have h := within w List.mem_cons_self
      have l := low w List.mem_cons_self
      have tail := ih rest (fun z hz => within z (List.mem_cons_of_mem _ hz))
        (fun z hz => cover z (List.mem_cons_of_mem _ hz)) (w.1+w.2) before
      let P := Finset.Icc (w.1+1) (w.1+w.2/2)
      let Q := Finset.Ico (w.1+w.2) K
      have first : w.2/2 * (strip (m a.2) i w.1 w.2).card ≤ ∑ j ∈ P, F j := by
        have c : P.card = w.2/2 := by unfold P; rw [Nat.card_Icc]; omega
        rw [← c,← smul_eq_mul,← Finset.sum_const]
        apply Finset.sum_le_sum
        intro j hj
        have e := Finset.card_le_card (cover w List.mem_cons_self j hj)
        rw [occupied,Nat.card_Ico] at e
        exact e
      have sep : Disjoint P Q := by
        apply Finset.disjoint_left.mpr
        intro j p q
        obtain ⟨l₁,l₂⟩ := Finset.mem_Icc.mp p
        have l₃ := (Finset.mem_Ico.mp q).1
        omega
      have sub : P ∪ Q ⊆ Finset.Ico s K := by
        intro j hj
        rw [Finset.mem_Ico]
        rcases Finset.mem_union.mp hj with p|q
        · obtain ⟨l₁,l₂⟩ := Finset.mem_Icc.mp p
          omega
        · obtain ⟨l₁,l₂⟩ := Finset.mem_Ico.mp q
          omega
      have sum := Finset.sum_le_sum_of_subset_of_nonneg (f := F) sub
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_union sep] at sum
      exact (Nat.add_le_add first tail).trans sum
  simpa only [Nat.Ico_zero_eq_range,F,work] using bound 0 (fun _ _ => Nat.zero_le _)

/-- Quantify over strips fixed before both limits. H is arbitrary:
small stacks may be discarded, even when their number is unbounded. -/
def stripBudget (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i H : ℕ) : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, ∀ L : List (ℕ × ℕ), Waiting.Ordered L →
    (∀ w ∈ L, w.1+w.2 ≤ K ∧ H ≤ w.2/2) →
    (∀ N, L.Pairwise fun w z => Disjoint (strip N i w.1 w.2) (strip N i z.1 z.2)) →
    ∃ᶠ a in nested,
      (∀ w ∈ L, ∀ j ∈ Finset.Icc (w.1+1) (w.1+w.2/2),
        strip (m a.2) i w.1 w.2 ⊆ occupied g slope m o i K a j) →
      area (m a.2) i L ≤ B*(m a.2+2)

theorem strip_iff (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    BddAbove (Set.range (costAt C.law i)) ↔ stripBudget g slope m o i H := by
  constructor
  · intro paid
    obtain ⟨B,h⟩ := (transfer C hs fit).mp paid
    obtain ⟨b,big⟩ := exists_nat_gt B
    refine ⟨b,fun K L ord within _ => (h K).mono fun a cap cover => ?_⟩
    have hi := cap.trans (mul_le_mul_of_nonneg_right big.le (by positivity))
    exact (area_le_work L ord (fun w hw => (within w hw).1) cover).trans
      (by exact_mod_cast hi)
  · rintro ⟨B,bound⟩
    by_contra miss
    obtain ⟨K,L,ord,inside,disjoint,all⟩ := large_strips C hs fit miss H B
    obtain ⟨a,small,placed,high⟩ := ((bound K L ord inside disjoint).and_eventually all).exists
    exact high.not_ge (small placed)

theorem strip_payment (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) (H : ℕ) :
    stripBudget g slope m o i H ↔
      Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) :=
  (strip_iff C hs fit H).symm.trans
    ((Transport.adaptive_iff C fit).trans (Transport.adaptive_complete hg hs C fit))


end WilsonTicks
end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

import research.CausalCylinderAxes

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
namespace Branch
open Finset
variable {g : GaugeGroup} {slope : ℝ} {N p k d K r s q : ℕ} {m o : ℕ → ℕ}
local notation "Λ" => ravelLattice g slope N p

def OrderedSplit (v : Letters d) (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (a : ℝ) (q : ℕ) :=
  ∀ x : Sites g slope N p d, Function.Injective x → ∀ σ : Equiv.Perm Axis,
    ∀ i j : Fin d, i ≠ j →
    a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (x i) - permuteSite σ (x j)) : ℝ) →
    ∀ K : ℕ, (nextLevel K:ℝ) < ‖entry g slope v N p x‖ →
    ∃ S : Finset (Fin d), i ∈ S ∧ j ∉ S ∧ KeepsOrder x σ i j S ∧
      masks d * q ≤ (cleanLine v x σ S K).card

theorem ready_all_volumes (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∃ c > (0:ℝ), ∀ p, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      bits N^3 * q ≤ c*((N:ℝ)+2) → OrderedSplit v g slope N p a q := by
  obtain ⟨c,cp,large⟩ := clean_growth k ap
  have mp : 0 < masks (k+1) := Fintype.card_pos
  refine ⟨c / masks (k+1),div_pos cp (Nat.cast_pos.mpr mp),?_⟩
  intro p
  filter_upwards [ordered_cap (p := p) hg hs can ap,large]
    with N cap growth q low x inj σ i j ne gap K hot
  have fail := mt (cap x inj σ i j ne gap K)
    (not_le.mpr (lt_of_le_of_lt (Nat.le_ceil _) hot))
  push Not at fail
  obtain ⟨S,hi,hj,order,big⟩ := fail
  refine ⟨S,hi,hj,order,?_⟩
  have bp : 0 < bits N := Nat.cast_pos.mpr (Nat.clog_pos (by decide) (by omega))
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr mp),mul_assoc,mul_comm (q:ℝ)] at low
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact le_of_mul_le_mul_left (low.trans (growth _ big).le) (pow_pos bp 3)

theorem ordered_ready (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      bits N^3 * q ≤ c*((N:ℝ)+2) → OrderedSplit v g slope N p a q := by
  obtain ⟨c,cp,ready⟩ := ready_all_volumes hg hs can ap
  exact ⟨c,cp,ready p⟩

theorem half_order {n h : ℕ} [NeZero n] (len : n = 2*h)
    (x y z : ZMod n) (xp : x.val < h) (yp : h ≤ y.val) (zp : z.val < h)
    (short : (x-z).val < h) : (x-z).val < (x-y).val := by
  have a := ZMod.val_add_of_lt (a := x-z) (b := z) (by omega)
  rw [sub_add_cancel] at a
  by_cases small : (x-y).val+y.val < n
  · have b := ZMod.val_add_of_lt (a := x-y) (b := y) small
    rw [sub_add_cancel] at b
    omega
  have b := ZMod.val_add_val_of_le (a := x-y) (b := y) (le_of_not_gt small)
  rw [sub_add_cancel] at b
  have hy := y.val_lt
  omega

theorem earlier_stays {x : Sites g slope N p d} {σ : Equiv.Perm Axis} {i j l : Fin d}
    {S : Finset (Fin d)} (order : KeepsOrder x σ i j S) (ne : l ≠ i)
    (le : siteTime (permuteSite σ (x i) - permuteSite σ (x j)) ≤
      siteTime (permuteSite σ (x i) - permuteSite σ (x l)))
    (small : siteTime (permuteSite σ (x i) - permuteSite σ (x l)) < half N p) :
    l ∉ S := by
  intro mem
  obtain ⟨w,hi,hj,hl⟩ := order l mem ne
  let u := fun r => permuteSite σ (x r)+w
  have eq (r) : siteTime (permuteSite σ (x i) - permuteSite σ (x r)) =
      (u i timeAxis - u r timeAxis).val := by
    change _ = siteTime (u i - u r)
    unfold u
    rw [add_sub_add_right_eq_sub]
  rw [eq j,eq l] at le
  rw [eq l] at small
  exact le.not_gt (half_order (n := (Λ).val) (h := half N p)
    (ravel_lattice_even slope N p) _ _ _ hi hj hl small)

variable {v : Letters d} {z : Sites g slope N p d} {a : ℝ} {I : Finset (Fin d)}
  {Z : Finset (Sites g slope N p d)} {σ : Equiv.Perm Axis}

def Short (a : ℝ) (σ : Equiv.Perm Axis) (f : Fin d → ℝ)
    (I : Finset (Fin d)) (z : Sites g slope N p d) : Prop :=
  Set.InjOn f I ∧ ∀ i ∈ I, ∀ j ∈ I, f j < f i →
    siteTime (permuteSite σ (z i) - permuteSite σ (z j)) < half N p ∧
    a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)) : ℝ)

theorem clock_chain {u w y : Site Λ}
    (uw : siteTime (u-w) < half N p) (wy : siteTime (w-y) < half N p) :
    siteTime (u-w) ≤ siteTime (u-y) := by
  have len : (Λ).val = 2*half N p := ravel_lattice_even slope N p
  have low : siteTime (u-w) + siteTime (w-y) < (Λ).val := by omega
  rw [← sub_add_sub_cancel u w y]
  unfold siteTime at low ⊢
  rw [Pi.add_apply,ZMod.val_add_of_lt low]
  exact Nat.le_add_right _ _

theorem peel_step {f : Fin d → ℝ} {P₀ : Sites g slope N p d → Prop}
    (closed : ∀ x, P₀ x → ∀ S u, P₀ (lineSites σ x S u))
    (initial : ∀ x ∈ Z, P₀ x)
    (ready : OrderedSplit v g slope N p a q) (gap : Short a σ f I z)
    (al : Aligned I z Z) (sep : Independent Z) (live : Live v (nextLevel K) Z)
    (size : 1 < I.card) :
    ∃ J ⊆ I, J.card+1 = I.card ∧ ∃ Y : Finset (Sites g slope N p d),
      Aligned J z Y ∧ Independent Y ∧ Live v K Y ∧ (∀ x ∈ Y, P₀ x) ∧ Z.card * q ≤ Y.card := by
  obtain ⟨i,hi,top⟩ := exists_max_image I f (card_pos.mp (by omega))
  let J := I.erase i
  have subJ : J ⊆ I := erase_subset _ _
  have card : J.card+1 = I.card := card_erase_add_one hi
  obtain ⟨j,hj,second⟩ := exists_max_image J f (card_pos.mp (by omega))
  have ji := mem_erase.mp hj
  have before (l) (hl : l ∈ J) : f l < f i :=
    lt_of_le_of_ne (top _ (subJ hl)) (fun eq => (mem_erase.mp hl).1 (gap.1 (subJ hl) hi eq))
  have dist := gap.2 i hi j ji.2 (before j hj)
  have order (l) (hl : l ∈ J) :
      siteTime (permuteSite σ (z i) - permuteSite σ (z j)) ≤
        siteTime (permuteSite σ (z i) - permuteSite σ (z l)) := by
    by_cases eq : l = j
    · rw [eq]
    have lt := lt_of_le_of_ne (second l hl) (fun e => eq (gap.1 (subJ hl) ji.2 e))
    exact clock_chain dist.1 (gap.2 j ji.2 l (subJ hl) lt).1
  let P := fun x : Sites g slope N p d => fun S : Finset (Fin d) =>
    i ∈ S ∧ (∀ l ∈ J, l ∉ S) ∧ masks d * q ≤ (cleanLine v x σ S K).card
  have all (x) (hx : x ∈ Z) : ∃ S, P x S := by
    have e (l) (hl : l ∈ J) := pair_gap σ (al x hx i hi l (subJ hl))
    have enough := dist.2
    rw [← e j hj] at enough
    obtain ⟨S,left,_,kept,many⟩ := ready x (live x hx).1 σ i j ji.1.symm enough K (live x hx).2
    refine ⟨S,left,fun l hl => earlier_stays kept (mem_erase.mp hl).1 ?_ ?_,many⟩
    · rw [e j hj,e l hl]
      exact order l hl
    rw [e l hl]
    exact (gap.2 i hi l (subJ hl) (before l hl)).1
  by_cases empty : Z = ∅
  · subst Z
    exact ⟨J,subJ,card,∅,by simp [Aligned],by simp [Independent],by simp [Live],by simp,by simp⟩
  obtain ⟨S,bound⟩ := common_choice Z P all
  let U := Z.filter fun x => P x S
  have up : U.Nonempty := by
    by_contra! h
    change Z.card ≤ masks d * U.card at bound
    rw [h,card_empty,mul_zero] at bound
    exact empty (card_eq_zero.mp (Nat.eq_zero_of_le_zero bound))
  obtain ⟨x,hx⟩ := up
  obtain ⟨left,right,_⟩ := (mem_filter.mp hx).2
  have sub : U ⊆ Z := filter_subset _ _
  have aligned : Aligned I z U := fun y hy => al y (sub hy)
  have indep : Independent U := fun x hx y hy => sep x (sub hx) y (sub hy)
  obtain ⟨h1,h2,h3,h4⟩ := expand (v := v) (K := K) (σ := σ)
    aligned indep hi ji.2 left (right j hj) subJ
      (fun l hl m hm => iff_of_false (right l hl) (right m hm))
  refine ⟨J,subJ,card,_,h1,h2,h3,?_,?_⟩
  · intro y mem
    obtain ⟨x,hx,occ⟩ := mem_biUnion.mp mem
    obtain ⟨u,_,rfl⟩ := mem_image.mp occ
    exact closed _ (initial x (sub hx)) S u
  rw [h4]
  have charge := sum_le_sum (s := U) (fun y hy => (mem_filter.mp hy).2.2.2)
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm U.card] at charge
  exact (Nat.mul_le_mul_right q bound).trans charge

theorem peel_all {f : Fin d → ℝ} {P₀ : Sites g slope N p d → Prop}
    (closed : ∀ x, P₀ x → ∀ S u, P₀ (lineSites σ x S u))
    (initial : ∀ x ∈ Z, P₀ x)
    (ready : OrderedSplit v g slope N p a q) (r : ℕ) (size : r < I.card)
    (gap : Short a σ f I z) (al : Aligned I z Z) (sep : Independent Z)
    (live : Live v (nextLevel^[r] K) Z) :
    ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧ (∀ x ∈ Y, P₀ x) ∧
      Z.card * q^r ≤ Y.card := by
  induction r generalizing I Z with
  | zero => exact ⟨Z,sep,live,initial,by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at live
    obtain ⟨J,sub,width,U,au,su,lu,initU,many⟩ :=
      peel_step closed initial ready gap al sep live (by omega)
    have g : Short a σ f J z :=
      ⟨gap.1.mono sub,fun i hi j hj => gap.2 i (sub hi) j (sub hj)⟩
    obtain ⟨Y,sy,ly,initY,large⟩ := ih initU (by omega : r < J.card) g au su lu
    refine ⟨Y,sy,ly,initY,?_⟩
    rw [pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ many).trans large

theorem short_expansion {f : Fin d → ℝ} (ready : OrderedSplit v g slope N p a q)
    (size : r < I.card) (short : Short a σ f I z) :
    Expansion v z {σ.symm timeAxis} r q := by
  intro K x same inj hot
  let A := ({σ.symm timeAxis} : Finset Axis)
  have moved : Short a σ f I x := by
    refine ⟨short.1,fun i hi j hj lt => ?_⟩
    have e := short.2 i hi j hj lt
    have eq : (permuteSite σ (x i) - permuteSite σ (x j)) timeAxis =
        (permuteSite σ (z i) - permuteSite σ (z j)) timeAxis :=
      congrArg₂ (· - ·) (same _ (mem_singleton_self _) i) (same _ (mem_singleton_self _) j)
    unfold tickDistance siteTime at e ⊢
    rwa [eq]
  have closed : ∀ y, Matches Aᶜ y x → ∀ S u, Matches Aᶜ (lineSites σ y S u) x := by
    intro y h S u b hb i
    have ne : σ b ≠ timeAxis := fun e => (mem_compl.mp hb)
      (mem_singleton.mpr (σ.eq_symm_apply.mpr e))
    change y i (σ.symm (σ b)) +
      (if i ∈ S then tsite Λ (2*u) else 0) (σ b) = _
    rw [Equiv.symm_apply_apply]
    split <;> simp only [tsite,Pi.single_eq_of_ne ne,Pi.zero_apply,add_zero,h b hb]
  have live : Live v (nextLevel^[r] K) {x} := by
    intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨inj,hot⟩
  obtain ⟨Y,sep,large,keep,count⟩ := peel_all closed
    (show ∀ y ∈ ({x} : Finset _), Matches Aᶜ y x by simp [Matches]; intros; rfl) ready r size
    moved (by simp [Aligned]) (by simp [Independent]) live
  exact ⟨Y,sep,large,keep,by simpa using count⟩

theorem forward_time (x y : Site Λ)
    (lt : (family g slope).place N p y timeAxis < (family g slope).place N p x timeAxis)
    (width : (family g slope).place N p x timeAxis -
      (family g slope).place N p y timeAxis < (p:ℝ)+1) :
    siteTime (x-y) < half N p := by
  let u := (x timeAxis).valMinAbs - (y timeAxis).valMinAbs
  have eq : ((N:ℝ)+2) * ((family g slope).place N p x timeAxis -
      (family g slope).place N p y timeAxis) = (u:ℝ) := by
    simpa only [Int.cast_zero,zero_mul,add_zero,Int.zero_mul,u] using lifted_time x y 0
  have dp : 0 < (N:ℝ)+2 := by positivity
  have up : 0 < (u:ℝ) := eq ▸ mul_pos dp (sub_pos.mpr lt)
  have small : (u:ℝ) < (half N p : ℝ) := by
    rw [← eq,show (half N p:ℝ) = ((N:ℝ)+2)*((p:ℝ)+1) by unfold half; push_cast; ring]
    exact mul_lt_mul_of_pos_left width dp
  have ulo : (0:ℤ) < u := by exact_mod_cast up
  have uhi : u < (half N p:ℤ) := by exact_mod_cast small
  have len : (Λ).val = 2*half N p := ravel_lattice_even slope N p
  have atT : (x-y) timeAxis = (u.toNat : ZMod (Λ).val) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ulo.le]
    unfold u
    rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,Pi.sub_apply]
  rw [siteTime,atT,ZMod.val_natCast_of_lt (by omega)]
  omega

def Narrow (p : ℕ) (x : Points d) (l : Axis) (I : Finset (Fin d)) :=
  Set.InjOn (fun i => x i l) I ∧
    ∀ i ∈ I, ∀ j ∈ I, x i l - x j l < (p:ℝ)+1

theorem narrow_short (l : Axis) {x : Points d}
    (small : Narrow p x l I)
    (near : ∀ i ∈ I, ∀ j ∈ I, x j l < x i l →
      let y := locate (family g slope) N p z
      y j l < y i l ∧ y i l - y j l < (p:ℝ)+1)
    (ok : Preserves x z a) :
    Short a (Equiv.swap timeAxis l) (fun i => x i l) I z := by
  let σ := Equiv.swap timeAxis l
  have eq : σ.symm timeAxis = l := by simp [σ]
  refine ⟨small.1,fun i hi j hj lt => ?_⟩
  have along (i) : (family g slope).place N p (permuteSite σ (z i)) timeAxis =
      locate (family g slope) N p z i l := by
    change (family g slope).mesh N * ((z i (σ.symm timeAxis)).valMinAbs:ℝ) = _
    rw [eq]
    rfl
  obtain ⟨order,width⟩ := near i hi j hj lt
  refine ⟨forward_time _ _ ?_ ?_,?_⟩
  · exact (along j).trans_lt (order.trans_eq (along i).symm)
  · exact (congrArg₂ (· - ·) (along i) (along j)).trans_lt width
  have align : (permuteSite σ (z i) - permuteSite σ (z j)) timeAxis = (z i-z j) l := by
    change z i (σ.symm timeAxis) - z j (σ.symm timeAxis) = _
    rw [eq]
    rfl
  change a * _ ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)):ℝ)
  unfold tickDistance siteTime
  rw [align]
  exact ok _ _ _ lt.ne'

theorem OrderedSplit.relax (ready : OrderedSplit v g slope N p a q) :
    CanSplit v g slope N p a q := by
  intro x inj σ i j ne dist K hot
  obtain ⟨S,hi,hj,_,many⟩ := ready x inj σ i j ne dist K hot
  exact ⟨S,hi,hj,many⟩

theorem OrderedSplit.raise {b : ℝ} (le : a ≤ b) (ready : OrderedSplit v g slope N p a q) :
    OrderedSplit v g slope N p b q := by
  intro x inj σ i j ne dist
  exact ready x inj σ i j ne ((mul_le_mul_of_nonneg_right le (by positivity)).trans dist)

inductive CutPlan (p : ℕ) (x : Points d) : Finset Axis → ℕ → Prop
  | ordinary {A r} (plan : Plan x A r) : CutPlan p x A r
  | ordered {l I r} (small : Narrow p x l I) (size : r < I.card) : CutPlan p x {l} r
  | combine {A B r s} (left : CutPlan p x A r) (right : CutPlan p x B s)
      (disj : Disjoint A B) : CutPlan p x (A ∪ B) (r+s)

def Nearby (p : ℕ) (x y : Points d) :=
  ∀ i j l, x j l < x i l → x i l - x j l < (p:ℝ)+1 →
    y j l < y i l ∧ y i l - y j l < (p:ℝ)+1

theorem near_order (p : ℕ) (x : Points d) : ∀ᶠ y in 𝓝 x, Nearby p x y := by
  simp only [Nearby,eventually_all]
  intro i j l lt width
  have cont : Continuous (fun y : Points d => y i l - y j l) := by fun_prop
  filter_upwards [(cont.tendsto x).eventually (Ioo_mem_nhds (sub_pos.mpr lt) width)]
    with y h
  exact ⟨sub_pos.mp h.1,h.2⟩

theorem realize_cut {x : Points d} {A : Finset Axis}
    (plan : CutPlan p x A r) (ok : Preserves x z a)
    (near : Nearby p x (locate (family g slope) N p z))
    (ready : OrderedSplit v g slope N p a q) :
    Expansion v z A r q := by
  induction plan with
  | ordinary h => exact fun K => realize_plan h ok q K ready.relax
  | @ordered l I r small size =>
    have h := narrow_short l small
      (fun i hi j hj lt => near i j l lt (small.2 i hi j hj)) ok
    have go := short_expansion ready size h
    simpa using go
  | combine _ _ disj left right => exact left.combine right disj

def Levels (t : WilsonFamily.SeparatedTest d) (p r : ℕ) :=
  ∀ x ∈ tsupport t, CutPlan p x univ r

def CanExpand (v : Letters d) (z : Sites g slope N p d) (a : ℝ) (r : ℕ) :=
  ∀ q, OrderedSplit v g slope N p a q → Expansion v z univ r q

theorem common_order {t : WilsonFamily.SeparatedTest d}
    (box : (family g slope).suitable p t) (plan : Levels t p r) (v : Letters d) :
    ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p d,
      locate (family g slope) N p z ∈ tsupport t → CanExpand v z a r := by
  apply t.hasCompactSupport.isCompact.induction_on
    (p := fun U => ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p d,
      locate (family g slope) N p z ∈ U → CanExpand v z a r)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s u sub ⟨a,ap,h⟩
    exact ⟨a,ap,fun N z mem => h N z (sub mem)⟩
  · rintro s u ⟨a,ap,l⟩ ⟨b,bp,h⟩
    refine ⟨min a b,lt_min ap bp,fun N z mem q ready => ?_⟩
    exact mem.elim (fun e => l N z e q (ready.raise (min_le_left _ _)))
      (fun e => h N z e q (ready.raise (min_le_right _ _)))
  intro x hx
  obtain ⟨a,ap,near⟩ := near_width (x := x) (p := p) ((box_iff g slope t p).mp box x hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (near.and (near_order p x)),a,ap,
    fun _ _ h _ ready => realize_cut (plan x hx) (preserves_of_width h.1) h.2 ready⟩
variable {t : WilsonFamily.SeparatedTest (k+1)}

theorem branching_factor (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∃ b > (0:ℝ), ∀ p, ∀ᶠ N : ℕ in atTop, ∃ q : ℕ,
      b*((N:ℝ)+2) ≤ bits N^3 * q ∧ OrderedSplit v g slope N p a q := by
  obtain ⟨c,cp,ready⟩ := ready_all_volumes hg hs can ap
  refine ⟨c/2,half_pos cp,fun p => ?_⟩
  filter_upwards [ready p,bits_small.eventually (gt_mem_nhds (half_pos cp))]
    with N grow small
  let D := (N:ℝ)+2
  let B := bits N ^ 3
  have bp : 0 < B := pow_pos (Nat.cast_pos.mpr (Nat.clog_pos (by decide) (by omega))) _
  have dp : 0 < D := by unfold D; positivity
  let q := ⌈(c/2*D)/B⌉₊
  have low : c/2*D ≤ B*(q:ℝ) := (div_le_iff₀' bp).mp (Nat.le_ceil _)
  have high : B*(q:ℝ) ≤ c*D := by
    have tiny : B < c/2*D := (div_lt_iff₀ dp).mp small
    have up : (q:ℝ) ≤ (c/2*D)/B+1 :=
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (half_pos cp).le dp.le) bp.le)).le
    refine (mul_le_mul_of_nonneg_left up bp.le).trans ?_
    rw [mul_add,mul_div_cancel₀ _ bp.ne',mul_one]
    exact (add_le_add_right tiny.le _).trans_eq (by rw [← add_mul,add_halves])
  exact ⟨q,low,grow q high⟩

theorem local_floor (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∃ b > (0:ℝ), ∀ p, ∀ᶠ N : ℕ in atTop, ∀ r K : ℕ, ∀ z : Sites g slope N p (k+1),
      CanExpand v z a r → Function.Injective z →
      ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      ∃ Y : Finset (Sites g slope N p (k+1)), Independent Y ∧ Live v K Y ∧
        b^r*((N:ℝ)+2)^r ≤ bits N^(3*r) * Y.card := by
  obtain ⟨b,bp,ready⟩ := branching_factor hg hs can ap
  refine ⟨b,bp,fun p => ?_⟩
  filter_upwards [ready p] with N h r K z cap inj hot
  obtain ⟨q,low,grow⟩ := h
  obtain ⟨Y,sep,live,_,many⟩ := cap q grow K z (fun _ _ _ => rfl) inj hot
  refine ⟨Y,sep,live,?_⟩
  rw [← mul_pow,pow_mul]
  refine (pow_le_pow_left₀ (mul_nonneg bp.le (by positivity)) low r).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast many) (by unfold bits; positivity)

theorem ordered_floor (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) (box : (family g slope).suitable p t)
    (plan : Levels t p r) :
    ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      b*((N:ℝ)+2)^r ≤ bits N^(3*r) * (population g slope v K N p).card := by
  obtain ⟨a,ap,capacity⟩ := common_order box plan v
  obtain ⟨b,bp,ready⟩ := local_floor hg hs can ap
  refine ⟨b^r,pow_pos bp _,?_⟩
  filter_upwards [ready p] with N h K z nz hot
  have mem := subset_tsupport _ nz
  have inj : Function.Injective z := by
    intro i j eq
    apply t.tsupport_subset mem
    exact congrArg ((family g slope).place N p) eq
  obtain ⟨Y,sep,live,low⟩ := h r K z (capacity N z mem) inj hot
  exact low.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (population_size hs sep live)) (by unfold bits; positivity))

theorem ordered_sum {x : Points d} (axes : Finset Axis) (levels : Axis → ℕ)
    (per : ∀ l ∈ axes, ∃ I : Finset (Fin d), levels l < I.card ∧ Narrow p x l I)
    (hd : 0 < d) : CutPlan p x axes (∑ l ∈ axes, levels l) := by
  induction axes using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    apply CutPlan.ordinary
    apply Plan.block (I := {⟨0,hd⟩}) (by simp)
    intro i hi j hj ne
    exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  | @insert l E fresh ih =>
    obtain ⟨I,width,small⟩ := per l (mem_insert_self _ _)
    have lplan := CutPlan.ordered small width
    have rest := ih (fun b hb => per b (mem_insert_of_mem hb))
    rw [sum_insert fresh,← singleton_union]
    exact lplan.combine rest (disjoint_singleton_left.mpr fresh)

theorem full_order (clear : ∀ x ∈ tsupport t, ∀ l : Axis, Function.Injective fun i => x i l)
    (span : ∀ x ∈ tsupport t, ∀ l : Axis, ∀ i j, x i l - x j l < (p:ℝ)+1) :
    Levels t p (4*k) := by
  intro x hx
  have plan := ordered_sum (p := p) (x := x) univ (fun _ => k)
    (fun l _ => ⟨univ,by simp,(clear x hx l).injOn,fun i _ j _ => span x hx l i j⟩)
    (Nat.succ_pos _)
  simpa [Axis] using plan

theorem eventual_order (clear : ∀ x ∈ tsupport t, ∀ l : Axis, Function.Injective fun i => x i l) :
    ∀ᶠ p in atTop, Levels t p (4*k) := by
  obtain ⟨P,fit⟩ := roomy_exists t
  filter_upwards [eventually_ge_atTop P] with p le
  apply full_order clear
  intro x hx l i j
  have hi := (abs_le.mp (fit x hx i l)).2
  have hj := (abs_le.mp (fit x hx j l)).1
  have pos : 0 < (P:ℝ)+1 := by positivity
  refine (sub_le_sub hi hj).trans_lt ?_
  rw [sub_neg_eq_add,show ((P:ℝ)+1)/4 + ((P:ℝ)+1)/4 = ((P:ℝ)+1)/2 by ring]
  exact (half_lt_self pos).trans_le (add_le_add_left (Nat.cast_le.mpr le) _)

theorem all_dimensions (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v)
    (clear : ∀ x ∈ tsupport t, ∀ l : Axis, Function.Injective fun i => x i l) :
    ∀ᶠ p in atTop, ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ K : ℕ, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[4*k] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      b*((N:ℝ)+2)^(4*k) ≤ bits N^(3*(4*k)) * (population g slope v K N p).card := by
  filter_upwards [eventual_order clear,box_eventually (Bands.probe t) strictMono_id] with p plan fit
  exact ordered_floor hg hs can ((box_iff g slope t p).mpr fit) plan

def Light (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) (K : ℕ) :=
  ∀ p, (family g slope).suitable p t →
    ∃ r ≤ 4*k, Levels t p r ∧ Rare g slope m v K r p

theorem ordered_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {v : Letters (k+1)} (can : Canonical v)
    (small : Light g slope m v t K) :
    Tight g slope m o v t := by
  let limit := (Finset.range (4*k+1)).sup fun l => nextLevel^[l] K
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ)
      (hi : limit ≤ J) : ∀ᶠ j in atTop, tailMass g slope v t J (m j) p = 0 := by
    obtain ⟨r,le,plan,rare⟩ := small p box
    have boundK : nextLevel^[r] K ≤ J :=
      (Finset.le_sup (f := fun l => nextLevel^[l] K)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans hi
    obtain ⟨b,bp,bound⟩ := ordered_floor hg hs can box plan
    filter_upwards [hm.tendsto_atTop.eventually bound,rare _ (half_pos bp)]
      with j force sparse
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next hot =>
      have vanish : t (locate (family g slope) (m j) p z) = 0 := by
        by_contra nz
        have lower := force K z nz ((Nat.cast_le.mpr boundK).trans_lt hot)
        exact (mul_lt_mul_of_pos_right (half_lt_self bp) (by positivity)).not_ge
          (lower.trans sparse)
      rw [contribution,Recut.testWeights]
      change ‖_ * t (locate (family g slope) (m j) p z) * _‖ = 0
      rw [vanish,mul_zero,zero_mul,norm_zero]
    rfl
  have high := eventually_ge_atTop limit
  constructor
  · exact fun p box ε ep => high.mono fun J hi =>
      (zero p box J hi).mono fun _ h => h.trans_le ep.le
  intro ε ep
  filter_upwards [high] with J hi
  filter_upwards [box_eventually (Bands.probe t) ho] with l box
  exact (zero _ ((box_iff g slope t _).mpr box) J hi).mono fun _ h => h.trans_le ep.le

theorem ordered_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {v : Letters (k+1)} (can : Canonical v)
    (small : Light g slope m v t K) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t :=
  tight_bands (ordered_tight hg hs hm ho can small)

/-- At each threshold a single suitable box witnesses every available
level count. The constant and the recurring meshes may depend on the level. -/
def OrderDemand (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∀ K, ∃ p, (family g slope).suitable p t ∧
    ∀ r ≤ 4*k, Levels t p r → ∃ b > (0:ℝ), ∃ᶠ j in atTop,
      b*((m j:ℝ)+2)^r < bits (m j)^(3*r) * (population g slope v K (m j) p).card

theorem active_order (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {v : Letters (k+1)} (h : Active g slope m o v t) :
    OrderDemand g slope m v t := by
  intro K
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  have bad : ¬ Light g slope m v t K := fun small =>
    miss (ordered_tight hg hs hm ho h.2.1 small)
  unfold Light Rare at bad
  push Not at bad
  exact bad

theorem ordered_control (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (pay : ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
      Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
      TensorDemand g slope m v t → OrderDemand g slope m v t →
      WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) :
    CoreControl g slope m o :=
  axis_control hg hs hm ho (fun k v t h rows dense axes =>
    pay k v t h rows dense axes (active_order hg hs hm ho h))
end Branch

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.ordered_ready
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.earlier_stays
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.peel_step
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.peel_all
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.short_expansion
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.realize_cut
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.ordered_floor
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.all_dimensions
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.ordered_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.active_order
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.ordered_control

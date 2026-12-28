import research.CausalCylinderPeeling

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
namespace Branch
open Finset
variable {g : GaugeGroup} {slope : ℝ} {N p k d K r s q : ℕ} {m o : ℕ → ℕ}

def slices (x : Points d) (l : Axis) : Finset ℝ := univ.image fun i => x i l

def sliceRank (x : Points d) (A : Finset Axis) : ℕ :=
  ∑ l ∈ A, ((slices x l).card - 1)

def fitsAxes (p : ℕ) (x : Points d) :=
  ∀ l : Axis, ∀ i j, x i l - x j l < (p:ℝ)+1

variable {x : Points d} {A : Finset Axis}

theorem slice_index (l : Axis) :
    ∃ I : Finset (Fin d), I.card = (slices x l).card ∧ Set.InjOn (fun i => x i l) I := by
  have rep (v : ↥(slices x l)) : ∃ i : Fin d, x i l = v.val := by
    obtain ⟨i,_,eq⟩ := mem_image.mp v.property
    exact ⟨i,eq⟩
  choose pick hit using rep
  have inj : Function.Injective pick := fun i j e => Subtype.ext
    ((hit i).symm.trans ((congrArg (fun b => x b l) e).trans (hit j)))
  refine ⟨univ.image pick,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe],?_⟩
  intro i hi j hj eq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  exact congrArg pick (Subtype.ext ((hit a).symm.trans (eq.trans (hit b))))

theorem slice_capacity {I : Finset (Fin d)}
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ l ∈ A, x i l ≠ x j l) :
    I.card ≤ ∏ l ∈ A, (slices x l).card := by
  let f := fun i : Fin d => fun l : Axis => fun _ : l ∈ A => x i l
  have inj : Set.InjOn f I := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨l,hl,diff⟩ := sep i hi j hj ne
    exact diff (congrFun (congrFun eq l) hl)
  rw [← card_image_of_injOn inj,← Finset.card_pi (α := fun _ => ℝ) A (slices x)]
  apply card_le_card
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact Finset.mem_pi.mpr fun _ _ => mem_image_of_mem _ (mem_univ i)

theorem power_capacity (x : Points d) (A : Finset Axis) :
    ∏ l ∈ A, (slices x l).card ≤ 2^sliceRank x A := by
  induction A using Finset.induction_on with
  | empty => simp [sliceRank]
  | @insert l A fresh ih =>
    have one (n : ℕ) : n ≤ 2^(n-1) := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => exact Nat.lt_two_pow_self
    rw [prod_insert fresh,sliceRank,sum_insert fresh,pow_add]
    exact Nat.mul_le_mul (one _) ih

theorem basic_max (plan : Plan x A r) : r ≤ sliceRank x A := by
  induction plan with
  | @block A I n width sep =>
    have cap := (slice_capacity sep).trans (power_capacity x A)
    have le := width.trans_le (Nat.mul_le_mul_left 2 cap)
    rw [mul_comm,← pow_succ] at le
    exact Nat.le_of_lt_succ (lt_of_not_ge fun h => le.not_ge (Nat.pow_le_pow_right (by decide) h))
  | combine _ _ disj left right =>
    rw [sliceRank,sum_union disj]
    exact Nat.add_le_add left right

theorem plan_max (plan : CutPlan p x A r) : r ≤ sliceRank x A := by
  induction plan with
  | ordinary base => exact basic_max base
  | @ordered l I r small size =>
    have cap : I.card ≤ (slices x l).card := by
      rw [← card_image_of_injOn small.1]
      exact card_le_card (image_subset_image (subset_univ _))
    rw [sliceRank,sum_singleton]
    exact Nat.le_sub_one_of_lt (size.trans_le cap)
  | combine _ _ disj left right =>
    rw [sliceRank,sum_union disj]
    exact Nat.add_le_add left right

theorem attain (hd : 0 < d) (fit : fitsAxes p x) (A : Finset Axis) :
    CutPlan p x A (sliceRank x A) := by
  apply ordered_sum _ _ _ hd
  intro l _
  obtain ⟨I,card,inj⟩ := slice_index (x := x) l
  have pos : 0 < (slices x l).card :=
    Finset.card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨0,hd⟩ : Fin d))⟩
  exact ⟨I,card.symm ▸ Nat.sub_lt pos Nat.one_pos,inj,fun i _ j _ => fit l i j⟩

#print axioms plan_max
#print axioms attain

theorem lower_plan {m : ℕ} (plan : Plan x A r) (le : m ≤ r) : Plan x A m := by
  induction plan generalizing m with
  | block width sep =>
    exact .block ((Nat.pow_le_pow_right (by decide) le).trans_lt width) sep
  | @combine _ _ i j _ _ disj l h =>
    have eq : min m i + (m-i) = m := by omega
    exact eq ▸ (l (min_le_right m i)).combine (h (show m-i ≤ j by omega)) disj

theorem lower_cut {m : ℕ} (plan : CutPlan p x A r) (le : m ≤ r) : CutPlan p x A m := by
  induction plan generalizing m with
  | ordinary base => exact .ordinary (lower_plan base le)
  | ordered small size => exact .ordered small (le.trans_lt size)
  | @combine _ _ i j _ _ disj l h =>
    have eq : min m i + (m-i) = m := by omega
    exact eq ▸ (l (min_le_right m i)).combine (h (show m-i ≤ j by omega)) disj

theorem exact_plan (hd : 0 < d) (fit : fitsAxes p x) :
    CutPlan p x A r ↔ r ≤ sliceRank x A :=
  ⟨plan_max,lower_cut (attain hd fit A)⟩

theorem four_axes (a b c e : ℕ) :
    256*(a*b*c*e) ≤ (a+b+c+e)^4 := by
  calc
    _ = 16 * ((4*a*b)*(4*c*e)) := by ring
    _ ≤ 16 * ((a+b)^2*(c+e)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (four_mul_le_sq_add _ _) (four_mul_le_sq_add _ _))
    _ = (4*(a+b)*(c+e))^2 := by ring
    _ ≤ ((a+b+(c+e))^2)^2 := Nat.pow_le_pow_left (four_mul_le_sq_add _ _) _
    _ = _ := by ring

theorem grid_bound (x : Points d) (hd : 0 < d) :
    256 * (∏ l, (slices x l).card) ≤ (sliceRank x univ+4)^4 := by
  have eq : sliceRank x univ+4 = ∑ l, (slices x l).card := by
    have f (l : Axis) : (slices x l).card - 1 + 1 = (slices x l).card :=
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨0,hd⟩ : Fin d))⟩)
    have same := Finset.sum_congr (s₁ := univ) rfl (fun l _ => f l)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at same
    exact same
  rw [eq]
  rw [Fin.prod_univ_four,Fin.sum_univ_four]
  exact four_axes _ _ _ _

def sliceAddress (x : Points d) (i : Fin d) : ∀ l, ↥(slices x l) :=
  fun _ => ⟨_,mem_image_of_mem _ (mem_univ i)⟩

theorem address_injective (inj : Function.Injective x.ofLp) :
    Function.Injective (sliceAddress x) := by
  intro i j h
  apply inj
  ext l
  exact congrArg Subtype.val (congrFun h l)

theorem address_count (inj : Function.Injective x.ofLp) :
    d ≤ ∏ l, (slices x l).card := by
  have h := Fintype.card_le_of_injective _ (address_injective inj)
  simpa only [Fintype.card_fin,Fintype.card_pi,Fintype.card_coe] using h

theorem rank_packing (hd : 0 < d) (inj : Function.Injective x.ofLp) :
    256*d ≤ (sliceRank x univ+4)^4 :=
  (Nat.mul_le_mul_left _ (address_count inj)).trans (grid_bound x hd)

/-- As soon as one address is missing the capacity must fit at least
one more insertion. The conclusion retains the actual source indices. -/
theorem saturated_grid (hd : 0 < d) (inj : Function.Injective x.ofLp)
    (full : (sliceRank x univ+4)^4 < 256*(d+1)) :
    Function.Bijective (sliceAddress x) := by
  have bound := (grid_bound x hd).trans_lt full
  have eq : d = ∏ l, (slices x l).card := le_antisymm (address_count inj) (by omega)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨address_injective inj,?_⟩
  simpa only [Fintype.card_fin,Fintype.card_pi,Fintype.card_coe] using eq

theorem one_per_address (hd : 0 < d) (inj : Function.Injective x.ofLp)
    (full : (sliceRank x univ+4)^4 < 256*(d+1)) (choice : Axis → Fin d) :
    ∃! i, ∀ l, x i l = x (choice l) l := by
  let addr := fun l => sliceAddress x (choice l) l
  obtain ⟨i,hit⟩ := (saturated_grid hd inj full).2 addr
  refine ⟨i,fun l => congrArg Subtype.val (congrFun hit l),?_⟩
  intro j hj
  apply address_injective inj
  rw [hit]
  exact funext fun l => Subtype.ext (hj l)

#print axioms one_per_address

theorem rank_top (x : Points (k+1)) : sliceRank x univ ≤ 4*k := by
  have le (l : Axis) : (slices x l).card - 1 ≤ k := by
    have h : (slices x l).card ≤ (univ : Finset (Fin (k+1))).card := card_image_le
    rw [card_univ,Fintype.card_fin] at h
    omega
  have h := sum_le_sum (s := univ) (fun l _ => le l)
  simpa [Axis,sliceRank] using h

theorem roomy_axes {t : WilsonFamily.SeparatedTest d} (fit : Roomy p t)
    (hx : x ∈ tsupport t) : fitsAxes p x := by
  intro l i j
  have hi := (abs_le.mp (fit x hx i l)).2
  have hj := (abs_le.mp (fit x hx j l)).1
  have pos : 0 < (p:ℝ)+1 := by positivity
  refine (sub_le_sub hi hj).trans_lt ?_
  rw [sub_neg_eq_add,show ((p:ℝ)+1)/4 + ((p:ℝ)+1)/4 = ((p:ℝ)+1)/2 by ring]
  exact half_lt_self pos

theorem levels_exact {t : WilsonFamily.SeparatedTest (k+1)} (fit : Roomy p t) :
    Levels t p r ↔ ∀ x ∈ tsupport t, r ≤ sliceRank x univ :=
  forall_congr' fun _ => forall_congr' fun hx =>
    exact_plan (Nat.succ_pos k) (roomy_axes fit hx)

theorem universal_levels {t : WilsonFamily.SeparatedTest (k+1)} (fit : Roomy p t)
    (packed : (r+3)^4 < 256*(k+1)) : Levels t p r := by
  apply (levels_exact fit).mpr
  intro x hx
  have cap := rank_packing (Nat.succ_pos k) (t.tsupport_subset hx)
  exact le_of_not_gt fun h => packed.not_ge (cap.trans
    (Nat.pow_le_pow_left (by omega) _))

#print axioms exact_plan
#print axioms rank_packing
#print axioms universal_levels

theorem wider {y : Points d} {P : ℕ} (le : p ≤ P)
    (box : ∀ i l, y i l ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1))
    (i j : Fin d) (l : Axis) :
    widthAt p i j l y ≤ widthAt P i j l y := by
  have hi (i j : Fin d) : y i l - y j l < 2*((p:ℝ)+1) := by
    rw [two_mul,← sub_neg_eq_add]
    exact sub_lt_sub (box i _).2 (box j _).1
  have gap : |y i l-y j l| < 2*((p:ℝ)+1) :=
    abs_lt.mpr ⟨neg_lt.mp (by rw [neg_sub]; exact hi _ _),hi _ _⟩
  unfold widthAt
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  rw [abs_of_pos (sub_pos.mpr gap)]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr le) _) zero_le_two) le_rfl).trans (le_abs_self _)

variable {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    {F : Filter (ℕ × ℕ)} {u : Points (k+1)}

def recurring (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (F : Filter (ℕ × ℕ)) (x : Points d) (r : ℕ) (b : ℝ) :=
  ∀ U ∈ 𝓝 x, ∀ K : ℕ, ∃ᶠ e : ℕ × ℕ in F,
    ∃ z : Sites g slope e.1 e.2 d, locate (family g slope) e.1 e.2 z ∈ U ∧
    t (locate (family g slope) e.1 e.2 z) ≠ 0 ∧
    ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v e.1 e.2 z‖ ∧
    ∃ Y : Finset (Sites g slope e.1 e.2 d), Independent Y ∧ Live v K Y ∧
      b^r*((e.1:ℝ)+2)^r ≤ bits e.1^(3*r) * Y.card

theorem same_point (hg : g.IsSimple) (hs : 0 < slope) (can : Canonical v)
    (box : (family g slope).suitable p t) (mem : u ∈ tsupport t)
    (persist : PersistentAt g slope v t F u)
    (later : ∀ᶠ e in F, p ≤ e.2 ∧ (p = e.2 ∨ fitsAxes p u))
    (order : ∀ J : ℕ → ℕ → Prop, (∀ p, ∀ᶠ N in atTop, J N p) → ∀ᶠ e in F, J e.1 e.2) :
    ∃ b > (0:ℝ), ∀ r, CutPlan p u univ r → recurring g slope v t F u r b := by
  have fit := (box_iff g slope t p).mp box
  obtain ⟨a,ap,near⟩ := near_width (x := u) (p := p) (fit u mem)
  obtain ⟨b,bp,floor⟩ := local_floor hg hs can ap
  refine ⟨b,bp,?_⟩
  intro r plan U hU K
  have high := no_local_cap persist (inter_mem hU (near.and (near_order p u)))
    (((nextLevel^[r] K:ℕ):ℝ))
  refine (high.and_eventually (later.and (order _ floor))).mono ?_
  rintro ⟨N,P⟩ ⟨⟨z,⟨inside,gap,ord⟩,nz,hot⟩,⟨le,mode⟩,ready⟩
  refine ⟨z,inside,nz,hot,?_⟩
  have test := subset_tsupport _ nz
  have inj : Function.Injective z := by
    intro i j eq
    apply t.tsupport_subset test
    exact congrArg ((family g slope).place N P) eq
  apply ready r K z _ inj hot
  intro q split
  have wide : CutPlan P u univ r := by
    rcases mode with eq|h
    · exact (show p = P from eq) ▸ plan
    exact (exact_plan (Nat.succ_pos k) (p := P) (x := u)
      (fun l i j => (h l i j).trans_le (add_le_add_left (Nat.cast_le.mpr le) _))).mpr (plan_max plan)
  refine realize_cut wide (preserves_of_width ?_) ?_ split
  · intro i j l ne
    exact (gap i j l ne).trans (wider le (fit _ test) i j l)
  intro i j l lt short
  have h : u i l - u j l < (p:ℝ)+1 := by
    rcases mode with eq|room
    · rwa [show p = P from eq]
    exact room l i j
  have step := ord i j l lt h
  exact ⟨step.1,step.2.trans_le (add_le_add_left (Nat.cast_le.mpr le) _)⟩

#print axioms same_point

theorem half_selection (l : Axis)
    (box : ∀ i l, x i l ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)) :
    ∃ I : Finset (Fin d), (slices x l).card ≤ 2*I.card ∧ Narrow p x l I := by
  obtain ⟨J,card,inj⟩ := slice_index (x := x) l
  let f := fun i => x i l < 0
  have sum := Finset.card_filter_add_card_filter_not (s := J) f
  rw [← card]
  by_cases le : (J.filter f).card ≤ (J.filter fun i => ¬ f i).card
  · refine ⟨J.filter fun i => ¬ f i,by omega,
      inj.mono (Finset.filter_subset _ _),?_⟩
    intro i _ j hj
    exact (sub_le_self _ (le_of_not_gt (mem_filter.mp hj).2)).trans_lt (box i l).2
  refine ⟨J.filter f,by omega,inj.mono (Finset.filter_subset _ _),?_⟩
  intro i hi j _
  have neg : x i l < 0 := (mem_filter.mp hi).2
  have h := sub_lt_sub neg (box j l).1
  rwa [zero_sub,neg_neg] at h

theorem half_plan (hd : 0 < d) (inj : Function.Injective x.ofLp)
    (box : ∀ i l, x i l ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)) :
    ∃ r, CutPlan p x univ r ∧ 16*d ≤ (r+4)^4 := by
  choose I many narrow using fun l => half_selection (x := x) l box
  have pos (l : Axis) : 0 < (I l).card := by
    have live : 0 < (slices x l).card :=
      Finset.card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨0,hd⟩ : Fin d))⟩
    have le := many l
    omega
  let r := ∑ l, ((I l).card-1)
  refine ⟨r,ordered_sum _ (fun l => (I l).card-1)
    (fun l _ => ⟨I l,Nat.sub_lt (pos l) one_pos,narrow l⟩) hd,?_⟩
  have total : r + 4 = ∑ l, (I l).card := by
    have sum := Finset.sum_congr (s₁ := univ) rfl
      (fun l _ => Nat.sub_add_cancel (show 1 ≤ (I l).card from pos l))
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at sum
    exact sum
  have h : sliceRank x univ + 4 ≤ 2 * (r+4) := by
    rw [total,Finset.mul_sum,sliceRank]
    have f := Finset.sum_le_sum (s := univ) (fun l _ =>
      show (slices x l).card - 1 + 1 ≤ 2 * (I l).card by
        have := many l
        have := pos l
        omega)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at f
    exact f
  have big := (rank_packing hd inj).trans (Nat.pow_le_pow_left h 4)
  rw [mul_pow] at big
  omega

def PointDemand (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∃ x ∈ tsupport t, Function.Injective x.ofLp ∧
    256*(k+1) ≤ (sliceRank x univ+4)^4 ∧ sliceRank x univ ≤ 4*k ∧
    ((∃ p, (family g slope).suitable p t ∧ PersistentAt g slope v t (fixedOrder m p) x ∧
      (∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i p x) ∧
      (∃ r, CutPlan p x univ r ∧ 16*(k+1) ≤ (r+4)^4) ∧
      ∃ b > (0:ℝ), ∀ r, CutPlan p x univ r → recurring g slope v t (fixedOrder m p) x r b) ∨
    (PersistentAt g slope v t (volumeOrder m o) x ∧
      (∀ P, Roomy P t → ∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i P x) ∧
      ∃ b > (0:ℝ), ∀ r ≤ sliceRank x univ, recurring g slope v t (volumeOrder m o) x r b))

theorem point_of_pin (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v) (h : Pinned g slope m o v t) : PointDemand g slope m o v t := by
  obtain ⟨x,hx,inj,which⟩ := h
  refine ⟨x,hx,inj,rank_packing (Nat.succ_pos k) inj,rank_top x,?_⟩
  rcases which with ⟨p,fit,live,blocked⟩|⟨live,blocked⟩
  · refine Or.inl ⟨p,fit,live,blocked,half_plan (Nat.succ_pos k) inj
      ((box_iff g slope t p).mp fit x hx),?_⟩
    apply same_point hg hs can fit hx live
    · rw [fixedOrder,eventually_map]
      exact Eventually.of_forall fun _ => ⟨le_rfl,Or.inl rfl⟩
    intro J go
    rw [fixedOrder,eventually_map]
    exact hm.tendsto_atTop.eventually (go p)
  obtain ⟨p,room⟩ := roomy_exists t
  have later : ∀ᶠ e in volumeOrder m o, p ≤ e.2 ∧ (p = e.2 ∨ fitsAxes p x) := by
    rw [volumeOrder,eventually_map,eventually_curry_iff]
    filter_upwards [ho.tendsto_atTop.eventually_ge_atTop p] with j hj
    exact Eventually.of_forall fun _ => ⟨hj,Or.inr (roomy_axes room hx)⟩
  have order (J : ℕ → ℕ → Prop) (go : ∀ p, ∀ᶠ N in atTop, J N p) :
      ∀ᶠ e in volumeOrder m o, J e.1 e.2 := by
    rw [volumeOrder,eventually_map,eventually_curry_iff]
    exact Eventually.of_forall fun j => hm.tendsto_atTop.eventually (go (o j))
  obtain ⟨b,bp,all⟩ := same_point hg hs can (roomy_fit g slope room) hx live later order
  exact Or.inr ⟨live,blocked,b,bp,fun r le => all r
    ((exact_plan (Nat.succ_pos k) (roomy_axes room hx)).mpr le)⟩

theorem active_point (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (h : Active g slope m o v t) : PointDemand g slope m o v t :=
  point_of_pin hg hs hm ho h.2.1 h.2.2.2.1

#print axioms half_plan
#print axioms active_point

/-- A threshold may depend on the requested fraction. -/
def thinning (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1))
    (F : Filter (ℕ × ℕ)) (r : ℕ) :=
  ∀ ε > (0:ℝ), ∃ K : ℕ, ∀ᶠ e : ℕ × ℕ in F,
    bits e.1^(3*r) * (population g slope v K e.1 e.2).card ≤ ε*((e.1:ℝ)+2)^r

theorem recurring_obstruction (hs : 0 < slope) {b : ℝ} (bp : 0 < b)
    (h : recurring g slope v t F u r b) : ¬ thinning g slope v F r := by
  intro thin
  obtain ⟨K,cap⟩ := thin _ (half_pos (pow_pos bp r))
  obtain ⟨⟨N,P⟩,⟨_,_,_,_,Y,sep,live,many⟩,small⟩ :=
    ((h Set.univ Filter.univ_mem K).and_eventually cap).exists
  have bound := many.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (population_size hs sep live)) (by unfold bits; positivity))
  exact (mul_lt_mul_of_pos_right (half_lt_self (pow_pos bp r))
    (show 0 < ((N:ℝ)+2)^r by positivity)).not_ge (bound.trans small)

theorem point_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v)
    (fixed : ∀ p, (family g slope).suitable p t → ∀ x ∈ tsupport t,
      (∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i p x) →
      ∃ r, CutPlan p x univ r ∧ thinning g slope v (fixedOrder m p) r)
    (volume : ∀ x ∈ tsupport t,
      (∀ P, Roomy P t → ∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i P x) →
      ∃ r ≤ sliceRank x univ, thinning g slope v (volumeOrder m o) r) :
    Tight g slope m o v t := by
  by_contra bad
  obtain ⟨x,hx,_,_,_,which⟩ := point_of_pin hg hs hm ho can (pin_loss hg hs hm ho bad)
  rcases which with ⟨p,fit,_,block,_,b,bp,hard⟩|⟨_,block,b,bp,hard⟩
  · obtain ⟨r,plan,small⟩ := fixed p fit x hx block
    exact recurring_obstruction hs bp (hard r plan) small
  obtain ⟨r,le,small⟩ := volume x hx block
  exact recurring_obstruction hs bp (hard r le) small

theorem packing_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v)
    (fixed : ∀ p, (family g slope).suitable p t →
      ∃ r, (r+3)^4 < 16*(k+1) ∧ thinning g slope v (fixedOrder m p) r)
    (volume : ∃ r, (r+3)^4 < 256*(k+1) ∧ thinning g slope v (volumeOrder m o) r) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t := by
  apply tight_bands
  apply point_tight hg hs hm ho can
  · intro p fit x hx _
    obtain ⟨r,cap,small⟩ := fixed p fit
    obtain ⟨s,plan,wide⟩ := half_plan (Nat.succ_pos k) (t.tsupport_subset hx)
      ((box_iff g slope t p).mp fit x hx)
    exact ⟨r,lower_cut plan (le_of_not_gt fun h =>
      cap.not_ge (wide.trans (Nat.pow_le_pow_left (by omega) _))),small⟩
  intro x hx _
  obtain ⟨r,cap,small⟩ := volume
  have wide := rank_packing (Nat.succ_pos k) (t.tsupport_subset hx)
  exact ⟨r,le_of_not_gt (fun h => cap.not_ge (wide.trans
    (Nat.pow_le_pow_left (by omega) _))),small⟩

#print axioms point_tight
#print axioms packing_bands
end Branch
end
end NativePisotInterface.Singular.Past.Wilson.Orbit

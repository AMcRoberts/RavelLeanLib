import research.CausalCylinderBranching

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open scoped Classical
noncomputable section
namespace Branch
open Finset
variable {g : GaugeGroup} {slope : ℝ} {N p k d K r s : ℕ} {m o : ℕ → ℕ}
local notation "Λ" => ravelLattice g slope N p

def Matches (A : Finset Axis) (x y : Sites g slope N p d) : Prop :=
  ∀ a ∈ A, ∀ i, x i a = y i a

/-- The expansion can be started from any collision-free placement with
the same coordinates on A, and it changes only coordinates in A. -/
def Capacity (v : Letters d) (z : Sites g slope N p d) (a : ℝ)
    (A : Finset Axis) (r : ℕ) : Prop :=
  ∀ q K, CanSplit v g slope N p a q →
    ∀ x : Sites g slope N p d, Matches A x z → Function.Injective x →
    ((nextLevel^[r] K : ℕ):ℝ) < ‖entry g slope v N p x‖ →
    ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧
      (∀ y ∈ Y, Matches Aᶜ y x) ∧ q^r ≤ Y.card

variable {v : Letters d} {z : Sites g slope N p d} {a : ℝ} {A B : Finset Axis}

theorem Capacity.zero : Capacity v z a A 0 := by
  intro q K _ x _ inj hot
  refine ⟨{x},by simp [Independent],?_,?_,by simp⟩
  · intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨inj,hot⟩
  simp [Matches]; intros; rfl

theorem capacity_of_axes {I : Finset (Fin d)} (size : 2^r < 2*I.card)
    (gap : Directed a I z (fun σ => σ.symm timeAxis ∈ A)) :
    Capacity v z a A r := by
  intro q K ready x same inj hot
  have moved : Directed a I x (fun σ => σ.symm timeAxis ∈ A) := by
    intro i hi j hj ne
    obtain ⟨σ,allowed,e⟩ := gap i hi j hj ne
    refine ⟨σ,allowed,?_⟩
    have eq : (permuteSite σ (x i) - permuteSite σ (x j)) timeAxis =
        (permuteSite σ (z i) - permuteSite σ (z j)) timeAxis :=
      congrArg₂ (· - ·) (same _ allowed i) (same _ allowed j)
    unfold tickDistance siteTime at e ⊢
    rwa [eq]
  have closed : ∀ y, Matches Aᶜ y x → ∀ σ : Equiv.Perm Axis, σ.symm timeAxis ∈ A →
      ∀ S u, Matches Aᶜ (lineSites σ y S u) x := by
    intro y h σ allow S u b hb i
    have ne : σ b ≠ timeAxis := fun e => (mem_compl.mp hb)
      ((σ.eq_symm_apply.mpr e).symm ▸ allow)
    change y i (σ.symm (σ b)) +
      (if i ∈ S then tsite Λ (2*u) else 0) (σ b) = _
    rw [Equiv.symm_apply_apply]
    split <;> simp only [tsite,Pi.single_eq_of_ne ne,Pi.zero_apply,add_zero,h b hb]
  have live : Live v (nextLevel^[r] K) {x} := by
    intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨inj,hot⟩
  obtain ⟨Y,sep,large,keep,count⟩ := directed_iteration closed
    (show ∀ y ∈ ({x} : Finset _), Matches Aᶜ y x by simp [Matches]; intros; rfl) ready r size
    moved (by simp [Aligned]) (by simp [Independent]) live
  exact ⟨Y,sep,large,keep,by simpa using count⟩

def Expansion (v : Letters d) (z : Sites g slope N p d) (A : Finset Axis)
    (r q : ℕ) : Prop :=
  ∀ K, ∀ x : Sites g slope N p d, Matches A x z → Function.Injective x →
    ((nextLevel^[r] K : ℕ):ℝ) < ‖entry g slope v N p x‖ →
    ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧
      (∀ y ∈ Y, Matches Aᶜ y x) ∧ q^r ≤ Y.card

theorem Expansion.combine {q : ℕ}
    (first : Expansion v z A r q) (second : Expansion v z B s q)
    (disj : Disjoint A B) : Expansion v z (A ∪ B) (r+s) q := by
  intro K x same inj hot
  rw [Function.iterate_add_apply] at hot
  obtain ⟨U,sep,large,keep,count⟩ := first (nextLevel^[s] K) x
    (fun l hl => same l (mem_union_left _ hl)) inj hot
  have nextRows (u : ↥U) :
      ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧
        (∀ y ∈ Y, Matches Bᶜ y u.val) ∧ q^s ≤ Y.card := by
    refine second K u.val ?_ (large _ u.property).1 (large _ u.property).2
    intro l hl i
    exact (keep _ u.property l (mem_compl.mpr (fun h => disjoint_left.mp disj h hl)) i).trans
      (same l (mem_union_right _ hl) i)
  choose Y independent alive fixed lower using nextRows
  have parent {u w : ↥U} {y t : Sites g slope N p d} (hy : y ∈ Y u) (ht : t ∈ Y w)
      (b : Site Λ) (eq : ∀ i, y i = t i + b) : u = w := by
    apply Subtype.ext
    apply sep _ u.property _ w.property (fun l => if l ∈ B then 0 else b l)
    intro i
    funext l
    rw [Pi.add_apply]
    by_cases h : l ∈ B
    · have left : l ∈ Aᶜ := mem_compl.mpr (fun h' => disjoint_left.mp disj h' h)
      rw [if_pos h,add_zero,keep _ u.property l left i,keep _ w.property l left i]
    rw [if_neg h,← fixed u _ hy l (mem_compl.mpr h) i,← fixed w _ ht l (mem_compl.mpr h) i,eq]
    rfl
  have pair : (↑(univ : Finset ↥U) : Set ↥U).PairwiseDisjoint Y := by
    intro u _ w _ ne
    exact disjoint_left.mpr fun _ h g => ne (parent h g 0 fun _ => (add_zero _).symm)
  refine ⟨univ.biUnion Y,?_,?_,?_,?_⟩
  · intro y hy t ht b eq
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp ht
    obtain rfl := parent hu hw b eq
    exact independent u _ hu _ hw b eq
  · intro y hy
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    exact alive u _ hu
  · intro y hy l hl i
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    have h := mem_compl.mp hl
    exact (fixed u _ hu l (mem_compl.mpr (fun hb => h (mem_union_right _ hb))) i).trans
      (keep _ u.property l (mem_compl.mpr (fun ha => h (mem_union_left _ ha))) i)
  rw [card_biUnion pair,pow_add]
  have total := sum_le_sum (s := univ) (fun u _ => lower u)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at total
  exact (Nat.mul_le_mul_right _ count).trans total

theorem Capacity.combine (first : Capacity v z a A r) (second : Capacity v z a B s)
    (disj : Disjoint A B) : Capacity v z a (A ∪ B) (r+s) := by
  intro q K ready
  exact Expansion.combine (v := v) (z := z) (r := r) (s := s) (q := q)
    (fun J => first q J ready) (fun J => second q J ready) disj K

theorem Capacity.lower (c : Capacity v z a A r) {b : ℝ} (le : b ≤ a) :
    Capacity v z b A r := by
  intro q K ready
  apply c q K
  intro x inj σ i j ne dist
  exact ready x inj σ i j ne ((mul_le_mul_of_nonneg_right le (by positivity)).trans dist)

/-- Each block admits a split hierarchy on its own coordinates.
Different points of the test support may use different blocks. -/
inductive Plan (x : Points d) : Finset Axis → ℕ → Prop
  | block {E : Finset Axis} {I : Finset (Fin d)} {n : ℕ}
      (width : 2^n < 2*I.card)
      (separates : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ l ∈ E, x i l ≠ x j l) : Plan x E n
  | combine {E F : Finset Axis} {n m : ℕ}
      (left : Plan x E n) (right : Plan x F m)
      (apart : Disjoint E F) : Plan x (E ∪ F) (n+m)

def Preserves (x : Points d) (z : Sites g slope N p d) (a : ℝ) :=
  ∀ i j l, x i l ≠ x j l → a * (2*((N:ℝ)+2)) ≤ (axisTicks (z i-z j) l : ℝ)

theorem realize_plan {x : Points d} (h : Plan x A r) (ok : Preserves x z a) :
    Capacity v z a A r := by
  induction h with
  | block width separates =>
    apply capacity_of_axes width
    intro i hi j hj ne
    obtain ⟨l,mem,diff⟩ := separates i hi j hj ne
    let σ := Equiv.swap timeAxis l
    have eq : σ.symm timeAxis = l := by simp [σ]
    refine ⟨σ,by simpa only [eq] using mem,?_⟩
    have align : (permuteSite σ (z i) - permuteSite σ (z j)) timeAxis = (z i-z j) l := by
      change z i (σ.symm timeAxis) - z j (σ.symm timeAxis) = _
      rw [eq]
      rfl
    unfold tickDistance siteTime
    rw [align]
    exact ok _ _ _ diff
  | combine _ _ disj l r => exact l.combine r disj

def widthAt (p : ℕ) (i j : Fin d) (l : Axis) (x : Points d) :=
  min 1 (min (abs (x i l - x j l)) (abs (2*((p:ℝ)+1) - abs (x i l - x j l))))

theorem near_width {x : Points d}
    (box : ∀ j a, x j a ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)) :
    ∃ a > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ i j l, x i l ≠ x j l → 2*a ≤ widthAt p i j l y := by
  by_cases empty : IsEmpty (Fin d)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ i => isEmptyElim i⟩
  have : Nonempty (Fin d) := not_isEmpty_iff.mp empty
  let U := Fin d × Fin d × Axis
  let w (u : U) := if x u.1 u.2.2 ≠ x u.2.1 u.2.2 then
    widthAt p u.1 u.2.1 u.2.2 x else 1
  have pos (u : U) : 0 < w u := by
    unfold w
    split
    · next ne =>
      let H := (p:ℝ)+1
      have upper (i j : Fin d) : x i u.2.2 - x j u.2.2 < 2*H := by
        rw [two_mul,← sub_neg_eq_add]
        exact sub_lt_sub (box i _).2 (box j _).1
      have gap : |x u.1 u.2.2 - x u.2.1 u.2.2| < 2*H :=
        abs_lt.mpr ⟨neg_lt.mp (by rw [neg_sub]; exact upper _ _),upper _ _⟩
      exact lt_min one_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr ne))
        (abs_pos.mpr (sub_pos.mpr gap).ne'))
    exact one_pos
  obtain ⟨u,_,low⟩ := exists_min_image univ w univ_nonempty
  refine ⟨w u / 2 / 2,half_pos (half_pos (pos _)),?_⟩
  simp only [eventually_all]
  intro i j l ne
  have c : Continuous (widthAt p i j l) := by unfold widthAt; fun_prop
  have le := low (i,j,l) (mem_univ _)
  change w u ≤ if x i l ≠ x j l then widthAt p i j l x else 1 at le
  rw [if_pos ne] at le
  filter_upwards [(c.tendsto x).eventually (lt_mem_nhds ((half_lt_self (pos u)).trans_le le))]
    with y hy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hy.le

theorem preserves_of_width {x : Points d}
    (ok : ∀ i j l, x i l ≠ x j l → 2*a ≤
      widthAt p i j l (locate (family g slope) N p z)) : Preserves x z a := by
  intro i j l ne
  let pair : Fin 2 → Site Λ := ![z j,z i]
  have eq := axis_at_pair (g := g) (slope := slope) (N := N) (p := p) pair l
  have bound : 2*a ≤ stripWidth N (axisTicks (z i-z j) l) := (ok i j l ne).trans_eq eq
  have le := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+2)).mp (bound.trans (min_le_right _ _))
  rw [← mul_assoc,mul_comm a]
  exact le

def Spans (t : WilsonFamily.SeparatedTest d) (r : ℕ) :=
  ∀ x ∈ tsupport t, Plan x univ r

theorem common_axes {t : WilsonFamily.SeparatedTest d}
    (box : (family g slope).suitable p t) (plan : Spans t r) (v : Letters d) :
    ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p d,
      locate (family g slope) N p z ∈ tsupport t → Capacity v z a univ r := by
  apply t.hasCompactSupport.isCompact.induction_on
    (p := fun U => ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p d,
      locate (family g slope) N p z ∈ U → Capacity v z a univ r)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s u sub ⟨a,ap,h⟩
    exact ⟨a,ap,fun N z mem => h N z (sub mem)⟩
  · rintro s u ⟨a,ap,l⟩ ⟨b,bp,h⟩
    refine ⟨min a b,lt_min ap bp,fun N z mem => ?_⟩
    exact mem.elim (fun m => (l N z m).lower (min_le_left _ _))
      (fun m => (h N z m).lower (min_le_right _ _))
  intro x hx
  obtain ⟨a,ap,near⟩ := near_width (x := x) (p := p) ((box_iff g slope t p).mp box x hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds near,a,ap,
    fun _ _ h => realize_plan (plan x hx) (preserves_of_width h)⟩

variable {t : WilsonFamily.SeparatedTest (k+1)}

theorem tensor_floor (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) (box : (family g slope).suitable p t)
    (plan : Spans t r) :
    ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      b*((N:ℝ)+2)^r ≤ bits N^(3*r) * (population g slope v K N p).card := by
  obtain ⟨a,ap,capacity⟩ := common_axes box plan v
  obtain ⟨c,cp,ready⟩ := split_ready (p := p) hg hs can ap
  refine ⟨(c/2)^r,pow_pos (half_pos cp) _,?_⟩
  filter_upwards [ready,bits_small.eventually (gt_mem_nhds (half_pos cp))]
    with N grow small K z nz hot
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
  have mem := subset_tsupport _ nz
  have inj : Function.Injective z := by
    intro i j eq
    apply t.tsupport_subset mem
    exact congrArg ((family g slope).place N p) eq
  obtain ⟨Y,sep,live,_,many⟩ := capacity N z mem q K (grow q high) z
    (fun _ _ _ => rfl) inj hot
  have count := many.trans (population_size hs sep live)
  rw [← mul_pow,pow_mul]
  refine (pow_le_pow_left₀ (mul_nonneg (half_pos cp).le dp.le) low r).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) (pow_nonneg bp.le _)

theorem plan_sum {x : Points d} (axes : Finset Axis) (levels : Axis → ℕ)
    (per : ∀ l ∈ axes, ∃ I : Finset (Fin d), 2^(levels l) < 2*I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → x i l ≠ x j l) (hd : 0 < d) :
    Plan x axes (∑ l ∈ axes, levels l) := by
  induction axes using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    apply Plan.block (I := {⟨0,hd⟩}) (by simp)
    intro i hi j hj ne
    exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  | @insert l E fresh ih =>
    obtain ⟨I,width,sep⟩ := per l (mem_insert_self _ _)
    have lplan : Plan x {l} (levels l) := Plan.block width
      (fun i hi j hj ne => ⟨l,mem_singleton_self _,sep i hi j hj ne⟩)
    have rest := ih (fun b hb => per b (mem_insert_of_mem hb))
    rw [sum_insert fresh,← singleton_union]
    exact lplan.combine rest (disjoint_singleton_left.mpr fresh)

theorem separated_plan (t : WilsonFamily.SeparatedTest (k+1))
    (size : 2^r < 2*(k+1)) : Spans t r := by
  intro x hx
  apply Plan.block (I := univ) (by simpa using size)
  intro i _ j _ ne
  by_contra! all
  apply ne
  apply t.tsupport_subset hx
  ext l
  exact all l (mem_univ _)

theorem full_plan (t : WilsonFamily.SeparatedTest (k+1)) (size : 2^r < 2*(k+1))
    (clear : ∀ x ∈ tsupport t, ∀ l : Axis, Function.Injective fun i => x i l) :
    Spans t (4*r) := by
  intro x hx
  have plan := plan_sum (x := x) univ (fun _ => r)
    (fun l _ => ⟨univ,by simpa using size,fun i _ j _ ne => (clear x hx l).ne ne⟩)
    (Nat.succ_pos _)
  simpa [Axis] using plan

variable {v : Letters (k+1)}

theorem tensor_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v) (plan : Spans t r)
    (small : ∀ p, (family g slope).suitable p t → Rare g slope m v K r p) :
    Tight g slope m o v t := by
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ)
      (hi : nextLevel^[r] K ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope v t J (m j) p = 0 := by
    obtain ⟨b,bp,bound⟩ := tensor_floor hg hs can box plan
    filter_upwards [hm.tendsto_atTop.eventually bound,small p box _ (half_pos bp)]
      with j force sparse
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next hot =>
      have vanish : t (locate (family g slope) (m j) p z) = 0 := by
        by_contra nz
        have lower := force K z nz ((Nat.cast_le.mpr hi).trans_lt hot)
        exact (mul_lt_mul_of_pos_right (half_lt_self bp) (by positivity)).not_ge
          (lower.trans sparse)
      rw [contribution,Recut.testWeights]
      change ‖_ * t (locate (family g slope) (m j) p z) * _‖ = 0
      rw [vanish,mul_zero,zero_mul,norm_zero]
    rfl
  have high := eventually_ge_atTop (nextLevel^[r] K)
  constructor
  · exact fun p box ε ep => high.mono fun J hi =>
      (zero p box J hi).mono fun _ h => h.trans_le ep.le
  intro ε ep
  filter_upwards [high] with J hi
  filter_upwards [box_eventually (Bands.probe t) ho] with l box
  exact (zero _ ((box_iff g slope t _).mpr box) J hi).mono fun _ h => h.trans_le ep.le

theorem tensor_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v) (plan : Spans t r)
    (small : ∀ p, (family g slope).suitable p t → Rare g slope m v K r p) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t :=
  tight_bands (tensor_tight hg hs hm ho can plan small)


def TensorDemand (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∀ K r : ℕ, Spans t r → ∃ p, (family g slope).suitable p t ∧
    ∃ b > (0:ℝ), ∃ᶠ j in atTop, b*((m j:ℝ)+2)^r <
      bits (m j)^(3*r) * (population g slope v K (m j) p).card

theorem active_tensor (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (h : Active g slope m o v t) : TensorDemand g slope m v t := by
  intro K r plan
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  by_contra! all
  exact miss (tensor_tight hg hs hm ho h.2.1 plan (K := K) all)

theorem triple_eight (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters 3} {t : WilsonFamily.SeparatedTest 3}
    (can : Canonical v) (box : (family g slope).suitable p t)
    (clear : ∀ x ∈ tsupport t, ∀ l : Axis, Function.Injective fun i => x i l) :
    ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, ∀ z : Sites g slope N p 3,
      t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[8] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      b*((N:ℝ)+2)^8 ≤ bits N^24 * (population g slope v K N p).card :=
  tensor_floor hg hs can box (full_plan (r := 2) t (by decide) clear)

theorem axis_control (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (pay : ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
      Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
      TensorDemand g slope m v t →
      WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) :
    CoreControl g slope m o :=
  line_control hg hs hm ho (fun k v t h rows dense =>
    pay k v t h rows dense (active_tensor hg hs hm ho h))
end Branch

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.Capacity.combine
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.capacity_of_axes
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.realize_plan
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.common_axes
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.tensor_floor
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.plan_sum
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.separated_plan
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.full_plan
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.tensor_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.active_tensor
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.triple_eight
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.axis_control

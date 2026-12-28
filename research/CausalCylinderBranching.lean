import research.CausalCylinderLogarithmic

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
namespace Branch
variable {g : GaugeGroup} {slope : ℝ} {N p k d K : ℕ} {m o : ℕ → ℕ}
local notation "Λ" => ravelLattice g slope N p

def Apart (a : ℝ) (I : Finset (Fin d)) (z : Sites g slope N p d) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ σ : Equiv.Perm Axis,
    a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)) : ℝ)

theorem uniform_gap {t : WilsonFamily.SeparatedTest (k+1)}
    (box : (family g slope).suitable p t) :
    ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 → Apart a Finset.univ z := by
  have each (u : Fin (k+1) × Fin (k+1)) :
      ∃ a > (0:ℝ), ∀ N, ∀ z : Sites g slope N p (k+1),
        t (locate (family g slope) N p z) ≠ 0 → u.1 ≠ u.2 →
        ∃ σ : Equiv.Perm Axis, a * (2*((N:ℝ)+2)) ≤
          (tickDistance (permuteSite σ (z u.1) - permuteSite σ (z u.2)) : ℝ) := by
    by_cases e : u.1 = u.2
    · exact ⟨1,one_pos,fun _ _ _ ne => (ne e).elim⟩
    obtain ⟨a,ap,ok⟩ := pair_clearance ![u.2,u.1] e box
    exact ⟨a,ap,fun N z live _ => ok N z live⟩
  choose a pos gap using each
  obtain ⟨u,_,low⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨_,pos u,fun N z live i _ j _ ne => ?_⟩
  obtain ⟨σ,h⟩ := gap (i,j) N z live ne
  exact ⟨σ,(mul_le_mul_of_nonneg_right (low (i,j) (Finset.mem_univ _)) (by positivity)).trans h⟩

def Independent (Z : Finset (Sites g slope N p d)) :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ a : Site Λ, (∀ j, x j = y j + a) → x = y

def Common (I : Finset (Fin d)) (Z : Finset (Sites g slope N p d)) :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ i ∈ I, ∀ j ∈ I, x i - x j = y i - y j

theorem line_sub (z : Sites g slope N p d) (σ : Equiv.Perm Axis)
    (S : Finset (Fin d)) (u : ℕ) (i j : Fin d) :
    lineSites σ z S u i - lineSites σ z S u j =
    z i - z j + (permuteSite σ).symm
      ((if i ∈ S then tsite Λ (2*u) else 0) - if j ∈ S then tsite Λ (2*u) else 0) := by
  funext l
  simp only [lineSites,Pi.sub_apply,Pi.add_apply]
  change (z i (σ.symm (σ l)) + _) - (z j (σ.symm (σ l)) + _) =
    z i l - z j l + (_ - _)
  rw [Equiv.symm_apply_apply]
  abel

theorem line_cancel {I : Finset (Fin d)} {Z : Finset (Sites g slope N p d)}
    (common : Common I Z) (sep : Independent Z)
    {x y : Sites g slope N p d} (hx : x ∈ Z) (hy : y ∈ Z)
    {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I)
    {σ : Equiv.Perm Axis} {S : Finset (Fin d)} (left : i ∈ S) (right : j ∉ S)
    {u w : ℕ} (hu : u < half N p) (hw : w < half N p) {a : Site Λ}
    (eq : ∀ l, lineSites σ x S u l = lineSites σ y S w l + a) :
    x = y ∧ u = w := by
  have diff : lineSites σ x S u i - lineSites σ x S u j =
      lineSites σ y S w i - lineSites σ y S w j := by
    rw [eq i,eq j,add_sub_add_right_eq_sub]
  rw [line_sub,line_sub,if_pos left,if_neg right,if_pos left,if_neg right,
    sub_zero,sub_zero,common x hx y hy i hi j hj] at diff
  have same := step_unique hu hw ((permuteSite σ).symm.injective (add_left_cancel diff))
  subst w
  refine ⟨sep x hx y hy a (fun l => ?_),rfl⟩
  have h := eq l
  funext b
  have atb := congrFun h b
  let t := (if l ∈ S then tsite Λ (2*u) else 0) (σ b)
  change x l (σ.symm (σ b)) + t = y l (σ.symm (σ b)) + t + a b at atb
  rw [Equiv.symm_apply_apply,add_right_comm (y l b)] at atb
  exact add_right_cancel atb

open Finset

theorem common_choice {X Y : Type} [Fintype Y] [Nonempty Y]
    (Z : Finset X) (P : X → Y → Prop) [∀ x y, Decidable (P x y)] (ok : ∀ x ∈ Z, ∃ y, P x y) :
    ∃ y, Z.card ≤ Fintype.card Y * (Z.filter fun x => P x y).card := by
  let f := fun y => Z.filter fun x => P x y
  obtain ⟨y,_,mx⟩ := exists_max_image univ (fun y => (f y).card) univ_nonempty
  refine ⟨y,?_⟩
  have cover : Z ⊆ univ.biUnion f := by
    intro x hx
    obtain ⟨a,h⟩ := ok x hx
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul univ f (f y).card mx).trans_eq
    (by rw [card_univ]))

theorem retain (I S : Finset (Fin d)) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ i ∈ J, ∀ j ∈ J, (i ∈ S ↔ j ∈ S) := by
  let A := I.filter (· ∈ S)
  let B := I.filter (· ∉ S)
  have size : A.card + B.card = I.card := card_filter_add_card_filter_not (· ∈ S)
  rcases le_total A.card B.card with le|le
  · refine ⟨B,filter_subset _ _,by omega,fun i hi j hj => ?_⟩
    exact iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2
  refine ⟨A,filter_subset _ _,by omega,fun i hi j hj => ?_⟩
  exact iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2

def Aligned (I : Finset (Fin d)) (z : Sites g slope N p d)
    (Z : Finset (Sites g slope N p d)) :=
  ∀ x ∈ Z, ∀ i ∈ I, ∀ j ∈ I, x i - x j = z i - z j

def Live (v : Letters d) (K : ℕ) (Z : Finset (Sites g slope N p d)) :=
  ∀ z ∈ Z, Function.Injective z ∧ (K:ℝ) < ‖entry g slope v N p z‖

def batch (v : Letters d) (K : ℕ) (σ : Equiv.Perm Axis) (S : Finset (Fin d))
    (x : Sites g slope N p d) :=
  (cleanLine v x σ S K).image (fun u => lineSites σ x S u)

theorem expand {v : Letters d} {z : Sites g slope N p d}
    {I S : Finset (Fin d)} {σ : Equiv.Perm Axis} {Z : Finset (Sites g slope N p d)}
    (al : Aligned I z Z) (sep : Independent Z)
    {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I) (left : i ∈ S) (right : j ∉ S)
    {J : Finset (Fin d)} (sub : J ⊆ I)
    (same : ∀ i ∈ J, ∀ j ∈ J, (i ∈ S ↔ j ∈ S)) :
    let Y := Z.biUnion (batch v K σ S)
    Aligned J z Y ∧ Independent Y ∧ Live v K Y ∧
      Y.card = ∑ x ∈ Z, (cleanLine v x σ S K).card := by
  have com : Common I Z := fun x hx y hy a ha b hb =>
    (al x hx a ha b hb).trans (al y hy a ha b hb).symm
  have ok {x : Sites g slope N p d} {u : ℕ} (h : u ∈ cleanLine v x σ S K) :
      u < half N p ∧ Function.Injective (lineSites σ x S u) ∧
      (K:ℝ) < ‖entry g slope v N p (lineSites σ x S u)‖ := by
    obtain ⟨mem,inj⟩ := mem_filter.mp h
    obtain ⟨up,hot⟩ := mem_filter.mp mem
    exact ⟨mem_range.mp up,inj,hot⟩
  have cancel {x y : Sites g slope N p d} (hx : x ∈ Z) (hy : y ∈ Z) {u w : ℕ}
      (hu : u ∈ cleanLine v x σ S K) (hw : w ∈ cleanLine v y σ S K)
      (e : lineSites σ x S u = lineSites σ y S w) : x = y ∧ u = w :=
    line_cancel com sep hx hy hi hj left right (ok hu).1 (ok hw).1 (a := 0)
      (fun l => (congrFun e l).trans (add_zero _).symm)
  refine ⟨?_,?_,?_,?_⟩
  · intro y mem a ha b hb
    obtain ⟨x,hx,q⟩ := mem_biUnion.mp mem
    obtain ⟨u,_,rfl⟩ := mem_image.mp q
    rw [line_sub,if_congr (same a ha b hb) rfl rfl,sub_self,al x hx a (sub ha) b (sub hb)]
    exact add_zero _
  · intro a ha b hb r e
    obtain ⟨x,hx,q⟩ := mem_biUnion.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp q
    obtain ⟨y,hy,p⟩ := mem_biUnion.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp p
    obtain ⟨rfl,rfl⟩ := line_cancel com sep hx hy hi hj left right (ok hu).1 (ok hw).1 e
    rfl
  · intro a ha
    obtain ⟨x,_,q⟩ := mem_biUnion.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp q
    exact (ok hu).2
  · have disj : (↑Z : Set (Sites g slope N p d)).PairwiseDisjoint (batch v K σ S) := by
      intro x hx y hy ne
      apply disjoint_left.mpr
      intro a ax ay
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ax
      obtain ⟨w,hw,eq⟩ := mem_image.mp ay
      exact ne (cancel hx hy hu hw eq.symm).1
    rw [card_biUnion disj]
    exact sum_congr rfl fun x hx => card_image_of_injOn fun _ hu _ hw e =>
      (cancel hx hx hu hw e).2

def masks (d : ℕ) := Fintype.card (Finset (Fin d))

def nextLevel (K : ℕ) := ⌈MeshInterpolation.ceiling K⌉₊

def CanSplit (v : Letters d) (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (a : ℝ) (q : ℕ) :=
  ∀ x : Sites g slope N p d, Function.Injective x → ∀ σ : Equiv.Perm Axis,
    ∀ i j : Fin d, i ≠ j →
    a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (x i) - permuteSite σ (x j)) : ℝ) →
    ∀ K : ℕ, (nextLevel K:ℝ) < ‖entry g slope v N p x‖ →
    ∃ S : Finset (Fin d), i ∈ S ∧ j ∉ S ∧ masks d * q ≤ (cleanLine v x σ S K).card

theorem split_ready (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      bits N^3 * q ≤ c*((N:ℝ)+2) → CanSplit v g slope N p a q := by
  obtain ⟨c,cp,large⟩ := clean_growth k ap
  have mp : 0 < masks (k+1) := Fintype.card_pos
  refine ⟨c / masks (k+1),div_pos cp (Nat.cast_pos.mpr mp),?_⟩
  filter_upwards [directed_cap (p := p) hg hs can ap,large]
    with N cap growth q low x inj σ i j ne gap K hot
  have fail := mt (cap x inj σ i j ne gap K)
    (not_le.mpr (lt_of_le_of_lt (Nat.le_ceil _) hot))
  push Not at fail
  obtain ⟨S,hi,hj,big⟩ := fail
  refine ⟨S,hi,hj,?_⟩
  have bp : 0 < bits N := Nat.cast_pos.mpr (Nat.clog_pos (by decide) (by omega))
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr mp),mul_assoc,mul_comm (q:ℝ)] at low
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact le_of_mul_le_mul_left (low.trans (growth _ big).le) (pow_pos bp 3)

theorem pair_gap {x z : Sites g slope N p d} (σ : Equiv.Perm Axis) {i j : Fin d}
    (eq : x i - x j = z i - z j) :
    permuteSite σ (x i) - permuteSite σ (x j) =
      permuteSite σ (z i) - permuteSite σ (z j) := by
  exact congrArg (permuteSite σ) eq

def Directed (a : ℝ) (I : Finset (Fin d)) (z : Sites g slope N p d)
    (allowed : Equiv.Perm Axis → Prop) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ σ : Equiv.Perm Axis, allowed σ ∧
    a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)) : ℝ)

theorem directed_step {v : Letters d} {z : Sites g slope N p d}
    {I : Finset (Fin d)} {Z : Finset (Sites g slope N p d)}
    {a : ℝ} {q : ℕ}
    {allowed : Equiv.Perm Axis → Prop} {P₀ : Sites g slope N p d → Prop}
    (closed : ∀ x, P₀ x → ∀ σ, allowed σ → ∀ S u, P₀ (lineSites σ x S u))
    (initial : ∀ x ∈ Z, P₀ x)
    (ready : CanSplit v g slope N p a q) (gap : Directed a I z allowed)
    (al : Aligned I z Z) (sep : Independent Z) (live : Live v (nextLevel K) Z)
    (size : 1 < I.card) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∃ Y : Finset (Sites g slope N p d),
      Aligned J z Y ∧ Independent Y ∧ Live v K Y ∧ (∀ x ∈ Y, P₀ x) ∧ Z.card * q ≤ Y.card := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp size
  obtain ⟨σ,allow,dist⟩ := gap i hi j hj ne
  let P := fun x : Sites g slope N p d => fun S : Finset (Fin d) =>
    i ∈ S ∧ j ∉ S ∧ masks d * q ≤ (cleanLine v x σ S K).card
  have all (x) (hx : x ∈ Z) : ∃ S, P x S := by
    apply ready x (live x hx).1 σ i j ne _ K (live x hx).2
    rw [pair_gap σ (al x hx i hi j hj)]
    exact dist
  by_cases empty : Z = ∅
  · subst Z
    exact ⟨I,Subset.rfl,by omega,∅,by simp [Aligned],by simp [Independent],by simp [Live],by simp,by simp⟩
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
  obtain ⟨J,subJ,width,same⟩ := retain I S
  obtain ⟨h1,h2,h3,h4⟩ := expand (v := v) (K := K) (σ := σ)
    aligned indep hi hj left right subJ same
  refine ⟨J,subJ,width,_,h1,h2,h3,?_,?_⟩
  · intro y mem
    obtain ⟨x,hx,occ⟩ := mem_biUnion.mp mem
    obtain ⟨u,_,rfl⟩ := mem_image.mp occ
    exact closed _ (initial x (sub hx)) σ allow S u
  rw [h4]
  have charge := sum_le_sum (s := U) (fun y hy => (mem_filter.mp hy).2.2.2)
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm U.card] at charge
  exact (Nat.mul_le_mul_right q bound).trans charge

theorem directed_iteration {v : Letters d} {z : Sites g slope N p d}
    {I : Finset (Fin d)} {Z : Finset (Sites g slope N p d)}
    {a : ℝ} {q : ℕ}
    {allowed : Equiv.Perm Axis → Prop} {P₀ : Sites g slope N p d → Prop}
    (closed : ∀ x, P₀ x → ∀ σ, allowed σ → ∀ S u, P₀ (lineSites σ x S u))
    (initial : ∀ x ∈ Z, P₀ x)
    (ready : CanSplit v g slope N p a q) (r : ℕ) (size : 2^r < 2*I.card)
    (gap : Directed a I z allowed) (al : Aligned I z Z) (sep : Independent Z)
    (live : Live v (nextLevel^[r] K) Z) :
    ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧ (∀ x ∈ Y, P₀ x) ∧
      Z.card * q^r ≤ Y.card := by
  induction r generalizing I Z with
  | zero => exact ⟨Z,sep,live,initial,by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at live
    rw [pow_succ] at size
    have pos : 0 < 2^r := by positivity
    obtain ⟨J,sub,width,U,au,su,lu,initU,many⟩ :=
      directed_step closed initial ready gap al sep live (by omega)
    have g : Directed a J z allowed := fun i hi j hj => gap i (sub hi) j (sub hj)
    obtain ⟨Y,sy,ly,initY,large⟩ := ih initU (by omega : 2^r < 2*J.card) g au su lu
    refine ⟨Y,sy,ly,initY,?_⟩
    rw [pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ many).trans large

theorem branch_step {v : Letters d} {z : Sites g slope N p d}
    {I : Finset (Fin d)} {Z : Finset (Sites g slope N p d)}
    {a : ℝ} {q : ℕ}
    (ready : CanSplit v g slope N p a q) (gap : Apart a I z)
    (al : Aligned I z Z) (sep : Independent Z) (live : Live v (nextLevel K) Z)
    (size : 1 < I.card) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∃ Y : Finset (Sites g slope N p d),
      Aligned J z Y ∧ Independent Y ∧ Live v K Y ∧ Z.card * q ≤ Y.card := by
  have directed : Directed a I z (fun _ => True) := by
    intro i hi j hj ne
    obtain ⟨σ,h⟩ := gap i hi j hj ne
    exact ⟨σ,trivial,h⟩
  obtain ⟨J,s,w,Y,h1,h2,h3,_,h4⟩ := directed_step (P₀ := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) ready directed al sep live size
  exact ⟨J,s,w,Y,h1,h2,h3,h4⟩

theorem iterate_split {v : Letters d} {z : Sites g slope N p d}
    {I : Finset (Fin d)} {Z : Finset (Sites g slope N p d)}
    {a : ℝ} {q : ℕ}
    (ready : CanSplit v g slope N p a q) (r : ℕ) (size : 2^r < 2*I.card)
    (gap : Apart a I z) (al : Aligned I z Z) (sep : Independent Z)
    (live : Live v (nextLevel^[r] K) Z) :
    ∃ Y : Finset (Sites g slope N p d), Independent Y ∧ Live v K Y ∧
      Z.card * q^r ≤ Y.card := by
  have directed : Directed a I z (fun _ => True) := by
    intro i hi j hj ne
    obtain ⟨σ,h⟩ := gap i hi j hj ne
    exact ⟨σ,trivial,h⟩
  obtain ⟨Y,h1,h2,_,h3⟩ := directed_iteration (P₀ := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) ready r size directed al sep live
  exact ⟨Y,h1,h2,h3⟩

def population (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1)) (K N p : ℕ) :=
  (Finset.univ : Finset (Sites g slope N p k)).filter fun u =>
    Function.Injective (traceOffsets u) ∧
      (K:ℝ) < ‖entry g slope v N p (traceOffsets u)‖

theorem population_size (hs : 0 < slope) {v : Letters (k+1)}
    {Y : Finset (Sites g slope N p (k+1))}
    (sep : Independent Y) (live : Live v K Y) :
    Y.card ≤ (population g slope v K N p).card := by
  let f := fun x : Sites g slope N p (k+1) => ((tracePlacement Λ k).symm x).1
  have rel (x : Sites g slope N p (k+1)) :
      (fun j => traceOffsets (f x) j + x 0) = x :=
    (tracePlacement Λ k).apply_symm_apply x
  have fi : Set.InjOn f ↑Y := by
    intro x hx y hy eq
    apply sep x hx y hy (x 0 - y 0)
    intro j
    have a : traceOffsets (f x) j + x 0 = x j := congrFun (rel x) j
    have b : traceOffsets (f y) j + y 0 = y j := congrFun (rel y) j
    rw [eq] at a
    exact a.symm.trans (by rw [← b]; abel)
  have sub : Y.image f ⊆ population g slope v K N p := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨inj,hot⟩ := live x hx
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i j same
      apply inj
      exact (congrFun (rel x) i).symm.trans
        ((congrArg (· + x 0) same).trans (congrFun (rel x) j))
    have move : entry g slope v N p (fun j => traceOffsets (f x) j + x 0) =
        entry g slope v N p (traceOffsets (f x)) :=
      moment_translate hs N p (basis ∘ v) _ _
    rw [rel x] at move
    exact move ▸ hot
  exact (card_image_of_injOn fi).symm.trans_le (card_le_card sub)

theorem multiple_directions (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v)
    {t : WilsonFamily.SeparatedTest (k+1)} (box : (family g slope).suitable p t) :
    ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ r q K : ℕ, 2^r < 2*(k+1) →
      bits N^3 * q ≤ c*((N:ℝ)+2) →
      ∀ z : Sites g slope N p (k+1), t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      q^r ≤ (population g slope v K N p).card := by
  obtain ⟨a,ap,gap⟩ := uniform_gap box
  obtain ⟨c,cp,ok⟩ := split_ready (p := p) hg hs can ap
  refine ⟨c,cp,?_⟩
  filter_upwards [ok] with N ready r q K size width z nz hot
  have inj : Function.Injective z := by
    intro i j eq
    apply t.tsupport_subset (subset_tsupport _ nz)
    exact congrArg ((family g slope).place N p) eq
  have start : Live v (nextLevel^[r] K) {z} := by
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨inj,hot⟩
  have al : Aligned univ z {z} := by simp [Aligned]
  have sep : Independent {z} := by simp [Independent]
  obtain ⟨Y,sy,ly,large⟩ := iterate_split (ready q width) r (by simpa using size)
    (gap _ _ nz) al sep start
  rw [card_singleton,one_mul] at large
  exact large.trans (population_size hs sy ly)

variable {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)} {r : ℕ}

theorem volume_floor (hg : g.IsSimple) (hs : 0 < slope)
    (can : Canonical v) (box : (family g slope).suitable p t)
    (size : 2^r < 2*(k+1)) :
    ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 →
      ((nextLevel^[r] K:ℕ):ℝ) < ‖entry g slope v N p z‖ →
      b*((N:ℝ)+2)^r ≤ bits N^(3*r) * (population g slope v K N p).card := by
  obtain ⟨c,cp,ready⟩ := multiple_directions hg hs can box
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
  have count := grow r q K size high z nz hot
  rw [← mul_pow,pow_mul]
  refine (pow_le_pow_left₀ (mul_nonneg (half_pos cp).le dp.le) low r).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) (pow_nonneg bp.le _)

def Rare (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (v : Letters (k+1)) (K r p : ℕ) :=
  ∀ b > (0:ℝ), ∀ᶠ j in atTop,
    bits (m j)^(3*r) * (population g slope v K (m j) p).card ≤ b*((m j:ℝ)+2)^r

theorem volume_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v) (size : 2^r < 2*(k+1))
    (small : ∀ p, (family g slope).suitable p t → Rare g slope m v K r p) :
    Tight g slope m o v t := by
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ)
      (hi : nextLevel^[r] K ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope v t J (m j) p = 0 := by
    obtain ⟨b,bp,bound⟩ := volume_floor hg hs can box size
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

theorem volume_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (can : Canonical v) (size : 2^r < 2*(k+1))
    (small : ∀ p, (family g slope).suitable p t → Rare g slope m v K r p) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t :=
  tight_bands (volume_tight hg hs hm ho can size small)

def Occupied (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∀ K r : ℕ, 2^r < 2*(k+1) → ∃ p, (family g slope).suitable p t ∧
    ∃ b > (0:ℝ), ∃ᶠ j in atTop, b*((m j:ℝ)+2)^r <
      bits (m j)^(3*r) * (population g slope v K (m j) p).card

theorem active_volume (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (h : Active g slope m o v t) : Occupied g slope m v t := by
  intro K r size
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  by_contra! all
  exact miss (volume_tight hg hs hm ho h.2.1 size (K := K) all)

theorem branch_control (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (pay : ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
      Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
      Occupied g slope m v t →
      WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) :
    CoreControl g slope m o :=
  line_control hg hs hm ho (fun k v t h rows dense =>
    pay k v t h rows dense (active_volume hg hs hm ho h))
end Branch

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.uniform_gap
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.line_cancel
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.expand
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.split_ready
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.branch_step
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.iterate_split
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.population_size
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.multiple_directions
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.volume_floor
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.volume_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.active_volume
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.Branch.branch_control

import research.CausalCylinderIsolated
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordMass

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half cost unitCost)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k b : ℕ}
local notation "L" => ravelLattice g slope N p

def singletonAt {l : ℕ+} (y : Site l) : Fin 1 → Site l := fun _ => y

theorem single_word (y : Site L) :
    word g slope N p (singletonAt y) = realRead g slope N p none y := by
  funext U
  rw [word,Fin.prod_univ_one,realRead,if_pos rfl]
  rfl

theorem single_move (x : Sites g slope N p 1) (j : ℕ) :
    movingHalf g slope N p x j = realRead g slope N p none (CloverNative.advance x j 0) := by
  have eq : CloverNative.advance x j = singletonAt (CloverNative.advance x j 0) :=
    funext fun i => congrArg (CloverNative.advance x j) (Subsingleton.elim i 0)
  have zero : CloverNative.moment g slope N p (CloverNative.advance x j) = 0 :=
    centered_one g slope N p none _ (Or.inl rfl)
  funext U
  rw [movingHalf,centeredHalf,zero,Complex.zero_re,sub_zero]
  exact congrFun ((congrArg (word g slope N p) eq).trans (single_word _)) U

def origin (y : Site L) (b : ℕ) := retreat (singletonAt y) (2*b)

/-- One common reflected anchor can move for b steps. Its shifted
diagonal stays at least half as far from the two reflection planes. -/
theorem anchor_room (y : Site L) (bp : 1 ≤ b)
    (iy : Interior (half N p) y)
    (space : 12*b ≤ tickDistance (y-reflSite y)) :
    Room g slope N p (origin y b) (4*b) ∧
    ∀ j ≤ 4*b, let z := CloverNative.advance (origin y b) j 0;
                Interior (half N p) z ∧
                tickDistance (y-reflSite y) ≤ 2*tickDistance (z-reflSite z) := by
  have len : (L).val = 2*half N p := ravel_lattice_even slope N p
  rw [mirror_ticks len y iy] at space ⊢
  obtain ⟨near,far⟩ := le_min_iff.mp space
  have pad : Padded g slope N p (2*b) (singletonAt y) := by
    intro i
    change 2*b+1 ≤ siteTime y ∧ siteTime y + 2*b + 2 ≤ half N p
    omega
  have room : Room g slope N p (origin y b) (4*b) := by
    rw [show 4*b = 2*(2*b) by omega]
    exact pad.room
  refine ⟨room,fun j le => ?_⟩
  let z := CloverNative.advance (origin y b) j 0
  have iz : Interior (half N p) z := room.fits le 0
  refine ⟨iz,?_⟩
  change _ ≤ 2*tickDistance (z-reflSite z)
  rw [mirror_ticks len z iz]
  have h : siteTime z = siteTime y - 2*b + j := by
    have ht : 2*b ≤ (y timeAxis).val := by change 2*b ≤ siteTime y; omega
    have small : (y timeAxis).val - 2*b + j < (L).val := by
      change siteTime y - 2*b + j < (L).val
      omega
    change ((y timeAxis - (Pi.single timeAxis ((2*b : ℕ) : ZMod (L).val) : Site L) timeAxis +
      (Pi.single timeAxis (j : ZMod (L).val) : Site L) timeAxis) : ZMod (L).val).val = _
    rw [Pi.single_eq_same,Pi.single_eq_same,← ZMod.natCast_zmod_val (y timeAxis),
      ← Nat.cast_sub ht,← Nat.cast_add,ZMod.val_natCast_of_lt small]
    rfl
  omega


def sweep (x : Sites g slope N p k) (y : Site L) (b j : ℕ) :=
  pairing g slope N p (word g slope N p x) (movingHalf g slope N p (origin y b) (2*b+j))

theorem sweep_step (hg : g.IsSimple) (hs : 0 < slope)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ N in atTop, ∀ p k,
      ∀ x : Sites g slope N p k, Fits g slope N p x → Function.Injective x →
      ∀ y : Site (ravelLattice g slope N p), Interior (half N p) y →
      r ≤ (tickDistance (y-reflSite y):ℝ)/(2*((N:ℝ)+2)) →
      ∀ b : ℕ, 1 ≤ b → 12*b ≤ tickDistance (y-reflSite y) →
      ∀ j < b, (b:ℝ) * |sweep x y b j - sweep x y b (j+1)| ≤
        unitCost g slope C N p ^ k * A := by
  obtain ⟨C,cp,cap⟩ := reflected_cost hg hs
  obtain ⟨B,bp,plane⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  let P := B/(r/2)^8
  have pp : 0 < P := div_pos bp (pow_pos (half_pos rp) _)
  refine ⟨C,cp,Real.sqrt (P+P),Real.sqrt_pos.mpr (add_pos pp pp),?_⟩
  filter_upwards [cap,plane,env,Recut.coupling_range g hs,eventually_ge_atTop 1]
    with N bound face ready range hn p k x xf xi y iy gap b bpos space j small
  obtain ⟨room,clear⟩ := anchor_room y bpos iy space
  let X := origin y b
  have edge (l : ℕ) (le : l ≤ 4*b) : CloverNative.costAt g slope N p X l ≤ P := by
    let z := CloverNative.advance X l 0
    obtain ⟨iz,dist⟩ := clear l le
    have e : CloverNative.advance X l = singletonAt z :=
      funext fun i => congrArg (CloverNative.advance X l) (Subsingleton.elim i 0)
    rw [CloverNative.costAt,e,single_word]
    refine face p z iz none (Or.inl rfl) _ (half_pos rp)
      ((half_lt_self rp).le.trans fit) ?_
    have cmp : (tickDistance (y-reflSite y):ℝ) ≤ 2*(tickDistance (z-reflSite z):ℝ) :=
      by exact_mod_cast dist
    rw [div_le_iff₀ zero_lt_two,mul_comm _ (2:ℝ),← mul_div_assoc]
    exact gap.trans (div_le_div_of_nonneg_right cmp (by positivity))
  have big : 3 ≤ (p+1)*(N+2) := (show 3 ≤ N+2 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let Y := traceDiff (movingHalf g slope N p X) 1 (2*b+j)
  have step : (b:ℝ)^2 * pairing g slope N p Y Y ≤ P+P := by
    have h := difference_mass (k := 1) (i := 2*b+j) hs.le ready.2.2.1 big room
      bpos (by omega) (by omega)
    exact h.trans ((sub_le_self _ (mul_nonneg zero_le_two (sq_nonneg _))).trans
      (add_le_add (edge _ (by omega)) (edge _ (by omega))))
  have cs := (optimal_cost hs.le N p (word_cont g slope N p x)).1.2 Y
    (diff_continuous (moving_cont _ _ _ _ _) _ _)
  have beta : 0 < slope * Real.log ((N:ℝ)+2) :=
    (by norm_num : (0:ℝ) < 2).trans_le (range p).1
  have un : 0 ≤ unitCost g slope C N p := div_nonneg (mul_nonneg cp.le (abs_nonneg _)) beta.le
  have eq : sweep x y b j - sweep x y b (j+1) =
      pairing g slope N p (word g slope N p x) Y := by
    unfold sweep Y X
    rw [traceDiff.eq_2,traceDiff.eq_1,traceDiff.eq_1,
      pairing_diff_right (word_cont _ _ _ _ _) (moving_cont _ _ _ _ _ _) (moving_cont _ _ _ _ _ _)]
    rfl
  rw [eq]
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg un _) (Real.sqrt_nonneg _))
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt (add_pos pp pp).le]
  refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (bound p k x xf xi) step
    (mul_nonneg (sq_nonneg _) (pairing_nonneg hs.le N p
      (diff_continuous (moving_cont _ _ _ _ _) _ _))) (sq_nonneg _)


def scene (x : Sites g slope N p k) (y : Site L) (j : ℕ) : Sites g slope N p (k+1) :=
  CloverNative.join x (singletonAt (y + tsite L j))

def offsets (x : Sites g slope N p k) (y : Site L) (j : ℕ) : Sites g slope N p k :=
  ((tracePlacement L k).symm (scene x y j)).1

theorem moved_anchor (y : Site L) (b j : ℕ) :
    CloverNative.advance (origin y b) (2*b+j) 0 = y + tsite L j := by
  rw [← advance_add,origin,CloverNative.centered]
  rfl

theorem scene_entry (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p k} (xf : Fits g slope N p x)
    {y : Site L} (bp : 1 ≤ b) (iy : Interior (half N p) y)
    (space : 12*b ≤ tickDistance (y-reflSite y)) {j : ℕ} (le : j ≤ b) :
    entry g slope (pureWord (k+1)) N p (traceOffsets (offsets x y j)) =
      (sweep x y b j : ℂ) := by
  have h := ((anchor_room y bp iy space).2 (2*b+j) (by omega)).1
  rw [moved_anchor] at h
  let z := scene x y j
  have eq : tracePlacement L k (offsets x y j,z 0) = z :=
    (tracePlacement L k).apply_symm_apply z
  have shift : entry g slope (pureWord (k+1)) N p (tracePlacement L k (offsets x y j,z 0)) =
      entry g slope (pureWord (k+1)) N p (traceOffsets (offsets x y j)) :=
    moment_translate hs N p (basis ∘ pureWord (k+1)) _ _
  have yf : Fits g slope N p (singletonAt (y + tsite L j)) := fun _ => h
  rw [← shift,eq,sweep,single_move,moved_anchor,← single_word]
  exact joined_moment hz xf yf

theorem offsets_injective (x : Sites g slope N p k) (kp : 0 < k)
    (y : Site L) (bound : b < (L).val) :
    Function.Injective (fun j : Fin (b+1) => offsets x y j.val) := by
  intro i j h
  let u := scene x y i.val
  let v := scene x y j.val
  have first (l : ℕ) : scene x y l 0 = x ⟨0,kp⟩ := by
    change Fin.append x (fun _ : Fin 1 => reflSite (y + tsite L l))
      (Fin.castAdd 1 (⟨0,kp⟩ : Fin k)) = _
    rw [Fin.append_left]
  have e : (tracePlacement L k).symm u = (tracePlacement L k).symm v :=
    Prod.ext h ((first i.val).trans (first j.val).symm)
  have last := congrFun ((tracePlacement L k).symm.injective e) (Fin.natAdd k (0 : Fin 1))
  unfold u v scene CloverNative.join at last
  rw [Fin.append_right,Fin.append_right] at last
  have eq := congrArg reflSite last
  rw [reflSite_reflSite,reflSite_reflSite] at eq
  have sites : tsite L i.val = tsite L j.val := add_left_cancel eq
  have times := congrArg siteTime sites
  rw [siteTime_tsite (by omega),siteTime_tsite (by omega)] at times
  exact Fin.ext times

theorem walk_sum {f : ℕ → ℝ} {B : ℝ}
    (step : ∀ j < b, (b:ℝ)*|f j - f (j+1)| ≤ B) :
    ∀ j ≤ b, (b:ℝ)*|f 0 - f j| ≤ j*B := by
  intro j
  induction j with
  | zero => intro; simp
  | succ j ih =>
    intro le
    have tri : |f 0 - f (j+1)| ≤ |f 0 - f j| + |f j - f (j+1)| :=
      abs_sub_le _ _ _
    refine (mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg b)).trans ?_
    rw [mul_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (Nat.le_of_succ_le le)) (step j le)

def largeSites (g : GaugeGroup) (slope : ℝ) (k K N p : ℕ) :=
  (Finset.univ : Finset (Sites g slope N p k)).filter fun z =>
    (K:ℝ) < ‖entry g slope (pureWord (k+1)) N p (traceOffsets z)‖

/-- No more than the entire population can be visited before the first
small reading. This includes arbitrary sign changes of the response. -/
theorem escape_step (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p k} (kp : 0 < k) (xf : Fits g slope N p x)
    {y : Site L} (bp : 1 ≤ b) (iy : Interior (half N p) y)
    (space : 12*b ≤ tickDistance (y-reflSite y)) {K : ℕ}
    (few : (largeSites g slope k K N p).card ≤ b) :
    ∃ j ≤ (largeSites g slope k K N p).card, |sweep x y b j| ≤ (K:ℝ) := by
  let M := (largeSites g slope k K N p).card
  have lt : b < (L).val := by
    rw [mirror_ticks (show (L).val = 2*half N p from ravel_lattice_even slope N p) y iy] at space
    have len : (L).val = 2*half N p := ravel_lattice_even slope N p
    omega
  by_contra! no
  let f : Fin (M+1) → Sites g slope N p k := fun i => offsets x y i.val
  have fi : Function.Injective f := offsets_injective x kp y (few.trans_lt lt)
  have sub : Finset.univ.image f ⊆ largeSites g slope k K N p := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have im : i.val ≤ M := Nat.le_of_lt_succ i.isLt
    unfold f
    rw [scene_entry hs hz xf bp iy space (im.trans few),Complex.norm_real,Real.norm_eq_abs]
    exact no i.val im
  have impossible := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fi,Finset.card_univ,Fintype.card_fin] at impossible
  exact Nat.not_succ_le_self M impossible


theorem constrained_cap (hg : g.IsSimple) (hs : 0 < slope)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p k, 0 < k →
    ∀ K b : ℕ, 1 ≤ b → 12*(b:ℝ) ≤ ((N:ℝ)+2)*r →
    (largeSites g slope k K N p).card ≤ b →
    ∀ z : Sites g slope N p (k+1), Function.Injective z →
    Isolated p r (locate (family g slope) N p z) →
    2*(K:ℝ) < ‖entry g slope (pureWord (k+1)) N p z‖ →
    (b:ℝ) * ‖entry g slope (pureWord (k+1)) N p z‖ ≤
      ((largeSites g slope k K N p).card:ℝ) * (unitCost g slope C N p ^ k * A) := by
  obtain ⟨C,cp,A,ap,step⟩ := sweep_step hg hs (half_pos rp) ((half_lt_self rp).le.trans fit)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨C,cp,A*2,by positivity,?_⟩
  filter_upwards [step,env,(far.atTop_mul_const rp).eventually_ge_atTop 4,
    Recut.coupling_range g hs] with N move ready wide range p k kp K b bp room few z inj cut hot
  obtain ⟨i,a,arc⟩ := cut
  rw [along_locate] at arc
  let σ := Equiv.swap timeAxis a
  obtain ⟨w,y,hy,iy,gap,rest⟩ :=
    arc_place (z := fun j => permuteSite σ (z j)) rp wide arc
  let x : Sites g slope N p k := fun j => permuteSite σ (z (i.succAbove j)) + w
  have xi : Function.Injective x := fun _ _ eq =>
    Fin.succAbove_right_injective (inj ((permuteSite σ).injective (add_right_cancel eq)))
  have xf : Fits g slope N p x := fun j => rest _ (Fin.succAbove_ne i j)
  have space : 12*b ≤ tickDistance (y-reflSite y) := by
    have gap' := (le_div_iff₀ (by positivity : (0:ℝ) < 2*((N:ℝ)+2))).mp gap
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm r] at gap'
    exact_mod_cast room.trans gap'
  have start : ‖entry g slope (pureWord (k+1)) N p z‖ = |sweep x y b 0| := by
    rw [split_anchor hs ready.2.2.1 i σ z w y hy iy rest,Complex.norm_real,Real.norm_eq_abs,
      sweep,Nat.add_zero,single_move,origin,CloverNative.centered]
    rfl
  rw [start] at hot ⊢
  obtain ⟨j,le,low⟩ := escape_step hs ready.2.2.1 kp xf bp iy space few
  have walk := walk_sum (move p k x xf xi y iy gap b bp space) j (le.trans few)
  have half : |sweep x y b 0| / 2 ≤ |sweep x y b 0 - sweep x y b j| := by
    have tri := abs_add_le (sweep x y b 0 - sweep x y b j) (sweep x y b j)
    rw [sub_add_cancel] at tri
    have tri := sub_le_iff_le_add.mpr tri
    have lower := low.trans ((lt_div_iff₀' zero_lt_two).mpr hot).le
    exact (le_sub_iff_add_le.mpr ((add_le_add_right lower _).trans_eq
      (add_halves _))).trans tri
  have beta : 0 < slope * Real.log ((N:ℝ)+2) :=
    (by norm_num : (0:ℝ) < 2).trans_le (range p).1
  have un : 0 ≤ unitCost g slope C N p := div_nonneg (mul_nonneg cp.le (abs_nonneg _)) beta.le
  rw [← mul_assoc _ A,← mul_assoc _ _ (2:ℝ),← div_le_iff₀ zero_lt_two,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left half (Nat.cast_nonneg b)).trans
    (walk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (mul_nonneg (pow_nonneg un _) ap.le)))


def totalLarge (g : GaugeGroup) (slope : ℝ) (k K N p : ℕ) : ℝ :=
  (largeSites g slope k K N p).card

theorem sweep_orbit (hg : g.IsSimple) (hs : 0 < slope) (kp : 0 < k)
    (t : WilsonFamily.SeparatedTest (k+1)) {r : ℝ} (rp : 0 < r)
    (fit : r ≤ traceRadius) (clear : ∀ x ∈ tsupport t, Isolated p r x) :
    ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K b : ℕ, 1 ≤ b →
      12*(b:ℝ) ≤ ((N:ℝ)+2)*r → (largeSites g slope k K N p).card ≤ b →
      ∀ z : Sites g slope N p k,
      2*(K:ℝ) < ‖entry g slope (pureWord (k+1)) N p (traceOffsets z)‖ →
      coupling slope N ^ k * ((b:ℝ) * ‖signalAt g slope (pureWord (k+1)) t N p z‖) ≤
        totalLarge g slope k K N p * B := by
  obtain ⟨C,cp,A,ap,cap⟩ := constrained_cap hg hs rp fit
  obtain ⟨J,jp,scaleBound⟩ := scale_bounds hg hs
  obtain ⟨M,mn,test⟩ := Recut.test_bounded t
  let V := (2*((p:ℝ)+1))^4 * (M+1)
  have vp : 0 < V := by unfold V; positivity
  refine ⟨V * (C*Real.sqrt J)^k * A,by positivity,?_⟩
  filter_upwards [cap,scaleBound,Recut.coupling_range g hs] with N bound sc beta K b bp room few z hot
  let D := (N:ℝ)+2
  let H := totalLarge g slope k K N p
  have hn : 0 ≤ H := Nat.cast_nonneg _
  have dp : 0 < D := by unfold D; positivity
  have pos : 0 < coupling slope N := (by norm_num : (0:ℝ) < 2).trans_le (beta p).1
  rw [signalAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (orbit_nn _ _ _ _ _ _)]
  by_cases nz : orbitWeight g slope t N p z = 0
  · rw [nz,zero_mul,mul_zero,mul_zero]
    exact mul_nonneg hn (by positivity)
  obtain ⟨inj,x,live⟩ := supported nz
  let w := fun i => traceOffsets z i + x
  have wi : Function.Injective w := fun _ _ h => inj (add_right_cancel h)
  have shift : entry g slope (pureWord (k+1)) N p w =
      entry g slope (pureWord (k+1)) N p (traceOffsets z) :=
    moment_translate hs N p (basis ∘ pureWord (k+1)) (traceOffsets z) x
  rw [← shift] at hot ⊢
  rw [mul_left_comm (b:ℝ)]
  have hi := bound p k kp K b bp room few w wi (clear _ (subset_tsupport _ live)) hot
  have lo := orbit_cap g slope t (B := M+1)
    (fun y => (test y).trans (le_add_of_nonneg_right zero_le_one)) N p z
  have paid : |scale g slope N p| / D^4 ≤ Real.sqrt J := by
    apply (div_le_iff₀ (pow_pos dp 4)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt jp.le,← pow_mul]
    exact (sc p).2.2.2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul lo hi (by positivity) (by positivity))
    (pow_nonneg pos.le k)).trans ?_
  change _ * (_ * (H * _)) ≤ _
  rw [mul_left_comm _ H,mul_left_comm _ H]
  apply mul_le_mul_of_nonneg_left _ hn
  refine (orbit_product D _ C |scale g slope N p| V A dp pos k).trans_le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left paid cp.le) _) vp.le) ap.le

theorem sweep_tail (hg : g.IsSimple) (hs : 0 < slope) (kp : 0 < k)
    (t : WilsonFamily.SeparatedTest (k+1)) {r : ℝ} (rp : 0 < r)
    (fit : r ≤ traceRadius) (clear : ∀ x ∈ tsupport t, Isolated p r x) :
    ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ K b : ℕ, 1 ≤ b →
      12*(b:ℝ) ≤ ((N:ℝ)+2)*r → (largeSites g slope k K N p).card ≤ b →
      coupling slope N ^ k * ((b:ℝ) * tailMass g slope (pureWord (k+1)) t (2*K) N p) ≤
        (totalLarge g slope k K N p)^2 * B := by
  obtain ⟨B,bp,bound⟩ := sweep_orbit hg hs kp t rp fit clear
  refine ⟨B,bp,?_⟩
  filter_upwards [bound] with N cost K b bp' room few
  let R := largeSites g slope k K N p
  let F (z : Sites g slope N p k) :=
    if ((2*K:ℕ):ℝ) < ‖entry g slope (pureWord (k+1)) N p (traceOffsets z)‖ then
      orbitWeight g slope t N p z * ‖entry g slope (pureWord (k+1)) N p (traceOffsets z)‖ else 0
  have eq : tailMass g slope (pureWord (k+1)) t (2*K) N p = ∑ z ∈ R, F z := by
    rw [orbit_formula hs]
    symm
    refine Finset.sum_subset (Finset.subset_univ R) fun z _ hz => ?_
    have small := (Finset.mem_filter.not.mp hz)
    exact if_neg (fun h => small ⟨Finset.mem_univ _,
      lt_of_le_of_lt (Nat.cast_le.mpr (show K ≤ 2*K by omega)) h⟩)
  have atom (z : Sites g slope N p k) :
      coupling slope N ^ k * ((b:ℝ)*F z) ≤ (R.card:ℝ)*B := by
    unfold F
    split
    · next hot =>
      push_cast at hot
      have h := cost K b bp' room few z hot
      rw [signalAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (orbit_nn _ _ _ _ _ _)] at h
      exact h
    rw [mul_zero,mul_zero]
    positivity
  rw [eq,Finset.mul_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := R) (fun z _ => atom z)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  rfl


variable {m o : ℕ → ℕ}

def Thin (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (k K p : ℕ) :=
  ∃ A > (0:ℝ), ∀ᶠ j in atTop,
    totalLarge g slope k K (m j) p ^ 2 ≤ A * ((m j:ℝ)+2)

theorem sweep_vanish (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (kp : 0 < k) (t : WilsonFamily.SeparatedTest (k+1))
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius)
    (clear : ∀ x ∈ tsupport t, Isolated p r x) {K : ℕ}
    (thin : Thin g slope m k K p) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in atTop, tailMass g slope (pureWord (k+1)) t (2*K) (m j) p ≤ ε := by
  obtain ⟨B,bp,cap⟩ := sweep_tail hg hs kp t rp fit clear
  obtain ⟨A,ap,small⟩ := thin
  have far : Tendsto (fun j : ℕ => (m j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
  have scaleUp := far.atTop_mul_const (div_pos rp (by norm_num : (0:ℝ) < 24))
  have energy : Tendsto (fun j => coupling slope (m j)^k) atTop atTop :=
    (tendsto_pow_atTop kp.ne').comp ((Real.tendsto_log_atTop.comp far).const_mul_atTop hs)
  let H := A * (24/r)
  have hp : 0 < H := by unfold H; positivity
  filter_upwards [small,hm.tendsto_atTop.eventually cap,scaleUp.eventually_ge_atTop 1,
    scaleUp.eventually_ge_atTop H,energy.eventually_ge_atTop (H*B/ε)]
    with j sparsity pay wide large high
  let D := (m j:ℝ)+2
  let s := D * (r/24)
  let b := ⌈s⌉₊
  have one : 1 ≤ s := wide
  have ceil : s ≤ (b:ℝ) := Nat.le_ceil s
  have pos : 0 < (b:ℝ) := zero_lt_one.trans_le (one.trans ceil)
  have room : 12*(b:ℝ) ≤ D*r := by
    have up : (b:ℝ) ≤ s+s := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans
      (add_le_add_right one _)
    refine (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_
    unfold s
    field_simp
    ring
  have count : totalLarge g slope k K (m j) p ^ 2 ≤ H*b := by
    refine sparsity.trans ?_
    have eq : A*D = H*s := by unfold H s; field_simp
    exact eq.trans_le (mul_le_mul_of_nonneg_left ceil hp.le)
  have few : (largeSites g slope k K (m j) p).card ≤ b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_sq_le_sq _ pos.le
    rw [sq (b:ℝ)]
    exact count.trans (mul_le_mul_of_nonneg_right (le_trans large ceil) pos.le)
  have paid := pay K b (Nat.cast_pos.mp pos) room few
  have coeff := (div_le_iff₀ ep).mp high
  have cp := (div_pos (mul_pos hp bp) ep).trans_le high
  apply le_of_mul_le_mul_left _ pos
  apply le_of_mul_le_mul_left _ cp
  refine paid.trans ((mul_le_mul_of_nonneg_right count bp.le).trans ?_)
  rw [mul_right_comm H, mul_left_comm (coupling slope (m j)^k),mul_comm _ (b:ℝ)]
  exact mul_le_mul_of_nonneg_left coeff pos.le

theorem sweep_tight (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (kp : 0 < k) (t : WilsonFamily.SeparatedTest (k+1))
    (K : ℕ) (uniform : ∀ p, (family g slope).suitable p t →
      Thin g slope m k K p ∧ ∃ r > (0:ℝ), r ≤ traceRadius ∧
        ∀ x ∈ tsupport t, Isolated p r x) :
    Tight g slope m o (pureWord (k+1)) t := by
  have paid (p : ℕ) (box : (family g slope).suitable p t) (ε : ℝ) (ep : 0 < ε)
      (J : ℕ) (le : 2*K ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope (pureWord (k+1)) t J (m j) p ≤ ε := by
    obtain ⟨thin,r,rp,fit,clear⟩ := uniform p box
    filter_upwards [sweep_vanish hg hs hm kp t rp fit clear thin ep] with j h
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) h
    split
    · next big =>
      rw [if_pos ((Nat.cast_le (α := ℝ) |>.mpr le).trans_lt big)]
    split
    · exact norm_nonneg _
    exact le_rfl
  constructor
  · exact fun p box ε ep => (eventually_ge_atTop (2*K)).mono (paid p box ε ep)
  intro ε ep
  filter_upwards [eventually_ge_atTop (2*K)] with J le
  filter_upwards [box_eventually (Bands.probe t) ho] with l hl
  exact paid _ ((box_iff g slope t _).mpr hl) ε ep J le

theorem sweep_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (kp : 0 < k) (t : WilsonFamily.SeparatedTest (k+1))
    (K : ℕ) (uniform : ∀ p, (family g slope).suitable p t →
      Thin g slope m k K p ∧ ∃ r > (0:ℝ), r ≤ traceRadius ∧
        ∀ x ∈ tsupport t, Isolated p r x) :
    WordBudget.ScalarTails g slope m o (pureWord (k+1)) t ∧
    WordBudget.GroupedBands g slope m o (pureWord (k+1)) t := by
  exact tight_bands (sweep_tight hg hs hm ho kp t K uniform)

theorem triple_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (t : WilsonFamily.SeparatedTest 3) (K : ℕ)
    (thin : ∀ p, (family g slope).suitable p t → Thin g slope m 2 K p) :
    WordBudget.ScalarTails g slope m o (pureWord 3) t ∧
    WordBudget.GroupedBands g slope m o (pureWord 3) t :=
  sweep_bands hg hs hm ho (by decide : 0 < 2) t K
    (fun p box => ⟨thin p box,triple_clearance box⟩)


/-- No finite constant times the square root of the mesh denominator
can accommodate a persistent family at all suitable volumes. -/
theorem active_triple (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) {t : WilsonFamily.SeparatedTest 3}
    (h : Active g slope m o (pureWord 3) t) (K : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ∀ A > (0:ℝ), ∃ᶠ j in atTop,
      A * ((m j:ℝ)+2) < totalLarge g slope 2 K (m j) p ^ 2 := by
  have miss := (lose_iff hm (by decide : 0 < 3)).mpr h.2.2.2.2.1
  have bad : ¬ ∀ p, (family g slope).suitable p t → Thin g slope m 2 K p := by
    intro small
    exact miss (sweep_tight hg hs hm ho (by decide : 0 < 2) t K
      (fun p fit => ⟨small p fit,triple_clearance fit⟩))
  push Not at bad
  obtain ⟨p,fit,thick⟩ := bad
  refine ⟨p,fit,fun A ap => ?_⟩
  intro no
  exact thick ⟨A,ap,no.mono fun j e => le_of_not_gt e⟩

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.anchor_room

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sweep_step

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.offsets_injective

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.escape_step

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.constrained_cap

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sweep_tail

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sweep_vanish

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sweep_bands

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.triple_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_triple

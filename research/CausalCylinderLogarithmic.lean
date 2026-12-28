import research.CausalCylinderInterpolation

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p d M k K j W : ℕ}

def extra (k N : ℕ) := (4*(k+1)+1)*Nat.clog 2 (N+2)
def order (k N : ℕ) := 4*(k+1)+extra k N
def slots (d W : ℕ) := d*(d*W)

theorem enough_order (k N : ℕ) :
    ((N:ℝ)+2)^(4*(k+1)+1) ≤ (2:ℝ)^order k N := by
  have a : (N:ℝ)+2 ≤ (2:ℝ)^Nat.clog 2 (N+2) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+2)
  refine (pow_le_pow_left₀ (by positivity) a (4*(k+1)+1)).trans ?_
  rw [← pow_mul,Nat.mul_comm (Nat.clog _ _)]
  exact pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)

theorem order_payment {δ A : ℝ} (dp : 0 < δ) (ap : 0 < A) (high : A ≤ (N:ℝ)+2)
    (space : 4*(slots (order k N) W : ℝ) ≤ δ*((N:ℝ)+2)) :
    ((2*slots (order k N) W:ℕ):ℝ)^order k N *
      (A/δ^order k N * ((N:ℝ)+2)⁻¹^extra k N) ≤ 1 := by
  let D := (N:ℝ)+2
  let R := ((2*slots (order k N) W:ℕ):ℝ)
  have wide : 2*R ≤ δ*D := by
    unfold R
    push_cast
    rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
    exact space
  have pos : 0 < D := ap.trans_le high
  have rate : R / δ ≤ D/2 := by
    rw [div_le_div_iff₀ dp zero_lt_two,mul_comm R,mul_comm D]
    exact wide
  have paid : D^(4*(k+1))*A ≤ (2:ℝ)^order k N := by
    apply le_trans _ (enough_order k N)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left high (pow_nonneg pos.le _)
  change R^order k N * (A / δ^order k N * D⁻¹^extra k N) ≤ _
  rw [inv_pow,← mul_assoc,mul_div_left_comm,← div_pow,← div_eq_mul_inv,
    div_le_one (pow_pos pos _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold R; positivity) rate _) ap.le).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = D^extra k N * (D^(4*(k+1))*A) := by unfold order; rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left paid (pow_nonneg pos.le _)

theorem line_before {l : ℕ+} {h : ℕ} (len : l.val = 2*h)
    (σ : Equiv.Perm Axis) (z : Fin d → Site l) (S : Finset (Fin d))
    (le : M ≤ h) (_lt : j < M) :
    pathSites σ z (· ∈ S) M j = lineSites σ z S (h+j-M) := by
  have e : ((2*(h+j-M):ℕ) : ZMod l.val) = (2*j:ℕ) - ((2*M:ℕ) : ZMod l.val) := by
    rw [Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_right _ _))),
      Nat.mul_add,← len,Nat.cast_add,ZMod.natCast_self,zero_add]
  have h : tsite l (2*j) - tsite l (2*M) = tsite l (2*(h+j-M)) := by
    unfold tsite
    rw [e,Pi.single_sub]
  funext i
  unfold pathSites lineSites
  rw [h]

theorem window_count (v : Letters d) (z : Sites g slope N p d)
    (σ : Equiv.Perm Axis) (S : Finset (Fin d)) (K M : ℕ)
    (inside : M < half N p) :
    ∃ J : Finset ℕ, J.card ≤ 2*(heavyLine v z σ S K).card ∧
      ∀ j ≤ 2*M, j ∉ J → ‖entry g slope v N p (pathSites σ z (· ∈ S) M j)‖ ≤ K := by
  let Z := heavyLine v z σ S K
  let A := Z.image (fun a => M+a)
  let B := Z.image (fun a => M+a-half N p)
  refine ⟨A ∪ B,(Finset.card_union_le A B).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans_eq (two_mul _).symm),fun j le out => le_of_not_gt fun hot => out ?_⟩
  rcases lt_or_ge j M with lt|ge
  · rw [line_before (show (ravelLattice g slope N p).val = 2*half N p from
      ravel_lattice_even slope N p) σ z S inside.le lt] at hot
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨half N p+j-M,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hot⟩,by omega⟩)
  have eq := line_shift σ z S M (j-M)
  rw [Nat.add_sub_of_le ge] at eq
  rw [eq] at hot
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j-M,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hot⟩,by omega⟩)


def lineCost (k N c : ℕ) : ℝ :=
  4 * (slots (order k N) (2*(c+(k+1)*(k+1))+1) : ℝ) *
    paddingFactor k (2*order k N)

def SparseAt (v : Letters (k+1)) (z : Sites g slope N p (k+1)) (K : ℕ) (a : ℝ) :=
  ∀ σ : Equiv.Perm Axis, ∀ S : Finset (Fin (k+1)), S.Nonempty → (∃ i, i ∉ S) →
    lineCost k N (cleanLine v z σ S K).card ≤ a * ((N:ℝ)+2)

/-- Choose the two slots and axis before the cut. The two slots land
on opposite sides for every resulting motion. -/
theorem ordered_cap (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∀ᶠ N in atTop, ∀ z : Sites g slope N p (k+1), Function.Injective z →
      ∀ σ : Equiv.Perm Axis, ∀ i j : Fin (k+1), i ≠ j →
      a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)) : ℝ) →
      ∀ K : ℕ, (∀ S : Finset (Fin (k+1)), i ∈ S → j ∉ S → KeepsOrder z σ i j S →
        lineCost k N (cleanLine v z σ S K).card ≤ a * ((N:ℝ)+2)) →
      ‖entry g slope v N p z‖ ≤ MeshInterpolation.ceiling K := by
  obtain ⟨C,cp,gain⟩ := panel_gain hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  let A := 2*Real.sqrt 2*C^(k+1)
  have price : 0 < A := by unfold A; positivity
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [env,gain,far.eventually_ge_atTop A] with N ready cap high z inj σ i j ne dist K sparse
  let D := (N:ℝ)+2
  let d := order k N
  have dp : 0 < d := by unfold d order; omega
  let δ := a / paddingFactor k (2*d)
  have pos : 0 < paddingFactor k (2*d) := by unfold paddingFactor; positivity
  have δp : 0 < δ := div_pos ap pos
  let width := fun S : Finset (Fin (k+1)) => 2*((cleanLine v z σ S K).card+(k+1)*(k+1))+1
  have budget (S) (non : i ∈ S) (proper : j ∉ S) (ordered : KeepsOrder z σ i j S) :
      4*(slots d (width S) : ℝ) ≤ δ*D := by
    unfold δ
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    exact sparse S non proper ordered
  have wide : 1 ≤ δ*D := by
    let S : Finset (Fin (k+1)) := {i}
    have sw : 0 < slots d (width S) := Nat.mul_pos dp (Nat.mul_pos dp (Nat.succ_pos _))
    exact le_trans (by exact_mod_cast (show 1 ≤ 4*slots d (width S) by omega))
      (budget S (Finset.mem_singleton_self _) (by simpa only [S,Finset.mem_singleton] using ne.symm)
        (fun l mem diff => (diff (Finset.mem_singleton.mp mem)).elim))
  let l := ⌈δ*D⌉₊
  let H := l*d
  let M := 4*H
  have gap : (k+1)*(4*(2*M+2)) < tickDistance
      (permuteSite σ (z i) - permuteSite σ (z j)) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [show 2*M = 4*(l*(2*d)) by unfold M H; ring]
    refine (pad_width wide k (2*d)).trans_lt (lt_of_lt_of_le ?_ dist)
    rw [← mul_assoc,show paddingFactor k (2*d) * δ = a from mul_div_cancel₀ _ pos.ne']
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (by positivity) one_lt_two) ap
  obtain ⟨n,q,eq,X,Y,S,non,proper,ordered,room,read⟩ := divide_ordered hs ready.2.2.1 can z σ gap
  have hp : 0 < H := Nat.mul_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le wide)) dp
  have inside : M < half N p := by
    have len : (ravelLattice g slope N p).val = 2 * half N p := ravel_lattice_even slope N p
    have up := gap.trans_le (min_le_left _ _)
    have lim := siteTime_lt (permuteSite σ (z i) - permuteSite σ (z j))
    have enough := (Nat.le_mul_of_pos_left (4*(2*M+2)) (show 0 < k+1 from Nat.succ_pos k)).trans_lt (up.trans lim)
    omega
  have start := read M (by omega)
  rw [path_start] at start
  rw [start]
  obtain ⟨J,count,low⟩ := window_count v z σ S K M inside
  have few : J.card < width S := Nat.lt_succ_of_le
    (count.trans (Nat.mul_le_mul_left 2 (collision_count v z inj σ S K)))
  have pay := budget S non proper ordered
  have reach : slots d (width S) ≤ H := by
    have small : 4*slots d (width S) ≤ l := by
      exact_mod_cast (show (4:ℝ)*slots d (width S) ≤ (l:ℝ) from pay.trans (Nat.le_ceil _))
    exact le_trans (show slots d (width S) ≤ l by omega) (Nat.le_mul_of_pos_right l dp)
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2:ℕ):ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  have cost := order_payment (k := k) δp price high pay
  refine MeshInterpolation.center_complex _ dp J few (by change slots d (width S) ≤ M; unfold M; omega)
    (Nat.cast_nonneg _) (by positivity) cost ?_ ?_
  · intro j hj miss
    obtain ⟨_,le⟩ := Finset.mem_Icc.mp hj
    change j ≤ M + slots d (width S) at le
    have ok : j ≤ 2*M := by unfold M at *; omega
    rw [← read j ok]
    exact low j ok miss
  intro j hj
  have h : M - slots d (width S) ≤ j ∧ j ≤ M + slots d (width S) := Finset.mem_Icc.mp hj
  have rm : Room g slope N p X.site (2*(2*M-1)+2) := by
    rw [show 2*(2*M-1)+2=4*M by unfold M; omega]
    exact room
  have diff := cap p n q X Y (2*M-1) rm δ δp (extra k N)
  simp only [eq,mesh] at diff
  apply diff j
  · change H < j
    unfold M at h
    omega
  change j+H ≤ 2*M-1
  unfold M at h ⊢
  omega


theorem directed_cap (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters (k+1)} (can : Canonical v) {a : ℝ} (ap : 0 < a) :
    ∀ᶠ N in atTop, ∀ z : Sites g slope N p (k+1), Function.Injective z →
      ∀ σ : Equiv.Perm Axis, ∀ i j : Fin (k+1), i ≠ j →
      a * (2*((N:ℝ)+2)) ≤ (tickDistance (permuteSite σ (z i) - permuteSite σ (z j)) : ℝ) →
      ∀ K : ℕ, (∀ S : Finset (Fin (k+1)), i ∈ S → j ∉ S →
        lineCost k N (cleanLine v z σ S K).card ≤ a * ((N:ℝ)+2)) →
      ‖entry g slope v N p z‖ ≤ MeshInterpolation.ceiling K := by
  filter_upwards [ordered_cap (p := p) hg hs can ap] with N bound z inj σ i j ne dist K small
  exact bound z inj σ i j ne dist K (fun S l r _ => small S l r)

theorem logarithmic_cap (hg : g.IsSimple) (hs : 0 < slope)
    (kp : 0 < k) {v : Letters (k+1)} (can : Canonical v)
    {t : WilsonFamily.SeparatedTest (k+1)} (box : (family g slope).suitable p t) :
    ∃ a > (0:ℝ), ∀ᶠ N in atTop, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 → ∀ K, SparseAt v z K a →
      ‖entry g slope v N p z‖ ≤ MeshInterpolation.ceiling K := by
  let e := Fin.castLE (show 2 ≤ k+1 by omega)
  have ne : e 1 ≠ e 0 := fun eq => one_ne_zero (congrArg Fin.val eq : (1:ℕ) = 0)
  obtain ⟨a,ap,separation⟩ := pair_clearance e ne box
  refine ⟨a,ap,?_⟩
  filter_upwards [directed_cap (p := p) hg hs can ap] with N bound z live K sparse
  obtain ⟨σ,dist⟩ := separation N z live
  have inj : Function.Injective z := by
    intro u v h
    apply t.tsupport_subset (subset_tsupport _ live)
    exact congrArg ((family g slope).place N p) h
  exact bound z inj σ _ _ ne dist K (fun S h u => sparse σ S ⟨_,h⟩ ⟨_,u⟩)

def bits (N : ℕ) : ℝ := Nat.clog 2 (N+2)

theorem bits_small : Tendsto (fun N : ℕ => bits N ^ 3 / ((N:ℝ)+2)) atTop (𝓝 0) := by
  have top : Tendsto (fun N => Nat.clog 2 (N+2)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2^b)] with N le
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (show 2^b < N+2 by omega)).le
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 3 one_lt_two).comp top).mul_const 2
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N => by unfold bits; positivity) fun N => ?_
  let s := Nat.clog 2 (N+2)
  have sp : 0 < s := Nat.clog_pos (by decide) (by omega)
  have b : (2:ℝ)^s ≤ ((N:ℝ)+2)*2 := by
    have z : (2:ℕ)^s ≤ (N+2)*2 := by
      rw [← Nat.succ_pred_eq_of_pos sp,pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self (by decide) (by omega)).le
    exact_mod_cast z
  change bits N ^ 3 / _ ≤ (bits N ^ 3 / (2:ℝ)^s)*2
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
    mul_comm (2:ℝ) ((N:ℝ)+2)]
  exact mul_le_mul_of_nonneg_left b (by unfold bits; positivity)

theorem cost_growth (k : ℕ) : ∃ C > (0:ℝ), ∀ N c,
    lineCost k N c ≤ C * (bits N)^3 * ((c:ℝ)+1) := by
  let u := 4*((k:ℝ)+1)
  let A := u+u+1
  let B := 2*(((k:ℝ)+1)*((k:ℝ)+1))+3
  have ap : 0 < A := by unfold A u; positivity
  have bp : 0 < B := by unfold B; positivity
  refine ⟨4*A*A*B*((k:ℝ)+1)*4*(16*A+2),by positivity,fun N c => ?_⟩
  have one : 1 ≤ bits N := Nat.one_le_cast.mpr (Nat.clog_pos (by decide) (by omega))
  have dn : (order k N : ℝ) ≤ A*bits N := by
    unfold order extra
    push_cast
    change u+(u+1)*bits N ≤ _
    unfold A
    rw [add_assoc u u 1,add_mul u (u+1)]
    exact add_le_add_left (le_mul_of_one_le_right (show 0 ≤ u by unfold u; positivity) one) _
  have wn : 2*((c:ℝ)+((k:ℝ)+1)*((k:ℝ)+1))+1 ≤ B*((c:ℝ)+1) := by
    have two : 2 ≤ B := by
      unfold B
      exact le_trans (by norm_num : (2:ℝ) ≤ 3) (le_add_of_nonneg_left (by positivity))
    rw [mul_add B,mul_one,mul_add,add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right two (Nat.cast_nonneg _))
      (add_le_add_right (by norm_num : (1:ℝ) ≤ 3) _)
  have pn : 8*(2*(order k N:ℝ))+2 ≤ (16*A+2)*bits N := by
    rw [add_mul,← mul_assoc,show (8:ℝ)*2 = 16 by norm_num,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left dn (by norm_num))
      (le_mul_of_one_le_right zero_le_two one)
  unfold lineCost slots paddingFactor
  push_cast
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul dn (mul_le_mul dn wn (by positivity)
      (by unfold bits; positivity)) (by positivity) (by unfold bits; positivity)) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pn (by norm_num)) (by positivity))
    (by positivity) (by unfold bits; positivity)) ?_
  exact le_of_eq (by ring)


variable {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}

theorem clean_growth (k : ℕ) {a : ℝ} (ap : 0 < a) :
    ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, a * ((N:ℝ)+2) < lineCost k N m →
      c * ((N:ℝ)+2) < bits N ^ 3 * m := by
  obtain ⟨C,cp,up⟩ := cost_growth k
  have pos := div_pos ap (mul_pos cp zero_lt_two)
  refine ⟨_,pos,?_⟩
  filter_upwards [bits_small.eventually (gt_mem_nhds (div_pos ap cp))] with N tiny m big
  have bn : 0 ≤ bits N ^ 3 := by unfold bits; positivity
  have growth := big.trans_le (up N m)
  have one : 1 ≤ (m:ℝ) := by
    apply Nat.one_le_cast.mpr
    by_contra! small
    rw [show m = 0 by omega,Nat.cast_zero,zero_add,mul_one,mul_comm C] at growth
    exact growth.not_ge ((div_lt_div_iff₀ (by positivity) cp).mp tiny).le
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  refine growth.trans_le ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_right one (m:ℝ)) (mul_nonneg cp.le bn)).trans_eq ?_
  change C * bits N ^ 3 * ((m:ℝ)+m) = bits N ^ 3 * m * (C*2)
  ring

theorem many_translates (hg : g.IsSimple) (hs : 0 < slope)
    (kp : 0 < k) (can : Canonical v) (box : (family g slope).suitable p t) :
    ∃ c > (0:ℝ), ∀ᶠ N in atTop, ∀ z : Sites g slope N p (k+1),
      t (locate (family g slope) N p z) ≠ 0 → ∀ K : ℕ,
      MeshInterpolation.ceiling K < ‖entry g slope v N p z‖ →
      ∃ σ : Equiv.Perm Axis, ∃ S : Finset (Fin (k+1)), S.Nonempty ∧ (∃ i, i ∉ S) ∧
        c*((N:ℝ)+2) < (bits N)^3 * (cleanLine v z σ S K).card := by
  obtain ⟨a,ap,lim⟩ := logarithmic_cap hg hs kp can box
  obtain ⟨c,cp,up⟩ := clean_growth k ap
  refine ⟨c,cp,?_⟩
  filter_upwards [lim,up] with N bound growth z nz K high
  have fail : ¬ SparseAt v z K a := fun good => high.not_ge (bound z nz K good)
  unfold SparseAt at fail
  push Not at fail
  obtain ⟨σ,S,non,proper,big⟩ := fail
  exact ⟨σ,S,non,proper,growth _ big⟩

variable {m o : ℕ → ℕ}

def LogSparse (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) (K p : ℕ) :=
  ∀ c > (0:ℝ), ∀ᶠ j in atTop, ∀ z : Sites g slope (m j) p d,
    t (locate (family g slope) (m j) p z) ≠ 0 →
    ∀ σ : Equiv.Perm Axis, ∀ S : Finset (Fin d), S.Nonempty → (∃ l, l ∉ S) →
      bits (m j)^3 * (cleanLine v z σ S K).card ≤ c*((m j:ℝ)+2)

theorem log_tight (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) (can : Canonical v) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → LogSparse g slope m v t K p) :
    Tight g slope m o v t := by
  let C := MeshInterpolation.ceiling K
  have zero (p : ℕ) (box : (family g slope).suitable p t) (J : ℕ) (hi : C ≤ J) :
      ∀ᶠ j in atTop, tailMass g slope v t J (m j) p = 0 := by
    obtain ⟨c,cp,bound⟩ := many_translates hg hs kp can box
    filter_upwards [hm.tendsto_atTop.eventually bound,thin p box c cp] with j force sparse
    refine Finset.sum_eq_zero fun z _ => ?_
    split
    · next hot =>
      have vanish : t (locate (family g slope) (m j) p z) = 0 := by
        by_contra nz
        obtain ⟨σ,S,non,proper,big⟩ := force z nz K (hi.trans_lt hot)
        exact big.not_ge (sparse z nz σ S non proper)
      rw [contribution,Recut.testWeights]
      change ‖_ * t (locate (family g slope) (m j) p z) * _‖ = 0
      rw [vanish,mul_zero,zero_mul,norm_zero]
    rfl
  have high := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  constructor
  · exact fun p box ε ep => high.mono fun J hi =>
      (zero p box J hi).mono fun _ h => h.trans_le ep.le
  intro ε ep
  filter_upwards [high] with J hi
  filter_upwards [box_eventually (Bands.probe t) ho] with l box
  exact (zero _ ((box_iff g slope t _).mpr box) J hi).mono fun _ h => h.trans_le ep.le

theorem log_bands (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    (kp : 0 < k) (can : Canonical v) (t : WilsonFamily.SeparatedTest (k+1))
    (thin : ∀ p, (family g slope).suitable p t → LogSparse g slope m v t K p) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t :=
  tight_bands (log_tight hg hs hm ho kp can t thin)

theorem active_log (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (h : Active g slope m o v t) (K : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ∃ c > (0:ℝ), ∃ᶠ j in atTop,
    ∃ z : Sites g slope (m j) p (k+1), t (locate (family g slope) (m j) p z) ≠ 0 ∧
      ∃ σ : Equiv.Perm Axis, ∃ S : Finset (Fin (k+1)), S.Nonempty ∧ (∃ l, l ∉ S) ∧
        c*((m j:ℝ)+2) < bits (m j)^3 * (cleanLine v z σ S K).card := by
  have miss := (lose_iff hm (Nat.succ_pos k)).mpr h.2.2.2.2.1
  have kp : 0 < k := by have := h.1; omega
  by_contra! all
  exact miss (log_tight hg hs hm ho kp h.2.1 t (K := K) all)

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.enough_order
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.order_payment
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.logarithmic_cap
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.bits_small
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.cost_growth
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.many_translates
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.log_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_log

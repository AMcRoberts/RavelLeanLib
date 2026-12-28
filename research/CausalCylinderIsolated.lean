import research.CausalCylinderPopulation
import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodSupport

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half cost unitCost)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}
local notation "L" => ravelLattice g slope N p

def pureWord (d : ℕ) : Letters d := fun _ => none

/-- The isolated insertion and the reflected product have exactly the
specified placements, including the order of the remaining slots. -/
theorem split_anchor (hs : 0 < slope) (hz : 0 < traceNormalization g slope N)
    (i : Fin (k+1)) (σ : Equiv.Perm Axis) (z : Sites g slope N p (k+1))
    (w y : Site L) (hy : permuteSite σ (z i) + w = reflSite y)
    (iy : Interior (half N p) y)
    (others : ∀ j ≠ i, Interior (half N p) (permuteSite σ (z j) + w)) :
    entry g slope (pureWord (k+1)) N p z =
      (pairing g slope N p
        (word g slope N p (fun j : Fin k => permuteSite σ (z (i.succAbove j)) + w))
        (realRead g slope N p none y) : ℂ) := by
  rw [moved_entry hs _ z σ w,pairing,reflForm,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  simp only [pureWord,rotated_anchor hz]
  rw [Fin.prod_univ_succAbove _ i,mul_comm,hy,Complex.ofReal_mul]
  refine congrArg₂ (· * ·) ?_ (real_mir hz (Or.inl rfl) iy U)
  rw [word,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact real_pos hz (Or.inl rfl) (others _ (Fin.succAbove_ne i j)) U

theorem reflected_cost (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N in atTop, ∀ p k, ∀ x : Sites g slope N p k,
      Fits g slope N p x → Function.Injective x →
      cost g slope N p (word g slope N p x) ≤ (unitCost g slope C N p ^ k)^2 := by
  obtain ⟨C,cp,cap⟩ := Recut.moment_ceiling hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [cap,env] with N bound e p k x fit inj
  have h := bound p (k+k) (join x x) (Recut.join_injective fit fit inj inj)
  rw [joined_moment e.2.2.1 fit fit,Complex.norm_real,Real.norm_eq_abs,pow_add,← sq] at h
  exact (le_abs_self _).trans h

def Isolated (p : ℕ) (r : ℝ) (x : Points (k+1)) :=
  ∃ i : Fin (k+1), ∃ a : Axis, HalfArc i p r (along a x)

theorem isolated_cap (hg : g.IsSimple) (hs : 0 < slope)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ N in atTop, ∀ p k, ∀ z : Sites g slope N p (k+1),
      Function.Injective z → Isolated p r (locate (family g slope) N p z) →
      ‖entry g slope (pureWord (k+1)) N p z‖ ≤ unitCost g slope C N p ^ k * A := by
  obtain ⟨C,cp,cap⟩ := reflected_cost hg hs
  obtain ⟨B,bp,plane⟩ := plane_cap hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have price := div_pos bp (pow_pos (half_pos rp) 8)
  refine ⟨C,cp,_,Real.sqrt_pos.mpr price,?_⟩
  filter_upwards [cap,plane,env,(far.atTop_mul_const rp).eventually_ge_atTop 4,
    Recut.coupling_range g hs] with N costBound costPlane ready wide range p k z inj cut
  obtain ⟨i,a,arc⟩ := cut
  rw [along_locate] at arc
  let σ := Equiv.swap timeAxis a
  obtain ⟨w,y,hy,iy,gap,rest⟩ :=
    arc_place (z := fun j => permuteSite σ (z j)) rp wide arc
  let x : Sites g slope N p k := fun j => permuteSite σ (z (i.succAbove j)) + w
  have xi : Function.Injective x := fun _ _ eq =>
    Fin.succAbove_right_injective (inj ((permuteSite σ).injective (add_right_cancel eq)))
  have xf : Fits g slope N p x := fun j => rest _ (Fin.succAbove_ne i j)
  have left := costBound p k x xf xi
  have right := costPlane p y iy none (Or.inl rfl) _ (half_pos rp)
    ((half_lt_self rp).le.trans fit) gap
  have beta : 0 < slope * Real.log ((N:ℝ)+2) :=
    (by norm_num : (0:ℝ) < 2).trans_le (range p).1
  have un : 0 ≤ unitCost g slope C N p := div_nonneg (mul_nonneg cp.le (abs_nonneg _)) beta.le
  rw [split_anchor hs ready.2.2.1 i σ z w y hy iy rest,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg un _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt price.le]
  exact ((optimal_cost hs.le N p (word_cont g slope N p x)).1.2 _
    (real_cont _ _ _ _ none y)).trans
    (mul_le_mul left right (pairing_nonneg hs.le N p (real_cont _ _ _ _ none y)) (sq_nonneg _))


theorem isolate_interval {x : Points (k+1)} {i : Fin (k+1)} {a : Axis}
    {l u : ℝ} (lp : 0 < l) (up : u < 2*((p:ℝ)+1)) (gap : u-l < (p:ℝ)+1)
    (q : ℤ) (place : ∀ j ≠ i, x j a - x i a + q*(2*((p:ℝ)+1)) ∈ Set.Icc l u) :
    ∃ r > (0:ℝ), Isolated p r x := by
  let H := (p:ℝ)+1
  have pos : 0 < H := by unfold H; positivity
  have slide : u-H < l := sub_lt_iff_lt_add.mpr
    ((sub_lt_iff_lt_add.mp gap).trans_eq (add_comm H l))
  have endp : u-H < H := sub_lt_iff_lt_add.mpr ((two_mul H) ▸ up : u < H+H)
  obtain ⟨b,lo,hi⟩ := exists_between
    (show max 0 (u-H) < min l H from max_lt (lt_min lp pos) (lt_min slide endp))
  obtain ⟨bp,s⟩ := max_lt_iff.mp lo
  obtain ⟨bl,bh⟩ := lt_min_iff.mp hi
  have high := sub_lt_iff_lt_add.mp s
  let r := min (min b (H-b)) (min (l-b) (b+H-u))
  have rp : 0 < r := lt_min (lt_min bp (sub_pos.mpr bh))
    (lt_min (sub_pos.mpr bl) (sub_pos.mpr high))
  have parts := le_min_iff.mp (le_refl r)
  obtain ⟨rb,rh⟩ := le_min_iff.mp parts.1
  obtain ⟨rl,ru⟩ := le_min_iff.mp parts.2
  refine ⟨r,rp,i,a,b,rb,le_sub_iff_add_le'.mp rh,fun j ne => ?_⟩
  rw [along_time,along_time]
  exact ⟨q,(le_sub_iff_add_le'.mp rl).trans (place j ne).1,
    (add_le_add_left (place j ne).2 r).trans (le_sub_iff_add_le'.mp ru)⟩

theorem triple_isolated {x : Points 3} (inj : Function.Injective x.ofLp)
    (box : ∀ j a, x j a ∈ Set.Ioo (-((p:ℝ)+1)) ((p:ℝ)+1)) :
    ∃ r > (0:ℝ), Isolated p r x := by
  have diff : ∃ a, x 0 a ≠ x 1 a := by
    by_contra! eq
    exact (by decide : (0:Fin 3) ≠ 1) (inj (by ext a; exact eq a))
  obtain ⟨a,ne⟩ := diff
  let f := fun j : Fin 3 => x j a
  let σ := Tuple.sort f
  let u := f (σ 0)
  let v := f (σ 1)
  let w := f (σ 2)
  have uv : u ≤ v := Tuple.monotone_sort f (by decide : (0:Fin 3) ≤ 1)
  have vw : v ≤ w := Tuple.monotone_sort f (by decide : (1:Fin 3) ≤ 2)
  have bounds (j : Fin 3) : u ≤ f j ∧ f j ≤ w := by
    obtain ⟨b,rfl⟩ := σ.surjective j
    exact ⟨Tuple.monotone_sort f (show 0 ≤ b from Fin.zero_le b),
      Tuple.monotone_sort f (show b ≤ 2 by omega)⟩
  have uw : u < w := lt_of_not_ge fun le => ne (le_antisymm
    ((bounds 0).2.trans (le.trans (bounds 1).1))
    ((bounds 1).2.trans (le.trans (bounds 0).1)))
  let H := (p:ℝ)+1
  have hp : 0 < H := by unfold H; positivity
  have width : w-u < 2*H := by
    rw [two_mul,← sub_neg_eq_add]
    exact sub_lt_sub (box (σ 2) a).2 (box (σ 0) a).1
  by_cases easy : u < v ∧ w-v < H
  · apply isolate_interval (i := σ 0) (a := a) (sub_pos.mpr easy.1) width
      (by rw [sub_sub_sub_cancel_right]; exact easy.2) 0
    intro j neq
    obtain ⟨b,rfl⟩ := σ.surjective j
    have bpos : b ≠ 0 := fun e => neq (congrArg σ e)
    rw [Int.cast_zero,zero_mul,add_zero]
    exact ⟨sub_le_sub_right (Tuple.monotone_sort f (show 1 ≤ b by omega)) u,
      sub_le_sub_right (bounds (σ b)).2 u⟩
  have strict : v < w := lt_of_not_ge fun le =>
    easy ⟨uw.trans_le le,(sub_nonpos.mpr le).trans_lt hp⟩
  have small : v-u < H := by
    by_contra! large
    have lt : u < v := sub_pos.mp (hp.trans_le large)
    have other := le_of_not_gt fun h => easy ⟨lt,h⟩
    apply width.not_ge
    rw [two_mul,← sub_add_sub_cancel w v u]
    exact add_le_add other large
  have pos : 0 < u-w + 2*H := by
    rw [← neg_sub w u,neg_add_eq_sub]
    exact sub_pos.mpr width
  have fit : v-w + 2*H < 2*H := add_lt_of_neg_left _ (sub_neg.mpr strict)
  apply isolate_interval (i := σ 2) (a := a) pos fit
    (by rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]; exact small) 1
  intro j neq
  obtain ⟨b,rfl⟩ := σ.surjective j
  have blt : b ≠ 2 := fun e => neq (congrArg σ e)
  rw [Int.cast_one,one_mul]
  exact ⟨add_le_add_left (sub_le_sub_right (bounds (σ b)).1 w) _,
    add_le_add_left (sub_le_sub_right (Tuple.monotone_sort f (show b ≤ 1 by omega)) w) _⟩


theorem shrink_isolated {x : Points (k+1)} {r s : ℝ} (le : s ≤ r)
    (h : Isolated p r x) : Isolated p s x := by
  obtain ⟨i,a,h⟩ := h
  have c : AnyCut (pureWord _) i p r x := ⟨a,Or.inr rfl,h⟩
  obtain ⟨b,_,cut⟩ := cut_shrink le c
  exact ⟨i,b,cut⟩

theorem common_clearance {t : WilsonFamily.SeparatedTest (k+1)}
    (all : ∀ x ∈ tsupport t, ∃ r > (0:ℝ), Isolated p r x) :
    ∃ r > (0:ℝ), r ≤ traceRadius ∧ ∀ x ∈ tsupport t, Isolated p r x := by
  apply t.hasCompactSupport.isCompact.induction_on
    (p := fun s => ∃ r > (0:ℝ), r ≤ traceRadius ∧ ∀ x ∈ s, Isolated p r x)
  · exact ⟨traceRadius,radius_pos,le_rfl,by simp⟩
  · rintro s u sub ⟨r,rp,fit,h⟩
    exact ⟨r,rp,fit,fun x hx => h x (sub hx)⟩
  · rintro s u ⟨r,rp,fit,h⟩ ⟨a,ap,_,other⟩
    refine ⟨min r a,lt_min rp ap,(min_le_left _ _).trans fit,fun x hx => ?_⟩
    exact hx.elim (fun e => shrink_isolated (min_le_left _ _) (h x e))
      (fun e => shrink_isolated (min_le_right _ _) (other x e))
  · intro x hx
    obtain ⟨r,rp,i,a,arc⟩ := all x hx
    have c : AnyCut (pureWord _) i p r x := ⟨a,Or.inr rfl,arc⟩
    refine ⟨{y | AnyCut (pureWord _) i p (r/2) y},
      mem_nhdsWithin_of_mem_nhds (cut_near rp c),
      min (r/2) traceRadius,lt_min (half_pos rp) radius_pos,min_le_right _ _,?_⟩
    rintro y ⟨b,_,h⟩
    exact shrink_isolated (min_le_left _ _) ⟨i,b,h⟩

theorem triple_clearance {t : WilsonFamily.SeparatedTest 3}
    (fit : (family g slope).suitable p t) :
    ∃ r > (0:ℝ), r ≤ traceRadius ∧ ∀ x ∈ tsupport t, Isolated p r x := by
  apply common_clearance
  intro x hx
  exact triple_isolated (t.tsupport_subset hx) ((box_iff g slope t p).mp fit x hx)


def coupling (slope : ℝ) (N : ℕ) := slope * Real.log ((N:ℝ)+2)

theorem orbit_product (D β C S M A : ℝ) (dp : 0 < D) (bp : 0 < β) (k : ℕ) :
    β^k * ((M * D⁻¹^(4*k)) * ((C*S/β)^k * A)) =
      M * (C * (S/D^4))^k * A := by
  rw [inv_pow,pow_mul,div_pow,mul_pow C,mul_pow C,div_pow]
  field_simp

/-- Even after combining all simultaneous translates of a relative
placement, the power of the coupling is paid for every other slot. -/
theorem isolated_orbit (hg : g.IsSimple) (hs : 0 < slope)
    (t : WilsonFamily.SeparatedTest (k+1)) {r : ℝ} (rp : 0 < r)
    (fit : r ≤ traceRadius) (clear : ∀ x ∈ tsupport t, Isolated p r x) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ z : Sites g slope N p k,
      coupling slope N ^ k * ‖signalAt g slope (pureWord (k+1)) t N p z‖ ≤ B := by
  obtain ⟨C,cp,A,ap,cap⟩ := isolated_cap hg hs rp fit
  obtain ⟨K,kp,scaleBound⟩ := scale_bounds hg hs
  obtain ⟨M,mn,test⟩ := Recut.test_bounded t
  let V := (2*((p:ℝ)+1))^4 * (M+1)
  have vp : 0 < V := by unfold V; positivity
  refine ⟨V * (C*Real.sqrt K)^k * A,by positivity,?_⟩
  filter_upwards [cap,scaleBound,Recut.coupling_range g hs] with N bound sc beta z
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have bp : 0 < coupling slope N := (by norm_num : (0:ℝ) < 2).trans_le (beta p).1
  rw [signalAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (orbit_nn _ _ _ _ _ _)]
  by_cases nz : orbitWeight g slope t N p z = 0
  · rw [nz,zero_mul,mul_zero]
    positivity
  obtain ⟨inj,x,live⟩ := supported nz
  let w := fun i => traceOffsets z i + x
  have wi : Function.Injective w := fun _ _ h => inj (add_right_cancel h)
  have shift : entry g slope (pureWord (k+1)) N p w =
      entry g slope (pureWord (k+1)) N p (traceOffsets z) :=
    moment_translate hs N p (basis ∘ pureWord (k+1)) (traceOffsets z) x
  rw [← shift]
  have hi := bound p k w wi (clear _ (subset_tsupport _ live))
  have lo := orbit_cap g slope t (B := M+1)
    (fun y => (test y).trans (le_add_of_nonneg_right zero_le_one)) N p z
  have paid : |scale g slope N p| / D^4 ≤ Real.sqrt K := by
    apply (div_le_iff₀ (pow_pos dp 4)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt kp.le,← pow_mul]
    exact (sc p).2.2.2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul lo hi (norm_nonneg _) (by positivity))
    (pow_nonneg bp.le k)).trans ?_
  refine (orbit_product D _ C |scale g slope N p| V A dp bp k).trans_le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left paid cp.le) _) vp.le) ap.le

theorem triple_orbit (hg : g.IsSimple) (hs : 0 < slope)
    {t : WilsonFamily.SeparatedTest 3} (box : (family g slope).suitable p t) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ z : Sites g slope N p 2,
      coupling slope N ^ 2 * ‖signalAt g slope (pureWord 3) t N p z‖ ≤ B := by
  obtain ⟨r,rp,fit,clear⟩ := triple_clearance box
  exact isolated_orbit hg hs t rp fit clear

theorem triple_charge (hg : g.IsSimple) (hs : 0 < slope)
    {t : WilsonFamily.SeparatedTest 3} (box : (family g slope).suitable p t) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ Z : Finset (Sites g slope N p 2),
      coupling slope N ^ 2 * ‖∑ z ∈ Z, signalAt g slope (pureWord 3) t N p z‖ ≤
        (Z.card:ℝ) * B := by
  obtain ⟨B,bp,bound⟩ := triple_orbit hg hs box
  refine ⟨B,bp,?_⟩
  filter_upwards [bound] with N cap Z
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun z _ => cap z)).trans_eq (by
    rw [Finset.sum_const,nsmul_eq_mul])


def largeRelative (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest 3)
    (K N p : ℕ) :=
  (Finset.univ : Finset (Sites g slope N p 2)).filter fun z =>
    (K:ℝ) < ‖entry g slope (pureWord 3) N p (traceOffsets z)‖ ∧
    orbitWeight g slope t N p z ≠ 0

variable {m o : ℕ → ℕ}

/-- Every failed tightness test forces many distinct relative placements
at a suitable fixed volume, for each threshold chosen in advance. -/
theorem triple_growth (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    {t : WilsonFamily.SeparatedTest 3} (bad : ¬ Tight g slope m o (pureWord 3) t)
    (K : ℕ) :
    ∃ p, (family g slope).suitable p t ∧ ∃ c > (0:ℝ),
      ∃ᶠ j in atTop, c * coupling slope (m j)^2 <
        ((largeRelative g slope t K (m j) p).card : ℝ) := by
  obtain ⟨ε,ep,loss⟩ := relative_loss hs hm (by decide : 0 < 2) bad
  have witness : ∃ p, (family g slope).suitable p t ∧
      ∃ᶠ j in atTop, OrbitBite g slope (pureWord 3) t ε 1 K (m j) p := by
    rcases loss with ⟨p,fit,h⟩|h
    · exact ⟨p,fit,h _ one_pos K⟩
    obtain ⟨l,hits,box⟩ := ((h _ one_pos K).and_eventually
      (box_eventually (Bands.probe t) ho)).exists
    exact ⟨o l,(box_iff g slope t _).mpr box,hits⟩
  obtain ⟨p,fit,hits⟩ := witness
  obtain ⟨B,bp,charge⟩ := triple_charge hg hs fit
  refine ⟨p,fit,ε/B,div_pos ep bp,?_⟩
  apply (hits.and_eventually (hm.tendsto_atTop.eventually
    (charge.and (Recut.coupling_range g hs)))).mono
  rintro j ⟨⟨Z,hot,_,signal⟩,cap,range⟩
  have pos : 0 < coupling slope (m j) :=
    (by norm_num : (0:ℝ) < 2).trans_le (range p).1
  let R := largeRelative g slope t K (m j) p
  have h : (∑ z ∈ Z, signalAt g slope (pureWord 3) t (m j) p z) =
      ∑ z ∈ Z ∩ R, signalAt g slope (pureWord 3) t (m j) p z := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun z mem miss => ?_
    have zero : orbitWeight g slope t (m j) p z = 0 := by
      by_contra nz
      exact miss (Finset.mem_inter.mpr ⟨mem,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hot z mem).1,nz⟩⟩)
    rw [signalAt,zero,Complex.ofReal_zero,zero_mul]
  rw [h] at signal
  rw [div_mul_eq_mul_div,div_lt_iff₀ bp,mul_comm ε]
  exact (mul_lt_mul_of_pos_left signal (pow_pos pos 2)).trans_le
    ((cap _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) bp.le))

theorem sparse_triple_bands (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o)
    {t : WilsonFamily.SeparatedTest 3} (K : ℕ)
    (sparse : ∀ p, (family g slope).suitable p t → ∀ c > (0:ℝ),
      ∀ᶠ j in atTop, ((largeRelative g slope t K (m j) p).card : ℝ) ≤
        c * coupling slope (m j)^2) :
    WordBudget.ScalarTails g slope m o (pureWord 3) t ∧
    WordBudget.GroupedBands g slope m o (pureWord 3) t := by
  apply tight_bands
  by_contra bad
  obtain ⟨p,fit,c,cp,many⟩ := triple_growth hg hs hm ho bad K
  obtain ⟨_,big,small⟩ := (many.and_eventually (sparse p fit c cp)).exists
  exact big.not_ge small

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.split_anchor

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.reflected_cost

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.isolated_cap

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.triple_clearance

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.isolated_orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.triple_charge

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.triple_growth

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.sparse_triple_bands

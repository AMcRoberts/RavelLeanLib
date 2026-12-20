import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingParent
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingTransport

/-! # The actual unrecovered mass on each original Wilson edge

The logarithmic price and the charge left after maximal coupling differ
by an absolutely summable collar. All comparisons use the same cut
and the same spectral probability for both signs.
-/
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

namespace Transport

def unpaired (ρ : Measure ℝ) (n : ℕ) :=
  max 0 (retainedMass ρ n (n+1) - clockMass n (n+1))

/-- Use the same maximal matching in every finite sum. -/
theorem simultaneous (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0) :
    ∃ P : ∀ n, Pairing ρ n (n+1), ∀ n,
      (∀ Q : Pairing ρ n (n+1), Q.mass ≤ (P n).mass) ∧
      demand ρ n (n+1) - (P n).mass = unpaired ρ n := by
  choose P h using fun n : ℕ => residual cut nz (Nat.le_succ n)
  exact ⟨P,h⟩

theorem logarithmic_collar {x y : ℝ} (xp : 0 < x) (xm : x ≤ 1) (yp : 0 < y) :
    0 ≤ max 0 (Real.log x - Real.log y) - max 0 (x-y) ∧
    max 0 (Real.log x - Real.log y) - max 0 (x-y) ≤ (-Real.log y)^2 := by
  by_cases le : x ≤ y
  · rw [max_eq_left (sub_nonpos.mpr (Real.log_le_log xp le)),
      max_eq_left (sub_nonpos.mpr le),sub_self]
    exact ⟨le_rfl,sq_nonneg _⟩
  have yx := (not_le.mp le).le
  have order := Real.log_le_log yp yx
  have xn := Real.log_nonpos xp.le xm
  have yn := order.trans xn
  have u := Real.log_le_sub_one_of_pos (div_pos xp yp)
  have v := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div xp.ne' yp.ne'] at u
  rw [Real.log_div yp.ne' xp.ne'] at v
  have a := mul_le_mul_of_nonneg_right u yp.le
  have b := mul_le_mul_of_nonneg_right v xp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ yp.ne',one_mul] at a
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ xp.ne',one_mul] at b
  rw [max_eq_right (sub_nonneg.mpr order),max_eq_right (sub_nonneg.mpr yx)]
  constructor
  · linarith only [b,mul_le_of_le_one_right (sub_nonneg.mpr order) xm]
  · have h := Real.log_le_sub_one_of_pos yp
    have t := mul_le_mul (show 1-y ≤ -Real.log y by linarith only [h])
      (show Real.log x - Real.log y ≤ -Real.log y by linarith only [xn])
      (sub_nonneg.mpr order) (neg_nonneg.mpr yn)
    linarith only [a,t]

theorem edge_collar (_C : Record A W S row base rows) (hs : 0 < slope)
    (nz : S.spectrum ≠ 0) (fit : radius i ≤ traceRadius) :
    0 ≤ excess S.spectrum i - unpaired S.spectrum i ∧
    excess S.spectrum i - unpaired S.spectrum i ≤ 128 * tick i := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have rp := radius_positive i
  have sp := radius_positive (i+1)
  have le := radius_anti (Nat.le_succ i)
  have wp := zoomWeight_pos rp (fit.trans_lt radius_lt)
  have v := zoomWeight_pos sp ((le.trans fit).trans_lt radius_lt)
  have y := div_pos v wp
  have ord := (limit_order S.pair.axial hs sp le).2
  rw [read _ rp,read _ sp] at ord
  have h := logarithmic_collar (div_pos (read_pos cut nz rp) (read_pos cut nz sp))
    ((div_le_one (read_pos cut nz sp)).mpr ord) y
  have price : -Real.log (zoomWeight (radius (i+1)) / zoomWeight (radius i)) =
      clockPrice i := by rw [Real.log_div v.ne' wp.ne',neg_sub,clockPrice]
  have nn : 0 ≤ clockPrice i := by
    unfold clockPrice
    exact sub_nonneg.mpr (Real.log_le_log v (zoomWeight_mono sp le fit))
  have l := zero_lt_one.trans_le (depth_one (le.trans fit))
  have hi : clockPrice i ≤ 8*radius i :=
    (clock_upper fit).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (mul_nonneg (by norm_num) (inv_pos.mpr l).le)) rp.le)
  have rat : radius i ≤ 2*radius (i+1) := by
    unfold radius
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [price] at h
  rw [excess,unpaired,retained_exact cut hn nz,clockMass]
  refine ⟨h.1,h.2.trans ((pow_le_pow_left₀ nn hi 2).trans ?_)⟩
  rw [tick_eq]
  linarith only [mul_le_mul_of_nonneg_left rat rp.le]

theorem summable_collar (C : Record A W S row base rows) (hs : 0 < slope)
    (nz : S.spectrum ≠ 0) (fit : radius i ≤ traceRadius) :
    Summable (fun k => excess S.spectrum (i+k) - unpaired S.spectrum (i+k)) ∧
    (∑' k, (excess S.spectrum (i+k) - unpaired S.spectrum (i+k))) ≤ 128*radius i := by
  have point (k) := edge_collar C hs nz ((radius_anti (Nat.le_add_right i k)).trans fit)
  have b (K : ℕ) :
      (∑ k ∈ Finset.range K, (excess S.spectrum (i+k) - unpaired S.spectrum (i+k))) ≤
        128*radius i := by
    apply (Finset.sum_le_sum (s := Finset.range K) (fun k _ => (point k).2)).trans
    rw [← Finset.mul_sum]
    have e : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
      simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
    rw [e]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (radius_positive _).le) (by norm_num)
  have pay := summable_of_sum_range_le (fun k => (point k).1) b
  exact ⟨pay,le_of_tendsto pay.hasSum.tendsto_sum_nat (Eventually.of_forall b)⟩

theorem physical_series (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
      S.spectrum ≠ 0 ∧ Summable (fun k => unpaired S.spectrum (i+k)) := by
  rw [exact_cost C hs fit]
  constructor
  · rintro ⟨nz,p⟩
    refine ⟨nz,?_⟩
    simpa only [sub_sub_cancel] using p.sub (summable_collar C hs nz fit).1
  · rintro ⟨nz,p⟩
    refine ⟨nz,?_⟩
    simpa only [sub_add_cancel] using (summable_collar C hs nz fit).1.add p

/-- The vacuum contribution is included on both occurrences before
taking a quotient. This removes the zero-denominator exception from
the passage through the two grid limits. -/
def joined (X : ℝ → ℝ) (n : ℕ) :=
  max 0 (clockPrice n + Real.log (1+X (radius n)) - Real.log (1+X (radius (n+1))))

theorem joined_fixed (_C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (K : ℕ) :
    Tendsto (fun a => ∑ k ∈ Finset.range K, joined (UV.sample g slope m o a) (i+k))
      nested (𝓝 (∑ k ∈ Finset.range K, joined S.timeRead (i+k))) := by
  have each (n) (le : i ≤ n) :
      Tendsto (fun a => Real.log (1+UV.sample g slope m o a (radius n))) nested
        (𝓝 (Real.log (1+S.timeRead (radius n)))) := by
    have p := (limit_order S.pair.axial hs (radius_positive n) le_rfl).1
    exact ((UV.fixed S.pair.axial (radius_positive n)
      ((radius_anti le).trans_lt (fit.trans_lt radius_lt))).const_add 1).log
      (by linarith)
  apply tendsto_finsetSum
  intro k _
  exact tendsto_const_nhds.max (((each (i+k) (by omega)).const_add _).sub
    (each (i+k+1) (by omega)))

def vacuumPrice (ρ : Measure ℝ) (n : ℕ) :=
  Real.log (1+energyRead ρ (radius n)) - Real.log (energyRead ρ (radius n))

theorem vacuum_cost (_C : Record A W S row base rows) (hs : 0 < slope)
    (nz : S.spectrum ≠ 0) (fit : radius i ≤ traceRadius) :
    0 ≤ joined S.timeRead i - excess S.spectrum i ∧
      joined S.timeRead i - excess S.spectrum i ≤
        vacuumPrice S.spectrum i - vacuumPrice S.spectrum (i+1) := by
  obtain ⟨cut,hn,_,_,eq,_⟩ := S.pair.spectral
  have x := read_pos cut nz (radius_positive i)
  have y := read_pos cut nz (radius_positive (i+1))
  have le := radius_anti (Nat.le_succ i)
  have order := (limit_order S.pair.axial hs (radius_positive (i+1)) le).2
  rw [eq _ (radius_positive i),eq _ (radius_positive (i+1))] at order
  have r := zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)
  have t := zoomWeight_pos (radius_positive (i+1)) (le.trans_lt (fit.trans_lt radius_lt))
  have v : vacuumPrice S.spectrum (i+1) ≤ vacuumPrice S.spectrum i := by
    unfold vacuumPrice
    rw [← Real.log_div (by positivity) y.ne',← Real.log_div (by positivity) x.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ y x]
    linarith
  rw [joined,eq _ (radius_positive i),eq _ (radius_positive (i+1)),excess,
    retained_exact cut hn nz,clockMass,Real.log_div x.ne' y.ne',
    Real.log_div t.ne' r.ne',clockPrice]
  unfold vacuumPrice at v ⊢
  constructor
  · apply sub_nonneg.mpr
    exact max_le_max le_rfl (by linarith only [v])
  · rw [sub_le_iff_le_add]
    apply max_le
    · exact add_nonneg (sub_nonneg.mpr v) (le_max_left _ _)
    · apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
      exact le_of_eq (by ring)

theorem vacuum_series (C : Record A W S row base rows) (hs : 0 < slope)
    (nz : S.spectrum ≠ 0) (fit : radius i ≤ traceRadius) :
    Summable (fun k => joined S.timeRead (i+k) - excess S.spectrum (i+k)) := by
  have each (k) := vacuum_cost C hs nz ((radius_anti (Nat.le_add_right i k)).trans fit)
  refine summable_of_sum_range_le (fun k => (each k).1)
    (show ∀ K, (∑ k ∈ Finset.range K, (joined S.timeRead (i+k) -
      excess S.spectrum (i+k))) ≤ vacuumPrice S.spectrum i from ?_)
  intro K
  have h := Finset.sum_le_sum (s := Finset.range K) (fun k _ => (each k).2)
  have tel := Finset.sum_range_sub' (fun k => vacuumPrice S.spectrum (i+k)) K
  simp only [Nat.add_assoc,Nat.add_zero] at h tel
  rw [tel] at h
  obtain ⟨cut,_⟩ := S.pair.spectral
  exact h.trans (sub_le_self _ (sub_nonneg.mpr (Real.log_le_log
    (read_pos cut nz (radius_positive _)) (le_add_of_nonneg_left zero_le_one))))

/-- Unlike the individual log ratios this identity covers a completely
vanishing temporal marginal. -/
theorem joined_iff (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
      Summable (fun k => joined S.timeRead (i+k)) := by
  by_cases nz : S.spectrum = 0
  · rw [waiting_cost_iff C hs fit]
    obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
    have z (k) : S.timeRead (radius k) = 0 := by
      rw [read _ (radius_positive _),nz,energyRead,integral_zero_measure]
    have eq : debit C.law i = fun k => joined S.timeRead (i+k) := by
      funext k
      rw [debit,observed,size_eq C,z,if_neg (not_lt.mpr (radius_positive _).le),
        joined,z,z]
      simp
    rw [eq]
  rw [exact_cost C hs fit,and_iff_right nz]
  have pay := vacuum_series C hs nz fit
  constructor
  · intro h
    simpa only [sub_add_cancel] using pay.add h
  · intro h
    simpa only [sub_sub_cancel] using h.sub pay

/-- A single simultaneous raw-grid cut, retaining all original odd
addresses. No separate assumption that a positive signal survives. -/
theorem forced_grid (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (miss : ¬ BddAbove (Set.range (costAt C.law i)))
    (B : ℝ) (s : ℕ) :
    ∃ K, ∀ᶠ a in nested, B <
      ∑ k ∈ Finset.range K, joined (UV.sample g slope m o a) (i+s+k) := by
  have sm := (radius_anti (Nat.le_add_right i s)).trans fit
  have tail : ¬ Summable (fun k => joined S.timeRead (i+s+k)) := by
    intro h
    apply miss
    apply (joined_iff C hs fit).mpr
    apply (summable_nat_add_iff s).mp
    simpa only [Nat.add_assoc,Nat.add_comm s] using h
  have high : ∃ K, B < ∑ k ∈ Finset.range K, joined S.timeRead (i+s+k) := by
    by_contra! low
    exact tail (summable_of_sum_range_le (fun _ => le_max_left _ _) low)
  obtain ⟨K,hK⟩ := high
  exact ⟨K,(joined_fixed C hs sm K).eventually (lt_mem_nhds hK)⟩

/-- The relative boundary on the actual Wilson row is a product over
two disjoint endpoint sets. Adjacent selected edges contribute only
their outside endpoints. -/
def logRead (X : ℝ → ℝ) (i : ℕ) :=
  Real.log (zoomWeight (radius i)) + Real.log (1+X (radius i))

def selected (X : ℝ → ℝ) (s K : ℕ) :=
  (Finset.range K).filter (fun j => logRead X (s+j+1) < logRead X (s+j))

def starts (X : ℝ → ℝ) (s K : ℕ) :=
  selected X s K \ (selected X s K).image Nat.succ

def stops (X : ℝ → ℝ) (s K : ℕ) :=
  (selected X s K).image Nat.succ \ selected X s K

theorem grouped (X : ℝ → ℝ) (s K : ℕ) :
    (∑ k ∈ Finset.range K, joined X (s+k)) =
      (∑ j ∈ starts X s K, logRead X (s+j)) -
      ∑ j ∈ stops X s K, logRead X (s+j) := by
  classical
  let V := fun j => logRead X (s+j)
  let T := selected X s K
  let U := T.image Nat.succ
  have selectEq : (∑ k ∈ Finset.range K, joined X (s+k)) =
      ∑ k ∈ T, (V k - V (k+1)) := by
    unfold T selected
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    have step : joined X (s+k) = max 0 (V k - V (k+1)) := by
      unfold joined clockPrice V logRead
      rw [← Nat.add_assoc]
      congr 1
      ring
    rw [step]
    split
    · rename_i h
      exact max_eq_right (sub_nonneg.mpr (by simpa only [V,Nat.add_assoc] using h.le))
    · rename_i h
      exact max_eq_left (sub_nonpos.mpr (by simpa only [V,Nat.add_assoc] using le_of_not_gt h))
  rw [selectEq,Finset.sum_sub_distrib]
  have img : ∑ j ∈ U, V j = ∑ j ∈ T, V (j+1) := by
    unfold U
    exact Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)
  rw [← img]
  change _ = (∑ j ∈ T \ U, V j) - ∑ j ∈ U \ T, V j
  have a := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := U)) (f := V)
  have b := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := U)) (f := V)
  have l : T \ (T ∩ U) = T \ U := by ext; simp
  have r : U \ (T ∩ U) = U \ T := by ext; simp
  rw [l] at a
  rw [r] at b
  linarith only [a,b]

theorem endpoints_disjoint (X : ℝ → ℝ) (s K : ℕ) :
    Disjoint (starts X s K) (stops X s K) := by
  exact Finset.disjoint_left.mpr fun _ hj hk =>
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hj).1

theorem endpoints_equal_card (X : ℝ → ℝ) (s K : ℕ) :
    (starts X s K).card = (stops X s K).card := by
  let T := selected X s K
  let U := T.image Nat.succ
  have eq : U.card = T.card := Finset.card_image_of_injective _ Nat.succ_injective
  have l := Finset.card_sdiff_add_card_inter T U
  have r := Finset.card_sdiff_add_card_inter U T
  rw [Finset.inter_comm U T] at r
  change (T \ U).card = (U \ T).card
  omega

/-- Every retained endpoint is an original odd-address read. The
normalization is removed once from the two equal-cardinality ends. -/
def rawEnd (g : GaugeGroup) (slope : ℝ) (N p k : ℕ) :=
  Real.log (zoomWeight (radius k)) +
    Real.log (envelope g slope N p + raw g slope N p (oddAddress N (radius k)))

theorem rawEnds (hg : g.IsSimple) (hs : 0 < slope)
    (_C : Record A W S row base rows) (fit : radius i ≤ traceRadius) (K : ℕ) :
    ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let X := UV.sample g slope m o a
      (∑ k ∈ Finset.range K, joined X (i+k)) =
        (∑ j ∈ starts X i K, rawEnd g slope N p (i+j)) -
          ∑ j ∈ stops X i K, rawEnd g slope N p (i+j) := by
  obtain ⟨_,_,env⟩ := scale_bounds hg hs
  have good (j : ℕ) : ∀ᶠ a in nested, -1 < UV.sample g slope m o a (radius (i+j)) := by
    have le := (limit_order S.pair.axial hs (radius_positive (i+j)) le_rfl).1
    have sm := (radius_anti (Nat.le_add_right i j)).trans_lt (fit.trans_lt radius_lt)
    exact (UV.fixed S.pair.axial (radius_positive _) sm).eventually (lt_mem_nhds (by linarith))
  filter_upwards [(S.pair.axial.meshMono.tendsto_atTop.comp nested_mesh).eventually env,
    (eventually_all_finset (Finset.range (K+1))).mpr (fun j _ => good j)] with a valid full
  intro N p X
  have ep : 0 < envelope g slope N p := (valid p).2.1
  have same (j : ℕ) (hj : j < K+1) :
      logRead X (i+j) = rawEnd g slope N p (i+j) - Real.log (envelope g slope N p) := by
    have norm : 1+X (radius (i+j)) =
        (envelope g slope N p + raw g slope N p (oddAddress N (radius (i+j)))) /
          envelope g slope N p := by
      change 1+scale g slope N p ^ 2 * raw g slope N p (oddAddress N (radius (i+j))) = _
      rw [scale,inv_pow,Real.sq_sqrt ep.le]
      field_simp
    have h : -1 < X (radius (i+j)) := full j (Finset.mem_range.mpr hj)
    have z : envelope g slope N p + raw g slope N p (oddAddress N (radius (i+j))) ≠ 0 := by
      intro e
      rw [e,zero_div] at norm
      linarith
    unfold logRead rawEnd
    rw [norm,Real.log_div z ep.ne']
    ring
  have pay (T : Finset ℕ) (small : ∀ j ∈ T, j < K+1) :
      (∑ j ∈ T, logRead X (i+j)) =
        (∑ j ∈ T, rawEnd g slope N p (i+j)) - T.card • Real.log (envelope g slope N p) := by
    rw [← Finset.sum_const,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj => same j (small j hj))
  have l (j) (h : j ∈ starts X i K) : j < K+1 :=
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).trans (Nat.lt_succ_self _)
  have r (j) (h : j ∈ stops X i K) : j < K+1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
    exact Nat.succ_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
  rw [grouped,pay _ l,pay _ r,endpoints_equal_card]
  ring

/-- The same finite orders and separated endpoints suffice in either
direction. No grid-dependent choice of the horizon is permitted. -/
def endCharge (g : GaugeGroup) (slope : ℝ) (N p i K : ℕ) :=
  let X := atTime g slope N p
  (∑ j ∈ starts X i K, rawEnd g slope N p (i+j)) -
    ∑ j ∈ stops X i K, rawEnd g slope N p (i+j)

theorem end_limit (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) (K : ℕ) :
    Tendsto (fun a : ℕ × ℕ => endCharge g slope (m a.2) (o a.1) i K)
      nested (𝓝 (∑ k ∈ Finset.range K, joined S.timeRead (i+k))) := by
  refine (joined_fixed C hs fit K).congr' ?_
  exact rawEnds hg hs C fit K

theorem all_endpoints (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
      ∃ B : ℝ, ∀ K, ∃ᶠ a in nested, endCharge g slope (m a.2) (o a.1) i K ≤ B := by
  rw [joined_iff C hs fit]
  constructor
  · intro pay
    refine ⟨(∑' k, joined S.timeRead (i+k))+1,fun K => ?_⟩
    have hi := pay.sum_le_tsum (Finset.range K)
      (fun k _ => show 0 ≤ joined S.timeRead (i+k) from le_max_left _ _)
    exact ((end_limit hg hs C fit K).eventually
      (gt_mem_nhds (hi.trans_lt (lt_add_one _)))).mono
        (fun _ h => le_of_lt h) |>.frequently
  · rintro ⟨B,cap⟩
    apply summable_of_sum_range_le (fun _ => le_max_left _ _)
      (show ∀ K, ∑ k ∈ Finset.range K, joined S.timeRead (i+k) ≤ B from ?_)
    intro K
    by_contra! h
    obtain ⟨_,low,high⟩ := ((cap K).and_eventually
      ((end_limit hg hs C fit K).eventually (lt_mem_nhds h))).exists
    exact high.not_ge low

theorem fixed_ends (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (miss : ¬ BddAbove (Set.range (costAt C.law i))) (B : ℝ) (s : ℕ) :
    ∃ K, ∀ᶠ a in nested, B < endCharge g slope (m a.2) (o a.1) (i+s) K := by
  obtain ⟨K,high⟩ := forced_grid C hs fit miss B s
  refine ⟨K,?_⟩
  have small := (radius_anti (Nat.le_add_right i s)).trans fit
  filter_upwards [high,rawEnds hg hs C small K] with a expensive eq
  exact expensive.trans_eq eq
theorem price_at_fixed_ends (hg : g.IsSimple) (hs : 0 < slope)
    (_C : Record A W S row base rows) (fit : radius i ≤ traceRadius) (K : ℕ)
    (P Q : Finset ℕ) (sameCount : P.card = Q.card)
    (smallP : ∀ j ∈ P, j < K+1) (smallQ : ∀ j ∈ Q, j < K+1) :
    ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let X := UV.sample g slope m o a
      (∑ j ∈ P, logRead X (i+j)) - (∑ j ∈ Q, logRead X (i+j)) =
        (∑ j ∈ P, rawEnd g slope N p (i+j)) -
          ∑ j ∈ Q, rawEnd g slope N p (i+j) := by
  obtain ⟨_,_,env⟩ := scale_bounds hg hs
  have good (j : ℕ) : ∀ᶠ a in nested, -1 < UV.sample g slope m o a (radius (i+j)) := by
    have le := (limit_order S.pair.axial hs (radius_positive (i+j)) le_rfl).1
    have sm := (radius_anti (Nat.le_add_right i j)).trans_lt (fit.trans_lt radius_lt)
    exact (UV.fixed S.pair.axial (radius_positive _) sm).eventually (lt_mem_nhds (by linarith))
  filter_upwards [(S.pair.axial.meshMono.tendsto_atTop.comp nested_mesh).eventually env,
    (eventually_all_finset (Finset.range (K+1))).mpr (fun j _ => good j)] with a valid full
  intro N p X
  have ep : 0 < envelope g slope N p := (valid p).2.1
  have same (j : ℕ) (hj : j < K+1) :
      logRead X (i+j) = rawEnd g slope N p (i+j) - Real.log (envelope g slope N p) := by
    have norm : 1+X (radius (i+j)) =
        (envelope g slope N p + raw g slope N p (oddAddress N (radius (i+j)))) /
          envelope g slope N p := by
      change 1+scale g slope N p ^ 2 * raw g slope N p (oddAddress N (radius (i+j))) = _
      rw [scale,inv_pow,Real.sq_sqrt ep.le]
      field_simp
    have h : -1 < X (radius (i+j)) := full j (Finset.mem_range.mpr hj)
    have z : envelope g slope N p + raw g slope N p (oddAddress N (radius (i+j))) ≠ 0 := by
      intro e
      rw [e,zero_div] at norm
      linarith
    unfold logRead rawEnd
    rw [norm,Real.log_div z ep.ne']
    ring
  have pay (T : Finset ℕ) (small : ∀ j ∈ T, j < K+1) :
      (∑ j ∈ T, logRead X (i+j)) =
        (∑ j ∈ T, rawEnd g slope N p (i+j)) - T.card • Real.log (envelope g slope N p) := by
    rw [← Finset.sum_const,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj => same j (small j hj))
  rw [pay P smallP,pay Q smallQ,sameCount]
  ring

theorem fixed_roster (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (miss : ¬ BddAbove (Set.range (costAt C.law i))) (B : ℝ) (s : ℕ) :
    ∃ K, ∃ P Q : Finset ℕ, Disjoint P Q ∧ P.card = Q.card ∧
      (∀ j ∈ P ∪ Q, j < K+1) ∧
      ∀ᶠ a in nested, B <
        (∑ j ∈ P, rawEnd g slope (m a.2) (o a.1) (i+s+j)) -
        ∑ j ∈ Q, rawEnd g slope (m a.2) (o a.1) (i+s+j) := by
  have sm := (radius_anti (Nat.le_add_right i s)).trans fit
  have tail : ¬ Summable (fun k => joined S.timeRead (i+s+k)) := by
    intro h
    apply miss
    apply (joined_iff C hs fit).mpr
    apply (summable_nat_add_iff s).mp
    simpa only [Nat.add_assoc,Nat.add_comm s] using h
  have high : ∃ K, B < ∑ k ∈ Finset.range K, joined S.timeRead (i+s+k) := by
    by_contra! low
    exact tail (summable_of_sum_range_le (fun _ => le_max_left _ _) low)
  obtain ⟨K,hK⟩ := high
  rw [grouped] at hK
  let P := starts S.timeRead (i+s) K
  let Q := stops S.timeRead (i+s) K
  have sameCount : P.card = Q.card := endpoints_equal_card _ _ _
  have l (j) (h : j ∈ P) : j < K+1 :=
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).trans (Nat.lt_succ_self _)
  have r (j) (h : j ∈ Q) : j < K+1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
    exact Nat.succ_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
  refine ⟨K,P,Q,endpoints_disjoint _ _ _,sameCount,fun j hj =>
    (Finset.mem_union.mp hj).elim (l j) (r j),?_⟩
  have lim (T : Finset ℕ) :
      Tendsto (fun a => ∑ j ∈ T, logRead (UV.sample g slope m o a) (i+s+j))
        nested (𝓝 (∑ j ∈ T, logRead S.timeRead (i+s+j))) := by
    apply tendsto_finsetSum
    intro j _
    have nn := (limit_order S.pair.axial hs (radius_positive (i+s+j)) le_rfl).1
    have hi := (radius_anti (Nat.le_add_right (i+s) j)).trans_lt (sm.trans_lt radius_lt)
    exact (((UV.fixed S.pair.axial (radius_positive _) hi).const_add 1).log
      (by linarith)).const_add _
  filter_upwards [((lim P).sub (lim Q)).eventually (lt_mem_nhds hK),
    price_at_fixed_ends hg hs C sm K P Q sameCount l r] with a expensive eq
  exact expensive.trans_eq eq

end Transport
end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

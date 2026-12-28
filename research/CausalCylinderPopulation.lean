import research.CausalCylinderRefinement
import Foundations.Substitutions.WilsonTick.RavelCloverNativeCloverPressure

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (coupling_range unitCost)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {d N p : ℕ}

/-- The thermal product controls the absolute integrand before taking
the Wilson average. This permits arbitrary bounded spectators. -/
theorem absolute_clover (g : GaugeGroup) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n, Function.Injective x →
      (∫ U, ‖CloverNative.field g slope N p x U‖ ∂CloverNative.law g slope N p) ≤ unitCost g slope C N p ^ n := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨D,dp,all⟩ := Masks.thermal_product W.haar
  refine ⟨12*D,by positivity,?_⟩
  filter_upwards [coupling_range g hs] with N range p n x hx
  let β := W.beta N p
  have bp : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (range p).1
  let μ := CloverNative.law g slope N p
  let a := |scale g slope N p| / (β/12)
  let Q := fun U : Config g slope N p => ∏ i, |β/12 * (cloverEnergy (x i) U - sliceMean μ)|
  have q : (∫ U, Q U ∂μ) ≤ D^n := all _ _ (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) β (range p).1 (range p).2 n x hx
  have eq (U : Config g slope N p) : ‖CloverNative.field g slope N p x U‖ = a^n * Q U := by
    rw [Real.norm_eq_abs,CloverNative.field,Finset.abs_prod]
    have d (i) : |scale g slope N p * (cloverEnergy (x i) U - sliceMean μ)| =
        a * |β/12 * (cloverEnergy (x i) U - sliceMean μ)| := by
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < β/12)]
      unfold a
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    change (∏ i, |scale g slope N p * (cloverEnergy (x i) U - sliceMean μ)|) = _
    simp only [d,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Q]
  simp_rw [eq,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left q (by unfold a; positivity : 0 ≤ a^n)).trans_eq ?_
  rw [← mul_pow]
  apply congrArg (· ^ n)
  change |scale g slope N p| / (β/12) * D = 12*D*|scale g slope N p|/β
  field_simp


abbrev Marks (v : Letters d) := {i // v i = none}
abbrev Faces (v : Letters d) := {i // v i ≠ none}
def marked (v : Letters d) := Fintype.card (Marks v)
def spectators (v : Letters d) := Fintype.card (Faces v)

theorem split_card (v : Letters d) : marked v + spectators v = d := by
  rw [marked,spectators,← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.sumCompl (fun i => v i = none))).trans (Fintype.card_fin d)

theorem mixed_ceiling (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p d, ∀ v : Letters d, Canonical v →
      ∀ z : Sites g slope N p d, Function.Injective z →
      ‖entry g slope v N p z‖ ≤
        unitCost g slope C N p ^ marked v * ((g.n:ℝ)+1)^spectators v := by
  obtain ⟨C,cp,cap⟩ := absolute_clover g hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [cap,env] with N cost e p d v can z inj
  let f : Fin (marked v) ≃ Marks v := (Fintype.equivFin (Marks v)).symm
  let x : Sites g slope N p (marked v) := fun j => z (f j).val
  have xi : Function.Injective x := fun _ _ eq => f.injective (Subtype.ext (inj eq))
  let μ := CloverNative.law g slope N p
  have prob : IsProbabilityMeasure μ := law_prob g slope N p
  let I := fun (U : Config g slope N p) (i : Fin d) =>
    (family g slope).insertion N p (basis (v i)) (z i) U
  have ci : Continuous (fun U => ∏ i, I U i) :=
    continuous_finsetProd _ fun i _ => (regular g hs).continuous N p _ _
  have fi := (field_cont g slope N p x).norm.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have left (U : Config g slope N p) :
      ∏ i : Marks v, ‖I U i.val‖ = ‖CloverNative.field g slope N p x U‖ := by
    rw [← Equiv.prod_comp f (fun i => ‖I U i.val‖),CloverNative.field,norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold I
    rw [(f j).property]
    change ‖(family g slope).insertion N p (.inr 1) (x j) U‖ = _
    rw [insertion_exact e.2.2.1,Complex.norm_real]
  have right (U : Config g slope N p) :
      ∏ i : Faces v, ‖I U i.val‖ ≤ ((g.n:ℝ)+1)^spectators v := by
    refine le_trans (b := ∏ _ : Faces v, ((g.n:ℝ)+1)) ?_ (by simp [spectators])
    apply Finset.prod_le_prod fun _ _ => norm_nonneg _
    intro i _
    obtain ⟨dir,h⟩ := (can i.val).resolve_left i.property
    unfold I
    rw [h,face_value]
    exact plaqTrace_norm_le _ _ _
  change ‖∫ U, ∏ i, I U i ∂μ‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (b := ∫ U, ‖CloverNative.field g slope N p x U‖ * ((g.n:ℝ)+1)^spectators v ∂μ) ?_ ?_
  · apply integral_mono (ci.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fi.mul_const _)
    intro U
    dsimp only
    rw [norm_prod,← Fintype.prod_subtype_mul_prod_subtype (fun j => v j = none),left U]
    exact mul_le_mul_of_nonneg_left (right U) (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (cost p _ x xi) (by positivity)


def populationScale (slope : ℝ) (v : Letters d) (N : ℕ) :=
  ((N:ℝ)+2)^(4*spectators v) * (slope * Real.log ((N:ℝ)+2))^marked v

theorem weight_identity (D β C A M B : ℝ) (dp : 0 < D) (bp : 0 < β)
    (v : Letters d) :
    D^(4*spectators v) * β^marked v *
      (D⁻¹^(4*d) * M * ((C*A/β)^marked v * B)) =
    (C * (A/D^4))^marked v * M * B := by
  have split : D^(4*d) = D^(4*spectators v) * (D^4)^marked v := by
    rw [← pow_mul,← pow_add,← Nat.mul_add,Nat.add_comm (spectators v),split_card]
  rw [inv_pow,split,mul_inv,div_pow,mul_pow C,mul_pow C,div_pow]
  field_simp

theorem atom_ceiling (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters d} (can : Canonical v) (t : WilsonFamily.SeparatedTest d) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p d,
      populationScale slope v N * ‖contribution g slope v t N p z‖ ≤ B := by
  obtain ⟨C,cp,cap⟩ := mixed_ceiling hg hs
  obtain ⟨K,kp,scaleBound⟩ := scale_bounds hg hs
  obtain ⟨M,mn,test⟩ := Recut.test_bounded t
  refine ⟨(C*Real.sqrt K)^marked v * (M+1) * ((g.n:ℝ)+1)^spectators v,by positivity,?_⟩
  filter_upwards [cap,scaleBound,coupling_range g hs] with N bound sc beta p z
  let D := (N:ℝ)+2
  let β := slope * Real.log D
  have dp : 0 < D := by unfold D; positivity
  have bp : 0 < β := (by norm_num : (0:ℝ) < 2).trans_le (beta p).1
  let y := locate (family g slope) N p z
  have mesh : (family g slope).mesh N = D⁻¹ := by
    change ((↑(N+2:ℕ) : ℝ))⁻¹ = _
    unfold D
    push_cast
    rfl
  change populationScale slope v N *
    ‖((family g slope).mesh N:ℂ)^(4*d) * t y * entry g slope v N p z‖ ≤ _
  by_cases nz : t y = 0
  · rw [nz,mul_zero,zero_mul,norm_zero,mul_zero]
    positivity
  have inj : Function.Injective z := by
    intro i j h
    apply t.tsupport_subset (subset_tsupport _ nz)
    exact congrArg ((family g slope).place N p) h
  have paid : |scale g slope N p| / D^4 ≤ Real.sqrt K := by
    apply (div_le_iff₀ (pow_pos dp 4)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt kp.le,← pow_mul]
    exact (sc p).2.2.2
  rw [mesh,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr dp.le)]
  have pp : 0 ≤ populationScale slope v N :=
    mul_nonneg (pow_nonneg dp.le _) (pow_nonneg bp.le _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ((test y).trans (le_add_of_nonneg_right zero_le_one))
      (pow_nonneg (inv_nonneg.mpr dp.le) _))
    (bound p d v can z inj) (norm_nonneg _) (by positivity)) pp).trans ?_
  refine (weight_identity D β C |scale g slope N p| (M+1) (((g.n:ℝ)+1)^spectators v)
    dp bp v).trans_le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left paid cp.le) _)
      (by positivity)) (by positivity)


def faceSites (v : Letters d) (z : Sites g slope N p d) :
    Sites g slope N p (spectators v) :=
  fun j => z ((Fintype.equivFin (Faces v)).symm j).val

def rowCount (g : GaugeGroup) (slope : ℝ) (v : Letters d) (N p : ℕ) : ℝ :=
  Fintype.card (Sites g slope N p (spectators v))

theorem row_count (g : GaugeGroup) (slope : ℝ) (v : Letters d) (N p : ℕ) :
    rowCount g slope v N p =
      (2*((p:ℝ)+1))^(4*spectators v) * ((N:ℝ)+2)^(4*spectators v) := by
  have h := rectangle_cost g slope p N (spectators v)
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change ((↑(N+2:ℕ) : ℝ))⁻¹ = _
    push_cast
    rfl
  rw [mesh,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_pow,← div_eq_mul_inv] at h
  exact (div_eq_iff (by positivity)).mp h

theorem weighted_atom (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters d} (can : Canonical v) (mark : ∃ i, v i = none)
    (t : WilsonFamily.SeparatedTest d) (p : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z : Sites g slope N p d,
      rowCount g slope v N p * ‖contribution g slope v t N p z‖ ≤ ε := by
  obtain ⟨B,bp,small⟩ := atom_ceiling hg hs can t
  obtain ⟨i,hi⟩ := mark
  have count : 0 < marked v := Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have growth := (tendsto_pow_atTop count.ne').comp
    ((Real.tendsto_log_atTop.comp far).const_mul_atTop hs)
  let V := (2*((p:ℝ)+1))^(4*spectators v)
  filter_upwards [small,growth.eventually_ge_atTop (V*B/ε),coupling_range g hs]
    with N cap high beta z
  let A := (slope * Real.log ((N:ℝ)+2))^marked v
  have ap : 0 < A := pow_pos (show 0 < slope * Real.log ((N:ℝ)+2) from
    (by norm_num : (0:ℝ) < 2).trans_le (beta p).1) _
  have paid : V*B ≤ A*ε := (div_le_iff₀ ep).mp high
  apply le_of_mul_le_mul_left _ ap
  rw [row_count]
  calc
    _ = V * (populationScale slope v N * ‖contribution g slope v t N p z‖) := by
      unfold V A populationScale
      ac_rfl
    _ ≤ V*B := mul_le_mul_of_nonneg_left (cap p z) (by unfold V; positivity)
    _ ≤ _ := paid

theorem signal_fiber {X Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] (f : X → Y) (w : X → ℂ)
    (A : Finset X) {ε : ℝ} (big : ε < ‖∑ x ∈ A, w x‖) :
    ∃ y, ε < (Fintype.card Y : ℝ) * ‖∑ x ∈ A with f x = y, w x‖ := by
  by_contra! all
  have total := Finset.sum_le_sum (s := Finset.univ) (fun y _ => all y)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  apply big.not_ge
  rw [← Finset.sum_fiberwise A f w]
  exact (norm_sum_le _ _).trans (le_of_mul_le_mul_left total
    (Nat.cast_pos.mpr Fintype.card_pos))

theorem shared_fiber (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters d} (can : Canonical v) (mark : ∃ i, v i = none)
    (t : WilsonFamily.SeparatedTest d) (p M : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset (Sites g slope N p d),
      ε < ‖∑ z ∈ A, contribution g slope v t N p z‖ →
      ∃ y : Sites g slope N p (spectators v),
        let R := A.filter (fun z => faceSites v z = y)
        M < R.card ∧ ε < rowCount g slope v N p * ‖∑ z ∈ R, contribution g slope v t N p z‖ := by
  have mp : 0 < (M:ℝ)+1 := by positivity
  filter_upwards [weighted_atom hg hs can mark t p (div_pos ep mp)] with N small A big
  obtain ⟨y,signal⟩ := signal_fiber (faceSites (g := g) (slope := slope) (N := N) (p := p) v)
    (contribution g slope v t N p) A big
  refine ⟨y,?_,signal⟩
  let R := A.filter (fun z => faceSites v z = y)
  change M < R.card
  by_contra! low
  apply signal.not_ge
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  have cost := Finset.sum_le_sum (s := R) (fun z _ => small z)
  rw [Finset.sum_const,nsmul_eq_mul] at cost
  refine cost.trans ?_
  have le := (Nat.cast_le (α := ℝ)).mpr low
  exact (mul_le_mul_of_nonneg_right (le.trans (le_add_of_nonneg_right zero_le_one))
    (div_pos ep mp).le).trans_eq (mul_div_cancel₀ _ mp.ne')


variable {k : ℕ}

def HotRow (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1))
    (t : WilsonFamily.SeparatedTest (k+1)) (ε δ : ℝ) (K M N p : ℕ) :=
  ∃ y : Sites g slope N p (spectators v), ∃ R : Finset (Sites g slope N p (k+1)),
    M < R.card ∧
    (∀ z ∈ R, faceSites v z = y ∧ z ∉ inside g slope v N p ∧
      (K:ℝ) < ‖entry g slope v N p z‖ ∧ Recut.testWeights g slope t N p z ≠ 0) ∧
    (∑ z ∈ R, ‖Recut.testWeights g slope t N p z‖) ≤ δ ∧
    ε < rowCount g slope v N p * ‖∑ z ∈ R, contribution g slope v t N p z‖

theorem bite_row (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    {v : Letters (k+1)} (can : Canonical v) (mark : ∃ i, v i = none)
    (t : WilsonFamily.SeparatedTest (k+1)) {ε δ : ℝ} (ep : 0 < ε)
    (p M K : ℕ) (kp : 1 ≤ K)
    (bite : ∃ᶠ j in atTop, Bite g slope v t ε δ K (m j) p) :
    ∃ᶠ j in atTop, HotRow g slope v t ε δ K M (m j) p := by
  have small := (UV.Recut.radius_small.comp (order_grows hg hs)).eventually (gt_mem_nhds one_pos)
  have ok := hm.tendsto_atTop.eventually
    ((shared_fiber hg hs can mark t p M ep).and ((moving_cut hg hs k).and small))
  apply (bite.and_eventually ok).mono
  rintro j ⟨⟨A,live,light,big⟩,select,cut,low⟩
  obtain ⟨y,size,signal⟩ := select A big
  refine ⟨y,A.filter (fun z => faceSites v z = y),size,?_,?_,signal⟩
  · intro z hz
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hz
    refine ⟨eq,fun h => ?_,live z mem⟩
    exact (live z mem).1.not_ge ((cut v p z (Finset.mem_filter.mp h).2).trans
      (low.le.trans (Nat.one_le_cast.mpr kp)))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans light

/-- The spectator assignments can change with the mesh. At each fixed
volume the required multiplicity exceeds every finite width, on
arbitrarily fine meshes with those same spectators and a signed signal. -/
theorem active_population (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (h : Active g slope m o v t) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ K ≥ 1, ∃ p,
      ∀ M, ∃ᶠ j in atTop, HotRow g slope v t ε δ K M (m j) p := by
  obtain ⟨_,can,mark,_,⟨ε,ep,vis⟩,_⟩ := h
  refine ⟨ε,ep,fun δ dp K kp => ?_⟩
  rcases vis with ⟨p,_,hits⟩ | many
  · exact ⟨p,fun M => bite_row hg hs hm can mark t ep p M K kp (hits δ dp K)⟩
  obtain ⟨i,hits⟩ := (many δ dp K).exists
  exact ⟨o i,fun M => bite_row hg hs hm can mark t ep (o i) M K kp hits⟩

theorem finite_width_bands (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    {v : Letters (k+1)} (can : Canonical v) (mark : ∃ i, v i = none)
    (t : WilsonFamily.SeparatedTest (k+1)) {K : ℕ} (kp : 1 ≤ K)
    (width : ∀ p, ∃ M : ℕ, ∀ᶠ j in atTop, ∀ y : Sites g slope (m j) p (spectators v),
      ∀ R : Finset (Sites g slope (m j) p (k+1)),
        (∀ z ∈ R, faceSites v z = y ∧ z ∉ inside g slope v (m j) p ∧
          (K:ℝ) < ‖entry g slope v (m j) p z‖ ∧
          Recut.testWeights g slope t (m j) p z ≠ 0) → R.card ≤ M) :
    WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t := by
  apply tight_bands
  by_contra bad
  obtain ⟨ε,ep,vis⟩ := (lose_iff hm (Nat.succ_pos k)).mp bad
  have no (p : ℕ) (hits : ∃ᶠ j in atTop, Bite g slope v t ε 1 K (m j) p) : False := by
    obtain ⟨M,cap⟩ := width p
    obtain ⟨j,⟨y,R,large,all,_⟩,bound⟩ :=
      ((bite_row hg hs hm can mark t ep p M K kp hits).and_eventually cap).exists
    exact large.not_ge (bound y R all)
  rcases vis with ⟨p,_,hits⟩|many
  · exact no p (hits 1 one_pos K)
  obtain ⟨i,hits⟩ := (many 1 one_pos K).exists
  exact no (o i) hits


def rowVolume (p : ℕ) (v : Letters d) := (2*((p:ℝ)+1))^(4*spectators v)

def thermalPower (slope : ℝ) (N : ℕ) (v : Letters d) :=
  (slope * Real.log ((N:ℝ)+2))^marked v

/-- This bound applies to the complex sum on each subset. No independent
choice of placements for different signs is involved. -/
theorem row_charge (hg : g.IsSimple) (hs : 0 < slope)
    {v : Letters d} (can : Canonical v) (t : WilsonFamily.SeparatedTest d) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ R : Finset (Sites g slope N p d),
      ∀ ε : ℝ, ε < rowCount g slope v N p * ‖∑ z ∈ R, contribution g slope v t N p z‖ →
        ε * thermalPower slope N v < R.card * (rowVolume p v * B) := by
  obtain ⟨B,bp,bound⟩ := atom_ceiling hg hs can t
  refine ⟨B,bp,?_⟩
  filter_upwards [bound,coupling_range g hs] with N cap range p R ε big
  have tp : 0 < thermalPower slope N v := pow_pos
    (show 0 < slope * Real.log ((N:ℝ)+2) from
      (by norm_num : (0:ℝ) < 2).trans_le (range p).1) _
  have pp : 0 ≤ populationScale slope v N := mul_nonneg (by positivity) tp.le
  have small := Finset.sum_le_sum (s := R) fun z _ => cap p z
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at small
  have h := (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pp).trans small
  have vp : 0 ≤ rowVolume p v := by unfold rowVolume; positivity
  refine (mul_lt_mul_of_pos_right big tp).trans_le ?_
  rw [row_count]
  calc
    _ = rowVolume p v * (populationScale slope v N *
          ‖∑ z ∈ R, contribution g slope v t N p z‖) := by
      unfold thermalPower rowVolume populationScale
      ac_rfl
    _ ≤ rowVolume p v * (R.card * B) := mul_le_mul_of_nonneg_left h vp
    _ = _ := mul_left_comm _ _ _

def Crowd (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1))
    (t : WilsonFamily.SeparatedTest (k+1)) (ε δ B : ℝ) (K N p : ℕ) :=
  ∃ y : Sites g slope N p (spectators v), ∃ R : Finset (Sites g slope N p (k+1)),
    ε * thermalPower slope N v < R.card * (rowVolume p v * B) ∧
    (∀ z ∈ R, faceSites v z = y ∧ z ∉ inside g slope v N p ∧
      (K:ℝ) < ‖entry g slope v N p z‖ ∧ Recut.testWeights g slope t N p z ≠ 0) ∧
    (∑ z ∈ R, ‖Recut.testWeights g slope t N p z‖) ≤ δ ∧
    ε < rowCount g slope v N p * ‖∑ z ∈ R, contribution g slope v t N p z‖

def PersistentRows (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∃ B > (0:ℝ), ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ K ≥ 1,
    ∃ p, ∃ᶠ j in atTop, Crowd g slope v t ε δ B K (m j) p

theorem active_growth (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
    (h : Active g slope m o v t) : PersistentRows g slope m v t := by
  obtain ⟨B,bp,cap⟩ := row_charge hg hs h.2.1 t
  obtain ⟨ε,ep,many⟩ := active_population hg hs hm h
  refine ⟨B,bp,ε,ep,fun δ dp K kp => ?_⟩
  obtain ⟨p,hit⟩ := many δ dp K kp
  refine ⟨p,?_⟩
  apply ((hit 0).and_eventually (hm.tendsto_atTop.eventually cap)).mono
  rintro j ⟨⟨y,R,_,live,light,signal⟩,bound⟩
  exact ⟨y,R,bound p R ε signal,live,light,signal⟩

theorem population_control (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (pay : ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
      Active g slope m o v t → PersistentRows g slope m v t →
      WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) :
    CoreControl g slope m o := by
  intro d v t h
  cases d with
  | zero => exact ((by decide : ¬ 3 ≤ 0) h.1).elim
  | succ k => exact pay k v t h (active_growth hg hs hm h)

end
end NativePisotInterface.Singular.Past.Wilson.Orbit
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.absolute_clover
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.mixed_ceiling
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.atom_ceiling
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.weighted_atom
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.shared_fiber
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_population
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.finite_width_bands
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.row_charge
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.active_growth
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.population_control

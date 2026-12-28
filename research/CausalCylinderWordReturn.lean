import research.CausalCylinderTail

/-! Joint first returns of the trace vector and its mixed Wilson words. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting

open PisotSpec.AdelicSadic
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

variable {y : (canonicalCtx E).GroupSpace} {i : ℕ}
    (T : ReturnClock seq hd axis y i)

def leg (k : ℕ) := radius k ^ 4 * Real.log (radius k)⁻¹

theorem leg_sq (k : ℕ) : leg k ^ 2 = zoomWeight (radius k) := by
  rw [leg,mul_pow,← pow_mul]
  rfl

theorem leg_nn (k : ℕ) : 0 ≤ leg k := by
  apply mul_nonneg (pow_nonneg (radius_positive _).le _)
  rw [radius,inv_inv]
  exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem leg_ratio {a b : ℕ} (ab : a ≤ b) :
    (radius b / radius a)^4 * leg a ≤ leg b := by
  rw [leg,leg,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (radius_positive a).ne')]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (inv_pos.mpr (radius_positive a))
      (inv_anti₀ (radius_positive b) (radius_anti ab))) (pow_nonneg (radius_positive b).le _)

def traceLeg (cut : HasEnergyCutoffs S.spectrum) (k : ℕ) :=
  (leg k : ℂ) • traceState cut (half_pos (radius_positive k))

variable (K : Record (allWords D A) W S row base rows) (cut : HasEnergyCutoffs S.spectrum)

theorem leg_norm (k : ℕ) : ‖traceLeg (S := S) cut k‖^2 = diagonal K.law k := by
  obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
  rw [traceLeg,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,leg_sq,
    traceState_norm,add_halves,exact_diagonal K,read _ (radius_positive _)]

theorem leg_overlap (hs : 0 < slope) {a b : ℕ} (ab : a ≤ b) :
    (radius b / radius a)^4 * diagonal K.law a ≤
      (⟪traceLeg (S := S) cut b, traceLeg (S := S) cut a⟫_ℂ).re := by
  obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
  have hp := add_pos (half_pos (radius_positive b)) (half_pos (radius_positive a))
  have mid := limit_order S.pair.axial hs hp
    ((add_le_add (div_le_div_of_nonneg_right (radius_anti ab) two_pos.le) le_rfl).trans_eq
      (add_halves (radius a)))
  rw [traceLeg,traceLeg,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    traceState_gram,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,
    ← read _ hp,exact_diagonal K,← leg_sq,sq,← mul_assoc (leg b),← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (leg_ratio ab) (leg_nn a))
    mid.2 mid.1 (mul_nonneg (leg_nn _) (leg_nn _))


theorem return_ratio :
    Tendsto (fun j => radius (i+T.visit j) / radius (i+j)) atTop (𝓝 1) := by
  have h := ((relative_delay seq hd axis T).const_add 1).inv₀
    (show (1:ℝ) + 0 ≠ 0 by norm_num)
  rw [add_zero,inv_one] at h
  apply h.congr
  intro j
  rw [Nat.cast_sub (T.later j).le,radius,radius,Nat.cast_add,Nat.cast_add]
  rw [inv_div_inv,inv_eq_iff_eq_inv,inv_div]
  field_simp
  ring

include K in
theorem return_leg (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Tendsto (fun j => ‖traceLeg (S := S) cut (i+T.visit j) -
      traceLeg (S := S) cut (i+j)‖^2) atTop (𝓝 0) := by
  have extra := (((return_ratio seq hd axis T).pow 4).const_sub 1).const_mul 2
  rw [one_pow,sub_self,mul_zero] at extra
  have h := (return_diagonal seq hd axis T K hg hs fit).add extra
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => sq_nonneg _) fun j => ?_
  have le := Nat.add_le_add_left (T.later j).le i
  have small := (radius_anti (Nat.le_add_right i j)).trans fit
  have cap : diagonal K.law (i+j) ≤ 1 := by
    rw [exact_diagonal K]
    exact limit_cap S.pair.axial (radius_positive _) small hg hs
  have frac := pow_le_one₀ (div_nonneg (radius_positive _).le (radius_positive _).le)
    ((div_le_one (radius_positive _)).mpr (radius_anti le)) (n := 4)
  have cost := mul_le_of_le_one_right (sub_nonneg.mpr frac) cap
  rw [norm_sub_sq (𝕜 := ℂ),leg_norm K,leg_norm K]
  have low := leg_overlap K cut hs le
  refine (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left low zero_le_two) _) le_rfl).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost zero_le_two))
  exact le_of_eq (by ring)


def legTime (a b : ℕ) (l : Fin 2) : ℝ :=
  radius (if l = 0 then b else a) / 2

def legSigns (a b : ℕ) (l : Fin 2) : ℝ :=
  if l = 0 then leg b else -leg a

theorem leg_time_pos (a b : ℕ) (l : Fin 2) : 0 < legTime a b l :=
  half_pos (radius_positive _)

include K cut in
theorem mixed_return (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ z in CloverSplit.nested, ∀ n,
      ∀ w : Sites g slope (m z.2) (o z.1) n, Fits g slope (m z.2) (o z.1) w →
        let price := (CloverNative.moment g slope (m z.2) (o z.1) (CloverNative.join w w)).re
        0 ≤ price ∧ CloverNative.mixed g slope (m z.2) (o z.1)
          (ticks (m z.2) (legTime (i+j) (i+T.visit j)))
          (legSigns (i+j) (i+T.visit j)) w ^ 2 ≤ ε * price := by
  filter_upwards [(return_leg seq hd axis T (K := K) cut hg hs fit).eventually
    (gt_mem_nhds (half_pos ep))] with j small
  let a := i+j
  let b := i+T.visit j
  have eq : (∑ l : Fin 2, (legSigns a b l : ℂ) • traceState cut (leg_time_pos a b l)) =
      traceLeg (S := S) cut b - traceLeg (S := S) cut a := by
    rw [Fin.sum_univ_two]
    simp only [legSigns,if_true,one_ne_zero,if_false,Complex.ofReal_neg,neg_smul,
      ← sub_eq_add_neg]
    rfl
  filter_upwards [uniform_words hg hs S.pair.axial S.pair.spectral cut
    (legTime a b) (legSigns a b) (leg_time_pos a b) (half_pos ep)] with z bound n w fitw
  obtain ⟨nn,hi⟩ := bound n w fitw
  rw [eq] at hi
  exact ⟨nn,hi.trans (mul_le_mul_of_nonneg_right
    ((add_le_add small.le le_rfl).trans_eq (add_halves ε)) nn)⟩

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.leg_norm
#print axioms NativePisotInterface.Singular.Past.Wilson.leg_overlap
#print axioms NativePisotInterface.Singular.Past.Wilson.return_ratio
#print axioms NativePisotInterface.Singular.Past.Wilson.return_leg
#print axioms NativePisotInterface.Singular.Past.Wilson.mixed_return

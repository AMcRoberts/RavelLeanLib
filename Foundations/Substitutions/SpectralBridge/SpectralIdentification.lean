import Foundations.Substitutions.SpectralBridge.SharedHistory

/-! ## Frequencies of the signed clock -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open Complex
variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

def frequency (r : ℝ) : Wave where
  toFun t := Complex.exp (↑(r * t.toAdd) * (2 * ↑Real.pi * Complex.I))
  map_one' := by change Complex.exp (↑(r * (0:ℝ)) * _) = 1; rw [mul_zero,ofReal_zero,zero_mul,exp_zero]
  map_mul' t u := by
    rw [show (t*u).toAdd = t.toAdd + u.toAdd from rfl,mul_add,ofReal_add,add_mul,Complex.exp_add]

theorem frequency_norm (r t : ℝ) : ‖phaseAt (frequency r) t‖ = 1 := by
  change ‖Complex.exp (↑(r*t) * (2 * ↑Real.pi * Complex.I))‖ = 1
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,
    sub_zero,zero_add,Real.exp_zero]

theorem frequency_one (r t : ℝ) :
    phaseAt (frequency r) t = 1 ↔ ∃ z : ℤ, r*t = (z:ℝ) := by
  change Complex.exp (↑(r*t) * (2 * ↑Real.pi * Complex.I)) = 1 ↔ _
  rw [Complex.exp_eq_one_iff]
  have ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply exists_congr
  intro z
  rw [mul_left_inj' ne,← Complex.ofReal_intCast,Complex.ofReal_inj]

def harmonic (r : ℝ) (T : Hull σ ℓ) := phaseAt (frequency r) (-start σ ℓ T)

theorem resonant (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :
    PhysicalMode σ ℓ (frequency r) (harmonic σ ℓ r) := by
  have h := (letter_test σ ℓ (frequency r) 1 (fun _ => 1)
    (fun _ _ => (one_mul _).symm)).mpr (fun T _ => ((frequency_one _ _).mpr (hit _)).symm)
  unfold PhysicalMode lift at h
  simp only [mul_one] at h
  exact h

theorem harmonic_mk (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m)
    (C : Configuration σ.img ℓ) :
    harmonic σ ℓ r (Quotient.mk _ C) = phaseAt (frequency r) (-C.endpoint 0) := by
  let T : Hull σ ℓ := Quotient.mk _ C
  have same : (Quotient.mk _ C : Hull σ ℓ) = Quotient.mk _ (canonicalEncode T).val :=
    (canonicalDecode_encode T).symm
  obtain ⟨k,hk⟩ := (same_physical_iff_reindex _ _).mp same
  have pos : C.endpoint 0 = boundary σ ℓ T k := by
    have h := congrArg (fun D => D.endpoint 0) hk
    rw [show (reindex (canonicalEncode T).val k).endpoint 0 = (canonicalEncode T).val.endpoint k
      from congrArg (canonicalEncode T).val.endpoint (zero_add k),recorded_endpoint] at h
    exact h
  have law := resonant σ ℓ r hit T (boundary σ ℓ T k)
  have z : start σ ℓ ((flow σ ℓ).act (boundary σ ℓ T k) T) = 0 :=
    congrArg Prod.snd (at_boundary σ ℓ T k)
  conv_lhs at law => unfold harmonic; rw [z,neg_zero,phase_zero]
  rw [pos]
  change harmonic σ ℓ r T = _
  calc
    _ = phaseAt (frequency r) (-(boundary σ ℓ T k)) *
        (phaseAt (frequency r) (boundary σ ℓ T k) * harmonic σ ℓ r T) := by
      rw [← mul_assoc,← phase_add,neg_add_cancel,phase_zero,one_mul]
    _ = _ := by rw [← law,mul_one]

theorem harmonic_continuous (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :
    Continuous (harmonic σ ℓ r) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hc : Continuous (fun C : Configuration σ.img ℓ => (C.label,C.endpoint)) := continuous_induced_dom
  change Continuous (fun C : Configuration σ.img ℓ => harmonic σ ℓ r (Quotient.mk _ C))
  simp only [harmonic_mk σ ℓ r hit]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_apply (0 : ℤ)).comp hc.snd).neg)).mul continuous_const)

variable (μ : Measure (Hull σ ℓ)) [IsProbabilityMeasure μ]
  (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ)

theorem harmonic_mem (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :
    MemLp (harmonic σ ℓ r) 2 μ :=
  MemLp.of_bound (harmonic_continuous σ ℓ r hit).measurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (frequency_norm _ _).le)

def mode (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :=
  (harmonic_mem σ ℓ μ r hit).toLp (harmonic σ ℓ r)

theorem mode_ne (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :
    mode σ ℓ μ r hit ≠ 0 := by
  intro h
  have eq := (harmonic_mem σ ℓ μ r hit).coeFn_toLp
  change ⇑(mode σ ℓ μ r hit) =ᵐ[μ] _ at eq
  rw [h] at eq
  have z : ⇑(0 : Lp ℂ 2 μ) =ᵐ[μ] (0 : Hull σ ℓ → ℂ) := Lp.coeFn_zero ℂ 2 μ
  obtain ⟨T,e⟩ := (z.symm.trans eq).exists
  exact (phase_ne (frequency r) (-start σ ℓ T)) e.symm

theorem mode_action (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) (t : ℝ) :
    (flowProfile (flow σ ℓ) μ inv).action (Multiplicative.ofAdd t) (mode σ ℓ μ r hit) =
      phaseAt (frequency r) t • mode σ ℓ μ r hit := by
  apply Lp.ext
  have e : ⇑(mode σ ℓ μ r hit) =ᵐ[μ] harmonic σ ℓ r := (harmonic_mem σ ℓ μ r hit).coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving (mode σ ℓ μ r hit) (inv t),
    Lp.coeFn_smul (phaseAt (frequency r) t) (mode σ ℓ μ r hit),e,(inv t).quasiMeasurePreserving.ae e]
    with T ht hs h0 h1
  refine ht.trans (Eq.trans ?_ hs.symm)
  change mode σ ℓ μ r hit ((flow σ ℓ).act t T) = phaseAt (frequency r) t * mode σ ℓ μ r hit T
  rw [h0,h1,resonant σ ℓ r hit T t]

theorem mode_eigen (r : ℝ) (hit : ∀ a, ∃ m : ℤ, r * ℓ a = m) :
    (flowProfile (flow σ ℓ) μ inv).IsEigenfunction (mode σ ℓ μ r hit) :=
  ⟨mode_ne σ ℓ μ r hit,frequency r,fun t => frequency_norm r t.toAdd,
    fun t => mode_action σ ℓ μ inv r hit t.toAdd⟩

theorem frequency_distinct {r s : ℝ} (ne : r ≠ s) :
    ∃ t, phaseAt (frequency r) t ≠ phaseAt (frequency s) t := by
  let t := (1/2) / (r-s)
  refine ⟨t,fun eq => ?_⟩
  have h := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
    (show Complex.exp (↑(r*t) * (2 * ↑Real.pi * Complex.I)) =
      Complex.exp (↑(s*t) * (2 * ↑Real.pi * Complex.I)) from eq)
  rw [← sub_mul,← Complex.ofReal_sub,← sub_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ne),Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,← mul_assoc,← mul_assoc,one_div,inv_mul_cancel₀ two_ne_zero,
    one_mul,Complex.exp_pi_mul_I] at h
  exact two_ne_zero (α := ℂ) ((one_add_one_eq_two.symm).trans (neg_eq_iff_add_eq_zero.mp h))

include inv in
theorem orthogonal_modes {r s : ℝ} (hr : ∀ a, ∃ m : ℤ, r * ℓ a = m)
    (hs : ∀ a, ∃ m : ℤ, s * ℓ a = m) (ne : r ≠ s) :
    inner ℂ (mode σ ℓ μ r hr) (mode σ ℓ μ s hs) = 0 := by
  obtain ⟨t,ht⟩ := frequency_distinct ne
  let P := flowProfile (flow σ ℓ) μ inv
  have e := (P.actionIsometry (Multiplicative.ofAdd t)).inner_map_map
    (mode σ ℓ μ r hr) (mode σ ℓ μ s hs)
  change inner ℂ (P.action _ _) (P.action _ _) = _ at e
  unfold P at e
  rw [mode_action,mode_action,inner_smul_left,inner_smul_right,← mul_assoc] at e
  by_contra nz
  have h := mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  have same : starRingEnd ℂ (phaseAt (frequency r) t) * phaseAt (frequency r) t = 1 := by
    rw [Complex.conj_mul',frequency_norm,Complex.ofReal_one,one_pow]
  exact ht (mul_left_cancel₀ (star_ne_zero.mpr (phase_ne _ _)) (same.trans h.symm))

end
end Ravel.History

/-! ## Tile edges and the interval of zero correlation -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

def window (d : ℝ) : Set (Hull σ ℓ) :=
  {T | ∃ i : ℤ, (canonicalEncode T).val.endpoint i ∈ Set.Ioo 0 d}

theorem window_mk (d : ℝ) (C : Configuration σ.img ℓ) :
    (Quotient.mk _ C : Hull σ ℓ) ∈ window σ ℓ d ↔ ∃ i, C.endpoint i ∈ Set.Ioo 0 d := by
  let T : Hull σ ℓ := Quotient.mk _ C
  obtain ⟨k,hk⟩ := (same_physical_iff_reindex (canonicalEncode T).val C).mp
    (canonicalDecode_encode T)
  change (∃ i, (canonicalEncode T).val.endpoint i ∈ _) ↔ _
  rw [hk]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+k,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i-k,by rw [show (reindex C k).endpoint (i-k) = C.endpoint i from
      congrArg C.endpoint (sub_add_cancel _ _)]; exact hi⟩

theorem window_open (d : ℝ) : IsOpen (window σ ℓ d) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have hc : Continuous (fun C : Configuration σ.img ℓ => (C.label,C.endpoint)) := continuous_induced_dom
  change IsOpen {C : Configuration σ.img ℓ | (Quotient.mk _ C : Hull σ ℓ) ∈ window σ ℓ d}
  simp only [window_mk]
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_Ioo.preimage ((continuous_apply i).comp hc.snd)

theorem window_move (d t : ℝ) (T : Hull σ ℓ) :
    (flow σ ℓ).act t T ∈ window σ ℓ d ↔
      ∃ i, (canonicalEncode T).val.endpoint i ∈ Set.Ioo t (d+t) := by
  have e : (flow σ ℓ).act t T =
      Quotient.mk _ (PhysicalWordRealization.translate (-t) (canonicalEncode T).val) :=
    congrArg ((flow σ ℓ).act t) (canonicalDecode_encode T).symm
  rw [e]
  refine (window_mk σ ℓ d _).trans ?_
  apply exists_congr
  intro i
  change (0 < (canonicalEncode T).val.endpoint i + -t ∧ _ + -t < d) ↔ _
  rw [← sub_eq_add_neg,sub_pos,sub_lt_iff_lt_add]
  rfl

def Short (d : ℝ) := 0 < d ∧ ∀ a, 0 < ℓ a → d+(d+d) ≤ ℓ a

theorem short_exists : ∃ d, Short ℓ d := by
  let S := insert (1:ℝ) ((Finset.univ.image ℓ).filter fun x => 0 < x)
  have ne : S.Nonempty := Finset.insert_nonempty _ _
  have hp : 0 < S.min' ne := by
    rcases Finset.mem_insert.mp (S.min'_mem ne) with eq|h
    · exact eq.symm ▸ one_pos
    · exact (Finset.mem_filter.mp h).2
  refine ⟨S.min' ne / 3,div_pos hp (by exact three_pos),?_⟩
  intro a ha
  have mem : ℓ a ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),ha⟩)
  rw [← add_div,← add_div,← two_mul,← one_add_mul,show (1:ℝ)+2 = 3 by norm_num,mul_div_cancel_left₀ _ (show (3:ℝ) ≠ 0 from three_pos.ne')]
  exact S.min'_le _ mem

theorem window_exclusion {d t : ℝ} (hd : Short ℓ d) (ht : t ∈ Set.Icc d (d+d))
    (T : Hull σ ℓ) (hit : T ∈ window σ ℓ d) :
    (flow σ ℓ).act t T ∉ window σ ℓ d := by
  intro h
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,hj⟩ := (window_move σ ℓ d t T).mp h
  let C := (canonicalEncode T).val
  have ij : i < j := C.increasing.lt_iff_lt.mp ((hi.2.trans_le ht.1).trans hj.1)
  have bound := C.increasing.monotone (Int.add_one_le_of_lt ij)
  have pos := C.increasing (lt_add_one i)
  rw [C.length_eq] at pos bound
  have wide := hd.2 (C.label i) (pos_of_lt_add_right pos)
  exact (not_lt_of_ge ((add_le_add_right ht.2 d).trans
    (wide.trans ((le_add_of_nonneg_left hi.1.le).trans bound))) hj.2)

theorem window_cover {d : ℝ} (hd : 0 < d) (T : Hull σ ℓ) :
    ∃ q : ℚ, (flow σ ℓ).act (q:ℝ) T ∈ window σ ℓ d := by
  let x := (canonicalEncode T).val.endpoint 0
  obtain ⟨q,l,r⟩ := exists_rat_btwn (sub_lt_self x hd)
  exact ⟨q,(window_move σ ℓ d _ T).mpr ⟨0,r,by rw [add_comm]; exact sub_lt_iff_lt_add.mp l⟩⟩

variable (μ : Measure (Hull σ ℓ)) [IsProbabilityMeasure μ]
  (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ)

include inv in
theorem interval_correlation {d : ℝ} (hd : Short ℓ d) :
    ∃ f : Lp ℂ 2 μ, f ≠ 0 ∧
      ⇑f =ᵐ[μ] (window σ ℓ d).indicator (fun _ => (1:ℂ)) ∧
      ∀ t ∈ Set.Icc d (d+d),
        inner ℂ f ((flowProfile (flow σ ℓ) μ inv).action (Multiplicative.ofAdd t) f) = 0 := by
  let g := (window σ ℓ d).indicator (fun _ => (1:ℂ))
  have mem : MemLp g 2 μ := memLp_indicator_const 2 (window_open σ ℓ d).measurableSet 1
    (Or.inr (measure_ne_top _ _))
  let f := mem.toLp g
  have eq : ⇑f =ᵐ[μ] g := mem.coeFn_toLp
  refine ⟨f,?_,eq,?_⟩
  · intro zero
    rw [zero] at eq
    have z := (Lp.coeFn_zero ℂ 2 μ).symm.trans eq
    have all : ∀ᵐ T ∂μ, ∀ q : ℚ, (0:ℂ) = g ((flow σ ℓ).act (q:ℝ) T) :=
      ae_all_iff.mpr fun q => (inv (q:ℝ)).quasiMeasurePreserving.ae z
    obtain ⟨T,hT⟩ := all.exists
    obtain ⟨q,hq⟩ := window_cover σ ℓ hd.1 T
    exact zero_ne_one ((hT q).trans (Set.indicator_of_mem hq _))
  · intro t ht
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [eq,(inv t).quasiMeasurePreserving.ae eq,
      Lp.coeFn_compMeasurePreserving f (inv t)] with T left right ht'
    have on : ((flowProfile (flow σ ℓ) μ inv).action (Multiplicative.ofAdd t) f) T =
        g ((flow σ ℓ).act t T) := ht'.trans right
    rw [left,on]
    by_cases hit : T ∈ window σ ℓ d
    · rw [show g ((flow σ ℓ).act t T) = 0 from
        Set.indicator_of_notMem (window_exclusion σ ℓ hd ht T hit) _,inner_zero_right]
      rfl
    · rw [show g T = 0 from Set.indicator_of_notMem hit _,inner_zero_left]
      rfl

end
end Ravel.History

/-! ## Finite spectral sums and recurrence -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

/-- An exponential sum with as many consecutive zeros as terms vanishes
on the entire forward progression. Repeated roots are allowed. -/
theorem progression {I : Type*} (s : Finset I) (a : I → ℕ → ℂ)
    (c : I → ℂ) (step : ∀ i ∈ s, ∀ j, a i (j+1) = c i * a i j)
    (zero : ∀ j ≤ s.card, ∑ i ∈ s, a i j = 0) :
    ∀ j, ∑ i ∈ s, a i j = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => intro j; exact Finset.sum_empty
  | @insert x s hx ih =>
    let b (i : I) (j : ℕ) := a i (j+1) - c x * a i j
    have shift (i : I) (hi : i ∈ s) (j : ℕ) : b i (j+1) = c i * b i j := by
      have h := step i (Finset.mem_insert_of_mem hi)
      unfold b
      rw [h (j+1),mul_sub,mul_left_comm (c i) (c x),← h j]
    have diff (j : ℕ) : ∑ i ∈ s, b i j =
        (∑ i ∈ insert x s, a i (j+1)) - c x * ∑ i ∈ insert x s, a i j := by
      rw [Finset.sum_insert hx,Finset.sum_insert hx,mul_add,add_sub_add_comm,
        step x (Finset.mem_insert_self _ _),sub_self,zero_add,Finset.mul_sum]
      exact Finset.sum_sub_distrib _ _
    have short (j : ℕ) (hj : j ≤ s.card) : ∑ i ∈ s, b i j = 0 := by
      rw [Finset.card_insert_of_notMem hx] at zero
      rw [diff,zero _ (Nat.succ_le_succ hj),zero _ (Nat.le_succ_of_le hj),mul_zero,sub_zero]
    intro j
    induction j with
    | zero => exact zero _ (Nat.zero_le _)
    | succ k prev =>
      have e := ih b shift short k
      rw [diff,prev,mul_zero,sub_zero] at e
      exact e

theorem no_finite_lines {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : SpectralProfile (Multiplicative ℝ) H) (f : H) (nz : f ≠ 0)
    {d : ℝ} (pos : 0 < d)
    (hole : ∀ t ∈ Set.Icc d (d+d), inner ℂ f (P.action (Multiplicative.ofAdd t) f) = 0) :
    f ∉ Submodule.span ℂ {v | P.IsEigenfunction v} := by
  classical
  intro h
  obtain ⟨b,S,sub,_,sum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp h
  let N := S.card + 1
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let δ := d / N
  have hd := div_pos pos hn
  have scale : (N:ℝ) * δ = d := mul_div_cancel₀ _ hn.ne'
  let time (j : ℕ) := (d+d) - (j:ℝ) * δ
  let a (v : H) (j : ℕ) := inner ℂ f (P.action (Multiplicative.ofAdd (time j)) (b v • v))
  have total (j : ℕ) : ∑ v ∈ S, a v j = inner ℂ f (P.action (Multiplicative.ofAdd (time j)) f) := by
    unfold a
    rw [← inner_sum,← map_sum,sum]
  have step (v : H) : ∃ c : ℂ, v ∈ S → ∀ j, a v (j+1) = c * a v j := by
    by_cases hv : v ∈ S
    · obtain ⟨_,χ,_,e⟩ := (show P.IsEigenfunction v from sub hv)
      refine ⟨χ (Multiplicative.ofAdd (-δ)),fun _ j => ?_⟩
      have t : time (j+1) = time j + -δ := by
        unfold time
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub,sub_eq_add_neg _ δ]
      unfold a
      rw [t,show Multiplicative.ofAdd (time j + -δ) =
        Multiplicative.ofAdd (time j) * Multiplicative.ofAdd (-δ) from rfl,P.action_mul,
        LinearMap.comp_apply,map_smul,e,smul_comm (b v),map_smul,inner_smul_right]
    · exact ⟨0,fun h => (hv h).elim⟩
  choose c law using step
  have initial (j : ℕ) (le : j ≤ S.card) : ∑ v ∈ S, a v j = 0 := by
    rw [total]
    apply hole
    have bound : (j:ℝ) * δ ≤ d := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ_of_le le) : (j:ℝ) ≤ N) hd.le).trans_eq scale
    exact ⟨le_sub_iff_add_le.mpr (add_le_add_right bound d),
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le)⟩
  have e := progression S a c law initial (N+N)
  have stop : time (N+N) = 0 := by
    unfold time
    rw [Nat.cast_add,add_mul,scale,sub_self]
  rw [total,stop,show Multiplicative.ofAdd (0:ℝ) = 1 from rfl,P.action_one,
    LinearMap.id_apply,inner_self_eq_zero] at e
  exact nz e

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Diagonalize the actual orbit span. The closure is unnecessary
when the span is finite dimensional. -/
theorem finite_orbit_span (P : SpectralProfile G H) (v : H)
    (small : (Set.range fun t => P.action t v).Finite) :
    v ∈ Submodule.span ℂ {u | P.IsEigenfunction u} := by
  let F := Submodule.span ℂ (Set.range fun t => P.action t v)
  have fd : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ small
  have stay (t : G) (x : H) (hx : x ∈ F) : P.action t x ∈ F := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,rfl⟩ := hx
      exact Submodule.subset_span ⟨t*s,congrArg (fun L : Module.End ℂ H => L v) (P.action_mul t s)⟩
    | zero => rw [map_zero]; exact F.zero_mem
    | add x y _ _ a b => rw [map_add]; exact F.add_mem a b
    | smul r x _ a => rw [map_smul]; exact F.smul_mem _ a
  let E := Submodule.span ℂ {u | u ∈ F ∧ P.IsEigenfunction u}
  have le : E ≤ F := Submodule.span_le.mpr (fun _ h => h.1)
  have fe : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le le
  have cp : CompleteSpace E := FiniteDimensional.complete ℂ E
  let N := F ⊓ Eᗮ
  have fin : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le (show N ≤ F from inf_le_left)
  have inv (t : G) (x : H) (hx : x ∈ N) : P.action t x ∈ N := by
    refine ⟨stay t x hx.1,?_⟩
    change P.action t x ∈ Eᗮ
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [show inner ℂ (P.action t x) y = inner ℂ x (P.action t⁻¹ y) from U_adjoint P t x y]
    have orth : x ∈ Eᗮ := hx.2
    rw [Submodule.mem_orthogonal'] at orth
    apply orth
    change y ∈ E at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_,χ,_,eq⟩ := hz.2
      rw [eq]
      exact E.smul_mem _ (Submodule.subset_span hz)
    | zero => rw [map_zero]; exact E.zero_mem
    | add x y _ _ a b => rw [map_add]; exact E.add_mem a b
    | smul r x _ a => rw [map_smul]; exact E.smul_mem _ a
  have dead : N = ⊥ := by
    by_contra ne
    obtain ⟨x,hx,eig⟩ := eigenfunction_of_finite P _ N fin le_rfl ne inv
    have e : x ∈ E := Submodule.subset_span ⟨hx.1,eig⟩
    exact eig.1 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal e hx.2))
  have hv : v ∈ F := Submodule.subset_span ⟨1,U_one P v⟩
  have proj := E.starProjection_apply_mem v
  have rem : v - E.starProjection v ∈ N :=
    ⟨F.sub_mem hv (le proj),E.sub_starProjection_mem_orthogonal v⟩
  rw [dead,Submodule.mem_bot,sub_eq_zero] at rem
  exact Submodule.span_mono (show {u | u ∈ F ∧ P.IsEigenfunction u} ⊆
    {u | P.IsEigenfunction u} from fun _ h => h.2) (rem.symm ▸ proj)

end
end Ravel.History

/-! ## The letter observable and common periods -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ν : Measure (Words σ)) [IsProbabilityMeasure ν]
  (keep : ∀ k : ℤ, MeasurePreserving (shift σ.img k) ν ν)

def letterValue (u : Words σ) : ℂ := (u.val 0).val

theorem letter_mem : MemLp (letterValue σ) 2 ν := by
  have c : Continuous (letterValue σ) :=
    (continuous_of_discreteTopology (f := fun a : Fin n => (a.val:ℂ))).comp
      ((continuous_apply (0:ℤ)).comp continuous_subtype_val)
  refine MemLp.of_bound c.measurable.aestronglyMeasurable n (Filter.Eventually.of_forall fun u => ?_)
  rw [letterValue,Complex.norm_natCast]
  exact Nat.cast_le.mpr (u.val 0).isLt.le

def originLetter := (letter_mem σ ν).toLp (letterValue σ)

theorem letter_orbit (k : ℤ) :
    ⇑((shiftRep σ ν keep).action (Multiplicative.ofAdd k) (originLetter σ ν)) =ᵐ[ν]
      fun u => ((u.val k).val:ℂ) := by
  apply (symbolic_action σ ν keep (originLetter σ ν) (Multiplicative.ofAdd k)).trans
  have e := (keep k).quasiMeasurePreserving.ae (letter_mem σ ν).coeFn_toLp
  filter_upwards [e] with u h
  exact h.trans (congrArg (fun j => ((u.val j).val:ℂ)) (zero_add k))

theorem repeated_block (u : Words σ) (l : ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ n^l ∧ ∀ k : ℕ, k < l →
      u.val (↑(i+k)) = u.val (↑(j+k)) := by
  let f : Fin (n^l+1) → (Fin l → Fin n) := fun a k => u.val (↑(a.val+k.val))
  have small : Fintype.card (Fin l → Fin n) < Fintype.card (Fin (n^l+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i.val,j.val,h,Nat.le_of_lt_succ j.isLt,fun k hk => congrFun eq ⟨k,hk⟩⟩
  · exact ⟨j.val,i.val,h,Nat.le_of_lt_succ i.isLt,fun k hk => congrFun eq.symm ⟨k,hk⟩⟩

theorem orbit_period {I : Type*} (S : Finset I) (a : I → ℤ → ℂ) (c : I → ℂ)
    (step : ∀ i ∈ S, ∀ k, a i (k+1) = c i * a i k)
    (u : Words σ) (read : ∀ k, ∑ i ∈ S, a i k = ((u.val k).val:ℂ)) :
    shift σ.img (↑(n^(S.card+1)).factorial) u = u := by
  apply Subtype.ext
  funext k
  let l := S.card+1
  let N := n^l
  let startAt := k - (N:ℤ)
  obtain ⟨i,j,lt,bound,eq⟩ := repeated_block σ (shift σ.img startAt u) l
  let diff (v : I) (m : ℕ) := a v (↑(i+m)+startAt) - a v (↑(j+m)+startAt)
  have recu (v : I) (hv : v ∈ S) (m : ℕ) : diff v (m+1) = c v * diff v m := by
    unfold diff
    rw [← Nat.add_assoc,← Nat.add_assoc,Nat.cast_add (i+m),Nat.cast_add (j+m),Nat.cast_one,
      add_right_comm _ (1:ℤ) startAt,add_right_comm _ (1:ℤ) startAt,
      step v hv,step v hv,mul_sub]
  have init (m : ℕ) (hm : m ≤ S.card) : ∑ v ∈ S, diff v m = 0 := by
    unfold diff
    rw [Finset.sum_sub_distrib,read,read,sub_eq_zero]
    exact congrArg (fun x : Fin n => (x.val:ℂ)) (eq m (Nat.lt_succ_of_le hm))
  have all (m : ℕ) : u.val (↑(i+m)+startAt) = u.val (↑(j+m)+startAt) := by
    have h := progression S diff c recu init m
    unfold diff at h
    rw [Finset.sum_sub_distrib,read,read,sub_eq_zero] at h
    exact Fin.ext (Nat.cast_injective (R := ℂ) h)
  have ineq : i ≤ N := le_trans lt.le bound
  have jump (x : ℕ) : u.val (k + (x:ℤ)) = u.val (k + (↑(x+(j-i)):ℤ)) := by
    have h := all (N-i+x)
    have first : i+(N-i+x) = N+x := by rw [← Nat.add_assoc,Nat.add_sub_of_le ineq]
    have second : j+(N-i+x) = N+(x+(j-i)) := by
      calc
        _ = ((j-i)+i)+(N-i+x) := by rw [Nat.sub_add_cancel lt.le]
        _ = _ := by rw [Nat.add_assoc,first,Nat.add_comm (j-i),Nat.add_assoc]
    have atK (b : ℕ) : (↑(N+b):ℤ)+startAt = k + b := by
      unfold startAt
      rw [Nat.cast_add,add_right_comm,add_sub_cancel,add_comm]
    rw [first,second,atK,atK] at h
    exact h
  have iterate (m : ℕ) : u.val (k + (↑((j-i)*m):ℤ)) = u.val k := by
    induction m with
    | zero => rw [Nat.mul_zero,Nat.cast_zero,add_zero]
    | succ m ih => rw [Nat.mul_succ,← jump,ih]
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) ((Nat.sub_le j i).trans bound)
  change u.val (k + (N.factorial:ℤ)) = _
  rw [show N.factorial = (j-i)*m from hm]
  exact iterate m

def CommonPeriod := ∃ p : ℕ, 0 < p ∧ ∀ᵐ u ∂ν, shift σ.img (p:ℤ) u = u

include keep in
theorem finite_lines_period (mem : originLetter σ ν ∈
    Submodule.span ℂ {v | (shiftRep σ ν keep).IsEigenfunction v}) : CommonPeriod σ ν := by
  classical
  let P := shiftRep σ ν keep
  obtain ⟨b,S,sub,_,sum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp mem
  have get (v : Lp ℂ 2 ν) : ∃ χ : Tone, v ∈ S →
      ∀ k : ℤ, P.action (Multiplicative.ofAdd k) (b v • v) =
        χ (Multiplicative.ofAdd k) • (b v • v) := by
    by_cases hv : v ∈ S
    · obtain ⟨_,χ,_,e⟩ := (show P.IsEigenfunction v from sub hv)
      exact ⟨χ,fun _ k => by rw [map_smul,e,smul_comm]⟩
    · exact ⟨1,fun h => (hv h).elim⟩
  choose χ law using get
  let a (u : Words σ) (v : Lp ℂ 2 ν) (k : ℤ) :=
    χ v (Multiplicative.ofAdd k) * (b v • v : Lp ℂ 2 ν) u
  have eq (k : ℤ) : ∀ᵐ u ∂ν, ∑ v ∈ S, a u v k = ((u.val k).val:ℂ) := by
    let R (v : Lp ℂ 2 ν) := χ v (Multiplicative.ofAdd k) • (b v • v)
    have tot : ∑ v ∈ S, R v = P.action (Multiplicative.ofAdd k) (originLetter σ ν) := by
      rw [← sum,map_sum]
      exact Finset.sum_congr rfl fun v hv => (law v hv k).symm
    have ae : ∀ᵐ u ∂ν, ∀ v : ↥S, R v u = a u v k :=
      ae_all_iff.mpr fun v => Lp.coeFn_smul _ _
    have h := Lp.coeFn_finsetSum S R
    rw [tot] at h
    filter_upwards [ae,h,letter_orbit σ ν keep k] with u hu h1 h2
    rw [← h2,h1,Finset.sum_apply]
    exact Finset.sum_congr rfl fun v hv => (hu ⟨v,hv⟩).symm
  refine ⟨(n^(S.card+1)).factorial,Nat.factorial_pos _,?_⟩
  filter_upwards [ae_all_iff.mpr eq] with u hu
  apply orbit_period σ S (a u) (fun v => χ v (Multiplicative.ofAdd 1)) _ u hu
  intro v _ k
  unfold a
  rw [add_comm k,show Multiplicative.ofAdd (1+k) =
    Multiplicative.ofAdd (1:ℤ) * Multiplicative.ofAdd k from rfl,map_mul,mul_assoc]

omit [IsProbabilityMeasure ν] in
theorem periodic_finite (h : CommonPeriod σ ν) (v : Lp ℂ 2 ν) :
    (Set.range fun k => (shiftRep σ ν keep).action k v).Finite := by
  obtain ⟨p,hp,ok⟩ := h
  let P := shiftRep σ ν keep
  have pos : 0 < (p:ℤ) := Int.natCast_pos.mpr hp
  have per (v : Lp ℂ 2 ν) :
      Function.Periodic (fun k : ℤ => P.action (Multiplicative.ofAdd k) v) (p:ℤ) := by
    intro k
    apply Lp.ext
    filter_upwards [ok,symbolic_action σ ν keep v (Multiplicative.ofAdd (k+p)),
      symbolic_action σ ν keep v (Multiplicative.ofAdd k)] with u e a b
    refine a.trans (Eq.trans ?_ b.symm)
    change v (shift σ.img (k+p) u) = v (shift σ.img k u)
    have add : shift σ.img (k+p) u = shift σ.img k (shift σ.img p u) :=
      Subtype.ext (funext fun j => congrArg u.val (add_assoc j k p).symm)
    rw [add,e]
  change (Set.range fun k => P.action k v).Finite
  refine ((Set.finite_Ico 0 (p:ℤ)).image
    (fun k : ℤ => P.action (Multiplicative.ofAdd k) v)).subset ?_
  rintro _ ⟨t,rfl⟩
  let k := t.toAdd
  refine ⟨k % p,⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,?_⟩
  have e := (per v).zsmul (k / p) (k % p)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm,Int.emod_add_mul_ediv] at e
  exact e.symm

omit [IsProbabilityMeasure ν] in
theorem periodic_spectrum (h : CommonPeriod σ ν) : PureDiscreteSpectra (shiftRep σ ν keep) := by
  apply pureDiscrete_of_compact_orbits
  intro v
  exact subset_closure (Submodule.subset_span (periodic_finite σ ν keep h v).totallyBounded)

theorem symbol_identification :
    (originLetter σ ν ∈ Submodule.span ℂ {v | (shiftRep σ ν keep).IsEigenfunction v} ↔
      CommonPeriod σ ν) ∧
    (CommonPeriod σ ν ↔ ∀ v, v ∈ Submodule.span ℂ {u | (shiftRep σ ν keep).IsEigenfunction u}) := by
  have all (h : CommonPeriod σ ν) (v : Lp ℂ 2 ν) :=
    finite_orbit_span (shiftRep σ ν keep) v (periodic_finite σ ν keep h v)
  exact ⟨⟨finite_lines_period σ ν keep,fun h => all h _⟩,all,
    fun h => finite_lines_period σ ν keep (h _)⟩

end
end Ravel.History

/-! ## Invariant laws on the original orbit closure -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open Foundations.FiniteAdelicCarrier.Executable

theorem orbit_law {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : RealFlow Y) (cont : ∀ t, Continuous (F.act t))
    (orb : ∀ y, Continuous fun t => F.act t y) (x : Y) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ (∀ t, MeasurePreserving (F.act t) μ μ) ∧
      ∀ᵐ y ∂μ, y ∈ closure (Set.range fun t => F.act t x) := by
  let S := closure (Set.range fun t => F.act t x)
  have closed : IsClosed S := isClosed_closure
  have mem (t : ℝ) (y : S) : F.act t y.val ∈ S := by
    have incl : Set.range (fun s => F.act s x) ⊆ F.act t ⁻¹' S := by
      rintro _ ⟨s,rfl⟩
      exact subset_closure ⟨t+s,F.add_act t s x⟩
    exact closure_minimal incl (closed.preimage (cont t)) y.property
  let G : RealFlow S :=
    { act := fun t y => ⟨_,mem t y⟩
      zero_act := fun y => Subtype.ext (F.zero_act y.val)
      add_act := fun t s y => Subtype.ext (F.add_act t s y.val) }
  let : CompactSpace S := isCompact_iff_compactSpace.mp closed.isCompact
  let : Nonempty S := ⟨⟨F.act 0 x,subset_closure ⟨0,rfl⟩⟩⟩
  obtain ⟨ν,prob,inv⟩ := InvariantMeasure.exists_invariant G
    (fun t => ((cont t).comp continuous_subtype_val).subtype_mk _)
    (fun y => (orb y.val).subtype_mk _)
  have m : Measurable (Subtype.val : S → Y) := measurable_subtype_coe
  refine ⟨ν.map Subtype.val,Measure.isProbabilityMeasure_map_iff m.aemeasurable |>.mpr prob,?_,?_⟩
  · intro t
    refine ⟨(cont t).measurable,?_⟩
    rw [Measure.map_map (cont t).measurable m,
      show F.act t ∘ (Subtype.val : S → Y) = Subtype.val ∘ G.act t from rfl,
      ← Measure.map_map m (inv t).measurable,(inv t).map_eq]
  · exact (ae_map_iff m.aemeasurable closed.measurableSet).mpr
      (Filter.Eventually.of_forall fun y => y.property)

end
end Ravel.History

/-! ## Physical and symbolic conclusions for the original histories -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling PisotSpec.SingularTiling
open PisotSpec.CriticalCarrier TileChains ResetBranching UnmatchedDecay
variable {n : ℕ} (σ : Subst n) (ℓ : Fin n → ℝ)

/-- The observable and each mode refer to the same action and measure.
The algebraic span here means finite sums, before taking any closure. -/
def FlowReadings (μ : Measure (Hull σ ℓ)) [IsProbabilityMeasure μ]
    (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ) : Prop :=
  let P := flowProfile (flow σ ℓ) μ inv
  (∃ d : ℝ, 0 < d ∧ ∃ f : Lp ℂ 2 μ,
    f ≠ 0 ∧ ⇑f =ᵐ[μ] (window σ ℓ d).indicator (fun _ => (1:ℂ)) ∧
    (∀ t ∈ Set.Icc d (d+d), inner ℂ f (P.action (Multiplicative.ofAdd t) f) = 0) ∧
    f ∉ Submodule.span ℂ {v | P.IsEigenfunction v}) ∧
  (∀ r (h : ∀ a, ∃ z : ℤ, r * ℓ a = z),
    P.IsEigenfunction (mode σ ℓ μ r h) ∧
    ∀ t, P.action (Multiplicative.ofAdd t) (mode σ ℓ μ r h) =
      phaseAt (frequency r) t • mode σ ℓ μ r h) ∧
  (∀ r s (hr : ∀ a, ∃ z : ℤ, r * ℓ a = z) (hs : ∀ a, ∃ z : ℤ, s * ℓ a = z),
    r ≠ s → inner ℂ (mode σ ℓ μ r hr) (mode σ ℓ μ s hs) = 0)

theorem actual_flow (μ : Measure (Hull σ ℓ)) [IsProbabilityMeasure μ]
    (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ) : FlowReadings σ ℓ μ inv := by
  obtain ⟨d,hd⟩ := short_exists ℓ
  obtain ⟨f,nz,obs,hole⟩ := interval_correlation σ ℓ μ inv hd
  exact ⟨⟨d,hd.1,f,nz,obs,hole,no_finite_lines _ f nz hd.1 hole⟩,
    fun r h => ⟨mode_eigen σ ℓ μ inv r h,mode_action σ ℓ μ inv r h⟩,
    fun _ _ hr hs ne => orthogonal_modes σ ℓ μ inv hr hs ne⟩

/-- Every signed integer assignment supplies the whole frequency lattice
through the general clock formula, including reversals. -/
theorem integer_modes (a : Fin n → ℤ) (s : Fin n → ℝ) (hs : ∀ i, s i = a i)
    (μ : Measure (Hull σ (widths s))) [IsProbabilityMeasure μ]
    (inv : ∀ t, MeasurePreserving ((flow σ (widths s)).act t) μ μ) :
    ∃ v : ℤ → Lp ℂ 2 μ,
      (∀ k, v k ≠ 0 ∧ ∀ t, (flowProfile (flow σ (widths s)) μ inv).action
        (Multiplicative.ofAdd t) (v k) = phaseAt (frequency k) t • v k) ∧
      ∀ j k, j ≠ k → inner ℂ (v j) (v k) = 0 := by
  have hit (k : ℤ) (i : Fin n) : ∃ z : ℤ, (k:ℝ) * widths s i = z :=
    ⟨k * |a i|,by rw [widths,hs,Int.cast_mul,Int.cast_abs]⟩
  have facts := actual_flow σ (widths s) μ inv
  exact ⟨fun k => mode σ (widths s) μ k (hit k),
    fun k => ⟨(facts.2.1 k (hit k)).1.1,(facts.2.1 k (hit k)).2⟩,
    fun j k ne => facts.2.2 j k (hit j) (hit k) (fun e => ne (Int.cast_injective e))⟩

theorem actual_shift (ν : Measure (Words σ)) [IsProbabilityMeasure ν]
    (keep : ∀ k : ℤ, MeasurePreserving (shift σ.img k) ν ν) :
    (CommonPeriod σ ν ∧ PureDiscreteSpectra (shiftRep σ ν keep)) ∨
    (¬ CommonPeriod σ ν ∧ originLetter σ ν ∉
      Submodule.span ℂ {v | (shiftRep σ ν keep).IsEigenfunction v}) := by
  by_cases h : CommonPeriod σ ν
  · exact Or.inl ⟨h,periodic_spectrum σ ν keep h⟩
  · exact Or.inr ⟨h,mt (finite_lines_period σ ν keep) h⟩

theorem singular_sheet_spectrum {β : ℝ} (len : σ.LengthVec β ℓ) (ex : 1 < β)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family σ β ℓ (fun a b => a = b) lo hi S) (P : Tile n) (hP : P ∈ S) :
    SheetTiles σ β ℓ lo hi P ∧
    ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ),
      β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
      (∀ x : ℝ, ∃! i : ℤ, C.endpoint i ≤ x ∧ x < C.endpoint (i+1) ∧
        ∀ N : ℕ, i.natAbs ≤ N →
          ∃! A, Below σ (m+J+p*N) P A ∧ A.1 = C.label i ∧
            lft ℓ A = β^(J+p*N)*b + C.endpoint i ∧
            rgt ℓ A = β^(J+p*N)*b + C.endpoint (i+1) ∧
            lft ℓ A ≤ β^(J+p*N)*b + x ∧ β^(J+p*N)*b + x < rgt ℓ A) ∧
      ∃ (μ : Measure (Hull σ ℓ)) (_ : IsProbabilityMeasure μ)
        (inv : ∀ t, MeasurePreserving ((flow σ ℓ).act t) μ μ),
        (∀ᵐ T ∂μ, T ∈ closure (Set.range fun t => (flow σ ℓ).act t (Quotient.mk _ C))) ∧
        FlowReadings σ ℓ μ inv := by
  have sheet := every_singular_sheet len ex F P hP
  obtain ⟨m,J,p,b,C,l,r,hp,read⟩ := sheet.2
  have := physical_source_compact σ.img ℓ len.1
  have := HullObservables.hull_metrizable (σ := σ.img) len.1
  obtain ⟨μ,prob,inv,supp⟩ := orbit_law (flow σ ℓ) (physicalFlow_continuous _ _)
    (physicalFlow_orbit_continuous _ _) (Quotient.mk _ C)
  exact ⟨sheet,m,J,p,b,C,l,r,hp,read,μ,prob,inv,supp,actual_flow σ ℓ μ inv⟩

end
end Ravel.History

/-! ## Identifying every spectral line in a finite family -/

namespace Ravel.History
open MeasureTheory OriginalLegalWordSpace CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits Ravel.Suspension
open scoped Topology InnerProductSpace
noncomputable section

variable {I V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Choose the smallest remaining dimension. Adding any one test then
leaves the entire surviving subspace unchanged. -/
theorem finite_intersection (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (D : I → Submodule ℂ V) :
    ∃ s : Finset I, ∀ v ∈ W, (∀ i ∈ s, v ∈ D i) ↔ ∀ i, v ∈ D i := by
  classical
  let K (s : Finset I) : Submodule ℂ W := ⨅ i ∈ s, (D i).comap W.subtype
  have spec (s : Finset I) (v : W) : v ∈ K s ↔ ∀ i ∈ s, v.val ∈ D i := by
    simp only [K,Submodule.mem_iInf,Submodule.mem_comap,Submodule.subtype_apply]
  have has : ∃ m, ∃ s : Finset I, Module.finrank ℂ (K s) = m := ⟨_,∅,rfl⟩
  obtain ⟨s,least⟩ := Nat.find_spec has
  refine ⟨s,fun v hv => ⟨fun pass i => ?_,fun all j _ => all j⟩⟩
  have le : K (insert i s) ≤ K s := by
    intro u hu
    exact (spec s u).mpr fun j hj => (spec _ u).mp hu j (Finset.mem_insert_of_mem hj)
  have eq := Submodule.eq_of_le_of_finrank_le le
    (least.trans_le (Nat.find_min' has ⟨insert i s,rfl⟩))
  have h := (spec s ⟨v,hv⟩).mpr pass
  rw [← eq] at h
  exact (spec _ _).mp h i (Finset.mem_insert_self _ _)

/-- One finite list of actual operators identifies *all* joint lines
among the columns, even when their span is not invariant. -/
theorem identify_lines (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (A : I → Module.End ℂ V) :
    ∃ s : Finset I, ∀ v ∈ W,
      (∀ i ∈ s, A i v ∈ ℂ ∙ v) ↔ ∀ i, A i v ∈ ℂ ∙ v := by
  classical
  obtain ⟨a,ha⟩ := finite_intersection W (fun i => W.comap (A i))
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let T (i : I) : Module.End ℂ W := p.comp ((A i).comp W.subtype)
  obtain ⟨b,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=ℂ) (Set.range T)).mp
    (IsNoetherian.noetherian _)
  have exists_idx (t : ↥b) : ∃ i, T i = t.val := sub t.property
  choose idx rep using exists_idx
  refine ⟨a ∪ Finset.univ.image idx,fun v hv => ⟨fun h i => ?_,fun all j _ => all j⟩⟩
  have stays (j : I) : A j v ∈ W :=
    (ha v hv).mp (fun k hk => by
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (h k (Finset.mem_union_left _ hk))
      change A k v ∈ W
      exact hr ▸ W.smul_mem r hv) j
  let x : W := ⟨v,hv⟩
  have exact_read (j : I) : (T j x).val = A j v := by
    let y : W := ⟨A j v,stays j⟩
    exact congrArg Subtype.val (show p (W.subtype y) = y from LinearMap.congr_fun hp y)
  let E : Module.End ℂ W →ₗ[ℂ] V :=
    { toFun := fun t => (t x).val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have incl : Submodule.span ℂ (b : Set (Module.End ℂ W)) ≤ (ℂ ∙ v).comap E := by
    apply Submodule.span_le.mpr
    intro t ht
    let r : ↥b := ⟨t,ht⟩
    change (r.val x).val ∈ ℂ ∙ v
    rw [← rep r,exact_read]
    exact h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem idx (Finset.mem_univ r)))
  rw [← eq] at incl
  rw [← exact_read i]
  exact incl (Submodule.subset_span (Set.mem_range_self i))

theorem joint_cut (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (A : I → Module.End ℂ V) (c : I → ℂ) :
    ∃ s : Finset I, ∀ v ∈ W,
      (∀ i ∈ s, A i v = c i • v) ↔ ∀ i, A i v = c i • v := by
  obtain ⟨s,h⟩ := finite_intersection W (fun i => LinearMap.ker (A i - c i • LinearMap.id))
  simp only [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,sub_eq_zero] at h
  exact ⟨s,h⟩

theorem spectral_identification {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : SpectralProfile G H)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] :
    ∃ s : Finset G, ∀ v ∈ W,
      P.IsEigenfunction v ↔ v ≠ 0 ∧ ∀ t ∈ s, P.action t v ∈ ℂ ∙ v := by
  obtain ⟨s,h⟩ := identify_lines W P.action
  refine ⟨s,fun v hv => ?_⟩
  rw [h v hv]
  constructor
  · rintro ⟨nz,χ,_,e⟩
    exact ⟨nz,fun t => Submodule.mem_span_singleton.mpr ⟨χ t,(e t).symm⟩⟩
  · rintro ⟨nz,all⟩
    choose c hc using fun t => Submodule.mem_span_singleton.mp (all t)
    have inj := smul_left_injective ℂ nz
    let χ : G →* ℂ := {
      toFun := c
      map_one' := inj (by change c 1 • v = (1:ℂ) • v; rw [hc,P.action_one,LinearMap.id_apply,one_smul])
      map_mul' := fun t u => inj (by
        change c (t*u) • v = (c t * c u) • v
        rw [hc,P.action_mul,LinearMap.comp_apply,← hc u,map_smul,← hc t,
          smul_comm,mul_smul]) }
    refine ⟨nz,χ,fun t => ?_,fun t => (hc t).symm⟩
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr nz)
      ((norm_smul (c t) v).symm.trans ((congrArg norm (hc t)).trans
        ((P.norm_preserving t v).trans (one_mul _).symm)))

end
end Ravel.History

#print axioms Ravel.History.mode_eigen
#print axioms Ravel.History.orthogonal_modes
#print axioms Ravel.History.interval_correlation
#print axioms Ravel.History.no_finite_lines
#print axioms Ravel.History.finite_orbit_span
#print axioms Ravel.History.orbit_period
#print axioms Ravel.History.symbol_identification
#print axioms Ravel.History.actual_shift
#print axioms Ravel.History.actual_flow
#print axioms Ravel.History.integer_modes
#print axioms Ravel.History.singular_sheet_spectrum
#print axioms Ravel.History.finite_intersection
#print axioms Ravel.History.identify_lines
#print axioms Ravel.History.joint_cut
#print axioms Ravel.History.spectral_identification

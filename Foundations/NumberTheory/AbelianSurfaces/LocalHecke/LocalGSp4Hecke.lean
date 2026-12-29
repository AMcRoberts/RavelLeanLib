import Foundations.NumberTheory.AbelianSurfaces.ATG.IntegralLevel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CompactOpenLevel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpin

/-! Local Iwasawa decomposition, Borel characters, and exact spherical Hecke
eigenvalues on `GSp₄(ℚ_w) / GSp₄(ℤ_w)` using pure DVR linear algebra.

Zero Galois, zero Faltings, zero analytic sections or measure theory. -/
namespace Foundations.NumberTheory.AbelianSurfaces.LocalHecke

open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG
open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped NumberField.AdeleRing RestrictedProduct Classical

noncomputable section

abbrev Prime := HeightOneSpectrum (𝓞 ℚ)
abbrev LocalField (w : Prime) := w.adicCompletion ℚ
abbrev LocalInt (w : Prime) := w.adicCompletionIntegers ℚ

section ValuationHelpers

variable (w : Prime)

/-- Local uniformizer in `(LocalField w)ˣ` with valuation `exp (-1)`. -/
def localPi : (LocalField w)ˣ :=
  let π₀ : 𝓞 ℚ := w.intValuation_exists_uniformizer.choose
  have hval : w.intValuation π₀ = WithZero.exp (-1 : ℤ) :=
    w.intValuation_exists_uniformizer.choose_spec
  have hne₀ : π₀ ≠ 0 := by
    intro h; rw [h, map_zero] at hval; exact WithZero.zero_ne_coe hval
  Units.mk0 (algebraMap ℚ (LocalField w) (algebraMap (𝓞 ℚ) ℚ π₀))
    ((map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ ℚ)).mpr hne₀))

theorem val_localPi : Valued.v (localPi w).val = WithZero.exp (-1 : ℤ) := by
  unfold localPi
  change Valued.v (algebraMap ℚ (w.adicCompletion ℚ)
    (algebraMap (𝓞 ℚ) ℚ w.intValuation_exists_uniformizer.choose)) = _
  rw [Places.val_global, valuation_of_algebraMap]
  exact w.intValuation_exists_uniformizer.choose_spec

theorem localPi_mem_int : (localPi w).val ∈ LocalInt w := by
  rw [mem_adicCompletionIntegers, val_localPi]
  exact WithZero.exp_le_exp.mpr (by decide)

/-- The local uniformizer viewed in `LocalInt w`. -/
def localPiInt : LocalInt w := ⟨(localPi w).val, localPi_mem_int w⟩

/-- Integer valuation order `ord w x = - log (Valued.v x)` (so `ord w ϖ = 1`). -/
def ord (x : LocalField w) : ℤ := -WithZero.log (Valued.v x)

theorem ord_one : ord w 1 = 0 := by
  simp [ord]

theorem ord_localPi : ord w (localPi w).val = 1 := by
  simp [ord, val_localPi]

theorem ord_mul {x y : LocalField w} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord w (x * y) = ord w x + ord w y := by
  have hxv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hyv : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  simp only [ord, map_mul, WithZero.log_mul hxv hyv]
  ring

theorem ord_inv {x : LocalField w} (hx : x ≠ 0) : ord w x⁻¹ = -ord w x := by
  have h1 : ord w (x * x⁻¹) = ord w x + ord w x⁻¹ := ord_mul w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one] at h1
  omega

theorem ord_zpow (n : ℤ) : ord w ((localPi w).val ^ n) = n := by
  have hv : Valued.v ((localPi w).val ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, val_localPi, ← WithZero.exp_zsmul]
    simp [zsmul_eq_mul]
  simp [ord, hv]

theorem val_eq_exp_neg_ord {x : LocalField w} (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-ord w x) := by
  have hxv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  simp only [ord, neg_neg]
  exact (WithZero.exp_log hxv).symm

theorem mem_int_iff_ord_nonneg {x : LocalField w} (hx : x ≠ 0) :
    x ∈ LocalInt w ↔ 0 ≤ ord w x := by
  rw [mem_adicCompletionIntegers, val_eq_exp_neg_ord w hx, ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  omega

theorem val_eq_one_iff_ord_zero {x : LocalField w} (hx : x ≠ 0) :
    Valued.v x = 1 ↔ ord w x = 0 := by
  rw [val_eq_exp_neg_ord w hx, ← WithZero.exp_zero, WithZero.exp_inj]
  omega

theorem unit_mem_int_iff {u : (LocalField w)ˣ} :
    (u.val ∈ LocalInt w ∧ u.inv ∈ LocalInt w) ↔ ord w u.val = 0 := by
  have h1 : u.val ≠ 0 := u.ne_zero
  have h2 : u.val⁻¹ ≠ 0 := inv_ne_zero h1
  have hinv_eq : u.inv = u.val⁻¹ := eq_inv_of_mul_eq_one_right u.val_inv
  rw [hinv_eq, mem_int_iff_ord_nonneg w h1, mem_int_iff_ord_nonneg w h2, ord_inv w h1]
  omega

theorem mul_localPi_zpow_unit {x : LocalField w} (hx : x ≠ 0) :
    x * (localPi w).val ^ (-ord w x) ∈ LocalInt w ∧
    (x * (localPi w).val ^ (-ord w x))⁻¹ ∈ LocalInt w := by
  have hne : x * (localPi w).val ^ (-ord w x) ≠ 0 :=
    mul_ne_zero hx (zpow_ne_zero _ (localPi w).ne_zero)
  have ho : ord w (x * (localPi w).val ^ (-ord w x)) = 0 := by
    rw [ord_mul w hx (zpow_ne_zero _ (localPi w).ne_zero), ord_zpow]
    omega
  refine ⟨(mem_int_iff_ord_nonneg w hne).mpr (by omega), ?_⟩
  rw [mem_int_iff_ord_nonneg w (inv_ne_zero hne), ord_inv w hne, ho]
  omega

theorem val_le_iff_div_mem_int {x y : LocalField w} (hy : y ≠ 0) :
    Valued.v x ≤ Valued.v y ↔ x / y ∈ LocalInt w := by
  by_cases hx : x = 0
  · simp [hx, zero_mem]
  · rw [mem_int_iff_ord_nonneg w (div_ne_zero hx hy), div_eq_mul_inv,
      ord_mul w hx (inv_ne_zero hy), ord_inv w hy,
      val_eq_exp_neg_ord w hx, val_eq_exp_neg_ord w hy, WithZero.exp_le_exp]
    omega

/-- The residue field `O_w / (ϖ_w)`. -/
abbrev ResField (w : Prime) := LocalInt w ⧸ Ideal.span ({localPiInt w} : Set (LocalInt w))

/-- Canonical map `O_w → ResField w`. -/
def resMk : LocalInt w →+* ResField w :=
  Ideal.Quotient.mk (Ideal.span ({localPiInt w} : Set (LocalInt w)))

theorem resMk_eq_zero_iff (x : LocalInt w) :
    resMk w x = 0 ↔ Valued.v x.val < 1 := by
  rw [resMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have hval : x.val = (localPi w).val * a.val := congrArg Subtype.val ha
    rw [hval, map_mul, val_localPi]
    have ha' : Valued.v a.val ≤ 1 := (mem_adicCompletionIntegers (𝓞 ℚ) ℚ w).mp a.property
    have hlt : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
    exact (mul_le_of_le_one_right zero_le ha').trans_lt hlt
  · intro hlt
    by_cases hx : x.val = 0
    · refine ⟨0, Subtype.ext ?_⟩; simpa using hx
    · have ho : 1 ≤ ord w x.val := by
        rw [val_eq_exp_neg_ord w hx, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        omega
      have hquot : x.val / (localPi w).val ∈ LocalInt w := by
        rw [mem_int_iff_ord_nonneg w (div_ne_zero hx (localPi w).ne_zero),
          div_eq_mul_inv, ord_mul w hx (inv_ne_zero (localPi w).ne_zero),
          ord_inv w (localPi w).ne_zero, ord_localPi]
        omega
      refine ⟨⟨x.val / (localPi w).val, hquot⟩, Subtype.ext ?_⟩
      change x.val = (localPi w).val * (x.val / (localPi w).val)
      rw [mul_div_cancel₀ _ (localPi w).ne_zero]

theorem resMk_eq_iff (x y : LocalInt w) :
    resMk w x = resMk w y ↔ (x.val - y.val) / (localPi w).val ∈ LocalInt w := by
  rw [← sub_eq_zero, ← map_sub, resMk_eq_zero_iff]
  change Valued.v (x.val - y.val) < 1 ↔ (x.val - y.val) / (localPi w).val ∈ LocalInt w
  by_cases h0 : x.val - y.val = 0
  · simp [h0, (LocalInt w).zero_mem]
  · rw [val_eq_exp_neg_ord w h0, ← WithZero.exp_zero, WithZero.exp_lt_exp,
      mem_int_iff_ord_nonneg w (div_ne_zero h0 (localPi w).ne_zero),
      div_eq_mul_inv, ord_mul w h0 (inv_ne_zero (localPi w).ne_zero),
      ord_inv w (localPi w).ne_zero, ord_localPi]
    omega

/-- Ring isomorphism `𝓞 ℚ ⧸ w.asIdeal ≃+* ResField w`. -/
def resEquiv : (𝓞 ℚ ⧸ w.asIdeal) ≃+* ResField w := by
  let emb : 𝓞 ℚ →+* LocalInt w :=
    (algebraMap ℚ (LocalField w)).comp (algebraMap (𝓞 ℚ) ℚ) |>.codRestrict (LocalInt w) fun a => by
      rw [mem_adicCompletionIntegers]
      change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a)) ≤ 1
      rw [Places.val_global, valuation_of_algebraMap]
      exact w.intValuation_le_one a
  let f : 𝓞 ℚ →+* ResField w := (resMk w).comp emb
  have hker : ∀ a : 𝓞 ℚ, f a = 0 ↔ a ∈ w.asIdeal := by
    intro a
    change resMk w (emb a) = 0 ↔ a ∈ w.asIdeal
    rw [resMk_eq_zero_iff]
    change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a)) < 1 ↔ a ∈ w.asIdeal
    rw [Places.val_global, valuation_of_algebraMap]
    exact w.intValuation_lt_one_iff_mem a
  let φ : (𝓞 ℚ ⧸ w.asIdeal) →+* ResField w :=
    Ideal.Quotient.lift w.asIdeal f (fun a ha => (hker a).mpr ha)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((hker a).mp hx)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdense : DenseRange (algebraMap ℚ (LocalField w)) :=
      HeightOneSpectrum.denseRange_algebraMap (K := ℚ) w
    have hopen : IsOpen {z : LocalField w | Valued.v (z - x.val) < 1} := by
      have heq : {z : LocalField w | Valued.v (z - x.val) < 1} =
          (fun z : LocalField w => (z - x.val) * (localPi w)⁻¹.val) ⁻¹'
            (LocalInt w : Set (LocalField w)) := by
        ext z
        change Valued.v (z - x.val) < 1 ↔ (z - x.val) * (localPi w)⁻¹.val ∈ LocalInt w
        by_cases h0 : z - x.val = 0
        · simp [h0, zero_mem]
        · have hne : (z - x.val) * (localPi w)⁻¹.val ≠ 0 := mul_ne_zero h0 (localPi w)⁻¹.ne_zero
          rw [val_eq_exp_neg_ord w h0, ← WithZero.exp_zero, WithZero.exp_lt_exp,
            mem_int_iff_ord_nonneg w hne, ord_mul w h0 (localPi w)⁻¹.ne_zero,
            show (localPi w)⁻¹.val = (localPi w).val⁻¹ from rfl,
            ord_inv w (localPi w).ne_zero, ord_localPi]
          omega
      rw [heq]
      exact (Valued.isOpen_valuationSubring (LocalField w)).preimage
        ((continuous_id.sub continuous_const).mul continuous_const)
    have hne : {z : LocalField w | Valued.v (z - x.val) < 1}.Nonempty :=
      ⟨x.val, by simp only [Set.mem_setOf_eq, sub_self, map_zero]; exact zero_lt_one⟩
    obtain ⟨y, hr, r, hy⟩ := hdense.inter_open_nonempty _ hopen hne
    rw [← hy] at hr
    have hr_int : Valued.v (algebraMap ℚ (LocalField w) r) ≤ 1 := by
      have h1 : algebraMap ℚ (LocalField w) r = (algebraMap ℚ (LocalField w) r - x.val) + x.val := by ring
      rw [h1]
      exact (Valuation.map_add_le_max' Valued.v _ _).trans
        (max_le hr.le ((mem_adicCompletionIntegers (𝓞 ℚ) ℚ w).mp x.property))
    have hval_r : w.valuation ℚ r ≤ 1 := by
      rwa [Places.val_global] at hr_int
    let num : 𝓞 ℚ := (r.num : 𝓞 ℚ)
    let den : 𝓞 ℚ := (r.den : 𝓞 ℚ)
    have hden_ne : (den : ℚ) ≠ 0 := by
      change ((r.den : ℤ) : ℚ) ≠ 0
      exact_mod_cast r.den_nz
    have hr_eq : r = (algebraMap (𝓞 ℚ) ℚ num) / (algebraMap (𝓞 ℚ) ℚ den) := by
      change r = (r.num : ℚ) / (r.den : ℚ)
      exact (Rat.num_div_den r).symm
    -- If `den ∈ w.asIdeal`, divide both by `w` via `r.reduced`? Better: `num` and `den` are coprime in `ℤ`!
    have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
    have hden_not_mem : den ∉ w.asIdeal := by
      intro hmem
      have hden_lt : w.intValuation den < 1 := (w.intValuation_lt_one_iff_mem den).mpr hmem
      have hnum_lt : w.intValuation num < 1 := by
        rw [hr_eq, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap] at hval_r
        have hden_ne' : w.intValuation den ≠ 0 := by
          intro h0; apply hden_ne
          rw [← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ)] at h0
          have := (Valuation.zero_iff (w.valuation ℚ)).mp h0
          simpa using this
        have hle_den : w.intValuation num ≤ w.intValuation den := by
          have := mul_le_mul_of_nonneg_right hval_r (zero_le : 0 ≤ w.intValuation den)
          simpa [div_mul_cancel₀ _ hden_ne'] using this
        exact hle_den.trans_lt hden_lt
      have hnum_mem : num ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem num).mp hnum_lt
      obtain ⟨s, t, hst⟩ := hcop
      have h1 : (1 : 𝓞 ℚ) ∈ w.asIdeal := by
        have heq : (s : 𝓞 ℚ) * num + (t : 𝓞 ℚ) * den = 1 := by
          apply Subtype.ext
          change (s : ℚ) * r.num + (t : ℚ) * (r.den : ℤ) = 1
          exact_mod_cast hst
        rw [← heq]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hnum_mem)
          (w.asIdeal.mul_mem_left _ hmem)
      exact w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hmax : w.asIdeal.IsMaximal := w.isMaximal
    letI : w.asIdeal.IsMaximal := hmax
    letI : Field (𝓞 ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hden_qne : Ideal.Quotient.mk w.asIdeal den ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp hden_not_mem
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk w.asIdeal den)⁻¹
    have hbb' : 1 - den * b' ∈ w.asIdeal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, map_mul, hb', mul_inv_cancel₀ hden_qne, sub_self]
    refine ⟨Ideal.Quotient.mk w.asIdeal (num * b'), ?_⟩
    change resMk w (emb (num * b')) = resMk w x
    rw [← sub_eq_zero, ← map_sub, resMk_eq_zero_iff]
    change Valued.v (algebraMap ℚ (LocalField w) (algebraMap (𝓞 ℚ) ℚ (num * b')) - x.val) < 1
    have hsplit : algebraMap ℚ (LocalField w) (algebraMap (𝓞 ℚ) ℚ (num * b')) - x.val =
        (algebraMap ℚ (LocalField w) (algebraMap (𝓞 ℚ) ℚ (num * b')) - algebraMap ℚ (LocalField w) r) +
        (algebraMap ℚ (LocalField w) r - x.val) := by ring
    rw [hsplit]
    refine (Valuation.map_add_le_max' Valued.v _ _).trans_lt (max_lt ?_ hr)
    rw [← map_sub]
    change Valued.v (algebraMap ℚ (LocalField w) (algebraMap (𝓞 ℚ) ℚ (num * b') - r)) < 1
    rw [Places.val_global]
    have hdiff : algebraMap (𝓞 ℚ) ℚ (num * b') - r =
        -r * algebraMap (𝓞 ℚ) ℚ (1 - den * b') := by
      rw [hr_eq, map_sub, map_one, map_mul, map_mul]
      field_simp [hden_ne]
      ring
    rw [hdiff, map_mul, Valuation.map_neg, valuation_of_algebraMap]
    have hlt1 : w.intValuation (1 - den * b') < 1 :=
      (w.intValuation_lt_one_iff_mem _).mpr hbb'
    exact (mul_le_of_le_one_left zero_le hval_r).trans_lt hlt1
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

instance resIdeal_isMaximal : (Ideal.span ({localPiInt w} : Set (LocalInt w))).IsMaximal := by
  let _ : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine ⟨⟨1, 0, ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · intro h
    have h0 := congrArg (resEquiv w).symm h
    rw [map_one, map_zero] at h0
    exact one_ne_zero h0
  · obtain ⟨y, hy⟩ := (resEquiv w).surjective x
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact hx hy.symm
    exact ⟨resEquiv w y⁻¹, by rw [← hy, ← map_mul, mul_inv_cancel₀ hy0, map_one]⟩

instance resField_field : Field (ResField w) :=
  Ideal.Quotient.field (Ideal.span ({localPiInt w} : Set (LocalInt w)))

instance resField_fintype : Fintype (ResField w) := by
  haveI : Finite (𝓞 ℚ ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (qNorm_pos w).ne'
  letI : Fintype (𝓞 ℚ ⧸ w.asIdeal) := Fintype.ofFinite _
  exact Fintype.ofEquiv (𝓞 ℚ ⧸ w.asIdeal) (resEquiv w).toEquiv

theorem card_resField : Fintype.card (ResField w) = qNorm w := by
  have : Finite (𝓞 ℚ ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (qNorm_pos w).ne'
  letI : Fintype (𝓞 ℚ ⧸ w.asIdeal) := Fintype.ofFinite _
  rw [Fintype.card_congr (resEquiv w).symm.toEquiv, ← Nat.card_eq_fintype_card]
  rfl

/-- Chosen section `ResField w → LocalInt w` with `resLift 0 = 0`. -/
def resLift (a : ResField w) : LocalInt w :=
  if a = 0 then 0 else Quotient.out a

theorem resMk_resLift (a : ResField w) : resMk w (resLift w a) = a := by
  unfold resLift
  split_ifs with h
  · rw [h, map_zero]
  · exact Quotient.out_eq' a

theorem resLift_zero : resLift w 0 = 0 := by simp [resLift]

end ValuationHelpers

/-! ### 2. Local `K_w = GSp₄(O_w)`, Siegel Borel `B_w`, and Iwasawa Decomposition -/

section LocalIwasawa

variable (w : Prime)

/-- Local hyperspecial maximal compact subgroup `K_w = GSp₄(O_w) ≤ GSp (LocalField w)`. -/
def localK : Subgroup (GSp (LocalField w)) where
  carrier := { g |
    (∀ i j, (standard _ g).val i j ∈ LocalInt w) ∧
    (∀ i j, (standard _ g⁻¹).val i j ∈ LocalInt w) ∧
    (multiplier _ g).val ∈ LocalInt w ∧
    (multiplier _ g⁻¹).val ∈ LocalInt w }
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_, (LocalInt w).one_mem, (LocalInt w).one_mem⟩
    · by_cases h : i = j <;> simp [h, (LocalInt w).one_mem, (LocalInt w).zero_mem]
    · by_cases h : i = j <;> simp [h, (LocalInt w).one_mem, (LocalInt w).zero_mem]
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨fun i j => ?_, fun i j => ?_, mul_mem ha3 hb3, ?_⟩
    · change ((standard _ a).val * (standard _ b).val) i j ∈ LocalInt w
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (ha1 i k) (hb1 k j)
    · rw [_root_.mul_inv_rev]
      change ((standard _ b⁻¹).val * (standard _ a⁻¹).val) i j ∈ LocalInt w
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hb2 i k) (ha2 k j)
    · rw [_root_.mul_inv_rev, map_mul, Units.val_mul]
      exact mul_mem hb4 ha4
  inv_mem' := by
    rintro a ⟨h1, h2, h3, h4⟩
    refine ⟨h2, by simpa using h1, h4, by simpa using h3⟩

/-- Helper to construct an element of `localK w` from an `Sp₄(O_w)` matrix (`ν = 1`). -/
def spOfInt (M : Four (LocalField w)) (hM : ∀ i j, M i j ∈ LocalInt w)
    (hsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w)) :
    localK w := by
  let Minv : Four (LocalField w) := -(Matrix.J (Fin 2) (LocalField w)) * Mᵀ * Matrix.J (Fin 2) (LocalField w)
  have hJ2 : Matrix.J (Fin 2) (LocalField w) * Matrix.J (Fin 2) (LocalField w) = -1 := by
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hMinv_M : Minv * M = 1 := by
    dsimp only [Minv]
    calc
      -(Matrix.J (Fin 2) (LocalField w)) * Mᵀ * Matrix.J (Fin 2) (LocalField w) * M
          = -(Matrix.J (Fin 2) (LocalField w)) * (Mᵀ * Matrix.J (Fin 2) (LocalField w) * M) := by
              simp [Matrix.mul_assoc]
      _ = -(Matrix.J (Fin 2) (LocalField w)) * Matrix.J (Fin 2) (LocalField w) := by rw [hsym]
      _ = -(Matrix.J (Fin 2) (LocalField w) * Matrix.J (Fin 2) (LocalField w)) := by rw [Matrix.neg_mul]
      _ = 1 := by rw [hJ2, neg_neg]
  have hM_Minv : M * Minv = 1 := mul_eq_one_comm.mp hMinv_M
  let u : (Four (LocalField w))ˣ := ⟨M, Minv, hM_Minv, hMinv_M⟩
  let g : GSp (LocalField w) := ⟨(u, 1), by
    show Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = (1 : LocalField w) • Matrix.J (Fin 2) (LocalField w)
    simpa [one_smul] using hsym⟩
  have hMinv_int : ∀ i j, Minv i j ∈ LocalInt w := by
    have hJ_int : ∀ i j, Matrix.J (Fin 2) (LocalField w) i j ∈ LocalInt w := by
      intro i j
      rcases i with a | a <;> rcases j with b | b <;>
        simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply]
      · exact zero_mem _
      · by_cases h : a = b <;> simp [h, one_mem, zero_mem]
      · by_cases h : a = b <;> simp [h, neg_mem, one_mem, zero_mem]
      · exact zero_mem _
    intro i j
    dsimp only [Minv]
    rw [Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ (hJ_int k j)
    rw [Matrix.mul_apply]
    refine sum_mem fun l _ => mul_mem ?_ (hM k l)
    exact neg_mem (hJ_int i l)
  exact ⟨g, ⟨hM, hMinv_int, one_mem _, one_mem _⟩⟩

theorem spOfInt_val (M : Four (LocalField w)) (hM : ∀ i j, M i j ∈ LocalInt w)
    (hsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w)) :
    (standard _ (spOfInt w M hM hsym).val).val = M := rfl

/-- Siegel Borel subgroup `B_w ≤ GSp (LocalField w)`: upper-triangular on `⟨e₁, e₂⟩`,
`C = 0`, lower-triangular on `⟨f₁, f₂⟩`. -/
def localB : Subgroup (GSp (LocalField w)) where
  carrier := { b |
    (standard _ b).val (.inl 1) (.inl 0) = 0 ∧
    (∀ i j, (standard _ b).val (.inr i) (.inl j) = 0) ∧
    (standard _ b).val (.inr 0) (.inr 1) = 0 }
  one_mem' := by
    refine ⟨by simp, fun i j => by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, haC, haD⟩ ⟨hb1, hbC, hbD⟩
    refine ⟨?_, fun i j => ?_, ?_⟩
    · change ((standard _ a).val * (standard _ b).val) (.inl 1) (.inl 0) = 0
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [ha1, hb1, hbC]
    · change ((standard _ a).val * (standard _ b).val) (.inr i) (.inl j) = 0
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [haC, hbC]
    · change ((standard _ a).val * (standard _ b).val) (.inr 0) (.inr 1) = 0
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [haC, haD, hbD]
  inv_mem' := by
    rintro a ⟨ha1, haC, haD⟩
    -- Use `a⁻¹ = ν⁻¹ * (-J) * aᵀ * J` from `aᵀ * J * a = ν • J`!
    have hinv : (standard _ a⁻¹).val =
        ((multiplier _ a)⁻¹ : (LocalField w)ˣ).val •
          (-(Matrix.J (Fin 2) (LocalField w)) * (standard _ a).valᵀ * Matrix.J (Fin 2) (LocalField w)) := by
      have hsym : (standard _ a).valᵀ * Matrix.J (Fin 2) (LocalField w) * (standard _ a).val =
          (multiplier _ a).val • Matrix.J (Fin 2) (LocalField w) := a.property
      have hJ2 : Matrix.J (Fin 2) (LocalField w) * Matrix.J (Fin 2) (LocalField w) = -1 := by
        ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      have hmul : (((multiplier _ a)⁻¹ : (LocalField w)ˣ).val •
          (-(Matrix.J (Fin 2) (LocalField w)) * (standard _ a).valᵀ * Matrix.J (Fin 2) (LocalField w))) *
          (standard _ a).val = 1 := by
        rw [Matrix.smul_mul]
        calc
          ((multiplier _ a)⁻¹ : (LocalField w)ˣ).val •
              (-(Matrix.J (Fin 2) (LocalField w)) * (standard _ a).valᵀ * Matrix.J (Fin 2) (LocalField w) *
                (standard _ a).val)
              = ((multiplier _ a)⁻¹ : (LocalField w)ˣ).val •
                  (-(Matrix.J (Fin 2) (LocalField w)) *
                    ((standard _ a).valᵀ * Matrix.J (Fin 2) (LocalField w) * (standard _ a).val)) := by
                simp [Matrix.mul_assoc]
          _ = ((multiplier _ a)⁻¹ : (LocalField w)ˣ).val •
                  (-(Matrix.J (Fin 2) (LocalField w)) * ((multiplier _ a).val • Matrix.J (Fin 2) (LocalField w))) := by
                rw [hsym]
          _ = ((multiplier _ a)⁻¹.val * (multiplier _ a).val) •
                  (-(Matrix.J (Fin 2) (LocalField w) * Matrix.J (Fin 2) (LocalField w))) := by
                rw [Matrix.mul_smul, smul_smul, Matrix.neg_mul]
          _ = 1 := by rw [Units.inv_mul, one_smul, hJ2, neg_neg]
      have hleft : (standard _ a⁻¹).val * (standard _ a).val = 1 := (standard _ a).inv_val
      have hcancel := congrArg (· * (standard _ a⁻¹).val) (hleft.trans hmul.symm)
      have hr : (standard _ a).val * (standard _ a⁻¹).val = 1 := (standard _ a).val_inv
      simpa [Matrix.mul_assoc, hr] using hcancel
    have hentry : ∀ i j, (-(Matrix.J (Fin 2) (LocalField w)) * (standard _ a).valᵀ *
        Matrix.J (Fin 2) (LocalField w)) i j =
        match i, j with
        | .inl p, .inl q => (standard _ a).val (.inr q) (.inr p)
        | .inl p, .inr q => -(standard _ a).val (.inl q) (.inr p)
        | .inr p, .inl q => -(standard _ a).val (.inr q) (.inl p)
        | .inr p, .inr q => (standard _ a).val (.inl q) (.inl p) := by
      intro i j
      rcases i with p | p <;> rcases j with q | q <;>
        fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two]
    refine ⟨?_, fun i j => ?_, ?_⟩
    · change (standard _ a⁻¹).val (.inl 1) (.inl 0) = 0
      rw [hinv, Matrix.smul_apply, hentry]; dsimp only; rw [haD, smul_zero]
    · change (standard _ a⁻¹).val (.inr i) (.inl j) = 0
      rw [hinv, Matrix.smul_apply, hentry]; dsimp only; rw [haC, neg_zero, smul_zero]
    · change (standard _ a⁻¹).val (.inr 0) (.inr 1) = 0
      rw [hinv, Matrix.smul_apply, hentry]; dsimp only; rw [ha1, smul_zero]

/-- Any primitive integral vector `u : Index → LocalField w` (with `u i ∈ O_w` and some `u i₀ = 1`)
is the first column (`e₁`) of an explicit matrix `k ∈ localK w` (in fact `Sp₄(O_w)`). -/
private theorem primitive_first_col (u : Index → LocalField w)
    (hu : ∀ i, u i ∈ LocalInt w) (i₀ : Index) (hi₀ : u i₀ = 1) :
    ∃ k : localK w, ∀ i, (standard _ k.val).val i (.inl 0) = u i := by
  -- Helper: when `u (.inl 0) = 1`, explicit `M(a) * L(S)` gives first column `u`.
  have hbase : ∀ v : Index → LocalField w, (∀ i, v i ∈ LocalInt w) → v (.inl 0) = 1 →
      ∃ k : localK w, ∀ i, (standard _ k.val).val i (.inl 0) = v i := by
    intro v hv h0
    let a := v (.inl 1)
    let b := v (.inr 0)
    let d := v (.inr 1)
    let A : Matrix (Fin 2) (Fin 2) (LocalField w) := !![1, 0; a, 1]
    let D : Matrix (Fin 2) (Fin 2) (LocalField w) := !![1, -a; 0, 1]
    let S : Matrix (Fin 2) (Fin 2) (LocalField w) := !![b + a * d, d; d, 0]
    let M : Four (LocalField w) := fromBlocks A 0 0 D * fromBlocks 1 0 S 1
    have hM_int : ∀ i j, M i j ∈ LocalInt w := by
      intro i j
      have hA : ∀ p q, A p q ∈ LocalInt w := fun p q => by
        fin_cases p <;> fin_cases q <;> simp [A, a, hv, one_mem, zero_mem]
      have hD : ∀ p q, D p q ∈ LocalInt w := fun p q => by
        fin_cases p <;> fin_cases q <;>
          simp [D, a, hv, one_mem, zero_mem, neg_mem]
      have hS : ∀ p q, S p q ∈ LocalInt w := fun p q => by
        fin_cases p <;> fin_cases q <;>
          simp [S, a, b, d, hv, zero_mem, add_mem, mul_mem]
      dsimp only [M]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rcases i with p | p <;> rcases j with q | q
      · exact hA p q
      · exact zero_mem _
      · change (D * S) p q ∈ LocalInt w
        rw [Matrix.mul_apply]
        exact sum_mem fun l _ => mul_mem (hD p l) (hS l q)
      · exact hD p q
    have hM_sym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w) := by
      have h1 : (fromBlocks A 0 0 D)ᵀ * Matrix.J (Fin 2) (LocalField w) * (fromBlocks A 0 0 D) =
          Matrix.J (Fin 2) (LocalField w) := by
        rw [fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply]
        have hAD : Aᵀ * D = 1 := by
          ext p q; fin_cases p <;> fin_cases q <;> simp [A, D, Matrix.mul_apply, Fin.sum_univ_two]
        have hDA : Dᵀ * A = 1 := by
          ext p q; fin_cases p <;> fin_cases q <;> simp [A, D, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hAD, hDA]
      have h2 : (fromBlocks 1 0 S 1)ᵀ * Matrix.J (Fin 2) (LocalField w) * (fromBlocks 1 0 S 1) =
          Matrix.J (Fin 2) (LocalField w) := by
        rw [fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply]
        have hSt : Sᵀ = S := by ext p q; fin_cases p <;> fin_cases q <;> simp [S]
        simp [hSt]
      dsimp only [M]
      rw [Matrix.transpose_mul]
      calc
        (fromBlocks 1 0 S 1)ᵀ * (fromBlocks A 0 0 D)ᵀ * Matrix.J (Fin 2) (LocalField w) *
            (fromBlocks A 0 0 D * fromBlocks 1 0 S 1)
            = (fromBlocks 1 0 S 1)ᵀ * ((fromBlocks A 0 0 D)ᵀ * Matrix.J (Fin 2) (LocalField w) *
                fromBlocks A 0 0 D) * fromBlocks 1 0 S 1 := by simp [Matrix.mul_assoc]
        _ = (fromBlocks 1 0 S 1)ᵀ * Matrix.J (Fin 2) (LocalField w) * fromBlocks 1 0 S 1 := by rw [h1]
        _ = Matrix.J (Fin 2) (LocalField w) := h2
    refine ⟨spOfInt w M hM_int hM_sym, fun i => ?_⟩
    change M i (.inl 0) = v i
    dsimp only [M]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rcases i with p | p <;> fin_cases p
    · simpa [A] using h0.symm
    · simp [A, a]
    · simp [D, S, Matrix.mul_apply, Fin.sum_univ_two, a, b, d]
    · simp [D, S, Matrix.mul_apply, Fin.sum_univ_two, d]
  -- Reduce any `i₀ : Index` to `.inl 0` by an explicit Weyl permutation in `Sp₄(O_w)`!
  let W_swap12 : Four (LocalField w) :=
    fromBlocks !![0, 1; 1, 0] 0 0 !![0, 1; 1, 0]
  let W_J : Four (LocalField w) := Matrix.J (Fin 2) (LocalField w)
  have hW12_int : ∀ i j, W_swap12 i j ∈ LocalInt w := by
    intro i j
    rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [W_swap12, (LocalInt w).one_mem, (LocalInt w).zero_mem]
  have hW12_sym : W_swap12ᵀ * Matrix.J (Fin 2) (LocalField w) * W_swap12 = Matrix.J (Fin 2) (LocalField w) := by
    ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [W_swap12, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hWJ_int : ∀ i j, W_J i j ∈ LocalInt w := by
    intro i j
    rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [W_J, Matrix.J, (LocalInt w).one_mem, (LocalInt w).zero_mem, (LocalInt w).neg_mem]
  have hWJ_sym : W_Jᵀ * Matrix.J (Fin 2) (LocalField w) * W_J = Matrix.J (Fin 2) (LocalField w) := by
    ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [W_J, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  let k12 : localK w := spOfInt w W_swap12 hW12_int hW12_sym
  let kJ : localK w := spOfInt w W_J hWJ_int hWJ_sym
  -- Given `wp : localK w` such that `(wp⁻¹ *ᵥ u) (.inl 0) = 1`, we take `wp * k_base`.
  have hperm : ∃ wp : localK w, ((standard _ wp⁻¹.val).val *ᵥ u) (.inl 0) = 1 := by
    rcases i₀ with p | p <;> fin_cases p
    · refine ⟨1, ?_⟩
      change ((1 : Four (LocalField w)) *ᵥ u) (.inl 0) = 1
      simpa using hi₀
    · refine ⟨k12, ?_⟩
      have h12 : (standard _ k12⁻¹.val).val = W_swap12 := by
        have hsq : W_swap12 * W_swap12 = 1 := by
          ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [W_swap12, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hmul : (standard _ k12.val).val * W_swap12 = 1 := by rw [spOfInt_val]; exact hsq
        have hl : (standard _ k12⁻¹.val).val * (standard _ k12.val).val = 1 := (standard _ k12.val).inv_val
        have := congrArg ((standard _ k12⁻¹.val).val * ·) hmul
        simpa [Matrix.mul_assoc, hl] using this.symm
      rw [h12]
      simpa [mulVec, dotProduct, W_swap12, Fintype.sum_sum_type, Fin.sum_univ_two] using hi₀
    · refine ⟨kJ, ?_⟩
      have hJinv : (standard _ kJ⁻¹.val).val = -W_J := by
        have hsq : W_J * (-W_J) = 1 := by
          ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [W_J, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hmul : (standard _ kJ.val).val * (-W_J) = 1 := by rw [spOfInt_val]; exact hsq
        have hl : (standard _ kJ⁻¹.val).val * (standard _ kJ.val).val = 1 := (standard _ kJ.val).inv_val
        have := congrArg ((standard _ kJ⁻¹.val).val * ·) hmul
        simpa [Matrix.mul_assoc, hl] using this.symm
      rw [hJinv]
      simpa [mulVec, dotProduct, W_J, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two] using hi₀
    · refine ⟨kJ * k12, ?_⟩
      have h12 : (standard _ k12⁻¹.val).val = W_swap12 := by
        have hsq : W_swap12 * W_swap12 = 1 := by
          ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [W_swap12, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hmul : (standard _ k12.val).val * W_swap12 = 1 := by rw [spOfInt_val]; exact hsq
        have hl : (standard _ k12⁻¹.val).val * (standard _ k12.val).val = 1 := (standard _ k12.val).inv_val
        have := congrArg ((standard _ k12⁻¹.val).val * ·) hmul
        simpa [Matrix.mul_assoc, hl] using this.symm
      have hJinv : (standard _ kJ⁻¹.val).val = -W_J := by
        have hsq : W_J * (-W_J) = 1 := by
          ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [W_J, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hmul : (standard _ kJ.val).val * (-W_J) = 1 := by rw [spOfInt_val]; exact hsq
        have hl : (standard _ kJ⁻¹.val).val * (standard _ kJ.val).val = 1 := (standard _ kJ.val).inv_val
        have := congrArg ((standard _ kJ⁻¹.val).val * ·) hmul
        simpa [Matrix.mul_assoc, hl] using this.symm
      have h12J : (standard _ (kJ * k12)⁻¹.val).val = W_swap12 * (-W_J) := by
        rw [_root_.mul_inv_rev]
        change (standard _ k12⁻¹.val).val * (standard _ kJ⁻¹.val).val = _
        rw [h12, hJinv]
      rw [h12J, ← Matrix.mulVec_mulVec]
      simpa [mulVec, dotProduct, W_swap12, W_J, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two] using hi₀
  obtain ⟨wp, hwp⟩ := hperm
  let v : Index → LocalField w := (standard _ wp⁻¹.val).val *ᵥ u
  have hv_int : ∀ i, v i ∈ LocalInt w := fun i => by
    dsimp only [v, mulVec, dotProduct]
    exact sum_mem fun j _ => mul_mem (wp⁻¹.property.1 i j) (hu j)
  obtain ⟨k₀, hk₀⟩ := hbase v hv_int hwp
  refine ⟨wp * k₀, fun i => ?_⟩
  change ((standard _ wp.val).val * (standard _ k₀.val).val) i (.inl 0) = u i
  have hcol : ∀ j, ((standard _ wp.val).val * (standard _ k₀.val).val) j (.inl 0) =
      ((standard _ wp.val).val *ᵥ v) j := fun j => by
    rw [Matrix.mul_apply]
    simp only [mulVec, dotProduct, hk₀]
  rw [hcol i]
  dsimp only [v]
  rw [Matrix.mulVec_mulVec]
  have h1 : (standard _ wp.val).val * (standard _ wp⁻¹.val).val = 1 := by
    exact (standard _ wp.val).val_inv
  rw [h1, Matrix.one_mulVec]

/-- **Local Iwasawa Decomposition**: `GSp₄(ℚ_w) = B_w · K_w` by pure DVR elimination. -/
theorem iwasawa (g : GSp (LocalField w)) :
    ∃ (b : localB w) (k : localK w), g = b.val * k.val := by
  -- Step 1: kill column `e₁` below `(0, 0)` using `k₁ ∈ localK w`.
  let col0 : Index → LocalField w := fun i => (standard _ g⁻¹).val i (.inl 0)
  have hcol0_ne : ∃ i, col0 i ≠ 0 := by
    by_contra h
    push_neg at h
    have hmul := congrFun (congrFun ((standard _ g).val_inv) (.inl 0)) (.inl 0)
    rw [Matrix.mul_apply] at hmul
    have hzero : ∑ k : Index, (standard _ g).val (.inl 0) k * col0 k = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [h k]
    change ∑ k : Index, (standard _ g).val (.inl 0) k * col0 k = 1 at hmul
    rw [hzero] at hmul
    exact zero_ne_one hmul
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (col0 i)) Finset.univ_nonempty
  have hi₀_ne : col0 i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hcol0_ne
    have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (col0 j) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)
    have hpos₀ : (0 : WithZero (Multiplicative ℤ)) < Valued.v (col0 i₀) :=
      hpos.trans_le (hi₀_max j (Finset.mem_univ j))
    exact (Valuation.ne_zero_iff _).mp (zero_lt_iff.mp hpos₀)
  let u : Index → LocalField w := fun i => col0 i / col0 i₀
  have hu_int : ∀ i, u i ∈ LocalInt w := fun i =>
    (val_le_iff_div_mem_int w hi₀_ne).mp (hi₀_max i (Finset.mem_univ i))
  have hu_one : u i₀ = 1 := div_self hi₀_ne
  obtain ⟨k₁, hk₁⟩ := primitive_first_col w u hu_int i₀ hu_one
  let g₁ : GSp (LocalField w) := g * k₁.val
  have hg₁_col0 : ∀ i, (standard _ g₁).val i (.inl 0) =
      if i = .inl 0 then (col0 i₀)⁻¹ else 0 := by
    intro i
    change ((standard _ g).val * (standard _ k₁.val).val) i (.inl 0) = _
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Index, (standard _ g).val i j * (standard _ k₁.val).val j (.inl 0) =
        (col0 i₀)⁻¹ * ((standard _ g).val * (standard _ g⁻¹).val) i (.inl 0) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hk₁ j]
      dsimp only [u, col0]
      rw [div_eq_mul_inv]
      ring
    have hgg : (standard _ g).val * (standard _ g⁻¹).val = 1 := (standard _ g).val_inv
    rw [hsum, hgg]
    by_cases h : i = .inl 0 <;> simp [h, Matrix.one_apply]
  -- By symplecticity of `g₁`, row `f₁` (`.inr 0`) vanishes at `.inl 0`, `.inl 1`, `.inr 1`.
  have hlam_ne : (col0 i₀)⁻¹ ≠ 0 := inv_ne_zero hi₀_ne
  have hg₁_rowf1 : ∀ j, j ≠ .inr 0 → (standard _ g₁).val (.inr 0) j = 0 := by
    intro j hj
    have hsym := congrFun (congrFun g₁.property (.inl 0)) j
    change ((standard _ g₁).valᵀ * Matrix.J (Fin 2) (LocalField w) * (standard _ g₁).val) (.inl 0) j =
      (multiplier _ g₁).val * Matrix.J (Fin 2) (LocalField w) (.inl 0) j at hsym
    have hJ0 : Matrix.J (Fin 2) (LocalField w) (.inl 0) j = 0 := by
      rcases j with p | p <;> fin_cases p <;> simp_all [Matrix.J]
    rw [hJ0, mul_zero] at hsym
    have hlhs : ((standard _ g₁).valᵀ * Matrix.J (Fin 2) (LocalField w) * (standard _ g₁).val) (.inl 0) j =
        -((col0 i₀)⁻¹ * (standard _ g₁).val (.inr 0) j) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hg₁_col0, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply]
      simp
    rw [hlhs] at hsym
    exact (mul_eq_zero.mp (neg_eq_zero.mp hsym)).resolve_left hlam_ne
  -- Step 2: kill `(inr 1, inl 1)` using `k₂ ∈ SL₂(O_w) ↪ Sp₄(O_w)` acting only on `(e₂, f₂)`.
  let x := (standard _ g₁).val (.inr 1) (.inl 1)
  let y := (standard _ g₁).val (.inr 1) (.inr 1)
  have hk₂_exists : ∃ k₂ : localK w,
      (∀ i, (standard _ k₂.val).val i (.inl 0) = if i = .inl 0 then 1 else 0) ∧
      (∀ i, (standard _ k₂.val).val (.inr 0) i = if i = .inr 0 then 1 else 0) ∧
      (∀ i, (standard _ k₂.val).val i (.inr 0) = if i = .inr 0 then 1 else 0) ∧
      (standard _ (g₁ * k₂.val)).val (.inr 1) (.inl 1) = 0 := by
    by_cases hx : x = 0
    · refine ⟨1, fun i => by by_cases h : i = .inl 0 <;> simp [h],
        fun i => by by_cases h : i = .inr 0 <;> simp [h, eq_comm],
        fun i => by by_cases h : i = .inr 0 <;> simp [h], ?_⟩
      simpa [x] using hx
    · by_cases hle : Valued.v x ≤ Valued.v y
      · have hy : y ≠ 0 := by
          intro h0; rw [h0, map_zero] at hle
          exact ((Valuation.ne_zero_iff _).mpr hx) (le_antisymm hle zero_le)
        let c : LocalField w := -x / y
        have hc : c ∈ LocalInt w := by
          dsimp only [c]; rw [neg_div]
          exact neg_mem ((val_le_iff_div_mem_int w hy).mp hle)
        let M : Four (LocalField w) := fromBlocks 1 0 !![0, 0; 0, c] 1
        have hMint : ∀ i j, M i j ∈ LocalInt w := by
          intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
            simp [M, hc, one_mem, zero_mem]
        have hMsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w) := by
          ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
            simp [M, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        let k₂ := spOfInt w M hMint hMsym
        refine ⟨k₂, ?_, ?_, ?_, ?_⟩
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · change ((standard _ g₁).val * M) (.inr 1) (.inl 1) = 0
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [M, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hcalc : x * 1 + y * c = 0 := by
            dsimp only [c]; field_simp [hy]; ring
          simpa [x, y] using hcalc
      · push_neg at hle
        let c : LocalField w := y / x
        have hc : c ∈ LocalInt w := (val_le_iff_div_mem_int w hx).mp hle.le
        let M : Four (LocalField w) :=
          fromBlocks !![1, 0; 0, c] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0]
        have hMint : ∀ i j, M i j ∈ LocalInt w := by
          intro i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
            simp [M, hc, one_mem, zero_mem, neg_mem]
        have hMsym : Mᵀ * Matrix.J (Fin 2) (LocalField w) * M = Matrix.J (Fin 2) (LocalField w) := by
          ext i j; rcases i with p | p <;> rcases j with q | q <;> fin_cases p <;> fin_cases q <;>
            simp [M, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
        let k₂ := spOfInt w M hMint hMsym
        refine ⟨k₂, ?_, ?_, ?_, ?_⟩
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · intro i; rw [spOfInt_val]; rcases i with p | p <;> fin_cases p <;> simp [M]
        · change ((standard _ g₁).val * M) (.inr 1) (.inl 1) = 0
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [M, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hcalc : x * c + y * (-1) = 0 := by
            dsimp only [c]; field_simp [hx]; ring
          simpa [x, y] using hcalc
  obtain ⟨k₂, hk₂_col0, hk₂_rowf1, hk₂_colf1, hk₂_kill⟩ := hk₂_exists
  let b_val : GSp (LocalField w) := g₁ * k₂.val
  have hb_mem : b_val ∈ localB w := by
    have hcol0 : ∀ i, (standard _ b_val).val i (.inl 0) =
        if i = .inl 0 then (col0 i₀)⁻¹ else 0 := fun i => by
      change ((standard _ g₁).val * (standard _ k₂.val).val) i (.inl 0) = _
      rw [Matrix.mul_apply]
      simp only [hk₂_col0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hg₁_col0 i
    have hrowf1 : ∀ j, j ≠ .inr 0 → (standard _ b_val).val (.inr 0) j = 0 := fun j hj => by
      change ((standard _ g₁).val * (standard _ k₂.val).val) (.inr 0) j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = .inr 0
      · subst hl; rw [hk₂_rowf1 j, if_neg hj, mul_zero]
      · rw [hg₁_rowf1 l hl, zero_mul]
    refine ⟨by simpa using hcol0 (.inl 1), fun i j => ?_, hrowf1 (.inr 1) (by decide)⟩
    fin_cases i <;> fin_cases j
    · exact hrowf1 (.inl 0) (by decide)
    · exact hrowf1 (.inl 1) (by decide)
    · simpa using hcol0 (.inr 1)
    · exact hk₂_kill
  refine ⟨⟨b_val, hb_mem⟩, (k₁ * k₂)⁻¹, ?_⟩
  change g = (g * k₁.val * k₂.val) * (k₁.val * k₂.val)⁻¹
  simp [mul_assoc]

/-! ### 3. Unramified Borel Character `φ_w(α₁, α₂, β)` and Automatic Hecke Eigenvectorhood -/

theorem borel_diag_ne_zero (b : localB w) (i : Fin 2) :
    (standard _ b.val).val (.inl i) (.inl i) ≠ 0 := by
  intro h0
  have hmul : ((standard _ b.val⁻¹).val * (standard _ b.val).val) (.inl i) (.inl i) = 1 :=
    (congrFun (congrFun (standard _ b.val).inv_val (.inl i)) (.inl i)).trans (Matrix.one_apply_eq _)
  have hb_inv : b.val⁻¹ ∈ localB w := (localB w).inv_mem b.property
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at hmul
  fin_cases i
  · change (standard _ b.val).val (.inl 0) (.inl 0) = 0 at h0
    change ((standard _ b.val⁻¹).val (.inl 0) (.inl 0) * (standard _ b.val).val (.inl 0) (.inl 0) +
      (standard _ b.val⁻¹).val (.inl 0) (.inl 1) * (standard _ b.val).val (.inl 1) (.inl 0)) +
      ((standard _ b.val⁻¹).val (.inl 0) (.inr 0) * (standard _ b.val).val (.inr 0) (.inl 0) +
      (standard _ b.val⁻¹).val (.inl 0) (.inr 1) * (standard _ b.val).val (.inr 1) (.inl 0)) = 1 at hmul
    rw [h0, b.property.1, b.property.2.1 0 0, b.property.2.1 1 0] at hmul
    simp only [mul_zero, add_zero] at hmul
    exact zero_ne_one hmul
  · change (standard _ b.val).val (.inl 1) (.inl 1) = 0 at h0
    change ((standard _ b.val⁻¹).val (.inl 1) (.inl 0) * (standard _ b.val).val (.inl 0) (.inl 1) +
      (standard _ b.val⁻¹).val (.inl 1) (.inl 1) * (standard _ b.val).val (.inl 1) (.inl 1)) +
      ((standard _ b.val⁻¹).val (.inl 1) (.inr 0) * (standard _ b.val).val (.inr 0) (.inl 1) +
      (standard _ b.val⁻¹).val (.inl 1) (.inr 1) * (standard _ b.val).val (.inr 1) (.inl 1)) = 1 at hmul
    rw [h0, hb_inv.1, b.property.2.1 0 1, b.property.2.1 1 1] at hmul
    simp only [mul_zero, zero_mul, add_zero] at hmul
    exact zero_ne_one hmul

theorem borel_mul_diag (a b : localB w) (i : Fin 2) :
    (standard _ (a * b).val).val (.inl i) (.inl i) =
      (standard _ a.val).val (.inl i) (.inl i) * (standard _ b.val).val (.inl i) (.inl i) := by
  change ((standard _ a.val).val * (standard _ b.val).val) (.inl i) (.inl i) = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · simp [b.property.1, b.property.2.1]
  · simp [a.property.1, b.property.2.1]

/-- Multiplicative Borel character `χ_{α₁, α₂, β}(b) = α₁^{ord d₁} α₂^{ord d₂} β^{ord ν}`. -/
def borelChar (α₁ α₂ β : ℂˣ) (b : localB w) : ℂ :=
  (α₁ : ℂ) ^ ord w ((standard _ b.val).val (.inl 0) (.inl 0)) *
  (α₂ : ℂ) ^ ord w ((standard _ b.val).val (.inl 1) (.inl 1)) *
  (β : ℂ) ^ ord w (multiplier _ b.val).val

theorem borelChar_one (α₁ α₂ β : ℂˣ) : borelChar w α₁ α₂ β 1 = 1 := by
  simp [borelChar, ord_one]

theorem borelChar_mul (α₁ α₂ β : ℂˣ) (a b : localB w) :
    borelChar w α₁ α₂ β (a * b) = borelChar w α₁ α₂ β a * borelChar w α₁ α₂ β b := by
  unfold borelChar
  rw [borel_mul_diag w a b 0, borel_mul_diag w a b 1,
    ord_mul w (borel_diag_ne_zero w a 0) (borel_diag_ne_zero w b 0),
    ord_mul w (borel_diag_ne_zero w a 1) (borel_diag_ne_zero w b 1)]
  have hm : (multiplier _ (a * b).val).val = (multiplier _ a.val).val * (multiplier _ b.val).val := by
    change (multiplier _ (a.val * b.val)).val = _
    rw [map_mul, Units.val_mul]
  rw [hm, ord_mul w (multiplier _ a.val).ne_zero (multiplier _ b.val).ne_zero,
    zpow_add₀ α₁.ne_zero, zpow_add₀ α₂.ne_zero, zpow_add₀ β.ne_zero]
  ring

theorem borelChar_eq_one_of_mem_localK (α₁ α₂ β : ℂˣ) (b : localB w) (hb : b.val ∈ localK w) :
    borelChar w α₁ α₂ β b = 1 := by
  have hord_d (i : Fin 2) : ord w ((standard _ b.val).val (.inl i) (.inl i)) = 0 := by
    have h1 : (standard _ b.val).val (.inl i) (.inl i) ∈ LocalInt w := hb.1 (.inl i) (.inl i)
    have h2 : (standard _ b.val⁻¹).val (.inl i) (.inl i) ∈ LocalInt w := hb.2.1 (.inl i) (.inl i)
    have hprod : (standard _ b.val).val (.inl i) (.inl i) *
        (standard _ b.val⁻¹).val (.inl i) (.inl i) = 1 := by
      have h := borel_mul_diag w b b⁻¹ i
      rw [mul_inv_cancel] at h
      simpa using h.symm
    have hinv_eq : (standard _ b.val⁻¹).val (.inl i) (.inl i) =
        ((standard _ b.val).val (.inl i) (.inl i))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    have hne := borel_diag_ne_zero w b i
    have ho1 : 0 ≤ ord w ((standard _ b.val).val (.inl i) (.inl i)) :=
      (mem_int_iff_ord_nonneg w hne).mp h1
    have ho2 : 0 ≤ ord w (((standard _ b.val).val (.inl i) (.inl i))⁻¹) :=
      (mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mp (hinv_eq ▸ h2)
    rw [ord_inv w hne] at ho2
    omega
  have hord_m : ord w (multiplier _ b.val).val = 0 :=
    (unit_mem_int_iff w).mp ⟨hb.2.2.1, hb.2.2.2⟩
  simp [borelChar, hord_d 0, hord_d 1, hord_m]

/-- The local unramified principal series function `φ_w(α₁, α₂, β)` on `GSp₄(ℚ_w)`. -/
def phi (α₁ α₂ β : ℂˣ) (g : GSp (LocalField w)) : ℂ :=
  borelChar w α₁ α₂ β (iwasawa w g).choose

theorem phi_eq_of_decomp (α₁ α₂ β : ℂˣ) (b : localB w) (k : localK w) :
    phi w α₁ α₂ β (b.val * k.val) = borelChar w α₁ α₂ β b := by
  unfold phi
  set b' := (iwasawa w (b.val * k.val)).choose
  obtain ⟨k', hk'⟩ := (iwasawa w (b.val * k.val)).choose_spec
  have hrel : (b⁻¹ * b').val ∈ localK w := by
    have h : b.val⁻¹ * b'.val = k.val * k'.val⁻¹ := by
      calc
        b.val⁻¹ * b'.val = b.val⁻¹ * (b'.val * k'.val * k'.val⁻¹) := by simp [mul_assoc]
        _ = b.val⁻¹ * (b.val * k.val * k'.val⁻¹) := by rw [← hk']
        _ = k.val * k'.val⁻¹ := by simp [mul_assoc]
    change b.val⁻¹ * b'.val ∈ localK w
    rw [h]
    exact (localK w).mul_mem k.property ((localK w).inv_mem k'.property)
  have hmul : borelChar w α₁ α₂ β (b⁻¹ * b') = 1 :=
    borelChar_eq_one_of_mem_localK w α₁ α₂ β (b⁻¹ * b') hrel
  have heq : b' = b * (b⁻¹ * b') := by simp
  rw [heq, borelChar_mul, hmul, mul_one]

theorem phi_one (α₁ α₂ β : ℂˣ) : phi w α₁ α₂ β 1 = 1 := by
  have h := phi_eq_of_decomp w α₁ α₂ β 1 1
  simpa [borelChar_one] using h

theorem phi_mul_localK (α₁ α₂ β : ℂˣ) (g : GSp (LocalField w)) (k : localK w) :
    phi w α₁ α₂ β (g * k.val) = phi w α₁ α₂ β g := by
  obtain ⟨b, k₀, rfl⟩ := iwasawa w g
  rw [mul_assoc]
  exact (phi_eq_of_decomp w α₁ α₂ β b (k₀ * k)).trans (phi_eq_of_decomp w α₁ α₂ β b k₀).symm

theorem phi_localB_mul (α₁ α₂ β : ℂˣ) (b : localB w) (g : GSp (LocalField w)) :
    phi w α₁ α₂ β (b.val * g) = borelChar w α₁ α₂ β b * phi w α₁ α₂ β g := by
  obtain ⟨b₀, k₀, rfl⟩ := iwasawa w g
  rw [← mul_assoc]
  change phi w α₁ α₂ β ((b * b₀).val * k₀.val) = _
  rw [phi_eq_of_decomp w α₁ α₂ β (b * b₀) k₀,
    phi_eq_of_decomp w α₁ α₂ β b₀ k₀, borelChar_mul]

/-- **Automatic Local Hecke Eigenvector Theorem**:
For ANY `t : GSp (LocalField w)` with finite sheet space `Sheets (localK w) t`, `phi w α₁ α₂ β`
is automatically a right-Hecke eigenfunction of `t` on ALL of `GSp₄(ℚ_w)`! -/
theorem phi_hecke_eigen (α₁ α₂ β : ℂˣ) (t : GSp (LocalField w))
    [Fintype (Sheets (localK w) t)] (g : GSp (LocalField w)) :
    (∑ s : Sheets (localK w) t, phi w α₁ α₂ β (g * (Quotient.out s).val * t)) =
      (∑ s : Sheets (localK w) t, phi w α₁ α₂ β ((Quotient.out s).val * t)) *
        phi w α₁ α₂ β g := by
  obtain ⟨b, k, rfl⟩ := iwasawa w g
  rw [phi_eq_of_decomp w α₁ α₂ β b k]
  have hterm : ∀ s : Sheets (localK w) t,
      phi w α₁ α₂ β (b.val * k.val * (Quotient.out s).val * t) =
        borelChar w α₁ α₂ β b * phi w α₁ α₂ β (k.val * (Quotient.out s).val * t) := fun s => by
    have hassoc : b.val * k.val * (Quotient.out s).val * t =
        b.val * (k.val * (Quotient.out s).val * t) := by simp [mul_assoc]
    rw [hassoc, phi_localB_mul]
  simp_rw [hterm, ← Finset.mul_sum, mul_comm (borelChar w α₁ α₂ β b)]
  congr 1
  -- Left multiplication by `k` permutes `Sheets (localK w) t`!
  let lmul (c : localK w) (s : Sheets (localK w) t) : Sheets (localK w) t :=
    Quotient.liftOn' s (fun x => (QuotientGroup.mk (c * x) : Sheets (localK w) t)) (fun x y h => by
      apply QuotientGroup.eq.mpr
      have h' : x⁻¹ * y ∈ overlap (localK w) t := QuotientGroup.leftRel_apply.mp h
      simpa [mul_assoc] using h')
  let perm : Sheets (localK w) t ≃ Sheets (localK w) t :=
    { toFun := lmul k
      invFun := lmul k⁻¹
      left_inv := fun s => by
        induction s using QuotientGroup.induction_on with
        | _ x =>
          change (QuotientGroup.mk (k⁻¹ * (k * x)) : Sheets (localK w) t) = QuotientGroup.mk x
          simp [mul_assoc]
      right_inv := fun s => by
        induction s using QuotientGroup.induction_on with
        | _ x =>
          change (QuotientGroup.mk (k * (k⁻¹ * x)) : Sheets (localK w) t) = QuotientGroup.mk x
          simp [mul_assoc] }
  conv_rhs => rw [← Equiv.sum_comp perm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsame : QuotientGroup.mk (k * Quotient.out s) = (perm s : Sheets (localK w) t) := by
    have hq : QuotientGroup.mk (Quotient.out s) = s := Quotient.out_eq' s
    conv_rhs => rw [← hq]
    rfl
  have hrel : (Quotient.out (perm s))⁻¹ * (k * Quotient.out s) ∈ overlap (localK w) t :=
    QuotientGroup.eq.mp ((Quotient.out_eq' (perm s)).trans hsame.symm)
  have hmemK : t⁻¹ * ((Quotient.out (perm s))⁻¹.val * (k.val * (Quotient.out s).val)) * t ∈ localK w :=
    hrel
  let k' : localK w := ⟨_, hmemK⟩
  have heq : k.val * (Quotient.out s).val * t = (Quotient.out (perm s)).val * t * k'.val := by
    dsimp only [k']
    simp [mul_assoc]
  rw [heq, phi_mul_localK]

end LocalIwasawa

/-! ### 4. Purely Algebraic Satake Root Solver over `ℂ` -/

section SatakeSolver

/-- Given any `q ≠ 0` and any `(b, c) ∈ ℂ²`, solves purely algebraically over `ℂ` for
`α₁, α₂, β ∈ ℂˣ` matching all three spherical Hecke eigenvalues `(q⁻², b, c)`. -/
theorem exists_satake_params (q b c : ℂ) (hq : q ≠ 0) :
    ∃ α₁ α₂ β : ℂˣ,
      (α₁ : ℂ) * α₂ * (β : ℂ) ^ 2 = (q ^ 2)⁻¹ ∧
      (β : ℂ) + q * α₂ * β + q ^ 2 * α₁ * β + q ^ 3 * α₁ * α₂ * β = b ∧
      (α₂ : ℂ) * (β : ℂ) ^ 2 + q * α₁ * (β : ℂ) ^ 2 +
        q ^ 3 * α₁ * (α₂ : ℂ) ^ 2 * (β : ℂ) ^ 2 +
        q ^ 4 * (α₁ : ℂ) ^ 2 * α₂ * (β : ℂ) ^ 2 +
        (q ^ 2 - 1) * (α₁ * α₂ * (β : ℂ) ^ 2) = c := by
  -- Helper: solve `X² - s X + p = 0` over `ℂ`.
  have quad : ∀ s p : ℂ, ∃ x y : ℂ, x + y = s ∧ x * y = p := fun s p => by
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * p) (by decide : 0 < 2)
    refine ⟨(s + δ) / 2, (s - δ) / 2, by ring, ?_⟩
    have : ((s + δ) / 2) * ((s - δ) / 2) = (s ^ 2 - δ ^ 2) / 4 := by ring
    rw [this, hδ]; ring
  obtain ⟨t₁, t₂, ht_sum, ht_prod⟩ := quad b (q * c - q + q⁻¹)
  obtain ⟨r₁, r₄, hr14_sum, hr14_prod⟩ := quad t₁ q
  obtain ⟨r₂, r₃, hr23_sum, hr23_prod⟩ := quad t₂ q
  have hr1 : r₁ ≠ 0 := fun h => hq (by rw [← hr14_prod, h, zero_mul])
  have hr2 : r₂ ≠ 0 := fun h => hq (by rw [← hr23_prod, h, zero_mul])
  have hr3 : r₃ ≠ 0 := fun h => hq (by rw [← hr23_prod, h, mul_zero])
  let β : ℂˣ := Units.mk0 r₁ hr1
  let α₂ : ℂˣ := Units.mk0 (r₂ / (q * r₁)) (div_ne_zero hr2 (mul_ne_zero hq hr1))
  let α₁ : ℂˣ := Units.mk0 (r₃ / (q ^ 2 * r₁)) (div_ne_zero hr3 (mul_ne_zero (pow_ne_zero 2 hq) hr1))
  refine ⟨α₁, α₂, β, ?_, ?_, ?_⟩
  · change (r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) * r₁ ^ 2 = (q ^ 2)⁻¹
    field_simp [hq, hr1]
    rw [mul_comm r₃ r₂, hr23_prod]
  · change r₁ + q * (r₂ / (q * r₁)) * r₁ + q ^ 2 * (r₃ / (q ^ 2 * r₁)) * r₁ +
      q ^ 3 * (r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) * r₁ = b
    have h4 : q ^ 3 * (r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) * r₁ = r₄ := by
      field_simp [hq, hr1]
      rw [mul_comm r₃ r₂, hr23_prod, ← hr14_prod]
    have h2 : q * (r₂ / (q * r₁)) * r₁ = r₂ := by field_simp [hq, hr1]
    have h3 : q ^ 2 * (r₃ / (q ^ 2 * r₁)) * r₁ = r₃ := by field_simp [hq, hr1]
    rw [h2, h3, h4]
    linear_combination hr14_sum + hr23_sum + ht_sum
  · change (r₂ / (q * r₁)) * r₁ ^ 2 + q * (r₃ / (q ^ 2 * r₁)) * r₁ ^ 2 +
      q ^ 3 * (r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) ^ 2 * r₁ ^ 2 +
      q ^ 4 * (r₃ / (q ^ 2 * r₁)) ^ 2 * (r₂ / (q * r₁)) * r₁ ^ 2 +
      (q ^ 2 - 1) * ((r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) * r₁ ^ 2) = c
    have h1 : (r₂ / (q * r₁)) * r₁ ^ 2 = r₁ * r₂ / q := by field_simp [hq, hr1]
    have h2 : q * (r₃ / (q ^ 2 * r₁)) * r₁ ^ 2 = r₁ * r₃ / q := by field_simp [hq, hr1]
    have h3 : q ^ 3 * (r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) ^ 2 * r₁ ^ 2 = r₂ * r₄ / q := by
      field_simp [hq, hr1]
      rw [mul_comm r₃ r₂, hr23_prod, ← hr14_prod]
    have h4 : q ^ 4 * (r₃ / (q ^ 2 * r₁)) ^ 2 * (r₂ / (q * r₁)) * r₁ ^ 2 = r₃ * r₄ / q := by
      field_simp [hq, hr1]
      rw [mul_comm r₃ r₂, hr23_prod, ← hr14_prod]
    have h5 : (q ^ 2 - 1) * ((r₃ / (q ^ 2 * r₁)) * (r₂ / (q * r₁)) * r₁ ^ 2) = 1 - (q ^ 2)⁻¹ := by
      field_simp [hq, hr1]
      linear_combination (q ^ 2 - 1) * hr23_prod
    rw [h1, h2, h3, h4, h5]
    have hcross : r₁ * r₂ + r₁ * r₃ + r₂ * r₄ + r₃ * r₄ = q * c - q + q⁻¹ := by
      have : r₁ * r₂ + r₁ * r₃ + r₂ * r₄ + r₃ * r₄ = (r₁ + r₄) * (r₂ + r₃) := by ring
      rw [this, hr14_sum, hr23_sum, ht_prod]
    have hsum : r₁ * r₂ / q + r₁ * r₃ / q + r₂ * r₄ / q + r₃ * r₄ / q =
        (r₁ * r₂ + r₁ * r₃ + r₂ * r₄ + r₃ * r₄) / q := by ring
    rw [hsum, hcross]
    field_simp [hq]
    ring

end SatakeSolver

end
end Foundations.NumberTheory.AbelianSurfaces.LocalHecke


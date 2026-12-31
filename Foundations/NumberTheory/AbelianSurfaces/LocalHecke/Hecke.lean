import Foundations.NumberTheory.AbelianSurfaces.ATG.IntegralLevel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CompactOpenLevel
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpin

/-! General local Iwasawa decomposition, Borel characters, and exact spherical Hecke
eigenvalues via pure DVR linear algebra:
- Group-agnostic Iwasawa principal series and automatic Hecke eigenvectorhood (`iwasawaPhi`,
  `iwasawaPhi_hecke_eigen`);
- Arbitrary-rank `GL_n(ℚ_w) / GL_n(ℤ_w)` DVR Iwasawa decomposition and Satake solver
  (`iwasawaGL`, `phiGL_hecke_eigen`, `exists_satake_params_gl`);
- Symplectic specialization `GSp₄(ℚ_w) / GSp₄(ℤ_w)` (`iwasawa`, `phi_hecke_eigen`,
  `exists_satake_params`).

Zero Galois, zero Faltings, zero analytic sections or measure theory. -/
namespace Foundations.NumberTheory.AbelianSurfaces.LocalHecke

open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG
open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped NumberField.AdeleRing RestrictedProduct Classical

noncomputable section

/-! ### 0. Group-Agnostic Iwasawa Principal Series and Automatic Hecke Eigenvectorhood -/

section GeneralIwasawa

variable {G : Type} [Group G] (B K : Subgroup G)

/-- Principal series function `φ(b k) = χ(b)` attached to any Iwasawa decomposition
`G = B · K` and any character `χ : B →* ℂ` trivial on `B ∩ K`. -/
def iwasawaPhi (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (g : G) : ℂ :=
  χ (hiw g).choose

theorem iwasawaPhi_eq_of_decomp (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1) (b : B) (k : K) :
    iwasawaPhi B K hiw χ (b.val * k.val) = χ b := by
  unfold iwasawaPhi
  set b' := (hiw (b.val * k.val)).choose
  obtain ⟨k', hk'⟩ := (hiw (b.val * k.val)).choose_spec
  have hrel : (b⁻¹ * b').val ∈ K := by
    have h : b.val⁻¹ * b'.val = k.val * k'.val⁻¹ := by
      calc
        b.val⁻¹ * b'.val = b.val⁻¹ * (b'.val * k'.val * k'.val⁻¹) := by simp [mul_assoc]
        _ = b.val⁻¹ * (b.val * k.val * k'.val⁻¹) := by rw [← hk']
        _ = k.val * k'.val⁻¹ := by simp [mul_assoc]
    change b.val⁻¹ * b'.val ∈ K
    rw [h]
    exact K.mul_mem k.property (K.inv_mem k'.property)
  have hmul : χ (b⁻¹ * b') = 1 := hχK (b⁻¹ * b') hrel
  have heq : b' = b * (b⁻¹ * b') := by simp
  rw [heq, map_mul, hmul, mul_one]

theorem iwasawaPhi_one (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1) :
    iwasawaPhi B K hiw χ 1 = 1 := by
  have h := iwasawaPhi_eq_of_decomp B K hiw χ hχK 1 1
  simpa using h

theorem iwasawaPhi_mul_K (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1) (g : G) (k : K) :
    iwasawaPhi B K hiw χ (g * k.val) = iwasawaPhi B K hiw χ g := by
  obtain ⟨b, k₀, rfl⟩ := hiw g
  rw [mul_assoc]
  exact (iwasawaPhi_eq_of_decomp B K hiw χ hχK b (k₀ * k)).trans
    (iwasawaPhi_eq_of_decomp B K hiw χ hχK b k₀).symm

theorem iwasawaPhi_B_mul (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1) (b : B) (g : G) :
    iwasawaPhi B K hiw χ (b.val * g) = χ b * iwasawaPhi B K hiw χ g := by
  obtain ⟨b₀, k₀, rfl⟩ := hiw g
  rw [← mul_assoc]
  change iwasawaPhi B K hiw χ ((b * b₀).val * k₀.val) = _
  rw [iwasawaPhi_eq_of_decomp B K hiw χ hχK (b * b₀) k₀,
    iwasawaPhi_eq_of_decomp B K hiw χ hχK b₀ k₀, map_mul]

/-- **General Automatic Hecke Eigenvector Theorem**:
For ANY group `G` with Iwasawa decomposition `G = B · K`, any character `χ : B →* ℂ` trivial
on `B ∩ K`, and ANY `t : G` with finite sheet space `Sheets K t`, `iwasawaPhi` is
automatically a right-Hecke eigenfunction of `t` on ALL of `G`. -/
theorem iwasawaPhi_hecke_eigen (hiw : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (χ : B →* ℂ) (hχK : ∀ b : B, b.val ∈ K → χ b = 1)
    (t : G) [Fintype (Sheets K t)] (g : G) :
    (∑ s : Sheets K t, iwasawaPhi B K hiw χ (g * (Quotient.out s).val * t)) =
      (∑ s : Sheets K t, iwasawaPhi B K hiw χ ((Quotient.out s).val * t)) *
        iwasawaPhi B K hiw χ g := by
  obtain ⟨b, k, rfl⟩ := hiw g
  rw [iwasawaPhi_eq_of_decomp B K hiw χ hχK b k]
  have hterm : ∀ s : Sheets K t,
      iwasawaPhi B K hiw χ (b.val * k.val * (Quotient.out s).val * t) =
        χ b * iwasawaPhi B K hiw χ (k.val * (Quotient.out s).val * t) := fun s => by
    have hassoc : b.val * k.val * (Quotient.out s).val * t =
        b.val * (k.val * (Quotient.out s).val * t) := by simp [mul_assoc]
    rw [hassoc, iwasawaPhi_B_mul B K hiw χ hχK]
  simp_rw [hterm, ← Finset.mul_sum, mul_comm (χ b)]
  congr 1
  let lmul (c : K) (s : Sheets K t) : Sheets K t :=
    Quotient.liftOn' s (fun x => (QuotientGroup.mk (c * x) : Sheets K t)) (fun x y h => by
      apply QuotientGroup.eq.mpr
      have h' : x⁻¹ * y ∈ overlap K t := QuotientGroup.leftRel_apply.mp h
      simpa [mul_assoc] using h')
  let perm : Sheets K t ≃ Sheets K t :=
    { toFun := lmul k
      invFun := lmul k⁻¹
      left_inv := fun s => by
        induction s using QuotientGroup.induction_on with
        | _ x =>
          change (QuotientGroup.mk (k⁻¹ * (k * x)) : Sheets K t) = QuotientGroup.mk x
          simp
      right_inv := fun s => by
        induction s using QuotientGroup.induction_on with
        | _ x =>
          change (QuotientGroup.mk (k * (k⁻¹ * x)) : Sheets K t) = QuotientGroup.mk x
          simp }
  conv_rhs => rw [← Equiv.sum_comp perm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsame : QuotientGroup.mk (k * Quotient.out s) = (perm s : Sheets K t) := by
    have hq : QuotientGroup.mk (Quotient.out s) = s := Quotient.out_eq' s
    conv_rhs => rw [← hq]
    rfl
  have hrel : (Quotient.out (perm s))⁻¹ * (k * Quotient.out s) ∈ overlap K t :=
    QuotientGroup.eq.mp ((Quotient.out_eq' (perm s)).trans hsame.symm)
  have hmemK : t⁻¹ * ((Quotient.out (perm s))⁻¹.val * (k.val * (Quotient.out s).val)) * t ∈ K :=
    (mem_overlap K t _).mp hrel
  let k' : K := ⟨_, hmemK⟩
  have heq : k.val * (Quotient.out s).val * t = (Quotient.out (perm s)).val * t * k'.val := by
    dsimp only [k']
    simp [mul_assoc]
  rw [heq, iwasawaPhi_mul_K B K hiw χ hχK]

end GeneralIwasawa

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

/-- Multiplicative Borel character bundled as a `MonoidHom`. -/
def borelCharHom (α₁ α₂ β : ℂˣ) : localB w →* ℂ where
  toFun := borelChar w α₁ α₂ β
  map_one' := borelChar_one w α₁ α₂ β
  map_mul' := borelChar_mul w α₁ α₂ β

/-- The local unramified principal series function `φ_w(α₁, α₂, β)` on `GSp₄(ℚ_w)`,
obtained directly from the group-agnostic `iwasawaPhi`. -/
def phi (α₁ α₂ β : ℂˣ) (g : GSp (LocalField w)) : ℂ :=
  iwasawaPhi (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β) g

theorem phi_eq_of_decomp (α₁ α₂ β : ℂˣ) (b : localB w) (k : localK w) :
    phi w α₁ α₂ β (b.val * k.val) = borelChar w α₁ α₂ β b :=
  iwasawaPhi_eq_of_decomp (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β) b k

theorem phi_one (α₁ α₂ β : ℂˣ) : phi w α₁ α₂ β 1 = 1 :=
  iwasawaPhi_one (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β)

theorem phi_mul_localK (α₁ α₂ β : ℂˣ) (g : GSp (LocalField w)) (k : localK w) :
    phi w α₁ α₂ β (g * k.val) = phi w α₁ α₂ β g :=
  iwasawaPhi_mul_K (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β) g k

theorem phi_localB_mul (α₁ α₂ β : ℂˣ) (b : localB w) (g : GSp (LocalField w)) :
    phi w α₁ α₂ β (b.val * g) = borelChar w α₁ α₂ β b * phi w α₁ α₂ β g :=
  iwasawaPhi_B_mul (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β) b g

/-- **Automatic Local Hecke Eigenvector Theorem** for `GSp₄(ℚ_w)` (specialization of
`iwasawaPhi_hecke_eigen`). -/
theorem phi_hecke_eigen (α₁ α₂ β : ℂˣ) (t : GSp (LocalField w))
    [Fintype (Sheets (localK w) t)] (g : GSp (LocalField w)) :
    (∑ s : Sheets (localK w) t, phi w α₁ α₂ β (g * (Quotient.out s).val * t)) =
      (∑ s : Sheets (localK w) t, phi w α₁ α₂ β ((Quotient.out s).val * t)) *
        phi w α₁ α₂ β g :=
  iwasawaPhi_hecke_eigen (localB w) (localK w) (iwasawa w) (borelCharHom w α₁ α₂ β)
    (borelChar_eq_one_of_mem_localK w α₁ α₂ β) t g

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

/-! ### 5. General-Rank `GL_n(ℚ_w)` DVR Iwasawa, Borel Characters, and Satake Solver -/

section GeneralRankIwasawa

variable (w : Prime)

/-- Local maximal compact subgroup `GL_n(O_w) ≤ GL_n(ℚ_w)`. -/
def glK (n : ℕ) : Subgroup (GL (Fin n) (LocalField w)) where
  carrier := { g | (∀ i j, g.val i j ∈ LocalInt w) ∧ (∀ i j, g.inv i j ∈ LocalInt w) }
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · by_cases h : i = j <;> simp [h, (LocalInt w).one_mem, (LocalInt w).zero_mem]
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change (a.val * b.val) i j ∈ LocalInt w
      rw [Matrix.mul_apply]
      exact (LocalInt w).sum_mem fun k _ => mul_mem (ha.1 i k) (hb.1 k j)
    · change (b.inv * a.inv) i j ∈ LocalInt w
      rw [Matrix.mul_apply]
      exact (LocalInt w).sum_mem fun k _ => mul_mem (hb.2 i k) (ha.2 k j)
  inv_mem' {a} ha := ⟨ha.2, ha.1⟩

/-- Upper-triangular Borel subgroup `B_n(ℚ_w) ≤ GL_n(ℚ_w)`. -/
def glB (n : ℕ) : Subgroup (GL (Fin n) (LocalField w)) where
  carrier := { g | ∀ i j : Fin n, j < i → g.val i j = 0 }
  one_mem' := fun i j h => by
    have hne : i ≠ j := ne_of_gt h
    simp [hne]
  mul_mem' {a b} ha hb := fun i j h => by
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [ha i k hk, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le h (not_lt.mp hk)
      rw [hb k j hjk, mul_zero]
  inv_mem' {a} ha := by
    have hstep : ∀ m (j : Fin n), j.val = m →
        a.val j j ≠ 0 ∧ ∀ i : Fin n, j < i → a.inv i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hj
        have hcol : ∀ i : Fin n, j ≤ i → (a.inv * a.val) i j = a.inv i j * a.val j j := by
          intro i hji
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · intro k _ hkj
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · have hk_lt : k.val < m := hj ▸ hlt
              have hki : k < i := lt_of_lt_of_le hlt hji
              rw [(ih k.val hk_lt k rfl).2 i hki, zero_mul]
            · rw [ha k j hgt, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
        have hdiag : a.inv j j * a.val j j = 1 := by
          have h1 := congrFun (congrFun a.inv_val j) j
          rw [Matrix.one_apply_eq] at h1
          exact (hcol j le_rfl).symm.trans h1
        have hne : a.val j j ≠ 0 := right_ne_zero_of_mul_eq_one hdiag
        refine ⟨hne, fun i hji => ?_⟩
        have h0 : a.inv i j * a.val j j = 0 := by
          have h1 := congrFun (congrFun a.inv_val i) j
          rw [Matrix.one_apply_ne (ne_of_gt hji)] at h1
          exact (hcol i hji.le).symm.trans h1
        exact (mul_eq_zero.mp h0).resolve_right hne
    exact fun i j hji => (hstep j.val j rfl).2 i hji

theorem glB_diag_ne_zero {n : ℕ} (b : glB w n) (i : Fin n) : b.val.val i i ≠ 0 := by
  have hb_inv : ∀ r s : Fin n, s < r → b.val.inv r s = 0 := (glB w n).inv_mem b.property
  have h1 := congrFun (congrFun b.val.inv_val i) i
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · exact right_ne_zero_of_mul_eq_one h1
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hb_inv i k hlt, zero_mul]
    · rw [b.property k i hgt, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

theorem glB_mul_diag {n : ℕ} (a b : glB w n) (i : Fin n) :
    (a * b).val.val i i = a.val.val i i * b.val.val i i := by
  change (a.val.val * b.val.val) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [a.property i k hlt, zero_mul]
    · rw [b.property k i hgt, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- Construct a permutation matrix in `GL_n(O_w)` from any permutation `σ : Equiv.Perm (Fin n)`. -/
def glPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : glK w n :=
  let P : Matrix (Fin n) (Fin n) (LocalField w) := Matrix.of fun i j => if σ i = j then 1 else 0
  let Pinv : Matrix (Fin n) (Fin n) (LocalField w) := Matrix.of fun i j => if σ.symm i = j then 1 else 0
  have hPP : P * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp [P, Pinv]
      · simp [P, Pinv, h]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hPinvP : Pinv * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j
      · subst h; simp [P, Pinv]
      · simp [P, Pinv, h]
    · intro k _ hk; simp [Pinv, Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  ⟨⟨P, Pinv, hPP, hPinvP⟩, by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · dsimp [P, Pinv]; split_ifs <;> simp [(LocalInt w).one_mem, (LocalInt w).zero_mem]⟩

/-- Column-clear unipotent matrix in `GL_{n+1}(O_w)` subtracting `c j` times the last column
from each earlier column `j < Fin.last n`. -/
def glLastRowClear {n : ℕ} (c : Fin (n + 1) → LocalField w) (hc : ∀ j, c j ∈ LocalInt w) :
    glK w (n + 1) :=
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalField w) :=
    Matrix.of fun r s => (if r = s then 1 else 0) + (if r = Fin.last n ∧ s ≠ Fin.last n then -c s else 0)
  let Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalField w) :=
    Matrix.of fun r s => (if r = s then 1 else 0) + (if r = Fin.last n ∧ s ≠ Fin.last n then c s else 0)
  have hUU : U * Uinv = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin (n + 1), U i k * Uinv k j =
        (if i = k then Uinv k j else 0) +
        (if i = Fin.last n ∧ k ≠ Fin.last n then -c k * Uinv k j else 0) := fun k => by
      dsimp [U]
      by_cases hik : i = k
      · subst hik; simp
      · by_cases h2 : i = Fin.last n ∧ k ≠ Fin.last n
        · simp [h2, h2.2.symm]
        · simp [hik, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin (n + 1), if i = k then Uinv k j else 0) = Uinv i j := by
      simp
    have hs2 : (∑ k : Fin (n + 1), if i = Fin.last n ∧ k ≠ Fin.last n then -c k * Uinv k j else 0) =
        if i = Fin.last n ∧ j ≠ Fin.last n then -c j else 0 := by
      by_cases hi : i = Fin.last n
      · subst hi
        by_cases hj : j = Fin.last n
        · subst hj
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : k = Fin.last n
          · simp [hk]
          · simp [hk, Uinv]
        · simp only [true_and, hj, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp [hj, Uinv]
          · intro k _ hkj
            by_cases hk : k = Fin.last n
            · simp [hk]
            · simp [hk, Uinv, hkj]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      · simp [hi]
    rw [hs1, hs2]
    dsimp [Uinv]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · by_cases hlast : i = Fin.last n ∧ j ≠ Fin.last n
      · simp [hlast, hlast.2.symm, Matrix.one_apply_ne hij]
      · simp [hij, hlast, Matrix.one_apply_ne hij]
  have hUinvU : Uinv * U = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin (n + 1), Uinv i k * U k j =
        (if i = k then U k j else 0) +
        (if i = Fin.last n ∧ k ≠ Fin.last n then c k * U k j else 0) := fun k => by
      dsimp [Uinv]
      by_cases hik : i = k
      · subst hik; simp
      · by_cases h2 : i = Fin.last n ∧ k ≠ Fin.last n
        · simp [h2, h2.2.symm]
        · simp [hik, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin (n + 1), if i = k then U k j else 0) = U i j := by simp
    have hs2 : (∑ k : Fin (n + 1), if i = Fin.last n ∧ k ≠ Fin.last n then c k * U k j else 0) =
        if i = Fin.last n ∧ j ≠ Fin.last n then c j else 0 := by
      by_cases hi : i = Fin.last n
      · subst hi
        by_cases hj : j = Fin.last n
        · subst hj
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : k = Fin.last n
          · simp [hk]
          · simp [hk, U]
        · simp only [true_and, hj, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp [hj, U]
          · intro k _ hkj
            by_cases hk : k = Fin.last n
            · simp [hk]
            · simp [hk, U, hkj]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      · simp [hi]
    rw [hs1, hs2]
    dsimp [U]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · by_cases hlast : i = Fin.last n ∧ j ≠ Fin.last n
      · simp [hlast, hlast.2.symm, Matrix.one_apply_ne hij]
      · simp [hij, hlast, Matrix.one_apply_ne hij]
  ⟨⟨U, Uinv, hUU, hUinvU⟩, by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change (if i = j then (1 : LocalField w) else 0) +
        (if i = Fin.last n ∧ j ≠ Fin.last n then -c j else 0) ∈ LocalInt w
      exact add_mem
        (by split_ifs <;> simp [(LocalInt w).one_mem, (LocalInt w).zero_mem])
        (by split_ifs <;> simp [neg_mem (hc j), (LocalInt w).zero_mem])
    · change (if i = j then (1 : LocalField w) else 0) +
        (if i = Fin.last n ∧ j ≠ Fin.last n then c j else 0) ∈ LocalInt w
      exact add_mem
        (by split_ifs <;> simp [(LocalInt w).one_mem, (LocalInt w).zero_mem])
        (by split_ifs <;> simp [hc j, (LocalInt w).zero_mem])⟩

/-- Embed `GL_n(O_w)` into the top-left block of `GL_{n+1}(O_w)`. -/
def glEmbedTop {n : ℕ} (k : glK w n) : glK w (n + 1) :=
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalField w) :=
    Matrix.of fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then k.val.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = Fin.last n then 1 else 0
  let Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalField w) :=
    Matrix.of fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then k.val.inv ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = Fin.last n then 1 else 0
  have hMM : M * Minv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have h1 : (∑ m : Fin n, M i m.castSucc * Minv m.castSucc j) =
            (k.val.val * k.val.inv) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [M, Minv, hi, hj, m.isLt]
        have hlast : M i (Fin.last n) * Minv (Fin.last n) j = 0 := by
          simp [M, hi]
        rw [h1, hlast, add_zero, k.val.val_inv]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := fun h =>
            hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hij, hne]
      · have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hj_last
        have hne : i ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hi; omega
        simp [M, Minv, hi, hne]
    · have hi_last : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      subst hi_last
      by_cases hj : j.val < n
      · have hne : Fin.last n ≠ j := fun h => by rw [← h, Fin.val_last] at hj; omega
        simp [M, Minv, hj, hne, hne.symm]
      · have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hj_last
        simp [M, Minv]
  have hMinvM : Minv * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have h1 : (∑ m : Fin n, Minv i m.castSucc * M m.castSucc j) =
            (k.val.inv * k.val.val) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [M, Minv, hi, hj, m.isLt]
        have hlast : Minv i (Fin.last n) * M (Fin.last n) j = 0 := by
          simp [Minv, hi]
        rw [h1, hlast, add_zero, k.val.inv_val]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := fun h =>
            hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hij, hne]
      · have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hj_last
        have hne : i ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hi; omega
        simp [M, Minv, hi, hne]
    · have hi_last : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      subst hi_last
      by_cases hj : j.val < n
      · have hne : Fin.last n ≠ j := fun h => by rw [← h, Fin.val_last] at hj; omega
        simp [M, Minv, hj, hne, hne.symm]
      · have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hj_last
        simp [M, Minv]
  ⟨⟨M, Minv, hMM, hMinvM⟩, by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · dsimp [M]; split_ifs
      · exact k.property.1 _ _
      · exact (LocalInt w).zero_mem
      · exact (LocalInt w).one_mem
      · exact (LocalInt w).zero_mem
    · dsimp [Minv]; split_ifs
      · exact k.property.2 _ _
      · exact (LocalInt w).zero_mem
      · exact (LocalInt w).one_mem
      · exact (LocalInt w).zero_mem⟩

/-- **Exact General-Rank DVR Iwasawa Decomposition** `GL_n(ℚ_w) = B_n(ℚ_w) · GL_n(O_w)` for
every `n : ℕ`. -/
theorem iwasawaGL (n : ℕ) (g : GL (Fin n) (LocalField w)) :
    ∃ b : glB w n, ∃ k : glK w n, g = b.val * k.val := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_⟩
    apply Units.ext; ext i; exact Fin.elim0 i
  | succ n ih =>
    -- Step 1: pick a maximum-valuation pivot `j₀` in the last row of `g`.
    have hrow_ne : ∃ j : Fin (n + 1), g.val (Fin.last n) j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := congrFun (congrFun g.val_inv (Fin.last n)) (Fin.last n)
      rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
      have h0 : ∑ k : Fin (n + 1), g.val (Fin.last n) k * g.inv k (Fin.last n) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
      (fun j => Valued.v (g.val (Fin.last n) j)) Finset.univ_nonempty
    have hpiv_ne : g.val (Fin.last n) j₀ ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := hrow_ne
      have hle := hj₀_max j (Finset.mem_univ j)
      rw [h0, map_zero] at hle
      exact (Valuation.ne_zero_iff Valued.v).mpr hj (le_antisymm hle zero_le)
    -- Step 2: swap column `j₀` to the last column via `P ∈ glK w (n + 1)`.
    let P : glK w (n + 1) := glPerm w (Equiv.swap j₀ (Fin.last n))
    let g₁ : GL (Fin (n + 1)) (LocalField w) := g * P.val
    have hg₁_entry : ∀ i j, g₁.val i j = g.val i (Equiv.swap j₀ (Fin.last n) j) := by
      intro i j
      change (g.val * P.val.val) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap j₀ (Fin.last n) j)]
      · simp [P, glPerm]
      · intro k _ hk
        have hne' : Equiv.swap j₀ (Fin.last n) k ≠ j := fun heq => hk (by
          simpa using congrArg (Equiv.swap j₀ (Fin.last n)) heq)
        simp [P, glPerm, hne']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hd_ne : g₁.val (Fin.last n) (Fin.last n) ≠ 0 := by
      rw [hg₁_entry, Equiv.swap_apply_right]; exact hpiv_ne
    let c : Fin (n + 1) → LocalField w :=
      fun j => g₁.val (Fin.last n) j / g₁.val (Fin.last n) (Fin.last n)
    have hc_int : ∀ j, c j ∈ LocalInt w := fun j => by
      rw [← val_le_iff_div_mem_int w hd_ne, hg₁_entry, hg₁_entry, Equiv.swap_apply_right]
      exact hj₀_max _ (Finset.mem_univ _)
    -- Step 3: clear all earlier entries of the last row using `U ∈ glK w (n + 1)`.
    let U : glK w (n + 1) := glLastRowClear w c hc_int
    let g₂ : GL (Fin (n + 1)) (LocalField w) := g₁ * U.val
    have hg₂_last : ∀ j : Fin (n + 1), j ≠ Fin.last n → g₂.val (Fin.last n) j = 0 := by
      intro j hj
      change (g₁.val * U.val.val) (Fin.last n) j = 0
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (n + 1), g₁.val (Fin.last n) k * U.val.val k j =
          (if k = j then g₁.val (Fin.last n) j else 0) +
          (if k = Fin.last n then g₁.val (Fin.last n) (Fin.last n) * (-c j) else 0) := fun k => by
        change g₁.val (Fin.last n) k * ((if k = j then 1 else 0) +
          (if k = Fin.last n ∧ j ≠ Fin.last n then -c j else 0)) = _
        simp only [hj, ne_eq, not_false_eq_true, and_true]
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · by_cases hk : k = Fin.last n
          · subst hk; simp [hkj]
          · simp [hkj, hk]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c]
      have hmul : g₁.val (Fin.last n) (Fin.last n) *
          -(g₁.val (Fin.last n) j / g₁.val (Fin.last n) (Fin.last n)) =
          -g₁.val (Fin.last n) j := by
        rw [mul_neg, mul_div_cancel₀ _ hd_ne]
      rw [hmul, add_neg_cancel]
    have hg₂_last_diag : g₂.val (Fin.last n) (Fin.last n) ≠ 0 := by
      change (g₁.val * U.val.val) (Fin.last n) (Fin.last n) ≠ 0
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · simpa [U, glLastRowClear] using hd_ne
      · intro k _ hk
        have h0 : U.val.val k (Fin.last n) = 0 := by
          change (if k = Fin.last n then 1 else 0) +
            (if k = Fin.last n ∧ Fin.last n ≠ Fin.last n then -c (Fin.last n) else 0) = 0
          simp [hk]
        rw [h0, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    -- Step 4: extract invertible top-left `n × n` block `A` from `g₂`.
    have hg₂_inv_last : ∀ j : Fin n, g₂.inv (Fin.last n) j.castSucc = 0 := by
      intro j
      have h0 := congrFun (congrFun g₂.val_inv (Fin.last n)) j.castSucc
      rw [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm, Matrix.mul_apply,
        Finset.sum_eq_single (Fin.last n)] at h0
      · exact (mul_eq_zero.mp h0).resolve_left hg₂_last_diag
      · intro k _ hk; rw [hg₂_last k hk, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    let A : Matrix (Fin n) (Fin n) (LocalField w) :=
      Matrix.of fun r s => g₂.val r.castSucc s.castSucc
    let Ainv : Matrix (Fin n) (Fin n) (LocalField w) :=
      Matrix.of fun r s => g₂.inv r.castSucc s.castSucc
    have hAA : A * Ainv = 1 := by
      apply Matrix.ext; intro r s
      have h1 := congrFun (congrFun g₂.val_inv r.castSucc) s.castSucc
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂_inv_last s, mul_zero, add_zero] at h1
      rw [Matrix.mul_apply]
      change (∑ m : Fin n, g₂.val r.castSucc m.castSucc * g₂.inv m.castSucc s.castSucc) = (1 : Matrix (Fin n) (Fin n) (LocalField w)) r s
      refine h1.trans ?_
      by_cases h : r = s
      · subst h; simp
      · have hne : r.castSucc ≠ s.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
        simp [h, hne]
    have hAinvA : Ainv * A = 1 := by
      apply Matrix.ext; intro r s
      have h1 := congrFun (congrFun g₂.inv_val r.castSucc) s.castSucc
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂_last s.castSucc (Fin.castSucc_ne_last s),
        mul_zero, add_zero] at h1
      rw [Matrix.mul_apply]
      change (∑ m : Fin n, g₂.inv r.castSucc m.castSucc * g₂.val m.castSucc s.castSucc) = (1 : Matrix (Fin n) (Fin n) (LocalField w)) r s
      refine h1.trans ?_
      by_cases h : r = s
      · subst h; simp
      · have hne : r.castSucc ≠ s.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
        simp [h, hne]
    -- Step 5: apply induction hypothesis to `A`.
    obtain ⟨b₀, k₀, hA_eq⟩ := ih ⟨A, Ainv, hAA, hAinvA⟩
    let K₀ : glK w (n + 1) := glEmbedTop w k₀
    let b_val : GL (Fin (n + 1)) (LocalField w) := g₂ * K₀.val⁻¹
    have hb_mem : b_val ∈ glB w (n + 1) := by
      intro i j hji
      change (g₂.val * K₀.val.inv) i j = 0
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hj_lt : j.val < n := lt_of_lt_of_le hji (Nat.le_of_lt_succ i.isLt)
      have hlast_zero : K₀.val.inv (Fin.last n) j = 0 := by
        dsimp [K₀, glEmbedTop]
        have hne : j ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hj_lt; omega
        simp [hne]
      rw [hlast_zero, mul_zero, add_zero]
      by_cases hi_lt : i.val < n
      · have hsum : (∑ m : Fin n, g₂.val i m.castSucc * K₀.val.inv m.castSucc j) =
            (A * k₀.val.inv) ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hi_eq : (⟨i.val, hi_lt⟩ : Fin n).castSucc = i := Fin.ext rfl
          simp [A, K₀, glEmbedTop, hi_eq, m.isLt, hj_lt]
        rw [hsum]
        have hA_b : A * k₀.val.inv = b₀.val.val := by
          have := congrArg (fun x : GL (Fin n) (LocalField w) => x.val * k₀.val.inv) hA_eq
          simpa [Matrix.mul_assoc, k₀.val.val_inv] using this
        rw [hA_b]
        exact b₀.property ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hji
      · have hi_last : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hi_last
        apply Finset.sum_eq_zero; intro m _
        rw [hg₂_last m.castSucc (Fin.castSucc_ne_last m), zero_mul]
    refine ⟨⟨b_val, hb_mem⟩, K₀ * U⁻¹ * P⁻¹, ?_⟩
    change g = (g * P.val * U.val * K₀.val⁻¹) * (K₀.val * U.val⁻¹ * P.val⁻¹)
    simp [mul_assoc]

/-- Multiplicative Borel character `χ_α(b) = ∏ i, α_i^{ord_w(b_{ii})}` on `B_n(ℚ_w)`. -/
def borelCharGL {n : ℕ} (α : Fin n → ℂˣ) : glB w n →* ℂ where
  toFun b := ∏ i : Fin n, (α i : ℂ) ^ ord w (b.val.val i i)
  map_one' := by simp [ord_one]
  map_mul' a b := by
    simp_rw [glB_mul_diag w a b]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ord_mul w (glB_diag_ne_zero w a i) (glB_diag_ne_zero w b i), zpow_add₀ (α i).ne_zero]

theorem borelCharGL_eq_one_of_mem_K {n : ℕ} (α : Fin n → ℂˣ) (b : glB w n)
    (hb : b.val ∈ glK w n) : borelCharGL w α b = 1 := by
  change (∏ i : Fin n, (α i : ℂ) ^ ord w (b.val.val i i)) = 1
  apply Finset.prod_eq_one
  intro i _
  have h1 : b.val.val i i ∈ LocalInt w := hb.1 i i
  have h2 : b.val.inv i i ∈ LocalInt w := hb.2 i i
  have hprod : b.val.val i i * b.val.inv i i = 1 := by
    have h := glB_mul_diag w b b⁻¹ i
    rw [mul_inv_cancel] at h
    simpa using h.symm
  have hinv_eq : b.val.inv i i = (b.val.val i i)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hne := glB_diag_ne_zero w b i
  have ho1 : 0 ≤ ord w (b.val.val i i) := (mem_int_iff_ord_nonneg w hne).mp h1
  have ho2 : 0 ≤ ord w (b.val.val i i)⁻¹ := (mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mp (hinv_eq ▸ h2)
  rw [ord_inv w hne] at ho2
  have h0 : ord w (b.val.val i i) = 0 := by omega
  simp [h0]

/-- Unramified principal series function `φ_{w, α}` on `GL_n(ℚ_w)` via `iwasawaPhi`. -/
def phiGL {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) (LocalField w)) : ℂ :=
  iwasawaPhi (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α) g

theorem phiGL_eq_of_decomp {n : ℕ} (α : Fin n → ℂˣ) (b : glB w n) (k : glK w n) :
    phiGL w α (b.val * k.val) = borelCharGL w α b :=
  iwasawaPhi_eq_of_decomp (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α) b k

theorem phiGL_one {n : ℕ} (α : Fin n → ℂˣ) : phiGL w α 1 = 1 :=
  iwasawaPhi_one (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α)

theorem phiGL_mul_K {n : ℕ} (α : Fin n → ℂˣ) (g : GL (Fin n) (LocalField w)) (k : glK w n) :
    phiGL w α (g * k.val) = phiGL w α g :=
  iwasawaPhi_mul_K (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α) g k

theorem phiGL_B_mul {n : ℕ} (α : Fin n → ℂˣ) (b : glB w n) (g : GL (Fin n) (LocalField w)) :
    phiGL w α (b.val * g) = borelCharGL w α b * phiGL w α g :=
  iwasawaPhi_B_mul (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α) b g

/-- **Automatic Local Hecke Eigenvector Theorem for `GL_n(ℚ_w)`** (1-line specialization of
`iwasawaPhi_hecke_eigen`). -/
theorem phiGL_hecke_eigen {n : ℕ} (α : Fin n → ℂˣ) (t : GL (Fin n) (LocalField w))
    [Fintype (Sheets (glK w n) t)] (g : GL (Fin n) (LocalField w)) :
    (∑ s : Sheets (glK w n) t, phiGL w α (g * (Quotient.out s).val * t)) =
      (∑ s : Sheets (glK w n) t, phiGL w α ((Quotient.out s).val * t)) *
        phiGL w α g :=
  iwasawaPhi_hecke_eigen (glB w n) (glK w n) (iwasawaGL w n) (borelCharGL w α)
    (borelCharGL_eq_one_of_mem_K w α) t g

/-- **General-Rank Satake Root Solver over `ℂ`**:
For ANY `n`, any `q ≠ 0`, and ANY monic degree-`n` polynomial `P : Polynomial ℂ` with
`P.eval 0 ≠ 0` (uniformly covering unit and non-unit determinants alike), there exist
Satake parameters `α : Fin n → ℂˣ` whose shifted roots `q^{n - 1 - i} α_i` factor `P`. -/
theorem exists_satake_params_gl (n : ℕ) (q : ℂ) (hq : q ≠ 0) (P : Polynomial ℂ)
    (hmon : P.Monic) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0) :
    ∃ α : Fin n → ℂˣ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (q ^ (n - 1 - i.val) * (α i : ℂ)))) = P := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = n := (Polynomial.splits_iff_card_roots.mp hsp).trans hdeg
  let L : List ℂ := P.roots.toList
  have hL_eq : (L : Multiset ℂ) = P.roots := Multiset.coe_toList P.roots
  have hlen : L.length = n := by
    have : (L : Multiset ℂ).card = n := by rw [hL_eq]; exact hcard
    simpa using this
  let rootAt : Fin n → ℂ := fun i => L[i.val]'(by omega)
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (rootAt i))) = P := by
    have hP := hsp.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul, ← hL_eq] at hP
    rw [hP]
    change (∏ i : Fin n, (Polynomial.X - Polynomial.C (rootAt i))) =
      (L.map (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod
    have hlist_prod : ∀ (l : List ℂ),
        (l.map (fun a : ℂ => Polynomial.X - Polynomial.C a)).prod =
          ∏ i : Fin l.length, (Polynomial.X - Polynomial.C l[i.val]) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.prod_cons, ih]
        symm
        change (∏ i : Fin (tl.length + 1), (Polynomial.X - Polynomial.C (a :: tl)[i.val])) = _
        rw [Fin.prod_univ_succ]
        rfl
    rw [hlist_prod L]
    exact Finset.prod_equiv (Fin.castOrderIso hlen.symm).toEquiv (by simp) (by
      intro i _; rfl)
  have hroot_ne : ∀ i : Fin n, rootAt i ≠ 0 := by
    intro i hi
    apply h0
    rw [← hprod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]
  let α : Fin n → ℂˣ := fun i =>
    Units.mk0 (rootAt i / q ^ (n - 1 - i.val))
      (div_ne_zero (hroot_ne i) (pow_ne_zero _ hq))
  refine ⟨α, ?_⟩
  rw [← hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  change q ^ (n - 1 - i.val) * (rootAt i / q ^ (n - 1 - i.val)) = rootAt i
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hq)]

end GeneralRankIwasawa

end
end Foundations.NumberTheory.AbelianSurfaces.LocalHecke


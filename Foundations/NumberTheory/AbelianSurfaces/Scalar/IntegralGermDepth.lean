/- Ravel Project, various models
**Depth engine: systems of parameters on modules of full depth are regular sequences.**

`R` Noetherian local, `M` finite.

* `exists_smul_not_mem_of_regular`: Krull intersection pulls a nonzero `m` back to `w ∉ xM` with
  the same annihilator (`m = x^j w`, `x` regular).
* `ringKrullDim_quotient_succ_le_of_lt`: `P ⊆ Q` primes, `x ∈ Q \ P` ⇒
  `dim R/Q + 1 ≤ dim R/P`.
* `length_le_ringKrullDim_of_isAssociatedPrime`: an `M`-regular sequence in `𝔪` has length
  `≤ dim R/P` for every associated prime `P` of `M`.
* `isSMulRegular_of_sop`: if `M` has a regular sequence of length `> #gs` and `g :: gs` cuts
  `Supp M` down to `{𝔪}`, then `g` is `M`-regular (Krull's height theorem in `R/P`).
* `exists_isWeaklyRegular_quotSMulTop`: depth drops by at most one modulo a regular element
  (Rees' theorem and the long exact `Ext` sequence).
* `isWeaklyRegular_of_sop`: **a system of parameters of length `≤ depth M` is `M`-regular.**
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralGermRegular
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Filtration
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open RingTheory.Sequence IsLocalRing Pointwise

section DepthEngine
universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem exists_smul_not_mem_of_regular {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {x : R} (hx : IsSMulRegular M x) (hxm : x ∈ maximalIdeal R) {m : M}
    (hm : m ≠ 0) : ∃ w : M, w ∉ x • (⊤ : Submodule R M) ∧ ∀ a : R, a • w = 0 ↔ a • m = 0 := by
  have hI : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal x).mp hxm
  have hmem : ∀ (k : ℕ) (z : M), z ∈ (Ideal.span {x}) ^ k • (⊤ : Submodule R M) ↔
      ∃ w, x ^ k • w = z := by
    intro k z
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  have hex : ∃ k, m ∉ (Ideal.span {x}) ^ k • (⊤ : Submodule R M) := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : m ∈ (⨅ i : ℕ, (Ideal.span {x}) ^ i • ⊤ : Submodule R M) :=
      Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ hI] at h0
    exact hm h0
  classical
  set k := Nat.find hex with hk
  have hkspec : m ∉ (Ideal.span {x}) ^ k • (⊤ : Submodule R M) := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hkspec
    exact hkspec Submodule.mem_top
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : m ∈ (Ideal.span {x}) ^ j • (⊤ : Submodule R M) := by
    by_contra h
    exact Nat.find_min hex (show j < k by omega) h
  obtain ⟨w, hw⟩ := (hmem j m).mp hprev
  refine ⟨w, fun hwx => ?_, fun a => ⟨fun h => by rw [← hw, smul_comm, h, smul_zero], fun h => ?_⟩⟩
  · obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hwx
    apply hkspec
    rw [hj, hmem]
    exact ⟨v, by rw [← hw, pow_succ, mul_smul]⟩
  · rw [← hw, smul_comm] at h
    exact (hx.pow j).right_eq_zero_of_smul h

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem ringKrullDim_quotient_succ_le_of_lt {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) {x : R} (hxQ : x ∈ Q) (hxP : x ∉ P) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  set r : R ⧸ P := Ideal.Quotient.mk P x
  have hr : r ∈ nonZeroDivisors (R ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  let f : (R ⧸ P) ⧸ Ideal.span {r} →+* R ⧸ Q :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hPQ) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hxQ, mul_zero])
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ z), rfl⟩
  have h2 := ringKrullDim_le_of_surjective f hf
  calc ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim ((R ⧸ P) ⧸ Ideal.span {r}) + 1 :=
        add_le_add h2 le_rfl
    _ ≤ ringKrullDim (R ⧸ P) := h1

theorem length_le_ringKrullDim_of_isAssociatedPrime (rs : List R) :
    ∀ {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M], IsWeaklyRegular M rs →
      (∀ r ∈ rs, r ∈ maximalIdeal R) → ∀ P : Ideal R, IsAssociatedPrime P M →
        (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  induction rs with
  | nil =>
    intro M _ _ _ _ _ P hP
    have := hP.isPrime
    have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr this.ne_top
    simpa using ringKrullDim_nonneg_of_nontrivial
  | cons x rs ih =>
    intro M _ _ _ hreg hmem P hP
    rw [isWeaklyRegular_cons_iff] at hreg
    obtain ⟨hPp, m, hPm⟩ := (isAssociatedPrime_iff).mp hP
    have hPm' : ∀ a, a ∈ P ↔ a • m = 0 := fun a => by
      rw [hPm, Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hm : m ≠ 0 := by
      rintro rfl
      exact hPp.ne_top (Ideal.eq_top_iff_one _ |>.mpr ((hPm' 1).mpr (smul_zero _)))
    have hxm : x ∈ maximalIdeal R := hmem x List.mem_cons_self
    obtain ⟨w, hw, hann⟩ := exists_smul_not_mem_of_regular hreg.1 hxm hm
    set z : QuotSMulTop x M := Submodule.Quotient.mk w
    have hz : z ≠ 0 := fun h => hw ((Submodule.Quotient.mk_eq_zero _).mp h)
    obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (R := R) (M := QuotSMulTop x M) z hz
    have hQp := hQ.isPrime
    have hPQ : P ≤ Q := fun a ha => hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        (hann a).mpr ((hPm' a).mp ha), Submodule.Quotient.mk_zero])
    have hxQ : x ∈ Q := hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul w x ⊤ Submodule.mem_top)
    have hxP : x ∉ P := fun h =>
      hm (hreg.1.right_eq_zero_of_smul ((hPm' x).mp h))
    have hrs := ih hreg.2 (fun r hr => hmem r (List.mem_cons_of_mem _ hr)) Q hQ
    calc (((x :: rs).length : ℕ) : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by
          simp
      _ ≤ ringKrullDim (R ⧸ Q) + 1 := add_le_add hrs le_rfl
      _ ≤ ringKrullDim (R ⧸ P) := ringKrullDim_quotient_succ_le_of_lt hPQ hxQ hxP

theorem isSMulRegular_of_sop {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hrs : IsWeaklyRegular M rs) (hrsm : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (g : R) (gs : List R) (hlen : gs.length < rs.length)
    (hgs : ∀ y ∈ gs, y ∈ maximalIdeal R)
    (hsop : ∀ P : Ideal R, P.IsPrime → Module.annihilator R M ≤ P → g ∈ P →
      (∀ y ∈ gs, y ∈ P) → P = maximalIdeal R) :
    IsSMulRegular M g := by
  classical
  by_contra hg
  have hmem : g ∈ ⋃ p ∈ associatedPrimes R M, p := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hg
  obtain ⟨P, hP, hgP⟩ := Set.mem_iUnion₂.mp hmem
  have hPa : IsAssociatedPrime P M := hP
  have hPp := hPa.isPrime
  have hdim := length_le_ringKrullDim_of_isAssociatedPrime rs hrs hrsm P hPa
  have hPm : P ≤ maximalIdeal R := le_maximalIdeal hPp.ne_top
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPp.ne_top
  have : IsLocalRing (R ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  set s : Finset (R ⧸ P) := gs.toFinset.image (Ideal.Quotient.mk P) with hs
  have hsj : (s : Set (R ⧸ P)) ⊆ Ring.jacobson (R ⧸ P) := by
    rw [ringJacobson_eq_maximalIdeal]
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    have hy' : y ∈ maximalIdeal R := hgs y (List.mem_toFinset.mp hy)
    change Ideal.Quotient.mk P y ∈ maximalIdeal (R ⧸ P)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ P)
    have h1 : Ideal.Quotient.mk P (y * z - 1) = 0 := by
      rw [map_sub, map_mul, hz, ← hu, Units.mul_inv, map_one, sub_self]
    have h2 : y * z - 1 ∈ maximalIdeal R := hPm (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have h3 : y * z ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hy'
    have : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).sub_mem h3 h2
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hkrull := ringKrullDim_le_ringKrullDim_quotient_add_card s hsj
  set T := (R ⧸ P) ⧸ Ideal.span (s : Set (R ⧸ P))
  let φ : R →+* T := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk P)
  have hφ : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hT : Ring.KrullDimLE 0 T := by
    rw [Ring.krullDimLE_zero_iff]
    intro J hJ
    have hQ : (J.comap φ).IsPrime := Ideal.comap_isPrime φ J
    have hQm : J.comap φ = maximalIdeal R := by
      refine hsop _ hQ ?_ ?_ ?_
      · intro a ha
        have : a ∈ P := hPa.annihilator_le (by rwa [Submodule.annihilator_top])
        rw [Ideal.mem_comap]
        change Ideal.Quotient.mk _ (Ideal.Quotient.mk P a) ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
        exact J.zero_mem
      · rw [Ideal.mem_comap]
        change Ideal.Quotient.mk _ (Ideal.Quotient.mk P g) ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hgP, map_zero]
        exact J.zero_mem
      · intro y hy
        rw [Ideal.mem_comap]
        change Ideal.Quotient.mk _ (Ideal.Quotient.mk P y) ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy, rfl⟩)))]
        exact J.zero_mem
    obtain ⟨K, hK, hJK⟩ := Ideal.exists_le_maximal J hJ.ne_top
    have hKc : (K.comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
    have heq : J.comap φ = K.comap φ := by
      rw [hQm]
      exact ((maximalIdeal.isMaximal R).eq_of_le hKc.ne_top
        (hQm ▸ Ideal.comap_mono hJK))
    rw [Ideal.comap_injective_of_surjective φ hφ heq]
    exact hK
  have hT0 : ringKrullDim T ≤ 0 := by
    have := Ring.krullDimLE_iff.mp hT
    exact_mod_cast this
  have hcard : s.card ≤ gs.length :=
    (Finset.card_image_le).trans (List.toFinset_card_le gs)
  have hfin : (rs.length : WithBot ℕ∞) ≤ (gs.length : WithBot ℕ∞) := by
    calc (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := hdim
      _ ≤ ringKrullDim T + s.card := hkrull
      _ ≤ 0 + s.card := add_le_add hT0 le_rfl
      _ ≤ (gs.length : WithBot ℕ∞) := by rw [zero_add]; exact_mod_cast hcard
  have : rs.length ≤ gs.length := by exact_mod_cast hfin
  omega
omit [IsNoetherianRing R] in
theorem top_ne_smul_top_of_le_maximalIdeal {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    (⊤ : Submodule R M) ≠ I • ⊤ :=
  Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (hI.trans (maximalIdeal_le_jacobson _))

omit [IsNoetherianRing R] in
theorem nontrivial_quotSMulTop {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] {g : R} (hg : g ∈ maximalIdeal R) : Nontrivial (QuotSMulTop g M) := by
  have hne := top_ne_smul_top_of_le_maximalIdeal (M := M)
    ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  rw [Submodule.ideal_span_singleton_smul] at hne
  exact Submodule.Quotient.nontrivial_iff.mpr hne.symm

open CategoryTheory Abelian in
/-- **Depth drops by at most one modulo a regular element.** -/
theorem exists_isWeaklyRegular_quotSMulTop {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (rs : List R) (hrs : IsWeaklyRegular M rs)
    (hrsm : ∀ r ∈ rs, r ∈ maximalIdeal R) {g : R} (hg : IsSMulRegular M g)
    (hgm : g ∈ maximalIdeal R) :
    ∃ rs' : List R, rs.length ≤ rs'.length + 1 ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsWeaklyRegular (QuotSMulTop g M) rs' := by
  have : Nontrivial (QuotSMulTop g M) := nontrivial_quotSMulTop hgm
  let Mc := ModuleCat.of R M
  let Mc' := ModuleCat.of R (QuotSMulTop g M)
  have hlt : (maximalIdeal R) • (⊤ : Submodule R Mc) < ⊤ :=
    lt_top_iff_ne_top.mpr (top_ne_smul_top_of_le_maximalIdeal (M := M) le_rfl).symm
  have hlt' : (maximalIdeal R) • (⊤ : Submodule R Mc') < ⊤ :=
    lt_top_iff_ne_top.mpr (top_ne_smul_top_of_le_maximalIdeal (M := QuotSMulTop g M) le_rfl).symm
  have hreg : RingTheory.Sequence.IsRegular Mc rs :=
    ⟨hrs, top_ne_smul_top_of_le_maximalIdeal (M := M)
      (Ideal.span_le.mpr fun r hr => hrsm r hr)⟩
  have h41 : (∃ rs' : List R, rs'.length = rs.length ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular Mc rs') → ∀ i < rs.length, Subsingleton
        (Ext (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) Mc i) :=
    ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) rs.length Mc hlt).out 3 1).mp
  have hext := h41 ⟨rs, rfl, hrsm, hreg⟩
  have hext' : ∀ i < rs.length - 1, Subsingleton
      (Ext (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) Mc' i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext (i + 1) (by omega))
    have hg' : IsSMulRegular Mc g := hg
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' _ hg'.smulShortComplex_shortExact) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  obtain ⟨rs', hlen, hmem, hreg'⟩ :=
    ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) (rs.length - 1) Mc' hlt').out 1 3).mp hext'
  exact ⟨rs', by omega, hmem, hreg'.toIsWeaklyRegular⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem isWeaklyRegular_of_subsingleton {M : Type v} [AddCommGroup M] [Module R M]
    [Subsingleton M] (gs : List R) : IsWeaklyRegular M gs := by
  induction gs generalizing M with
  | nil => exact IsWeaklyRegular.nil R M
  | cons g gs ih =>
    rw [isWeaklyRegular_cons_iff]
    exact ⟨fun a b _ => Subsingleton.elim a b, ih⟩

/-- **A system of parameters of length `≤ depth M` is an `M`-regular sequence.** -/
theorem isWeaklyRegular_of_sop (gs : List R) :
    ∀ {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] (rs : List R),
      IsWeaklyRegular M rs → (∀ r ∈ rs, r ∈ maximalIdeal R) → gs.length ≤ rs.length →
      (∀ y ∈ gs, y ∈ maximalIdeal R) →
      (∀ P : Ideal R, P.IsPrime → Module.annihilator R M ≤ P → (∀ y ∈ gs, y ∈ P) →
        P = maximalIdeal R) →
      IsWeaklyRegular M gs := by
  induction gs with
  | nil => intro M _ _ _ _ _ _ _ _ _; exact IsWeaklyRegular.nil R M
  | cons g gs ih =>
    intro M _ _ _ rs hrs hrsm hlen hgs hsop
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact isWeaklyRegular_of_subsingleton _
    have hgm : g ∈ maximalIdeal R := hgs g List.mem_cons_self
    have hgs' : ∀ y ∈ gs, y ∈ maximalIdeal R := fun y hy => hgs y (List.mem_cons_of_mem _ hy)
    have hg : IsSMulRegular M g :=
      isSMulRegular_of_sop rs hrs hrsm g gs (by simp at hlen; omega) hgs'
        (fun P hP hann hgP hgsP => hsop P hP hann (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hgP
          · exact hgsP y hy))
    obtain ⟨rs', hlen', hmem', hreg'⟩ := exists_isWeaklyRegular_quotSMulTop rs hrs hrsm hg hgm
    rw [isWeaklyRegular_cons_iff]
    refine ⟨hg, ih rs' hreg' hmem' (by simp at hlen; omega) hgs' fun P hP hann hgsP => ?_⟩
    have hannM : Module.annihilator R M ≤ Module.annihilator R (QuotSMulTop g M) := by
      intro a ha
      rw [Module.mem_annihilator] at ha ⊢
      intro z
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← Submodule.Quotient.mk_smul, ha m, Submodule.Quotient.mk_zero]
    refine hsop P hP (hannM.trans hann) fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hann (QuotSMulTop.mem_annihilator (R := R) (M := M) y)
    · exact hgsP y hy
end DepthEngine

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

import Foundations.FiniteAdelicCarrier.TrapCharacterIdentity

/-!
# Residue transport of native return columns

Localizing the native length ring at the selected prime preserves the
integral column correction. The two unit coordinates can be reduced to
the residue field and lifted multiplicatively into Witt vectors. The
quadratic Eisenstein extension supplies the ramified parameter used by
the translated kernel.
-/

namespace Foundations.FiniteAdelicCarrier.WittReturnLift

open Polynomial

noncomputable section

section Residue

variable {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] [P.IsMaximal]

/-- Reduce localized native coordinates at the original prime. -/
def localizationReduce : Localization.AtPrime P →+* R ⧸ P := by
  let _ := Ideal.Quotient.field P
  exact IsLocalization.lift (M := P.primeCompl) (g := Ideal.Quotient.mk P)
    (fun y => isUnit_iff_ne_zero.mpr (fun h => y.property (Ideal.Quotient.eq_zero_iff_mem.mp h)))

@[simp] theorem localizationReduce_algebraMap (x : R) :
    localizationReduce P (algebraMap R (Localization.AtPrime P) x) = Ideal.Quotient.mk P x := by
  unfold localizationReduce
  exact IsLocalization.lift_eq _ x

end Residue

private theorem complete_of_finite_basis {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype I] (J : Ideal R) [IsAdicComplete J R] (B : Module.Basis I R M) :
    IsAdicComplete J M := by
  have mem (K : Ideal R) (x : M) : x ∈ K • (⊤ : Submodule R M) ↔ ∀ i, B.coord i x ∈ K := by
    constructor
    · intro hx i
      have hm := Submodule.mem_map_of_mem (f := B.coord i) hx
      rw [Submodule.map_smul''] at hm
      have hle : K • (⊤ : Submodule R M).map (B.coord i) ≤ K • (⊤ : Submodule R R) :=
        Submodule.smul_le.mpr fun _ hr _ _ => Submodule.smul_mem_smul hr Submodule.mem_top
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hle hm
    · intro hx
      rw [← B.sum_repr x]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top
  have hom (x y : M) (k : ℕ) :
      x ≡ y [SMOD (J ^ k • (⊤ : Submodule R M))] ↔
        ∀ i, B.coord i x ≡ B.coord i y [SMOD (J ^ k • (⊤ : Submodule R R))] := by
    simp only [SModEq.sub_mem, mem, map_sub, Ideal.smul_eq_mul, Ideal.mul_top]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have zeros (i : I) : B.coord i x = 0 :=
      IsHausdorff.haus' (I := J) _ (fun n => by simpa using (hom x 0 n).mp (hx n) i)
    have hz (i : I) : B.repr x i = 0 := zeros i
    rw [← B.sum_repr x]
    simp only [hz, zero_smul, Finset.sum_const_zero]
  · have h (i : I) : ∃ a : R, ∀ n,
        B.coord i (f n) ≡ a [SMOD (J ^ n • (⊤ : Submodule R R))] :=
      IsPrecomplete.prec' (I := J) (fun n => B.coord i (f n))
        (fun {m n} hmn => (hom (f m) (f n) m).mp (hf hmn) i)
    choose a ha using h
    refine ⟨B.equivFun.symm a, fun n => (hom _ _ _).mpr (fun i => ?_)⟩
    simpa only [Module.Basis.coord_apply, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply] using ha i n

private theorem complete_of_square {R : Type*} [CommRing R] (J : Ideal R)
    [IsAdicComplete (J ^ 2) R] : IsAdicComplete J R := by
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · apply IsHausdorff.haus' (I := J ^ 2) x
    intro n
    simpa only [← pow_mul] using hx (2 * n)
  · obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := J ^ 2) (fun n => f (2 * n))
      (fun {m n} hmn => by
        simpa only [← pow_mul] using hf (Nat.mul_le_mul_left 2 hmn))
    refine ⟨a, fun n => (hf (by omega : n ≤ 2 * n)).trans ?_⟩
    have hn := ha n
    rw [← pow_mul] at hn
    exact SModEq.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))) hn

section Ramified

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] [Finite F]

/-- The quadratic half-frame over the Witt coefficient ring. -/
def halfFramePolynomial : (WittVector p F)[X] :=
  X ^ 2 - C (p : WittVector p F)

private theorem halfFramePolynomial_irreducible : Irreducible (halfFramePolynomial p F) := by
  let W := WittVector p F
  let P := Ideal.span ({(p : W)} : Set W)
  have hp : Irreducible (p : W) := WittVector.irreducible p
  have hP : P.IsPrime := Ideal.span_singleton_prime hp.ne_zero |>.mpr hp.prime
  have hm : (halfFramePolynomial p F).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (halfFramePolynomial p F).natDegree = 2 := natDegree_X_pow_sub_C
  apply IsEisensteinAt.irreducible _ hP hm.isPrimitive (by rw [hd]; decide)
  constructor
  · rw [hm.leadingCoeff]
    exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro n hn
    rw [hd] at hn
    interval_cases n <;> simp [halfFramePolynomial, coeff_X_pow, P, Ideal.neg_mem_iff]
  · rw [show (halfFramePolynomial p F).coeff 0 = -(p : W) by simp [halfFramePolynomial],
      show P = Ideal.span ({(p : W)} : Set W) from rfl,
      Ideal.span_singleton_pow, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
    intro h
    obtain ⟨a, ha⟩ := h
    have ha' : (p : W) * 1 = (p : W) * ((p : W) * a) := by
      rw [mul_one, ← mul_assoc, ← pow_two, ← ha]
    exact hp.not_isUnit (isUnit_of_dvd_unit ⟨a, mul_left_cancel₀ hp.ne_zero ha'⟩ isUnit_one)

abbrev HalfFrame := AdjoinRoot (halfFramePolynomial p F)

instance halfFrame_isDomain : IsDomain (HalfFrame p F) :=
  AdjoinRoot.isDomain_of_prime (halfFramePolynomial_irreducible p F).prime

/-- The ramified parameter satisfies the exact square relation. -/
def parameter : HalfFrame p F := AdjoinRoot.root _

omit [CharP F p] [Finite F] in
theorem parameter_sq :
    (parameter p F) ^ 2 = algebraMap (WittVector p F) (HalfFrame p F) (p : WittVector p F) := by
  have h := AdjoinRoot.eval₂_root (halfFramePolynomial p F)
  change (X ^ 2 - C (p : WittVector p F)).eval₂
    (algebraMap (WittVector p F) (HalfFrame p F)) (parameter p F) = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- The residue map sends the ramified parameter to zero and takes the
zeroth Witt coefficient on the original unramified ring. -/
def halfFrameReduce : HalfFrame p F →+* F :=
  AdjoinRoot.lift WittVector.constantCoeff 0 (by
    simp [halfFramePolynomial])

omit [Finite F] in
@[simp] theorem halfFrameReduce_parameter : halfFrameReduce p F (parameter p F) = 0 :=
  AdjoinRoot.lift_root _

omit [Finite F] in
@[simp] theorem halfFrameReduce_algebraMap (x : WittVector p F) :
    halfFrameReduce p F (algebraMap (WittVector p F) (HalfFrame p F) x) =
      WittVector.constantCoeff x :=
  AdjoinRoot.lift_of _

theorem parameter_ne_zero : parameter p F ≠ 0 := by
  have hi : Function.Injective (algebraMap (WittVector p F) (HalfFrame p F)) := by
    apply AdjoinRoot.of.injective_of_degree_ne_zero
    rw [degree_eq_natDegree (halfFramePolynomial_irreducible p F).ne_zero]
    rw [show (halfFramePolynomial p F).natDegree = 2 from natDegree_X_pow_sub_C]
    norm_num
  intro h
  have he := parameter_sq p F
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), ← map_zero (algebraMap (WittVector p F) (HalfFrame p F))] at he
  exact (WittVector.irreducible (k := F) p).ne_zero (hi he.symm)

omit [Finite F] in
theorem parameter_not_isUnit : ¬ IsUnit (parameter p F) := by
  intro h
  simpa only [halfFrameReduce_parameter, not_isUnit_zero] using h.map (halfFrameReduce p F)

private def halfFrameBasis : Module.Basis (Fin 2) (WittVector p F) (HalfFrame p F) :=
  let B : PowerBasis (WittVector p F) (HalfFrame p F) :=
    AdjoinRoot.powerBasis' (g := halfFramePolynomial p F)
      (monic_X_pow_sub_C (p : WittVector p F) (by decide : (2 : ℕ) ≠ 0))
  B.basis.reindex (Fin.castOrderIso (show B.dim = 2 from natDegree_X_pow_sub_C)).toEquiv

omit [CharP F p] [Finite F] in
/-- Every element of the ramified ring has its two Witt coefficients. -/
theorem exists_halfFrame_coordinates (x : HalfFrame p F) :
    ∃ a b : WittVector p F,
      x = algebraMap (WittVector p F) (HalfFrame p F) a +
        algebraMap (WittVector p F) (HalfFrame p F) b * parameter p F := by
  let B : PowerBasis (WittVector p F) (HalfFrame p F) :=
    AdjoinRoot.powerBasis' (g := halfFramePolynomial p F)
      (monic_X_pow_sub_C (p : WittVector p F) (by decide : (2 : ℕ) ≠ 0))
  let basis := halfFrameBasis p F
  have hb (i : Fin 2) : basis i = parameter p F ^ i.val := by
    change (B.basis.reindex (Fin.castOrderIso (show B.dim = 2 from natDegree_X_pow_sub_C)).toEquiv) i = _
    rw [Module.Basis.reindex_apply, B.basis_eq_pow]
    rfl
  have h := basis.sum_repr x
  rw [Fin.sum_univ_two, hb, hb, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  simp only [Algebra.smul_def, mul_one] at h
  exact ⟨_, _, h.symm⟩

omit [Finite F] in
theorem halfFrame_isUnit_iff_residue_ne_zero (x : HalfFrame p F) :
    IsUnit x ↔ halfFrameReduce p F x ≠ 0 := by
  constructor
  · intro hx
    exact (hx.map (halfFrameReduce p F)).ne_zero
  · intro hx
    let i := algebraMap (WittVector p F) (HalfFrame p F)
    obtain ⟨a, b, rfl⟩ := exists_halfFrame_coordinates p F x
    have ha : a.coeff 0 ≠ 0 := by
      rw [show a.coeff 0 = (WittVector.constantCoeff : WittVector p F →+* F) a from rfl, ← halfFrameReduce_algebraMap p F]
      simpa only [map_add, map_mul, halfFrameReduce_parameter, mul_zero, add_zero] using hx
    have hp : WittVector.constantCoeff (p : WittVector p F) = (0 : F) :=
      WittVector.coeff_p_zero p F
    have hnorm : IsUnit (a ^ 2 - (p : WittVector p F) * b ^ 2) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have hred : (WittVector.constantCoeff : WittVector p F →+* F)
          (a ^ 2 - (p : WittVector p F) * b ^ 2) ≠ 0 := by
        rw [map_sub, map_pow, map_mul, hp, zero_mul, sub_zero]
        exact pow_ne_zero _ ha
      exact hred
    apply isUnit_of_mul_isUnit_left (y := i a - i b * parameter p F)
    have he : (i a + i b * parameter p F) * (i a - i b * parameter p F) =
        i (a ^ 2 - (p : WittVector p F) * b ^ 2) := by
      rw [map_sub, map_pow, map_mul, map_pow, ← parameter_sq p F]
      ring
    rw [he]
    exact hnorm.map i

theorem halfFrame_residue_eq_zero_iff_dvd (x : HalfFrame p F) :
    halfFrameReduce p F x = 0 ↔ parameter p F ∣ x := by
  constructor
  · intro hx
    let i := algebraMap (WittVector p F) (HalfFrame p F)
    obtain ⟨a, b, ha⟩ := exists_halfFrame_coordinates p F x
    have h0 : WittVector.constantCoeff a = (0 : F) := by
      rw [ha] at hx
      simpa only [map_add, map_mul, halfFrameReduce_parameter, mul_zero, add_zero,
        halfFrameReduce_algebraMap] using hx
    have hmem : a ∈ RingHom.ker (WittVector.constantCoeff : WittVector p F →+* F) := h0
    rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨parameter p F * i c + i b, ?_⟩
    rw [ha, hc, map_mul, ← parameter_sq p F]
    ring
  · rintro ⟨y, rfl⟩
    rw [map_mul, halfFrameReduce_parameter, zero_mul]

instance halfFrame_isLocalRing : IsLocalRing (HalfFrame p F) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases hx : halfFrameReduce p F x = 0
  · right
    rw [halfFrame_isUnit_iff_residue_ne_zero, map_sub, map_one, hx, sub_zero]
    exact one_ne_zero
  · exact Or.inl ((halfFrame_isUnit_iff_residue_ne_zero p F x).mpr hx)

theorem halfFrame_maximalIdeal :
    IsLocalRing.maximalIdeal (HalfFrame p F) = Ideal.span {parameter p F} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, halfFrame_isUnit_iff_residue_ne_zero,
    not_not, halfFrame_residue_eq_zero_iff_dvd, Ideal.mem_span_singleton]

instance halfFrame_isDiscreteValuationRing : IsDiscreteValuationRing (HalfFrame p F) := by
  let W := WittVector p F
  let A := HalfFrame p F
  let _ : Module.Finite W A :=
    (monic_X_pow_sub_C (p : W) (by decide : (2 : ℕ) ≠ 0)).finite_adjoinRoot
  let _ : IsNoetherianRing A := IsNoetherianRing.of_finite W A
  have hnf : ¬ IsField A := by
    intro h
    have hz : IsLocalRing.maximalIdeal A = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp h
    have hw : parameter p F ∈ IsLocalRing.maximalIdeal A := by
      rw [halfFrame_maximalIdeal]
      exact Ideal.subset_span (by simp)
    rw [hz, Ideal.mem_bot] at hw
    exact parameter_ne_zero p F hw
  have hm : (IsLocalRing.maximalIdeal A).IsPrincipal := by
    rw [halfFrame_maximalIdeal]
    exact ⟨_, rfl⟩
  exact ((IsDiscreteValuationRing.TFAE (R := A) hnf).out 4 0).mp hm

/-- The ramified coefficient ring is complete for its maximal ideal. -/
theorem halfFrame_adicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (HalfFrame p F)) (HalfFrame p F) := by
  let W := WittVector p F
  let A := HalfFrame p F
  let J := IsLocalRing.maximalIdeal A
  let I := Ideal.span ({(p : W)} : Set W)
  have h : I.map (algebraMap W A) = J ^ 2 := by
    change I.map (algebraMap W A) = (IsLocalRing.maximalIdeal (HalfFrame p F)) ^ 2
    rw [Ideal.map_span, Set.image_singleton, halfFrame_maximalIdeal p F, Ideal.span_singleton_pow,
      parameter_sq p F]
  have hc : IsAdicComplete I A := complete_of_finite_basis I (halfFrameBasis p F)
  let _ : IsAdicComplete (J ^ 2) A := h ▸ (IsAdicComplete.map_algebraMap_iff _ _).mpr hc
  exact complete_of_square J

/-- Lift actual residue coordinates as units, so the normalized column
can be read back exactly at the same residue point. -/
def liftResidueUnit (x : Fˣ) : (HalfFrame p F)ˣ :=
  Units.map ((algebraMap (WittVector p F) (HalfFrame p F)).toMonoidHom.comp
    (WittVector.teichmuller p)) x

omit [Finite F] in
@[simp] theorem halfFrameReduce_liftResidueUnit (x : Fˣ) :
    halfFrameReduce p F (liftResidueUnit p F x : HalfFrame p F) = x := by
  change halfFrameReduce p F (algebraMap (WittVector p F) (HalfFrame p F)
    (WittVector.teichmuller p (x : F))) = (x : F)
  rw [halfFrameReduce_algebraMap, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

/-- The displayed parameter generates the maximal ideal and is an
irreducible element of the completed arithmetic model. -/
theorem parameter_irreducible : Irreducible (parameter p F) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
    (parameter p F) (parameter_ne_zero p F) (halfFrame_maximalIdeal p F)

omit [CharP F p] [Finite F] in
theorem parameter_sq_natCast : (parameter p F) ^ 2 = (p : HalfFrame p F) := by
  rw [parameter_sq, map_natCast]

/-- A simple root in the chosen residue field has an exact monic-order
lift, with the same reduction on every integer polynomial in the root. -/
theorem witt_lifts_monic_order (g : ℤ[X]) (hg : g.Monic) (b : F)
    (hb : g.eval₂ (Int.castRingHom F) b = 0)
    (hd : g.derivative.eval₂ (Int.castRingHom F) b ≠ 0) :
    ∃ lift : AdjoinRoot g →+* WittVector p F,
      ∀ a : ℤ[X],
        WittVector.constantCoeff (lift (AdjoinRoot.mk g a)) = a.eval₂ (Int.castRingHom F) b := by
  let W := WittVector p F
  let P := Ideal.span ({(p : W)} : Set W)
  let red : W →+* F := WittVector.constantCoeff
  let x := WittVector.teichmuller p b
  let f := g.map (Int.castRingHom W)
  have hx : red x = b := WittVector.teichmuller_coeff_zero p b
  have hP : RingHom.ker red = P := WittVector.ker_constantCoeff
  have hxfer (a : ℤ[X]) (u : W) :
      red ((a.map (Int.castRingHom W)).eval u) =
        a.eval₂ (Int.castRingHom F) (red u) := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have hzero : f.eval x ∈ P := by
    rw [← hP]
    change red (f.eval x) = 0
    rw [hxfer g x, hx, hb]
  have hunit : IsUnit (Ideal.Quotient.mk P (f.derivative.eval x)) := by
    apply IsUnit.map
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h : red (f.derivative.eval x) ≠ 0 := by
      change red ((g.map (Int.castRingHom W)).derivative.eval x) ≠ 0
      rw [Polynomial.derivative_map, hxfer g.derivative x, hx]
      exact hd
    exact h
  obtain ⟨y, hy, hnear⟩ :=
    HenselianRing.is_henselian (I := P) f (hg.map _) x hzero hunit
  have hy' : g.eval₂ (Int.castRingHom W) y = 0 := by
    rw [← Polynomial.eval_map]
    exact hy
  have hred : red y = b := by
    rw [← hP] at hnear
    change red (y - x) = 0 at hnear
    rwa [map_sub, hx, sub_eq_zero] at hnear
  refine ⟨AdjoinRoot.lift (Int.castRingHom W) y hy', fun a => ?_⟩
  rw [AdjoinRoot.lift_mk]
  change red (a.eval₂ (Int.castRingHom W) y) = _
  rw [← Polynomial.eval_map, hxfer a y, hred]

omit [Finite F] in
/-- An element of the conductor with nonzero residue extends the Witt
lift from the monic order to the whole integral coefficient ring. -/
private theorem extend_witt_lift_of_conductor {C R : Type*} [CommRing C] [CommRing R]
    (inc : C →+* R) (inj : Function.Injective inc) (s : C)
    (hs : ∀ x : R, ∃ v : C, inc v = inc s * x)
    (r : R →+* F) (hr : r (inc s) ≠ 0)
    (lift : C →+* WittVector p F)
    (h : (WittVector.constantCoeff : WittVector p F →+* F).comp lift = r.comp inc) :
    ∃ full : R →+* WittVector p F,
      (WittVector.constantCoeff : WittVector p F →+* F).comp full = r ∧ full.comp inc = lift := by
  classical
  let red : WittVector p F →+* F := WittVector.constantCoeff
  have compat (x : C) : red (lift x) = r (inc x) := RingHom.congr_fun h x
  obtain ⟨v, hv⟩ : IsUnit (lift s) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (show red (lift s) ≠ 0 by rwa [compat])
  choose pre hpre using hs
  let u := (↑(v⁻¹) : WittVector p F)
  have huv : u * (v : WittVector p F) = 1 := v.inv_mul
  have pre_inc (x : C) : pre (inc x) = s * x := inj (by rw [hpre, map_mul])
  let full : R →+* WittVector p F :=
    { toFun := fun x => u * lift (pre x)
      map_zero' := by
        have he : pre 0 = 0 := inj (by rw [hpre, mul_zero, map_zero])
        simp [he]
      map_one' := by
        have he : pre 1 = s := inj (by rw [hpre, mul_one])
        rw [he, ← hv, huv]
      map_add' := by
        intro x y
        have he : pre (x + y) = pre x + pre y := inj (by rw [hpre, map_add, hpre, hpre, mul_add])
        rw [he, map_add, mul_add]
      map_mul' := by
        intro x y
        have he : pre (x * y) * s = pre x * pre y := inj (by
          simp only [map_mul, hpre]
          ring)
        have he' : lift (pre (x * y)) * (v : WittVector p F) =
            lift (pre x) * lift (pre y) := by
          rw [hv, ← map_mul, ← map_mul, he]
        linear_combination u ^ 2 * he' - u * lift (pre (x * y)) * huv }
  refine ⟨full, RingHom.ext (fun x => ?_), RingHom.ext (fun x => ?_)⟩
  · change red (u * lift (pre x)) = r x
    have hs' : red u * r (inc s) = 1 := by
      rw [← compat, ← hv, ← map_mul, huv, map_one]
    rw [map_mul, compat, hpre, map_mul, ← mul_assoc, hs', one_mul]
  · change u * lift (pre (inc x)) = lift x
    rw [pre_inc, map_mul, ← hv, ← mul_assoc, huv, one_mul]

omit [Finite F] in
/-- Every denominator whose native residue is nonzero becomes a unit
under the exact Witt lift. Localizing preserves the reduction map. -/
theorem witt_lift_localizes {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (r : R →+* F)
    (hr : ∀ x : P.primeCompl, r x ≠ 0) (lift : R →+* WittVector p F)
    (h : (WittVector.constantCoeff : WittVector p F →+* F).comp lift = r) :
    let A := Localization.AtPrime P
    ∃ (localLift : A →+* WittVector p F) (localRed : A →+* F),
      localLift.comp (algebraMap R A) = lift ∧
      localRed.comp (algebraMap R A) = r ∧
      (WittVector.constantCoeff : WittVector p F →+* F).comp localLift = localRed := by
  let A := Localization.AtPrime P
  have hl (x : P.primeCompl) : IsUnit (lift x) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have hh : (WittVector.constantCoeff : WittVector p F →+* F) (lift x) = r x :=
      RingHom.congr_fun h x
    change (WittVector.constantCoeff : WittVector p F →+* F) (lift x) ≠ 0
    rw [hh]
    exact hr x
  let localLift : A →+* WittVector p F := IsLocalization.lift (M := P.primeCompl) hl
  let hrUnit (x : P.primeCompl) : IsUnit (r x) := isUnit_iff_ne_zero.mpr (hr x)
  let localRed : A →+* F := IsLocalization.lift (M := P.primeCompl) hrUnit
  have hLift : localLift.comp (algebraMap R A) = lift := by
    apply RingHom.ext
    intro x
    change localLift (algebraMap R A x) = lift x
    exact IsLocalization.lift_eq hl x
  have hRed : localRed.comp (algebraMap R A) = r := by
    apply RingHom.ext
    intro x
    change localRed (algebraMap R A x) = r x
    exact IsLocalization.lift_eq hrUnit x
  refine ⟨localLift, localRed, hLift, hRed, ?_⟩
  apply IsLocalization.ringHom_ext P.primeCompl
  rw [RingHom.comp_assoc, hLift, hRed]
  exact h

end Ramified

section Native

open PisotSpec PisotSpec.Subst Foundations.FiniteAdelicCarrier.Fourier

private theorem finite_residue_of_nonzero_order {K : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) (arch : K →ₐ[ℚ] ℂ)
    (expands : 1 < ‖arch (b : K)‖)
    (P : Ideal (NumberField.RingOfIntegers K)) (q : ℕ) (hq : 0 < q)
    (ho : orderOf (Ideal.Quotient.mk P b) = q) : Finite (NumberField.RingOfIntegers K ⧸ P) := by
  have hP : P ≠ ⊥ := by
    intro hbot
    have he : (Ideal.Quotient.mk P b) ^ q = 1 := by rw [← ho, pow_orderOf_eq_one]
    have hmem : b ^ q - 1 ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_pow, map_one, he, sub_self]
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at hmem
    have ha : (arch (b : K)) ^ q = 1 := by
      let f := arch.toRingHom.comp (algebraMap (NumberField.RingOfIntegers K) K)
      simpa [f] using congrArg f hmem
    have hk : ‖arch (b : K)‖ ^ q = 1 := by
      simpa only [norm_pow, norm_one] using congrArg (fun z : ℂ => ‖z‖) ha
    exact (one_lt_pow₀ expands hq.ne').ne' hk
  exact (Ideal.absNorm_ne_zero_iff P).mp fun he => hP (Ideal.absNorm_eq_zero_iff.mp he)

private theorem residue_nonzero_of_large_order {K : Type*} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [Finite (NumberField.RingOfIntegers K ⧸ P)]
    (b x : NumberField.RingOfIntegers K) (hx : x ≠ 0)
    (hq : Ideal.absNorm (Ideal.span {x}) < orderOf (Ideal.Quotient.mk P b)) :
    Ideal.Quotient.mk P x ≠ 0 := by
  intro hz
  have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hnorm : 0 < Ideal.absNorm (Ideal.span {x}) := by
    apply Nat.pos_of_ne_zero
    intro h
    have he := Ideal.absNorm_eq_zero_iff.mp h
    have hh : x ∈ Ideal.span ({x} : Set (NumberField.RingOfIntegers K)) := Ideal.subset_span (by simp)
    exact hx (by rwa [he, Ideal.mem_bot] at hh)
  have hup := Nat.le_of_dvd hnorm (Ideal.absNorm_dvd_absNorm_of_le hle)
  have hlow : orderOf (Ideal.Quotient.mk P b) ≤ Ideal.absNorm P := orderOf_le_card
  exact (not_le_of_gt hq) (hlow.trans hup)

private theorem integer_minpoly_derivative_ne_zero {K : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) :
    aeval b (minpoly ℤ b).derivative ≠ 0 := by
  have hint : IsIntegral ℤ b := Algebra.IsIntegral.isIntegral b
  have h := (Algebra.IsSeparable.isSeparable ℚ (b : K)).aeval_derivative_ne_zero
    (minpoly.aeval ℚ (b : K))
  change aeval ((algebraMap (NumberField.RingOfIntegers K) K) b)
    (minpoly ℚ ((algebraMap (NumberField.RingOfIntegers K) K) b)).derivative ≠ 0 at h
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hint, Polynomial.derivative_map,
    Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at h
  intro hz
  exact h (by rw [hz, map_zero])

private theorem generates_pisot_field {K : Type*} [Field K] [NumberField K] (b : K)
    (arch : K →ₐ[ℚ] ℂ) (expands : 1 < ‖arch b‖)
    (stable : ∀ g : K →ₐ[ℚ] ℂ, g ≠ arch → ‖g b‖ < 1) :
    Algebra.adjoin ℚ ({b} : Set K) = ⊤ := by
  have h := (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ
    (fun _ : K => IsAlgClosed.splits _) b arch).mpr (fun g hg => by
      by_contra hn
      have hs := stable g (Ne.symm hn)
      rw [← hg] at hs
      exact (not_lt_of_gt expands) hs)
  rw [← IntermediateField.adjoin_toSubalgebra, h]
  rfl

/-- The minpoly derivative belongs to the conductor of the monic
order. Inverting it therefore suffices to lift every original integral
coefficient, using the same residue map. -/
private theorem extend_native_witt_lift {K F : Type*} [Field K] [NumberField K]
    (b : NumberField.RingOfIntegers K) (arch : K →ₐ[ℚ] ℂ)
    (expands : 1 < ‖arch (b : K)‖)
    (stable : ∀ g : K →ₐ[ℚ] ℂ, g ≠ arch → ‖g (b : K)‖ < 1)
    (p : ℕ) [Fact p.Prime] [Field F] [CharP F p] [Finite F]
    (r : NumberField.RingOfIntegers K →+* F)
    (hderiv : r (aeval b (minpoly ℤ b).derivative) ≠ 0)
    (lift : AdjoinRoot (minpoly ℤ b) →+* WittVector p F)
    (hlift : ∀ t : ℤ[X], WittVector.constantCoeff (lift (AdjoinRoot.mk (minpoly ℤ b) t)) =
      t.eval₂ (Int.castRingHom F) (r b)) :
    ∃ full : NumberField.RingOfIntegers K →+* WittVector p F,
      (WittVector.constantCoeff : WittVector p F →+* F).comp full = r := by
  let O := NumberField.RingOfIntegers K
  let g := minpoly ℤ b
  let C := AdjoinRoot g
  have hint : IsIntegral ℤ b := Algebra.IsIntegral.isIntegral b
  have hroot : g.eval₂ (Int.castRingHom O) b = 0 := minpoly.aeval ℤ b
  let inc : C →+* O := AdjoinRoot.lift (Int.castRingHom O) b hroot
  have happ (t : ℤ[X]) : inc (AdjoinRoot.mk g t) = aeval b t :=
    AdjoinRoot.lift_mk hroot t
  have hinj : Function.Injective inc := by
    apply (injective_iff_map_eq_zero inc).mpr
    intro x hx
    obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [happ] at hx
    exact AdjoinRoot.mk_eq_zero.mpr ((minpoly.isIntegrallyClosed_dvd_iff hint t).mp hx)
  have hgen := generates_pisot_field (b : K) arch expands stable
  let s : C := AdjoinRoot.mk g g.derivative
  have hs : inc s ∈ conductor ℤ b := by
    rw [show inc s = aeval b g.derivative from happ _]
    have hmem := Ideal.mem_span_singleton_self (aeval b g.derivative)
    rw [← conductor_mul_differentIdeal ℤ ℚ K b hgen] at hmem
    exact (Ideal.mul_le_left : conductor ℤ b * differentIdeal ℤ O ≤ conductor ℤ b) hmem
  have hCle (x : O) : ∃ y : C, inc y = inc s * x := by
    have hm := mem_conductor_iff.mp hs x
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨t, ht⟩ := hm
    exact ⟨AdjoinRoot.mk g t, (happ t).trans ht⟩
  have hcomp : (WittVector.constantCoeff : WittVector p F →+* F).comp lift = r.comp inc := by
    apply RingHom.ext
    intro x
    obtain ⟨t, rfl⟩ := AdjoinRoot.mk_surjective x
    change WittVector.constantCoeff (lift (AdjoinRoot.mk g t)) = r (inc (AdjoinRoot.mk g t))
    rw [happ, hlift, aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨full, hf, _⟩ :=
    extend_witt_lift_of_conductor p F inc hinj s hCle r (by rw [show inc s = _ from happ _]; exact hderiv) lift hcomp
  exact ⟨full, hf⟩

private theorem finite_field_galois_coordinates (F : Type*) [Field F] [Finite F]
    (h6 : (6 : F) ≠ 0) :
    ∃ (p f : ℕ) (hp : p.Prime), 5 ≤ p ∧ 0 < f ∧
      let _ : Fact p.Prime := ⟨hp⟩
      Nonempty (F ≃+* GaloisField p f) := by
  classical
  let _ := Fintype.ofFinite F
  let p := ringChar F
  obtain ⟨f, hp, hc⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p f)
  have h5 : 5 ≤ p := by
    have lo := hp.two_le
    by_contra! hi
    have he : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases he with he | he | he
    · have hz : p ∣ (6 : ℕ) := he ▸ (by decide : 2 ∣ (6 : ℕ))
      exact h6 ((CharP.cast_eq_zero_iff F p 6).mpr hz)
    · have hz : p ∣ (6 : ℕ) := he ▸ (by decide : 3 ∣ (6 : ℕ))
      exact h6 ((CharP.cast_eq_zero_iff F p 6).mpr hz)
    · exact (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have heq : Fintype.card F = Fintype.card (GaloisField p f) := by
    rw [← Nat.card_eq_fintype_card (α := GaloisField p f), GaloisField.card p f f.ne_zero]
    exact hc
  exact ⟨p, f, hp, h5, f.pos, ⟨FiniteField.ringEquivOfCardEq heq⟩⟩

/-- The two native unit coordinates reduce to the same plane and tangent
coordinates as a single Witt lift, throughout the entire legal return
tower. The comparison is at the original finite place. -/
theorem native_trap_has_witt_return_column {n : ℕ} (σ : Subst n)
    {β : ℝ} {ℓ : Fin n → ℝ}
    (hβ : 1 < β) (hℓ : σ.LengthVec β ℓ) (hinj : Function.Injective ℓ)
    {T : Finset (Overlap n)} (hT : σ.IsTrapSet β ℓ T) {seed : Overlap n} (hs : seed ∈ T)
    {K : Type*} [Field K] [NumberField K] (b : NumberField.RingOfIntegers K)
    (arch : K →ₐ[ℚ] ℂ) (arch_eq : arch (b : K) = (β : ℂ))
    (stable : ∀ g : K →ₐ[ℚ] ℂ, g ≠ arch → ‖g (b : K)‖ < 1)
    (len : Fin n → NumberField.RingOfIntegers K)
    (hlen : ∀ a, arch (len a : K) = (ℓ a : ℂ)) (L : ℕ) :
    let O := NumberField.RingOfIntegers K
    ∃ (q : ℕ) (P : Ideal O) (hP : P.IsMaximal), L < q ∧ orderOf (Ideal.Quotient.mk P b) = q ∧
      let _ : P.IsMaximal := hP
      let _ : P.IsPrime := hP.isPrime
      let A := Localization.AtPrime P
      let i := algebraMap O A
      ∃ (p f : ℕ) (hp : p.Prime), 5 ≤ p ∧ 0 < f ∧
        let _ : Fact p.Prime := ⟨hp⟩
        let F := GaloisField p f
        ∃ (e : O ⧸ P ≃+* F) (o : Overlap n) (U V : List (Overlap n × (ℕ × ℕ)))
          (a : A) (d : Fin 2 → (HalfFrame p F)ˣ) (localLift : A →+* WittVector p F),
          (WittVector.constantCoeff : WittVector p F →+* F).comp localLift =
            e.toRingHom.comp (localizationReduce P) ∧
          ∀ (choice : ℕ → Bool) (m : ℕ),
            let w := returnOrderTower choice U V m
            let X := returnParityMatrix A * prefixRows σ (i b) (i ∘ len) w * returnProbeCorrection a
            σ.IndexedOverlapWalk β ℓ o w.1 o ∧ σ.IndexedOverlapWalk β ℓ o w.2 o ∧
              ∃ scales : Fin 2 → Aˣ,
                let normalize := Matrix.diagonal (fun j => (↑((scales j)⁻¹) : A)) * X
                normalize.map ((algebraMap (WittVector p F) (HalfFrame p F)).comp localLift) =
                  Matrix.diagonal (fun j => (d j : HalfFrame p F)) ∧
                normalize.map (e.toRingHom.comp (localizationReduce P)) =
                  Matrix.diagonal (fun j => halfFrameReduce p F (d j)) := by
  let O := NumberField.RingOfIntegers K
  let g := minpoly ℤ b
  let derivative := aeval b g.derivative
  let B := Ideal.absNorm (Ideal.span ({derivative} : Set O))
  obtain ⟨q, P, hP, hq, horder, h6, o, _, _, U, V, a, plane, tangent, _, hw⟩ :=
    native_trap_has_integral_split_lift σ hβ hℓ hinj hT hs b arch arch_eq stable len hlen (max L B)
  let _ : P.IsMaximal := hP
  let _ : P.IsPrime := hP.isPrime
  let A := Localization.AtPrime P
  let _ := Ideal.Quotient.field P
  have expands : 1 < ‖arch (b : K)‖ := by
    rw [arch_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hβ)]
    exact hβ
  let _ : Finite (O ⧸ P) := finite_residue_of_nonzero_order b arch expands P q (Nat.zero_lt_of_lt hq) horder
  obtain ⟨p, f, hp, h5, hf, ⟨e⟩⟩ := finite_field_galois_coordinates (O ⧸ P) h6
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p f
  let red : O →+* F := e.toRingHom.comp (Ideal.Quotient.mk P)
  have htrans (t : ℤ[X]) : red (aeval b t) = t.eval₂ (Int.castRingHom F) (red b) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have hzero : g.eval₂ (Int.castRingHom F) (red b) = 0 := by
    rw [← htrans, show aeval b g = 0 from minpoly.aeval ℤ b, map_zero]
  have hderivNative : red derivative ≠ 0 := by
    have hne := residue_nonzero_of_large_order P b derivative (integer_minpoly_derivative_ne_zero b)
      (by rw [horder]; exact (le_max_right _ _).trans_lt hq)
    exact (map_ne_zero_iff e e.injective).mpr hne
  obtain ⟨lift, hlift⟩ := witt_lifts_monic_order p F g
    (minpoly.monic (Algebra.IsIntegral.isIntegral b : IsIntegral ℤ b)) (red b) hzero (by rw [← htrans]; exact hderivNative)
  obtain ⟨full, hfull⟩ := extend_native_witt_lift b arch expands stable p red hderivNative lift hlift
  have hdenom (x : P.primeCompl) : red x ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (fun h => x.property (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨localLift, localRed, _, hlocalRed, hcompat⟩ := witt_lift_localizes p F P red hdenom full hfull
  let rho := e.toRingHom.comp (localizationReduce P)
  have hrho : localRed = rho := by
    apply IsLocalization.ringHom_ext P.primeCompl
    rw [hlocalRed]
    apply RingHom.ext
    intro x
    change e (Ideal.Quotient.mk P x) = e (localizationReduce P (algebraMap O A x))
    rw [localizationReduce_algebraMap]
  rw [hrho] at hcompat
  let primitive : Fin 2 → Aˣ := ![plane, tangent]
  let ramifiedLift := (algebraMap (WittVector p F) (HalfFrame p F)).comp localLift
  let d (j : Fin 2) : (HalfFrame p F)ˣ := Units.map ramifiedLift.toMonoidHom (primitive j)
  refine ⟨q, P, hP, (le_max_left _ _).trans_lt hq, horder, p, f, hp, h5, hf, e, o, U, V, a, d,
    localLift, hcompat, fun choice m => ?_⟩
  obtain ⟨hU, hV, hscale, hs⟩ := hw choice m
  let scales (j : Fin 2) := (hscale j).unit
  refine ⟨hU, hV, scales, ?_⟩
  dsimp only
  rw [hs, Matrix.diagonal_mul_diagonal]
  have h : (fun j : Fin 2 => (↑((scales j)⁻¹) : A) *
      (returnSplitScale (algebraMap O A b) U.length choice m j *
        (![↑plane, ↑tangent] : Fin 2 → A) j)) = fun j => (primitive j : A) := by
    funext j
    change (↑((scales j)⁻¹) : A) * ((scales j : A) * (![↑plane, ↑tangent] : Fin 2 → A) j) = _
    fin_cases j <;> simp [primitive, ← mul_assoc]
  simp only [Pi.mul_apply]
  rw [h, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
  refine ⟨rfl, ?_⟩
  congr 1
  funext j
  change rho (primitive j : A) =
    halfFrameReduce p F (algebraMap (WittVector p F) (HalfFrame p F) (localLift (primitive j : A)))
  rw [halfFrameReduce_algebraMap]
  exact (RingHom.congr_fun hcompat (primitive j : A)).symm

end Native

end

end Foundations.FiniteAdelicCarrier.WittReturnLift

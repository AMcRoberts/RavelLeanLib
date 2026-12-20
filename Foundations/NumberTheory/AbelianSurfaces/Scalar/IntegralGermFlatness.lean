/- Ravel Project, various models
**Finite maps of power series rings with a system of parameters are free.**

* `isWeaklyRegular_powerSeries_cons`, `maximalIdeal_powerSeries_eq`: `X :: map C bs` is a
  regular sequence generating the maximal ideal of `(PowerSeries B)` when `bs` does so in `B`.
* `exists_isWeaklyRegular_mvPowerSeries`: if `as` is a regular sequence generating `𝔪_A`, then
  `A⟦X₁,…,X_n⟧` has a regular sequence of length `#as + n` generating its maximal ideal
  (for a DVR: `(π, X₁, …, X_n)`).
* `sop_of_isArtinianRing`: an ideal with Artinian quotient in a local ring is contained only in
  the maximal ideal among primes.
* `isWeaklyRegular_mvPowerSeries_of_isArtinianRing`: **`(π, f₁, …, f_d)` is regular on
  `A⟦X₁,…,X_d⟧` whenever `A⟦X⟧ ⧸ (π, f)` is Artinian** (e.g. finite-dimensional over `k`).
* `free_of_isWeaklyRegular_generators`: a finitely generated module over a Noetherian local ring
  on which a generating sequence of `𝔪` is regular is free (basis lifting through
  `Module.free_quotSMulTop_iff_free`).
* `free_of_finite_of_isArtinianRing`: **a finite local map `R → S` of Noetherian local rings
  with `depth S ≥ #xs`, `(xs) = 𝔪_R` and `S ⧸ 𝔪_R S` Artinian makes `S` free (hence flat) over
  `R`** — e.g. `A⟦Y₁,…,Y_d⟧ → A⟦X₁,…,X_d⟧` finite with finite-length closed fibre.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralGermDepth
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Artinian.Module
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open RingTheory.Sequence IsLocalRing Pointwise

section RingEquivTransport
variable {S S' : Type*} [CommRing S] [CommRing S']

theorem isWeaklyRegular_map_ringEquiv (e : S ≃+* S') {rs : List S}
    (h : IsWeaklyRegular S rs) : IsWeaklyRegular S' (rs.map e) :=
  (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => by
      simp [smul_eq_mul]))).mp h

theorem ofList_map_ringEquiv (e : S ≃+* S') (rs : List S) :
    Ideal.ofList (rs.map e) = (Ideal.ofList rs).map e := by
  exact (Ideal.map_ofList (e : S →+* S') rs).symm

theorem mem_maximalIdeal_ringEquiv [IsLocalRing S] [IsLocalRing S'] (e : S ≃+* S') (x : S) :
    e x ∈ maximalIdeal S' ↔ x ∈ maximalIdeal S := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]

theorem map_maximalIdeal_ringEquiv [IsLocalRing S] [IsLocalRing S'] (e : S ≃+* S') :
    (maximalIdeal S).map e = maximalIdeal S' := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx => (mem_maximalIdeal_ringEquiv e x).mpr hx) fun y hy => ?_
  rw [show y = e (e.symm y) by simp]
  exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal_ringEquiv e _).mp (by simpa using hy))

end RingEquivTransport

section PowerSeriesDepth
variable {B : Type*} [CommRing B]

theorem isSMulRegular_powerSeries_X : IsSMulRegular (PowerSeries B) (PowerSeries.X : (PowerSeries B)) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [smul_eq_mul, PowerSeries.coeff_succ_X_mul] using this

/-- `B ≃ (PowerSeries B) ⧸ X (PowerSeries B)` through the constants. -/
def quotXAddEquiv : B ≃+ QuotSMulTop (PowerSeries.X : (PowerSeries B)) (PowerSeries B) :=
  AddEquiv.ofBijective
    ((Submodule.mkQ _).toAddMonoidHom.comp (PowerSeries.C (R := B)).toAddMonoidHom) (by
      constructor
      · intro a b hab
        have h : PowerSeries.C a - PowerSeries.C b ∈
            (PowerSeries.X : (PowerSeries B)) • (⊤ : Submodule (PowerSeries B) (PowerSeries B)) := by
          rw [← Submodule.Quotient.eq]; exact hab
        obtain ⟨g, -, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
        have := congrArg PowerSeries.constantCoeff hg
        simp only [smul_eq_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_sub,
          PowerSeries.constantCoeff_C] at this
        exact sub_eq_zero.mp this.symm
      · intro z
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        refine ⟨PowerSeries.constantCoeff f, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff
          (PowerSeries.C (PowerSeries.constantCoeff f) - f) = 0 by simp)
        change PowerSeries.C (PowerSeries.constantCoeff f) - f ∈ _
        rw [hg]
        exact Submodule.smul_mem_pointwise_smul g _ ⊤ Submodule.mem_top)

theorem quotXAddEquiv_apply (b : B) :
    quotXAddEquiv b = Submodule.Quotient.mk (PowerSeries.C b) := rfl

theorem isWeaklyRegular_powerSeries_cons {bs : List B} (h : IsWeaklyRegular B bs) :
    IsWeaklyRegular (PowerSeries B) (PowerSeries.X :: bs.map PowerSeries.C) := by
  rw [isWeaklyRegular_cons_iff]
  refine ⟨isSMulRegular_powerSeries_X, (AddEquiv.isWeaklyRegular_congr (e := quotXAddEquiv)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => ?_))).mp h⟩
  rw [quotXAddEquiv_apply, quotXAddEquiv_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    smul_eq_mul, map_mul]

theorem maximalIdeal_powerSeries_eq [IsLocalRing B] {bs : List B}
    (hbs : Ideal.ofList bs = maximalIdeal B) :
    Ideal.ofList (PowerSeries.X :: bs.map PowerSeries.C) = maximalIdeal (PowerSeries B) := by
  have hmemC : ∀ b, PowerSeries.C b ∈ maximalIdeal (PowerSeries B) ↔ b ∈ maximalIdeal B := fun b => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
  rw [Ideal.ofList_cons, ← Ideal.map_ofList, hbs]
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.map_le_iff_le_comap.mpr
      fun b hb => (hmemC b).mpr hb)
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  · intro f hf
    have hc : PowerSeries.constantCoeff f ∈ maximalIdeal B := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
      rwa [PowerSeries.isUnit_iff_constantCoeff] at hf
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff
      (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
    rw [show f = PowerSeries.X * g + PowerSeries.C (PowerSeries.constantCoeff f) by
      rw [← hg]; ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _
      (Ideal.subset_span rfl))) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hc))

end PowerSeriesDepth

section MvPowerSeriesDepth
variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- **Depth of `A⟦X₁,…,X_n⟧`.** -/
theorem exists_isWeaklyRegular_mvPowerSeries (as : List A) (has : IsWeaklyRegular A as)
    (hasm : Ideal.ofList as = maximalIdeal A) (n : ℕ) :
    ∃ rs : List (MvPowerSeries (Fin n) A), rs.length = as.length + n ∧
      IsWeaklyRegular (MvPowerSeries (Fin n) A) rs ∧
      Ideal.ofList rs = maximalIdeal (MvPowerSeries (Fin n) A) := by
  induction n with
  | zero =>
    let e : A ≃+* MvPowerSeries (Fin 0) A := (MvPowerSeries.isEmptyEquiv (Fin 0) A).symm.toRingEquiv
    refine ⟨as.map e, by simp, isWeaklyRegular_map_ringEquiv e has, ?_⟩
    rw [ofList_map_ringEquiv, hasm, map_maximalIdeal_ringEquiv]
  | succ n ih =>
    obtain ⟨rs, hlen, hreg, hgen⟩ := ih
    let e : PowerSeries (MvPowerSeries (Fin n) A) ≃+* MvPowerSeries (Fin (n + 1)) A :=
      (MvPowerSeries.finSuccEquiv A n).symm.toRingEquiv
    refine ⟨(PowerSeries.X :: rs.map PowerSeries.C).map e, by simp [hlen]; omega,
      isWeaklyRegular_map_ringEquiv e (isWeaklyRegular_powerSeries_cons hreg), ?_⟩
    rw [ofList_map_ringEquiv, maximalIdeal_powerSeries_eq hgen, map_maximalIdeal_ringEquiv]

end MvPowerSeriesDepth

section ArtinianFibre
universe u v

/-- In a local ring, a prime containing an ideal with Artinian quotient is maximal. -/
theorem sop_of_isArtinianRing {S : Type*} [CommRing S] [IsLocalRing S] (I : Ideal S)
    [IsArtinianRing (S ⧸ I)] (P : Ideal S) [P.IsPrime] (hIP : I ≤ P) : P = maximalIdeal S := by
  have hk : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
  have hP' : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have hmax : (P.map (Ideal.Quotient.mk I)).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have hc : (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    refine sup_eq_left.mpr ?_
    rw [← RingHom.ker_eq_comap_bot]
    exact hk
  have : P.IsMaximal := hc ▸ Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  exact IsLocalRing.eq_maximalIdeal this

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **A system of parameters of `A⟦X₁,…,X_n⟧` is a regular sequence**: if `as` is a regular
sequence generating `𝔪_A`, `#gs ≤ #as + n`, `gs ⊆ 𝔪` and `A⟦X⟧ ⧸ (gs)` is Artinian. -/
theorem isWeaklyRegular_mvPowerSeries_of_isArtinianRing (as : List A)
    (has : IsWeaklyRegular A as) (hasm : Ideal.ofList as = maximalIdeal A) {n : ℕ}
    (gs : List (MvPowerSeries (Fin n) A)) (hlen : gs.length ≤ as.length + n)
    (hgs : ∀ g ∈ gs, g ∈ maximalIdeal (MvPowerSeries (Fin n) A))
    [IsArtinianRing (MvPowerSeries (Fin n) A ⧸ Ideal.ofList gs)] :
    IsWeaklyRegular (MvPowerSeries (Fin n) A) gs := by
  obtain ⟨rs, hrlen, hreg, hgen⟩ := exists_isWeaklyRegular_mvPowerSeries as has hasm n
  have hrsm : ∀ r ∈ rs, r ∈ maximalIdeal (MvPowerSeries (Fin n) A) := fun r hr => by
    rw [← hgen]; exact Ideal.subset_span hr
  exact isWeaklyRegular_of_sop gs rs hreg hrsm (by omega) hgs fun P hP _ hgsP =>
    sop_of_isArtinianRing (Ideal.ofList gs) P (Ideal.span_le.mpr hgsP)

/-- **`(π, f₁, …, f_d)` is regular on `A⟦X₁,…,X_d⟧`** for a local domain `A` with `𝔪_A = (π)`,
whenever `A⟦X⟧ ⧸ (π, f)` is Artinian. -/
theorem isWeaklyRegular_pi_cons_of_isArtinianRing [IsDomain A] {π : A} (hπ : π ≠ 0)
    (hπm : Ideal.span {π} = maximalIdeal A) {d : ℕ} (fs : List (MvPowerSeries (Fin d) A))
    (hlen : fs.length ≤ d) (hfs : ∀ f ∈ fs, f ∈ maximalIdeal (MvPowerSeries (Fin d) A))
    [IsArtinianRing (MvPowerSeries (Fin d) A ⧸ Ideal.ofList (MvPowerSeries.C π :: fs))] :
    IsWeaklyRegular (MvPowerSeries (Fin d) A) (MvPowerSeries.C π :: fs) := by
  have has : IsWeaklyRegular A [π] :=
    (isWeaklyRegular_singleton_iff A π).mpr fun a b h => mul_left_cancel₀ hπ h
  have hasm : Ideal.ofList [π] = maximalIdeal A := by
    rw [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, hπm]
  refine isWeaklyRegular_mvPowerSeries_of_isArtinianRing [π] has hasm _ (by simp; omega) ?_
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_C, ← mem_nonunits_iff, ← mem_maximalIdeal, ← hπm]
    exact Ideal.subset_span rfl
  · exact hfs g hg

end ArtinianFibre

section BasisLifting
universe u v

/-- **Basis lifting**: a finite module over a Noetherian local ring on which a sequence
generating `𝔪` is regular is free. -/
theorem free_of_isWeaklyRegular_generators (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {M : Type v}
      [AddCommGroup M] [Module R M] [Module.Finite R M] (xs : List R), xs.length = n →
      IsWeaklyRegular M xs → Ideal.ofList xs = maximalIdeal R → Module.Free R M := by
  induction n with
  | zero =>
    intro R _ _ _ M _ _ _ xs hlen _ hgen
    rw [List.length_eq_zero_iff.mp hlen, Ideal.ofList_nil] at hgen
    have hfield : IsField R := (isField_iff_maximalIdeal_eq).mpr hgen.symm
    let := hfield.toField
    exact Module.Free.of_divisionRing R M
  | succ n ih =>
    intro R _ _ _ M _ _ _ xs hlen hreg hgen
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    rw [isWeaklyRegular_cons_iff] at hreg
    have hxm : x ∈ maximalIdeal R := by rw [← hgen]; exact Ideal.subset_span (List.mem_cons_self)
    have hne : Ideal.span {x} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hxm
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    have hmapmax : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
        maximalIdeal (R ⧸ Ideal.span {x}) := by
      have hc : (maximalIdeal (R ⧸ Ideal.span {x})).comap (Ideal.Quotient.mk _) =
          maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal
          (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    have hgen' : Ideal.ofList (xs'.map (algebraMap R (R ⧸ Ideal.span {x}))) =
        maximalIdeal (R ⧸ Ideal.span {x}) := by
      rw [← hmapmax, ← hgen, Ideal.ofList_cons, Ideal.map_sup,
        Ideal.map_mk_eq_bot_of_le le_rfl, bot_sup_eq, Ideal.map_ofList]
      rfl
    have hreg' : IsWeaklyRegular (QuotSMulTop x M)
        (xs'.map (algebraMap R (R ⧸ Ideal.span {x}))) :=
      (isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {x}) (QuotSMulTop x M) xs').mpr hreg.2
    have hfree := ih (R := R ⧸ Ideal.span {x}) (M := QuotSMulTop x M) _ (by simpa using hlen)
      hreg' hgen'
    exact (Module.free_quotSMulTop_iff_free R M (maximalIdeal_le_jacobson _ hxm) hreg.1).mp hfree

/-- **Finite maps with Artinian closed fibre and full depth are free (hence flat).** -/
theorem free_of_finite_of_isArtinianRing {R S : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [Module.Finite R S] (xs : List R) (hxs : Ideal.ofList xs = maximalIdeal R)
    (hloc : ∀ x ∈ xs, algebraMap R S x ∈ maximalIdeal S) (rs : List S)
    (hrs : IsWeaklyRegular S rs) (hrsm : ∀ r ∈ rs, r ∈ maximalIdeal S)
    (hlen : xs.length ≤ rs.length)
    [IsArtinianRing (S ⧸ Ideal.ofList (xs.map (algebraMap R S)))] :
    Module.Free R S := by
  have hreg : IsWeaklyRegular S (xs.map (algebraMap R S)) :=
    isWeaklyRegular_of_sop _ rs hrs hrsm (by simpa using hlen)
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hloc x hx)
      fun P hP _ h => sop_of_isArtinianRing (Ideal.ofList (xs.map (algebraMap R S))) P
        (Ideal.span_le.mpr h)
  exact free_of_isWeaklyRegular_generators xs.length xs rfl
    ((isWeaklyRegular_map_algebraMap_iff S S xs).mp hreg) hxs

theorem flat_of_finite_of_isArtinianRing {R S : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [Module.Finite R S] (xs : List R) (hxs : Ideal.ofList xs = maximalIdeal R)
    (hloc : ∀ x ∈ xs, algebraMap R S x ∈ maximalIdeal S) (rs : List S)
    (hrs : IsWeaklyRegular S rs) (hrsm : ∀ r ∈ rs, r ∈ maximalIdeal S)
    (hlen : xs.length ≤ rs.length)
    [IsArtinianRing (S ⧸ Ideal.ofList (xs.map (algebraMap R S)))] :
    Module.Flat R S := by
  have := free_of_finite_of_isArtinianRing xs hxs hloc rs hrs hrsm hlen
  infer_instance

/-- **`A⟦Y₁,…,Y_d⟧ → S ≅ A⟦X₁,…,X_d⟧` local and finite with Artinian closed fibre
`S ⧸ 𝔪_Y S` is free (hence flat).** -/
theorem free_mvPowerSeries_of_finite {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (as : List A) (has : IsWeaklyRegular A as)
    (hasm : Ideal.ofList as = maximalIdeal A) {d : ℕ} {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra (MvPowerSeries (Fin d) A) S]
    [Module.Finite (MvPowerSeries (Fin d) A) S] (e : S ≃+* MvPowerSeries (Fin d) A)
    (hloc : ∀ y ∈ maximalIdeal (MvPowerSeries (Fin d) A),
      algebraMap (MvPowerSeries (Fin d) A) S y ∈ maximalIdeal S)
    [hart : IsArtinianRing (S ⧸
      (maximalIdeal (MvPowerSeries (Fin d) A)).map (algebraMap (MvPowerSeries (Fin d) A) S))] :
    Module.Free (MvPowerSeries (Fin d) A) S := by
  obtain ⟨xs, hxlen, hxreg, hxgen⟩ := exists_isWeaklyRegular_mvPowerSeries as has hasm d
  have hI : Ideal.ofList (xs.map (algebraMap (MvPowerSeries (Fin d) A) S)) =
      (maximalIdeal (MvPowerSeries (Fin d) A)).map (algebraMap (MvPowerSeries (Fin d) A) S) := by
    rw [← Ideal.map_ofList, hxgen]
  have : IsArtinianRing (S ⧸ Ideal.ofList (xs.map (algebraMap (MvPowerSeries (Fin d) A) S))) := by
    rw [hI]; exact hart
  refine free_of_finite_of_isArtinianRing xs hxgen
    (fun x hx => hloc x (by rw [← hxgen]; exact Ideal.subset_span hx)) (xs.map e.symm)
    (isWeaklyRegular_map_ringEquiv e.symm hxreg) (fun r hr => ?_) (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  rw [mem_maximalIdeal_ringEquiv, ← hxgen]
  exact Ideal.subset_span hx

end BasisLifting
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

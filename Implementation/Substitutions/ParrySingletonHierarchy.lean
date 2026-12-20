import Implementation.Substitutions.SourceTilingConfigurations
import Foundations.Spectral.CompanionSolenoidFourier
import Foundations.Substitutions.Geometry.SpectralUnitaryTransfer

/-! The physical configuration correspondence for a singleton Parry row.
The inflation hierarchy is retained: the ordinary periodic configuration
is only its level-zero projection, not the full solenoidal universe seed. -/
namespace Implementation.Substitutions.SourceCoordinates
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Foundations Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.ParryReturn Foundations.Substitutions.ParryEndpoint
open Foundations.FiniteAdelicCarrier.Executable

def singletonLetter (p : ParrySourceParam) : Fin p.scan.N := ⟨0,p.scan_pos⟩

theorem singletonLetter_eq (p : ParrySourceParam) (hN : p.scan.N = 1)
    (b : Fin p.scan.N) : b = singletonLetter p := by
  apply Fin.ext
  have := b.isLt
  simp only [singletonLetter]
  omega

theorem singleton_wrap (p : ParrySourceParam) (hN : p.scan.N = 1) : p.scan.wrap = none := by
  cases hw : p.scan.wrap with
  | none => rfl
  | some m =>
    obtain ⟨hm,hs⟩ := p.canonicalOrbit.periodic m hw
    have hm0 : m = 0 := by omega
    change greedyState p.domain p.scan.N = greedyState p.domain m at hs
    rw [hN,hm0,greedyState_zero] at hs
    have hlt := greedyState_lt_one p.domain 0
    exfalso
    linarith

theorem singleton_beta (p : ParrySourceParam) (hN : p.scan.N = 1) :
    p.domain.β = (p.scan.digits.getD 0 0 : ℝ) := by
  have hs := p.canonicalOrbit.step 0 p.scan_pos
  change greedyState p.domain 1 = p.domain.β * greedyState p.domain 0 - _ at hs
  rw [greedyState_zero] at hs
  have hz := p.canonicalOrbit.finite (singleton_wrap p hN)
  change greedyState p.domain p.scan.N = 0 at hz
  rw [hN] at hz
  rw [hz,mul_one] at hs
  change 0 = p.domain.β - _ at hs
  linarith

theorem singleton_digit_ge_two (p : ParrySourceParam) (hN : p.scan.N = 1) :
    2 ≤ p.scan.digits.getD 0 0 := by
  have h := p.domain.one_lt
  rw [singleton_beta p hN] at h
  have : 1 < p.scan.digits.getD 0 0 := by exact_mod_cast h
  omega

theorem singleton_sigma (p : ParrySourceParam) (hN : p.scan.N = 1)
    (b : Fin p.scan.N) :
    (derivedSubstitution (parrySchema.at () ()) p) b =
      List.replicate (p.scan.digits.getD 0 0) (singletonLetter p) := by
  rw [parrySchema_derivedSubstitution, singletonLetter_eq p hN b]
  unfold ParrySourceParam.sigma
  rw [parrySubstitution_formula,singleton_wrap p hN]
  simp [singletonLetter,hN]

theorem singleton_iterate (p : ParrySourceParam) (hN : p.scan.N = 1) (d : ℕ) :
    substituteIterate (derivedSubstitution (parrySchema.at () ()) p) d (singletonLetter p) =
      List.replicate ((p.scan.digits.getD 0 0)^d) (singletonLetter p) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [substituteIterate_succ,ih]
    change List.flatMap _ _ = _
    rw [List.flatMap_replicate,singleton_sigma p hN]
    simp [pow_succ]

theorem singleton_legal (p : ParrySourceParam) (hN : p.scan.N = 1) (n : ℕ) :
    legalWord p (List.replicate n (singletonLetter p)) := by
  have hpow : n ≤ (p.scan.digits.getD 0 0)^n := by
    have hd := singleton_digit_ge_two p hN
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 1 ≤ (p.scan.digits.getD 0 0)^n := Nat.one_le_pow _ _ (by omega)
      nlinarith
  refine ⟨n,singletonLetter p,?_⟩
  rw [singleton_iterate p hN]
  refine ⟨[],List.replicate ((p.scan.digits.getD 0 0)^n-n) (singletonLetter p),?_⟩
  simp only [List.nil_append,← List.replicate_add]
  congr 1
  omega

noncomputable def periodicConfiguration (p : ParrySourceParam) (hN : p.scan.N = 1)
    (a : ℝ) : TilingConfiguration p where
  label _ := singletonLetter p
  endpoint i := a + (i : ℝ)
  increasing := by
    intro i j h
    have hh : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
    change a+(i : ℝ) < a+(j : ℝ)
    linarith
  length_eq := by intro i; change a + ((i+1 : ℤ) : ℝ) = a + (i : ℝ) + tileLength p ⟨0,p.scan_pos⟩; rw [tileLength_zero]; push_cast; ring
  covers := by
    intro x
    refine ⟨⌊x-a⌋,?_,?_⟩
    · have := Int.floor_le (x-a); linarith
    · have := Int.lt_floor_add_one (x-a); push_cast; linarith
  legal := by intro i n; simpa using singleton_legal p hN n

theorem singleton_endpoints (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : TilingConfiguration p) (i : ℤ) : C.endpoint i = C.endpoint 0 + (i : ℝ) := by
  have hstep : ∀ j : ℤ, C.endpoint (j+1) = C.endpoint j + 1 := by
    intro j
    rw [C.length_eq,singletonLetter_eq p hN (C.label j)]
    exact congrArg (C.endpoint j + ·) (tileLength_zero p)
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hstep,ih]; push_cast; ring
  | pred i ih =>
    have hs := hstep (-(i : ℤ)-1)
    have he : -(i : ℤ)-1+1 = -(i : ℤ) := by omega
    rw [he,ih] at hs
    push_cast at hs ⊢
    linarith

theorem singleton_configuration (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : TilingConfiguration p) : C = periodicConfiguration p hN (C.endpoint 0) := by
  apply TilingConfiguration.ext
  · funext i
    exact singletonLetter_eq p hN _
  · funext i
    exact singleton_endpoints p hN C i

theorem integer_phase_zero (i : ℤ) : ((i : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  exact ⟨i,by simp [zsmul_eq_mul]⟩

theorem singleton_origin_respects (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C D : TilingConfiguration p) (h : tileSet p C = tileSet p D) :
    (C.endpoint 0 : UnitAddCircle) = (D.endpoint 0 : UnitAddCircle) := by
  have hc : (C.endpoint 0,C.label 0) ∈ tileSet p D := by rw [← h]; exact ⟨0,rfl⟩
  obtain ⟨j,hj⟩ := hc
  have he := congrArg Prod.fst hj
  change D.endpoint j = C.endpoint 0 at he
  rw [← he,singleton_endpoints p hN D j,QuotientAddGroup.mk_add,integer_phase_zero,add_zero]

noncomputable def singletonOrigin (p : ParrySourceParam) (hN : p.scan.N = 1) :
    PhysicalTiling p → UnitAddCircle :=
  Quotient.lift (fun C => (C.endpoint 0 : UnitAddCircle)) (singleton_origin_respects p hN)

theorem periodic_same_phase (p : ParrySourceParam) (hN : p.scan.N = 1) (a b : ℝ)
    (hab : (a : UnitAddCircle) = (b : UnitAddCircle)) :
    tileSet p (periodicConfiguration p hN a) = tileSet p (periodicConfiguration p hN b) := by
  have hz : ((a-b : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.mk_sub,hab,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  have hab' : a-b = (j : ℝ) := by simpa [zsmul_eq_mul] using hj.symm
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i+j,?_⟩
    apply Prod.ext
    · change b + ((i+j : ℤ) : ℝ) = a+(i : ℝ)
      push_cast
      linarith
    · rfl
  · rintro ⟨i,rfl⟩
    refine ⟨i-j,?_⟩
    apply Prod.ext
    · change a + ((i-j : ℤ) : ℝ) = b+(i : ℝ)
      push_cast
      linarith
    · rfl

noncomputable def singletonTiling (p : ParrySourceParam) (hN : p.scan.N = 1) :
    UnitAddCircle → PhysicalTiling p :=
  Quotient.lift (fun a => Quotient.mk _ (periodicConfiguration p hN a)) (by
    intro a b h
    apply Quotient.sound
    exact periodic_same_phase p hN a b (Quotient.sound h))

/-- Concrete configurations, not a diagonal spectral surrogate: the forward
map reads a physical vertex and the inverse supplies all labelled intervals. -/
noncomputable def singletonCircleEquiv (p : ParrySourceParam) (hN : p.scan.N = 1) :
    PhysicalTiling p ≃ UnitAddCircle where
  toFun := singletonOrigin p hN
  invFun := singletonTiling p hN
  left_inv := by
    intro C
    induction C using Quotient.inductionOn with
    | h C =>
      change Quotient.mk _ (periodicConfiguration p hN (C.endpoint 0)) = Quotient.mk _ C
      rw [← singleton_configuration p hN C]
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      change ((a + (0 : ℤ) : ℝ) : UnitAddCircle) = (a : UnitAddCircle)
      simp

theorem singleton_origin_translation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (C : PhysicalTiling p) (t : ℝ) :
    singletonOrigin p hN ((physicalTilingFlow p).act t C) =
      singletonOrigin p hN C + (t : UnitAddCircle) := by
  induction C using Quotient.inductionOn with
  | h C => rfl

theorem periodicConfiguration_continuous (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Continuous (periodicConfiguration p hN) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun a : ℝ => ((fun _ : ℤ => singletonLetter p),fun i : ℤ => a+(i : ℝ)))
  exact continuous_const.prodMk (continuous_pi fun _ => continuous_id.add continuous_const)

theorem singletonOrigin_continuous (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Continuous (singletonOrigin p hN) := by
  apply continuous_quot_lift
  have hc : Continuous (fun C : TilingConfiguration p => (C.label,C.endpoint)) := continuous_induced_dom
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 0).comp (continuous_snd.comp hc))

theorem singletonTiling_continuous (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Continuous (singletonTiling p hN) :=
  continuous_quot_lift _ (continuous_quotient_mk'.comp (periodicConfiguration_continuous p hN))

noncomputable def singletonCircleHomeomorph (p : ParrySourceParam) (hN : p.scan.N = 1) :
    PhysicalTiling p ≃ₜ UnitAddCircle where
  toEquiv := singletonCircleEquiv p hN
  continuous_toFun := singletonOrigin_continuous p hN
  continuous_invFun := singletonTiling_continuous p hN

/-- The actual vertices produced by inflating each singleton tile and
putting its M children in prefix order, where M is the computed greedy digit. -/
def singletonRefinedVertices (p : ParrySourceParam) (hN : p.scan.N = 1)
    (a : ℝ) : Set (ℝ × Fin p.scan.N) :=
  {x | ∃ i : ℤ, ∃ j : Fin (p.scan.digits.getD 0 0),
    x = (p.domain.β*(a+(i : ℝ))+(j.val : ℝ),singletonLetter p)}

theorem singleton_refinement_tiles (p : ParrySourceParam) (hN : p.scan.N = 1) (a : ℝ) :
    singletonRefinedVertices p hN a = tileSet p (periodicConfiguration p hN (p.domain.β*a)) := by
  have hm := singleton_digit_ge_two p hN
  have hb := singleton_beta p hN
  ext x
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨(p.scan.digits.getD 0 0 : ℤ)*i+j.val,?_⟩
    apply Prod.ext
    · change p.domain.β*a+(((p.scan.digits.getD 0 0 : ℤ)*i+j.val : ℤ) : ℝ) = _
      push_cast
      rw [hb]
      ring
    · rfl
  · rintro ⟨k,rfl⟩
    let m : ℤ := p.scan.digits.getD 0 0
    have hmpos : 0 < m := by dsimp [m]; omega
    have hrem : 0 ≤ k % m := Int.emod_nonneg _ (ne_of_gt hmpos)
    have hlt : k % m < m := Int.emod_lt_of_pos _ hmpos
    refine ⟨k/m,⟨(k%m).toNat,by omega⟩,?_⟩
    apply Prod.ext
    · change p.domain.β*a+(k : ℝ) = p.domain.β*(a+((k/m : ℤ) : ℝ))+(((k%m).toNat : ℕ) : ℝ)
      have hdiv := Int.ediv_mul_add_emod k m
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hdiv
      have hnat : ((k%m).toNat : ℤ) = k%m := Int.toNat_of_nonneg hrem
      have hnat' : (((k%m).toNat : ℕ) : ℝ) = (k%m : ℤ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [hnat',hb]
      dsimp [m] at hcast ⊢
      push_cast at hcast
      nlinarith
    · rfl

end Implementation.Substitutions.SourceCoordinates

/- Ravel Project, various models
Read the finite translation commutators in the cyclotomic tower. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationCommutator
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizedTateMatrix

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj

noncomputable section

section FiniteLog

variable {k : ℕ} [NeZero k] {ζ : Closureˣ}

private def rootPowers (h : IsPrimitiveRoot ζ k) :
    ZMod k ≃+ Additive (rootsOfUnity k Closure) :=
  h.zmodEquivZPowers.trans (MulEquiv.toAdditive (MulEquiv.subgroupCongr h.zpowers_eq))

/-- Read a root of unity against a specified primitive root. -/
def finiteRootLog (h : IsPrimitiveRoot ζ k) :
    Additive (rootsOfUnity k Closure) ≃+ ZMod k :=
  (rootPowers h).symm

theorem finiteRootLog_pow (h : IsPrimitiveRoot ζ k) (a : ℕ) :
    finiteRootLog h (Additive.ofMul ⟨ζ ^ a, by
      change (ζ ^ a) ^ k = 1
      rw [pow_right_comm, h.pow_eq_one, one_pow]⟩) = a := by
  apply (rootPowers h).symm_apply_eq.mpr
  unfold rootPowers
  rw [AddEquiv.trans_apply, IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat]
  rfl

theorem finiteRootLog_read (h : IsPrimitiveRoot ζ k) (u : rootsOfUnity k Closure) :
    ζ ^ (finiteRootLog h (Additive.ofMul u)).val = u.val := by
  let a := (finiteRootLog h (Additive.ofMul u)).val
  let v : rootsOfUnity k Closure := ⟨ζ ^ a, by
    change (ζ ^ a) ^ k = 1
    rw [pow_right_comm, h.pow_eq_one, one_pow]⟩
  have eq : finiteRootLog h (Additive.ofMul v) = finiteRootLog h (Additive.ofMul u) :=
    (finiteRootLog_pow h a).trans (ZMod.natCast_zmod_val _)
  exact congrArg Subtype.val ((finiteRootLog h).injective eq)

private theorem finiteRootLog_of_pow_eq (h : IsPrimitiveRoot ζ k) (u : rootsOfUnity k Closure)
    (a : ℕ) (e : ζ ^ a = u.val) : finiteRootLog h (Additive.ofMul u) = a := by
  let v : rootsOfUnity k Closure := ⟨ζ ^ a, e.symm ▸ u.property⟩
  exact (congrArg (fun w => finiteRootLog h (Additive.ofMul w))
    (Subtype.ext e : v = u)).symm.trans (finiteRootLog_pow h a)

end FiniteLog

variable {p : ℕ} [Fact p.Prime]

instance primePowNeZero (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- A compatible power of roots is sent to its compatible residue. -/
theorem finiteRootLog_reduce {n : ℕ} {ζ₀ ζ₁ : Closureˣ}
    (h₀ : IsPrimitiveRoot ζ₀ (p ^ n)) (h₁ : IsPrimitiveRoot ζ₁ (p ^ (n + 1)))
    (hζ : ζ₁ ^ p = ζ₀) (u₀ : rootsOfUnity (p ^ n) Closure)
    (u₁ : rootsOfUnity (p ^ (n + 1)) Closure) (hu : u₁.val ^ p = u₀.val) :
    ZMod.cast (finiteRootLog h₁ (Additive.ofMul u₁)) =
      finiteRootLog h₀ (Additive.ofMul u₀) := by
  let a := (finiteRootLog h₁ (Additive.ofMul u₁)).val
  have ha : ζ₀ ^ a = u₀.val := by
    rw [← hu, ← hζ, pow_right_comm, finiteRootLog_read h₁]
  rw [ZMod.cast_eq_val]
  exact (finiteRootLog_of_pow_eq h₀ u₀ a ha).symm


private instance enoughRoots (i : ℕ) : HasEnoughRootsOfUnity Closure (p ^ i) := by
  let : NeZero ((p ^ i : ℕ) : Closure) := ⟨by exact_mod_cast (NeZero.ne (p ^ i))⟩
  exact IsSepClosed.hasEnoughRootsOfUnity Closure _

theorem finiteRootLog_galois {n : ℕ} {ζ : Closureˣ} (h : IsPrimitiveRoot ζ (p ^ n))
    (σ : Galois) (u v : rootsOfUnity (p ^ n) Closure)
    (hv : v.val = Units.map σ.toRingEquiv.toMonoidHom u.val) :
    finiteRootLog h (Additive.ofMul v) =
      PadicInt.toZModPow n (cyclotomicCharacter Closure p σ.toRingEquiv).val *
        finiteRootLog h (Additive.ofMul u) := by
  let χ := PadicInt.toZModPow n (cyclotomicCharacter Closure p σ.toRingEquiv).val
  let a := finiteRootLog h (Additive.ofMul u)
  have hσ := cyclotomicCharacter.spec p σ.toRingEquiv (u.val : Closure) (by
    exact congrArg Units.val u.property)
  have e : ζ ^ (χ.val * a.val) = v.val := by
    rw [Nat.mul_comm, pow_mul, finiteRootLog_read h u]
    apply Units.ext
    rw [hv]
    exact hσ.symm
  rw [finiteRootLog_of_pow_eq h v _ e, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Include the trivial level, followed by the positive levels of the root tower. -/
structure PrimitiveRootTower (p : ℕ) where
  root : ℕ → Closureˣ
  primitive (n : ℕ) : IsPrimitiveRoot (root n) (p ^ n)
  step (n : ℕ) : root (n + 1) ^ p = root n

def primitiveRootTower (p : ℕ) [Fact p.Prime] : PrimitiveRootTower p := by
  let data := exists_compatible_primitiveRoots (p := p)
  let r : ℕ → Closure := fun n => Nat.casesOn n 1 data.choose
  have primitive (n : ℕ) : IsPrimitiveRoot (r n) (p ^ n) := by
    cases n with
    | zero => exact ⟨one_pow _, fun l _ => one_dvd l⟩
    | succ n => exact data.choose_spec.1 n
  refine ⟨fun n => ((primitive n).isUnit (NeZero.ne _)).unit,
    fun n => (primitive n).isUnit_unit (NeZero.ne _), ?_⟩
  intro n
  apply Units.ext
  change (r (n + 1)) ^ p = r n
  cases n with
  | zero =>
    change data.choose 0 ^ p = 1
    have h := (data.choose_spec.1 0).pow_eq_one
    change data.choose 0 ^ (p ^ 1) = 1 at h
    simpa only [pow_one] using h
  | succ n => exact data.choose_spec.2 n

private def castStep {i j : ℕ} (h : i ≤ j) : ZMod (p ^ j) →+* ZMod (p ^ i) :=
  ZMod.castHom (pow_dvd_pow p h) _

omit [Fact p.Prime] in
private theorem castStep_chain (a : ∀ n, ZMod (p ^ n))
    (step : ∀ n, castStep (p := p) (Nat.le_succ n) (a (n + 1)) = a n)
    {i j : ℕ} (h : i ≤ j) : castStep (p := p) h (a j) = a i := by
  induction j, h using Nat.le_induction with
  | base =>
    change ZMod.castHom (dvd_refl _) _ (a i) = _
    rw [ZMod.castHom_self]; rfl
  | succ j hj ih =>
    change ZMod.castHom (pow_dvd_pow p (Nat.le.step hj)) _ (a (j + 1)) = _
    rw [← ZMod.castHom_comp (pow_dvd_pow p hj) (pow_dvd_pow p (Nat.le_succ j)),
      RingHom.comp_apply]
    change castStep hj (castStep (Nat.le_succ j) (a (j + 1))) = a i
    rw [step j]
    exact ih

private def residuePolynomial (a : ∀ n, ZMod (p ^ n)) (n : ℕ) :
    Polynomial ℤ →+* ZMod (p ^ n) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (a n)

omit [Fact p.Prime] in
private theorem residuePolynomial_compatible (a : ∀ n, ZMod (p ^ n))
    (step : ∀ n, castStep (p := p) (Nat.le_succ n) (a (n + 1)) = a n)
    (i j : ℕ) (h : i ≤ j) :
    (castStep (p := p) h).comp (residuePolynomial a j) = residuePolynomial a i := by
  apply Polynomial.ringHom_ext
  · intro z
    simp [residuePolynomial]
  · simpa [residuePolynomial] using castStep_chain a step h

/-- Realize a compatible sequence of residues as a p-adic integer. -/
def residueLimit (a : ∀ n, ZMod (p ^ n))
    (step : ∀ n, castStep (p := p) (Nat.le_succ n) (a (n + 1)) = a n) : ℤ_[p] :=
  PadicInt.lift (residuePolynomial_compatible a step) Polynomial.X

theorem residueLimit_reduce (a : ∀ n, ZMod (p ^ n))
    (step : ∀ n, castStep (p := p) (Nat.le_succ n) (a (n + 1)) = a n) (n : ℕ) :
    PadicInt.toZModPow n (residueLimit a step) = a n := by
  have e := congrArg (fun f : Polynomial ℤ →+* ZMod (p ^ n) => f Polynomial.X)
    (PadicInt.lift_spec (residuePolynomial_compatible a step) n)
  simpa [residueLimit, residuePolynomial] using e


section FramedLevels

open LineBundleFrames

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- The geometric points killed by the level exponent. -/
def torsionPoints (m : ℕ) : AddSubgroup (Points A) :=
  (nsmulAddMonoidHom (α := Points A) m).ker

private theorem torsionPoints_killed {m : ℕ} (x : torsionPoints A m) : m • x = 0 := by
  apply Subtype.ext
  exact x.property

/-- Coordinates at one level, on an invariant covering of the base change. -/
structure FramedTorsionLevel (m : ℕ) where
  Index : Type
  chart : Index → (baseExt A).Opens
  cover : ⊤ ≤ iSup chart
  bundle : Cocycle chart
  stable (x : torsionPoints A m) (i : Index) : chart i ≤ (translateG A x) ⁻¹ᵁ chart i

variable {A} {m : ℕ}

abbrev FramedTorsionLevel.Lifts (L : FramedTorsionLevel A m) :=
  ∀ x : torsionPoints A m, TranslationLift L.bundle x L.stable

def FramedTorsionLevel.scalar (L : FramedTorsionLevel A m) (lift : L.Lifts)
    (x y : torsionPoints A m) : Γ(Spec (.of Closure), ⊤)ˣ :=
  commutatorScalar L.cover (lift x) (lift y)

/-- The finite value is read from the actual local-frame commutator. -/
def FramedTorsionLevel.root (L : FramedTorsionLevel A m) (lift : L.Lifts)
    (x y : torsionPoints A m) : rootsOfUnity m Closure :=
  commutatorRoot L.cover (lift x) (lift y) (torsionPoints_killed A x)

private theorem FramedTorsionLevel.scalar_add_left (L : FramedTorsionLevel A m)
    (lift : L.Lifts) (x y z : torsionPoints A m) :
    L.scalar lift (x + y) z = L.scalar lift x z * L.scalar lift y z :=
  (commutatorScalar_lift_independent_left L.cover (lift (x + y))
    (TranslationLift.comp (lift x) (lift y)) (lift z)).trans
    (commutatorScalar_add_left L.cover (lift x) (lift y) (lift z))

private theorem FramedTorsionLevel.scalar_add_right (L : FramedTorsionLevel A m)
    (lift : L.Lifts) (x y z : torsionPoints A m) :
    L.scalar lift x (y + z) = L.scalar lift x y * L.scalar lift x z :=
  (commutatorScalar_lift_independent L.cover (lift x) (lift x) (lift (y + z))
    (TranslationLift.comp (lift y) (lift z))).trans
    (commutatorScalar_add_right L.cover (lift x) (lift y) (lift z))

variable [NeZero m] {ζ : Closureˣ}

private def FramedTorsionLevel.logPair (L : FramedTorsionLevel A m) (lift : L.Lifts)
    (hζ : IsPrimitiveRoot ζ m) (x y : torsionPoints A m) : ZMod m :=
  finiteRootLog hζ (Additive.ofMul (L.root lift x y))

private theorem FramedTorsionLevel.logPair_add_left (L : FramedTorsionLevel A m)
    (lift : L.Lifts) (hζ : IsPrimitiveRoot ζ m) (x y z : torsionPoints A m) :
    L.logPair lift hζ (x + y) z = L.logPair lift hζ x z + L.logPair lift hζ y z := by
  simp only [FramedTorsionLevel.logPair, ← (finiteRootLog hζ).map_add]
  apply congrArg (finiteRootLog hζ)
  apply Subtype.ext
  change Units.map _ (L.scalar lift (x + y) z) =
    Units.map _ (L.scalar lift x z) * Units.map _ (L.scalar lift y z)
  rw [L.scalar_add_left, map_mul]

private theorem FramedTorsionLevel.logPair_add_right (L : FramedTorsionLevel A m)
    (lift : L.Lifts) (hζ : IsPrimitiveRoot ζ m) (x y z : torsionPoints A m) :
    L.logPair lift hζ x (y + z) = L.logPair lift hζ x y + L.logPair lift hζ x z := by
  simp only [FramedTorsionLevel.logPair, ← (finiteRootLog hζ).map_add]
  apply congrArg (finiteRootLog hζ)
  apply Subtype.ext
  change Units.map _ (L.scalar lift x (y + z)) =
    Units.map _ (L.scalar lift x y) * Units.map _ (L.scalar lift x z)
  rw [L.scalar_add_right, map_mul]

private theorem FramedTorsionLevel.logPair_self (L : FramedTorsionLevel A m)
    (lift : L.Lifts) (hζ : IsPrimitiveRoot ζ m) (x : torsionPoints A m) :
    L.logPair lift hζ x x = 0 := by
  rw [← (finiteRootLog hζ).map_zero]
  apply congrArg (finiteRootLog hζ)
  apply Subtype.ext
  change Units.map _ (commutatorScalar L.cover (lift x) (lift x)) = 1
  rw [commutatorScalar_self, map_one]

private def FramedTorsionLevel.additiveLog (L : FramedTorsionLevel A m) (lift : L.Lifts)
    (hζ : IsPrimitiveRoot ζ m) : torsionPoints A m →+ torsionPoints A m →+ ZMod m := by
  let add (x : torsionPoints A m) : torsionPoints A m →+ ZMod m :=
    AddMonoidHom.mk' (L.logPair lift hζ x) (L.logPair_add_right lift hζ x)
  exact AddMonoidHom.mk' add fun x y => AddMonoidHom.ext fun z =>
    L.logPair_add_left lift hζ x y z

end FramedLevels


section Tate

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- Evaluate the thread in its actual geometric torsion subgroup. -/
def tateLevel (n : ℕ) : Integral A p →+ torsionPoints A (p ^ n) where
  toFun x := ⟨x.val n, Tate.torsion x n⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The level transition is multiplication by the prime on the geometric points. -/
def torsionDivision (n : ℕ) (x : torsionPoints A (p ^ (n + 1))) :
    torsionPoints A (p ^ n) :=
  ⟨p • x.val, by
    change p ^ n • (p • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩

omit [Fact p.Prime] in
theorem torsionDivision_tateLevel (n : ℕ) (x : Integral A p) :
    torsionDivision n (tateLevel (n + 1) x) = tateLevel n x :=
  Subtype.ext (x.property.2 n)

/-- Absolute Galois preserves the geometric torsion subgroup. -/
def torsionAction {m : ℕ} (g : Galois) (x : torsionPoints A m) : torsionPoints A m :=
  ⟨action A g x.val, by
    change m • action A g x.val = 0
    rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]⟩

theorem tateLevel_action (n : ℕ) (g : Galois) (x : Integral A p) :
    tateLevel n (integralAction A p g x) = torsionAction g (tateLevel n x) := rfl

variable (levels : ∀ n, FramedTorsionLevel A (p ^ n))
variable (lift : ∀ n, (levels n).Lifts) (roots : PrimitiveRootTower p)

/-- Read the commutators of the actual points of the thread at this level. -/
def tateCommutatorResidue (n : ℕ) (x y : Integral A p) : ZMod (p ^ n) :=
  (levels n).additiveLog (lift n) (roots.primitive n) (tateLevel n x) (tateLevel n y)

theorem tateCommutatorResidue_zero (x y : Integral A p) :
    tateCommutatorResidue levels lift roots 0 x y = 0 := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

variable (division : ∀ n (x y : torsionPoints A (p ^ (n + 1))),
  ((levels (n + 1)).root (lift (n + 1)) x y).val ^ p =
    ((levels n).root (lift n) (torsionDivision n x) (torsionDivision n y)).val)

include division in
private theorem tateCommutator_step (x y : Integral A p) (n : ℕ) :
    castStep (p := p) (Nat.le_succ n) (tateCommutatorResidue levels lift roots (n + 1) x y) =
      tateCommutatorResidue levels lift roots n x y := by
  have h := division n (tateLevel (n + 1) x) (tateLevel (n + 1) y)
  rw [torsionDivision_tateLevel, torsionDivision_tateLevel] at h
  exact finiteRootLog_reduce (roots.primitive n) (roots.primitive (n + 1)) (roots.step n) _ _ h

def tateCommutatorValue (x y : Integral A p) : ℤ_[p] :=
  residueLimit (fun n => tateCommutatorResidue levels lift roots n x y)
    (tateCommutator_step levels lift roots division x y)

theorem tateCommutatorValue_reduce (n : ℕ) (x y : Integral A p) :
    PadicInt.toZModPow n (tateCommutatorValue levels lift roots division x y) =
      tateCommutatorResidue levels lift roots n x y := residueLimit_reduce _ _ _

private theorem tateLevel_smul (n : ℕ) (a : ℤ_[p]) (x : Integral A p) :
    tateLevel n (a • x) = Tate.digit a n • tateLevel n x := Subtype.ext (Tate.eval_smul a x n)

private theorem tateCommutatorResidue_smul_left (n : ℕ) (a : ℤ_[p]) (x y : Integral A p) :
    tateCommutatorResidue levels lift roots n (a • x) y =
      PadicInt.toZModPow n a * tateCommutatorResidue levels lift roots n x y := by
  unfold tateCommutatorResidue
  rw [tateLevel_smul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  rw [Tate.digit, ZMod.natCast_zmod_val]

private theorem tateCommutatorResidue_smul_right (n : ℕ) (a : ℤ_[p]) (x y : Integral A p) :
    tateCommutatorResidue levels lift roots n x (a • y) =
      PadicInt.toZModPow n a * tateCommutatorResidue levels lift roots n x y := by
  unfold tateCommutatorResidue
  rw [tateLevel_smul, map_nsmul, nsmul_eq_mul, Tate.digit, ZMod.natCast_zmod_val]

/-- The compatible readings construct the bilinear form on integral Tate threads. -/
def tateCommutatorForm : LinearMap.BilinForm ℤ_[p] (Integral A p) := by
  let value := tateCommutatorValue levels lift roots division
  have red (n : ℕ) (x y : Integral A p) :=
    tateCommutatorValue_reduce levels lift roots division n x y
  let f (x : Integral A p) : Integral A p →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := value x
      map_add' := fun y z => PadicInt.ext_of_toZModPow.mp fun n => by
        rw [map_add, red, red, red]
        simp only [tateCommutatorResidue, map_add]
      map_smul' := fun a y => PadicInt.ext_of_toZModPow.mp fun n => by
        change PadicInt.toZModPow n (value x (a • y)) = PadicInt.toZModPow n (a * value x y)
        rw [map_mul, red, red, tateCommutatorResidue_smul_right] }
  exact
    { toFun := f
      map_add' := fun x y => LinearMap.ext fun z => PadicInt.ext_of_toZModPow.mp fun n => by
        change PadicInt.toZModPow n (value (x + y) z) = PadicInt.toZModPow n (value x z + value y z)
        rw [map_add, red, red, red]
        simp only [tateCommutatorResidue, map_add, AddMonoidHom.add_apply]
      map_smul' := fun a x => LinearMap.ext fun y => PadicInt.ext_of_toZModPow.mp fun n => by
        change PadicInt.toZModPow n (value (a • x) y) = PadicInt.toZModPow n (a * value x y)
        rw [map_mul, red, red, tateCommutatorResidue_smul_left] }

theorem tateCommutatorForm_reduce (n : ℕ) (x y : Integral A p) :
    PadicInt.toZModPow n (tateCommutatorForm levels lift roots division x y) =
      tateCommutatorResidue levels lift roots n x y :=
  tateCommutatorValue_reduce levels lift roots division n x y

theorem tateCommutatorForm_alternating :
    (tateCommutatorForm levels lift roots division).IsAlt := by
  intro x
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [tateCommutatorForm_reduce, map_zero]
  exact (levels n).logPair_self _ _ _

theorem tateCommutatorForm_equivariant
    (descent : ∀ n (g : Galois) (x y : torsionPoints A (p ^ n)),
      ((levels n).root (lift n) (torsionAction g x) (torsionAction g y)).val =
        Units.map g.toRingEquiv.toMonoidHom ((levels n).root (lift n) x y).val)
    (g : Galois) (x y : Integral A p) :
    tateCommutatorForm levels lift roots division (integralAction A p g x) (integralAction A p g y) =
      (cyclotomicCharacter Closure p g.toRingEquiv).val *
        tateCommutatorForm levels lift roots division x y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_mul, tateCommutatorForm_reduce, tateCommutatorForm_reduce]
  simp only [tateCommutatorResidue, tateLevel_action]
  exact finiteRootLog_galois (roots.primitive n) g _ _ (descent n g _ _)


/-- The chosen division lifts preserve precisely the input basis at level one. -/
theorem FirstLevel.basis_tateLevel (d : FirstLevel A p) (i : Index) :
    (tateLevel 1 (d.basis i)).val = d.roots i := by
  unfold FirstLevel.basis Tate.basisOfDivision Tate.basis
  rw [show (Module.Basis.ofEquivFun _ : Module.Basis Index ℤ_[p] (Integral A p)) i = _
    from congrFun (Module.Basis.coe_ofEquivFun _) i]
  change (Tate.synth (fun j => Tate.prolong d.divide d.right (d.roots j) (d.killed j))
    (Pi.single i 1)).val 1 = d.roots i
  have e : Tate.synth (fun j => Tate.prolong d.divide d.right (d.roots j) (d.killed j))
      (Pi.single i 1) = Tate.prolong d.divide d.right (d.roots i) (d.killed i) := by
    rcases i with i | i <;> fin_cases i <;> simp [Tate.synth]
  rw [e]
  rfl

private def FirstLevel.rootPoint (d : FirstLevel A p) (i : Index) : torsionPoints A (p ^ 1) :=
  ⟨d.roots i, by change p ^ 1 • d.roots i = 0; rw [pow_one]; exact d.killed i⟩

/-- The Gram matrix modulo p is the finite commutator on the given p-torsion basis. -/
theorem FirstLevel.tateCommutator_gram_reduce (d : FirstLevel A p) (i j : Index) :
    (LinearMap.BilinForm.toMatrix d.basis (tateCommutatorForm levels lift roots division)).map
        (PadicInt.toZModPow 1) i j =
      (levels 1).logPair (lift 1) (roots.primitive 1)
        (d.rootPoint i) (d.rootPoint j) := by
  rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, tateCommutatorForm_reduce]
  have e (k : Index) : tateLevel 1 (d.basis k) = d.rootPoint k :=
    Subtype.ext (d.basis_tateLevel k)
  unfold tateCommutatorResidue
  rw [e i, e j]
  rfl

private theorem gram_mulVec (b : Module.Basis Index ℤ_[p] (Integral A p))
    (B : LinearMap.BilinForm ℤ_[p] (Integral A p)) (a : Index → ℤ_[p]) (j : Index) :
    ((LinearMap.BilinForm.toMatrix b B)ᵀ *ᵥ a) j =
      B (∑ i, a i • b i) (b j) := by
  simp [Matrix.mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply, smul_eq_mul, mul_comm]

private theorem tateLevel_one_surjective (d : FirstLevel A p) :
    Function.Surjective (tateLevel (A := A) (p := p) 1) := by
  intro x
  have hx : p ^ 1 • x.val = 0 := x.property
  have killed : p • x.val = 0 := by simpa only [pow_one] using hx
  exact ⟨Tate.prolong d.divide d.right x.val killed, Subtype.ext rfl⟩

/-- Trivial radical at level one gives a unit integral determinant. -/
theorem FirstLevel.tateCommutator_isUnit_det (d : FirstLevel A p)
    (radical : ∀ x : torsionPoints A (p ^ 1),
      (∀ y, (levels 1).root (lift 1) x y = 1) → x = 0) :
    IsUnit (LinearMap.BilinForm.toMatrix d.basis
      (tateCommutatorForm levels lift roots division)).det := by
  let : Fact ((p ^ 1).Prime) := ⟨by simpa only [pow_one] using (Fact.out : p.Prime)⟩
  let B := tateCommutatorForm levels lift roots division
  let G := LinearMap.BilinForm.toMatrix d.basis B
  let red := PadicInt.toZModPow (p := p) 1
  have kernel (r : Index → ZMod (p ^ 1)) (hr : ((Gᵀ).map red) *ᵥ r = 0) : r = 0 := by
    let a : Index → ℤ_[p] := fun i => (r i).val
    let x : Integral A p := ∑ i, a i • d.basis i
    have read (i : Index) : red (a i) = r i := by
      change red ((r i).val : ℤ_[p]) = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hzero (j : Index) : red (B x (d.basis j)) = 0 := by
      rw [← gram_mulVec]
      have h := congrFun hr j
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, read,
        Pi.zero_apply] using h
    have allZero (y : Integral A p) : red (B x y) = 0 := by
      rw [← d.basis.sum_repr y, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, smul_eq_mul, map_mul, hzero, mul_zero]
    have x0 : tateLevel 1 x = 0 := radical (tateLevel 1 x) (fun y => by
      obtain ⟨z, rfl⟩ := tateLevel_one_surjective d y
      have eq := allZero z
      change PadicInt.toZModPow 1 (tateCommutatorForm levels lift roots division x z) = 0 at eq
      rw [tateCommutatorForm_reduce] at eq
      apply (finiteRootLog (roots.primitive 1)).injective
      exact eq.trans (map_zero _).symm)
    have hx : (tateLevel 1 x).val =
        Tate.residueSum (p := p) d.roots (fun i => ZMod.cast (r i)) := by
      change (tateLevel 1 (∑ i, a i • d.basis i)).val = _
      rw [map_sum]
      change ((torsionPoints A (p ^ 1)).subtype (∑ i, tateLevel 1 (a i • d.basis i))) = _
      rw [map_sum]
      unfold Tate.residueSum
      apply Finset.sum_congr rfl
      intro i _
      rw [tateLevel_smul]
      change Tate.digit (a i) 1 • (tateLevel 1 (d.basis i)).val = _
      rw [d.basis_tateLevel]
      congr 1
      have h : Tate.digit (a i) 1 = (r i).val := congrArg ZMod.val (read i)
      rw [h]
      exact (ZMod.val_cast_eq_val_of_lt (by simpa only [pow_one] using (r i).val_lt)).symm
    have free := d.free _ (hx.symm.trans (congrArg Subtype.val x0))
    funext i
    have e : (ZMod.cast (r i) : ZMod p) = 0 := congrFun free i
    apply ZMod.val_injective (p ^ 1)
    change (r i).val = (0 : ZMod (p ^ 1)).val
    rw [ZMod.val_zero, ← ZMod.val_cast_eq_val_of_lt (m := p ^ 1) (n := p)
      (by simpa only [pow_one] using (r i).val_lt), e, ZMod.val_zero]
  have nonzero : ((Gᵀ).map red).det ≠ 0 := fun h => by
    obtain ⟨r, hr, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hr (kernel r hz)
  have nd : red G.det ≠ 0 := by
    have e : ((Gᵀ).map red).det = red G.det :=
      (RingHom.map_det red Gᵀ).symm.trans (congrArg red (Matrix.det_transpose G))
    exact e ▸ nonzero
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro h
  apply nd
  have maxIdeal : RingHom.ker red = IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  exact RingHom.mem_ker.mp (maxIdeal.symm ▸ h)

/-- Solve for a preimage of each functional by the inverse transpose Gram matrix. -/
theorem FirstLevel.tateCommutator_perfect (d : FirstLevel A p)
    (radical : ∀ x : torsionPoints A (p ^ 1),
      (∀ y, (levels 1).root (lift 1) x y = 1) → x = 0) :
    Function.Surjective (tateCommutatorForm levels lift roots division) := by
  let B := tateCommutatorForm levels lift roots division
  let G := LinearMap.BilinForm.toMatrix d.basis B
  have det : IsUnit Gᵀ.det :=
    Matrix.isUnit_det_transpose G (d.tateCommutator_isUnit_det levels lift roots division radical)
  intro φ
  let a := (Gᵀ)⁻¹ *ᵥ fun i => φ (d.basis i)
  refine ⟨∑ i, a i • d.basis i, d.basis.ext fun j => ?_⟩
  change B (∑ i, a i • d.basis i) (d.basis j) = φ (d.basis j)
  rw [← gram_mulVec]
  change (Gᵀ *ᵥ ((Gᵀ)⁻¹ *ᵥ fun i => φ (d.basis i))) j = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ det, Matrix.one_mulVec]

/-- Feed the geometric commutator form into the polarized Frobenius construction. -/
def FirstLevel.frobeniusDeckOfTranslationCommutators (d : FirstLevel A p)
    (radical : ∀ x : torsionPoints A (p ^ 1),
      (∀ y, (levels 1).root (lift 1) x y = 1) → x = 0)
    (descent : ∀ n (g : Galois) (x y : torsionPoints A (p ^ n)),
      ((levels n).root (lift n) (torsionAction g x) (torsionAction g y)).val =
        Units.map g.toRingEquiv.toMonoidHom ((levels n).root (lift n) x y).val)
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v : Away F p bad) :=
  d.frobeniusDeckOfPerfectForm A (tateCommutatorForm levels lift roots division)
    (tateCommutatorForm_alternating levels lift roots division)
    (d.tateCommutator_perfect levels lift roots division radical) bad v
    (tateCommutatorForm_equivariant levels lift roots division descent)

end Tate

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

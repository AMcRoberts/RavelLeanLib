/- Ravel Project
Abelian-surface modularity (Faltings-free) built directly on top of
`Foundations.Logic.Survival.finite_compatibilist_survival`.

1. `orbitTower_survival`: applies `finite_compatibilist_survival` directly to the
   finite-level Galois orbit tower `(Surface.Stage A x, Surface.down A x)`, showing
   `stableImage = Set.univ`, full survival of every finite snapshot, finite-horizon
   determinacy, and global Galois realization via `Surface.realize_orbit`.
2. `FaltingsFreeUniformFrames` / `faltingsFree_to_uniformFrames`: unifies the three
   Faltings-free Stage 1 routes (`finite_retract_targets` via `IntegralDirectFactorFiniteness`,
   two non-`p` good places `v₁, v₂`, and one non-`p` good place plus a rank-one inertia
   witness) to `Surface.uniformFrames A torsion.basis`.
3. `automorphic_modularity_on_finite_survival`: combines finite-compatibilist survival
   on the orbit tower, cofinal Frobenius kernel returns (`Surface.cofinal_return`),
   Faltings-free Stage 1 (`uniformFrames`), and Stage 2 cuspidal automorphic occurrence
   (`automorphic_abelian_surface_of_uniformFrames`) in a single theorem. -/
import Foundations.Logic.FiniteSurvival
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AutomorphicAbelianSurface
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitGrowth
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalNormalizer

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteSurvivalModularity
open Foundations.Logic.Survival
open Foundations.NumberTheory.AbelianSurfaces.Scalar
open Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open AlgebraicGeometry CategoryTheory MeasureTheory Matrix
open scoped CategoryTheory.MonObj Classical
noncomputable section

/-- **Finite Compatibilist Survival on `Surface.OrbitTower`**:
For ANY proper geometrically integral group scheme `A` over `ℚ`, ANY prime `p`, and ANY
finite tuple of integral Tate threads `x : I → Surface.Integral A p`, the finite-level
orbit tower `(Surface.Stage A x, Surface.down A x)` obeys `finite_compatibilist_survival`:
- Every finite snapshot survives (`stableImage = Set.univ`);
- Every finite-horizon game is determined and no finite-horizon observation separates
  threads agreeing up to that horizon;
- Every thread `b : Thread (Surface.down A x)` is realized by an actual global Galois
  element `g : Surface.Galois`. -/
theorem orbitTower_survival (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} {I : Type} [Finite I]
    (x : I → Surface.Integral A p) :
    Nonempty (Thread (Surface.down A x)) ∧
    (∀ n, stableImage (Surface.down A x) n = Set.univ) ∧
    (∀ n (y : Surface.Stage A x n), ∃ b : Thread (Surface.down A x), b.val n = y) ∧
    (∀ (N : ℕ) (Pay : Set Baire),
      (∀ σ τ σ' τ' : Strategy,
        (∀ i : Fin N, play σ τ i = play σ' τ' i) →
        (play σ τ ∈ Pay ↔ play σ' τ' ∈ Pay)) → Determined Pay) ∧
    (∀ b : Thread (Surface.down A x), ∃ g : Surface.Galois,
      ∀ n, Surface.snapshot A x n g = (b.val n).val) := by
  have _ : ∀ n, Nonempty (Surface.Stage A x n) := fun n => ⟨⟨_, (1 : Surface.Galois), rfl⟩⟩
  have hsurv := finite_compatibilist_survival.{0, 0} (Surface.down A x)
  have hproj_surj : ∀ {n m : ℕ} (h : n ≤ m),
      Function.Surjective (Foundations.Logic.Survival.project (Surface.down A x) h) := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      intro y
      refine ⟨y, ?_⟩
      unfold Foundations.Logic.Survival.project
      rw [show (CategoryTheory.homOfLE (le_refl n)).op =
          CategoryTheory.CategoryStruct.id (Opposite.op n) from Subsingleton.elim _ _,
        (diagram (Surface.down A x)).map_id]
      rfl
    | succ m h ih =>
      intro y
      obtain ⟨z, rfl⟩ := ih y
      obtain ⟨w, rfl⟩ := Surface.onto_down A x m z
      refine ⟨w, ?_⟩
      rw [project_comp (Surface.down A x) h (Nat.le_succ m), project_next]
  have hstab : ∀ n, stableImage (Surface.down A x) n = Set.univ := by
    intro n
    ext y
    simp only [Set.mem_univ, iff_true, stableImage, Set.mem_range]
    intro j
    exact hproj_surj (Nat.le_add_right n j) y
  obtain ⟨b0, hb0⟩ := hsurv.1
  refine ⟨⟨⟨b0, hb0⟩⟩, hstab, fun n y => (hsurv.2.1 n y).mpr (by rw [hstab]; trivial),
    hsurv.2.2.2.1, fun b => Surface.realize_orbit A x b.val b.property⟩

/-- **Unified Faltings-free Stage 1 condition** for `Surface.uniformFrames A torsion.basis`:
1. Finitely many monoid retract targets whose endomorphism monoids are full-rank `ℤ`-orders
   in rational matrix algebras (`IntegralDirectFactorFiniteness`, skipping Faltings);
2. Two good non-`p` places `v₁, v₂` generating disjoint irreducible `ℚ_p`-subalgebras;
3. One good non-`p` place `v` plus a rank-one matrix in `deepAlgebra`. -/
def FaltingsFreeUniformFrames (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F)) : Prop :=
  (Surface.scalarEndomorphisms A ∧
    ∃ (Zt : ℕ → Surface.FieldVariety (Surface.principalField A torsion.basis))
      (_ : ∀ n, MonObj (Zt n)) (I : Type) (_ : Finite I) (zc : ℕ → I),
      (∀ m n, zc m = zc n → ∃ f : Zt m ≅ Zt n, IsMonHom f.hom) ∧
      ∃ (inc : ∀ n, Surface.principalModel A torsion n ⟶ Zt n)
        (proj : ∀ n, Zt n ⟶ Surface.principalModel A torsion n)
        (_ : ∀ n, IsMonHom (inc n)) (_ : ∀ n, IsMonHom (proj n)),
        (∀ n, inc n ≫ proj n = CategoryStruct.id _) ∧
        ∃ (k : ℕ → ℕ) (Rk : ∀ n, Subring (Matrix (Fin (k n)) (Fin (k n)) ℚ)),
          (∀ n, Surface.IsMatrixOrder (Rk n)) ∧
          Nonempty (∀ n, Surface.monHomEnd (Zt n) ≃* Rk n)) ∨
  (∃ (v₁ v₂ : Surface.Away F p bad),
    Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₁) ^
      (Surface.principalFrame A torsion.basis).index.factorial).charpoly ∧
    Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₂) ^
      (Surface.principalFrame A torsion.basis).index.factorial).charpoly ∧
    let F₁ := (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₁) ^
      (Surface.principalFrame A torsion.basis).index.factorial
    let F₂ := (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v₂) ^
      (Surface.principalFrame A torsion.basis).index.factorial
    ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
      Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) ∨
  (∃ (v : Surface.Away F p bad) (r : ℕ),
    Surface.placesFrob F p bad v ^ r ∈ Surface.principalFrame A torsion.basis ∧
    Irreducible ((Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v) ^ r).charpoly ∧
    ∃ (w₁ φ₁ : Index → ℚ_[p]),
      Matrix.vecMulVec w₁ φ₁ ∈ Surface.deepAlgebra
        (Surface.integralDual torsion.basis (Surface.action A))
        (Surface.principalFrame A torsion.basis) ∧
      w₁ ≠ 0 ∧ φ₁ ≠ 0)

theorem faltingsFree_to_uniformFrames (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F))
    (hf : FaltingsFreeUniformFrames A torsion bad) :
    Surface.uniformFrames A torsion.basis := by
  rcases hf with ⟨sc, Zt, _, I, _, zc, hzc, inc, proj, _, _, hret, k, Rk, hR, ⟨Φ⟩⟩ |
      ⟨v₁, v₂, irr₁, irr₂, hdisj⟩ | ⟨v, r, hr, irr, w₁, φ₁, hN, hw₁, hφ₁⟩
  · exact (Surface.uniformFrames_of_finite_retract_targets A torsion sc Zt zc hzc
      inc proj hret k Rk hR Φ).1
  · exact (Surface.carrier_rank_zero_of_nonP_places A torsion torsion.basis bad
      v₁ v₂ irr₁ irr₂ hdisj).2.1
  · exact (Surface.carrier_rank_zero_of_nonP_place_and_rank_one A torsion torsion.basis bad
      v r hr irr hN hw₁ hφ₁).2.1

set_option maxHeartbeats 2000000 in
/-- **Faltings-Free Abelian-Surface Modularity on Top of `finite_compatibilist_survival`**:
Combines:
1. `finite_compatibilist_survival` on `Surface.OrbitTower` (`Surface.down A torsion.basis`);
2. Cofinal finite-level Frobenius kernel returns (`Surface.cofinal_return`) at any good place;
3. Faltings-free Stage 1 (`uniformFrames`, absolute irreducibility on every finite-index
   subgroup, and all frame comparisons);
4. Stage 2 cuspidal automorphic realization (`cuspidal_spectrum`: nonzero cuspidal eigenform
   `f : analyticSections level`, exact `Radial.system` Hecke eigenvalues, irreducible unitary
   subrepresentation `cyclic (regular m (Global F)) z ≤ periodKernel`, and vanishing constant
   terms `constantTerm = 0`). -/
theorem automorphic_modularity_on_finite_survival
    {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (e : L → Matrix Z Q ℂ) (level : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)
    (normalizer : Global F →* ℂ) (w : Ambient F → Q → ℂ)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ p, MeasurableSpace (Orbit F p)]
    [∀ p, BorelSpace (Orbit F p)] [∀ p, CompactSpace (Orbit F p)]
    (measureU : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (measureU p)]
    {R K T V W : Type} [CommRing R] [Field K]
    [Fintype T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq Q] [Fintype Z]
    {v₀ : NumberField.InfinitePlace F} (realPlace : v₀.IsReal) [IsDomain R] [IsNoetherianRing R]
    (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (hf : FaltingsFreeUniformFrames A torsion bad)
    (polarized : ∀ _v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) _v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) _v =
      (Surface.placesNorm F p bad _v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    (π : R →+* ℂ) (onto : Function.Surjective π)
    (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (points : ∀ r : R, r ≠ 0 → ∃ φ : R →+* K, φ r ≠ 0 ∧ Nonempty (Reading φ a s h o))
    (arrows : ∀ n, Nonempty (Arrows π n a s h o e))
    (covers : ∀ r, Defect level u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤)
    (N : (Surface.Away F p bad × Fin 3) → Matrix Q Q ℂ) (height : Q → ℕ)
    (lower : ∀ t i j, N t i j ≠ 0 → height i < height j)
    (stab : ∀ t l z, e l z ᵥ* N t ∈ Submodule.span ℂ (faceRows e))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (localEq : ∀ i z b, (∑ j, u z (b * (sheetRep level t i j).val * t i)) -
      (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
        (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) i • u z b -
      u z b ᵥ* N i ∈ Submodule.span ℂ (faceRows e))
    (op : IsOpen (level : Set (FinitePart F))) (cont : Continuous normalizer)
    (triv : ∀ k : level, normalizer (1, k.val) = 1)
    (lift : ∀ g : Global F, w (QuotientGroup.mk g⁻¹) - (normalizer g)⁻¹ • u (point g.1) g.2 ∈
      Submodule.span ℂ (faceRows e))
    (integral : ∀ i, MemLp (fun x => w x i) 2 m)
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t)
      (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
        (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)] :
    -- (1) Finite compatibilist survival on the Galois orbit tower:
    (Nonempty (Thread (Surface.down A torsion.basis)) ∧
      (∀ n, stableImage (Surface.down A torsion.basis) n = Set.univ) ∧
      (∀ (N : ℕ) (Pay : Set Baire),
        (∀ σ τ σ' τ' : Strategy,
          (∀ i : Fin N, play σ τ i = play σ' τ' i) →
          (play σ τ ∈ Pay ↔ play σ' τ' ∈ Pay)) → Determined Pay) ∧
      (∀ b : Thread (Surface.down A torsion.basis), ∃ g : Surface.Galois,
        ∀ n, Surface.snapshot A torsion.basis n g = (b.val n).val)) ∧
    -- (2) Cofinal finite-level Frobenius kernel returns at every good place:
    (∀ (v : Surface.Away F p bad) (M : ℕ),
      ∃ n ≥ M, ∃ y : Surface.Stage A torsion.basis (n + 1) → ℂ, y ≠ 0 ∧
        (Surface.projOp A torsion.basis n ℚ).map (algebraMap ℚ ℂ) *ᵥ y = 0) ∧
    -- (3) Faltings-free Stage 1 + Stage 2 cuspidal automorphic realization:
    ((∀ J : Subgroup Surface.Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
        Representation.IsIrreducible (Spin.underlying ((Spin.extend
          (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
      Surface.allComparisons A torsion.basis ∧
      let P := Surface.spinFactor A torsion.basis bad
      let W₀ := Radial.system P
      W₀ 0 = 1 ∧
      (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1 : ℂ) ^ r * (P v).coeff (4 - r)) • W₀) ∧
      (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
      (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
      ∃ (f : analyticSections level) (y : closedColumns e),
        adelic level f.val ≠ 0 ∧ f.val.val = assembled u y.val ∧
        (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
        (∃ J, realizes level f.val J) ∧
        (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
            (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
          irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
          cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
        ∀ r g, constantTerm measureU (closedFunction e w y) r g = 0) := by
  have horb := orbitTower_survival A torsion.basis
  have huf := faltingsFree_to_uniformFrames A torsion bad hf
  have haut := automorphic_abelian_surface_of_uniformFrames e level u normalizer w m measureU
    realPlace A torsion huf bad polarized π onto a s h o points arrows covers analytic
    separate N height lower stab t localEq op cont triv lift integral
  refine ⟨⟨horb.1, horb.2.1, horb.2.2.2.1, horb.2.2.2.2⟩, fun v M => ?_, haut⟩
  obtain ⟨n, hn, y, hy, hker⟩ := Surface.cofinal_return A torsion bad v (polarized v)
    (R := ℚ) (E := ℚ) (RingHom.id ℚ) Function.surjective_id M
  refine ⟨n, hn, fun j => (y j : ℂ), ?_, ?_⟩
  · intro hz
    apply hy
    funext j
    simpa using congrFun hz j
  · ext k
    have hk := congrFun hker k
    have : ((Surface.projOp A torsion.basis n ℚ).map (algebraMap ℚ ℂ) *ᵥ
        fun j => (y j : ℂ)) k = (((Surface.projOp A torsion.basis n ℚ).map (RingHom.id ℚ) *ᵥ y) k : ℂ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [this, hk]
    simp

#print axioms orbitTower_survival
#print axioms faltingsFree_to_uniformFrames
#print axioms automorphic_modularity_on_finite_survival

/-! ## Finite-Side Modularity via `finite_compatibilist_survival`
Replaces the entire Taylor-diagram / nilpotent-height / primary-space / lift scaffolding of
`CuspidalSurface` with a direct finite-level congruence survival system on
`Fin d → ZMod (p ^ (n + 1))`. -/

section FiniteSideModularity

open NumberField Filter Topology

/-- Every number field has countably many maximal ideals (`Surface.Place F`). -/
theorem place_countable (F : Type) [Field F] [NumberField F] :
    Countable (Surface.Place F) := by
  have hO : Countable (𝓞 F) := by
    let b := NumberField.RingOfIntegers.basis F
    exact Function.Injective.countable b.repr.injective
  have hId : Countable (Ideal (𝓞 F)) := by
    have hfg : ∀ I : Ideal (𝓞 F), ∃ s : Finset (𝓞 F), Ideal.span (s : Set (𝓞 F)) = I :=
      fun I => IsNoetherian.noetherian I
    choose s hs using hfg
    refine Function.Injective.countable (f := s) fun I J hij => ?_
    rw [← hs I, ← hs J, hij]
  exact Subtype.countable

/-- Canonical surjective enumeration of `Option (Surface.Away F p bad × Fin 3)` (works whether
or not `Away F p bad` is nonempty, with no extra nonemptiness assumption). -/
def awayEnum (F : Type) [Field F] [NumberField F] (p : ℕ) (bad : Finset (Surface.Place F)) :
    ℕ → Option (Surface.Away F p bad × Fin 3) :=
  have _ : Countable (Surface.Place F) := place_countable F
  Classical.choose (exists_surjective_nat (Option (Surface.Away F p bad × Fin 3)))

theorem awayEnum_surjective (F : Type) [Field F] [NumberField F] (p : ℕ)
    (bad : Finset (Surface.Place F)) :
    Function.Surjective (awayEnum F p bad) := by
  have _ : Countable (Surface.Place F) := place_countable F
  exact Classical.choose_spec (exists_surjective_nat
    (Option (Surface.Away F p bad × Fin 3)))

/-- `ℤ_[p]`-integral inverse of the residue cardinality `placesNorm F p bad v` at every good
place `v : Away F p bad` (supplied directly by `Surface.cyclotomic_value`, no division). -/
def normInvInt (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (bad : Finset (Surface.Place F)) (v : Surface.Away F p bad) : ℤ_[p] :=
  (cyclotomicCharacter Surface.Closure p (Surface.chosenFrob F v.val).toRingEquiv).val

theorem normInvInt_mul (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (bad : Finset (Surface.Place F)) (v : Surface.Away F p bad) :
    normInvInt F p bad v * (Surface.placesNorm F p bad v : ℤ_[p]) = 1 :=
  Surface.cyclotomic_value F p v.val v.property.1

theorem algebraMap_normInvInt (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (bad : Finset (Surface.Place F)) (v : Surface.Away F p bad) :
    algebraMap ℤ_[p] ℚ_[p] (normInvInt F p bad v) = (Surface.placesNorm F p bad v : ℚ_[p])⁻¹ := by
  have h1 := congrArg (algebraMap ℤ_[p] ℚ_[p]) (normInvInt_mul F p bad v)
  rw [map_mul, map_natCast, map_one] at h1
  have hne : (Surface.placesNorm F p bad v : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Surface.positive F p bad v).ne'
  exact mul_right_cancel₀ hne (h1.trans (inv_mul_cancel₀ hne).symm)

/-- The three spherical Hecke eigenvalues of `A` at every good place `v : Away F p bad`,
constructed purely inside `ℤ_[p]` (zero denominators, exact integral representatives). -/
def integralReading (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (b : Module.Basis Index ℤ_[p] (Surface.Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F))
    (i : Surface.Away F p bad × Fin 3) : ℤ_[p] :=
  let M : Four ℤ_[p] := Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad i.1)
  let q : ℤ_[p] := (Surface.placesNorm F p bad i.1 : ℤ_[p])
  let qi : ℤ_[p] := normInvInt F p bad i.1
  ![qi ^ 2, M.trace, (M.charpoly.coeff 2 - (q ^ 3 + q) * qi ^ 2) * qi] i.2

/-- Exact agreement between the `ℤ_[p]`-integral spherical readings `integralReading` and
the complex readings `Surface.readings` under `Surface.coefficientEmbedding p`. -/
theorem integralReading_eq_readings (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (b : Module.Basis Index ℤ_[p] (Surface.Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F))
    (i : Surface.Away F p bad × Fin 3) :
    Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p] (integralReading A b bad i)) =
      Surface.readings A b (Surface.placesFrob F p bad) (Surface.placesNorm F p bad)
        (Surface.coefficientEmbedding p) i := by
  rcases i with ⟨v, r⟩
  have hmat : Surface.localMatrix A b (Surface.placesFrob F p bad) v =
      (Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad v)).map
        (algebraMap ℤ_[p] ℚ_[p]) :=
    (Surface.scalar_extension b (Surface.action A) (Surface.placesFrob F p bad v)).symm
  have htr : algebraMap ℤ_[p] ℚ_[p]
      (Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad v)).trace =
      (Surface.localMatrix A b (Surface.placesFrob F p bad) v).trace := by
    rw [hmat, ← AddMonoidHom.map_trace]
  have hcp : algebraMap ℤ_[p] ℚ_[p]
      ((Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad v)).charpoly.coeff 2) =
      (Surface.localMatrix A b (Surface.placesFrob F p bad) v).charpoly.coeff 2 := by
    rw [hmat, Matrix.charpoly_map, Polynomial.coeff_map]
  have hqi := algebraMap_normInvInt F p bad v
  fin_cases r
  · change Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p] (normInvInt F p bad v ^ 2)) =
      Surface.coefficientEmbedding p (((Surface.placesNorm F p bad v : ℚ_[p]) ^ 2)⁻¹)
    rw [map_pow, hqi, inv_pow]
  · change Surface.coefficientEmbedding p
      (algebraMap ℤ_[p] ℚ_[p]
        (Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad v)).trace) =
      Surface.coefficientEmbedding p (Surface.localMatrix A b (Surface.placesFrob F p bad) v).trace
    rw [htr]
  · change Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p]
      (((Surface.integralDual b (Surface.action A) (Surface.placesFrob F p bad v)).charpoly.coeff 2 -
        ((Surface.placesNorm F p bad v : ℤ_[p]) ^ 3 + (Surface.placesNorm F p bad v : ℤ_[p])) *
          normInvInt F p bad v ^ 2) * normInvInt F p bad v)) =
      Surface.coefficientEmbedding p
        (((Surface.localMatrix A b (Surface.placesFrob F p bad) v).charpoly.coeff 2 -
          ((Surface.placesNorm F p bad v : ℚ_[p]) ^ 3 + (Surface.placesNorm F p bad v : ℚ_[p])) *
            ((Surface.placesNorm F p bad v : ℚ_[p]) ^ 2)⁻¹) /
          (Surface.placesNorm F p bad v : ℚ_[p]))
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, hcp, hqi, inv_pow, div_eq_mul_inv]

/-- Any coherent inverse-limit sequence `a : ∀ n, ZMod (p ^ (n + 1))` lifts to a `p`-adic
integer `z : ℤ_[p]` with `∀ n, PadicInt.toZModPow (n + 1) z = a n`. -/
theorem padicInt_of_thread {p : ℕ} [Fact p.Prime]
    (a : ∀ n : ℕ, ZMod (p ^ (n + 1)))
    (hcoh : ∀ n : ℕ,
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + 1))) (ZMod (p ^ (n + 1))) (a (n + 1)) = a n) :
    ∃ z : ℤ_[p], ∀ n : ℕ, PadicInt.toZModPow (n + 1) z = a n := by
  let c : ℕ → ℤ_[p] := fun n => ((a n).val : ℤ_[p])
  have hcast : ∀ {n m : ℕ} (h : n ≤ m),
      ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right h 1)) (ZMod (p ^ (n + 1))) (a m) = a n := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      simp
    | succ m h ih =>
      have hcomp : ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right (Nat.le_succ_of_le h) 1))
          (ZMod (p ^ (n + 1))) (a (m + 1)) =
        ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right h 1)) (ZMod (p ^ (n + 1)))
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1))) (a (m + 1))) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcomp, hcoh m, ih]
  have hred : ∀ {n m : ℕ}, n ≤ m → PadicInt.toZModPow (n + 1) (c m) = a n := by
    intro n m h
    have h1 : PadicInt.toZModPow (n + 1) (c m) = ((a m).val : ZMod (p ^ (n + 1))) :=
      map_natCast (PadicInt.toZModPow (n + 1)) (a m).val
    have h2 : ((a m).val : ZMod (p ^ (n + 1))) =
        ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right h 1)) (ZMod (p ^ (n + 1))) (a m) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [h1, h2, hcast h]
  have hnorm : ∀ {n m : ℕ}, n ≤ m → ‖c m - c n‖ ≤ (p : ℝ) ^ (-(↑(n + 1) : ℤ)) := by
    intro n m h
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, hred h, hred le_rfl, sub_self]
  have hcau : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have htend : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hp1)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm k hk => ?_⟩
    wlog hkm : k ≤ m generalizing m k
    · rw [dist_comm]
      exact this k hk m hm (le_of_not_ge hkm)
    rw [dist_eq_norm]
    have hpow (r : ℕ) : (p : ℝ) ^ (-(↑(r + 1) : ℤ)) = ((p : ℝ)⁻¹) ^ (r + 1) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    have hle := (hnorm hkm).trans (show (p : ℝ) ^ (-(↑(k + 1) : ℤ)) ≤ (p : ℝ) ^ (-(↑(N + 1) : ℤ)) by
      rw [hpow k, hpow N]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr (by positivity))
        (inv_le_one_of_one_le₀ hp1.le) (by omega))
    have hlt : (p : ℝ) ^ (-(↑(N + 1) : ℤ)) < ε := by
      rw [hpow N]
      exact hN N le_rfl
    exact hle.trans_lt hlt
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, fun n => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(↑(n + 1) : ℤ)) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz _ hpos
  let m := max N n
  have hm1 : dist (c m) z < (p : ℝ) ^ (-(↑(n + 1) : ℤ)) := hN m (le_max_left _ _)
  have hm2 : n ≤ m := le_max_right _ _
  have hmem : c m - z ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hm1.le
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, hred hm2] at hmem
  exact hmem.symm

/-- **Finite level-`n` congruence Hecke eigenform space** in `J → ZMod (p ^ (n + 1))`
(arbitrary finite index type `J`, no fixed rank): primitive modulo `p` (nonzero mod `p`),
matching the first `n` enumerated good places modulo `p ^ (n + 1)`. Every level is literally
a finite set. -/
def FiniteHeckeLevel {p : ℕ} [Fact p.Prime] {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ_[p]) (val : Ω → ℤ_[p])
    (enum : ℕ → Option Ω) (n : ℕ) : Type :=
  { x : J → ZMod (p ^ (n + 1)) //
      (∃ j, ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) (x j) ≠ 0) ∧
      ∀ m < n, ∀ i, enum m = some i →
        (H i).map (PadicInt.toZModPow (n + 1)) *ᵥ x =
          PadicInt.toZModPow (n + 1) (val i) • x }

instance finiteHeckeLevel_finite {p : ℕ} [Fact p.Prime] {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ_[p]) (val : Ω → ℤ_[p])
    (enum : ℕ → Option Ω) (n : ℕ) :
    Finite (FiniteHeckeLevel H val enum n) := by
  have _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold FiniteHeckeLevel
  infer_instance

/-- One-step reduction map `FiniteHeckeLevel (n + 1) → FiniteHeckeLevel n` mod `p ^ (n + 1)`. -/
def stepFiniteHecke {p : ℕ} [Fact p.Prime] {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ_[p]) (val : Ω → ℤ_[p])
    (enum : ℕ → Option Ω) (n : ℕ) :
    FiniteHeckeLevel H val enum (n + 1) → FiniteHeckeLevel H val enum n := fun x =>
  let f : ZMod (p ^ (n + 2)) →+* ZMod (p ^ (n + 1)) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + 1))) (ZMod (p ^ (n + 1)))
  ⟨fun j => f (x.val j), by
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj⟩ := x.property.1
      refine ⟨j, ?_⟩
      have hcomp : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) (f (x.val j)) =
          ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero (n + 1))) (ZMod p) (x.val j) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcomp]
      exact hj
    · intro m hm i hi
      have heq := x.property.2 m (Nat.lt_succ_of_lt hm) i hi
      have hf_toZMod : ∀ z : ℤ_[p],
          f (PadicInt.toZModPow (n + 2) z) = PadicInt.toZModPow (n + 1) z := fun z => by
        rw [ZMod.castHom_apply]
        exact PadicInt.cast_toZModPow (n + 1) (n + 2) (Nat.le_succ (n + 1)) z
      ext j
      have hj := congrArg f (congrFun heq j)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Matrix.map_apply, hf_toZMod] at hj ⊢
      exact hj⟩

/-- **Exact Finite-Side Survival Characterization of Simultaneous Characteristic-Zero Hecke
Eigenforms (`finite_compatibilist_survival`)**:
For ANY finite index type `J` (no fixed rank), ANY prime `p`, ANY family of `ℤ_[p]`-integral
Hecke matrices `H : Ω → Matrix J J ℤ_[p]`, ANY target eigenvalues `val : Ω → ℤ_[p]`, and ANY
surjective enumeration `enum : ℕ → Option Ω`:
1. A primitive characteristic-zero `ℤ_[p]`-eigenvector `v : J → ℤ_[p]` matching ALL
   infinitely many places `i : Ω` simultaneously EXISTS **IF AND ONLY IF** every finite level
   `FiniteHeckeLevel H val enum n` is nonempty (pure finite-precision congruence at finitely
   many places!);
2. Equivalently, `Nonempty (Thread (stepFiniteHecke H val enum))`, with every finite-horizon
   game determined and every carrier surviving iff it lies in `stableImage`. -/
theorem finite_hecke_survival_iff {p : ℕ} [Fact p.Prime] {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ_[p]) (val : Ω → ℤ_[p])
    (enum : ℕ → Option Ω) (hsurj : Function.Surjective enum) :
    (∀ n : ℕ, Nonempty (FiniteHeckeLevel H val enum n)) ↔
    (∃ v : J → ℤ_[p], (∃ j, PadicInt.toZModPow 1 (v j) ≠ 0) ∧
      ∀ i : Ω, H i *ᵥ v = val i • v) := by
  constructor
  · intro hne
    have _ : ∀ n, Nonempty (FiniteHeckeLevel H val enum n) := hne
    have hsurv := finite_compatibilist_survival.{0, 0} (stepFiniteHecke H val enum)
    obtain ⟨b, hb⟩ := hsurv.1
    have hcoh (j : J) (n : ℕ) :
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + 1))) (ZMod (p ^ (n + 1)))
          ((b (n + 1)).val j) = (b n).val j :=
      congrFun (congrArg Subtype.val (hb n)) j
    choose v hv using fun j => padicInt_of_thread (fun n => (b n).val j) (hcoh j)
    refine ⟨v, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := (b 0).property.1
      refine ⟨j, fun h0 => hj ?_⟩
      rw [← hv j 0, h0, map_zero]
    · intro i
      obtain ⟨m, hm⟩ := hsurj (some i)
      ext j
      apply PadicInt.ext_of_toZModPow.mp
      intro k
      set n := max (m + 1) k
      have hstep := congrFun ((b n).property.2 m (by omega) i hm) j
      have h1 : PadicInt.toZModPow (n + 1) ((H i *ᵥ v) j) =
          PadicInt.toZModPow (n + 1) ((val i • v) j) := by
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
          hv] at hstep ⊢
        simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
          smul_eq_mul] using hstep
      have hle : k ≤ n + 1 := by omega
      rw [← PadicInt.cast_toZModPow k (n + 1) hle, ← PadicInt.cast_toZModPow k (n + 1) hle, h1]
  · rintro ⟨v, ⟨j0, hj0⟩, heig⟩ n
    refine ⟨⟨fun j => PadicInt.toZModPow (n + 1) (v j), ?_, ?_⟩⟩
    · refine ⟨j0, fun hz => hj0 ?_⟩
      have h1 : ZMod.castHom (dvd_pow_self p (by decide : 1 ≠ 0)) (ZMod p)
          (PadicInt.toZModPow 1 (v j0)) = 0 := by
        have hcomp : ZMod.castHom (dvd_pow_self p (by decide : 1 ≠ 0)) (ZMod p)
            (PadicInt.toZModPow 1 (v j0)) =
            ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
              (PadicInt.toZModPow (n + 1) (v j0)) := by
          rw [← PadicInt.cast_toZModPow 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)),
            ← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le n)))
              (R := ZMod (p ^ 1)),
            ← RingHom.comp_apply, ZMod.castHom_comp]
        rw [hcomp, hz]
      have h2 : ZMod.castHom (show p ^ 1 ∣ p by simp) (ZMod (p ^ 1))
          (ZMod.castHom (dvd_pow_self p (by decide : 1 ≠ 0)) (ZMod p)
            (PadicInt.toZModPow 1 (v j0))) = PadicInt.toZModPow 1 (v j0) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_self, RingHom.id_apply]
      rw [← h2, h1, map_zero]
    · intro m _ i _
      ext j
      have hj := congrArg (PadicInt.toZModPow (n + 1)) (congrFun (heig i) j)
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Matrix.map_apply] using hj

/-! ### Adelic Multi-Prime Finite Survival (`ℤ̂ = lim← ZMod ((n + m)!)`, NO single-prime restriction) -/

/-- From ANY coherent profinite thread `a : ∀ n, ZMod ((n + m).factorial)` (`m ≥ 2`), extracts
simultaneously for **EVERY prime `p`** a `p`-adic integer `z_p : ℤ_[p]` matching `a` modulo
every prime power `p ^ k`! -/
theorem profiniteInt_of_thread {m : ℕ} (hm : 2 ≤ m)
    (a : ∀ n : ℕ, ZMod ((n + m).factorial))
    (hcoh : ∀ n : ℕ,
      ZMod.castHom (Nat.factorial_dvd_factorial (show n + m ≤ n + 1 + m by omega))
        (ZMod ((n + m).factorial)) (a (n + 1)) = a n) :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ z : ℤ_[p], ∀ (n k : ℕ) (hdvd : p ^ k ∣ (n + m).factorial),
        PadicInt.toZModPow k z = ZMod.castHom hdvd (ZMod (p ^ k)) (a n) := by
  intro p _
  have hcast : ∀ {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂),
      ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hle m))
        (ZMod ((n₁ + m).factorial)) (a n₂) = a n₁ := by
    intro n₁ n₂ hle
    induction n₂, hle using Nat.le_induction with
    | base => simp
    | succ n₂ hle ih =>
      have hcomp : ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (Nat.le_succ_of_le hle) m))
          (ZMod ((n₁ + m).factorial)) (a (n₂ + 1)) =
        ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hle m))
          (ZMod ((n₁ + m).factorial))
          (ZMod.castHom (Nat.factorial_dvd_factorial (show n₂ + m ≤ n₂ + 1 + m by omega))
            (ZMod ((n₂ + m).factorial)) (a (n₂ + 1))) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcomp, hcoh n₂, ih]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdvd_at (k : ℕ) : p ^ (k + 1) ∣ (p ^ (k + 1) + m).factorial :=
    Nat.dvd_factorial (pow_pos hp_pos _) (Nat.le_add_right _ _)
  let ap : ∀ k : ℕ, ZMod (p ^ (k + 1)) :=
    fun k => ZMod.castHom (hdvd_at k) (ZMod (p ^ (k + 1))) (a (p ^ (k + 1)))
  have hcohp : ∀ k : ℕ,
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))) (ap (k + 1)) = ap k := by
    intro k
    have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp_pos (Nat.le_succ _)
    have h1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))) (ap (k + 1)) =
        ZMod.castHom ((pow_dvd_pow p (Nat.le_succ (k + 1))).trans (hdvd_at (k + 1)))
          (ZMod (p ^ (k + 1))) (a (p ^ (k + 2))) := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    have h2 : ZMod.castHom ((pow_dvd_pow p (Nat.le_succ (k + 1))).trans (hdvd_at (k + 1)))
          (ZMod (p ^ (k + 1))) (a (p ^ (k + 2))) =
        ZMod.castHom (hdvd_at k) (ZMod (p ^ (k + 1)))
          (ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hle m))
            (ZMod ((p ^ (k + 1) + m).factorial)) (a (p ^ (k + 2)))) := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rw [h1, h2, hcast hle]
  obtain ⟨z, hz⟩ := padicInt_of_thread ap hcohp
  refine ⟨z, fun n k hdvd => ?_⟩
  let N := max n (p ^ (k + 1))
  have hle1 : n ≤ N := le_max_left _ _
  have hle2 : p ^ (k + 1) ≤ N := le_max_right _ _
  have hred : PadicInt.toZModPow k z =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (ap k) := by
    rw [← hz k, ZMod.castHom_apply]
    exact (PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k) z).symm
  rw [hred]
  have hlhs : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (ap k) =
      ZMod.castHom ((pow_dvd_pow p (Nat.le_succ k)).trans
        ((hdvd_at k).trans (Nat.factorial_dvd_factorial (Nat.add_le_add_right hle2 m))))
        (ZMod (p ^ k)) (a N) := by
    dsimp only [ap]
    rw [← hcast hle2]
    simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  have hrhs : ZMod.castHom hdvd (ZMod (p ^ k)) (a n) =
      ZMod.castHom (hdvd.trans (Nat.factorial_dvd_factorial (Nat.add_le_add_right hle1 m)))
        (ZMod (p ^ k)) (a N) := by
    rw [← hcast hle1, ← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hlhs, hrhs]

/-- **Adelic Multi-Prime Finite Congruence Hecke Level**:
No fixed rank (`[Fintype J]`) and no single prime (`m ≥ 2` arbitrary modulus, precision `(n + m)!`
covering ALL primes simultaneously as `n → ∞`). Every level is literally finite. -/
def AdelicHeckeLevel {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ) (val : Ω → ℤ)
    (enum : ℕ → Option Ω) (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : Type :=
  { x : J → ZMod ((n + m).factorial) //
      (∃ j, ZMod.castHom (Nat.dvd_factorial (by omega) (Nat.le_add_left m n)) (ZMod m) (x j) ≠ 0) ∧
      ∀ k < n, ∀ i, enum k = some i →
        (H i).map (Int.castRingHom (ZMod ((n + m).factorial))) *ᵥ x =
          (val i : ZMod ((n + m).factorial)) • x }

instance adelicHeckeLevel_finite {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ) (val : Ω → ℤ)
    (enum : ℕ → Option Ω) (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    Finite (AdelicHeckeLevel H val enum m hm n) := by
  have _ : NeZero ((n + m).factorial) := ⟨Nat.factorial_ne_zero _⟩
  unfold AdelicHeckeLevel
  infer_instance

/-- One-step adelic reduction `AdelicHeckeLevel (n + 1) → AdelicHeckeLevel n`
from `ZMod ((n + 1 + m)!)` to `ZMod ((n + m)!)`. -/
def stepAdelicHecke {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ) (val : Ω → ℤ)
    (enum : ℕ → Option Ω) (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    AdelicHeckeLevel H val enum m hm (n + 1) → AdelicHeckeLevel H val enum m hm n := fun x =>
  let f : ZMod ((n + 1 + m).factorial) →+* ZMod ((n + m).factorial) :=
    ZMod.castHom (Nat.factorial_dvd_factorial (by omega)) (ZMod ((n + m).factorial))
  ⟨fun j => f (x.val j), by
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj⟩ := x.property.1
      refine ⟨j, ?_⟩
      have hcomp : ZMod.castHom (Nat.dvd_factorial (by omega) (Nat.le_add_left m n)) (ZMod m)
            (f (x.val j)) =
          ZMod.castHom (Nat.dvd_factorial (by omega) (Nat.le_add_left m (n + 1))) (ZMod m)
            (x.val j) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcomp]
      exact hj
    · intro k hk i hi
      have heq := x.property.2 k (Nat.lt_succ_of_lt hk) i hi
      ext j
      have hj := congrArg f (congrFun heq j)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Matrix.map_apply, eq_intCast, map_intCast] at hj ⊢
      exact hj⟩

/-- **Adelic Multi-Prime Survival Theorem (`finite_compatibilist_survival` on `ℤ̂`)**:
For ANY finite index type `J` (no fixed rank), ANY integer modulus `m ≥ 2` (NOT restricted to a
single prime), ANY integer Hecke matrices `H : Ω → Matrix J J ℤ` and eigenvalues `val : Ω → ℤ`,
if every finite mod-`(n + m)!` congruence level `AdelicHeckeLevel H val enum m n hm` is nonempty,
then `finite_compatibilist_survival` produces a **global adelic `ℤ̂`-eigenvector**
`v : ∀ p [Fact p.Prime], J → ℤ_[p]` matching ALL infinitely many places `i : Ω` at EVERY prime `p`
simultaneously, AND there exists a prime `p ∣ m` and `j : J` with `v p j ≠ 0`! -/
theorem adelic_hecke_survival {J Ω : Type} [Fintype J]
    (H : Ω → Matrix J J ℤ) (val : Ω → ℤ)
    (enum : ℕ → Option Ω) (hsurj : Function.Surjective enum)
    {m : ℕ} (hm : 2 ≤ m)
    (hne : ∀ n : ℕ, Nonempty (AdelicHeckeLevel H val enum m hm n)) :
    ∃ (v : ∀ (p : ℕ) [Fact p.Prime], J → ℤ_[p]),
      (∀ (p : ℕ) [Fact p.Prime] (i : Ω),
        (H i).map (Int.castRingHom ℤ_[p]) *ᵥ v p = (val i : ℤ_[p]) • v p) ∧
      (∃ (p : ℕ) (_ : Fact p.Prime) (j : J), p ∣ m ∧ v p j ≠ 0) := by
  have _ : ∀ n, Nonempty (AdelicHeckeLevel H val enum m hm n) := hne
  have hsurv := finite_compatibilist_survival.{0, 0} (stepAdelicHecke H val enum m hm)
  obtain ⟨b, hb⟩ := hsurv.1
  have hcoh (j : J) (n : ℕ) :
      ZMod.castHom (Nat.factorial_dvd_factorial (show n + m ≤ n + 1 + m by omega))
        (ZMod ((n + m).factorial)) ((b (n + 1)).val j) = (b n).val j :=
    congrFun (congrArg Subtype.val (hb n)) j
  have hex (j : J) (p : ℕ) [Fact p.Prime] :=
    profiniteInt_of_thread hm (fun n => (b n).val j) (hcoh j) p
  let v : ∀ (p : ℕ) [Fact p.Prime], J → ℤ_[p] := fun p _ j => (hex j p).choose
  have hv : ∀ (p : ℕ) [Fact p.Prime] (j : J) (n k : ℕ) (hdvd : p ^ k ∣ (n + m).factorial),
      PadicInt.toZModPow k (v p j) = ZMod.castHom hdvd (ZMod (p ^ k)) ((b n).val j) :=
    fun p _ j => (hex j p).choose_spec
  refine ⟨v, ?_, ?_⟩
  · intro p _ i
    obtain ⟨idx, hidx⟩ := hsurj (some i)
    ext j
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    set n := max (idx + 1) (p ^ k)
    have hdvd : p ^ k ∣ (n + m).factorial :=
      Nat.dvd_factorial (pow_pos hp_pos _) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
    have hstep := congrFun ((b n).property.2 idx (by omega) i hidx) j
    have hf := congrArg (ZMod.castHom hdvd (ZMod (p ^ k))) hstep
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Matrix.map_apply, eq_intCast, map_intCast, ← hv p _ n k hdvd] at hf ⊢
    exact hf
  · obtain ⟨j0, hj0⟩ := (b 0).property.1
    by_contra hall
    push Not at hall
    have _ : NeZero ((0 + m).factorial) := ⟨Nat.factorial_ne_zero _⟩
    let y : ℕ := ((b 0).val j0).val
    have hcast_eq : ZMod.castHom (Nat.dvd_factorial (by omega) (Nat.le_add_left m 0)) (ZMod m)
        ((b 0).val j0) = (y : ZMod m) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hdvd_m : m ∣ y := by
      have hm0 : m ≠ 0 := by omega
      by_cases hy0 : y = 0
      · rw [hy0]; exact dvd_zero m
      rw [← Nat.factorization_le_iff_dvd hm0 hy0]
      intro p
      by_cases hp : p.Prime
      · by_cases hpm : p ∣ m
        · have : Fact p.Prime := ⟨hp⟩
          have hv0 : v p j0 = 0 := hall p ⟨hp⟩ j0 hpm
          set e := m.factorization p
          have hpe_m : p ^ e ∣ m := Nat.ordProj_dvd m p
          have hpe_fac : p ^ e ∣ (0 + m).factorial :=
            hpe_m.trans (Nat.dvd_factorial (by omega) (Nat.le_add_left m 0))
          have h0 : (y : ZMod (p ^ e)) = 0 := by
            have h1 := hv p j0 0 e hpe_fac
            rw [hv0, map_zero, ZMod.castHom_apply, ZMod.cast_eq_val] at h1
            exact h1.symm
          have hpe_y : p ^ e ∣ y := (ZMod.natCast_eq_zero_iff y (p ^ e)).mp h0
          exact (hp.pow_dvd_iff_le_factorization hy0).mp hpe_y
        · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime m hp]
        exact Nat.zero_le _
    apply hj0
    rw [hcast_eq, ZMod.natCast_eq_zero_iff]
    exact hdvd_m

set_option maxHeartbeats 2000000 in
/-- **Finite-Side Survival → Complete Cuspidal Automorphic Realization** (ZERO Taylor
diagrams, ZERO nilpotent heights, ZERO primary-space or lift scaffolding):
Given any finite linearly independent family `B : Fin d → analyticSections level` on which
`sectionHecke level (t i)` acts by `H i : Matrix (Fin d) (Fin d) ℤ_[p]` (with each `B j`
square-integrable under `normalizer`), **nonemptiness of the finite congruence levels
`FiniteHeckeLevel H (integralReading A torsion.basis bad) (awayEnum F p bad) n` for all `n`**
directly constructs:
- `W₀ = Radial.system (Surface.spinFactor A torsion.basis bad)` with all shift equations and
  `Surface.commonSpin`;
- a nonzero holomorphic weight-`(2, 2)` Siegel modular form `f : analyticSections level` with
  `adelic level f.val ≠ 0`, `∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val`,
  and simple algebraic constituent `realizes level f.val J`;
- automatic cuspidality (`constantTerm measureU φ r g = 0` via `analytic_cuspidal`);
- a nonzero irreducible unitary cuspidal subrepresentation in `L²(Ambient F, m)` inside
  `periodKernel` (`Cusp.occurs`). -/
theorem finite_survival_to_cuspidal_automorphic
    {F : Type} [Field F] [NumberField F] {v₀ : NumberField.InfinitePlace F}
    (realPlace : v₀.IsReal)
    (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v =
      (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    (level : Subgroup (FinitePart F)) (op : IsOpen (level : Set (FinitePart F)))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (normalizer : Global F →* ℂ) (cont : Continuous normalizer)
    (hrat : ∀ q_rat, normalizer (Betti.diagonal (archMap F) (finiteMap F) q_rat) = 1)
    (triv : ∀ k : level, normalizer (1, k.val) = 1)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ r, MeasurableSpace (Orbit F r)]
    [∀ r, BorelSpace (Orbit F r)] [∀ r, CompactSpace (Orbit F r)]
    (measureU : ∀ r, Measure (Orbit F r)) [∀ r, IsProbabilityMeasure (measureU r)]
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t)
      (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
        (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)]
    {J : Type} [Fintype J] (B : J → analyticSections level)
    (hind : LinearIndependent ℂ (fun j => (B j).val))
    (H : (Surface.Away F p bad × Fin 3) → Matrix J J ℤ_[p])
    (hhecke : ∀ i j, sectionHecke level (t i) (B j).val =
      ∑ k : J, (Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p] (H i k j))) • (B k).val)
    (hcen : ∀ j (z : Global F), z ∈ Subgroup.center (Global F) → ∀ g,
      adelic level (B j).val (z * g) = normalizer z * adelic level (B j).val g)
    (hint : ∀ j, MemLp (Discrete.normalized (rationalCenter F) (adelic level (B j).val) normalizer
      (fun _ h => Discrete.descends level (B j).val normalizer hrat (hcen j) h)) 2 m)
    -- Pure finite-side survival input: every finite congruence level mod `p^(n+1)` is nonempty!
    (hfin : ∀ n : ℕ, Nonempty (FiniteHeckeLevel H
      (integralReading A torsion.basis bad) (awayEnum F p bad) n)) :
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1 : ℂ) ^ r * (P v).coeff (4 - r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level)
      (law : ∀ l ∈ rationalCenter F, ∀ g, adelic level f.val (l * g) = normalizer l * adelic level f.val g),
      adelic level f.val ≠ 0 ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU
        (Discrete.normalized (rationalCenter F) (adelic level f.val) normalizer law) r g = 0 := by
  obtain ⟨v, ⟨j0, hj0⟩, heig⟩ :=
    (finite_hecke_survival_iff H (integralReading A torsion.basis bad)
      (awayEnum F p bad) (awayEnum_surjective F p bad)).mp hfin
  let emb : ℤ_[p] →+* ℂ := (Surface.coefficientEmbedding p).comp (algebraMap ℤ_[p] ℚ_[p])
  let coeff : J → ℂ := fun j => emb (v j)
  let f : analyticSections level := ∑ j : J, coeff j • B j
  have hf_val : f.val = ∑ j : J, coeff j • (B j).val := by
    change (∑ j : J, coeff j • B j).val = _
    simp
  have hcoeff_ne : coeff j0 ≠ 0 := by
    intro hz
    have hv0 : v j0 = 0 := by
      have h1 : algebraMap ℤ_[p] ℚ_[p] (v j0) = 0 :=
        (Surface.coefficientEmbedding p).injective (hz.trans (map_zero _).symm)
      exact IsFractionRing.injective ℤ_[p] ℚ_[p] (h1.trans (map_zero _).symm)
    rw [hv0, map_zero] at hj0
    exact hj0 rfl
  have hf_ne : f.val ≠ 0 := by
    intro h0
    rw [hf_val] at h0
    have hlin := (Fintype.linearIndependent_iff.mp hind) coeff h0 j0
    exact hcoeff_ne hlin
  have hadelic_ne : adelic level f.val ≠ 0 :=
    fun h => hf_ne (adelic_injective level (h.trans (map_zero _).symm))
  have hf_eig : ∀ i, sectionHecke level (t i) f.val =
      Surface.readings A torsion.basis (Surface.placesFrob F p bad)
        (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p) i • f.val := by
    intro i
    have hread : emb (integralReading A torsion.basis bad i) =
        Surface.readings A torsion.basis (Surface.placesFrob F p bad)
          (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p) i :=
      integralReading_eq_readings A torsion.basis bad i
    calc sectionHecke level (t i) f.val
        = ∑ j : J, coeff j • ∑ k : J, emb (H i k j) • (B k).val := by
            rw [hf_val, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, hhecke]
            rfl
      _ = ∑ j : J, ∑ k : J, (coeff j * emb (H i k j)) • (B k).val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      _ = ∑ k : J, ∑ j : J, (coeff j * emb (H i k j)) • (B k).val := Finset.sum_comm
      _ = ∑ k : J, (∑ j : J, coeff j * emb (H i k j)) • (B k).val := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_smul.symm
      _ = ∑ k : J, (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
            (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p) i * coeff k) • (B k).val := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            have hk := congrArg emb (congrFun (heig i) k)
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hk
            rw [← hread, ← hk]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = Surface.readings A torsion.basis (Surface.placesFrob F p bad)
            (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p) i • f.val := by
            rw [hf_val, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm
  have hf_cen : ∀ z ∈ Subgroup.center (Global F), ∀ g,
      adelic level f.val (z * g) = normalizer z * adelic level f.val g := by
    intro z hz g
    rw [hf_val, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcen j z hz g]
    ring
  let law : ∀ l ∈ rationalCenter F, ∀ g,
      adelic level f.val (l * g) = normalizer l * adelic level f.val g :=
    fun _ h => Discrete.descends level f.val normalizer hrat hf_cen h
  let φ : Ambient F → ℂ := Discrete.normalized (rationalCenter F) (adelic level f.val) normalizer law
  have hφ_eq : φ = fun x => ∑ j : J, (coeff j • Discrete.normalized (rationalCenter F)
      (adelic level (B j).val) normalizer
      (fun _ h => Discrete.descends level (B j).val normalizer hrat (hcen j) h)) x := by
    funext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      simp only [φ, Discrete.normalized, Quotient.liftOn'_mk'', hf_val, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hφ_mem : MemLp φ 2 m := by
    rw [hφ_eq]
    exact memLp_finsetSum Finset.univ fun j _ => (hint j).const_smul (coeff j)
  have hφ_lift : ∀ z : Global F, φ (QuotientGroup.mk z) = adelic level f.val z⁻¹ / normalizer z⁻¹ :=
    fun _ => rfl
  have hcusp : ∀ r g, constantTerm measureU φ r g = 0 := fun r g =>
    analytic_cuspidal realPlace m measureU r f op φ hφ_mem normalizer cont hφ_lift g
  have hocc := Cusp.occurs level t (sheetCount level t) (sheetRep level t)
    (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
      (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p))
    normalizer m measureU op f hadelic_ne cont hrat hf_cen triv
    (sheet_full level t) hf_eig hφ_mem hcusp
  dsimp only
  rw [Surface.readings_recovered]
  refine ⟨Radial.system_unit _, Surface.spectrum_spin A torsion.basis bad,
    Surface.spectrum_complex A torsion.basis bad,
    Surface.simultaneous_spin F A torsion bad polarized,
    f, law, hadelic_ne, hf_eig, section_constituent level f.val hf_ne, ?_, hcusp⟩
  obtain ⟨z, hz, hzne, hsub, hirr⟩ := hocc
  exact ⟨z, hz, hzne, hirr, hsub⟩

set_option maxHeartbeats 2000000 in
/-- **Complete Faltings-Free Abelian-Surface Modularity from the Finite Side**:
Combines:
1. `finite_compatibilist_survival` on the Galois orbit tower `Surface.down A torsion.basis`;
2. Cofinal finite-level Frobenius kernel returns (`Surface.cofinal_return`);
3. Faltings-free Stage 1 (`FaltingsFreeUniformFrames` ⇒ `uniformFrames`, absolute irreducibility
   on every finite-index subgroup, all frame comparisons);
4. Stage 2 cuspidal automorphic realization directly from finite-level mod-`p^(n+1)` congruence
   survival (`∀ n, Nonempty (FiniteHeckeLevel ... n)`) via `finite_compatibilist_survival`,
   with ZERO Taylor-diagram / nilpotent-height / primary-space / lift scaffolding. -/
theorem finite_survival_modularity
    {F : Type} [Field F] [NumberField F] {v₀ : NumberField.InfinitePlace F}
    (realPlace : v₀.IsReal)
    (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (hf : FaltingsFreeUniformFrames A torsion bad)
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v =
      (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    (level : Subgroup (FinitePart F)) (op : IsOpen (level : Set (FinitePart F)))
    (t : (Surface.Away F p bad × Fin 3) → FinitePart F) [∀ i, Fintype (Sheets level (t i))]
    (normalizer : Global F →* ℂ) (cont : Continuous normalizer)
    (hrat : ∀ q_rat, normalizer (Betti.diagonal (archMap F) (finiteMap F) q_rat) = 1)
    (triv : ∀ k : level, normalizer (1, k.val) = 1)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ r, MeasurableSpace (Orbit F r)]
    [∀ r, BorelSpace (Orbit F r)] [∀ r, CompactSpace (Orbit F r)]
    (measureU : ∀ r, Measure (Orbit F r)) [∀ r, IsProbabilityMeasure (measureU r)]
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    [FiniteDimensional ℂ (system level t (sheetCount level t) (sheetRep level t)
      (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
        (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p)) normalizer m)]
    {J : Type} [Fintype J] (B : J → analyticSections level)
    (hind : LinearIndependent ℂ (fun j => (B j).val))
    (H : (Surface.Away F p bad × Fin 3) → Matrix J J ℤ_[p])
    (hhecke : ∀ i j, sectionHecke level (t i) (B j).val =
      ∑ k : J, (Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p] (H i k j))) • (B k).val)
    (hcen : ∀ j (z : Global F), z ∈ Subgroup.center (Global F) → ∀ g,
      adelic level (B j).val (z * g) = normalizer z * adelic level (B j).val g)
    (hint : ∀ j, MemLp (Discrete.normalized (rationalCenter F) (adelic level (B j).val) normalizer
      (fun _ h => Discrete.descends level (B j).val normalizer hrat (hcen j) h)) 2 m)
    (hfin : ∀ n : ℕ, Nonempty (FiniteHeckeLevel H
      (integralReading A torsion.basis bad) (awayEnum F p bad) n)) :
    (Nonempty (Thread (Surface.down A torsion.basis)) ∧
      (∀ n, stableImage (Surface.down A torsion.basis) n = Set.univ) ∧
      (∀ (N : ℕ) (Pay : Set Baire),
        (∀ σ τ σ' τ' : Strategy,
          (∀ i : Fin N, play σ τ i = play σ' τ' i) →
          (play σ τ ∈ Pay ↔ play σ' τ' ∈ Pay)) → Determined Pay) ∧
      (∀ b : Thread (Surface.down A torsion.basis), ∃ g : Surface.Galois,
        ∀ n, Surface.snapshot A torsion.basis n g = (b.val n).val)) ∧
    (∀ (J : Subgroup Surface.Galois), J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp J.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1 : ℂ) ^ r * (P v).coeff (4 - r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections level)
      (law : ∀ l ∈ rationalCenter F, ∀ g, adelic level f.val (l * g) = normalizer l * adelic level f.val g),
      adelic level f.val ≠ 0 ∧
      (∀ i, sectionHecke level (t i) f.val = Surface.readback bad W₀ i • f.val) ∧
      (∃ J, realizes level f.val J) ∧
      (∃ z ∈ system level t (sheetCount level t) (sheetRep level t)
          (Surface.readback bad W₀) normalizer m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU
        (Discrete.normalized (rationalCenter F) (adelic level f.val) normalizer law) r g = 0 := by
  have horb := orbitTower_survival A torsion.basis
  have huf := faltingsFree_to_uniformFrames A torsion bad hf
  have hstage2 := finite_survival_to_cuspidal_automorphic realPlace A torsion bad polarized
    level op t normalizer cont hrat triv m measureU B hind H hhecke hcen hint hfin
  exact ⟨⟨horb.1, horb.2.1, horb.2.2.2.1, horb.2.2.2.2⟩,
    fun J _ _ _ emb => Surface.absolute_from_frame A torsion.basis huf J emb,
    Surface.compare_frames A torsion.basis huf,
    hstage2⟩

/-- Automatic `Fintype` instance on double-coset Hecke sheet spaces `Sheets (congruenceLevel F S e) u`. -/
instance congruenceLevel_sheets_fintype {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (e : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) (u : FinitePart F) :
    Fintype (Sheets (congruenceLevel F S e) u) :=
  @Fintype.ofFinite _ (congruenceLevel_sheets_finite F S e u)

set_option maxHeartbeats 2000000 in
/-- **Canonical Congruence-Level Abelian-Surface Modularity from the Finite Side**:
Discharges ALL boilerplate automatically via `CompactOpenLevel` + `CanonicalNormalizer`:
- ZERO `op` (automatic via `congruenceLevel_isOpen`);
- ZERO `Fintype (Sheets level (t i))` (automatic via `congruenceLevel_sheets_fintype`);
- ZERO `t` (fixed to canonical `heckeElement F p bad`);
- ZERO `normalizer`, `cont`, `hrat`, `triv` (fixed to canonical `multiplierNorm F` via the Artin
  product formula);
- ZERO fixed rank `d` (arbitrary `[Fintype J]`);
- ZERO Taylor-diagram / nilpotent-height / primary-space / lift / Faltings hypotheses! -/
theorem finite_survival_modularity_congruence
    {F : Type} [Field F] [NumberField F] {v₀ : NumberField.InfinitePlace F}
    (realPlace : v₀.IsReal)
    (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (torsion : Surface.FirstLevel A p)
    (bad : Finset (Surface.Place F))
    (hf : FaltingsFreeUniformFrames A torsion bad)
    (polarized : ∀ v, (Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] *
      Surface.localMatrix A torsion.basis (Surface.placesFrob F p bad) v =
      (Surface.placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (e : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    [MeasurableConstSMul (Global F) (Ambient F)]
    (m : Measure (Ambient F)) [SMulInvariantMeasure (Global F) (Ambient F) m]
    [m.IsOpenPosMeasure] [∀ r, MeasurableSpace (Orbit F r)]
    [∀ r, BorelSpace (Orbit F r)] [∀ r, CompactSpace (Orbit F r)]
    (measureU : ∀ r, Measure (Orbit F r)) [∀ r, IsProbabilityMeasure (measureU r)]
    [∀ r, MeasurableConstSMul (radical F r) (Orbit F r)]
    [∀ r, SMulInvariantMeasure (radical F r) (Orbit F r) (measureU r)]
    [FiniteDimensional ℂ (system (congruenceLevel F S e) (heckeElement F p bad)
        (sheetCount (congruenceLevel F S e) (heckeElement F p bad))
        (sheetRep (congruenceLevel F S e) (heckeElement F p bad))
        (Surface.readings A torsion.basis (Surface.placesFrob F p bad)
          (Surface.placesNorm F p bad) (Surface.coefficientEmbedding p))
        (multiplierNorm F) m)]
    {J : Type} [Fintype J] (B : J → analyticSections (congruenceLevel F S e))
    (hind : LinearIndependent ℂ (fun j => (B j).val))
    (H : (Surface.Away F p bad × Fin 3) → Matrix J J ℤ_[p])
    (hhecke : ∀ i j,
      sectionHecke (congruenceLevel F S e) (heckeElement F p bad i) (B j).val =
        ∑ k : J, (Surface.coefficientEmbedding p (algebraMap ℤ_[p] ℚ_[p] (H i k j))) • (B k).val)
    (hcen : ∀ j (z : Global F), z ∈ Subgroup.center (Global F) → ∀ g,
      adelic (congruenceLevel F S e) (B j).val (z * g) =
        multiplierNorm F z * adelic (congruenceLevel F S e) (B j).val g)
    (hint : ∀ j, MemLp (Discrete.normalized (rationalCenter F)
        (adelic (congruenceLevel F S e) (B j).val) (multiplierNorm F)
        (fun _ h => Discrete.descends (congruenceLevel F S e) (B j).val
          (multiplierNorm F) (multiplierNorm_rat F) (hcen j) h)) 2 m)
    (hfin : ∀ n : ℕ, Nonempty (FiniteHeckeLevel H
      (integralReading A torsion.basis bad) (awayEnum F p bad) n)) :
    (Nonempty (Thread (Surface.down A torsion.basis)) ∧
      (∀ n, stableImage (Surface.down A torsion.basis) n = Set.univ) ∧
      (∀ (N : ℕ) (Pay : Set Baire),
        (∀ σ τ σ' τ' : Strategy,
          (∀ i : Fin N, play σ τ i = play σ' τ' i) →
          (play σ τ ∈ Pay ↔ play σ' τ' ∈ Pay)) → Determined Pay) ∧
      (∀ b : Thread (Surface.down A torsion.basis), ∃ g : Surface.Galois,
        ∀ n, Surface.snapshot A torsion.basis n g = (b.val n).val)) ∧
    (∀ (K_sub : Subgroup Surface.Galois), K_sub.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
      Representation.IsIrreducible (Spin.underlying ((Spin.extend
        (Surface.matrixAction torsion.basis (Surface.action A)) emb).comp K_sub.subtype))) ∧
    Surface.allComparisons A torsion.basis ∧
    let P := Surface.spinFactor A torsion.basis bad
    let W₀ := Radial.system P
    W₀ 0 = 1 ∧
    (∀ v r, r ≤ 4 → Radial.operator v r W₀ = ((-1 : ℂ) ^ r * (P v).coeff (4 - r)) • W₀) ∧
    (∀ x, Surface.complexRead p (Radial.system (Surface.integralFactor A torsion.basis bad) x) = W₀ x) ∧
    (∀ v : Surface.Place F, Surface.commonSpin F A torsion bad v) ∧
    ∃ (f : analyticSections (congruenceLevel F S e))
      (law : ∀ l ∈ rationalCenter F, ∀ g,
        adelic (congruenceLevel F S e) f.val (l * g) =
          multiplierNorm F l * adelic (congruenceLevel F S e) f.val g),
      adelic (congruenceLevel F S e) f.val ≠ 0 ∧
      (∀ i, sectionHecke (congruenceLevel F S e) (heckeElement F p bad i) f.val =
        Surface.readback bad W₀ i • f.val) ∧
      (∃ J_id, realizes (congruenceLevel F S e) f.val J_id) ∧
      (∃ z ∈ system (congruenceLevel F S e) (heckeElement F p bad)
          (sheetCount (congruenceLevel F S e) (heckeElement F p bad))
          (sheetRep (congruenceLevel F S e) (heckeElement F p bad))
          (Surface.readback bad W₀) (multiplierNorm F) m, z ≠ 0 ∧
        irreducible (regular m (Global F)) (cyclic (regular m (Global F)) z) ∧
        cyclic (regular m (Global F)) z ≤ periodKernel m measureU (embed F) (Global F)) ∧
      ∀ r g, constantTerm measureU
        (Discrete.normalized (rationalCenter F)
          (adelic (congruenceLevel F S e) f.val) (multiplierNorm F) law) r g = 0 :=
  finite_survival_modularity realPlace A torsion bad hf polarized
    (congruenceLevel F S e) (congruenceLevel_isOpen F S e) (heckeElement F p bad)
    (multiplierNorm F) (multiplierNorm_continuous F) (multiplierNorm_rat F)
    (multiplierNorm_triv_of_le F (congruenceLevel_le_integral F S e))
    m measureU B hind H hhecke hcen hint hfin

end FiniteSideModularity

#print axioms place_countable
#print axioms integralReading_eq_readings
#print axioms padicInt_of_thread
#print axioms finite_hecke_survival_iff
#print axioms profiniteInt_of_thread
#print axioms adelic_hecke_survival
#print axioms finite_survival_to_cuspidal_automorphic
#print axioms finite_survival_modularity
#print axioms finite_survival_modularity_congruence

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteSurvivalModularity

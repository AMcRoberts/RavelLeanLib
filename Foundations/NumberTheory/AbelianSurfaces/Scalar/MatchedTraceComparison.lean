/- Ravel Project, various models
Read one primitive trace on both maps of the same stabilized arithmetic cut. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedTraceCyclic

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Betti
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Y" => principalOrbit A d
local notation "C" => fullCut A d
local notation "T" => torsionQuad (p := p) A
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)

section PhaseMean

variable {G : Type} [AddCommGroup G]

private theorem matchedPhase_norm {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (x : Additive (rootsOfUnity N Closure)) : ‖traceComplexValue embed x‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one _ hN
  change (embed (x.toMul.val : Closure))^N = 1
  rw [← map_pow, ← Units.val_pow_eq_pow_val, x.toMul.property, Units.val_one, map_one]

/-- Squared distance of two phases can be read from their ratio with
unit normalization. -/
theorem matchedPhase_sq_sub {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    (x y : Additive (rootsOfUnity N Closure)) :
    ‖traceComplexValue embed x - traceComplexValue embed y‖^2 =
      ‖traceComplexValue embed (x-y) - 1‖^2 := by
  have e := traceComplexValue_add embed (x-y) y
  rw [sub_add_cancel] at e
  rw [e, ← sub_one_mul, norm_mul, matchedPhase_norm hN, mul_one]

private theorem phaseRatio_mean_sq {N : ℕ} (hN : N ≠ 0) (embed : Closure →ₐ[ℚ] ℂ)
    [Fintype G] (χ : G →+ Additive (rootsOfUnity N Closure)) (u : G) (detect : χ u ≠ 0) :
    (∑ x, ‖traceComplexValue embed (χ x) - 1‖^2) / (Fintype.card G : ℝ) = 2 := by
  let f (x : G) := traceComplexValue embed (χ x)
  have scale : f u * ∑ x, f x = ∑ x, f x := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ x, f (u+x) := by simp only [f, map_add, traceComplexValue_add]
      _ = _ := Equiv.sum_comp (Equiv.addLeft u) f
  have eq : (f u - 1) * ∑ x, f x = 0 := by rw [sub_mul, one_mul, scale, sub_self]
  have nz : f u - 1 ≠ 0 := sub_ne_zero.mpr
    (fun h => detect ((traceComplexValue_eq_one embed _).mp h))
  have zero := (mul_eq_zero.mp eq).resolve_left nz
  have re : ∑ x, (f x).re = 0 := by
    have h := congrArg Complex.reCLM zero
    simpa only [map_sum, map_zero, Complex.reCLM_apply] using h
  have norm (x : G) : ‖f x‖ = 1 := matchedPhase_norm hN embed _
  have term (x : G) : ‖f x - 1‖^2 = 2 - 2 * (f x).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      norm, one_pow, Complex.normSq_one, map_one, mul_one]
    ring
  change (∑ x, ‖f x - 1‖^2) / _ = _
  have mulsum : (∑ x, (2 : ℝ) * (f x).re) = 0 := by rw [← Finset.mul_sum, re, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => term x), Finset.sum_sub_distrib, mulsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
  have card : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_left₀ 2 card

end PhaseMean

/-- Use the same primitive tower for both cut readings. -/
def matchedPhase (k : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (z : ZMod (p^k)) : ℂ :=
  traceComplexValue embed ((finiteRootLog ((primitiveRootTower p).primitive k)).symm z)

private theorem matchedPhase_pair (k : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (a b : ZMod (p^k)) :
    ‖matchedPhase k embed a - matchedPhase k embed b‖^2 =
      ‖matchedPhase k embed (a-b) - 1‖^2 := by
  unfold matchedPhase
  rw [map_sub]
  exact matchedPhase_sq_sub (NeZero.ne _) embed _ _

/-- Mean square on the actual cyclic input for the two readings of the same
cut. The primitive ratio runs through all N roots exactly once. -/
theorem matchedTrace_cyclic_mean_sq (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (hk : 0 < k) (W X : Four O)
    (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (embed : Closure →ₐ[ℚ] ℂ) :
    let read := matchedCutTrace A d hm m k le W ann
    let B := matchCut A d hm (m+k) j k (Nat.add_le_add_right le k)
    let F := backwardOnFullCut A d (m+k) j k f
    (∑ a : ZMod (p^k), ‖matchedPhase k embed (read (B (cyclicCutPoint A d m j k X a))) -
      matchedPhase k embed (read (F (cyclicCutPoint A d m j k X a)))‖^2) / (p^k : ℝ) = 2 := by
  obtain ⟨c,hc⟩ := matchedTraceDifference_cyclic A d hm sc m j k le hj W X hit ann f
  have nontriv : 1 < p^k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have : Fact (1 < p^k) := ⟨nontriv⟩
  let L := finiteRootLog ((primitiveRootTower p).primitive k)
  let χ := L.symm.toAddMonoidHom.comp (AddMonoidHom.mulRight (c : ZMod (p^k)))
  have detect : χ 1 ≠ 0 := by
    intro h
    apply (Units.isUnit c).ne_zero
    apply L.symm.injective
    rw [map_zero]
    simpa only [χ, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, one_mul,
      AddEquiv.coe_toAddMonoidHom] using h
  have eq := phaseRatio_mean_sq (NeZero.ne _) embed χ 1 detect
  rw [ZMod.card, Nat.cast_pow] at eq
  dsimp only
  convert eq using 2
  apply Finset.sum_congr rfl
  intro a _
  rw [matchedPhase_pair]
  have sub := hc a
  change matchedCutTrace A d hm m k le W ann
    (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) (cyclicCutPoint A d m j k X a) -
      backwardOnFullCut A d (m+k) j k f (cyclicCutPoint A d m j k X a)) = _ at sub
  rw [map_sub] at sub
  rw [sub]
  rfl

/-- Generalized phase comparison on the whole torsion input for ANY finite nonempty spanning
family `B : J → Four O` (`1 / (card J)^2 ≤ cyclicTraceEnergy`). -/
theorem matchedTrace_torsion_mean_and_energy_of {J : Type*} [Fintype J] [Nonempty J]
    (sc : scalarEndomorphisms A) (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (hk : 0 < k)
    (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (B : J → Four O) (hspan : X ∈ Submodule.span O (Set.range B))
    (embed : Closure →ₐ[ℚ] ℂ) [Fintype (T k)] :
    let read := matchedCutTrace A d hm m k le W ann
    let Bc := matchCut A d hm (m+k) j k (Nat.add_le_add_right le k)
    let F := backwardOnFullCut A d (m+k) j k f
    let input := torsionIntoCut A d (m+k+j) k
    let ratio := matchedPhase k embed ∘ matchedTraceDifference A d hm m j k le W ann f ∘ input
    ((∑ x : T k, ‖matchedPhase k embed (read (Bc (input x))) -
      matchedPhase k embed (read (F (input x)))‖^2) / (Fintype.card (T k) : ℝ) = 2) ∧
    ∀ x : T k, 1 / ((Fintype.card J : ℝ) ^ 2) ≤
      cyclicTraceEnergy (N := p^k) ratio (fun i => traceMatrixDirection A d k (B i)) x := by
  let L := finiteRootLog ((primitiveRootTower p).primitive k)
  let χ := L.symm.toAddMonoidHom.comp
    ((matchedTraceDifference A d hm m j k le W ann f).comp (torsionIntoCut A d (m+k+j) k))
  obtain ⟨i,hi⟩ := matchedTrace_primitive_direction_of A d hm sc m j k le hj W X hit ann f B hspan
  have : Fact (1 < p^k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have detect : χ (traceMatrixDirection A d k (B i)) ≠ 0 := by
    intro h
    apply hi.ne_zero
    apply L.symm.injective
    rw [map_zero]
    exact h
  dsimp only
  constructor
  · have eq := phaseRatio_mean_sq (NeZero.ne _) embed χ _ detect
    convert eq using 2
    apply Finset.sum_congr rfl
    intro x _
    rw [matchedPhase_pair]
    have e := (matchedCutTrace A d hm m k le W ann).map_sub
      ((matchCut A d hm (m+k) j k (Nat.add_le_add_right le k)) (torsionIntoCut A d (m+k+j) k x))
      (backwardOnFullCut A d (m+k) j k f (torsionIntoCut A d (m+k+j) k x))
    exact congrArg (fun r : ZMod (p^k) => ‖matchedPhase k embed r - 1‖^2) e.symm
  · exact fun x => cyclicTraceEnergy_character_card (NeZero.ne _) embed χ _ x ⟨i,detect⟩

/-- The same phase comparison on the whole torsion input. Its ratio
has a primitive value on one of the sixteen transported directions. -/
theorem matchedTrace_torsion_mean_and_energy (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j) (hk : 0 < k) (W X : Four O)
    (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] (b : Module.Basis Index O (Integral A p))
    (embed : Closure →ₐ[ℚ] ℂ) [Fintype (T k)] :
    let read := matchedCutTrace A d hm m k le W ann
    let B := matchCut A d hm (m+k) j k (Nat.add_le_add_right le k)
    let F := backwardOnFullCut A d (m+k) j k f
    let input := torsionIntoCut A d (m+k+j) k
    let ratio := matchedPhase k embed ∘ matchedTraceDifference A d hm m j k le W ann f ∘ input
    ((∑ x : T k, ‖matchedPhase k embed (read (B (input x))) -
      matchedPhase k embed (read (F (input x)))‖^2) / (Fintype.card (T k) : ℝ) = 2) ∧
    ∀ x : T k, 1 / 256 ≤ cyclicTraceEnergy (N := p^k) ratio (traceDirection A d b k) x := by
  have h := matchedTrace_torsion_mean_and_energy_of A d hm sc m j k le hj hk W X hit ann f
    (traceDirectionBasis A d b) (by rw [Module.Basis.span_eq]; trivial) embed
  norm_num [Fintype.card_prod, Fintype.card_fin] at h
  refine ⟨h.1, fun x => ?_⟩
  rcases x with ⟨x, hx⟩
  exact h.2 x hx

/-- **Non-`p` place discharge of the matched-trace comparison**:
whenever two good non-`p` places `v₁, v₂ : Away F p bad` (`vᵢ ∤ p`) generate disjoint
irreducible `ℚ_p`-fields at exponent `H.index.factorial` (hence `D = ⊤`), every cut difference
`matchedTraceDifference` vanishes on the entire torsion layer `T k`, the matched phase ratio
is identically `1`, and `cyclicTraceEnergy` vanishes along EVERY direction tuple `u : J → T k`
(including every non-`p` Frobenius direction family). -/
theorem matchedTrace_torsion_nonP_vanish
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))
    (v₁ v₂ : Away F p bad)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob F p bad) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob F p bad) v₂) ^ (H).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1)
    (m j k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f]
    (embed : Closure →ₐ[ℚ] ℂ) :
    let input := torsionIntoCut A d (m+k+j) k
    let ratio := matchedPhase k embed ∘ matchedTraceDifference A d hm m j k le W ann f ∘ input
    (∀ z : T k, matchedTraceDifference A d hm m j k le W ann f (input z) = 0) ∧
    (∀ z : T k, ratio z = 1) ∧
    (∀ {J : Type} [Fintype J] [Nonempty J] (u : J → T k) (x : T k),
      cyclicTraceEnergy (N := p^k) ratio u x = 0) ∧
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis := by
  intro input ratio
  have hzero : ∀ z : T k, matchedTraceDifference A d hm m j k le W ann f (input z) = 0 := fun z =>
    (matchedTraceDifference_eq_zero_of_nonP_places A d hm bad v₁ v₂ irr₁ irr₂ hdisj
      m j k le W ann f (input z)).1
  have hrank := carrier_rank_zero_of_nonP_places A d d.basis bad v₁ v₂ irr₁ irr₂ hdisj
  have hone : ∀ z : T k, ratio z = 1 := fun z => by
    dsimp only [ratio, Function.comp_apply]
    rw [hzero z]
    unfold matchedPhase
    rw [map_zero]
    change embed ((1 : Closureˣ).val) = 1
    rw [Units.val_one, map_one]
  refine ⟨hzero, hone, fun {J} _ _ u x => ?_, hrank⟩
  have hn : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : ((p ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
  unfold cyclicTraceEnergy cyclicTraceAverage
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.card_range, div_self hp, div_self hn, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

section GeometricCatalogue

/-- Translate a geometric map by a target point. This is an actual morphism
of the quotient schemes over the geometric base. -/
def translatedOrbitMap {n m : ℕ} (f : (Y) n ⟶ (Y) m)
    (c : orbitQuotient A d.basis H m) : (Y) n ⟶ (Y) m :=
  f * (toUnit ((Y) n) ≫ (geometricGroupEquiv A d H m c).toMul)

theorem translatedOrbitMap_eval {n m : ℕ} (f : (Y) n ⟶ (Y) m) [IsMonHom f]
    (c : orbitQuotient A d.basis H m) (x : orbitQuotient A d.basis H n) :
    (geometricGroupEquiv A d H n x).toMul ≫ translatedOrbitMap A d f c =
      (geometricGroupEquiv A d H m (quotientReading A d f x + c)).toMul := by
  let e := geometricGroupEquiv A d H m
  let a := (geometricGroupEquiv A d H n x).toMul
  have eq : e (quotientReading A d f x) = Additive.ofMul (a ≫ f) :=
    e.apply_symm_apply _
  unfold translatedOrbitMap
  rw [MonObj.comp_mul]
  change (a ≫ f) * (a ≫ toUnit ((Y) n) ≫ (e c).toMul) = _
  have h : a ≫ toUnit ((Y) n) ≫ (e c).toMul = (e c).toMul := by
    rw [← Category.assoc, comp_toUnit]
    change (toUnit (𝟙_ (Over ClosedBase))) ≫ (e c).toMul = _
    rw [toUnit_unit, Category.id_comp]
  rw [h, map_add]
  exact congrArg (fun v : closedPointsOf ((Y) m) => (v + e c).toMul) eq.symm

set_option maxHeartbeats 600000 in
/-- Use the canonical geometric return and translate by each actual residual
point. This covers the *full graph* of the matched cut before applying a trace. -/
theorem matched_full_affine_cover (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (x : (C) (m+k+j) k) :
    ∃ c : lost A d m k,
      (geometricGroupEquiv A d H (m+k+j) x.val).toMul ≫
          translatedOrbitMap A d (backward A d (m+k) j) c.val =
        (geometricGroupEquiv A d H (m+k)
          (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x).val).toMul := by
  let lev := Nat.add_le_add_right le k
  let r := residual A d hm (m+k) j k lev x
  have mem : r ∈ lost A d m k := by
    rw [show lost A d m k = (T k).map ((Q) (m+k)) from rfl,
      ← residual_range A d hm (m+k) j k lev hj]
    exact ⟨x,rfl⟩
  refine ⟨⟨r,mem⟩,?_⟩
  rw [translatedOrbitMap_eval]
  apply congrArg (fun q : orbitQuotient A d.basis H (m+k) =>
    (geometricGroupEquiv A d H (m+k) q).toMul)
  change backRead A d (m+k) j x.val +
    ((matchCut A d hm (m+k) j k lev x).val - backRead A d (m+k) j x.val) = _
  abel

private def lostCutInclusion (m k : ℕ) : lost A d m k →+ (C) (m+k) k :=
  (lost A d m k).subtype.codRestrict _ (fun x => by
    obtain ⟨v,hv,e⟩ := x.property
    change p^k • x.val = 0
    rw [← e, ← map_nsmul, show p^k • v = 0 from hv, map_zero])

private theorem matchedCutTrace_loss (m k : ℕ) (le : M ≤ m) (W : Four O)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) (c : lost A d m k) :
    matchedCutTrace A d hm m k le W ann (lostCutInclusion A d m k c) =
      traceOnLoss A d W ann m k c := by
  change traceOnLoss A d W ann m k
    ((lossStableEquiv A d hm m k le).symm ((lossStableEquiv A d hm m k le) c)) = _
  rw [AddEquiv.symm_apply_apply]

/-- For a fixed precision, choose one actual translate per trace phase.
These maps give trace matches on the entire cut, including its frame part. -/
theorem matched_trace_affine_cover (m j k : ℕ) (le : M ≤ m)
    (W X : Four O) (hit : (W * X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W * B).trace = 0) :
    ∃ c : ZMod (p^k) → lost A d m k,
      ∀ x : (C) (m+k+j) k, ∃ a : ZMod (p^k), ∃ y : (C) (m+k) k,
        (geometricGroupEquiv A d H (m+k+j) x.val).toMul ≫
          translatedOrbitMap A d (backward A d (m+k) j) (c a).val =
          (geometricGroupEquiv A d H (m+k) y.val).toMul ∧
        matchedCutTrace A d hm m k le W ann y =
          matchedCutTrace A d hm m k le W ann
            (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x) := by
  choose c hc using traceOnLoss_onto A d W X hit ann m k
  refine ⟨c,fun x => ?_⟩
  let b := backwardOnFullCut A d (m+k) j k (backward A d (m+k) j) x
  let read := matchedCutTrace A d hm m k le W ann
  let z := matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x
  let a := read z - read b
  refine ⟨a, b + lostCutInclusion A d m k (c a), translatedOrbitMap_eval A d _ _ _,?_⟩
  have e := matchedCutTrace_loss A d hm m k le W ann (c a)
  change read (b + lostCutInclusion A d m k (c a)) = read z
  rw [map_add, e, hc a]
  change read b + (read z - read b) = read z
  abel

set_option maxHeartbeats 600000 in
/-- Even if the homomorphism varies with the piece, covering the exact
full graph requires at least the entire stable torsion layer's cardinality. -/
theorem matched_full_affine_cover_lower {J : Type} [Finite J] (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (f : J → ((Y) (m+k+j) ⟶ (Y) (m+k))) [∀ i, IsMonHom (f i)]
    (c : J → orbitQuotient A d.basis H (m+k))
    (cover : ∀ x : (C) (m+k+j) k, ∃ i,
      (geometricGroupEquiv A d H (m+k+j) x.val).toMul ≫ translatedOrbitMap A d (f i) (c i) =
        (geometricGroupEquiv A d H (m+k)
          (matchCut A d hm (m+k) j k (Nat.add_le_add_right le k) x).val).toMul) :
    Nat.card (stableLayer A d k) ≤ Nat.card J := by
  rw [stable_card A d M hm m le k]
  let lev := Nat.add_le_add_right le k
  have lift (x : lost A d m k) : ∃ v : T k, traceTorsionToLoss A d m k v = x := by
    obtain ⟨v,hv,e⟩ := x.property
    exact ⟨⟨v,hv⟩,Subtype.ext e⟩
  choose v hv using lift
  choose index hi using fun x => cover (torsionIntoCut A d (m+k+j) k (v x))
  have read (x : lost A d m k) :
      quotientReading A d (f (index x)) ((Q) (m+k+j) (v x).val) + c (index x) =
        (Q) (m+k) (v x).val := by
    have e := hi x
    rw [translatedOrbitMap_eval, matchCut_torsion A d hm (m+k) j k lev] at e
    exact (geometricGroupEquiv A d H (m+k)).injective (congrArg Additive.ofMul e)
  have inj : Function.Injective index := by
    intro a b e
    have first := read a
    have second := read b
    rw [← e] at second
    have killed : p^k • ((v a).val - (v b).val) = 0 := by
      rw [smul_sub, show p^k • (v a).val = 0 from (v a).property,
        show p^k • (v b).val = 0 from (v b).property, sub_self]
    have agree : quotientReading A d (f (index a))
        ((Q) (m+k+j) ((v a).val - (v b).val)) = (Q) (m+k) ((v a).val - (v b).val) := by
      rw [map_sub, map_sub, map_sub, ← first, ← second, add_sub_add_right_eq_sub]
    have zero := cut_rigidity A d (m+k) j k sc hj (f (index a)) _ killed agree
    have same : (Q) (m+k) (v a).val = (Q) (m+k) (v b).val :=
      sub_eq_zero.mp ((map_sub ((Q) (m+k)) _ _).symm.trans zero)
    exact (hv a).symm.trans ((Subtype.ext same).trans (hv b))
  exact Nat.card_le_card_of_injective index inj

end GeometricCatalogue
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

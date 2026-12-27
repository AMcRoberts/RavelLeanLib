import Foundations.Substitutions.Dynamics.IntrinsicScale
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspidalReduction

namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram
open PisotSpec PisotSpec.IntrinsicTiling Matrix
noncomputable section
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {F : Type} [Field F] [NumberField F]

/-- The standard first Hecke element is central in the finite adelic group. -/
theorem central_commutes (p : ℕ) (bad : Finset (Surface.Place F))
    (v : Surface.Away F p bad) :
    heckeElement F p bad (v,0) ∈ Subgroup.center (FinitePart F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (standard _ g).val * (standard _ (heckeElement F p bad (v,0))).val =
      (standard _ (heckeElement F p bad (v,0))).val * (standard _ g).val
    simp only [heckeElement,Matrix.cons_val_zero,diagonalSimilitude_matrix]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  · exact mul_comm _ _

theorem central_singleton {B : Type} [Group B] (K : Subgroup B) (t : B)
    (central : t ∈ Subgroup.center B) : Subsingleton (Sheets K t) := by
  constructor
  intro i j
  induction i using QuotientGroup.induction_on with
  | _ g =>
    induction j using QuotientGroup.induction_on with
    | _ h =>
      rw [QuotientGroup.eq,mem_overlap]
      rw [mul_assoc,(Subgroup.mem_center_iff.mp central),inv_mul_cancel_left]
      exact (g⁻¹*h).property

theorem central_translate (K : Subgroup (FinitePart F)) (t : FinitePart F)
    [Fintype (Sheets K t)] (central : t ∈ Subgroup.center (FinitePart F))
    (f : sections K) (z : FrameOrbit F) (b : FinitePart F) :
    (sectionHecke K t f).val z b = f.val z (b*t) := by
  have := central_singleton K t central
  change (∑ i, summand K t (f.val z) (f.property.2.1 z) b i) = _
  refine (Fintype.sum_subsingleton (summand K t (f.val z) (f.property.2.1 z) b)
    (QuotientGroup.mk (1 : K) : Sheets K t)).trans ?_
  change f.val z (b * (1 : K).val * t) = _
  simp

variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place F))

/-- The scalar Hecke eigenvalue in the project's cohomological convention. -/
theorem central_read (v : Surface.Away F p bad) :
    Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (v,0) =
      (((Surface.placesNorm F p bad v : ℂ)^2)⁻¹) := by
  rw [Surface.readings_recovered]
  simp [Surface.readings,Spin.tested,recoverSpin]

/-- The entire positive central orbit, at one fixed frame, has prescribed values. -/
theorem central_orbit (K : Subgroup (FinitePart F)) (v : Surface.Away F p bad)
    [Fintype (Sheets K (heckeElement F p bad (v,0)))]
    (f : sections K)
    (eqn : sectionHecke K (heckeElement F p bad (v,0)) f =
      Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (v,0) • f)
    (z : FrameOrbit F) (b : FinitePart F) (k : ℕ) :
    f.val z (b * heckeElement F p bad (v,0)^k) =
      (((Surface.placesNorm F p bad v : ℂ)^2)⁻¹)^k * f.val z b := by
  rw [central_read] at eqn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← central_translate K _ (central_commutes p bad v),eqn]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ih,pow_succ',mul_assoc]


/-- Even at one good place a nonzero value generates infinitely many
different central values. -/
theorem central_injective (K : Subgroup (FinitePart F)) (v : Surface.Away F p bad)
    [Fintype (Sheets K (heckeElement F p bad (v,0)))]
    (f : sections K)
    (eqn : sectionHecke K (heckeElement F p bad (v,0)) f =
      Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (v,0) • f)
    (z : FrameOrbit F) (b : FinitePart F) (live : f.val z b ≠ 0) :
    Function.Injective (fun k : ℕ => f.val z (b * heckeElement F p bad (v,0)^k)) := by
  let q : ℝ := Surface.placesNorm F p bad v
  have one : 1 < q := by
    unfold q
    exact_mod_cast (Surface.cardinal_gt_one F v.val : 1 < Surface.placesNorm F p bad v)
  have pos : 0 < q := zero_lt_one.trans one
  have small : 0 < (q^2)⁻¹ := by positivity
  have lt : (q^2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one (by decide : (2:ℕ) ≠ 0))
  intro k l same
  have e := (central_orbit A d bad K v f eqn z b k).symm.trans
    (same.trans (central_orbit A d bad K v f eqn z b l))
  have powers := mul_right_cancel₀ live e
  apply (pow_right_strictAnti₀ small lt).injective
  apply Complex.ofReal_injective
  simpa only [q,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast] using powers


open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct
section LocalWeights
variable (w : HeightOneSpectrum (𝓞 F)) (x : (𝔸ᶠ[F])ˣ)

def qNorm := Nat.card (𝓞 F ⧸ w.asIdeal)

theorem qNorm_pos : 0 < qNorm w :=
  Nat.zero_lt_one.trans (Surface.cardinal_gt_one F ⟨w.asIdeal,w.isMaximal⟩)

def weightAt : ℂ := (qNorm w : ℂ) ^ (WithZero.log (Valued.v (x.val w)))

theorem adelic_inv : Valued.v (x.val w) * Valued.v ((x⁻¹).val w) = 1 := by
  rw [← map_mul]
  have e : x.val w * (x⁻¹).val w = 1 :=
    congrArg (fun z : 𝔸ᶠ[F] => z w) x.val_inv
  rw [e,map_one]

theorem finite_weights : Function.HasFiniteMulSupport (fun w => weightAt w x) := by
  have integral (z : (𝔸ᶠ[F])ˣ) :
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, Valued.v (z.val v) ≤ 1 := by
    have ok : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
        z.val v ∈ v.adicCompletionIntegers F := z.val.property
    exact ok.mono (fun v hv => (mem_adicCompletionIntegers (𝓞 F) F v).mp hv)
  change Set.Finite {v | ¬ weightAt v x = 1}
  apply Filter.eventually_cofinite.mp
  filter_upwards [integral x,integral x⁻¹] with v h h'
  have eq : Valued.v (x.val v) = 1 := le_antisymm h (by
    exact (adelic_inv v x).symm.le.trans (mul_le_of_le_one_right zero_le h'))
  rw [weightAt,eq,WithZero.log_one,zpow_zero]

theorem weight_mul (y : (𝔸ᶠ[F])ˣ) :
    weightAt w (x*y) = weightAt w x * weightAt w y := by
  have hn (z : (𝔸ᶠ[F])ˣ) : Valued.v (z.val w) ≠ 0 :=
    left_ne_zero_of_mul ((adelic_inv w z).trans_ne one_ne_zero)
  have q : (qNorm w : ℂ) ≠ 0 := by exact_mod_cast (qNorm_pos w).ne'
  have e : (x*y).val w = x.val w * y.val w := rfl
  unfold weightAt
  rw [e,map_mul,WithZero.log_mul (hn x) (hn y),zpow_add₀ q]

variable (F) in
def finiteNorm : (𝔸ᶠ[F])ˣ →* ℂ where
  toFun z := ∏ᶠ v : HeightOneSpectrum (𝓞 F), weightAt v z
  map_one' := by
    have one (v : HeightOneSpectrum (𝓞 F)) : weightAt v (1 : (𝔸ᶠ[F])ˣ) = 1 := by
      have h : (1 : (𝔸ᶠ[F])ˣ).val v = 1 := rfl
      rw [weightAt,h,map_one,WithZero.log_one,zpow_zero]
    simp only [one,finprod_one]
  map_mul' a b := by
    simp only [weight_mul]
    exact finprod_mul_distrib (finite_weights a) (finite_weights b)

theorem uniformizer_norm (v : Surface.Place F) :
    finiteNorm F (localUniformizer F v) = (Surface.cardinal F v : ℂ)⁻¹ := by
  classical
  change (∏ᶠ w : HeightOneSpectrum (𝓞 F), weightAt w (localUniformizer F v)) = _
  rw [finprod_eq_single _ (placeSpectrum F v)]
  · let u := placeSpectrum F v
    have e : (localUniformizer F v).val u =
        algebraMap F (u.adicCompletion F) (algebraMap (𝓞 F) F (uniformizer F v)) :=
      RestrictedProduct.mulSingle_eq_same (fun w : HeightOneSpectrum (𝓞 F) =>
        w.adicCompletionIntegers F) _ _
    change weightAt u _ = _
    rw [weightAt,e,Places.val_global,valuation_of_algebraMap,uniformizer_valuation,
      WithZero.log_exp,_root_.zpow_neg_one]
    rfl
  · intro i hi
    have e : (localUniformizer F v).val i = 1 :=
      RestrictedProduct.mulSingle_eq_of_ne (fun w : HeightOneSpectrum (𝓞 F) =>
        w.adicCompletionIntegers F) _ hi
    rw [weightAt,e,map_one,WithZero.log_one,zpow_zero]

end LocalWeights


variable (F) in
/-- Finite idelic norm of the symplectic multiplier. -/
def scale : FinitePart F →* ℂ := (finiteNorm F).comp (multiplier _)

theorem scale_ne (b : FinitePart F) : scale F b ≠ 0 :=
  ((Group.isUnit b).map (scale F)).ne_zero

omit [Fact p.Prime] in
theorem scale_hecke (v : Surface.Away F p bad) (j : Fin 3) :
    scale F (heckeElement F p bad (v,j)) =
      let q : ℂ := Surface.placesNorm F p bad v
      ![(q^2)⁻¹,q⁻¹,(q^2)⁻¹] j := by
  fin_cases j <;>
    simp [scale,heckeElement,diagonalSimilitude_multiplier,uniformizer_norm,
      Surface.placesNorm,inv_pow]

theorem central_factor (v : Surface.Away F p bad) :
    scale F (heckeElement F p bad (v,0)) =
      Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (v,0) := by
  rw [central_read,scale_hecke]
  rfl

/-- Dividing by one character at all good places removes all central
eigenvalues at once. No level, orbit or place-dependent rescaling is chosen. -/
theorem normalized_center_iff (K : Subgroup (FinitePart F)) (v : Surface.Away F p bad)
    [Fintype (Sheets K (heckeElement F p bad (v,0)))] (f : sections K) :
    (sectionHecke K (heckeElement F p bad (v,0)) f =
      Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (v,0) • f) ↔
    ∀ z b, f.val z (b * heckeElement F p bad (v,0)) / scale F (b * heckeElement F p bad (v,0)) =
      f.val z b / scale F b := by
  let t := heckeElement F p bad (v,0)
  have criterion (z : FrameOrbit F) (b : FinitePart F) :
      (f.val z (b*t) / scale F (b*t) = f.val z b / scale F b) ↔
        (sectionHecke K t f).val z b = scale F t * f.val z b := by
    rw [map_mul,central_translate K t (central_commutes p bad v),
      div_eq_div_iff (mul_ne_zero (scale_ne b) (scale_ne t)) (scale_ne b)]
    rw [show f.val z b * (scale F b * scale F t) =
      scale F t * f.val z b * scale F b by ring]
    exact mul_left_inj' (scale_ne b)
  rw [← central_factor]
  constructor
  · intro h z b
    apply (criterion z b).mpr
    exact congrArg (fun g : sections K => g.val z b) h
  · intro h
    apply Subtype.ext
    funext z b
    exact (criterion z b).mp (h _ _)


section Orbits
variable (p : ℕ) (bad : Finset (Surface.Place F))

/-- Retain all finite adelic directions other than the central steps
at good places. The quotient is by one subgroup for all those places. -/
def centralSteps : Subgroup (FinitePart F) :=
  Subgroup.closure (Set.range fun v : Surface.Away F p bad =>
    heckeElement F p bad (v,0))

abbrev ReducedColumn := (FinitePart F ⧸ centralSteps p bad) → analyticReadings F

def expandColumn (u : ReducedColumn p bad) (z : FrameOrbit F) (b : FinitePart F) : ℂ :=
  scale F b * (u (QuotientGroup.mk b)).val z

theorem expand_analytic (u : ReducedColumn p bad) (b : FinitePart F) :
    (fun z => expandColumn p bad u z b) ∈ analyticReadings F :=
  (analyticReadings F).smul_mem (scale F b) (u (QuotientGroup.mk b)).property

theorem expand_central (u : ReducedColumn p bad) (v : Surface.Away F p bad)
    (z : FrameOrbit F) (b : FinitePart F) :
    expandColumn p bad u z (b * heckeElement F p bad (v,0)) =
      (((Surface.placesNorm F p bad v : ℂ)^2)⁻¹) * expandColumn p bad u z b := by
  have same : (QuotientGroup.mk b : FinitePart F ⧸ centralSteps p bad) =
      QuotientGroup.mk (b * heckeElement F p bad (v,0)) := by
    rw [QuotientGroup.eq,inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨v,rfl⟩
  simp only [expandColumn,← same,map_mul,scale_hecke,Matrix.cons_val_zero]
  ring

theorem column_descent (f : FrameOrbit F → FinitePart F → ℂ)
    (analytic : ∀ b, (fun z => f z b) ∈ analyticReadings F)
    (fixed : ∀ (v : Surface.Away F p bad) z b,
      f z (b * heckeElement F p bad (v,0)) / scale F (b * heckeElement F p bad (v,0)) =
      f z b / scale F b) :
    ∃ u : ReducedColumn p bad, expandColumn p bad u = f := by
  let h (b : FinitePart F) (z : FrameOrbit F) := f z b / scale F b
  have invariant (g : FinitePart F) (hg : g ∈ centralSteps p bad) :
      ∀ b z, h (b*g) z = h b z := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨v,rfl⟩ := hg
      exact fun b z => fixed v z b
    | one => simp
    | mul x y _ _ ih ix => exact fun b z => by rw [← mul_assoc,ix,ih]
    | inv x _ ih => exact fun b z => by simpa using (ih (b*x⁻¹) z).symm
  have ok (g : FinitePart F) : h g ∈ analyticReadings F := by
    have eq : h g = (scale F g)⁻¹ • (fun z => f z g) := by
      funext z
      exact (div_eq_inv_mul _ _)
    rw [eq]
    exact (analyticReadings F).smul_mem _ (analytic g)
  refine ⟨fun x => ⟨_,ok (Quotient.out x)⟩,?_⟩
  funext z b
  let c := (QuotientGroup.mk b : FinitePart F ⧸ centralSteps p bad)
  have rel : b⁻¹ * Quotient.out c ∈ centralSteps p bad :=
    QuotientGroup.eq.mp (Quotient.out_eq' c).symm
  have e : h (Quotient.out c) z = h b z := by
    simpa using invariant _ rel b z
  change scale F b * h (Quotient.out c) z = _
  rw [e]
  exact mul_div_cancel₀ _ (scale_ne b)
end Orbits
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


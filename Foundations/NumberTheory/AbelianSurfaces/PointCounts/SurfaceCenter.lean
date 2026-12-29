import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceCoordinates
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalNormalizer
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicAmbientMeasure

/-! The full central character of the extended section. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.Places Scalar.Cusp Scalar.ArithmeticDiagram
open NumberField Matrix Classical
open scoped NumberField.AdeleRing
noncomputable section

private theorem scalar_square {R : Type} [CommRing R] (g : GSp R) (r : R)
    (h : g.val.1.val = r • (1 : Four R)) : (multiplier _ g).val = r^2 := by
  have law : g.val.1.valᵀ * Matrix.J (Fin 2) R * g.val.1.val =
      (multiplier _ g).val • Matrix.J (Fin 2) R := g.property
  rw [h,Matrix.transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,← sq] at law
  have e := congrFun (congrFun law (Sum.inl 0)) (Sum.inr 0)
  simpa [Matrix.J] using e.symm

private theorem central_scales (g : FiniteG) (cent : g ∈ Subgroup.center FiniteG) (w : Prime) :
    Scales w g := by
  obtain ⟨r,eq⟩ := center_gsp_eq_scalar cent
  have scalar := scalar_square g _ eq
  refine ⟨evAt w r.val,(r.isUnit.map (evAt w)).ne_zero,?_,?_⟩
  · change g.val.1.val.map (evAt w) = _
    rw [eq]
    ext i j
    by_cases e : i = j <;> simp [e]
  · change ‖evAt w (multiplier _ g).val‖ = _
    rw [scalar,map_pow,norm_pow]

theorem scale_identification (g : FiniteG) :
    scale ℚ g = (finiteIdeleNorm ℚ (multiplier _ g) : ℂ) := by
  let x := multiplier _ g
  have eq := Complex.ofRealHom.toMonoidHom.map_finprod_of_preimage_one
    (by intro r hr; exact Complex.ofReal_injective (show (r:ℂ) = ↑(1:ℝ) by simpa using hr))
    (fun w : Prime => ‖x.val w‖)
  change (∏ᶠ w : Prime, weightAt w x) = ↑(∏ᶠ w : Prime, ‖x.val w‖)
  simp only [local_value]
  exact eq.symm

private theorem arch_square (r : (InfiniteAdeleRing ℚ)ˣ) (v : InfinitePlace ℚ) :
    (infiniteRead v r.val)^2 = ((‖r.val v‖^2 : ℝ) : ℂ) := by
  have real : v.IsReal := Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal real
  have val : infiniteRead v r.val = (e (r.val v) : ℂ) :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply real _).symm
  have same : ‖e (r.val v)‖ = ‖r.val v‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal real).norm_map_of_map_zero
      (map_zero e) _
  rw [val,← same,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]

private theorem arch_action (K : Subgroup FiniteG) (f : sections K) (z : Arch ℚ)
    (cent : z ∈ Subgroup.center (Arch ℚ)) (a : Arch ℚ) (b : FiniteG) :
    f.val (point (z*a)) b =
      (infiniteIdeleNorm ℚ (multiplier _ z) : ℂ) * f.val (point a) b := by
  obtain ⟨r,eq⟩ := center_gsp_eq_scalar cent
  let k : Stabilizer ℚ := ⟨z,by
    change Commute z.val.1.val _
    rw [eq]
    exact (Commute.one_left _).smul_left _⟩
  have val : Betti.weight ℚ k = (infiniteIdeleNorm ℚ (multiplier _ z) : ℂ) := by
    rw [weight_scalar k (fun v => infiniteRead v r.val)
      (fun v => (r.isUnit.map (infiniteRead v)).ne_zero)]
    · change _ = (↑‖(multiplier _ z).val‖ : ℂ)
      rw [scalar_square z r.val eq,InfiniteAdeleRing.norm_def,Fintype.prod_unique,
        Fintype.prod_unique,Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace,
        Rat.isReal_infinitePlace.mult_eq_one,pow_one,arch_square]
      change _ = (↑‖(r.val Rat.infinitePlace)^2‖ : ℂ)
      rw [norm_pow]
    · intro v
      have mat : atPlace (infiniteRead v) k.val =
          infiniteRead v r.val • (1 : Four ℂ) := by
        change z.val.1.val.map (infiniteRead v) = _
        rw [eq]
        ext i j
        by_cases e : i = j <;> simp [e]
      rw [compactMatrix,mat,Matrix.smul_mul,Matrix.one_mul]
      rfl
    · intro v
      change infiniteRead v (multiplier _ z).val = _
      rw [scalar_square z r.val eq,map_pow]
  rw [← Subgroup.mem_center_iff.mp cent a,← val]
  simpa only [adelic,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_mul,Prod.snd_mul,mul_one] using
    (adelic_laws K f).2.2 (a,b) k

theorem transport_center (K : Subgroup FiniteG) (P : FiniteG → ℂ)
    (hom : ∀ g ∈ Subgroup.center FiniteG, ∀ b, P (g*b) = scale ℚ g * P b)
    (x y : ℝ) (f : sections K) (ext : f.val = extend x y P) (z : Global ℚ)
    (hz : z ∈ Subgroup.center (Global ℚ)) (g : Global ℚ) :
    adelic K f (z*g) = multiplierNorm ℚ z * adelic K f g := by
  rw [Subgroup.center_prod] at hz
  have finite : z.2 ∈ Subgroup.center FiniteG := hz.2
  have law (b : FiniteG) : ∑ _ : Unit, (1 : ℂ) * P (b * z.2) =
      scale ℚ z.2 * P b := by
    rw [Fintype.sum_unique,one_mul,Subgroup.mem_center_iff.mp finite,hom _ finite]
  have transport := extend_relation (h := P) x y (fun _ : Unit => z.2)
    (fun _ => 1) (scale ℚ z.2) law (point g.1) g.2
  rw [Fintype.sum_unique,one_mul,Subgroup.mem_center_iff.mp finite,← ext,scale_identification] at transport
  change f.val (point (z.1*g.1)) (z.2*g.2) = (↑(_ * _ : ℝ) : ℂ) * f.val (point g.1) g.2
  rw [arch_action K f z.1 hz.1,transport,Complex.ofReal_mul,mul_assoc]

theorem full_center {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (x y : ℝ) (f : sections K)
    (ext : f.val = extend x y (jointValue K L)) (z : Global ℚ)
    (hz : z ∈ Subgroup.center (Global ℚ)) (g : Global ℚ) :
    adelic K f (z*g) = multiplierNorm ℚ z * adelic K f g := by
  refine transport_center K _ ?_ x y f ext z hz g
  intro a ha b
  rw [jointValue,map_mul,readStamp,stamp_scalar K _ ha (central_scales _ ha),mul_assoc]
  rfl

theorem sheet_center {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    [∀ b, Fintype (Sheets K b)] (hc : IsCompact (K : Set FiniteG))
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (r : Address K → ℂ) (x y : ℝ) (f : sections K)
    (ext : f.val = extend x y (sheetValueAt K L r hc)) (z : Global ℚ)
    (hz : z ∈ Subgroup.center (Global ℚ)) (g : Global ℚ) :
    adelic K f (z*g) = multiplierNorm ℚ z * adelic K f g :=
  transport_center K _ (fun a ha => sheet_central K hc L r a ha (central_scales _ ha))
    x y f ext z hz g

open Scalar.Discrete

theorem normalize_reading (K : Subgroup FiniteG) (f : sections K)
    (hc : ∀ z ∈ Subgroup.center (Global ℚ), ∀ g, adelic K f (z*g) = multiplierNorm ℚ z * adelic K f g)
    (live : adelic K f ≠ 0) :
    ∃ Φ : Ambient ℚ → ℂ, Φ ≠ 0 ∧
      ∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) = adelic K f g / multiplierNorm ℚ g := by
  have law : ∀ l ∈ rationalCenter ℚ, ∀ g, adelic K f (l*g) =
      multiplierNorm ℚ l * adelic K f g :=
    fun _ h => descends K f (multiplierNorm ℚ) (multiplierNorm_rat ℚ) hc h
  exact ⟨normalized _ _ _ law,normalized_ne _ _ _ law live,normalized_read _ _ _ law⟩

theorem ambient_reading {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (x y : ℝ) (f : sections K)
    (ext : f.val = extend x y (jointValue K L)) (live : adelic K f ≠ 0) :
    ∃ Φ : Ambient ℚ → ℂ, Φ ≠ 0 ∧
      ∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) = adelic K f g / multiplierNorm ℚ g := by
  exact normalize_reading K f (full_center K L x y f ext) live

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
  [∀ g, Fintype (Sheets K g)] (f : sections K)

def atEndpoint (w : List (Label p bad)) (i : Paths K w) : Global ℚ :=
  (1, endAt K w i)

omit [∀ g, Fintype (Sheets K g)] in
theorem finite_character (b : FiniteG) :
    multiplierNorm ℚ (1,b) = scale ℚ b := by
  change (↑(infiniteIdeleNorm ℚ (multiplier _ 1) *
    finiteIdeleNorm ℚ (multiplier _ b)) : ℂ) = _
  rw [map_one,map_one,one_mul,scale_identification]

include f in
theorem quotient_word (compact : IsCompact (K : Set FiniteG)) (Φ : Ambient ℚ → ℂ)
    (read : ∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) = adelic K f g / multiplierNorm ℚ g)
    (g : Global ℚ) (w : List (Label p bad)) :
    ∑ i, Φ ((atEndpoint K w i)⁻¹ • (QuotientGroup.mk g⁻¹ : Ambient ℚ)) =
      adelic K (actWord K w f) g / (multiplierNorm ℚ g * weight w) := by
  change _ = (actWord K w f).val (point g.1) g.2 / _
  rw [act_expansion,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change Φ (QuotientGroup.mk ((atEndpoint K w i)⁻¹ * g⁻¹)) = _
  rw [← _root_.mul_inv_rev,read,map_mul,atEndpoint,finite_character,history_weight K compact]
  change f.val (point (g.1 * 1)) _ / _ = _
  rw [mul_one,Prod.snd_mul]

theorem quotient_action (compact : IsCompact (K : Set FiniteG)) (Φ : Ambient ℚ → ℂ)
    (read : ∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) = adelic K f g / multiplierNorm ℚ g)
    (g : Global ℚ) (w : List (Label p bad)) (c : Label p bad → ℂ)
    (hit : (actWord K w f).val (point g.1) g.2 = (w.map c).prod * f.val (point g.1) g.2) :
    ∑ i, Φ ((atEndpoint K w i)⁻¹ • (QuotientGroup.mk g⁻¹ : Ambient ℚ)) =
      coefficient c w * Φ (QuotientGroup.mk g⁻¹) := by
  rw [quotient_word K f compact Φ read,read,coefficient,div_mul_div_comm,
    mul_comm (weight w)]
  exact congrArg (· / (multiplierNorm ℚ g * weight w)) hit

theorem quotient_central (compact : IsCompact (K : Set FiniteG)) (Φ : Ambient ℚ → ℂ)
    (read : ∀ g : Global ℚ, Φ (QuotientGroup.mk g⁻¹) = adelic K f g / multiplierNorm ℚ g)
    (c : Label p bad → ℂ) (cent : ∀ v, sectionHecke K (heckeElement ℚ p bad (v,0)) f =
      c (v,0) • f) (q : Ambient ℚ) (v : Good p bad) :
    ∑ i, Φ ((atEndpoint K [(v,0)] i)⁻¹ • q) = coefficient c [(v,0)] * Φ q := by
  induction q using QuotientGroup.induction_on with
  | _ a =>
    have eq : (actWord K [(v,0)] f).val (point (a⁻¹).1) (a⁻¹).2 =
        ([(v,0)].map c).prod * f.val (point (a⁻¹).1) (a⁻¹).2 := by
      rw [act_cons,show actWord K ([] : List (Label p bad)) f = f from rfl,
        cent,List.map_singleton,List.prod_singleton]
      rfl
    simpa only [inv_inv] using quotient_action K f compact Φ read a⁻¹ _ c eq

#print axioms full_center
#print axioms ambient_reading
#print axioms quotient_word
#print axioms quotient_central
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

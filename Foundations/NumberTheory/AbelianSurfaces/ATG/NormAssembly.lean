import Foundations.NumberTheory.AbelianSurfaces.ATG.OrbitAssembly
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain
open scoped NumberField.AdeleRing RestrictedProduct NNReal

abbrev Prime := IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)

theorem local_value (w : Prime) (x : (𝔸ᶠ[ℚ])ˣ) :
    weightAt w x = (‖x.val w‖ : ℂ) := by
  have nz : Valued.v (x.val w) ≠ 0 :=
    left_ne_zero_of_mul ((adelic_inv w x).trans_ne one_ne_zero)
  have l : (WithZero.unzero nz).toAdd = WithZero.log (Valued.v (x.val w)) := by
    generalize Valued.v (x.val w) = z at nz ⊢
    lift z to Multiplicative ℤ using nz
    rw [WithZero.unzero_coe]; rfl
  have q : Ideal.absNorm w.asIdeal = qNorm w := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
    rfl
  rw [weightAt,FinitePlace.norm_def,WithZeroMulInt.toNNReal_neg_apply _ nz,
    NNReal.coe_zpow,Complex.ofReal_zpow,NNReal.coe_natCast,Complex.ofReal_natCast,q,l]

theorem principal_value (a : ℚˣ) :
    finiteNorm ℚ (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ a) = ((|a.val|:ℚ):ℂ)⁻¹ := by
  have formula := NumberField.prod_abs_eq_one a.ne_zero
  rw [Fintype.prod_unique,Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace,
    Rat.isReal_infinitePlace.mult_eq_one,pow_one,Rat.infinitePlace_apply] at formula
  have prod := (inv_eq_of_mul_eq_one_right formula).symm
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at prod
  have mapping := Complex.ofRealHom.toMonoidHom.map_finprod_of_preimage_one
    (by intro r hr; exact Complex.ofReal_injective (show (r:ℂ) = ↑(1:ℝ) by simpa using hr))
    (fun w : Prime => (FinitePlace.equivHeightOneSpectrum.symm w) a.val)
  have target := mapping.symm.trans (congrArg Complex.ofRealHom.toMonoidHom prod)
  simp only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,(show ∀ r : ℝ, Complex.ofRealHom r = (r:ℂ) from fun _ => rfl),
    Complex.ofReal_inv,Complex.ofReal_ratCast,FinitePlace.equivHeightOneSpectrum_symm_apply] at target
  change (∏ᶠ w : Prime, weightAt w (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ a)) = _
  simp only [local_value]
  exact target

theorem scale_central : CentralLaw (scale ℚ) := by
  intro g r sc b
  have nz : (r:ℂ) ≠ 0 := by
    have rn : r ≠ 0 := by
      intro eq
      rw [eq,zero_smul] at sc
      exact (standard ℚ g).ne_zero sc
    exact_mod_cast rn
  have e : scale ℚ (finiteMap ℚ g) =
      (((|(multiplier ℚ g).val| : ℚ):ℂ))⁻¹ := principal_value _
  rw [map_mul,e,scalar_multiplier _ _ sc,abs_of_nonneg (sq_nonneg _),Rat.cast_pow,
    mul_inv_cancel_left₀ (pow_ne_zero 2 nz)]

/-- Each finite projection of the multiplier of a compact subgroup
has norm one. Multiplying by a maximal element proves this exactly. -/
theorem compact_component (K : Subgroup (FinitePart ℚ)) (compact : IsCompact (K : Set (FinitePart ℚ)))
    (w : Prime) (g : FinitePart ℚ) (hg : g ∈ K) : ‖(multiplier _ g).val w‖ = 1 := by
  let r (b : FinitePart ℚ) := ‖(multiplier _ b).val w‖
  have ev : Continuous (fun x : 𝔸ᶠ[ℚ] => x w) :=
    RestrictedProduct.continuous_eval (R := fun v : Prime => v.adicCompletion ℚ)
      (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) (𝓕 := Filter.cofinite) w
  have cm : Continuous (fun b : FinitePart ℚ => (multiplier _ b).val) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  have cr : Continuous r := (ev.comp cm).norm
  obtain ⟨a,ha,max⟩ := compact.exists_isMaxOn ⟨1,K.one_mem⟩ cr.continuousOn
  have one : r 1 = 1 := by
    change ‖(multiplier _ (1 : FinitePart ℚ)).val w‖ = _
    rw [map_one]; exact norm_one
  have mul (a b) : r (a*b) = r a * r b := by
    change ‖(multiplier _ (a*b : FinitePart ℚ)).val w‖ = _
    rw [map_mul]; exact norm_mul ((multiplier _ a).val w) ((multiplier _ b).val w)
  have pos : 0 < r a := zero_lt_one.trans_le (one.symm.le.trans (max K.one_mem))
  have small (u : FinitePart ℚ) (hu : u ∈ K) : r u ≤ 1 := by
    have high : r (a*u) ≤ r a := max (K.mul_mem ha hu)
    rw [mul] at high
    exact le_of_mul_le_mul_left (by simpa using high : r a*r u ≤ r a*1) pos
  refine le_antisymm (small g hg) ?_
  have both : r g * r g⁻¹ = 1 := by rw [← mul,mul_inv_cancel,one]
  exact both.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) (small g⁻¹ (K.inv_mem hg)))

theorem scale_level (K : Subgroup (FinitePart ℚ)) (compact : IsCompact (K : Set (FinitePart ℚ)))
    (g : FinitePart ℚ) (hg : g ∈ K) : scale ℚ g = 1 := by
  change (∏ᶠ w : Prime, weightAt w (multiplier _ g)) = 1
  apply finprod_eq_one_of_forall_eq_one
  intro w
  rw [local_value,compact_component K compact w g hg,Complex.ofReal_one]


variable {I : Type} (K : Subgroup (FinitePart ℚ)) (compact : IsCompact (K : Set (FinitePart ℚ)))
    (t : I → FinitePart ℚ) [∀ i, Fintype (Sheets K (t i))]

def countCharacter (i : I) : ℂ := (sheetCount K t i:ℂ) * scale ℚ (t i)

include compact in
theorem scale_profile : FiniteProfile K t (countCharacter K t) (scale ℚ) := by
  refine ⟨scale_central,fun b k hk => ?_,fun i b => ?_⟩
  · rw [map_mul,scale_level K compact k hk,mul_one]
  · have step (j : Fin (sheetCount K t i)) :
        scale ℚ (b * move K t i j) = scale ℚ b * scale ℚ (t i) := by
      rw [move,map_mul,map_mul,scale_level K compact _ (sheetRep K t i j).property,one_mul]
    simp only [step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,countCharacter]
    ring

include compact in
theorem initial_section {x y : ℝ} (indep : IndependentPair x y) :
    ∃ f : sections K, f.val (point (origin x y)) 1 = 1 ∧
      (∀ b, f.val (point (origin x y)) b = scale ℚ b) ∧
      (∀ i, sectionHecke K (t i) f = countCharacter K t i • f) ∧
      adelic K f ≠ 0 ∧ ∃ J, realizes K f J := by
  obtain ⟨f,atBase,all⟩ := marked_extension K t _ indep (scale_profile K compact t)
  have one : f.val (point (origin x y)) 1 = 1 := by rw [atBase,map_one]
  have nz : adelic K f ≠ 0 := by
    intro e
    have z : f.val (point (origin x y)) 1 = 0 := congrFun e (origin x y,1)
    exact one_ne_zero (one.symm.trans z)
  exact ⟨f,one,congrFun atBase,all,nz,
    section_constituent K f (fun e => nz (by rw [e,map_zero]))⟩

section Surface
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place ℚ))
    [∀ i, Fintype (Sheets K (heckeElement ℚ p bad i))]

theorem count_central (v : Surface.Away ℚ p bad) :
    countCharacter K (heckeElement ℚ p bad) (v,0) = eigenvalues A d bad (v,0) := by
  have := central_singleton K _ (central_commutes p bad v)
  let _ : Unique (Sheets K (heckeElement ℚ p bad (v,0))) :=
    { default := QuotientGroup.mk (1:K)
      uniq := fun _ => Subsingleton.elim _ _ }
  have card : sheetCount K (heckeElement ℚ p bad) (v,0) = 1 :=
    Fintype.card_unique
  rw [countCharacter,card,Nat.cast_one,one_mul,eigenvalues,central_factor A d bad v]

include compact in
/-- One actual nonzero section matches every prescribed central test.
The other two tests of this particular section are its count character. -/
theorem simultaneous_central {x y : ℝ} (indep : IndependentPair x y) :
    ∃ f : sections K, f.val (point (origin x y)) 1 = 1 ∧ adelic K f ≠ 0 ∧
      (∀ v : Surface.Away ℚ p bad,
        sectionHecke K (heckeElement ℚ p bad (v,0)) f = eigenvalues A d bad (v,0) • f) ∧
      (∀ i, sectionHecke K (heckeElement ℚ p bad i) f =
        countCharacter K (heckeElement ℚ p bad) i • f) ∧ ∃ J, realizes K f J := by
  obtain ⟨f,one,_,hits,nz,rep⟩ := initial_section K compact (heckeElement ℚ p bad) indep
  exact ⟨f,one,nz,fun v => (hits (v,0)).trans (by rw [count_central K A d bad]),hits,rep⟩
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceOpen

/-! A common open base for all descended charts and all their overlaps. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Classical
noncomputable section
variable {A : Over (base ℚ)} (a : Atlas A)

theorem triangle_apply {i j : a.I} (h : a.U j ≤ a.U i) (x : a.X j) :
    a.π i (a.arrow h x) = a.π j x := by
  rw [← Scheme.Hom.comp_apply,a.triangle]

theorem arrow_comp {i j k : a.I} (h : a.U j ≤ a.U i) (g : a.U k ≤ a.U j) :
    a.arrow g ≫ a.arrow h = a.arrow (g.trans h) := by
  unfold arrow
  rw [← Spec.map_comp,← a.transition_comp h g]
  rfl

theorem arrow_id (i : a.I) : a.arrow (le_refl (a.U i)) = 𝟙 _ := by
  rw [arrow,a.transition_id]
  exact Spec.map_id _

theorem generic_range {i j : a.I} (h : a.U j ≤ a.U i) (x : base (a.B i)) :
    a.lift i x ∈ Set.range (a.arrow h) ↔ ((a.chart i).hom x).val ∈ a.U j := by
  have eq (y : base (a.B j)) : a.arrow h (a.lift j y) =
      a.lift i ((a.chart i).inv (A.left.homOfLE h ((a.chart j).hom y))) := by
    rw [← Scheme.Hom.comp_apply,a.square]
    rfl
  constructor
  · rintro ⟨z,hz⟩
    have ex : z ∈ Set.range (a.lift j) := by
      apply a.range_lift
      rw [← a.triangle_apply h,hz,← Scheme.Hom.comp_apply,(a.chart_square i).w]
      let w : PrimeSpectrum ℚ :=
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (a.B i))) x
      change Ideal.comap (algebraMap ℤ ℚ) w.asIdeal = ⊥
      rw [Ideal.eq_bot_of_prime w.asIdeal]
      ext r
      change algebraMap ℤ ℚ r = 0 ↔ r = 0
      simp
    obtain ⟨y,rfl⟩ := ex
    rw [eq] at hz
    have same := (a.lift i).isEmbedding.injective hz
    rw [← same,← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    change (A.left.homOfLE h ((a.chart j).hom y)).val ∈ a.U j
    have samePoint := A.left.homOfLE_apply h ((a.chart j).hom y)
    exact samePoint.symm ▸ ((a.chart j).hom y).property
  intro hx
  let z : (a.U j).toScheme := ⟨_,hx⟩
  refine ⟨a.lift j ((a.chart j).inv z),?_⟩
  have ez : (a.chart j).hom ((a.chart j).inv z) = z := by
    rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]; rfl
  rw [eq,ez]
  have he : A.left.homOfLE h z = (a.chart i).hom x :=
    Subtype.ext (A.left.homOfLE_apply h z)
  have ex : (a.chart i).inv ((a.chart i).hom x) = x := by
    rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id]; rfl
  rw [he,ex]

private theorem finite_range {i j : a.I} (h : a.U j ≤ a.U i) :
    IsConstructible (Set.range (a.arrow h)) := by
  rw [← Set.image_univ]
  exact (a.arrow h).isConstructible_image IsConstructible.univ

theorem common_part {i j k l : a.I} (h : a.U j ≤ a.U i) (g : a.U k ≤ a.U i)
    (e : a.U l = a.U j ⊓ a.U k) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : a.X i, d ∉ (a.π i x : PrimeSpectrum ℤ).asIdeal →
      x ∈ Set.range (a.arrow h) → x ∈ Set.range (a.arrow g) →
      x ∈ Set.range (a.arrow ((e.le.trans inf_le_left).trans h)) := by
  let r := (e.le.trans inf_le_left).trans h
  let bad := (Set.range (a.arrow h) ∩ Set.range (a.arrow g)) \
    Set.range (a.arrow r)
  have con : IsConstructible (a.π i '' bad) := (a.π i).isConstructible_image
    (((a.finite_range h).inter (a.finite_range g)).sdiff (a.finite_range r))
  let z : PrimeSpectrum ℤ := ⟨⊥,inferInstance⟩
  have miss : z ∉ a.π i '' bad := by
    rintro ⟨x,⟨⟨hx,hy⟩,no⟩,eq⟩
    obtain ⟨y,rfl⟩ := a.range_lift i x (congrArg PrimeSpectrum.asIdeal eq)
    apply no
    rw [a.generic_range,e]
    exact ⟨(a.generic_range h y).mp hx,(a.generic_range g y).mp hy⟩
  obtain ⟨d,ne,all⟩ := integer_support _ con z rfl miss
  refine ⟨d,ne,fun x good hx hy => ?_⟩
  by_contra none
  exact good (all _ ⟨x,⟨⟨hx,hy⟩,none⟩,rfl⟩)

abbrev Edges := {e : a.I × a.I // a.U e.2 ≤ a.U e.1}
abbrev Meets := {r : a.I × a.I × a.I × a.I //
  a.U r.2.1 ≤ a.U r.1 ∧ a.U r.2.2.1 ≤ a.U r.1 ∧ a.U r.2.2.2 = a.U r.2.1 ⊓ a.U r.2.2.1}

def patch (d : ℤ) (i : a.I) : (a.X i).Opens :=
  a.π i ⁻¹ᵁ (PrimeSpectrum.basicOpen d : Z.Opens)

structure Compatible (d : ℤ) : Prop where
  nz : d ≠ 0
  openMaps : ∀ {i j : a.I} (h : a.U j ≤ a.U i),
    IsOpenImmersion ((a.patch d j).ι ≫ a.arrow h)
  intersections : ∀ {i j k l : a.I} (h : a.U j ≤ a.U i) (g : a.U k ≤ a.U i)
    (e : a.U l = a.U j ⊓ a.U k) (x : a.X i), x ∈ a.patch d i →
    x ∈ Set.range (a.arrow h) → x ∈ Set.range (a.arrow g) →
    x ∈ Set.range (a.arrow ((e.le.trans inf_le_left).trans h))

theorem compatible : ∃ d, a.Compatible d := by
  choose r nr opens using fun i : a.Edges => a.opens_away i.property
  choose s ns meet using fun i : a.Meets => a.common_part i.property.1
    i.property.2.1 i.property.2.2
  let d := (∏ i, r i) * ∏ j, s j
  have shrink (i : a.I) (x : a.X i) (hx : x ∈ a.patch d i) (b : ℤ) (hb : b ∣ d) :
      b ∉ (a.π i x : PrimeSpectrum ℤ).asIdeal := by
    intro h
    obtain ⟨k,eq⟩ := hb
    apply (show d ∉ (a.π i x : PrimeSpectrum ℤ).asIdeal from hx)
    rw [eq]
    exact Ideal.mul_mem_right _ _ h
  refine ⟨d,mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => nr i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ns i)),?_,?_⟩
  · intro i j h
    let e : a.Edges := ⟨(i,j),h⟩
    exact opens e _ (fun x hx => shrink j x hx (r e)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _))
  intro i j k l h g e x hx
  let m : a.Meets := ⟨(i,j,k,l),h,g,e⟩
  exact meet m x (shrink i x hx (s m)
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ m)) _))

#print axioms compatible
#print axioms generic_range
#print axioms common_part
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.Atlas

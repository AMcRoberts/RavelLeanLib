/- Ravel Project, various models
An equivariant affine open immersion descends through finite invariants.
No freeness or averaging, and no restriction on residue characteristics. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalImmersion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory PrimeSpectrum
open scoped Pointwise
noncomputable section
variable {G R S : Type} [Group G] [Finite G] [CommRing R] [CommRing S]
    [MulSemiringAction G R] [MulSemiringAction G S] (f : R →+* S)
    (eq : ∀ (g : G) (a : R), g • f a = f (g • a))

def fixedArrow : FixedPoints.subring R G →+* FixedPoints.subring S G :=
  (f.comp (FixedPoints.subring R G).subtype).codRestrict _
    (fun r g => (eq g r.val).trans (congrArg f (r.property g)))

theorem fixed_bijective (x : FixedPoints.subring R G)
    (b : Function.Bijective (Localization.awayMap f x.val)) :
    Function.Bijective (Localization.awayMap (fixedArrow f eq) x) := by
  have inj := Localization.awayMap_injective_iff.mp b.1
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a ha
    obtain ⟨n,h⟩ := inj a.val (congrArg Subtype.val ha)
    exact ⟨n,Subtype.ext h⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro s
    obtain ⟨a,m,h⟩ := Localization.awayMap_surjective_iff.mp b.2 s.val
    have killed (g : G) : f (g • a - a) = 0 := by
      rw [map_sub,← eq,h,smul_mul',smul_pow',eq,x.property g,s.property g,sub_self]
    choose k hk using fun g => inj _ (killed g)
    let := Fintype.ofFinite G
    let N := Finset.univ.sup k
    have stable (g : G) : g • (x.val ^ N * a) = x.val ^ N * a := by
      have le : k g ≤ N := Finset.le_sup (f := k) (Finset.mem_univ g)
      rw [smul_mul',smul_pow',x.property g,← sub_eq_zero,← mul_sub,
          show N = N-k g+k g from (Nat.sub_add_cancel le).symm,
          pow_add,mul_assoc,hk,mul_zero]
    refine ⟨⟨_,stable⟩,N+m,Subtype.ext ?_⟩
    change f (x.val^N * a) = f x.val ^ (N+m) * s.val
    rw [map_mul,map_pow,h,pow_add,mul_assoc]

include eq in
theorem saturated_range (P : PrimeSpectrum S) (Q : PrimeSpectrum R)
    (e : comap (FixedPoints.subring R G).subtype (comap f P) =
      comap (FixedPoints.subring R G).subtype Q) :
    Q ∈ Set.range (comap f) := by
  obtain ⟨g,h⟩ := (quotient_spectrum G R).2.2 _ _ e
  refine ⟨⟨g • P.asIdeal,P.isPrime.smul g⟩,?_⟩
  apply PrimeSpectrum.ext
  rw [h]
  ext a
  change f a ∈ g • P.asIdeal ↔ a ∈ g • (comap f P).asIdeal
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := g⁻¹),
      ← Ideal.smul_mem_pointwise_smul_iff (a := g⁻¹) (x := a),
      inv_smul_smul,inv_smul_smul,eq]
  rfl

theorem fixed_open [IsOpenImmersion (spectrumArrow f)] :
    IsOpenImmersion (spectrumArrow (fixedArrow f eq)) := by
  apply immersion_of_principal
  intro p
  let q := comap (FixedPoints.subring R G).subtype
  obtain ⟨P,hP⟩ := (quotient_spectrum G S).2.1.surjective p
  let V := q '' Set.range (comap f)
  have sat : q ⁻¹' V = Set.range (comap f) := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro Q ⟨_,⟨a,rfl⟩,e⟩
    exact saturated_range f eq a Q e
  have op : IsOpen V := (quotient_spectrum G R).2.1.isOpen_preimage.mp
    (by change IsOpen (q ⁻¹' V); rw [sat]; exact (spectrumArrow f).isOpenEmbedding.isOpen_range)
  have mem : q (comap f P) ∈ V := Set.mem_image_of_mem _ (Set.mem_range_self _)
  obtain ⟨U,⟨r,rfl⟩,hm,le⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp (op.mem_nhds mem)
  refine ⟨r,?_,fixed_bijective f eq r (principal_bijective f r.val ?_)⟩
  · rw [← hP]; exact hm
  · intro Q hQ
    rw [← sat]
    exact le (show q Q ∈ basicOpen r from hQ)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

import Foundations.NumberTheory.AbelianSurfaces.ATG.Readback

/-! Finite incidence matrices for the rational surface problem. Columns
are the actual frame and finite-adelic points touched by the chosen rows.
Different finite tests need no common enumeration or chosen auxiliary basis. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG

open Scalar Scalar.Betti Scalar.ArithmeticDiagram Matrix AlgebraicGeometry
open Classical
open scoped CategoryTheory.MonObj
noncomputable section

variable {F I : Type} [Field F] [NumberField F]

def sites (U : Finset (FormalRow F)) : Finset (Site F) :=
  U.biUnion (fun x => x.support)

def restrictRow (D : Finset (Site F)) : FormalRow F →ₗ[ℂ] (↥D → ℂ) :=
  LinearMap.pi fun i => Finsupp.lapply i.val

def sparse (D : Finset (Site F)) (U : Finset (FormalRow F)) : Matrix (↥U) (↥D) ℂ :=
  fun r j => r.val j.val

theorem restrict_span (U : Finset (FormalRow F)) (x : FormalRow F)
    (D : Finset (Site F)) (cover : sites (insert x U) ⊆ D) :
    restrictRow D x ∈ Submodule.span ℂ (restrictRow D '' (U : Set (FormalRow F))) ↔
      x ∈ Submodule.span ℂ (U : Set (FormalRow F)) := by
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨y,hy,eq⟩
    have sub : Submodule.span ℂ (U : Set (FormalRow F)) ≤
        Finsupp.supported ℂ ℂ (D : Set (Site F)) := by
      apply Submodule.span_le.mpr
      intro z hz
      exact (Finsupp.mem_supported ℂ z).mpr fun i hi =>
        cover (Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem hz,hi⟩)
    have same : y = x := by
      ext i
      by_cases h : i ∈ D
      · exact congrFun eq ⟨i,h⟩
      have ny : i ∉ y.support := fun hi => h ((Finsupp.mem_supported ℂ y).mp (sub hy) hi)
      have nx : i ∉ x.support :=
        fun hi => h (cover (Finset.mem_biUnion.mpr ⟨x,Finset.mem_insert_self _ _,hi⟩))
      exact (Finsupp.notMem_support_iff.mp ny).trans (Finsupp.notMem_support_iff.mp nx).symm
    exact same ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem sparse_rank (D : Finset (Site F)) (U : Finset (FormalRow F)) :
    (sparse D U).rank =
      Module.finrank ℂ ↥(Submodule.span ℂ (restrictRow D '' (U : Set (FormalRow F)))) := by
  rw [Matrix.rank_eq_finrank_span_row]
  have rows : Set.range (sparse D U).row = restrictRow D '' (U : Set (FormalRow F)) := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r.val,r.property,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨⟨r,hr⟩,rfl⟩
  rw [rows]

/-- Use identical columns before and after adjoining the marked point. -/
def rankIncrease (U : Finset (FormalRow F)) (x : FormalRow F) : Prop :=
  let D := sites (insert x U)
  (sparse D U).rank < (sparse D (insert x U)).rank

theorem rankIncrease_iff (U : Finset (FormalRow F)) (x : FormalRow F) :
    rankIncrease U x ↔ x ∉ Submodule.span ℂ (U : Set (FormalRow F)) := by
  let D := sites (insert x U)
  change (sparse D U).rank < (sparse D (insert x U)).rank ↔ _
  rw [sparse_rank,sparse_rank,Finset.coe_insert,Set.image_insert_eq,
    ← restrict_span U x D (Finset.Subset.refl _)]
  constructor
  · intro less mem
    rw [Submodule.span_insert_eq_span mem] at less
    exact lt_irrefl _ less
  · intro outside
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (Submodule.span_mono (Set.subset_insert _ _)) ?_
    exact fun le => outside (le (Submodule.subset_span (Set.mem_insert _ _)))

variable (K : Subgroup (FinitePart F)) (t : I → FinitePart F)
    [∀ i, Fintype (Sheets K (t i))] (c : I → ℂ)

theorem signed_test (z : FrameOrbit F) (b : FinitePart F) :
    (∀ U : Finset (FormalRow F), (∀ r ∈ U, Test K t c r) →
      rankIncrease U (atPoint z b)) ↔ FiniteTables K t c z b := by
  rw [tables_iff,Survives]
  simp only [rankIncrease_iff]

section RationalSurface

variable (L : Subgroup (FinitePart ℚ)) (compact : IsCompact (L : Set (FinitePart ℚ)))
    (opened : IsOpen (L : Set (FinitePart ℚ)))
    (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place ℚ))

/-- The local sheet sets are finite at a compact open level. -/
abbrev localSheets (g : FinitePart ℚ) : Fintype (Sheets L g) :=
  @Fintype.ofFinite _ (sheets_finite L g compact opened)

/-- The algebraic part at a rational level. The only search variables
on the left are a frame and a finite adele. The rank tests use all good
places, keeping one fixed marked evaluation throughout. -/
theorem rational_incidence :
    let _ : ∀ i, Fintype (Sheets L (heckeElement ℚ p bad i)) :=
      fun i => localSheets L compact opened (heckeElement ℚ p bad i)
    (∃ z b, ∀ U : Finset (FormalRow ℚ),
      (∀ r ∈ U, Test L (heckeElement ℚ p bad) (eigenvalues A d bad) r) →
        rankIncrease U (atPoint z b)) ↔
      ∃ f : sections L, adelic L f ≠ 0 ∧ (∃ J, realizes L f J) ∧
        ∀ i m z b, ∑ r, f.val z (b * path L (heckeElement ℚ p bad) i m r) =
          eigenvalues A d bad i ^ m * f.val z b := by
  intro inst
  rw [← algebraic_surface_criterion]
  exact exists_congr fun z => exists_congr fun b => signed_test _ _ _ z b
end RationalSurface
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


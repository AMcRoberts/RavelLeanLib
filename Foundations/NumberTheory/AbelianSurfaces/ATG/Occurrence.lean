import Foundations.NumberTheory.AbelianSurfaces.ATG.Hecke

/-! Formal sparse rows of rational descent, level, frame change, and
all indexed Hecke words. Only algebraic equations enter this construction. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Matrix NumberField
noncomputable section
variable {F : Type} [Field F] [NumberField F]

abbrev Site (F : Type) [Field F] [NumberField F] := FrameOrbit F × FinitePart F
abbrev FormalRow (F : Type) [Field F] [NumberField F] := Site F →₀ ℂ

def atPoint (z : FrameOrbit F) (b : FinitePart F) : FormalRow F :=
  Finsupp.single (z,b) 1

variable {S : Type} (K : Subgroup (FinitePart F)) (t : S → FinitePart F)
  [∀ s, Fintype (Sheets K (t s))] (c : S → ℂ)

/-- Labelled translates are summed after following the ordered paths. -/
def heckeRow (i : S) (m : ℕ) (z : FrameOrbit F) (b : FinitePart F) : FormalRow F :=
  (∑ r, atPoint z (b * path K t i m r)) - c i ^ m • atPoint z b

inductive Test : FormalRow F → Prop
  | rational (g : Rational F) (a : Arch F) (b : FinitePart F) :
    Test (atPoint (point (archMap F g*a)) (finiteMap F g*b) - atPoint (point a) b)
  | level (z : FrameOrbit F) (b k : FinitePart F) (hk : k ∈ K) :
    Test (atPoint z (b*k) - atPoint z b)
  | change (x y : FrameOrbit F) (D : InfinitePlace F → Plane) (m : ℂ)
      (frame : ∀ v, y.val.1 v = x.val.1 v * D v) (factor : y.val.2 = x.val.2*m)
      (b : FinitePart F) :
    Test (atPoint y b - (m^3 / (∏ v, (D v).det^2)) • atPoint x b)
  | hecke (i : S) (m : ℕ) (z : FrameOrbit F) (b : FinitePart F) :
    Test (heckeRow K t c i m z b)

/-- One fixed marked evaluation must survive every finite combination.
The rows used in a certificate can involve different places and depths. -/
def Survives (z : FrameOrbit F) (b : FinitePart F) : Prop :=
  ∀ T : Finset (FormalRow F), (∀ r ∈ T, Test K t c r) →
    atPoint z b ∉ Submodule.span ℂ (T : Set (FormalRow F))

def relations : Submodule ℂ (FormalRow F) :=
  Submodule.span ℂ {r | Test K t c r}

theorem survives_iff (z : FrameOrbit F) (b : FinitePart F) :
    Survives K t c z b ↔ atPoint z b ∉ relations K t c := by
  constructor
  · intro pass mem
    obtain ⟨T,sub,hit⟩ := Submodule.mem_span_finite_of_mem_span mem
    exact pass T (fun _ h => sub h) hit
  · intro miss T ht mem
    exact miss (Submodule.span_mono (fun r hr => ht r hr) mem)

def unroll (L : FormalRow F →ₗ[ℂ] ℂ) (z : FrameOrbit F) (b : FinitePart F) :=
  L (atPoint z b)

def readRow (f : FrameOrbit F → FinitePart F → ℂ) : FormalRow F →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun x : Site F => f x.1 x.2)

theorem read_at (f : FrameOrbit F → FinitePart F → ℂ) (z : FrameOrbit F) (b : FinitePart F) :
    readRow f (atPoint z b) = f z b := by
  simp only [readRow,atPoint,Finsupp.linearCombination_single,one_smul]

theorem section_of_rows (L : FormalRow F →ₗ[ℂ] ℂ)
    (h : relations K t c ≤ LinearMap.ker L) :
    ∃ f : sections K, f.val = unroll L ∧ ∀ i, sectionHecke K (t i) f = c i • f := by
  have zero {r : FormalRow F} (hr : Test K t c r) : L r = 0 :=
    LinearMap.mem_ker.mp (h (Submodule.subset_span hr))
  have ok : unroll L ∈ sections K := by
    refine ⟨fun g a b => ?_,fun z b k hk => ?_,fun x y D m frame factor b => ?_⟩
    · have e := zero (.rational g a b)
      rw [map_sub,sub_eq_zero] at e
      exact e
    · have e := zero (.level z b k hk)
      rw [map_sub,sub_eq_zero] at e
      exact e
    · have e := zero (.change x y D m frame factor b)
      rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
      exact e
  let f : sections K := ⟨unroll L,ok⟩
  refine ⟨f,rfl,fun i => (powers K t i f (c i)).mpr (fun m =>
    ⟨indexed_rank K t i m,fun z b => ?_⟩)⟩
  have e := zero (.hecke i m z b)
  rw [heckeRow,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at e
  exact e

theorem rows_of_section (f : sections K)
    (hf : ∀ i, sectionHecke K (t i) f = c i • f) :
    relations K t c ≤ LinearMap.ker (readRow f.val) := by
  apply Submodule.span_le.mpr
  intro r hr
  apply LinearMap.mem_ker.mpr
  change Test K t c r at hr
  cases hr with
  | rational g a b =>
    rw [map_sub,read_at,read_at,sub_eq_zero]
    exact f.property.1 g a b
  | level z b k hk =>
    rw [map_sub,read_at,read_at,sub_eq_zero]
    exact f.property.2.1 z b k hk
  | change x y D m frm factor b =>
    rw [map_sub,map_smul,read_at,read_at,smul_eq_mul,sub_eq_zero]
    exact f.property.2.2 x y D m frm factor b
  | hecke i m z b =>
    simp only [heckeRow,map_sub,map_sum,map_smul,read_at,smul_eq_mul,sub_eq_zero]
    exact ((powers K t i f (c i)).mp (hf i) m).2 z b

theorem marked_iff (z : FrameOrbit F) (b : FinitePart F) :
    Survives K t c z b ↔
      ∃ f : sections K, f.val z b ≠ 0 ∧ ∀ i, sectionHecke K (t i) f = c i • f := by
  rw [survives_iff]
  constructor
  · intro good
    obtain ⟨L,live,kill⟩ := Submodule.exists_le_ker_of_notMem good
    obtain ⟨f,ef,eig⟩ := section_of_rows K t c L kill
    exact ⟨f,by rw [ef]; exact live,eig⟩
  · rintro ⟨f,live,eig⟩ mem
    exact live ((read_at f.val z b).symm.trans (LinearMap.mem_ker.mp (rows_of_section K t c f eig mem)))

theorem algebraic_occurrence :
    (∃ z b, Survives K t c z b) ↔
    ∃ f : sections K, adelic K f ≠ 0 ∧
      (∀ i, sectionHecke K (t i) f = c i • f) ∧ ∃ J, realizes K f J := by
  constructor
  · rintro ⟨z,b,h⟩
    obtain ⟨f,live,eig⟩ := (marked_iff K t c z b).mp h
    have nf : f ≠ 0 := by intro e; rw [e] at live; exact live rfl
    exact ⟨f,fun e => nf (adelic_injective K (e.trans (map_zero _).symm)),eig,
      section_constituent K f nf⟩
  · rintro ⟨f,nz,eig,_⟩
    obtain ⟨g,h⟩ := Function.ne_iff.mp nz
    exact ⟨point g.1,g.2,(marked_iff K t c _ _).mpr ⟨f,h,eig⟩⟩

/-- Each finite table is allowed to be a different solution. Only the same
marked evaluation and the prescribed coefficients are shared. -/
def FiniteTables (z : FrameOrbit F) (b : FinitePart F) : Prop :=
  ∀ T : Finset (FormalRow F), (∀ r ∈ T, Test K t c r) →
    ∃ a : FrameOrbit F → FinitePart F → ℂ, a z b = 1 ∧ ∀ r ∈ T, readRow a r = 0

theorem tables_iff (z : FrameOrbit F) (b : FinitePart F) :
    FiniteTables K t c z b ↔ Survives K t c z b := by
  constructor
  · intro tests T valid mem
    obtain ⟨a,one,h⟩ := tests T valid
    have kill : Submodule.span ℂ (T : Set (FormalRow F)) ≤ LinearMap.ker (readRow a) :=
      Submodule.span_le.mpr (fun r hr => LinearMap.mem_ker.mpr (h r hr))
    have zero := LinearMap.mem_ker.mp (kill mem)
    rw [read_at,one] at zero
    exact one_ne_zero zero
  · intro pass T valid
    obtain ⟨f,live,eig⟩ := (marked_iff K t c z b).mp pass
    let w : sections K := (f.val z b)⁻¹ • f
    have hw (i : S) : sectionHecke K (t i) w = c i • w := by
      rw [show w = (f.val z b)⁻¹ • f from rfl,map_smul,eig,smul_comm]
    refine ⟨w.val,inv_mul_cancel₀ live,fun r hr => ?_⟩
    exact LinearMap.mem_ker.mp (rows_of_section K t c w hw (Submodule.subset_span (valid r hr)))

/-- A section is obstructed at a mark precisely when a finite linear
combination of the actual equations recovers that mark. -/
theorem obstruction_iff (z : FrameOrbit F) (b : FinitePart F) :
    (∀ f : sections K, (∀ i, sectionHecke K (t i) f = c i • f) → f.val z b = 0) ↔
    ∃ T : Finset (FormalRow F), (∀ r ∈ T, Test K t c r) ∧
      atPoint z b ∈ Submodule.span ℂ (T : Set (FormalRow F)) := by
  have absent : (∀ f : sections K, (∀ i, sectionHecke K (t i) f = c i • f) → f.val z b = 0) ↔
      ¬ Survives K t c z b := by
    rw [marked_iff]
    constructor
    · rintro all ⟨f,ne,eig⟩
      exact ne (all f eig)
    · intro fail f eig
      exact not_not.mp (fun ne => fail ⟨f,ne,eig⟩)
  rw [absent,Survives]
  push Not
  rfl

open AlgebraicGeometry
open scoped CategoryTheory.MonObj
section Arithmetic
variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place F))
    [∀ i, Fintype (Sheets K (heckeElement F p bad i))]

/-- At the standard three operators, use precisely the readings of the
surface. A single section realizes the local equations at every good
place, or each possible mark has a finite obstruction. -/
theorem surface_tables :
    (∃ z b, FiniteTables K (heckeElement F p bad)
      (Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad))) z b) ↔
    ∃ f : sections K, adelic K f ≠ 0 ∧
      (∀ i, sectionHecke K (heckeElement F p bad i) f =
        Surface.readings A d.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad)
           (Surface.coefficientEmbedding p) i • f) ∧
      ∃ J, realizes K f J := by
  rw [Surface.readings_recovered,← algebraic_occurrence]
  exact exists_congr fun z => exists_congr fun b => tables_iff _ _ _ z b

/-- A finite alphabet of unweighted scalar outputs at one frame cannot
supply a nonzero central value. This does not exclude weighted outputs. -/
theorem no_finite_table_value (v : Surface.Away F p bad) (f : sections K)
    (eig : ∀ i, sectionHecke K (heckeElement F p bad i) f =
      Surface.readings A d.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad)
        (Surface.coefficientEmbedding p) i • f)
    (z : FrameOrbit F) (b : FinitePart F) (nz : f.val z b ≠ 0) :
    Set.Infinite (Set.range (f.val z)) := by
  have he := eig (v,0)
  rw [← Surface.readings_recovered] at he
  have inj := central_injective A d bad K v f he z b nz
  exact (Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨k,rfl⟩
    exact ⟨_,rfl⟩)
end Arithmetic
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


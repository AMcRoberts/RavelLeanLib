import Foundations.NumberTheory.AbelianSurfaces.ATG.Occurrence

/-! A finite-column test on the actual Hecke rows. The same family of
columns must be used for all finite sets of equations. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Matrix
open Classical
noncomputable section

variable {F I : Type} [Field F] [NumberField F]
variable (K : Subgroup (FinitePart F)) (t : I → FinitePart F)
  [∀ i, Fintype (Sheets K (t i))] (c : I → ℂ)
  {n : ℕ} (u : Fin n → FrameOrbit F → FinitePart F → ℂ)

/-- Evaluate a formal row on a finite family of functions. -/
def sample (r : FormalRow F) : Fin n → ℂ := fun j => readRow (u j) r

def samples (U : Finset (FormalRow F)) : Matrix (↥U) (Fin n) ℂ :=
  fun r => sample u r.val

def imageSpan (U : Finset (FormalRow F)) :=
  Submodule.span ℂ (sample u '' (U : Set (FormalRow F)))

theorem samples_rank (U : Finset (FormalRow F)) :
    (samples u U).rank = Module.finrank ℂ ↥(imageSpan u U) := by
  rw [Matrix.rank_eq_finrank_span_row]
  have e : Set.range (samples u U).row = sample u '' (U : Set (FormalRow F)) := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r.val,r.property,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨⟨r,hr⟩,rfl⟩
  rw [e]
  rfl

/-- A strict rank increase is exactly survival of the chosen evaluation. -/
theorem samples_strict (U : Finset (FormalRow F)) (x : FormalRow F) :
    (samples u U).rank < (samples u (insert x U)).rank ↔ sample u x ∉ imageSpan u U := by
  rw [samples_rank,samples_rank]
  have e : imageSpan u (insert x U) =
      Submodule.span ℂ (insert (sample u x) (sample u '' (U : Set (FormalRow F)))) := by
    rw [imageSpan,Finset.coe_insert,Set.image_insert_eq]
  rw [e]
  constructor
  · intro lt mem
    rw [Submodule.span_insert_eq_span mem] at lt
    exact lt_irrefl _ lt
  · intro no
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (Submodule.span_mono (Set.subset_insert _ _)) ?_
    exact fun le => no (le (Submodule.subset_span (Set.mem_insert _ _)))

def RankTest (z : FrameOrbit F) (b : FinitePart F) : Prop :=
  ∀ U : Finset (FormalRow F), (∀ r ∈ U, Test K t c r) →
    (samples u U).rank < (samples u (insert (atPoint z b) U)).rank

/-- A single finite subset of the actual test rows spans all the rows
on these columns. It is independent of the chosen evaluation. -/
theorem common_tests :
    ∃ U : Finset (FormalRow F), (∀ r ∈ U, Test K t c r) ∧
      ∀ r, Test K t c r → sample u r ∈ imageSpan u U := by
  obtain ⟨B,sub,spans⟩ := finite_tests (R := ℂ) (sample u '' {r | Test K t c r})
  have exists_preimage (b : ↥B) : ∃ r, Test K t c r ∧ sample u r = b.val :=
    sub b.property
  choose p good image using exists_preimage
  let U := Finset.univ.image p
  refine ⟨U,?_,?_⟩
  · intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact good j
  · intro r hr
    obtain ⟨coeff,eq⟩ := spans _ ⟨r,hr,rfl⟩
    rw [← eq]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨p j,Finset.mem_image_of_mem _ (Finset.mem_univ j),image j⟩

theorem all_marks :
    ∃ U : Finset (FormalRow F), (∀ r ∈ U, Test K t c r) ∧
      ∀ z b, RankTest K t c u z b ↔
        (samples u U).rank < (samples u (insert (atPoint z b) U)).rank := by
  obtain ⟨U,valid,span⟩ := common_tests K t c u
  refine ⟨U,valid,fun z b => ⟨fun pass => pass U valid,?_⟩⟩
  intro h V hv
  rw [samples_strict] at h ⊢
  have le : imageSpan u V ≤ imageSpan u U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    exact span r (hv r hr)
  exact fun mem => h (le mem)

def combineRows (a : Fin n → ℂ) : FormalRow F →ₗ[ℂ] ℂ :=
  ∑ j, a j • readRow (u j)

theorem pairing (a : Fin n → ℂ) (r : FormalRow F) :
    combineRows u a r = a ⬝ᵥ sample u r := by
  simp [combineRows,LinearMap.sum_apply,dotProduct,sample]

theorem simultaneous (z : FrameOrbit F) (b : FinitePart F) (pass : RankTest K t c u z b) :
    ∃ a : Fin n → ℂ, combineRows u a (atPoint z b) ≠ 0 ∧
      relations K t c ≤ LinearMap.ker (combineRows u a) := by
  obtain ⟨U,good,span⟩ := common_tests K t c u
  obtain ⟨L,live,kill⟩ := Submodule.exists_le_ker_of_notMem
    ((samples_strict u U (atPoint z b)).mp (pass U good))
  let a := fun j => L (Pi.single j 1)
  have rep (r : FormalRow F) : combineRows u a r = L (sample u r) := by
    have e : ∀ x : Fin n → ℂ, a ⬝ᵥ x = L x := by
      intro x
      conv_rhs => rw [show x = ∑ j, x j • (Pi.single j 1 : Fin n → ℂ) by
        ext k; simp [Finset.sum_apply,Pi.single_apply]]
      simp [map_sum,map_smul,dotProduct,a,mul_comm]
    rw [pairing,e]
  refine ⟨a,by rwa [rep],Submodule.span_le.mpr ?_⟩
  intro r hr
  rw [SetLike.mem_coe,LinearMap.mem_ker,rep]
  exact LinearMap.mem_ker.mp (kill (span _ hr))

theorem singleton_rank (f : sections K) (eig : ∀ i, sectionHecke K (t i) f = c i • f)
    (z : FrameOrbit F) (b : FinitePart F) (live : f.val z b ≠ 0) :
    RankTest K t c (fun _ : Fin 1 => f.val) z b := by
  intro U valid
  rw [samples_strict]
  have h : imageSpan (fun _ : Fin 1 => f.val) U ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r,hr,rfl⟩
    change sample (fun _ : Fin 1 => f.val) r = 0
    funext j
    exact LinearMap.mem_ker.mp (rows_of_section K t c f eig
      (Submodule.subset_span (valid r hr)))
  intro mem
  have eq : sample (fun _ : Fin 1 => f.val) (atPoint z b) = 0 := h mem
  have zero := congrFun eq 0
  exact live ((read_at f.val z b).symm.trans zero)

theorem combine_unroll (a : Fin n → ℂ) (z : FrameOrbit F) (b : FinitePart F) :
    unroll (combineRows u a) z b = ∑ j, a j * u j z b := by
  simp only [unroll,pairing,dotProduct,sample,read_at]

/-- Every column and every linear combination has the designated central
character. None of the central equations need to be supplied as tests. -/
theorem combination_central (p : ℕ) (bad : Finset (Surface.Place F))
    (g : Fin n → ReducedColumn p bad) (a : Fin n → ℂ) (v : Surface.Away F p bad)
    (z : FrameOrbit F) (b : FinitePart F) :
    let h := unroll (combineRows (fun j => expandColumn p bad (g j)) a)
    h z (b * heckeElement F p bad (v,0)) = (((Surface.placesNorm F p bad v : ℂ)^2)⁻¹) * h z b := by
  simp only [combine_unroll,expand_central,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem combination_reading (p : ℕ) (bad : Finset (Surface.Place F))
    (g : Fin n → ReducedColumn p bad) (a : Fin n → ℂ) (b : FinitePart F) :
    (fun z => unroll (combineRows (fun j => expandColumn p bad (g j)) a) z b) ∈
      analyticReadings F := by
  have eq : (fun z => unroll (combineRows (fun j => expandColumn p bad (g j)) a) z b) =
      ∑ j, a j • (fun z => expandColumn p bad (g j) z b) := by
    funext z
    simp only [combine_unroll,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (expand_analytic p bad (g j) b)

open AlgebraicGeometry
open scoped CategoryTheory.MonObj
section Surface
variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] {p : ℕ} [Fact p.Prime]
    (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place F))
    [∀ i, Fintype (Sheets K (heckeElement F p bad i))]

abbrev select (i : Surface.Away F p bad × Fin 2) : Surface.Away F p bad × Fin 3 :=
  (i.1,i.2.succ)

/-- Only the trace and middle readings remain at each place. -/
def TwoTests : Prop :=
  ∃ (m : ℕ) (g : Fin m → ReducedColumn p bad) (z : FrameOrbit F) (b : FinitePart F),
    RankTest K (fun i => heckeElement F p bad (select bad i))
      (fun i => Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad)) (select bad i))
      (fun j => expandColumn p bad (g j)) z b

theorem surface_rank :
    TwoTests K A d bad ↔
    ∃ f : analyticSections K, adelic K f.val ≠ 0 ∧
      (∀ i, sectionHecke K (heckeElement F p bad i) f.val =
        Surface.readings A d.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad)
          (Surface.coefficientEmbedding p) i • f.val) ∧ ∃ J, realizes K f.val J := by
  rw [← Surface.readings_recovered]
  constructor
  · rintro ⟨m,g,z,b,pass⟩
    obtain ⟨a,mark,kill⟩ := simultaneous _ _ _ _ _ _ pass
    obtain ⟨f,read,eqn⟩ := section_of_rows _ _ _ _ kill
    have nf : f ≠ 0 := by
      intro e
      apply mark
      change unroll _ z b = 0
      rw [← read,e]
      rfl
    have analytic : f ∈ analyticSections K := by
      intro b
      rw [read]
      exact combination_reading p bad g a b
    refine ⟨⟨f,analytic⟩,fun e => nf (adelic_injective K (e.trans (map_zero _).symm)),
      ?_,section_constituent K f nf⟩
    rintro ⟨v,i⟩
    change sectionHecke K (heckeElement F p bad (v,i)) f = _ • f
    refine Fin.cases ?_ (fun j => eqn (v,j)) i
    apply Subtype.ext
    funext y x
    rw [central_translate K _ (central_commutes p bad v),central_read]
    change f.val y _ = _ * f.val y x
    rw [read]
    exact combination_central p bad g a v y x
  · rintro ⟨f,live,eig,_⟩
    obtain ⟨g,eg⟩ := column_descent p bad f.val.val f.property
      (fun v => (normalized_center_iff A d bad K v f.val).mp (eig (v,0)))
    obtain ⟨x,nz⟩ := Function.ne_iff.mp live
    refine ⟨1,fun _ => g,point x.1,x.2,?_⟩
    simp only [eg]
    exact singleton_rank _ _ _ f.val (fun i => eig (select bad i)) _ _ nz
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.ATG


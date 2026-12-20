import Implementation.Substitutions.SourceMTRealization
import Foundations.Substitutions.Geometry.GammaCarrierClosure

/-! The arithmetic closure carrier, independently of ambient approximation. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

def sourceLocalizedGroup (p : SourceData) : AddSubgroup (QCoordinateState p.rel.length) := by
  let S := betaLocalizedReturnCarrier p.ring p.sigma (finAlphabetTable p.N) p.weight
  have hzero : (0 : QCoordinateState p.rel.length) ∈ S := zero_mem_betaLocalizedReturnCarrier _ _ _ _
  have hsub : ∀ q r, q ∈ S → r ∈ S → q-r ∈ S := fun _ _ hq hr =>
    betaLocalizedReturnCarrier_sub_mem _ _ _ _
      p.weightTransport p.nonErasing hq hr
  exact {
    carrier := S
    zero_mem' := hzero
    neg_mem' := by
      intro q hq
      have h : (0 : QCoordinateState p.rel.length)-q ∈ S := hsub 0 q hzero hq
      rwa [zero_sub] at h
    add_mem' := by
      intro q r hq hr
      have hneg : -r ∈ S := by
        have h : (0 : QCoordinateState p.rel.length)-r ∈ S := hsub 0 r hzero hr
        rwa [zero_sub] at h
      have h : q- -r ∈ S := hsub q (-r) hq hneg
      rwa [sub_neg_eq_add] at h }

noncomputable def sourceArithmeticEmbedding (p : SourceData) :
    QCoordinateState p.rel.length →+ sourceRelativeMTTarget p where
  toFun q := ⟨sourceGammaTranslation p q,
    Foundations.Spectral.RationalLyapunov.powerBasisStableProjection_kernel p.domain p.law _⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · change powerBasisStableProjection p.domain
        (fun i => ((0 : QCoordinateState p.rel.length) i : ℝ)) = 0
      simp only [Pi.zero_apply,Rat.cast_zero]
      change powerBasisStableProjection p.domain (0 : Fin p.rel.length → ℝ) = 0
      exact map_zero _
    · funext i
      change Foundations.Spectral.BetaPrimary.mk _ _ 0 = 0
      exact map_zero _
  map_add' q r := by
    apply Subtype.ext
    apply Prod.ext
    · change powerBasisStableProjection p.domain (fun i => ((q+r) i : ℝ)) = _
      have he : (fun i => ((q+r) i : ℝ)) = (fun i => (q i : ℝ))+(fun i => (r i : ℝ)) := by
        funext i
        simp
      rw [he,map_add]
      rfl
    · funext i
      let pr := (betaPrimes p.ring).get i
      change mk pr _ (fun j => ((q+r) j : ℚ_[pr])) = _
      have he : (fun j => ((q+r) j : ℚ_[pr])) =
          (fun j => (q j : ℚ_[pr]))+(fun j => (r j : ℚ_[pr])) := by
        funext j
        simp
      rw [he,map_add]
      rfl

noncomputable def sourceArithmeticSubgroup (p : SourceData) : AddSubgroup (sourceRelativeMTTarget p) :=
  (sourceLocalizedGroup p).map (sourceArithmeticEmbedding p)

noncomputable def sourceArithmeticClosure (p : SourceData) : AddSubgroup (sourceRelativeMTTarget p) :=
  (sourceArithmeticSubgroup p).topologicalClosure

abbrev sourceArithmeticTarget (p : SourceData) : Type := sourceArithmeticClosure p

theorem sourceArithmeticClosure_closed (p : SourceData) :
    IsClosed (sourceArithmeticClosure p : Set (sourceRelativeMTTarget p)) :=
  AddSubgroup.isClosed_topologicalClosure _

instance sourceArithmeticTarget_proper (p : SourceData) :
    ProperSpace (sourceArithmeticTarget p) :=
  ProperSpace.of_isClosed (sourceArithmeticClosure_closed p)

theorem sourceArithmeticEmbedding_mem (p : SourceData)
    {q : QCoordinateState p.rel.length} (hq : q ∈ sourceLocalizedGroup p) :
    sourceArithmeticEmbedding p q ∈ sourceArithmeticClosure p :=
  AddSubgroup.le_topologicalClosure _ ⟨q,hq,rfl⟩

theorem sourceMTPoint_memArithmeticClosure (p : SourceData)
    (x : Foundations.Substitutions.Dynamics.StrandLattice (Fin p.N))
    (hx : x ∈ Foundations.Substitutions.Dynamics.SubstitutionRecurrence.returnLattice p.sigma) :
    (⟨sourceMTPoint p x,sourceMTPoint_stable_kernel p x⟩ : sourceRelativeMTTarget p) ∈
      sourceArithmeticClosure p := by
  let q := rationalizeZVector p.rel.length (sourceWeightedBase p x)
  have hq : q ∈ sourceLocalizedGroup p := by
    refine ⟨0,x,?_,?_⟩
    · exact hx
    · rfl
  have he : (sourceArithmeticEmbedding p q).val = sourceMTPoint p x := by
    rw [sourceMTPoint_formula]
    apply Prod.ext
    · change powerBasisStableProjection p.domain (fun i => (q i : ℝ)) = _
      congr 1
    · funext i
      let pr := (betaPrimes p.ring).get i
      change Foundations.Spectral.BetaPrimary.mk pr _ (fun j => (q j : ℚ_[pr])) =
        Foundations.Spectral.BetaPrimary.mk pr _ _
      congr 1
  have hh := sourceArithmeticEmbedding_mem p hq
  have he' : sourceArithmeticEmbedding p q =
      (⟨sourceMTPoint p x,sourceMTPoint_stable_kernel p x⟩ : sourceRelativeMTTarget p) :=
    Subtype.ext he
  rwa [he'] at hh

theorem sourceMTPiece_memArithmeticClosure (p : SourceData) (b : Fin p.N)
    (z : sourceRelativeMTTarget p) (hz : z.val ∈ sourceMTPieces p b) :
    z ∈ sourceArithmeticClosure p := by
  let S : Set (sourceMTTarget p) :=
    Subtype.val '' (sourceArithmeticClosure p : Set (sourceRelativeMTTarget p))
  have hclosed : IsClosed S :=
    (sourceStableKernel_closed p).isClosedMap_subtype_val _ (sourceArithmeticClosure_closed p)
  have hbase : sourceMTPoint p '' Foundations.Substitutions.Dynamics.ExactQCarrier.exactQ p.sigma b ⊆ S := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨⟨sourceMTPoint p v,sourceMTPoint_stable_kernel p v⟩,
      sourceMTPoint_memArithmeticClosure p v
        (GammaLastChild.exactQ_mem_returnLattice p.nonErasing p.prefixReturns hv),rfl⟩
  change z.val ∈ closure (sourceMTPoint p '' Foundations.Substitutions.Dynamics.ExactQCarrier.exactQ p.sigma b) at hz
  obtain ⟨w,hw,he⟩ := closure_minimal hbase hclosed hz
  have hzw : w = z := Subtype.ext he
  rwa [hzw] at hw

theorem sourceGammaTranslation_memArithmeticClosure (p : SourceData)
    (qb : QCoordinateState p.rel.length × Fin p.N) (hqb : qb ∈ sourceGamma p) :
    sourceArithmeticEmbedding p qb.1 ∈ sourceArithmeticClosure p :=
  sourceArithmeticEmbedding_mem p hqb.1

theorem sourceTranslatedPiece_memArithmeticClosure (p : SourceData)
    (qb : QCoordinateState p.rel.length × Fin p.N) (hqb : qb ∈ sourceGamma p)
    (z : sourceRelativeMTTarget p)
    (hz : z.val ∈ Foundations.RauzyTiling.translatedTile (sourceMTPieces p qb.2)
      (sourceGammaTranslation p qb.1)) : z ∈ sourceArithmeticClosure p := by
  obtain ⟨x,hx,he⟩ := hz
  let xr : sourceRelativeMTTarget p := ⟨x,sourceMTPieces_subset_stableKernel p qb.2 hx⟩
  have hxr := sourceMTPiece_memArithmeticClosure p qb.2 xr hx
  have htr := sourceGammaTranslation_memArithmeticClosure p qb hqb
  have hsum : z = xr+sourceArithmeticEmbedding p qb.1 := Subtype.ext he
  rw [hsum]
  exact (sourceArithmeticClosure p).add_mem hxr htr

/-- The exact positive-shift argument; there is no approximation or
number-field hypothesis in this closure identity. -/
theorem positive_image_closure_of_shifts
    {Q G : Type*} [AddCommGroup Q] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (S : AddSubgroup Q) (f : Q →+ G) (value : Q →+ ℝ)
    (e : ℕ → Q) (he : ∀ n, e n ∈ S)
    (hcontract : Filter.Tendsto (fun n => f (e n)) Filter.atTop (nhds 0))
    (hexpand : Filter.Tendsto (fun n => value (e n)) Filter.atTop Filter.atTop) :
    closure (f '' {q | q ∈ S ∧ 0 ≤ value q}) = closure (f '' (S : Set Q)) := by
  apply Set.Subset.antisymm
  · exact closure_mono (Set.image_mono (fun _ h => h.1))
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨q,hq,rfl⟩
    have hp : ∀ᶠ n in Filter.atTop, q+e n ∈ {q | q ∈ S ∧ 0 ≤ value q} := by
      filter_upwards [hexpand.eventually_ge_atTop (-value q)] with n hn
      exact ⟨S.add_mem hq (he n),by rw [map_add]; linarith⟩
    have ht : Filter.Tendsto (fun n => f (q+e n)) Filter.atTop (nhds (f q)) := by
      simpa only [map_add,add_zero] using Filter.Tendsto.add tendsto_const_nhds hcontract
    exact mem_closure_of_tendsto ht (hp.mono (fun _ hn => Set.mem_image_of_mem f hn))

/-- A-grade ambient upgrade; not assumed in the arithmetic carrier. -/
def SourceArithmeticAmbientUpgrade : Prop :=
  ∀ p : SourceData, sourceArithmeticClosure p = ⊤

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

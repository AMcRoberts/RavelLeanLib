import Implementation.Substitutions.ParryMTRealization
import Foundations.Substitutions.Geometry.GammaCarrierClosure

/-! The arithmetic closure carrier, independently of ambient approximation. -/
namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization

def parryLocalizedGroup (p : ParrySourceParam) : AddSubgroup (QCoordinateState p.1.length) := by
  let S := betaLocalizedReturnCarrier (parrySchema.basis () () p)
    (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight
  have hzero : (0 : QCoordinateState p.1.length) ∈ S := zero_mem_betaLocalizedReturnCarrier _ _ _ _
  have hsub : ∀ q r, q ∈ S → r ∈ S → q-r ∈ S := fun _ _ hq hr =>
    betaLocalizedReturnCarrier_sub_mem _ _ _ _
      (p.derived_weightTransport () ()) (p.derived_nonErasing () ()) hq hr
  exact {
    carrier := S
    zero_mem' := hzero
    neg_mem' := by
      intro q hq
      have h : (0 : QCoordinateState p.1.length)-q ∈ S := hsub 0 q hzero hq
      rwa [zero_sub] at h
    add_mem' := by
      intro q r hq hr
      have hneg : -r ∈ S := by
        have h : (0 : QCoordinateState p.1.length)-r ∈ S := hsub 0 r hzero hr
        rwa [zero_sub] at h
      have h : q- -r ∈ S := hsub q (-r) hq hneg
      rwa [sub_neg_eq_add] at h }

noncomputable def parryArithmeticEmbedding (p : ParrySourceParam) :
    QCoordinateState p.1.length →+ parryRelativeMTTarget p where
  toFun q := ⟨parryGammaTranslation p q,
    Foundations.Spectral.RationalLyapunov.powerBasisStableProjection_kernel p.domain p.law _⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · change powerBasisStableProjection p.domain
        (fun i => ((0 : QCoordinateState p.1.length) i : ℝ)) = 0
      simp only [Pi.zero_apply,Rat.cast_zero]
      change powerBasisStableProjection p.domain (0 : Fin p.1.length → ℝ) = 0
      exact map_zero _
    · funext i
      change mk _ _ 0 = 0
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
      let pr := (betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i
      change mk pr _ (fun j => ((q+r) j : ℚ_[pr])) = _
      have he : (fun j => ((q+r) j : ℚ_[pr])) =
          (fun j => (q j : ℚ_[pr]))+(fun j => (r j : ℚ_[pr])) := by
        funext j
        simp
      rw [he,map_add]
      rfl

noncomputable def parryArithmeticSubgroup (p : ParrySourceParam) : AddSubgroup (parryRelativeMTTarget p) :=
  (parryLocalizedGroup p).map (parryArithmeticEmbedding p)

noncomputable def parryArithmeticClosure (p : ParrySourceParam) : AddSubgroup (parryRelativeMTTarget p) :=
  (parryArithmeticSubgroup p).topologicalClosure

abbrev parryArithmeticTarget (p : ParrySourceParam) : Type := parryArithmeticClosure p

theorem parryArithmeticClosure_closed (p : ParrySourceParam) :
    IsClosed (parryArithmeticClosure p : Set (parryRelativeMTTarget p)) :=
  AddSubgroup.isClosed_topologicalClosure _

instance parryArithmeticTarget_proper (p : ParrySourceParam) :
    ProperSpace (parryArithmeticTarget p) :=
  ProperSpace.of_isClosed (parryArithmeticClosure_closed p)

theorem parryArithmeticEmbedding_mem (p : ParrySourceParam)
    {q : QCoordinateState p.1.length} (hq : q ∈ parryLocalizedGroup p) :
    parryArithmeticEmbedding p q ∈ parryArithmeticClosure p :=
  AddSubgroup.le_topologicalClosure _ ⟨q,hq,rfl⟩

theorem parryMTPoint_memArithmeticClosure (p : ParrySourceParam)
    (x : Foundations.Substitutions.Dynamics.StrandLattice (Fin p.scan.N)) :
    (⟨parryMTPoint p x,parryMTPoint_stable_kernel p x⟩ : parryRelativeMTTarget p) ∈
      parryArithmeticClosure p := by
  let q := rationalizeZVector p.1.length (parryWeightedBase p x)
  have hq : q ∈ parryLocalizedGroup p := by
    refine ⟨0,x,?_,?_⟩
    · rw [p.derived_returnLattice () ()]; trivial
    · rfl
  have he : (parryArithmeticEmbedding p q).val = parryMTPoint p x := by
    rw [parryMTPoint_formula]
    apply Prod.ext
    · change powerBasisStableProjection p.domain (fun i => (q i : ℝ)) = _
      congr 1
    · funext i
      let pr := (betaPrimes ⟨p.1.length,p.1.map Neg.neg⟩).get i
      change mk pr _ (fun j => (q j : ℚ_[pr])) = mk pr _ _
      congr 1
  have hh := parryArithmeticEmbedding_mem p hq
  have he' : parryArithmeticEmbedding p q =
      (⟨parryMTPoint p x,parryMTPoint_stable_kernel p x⟩ : parryRelativeMTTarget p) :=
    Subtype.ext he
  rwa [he'] at hh

theorem parryMTPiece_memArithmeticClosure (p : ParrySourceParam) (b : Fin p.scan.N)
    (z : parryRelativeMTTarget p) (hz : z.val ∈ parryMTPieces p b) :
    z ∈ parryArithmeticClosure p := by
  let S : Set (parryMTTarget p) :=
    Subtype.val '' (parryArithmeticClosure p : Set (parryRelativeMTTarget p))
  have hclosed : IsClosed S :=
    (parryStableKernel_closed p).isClosedMap_subtype_val _ (parryArithmeticClosure_closed p)
  have hbase : (parryBoundary p).nativeQRealization.qImage b ⊆ S := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨⟨parryMTPoint p v,parryMTPoint_stable_kernel p v⟩,
      parryMTPoint_memArithmeticClosure p v,rfl⟩
  change z.val ∈ closure ((parryBoundary p).nativeQRealization.qImage b) at hz
  obtain ⟨w,hw,he⟩ := closure_minimal hbase hclosed hz
  have hzw : w = z := Subtype.ext he
  rwa [hzw] at hw

theorem parryGammaTranslation_memArithmeticClosure (p : ParrySourceParam)
    (qb : QCoordinateState p.1.length × Fin p.scan.N) (hqb : qb ∈ parryGamma p) :
    parryArithmeticEmbedding p qb.1 ∈ parryArithmeticClosure p :=
  parryArithmeticEmbedding_mem p hqb.1

theorem parryTranslatedPiece_memArithmeticClosure (p : ParrySourceParam)
    (qb : QCoordinateState p.1.length × Fin p.scan.N) (hqb : qb ∈ parryGamma p)
    (z : parryRelativeMTTarget p)
    (hz : z.val ∈ Foundations.RauzyTiling.translatedTile (parryMTPieces p qb.2)
      (parryGammaTranslation p qb.1)) : z ∈ parryArithmeticClosure p := by
  obtain ⟨x,hx,he⟩ := hz
  let xr : parryRelativeMTTarget p := ⟨x,parryMTPieces_subset_stableKernel p qb.2 hx⟩
  have hxr := parryMTPiece_memArithmeticClosure p qb.2 xr hx
  have htr := parryGammaTranslation_memArithmeticClosure p qb hqb
  have hsum : z = xr+parryArithmeticEmbedding p qb.1 := Subtype.ext he
  rw [hsum]
  exact (parryArithmeticClosure p).add_mem hxr htr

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
def ParryArithmeticAmbientUpgrade : Prop :=
  ∀ p : ParrySourceParam, parryArithmeticClosure p = ⊤

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

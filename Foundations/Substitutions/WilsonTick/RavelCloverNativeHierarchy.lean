import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTransportCost

/-! # Passing from native Wilson data to the public hierarchy

The phase average identifies the lattice limits, whereas the spectral
axis and one-point function are read in the selected phase. These two
interfaces have different quantifiers. No existence of such a realization
is asserted in this file.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace
open Bands.Wordwise
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {c : ℝ}

abbrev model (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (hm : StrictMono m) :=
  refineWilsonMesh (family g slope) m hm

abbrev traceTags {W : WilsonFamily g} (T : Hierarchy W) (n : ℕ) : Fin n → T.Tag :=
  fun _ => ⟨4,T.centeredTrace⟩

/-- Correlation data to be realized by the same hierarchy. The one-point
condition is a condition on the continuation, before taking its boundary. -/
structure Identifies (T : Hierarchy (model g slope m hm)) (D : Answers)
    (ρ : Measure ℝ) (c : ℝ) : Prop where
  mixture : ∀ n (v : Fin n → Bands.Token), ∀ᵐ x : Points n,
    x ∈ WilsonFamily.separated n →
      (∫ i, T.correlation (some i) (T.project ∘ v) x ∂T.phaseMeasure) =
        Bands.Wordwise.extend D v x
  one : ∀ z space, T.continuation (traceTags T 1) z space = 0
  pair : ∀ r : ℝ, 0 < r →
    T.continuation (traceTags T 2) (Hierarchy.imaginaryTimes (Hierarchy.timePair r))
      (Hierarchy.spatialPoints (Hierarchy.timePair r)) =
        (c:ℂ)^2 * timeTube ρ ![-((r/2:ℝ):ℂ)*Complex.I,((r/2:ℝ):ℂ)*Complex.I]

variable {D : Answers} {T : Hierarchy (model g slope m hm)}

theorem transfer_words (recon : T.Reconstructed) (ident : Identifies T D ρ c)
    (all : (model g slope m hm).Converges o (fun v => Bands.Wordwise.extend D v)) :
    (model g slope m hm).Converges o (fun v => T.correlation none (T.project ∘ v)) := by
  intro n v t
  obtain ⟨fit,row,mesh,vol⟩ := all n v t
  refine ⟨fit,row,mesh,?_⟩
  have eq : (∫ x, t x * T.correlation none (T.project ∘ v) x) =
      ∫ x, t x * Bands.Wordwise.extend D v x := by
    apply integral_congr_ae
    filter_upwards [ident.mixture n v] with x h
    by_cases z : t x = 0
    · simp only [z,zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    rw [← recon.mixture (T.project ∘ v) x sep,h sep]
  rw [eq]
  exact vol

theorem selected_center (recon : T.Reconstructed) (ident : Identifies T D ρ c) :
    Wick.Centered T := by
  intro f
  have h := recon.boundary (traceTags T 1) (fun _ => 0)
    (fun i j hij => by omega) (fun _ => f)
  simp only [ident.one,zero_mul,integral_zero] at h
  have z := tendsto_nhds_unique h tendsto_const_nhds
  simpa [FieldSystem.vacuumExpectation,FieldSystem.vector,traceTags,List.ofFn_succ] using z

theorem selected_read (R : CloverSplit.Represents G ρ)
    (recon : T.Reconstructed) (ident : Identifies T D ρ c)
    {r : ℝ} (rp : 0 < r) :
    T.traceTwo r = ((c^2 * G r : ℝ) : ℂ) := by
  obtain ⟨cut,_,_,_,read,_,_,tube,_⟩ := R
  have order : StrictMono (fun i => YangMills.time ((Hierarchy.timePair r).ofLp i)) := by
    intro i j h
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    change -(r/2) < r/2
    linarith
  change T.correlation (some T.selected) (traceTags T 2) (Hierarchy.timePair r) = _
  rw [← recon.root _ _ order,ident.pair r rp,tube _ _ (half_pos rp) (half_pos rp),
    traceState_gram,add_halves,read r rp,Complex.ofReal_mul,Complex.ofReal_pow]

theorem nonfree (hg : g.IsSimple) (R : CloverSplit.Represents G ρ)
    (recon : T.Reconstructed) (ident : Identifies T D ρ c)
    (law : UVRead (fun t => c^2*G t) (target g)) : T.TraceTest := by
  refine (Wick.trace_test_iff hg T).mpr ⟨selected_center recon ident,?_⟩
  have h := (Complex.continuous_ofReal.tendsto _).comp law
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r rp
  rw [selected_read R recon ident (show 0 < r from rp),Complex.real_smul]
  exact Complex.ofReal_mul _ _

theorem properties (hg : g.IsSimple) (R : CloverSplit.Represents G ρ)
    (all : (model g slope m hm).Converges o (fun v => Bands.Wordwise.extend D v))
    (recon : T.Reconstructed) (ope : T.OperatorProductExpansion)
    (ident : Identifies T D ρ c) (law : UVRead (fun t => c^2*G t) (target g)) :
    T.Properties o :=
  ⟨transfer_words recon ident all,recon,ope,nonfree hg R recon ident law⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.properties


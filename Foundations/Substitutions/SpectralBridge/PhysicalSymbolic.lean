import Foundations.Substitutions.Dynamics.CoreTheorems

/-! ## Geometry of the signed boundary return -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a)

abbrev Words := Space σ.img
abbrev Hull := PhysicalTiling σ.img ℓ

def readWord (T : Hull σ ℓ) : Words σ :=
  ⟨(canonicalEncode T).val.label,(canonicalEncode T).val.legal⟩

def start (T : Hull σ ℓ) := (canonicalEncode T).val.endpoint 0

include pos in
theorem recover (T : Hull σ ℓ) :
    actualPhysical σ.img ℓ pos (readWord σ ℓ T) (start σ ℓ T) = T := by
  let C := (canonicalEncode T).val
  have eq : physicalConfiguration σ.img ℓ pos (readWord σ ℓ T) (start σ ℓ T) = C := by
    apply Configuration.ext
    · rfl
    · exact (endpoints_unique C.label ℓ (C.endpoint 0) C.endpoint rfl C.length_eq).symm
  change (Quotient.mk _ (physicalConfiguration σ.img ℓ pos (readWord σ ℓ T)
    (start σ ℓ T)) : Hull σ ℓ) = _
  rw [eq]
  exact canonicalDecode_encode T

theorem start_bounds (T : Hull σ ℓ) :
    start σ ℓ T ≤ 0 ∧ 0 < start σ ℓ T + ℓ ((readWord σ ℓ T).val 0) := by
  have h := (canonicalEncode T).property
  unfold OwnsZero at h
  rw [(canonicalEncode T).val.length_eq] at h
  exact h

theorem decode (u : Words σ) (r : ℝ) (hr : r ≤ 0) (hp : 0 < r + ℓ (u.val 0)) :
    let T := actualPhysical σ.img ℓ pos u r
    readWord σ ℓ T = u ∧ start σ ℓ T = r := by
  let C := physicalConfiguration σ.img ℓ pos u r
  have zero : C.endpoint 0 = r := endpoint_zero _ _ _
  have owns : OwnsZero C 0 := by
    unfold OwnsZero
    rw [C.length_eq,zero]
    exact ⟨hr,hp⟩
  let d : CanonicalEncoding σ.img ℓ := ⟨C,owns⟩
  change readWord σ ℓ (canonicalDecode d) = u ∧ start σ ℓ (canonicalDecode d) = r
  constructor
  · apply Subtype.ext
    exact congrArg (fun c : CanonicalEncoding σ.img ℓ => c.val.label) (canonicalEncode_decode d)
  · exact (congrArg (fun c : CanonicalEncoding σ.img ℓ => c.val.endpoint 0)
      (canonicalEncode_decode d)).trans zero

/-- Repoint by any signed number of letters, using the exact elapsed time. -/
theorem repoint (u : Words σ) (r : ℝ) (k : ℤ) :
    (physicalFlow σ.img ℓ).act (endpoint ℓ u.val 0 k) (actualPhysical σ.img ℓ pos u r) =
      actualPhysical σ.img ℓ pos (shift σ.img k u) r := by
  have e : endpoint ℓ u.val r k + -endpoint ℓ u.val 0 k = r := by
    cases k with
    | ofNat k => simp [endpoint,add_assoc]
    | negSucc k => simp [endpoint,sub_eq_add_neg,add_assoc]
  have h := physical_translation_after_repoint σ.img ℓ pos (toWord σ.img u) r
    (-endpoint ℓ u.val 0 k) k
  rw [show endpoint ℓ (toWord σ.img u).label r k + -endpoint ℓ u.val 0 k = r from e] at h
  exact h.symm

theorem unit_time (u : Words σ) (k : ℤ) :
    endpoint (fun _ => 1) u.val 0 k = (k : ℝ) := by
  have h := endpoints_unique u.val (fun _ => (1 : ℝ)) 0 (fun z => (z : ℝ))
    (Int.cast_zero) (fun z => by rw [Int.cast_add,Int.cast_one])
  exact (congrFun h k).symm

theorem unit_cut (T : Hull σ (fun _ => 1)) (k : ℤ) :
    let U := (physicalFlow σ.img (fun _ => 1)).act (k:ℝ) T
    readWord σ (fun _ => 1) U = shift σ.img k (readWord σ (fun _ => 1) T) ∧
    start σ (fun _ => 1) U = start σ (fun _ => 1) T := by
  let u := readWord σ (fun _ => 1) T
  let r := start σ (fun _ => 1) T
  have h := repoint σ (fun _ => 1) (fun _ => one_pos) u r k
  rw [unit_time,recover] at h
  have bounds := start_bounds σ (fun _ => 1) T
  dsimp only
  rw [h]
  exact decode σ (fun _ => 1) (fun _ => one_pos) _ r bounds.1 bounds.2


abbrev UnitHull := Hull σ (fun _ => 1)
abbrev clock := Set.Ioc (-1:ℝ) 0
abbrev read := readWord σ (fun _ => 1)

def phase (T : UnitHull σ) : clock :=
  ⟨start σ (fun _ => 1) T,neg_lt_iff_pos_add.mpr (start_bounds σ (fun _ => 1) T).2,
    (start_bounds σ (fun _ => 1) T).1⟩

def decodePair (p : Words σ × clock) : UnitHull σ :=
  actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) p.1 p.2.val

theorem encode_pair (p : Words σ × clock) :
    (read σ (decodePair σ p),phase σ (decodePair σ p)) = p := by
  obtain ⟨u,r⟩ := p
  have h := decode σ (fun _ => 1) (fun _ => one_pos) u r.val r.property.2
    (neg_lt_iff_pos_add.mp r.property.1)
  exact Prod.ext h.1 (Subtype.ext h.2)

theorem pair_read (T : UnitHull σ) : decodePair σ (read σ T,phase σ T) = T :=
  recover σ (fun _ => 1) (fun _ => one_pos) T

theorem read_measurable : Measurable (read σ) ∧ Measurable (phase σ) := by
  have : StandardBorelSpace (Words σ) :=
    (legalLabels_closed σ.img).measurableSet.standardBorel
  have : StandardBorelSpace clock := measurableSet_Ioc.standardBorel
  have : CompactSpace (UnitHull σ) := physical_source_compact _ _ (fun _ => one_pos)
  have : TopologicalSpace.MetrizableSpace (UnitHull σ) :=
    HullObservables.hull_metrizable (fun _ => one_pos)
  have c : Continuous (decodePair σ) :=
    (actualPhysical_continuous σ.img (fun _ => 1) (fun _ => one_pos)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have inj : Function.Injective (decodePair σ) :=
    Function.LeftInverse.injective (f := decodePair σ) (g := fun T => (read σ T,phase σ T))
      (encode_pair σ)
  have m : Measurable (fun T => (read σ T,phase σ T)) := by
    apply (c.measurable.measurableEmbedding inj).measurable_comp_iff.mp
    have e : decodePair σ ∘ (fun T => (read σ T,phase σ T)) = id := funext (pair_read σ)
    rw [e]
    exact measurable_id
  exact ⟨m.fst,m.snd⟩
end
end Ravel.Suspension

/-! ## Compact orbits of an isometric representation -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

section MetricFacts
variable {H I : Type*} [NormedAddCommGroup H]

theorem finite_net (f : I → H) (h : TotallyBounded (Set.range f))
    (ε : ℝ) (pos : 0 < ε) : ∃ S : Set I, S.Finite ∧ ∀ t, ∃ s ∈ S, ‖f t - f s‖ < ε := by
  classical
  obtain ⟨k,sub,fin,cover⟩ := totallyBounded_iff_subset.mp h _ (Metric.dist_mem_uniformity pos)
  choose g hg using (show ∀ y : k, ∃ i, f i = y.val from fun y => sub y.property)
  have : Finite k := fin
  refine ⟨Set.range g,Set.finite_range _,fun t => ?_⟩
  have h' := cover ⟨t,rfl⟩
  simp only [Set.mem_iUnion] at h'
  obtain ⟨y,hy,d⟩ := h'
  refine ⟨_,⟨⟨y,hy⟩,rfl⟩,?_⟩
  rw [hg,← dist_eq_norm]
  exact d

theorem by_net (f : I → H)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set H, S.Finite ∧ ∀ i, ∃ y ∈ S, ‖f i - y‖ < ε) :
    TotallyBounded (Set.range f) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε pos
  obtain ⟨S,fin,hit⟩ := h ε pos
  refine ⟨S,fin,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,hy,near⟩ := hit i
  simp only [Set.mem_iUnion]
  exact ⟨y,hy,by rw [Metric.mem_ball,dist_eq_norm]; exact near⟩

theorem tb_dom {E : Type*} [NormedAddCommGroup E] (f : I → H) (g : I → E)
    (hg : TotallyBounded (Set.range g)) (C : ℝ) (pos : 0 < C)
    (bd : ∀ t s, ‖f t - f s‖ ≤ C * ‖g t - g s‖) : TotallyBounded (Set.range f) := by
  apply by_net
  intro ε hε
  obtain ⟨S,fin,h⟩ := finite_net g hg (ε/C) (div_pos hε pos)
  refine ⟨f '' S,fin.image _,fun t => ?_⟩
  obtain ⟨s,hs,lt⟩ := h t
  exact ⟨_,⟨s,hs,rfl⟩,(bd t s).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ pos).mp lt))⟩

variable [CompleteSpace H] {G : Type*} [Group G] [InnerProductSpace ℂ H]

def AP (P : SpectralProfile G H) (x : H) := TotallyBounded (Set.range fun t => P.action t x)

theorem ap_add (P : SpectralProfile G H) {x y : H} (hx : AP P x) (hy : AP P y) :
    AP P (x+y) := by
  have cx := (TotallyBounded.closure hx).isCompact_of_isClosed isClosed_closure
  have cy := (TotallyBounded.closure hy).isCompact_of_isClosed isClosed_closure
  have c := (cx.prod cy).image (continuous_fst.add continuous_snd)
  apply c.totallyBounded.subset
  rintro _ ⟨t,rfl⟩
  exact ⟨(P.action t x,P.action t y),⟨subset_closure ⟨t,rfl⟩,subset_closure ⟨t,rfl⟩⟩,
    (map_add _ _ _).symm⟩

theorem ap_closed (P : SpectralProfile G H) : IsClosed {x | AP P x} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  apply by_net
  intro ε hε
  have half := half_pos hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx _ half
  obtain ⟨S,fin,q⟩ := finite_net (fun t => P.action t y) hy _ half
  refine ⟨(fun t => P.action t y) '' S,fin.image _,fun t => ?_⟩
  obtain ⟨s,hs,e⟩ := q t
  refine ⟨_,⟨s,hs,rfl⟩,?_⟩
  have dx : ‖P.action t x - P.action t y‖ < ε / 2 := by
    rw [← map_sub,P.norm_preserving,← dist_eq_norm]
    exact d
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.action t y) _).trans_lt
    ((add_lt_add dx e).trans_eq (add_halves ε))

theorem ap_of_mem (P : SpectralProfile G H) (x : H)
    (mem : x ∈ (Submodule.span ℂ {v | P.IsEigenfunction v}).topologicalClosure) : AP P x := by
  have sub : (Submodule.span ℂ {v | P.IsEigenfunction v} : Set H) ⊆ {v | AP P v} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_,χ,nχ,hχ⟩ := hv
      have cp := (isCompact_sphere (0 : ℂ) 1).image
        (continuous_id.smul (continuous_const (y := v)))
      apply cp.totallyBounded.subset
      rintro _ ⟨t,rfl⟩
      have unit := nχ t
      exact ⟨χ t,by rw [Metric.mem_sphere,dist_zero_right,unit],(hχ t).symm⟩
    | zero =>
      change AP P 0
      simp only [AP,map_zero]
      exact Set.finite_range_const.totallyBounded
    | add a b _ _ ha hb => exact ap_add P ha hb
    | smul c y _ h =>
      have cp := (TotallyBounded.closure h).isCompact_of_isClosed isClosed_closure
      have image := cp.image (continuous_const.smul (continuous_id (X := H)) :
        Continuous (fun z => c • z))
      apply image.totallyBounded.subset
      rintro _ ⟨t,rfl⟩
      exact ⟨P.action t y,subset_closure ⟨t,rfl⟩,(map_smul _ _ _).symm⟩
  exact closure_minimal sub (ap_closed P) mem

theorem pure_ap (P : SpectralProfile G H) (pure : PureDiscreteSpectra P) (x : H) : AP P x :=
  ap_of_mem P x (pure x)
end MetricFacts
end
end Ravel.Suspension

/-! ## The symbolic action as a factor of integer translations -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n)

def shiftRep (ν : Measure (Words σ))
    (keep : ∀ k : ℤ, MeasurePreserving (shift σ.img k) ν ν) :
    SpectralProfile (Multiplicative ℤ) (Lp ℂ 2 ν) where
  action k := Lp.compMeasurePreservingₗ ℂ _ (keep k.toAdd)
  action_one := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shift σ.img 0) _ v = v
    have e : shift σ.img 0 = id := funext fun x => Subtype.ext (funext fun i =>
      congrArg x.val (add_zero i))
    simp only [e,Lp.compMeasurePreserving_id_apply]
  action_mul := by
    intro s t
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shift σ.img (s*t).toAdd) _ v =
      Lp.compMeasurePreserving (shift σ.img s.toAdd) _
        (Lp.compMeasurePreserving (shift σ.img t.toAdd) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have e : shift σ.img (s*t).toAdd = shift σ.img t.toAdd ∘ shift σ.img s.toAdd := by
      funext x
      apply Subtype.ext
      funext i
      exact congrArg x.val ((add_assoc i s.toAdd t.toAdd).symm.trans (add_right_comm i s.toAdd t.toAdd))
    simp only [e]
  norm_preserving := fun _ v => Lp.norm_compMeasurePreserving v _

abbrev unitFlow := physicalFlow σ.img (fun _ => 1)
variable (μ : Measure (UnitHull σ))
    (inv : ∀ t, MeasurePreserving ((unitFlow σ).act t) μ μ)

def law := μ.map (read σ)
theorem preserves_read : MeasurePreserving (read σ) μ (law σ μ) :=
  ⟨(read_measurable σ).1,rfl⟩

include inv in
theorem shift_invariant (k : ℤ) : MeasurePreserving (shift σ.img k) (law σ μ) (law σ μ) := by
  have m := (shift_continuous σ.img k).measurable
  have e : shift σ.img k ∘ read σ = read σ ∘ (unitFlow σ).act (k:ℝ) :=
    funext fun x => (unit_cut σ x k).1.symm
  refine ⟨m,?_⟩
  rw [law,Measure.map_map m (read_measurable σ).1,e,
    ← Measure.map_map (read_measurable σ).1 (inv _).measurable,(inv _).map_eq]

theorem lift_shift (v : Lp ℂ 2 (law σ μ)) (k : Multiplicative ℤ) :
    Lp.compMeasurePreserving (read σ) (preserves_read σ μ)
      ((shiftRep σ (law σ μ) (shift_invariant σ μ inv)).action k v) =
    (flowProfile (unitFlow σ) μ inv).action (Multiplicative.ofAdd (k.toAdd:ℝ))
      (Lp.compMeasurePreserving (read σ) (preserves_read σ μ) v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving (shift σ.img k.toAdd) _ v) =
    Lp.compMeasurePreserving ((unitFlow σ).act (k.toAdd:ℝ)) _ (Lp.compMeasurePreserving _ _ v)
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  have eq : shift σ.img k.toAdd ∘ read σ = read σ ∘ (unitFlow σ).act (k.toAdd:ℝ) :=
    funext fun x => (unit_cut σ x k.toAdd).1.symm
  simp only [eq]

theorem to_shift (pure : PureDiscreteSpectra (flowProfile (unitFlow σ) μ inv)) :
    PureDiscreteSpectra (shiftRep σ (law σ μ) (shift_invariant σ μ inv)) := by
  apply pureDiscrete_of_compact_orbits
  intro v
  apply subset_closure
  apply Submodule.subset_span
  let E := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (read σ) (preserves_read σ μ)
  let Z := shiftRep σ (law σ μ) (shift_invariant σ μ inv)
  change TotallyBounded (Set.range fun k => Z.action k v)
  apply (totallyBounded_image_iff E.isometry.isUniformInducing).mp
  apply (pure_ap _ pure (E v)).subset
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  exact ⟨_,(lift_shift σ μ inv v k).symm⟩
end
end Ravel.Suspension

/-! ## From integer translates to the whole real orbit -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] (F : Foundations.FiniteAdelicCarrier.Executable.RealFlow Y)
    (μ : Measure Y) (inv : ∀ t, MeasurePreserving (F.act t) μ μ)

def integerRep : SpectralProfile (Multiplicative ℤ) (Lp ℂ 2 μ) where
  action k := (flowProfile F μ inv).action (Multiplicative.ofAdd (k.toAdd:ℝ))
  action_one := by
    change (flowProfile F μ inv).action (Multiplicative.ofAdd ((0:ℤ):ℝ)) = _
    rw [Int.cast_zero]
    exact (flowProfile F μ inv).action_one
  action_mul := by
    intro s t
    rw [show (s*t).toAdd = s.toAdd + t.toAdd from rfl,Int.cast_add]
    exact (flowProfile F μ inv).action_mul _ _
  norm_preserving k v := (flowProfile F μ inv).norm_preserving _ v

open SpectralBridge.AlmostPeriodicFlow
variable [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ]
    (cont : ∀ t, Continuous (F.act t)) (orbits : ∀ y, Continuous fun t => F.act t y)

include cont orbits in
theorem continuous_ap (f : C(Y,ℂ)) (h : AP (integerRep F μ inv) (cls μ f)) :
    AP (flowProfile F μ inv) (cls μ f) := by
  let P := flowProfile F μ inv
  let Z := integerRep F μ inv
  let x := cls μ f
  let B := Set.Icc (0:ℝ) 1
  let g (t : ℝ) := P.action (Multiplicative.ofAdd t) x
  have cg : Continuous g := by
    have e : g = fun t => cls μ (move F cont t f) :=
      funext fun t => action_cls F cont μ inv t f
    rw [e]
    exact orbit_continuous F cont μ orbits f

  have rb : TotallyBounded (Set.range fun t : B => g t.val) :=
    (isCompact_range (cg.comp continuous_subtype_val)).totallyBounded
  have plus (s t : ℝ) : g (s+t) = P.action (Multiplicative.ofAdd s) (g t) := by
    unfold g
    rw [show Multiplicative.ofAdd (s+t) = Multiplicative.ofAdd s * Multiplicative.ofAdd t from rfl,
      P.action_mul]
    rfl
  apply by_net
  intro ε pos
  have hε := half_pos pos
  obtain ⟨S,fin,cover⟩ := finite_net (fun k => Z.action k x) h _ hε
  obtain ⟨R,finR,hR⟩ := finite_net _ rb _ hε
  let val (p : Multiplicative ℤ × B) := g ((p.1.toAdd:ℝ)+p.2.val)
  refine ⟨val '' (S ×ˢ R),(fin.prod finR).image val,fun t => ?_⟩
  let k := Multiplicative.ofAdd ⌊t.toAdd⌋
  let r : B := ⟨Int.fract t.toAdd,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have eq : t.toAdd = (k.toAdd:ℝ) + r.val := (Int.floor_add_fract _).symm
  obtain ⟨l,hl,lk⟩ := cover k
  obtain ⟨s,hs,sr⟩ := hR r
  refine ⟨_,⟨(l,s),⟨hl,hs⟩,rfl⟩,?_⟩
  change ‖g t.toAdd - g ((l.toAdd:ℝ)+s.val)‖ < ε
  rw [eq]
  have d₁ : ‖g ((k.toAdd:ℝ)+r.val) - g ((k.toAdd:ℝ)+s.val)‖ < ε/2 := by
    rw [plus,plus,← map_sub,P.norm_preserving]
    exact sr
  have d₂ : ‖g ((k.toAdd:ℝ)+s.val) - g ((l.toAdd:ℝ)+s.val)‖ < ε/2 := by
    rw [add_comm _ s.val,add_comm _ s.val,plus,plus,← map_sub,P.norm_preserving]
    exact lk
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g ((k.toAdd:ℝ)+s.val)) _).trans_lt
    ((add_lt_add d₁ d₂).trans_eq (add_halves ε))

include cont orbits in
theorem continuous_suffices [NormalSpace Y] [μ.WeaklyRegular]
    (h : ∀ f : C(Y,ℂ), AP (integerRep F μ inv) (cls μ f)) :
    PureDiscreteSpectra (flowProfile F μ inv) := by
  apply pureDiscrete_of_compact_orbits
  apply (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)).mono
  rintro _ ⟨f,rfl⟩
  exact Submodule.subset_span (continuous_ap F μ inv cont orbits f (h f))
end
end Ravel.Suspension

/-! ## Functions of the word and the tile position -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

open SpectralBridge.AlmostPeriodicFlow
open scoped TensorProduct
variable {n : ℕ} (σ : PisotSpec.Subst n)
abbrev Interval := Set.Icc (-1:ℝ) 0
abbrev Pair := Words σ × Interval
def posIn (T : UnitHull σ) : Interval :=
  ⟨(phase σ T).val, (phase σ T).property.1.le,(phase σ T).property.2⟩
def encode (T : UnitHull σ) : Pair σ := (read σ T,posIn σ T)

theorem encode_meas : Measurable (encode σ) :=
  (read_measurable σ).1.prodMk (Measurable.subtype_mk
    (measurable_subtype_coe.comp (read_measurable σ).2))

variable (μ : Measure (UnitHull σ)) [IsProbabilityMeasure μ]
    (inv : ∀ t, MeasurePreserving ((unitFlow σ).act t) μ μ)

def imageLaw := μ.map (encode σ)
instance imageLaw_prob : IsProbabilityMeasure (imageLaw σ μ) :=
  Measure.isProbabilityMeasure_map (encode_meas σ).aemeasurable
instance law_prob : IsProbabilityMeasure (law σ μ) :=
  Measure.isProbabilityMeasure_map (read_measurable σ).1.aemeasurable

omit [IsProbabilityMeasure μ] in
theorem encPres : MeasurePreserving (encode σ) μ (imageLaw σ μ) := ⟨encode_meas σ,rfl⟩

def pull : C(Pair σ,ℂ) →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (encPres σ μ)).toContinuousLinearMap.comp
    (ContinuousMap.toLp 2 (imageLaw σ μ) ℂ)

theorem pull_val (f : C(Pair σ,ℂ)) :
    ∀ᵐ T ∂μ, pull σ μ f T = f (encode σ T) :=
  (Lp.coeFn_compMeasurePreserving (cls (imageLaw σ μ) f) (encPres σ μ)).trans
    ((encPres σ μ).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (imageLaw σ μ) f))

abbrev IZ := integerRep (unitFlow σ) μ inv
abbrev SZ := shiftRep σ (law σ μ) (shift_invariant σ μ inv)
abbrev liftWord := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (preserves_read σ μ)

theorem move_val (k : Multiplicative ℤ) (f : C(Pair σ,ℂ)) :
    ∀ᵐ T ∂μ, (IZ σ μ inv).action k (pull σ μ f) T = f (encode σ ((unitFlow σ).act k.toAdd T)) := by
  exact (Lp.coeFn_compMeasurePreserving (pull σ μ f) (inv _)).trans
    ((inv _).quasiMeasurePreserving.ae_eq_comp (pull_val σ μ f))

theorem symbol_val (k : Multiplicative ℤ) (f : C(Words σ,ℂ)) :
    ∀ᵐ T ∂μ, liftWord σ μ ((SZ σ μ inv).action k (cls (law σ μ) f)) T =
      f (shift σ.img k.toAdd (read σ T)) := by
  have a := Lp.coeFn_compMeasurePreserving (cls (law σ μ) f) (shift_invariant σ μ inv k.toAdd)
  have b := (shift_invariant σ μ inv k.toAdd).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (law σ μ) f)
  exact (Lp.coeFn_compMeasurePreserving _ (preserves_read σ μ)).trans
    ((preserves_read σ μ).quasiMeasurePreserving.ae_eq_comp (a.trans b))

theorem product_ap (pure : PureDiscreteSpectra (SZ σ μ inv))
    (f : C(Words σ,ℂ)) (g : C(Interval,ℂ)) :
    AP (IZ σ μ inv) (pull σ μ (f.prodMul g)) := by
  let a := fun k => (IZ σ μ inv).action k (pull σ μ (f.prodMul g))
  let b := fun k => liftWord σ μ ((SZ σ μ inv).action k (cls (law σ μ) f))
  have tb : TotallyBounded (Set.range b) := by
    rw [show Set.range b = (liftWord σ μ) '' Set.range
          (fun k => (SZ σ μ inv).action k (cls (law σ μ) f)) from (Set.range_comp _ _)]
    exact (pure_ap _ pure _).image (liftWord σ μ).isometry.uniformContinuous
  apply tb_dom a b tb (‖g‖ + 1) (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
  intro k l
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (a k) (a l),Lp.coeFn_sub (b k) (b l),
    move_val σ μ inv k (f.prodMul g),move_val σ μ inv l (f.prodMul g),
    symbol_val σ μ inv k f,symbol_val σ μ inv l f] with T da db ak al bk bl
  have phase_eq (j : ℤ) : posIn σ ((unitFlow σ).act j T) = posIn σ T :=
    Subtype.ext (unit_cut σ T j).2
  have word_eq (j : ℤ) : read σ ((unitFlow σ).act j T) = shift σ.img j (read σ T) :=
    (unit_cut σ T j).1
  rw [da,db,Pi.sub_apply,Pi.sub_apply]
  unfold a b
  rw [ak,al,bk,bl,ContinuousMap.prodMul_apply,ContinuousMap.prodMul_apply]
  simp only [encode,phase_eq,word_eq]
  rw [← sub_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((g.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)

theorem all_products (pure : PureDiscreteSpectra (SZ σ μ inv))
    (f : C(Pair σ,ℂ)) : AP (IZ σ μ inv) (pull σ μ f) := by
  let S := {f : C(Pair σ,ℂ) | AP (IZ σ μ inv) (pull σ μ f)}
  have closed : IsClosed S := (ap_closed (IZ σ μ inv)).preimage (pull σ μ).continuous
  have sub : Set.range (ContinuousMap.tensorHom :
      C(Words σ,ℂ) ⊗[ℂ] C(Interval,ℂ) → C(Pair σ,ℂ)) ⊆ S := by
    rintro _ ⟨u,rfl⟩
    change AP (IZ σ μ inv) (pull σ μ (ContinuousMap.tensorHom u))
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [map_zero,map_zero]
      simp only [AP,map_zero]
      exact Set.finite_range_const.totallyBounded
    | tmul f g =>
      rw [ContinuousMap.tensorHom_tmul]
      exact product_ap σ μ inv pure f g
    | add a b ha hb =>
      rw [map_add,map_add]
      exact ap_add _ ha hb
  exact closure_minimal sub closed (ContinuousMap.denseRange_tensorHom f)

theorem to_flow (pure : PureDiscreteSpectra (SZ σ μ inv)) :
    PureDiscreteSpectra (flowProfile (unitFlow σ) μ inv) := by
  have : CompactSpace (UnitHull σ) := physical_source_compact _ _ (fun _ => one_pos)
  have : TopologicalSpace.MetrizableSpace (UnitHull σ) :=
    HullObservables.hull_metrizable (fun _ => one_pos)
  apply continuous_suffices _ _ inv (physicalFlow_continuous _ _) (physicalFlow_orbit_continuous _ _)
  intro f
  let eval : C(Pair σ,UnitHull σ) :=
    ⟨fun p => actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) p.1 p.2.val,
      (actualPhysical_continuous σ.img (fun _ => 1) (fun _ => one_pos)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have eq : pull σ μ (f.comp eval) = cls μ f := by
    apply Lp.ext
    filter_upwards [pull_val σ μ (f.comp eval), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f]
      with T h j
    exact h.trans ((congrArg f (pair_read σ T)).trans j.symm)
  exact eq ▸ all_products σ μ inv pure (f.comp eval)

theorem constant_clock_iff :
    PureDiscreteSpectra (flowProfile (unitFlow σ) μ inv) ↔ PureDiscreteSpectra (SZ σ μ inv) :=
  ⟨to_shift σ μ inv,to_flow σ μ inv⟩
end
end Ravel.Suspension

/-! ## Elapsed time at every legal cut -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a)

def elapsed (u : Words σ) (k : ℤ) := endpoint ℓ u.val 0 k

theorem elapsed_add (u : Words σ) (i k : ℤ) :
    elapsed σ ℓ u (i+k) = elapsed σ ℓ (shift σ.img k u) i + elapsed σ ℓ u k := by
  have eq := endpoints_unique (shift σ.img k u).val ℓ 0
    (fun j => elapsed σ ℓ u (j+k) - elapsed σ ℓ u k)
    (by rw [zero_add,sub_self]) (by
      intro j
      rw [add_right_comm j 1 k]
      unfold elapsed
      rw [endpoint_step,add_sub_right_comm]
      rfl)
  exact sub_eq_iff_eq_add.mp (congrFun eq i)

theorem elapsed_meas (k : ℤ) : Measurable (fun u : Words σ => elapsed σ ℓ u k) :=
  ((continuous_endpoint ℓ k).comp (continuous_subtype_val.prodMk continuous_const)).measurable

theorem place_change (u : Words σ) (r : ℝ) (k : ℤ) :
    actualPhysical σ.img ℓ pos (shift σ.img k u) (r + elapsed σ ℓ u k) =
      actualPhysical σ.img ℓ pos u r := by
  rw [← repoint σ ℓ pos u (r + elapsed σ ℓ u k) k]
  change physicalTranslate (-elapsed σ ℓ u k)
      (realizePhysical σ.img ℓ pos (toWord σ.img u) (r + elapsed σ ℓ u k)) = _
  rw [← physical_realization_translation,add_neg_cancel_right]
  rfl

theorem repr_cut (u : Words σ) (r : ℝ) :
    let T := actualPhysical σ.img ℓ pos u r
    ∃ k : ℤ, readWord σ ℓ T = shift σ.img k u ∧ start σ ℓ T = r + elapsed σ ℓ u k := by
  intro T
  obtain ⟨k,l,h⟩ := endpoint_covers ℓ pos u.val 0 (-r)
  rw [endpoint_step] at h
  have hl : r + elapsed σ ℓ u k ≤ 0 := by
    exact (add_le_add_right l r).trans_eq (add_neg_cancel r)
  have hr : 0 < r + elapsed σ ℓ u k + ℓ ((shift σ.img k u).val 0) := by
    rw [add_assoc]
    have hz : (shift σ.img k u).val 0 = u.val k := congrArg u.val (zero_add k)
    rw [hz]
    exact (neg_lt_iff_pos_add.mp h).trans_eq (add_comm _ _)
  refine ⟨k,?_⟩
  unfold T
  rw [← place_change σ ℓ pos u r k]
  exact decode σ ℓ pos _ _ hl hr

include pos in
theorem variable_measurable :
    Measurable (readWord σ ℓ) ∧ Measurable (start σ ℓ) := by
  have : StandardBorelSpace (Words σ) :=
    (legalLabels_closed σ.img).measurableSet.standardBorel
  have : CompactSpace (Hull σ ℓ) := physical_source_compact _ _ pos
  have : TopologicalSpace.MetrizableSpace (Hull σ ℓ) := HullObservables.hull_metrizable pos
  let A := {p : Words σ × ℝ | p.2 ≤ 0 ∧ 0 < p.2 + ℓ (p.1.val 0)}
  have ha : MeasurableSet A := by
    have e : Continuous (fun p : Words σ × ℝ => ℓ (p.1.val 0)) :=
      (continuous_of_discreteTopology (f := ℓ)).comp
        ((continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp continuous_fst))
    exact (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const (continuous_snd.add e).measurable)
  have : StandardBorelSpace A := ha.standardBorel
  let f : A → Hull σ ℓ := fun p => actualPhysical σ.img ℓ pos p.val.1 p.val.2
  let g : Hull σ ℓ → A := fun T => ⟨(readWord σ ℓ T,start σ ℓ T),start_bounds σ ℓ T⟩
  have inv : Function.LeftInverse g f := by
    intro p
    have h := decode σ ℓ pos p.val.1 p.val.2 p.property.1 p.property.2
    exact Subtype.ext (Prod.ext h.1 h.2)
  have mf : Measurable f := ((actualPhysical_continuous σ.img ℓ pos).comp continuous_subtype_val).measurable
  have mg : Measurable g := by
    apply (mf.measurableEmbedding inv.injective).measurable_comp_iff.mp
    rw [show f ∘ g = id from funext (recover σ ℓ pos)]
    exact measurable_id
  have both := measurable_subtype_coe.comp mg
  exact ⟨both.fst,both.snd⟩

theorem finite_steps :
    (Set.range (fun u : Words σ => elapsed σ ℓ u 1)).Finite := by
  apply (Set.finite_range ℓ).subset
  rintro _ ⟨u,rfl⟩
  refine ⟨u.val 0,?_⟩
  change ℓ (u.val 0) = endpoint ℓ u.val 0 1
  rw [show (1 : ℤ) = 0 + 1 from rfl,endpoint_step,endpoint_zero,zero_add]

variable (c : ℝ)
def discrepancy (u : Words σ) (k : ℤ) := elapsed σ ℓ u k - (k:ℝ)*c

def offset (u : Words σ) := ⨆ k : ℤ, discrepancy σ ℓ c u k

def BoundedClock : Prop := ∀ u : Words σ, BddAbove (Set.range (discrepancy σ ℓ c u))

theorem offset_meas : Measurable (offset σ ℓ c) := by
  unfold offset
  exact Measurable.iSup fun k => (elapsed_meas σ ℓ k).sub measurable_const

theorem offset_law (h : BoundedClock σ ℓ c) (u : Words σ) (k : ℤ) :
    offset σ ℓ c (shift σ.img k u) + elapsed σ ℓ u k =
      offset σ ℓ c u + (k:ℝ)*c := by
  have plus (i : ℤ) : discrepancy σ ℓ c u (i+k) =
      discrepancy σ ℓ c (shift σ.img k u) i + discrepancy σ ℓ c u k := by
    unfold discrepancy
    rw [elapsed_add,Int.cast_add,add_mul,add_sub_add_comm]
  have eq : offset σ ℓ c (shift σ.img k u) + discrepancy σ ℓ c u k = offset σ ℓ c u := by
    apply le_antisymm
    · apply (le_sub_iff_add_le).mp
      apply ciSup_le
      intro i
      apply (le_sub_iff_add_le).mpr
      rw [← plus]
      exact le_ciSup (h u) _
    · apply ciSup_le
      intro i
      have le := le_ciSup (h (shift σ.img k u)) (i-k)
      have e := plus (i-k)
      rw [sub_add_cancel] at e
      rw [e]
      exact add_le_add_left le _
  rw [discrepancy,← add_sub_assoc] at eq
  exact sub_eq_iff_eq_add.mp eq
end
end Ravel.Suspension

/-! ## Transport between physical placements -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a) (c : ℝ)

def straighten (T : Hull σ ℓ) : UnitHull σ :=
  let u := readWord σ ℓ T
  actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) u
    ((start σ ℓ T + offset σ ℓ c u)/c)

def restoreTime (T : UnitHull σ) : Hull σ ℓ :=
  actualPhysical σ.img ℓ pos (read σ T) (start σ (fun _ => 1) T * c - offset σ ℓ c (read σ T))

include pos in
theorem straighten_meas : Measurable (straighten σ ℓ c) := by
  obtain ⟨mr,ms⟩ := variable_measurable σ ℓ pos
  exact (actualPhysical_continuous σ.img (fun _ => 1) (fun _ => one_pos)).measurable.comp
    (mr.prodMk ((ms.add ((offset_meas σ ℓ c).comp mr)).div_const c))

theorem restore_meas : Measurable (restoreTime σ ℓ pos c) := by
  obtain ⟨mr,ms⟩ := variable_measurable σ (fun _ => 1) (fun _ => one_pos)
  exact (actualPhysical_continuous σ.img ℓ pos).measurable.comp
    (mr.prodMk ((ms.mul_const c).sub ((offset_meas σ ℓ c).comp mr)))

variable (hc : 0 < c) (bd : BoundedClock σ ℓ c)

include hc bd in
theorem straighten_at (u : Words σ) (r : ℝ) :
    straighten σ ℓ c (actualPhysical σ.img ℓ pos u r) =
    actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) u ((r + offset σ ℓ c u)/c) := by
  obtain ⟨k,e,a⟩ := repr_cut σ ℓ pos u r
  have z : (r + elapsed σ ℓ u k + offset σ ℓ c (shift σ.img k u)) / c =
      (r + offset σ ℓ c u) / c + elapsed σ (fun _ => 1) u k := by
    rw [add_assoc,add_comm (elapsed σ ℓ u k),offset_law σ ℓ c bd,← add_assoc,add_div,
      mul_div_cancel_right₀ _ hc.ne',elapsed,unit_time]
  simp only [straighten,e,a,z]
  exact place_change σ _ _ _ _ _

include bd in
theorem restore_at (u : Words σ) (r : ℝ) :
    restoreTime σ ℓ pos c (actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) u r) =
      actualPhysical σ.img ℓ pos u (r*c - offset σ ℓ c u) := by
  obtain ⟨k,e,a⟩ := repr_cut σ (fun _ => 1) (fun _ => one_pos) u r
  have z : (r + elapsed σ (fun _ => 1) u k) * c - offset σ ℓ c (shift σ.img k u) =
      r*c - offset σ ℓ c u + elapsed σ ℓ u k := by
    rw [elapsed,unit_time,add_mul,sub_eq_iff_eq_add]
    calc
      _ = (r*c - offset σ ℓ c u) + (offset σ ℓ c u + (k:ℝ)*c) :=
        by rw [← add_assoc,sub_add_cancel]
      _ = _ := by rw [← offset_law σ ℓ c bd u k,add_comm (offset σ ℓ c (shift σ.img k u)),add_assoc]
  simp only [restoreTime,read,e,a,z]
  exact place_change σ _ _ _ _ _

include hc bd in
theorem restore_straighten (T : Hull σ ℓ) :
    restoreTime σ ℓ pos c (straighten σ ℓ c T) = T := by
  rw [straighten]
  rw [restore_at σ ℓ pos c bd,div_mul_cancel₀ _ hc.ne',add_sub_cancel_right,recover]

include hc bd in
theorem straighten_restore (T : UnitHull σ) :
    straighten σ ℓ c (restoreTime σ ℓ pos c T) = T := by
  rw [restoreTime,straighten_at σ ℓ pos c hc bd,sub_add_cancel,mul_div_cancel_right₀ _ hc.ne']
  exact recover σ _ _ T

include pos hc bd in
theorem intertwine (T : Hull σ ℓ) (t : ℝ) :
    straighten σ ℓ c ((physicalFlow σ.img ℓ).act t T) =
      (unitFlow σ).act (t/c) (straighten σ ℓ c T) := by
  let u := readWord σ ℓ T
  let r := start σ ℓ T
  have same : T = actualPhysical σ.img ℓ pos u r := (recover σ ℓ pos T).symm
  rw [same,straighten_at σ ℓ pos c hc bd]
  have tr (a : Fin n → ℝ) (p : ∀ i, 0 < a i) (s b : ℝ) :
      (physicalFlow σ.img a).act s (actualPhysical σ.img a p u b) =
        actualPhysical σ.img a p u (b + -s) :=
    (physical_realization_translation σ.img a p (toWord σ.img u) b (-s)).symm
  rw [tr,straighten_at σ ℓ pos c hc bd,unitFlow,tr,add_right_comm r,add_div,neg_div]

def changedLaw (μ : Measure (Hull σ ℓ)) := μ.map (straighten σ ℓ c)

variable (μ : Measure (Hull σ ℓ))
    (inv : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ)

include pos in
theorem forward : MeasurePreserving (straighten σ ℓ c) μ (changedLaw σ ℓ c μ) :=
  ⟨straighten_meas σ ℓ pos c,rfl⟩

include hc bd in
theorem backward : MeasurePreserving (restoreTime σ ℓ pos c) (changedLaw σ ℓ c μ) μ := by
  refine ⟨restore_meas σ ℓ pos c,?_⟩
  rw [changedLaw, Measure.map_map (restore_meas σ ℓ pos c) (straighten_meas σ ℓ pos c),
    show restoreTime σ ℓ pos c ∘ straighten σ ℓ c = id from funext (restore_straighten σ ℓ pos c hc bd),
    Measure.map_id]

include pos hc bd inv in
theorem changed_invariant (s : ℝ) :
    MeasurePreserving ((unitFlow σ).act s) (changedLaw σ ℓ c μ) (changedLaw σ ℓ c μ) := by
  have m := physicalFlow_measurable σ.img (fun _ => 1) s
  have e : (unitFlow σ).act s ∘ straighten σ ℓ c =
      straighten σ ℓ c ∘ (physicalFlow σ.img ℓ).act (s*c) := by
    funext T
    rw [Function.comp_apply,Function.comp_apply,intertwine σ ℓ pos c hc bd,
      mul_div_cancel_right₀ _ hc.ne']
  refine ⟨m,?_⟩
  rw [changedLaw,Measure.map_map m (straighten_meas σ ℓ pos c),e,
    ← Measure.map_map (straighten_meas σ ℓ pos c) (inv _).measurable,(inv _).map_eq]
end
end Ravel.Suspension

/-! ## Intertwining the Koopman actions -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

section Pull
open Foundations.FiniteAdelicCarrier.Executable
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : RealFlow X) (G : RealFlow Y) (μ : Measure X) (ν : Measure Y)
    (f : X → Y) (mf : MeasurePreserving f μ ν)
    (hf : ∀ t, MeasurePreserving (F.act t) μ μ)
    (hg : ∀ t, MeasurePreserving (G.act t) ν ν)

include mf in
theorem image_pure
    (step : ∀ s, ∃ t, G.act s ∘ f = f ∘ F.act t)
    (pure : PureDiscreteSpectra (flowProfile F μ hf)) :
    PureDiscreteSpectra (flowProfile G ν hg) := by
  apply pureDiscrete_of_compact_orbits
  intro v
  apply subset_closure
  apply Submodule.subset_span
  let E := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ mf
  change TotallyBounded (Set.range fun k => (flowProfile G ν hg).action k v)
  apply (totallyBounded_image_iff E.isometry.isUniformInducing).mp
  apply (pure_ap _ pure (E v)).subset
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  obtain ⟨t,eq⟩ := step k.toAdd
  refine ⟨Multiplicative.ofAdd t,?_⟩
  change Lp.compMeasurePreserving (F.act t) _ (Lp.compMeasurePreserving f mf v) =
    Lp.compMeasurePreserving f mf (Lp.compMeasurePreserving (G.act k.toAdd) _ v)
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  simp only [eq]
end Pull

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a)
    (c : ℝ) (hc : 0 < c) (bd : BoundedClock σ ℓ c)
    (μ : Measure (Hull σ ℓ)) (inv : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ)

include hc bd in
theorem inverse_step (t : ℝ) :
    (physicalFlow σ.img ℓ).act t ∘ restoreTime σ ℓ pos c =
    restoreTime σ ℓ pos c ∘ (unitFlow σ).act (t/c) := by
  funext T
  apply (show Function.LeftInverse (restoreTime σ ℓ pos c) (straighten σ ℓ c)
    from restore_straighten σ ℓ pos c hc bd).injective
  rw [Function.comp_apply,Function.comp_apply,intertwine σ ℓ pos c hc bd,
    straighten_restore σ ℓ pos c hc bd,straighten_restore σ ℓ pos c hc bd]

theorem full_time_iff :
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ inv) ↔
    PureDiscreteSpectra (flowProfile (unitFlow σ) (changedLaw σ ℓ c μ)
      (changed_invariant σ ℓ pos c hc bd μ inv)) := by
  constructor
  · apply image_pure _ _ _ _ _ (forward σ ℓ pos c μ) inv (changed_invariant σ ℓ pos c hc bd μ inv)
    intro s
    refine ⟨s*c,?_⟩
    funext T
    rw [Function.comp_apply,Function.comp_apply,intertwine σ ℓ pos c hc bd,
      mul_div_cancel_right₀ _ hc.ne']
  · apply image_pure _ _ _ _ _ (backward σ ℓ pos c hc bd μ) (changed_invariant σ ℓ pos c hc bd μ inv) inv
    exact fun t => ⟨t/c,inverse_step σ ℓ pos c hc bd t⟩

variable [IsProbabilityMeasure μ]
theorem variable_clock_iff :
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ inv) ↔
    PureDiscreteSpectra (SZ σ (changedLaw σ ℓ c μ)
      (changed_invariant σ ℓ pos c hc bd μ inv)) := by
  have prob : IsProbabilityMeasure (changedLaw σ ℓ c μ) :=
    Measure.isProbabilityMeasure_map (straighten_meas σ ℓ pos c).aemeasurable
  exact (full_time_iff σ ℓ pos c hc bd μ inv).trans (constant_clock_iff σ _ _)
end
end Ravel.Suspension

/-! ## Spreading a shift law over the suspension interval -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ν : Measure (Words σ))
    (keep : ∀ k, MeasurePreserving (shift σ.img k) ν ν)
def uniformPhase : Measure ℝ := volume.restrict (Set.Ioc (-1:ℝ) 0)

instance uniformPhase_prob : IsProbabilityMeasure uniformPhase := by
  constructor
  simp [uniformPhase,Real.volume_Ioc]

def place (p : ℝ × Words σ) : UnitHull σ :=
  actualPhysical σ.img (fun _ => 1) (fun _ => one_pos) p.2 p.1

theorem place_continuous : Continuous (place σ) :=
  (actualPhysical_continuous σ.img (fun _ => 1) (fun _ => one_pos)).comp
    (continuous_snd.prodMk continuous_fst)

def spread : Measure (UnitHull σ) := (uniformPhase.prod ν).map (place σ)

variable [IsProbabilityMeasure ν]
instance spread_prob : IsProbabilityMeasure (spread σ ν) :=
  Measure.isProbabilityMeasure_map (place_continuous σ).measurable.aemeasurable

theorem read_spread : law σ (spread σ ν) = ν := by
  rw [law,spread,Measure.map_map (read_measurable σ).1 (place_continuous σ).measurable]
  have e : read σ ∘ place σ =ᵐ[uniformPhase.prod ν] Prod.snd := by
    have good : ∀ᵐ r ∂uniformPhase, r ∈ Set.Ioc (-1:ℝ) 0 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := uniformPhase) (ν := ν)).ae good]
      with p hp
    exact (decode σ (fun _ => 1) (fun _ => one_pos) p.2 p.1 hp.2
      (neg_lt_iff_pos_add.mp hp.1)).1
  rw [Measure.map_congr e]
  exact Measure.snd_prod

def mean (f : BoundedContinuousFunction (UnitHull σ) ℝ) (t : ℝ) :=
  ∫ u, f (place σ (t,u)) ∂ν

include keep in
omit [IsProbabilityMeasure ν] in
theorem mean_period (f : BoundedContinuousFunction (UnitHull σ) ℝ) :
    Function.Periodic (mean σ ν f) 1 := by
  intro x
  let g := fun u => f (place σ (x+1,u))
  have cg : Continuous g :=
    f.continuous.comp ((place_continuous σ).comp (continuous_const.prodMk continuous_id))
  have eq (u : Words σ) : g (shift σ.img 1 u) = f (place σ (x,u)) := by
    have e := place_change σ (fun _ => 1) (fun _ => one_pos) u x 1
    rw [elapsed,unit_time,Int.cast_one] at e
    exact congrArg f e
  change (∫ u, g u ∂ν) = _
  conv_lhs => rw [← (keep 1).map_eq, integral_map (keep 1).measurable.aemeasurable
    cg.aestronglyMeasurable]
  simp only [eq,mean]

theorem spread_integral (f : BoundedContinuousFunction (UnitHull σ) ℝ) :
    ∫ T, f T ∂(spread σ ν) = ∫ r in (-1:ℝ)..0, mean σ ν f r := by
  rw [spread,integral_map (place_continuous σ).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  have h : Integrable (fun p => f (place σ p)) (uniformPhase.prod ν) :=
    (integrable_const (‖f‖ : ℝ)).mono'
      (f.continuous.comp (place_continuous σ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm _)
  rw [integral_prod _ h,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0)]
  rfl

include keep in
theorem spread_invariant (s : ℝ) :
    MeasurePreserving ((unitFlow σ).act s) (spread σ ν) (spread σ ν) := by
  have c := physicalFlow_continuous σ.img (fun _ => 1) s
  have : IsFiniteMeasure ((spread σ ν).map ((unitFlow σ).act s)) :=
    Measure.isFiniteMeasure_map _ _
  have : CompactSpace (UnitHull σ) := physical_source_compact _ _ (fun _ => one_pos)
  have : TopologicalSpace.MetrizableSpace (UnitHull σ) :=
    HullObservables.hull_metrizable (fun _ => one_pos)
  refine ⟨c.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map c.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let g := f.compContinuous ⟨(unitFlow σ).act s,c⟩
  change (∫ T, g T ∂(spread σ ν)) = _
  rw [spread_integral,spread_integral]
  have eq : mean σ ν g = fun x => mean σ ν f (x + -s) := by
    funext x
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    exact congrArg f (physical_realization_translation σ.img (fun _ => 1)
      (fun _ => one_pos) (toWord σ.img u) x (-s)).symm
  rw [eq,intervalIntegral.integral_comp_add_right]
  have e := (mean_period σ ν keep f).intervalIntegral_add_eq (-1 + -s) (-1)
  rw [add_right_comm,neg_add_cancel] at e
  exact e
end
end Ravel.Suspension

/-! ## Equivalence for every invariant probability measure -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

def FlowSpectrum : Prop :=
  ∀ (μ : Measure (Hull σ ℓ)) [IsProbabilityMeasure μ]
    (inv : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ inv)

def SymbolSpectrum : Prop :=
  ∀ (ν : Measure (Words σ)) [IsProbabilityMeasure ν]
    (keep : ∀ k, MeasurePreserving (shift σ.img k) ν ν),
    PureDiscreteSpectra (shiftRep σ ν keep)

theorem unit_spectrum_iff :
    FlowSpectrum σ (fun _ => 1) ↔ SymbolSpectrum σ := by
  constructor
  · intro h ν prob keep
    have s := to_shift σ (spread σ ν) (spread_invariant σ ν keep)
      (h _ (spread_invariant σ ν keep))
    have e : ∀ (ρ : Measure (Words σ)), ρ = ν →
        ∀ h : ∀ j, MeasurePreserving (shift σ.img j) ρ ρ,
          PureDiscreteSpectra (shiftRep σ ρ h) → PureDiscreteSpectra (shiftRep σ ν keep) := by
      rintro _ rfl _ p
      exact p
    exact e _ (read_spread σ ν) _ s
  · intro h μ prob inv
    exact to_flow σ μ inv (h _ (shift_invariant σ μ inv))

variable (pos : ∀ a, 0 < ℓ a) (c : ℝ) (hc : 0 < c) (bd : BoundedClock σ ℓ c)

include pos hc bd in
theorem transfer_iff : FlowSpectrum σ ℓ ↔ FlowSpectrum σ (fun _ => 1) := by
  constructor
  · intro h ν prob keep
    let g := restoreTime σ ℓ pos c
    let μ := ν.map g
    have mg : Measurable g := restore_meas σ ℓ pos c
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map mg.aemeasurable
    have inv (t : ℝ) : MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ := by
      have m := physicalFlow_measurable σ.img ℓ t
      refine ⟨m,?_⟩
      unfold μ
      rw [Measure.map_map m mg,inverse_step σ ℓ pos c hc bd t,
        ← Measure.map_map mg (keep _).measurable,(keep _).map_eq]
    have mf : MeasurePreserving (straighten σ ℓ c) μ ν := by
      refine ⟨straighten_meas σ ℓ pos c,?_⟩
      unfold μ
      rw [Measure.map_map (straighten_meas σ ℓ pos c) mg,
        show straighten σ ℓ c ∘ g = id from funext (straighten_restore σ ℓ pos c hc bd),
        Measure.map_id]
    refine image_pure _ _ _ _ _ mf inv keep ?_ (h μ inv)
    intro s
    refine ⟨s*c,?_⟩
    funext T
    rw [Function.comp_apply,Function.comp_apply,intertwine σ ℓ pos c hc bd,mul_div_cancel_right₀ _ hc.ne']
  · intro h μ prob inv
    have : IsProbabilityMeasure (changedLaw σ ℓ c μ) :=
      Measure.isProbabilityMeasure_map (straighten_meas σ ℓ pos c).aemeasurable
    exact (full_time_iff σ ℓ pos c hc bd μ inv).mpr
      (h _ (changed_invariant σ ℓ pos c hc bd μ inv))

include pos hc bd in
theorem spectrum_iff : FlowSpectrum σ ℓ ↔ SymbolSpectrum σ :=
  (transfer_iff σ ℓ pos c hc bd).trans (unit_spectrum_iff σ)

include pos hc in
theorem finite_variations_iff
    (fin : ∀ u : Words σ, (Set.range (discrepancy σ ℓ c u)).Finite) :
    FlowSpectrum σ ℓ ↔ SymbolSpectrum σ :=
  spectrum_iff σ ℓ pos c hc (fun u => (fin u).bddAbove)

include hc in
theorem fixed_length_iff : FlowSpectrum σ (fun _ => c) ↔ SymbolSpectrum σ := by
  have e (u : Words σ) (k : ℤ) : discrepancy σ (fun _ => c) c u k = 0 := by
    have eq := endpoints_unique u.val (fun _ => c) 0 (fun i => (i:ℝ)*c) (by
      rw [Int.cast_zero,zero_mul]) (fun i => by
        rw [Int.cast_add,Int.cast_one,add_mul,one_mul])
    exact sub_eq_zero.mpr (congrFun eq k).symm
  apply finite_variations_iff σ _ (fun _ => hc) c hc
  intro u
  exact (Set.finite_singleton (0:ℝ)).subset fun _ ⟨k,hk⟩ => hk.symm.trans (e u k)
end
end Ravel.Suspension

/-! ## All placements via the incidence splitting, including singular matrices -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

open PisotSpec PisotSpec.Subst PisotSpec.SingularTiling
open PisotSpec.OrderedResidueSupport PisotSpec.DigitOccupancy PisotSpec.ExposedPairExclusion
variable {n : ℕ} (σ : Subst n) (ℓ : Fin n → ℝ)

theorem elapsed_block (u : Words σ) (j : ℕ) :
    elapsed σ ℓ u (j:ℤ) = len ℓ (block u.val 0 j) := by
  induction j with
  | zero => simp [elapsed,block,len,endpoint_zero]
  | succ j ih =>
    rw [Nat.cast_succ,elapsed,endpoint_step]
    change elapsed σ ℓ u j + _ = _
    rw [ih]
    simp only [len,block,List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,zero_add]

theorem finite_elapsed (j : ℕ) :
    (Set.range (fun u : Words σ => elapsed σ ℓ u (j:ℤ))).Finite := by
  let f (a : Fin n → Fin (j+1)) := ∑ i, ℓ i * ((a i).val:ℝ)
  apply (Set.finite_range f).subset
  rintro _ ⟨u,rfl⟩
  let w := block u.val 0 j
  have le (i : Fin n) : w.count i < j+1 :=
    Nat.lt_succ_of_le ((List.count_le_length).trans (block_length _ _ _).le)
  refine ⟨fun i => ⟨_,le i⟩,?_⟩
  change (∑ i, ℓ i * (w.count i : ℝ)) = elapsed σ ℓ u j
  rw [elapsed_block,len_eq_count]

def BlockLaw (r : ℝ) :=
  ∃ B : ℝ, ∀ w : List (Fin n), σ.LegalWord w →
    |len ℓ w - r * (w.length:ℝ)| ≤ B

theorem clock_of_blocks {r : ℝ} (law : BlockLaw σ ℓ r) : BoundedClock σ ℓ r := by
  obtain ⟨B,h⟩ := law
  have nat (u : Words σ) (m : ℕ) : |discrepancy σ ℓ r u m| ≤ B := by
    obtain ⟨k,a,ha⟩ := u.property 0 m
    rw [← iter_eq_substituteIterate (σ := σ)] at ha
    have e := h (block u.val 0 m) ⟨k,a,ha⟩
    rw [block_length] at e
    rw [discrepancy,elapsed_block,Int.cast_natCast,mul_comm _ r]
    exact e
  intro u
  refine ⟨B,?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨m,eq⟩ := Int.eq_nat_or_neg k
  rcases eq with rfl | rfl
  · exact (le_abs_self _).trans (nat u m)
  · have e := elapsed_add σ ℓ u (m:ℤ) (-(m:ℤ))
    rw [add_neg_cancel,show elapsed σ ℓ u 0 = 0 from endpoint_zero _ _ _] at e
    have z : discrepancy σ ℓ r u (-(m:ℤ)) =
        -discrepancy σ ℓ r (shift σ.img (-(m:ℤ)) u) m := by
      rw [discrepancy,discrepancy,Int.cast_neg,neg_mul,neg_sub,
        show elapsed σ ℓ u (-(m:ℤ)) = -elapsed σ ℓ (shift σ.img (-(m:ℤ)) u) m
          from eq_neg_of_add_eq_zero_right e.symm]
      rw [sub_neg_eq_add,add_comm,sub_eq_add_neg]
    rw [z]
    exact (neg_le_abs _).trans (nat _ _)

variable {β : ℝ} {l : Fin n → ℝ}
theorem split_blocks (letter : Fin n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β l) :
    ∃ c B : ℝ, ∀ w : List (Fin n), σ.LegalWord w →
      |len ℓ w - c * len l w| ≤ B := by
  obtain ⟨I,fI,H,θ,h0,h1,shrink,decompose⟩ := full_split σ letter pisot lengths
  let K := cutRadius σ H θ
  have bound (m : ℕ) (a : Fin n) (i : ℕ) : ‖H (cut (σ.iter m a) i)‖ ≤ K := by
    have h := (contraction_data σ H θ h0 h1 shrink).1.2 0 m a i
    simpa only [pow_zero,Matrix.one_mulVec,one_mul] using h
  have read (a : Fin n) : ∃ c W : ℝ, ∃ φ : (Fin n → ℤ) →+ ℝ, 0 ≤ W ∧
      (∀ E, |φ E| ≤ W * ‖H E‖) ∧
      ∀ E : Fin n → ℤ, (E a : ℝ) = c * (∑ b, l b * (E b : ℝ)) + φ E := by
    obtain ⟨c,W,φ,W0,hφ,s⟩ := decompose (Pi.single a 1)
    refine ⟨c,W,φ,W0,hφ,fun E => ?_⟩
    have h := s E
    rw [Finset.sum_eq_single a] at h
    · rw [Pi.single_eq_same,one_mul] at h
      exact h
    · intro b _ ne
      rw [Pi.single_eq_of_ne ne,zero_mul]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  choose c W φ nonneg bd val using read
  refine ⟨∑ i, ℓ i * c i, ∑ i, |ℓ i| * (W i * (K+K)),?_⟩
  rintro w ⟨m,a,p,q,eq⟩
  have cap : ‖H (ab w)‖ ≤ K + K := by
    have first : cut (σ.iter m a) p.length = ab p := by
      rw [cut,← eq,List.append_assoc,List.take_left]
    have last : cut (σ.iter m a) (p++w).length = ab p + ab w := by
      rw [cut,← eq,List.take_left,ab_append]
    have sub : ab w = cut (σ.iter m a) (p++w).length - cut (σ.iter m a) p.length := by
      rw [last,first,add_sub_cancel_left]
    rw [sub,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (bound _ _ _) (bound _ _ _))
  have v (i) : ℓ i * (ab w i : ℝ) - ℓ i * c i * len l w = ℓ i * φ i (ab w) := by
    rw [val i (ab w),len,sum_map_eq_ab,mul_add,← mul_assoc,add_sub_cancel_left]
  rw [len,sum_map_eq_ab,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [v]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((bd i _).trans
    (mul_le_mul_of_nonneg_left cap (nonneg i))) (abs_nonneg _)

theorem positive_slope (x : Words σ) (pl : ∀ i, 0 < ℓ i) (refpos : ∀ i, 0 < l i)
    (c B : ℝ) (h : ∀ w : List (Fin n), σ.LegalWord w → |len ℓ w - c * len l w| ≤ B) :
    0 < c := by
  obtain ⟨a,_,small⟩ := Finset.exists_min_image Finset.univ ℓ
    ⟨x.val 0,Finset.mem_univ _⟩
  obtain ⟨m,gt⟩ := exists_nat_gt (B / ℓ a)
  let w := block x.val 0 m
  obtain ⟨k,b,hb⟩ := x.property 0 m
  rw [← iter_eq_substituteIterate (σ := σ)] at hb
  have near := h w ⟨k,b,hb⟩
  have low : (m:ℝ)*ℓ a ≤ len ℓ w := by
    have le : (w.map (fun _ => ℓ a)).sum ≤ (w.map ℓ).sum :=
      List.sum_le_sum fun i _ => small i (Finset.mem_univ _)
    simpa only [w,len,List.map_const',List.sum_replicate,nsmul_eq_mul,block_length] using le
  have nn : 0 ≤ len l w := List.sum_nonneg fun y hy => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (refpos i).le
  by_contra hn
  have loss := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) nn
  have bound : len ℓ w ≤ B := (le_sub_iff_add_le.mpr (add_le_of_nonpos_right loss)).trans
    ((le_abs_self _).trans near)
  exact (not_lt_of_ge (low.trans bound)) ((div_lt_iff₀ (pl a)).mp gt)

theorem natural_clock (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β l) (pl : ∀ i, 0 < ℓ i) :
    ∃ c, 0 < c ∧ BoundedClock σ ℓ c := by
  cases isEmpty_or_nonempty (Words σ) with
  | inl h => exact ⟨1,one_pos,fun u => isEmptyElim u⟩
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨a,B,hB⟩ := split_blocks σ ℓ (x.val 0) pisot lengths
    obtain ⟨b,D,hD⟩ := split_blocks σ (fun _ => 1) (x.val 0) pisot lengths
    have pa := positive_slope σ ℓ x pl lengths.1 a B hB
    have pb := positive_slope σ (fun _ => 1) x (fun _ => one_pos) lengths.1 b D hD
    have hab := div_pos pa pb
    refine ⟨a/b,hab,clock_of_blocks σ ℓ ⟨B + a/b*D,?_⟩⟩
    intro w hw
    have t := hD w hw
    have ones : len (fun _ => 1) w = (w.length : ℝ) := by
      simp only [len,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one]
    rw [ones] at t
    have e : len ℓ w - a/b*(w.length:ℝ) =
        (len ℓ w - a * len l w) - (a/b) * ((w.length:ℝ) - b * len l w) := by
      rw [mul_sub,← mul_assoc,div_mul_cancel₀ _ pb.ne',sub_sub_sub_cancel_right]
    rw [e]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hab]
    exact add_le_add (hB w hw) (mul_le_mul_of_nonneg_left t hab.le)

theorem all_placements_iff (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β l) (pl : ∀ i, 0 < ℓ i) :
    FlowSpectrum σ ℓ ↔ SymbolSpectrum σ := by
  obtain ⟨c,hc,clock⟩ := natural_clock σ ℓ pisot lengths pl
  exact spectrum_iff σ ℓ pl c hc clock

theorem original_three_way (det : σ.mat.det ≠ 0) (pisot : IsPisotPoly σ.mat.charpoly β)
    (lengths : σ.LengthVec β l) :
    (SplitSlow.TrapFree σ β l ↔ FlowSpectrum σ l) ∧
    (FlowSpectrum σ l ↔ SymbolSpectrum σ) ∧
    (SymbolSpectrum σ ↔ SplitSlow.TrapFree σ β l) := by
  have transfer := all_placements_iff σ l pisot lengths lengths.1
  have noTrap : SplitSlow.TrapFree σ β l := by
    intro T hT o ho real
    exact pisot_of_LCP Ravel.linear_carrier_principle.1 n σ ⟨det,β,pisot⟩
      ⟨β,l,pisot,lengths,T,⟨o,ho,real⟩,fun i hi => ⟨hT.overlap i hi,hT.noncoin i hi⟩,hT.closed⟩
  have spectral (free : SplitSlow.TrapFree σ β l) : FlowSpectrum σ l := by
    intro μ prob inv
    exact SpectralBridge.PisotSpectrum.pure_point
      (σ.invertiblePisot_isPrimitive ⟨det,β,pisot⟩) lengths
      (OverlapCoincidence.realized_finite pisot lengths) free μ inv
  exact ⟨⟨spectral,fun _ => noTrap⟩,transfer,⟨fun _ => noTrap,fun free => transfer.mp (spectral free)⟩⟩
end
end Ravel.Suspension

/-! ## Signed edge lengths and directed traversal -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (s : Fin n → ℝ)

/-- A directed edge is labelled by its signed displacement. -/
def entry (a : Fin n) (x : ℝ) := if s a < 0 then x + |s a| else x
def finish (a : Fin n) (x : ℝ) := if s a < 0 then x else x + |s a|

theorem signed_step (a : Fin n) (x : ℝ) : finish s a x - entry s a x = s a := by
  by_cases h : s a < 0
  · rw [finish,entry,if_pos h,if_pos h,abs_of_neg h,← sub_eq_add_neg,sub_sub_cancel]
  · rw [finish,entry,if_neg h,if_neg h,abs_of_nonneg (le_of_not_gt h),add_sub_cancel_left]

theorem signed_translation (a : Fin n) (x t : ℝ) :
    entry s a (x+t) = entry s a x + t ∧ finish s a (x+t) = finish s a x + t := by
  by_cases h : s a < 0
  · rw [entry,entry,finish,finish,if_pos h,if_pos h,if_pos h,if_pos h,add_right_comm x t]
    exact ⟨rfl,rfl⟩
  · simp only [entry,finish,if_neg h,add_right_comm x t,and_self]

def widths (a : Fin n) := |s a|

theorem directed_tiles (C : Configuration σ.img (widths s)) (i : ℤ) :
    finish s (C.label i) (C.endpoint i) - entry s (C.label i) (C.endpoint i) = s (C.label i) ∧
    (entry s (C.label i) (C.endpoint i) = C.endpoint (i+1) ∧
      finish s (C.label i) (C.endpoint i) = C.endpoint i ∨
    entry s (C.label i) (C.endpoint i) = C.endpoint i ∧
      finish s (C.label i) (C.endpoint i) = C.endpoint (i+1)) := by
  refine ⟨signed_step s _ _,?_⟩
  rw [C.length_eq]
  by_cases h : s (C.label i) < 0
  · exact Or.inl ⟨if_pos h,if_pos h⟩
  · exact Or.inr ⟨if_neg h,if_neg h⟩

theorem literal_placement_iff : Nonempty (Hull σ s) ↔
    ∃ u : Words σ, ∀ k, 0 < s (u.val k) := by
  constructor
  · rintro ⟨T⟩
    let C := (canonicalEncode T).val
    refine ⟨⟨C.label,C.legal⟩,fun k => ?_⟩
    have h := C.increasing (lt_add_one k)
    rw [C.length_eq] at h
    exact pos_of_lt_add_right h
  · rintro ⟨u,hu⟩
    let w := fun a => if 0 < s a then s a else 1
    have pw (a : Fin n) : 0 < w a := by
      by_cases h : 0 < s a
      · exact (show w a = s a from if_pos h).symm ▸ h
      · rw [show w a = 1 from if_neg h]
        exact one_pos
    let C : Configuration σ.img s :=
      { label := u.val
        endpoint := endpoint w u.val 0
        increasing := endpoint_strictMono w pw u.val 0
        length_eq := fun i => by
          rw [endpoint_step,show w (u.val i) = s (u.val i) from if_pos (hu i)]
        covers := endpoint_covers w pw u.val 0
        legal := u.property }
    exact ⟨Quotient.mk _ C⟩

theorem oriented_placement_iff : Nonempty (Hull σ (widths s)) ↔
    ∃ u : Words σ, ∀ k, s (u.val k) ≠ 0 := by
  rw [literal_placement_iff]
  simp only [widths,abs_pos]

theorem signed_units (unit : ∀ i, s i = -1 ∨ s i = 1) :
    FlowSpectrum σ (widths s) ↔ SymbolSpectrum σ := by
  have eq : widths s = fun _ => 1 := by
    funext i
    rcases unit i with h|h
    · rw [widths,h,abs_neg,abs_one]
    · rw [widths,h,abs_one]
  rw [eq]
  exact unit_spectrum_iff σ

theorem signed_finite_clock (nz : ∀ a, s a ≠ 0) (c : ℝ) (hc : 0 < c)
    (fin : ∀ u : Words σ, (Set.range (discrepancy σ (widths s) c u)).Finite) :
    FlowSpectrum σ (widths s) ↔ SymbolSpectrum σ :=
  finite_variations_iff σ _ (fun i => abs_pos.mpr (nz i)) c hc fin

theorem signed_pisot {β : ℝ} {l : Fin n → ℝ} (hp : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β l) (nz : ∀ i, s i ≠ 0) :
    FlowSpectrum σ (widths s) ↔ SymbolSpectrum σ :=
  all_placements_iff σ _ hp len (fun i => abs_pos.mpr (nz i))
end
end Ravel.Suspension

/-! ## Equal-count blocks and their time differences -/

namespace Ravel.Suspension
open MeasureTheory OriginalLegalWordSpace OriginalLegalSourceInterface CompactOriginalPhysicalSource
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open SpectralBridge SpectralBridge.CompactOrbits
open scoped Topology
noncomputable section

variable {n : ℕ} (σ : PisotSpec.Subst n) (ℓ : Fin n → ℝ)

def variations : Set ℝ :=
  {d | ∃ (x y : Words σ) (k : ℕ), d = elapsed σ ℓ x k - elapsed σ ℓ y k}

theorem split_time (u : Words σ) (m k : ℕ) :
    elapsed σ ℓ u ((m+k:ℕ):ℤ) =
      elapsed σ ℓ u m + elapsed σ ℓ (shift σ.img (m:ℤ) u) k := by
  rw [Nat.cast_add,add_comm (m:ℤ),elapsed_add,add_comm]

theorem repeated_time {B : ℝ} (bound : ∀ d ∈ variations σ ℓ, d ≤ B)
    (u v : Words σ) (k m : ℕ) :
    (m:ℝ) * (elapsed σ ℓ v k - B) ≤ elapsed σ ℓ u ((m*k:ℕ):ℤ) ∧
    elapsed σ ℓ u ((m*k:ℕ):ℤ) ≤ (m:ℝ) * (elapsed σ ℓ v k + B) := by
  induction m with
  | zero => simp [elapsed,endpoint_zero]
  | succ m ih =>
    let y := shift σ.img ((m*k:ℕ):ℤ) u
    have lo := bound _ ⟨v,y,k,rfl⟩
    have hi := bound _ ⟨y,v,k,rfl⟩
    rw [Nat.succ_mul,split_time,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    refine ⟨add_le_add ih.1 ?_,add_le_add ih.2 ?_⟩
    · exact sub_le_comm.mp lo
    · exact sub_le_iff_le_add'.mp hi

theorem variation_clock (pos : ∀ i, 0 < ℓ i) (bounded : BddAbove (variations σ ℓ)) :
    ∃ c, 0 < c ∧ BoundedClock σ ℓ c := by
  cases isEmpty_or_nonempty (Words σ) with
  | inl h => exact ⟨1,one_pos,fun u => isEmptyElim u⟩
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨B,upperB⟩ := bounded
    have bound : ∀ d ∈ variations σ ℓ, d ≤ B := fun _ z => upperB z
    have b0 : 0 ≤ B := bound _ ⟨x,x,0,(sub_self _).symm⟩
    obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ ℓ
      ⟨x.val 0,Finset.mem_univ _⟩
    let R : Set ℝ := {r | r = ℓ a ∨ ∃ (u : Words σ) (k : ℕ), 0 < k ∧
      r = (elapsed σ ℓ u k - B) / (k:ℝ)}
    have here : ℓ a ∈ R := Or.inl rfl
    have upper (v : Words σ) (k : ℕ) (hk : 0 < k) :
        (elapsed σ ℓ v k + B) / (k:ℝ) ∈ upperBounds R := by
      intro r hr
      have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      rcases hr with rfl | ⟨u,m,hm,rfl⟩
      · rw [le_div_iff₀ kp,mul_comm,elapsed_block]
        apply le_trans _ (le_add_of_nonneg_right b0)
        have h : ((block v.val 0 k).map (fun _ => ℓ a)).sum ≤
            ((block v.val 0 k).map ℓ).sum :=
          List.sum_le_sum fun i _ => least i (Finset.mem_univ _)
        simpa only [PisotSpec.Subst.len,List.map_const',List.sum_replicate,nsmul_eq_mul,block_length] using h
      · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) kp,mul_comm _ (k:ℝ),mul_comm _ (m:ℝ)]
        have low := (repeated_time σ ℓ bound x u m k).1
        rw [Nat.mul_comm k m] at low
        exact low.trans (repeated_time σ ℓ bound x v k m).2
    have br : BddAbove R := ⟨_,upper x 1 one_pos⟩
    let c := sSup R
    have pc := (pos a).trans_le (le_csSup br here)
    have compare (u : Words σ) (k : ℕ) : |discrepancy σ ℓ c u k| ≤ B := by
      by_cases hk : k = 0
      · subst k
        simpa [discrepancy,elapsed,endpoint_zero] using b0
      have kp : 0 < k := Nat.pos_of_ne_zero hk
      have posK := (Nat.cast_pos (α := ℝ)).mpr kp
      have lo := (div_le_iff₀ posK).mp (le_csSup br (show (elapsed σ ℓ u k - B)/(k:ℝ) ∈ R
        from Or.inr ⟨u,k,kp,rfl⟩))
      have hi := (le_div_iff₀ posK).mp (csSup_le ⟨_,here⟩ (upper u k kp))
      rw [discrepancy,Int.cast_natCast,mul_comm _ c,abs_sub_le_iff]
      exact ⟨sub_le_comm.mp lo,sub_le_iff_le_add'.mpr hi⟩
    refine ⟨c,pc,fun u => ⟨B,?_⟩⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨m,eq⟩ := Int.eq_nat_or_neg j
    rcases eq with rfl|rfl
    · exact (le_abs_self _).trans (compare u m)
    · have e := elapsed_add σ ℓ u (m:ℤ) (-(m:ℤ))
      rw [add_neg_cancel,show elapsed σ ℓ u 0 = 0 from endpoint_zero _ _ _] at e
      have z : discrepancy σ ℓ c u (-(m:ℤ)) =
          -discrepancy σ ℓ c (shift σ.img (-(m:ℤ)) u) m := by
        rw [discrepancy,discrepancy,Int.cast_neg,neg_mul,neg_sub,
          show elapsed σ ℓ u (-(m:ℤ)) = -elapsed σ ℓ (shift σ.img (-(m:ℤ)) u) m
            from eq_neg_of_add_eq_zero_right e.symm]
        rw [sub_neg_eq_add,add_comm,sub_eq_add_neg]
      rw [z]
      exact (neg_le_abs _).trans (compare _ _)

theorem finite_variance_spectrum (nz : ∀ a, ℓ a ≠ 0) (fin : (variations σ (widths ℓ)).Finite) :
    FlowSpectrum σ (widths ℓ) ↔ SymbolSpectrum σ := by
  have pos : ∀ a, 0 < widths ℓ a := fun i => abs_pos.mpr (nz i)
  obtain ⟨c,hc,h⟩ := variation_clock σ _ pos fin.bddAbove
  exact spectrum_iff σ _ pos c hc h
end
end Ravel.Suspension

#print axioms Ravel.Suspension.repoint
#print axioms Ravel.Suspension.finite_elapsed
#print axioms Ravel.Suspension.spectrum_iff
#print axioms Ravel.Suspension.fixed_length_iff
#print axioms Ravel.Suspension.finite_variance_spectrum
#print axioms Ravel.Suspension.all_placements_iff
#print axioms Ravel.Suspension.original_three_way
#print axioms Ravel.Suspension.literal_placement_iff
#print axioms Ravel.Suspension.oriented_placement_iff
#print axioms Ravel.Suspension.directed_tiles
#print axioms Ravel.Suspension.signed_units
#print axioms Ravel.Suspension.signed_pisot

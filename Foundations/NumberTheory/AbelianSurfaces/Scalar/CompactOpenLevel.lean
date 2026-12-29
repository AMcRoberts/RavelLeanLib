/- Ravel Project
Canonical hyperspecial compact open level `integralLevel F = GSp₄(𝓞̂_F)` and
principal congruence subgroups `congruenceLevel F S e ≤ integralLevel F`, with
automatic openness, compactness, and finiteness of all Hecke sheet spaces
`Betti.Sheets K u` (including every standard local `heckeElement F p bad i`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GroupTopology
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CuspidalReduction

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open Matrix Betti NumberField IsDedekindDomain HeightOneSpectrum Topology Filter Set
open ArithmeticDiagram
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section

variable (F : Type) [Field F] [NumberField F]

/-- The integral finite adeles `𝓞̂_F = ∏_v 𝓞_v` inside `𝔸ᶠ[F]`. -/
def intSubring : Subring 𝔸ᶠ[F] where
  carrier := { x | ∀ v : HeightOneSpectrum (𝓞 F), x v ∈ v.adicCompletionIntegers F }
  mul_mem' {a b} ha hb v := mul_mem (ha v) (hb v)
  one_mem' v := one_mem (v.adicCompletionIntegers F)
  add_mem' {a b} ha hb v := add_mem (ha v) (hb v)
  zero_mem' v := zero_mem (v.adicCompletionIntegers F)
  neg_mem' {a} ha v := neg_mem (ha v)

theorem intSubring_isOpen : IsOpen (intSubring F : Set 𝔸ᶠ[F]) := by
  have hle : (cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤
      𝓟 (Set.univ : Set (HeightOneSpectrum (𝓞 F))) := by simp
  have hopen := RestrictedProduct.isOpenEmbedding_inclusion_principal
    (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (A := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fun _ => Valued.isOpen_valuationSubring _) hle
  have heq : (intSubring F : Set 𝔸ᶠ[F]) =
      Set.range (RestrictedProduct.inclusion
        (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
        (fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
        hle) := by
    ext x
    rw [RestrictedProduct.range_inclusion]
    change (∀ v, x v ∈ v.adicCompletionIntegers F) ↔
      ∀ᶠ i in 𝓟 Set.univ, x i ∈ (i.adicCompletionIntegers F : Set (i.adicCompletion F))
    rw [Filter.eventually_principal]
    simp
  rw [heq]
  exact hopen.isOpen_range

theorem intSubring_isCompact : IsCompact (intSubring F : Set 𝔸ᶠ[F]) := by
  haveI : ∀ v : HeightOneSpectrum (𝓞 F), CompactSpace (v.adicCompletionIntegers F) :=
    fun v => integer_compact v
  let incl : (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) → 𝔸ᶠ[F] :=
    fun x => ⟨fun v => (x v).val, Eventually.of_forall fun v => (x v).property⟩
  have hle : (cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤
      𝓟 (Set.univ : Set (HeightOneSpectrum (𝓞 F))) := by simp
  have hcont_incl : Continuous incl := by
    let e : (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) →
        RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
          (fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
          (𝓟 Set.univ) :=
      fun x => ⟨fun v => (x v).val, eventually_principal.mpr fun v _ => (x v).property⟩
    have he_cont : Continuous e := by
      rw [(RestrictedProduct.isEmbedding_coe_of_principal
        (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
        (A := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
        (S := Set.univ)).continuous_iff]
      exact continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
    have hcomp : incl = RestrictedProduct.inclusion _ _ hle ∘ e := rfl
    rw [hcomp]
    exact (RestrictedProduct.isOpenEmbedding_inclusion_principal
      (fun _ => Valued.isOpen_valuationSubring _) hle).continuous.comp he_cont
  have hrange : (intSubring F : Set 𝔸ᶠ[F]) = Set.range incl := by
    ext x
    constructor
    · intro hx
      exact ⟨fun v => ⟨x v, hx v⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩ v
      exact (y v).property
  rw [hrange]
  exact isCompact_range hcont_incl

theorem intSubring_isClosed : IsClosed (intSubring F : Set 𝔸ᶠ[F]) := by
  haveI : T2Space 𝔸ᶠ[F] := finite_t2 F
  exact (intSubring_isCompact F).isClosed

/-- The canonical hyperspecial compact open level subgroup `GSp₄(𝓞̂_F) ≤ FinitePart F`. -/
def integralLevel : Subgroup (FinitePart F) where
  carrier := { g |
    (∀ i j, (standard 𝔸ᶠ[F] g).val i j ∈ intSubring F) ∧
    (∀ i j, (standard 𝔸ᶠ[F] g⁻¹).val i j ∈ intSubring F) ∧
    (multiplier 𝔸ᶠ[F] g).val ∈ intSubring F ∧
    (multiplier 𝔸ᶠ[F] g⁻¹).val ∈ intSubring F }
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
    · change (1 : Four 𝔸ᶠ[F]) i j ∈ intSubring F
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, h]
    · change (1 : Four 𝔸ᶠ[F]) i j ∈ intSubring F
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, h]
    · change (1 : 𝔸ᶠ[F]) ∈ intSubring F
      exact (intSubring F).one_mem
    · change (1 : 𝔸ᶠ[F]) ∈ intSubring F
      exact (intSubring F).one_mem
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
    · change ((standard 𝔸ᶠ[F] a).val * (standard 𝔸ᶠ[F] b).val) i j ∈ intSubring F
      rw [Matrix.mul_apply]
      exact (intSubring F).sum_mem fun k _ => (intSubring F).mul_mem (ha1 i k) (hb1 k j)
    · rw [_root_.mul_inv_rev]
      change ((standard 𝔸ᶠ[F] b⁻¹).val * (standard 𝔸ᶠ[F] a⁻¹).val) i j ∈ intSubring F
      rw [Matrix.mul_apply]
      exact (intSubring F).sum_mem fun k _ => (intSubring F).mul_mem (hb2 i k) (ha2 k j)
    · rw [map_mul, Units.val_mul]
      exact (intSubring F).mul_mem ha3 hb3
    · rw [_root_.mul_inv_rev, map_mul, Units.val_mul]
      exact (intSubring F).mul_mem hb4 ha4
  inv_mem' := by
    rintro a ⟨h1, h2, h3, h4⟩
    exact ⟨h2, by simpa using h1, h4, by simpa using h3⟩

theorem integralLevel_isOpen : IsOpen (integralLevel F : Set (FinitePart F)) := by
  have hc1 : Continuous (fun g : FinitePart F => (standard 𝔸ᶠ[F] g).val) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have hc2 : Continuous (fun g : FinitePart F => (standard 𝔸ᶠ[F] g⁻¹).val) :=
    hc1.comp continuous_inv
  have hc3 : Continuous (fun g : FinitePart F => (multiplier 𝔸ᶠ[F] g).val) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  have hc4 : Continuous (fun g : FinitePart F => (multiplier 𝔸ᶠ[F] g⁻¹).val) :=
    hc3.comp continuous_inv
  have h1 : IsOpen { g : FinitePart F | ∀ i j, (standard 𝔸ᶠ[F] g).val i j ∈ intSubring F } := by
    rw [show { g : FinitePart F | ∀ i j, (standard 𝔸ᶠ[F] g).val i j ∈ intSubring F } =
        ⋂ i, ⋂ j, (fun g : FinitePart F => (standard 𝔸ᶠ[F] g).val i j) ⁻¹' (intSubring F : Set 𝔸ᶠ[F]) by
      ext g; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (intSubring_isOpen F).preimage (hc1.matrix_elem i j)
  have h2 : IsOpen { g : FinitePart F | ∀ i j, (standard 𝔸ᶠ[F] g⁻¹).val i j ∈ intSubring F } := by
    rw [show { g : FinitePart F | ∀ i j, (standard 𝔸ᶠ[F] g⁻¹).val i j ∈ intSubring F } =
        ⋂ i, ⋂ j, (fun g : FinitePart F => (standard 𝔸ᶠ[F] g⁻¹).val i j) ⁻¹' (intSubring F : Set 𝔸ᶠ[F]) by
      ext g; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (intSubring_isOpen F).preimage (hc2.matrix_elem i j)
  have h3 : IsOpen { g : FinitePart F | (multiplier 𝔸ᶠ[F] g).val ∈ intSubring F } :=
    (intSubring_isOpen F).preimage hc3
  have h4 : IsOpen { g : FinitePart F | (multiplier 𝔸ᶠ[F] g⁻¹).val ∈ intSubring F } :=
    (intSubring_isOpen F).preimage hc4
  exact h1.inter (h2.inter (h3.inter h4))

theorem integralLevel_isCompact : IsCompact (integralLevel F : Set (FinitePart F)) := by
  haveI : T2Space 𝔸ᶠ[F] := finite_t2 F
  haveI : T2Space (Four 𝔸ᶠ[F]) := inferInstanceAs (T2Space (Index → Index → 𝔸ᶠ[F]))
  let emb : FinitePart F → ((Four 𝔸ᶠ[F] × (Four 𝔸ᶠ[F])ᵐᵒᵖ) × (𝔸ᶠ[F] × (𝔸ᶠ[F])ᵐᵒᵖ)) :=
    fun g => (Units.embedProduct (Four 𝔸ᶠ[F]) (standard 𝔸ᶠ[F] g),
              Units.embedProduct 𝔸ᶠ[F] (multiplier 𝔸ᶠ[F] g))
  have hclosed_sim : IsClosed (similitudes 𝔸ᶠ[F] : Set ((Four 𝔸ᶠ[F])ˣ × (𝔸ᶠ[F])ˣ)) := by
    have c : Continuous (fun g : (Four 𝔸ᶠ[F])ˣ × (𝔸ᶠ[F])ˣ => g.1.val) :=
      Units.continuous_val.comp continuous_fst
    have t : Continuous (fun g : (Four 𝔸ᶠ[F])ˣ × (𝔸ᶠ[F])ˣ => g.1.valᵀ) :=
      continuous_matrix fun i j => c.matrix_elem j i
    have r : Continuous (fun g : (Four 𝔸ᶠ[F])ˣ × (𝔸ᶠ[F])ˣ => g.2.val • Matrix.J (Fin 2) 𝔸ᶠ[F]) :=
      (Units.continuous_val.comp continuous_snd).smul continuous_const
    exact isClosed_eq ((t.matrix_mul continuous_const).matrix_mul c) r
  have hemb : Topology.IsClosedEmbedding emb :=
    (Units.isClosedEmbedding_embedProduct.prodMap Units.isClosedEmbedding_embedProduct).comp
      hclosed_sim.isClosedEmbedding_subtypeVal
  let boxM : Set (Four 𝔸ᶠ[F]) := { M | ∀ i j, M i j ∈ intSubring F }
  have hboxM : IsCompact boxM := by
    have heq : boxM = Set.univ.pi (fun _ : Index => Set.univ.pi (fun _ : Index =>
        (intSubring F : Set 𝔸ᶠ[F]))) := by
      ext M
      constructor
      · intro h i _ j _
        exact h i j
      · intro h i j
        exact h i trivial j trivial
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => intSubring_isCompact F
  let boxMop : Set (Four 𝔸ᶠ[F])ᵐᵒᵖ := (MulOpposite.op : Four 𝔸ᶠ[F] → (Four 𝔸ᶠ[F])ᵐᵒᵖ) '' boxM
  have hboxMop : IsCompact boxMop := hboxM.image MulOpposite.continuous_op
  let boxOop : Set (𝔸ᶠ[F])ᵐᵒᵖ := (MulOpposite.op : 𝔸ᶠ[F] → (𝔸ᶠ[F])ᵐᵒᵖ) '' (intSubring F : Set 𝔸ᶠ[F])
  have hboxOop : IsCompact boxOop := (intSubring_isCompact F).image MulOpposite.continuous_op
  let bigBox : Set ((Four 𝔸ᶠ[F] × (Four 𝔸ᶠ[F])ᵐᵒᵖ) × (𝔸ᶠ[F] × (𝔸ᶠ[F])ᵐᵒᵖ)) :=
    (boxM ×ˢ boxMop) ×ˢ ((intSubring F : Set 𝔸ᶠ[F]) ×ˢ boxOop)
  have hbig : IsCompact bigBox := (hboxM.prod hboxMop).prod ((intSubring_isCompact F).prod hboxOop)
  have hsub : emb '' (integralLevel F : Set (FinitePart F)) ⊆ bigBox := by
    rintro _ ⟨g, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨⟨h1, ⟨(standard 𝔸ᶠ[F] g⁻¹).val, h2, rfl⟩⟩, ⟨h3, ⟨(multiplier 𝔸ᶠ[F] g⁻¹).val, h4, rfl⟩⟩⟩
  have hclosed_im : IsClosed (emb '' (integralLevel F : Set (FinitePart F))) :=
    hemb.isClosedMap _ ((integralLevel F).isClosed_of_isOpen (integralLevel_isOpen F))
  have hcomp_im : IsCompact (emb '' (integralLevel F : Set (FinitePart F))) :=
    hbig.of_isClosed_subset hclosed_im hsub
  exact (hemb.isCompact_preimage hcomp_im).of_isClosed_subset
    ((integralLevel F).isClosed_of_isOpen (integralLevel_isOpen F))
    (Set.subset_preimage_image emb _)

/-- Every double-coset Hecke sheet space `Betti.Sheets (integralLevel F) u` is automatically
finite (including every standard local Hecke element `heckeElement F p bad i`). -/
theorem integralLevel_sheets_finite (u : FinitePart F) :
    Finite (Sheets (integralLevel F) u) :=
  sheets_finite (integralLevel F) u (integralLevel_isCompact F) (integralLevel_isOpen F)

/-- Any open subgroup `K ≤ integralLevel F` is automatically compact and has finite Hecke
sheet spaces `Betti.Sheets K u` at EVERY `u : FinitePart F`. -/
theorem open_sub_integralLevel_compact {K : Subgroup (FinitePart F)}
    (hsub : K ≤ integralLevel F) (hop : IsOpen (K : Set (FinitePart F))) :
    IsCompact (K : Set (FinitePart F)) :=
  (integralLevel_isCompact F).of_isClosed_subset (K.isClosed_of_isOpen hop) hsub

theorem open_sub_integralLevel_sheets_finite {K : Subgroup (FinitePart F)}
    (hsub : K ≤ integralLevel F) (hop : IsOpen (K : Set (FinitePart F)))
    (u : FinitePart F) :
    Finite (Sheets K u) :=
  sheets_finite K u (open_sub_integralLevel_compact F hsub hop) hop

/-- Automatic finiteness of all standard local Hecke sheet spaces `heckeElement F p bad i`
for ANY open subgroup `K ≤ integralLevel F`. -/
theorem heckeElement_sheets_finite (p : ℕ) (bad : Finset (Surface.Place F))
    {K : Subgroup (FinitePart F)} (hsub : K ≤ integralLevel F)
    (hop : IsOpen (K : Set (FinitePart F))) (i : Surface.Away F p bad × Fin 3) :
    Finite (Sheets K (heckeElement F p bad i)) :=
  open_sub_integralLevel_sheets_finite F hsub hop (heckeElement F p bad i)

/-- **Principal congruence subgroup** of `GSp₄(𝓞̂_F)` at a finite set of finite places `S`
with depths `e : HeightOneSpectrum (𝓞 F) → ℕ`: elements of `integralLevel F` congruent to
`1` modulo `ϖ_v^(e v)` at every `v ∈ S`. -/
def congruenceLevel (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) : Subgroup (FinitePart F) where
  carrier := { g | g ∈ integralLevel F ∧
    ∀ v ∈ S,
      (∀ i j, Valued.v ((standard 𝔸ᶠ[F] g).val i j v - (1 : Four (v.adicCompletion F)) i j) ≤
        WithZero.exp (-(e v : ℤ))) ∧
      Valued.v ((multiplier 𝔸ᶠ[F] g).val v - 1) ≤ WithZero.exp (-(e v : ℤ)) }
  one_mem' := by
    refine ⟨(integralLevel F).one_mem, fun v _ => ⟨fun i j => ?_, ?_⟩⟩
    · change Valued.v ((1 : Four 𝔸ᶠ[F]) i j v - (1 : Four (v.adicCompletion F)) i j) ≤ _
      have heq : (1 : Four 𝔸ᶠ[F]) i j v = (1 : Four (v.adicCompletion F)) i j := by
        by_cases h : i = j
        · subst h; simp only [Matrix.one_apply_eq]; rfl
        · simp only [Matrix.one_apply_ne h]; rfl
      rw [heq, sub_self, map_zero]
      exact zero_le
    · change Valued.v ((1 : 𝔸ᶠ[F]) v - 1) ≤ _
      have heq : (1 : 𝔸ᶠ[F]) v = 1 := rfl
      rw [heq, sub_self, map_zero]
      exact zero_le
  mul_mem' := by
    rintro a b ⟨ha, haS⟩ ⟨hb, hbS⟩
    refine ⟨(integralLevel F).mul_mem ha hb, fun v hv => ?_⟩
    obtain ⟨haM, haμ⟩ := haS v hv
    obtain ⟨hbM, hbμ⟩ := hbS v hv
    refine ⟨fun i j => ?_, ?_⟩
    · have hdecomp : (standard 𝔸ᶠ[F] (a * b)).val i j v - (1 : Four (v.adicCompletion F)) i j =
          (∑ k : Index, ((standard 𝔸ᶠ[F] a).val i k v - (1 : Four (v.adicCompletion F)) i k) *
            (standard 𝔸ᶠ[F] b).val k j v) +
          ((standard 𝔸ᶠ[F] b).val i j v - (1 : Four (v.adicCompletion F)) i j) := by
        change (∑ k : Index, (standard 𝔸ᶠ[F] a).val i k v * (standard 𝔸ᶠ[F] b).val k j v) - _ = _
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ k : Index, (1 : Four (v.adicCompletion F)) i k * (standard 𝔸ᶠ[F] b).val k j v) =
            (standard 𝔸ᶠ[F] b).val i j v := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h1]
        ring
      rw [hdecomp]
      refine Valuation.map_add_le _ ?_ (hbM i j)
      refine Valuation.map_sum_le _ fun k _ => ?_
      rw [Valuation.map_mul]
      have hbi : Valued.v ((standard 𝔸ᶠ[F] b).val k j v) ≤ 1 := hb.1 k j v
      exact (mul_le_mul_of_nonneg_left hbi zero_le).trans (by simpa using haM i k)
    · have hdecomp : (multiplier 𝔸ᶠ[F] (a * b)).val v - 1 =
          ((multiplier 𝔸ᶠ[F] a).val v - 1) * (multiplier 𝔸ᶠ[F] b).val v +
          ((multiplier 𝔸ᶠ[F] b).val v - 1) := by
        change (multiplier 𝔸ᶠ[F] a).val v * (multiplier 𝔸ᶠ[F] b).val v - 1 = _
        ring
      rw [hdecomp]
      refine Valuation.map_add_le _ ?_ hbμ
      rw [Valuation.map_mul]
      have hbi : Valued.v ((multiplier 𝔸ᶠ[F] b).val v) ≤ 1 := hb.2.2.1 v
      exact (mul_le_mul_of_nonneg_left hbi zero_le).trans (by simpa using haμ)
  inv_mem' := by
    rintro a ⟨ha, haS⟩
    refine ⟨(integralLevel F).inv_mem ha, fun v hv => ?_⟩
    obtain ⟨haM, haμ⟩ := haS v hv
    refine ⟨fun i j => ?_, ?_⟩
    · have hmul : ∑ k : Index, (standard 𝔸ᶠ[F] a⁻¹).val i k v * (standard 𝔸ᶠ[F] a).val k j v =
          (1 : Four (v.adicCompletion F)) i j := by
        have h1 : ((standard 𝔸ᶠ[F] a⁻¹).val * (standard 𝔸ᶠ[F] a).val) i j v =
            (1 : Four 𝔸ᶠ[F]) i j v := by
          have hinv : (standard 𝔸ᶠ[F] a⁻¹).val * (standard 𝔸ᶠ[F] a).val = 1 := by
            rw [map_inv]
            exact Units.inv_mul (standard 𝔸ᶠ[F] a)
          exact congrFun (congrFun (congrArg (fun M : Four 𝔸ᶠ[F] => fun x y => M x y v) hinv) i) j
        have h2 : (1 : Four 𝔸ᶠ[F]) i j v = (1 : Four (v.adicCompletion F)) i j := by
          by_cases h : i = j
          · subst h; simp only [Matrix.one_apply_eq]; rfl
          · simp only [Matrix.one_apply_ne h]; rfl
        rw [← h2, ← h1, Matrix.mul_apply]
        have heval_sum : ∀ (s : Finset Index) (f : Index → 𝔸ᶠ[F]),
            (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
          intro s f
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
        rw [heval_sum]
        rfl
      have hdecomp : (standard 𝔸ᶠ[F] a⁻¹).val i j v - (1 : Four (v.adicCompletion F)) i j =
          -(∑ k : Index, (standard 𝔸ᶠ[F] a⁻¹).val i k v *
            ((standard 𝔸ᶠ[F] a).val k j v - (1 : Four (v.adicCompletion F)) k j)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hmul]
        have h1 : (∑ k : Index, (standard 𝔸ᶠ[F] a⁻¹).val i k v * (1 : Four (v.adicCompletion F)) k j) =
            (standard 𝔸ᶠ[F] a⁻¹).val i j v := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [h1]
        ring
      rw [hdecomp, Valuation.map_neg]
      refine Valuation.map_sum_le _ fun k _ => ?_
      rw [Valuation.map_mul]
      have hai : Valued.v ((standard 𝔸ᶠ[F] a⁻¹).val i k v) ≤ 1 := ha.2.1 i k v
      exact (mul_le_mul_of_nonneg_right hai zero_le).trans (by simpa using haM k j)
    · have hmul : (multiplier 𝔸ᶠ[F] a⁻¹).val v * (multiplier 𝔸ᶠ[F] a).val v = 1 := by
        have hinv : (multiplier 𝔸ᶠ[F] a⁻¹).val * (multiplier 𝔸ᶠ[F] a).val = 1 := by
          rw [map_inv]
          exact Units.inv_mul (multiplier 𝔸ᶠ[F] a)
        exact congrArg (fun u : 𝔸ᶠ[F] => u v) hinv
      have hdecomp : (multiplier 𝔸ᶠ[F] a⁻¹).val v - 1 =
          -((multiplier 𝔸ᶠ[F] a⁻¹).val v * ((multiplier 𝔸ᶠ[F] a).val v - 1)) := by
        linear_combination hmul
      rw [hdecomp, Valuation.map_neg, Valuation.map_mul]
      have hai : Valued.v ((multiplier 𝔸ᶠ[F] a⁻¹).val v) ≤ 1 := ha.2.2.2 v
      exact (mul_le_mul_of_nonneg_right hai zero_le).trans (by simpa using haμ)

theorem congruenceLevel_le_integral (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) :
    congruenceLevel F S e ≤ integralLevel F :=
  fun _ h => h.1

theorem congruenceLevel_isOpen (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) :
    IsOpen (congruenceLevel F S e : Set (FinitePart F)) := by
  have heval (v : HeightOneSpectrum (𝓞 F)) : Continuous (fun x : 𝔸ᶠ[F] => x v) :=
    RestrictedProduct.continuous_eval v
  have hcM (i j : Index) (v : HeightOneSpectrum (𝓞 F)) :
      Continuous (fun g : FinitePart F =>
        (standard 𝔸ᶠ[F] g).val i j v - (1 : Four (v.adicCompletion F)) i j) :=
    ((heval v).comp ((Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)).matrix_elem i j)).sub
      continuous_const
  have hcμ (v : HeightOneSpectrum (𝓞 F)) :
      Continuous (fun g : FinitePart F => (multiplier 𝔸ᶠ[F] g).val v - 1) :=
    ((heval v).comp (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))).sub
      continuous_const
  have hball (v : HeightOneSpectrum (𝓞 F)) :
      IsOpen { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(e v : ℤ)) } := by
    let ϖ : v.adicCompletion F := algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F v.intValuation_exists_uniformizer.choose)
    have hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ) := by
      change Valued.v (algebraMap F (v.adicCompletion F) _) = _
      rw [val_global, HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_exists_uniformizer.choose_spec
    have hpow : Valued.v (ϖ ^ e v) = WithZero.exp (-(e v : ℤ)) := by
      rw [map_pow, hϖ, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    have hne : ϖ ^ e v ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpow
      exact WithZero.zero_ne_coe hpow
    have heq : { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(e v : ℤ)) } =
        (fun x : v.adicCompletion F => (ϖ ^ e v)⁻¹ * x) ⁻¹'
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_ofPred_eq]
      change Valued.v x ≤ WithZero.exp (-(e v : ℤ)) ↔ Valued.v ((ϖ ^ e v)⁻¹ * x) ≤ 1
      rw [map_mul, map_inv₀, hpow]
      constructor
      · intro hx
        calc (WithZero.exp (-(e v : ℤ)))⁻¹ * Valued.v x
            ≤ (WithZero.exp (-(e v : ℤ)))⁻¹ * WithZero.exp (-(e v : ℤ)) :=
              mul_le_mul_of_nonneg_left hx zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.coe_ne_zero
      · intro hx
        calc Valued.v x = WithZero.exp (-(e v : ℤ)) * ((WithZero.exp (-(e v : ℤ)))⁻¹ * Valued.v x) := by
              rw [← mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, one_mul]
          _ ≤ WithZero.exp (-(e v : ℤ)) * 1 := mul_le_mul_of_nonneg_left hx zero_le
          _ = WithZero.exp (-(e v : ℤ)) := mul_one _
    rw [heq]
    exact (Valued.isOpen_valuationSubring (v.adicCompletion F)).preimage
      (continuous_const.mul continuous_id)
  have hS : IsOpen { g : FinitePart F | ∀ v ∈ S,
      (∀ i j, Valued.v ((standard 𝔸ᶠ[F] g).val i j v - (1 : Four (v.adicCompletion F)) i j) ≤
        WithZero.exp (-(e v : ℤ))) ∧
      Valued.v ((multiplier 𝔸ᶠ[F] g).val v - 1) ≤ WithZero.exp (-(e v : ℤ)) } := by
    have heq : { g : FinitePart F | ∀ v ∈ S,
        (∀ i j, Valued.v ((standard 𝔸ᶠ[F] g).val i j v - (1 : Four (v.adicCompletion F)) i j) ≤
          WithZero.exp (-(e v : ℤ))) ∧
        Valued.v ((multiplier 𝔸ᶠ[F] g).val v - 1) ≤ WithZero.exp (-(e v : ℤ)) } =
        ⋂ v ∈ S, (⋂ i, ⋂ j, (fun g : FinitePart F =>
            (standard 𝔸ᶠ[F] g).val i j v - (1 : Four (v.adicCompletion F)) i j) ⁻¹'
              { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(e v : ℤ)) }) ∩
          ((fun g : FinitePart F => (multiplier 𝔸ᶠ[F] g).val v - 1) ⁻¹'
            { x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(e v : ℤ)) }) := by
      ext g; simp
    rw [heq]
    exact S.finite_toSet.isOpen_biInter fun v _ =>
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        (hball v).preimage (hcM i j v)).inter ((hball v).preimage (hcμ v))
  exact (integralLevel_isOpen F).inter hS

theorem congruenceLevel_isCompact (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) :
    IsCompact (congruenceLevel F S e : Set (FinitePart F)) :=
  open_sub_integralLevel_compact F (congruenceLevel_le_integral F S e)
    (congruenceLevel_isOpen F S e)

theorem congruenceLevel_sheets_finite (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (u : FinitePart F) :
    Finite (Sheets (congruenceLevel F S e) u) :=
  open_sub_integralLevel_sheets_finite F (congruenceLevel_le_integral F S e)
    (congruenceLevel_isOpen F S e) u

#print axioms integralLevel_isOpen
#print axioms integralLevel_isCompact
#print axioms integralLevel_sheets_finite
#print axioms heckeElement_sheets_finite
#print axioms congruenceLevel_isOpen
#print axioms congruenceLevel_isCompact
#print axioms congruenceLevel_sheets_finite

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Places

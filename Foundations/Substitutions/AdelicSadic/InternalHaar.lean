/- Ravel Project, various models
Normalized Haar law of the finite-place coordinate. Every cylinder at
depth n has exactly the reciprocal determinant mass. -/
import Foundations.Substitutions.AdelicSadic.InternalAction
namespace PisotSpec.AdelicSadic
open Matrix Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
attribute [local instance] discrete_residue

instance internalMeasurable : MeasurableSpace (Internal M) := borel (Internal M)
instance internalBorel : BorelSpace (Internal M) := ⟨rfl⟩

def whole (det : M.det ≠ 0) : PositiveCompacts (Internal M) where
  carrier := Set.univ
  isCompact' := by have := compact_internal M det; exact isCompact_univ
  interior_nonempty' := by simp

def internalHaar (det : M.det ≠ 0) := Measure.addHaarMeasure (whole M det)
instance internalHaar_invariant (det : M.det ≠ 0) :
    (internalHaar M det).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

instance internalHaar_probability (det : M.det ≠ 0) :
    IsProbabilityMeasure (internalHaar M det) :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole M det)⟩

def cylinder (k : ℕ) (u : Residue M k) := {x : Internal M | read M k x = u}

theorem cylinder_clopen (k : ℕ) (u : Residue M k) : IsClopen (cylinder M k u) :=
  ⟨(isClosed_discrete ({u} : Set (Residue M k))).preimage (continuous_read M k),
    (isOpen_discrete ({u} : Set (Residue M k))).preimage (continuous_read M k)⟩

theorem cylinder_mass (det : M.det ≠ 0) (k : ℕ) (u : Residue M k) :
    internalHaar M det (cylinder M k u) = (↑(M.det.natAbs ^ k) : ℝ≥0∞)⁻¹ := by
  classical
  let μ := internalHaar M det
  have fin : Finite (Residue M k) := Nat.finite_of_card_ne_zero
    (by rw [residue_card M det]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr det))
  let ft := Fintype.ofFinite (Residue M k)
  have same (v : Residue M k) : μ (cylinder M k v) = μ (cylinder M k u) := by
    obtain ⟨g,hg⟩ := read_onto M k (u-v)
    have e : cylinder M k v = (fun x => g+x) ⁻¹' cylinder M k u := by
      ext x
      change read M k x = v ↔ read M k (g+x) = u
      rw [map_add,hg]
      constructor
      · intro h; rw [h,sub_add_cancel]
      · intro h; exact add_left_cancel (h.trans (sub_add_cancel u v).symm)
    rw [e,measure_preimage_add]
  have dis : Pairwise (Function.onFun Disjoint (cylinder M k)) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun x h g => ne ((show read M k x = i from h).symm.trans g)
  have cover : ⋃ v, cylinder M k v = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨read M k x,rfl⟩
  have t := measure_iUnion (μ := μ) dis (fun i => (cylinder_clopen M k i).isClosed.measurableSet)
  rw [cover,measure_univ,tsum_fintype] at t
  simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,residue_card M det] at t
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans t.symm)

theorem act_haar (det : M.det ≠ 0) (k : ℕ) (s : Set (Internal M)) :
    internalHaar M det (act M k '' s) =
      (↑(M.det.natAbs ^ k) : ℝ≥0∞)⁻¹ * internalHaar M det s := by
  have := compact_internal M det
  have fin (n) : Finite (Residue M n) := Nat.finite_of_card_ne_zero
    (by rw [residue_card M det]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr det))
  let μ := internalHaar M det
  let ν := μ.comap (act M k)
  have emb := ((continuous_act M k).isClosedEmbedding (act_injective M det k)).measurableEmbedding
  have eq (t : Set (Internal M)) : ν t = μ (act M k '' t) := emb.comap_apply μ t
  have wholeMass : ν Set.univ = (↑(M.det.natAbs ^ k) : ℝ≥0∞)⁻¹ := by
    rw [eq,Set.image_univ,show Set.range (act M k) = cylinder M k 0 from
      Set.ext fun x => act_range M det k x]
    exact cylinder_mass M det k 0
  have : IsFiniteMeasure ν := ⟨by rw [eq]; exact measure_lt_top _ _⟩
  have : ν.IsAddLeftInvariant := by
    constructor
    intro g
    ext t ht
    have e : act M k '' ((fun x => g+x) ⁻¹' t) =
        (fun x => act M k g + x) ⁻¹' (act M k '' t) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨g+y,hy,map_add _ _ _⟩
      · rintro ⟨y,hy,e⟩
        refine ⟨y-g,?_,?_⟩
        · simpa [Set.mem_preimage] using hy
        · rw [map_sub,e,add_sub_cancel_left]
    rw [Measure.map_apply (by fun_prop) ht,eq,e,measure_preimage_add,eq]
  have ct (n) : Countable (Residue M n) := by have := fin n; infer_instance
  have st (n) : SecondCountableTopology (Residue M n) := by have := ct n; infer_instance
  have sc : SecondCountableTopology (∀ n, Residue M n) := by infer_instance
  have sc2 : SecondCountableTopology (Internal M) := Topology.IsInducing.subtypeVal.secondCountableTopology
  have q : ν = ν Set.univ • μ := Measure.addHaarMeasure_unique ν (whole M det)
  change μ _ = _ * μ _
  rw [← eq,q,Measure.smul_apply,wholeMass]
  rfl
end
end PisotSpec.AdelicSadic

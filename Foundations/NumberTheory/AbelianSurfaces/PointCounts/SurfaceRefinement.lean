import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceSigned

/-! Recover the value on every individual sheet from a common finer
level. The subgroup is chosen before the section, the frame, and the
operator. At each later cutoff the same evaluation is recovered. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG
open scoped Classical
noncomputable section

variable (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]
    (op : IsOpen (K : Set FiniteG)) (hc : IsCompact (K : Set FiniteG))

def commonLevelAt (n : ℕ) : Subgroup FiniteG :=
  K ⊓ ⨅ i : ↥(window K op n), K.comap (MulAut.conj (position K i.val)⁻¹).toMonoidHom

theorem common_mem (n : ℕ) (k : FiniteG) :
    k ∈ commonLevelAt K op n ↔ k ∈ K ∧
      ∀ i : ↥(window K op n), (position K i.val)⁻¹ * k * position K i.val ∈ K := by
  rw [commonLevelAt,Subgroup.mem_inf,Subgroup.mem_iInf]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  change (position K i.val)⁻¹ * k * ((position K i.val)⁻¹)⁻¹ ∈ K ↔ _
  rw [inv_inv]

theorem common_open (n : ℕ) : IsOpen (commonLevelAt K op n : Set FiniteG) := by
  have eq : (commonLevelAt K op n : Set FiniteG) = (K : Set FiniteG) ∩
      ⋂ i : ↥(window K op n),
        (fun k => (position K i.val)⁻¹ * k * position K i.val) ⁻¹' (K : Set FiniteG) := by
    ext k
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe,common_mem]
  rw [eq]
  exact op.inter (isOpen_iInter_of_finite fun _ => op.preimage (by fun_prop))

include hc in
theorem common_compact (n : ℕ) : IsCompact (commonLevelAt K op n : Set FiniteG) :=
  hc.of_isClosed_subset ((commonLevelAt K op n).isClosed_of_isOpen (common_open K op n))
    (show commonLevelAt K op n ≤ K from inf_le_left)

theorem common_refines : Antitone (commonLevelAt K op) := by
  intro n m nm k hk
  obtain ⟨base,all⟩ := (common_mem K op m k).mp hk
  refine (common_mem K op n k).mpr ⟨base,fun i => ?_⟩
  exact all ⟨i.val,(in_window K op m i.val).mpr (((in_window K op n i.val).mp i.property).trans nm)⟩

def fineMean (compact : IsCompact (K : Set FiniteG)) (n : ℕ)
    (f : sections K) (z : FrameOrbit ℚ) (b : FiniteG) : ℂ := by
  letI : ∀ u, Fintype (Sheets (commonLevelAt K op n) u) :=
    fun u => @Fintype.ofFinite _ (Betti.sheets_finite _ u
      (common_compact K op compact n) (common_open K op n))
  exact ATG.average (commonLevelAt K op n) (f.val z)
    (fun a k hk => f.property.2.1 z a k ((common_mem K op n k).mp hk).1) b

/-- A whole double coset turns on at one index. This also applies to
the result of every operator on the original level, without recutting
its action into operators at the smaller level. -/
theorem recover_all (b : FiniteG) (n : ℕ) (hi : cellIndex K op (DoubleCoset.mk K K b) ≤ n)
    (f : sections K) (z : FrameOrbit ℚ) :
    fineMean K op hc n f z b = f.val z b := by
  obtain ⟨i,⟨visible,k,eq⟩,_⟩ := covers K op b
  let : ∀ u, Fintype (Sheets (commonLevelAt K op n) u) :=
    fun u => @Fintype.ofFinite _ (Betti.sheets_finite _ u
      (common_compact K op hc n) (common_open K op n))
  have same (s : Sheets (commonLevelAt K op n) b) :
      f.val z (stepAt (commonLevelAt K op n) b s) = f.val z b := by
    let d := position K i
    have mem := ((common_mem K op n _).mp s.out.property).2 ⟨i,visible n hi⟩
    have fix := f.property.2.1 z d (d⁻¹ * s.out.val * d) mem
    rw [← mul_assoc _ (_⁻¹ * s.out.val) _,mul_inv_cancel_left] at fix
    let l := s.out.val
    change f.val z (l*b) = f.val z b
    change f.val z (l*d) = f.val z d at fix
    have e : b = d * k.val := eq
    rw [e,← mul_assoc,f.property.2.1 _ _ _ k.property,f.property.2.1 _ _ _ k.property,fix]
  unfold fineMean
  apply mul_left_cancel₀ (sheet_nonzero (commonLevelAt K op n) b)
  rw [← sheet_average]
  simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Exact recovery of the original values as soon as their prescribed
means agree. The test is local to the one cell being read. -/
theorem keep_values {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (r : Address K → ℂ) (b : FiniteG) :
    sheetValueAt K L r hc b = sampleSheet K r b ↔
      ATG.average K (sampleSheet K r) (sample_fixed K hc r) b = jointValue K L b := by
  rw [sheetValueAt,← add_sub_assoc,sub_eq_iff_eq_add]
  constructor
  · intro eq
    exact (add_left_cancel ((add_comm _ _).trans eq)).symm
  intro eq
  rw [eq,add_comm]

#print axioms keep_values
#print axioms recover_all
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts

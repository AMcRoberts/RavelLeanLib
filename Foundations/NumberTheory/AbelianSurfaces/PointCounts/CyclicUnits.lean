import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicTranspose
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Analysis.Complex.Cardinality

open scoped NumberField.AdeleRing
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix ATG PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Cardinal
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem residue_character (A : Type) [CommRing A] [Nontrivial A] [Algebra ℂ A]
    (small : Module.rank ℂ A ≤ ℵ₀) : Nonempty (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ ℂ m
  have bound := (q.toLinearMap.rank_le_of_surjective
    (Ideal.Quotient.mkₐ_surjective ℂ m)).trans small
  have alg : Algebra.IsIntegral ℂ (A ⧸ m) := by
    constructor
    intro x
    apply IsAlgebraic.isIntegral
    by_contra ht
    have tr : Transcendental ℂ x := ht
    have le := tr.linearIndependent_sub_inv.cardinal_le_rank.trans bound
    rw [mk_complex] at le
    exact aleph0_lt_continuum.not_ge le
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ) (K:=A ⧸ m))
  exact ⟨e.symm.toAlgHom.comp q⟩

theorem units_character {A : Type} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    (bound : Module.rank ℂ A ≤ ℵ₀) (s : Set A) (hs : s.Countable)
    (reg : s ⊆ nonZeroDivisors A) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ a ∈ s, χ a ≠ 0 := by
  let M := Submonoid.closure s
  let B := Localization M
  have mono : M ≤ nonZeroDivisors A := Submonoid.closure_le.mpr reg
  have inj := IsLocalization.injective B mono
  let _ : Nontrivial B := ⟨_,_,inj.ne (zero_ne_one : (0:A) ≠ 1)⟩
  let _ : Countable s := Set.countable_coe_iff.mpr hs
  have small : Countable M := by
    unfold M
    rw [Submonoid.closure_eq_mrange]
    let _ : Countable (FreeMonoid s) := inferInstanceAs (Countable (List s))
    exact Set.countable_coe_iff.mpr (Set.countable_range (FreeMonoid.lift ((↑) : s → A)))
  let b := Module.Free.chooseBasis ℂ A
  let I := Module.Free.ChooseBasisIndex ℂ A
  have ci : Countable I := mk_le_aleph0_iff.mp (b.linearIndependent.cardinal_le_rank.trans bound)
  let f := IsScalarTower.toAlgHom ℂ A B
  let gen (i : I × M) := f (b i.1) * IsLocalization.mk' B 1 i.2
  have span : Submodule.span ℂ (Set.range gen) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,d,e⟩ := IsLocalization.exists_mk'_eq M x
    rw [← e,IsLocalization.mk'_eq_mul_mk'_one]
    change f a * _ ∈ _
    rw [← b.linearCombination_repr a,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,d),rfl⟩)
  have size : Module.rank ℂ B ≤ ℵ₀ := by
    have h := rank_span_le (R:=ℂ) (Set.range gen)
    rw [span,rank_top] at h
    exact h.trans (le_aleph0_iff_set_countable.mpr (Set.countable_range gen))
  obtain ⟨χ⟩ := residue_character B size
  refine ⟨χ.comp f,fun a ha => ?_⟩
  have hu : IsUnit (f a) := IsLocalization.map_units B (⟨a,Submonoid.subset_closure ha⟩ : M)
  exact (hu.map χ).ne_zero

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
open NumberField RamanujanBound.Statement PointCounts.GlobalGLn.Challenge
open scoped NumberField.AdeleRing

theorem central_matrix (p : LocalHecke.Prime) (n : ℕ) :
    glHecke p n n ∈ Subgroup.center (LocalGL p n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  have e : (glHecke p n n).val = Matrix.diagonal (fun _ : Fin n => (localPi p).val) := by
    unfold glHecke glDiag
    simp only [Fin.isLt,if_true]
  rw [e]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]

theorem central_action (r : Rows) (h : r.j = n) (φ : space n)
    (unr : IsUnramified r.p φ.val) (g : G) :
    (sheets r φ).val g = φ.val (g * matrixAt r.p (glHecke r.p n n)) := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  have cent : glHecke r.p n r.j ∈ Subgroup.center (LocalGL r.p n) := by
    rw [h]; exact central_matrix _ _
  let _ : Subsingleton r.Sheet := central_singleton _ _ cent
  let s : r.Sheet := QuotientGroup.mk (1 : glK r.p n)
  rw [read_sheets]
  refine (Fintype.sum_subsingleton _ s).trans ?_
  have mem : s.out.val ∈ maximalCompact n r.p := by rw [compact_eq]; exact s.out.property
  rw [Subgroup.mem_center_iff.mp cent s.out.val,map_mul,← mul_assoc,unr _ mem,h]

#print axioms units_character
#print axioms central_action
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

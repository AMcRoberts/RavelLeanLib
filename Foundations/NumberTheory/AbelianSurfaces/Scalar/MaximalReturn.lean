/- Ravel Project, various models
Apply the bounded-family and greatest-cardinality step of
PisotSpec.NoRealTrap.largest_family to the actual p-torsion in the
ordered-frame kernels. The maximum gives the exact eventual growth law. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CommonReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "T" => torsionQuad (p := p) A 1
local notation "Y" => principalOrbit A d

def absorbed (n : ℕ) := (K) n ⊓ T

theorem absorbed_finite (n : ℕ) : Finite (absorbed A d n) :=
  (quad_finite A d 1).subset (show (absorbed A d n : Set (Quad A)) ⊆ (T) from
    fun _ hx => hx.2)

theorem largest_absorbed :
    ∃ M : ℕ, ∀ n ≥ M, absorbed A d n = absorbed A d M := by
  classical
  have ft : Finite (T) := quad_finite A d 1
  let size (n) := Nat.card (absorbed A d n)
  let occurs (k : ℕ) := ∃ n, size n = k
  have cap (n) : size n ≤ Nat.card (T) :=
    AddSubgroup.card_le_of_le (show absorbed A d n ≤ (T) from inf_le_right)
  obtain ⟨M,hM⟩ := (show occurs (Nat.findGreatest occurs (Nat.card (T))) from
    Nat.findGreatest_spec (P := occurs) (cap 0) ⟨0,rfl⟩)
  refine ⟨M,fun n le => Eq.symm ?_⟩
  have := absorbed_finite A d n
  apply AddSubgroup.eq_of_le_of_card_ge (show absorbed A d M ≤ absorbed A d n from
    inf_le_inf_right _ (kernel_mono A d.basis (H) le))
  change size n ≤ size M
  rw [hM]
  exact Nat.le_findGreatest (cap n) ⟨n,rfl⟩

theorem loss_index (m : ℕ) :
    lossCount A d m 1 = (absorbed A d (m+1)).relIndex (T) := by
  unfold lossCount lost absorbed
  rw [AddSubgroup.inf_relIndex_right,← AddSubgroup.relIndex_ker]
  have h : ((Q) (m+1)).ker = (K) (m+1) := by
    ext x; exact project_zero A d.basis (H) _ _
  rw [h]

theorem loss_power (m : ℕ) : ∃ r : ℕ, lossCount A d m 1 = p^r := by
  let S := lost A d m 1
  have : Finite S := lost_finite A d m 1
  have gp : IsPGroup p (Multiplicative S) := by
    intro x
    refine ⟨1,?_⟩
    apply Multiplicative.toAdd.injective
    change p^1 • x.toAdd = (0 : S)
    apply Subtype.ext
    obtain ⟨v,hv,e⟩ := x.toAdd.property
    change p^1 • x.toAdd.val = 0
    rw [← e,← map_nsmul,show p^1 • v = 0 from hv,map_zero]
  obtain ⟨r,h⟩ := gp.exists_card_eq
  exact ⟨r,(Nat.card_congr (Multiplicative.ofAdd : S ≃ Multiplicative S)).trans h⟩

theorem loss_nil (m : ℕ) : lossCount A d m 0 = 1 := by
  apply AddSubgroup.card_eq_one.mpr
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  change p^0 • x = 0 at hx
  rw [pow_zero,one_smul] at hx
  rw [hx,map_zero]; exact AddSubgroup.zero_mem _

theorem loss_one_forces (m : ℕ) (one : lossCount A d m 1 = 1) :
    uniformFrames A d.basis := by
  rw [loss_index,AddSubgroup.relIndex_eq_one] at one
  apply (axial_iff A d).mpr
  intro i j
  have t : axial A d i j ∈ (T) := by
    change p^1 • _ = (0 : Quad A)
    rw [pow_one]; exact axial_killed A d i j
  exact ⟨m+1,(one t).1⟩

theorem uniform_forces_one (h : uniformFrames A d.basis) :
    ∃ M, ∀ n ≥ M, lossCount A d n 1 = 1 := by
  obtain ⟨m,hb⟩ := bounded_delay A d h
  refine ⟨m,fun n le => ?_⟩
  rw [loss_index,AddSubgroup.relIndex_eq_one]
  intro x hx
  have e := hb 1 (n+1) (by omega) x hx
  have mem : x ∈ (pointProjection A d (H) (n+1)).ker := e
  rw [exact_kernel] at mem
  exact ⟨mem,hx⟩

theorem exact_growth :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k) := by
  obtain ⟨M,hM⟩ := largest_absorbed A d
  obtain ⟨r,hr⟩ := loss_power A d M
  have same (n : ℕ) (hn : M ≤ n) : lossCount A d n 1 = p^r := by
    rw [← hr,loss_index,loss_index,hM (n+1) (by omega),hM (M+1) (by omega)]
  refine ⟨M,r,⟨fun e => loss_one_forces A d M (by rw [hr,e,pow_zero]),?_⟩,?_⟩
  · intro h
    obtain ⟨N,hN⟩ := uniform_forces_one A d h
    have e := hN (M+N) (by omega)
    rw [same _ (by omega)] at e
    by_contra ne
    exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt ne).ne e.symm
  · intro m hm k
    induction k with
    | zero => rw [loss_nil,mul_zero,pow_zero]
    | succ k ih =>
      rw [loss_step,ih,same _ (by omega),Nat.mul_succ,pow_add]

theorem exact_common_count (sc : scalarEndomorphisms A) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      ∀ m ≥ M, ∀ k, Nat.card {x : orbitQuotient A d.basis (H) (m+k) //
        ∀ f : (Y) (m+k) ⟶ (Y) m, ∀ [IsMonHom f], quotientReading A d f x = 0} = p^(r*k) := by
  obtain ⟨M,r,hr,c⟩ := exact_growth A d
  refine ⟨M,r,hr,fun m hm k => ?_⟩
  rw [← c m hm k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => common_loss A d sc m k x)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

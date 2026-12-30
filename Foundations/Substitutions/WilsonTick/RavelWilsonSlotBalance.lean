import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Finite elimination of simultaneous signed constraints. S contains
the attainable joint columns after subtracting their common target.
Each cut retains the convex combinations with exactly zero discrepancy
in the selected coordinate. -/
namespace Foundations.Logic.Survival.SlotBalance
open Set
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Balanced (S : Set V) : Prop :=
  ∀ L : V →ₗ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ L x) → ∀ x ∈ S, L x = 0

def cut (S : Set V) (F : V →ₗ[ℝ] ℝ) := {x | x ∈ S ∧ F x = 0}

theorem convex_cut {S : Set V} (hc : Convex ℝ S) (F : V →ₗ[ℝ] ℝ) :
    Convex ℝ (cut S F) := by
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ a b ha hb sum
  exact ⟨hc hx hy ha hb sum,by rw [map_add,map_smul,map_smul,h,k,smul_zero,smul_zero,add_zero]⟩

private theorem mix {S : Set V} (hc : Convex ℝ S) (F : V →ₗ[ℝ] ℝ)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (nx : F x < 0) (py : 0 < F y) :
    (F y / (F y - F x)) • x + (-F x / (F y - F x)) • y ∈ cut S F := by
  have d := sub_pos.mpr (nx.trans py)
  refine ⟨hc hx hy (div_pos py d).le (div_pos (neg_pos.mpr nx) d).le ?_,?_⟩
  · rw [← add_div,← sub_eq_add_neg,div_self d.ne']
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_eq_mul_div,
      div_mul_eq_mul_div,← add_div,neg_mul,mul_comm (F y),add_neg_cancel,zero_div]

/-- Sweep away a test without creating a new one-sided direction. -/
theorem cut_balanced {S : Set V} (ne : S.Nonempty) (hc : Convex ℝ S)
    (bal : Balanced S) (F : V →ₗ[ℝ] ℝ) : (cut S F).Nonempty ∧ Balanced (cut S F) := by
  by_cases zero : ∀ x ∈ S, F x = 0
  · have same : cut S F = S := Set.ext fun x =>
      ⟨fun h => h.1,fun h => ⟨h,zero x h⟩⟩
    rw [same]
    exact ⟨ne,bal⟩
  have neg : ∃ x ∈ S, F x < 0 := by
    by_contra absent
    exact zero (bal F fun x hx => le_of_not_gt fun h => absent ⟨x,hx,h⟩)
  have pos : ∃ y ∈ S, 0 < F y := by
    by_contra absent
    have flat := bal (-F) fun y hy => neg_nonneg.mpr
      (le_of_not_gt fun h => absent ⟨y,hy,h⟩)
    exact zero fun y hy => neg_eq_zero.mp (flat y hy)
  obtain ⟨x,hx,nx⟩ := neg
  obtain ⟨y,hy,py⟩ := pos
  refine ⟨⟨_,mix hc F hx hy nx py⟩,?_⟩
  intro L sign
  let ratio := fun u => L u / F u
  let left := ratio '' {u | u ∈ S ∧ F u < 0}
  let right := ratio '' {u | u ∈ S ∧ 0 < F u}
  have order : ∀ a ∈ left, ∀ b ∈ right, a ≤ b := by
    rintro _ ⟨u,⟨hu,nu⟩,rfl⟩ _ ⟨v,⟨hv,pv⟩,rfl⟩
    have h := sign _ (mix hc F hu hv nu pv)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_eq_mul_div,
      div_mul_eq_mul_div,← add_div,le_div_iff₀ (sub_pos.mpr (nu.trans pv)),zero_mul,
      neg_mul,← sub_eq_add_neg,sub_nonneg] at h
    unfold ratio
    apply (le_div_iff₀ pv).mpr
    rw [div_mul_eq_mul_div,div_le_iff_of_neg nu,mul_comm (L v),mul_comm (L u)]
    exact h
  obtain ⟨d,above,below⟩ := exists_between_of_forall_le
    (show left.Nonempty from ⟨_,x,⟨hx,nx⟩,rfl⟩)
    (show right.Nonempty from ⟨_,y,⟨hy,py⟩,rfl⟩) order
  have flat : ∀ u ∈ S, (L - d • F) u = 0 := by
    apply bal
    intro u hu
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonneg]
    rcases lt_trichotomy (F u) 0 with lt | eq | gt
    · exact (div_le_iff_of_neg lt).mp (above ⟨u,⟨hu,lt⟩,rfl⟩)
    · rw [eq,mul_zero]
      exact sign u ⟨hu,eq⟩
    · exact (le_div_iff₀ gt).mp (below ⟨u,⟨hu,gt⟩,rfl⟩)
  rintro u ⟨hu,hit⟩
  have h := flat u hu
  rwa [LinearMap.sub_apply,LinearMap.smul_apply,hit,smul_zero,sub_zero] at h

theorem simultaneous {I : Type} (F : I → V →ₗ[ℝ] ℝ) (s : Finset I)
    {S : Set V} (ne : S.Nonempty) (hc : Convex ℝ S) (bal : Balanced S) :
    ∃ x ∈ S, ∀ i ∈ s, F i x = 0 := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun i hi => False.elim (Finset.notMem_empty i hi)⟩
  | @insert i s _ ih =>
    obtain ⟨nonempty,closed⟩ := cut_balanced ne hc bal (F i)
    obtain ⟨x,⟨hx,hit⟩,rest⟩ := ih nonempty (convex_cut hc (F i)) closed
    refine ⟨x,hx,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact hit
    exact rest j mem

/-- Attain an entire complex table by eliminating its real and imaginary
discrepancies in one common convex carrier. -/
theorem realize {Ω I : Type} [Fintype I] (f : Ω → I → ℂ) (t : I → ℂ)
    (S : Set Ω) (ne : S.Nonempty)
    (bal : ∀ L : (I → ℂ) →ₗ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ L (f x - t)) →
      ∀ x ∈ S, L (f x - t) = 0) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ u : Fin n → Ω,
      (∀ j, u j ∈ S) ∧ ∀ i, t i = ∑ j, (w.val j : ℂ) * f (u j) i := by
  let D := fun x => f x - t
  let C := convexHull ℝ (D '' S)
  have hc : Balanced C := by
    intro L sign
    have zero := bal L (fun x hx => sign _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩))
    have sub : C ⊆ {v | L v = 0} := by
      apply convexHull_min _ (convex_hyperplane L.isLinear 0)
      rintro _ ⟨x,hx,rfl⟩
      exact zero x hx
    exact fun x hx => sub hx
  let proj (i : I) : (I → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj i
  let test : I ⊕ I → (I → ℂ) →ₗ[ℝ] ℝ
    | .inl i => Complex.reCLM.toLinearMap.comp (proj i)
    | .inr i => Complex.imCLM.toLinearMap.comp (proj i)
  have non : C.Nonempty := (ne.image D).mono (subset_convexHull ℝ _)
  obtain ⟨v,hv,all⟩ := simultaneous test Finset.univ non (convex_convexHull ℝ _) hc
  have vz : v = 0 := funext fun i => Complex.ext
    (all (.inl i) (Finset.mem_univ _)) (all (.inr i) (Finset.mem_univ _))
  rw [vz] at hv
  obtain ⟨ι,inst,w,z,nn,one,mem,total⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose u hu eq using mem
  let e := (Fintype.equivFin ι).symm
  let W : stdSimplex ℝ (Fin (Fintype.card ι)) :=
    ⟨w ∘ e,fun j => nn _,(Equiv.sum_comp e w).trans one⟩
  refine ⟨_,W,u ∘ e,fun j => hu _,fun i => ?_⟩
  have row : (∑ j, w j • D (u j)) = 0 := by simp_rw [eq]; exact total
  simp only [D,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,one,one_smul,
    sub_eq_zero] at row
  have entry := congrFun row i
  simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul] at entry
  exact entry.symm.trans (Equiv.sum_comp e (fun j => (w j : ℂ) * f (u j) i)).symm

end
end Foundations.Logic.Survival.SlotBalance
#print axioms Foundations.Logic.Survival.SlotBalance.realize

/- Ravel Project, various models
Exact time of absorption versus survival at every depth.
The statement concerns actual points of the constructed proper
commutative group schemes. Only the bottom two lifts are asserted
to be fixed over the principal field. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PersistentTorsion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "D" => orbitKernel A d.basis (H)
local notation "Q" => pointProjection A d (H)

theorem bounded_delay (hit : uniformFrames A d.basis) :
    ∃ m : ℕ, ∀ k n : ℕ, m+k ≤ n → ∀ x : Quad A, p^k • x = 0 → (Q) n x = 0 := by
  choose depth hd using (axial_iff A d).mp hit
  let m := Finset.univ.sup (fun ij : Index × Index => depth ij.1 ij.2)
  have base : ∀ i j, axial A d i j ∈ (D) m := fun i j =>
    kernel_mono A d.basis (H) (Finset.le_sup
      (f := fun ij : Index × Index => depth ij.1 ij.2) (Finset.mem_univ (i,j))) (hd i j)
  have all (k : ℕ) (x : Quad A) (hx : p^k • x = 0) : x ∈ (D) (m+k) := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero,one_smul] at hx
      rw [hx]; exact AddSubgroup.zero_mem _
    | succ k ih =>
      rw [pow_succ,mul_smul] at hx
      obtain ⟨y,hy,e⟩ := (kernel_drop A d (m+k) _).mp (ih _ hx)
      have a := axial_cover A d base (x-y) (by rw [smul_sub,e,sub_self])
      have b := kernel_mono A d.basis (H) (show m ≤ m+k+1 by omega) a
      simpa only [sub_add_cancel,Nat.add_assoc] using ((D) (m+k+1)).add_mem b hy
  refine ⟨m,fun k n le x hx => ?_⟩
  change x ∈ ((Q) n).ker
  rw [exact_kernel]
  exact kernel_mono A d.basis (H) le (all k x hx)

theorem fixed_second (g : H) (i : Index) :
    action A g.val ((d.basis i).val 2) = (d.basis i).val 2 := by
  have e := (mark_faithful A d.basis 2 g.val 1).mpr
    ((show stageAction A d.basis 2 g.val = 1 from g.property).trans (map_one _).symm)
  have t := congrFun (congrArg Subtype.val e) i
  change action A g.val _ = action A 1 _ at t
  rw [map_one] at t
  exact t

theorem fixed_low (g : H) (k : ℕ) (le : k ≤ 2) (x : Integral A p) :
    action A g.val (x.val k) = x.val k := by
  have h : action A g.val (x.val 2) = x.val 2 := by
    rw [recover_level d.basis,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul,fixed_second A d g]
  have e := Tate.drop x (2-k) k
  rw [Nat.add_sub_of_le le] at e
  rw [← e,map_nsmul,h]

theorem surviving_thread (bad : ¬ uniformFrames A d.basis) :
    ∃ (i j : Index) (x : Index → Integral A p),
      (fun r => (x r).val 1) = axial A d i j ∧
      (∀ n k : ℕ, addOrderOf ((Q) n (fun r => (x r).val (k+1))) = p^(k+1)) ∧
      (∀ n k : ℕ, p • (Q) n (fun r => (x r).val (k+1)) = (Q) n (fun r => (x r).val k)) ∧
      ∀ n k : ℕ, k ≤ 2 → ∀ g : H,
        let z := (Q) n (fun r => (x r).val k)
        baseMotion g.val ≫ z.toMul.left = z.toMul.left ≫ orbitMotion A d (H) n g := by
  obtain ⟨i,j,nz⟩ := (persistent_iff A d).mp bad
  obtain ⟨M,hm⟩ := killed_tuple A d _ (axial_killed A d i j)
  let x (r : Index) := Tate.synth d.basis (M r)
  have first : (fun r => (x r).val 1) = axial A d i j := hm
  refine ⟨i,j,x,first,?_,?_,?_⟩
  · intro n k
    apply addOrderOf_eq_prime_pow
    · rw [← map_nsmul]
      have e : p^k • (fun r => (x r).val (k+1)) = axial A d i j := by
        rw [← first]
        funext r
        exact (show p^k • (x r).val (k+1) = (x r).val 1 by
          simpa only [add_comm 1 k] using Tate.drop (x r) k 1)
      rw [e]; exact nz n
    · rw [← map_nsmul,show p^(k+1) • (fun r => (x r).val (k+1)) = (0 : Quad A) from
        funext (fun r => Tate.torsion (x r) _),map_zero]
  · intro n k
    rw [← map_nsmul]
    exact congrArg ((Q) n) (funext fun r => (x r).property.2 k)
  · intro n k le g
    let y : Quad A := fun r => (x r).val k
    have e : diagonalAction A g.val y = y := funext (fun r => fixed_low A d g k le (x r))
    have j := motion_point A d (H) n g (projectOrbit A d.basis (H) n y)
    have u : quotientAction A d.basis (H) n g (projectOrbit A d.basis (H) n y) =
        projectOrbit A d.basis (H) n y := congrArg (projectOrbit A d.basis (H) n) e
    rw [u] at j
    exact j

theorem tate_dichotomy :
    ((∃ m : ℕ, ∀ k n : ℕ, m+k ≤ n → ∀ x : Quad A, p^k • x = 0 → (Q) n x = 0) ∧
      (∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
        Representation.IsIrreducible (underlying ((extend (matrixAction d.basis (action A)) emb).comp
          J.subtype))) ∧ allComparisons A d.basis) ∨
      ∃ i j, ∀ n, (Q) n (axial A d i j) ≠ 0 := by
  by_cases h : uniformFrames A d.basis
  · exact Or.inl ⟨bounded_delay A d h,fun J _ E _ emb => absolute_from_frame A d.basis h J emb,
      compare_frames A d.basis h⟩
  exact Or.inr ((persistent_iff A d).mp h)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
